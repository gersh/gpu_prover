# Attested runs: turning a computation you cannot re-run into a theorem

## The problem

Some facts are only reachable by computation. Checking a bound over every
integer below 10¹², enumerating zeros of an L-function, exhausting a case
split — these take core-hours to core-years. A reader cannot repeat them, so
the result arrives as an assertion and has to be believed.

Inside a proof assistant this shows up as an axiom:

```lean
axiom my_computation_ran : computation.Returns 1
```

The proof above it may be immaculate. That line is still someone's word.

## What this project does about it

Run the computation inside a **confidential VM**, and arrange for the hardware
to sign *both* the code it measured and the results it produced. Then the
axiom becomes conditional:

> a valid signature, by a key the hardware attests came from inside an enclave,
> over a statement naming this program and this result

and everything else — that the signature verifies, that the artifact is the
compilation of the program the theorem is about, that the program's result
implies the theorem — is either computed by the proof assistant's kernel or
already proved.

The trust surface for the worked example is:

```
[propext, Classical.choice, Quot.sound, returns_of_certifiedReceipt]
```

One axiom beyond Lean's own, and it says only *that a machine executed the
artifact*. That is the irreducible part: no proof establishes that something
happened in the world.

**This is a general mechanism.** Nothing in it is specific to a subject area.
It applies to any bounded computation you can express as a verified program.

---

## 1. The pipeline

```
  program value (a datatype, not source code)
        │  emitter                                   ── a function inside Lean
        ▼
  C text ──sha256──▶ emittedCDigest
        │  ccomp                                     ── CompCert's proved backend
        ▼
  binary ──sha256──▶ binaryDigest
        │  embedded in the compose, digests declared
        ▼
  Intel TDX enclave: verify digests, run, compare against pinned expectations
        │  derive key;  report_data = H(pubkey, statement)
        ▼
  signed receipt ──▶ kernel-checked ──▶ one axiom ──▶ Returns ──▶ your theorem
```

Every arrow is a function, a proved theorem, or a kernel computation, except
the single step "the enclave really executed it".

## 2. What each link costs, and how it is discharged

| link | how | measured |
| --- | --- | --- |
| receipt digest recomputes; signature verifies; key is in the reviewed table | `decide +kernel` | 69 s, 28.3 GB |
| the artifact is the compilation of *this* program | structured UTF-8 window checks in the kernel | 8,101-byte production example builds |
| `Returns v ↔ denote = some v` | proved (`ProgramClaim.returns_iff`) | — |
| the compiled C computes the denotation | proved (`evalCC_compile`) | — |
| the denotation implies your statement | proved, per computation | — |
| the machine executed it | **admitted**, gated on the signature | — |

Cost used to be dominated by monolithic `String` reduction, not cryptography:
`digestString` of 1,024 bytes took 92 s / 22 GB and 2,048 bytes did not finish
in 2,885 s.  `PackedText` now compares the verified emitter's structured
chunks with consecutive windows of one packed byte source, and
`SHA256Packed` checks bounded compression states.  The production 8,101-byte
UFold artifact closes through this route without a whole-string equality.

## 3. Using it

1. Express the computation as a verified program and prove that its accepting
   value implies your statement. That is the mathematical work and it is yours.
2. Emit and compile the artifact. Reproducibility matters — hosted links need
   `-Wl,-s`, because CompCert names its intermediate object with a random
   temporary that the linker records in the symbol table.
3. Generate the deployment, embedding the artifacts with their digests and the
   expected results, so the success criterion is *measured* rather than left to
   the binary's own say-so.
4. Rehearse against a mock guest agent before spending anything. This step has
   caught a missing `libc6-dev`, a `set -e` trap that silently swallowed
   refusals, and a fabricated trailing newline. It runs the entry point from
   the **committed compose, in the compose's own image** — if you ever find
   yourself pointing it at a convenient local image instead, the gate stops
   testing the thing that deploys, and that has happened here (§6).
5. Deploy, capture the evidence, verify it offline, destroy the VM.
6. Add the enclave identity to the reviewed pin table — the one human judgement
   in the chain.
7. In Lean: instantiate the receipt, generate a packed text witness, discharge
   the structured artifact-to-program binding, and apply the shared axiom.
   Generate the byte/SHA scaffold with
   `tools/tg_phala_tdx_lean_evidence.py packed-text-witnesses ARTIFACT.c
   --texts-expr emitterChunks --name artifact`; every generated value is
   rechecked by the kernel. Generate the receipt literal rather
   than transcribing it — `tools/attest/emit_lean_receipt.py <evidence-dir>
   <algorithm-id>` in this repository, which
   reads the receipt the enclave signed and prints the Lean structure. Get one
   field wrong and `decide +kernel` cannot close the goal; what you actually
   see is not "the check returned false" but

   ```
   error: [Error pretty printing: (deterministic) timeout at `whnf`,
   maximum number of heartbeats (200000) has been reached
   ```

   — Lean failing to *render* the unsolved goal, after 80 s. It names no field
   and does not say the signature was rejected. Get a field wrong
   *consistently* on both sides and it typechecks while pinning nothing. Verified
   by flipping one hex digit of a real signature: the build fails, which is the
   check working.

For a retained historical deployment whose checked-in compose has since been
regenerated, pass `--allow-compose-drift` to `verify_run.py`. This does not
waive compose integrity: the verifier recomputes the quote-bound
`app-compose.json`, hashes its embedded historical compose against the signed
statement, and uses those measured bytes for expectation checks. It waives
only equality with the mutable current checkout. Any skipped C/S/G check is an
incomplete verification and exits nonzero.

Adding a run touches no enumeration; an artifact is *data*.

## 4. Where the pieces live

| piece | module |
| --- | --- |
| what identifies an artifact | `SparkInterval/Execution/CompCertRunLedger.lean` |
| the receipt checker and the pin table | `SparkInterval/Execution/CompCertRunReceipt.lean` |
| splitting a TDX check into four affordable parts | `SparkInterval/Execution/PhalaTdxOutcomeSplit.lean` |
| packed bytes and bounded SHA-256 proofs | `SparkInterval/Certificate/SHA256Packed.lean` |
| structured emitter-text byte correspondence | `SparkInterval/Certificate/PackedText.lean` |
| packed-text/SHA witness generator | `tools/tg_phala_tdx_lean_evidence.py` |
| producer-side mirrors, pure stdlib so an enclave can run them | `tg_verifier/compcert_run_spec.py`, `compcert_run_receipt.py` |
| the Lean↔Python junction test | `tests/test_compcert_run_spec_junction.py` |

**The axiom itself lives in the consumer, not here**, and that is forced: it
must conclude `Computation.Returns`, a type from the verified-compiler package,
which this repository does not depend on. Anything statable here would be an
`opaque` token with no elimination rule — the dead end `PhalaTdxAttestedEmission`
already occupies, where the axiom fires and nothing can be derived from it.

For why the resulting certificate should be believed, and how to check one
yourself, see [`TRUSTING_THE_ENCLAVE.md`](TRUSTING_THE_ENCLAVE.md).

## 5. Worked example

The first consumer is a formalisation of ternary Goldbach, which carries about
ninety such computations.  Two production runs are now closed end to end from
retained Intel TDX receipts.  The larger worked instance,
`ufold_uiv7_cert_3`, binds 8,101 emitter bytes and 127 padded SHA-256 blocks in
the kernel; its historical standalone run axiom is now a theorem whose only
extra-logical dependency is the one shared execution admission.

It is an example, not the point. The mechanism knows nothing about number
theory.

## 6. Traps, each of which cost something

**A forged receipt was accepted.** The checker took the enclave pin as a
*parameter* and never consulted the reviewed table, so the caller supplied the
trust anchor: an attacker keypair plus an invented pin passed every check with
no enclave involved. Demonstrated by constructing one. Fixed by looking the pin
up; the forgery is now a refusal test. **Test that a gate refuses, not only
that it accepts.**

**A field was mislabelled.** A digest field named and documented as the C's
hash carried the binary's. The whole re-emit-and-compare argument depends on it
being the C. The spec now carries both, because they answer different questions.

**A premise left a value unconstrained**, so the axiom could conclude a result
nothing pinned. Fixed by parameterising on the claim, whose accepting value is
a field rather than a free choice.

**A premise was assumed that the kernel can simply check.** The
artifact-to-program binding was `opaque` on the belief that relating bytes to a
program needs a human. The emitter is a function inside Lean, so it is an
equation between computable values: 45 s, and the axiom disappeared.

**The rehearsal ran a different image than the deployment.** `dry_run.sh` and
`negative_test.sh` existed to guarantee "what deploys is what was exercised",
and both ran the entry point in a local cross-build image while *printing the
compose's image* in their logs. That image had no native `gcc`, which is
exactly why the entry point's `apt-get install gcc … python3` looked necessary
— and so the `python3` that signs the receipt sat outside the TDX measurement
for nine real runs without anyone noticing. A substituted interpreter could
have signed a false statement with the genuine enclave key.

The gate was self-confirming: it ran, it passed, its log named the right image.
Nothing it printed ever contradicted the one line that chose the wrong one.
**For any harness whose claim is "this is what production runs", check the line
that selects the artifact, not the banner it prints** — and make the harness
derive that value from the same artifact the deployment uses, so the two cannot
drift. Where production and rehearsal genuinely differ (here: `qemu` and its
sysroot, which real x86_64 hardware has natively), bind-mount the difference
*into* the deployed image rather than swapping the image.

It surfaced only because the fix — refuse if `gcc` is missing — *failed* in the
rehearsal. A gate failing where you expected it to pass is information.

**A hardening flag silently disabled every artifact.** Docker mounts a
`--tmpfs` `noexec` unless told otherwise. Artifacts are decoded into `/tmp` and
executed from there, so adding `read_only` plus a tmpfs — without `exec` —
fails all of them with exit 126. On hardware that is the whole deployment.

What makes it worth recording is how nearly it escaped. The rehearsal runs the
x86_64 artifacts under `qemu-x86_64-static`, an *interpreter*, which opens the
binary as data; `noexec` governs `execve`, so it never touches them. The only
natively executed thing in the rehearsal is the differential gcc rebuild, and
that was the sole reason the failure appeared at all. **A deployment declaring
no `sources` would have had no canary.** The entry point now probes the work
directory directly with a `#!` script — the kernel refuses `execve` on a
`noexec` mount for scripts too, so this needs no compiler — and refuses up
front. Negative test 6 covers it.

Corollary: **`--tmpfs` options replace the defaults you can see and keep one
you cannot.** When a flag has an implicit default that contradicts your intent,
state the intent explicitly even when it looks redundant.

**"Differs" was not an actionable verdict.** The differential check reported
`DIFFERS from CompCert` for a binary that had never executed. A wrong-code
divergence and a binary that failed to start call for opposite responses, so
the check now reports the exit status and the first line of each transcript.

**Lean specifics settled by the compiler, not by memory.** `&&` associates
left. Extract conjuncts by projection or `tauto`, never `obtain` — it attempts
dependent elimination on String and P-256 terms. Keep `beq_iff_eq` out of the
simp set for the same reason. Once the pin table is non-empty, `tauto` exhausts
its heartbeats and refusal proofs must use `rw`, since `simp` tries to evaluate
the lookup.

## 7. What none of this establishes

That an artifact computes the object your theorem names. That is a per-
computation obligation, proved separately, and no amount of signing supplies
it. A receipt says a binary ran and reported a number; everything here exists
to make that one sentence checkable, and to keep it from being mistaken for
more.
