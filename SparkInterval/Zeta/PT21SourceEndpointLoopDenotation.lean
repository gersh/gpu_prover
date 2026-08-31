/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21SourceEndpointDenotation

/-!
# Symbolic host loop for PT21 `make_endpoint`

The native PT21 artifact builder repeatedly decodes one `RealDisk106` and
calls its fail-closed `make_endpoint` conversion.  This module proves that
literal list loop once.  The proof is an induction over the input list and
therefore does not evaluate or allocate the production 25,741-sample table.

The only pointwise premise is the finite source inequality saying the decoded
disk contains the complete approximation ball at its exact rational
ordinate.  No analytic remainder theorem, receipt, or concrete run occurs.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceEndpointLoopDenotation

open SparkInterval.Certified
open PT21ArtifactBinding
open PT21EndpointApproximationDenotation
open PT21SourceEndpointDenotation

/-- One source loop entry: exact ordinate plus the three raw binary64 words. -/
abbrev RawEntry := ℚ × RawRealDisk106

/-- One successfully converted host-loop entry. -/
abbrev EndpointEntry := ℚ × SignedEndpoint

/-- Literal fail-closed recursive loop around
`RawRealDisk106.decodeSignedEndpoint`. -/
def buildEndpoints : List RawEntry → Option (List EndpointEntry)
  | [] => some []
  | (x, raw) :: entries => do
      let endpoint ← RawRealDisk106.decodeSignedEndpoint raw
      let endpoints ← buildEndpoints entries
      pure ((x, endpoint) :: endpoints)

/-- A successful host loop preserves the number and order of endpoint
requests. -/
theorem buildEndpoints_length
    {entries : List RawEntry} {endpoints : List EndpointEntry}
    (hbuild : buildEndpoints entries = some endpoints) :
    endpoints.length = entries.length := by
  induction entries generalizing endpoints with
  | nil =>
      simp [buildEndpoints] at hbuild
      cases hbuild
      rfl
  | cons entry entries induction =>
      obtain ⟨x, raw⟩ := entry
      cases hendpoint : RawRealDisk106.decodeSignedEndpoint raw with
      | none => simp [buildEndpoints, hendpoint] at hbuild
      | some endpoint =>
          cases htail : buildEndpoints entries with
          | none => simp [buildEndpoints, hendpoint, htail] at hbuild
          | some tail =>
              have hsame : (x, endpoint) :: tail = endpoints := by
                simpa [buildEndpoints, hendpoint, htail] using hbuild
              subst endpoints
              simp [induction htail]

/-- Every endpoint returned by the literal host loop satisfies the finite
approximation-ball proposition, assuming only the pointwise decoded-disk
budget supplied by the source arithmetic refinement. -/
theorem buildEndpoints_enclosesApproximation
    {entries : List RawEntry} {endpoints : List EndpointEntry}
    {approximation : Approximation}
    (hbuild : buildEndpoints entries = some endpoints)
    (hball : ∀ x raw, (x, raw) ∈ entries →
      ∀ disk : ComplexDisk, raw.decode = some disk →
        PT21SourceEndpointDenotation.SourceDisk.ContainsApproximationBallAt
          disk approximation x) :
    ∀ x endpoint, (x, endpoint) ∈ endpoints →
      PT21EndpointApproximationDenotation.SignedEndpoint.EnclosesApproximationAt
        endpoint approximation x := by
  induction entries generalizing endpoints with
  | nil =>
      simp [buildEndpoints] at hbuild
      cases hbuild
      simp
  | cons entry entries induction =>
      obtain ⟨entryX, raw⟩ := entry
      cases hendpoint : RawRealDisk106.decodeSignedEndpoint raw with
      | none => simp [buildEndpoints, hendpoint] at hbuild
      | some entryEndpoint =>
          cases htail : buildEndpoints entries with
          | none => simp [buildEndpoints, hendpoint, htail] at hbuild
          | some tail =>
              have hsame : (entryX, entryEndpoint) :: tail = endpoints := by
                simpa [buildEndpoints, hendpoint, htail] using hbuild
              subst endpoints
              intro x endpoint hmember
              simp only [List.mem_cons, Prod.mk.injEq] at hmember
              rcases hmember with hhead | htailMember
              · rcases hhead with ⟨rfl, rfl⟩
                exact
                  RawRealDisk106.decodeSignedEndpoint_enclosesApproximationAt
                    hendpoint (fun disk hdisk =>
                      hball x raw (by simp) disk hdisk)
              · exact induction htail
                  (fun tailX tailRaw htailRaw disk hdisk =>
                    hball tailX tailRaw (by simp [htailRaw]) disk hdisk)
                  x endpoint htailMember

/-- Package one named loop output directly as the uniform exact-rational
binding consumed by `StreamEndpointBinding`. -/
def intervalEndpointBindingOfMember
    {entries : List RawEntry} {endpoints : List EndpointEntry}
    {approximation : Approximation}
    (hbuild : buildEndpoints entries = some endpoints)
    (hball : ∀ x raw, (x, raw) ∈ entries →
      ∀ disk : ComplexDisk, raw.decode = some disk →
        PT21SourceEndpointDenotation.SourceDisk.ContainsApproximationBallAt
          disk approximation x)
    {x : ℚ} {endpoint : SignedEndpoint}
    (hmember : (x, endpoint) ∈ endpoints) :
    PT21SourceEndpointDenotation.IntervalEndpointBinding endpoint
      approximation x := by
  have hencloses := buildEndpoints_enclosesApproximation hbuild hball
    x endpoint hmember
  exact {
    emitted := endpoint.enclosure
    endpointEnclosure := rfl
    lower := hencloses.1
    upper := hencloses.2
  }

end SparkInterval.Zeta.PT21SourceEndpointLoopDenotation

end
