import SparkInterval.Zeta.ChunkCertificate
import SparkInterval.Zeta.CriticalLine
import SparkInterval.Zeta.EndpointCertificate
import SparkInterval.Zeta.EvenReflectionCertificate
import SparkInterval.Zeta.HardyZ
import SparkInterval.Zeta.HardyZEnclosureBridge
import SparkInterval.Zeta.HardyZTuringCapstone
import SparkInterval.Zeta.HardyZContract
import SparkInterval.Zeta.MultiplicityCount
import SparkInterval.Zeta.PairedTuringClosureCertificate
import SparkInterval.Zeta.PT21ArtifactBinding
import SparkInterval.Zeta.PT21BlockAnalyticDenotation
import SparkInterval.Zeta.PT21BlockArtifactWire
import SparkInterval.Zeta.PT21BlockSemanticDenotation
import SparkInterval.Zeta.PT21CanonicalSemanticCampaign
import SparkInterval.Zeta.PT21CompCertFinalizerRefinement
import SparkInterval.Zeta.PT21EndpointApproximationDenotation
import SparkInterval.Zeta.PT21FlankStaircaseDenotation
import SparkInterval.Zeta.PT21OneSidedTuringDenotation
import SparkInterval.Zeta.PT21OperationalProducerDenotation
import SparkInterval.Zeta.PT21ShardArtifactFinalizer
import SparkInterval.Zeta.PT21SourceScalarDenotation
import SparkInterval.Zeta.PT21SourcePacket106Wire
import SparkInterval.Zeta.PT21SourcePacket106LayoutDenotation
import SparkInterval.Zeta.PT21SourceDiskPrimitives
import SparkInterval.Zeta.PT21SourceDiskUnaryDenotation
import SparkInterval.Zeta.PT21SourceDDPrimitiveDenotation
import SparkInterval.Zeta.PT21SourceDDUnaryDenotation
import SparkInterval.Zeta.PT21SourceDDNormDenotation
import SparkInterval.Zeta.PT21SourceDDRootTableDenotation
import SparkInterval.Zeta.PT21SourceDDHostInitializationDenotation
import SparkInterval.Zeta.PT21SourceDDWideningDenotation
import SparkInterval.Zeta.PT21SourceDDPostprocessDenotation
import SparkInterval.Zeta.PT21SourceDDHalfSpectrumDenotation
import SparkInterval.Zeta.PT21SourceDDHermidftDenotation
import SparkInterval.Zeta.PT21SourceDDTaylorSumDenotation
import SparkInterval.Zeta.PT21SourceDDTaylorRetainedDenotation
import SparkInterval.Zeta.PT21SourceDDButterflyDenotation
import SparkInterval.Zeta.PT21SourceDDBitReverseDenotation
import SparkInterval.Zeta.PT21SourceDDGammaTransformDenotation
import SparkInterval.Zeta.PT21SourceDDRowConvolutionDenotation
import SparkInterval.Zeta.PT21SourceDDFinalPipelineDenotation
import SparkInterval.Zeta.PT21SourceDDWindowPipelineDenotation
import SparkInterval.Zeta.PT21SourceDDSampleArrayDenotation
import SparkInterval.Zeta.PT21SourceDDFinalSampleDenotation
import SparkInterval.Zeta.PT21SourceDDRadix2Denotation
import SparkInterval.Zeta.PT21SourceDDRadix2Correctness
import SparkInterval.Zeta.PT21SourceGridLayoutDenotation
import SparkInterval.Zeta.PT21SourceBitReverseLayoutDenotation
import SparkInterval.Zeta.PT21SourceRadix2Denotation
import SparkInterval.Zeta.PT21SourceEndpointDenotation
import SparkInterval.Zeta.PT21SourceEndpointLoopDenotation
import SparkInterval.Zeta.PT21SourceErrorWideningDenotation
import SparkInterval.Zeta.PT21SourcePostprocessDenotation
import SparkInterval.Zeta.PT21SourceHalfSpectrumDenotation
import SparkInterval.Zeta.PT21SourceHermidftDenotation
import SparkInterval.Zeta.PT21SourceSampleExtractionDenotation
import SparkInterval.Zeta.PT21SourceTaylorSumDenotation
import SparkInterval.Zeta.StreamingEndpointCertificate
import SparkInterval.Zeta.StreamingChunkVerifier
import SparkInterval.Zeta.SymmetricCount
import SparkInterval.Zeta.TouchingEndpointCertificate
import SparkInterval.Zeta.TuringGoodHeights
import SparkInterval.Zeta.TuringMethod
import SparkInterval.Zeta.TouchingVerifier
import SparkInterval.Zeta.Verifier
import SparkInterval.Zeta.ZeroCertificate

/-!
# Finite-height Riemann-zeta verification foundations

This aggregate import exposes the critical-rectangle target, ordered and
chunked zero certificates, the executable rational endpoint-family checker
and its resumable endpoint/chunk transitions, positive-only reflection for an
even evaluator, strict sign brackets whose closed endpoints may touch,
the Hardy-Z model contract, the multiplicity-aware total-count bridge, the
explicit positive-ordinate/symmetric-count boundary, and the finite-height
verifier composition.  It also exposes the compact PT21 block decoder, the
canonical byte parser, the semantic conversion from genuine endpoint/Turing
realizations to `BlockCriticalLine`, and the length-framed shard/campaign
finalizer.  The one-sided denotation modules derive the exact conservative
`Nleft_int`/`Nright_int` staircase inequalities from the same Hardy-Z flank
brackets (preserving multiplicity) and combine them with a reusable
Riemann--von Mangoldt/Trudgian bridge.  Those PT21 modules derive the fixed
`21/512` lattice geometry and construct the three touching endpoint streams
plus their paired Turing closure without evaluating the source-scale campaign
in Lean.

The shard checker replays the literal scalar formulas, and those checked
values are proved to denote the one-sided Turing inputs up to one global
Stirling/continuous-phase theorem.  The remaining source-program denotation
is therefore the rotated-zeta endpoint evaluator, plus the global analytic
phase/Riemann--von Mangoldt/Trudgian inputs for the exact Mathlib count.
-/
