import PCP.ABSSW.Algorithm10.Output

/-!
# Appendix E: Algorithm 9 aligned with corrected Algorithm 8

The verifier of Appendix E (Algorithm 9) as printed in the report, with one shared random tape,
is `appendixEAlgorithm9Reject` (`PCP.ABSSW.Algorithm9.Verifier`). This file defines a second
version, `appendixEAlgorithm9AlignedReject`, which is by definition the corrected Algorithm 8
verifier: it uses the independent random tape `Algorithm8Sample` and reads the certificate
tables, which Algorithm 10 writes on degree-3 queries, only on degree-one queries, through
`AppendixEAlgorithm10Tables.toCorrectedAlgorithm8`. The remaining degree-3 entries of the
certificate tables are not read.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- The rejection event of Algorithm 9 in the form aligned with corrected Algorithm 8: the global
rejection event of corrected Algorithm 8 on the tables `T` restricted by
`AppendixEAlgorithm10Tables.toCorrectedAlgorithm8`. -/
def appendixEAlgorithm9AlignedReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t)
    (s : Algorithm8Sample (F := F) m m1 c t) : Prop :=
  (T.toCorrectedAlgorithm8 edgeIndicator).globalRejectEvent H basis zeta s

/-- Unfolded, the aligned event is `algorithm8CorrectedGlobalRejectEvent` (the Line-6 low-degree
tests, the two ZERO tests and the Line-8 check) on the tables of `T`, with the certificate tables
read at lifted degree-one queries. -/
theorem appendixEAlgorithm9AlignedReject_eq_correctedGlobal
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t)
    (s : Algorithm8Sample (F := F) m m1 c t) :
    appendixEAlgorithm9AlignedReject H basis zeta edgeIndicator T s ↔
      algorithm8CorrectedGlobalRejectEvent H basis zeta
        T.chi T.chiLines
        (fun a Q => T.validityCertificate a
          (degreeHadamardQueryLift (by omega) Q))
        (fun ab w Q => T.validityCertificateLines ab w
          (degreeHadamardQueryLift (by omega) Q))
        T.colorDifference T.colorDifferenceLines
        (fun a Q => T.propernessCertificate a
          (degreeHadamardQueryLift (by omega) Q))
        (fun ab w Q => T.propernessCertificateLines ab w
          (degreeHadamardQueryLift (by omega) Q))
        (fun R => algorithm8PropernessReceivedOracle basis edgeIndicator
          T.colorDifference R) s := by
  rfl

/-- The aligned Appendix-E event has the same rejection probability as the
corrected Algorithm-8 event for the restricted table data. -/
theorem appendixEAlgorithm9AlignedReject_eventProb_eq_correctedGlobal
    {m m1 c t : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t) :
    letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
      algorithm8SampleFintype m m1 c t
    Probability.eventProb (appendixEAlgorithm9AlignedReject H basis zeta edgeIndicator T) =
      Probability.eventProb ((T.toCorrectedAlgorithm8 edgeIndicator).globalRejectEvent
        H basis zeta) := by
  rfl

/-- The aligned event is the rejection event `algorithm8CorrectedProofReject` of corrected
Algorithm 8 on the binary proof encoding the restricted tables. -/
theorem appendixEAlgorithm9AlignedReject_iff_encodedProofReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t)
    (s : Algorithm8Sample (F := F) m m1 c t) :
    appendixEAlgorithm9AlignedReject H basis zeta edgeIndicator T s ↔
      algorithm8CorrectedProofReject H basis zeta edgeIndicator
        (algorithm8CorrectedProofOfOracleData
          (T.toCorrectedAlgorithm8 edgeIndicator)) s := by
  rw [appendixEAlgorithm9AlignedReject_eq_correctedGlobal]
  exact algorithm8CorrectedProofReject_proofOf H basis zeta
    (T.toCorrectedAlgorithm8 edgeIndicator) s

end

end
end PCP.ABSSW
