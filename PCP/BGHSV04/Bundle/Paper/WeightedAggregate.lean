import PCP.BGHSV04.Bundle.Paper.WeightedDistance

/-!
# Average proof distance for a malformed bundled symbol

If some proof symbol of the bundled verifier does not decode to a bundle, every accepting
candidate local view differs from the actual view on a `1 / N` fraction of the weighted proof
queries (`N` the number of bundled proof positions). This file takes the infimum over
candidates and the average over the randomness. The split into proof and input weights and the
binary error-correcting-code factor are applied separately.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP
open PCP.BGHSV04.TwoIndex.FanoutRoute
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-- If the proof symbol of `π` at position `p` does not decode to a bundle, then the average over
the randomness of the exact-weighted proof distance to acceptance of the binary-lifted bundled
verifier is at least `1 / N`, where `N` is the number of bundled proof positions. -/
theorem commonTwoIndexPaperBundled_invalid_exactWeightedProofDistanceToAccept_avg_ge
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F] [Nonempty Y]
    (hProof : 0 < proofRepeat)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hR : Nonempty (AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot))
    (X : CircuitValueInput n)
    (y : Fin n → Bool)
    (π : Fin (paperBundledProofLength F 1) → Fin answerBits → Bool)
    (hdir : ∀ line : canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (p : paperBundledOneDimensionalSlot (F := F))
    (hbad : paperBundleDecode (A := paperBundleAlphabet F
        (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1)
        (Fin.ofBits (π p.1)) = none)
    (hC : ∀ R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot,
      (exactWeightedAcceptingBaseCandidates
        (symbolQueryLift
          (commonTwoIndexPaperBundledQueryVerifier
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot)
          hbits) X R).Nonempty) :
    1 / (Fintype.card (paperBundledOneDimensionalSlot (F := F)) : ℝ) ≤
      Probability.avg (fun R =>
        exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat)
          (symbolQueryLift
            (commonTwoIndexPaperBundledQueryVerifier
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot)
            hbits) X R
          ((symbolQueryLift
            (commonTwoIndexPaperBundledQueryVerifier
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot)
          hbits).localView X y π R)) := by
  classical
  let : Nonempty (AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :=
    hR
  let QV := commonTwoIndexPaperBundledQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let MV := symbolQueryLift QV hbits
  have hC' : ∀ R, (exactWeightedAcceptingBaseCandidates MV X R).Nonempty := by
    intro R
    simpa [MV, QV] using hC R
  have hbase : ∀ R, ∀ c ∈ exactWeightedAcceptingBaseCandidates MV X R,
      1 / (Fintype.card (paperBundledOneDimensionalSlot (F := F)) : ℝ) ≤
        weightedProofRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          MV X R (MV.localView X y π R) c := by
    intro R c hc
    simpa [MV, QV] using
      (commonTwoIndexPaperBundled_invalid_weightedProofRelativeDistance_ge
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        hProof basis hh4 hBf hB hGateCardCommon hbits direction pivot X y π R hdir p hbad c hc)
  simpa [MV, QV] using
    (exactWeightedProofDistanceToAccept_avg_ge_of_candidate_lower_bound
      MV X (fun R => MV.localView X y π R) hC' hbase)

end

end
end PCP.BGHSV04
