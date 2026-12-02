import PCP.ABSSW.Algorithm8.PropernessZeroSoundness
import PCP.ABSSW.Endgame.ShiftPredicates

/-!
# Corrected Algorithm 8: selecting the two self-correction shifts

This file proves the two shift selections of Section 7: from the closeness of the received table
and the averaged ZERO rejection bound, a good validity shift (Equation (18)) and a good properness
shift (Equation (17)). The two shifts are chosen independently, one for each ZERO soundness
argument.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- Equation (18): if `receivedChi` is `ε`-close to the encoding of `chi` and the averaged
validity ZERO rejection probability is at most `η`, some shift has Line-4 distance and ZERO
rejection probability both at most `2ε + η`. -/
theorem algorithm8Corrected_exists_good_validity_shift
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chi : MvPolynomial (Fin m) F)
    (certificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (certificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    {epsilon eta : ℝ}
    (hclose :
      letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
      Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 3 =>
        receivedChi p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 chi)) p.2) ≤ epsilon)
    (hzero : algorithm8ValidityAverageZeroBound H basis zeta receivedChi
      certificate certificateLines eta) :
    algorithm8CorrectedGoodValidityShift H basis zeta receivedChi chi certificate
      certificateLines epsilon eta := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  unfold algorithm8ValidityAverageZeroBound at hzero
  unfold algorithm8CorrectedGoodValidityShift
  obtain ⟨R, hR⟩ := algorithm8ValidityReceivedOracle_exists_good_R H basis zeta
    receivedChi chi certificate certificateLines hclose hzero
  exact ⟨R, (le_add_of_nonneg_right (Probability.eventProb_nonneg _)).trans hR,
    (le_add_of_nonneg_left (Probability.eventProb_nonneg _)).trans hR⟩

/-- Equation (17): if `receivedChiPrime` is `ε`-close to the encoding of `chiPrime` and the
averaged properness ZERO rejection probability is at most `η`, some shift has Line-5 distance and
ZERO rejection probability both at most `2ε + η`. -/
theorem algorithm8Corrected_exists_good_properness_shift
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator chiPrime : MvPolynomial (Fin (m + m)) F)
    (receivedChiPrime : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (certificate : (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (certificateLines : ((Fin ((m + m) + (m + m)) → F) ×
      (Fin ((m + m) + (m + m)) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    {epsilon eta : ℝ}
    (hclose :
      letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
      Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 3 =>
        receivedChiPrime p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 chiPrime)) p.2) ≤ epsilon)
    (hzero : algorithm8PropernessAverageZeroBound H basis zeta edgeIndicator
      receivedChiPrime certificate certificateLines eta) :
    algorithm8CorrectedGoodPropernessShift H basis zeta edgeIndicator chiPrime
      receivedChiPrime certificate certificateLines epsilon eta := by
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
    weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  unfold algorithm8PropernessAverageZeroBound at hzero
  unfold algorithm8CorrectedGoodPropernessShift
  obtain ⟨R, hR⟩ := algorithm8PropernessReceivedOracle_exists_good_R H basis zeta
    edgeIndicator chiPrime receivedChiPrime certificate certificateLines hclose hzero
  exact ⟨R, (le_add_of_nonneg_right (Probability.eventProb_nonneg _)).trans hR,
    (le_add_of_nonneg_left (Probability.eventProb_nonneg _)).trans hR⟩

end

end
end PCP.ABSSW
