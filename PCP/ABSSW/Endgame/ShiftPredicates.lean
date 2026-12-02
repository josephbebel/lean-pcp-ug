import PCP.ABSSW.Algorithm8.PropernessGlobal

/-!
# Corrected Algorithm 8: statements about the self-correction shift

This file defines four `@[irreducible]` propositions used in the shift selection of
Equations (18) and (17): for validity and for properness, the hypothesis that the ZERO rejection
probability averaged over the shift `R` is at most `η`, and the conclusion that some shift `R` has
both distance and rejection probability at most `2ε + η`.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- The average over the shift `R` of the first (validity) ZERO rejection probability
`algorithm8ValidityZeroRejectMass` is at most `η`. -/
@[irreducible] def algorithm8ValidityAverageZeroBound
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (certificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (certificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (eta : ℝ) : Prop :=
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  Probability.avg (algorithm8ValidityZeroRejectMass H basis zeta receivedChi ·
    certificate certificateLines) ≤ eta

/-- Some shift `R` has Line-4 distance (relative to `chi`) and first ZERO rejection probability
both at most `2ε + η`; the conclusion of the shift selection after Equation (18). -/
@[irreducible] def algorithm8CorrectedGoodValidityShift
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chi : MvPolynomial (Fin m) F)
    (certificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (certificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (epsilon eta : ℝ) : Prop :=
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  ∃ R : DegreeHadamardQuery t 3,
    algorithm8ValidityReceivedDistance basis receivedChi chi R ≤ 2 * epsilon + eta ∧
    algorithm8ValidityZeroRejectMass H basis zeta receivedChi R certificate certificateLines ≤
      2 * epsilon + eta

/-- The average over the shift `R` of the Line-9 (properness) ZERO rejection probability
`algorithm8PropernessZeroRejectMass` is at most `η`. -/
@[irreducible] def algorithm8PropernessAverageZeroBound
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (receivedChiPrime : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (certificate : (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (certificateLines : ((Fin ((m + m) + (m + m)) → F) ×
      (Fin ((m + m) + (m + m)) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (eta : ℝ) : Prop :=
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
    weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  Probability.avg (algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator
    receivedChiPrime · certificate certificateLines) ≤ eta

/-- Some shift `R` has Line-5 distance (relative to `chiPrime`) and Line-9 ZERO rejection
probability both at most `2ε + η`; the conclusion of the shift selection for Equation (17). -/
@[irreducible] def algorithm8CorrectedGoodPropernessShift
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator chiPrime : MvPolynomial (Fin (m + m)) F)
    (receivedChiPrime : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (certificate : (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (certificateLines : ((Fin ((m + m) + (m + m)) → F) ×
      (Fin ((m + m) + (m + m)) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (epsilon eta : ℝ) : Prop :=
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
    weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  ∃ R : DegreeHadamardQuery t 3,
    algorithm8PropernessReceivedDistance basis edgeIndicator chiPrime receivedChiPrime R ≤
      2 * epsilon + eta ∧
    algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator receivedChiPrime R
      certificate certificateLines ≤ 2 * epsilon + eta

end

end
end PCP.ABSSW
