import PCP.ABSSW.Endgame.FiniteParameters
import PCP.ABSSW.Endgame.ShiftSelections

/-!
# Corrected Algorithm 8: selecting the validity shift from the global rate

This file derives the shift selection of Equation (18) for corrected Algorithm 8 from the global
rejection probability `G = D.finiteGlobalRate H basis zeta`: the average over the shift of the
first ZERO rejection probability (on the Line-4 word) is at most `G`, so if `D.receivedChi` is
within `A` of the encoding of `chi`, some shift has Line-4 distance and ZERO rejection probability
at most `2A + G`.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- For the oracle data `D`, the average over the shift of the first ZERO rejection probability is
at most the global rejection probability of corrected Algorithm 8
(`algorithm8ValidityZeroRejectMassAvgBound`). -/
@[irreducible] def Algorithm8CorrectedOracleData.validityZeroMarginal
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t) : Prop :=
  algorithm8ValidityZeroRejectMassAvgBound H basis zeta D.receivedChi
    D.chiLines D.valCertificate D.valCertificateLines D.colorDifference
    D.colorDifferenceLines D.propernessCertificate D.propernessCertificateLines
    (fun R => algorithm8PropernessReceivedOracle basis D.edgeIndicator
      D.colorDifference R)

/-- If `c + 1 < |F|`, `validityZeroMarginal` holds: the first ZERO test is one of the tests of
corrected Algorithm 8, so its averaged rejection probability is at most the global one. -/
theorem Algorithm8CorrectedOracleData.validityZeroMarginal_of_global
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t) :
    D.validityZeroMarginal H basis zeta := by
  unfold Algorithm8CorrectedOracleData.validityZeroMarginal
  exact algorithm8ValidityZeroRejectMass_avg_le_correctedGlobal hroom H basis
    zeta D.receivedChi D.chiLines D.valCertificate D.valCertificateLines
    D.colorDifference D.colorDifferenceLines D.propernessCertificate
    D.propernessCertificateLines
    (fun R => algorithm8PropernessReceivedOracle basis D.edgeIndicator
      D.colorDifference R)

/-- The average over the shift of the first ZERO rejection probability, on the Line-4 word of
`D.receivedChi` and the certificate `M_Val`, is at most `G`. -/
@[irreducible] def Algorithm8CorrectedOracleData.validityZeroMarginalAtRate
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t) (G : ℝ) : Prop :=
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (Algorithm8OtherSample (F := F) m m1 c t) :=
    algorithm8OtherSampleFintype m m1 c t
  letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
    weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  Probability.avg (algorithm8ValidityZeroRejectMass H basis zeta D.receivedChi ·
    D.valCertificate D.valCertificateLines) ≤ G

/-- `validityZeroMarginal` implies `validityZeroMarginalAtRate` at `G = D.finiteGlobalRate`. -/
theorem algorithm8Corrected_validityAverageZeroBound_of_finiteGlobalRate
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (hzero : D.validityZeroMarginal H basis zeta) :
    D.validityZeroMarginalAtRate H basis zeta
      (D.finiteGlobalRate H basis zeta) := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (Algorithm8OtherSample (F := F) m m1 c t) :=
    algorithm8OtherSampleFintype m m1 c t
  letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
    weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  unfold Algorithm8CorrectedOracleData.validityZeroMarginal at hzero
  unfold algorithm8ValidityZeroRejectMassAvgBound at hzero
  unfold Algorithm8CorrectedOracleData.validityZeroMarginalAtRate
  rw [Algorithm8CorrectedOracleData.finiteGlobalRate,
    Algorithm8CorrectedOracleData.globalRate,
    Algorithm8CorrectedOracleData.globalRejectEvent]
  simpa only using hzero

/-- `validityZeroMarginalAtRate` at `D.finiteGlobalRate` gives it at any `G` equal to that rate. -/
theorem Algorithm8CorrectedOracleData.validityZeroMarginalAtRate_of_eq
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t) (G : ℝ)
    (hG : G = D.finiteGlobalRate H basis zeta)
    (hzero : D.validityZeroMarginalAtRate H basis zeta
      (D.finiteGlobalRate H basis zeta)) :
    D.validityZeroMarginalAtRate H basis zeta G := by
  rw [hG]
  exact hzero

/-- Some shift `R` has Line-4 distance (relative to `chi`) and first ZERO rejection probability
both at most `2A + G`. -/
@[irreducible] def Algorithm8CorrectedOracleData.validitySelectedAtRate
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (chi : MvPolynomial (Fin m) F) (A G : ℝ) : Prop :=
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (Algorithm8OtherSample (F := F) m m1 c t) :=
    algorithm8OtherSampleFintype m m1 c t
  letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
    weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  ∃ R : DegreeHadamardQuery t 3,
    algorithm8ValidityReceivedDistance basis D.receivedChi chi R ≤ 2 * A + G ∧
    algorithm8ValidityZeroRejectMass H basis zeta D.receivedChi R
      D.valCertificate D.valCertificateLines ≤ 2 * A + G

/-- Equation (18): if `D.receivedChi` is within `A` of the encoding of `chi` and
`validityZeroMarginalAtRate` holds at `G`, then `validitySelectedAtRate` holds with `A` and `G`. -/
theorem algorithm8Corrected_validityShift_of_namedMarginal
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (chi : MvPolynomial (Fin m) F) (A G : ℝ)
    (hclose :
      letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
      Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 3 =>
        D.receivedChi p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 chi)) p.2) ≤ A)
    (hzero : D.validityZeroMarginalAtRate H basis zeta G) :
    D.validitySelectedAtRate H basis zeta chi A G := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (Algorithm8OtherSample (F := F) m m1 c t) :=
    algorithm8OtherSampleFintype m m1 c t
  letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
    weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  unfold Algorithm8CorrectedOracleData.validityZeroMarginalAtRate at hzero
  unfold Algorithm8CorrectedOracleData.validitySelectedAtRate
  obtain ⟨R, hR⟩ := algorithm8ValidityReceivedDistance_exists_common_good basis
    D.receivedChi chi
    (algorithm8ValidityZeroRejectMass H basis zeta D.receivedChi ·
      D.valCertificate D.valCertificateLines) hclose hzero
  exact ⟨R, (le_add_of_nonneg_right (Probability.eventProb_nonneg _)).trans hR,
    (le_add_of_nonneg_left (Probability.eventProb_nonneg _)).trans hR⟩

/-- Equation (18) at the global rate: if `G = D.finiteGlobalRate H basis zeta`,
`D.receivedChi` is within `A` of the encoding of `chi`, and `validityZeroMarginal` holds (see
`validityZeroMarginal_of_global`), some shift has Line-4 distance and first ZERO rejection
probability at most `2A + G`. -/
theorem algorithm8Corrected_validityShift_of_finiteGlobalRate
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (chi : MvPolynomial (Fin m) F) (A G : ℝ)
    (hG : G = D.finiteGlobalRate H basis zeta)
    (hclose :
      letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
      Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 3 =>
        D.receivedChi p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 chi)) p.2) ≤ A)
    (hzero : D.validityZeroMarginal H basis zeta) :
    D.validitySelectedAtRate H basis zeta chi A G := by
  exact algorithm8Corrected_validityShift_of_namedMarginal H basis zeta D chi A G
    hclose
    (D.validityZeroMarginalAtRate_of_eq H basis zeta G hG
      (algorithm8Corrected_validityAverageZeroBound_of_finiteGlobalRate H basis
        zeta D hzero))

/-- Some shift `R` has Line-4 distance (relative to `chi`) and first ZERO rejection probability
both at most `S`. -/
@[irreducible] def Algorithm8CorrectedOracleData.validitySelectedWithin
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (chi : MvPolynomial (Fin m) F) (S : ℝ) : Prop :=
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (Algorithm8OtherSample (F := F) m m1 c t) :=
    algorithm8OtherSampleFintype m m1 c t
  letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
    weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  ∃ R : DegreeHadamardQuery t 3,
    algorithm8ValidityReceivedDistance basis D.receivedChi chi R ≤ S ∧
    algorithm8ValidityZeroRejectMass H basis zeta D.receivedChi R
      D.valCertificate D.valCertificateLines ≤ S

/-- `validitySelectedAtRate` with `A`, `G` implies `validitySelectedWithin` with any
`S ≥ 2A + G`. -/
theorem Algorithm8CorrectedOracleData.validitySelectedWithin_of_selectedAtRate
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (chi : MvPolynomial (Fin m) F) (A G S : ℝ)
    (hshift : D.validitySelectedAtRate H basis zeta chi A G)
    (hselected : 2 * A + G ≤ S) :
    D.validitySelectedWithin H basis zeta chi S := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (Algorithm8OtherSample (F := F) m m1 c t) :=
    algorithm8OtherSampleFintype m m1 c t
  letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
    weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  unfold Algorithm8CorrectedOracleData.validitySelectedAtRate at hshift
  unfold Algorithm8CorrectedOracleData.validitySelectedWithin
  obtain ⟨R, hdistance, hreject⟩ := hshift
  exact ⟨R, hdistance.trans hselected, hreject.trans hselected⟩

end

end
end PCP.ABSSW
