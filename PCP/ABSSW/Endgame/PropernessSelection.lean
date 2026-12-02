import PCP.ABSSW.Endgame.FiniteParameters
import PCP.ABSSW.Algorithm8.PropernessZeroSoundness

/-!
# Corrected Algorithm 8: selecting a properness shift

In the soundness proof of corrected Algorithm 8 (Section 7 of ABSSW, ECCC TR26-134), the
averaged Line-5 ZERO bound for the properness certificate is stated at a named rate `G`, and an
averaging argument then selects one shift `R` at which both the received distance and the ZERO
rejection mass are at most `2 A + G`.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- The Line-5 averaged ZERO bound for the properness certificate of `D`
(`algorithm8PropernessZeroRejectMassAvgBound`): the ZERO rejection mass, averaged over the
shift, is at most the rejection rate of corrected Algorithm 8. It holds whenever `c + 1 < |F|`
(`propernessZeroMarginal_of_global`). -/
@[irreducible] def Algorithm8CorrectedOracleData.propernessZeroMarginal
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t) : Prop :=
  algorithm8PropernessZeroRejectMassAvgBound H basis zeta D.receivedChi
    D.chiLines D.valCertificate D.valCertificateLines D.edgeIndicator
    D.colorDifference D.colorDifferenceLines D.propernessCertificate
    D.propernessCertificateLines

theorem Algorithm8CorrectedOracleData.propernessZeroMarginal_of_global
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t) :
    D.propernessZeroMarginal H basis zeta := by
  unfold Algorithm8CorrectedOracleData.propernessZeroMarginal
  exact algorithm8PropernessZeroRejectMass_avg_le_correctedGlobal hroom H basis
    zeta D.receivedChi D.chiLines D.valCertificate D.valCertificateLines
    D.edgeIndicator D.colorDifference D.colorDifferenceLines
    D.propernessCertificate D.propernessCertificateLines

/-- The Line-5 averaged ZERO bound at a named scalar rate: the ZERO rejection mass of the
properness certificate, averaged over the shift `R`, is at most `G`. -/
@[irreducible] def Algorithm8CorrectedOracleData.propernessZeroMarginalAtRate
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
  Probability.avg (algorithm8PropernessZeroRejectMass H basis zeta D.edgeIndicator
    D.colorDifference · D.propernessCertificate D.propernessCertificateLines) ≤ G

theorem algorithm8Corrected_propernessAverageZeroBound_of_finiteGlobalRate
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (hzero : D.propernessZeroMarginal H basis zeta) :
    D.propernessZeroMarginalAtRate H basis zeta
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
  unfold Algorithm8CorrectedOracleData.propernessZeroMarginal at hzero
  unfold algorithm8PropernessZeroRejectMassAvgBound at hzero
  unfold Algorithm8CorrectedOracleData.propernessZeroMarginalAtRate
  rw [Algorithm8CorrectedOracleData.finiteGlobalRate,
    Algorithm8CorrectedOracleData.globalRate,
    Algorithm8CorrectedOracleData.globalRejectEvent]
  simpa only using hzero

theorem Algorithm8CorrectedOracleData.propernessZeroMarginalAtRate_of_eq
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t) (G : ℝ)
    (hG : G = D.finiteGlobalRate H basis zeta)
    (hzero : D.propernessZeroMarginalAtRate H basis zeta
      (D.finiteGlobalRate H basis zeta)) :
    D.propernessZeroMarginalAtRate H basis zeta G := by
  rw [hG]
  exact hzero

/-- There is a shift `R` at which both the properness received distance (relative to `chiPrime`)
and the properness ZERO rejection mass are at most `2 * A + G`. -/
@[irreducible] def Algorithm8CorrectedOracleData.propernessSelectedAtRate
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (chiPrime : MvPolynomial (Fin (m + m)) F) (A G : ℝ) : Prop :=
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
    algorithm8PropernessReceivedDistance basis D.edgeIndicator chiPrime
      D.colorDifference R ≤ 2 * A + G ∧
    algorithm8PropernessZeroRejectMass H basis zeta D.edgeIndicator
      D.colorDifference R D.propernessCertificate D.propernessCertificateLines ≤
      2 * A + G

theorem algorithm8Corrected_propernessShift_of_namedMarginal
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (chiPrime : MvPolynomial (Fin (m + m)) F) (A G : ℝ)
    (hclose : letI : Fintype (DegreeHadamardQuery t 3) :=
      degreeHadamardQueryFintype t 3
      Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 3 =>
        D.colorDifference p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 chiPrime)) p.2) ≤ A)
    (hzero : D.propernessZeroMarginalAtRate H basis zeta G) :
    D.propernessSelectedAtRate H basis zeta chiPrime A G := by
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
  unfold Algorithm8CorrectedOracleData.propernessZeroMarginalAtRate at hzero
  unfold Algorithm8CorrectedOracleData.propernessSelectedAtRate
  obtain ⟨R, hR⟩ := exists_common_good_of_avg_bounds
    (algorithm8PropernessReceivedDistance basis D.edgeIndicator chiPrime D.colorDifference)
    (algorithm8PropernessZeroRejectMass H basis zeta D.edgeIndicator
      D.colorDifference · D.propernessCertificate D.propernessCertificateLines)
    (algorithm8PropernessReceivedDistance_avg_le_two basis D.edgeIndicator chiPrime
      D.colorDifference hclose) hzero
  exact ⟨R, (le_add_of_nonneg_right (Probability.eventProb_nonneg _)).trans hR,
    (le_add_of_nonneg_left (Probability.eventProb_nonneg _)).trans hR⟩

theorem algorithm8Corrected_propernessShift_of_finiteGlobalRate
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (chiPrime : MvPolynomial (Fin (m + m)) F) (A G : ℝ)
    (hG : G = D.finiteGlobalRate H basis zeta)
    (hclose : letI : Fintype (DegreeHadamardQuery t 3) :=
      degreeHadamardQueryFintype t 3
      Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 3 =>
        D.colorDifference p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 chiPrime)) p.2) ≤ A)
    (hzero : D.propernessZeroMarginal H basis zeta) :
    D.propernessSelectedAtRate H basis zeta chiPrime A G := by
  exact algorithm8Corrected_propernessShift_of_namedMarginal H basis zeta D
    chiPrime A G hclose
    (D.propernessZeroMarginalAtRate_of_eq H basis zeta G hG
      (algorithm8Corrected_propernessAverageZeroBound_of_finiteGlobalRate H
        basis zeta D hzero))

/-- There is a properness shift `R` at which both the received distance (relative to `chiPrime`)
and the ZERO rejection mass are at most the common budget `S`. -/
@[irreducible] def Algorithm8CorrectedOracleData.propernessSelectedWithin
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (chiPrime : MvPolynomial (Fin (m + m)) F) (S : ℝ) : Prop :=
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
    algorithm8PropernessReceivedDistance basis D.edgeIndicator chiPrime
      D.colorDifference R ≤ S ∧
    algorithm8PropernessZeroRejectMass H basis zeta D.edgeIndicator
      D.colorDifference R D.propernessCertificate
        D.propernessCertificateLines ≤ S

theorem Algorithm8CorrectedOracleData.propernessSelectedWithin_of_selectedAtRate
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (chiPrime : MvPolynomial (Fin (m + m)) F) (A G S : ℝ)
    (hshift : D.propernessSelectedAtRate H basis zeta chiPrime A G)
    (hselected : 2 * A + G ≤ S) :
    D.propernessSelectedWithin H basis zeta chiPrime S := by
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
  unfold Algorithm8CorrectedOracleData.propernessSelectedAtRate at hshift
  unfold Algorithm8CorrectedOracleData.propernessSelectedWithin
  obtain ⟨R, hdistance, hreject⟩ := hshift
  exact ⟨R, hdistance.trans hselected, hreject.trans hselected⟩

end

end
end PCP.ABSSW
