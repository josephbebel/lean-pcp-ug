import PCP.ABSSW.Endgame.PropernessSelection
import PCP.ABSSW.Endgame.FixedShiftMargins

/-!
# Corrected Algorithm 8: the properness shift and the hypotheses of ZERO soundness

This file defines `Algorithm8CorrectedOracleData.propernessFixedShiftWitness`, the statement that
some self-correction shift `R` satisfies all hypotheses of
`algorithm8PropernessReceivedOracle_zero_soundness` with error bound `S`, and proves it from the
global rejection probability via Equation (17).
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- There is a shift `R` such that the properness certificate is within `S` of the degree-one
encoding of `MProp`, the Line-5 distance and the Line-9 ZERO rejection probability at `R` are at
most `S`, and the two threshold conditions of Theorem 6.1 hold both with the actual distance and
rejection probability at `R` and with `S`. -/
@[irreducible] def Algorithm8CorrectedOracleData.propernessFixedShiftWitness
    {m m1 c t : ℕ} (d edgeDegree : ℕ) [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (chiPrime : MvPolynomial (Fin (m + m)) F)
    (MProp : MvPolynomial (Fin ((m + m) + (m + m))) F) (S : ℝ) : Prop :=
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
    Probability.eventProb (zeroGridCertificateDegreeOneMismatch basis le_rfl
      D.propernessCertificate MProp) ≤ S ∧
    algorithm8PropernessReceivedDistance basis D.edgeIndicator chiPrime
      D.colorDifference R ≤ S ∧
    algorithm8PropernessZeroRejectMass H basis zeta D.edgeIndicator
      D.colorDifference R D.propernessCertificate
        D.propernessCertificateLines ≤ S ∧
    2 * (algorithm8PropernessZeroRejectMass H basis zeta D.edgeIndicator
        D.colorDifference R D.propernessCertificate D.propernessCertificateLines +
      newLCFixedPointFailureBound (F := F) c (4 * c * d)
        (algorithm8PropernessZeroRejectMass H basis zeta D.edgeIndicator
          D.colorDifference R D.propernessCertificate D.propernessCertificateLines)
        (2 * algorithm8PropernessReceivedDistance basis D.edgeIndicator chiPrime
          D.colorDifference R)) <
      1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ) ∧
    2 * (algorithm8PropernessZeroRejectMass H basis zeta D.edgeIndicator
        D.colorDifference R D.propernessCertificate D.propernessCertificateLines +
      newLCFixedPointFailureBound (F := F) c (4 * c * d)
        (algorithm8PropernessZeroRejectMass H basis zeta D.edgeIndicator
          D.colorDifference R D.propernessCertificate D.propernessCertificateLines)
        (2 * algorithm8PropernessReceivedDistance basis D.edgeIndicator chiPrime
          D.colorDifference R) +
      2 * algorithm8PropernessReceivedDistance basis D.edgeIndicator chiPrime
        D.colorDifference R) <
      1 - ((max (4 * c * d) (edgeDegree + 12 * c * d) * H.card : ℕ) : ℝ) /
        (Fintype.card F : ℝ) ∧
    2 * (S + newLCFixedPointFailureBound (F := F)
      c (4 * c * d) S (2 * S)) <
      1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ) ∧
    2 * (S + newLCFixedPointFailureBound (F := F)
      c (4 * c * d) S (2 * S) + 2 * S) <
      1 - ((max (4 * c * d) (edgeDegree + 12 * c * d) * H.card : ℕ) : ℝ) /
        (Fintype.card F : ℝ)

/-- If some shift has Line-5 distance and Line-9 rejection probability at most `S`
(`propernessSelectedWithin`), the certificate is within `B ≤ S` of the encoding of `MProp`, and
the two threshold conditions hold with `S`, then `propernessFixedShiftWitness` holds with `S`. -/
theorem algorithm8Corrected_propernessFixedShiftWitness_of_selectedWithin
    {m m1 c d edgeDegree t : ℕ} [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (chiPrime : MvPolynomial (Fin (m + m)) F)
    (MProp : MvPolynomial (Fin ((m + m) + (m + m))) F)
    {B S : ℝ}
    (hselected : D.propernessSelectedWithin H basis zeta chiPrime S)
    (hcertificate :
      letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
      Probability.eventProb (zeroGridCertificateDegreeOneMismatch basis le_rfl
        D.propernessCertificate MProp) ≤ B)
    (hB : B ≤ S)
    (horigin : 2 * (S + newLCFixedPointFailureBound (F := F)
      c (4 * c * d) S (2 * S)) <
      1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ))
    (hgraph : 2 * (S + newLCFixedPointFailureBound (F := F)
      c (4 * c * d) S (2 * S) + 2 * S) <
      1 - ((max (4 * c * d) (edgeDegree + 12 * c * d) * H.card : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) :
    D.propernessFixedShiftWitness d edgeDegree H basis zeta chiPrime MProp S := by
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
  unfold Algorithm8CorrectedOracleData.propernessSelectedWithin at hselected
  obtain ⟨R, hdistance, hreject⟩ := hselected
  obtain ⟨horigin', hgraph'⟩ :=
    algorithm8Corrected_properness_fixedShift_margins (edgeDegree := edgeDegree)
      H basis zeta D.edgeIndicator chiPrime D.colorDifference R
      D.propernessCertificate D.propernessCertificateLines S hdistance hreject
      horigin hgraph
  unfold Algorithm8CorrectedOracleData.propernessFixedShiftWitness
  exact ⟨R, hcertificate.trans hB, hdistance, hreject, horigin', hgraph',
    horigin, hgraph⟩

/-- `propernessFixedShiftWitness` from the global rejection probability `G`: if `c + 1 < |F|`,
`D.colorDifference` is within `A` of the encoding of `chiPrime`, the properness certificate is
within `B` of the encoding of `MProp`, `2A + G ≤ S`, `B ≤ S`, and the two threshold conditions
hold with `S`, then the witness exists. The shift is selected by Equation (17). -/
theorem algorithm8Corrected_propernessFixedShiftWitness_of_globalRate
    {m m1 c d edgeDegree t : ℕ} [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (chiPrime : MvPolynomial (Fin (m + m)) F)
    (MProp : MvPolynomial (Fin ((m + m) + (m + m))) F)
    {A B G S : ℝ} (hG : G = D.finiteGlobalRate H basis zeta)
    (hclose :
      letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
      Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 3 =>
        D.colorDifference p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 chiPrime)) p.2) ≤ A)
    (hcertificate :
      letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
      Probability.eventProb (zeroGridCertificateDegreeOneMismatch basis le_rfl
        D.propernessCertificate MProp) ≤ B)
    (hselected : 2 * A + G ≤ S) (hB : B ≤ S)
    (horigin : 2 * (S + newLCFixedPointFailureBound (F := F)
      c (4 * c * d) S (2 * S)) <
      1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ))
    (hgraph : 2 * (S + newLCFixedPointFailureBound (F := F)
      c (4 * c * d) S (2 * S) + 2 * S) <
      1 - ((max (4 * c * d) (edgeDegree + 12 * c * d) * H.card : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) :
    D.propernessFixedShiftWitness d edgeDegree H basis zeta chiPrime MProp S := by
  apply algorithm8Corrected_propernessFixedShiftWitness_of_selectedWithin
    H basis zeta D chiPrime MProp
  · exact D.propernessSelectedWithin_of_selectedAtRate H basis zeta chiPrime
      A G S
      (algorithm8Corrected_propernessShift_of_finiteGlobalRate H basis zeta D
        chiPrime A G hG hclose
        (D.propernessZeroMarginal_of_global hroom H basis zeta))
      hselected
  · exact hcertificate
  · exact hB
  · exact horigin
  · exact hgraph

end

end
end PCP.ABSSW
