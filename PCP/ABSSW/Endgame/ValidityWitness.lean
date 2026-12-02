import PCP.ABSSW.Endgame.ValiditySelection
import PCP.ABSSW.Endgame.FixedShiftMargins

/-!
# Corrected Algorithm 8: the validity shift and the hypotheses of ZERO soundness

This file defines `Algorithm8CorrectedOracleData.validityFixedShiftWitness`, the statement that
some self-correction shift `R` satisfies all hypotheses of
`algorithm8ValidityReceivedOracle_zero_soundness` with error bound `S`, and proves it from the
global rejection probability via Equation (18).
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- There is a shift `R` such that the validity certificate is within `S` of the degree-one
encoding of `MVal`, the Line-4 distance and the first ZERO rejection probability at `R` are at most
`S`, and the two threshold conditions of Theorem 6.1 hold both with the actual distance and
rejection probability at `R` and with `S`. -/
@[irreducible] def Algorithm8CorrectedOracleData.validityFixedShiftWitness
    {m m1 c t : ℕ} (d : ℕ) [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (chi : MvPolynomial (Fin m) F)
    (MVal : MvPolynomial (Fin (m + m)) F) (S : ℝ) : Prop :=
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
      D.valCertificate MVal) ≤ S ∧
    algorithm8ValidityReceivedDistance basis D.receivedChi chi R ≤ S ∧
    algorithm8ValidityZeroRejectMass H basis zeta D.receivedChi R
      D.valCertificate D.valCertificateLines ≤ S ∧
    2 * (algorithm8ValidityZeroRejectMass H basis zeta D.receivedChi R
        D.valCertificate D.valCertificateLines +
      newLCFixedPointFailureBound (F := F) c (4 * c * d)
        (algorithm8ValidityZeroRejectMass H basis zeta D.receivedChi R
          D.valCertificate D.valCertificateLines)
        (2 * algorithm8ValidityReceivedDistance basis D.receivedChi chi R)) <
      1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ) ∧
    2 * (algorithm8ValidityZeroRejectMass H basis zeta D.receivedChi R
        D.valCertificate D.valCertificateLines +
      newLCFixedPointFailureBound (F := F) c (4 * c * d)
        (algorithm8ValidityZeroRejectMass H basis zeta D.receivedChi R
          D.valCertificate D.valCertificateLines)
        (2 * algorithm8ValidityReceivedDistance basis D.receivedChi chi R) +
      2 * algorithm8ValidityReceivedDistance basis D.receivedChi chi R) <
      1 - ((max (4 * c * d) (12 * c * d) * H.card : ℕ) : ℝ) /
        (Fintype.card F : ℝ) ∧
    2 * (S + newLCFixedPointFailureBound (F := F)
      c (4 * c * d) S (2 * S)) <
      1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ) ∧
    2 * (S + newLCFixedPointFailureBound (F := F)
      c (4 * c * d) S (2 * S) + 2 * S) <
      1 - ((max (4 * c * d) (12 * c * d) * H.card : ℕ) : ℝ) /
        (Fintype.card F : ℝ)

/-- If some shift has Line-4 distance and first ZERO rejection probability at most `S`
(`validitySelectedWithin`), the certificate is within `B ≤ S` of the encoding of `MVal`, and the
two threshold conditions hold with `S`, then `validityFixedShiftWitness` holds with `S`. -/
theorem algorithm8Corrected_validityFixedShiftWitness_of_selectedWithin
    {m m1 c d t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (chi : MvPolynomial (Fin m) F) (MVal : MvPolynomial (Fin (m + m)) F)
    {B S : ℝ}
    (hselected : D.validitySelectedWithin H basis zeta chi S)
    (hcertificate :
      letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
      Probability.eventProb (zeroGridCertificateDegreeOneMismatch basis le_rfl
        D.valCertificate MVal) ≤ B)
    (hB : B ≤ S)
    (horigin : 2 * (S + newLCFixedPointFailureBound (F := F)
      c (4 * c * d) S (2 * S)) <
      1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ))
    (hgraph : 2 * (S + newLCFixedPointFailureBound (F := F)
      c (4 * c * d) S (2 * S) + 2 * S) <
      1 - ((max (4 * c * d) (12 * c * d) * H.card : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) :
    D.validityFixedShiftWitness d H basis zeta chi MVal S := by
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
  unfold Algorithm8CorrectedOracleData.validitySelectedWithin at hselected
  obtain ⟨R, hdistance, hreject⟩ := hselected
  obtain ⟨horigin', hgraph'⟩ :=
    algorithm8Corrected_validity_fixedShift_margins H basis zeta D.receivedChi
      chi R D.valCertificate D.valCertificateLines S hdistance hreject
      horigin hgraph
  unfold Algorithm8CorrectedOracleData.validityFixedShiftWitness
  exact ⟨R, hcertificate.trans hB, hdistance, hreject, horigin', hgraph',
    horigin, hgraph⟩

/-- `validityFixedShiftWitness` from the global rejection probability `G`: if `c + 1 < |F|`,
`D.receivedChi` is within `A` of the encoding of `chi`, the validity certificate is within `B` of
the encoding of `MVal`, `2A + G ≤ S`, `B ≤ S`, and the two threshold conditions hold with `S`,
then the witness exists. The shift is selected by Equation (18). -/
theorem algorithm8Corrected_validityFixedShiftWitness_of_globalRate
    {m m1 c d t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (chi : MvPolynomial (Fin m) F) (MVal : MvPolynomial (Fin (m + m)) F)
    {A B G S : ℝ} (hG : G = D.finiteGlobalRate H basis zeta)
    (hclose :
      letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
      Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 3 =>
        D.receivedChi p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 chi)) p.2) ≤ A)
    (hcertificate :
      letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
      Probability.eventProb (zeroGridCertificateDegreeOneMismatch basis le_rfl
        D.valCertificate MVal) ≤ B)
    (hselected : 2 * A + G ≤ S) (hB : B ≤ S)
    (horigin : 2 * (S + newLCFixedPointFailureBound (F := F)
      c (4 * c * d) S (2 * S)) <
      1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ))
    (hgraph : 2 * (S + newLCFixedPointFailureBound (F := F)
      c (4 * c * d) S (2 * S) + 2 * S) <
      1 - ((max (4 * c * d) (12 * c * d) * H.card : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) :
    D.validityFixedShiftWitness d H basis zeta chi MVal S := by
  apply algorithm8Corrected_validityFixedShiftWitness_of_selectedWithin
    H basis zeta D chi MVal
  · exact D.validitySelectedWithin_of_selectedAtRate H basis zeta chi A G S
      (algorithm8Corrected_validityShift_of_finiteGlobalRate H basis zeta D
        chi A G hG hclose (D.validityZeroMarginal_of_global hroom H basis zeta))
      hselected
  · exact hcertificate
  · exact hB
  · exact horigin
  · exact hgraph

end

end
end PCP.ABSSW
