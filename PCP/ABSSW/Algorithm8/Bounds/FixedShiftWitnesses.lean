import Probability.Average.Basic
import Probability.Events.Basic
import PCP.ABSSW.Algorithm8.Corrected.RecoveredClaim
import PCP.ABSSW.Endgame.ShiftSelections
import PCP.ABSSW.Endgame.FixedShiftMargins
import PCP.ABSSW.Endgame.ValiditySelection
import PCP.ABSSW.Endgame.PropernessSelection

/-!
# Corrected Algorithm 8 fixed-shift witnesses

These lemmas transport selected validity and properness costs through the exact
ZERO margins. The properness wrapper starts from the corrected global rejection rate.
-/

namespace PCP.ABSSW

noncomputable section

variable {F : Type*} [Field F]

/-- Validity's selected shift and the five bounds passed to ZERO soundness. -/
@[irreducible] def algorithm8CorrectedValidityFixedShiftWitness
    {m m1 c t : ℕ} (d : ℕ) [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chi : MvPolynomial (Fin m) F)
    (certificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (certificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (MVal : MvPolynomial (Fin (m + m)) F) (S : ℝ) : Prop :=
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  ∃ R,
    Probability.eventProb (zeroGridCertificateDegreeOneMismatch basis le_rfl
      certificate MVal) ≤ S ∧
    algorithm8ValidityReceivedDistance basis receivedChi chi R ≤ S ∧
    algorithm8ValidityZeroRejectMass H basis zeta receivedChi R certificate
      certificateLines ≤ S ∧
    2 * (algorithm8ValidityZeroRejectMass H basis zeta receivedChi R certificate
        certificateLines + newLCFixedPointFailureBound (F := F) c (4 * c * d)
          (algorithm8ValidityZeroRejectMass H basis zeta receivedChi R certificate
            certificateLines)
          (2 * algorithm8ValidityReceivedDistance basis receivedChi chi R)) <
      1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ) ∧
    2 * (algorithm8ValidityZeroRejectMass H basis zeta receivedChi R certificate
        certificateLines + newLCFixedPointFailureBound (F := F) c (4 * c * d)
          (algorithm8ValidityZeroRejectMass H basis zeta receivedChi R certificate
            certificateLines)
          (2 * algorithm8ValidityReceivedDistance basis receivedChi chi R) +
        2 * algorithm8ValidityReceivedDistance basis receivedChi chi R) <
      1 - ((max (4 * c * d) (12 * c * d) * H.card : ℕ) : ℝ) /
        (Fintype.card F : ℝ)

/-- Properness's selected shift and the five bounds passed to ZERO soundness. -/
@[irreducible] def algorithm8CorrectedPropernessFixedShiftWitness
    {m m1 c t : ℕ} (d edgeDegree : ℕ) [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator chiPrime : MvPolynomial (Fin (m + m)) F)
    (receivedChiPrime : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (certificate : (Fin ((m + m) + (m + m)) → F) →
      DegreeHadamardQuery t 1 → ZMod 2)
    (certificateLines : ((Fin ((m + m) + (m + m)) → F) ×
      (Fin ((m + m) + (m + m)) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (MProp : MvPolynomial (Fin ((m + m) + (m + m))) F) (S : ℝ) : Prop :=
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
    weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  ∃ R,
    Probability.eventProb (zeroGridCertificateDegreeOneMismatch basis le_rfl
      certificate MProp) ≤ S ∧
    algorithm8PropernessReceivedDistance basis edgeIndicator chiPrime
      receivedChiPrime R ≤ S ∧
    algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator
      receivedChiPrime R certificate certificateLines ≤ S ∧
    2 * (algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator
        receivedChiPrime R certificate certificateLines +
      newLCFixedPointFailureBound (F := F) c (4 * c * d)
        (algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator
          receivedChiPrime R certificate certificateLines)
        (2 * algorithm8PropernessReceivedDistance basis edgeIndicator chiPrime
          receivedChiPrime R)) <
      1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ) ∧
    2 * (algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator
        receivedChiPrime R certificate certificateLines +
      newLCFixedPointFailureBound (F := F) c (4 * c * d)
        (algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator
          receivedChiPrime R certificate certificateLines)
        (2 * algorithm8PropernessReceivedDistance basis edgeIndicator chiPrime
          receivedChiPrime R) +
      2 * algorithm8PropernessReceivedDistance basis edgeIndicator chiPrime
        receivedChiPrime R) <
      1 - ((max (4 * c * d) (edgeDegree + 12 * c * d) * H.card : ℕ) : ℝ) /
        (Fintype.card F : ℝ)

/-- Assemble validity's five deterministic ZERO hypotheses at a fixed shift. -/
theorem algorithm8CorrectedValidityFixedShiftWitness_of
    {m m1 c d t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chi : MvPolynomial (Fin m) F)
    (certificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (certificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (MVal : MvPolynomial (Fin (m + m)) F) (S : ℝ)
    (R : DegreeHadamardQuery t 3)
    (hcertificate :
      letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
      Probability.eventProb (zeroGridCertificateDegreeOneMismatch basis le_rfl
        certificate MVal) ≤ S)
    (hdistance :
      letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
      letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
      algorithm8ValidityReceivedDistance basis receivedChi chi R ≤ S)
    (hreject :
      letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
      letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
        weightedNewLCTestSampleFintype (m + m) m1 c t 1
      letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
        dsimp [zeroGridSample]
        infer_instance
      algorithm8ValidityZeroRejectMass H basis zeta receivedChi R certificate
        certificateLines ≤ S)
    (horigin :
      letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
      letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
        weightedNewLCTestSampleFintype (m + m) m1 c t 1
      letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
        dsimp [zeroGridSample]
        infer_instance
      2 * (algorithm8ValidityZeroRejectMass H basis zeta receivedChi R certificate
          certificateLines + newLCFixedPointFailureBound (F := F) c (4 * c * d)
            (algorithm8ValidityZeroRejectMass H basis zeta receivedChi R certificate
              certificateLines)
            (2 * algorithm8ValidityReceivedDistance basis receivedChi chi R)) <
        1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ))
    (hgraph :
      letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
      letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
        weightedNewLCTestSampleFintype (m + m) m1 c t 1
      letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
        dsimp [zeroGridSample]
        infer_instance
      2 * (algorithm8ValidityZeroRejectMass H basis zeta receivedChi R certificate
          certificateLines + newLCFixedPointFailureBound (F := F) c (4 * c * d)
            (algorithm8ValidityZeroRejectMass H basis zeta receivedChi R certificate
              certificateLines)
            (2 * algorithm8ValidityReceivedDistance basis receivedChi chi R) +
          2 * algorithm8ValidityReceivedDistance basis receivedChi chi R) <
        1 - ((max (4 * c * d) (12 * c * d) * H.card : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) :
    algorithm8CorrectedValidityFixedShiftWitness d H basis zeta receivedChi chi
      certificate certificateLines MVal S := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  unfold algorithm8CorrectedValidityFixedShiftWitness
  exact ⟨R, hcertificate, hdistance, hreject, horigin, hgraph⟩

/-- Select validity's common-good shift and transport its bounds. -/
theorem algorithm8Corrected_validity_fixedShift_of_bounds
    {m m1 c d t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chi : MvPolynomial (Fin m) F)
    (certificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (certificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (MVal : MvPolynomial (Fin (m + m)) F) {A B G S : ℝ}
    (hclose :
      letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
      Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 3 =>
        receivedChi p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 chi)) p.2) ≤ A)
    (hcertificate :
      letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
      Probability.eventProb (zeroGridCertificateDegreeOneMismatch basis le_rfl
        certificate MVal) ≤ B)
    (hzero : algorithm8ValidityAverageZeroBound H basis zeta receivedChi
      certificate certificateLines G)
    (hselected : 2 * A + G ≤ S) (hB : B ≤ S)
    (horigin : 2 * (S + newLCFixedPointFailureBound (F := F)
      c (4 * c * d) S (2 * S)) <
      1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ))
    (hgraph : 2 * (S + newLCFixedPointFailureBound (F := F)
      c (4 * c * d) S (2 * S) + 2 * S) <
      1 - ((max (4 * c * d) (12 * c * d) * H.card : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) :
    algorithm8CorrectedValidityFixedShiftWitness d H basis zeta receivedChi
      chi certificate certificateLines MVal S := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  have hshift := algorithm8Corrected_exists_good_validity_shift H basis zeta
    receivedChi chi certificate certificateLines hclose hzero
  unfold algorithm8CorrectedGoodValidityShift at hshift
  obtain ⟨R, hdistance, hreject⟩ := hshift
  have hdistance' := hdistance.trans hselected
  have hreject' := hreject.trans hselected
  obtain ⟨horigin', hgraph'⟩ :=
    algorithm8Corrected_validity_fixedShift_margins H basis zeta receivedChi
      chi R certificate certificateLines S hdistance' hreject' horigin hgraph
  exact algorithm8CorrectedValidityFixedShiftWitness_of H basis zeta receivedChi
    chi certificate certificateLines MVal S R (hcertificate.trans hB)
    hdistance' hreject' horigin' hgraph'

/-- Select properness's common-good shift and transport its bounds. -/
theorem algorithm8Corrected_properness_fixedShift_of_bounds
    {m m1 c d edgeDegree t : ℕ} [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator chiPrime : MvPolynomial (Fin (m + m)) F)
    (receivedChiPrime : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (certificate : (Fin ((m + m) + (m + m)) → F) →
      DegreeHadamardQuery t 1 → ZMod 2)
    (certificateLines : ((Fin ((m + m) + (m + m)) → F) ×
      (Fin ((m + m) + (m + m)) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (MProp : MvPolynomial (Fin ((m + m) + (m + m))) F) {A B G S : ℝ}
    (hclose :
      letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
      Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 3 =>
        receivedChiPrime p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 chiPrime)) p.2) ≤ A)
    (hcertificate :
      letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
      Probability.eventProb (zeroGridCertificateDegreeOneMismatch basis le_rfl
        certificate MProp) ≤ B)
    (hzero : algorithm8PropernessAverageZeroBound H basis zeta edgeIndicator
      receivedChiPrime certificate certificateLines G)
    (hselected : 2 * A + G ≤ S) (hB : B ≤ S)
    (horigin : 2 * (S + newLCFixedPointFailureBound (F := F)
      c (4 * c * d) S (2 * S)) <
      1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ))
    (hgraph : 2 * (S + newLCFixedPointFailureBound (F := F)
      c (4 * c * d) S (2 * S) + 2 * S) <
      1 - ((max (4 * c * d) (edgeDegree + 12 * c * d) * H.card : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) :
    algorithm8CorrectedPropernessFixedShiftWitness d edgeDegree H basis zeta
      edgeIndicator chiPrime receivedChiPrime certificate certificateLines
      MProp S := by
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
    weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  have hshift := algorithm8Corrected_exists_good_properness_shift H basis zeta
    edgeIndicator chiPrime receivedChiPrime certificate certificateLines hclose hzero
  unfold algorithm8CorrectedGoodPropernessShift at hshift
  obtain ⟨R, hdistance, hreject⟩ := hshift
  have hdistance' := hdistance.trans hselected
  have hreject' := hreject.trans hselected
  obtain ⟨horigin', hgraph'⟩ :=
    algorithm8Corrected_properness_fixedShift_margins (edgeDegree := edgeDegree)
      H basis zeta edgeIndicator chiPrime receivedChiPrime R certificate
      certificateLines S hdistance' hreject' horigin hgraph
  unfold algorithm8CorrectedPropernessFixedShiftWitness
  exact ⟨R, hcertificate.trans hB, hdistance', hreject', horigin', hgraph'⟩

/-- The Line-4 ZERO marginal with its canonical sample instances. -/
@[irreducible] def algorithm8ValidityZeroMarginalAtFiniteGlobalRate
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t) : Prop :=
  algorithm8ValidityZeroRejectMassAvgBound H basis zeta D.receivedChi
    D.chiLines D.valCertificate D.valCertificateLines D.colorDifference
    D.colorDifferenceLines D.propernessCertificate D.propernessCertificateLines
    (fun R => algorithm8PropernessReceivedOracle basis D.edgeIndicator
      D.colorDifference R)

/-- The Line-4 ZERO rejection mass is a marginal of the corrected finite
global rejection rate. -/
theorem algorithm8ValidityZeroRejectMass_avg_le_finiteGlobalRate
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t) :
    algorithm8ValidityZeroMarginalAtFiniteGlobalRate H basis zeta D := by
  unfold algorithm8ValidityZeroMarginalAtFiniteGlobalRate
  exact algorithm8ValidityZeroRejectMass_avg_le_correctedGlobal hroom H basis
    zeta D.receivedChi D.chiLines D.valCertificate D.valCertificateLines
    D.colorDifference D.colorDifferenceLines D.propernessCertificate
    D.propernessCertificateLines
    (fun R => algorithm8PropernessReceivedOracle basis D.edgeIndicator
      D.colorDifference R)

/-- The Line-5 ZERO marginal with its canonical sample instances. -/
@[irreducible] def algorithm8PropernessZeroMarginalAtFiniteGlobalRate
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t) : Prop :=
  algorithm8PropernessZeroRejectMassAvgBound H basis zeta D.receivedChi
    D.chiLines D.valCertificate D.valCertificateLines D.edgeIndicator
    D.colorDifference D.colorDifferenceLines D.propernessCertificate
    D.propernessCertificateLines

/-- The Line-5 ZERO rejection mass is a marginal of the corrected finite
global rejection rate. -/
theorem algorithm8PropernessZeroRejectMass_avg_le_finiteGlobalRate
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t) :
    algorithm8PropernessZeroMarginalAtFiniteGlobalRate H basis zeta D := by
  unfold algorithm8PropernessZeroMarginalAtFiniteGlobalRate
  exact algorithm8PropernessZeroRejectMass_avg_le_correctedGlobal hroom H basis
    zeta D.receivedChi D.chiLines D.valCertificate D.valCertificateLines
    D.edgeIndicator D.colorDifference D.colorDifferenceLines
    D.propernessCertificate D.propernessCertificateLines

@[irreducible] def algorithm8ValidityZeroAverageBound
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t) (G : ℝ) : Prop :=
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  Probability.avg (algorithm8ValidityZeroRejectMass H basis zeta D.receivedChi ·
    D.valCertificate D.valCertificateLines) ≤ G

theorem algorithm8ValidityZeroAverageBound_of_globalRate
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t) (G : ℝ)
    (hG : G = D.finiteGlobalRate H basis zeta) :
    algorithm8ValidityZeroMarginalAtFiniteGlobalRate H basis zeta D := by
  exact algorithm8ValidityZeroRejectMass_avg_le_finiteGlobalRate
    hroom H basis zeta D

@[irreducible] def algorithm8PropernessZeroAverageBound
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t) (G : ℝ) : Prop :=
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
    weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  Probability.avg (algorithm8PropernessZeroRejectMass H basis zeta D.edgeIndicator
    D.colorDifference · D.propernessCertificate D.propernessCertificateLines) ≤ G

theorem algorithm8PropernessZeroAverageBound_of_globalRate
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t) (G : ℝ)
    (hG : G = D.finiteGlobalRate H basis zeta) :
    algorithm8PropernessZeroMarginalAtFiniteGlobalRate H basis zeta D := by
  exact algorithm8PropernessZeroRejectMass_avg_le_finiteGlobalRate
    hroom H basis zeta D
/-- Select and bound properness's shift directly from the corrected global
marginal. -/
theorem algorithm8Corrected_properness_fixedShift_of_globalRate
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
    algorithm8CorrectedPropernessFixedShiftWitness d edgeDegree H basis zeta
      D.edgeIndicator chiPrime D.colorDifference D.propernessCertificate
      D.propernessCertificateLines MProp S := by
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (Algorithm8OtherSample (F := F) m m1 c t) :=
    algorithm8OtherSampleFintype m m1 c t
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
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
  have hshift := algorithm8Corrected_propernessShift_of_finiteGlobalRate H basis
    zeta D chiPrime A G hG hclose
      (D.propernessZeroMarginal_of_global hroom H basis zeta)
  unfold Algorithm8CorrectedOracleData.propernessSelectedAtRate at hshift
  obtain ⟨R, hdistance, hreject⟩ := hshift
  have hdistance' := hdistance.trans hselected
  have hreject' := hreject.trans hselected
  obtain ⟨horigin', hgraph'⟩ :=
    algorithm8Corrected_properness_fixedShift_margins (edgeDegree := edgeDegree)
      H basis zeta D.edgeIndicator chiPrime D.colorDifference R
      D.propernessCertificate D.propernessCertificateLines S hdistance'
      hreject' horigin hgraph
  unfold algorithm8CorrectedPropernessFixedShiftWitness
  exact ⟨R, hcertificate.trans hB, hdistance', hreject', horigin', hgraph'⟩

end

end PCP.ABSSW
