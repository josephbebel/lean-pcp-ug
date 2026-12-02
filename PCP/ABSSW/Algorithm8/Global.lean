import PCP.ABSSW.Algorithm8.Soundness

/-!
# Algorithm 8: the full random tape and the global rejection event

This file defines the complete random tape `Algorithm8Sample` of Algorithm 8
(Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *A simple algebraic proof of the PCP theorem*),
its product enumeration, and the global rejection event `algorithm8GlobalRejectEvent`. The main
result, `algorithm8ValidityZeroRejectMass_avg_le_globalReject`, bounds the average over the
self-correction shift `R` of the Line-7 ZERO rejection probability by the global rejection
probability; it is obtained by computing the Line-7 marginal of the tape
(`algorithm8ValidityRejectComponent_eventProb_eq_avg_mass`). The Equation (18) calculation is in
`PCP.ABSSW.Algorithm8.Soundness`.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- All random choices of Algorithm 8 except the degree-three
self-correction shift and the first ZERO sample. -/
abbrev Algorithm8OtherSample (m m1 c t : ℕ) : Type _ :=
  NewLDTTestSample (F := F) m m1 c t 3 ×
    (NewLDTTestSample (F := F) (m + m) m1 c t 1 ×
      (NewLDTTestSample (F := F) (m + m) m1 c t 3 ×
        (NewLDTTestSample (F := F) ((m + m) + (m + m)) m1 c t 1 ×
          ((Fin m → F) × ((Fin m → F) ×
            (HomogeneousHadamardQuery t ×
              zeroGridSample (F := F) (m + m) m1 c t 1))))))

/-- The complete independent random tape of Algorithm 8, ordered so the
first ZERO sample is adjacent to its shared self-correction shift. -/
abbrev Algorithm8Sample (m m1 c t : ℕ) : Type _ :=
  DegreeHadamardQuery t 3 ×
    (zeroGridSample (F := F) m m1 c t 1 × Algorithm8OtherSample (F := F) m m1 c t)

/-- If `c + 1 < |F|`, every random choice of Algorithm 8 other than the shift and the first ZERO
sample can be made; in particular each low-degree test sample, which needs `c + 2` distinct field
elements, exists. -/
theorem algorithm8OtherSample_nonempty {m m1 c t : ℕ} [Fintype F]
    (hroom : c + 1 < Fintype.card F) : Nonempty (Algorithm8OtherSample (F := F) m m1 c t) := by
  have hcard : c + 2 ≤ Fintype.card F := by omega
  let alpha0 : Fin (c + 2) ↪ F :=
    (Fin.castLEEmb hcard).trans (Fintype.equivFin F).symm.toEmbedding
  let newSample {d r : ℕ} : NewLDTTestSample (F := F) d m1 c t r :=
    ⟨0, 0, 0, 0, alpha0, 1, 0, default, default⟩
  let propernessSample : zeroGridSample (F := F) (m + m) m1 c t 1 :=
    (0, (0, ⟨0, 0, 0, alpha0, 1, default⟩))
  exact ⟨(newSample, (newSample, (newSample, (newSample, (0, (0, (0, propernessSample)))))))⟩

/-- The product enumeration of `Algorithm8OtherSample`. -/
@[instance_reducible] noncomputable def algorithm8OtherSampleFintype
    (m m1 c t : ℕ) [Fintype F] [Fintype Fˣ]
    [Fintype (DegreeHadamardQuery t 1)] [Fintype (DegreeHadamardQuery t 3)] :
    Fintype (Algorithm8OtherSample (F := F) m m1 c t) := by
  letI : Fintype (NewLDTTestSample (F := F) m m1 c t 3) :=
    newLDTTestSampleFintype m m1 c t 3
  letI : Fintype (NewLDTTestSample (F := F) (m + m) m1 c t 1) :=
    newLDTTestSampleFintype (m + m) m1 c t 1
  letI : Fintype (NewLDTTestSample (F := F) (m + m) m1 c t 3) :=
    newLDTTestSampleFintype (m + m) m1 c t 3
  letI : Fintype (NewLDTTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
    newLDTTestSampleFintype ((m + m) + (m + m)) m1 c t 1
  letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
    weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  infer_instance

/-- The product enumeration of `Algorithm8Sample`, the full random tape of Algorithm 8. -/
@[instance_reducible] noncomputable def algorithm8SampleFintype
    (m m1 c t : ℕ) [Fintype F] : Fintype (Algorithm8Sample (F := F) m m1 c t) := by
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (Algorithm8OtherSample (F := F) m m1 c t) :=
    algorithm8OtherSampleFintype m m1 c t
  letI : Fintype (NewLDTTestSample (F := F) m m1 c t 3) :=
    newLDTTestSampleFintype m m1 c t 3
  letI : Fintype (NewLDTTestSample (F := F) (m + m) m1 c t 1) :=
    newLDTTestSampleFintype (m + m) m1 c t 1
  letI : Fintype (NewLDTTestSample (F := F) (m + m) m1 c t 3) :=
    newLDTTestSampleFintype (m + m) m1 c t 3
  letI : Fintype (NewLDTTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
    newLDTTestSampleFintype ((m + m) + (m + m)) m1 c t 1
  letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t 1
  letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
    weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  infer_instance

/-- The rejection event of the first ZERO call of Algorithm 8 (Line 7) on the full random tape:
the ZERO test applied to the Line-4 oracle `algorithm8ValidityReceivedOracle` at the tape's
self-correction shift, with the certificate `M_Val`. -/
def algorithm8ValidityRejectComponent {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (valCertificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (valCertificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (s : Algorithm8Sample (F := F) m m1 c t) : Prop :=
  zeroGridReject (zeroGridVanishingEvaluationMap H) basis zeta le_rfl
    (algorithm8ValidityReceivedOracle basis receivedChi s.1)
    valCertificate valCertificateLines s.2.1.1 s.2.1.2.1 s.2.1.2.2

/-- The probability of the Line-7 rejection event over the full tape equals the average over
the shift `R` of the ZERO rejection probability with `R` fixed. -/
theorem algorithm8ValidityRejectComponent_eventProb_eq_avg_mass
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (valCertificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (valCertificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2) :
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
    Probability.eventProb (algorithm8ValidityRejectComponent H basis zeta receivedChi
      valCertificate valCertificateLines) =
      Probability.avg (algorithm8ValidityZeroRejectMass H basis zeta receivedChi ·
        valCertificate valCertificateLines) := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (Algorithm8OtherSample (F := F) m m1 c t) :=
    algorithm8OtherSampleFintype m m1 c t
  letI : Nonempty (Algorithm8OtherSample (F := F) m m1 c t) :=
    algorithm8OtherSample_nonempty hroom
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
  let E : DegreeHadamardQuery t 3 ×
      (zeroGridSample (F := F) m m1 c t 1 × Algorithm8OtherSample (F := F) m m1 c t) →
      Prop := fun p =>
    zeroGridReject (zeroGridVanishingEvaluationMap H) basis zeta le_rfl
      (algorithm8ValidityReceivedOracle basis receivedChi p.1)
      valCertificate valCertificateLines p.2.1.1 p.2.1.2.1 p.2.1.2.2
  have hrest (R : DegreeHadamardQuery t 3) :
      Probability.eventProb (fun p : zeroGridSample (F := F) m m1 c t 1 ×
          Algorithm8OtherSample (F := F) m m1 c t => E (R, p)) =
        algorithm8ValidityZeroRejectMass H basis zeta receivedChi R
          valCertificate valCertificateLines := by
    let Q : zeroGridSample (F := F) m m1 c t 1 → Prop := fun v =>
      zeroGridReject (zeroGridVanishingEvaluationMap H) basis zeta le_rfl
        (algorithm8ValidityReceivedOracle basis receivedChi R)
        valCertificate valCertificateLines v.1 v.2.1 v.2.2
    change Probability.eventProb (fun p : zeroGridSample (F := F) m m1 c t 1 ×
        Algorithm8OtherSample (F := F) m m1 c t => Q p.1) = _
    rw [PCP.DFKRS.DHK.eventProb_fst]
    rfl
  calc
    Probability.eventProb (algorithm8ValidityRejectComponent H basis zeta receivedChi
        valCertificate valCertificateLines) = Probability.eventProb E := by rfl
    _ = Probability.avg (fun R : DegreeHadamardQuery t 3 =>
        Probability.eventProb (fun p : zeroGridSample (F := F) m m1 c t 1 ×
          Algorithm8OtherSample (F := F) m m1 c t => E (R, p))) :=
      Probability.eventProb_prod_eq_avg_right E
    _ = Probability.avg (algorithm8ValidityZeroRejectMass H basis zeta receivedChi ·
        valCertificate valCertificateLines) := by
      exact congrArg (Probability.avg (α := DegreeHadamardQuery t 3)) (funext hrest)

/-- The complete Algorithm-8 rejection event on its full independent random
tape.  Lines 4 and 5 are functions of the same self-correction shift `R`,
as in the verifier; all remaining samples are still independently present. -/
def algorithm8GlobalRejectEvent {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F)
    (zeta : F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chiLines : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (valCertificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (valCertificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (colorDifference : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (colorDifferenceLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (propernessCertificate :
      (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (propernessCertificateLines :
      ((Fin ((m + m) + (m + m)) → F) × (Fin ((m + m) + (m + m)) → F)) →
        (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (properness : DegreeHadamardQuery t 3 →
      (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (s : Algorithm8Sample (F := F) m m1 c t) : Prop :=
  algorithm8Reject H basis zeta (by omega) le_rfl
    receivedChi chiLines valCertificate valCertificateLines colorDifference
    colorDifferenceLines propernessCertificate propernessCertificateLines
    (algorithm8ValidityReceivedOracle basis receivedChi s.1) (properness s.1)
    s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.1
    s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2.1
    s.2.2.2.2.2.2.2.2.2

/-- Line 7 is one disjunct of the complete Algorithm-8 rejection event. -/
theorem algorithm8ValidityRejectComponent_subset_globalReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chiLines : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (valCertificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (valCertificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (colorDifference : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (colorDifferenceLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (propernessCertificate :
      (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (propernessCertificateLines :
      ((Fin ((m + m) + (m + m)) → F) × (Fin ((m + m) + (m + m)) → F)) →
        (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (properness : DegreeHadamardQuery t 3 →
      (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (s : Algorithm8Sample (F := F) m m1 c t) :
    algorithm8ValidityRejectComponent H basis zeta receivedChi
      valCertificate valCertificateLines s →
      algorithm8GlobalRejectEvent H basis zeta receivedChi chiLines valCertificate
        valCertificateLines colorDifference colorDifferenceLines propernessCertificate
        propernessCertificateLines properness s := by
  intro hvalidity
  unfold algorithm8GlobalRejectEvent algorithm8Reject
  exact Or.inr (Or.inl hvalidity)

/-- The average over the shift `R` of the Line-7 ZERO rejection probability is at most the global
rejection probability of Algorithm 8. This is the averaged hypothesis from which a shift `R`
good for Equation (16) is selected. -/
theorem algorithm8ValidityZeroRejectMass_avg_le_globalReject
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chiLines : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (valCertificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (valCertificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (colorDifference : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (colorDifferenceLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (propernessCertificate :
      (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (propernessCertificateLines :
      ((Fin ((m + m) + (m + m)) → F) × (Fin ((m + m) + (m + m)) → F)) →
        (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (properness : DegreeHadamardQuery t 3 →
      (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2) :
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
    Probability.avg (algorithm8ValidityZeroRejectMass H basis zeta receivedChi ·
      valCertificate valCertificateLines) ≤
      Probability.eventProb (algorithm8GlobalRejectEvent H basis zeta receivedChi chiLines
        valCertificate valCertificateLines colorDifference colorDifferenceLines
        propernessCertificate propernessCertificateLines properness) := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (Algorithm8OtherSample (F := F) m m1 c t) :=
    algorithm8OtherSampleFintype m m1 c t
  letI : Nonempty (Algorithm8OtherSample (F := F) m m1 c t) :=
    algorithm8OtherSample_nonempty hroom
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
  calc
    Probability.avg (algorithm8ValidityZeroRejectMass H basis zeta receivedChi ·
        valCertificate valCertificateLines) =
        Probability.eventProb (algorithm8ValidityRejectComponent H basis zeta receivedChi
          valCertificate valCertificateLines) :=
      (algorithm8ValidityRejectComponent_eventProb_eq_avg_mass hroom H basis zeta
        receivedChi valCertificate valCertificateLines).symm
    _ ≤ Probability.eventProb (algorithm8GlobalRejectEvent H basis zeta receivedChi chiLines
        valCertificate valCertificateLines colorDifference colorDifferenceLines
        propernessCertificate propernessCertificateLines properness) := by
      apply Probability.eventProb_mono
      intro s hs
      exact algorithm8ValidityRejectComponent_subset_globalReject H basis zeta receivedChi
        chiLines valCertificate valCertificateLines colorDifference colorDifferenceLines
        propernessCertificate propernessCertificateLines properness s hs

end

end
end PCP.ABSSW
