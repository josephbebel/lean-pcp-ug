import PCP.ABSSW.Algorithm8.PropernessSoundness

/-!
# Algorithm 8: the Line-9 marginal of the random tape

The second ZERO call of Algorithm 8 (Line 9, the properness test) reads the same full random tape
as Line 7. This file shows that the probability of the Line-9 rejection event equals the average
over the shared self-correction shift `R` of the ZERO rejection probability with `R` fixed, and
hence that this average is at most the global rejection probability of Algorithm 8
(`algorithm8PropernessZeroRejectMass_avg_le_globalReject`).
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- The coordinates of `Algorithm8OtherSample` other than the second ZERO sample. -/
abbrev Algorithm8PropernessRest (m m1 c t : ℕ) : Type _ :=
  NewLDTTestSample (F := F) m m1 c t 3 ×
    (NewLDTTestSample (F := F) (m + m) m1 c t 1 ×
      (NewLDTTestSample (F := F) (m + m) m1 c t 3 ×
        (NewLDTTestSample (F := F) ((m + m) + (m + m)) m1 c t 1 ×
          ((Fin m → F) × ((Fin m → F) × HomogeneousHadamardQuery t)))))

/-- The reordering of `Algorithm8OtherSample` that puts the second ZERO sample first and the
remaining coordinates `Algorithm8PropernessRest` after it. -/
def algorithm8OtherSamplePropernessEquiv (m m1 c t : ℕ) :
    Algorithm8OtherSample (F := F) m m1 c t ≃
      zeroGridSample (F := F) (m + m) m1 c t 1 ×
        Algorithm8PropernessRest (F := F) m m1 c t where
  toFun s :=
    (s.2.2.2.2.2.2.2,
      (s.1, (s.2.1, (s.2.2.1, (s.2.2.2.1,
        (s.2.2.2.2.1, (s.2.2.2.2.2.1, s.2.2.2.2.2.2.1)))))))
  invFun s :=
    (s.2.1, (s.2.2.1, (s.2.2.2.1, (s.2.2.2.2.1,
      (s.2.2.2.2.2.1, (s.2.2.2.2.2.2.1,
        (s.2.2.2.2.2.2.2, s.1)))))))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The rejection probability of the Line-9 ZERO test, over its own sample, with the shift `R`
fixed: the test runs on the self-corrected properness oracle
`algorithm8PropernessReceivedOracle basis edgeIndicator receivedChiPrime R` and the certificate
`M_Prop`. -/
noncomputable def algorithm8PropernessZeroRejectMass
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    [Fintype (DegreeHadamardQuery t 1)]
    [Fintype (zeroGridSample (F := F) (m + m) m1 c t 1)]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (receivedChiPrime : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (R : DegreeHadamardQuery t 3)
    (propernessCertificate :
      (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (propernessCertificateLines :
      ((Fin ((m + m) + (m + m)) → F) × (Fin ((m + m) + (m + m)) → F)) →
        (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2) : ℝ :=
  Probability.eventProb (fun s : zeroGridSample (F := F) (m + m) m1 c t 1 =>
    zeroGridReject (zeroGridVanishingEvaluationMap H) basis zeta le_rfl
      (algorithm8PropernessReceivedOracle basis edgeIndicator receivedChiPrime R)
      propernessCertificate propernessCertificateLines s.1 s.2.1 s.2.2)

/-- The Line-9 rejection event on the full random tape of Algorithm 8, using the properness
oracle at the tape's self-correction shift. -/
def algorithm8PropernessRejectComponent {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (receivedChiPrime : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (propernessCertificate :
      (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (propernessCertificateLines :
      ((Fin ((m + m) + (m + m)) → F) × (Fin ((m + m) + (m + m)) → F)) →
        (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (s : Algorithm8Sample (F := F) m m1 c t) : Prop :=
  zeroGridReject (zeroGridVanishingEvaluationMap H) basis zeta le_rfl
    (algorithm8PropernessReceivedOracle basis edgeIndicator receivedChiPrime s.1)
    propernessCertificate propernessCertificateLines
    s.2.2.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2.2.2.1
    s.2.2.2.2.2.2.2.2.2.2.2

/-- The probability of the Line-9 rejection event over the full tape equals the average over the
shift `R` of `algorithm8PropernessZeroRejectMass` at `R`. -/
theorem algorithm8PropernessRejectComponent_eventProb_eq_avg_mass
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (receivedChiPrime : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (propernessCertificate :
      (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (propernessCertificateLines :
      ((Fin ((m + m) + (m + m)) → F) × (Fin ((m + m) + (m + m)) → F)) →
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
    Probability.eventProb (algorithm8PropernessRejectComponent H basis zeta edgeIndicator
      receivedChiPrime propernessCertificate propernessCertificateLines) =
      Probability.avg (algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator
        receivedChiPrime · propernessCertificate propernessCertificateLines) := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (NewLDTTestSample (F := F) m m1 c t 3) :=
    newLDTTestSampleFintype m m1 c t 3
  letI : Fintype (NewLDTTestSample (F := F) (m + m) m1 c t 1) :=
    newLDTTestSampleFintype (m + m) m1 c t 1
  letI : Fintype (NewLDTTestSample (F := F) (m + m) m1 c t 3) :=
    newLDTTestSampleFintype (m + m) m1 c t 3
  letI : Fintype (NewLDTTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
    newLDTTestSampleFintype ((m + m) + (m + m)) m1 c t 1
  letI : Fintype (Algorithm8PropernessRest (F := F) m m1 c t) := by
    infer_instance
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
  let E : DegreeHadamardQuery t 3 ×
      (zeroGridSample (F := F) m m1 c t 1 × Algorithm8OtherSample (F := F) m m1 c t) →
      Prop := fun p =>
    algorithm8PropernessRejectComponent H basis zeta edgeIndicator receivedChiPrime
      propernessCertificate propernessCertificateLines (p.1, p.2)
  have hother : Nonempty (Algorithm8OtherSample (F := F) m m1 c t) :=
    algorithm8OtherSample_nonempty hroom
  let alpha0 : Fin (c + 2) ↪ F :=
    (Fin.castLEEmb (by omega : c + 2 ≤ Fintype.card F)).trans
      (Fintype.equivFin F).symm.toEmbedding
  let validSample : zeroGridSample (F := F) m m1 c t 1 :=
    (0, (0, ⟨0, 0, 0, alpha0, 1, default⟩))
  letI : Nonempty (zeroGridSample (F := F) m m1 c t 1) := ⟨validSample⟩
  letI : Nonempty (Algorithm8PropernessRest (F := F) m m1 c t) := by
    rcases hother with ⟨s⟩
    exact ⟨(algorithm8OtherSamplePropernessEquiv m m1 c t s).2⟩
  let reindex : zeroGridSample (F := F) m m1 c t 1 ×
      Algorithm8OtherSample (F := F) m m1 c t ≃
      zeroGridSample (F := F) (m + m) m1 c t 1 ×
        (zeroGridSample (F := F) m m1 c t 1 ×
          Algorithm8PropernessRest (F := F) m m1 c t) := {
    toFun := fun p =>
      ((algorithm8OtherSamplePropernessEquiv m m1 c t p.2).1,
        (p.1, (algorithm8OtherSamplePropernessEquiv m m1 c t p.2).2))
    invFun := fun p =>
      (p.2.1, (algorithm8OtherSamplePropernessEquiv m m1 c t).symm (p.1, p.2.2))
    left_inv := by
      intro p
      simp [algorithm8OtherSamplePropernessEquiv]
    right_inv := by
      intro p
      simp [algorithm8OtherSamplePropernessEquiv] }
  have hrest (R : DegreeHadamardQuery t 3) :
      Probability.eventProb (fun p : zeroGridSample (F := F) m m1 c t 1 ×
          Algorithm8OtherSample (F := F) m m1 c t => E (R, p)) =
        algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator
          receivedChiPrime R propernessCertificate propernessCertificateLines := by
    let Q : zeroGridSample (F := F) (m + m) m1 c t 1 → Prop := fun s =>
      zeroGridReject (zeroGridVanishingEvaluationMap H) basis zeta le_rfl
        (algorithm8PropernessReceivedOracle basis edgeIndicator receivedChiPrime R)
        propernessCertificate propernessCertificateLines s.1 s.2.1 s.2.2
    calc
      Probability.eventProb (fun p : zeroGridSample (F := F) m m1 c t 1 ×
          Algorithm8OtherSample (F := F) m m1 c t => E (R, p)) =
          Probability.eventProb (fun p : zeroGridSample (F := F) (m + m) m1 c t 1 ×
            (zeroGridSample (F := F) m m1 c t 1 ×
              Algorithm8PropernessRest (F := F) m m1 c t) => Q p.1) := by
        change Probability.eventProb (fun p => Q (reindex p).1) = _
        exact PCP.DFKRS.DHK.eventProb_comp_equiv reindex (fun p => Q p.1)
      _ = Probability.eventProb Q := PCP.DFKRS.DHK.eventProb_fst Q
      _ = algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator
          receivedChiPrime R propernessCertificate propernessCertificateLines := by
        rfl
  calc
    Probability.eventProb (algorithm8PropernessRejectComponent H basis zeta edgeIndicator
        receivedChiPrime propernessCertificate propernessCertificateLines) = Probability.eventProb E := by
      rfl
    _ = Probability.avg (fun R : DegreeHadamardQuery t 3 =>
        Probability.eventProb (fun p : zeroGridSample (F := F) m m1 c t 1 ×
          Algorithm8OtherSample (F := F) m m1 c t => E (R, p))) :=
      Probability.eventProb_prod_eq_avg_right E
    _ = Probability.avg (algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator
        receivedChiPrime · propernessCertificate propernessCertificateLines) := by
      exact congrArg (Probability.avg (α := DegreeHadamardQuery t 3)) (funext hrest)

/-- Line 9 is one disjunct of the complete Algorithm-8 rejection event. -/
theorem algorithm8PropernessRejectComponent_subset_globalReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chiLines : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (valCertificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (valCertificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (receivedChiPrime : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (colorDifferenceLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (propernessCertificate :
      (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (propernessCertificateLines :
      ((Fin ((m + m) + (m + m)) → F) × (Fin ((m + m) + (m + m)) → F)) →
        (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (s : Algorithm8Sample (F := F) m m1 c t) :
    algorithm8PropernessRejectComponent H basis zeta edgeIndicator receivedChiPrime
      propernessCertificate propernessCertificateLines s →
      algorithm8GlobalRejectEvent H basis zeta receivedChi chiLines valCertificate
        valCertificateLines receivedChiPrime colorDifferenceLines propernessCertificate
        propernessCertificateLines
        (fun R => algorithm8PropernessReceivedOracle basis edgeIndicator receivedChiPrime R) s := by
  intro hproperness
  unfold algorithm8GlobalRejectEvent algorithm8Reject
  exact Or.inr (Or.inr (Or.inr hproperness))

/-- The average over the shift `R` of the Line-9 ZERO rejection probability is at most the global
rejection probability of Algorithm 8. -/
theorem algorithm8PropernessZeroRejectMass_avg_le_globalReject
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chiLines : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (valCertificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (valCertificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (receivedChiPrime : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (colorDifferenceLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (propernessCertificate :
      (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (propernessCertificateLines :
      ((Fin ((m + m) + (m + m)) → F) × (Fin ((m + m) + (m + m)) → F)) →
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
    Probability.avg (algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator
      receivedChiPrime · propernessCertificate propernessCertificateLines) ≤
      Probability.eventProb (algorithm8GlobalRejectEvent H basis zeta receivedChi chiLines
        valCertificate valCertificateLines receivedChiPrime colorDifferenceLines
        propernessCertificate propernessCertificateLines
        (fun R => algorithm8PropernessReceivedOracle basis edgeIndicator receivedChiPrime R)) := by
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
  calc
    Probability.avg (algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator
        receivedChiPrime · propernessCertificate propernessCertificateLines) =
        Probability.eventProb (algorithm8PropernessRejectComponent H basis zeta edgeIndicator
          receivedChiPrime propernessCertificate propernessCertificateLines) :=
      (algorithm8PropernessRejectComponent_eventProb_eq_avg_mass hroom H basis zeta
        edgeIndicator receivedChiPrime propernessCertificate
        propernessCertificateLines).symm
    _ ≤ Probability.eventProb (algorithm8GlobalRejectEvent H basis zeta receivedChi chiLines
        valCertificate valCertificateLines receivedChiPrime colorDifferenceLines
        propernessCertificate propernessCertificateLines
        (fun R => algorithm8PropernessReceivedOracle basis edgeIndicator receivedChiPrime R)) := by
      apply Probability.eventProb_mono
      intro s hs
      exact algorithm8PropernessRejectComponent_subset_globalReject H basis zeta
        receivedChi chiLines valCertificate valCertificateLines edgeIndicator
        receivedChiPrime colorDifferenceLines propernessCertificate
        propernessCertificateLines s hs

end

end
end PCP.ABSSW
