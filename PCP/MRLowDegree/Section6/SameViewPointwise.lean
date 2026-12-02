import PCP.MRLowDegree.Section6.FlatPointwise
import PCP.MRLowDegree.Section9.SurfaceInduction
import PCP.MRLowDegree.DimensionInduction.Pointwise.SelectionScale

/-!
# Same-view pointwise Section 6 surface

Lemmas 6.1–6.3 of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*,
use a plane/subspace-indexed oracle:
after sampling a subspace `s`, the local answer `A(s)` is evaluated at a
uniform point of the same `s`. The represented sampler surface
`plowDimPlaneOracleFlatSurface` is indexed by `(z, y₁, y₂)` and only
tests the represented base point. This file defines the paper's same-view surface
`planeOracleFlatSameViewSurface` and proves the finite Lemma 6.3 coverage and selection inputs
for that surface.

The link back to the raw tester distribution is not proved here: for arbitrary
representation-indexed `PlowDimPlanePointOracle`s, base-point consistency is not
definitionally the same as same-view plane-indexed consistency.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability Codes Codes.ReedMuller PCP.MRLowDegree.ReedMuller Probability Codes Codes.ReedMuller PCP.MRLowDegree.ReedMuller Probability Codes Codes.ReedMuller PCP.MRLowDegree.Section9 PCP.MRLowDegree.ReedMuller Probability Codes Codes.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {q m d0 : ℕ}

namespace Section6

/--
The same-view plane-point surface of Lemmas 6.1–6.3 on a pulled-back flat. Consistency and
accepted-explained mass are both averaged as `E_plane Pr_point[...]`, matching
Lemma 6.3's events `C` and `E`.
-/
def planeOracleFlatSameViewSurface
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0) :
    Surface F q where
  consistency :=
    Probability.avg (fun sample : PlowDimPlanePointSample K F q =>
      eventProb (fun u : Fin 2 → F =>
        planeOracleFlatLocalPointwiseAccept
          (K := K) (F := F) (d0 := d0) s B A sample u))
  pointAgreement :=
    lowDegreeAgreementProb (planeOracleFlatWord (K := K) (F := F) s B)
  pointAgreement_nonneg := fun _P => eventProb_nonneg _
  planeExplainedMass := fun P =>
    eventProb (fun sample : PlowDimPlanePointSample K F q =>
      planeOracleFlatExplains (K := K) (F := F) (d0 := d0) s A P sample)
  acceptExplainedMass := fun P =>
    Probability.avg (fun sample : PlowDimPlanePointSample K F q =>
      eventProb (fun u : Fin 2 → F =>
        planeOracleFlatLocalPointwiseAccept
            (K := K) (F := F) (d0 := d0) s B A sample u ∧
          planeOracleFlatExplains
            (K := K) (F := F) (d0 := d0) s A P sample))

omit [DecidableEq F] [Fintype Fˣ] in
/-- Product form of same-view consistency. -/
theorem eventProb_planeOracleFlatSameViewAccept_eq_consistency
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0) :
    eventProb (fun pair : PlowDimPlanePointSample K F q × (Fin 2 → F) =>
        planeOracleFlatLocalPointwiseAccept
          (K := K) (F := F) (d0 := d0) s B A pair.1 pair.2) =
      (planeOracleFlatSameViewSurface
        (K := K) (F := F) (d0 := d0) s B A).consistency := by
  rw [eventProb_prod_eq_avg_right]
  rfl

omit [DecidableEq F] [Fintype Fˣ] in
/-- Product form of same-view accepted-explained mass. -/
theorem eventProb_planeOracleFlatSameViewAccept_and_explains_eq
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (P : MvPolynomial (Fin q) F) :
    eventProb (fun pair : PlowDimPlanePointSample K F q × (Fin 2 → F) =>
        planeOracleFlatLocalPointwiseAccept
            (K := K) (F := F) (d0 := d0) s B A pair.1 pair.2 ∧
          planeOracleFlatExplains
            (K := K) (F := F) (d0 := d0) s A P pair.1) =
      (planeOracleFlatSameViewSurface
        (K := K) (F := F) (d0 := d0) s B A).acceptExplainedMass P := by
  rw [eventProb_prod_eq_avg_right]
  rfl

omit [DecidableEq F] [Fintype Fˣ] in
/--
For a fixed bivariate coordinate, the represented point queried by the
same-view sampler is uniformly distributed over the flat coordinate space.
-/
theorem eventProb_planePointSampleQuery_eval_eq
    (P Q : MvPolynomial (Fin q) F) (u : Fin 2 → F) :
    eventProb (fun sample : PlowDimPlanePointSample K F q =>
        MvPolynomial.eval
            (plowDimPlanePointQuery (K := K) (F := F) (m := q) sample u) P =
          MvPolynomial.eval
            (plowDimPlanePointQuery (K := K) (F := F) (m := q) sample u) Q) =
      eventProb (fun x : ManifoldAmbient F q =>
        MvPolynomial.eval x P = MvPolynomial.eval x Q) := by
  classical
  let E : PlowDimPlanePointSample K F q → Prop := fun sample =>
    MvPolynomial.eval sample.1 P = MvPolynomial.eval sample.1 Q
  calc
    eventProb (fun sample : PlowDimPlanePointSample K F q =>
        MvPolynomial.eval
            (plowDimPlanePointQuery (K := K) (F := F) (m := q) sample u) P =
          MvPolynomial.eval
            (plowDimPlanePointQuery (K := K) (F := F) (m := q) sample u) Q)
        = eventProb (fun sample : PlowDimPlanePointSample K F q =>
            E (planePointSampleShift (K := K) (F := F) (q := q) sample u)) := by
          rfl
    _ = eventProb E :=
        eventProb_planePointSampleShift_eq (K := K) (F := F) (q := q) E u
    _ = eventProb (fun x : ManifoldAmbient F q =>
          MvPolynomial.eval x P = MvPolynomial.eval x Q) :=
        eventProb_plowDimPlanePoint_base_eq (K := K) (F := F) (m := q)
          (fun x : ManifoldAmbient F q =>
            MvPolynomial.eval x P = MvPolynomial.eval x Q)

omit [Fintype Fˣ] in
/--
Two distinct degree-`≤ q*d₀` candidates cannot both explain the same
same-view accepted plane-point sample except on the Reed--Muller collision
event for the queried point.
-/
theorem eventProb_planeOracleFlatSameView_explains_pair_le_degree_div_card
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (P Q : MvPolynomial (Fin q) F)
    (hne : P ≠ Q) (hPdeg : P.totalDegree ≤ q * d0)
    (hQdeg : Q.totalDegree ≤ q * d0) :
    eventProb (fun pair : PlowDimPlanePointSample K F q × (Fin 2 → F) =>
        planeOracleFlatLocalPointwiseAccept
            (K := K) (F := F) (d0 := d0) s B A pair.1 pair.2 ∧
          planeOracleFlatExplains
            (K := K) (F := F) (d0 := d0) s A P pair.1 ∧
          planeOracleFlatExplains
            (K := K) (F := F) (d0 := d0) s A Q pair.1) ≤
      ((q * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hsubset :
      ∀ pair : PlowDimPlanePointSample K F q × (Fin 2 → F),
        planeOracleFlatLocalPointwiseAccept
            (K := K) (F := F) (d0 := d0) s B A pair.1 pair.2 ∧
          planeOracleFlatExplains
            (K := K) (F := F) (d0 := d0) s A P pair.1 ∧
          planeOracleFlatExplains
            (K := K) (F := F) (d0 := d0) s A Q pair.1 →
        MvPolynomial.eval
            (plowDimPlanePointQuery (K := K) (F := F) (m := q) pair.1 pair.2) P =
          MvPolynomial.eval
            (plowDimPlanePointQuery (K := K) (F := F) (m := q) pair.1 pair.2) Q := by
    intro pair hpair
    have hP :
        planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A pair.1 =
          plowDimPlanePointGlobalRestriction
            (K := K) (F := F) (m := q) P pair.1 := by
      simpa [planeOracleFlatExplains] using hpair.2.1
    have hQ :
        planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A pair.1 =
          plowDimPlanePointGlobalRestriction
            (K := K) (F := F) (m := q) Q pair.1 := by
      simpa [planeOracleFlatExplains] using hpair.2.2
    have hglobal :
        plowDimPlanePointGlobalRestriction
            (K := K) (F := F) (m := q) P pair.1 =
          plowDimPlanePointGlobalRestriction
            (K := K) (F := F) (m := q) Q pair.1 := by
      exact hP.symm.trans hQ
    have heval := congrArg (fun R => MvPolynomial.eval pair.2 R) hglobal
    simpa [eval_plowDimPlanePointGlobalRestriction_at
      (K := K) (F := F) (m := q)] using heval
  have hquery :
      eventProb (fun pair : PlowDimPlanePointSample K F q × (Fin 2 → F) =>
        MvPolynomial.eval
            (plowDimPlanePointQuery (K := K) (F := F) (m := q) pair.1 pair.2) P =
          MvPolynomial.eval
            (plowDimPlanePointQuery (K := K) (F := F) (m := q) pair.1 pair.2) Q) ≤
        ((q * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    have : Nonempty (Fin 2 → F) := ⟨fun _ => 0⟩
    apply eventProb_prod_le_of_left_fiber_bound
    intro u
    rw [eventProb_planePointSampleQuery_eval_eq (P := P) (Q := Q) (u := u)]
    exact
      ReedMuller.distance_eventProb_le
        (K := F) (n := q) (d := q * d0) (P := P) (Q := Q)
        hne hPdeg hQdeg
  exact (eventProb_mono hsubset).trans hquery

omit [Fintype Fˣ] in
/-- Ordered off-diagonal overlap bound for same-view accepted explanations. -/
theorem sum_offDiag_planeOracleFlatSameView_explains_pair_le_card_mul_degree_div_card
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (Good : Finset (MvPolynomial (Fin q) F))
    (hdegree :
      ∀ P : MvPolynomial (Fin q) F, P ∈ Good → P.totalDegree ≤ q * d0) :
    (∑ pair ∈ Good.offDiag,
        eventProb (fun sample : PlowDimPlanePointSample K F q × (Fin 2 → F) =>
          planeOracleFlatLocalPointwiseAccept
              (K := K) (F := F) (d0 := d0) s B A sample.1 sample.2 ∧
            planeOracleFlatExplains
              (K := K) (F := F) (d0 := d0) s A pair.1 sample.1 ∧
            planeOracleFlatExplains
              (K := K) (F := F) (d0 := d0) s A pair.2 sample.1)) ≤
      (Good.offDiag.card : ℝ) *
        (((q * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by
  classical
  calc
    (∑ pair ∈ Good.offDiag,
        eventProb (fun sample : PlowDimPlanePointSample K F q × (Fin 2 → F) =>
          planeOracleFlatLocalPointwiseAccept
              (K := K) (F := F) (d0 := d0) s B A sample.1 sample.2 ∧
            planeOracleFlatExplains
              (K := K) (F := F) (d0 := d0) s A pair.1 sample.1 ∧
            planeOracleFlatExplains
              (K := K) (F := F) (d0 := d0) s A pair.2 sample.1))
        ≤ ∑ _pair ∈ Good.offDiag,
            (((q * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by
          apply Finset.sum_le_sum
          intro pair hpair
          have hmem := Finset.mem_offDiag.1 hpair
          exact
            eventProb_planeOracleFlatSameView_explains_pair_le_degree_div_card
              (K := K) (F := F) (d0 := d0) s B A pair.1 pair.2
              hmem.2.2 (hdegree pair.1 hmem.1) (hdegree pair.2 hmem.2.1)
    _ = (Good.offDiag.card : ℝ) *
          (((q * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by
          simp [nsmul_eq_mul]

omit [Fintype Fˣ] in
/--
Same-view accepted-good mass is bounded below by the residual
accepted-explained sum, minus the ordered off-diagonal overlap budget.
-/
theorem eventProb_planeOracleFlatSameView_accept_and_good_ge_sub_offDiag
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (Good : Finset (MvPolynomial (Fin q) F))
    {γ loss : ℝ}
    (hdegree :
      ∀ P : MvPolynomial (Fin q) F, P ∈ Good → P.totalDegree ≤ q * d0)
    (hsum :
      γ - loss ≤
        ∑ P ∈ Good,
          (planeOracleFlatSameViewSurface
            (K := K) (F := F) (d0 := d0) s B A).acceptExplainedMass P) :
    γ - loss -
        (Good.offDiag.card : ℝ) * (((q * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
      eventProb (fun pair : PlowDimPlanePointSample K F q × (Fin 2 → F) =>
        planeOracleFlatLocalPointwiseAccept
            (K := K) (F := F) (d0 := d0) s B A pair.1 pair.2 ∧
          ListSoundness.goodIndexedEvent Good
            (planeOracleFlatExplains
              (K := K) (F := F) (d0 := d0) s A)
            pair.1) := by
  classical
  let Ω := PlowDimPlanePointSample K F q × (Fin 2 → F)
  let Accept : Ω → Prop := fun pair =>
    planeOracleFlatLocalPointwiseAccept
      (K := K) (F := F) (d0 := d0) s B A pair.1 pair.2
  let Explains : MvPolynomial (Fin q) F → Ω → Prop := fun P pair =>
    planeOracleFlatExplains (K := K) (F := F) (d0 := d0) s A P pair.1
  have hsum_prod :
      γ - loss ≤
        ∑ P ∈ Good, eventProb (fun pair : Ω => Accept pair ∧ Explains P pair) := by
    have hsum_eq :
        (∑ P ∈ Good,
            (planeOracleFlatSameViewSurface
              (K := K) (F := F) (d0 := d0) s B A).acceptExplainedMass P) =
          ∑ P ∈ Good, eventProb (fun pair : Ω => Accept pair ∧ Explains P pair) := by
      apply Finset.sum_congr rfl
      intro P _hP
      exact
        (eventProb_planeOracleFlatSameViewAccept_and_explains_eq
          (K := K) (F := F) (d0 := d0) s B A P
        ).symm
    exact hsum.trans_eq hsum_eq
  have hunion_upper :
      (∑ P ∈ Good, eventProb (fun pair : Ω => Accept pair ∧ Explains P pair)) ≤
        eventProb (fun pair : Ω =>
          Accept pair ∧ ListSoundness.goodIndexedEvent Good Explains pair) +
          ∑ pair ∈ Good.offDiag,
            eventProb (fun sample : Ω =>
              Accept sample ∧ Explains pair.1 sample ∧ Explains pair.2 sample) :=
    sum_eventProb_accept_explains_le_accept_goodIndexed_add_offDiag
      Good Accept Explains
  have hpair :
      (∑ pair ∈ Good.offDiag,
          eventProb (fun sample : Ω =>
            Accept sample ∧ Explains pair.1 sample ∧ Explains pair.2 sample)) ≤
        (Good.offDiag.card : ℝ) *
          (((q * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by
    simpa [Ω, Accept, Explains] using
      sum_offDiag_planeOracleFlatSameView_explains_pair_le_card_mul_degree_div_card
        (K := K) (F := F) (d0 := d0) s B A Good hdegree
  have hmain :
      γ - loss ≤
        eventProb (fun pair : Ω =>
          Accept pair ∧ ListSoundness.goodIndexedEvent Good Explains pair) +
          (Good.offDiag.card : ℝ) *
            (((q * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by
    linarith
  change
    γ - loss -
        (Good.offDiag.card : ℝ) * (((q * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
      eventProb (fun pair : Ω =>
        Accept pair ∧ ListSoundness.goodIndexedEvent Good Explains pair)
  linarith

omit [Fintype Fˣ] in
/--
Same-view reject-or-explained coverage in product-probability form.
-/
theorem eventProb_planeOracleFlatSameView_reject_or_good_ge
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (Good : Finset (MvPolynomial (Fin q) F))
    {γ loss : ℝ}
    (hdegree :
      ∀ P : MvPolynomial (Fin q) F, P ∈ Good → P.totalDegree ≤ q * d0)
    (hsum :
      γ - loss ≤
        ∑ P ∈ Good,
          (planeOracleFlatSameViewSurface
            (K := K) (F := F) (d0 := d0) s B A).acceptExplainedMass P) :
    1 -
        ((planeOracleFlatSameViewSurface
            (K := K) (F := F) (d0 := d0) s B A).consistency - γ +
          loss +
          (Good.offDiag.card : ℝ) *
            (((q * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) ≤
      eventProb (fun pair : PlowDimPlanePointSample K F q × (Fin 2 → F) =>
        ¬ planeOracleFlatLocalPointwiseAccept
            (K := K) (F := F) (d0 := d0) s B A pair.1 pair.2 ∨
          ListSoundness.goodIndexedEvent Good
            (planeOracleFlatExplains
              (K := K) (F := F) (d0 := d0) s A)
            pair.1) := by
  classical
  let Ω := PlowDimPlanePointSample K F q × (Fin 2 → F)
  let Accept : Ω → Prop := fun pair =>
    planeOracleFlatLocalPointwiseAccept
      (K := K) (F := F) (d0 := d0) s B A pair.1 pair.2
  let GoodEvent : Ω → Prop := fun pair =>
    ListSoundness.goodIndexedEvent Good
      (planeOracleFlatExplains (K := K) (F := F) (d0 := d0) s A)
      pair.1
  let surface := planeOracleFlatSameViewSurface
    (K := K) (F := F) (d0 := d0) s B A
  let pairBudget : ℝ :=
    (Good.offDiag.card : ℝ) * (((q * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))
  have hAccept : eventProb Accept = surface.consistency := by
    dsimp [Accept, surface]
    exact eventProb_planeOracleFlatSameViewAccept_eq_consistency
      (K := K) (F := F) (d0 := d0) s B A
  have hGoodMass :
      γ - loss - pairBudget ≤
        eventProb (fun pair : Ω => Accept pair ∧ GoodEvent pair) := by
    dsimp [Accept, GoodEvent, pairBudget]
    exact
      eventProb_planeOracleFlatSameView_accept_and_good_ge_sub_offDiag
        (K := K) (F := F) (d0 := d0) s B A Good hdegree hsum
  have hGood :
      surface.consistency - (surface.consistency - γ + loss + pairBudget) ≤
        eventProb (fun pair : Ω => Accept pair ∧ GoodEvent pair) := by
    linarith
  change
    1 - (surface.consistency - γ + loss + pairBudget) ≤
      eventProb (fun pair : Ω => ¬ Accept pair ∨ GoodEvent pair)
  exact
    eventProb_not_accept_or_good_ge_of_accept_sub_le
      (Ω := Ω) Accept GoodEvent hAccept hGood

omit [Algebra K F] [Fintype Fˣ] in
/-- Same-view coverage budget: residual plus ordered overlaps fit in the chosen delta. -/
theorem sameViewCoverageBudget_le_delta
    (Good : Finset (MvPolynomial (Fin q) F))
    (hcard :
      (Good.card : ℝ) ≤ 2 / mrLemma9DimensionTheta K F q d0)
    (hfield : mrLemma9PointwiseOffDiagFieldBudget K F q d0) :
    mrLemma9Claim1ToClaim2ResidualLoss K F q d0 +
        (Good.offDiag.card : ℝ) *
          (((q * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
      mrLemma9PointwiseCoverageDelta K F q d0 := by
  let theta : ℝ := mrLemma9DimensionTheta K F q d0
  have hpair :
      (Good.offDiag.card : ℝ) *
          (((q * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤ theta := by
    dsimp [theta]
    exact
      mrLemma9Pointwise_offDiagBudget_le_theta
        (K := K) (F := F) (m := q) (d0 := d0) Good hcard hfield
  have hdelta_eq :
      mrLemma9PointwiseCoverageDelta K F q d0 =
        mrLemma9Claim1ToClaim2ResidualLoss K F q d0 + 2 * theta := by
    dsimp [theta]
    exact mrLemma9PointwiseCoverageDelta_eq_residual_add_two_theta K F q d0
  have htheta_nonneg : 0 ≤ theta := by
    dsimp [theta]
    exact mrLemma9DimensionTheta_nonneg K F q d0
  rw [hdelta_eq]
  nlinarith

omit [Fintype Fˣ] in
/--
Same-view pointwise full coverage, in the form of the `pointwise_full` field of
`MRLemma9PointwiseSelectionData`.
-/
theorem planeOracleFlatSameViewPointwiseFullCoverage_of_fieldBudget
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hfield : mrLemma9PointwiseOffDiagFieldBudget K F q d0) :
    ∀ (Good : Finset (MvPolynomial (Fin q) F)) {γ : ℝ},
      0 < γ →
        γ ≤ (planeOracleFlatSameViewSurface
          (K := K) (F := F) (d0 := d0) s B A).consistency →
          0 < γ - mrLemma9Claim2Loss K F q d0 →
            (Good.card : ℝ) ≤ 2 / mrLemma9DimensionTheta K F q d0 →
              (∀ P : MvPolynomial (Fin q) F, P ∈ Good → P.totalDegree ≤ q * d0) →
                γ - mrLemma9Claim1ToClaim2ResidualLoss K F q d0 ≤
                  ∑ P ∈ Good,
                    (planeOracleFlatSameViewSurface
                      (K := K) (F := F) (d0 := d0) s B A).acceptExplainedMass P →
                    1 -
                        ((planeOracleFlatSameViewSurface
                            (K := K) (F := F) (d0 := d0) s B A).consistency -
                          γ + mrLemma9PointwiseCoverageDelta K F q d0) ≤
                      Probability.avg (fun sample : PlowDimPlanePointSample K F q =>
                        eventProb (fun u : Fin 2 → F =>
                          ¬ planeOracleFlatLocalPointwiseAccept
                              (K := K) (F := F) (d0 := d0) s B A sample u ∨
                            ListSoundness.goodIndexedEvent Good
                              (planeOracleFlatExplains
                                (K := K) (F := F) (d0 := d0) s A)
                              sample)) := by
  classical
  intro Good γ _hγ_pos _hγ_le _htarget_pos hcard hdegree hsum
  let pairBudget : ℝ :=
    (Good.offDiag.card : ℝ) * (((q * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))
  have hcoverage :=
    eventProb_planeOracleFlatSameView_reject_or_good_ge
      (K := K) (F := F) (d0 := d0) s B A Good
      (γ := γ) (loss := mrLemma9Claim1ToClaim2ResidualLoss K F q d0)
      hdegree hsum
  have hbudget :
      mrLemma9Claim1ToClaim2ResidualLoss K F q d0 + pairBudget ≤
        mrLemma9PointwiseCoverageDelta K F q d0 := by
    dsimp [pairBudget]
    exact
      sameViewCoverageBudget_le_delta
        (K := K) (F := F) (q := q) (d0 := d0) Good hcard hfield
  rw [eventProb_prod_eq_avg_right] at hcoverage
  dsimp [pairBudget] at hcoverage
  linarith

/--
The variance budget `1 / |K| + 2 / |K|^(q-1) ≤ eta * eps^2` for the represented same-view
sampler, at the pointwise selection parameters `mrLemma9PointwiseSelectionEta` and
`mrLemma9PointwiseSelectionEps`. In a quotient plane-indexed model the bad-direction summand
`2 / |K|^(q-1)` would disappear; in the represented model it is charged explicitly.
-/
def SameViewVarianceBudget
    (K F : Type*) [Fintype K] [Fintype F] (q d0 : ℕ) : Prop :=
  1 / (Fintype.card K : ℝ) + 2 / (Fintype.card K : ℝ) ^ (q - 1) ≤
    mrLemma9PointwiseSelectionEta K F q d0 *
      (mrLemma9PointwiseSelectionEps K F q d0) ^ (2 : ℕ)

omit [Fintype Fˣ] in
/--
Lemma 6.3 selection data for the same-view surface.
The only hypotheses are the numeric off-diagonal and variance budgets.
-/
def planeOracleFlatSameViewPointwiseSelectionData_of_budgets
    (hq_pos : 0 < q)
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hoffdiag : mrLemma9PointwiseOffDiagFieldBudget K F q d0)
    (hvariance : SameViewVarianceBudget K F q d0) :
    MRLemma9PointwiseSelectionData K F
      (PlowDimPlanePointSample K F q) (Fin 2 → F)
      (planeOracleFlatSameViewSurface
        (K := K) (F := F) (d0 := d0) s B A) d0 where
  Accept :=
    planeOracleFlatLocalPointwiseAccept (K := K) (F := F) (d0 := d0) s B A
  Explains :=
    planeOracleFlatExplains (K := K) (F := F) (d0 := d0) s A
  density := fun P sample =>
    planeOracleFlatPointwiseDensity (K := K) (F := F) s B P sample
  delta := mrLemma9PointwiseCoverageDelta K F q d0
  eps := mrLemma9PointwiseSelectionEps K F q d0
  eta := mrLemma9PointwiseSelectionEta K F q d0
  eps_nonneg :=
    le_of_lt (mrLemma9PointwiseSelectionEps_pos K F q d0)
  eta_nonneg :=
    mrLemma9PointwiseSelectionEta_nonneg K F q d0
  delta_twoeps_le_loss :=
    mrLemma9PointwiseCoverageDelta_add_two_selectionEps_le_claim2Loss K F q d0
  acceptance_avg_eq := rfl
  pointwise_full :=
    planeOracleFlatSameViewPointwiseFullCoverage_of_fieldBudget
      (K := K) (F := F) (d0 := d0) s B A hoffdiag
  explains_density := by
    intro Good P sample _hP hExplains
    exact
      planeOracleFlatLocalPointwiseAcceptMass_le_density_of_explains
        (K := K) (F := F) (d0 := d0) s B A P sample hExplains
  deviation_budget :=
    mrLemma9PointwiseSelection_deviation_budget K F q d0
  deviation := by
    intro Good P _hP
    have hdev :=
      planeOracleFlatPointwiseDensity_deviation_le_inv_cardK_add_two_div_pred
        (K := K) (F := F) s B P
        (mrLemma9PointwiseSelectionEps_pos K F q d0) hq_pos
    exact hdev.trans (by
      dsimp [SameViewVarianceBudget] at hvariance
      have heps_sq_pos :
          0 < (mrLemma9PointwiseSelectionEps K F q d0) ^ (2 : ℕ) := by
        exact pow_pos (mrLemma9PointwiseSelectionEps_pos K F q d0) 2
      exact (div_le_iff₀ heps_sq_pos).2 hvariance)

omit [Fintype Fˣ] in
/--
The Claim 1 `→` Claim 2 selection for the same-view surface, obtained by applying Lemma 6.3
under the off-diagonal and variance budgets.
-/
theorem planeOracleFlatSameViewSelection_of_budgets
    (hq_pos : 0 < q)
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hoffdiag : mrLemma9PointwiseOffDiagFieldBudget K F q d0)
    (hvariance : SameViewVarianceBudget K F q d0) :
    Selection K F
      (planeOracleFlatSameViewSurface
        (K := K) (F := F) (d0 := d0) s B A) d0 :=
  (planeOracleFlatSameViewPointwiseSelectionData_of_budgets
    (K := K) (F := F) (q := q) (m := m) (d0 := d0)
    hq_pos s B A hoffdiag hvariance).toClaim1ToClaim2Selection

end Section6

end

end
end PCP.MRLowDegree
