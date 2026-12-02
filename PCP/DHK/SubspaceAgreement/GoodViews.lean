import PCP.DHK.SubspaceAgreement.LocalAffine
import Codes.ListDecoding.LocalDecoding

/-!
# Good local views in the subspace-agreement argument

This file formalizes the local objects of the Moshkovitz–Raz subspace-agreement argument that
Dinur–Harsha–Kindler use for Lemma 6.11 (the subspace-vs-point linearity test), before the
final stitching theorem.  It defines:

* agreement of a local affine answer with the point prover on one sampled affine subspace;
* distance of that local answer from the current heavy global candidates;
* pairwise agreement of two local affine answers on their affine intersection, and the
  resulting agreement graph on good views.

For a sampler whose fibers all have the same size, the accepting outside-list probability is the
average of the per-view masses.  The last theorem, `extractsGlobalOfGoodOutsideMass`, shows that
a stitched family of good views (`GoodViewStitchingData`) carrying positive accepting
outside-list mass yields a heavy global linear function outside the current list.
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability Codes

variable {K V View : Type*}

section LocalGoodViews

variable [Field K] [Fintype K] [DecidableEq K]
variable [AddCommGroup V] [Module K V] [Fintype V] [Nonempty V]
variable [Fintype View]

variable (S : AffineSubspaceSampler K V View)
variable (A : LocalAffineAnswers S)
variable (B : V → K)
variable (candidates : Finset (V →ₗ[K] K))

/-- The fiber of randomness over a fixed local view. -/
abbrev AffineSubspaceSampler.Fiber (view : View) : Type _ :=
  AffineCoset (K := K) (S.base view) (S.direction view)

/-- Evaluate a local affine answer on an explicitly supplied ambient point in its coset. -/
def LocalAffineAnswers.valueAtAmbient
    (view : View) (x : V) (hx : x - S.base view ∈ S.direction view) : K :=
  A.value ⟨view, ⟨x, hx⟩⟩

/--
A local affine answer is the restriction of a global linear function on a
sampled affine subspace.
-/
def LocalAffineAnswers.restrictsGlobalAtView
    (view : View) (g : V →ₗ[K] K) : Prop :=
  ∀ x : S.Fiber view, A.value ⟨view, x⟩ = g x.1

/-- Local acceptance mass on the fiber over one view. -/
def localPointAgreementMass (view : View) : ℝ :=
  eventProb (fun x : S.Fiber view => A.accepts B ⟨view, x⟩)

/-- Local acceptance mass outside the current global candidate list. -/
def localOutsideAgreementMass (view : View) : ℝ :=
  eventProb (fun x : S.Fiber view =>
    A.accepts B ⟨view, x⟩ ∧ outsideLinearList S.point B candidates ⟨view, x⟩)

/-- Agreement mass between one local affine answer and one global candidate on a fiber. -/
def localCandidateAgreementMass (view : View) (g : V →ₗ[K] K) : ℝ :=
  eventProb (fun x : S.Fiber view => A.value ⟨view, x⟩ = g x.1)

/-- A local view is far from every current heavy global candidate at threshold `β`. -/
def localFarFromCandidates (β : ℝ) (view : View) : Prop :=
  ∀ g : V →ₗ[K] K, g ∈ candidates → localCandidateAgreementMass S A view g < β

/--
The good-local-view predicate of the Moshkovitz–Raz argument: the view has local acceptance mass
at least `α` outside the current list, and its local answer agrees with every current candidate
on less than a `β` fraction of its fiber.
-/
def goodLocalView (α β : ℝ) (view : View) : Prop :=
  α ≤ localOutsideAgreementMass S A B candidates view ∧
    localFarFromCandidates S A candidates β view

/-- Two local affine answers agree at an ambient point in the intersection of their cosets. -/
def localAnswersAgreeAtAmbient
    (view₁ view₂ : View) (x : V)
    (hx₁ : x - S.base view₁ ∈ S.direction view₁)
    (hx₂ : x - S.base view₂ ∈ S.direction view₂) : Prop :=
  A.valueAtAmbient S view₁ x hx₁ = A.valueAtAmbient S view₂ x hx₂

/-- Pairwise local agreement on the affine intersection of two sampled subspaces. -/
def localAnswersAgreeOnIntersection (view₁ view₂ : View) : Prop :=
  ∀ (x : V)
      (hx₁ : x - S.base view₁ ∈ S.direction view₁)
      (hx₂ : x - S.base view₂ ∈ S.direction view₂),
    localAnswersAgreeAtAmbient S A view₁ view₂ x hx₁ hx₂

/--
An edge of the Moshkovitz–Raz agreement graph: both endpoints are good views and their local
affine answers agree on the affine intersection.
-/
def localAgreementGraphEdge (α β : ℝ) (view₁ view₂ : View) : Prop :=
  goodLocalView S A B candidates α β view₁ ∧
    goodLocalView S A B candidates α β view₂ ∧
      localAnswersAgreeOnIntersection S A view₁ view₂

omit [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] [Fintype View] in
theorem localAnswersAgreeOnIntersection_refl (view : View) :
    localAnswersAgreeOnIntersection S A view view := by
  intro x hx₁ hx₂
  rfl

omit [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] [Fintype View] in
theorem localAnswersAgreeOnIntersection_symm {view₁ view₂ : View}
    (h : localAnswersAgreeOnIntersection S A view₁ view₂) :
    localAnswersAgreeOnIntersection S A view₂ view₁ := by
  intro x hx₂ hx₁
  exact (h x hx₁ hx₂).symm

omit [Fintype K] [DecidableEq K] [Nonempty V] [Fintype View] in
theorem localOutsideAgreementMass_le_localPointAgreementMass (view : View) :
    localOutsideAgreementMass S A B candidates view ≤
      localPointAgreementMass S A B view := by
  exact eventProb_mono (fun x hx => hx.1)

/--
Uniform probability on a dependent sigma type is the average of the uniform
fiber probabilities when all fibers have the same nonzero cardinality.
-/
theorem eventProb_sigma_eq_avg_fiber_eventProb_of_fiber_card_const
    {α : Type*} {β : α → Type*}
    [Fintype α] [Nonempty α] [∀ a, Fintype (β a)] [∀ a, Nonempty (β a)]
    (n : ℕ) (hcard : ∀ a, Fintype.card (β a) = n)
    (E : Sigma β → Prop) :
    eventProb E =
      Probability.avg (fun a : α => eventProb (fun b : β a => E ⟨a, b⟩)) := by
  classical
  change Probability.avg (fun x : Sigma β => Agreement.propIndicator (E x)) =
    Probability.avg
      (fun a : α =>
        Probability.avg (fun b : β a => Agreement.propIndicator (E ⟨a, b⟩)))
  have hn_pos_nat : 0 < n := by
    rcases (inferInstance : Nonempty α) with ⟨a⟩
    rw [← hcard a]
    exact Fintype.card_pos
  have hn_ne : (n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hn_pos_nat
  have hα_ne : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := α))
  have hcard_sigma :
      Fintype.card (Sigma β) = Fintype.card α * n := by
    rw [Fintype.card_sigma]
    calc
      (∑ a : α, Fintype.card (β a)) = ∑ _a : α, n := by
        apply Finset.sum_congr rfl
        intro a _ha
        exact hcard a
      _ = Fintype.card α * n := by
        simp
  have hinner :
      (∑ a : α,
          (∑ b : β a, Agreement.propIndicator (E ⟨a, b⟩)) /
            (Fintype.card (β a) : ℝ)) =
        ∑ a : α,
          (∑ b : β a, Agreement.propIndicator (E ⟨a, b⟩)) / (n : ℝ) := by
    apply Finset.sum_congr rfl
    intro a _ha
    rw [hcard a]
  unfold Probability.avg
  rw [Fintype.sum_sigma, hcard_sigma, Nat.cast_mul, hinner]
  field_simp [hn_ne, hα_ne]
  have hsum_div :
      (∑ a : α,
          (∑ b : β a, Agreement.propIndicator (E ⟨a, b⟩)) / (n : ℝ)) =
        (∑ a : α, ∑ b : β a, Agreement.propIndicator (E ⟨a, b⟩)) / (n : ℝ) := by
    calc
      (∑ a : α,
          (∑ b : β a, Agreement.propIndicator (E ⟨a, b⟩)) / (n : ℝ)) =
          ∑ a : α,
            (∑ b : β a, Agreement.propIndicator (E ⟨a, b⟩)) * (n : ℝ)⁻¹ := by
            apply Finset.sum_congr rfl
            intro a _ha
            rw [div_eq_mul_inv]
      _ =
          (∑ a : α, ∑ b : β a, Agreement.propIndicator (E ⟨a, b⟩)) *
            (n : ℝ)⁻¹ := by
            rw [Finset.sum_mul]
      _ =
          (∑ a : α, ∑ b : β a, Agreement.propIndicator (E ⟨a, b⟩)) /
            (n : ℝ) := by
            rw [div_eq_mul_inv]
  rw [hsum_div]
  rw [mul_comm (n : ℝ), div_mul_cancel₀ _ hn_ne]

/-- A subspace sampler whose affine fibers all have one fixed cardinality. -/
structure AffineSubspaceSampler.UniformFiberCard where
  fiberCard : ℕ
  fiber_card : ∀ view : View, Fintype.card (S.Fiber view) = fiberCard

namespace AffineSubspaceSampler.UniformFiberCard

variable {S}

omit [Fintype K] [DecidableEq K] [Nonempty V] in
/-- Uniform-fiber Fubini formula for a local affine subspace sampler. -/
theorem eventProb_rand_eq_avg_fiber_eventProb
    [Nonempty View] (U : S.UniformFiberCard)
    (E : S.Rand → Prop) :
    eventProb E =
      Probability.avg (fun view : View => eventProb (fun x : S.Fiber view => E ⟨view, x⟩)) := by
  exact eventProb_sigma_eq_avg_fiber_eventProb_of_fiber_card_const
    (n := U.fiberCard) U.fiber_card E

omit [Fintype K] [DecidableEq K] [Nonempty V] in
/--
The accepting outside-list probability is the average of the per-view outside
agreement masses for a uniform-fiber sampler.
-/
theorem eventProb_accepts_outside_eq_avg_localOutsideAgreementMass
    [Nonempty View] (U : S.UniformFiberCard) :
    eventProb (fun R : S.Rand =>
      A.accepts B R ∧ outsideLinearList S.point B candidates R) =
      Probability.avg (fun view : View =>
        localOutsideAgreementMass S A B candidates view) := by
  exact U.eventProb_rand_eq_avg_fiber_eventProb
    (fun R : S.Rand => A.accepts B R ∧ outsideLinearList S.point B candidates R)

omit [Fintype K] [DecidableEq K] [Nonempty V] in
/--
If a uniform-fiber sampler accepts outside the current list with probability
greater than `ε`, then at least one local view has outside agreement mass
greater than `ε`.
-/
theorem exists_view_localOutsideAgreementMass_gt_of_eventProb_gt
    [Nonempty View] (U : S.UniformFiberCard) {ε : ℝ}
    (hε :
      ε < eventProb (fun R : S.Rand =>
        A.accepts B R ∧ outsideLinearList S.point B candidates R)) :
    ∃ view : View, ε < localOutsideAgreementMass S A B candidates view := by
  classical
  by_contra hnone
  have hall :
      ∀ view : View, localOutsideAgreementMass S A B candidates view ≤ ε := by
    intro view
    exact le_of_not_gt (by
      intro hgt
      exact hnone ⟨view, hgt⟩)
  have havg_le :
      Probability.avg (fun view : View => localOutsideAgreementMass S A B candidates view) ≤
        Probability.avg (fun _view : View => ε) :=
    Probability.avg_le_avg' hall
  have hconst : Probability.avg (fun _view : View => ε) = ε := by
    unfold Probability.avg
    have hcard : (Fintype.card View : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero (α := View))
    simp [Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hconst] at havg_le
  rw [U.eventProb_accepts_outside_eq_avg_localOutsideAgreementMass
    (A := A) (B := B) (candidates := candidates)] at hε
  linarith

end AffineSubspaceSampler.UniformFiberCard

omit [Fintype K] [DecidableEq K] [Nonempty V] [Fintype View] in
theorem localCandidateAgreementMass_eq_one_of_restrictsGlobalAtView
    {view : View} {g : V →ₗ[K] K}
    (hrestrict : A.restrictsGlobalAtView S view g) :
    localCandidateAgreementMass S A view g = 1 := by
  classical
  have hevent :
      (fun x : S.Fiber view => A.value ⟨view, x⟩ = g x.1) =
        fun _x : S.Fiber view => True := by
    funext x
    apply propext
    constructor
    · intro _h
      trivial
    · intro _h
      exact hrestrict x
  rw [localCandidateAgreementMass, hevent]
  unfold eventProb Probability.avg
  have hcard : (Fintype.card (S.Fiber view) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [Finset.sum_const, nsmul_eq_mul, hcard]

omit [Fintype K] [DecidableEq K] [Nonempty V] [Fintype View] in
theorem not_farFromCandidates_of_restricts_candidate
    {β : ℝ} {view : View} {g : V →ₗ[K] K}
    (hβ : β ≤ 1)
    (hrestrict : A.restrictsGlobalAtView S view g)
    (hmem : g ∈ candidates) :
    ¬ localFarFromCandidates S A candidates β view := by
  intro hfar
  have hone := localCandidateAgreementMass_eq_one_of_restrictsGlobalAtView
    (S := S) (A := A) hrestrict
  have hlt : localCandidateAgreementMass S A view g < β := hfar g hmem
  rw [hone] at hlt
  linarith

/--
A stitched family of good local views: a predicate `goodView`, a global linear function `global`
to which the local answer of every view in the family restricts, and the bound that for every
point event `E`, sampling a view in the family together with a point in `E` has probability at
most the uniform probability of `E`.  In the Moshkovitz–Raz argument such a family comes from
the geometric stitching theorem; here both the family and the domination bound are data of the
structure, and `goodView` need not imply `goodLocalView`.
-/
structure GoodViewStitchingData where
  goodView : View → Prop
  global : V →ₗ[K] K
  restricts_good :
    ∀ view : View, goodView view → A.restrictsGlobalAtView S view global
  pointMarginalDomination :
    ∀ E : V → Prop,
      eventProb (fun R : S.Rand => goodView R.1 ∧ E (S.point R)) ≤ eventProb E

namespace GoodViewStitchingData

variable {S : AffineSubspaceSampler K V View}
variable {A : LocalAffineAnswers S}
variable {B : V → K}
variable {candidates : Finset (V →ₗ[K] K)}

omit [Fintype K] [DecidableEq K] [Nonempty V] in
theorem accepts_implies_global_agreement
    (D : GoodViewStitchingData S A)
    {R : S.Rand}
    (hgood : D.goodView R.1)
    (hacc : A.accepts B R) :
    B (S.point R) = D.global (S.point R) := by
  have hrestrict := D.restricts_good R.1 hgood R.2
  have haccept : A.value R = B (S.point R) := hacc
  exact haccept.symm.trans hrestrict

omit [Fintype K] [DecidableEq K] [Nonempty V] in
/--
If accepted outside-list samples whose view lies in the stitched family have mass at least `τ`,
then the stitched global function agrees with `B` on at least a `τ` fraction of points.  The
proof applies `pointMarginalDomination` to the event `B x = global x`.
-/
theorem linearAgreementProb_ge_of_goodOutsideMass
    (D : GoodViewStitchingData S A)
    {τ : ℝ}
    (hmass :
      τ ≤ eventProb (fun R : S.Rand =>
        D.goodView R.1 ∧ A.accepts B R ∧ outsideLinearList S.point B candidates R)) :
    τ ≤ linearAgreementProb B D.global := by
  have hsubset :
      ∀ R : S.Rand,
        D.goodView R.1 ∧ A.accepts B R ∧ outsideLinearList S.point B candidates R →
          D.goodView R.1 ∧ B (S.point R) = D.global (S.point R) := by
    intro R hR
    exact ⟨hR.1, D.accepts_implies_global_agreement hR.1 hR.2.1⟩
  have hmono := eventProb_mono hsubset
  have hdom := D.pointMarginalDomination
    (fun x : V => B x = D.global x)
  exact hmass.trans (hmono.trans hdom)

omit [Fintype K] [DecidableEq K] [Nonempty V] in
/--
If accepted outside-list samples whose view lies in the stitched family have mass at least
`τ > 0`, then the stitched global function is not in the current candidate list.
-/
theorem global_not_mem_candidates_of_goodOutsideMass_pos
    (D : GoodViewStitchingData S A)
    {τ : ℝ} (hτ_pos : 0 < τ)
    (hmass :
      τ ≤ eventProb (fun R : S.Rand =>
        D.goodView R.1 ∧ A.accepts B R ∧ outsideLinearList S.point B candidates R)) :
    D.global ∉ candidates := by
  have hprob_pos :
      0 < eventProb (fun R : S.Rand =>
        D.goodView R.1 ∧ A.accepts B R ∧ outsideLinearList S.point B candidates R) :=
    hτ_pos.trans_le hmass
  rcases exists_of_eventProb_pos
      (fun R : S.Rand =>
        D.goodView R.1 ∧ A.accepts B R ∧ outsideLinearList S.point B candidates R)
      hprob_pos with ⟨R, hgood, hacc, houtside⟩
  intro hmem
  have hagree : B (S.point R) = D.global (S.point R) :=
    D.accepts_implies_global_agreement hgood hacc
  exact houtside D.global hmem hagree

omit [Fintype K] [DecidableEq K] [Nonempty V] in
/--
A stitched family of good local views whose accepted outside-list mass is at least `τ > 0`
yields a global linear function that agrees with `B` on at least a `τ` fraction of points and is
not in the current candidate list.
-/
theorem extractsGlobalOfGoodOutsideMass
    (D : GoodViewStitchingData S A)
    {τ : ℝ} (hτ_pos : 0 < τ)
    (hmass :
      τ ≤ eventProb (fun R : S.Rand =>
        D.goodView R.1 ∧ A.accepts B R ∧ outsideLinearList S.point B candidates R)) :
    τ ≤ linearAgreementProb B D.global ∧ D.global ∉ candidates :=
  ⟨D.linearAgreementProb_ge_of_goodOutsideMass hmass,
    D.global_not_mem_candidates_of_goodOutsideMass_pos hτ_pos hmass⟩

end GoodViewStitchingData

end LocalGoodViews

end HadLintest

end

end PCP.DHK
