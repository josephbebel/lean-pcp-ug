import UniqueGames.ConstantRegime.MixedGrassmann.CollisionBudgetF2

/-!
# Fixed-pair quotient collisions for the singleton mixed-Grassmann route

The singleton projection proof only needs one distributional fact about the quotient-patch
sampler: for any fixed unequal right labels, a uniform quotient patch identifies them with small
probability.  This file proves the bookkeeping step from that fixed-pair statement to the
sampler-facing `QuotientPatchCollisionBound` used by the mixed sampler.

The concrete binary kernel-counting result and sampler-facing bound are supplied by
`quotientPatchKernelCollisionBoundF2` and `quotientPatchCollisionBoundF2` in
`QuotientPatchKernelF2.lean`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

universe u v

/-- Uniform collision mass of one fixed pair of labels under the quotient-patch sampler. -/
def quotientPatchPairCollisionMass
    (q m r : ℕ) [NeZero q]
    (x y : AffineLabelSpace q m) : ℝ :=
  Probability.avg (fun patch : QuotientPatch q m r =>
    if patch.eval x = patch.eval y then (1 : ℝ) else 0)

section
open UniqueGames.AffineMapData

/-- Linear part of a concrete affine map, evaluated on a displacement vector. -/
def _root_.UniqueGames.AffineMapData.linearEval
    {q m r : ℕ} [NeZero q]
    (A : AffineMapData q m r) (d : AffineLabelSpace q m) : SmallLabelSpace q r :=
  fun j => ∑ i : Fin m, A.lin j i * d i

@[simp]
theorem _root_.UniqueGames.AffineMapData.linearEval_apply
    {q m r : ℕ} [NeZero q]
    (A : AffineMapData q m r) (d : AffineLabelSpace q m) (j : Fin r) :
    A.linearEval d j = ∑ i : Fin m, A.lin j i * d i := rfl

theorem _root_.UniqueGames.AffineMapData.linearEval_sub_apply
    {q m r : ℕ} [NeZero q]
    (A : AffineMapData q m r) (x y : AffineLabelSpace q m) (j : Fin r) :
    A.linearEval (x - y) j =
      (∑ i : Fin m, A.lin j i * x i) - ∑ i : Fin m, A.lin j i * y i := by
  simp [linearEval, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem _root_.UniqueGames.AffineMapData.eval_eq_eval_iff_linearEval_sub_eq_zero
    {q m r : ℕ} [NeZero q]
    (A : AffineMapData q m r) (x y : AffineLabelSpace q m) :
    A.eval x = A.eval y ↔ A.linearEval (x - y) = 0 := by
  constructor
  · intro h
    ext j
    have hj : (∑ i : Fin m, A.lin j i * x i) + A.shift j =
        (∑ i : Fin m, A.lin j i * y i) + A.shift j := by
      simpa [eval] using congrFun h j
    have hsum : (∑ i : Fin m, A.lin j i * x i) =
        ∑ i : Fin m, A.lin j i * y i := add_right_cancel hj
    rw [linearEval_sub_apply, hsum]
    simp
  · intro h
    ext j
    have hj : A.linearEval (x - y) j = 0 := by
      simpa using congrFun h j
    have hdiff :
        (∑ i : Fin m, A.lin j i * x i) - ∑ i : Fin m, A.lin j i * y i = 0 := by
      rw [linearEval_sub_apply] at hj
      exact hj
    have hsum : (∑ i : Fin m, A.lin j i * x i) =
        ∑ i : Fin m, A.lin j i * y i := sub_eq_zero.mp hdiff
    simp [eval, hsum]

end

section

theorem _root_.UniqueGames.QuotientPatch.eval_eq_eval_iff_linearEval_sub_eq_zero
    {q m r : ℕ} [NeZero q]
    (patch : QuotientPatch q m r) (x y : AffineLabelSpace q m) :
    patch.eval x = patch.eval y ↔ patch.data.linearEval (x - y) = 0 := by
  exact patch.data.eval_eq_eval_iff_linearEval_sub_eq_zero x y

end

/-- Uniform mass that the linear part of a quotient patch kills a fixed displacement. -/
def quotientPatchKernelCollisionMass
    (q m r : ℕ) [NeZero q]
    (d : AffineLabelSpace q m) : ℝ :=
  Probability.avg (fun patch : QuotientPatch q m r =>
    if patch.data.linearEval d = 0 then (1 : ℝ) else 0)

theorem quotientPatchPairCollisionMass_eq_kernelCollisionMass
    (q m r : ℕ) [NeZero q]
    (x y : AffineLabelSpace q m) :
    quotientPatchPairCollisionMass q m r x y =
      quotientPatchKernelCollisionMass q m r (x - y) := by
  unfold quotientPatchPairCollisionMass quotientPatchKernelCollisionMass
  apply avg_congr
  intro patch
  simp [QuotientPatch.eval_eq_eval_iff_linearEval_sub_eq_zero]

theorem sub_ne_zero_of_ne
    {q m : ℕ} [NeZero q] {x y : AffineLabelSpace q m}
    (hxy : x ≠ y) :
    x - y ≠ 0 := by
  intro hsub
  apply hxy
  exact sub_eq_zero.mp hsub

/--
Fixed-pair quotient-patch collision bound.

This is the clean geometric target: every unequal pair of right labels collides under a uniform
surjective quotient patch with probability at most `χ`.
-/
structure QuotientPatchPairCollisionBound (q r : ℕ) [NeZero q] (χ : ℝ) : Prop where
  nonneg : 0 ≤ χ
  pairCollisionMass_le :
    ∀ {m : ℕ} [Nonempty (QuotientPatch q m r)]
      {x y : AffineLabelSpace q m}, x ≠ y →
      quotientPatchPairCollisionMass q m r x y ≤ χ

/--
Kernel-counting target for quotient patches.

For every nonzero displacement `d`, a uniform surjective quotient patch kills `d` with
probability at most `χ`.
-/
structure QuotientPatchKernelCollisionBound (q r : ℕ) [NeZero q] (χ : ℝ) : Prop where
  nonneg : 0 ≤ χ
  kernelCollisionMass_le :
    ∀ {m : ℕ} [Nonempty (QuotientPatch q m r)]
      {d : AffineLabelSpace q m}, d ≠ 0 →
      quotientPatchKernelCollisionMass q m r d ≤ χ

theorem quotientPatchPairCollisionBound_of_kernelCollisionBound
    {q r : ℕ} [NeZero q] {χ : ℝ}
    (H : QuotientPatchKernelCollisionBound q r χ) :
    QuotientPatchPairCollisionBound q r χ := by
  refine ⟨H.nonneg, ?_⟩
  intro m hQ x y hxy
  rw [quotientPatchPairCollisionMass_eq_kernelCollisionMass]
  exact H.kernelCollisionMass_le (sub_ne_zero_of_ne hxy)

lemma mixedGrassmann_avg_prod_eq_avg_avg
    {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    Probability.avg (fun p : α × β => f p.1 p.2) =
      Probability.avg (fun a : α => Probability.avg (fun b : β => f a b)) := by
  classical
  unfold Probability.avg
  simp only [Fintype.card_prod]
  rw [Fintype.sum_prod_type]
  have hsumDiv :
      (∑ a : α, (∑ b : β, f a b) / (Fintype.card β : ℝ)) =
        (∑ a : α, ∑ b : β, f a b) / (Fintype.card β : ℝ) := by
    simpa using
      (Finset.sum_div (s := (Finset.univ : Finset α))
        (f := fun a : α => ∑ b : β, f a b) (a := (Fintype.card β : ℝ))).symm
  rw [hsumDiv]
  simp [div_div]
  rw [mul_comm (Fintype.card β : ℝ) (Fintype.card α : ℝ)]

lemma mixedGrassmann_avg_prod_le_of_right_avg_le
    {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    {f : α → β → ℝ} {χ : ℝ}
    (hχ0 : 0 ≤ χ)
    (hf : ∀ a, Probability.avg (fun b : β => f a b) ≤ χ) :
    Probability.avg (fun p : α × β => f p.1 p.2) ≤ χ := by
  classical
  by_cases hα : Nonempty α
  · let := hα
    rw [mixedGrassmann_avg_prod_eq_avg_avg]
    calc
      Probability.avg (fun a : α => Probability.avg (fun b : β => f a b))
          ≤ Probability.avg (fun _ : α => χ) :=
            projectionAvg_le_avg_of_mono hf
      _ = χ := avg_const χ
  · have : IsEmpty α := not_nonempty_iff.mp hα
    simp [Probability.avg, hχ0]

theorem quotientPatchCollisionBound_of_pairCollisionBound
    {q r : ℕ} [NeZero q] {χ : ℝ}
    (H : QuotientPatchPairCollisionBound q r χ) :
    QuotientPatchCollisionBound.{u, v} q r χ := by
  classical
  refine ⟨?_⟩
  intro D G hQ labU labV
  let Q := QuotientPatch q G.b r
  let pairPred : (G.U × Fin D) → Q → Prop := fun uk patch =>
    patch.eval ((G.proj uk.1 uk.2).eval (labU uk.1)) =
        patch.eval (labV (G.edgeVertex uk.1 uk.2)) ∧
      (G.proj uk.1 uk.2).eval (labU uk.1) ≠ labV (G.edgeVertex uk.1 uk.2)
  have hmass_avg :
      CompatibleEdgeMass.weightedMass
          (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
          (AffineProjectionQuotientEdge.singletonFalseCollision labU labV) =
        Probability.avg (fun e : AffineProjectionQuotientEdge G r =>
          if AffineProjectionQuotientEdge.singletonFalseCollision labU labV e then
            (1 : ℝ)
          else 0) := by
    exact AffineProjectionQuotientEdge.uniformEdgeWeight_weightedMass_eq_avg
      (G := G) (r := r)
      (pred := AffineProjectionQuotientEdge.singletonFalseCollision labU labV)
  have havg_equiv :
      Probability.avg (fun e : AffineProjectionQuotientEdge G r =>
          if AffineProjectionQuotientEdge.singletonFalseCollision labU labV e then
            (1 : ℝ)
          else 0) =
        Probability.avg (fun p : (G.U × Fin D) × Q =>
          if pairPred p.1 p.2 then (1 : ℝ) else 0) := by
    refine avg_equiv
      (AffineProjectionQuotientEdge.quotientOuterPatchEquiv (G := G) (r := r))
      (fun e : AffineProjectionQuotientEdge G r =>
        if AffineProjectionQuotientEdge.singletonFalseCollision labU labV e then
          (1 : ℝ)
        else 0)
      (fun p : (G.U × Fin D) × Q =>
        if pairPred p.1 p.2 then (1 : ℝ) else 0)
      ?_
    intro e
    rcases e with ⟨u, k, patch⟩
    simp [pairPred, AffineProjectionQuotientEdge.singletonFalseCollision,
      AffineProjectionQuotientEdge.quotientOuterPatchEquiv,
      AffineProjectionQuotientEdge.equivProd]
    congr 1
  have hright :
      ∀ uk : G.U × Fin D,
        Probability.avg (fun patch : Q => if pairPred uk patch then (1 : ℝ) else 0) ≤ χ := by
    intro uk
    let x : AffineLabelSpace q G.b := (G.proj uk.1 uk.2).eval (labU uk.1)
    let y : AffineLabelSpace q G.b := labV (G.edgeVertex uk.1 uk.2)
    by_cases hxy : x = y
    · have hzero :
        Probability.avg (fun patch : Q => if pairPred uk patch then (1 : ℝ) else 0) = 0 := by
          have hpoint : ∀ patch : Q, (if pairPred uk patch then (1 : ℝ) else 0) = 0 := by
            intro patch
            simp [pairPred, x, y, hxy]
          have hcongr := avg_congr
            (f := fun patch : Q => if pairPred uk patch then (1 : ℝ) else 0)
            (g := fun _ : Q => 0) hpoint
          simpa [Probability.avg] using hcongr
      rw [hzero]
      exact H.nonneg
    · calc
        Probability.avg (fun patch : Q => if pairPred uk patch then (1 : ℝ) else 0)
            = quotientPatchPairCollisionMass q G.b r x y := by
              unfold quotientPatchPairCollisionMass
              apply avg_congr
              intro patch
              simp [pairPred, x, y, hxy]
        _ ≤ χ := H.pairCollisionMass_le hxy
  calc
    CompatibleEdgeMass.weightedMass
        (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
        (AffineProjectionQuotientEdge.singletonFalseCollision labU labV)
        =
      Probability.avg (fun e : AffineProjectionQuotientEdge G r =>
        if AffineProjectionQuotientEdge.singletonFalseCollision labU labV e then
          (1 : ℝ)
        else 0) := hmass_avg
    _ = Probability.avg (fun p : (G.U × Fin D) × Q =>
          if pairPred p.1 p.2 then (1 : ℝ) else 0) := havg_equiv
    _ ≤ χ := mixedGrassmann_avg_prod_le_of_right_avg_le H.nonneg hright

theorem quotientPatchCollisionBound_of_kernelCollisionBound
    {q r : ℕ} [NeZero q] {χ : ℝ}
    (H : QuotientPatchKernelCollisionBound q r χ) :
    QuotientPatchCollisionBound.{u, v} q r χ :=
  quotientPatchCollisionBound_of_pairCollisionBound
    (quotientPatchPairCollisionBound_of_kernelCollisionBound H)

/--
Binary collision-budget closure from the fixed-pair counting theorem.

The theorem still requires the genuine kernel-counting input, but the input is now stated at the
fixed-pair quotient-patch level rather than at the outer-sampler level.
-/
theorem quotientPatchCollisionBoundF2_of_pairCollisionBudget
    {r : ℕ}
    (H : QuotientPatchPairCollisionBound 2 r (binaryQuotientCollisionBudgetF2 r)) :
    QuotientPatchCollisionBound.{u, v} 2 r (binaryQuotientCollisionBudgetF2 r) :=
  quotientPatchCollisionBound_of_pairCollisionBound H

/--
Binary collision-budget closure from the nonzero-kernel counting theorem.

A random surjective binary quotient patch should kill each fixed nonzero
displacement with probability at most `2 / 2^r`.
-/
theorem quotientPatchCollisionBoundF2_of_kernelCollisionBudget
    {r : ℕ}
    (H : QuotientPatchKernelCollisionBound 2 r (binaryQuotientCollisionBudgetF2 r)) :
    QuotientPatchCollisionBound.{u, v} 2 r (binaryQuotientCollisionBudgetF2 r) :=
  quotientPatchCollisionBound_of_kernelCollisionBound H

end

end UniqueGames.ConstantRegime
