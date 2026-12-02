import Games.BVY.Concat
import Games.Fortification.TensorPower

/-!
# Products of concatenated games

The product `G'₁ ⊗ G'₂` of two concatenated games is again a concatenated game, of the product of
the two inner games.  This is `ConcatData.tensor` below, together with `simTensor`, which exhibits
the reshuffling of hidden-edge types as an `ESim` (so the two games have the same value and the
same substrategy values).

The identity used in the proof of Proposition 4.1 of Bavarian–Vidick–Yuen, *Parallel repetition
via fortification: analytic view and the quantum case* (arXiv:1603.05349), is `collapseW_tensor`:
**collapsing along a product concatenation is collapsing coordinatewise.**  Fixing the first
coordinate's inner question and inner answer turns an outer weighting of the product into an outer
weighting of the second factor alone, and the alphabet that enters the estimate is that of the
first factor's **inner** game.

The `m`-fold versions (`ConcatData.pow`, `tensorPowE`, `simPow`) are in `Games.BVY.PR2`.

## References

* [BVY] M. Bavarian, T. Vidick, H. Yuen, *Parallel repetition via fortification: analytic view
  and the quantum case*, arXiv:1603.05349.
-/

namespace Games.BVY

open Games Games.Fortification
open scoped BigOperators
open Probability

noncomputable section

/-! ## Two more regroupings -/

section Regroup

variable {S₁ C₁ S₂ C₂ : Type*} [Fintype S₁] [Fintype C₁] [Fintype S₂] [Fintype C₂]

/-- Reordering a four-fold sum: `(s₁, s₂, a₁, a₂) ↦ (s₂, a₂, s₁, a₁)`. -/
theorem sum4_reorder (g : S₁ → C₁ → S₂ → C₂ → ℝ) :
    (∑ s₁ : S₁, ∑ s₂ : S₂, ∑ a₁ : C₁, ∑ a₂ : C₂, g s₁ a₁ s₂ a₂) =
      ∑ s₂ : S₂, ∑ a₂ : C₂, ∑ s₁ : S₁, ∑ a₁ : C₁, g s₁ a₁ s₂ a₂ := by
  have h1 : (∑ s₁ : S₁, ∑ s₂ : S₂, ∑ a₁ : C₁, ∑ a₂ : C₂, g s₁ a₁ s₂ a₂) =
      ∑ s₁ : S₁, ∑ a₁ : C₁, ∑ s₂ : S₂, ∑ a₂ : C₂, g s₁ a₁ s₂ a₂ :=
    Finset.sum_congr rfl fun s₁ _ => Finset.sum_comm
  rw [h1]
  exact sum_swap4 (fun s₁ a₁ s₂ a₂ => g s₁ a₁ s₂ a₂)

variable [DecidableEq C₁] [DecidableEq C₂]

omit [Fintype C₁] [Fintype C₂] in
/-- An indicator of a pair equality splits. -/
theorem ite_pair_split (p : C₁) (a₁ : C₁) (q : C₂) (a₂ : C₂) (v : ℝ) :
    (if (p, q) = (a₁, a₂) then v else 0) =
      (if p = a₁ then (1 : ℝ) else 0) * (if q = a₂ then v else 0) := by
  by_cases h1 : p = a₁ <;> by_cases h2 : q = a₂ <;> simp [h1, h2, Prod.ext_iff]

end Regroup

/-! ## Evaluating the question law of a tensor game -/

section TensorQ

variable {X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁]
variable [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂]
variable [DecidableEq X₁] [DecidableEq Y₁] [DecidableEq X₂] [DecidableEq Y₂]

/-- The question law of a tensor game factors: the reshuffle in `Game.tensor` is a bijection. -/
theorem tensor_q_apply (G₁ : Game X₁ Y₁ A₁ B₁) (G₂ : Game X₂ Y₂ A₂ B₂)
    (x : X₁ × X₂) (y : Y₁ × Y₂) :
    (((G₁.tensor G₂).q.p (x, y) : NNReal) : ℝ) =
      (G₁.q.p (x.1, y.1) : ℝ) * (G₂.q.p (x.2, y.2) : ℝ) := by
  classical
  have hinj : ∀ w : (X₁ × Y₁) × (X₂ × Y₂),
      Game.tensorShuffle w = (x, y) ↔ w = ((x.1, y.1), (x.2, y.2)) := by
    intro w
    constructor
    · intro h
      obtain ⟨⟨w11, w12⟩, ⟨w21, w22⟩⟩ := w
      obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      simp only [Game.tensorShuffle_apply, Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := h
      subst h1; subst h2; subst h3; subst h4
      rfl
    · rintro rfl
      rfl
  rw [Game.tensor_q, FDist.map_apply]
  unfold FDist.probNNReal
  rw [Finset.sum_eq_single ((x.1, y.1), (x.2, y.2))
    (fun w _ hw => by rw [ite_eq_right (fun hc => hw ((hinj w).mp hc))])
    (fun hmem => absurd (Finset.mem_univ ((x.1, y.1), (x.2, y.2))) hmem)]
  rw [ite_eq_left ((hinj _).mpr rfl), FDist.prod_apply]
  push_cast
  ring

end TensorQ

/-! ## The product of two concatenations -/

namespace ConcatData

section Tensor

variable {X₁ Y₁ A₁ B₁ S₁ T₁ W₁ Z₁ C₁ D₁ : Type*}
variable {X₂ Y₂ A₂ B₂ S₂ T₂ W₂ Z₂ C₂ D₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁]
variable [Fintype S₁] [Fintype T₁] [Fintype W₁] [Fintype Z₁] [Fintype C₁] [Fintype D₁]
variable [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂]
variable [Fintype S₂] [Fintype T₂] [Fintype W₂] [Fintype Z₂] [Fintype C₂] [Fintype D₂]

/-- **The product of two concatenations**, a concatenation of the product of the inner games. -/
def tensor (c₁ : ConcatData X₁ Y₁ A₁ B₁ S₁ T₁ W₁ Z₁ C₁ D₁)
    (c₂ : ConcatData X₂ Y₂ A₂ B₂ S₂ T₂ W₂ Z₂ C₂ D₂) :
    ConcatData (X₁ × X₂) (Y₁ × Y₂) (A₁ × A₂) (B₁ × B₂) (S₁ × S₂) (T₁ × T₂)
      (W₁ × W₂) (Z₁ × Z₂) (C₁ × C₂) (D₁ × D₂) where
  ρ₁ := c₁.ρ₁.prod c₂.ρ₁
  ρ₂ := c₁.ρ₂.prod c₂.ρ₂
  leftQ := fun x s => (c₁.leftQ x.1 s.1, c₂.leftQ x.2 s.2)
  rightQ := fun y t => (c₁.rightQ y.1 t.1, c₂.rightQ y.2 t.2)
  readA := fun x s a => (c₁.readA x.1 s.1 a.1, c₂.readA x.2 s.2 a.2)
  readB := fun y t b => (c₁.readB y.1 t.1 b.1, c₂.readB y.2 t.2 b.2)

/-- The reshuffle of hidden-edge types: `((x₁,y₁),(s₁,t₁)), ((x₂,y₂),(s₂,t₂))` becomes
`((x₁,x₂),(y₁,y₂)), ((s₁,s₂),(t₁,t₂))`. -/
def tensorEquiv :
    (((X₁ × Y₁) × (S₁ × T₁)) × ((X₂ × Y₂) × (S₂ × T₂))) ≃
      (((X₁ × X₂) × (Y₁ × Y₂)) × ((S₁ × S₂) × (T₁ × T₂))) where
  toFun := fun ω =>
    (((ω.1.1.1, ω.2.1.1), (ω.1.1.2, ω.2.1.2)), ((ω.1.2.1, ω.2.2.1), (ω.1.2.2, ω.2.2.2)))
  invFun := fun ν =>
    (((ν.1.1.1, ν.1.2.1), (ν.2.1.1, ν.2.2.1)), ((ν.1.1.2, ν.1.2.2), (ν.2.1.2, ν.2.2.2)))
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

variable [DecidableEq X₁] [DecidableEq Y₁] [DecidableEq X₂] [DecidableEq Y₂]

/-- **The product of two concatenated games is the concatenated game of the product**, up to the
reshuffle of hidden-edge types. -/
def simTensor (c₁ : ConcatData X₁ Y₁ A₁ B₁ S₁ T₁ W₁ Z₁ C₁ D₁)
    (c₂ : ConcatData X₂ Y₂ A₂ B₂ S₂ T₂ W₂ Z₂ C₂ D₂)
    (G₁ : Game X₁ Y₁ A₁ B₁) (G₂ : Game X₂ Y₂ A₂ B₂) :
    ESim ((c₁.game G₁).tensor (c₂.game G₂)) ((c₁.tensor c₂).game (G₁.tensor G₂)) where
  e := tensorEquiv
  hq := by
    intro ω
    show (((G₁.tensor G₂).q.prod
        (((c₁.tensor c₂).ρ₁).prod ((c₁.tensor c₂).ρ₂))).p (tensorEquiv ω) : ℝ) =
      (((c₁.game G₁).q.prod (c₂.game G₂).q).p ω : ℝ)
    rw [FDist.prod_apply, FDist.prod_apply, FDist.prod_apply]
    show ((((G₁.tensor G₂).q.p ((ω.1.1.1, ω.2.1.1), (ω.1.1.2, ω.2.1.2)) : NNReal) : ℝ) *
        (((c₁.ρ₁.prod c₂.ρ₁).p (ω.1.2.1, ω.2.2.1) : NNReal) *
          ((c₁.ρ₂.prod c₂.ρ₂).p (ω.1.2.2, ω.2.2.2) : NNReal) : NNReal)) = _
    rw [tensor_q_apply, FDist.prod_apply, FDist.prod_apply]
    show _ = (((G₁.q.prod (c₁.ρ₁.prod c₁.ρ₂)).p ω.1 : NNReal) : ℝ) *
      (((G₂.q.prod (c₂.ρ₁.prod c₂.ρ₂)).p ω.2 : NNReal) : ℝ)
    rw [FDist.prod_apply, FDist.prod_apply, FDist.prod_apply, FDist.prod_apply]
    push_cast
    ring
  hl := fun _ => rfl
  hr := fun _ => rfl
  hacc := fun _ _ _ => Iff.rfl

/-! ### Collapsing along a product concatenation -/

variable [DecidableEq A₁] [DecidableEq B₁] [DecidableEq A₂] [DecidableEq B₂]

/-- **The slice of an outer weighting**: fix the first coordinate's inner question and inner
answer, collapsing the first coordinate away.  What is left is an outer weighting of the second
factor. -/
def sliceW (c₁ : ConcatData X₁ Y₁ A₁ B₁ S₁ T₁ W₁ Z₁ C₁ D₁)
    (F : (W₁ × W₂) → (C₁ × C₂) → ℝ) (x₁ : X₁) (a₁ : A₁) : W₂ → C₂ → ℝ :=
  fun w a => c₁.collapseW (fun w₁ a' => F (w₁, w) (a', a)) x₁ a₁

/-- Bob's slice. -/
def sliceZ (c₁ : ConcatData X₁ Y₁ A₁ B₁ S₁ T₁ W₁ Z₁ C₁ D₁)
    (H : (Z₁ × Z₂) → (D₁ × D₂) → ℝ) (y₁ : Y₁) (b₁ : B₁) : Z₂ → D₂ → ℝ :=
  fun z b => c₁.collapseZ (fun z₁ b' => H (z₁, z) (b', b)) y₁ b₁

omit [DecidableEq X₁] [DecidableEq Y₁] [DecidableEq X₂] [DecidableEq Y₂]
    [DecidableEq B₁] [DecidableEq B₂] in
/-- **Collapsing along a product concatenation is collapsing coordinatewise.**

This is the identity that makes the additive error in Proposition 4.1 of [BVY] depend on the
alphabet of the **inner** game: the first coordinate has been collapsed to a single inner answer
`a₁`. -/
theorem collapseW_tensor (c₁ : ConcatData X₁ Y₁ A₁ B₁ S₁ T₁ W₁ Z₁ C₁ D₁)
    (c₂ : ConcatData X₂ Y₂ A₂ B₂ S₂ T₂ W₂ Z₂ C₂ D₂)
    (F : (W₁ × W₂) → (C₁ × C₂) → ℝ) (x₁ : X₁) (x₂ : X₂) (a₁ : A₁) (a₂ : A₂) :
    (c₁.tensor c₂).collapseW F (x₁, x₂) (a₁, a₂) =
      c₂.collapseW (c₁.sliceW F x₁ a₁) x₂ a₂ := by
  classical
  set g : S₁ → C₁ → S₂ → C₂ → ℝ := fun s₁ b₁ s₂ b₂ =>
    ((c₁.ρ₁.p s₁ : ℝ) * (if c₁.readA x₁ s₁ b₁ = a₁ then (1 : ℝ) else 0)) *
      ((c₂.ρ₁.p s₂ : ℝ) *
        (if c₂.readA x₂ s₂ b₂ = a₂ then F (c₁.leftQ x₁ s₁, c₂.leftQ x₂ s₂) (b₁, b₂) else 0))
    with hgdef
  have hg : ∀ (s₁ : S₁) (b₁ : C₁) (s₂ : S₂) (b₂ : C₂), g s₁ b₁ s₂ b₂ =
      ((c₁.ρ₁.p s₁ : ℝ) * (if c₁.readA x₁ s₁ b₁ = a₁ then (1 : ℝ) else 0)) *
        ((c₂.ρ₁.p s₂ : ℝ) *
          (if c₂.readA x₂ s₂ b₂ = a₂ then F (c₁.leftQ x₁ s₁, c₂.leftQ x₂ s₂) (b₁, b₂) else 0)) :=
    fun _ _ _ _ => rfl
  have hL : (c₁.tensor c₂).collapseW F (x₁, x₂) (a₁, a₂) =
      ∑ s₁ : S₁, ∑ s₂ : S₂, ∑ b₁ : C₁, ∑ b₂ : C₂, g s₁ b₁ s₂ b₂ := by
    unfold collapseW
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
    show (((c₁.ρ₁.prod c₂.ρ₁).p (s₁, s₂) : NNReal) : ℝ) *
      ∑ a' : C₁ × C₂, (if (c₁.readA x₁ s₁ a'.1, c₂.readA x₂ s₂ a'.2) = (a₁, a₂) then
        F (c₁.leftQ x₁ s₁, c₂.leftQ x₂ s₂) a' else 0) = _
    rw [FDist.prod_apply, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [ite_pair_split, hg s₁ b₁ s₂ b₂]
    push_cast
    ring
  have hR : c₂.collapseW (c₁.sliceW F x₁ a₁) x₂ a₂ =
      ∑ s₂ : S₂, ∑ b₂ : C₂, ∑ s₁ : S₁, ∑ b₁ : C₁, g s₁ b₁ s₂ b₂ := by
    unfold sliceW
    unfold collapseW
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    by_cases hb : c₂.readA x₂ s₂ b₂ = a₂
    · rw [ite_eq_left hb, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      by_cases hb1 : c₁.readA x₁ s₁ b₁ = a₁
      · rw [ite_eq_left hb1, hg s₁ b₁ s₂ b₂, ite_eq_left hb, ite_eq_left hb1]
        ring
      · rw [ite_eq_right hb1, hg s₁ b₁ s₂ b₂, ite_eq_right hb1]
        ring
    · rw [ite_eq_right hb]
      have hzero : ∀ (s₁ : S₁) (b₁ : C₁), g s₁ b₁ s₂ b₂ = 0 := by
        intro s₁ b₁
        rw [hg s₁ b₁ s₂ b₂, ite_eq_right hb]
        ring
      rw [Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun b₁ _ => hzero s₁ b₁]
      simp
  rw [hL, hR, sum4_reorder]

omit [DecidableEq X₁] [DecidableEq Y₁] [DecidableEq X₂] [DecidableEq Y₂]
    [DecidableEq A₁] [DecidableEq A₂] in
/-- Bob's half of `collapseW_tensor`. -/
theorem collapseZ_tensor (c₁ : ConcatData X₁ Y₁ A₁ B₁ S₁ T₁ W₁ Z₁ C₁ D₁)
    (c₂ : ConcatData X₂ Y₂ A₂ B₂ S₂ T₂ W₂ Z₂ C₂ D₂)
    (H : (Z₁ × Z₂) → (D₁ × D₂) → ℝ) (y₁ : Y₁) (y₂ : Y₂) (b₁ : B₁) (b₂ : B₂) :
    (c₁.tensor c₂).collapseZ H (y₁, y₂) (b₁, b₂) =
      c₂.collapseZ (c₁.sliceZ H y₁ b₁) y₂ b₂ := by
  classical
  set g : T₁ → D₁ → T₂ → D₂ → ℝ := fun t₁ d₁ t₂ d₂ =>
    ((c₁.ρ₂.p t₁ : ℝ) * (if c₁.readB y₁ t₁ d₁ = b₁ then (1 : ℝ) else 0)) *
      ((c₂.ρ₂.p t₂ : ℝ) *
        (if c₂.readB y₂ t₂ d₂ = b₂ then H (c₁.rightQ y₁ t₁, c₂.rightQ y₂ t₂) (d₁, d₂) else 0))
    with hgdef
  have hg : ∀ (t₁ : T₁) (d₁ : D₁) (t₂ : T₂) (d₂ : D₂), g t₁ d₁ t₂ d₂ =
      ((c₁.ρ₂.p t₁ : ℝ) * (if c₁.readB y₁ t₁ d₁ = b₁ then (1 : ℝ) else 0)) *
        ((c₂.ρ₂.p t₂ : ℝ) *
          (if c₂.readB y₂ t₂ d₂ = b₂ then H (c₁.rightQ y₁ t₁, c₂.rightQ y₂ t₂) (d₁, d₂) else 0)) :=
    fun _ _ _ _ => rfl
  have hL : (c₁.tensor c₂).collapseZ H (y₁, y₂) (b₁, b₂) =
      ∑ t₁ : T₁, ∑ t₂ : T₂, ∑ d₁ : D₁, ∑ d₂ : D₂, g t₁ d₁ t₂ d₂ := by
    unfold collapseZ
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
    show (((c₁.ρ₂.prod c₂.ρ₂).p (t₁, t₂) : NNReal) : ℝ) *
      ∑ b' : D₁ × D₂, (if (c₁.readB y₁ t₁ b'.1, c₂.readB y₂ t₂ b'.2) = (b₁, b₂) then
        H (c₁.rightQ y₁ t₁, c₂.rightQ y₂ t₂) b' else 0) = _
    rw [FDist.prod_apply, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [ite_pair_split, hg t₁ d₁ t₂ d₂]
    push_cast
    ring
  have hR : c₂.collapseZ (c₁.sliceZ H y₁ b₁) y₂ b₂ =
      ∑ t₂ : T₂, ∑ d₂ : D₂, ∑ t₁ : T₁, ∑ d₁ : D₁, g t₁ d₁ t₂ d₂ := by
    unfold sliceZ
    unfold collapseZ
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    by_cases hd : c₂.readB y₂ t₂ d₂ = b₂
    · rw [ite_eq_left hd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      by_cases hd1 : c₁.readB y₁ t₁ d₁ = b₁
      · rw [ite_eq_left hd1, hg t₁ d₁ t₂ d₂, ite_eq_left hd, ite_eq_left hd1]
        ring
      · rw [ite_eq_right hd1, hg t₁ d₁ t₂ d₂, ite_eq_right hd1]
        ring
    · rw [ite_eq_right hd]
      have hzero : ∀ (t₁ : T₁) (d₁ : D₁), g t₁ d₁ t₂ d₂ = 0 := by
        intro t₁ d₁
        rw [hg t₁ d₁ t₂ d₂, ite_eq_right hd]
        ring
      rw [Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun d₁ _ => hzero t₁ d₁]
      simp
  rw [hL, hR, sum4_reorder]

end Tensor

end ConcatData

end

end Games.BVY
