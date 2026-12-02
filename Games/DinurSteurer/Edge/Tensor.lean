import Games.DinurSteurer.Edge.Collision
import Probability.FDist.Prod

/-!
# Dinur–Steurer Claim 2.4 for hidden-edge games

Claim 2.4 of Dinur–Steurer, *Analytical approach to parallel repetition* (arXiv:1305.1979),
states `‖G ⊗ H‖ ≤ ‖G‖` for projection games.  This file proves it for hidden-edge games
(`EdgeGame`) when `H` has the projection property (`collisionValueSq_tensor_le_left`).  The
tensor product samples independent hidden edges, which are not revealed to the provers.  Since an
answer pair may be rejected, summing out the second accepted answer gives an inequality rather
than an equality.  Conditional product laws are used only on question pairs of positive mass.
-/

namespace Games.DinurSteurer

open scoped BigOperators

noncomputable section

variable {X₁ Y₁ A₁ B₁ E₁ X₂ Y₂ A₂ B₂ E₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁] [Fintype E₁]
variable [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂] [Fintype E₂]

/-- Independent repetition of two games, retaining the two hidden edge occurrences. -/
def _root_.Games.EdgeGame.tensor (G : EdgeGame X₁ Y₁ A₁ B₁ E₁) (H : EdgeGame X₂ Y₂ A₂ B₂ E₂) :
    EdgeGame (X₁ × X₂) (Y₁ × Y₂) (A₁ × A₂) (B₁ × B₂) (E₁ × E₂) where
  q := G.q.prod H.q
  left := fun e => (G.left e.1, H.left e.2)
  right := fun e => (G.right e.1, H.right e.2)
  accept := fun e a b => G.accept e.1 a.1 b.1 ∧ H.accept e.2 a.2 b.2

namespace Edge
open Probability

/-- The positive-fiber conditional law keeps the full hidden edge occurrence. -/
theorem conditional_edge_apply {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] [Nonempty U]
    (μ : FDist U) (left : U → V) (x : V) (hx : (μ.map left).p x ≠ 0) (e : U) :
    ((μ.map fun e => (left e, e)).condFst x).p e =
      (if left e = x then μ.p e else 0) / (μ.map left).p x := by
  classical
  have hm : (μ.map fun e => (left e, e)).map Prod.fst = μ.map left := by
    rw [FDist.map_map]
  rw [FDist.condFst_apply_of_marginal_ne_zero _ x (by rw [hm]; exact hx), hm]
  congr 1
  rw [FDist.map_apply]
  simp [FDist.probNNReal, Prod.ext_iff, and_comm]
  rw [Finset.sum_eq_single e]
  · simp
  · intro e' _ he'
    simp [he']
  · intro he
    simp at he

/-- Independent edge samples remain independent when conditioned on positive-mass questions. -/
theorem conditional_edges_tensor
    (G : EdgeGame X₁ Y₁ A₁ B₁ E₁) (H : EdgeGame X₂ Y₂ A₂ B₂ E₂)
    [Nonempty E₁] [Nonempty E₂] (x₁ : X₁) (x₂ : X₂)
    (h₁ : (G.q.map G.left).p x₁ ≠ 0) (h₂ : (H.q.map H.left).p x₂ ≠ 0) :
    (((G.tensor H).q.map fun e => ((G.tensor H).left e, e)).condFst (x₁, x₂)) =
      ((G.q.map fun e => (G.left e, e)).condFst x₁).prod
        ((H.q.map fun e => (H.left e, e)).condFst x₂) := by
  classical
  have hpair : ((G.tensor H).q.map (G.tensor H).left).p (x₁, x₂) ≠ 0 := by
    change ((G.q.prod H.q).map fun e => (G.left e.1, H.left e.2)).p (x₁, x₂) ≠ 0
    rw [FDist.prod_map_pair, FDist.prod_apply]
    exact mul_ne_zero h₁ h₂
  apply FDist.ext
  rintro ⟨e₁, e₂⟩
  rw [FDist.prod_apply, conditional_edge_apply _ _ _ hpair,
    conditional_edge_apply _ _ _ h₁, conditional_edge_apply _ _ _ h₂]
  change (if (G.left e₁, H.left e₂) = (x₁, x₂) then (G.q.prod H.q).p (e₁, e₂) else 0) /
      ((G.q.prod H.q).map fun e => (G.left e.1, H.left e.2)).p (x₁, x₂) = _
  rw [FDist.prod_map_pair, FDist.prod_apply, FDist.prod_apply]
  by_cases he₁ : G.left e₁ = x₁ <;> by_cases he₂ : H.left e₂ = x₂ <;>
    simp [he₁, he₂, Prod.ext_iff, div_mul_div_comm]

/-- The randomized assignment of the first game induced by a joint deterministic assignment `f`
of the tensor game, after fixing the second left question `x₂`: the label `(f (y₁, right e₂)).1`
for an edge `e₂` of `H` drawn given `x₂`.  The hidden second edge is averaged out, while the
assignment still sees only its right endpoint. -/
def tensorFirstAssignment
    (H : EdgeGame X₂ Y₂ A₂ B₂ E₂)
    (f : (Y₁ × Y₂) → (B₁ × B₂))
    (x₂ : X₂) (y₁ : Y₁) : FDist B₁ := by
  classical
  let : Nonempty E₂ := FDist.nonempty_of_fdist H.q
  exact ((H.q.map fun e => (H.left e, e)).condFst x₂).map
    (fun e => (f (y₁, H.right e)).1)

/-- The step of the proof of Claim 2.4 that uses the projection property of `H`: after summing
over the second accepted label, the product collision mass is bounded by the first-game collision
mass of the induced assignment `tensorFirstAssignment`. -/
theorem collisionMass_sum_right_le
    (G : EdgeGame X₁ Y₁ A₁ B₁ E₁) (H : EdgeGame X₂ Y₂ A₂ B₂ E₂)
    [Nonempty B₁] [Nonempty B₂]
    (f : (Y₁ × Y₂) → (B₁ × B₂))
    (hproj : ∀ (e : E₂) (b : B₂) (a a' : A₂),
      H.accept e a b → H.accept e a' b → a = a')
    (x₁ : X₁) (x₂ : X₂) (a₁ : A₁)
    (h₁ : (G.q.map G.left).p x₁ ≠ 0)
    (h₂ : (H.q.map H.left).p x₂ ≠ 0) :
    ∑ a₂, collisionMass (G.tensor H) f (x₁, x₂) (a₁, a₂) ≤
      randomizedCollisionMass G (fun y₁ => tensorFirstAssignment H f x₂ y₁) x₁ a₁ := by
  classical
  let : Nonempty E₁ := FDist.nonempty_of_fdist G.q
  let : Nonempty E₂ := FDist.nonempty_of_fdist H.q
  have hmap (e₁ : E₁) (b₁ : B₁) :
      ((tensorFirstAssignment H f x₂ (G.right e₁)).p b₁ : ℝ) =
        ∑ e₂, (((H.q.map fun e => (H.left e, e)).condFst x₂).p e₂ : ℝ) *
          (if (f (G.right e₁, H.right e₂)).1 = b₁ then 1 else 0) := by
    unfold tensorFirstAssignment
    rw [FDist.map_apply]
    unfold FDist.probNNReal
    rw [NNReal.coe_sum]
    apply Finset.sum_congr rfl
    intro e₂ _
    by_cases he₂ : (f (G.right e₁, H.right e₂)).1 = b₁ <;> simp [he₂]
  have hcond (e₁ : E₁) (e₂ : E₂) :
      (((G.tensor H).q.map fun e => ((G.tensor H).left e, e)).condFst (x₁, x₂)).p
          (e₁, e₂) =
        ((G.q.map fun e => (G.left e, e)).condFst x₁).p e₁ *
          ((H.q.map fun e => (H.left e, e)).condFst x₂).p e₂ := by
    have h := congrArg
      (fun μ : FDist (E₁ × E₂) => μ.p (e₁, e₂))
      (conditional_edges_tensor G H x₁ x₂ h₁ h₂)
    rw [FDist.prod_apply] at h
    exact h
  have hleft :
      ∑ a₂, collisionMass (G.tensor H) f (x₁, x₂) (a₁, a₂) =
        ∑ a₂, ∑ e₁ : E₁, ∑ e₂ : E₂,
          (((G.q.map fun e => (G.left e, e)).condFst x₁).p e₁ : ℝ) *
            (((H.q.map fun e => (H.left e, e)).condFst x₂).p e₂ : ℝ) *
              (if G.accept e₁ a₁ (f (G.right e₁, H.right e₂)).1 ∧
                  H.accept e₂ a₂ (f (G.right e₁, H.right e₂)).2 then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro a₂ _
    unfold collisionMass FDist.prob FDist.probNNReal
    rw [NNReal.coe_sum]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro e₁ _
    apply Finset.sum_congr rfl
    intro e₂ _
    rw [hcond e₁ e₂]
    by_cases hacc :
        G.accept e₁ a₁ (f (G.right e₁, H.right e₂)).1 ∧
          H.accept e₂ a₂ (f (G.right e₁, H.right e₂)).2
    · simp [EdgeGame.tensor, hacc]
    · simp [EdgeGame.tensor, hacc]
  have hlabel (e₁ : E₁) (e₂ : E₂) :
      ∑ a₂ : A₂,
          (if G.accept e₁ a₁ (f (G.right e₁, H.right e₂)).1 ∧
              H.accept e₂ a₂ (f (G.right e₁, H.right e₂)).2 then (1 : ℝ) else 0) ≤
        (if G.accept e₁ a₁ (f (G.right e₁, H.right e₂)).1 then 1 else 0) := by
    by_cases hg : G.accept e₁ a₁ (f (G.right e₁, H.right e₂)).1
    · have hH :
          ∑ a₂ : A₂,
              (if H.accept e₂ a₂ (f (G.right e₁, H.right e₂)).2 then (1 : ℝ) else 0) ≤ 1 := by
        by_cases hex : ∃ a₂ : A₂, H.accept e₂ a₂ (f (G.right e₁, H.right e₂)).2
        · obtain ⟨a₂, ha₂⟩ := hex
          have heq : ∀ a₂' : A₂,
              H.accept e₂ a₂' (f (G.right e₁, H.right e₂)).2 ↔ a₂' = a₂ := by
            intro a₂'
            constructor
            · intro ha₂'
              exact hproj e₂ _ a₂' a₂ ha₂' ha₂
            · intro h
              rw [h]
              exact ha₂
          simp [heq]
        · have hnone : ∀ a₂ : A₂,
              ¬ H.accept e₂ a₂ (f (G.right e₁, H.right e₂)).2 := by
            intro a₂ ha₂
            exact hex ⟨a₂, ha₂⟩
          simp [hnone]
      simpa [hg] using hH
    · simp [hg]
  have hreorder :
      (∑ a₂, ∑ e₁ : E₁, ∑ e₂ : E₂,
          (((G.q.map fun e => (G.left e, e)).condFst x₁).p e₁ : ℝ) *
            (((H.q.map fun e => (H.left e, e)).condFst x₂).p e₂ : ℝ) *
              (if G.accept e₁ a₁ (f (G.right e₁, H.right e₂)).1 ∧
                  H.accept e₂ a₂ (f (G.right e₁, H.right e₂)).2 then 1 else 0)) =
        ∑ e₁ : E₁, ∑ e₂ : E₂, ∑ a₂,
          (((G.q.map fun e => (G.left e, e)).condFst x₁).p e₁ : ℝ) *
            (((H.q.map fun e => (H.left e, e)).condFst x₂).p e₂ : ℝ) *
              (if G.accept e₁ a₁ (f (G.right e₁, H.right e₂)).1 ∧
                  H.accept e₂ a₂ (f (G.right e₁, H.right e₂)).2 then 1 else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e₁ _
    exact Finset.sum_comm
      (s := (Finset.univ : Finset A₂))
      (t := (Finset.univ : Finset E₂))
      (f := fun a₂ e₂ =>
        (((G.q.map fun e => (G.left e, e)).condFst x₁).p e₁ : ℝ) *
          (((H.q.map fun e => (H.left e, e)).condFst x₂).p e₂ : ℝ) *
            (if G.accept e₁ a₁ (f (G.right e₁, H.right e₂)).1 ∧
                H.accept e₂ a₂ (f (G.right e₁, H.right e₂)).2 then 1 else 0))
  have hupper :
      (∑ e₁ : E₁, ∑ e₂ : E₂, ∑ a₂,
          (((G.q.map fun e => (G.left e, e)).condFst x₁).p e₁ : ℝ) *
            (((H.q.map fun e => (H.left e, e)).condFst x₂).p e₂ : ℝ) *
              (if G.accept e₁ a₁ (f (G.right e₁, H.right e₂)).1 ∧
                  H.accept e₂ a₂ (f (G.right e₁, H.right e₂)).2 then 1 else 0)) ≤
        ∑ e₁ : E₁, ∑ e₂ : E₂,
          (((G.q.map fun e => (G.left e, e)).condFst x₁).p e₁ : ℝ) *
            (((H.q.map fun e => (H.left e, e)).condFst x₂).p e₂ : ℝ) *
              (if G.accept e₁ a₁ (f (G.right e₁, H.right e₂)).1 then 1 else 0) := by
    apply Finset.sum_le_sum
    intro e₁ _
    apply Finset.sum_le_sum
    intro e₂ _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hlabel e₁ e₂)
      (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
  have hright :
      randomizedCollisionMass G (fun y₁ => tensorFirstAssignment H f x₂ y₁) x₁ a₁ =
        ∑ e₁ : E₁, ∑ e₂ : E₂,
          (((G.q.map fun e => (G.left e, e)).condFst x₁).p e₁ : ℝ) *
            (((H.q.map fun e => (H.left e, e)).condFst x₂).p e₂ : ℝ) *
              (if G.accept e₁ a₁ (f (G.right e₁, H.right e₂)).1 then 1 else 0) := by
    unfold randomizedCollisionMass
    simp_rw [hmap]
    calc
      _ = ∑ e₁ : E₁,
          (((G.q.map fun e => (G.left e, e)).condFst x₁).p e₁ : ℝ) *
            ∑ b₁ : B₁, ∑ e₂ : E₂,
              ((((H.q.map fun e => (H.left e, e)).condFst x₂).p e₂ : ℝ) *
                (if (f (G.right e₁, H.right e₂)).1 = b₁ then 1 else 0)) *
                (if G.accept e₁ a₁ b₁ then 1 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro e₁ _
        apply congrArg (fun z : ℝ =>
          (((G.q.map fun e => (G.left e, e)).condFst x₁).p e₁ : ℝ) * z)
        refine Finset.sum_congr rfl ?_
        intro b₁ _
        rw [Finset.sum_mul]
      _ = ∑ e₁ : E₁,
          (((G.q.map fun e => (G.left e, e)).condFst x₁).p e₁ : ℝ) *
            ∑ e₂ : E₂, ∑ b₁ : B₁,
              ((((H.q.map fun e => (H.left e, e)).condFst x₂).p e₂ : ℝ) *
                (if (f (G.right e₁, H.right e₂)).1 = b₁ then 1 else 0)) *
                (if G.accept e₁ a₁ b₁ then 1 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro e₁ _
        apply congrArg (fun z : ℝ =>
          (((G.q.map fun e => (G.left e, e)).condFst x₁).p e₁ : ℝ) * z)
        exact Finset.sum_comm
          (s := (Finset.univ : Finset B₁))
          (t := (Finset.univ : Finset E₂))
          (f := fun b₁ e₂ =>
            ((((H.q.map fun e => (H.left e, e)).condFst x₂).p e₂ : ℝ) *
              (if (f (G.right e₁, H.right e₂)).1 = b₁ then 1 else 0)) *
              (if G.accept e₁ a₁ b₁ then 1 else 0))
      _ = ∑ e₁ : E₁, ∑ e₂ : E₂,
          (((G.q.map fun e => (G.left e, e)).condFst x₁).p e₁ : ℝ) *
            (((H.q.map fun e => (H.left e, e)).condFst x₂).p e₂ : ℝ) *
              (if G.accept e₁ a₁ (f (G.right e₁, H.right e₂)).1 then 1 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro e₁ _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro e₂ _
        rw [Finset.sum_eq_single (f (G.right e₁, H.right e₂)).1]
        · simp
        · intro b₁ _hb₁ hb₁
          simp [Ne.symm hb₁]
        · intro hb₁
          simp at hb₁
  rw [hleft, hreorder]
  exact hupper.trans (le_of_eq hright.symm)

/-- **Claim 2.4 of Dinur–Steurer, for hidden-edge games.** If `H` has the projection property,
then `‖G ⊗ H‖² ≤ ‖G‖²`. -/
theorem collisionValueSq_tensor_le_left
    (G : EdgeGame X₁ Y₁ A₁ B₁ E₁) (H : EdgeGame X₂ Y₂ A₂ B₂ E₂)
    [Nonempty B₁] [Nonempty B₂]
    (hproj : ∀ (e : E₂) (b : B₂) (a a' : A₂),
      H.accept e a b → H.accept e a' b → a = a') :
    collisionValueSq (G.tensor H) ≤ collisionValueSq G := by
  classical
  let : Nonempty E₁ := FDist.nonempty_of_fdist G.q
  let : Nonempty E₂ := FDist.nonempty_of_fdist H.q
  unfold collisionValueSq
  apply Finset.max'_le
  intro z hz
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hz
  have hprod (x₁ : X₁) (x₂ : X₂) :
      ((G.tensor H).q.map (G.tensor H).left).p (x₁, x₂) =
        (G.q.map G.left).p x₁ * (H.q.map H.left).p x₂ := by
    change ((G.q.prod H.q).map (fun e => (G.left e.1, H.left e.2))).p (x₁, x₂) = _
    rw [FDist.prod_map_pair, FDist.prod_apply]
  have hpoint : ∀ (x₁ : X₁) (x₂ : X₂) (a₁ : A₁),
      (G.q.map G.left).p x₁ ≠ 0 → (H.q.map H.left).p x₂ ≠ 0 →
      ∑ a₂, collisionMass (G.tensor H) f (x₁, x₂) (a₁, a₂) ^ 2 ≤
        (randomizedCollisionMass G
          (fun y₁ => tensorFirstAssignment H f x₂ y₁) x₁ a₁) ^ 2 := by
    intro x₁ x₂ a₁ h₁ h₂
    have hnonneg : ∀ a₂, 0 ≤ collisionMass (G.tensor H) f (x₁, x₂) (a₁, a₂) := by
      intro a₂
      exact FDist.prob_nonneg _ _
    have hsum_nonneg :
        0 ≤ ∑ a₂, collisionMass (G.tensor H) f (x₁, x₂) (a₁, a₂) :=
      Finset.sum_nonneg (fun a₂ _ => hnonneg a₂)
    have hrnonneg :
        0 ≤ randomizedCollisionMass G
          (fun y₁ => tensorFirstAssignment H f x₂ y₁) x₁ a₁ := by
      unfold randomizedCollisionMass
      positivity
    calc
      ∑ a₂, collisionMass (G.tensor H) f (x₁, x₂) (a₁, a₂) ^ 2 ≤
          (∑ a₂, collisionMass (G.tensor H) f (x₁, x₂) (a₁, a₂)) ^ 2 := by
        simpa [pow_two] using
          (Finset.sum_sq_le_sq_sum_of_nonneg
            (s := (Finset.univ : Finset A₂))
            (f := fun a₂ => collisionMass (G.tensor H) f (x₁, x₂) (a₁, a₂))
            (by
              intro a₂ _
              exact hnonneg a₂))
      _ ≤ (randomizedCollisionMass G
          (fun y₁ => tensorFirstAssignment H f x₂ y₁) x₁ a₁) ^ 2 :=
        (sq_le_sq₀ hsum_nonneg hrnonneg).2
          (collisionMass_sum_right_le G H f hproj x₁ x₂ a₁
            h₁ h₂)
  have hmain :
      collisionSquareFor (G.tensor H) f ≤
        ∑ x₂, ((H.q.map H.left).p x₂ : ℝ) *
          randomizedCollisionSquareFor G
            (fun y₁ => tensorFirstAssignment H f x₂ y₁) := by
    unfold collisionSquareFor
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    simp_rw [hprod]
    simp only [NNReal.coe_mul]
    have hweighted : ∀ (x₁ : X₁) (x₂ : X₂),
        ((G.q.map G.left).p x₁ : ℝ) * ((H.q.map H.left).p x₂ : ℝ) *
            ∑ a₁, ∑ a₂, collisionMass (G.tensor H) f (x₁, x₂) (a₁, a₂) ^ 2 ≤
          ((G.q.map G.left).p x₁ : ℝ) * ((H.q.map H.left).p x₂ : ℝ) *
            ∑ a₁, (randomizedCollisionMass G
              (fun y₁ => tensorFirstAssignment H f x₂ y₁) x₁ a₁) ^ 2 := by
      intro x₁ x₂
      by_cases hx₁ : (G.q.map G.left).p x₁ = 0
      · change G.q.probNNReal (fun e => G.left e = x₁) = 0 at hx₁
        simp [hx₁]
      · by_cases hx₂ : (H.q.map H.left).p x₂ = 0
        · change H.q.probNNReal (fun e => H.left e = x₂) = 0 at hx₂
          simp [hx₂]
        · apply mul_le_mul_of_nonneg_left
          · apply Finset.sum_le_sum
            intro a₁ _
            exact hpoint x₁ x₂ a₁ hx₁ hx₂
          · positivity
    have hswap (P : X₁ → X₂ → ℝ) :
        (∑ x₁, ((G.q.map G.left).p x₁ : ℝ) *
          ∑ x₂, ((H.q.map H.left).p x₂ : ℝ) * P x₁ x₂) =
          ∑ x₂, ((H.q.map H.left).p x₂ : ℝ) *
            ∑ x₁, ((G.q.map G.left).p x₁ : ℝ) * P x₁ x₂ := by
      calc
        (∑ x₁, ((G.q.map G.left).p x₁ : ℝ) *
            ∑ x₂, ((H.q.map H.left).p x₂ : ℝ) * P x₁ x₂) =
            ∑ x₁, ∑ x₂, ((G.q.map G.left).p x₁ : ℝ) *
              (((H.q.map H.left).p x₂ : ℝ) * P x₁ x₂) := by
                refine Finset.sum_congr rfl ?_
                intro x₁ _
                rw [Finset.mul_sum]
        _ = ∑ x₂, ∑ x₁, ((G.q.map G.left).p x₁ : ℝ) *
              (((H.q.map H.left).p x₂ : ℝ) * P x₁ x₂) := by
                exact Finset.sum_comm
        _ = ∑ x₂, ((H.q.map H.left).p x₂ : ℝ) *
              ∑ x₁, ((G.q.map G.left).p x₁ : ℝ) * P x₁ x₂ := by
                refine Finset.sum_congr rfl ?_
                intro x₂ _
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl ?_
                intro x₁ _
                ring
    calc
      (∑ x, ∑ x_1, ↑((G.q.map G.left).p x) * ↑((H.q.map H.left).p x_1) *
          ∑ x_2, ∑ y, collisionMass (G.tensor H) f (x, x_1) (x_2, y) ^ 2) ≤
          ∑ x₁, ∑ x₂, ((G.q.map G.left).p x₁ : ℝ) *
            ((H.q.map H.left).p x₂ : ℝ) *
              ∑ a₁, (randomizedCollisionMass G
                (fun y₁ => tensorFirstAssignment H f x₂ y₁) x₁ a₁) ^ 2 := by
            refine Finset.sum_le_sum ?_
            intro x₁ _
            refine Finset.sum_le_sum ?_
            intro x₂ _
            exact hweighted x₁ x₂
      _ = ∑ x₂, ((H.q.map H.left).p x₂ : ℝ) *
          randomizedCollisionSquareFor G
            (fun y₁ => tensorFirstAssignment H f x₂ y₁) := by
            unfold randomizedCollisionSquareFor
            calc
              _ = ∑ x₁, ((G.q.map G.left).p x₁ : ℝ) *
                  ∑ x₂, ((H.q.map H.left).p x₂ : ℝ) *
                    (∑ a₁, (randomizedCollisionMass G
                      (fun y₁ => tensorFirstAssignment H f x₂ y₁) x₁ a₁) ^ 2) := by
                    refine Finset.sum_congr rfl ?_
                    intro x₁ _
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl ?_
                    intro x₂ _
                    ring
              _ = ∑ x₂, ((H.q.map H.left).p x₂ : ℝ) *
                  ∑ x₁, ((G.q.map G.left).p x₁ : ℝ) *
                    (∑ a₁, (randomizedCollisionMass G
                      (fun y₁ => tensorFirstAssignment H f x₂ y₁) x₁ a₁) ^ 2) :=
                    hswap (fun x₁ x₂ =>
                      ∑ a₁, (randomizedCollisionMass G
                        (fun y₁ => tensorFirstAssignment H f x₂ y₁) x₁ a₁) ^ 2)
  calc
    collisionSquareFor (G.tensor H) f ≤
        ∑ x₂, ((H.q.map H.left).p x₂ : ℝ) *
          randomizedCollisionSquareFor G
            (fun y₁ => tensorFirstAssignment H f x₂ y₁) := hmain
    _ ≤ ∑ x₂, ((H.q.map H.left).p x₂ : ℝ) * collisionValueSq G := by
      apply Finset.sum_le_sum
      intro x₂ _
      exact mul_le_mul_of_nonneg_left
        (randomizedCollisionSquareFor_le_collisionValueSq G
          (fun y₁ => tensorFirstAssignment H f x₂ y₁))
        (NNReal.coe_nonneg _)
    _ = collisionValueSq G := by
      rw [← Finset.sum_mul]
      have hmass : ∑ x₂, ((H.q.map H.left).p x₂ : ℝ) = 1 := by
        exact_mod_cast (H.q.map H.left).mass_one
      rw [hmass]
      ring

end Edge

end

end Games.DinurSteurer
