import Games.DinurSteurer.Collision
import Probability.FDist.Prod
import Games.General.Tensor

/-!
# Dinur–Steurer: the collision value of a tensor product

This file proves the monotonicity of the collision value under tensoring, Claim 2.4 of
Dinur–Steurer, *Analytical approach to parallel repetition* (arXiv:1305.1979):
`‖G₁ ⊗ G₂‖ ≤ ‖G₁‖`, in the squared finite form
`collisionValueSq_tensor_le_collisionValueSq_left`. The Bob assignment on the product may be an
arbitrary distribution on pairs of labels (`κ : Y₁ × Y₂ → FDist (B₁ × B₂)`); summing out the
second projected label and averaging over the second game's questions gives a randomized
assignment for `G₁` (`tensorFirstAssignment`), whose collision value bounds that of `κ`.
-/

namespace Games.DinurSteurer

open scoped BigOperators

noncomputable section

section

variable {X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁]
variable [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂]

/-- The tensor product `G₁ ⊗ G₂` of two projection games: questions, answers and labels are pairs,
the question distribution is the product of the two distributions, and the projection acts
coordinatewise. -/
def _root_.Games.ProjectionGame.tensor
    (G₁ : ProjectionGame X₁ Y₁ A₁ B₁)
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂) :
    ProjectionGame (X₁ × X₂) (Y₁ × Y₂) (A₁ × A₂) (B₁ × B₂) where
  q := (G₁.q.prod G₂.q).map Game.tensorShuffle
  proj := fun x y b => (G₁.proj x.1 y.1 b.1, G₂.proj x.2 y.2 b.2)

@[simp]
theorem _root_.Games.ProjectionGame.tensor_proj
    (G₁ : ProjectionGame X₁ Y₁ A₁ B₁)
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (x : X₁ × X₂) (y : Y₁ × Y₂) (b : B₁ × B₂) :
    (G₁.tensor G₂).proj x y b =
      (G₁.proj x.1 y.1 b.1, G₂.proj x.2 y.2 b.2) := rfl

end

namespace Tensor
open Probability

open DinurSteurer

variable {X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁]
variable [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂]
variable [Nonempty X₁] [Nonempty Y₁] [Nonempty A₁] [Nonempty B₁]
variable [Nonempty X₂] [Nonempty Y₂] [Nonempty A₂] [Nonempty B₂]

theorem finite_weighted_product_factor
    {U V B : Type*} [Fintype U] [Fintype V] [Fintype B]
    (m : U → ℝ) (n : V → ℝ) (l : U → V → B → ℝ) (h : U → B → ℝ) :
    (∑ u : U, ∑ v : V, m u * (n v * ∑ b : B, l u v b * h u b)) =
      ∑ u : U, m u * ∑ b : B, (∑ v : V, n v * l u v b) * h u b := by
  calc
    ∑ u : U, ∑ v : V, m u * (n v * ∑ b : B, l u v b * h u b) =
        ∑ u : U, ∑ v : V, ∑ b : B,
          m u * (n v * (l u v b * h u b)) := by
            refine Finset.sum_congr rfl ?_
            intro u _hu
            refine Finset.sum_congr rfl ?_
            intro v _hv
            simp only [Finset.mul_sum]
    _ = ∑ u : U, ∑ b : B, ∑ v : V,
          m u * (n v * (l u v b * h u b)) := by
            refine Finset.sum_congr rfl ?_
            intro u _hu
            exact (Finset.sum_comm
              (s := (Finset.univ : Finset V))
              (t := (Finset.univ : Finset B))
              (f := fun v b => m u * (n v * (l u v b * h u b))))
    _ = ∑ u : U, ∑ b : B, m u *
          ((∑ v : V, n v * l u v b) * h u b) := by
            refine Finset.sum_congr rfl ?_
            intro u _hu
            refine Finset.sum_congr rfl ?_
            intro b _hb
            calc
              ∑ v : V, m u * (n v * (l u v b * h u b)) =
                  ∑ v : V, m u * ((n v * l u v b) * h u b) := by
                    refine Finset.sum_congr rfl ?_
                    intro v _hv
                    ring
              _ = m u * ∑ v : V, (n v * l u v b) * h u b := by
                    rw [Finset.mul_sum]
              _ = m u * ((∑ v : V, n v * l u v b) * h u b) := by
                    rw [Finset.sum_mul]
    _ = ∑ u : U, m u * ∑ b : B, (∑ v : V, n v * l u v b) * h u b := by
            refine Finset.sum_congr rfl ?_
            intro u _hu
            rw [Finset.mul_sum]

/-- The randomized assignment for `G₁` induced by a product assignment `κ` at a fixed second
question `x₂`: draw `y₂` from the conditional distribution of `G₂`'s Bob question given `x₂`, then
take the first coordinate of a label drawn from `κ (y₁, y₂)`. -/
def tensorFirstAssignment
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂))
    (x₂ : X₂) (y₁ : Y₁) : FDist B₁ :=
  (G₂.q.condFst x₂).bind (fun y₂ => (κ (y₁, y₂)).map Prod.fst)

omit [Fintype Y₁] [Nonempty Y₁] [Nonempty B₁]
  [Nonempty X₂] [Nonempty A₂] [Nonempty B₂] in
theorem tensorFirstAssignment_apply
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂))
    (x₂ : X₂) (y₁ : Y₁) (b₁ : B₁) :
    (tensorFirstAssignment G₂ κ x₂ y₁).p b₁ =
      ∑ y₂, (G₂.q.condFst x₂).p y₂ *
        ∑ b₂, (κ (y₁, y₂)).p (b₁, b₂) := by
  classical
  unfold tensorFirstAssignment
  rw [FDist.bind_apply]
  refine Finset.sum_congr rfl ?_
  intro y₂ _hy₂
  rw [FDist.map_fst_apply]

/-- The collision mass of the product assignment `κ` at Alice questions `(x₁, x₂)` and projected
labels `(a₁, a₂)`: the probability, over Bob's conditional questions and a label drawn from `κ`,
that the label projects to `(a₁, a₂)`, written with the sums over the two coordinates separated.
`tensorCollisionMass_eq_randomizedCollisionMass` identifies it with the collision mass of `κ` in
`G₁ ⊗ G₂`. -/
def tensorCollisionMass
    (G₁ : ProjectionGame X₁ Y₁ A₁ B₁)
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂))
    (x₁ : X₁) (x₂ : X₂) (a₁ : A₁) (a₂ : A₂) : ℝ := by
  classical
  exact ∑ y₁, ((G₁.q.condFst x₁).p y₁ : ℝ) *
    ∑ y₂, ((G₂.q.condFst x₂).p y₂ : ℝ) *
      ∑ b₁, ∑ b₂, ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) *
        (if G₁.proj x₁ y₁ b₁ = a₁ ∧ G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0)

theorem condFst_weighted_apply
    {U V : Type*} [Fintype U] [Fintype V] [Nonempty V]
    (μ : FDist (U × V)) (u : U) (v : V) :
    ((μ.map Prod.fst).p u : ℝ) * ((μ.condFst u).p v : ℝ) = (μ.p (u, v) : ℝ) := by
  classical
  have h := congrArg (fun ν : FDist (U × V) => (ν.p (u, v) : ℝ))
    (FDist.bind_fst_condFst μ)
  rw [FDist.bind_apply] at h
  have hsum :
      (∑ u' : U, (μ.map Prod.fst).p u' *
        ((μ.condFst u').map (fun v' => (u', v'))).p (u, v)) =
        (μ.map Prod.fst).p u * (μ.condFst u).p v := by
    rw [Finset.sum_eq_single u]
    · rw [FDist.pair_right_map_apply_self]
    · intro u' _hu' hne
      rw [FDist.pair_right_map_apply_of_left_ne (μ.condFst u') hne v]
      simp
    · intro hu
      simp at hu
  rw [hsum] at h
  rw [NNReal.coe_mul] at h
  exact h

omit [Nonempty X₁] [Nonempty Y₁] [Nonempty A₁] [Nonempty B₁]
  [Nonempty X₂] [Nonempty Y₂] [Nonempty A₂] [Nonempty B₂] in
theorem tensor_q_apply
    (G₁ : ProjectionGame X₁ Y₁ A₁ B₁)
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (x₁ : X₁) (x₂ : X₂) (y₁ : Y₁) (y₂ : Y₂) :
    (ProjectionGame.tensor G₁ G₂).q.p ((x₁, x₂), (y₁, y₂)) =
      G₁.q.p (x₁, y₁) * G₂.q.p (x₂, y₂) := by
  classical
  unfold ProjectionGame.tensor
  rw [FDist.map_apply]
  unfold FDist.probNNReal
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (x₁, y₁)]
  · rw [Finset.sum_eq_single (x₂, y₂)]
    · simp [FDist.prod_apply]
    · intro z₂ _hz₂ hne
      have hbad : ¬ Game.tensorShuffle ((x₁, y₁), z₂) =
          ((x₁, x₂), (y₁, y₂)) := by
        intro h
        change ((x₁, z₂.1), (y₁, z₂.2)) = ((x₁, x₂), (y₁, y₂)) at h
        apply hne
        exact Prod.ext
          (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).2
          (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
      rw [ite_eq_right hbad]
    · intro hmem
      simp at hmem
  · intro z₁ _hz₁ hne
    rw [Finset.sum_eq_zero]
    intro z₂ _hz₂
    have hbad : ¬ Game.tensorShuffle (z₁, z₂) =
        ((x₁, x₂), (y₁, y₂)) := by
      intro h
      change ((z₁.1, z₂.1), (z₁.2, z₂.2)) =
        ((x₁, x₂), (y₁, y₂)) at h
      apply hne
      exact Prod.ext
        (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).1
        (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1
    rw [ite_eq_right hbad]
  · intro hmem
    simp at hmem

omit [Nonempty X₁] [Nonempty Y₁] [Nonempty A₁] [Nonempty B₁]
  [Nonempty X₂] [Nonempty Y₂] [Nonempty A₂] [Nonempty B₂] in
theorem tensor_q_map_fst_apply
    (G₁ : ProjectionGame X₁ Y₁ A₁ B₁)
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (x₁ : X₁) (x₂ : X₂) :
    ((ProjectionGame.tensor G₁ G₂).q.map Prod.fst).p (x₁, x₂) =
      (G₁.q.map Prod.fst).p x₁ * (G₂.q.map Prod.fst).p x₂ := by
  classical
  rw [FDist.map_fst_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [tensor_q_apply]
  calc
    (∑ y₁, ∑ y₂, G₁.q.p (x₁, y₁) * G₂.q.p (x₂, y₂)) =
        ∑ y₁, G₁.q.p (x₁, y₁) * ∑ y₂, G₂.q.p (x₂, y₂) := by
          refine Finset.sum_congr rfl ?_
          intro y₁ _hy₁
          rw [Finset.mul_sum]
    _ = (∑ y₁, G₁.q.p (x₁, y₁)) * ∑ y₂, G₂.q.p (x₂, y₂) := by
          rw [Finset.sum_mul]
    _ = (G₁.q.map Prod.fst).p x₁ * (G₂.q.map Prod.fst).p x₂ := by
          rw [FDist.map_fst_apply, FDist.map_fst_apply]

omit [Nonempty X₁] [Nonempty A₁] [Nonempty B₁]
  [Nonempty X₂] [Nonempty A₂] [Nonempty B₂] in
theorem tensor_condFst_apply_of_marginals_ne_zero
    (G₁ : ProjectionGame X₁ Y₁ A₁ B₁)
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (x₁ : X₁) (x₂ : X₂) (y₁ : Y₁) (y₂ : Y₂)
    (h₁ : (G₁.q.map Prod.fst).p x₁ ≠ 0)
    (h₂ : (G₂.q.map Prod.fst).p x₂ ≠ 0) :
    ((ProjectionGame.tensor G₁ G₂).q.condFst (x₁, x₂)).p (y₁, y₂) =
      (G₁.q.condFst x₁).p y₁ * (G₂.q.condFst x₂).p y₂ := by
  classical
  have htensor :
      ((ProjectionGame.tensor G₁ G₂).q.map Prod.fst).p (x₁, x₂) ≠ 0 := by
    rw [tensor_q_map_fst_apply]
    exact mul_ne_zero h₁ h₂
  rw [FDist.condFst_apply_of_marginal_ne_zero
    (ProjectionGame.tensor G₁ G₂).q (x₁, x₂) htensor (y₁, y₂)]
  rw [tensor_q_apply, tensor_q_map_fst_apply]
  rw [FDist.condFst_apply_of_marginal_ne_zero G₁.q x₁ h₁ y₁]
  rw [FDist.condFst_apply_of_marginal_ne_zero G₂.q x₂ h₂ y₂]
  field_simp

omit [Nonempty X₁] [Nonempty A₁] [Nonempty B₁]
  [Nonempty X₂] [Nonempty A₂] [Nonempty B₂] in
theorem tensorCollisionMass_sum_right_eq
    (G₁ : ProjectionGame X₁ Y₁ A₁ B₁)
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂))
    (x₁ : X₁) (x₂ : X₂) (a₁ : A₁) :
    ∑ a₂, tensorCollisionMass G₁ G₂ κ x₁ x₂ a₁ a₂ =
      randomizedCollisionMass G₁ (tensorFirstAssignment G₂ κ x₂) x₁ a₁ := by
  classical
  have hassign :
      ∀ y₁ b₁,
        ((tensorFirstAssignment G₂ κ x₂ y₁).p b₁ : ℝ) =
          ∑ y₂, ((G₂.q.condFst x₂).p y₂ : ℝ) *
            ∑ b₂, ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) := by
    intro y₁ b₁
    exact_mod_cast tensorFirstAssignment_apply G₂ κ x₂ y₁ b₁
  unfold tensorCollisionMass randomizedCollisionMass
  simp_rw [hassign]
  have hlabel :
      ∀ y₁ y₂,
        ∑ a₂ : A₂, ∑ b₁ : B₁, ∑ b₂ : B₂,
            ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) *
              (if G₁.proj x₁ y₁ b₁ = a₁ ∧
                  G₂.proj x₂ y₂ b₂ = a₂ then (1 : ℝ) else 0) =
          ∑ b₁ : B₁, ∑ b₂ : B₂, ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) *
            (if G₁.proj x₁ y₁ b₁ = a₁ then (1 : ℝ) else 0) := by
    intro y₁ y₂
    calc
      ∑ a₂ : A₂, ∑ b₁ : B₁, ∑ b₂ : B₂,
          ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) *
            (if G₁.proj x₁ y₁ b₁ = a₁ ∧
                G₂.proj x₂ y₂ b₂ = a₂ then (1 : ℝ) else 0) =
          ∑ b₁ : B₁, ∑ a₂ : A₂, ∑ b₂ : B₂,
            ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) *
              (if G₁.proj x₁ y₁ b₁ = a₁ ∧
                  G₂.proj x₂ y₂ b₂ = a₂ then (1 : ℝ) else 0) := by
            exact (Finset.sum_comm
              (s := (Finset.univ : Finset A₂))
              (t := (Finset.univ : Finset B₁))
              (f := fun a₂ b₁ => ∑ b₂ : B₂,
                ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) *
                  (if G₁.proj x₁ y₁ b₁ = a₁ ∧
                      G₂.proj x₂ y₂ b₂ = a₂ then (1 : ℝ) else 0)))
      _ = ∑ b₁ : B₁, ∑ b₂ : B₂, ∑ a₂ : A₂,
          ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) *
            (if G₁.proj x₁ y₁ b₁ = a₁ ∧
                G₂.proj x₂ y₂ b₂ = a₂ then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl ?_
            intro b₁ _hb₁
            exact (Finset.sum_comm
              (s := (Finset.univ : Finset A₂))
              (t := (Finset.univ : Finset B₂))
              (f := fun a₂ b₂ =>
                ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) *
                  (if G₁.proj x₁ y₁ b₁ = a₁ ∧
                      G₂.proj x₂ y₂ b₂ = a₂ then (1 : ℝ) else 0)))
      _ = ∑ b₁ : B₁, ∑ b₂ : B₂, ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) *
          (if G₁.proj x₁ y₁ b₁ = a₁ then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl ?_
            intro b₁ _hb₁
            refine Finset.sum_congr rfl ?_
            intro b₂ _hb₂
            by_cases h₁ : G₁.proj x₁ y₁ b₁ = a₁
            · simp [h₁]
            · simp [h₁]
  have hfactor :
      (∑ y₁ : Y₁, ∑ y₂ : Y₂,
          ((G₁.q.condFst x₁).p y₁ : ℝ) *
            (((G₂.q.condFst x₂).p y₂ : ℝ) *
              ∑ b₁ : B₁, ∑ b₂ : B₂,
                ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) *
                  (if G₁.proj x₁ y₁ b₁ = a₁ then (1 : ℝ) else 0))) =
        ∑ y₁ : Y₁, ((G₁.q.condFst x₁).p y₁ : ℝ) *
          ∑ b₁ : B₁,
            (∑ y₂ : Y₂, ((G₂.q.condFst x₂).p y₂ : ℝ) *
              ∑ b₂ : B₂, ((κ (y₁, y₂)).p (b₁, b₂) : ℝ)) *
                (if G₁.proj x₁ y₁ b₁ = a₁ then (1 : ℝ) else 0) := by
    simpa only [Finset.mul_sum, Finset.sum_mul] using
      (finite_weighted_product_factor
        (m := fun (y₁ : Y₁) => ((G₁.q.condFst x₁).p y₁ : ℝ))
        (n := fun (y₂ : Y₂) => ((G₂.q.condFst x₂).p y₂ : ℝ))
        (l := fun (y₁ : Y₁) (y₂ : Y₂) (b₁ : B₁) =>
          ∑ b₂ : B₂, ((κ (y₁, y₂)).p (b₁, b₂) : ℝ))
        (h := fun (y₁ : Y₁) (b₁ : B₁) =>
          if G₁.proj x₁ y₁ b₁ = a₁ then (1 : ℝ) else 0))
  calc
    ∑ a₂, ∑ y₁, ((G₁.q.condFst x₁).p y₁ : ℝ) *
          ∑ y₂, ((G₂.q.condFst x₂).p y₂ : ℝ) *
            ∑ b₁, ∑ b₂, ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) *
              (if G₁.proj x₁ y₁ b₁ = a₁ ∧
                  G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0) =
        ∑ y₁, ∑ a₂, ((G₁.q.condFst x₁).p y₁ : ℝ) *
          ∑ y₂, ((G₂.q.condFst x₂).p y₂ : ℝ) *
            ∑ b₁, ∑ b₂, ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) *
              (if G₁.proj x₁ y₁ b₁ = a₁ ∧
                  G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0) := by
            exact (Finset.sum_comm
              (s := (Finset.univ : Finset A₂))
              (t := (Finset.univ : Finset Y₁))
              (f := fun a₂ y₁ =>
                ((G₁.q.condFst x₁).p y₁ : ℝ) *
                  ∑ y₂, ((G₂.q.condFst x₂).p y₂ : ℝ) *
                    ∑ b₁, ∑ b₂, ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) *
                      (if G₁.proj x₁ y₁ b₁ = a₁ ∧
                          G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0)))
    _ = ∑ y₁, ∑ a₂, ∑ y₂,
          ((G₁.q.condFst x₁).p y₁ : ℝ) *
            (((G₂.q.condFst x₂).p y₂ : ℝ) *
              ∑ b₁, ∑ b₂, ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) *
                (if G₁.proj x₁ y₁ b₁ = a₁ ∧
                    G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0)) := by
            refine Finset.sum_congr rfl ?_
            intro y₁ _hy₁
            refine Finset.sum_congr rfl ?_
            intro a₂ _ha₂
            rw [Finset.mul_sum]
    _ = ∑ y₁, ∑ y₂, ∑ a₂,
          ((G₁.q.condFst x₁).p y₁ : ℝ) *
            (((G₂.q.condFst x₂).p y₂ : ℝ) *
              ∑ b₁, ∑ b₂, ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) *
                (if G₁.proj x₁ y₁ b₁ = a₁ ∧
                    G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0)) := by
            refine Finset.sum_congr rfl ?_
            intro y₁ _hy₁
            exact (Finset.sum_comm
              (s := (Finset.univ : Finset A₂))
              (t := (Finset.univ : Finset Y₂))
              (f := fun a₂ y₂ =>
                ((G₁.q.condFst x₁).p y₁ : ℝ) *
                  (((G₂.q.condFst x₂).p y₂ : ℝ) *
                    ∑ b₁, ∑ b₂, ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) *
                      (if G₁.proj x₁ y₁ b₁ = a₁ ∧
                          G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0))))
    _ = ∑ y₁, ∑ y₂,
          ((G₁.q.condFst x₁).p y₁ : ℝ) *
            (((G₂.q.condFst x₂).p y₂ : ℝ) *
              ∑ a₂, ∑ b₁, ∑ b₂, ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) *
                (if G₁.proj x₁ y₁ b₁ = a₁ ∧
                    G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0)) := by
            refine Finset.sum_congr rfl ?_
            intro y₁ _hy₁
            refine Finset.sum_congr rfl ?_
            intro y₂ _hy₂
            simp only [Finset.mul_sum]
    _ = ∑ y₁, ∑ y₂,
          ((G₁.q.condFst x₁).p y₁ : ℝ) *
            (((G₂.q.condFst x₂).p y₂ : ℝ) *
              ∑ b₁, ∑ b₂, ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) *
                (if G₁.proj x₁ y₁ b₁ = a₁ then 1 else 0)) := by
            refine Finset.sum_congr rfl ?_
            intro y₁ _hy₁
            refine Finset.sum_congr rfl ?_
            intro y₂ _hy₂
            rw [hlabel y₁ y₂]
    _ = ∑ y₁, ((G₁.q.condFst x₁).p y₁ : ℝ) *
          ∑ b₁, (∑ y₂, ((G₂.q.condFst x₂).p y₂ : ℝ) *
            ∑ b₂, ((κ (y₁, y₂)).p (b₁, b₂) : ℝ)) *
              (if G₁.proj x₁ y₁ b₁ = a₁ then 1 else 0) := hfactor

omit [Nonempty X₁] [Nonempty A₁] [Nonempty B₁]
  [Nonempty X₂] [Nonempty A₂] [Nonempty B₂] in
theorem tensorCollisionMass_eq_randomizedCollisionMass
    (G₁ : ProjectionGame X₁ Y₁ A₁ B₁)
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂))
    (x₁ : X₁) (x₂ : X₂) (a₁ : A₁) (a₂ : A₂)
    (h₁ : (G₁.q.map Prod.fst).p x₁ ≠ 0)
    (h₂ : (G₂.q.map Prod.fst).p x₂ ≠ 0) :
    tensorCollisionMass G₁ G₂ κ x₁ x₂ a₁ a₂ =
      randomizedCollisionMass (ProjectionGame.tensor G₁ G₂) κ
        (x₁, x₂) (a₁, a₂) := by
  classical
  unfold tensorCollisionMass randomizedCollisionMass
  simp_rw [tensor_condFst_apply_of_marginals_ne_zero G₁ G₂ x₁ x₂ _ _ h₁ h₂]
  simp only [Fintype.sum_prod_type]
  simp only [ProjectionGame.tensor, NNReal.coe_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro y₁ _hy₁
  refine Finset.sum_congr rfl ?_
  intro y₂ _hy₂
  refine Finset.sum_congr rfl ?_
  intro b₁ _hb₁
  refine Finset.sum_congr rfl ?_
  intro b₂ _hb₂
  simp only [Prod.mk.injEq]
  ring

omit [Nonempty X₁] [Nonempty A₁] [Nonempty B₁]
  [Nonempty X₂] [Nonempty A₂] [Nonempty B₂] in
theorem tensorCollisionMass_nonneg
    (G₁ : ProjectionGame X₁ Y₁ A₁ B₁)
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂))
    (x₁ : X₁) (x₂ : X₂) (a₁ : A₁) (a₂ : A₂) :
    0 ≤ tensorCollisionMass G₁ G₂ κ x₁ x₂ a₁ a₂ := by
  classical
  unfold tensorCollisionMass
  positivity

/-- The squared collision value of a product assignment `κ`, written as an iterated sum over the two
coordinates: the average over Alice's questions `(x₁, x₂)` of `∑ (a₁, a₂), tensorCollisionMass²`.
It equals `randomizedCollisionSquareFor (G₁ ⊗ G₂) κ`. -/
def tensorCollisionSquareFor
    (G₁ : ProjectionGame X₁ Y₁ A₁ B₁)
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂)) : ℝ := by
  classical
  exact ∑ x₁, ((G₁.q.map Prod.fst).p x₁ : ℝ) *
    ∑ x₂, ((G₂.q.map Prod.fst).p x₂ : ℝ) *
      ∑ a₁, ∑ a₂, (tensorCollisionMass G₁ G₂ κ x₁ x₂ a₁ a₂) ^ 2

omit [Nonempty X₁] [Nonempty A₁] [Nonempty B₁]
  [Nonempty X₂] [Nonempty A₂] [Nonempty B₂] in
theorem tensorCollisionSquareFor_eq_randomizedCollisionSquareFor_tensor
    (G₁ : ProjectionGame X₁ Y₁ A₁ B₁)
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂)) :
    tensorCollisionSquareFor G₁ G₂ κ =
      randomizedCollisionSquareFor (ProjectionGame.tensor G₁ G₂) κ := by
  classical
  have hterm : ∀ x₁ x₂,
      ((G₁.q.map Prod.fst).p x₁ : ℝ) *
          (((G₂.q.map Prod.fst).p x₂ : ℝ) *
            ∑ a₁, ∑ a₂,
              (tensorCollisionMass G₁ G₂ κ x₁ x₂ a₁ a₂) ^ 2) =
        ((ProjectionGame.tensor G₁ G₂).q.map Prod.fst).p (x₁, x₂) *
          ∑ a₁, ∑ a₂,
            (randomizedCollisionMass (ProjectionGame.tensor G₁ G₂) κ
              (x₁, x₂) (a₁, a₂)) ^ 2 := by
    intro x₁ x₂
    by_cases h₁ : (G₁.q.map Prod.fst).p x₁ = 0
    · change G₁.q.probNNReal (fun z => z.1 = x₁) = 0 at h₁
      rw [tensor_q_map_fst_apply]
      simp [h₁]
    · by_cases h₂ : (G₂.q.map Prod.fst).p x₂ = 0
      · change G₂.q.probNNReal (fun z => z.1 = x₂) = 0 at h₂
        rw [tensor_q_map_fst_apply]
        simp [h₂]
      · rw [tensor_q_map_fst_apply]
        rw [NNReal.coe_mul]
        simp_rw [tensorCollisionMass_eq_randomizedCollisionMass
          G₁ G₂ κ x₁ x₂ _ _ h₁ h₂]
        ring
  unfold tensorCollisionSquareFor randomizedCollisionSquareFor
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  calc
    (∑ x₁, ((G₁.q.map Prod.fst).p x₁ : ℝ) *
        ∑ x₂, ((G₂.q.map Prod.fst).p x₂ : ℝ) *
          ∑ a₁, ∑ a₂,
            (tensorCollisionMass G₁ G₂ κ x₁ x₂ a₁ a₂) ^ 2) =
        ∑ x₁, ∑ x₂, ((G₁.q.map Prod.fst).p x₁ : ℝ) *
          (((G₂.q.map Prod.fst).p x₂ : ℝ) *
            ∑ a₁, ∑ a₂,
              (tensorCollisionMass G₁ G₂ κ x₁ x₂ a₁ a₂) ^ 2) := by
              refine Finset.sum_congr rfl ?_
              intro x₁ _hx₁
              rw [Finset.mul_sum]
    _ = ∑ x₁, ∑ x₂,
          ((ProjectionGame.tensor G₁ G₂).q.map Prod.fst).p (x₁, x₂) *
            ∑ a₁, ∑ a₂,
              (randomizedCollisionMass (ProjectionGame.tensor G₁ G₂) κ
                (x₁, x₂) (a₁, a₂)) ^ 2 := by
              refine Finset.sum_congr rfl ?_
              intro x₁ _hx₁
              refine Finset.sum_congr rfl ?_
              intro x₂ _hx₂
              exact hterm x₁ x₂

section

variable [DecidableEq Y₁]

omit [Nonempty X₁] [Nonempty A₁] [Nonempty X₂] [Nonempty A₂] [Nonempty B₂] in
/-- For every randomized product assignment `κ`, the squared collision value of `κ` in `G₁ ⊗ G₂` is
at most `collisionValueSq G₁`: summing out the second label bounds it by the collision square of
`tensorFirstAssignment G₂ κ x₂` in `G₁`, averaged over `x₂`. -/
theorem tensorCollisionSquareFor_le_collisionValueSq_left
    (G₁ : ProjectionGame X₁ Y₁ A₁ B₁)
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂)) :
    tensorCollisionSquareFor G₁ G₂ κ ≤ collisionValueSq G₁ := by
  classical
  have hpoint : ∀ x₁ x₂ a₁,
      ∑ a₂, (tensorCollisionMass G₁ G₂ κ x₁ x₂ a₁ a₂) ^ 2 ≤
        (randomizedCollisionMass G₁ (tensorFirstAssignment G₂ κ x₂) x₁ a₁) ^ 2 := by
    intro x₁ x₂ a₁
    calc
      ∑ a₂, (tensorCollisionMass G₁ G₂ κ x₁ x₂ a₁ a₂) ^ 2 ≤
          (∑ a₂, tensorCollisionMass G₁ G₂ κ x₁ x₂ a₁ a₂) ^ 2 := by
            simpa [pow_two] using
              (Finset.sum_sq_le_sq_sum_of_nonneg
                (s := (Finset.univ : Finset A₂))
                (f := fun a₂ => tensorCollisionMass G₁ G₂ κ x₁ x₂ a₁ a₂)
                (by
                  intro a₂ _ha₂
                  exact tensorCollisionMass_nonneg G₁ G₂ κ x₁ x₂ a₁ a₂))
      _ = (randomizedCollisionMass G₁ (tensorFirstAssignment G₂ κ x₂) x₁ a₁) ^ 2 := by
            rw [tensorCollisionMass_sum_right_eq]
  have hswap : ∀ (P : X₁ → X₂ → ℝ),
      (∑ x₁, ((G₁.q.map Prod.fst).p x₁ : ℝ) *
        ∑ x₂, ((G₂.q.map Prod.fst).p x₂ : ℝ) * P x₁ x₂) =
      ∑ x₂, ((G₂.q.map Prod.fst).p x₂ : ℝ) *
        ∑ x₁, ((G₁.q.map Prod.fst).p x₁ : ℝ) * P x₁ x₂ := by
    intro P
    calc
      (∑ x₁, ((G₁.q.map Prod.fst).p x₁ : ℝ) *
          ∑ x₂, ((G₂.q.map Prod.fst).p x₂ : ℝ) * P x₁ x₂) =
          ∑ x₁, ∑ x₂, ((G₁.q.map Prod.fst).p x₁ : ℝ) *
            (((G₂.q.map Prod.fst).p x₂ : ℝ) * P x₁ x₂) := by
              refine Finset.sum_congr rfl ?_
              intro x₁ _hx₁
              rw [Finset.mul_sum]
      _ = ∑ x₂, ∑ x₁, ((G₁.q.map Prod.fst).p x₁ : ℝ) *
            (((G₂.q.map Prod.fst).p x₂ : ℝ) * P x₁ x₂) := by
              exact (Finset.sum_comm
                (s := (Finset.univ : Finset X₁))
                (t := (Finset.univ : Finset X₂))
                (f := fun x₁ x₂ =>
                  ((G₁.q.map Prod.fst).p x₁ : ℝ) *
                    (((G₂.q.map Prod.fst).p x₂ : ℝ) * P x₁ x₂)))
      _ = ∑ x₂, ((G₂.q.map Prod.fst).p x₂ : ℝ) *
            ∑ x₁, ((G₁.q.map Prod.fst).p x₁ : ℝ) * P x₁ x₂ := by
              refine Finset.sum_congr rfl ?_
              intro x₂ _hx₂
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro x₁ _hx₁
              ring
  unfold tensorCollisionSquareFor
  calc
    ∑ x₁, ((G₁.q.map Prod.fst).p x₁ : ℝ) *
        ∑ x₂, ((G₂.q.map Prod.fst).p x₂ : ℝ) *
          ∑ a₁, ∑ a₂, (tensorCollisionMass G₁ G₂ κ x₁ x₂ a₁ a₂) ^ 2 ≤
        ∑ x₁, ((G₁.q.map Prod.fst).p x₁ : ℝ) *
          ∑ x₂, ((G₂.q.map Prod.fst).p x₂ : ℝ) *
            ∑ a₁, (randomizedCollisionMass G₁
              (tensorFirstAssignment G₂ κ x₂) x₁ a₁) ^ 2 := by
      refine Finset.sum_le_sum ?_
      intro x₁ _hx₁
      exact mul_le_mul_of_nonneg_left (by
        refine Finset.sum_le_sum ?_
        intro x₂ _hx₂
        exact mul_le_mul_of_nonneg_left (by
          refine Finset.sum_le_sum ?_
          intro a₁ _ha₁
          exact hpoint x₁ x₂ a₁) (NNReal.coe_nonneg _)) (NNReal.coe_nonneg _)
    _ = ∑ x₂, ((G₂.q.map Prod.fst).p x₂ : ℝ) *
          randomizedCollisionSquareFor G₁ (tensorFirstAssignment G₂ κ x₂) := by
      rw [hswap]
      refine Finset.sum_congr rfl ?_
      intro x₂ _hx₂
      unfold randomizedCollisionSquareFor
      rw [Finset.mul_sum]
    _ ≤ ∑ x₂, ((G₂.q.map Prod.fst).p x₂ : ℝ) * collisionValueSq G₁ := by
      refine Finset.sum_le_sum ?_
      intro x₂ _hx₂
      exact mul_le_mul_of_nonneg_left
        (randomizedCollisionSquareFor_le_collisionValueSq G₁
          (tensorFirstAssignment G₂ κ x₂)) (NNReal.coe_nonneg _)
    _ = collisionValueSq G₁ := by
      rw [← Finset.sum_mul]
      have hmass : ∑ x₂, ((G₂.q.map Prod.fst).p x₂ : ℝ) = 1 := by
        exact_mod_cast (G₂.q.map Prod.fst).mass_one
      rw [hmass]
      ring

end

section DeterministicAssignments

variable [DecidableEq Y₁] [DecidableEq Y₂]

omit [Nonempty X₁] [Nonempty A₁] [Nonempty B₁] [DecidableEq Y₁] in
theorem randomizedCollisionMass_pure
    (G : ProjectionGame X₁ Y₁ A₁ B₁) (b : Y₁ → B₁)
    (x : X₁) (a : A₁) :
    randomizedCollisionMass G (fun y => FDist.pure (b y)) x a =
      collisionMass G b x a := by
  classical
  unfold randomizedCollisionMass collisionMass
  refine Finset.sum_congr rfl ?_
  intro y _hy
  rw [Finset.sum_eq_single (b y)]
  · simp only [FDist.pure_apply_self, NNReal.coe_one, one_mul]
  · intro b' _hb' hne
    rw [FDist.pure_apply_ne hne]
    simp
  · intro hmem
    simp at hmem

omit [Nonempty X₁] [Nonempty A₁] [Nonempty B₁] [DecidableEq Y₁] in
theorem randomizedCollisionSquareFor_pure
    (G : ProjectionGame X₁ Y₁ A₁ B₁) (b : Y₁ → B₁) :
    randomizedCollisionSquareFor G (fun y => FDist.pure (b y)) =
      collisionSquareFor G b := by
  classical
  unfold randomizedCollisionSquareFor collisionSquareFor
  refine Finset.sum_congr rfl ?_
  intro x _hx
  refine congrArg (fun z : ℝ => ((G.q.map Prod.fst).p x : ℝ) * z) ?_
  refine Finset.sum_congr rfl ?_
  intro a _ha
  rw [randomizedCollisionMass_pure]

omit [Nonempty X₁] [Nonempty A₁] [Nonempty X₂] [Nonempty A₂] in
/-- Claim 2.4 of Dinur–Steurer, in squared form: `collisionValueSq (G₁ ⊗ G₂) ≤ collisionValueSq G₁`.

The paper states `‖G₁ ⊗ G₂‖ ≤ ‖G₁‖` for the collision value; `collisionValueSq` is its square.
It is a maximum over deterministic Bob assignments, which suffices because the bound
`tensorCollisionSquareFor_le_collisionValueSq_left` holds for every randomized assignment. -/
theorem collisionValueSq_tensor_le_collisionValueSq_left
    (G₁ : ProjectionGame X₁ Y₁ A₁ B₁)
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂) :
    collisionValueSq (ProjectionGame.tensor G₁ G₂) ≤
      collisionValueSq G₁ := by
  classical
  unfold collisionValueSq
  apply Finset.max'_le
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨b, _hb, rfl⟩
  let κ : (Y₁ × Y₂) → FDist (B₁ × B₂) := fun y => FDist.pure (b y)
  have h := tensorCollisionSquareFor_le_collisionValueSq_left G₁ G₂ κ
  rw [← randomizedCollisionSquareFor_pure (ProjectionGame.tensor G₁ G₂) b]
  rw [← tensorCollisionSquareFor_eq_randomizedCollisionSquareFor_tensor G₁ G₂ κ]
  exact h

omit [Nonempty X₁] [Nonempty X₂] in
/-- `val(G₁ ⊗ G₂)² ≤ val(G₁)`, obtained from Claim 2.4 by comparing the value with the collision
value on both sides. -/
theorem tensor_value_sq_le_left_value
    (G₁ : ProjectionGame X₁ Y₁ A₁ B₁)
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂) :
    (ProjectionGame.tensor G₁ G₂).value ^ 2 ≤ G₁.value := by
  calc
    (ProjectionGame.tensor G₁ G₂).value ^ 2 ≤
        collisionValueSq (ProjectionGame.tensor G₁ G₂) :=
      value_sq_le_collisionValueSq (ProjectionGame.tensor G₁ G₂)
    _ ≤ collisionValueSq G₁ :=
      collisionValueSq_tensor_le_collisionValueSq_left G₁ G₂
    _ ≤ G₁.value := collisionValueSq_le_value G₁

end DeterministicAssignments

end Tensor

end

end Games.DinurSteurer
