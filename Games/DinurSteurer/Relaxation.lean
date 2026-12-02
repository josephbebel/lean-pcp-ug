import Games.DinurSteurer.Tensor
import Probability.FDist.Uniform
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Dinur–Steurer: vector assignments and threshold rounding

This file develops the relaxation of Section 4 of Dinur–Steurer, *Analytical approach to
parallel repetition* (arXiv:1305.1979), for finite projection games.

* `VectorAssignment`: Bob assignments with values in a finite `L²` space (Section 4.1), with
  their collision square `vectorCollisionSquareFor`. Randomized assignments embed through
  `singletonVectorAssignment`, and the collision square is multiplicative under
  `tensorVectorAssignment` (`vectorCollisionSquareFor_tensorVectorAssignment`).
* Two vector assignments induced by a product assignment on `G₁ ⊗ G₂`:
  `tensorFirstVectorAssignment`, whose collision square bounds that of the product assignment,
  and `tensorProjectedVectorAssignment`, whose collision square equals it.
* The analytic inequality `dinurSteurer_lemma_4_5` (Lemma 4.5) and its `0/1`-weighted form
  `dinurSteurer_corollary_4_6` (Corollary 4.6).
* Threshold rounding: `dinurSteurer_thresholdAssignment` and `dinurSteurer_lemma_4_3`, the
  rounding step of Lemma 4.3, which averages over a uniform threshold `τ ∈ [0, 1]`.
-/

namespace Games.DinurSteurer

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace Relaxation
open Probability

open DinurSteurer

/-- A vector assignment for Bob questions `Y` and labels `B`, with values in `L²(Ω, ρ)` for a finite
probability space `(Ω, ρ)`: a nonnegative function `f y b ω` with `‖∑ b, f y b‖² ≤ 1` for every
`y`. This is the finite form of the vector assignments of Section 4.1 of Dinur–Steurer. The
environment distribution `ρ` is part of the data, so that randomized assignments embed with
`Ω = Unit` (`singletonVectorAssignment`) without changing the collision square. -/
structure VectorAssignment (Y B Ω : Type*) [Fintype Y] [Fintype B] [Fintype Ω]
    where
  ρ : FDist Ω
  f : Y → B → Ω → ℝ
  nonneg : ∀ y b ω, 0 ≤ f y b ω
  normalized : ∀ y, ∑ ω, (ρ.p ω : ℝ) * (∑ b, f y b ω) ^ 2 ≤ 1

variable {X Y A B Ω : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Ω]
variable [Nonempty Y]

/-- The collision mass of a vector assignment at Alice question `x`, projected label `a` and
environment point `ω`: `∑ y, P(y | x) ∑ b, f y b ω · [proj x y b = a]`. -/
def vectorCollisionMass
    (G : ProjectionGame X Y A B)
    (F : VectorAssignment Y B Ω)
    (x : X) (a : A) (ω : Ω) : ℝ := by
  classical
  exact ∑ y, ((G.q.condFst x).p y : ℝ) *
    ∑ b, F.f y b ω * (if G.proj x y b = a then 1 else 0)

/-- The collision square of a vector assignment: the average over Alice questions `x` of
`∑ a, ‖vectorCollisionMass G F x a‖²`, the norm taken in `L²(Ω, ρ)`. -/
def vectorCollisionSquareFor
    (G : ProjectionGame X Y A B)
    (F : VectorAssignment Y B Ω) : ℝ := by
  classical
  exact ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
    ∑ a, ∑ ω, (F.ρ.p ω : ℝ) * (vectorCollisionMass G F x a ω) ^ 2

/-- A randomized Bob assignment `κ` as a vector assignment over the one-point environment. -/
def singletonVectorAssignment
    (κ : Y → FDist B) : VectorAssignment Y B Unit where
  ρ := FDist.pure ()
  f := fun y b _ => (κ y).p b
  nonneg := by
    intro y b ω
    positivity
  normalized := by
    intro y
    rw [Finset.sum_eq_single ()]
    · simp only [FDist.pure_apply_self, NNReal.coe_one, one_mul]
      have hmass : ∑ b : B, ((κ y).p b : ℝ) = 1 := by
        exact_mod_cast (κ y).mass_one
      rw [hmass]
      norm_num
    · intro ω _hω hne
      exact False.elim (hne rfl)
    · intro hmem
      simp at hmem

theorem vectorCollisionMass_singleton
    (G : ProjectionGame X Y A B) (κ : Y → FDist B)
    (x : X) (a : A) :
    vectorCollisionMass G (singletonVectorAssignment κ) x a () =
      randomizedCollisionMass G κ x a := by
  classical
  unfold vectorCollisionMass randomizedCollisionMass singletonVectorAssignment
  rfl

theorem vectorCollisionSquareFor_singleton
    (G : ProjectionGame X Y A B) (κ : Y → FDist B) :
    vectorCollisionSquareFor G (singletonVectorAssignment κ) =
      randomizedCollisionSquareFor G κ := by
  classical
  unfold vectorCollisionSquareFor randomizedCollisionSquareFor
  refine Finset.sum_congr rfl ?_
  intro x _hx
  refine congrArg (fun z : ℝ => ((G.q.map Prod.fst).p x : ℝ) * z) ?_
  refine Finset.sum_congr rfl ?_
  intro a _ha
  rw [Finset.sum_eq_single ()]
  · change (↑((FDist.pure ()).p ()) : ℝ) *
      (vectorCollisionMass G (singletonVectorAssignment κ) x a ()) ^ 2 =
      (randomizedCollisionMass G κ x a) ^ 2
    simp only [FDist.pure_apply_self, NNReal.coe_one, one_mul]
    rw [vectorCollisionMass_singleton]
  · intro ω _hω hne
    exact False.elim (hne rfl)
  · intro hmem
    simp at hmem

section TensorProduct

variable {Y₁ B₁ Ω₁ Y₂ B₂ Ω₂ : Type*}
variable [Fintype Y₁] [Fintype B₁] [Fintype Ω₁]
variable [Fintype Y₂] [Fintype B₂] [Fintype Ω₂]

theorem tensorVectorAssignment_norm_eq_mul
    (F₁ : VectorAssignment Y₁ B₁ Ω₁)
    (F₂ : VectorAssignment Y₂ B₂ Ω₂)
    (y₁ : Y₁) (y₂ : Y₂) :
    (∑ ω : Ω₁ × Ω₂, ((F₁.ρ.prod F₂.ρ).p ω : ℝ) *
      (∑ b : B₁ × B₂,
        F₁.f y₁ b.1 ω.1 * F₂.f y₂ b.2 ω.2) ^ 2) =
      (∑ ω₁, (F₁.ρ.p ω₁ : ℝ) * (∑ b₁, F₁.f y₁ b₁ ω₁) ^ 2) *
        (∑ ω₂, (F₂.ρ.p ω₂ : ℝ) * (∑ b₂, F₂.f y₂ b₂ ω₂) ^ 2) := by
  classical
  have hsumB : ∀ (ω₁ : Ω₁) (ω₂ : Ω₂),
      (∑ b : B₁ × B₂,
        F₁.f y₁ b.1 ω₁ * F₂.f y₂ b.2 ω₂) =
        (∑ b₁, F₁.f y₁ b₁ ω₁) * (∑ b₂, F₂.f y₂ b₂ ω₂) := by
    intro ω₁ ω₂
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp_rw [FDist.prod_apply, NNReal.coe_mul, hsumB]
  have hterm : ∀ (ω₁ : Ω₁) (ω₂ : Ω₂),
      (↑(F₁.ρ.p ω₁) * ↑(F₂.ρ.p ω₂) : ℝ) *
          ((∑ b₁, F₁.f y₁ b₁ ω₁) * (∑ b₂, F₂.f y₂ b₂ ω₂)) ^ 2 =
        (↑(F₁.ρ.p ω₁) * (∑ b₁, F₁.f y₁ b₁ ω₁) ^ 2) *
          (↑(F₂.ρ.p ω₂) * (∑ b₂, F₂.f y₂ b₂ ω₂) ^ 2) := by
    intro ω₁ ω₂
    ring
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]

/-- The tensor product of two vector assignments: environment `Ω₁ × Ω₂` with the product
distribution, and `f (y₁, y₂) (b₁, b₂) (ω₁, ω₂) = f₁ y₁ b₁ ω₁ · f₂ y₂ b₂ ω₂`. -/
def tensorVectorAssignment
    (F₁ : VectorAssignment Y₁ B₁ Ω₁)
    (F₂ : VectorAssignment Y₂ B₂ Ω₂) :
    VectorAssignment (Y₁ × Y₂) (B₁ × B₂) (Ω₁ × Ω₂) where
  ρ := F₁.ρ.prod F₂.ρ
  f := fun y b ω => F₁.f y.1 b.1 ω.1 * F₂.f y.2 b.2 ω.2
  nonneg := by
    intro y b ω
    exact mul_nonneg (F₁.nonneg _ _ _) (F₂.nonneg _ _ _)
  normalized := by
    intro y
    rw [tensorVectorAssignment_norm_eq_mul]
    simpa using mul_le_mul (F₁.normalized y.1) (F₂.normalized y.2)
      (by positivity) (by positivity)

end TensorProduct

section TensorGame

variable {X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ Ω₁ Ω₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁]
variable [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂]
variable [Fintype Ω₁] [Fintype Ω₂]
variable [Nonempty X₁] [Nonempty Y₁] [Nonempty A₁] [Nonempty B₁]
variable [Nonempty X₂] [Nonempty Y₂] [Nonempty A₂] [Nonempty B₂]

omit [Nonempty X₁] [Nonempty A₁] [Nonempty B₁] [Nonempty X₂] [Nonempty A₂] [Nonempty B₂] in
theorem vectorCollisionMass_tensor_eq_mul
    (G₁ : ProjectionGame X₁ Y₁ A₁ B₁)
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (F₁ : VectorAssignment Y₁ B₁ Ω₁)
    (F₂ : VectorAssignment Y₂ B₂ Ω₂)
    (x₁ : X₁) (x₂ : X₂) (a₁ : A₁) (a₂ : A₂)
    (ω₁ : Ω₁) (ω₂ : Ω₂)
    (h₁ : (G₁.q.map Prod.fst).p x₁ ≠ 0)
    (h₂ : (G₂.q.map Prod.fst).p x₂ ≠ 0) :
    vectorCollisionMass (ProjectionGame.tensor G₁ G₂)
        (tensorVectorAssignment F₁ F₂) (x₁, x₂) (a₁, a₂) (ω₁, ω₂) =
      vectorCollisionMass G₁ F₁ x₁ a₁ ω₁ *
        vectorCollisionMass G₂ F₂ x₂ a₂ ω₂ := by
  classical
  have hcond : ∀ (z₁ : Y₁) (z₂ : Y₂),
      ((ProjectionGame.tensor G₁ G₂).q.condFst (x₁, x₂)).p (z₁, z₂) =
        (G₁.q.condFst x₁).p z₁ * (G₂.q.condFst x₂).p z₂ := by
    intro z₁ z₂
    simpa using
      (Games.DinurSteurer.Tensor.tensor_condFst_apply_of_marginals_ne_zero
        (X₁ := X₁) (Y₁ := Y₁) (A₁ := A₁) (B₁ := B₁)
        (X₂ := X₂) (Y₂ := Y₂) (A₂ := A₂) (B₂ := B₂)
        G₁ G₂ x₁ x₂ z₁ z₂ h₁ h₂)
  unfold vectorCollisionMass
  simp_rw [hcond]
  simp only [tensorVectorAssignment, Fintype.sum_prod_type,
    ProjectionGame.tensor, NNReal.coe_mul, Prod.mk.injEq]
  have hinner : ∀ (y₁ : Y₁) (y₂ : Y₂),
      (∑ b₁, ∑ b₂,
        F₁.f y₁ b₁ ω₁ * F₂.f y₂ b₂ ω₂ *
          (if G₁.proj x₁ y₁ b₁ = a₁ ∧ G₂.proj x₂ y₂ b₂ = a₂ then
            (1 : ℝ) else 0)) =
        (∑ b₁, F₁.f y₁ b₁ ω₁ *
          (if G₁.proj x₁ y₁ b₁ = a₁ then (1 : ℝ) else 0)) *
          (∑ b₂, F₂.f y₂ b₂ ω₂ *
            (if G₂.proj x₂ y₂ b₂ = a₂ then (1 : ℝ) else 0)) := by
    intro y₁ y₂
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl ?_
    intro b₁ _hb₁
    refine Finset.sum_congr rfl ?_
    intro b₂ _hb₂
    by_cases h₁' : G₁.proj x₁ y₁ b₁ = a₁ <;>
      by_cases h₂' : G₂.proj x₂ y₂ b₂ = a₂ <;>
      simp [h₁', h₂']
  simp_rw [hinner]
  calc
    _ = ∑ y₁, ∑ y₂,
        (↑((G₁.q.condFst x₁).p y₁) *
          (∑ b₁, F₁.f y₁ b₁ ω₁ *
            (if G₁.proj x₁ y₁ b₁ = a₁ then (1 : ℝ) else 0))) *
          (↑((G₂.q.condFst x₂).p y₂) *
            (∑ b₂, F₂.f y₂ b₂ ω₂ *
              (if G₂.proj x₂ y₂ b₂ = a₂ then (1 : ℝ) else 0))) := by
      refine Finset.sum_congr rfl ?_
      intro y₁ _hy₁
      refine Finset.sum_congr rfl ?_
      intro y₂ _hy₂
      ring
    _ = _ := by
      rw [Finset.sum_mul_sum]

omit [Nonempty X₁] [Nonempty A₁] [Nonempty B₁] [Nonempty X₂] [Nonempty A₂] [Nonempty B₂] in
/-- The collision square is multiplicative under tensoring: the collision square of
`tensorVectorAssignment F₁ F₂` in `G₁ ⊗ G₂` is the product of the two collision squares. -/
theorem vectorCollisionSquareFor_tensorVectorAssignment
    (G₁ : ProjectionGame X₁ Y₁ A₁ B₁)
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (F₁ : VectorAssignment Y₁ B₁ Ω₁)
    (F₂ : VectorAssignment Y₂ B₂ Ω₂) :
    vectorCollisionSquareFor (ProjectionGame.tensor G₁ G₂)
        (tensorVectorAssignment F₁ F₂) =
      vectorCollisionSquareFor G₁ F₁ * vectorCollisionSquareFor G₂ F₂ := by
  classical
  have hterm : ∀ x₁ x₂,
      ((G₁.q.map Prod.fst).p x₁ : ℝ) *
          (((G₂.q.map Prod.fst).p x₂ : ℝ) *
            (∑ a₁, ∑ a₂, ∑ ω₁, ∑ ω₂,
              ((tensorVectorAssignment F₁ F₂).ρ.p (ω₁, ω₂) : ℝ) *
                (vectorCollisionMass (ProjectionGame.tensor G₁ G₂)
                  (tensorVectorAssignment F₁ F₂) (x₁, x₂) (a₁, a₂)
                  (ω₁, ω₂)) ^ 2)) =
        (((G₁.q.map Prod.fst).p x₁ : ℝ) *
          (∑ a₁, ∑ ω₁, (F₁.ρ.p ω₁ : ℝ) *
            (vectorCollisionMass G₁ F₁ x₁ a₁ ω₁) ^ 2)) *
        (((G₂.q.map Prod.fst).p x₂ : ℝ) *
          (∑ a₂, ∑ ω₂, (F₂.ρ.p ω₂ : ℝ) *
            (vectorCollisionMass G₂ F₂ x₂ a₂ ω₂) ^ 2)) := by
    intro x₁ x₂
    by_cases h₁ : (G₁.q.map Prod.fst).p x₁ = 0
    · have h₁' : ((G₁.q.map Prod.fst).p x₁ : ℝ) = 0 := by
        exact_mod_cast h₁
      rw [h₁']
      ring
    · by_cases h₂ : (G₂.q.map Prod.fst).p x₂ = 0
      · have h₂' : ((G₂.q.map Prod.fst).p x₂ : ℝ) = 0 := by
          exact_mod_cast h₂
        rw [h₂']
        ring
      · have hmass : ∀ (a₁ : A₁) (a₂ : A₂) (ω₁ : Ω₁) (ω₂ : Ω₂),
            vectorCollisionMass (ProjectionGame.tensor G₁ G₂)
                (tensorVectorAssignment F₁ F₂) (x₁, x₂) (a₁, a₂) (ω₁, ω₂) =
              vectorCollisionMass G₁ F₁ x₁ a₁ ω₁ *
                vectorCollisionMass G₂ F₂ x₂ a₂ ω₂ := by
          intro a₁ a₂ ω₁ ω₂
          exact vectorCollisionMass_tensor_eq_mul
            G₁ G₂ F₁ F₂ x₁ x₂ a₁ a₂ ω₁ ω₂ h₁ h₂
        have hblock :
            (∑ a₁, ∑ a₂, ∑ ω₁, ∑ ω₂,
              ((tensorVectorAssignment F₁ F₂).ρ.p (ω₁, ω₂) : ℝ) *
                (vectorCollisionMass (ProjectionGame.tensor G₁ G₂)
                  (tensorVectorAssignment F₁ F₂) (x₁, x₂) (a₁, a₂)
                  (ω₁, ω₂)) ^ 2) =
              (∑ a₁, ∑ ω₁, (F₁.ρ.p ω₁ : ℝ) *
                (vectorCollisionMass G₁ F₁ x₁ a₁ ω₁) ^ 2) *
              (∑ a₂, ∑ ω₂, (F₂.ρ.p ω₂ : ℝ) *
                (vectorCollisionMass G₂ F₂ x₂ a₂ ω₂) ^ 2) := by
          simp_rw [hmass]
          simp only [tensorVectorAssignment]
          simp_rw [FDist.prod_apply, NNReal.coe_mul]
          calc
            _ = ∑ a₁, ∑ a₂, ∑ ω₁, ∑ ω₂,
                ((F₁.ρ.p ω₁ : ℝ) *
                  (vectorCollisionMass G₁ F₁ x₁ a₁ ω₁) ^ 2) *
                ((F₂.ρ.p ω₂ : ℝ) *
                  (vectorCollisionMass G₂ F₂ x₂ a₂ ω₂) ^ 2) := by
              refine Finset.sum_congr rfl ?_
              intro a₁ _ha₁
              refine Finset.sum_congr rfl ?_
              intro a₂ _ha₂
              refine Finset.sum_congr rfl ?_
              intro ω₁ _hω₁
              refine Finset.sum_congr rfl ?_
              intro ω₂ _hω₂
              ring
            _ = _ := by
              rw [Finset.sum_mul_sum]
              refine Finset.sum_congr rfl ?_
              intro a₁ _ha₁
              refine Finset.sum_congr rfl ?_
              intro a₂ _ha₂
              rw [Finset.sum_mul_sum]
        rw [hblock]
        ring
  unfold vectorCollisionSquareFor
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  simp_rw [Games.DinurSteurer.Tensor.tensor_q_map_fst_apply
    (X₁ := X₁) (Y₁ := Y₁) (A₁ := A₁) (B₁ := B₁)
    (X₂ := X₂) (Y₂ := Y₂) (A₂ := A₂) (B₂ := B₂) G₁ G₂]
  simp only [NNReal.coe_mul]
  calc
    _ = ∑ x₁, ∑ x₂,
        ((G₁.q.map Prod.fst).p x₁ : ℝ) *
          (((G₂.q.map Prod.fst).p x₂ : ℝ) *
            ∑ a₁, ∑ a₂, ∑ ω₁, ∑ ω₂,
              ((tensorVectorAssignment F₁ F₂).ρ.p (ω₁, ω₂) : ℝ) *
                (vectorCollisionMass (ProjectionGame.tensor G₁ G₂)
                  (tensorVectorAssignment F₁ F₂) (x₁, x₂) (a₁, a₂)
                  (ω₁, ω₂)) ^ 2) := by
      refine Finset.sum_congr rfl ?_
      intro x₁ _hx₁
      refine Finset.sum_congr rfl ?_
      intro x₂ _hx₂
      ring
    _ = ∑ x₁, ∑ x₂,
        (((G₁.q.map Prod.fst).p x₁ : ℝ) *
          (∑ a₁, ∑ ω₁, (F₁.ρ.p ω₁ : ℝ) *
            (vectorCollisionMass G₁ F₁ x₁ a₁ ω₁) ^ 2)) *
        (((G₂.q.map Prod.fst).p x₂ : ℝ) *
          (∑ a₂, ∑ ω₂, (F₂.ρ.p ω₂ : ℝ) *
            (vectorCollisionMass G₂ F₂ x₂ a₂ ω₂) ^ 2)) := by
      refine Finset.sum_congr rfl ?_
      intro x₁ _hx₁
      refine Finset.sum_congr rfl ?_
      intro x₂ _hx₂
      exact hterm x₁ x₂
    _ = _ := by
      rw [Finset.sum_mul_sum]

end TensorGame

section InducedVectorAssignment

variable {X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁]
variable [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂]
variable [Nonempty X₁] [Nonempty Y₁] [Nonempty A₁] [Nonempty B₁]
variable [Nonempty X₂] [Nonempty Y₂] [Nonempty A₂] [Nonempty B₂]
variable [DecidableEq Y₁]

/-- The vector assignment for `G₁` induced by a product Bob assignment `κ` on `G₁ ⊗ G₂`, with
environment the second Alice question `x₂` (distributed by `G₂`'s Alice marginal) and value
`tensorFirstAssignment G₂ κ x₂ y₁`. This is the first step of Dinur–Steurer's bound on the
collision value of a product game. -/
def tensorFirstVectorAssignment
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂)) :
    VectorAssignment Y₁ B₁ X₂ where
  ρ := G₂.q.map Prod.fst
  f := fun y₁ b₁ x₂ =>
    ((Games.DinurSteurer.Tensor.tensorFirstAssignment G₂ κ x₂ y₁).p b₁ : ℝ)
  nonneg := by
    intro y₁ b₁ x₂
    positivity
  normalized := by
    intro y₁
    have hmass : ∀ x₂ : X₂,
        ∑ b₁ : B₁,
          (((Games.DinurSteurer.Tensor.tensorFirstAssignment G₂ κ x₂ y₁).p b₁ : ℝ)) = 1 := by
      intro x₂
      exact_mod_cast
        (Games.DinurSteurer.Tensor.tensorFirstAssignment G₂ κ x₂ y₁).mass_one
    simp_rw [hmass]
    have hdist : ∑ x₂ : X₂, ((G₂.q.map Prod.fst).p x₂ : ℝ) = 1 := by
      exact_mod_cast (G₂.q.map Prod.fst).mass_one
    simp [hdist]

omit [Nonempty X₁] [Nonempty A₁] [Nonempty B₁] [Nonempty X₂] [Nonempty A₂] [Nonempty B₂]
  [DecidableEq Y₁] in
theorem vectorCollisionMass_tensorFirstVectorAssignment
    (G₁ : ProjectionGame X₁ Y₁ A₁ B₁)
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂))
    (x₁ : X₁) (a₁ : A₁) (x₂ : X₂) :
    vectorCollisionMass G₁ (tensorFirstVectorAssignment G₂ κ) x₁ a₁ x₂ =
      randomizedCollisionMass G₁
        (Games.DinurSteurer.Tensor.tensorFirstAssignment G₂ κ x₂) x₁ a₁ := by
  classical
  unfold vectorCollisionMass randomizedCollisionMass tensorFirstVectorAssignment
  rfl

omit [Nonempty X₁] [Nonempty A₁] [Nonempty B₁] [Nonempty X₂] [Nonempty A₂] [Nonempty B₂]
  [DecidableEq Y₁] in
/-- The collision square of a product assignment `κ` on `G₁ ⊗ G₂` is at most the collision square
of the induced vector assignment `tensorFirstVectorAssignment G₂ κ` for `G₁`. -/
theorem tensorCollisionSquareFor_le_tensorFirstVectorCollisionSquare
    (G₁ : ProjectionGame X₁ Y₁ A₁ B₁)
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂)) :
    Games.DinurSteurer.Tensor.tensorCollisionSquareFor G₁ G₂ κ ≤
      vectorCollisionSquareFor G₁ (tensorFirstVectorAssignment G₂ κ) := by
  classical
  have hpoint : ∀ x₁ x₂ a₁,
      ∑ a₂, (Games.DinurSteurer.Tensor.tensorCollisionMass G₁ G₂ κ x₁ x₂ a₁ a₂) ^ 2 ≤
        (randomizedCollisionMass G₁
          (Games.DinurSteurer.Tensor.tensorFirstAssignment G₂ κ x₂) x₁ a₁) ^ 2 := by
    intro x₁ x₂ a₁
    calc
      ∑ a₂, (Games.DinurSteurer.Tensor.tensorCollisionMass G₁ G₂ κ
          x₁ x₂ a₁ a₂) ^ 2 ≤
          (∑ a₂, Games.DinurSteurer.Tensor.tensorCollisionMass G₁ G₂ κ
            x₁ x₂ a₁ a₂) ^ 2 := by
        simpa [pow_two] using
          (Finset.sum_sq_le_sq_sum_of_nonneg
            (s := (Finset.univ : Finset A₂))
            (f := fun a₂ => Games.DinurSteurer.Tensor.tensorCollisionMass
              G₁ G₂ κ x₁ x₂ a₁ a₂)
            (by
              intro a₂ _ha₂
              exact Games.DinurSteurer.Tensor.tensorCollisionMass_nonneg
                G₁ G₂ κ x₁ x₂ a₁ a₂))
      _ = (randomizedCollisionMass G₁
          (Games.DinurSteurer.Tensor.tensorFirstAssignment G₂ κ x₂) x₁ a₁) ^ 2 := by
        rw [Games.DinurSteurer.Tensor.tensorCollisionMass_sum_right_eq]
  have hmass : ∀ x₁ a₁ x₂,
      vectorCollisionMass G₁ (tensorFirstVectorAssignment G₂ κ)
          x₁ a₁ x₂ =
        randomizedCollisionMass G₁
          (Games.DinurSteurer.Tensor.tensorFirstAssignment G₂ κ x₂) x₁ a₁ := by
    intro x₁ a₁ x₂
    exact vectorCollisionMass_tensorFirstVectorAssignment G₁ G₂ κ x₁ a₁ x₂
  unfold Games.DinurSteurer.Tensor.tensorCollisionSquareFor vectorCollisionSquareFor
  calc
    ∑ x₁, ((G₁.q.map Prod.fst).p x₁ : ℝ) *
        ∑ x₂, ((G₂.q.map Prod.fst).p x₂ : ℝ) *
          ∑ a₁, ∑ a₂,
            (Games.DinurSteurer.Tensor.tensorCollisionMass G₁ G₂ κ
              x₁ x₂ a₁ a₂) ^ 2 ≤
        ∑ x₁, ((G₁.q.map Prod.fst).p x₁ : ℝ) *
          ∑ x₂, ((G₂.q.map Prod.fst).p x₂ : ℝ) *
            ∑ a₁,
              (randomizedCollisionMass G₁
                (Games.DinurSteurer.Tensor.tensorFirstAssignment G₂ κ x₂)
                x₁ a₁) ^ 2 := by
      refine Finset.sum_le_sum ?_
      intro x₁ _hx₁
      exact mul_le_mul_of_nonneg_left (by
        refine Finset.sum_le_sum ?_
        intro x₂ _hx₂
        exact mul_le_mul_of_nonneg_left (by
          refine Finset.sum_le_sum ?_
          intro a₁ _ha₁
          exact hpoint x₁ x₂ a₁) (NNReal.coe_nonneg _)) (NNReal.coe_nonneg _)
    _ = ∑ x₁, ((G₁.q.map Prod.fst).p x₁ : ℝ) *
          ∑ a₁, ∑ x₂, ((G₂.q.map Prod.fst).p x₂ : ℝ) *
            (randomizedCollisionMass G₁
              (Games.DinurSteurer.Tensor.tensorFirstAssignment G₂ κ x₂)
              x₁ a₁) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro x₁ _hx₁
      calc
        ((G₁.q.map Prod.fst).p x₁ : ℝ) *
            ∑ x₂, ((G₂.q.map Prod.fst).p x₂ : ℝ) *
              ∑ a₁, (randomizedCollisionMass G₁
                (Games.DinurSteurer.Tensor.tensorFirstAssignment G₂ κ x₂)
                x₁ a₁) ^ 2 =
          ∑ x₂, ∑ a₁, ((G₁.q.map Prod.fst).p x₁ : ℝ) *
            (((G₂.q.map Prod.fst).p x₂ : ℝ) *
              (randomizedCollisionMass G₁
                (Games.DinurSteurer.Tensor.tensorFirstAssignment G₂ κ x₂)
                x₁ a₁) ^ 2) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro x₂ _hx₂
              rw [← mul_assoc, Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro a₁ _ha₁
              ring
        _ = ∑ a₁, ∑ x₂, ((G₁.q.map Prod.fst).p x₁ : ℝ) *
            (((G₂.q.map Prod.fst).p x₂ : ℝ) *
              (randomizedCollisionMass G₁
                (Games.DinurSteurer.Tensor.tensorFirstAssignment G₂ κ x₂)
                x₁ a₁) ^ 2) := by
              exact Finset.sum_comm
                (s := (Finset.univ : Finset X₂))
                (t := (Finset.univ : Finset A₁))
                (f := fun x₂ a₁ =>
                  ((G₁.q.map Prod.fst).p x₁ : ℝ) *
                    (((G₂.q.map Prod.fst).p x₂ : ℝ) *
                      (randomizedCollisionMass G₁
                        (Games.DinurSteurer.Tensor.tensorFirstAssignment G₂ κ x₂)
                        x₁ a₁) ^ 2))
        _ = ((G₁.q.map Prod.fst).p x₁ : ℝ) *
            ∑ a₁, ∑ x₂, ((G₂.q.map Prod.fst).p x₂ : ℝ) *
              (randomizedCollisionMass G₁
            (Games.DinurSteurer.Tensor.tensorFirstAssignment G₂ κ x₂)
                x₁ a₁) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro a₁ _ha₁
              rw [Finset.mul_sum]
    _ = ∑ x₁, ((G₁.q.map Prod.fst).p x₁ : ℝ) *
          ∑ a₁, ∑ x₂, ((G₂.q.map Prod.fst).p x₂ : ℝ) *
            (vectorCollisionMass G₁ (tensorFirstVectorAssignment G₂ κ)
              x₁ a₁ x₂) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro x₁ _hx₁
      refine congrArg (fun z : ℝ => ((G₁.q.map Prod.fst).p x₁ : ℝ) * z) ?_
      refine Finset.sum_congr rfl ?_
      intro a₁ _ha₁
      refine Finset.sum_congr rfl ?_
      intro x₂ _hx₂
      rw [hmass]
    _ = ∑ x₁, ((G₁.q.map Prod.fst).p x₁ : ℝ) *
          ∑ a₁, ∑ ω : X₂,
            ((tensorFirstVectorAssignment G₂ κ).ρ.p ω : ℝ) *
              (vectorCollisionMass G₁ (tensorFirstVectorAssignment G₂ κ)
                x₁ a₁ ω) ^ 2 := by
      rfl

end InducedVectorAssignment

/-- Lemma 4.5 of Dinur–Steurer, for finite nonnegative weights. If `A, B ≥ 0` and
`∑ w √(AB) = ρ · ∑ w (A + B)/2` with `0 ≤ ρ ≤ 1`, then
`∑ w min(A, B) ≥ (1 - √(1 - ρ²)) · ∑ w (A + B)/2`. The statement is homogeneous, so the weights
need not be normalized. This is the analytic inequality behind threshold rounding. -/
theorem dinurSteurer_lemma_4_5 {Ω : Type*} [Fintype Ω]
    (w A B : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω)
    (hA : ∀ ω, 0 ≤ A ω)
    (hB : ∀ ω, 0 ≤ B ω)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hgeom :
      (∑ ω, w ω * Real.sqrt (A ω * B ω)) =
        ρ * (∑ ω, w ω * ((A ω + B ω) / 2))) :
    ∑ ω, w ω * min (A ω) (B ω) ≥
      (1 - Real.sqrt (1 - ρ ^ 2)) *
        (∑ ω, w ω * ((A ω + B ω) / 2)) := by
  let M : ℝ := ∑ ω, w ω * ((A ω + B ω) / 2)
  let S : ℝ := ∑ ω, w ω * Real.sqrt (A ω * B ω)
  have hM : 0 ≤ M := by
    dsimp [M]
    apply Finset.sum_nonneg
    intro ω hω
    have hab : 0 ≤ A ω + B ω := add_nonneg (hA ω) (hB ω)
    exact mul_nonneg (hw ω) (div_nonneg hab (by norm_num))
  have hS : 0 ≤ S := by
    dsimp [S]
    apply Finset.sum_nonneg
    intro ω hω
    exact mul_nonneg (hw ω) (Real.sqrt_nonneg _)
  have hSρ : S = ρ * M := by
    simpa [M, S] using hgeom
  have hdiff_point (ω : Ω) :
      (Real.sqrt (A ω) - Real.sqrt (B ω)) ^ 2 =
        A ω + B ω - 2 * Real.sqrt (A ω * B ω) := by
    rw [Real.sqrt_mul (hA ω)]
    nlinarith [Real.sq_sqrt (hA ω), Real.sq_sqrt (hB ω)]
  have hplus_point (ω : Ω) :
      (Real.sqrt (A ω) + Real.sqrt (B ω)) ^ 2 =
        A ω + B ω + 2 * Real.sqrt (A ω * B ω) := by
    rw [Real.sqrt_mul (hA ω)]
    nlinarith [Real.sq_sqrt (hA ω), Real.sq_sqrt (hB ω)]
  have hsumAB :
      (∑ ω, w ω * (A ω + B ω)) =
        (∑ ω, w ω * A ω) + ∑ ω, w ω * B ω := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have havg :
      2 * (∑ ω, w ω * ((A ω + B ω) / 2)) =
        (∑ ω, w ω * A ω) + ∑ ω, w ω * B ω := by
    calc
      2 * (∑ ω, w ω * ((A ω + B ω) / 2)) =
          ∑ ω, 2 * (w ω * ((A ω + B ω) / 2)) := by
            rw [Finset.mul_sum]
      _ = ∑ ω, w ω * (A ω + B ω) := by
            apply Finset.sum_congr rfl
            intro ω hω
            ring
      _ = _ := hsumAB
  have htwice :
      (∑ ω, w ω * (2 * Real.sqrt (A ω * B ω))) =
        2 * ∑ ω, w ω * Real.sqrt (A ω * B ω) := by
    calc
      (∑ ω, w ω * (2 * Real.sqrt (A ω * B ω))) =
          ∑ ω, 2 * (w ω * Real.sqrt (A ω * B ω)) := by
            apply Finset.sum_congr rfl
            intro ω hω
            ring
      _ = 2 * ∑ ω, w ω * Real.sqrt (A ω * B ω) := by
            rw [Finset.mul_sum]
  have hdiff :
      (∑ ω, w ω * (Real.sqrt (A ω) - Real.sqrt (B ω)) ^ 2) =
        2 * (M - S) := by
    calc
      (∑ ω, w ω * (Real.sqrt (A ω) - Real.sqrt (B ω)) ^ 2) =
          ∑ ω, w ω * (A ω + B ω - 2 * Real.sqrt (A ω * B ω)) := by
            apply Finset.sum_congr rfl
            intro ω hω
            rw [hdiff_point]
      _ = ∑ ω, (w ω * (A ω + B ω) -
            w ω * (2 * Real.sqrt (A ω * B ω))) := by
            apply Finset.sum_congr rfl
            intro ω hω
            ring
      _ = (∑ ω, w ω * (A ω + B ω)) -
            ∑ ω, w ω * (2 * Real.sqrt (A ω * B ω)) := by
            rw [Finset.sum_sub_distrib]
      _ = ((∑ ω, w ω * A ω) + ∑ ω, w ω * B ω) -
            ∑ ω, w ω * (2 * Real.sqrt (A ω * B ω)) := by
            rw [hsumAB]
      _ = 2 * (M - S) := by
            dsimp [M, S]
            rw [← havg, htwice]
            ring
  have hplus :
      (∑ ω, w ω * (Real.sqrt (A ω) + Real.sqrt (B ω)) ^ 2) =
        2 * (M + S) := by
    calc
      (∑ ω, w ω * (Real.sqrt (A ω) + Real.sqrt (B ω)) ^ 2) =
          ∑ ω, w ω * (A ω + B ω + 2 * Real.sqrt (A ω * B ω)) := by
            apply Finset.sum_congr rfl
            intro ω hω
            rw [hplus_point]
      _ = ∑ ω, (w ω * (A ω + B ω) +
            w ω * (2 * Real.sqrt (A ω * B ω))) := by
            apply Finset.sum_congr rfl
            intro ω hω
            ring
      _ = (∑ ω, w ω * (A ω + B ω)) +
            ∑ ω, w ω * (2 * Real.sqrt (A ω * B ω)) := by
            rw [Finset.sum_add_distrib]
      _ = 2 * (M + S) := by
            dsimp [M, S]
            rw [hsumAB, htwice, ← havg]
            ring
  have hMsub : 0 ≤ M - S := by
    rw [hSρ]
    have haux : 0 ≤ M * (1 - ρ) := mul_nonneg hM (sub_nonneg.mpr hρ1)
    nlinarith
  have hterm (ω : Ω) :
      (Real.sqrt (w ω) * |Real.sqrt (A ω) - Real.sqrt (B ω)|) *
          (Real.sqrt (w ω) * (Real.sqrt (A ω) + Real.sqrt (B ω))) =
        w ω * |A ω - B ω| := by
    have hwsq : (Real.sqrt (w ω)) ^ 2 = w ω := Real.sq_sqrt (hw ω)
    have hp : 0 ≤ Real.sqrt (A ω) + Real.sqrt (B ω) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have habs :
        |Real.sqrt (A ω) - Real.sqrt (B ω)| *
            (Real.sqrt (A ω) + Real.sqrt (B ω)) =
          |A ω - B ω| := by
      have hpoint :
          (Real.sqrt (A ω) - Real.sqrt (B ω)) *
              (Real.sqrt (A ω) + Real.sqrt (B ω)) =
            A ω - B ω := by
        nlinarith [Real.sq_sqrt (hA ω), Real.sq_sqrt (hB ω)]
      rw [← abs_of_nonneg hp, ← abs_mul, hpoint]
    calc
      (Real.sqrt (w ω) * |Real.sqrt (A ω) - Real.sqrt (B ω)|) *
          (Real.sqrt (w ω) * (Real.sqrt (A ω) + Real.sqrt (B ω))) =
          (Real.sqrt (w ω)) ^ 2 *
            (|Real.sqrt (A ω) - Real.sqrt (B ω)| *
              (Real.sqrt (A ω) + Real.sqrt (B ω))) := by ring
      _ = w ω * |A ω - B ω| := by rw [hwsq, habs]
  have hleft :
      (∑ ω, (Real.sqrt (w ω) *
          |Real.sqrt (A ω) - Real.sqrt (B ω)|) ^ 2) =
        ∑ ω, w ω * (Real.sqrt (A ω) - Real.sqrt (B ω)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro ω hω
    rw [mul_pow, Real.sq_sqrt (hw ω), sq_abs]
  have hright :
      (∑ ω, (Real.sqrt (w ω) *
          (Real.sqrt (A ω) + Real.sqrt (B ω))) ^ 2) =
        ∑ ω, w ω * (Real.sqrt (A ω) + Real.sqrt (B ω)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro ω hω
    rw [mul_pow, Real.sq_sqrt (hw ω)]
  have hraw :
      (∑ ω, w ω * |A ω - B ω|) ≤
        Real.sqrt (∑ ω, w ω * (Real.sqrt (A ω) - Real.sqrt (B ω)) ^ 2) *
          Real.sqrt (∑ ω, w ω * (Real.sqrt (A ω) + Real.sqrt (B ω)) ^ 2) := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset Ω)
      (fun ω => Real.sqrt (w ω) * |Real.sqrt (A ω) - Real.sqrt (B ω)|)
      (fun ω => Real.sqrt (w ω) * (Real.sqrt (A ω) + Real.sqrt (B ω)))
    calc
      ∑ ω, w ω * |A ω - B ω| =
          ∑ ω, (Real.sqrt (w ω) * |Real.sqrt (A ω) - Real.sqrt (B ω)|) *
            (Real.sqrt (w ω) * (Real.sqrt (A ω) + Real.sqrt (B ω))) := by
              apply Finset.sum_congr rfl
              intro ω hω
              rw [hterm]
      _ ≤ Real.sqrt (∑ ω,
          (Real.sqrt (w ω) * |Real.sqrt (A ω) - Real.sqrt (B ω)|) ^ 2) *
          Real.sqrt (∑ ω,
            (Real.sqrt (w ω) * (Real.sqrt (A ω) + Real.sqrt (B ω))) ^ 2) := hcs
      _ = _ := by rw [hleft, hright]
  have hsqrt_product :
      Real.sqrt (2 * (M - S)) * Real.sqrt (2 * (M + S)) =
        2 * Real.sqrt ((M - S) * (M + S)) := by
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    have hsqrt2 : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt h2
    rw [Real.sqrt_mul h2, Real.sqrt_mul h2, Real.sqrt_mul hMsub]
    calc
      (Real.sqrt (2 : ℝ) * Real.sqrt (M - S)) *
          (Real.sqrt (2 : ℝ) * Real.sqrt (M + S)) =
          (Real.sqrt (2 : ℝ)) ^ 2 *
            (Real.sqrt (M - S) * Real.sqrt (M + S)) := by ring
      _ = _ := by rw [hsqrt2]
  have hD :
      (∑ ω, w ω * |A ω - B ω|) ≤
        2 * Real.sqrt ((M - S) * (M + S)) := by
    calc
      ∑ ω, w ω * |A ω - B ω| ≤
          Real.sqrt (2 * (M - S)) * Real.sqrt (2 * (M + S)) := by
            rw [← hdiff, ← hplus]
            exact hraw
      _ = _ := hsqrt_product
  have hmin_point (ω : Ω) :
      min (A ω) (B ω) = (A ω + B ω - |A ω - B ω|) / 2 := by
    rcases le_total (A ω) (B ω) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have hhalf :
      (∑ ω, w ω * (|A ω - B ω| / 2)) =
        (∑ ω, w ω * |A ω - B ω|) / 2 := by
    calc
      (∑ ω, w ω * (|A ω - B ω| / 2)) =
          ∑ ω, (w ω * |A ω - B ω|) / 2 := by
            apply Finset.sum_congr rfl
            intro ω hω
            ring
      _ = (∑ ω, w ω * |A ω - B ω|) / 2 := by
            simp_rw [div_eq_mul_inv]
            rw [Finset.sum_mul]
  have hmin :
      (∑ ω, w ω * min (A ω) (B ω)) =
        M - (∑ ω, w ω * |A ω - B ω|) / 2 := by
    calc
      (∑ ω, w ω * min (A ω) (B ω)) =
          ∑ ω, w ω * ((A ω + B ω - |A ω - B ω|) / 2) := by
            apply Finset.sum_congr rfl
            intro ω hω
            rw [hmin_point]
      _ = (∑ ω, w ω * ((A ω + B ω) / 2)) -
            ∑ ω, w ω * (|A ω - B ω| / 2) := by
            apply Eq.symm
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro ω hω
            ring
      _ = M - (∑ ω, w ω * |A ω - B ω|) / 2 := by
            rw [hhalf]
  have hbound :
      (∑ ω, w ω * min (A ω) (B ω)) ≥
        M - Real.sqrt ((M - S) * (M + S)) := by
    calc
      (∑ ω, w ω * min (A ω) (B ω)) =
          M - (∑ ω, w ω * |A ω - B ω|) / 2 := hmin
      _ ≥ M - (2 * Real.sqrt ((M - S) * (M + S))) / 2 := by
            nlinarith [hD]
      _ = M - Real.sqrt ((M - S) * (M + S)) := by ring
  have hρsq : 0 ≤ 1 - ρ ^ 2 := by
    nlinarith
  have hprod :
      (M - S) * (M + S) = M ^ 2 * (1 - ρ ^ 2) := by
    rw [hSρ]
    ring
  have hrootρ :
      Real.sqrt ((M - S) * (M + S)) =
        M * Real.sqrt (1 - ρ ^ 2) := by
    calc
      Real.sqrt ((M - S) * (M + S)) =
          Real.sqrt ((1 - ρ ^ 2) * M ^ 2) := by rw [hprod]; ring_nf
      _ = Real.sqrt (1 - ρ ^ 2) * Real.sqrt (M ^ 2) := by
            rw [Real.sqrt_mul hρsq]
      _ = M * Real.sqrt (1 - ρ ^ 2) := by
            rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hM]
            ring
  calc
    (∑ ω, w ω * min (A ω) (B ω)) ≥
        M - Real.sqrt ((M - S) * (M + S)) := hbound
    _ = (1 - Real.sqrt (1 - ρ ^ 2)) * M := by
      rw [hrootρ]
      ring
    _ = (1 - Real.sqrt (1 - ρ ^ 2)) *
        (∑ ω, w ω * ((A ω + B ω) / 2)) := by rfl

theorem dinurSteurer_phi_scale_le {lam x : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - Real.sqrt (1 - (lam * x) ^ 2) ≤
      lam * (1 - Real.sqrt (1 - x ^ 2)) := by
  have hx_sq_le : x ^ 2 ≤ (1 : ℝ) ^ 2 :=
    (sq_le_sq₀ hx0 (by norm_num)).mpr hx1
  have hx2 : 0 ≤ 1 - x ^ 2 := by
    nlinarith
  have hlamx0 : 0 ≤ lam * x := mul_nonneg hlam0 hx0
  have hlamx1 : lam * x ≤ 1 := by
    calc
      lam * x ≤ 1 * x := by gcongr
      _ ≤ 1 := by simpa using hx1
  have hlamx_sq_le : (lam * x) ^ 2 ≤ (1 : ℝ) ^ 2 :=
    (sq_le_sq₀ hlamx0 (by norm_num)).mpr hlamx1
  have hlamx2 : 0 ≤ 1 - (lam * x) ^ 2 := by
    nlinarith
  have hs : 0 ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_nonneg _
  have hs_sq : (Real.sqrt (1 - x ^ 2)) ^ 2 = 1 - x ^ 2 :=
    Real.sq_sqrt hx2
  have hs_le_one : Real.sqrt (1 - x ^ 2) ≤ 1 := by
    nlinarith [sq_nonneg x]
  have h1ml : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  have hright : 0 ≤ 1 - lam + lam * Real.sqrt (1 - x ^ 2) :=
    add_nonneg h1ml (mul_nonneg hlam0 hs)
  have hfactor :
      0 ≤ 2 * lam * (1 - lam) * (1 - Real.sqrt (1 - x ^ 2)) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hlam0) h1ml)
      (sub_nonneg.mpr hs_le_one)
  have hmul :
      lam ^ 2 * (Real.sqrt (1 - x ^ 2)) ^ 2 =
        lam ^ 2 * (1 - x ^ 2) :=
    congrArg (fun t => lam ^ 2 * t) hs_sq
  have hid :
      1 - (lam * x) ^ 2 -
          (1 - lam + lam * Real.sqrt (1 - x ^ 2)) ^ 2 =
        2 * lam * (1 - lam) * (1 - Real.sqrt (1 - x ^ 2)) := by
    nlinarith [hmul]
  have hsq :
      (1 - lam + lam * Real.sqrt (1 - x ^ 2)) ^ 2 ≤
        1 - (lam * x) ^ 2 := by
    nlinarith [hid, hfactor]
  have hleft : 0 ≤ Real.sqrt (1 - (lam * x) ^ 2) :=
    Real.sqrt_nonneg _
  have hroot :
      1 - lam + lam * Real.sqrt (1 - x ^ 2) ≤
        Real.sqrt (1 - (lam * x) ^ 2) := by
    apply (sq_le_sq₀ hright hleft).mp
    simpa [Real.sq_sqrt hlamx2] using hsq
  linarith

/-- Corollary 4.6 of Dinur–Steurer: the form of Lemma 4.5 with a `0/1` indicator `z`. If
`∑ w z √(AB) = ρ · ∑ w (A + B)/2` with `ρ ≥ 0`, then
`∑ w z min(A, B) ≥ (1 - √(1 - ρ²)) · ∑ w (A + B)/2`. -/
theorem dinurSteurer_corollary_4_6 {Ω : Type*} [Fintype Ω]
    (w A B z : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω)
    (hA : ∀ ω, 0 ≤ A ω)
    (hB : ∀ ω, 0 ≤ B ω)
    (hz01 : ∀ ω, z ω = 0 ∨ z ω = 1)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hgeom :
      (∑ ω, w ω * z ω * Real.sqrt (A ω * B ω)) =
        ρ * (∑ ω, w ω * ((A ω + B ω) / 2))) :
    ∑ ω, w ω * z ω * min (A ω) (B ω) ≥
      (1 - Real.sqrt (1 - ρ ^ 2)) *
        (∑ ω, w ω * ((A ω + B ω) / 2)) := by
  let M : ℝ := ∑ ω, w ω * ((A ω + B ω) / 2)
  let L : ℝ := ∑ ω, w ω * z ω * ((A ω + B ω) / 2)
  let S : ℝ := ∑ ω, w ω * z ω * Real.sqrt (A ω * B ω)
  let N : ℝ := ∑ ω, w ω * z ω * min (A ω) (B ω)
  change N ≥ (1 - Real.sqrt (1 - ρ ^ 2)) * M
  have hz0 (ω : Ω) : 0 ≤ z ω := by
    rcases hz01 ω with h | h <;> nlinarith
  have hz1 (ω : Ω) : z ω ≤ 1 := by
    rcases hz01 ω with h | h <;> nlinarith
  have hM : 0 ≤ M := by
    dsimp [M]
    apply Finset.sum_nonneg
    intro ω hω
    have hab : 0 ≤ A ω + B ω := add_nonneg (hA ω) (hB ω)
    exact mul_nonneg (hw ω) (div_nonneg hab (by norm_num))
  have hL : 0 ≤ L := by
    dsimp [L]
    apply Finset.sum_nonneg
    intro ω hω
    have hab : 0 ≤ A ω + B ω := add_nonneg (hA ω) (hB ω)
    exact mul_nonneg (mul_nonneg (hw ω) (hz0 ω))
      (div_nonneg hab (by norm_num))
  have hS : 0 ≤ S := by
    dsimp [S]
    apply Finset.sum_nonneg
    intro ω hω
    exact mul_nonneg (mul_nonneg (hw ω) (hz0 ω))
      (Real.sqrt_nonneg _)
  have hSρ : S = ρ * M := by
    simpa [S, M] using hgeom
  have hL_le_M : L ≤ M := by
    dsimp [L, M]
    apply Finset.sum_le_sum
    intro ω hω
    have havg : 0 ≤ (A ω + B ω) / 2 := by
      exact div_nonneg (add_nonneg (hA ω) (hB ω)) (by norm_num)
    have hwz_le : w ω * z ω ≤ w ω := by
      calc
        w ω * z ω ≤ w ω * 1 :=
          mul_le_mul_of_nonneg_left (hz1 ω) (hw ω)
        _ = w ω := by ring
    exact mul_le_mul_of_nonneg_right hwz_le havg
  have hsqrt_le_avg (ω : Ω) :
      Real.sqrt (A ω * B ω) ≤ (A ω + B ω) / 2 := by
    rw [Real.sqrt_mul (hA ω)]
    nlinarith [Real.sq_sqrt (hA ω), Real.sq_sqrt (hB ω),
      sq_nonneg (Real.sqrt (A ω) - Real.sqrt (B ω))]
  have hS_le_L : S ≤ L := by
    dsimp [S, L]
    apply Finset.sum_le_sum
    intro ω hω
    have hwz : 0 ≤ w ω * z ω := mul_nonneg (hw ω) (hz0 ω)
    exact mul_le_mul_of_nonneg_left (hsqrt_le_avg ω) hwz
  have hmin0 (ω : Ω) : 0 ≤ min (A ω) (B ω) := by
    rcases le_total (A ω) (B ω) with h | h
    · rw [min_eq_left h]
      exact hA ω
    · rw [min_eq_right h]
      exact hB ω
  have hN : 0 ≤ N := by
    dsimp [N]
    apply Finset.sum_nonneg
    intro ω hω
    exact mul_nonneg (mul_nonneg (hw ω) (hz0 ω)) (hmin0 ω)
  by_cases hM0 : M = 0
  · simpa [hM0] using hN
  by_cases hρ0' : ρ = 0
  · simpa [hρ0'] using hN
  have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
  have hρpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρ0')
  have hSpos : 0 < S := by
    rw [hSρ]
    exact mul_pos hρpos hMpos
  have hLpos : 0 < L := lt_of_lt_of_le hSpos hS_le_L
  let rho' : ℝ := S / L
  have hrho'0 : 0 ≤ rho' := by
    dsimp [rho']
    exact div_nonneg hS hLpos.le
  have hrho'1 : rho' ≤ 1 := by
    dsimp [rho']
    exact (div_le_one hLpos).2 hS_le_L
  have hgeom' :
      (∑ ω, (w ω * z ω) * Real.sqrt (A ω * B ω)) =
        rho' * (∑ ω, (w ω * z ω) * ((A ω + B ω) / 2)) := by
    calc
      (∑ ω, (w ω * z ω) * Real.sqrt (A ω * B ω)) = S := by rfl
      _ = rho' * L := by
        dsimp [rho']
        field_simp [ne_of_gt hLpos]
      _ = rho' * (∑ ω, (w ω * z ω) * ((A ω + B ω) / 2)) := by rfl
  have hfiber :
      N ≥ (1 - Real.sqrt (1 - rho' ^ 2)) * L := by
    have h := dinurSteurer_lemma_4_5
      (fun ω => w ω * z ω) A B
      (by intro ω; exact mul_nonneg (hw ω) (hz0 ω))
      hA hB hrho'0 hrho'1 hgeom'
    simpa [N, L, mul_assoc] using h
  let lam : ℝ := L / M
  have hlam0 : 0 ≤ lam := by
    dsimp [lam]
    exact div_nonneg hL hMpos.le
  have hlam1 : lam ≤ 1 := by
    dsimp [lam]
    exact (div_le_one hMpos).2 hL_le_M
  have hrelation : ρ = lam * rho' := by
    dsimp [lam, rho']
    rw [hSρ]
    field_simp [ne_of_gt hMpos, ne_of_gt hLpos]
  have hphi := dinurSteurer_phi_scale_le hlam0 hlam1 hrho'0 hrho'1
  have hphi' :
      1 - Real.sqrt (1 - ρ ^ 2) ≤
        lam * (1 - Real.sqrt (1 - rho' ^ 2)) := by
    rw [hrelation]
    exact hphi
  have hscale :
      (1 - Real.sqrt (1 - ρ ^ 2)) * M ≤
        (1 - Real.sqrt (1 - rho' ^ 2)) * L := by
    have hmul := mul_le_mul_of_nonneg_right hphi' hM
    calc
      (1 - Real.sqrt (1 - ρ ^ 2)) * M ≤
          (lam * (1 - Real.sqrt (1 - rho' ^ 2))) * M := hmul
      _ = (1 - Real.sqrt (1 - rho' ^ 2)) * L := by
        dsimp [lam]
        field_simp [ne_of_gt hMpos]
  calc
    N ≥ (1 - Real.sqrt (1 - rho' ^ 2)) * L := hfiber
    _ ≥ (1 - Real.sqrt (1 - ρ ^ 2)) * M := hscale

theorem dinurSteurer_threshold_overlap {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (∫ τ in (0 : ℝ)..1,
      (if τ ≤ u ^ 2 then (1 : ℝ) else 0) *
        (if τ ≤ v ^ 2 then (1 : ℝ) else 0)) =
      min (u ^ 2) (v ^ 2) := by
  have hu_sq : u ^ 2 ≤ (1 : ℝ) ^ 2 :=
    (sq_le_sq₀ hu0 (by norm_num)).mpr hu1
  have hv_sq : v ^ 2 ≤ (1 : ℝ) ^ 2 :=
    (sq_le_sq₀ hv0 (by norm_num)).mpr hv1
  have hmin0 : 0 ≤ min (u ^ 2) (v ^ 2) :=
    le_min (sq_nonneg u) (sq_nonneg v)
  have hmin1 : min (u ^ 2) (v ^ 2) ≤ 1 := by
    exact (min_le_left _ _).trans (by nlinarith)
  have hminmem : min (u ^ 2) (v ^ 2) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hmin0, hmin1⟩
  calc
    (∫ τ in (0 : ℝ)..1,
        (if τ ≤ u ^ 2 then (1 : ℝ) else 0) *
          (if τ ≤ v ^ 2 then (1 : ℝ) else 0)) =
        ∫ τ in (0 : ℝ)..1,
          (Set.Iic (min (u ^ 2) (v ^ 2))).indicator
            (fun _ => (1 : ℝ)) τ := by
              apply intervalIntegral.integral_congr
              intro τ hτ
              by_cases hu : τ ≤ u ^ 2 <;>
                by_cases hv : τ ≤ v ^ 2 <;>
                simp [Set.mem_Iic, hu, hv]
    _ = ∫ τ in (0 : ℝ)..min (u ^ 2) (v ^ 2), (1 : ℝ) := by
          exact intervalIntegral.integral_indicator hminmem
    _ = min (u ^ 2) (v ^ 2) := by
          rw [intervalIntegral.integral_const]
          norm_num

theorem dinurSteurer_threshold_overlap_strict {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (∫ τ in (0 : ℝ)..1,
      (if τ < u ^ 2 then (1 : ℝ) else 0) *
        (if τ < v ^ 2 then (1 : ℝ) else 0)) =
      min (u ^ 2) (v ^ 2) := by
  have hae :
      ∀ᵐ τ : ℝ ∂volume,
        τ ∈ Set.uIoc (0 : ℝ) 1 →
          (if τ < u ^ 2 then (1 : ℝ) else 0) *
              (if τ < v ^ 2 then (1 : ℝ) else 0) =
            (if τ ≤ u ^ 2 then (1 : ℝ) else 0) *
              (if τ ≤ v ^ 2 then (1 : ℝ) else 0) := by
    filter_upwards [MeasureTheory.Measure.ae_ne volume (u ^ 2),
      MeasureTheory.Measure.ae_ne volume (v ^ 2)] with τ hτu hτv
    intro hτ
    by_cases hltu : τ < u ^ 2
    · have hleu : τ ≤ u ^ 2 := hltu.le
      by_cases hltv : τ < v ^ 2
      · have hlev : τ ≤ v ^ 2 := hltv.le
        simp [hltu, hleu, hltv, hlev]
      · have hnotlev : ¬ τ ≤ v ^ 2 := by
          intro hle
          apply hτv
          exact le_antisymm hle (le_of_not_gt hltv)
        simp [hltu, hleu, hltv, hnotlev]
    · have hnotleu : ¬ τ ≤ u ^ 2 := by
        intro hle
        apply hτu
        exact le_antisymm hle (le_of_not_gt hltu)
      by_cases hltv : τ < v ^ 2
      · have hlev : τ ≤ v ^ 2 := hltv.le
        simp [hltu, hnotleu, hltv, hlev]
      · have hnotlev : ¬ τ ≤ v ^ 2 := by
          intro hle
          apply hτv
          exact le_antisymm hle (le_of_not_gt hltv)
        simp [hltu, hnotleu, hltv, hnotlev]
  rw [intervalIntegral.integral_congr_ae hae]
  exact dinurSteurer_threshold_overlap hu0 hu1 hv0 hv1

/-- The finite aggregate form of (4.2) in Dinur–Steurer: for `u, v` with values in `[0, 1]`,
integrating the product of the threshold indicators `[τ < u²] · [τ < v²]` over `τ ∈ [0, 1]` turns
any weighted double sum into the same sum of `min(u², v²)`. The weights `c` are arbitrary. -/
theorem dinurSteurer_threshold_overlap_weighted_sum
    {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (u : I → ℝ) (v : J → ℝ)
    (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1)
    (hv0 : ∀ j, 0 ≤ v j) (hv1 : ∀ j, v j ≤ 1) :
    (∑ i, ∑ j, c i j *
      (∫ τ in (0 : ℝ)..1,
        (if τ < (u i) ^ 2 then (1 : ℝ) else 0) *
          (if τ < (v j) ^ 2 then (1 : ℝ) else 0))) =
      ∑ i, ∑ j, c i j * min ((u i) ^ 2) ((v j) ^ 2) := by
  classical
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [dinurSteurer_threshold_overlap_strict (hu0 i) (hu1 i) (hv0 j) (hv1 j)]

/-- Threshold rounding of a fractional assignment `h` at level `τ`: the `0/1` assignment putting
weight `1` on `(y, b)` exactly when `τ < h y b²`. -/
def dinurSteurer_thresholdAssignment
    {Y B : Type*} (h : Y → B → ℝ) (τ : ℝ) : Y → B → ℝ :=
  fun y b => if τ < h y b ^ 2 then 1 else 0

/-- Threshold rounding at a level `τ ≥ 0` preserves determinism: if `h y` is supported on at most
one label for each `y`, so is its threshold rounding. -/
theorem dinurSteurer_thresholdAssignment_deterministic
    {Y B : Type*} [Fintype Y] [Fintype B]
    (h : Y → B → ℝ)
    (hdet : ∀ y b₁ b₂, h y b₁ ≠ 0 → h y b₂ ≠ 0 → b₁ = b₂)
    {τ : ℝ} (hτ0 : 0 ≤ τ) :
    ∀ y b₁ b₂,
      dinurSteurer_thresholdAssignment h τ y b₁ ≠ 0 →
        dinurSteurer_thresholdAssignment h τ y b₂ ≠ 0 → b₁ = b₂ := by
  intro y b₁ b₂ hb₁ hb₂
  have hτ₁ : τ < h y b₁ ^ 2 := by
    by_contra hnot
    simp [dinurSteurer_thresholdAssignment, hnot] at hb₁
  have hτ₂ : τ < h y b₂ ^ 2 := by
    by_contra hnot
    simp [dinurSteurer_thresholdAssignment, hnot] at hb₂
  have hne₁ : h y b₁ ≠ 0 := by
    intro hzero
    rw [hzero] at hτ₁
    exact (not_lt_of_ge hτ0) (by simpa using hτ₁)
  have hne₂ : h y b₂ ≠ 0 := by
    intro hzero
    rw [hzero] at hτ₂
    exact (not_lt_of_ge hτ0) (by simpa using hτ₂)
  exact hdet y b₁ b₂ hne₁ hne₂

theorem dinurSteurer_threshold_vertex_square_integral
    {Y B : Type*} [Fintype Y] [Fintype B]
    (h : Y → B → ℝ) (σ : Y → B)
    (h0 : ∀ y b, 0 ≤ h y b) (h1 : ∀ y b, h y b ≤ 1)
    (hsupp : ∀ y b, h y b ≠ 0 → b = σ y)
    (y : Y) :
    (∫ τ in (0 : ℝ)..1,
      (∑ b, dinurSteurer_thresholdAssignment h τ y b) ^ 2) =
      ∑ b, h y b ^ 2 := by
  classical
  have hpoint : ∀ (τ : ℝ), 0 ≤ τ →
      (∑ b, dinurSteurer_thresholdAssignment h τ y b) ^ 2 =
        dinurSteurer_thresholdAssignment h τ y (σ y) := by
    intro τ hτ0
    rw [Finset.sum_eq_single_of_mem (σ y) (by simp)]
    · by_cases ht : τ < h y (σ y) ^ 2 <;>
        simp [dinurSteurer_thresholdAssignment, ht]
    · intro b _hb hne
      have hz : h y b = 0 := by
        by_contra hnonzero
        exact hne (hsupp y b hnonzero)
      simp [dinurSteurer_thresholdAssignment, hz, hτ0]
  have hsingle :
      (∫ τ in (0 : ℝ)..1,
        dinurSteurer_thresholdAssignment h τ y (σ y)) =
        (h y (σ y)) ^ 2 := by
    calc
      (∫ τ in (0 : ℝ)..1,
        dinurSteurer_thresholdAssignment h τ y (σ y)) =
          ∫ τ in (0 : ℝ)..1,
            dinurSteurer_thresholdAssignment h τ y (σ y) *
              dinurSteurer_thresholdAssignment h τ y (σ y) := by
                apply intervalIntegral.integral_congr
                intro τ _hτ
                by_cases ht : τ < h y (σ y) ^ 2 <;>
                  simp [dinurSteurer_thresholdAssignment, ht]
      _ = (h y (σ y)) ^ 2 := by
            simpa [dinurSteurer_thresholdAssignment] using
              (dinurSteurer_threshold_overlap_strict
                (h0 y (σ y)) (h1 y (σ y))
                (h0 y (σ y)) (h1 y (σ y)))
  calc
    (∫ τ in (0 : ℝ)..1,
      (∑ b, dinurSteurer_thresholdAssignment h τ y b) ^ 2) =
        ∫ τ in (0 : ℝ)..1,
          dinurSteurer_thresholdAssignment h τ y (σ y) := by
            apply intervalIntegral.integral_congr
            intro τ hτ
            have hτ' : τ ∈ Set.Icc (0 : ℝ) 1 := by
              rw [← Set.uIcc_of_le (by norm_num)]
              exact hτ
            exact hpoint τ hτ'.1
    _ = (h y (σ y)) ^ 2 := hsingle
    _ = ∑ b, h y b ^ 2 := by
          symm
          apply Finset.sum_eq_single_of_mem (σ y) (by simp)
          intro b _hb hne
          have hz : h y b = 0 := by
            by_contra hnonzero
            exact hne (hsupp y b hnonzero)
          rw [hz]
          norm_num

/-- The squared norm of a fractional assignment `h` after the projection operator of `G`, in the
pair-expanded form: the average over `x` and two independent conditional Bob questions
`y₁, y₂` of `∑ b₁ b₂, h y₁ b₁ · h y₂ b₂ · [proj x y₁ b₁ = proj x y₂ b₂]`. -/
def dinurSteurer_fractionalCollisionSquareFor
    (G : ProjectionGame X Y A B) (h : Y → B → ℝ) : ℝ := by
  classical
  exact ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
    ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
      ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
        ∑ b₁, ∑ b₂, h y₁ b₁ * h y₂ b₂ *
          (if G.proj x y₁ b₁ = G.proj x y₂ b₂ then 1 else 0)

/-- The squared norm `∑ y, P(y) ∑ b, h y b²` of a fractional assignment, with `y` distributed by
the Bob marginal of `G`. -/
def dinurSteurer_fractionalNormSq
    (G : ProjectionGame X Y A B) (h : Y → B → ℝ) : ℝ := by
  classical
  exact ∑ y, ((G.q.map Prod.snd).p y : ℝ) * ∑ b, h y b ^ 2

theorem dinurSteurer_exists_consistent_assignment
    {Y B : Type*} [Fintype Y] [Fintype B] [Nonempty B]
    (h : Y → B → ℝ)
    (hdet : ∀ y b₁ b₂, h y b₁ ≠ 0 → h y b₂ ≠ 0 → b₁ = b₂) :
    ∃ σ : Y → B, ∀ y b, h y b ≠ 0 → b = σ y := by
  classical
  let σ : Y → B := fun y =>
    if hy : ∃ b, h y b ≠ 0 then Classical.choose hy else Classical.choice inferInstance
  refine ⟨σ, ?_⟩
  intro y b hb
  by_cases hy : ∃ b, h y b ≠ 0
  · simp only [σ, dite_eq_left hy]
    exact (hdet y (Classical.choose hy) b
      (Classical.choose_spec hy) hb).symm
  · exact False.elim (hy ⟨b, hb⟩)

theorem dinurSteurer_fractionalCollisionSquareFor_supported
    (G : ProjectionGame X Y A B) [DecidableEq A] (h : Y → B → ℝ)
    (σ : Y → B)
    (hsupp : ∀ y b, h y b ≠ 0 → b = σ y) :
    dinurSteurer_fractionalCollisionSquareFor G h =
      ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
            (h y₁ (σ y₁) * h y₂ (σ y₂) *
              (if G.proj x y₁ (σ y₁) = G.proj x y₂ (σ y₂) then 1 else 0)) := by
  classical
  let : DecidableEq A := Classical.decEq A
  have hcollapse : ∀ (x : X) (y₁ y₂ : Y),
      (∑ b₁, ∑ b₂, h y₁ b₁ * h y₂ b₂ *
        (if G.proj x y₁ b₁ = G.proj x y₂ b₂ then 1 else 0)) =
        h y₁ (σ y₁) * h y₂ (σ y₂) *
          (if G.proj x y₁ (σ y₁) = G.proj x y₂ (σ y₂) then 1 else 0) := by
    intro x y₁ y₂
    have hinner :
        (∑ b₂, h y₁ (σ y₁) * h y₂ b₂ *
          (if G.proj x y₁ (σ y₁) = G.proj x y₂ b₂ then 1 else 0)) =
          h y₁ (σ y₁) * h y₂ (σ y₂) *
            (if G.proj x y₁ (σ y₁) = G.proj x y₂ (σ y₂) then 1 else 0) := by
      apply Finset.sum_eq_single_of_mem (σ y₂) (by simp)
      intro b₂ _hb₂ hne₂
      have hz₂ : h y₂ b₂ = 0 := by
        by_contra hnonzero
        exact hne₂ (hsupp y₂ b₂ hnonzero)
      rw [hz₂]
      ring
    have houter :
        (∑ b₁, ∑ b₂, h y₁ b₁ * h y₂ b₂ *
          (if G.proj x y₁ b₁ = G.proj x y₂ b₂ then 1 else 0)) =
          (∑ b₂, h y₁ (σ y₁) * h y₂ b₂ *
            (if G.proj x y₁ (σ y₁) = G.proj x y₂ b₂ then 1 else 0)) := by
      apply Finset.sum_eq_single_of_mem (σ y₁) (by simp)
      intro b₁ _hb₁ hne₁
      have hz₁ : h y₁ b₁ = 0 := by
        by_contra hnonzero
        exact hne₁ (hsupp y₁ b₁ hnonzero)
      rw [hz₁]
      simp only [zero_mul, Finset.sum_const_zero]
    rw [houter, hinner]
  unfold dinurSteurer_fractionalCollisionSquareFor
  apply Finset.sum_congr rfl
  intro x _hx
  congr 1
  apply Finset.sum_congr rfl
  intro y₁ _hy₁
  congr 1
  apply Finset.sum_congr rfl
  intro y₂ _hy₂
  have hc := hcollapse x y₁ y₂
  by_cases heq : G.proj x y₁ (σ y₁) = G.proj x y₂ (σ y₂)
  · simpa only [ite_eq_left heq] using
      congrArg (fun t => ((G.q.condFst x).p y₂ : ℝ) * t) hc
  · simpa only [ite_eq_right heq] using
      congrArg (fun t => ((G.q.condFst x).p y₂ : ℝ) * t) hc

omit [Nonempty Y] in
theorem dinurSteurer_fractionalNormSq_supported
    (G : ProjectionGame X Y A B) (h : Y → B → ℝ)
    (σ : Y → B)
    (hsupp : ∀ y b, h y b ≠ 0 → b = σ y) :
    dinurSteurer_fractionalNormSq G h =
      ∑ y, ((G.q.map Prod.snd).p y : ℝ) * (h y (σ y)) ^ 2 := by
  classical
  unfold dinurSteurer_fractionalNormSq
  apply Finset.sum_congr rfl
  intro y _hy
  congr 1
  apply Finset.sum_eq_single_of_mem (σ y) (by simp)
  intro b _hb hne
  have hz : h y b = 0 := by
    by_contra hnonzero
    exact hne (hsupp y b hnonzero)
  rw [hz]
  norm_num

theorem dinurSteurer_condFst_weighted_eq_rightMarginal
    (G : ProjectionGame X Y A B) (F : Y → ℝ) :
    (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
      ∑ y, ((G.q.condFst x).p y : ℝ) * F y) =
      ∑ y, ((G.q.map Prod.snd).p y : ℝ) * F y := by
  classical
  have hpoint : ∀ y : Y,
      (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ((G.q.condFst x).p y : ℝ)) =
        ((G.q.map Prod.snd).p y : ℝ) := by
    intro y
    calc
      (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ((G.q.condFst x).p y : ℝ)) =
          ∑ x, ((G.q.p (x, y) : ℝ)) := by
            apply Finset.sum_congr rfl
            intro x _hx
            rw [Games.DinurSteurer.Tensor.condFst_weighted_apply]
      _ = ((G.q.map Prod.snd).p y : ℝ) := by
            rw [FDist.map_snd_apply]
            norm_num
  calc
    (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
      ∑ y, ((G.q.condFst x).p y : ℝ) * F y) =
        ∑ x, ∑ y,
          (((G.q.map Prod.fst).p x : ℝ) *
            ((G.q.condFst x).p y : ℝ)) * F y := by
          apply Finset.sum_congr rfl
          intro x _hx
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _hy
          ring
    _ = ∑ y, ∑ x,
          (((G.q.map Prod.fst).p x : ℝ) *
            ((G.q.condFst x).p y : ℝ)) * F y := by
          exact Finset.sum_comm
            (s := (Finset.univ : Finset X))
            (t := (Finset.univ : Finset Y))
            (f := fun x y =>
              (((G.q.map Prod.fst).p x : ℝ) *
                ((G.q.condFst x).p y : ℝ)) * F y)
    _ = ∑ y,
          (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ((G.q.condFst x).p y : ℝ)) * F y := by
          apply Finset.sum_congr rfl
          intro y _hy
          rw [Finset.sum_mul]
    _ = ∑ y, ((G.q.map Prod.snd).p y : ℝ) * F y := by
          apply Finset.sum_congr rfl
          intro y _hy
          rw [hpoint y]

theorem dinurSteurer_selectedArithmeticMean_eq_fractionalNormSq
    (G : ProjectionGame X Y A B) (h : Y → B → ℝ)
    (σ : Y → B)
    (hsupp : ∀ y b, h y b ≠ 0 → b = σ y) :
    (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
      ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
        ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
          (((h y₁ (σ y₁)) ^ 2 + (h y₂ (σ y₂)) ^ 2) / 2)) =
      dinurSteurer_fractionalNormSq G h := by
  classical
  let F : Y → ℝ := fun y => (h y (σ y)) ^ 2
  have pair_average :
      ∀ (μ : ℝ) (p q f g : Y → ℝ),
        μ * ∑ y₁, p y₁ * ∑ y₂, q y₂ * ((f y₁ + g y₂) / 2) =
          (μ * ∑ y₁, p y₁ * ∑ y₂, q y₂ * f y₁ +
            μ * ∑ y₁, p y₁ * ∑ y₂, q y₂ * g y₂) / 2 := by
    intro μ p q f g
    have hinner : ∀ y₁ : Y,
        (∑ y₂, q y₂ * ((f y₁ + g y₂) / 2)) =
          ((∑ y₂, q y₂ * f y₁) + (∑ y₂, q y₂ * g y₂)) / 2 := by
      intro y₁
      calc
        (∑ y₂, q y₂ * ((f y₁ + g y₂) / 2)) =
            ∑ y₂, ((q y₂ * f y₁ + q y₂ * g y₂) / 2) := by
              apply Finset.sum_congr rfl
              intro y₂ _hy₂
              ring
        _ = (∑ y₂, (q y₂ * f y₁ + q y₂ * g y₂)) / 2 := by
              simp only [div_eq_mul_inv]
              rw [← Finset.sum_mul]
        _ = ((∑ y₂, q y₂ * f y₁) + (∑ y₂, q y₂ * g y₂)) / 2 := by
              rw [Finset.sum_add_distrib]
    have houter :
        (∑ y₁, p y₁ *
          (((∑ y₂, q y₂ * f y₁) + (∑ y₂, q y₂ * g y₂)) / 2)) =
        ((∑ y₁, p y₁ * ∑ y₂, q y₂ * f y₁) +
          (∑ y₁, p y₁ * ∑ y₂, q y₂ * g y₂)) / 2 := by
      calc
        (∑ y₁, p y₁ *
          (((∑ y₂, q y₂ * f y₁) + (∑ y₂, q y₂ * g y₂)) / 2)) =
            ∑ y₁, ((p y₁ * ∑ y₂, q y₂ * f y₁ +
              p y₁ * ∑ y₂, q y₂ * g y₂) / 2) := by
                apply Finset.sum_congr rfl
                intro y₁ _hy₁
                ring
        _ = (∑ y₁, (p y₁ * ∑ y₂, q y₂ * f y₁ +
              p y₁ * ∑ y₂, q y₂ * g y₂)) / 2 := by
                simp only [div_eq_mul_inv]
                rw [← Finset.sum_mul]
        _ = ((∑ y₁, p y₁ * ∑ y₂, q y₂ * f y₁) +
              (∑ y₁, p y₁ * ∑ y₂, q y₂ * g y₂)) / 2 := by
                rw [Finset.sum_add_distrib]
    calc
      μ * ∑ y₁, p y₁ * ∑ y₂, q y₂ * ((f y₁ + g y₂) / 2) =
          μ * ∑ y₁, p y₁ *
            (((∑ y₂, q y₂ * f y₁) + (∑ y₂, q y₂ * g y₂)) / 2) := by
              congr 1
              apply Finset.sum_congr rfl
              intro y₁ _hy₁
              rw [hinner y₁]
      _ = μ * (((∑ y₁, p y₁ * ∑ y₂, q y₂ * f y₁) +
            (∑ y₁, p y₁ * ∑ y₂, q y₂ * g y₂)) / 2) := by
              rw [houter]
      _ = (μ * ∑ y₁, p y₁ * ∑ y₂, q y₂ * f y₁ +
            μ * ∑ y₁, p y₁ * ∑ y₂, q y₂ * g y₂) / 2 := by
              ring
  have sum_average :
      ∀ (a b : X → ℝ),
        (∑ x, (a x + b x) / 2) =
          ((∑ x, a x) + (∑ x, b x)) / 2 := by
    intro a b
    calc
      (∑ x, (a x + b x) / 2) =
          ∑ x, ((a x + b x) / 2) := rfl
      _ = (∑ x, (a x + b x)) / 2 := by
            simp only [div_eq_mul_inv]
            rw [← Finset.sum_mul]
      _ = ((∑ x, a x) + (∑ x, b x)) / 2 := by
            rw [Finset.sum_add_distrib]
  have hcond_one : ∀ x : X, ∑ y, ((G.q.condFst x).p y : ℝ) = 1 := by
    intro x
    exact_mod_cast (G.q.condFst x).mass_one
  have hfirst :
      (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * F y₁) =
      ∑ y, ((G.q.map Prod.snd).p y : ℝ) * F y := by
    have hcollapse : ∀ (x : X) (y₁ : Y),
        (∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * F y₁) = F y₁ := by
      intro x y₁
      calc
        (∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * F y₁) =
            (∑ y₂, ((G.q.condFst x).p y₂ : ℝ)) * F y₁ := by
              rw [Finset.sum_mul]
        _ = F y₁ := by rw [hcond_one x]; ring
    calc
      (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * F y₁) =
          ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) * F y₁ := by
              apply Finset.sum_congr rfl
              intro x _hx
              congr 1
              apply Finset.sum_congr rfl
              intro y₁ _hy₁
              rw [hcollapse x y₁]
      _ = ∑ y, ((G.q.map Prod.snd).p y : ℝ) * F y :=
        dinurSteurer_condFst_weighted_eq_rightMarginal G F
  have hsecond :
      (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * F y₂) =
      ∑ y, ((G.q.map Prod.snd).p y : ℝ) * F y := by
    have hcollapse : ∀ (x : X),
        (∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * F y₂) =
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * F y₂ := by
      intro x
      calc
        (∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * F y₂) =
            (∑ y₁, ((G.q.condFst x).p y₁ : ℝ)) *
              (∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * F y₂) := by
                rw [Finset.sum_mul]
        _ = ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * F y₂ := by
              rw [hcond_one x]
              ring
    calc
      (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * F y₂) =
          ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            (∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * F y₂) := by
              apply Finset.sum_congr rfl
              intro x _hx
              rw [hcollapse]
      _ = ∑ y, ((G.q.map Prod.snd).p y : ℝ) * F y := by
              apply dinurSteurer_condFst_weighted_eq_rightMarginal
  calc
    (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
      ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
        ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
          (((h y₁ (σ y₁)) ^ 2 + (h y₂ (σ y₂)) ^ 2) / 2)) =
        ∑ x, (((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * F y₁ +
          ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * F y₂) / 2 := by
              apply Finset.sum_congr rfl
              intro x _hx
              simpa only [F] using
                pair_average ((G.q.map Prod.fst).p x : ℝ)
                  (fun y => (G.q.condFst x).p y)
                  (fun y => (G.q.condFst x).p y) F F
    _ = ((∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * F y₁) +
        (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * F y₂)) / 2 := by
              apply sum_average
    _ = ((∑ y, ((G.q.map Prod.snd).p y : ℝ) * F y) +
        (∑ y, ((G.q.map Prod.snd).p y : ℝ) * F y)) / 2 := by
              rw [hfirst, hsecond]
    _ = dinurSteurer_fractionalNormSq G h := by
              rw [dinurSteurer_fractionalNormSq_supported G h σ hsupp]
              dsimp [F]
              ring

theorem dinurSteurer_minCollisionAggregate_supported
    (G : ProjectionGame X Y A B) [DecidableEq A] (h : Y → B → ℝ)
    (σ : Y → B)
    (hsupp : ∀ y b, h y b ≠ 0 → b = σ y) :
    (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
      ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
        ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
          ∑ b₁, ∑ b₂,
            (if G.proj x y₁ b₁ = G.proj x y₂ b₂ then 1 else 0) *
              min ((h y₁ b₁) ^ 2) ((h y₂ b₂) ^ 2)) =
      ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
            ((if G.proj x y₁ (σ y₁) = G.proj x y₂ (σ y₂) then 1 else 0) *
              min ((h y₁ (σ y₁)) ^ 2) ((h y₂ (σ y₂)) ^ 2)) := by
  classical
  have hcollapse : ∀ (x : X) (y₁ y₂ : Y),
      (∑ b₁, ∑ b₂,
        (if G.proj x y₁ b₁ = G.proj x y₂ b₂ then 1 else 0) *
          min ((h y₁ b₁) ^ 2) ((h y₂ b₂) ^ 2)) =
        (if G.proj x y₁ (σ y₁) = G.proj x y₂ (σ y₂) then 1 else 0) *
          min ((h y₁ (σ y₁)) ^ 2) ((h y₂ (σ y₂)) ^ 2) := by
    intro x y₁ y₂
    have hinner :
        (∑ b₂,
          (if G.proj x y₁ (σ y₁) = G.proj x y₂ b₂ then 1 else 0) *
            min ((h y₁ (σ y₁)) ^ 2) ((h y₂ b₂) ^ 2)) =
          (if G.proj x y₁ (σ y₁) = G.proj x y₂ (σ y₂) then 1 else 0) *
            min ((h y₁ (σ y₁)) ^ 2) ((h y₂ (σ y₂)) ^ 2) := by
      apply Finset.sum_eq_single_of_mem (σ y₂) (by simp)
      intro b₂ _hb₂ hne₂
      have hz₂ : h y₂ b₂ = 0 := by
        by_contra hnonzero
        exact hne₂ (hsupp y₂ b₂ hnonzero)
      rw [hz₂]
      have hmin : min ((h y₁ (σ y₁)) ^ 2) (0 : ℝ) = 0 :=
        min_eq_right (sq_nonneg (h y₁ (σ y₁)))
      simp [hmin]
    have houter :
        (∑ b₁, ∑ b₂,
          (if G.proj x y₁ b₁ = G.proj x y₂ b₂ then 1 else 0) *
            min ((h y₁ b₁) ^ 2) ((h y₂ b₂) ^ 2)) =
          (∑ b₂,
            (if G.proj x y₁ (σ y₁) = G.proj x y₂ b₂ then 1 else 0) *
              min ((h y₁ (σ y₁)) ^ 2) ((h y₂ b₂) ^ 2)) := by
      apply Finset.sum_eq_single_of_mem (σ y₁) (by simp)
      intro b₁ _hb₁ hne₁
      have hz₁ : h y₁ b₁ = 0 := by
        by_contra hnonzero
        exact hne₁ (hsupp y₁ b₁ hnonzero)
      rw [hz₁]
      have hmin : ∀ b₂ : B, min (0 : ℝ) ((h y₂ b₂) ^ 2) = 0 := by
        intro b₂
        exact min_eq_left (sq_nonneg (h y₂ b₂))
      simp [hmin]
    rw [houter, hinner]
  apply Finset.sum_congr rfl
  intro x _hx
  congr 1
  apply Finset.sum_congr rfl
  intro y₁ _hy₁
  congr 1
  apply Finset.sum_congr rfl
  intro y₂ _hy₂
  exact congrArg (fun t => ((G.q.condFst x).p y₂ : ℝ) * t)
    (hcollapse x y₁ y₂)

theorem dinurSteurer_minCollisionAggregate_ge
    (G : ProjectionGame X Y A B) [DecidableEq A] (h : Y → B → ℝ)
    (σ : Y → B)
    (h0 : ∀ y b, 0 ≤ h y b)
    (hsupp : ∀ y b, h y b ≠ 0 → b = σ y)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hgeom : dinurSteurer_fractionalCollisionSquareFor G h =
      ρ * dinurSteurer_fractionalNormSq G h) :
    (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
      ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
        ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
          ∑ b₁, ∑ b₂,
            (if G.proj x y₁ b₁ = G.proj x y₂ b₂ then 1 else 0) *
              min ((h y₁ b₁) ^ 2) ((h y₂ b₂) ^ 2)) ≥
      (1 - Real.sqrt (1 - ρ ^ 2)) * dinurSteurer_fractionalNormSq G h := by
  classical
  let w0 : X × Y × Y → ℝ := fun ω =>
    ((G.q.map Prod.fst).p ω.1 : ℝ) *
      ((G.q.condFst ω.1).p ω.2.1 : ℝ) *
        ((G.q.condFst ω.1).p ω.2.2 : ℝ)
  let a0 : X × Y × Y → ℝ := fun ω =>
    (h ω.2.1 (σ ω.2.1)) ^ 2
  let b0 : X × Y × Y → ℝ := fun ω =>
    (h ω.2.2 (σ ω.2.2)) ^ 2
  let z0 : X × Y × Y → ℝ := fun ω =>
    if G.proj ω.1 ω.2.1 (σ ω.2.1) =
        G.proj ω.1 ω.2.2 (σ ω.2.2) then 1 else 0
  have hw : ∀ ω, 0 ≤ w0 ω := by
    intro ω
    dsimp [w0]
    positivity
  have ha : ∀ ω, 0 ≤ a0 ω := by
    intro ω
    dsimp [a0]
    exact sq_nonneg _
  have hb : ∀ ω, 0 ≤ b0 ω := by
    intro ω
    dsimp [b0]
    exact sq_nonneg _
  have hz : ∀ ω, z0 ω = 0 ∨ z0 ω = 1 := by
    intro ω
    by_cases heq : G.proj ω.1 ω.2.1 (σ ω.2.1) =
        G.proj ω.1 ω.2.2 (σ ω.2.2)
    · simp [z0, heq]
    · simp [z0, heq]
  have hleft :
      (∑ ω, w0 ω * z0 ω * Real.sqrt (a0 ω * b0 ω)) =
        dinurSteurer_fractionalCollisionSquareFor G h := by
    dsimp [w0, z0, a0, b0]
    have hsqrt : ∀ (y₁ y₂ : Y),
        Real.sqrt ((h y₁ (σ y₁)) ^ 2 * (h y₂ (σ y₂)) ^ 2) =
          h y₁ (σ y₁) * h y₂ (σ y₂) := by
      intro y₁ y₂
      rw [Real.sqrt_mul (sq_nonneg (h y₁ (σ y₁))),
        Real.sqrt_sq (h0 y₁ (σ y₁)), Real.sqrt_sq (h0 y₂ (σ y₂))]
    simp_rw [Fintype.sum_prod_type]
    rw [dinurSteurer_fractionalCollisionSquareFor_supported G h σ hsupp]
    simp_rw [hsqrt]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _hx
    apply Finset.sum_congr rfl
    intro y₁ _hy₁
    apply Finset.sum_congr rfl
    intro y₂ _hy₂
    ring
  have hright :
      (∑ ω, w0 ω * ((a0 ω + b0 ω) / 2)) =
        dinurSteurer_fractionalNormSq G h := by
    dsimp [w0, a0, b0]
    simp_rw [Fintype.sum_prod_type]
    simpa only [Finset.mul_sum, mul_assoc] using
      (dinurSteurer_selectedArithmeticMean_eq_fractionalNormSq G h σ hsupp)
  have hcor_geom :
      (∑ ω, w0 ω * z0 ω * Real.sqrt (a0 ω * b0 ω)) =
        ρ * (∑ ω, w0 ω * ((a0 ω + b0 ω) / 2)) := by
    calc
      (∑ ω, w0 ω * z0 ω * Real.sqrt (a0 ω * b0 ω)) =
          dinurSteurer_fractionalCollisionSquareFor G h := hleft
      _ = ρ * dinurSteurer_fractionalNormSq G h := hgeom
      _ = ρ * (∑ ω, w0 ω * ((a0 ω + b0 ω) / 2)) := by
        rw [hright]
  have hcor := dinurSteurer_corollary_4_6 w0 a0 b0 z0 hw ha hb hz hρ0 hcor_geom
  have hright_min :
      (∑ ω, w0 ω * z0 ω * min (a0 ω) (b0 ω)) =
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              ((if G.proj x y₁ (σ y₁) = G.proj x y₂ (σ y₂) then 1 else 0) *
                min ((h y₁ (σ y₁)) ^ 2) ((h y₂ (σ y₂)) ^ 2)) := by
    dsimp [w0, z0, a0, b0]
    simp_rw [Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _hx
    apply Finset.sum_congr rfl
    intro y₁ _hy₁
    apply Finset.sum_congr rfl
    intro y₂ _hy₂
    ring
  calc
    (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
      ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
        ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
          ∑ b₁, ∑ b₂,
            (if G.proj x y₁ b₁ = G.proj x y₂ b₂ then 1 else 0) *
              min ((h y₁ b₁) ^ 2) ((h y₂ b₂) ^ 2)) =
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              ((if G.proj x y₁ (σ y₁) = G.proj x y₂ (σ y₂) then 1 else 0) *
                min ((h y₁ (σ y₁)) ^ 2) ((h y₂ (σ y₂)) ^ 2)) :=
      dinurSteurer_minCollisionAggregate_supported G h σ hsupp
    _ = ∑ ω, w0 ω * z0 ω * min (a0 ω) (b0 ω) := by
      symm
      exact hright_min
    _ ≥ (1 - Real.sqrt (1 - ρ ^ 2)) *
        (∑ ω, w0 ω * ((a0 ω + b0 ω) / 2)) := hcor
    _ = (1 - Real.sqrt (1 - ρ ^ 2)) *
        dinurSteurer_fractionalNormSq G h := by
      rw [hright]

theorem dinurSteurer_threshold_weighted_integral
    {I : Type*} [Fintype I]
    (c u v : I → ℝ) :
    (∫ τ in (0 : ℝ)..1,
      ∑ i, c i *
        ((if τ < (u i) ^ 2 then (1 : ℝ) else 0) *
          (if τ < (v i) ^ 2 then (1 : ℝ) else 0))) =
      ∑ i, c i *
        (∫ τ in (0 : ℝ)..1,
          (if τ < (u i) ^ 2 then (1 : ℝ) else 0) *
            (if τ < (v i) ^ 2 then (1 : ℝ) else 0)) := by
  classical
  have hproduct : ∀ i : I,
      IntervalIntegrable
        (fun τ : ℝ =>
          (if τ < (u i) ^ 2 then (1 : ℝ) else 0) *
            (if τ < (v i) ^ 2 then (1 : ℝ) else 0))
        volume 0 1 := by
    intro i
    rw [intervalIntegrable_iff]
    have hconst :
        IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.uIoc (0 : ℝ) 1) volume := by
      exact (intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1).def'
    let s : Set ℝ := Set.Iio ((u i) ^ 2) ∩ Set.Iio ((v i) ^ 2)
    have hs : MeasurableSet s := by
      dsimp [s]
      exact measurableSet_Iio.inter measurableSet_Iio
    have hind : IntegrableOn (s.indicator (fun _ : ℝ => (1 : ℝ)))
        (Set.uIoc (0 : ℝ) 1) volume :=
      hconst.indicator hs
    have heq :
        s.indicator (fun _ : ℝ => (1 : ℝ)) =
          (fun τ : ℝ =>
            (if τ < (u i) ^ 2 then (1 : ℝ) else 0) *
              (if τ < (v i) ^ 2 then (1 : ℝ) else 0)) := by
      funext τ
      by_cases hτu : τ < (u i) ^ 2 <;>
        by_cases hτv : τ < (v i) ^ 2 <;>
        simp [s, Set.indicator, hτu, hτv]
    rw [← heq]
    exact hind
  rw [intervalIntegral.integral_finsetSum
    (fun i _ => (hproduct i).const_mul (c i))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_const_mul]

theorem dinurSteurer_threshold_collisionAggregate_eq_min
    (G : ProjectionGame X Y A B) [DecidableEq A] (h : Y → B → ℝ)
    (h0 : ∀ y b, 0 ≤ h y b) (h1 : ∀ y b, h y b ≤ 1) :
    (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
      ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
        ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
          ∑ b₁, ∑ b₂,
              (if G.proj x y₁ b₁ = G.proj x y₂ b₂ then (1 : ℝ) else 0) *
                (∫ τ in (0 : ℝ)..1,
                  dinurSteurer_thresholdAssignment h τ y₁ b₁ *
                    dinurSteurer_thresholdAssignment h τ y₂ b₂)) =
      ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
            ∑ b₁, ∑ b₂,
                (if G.proj x y₁ b₁ = G.proj x y₂ b₂ then (1 : ℝ) else 0) *
                  min ((h y₁ b₁) ^ 2) ((h y₂ b₂) ^ 2) := by
  classical
  have hpoint : ∀ (y₁ : Y) (b₁ : B) (y₂ : Y) (b₂ : B),
      (∫ τ in (0 : ℝ)..1,
        dinurSteurer_thresholdAssignment h τ y₁ b₁ *
          dinurSteurer_thresholdAssignment h τ y₂ b₂) =
        min ((h y₁ b₁) ^ 2) ((h y₂ b₂) ^ 2) := by
    intro y₁ b₁ y₂ b₂
    exact dinurSteurer_threshold_overlap_strict
      (h0 y₁ b₁) (h1 y₁ b₁) (h0 y₂ b₂) (h1 y₂ b₂)
  simp_rw [hpoint]

theorem dinurSteurer_threshold_collisionSquare_integral_eq_min
    (G : ProjectionGame X Y A B) [DecidableEq A] (h : Y → B → ℝ)
    (h0 : ∀ y b, 0 ≤ h y b) (h1 : ∀ y b, h y b ≤ 1) :
    (∫ τ in (0 : ℝ)..1,
      dinurSteurer_fractionalCollisionSquareFor G
        (dinurSteurer_thresholdAssignment h τ)) =
      ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
            ∑ b₁, ∑ b₂,
              (if G.proj x y₁ b₁ = G.proj x y₂ b₂ then (1 : ℝ) else 0) *
                min ((h y₁ b₁) ^ 2) ((h y₂ b₂) ^ 2) := by
  classical
  let I := (((X × Y) × Y) × B) × B
  let c : I → ℝ := fun ω =>
    ((G.q.map Prod.fst).p ω.1.1.1.1 : ℝ) *
      ((G.q.condFst ω.1.1.1.1).p ω.1.1.1.2 : ℝ) *
        ((G.q.condFst ω.1.1.1.1).p ω.1.1.2 : ℝ) *
          (if G.proj ω.1.1.1.1 ω.1.1.1.2 ω.1.2 =
              G.proj ω.1.1.1.1 ω.1.1.2 ω.2 then (1 : ℝ) else 0)
  let u : I → ℝ := fun ω => h ω.1.1.1.2 ω.1.2
  let v : I → ℝ := fun ω => h ω.1.1.2 ω.2
  have hu0 : ∀ ω, 0 ≤ u ω := by
    intro ω
    exact h0 ω.1.1.1.2 ω.1.2
  have hu1 : ∀ ω, u ω ≤ 1 := by
    intro ω
    exact h1 ω.1.1.1.2 ω.1.2
  have hv0 : ∀ ω, 0 ≤ v ω := by
    intro ω
    exact h0 ω.1.1.2 ω.2
  have hv1 : ∀ ω, v ω ≤ 1 := by
    intro ω
    exact h1 ω.1.1.2 ω.2
  have hflatten (f : X → Y → Y → B → B → ℝ) :
      (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
            ∑ b₁, ∑ b₂, f x y₁ y₂ b₁ b₂) =
        ∑ ω : (((X × Y) × Y) × B) × B,
          ((G.q.map Prod.fst).p ω.1.1.1.1 : ℝ) *
            ((G.q.condFst ω.1.1.1.1).p ω.1.1.1.2 : ℝ) *
              ((G.q.condFst ω.1.1.1.1).p ω.1.1.2 : ℝ) *
                f ω.1.1.1.1 ω.1.1.1.2 ω.1.1.2 ω.1.2 ω.2 := by
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
      ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    apply Finset.sum_congr rfl
    intro ω hω
    ring
  have hsource :
      (∫ τ in (0 : ℝ)..1,
        dinurSteurer_fractionalCollisionSquareFor G
          (dinurSteurer_thresholdAssignment h τ)) =
        ∫ τ in (0 : ℝ)..1,
          ∑ ω : I, c ω *
            ((if τ < (u ω) ^ 2 then (1 : ℝ) else 0) *
              (if τ < (v ω) ^ 2 then (1 : ℝ) else 0)) := by
    apply intervalIntegral.integral_congr
    intro τ hτ
    change
      dinurSteurer_fractionalCollisionSquareFor G
          (dinurSteurer_thresholdAssignment h τ) =
        ∑ ω : I, c ω *
          ((if τ < (u ω) ^ 2 then (1 : ℝ) else 0) *
            (if τ < (v ω) ^ 2 then (1 : ℝ) else 0))
    unfold dinurSteurer_fractionalCollisionSquareFor
    rw [hflatten]
    apply Finset.sum_congr rfl
    intro ω hω
    dsimp [c, u, v]
    by_cases heq :
        G.proj ω.1.1.1.1 ω.1.1.1.2 ω.1.2 =
          G.proj ω.1.1.1.1 ω.1.1.2 ω.2
    · simp [dinurSteurer_thresholdAssignment, heq]
    · simp [dinurSteurer_thresholdAssignment, heq]
  have haggregate :
      (∑ ω : I, c ω *
        (∫ τ in (0 : ℝ)..1,
          (if τ < (u ω) ^ 2 then (1 : ℝ) else 0) *
            (if τ < (v ω) ^ 2 then (1 : ℝ) else 0))) =
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              ∑ b₁, ∑ b₂,
                (if G.proj x y₁ b₁ = G.proj x y₂ b₂ then (1 : ℝ) else 0) *
                  (∫ τ in (0 : ℝ)..1,
                    dinurSteurer_thresholdAssignment h τ y₁ b₁ *
                      dinurSteurer_thresholdAssignment h τ y₂ b₂) := by
    symm
    calc
      _ = ∑ ω : I,
          ((G.q.map Prod.fst).p ω.1.1.1.1 : ℝ) *
            ((G.q.condFst ω.1.1.1.1).p ω.1.1.1.2 : ℝ) *
              ((G.q.condFst ω.1.1.1.1).p ω.1.1.2 : ℝ) *
                ((if G.proj ω.1.1.1.1 ω.1.1.1.2 ω.1.2 =
                    G.proj ω.1.1.1.1 ω.1.1.2 ω.2 then (1 : ℝ) else 0) *
                  (∫ τ in (0 : ℝ)..1,
                    dinurSteurer_thresholdAssignment h
                      τ ω.1.1.1.2 ω.1.2 *
                    dinurSteurer_thresholdAssignment h
                      τ ω.1.1.2 ω.2)) :=
        hflatten (fun x y₁ y₂ b₁ b₂ =>
          (if G.proj x y₁ b₁ = G.proj x y₂ b₂ then (1 : ℝ) else 0) *
            (∫ τ in (0 : ℝ)..1,
              dinurSteurer_thresholdAssignment h τ y₁ b₁ *
                dinurSteurer_thresholdAssignment h τ y₂ b₂))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro ω hω
        dsimp [c, u, v]
        simp [dinurSteurer_thresholdAssignment]
  calc
    (∫ τ in (0 : ℝ)..1,
      dinurSteurer_fractionalCollisionSquareFor G
        (dinurSteurer_thresholdAssignment h τ)) =
        ∫ τ in (0 : ℝ)..1,
          ∑ ω : I, c ω *
            ((if τ < (u ω) ^ 2 then (1 : ℝ) else 0) *
              (if τ < (v ω) ^ 2 then (1 : ℝ) else 0)) := hsource
    _ = ∑ ω : I, c ω *
        (∫ τ in (0 : ℝ)..1,
          (if τ < (u ω) ^ 2 then (1 : ℝ) else 0) *
            (if τ < (v ω) ^ 2 then (1 : ℝ) else 0)) :=
      dinurSteurer_threshold_weighted_integral c u v
    _ = ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              ∑ b₁, ∑ b₂,
                (if G.proj x y₁ b₁ = G.proj x y₂ b₂ then (1 : ℝ) else 0) *
                  (∫ τ in (0 : ℝ)..1,
                    dinurSteurer_thresholdAssignment h τ y₁ b₁ *
                      dinurSteurer_thresholdAssignment h τ y₂ b₂) := haggregate
    _ = ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              ∑ b₁, ∑ b₂,
                (if G.proj x y₁ b₁ = G.proj x y₂ b₂ then (1 : ℝ) else 0) *
                  min ((h y₁ b₁) ^ 2) ((h y₂ b₂) ^ 2) :=
      dinurSteurer_threshold_collisionAggregate_eq_min G h h0 h1

/-- The threshold-rounding step of Lemma 4.3 of Dinur–Steurer, for a deterministic fractional
assignment `h` with values in `[0, 1]` (each `h y` supported on at most one label). Rounding at a
uniform threshold `τ ∈ [0, 1]` preserves the squared norm at each `y` in expectation, and if the
projected squared norm equals `ρ` times the squared norm (`ρ ≥ 0`), then the expected projected
squared norm of the rounded assignment is at least `(1 - √(1 - ρ²))` times the squared norm
of `h`. -/
theorem dinurSteurer_lemma_4_3
    (G : ProjectionGame X Y A B) [DecidableEq A] [Nonempty B]
    (h : Y → B → ℝ)
    (h0 : ∀ y b, 0 ≤ h y b) (h1 : ∀ y b, h y b ≤ 1)
    (hdet : ∀ y b₁ b₂, h y b₁ ≠ 0 → h y b₂ ≠ 0 → b₁ = b₂)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hgeom : dinurSteurer_fractionalCollisionSquareFor G h =
      ρ * dinurSteurer_fractionalNormSq G h) :
    (∀ y,
      (∫ τ in (0 : ℝ)..1,
        (∑ b, dinurSteurer_thresholdAssignment h τ y b) ^ 2) =
        ∑ b, h y b ^ 2) ∧
      (∫ τ in (0 : ℝ)..1,
        dinurSteurer_fractionalCollisionSquareFor G
          (dinurSteurer_thresholdAssignment h τ)) ≥
        (1 - Real.sqrt (1 - ρ ^ 2)) *
          dinurSteurer_fractionalNormSq G h := by
  classical
  obtain ⟨σ, hsupp⟩ :=
    dinurSteurer_exists_consistent_assignment h hdet
  constructor
  · intro y
    exact dinurSteurer_threshold_vertex_square_integral h σ h0 h1 hsupp y
  · calc
      (∫ τ in (0 : ℝ)..1,
        dinurSteurer_fractionalCollisionSquareFor G
          (dinurSteurer_thresholdAssignment h τ)) =
          ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
                ∑ b₁, ∑ b₂,
                  (if G.proj x y₁ b₁ = G.proj x y₂ b₂ then (1 : ℝ) else 0) *
                    min ((h y₁ b₁) ^ 2) ((h y₂ b₂) ^ 2) :=
        dinurSteurer_threshold_collisionSquare_integral_eq_min G h h0 h1
      _ ≥ (1 - Real.sqrt (1 - ρ ^ 2)) *
          dinurSteurer_fractionalNormSq G h :=
        dinurSteurer_minCollisionAggregate_ge G h σ h0 hsupp hρ0 hgeom

section ProjectedEnvironment

variable {X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁]
variable [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂]
variable [Nonempty X₁] [Nonempty Y₁] [Nonempty A₁] [Nonempty B₁]
variable [Nonempty X₂] [Nonempty Y₂] [Nonempty A₂] [Nonempty B₂]
variable [DecidableEq Y₁] [DecidableEq Y₂]

/-- The second-coordinate marginal of a product Bob assignment `κ`, with the first Bob question
`y₁` fixed. -/
def tensorSecondMarginal
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂))
    (y₁ : Y₁) : Y₂ → FDist B₂ :=
  fun y₂ => (κ (y₁, y₂)).map Prod.snd

/-- The value at `(y₁, b₁)` and environment point `ω = (x₂, a₂)` of the vector assignment
`tensorProjectedVectorAssignment`: the conditional mass, over Bob questions `y₂` of `G₂` given
`x₂`, of labels `(b₁, b₂)` from `κ (y₁, y₂)` with `b₂` projecting to `a₂`. The factor
`√|A₂|` compensates for the uniform measure on the projected label `a₂`. -/
def tensorProjectedVectorCoeff
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂))
    (y₁ : Y₁) (b₁ : B₁) (ω : X₂ × A₂) : ℝ := by
  classical
  exact Real.sqrt (Fintype.card A₂ : ℝ) *
    ∑ y₂, ((G₂.q.condFst ω.1).p y₂ : ℝ) *
      ∑ b₂, ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) *
        (if G₂.proj ω.1 y₂ b₂ = ω.2 then 1 else 0)

/-- The squared `L²` norm of `∑ b₁, tensorProjectedVectorCoeff G₂ κ y₁ b₁` over the environment
`X₂ × A₂`, with the product of `G₂`'s Alice marginal and the uniform distribution on `A₂`. It
equals the collision square of `tensorSecondMarginal κ y₁` in `G₂`. -/
def tensorProjectedVectorNorm
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂))
    (y₁ : Y₁) : ℝ :=
  ∑ ω : X₂ × A₂,
    (((G₂.q.map Prod.fst).prod (FDist.uniform A₂)).p ω : ℝ) *
      (∑ b₁, tensorProjectedVectorCoeff G₂ κ y₁ b₁ ω) ^ 2

omit [Fintype Y₁] [Nonempty Y₁] [Nonempty B₁] [Nonempty X₂] [Nonempty A₂] [Nonempty B₂]
  [DecidableEq Y₁] [DecidableEq Y₂] in
theorem tensorProjectedVectorCoeff_sum_left
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂))
    (y₁ : Y₁) (x₂ : X₂) (a₂ : A₂) :
    ∑ b₁, tensorProjectedVectorCoeff G₂ κ y₁ b₁ (x₂, a₂) =
      Real.sqrt (Fintype.card A₂ : ℝ) *
        randomizedCollisionMass G₂ (tensorSecondMarginal κ y₁) x₂ a₂ := by
  classical
  have hmap : ∀ (y₂ : Y₂) (b₂ : B₂),
      ((tensorSecondMarginal κ y₁ y₂).p b₂ : ℝ) =
        ∑ b₁, ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) := by
    intro y₂ b₂
    unfold tensorSecondMarginal
    rw [FDist.map_snd_apply, NNReal.coe_sum]
  unfold tensorProjectedVectorCoeff randomizedCollisionMass
  calc
    ∑ b₁, Real.sqrt (Fintype.card A₂ : ℝ) *
        ∑ y₂, ((G₂.q.condFst x₂).p y₂ : ℝ) *
          ∑ b₂, ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) *
            (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0) =
        Real.sqrt (Fintype.card A₂ : ℝ) *
          ∑ b₁, ∑ y₂, ((G₂.q.condFst x₂).p y₂ : ℝ) *
            ∑ b₂, ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) *
              (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0) := by
            rw [Finset.mul_sum]
    _ = Real.sqrt (Fintype.card A₂ : ℝ) *
          ∑ y₂, ∑ b₁, ((G₂.q.condFst x₂).p y₂ : ℝ) *
            ∑ b₂, ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) *
              (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0) := by
            congr 1
            exact Finset.sum_comm
    _ = Real.sqrt (Fintype.card A₂ : ℝ) *
          ∑ y₂, ((G₂.q.condFst x₂).p y₂ : ℝ) *
            ∑ b₂, ∑ b₁, ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) *
              (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0) := by
            refine congrArg (fun z : ℝ => Real.sqrt (Fintype.card A₂ : ℝ) * z) ?_
            refine Finset.sum_congr rfl ?_
            intro y₂ _hy₂
            simpa only [Finset.mul_sum] using
              (Finset.sum_comm
                (s := (Finset.univ : Finset B₁))
                (t := (Finset.univ : Finset B₂))
                (f := fun b₁ b₂ =>
                  ((G₂.q.condFst x₂).p y₂ : ℝ) *
                    (((κ (y₁, y₂)).p (b₁, b₂) : ℝ) *
                      (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0))))
    _ = Real.sqrt (Fintype.card A₂ : ℝ) *
          ∑ y₂, ((G₂.q.condFst x₂).p y₂ : ℝ) *
            ∑ b₂, ((tensorSecondMarginal κ y₁ y₂).p b₂ : ℝ) *
              (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0) := by
            refine congrArg (fun z : ℝ => Real.sqrt (Fintype.card A₂ : ℝ) * z) ?_
            refine Finset.sum_congr rfl ?_
            intro y₂ _hy₂
            refine congrArg (fun z : ℝ => ((G₂.q.condFst x₂).p y₂ : ℝ) * z) ?_
            refine Finset.sum_congr rfl ?_
            intro b₂ _hb₂
            rw [hmap]
            rw [Finset.sum_mul]

omit [Fintype Y₁] [Nonempty Y₁] [Nonempty B₁] [Nonempty X₂] [Nonempty B₂]
  [DecidableEq Y₁] [DecidableEq Y₂] in
theorem tensorProjectedVectorNorm_eq_randomizedCollisionSquare
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂))
    (y₁ : Y₁) :
    tensorProjectedVectorNorm G₂ κ y₁ =
      randomizedCollisionSquareFor G₂ (tensorSecondMarginal κ y₁) := by
  classical
  have hcard : (Fintype.card A₂ : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card A₂ ≠ 0)
  have hsqrt : (Real.sqrt (Fintype.card A₂ : ℝ)) ^ 2 =
      (Fintype.card A₂ : ℝ) := by
    exact Real.sq_sqrt (by positivity)
  unfold tensorProjectedVectorNorm randomizedCollisionSquareFor
  rw [Fintype.sum_prod_type]
  simp_rw [FDist.prod_apply, FDist.uniform_apply, NNReal.coe_mul,
    NNReal.coe_inv, NNReal.coe_natCast]
  calc
    ∑ x₂, ∑ a₂,
        ((G₂.q.map Prod.fst).p x₂ : ℝ) *
          (Fintype.card A₂ : ℝ)⁻¹ *
            (∑ b₁, tensorProjectedVectorCoeff G₂ κ y₁ b₁ (x₂, a₂)) ^ 2 =
        ∑ x₂, ∑ a₂,
          ((G₂.q.map Prod.fst).p x₂ : ℝ) *
            (Fintype.card A₂ : ℝ)⁻¹ *
              (Real.sqrt (Fintype.card A₂ : ℝ) *
                randomizedCollisionMass G₂ (tensorSecondMarginal κ y₁) x₂ a₂) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro x₂ _hx₂
            refine Finset.sum_congr rfl ?_
            intro a₂ _ha₂
            rw [tensorProjectedVectorCoeff_sum_left]
    _ = ∑ x₂, ((G₂.q.map Prod.fst).p x₂ : ℝ) *
          ∑ a₂, (randomizedCollisionMass G₂
            (tensorSecondMarginal κ y₁) x₂ a₂) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro x₂ _hx₂
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro a₂ _ha₂
            field_simp [hcard]
            ring_nf
            rw [hsqrt]
            ring
    _ = randomizedCollisionSquareFor G₂ (tensorSecondMarginal κ y₁) := by
            rfl

/-- The vector assignment for `G₁` induced by a product assignment `κ` on `G₁ ⊗ G₂` after
applying the projection of `G₂`: environment `X₂ × A₂` and coefficients
`tensorProjectedVectorCoeff G₂ κ`. Its normalization follows from
`collisionValueSq G₂ ≤ G₂.value ≤ 1`. -/
def tensorProjectedVectorAssignment
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂)) :
    VectorAssignment Y₁ B₁ (X₂ × A₂) where
  ρ := (G₂.q.map Prod.fst).prod (FDist.uniform A₂)
  f := tensorProjectedVectorCoeff G₂ κ
  nonneg := by
    intro y₁ b₁ ω
    classical
    unfold tensorProjectedVectorCoeff
    positivity
  normalized := by
    intro y₁
    change tensorProjectedVectorNorm G₂ κ y₁ ≤ 1
    calc
      tensorProjectedVectorNorm G₂ κ y₁ =
          randomizedCollisionSquareFor G₂ (tensorSecondMarginal κ y₁) :=
        tensorProjectedVectorNorm_eq_randomizedCollisionSquare G₂ κ y₁
      _ ≤ collisionValueSq G₂ :=
        randomizedCollisionSquareFor_le_collisionValueSq G₂
          (tensorSecondMarginal κ y₁)
      _ ≤ G₂.value := collisionValueSq_le_value G₂
      _ ≤ 1 := G₂.value_le_one

omit [Nonempty X₁] [Nonempty A₁] [Nonempty B₁] [Nonempty X₂] [DecidableEq Y₁] in
theorem vectorCollisionMass_tensorProjectedVectorAssignment
    (G₁ : ProjectionGame X₁ Y₁ A₁ B₁)
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂))
    (x₁ : X₁) (a₁ : A₁) (x₂ : X₂) (a₂ : A₂) :
    vectorCollisionMass G₁ (tensorProjectedVectorAssignment G₂ κ)
        x₁ a₁ (x₂, a₂) =
      Real.sqrt (Fintype.card A₂ : ℝ) *
        Games.DinurSteurer.Tensor.tensorCollisionMass G₁ G₂ κ x₁ x₂ a₁ a₂ := by
  classical
  have hinner : ∀ (y₁' : Y₁) (y₂ : Y₂) (b₁ : B₁) (b₂ : B₂),
      ((κ (y₁', y₂)).p (b₁, b₂) : ℝ) *
          (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0) *
            (if G₁.proj x₁ y₁' b₁ = a₁ then 1 else 0) =
        ((κ (y₁', y₂)).p (b₁, b₂) : ℝ) *
          (if G₁.proj x₁ y₁' b₁ = a₁ ∧ G₂.proj x₂ y₂ b₂ = a₂ then
            1 else 0) := by
    intro y₁' y₂ b₁ b₂
    by_cases h₁ : G₁.proj x₁ y₁' b₁ = a₁ <;>
      by_cases h₂ : G₂.proj x₂ y₂ b₂ = a₂ <;>
      simp [h₁, h₂]
  have hblock : ∀ (y₁' : Y₁),
      (∑ b₁, (∑ y₂, ((G₂.q.condFst x₂).p y₂ : ℝ) *
          ∑ b₂, ((κ (y₁', y₂)).p (b₁, b₂) : ℝ) *
            (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0)) *
          (if G₁.proj x₁ y₁' b₁ = a₁ then 1 else 0)) =
        ∑ y₂, ((G₂.q.condFst x₂).p y₂ : ℝ) *
          ∑ b₁, ∑ b₂, ((κ (y₁', y₂)).p (b₁, b₂) : ℝ) *
            (if G₁.proj x₁ y₁' b₁ = a₁ ∧ G₂.proj x₂ y₂ b₂ = a₂ then
              1 else 0) := by
    intro y₁'
    calc
      (∑ b₁, (∑ y₂, ((G₂.q.condFst x₂).p y₂ : ℝ) *
          ∑ b₂, ((κ (y₁', y₂)).p (b₁, b₂) : ℝ) *
            (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0)) *
          (if G₁.proj x₁ y₁' b₁ = a₁ then 1 else 0)) =
          ∑ b₁, ∑ y₂, (((G₂.q.condFst x₂).p y₂ : ℝ) *
            ∑ b₂, ((κ (y₁', y₂)).p (b₁, b₂) : ℝ) *
              (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0)) *
            (if G₁.proj x₁ y₁' b₁ = a₁ then 1 else 0) := by
            refine Finset.sum_congr rfl ?_
            intro b₁ _hb₁
            rw [Finset.sum_mul]
      _ = ∑ y₂, ∑ b₁, (((G₂.q.condFst x₂).p y₂ : ℝ) *
            ∑ b₂, ((κ (y₁', y₂)).p (b₁, b₂) : ℝ) *
              (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0)) *
            (if G₁.proj x₁ y₁' b₁ = a₁ then 1 else 0) := by
            exact Finset.sum_comm
              (s := (Finset.univ : Finset B₁))
              (t := (Finset.univ : Finset Y₂))
              (f := fun b₁ y₂ =>
                (((G₂.q.condFst x₂).p y₂ : ℝ) *
                  ∑ b₂, ((κ (y₁', y₂)).p (b₁, b₂) : ℝ) *
                    (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0)) *
                  (if G₁.proj x₁ y₁' b₁ = a₁ then 1 else 0))
      _ = ∑ y₂, ((G₂.q.condFst x₂).p y₂ : ℝ) *
          ∑ b₁, (∑ b₂, ((κ (y₁', y₂)).p (b₁, b₂) : ℝ) *
            (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0)) *
            (if G₁.proj x₁ y₁' b₁ = a₁ then 1 else 0) := by
            refine Finset.sum_congr rfl ?_
            intro y₂ _hy₂
            calc
              (∑ b₁, (((G₂.q.condFst x₂).p y₂ : ℝ) *
                  ∑ b₂, ((κ (y₁', y₂)).p (b₁, b₂) : ℝ) *
                    (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0)) *
                  (if G₁.proj x₁ y₁' b₁ = a₁ then 1 else 0)) =
                  ∑ b₁, ((G₂.q.condFst x₂).p y₂ : ℝ) *
                    ((∑ b₂, ((κ (y₁', y₂)).p (b₁, b₂) : ℝ) *
                      (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0)) *
                      (if G₁.proj x₁ y₁' b₁ = a₁ then 1 else 0)) := by
                    refine Finset.sum_congr rfl ?_
                    intro b₁ _hb₁
                    ring
              _ = ((G₂.q.condFst x₂).p y₂ : ℝ) *
                    ∑ b₁, (∑ b₂, ((κ (y₁', y₂)).p (b₁, b₂) : ℝ) *
                      (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0)) *
                      (if G₁.proj x₁ y₁' b₁ = a₁ then 1 else 0) := by
                    rw [Finset.mul_sum]
      _ = ∑ y₂, ((G₂.q.condFst x₂).p y₂ : ℝ) *
          ∑ b₁, ∑ b₂, ((κ (y₁', y₂)).p (b₁, b₂) : ℝ) *
            (if G₁.proj x₁ y₁' b₁ = a₁ ∧ G₂.proj x₂ y₂ b₂ = a₂ then
              1 else 0) := by
            refine Finset.sum_congr rfl ?_
            intro y₂ _hy₂
            refine congrArg (fun z : ℝ => ((G₂.q.condFst x₂).p y₂ : ℝ) * z) ?_
            refine Finset.sum_congr rfl ?_
            intro b₁ _hb₁
            calc
              (∑ b₂, ((κ (y₁', y₂)).p (b₁, b₂) : ℝ) *
                  (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0)) *
                  (if G₁.proj x₁ y₁' b₁ = a₁ then 1 else 0) =
                  ∑ b₂, (((κ (y₁', y₂)).p (b₁, b₂) : ℝ) *
                    (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0)) *
                    (if G₁.proj x₁ y₁' b₁ = a₁ then 1 else 0) := by
                      rw [Finset.sum_mul]
              _ = ∑ b₂, ((κ (y₁', y₂)).p (b₁, b₂) : ℝ) *
                    (if G₁.proj x₁ y₁' b₁ = a₁ ∧
                        G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0) := by
                      refine Finset.sum_congr rfl ?_
                      intro b₂ _hb₂
                      exact hinner y₁' y₂ b₁ b₂
  unfold vectorCollisionMass tensorProjectedVectorAssignment tensorProjectedVectorCoeff
  calc
    ∑ y₁', ((G₁.q.condFst x₁).p y₁' : ℝ) *
        ∑ b₁, (Real.sqrt (Fintype.card A₂ : ℝ) *
          ∑ y₂, ((G₂.q.condFst x₂).p y₂ : ℝ) *
            ∑ b₂, ((κ (y₁', y₂)).p (b₁, b₂) : ℝ) *
              (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0)) *
          (if G₁.proj x₁ y₁' b₁ = a₁ then 1 else 0) =
        Real.sqrt (Fintype.card A₂ : ℝ) *
          ∑ y₁', ((G₁.q.condFst x₁).p y₁' : ℝ) *
            (∑ b₁, (∑ y₂, ((G₂.q.condFst x₂).p y₂ : ℝ) *
              ∑ b₂, ((κ (y₁', y₂)).p (b₁, b₂) : ℝ) *
                (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0)) *
              (if G₁.proj x₁ y₁' b₁ = a₁ then 1 else 0)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro y₁' _hy₁'
            calc
              ((G₁.q.condFst x₁).p y₁' : ℝ) *
                    ∑ b₁, (Real.sqrt (Fintype.card A₂ : ℝ) *
                      ∑ y₂, ((G₂.q.condFst x₂).p y₂ : ℝ) *
                        ∑ b₂, ((κ (y₁', y₂)).p (b₁, b₂) : ℝ) *
                          (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0)) *
                      (if G₁.proj x₁ y₁' b₁ = a₁ then 1 else 0) =
                  ((G₁.q.condFst x₁).p y₁' : ℝ) *
                    (Real.sqrt (Fintype.card A₂ : ℝ) *
                  ∑ b₁, (∑ y₂, ((G₂.q.condFst x₂).p y₂ : ℝ) *
                        ∑ b₂, ((κ (y₁', y₂)).p (b₁, b₂) : ℝ) *
                          (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0)) *
                        (if G₁.proj x₁ y₁' b₁ = a₁ then 1 else 0)) := by
                    congr 1
                    calc
                      (∑ b₁, (Real.sqrt (Fintype.card A₂ : ℝ) *
                          ∑ y₂, ((G₂.q.condFst x₂).p y₂ : ℝ) *
                            ∑ b₂, ((κ (y₁', y₂)).p (b₁, b₂) : ℝ) *
                              (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0)) *
                          (if G₁.proj x₁ y₁' b₁ = a₁ then 1 else 0)) =
                          ∑ b₁, Real.sqrt (Fintype.card A₂ : ℝ) *
                            ((∑ y₂, ((G₂.q.condFst x₂).p y₂ : ℝ) *
                              ∑ b₂, ((κ (y₁', y₂)).p (b₁, b₂) : ℝ) *
                                (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0)) *
                              (if G₁.proj x₁ y₁' b₁ = a₁ then 1 else 0)) := by
                            refine Finset.sum_congr rfl ?_
                            intro b₁ _hb₁
                            ring
                      _ = Real.sqrt (Fintype.card A₂ : ℝ) *
                            ∑ b₁, (∑ y₂, ((G₂.q.condFst x₂).p y₂ : ℝ) *
                              ∑ b₂, ((κ (y₁', y₂)).p (b₁, b₂) : ℝ) *
                                (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0)) *
                              (if G₁.proj x₁ y₁' b₁ = a₁ then 1 else 0) := by
                            rw [Finset.mul_sum]
              _ = Real.sqrt (Fintype.card A₂ : ℝ) *
                    (((G₁.q.condFst x₁).p y₁' : ℝ) *
                      ∑ b₁, (∑ y₂, ((G₂.q.condFst x₂).p y₂ : ℝ) *
                        ∑ b₂, ((κ (y₁', y₂)).p (b₁, b₂) : ℝ) *
                          (if G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0)) *
                        (if G₁.proj x₁ y₁' b₁ = a₁ then 1 else 0)) := by
                    ring
    _ = Real.sqrt (Fintype.card A₂ : ℝ) *
          ∑ y₁', ((G₁.q.condFst x₁).p y₁' : ℝ) *
            ∑ y₂, ((G₂.q.condFst x₂).p y₂ : ℝ) *
              ∑ b₁, ∑ b₂, ((κ (y₁', y₂)).p (b₁, b₂) : ℝ) *
                (if G₁.proj x₁ y₁' b₁ = a₁ ∧
                    G₂.proj x₂ y₂ b₂ = a₂ then 1 else 0) := by
            refine congrArg (fun z : ℝ => Real.sqrt (Fintype.card A₂ : ℝ) * z) ?_
            refine Finset.sum_congr rfl ?_
            intro y₁' _hy₁'
            refine congrArg (fun z : ℝ => ((G₁.q.condFst x₁).p y₁' : ℝ) * z) ?_
            exact hblock y₁'
    _ = Real.sqrt (Fintype.card A₂ : ℝ) *
        Games.DinurSteurer.Tensor.tensorCollisionMass G₁ G₂ κ x₁ x₂ a₁ a₂ := by
            rfl

omit [Nonempty X₁] [Nonempty A₁] [Nonempty B₁] [Nonempty X₂] [DecidableEq Y₁] in
/-- The collision square of `tensorProjectedVectorAssignment G₂ κ` in `G₁` equals the collision
square of the product assignment `κ` in `G₁ ⊗ G₂`. -/
theorem vectorCollisionSquareFor_tensorProjectedVectorAssignment_eq_tensorCollisionSquareFor
    (G₁ : ProjectionGame X₁ Y₁ A₁ B₁)
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂)) :
    vectorCollisionSquareFor G₁ (tensorProjectedVectorAssignment G₂ κ) =
      Games.DinurSteurer.Tensor.tensorCollisionSquareFor G₁ G₂ κ := by
  classical
  have hcard : (Fintype.card A₂ : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card A₂ ≠ 0)
  have hsqrt : (Real.sqrt (Fintype.card A₂ : ℝ)) ^ 2 =
      (Fintype.card A₂ : ℝ) := by
    exact Real.sq_sqrt (by positivity)
  have hmass : ∀ (x₁ : X₁) (a₁ : A₁) (x₂ : X₂) (a₂ : A₂),
      vectorCollisionMass G₁ (tensorProjectedVectorAssignment G₂ κ)
          x₁ a₁ (x₂, a₂) =
        Real.sqrt (Fintype.card A₂ : ℝ) *
          Games.DinurSteurer.Tensor.tensorCollisionMass G₁ G₂ κ x₁ x₂ a₁ a₂ := by
    intro x₁ a₁ x₂ a₂
    exact vectorCollisionMass_tensorProjectedVectorAssignment
      G₁ G₂ κ x₁ a₁ x₂ a₂
  unfold vectorCollisionSquareFor Games.DinurSteurer.Tensor.tensorCollisionSquareFor
  change
    (∑ x₁, ((G₁.q.map Prod.fst).p x₁ : ℝ) *
      ∑ a₁, ∑ ω : X₂ × A₂,
        (((G₂.q.map Prod.fst).prod (FDist.uniform A₂)).p ω : ℝ) *
          (vectorCollisionMass G₁ (tensorProjectedVectorAssignment G₂ κ)
            x₁ a₁ ω) ^ 2) =
      ∑ x₁, ((G₁.q.map Prod.fst).p x₁ : ℝ) *
        ∑ x₂, ((G₂.q.map Prod.fst).p x₂ : ℝ) *
          ∑ a₁, ∑ a₂,
            (Games.DinurSteurer.Tensor.tensorCollisionMass G₁ G₂ κ
              x₁ x₂ a₁ a₂) ^ 2
  simp_rw [Fintype.sum_prod_type]
  simp only [FDist.prod_apply, FDist.uniform_apply, NNReal.coe_mul,
    NNReal.coe_inv, NNReal.coe_natCast]
  calc
    ∑ x₁, ((G₁.q.map Prod.fst).p x₁ : ℝ) *
        ∑ a₁, ∑ x₂, ∑ a₂,
          ((G₂.q.map Prod.fst).p x₂ : ℝ) *
            (Fintype.card A₂ : ℝ)⁻¹ *
              (vectorCollisionMass G₁ (tensorProjectedVectorAssignment G₂ κ)
                x₁ a₁ (x₂, a₂)) ^ 2 =
      ∑ x₁, ((G₁.q.map Prod.fst).p x₁ : ℝ) *
        ∑ a₁, ∑ x₂, ∑ a₂,
          ((G₂.q.map Prod.fst).p x₂ : ℝ) *
            (Fintype.card A₂ : ℝ)⁻¹ *
              (Real.sqrt (Fintype.card A₂ : ℝ) *
                Games.DinurSteurer.Tensor.tensorCollisionMass G₁ G₂ κ
                  x₁ x₂ a₁ a₂) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro x₁ _hx₁
            refine congrArg (fun z : ℝ => ((G₁.q.map Prod.fst).p x₁ : ℝ) * z) ?_
            refine Finset.sum_congr rfl ?_
            intro a₁ _ha₁
            refine Finset.sum_congr rfl ?_
            intro x₂ _hx₂
            refine Finset.sum_congr rfl ?_
            intro a₂ _ha₂
            rw [hmass]
    _ = ∑ x₁, ((G₁.q.map Prod.fst).p x₁ : ℝ) *
          ∑ x₂, ((G₂.q.map Prod.fst).p x₂ : ℝ) *
            ∑ a₁, ∑ a₂,
              (Games.DinurSteurer.Tensor.tensorCollisionMass G₁ G₂ κ
                x₁ x₂ a₁ a₂) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro x₁ _hx₁
            calc
              ((G₁.q.map Prod.fst).p x₁ : ℝ) *
                  ∑ a₁, ∑ x₂, ∑ a₂,
                    ((G₂.q.map Prod.fst).p x₂ : ℝ) *
                      (Fintype.card A₂ : ℝ)⁻¹ *
                        (Real.sqrt (Fintype.card A₂ : ℝ) *
                          Games.DinurSteurer.Tensor.tensorCollisionMass G₁ G₂ κ
                            x₁ x₂ a₁ a₂) ^ 2 =
                ((G₁.q.map Prod.fst).p x₁ : ℝ) *
                  ∑ a₁, ∑ x₂, ∑ a₂,
                    ((G₂.q.map Prod.fst).p x₂ : ℝ) *
                      (Games.DinurSteurer.Tensor.tensorCollisionMass G₁ G₂ κ
                        x₁ x₂ a₁ a₂) ^ 2 := by
                    refine congrArg (fun z : ℝ =>
                      ((G₁.q.map Prod.fst).p x₁ : ℝ) * z) ?_
                    refine Finset.sum_congr rfl ?_
                    intro a₁ _ha₁
                    refine Finset.sum_congr rfl ?_
                    intro x₂ _hx₂
                    refine Finset.sum_congr rfl ?_
                    intro a₂ _ha₂
                    field_simp [hcard]
                    ring_nf
                    rw [hsqrt]
                    ring
              _ = ((G₁.q.map Prod.fst).p x₁ : ℝ) *
                    ∑ x₂, ((G₂.q.map Prod.fst).p x₂ : ℝ) *
                      ∑ a₁, ∑ a₂,
                        (Games.DinurSteurer.Tensor.tensorCollisionMass G₁ G₂ κ
                          x₁ x₂ a₁ a₂) ^ 2 := by
                    rw [Finset.sum_comm]
                    refine congrArg (fun z : ℝ =>
                      ((G₁.q.map Prod.fst).p x₁ : ℝ) * z) ?_
                    refine Finset.sum_congr rfl ?_
                    intro x₂ _hx₂
                    calc
                      ∑ a₁, ∑ a₂, ((G₂.q.map Prod.fst).p x₂ : ℝ) *
                          (Games.DinurSteurer.Tensor.tensorCollisionMass G₁ G₂ κ
                            x₁ x₂ a₁ a₂) ^ 2 =
                          ∑ a₁, ((G₂.q.map Prod.fst).p x₂ : ℝ) *
                            ∑ a₂, (Games.DinurSteurer.Tensor.tensorCollisionMass
                              G₁ G₂ κ x₁ x₂ a₁ a₂) ^ 2 := by
                            refine Finset.sum_congr rfl ?_
                            intro a₁ _ha₁
                            rw [Finset.mul_sum]
                      _ = ((G₂.q.map Prod.fst).p x₂ : ℝ) *
                            ∑ a₁, ∑ a₂,
                              (Games.DinurSteurer.Tensor.tensorCollisionMass
                                G₁ G₂ κ x₁ x₂ a₁ a₂) ^ 2 := by
                            rw [Finset.mul_sum]
    _ = _ := by
            rfl

end ProjectedEnvironment

end Relaxation

end

end Games.DinurSteurer
