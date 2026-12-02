import Probability.Hellinger.TotalVariation

/-!
# Pushforward masses and collision mass

Pushforward of a finite mass function along a map `A → C`, the collision mass
`K(μ, ν) = ∑ c, μ c * ν c` of two masses on a common finite space `C`, and the Cauchy-Schwarz bound
`H² ≤ |C| K` for the Hellinger overlap `H`, with its consequence `α² / |C| ≤ K` when `α ≤ H`.
-/

open scoped BigOperators

noncomputable section

namespace Probability
namespace Hellinger

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]

/-- Pushforward of a finite mass function `μ` on `A` along `ρ : A → C`: the mass of the fiber
`ρ⁻¹ {c}`. -/
def pushMass (ρ : A → C) (μ : A → ℝ) (c : C) : ℝ :=
  ∑ a : A, if ρ a = c then μ a else 0

/-- The collision mass `∑ c, μ c * ν c` of two mass functions on the same finite space. -/
def collisionMass (μ ν : C → ℝ) : ℝ :=
  ∑ c : C, μ c * ν c

/-- `a` and `b` are compatible when they have the same image in `C`: `ρ a = σ b`. -/
def fiberCompatible (ρ : A → C) (σ : B → C) (a : A) (b : B) : Prop :=
  ρ a = σ b

omit [Fintype C] in
/-- Pushforward mass is the sum over the corresponding fiber. -/
theorem pushMass_eq_sum_filter (ρ : A → C) (μ : A → ℝ) (c : C) :
    pushMass ρ μ c = ∑ a ∈ (Finset.univ.filter (fun a : A => ρ a = c)), μ a := by
  classical
  unfold pushMass
  rw [Finset.sum_filter]

omit [Fintype C] in
/-- Pushforward preserves nonnegativity. -/
theorem pushMass_nonneg (ρ : A → C) (μ : A → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (c : C) :
    0 ≤ pushMass ρ μ c := by
  classical
  unfold pushMass
  exact Finset.sum_nonneg fun a _ => by
    by_cases h : ρ a = c
    · simp [h, hμ a]
    · simp [h]

/-- Total pushforward mass equals total original mass. -/
theorem sum_pushMass_eq_sum (ρ : A → C) (μ : A → ℝ) :
    ∑ c : C, pushMass ρ μ c = ∑ a : A, μ a := by
  classical
  unfold pushMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (ρ a)]
  · simp
  · intro c _ hc
    have hne : ¬ ρ a = c := fun h => hc h.symm
    simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

/-- Probability normalization is preserved by pushforward. -/
theorem sum_pushMass_eq_one (ρ : A → C) (μ : A → ℝ)
    (hμ_sum : ∑ a : A, μ a = 1) :
    ∑ c : C, pushMass ρ μ c = 1 := by
  rw [sum_pushMass_eq_sum, hμ_sum]

omit [DecidableEq C] in
/-- Product collision mass is nonnegative for nonnegative masses. -/
theorem collisionMass_nonneg (μ ν : C → ℝ)
    (hμ : ∀ c, 0 ≤ μ c) (hν : ∀ c, 0 ≤ ν c) :
    0 ≤ collisionMass μ ν := by
  unfold collisionMass
  exact Finset.sum_nonneg fun c _ => mul_nonneg (hμ c) (hν c)

omit [DecidableEq C] in
/-- Cauchy-Schwarz: `H(μ,ν)^2 ≤ |C| * collisionMass μ ν`. -/
theorem hellingerOverlap_sq_le_card_mul_collisionMass
    (μ ν : C → ℝ) (hμ : ∀ c, 0 ≤ μ c) (hν : ∀ c, 0 ≤ ν c) :
    (hellingerOverlap μ ν) ^ 2 ≤
      (Fintype.card C : ℝ) * collisionMass μ ν := by
  classical
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := (Finset.univ : Finset C)) (f := fun c => Real.sqrt (μ c * ν c))
  have hsquares :
      ∑ c : C, (Real.sqrt (μ c * ν c)) ^ 2 = collisionMass μ ν := by
    unfold collisionMass
    apply Finset.sum_congr rfl
    intro c _
    exact Real.sq_sqrt (mul_nonneg (hμ c) (hν c))
  simpa [hellingerOverlap, hsquares] using hcs

/-- `H(ρ_* μ, σ_* ν)² ≤ |C| · K(ρ_* μ, σ_* ν)` for nonnegative `μ`, `ν`. -/
theorem pushMass_hellingerOverlap_sq_le_card_mul_collisionMass
    (ρ : A → C) (σ : B → C) (μ : A → ℝ) (ν : B → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ b, 0 ≤ ν b) :
    (hellingerOverlap (pushMass ρ μ) (pushMass σ ν)) ^ 2 ≤
      (Fintype.card C : ℝ) * collisionMass (pushMass ρ μ) (pushMass σ ν) := by
  exact hellingerOverlap_sq_le_card_mul_collisionMass
    (pushMass ρ μ) (pushMass σ ν)
    (pushMass_nonneg ρ μ hμ) (pushMass_nonneg σ ν hν)

omit [DecidableEq C] in
/--
If `0 ≤ α ≤ H(μ, ν)` for nonnegative `μ`, `ν`, then the collision mass is at least `α² / |C|`.
-/
theorem collisionMass_ge_sq_div_card_of_hellinger_ge
    (μ ν : C → ℝ) (hμ : ∀ c, 0 ≤ μ c) (hν : ∀ c, 0 ≤ ν c)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ hellingerOverlap μ ν) :
    α ^ 2 / (Fintype.card C : ℝ) ≤ collisionMass μ ν := by
  classical
  by_cases hC : Fintype.card C = 0
  · have : IsEmpty C := Fintype.card_eq_zero_iff.mp hC
    simp [collisionMass]
  · have hcard_pos : 0 < (Fintype.card C : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hC
    have hH_nonneg : 0 ≤ hellingerOverlap μ ν := hellingerOverlap_nonneg μ ν
    have hsqα : α ^ 2 ≤ (hellingerOverlap μ ν) ^ 2 := by
      nlinarith
    have hHsq := hellingerOverlap_sq_le_card_mul_collisionMass μ ν hμ hν
    have hHsq' :
        (hellingerOverlap μ ν) ^ 2 ≤ collisionMass μ ν * (Fintype.card C : ℝ) := by
      simpa [mul_comm] using hHsq
    rw [div_le_iff₀ hcard_pos]
    exact le_trans hsqα hHsq'

end Hellinger
end Probability

end
