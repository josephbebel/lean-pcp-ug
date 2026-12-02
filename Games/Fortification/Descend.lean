import Games.Fortification.Projection
import Probability.FDist.Pi.Basic
import Probability.FDist.Prod

/-!
# Descending a strategy whose randomness depends on the question

`Games.Fortification.winProb_eq_average` (in `Games.Fortification.Concatenation`) descends a
concatenated strategy to a `G`-strategy by fixing a *uniform* pair of reverse indices, which is
independent of the questions.  Inside a large rectangle that is no longer true: the reverse index
shown to Alice is uniform over the incidences of `x` that land in `S`, a set that depends on `x`.

The standard remedy is to replace the single shared index by a whole *function* `X → I₁`, sampled
from the product of the per-question laws (`Probability.FDist.pi`).  Since the acceptance event
looks at that function only at the single point `x`, this reproduces the per-question law, while
being a shared random seed independent of the questions, so
`Game.randomized_strategies_do_not_help` applies.

`value_ge_of_index_weights` is the resulting statement, written as the explicit sum that appears
in the computation for the concatenated game.
-/

namespace Games.Fortification

open Games
open scoped BigOperators
open Probability

noncomputable section

/-! ## Uniform weights on a finite index set -/

section UnifWeight

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- The uniform probability weighting on `R`.  When `R` is empty it is a point mass, so that it is
a probability weighting for every `R`. -/
def unifWeight (R : Finset ι) : ι → ℝ :=
  fun r =>
    if R.card = 0 then (if r = Classical.arbitrary ι then 1 else 0)
    else (if r ∈ R then 1 / (R.card : ℝ) else 0)

omit [Fintype ι] in
theorem unifWeight_nonneg (R : Finset ι) (r : ι) : 0 ≤ unifWeight R r := by
  unfold unifWeight
  by_cases hR : R.card = 0
  · by_cases hr : r = Classical.arbitrary ι <;> simp [hR, hr]
  · by_cases hr : r ∈ R <;> simp [hR, hr]

theorem sum_unifWeight (R : Finset ι) : (∑ r, unifWeight R r) = 1 := by
  unfold unifWeight
  by_cases hR : R.card = 0
  · simp [hR]
  · have hcard : (0 : ℝ) < (R.card : ℝ) := by
      have : 0 < R.card := Nat.pos_of_ne_zero hR
      exact_mod_cast this
    simp only [hR, ite_false]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp

/-- Summing `F` over `R` is `|R|` times the `unifWeight R`-average of `F`; this holds for `R = ∅`
too, both sides being zero. -/
theorem sum_indicator_eq_card_mul (R : Finset ι) (F : ι → ℝ) :
    (∑ r, (if r ∈ R then F r else 0)) = (R.card : ℝ) * ∑ r, unifWeight R r * F r := by
  by_cases hR : R.card = 0
  · have hempty : R = ∅ := Finset.card_eq_zero.mp hR
    simp [hempty]
  · have hcard : (0 : ℝ) < (R.card : ℝ) := by
      have : 0 < R.card := Nat.pos_of_ne_zero hR
      exact_mod_cast this
    have hterm : ∀ r : ι, unifWeight R r * F r =
        (1 / (R.card : ℝ)) * (if r ∈ R then F r else 0) := by
      intro r
      unfold unifWeight
      by_cases hr : r ∈ R <;> simp [hR, hr]
    rw [Finset.sum_congr rfl fun r _ => hterm r, ← Finset.mul_sum, ← mul_assoc]
    field_simp

end UnifWeight

section UnifWeightPair

variable {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] [Nonempty I₁] [Nonempty I₂]
variable [DecidableEq I₁] [DecidableEq I₂]

/-- The two-sided form of `sum_indicator_eq_card_mul`, which is the shape the concatenated
sub-game's edge sum takes: a rectangle indicator on the two reverse indices. -/
theorem sum_indicator_pair (R₁ : Finset I₁) (R₂ : Finset I₂) (c : ℝ) (F : I₁ → I₂ → ℝ) :
    (∑ r₁, ∑ r₂, c * (if r₁ ∈ R₁ then (1 : ℝ) else 0) * (if r₂ ∈ R₂ then (1 : ℝ) else 0) *
        F r₁ r₂) =
      c * (R₁.card : ℝ) * (R₂.card : ℝ) *
        ∑ r₁, ∑ r₂, unifWeight R₁ r₁ * unifWeight R₂ r₂ * F r₁ r₂ := by
  classical
  have hinner : ∀ r₁ : I₁,
      (∑ r₂, c * (if r₁ ∈ R₁ then (1 : ℝ) else 0) * (if r₂ ∈ R₂ then (1 : ℝ) else 0) * F r₁ r₂) =
        (if r₁ ∈ R₁ then
          (c * (R₂.card : ℝ) * ∑ r₂, unifWeight R₂ r₂ * F r₁ r₂) else 0) := by
    intro r₁
    have hpull : (∑ r₂, c * (if r₁ ∈ R₁ then (1 : ℝ) else 0) *
          (if r₂ ∈ R₂ then (1 : ℝ) else 0) * F r₁ r₂) =
        (c * (if r₁ ∈ R₁ then (1 : ℝ) else 0)) *
          ∑ r₂, (if r₂ ∈ R₂ then F r₁ r₂ else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      by_cases hr₂ : r₂ ∈ R₂ <;> simp [hr₂]
    rw [hpull, sum_indicator_eq_card_mul R₂ (F r₁)]
    by_cases hr₁ : r₁ ∈ R₁ <;> simp [hr₁]; ring
  rw [Finset.sum_congr rfl fun r₁ _ => hinner r₁,
    sum_indicator_eq_card_mul R₁ (fun r₁ => c * (R₂.card : ℝ) * ∑ r₂, unifWeight R₂ r₂ * F r₁ r₂)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
  ring

end UnifWeightPair

/-! ## Evaluating a product distribution at one coordinate -/

/-- The coordinate marginal of a product distribution, in the real-valued form the descent
argument uses. -/
theorem sum_pi_eval {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (α : ι → FDist κ) (i : ι) (F : κ → ℝ) :
    (∑ φ : ι → κ, ((FDist.pi α).p φ : ℝ) * F (φ i)) = ∑ r, ((α i).p r : ℝ) * F r := by
  classical
  have hpt : ∀ φ : ι → κ, ((FDist.pi α).p φ : ℝ) * F (φ i) =
      ∑ r, (if φ i = r then ((FDist.pi α).p φ : ℝ) * F r else 0) := by
    intro φ
    rw [Finset.sum_ite_eq (Finset.univ : Finset κ) (φ i) fun r => ((FDist.pi α).p φ : ℝ) * F r]
    simp
  rw [Finset.sum_congr rfl fun φ _ => hpt φ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hfib : (∑ φ : ι → κ, (if φ i = r then ((FDist.pi α).p φ : ℝ) * F r else 0)) =
      (∑ φ : ι → κ, (if φ i = r then ((FDist.pi α).p φ : ℝ) else 0)) * F r := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun φ _ => ?_
    by_cases hφ : φ i = r <;> simp [hφ]
  rw [hfib]
  congr 1
  have hnn : (∑ φ : ι → κ, (if φ i = r then (FDist.pi α).p φ else 0)) = (α i).p r := by
    have := FDist.pi_fiber_sum α i r
    simpa [FDist.pi_apply] using this
  calc
    (∑ φ : ι → κ, (if φ i = r then ((FDist.pi α).p φ : ℝ) else 0))
        = ((∑ φ : ι → κ, (if φ i = r then (FDist.pi α).p φ else 0) : NNReal) : ℝ) := by
          rw [NNReal.coe_sum]
          refine Finset.sum_congr rfl fun φ _ => ?_
          by_cases hφ : φ i = r <;> simp [hφ]
    _ = ((α i).p r : ℝ) := by rw [hnn]

variable {X Y A B I₁ I₂ : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype I₁] [Fintype I₂]

/-- Evaluating the product of two product distributions at one coordinate on each side. -/
theorem sum_pi_prod_eval [DecidableEq X] [DecidableEq Y]
    (α : X → FDist I₁) (β : Y → FDist I₂) (x : X) (y : Y) (F : I₁ → I₂ → ℝ) :
    (∑ r : (X → I₁) × (Y → I₂),
        ((((FDist.pi α).prod (FDist.pi β)).p r : NNReal) : ℝ) * F (r.1 x) (r.2 y)) =
      ∑ r₁, ∑ r₂, ((α x).p r₁ : ℝ) * ((β y).p r₂ : ℝ) * F r₁ r₂ := by
  classical
  have hstep : ∀ (φ : X → I₁) (ψ : Y → I₂),
      ((((FDist.pi α).prod (FDist.pi β)).p (φ, ψ) : NNReal) : ℝ) * F (φ x) (ψ y) =
        ((FDist.pi α).p φ : ℝ) * (((FDist.pi β).p ψ : ℝ) * F (φ x) (ψ y)) := by
    intro φ ψ
    rw [FDist.prod_apply]
    push_cast
    ring
  calc
    (∑ r : (X → I₁) × (Y → I₂),
        ((((FDist.pi α).prod (FDist.pi β)).p r : NNReal) : ℝ) * F (r.1 x) (r.2 y))
        = ∑ φ : X → I₁, ∑ ψ : Y → I₂,
            ((FDist.pi α).p φ : ℝ) * (((FDist.pi β).p ψ : ℝ) * F (φ x) (ψ y)) := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun φ _ => Finset.sum_congr rfl fun ψ _ => hstep φ ψ
    _ = ∑ φ : X → I₁, ((FDist.pi α).p φ : ℝ) *
          ∑ ψ : Y → I₂, ((FDist.pi β).p ψ : ℝ) * F (φ x) (ψ y) :=
          Finset.sum_congr rfl fun φ _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ φ : X → I₁, ((FDist.pi α).p φ : ℝ) * (∑ r₂, ((β y).p r₂ : ℝ) * F (φ x) r₂) :=
          Finset.sum_congr rfl fun φ _ => by rw [sum_pi_eval β y (fun r₂ => F (φ x) r₂)]
    _ = ∑ r₁, ((α x).p r₁ : ℝ) * (∑ r₂, ((β y).p r₂ : ℝ) * F r₁ r₂) :=
          sum_pi_eval α x (fun r₁ => ∑ r₂, ((β y).p r₂ : ℝ) * F r₁ r₂)
    _ = ∑ r₁, ∑ r₂, ((α x).p r₁ : ℝ) * ((β y).p r₂ : ℝ) * F r₁ r₂ :=
          Finset.sum_congr rfl fun r₁ _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun r₂ _ => by ring

/-! ## The descent -/

open Probability
open scoped Classical in
/-- **Descending a strategy whose index law depends on the question.**

`u x ·` is a probability law of Alice's reverse index when her question is `x` (and `v y ·` Bob's),
and `f x r` is the answer she then gives.  The acceptance probability averaged over those laws is
at most the value of the game, because the whole family of index choices can be sampled in advance
as a shared random seed: a function `X → I₁` drawn from `⨂ₓ u x`. -/
theorem value_ge_of_index_weights [Nonempty A] [Nonempty B] [DecidableEq X] [DecidableEq Y]
    (G' : Game X Y A B)
    (u : X → I₁ → ℝ) (v : Y → I₂ → ℝ)
    (hu0 : ∀ x r, 0 ≤ u x r) (hv0 : ∀ y r, 0 ≤ v y r)
    (hu1 : ∀ x, (∑ r, u x r) = 1) (hv1 : ∀ y, (∑ r, v y r) = 1)
    (f : X → I₁ → A) (g : Y → I₂ → B) :
    (∑ x, ∑ y, (G'.q.p (x, y) : ℝ) *
        ∑ r₁, ∑ r₂, u x r₁ * v y r₂ *
          (if G'.accept x y (f x r₁) (g y r₂) then (1 : ℝ) else 0)) ≤ G'.value := by
  classical
  set α : X → FDist I₁ := fun x => fdistOfNonneg (u x) (hu0 x) (hu1 x) with hα
  set β : Y → FDist I₂ := fun y => fdistOfNonneg (v y) (hv0 y) (hv1 y) with hβ
  set ρ : FDist ((X → I₁) × (Y → I₂)) := (FDist.pi α).prod (FDist.pi β) with hρ
  set sa : (X → I₁) × (Y → I₂) → X → A := fun r x => f x (r.1 x) with hsa
  set sb : (X → I₁) × (Y → I₂) → Y → B := fun r y => g y (r.2 y) with hsb
  set ind : (X × Y) → ((X → I₁) × (Y → I₂)) → ℝ := fun z r =>
    if G'.accept z.1 z.2 (f z.1 (r.1 z.1)) (g z.2 (r.2 z.2)) then (1 : ℝ) else 0 with hind
  refine le_trans (le_of_eq ?_) (G'.randomized_strategies_do_not_help ρ sa sb)
  -- Each seeded strategy's win probability, as a sum over question pairs.
  have hwin : ∀ r : (X → I₁) × (Y → I₂),
      G'.winProb (sa r, sb r) = ∑ z : X × Y, (G'.q.p z : ℝ) * ind z r := by
    intro r
    unfold Game.winProb
    rw [FDist.prob_eq_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hacc : G'.accept z.1 z.2 (f z.1 (r.1 z.1)) (g z.2 (r.2 z.2)) <;>
      simp [Game.wins, hsa, hsb, hind, hacc]
  -- Step A: the inner double sum is the seed average, evaluated coordinatewise.
  have hA : ∀ (x : X) (y : Y),
      (∑ r₁, ∑ r₂, u x r₁ * v y r₂ *
          (if G'.accept x y (f x r₁) (g y r₂) then (1 : ℝ) else 0)) =
        ∑ r : (X → I₁) × (Y → I₂), (ρ.p r : ℝ) * ind (x, y) r := by
    intro x y
    rw [hρ, sum_pi_prod_eval α β x y (fun r₁ r₂ => ind (x, y) (fun _ => r₁, fun _ => r₂))]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    rw [hα, hβ]
    simp only [fdistOfNonneg_apply, hind]
  -- Step B: swap the seed sum outside.
  have hB : (∑ z : X × Y, (G'.q.p z : ℝ) *
        ∑ r : (X → I₁) × (Y → I₂), (ρ.p r : ℝ) * ind z r) =
      ∑ r : (X → I₁) × (Y → I₂), (ρ.p r : ℝ) * ∑ z : X × Y, (G'.q.p z : ℝ) * ind z r := by
    calc
      (∑ z : X × Y, (G'.q.p z : ℝ) *
          ∑ r : (X → I₁) × (Y → I₂), (ρ.p r : ℝ) * ind z r)
          = ∑ z : X × Y, ∑ r : (X → I₁) × (Y → I₂),
              (G'.q.p z : ℝ) * (ρ.p r : ℝ) * ind z r :=
            Finset.sum_congr rfl fun z _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ r : (X → I₁) × (Y → I₂), ∑ z : X × Y,
            (G'.q.p z : ℝ) * (ρ.p r : ℝ) * ind z r := Finset.sum_comm
      _ = ∑ r : (X → I₁) × (Y → I₂), (ρ.p r : ℝ) * ∑ z : X × Y, (G'.q.p z : ℝ) * ind z r :=
            Finset.sum_congr rfl fun r _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun z _ => by ring
  calc
    (∑ x, ∑ y, (G'.q.p (x, y) : ℝ) *
        ∑ r₁, ∑ r₂, u x r₁ * v y r₂ *
          (if G'.accept x y (f x r₁) (g y r₂) then (1 : ℝ) else 0))
        = ∑ z : X × Y, (G'.q.p z : ℝ) *
            ∑ r : (X → I₁) × (Y → I₂), (ρ.p r : ℝ) * ind z r := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
            rw [hA x y]
    _ = ∑ r : (X → I₁) × (Y → I₂), (ρ.p r : ℝ) * ∑ z : X × Y, (G'.q.p z : ℝ) * ind z r := hB
    _ = ∑ r : (X → I₁) × (Y → I₂), (ρ.p r : ℝ) * G'.winProb (sa r, sb r) :=
          Finset.sum_congr rfl fun r _ => by rw [hwin r]

end

end Games.Fortification
