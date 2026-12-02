import Slice.UniqueTester.Agreement.Spectral
import Probability.Average.Fubini
open Finset

/-!
# Spectral agreement via a constant-gap sampler (complete graph)

This file is a concrete instantiation of `Slice/UniqueTester/Agreement/Spectral.lean` for the
**complete directed graph** edge sampler `E = univ × univ`.

This sampler corresponds to drawing two independent uniform samples `x,y : X`.
Its Poincaré constant is `γ = 1` (in fact `energy = var`), so the spectral
forcing lemma becomes especially clean:

If a label-valued function rarely changes across independent pairs, then it is
concentrated on a single label.

The complete-graph sampler gives a constant-gap baseline. A slice-noise kernel such as `T_ρ`
requires a separate finite-sampler or Markov-operator representation and a spectral-gap proof.
-/

namespace Slice.UniqueTester

open BigOperators Real Probability
open scoped BigOperators

noncomputable section

section

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

def completeEdges (X : Type*) [Fintype X] : Finset (X × X) :=
  (Finset.univ : Finset X).product Finset.univ

lemma completeEdges_card_ne_zero (X : Type*) [Fintype X] [Nonempty X] :
    (completeEdges X).card ≠ 0 := by
  classical
  have hx : Fintype.card X ≠ 0 := by
    exact Nat.ne_of_gt Fintype.card_pos
  simp [completeEdges, hx]

/-- The Dirichlet energy for two independent uniform samples equals the uniform variance. -/
theorem dirichlet_energy_completeEdges (f : X → ℝ) :
    dirichlet_energy (completeEdges X) f = var f := by
  classical
  have hEdges : completeEdges X = (Finset.univ : Finset (X × X)) := by
    simp only [completeEdges, Finset.product_eq_sprod, Finset.univ_product_univ]
  unfold dirichlet_energy edgeAvg var
  rw [avgOn_eq_sum_div (completeEdges_card_ne_zero X), hEdges]
  change (1 / 2 : ℝ) * avg (fun xy : X × X => (f xy.1 - f xy.2) ^ 2) =
    avg (fun x => f x ^ 2) - (avg f) ^ 2
  rw [avg_prod_eq_avg_avg (fun x y : X => (f x - f y) ^ 2)]
  have hinner (x : X) :
      avg (fun y => (f x - f y) ^ 2) =
        f x ^ 2 + avg (fun y => f y ^ 2) - (2 * avg f) * f x := by
    have hsq (y : X) : (f x - f y) ^ 2 = f x ^ 2 + f y ^ 2 - (2 * f x) * f y := by
      ring
    simp only [hsq, avg_sub, avg_add, avg_mul_left, avg_const]
    ring
  simp only [hinner, avg_sub, avg_add, avg_const, avg_mul_left]
  ring

/-- The complete directed sampler has Poincaré constant one. -/
theorem completeEdges_poincare : Poincare (completeEdges X) 1 := by
  intro f
  rw [dirichlet_energy_completeEdges, one_mul]

/-- The most frequent label misses at most the disagreement probability of independent samples. -/
theorem one_sub_mass_le_completeEdges_disagreement {Label : Type*}
    [Fintype Label] [DecidableEq Label] [Nonempty Label] (a : X → Label) :
    1 - labelMass a (argmaxLabelMass a) ≤ edgeDisagree (completeEdges X) a := by
  simpa only [div_one] using
    one_sub_mass_le_edgeDisagree_div_poincare zero_lt_one (completeEdges_poincare (X := X)) a

end

end

end Slice.UniqueTester
