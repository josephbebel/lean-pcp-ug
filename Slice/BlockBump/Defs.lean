import Mathlib.Tactic
import Mathlib.Logic.Equiv.Fintype
import Slice.Profile.Identity
import Slice.BlockBump.BlockAverage
import Slice.Probability
import Slice.Card
open Finset

/-!
# Block bump argument: core definitions

Basic definitions and a counting lemma for the block-bump argument (see `Slice.BlockBump` for an
overview):

* `blockAvgConditional`: the average conditional mean over a block `[0, m)`.
* `hasSingletonBump`: some coordinate has conditional mean exceeding `(1 + c₀) μ`.
* `card_filter_castLE_bij`: a cardinality identity for `Fin.castLE`-filtered sets.
-/

namespace Slice
section
open Probability

open BigOperators Real

variable {n r : ℕ}

noncomputable section

/--
Average conditional mean over the block `A_m = {0, 1, ..., m-1}`.

For a function `f : Slice n r → ℝ` and block size `m ≤ n`, this computes
`(1/m) · ∑_{i < m} conditionalMean f i`.

For indicator functions `f = 1_U`, this gives the average over coordinates
in the first block of `E[1_U | i ∈ S]`, which measures how much the family `U`
concentrates on slices containing small-index elements.
-/
def _root_.Slice.UniqueTester.blockAvgConditional (f : Slice n r → ℝ)
    (m : ℕ) (hm : m ≤ n) : ℝ :=
  avg (fun i : Fin m => conditionalMean f (Fin.castLE hm i))

/--
A **singleton bump** exists if some coordinate `i` has conditional mean
`αᵢ = E[1_U | i ∈ S] > (1 + c₀) · μ`, i.e. exceeds the global mean `μ` by the factor `1 + c₀`.
-/
def _root_.Slice.UniqueTester.hasSingletonBump (U : Finset (Slice n r))
    (c₀ : ℝ) (μ : ℝ) : Prop :=
  ∃ i : Fin n, (1 + c₀) * μ < conditionalMean (indicator U) i

/-! ### A counting lemma -/

/--
Cardinality equality via `Fin.castLE` bijection.

When filtering `Fin m` elements by a property `Q(Fin.castLE hm i)`, the result
is in bijection with the filtered subset of `Fin n` having values `< m`:
`|{i : Fin m | Q(castLE i)}| = |{x : Fin n | x.val < m ∧ Q x}|`.
-/
lemma _root_.Slice.UniqueTester.card_filter_castLE_bij {m : ℕ} (hm : m ≤ n)
    {Q : Fin n → Prop} [DecidablePred Q]
    (h_surj : ∀ x : Fin n, Q x → x.val < m → ∃ i : Fin m, Fin.castLE hm i = x) :
    (Finset.univ.filter (fun i : Fin m => Q (Fin.castLE hm i))).card =
    (Finset.univ.filter (fun x : Fin n => x.val < m ∧ Q x)).card := by
  classical
  apply Finset.card_bij (fun (i : Fin m) (_ : i ∈ Finset.univ.filter (fun i => Q (Fin.castLE hm i))) =>
    Fin.castLE hm i)
  · -- Maps into target
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    constructor
    · -- Show (Fin.castLE hm i).val < m
      simp only [Fin.castLE]
      exact i.isLt
    · exact hi
  · -- Injectivity
    intro i _ j _ h_eq
    exact Fin.castLE_injective hm h_eq
  · -- Surjectivity
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hx_lt, hx_Q⟩ := hx
    obtain ⟨i, hi_eq⟩ := h_surj x hx_Q hx_lt
    refine ⟨i, ?_, hi_eq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hi_eq]
    exact hx_Q


end -- noncomputable section

end
end Slice
