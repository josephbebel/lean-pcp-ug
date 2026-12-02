import UniqueGames.DKKMS.Weighted.Game

/-!
# Bhangale–Khot: the strong value `sval`

Bhangale–Khot, *UG-hardness to NP-hardness by Losing Half* (ToC v018a005), §2:

> `sval(G) := max_σ { |A'|/|A| | ∀ e(u,v) s.t. u ∈ A', e is satisfied by σ }`.

The paper's instances are left-regular (after the footnote's multiplicity blow-up), so the
fraction `|A'|/|A|` is the mass of `A'` under the left marginal of the edge distribution.  For a
`UniqueGames.DKKMS.WeightedGame` we use that marginal directly: `strongValue c` is the edge mass
whose left endpoint is *fully satisfied* — every positive-weight edge at it is satisfied by `c`.

`strongValue_le_value` is the inequality `sval ≤ val`, which is why strong completeness
`sval ≥ 1/2 - δ` implies ordinary completeness `val ≥ 1/2 - δ` (the paper's remark before its
main theorem).
-/

noncomputable section

namespace Hardness.BhangaleKhot

open UniqueGames.DKKMS

open scoped BigOperators

namespace WeightedGame

variable {A B Ed : Type*} {LA : A → Type*} {LB : B → Type*}
variable (G : UniqueGames.DKKMS.WeightedGame A B Ed LA LB)

/-- A left vertex is **fully satisfied** by `c` when every positive-weight edge at it is
satisfied. -/
def FullySat (c : G.Assignment) (a : A) : Prop :=
  ∀ e ∈ G.edges, G.left e = a → 0 < G.weight e → G.Satisfies c e

open Classical in
/-- **`sval` of an assignment**: the left-marginal mass of the fully satisfied left vertices. -/
def strongValue (c : G.Assignment) : ℝ :=
  wexp G.edges G.weight fun e => if FullySat G c (G.left e) then (1 : ℝ) else 0

variable {G}

theorem strongValue_nonneg (c : G.Assignment) : 0 ≤ strongValue G c := by
  classical
  refine G.isProbWeight_weight.wexp_nonneg fun e _ => ?_
  split <;> norm_num

/-- **`sval ≤ val`**: a fully satisfied left vertex has all its (positive-weight) edges
satisfied. -/
theorem strongValue_le_value (c : G.Assignment) : strongValue G c ≤ G.value c := by
  classical
  unfold strongValue UniqueGames.DKKMS.WeightedGame.value wexp
  refine Finset.sum_le_sum fun e he => ?_
  beta_reduce
  rcases (G.weight_nonneg e he).lt_or_eq with hpos | hzero
  · by_cases hf : FullySat G c (G.left e)
    · rw [if_pos hf, if_pos (hf e he rfl hpos)]
    · rw [if_neg hf, mul_zero]
      exact mul_nonneg hpos.le (by split <;> norm_num)
  · rw [← hzero]; simp

end WeightedGame

end Hardness.BhangaleKhot
