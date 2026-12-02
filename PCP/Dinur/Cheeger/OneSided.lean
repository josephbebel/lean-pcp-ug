import PCP.Dinur.Cheeger.Grid

/-!
# The one-sided (median) reduction for the Cheeger sweep

The level-set sweep `edgeExpansion_sq_le_of_sweep` needs the threshold cuts
to be admissible (`2|S| ≤ n`), and the level cuts of the square of an eigenvector
need not be.  The standard fix in the proof of Cheeger's inequality is the one-sided
(median) reduction: replace the test vector `v` by the truncated positive part
`y₊ := max v τ - τ = (v − τ)₊`, or the negative part `y₋ := τ - min v τ = (τ − v)₊`, at a median
threshold `τ`.

This module proves:

* **Per-edge non-increase** of the Dirichlet integrand under truncation:
  `(y₊ₐ − y₊_b)² ≤ (vₐ − v_b)²` (from `abs_max_sub_max_le_abs`), and the two-sided form
  `(y₊ₐ − y₊_b)² + (y₋ₐ − y₋_b)² ≤ (vₐ − v_b)²`, with the weighted sums over edges
  (`sum_weighted_truncPos_dirichlet_le`, `sum_weighted_truncPos_truncNeg_dirichlet_le`), and the
  mass identity `∑ y₊² + ∑ y₋² = ∑ (v − τ)²`.
* **Support control**: every level cut `{y₊² > t}` (`t ≥ 0`) lies in `{v > τ}`, and every level
  cut `{y₋² > t}` lies in `{v < τ}`, so a median threshold makes all of them admissible
  (`levelCut_truncPos_admissible`, `levelCut_truncNeg_admissible`).
* **Mediant selection** (`exists_ratio_le_mediant`): one of two Rayleigh-type ratios is at most
  the ratio of the sums.

The median `τ` is a hypothesis here; its existence is `exists_median` in
`PCP.Dinur.Cheeger.Median`.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators RealInnerProductSpace
open Matrix Finset

section TruncPos
variable {V : Type*}

/-- The **one-sided truncation** of a real function at threshold `τ`:
`truncPos v τ = fun x => max (v x) τ − τ`, i.e. the positive part `(v − τ)₊`. -/
noncomputable def truncPos (v : V → ℝ) (τ : ℝ) : V → ℝ :=
  fun x => max (v x) τ - τ

/-- `truncPos v τ` is nonnegative. -/
theorem truncPos_nonneg (v : V → ℝ) (τ : ℝ) (x : V) : 0 ≤ truncPos v τ x := by
  rw [truncPos]; simp

/-- The per-edge difference of the truncation is `max (v a) τ − max (v b) τ`. -/
theorem truncPos_sub (v : V → ℝ) (τ : ℝ) (a b : V) :
    truncPos v τ a - truncPos v τ b = max (v a) τ - max (v b) τ := by
  rw [truncPos, truncPos]; ring

/-- **Per-edge Lipschitz non-increase.**  The squared per-edge difference of the
truncation never exceeds that of the original:
`(truncPos v τ a − truncPos v τ b)² ≤ (v a − v b)²`. -/
theorem truncPos_sub_sq_le (v : V → ℝ) (τ : ℝ) (a b : V) :
    (truncPos v τ a - truncPos v τ b) ^ 2 ≤ (v a - v b) ^ 2 := by
  rw [truncPos_sub]
  have habs : |max (v a) τ - max (v b) τ| ≤ |v a - v b| :=
    abs_max_sub_max_le_abs (v a) (v b) τ
  calc (max (v a) τ - max (v b) τ) ^ 2 = |max (v a) τ - max (v b) τ| ^ 2 := (sq_abs _).symm
    _ ≤ |v a - v b| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = (v a - v b) ^ 2 := sq_abs _

/-- **The adjacency Dirichlet sum does not increase under truncation.**  For a
nonnegative weight family (here the adjacency counts), the weighted Dirichlet sum of
the truncation is at most that of the original:

  `∑ p, a p · (truncPos v τ p.1 − truncPos v τ p.2)² ≤ ∑ p, a p · (v p.1 − v p.2)²`.

Summing the per-edge `truncPos_sub_sq_le` against the nonnegative weights. -/
theorem sum_weighted_truncPos_dirichlet_le {ι : Type*} [Fintype ι]
    (a : ι × ι → ℝ) (ha : ∀ p, 0 ≤ a p) (v : ι → ℝ) (τ : ℝ) :
    (∑ p : ι × ι, a p * (truncPos v τ p.1 - truncPos v τ p.2) ^ 2) ≤
      ∑ p : ι × ι, a p * (v p.1 - v p.2) ^ 2 := by
  apply Finset.sum_le_sum
  intro p _
  exact mul_le_mul_of_nonneg_left (truncPos_sub_sq_le v τ p.1 p.2) (ha p)

/-- The truncation is positive exactly above the threshold: `0 < truncPos v τ x`
iff `τ < v x`. -/
theorem truncPos_pos_iff (v : V → ℝ) (τ : ℝ) (x : V) :
    0 < truncPos v τ x ↔ τ < v x := by
  rw [truncPos, sub_pos, lt_max_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (lt_irrefl τ)
  · intro h; exact Or.inl h

/-- The **lower one-sided truncation** at threshold `τ`:
`truncNeg v τ = fun x => τ − min (v x) τ = (τ − v)₊`, the negative part reflected to
be nonnegative.  It equals `truncPos (−v) (−τ)`. -/
noncomputable def truncNeg (v : V → ℝ) (τ : ℝ) : V → ℝ :=
  fun x => τ - min (v x) τ

/-- `truncNeg v τ = truncPos (−v) (−τ)`. -/
theorem truncNeg_eq_truncPos (v : V → ℝ) (τ : ℝ) :
    truncNeg v τ = truncPos (fun x => - v x) (-τ) := by
  funext x
  rw [truncNeg, truncPos]
  rw [show max (-v x) (-τ) = - min (v x) τ from max_neg_neg (v x) τ]
  ring

/-- `truncNeg v τ` is nonnegative. -/
theorem truncNeg_nonneg (v : V → ℝ) (τ : ℝ) (x : V) : 0 ≤ truncNeg v τ x := by
  rw [truncNeg_eq_truncPos]; exact truncPos_nonneg _ _ x

/-- Per-edge difference of the lower truncation: `min (v a) τ − min (v b) τ` (up to
sign), giving the same squared-difference bound. -/
theorem truncNeg_sub_sq_le (v : V → ℝ) (τ : ℝ) (a b : V) :
    (truncNeg v τ a - truncNeg v τ b) ^ 2 ≤ (v a - v b) ^ 2 := by
  rw [truncNeg_eq_truncPos]
  have := truncPos_sub_sq_le (fun x => - v x) (-τ) a b
  calc (truncPos (fun x => -v x) (-τ) a - truncPos (fun x => -v x) (-τ) b) ^ 2
      ≤ ((- v a) - (- v b)) ^ 2 := this
    _ = (v a - v b) ^ 2 := by ring

/-- **Birkhoff per-edge identity (abs form).**  The absolute per-edge differences of
the two truncations split the original: `|y₊_a − y₊_b| + |y₋_a − y₋_b| = |v_a − v_b|`,
where `y₊ = truncPos v τ`, `y₋ = truncNeg v τ`.  This is `abs_sub_sup_add_abs_sub_inf`
at the threshold `τ`. -/
theorem truncPos_add_truncNeg_abs_sub (v : V → ℝ) (τ : ℝ) (a b : V) :
    |truncPos v τ a - truncPos v τ b| + |truncNeg v τ a - truncNeg v τ b| =
      |v a - v b| := by
  rw [truncPos_sub]
  have hmin : truncNeg v τ a - truncNeg v τ b = -(min (v a) τ - min (v b) τ) := by
    rw [truncNeg, truncNeg]; ring
  rw [hmin, abs_neg]
  have h := abs_sub_sup_add_abs_sub_inf (v a) (v b) τ
  exact h

/-- **Two-sided per-edge non-increase.**  The squared per-edge differences of the two
truncations add up to at most that of the original:
`(y₊_a − y₊_b)² + (y₋_a − y₋_b)² ≤ (v_a − v_b)²`.  Squaring the Birkhoff split
`|y₊diff| + |y₋diff| = |v diff|` and dropping the nonnegative cross term. -/
theorem truncPos_truncNeg_sub_sq_add_le (v : V → ℝ) (τ : ℝ) (a b : V) :
    (truncPos v τ a - truncPos v τ b) ^ 2 +
      (truncNeg v τ a - truncNeg v τ b) ^ 2 ≤ (v a - v b) ^ 2 := by
  have hsplit := truncPos_add_truncNeg_abs_sub v τ a b
  have hp : (truncPos v τ a - truncPos v τ b) ^ 2 =
      |truncPos v τ a - truncPos v τ b| ^ 2 := (sq_abs _).symm
  have hn : (truncNeg v τ a - truncNeg v τ b) ^ 2 =
      |truncNeg v τ a - truncNeg v τ b| ^ 2 := (sq_abs _).symm
  have hv : (v a - v b) ^ 2 = |v a - v b| ^ 2 := (sq_abs _).symm
  rw [hp, hn, hv, ← hsplit]
  nlinarith [abs_nonneg (truncPos v τ a - truncPos v τ b),
    abs_nonneg (truncNeg v τ a - truncNeg v τ b)]

/-- **Per-vertex pointwise mass split:** `(y₊ x)² + (y₋ x)² = (v x − τ)²`.  At each
vertex exactly one truncation is nonzero (`y₊ = (v−τ)₊`, `y₋ = (τ−v)₊`), so the
squares add to `(v − τ)²`. -/
theorem truncPos_truncNeg_sq_add (v : V → ℝ) (τ : ℝ) (x : V) :
    (truncPos v τ x) ^ 2 + (truncNeg v τ x) ^ 2 = (v x - τ) ^ 2 := by
  rw [truncPos, truncNeg]
  rcases le_total (v x) τ with h | h
  · rw [max_eq_right h, min_eq_left h]; ring
  · rw [max_eq_left h, min_eq_right h]; ring

end TruncPos

/-! ### The mediant selection inequality

The two-sided Cheeger argument compares the Rayleigh quotients of the two truncations
`y₊, y₋` against `v` via the *mediant inequality*: if `n₊ + n₋ ≤ E` and
`d₊ + d₋ ≥ D` with all denominators positive, then `min(n₊/d₊, n₋/d₋) ≤ E/D`.  This
selection is purely algebraic. -/

/-- **Mediant selection.**  For nonnegative numerators `n₊, n₋` and positive
denominators `d₊, d₋`, if `n₊ + n₋ ≤ N` and `0 < D ≤ d₊ + d₋`, then at least one of
the ratios `n₊/d₊`, `n₋/d₋` is `≤ N/D`.  (One ratio must beat the mediant
`(n₊+n₋)/(d₊+d₋) ≤ N/D`.) -/
theorem exists_ratio_le_mediant {np nm dp dm N D : ℝ}
    (hnp : 0 ≤ np) (hnm : 0 ≤ nm) (hdp : 0 < dp) (hdm : 0 < dm)
    (hN : np + nm ≤ N) (hD : 0 < D) (hDle : D ≤ dp + dm) :
    np / dp ≤ N / D ∨ nm / dm ≤ N / D := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hp, hm⟩ := hcon
  rw [div_lt_div_iff₀ hD hdp] at hp
  rw [div_lt_div_iff₀ hD hdm] at hm
  -- N·dp < np·D and N·dm < nm·D, so N·(dp+dm) < (np+nm)·D ≤ N·D, contradicting D ≤ dp+dm.
  have hsum : N * (dp + dm) < (np + nm) * D := by nlinarith [hp, hm]
  have hNnonneg : 0 ≤ N := le_trans (by linarith) hN
  nlinarith [hsum, hN, hDle, hD, hNnonneg]

variable {V S : Type*} [Fintype V] [DecidableEq V]

/-- The **support** of the truncated square sits above the threshold:
`{x : (truncPos v τ x)² > t} ⊆ {x : v x > τ}` for any `t ≥ 0`.  Indeed
`(truncPos v τ x)² > t ≥ 0` forces `truncPos v τ x ≠ 0`, i.e. `v x > τ`. -/
theorem levelCut_truncPos_sq_subset (v : V → ℝ) (τ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    levelCut (fun x => (truncPos v τ x) ^ 2) t ⊆
      (Finset.univ : Finset V).filter (fun x => τ < v x) := by
  intro x hx
  rw [mem_levelCut] at hx
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ x, ?_⟩
  rw [← truncPos_pos_iff v τ x]
  by_contra hxle
  push Not at hxle
  have : truncPos v τ x = 0 := le_antisymm hxle (truncPos_nonneg v τ x)
  rw [this] at hx; simp at hx; linarith

/-- **Admissibility from a median threshold.**  If the upper level set
`{x : τ < v x}` has at most half the vertices (`2·|{τ < v}| ≤ n`, the median
condition), then *every* level cut of the truncated square is admissible:
`2·|levelCut (truncPos v τ)² t| ≤ n` for all `t ≥ 0`.

The level cut sits inside the support `{τ < v}` (`levelCut_truncPos_sq_subset`),
so its cardinality is at most that of the support, which is `≤ n/2`. -/
theorem levelCut_truncPos_admissible (v : V → ℝ) (τ : ℝ)
    (hmed : 2 * ((Finset.univ : Finset V).filter (fun x => τ < v x)).card ≤
      Fintype.card V) {t : ℝ} (ht : 0 ≤ t) :
    2 * (levelCut (fun x => (truncPos v τ x) ^ 2) t).card ≤ Fintype.card V := by
  have hsub := levelCut_truncPos_sq_subset v τ ht
  have hcard : (levelCut (fun x => (truncPos v τ x) ^ 2) t).card ≤
      ((Finset.univ : Finset V).filter (fun x => τ < v x)).card :=
    Finset.card_le_card hsub
  omega

omit [Fintype V] [DecidableEq V] in
/-- The lower truncation is positive exactly below the threshold:
`0 < truncNeg v τ x` iff `v x < τ`. -/
theorem truncNeg_pos_iff (v : V → ℝ) (τ : ℝ) (x : V) :
    0 < truncNeg v τ x ↔ v x < τ := by
  rw [truncNeg_eq_truncPos, truncPos_pos_iff]; constructor <;> intro h <;> linarith

/-- The support of the lower-truncated square sits below the threshold:
`{x : (truncNeg v τ x)² > t} ⊆ {x : v x < τ}` for `t ≥ 0`. -/
theorem levelCut_truncNeg_sq_subset (v : V → ℝ) (τ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    levelCut (fun x => (truncNeg v τ x) ^ 2) t ⊆
      (Finset.univ : Finset V).filter (fun x => v x < τ) := by
  intro x hx
  rw [mem_levelCut] at hx
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ x, ?_⟩
  rw [← truncNeg_pos_iff v τ x]
  by_contra hxle
  push Not at hxle
  have : truncNeg v τ x = 0 := le_antisymm hxle (truncNeg_nonneg v τ x)
  rw [this] at hx; simp at hx; linarith

/-- **Admissibility from the lower median.**  If `2·|{v < τ}| ≤ n`, every level cut
of the lower-truncated square is admissible. -/
theorem levelCut_truncNeg_admissible (v : V → ℝ) (τ : ℝ)
    (hmed : 2 * ((Finset.univ : Finset V).filter (fun x => v x < τ)).card ≤
      Fintype.card V) {t : ℝ} (ht : 0 ≤ t) :
    2 * (levelCut (fun x => (truncNeg v τ x) ^ 2) t).card ≤ Fintype.card V := by
  have hsub := levelCut_truncNeg_sq_subset v τ ht
  have hcard : (levelCut (fun x => (truncNeg v τ x) ^ 2) t).card ≤
      ((Finset.univ : Finset V).filter (fun x => v x < τ)).card :=
    Finset.card_le_card hsub
  omega

/-- **The two-sided weighted Dirichlet sum split.**  For nonnegative weights, the
Dirichlet sums of the two truncations add to at most that of the original:

  `∑ p, a p·(y₊diff)² + ∑ p, a p·(y₋diff)² ≤ ∑ p, a p·(v diff)²`.

Summed per-edge `truncPos_truncNeg_sub_sq_add_le` against nonnegative weights. -/
theorem sum_weighted_truncPos_truncNeg_dirichlet_le {ι : Type*} [Fintype ι]
    (a : ι × ι → ℝ) (ha : ∀ p, 0 ≤ a p) (v : ι → ℝ) (τ : ℝ) :
    (∑ p : ι × ι, a p * (truncPos v τ p.1 - truncPos v τ p.2) ^ 2) +
      (∑ p : ι × ι, a p * (truncNeg v τ p.1 - truncNeg v τ p.2) ^ 2) ≤
      ∑ p : ι × ι, a p * (v p.1 - v p.2) ^ 2 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (truncPos_truncNeg_sub_sq_add_le v τ p.1 p.2) (ha p)

/-- **The two-sided mass split.**  `∑ x, (y₊ x)² + ∑ x, (y₋ x)² = ∑ x, (v x − τ)²`.
Summed per-vertex `truncPos_truncNeg_sq_add`. -/
theorem sum_truncPos_truncNeg_sq_add {ι : Type*} [Fintype ι] (v : ι → ℝ) (τ : ℝ) :
    (∑ x, (truncPos v τ x) ^ 2) + (∑ x, (truncNeg v τ x) ^ 2) =
      ∑ x, (v x - τ) ^ 2 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  exact truncPos_truncNeg_sq_add v τ x

end ConstraintGraph
end
end PCP.Dinur
