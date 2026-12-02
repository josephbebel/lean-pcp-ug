import UniqueGames.DKKMS.Reduction.FlatEdge
import UniqueGames.DKKMS.Completeness.Counting
import Grassmann.Counting.GrCard
import UniqueGames.DKKMS.Reduction.EqSpaceMeet

/-!
# DKKMS Section 4.2: the `A`-side condition `L ∩ H_U = {0}` is generic

In Section 4.2 of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), "Towards a proof of the 2-to-1 Games
Conjecture?", the left vertex set is `A = {(U,L) | U ∈ 𝒰, L ∈ Gr(X_U,ℓ), L ∩ H_U = {0}}`, but the
edge distribution does not condition on the last clause: it draws `L' ∈ Gr(X_V, ℓ-1)` and then
`L ⊇ L'` inside `Gr(X_U, ℓ)`, and nothing there forbids `L ∩ H_U ≠ {0}`.  This file proves that
these draws carry vanishing mass (`graphExp_badFun_le`), so the paper's implicit conditioning is
harmless.  `ThreeLin.badEdgeWeight_small` (in `UniqueGames.DKKMS.Reduction.UnfoldedGame`) is the
resulting bound, used to construct `G_folded`.

## The estimate

Fix a legitimate `k`-tuple `U` and a valid restriction, and let `m` be the number of equations of
`U` the restriction keeps whole, so that `dim X_V = |V| = 2m + k` and `dim (H_U ∩ X_V) = m`
(`UniqueGames.DKKMS.Reduction.EqSpaceMeet`), while `dim X_U = 3k` and `dim H_U = k`.  Split the bad
event by where the offending vector sits.

* **`L'` already meets `H_U`.**  Then `L'` meets `H_U ∩ X_V`, an `m`-dimensional subspace of the
  `(2m+k)`-dimensional `X_V`, so `density_meetsWithin_le` bounds the probability by
  `2^{m+ℓ}/2^{2m+k} ≤ 2^ℓ/2^k` (`avgOn_zoomB_bad_le`).
* **`L'` misses `H_U` but `L` meets it.**  Then `L = L' ⊕ ⟨v⟩` for one of the `2^k - 1` nonzero
  vectors of `H_U` (`card_meets_above_le`), out of `|Zoom[L', X_U]| = 2^{3k-ℓ+1} - 1 ≥ 2^{2k}`
  spaces, giving `1/2^k` (`avgOn_zoomA_bad_le`).

Adding, every `(U, restriction)` contributes at most `2^{ℓ+1}/2^k`, and the draws of `U` and of
the restriction are probability averages, so the total bad mass is at most `2^{ℓ+1}/2^k`.
`badEdgeWeight_small` states the weaker bound `2^{ℓ+2}/2^k`.

The paper does not state this estimate.
-/

noncomputable section

namespace UniqueGames.DKKMS


open scoped BigOperators
open Boolean

/-! ## Two generic facts about `avgOn` and `wexp` -/

/-- A uniform average of a function bounded by a nonnegative constant is bounded by it.  The
nonnegativity is needed because the average over the empty set is `0`. -/
theorem avgOn_le_const {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ x ∈ s, f x ≤ c) : Probability.avgOn s f ≤ c := by
  classical
  unfold Probability.avgOn
  by_cases hcard : s.card = 0
  · rw [dite_eq_left hcard]; exact hc
  · have hpos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hcard
    rw [dite_eq_right hcard, div_le_iff₀ hpos]
    calc ∑ x ∈ s, f x ≤ ∑ _x ∈ s, c := Finset.sum_le_sum h
      _ = c * (s.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Uniform averages are additive in the integrand. -/
theorem avgOn_add {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℝ) :
    Probability.avgOn s (fun x => f x + g x) = Probability.avgOn s f + Probability.avgOn s g := by
  classical
  unfold Probability.avgOn
  by_cases hcard : s.card = 0
  · rw [dite_eq_left hcard, dite_eq_left hcard, dite_eq_left hcard, add_zero]
  · rw [dite_eq_right hcard, dite_eq_right hcard, dite_eq_right hcard, ← add_div, Finset.sum_add_distrib]

/-- A weighted expectation is bounded by a nonnegative constant as soon as the bound holds
wherever the weight is nonzero.  `restrictionFinset` contains every choice function, including
invalid ones, and those carry weight `0`; this is why `ValidRestriction` may be assumed when
bounding the restriction average. -/
theorem wexp_le_of_weight_ne_zero {α : Type*} {s : Finset α} {w f : α → ℝ} {c : ℝ}
    (hw : IsProbWeight s w) (h : ∀ x ∈ s, w x ≠ 0 → f x ≤ c) :
    wexp s w f ≤ c := by
  have hstep : ∀ x ∈ s, w x * f x ≤ w x * c := by
    intro x hx
    by_cases hwx : w x = 0
    · rw [hwx, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (h x hx hwx) (hw.nonneg x hx)
  calc wexp s w f ≤ ∑ x ∈ s, w x * c := Finset.sum_le_sum hstep
    _ = c := by rw [← Finset.sum_mul, hw.total, one_mul]

namespace ThreeLin
open Grassmann

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]
variable {inst : ThreeLin ι E} {ell k : ℕ}
variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

/-! ## The bad-event integrand -/

open Boolean Grassmann
open Classical in
/-- The `{0,1}` indicator of the paper's failed `A`-side condition, as an integrand for
`graphExp`.  It depends only on `U` and on the left subspace `L`. -/
def badFun (inst : ThreeLin ι E) (ell : ℕ) :
    Finset E → GrVertex ell (Space ι) → GrVertex (ell - 1) (Space ι) → ℝ :=
  fun U L _ => if (L : Submodule F2 (Space ι)) ⊓ inst.eqSpace U ≠ ⊥ then 1 else 0

open Grassmann Boolean
omit [Fintype ι] [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
theorem badFun_nonneg (inst : ThreeLin ι E) (ell : ℕ) (U : Finset E) (L : GrVertex ell (Space ι))
    (Lp : GrVertex (ell - 1) (Space ι)) : 0 ≤ badFun inst ell U L Lp := by
  rw [badFun]; split <;> norm_num

open Grassmann
omit [Fintype ι] [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
theorem badFun_le_one (inst : ThreeLin ι E) (ell : ℕ) (U : Finset E) (L : GrVertex ell (Space ι))
    (Lp : GrVertex (ell - 1) (Space ι)) : badFun inst ell U L Lp ≤ 1 := by
  rw [badFun]; split <;> norm_num

/-! ## Once `L'` misses `H_U`, few `L ⊇ L'` meet it -/

open Grassmann Boolean
omit [DecidableEq E] in
open Classical in
/-- **The inner average.**  If `L' ∩ H_U = {0}` and `L' ⊆ X_U`, then a bad `L ∈ Zoom[L', X_U]`
is `L' ⊕ ⟨v⟩` for one of the `2^k - 1` nonzero `v ∈ H_U`, while the window itself has
`2^{3k-ℓ+1} - 1 ≥ 2^{2k}` members.  Hence the density is at most `1/2^k`. -/
theorem avgOn_zoomA_bad_le {U : Finset E} (hU : inst.Legit U) (hk : U.card = k)
    (hell1 : 1 ≤ ell) (hellk : ell ≤ k) {Lp : GrVertex (ell - 1) (Space ι)}
    (hLpU : (Lp : Submodule F2 (Space ι)) ≤ inst.varSpace U)
    (hLp : (Lp : Submodule F2 (Space ι)) ⊓ inst.eqSpace U = ⊥) :
    Probability.avgOn (zoom ell (Lp : Submodule F2 (Space ι)) (inst.varSpace U))
        (fun L => badFun inst ell U L Lp) ≤ 1 / 2 ^ k := by
  classical
  set W := inst.varSpace U with hW
  set H := inst.eqSpace U with hH
  -- the two cardinalities
  have hnum : ((zoom ell (Lp : Submodule F2 (Space ι)) W).filter
      fun L : GrVertex ell (Space ι) => (L : Submodule F2 (Space ι)) ⊓ H ≠ ⊥).card
      ≤ 2 ^ k - 1 := by
    refine card_meets_above_le hLp ?_ Lp.2 (by omega)
    rw [hH, finrank_eqSpace hU, hk]
  have hWrank : Module.finrank F2 W = 3 * k := by rw [hW, finrank_varSpace hU, hk]
  have hden : (zoom ell (Lp : Submodule F2 (Space ι)) W).card
      = 2 ^ (3 * k - (ell - 1)) - 1 := by
    rw [card_zoom_eq_grCard hLpU Lp.2 (by omega), hWrank]
    have : ell - (ell - 1) = 1 := by omega
    rw [this, grCard_one]
  simp only [badFun]
  rw [avgOn_indicator]
  have hdenR : (2 : ℝ) ^ (2 * k) ≤ ((zoom ell (Lp : Submodule F2 (Space ι)) W).card : ℝ) := by
    rw [hden, Grassmann.Counting.cast_two_pow_sub_one]
    have h1 : (2 : ℝ) ^ (2 * k + 1) ≤ (2 : ℝ) ^ (3 * k - (ell - 1)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := one_le_pow₀ (by norm_num)
    rw [pow_succ] at h1
    linarith
  have hdenpos : (0 : ℝ) < ((zoom ell (Lp : Submodule F2 (Space ι)) W).card : ℝ) :=
    lt_of_lt_of_le (by positivity) hdenR
  rw [div_le_div_iff₀ hdenpos (by positivity)]
  have hnumR : (((zoom ell (Lp : Submodule F2 (Space ι)) W).filter
      fun L : GrVertex ell (Space ι) => (L : Submodule F2 (Space ι)) ⊓ H ≠ ⊥).card : ℝ)
      ≤ (2 : ℝ) ^ k := by
    have hc := (Nat.cast_le (α := ℝ)).2 hnum
    rw [Grassmann.Counting.cast_two_pow_sub_one k] at hc
    linarith
  calc (((zoom ell (Lp : Submodule F2 (Space ι)) W).filter
        fun L : GrVertex ell (Space ι) => (L : Submodule F2 (Space ι)) ⊓ H ≠ ⊥).card : ℝ)
        * (2 : ℝ) ^ k
      ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
        exact mul_le_mul_of_nonneg_right hnumR (by positivity)
    _ = (2 : ℝ) ^ (2 * k) := by rw [← pow_add]; ring_nf
    _ ≤ 1 * ((zoom ell (Lp : Submodule F2 (Space ι)) W).card : ℝ) := by
        rw [one_mul]; exact hdenR

/-! ## Few `L'` meet `H_U` at all -/

open Boolean
open Classical in
/-- **The outer density.**  `L'` is uniform in `Gr(X_V, ℓ-1)`, and meeting `H_U` means meeting
`H_U ∩ X_V`, which has dimension `m` inside the `(2m+k)`-dimensional `X_V`.  So the probability is
at most `2^{m+ℓ}/2^{2m+k} ≤ 2^ℓ/2^k`. -/
theorem avgOn_zoomB_bad_le {U : Finset E} {c : Restriction ι E} (hU : inst.Legit U)
    (hk : U.card = k) (hc : ValidRestriction inst U c) (hell1 : 1 ≤ ell) (hellk : ell ≤ k) :
    Probability.avgOn (zoom (ell - 1) (⊥ : Submodule F2 (Space ι))
        (coordSpace (restrictVars inst U c)))
        (fun Lp => if (Lp : Submodule F2 (Space ι)) ⊓ inst.eqSpace U ≠ ⊥ then (1 : ℝ) else 0)
      ≤ 2 ^ ell / 2 ^ k := by
  classical
  set m := (wholeSet U c).card with hm
  set W := coordSpace (restrictVars inst U c) with hW
  have hWrank : Module.finrank F2 W = 2 * m + k := by
    rw [hW, finrank_coordSpace, card_restrictVars_eq hU hc, hm, hk]
  have hdim : Module.finrank F2 ↥(inst.eqSpace U ⊓ W) = m := by
    rw [hW, hm]
    exact finrank_eqSpace_inf_coordSpace hU hc
  have hle : ell - 1 ≤ Module.finrank F2 W := by rw [hWrank]; omega
  have hbase := density_meetsWithin_le' (V := Space ι) (ell := ell - 1) (h := m) (W := W)
    (H := inst.eqSpace U) hdim hle
  rw [avgOn_indicator]
  refine le_trans (le_of_eq ?_) (le_trans hbase ?_)
  · rfl
  · rw [hWrank]
    have hnum : m + (ell - 1) + 1 = m + ell := by omega
    rw [hnum, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

/-! ## Assembling the bound -/

open Boolean
open Classical in
/-- **The bad mass at a fixed tuple and valid restriction** is at most `2^{ℓ+1}/2^k`: the two
cases contribute `2^ℓ/2^k` and `1/2^k`. -/
theorem subspaceExp_badFun_le {U : Finset E} {c : Restriction ι E} (hU : inst.Legit U)
    (hk : U.card = k) (hc : ValidRestriction inst U c) (hell1 : 1 ≤ ell) (hellk : ell ≤ k) :
    subspaceExp inst ell U (restrictVars inst U c) (badFun inst ell U)
      ≤ 2 ^ (ell + 1) / 2 ^ k := by
  classical
  set W := coordSpace (restrictVars inst U c) with hW
  -- pointwise bound on the inner average
  have hpt : ∀ Lp ∈ zoom (ell - 1) (⊥ : Submodule F2 (Space ι)) W,
      Probability.avgOn (zoom ell (Lp : Submodule F2 (Space ι)) (inst.varSpace U))
          (fun L => badFun inst ell U L Lp)
        ≤ (if (Lp : Submodule F2 (Space ι)) ⊓ inst.eqSpace U ≠ ⊥ then (1 : ℝ) else 0)
            + 1 / 2 ^ k := by
    intro Lp hLp
    have hLpW : (Lp : Submodule F2 (Space ι)) ≤ W := (mem_zoom.1 hLp).2
    have hLpU : (Lp : Submodule F2 (Space ι)) ≤ inst.varSpace U :=
      le_trans hLpW (by rw [hW]; exact coordSpace_restrictVars_le hc)
    by_cases hbad : (Lp : Submodule F2 (Space ι)) ⊓ inst.eqSpace U ≠ ⊥
    · rw [ite_eq_left hbad]
      have h1 : Probability.avgOn (zoom ell (Lp : Submodule F2 (Space ι)) (inst.varSpace U))
          (fun L => badFun inst ell U L Lp) ≤ 1 :=
        avgOn_le_const (by norm_num) fun L _ => badFun_le_one inst ell U L Lp
      have : (0 : ℝ) ≤ 1 / 2 ^ k := by positivity
      linarith
    · rw [ite_eq_right hbad, zero_add]
      exact avgOn_zoomA_bad_le hU hk hell1 hellk hLpU (not_not.1 hbad)
  calc subspaceExp inst ell U (restrictVars inst U c) (badFun inst ell U)
      ≤ Probability.avgOn (zoom (ell - 1) (⊥ : Submodule F2 (Space ι)) W)
          (fun Lp => (if (Lp : Submodule F2 (Space ι)) ⊓ inst.eqSpace U ≠ ⊥ then (1 : ℝ) else 0)
            + 1 / 2 ^ k) := avgOn_le_avgOn _ hpt
    _ = Probability.avgOn (zoom (ell - 1) (⊥ : Submodule F2 (Space ι)) W)
          (fun Lp => if (Lp : Submodule F2 (Space ι)) ⊓ inst.eqSpace U ≠ ⊥ then (1 : ℝ) else 0)
        + Probability.avgOn (zoom (ell - 1) (⊥ : Submodule F2 (Space ι)) W)
          (fun _ => 1 / 2 ^ k) := avgOn_add _ _ _
    _ ≤ 2 ^ ell / 2 ^ k + 1 / 2 ^ k := by
        refine add_le_add (avgOn_zoomB_bad_le hU hk hc hell1 hellk)
          (avgOn_le_const (by positivity) fun _ _ => le_rfl)
    _ ≤ 2 ^ (ell + 1) / 2 ^ k := by
        have heq : (2 : ℝ) ^ ell / 2 ^ k + 1 / 2 ^ k = (2 ^ ell + 1) / 2 ^ k := by ring
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ell := one_le_pow₀ (by norm_num)
        rw [heq, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) k]

open Classical in
/-- The bad mass at a fixed legitimate tuple, after the `β`-weighted average over restrictions, is
at most `2^{ℓ+1}/2^k`.  Invalid restrictions carry weight `0`, which is why `ValidRestriction` may
be assumed. -/
theorem edgeExp_badFun_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {U : Finset E} (hU : inst.Legit U)
    (hk : U.card = k) (hell1 : 1 ≤ ell) (hellk : ell ≤ k) :
    edgeExp inst β ell U (badFun inst ell U) ≤ 2 ^ (ell + 1) / 2 ^ k := by
  classical
  refine wexp_le_of_weight_ne_zero (isProbWeight_restrictionWeight h0 h1 U) fun p _ hp => ?_
  exact subspaceExp_badFun_le hU hk (validRestriction_of_restrictionWeight_ne_zero hp) hell1 hellk

variable [Fintype E]

open Classical in
/-- **The total bad mass is at most `2^{ℓ+1}/2^k`.**  Every legitimate tuple contributes at most
`2^{ℓ+1}/2^k`, and the draw of the tuple is a uniform average. -/
theorem graphExp_badFun_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (hell1 : 1 ≤ ell)
    (hellk : ell ≤ k) :
    graphExp inst β ell k (badFun inst ell) ≤ 2 ^ (ell + 1) / 2 ^ k := by
  classical
  refine avgOn_le_const (by positivity) fun U hU => ?_
  exact edgeExp_badFun_le h0 h1 (legit_of_mem_legitTuples hU) (card_of_mem_legitTuples hU)
    hell1 hellk

end ThreeLin

end UniqueGames.DKKMS
