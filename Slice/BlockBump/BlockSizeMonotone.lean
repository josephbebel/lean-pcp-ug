import Mathlib.Tactic
import Mathlib.Logic.Equiv.Fintype
import Slice.Profile.Identity
import Slice.BlockBump.BlockAverage
import Slice.Probability
import Slice.Card
import Slice.BlockBump.CoordinateBump

/-!
# Block bump argument: block size monotonicity

Monotonicity of `blockAvgConditional` in the block size `m` for left-compressed families,
a decomposition identity for growing the block by one, a quantitative drop bound, and the
extension to arbitrary blocks by a permutation (`exists_perm_to_canonical_block`).
Part of the block-bump argument (see `Slice.BlockBump`).
-/

namespace Slice
section
open Slice.UniqueTester
open Probability

/-! ### Composing `Fin.castLE` along `k ≤ m ≤ n` -/

/-- Composition of `Fin.castLE` along `k ≤ m ≤ n`. -/
lemma _root_.Slice.UniqueTester.castLE_castLE
    {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (i : Fin k) :
  Fin.castLE hmn (Fin.castLE hkm i) = Fin.castLE (Nat.le_trans hkm hmn) i := by
  ext; rfl

/-! ### A general antitone-prefix inequality on `Fin` -/

/--
If `a : Fin n → ℝ` is antitone (`i ≤ j → a i ≥ a j`), then for `0 < m ≤ m' ≤ n`
the average of the first `m` values dominates the average of the first `m'` values.
The prefixes are written with `Fin.castLE`, as in `blockAvgConditional`.
-/
lemma _root_.Slice.UniqueTester.avg_prefix_antitone_cast
    {n : ℕ} (a : Fin n → ℝ)
    {m m' : ℕ} (hm_pos : 0 < m) (hmm' : m ≤ m') (hm' : m' ≤ n)
    (mono : ∀ {i j : Fin n}, i ≤ j → a i ≥ a j) :
  ( (∑ i : Fin m,  a (Fin.castLE (le_trans hmm' hm') i)) / (m : ℝ) )
  ≥
  ( (∑ i : Fin m', a (Fin.castLE hm' i)) / (m' : ℝ) ) := by
  classical
  set a' : Fin m' → ℝ := fun i => a (Fin.castLE hm' i)
  have mono' : ∀ {i j : Fin m'}, i ≤ j → a' i ≥ a' j := by
    intro i j hij
    have hij' : (Fin.castLE hm' i) ≤ (Fin.castLE hm' j) := by
      simpa using hij
    exact mono hij'
  have happly :=
    avg_prefix_ge_global_avg
      (hm := And.intro hm_pos hmm')
      (a := a') (mono := by
        intro i j hij; exact mono' hij)
  have lhs_rewrite :
    ( (∑ i : Fin m, a' (Fin.castLE (And.right (And.intro hm_pos hmm')) i)) / (m : ℝ) )
    =
    ( (∑ i : Fin m, a (Fin.castLE (le_trans hmm' hm') i)) / (m : ℝ) ) := by
    have hmm'proof : m ≤ m' := hmm'
    simp [a', castLE_castLE (hkm := hmm'proof) (hmn := hm')]
  have rhs_rewrite :
    ( (∑ i : Fin m', a' i) / (m' : ℝ) )
    =
    ( (∑ i : Fin m', a (Fin.castLE hm' i)) / (m' : ℝ) ) := rfl
  simpa [lhs_rewrite, rhs_rewrite] using happly

/-! ### Monotonicity of `blockAvgConditional` in the block size for left-compressed families -/

/--
For a left-compressed family `U` on the slice, the block average
`blockAvgConditional (indicator U) m` is **antitone in `m`**:
if `0 < m ≤ m' ≤ n`, then
```
blockAvgConditional (indicator U) m ≥ blockAvgConditional (indicator U) m'.
```
This uses `alpha_monotone` to obtain antitonicity of the conditional means.
-/
lemma _root_.Slice.UniqueTester.blockAvgConditional_antitone_in_m
    (hr : 0 < r) (hrn : r ≤ n)
    (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U)
    {m m' : ℕ} (hm_pos : 0 < m) (hmm' : m ≤ m') (hm : m ≤ n) (hm' : m' ≤ n) :
  blockAvgConditional (indicator U) m  hm
  ≥
  blockAvgConditional (indicator U) m' hm' := by
  classical
  -- the conditional means `αᵢ` are antitone by `alpha_monotone`
  set a : Fin n → ℝ := fun i => conditionalMean (indicator U) i
  have mono_a :
    ∀ {i j : Fin n}, i ≤ j → a i ≥ a j := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | hij_lt
    · rfl
    · simpa [a] using alpha_monotone (hr:=hr) (hrn:=hrn) U hLC (hij := hij_lt)
  have def_m :
    blockAvgConditional (indicator U) m hm
    = avg (fun i : Fin m => a (Fin.castLE hm i)) := rfl
  have def_m' :
    blockAvgConditional (indicator U) m' hm'
    = avg (fun i : Fin m' => a (Fin.castLE hm' i)) := rfl
  have lhs :
    avg (fun i : Fin m => a (Fin.castLE hm i))
    = (∑ i : Fin m, a (Fin.castLE hm i)) / (m : ℝ) :=
    Probability.avg_fin_eq_sum_div (g := fun i : Fin m => a (Fin.castLE hm i))
  have rhs :
    avg (fun i : Fin m' => a (Fin.castLE hm' i))
    = (∑ i : Fin m', a (Fin.castLE hm' i)) / (m' : ℝ) :=
    Probability.avg_fin_eq_sum_div (g := fun i : Fin m' => a (Fin.castLE hm' i))
  have pref_ge :=
    avg_prefix_antitone_cast
      (hm_pos := hm_pos) (hmm' := hmm') (hm' := hm') (mono := mono_a)
  simpa [def_m, def_m', lhs, rhs]

/-! ### A decomposition identity for the next block size -/

/--
**Succ decomposition for block averages (no compression needed).**

Write `α i := conditionalMean (indicator U) i`. For `m+1 ≤ n` and `m ≤ n`,
let `j_m : Fin (m+1)` be the last index. Then
```
blockAvgConditional (indicator U) (m+1) hm' =
(m * blockAvgConditional (indicator U) m hm + α(j_m cast to Fin n)) / (m+1).
```
Formally, `j_m = Fin.last m` and the cast used is `Fin.castLE hm'`.
-/
lemma _root_.Slice.UniqueTester.blockAvgConditional_succ_decompose
    (U : Finset (Slice n r))
    (m : ℕ) (hm : m ≤ n) (hm' : m+1 ≤ n) :
  let α : Fin n → ℝ := fun i => conditionalMean (indicator U) i
  blockAvgConditional (indicator U) (m+1) hm'
  =
  ( (m : ℝ) * blockAvgConditional (indicator U) m hm
    + α (Fin.castLE hm' (Fin.last m)) ) / (m+1 : ℝ) := by
  classical
  intro α
  have def_m :
    blockAvgConditional (indicator U) m hm
    = avg (fun i : Fin m => α (Fin.castLE hm i)) := rfl
  have def_m1 :
    blockAvgConditional (indicator U) (m+1) hm'
    = avg (fun i : Fin (m+1) => α (Fin.castLE hm' i)) := rfl
  have avg_m :
    avg (fun i : Fin m => α (Fin.castLE hm i))
      = (∑ i : Fin m, α (Fin.castLE hm i)) / (m : ℝ) :=
    Probability.avg_fin_eq_sum_div (g := fun i : Fin m => α (Fin.castLE hm i))
  have avg_m1 :
    avg (fun i : Fin (m+1) => α (Fin.castLE hm' i))
      = (∑ i : Fin (m+1), α (Fin.castLE hm' i)) / (m+1 : ℝ) := by
    have := Probability.avg_fin_eq_sum_div (g := fun i : Fin (m+1) => α (Fin.castLE hm' i))
    simp only [Nat.cast_add, Nat.cast_one] at this
    exact this
  -- split off the last term of the `(m+1)`-sum
  have sum_cast :
    (∑ i : Fin (m+1), α (Fin.castLE hm' i))
      =
    (∑ i : Fin m, α (Fin.castLE hm i))
      + α (Fin.castLE hm' (Fin.last m)) := by
    have :=
      Fin.sum_univ_castSucc (fun i : Fin (m+1) => α (Fin.castLE hm' i))
    have key :
      (fun i : Fin m =>
        α (Fin.castLE hm' (Fin.castSucc i)))
      =
      (fun i : Fin m =>
        α (Fin.castLE hm i)) := by
      funext i; simp [Fin.castLE_castSucc]
    simp only [key] at this
    exact this
  by_cases hm0 : m = 0
  · -- case `m = 0`: both sides are `α 0`
    subst hm0
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have : Fin.last 0 = (0 : Fin 1) := rfl
    rw [this]
    have : blockAvgConditional (indicator U) 1 hm'
         = α (Fin.castLE hm' (0 : Fin 1)) := by
      unfold blockAvgConditional α
      simp [avg, Finset.sum_singleton, Finset.univ_unique]
    rw [this, div_one]
  · -- case `m > 0`
    have hm0_real : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    calc
      blockAvgConditional (indicator U) (m+1) hm'
          = (∑ i : Fin (m+1), α (Fin.castLE hm' i)) / (m+1 : ℝ) := by
              rw [def_m1, avg_m1]
      _ = ((∑ i : Fin m, α (Fin.castLE hm i)) + α (Fin.castLE hm' (Fin.last m)))
            / (m+1 : ℝ) := by rw [sum_cast]
      _ = ( (m : ℝ) * ((∑ i : Fin m, α (Fin.castLE hm i)) / (m : ℝ))
            + α (Fin.castLE hm' (Fin.last m)) ) / (m+1 : ℝ) := by
            congr 1
            rw [mul_div_cancel₀ _ hm0_real]
      _ = ( (m : ℝ) * blockAvgConditional (indicator U) m hm
            + α (Fin.castLE hm' (Fin.last m)) ) / (m+1 : ℝ) := by
            rw [def_m, avg_m]

/-! ### A quantitative drop bound under left-compression -/

/--
**Quantitative drop bound from `m` to `m+1` (left-compressed).**

Let `α i := conditionalMean (indicator U) i`. Assume `U` is left-compressed,
so `α` is antitone (`alpha_monotone`). For `0 < m`, `m ≤ n`, `m+1 ≤ n`:
```
blockAvgConditional(1_U; m) - blockAvgConditional(1_U; m+1)
≥ ( α(m-1) - α(m) ) / (m+1),
```
where `α(m-1)` is `α` at the last index `m-1` of the `m`-block (`im1`, cast with `Fin.castLE hm`)
and `α(m)` is `α (Fin.castLE hm' (Fin.last m))` (`im`).
-/
lemma _root_.Slice.UniqueTester.blockAvgConditional_drop_ge_adjacent_gap
    (hr : 0 < r) (hrn : r ≤ n)
    (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U)
    {m : ℕ} (hm_pos : 0 < m) (hm : m ≤ n) (hm' : m+1 ≤ n) :
  let α : Fin n → ℝ := fun i => conditionalMean (indicator U) i
  let im1 : Fin n :=
    Fin.castLE hm ⟨m-1, Nat.pred_lt hm_pos.ne'⟩
  let im  : Fin n := Fin.castLE hm' (Fin.last m)
  blockAvgConditional (indicator U) m hm
  - blockAvgConditional (indicator U) (m+1) hm'
  ≥ (α im1 - α im) / (m+1 : ℝ) := by
  classical
  intro α im1 im
  set BA_m   := blockAvgConditional (indicator U) m hm
  set BA_m1  := blockAvgConditional (indicator U) (m+1) hm'
  have decomp := blockAvgConditional_succ_decompose U m hm hm'
  have monoα :
    ∀ {i j : Fin n}, i ≤ j → α i ≥ α j := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | hij_lt
    · rfl
    · exact alpha_monotone (hr:=hr) (hrn:=hrn) U hLC (hij := hij_lt)
  -- the average over the first `m` coordinates is at least `α` at the last of them, `im1`
  have avg_ge_last :
    BA_m ≥ α im1 := by
    have hsum_ge :
      (∑ i : Fin m, α (Fin.castLE hm i)) ≥ (m : ℝ) * α im1 := by
      have each_ge : ∀ i : Fin m, α (Fin.castLE hm i) ≥ α im1 := by
        intro i
        have hle : (Fin.castLE hm i) ≤ im1 := by
          have : (i : ℕ) ≤ m-1 := Nat.le_pred_of_lt i.is_lt
          exact Fin.mk_le_mk.mpr this
        exact monoα hle
      calc
        (∑ i : Fin m, α (Fin.castLE hm i))
            ≥ ∑ i : Fin m, α im1 := by
                exact Finset.sum_le_sum (fun i _ => each_ge i)
        _ = (m : ℝ) * α im1 := by
                have : (∑ _i : Fin m, α im1) = (m : ℝ) * α im1 := by
                  simp
                exact this
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hm_pos)
    have : BA_m = (∑ i : Fin m, α (Fin.castLE hm i)) / (m : ℝ) := by
      unfold BA_m blockAvgConditional
      exact Probability.avg_fin_eq_sum_div (g := fun i : Fin m => α (Fin.castLE hm i))
    calc
      BA_m = (∑ i : Fin m, α (Fin.castLE hm i)) / (m : ℝ) := this
      _ ≥ ((m : ℝ) * α im1) / (m : ℝ) := by
        apply div_le_div_of_nonneg_right hsum_ge
        exact le_of_lt (Nat.cast_pos.mpr hm_pos)
      _ = α im1 := by field_simp [hm0]
  -- the drop, written with the decomposition
  have hm1pos : 0 < (m+1 : ℝ) := by exact_mod_cast Nat.succ_pos m
  have BA_m1_expr :
    BA_m1 = ( (m : ℝ) * BA_m + α im) / (m+1 : ℝ) := by
    simpa [BA_m, BA_m1, α, im] using decomp
  -- the drop equals `(BA_m - α im)/(m+1)`
  have drop_formula :
    BA_m - BA_m1 = (BA_m - α im) / (m+1 : ℝ) := by
    have this_eq : BA_m - ((m : ℝ) * BA_m + α im) / (m+1 : ℝ)
          = ( ((m+1 : ℝ) * BA_m) / (m+1 : ℝ) - ((m : ℝ) * BA_m + α im) / (m+1 : ℝ) ) := by
      have hm1ne' : (m+1 : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      field_simp [hm1ne']
    have hm1ne : (m+1 : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    calc
      BA_m - BA_m1
          = BA_m - ((m : ℝ) * BA_m + α im) / (m+1 : ℝ) := by simp [BA_m1_expr]
      _ = ( ((m+1 : ℝ) * BA_m) - ((m : ℝ) * BA_m + α im) ) / (m+1 : ℝ) := by
            rw [this_eq, sub_div]
      _ = ( BA_m - α im ) / (m+1 : ℝ) := by
            congr 1
            ring
  -- `BA_m ≥ α im1` bounds the numerator
  have gap_nonneg : α im1 - α im ≤ BA_m - α im := by
    have h1 : α im1 ≤ BA_m := by exact avg_ge_last
    linarith
  rw [drop_formula]
  apply div_le_div_of_nonneg_right gap_nonneg
  exact le_of_lt hm1pos

/-! ## Generalization to arbitrary blocks via permutation reduction -/

/-- For any `m`-subset `A` of `Fin n` there is a permutation `σ` of `Fin n` carrying `A` onto
the initial block `{0, …, m-1}`. -/
lemma _root_.Slice.UniqueTester.exists_perm_to_canonical_block
    {n m : ℕ} (hm : m ≤ n)
    (A : Finset (Fin n)) (hA : A ∈ blocks n m) :
    ∃ σ : Equiv.Perm (Fin n),
      Finset.image σ A = block n m hm := by
  classical
  have hA_card : A.card = m := by
    simp only [mem_blocks] at hA
    exact hA.2
  have hblock_card : (block n m hm).card = m := by simp only [card_block]
  have hA_equiv : A ≃ Fin m := Finset.equivFinOfCardEq hA_card
  have hB_equiv : (block n m hm) ≃ Fin m := Finset.equivFinOfCardEq hblock_card
  let AB_equiv : A ≃ (block n m hm) := hA_equiv.trans hB_equiv.symm
  -- extend `A ≃ block n m hm` to a permutation of `Fin n`
  use Equiv.extendSubtype AB_equiv
  ext x
  simp only [Finset.mem_image]
  constructor
  · intro ⟨a, ha, hax⟩
    rw [Equiv.extendSubtype_apply_of_mem AB_equiv a ha] at hax
    rw [← hax]; exact (AB_equiv ⟨a, ha⟩).2
  · intro hx
    let preimg : A := AB_equiv.symm ⟨x, hx⟩
    use preimg.val
    constructor
    · exact preimg.2
    · rw [Equiv.extendSubtype_apply_of_mem AB_equiv preimg.val preimg.2]
      show (AB_equiv (AB_equiv.symm ⟨x, hx⟩)).val = x
      simp only [Equiv.apply_symm_apply]

end
end Slice
