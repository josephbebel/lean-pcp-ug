import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Tactic

/-!
# Frobenius eigenvalue comparisons for partitions

Defines the normalized transposition-content formula and proves its strict
monotonicity under partition majorization by finite summation by parts.
-/

namespace Slice.FKN

noncomputable section

open Finset
open scoped BigOperators

/-! ## Majorization and Frobenius's eigenvalue formula -/

/-- **Majorization of partitions**: `λ ⪰ μ` iff every prefix sum of `λ`'s parts (sorted
decreasing) dominates the corresponding prefix sum of `μ`'s. -/
def majorizes (n : ℕ) (lam mu : Nat.Partition n) : Prop :=
  ∀ i : ℕ, ((mu.parts.sort (· ≥ ·)).take i).sum ≤ ((lam.parts.sort (· ≥ ·)).take i).sum

/-- **The Frobenius eigenvalue** `c_λ = (1/(n(n-1))) ∑_i [λ_i² - (2i-1)λ_i]`, using the
`i`-th largest part of `λ` (`0` past the end of the partition). -/
def frobeniusEigenvalue (n : ℕ) (lam : Nat.Partition n) : ℝ :=
  let l : List ℕ := lam.parts.sort (· ≥ ·)
  (∑ i ∈ Finset.range n,
      ((l.getD i 0 : ℝ) ^ 2 - (2 * ((i : ℝ) + 1) - 1) * (l.getD i 0 : ℝ)))
    / ((n : ℝ) * ((n : ℝ) - 1))

/-- Regard the positive multislice weights as a partition of their total.

The order of the weights is immaterial here: `majorizes` sorts the parts before comparing
prefix sums, while `Nat.Partition.mk` only requires positivity and the total sum. -/
def weightPartition {n c : ℕ} (κ : Fin c → ℕ) (hsum : ∑ i : Fin c, κ i = n)
    (hpos : ∀ i, 0 < κ i) : Nat.Partition n :=
  Nat.Partition.mk ((Finset.univ : Finset (Fin c)).val.map κ) (by
    intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact hpos i) (by
    simpa [Fin.sum_ofFn] using hsum)

/- The following finite summation lemmas prove the strict monotonicity of the Frobenius
eigenvalue in the majorization order (`c_λ > c_μ` when `λ ≻ μ`; [DS81, Lemma 10] in the paper):
the partition parts are sorted, majorization supplies the nonnegative prefix differences, and
summation by parts exposes the strictly positive gaps between adjacent coefficients. -/

lemma frobenius_content_diff_identity (n : ℕ) (a b : ℕ → ℝ)
    (hsum : (∑ i ∈ Finset.range n, (a i - b i)) = 0) :
    (∑ i ∈ Finset.range n, (a i ^ 2 - (2 * ((i : ℝ) + 1) - 1) * a i)) -
      (∑ i ∈ Finset.range n, (b i ^ 2 - (2 * ((i : ℝ) + 1) - 1) * b i)) =
      ∑ i ∈ Finset.range (n - 1),
        ((∑ j ∈ Finset.range (i + 1), (a j - b j)) *
          ((a i + b i - (2 * ((i : ℝ) + 1) - 1)) -
            (a (i + 1) + b (i + 1) - (2 * (((i + 1 : ℕ) : ℝ) + 1) - 1)))) := by
  let K : ℕ → ℝ := fun i => a i + b i - (2 * ((i : ℝ) + 1) - 1)
  let d : ℕ → ℝ := fun i => a i - b i
  have hsum' : (∑ i ∈ Finset.range n, K i * d i) =
      - ∑ i ∈ Finset.range (n - 1),
        (K (i + 1) - K i) * (∑ j ∈ Finset.range (i + 1), d j) := by
    calc
      (∑ i ∈ Finset.range n, K i * d i) =
          ∑ i ∈ Finset.range n, K i • d i := by simp [smul_eq_mul]
      _ = K (n - 1) • (∑ i ∈ Finset.range n, d i) -
          ∑ i ∈ Finset.range (n - 1),
            (K (i + 1) - K i) • (∑ j ∈ Finset.range (i + 1), d j) :=
        Finset.sum_range_by_parts K d n
      _ = - ∑ i ∈ Finset.range (n - 1),
            (K (i + 1) - K i) * (∑ j ∈ Finset.range (i + 1), d j) := by
        have hsumd : (∑ i ∈ Finset.range n, d i) = 0 := by simpa [d] using hsum
        rw [hsumd, smul_zero]
        simp only [smul_eq_mul, zero_sub]
  calc
    _ = ∑ i ∈ Finset.range n,
          ((a i ^ 2 - (2 * ((i : ℝ) + 1) - 1) * a i) -
            (b i ^ 2 - (2 * ((i : ℝ) + 1) - 1) * b i)) :=
      (Finset.sum_sub_distrib _ _).symm
    _ = ∑ i ∈ Finset.range n, K i * d i := by
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [K, d]
      ring
    _ = - ∑ i ∈ Finset.range (n - 1),
        (K (i + 1) - K i) * (∑ j ∈ Finset.range (i + 1), d j) := hsum'
    _ = ∑ i ∈ Finset.range (n - 1),
        ((∑ j ∈ Finset.range (i + 1), d j) *
          ((a i + b i - (2 * ((i : ℝ) + 1) - 1)) -
            (a (i + 1) + b (i + 1) - (2 * (((i + 1 : ℕ) : ℝ) + 1) - 1)))) := by
      calc
        _ = ∑ i ∈ Finset.range (n - 1),
            -((K (i + 1) - K i) * (∑ j ∈ Finset.range (i + 1), d j)) :=
          (Finset.sum_neg_distrib _).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i hi
          dsimp [K]
          ring_nf

lemma frobenius_sum_range_getD_cast (l : List ℕ) (k : ℕ) :
    (∑ i ∈ Finset.range k, (l.getD i 0 : ℝ)) = (l.take k).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hk : k < l.length
    · rw [List.sum_take_succ l k hk, List.getD_eq_getElem l 0 hk]
      norm_num
    · have hk' : l.length ≤ k := Nat.le_of_not_gt hk
      rw [List.getD_eq_default l 0 hk', List.take_of_length_le hk',
        List.take_of_length_le (by omega)]
      simp

lemma frobenius_getD_antitone (l : List ℕ) (hsorted : l.Pairwise (· ≥ ·)) :
    ∀ i, l.getD (i + 1) 0 ≤ l.getD i 0 := by
  intro i
  by_cases hi : i < l.length
  · by_cases hi1 : i + 1 < l.length
    · rw [List.getD_eq_getElem l 0 hi1, List.getD_eq_getElem l 0 hi]
      exact (hsorted.rel_get_of_lt (a := ⟨i, hi⟩) (b := ⟨i + 1, hi1⟩)
        ((Fin.mk_lt_mk).2 (by omega)))
    · rw [List.getD_eq_default l 0 (Nat.le_of_not_gt hi1)]
      exact Nat.zero_le _
  · rw [List.getD_eq_default l 0 (Nat.le_of_not_gt hi),
      List.getD_eq_default l 0 (by omega)]

lemma frobenius_list_length_le_sum_of_pos (l : List ℕ) (hp : ∀ x ∈ l, 0 < x) :
    l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hp x (by simp)
    have hxs : ∀ y ∈ xs, 0 < y := by
      intro y hy
      exact hp y (by simp [hy])
    have ih' := ih hxs
    simp only [List.length_cons, List.sum_cons]
    omega

lemma frobenius_strict_prefix_of_majorizes_lists (n : ℕ) (a b : List ℕ)
    (ha : a.length ≤ n) (hb : b.length ≤ n)
    (hpa : ∀ x ∈ a, 0 < x) (hpb : ∀ x ∈ b, 0 < x)
    (hsuma : a.sum = n) (hsumb : b.sum = n)
    (hmajor : ∀ i, (b.take i).sum ≤ (a.take i).sum)
    (hne : a ≠ b) :
    ∃ i ∈ Finset.range (n - 1),
      (b.take (i + 1)).sum < (a.take (i + 1)).sum := by
  by_contra h
  push Not at h
  have hprefix_eq : ∀ k, k ≤ n →
      (b.take k).sum = (a.take k).sum := by
    intro k hk
    by_cases hk0 : k = 0
    · simp [hk0]
    by_cases hkn : k = n
    · have hka : a.length ≤ k := by omega
      have hkb : b.length ≤ k := by omega
      rw [List.take_of_length_le hka, List.take_of_length_le hkb]
      exact hsumb.trans hsuma.symm
    · have hkn' : k < n := by omega
      have hi : k - 1 < n - 1 := by omega
      have hle := hmajor k
      have hnot := h (k - 1) (Finset.mem_range.mpr hi)
      have hnot' : (a.take k).sum ≤ (b.take k).sum := by
        have hk_eq : k - 1 + 1 = k := by omega
        simpa [hk_eq] using hnot
      exact le_antisymm hle hnot'
  have hlen : a.length = b.length := by
    apply Nat.le_antisymm
    · by_contra hle
      have hlt : b.length < a.length := Nat.lt_of_not_ge hle
      have hEq0 := hprefix_eq b.length hb
      have hEq1 := hprefix_eq (b.length + 1) (by omega)
      rw [List.take_length] at hEq0
      have htake_b : b.take (b.length + 1) = b :=
        List.take_of_length_le (by omega)
      rw [htake_b] at hEq1
      have hposa : 0 < a[b.length] := hpa _ (List.getElem_mem hlt)
      rw [List.sum_take_succ a b.length hlt] at hEq1
      rw [hsumb] at hEq1
      have hprefix : (List.take b.length a).sum = n := hEq0.symm.trans hsumb
      rw [hprefix] at hEq1
      omega
    · by_contra hle
      have hlt : a.length < b.length := Nat.lt_of_not_ge hle
      have hEq0 := hprefix_eq a.length ha
      have hEq1 := hprefix_eq (a.length + 1) (by omega)
      rw [List.take_length] at hEq0
      have htake_a : a.take (a.length + 1) = a :=
        List.take_of_length_le (by omega)
      rw [htake_a] at hEq1
      have hposb : 0 < b[a.length] := hpb _ (List.getElem_mem hlt)
      rw [List.sum_take_succ b a.length hlt] at hEq1
      rw [hsuma] at hEq1
      have hprefix : (List.take a.length b).sum = n := hEq0.trans hsuma
      rw [hprefix] at hEq1
      omega
  apply hne
  apply List.ext_getElem hlen
  intro i hai hbi
  have hEq0 := hprefix_eq i (by omega)
  have hEq1 := hprefix_eq (i + 1) (by omega)
  rw [List.sum_take_succ a i hai, List.sum_take_succ b i hbi] at hEq1
  omega

lemma frobenius_content_strict_of_prefix (n : ℕ) (hn : 2 ≤ n) (a b : ℕ → ℝ)
    (hmono_a : ∀ i, i + 1 < n → a (i + 1) ≤ a i)
    (hmono_b : ∀ i, i + 1 < n → b (i + 1) ≤ b i)
    (hprefix : ∀ i, i ≤ n →
      0 ≤ ∑ j ∈ Finset.range i, (a j - b j))
    (hpositive : ∃ i ∈ Finset.range (n - 1),
      0 < ∑ j ∈ Finset.range (i + 1), (a j - b j))
    (hsum : (∑ i ∈ Finset.range n, (a i - b i)) = 0) :
    0 <
      (∑ i ∈ Finset.range n,
        (a i ^ 2 - (2 * ((i : ℝ) + 1) - 1) * a i)) -
        (∑ i ∈ Finset.range n,
          (b i ^ 2 - (2 * ((i : ℝ) + 1) - 1) * b i)) := by
  rw [frobenius_content_diff_identity n a b hsum]
  apply Finset.sum_pos'
  · intro i hi
    have hip : i + 1 ≤ n := by
      have hi' : i < n - 1 := Finset.mem_range.mp hi
      omega
    have hdp := hprefix (i + 1) hip
    have hi' : i < n - 1 := Finset.mem_range.mp hi
    have ha := hmono_a i (by omega)
    have hb := hmono_b i (by omega)
    have hcoef : 0 ≤
        (a i + b i - (2 * ((i : ℝ) + 1) - 1)) -
          (a (i + 1) + b (i + 1) -
            (2 * (((i + 1 : ℕ) : ℝ) + 1) - 1)) := by
      norm_num
      linarith
    positivity
  · rcases hpositive with ⟨i, hi, hpi⟩
    refine ⟨i, hi, ?_⟩
    have hi' : i < n - 1 := Finset.mem_range.mp hi
    have ha := hmono_a i (by omega)
    have hb := hmono_b i (by omega)
    have hcoef : 0 <
        (a i + b i - (2 * ((i : ℝ) + 1) - 1)) -
          (a (i + 1) + b (i + 1) -
            (2 * (((i + 1 : ℕ) : ℝ) + 1) - 1)) := by
      norm_num
      linarith
    exact mul_pos hpi hcoef

lemma frobeniusEigenvalue_strict_of_majorizes (n : ℕ) (hn : 2 ≤ n)
    (lam mu : Nat.Partition n) (hmajor : majorizes n lam mu) (hne : lam ≠ mu) :
    frobeniusEigenvalue n mu < frobeniusEigenvalue n lam := by
  let a : List ℕ := lam.parts.sort (· ≥ ·)
  let b : List ℕ := mu.parts.sort (· ≥ ·)
  have hsort_a : a.Pairwise (· ≥ ·) := by
    exact Multiset.pairwise_sort _ _
  have hsort_b : b.Pairwise (· ≥ ·) := by
    exact Multiset.pairwise_sort _ _
  have hpos_a : ∀ x ∈ a, 0 < x := by
    intro x hx
    have hsort := Multiset.sort_eq lam.parts (· ≥ ·)
    have hx' : x ∈ lam.parts := by
      rw [← hsort]
      exact hx
    exact lam.parts_pos hx'
  have hpos_b : ∀ x ∈ b, 0 < x := by
    intro x hx
    have hsort := Multiset.sort_eq mu.parts (· ≥ ·)
    have hx' : x ∈ mu.parts := by
      rw [← hsort]
      exact hx
    exact mu.parts_pos hx'
  have hsum_a : a.sum = n := by
    have hs := Multiset.sort_eq lam.parts (· ≥ ·)
    calc
      a.sum = (a : Multiset ℕ).sum := by simp
      _ = lam.parts.sum := by rw [hs]
      _ = n := lam.parts_sum
  have hsum_b : b.sum = n := by
    have hs := Multiset.sort_eq mu.parts (· ≥ ·)
    calc
      b.sum = (b : Multiset ℕ).sum := by simp
      _ = mu.parts.sum := by rw [hs]
      _ = n := mu.parts_sum
  have hlen_a : a.length ≤ n :=
    frobenius_list_length_le_sum_of_pos a hpos_a |>.trans_eq hsum_a
  have hlen_b : b.length ≤ n :=
    frobenius_list_length_le_sum_of_pos b hpos_b |>.trans_eq hsum_b
  have hmajor' : ∀ i, (b.take i).sum ≤ (a.take i).sum := by
    intro i
    simpa [a, b] using hmajor i
  have hlist_ne : a ≠ b := by
    intro hab
    apply hne
    apply Nat.Partition.ext
    have hsa := Multiset.sort_eq lam.parts (· ≥ ·)
    have hsb := Multiset.sort_eq mu.parts (· ≥ ·)
    calc
      lam.parts = (a : Multiset ℕ) := by simp [a]
      _ = (b : Multiset ℕ) := congrArg (fun l : List ℕ => (l : Multiset ℕ)) hab
      _ = mu.parts := by simp [b]
  obtain ⟨i, hi, hstrict⟩ :=
    frobenius_strict_prefix_of_majorizes_lists n a b hlen_a hlen_b
      hpos_a hpos_b hsum_a hsum_b hmajor' hlist_ne
  let ar : ℕ → ℝ := fun i => (a.getD i 0 : ℝ)
  let br : ℕ → ℝ := fun i => (b.getD i 0 : ℝ)
  have hmono_a : ∀ i, i + 1 < n → ar (i + 1) ≤ ar i := by
    intro i _
    have h := frobenius_getD_antitone a hsort_a i
    dsimp [ar]
    exact_mod_cast h
  have hmono_b : ∀ i, i + 1 < n → br (i + 1) ≤ br i := by
    intro i _
    have h := frobenius_getD_antitone b hsort_b i
    dsimp [br]
    exact_mod_cast h
  have hprefix' : ∀ k, k ≤ n → 0 ≤
      ∑ j ∈ Finset.range k, (ar j - br j) := by
    intro k hk
    dsimp [ar, br]
    rw [Finset.sum_sub_distrib]
    rw [frobenius_sum_range_getD_cast, frobenius_sum_range_getD_cast]
    have hle := hmajor' k
    have hleR : ((b.take k).sum : ℝ) ≤ (a.take k).sum := by exact_mod_cast hle
    linarith
  have hpositive : 0 < ∑ j ∈ Finset.range (i + 1), (ar j - br j) := by
    dsimp [ar, br]
    rw [Finset.sum_sub_distrib]
    rw [frobenius_sum_range_getD_cast, frobenius_sum_range_getD_cast]
    have hlt := hstrict
    have hltR : ((b.take (i + 1)).sum : ℝ) < (a.take (i + 1)).sum := by
      exact_mod_cast hlt
    linarith
  have hsum : (∑ j ∈ Finset.range n, (ar j - br j)) = 0 := by
    dsimp [ar, br]
    rw [Finset.sum_sub_distrib]
    rw [frobenius_sum_range_getD_cast, frobenius_sum_range_getD_cast]
    rw [List.take_of_length_le hlen_a, List.take_of_length_le hlen_b]
    norm_num [hsum_a, hsum_b]
  have hnum := frobenius_content_strict_of_prefix n hn ar br hmono_a hmono_b hprefix'
    ⟨i, hi, hpositive⟩ hsum
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1R : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    linarith
  have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hnR hn1R
  rw [frobeniusEigenvalue, frobeniusEigenvalue]
  dsimp [a, b, ar, br] at hnum ⊢
  apply (div_lt_div_iff_of_pos_right hden).2
  linarith

/-- The partition `(n-1, 1)`. Together with `(n)` it gives the top of the Frobenius spectrum: it
is the unique partition directly below `(n)` in the majorization order. -/
def secondPartition (n : ℕ) (hn : 2 ≤ n) : Nat.Partition n :=
  { parts := {n - 1, 1}
    parts_pos := by simp [show 0 < n - 1 by omega]
    parts_sum := by simp; omega }

lemma sort_secondPartition (n : ℕ) (hn : 2 ≤ n) :
    (secondPartition n hn).parts.sort (· ≥ ·) = [n - 1, 1] := by
  change ({n - 1, 1} : Multiset ℕ).sort (· ≥ ·) = [n - 1, 1]
  change ((n - 1) ::ₘ ({1} : Multiset ℕ)).sort (· ≥ ·) = [n - 1, 1]
  rw [Multiset.sort_cons]
  · simp
  · intro b hb
    simp at hb
    subst b
    omega

/- These finite sums evaluate the first one or two entries of a sorted partition.  The zero
  fallback is harmless because the Frobenius summands vanish there; retaining it explicitly keeps
  the identities valid for arbitrary functions used by the eigenvalue calculation. -/
lemma sum_getD_singleton (n a : ℕ) (hn : 0 < n) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i, f i 0 = 0) :
    (∑ i ∈ Finset.range n, f i (([a] : List ℕ).getD i 0)) = f 0 a := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi hne
    have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hne
    have hlen : ([a] : List ℕ).length ≤ i := by simp; omega
    rw [List.getD_eq_default _ _ hlen]
    exact hf i
  · intro hzero
    exact (hzero (Finset.mem_range.mpr hn)).elim

lemma sum_getD_pair (n a b : ℕ) (hn : 2 ≤ n) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i, f i 0 = 0) :
    (∑ i ∈ Finset.range n, f i (([a, b] : List ℕ).getD i 0)) = f 0 a + f 1 b := by
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range n := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (by omega)
  have hzero : ∀ i ∈ Finset.range n, i ∉ ({0, 1} : Finset ℕ) →
      f i (([a, b] : List ℕ).getD i 0) = 0 := by
    intro i hi hnot
    have hi2 : 2 ≤ i := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      omega
    have hlen : ([a, b] : List ℕ).length ≤ i := by simp; omega
    rw [List.getD_eq_default _ _ hlen]
    exact hf i
  have hsum := Finset.sum_subset hsub hzero
  rw [← hsum]
  simp

lemma frobeniusEigenvalue_top (n : ℕ) (hn : 2 ≤ n) :
    frobeniusEigenvalue n (Nat.Partition.indiscrete n) = 1 := by
  have hsort : (Nat.Partition.indiscrete n).parts.sort (· ≥ ·) = [n] := by
    simp [Nat.Partition.indiscrete_parts, Nat.ne_of_gt (show 0 < n by omega)]
  rw [frobeniusEigenvalue, hsort]
  dsimp only
  have hsum1 := sum_getD_singleton n n (by omega)
    (fun i a => (a : ℝ) ^ 2) (by simp)
  have hsum2 := sum_getD_singleton n n (by omega)
    (fun i a => (2 * ((i : ℝ) + 1) - 1) * (a : ℝ)) (by simp)
  rw [Finset.sum_sub_distrib, hsum1, hsum2]
  norm_num
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hn1R : (n : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    linarith
  field_simp [hnR, hn1R]

lemma frobeniusEigenvalue_second (n : ℕ) (hn : 2 ≤ n) :
    frobeniusEigenvalue n (secondPartition n hn) = (n - 3 : ℝ) / (n - 1) := by
  rw [frobeniusEigenvalue, sort_secondPartition n hn]
  dsimp only
  have hsum1 := sum_getD_pair n (n - 1) 1 hn
    (fun i a => (a : ℝ) ^ 2) (by simp)
  have hsum2 := sum_getD_pair n (n - 1) 1 hn
    (fun i a => (2 * ((i : ℝ) + 1) - 1) * (a : ℝ)) (by simp)
  rw [Finset.sum_sub_distrib, hsum1, hsum2]
  rw [Nat.cast_sub (by omega)]
  field_simp
  ring

lemma list_pos_sum_zero (l : List ℕ) (hp : ∀ x ∈ l, 0 < x)
    (hs : l.sum = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons a t =>
      have ha := hp a (by simp)
      simp at hs
      omega

lemma majorizes_top (n : ℕ) (hn : 0 < n) (lam : Nat.Partition n) :
    majorizes n (Nat.Partition.indiscrete n) lam := by
  intro i
  let l := lam.parts.sort (· ≥ ·)
  have hsum : l.sum = n := by
    have hs := Multiset.sort_eq lam.parts (· ≥ ·)
    calc
      l.sum = (l : Multiset ℕ).sum := by simp
      _ = lam.parts.sum := by rw [hs]
      _ = n := lam.parts_sum
  have hpos : ∀ x ∈ l, 0 ≤ x := by
    intro x hx
    exact Nat.zero_le x
  have hprefix : (l.take i).sum ≤ l.sum :=
    List.Sublist.sum_le_sum (List.take_sublist i l) (by
      intro x hx
      exact hpos x hx)
  have htopSort : (Nat.Partition.indiscrete n).parts.sort (· ≥ ·) = [n] := by
    simp [Nat.Partition.indiscrete_parts, Nat.ne_of_gt hn]
  rw [htopSort]
  by_cases hi0 : i = 0
  · simp [hi0]
  have htake : ([n] : List ℕ).take i = [n] := by
    rw [List.take_eq_self_iff]
    simp
    omega
  rw [htake]
  simpa [hsum] using hprefix

lemma head_le_of_not_top (n : ℕ) (hn : 0 < n) (lam : Nat.Partition n)
    (hnot : lam ≠ Nat.Partition.indiscrete n) :
    (lam.parts.sort (· ≥ ·)).getD 0 0 ≤ n - 1 := by
  let l := lam.parts.sort (· ≥ ·)
  have hlne : l ≠ [] := by
    intro hnil
    have hp : lam.parts = 0 := by
      have hs := Multiset.sort_eq lam.parts (· ≥ ·)
      simpa [l, hnil] using hs.symm
    have hn0 : n = 0 := by
      have hs := lam.parts_sum
      simpa [hp] using hs.symm
    omega
  obtain ⟨a, r, hL⟩ := List.exists_cons_of_ne_nil hlne
  have ha_pos : 0 < a := by
    apply lam.parts_pos
    have hmem : a ∈ l := by simp [hL]
    exact (Multiset.mem_sort (s := lam.parts) (r := (· ≥ ·))).mp
      (by simpa [l] using hmem)
  have hparts : ((a :: r : List ℕ) : Multiset ℕ) = lam.parts := by
    have hs := Multiset.sort_eq lam.parts (· ≥ ·)
    simpa [l, hL] using hs
  have hsum : (a :: r).sum = n := by
    calc
      (a :: r).sum = ((a :: r : List ℕ) : Multiset ℕ).sum := by simp
      _ = lam.parts.sum := by rw [hparts]
      _ = n := lam.parts_sum
  have hsum' : a + r.sum = n := by simpa using hsum
  have ha_le : a ≤ n - 1 := by
    by_contra hle
    have han : n - 1 ≤ a := by omega
    have han' : a = n := by omega
    have hr0 : r.sum = 0 := by omega
    have hrnil : r = [] := list_pos_sum_zero r (by
      intro x hx
      apply lam.parts_pos
      apply (Multiset.mem_sort (s := lam.parts) (r := (· ≥ ·))).mp
      simpa [l, hL] using (show x ∈ a :: r by simp [hx])) hr0
    have hparts' : lam.parts = {n} := by
      rw [← hparts, hrnil, han']
      simp
    apply hnot
    apply Nat.Partition.ext
    simpa [Nat.Partition.indiscrete_parts, Nat.ne_of_gt hn] using hparts'
  simpa [l, hL] using ha_le

lemma majorizes_second_of_not_top (n : ℕ) (hn : 2 ≤ n) (lam : Nat.Partition n)
    (hnot : lam ≠ Nat.Partition.indiscrete n) :
    majorizes n (secondPartition n hn) lam := by
  intro i
  let l := lam.parts.sort (· ≥ ·)
  have hsum : l.sum = n := by
    have hs := Multiset.sort_eq lam.parts (· ≥ ·)
    calc
      l.sum = (l : Multiset ℕ).sum := by simp
      _ = lam.parts.sum := by rw [hs]
      _ = n := lam.parts_sum
  have hpos : ∀ x ∈ l, 0 ≤ x := by
    intro x hx
    exact Nat.zero_le x
  have hhead := head_le_of_not_top n (by omega) lam hnot
  have hsecondSort : (secondPartition n hn).parts.sort (· ≥ ·) = [n - 1, 1] :=
    sort_secondPartition n hn
  rw [hsecondSort]
  by_cases hi0 : i = 0
  · simp [hi0]
  by_cases hi1 : i = 1
  · simp [hi1]
    have hhead' : (l.take 1).sum ≤ n - 1 := by
      change l.getD 0 0 ≤ n - 1 at hhead
      cases hlcase : l with
      | nil => simp [hlcase] at hhead ⊢
      | cons a r => simpa [hlcase] using hhead
    exact hhead'
  have hi2 : 2 ≤ i := by omega
  have htake := List.take_sublist i l
  have hprefix : (l.take i).sum ≤ l.sum :=
    List.Sublist.sum_le_sum htake (by
      intro x hx
      exact hpos x hx)
  have hsecond_take : ([n - 1, 1] : List ℕ).take i = [n - 1, 1] := by
    rw [List.take_eq_self_iff]
    simp
    omega
  change (l.take i).sum ≤ (([n - 1, 1] : List ℕ).take i).sum
  have hnsub : n - 1 + 1 = n := by omega
  simpa [hsecond_take, hnsub, hsum] using hprefix

/-- The partition `(n-2, 2)`, the first partition below `(n)` and `(n-1, 1)` in the majorization
order. Every other partition is majorized by it, which gives the spectral gap used in the
stability argument (Lemma 4.1). -/
def thirdPartition (n : ℕ) (hn : 4 ≤ n) : Nat.Partition n :=
  { parts := {n - 2, 2}
    parts_pos := by simp [show 0 < n - 2 by omega]
    parts_sum := by simp; omega }

lemma sort_thirdPartition (n : ℕ) (hn : 4 ≤ n) :
    (thirdPartition n hn).parts.sort (· ≥ ·) = [n - 2, 2] := by
  change ({n - 2, 2} : Multiset ℕ).sort (· ≥ ·) = [n - 2, 2]
  change ((n - 2) ::ₘ ({2} : Multiset ℕ)).sort (· ≥ ·) = [n - 2, 2]
  rw [Multiset.sort_cons]
  · simp
  · intro b hb
    simp at hb
    subst b
    omega

lemma head_le_of_not_top_second (n : ℕ) (hn : 4 ≤ n) (lam : Nat.Partition n)
    (hnotTop : lam ≠ Nat.Partition.indiscrete n)
    (hnotSecond : lam ≠ secondPartition n (by omega)) :
    (lam.parts.sort (· ≥ ·)).getD 0 0 ≤ n - 2 := by
  let l := lam.parts.sort (· ≥ ·)
  have hlne : l ≠ [] := by
    intro hnil
    have hp : lam.parts = 0 := by
      have hs := Multiset.sort_eq lam.parts (· ≥ ·)
      simpa [l, hnil] using hs.symm
    have hn0 : n = 0 := by
      have hs := lam.parts_sum
      simpa [hp] using hs.symm
    omega
  obtain ⟨a, r, hL⟩ := List.exists_cons_of_ne_nil hlne
  have ha_pos : 0 < a := by
    apply lam.parts_pos
    have hmem : a ∈ l := by simp [hL]
    exact (Multiset.mem_sort (s := lam.parts) (r := (· ≥ ·))).mp
      (by simpa [l] using hmem)
  have hparts : ((a :: r : List ℕ) : Multiset ℕ) = lam.parts := by
    have hs := Multiset.sort_eq lam.parts (· ≥ ·)
    simpa [l, hL] using hs
  have hsum : (a :: r).sum = n := by
    calc
      (a :: r).sum = ((a :: r : List ℕ) : Multiset ℕ).sum := by simp
      _ = lam.parts.sum := by rw [hparts]
      _ = n := lam.parts_sum
  have hsum' : a + r.sum = n := by simpa using hsum
  have hhead := head_le_of_not_top n (by omega) lam hnotTop
  have hhead' : a ≤ n - 1 := by simpa [l, hL] using hhead
  by_contra hle
  have hnot : ¬ a ≤ n - 2 := by simpa [l, hL] using hle
  have ha_lower : n - 1 ≤ a := by omega
  have ha_eq : a = n - 1 := by omega
  have hr_sum : r.sum = 1 := by omega
  have hr_pos : ∀ x ∈ r, 0 < x := by
    intro x hx
    apply lam.parts_pos
    apply (Multiset.mem_sort (s := lam.parts) (r := (· ≥ ·))).mp
    simpa [l, hL] using (show x ∈ a :: r by simp [hx])
  cases r with
  | nil => simp at hr_sum
  | cons b t =>
      have hbpos : 0 < b := hr_pos b (by simp)
      have htzero : t.sum = 0 := by
        simp [ha_eq] at hsum'
        omega
      have ht_nil : t = [] := by
        apply list_pos_sum_zero t
        · intro x hx
          exact hr_pos x (by simp [hx])
        · exact htzero
      subst t
      have hb_eq : b = 1 := by simp_all
      subst b
      have hparts' : lam.parts = {n - 1, 1} := by
        rw [← hparts, ha_eq]
        change ((n - 1) ::ₘ ({1} : Multiset ℕ)) = (n - 1) ::ₘ ({1} : Multiset ℕ)
        rfl
      apply hnotSecond
      apply Nat.Partition.ext
      simpa [secondPartition, Nat.Partition.indiscrete_parts,
        show n ≠ 0 by omega] using hparts'

lemma majorizes_third_of_not_top_second (n : ℕ) (hn : 4 ≤ n)
    (lam : Nat.Partition n)
    (hnotTop : lam ≠ Nat.Partition.indiscrete n)
    (hnotSecond : lam ≠ secondPartition n (by omega)) :
    majorizes n (thirdPartition n hn) lam := by
  intro i
  let l := lam.parts.sort (· ≥ ·)
  have hsum : l.sum = n := by
    have hs := Multiset.sort_eq lam.parts (· ≥ ·)
    calc
      l.sum = (l : Multiset ℕ).sum := by simp
      _ = lam.parts.sum := by rw [hs]
      _ = n := lam.parts_sum
  have hpos : ∀ x ∈ l, 0 ≤ x := by
    intro x hx
    exact Nat.zero_le x
  have hhead := head_le_of_not_top_second n hn lam hnotTop hnotSecond
  have hthirdSort := sort_thirdPartition n hn
  rw [hthirdSort]
  by_cases hi0 : i = 0
  · simp [hi0]
  by_cases hi1 : i = 1
  · simp [hi1]
    have hhead' : (l.take 1).sum ≤ n - 2 := by
      change l.getD 0 0 ≤ n - 2 at hhead
      cases hlcase : l with
      | nil => simp [hlcase] at hhead ⊢
      | cons a r => simpa [hlcase] using hhead
    exact hhead'
  have hi2 : 2 ≤ i := by omega
  have hprefix : (l.take i).sum ≤ l.sum :=
    List.Sublist.sum_le_sum (List.take_sublist i l) (by
      intro x hx
      exact hpos x hx)
  have htake : ([n - 2, 2] : List ℕ).take i = [n - 2, 2] := by
    rw [List.take_eq_self_iff]
    simp
    omega
  change (l.take i).sum ≤ (([n - 2, 2] : List ℕ).take i).sum
  have hnsub : n - 2 + 2 = n := by omega
  simpa [htake, hnsub, hsum] using hprefix

lemma frobeniusEigenvalue_third (n : ℕ) (hn : 4 ≤ n) :
    frobeniusEigenvalue n (thirdPartition n hn) = (n - 4 : ℝ) / n := by
  rw [frobeniusEigenvalue, sort_thirdPartition n hn]
  dsimp only
  have hsum1 := sum_getD_pair n (n - 2) 2 (by omega)
    (fun i a => (a : ℝ) ^ 2) (by simp)
  have hsum2 := sum_getD_pair n (n - 2) 2 (by omega)
    (fun i a => (2 * ((i : ℝ) + 1) - 1) * (a : ℝ)) (by simp)
  rw [Finset.sum_sub_distrib, hsum1, hsum2]
  rw [Nat.cast_sub (by omega)]
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hn1R : (n : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    linarith
  field_simp [hnR, hn1R]
  ring

lemma weightPartition_ne_top (n c : ℕ) (hn : 1 ≤ n) (hc : 2 ≤ c)
    (κ : Fin c → ℕ) (hsum : ∑ i : Fin c, κ i = n) (hpos : ∀ i, 0 < κ i) :
    weightPartition κ hsum hpos ≠ Nat.Partition.indiscrete n := by
  intro h
  have hcard := congrArg (fun p : Nat.Partition n => p.parts.card) h
  have hwcard : (weightPartition κ hsum hpos).parts.card = c := by
    simp [weightPartition]
  have htopcard : (Nat.Partition.indiscrete n).parts.card = 1 := by
    simp [Nat.Partition.indiscrete_parts, show n ≠ 0 by omega]
  rw [hwcard, htopcard] at hcard
  omega

end

end Slice.FKN
