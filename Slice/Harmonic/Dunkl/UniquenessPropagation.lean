import Slice.Harmonic.Polynomial.Dimension
import Slice.Harmonic.Polynomial.Decomp
import Slice.Fourier.ParsevalVariance

/-!
# Layer recurrences for harmonic polynomials

For a harmonic multilinear polynomial `q`, harmonicity at the indicator vector `1_T` relates the
values of `q` on the layers `|T| - 1`, `|T|`, `|T| + 1` of the cube
(`harmonic_layer_recurrence`). This file proves that recurrence, its summed form over a layer
(`layerSum_recurrence`), the boundary conditions at layers `0` and `n`, and lemmas deducing
vanishing on a layer `k` with `2k ≠ n` from vanishing on its neighbours. It also contains two
lemmas transferring harmonicity and slice vanishing from a function to a multilinear polynomial
representing it, used for uniqueness of harmonic extensions.
-/

open Finset

namespace Slice
open Boolean

open BigOperators Real MeasureTheory Slice.Fourier

section DunklUniqueness

open scoped BigOperators

/-! ### Vanishing on layers

Harmonicity (`∑_i ∂F/∂x_i = 0`) evaluated at `1_T` is a linear relation between the values of `q`
on `T`, on the sets `T ∪ {i}` and on the sets `T \ {i}`. The coefficient of `q(1_T)` is
`2|T| - n`, so away from the middle layer `2k = n` vanishing on the two neighbouring layers forces
vanishing on layer `k`.
-/

/-- The values of `q` on the layer `k`: `S ↦ q.eval (1_S)` for `S ∈ Slice n k`. -/
noncomputable def layerEval (q : MultilinearPoly n) (k : ℕ) (_hk : k ≤ n) (S : Slice n k) : ℝ :=
  q.eval (indicatorVec S.1)

/-- Updating `1_T` to `1` at `i ∈ T` gives `1_T`. -/
lemma update_indicatorVec_mem_one {n : ℕ} (T : Finset (Fin n)) (i : Fin n) (hi : i ∈ T) :
    Function.update (indicatorVec T) i 1 = indicatorVec T := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [Function.update_self, indicatorVec, hi]
  · simp [Function.update_of_ne hj, indicatorVec]

/-- Updating `1_T` to `0` at `i ∈ T` gives `1_{T \ {i}}`. -/
lemma update_indicatorVec_mem_zero {n : ℕ} (T : Finset (Fin n)) (i : Fin n) (hi : i ∈ T) :
    Function.update (indicatorVec T) i 0 = indicatorVec (T.erase i) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [Function.update_self, indicatorVec, Finset.mem_erase]
  · simp [indicatorVec, Finset.mem_erase, hj]

/-- Updating `1_T` to `1` at `i ∉ T` gives `1_{T ∪ {i}}`. -/
lemma update_indicatorVec_notMem_one {n : ℕ} (T : Finset (Fin n)) (i : Fin n) (hi : i ∉ T) :
    Function.update (indicatorVec T) i 1 = indicatorVec (insert i T) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [Function.update_self, indicatorVec, Finset.mem_insert]
  · simp [indicatorVec, Finset.mem_insert, hj]

/-- Updating `1_T` to `0` at `i ∉ T` gives `1_T`. -/
lemma update_indicatorVec_notMem_zero {n : ℕ} (T : Finset (Fin n)) (i : Fin n) (hi : i ∉ T) :
    Function.update (indicatorVec T) i 0 = indicatorVec T := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [Function.update_self, indicatorVec, hi]
  · simp [Function.update_of_ne hj, indicatorVec]

/-- The harmonicity condition on indicator vectors relates adjacent layers.

For `T ⊆ [n]` with `|T| = k`, harmonicity gives
  `∑_{i ∉ T} (q(1_{T∪{i}}) - q(1_T)) + ∑_{i ∈ T} (q(1_T) - q(1_{T\{i}})) = 0`,
that is,
  `∑_{i ∉ T} q(1_{T∪{i}}) + (2k - n) · q(1_T) - ∑_{i ∈ T} q(1_{T\{i}}) = 0`.
-/
lemma harmonic_layer_recurrence (q : MultilinearPoly n)
    (hq_harm : MultilinearPoly.harmonicOp q = 0) (T : Finset (Fin n)) :
    (∑ i ∈ Finset.univ.filter (fun i => i ∉ T), q.eval (indicatorVec (insert i T))) +
    ((2 : ℝ) * T.card - n) * q.eval (indicatorVec T) -
    (∑ i ∈ T, q.eval (indicatorVec (T.erase i))) = 0 := by
  -- Harmonicity at `1_T`: `∑_i (q(update 1_T i 1) - q(update 1_T i 0)) = 0`.
  have h_harm_op : (MultilinearPoly.harmonicOp q).eval (indicatorVec T) = 0 := by
    rw [hq_harm]; simp [MultilinearPoly.eval]
  rw [MultilinearPoly.harmonicOp_eval] at h_harm_op
  have h_harm := h_harm_op
  -- Split the sum into i ∈ T and i ∉ T
  have h_split : (∑ i : Fin n, (q.eval (Function.update (indicatorVec T) i 1) -
                                q.eval (Function.update (indicatorVec T) i 0))) =
      (∑ i ∈ Finset.univ.filter (fun i => i ∈ T),
        (q.eval (Function.update (indicatorVec T) i 1) -
         q.eval (Function.update (indicatorVec T) i 0))) +
      (∑ i ∈ Finset.univ.filter (fun i => i ∉ T),
        (q.eval (Function.update (indicatorVec T) i 1) -
         q.eval (Function.update (indicatorVec T) i 0))) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i => i ∈ T)]
  rw [h_split] at h_harm
  -- For i ∈ T: update (indicatorVec T) i 1 = indicatorVec T (no change)
  --            update (indicatorVec T) i 0 = indicatorVec (T \ {i})
  have h_in_T : ∀ i ∈ T,
      q.eval (Function.update (indicatorVec T) i 1) -
      q.eval (Function.update (indicatorVec T) i 0) =
      q.eval (indicatorVec T) - q.eval (indicatorVec (T.erase i)) := by
    intro i hi
    rw [update_indicatorVec_mem_one T i hi, update_indicatorVec_mem_zero T i hi]
  -- For i ∉ T: update (indicatorVec T) i 1 = indicatorVec (T ∪ {i})
  --            update (indicatorVec T) i 0 = indicatorVec T (no change)
  have h_notin_T : ∀ i, i ∉ T →
      q.eval (Function.update (indicatorVec T) i 1) -
      q.eval (Function.update (indicatorVec T) i 0) =
      q.eval (indicatorVec (insert i T)) - q.eval (indicatorVec T) := by
    intro i hi
    rw [update_indicatorVec_notMem_one T i hi, update_indicatorVec_notMem_zero T i hi]
  have h_sum_in : (∑ i ∈ Finset.univ.filter (fun i => i ∈ T),
        (q.eval (Function.update (indicatorVec T) i 1) -
         q.eval (Function.update (indicatorVec T) i 0))) =
      T.card * q.eval (indicatorVec T) - ∑ i ∈ T, q.eval (indicatorVec (T.erase i)) := by
    -- First simplify the filter: {i ∈ univ | i ∈ T} = T (as Finset (Fin n) with T ⊆ univ)
    have h_filter_eq : Finset.univ.filter (fun i : Fin n => i ∈ T) = T := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h_filter_eq]
    have h1 : ∑ i ∈ T, (q.eval (Function.update (indicatorVec T) i 1) -
         q.eval (Function.update (indicatorVec T) i 0)) =
        ∑ i ∈ T, (q.eval (indicatorVec T) - q.eval (indicatorVec (T.erase i))) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact h_in_T i hi
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const]
    ring
  have h_sum_notin : (∑ i ∈ Finset.univ.filter (fun i => i ∉ T),
        (q.eval (Function.update (indicatorVec T) i 1) -
         q.eval (Function.update (indicatorVec T) i 0))) =
      (∑ i ∈ Finset.univ.filter (fun i => i ∉ T), q.eval (indicatorVec (insert i T))) -
      (n - T.card) * q.eval (indicatorVec T) := by
    have h1 : (∑ i ∈ Finset.univ.filter (fun i => i ∉ T),
        (q.eval (Function.update (indicatorVec T) i 1) -
         q.eval (Function.update (indicatorVec T) i 0))) =
        ∑ i ∈ Finset.univ.filter (fun i => i ∉ T),
          (q.eval (indicatorVec (insert i T)) - q.eval (indicatorVec T)) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact h_notin_T i hi
    rw [h1, Finset.sum_sub_distrib]
    have h_eq : Finset.univ.filter (fun i : Fin n => i ∉ T) = Finset.univ \ T := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    have hT_sub : T ⊆ Finset.univ := Finset.subset_univ T
    have h_card : (Finset.univ \ T).card = n - T.card := by
      have h1 : T ∩ Finset.univ = T := Finset.inter_eq_left.mpr hT_sub
      rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin, h1]
    have hT_le : T.card ≤ n := by
      calc T.card ≤ Finset.univ.card := Finset.card_le_univ T
        _ = n := Finset.card_fin n
    rw [h_eq, Finset.sum_const, h_card, nsmul_eq_mul, Nat.cast_sub hT_le]
  rw [h_sum_in, h_sum_notin] at h_harm
  have h_card_real : (T.card : ℝ) + ((n : ℝ) - T.card) = n := by
    have hT_le : T.card ≤ n := by
      calc T.card ≤ Finset.univ.card := Finset.card_le_univ T
        _ = n := Finset.card_fin n
    linarith [hT_le]
  linarith

/-- If a harmonic polynomial vanishes on all indicator vectors `1_T` with `|T| ≠ k`, and
`2k ≠ n`, then it also vanishes on layer `k`. -/
lemma harmonic_vanish_from_all_other_layers (q : MultilinearPoly n)
    (hq_harm : MultilinearPoly.harmonicOp q = 0) (k : ℕ) (_hk : k ≤ n)
    (h_above : ∀ T : Finset (Fin n), T.card > k → q.eval (indicatorVec T) = 0)
    (h_below : ∀ T : Finset (Fin n), T.card < k → q.eval (indicatorVec T) = 0)
    (hk_nonzero : 2 * k ≠ n) :
    ∀ T : Finset (Fin n), T.card = k → q.eval (indicatorVec T) = 0 := by
  intro T hT_card
  have h_recur := harmonic_layer_recurrence q hq_harm T
  -- Sum over i ∉ T: sets of size k+1 > k, so they vanish
  have h_above_vanish : ∑ i ∈ Finset.univ.filter (fun i => i ∉ T),
      q.eval (indicatorVec (insert i T)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    apply h_above
    rw [Finset.card_insert_of_notMem hi, hT_card]
    omega
  -- Sum over i ∈ T: sets of size k-1 < k, so they vanish
  have h_below_vanish : ∑ i ∈ T, q.eval (indicatorVec (T.erase i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply h_below
    rw [Finset.card_erase_of_mem hi, hT_card]
    have hk_pos : k > 0 := by rw [← hT_card]; exact Finset.card_pos.mpr ⟨i, hi⟩
    omega
  rw [h_above_vanish, h_below_vanish, zero_add, sub_zero] at h_recur
  have h_coeff : (2 : ℝ) * T.card - n ≠ 0 := by
    rw [hT_card]
    intro h
    have h1 : (2 : ℝ) * k = n := by linarith
    have h2 : (2 * k : ℕ) = n := by
      have : ((2 * k : ℕ) : ℝ) = (n : ℝ) := by simp only [Nat.cast_mul, Nat.cast_ofNat]; exact h1
      exact Nat.cast_injective this
    exact hk_nonzero h2
  exact mul_eq_zero.mp h_recur |>.resolve_left h_coeff

/-- A finset of `Fin n` has at most `n` elements. -/
lemma card_finset_le_n {n : ℕ} (T : Finset (Fin n)) : T.card ≤ n := by
  calc T.card ≤ Finset.univ.card := Finset.card_le_univ T
    _ = n := Finset.card_fin n

/-- `2k < n` implies `2k ≠ n`. -/
lemma two_mul_ne_of_lt_half {k n : ℕ} (h2k : 2 * k < n) : 2 * k ≠ n := by
  omega

/-- `2k > n` implies `2k ≠ n`. -/
lemma two_mul_ne_of_gt_half {k n : ℕ} (h2k : 2 * k > n) : 2 * k ≠ n := by
  omega

/-- For a layer `0 < k < n` with `2k ≠ n`: if `q` vanishes on layers `k-1` and `k+1`, it vanishes
on layer `k`. -/
lemma harmonic_vanish_from_adjacent (q : MultilinearPoly n)
    (hq_harm : MultilinearPoly.harmonicOp q = 0)
    (k : ℕ) (_hk_pos : k > 0) (_hk_lt : k < n)
    (h_below : ∀ T : Finset (Fin n), T.card = k - 1 → q.eval (indicatorVec T) = 0)
    (h_above : ∀ T : Finset (Fin n), T.card = k + 1 → q.eval (indicatorVec T) = 0)
    (hk_nonzero : 2 * k ≠ n) :
    ∀ T : Finset (Fin n), T.card = k → q.eval (indicatorVec T) = 0 := by
  intro T hT_card
  have h_recur := harmonic_layer_recurrence q hq_harm T
  -- Sum over i ∉ T: sets of size k+1
  have h_above_vanish : ∑ i ∈ Finset.univ.filter (fun i => i ∉ T),
      q.eval (indicatorVec (insert i T)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    apply h_above
    rw [Finset.card_insert_of_notMem hi, hT_card]
  -- Sum over i ∈ T: sets of size k-1
  have h_below_vanish : ∑ i ∈ T, q.eval (indicatorVec (T.erase i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply h_below
    rw [Finset.card_erase_of_mem hi, hT_card]
  rw [h_above_vanish, h_below_vanish, zero_add, sub_zero] at h_recur
  have h_coeff : (2 : ℝ) * T.card - n ≠ 0 := by
    rw [hT_card]
    intro h
    have h1 : (2 : ℝ) * k = n := by linarith
    have h2 : (2 * k : ℕ) = n := by
      have : ((2 * k : ℕ) : ℝ) = (n : ℝ) := by simp only [Nat.cast_mul, Nat.cast_ofNat]; exact h1
      exact Nat.cast_injective this
    exact hk_nonzero h2
  exact mul_eq_zero.mp h_recur |>.resolve_left h_coeff

/-- For `n > 0`: if `q` vanishes on layer `1`, then `q(1_∅) = 0`. -/
lemma harmonic_vanish_layer_zero (q : MultilinearPoly n)
    (hq_harm : MultilinearPoly.harmonicOp q = 0)
    (hn : n > 0)
    (h_one : ∀ T : Finset (Fin n), T.card = 1 → q.eval (indicatorVec T) = 0) :
    q.eval (indicatorVec ∅) = 0 := by
  have h_recur := harmonic_layer_recurrence q hq_harm ∅
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_sub, neg_mul,
             Finset.sum_empty, sub_zero, Finset.notMem_empty, not_false_eq_true,
             Finset.filter_true] at h_recur
  -- The recurrence at `∅`: `∑_i q(1_{{i}}) - n · q(1_∅) = 0`.
  have h_sum_one : ∑ i : Fin n, q.eval (indicatorVec (insert i ∅)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply h_one
    simp [Finset.card_singleton]
  rw [h_sum_one, zero_add, neg_eq_zero] at h_recur
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  exact mul_eq_zero.mp h_recur |>.resolve_left hn_ne

/-- For `n > 0`: if `q` vanishes on layer `n-1`, then `q(1_{[n]}) = 0`. -/
lemma harmonic_vanish_layer_n (q : MultilinearPoly n)
    (hq_harm : MultilinearPoly.harmonicOp q = 0)
    (hn : n > 0)
    (h_prev : ∀ T : Finset (Fin n), T.card = n - 1 → q.eval (indicatorVec T) = 0) :
    q.eval (indicatorVec Finset.univ) = 0 := by
  have h_recur := harmonic_layer_recurrence q hq_harm Finset.univ
  have h_card : Finset.univ.card = n := Finset.card_fin n
  -- For i ∈ univ, T \ {i} has size n-1
  have h_below_vanish : ∑ i ∈ Finset.univ, q.eval (indicatorVec (Finset.univ.erase i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply h_prev
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), h_card]
  -- For i ∉ univ, sum is empty
  have h_above_vanish : ∑ i ∈ Finset.univ.filter (fun i => i ∉ Finset.univ),
      q.eval (indicatorVec (insert i Finset.univ)) = 0 := by
    simp only [Finset.mem_univ, not_true_eq_false, Finset.filter_false, Finset.sum_empty]
  simp only [h_card] at h_recur
  rw [h_above_vanish, h_below_vanish, zero_add, sub_zero] at h_recur
  have h_coeff : (2 : ℝ) * n - n = n := by ring
  rw [h_coeff] at h_recur
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  exact mul_eq_zero.mp h_recur |>.resolve_left hn_ne

/-- The sum `L_k = ∑_{|T| = k} q(1_T)` of the values of `q` on layer `k`. -/
noncomputable def layerSum (q : MultilinearPoly n) (k : ℕ) : ℝ :=
  ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T.card = k),
    q.eval (indicatorVec T)

/-- Double counting for insertions: `∑_{|T|=k} ∑_{i∉T} f(T ∪ {i}) = (k+1) ∑_{|S|=k+1} f(S)`, since
each `S` of size `k+1` arises once for each `i ∈ S`. -/
lemma sum_insert_double_count (f : Finset (Fin n) → ℝ) (k : ℕ) (_hk : k < n) :
    ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T.card = k),
      ∑ i ∈ Finset.univ.filter (fun i => i ∉ T), f (insert i T) =
    (k + 1 : ℝ) * ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k + 1),
      f S := by
  -- Bijection `(T, i) ↦ (T ∪ {i}, i)` between pairs with `|T| = k`, `i ∉ T` and pairs
  -- `(S, j)` with `|S| = k+1`, `j ∈ S`; the inverse is `(S, j) ↦ (S \ {j}, j)`.

  have h_rhs : (k + 1 : ℝ) * ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k + 1),
      f S = ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k + 1),
        ∑ j ∈ S, f S := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [Finset.sum_const, hS, nsmul_eq_mul]
    simp only [Nat.cast_add, Nat.cast_one, mul_comm]
  rw [h_rhs]

  let layerK := (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T.card = k)
  let layerK1 := (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k + 1)

  have h_bij : ∑ T ∈ layerK, ∑ i ∈ Finset.univ.filter (fun i => i ∉ T), f (insert i T) =
      ∑ S ∈ layerK1, ∑ j ∈ S, f S := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    apply Finset.sum_nbij' (fun p => ⟨insert p.2 p.1, p.2⟩) (fun p => ⟨p.1.erase p.2, p.2⟩)
    · intro p hp
      simp only [layerK, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [layerK1, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, Finset.mem_insert_self p.2 p.1⟩
      rw [Finset.card_insert_of_notMem hp.2, hp.1]
    · intro p hp
      simp only [layerK1, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [layerK, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, Finset.notMem_erase p.2 p.1⟩
      rw [Finset.card_erase_of_mem hp.2, hp.1]
      omega
    · intro p hp
      simp only [layerK, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.erase_insert hp.2]
    · intro p hp
      simp only [layerK1, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.insert_erase hp.2]
    · intro p _
      rfl
  exact h_bij

/-- Double counting for erasures: `∑_{|T|=k} ∑_{i∈T} f(T \ {i}) = (n-k+1) ∑_{|U|=k-1} f(U)` for
`0 < k ≤ n`, since each `U` of size `k-1` arises once for each `i ∉ U`. -/
lemma sum_erase_double_count (f : Finset (Fin n) → ℝ) (k : ℕ) (hk_pos : k > 0) (hk_le : k ≤ n) :
    ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T.card = k),
      ∑ i ∈ T, f (T.erase i) =
    (n - k + 1 : ℝ) * ∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun U => U.card = k - 1),
      f U := by
  -- Bijection `(T, i) ↦ (T \ {i}, i)` between pairs with `|T| = k`, `i ∈ T` and pairs
  -- `(U, j)` with `|U| = k-1`, `j ∉ U`; the inverse is `(U, j) ↦ (U ∪ {j}, j)`.

  have h_rhs : (n - k + 1 : ℝ) * ∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun U => U.card = k - 1),
      f U = ∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun U => U.card = k - 1),
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ U), f U := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- `|Uᶜ| = n - k + 1`.
    have h_compl : (Finset.univ.filter (fun j => j ∉ U)).card = n - (k - 1) := by
      have h_eq_compl : Finset.univ.filter (fun j : Fin n => j ∉ U) = Finset.univ \ U := by
        ext x; simp [Finset.mem_sdiff]
      rw [h_eq_compl, Finset.card_sdiff, Finset.inter_comm,
          Finset.inter_eq_right.mpr (Finset.subset_univ U), Finset.card_fin, hU]
    simp only [h_compl]
    have h_cast : (n - (k - 1) : ℕ) = n - k + 1 := by omega
    rw [h_cast]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub hk_le]
  rw [h_rhs]

  let layerK := (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T.card = k)
  let layerK1 := (Finset.univ : Finset (Finset (Fin n))).filter (fun U => U.card = k - 1)

  have h_bij : ∑ T ∈ layerK, ∑ i ∈ T, f (T.erase i) =
      ∑ U ∈ layerK1, ∑ j ∈ Finset.univ.filter (fun j => j ∉ U), f U := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    apply Finset.sum_nbij' (fun p => ⟨p.1.erase p.2, p.2⟩) (fun p => ⟨insert p.2 p.1, p.2⟩)
    · intro p hp
      simp only [layerK, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [layerK1, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, Finset.notMem_erase p.2 p.1⟩
      rw [Finset.card_erase_of_mem hp.2, hp.1]
    · intro p hp
      simp only [layerK1, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [layerK, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, Finset.mem_insert_self p.2 p.1⟩
      rw [Finset.card_insert_of_notMem hp.2, hp.1]
      omega
    · intro p hp
      simp only [layerK, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.insert_erase hp.2]
    · intro p hp
      simp only [layerK1, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.erase_insert hp.2]
    · intro p _
      rfl
  exact h_bij

/-- Summed harmonic recurrence: for `0 < k < n`,
`(k+1) L_{k+1} + (2k - n) L_k - (n-k+1) L_{k-1} = 0`, where `L_k = layerSum q k`. -/
lemma layerSum_recurrence (q : MultilinearPoly n) (hq_harm : MultilinearPoly.harmonicOp q = 0)
    (k : ℕ) (hk_pos : k > 0) (hk_lt : k < n) :
    (k + 1 : ℝ) * layerSum q (k + 1) + ((2 : ℝ) * k - n) * layerSum q k
    - (n - k + 1 : ℝ) * layerSum q (k - 1) = 0 := by
  -- Sum the harmonic recurrence over all T of size k
  have h_sum : ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T.card = k),
      ((∑ i ∈ Finset.univ.filter (fun i => i ∉ T), q.eval (indicatorVec (insert i T))) +
       ((2 : ℝ) * T.card - n) * q.eval (indicatorVec T) -
       (∑ i ∈ T, q.eval (indicatorVec (T.erase i)))) = 0 := by
    apply Finset.sum_eq_zero
    intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact harmonic_layer_recurrence q hq_harm T
  have h_split : ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T.card = k),
      (∑ i ∈ Finset.univ.filter (fun i => i ∉ T), q.eval (indicatorVec (insert i T))) +
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T.card = k),
      ((2 : ℝ) * T.card - n) * q.eval (indicatorVec T) -
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T.card = k),
      (∑ i ∈ T, q.eval (indicatorVec (T.erase i))) = 0 := by
    convert h_sum using 1
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  -- Double counting for the insertion and erasure sums.
  have h_insert := sum_insert_double_count (fun S => q.eval (indicatorVec S)) k hk_lt
  have h_erase := sum_erase_double_count (fun U => q.eval (indicatorVec U)) k hk_pos (le_of_lt hk_lt)
  -- The middle sum: all T have |T| = k, so (2|T| - n) = (2k - n)
  have h_middle : ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T.card = k),
      ((2 : ℝ) * T.card - n) * q.eval (indicatorVec T) =
      ((2 : ℝ) * k - n) * layerSum q k := by
    unfold layerSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    rw [hT]
  rw [h_insert, h_erase, h_middle] at h_split
  simp only at h_split
  have h_eq1 : ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k + 1),
      q.eval (indicatorVec S) = layerSum q (k + 1) := rfl
  have h_eq2 : ∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun U => U.card = k - 1),
      q.eval (indicatorVec U) = layerSum q (k - 1) := rfl
  rw [h_eq1, h_eq2] at h_split
  linarith

/-- Layer `0` contains only `∅`, so `layerSum q 0 = q(1_∅)`. -/
lemma layerSum_zero_eq (q : MultilinearPoly n) : layerSum q 0 = q.eval (indicatorVec ∅) := by
  unfold layerSum
  have h : (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T.card = 0) = {∅} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
               Finset.card_eq_zero]
  rw [h, Finset.sum_singleton]

/-- Layer `n` contains only `[n]`, so `layerSum q n = q(1_{[n]})`. -/
lemma layerSum_n_eq (q : MultilinearPoly n) : layerSum q n = q.eval (indicatorVec Finset.univ) := by
  unfold layerSum
  have h : (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T.card = n) = {Finset.univ} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hT
      have hT_eq : T.card = (Finset.univ : Finset (Fin n)).card := by rw [hT, Finset.card_fin]
      exact Finset.eq_of_subset_of_card_le (Finset.subset_univ T) (le_of_eq hT_eq.symm)
    · intro hT
      rw [hT, Finset.card_fin]
  rw [h, Finset.sum_singleton]

/-- `layerSum q 1 = ∑_i q(1_{{i}})`. -/
lemma layerSum_one_eq_sum_singletons (q : MultilinearPoly n) :
    layerSum q 1 = ∑ i : Fin n, q.eval (indicatorVec {i}) := by
  unfold layerSum
  have h_bij : (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T.card = 1) =
      Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n))) := by
    ext T
    constructor
    · intro hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hT
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨a, ha_eq.symm⟩
    · intro hT
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hT
      obtain ⟨a, ha_eq⟩ := hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← ha_eq]
      exact Finset.card_singleton a
  rw [h_bij, Finset.sum_image]
  intro i _ j _ hij
  simp only [Finset.singleton_inj] at hij
  exact hij

/-- Boundary condition at layer `0` for harmonic `q`: `L_1 = n · L_0`. -/
lemma layerSum_boundary_zero (q : MultilinearPoly n) (hq_harm : MultilinearPoly.harmonicOp q = 0) :
    layerSum q 1 = n * layerSum q 0 := by
  -- The recurrence at `∅`: `∑_i q(1_{{i}}) - n · q(1_∅) = 0`.
  have h_recur := harmonic_layer_recurrence q hq_harm ∅
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_sub, neg_mul,
             Finset.sum_empty, sub_zero] at h_recur
  rw [layerSum_zero_eq, layerSum_one_eq_sum_singletons]
  have h_filter : Finset.univ.filter (fun i : Fin n => i ∉ (∅ : Finset (Fin n))) = Finset.univ := by
    ext i; simp
  simp only [h_filter] at h_recur
  have h_insert_eq : ∀ i : Fin n, insert i (∅ : Finset (Fin n)) = {i} := fun i => by simp
  have h_sum_eq : ∑ x : Fin n, q.eval (indicatorVec (insert x ∅)) =
      ∑ x : Fin n, q.eval (indicatorVec {x}) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [h_insert_eq]
  rw [h_sum_eq] at h_recur
  linarith

/-- A subset of `Fin n` with `n - 1` elements has a complement with one element. -/
lemma compl_card_of_card_pred (T : Finset (Fin n)) (hT : T.card = n - 1) (hn : n ≥ 1) :
    (Finset.univ \ T).card = 1 := by
  have hsub : T ⊆ Finset.univ := Finset.subset_univ T
  have h1 : (Finset.univ \ T).card = Finset.univ.card - (T ∩ Finset.univ).card := Finset.card_sdiff
  rw [Finset.inter_comm, Finset.inter_eq_right.mpr hsub, Finset.card_fin, hT] at h1
  have h2 : n - (n - 1) = 1 := Nat.sub_sub_self hn
  rw [h2] at h1
  exact h1

/-- `i ↦ [n] \ {i}` is injective. -/
lemma erase_univ_injective (i j : Fin n) (hij : Finset.univ.erase i = Finset.univ.erase j) : i = j := by
  by_contra h_ne
  have hi' : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨h_ne, Finset.mem_univ i⟩
  rw [← hij] at hi'
  exact (Finset.mem_erase.mp hi').1 rfl

/-- `layerSum q (n-1) = ∑_i q(1_{[n] \ {i}})`. -/
lemma layerSum_nm1_eq_sum_coatoms (q : MultilinearPoly n) (hn : n ≥ 1) :
    layerSum q (n - 1) = ∑ i : Fin n, q.eval (indicatorVec (Finset.univ.erase i)) := by
  unfold layerSum
  have h_bij : (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T.card = n - 1) =
      Finset.univ.image (fun i : Fin n => Finset.univ.erase i) := by
    ext T
    constructor
    · intro hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      have h_compl : (Finset.univ \ T).card = 1 := compl_card_of_card_pred T hT hn
      obtain ⟨i, h_single⟩ := Finset.card_eq_one.mp h_compl
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      use i
      ext j
      simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true]
      have hmem : j ∈ Finset.univ \ T ↔ j = i := by rw [h_single]; simp
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hmem
      tauto
    · intro hT
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hT
      obtain ⟨i, hi_eq⟩ := hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hi_eq, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  rw [h_bij, Finset.sum_image]
  intro i _ j _ hij
  exact erase_univ_injective i j hij

/-- Boundary condition at layer `n` for harmonic `q` and `n > 0`: `L_{n-1} = n · L_n`. -/
lemma layerSum_boundary_n (q : MultilinearPoly n) (hq_harm : MultilinearPoly.harmonicOp q = 0)
    (hn : n > 0) : layerSum q (n - 1) = n * layerSum q n := by
  -- The recurrence at `[n]`: `n · q(1_{[n]}) - ∑_i q(1_{[n] \ {i}}) = 0`.
  have h_recur := harmonic_layer_recurrence q hq_harm Finset.univ
  have h_card : Finset.univ.card = n := Finset.card_fin n
  simp only [h_card, Finset.mem_univ, not_true_eq_false, Finset.filter_false,
             Finset.sum_empty, zero_add] at h_recur
  rw [layerSum_n_eq, layerSum_nm1_eq_sum_coatoms q hn]
  have h_coeff : (2 : ℝ) * n - n = n := by ring
  rw [h_coeff] at h_recur
  linarith

/-- If all individual evaluations in a layer are zero, the layer sum is zero. -/
lemma layerSum_zero_of_all_zero (q : MultilinearPoly n) (k : ℕ)
    (h : ∀ T : Finset (Fin n), T.card = k → q.eval (indicatorVec T) = 0) :
    layerSum q k = 0 := by
  unfold layerSum
  apply Finset.sum_eq_zero
  intro T hT
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
  exact h T hT

/-- For harmonic `q` and `n > 0`: `L_1 = 0` implies `L_0 = 0`. -/
lemma layer_zero_of_layer_one (q : MultilinearPoly n) (hq_harm : MultilinearPoly.harmonicOp q = 0)
    (hn : n > 0) (h1 : layerSum q 1 = 0) : layerSum q 0 = 0 := by
  have h := layerSum_boundary_zero q hq_harm
  rw [h1] at h
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have h' : (n : ℝ) * layerSum q 0 = 0 := h.symm
  exact (mul_eq_zero.mp h').resolve_left hn_ne

/-- For harmonic `q` and `n > 0`: `L_{n-1} = 0` implies `L_n = 0`. -/
lemma layer_n_of_layer_nm1 (q : MultilinearPoly n) (hq_harm : MultilinearPoly.harmonicOp q = 0)
    (hn : n > 0) (hnm1 : layerSum q (n - 1) = 0) : layerSum q n = 0 := by
  have h := layerSum_boundary_n q hq_harm hn
  rw [hnm1] at h
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have h' : (n : ℝ) * layerSum q n = 0 := h.symm
  exact (mul_eq_zero.mp h').resolve_left hn_ne

/-- If `q` is harmonic and vanishes on layers `k-1` and `k+1`, and `2k ≠ n`, then `q` vanishes on
layer `k`. -/
lemma harmonic_vanish_middle (q : MultilinearPoly n) (hq_harm : MultilinearPoly.harmonicOp q = 0)
    (k : ℕ) (hk_ne_middle : 2 * k ≠ n)
    (h_below : ∀ T : Finset (Fin n), T.card = k - 1 → q.eval (indicatorVec T) = 0)
    (h_above : ∀ T : Finset (Fin n), T.card = k + 1 → q.eval (indicatorVec T) = 0)
    (T : Finset (Fin n)) (hT : T.card = k) :
    q.eval (indicatorVec T) = 0 := by
  have h_recur := harmonic_layer_recurrence q hq_harm T
  rw [hT] at h_recur
  -- The sums over `i ∉ T` and `i ∈ T` vanish by hypothesis, leaving `(2k - n) q(1_T) = 0`.
  have h_above_sum : ∑ i ∈ Finset.univ.filter (fun i => i ∉ T),
      q.eval (indicatorVec (insert i T)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    apply h_above
    rw [Finset.card_insert_of_notMem hi, hT]
  have h_below_sum : ∑ i ∈ T, q.eval (indicatorVec (T.erase i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply h_below
    rw [Finset.card_erase_of_mem hi, hT]
  simp only [h_above_sum, h_below_sum, zero_add, sub_zero] at h_recur
  have hcoeff_ne : (2 * (k : ℝ) - n : ℝ) ≠ 0 := by
    intro h
    have : 2 * k = n := by
      have h' : (2 * k : ℝ) = (n : ℝ) := by linarith
      exact_mod_cast h'
    exact hk_ne_middle this
  exact (mul_eq_zero.mp h_recur).resolve_left hcoeff_ne

/-- For harmonic `q`, `n > 0` and `2k ≠ n`: if `q` vanishes on layer `k+1`, and either `k = 0` or
`q` vanishes on layer `k-1`, then `q` vanishes on layer `k`. For `k = 0` this is the boundary
condition at `∅`. -/
lemma harmonic_vanish_propagate_down (q : MultilinearPoly n)
    (hq_harm : MultilinearPoly.harmonicOp q = 0) (hn : n > 0)
    (k : ℕ) (hk_ne_middle : 2 * k ≠ n)
    (h_above : ∀ T : Finset (Fin n), T.card = k + 1 → q.eval (indicatorVec T) = 0)
    (h_below : k = 0 ∨ ∀ T : Finset (Fin n), T.card = k - 1 → q.eval (indicatorVec T) = 0) :
    ∀ T : Finset (Fin n), T.card = k → q.eval (indicatorVec T) = 0 := by
  intro T hT
  cases h_below with
  | inl hk_zero =>
    subst hk_zero
    simp only [Finset.card_eq_zero] at hT
    subst hT
    -- The recurrence at `∅`: `∑_i q(1_{{i}}) - n · q(1_∅) = 0`.
    have h_recur := harmonic_layer_recurrence q hq_harm ∅
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_sub, neg_mul,
               Finset.sum_empty, sub_zero, Finset.notMem_empty, not_false_eq_true,
               Finset.insert_empty] at h_recur
    have h_sum : ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun _ => True),
        q.eval (indicatorVec {i}) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply h_above
      simp
    have hfilter : (Finset.univ : Finset (Fin n)).filter (fun _ => True) = Finset.univ := by
      ext; simp
    rw [hfilter] at h_sum h_recur
    rw [h_sum] at h_recur
    simp only [zero_add] at h_recur
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    have h_eq : (n : ℝ) * q.eval (indicatorVec ∅) = 0 := by linarith
    exact (mul_eq_zero.mp h_eq).resolve_left hn_ne
  | inr h_k_below =>
    exact harmonic_vanish_middle q hq_harm k hk_ne_middle h_k_below h_above T hT

/-- For harmonic `q`, `n > 0` and `2k ≠ n`: if `q` vanishes on layer `k-1`, and either `k = n` or
`q` vanishes on layer `k+1`, then `q` vanishes on layer `k`. For `k = n` this is the boundary
condition at `[n]`. -/
lemma harmonic_vanish_propagate_up (q : MultilinearPoly n)
    (hq_harm : MultilinearPoly.harmonicOp q = 0) (hn : n > 0)
    (k : ℕ) (hk_ne_middle : 2 * k ≠ n)
    (h_below : ∀ T : Finset (Fin n), T.card = k - 1 → q.eval (indicatorVec T) = 0)
    (h_above : k = n ∨ ∀ T : Finset (Fin n), T.card = k + 1 → q.eval (indicatorVec T) = 0) :
    ∀ T : Finset (Fin n), T.card = k → q.eval (indicatorVec T) = 0 := by
  intro T hT
  cases h_above with
  | inl hk_n =>
    have hT_univ : T = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ T)
      simp only [Finset.card_fin]
      rw [hk_n] at hT
      exact le_of_eq hT.symm
    subst hT_univ
    -- The recurrence at `[n]`: `n · q(1_{[n]}) - ∑_i q(1_{[n] \ {i}}) = 0`.
    have h_recur := harmonic_layer_recurrence q hq_harm Finset.univ
    simp only [Finset.card_fin, Finset.mem_univ, not_true_eq_false, Finset.filter_false,
               Finset.sum_empty, zero_add] at h_recur
    have h_sum : ∑ i ∈ Finset.univ, q.eval (indicatorVec (Finset.univ.erase i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply h_below
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, hk_n]
    have h_coeff : (2 : ℝ) * n - n = n := by ring
    rw [h_coeff] at h_recur
    rw [h_sum, sub_zero] at h_recur
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    exact (mul_eq_zero.mp h_recur).resolve_left hn_ne
  | inr h_k_above =>
    exact harmonic_vanish_middle q hq_harm k hk_ne_middle h_below h_k_above T hT

/-- If `2r < n`, no `k < r` satisfies `2k = n`. -/
lemma no_middle_below_r {n r : ℕ} (h2r : 2 * r < n) : ∀ k, k < r → 2 * k ≠ n := by
  intro k hk
  omega

/-- If `2r > n`, no `k` with `r < k ≤ n` satisfies `2k = n`. -/
lemma no_middle_above_r {n r : ℕ} (h2r : 2 * r > n) : ∀ k, r < k → k ≤ n → 2 * k ≠ n := by
  intro k hk_gt hk_le
  omega

/-- `2 · min(r, n-r) ≤ n` for `r ≤ n`. -/
lemma two_min_le_n {n r : ℕ} (hr : r ≤ n) : 2 * min r (n - r) ≤ n := by
  by_cases h : r ≤ n - r
  · simp only [min_eq_left h]
    omega
  · simp only [min_eq_right (le_of_not_ge h)]
    omega

/-- `q(1_T) = ∑_{U ⊆ T} c_U`. -/
lemma eval_indicatorVec_powerset (q : MultilinearPoly n) (T : Finset (Fin n)) :
    q.eval (indicatorVec T) = ∑ U ∈ T.powerset, q.coeff U := by
  exact MultilinearPoly.eval_indicatorVec q T

/-- For odd `n`, no `k` satisfies `2k = n`. -/
lemma no_middle_when_odd {n : ℕ} (hn_odd : n % 2 = 1) : ∀ k, k ≤ n → 2 * k ≠ n := by
  intro k _ h
  have : n % 2 = 0 := by omega
  omega

/-- For even `n`, every `k ≤ n` satisfies `2k ≠ n` or `k = n/2`. -/
lemma middle_characterization {n : ℕ} (hn_even : n % 2 = 0) :
    ∀ k, k ≤ n → 2 * k ≠ n ∨ k = n / 2 := by
  intro k hk
  by_cases h2k : 2 * k = n
  · right
    omega
  · left
    exact h2k

/-- If a multilinear polynomial `q` represents a function `G` which is harmonic in the
finite-difference sense, then `q` is harmonic (`harmonicOp q = 0`). -/
lemma harmonicOp_eq_zero_of_isHarmonicFn_of_eval_eq {n : ℕ}
    (q : MultilinearPoly n) (G : (Fin n → ℝ) → ℝ)
    (hq_eval : ∀ x, q.eval x = G x) (hG_harm : IsHarmonicFn G) :
    MultilinearPoly.harmonicOp q = 0 := by
  -- Show `(harmonicOp q).eval = 0` on all indicator vectors, then use evaluation injectivity.
  apply MultilinearPoly.eq_zero_of_eval_indicatorVec_zero
  intro T
  rw [MultilinearPoly.harmonicOp_eval]
  -- Rewrite `q.eval = G` inside the harmonicity identity of `G`.
  simpa [hq_eval] using hG_harm (indicatorVec T)

/-- If `q.eval = G` and `G` vanishes on the slice, then `q` vanishes on indicator vectors
of slice sets. -/
lemma eval_indicatorVec_slice_eq_zero_of_slice_vanish {n r : ℕ}
    (q : MultilinearPoly n) (G : (Fin n → ℝ) → ℝ)
    (hq_eval : ∀ x, q.eval x = G x)
    (hG_slice : ∀ S : Slice n r, G (fun i => if i ∈ S.1 then 1 else 0) = 0) :
    ∀ S : Slice n r, q.eval (indicatorVec S.1) = 0 := by
  intro S
  -- `indicatorVec S.1` is definitionally `fun i => if i ∈ S.1 then 1 else 0`.
  rw [hq_eval]
  change G (fun i => if i ∈ S.1 then 1 else 0) = 0
  exact hG_slice S

end DunklUniqueness

end Slice
