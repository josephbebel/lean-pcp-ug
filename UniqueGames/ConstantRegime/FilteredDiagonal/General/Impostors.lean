import UniqueGames.ConstantRegime.FilteredDiagonal.General.AcceptanceObjects
import UniqueGames.ConstantRegime.FilteredDiagonal.Folded.Sector
import UniqueGames.ConstantRegime.FilteredDiagonal.Obstruction
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.General.Impostors

Concrete codebook-frequency impostors for the general filtered-diagonal note.

This file packages the filtered-diagonal obstruction side in actual codebook language:

* for `q > 2`, a canonical folded support-`2` impostor has zero-probability at least
  `p_i + p_j - 1`;
* for `q = 2`, a canonical folded support-`3` impostor has zero-probability at least
  `p_i + p_j + p_k - 2`.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

/-- The weighted zero-probability of a codebook coefficient vector against an ambient increment
distribution. -/
def filteredDiagCodebookZeroProb
    {q m r : ℕ} [NeZero q]
    (μ : FilteredDiagAmbient q m r → NNReal) (c : Fin m → ZMod q) : ℝ :=
  wavg (μ := μ) (fun b : FilteredDiagAmbient q m r =>
    if (∑ i : Fin m, c i * b (filteredDiagDiagTuple (r := r) i)) = 0 then (1 : ℝ) else 0)

/-- The canonical support-`3` folded coefficient vector in characteristic `2`. -/
def filteredDiagTripleCoeff
    {m : ℕ} (i j k : Fin m) : Fin m → ZMod 2 :=
  fun l => if l = i ∨ l = j ∨ l = k then 1 else 0

theorem filteredDiagCodebookZeroProb_singletonCoeff
    {q m r : ℕ} [NeZero q]
    (μ : FilteredDiagAmbient q m r → NNReal) (i : Fin m) :
    filteredDiagCodebookZeroProb (q := q) (m := m) (r := r) μ
        (filteredDiagSingletonCoeff (q := q) (m := m) i)
      =
    filteredDiagSingletonZeroProb (q := q) (m := m) (r := r) μ i := by
  unfold filteredDiagCodebookZeroProb filteredDiagSingletonZeroProb wavg
  refine Finset.sum_congr rfl ?_
  intro b hb
  have hsum :
      (∑ j : Fin m,
          filteredDiagSingletonCoeff (q := q) (m := m) i j
            * b (filteredDiagDiagTuple (r := r) j))
        =
      b (filteredDiagDiagTuple (r := r) i) := by
    classical
    rw [Finset.sum_eq_single i]
    · simp [filteredDiagSingletonCoeff]
    · intro j hj hji
      simp [filteredDiagSingletonCoeff, hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  simp [hsum]

theorem filteredDiagTripleCoeff_folded
    {m : ℕ} {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    filteredDiagFoldedCoeff (filteredDiagTripleCoeff i j k) := by
  classical
  simp [filteredDiagFoldedCoeff, filteredDiagTripleCoeff]
  change (({x | x = i ∨ x = j ∨ x = k} : Finset (Fin m)).card : ZMod 2) = 1
  have hset :
      ({x | x = i ∨ x = j ∨ x = k} : Finset (Fin m))
        =
      ({i, j, k} : Finset (Fin m)) := by
    ext x
    simp
  rw [hset]
  have hcard : ({i, j, k} : Finset (Fin m)).card = 3 := by
    simp [hij, hik, hjk]
  rw [hcard]
  change (3 : ZMod 2) = 1
  decide

theorem filteredDiagCoeffSupport_triple
    {m : ℕ} {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    filteredDiagCoeffSupport (filteredDiagTripleCoeff i j k) = {i, j, k} := by
  classical
  ext l
  by_cases hli : l = i
  · subst hli
    simp [filteredDiagCoeffSupport, filteredDiagTripleCoeff]
  · by_cases hlj : l = j
    · subst hlj
      simp [filteredDiagCoeffSupport, filteredDiagTripleCoeff, hli]
    · by_cases hlk : l = k
      · subst hlk
        simp [filteredDiagCoeffSupport, filteredDiagTripleCoeff, hli, hlj]
      · simp [filteredDiagCoeffSupport, filteredDiagTripleCoeff, hli, hlj, hlk]

theorem filteredDiagCoeffSupport_card_triple
    {m : ℕ} {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (filteredDiagCoeffSupport (filteredDiagTripleCoeff i j k)).card = 3 := by
  rw [filteredDiagCoeffSupport_triple hij hik hjk]
  simp [hij, hik, hjk]

theorem filteredDiagCodebookFoldedPred_triple
    {m r : ℕ} {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    filteredDiagCodebookFoldedPred (q := 2) (m := m) (r := r)
      (filteredDiagCodebookFreq (q := 2) (m := m) (r := r) (filteredDiagTripleCoeff i j k)) := by
  rw [filteredDiagCodebookFoldedPred_iff_coeffSum_eq_one]
  exact filteredDiagTripleCoeff_folded hij hik hjk

theorem filteredDiagCodebookZeroProb_pair_ge_sum_sub_one
    {q m r : ℕ} [NeZero q]
    (μ : FilteredDiagAmbient q m r → NNReal)
    (hμ : ∑ b : FilteredDiagAmbient q m r, (μ b : ℝ) = 1)
    {i j : Fin m} (hij : i ≠ j) :
    filteredDiagCodebookZeroProb (q := q) (m := m) (r := r) μ
        (filteredDiagPairCoeff (q := q) (m := m) i j)
      ≥
    filteredDiagSingletonZeroProb (q := q) (m := m) (r := r) μ i
      + filteredDiagSingletonZeroProb (q := q) (m := m) (r := r) μ j - 1 := by
  unfold filteredDiagCodebookZeroProb filteredDiagSingletonZeroProb wavg
  have hpoint :
      ∀ b : FilteredDiagAmbient q m r,
        (if b (filteredDiagDiagTuple (r := r) i) = 0 ∧
            b (filteredDiagDiagTuple (r := r) j) = 0 then (1 : ℝ) else 0)
          ≤
        (if (∑ l : Fin m,
              filteredDiagPairCoeff (q := q) (m := m) i j l
                * b (filteredDiagDiagTuple (r := r) l)) = 0 then (1 : ℝ) else 0) := by
    intro b
    by_cases hbi : b (filteredDiagDiagTuple (r := r) i) = 0 <;>
      by_cases hbj : b (filteredDiagDiagTuple (r := r) j) = 0
    · have hsum :
          (∑ l : Fin m,
              filteredDiagPairCoeff (q := q) (m := m) i j l
                * b (filteredDiagDiagTuple (r := r) l))
            = 0 := by
        rw [Finset.sum_eq_single i]
        · simp [filteredDiagPairCoeff, hbi]
        · intro l hl hli
          by_cases hlj : l = j
          · subst hlj
            simp [filteredDiagPairCoeff, hbj]
          · simp [filteredDiagPairCoeff, hli, hlj]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      rw [ite_eq_left (And.intro hbi hbj), ite_eq_left hsum]
    · simp [hbi, hbj]
      split_ifs <;> norm_num
    · simp [hbi, hbj]
      split_ifs <;> norm_num
    · simp [hbi, hbj]
      split_ifs <;> norm_num
  have hcontain :
      ∑ b : FilteredDiagAmbient q m r,
          (μ b : ℝ)
            * (if b (filteredDiagDiagTuple (r := r) i) = 0 ∧
                  b (filteredDiagDiagTuple (r := r) j) = 0 then (1 : ℝ) else 0)
        ≤
      ∑ b : FilteredDiagAmbient q m r,
          (μ b : ℝ)
            * (if (∑ l : Fin m,
                    filteredDiagPairCoeff (q := q) (m := m) i j l
                      * b (filteredDiagDiagTuple (r := r) l)) = 0 then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum ?_
    intro b hb
    exact mul_le_mul_of_nonneg_left (hpoint b) (show 0 ≤ (μ b : ℝ) by exact_mod_cast (μ b).2)
  have hinter :
      ∑ b : FilteredDiagAmbient q m r,
          (μ b : ℝ)
            * (if b (filteredDiagDiagTuple (r := r) i) = 0 ∧
                  b (filteredDiagDiagTuple (r := r) j) = 0 then (1 : ℝ) else 0)
        ≥
      filteredDiagSingletonZeroProb (q := q) (m := m) (r := r) μ i
        + filteredDiagSingletonZeroProb (q := q) (m := m) (r := r) μ j - 1 := by
    have hpoint' :
        ∀ b : FilteredDiagAmbient q m r,
          (μ b : ℝ)
            * ((if b (filteredDiagDiagTuple (r := r) i) = 0 ∧
                    b (filteredDiagDiagTuple (r := r) j) = 0 then (1 : ℝ) else 0))
            ≥
          (μ b : ℝ)
            * ((if b (filteredDiagDiagTuple (r := r) i) = 0 then (1 : ℝ) else 0)
                + (if b (filteredDiagDiagTuple (r := r) j) = 0 then (1 : ℝ) else 0) - 1) := by
      intro b
      have hbase := indicator_pair_intersection_ge_sum_sub_one
        (A := fun x : FilteredDiagAmbient q m r => x (filteredDiagDiagTuple (r := r) i) = 0)
        (B := fun x : FilteredDiagAmbient q m r => x (filteredDiagDiagTuple (r := r) j) = 0) b
      exact mul_le_mul_of_nonneg_left hbase (show 0 ≤ (μ b : ℝ) by exact_mod_cast (μ b).2)
    have hsum' :
        ∑ b : FilteredDiagAmbient q m r,
            (μ b : ℝ)
              * ((if b (filteredDiagDiagTuple (r := r) i) = 0 ∧
                      b (filteredDiagDiagTuple (r := r) j) = 0 then (1 : ℝ) else 0))
          ≥
        ∑ b : FilteredDiagAmbient q m r,
            (μ b : ℝ)
              * ((if b (filteredDiagDiagTuple (r := r) i) = 0 then (1 : ℝ) else 0)
                  + (if b (filteredDiagDiagTuple (r := r) j) = 0 then (1 : ℝ) else 0) - 1) := by
      exact Finset.sum_le_sum (fun b hb => hpoint' b)
    have hrew :
        (∑ b : FilteredDiagAmbient q m r,
            (μ b : ℝ)
              * ((if b (filteredDiagDiagTuple (r := r) i) = 0 then (1 : ℝ) else 0)
                  + (if b (filteredDiagDiagTuple (r := r) j) = 0 then (1 : ℝ) else 0) - 1))
          =
        filteredDiagSingletonZeroProb (q := q) (m := m) (r := r) μ i
          + filteredDiagSingletonZeroProb (q := q) (m := m) (r := r) μ j - 1 := by
      unfold filteredDiagSingletonZeroProb wavg
      calc
        (∑ b : FilteredDiagAmbient q m r,
            (μ b : ℝ)
              * ((if b (filteredDiagDiagTuple (r := r) i) = 0 then (1 : ℝ) else 0)
                  + (if b (filteredDiagDiagTuple (r := r) j) = 0 then (1 : ℝ) else 0) - 1))
          =
        (∑ b : FilteredDiagAmbient q m r,
            ((μ b : ℝ) * (if b (filteredDiagDiagTuple (r := r) i) = 0 then (1 : ℝ) else 0)
              + (μ b : ℝ) * (if b (filteredDiagDiagTuple (r := r) j) = 0 then (1 : ℝ) else 0)
              - (μ b : ℝ))) := by
          refine Finset.sum_congr rfl ?_
          intro b hb
          ring
        _ =
        (∑ b : FilteredDiagAmbient q m r,
            (μ b : ℝ) * (if b (filteredDiagDiagTuple (r := r) i) = 0 then (1 : ℝ) else 0))
          +
        (∑ b : FilteredDiagAmbient q m r,
            (μ b : ℝ) * (if b (filteredDiagDiagTuple (r := r) j) = 0 then (1 : ℝ) else 0))
          -
        (∑ b : FilteredDiagAmbient q m r, (μ b : ℝ)) := by
          rw [Finset.sum_sub_distrib]
          rw [Finset.sum_add_distrib]
        _ =
        filteredDiagSingletonZeroProb (q := q) (m := m) (r := r) μ i
          + filteredDiagSingletonZeroProb (q := q) (m := m) (r := r) μ j - 1 := by
          unfold filteredDiagSingletonZeroProb wavg
          rw [hμ]
    linarith
  exact le_trans hinter hcontain

theorem filteredDiagCodebookZeroProb_triple_ge_sum_sub_two
    {m r : ℕ}
    (μ : FilteredDiagAmbient 2 m r → NNReal)
    (hμ : ∑ b : FilteredDiagAmbient 2 m r, (μ b : ℝ) = 1)
    {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    filteredDiagCodebookZeroProb (q := 2) (m := m) (r := r) μ
        (filteredDiagTripleCoeff i j k)
      ≥
    filteredDiagSingletonZeroProb (q := 2) (m := m) (r := r) μ i
      + filteredDiagSingletonZeroProb (q := 2) (m := m) (r := r) μ j
      + filteredDiagSingletonZeroProb (q := 2) (m := m) (r := r) μ k - 2 := by
  unfold filteredDiagCodebookZeroProb filteredDiagSingletonZeroProb wavg
  have hpoint :
      ∀ b : FilteredDiagAmbient 2 m r,
        (if b (filteredDiagDiagTuple (r := r) i) = 0 ∧
            b (filteredDiagDiagTuple (r := r) j) = 0 ∧
            b (filteredDiagDiagTuple (r := r) k) = 0 then (1 : ℝ) else 0)
          ≤
        (if (∑ l : Fin m,
              filteredDiagTripleCoeff i j k l * b (filteredDiagDiagTuple (r := r) l)) = 0
            then (1 : ℝ) else 0) := by
    intro b
    by_cases hbi : b (filteredDiagDiagTuple (r := r) i) = 0 <;>
      by_cases hbj : b (filteredDiagDiagTuple (r := r) j) = 0 <;>
      by_cases hbk : b (filteredDiagDiagTuple (r := r) k) = 0
    · have hsum :
          (∑ l : Fin m, filteredDiagTripleCoeff i j k l * b (filteredDiagDiagTuple (r := r) l)) = 0 := by
        apply Finset.sum_eq_zero
        intro l hl
        by_cases hli : l = i
        · subst hli
          simp [filteredDiagTripleCoeff, hbi]
        · by_cases hlj : l = j
          · subst hlj
            simp [filteredDiagTripleCoeff, hbj]
          · by_cases hlk : l = k
            · subst hlk
              simp [filteredDiagTripleCoeff, hbk]
            · simp [filteredDiagTripleCoeff, hli, hlj, hlk]
      simp [hbi, hbj, hbk, hsum]
    all_goals
      simp [hbi, hbj, hbk]
      split_ifs <;> norm_num
  have hcontain :
      ∑ b : FilteredDiagAmbient 2 m r,
          (μ b : ℝ)
            * (if b (filteredDiagDiagTuple (r := r) i) = 0 ∧
                  b (filteredDiagDiagTuple (r := r) j) = 0 ∧
                  b (filteredDiagDiagTuple (r := r) k) = 0 then (1 : ℝ) else 0)
        ≤
      ∑ b : FilteredDiagAmbient 2 m r,
          (μ b : ℝ)
            * (if (∑ l : Fin m,
                    filteredDiagTripleCoeff i j k l
                      * b (filteredDiagDiagTuple (r := r) l)) = 0 then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum ?_
    intro b hb
    exact mul_le_mul_of_nonneg_left (hpoint b) (show 0 ≤ (μ b : ℝ) by exact_mod_cast (μ b).2)
  have hinter :
      ∑ b : FilteredDiagAmbient 2 m r,
          (μ b : ℝ)
            * (if b (filteredDiagDiagTuple (r := r) i) = 0 ∧
                  b (filteredDiagDiagTuple (r := r) j) = 0 ∧
                  b (filteredDiagDiagTuple (r := r) k) = 0 then (1 : ℝ) else 0)
        ≥
      filteredDiagSingletonZeroProb (q := 2) (m := m) (r := r) μ i
        + filteredDiagSingletonZeroProb (q := 2) (m := m) (r := r) μ j
        + filteredDiagSingletonZeroProb (q := 2) (m := m) (r := r) μ k - 2 := by
    have hpoint' :
        ∀ b : FilteredDiagAmbient 2 m r,
          (μ b : ℝ)
            * ((if b (filteredDiagDiagTuple (r := r) i) = 0 ∧
                    b (filteredDiagDiagTuple (r := r) j) = 0 ∧
                    b (filteredDiagDiagTuple (r := r) k) = 0 then (1 : ℝ) else 0))
            ≥
          (μ b : ℝ)
            * ((if b (filteredDiagDiagTuple (r := r) i) = 0 then (1 : ℝ) else 0)
                + (if b (filteredDiagDiagTuple (r := r) j) = 0 then (1 : ℝ) else 0)
                + (if b (filteredDiagDiagTuple (r := r) k) = 0 then (1 : ℝ) else 0) - 2) := by
      intro b
      have hbase := indicator_triple_intersection_ge_sum_sub_two
        (A := fun x : FilteredDiagAmbient 2 m r => x (filteredDiagDiagTuple (r := r) i) = 0)
        (B := fun x : FilteredDiagAmbient 2 m r => x (filteredDiagDiagTuple (r := r) j) = 0)
        (C := fun x : FilteredDiagAmbient 2 m r => x (filteredDiagDiagTuple (r := r) k) = 0) b
      exact mul_le_mul_of_nonneg_left hbase (show 0 ≤ (μ b : ℝ) by exact_mod_cast (μ b).2)
    have hsum' :
        ∑ b : FilteredDiagAmbient 2 m r,
            (μ b : ℝ)
              * ((if b (filteredDiagDiagTuple (r := r) i) = 0 ∧
                      b (filteredDiagDiagTuple (r := r) j) = 0 ∧
                      b (filteredDiagDiagTuple (r := r) k) = 0 then (1 : ℝ) else 0))
          ≥
        ∑ b : FilteredDiagAmbient 2 m r,
            (μ b : ℝ)
              * ((if b (filteredDiagDiagTuple (r := r) i) = 0 then (1 : ℝ) else 0)
                  + (if b (filteredDiagDiagTuple (r := r) j) = 0 then (1 : ℝ) else 0)
                  + (if b (filteredDiagDiagTuple (r := r) k) = 0 then (1 : ℝ) else 0) - 2) := by
      exact Finset.sum_le_sum (fun b hb => hpoint' b)
    have hrew :
        (∑ b : FilteredDiagAmbient 2 m r,
            (μ b : ℝ)
              * ((if b (filteredDiagDiagTuple (r := r) i) = 0 then (1 : ℝ) else 0)
                  + (if b (filteredDiagDiagTuple (r := r) j) = 0 then (1 : ℝ) else 0)
                  + (if b (filteredDiagDiagTuple (r := r) k) = 0 then (1 : ℝ) else 0) - 2))
          =
        filteredDiagSingletonZeroProb (q := 2) (m := m) (r := r) μ i
          + filteredDiagSingletonZeroProb (q := 2) (m := m) (r := r) μ j
          + filteredDiagSingletonZeroProb (q := 2) (m := m) (r := r) μ k - 2 := by
      unfold filteredDiagSingletonZeroProb wavg
      calc
        (∑ b : FilteredDiagAmbient 2 m r,
            (μ b : ℝ)
              * ((if b (filteredDiagDiagTuple (r := r) i) = 0 then (1 : ℝ) else 0)
                  + (if b (filteredDiagDiagTuple (r := r) j) = 0 then (1 : ℝ) else 0)
                  + (if b (filteredDiagDiagTuple (r := r) k) = 0 then (1 : ℝ) else 0) - 2))
          =
        (∑ b : FilteredDiagAmbient 2 m r,
            ((μ b : ℝ) * (if b (filteredDiagDiagTuple (r := r) i) = 0 then (1 : ℝ) else 0)
              + (μ b : ℝ) * (if b (filteredDiagDiagTuple (r := r) j) = 0 then (1 : ℝ) else 0)
              + (μ b : ℝ) * (if b (filteredDiagDiagTuple (r := r) k) = 0 then (1 : ℝ) else 0)
              - 2 * (μ b : ℝ))) := by
          refine Finset.sum_congr rfl ?_
          intro b hb
          ring
        _ =
        (∑ b : FilteredDiagAmbient 2 m r,
            (μ b : ℝ) * (if b (filteredDiagDiagTuple (r := r) i) = 0 then (1 : ℝ) else 0))
          +
        (∑ b : FilteredDiagAmbient 2 m r,
            (μ b : ℝ) * (if b (filteredDiagDiagTuple (r := r) j) = 0 then (1 : ℝ) else 0))
          +
        (∑ b : FilteredDiagAmbient 2 m r,
            (μ b : ℝ) * (if b (filteredDiagDiagTuple (r := r) k) = 0 then (1 : ℝ) else 0))
          -
        2 * (∑ b : FilteredDiagAmbient 2 m r, (μ b : ℝ)) := by
          rw [Finset.sum_sub_distrib]
          rw [Finset.sum_add_distrib]
          rw [Finset.sum_add_distrib]
          rw [← Finset.mul_sum]
        _ =
        filteredDiagSingletonZeroProb (q := 2) (m := m) (r := r) μ i
          + filteredDiagSingletonZeroProb (q := 2) (m := m) (r := r) μ j
          + filteredDiagSingletonZeroProb (q := 2) (m := m) (r := r) μ k - 2 := by
          unfold filteredDiagSingletonZeroProb wavg
          rw [hμ]
          ring_nf
    linarith
  exact le_trans hinter hcontain

theorem exists_filteredDiagFoldedPairImpostor_of_singletonZeroProb_ge
    {q m r : ℕ} [NeZero q]
    (hq : 3 ≤ q) (hm : 2 ≤ m)
    (μ : FilteredDiagAmbient q m r → NNReal)
    (hμ : ∑ b : FilteredDiagAmbient q m r, (μ b : ℝ) = 1)
    (ε : ℝ)
    (hpi :
      ∀ i : Fin m,
        1 - ε ≤ filteredDiagSingletonZeroProb (q := q) (m := m) (r := r) μ i) :
    ∃ c : Fin m → ZMod q,
      filteredDiagFoldedCoeff c ∧
      (filteredDiagCoeffSupport c).card = 2 ∧
      1 - 2 * ε ≤ filteredDiagCodebookZeroProb (q := q) (m := m) (r := r) μ c := by
  classical
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have : (0 : ℕ) = 1 := by simpa [i, j] using congrArg Fin.val h
    omega
  refine ⟨filteredDiagPairCoeff (q := q) (m := m) i j, filteredDiagPairCoeff_folded hij, ?_, ?_⟩
  · rw [filteredDiagCoeffSupport_pair hq hij]
    simp [hij]
  · have hp :=
      filteredDiagCodebookZeroProb_pair_ge_sum_sub_one (q := q) (m := m) (r := r) μ hμ hij
    have hi' := hpi i
    have hj' := hpi j
    linarith

theorem exists_filteredDiagFoldedTripleImpostor_of_singletonZeroProb_ge
    {m r : ℕ}
    (hm : 3 ≤ m)
    (μ : FilteredDiagAmbient 2 m r → NNReal)
    (hμ : ∑ b : FilteredDiagAmbient 2 m r, (μ b : ℝ) = 1)
    (ε : ℝ)
    (hpi :
      ∀ i : Fin m,
        1 - ε ≤ filteredDiagSingletonZeroProb (q := 2) (m := m) (r := r) μ i) :
    ∃ c : Fin m → ZMod 2,
      filteredDiagFoldedCoeff c ∧
      (filteredDiagCoeffSupport c).card = 3 ∧
      1 - 3 * ε ≤ filteredDiagCodebookZeroProb (q := 2) (m := m) (r := r) μ c := by
  classical
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  let k : Fin m := ⟨2, by omega⟩
  have hij : i ≠ j := by
    intro h
    have : (0 : ℕ) = 1 := by simpa [i, j] using congrArg Fin.val h
    omega
  have hik : i ≠ k := by
    intro h
    have : (0 : ℕ) = 2 := by simpa [i, k] using congrArg Fin.val h
    omega
  have hjk : j ≠ k := by
    intro h
    have : (1 : ℕ) = 2 := by simpa [j, k] using congrArg Fin.val h
    omega
  refine ⟨filteredDiagTripleCoeff i j k, filteredDiagTripleCoeff_folded hij hik hjk, ?_, ?_⟩
  · exact filteredDiagCoeffSupport_card_triple hij hik hjk
  · have hp :=
      filteredDiagCodebookZeroProb_triple_ge_sum_sub_two
        (m := m) (r := r) μ hμ hij hik hjk
    have hi' := hpi i
    have hj' := hpi j
    have hk' := hpi k
    linarith

end

end UniqueGames.ConstantRegime
