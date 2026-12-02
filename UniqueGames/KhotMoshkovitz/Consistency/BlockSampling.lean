import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-!
# Finite choices in the Section 6 consistency test

Reference: Khot–Moshkovitz, *Candidate Hard Unique Game*, §6 (the consistency test with parameter
`δ`).

The test samples a first `n`-block `S`, a mask `U ⊆ S`, a protected `k`-set `H ⊆ S`, and a second
`n`-block `R` with `S ∩ R = U ∪ H`. This file counts the protected sets with a prescribed union
with `U` (`card_protectedOverlapChoices`) and the second blocks with a prescribed overlap
(`card_ambientBlockChoices`). It defines the resulting weight `blockMaskTransitionWeight` of a
pair `(U, R)` given `S`, and proves that it is symmetric in `S` and `R`
(`blockMaskTransitionWeight_comm`) and is a probability distribution when `2n ≤ N`
(`blockMaskTransitionWeight_probability`). The real-valued queries are not treated here.
-/

namespace UniqueGames.KhotMoshkovitz

open Finset

/-- For `B ⊆ S`, the number of protected `k`-sets `H ⊆ S` with `U ∪ H = B` is
`C(|U|, k − |B \ U|)` when `U ⊆ B` and `|B \ U| ≤ k`, and `0` otherwise. The condition
`|B \ U| ≤ k` is needed because `k − |B \ U|` is truncated subtraction. -/
theorem card_protectedOverlapChoices {α : Type*} [DecidableEq α]
    (S B U : Finset α) (k : ℕ) (hB : B ⊆ S) :
    ((S.powersetCard k).filter (fun H => U ∪ H = B)).card =
      if U ⊆ B ∧ (B \ U).card ≤ k then U.card.choose (k - (B \ U).card) else 0 := by
  classical
  by_cases h : U ⊆ B ∧ (B \ U).card ≤ k
  · rw [ite_eq_left h]
    have heq : (S.powersetCard k).filter (fun H => U ∪ H = B) =
        (B.powersetCard k).filter (B \ U ⊆ ·) := by
      ext H
      simp only [mem_filter, mem_powersetCard]
      constructor
      · rintro ⟨⟨_, hHk⟩, hUH⟩
        refine ⟨⟨?_, hHk⟩, ?_⟩
        · rw [← hUH]
          exact subset_union_right
        · intro x hx
          have hxB := (mem_sdiff.mp hx).1
          rw [← hUH] at hxB
          exact (mem_union.mp hxB).resolve_left (mem_sdiff.mp hx).2
      · rintro ⟨⟨hHB, hHk⟩, hDH⟩
        refine ⟨⟨hHB.trans hB, hHk⟩, ?_⟩
        apply Subset.antisymm (union_subset h.1 hHB)
        intro x hx
        by_cases hxU : x ∈ U
        · exact mem_union_left _ hxU
        · exact mem_union_right _ (hDH (mem_sdiff.mpr ⟨hx, hxU⟩))
    rw [heq, card_filter_powersetCard_subset (B \ U) B k sdiff_subset h.2]
    congr 1
    rw [card_sdiff_of_subset h.1]
    have hcard := card_le_card h.1
    omega
  · rw [ite_eq_right h]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro H hH
    obtain ⟨hHmem, hUH⟩ := mem_filter.mp hH
    obtain ⟨_, hHk⟩ := mem_powersetCard.mp hHmem
    apply h
    constructor
    · rw [← hUH]
      exact subset_union_left
    · have hDH : B \ U ⊆ H := by
        intro x hx
        have hxB := (mem_sdiff.mp hx).1
        rw [← hUH] at hxB
        exact (mem_union.mp hxB).resolve_left (mem_sdiff.mp hx).2
      exact hHk ▸ card_le_card hDH

/-- The second blocks of the Section 6 test: the `n`-sets `R` with `S ∩ R = B`. -/
def ambientBlockChoices {N : ℕ} (S B : Finset (Fin N)) (n : ℕ) : Finset (Finset (Fin N)) :=
  (Finset.univ.powersetCard n).filter (fun R => S ∩ R = B)

/-- For `B ⊆ S` with `|B| ≤ n`, the second blocks with overlap exactly `B` are obtained by adding
`n − |B|` points outside `S` to `B`, so there are `C(N − |S|, n − |B|)` of them. -/
theorem card_ambientBlockChoices {N : ℕ} (S B : Finset (Fin N)) (n : ℕ)
    (hB : B ⊆ S) (hBn : B.card ≤ n) :
    (ambientBlockChoices S B n).card = (N - S.card).choose (n - B.card) := by
  classical
  have hbij : (ambientBlockChoices S B n).card =
      ((Sᶜ).powersetCard (n - B.card)).card := by
    apply card_bij' (fun R _ => R \ S) (fun T _ => B ∪ T)
    · intro R hR
      obtain ⟨hRn, hSR⟩ := mem_filter.mp hR
      obtain ⟨_, hRn⟩ := mem_powersetCard.mp hRn
      apply mem_powersetCard.mpr
      refine ⟨?_, ?_⟩
      · intro x hx
        exact mem_compl.mpr (mem_sdiff.mp hx).2
      · have hc := card_sdiff_add_card_inter R S
        rw [inter_comm R S, hSR, hRn] at hc
        omega
    · intro T hT
      obtain ⟨hTS, hTk⟩ := mem_powersetCard.mp hT
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
      · have hd : Disjoint B T := by
          apply disjoint_left.mpr
          intro x hxB hxT
          exact (mem_compl.mp (hTS hxT)) (hB hxB)
        rw [card_union_of_disjoint hd, hTk]
        omega
      · apply Subset.antisymm
        · intro x hx
          obtain ⟨hxS, hxBT⟩ := mem_inter.mp hx
          rcases mem_union.mp hxBT with hxB | hxT
          · exact hxB
          · exact False.elim ((mem_compl.mp (hTS hxT)) hxS)
        · intro x hx
          exact mem_inter.mpr ⟨hB hx, mem_union_left _ hx⟩
    · intro R hR
      obtain ⟨_, hSR⟩ := mem_filter.mp hR
      rw [← hSR, inter_comm, union_comm]
      exact sdiff_union_inter R S
    · intro T hT
      have hTS := (mem_powersetCard.mp hT).1
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hxB | hxT, hxS⟩
        · exact False.elim (hxS (hB hxB))
        · exact hxT
      · intro hxT
        exact ⟨Or.inr hxT, mem_compl.mp (hTS hxT)⟩
  rw [hbij, card_powersetCard, card_compl, Fintype.card_fin]

/-- If `2n ≤ N`, every overlap `B` inside an `n`-block `S` extends to some second block. -/
theorem ambientBlockChoices_nonempty {N n : ℕ} (hN : 2 * n ≤ N)
    (S B : Finset (Fin N)) (hS : S.card = n) (hB : B ⊆ S) :
    (ambientBlockChoices S B n).Nonempty := by
  have hBn : B.card ≤ n := hS ▸ Finset.card_le_card hB
  apply Finset.card_pos.mp
  rw [card_ambientBlockChoices S B n hB hBn, hS]
  exact Nat.choose_pos (by omega)

/-- The joint weight of the mask `U` and the second block `R`, conditional on the first `n`-block
`S`: the Bernoulli mass `(1 − δ)^|U| δ^(n − |U|)` of the mask, times the probability that a uniform
protected `k`-set `H ⊆ S` followed by a uniform second block with overlap `U ∪ H` gives `R`. The
paper uses `k = n / 2`. -/
noncomputable def blockMaskTransitionWeight {N : ℕ} (δ : ℝ) (n k : ℕ)
    (S R U : Finset (Fin N)) : ℝ :=
  if U ⊆ S then
    ((1 - δ) ^ U.card * δ ^ (n - U.card)) *
      ((∑ H ∈ S.powersetCard k, if R ∈ ambientBlockChoices S (U ∪ H) n then
        ((ambientBlockChoices S (U ∪ H) n).card : ℝ)⁻¹ else 0) / (n.choose k : ℝ))
  else 0

/-- For `|S| = |R| = n`, the weight is symmetric in `S` and `R`, so the transition is reversible.
-/
theorem blockMaskTransitionWeight_comm {N : ℕ} (δ : ℝ) (n k : ℕ)
    (S R U : Finset (Fin N)) (hS : S.card = n) (hR : R.card = n) :
    blockMaskTransitionWeight δ n k S R U = blockMaskTransitionWeight δ n k R S U := by
  classical
  have hformula (S R : Finset (Fin N)) (hS : S.card = n) (hR : R.card = n) :
      blockMaskTransitionWeight δ n k S R U =
        ((1 - δ) ^ U.card * δ ^ (n - U.card)) *
          ((if U ⊆ S ∩ R ∧ ((S ∩ R) \ U).card ≤ k then
            (U.card.choose (k - ((S ∩ R) \ U).card) : ℝ) else 0) *
            (((N - n).choose (n - (S ∩ R).card) : ℝ)⁻¹) / (n.choose k : ℝ)) := by
    have hB : (S ∩ R).card ≤ n := hS ▸ card_le_card inter_subset_left
    by_cases hUS : U ⊆ S
    · have hterm (H : Finset (Fin N)) :
          (if R ∈ ambientBlockChoices S (U ∪ H) n then
            ((ambientBlockChoices S (U ∪ H) n).card : ℝ)⁻¹ else 0) =
          if U ∪ H = S ∩ R then
            ((ambientBlockChoices S (S ∩ R) n).card : ℝ)⁻¹ else 0 := by
        by_cases he : U ∪ H = S ∩ R
        · rw [he]
          simp [ambientBlockChoices, hR]
        · have hn : R ∉ ambientBlockChoices S (U ∪ H) n := by
            simp only [ambientBlockChoices, mem_filter, mem_powersetCard, subset_univ,
              true_and, hR]
            exact Ne.symm he
          simp [hn, he]
      unfold blockMaskTransitionWeight
      rw [ite_eq_left hUS]
      simp_rw [hterm]
      simp only [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
      rw [card_protectedOverlapChoices S (S ∩ R) U k inter_subset_left,
        card_ambientBlockChoices S (S ∩ R) n inter_subset_left hB, hS]
      split_ifs <;> simp
    · have hn : ¬ (U ⊆ S ∩ R ∧ ((S ∩ R) \ U).card ≤ k) := by
        intro h
        exact hUS (h.1.trans inter_subset_left)
      simp [blockMaskTransitionWeight, hUS, hn]
  rw [hformula S R hS hR, hformula R S hR hS, inter_comm R S]

/-- If `2n ≤ N`, `k ≤ n` and `0 ≤ δ ≤ 1`, the weights given an `n`-block `S` are nonnegative and
sum to `1` over masks `U ⊆ S` and second blocks `R`. -/
theorem blockMaskTransitionWeight_probability {N n k : ℕ} (hN : 2 * n ≤ N)
    (hk : k ≤ n) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (S : Finset (Fin N)) (hS : S.card = n) :
    (∀ R U, 0 ≤ blockMaskTransitionWeight δ n k S R U) ∧
      (∑ U ∈ S.powerset, ∑ R ∈ Finset.univ.powersetCard n,
        blockMaskTransitionWeight δ n k S R U) = 1 := by
  classical
  constructor
  · intro R U
    unfold blockMaskTransitionWeight
    split_ifs
    · apply mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hδ _))
      apply div_nonneg _ (by positivity)
      apply Finset.sum_nonneg
      intro H _
      split_ifs <;> positivity
    · exact le_refl 0
  · have hrow (U : Finset (Fin N)) (hU : U ∈ S.powerset) :
        (∑ R ∈ Finset.univ.powersetCard n, blockMaskTransitionWeight δ n k S R U) =
          (1 - δ) ^ U.card * δ ^ (n - U.card) := by
      have hUS := mem_powerset.mp hU
      simp only [blockMaskTransitionWeight, ite_eq_left hUS, ← mul_sum, ← sum_div]
      rw [sum_comm]
      have hinner (H : Finset (Fin N)) (hH : H ∈ S.powersetCard k) :
          (∑ R ∈ Finset.univ.powersetCard n, if R ∈ ambientBlockChoices S (U ∪ H) n then
            ((ambientBlockChoices S (U ∪ H) n).card : ℝ)⁻¹ else 0) = 1 := by
        have hsub : U ∪ H ⊆ S := union_subset hUS (mem_powersetCard.mp hH).1
        have hnonempty := ambientBlockChoices_nonempty hN S (U ∪ H) hS hsub
        have hchoice : ambientBlockChoices S (U ∪ H) n ⊆ Finset.univ.powersetCard n :=
          filter_subset _ _
        rw [sum_ite_mem, inter_eq_right.mpr hchoice, sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ (by exact_mod_cast ne_of_gt hnonempty.card_pos)
      rw [sum_congr rfl hinner, sum_const, nsmul_eq_mul, mul_one, card_powersetCard, hS,
        div_self (by exact_mod_cast ne_of_gt (Nat.choose_pos hk)), mul_one]
    rw [sum_congr rfl hrow]
    have hprod := Finset.prod_add (fun _ : Fin N => 1 - δ) (fun _ => δ) S
    simp only [sub_add_cancel, prod_const_one, prod_const] at hprod
    calc
      _ = ∑ U ∈ S.powerset, (1 - δ) ^ U.card * δ ^ (S \ U).card := by
        apply sum_congr rfl
        intro U hU
        rw [card_sdiff_of_subset (mem_powerset.mp hU), hS]
      _ = 1 := hprod.symm

end UniqueGames.KhotMoshkovitz
