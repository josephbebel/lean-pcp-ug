import Slice.YoungBasis.TopSet
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Lattice.Lemmas
open Finset

noncomputable section

namespace Slice.TopSetBallot

open scoped symmDiff

/-! # Ballot counting for top sets

This file proves the ballot (reflection principle) count for top sets: for `1 ≤ d` and `2d ≤ n`
there are `choose n d - choose n (d-1)` top sets of size `d`, i.e. `d`-subsets `B` of `Fin n`
satisfying `ballotCondition` (every prefix `{0, ..., k-1}` contains at most `k/2` elements of
`B`), the definition of top sets in `Slice.YoungBasis.TopSet`.
-/

/-! ## Prefix sets -/

/-- The prefix `{ i : Fin n | i.val < k }` as a finset. -/
def prefixSet (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.val < k

@[simp] lemma mem_prefixSet {n k : ℕ} {i : Fin n} : i ∈ prefixSet n k ↔ i.val < k := by
  simp [prefixSet]

lemma prefixSet_mono {n j k : ℕ} (hjk : j ≤ k) : prefixSet n j ⊆ prefixSet n k := by
  intro i hi
  simp only [mem_prefixSet] at hi ⊢
  exact lt_of_lt_of_le hi hjk

lemma card_prefixSet {n k : ℕ} (hk : k ≤ n) : (prefixSet n k).card = k := by
  classical
  -- count `{i : Fin n // i.val < k}` through an explicit equivalence with `Fin k`
  have hsub :
      Fintype.card { i : Fin n // i.val < k } = (prefixSet n k).card := by
    simpa [prefixSet, Finset.filter_filter] using
      (Fintype.card_subtype (α := Fin n) (p := fun i : Fin n => i.val < k))
  have hequiv : { i : Fin n // i.val < k } ≃ Fin k := by
    classical
    refine
      { toFun := fun i => ⟨i.1.val, i.2⟩
        invFun := fun j =>
          ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, j.isLt⟩
        left_inv := ?_
        right_inv := ?_ }
    · intro i
      apply Subtype.ext
      apply Fin.ext
      rfl
    · intro j
      apply Fin.ext
      rfl
  have hcardSubtype : Fintype.card { i : Fin n // i.val < k } = k := by
    simpa [Fintype.card_fin] using (Fintype.card_congr hequiv)
  simpa [hsub] using (hsub.symm.trans hcardSubtype)

lemma prefixCount_eq_card_inter_prefixSet {n : ℕ} (B : Finset (Fin n)) (k : ℕ) :
    prefixCount B k = (B ∩ prefixSet n k).card := by
  classical
  unfold prefixCount
  have h :
      B.filter (fun i : Fin n => i.val < k) = B ∩ prefixSet n k := by
    ext i
    simp [prefixSet, and_comm]
  simp [h]

lemma prefixSet_succ {n k : ℕ} (hk : k < n) :
    prefixSet n (k + 1) = insert (⟨k, hk⟩ : Fin n) (prefixSet n k) := by
  classical
  ext i
  constructor
  · intro hi
    have hi' : i.val < k + 1 := (mem_prefixSet).1 hi
    have : i.val < k ∨ i.val = k := Nat.lt_succ_iff_lt_or_eq.mp hi'
    cases this with
    | inl hlt =>
      have : i ∈ prefixSet n k := by simpa [mem_prefixSet] using hlt
      exact Finset.mem_insert_of_mem this
    | inr heq =>
      have : i = (⟨k, hk⟩ : Fin n) := by
        apply Fin.ext
        exact heq
      subst this
      exact Finset.mem_insert_self _ _
  · intro hi
    rcases Finset.mem_insert.mp hi with hi | hi
    · -- `i = k`
      subst hi
      simp [mem_prefixSet]
    · have : i.val < k := by simpa [mem_prefixSet] using (mem_prefixSet.mp hi)
      exact (mem_prefixSet).2 (lt_trans this (Nat.lt_succ_self k))

lemma prefixCount_succ {n : ℕ} (B : Finset (Fin n)) {k : ℕ} (hk : k < n) :
    prefixCount B (k + 1) =
      prefixCount B k + (if (⟨k, hk⟩ : Fin n) ∈ B then 1 else 0) := by
  classical
  let i0 : Fin n := ⟨k, hk⟩
  have hi0P : i0 ∉ prefixSet n k := by
    simp [prefixSet, i0]
  by_cases hi0 : i0 ∈ B
  · -- If `i0 ∈ B`, intersecting with `insert i0 (prefixSet n k)` inserts `i0`.
    have hi0not : i0 ∉ B ∩ prefixSet n k := by simp [hi0P]
    simp [prefixCount_eq_card_inter_prefixSet, prefixSet_succ (n := n) hk, i0, hi0, hi0not]
  · -- If `i0 ∉ B`, the intersection doesn't change.
    simp [prefixCount_eq_card_inter_prefixSet, prefixSet_succ (n := n) hk, i0, hi0]

/-! ## Symmetric difference card formula -/

lemma card_symmDiff {α : Type*} [DecidableEq α] (s t : Finset α) :
    #(s ∆ t) = #s + #t - 2 * #(s ∩ t) := by
  classical
  set c : ℕ := #(s ∩ t)
  have hdisj : Disjoint (s \ t) (t \ s) := disjoint_sdiff_sdiff
  have hsymm : #(s ∆ t) = #(s \ t) + #(t \ s) := by
    simpa [symmDiff, sup_eq_union] using (card_union_of_disjoint hdisj)
  have hs : #(s \ t) + c = #s := by
    simp [c, add_comm]
  have ht : #(t \ s) + c = #t := by
    simpa [c, inter_comm, add_comm] using (card_sdiff_add_card_inter t s)
  have hsum : #(s ∆ t) + (c + c) = #s + #t := by
    calc
      #(s ∆ t) + (c + c)
          = (#(s \ t) + #(t \ s)) + (c + c) := by simp [hsymm]
      _ = (#(s \ t) + c) + (#(t \ s) + c) := by omega
      _ = #s + #t := by simp [hs, ht]
  have hle : c + c ≤ #s + #t := by
    have hc1 : c ≤ #s := by
      omega
    have hc2 : c ≤ #t := by omega
    exact add_le_add hc1 hc2
  have : #s + #t - (c + c) = #(s ∆ t) := by
    exact (Nat.sub_eq_iff_eq_add hle).2 (by simpa [add_assoc, add_comm, add_left_comm] using hsum.symm)
  have hfinal : #(s ∆ t) = #s + #t - (c + c) := this.symm
  have htwo : 2 * c = c + c := by omega
  simpa [c, htwo] using hfinal

/-! ## Reflection map and prefix counts -/

/-- Reflect `B` across the prefix `k`: toggle membership in `B` for indices `< k`. -/
def reflect (n k : ℕ) (B : Finset (Fin n)) : Finset (Fin n) :=
  B ∆ prefixSet n k

@[simp] lemma reflect_def (n k : ℕ) (B : Finset (Fin n)) :
    reflect n k B = B ∆ prefixSet n k := rfl

lemma reflect_reflect (n k : ℕ) (B : Finset (Fin n)) : reflect n k (reflect n k B) = B := by
  classical
  ext i
  by_cases hp : i ∈ prefixSet n k <;> by_cases hb : i ∈ B <;>
    simp [reflect, hb]

lemma reflect_mem_iff {n k : ℕ} {B : Finset (Fin n)} {i : Fin n} (hi : i.val < k) :
    i ∈ reflect n k B ↔ i ∉ B := by
  classical
  -- `i ∈ B ∆ P` iff `i ∈ B` and `i ∉ P` or `i ∈ P` and `i ∉ B`.
  simp [reflect, prefixSet, Finset.mem_symmDiff, hi]

lemma reflect_inter_prefixSet_eq_sdiff {n j k : ℕ} (B : Finset (Fin n)) (hjk : j ≤ k) :
    (reflect n k B ∩ prefixSet n j) = (prefixSet n j \ B) := by
  classical
  ext i
  by_cases hij : i.val < j
  · have hik : i.val < k := lt_of_lt_of_le hij hjk
    -- Inside the prefix, membership in `reflect` is toggled.
    simp [reflect, prefixSet, Finset.mem_inter, Finset.mem_symmDiff, hij, hik]
  · have : i ∉ prefixSet n j := by simpa [mem_prefixSet] using hij
    simp [Finset.mem_inter, this]

lemma reflect_prefixCount_eq {n k j : ℕ} (B : Finset (Fin n)) (hjn : j ≤ n) (hjk : j ≤ k) :
    prefixCount (reflect n k B) j = j - prefixCount B j := by
  classical
  rw [prefixCount_eq_card_inter_prefixSet (n := n) (B := reflect n k B) (k := j)]
  rw [prefixCount_eq_card_inter_prefixSet (n := n) (B := B) (k := j)]
  have hinter :
      (reflect n k B ∩ prefixSet n j) = (prefixSet n j \ B) :=
    reflect_inter_prefixSet_eq_sdiff (n := n) (B := B) hjk
  rw [hinter, card_sdiff]
  have hcardPrefix : (prefixSet n j).card = j := card_prefixSet (n := n) (k := j) hjn
  simp [hcardPrefix]

lemma two_mul_prefixCount_reflect_lt_iff {n k j : ℕ} (B : Finset (Fin n)) (hjn : j ≤ n) (hjk : j ≤ k) :
    (2 * prefixCount (reflect n k B) j < j) ↔ (j < 2 * prefixCount B j) := by
  have hpc : prefixCount (reflect n k B) j = j - prefixCount B j :=
    reflect_prefixCount_eq (n := n) (k := k) (j := j) B hjn hjk
  have hle : prefixCount B j ≤ j := by
    classical
    rw [prefixCount_eq_card_inter_prefixSet (n := n) (B := B) (k := j)]
    have hsubset : B ∩ prefixSet n j ⊆ prefixSet n j := by
      intro i hi
      exact (Finset.mem_inter.1 hi).2
    have hcard : (B ∩ prefixSet n j).card ≤ (prefixSet n j).card := Finset.card_le_card hsubset
    simpa [card_prefixSet (n := n) (k := j) hjn] using hcard
  constructor <;> intro h <;> omega

lemma lt_two_mul_prefixCount_reflect_iff {n k j : ℕ} (B : Finset (Fin n)) (hjn : j ≤ n) (hjk : j ≤ k) :
    (j < 2 * prefixCount (reflect n k B) j) ↔ (2 * prefixCount B j < j) := by
  have hpc : prefixCount (reflect n k B) j = j - prefixCount B j :=
    reflect_prefixCount_eq (n := n) (k := k) (j := j) B hjn hjk
  have hle : prefixCount B j ≤ j := by
    classical
    rw [prefixCount_eq_card_inter_prefixSet (n := n) (B := B) (k := j)]
    have hsubset : B ∩ prefixSet n j ⊆ prefixSet n j := by
      intro i hi
      exact (Finset.mem_inter.1 hi).2
    have hcard : (B ∩ prefixSet n j).card ≤ (prefixSet n j).card := Finset.card_le_card hsubset
    simpa [card_prefixSet (n := n) (k := j) hjn] using hcard
  constructor <;> intro h <;> omega

lemma prefixCount_eq_card {n : ℕ} (B : Finset (Fin n)) : prefixCount B n = B.card := by
  classical
  -- Every `i : Fin n` satisfies `i.val < n`.
  simp [prefixCount]

/-! ## First violation / first positivity indices -/

lemma exists_badK_of_not_ballotCondition {n : ℕ} (B : Finset (Fin n))
    (hbad : ¬ ballotCondition (n := n) B) :
    ∃ k, k ≤ n ∧ k < 2 * prefixCount B k := by
  classical
  have hbad' : ¬ ∀ k, k ≤ n → 2 * prefixCount B k ≤ k := by
    simpa [ballotCondition] using hbad
  rcases not_forall.1 hbad' with ⟨k, hk⟩
  by_cases hkn : k ≤ n
  · have hnot : ¬ 2 * prefixCount B k ≤ k := by
      intro hle
      exact hk (fun _ => hle)
    exact ⟨k, hkn, Nat.lt_of_not_ge hnot⟩
  · -- If `k ≤ n` is false, the implication is trivially true, contradicting `hk`.
    have : k ≤ n → 2 * prefixCount B k ≤ k := by
      intro h
      exact False.elim (hkn h)
    exact False.elim (hk this)

lemma exists_posK_of_card {n d : ℕ} (C : Finset (Fin n)) (hC : C.card = d) (hd : 2 * (d + 1) ≤ n) :
    ∃ k, k ≤ n ∧ 2 * prefixCount C k < k := by
  classical
  -- Take `k = n` and use `prefixCount C n = C.card`.
  refine ⟨n, le_rfl, ?_⟩
  have : 2 * prefixCount C n = 2 * d := by simp [prefixCount_eq_card, hC]
  have hd' : 2 * d < n := by omega
  simpa [this] using hd'

/-- The first `k` where the ballot condition fails (i.e. `k < 2*prefixCount B k`). -/
def firstBadK {n : ℕ} (B : Finset (Fin n)) (hbad : ¬ ballotCondition (n := n) B) : ℕ :=
  Nat.find (exists_badK_of_not_ballotCondition (n := n) B hbad)

lemma firstBadK_spec {n : ℕ} (B : Finset (Fin n)) (hbad : ¬ ballotCondition (n := n) B) :
    firstBadK (n := n) B hbad ≤ n ∧
      firstBadK (n := n) B hbad < 2 * prefixCount B (firstBadK (n := n) B hbad) :=
  Nat.find_spec (exists_badK_of_not_ballotCondition (n := n) B hbad)

lemma firstBadK_le_of_witness {n : ℕ} (B : Finset (Fin n)) (hbad : ¬ ballotCondition (n := n) B) {k : ℕ}
    (hk : k ≤ n) (hkbad : k < 2 * prefixCount B k) :
    firstBadK (n := n) B hbad ≤ k := by
  classical
  by_contra hlt
  have hklt : k < firstBadK (n := n) B hbad := Nat.lt_of_not_ge hlt
  have hnot :
      ¬ (k ≤ n ∧ k < 2 * prefixCount B k) :=
    Nat.find_min (exists_badK_of_not_ballotCondition (n := n) B hbad) hklt
  exact hnot ⟨hk, hkbad⟩

lemma firstBadK_min {n : ℕ} (B : Finset (Fin n)) (hbad : ¬ ballotCondition (n := n) B) {j : ℕ}
    (hj : j < firstBadK (n := n) B hbad) :
    2 * prefixCount B j ≤ j := by
  classical
  have hjn : j ≤ n := le_trans (Nat.le_of_lt hj) (firstBadK_spec (n := n) B hbad).1
  have hnot :
      ¬ (j ≤ n ∧ j < 2 * prefixCount B j) :=
    Nat.find_min (exists_badK_of_not_ballotCondition (n := n) B hbad) hj
  have : ¬ j < 2 * prefixCount B j := by
    intro hlt
    exact hnot ⟨hjn, hlt⟩
  exact Nat.le_of_not_lt this

lemma firstBadK_pos {n : ℕ} (B : Finset (Fin n)) (hbad : ¬ ballotCondition (n := n) B) :
    0 < firstBadK (n := n) B hbad := by
  classical
  by_contra h
  have hk0 : firstBadK (n := n) B hbad = 0 := Nat.eq_zero_of_not_pos h
  have hkbad := (firstBadK_spec (n := n) B hbad).2
  -- Contradiction: `0 < 2*prefixCount B 0 = 0`.
  simp [hk0, prefixCount] at hkbad

lemma two_mul_prefixCount_firstBadK_eq {n : ℕ} (B : Finset (Fin n)) (hbad : ¬ ballotCondition (n := n) B) :
    2 * prefixCount B (firstBadK (n := n) B hbad) = firstBadK (n := n) B hbad + 1 := by
  classical
  set k₀ : ℕ := firstBadK (n := n) B hbad
  have hk₀_pos : 0 < k₀ := firstBadK_pos (n := n) B hbad
  have hk₀_le_n : k₀ ≤ n := (firstBadK_spec (n := n) B hbad).1
  have hk₀_bad : k₀ < 2 * prefixCount B k₀ := by
    simpa [k₀] using (firstBadK_spec (n := n) B hbad).2
  -- Work with `k = k₀ - 1`, so `k₀ = k + 1`.
  set k : ℕ := k₀ - 1
  have hk₀_eq : k₀ = k + 1 := by
    have hk₀1 : 1 ≤ k₀ := Nat.succ_le_iff.2 hk₀_pos
    have : k + 1 = k₀ := by simpa [k] using (Nat.sub_add_cancel hk₀1)
    exact this.symm
  have hk_lt_k₀ : k < k₀ := by
    simpa [k] using (Nat.sub_lt hk₀_pos (Nat.succ_pos 0))
  have hk_lt_n : k < n := lt_of_lt_of_le hk_lt_k₀ hk₀_le_n
  have hk_good : 2 * prefixCount B k ≤ k := by
    simpa [k₀] using firstBadK_min (n := n) B hbad hk_lt_k₀
  let i0 : Fin n := ⟨k, hk_lt_n⟩
  set δ : ℕ := if i0 ∈ B then 1 else 0
  have hsucc : prefixCount B k₀ = prefixCount B k + δ := by
    simpa [hk₀_eq, δ, i0] using (prefixCount_succ (n := n) B (k := k) hk_lt_n)
  have hδ : δ = 1 := by
    by_cases hi0 : i0 ∈ B
    · simp [δ, hi0]
    · have hδ0 : δ = 0 := by simp [δ, hi0]
      have hk₀_le : 2 * prefixCount B k₀ ≤ k := by
        have : prefixCount B k₀ = prefixCount B k := by simp [hsucc, hδ0]
        simpa [this] using hk_good
      have : k + 1 ≤ k := by
        have : k₀ ≤ k := le_trans (Nat.le_of_lt hk₀_bad) hk₀_le
        simp [hk₀_eq] at this
      exact (Nat.not_succ_le_self k this).elim
  -- Hence `prefixCount B k₀ = prefixCount B k + 1`.
  set c : ℕ := prefixCount B k
  have hc₀ : prefixCount B k₀ = c + 1 := by
    simp [c, hsucc, hδ]
  have hk_eq : k = 2 * c := by
    have hk_upper : 2 * c ≤ k := by simpa [c] using hk_good
    have hk_lower : k < 2 * c + 1 := by
      have hk₀_bad' : k + 1 < 2 * prefixCount B (k + 1) := by
        simpa [k₀, hk₀_eq] using hk₀_bad
      have hc₀' : prefixCount B (k + 1) = c + 1 := by
        simpa [k₀, hk₀_eq] using hc₀
      have : k + 1 < 2 * (c + 1) := by simpa [hc₀'] using hk₀_bad'
      omega
    omega
  calc
    2 * prefixCount B k₀
        = 2 * (c + 1) := by simp [hc₀]
    _ = k₀ + 1 := by
        omega

/-! ## First strict-positive index -/

/-- The first `k` such that `2 * prefixCount C k < k`. -/
def firstPosK {n : ℕ} (C : Finset (Fin n)) (hex : ∃ k, k ≤ n ∧ 2 * prefixCount C k < k) : ℕ :=
  Nat.find hex

lemma firstPosK_spec {n : ℕ} (C : Finset (Fin n)) (hex : ∃ k, k ≤ n ∧ 2 * prefixCount C k < k) :
    firstPosK (n := n) C hex ≤ n ∧ 2 * prefixCount C (firstPosK (n := n) C hex) < firstPosK (n := n) C hex :=
  Nat.find_spec hex

lemma firstPosK_le_of_witness {n : ℕ} (C : Finset (Fin n)) (hex : ∃ k, k ≤ n ∧ 2 * prefixCount C k < k) {k : ℕ}
    (hk : k ≤ n) (hkstrict : 2 * prefixCount C k < k) :
    firstPosK (n := n) C hex ≤ k := by
  classical
  by_contra hlt
  have hklt : k < firstPosK (n := n) C hex := Nat.lt_of_not_ge hlt
  have hnot :
      ¬ (k ≤ n ∧ 2 * prefixCount C k < k) :=
    Nat.find_min hex hklt
  exact hnot ⟨hk, hkstrict⟩

lemma firstPosK_min {n : ℕ} (C : Finset (Fin n)) (hex : ∃ k, k ≤ n ∧ 2 * prefixCount C k < k) {j : ℕ}
    (hj : j < firstPosK (n := n) C hex) :
    j ≤ 2 * prefixCount C j := by
  classical
  have hnot : ¬ (j ≤ n ∧ 2 * prefixCount C j < j) := Nat.find_min hex hj
  have hjn : j ≤ n := le_trans (Nat.le_of_lt hj) (firstPosK_spec (n := n) C hex).1
  have : ¬ 2 * prefixCount C j < j := by
    intro hlt
    exact hnot ⟨hjn, hlt⟩
  exact Nat.le_of_not_gt this

lemma firstPosK_pos {n : ℕ} (C : Finset (Fin n)) (hex : ∃ k, k ≤ n ∧ 2 * prefixCount C k < k) :
    0 < firstPosK (n := n) C hex := by
  classical
  by_contra h
  have hk0 : firstPosK (n := n) C hex = 0 := Nat.eq_zero_of_not_pos h
  have hk := (firstPosK_spec (n := n) C hex).2
  -- Contradiction: `2*prefixCount C 0 = 0` is not `< 0`.
  simp [hk0, prefixCount] at hk

lemma firstPosK_eq_two_mul_prefixCount_add_one {n : ℕ} (C : Finset (Fin n))
    (hex : ∃ k, k ≤ n ∧ 2 * prefixCount C k < k) :
    firstPosK (n := n) C hex = 2 * prefixCount C (firstPosK (n := n) C hex) + 1 := by
  classical
  set k₀ : ℕ := firstPosK (n := n) C hex
  have hk₀_pos : 0 < k₀ := firstPosK_pos (n := n) C hex
  have hk₀_le_n : k₀ ≤ n := (firstPosK_spec (n := n) C hex).1
  have hk₀_strict : 2 * prefixCount C k₀ < k₀ := by
    simpa [k₀] using (firstPosK_spec (n := n) C hex).2
  set k : ℕ := k₀ - 1
  have hk₀_eq : k₀ = k + 1 := by
    have hk₀1 : 1 ≤ k₀ := Nat.succ_le_iff.2 hk₀_pos
    have : k + 1 = k₀ := by simpa [k] using (Nat.sub_add_cancel hk₀1)
    exact this.symm
  have hk_lt_k₀ : k < k₀ := by
    simpa [k] using (Nat.sub_lt hk₀_pos (Nat.succ_pos 0))
  have hk_nonstrict : k ≤ 2 * prefixCount C k := by
    simpa [k₀] using firstPosK_min (n := n) C hex hk_lt_k₀
  have hk_lt_n : k < n := lt_of_lt_of_le hk_lt_k₀ hk₀_le_n
  let i0 : Fin n := ⟨k, hk_lt_n⟩
  have hsucc : prefixCount C k₀ = prefixCount C k + (if i0 ∈ C then 1 else 0) := by
    simpa [hk₀_eq, i0] using (prefixCount_succ (n := n) C (k := k) hk_lt_n)
  -- The last step must be `+1`, i.e. `i0 ∉ C`, otherwise `2*prefixCount` would be too large.
  have hi0 : i0 ∉ C := by
    by_contra hi0'
    have hpc : prefixCount C k₀ = prefixCount C k + 1 := by
      simp [hsucc, hi0']
    have hk₀_ge : k₀ ≤ 2 * prefixCount C k₀ := by
      -- `2 * prefixCount C k₀ = 2 * prefixCount C k + 2 ≥ k + 2 = k₀ + 1`.
      have : k₀ + 1 ≤ 2 * prefixCount C k₀ := by
        have h1 : k + 2 ≤ 2 * prefixCount C k + 2 := by omega
        have h2 : 2 * prefixCount C k₀ = 2 * prefixCount C k + 2 := by
          calc
            2 * prefixCount C k₀ = 2 * (prefixCount C k + 1) := by simp [hpc]
            _ = 2 * prefixCount C k + 2 := by omega
        have h3 : k + 2 = k₀ + 1 := by omega
        have : k + 2 ≤ 2 * prefixCount C k₀ := by simpa [h2] using h1
        simpa [h3] using this
      exact le_trans (Nat.le_succ k₀) this
    exact (Nat.not_le_of_gt hk₀_strict) hk₀_ge
  have hpc : prefixCount C k₀ = prefixCount C k := by
    simp [hsucc, hi0]
  -- Now `2*prefixCount C k₀` sits between `k` and `k₀ = k+1`, forcing equality.
  have hk_le : k ≤ 2 * prefixCount C k₀ := by
    simpa [hpc] using hk_nonstrict
  have hk_ge : 2 * prefixCount C k₀ ≤ k := by
    have : 2 * prefixCount C k₀ ≤ k := by
      have : 2 * prefixCount C k₀ < k + 1 := by simpa [hk₀_eq] using hk₀_strict
      exact Nat.lt_succ_iff.mp this
    exact this
  have hk_eq : k = 2 * prefixCount C k₀ := le_antisymm hk_le hk_ge
  -- `k₀ = k+1 = 2*prefixCount C k₀ + 1`.
  calc
    k₀ = k + 1 := hk₀_eq
    _ = 2 * prefixCount C k₀ + 1 := by simp [hk_eq]

/-! ## Cardinality of a reflected set -/

lemma card_reflect {n k : ℕ} (B : Finset (Fin n)) (hk : k ≤ n) :
    (reflect n k B).card = B.card + k - 2 * prefixCount B k := by
  classical
  have hP : (prefixSet n k).card = k := card_prefixSet (n := n) (k := k) hk
  have hI : #(B ∩ prefixSet n k) = prefixCount B k := by
    simp only [prefixCount_eq_card_inter_prefixSet (n := n) (B := B) (k := k)]
  -- `reflect n k B = B ∆ prefixSet n k`.
  simp only [reflect, card_symmDiff (s := B) (t := prefixSet n k), hP, Nat.add_comm, hI]


lemma prefixCount_le {n : ℕ} (B : Finset (Fin n)) (k : ℕ) :
    prefixCount B k ≤ k := by
  classical
  unfold prefixCount
  -- Inject into `Fin k` by taking the underlying value.
  let s : Finset (Fin n) := B.filter fun i => i.val < k
  have hle : Fintype.card s ≤ Fintype.card (Fin k) := by
    classical
    refine Fintype.card_le_of_injective (β := Fin k)
      (fun x : s =>
        ⟨x.1.val, (Finset.mem_filter.mp x.2).2⟩) ?_
    intro a b hab
    apply Subtype.ext
    apply Fin.ext
    simpa only using congrArg Fin.val hab
  have hle' : s.card ≤ k := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using hle
  simpa only [ge_iff_le] using hle'

/-! ### Reflection principle count (ballot numbers)

We count subsets `B ⊆ {0,...,n-1}` of size `d` satisfying `ballotCondition` and show this is
`choose n d - choose n (d-1)` for `2d ≤ n`.

The combinatorial proof follows the standard reflection principle: the set of "bad" sequences
(those violating the prefix positivity) is in bijection with sequences having one fewer `-1`,
yielding the binomial difference.
-/

/-- The set of `d`-subsets satisfying the ballot condition. -/
def ballotSubsets (n d : ℕ) : Finset (Finset (Fin n)) :=
  by
    classical
    exact (Finset.univ.powersetCard d).filter (fun B => ballotCondition (n := n) B)

lemma mem_ballotSubsets_iff {n d : ℕ} {B : Finset (Fin n)} :
    B ∈ ballotSubsets n d ↔ B.card = d ∧ ballotCondition (n := n) B := by
  classical
  simp only [ballotSubsets, mem_filter, mem_powersetCard, subset_univ, true_and]

/-! ### Top sets and ballot condition

`IsTopSet` is by definition the ballot condition.
-/

theorem isTopSet_iff_ballotCondition {n : ℕ} {B : Finset (Fin n)} :
    IsTopSet n B ↔ ballotCondition (n := n) B := by
  simp only [IsTopSet]

/-! ### Counting lemma -/

/-- The ballot-number formula: for `0 < d` and `2d ≤ n`, the number of `d`-subsets of `Fin n`
satisfying the ballot condition is `choose n d - choose n (d - 1)`. The case `d = 0` would need
the convention `choose n (-1) = 0`, so it is excluded. -/
lemma card_ballotSubsets_eq_choose_sub_choose {n d : ℕ} (hdpos : 0 < d) (hd : 2 * d ≤ n) :
    (ballotSubsets n d).card = Nat.choose n d - Nat.choose n (d - 1) := by
  classical
  -- Split `d`-subsets into good (ballot) and bad (first dip below 0), then use reflection.
  let allSubsets : Finset (Finset (Fin n)) := (Finset.univ.powersetCard d)
  let badSubsets : Finset (Finset (Fin n)) :=
    (Finset.univ.powersetCard d).filter (fun B => ¬ ballotCondition (n := n) B)
  have hsplit :
      (ballotSubsets n d).card + badSubsets.card = allSubsets.card := by
    simpa [ballotSubsets, allSubsets, badSubsets] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ.powersetCard d)
        (p := fun B : Finset (Fin n) => ballotCondition (n := n) B))
  have hall : allSubsets.card = Nat.choose n d := by
    simp only [card_powersetCard, card_univ, Fintype.card_fin, allSubsets]
  have hbad : badSubsets.card = Nat.choose n (d - 1) := by
    -- Reflection gives a bijection between bad `d`-subsets and all `(d-1)`-subsets.
    let allPred : Finset (Finset (Fin n)) := (Finset.univ.powersetCard (d - 1))
    have hreflect_invol (k : ℕ) (B : Finset (Fin n)) : reflect n k (reflect n k B) = B :=
      reflect_reflect (n := n) (k := k) B

    let BadType : Type := (↑badSubsets : Type)
    let AllType : Type := (↑allPred : Type)

    have hEqv : BadType ≃ AllType := by
      classical
      have hlt_dpred : 2 * (d - 1) < n := by omega

      let hexOf : ∀ y : AllType, ∃ k, k ≤ n ∧ 2 * prefixCount y.1 k < k := fun y => by
        refine ⟨n, le_rfl, ?_⟩
        have hycard : y.1.card = d - 1 := (Finset.mem_powersetCard.1 y.2).2
        simpa only [prefixCount_eq_card (n := n) (B := y.1), hycard, gt_iff_lt] using hlt_dpred

      let kPos : AllType → ℕ := fun y => firstPosK (n := n) y.1 (hexOf y)
      let kBad : BadType → ℕ := fun x => firstBadK (n := n) x.1 (Finset.mem_filter.1 x.2).2

      let f : BadType → AllType := fun x => by
        have hxmem : x.1 ∈ Finset.univ.powersetCard d := (Finset.mem_filter.1 x.2).1
        have hxcard : x.1.card = d := (Finset.mem_powersetCard.1 hxmem).2
        have hxbad : ¬ ballotCondition (n := n) x.1 := (Finset.mem_filter.1 x.2).2
        have hk_le : kBad x ≤ n := by
          simpa only [kBad] using (firstBadK_spec (n := n) x.1 hxbad).1
        have hk_eq : 2 * prefixCount x.1 (kBad x) = kBad x + 1 := by
          simpa only [kBad] using two_mul_prefixCount_firstBadK_eq (n := n) x.1 hxbad
        have hcardR : (reflect n (kBad x) x.1).card = d - 1 := by
          have hcard := card_reflect (n := n) (k := kBad x) x.1 hk_le
          omega
        refine ⟨reflect n (kBad x) x.1, ?_⟩
        refine Finset.mem_powersetCard.2 ⟨subset_univ _, hcardR⟩

      let g : AllType → BadType := fun y => by
        have hk₀_le : kPos y ≤ n := by
          simpa [kPos] using (firstPosK_spec (n := n) y.1 (hexOf y)).1
        have hk₀_strict : 2 * prefixCount y.1 (kPos y) < kPos y := by
          simpa [kPos] using (firstPosK_spec (n := n) y.1 (hexOf y)).2
        have hcardR : (reflect n (kPos y) y.1).card = d := by
          have hycard : y.1.card = d - 1 := (Finset.mem_powersetCard.1 y.2).2
          have hk₀_eq : kPos y = 2 * prefixCount y.1 (kPos y) + 1 := by
            simpa [kPos] using firstPosK_eq_two_mul_prefixCount_add_one (n := n) y.1 (hexOf y)
          have hcard := card_reflect (n := n) (k := kPos y) y.1 hk₀_le
          omega
        have hnotBallot : ¬ ballotCondition (n := n) (reflect n (kPos y) y.1) := by
          intro hbal
          have hle := hbal (kPos y) hk₀_le
          have hviol : kPos y < 2 * prefixCount (reflect n (kPos y) y.1) (kPos y) :=
            (lt_two_mul_prefixCount_reflect_iff (n := n) (k := kPos y) (j := kPos y) y.1 hk₀_le le_rfl).2 hk₀_strict
          exact (Nat.not_lt_of_ge hle hviol).elim
        refine ⟨reflect n (kPos y) y.1, ?_⟩
        refine (Finset.mem_filter.2 ?_)
        refine ⟨?_, hnotBallot⟩
        refine Finset.mem_powersetCard.2 ⟨subset_univ _, hcardR⟩

      refine
        { toFun := f
          invFun := g
          left_inv := ?_
          right_inv := ?_ }
      · intro x
        apply Subtype.ext
        have hxbad : ¬ ballotCondition (n := n) x.1 := (Finset.mem_filter.1 x.2).2
        have hk_le : kBad x ≤ n := by
          simpa [kBad] using (firstBadK_spec (n := n) x.1 hxbad).1
        have hk_bad : kBad x < 2 * prefixCount x.1 (kBad x) := by
          simpa [kBad] using (firstBadK_spec (n := n) x.1 hxbad).2
        -- Identify the index `kPos (f x)` and show it equals `kBad x`.
        have hkPos_le : kPos (f x) ≤ kBad x := by
          have hk_strict :
              2 * prefixCount (reflect n (kBad x) x.1) (kBad x) < kBad x := by
            simpa using
              (two_mul_prefixCount_reflect_lt_iff (n := n) (k := kBad x) (j := kBad x) x.1 hk_le le_rfl).2 hk_bad
          exact firstPosK_le_of_witness (n := n) (reflect n (kBad x) x.1) (hexOf (f x)) hk_le hk_strict
        have hkBad_le : kBad x ≤ kPos (f x) := by
          by_contra hlt
          have hkPos_lt : kPos (f x) < kBad x := Nat.lt_of_not_ge hlt
          have hkPos_le_n : kPos (f x) ≤ n := le_trans (Nat.le_of_lt hkPos_lt) hk_le
          have hkPos_strict :
              2 * prefixCount (reflect n (kBad x) x.1) (kPos (f x)) < kPos (f x) := by
            exact (firstPosK_spec (n := n) (f x).1 (hexOf (f x))).2
          have hkPos_violation : kPos (f x) < 2 * prefixCount x.1 (kPos (f x)) := by
            have := (two_mul_prefixCount_reflect_lt_iff (n := n) (k := kBad x) (j := kPos (f x)) x.1 hkPos_le_n
                (Nat.le_of_lt hkPos_lt)).1
              (by simpa using hkPos_strict)
            exact this
          have hkPos_good : 2 * prefixCount x.1 (kPos (f x)) ≤ kPos (f x) := by
            simpa [kBad] using firstBadK_min (n := n) x.1 hxbad hkPos_lt
          exact (Nat.not_lt_of_ge hkPos_good hkPos_violation).elim
        have hkEq : kPos (f x) = kBad x := le_antisymm hkPos_le hkBad_le
        -- Cancel two reflections.
        unfold g
        change reflect n (kPos (f x)) (f x).1 = x.1
        rw [hkEq]
        unfold f
        change reflect n (kBad x) (reflect n (kBad x) x.1) = x.1
        exact hreflect_invol (kBad x) x.1
      · intro y
        apply Subtype.ext
        have hycard : y.1.card = d - 1 := (Finset.mem_powersetCard.1 y.2).2
        have hk₀_le : kPos y ≤ n := by
          simpa [kPos] using (firstPosK_spec (n := n) y.1 (hexOf y)).1
        have hk₀_strict : 2 * prefixCount y.1 (kPos y) < kPos y := by
          simpa [kPos] using (firstPosK_spec (n := n) y.1 (hexOf y)).2
        have hkBad_le : kBad (g y) ≤ kPos y := by
          have hbad' : ¬ ballotCondition (n := n) (g y).1 := (Finset.mem_filter.1 (g y).2).2
          have hk₀_violation : kPos y < 2 * prefixCount (g y).1 (kPos y) := by
            -- The strict-positive index reflects to a ballot violation.
            have := (lt_two_mul_prefixCount_reflect_iff (n := n) (k := kPos y) (j := kPos y) y.1 hk₀_le le_rfl).2 hk₀_strict
            simpa [g] using this
          -- `kPos y` witnesses a violation for `(g y).1`, so `firstBadK` is at most `kPos y`.
          simpa [kBad] using firstBadK_le_of_witness (n := n) (g y).1 hbad' hk₀_le hk₀_violation
        have hkPos_le : kPos y ≤ kBad (g y) := by
          by_contra hlt
          have hkBad_lt : kBad (g y) < kPos y := Nat.lt_of_not_ge hlt
          have hkBad_le_n : kBad (g y) ≤ n := le_trans (Nat.le_of_lt hkBad_lt) hk₀_le
          have hbad' : ¬ ballotCondition (n := n) (g y).1 := (Finset.mem_filter.1 (g y).2).2
          have hkBad_violation : kBad (g y) < 2 * prefixCount (g y).1 (kBad (g y)) := by
            simpa [kBad] using (firstBadK_spec (n := n) (g y).1 hbad').2
          have hstrict : 2 * prefixCount y.1 (kBad (g y)) < kBad (g y) := by
            have := (lt_two_mul_prefixCount_reflect_iff (n := n) (k := kPos y) (j := kBad (g y)) y.1 hkBad_le_n
                (Nat.le_of_lt hkBad_lt)).1
              (by
                simpa [g] using hkBad_violation)
            exact this
          have hmin : kBad (g y) ≤ 2 * prefixCount y.1 (kBad (g y)) := by
            simpa [kPos] using firstPosK_min (n := n) y.1 (hexOf y) hkBad_lt
          exact (Nat.not_lt_of_ge hmin hstrict).elim
        have hkEq : kBad (g y) = kPos y := le_antisymm hkBad_le hkPos_le
        unfold f
        change reflect n (kBad (g y)) (g y).1 = y.1
        rw [hkEq]
        unfold g
        change reflect n (kPos y) (reflect n (kPos y) y.1) = y.1
        exact hreflect_invol (kPos y) y.1

    have hcard : badSubsets.card = allPred.card := by
      simpa [BadType, AllType, Fintype.card_coe] using (Fintype.card_congr hEqv)
    simpa [allPred] using (hcard.trans (Finset.card_powersetCard (d - 1) (Finset.univ : Finset (Fin n))))
  -- `#good = #all - #bad`
  have hgood : (ballotSubsets n d).card = allSubsets.card - badSubsets.card := by
    have := congrArg (fun m => m - badSubsets.card) hsplit
    simpa [Nat.add_sub_cancel] using this
  simp [hgood, hall, hbad]

/-! ### Counting top sets -/

/-- Top sets of size `d` are exactly the elements of `ballotSubsets n d`. -/
def topSetEquivBallotSubsets (n d : ℕ) : TopSet n d ≃ (↑(ballotSubsets n d) : Type) := by
  classical
  refine
    { toFun := fun T => ?_
      invFun := fun x => ?_
      left_inv := ?_
      right_inv := ?_ }
  · refine ⟨T.val, ?_⟩
    refine (mem_ballotSubsets_iff (n := n) (d := d) (B := T.val)).2 ?_
    refine ⟨T.card_eq, ?_⟩
    simpa [IsTopSet] using T.isTop
  · refine ⟨x.1, ?_, ?_⟩
    · exact ((mem_ballotSubsets_iff (n := n) (d := d) (B := x.1)).1 x.2).1
    · simpa [IsTopSet] using ((mem_ballotSubsets_iff (n := n) (d := d) (B := x.1)).1 x.2).2
  · intro T
    cases T
    rfl
  · intro x
    cases x
    rfl

/-- The number of top sets of size `d` in `Fin n` is `choose n d - choose n (d - 1)`, for `0 < d`
and `2d ≤ n`. -/
theorem card_topSet_eq_choose_sub_choose {n d : ℕ} (hdpos : 0 < d) (hd : 2 * d ≤ n) :
    Nat.card (TopSet n d) = Nat.choose n d - Nat.choose n (d - 1) := by
  classical
  have hcount : (ballotSubsets n d).card = Nat.choose n d - Nat.choose n (d - 1) :=
    card_ballotSubsets_eq_choose_sub_choose (n := n) (d := d) hdpos hd
  have hcard : Nat.card (TopSet n d) = (ballotSubsets n d).card := by
    calc
      Nat.card (TopSet n d)
          = Nat.card (↑(ballotSubsets n d) : Type) :=
            Nat.card_congr (topSetEquivBallotSubsets n d)
      _ = Fintype.card (↑(ballotSubsets n d) : Type) := by
            simp [Nat.card_eq_fintype_card]
      _ = (ballotSubsets n d).card := by
            simp
  simpa [hcard] using hcount

end Slice.TopSetBallot
