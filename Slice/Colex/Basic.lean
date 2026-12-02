import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sups
import Mathlib.Tactic
import Slice.Walk
import Slice.Basic
import Slice.BlockBump.Compression
import Slice.Compression.StepEnergy
import Slice.Colex.Omega

/-!
# The colex order on the Johnson slice

The colexicographic order on `Slice n r`, its rank encoding `colexRank S = ∑ x ∈ S, 2^x`, the
colex initial segments `colexSegment n r k`, and the convergence of greedy left-shifts toward a
target slice, measured by the weighted lower-count deficit `wTotalDeficit`. The file ends with
the compression convergence theorem `exists_leftCompressed_with_energy_le`: for `0 < r < n`,
every family of slices can be compressed to a left-compressed family of the same cardinality
without increasing the edge sum.
-/

open scoped BigOperators
open Finset
open Slice.Colex.Omega

namespace Slice

variable {n r : ℕ}

/-!
## Helper Lemmas

Finset and binary-representation lemmas used throughout the file.
-/

/-- Partitioning a finite set by a predicate: the cardinalities of the two parts sum to the
total. -/
lemma filter_complement_card_add {α : Type*} [DecidableEq α] (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (S.filter p).card + (S.filter (fun x => ¬p x)).card = S.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not S S p),
      Finset.filter_union_filter_not_eq]

/-- Two slices of the same cardinality that differ must have nonempty symmetric difference
in both directions. -/
lemma slice_sdiff_nonempty_of_mem_sdiff {n r : ℕ} {T S : Slice n r}
    {m : Fin n} (hm : m ∈ S.val \ T.val) :
    (T.val \ S.val).Nonempty := by
  have h_card_eq : T.val.card = S.val.card := by simp [T.property, S.property]
  have hmS : m ∈ S.val := (Finset.mem_sdiff.mp hm).1
  have hm_notT : m ∉ T.val := (Finset.mem_sdiff.mp hm).2
  by_contra hnone
  rw [Finset.not_nonempty_iff_eq_empty] at hnone
  have hSub : T.val ⊆ S.val := by
    intro z hz; by_contra hzS
    have : z ∈ T.val \ S.val := Finset.mem_sdiff.mpr ⟨hz, hzS⟩
    rw [hnone] at this; exact Finset.notMem_empty z this
  have hSS : T.val ⊂ S.val := Finset.ssubset_iff_subset_ne.mpr
    ⟨hSub, by intro heq; rw [heq] at hm_notT; exact hm_notT hmS⟩
  exact (lt_irrefl _) ((Finset.card_lt_card hSS).trans_le (le_of_eq h_card_eq.symm))

/-- If the symmetric difference of two finsets is empty, then they are equal. -/
lemma eq_of_symmDiff_empty {α : Type*} [DecidableEq α] {A B : Finset α}
    (h : (A \ B) ∪ (B \ A) = ∅) : A = B := by
  have hAB : A \ B = ∅ := by
    apply Finset.subset_empty.mp
    calc A \ B ⊆ (A \ B) ∪ (B \ A) := Finset.subset_union_left
      _ = ∅ := h
  have hBA : B \ A = ∅ := by
    apply Finset.subset_empty.mp
    calc B \ A ⊆ (A \ B) ∪ (B \ A) := Finset.subset_union_right
      _ = ∅ := h
  ext x
  constructor
  · intro hx
    by_contra hxB
    have : x ∈ A \ B := Finset.mem_sdiff.mpr ⟨hx, hxB⟩
    rw [hAB] at this; exact Finset.notMem_empty x this
  · intro hx
    by_contra hxA
    have : x ∈ B \ A := Finset.mem_sdiff.mpr ⟨hx, hxA⟩
    rw [hBA] at this; exact Finset.notMem_empty x this

/-- `Fin.val` is injective: distinct `Fin n` elements have distinct underlying naturals. -/
lemma fin_val_injective : Function.Injective (fun x : Fin n => (x : ℕ)) :=
  fun _ _ h => Fin.ext h

/-- Decomposition of a sum of powers of two by splitting off the maximum element. -/
lemma sum_pow_split_at_max (S : Finset ℕ) (hne : S.Nonempty) :
  ∑ x ∈ S, (2 : ℕ)^x
    = (2 : ℕ)^(S.max' hne) + ∑ x ∈ S.erase (S.max' hne), (2 : ℕ)^x := by
  classical
  have hmax_mem : S.max' hne ∈ S := max'_mem _ _
  calc ∑ x ∈ S, (2 : ℕ)^x
    _ = ∑ x ∈ insert (S.max' hne) (S.erase (S.max' hne)), (2 : ℕ)^x := by
        congr 1; exact (insert_erase hmax_mem).symm
    _ = (2 : ℕ)^(S.max' hne) + ∑ x ∈ S.erase (S.max' hne), (2 : ℕ)^x :=
        Finset.sum_insert (notMem_erase _ _)

/-- Every element in `S.erase (S.max' hne)` is strictly smaller than the maximum. -/
lemma le_of_mem_erase_lt_max {S : Finset ℕ} (hne : S.Nonempty) :
  ∀ x ∈ S.erase (S.max' hne), x < S.max' hne := by
  classical
  intro x hx
  have hxS : x ∈ S := (mem_erase.mp hx).2
  exact lt_of_le_of_ne (le_max' _ _ hxS) (ne_of_mem_erase hx)

/-- The sum of powers of two over a `Finset (Fin n)` equals the sum over its image in `ℕ`. -/
lemma colex_sum_map (S : Finset (Fin n)) :
  ∑ x ∈ S, (2 : ℕ) ^ (x : ℕ)
    = ∑ k ∈ S.image (fun x : Fin n => (x : ℕ)), (2 : ℕ) ^ k := by
  classical
  have hinj : Set.InjOn (fun x : Fin n => (x : ℕ)) S := fun x _ y _ h => Fin.ext h
  simp only [hinj, sum_image]

/-- The sum `∑ x ∈ S, 2^x` over any finite set of naturals below `m` is strictly less than `2^m`.
This underlies uniqueness of binary representation. -/
lemma sum_pow_two_lt {m : ℕ} :
    ∀ S : Finset ℕ, (∀ x ∈ S, x < m) →
      ∑ x ∈ S, (2 : ℕ) ^ x < (2 : ℕ) ^ m := by
  classical
  refine Nat.rec ?base ?step m
  · intro S hS
    have : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      exact (Nat.not_lt_zero _ ) (hS x hx)
    simp only [this, sum_empty, Nat.zero_eq, pow_zero, zero_lt_one]
  · intro m ih S hS
    have h_le : ∀ x ∈ S, x ≤ m := by
      intro x hx
      exact Nat.lt_succ_iff.mp (hS x hx)
    by_cases hm : m ∈ S
    · have hx_lt : ∀ x ∈ S.erase m, x < m := by
        intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hx_ne, hx_mem⟩
        have hx_le := h_le x hx_mem
        exact lt_of_le_of_ne hx_le hx_ne
      have hsum :
          ∑ x ∈ S, (2 : ℕ) ^ x =
            (2 : ℕ) ^ m + ∑ x ∈ S.erase m, (2 : ℕ) ^ x := by
        have hdecomp : insert m (S.erase m) = S := Finset.insert_erase hm
        have hnot : m ∉ S.erase m := Finset.notMem_erase m S
        rw [← hdecomp, Finset.sum_insert hnot]
        simp only [erase_insert_eq_erase, mem_erase, ne_eq, not_true_eq_false, false_and,
          not_false_eq_true, erase_eq_of_notMem]
      have hrec := ih (S.erase m) hx_lt
      have hlt :
          (2 : ℕ) ^ m + ∑ x ∈ S.erase m, (2 : ℕ) ^ x <
            (2 : ℕ) ^ m + (2 : ℕ) ^ m := Nat.add_lt_add_left hrec _
      have hpow :
          (2 : ℕ) ^ m + (2 : ℕ) ^ m = (2 : ℕ) ^ Nat.succ m := by
        calc
          (2 : ℕ) ^ m + (2 : ℕ) ^ m = 2 * (2 : ℕ) ^ m := by
            simpa only using (two_mul ((2 : ℕ) ^ m)).symm
          _ = (2 : ℕ) ^ Nat.succ m := by simp [Nat.pow_succ, Nat.mul_comm]
      have hfinal := lt_of_lt_of_eq hlt hpow
      simpa only [hsum, Nat.succ_eq_add_one, gt_iff_lt] using hfinal
    · have hx_lt : ∀ x ∈ S, x < m := by
        intro x hx
        have hx_le := h_le x hx
        have hx_ne : x ≠ m := by
          intro h; subst h; exact hm hx
        exact lt_of_le_of_ne hx_le hx_ne
      have hrec := ih S hx_lt
      have hpow : (2 : ℕ) ^ m < (2 : ℕ) ^ Nat.succ m := by
        simp only [Nat.succ_eq_add_one, Nat.pow_succ, Nat.mul_comm, Nat.ofNat_pos, pow_pos,
          lt_mul_iff_one_lt_left, Nat.one_lt_ofNat]
      exact lt_trans hrec hpow

/-- If the maximum of `A` is strictly less than the maximum of `B` (both nonempty),
then the sum of `2^x` over `A` is strictly less than over `B`. -/
lemma sum_pow_two_lt_of_max_lt {A B : Finset ℕ}
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hmax : A.max' hAne < B.max' hBne) :
    ∑ x ∈ A, (2 : ℕ)^x < ∑ x ∈ B, (2 : ℕ)^x := by
  have splitA := sum_pow_split_at_max A hAne
  have splitB := sum_pow_split_at_max B hBne
  have hA_bound : ∑ x ∈ A.erase (A.max' hAne), (2 : ℕ)^x < (2 : ℕ)^(A.max' hAne) :=
    sum_pow_two_lt (A.erase (A.max' hAne)) (fun x hx => le_of_mem_erase_lt_max hAne x hx)
  calc ∑ x ∈ A, (2 : ℕ)^x
    _ = (2 : ℕ)^(A.max' hAne) + ∑ x ∈ A.erase (A.max' hAne), (2 : ℕ)^x := splitA
    _ < (2 : ℕ)^(A.max' hAne) + (2 : ℕ)^(A.max' hAne) := Nat.add_lt_add_left hA_bound _
    _ = 2 * (2 : ℕ)^(A.max' hAne) := by ring
    _ = (2 : ℕ)^(A.max' hAne + 1) := by rw [Nat.pow_succ]; ring
    _ ≤ (2 : ℕ)^(B.max' hBne) := by
        apply Nat.pow_le_pow_right (by norm_num : 1 ≤ 2)
        omega
    _ ≤ (2 : ℕ)^(B.max' hBne) + ∑ x ∈ B.erase (B.max' hBne), (2 : ℕ)^x := Nat.le_add_right _ _
    _ = ∑ x ∈ B, (2 : ℕ)^x := splitB.symm

/-- Injectivity of the binary representation map: if two finite sets of naturals have the same
sum of powers of two, they are equal. This is the finite-set version of uniqueness of binary
representation. -/
lemma sum_pows_two_finset_inj {A B : Finset ℕ}
  (h : ∑ x ∈ A, (2 : ℕ)^x = ∑ y ∈ B, (2 : ℕ)^y) : A = B := by
  classical
  have key : ∀ n : ℕ, ∀ A B : Finset ℕ, A.card ≤ n →
    (∑ x ∈ A, (2 : ℕ)^x = ∑ y ∈ B, (2 : ℕ)^y) → A = B := by
    intro n
    induction' n with n ih
    · intro A B hcard hsum
      have hA : A = ∅ := Finset.card_eq_zero.mp (by omega)
      have hB : B = ∅ := by
        rw [hA] at hsum
        simp only [Finset.sum_empty] at hsum
        by_contra h_ne
        have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr h_ne
        have : (0 : ℕ) < ∑ y ∈ B, 2^y :=
          Finset.sum_pos (fun _ _ => by norm_num) hBne
        omega
      rw [hA, hB]

    intro A B hcard_A hsum
    by_cases hA : A = ∅
    · have hB : B = ∅ := by
        by_contra hBne
        have hBne' : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hBne
        have : (0 : ℕ) < ∑ y ∈ B, 2^y :=
          Finset.sum_pos (fun _ _ => by norm_num) hBne'
        rw [hA] at hsum
        simp only [Finset.sum_empty] at hsum
        omega
      rw [hA, hB]

    by_cases hB : B = ∅
    · have hA' : A = ∅ := by
        by_contra hAne
        have hAne' : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAne
        have : (0 : ℕ) < ∑ x ∈ A, 2^x :=
          Finset.sum_pos (fun _ _ => by norm_num) hAne'
        rw [hB] at hsum
        simp only [Finset.sum_empty] at hsum
        omega
      exact absurd hA' hA

    have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
    have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB

    have splitA := sum_pow_split_at_max A hAne
    have splitB := sum_pow_split_at_max B hBne

    -- Max elements must be equal
    have max_eq : A.max' hAne = B.max' hBne := by
      by_contra hne
      cases' Ne.lt_or_gt hne with hlt hgt
      · exact (ne_of_lt (sum_pow_two_lt_of_max_lt hAne hBne hlt)) hsum
      · exact (ne_of_lt (sum_pow_two_lt_of_max_lt hBne hAne hgt)) hsum.symm

    -- Cancel the equal max and recurse
    have hsum_tails : ∑ x ∈ A.erase (A.max' hAne), (2 : ℕ)^x =
                      ∑ x ∈ B.erase (B.max' hBne), (2 : ℕ)^x := by
      have : (2 : ℕ)^(A.max' hAne) + ∑ x ∈ A.erase (A.max' hAne), (2 : ℕ)^x =
             (2 : ℕ)^(B.max' hBne) + ∑ x ∈ B.erase (B.max' hBne), (2 : ℕ)^x := by
        rw [← splitA, ← splitB]; exact hsum
      have h_pow_eq : (2 : ℕ)^(A.max' hAne) = (2 : ℕ)^(B.max' hBne) := by rw [max_eq]
      rw [← h_pow_eq] at this
      exact Nat.add_left_cancel this

    have hcard_erase : (A.erase (A.max' hAne)).card ≤ n := by
      have : (A.erase (A.max' hAne)).card < A.card := Finset.card_erase_lt_of_mem (Finset.max'_mem _ _)
      omega

    have erase_eq := ih (A.erase (A.max' hAne)) (B.erase (B.max' hBne)) hcard_erase hsum_tails

    have hA_decomp : A = insert (A.max' hAne) (A.erase (A.max' hAne)) := (Finset.insert_erase (Finset.max'_mem _ _)).symm
    have hB_decomp : B = insert (B.max' hBne) (B.erase (B.max' hBne)) := (Finset.insert_erase (Finset.max'_mem _ _)).symm
    rw [hA_decomp, hB_decomp, erase_eq, max_eq]

  exact key A.card A B (by omega) h

/-!
## Colexicographic Order on Slices

The **colexicographic (colex) order** on `r`-subsets of `Fin n` compares two slices by their
largest differing element: `A < B` in colex if the maximum element of the symmetric difference
`A Δ B` belongs to `B \ A` (equivalently, is absent from `A`).

Its role for left-compressed families:
- Colex initial segments are closed under left-shifts (`colexSegment_closed`).
- The colex rank `∑ x ∈ S, 2^x` strictly increases with colex order.
- Two colex downsets of the same cardinality coincide (`leftCompressed_unique_by_card`).
-/

/-- **Colexicographic order on slices (witness form).**

`colexLT A B` holds if there exists a maximum element `m` of the symmetric difference
`(A \ B) ∪ (B \ A)` such that `m ∈ B \ A`. Equivalently, the largest coordinate where
`A` and `B` differ belongs to `B` but not to `A`.

This is the standard colex (or "squashed") order on `r`-subsets. -/
def colexLT (A B : Slice n r) : Prop :=
  ∃ m : Fin n,
    m ∈ (A.1 \ B.1) ∪ (B.1 \ A.1) ∧
    (∀ x ∈ (A.1 \ B.1) ∪ (B.1 \ A.1), x ≤ m) ∧
    m ∈ (B.1 \ A.1)

/-- Unfolding of the definition of `colexLT` (it holds by `Iff.rfl`). -/
lemma colexLT.swap {A B : Slice n r} :
  colexLT A B ↔ ∃ m, m ∈ (A.1 \ B.1) ∪ (B.1 \ A.1) ∧
                     (∀ x ∈ (A.1 \ B.1) ∪ (B.1 \ A.1), x ≤ m) ∧
                     m ∈ (B.1 \ A.1) := Iff.rfl

/-- The **colex rank** of a slice is the sum `∑ x ∈ S, 2^x`, which provides a numerical
encoding that strictly increases with colex order. This gives an order embedding into `ℕ`. -/
def colexRank (S : Slice n r) : ℕ :=
  ∑ x ∈ S.val, (2 : ℕ) ^ (x : ℕ)

/-- Decompose colexRank as sum over diff plus sum over intersection. -/
lemma colexRank_eq_diff_add_inter {n r : ℕ} (S T : Slice n r) :
    colexRank S = ∑ x ∈ (S.val \ T.val), (2:ℕ)^(x:ℕ) + ∑ x ∈ (S.val ∩ T.val), (2:ℕ)^(x:ℕ) := by
  have hdisj : Disjoint (S.val \ T.val) (S.val ∩ T.val) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hx').2
  have hunion : (S.val \ T.val) ∪ (S.val ∩ T.val) = S.val := by
    ext x; constructor
    · intro hx; rcases Finset.mem_union.mp hx with hx | hx
      · exact (Finset.mem_sdiff.mp hx).1
      · exact (Finset.mem_inter.mp hx).1
    · intro hx; by_cases hxT : x ∈ T.val
      · exact Finset.mem_union.mpr <| Or.inr (Finset.mem_inter.mpr ⟨hx, hxT⟩)
      · exact Finset.mem_union.mpr <| Or.inl (Finset.mem_sdiff.mpr ⟨hx, hxT⟩)
  unfold colexRank
  calc ∑ x ∈ S.val, (2:ℕ)^(x:ℕ)
    _ = ∑ x ∈ (S.val \ T.val) ∪ (S.val ∩ T.val), (2:ℕ)^(x:ℕ) := by rw [hunion]
    _ = ∑ x ∈ (S.val \ T.val), (2:ℕ)^(x:ℕ) + ∑ x ∈ (S.val ∩ T.val), (2:ℕ)^(x:ℕ) :=
        Finset.sum_union hdisj

/-- Strictly smaller colex rank implies strict colex order.

This is the converse to `colexRank_lt_of_colexLT`: together they show that `colexRank` is a
strict order embedding from `(Slice n r, colexLT)` into `(ℕ, <)`. -/
lemma rank_lt_implies_colexLT {n r : ℕ} {A B : Slice n r}
  (h : colexRank A < colexRank B) : colexLT A B := by
  classical
  set X := A.val \ B.val
  set Y := B.val \ A.val

  have hA : colexRank A = ∑ x ∈ X, (2:ℕ)^(x:ℕ) + ∑ x ∈ (A.val ∩ B.val), (2:ℕ)^(x:ℕ) :=
    colexRank_eq_diff_add_inter A B

  have hB : colexRank B = ∑ x ∈ Y, (2:ℕ)^(x:ℕ) + ∑ x ∈ (A.val ∩ B.val), (2:ℕ)^(x:ℕ) := by
    rw [colexRank_eq_diff_add_inter B A, Finset.inter_comm]

  -- Cancel the common sum over `A ∩ B`.
  have : (∑ x ∈ X, (2:ℕ)^(x:ℕ)) < (∑ x ∈ Y, (2:ℕ)^(x:ℕ)) := by
    have := h
    simpa [hA, hB, Nat.add_left_cancel_iff] using this

  -- Binary-weight argument: the maximum `m` of `X ∪ Y` lies in `Y`.
  have hXY_ne : (X ∪ Y).Nonempty := by
    -- If empty, then A=B, contradicting strict inequality.
    by_contra h0
    have : X = ∅ ∧ Y = ∅ := by
      have hx : X ⊆ (X ∪ Y) := Finset.subset_union_left
      have hy : Y ⊆ (X ∪ Y) := Finset.subset_union_right
      have hempty : (X ∪ Y) = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0
      have hx0 : X = ∅ := by
        apply Finset.subset_empty.mp
        rw [← hempty]
        exact hx
      have hy0 : Y = ∅ := by
        apply Finset.subset_empty.mp
        rw [← hempty]
        exact hy
      exact ⟨hx0, hy0⟩
    have : colexRank A = colexRank B := by
      simp [hA, hB, this.1, this.2]
    exact (ne_of_lt h) this
  obtain ⟨m, hm_in, hm_max⟩ :=
    Finset.exists_max_image (X ∪ Y) (fun x => x) hXY_ne
  have hmY : m ∈ Y := by
    -- If `m ∈ X`, the left sum is at least `2^m`, while the right sum is below `2^m`.
    by_contra hm_not
    have hmX : m ∈ X := by
      rcases Finset.mem_union.mp hm_in with hX | hY
      · exact hX
      · exact (hm_not hY).elim
    have allY_lt : ∀ y ∈ Y, y < m := fun y hy =>
      lt_of_le_of_ne (hm_max y (Finset.mem_union.mpr <| Or.inr hy))
        (by intro h; exact hm_not (by simpa [h] using hy))
    have left_ge : (2:ℕ)^(m:ℕ) ≤ ∑ x ∈ X, (2:ℕ)^(x:ℕ) := by
      have hsub : ({m} : Finset (Fin n)) ⊆ X := Finset.singleton_subset_iff.mpr hmX
      have : ∑ x ∈ ({m} : Finset (Fin n)), (2:ℕ)^(x:ℕ) ≤ ∑ x ∈ X, (2:ℕ)^(x:ℕ) :=
        Finset.sum_le_sum_of_subset hsub
      simpa using this
    have right_lt : ∑ x ∈ Y, (2:ℕ)^(x:ℕ) < (2:ℕ)^(m:ℕ) := by
      have : ∑ y ∈ Y, (2:ℕ)^(y:ℕ) =
             ∑ k ∈ (Y.image Fin.val), (2:ℕ)^k := by
        simp [Finset.sum_image, Fin.ext_iff]
      have hy : ∀ k ∈ (Y.image Fin.val), k < (m:ℕ) := by
        intro k hk; rcases Finset.mem_image.mp hk with ⟨y, hy, rfl⟩; exact allY_lt y hy
      rw [this]
      exact sum_pow_two_lt (m := (m:ℕ)) (S := Y.image Fin.val) hy
    have hsumXY : ∑ x ∈ X, (2:ℕ)^(x:ℕ) < ∑ x ∈ Y, (2:ℕ)^(x:ℕ) := this
    have : (2:ℕ)^(m:ℕ) < (2:ℕ)^(m:ℕ) := calc (2:ℕ)^(m:ℕ)
      _ ≤ ∑ x ∈ X, (2:ℕ)^(x:ℕ) := left_ge
      _ < ∑ x ∈ Y, (2:ℕ)^(x:ℕ) := hsumXY
      _ < (2:ℕ)^(m:ℕ) := right_lt
    exact absurd this (lt_irrefl _)
  refine ⟨m, ?_, ?_, ?_⟩
  · exact Finset.mem_union.mpr <| Or.inr hmY
  · intro x hx; exact hm_max x hx
  · simpa [X, Y] using hmY

/-- Strict colex order implies strictly smaller colex rank. Together with `rank_lt_implies_colexLT`,
this establishes that `colexRank` is a strict order embedding. -/
lemma colexRank_lt_of_colexLT {A B : Slice n r} (h : colexLT A B) :
    colexRank A < colexRank B := by
  classical
  rcases h with ⟨m, hm_union, hbound, hm_in⟩
  have hm_B : m ∈ B.val := (Finset.mem_sdiff.mp hm_in).1
  have hm_notA : m ∉ A.val := (Finset.mem_sdiff.mp hm_in).2
  set diffBA := B.val \ A.val
  set diffAB := A.val \ B.val
  set inter := A.val ∩ B.val
  have hdisjB : Disjoint diffBA inter := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    have hx_notA : x ∉ A.val := (Finset.mem_sdiff.mp hx).2
    exact hx_notA (Finset.mem_inter.mp hx').1
  have hdisjA : Disjoint diffAB inter := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    have hx_notB : x ∉ B.val := (Finset.mem_sdiff.mp hx).2
    exact hx_notB (Finset.mem_inter.mp hx').2
  have hcoverB : diffBA ∪ inter = B.val := by
    ext x
    constructor
    · intro hx
      cases Finset.mem_union.mp hx with
      | inl h => exact (Finset.mem_sdiff.mp h).1
      | inr h => exact (Finset.mem_inter.mp h).2
    · intro hx
      by_cases hxA : x ∈ A.val
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hxA, hx⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hx, hxA⟩))
  have hcoverA : diffAB ∪ inter = A.val := by
    ext x
    constructor
    · intro hx
      cases Finset.mem_union.mp hx with
      | inl h => exact (Finset.mem_sdiff.mp h).1
      | inr h => exact (Finset.mem_inter.mp h).1
    · intro hx
      by_cases hxB : x ∈ B.val
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hx, hxB⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hx, hxB⟩))
  have hB :
      colexRank B =
        ∑ x ∈ diffBA, (2 : ℕ) ^ (x : ℕ) + ∑ x ∈ inter, (2 : ℕ) ^ (x : ℕ) := by
    unfold colexRank
    rw [← hcoverB]
    exact Finset.sum_union hdisjB
  have hA :
      colexRank A =
        ∑ x ∈ diffAB, (2 : ℕ) ^ (x : ℕ) + ∑ x ∈ inter, (2 : ℕ) ^ (x : ℕ) := by
    unfold colexRank
    rw [← hcoverA]
    exact Finset.sum_union hdisjA
  have hx_lt : ∀ x ∈ diffAB, x < m := by
    intro x hx
    have hx_union :
        x ∈ (A.val \ B.val) ∪ (B.val \ A.val) :=
      Finset.mem_union.mpr (Or.inl hx)
    have hx_le := hbound x hx_union
    have hx_ne : x ≠ m := by
      intro h
      subst h
      exact hm_notA ((Finset.mem_sdiff.mp hx).1)
    exact lt_of_le_of_ne hx_le hx_ne
  have hmap_lt :
      ∀ k ∈ (diffAB.image Fin.val), k < (m : ℕ) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
    exact hx_lt x hx
  have hsum_lt :
      ∑ x ∈ diffAB, (2 : ℕ) ^ (x : ℕ) < (2 : ℕ) ^ (m : ℕ) := by
    have := sum_pow_two_lt (m := (m : ℕ))
        (S := diffAB.image Fin.val) hmap_lt
    simpa [colex_sum_map diffAB] using this
  have hge :
      (2 : ℕ) ^ (m : ℕ) ≤ ∑ x ∈ diffBA, (2 : ℕ) ^ (x : ℕ) := by
    have : ∑ x ∈ ({m} : Finset (Fin n)), (2 : ℕ) ^ (x : ℕ) ≤ ∑ x ∈ diffBA, (2 : ℕ) ^ (x : ℕ) :=
      Finset.sum_le_sum_of_subset (Finset.singleton_subset_iff.mpr hm_in)
    simp at this
    exact this
  have hdiff :
      ∑ x ∈ diffAB, (2 : ℕ) ^ (x : ℕ) <
        ∑ x ∈ diffBA, (2 : ℕ) ^ (x : ℕ) :=
    lt_of_lt_of_le hsum_lt hge
  have hfinal :=
    add_lt_add_right hdiff (∑ x ∈ inter, (2 : ℕ) ^ (x : ℕ))
  simpa [hA, hB, add_comm, add_left_comm, add_assoc] using hfinal

/-- Membership in the symmetric difference `(A \ B) ∪ (B \ A)` is characterized by
belonging to exactly one of `A` or `B`. -/
@[simp] lemma mem_symm_union {A B : Finset (Fin n)} {x : Fin n} :
  x ∈ (A \ B) ∪ (B \ A) ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A) := by
  simp [Finset.mem_union, Finset.mem_sdiff]

/-- A single element swap `S' = insert i (erase j S)` produces a symmetric difference
contained in `{i, j}`. More precisely, `S' \ S ⊆ {i}` and `S \ S' ⊆ {j}`. -/
lemma symm_diff_of_one_shift
    {S : Finset (Fin n)} {i j : Fin n} :
    ((insert i (S.erase j)) \ S) ⊆ {i} ∧ (S \ (insert i (S.erase j))) ⊆ {j} := by
  constructor
  · intro x hx
    have hx_in : x ∈ insert i (S.erase j) := by exact (mem_sdiff.mp hx).1
    have hx_notin : x ∉ S := by exact (mem_sdiff.mp hx).2
    by_cases hxi : x = i
    · simp [hxi]
    · have hxE : x ∈ S.erase j := by
        rw [Finset.mem_insert] at hx_in
        cases hx_in with
        | inl h => exact absurd h hxi
        | inr h => exact h
      have hxS : x ∈ S := Finset.mem_of_mem_erase hxE
      exact absurd hxS hx_notin
  · intro x hx
    have hx_in : x ∈ S := (mem_sdiff.mp hx).1
    have hx_notin' : x ∉ insert i (S.erase j) := (mem_sdiff.mp hx).2
    have hxi : x ≠ i := by
      intro h
      have : x ∈ insert i (S.erase j) := by
        rw [h]
        exact Finset.mem_insert_self i (S.erase j)
      exact hx_notin' this
    -- If x∈S but x∉insert i (erase j S), then x∉erase j S, hence x=j.
    have hxE : x ∉ S.erase j := by
      intro hxE
      have : x ∈ insert i (S.erase j) := Finset.mem_insert_of_mem hxE
      exact hx_notin' this
    have hxj : x = j := by
      by_contra hneq
      have : x ∈ S.erase j := by
        rw [Finset.mem_erase]
        exact ⟨hneq, hx_in⟩
      exact hxE this
    simp [hxj]

/-- **Left-shift decreases colex order.** Replacing element `j` with `i` (where `i < j`)
makes the slice strictly smaller in colexicographic order. This is the monotonicity
property underlying the compression argument. -/
lemma shift_decreases_colex
    {n r : ℕ} {i j : Fin n} (hij : i < j) (S : Slice n r)
    (hj : j ∈ S.val) (hi : i ∉ S.val) :
    colexLT (Slice.shift i j hij S) S := by
  classical
  have hval : (Slice.shift i j hij S).val = insert i (S.val.erase j) :=
    Slice.shift_val_eq i j hij S ⟨hj, hi⟩

  have hA : ((Slice.shift i j hij S).val \ S.val) ⊆ ({i} : Finset (Fin n)) := by
    -- elements present after shift but not before are only `i`
    simpa [hval] using
      (symm_diff_of_one_shift (S:=S.val) (i:=i) (j:=j)).1
  have hB : (S.val \ (Slice.shift i j hij S).val) ⊆ ({j} : Finset (Fin n)) := by
    -- elements present before shift but not after are only `j`
    simpa [hval] using
      (symm_diff_of_one_shift (S:=S.val) (i:=i) (j:=j)).2

  -- `j` is on the right-minus-left side
  have hj_right : j ∈ (S.val \ (Slice.shift i j hij S).val) := by
    have : j ∉ (Slice.shift i j hij S).val := by
      rw [hval]
      intro h
      rw [Finset.mem_insert] at h
      cases h with
      | inl heq =>
        exact (ne_of_lt hij) heq.symm
      | inr hmem =>
        have := Finset.mem_erase.mp hmem
        exact this.1 rfl
    rw [Finset.mem_sdiff]
    exact ⟨hj, this⟩

  -- Any element of the symmetric difference is ≤ j
  have hmax : ∀ x ∈ ((Slice.shift i j hij S).val \ S.val) ∪ (S.val \ (Slice.shift i j hij S).val), x ≤ j := by
    intro x hx
    rcases (Finset.mem_union.mp hx) with hxA | hxB
    · have : x ∈ ({i} : Finset (Fin n)) := hA hxA
      rcases Finset.mem_singleton.mp this with rfl
      exact le_of_lt hij
    · have : x ∈ ({j} : Finset (Fin n)) := hB hxB
      rcases Finset.mem_singleton.mp this with rfl
      exact le_rfl

  refine ⟨j, ?_, ?_, ?_⟩
  · rw [Finset.mem_union]
    exact Or.inr hj_right
  · intro x hx; exact hmax x hx
  · exact hj_right


/-- **Reachability by left-shifts.**

`ReachableByShifts S S'` holds if `S'` can be obtained from `S` by a finite sequence of
left-shifts (each replacing some `j` with a smaller `i`). This is the transitive-reflexive
closure of the single-shift relation.

Left-compressed families are closed under this relation (`leftCompressed_reachable_mem`). -/
inductive ReachableByShifts {n r : ℕ} : Slice n r → Slice n r → Prop
  | refl (S : Slice n r) : ReachableByShifts S S
  | step {S S' S'' : Slice n r} {i j : Fin n} (hij : i < j)
      (hj : j ∈ S'.val) (hi : i ∉ S'.val)
      (hreach : ReachableByShifts S S')
      (hshift : S'' = Slice.shift i j hij S') :
      ReachableByShifts S S''

/-- The lower count `|S ∩ {0, ..., t}|` is monotonically non-decreasing along shift paths.
Left-shifts can only increase or preserve the count of small elements. -/
lemma lowerCount_mono_of_reachable {n r : ℕ} {S S' : Slice n r} (t : Fin n)
    (hreach : ReachableByShifts S S') :
    (S.val.filter (fun x => x ≤ t)).card ≤ (S'.val.filter (fun x => x ≤ t)).card := by
  induction hreach with
  | refl => exact le_refl _
  | @step S_inter S_end i j hij hj hi hreach_prev hshift ih =>
    subst hshift
    refine le_trans ih ?_
    have hshift_val : (Slice.shift i j hij S_inter).val = insert i (S_inter.val.erase j) :=
      Slice.shift_val_eq i j hij S_inter ⟨hj, hi⟩
    rw [hshift_val]
    by_cases hj_le : j ≤ t
    · -- case `j ≤ t`: then `i ≤ t`, so the count is unchanged
      have hi_le : i ≤ t := le_trans (le_of_lt hij) hj_le
      have hfilter_erase : (S_inter.val.erase j).filter (fun x => x ≤ t) =
                           (S_inter.val.filter (fun x => x ≤ t)).erase j := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase]
        tauto
      have hj_mem : j ∈ S_inter.val.filter (fun x => x ≤ t) := by
        simp [Finset.mem_filter, hj, hj_le]
      have hi_not_mem : i ∉ (S_inter.val.erase j).filter (fun x => x ≤ t) := by
        simp [Finset.mem_filter, Finset.mem_erase, hi]
      calc ((insert i (S_inter.val.erase j)).filter (fun x => x ≤ t)).card
        _ = ((S_inter.val.erase j).filter (fun x => x ≤ t)).card + 1 := by
              rw [Finset.filter_insert]
              simp only [hi_le, ↓reduceIte]
              exact Finset.card_insert_of_notMem hi_not_mem
        _ = ((S_inter.val.filter (fun x => x ≤ t)).erase j).card + 1 := by rw [hfilter_erase]
        _ = (S_inter.val.filter (fun x => x ≤ t)).card := by
              exact Finset.card_erase_add_one hj_mem
        _ ≥ (S_inter.val.filter (fun x => x ≤ t)).card := le_refl _
    · -- case `t < j`
      push Not at hj_le
      by_cases hi_le : i ≤ t
      · -- case `i ≤ t < j`: the count increases by 1
        have hfilter_erase : (S_inter.val.erase j).filter (fun x => x ≤ t) =
                             S_inter.val.filter (fun x => x ≤ t) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · intro h
            exact ⟨h.1.2, h.2⟩
          · intro ⟨hxS, hx_le⟩
            refine ⟨⟨?_, hxS⟩, hx_le⟩
            intro hxj
            subst hxj
            exact not_le.mpr hj_le hx_le
        calc ((insert i (S_inter.val.erase j)).filter (fun x => x ≤ t)).card
          _ = ((S_inter.val.erase j).filter (fun x => x ≤ t)).card + 1 := by
                rw [Finset.filter_insert]
                simp only [hi_le, ↓reduceIte]
                apply Finset.card_insert_of_notMem
                simp [Finset.mem_filter, hi]
          _ = (S_inter.val.filter (fun x => x ≤ t)).card + 1 := by rw [hfilter_erase]
          _ ≥ (S_inter.val.filter (fun x => x ≤ t)).card := Nat.le_add_right _ _
      · -- case `t < i < j`: the count is unchanged
        push Not at hi_le
        have heq : (insert i (S_inter.val.erase j)).filter (fun x => x ≤ t) =
               S_inter.val.filter (fun x => x ≤ t) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · intro ⟨h1, h2⟩
            cases h1 with
            | inl hxi =>
              subst hxi
              exact absurd h2 (not_le.mpr hi_le)
            | inr h =>
              exact ⟨h.2, h2⟩
          · intro ⟨hxS, hx_le⟩
            have hxj : x ≠ j := by
              intro hxj
              subst hxj
              exact not_le.mpr hj_le hx_le
            exact ⟨Or.inr ⟨hxj, hxS⟩, hx_le⟩
        rw [heq]

/-- **Existence of smaller witness in the other direction.**

If `colexLT T S` with colex witness `m ∈ S \ T`, then since `|T| = |S|`, the set `T \ S` is
nonempty, and all its elements are strictly smaller than `m` (by maximality of `m`). -/
lemma exists_lt_witness_of_colexLT {n r : ℕ} {T S : Slice n r} (hTltS : colexLT T S) :
    ∃ m, m ∈ (S.val \ T.val) ∧
    (∀ y ∈ (T.val \ S.val) ∪ (S.val \ T.val), y ≤ m) ∧
    (∃ x ∈ (T.val \ S.val), x < m) := by
  -- `m` is the maximum of the symmetric difference, and `m ∈ S \ T`
  obtain ⟨m, hm_in_symmDiff, hm_is_max, hm_in_S_diff_T⟩ := hTltS

  have hm_in_S : m ∈ S.val := by simp [Finset.mem_sdiff] at hm_in_S_diff_T; exact hm_in_S_diff_T.1
  have hm_not_in_T : m ∉ T.val := by simp [Finset.mem_sdiff] at hm_in_S_diff_T; exact hm_in_S_diff_T.2

  -- `|T| = |S|` and `T ≠ S`, so some `x ∈ T \ S` has `x < m`
  have h_card_eq : T.val.card = S.val.card := by simp [T.property, S.property]

  refine ⟨m, hm_in_S_diff_T, hm_is_max, ?_⟩

  have h_exists_x : ∃ x ∈ T.val \ S.val, x < m := by
    have h_nonempty : (T.val \ S.val).Nonempty := slice_sdiff_nonempty_of_mem_sdiff hm_in_S_diff_T
    by_contra h_none
    push Not at h_none
    -- All elements of T \ S are ≥ m, but m is max of symm diff, so all elements of T \ S equal m
    have h_all_eq_m : ∀ x ∈ T.val \ S.val, x = m := by
      intro x hx
      have hx_in_symmDiff : x ∈ (T.val \ S.val) ∪ (S.val \ T.val) := Finset.mem_union_left _ hx
      have hx_le_m : x ≤ m := hm_is_max x hx_in_symmDiff
      have hx_ge_m : m ≤ x := h_none x hx
      exact le_antisymm hx_le_m hx_ge_m
    have hm_not_in_T_diff_S : m ∉ T.val \ S.val := by
      intro h_mem
      have : m ∈ T.val := (Finset.mem_sdiff.mp h_mem).1
      exact hm_not_in_T this

    obtain ⟨y, hy⟩ := h_nonempty
    have : y = m := h_all_eq_m y hy
    rw [this] at hy
    exact hm_not_in_T_diff_S hy

  exact h_exists_x

/-- **Transitivity of colex order.** If `A < B < C` in colex, then `A < C`.
This follows immediately from the order-embedding property of `colexRank`. -/
lemma colexLT_trans {A B C : Slice n r} (hAB : colexLT A B) (hBC : colexLT B C) :
    colexLT A C := by
  have hAB' : colexRank A < colexRank B := colexRank_lt_of_colexLT hAB
  have hBC' : colexRank B < colexRank C := colexRank_lt_of_colexLT hBC
  have hAC' : colexRank A < colexRank C := lt_trans hAB' hBC'
  exact rank_lt_implies_colexLT hAC'

/-- **Injectivity of colex rank.** Distinct slices have distinct colex ranks, since the binary
representation `∑ x ∈ S, 2^x` uniquely determines the set `S`. -/
lemma colexRank_injective {A B : Slice n r} (h : colexRank A = colexRank B) : A = B := by
  classical
  have hA := colex_sum_map (S := A.val)
  have hB := colex_sum_map (S := B.val)
  have : ∑ k ∈ A.val.image (fun x : Fin n => (x : ℕ)), (2:ℕ)^k
       = ∑ k ∈ B.val.image (fun x : Fin n => (x : ℕ)), (2:ℕ)^k := by
    simpa [colexRank, hA, hB] using congrArg id h
  -- equal sums of powers of two give equal finsets (`sum_pows_two_finset_inj`)
  have himg : A.val.image (fun x : Fin n => (x : ℕ))
           = B.val.image (fun x : Fin n => (x : ℕ)) :=
    sum_pows_two_finset_inj this
  -- `Fin.val` is injective, so equal images give equal sets
  apply Subtype.ext
  apply Finset.ext
  intro x; constructor <;> intro hx
  · have : ((x : ℕ)) ∈ B.val.image (fun y : Fin n => (y : ℕ)) := by
      simpa [himg] using mem_image_of_mem (fun y : Fin n => (y : ℕ)) hx
    rcases mem_image.mp this with ⟨y, hyB, hy⟩
    have : y = x := Fin.ext hy
    simpa [this] using hyB
  · have : ((x : ℕ)) ∈ A.val.image (fun y : Fin n => (y : ℕ)) := by
      simpa [himg] using mem_image_of_mem (fun y : Fin n => (y : ℕ)) hx
    rcases mem_image.mp this with ⟨y, hyA, hy⟩
    have : y = x := Fin.ext hy
    simpa [this] using hyA


/-- **Colex rank decreases along shift paths.** Each left-shift strictly decreases colex rank,
so reachability implies the target has rank at most that of the source. -/
lemma colexRank_mono_of_reachable {S S' : Slice n r} (hreach : ReachableByShifts S S') :
    colexRank S' ≤ colexRank S := by
  induction hreach with
  | refl => exact le_refl _
  | step hij hj hi _ hshift ih =>
    subst hshift
    have hdec : colexRank (Slice.shift _ _ hij _) < colexRank _ :=
      colexRank_lt_of_colexLT (shift_decreases_colex hij _ hj hi)
    exact le_trans (le_of_lt hdec) ih

/-- **Rank comparison dichotomy.** If `colexRank T ≤ colexRank S'`, then either `T < S'`
in colex order (when the inequality is strict) or `T = S'` (when ranks are equal). -/
lemma colexLT_or_eq_of_rank_le {T S S' : Slice n r}
  (_hTS : colexLT T S) (hle : colexRank T ≤ colexRank S') :
  colexLT T S' ∨ T = S' := by
  classical
  by_cases hlt : colexRank T < colexRank S'
  · exact Or.inl (rank_lt_implies_colexLT hlt)
  · have heq : colexRank T = colexRank S' := le_antisymm hle (le_of_not_gt hlt)
    exact Or.inr (colexRank_injective heq)

/-- The **colex initial segment** of size `k`: the `k` slices with smallest colex rank.

A slice `S` belongs to `colexSegment n r k` if and only if fewer than `k` slices have
strictly smaller colex rank. This is the canonical `k`-element downset under colex order. -/
def colexSegment (n r k : ℕ) : Finset (Slice n r) :=
  Finset.univ.filter (fun (S : Slice n r) =>
    (Finset.univ.filter (fun (T : Slice n r) => colexRank T < colexRank S)).card < k)

/-- **Colex initial segments are left-shift-closed.** If a slice is in the `k`-element
colex initial segment and we apply a left-shift, the result remains in the segment
(since left-shifts decrease colex rank). -/
lemma colexSegment_closed {n r k : ℕ} :
    ∀ {i j : Fin n} (hij : i < j) (F : Slice n r),
        j ∈ F.val → i ∉ F.val → F ∈ colexSegment n r k →
        Slice.shift i j hij F ∈ colexSegment n r k := by
  intro i j hij F hj hi hF
  simp only [colexSegment, Finset.mem_filter] at hF ⊢
  constructor
  · exact Finset.mem_univ _
  · -- Shifting strictly decreases rank
    have hrank_lt : colexRank (Slice.shift i j hij F) < colexRank F :=
      colexRank_lt_of_colexLT (shift_decreases_colex hij F hj hi)
    calc (Finset.univ.filter (fun (T : Slice n r) => colexRank T < colexRank (Slice.shift i j hij F))).card
      _ ≤ (Finset.univ.filter (fun (T : Slice n r) => colexRank T < colexRank F)).card := by
        apply Finset.card_le_card
        intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
        exact lt_trans hT hrank_lt
      _ < k := hF.2

lemma card_ofList_take_of_nodup {α : Type*} [DecidableEq α] (L : List α) (hL : L.Nodup) {k : ℕ}
    (hk : k ≤ L.length) :
    (L.take k).toFinset.card = k := by
  classical
  have hNd : (L.take k).Nodup := by
    exact hL.sublist (List.take_sublist k L)
  have : (L.take k).toFinset.card = (L.take k).length := by
    exact List.toFinset_card_of_nodup hNd
  rw [this, List.length_take]
  exact Nat.min_eq_left hk

/-- An enumeration of all slices of `Fin n` of size `r`, without duplicates, taken from
`Finset.univ.toList` (in no particular order). -/
noncomputable def colexList (n r : ℕ) : List (Slice n r) :=
  ((Finset.univ : Finset (Slice n r)).toList)

/-- For a finite set S of naturals with |S| ≥ k, exactly k elements m ∈ S
satisfy #{m' ∈ S | m' < m} < k (i.e., the k smallest elements). -/
lemma card_filter_rank_lt {S : Finset ℕ} {k : ℕ} (hk : k ≤ S.card) :
    (S.filter (fun m => (S.filter (fun m' => m' < m)).card < k)).card = k := by
  classical
  let L := S.sort (· ≤ ·)

  have hNodup : L.Nodup := S.sort_nodup (· ≤ ·)
  have hLength : L.length = S.card := S.length_sort (· ≤ ·)
  have hMem : ∀ m, m ∈ L ↔ m ∈ S := fun m => S.mem_sort (· ≤ ·)
  have hSorted_le := S.pairwise_sort (· ≤ ·)
  have hSorted_lt := (hSorted_le.sortedLE.sortedLT_of_nodup hNodup).pairwise

  -- For m at position i in L, exactly i elements of L are < m (those at positions 0..(i-1))
  have rank_eq_pos : ∀ i (hi : i < L.length),
      (S.filter (fun m' => m' < L[i])).card = i := by
    intro i hi
    trans (L.take i).length
    · have h1 : ∀ m ∈ S, m < L[i] ↔ ∃ (j : ℕ) (hj : j < L.length), j < i ∧ m = L[j]'hj := by
        intro m hm
        have hmL : m ∈ L := hMem m |>.mpr hm
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hmL
        constructor
        · intro hlt
          use j.val, j.isLt
          constructor
          · by_contra h_not
            push Not at h_not
            have hle : L[i] ≤ L[j.val]'j.isLt := List.Pairwise.rel_get_of_le hSorted_le h_not
            have : L.get j = L[j.val]'j.isLt := rfl
            rw [← this] at hle
            omega
          · rfl
        · intro ⟨j', hj'_len, hj'_lt, heq⟩
          rw [heq]
          exact List.Pairwise.rel_get_of_lt hSorted_lt hj'_lt
      have h1' : {m' ∈ S | m' < L[i]} = {m' ∈ S | ∃ (j : ℕ) (hj : j < L.length), j < i ∧ m' = L[j]'hj} := by
        ext m
        simp only [Finset.mem_filter]
        constructor
        · intro ⟨hm, hlt⟩
          exact ⟨hm, (h1 m hm).mp hlt⟩
        · intro ⟨hm, hex⟩
          exact ⟨hm, (h1 m hm).mpr hex⟩
      rw [h1']
      have h2 : (S.filter (fun m => ∃ (j : ℕ) (hj : j < L.length), j < i ∧ m = L[j]'hj)).card = (L.take i).toFinset.card := by
        have eq : S.filter (fun m => ∃ (j : ℕ) (hj : j < L.length), j < i ∧ m = L[j]'hj) = (L.take i).toFinset := by
          ext m
          simp only [Finset.mem_filter, List.mem_toFinset]
          constructor
          · intro ⟨_, j, hj_len, hj_lt, heq⟩
            rw [heq]
            have hj_take : j < (L.take i).length := by
              rw [List.length_take]
              simp [min_eq_left (Nat.le_of_lt hi)]
              exact hj_lt
            have : L[j]'hj_len = (L.take i)[j]'hj_take := by
              simp [List.getElem_take]
            rw [this]
            exact List.getElem_mem hj_take
          · intro hm
            constructor
            · exact hMem m |>.mp (List.mem_of_mem_take hm)
            · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hm
              have hj_L : j.val < L.length := by
                have : j.val < (L.take i).length := j.isLt
                simp [List.length_take] at this
                omega
              have heq : (L.take i).get j = L[j.val]'hj_L := by
                simp [List.getElem_take]
              use j.val, hj_L
              constructor
              · have : j.val < (L.take i).length := j.isLt
                simp [List.length_take] at this
                omega
              · exact heq
        rw [eq]
      rw [h2]
      have : (L.take i).Nodup := List.Nodup.sublist (List.take_sublist i L) hNodup
      exact List.toFinset_card_of_nodup this
    · rw [List.length_take]
      simp [min_eq_left (Nat.le_of_lt hi)]

  -- The target set equals {L[0], ..., L[k-1]}
  have set_eq : S.filter (fun m => (S.filter (fun m' => m' < m)).card < k)
      = (L.take k).toFinset := by
    ext m
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_iff_get]
    constructor
    · intro ⟨hm, hrank⟩
      have hmL : m ∈ L := hMem m |>.mpr hm
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hmL
      have hilt : i < k := by rw [← rank_eq_pos i.val i.isLt]; exact hrank
      have hi_take : i.val < (L.take k).length := by
        rw [List.length_take]
        simp [min_eq_left hk, hLength]
        omega
      use ⟨i.val, hi_take⟩
      simp [List.getElem_take]
    · intro ⟨i, heq⟩
      rw [← heq]
      have hi_take : i.val < (L.take k).length := i.isLt
      have hi_len : i.val < L.length := by
        have : (L.take k).length ≤ L.length := by
          simp only [List.length_take]
          omega
        omega
      have heq_elem : (L.take k)[i.val]'hi_take = L[i.val]'hi_len := by simp [List.getElem_take]
      constructor
      · rw [List.get_eq_getElem]
        rw [heq_elem]
        exact hMem _ |>.mp (by simp [List.getElem_mem])
      · rw [List.get_eq_getElem, heq_elem, rank_eq_pos i.val hi_len]
        have : i.val < k := by
          have : i.val < (L.take k).length := hi_take
          simp [List.length_take, hLength] at this
          omega
        exact this

  rw [set_eq]
  have : (L.take k).Nodup := List.Nodup.sublist (List.take_sublist k L) hNodup
  rw [List.toFinset_card_of_nodup this]
  rw [List.length_take, hLength, min_eq_left hk]

/-- The cardinality of the colex initial segment. -/
lemma colexSegment_card {n r k : ℕ} (hk : k ≤ Fintype.card (Slice n r)) :
    (colexSegment n r k).card = k := by
  classical
  unfold colexSegment

  have inj : Function.Injective (colexRank : Slice n r → ℕ) := by
    intros A B h
    exact colexRank_injective h

  let rankImage := Finset.univ.image (colexRank : Slice n r → ℕ)

  have card_image : rankImage.card = Fintype.card (Slice n r) := by
    exact Finset.card_image_of_injective Finset.univ inj

  -- For injective `f` on a finite set, `S ↦ f(S)` is a bijection between
  -- {S | #{T | f(T) < f(S)} < k} and {m ∈ image(f) | #{m' ∈ image(f) | m' < m} < k}
  have bijection_counts : (Finset.univ.filter (fun S : Slice n r =>
      (Finset.univ.filter (fun T : Slice n r => colexRank T < colexRank S)).card < k)).card =
    (rankImage.filter (fun m => (rankImage.filter (fun m' => m' < m)).card < k)).card := by
    have h1 : ∀ S : Slice n r, (Finset.univ.filter (fun (T : Slice n r) => colexRank T < colexRank S)).card =
               (rankImage.filter (fun m => m < colexRank S)).card := by
      intro S
      have eq_image : (Finset.univ.filter (fun (T : Slice n r) => colexRank T < colexRank S)).image colexRank =
                      rankImage.filter (fun m => m < colexRank S) := by
        ext m
        constructor
        · -- Forward: m in LHS image implies m in RHS filter
          intro hm
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          rcases hm with ⟨T, hT_lt, rfl⟩
          simp only [Finset.mem_filter, rankImage, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨⟨T, rfl⟩, hT_lt⟩
        · -- Backward: m in RHS filter implies m in LHS image
          intro hm
          simp only [Finset.mem_filter, rankImage, Finset.mem_image, Finset.mem_univ, true_and] at hm
          rcases hm with ⟨⟨T, rfl⟩, hT_lt⟩
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨T, hT_lt, rfl⟩
      rw [← eq_image]
      exact (Finset.card_image_of_injective _ inj).symm

    have bij : (Finset.univ.filter (fun S : Slice n r =>
        (rankImage.filter (fun m => m < colexRank S)).card < k)) =
      Finset.univ.filter (fun S => (Finset.univ.filter (fun (T : Slice n r) => colexRank T < colexRank S)).card < k) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← h1 S]

    have card_bij : (Finset.univ.filter (fun S : Slice n r =>
        (rankImage.filter (fun m => m < colexRank S)).card < k)).card =
      ((Finset.univ.filter (fun S : Slice n r =>
        (rankImage.filter (fun m => m < colexRank S)).card < k)).image colexRank).card := by
      exact (Finset.card_image_of_injective
        (Finset.univ.filter (fun S : Slice n r =>
          (rankImage.filter (fun m => m < colexRank S)).card < k)) inj).symm

    calc (Finset.univ.filter (fun S : Slice n r =>
        (Finset.univ.filter (fun T : Slice n r => colexRank T < colexRank S)).card < k)).card
      _ = (Finset.univ.filter (fun S : Slice n r =>
          (rankImage.filter (fun m => m < colexRank S)).card < k)).card := by
        congr 1; exact bij.symm
      _ = ((Finset.univ.filter (fun S : Slice n r =>
          (rankImage.filter (fun m => m < colexRank S)).card < k)).image colexRank).card := card_bij
      _ = ((Finset.univ.filter (fun S : Slice n r =>
          (rankImage.filter (fun m => m < colexRank S)).card < k)).image colexRank).card := rfl
      _ = (rankImage.filter (fun m => (rankImage.filter (fun m' => m' < m)).card < k)).card := by
        congr 1
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨S, hS_cond, heq⟩
          subst heq
          exact ⟨Finset.mem_image_of_mem colexRank (Finset.mem_univ S), hS_cond⟩
        · intro ⟨hm_mem, hlt⟩
          simp only [rankImage, Finset.mem_image, Finset.mem_univ, true_and] at hm_mem
          rcases hm_mem with ⟨S, rfl⟩
          exact ⟨S, hlt, rfl⟩

  rw [bijection_counts]

  -- Count `#{m ∈ rankImage | #{m' ∈ rankImage | m' < m} < k}`:
  -- This is the set of k smallest elements in rankImage
  -- Since |rankImage| ≥ k, there are exactly k such elements
  have count_smallest : (rankImage.filter (fun m => (rankImage.filter (fun m' => m' < m)).card < k)).card = k := by
    have hk' : k ≤ rankImage.card := by
      rw [card_image]
      exact hk
    exact card_filter_rank_lt hk'

  exact count_smallest

/-- The **lower count** of a slice `A` at threshold `t` is `|A ∩ {0, ..., t}|`,
the number of elements of `A` that are at most `t`. -/
def lowerCount {n r : ℕ} (A : Slice n r) (t : Fin n) : ℕ :=
  (A.val.filter (· ≤ t)).card

/-- The **symmetric deficit** at threshold `t` measures the absolute difference
`|lowerCount(T,t) - lowerCount(S,t)|`. In natural number arithmetic, this is
computed as the sum of both truncated differences. -/
def symDeficit {n r : ℕ} (T S : Slice n r) (t : Fin n) : ℕ :=
  (lowerCount T t - lowerCount S t) + (lowerCount S t - lowerCount T t)

/-- The **total deficit** is the L^1 distance between lower-count profiles,
used as the induction measure for convergence arguments. -/
def totalDeficit {n r : ℕ} (T S : Slice n r) : ℕ :=
  ∑ t : Fin n, symDeficit T S t

lemma symDeficit_nonneg {n r : ℕ} (T S : Slice n r) (t : Fin n) :
  0 ≤ symDeficit T S t := Nat.zero_le _

lemma symDeficit_zero_iff_lc_eq {n r : ℕ} (T S : Slice n r) (t : Fin n) :
  symDeficit T S t = 0 ↔ lowerCount T t = lowerCount S t := by
  constructor
  · intro h
    have h1 : lowerCount T t - lowerCount S t = 0 := (Nat.add_eq_zero_iff.mp h).1
    have h2 : lowerCount S t - lowerCount T t = 0 := (Nat.add_eq_zero_iff.mp h).2
    exact le_antisymm (Nat.sub_eq_zero_iff_le.mp h1) (Nat.sub_eq_zero_iff_le.mp h2)
  · intro h; simp [symDeficit, h]

/-- **Lower count change under a left-shift.**

When we shift element `j` down to `i` (with `i < j`), the lower count at threshold `t`
increases by 1 precisely when `i ≤ t < j` (the "window" where `i` is now counted but
`j` is not). Outside this window, the lower count is unchanged. -/
lemma lowerCount_shift_window
    {n r : ℕ} {S : Slice n r} {i j t : Fin n}
    (hij : i < j) (hj : j ∈ S.val) (hi : i ∉ S.val) :
  lowerCount (Slice.shift i j hij S) t
    = lowerCount S t + (if (i ≤ t ∧ t < j) then 1 else 0) := by
  classical
  have hval : (Slice.shift i j hij S).val = insert i (S.val.erase j) :=
    Slice.shift_val_eq i j hij S ⟨hj, hi⟩
  unfold lowerCount
  by_cases hjt : j ≤ t
  · -- case `j ≤ t`: both `i, j ≤ t`, so the counts cancel
    have hit : i ≤ t := le_trans (le_of_lt hij) hjt
    rw [hval]
    have hEr :
      (S.val.erase j).filter (· ≤ t) = (S.val.filter (· ≤ t)).erase j := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase, and_comm, and_left_comm]
    have hj_in : j ∈ S.val.filter (· ≤ t) := by simp [Finset.mem_filter, hj, hjt]
    have hi_not_in_erased : i ∉ (S.val.filter (· ≤ t)).erase j := by
      simp [Finset.mem_filter, Finset.mem_erase, hi]
    rw [Finset.filter_insert, ite_eq_left hit]
    rw [hEr]
    rw [Finset.card_insert_of_notMem hi_not_in_erased]
    rw [Finset.card_erase_of_mem hj_in]
    have heq : (S.val.filter (· ≤ t)).card - 1 + 1 = (S.val.filter (· ≤ t)).card := by
      have hpos : (S.val.filter (· ≤ t)).card > 0 := Nat.pos_of_ne_zero (by
        intro h0
        have hempty : S.val.filter (· ≤ t) = ∅ := Finset.card_eq_zero.mp h0
        rw [hempty] at hj_in
        exact absurd hj_in (Finset.notMem_empty j))
      omega
    rw [heq]
    simp [not_lt.mpr hjt]
  · -- case `t < j`
    have htj : t < j := lt_of_not_ge hjt
    rw [hval]
    by_cases hit : i ≤ t
    · -- subcase `i ≤ t < j`
      have hEr :
        (S.val.erase j).filter (· ≤ t) = S.val.filter (· ≤ t) := by
        simp [Finset.filter_erase, not_le.mpr htj]
      have hi_not : i ∉ S.val.filter (· ≤ t) := by simp [Finset.mem_filter, hi]
      rw [Finset.filter_insert, ite_eq_left hit]
      rw [hEr]
      rw [Finset.card_insert_of_notMem hi_not]
      simp [hit, htj]
    · -- subcase `t < i < j`
      have hEr :
        (S.val.erase j).filter (· ≤ t) = S.val.filter (· ≤ t) := by
        simp [Finset.filter_erase, not_le.mpr htj]
      rw [Finset.filter_insert, ite_eq_right hit, hEr]
      simp [hit]

/-- If `colexLT T S` with witness `m ∈ S\T` (and `m` maximal in the symmetric
    difference), then at `t = pred m` the prefix of `T` is ahead by at least `1`.
    Moreover, the witness t is specifically the predecessor of m. -/
lemma prefix_gap_at_pred_of_max
    {n r : ℕ} {T S : Slice n r}
    (h : colexLT T S) :
  ∃ t : Fin n, t < (Classical.choose h) ∧
    lowerCount T t ≥ lowerCount S t + 1 ∧
    t.val = (Classical.choose h).val - 1 := by
  classical
  let m := Classical.choose h
  have hm_prop := Classical.choose_spec h
  rcases hm_prop with ⟨hm_symm, hmax, hmSdiffT⟩
  have hmS : m ∈ S.val := (Finset.mem_sdiff.mp hmSdiffT).1
  have hm_notT : m ∉ T.val := (Finset.mem_sdiff.mp hmSdiffT).2
  -- some `x ∈ T \ S` has `x < m`, by equal cardinality and maximality of `m`
  have h_exists_x : ∃ x ∈ T.val \ S.val, x < m := by
    have h_TdiffS_nonempty : (T.val \ S.val).Nonempty := slice_sdiff_nonempty_of_mem_sdiff hmSdiffT
    obtain ⟨x, hx⟩ := h_TdiffS_nonempty
    -- x must be < m (otherwise contradicts maximality of m)
    have hx_lt_m : x < m := by
      by_contra h_not_lt
      have h_ge : m ≤ x := Nat.le_of_not_lt h_not_lt
      have hx_in_symm : x ∈ T.val \ S.val ∪ S.val \ T.val := Finset.mem_union_left _ hx
      have : x ≤ m := hmax x hx_in_symm
      have : x = m := Fin.ext (Nat.le_antisymm this h_ge)
      rw [←this] at hm_notT
      exact hm_notT (Finset.mem_sdiff.mp hx).1
    exact ⟨x, hx, hx_lt_m⟩
  obtain ⟨x, _hx_in_TdiffS, hx_lt_m⟩ := h_exists_x
  -- `t = m - 1`
  have hm_pos : 0 < (m : ℕ) := by
    by_contra h0
    push Not at h0
    have m_zero : (m : ℕ) = 0 := by omega
    have : (x : ℕ) < 0 := calc
      (x : ℕ) < (m : ℕ) := hx_lt_m
      _ = 0 := m_zero
    omega
  let t : Fin n := ⟨m.val - 1, by
    have : m.val < n := m.isLt
    omega⟩
  have ht_lt : t < m := by
    simp only [t]
    have h1 : 0 < m.val := hm_pos
    have h2 : m.val - 1 < m.val := Nat.sub_lt hm_pos (by omega : 0 < 1)
    omega
  -- Partition by `< m` vs `≥ m`
  -- |T| = |S| gives: |T< m| - |S< m| = |S≥ m| - |T≥ m| ≥ 1 (since `m∈S\T` and nothing in `T\S` ≥ m)
  have eq_tot : T.val.card = S.val.card := by simp [T.property, S.property]
  -- with `t = m - 1`, `¬(z ≤ t) ↔ m ≤ z`
  have h_pred_equiv : ∀ z : Fin n, ¬(z ≤ t) ↔ (m ≤ z) := by
    intro z; constructor
    · intro h_not_le
      have t_val : (t : ℕ) = m.val - 1 := by simp only [t]
      omega
    · intro h_ge
      have t_val : (t : ℕ) = m.val - 1 := by simp only [t]
      omega
  have filter_ge_eq (X : Finset (Fin n)) : X.filter (fun z => m ≤ z) = X.filter (fun z => ¬(z ≤ t)) := by
    ext z; simp only [Finset.mem_filter]; exact ⟨fun ⟨hz, h⟩ => ⟨hz, (h_pred_equiv z).mpr h⟩,
                                                   fun ⟨hz, h⟩ => ⟨hz, (h_pred_equiv z).mp h⟩⟩
  have part_T : (T.val.filter (· ≤ t)).card + (T.val.filter (fun z => m ≤ z)).card = T.val.card := by
    rw [filter_ge_eq]; exact filter_complement_card_add T.val (· ≤ t)
  have part_S : (S.val.filter (· ≤ t)).card + (S.val.filter (fun z => m ≤ z)).card = S.val.card := by
    rw [filter_ge_eq]; exact filter_complement_card_add S.val (· ≤ t)
  have m_counts :
    (S.val.filter (fun z => m ≤ z)).card ≥ (T.val.filter (fun z => m ≤ z)).card + 1 := by
    -- `m` is counted on S-side; no new ≥ m on T-side (since `m` is maximum of the symm diff and lies in `S\T`)
    have hm_in : m ∈ S.val.filter (fun z => m ≤ z) := by simp [Finset.mem_filter, hmS]
    have hm_not : m ∉ T.val.filter (fun z => m ≤ z) := by simp [Finset.mem_filter, hm_notT]
    have h_subset : T.val.filter (fun z => m ≤ z) ⊆ S.val.filter (fun z => m ≤ z) := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzT, hm_le⟩
      by_cases hzS : z ∈ S.val
      · exact Finset.mem_filter.mpr ⟨hzS, hm_le⟩
      · -- z ∈ T \ S with z ≥ m, contradicts maximality of m
        have hz_in_diff : z ∈ T.val \ S.val := Finset.mem_sdiff.mpr ⟨hzT, hzS⟩
        have hz_in_symm : z ∈ T.val \ S.val ∪ S.val \ T.val := Finset.mem_union_left _ hz_in_diff
        have hz_le_m : z ≤ m := hmax z hz_in_symm
        have hz_eq_m : z = m := Fin.ext (Nat.le_antisymm hz_le_m hm_le)
        rw [hz_eq_m] at hzT
        exact False.elim (hm_notT hzT)
    have h_ssubset : T.val.filter (fun z => m ≤ z) ⊂ S.val.filter (fun z => m ≤ z) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨h_subset, ?_⟩
      intro hEq
      have : m ∈ T.val.filter (fun z => m ≤ z) := by rw [hEq]; exact hm_in
      exact hm_not this
    exact Nat.succ_le_of_lt (Finset.card_lt_card h_ssubset)
  have gap :
    (T.val.filter (· ≤ t)).card ≥ (S.val.filter (· ≤ t)).card + 1 := by
    -- |T≤t| - |S≤t| = |S≥m| - |T≥m| ≥ 1
    have hT_le : (T.val.filter (· ≤ t)).card = T.val.card - (T.val.filter (fun z => m ≤ z)).card :=
      filter_card_eq_sub part_T
    have hS_le : (S.val.filter (· ≤ t)).card = S.val.card - (S.val.filter (fun z => m ≤ z)).card :=
      filter_card_eq_sub part_S
    have : (T.val.filter (· ≤ t)).card =
           (S.val.filter (· ≤ t)).card + ((S.val.filter (fun z => m ≤ z)).card - (T.val.filter (fun z => m ≤ z)).card) := by
      rw [hT_le, hS_le, eq_tot]; omega
    have h_diff_ge : (S.val.filter (fun z => m ≤ z)).card ≥ (T.val.filter (fun z => m ≤ z)).card + 1 :=
      m_counts
    calc (T.val.filter (· ≤ t)).card
        = (S.val.filter (· ≤ t)).card + ((S.val.filter (fun z => m ≤ z)).card - (T.val.filter (fun z => m ≤ z)).card) := this
      _ ≥ (S.val.filter (· ≤ t)).card + 1 :=
          add_ge_add_one (Nat.sub_pos_of_lt (Nat.lt_of_succ_le h_diff_ge))
  have t_eq_pred : t.val = m.val - 1 := by simp [t]
  exact ⟨t, ht_lt, by simpa [lowerCount] using gap, t_eq_pred⟩

/-- The **weighted symmetric deficit** at threshold `t` is `2^t * symDeficit(T, S, t)`.
The exponential weighting ensures that discrepancies at higher thresholds dominate,
which aligns with the colex order structure. -/
def wSymDeficit {n r : ℕ} (T S : Slice n r) (t : Fin n) : ℕ :=
  (2 : ℕ) ^ (t : ℕ) * symDeficit T S t

/-- The **exponentially weighted total deficit** is the sum of weighted deficits across
all thresholds. This serves as a well-founded measure for proving convergence of the
greedy shift algorithm: each shift strictly decreases this quantity. -/
def wTotalDeficit {n r : ℕ} (T S : Slice n r) : ℕ :=
  ∑ t : Fin n, wSymDeficit T S t

/-- The weighted symmetric deficit is nonnegative. -/
lemma wSymDeficit_nonneg {n r} (T S : Slice n r) (t : Fin n) :
  0 ≤ wSymDeficit T S t := Nat.zero_le _

/-- **Zero deficit implies equality.** If the weighted total deficit between `T` and `S`
is zero, then `T = S`. This is the base case for the convergence argument. -/
lemma eq_of_wTotalDeficit_zero {n r : ℕ}
  {T S : Slice n r} (h0 : wTotalDeficit T S = 0) : S = T := by
  classical
  -- sum of nonnegatives is zero ⇒ every summand is zero
  have hpt : ∀ t : Fin n, wSymDeficit T S t = 0 := by
    intro t
    have h0' : Finset.univ.sum (wSymDeficit T S) = 0 := by
      unfold wTotalDeficit at h0
      exact h0
    have hsum : (∀ i ∈ Finset.univ, 0 ≤ wSymDeficit T S i) →
                 (Finset.univ.sum (wSymDeficit T S) = 0) →
                 ∀ i ∈ Finset.univ, wSymDeficit T S i = 0 := by
      intro hn hz
      exact (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz
    exact hsum (fun i _ => Nat.zero_le _) h0' t (by simp)
  -- hence every unweighted symmetric deficit is zero too
  have hLC : ∀ t : Fin n, symDeficit T S t = 0 := by
    intro t
    have := hpt t
    -- `2^t` is positive, so the factorization forces `symDeficit = 0`
    have pos : 0 < (2 : ℕ) ^ (t : ℕ) := Nat.pow_pos (by decide : 0 < 2)
    exact Nat.eq_of_mul_eq_mul_left pos this
  -- Distinct sets have a maximal symmetric-difference witness with nonzero deficit.
  by_contra hne
  have h_neq : colexRank T ≠ colexRank S := by
    intro h; exact hne (colexRank_injective h.symm)
  have h_cases : colexRank T < colexRank S ∨ colexRank S < colexRank T := lt_or_gt_of_ne h_neq
  cases h_cases with
  | inl hlt =>
    -- case `colexRank T < colexRank S`
    obtain ⟨t0, ht0_mem, ht0_gap, _⟩ := prefix_gap_at_pred_of_max (rank_lt_implies_colexLT hlt)
    have : symDeficit T S t0 ≠ 0 := by
      have h_gap : lowerCount T t0 ≥ lowerCount S t0 + 1 := ht0_gap
      have : symDeficit T S t0 ≥ 1 := by unfold symDeficit; omega
      exact ne_of_gt (lt_of_lt_of_le (by decide : 0 < 1) this)
    exact this (hLC t0)
  | inr hlt =>
    -- case `colexRank S < colexRank T`
    obtain ⟨t0, ht0_mem, ht0_gap, _⟩ := prefix_gap_at_pred_of_max (rank_lt_implies_colexLT hlt)
    -- `lowerCount S t0 ≥ lowerCount T t0 + 1`, so `symDeficit T S t0 ≠ 0`
    have : symDeficit T S t0 ≠ 0 := by
      have h_gap : lowerCount S t0 ≥ lowerCount T t0 + 1 := ht0_gap
      have : symDeficit T S t0 ≥ 1 := by unfold symDeficit; omega
      exact ne_of_gt (lt_of_lt_of_le (by decide : 0 < 1) this)
    exact this (hLC t0)

-- Small integer inequalities, each isolating one `omega` call.
private lemma le_implies_ge {a b : ℤ} (h : a ≤ b) : b ≥ a := h

private lemma add_left_preserves_ge_neg {a b c : ℤ} (h : a ≥ -b) : c + a ≥ c - b := by omega

private lemma sub_ge_sub_of_le {a b c : ℤ} (h : a ≤ b) : c - a ≥ c - b := by omega

private lemma ge_add_one_of_sub_ge_one {a b : ℤ} (h : a - b ≥ 1) : a ≥ b + 1 := by omega

/-- **Strict decrease of weighted deficit under greedy shift.**

When we perform a greedy shift from the colex witness `m ∈ S \ T` to some `i < m` with
`i ∈ T \ S`, the weighted total deficit strictly decreases: the exponential weighting
ensures that the gain at threshold `m - 1` (where `T` is ahead) dominates any losses at
lower thresholds. -/
lemma wTotalDeficit_drop_under_shift
    {n r : ℕ} {T S : Slice n r}
    (h : colexLT T S)
    {i m : Fin n} (hij : i < m) (hmS : m ∈ S.val) (hiS : i ∉ S.val)
    (hm_max : m = Classical.choose h) :
  let S' := Slice.shift i m hij S; wTotalDeficit T S' < wTotalDeficit T S := by
  classical
  intro S'
  -- Window `W := { t | i ≤ t ∧ t < m }`
  let W : Finset (Fin n) := (Finset.univ.filter (fun t => i ≤ t ∧ t < m))

  -- the pointwise drop on the window
  have onW :
    ∀ t ∈ W,
      wSymDeficit T S t - wSymDeficit T S' t
        = (2 : ℕ) ^ (t : ℕ) *
          (if lowerCount T t ≥ lowerCount S t + 1 then 1 else 0) := by
    intro t ht
    -- the lower count changes only on the window `i ≤ t < m` (`lowerCount_shift_window`)
    have bump := lowerCount_shift_window (S:=S) (i:=i) (j:=m) (t:=t) hij hmS hiS
    have hwin : i ≤ t ∧ t < m := (Finset.mem_filter.mp ht).2
    have : lowerCount S' t = lowerCount S t + 1 := by simpa [hwin] using bump
    -- compute symmetric deficit drop on the window (pure arithmetic)
    unfold wSymDeficit symDeficit
    rw [this]
    by_cases hgap : lowerCount T t ≥ lowerCount S t + 1
    · -- drop = 2^t
      have h_sub : (lowerCount T t - lowerCount S t + (lowerCount S t - lowerCount T t)) -
                    (lowerCount T t - (lowerCount S t + 1) + (lowerCount S t + 1 - lowerCount T t)) = 1 :=
        symDeficit_sub_bumped_eq_one hgap
      calc 2 ^ (t : ℕ) * (lowerCount T t - lowerCount S t + (lowerCount S t - lowerCount T t)) -
              2 ^ (t : ℕ) * (lowerCount T t - (lowerCount S t + 1) + (lowerCount S t + 1 - lowerCount T t))
          = 2 ^ (t : ℕ) * ((lowerCount T t - lowerCount S t + (lowerCount S t - lowerCount T t)) -
                            (lowerCount T t - (lowerCount S t + 1) + (lowerCount S t + 1 - lowerCount T t))) := by
              rw [Nat.mul_sub_left_distrib]
        _ = 2 ^ (t : ℕ) * 1 := by rw [h_sub]
        _ = 2 ^ (t : ℕ) := by rw [Nat.mul_one]
        _ = 2 ^ (t : ℕ) * if lowerCount T t ≥ lowerCount S t + 1 then 1 else 0 := by rw [ite_eq_left hgap]; rw [Nat.mul_one]
    · -- no drop at t
      have h_sub : (lowerCount T t - lowerCount S t + (lowerCount S t - lowerCount T t)) -
                    (lowerCount T t - (lowerCount S t + 1) + (lowerCount S t + 1 - lowerCount T t)) = 0 :=
        symDeficit_sub_bumped_eq_zero hgap
      calc 2 ^ (t : ℕ) * (lowerCount T t - lowerCount S t + (lowerCount S t - lowerCount T t)) -
              2 ^ (t : ℕ) * (lowerCount T t - (lowerCount S t + 1) + (lowerCount S t + 1 - lowerCount T t))
          = 2 ^ (t : ℕ) * ((lowerCount T t - lowerCount S t + (lowerCount S t - lowerCount T t)) -
                            (lowerCount T t - (lowerCount S t + 1) + (lowerCount S t + 1 - lowerCount T t))) := by
              rw [Nat.mul_sub_left_distrib]
        _ = 2 ^ (t : ℕ) * 0 := by rw [h_sub]
        _ = 0 := by rw [Nat.mul_zero]
        _ = 2 ^ (t : ℕ) * if lowerCount T t ≥ lowerCount S t + 1 then 1 else 0 := by
              rw [ite_eq_right hgap, Nat.mul_zero]

  -- Off window nothing changes
  have offW :
    ∀ t ∈ (Finset.univ.filter (fun t => ¬ (i ≤ t ∧ t < m))),
      wSymDeficit T S t = wSymDeficit T S' t := by
    intro t ht
    have bump := lowerCount_shift_window (S:=S) (i:=i) (j:=m) (t:=t) hij hmS hiS
    have h_not_win : ¬ (i ≤ t ∧ t < m) := (Finset.mem_filter.mp ht).2
    have : lowerCount S' t = lowerCount S t := by
      simpa [h_not_win] using bump
    unfold wSymDeficit symDeficit
    rw [this]

  -- the level `t₀ = pred m` has a prefix gap (`prefix_gap_at_pred_of_max`)
  obtain ⟨t0, ht0_lt, hgap, ht0_eq_pred⟩ := prefix_gap_at_pred_of_max (T:=T) (S:=S) h

  have t0_lt_m : t0 < m := by
    rw [hm_max]
    exact ht0_lt

  have t0_eq_m_pred : (t0 : ℕ) = (m : ℕ) - 1 := by
    rw [hm_max]
    exact ht0_eq_pred

  have i_le_t0 : i ≤ t0 :=
    val_le_of_lt_and_pred (Fin.val_fin_lt.mpr hij) t0_eq_m_pred

  have t0_in_W : t0 ∈ W := by
    simp [W, Finset.mem_filter, i_le_t0, t0_lt_m]

  -- The contribution at t₀ is exactly 2^(t₀) and is positive
  have contrib_t0 :
      (2 : ℕ) ^ (t0 : ℕ)
        ≤ W.sum (fun t => (2 : ℕ) ^ (t : ℕ) *
              (if lowerCount T t ≥ lowerCount S t + 1 then 1 else 0)) := by
    have h_t0_val : (2 : ℕ) ^ (t0 : ℕ) * (if lowerCount T t0 ≥ lowerCount S t0 + 1 then 1 else 0)
                   = (2 : ℕ) ^ (t0 : ℕ) := by
      rw [ite_eq_left hgap, Nat.mul_one]
    rw [← h_t0_val]
    refine Finset.single_le_sum (fun (x : Fin n) _ => Nat.zero_le ((2 : ℕ) ^ (x : ℕ) * (if lowerCount T x ≥ lowerCount S x + 1 then 1 else 0))) t0_in_W

  -- Sum of drops over `univ` equals the window-sum (off-window zero)
  have sum_drop :
    (Finset.univ.sum (fun t => wSymDeficit T S t - wSymDeficit T S' t))
      = W.sum (fun t => (2 : ℕ) ^ (t : ℕ) *
            (if lowerCount T t ≥ lowerCount S t + 1 then 1 else 0)) := by
    have disj :
      Disjoint W (Finset.univ.filter (fun t => ¬ (i ≤ t ∧ t < m))) := by
      refine Finset.disjoint_left.mpr ?_
      intro t ht1 ht2; exact (Finset.mem_filter.mp ht2).2 (Finset.mem_filter.mp ht1).2
    have part :
      (Finset.univ : Finset (Fin n))
        = W ∪ (Finset.univ.filter (fun t => ¬ (i ≤ t ∧ t < m))) := by
      ext t
      simp only [W, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
      tauto
    show Finset.univ.sum (fun t => wSymDeficit T S t - wSymDeficit T S' t) = W.sum (fun t => (2 : ℕ) ^ (t : ℕ) * (if lowerCount T t ≥ lowerCount S t + 1 then 1 else 0))
    rw [part]
    rw [Finset.sum_union disj]
    have off_zero : (Finset.univ.filter (fun t => ¬ (i ≤ t ∧ t < m))).sum
                      (fun t => wSymDeficit T S t - wSymDeficit T S' t) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      have h_eq := offW t ht
      simp [h_eq]
    rw [off_zero, add_zero]
    apply Finset.sum_congr rfl
    intro t ht
    have h_drop := onW t ht
    convert h_drop using 2

  -- Pass to integers.

  -- Geometric sum: ∑_{k < n} 2^k = 2^n - 1
  have sum_range_pow_two (n : ℕ) : (∑ k ∈ Finset.range n, (2 : ℤ)^k) = (2 : ℤ)^n - 1 := by
    have h := geom_sum_mul (2 : ℤ) n
    simp only [show (2 : ℤ) - 1 = 1 from by norm_num] at h
    simpa using h

  -- Integer pointwise drop Δ(t) = wSymDeficit(T,S,t) - wSymDeficit(T,S',t)
  let Δ : Fin n → ℤ := fun t => (wSymDeficit T S t : ℤ) - (wSymDeficit T S' t : ℤ)

  -- Off-window: Δ = 0
  have offW_z : ∀ t ∈ Finset.univ.filter (fun t => ¬ (i ≤ t ∧ t < m)), Δ t = 0 := by
    intro t ht
    have h_not_win : ¬ (i ≤ t ∧ t < m) := (Finset.mem_filter.mp ht).2
    have eq := offW t ht
    simp [Δ, eq]

  -- On-window: Δ = ±2^t
  have onW_z : ∀ t ∈ W, Δ t = (if lowerCount T t ≥ lowerCount S t + 1
                                  then (2:ℤ)^(t:ℕ) else -(2:ℤ)^(t:ℕ)) := by
    intro t ht
    have hwin : i ≤ t ∧ t < m := (Finset.mem_filter.mp ht).2
    have bump := lowerCount_shift_window (S:=S) (i:=i) (j:=m) (t:=t) hij hmS hiS
    have hS' : lowerCount S' t = lowerCount S t + 1 := by simpa [hwin] using bump
    set AT := lowerCount T t
    set BS := lowerCount S t
    have step : symDeficit T S' t = if AT ≥ BS + 1 then symDeficit T S t - 1
                                     else symDeficit T S t + 1 := by
      unfold symDeficit; rw [hS']
      by_cases hgap : AT ≥ BS + 1
      · simp [hgap]
        have h1 : AT ≥ BS := Nat.le_of_succ_le hgap
        have h2 : BS + 1 ≤ AT := hgap
        have : AT - (BS + 1) + ((BS + 1) - AT) = (AT - BS - 1) + (BS - AT) :=
          symDeficit_bumped_rearrange h1 h2
        rw [this]
        exact symDeficit_sub_one hgap
      · simp [hgap]
        have h1 : AT ≤ BS := Nat.lt_succ_iff.mp (Nat.gt_of_not_le hgap)
        have : AT - (BS + 1) = 0 := Nat.sub_eq_zero_of_le (Nat.le_succ_of_le h1)
        have hsucc : (BS + 1) - AT = BS - AT + 1 := succ_sub_eq_sub_add_one h1
        rw [Nat.sub_eq_zero_of_le (Nat.le_succ_of_le h1), Nat.add_comm 0]
        omega
    simp only [Δ, wSymDeficit]
    split_ifs with hgap
    · -- case `AT ≥ BS + 1`
      have h1 : symDeficit T S' t = symDeficit T S t - 1 := by simpa [hgap] using step
      have h2 : (symDeficit T S t : ℤ) - (symDeficit T S' t : ℤ) = 1 := by
        have symD_ge_one : symDeficit T S t ≥ 1 := by
          unfold symDeficit
          have h_AT_gt_BS : AT > BS := Nat.lt_of_succ_le hgap
          exact symDeficit_ge_one_of_gt h_AT_gt_BS
        have : symDeficit T S t = symDeficit T S' t + 1 := by
          have : symDeficit T S' t + 1 = symDeficit T S t - 1 + 1 := by rw [h1]
          rw [this]
          exact (Nat.sub_add_cancel symD_ge_one).symm
        simp [this]
      simp only [Nat.cast_mul, Nat.cast_pow]
      linear_combination (2 : ℤ) ^ (t : ℕ) * h2
    · -- case `AT < BS + 1`
      have h1 : symDeficit T S' t = symDeficit T S t + 1 := by simpa [hgap] using step
      have h2 : (symDeficit T S t : ℤ) - (symDeficit T S' t : ℤ) = -1 := by simp [h1]
      simp only [Nat.cast_mul, Nat.cast_pow]
      linear_combination (2 : ℤ) ^ (t : ℕ) * h2

  -- Sum of Δ over universe equals sum over W
  have z_sum_drop : ∑ t : Fin n, Δ t = ∑ t ∈ W, (if lowerCount T t ≥ lowerCount S t + 1
                                                     then (2:ℤ)^(t:ℕ) else -(2:ℤ)^(t:ℕ)) := by
    have disj : Disjoint W (Finset.univ.filter (fun t => ¬ (i ≤ t ∧ t < m))) := by
      apply Finset.disjoint_left.mpr; intro t htW htC
      exact (Finset.mem_filter.mp htC).2 (Finset.mem_filter.mp htW).2
    have part : (Finset.univ : Finset (Fin n)) = W ∪ Finset.univ.filter (fun t => ¬ (i ≤ t ∧ t < m)) := by
      ext t; simp [W]; omega
    calc ∑ t, Δ t
        = (W ∪ Finset.univ.filter (fun t => ¬ (i ≤ t ∧ t < m))).sum Δ := by rw [← part]
      _ = W.sum Δ + (Finset.univ.filter (fun t => ¬ (i ≤ t ∧ t < m))).sum Δ := Finset.sum_union disj
      _ = W.sum Δ + 0 := by
          congr 1
          apply Finset.sum_eq_zero
          intro t ht; exact offW_z t ht
      _ = W.sum Δ := by simp
      _ = _ := Finset.sum_congr rfl (fun t ht => onW_z t ht)

  -- The sum is ≥ 1
  have z_pos_lb : (∑ t ∈ W, (if lowerCount T t ≥ lowerCount S t + 1
                                then (2:ℤ)^(t:ℕ) else -(2:ℤ)^(t:ℕ))) ≥ 1 := by
    have split := Finset.sum_erase_add (s := W) (a := t0) (f := fun t => if lowerCount T t ≥ lowerCount S t + 1 then (2:ℤ)^(t:ℕ) else -(2:ℤ)^(t:ℕ)) t0_in_W
    have head : (if lowerCount T t0 ≥ lowerCount S t0 + 1 then (2:ℤ)^(t0:ℕ) else -(2:ℤ)^(t0:ℕ)) = (2:ℤ)^(t0:ℕ) := by simp [hgap]
    have tail_lb : ∑ t ∈ W.erase t0, (if lowerCount T t ≥ lowerCount S t + 1 then (2:ℤ)^(t:ℕ) else -(2:ℤ)^(t:ℕ))
                    ≥ - ∑ t ∈ W.erase t0, (2:ℤ)^(t:ℕ) := by
      suffices ∀ t ∈ W.erase t0, -(2:ℤ)^(t:ℕ) ≤ (if lowerCount T t ≥ lowerCount S t + 1 then (2:ℤ)^(t:ℕ) else -(2:ℤ)^(t:ℕ)) by
        have h := Finset.sum_le_sum this
        simp only [Finset.sum_neg_distrib] at h
        exact le_implies_ge h
      intro t _
      by_cases hg : lowerCount T t ≥ lowerCount S t + 1 <;> simp [hg]
    have under_pred : W.erase t0 ⊆ Finset.filter (fun t => (t : ℕ) < (t0 : ℕ)) Finset.univ := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have htW : t ∈ W := Finset.mem_of_mem_erase ht
      have t_ne : t ≠ t0 := Finset.ne_of_mem_erase ht
      have t_lt_m : t < m := (Finset.mem_filter.mp htW).2.2
      have h1 : (t : ℕ) ≤ (m : ℕ) - 1 := Nat.le_pred_of_lt t_lt_m
      have h2 : (t : ℕ) ≤ (t0 : ℕ) := by
        calc (t : ℕ) ≤ (m : ℕ) - 1 := h1
          _ = (t0 : ℕ) := by simp [t0_eq_m_pred]
      exact Nat.lt_of_le_of_ne h2 (fun h => t_ne (Fin.ext h))
    have tail_pow_le : ∑ t ∈ W.erase t0, (2:ℤ)^(t:ℕ) ≤ (2:ℤ)^(t0:ℕ) - 1 := by
      -- All t in W.erase t0 satisfy (t:ℕ) < (t0:ℕ)
      -- So the sum is bounded by the geometric series ∑_{k<t0} 2^k = 2^t0 - 1
      have geom_bound := sum_range_pow_two (t0 : ℕ)
      let f : Fin n → ℕ := fun t => (t : ℕ)
      have inj_on : Set.InjOn f (W.erase t0 : Set (Fin n)) := by
        intros x hx y hy heq
        exact Fin.ext heq
      calc ∑ t ∈ W.erase t0, (2:ℤ)^(t:ℕ)
          = ∑ k ∈ Finset.image f (W.erase t0), (2:ℤ)^k := by
            rw [Finset.sum_image inj_on]
        _ ≤ ∑ k ∈ Finset.range (t0 : ℕ), (2:ℤ)^k := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => ?_
            · intro k hk
              simp only [Finset.mem_image, Finset.mem_range] at hk ⊢
              obtain ⟨t, ht_mem, rfl⟩ := hk
              have ht_in_filt : t ∈ {t : Fin n | (t : ℕ) < (t0 : ℕ)} := by
                have := under_pred ht_mem
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
                exact this
              exact ht_in_filt
            · positivity
        _ = (2:ℤ)^(t0:ℕ) - 1 := geom_bound
    have geom := sum_range_pow_two (t0 : ℕ)
    calc ∑ t ∈ W, _
        = ∑ t ∈ W, (if lowerCount T t ≥ lowerCount S t + 1 then (2:ℤ)^(t:ℕ) else -(2:ℤ)^(t:ℕ)) := rfl
      _ = ∑ x ∈ W, (fun t => if lowerCount T t ≥ lowerCount S t + 1 then (2:ℤ)^(t:ℕ) else -(2:ℤ)^(t:ℕ)) x := rfl
      _ = (fun t => if lowerCount T t ≥ lowerCount S t + 1 then (2:ℤ)^(t:ℕ) else -(2:ℤ)^(t:ℕ)) t0
          + ∑ t ∈ W.erase t0, (if lowerCount T t ≥ lowerCount S t + 1 then (2:ℤ)^(t:ℕ) else -(2:ℤ)^(t:ℕ)) := by
            rw [← split]; simp [add_comm]
      _ = (2:ℤ)^(t0:ℕ) + ∑ t ∈ W.erase t0, (if lowerCount T t ≥ lowerCount S t + 1 then (2:ℤ)^(t:ℕ) else -(2:ℤ)^(t:ℕ)) := by
            simp only; rw [head]
      _ ≥ (2:ℤ)^(t0:ℕ) - ∑ t ∈ W.erase t0, (2:ℤ)^(t:ℕ) := add_left_preserves_ge_neg tail_lb
      _ ≥ (2:ℤ)^(t0:ℕ) - ∑ k ∈ Finset.range (t0 : ℕ), (2:ℤ)^k := sub_ge_sub_of_le (geom ▸ tail_pow_le)
      _ = 1 := by rw [geom]; ring

  have z_drop_ge_one : (∑ t, (wSymDeficit T S t : ℤ)) - ∑ t, (wSymDeficit T S' t : ℤ) ≥ 1 := by
    calc (∑ t, (wSymDeficit T S t : ℤ)) - ∑ t, (wSymDeficit T S' t : ℤ)
        = ∑ t, ((wSymDeficit T S t : ℤ) - (wSymDeficit T S' t : ℤ)) := by simp [Finset.sum_sub_distrib]
      _ = ∑ t, Δ t := rfl
      _ = _ := z_sum_drop
      _ ≥ 1 := z_pos_lb

  have z_ge : ((wTotalDeficit T S : ℕ) : ℤ) ≥ ((wTotalDeficit T S' : ℕ) : ℤ) + 1 := by
    unfold wTotalDeficit
    simp only [Nat.cast_sum]
    exact ge_add_one_of_sub_ge_one z_drop_ge_one

  have nat_succ_le : wTotalDeficit T S' + 1 ≤ wTotalDeficit T S := Int.ofNat_le.mp (by simpa using z_ge)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) nat_succ_le


/-- **Exchange lemma from a prefix gap.**

If at threshold `t` the lower count of `T` exceeds that of `S` by at least 1, then there
exists a pair `i ∈ T \ S` and `j ∈ S \ T` with `i < j`. This pair witnesses a possible
left-shift: replacing `j` by `i` in `S` moves it closer to `T`.

The proof uses a double-counting argument: the gap in the `{0, ..., t}` region forces
a complementary gap in the `{t+1, ..., n-1}` region (since `|T| = |S|`). -/
lemma exchange_of_prefix_gap
  {n r : ℕ} {T S : Slice n r} {t : Fin n}
  (hgap : lowerCount T t ≥ lowerCount S t + 1) :
  ∃ (i j : Fin n),
    i ∈ T.val ∧ i ∉ S.val ∧
    j ∈ S.val ∧ j ∉ T.val ∧
    i < j := by
  classical
  set AT := T.val.filter (· ≤ t) with hAT
  set AS := S.val.filter (· ≤ t) with hAS
  set BT := T.val.filter (fun z => ¬ (z ≤ t)) with hBT
  set BS := S.val.filter (fun z => ¬ (z ≤ t)) with hBS

  have hAT_AS : AT.card ≥ AS.card + 1 := by
    simpa [lowerCount, hAT, hAS] using hgap

  have partT : AT.card + BT.card = T.val.card := by simp only [hAT, hBT]; exact filter_complement_card_add T.val (· ≤ t)
  have partS : AS.card + BS.card = S.val.card := by simp only [hAS, hBS]; exact filter_complement_card_add S.val (· ≤ t)

  -- From the gap on the "≤ t" side, we produce i ∈ T \ S with i ≤ t.
  have h_exists_i :
      ∃ i, i ∈ AT ∧ i ∉ AS := by
    -- If every element of AT lay in AS, then AT ⊆ AS ⇒ card AT ≤ card AS,
    -- contradicting card AT ≥ card AS + 1.
    by_contra hnone
    push Not at hnone
    have hsub : AT ⊆ AS := by
      intro i hi; exact hnone i hi
    have hcard_le : AT.card ≤ AS.card := Finset.card_le_card hsub
    have hlt : AS.card < AT.card := by
      have : AS.card + 1 ≤ AT.card := hAT_AS
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self AS.card) this
    omega
  obtain ⟨i, hiAT, hi_notAS⟩ := h_exists_i
  have hiT : i ∈ T.val := (Finset.mem_filter.mp hiAT).1
  have hi_le : i ≤ t      := (Finset.mem_filter.mp hiAT).2
  have hi_notS : i ∉ S.val := by
    -- if i were in S.val, then i ∈ AS since i ≤ t
    intro hiS
    have : i ∈ AS := Finset.mem_filter.mpr ⟨hiS, hi_le⟩
    exact hi_notAS this
  have hi_in_TdiffS : i ∈ T.val \ S.val := Finset.mem_sdiff.mpr ⟨hiT, hi_notS⟩

  -- Using equal total cardinalities, the gap on "≤ t" forces a gap on the "¬(≤ t)" side.
  have eq_tot : T.val.card = S.val.card := by
    simp [T.property, S.property]
  -- If BS ⊆ BT then card BS ≤ card BT ⇒ AS ≥ AT (by the partitions),
  -- contradicting AT ≥ AS + 1. Hence BS ⊄ BT, so there is j ∈ BS \ BT.
  have h_exists_j :
      ∃ j, j ∈ BS ∧ j ∉ BT := by
    by_contra hnone
    push Not at hnone
    have hcard_le : BS.card ≤ BT.card := Finset.card_le_card hnone
    have hAS_ge_AT : AS.card ≥ AT.card := by
      have h1 : AS.card = S.val.card - BS.card := filter_card_eq_sub partS
      have h2 : AT.card = S.val.card - BT.card := by
        have hpart : AT.card + BT.card = S.val.card := by simpa [eq_tot] using partT
        exact filter_card_eq_sub hpart
      have : S.val.card - BS.card ≥ S.val.card - BT.card :=
        Nat.sub_le_sub_left hcard_le _
      simpa [h1, h2]
    have hAS_lt : AS.card < AT.card := Nat.lt_of_succ_le hAT_AS
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hAS_lt hAS_ge_AT)

  obtain ⟨j, hjBS, hj_notBT⟩ := h_exists_j
  have hjS : j ∈ S.val := (Finset.mem_filter.mp hjBS).1
  have hj_not_le : ¬ (j ≤ t) := (Finset.mem_filter.mp hjBS).2
  have hj_notT : j ∉ T.val := by
    -- if j ∈ T.val then, since ¬(j ≤ t), we have j ∈ BT, contradicting hj_notBT
    intro hjT
    have : j ∈ BT := Finset.mem_filter.mpr ⟨hjT, hj_not_le⟩
    exact hj_notBT this
  have hj_in_SdiffT : j ∈ S.val \ T.val := Finset.mem_sdiff.mpr ⟨hjS, hj_notT⟩

  have hij : i < j := by
    have htj : t < j := not_le.mp hj_not_le
    exact lt_of_le_of_lt hi_le htj

  exact ⟨i, j,
         (Finset.mem_sdiff.mp hi_in_TdiffS).1, (Finset.mem_sdiff.mp hi_in_TdiffS).2,
         (Finset.mem_sdiff.mp hj_in_SdiffT).1, (Finset.mem_sdiff.mp hj_in_SdiffT).2,
         hij⟩

/-- **Left-compressed implies downset property for a single slice.**

If a slice `S` is left-compressed (i.e., closed under replacing larger elements with smaller
ones), then `S` is a downset with respect to the natural order on `Fin n`: whenever `x ∈ S`
and `y ≤ x`, we have `y ∈ S`.

The left-compressed hypothesis is phrased as: there is no pair `i < j` with `j ∈ S` and `i ∉ S`
(otherwise we could shift `j` down to `i`). -/
lemma leftCompressed_single_slice_is_downset
  {n r : ℕ} {S : Slice n r}
  (hLC : ∀ {i j : Fin n}, i < j → j ∈ S.val → i ∉ S.val → False) :
  ∀ {x y : Fin n}, y ≤ x → x ∈ S.val → y ∈ S.val := by
  intro x y hle hx
  by_cases hxy : y = x
  · simpa [hxy] using hx
  · have hylt : y < x := lt_of_le_of_ne hle hxy
    by_contra hy_not
    exact hLC (i := y) (j := x) hylt hx hy_not

/-- Alias of `leftCompressed_single_slice_is_downset` with the same statement. -/
lemma leftCompressed_is_downset_aux
  {n r : ℕ} {S : Slice n r}
  (hLC : ∀ {i j : Fin n}, i < j → j ∈ S.val → i ∉ S.val → False) :
  ∀ {x y : Fin n}, y ≤ x → x ∈ S.val → y ∈ S.val :=
  leftCompressed_single_slice_is_downset hLC



/-- For `colexLT T X`, there is a *greedy* shift from `X`:
replace the maximal colex witness `m = Classical.choose hTX ∈ X \ T`
by some `i ∈ T \ X` with `i < m`. -/
lemma greedy_step_with_max_witness
  {n r : ℕ} {T X : Slice n r} (hTX : colexLT T X) :
  ∃ (i m : Fin n), i < m ∧
    m = Classical.choose hTX ∧
    m ∈ X.val ∧ i ∉ X.val ∧ i ∈ T.val := by
  classical
  -- `m` is the maximum of the symmetric difference, and `m ∈ X \ T`
  set m := Classical.choose hTX
  obtain ⟨hm_in_symm, hmax, hmXdiffT⟩ := Classical.choose_spec hTX
  have hmX   : m ∈ X.val := (Finset.mem_sdiff.mp hmXdiffT).1
  have hm_notT : m ∉ T.val := (Finset.mem_sdiff.mp hmXdiffT).2
  -- there exists i ∈ T \ X (else card contradiction)
  have h_TdiffX_nonempty : (T.val \ X.val).Nonempty := slice_sdiff_nonempty_of_mem_sdiff hmXdiffT
  -- Take `i` to be the largest element of `T \ X`.
  set i := (T.val \ X.val).max' h_TdiffX_nonempty
  have hi_TdiffX : i ∈ T.val \ X.val := Finset.max'_mem (T.val \ X.val) h_TdiffX_nonempty
  have hiT : i ∈ T.val := (Finset.mem_sdiff.mp hi_TdiffX).1
  have hi_notX : i ∉ X.val := (Finset.mem_sdiff.mp hi_TdiffX).2
  -- by maximality of m, every symmdiff element ≤ m; since i ∈ T\X, we get i ≤ m and i ≠ m ⇒ i < m
  have hi_le_m : i ≤ m := hmax i (Finset.mem_union_left _ hi_TdiffX)
  have hi_ne_m : i ≠ m := by
    intro h; exact hi_notX (by simpa [h] using hmX)
  exact ⟨i, m, lt_of_le_of_ne hi_le_m hi_ne_m, rfl, hmX, hi_notX, hiT⟩

/-- From `S` with `T < S`, doing one greedy shift toward T gives strict deficit drop. -/
lemma greedy_shift_drops_deficit {n r : ℕ} {T S : Slice n r} (h : colexLT T S) :
  ∃ (S' : Slice n r), ReachableByShifts S S' ∧ wTotalDeficit T S' < wTotalDeficit T S := by
  obtain ⟨i, m, hij, rfl_m, hmS, hiS, hiT⟩ := greedy_step_with_max_witness h
  use Slice.shift i m hij S
  constructor
  · exact ReachableByShifts.step hij hmS hiS (ReachableByShifts.refl S) rfl
  · exact wTotalDeficit_drop_under_shift h hij hmS hiS rfl_m

/-- Transitivity of reachability by shifts. -/
lemma ReachableByShifts.trans {n r : ℕ} {S S' S'' : Slice n r}
    (h1 : ReachableByShifts S S') (h2 : ReachableByShifts S' S'') :
    ReachableByShifts S S'' := by
  induction h2 with
  | refl => exact h1
  | step hij hj hi _ hdef ih => exact ReachableByShifts.step hij hj hi ih hdef

/-- If S is in a left-compressed family U and S' is reachable from S by shifts, then S' ∈ U. -/
lemma leftCompressed_reachable_mem {n r : ℕ} (U : Finset (Slice n r))
    (hU : ∀ {i j : Fin n} (hij : i < j) (F : Slice n r),
           j ∈ F.val → i ∉ F.val → F ∈ U → Slice.shift i j hij F ∈ U)
    {S S' : Slice n r} (hS : S ∈ U) (hreach : ReachableByShifts S S') :
    S' ∈ U := by
  induction hreach with
  | refl => exact hS
  | step hij hj hi _ hdef ih =>
      rw [hdef]
      exact hU hij _ hj hi ih

lemma U_closed_under_reach {n r : ℕ} {U : Finset (Slice n r)}
  (hU : ∀ {i j : Fin n} (hij : i < j) (F : Slice n r),
           j ∈ F.val → i ∉ F.val → F ∈ U → Slice.shift i j hij F ∈ U) :
  ∀ {S X : Slice n r}, S ∈ U → ReachableByShifts S X → X ∈ U := by
  intro S X hS hreach
  induction hreach with
  | refl => exact hS
  | step hij hj hi _ hshift ih =>
    rw [hshift]
    exact hU hij _ hj hi ih

/-- Greedy step: when `T < S` in colex order, we can find `i ∈ T \ S` and `m ∈ S \ T`
where `m` is the colexLT witness and `i < m` is maximal in `T \ S`. -/
lemma greedy_step_exists
  {n r : ℕ} {T S : Slice n r} (hTS : colexLT T S) :
  ∃ (i m : Fin n) (_ : i < m),
      m = Classical.choose hTS ∧
      m ∈ S.val ∧ i ∉ S.val ∧ i ∈ T.val ∧
      (∀ x ∈ T.val \ S.val, (x : ℕ) ≤ (i : ℕ)) := by
  classical
  -- `m` is the maximum of the symmetric difference, and `m ∈ S \ T`
  set m := Classical.choose hTS
  obtain ⟨hm_in_symm, hmax, hmSdiffT⟩ := Classical.choose_spec hTS
  have hmS : m ∈ S.val := (Finset.mem_sdiff.mp hmSdiffT).1
  have hm_notT : m ∉ T.val := (Finset.mem_sdiff.mp hmSdiffT).2

  -- `T \ S` is nonempty (cardinality argument).
  have h_TS_nonempty : (T.val \ S.val).Nonempty := slice_sdiff_nonempty_of_mem_sdiff hmSdiffT

  -- Take `i` to be the maximum of `T \ S`.
  obtain ⟨i, hi_TS, hi_max_proof⟩ := Finset.exists_max_image (T.val \ S.val) (fun x : Fin n => (x : ℕ))
    (by
      rcases h_TS_nonempty with ⟨x, hx⟩
      exact ⟨x, hx⟩)
  have hiT : i ∈ T.val := (Finset.mem_sdiff.mp hi_TS).1
  have hi_notS : i ∉ S.val := (Finset.mem_sdiff.mp hi_TS).2

  -- From maximality of `m`, every symm-diff element ≤ m ⇒ i ≤ m, and i ≠ m ⇒ i < m.
  have hi_le_m : i ≤ m := hmax i (Finset.mem_union_left _ hi_TS)
  have hi_ne_m : i ≠ m := by intro heq; exact hi_notS (by simpa [heq] using hmS)
  have hij : i < m := lt_of_le_of_ne hi_le_m hi_ne_m

  exact ⟨i, m, hij, rfl, hmS, hi_notS, hiT, hi_max_proof⟩

/-- From a certified maximum `m'` of the symmetric difference between `T` and `S'`,
we get *one* of the colex comparisons `T < S'` or `S' < T`, depending on which side
contains `m'`. -/
lemma colex_of_max_in_union
  {n r : ℕ} {T S' : Slice n r} {m' : Fin n}
  (hm' : m' ∈ (T.val \ S'.val) ∪ (S'.val \ T.val))
  (hmax' : ∀ x ∈ (T.val \ S'.val) ∪ (S'.val \ T.val), x ≤ m') :
  colexLT T S' ∨ colexLT S' T := by
  classical
  rcases Finset.mem_union.mp hm' with hmT | hmS
  · -- m' ∈ T \ S' ⇒ colexLT S' T
    right
    unfold colexLT
    use m'
    refine ⟨?_, ?_, hmT⟩
    · exact Finset.mem_union.mpr (Or.inr hmT)
    · intro x hx
      have : x ∈ (T.val \ S'.val) ∪ (S'.val \ T.val) := by
        rcases Finset.mem_union.mp hx with hxT | hxS
        · exact Finset.mem_union.mpr (Or.inr hxT)
        · exact Finset.mem_union.mpr (Or.inl hxS)
      exact hmax' x this
  · -- m' ∈ S' \ T ⇒ colexLT T S'
    left
    unfold colexLT
    use m'

/-- Among all descendants of `S` (by left shifts) whose rank is at least `colexRank T`,
there exists a rank-minimal one. Moreover, either it equals `T`, or it is still
strictly above `T` in colex. -/
lemma exists_last_above_T_from
  {n r : ℕ} {T S : Slice n r} (hTS : colexLT T S) :
  ∃ Sdag, ReachableByShifts S Sdag ∧
          colexRank T ≤ colexRank Sdag ∧
          (T = Sdag ∨ colexLT T Sdag) ∧
          (∀ X, ReachableByShifts S X → colexRank T ≤ colexRank X →
                colexRank Sdag ≤ colexRank X) := by
  classical
  -- Build the finite set of candidates (descendants with rank ≥ T)
  let Cand : Finset (Slice n r) :=
    Finset.univ.filter (fun X => (∃ hX : ReachableByShifts S X, True) ∧ colexRank T ≤ colexRank X)
  have hnonempty : Cand.Nonempty := by
    refine ⟨S, ?_⟩
    simp [Cand, ReachableByShifts.refl, Nat.le_of_lt (colexRank_lt_of_colexLT hTS)]
  -- Pick rank-minimal Sdag in Cand
  obtain ⟨Sdag, hmem, hmin⟩ := Finset.exists_min_image Cand (fun X => colexRank X) hnonempty
  rcases (Finset.mem_filter.mp hmem).2 with ⟨⟨hreach, _⟩, hTle⟩
  have hcmp :
    T = Sdag ∨ colexLT T Sdag := by
    rcases Nat.eq_or_lt_of_le hTle with hEq | hLt
    · exact Or.inl (colexRank_injective hEq)
    · exact Or.inr (rank_lt_implies_colexLT hLt)
  refine ⟨Sdag, ?_, ?_, ?_, ?_⟩
  · exact hreach
  · exact hTle
  · exact hcmp
  · intro X hRX hTleX
    have : X ∈ Cand := by
      simp [Cand, hRX, hTleX]
    exact hmin X this


/-- One-step progress inside a left-compressed family:
either we're already at `T`, or there is a descendant `S' ∈ U`
reachable from `S` that strictly decreases the weighted deficit to `T`. -/
lemma leftCompressed_progress_step
  {n r : ℕ} (U : Finset (Slice n r))
  (hU : ∀ {i j : Fin n} (hij : i < j) (F : Slice n r),
           j ∈ F.val → i ∉ F.val → F ∈ U → Slice.shift i j hij F ∈ U)
  {S T : Slice n r} (hS : S ∈ U) (hTS : colexLT T S) :
  T ∈ U ∨
  ∃ S' : Slice n r,
    S' ∈ U ∧ ReachableByShifts S S' ∧
    colexRank S' ≤ colexRank S ∧
    wTotalDeficit T S' < wTotalDeficit T S := by
  classical
  -- If the deficit is zero, we're done: `T = S` hence `T ∈ U`.
  by_cases h0 : wTotalDeficit S T = 0
  · have hEq : T = S := eq_of_wTotalDeficit_zero h0
    left; simpa [hEq] using hS
  · -- Otherwise, take a greedy step that *strictly* drops the deficit,
    -- and stay inside `U` by left-compression along reachability.
    right
    obtain ⟨S', hreach, hdrop⟩ := greedy_shift_drops_deficit (T:=T) (S:=S) hTS
    have hS' : S' ∈ U := leftCompressed_reachable_mem U (fun {i j} => hU) hS hreach
    have hrank : colexRank S' ≤ colexRank S := colexRank_mono_of_reachable hreach
    exact ⟨S', hS', hreach, hrank, hdrop⟩

/-- From any `S ∈ U` with `T < S`, there is a descendant in `U` with strictly smaller
weighted deficit to `T` (and no larger colex rank). -/
lemma leftCompressed_one_step_deficit_drop
  {n r : ℕ} (U : Finset (Slice n r))
  (hU : ∀ {i j : Fin n} (hij : i < j) (F : Slice n r),
           j ∈ F.val → i ∉ F.val → F ∈ U → Slice.shift i j hij F ∈ U)
  {S T : Slice n r} (hS : S ∈ U) (hTS : colexLT T S) :
  ∃ S' : Slice n r,
    S' ∈ U ∧ ReachableByShifts S S' ∧
    colexRank S' ≤ colexRank S ∧
    wTotalDeficit T S' < wTotalDeficit T S := by
  classical
  obtain ⟨S', hreach, hdrop⟩ := greedy_shift_drops_deficit (T:=T) (S:=S) hTS
  have hS' : S' ∈ U := leftCompressed_reachable_mem U (fun {i j} => hU) hS hreach
  have hrank : colexRank S' ≤ colexRank S := colexRank_mono_of_reachable hreach
  exact ⟨S', hS', hreach, hrank, hdrop⟩

/-- **Uniqueness of colex downsets by cardinality.**

Any two colex downsets (families closed under taking colex-smaller elements) with the same
cardinality are equal, since both equal the `k`-element colex initial segment
`colexSegment n r k`. -/
lemma leftCompressed_unique_by_card {n r : ℕ}
    (U V : Finset (Slice n r))
    (hDownU : ∀ S T : Slice n r, S ∈ U → colexLT T S → T ∈ U)
    (hDownV : ∀ S T : Slice n r, S ∈ V → colexLT T S → T ∈ V)
    (hcard : U.card = V.card) :
    U = V := by
  classical

  have hU_down := hDownU

  -- `U ⊆ colexSegment n r U.card`
  have hU_subset : U ⊆ colexSegment n r U.card := by
    intro S hS
    simp only [colexSegment, Finset.mem_filter]
    constructor
    · exact Finset.mem_univ _
    ·
      -- All T with rank T < rank S are in U by downset property
      let A := Finset.univ.filter (fun T : Slice n r => colexRank T < colexRank S)
      have hA_sub_U : A.filter (fun T => T ∈ U) = A := by
        ext T
        simp only [Finset.mem_filter]
        constructor
        · intro ⟨_, _⟩; assumption
        · intro hT
          constructor
          · exact hT
          · have hrank : colexRank T < colexRank S := by simp [A] at hT; exact hT
            have hLT : colexLT T S := rank_lt_implies_colexLT hrank
            exact hU_down S T hS hLT
      have hS_not_A : S ∉ A := by
        simp [A]
      have hA_in_U : ∀ T ∈ A, T ∈ U := by
        intro T hT
        simp [A] at hT
        have hLT : colexLT T S := rank_lt_implies_colexLT hT
        exact hU_down S T hS hLT
      have : A ⊆ (U.filter (fun T => T ≠ S)) := by
        intro T hT
        simp
        constructor
        · exact hA_in_U T hT
        · intro heq
          subst heq
          exact hS_not_A hT
      calc A.card
        _ ≤ (U.filter (fun T => T ≠ S)).card := Finset.card_le_card this
        _ < U.card := by
          have : U.filter (fun T => T ≠ S) = U.erase S := by
            ext T; simp only [Finset.mem_filter, Finset.mem_erase, and_comm]
          rw [this]
          exact Finset.card_erase_lt_of_mem hS

  -- equal cardinalities upgrade the inclusion to `U = colexSegment n r U.card`
  have hU_eq : U = colexSegment n r U.card := by
    apply Finset.eq_of_subset_of_card_le hU_subset
    by_cases hk : U.card ≤ Fintype.card (Slice n r)
    · rw [colexSegment_card hk]
    · exfalso
      have : U.card ≤ Fintype.card (Slice n r) := by
        calc U.card
          _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ U)
          _ = Fintype.card (Slice n r) := Finset.card_univ
      omega

  have hV_down := hDownV

  have hV_eq : V = colexSegment n r V.card := by
    -- Same argument as for U
    have hV_subset : V ⊆ colexSegment n r V.card := by
      intro S hS
      simp only [colexSegment, Finset.mem_filter]
      constructor
      · exact Finset.mem_univ _
      · let A := Finset.univ.filter (fun T : Slice n r => colexRank T < colexRank S)
        have hS_not_A : S ∉ A := by
          simp [A]
        have hA_in_V : ∀ T ∈ A, T ∈ V := by
          intro T hT
          simp [A] at hT
          have hLT : colexLT T S := rank_lt_implies_colexLT hT
          exact hV_down S T hS hLT
        have : A ⊆ (V.filter (fun T => T ≠ S)) := by
          intro T hT
          simp
          exact ⟨hA_in_V T hT, fun heq => by subst heq; exact hS_not_A hT⟩
        calc A.card
          _ ≤ (V.filter (fun T => T ≠ S)).card := Finset.card_le_card this
          _ < V.card := by
            have : V.filter (fun T => T ≠ S) = V.erase S := by
              ext T; simp only [Finset.mem_filter, Finset.mem_erase, and_comm]
            rw [this]
            exact Finset.card_erase_lt_of_mem hS
    apply Finset.eq_of_subset_of_card_le hV_subset
    by_cases hk : V.card ≤ Fintype.card (Slice n r)
    · rw [colexSegment_card hk]
    · exfalso
      have : V.card ≤ Fintype.card (Slice n r) := by
        calc V.card
          _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ V)
          _ = Fintype.card (Slice n r) := Finset.card_univ
      omega

  rw [hU_eq, hV_eq, hcard]

/-- The colex initial segment is a downset. -/
lemma colexSegment_downset {n r k : ℕ} :
    ∀ S T : Slice n r, S ∈ colexSegment n r k → colexLT T S → T ∈ colexSegment n r k := by
  intro S T hS hLT
  simp only [colexSegment, Finset.mem_filter] at hS ⊢
  constructor
  · exact Finset.mem_univ _
  · have hrank : colexRank T < colexRank S := colexRank_lt_of_colexLT hLT
    calc (Finset.univ.filter (fun (T' : Slice n r) => colexRank T' < colexRank T)).card
      _ ≤ (Finset.univ.filter (fun (T' : Slice n r) => colexRank T' < colexRank S)).card := by
        apply Finset.card_le_card
        intro T' hT'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT' ⊢
        exact lt_trans hT' hrank
      _ < k := hS.2

/-- **Pointwise weighted deficit sum bound under greedy shift**:
    For a colex witness `m ∈ S\T` and any choice `i < m` with `i ∉ S`,
    the shift `S' := shift i m S` satisfies:
    the sum of pointwise deficit changes is at least `2^(m-1)`.

    The conclusion sums decreases using natural subtraction, so increases contribute zero.
  -/
lemma wSymDeficit_sum_bound_under_shift
    {n r : ℕ} {T S : Slice n r}
    (h : colexLT T S)
    (i m : Fin n) (hij : i < m)
    (hmS : m ∈ S.val) (hiS : i ∉ S.val)
    (hm_notT : m ∉ T.val)
    (hm_max : ∀ x ∈ (T.val \ S.val) ∪ (S.val \ T.val), x ≤ m) :
  let S' := Slice.shift i m hij S
  (Finset.univ.sum (fun t => wSymDeficit T S t - wSymDeficit T S' t)) ≥ (2 : ℕ) ^ ((m : ℕ) - 1) := by
  classical
  intro S'
  -- window decomposition
  let W : Finset (Fin n) := (Finset.univ.filter (fun t => i ≤ t ∧ t < m))
  have window_eq :
    (Finset.univ : Finset (Fin n))
      = W ∪ (Finset.univ.filter (fun t => ¬ (i ≤ t ∧ t < m))) := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, W]
    tauto
  -- pointwise change on and off the window
  have offW :
    ∀ t ∈ (Finset.univ.filter (fun t => ¬ (i ≤ t ∧ t < m))),
      wSymDeficit T S' t = wSymDeficit T S t := by
    intro t ht
    have hW : ¬ (i ≤ t ∧ t < m) := (Finset.mem_filter.mp ht).2
    unfold wSymDeficit symDeficit
    have this := lowerCount_shift_window (S:=S) (i:=i) (j:=m) (t:=t) hij hmS hiS
    have bump0 : (if i ≤ t ∧ t < m then 1 else 0) = 0 := by
      by_cases h' : (i ≤ t ∧ t < m)
      · exact (hW h').elim
      · simp [h']
    -- both directed deficits unchanged; hence the symmetric one unchanged
    have hshift : lowerCount S' t = lowerCount S t := by
      simpa [S', bump0] using this
    simp [hshift]
  have onW :
    ∀ t ∈ W,
      (wSymDeficit T S t - wSymDeficit T S' t)
        = (2 : ℕ) ^ (t : ℕ) * (if lowerCount T t ≥ lowerCount S t + 1 then 1 else 0) := by
    intro t ht
    have hW : i ≤ t ∧ t < m := (Finset.mem_filter.mp ht).2
    have bump := lowerCount_shift_window (S:=S) (i:=i) (j:=m) (t:=t) hij hmS hiS
    set AT := lowerCount T t; set BS := lowerCount S t
    -- expand the two directed deficits and use the bump `BS ↦ BS+1` on the window
    -- Natural subtraction records a drop only when AT ≥ BS+1;
    -- when AT ≤ BS, the deficit increases and the recorded drop is zero.
    have bump_eq : lowerCount S' t = BS + 1 := by
      simp [S', bump, hW]
    have : symDeficit T S t - symDeficit T S' t
        = (if AT ≥ BS + 1 then 1 else 0) := by
      unfold symDeficit
      rw [bump_eq]
      rcases lt_trichotomy AT (BS+1) with hlt | heq | hgt
      · -- case `AT ≤ BS`: the recorded drop is 0
        have AT_le_BS : AT ≤ BS := Nat.le_of_lt_succ hlt
        have h1 : AT - BS = 0 := Nat.sub_eq_zero_of_le AT_le_BS
        have h2 : AT - (BS + 1) = 0 := Nat.sub_eq_zero_of_le (Nat.le_trans AT_le_BS (Nat.le_succ _))
        unfold AT BS
        rw [h1, h2]
        simp only [zero_add]
        have : lowerCount S t - lowerCount T t ≤ (lowerCount S t + 1 - lowerCount T t) := by
          omega
        rw [Nat.sub_eq_zero_of_le this]
        rw [ite_eq_right]
        omega
      · -- case `AT = BS + 1`: the deficit drops from 1 to 0
        unfold AT BS at heq ⊢
        rw [heq]
        have h1 : (BS + 1) - BS = 1 := by omega
        have h2 : BS - (BS + 1) = 0 := Nat.sub_eq_zero_of_le (Nat.le_succ BS)
        have h3 : (BS + 1) - (BS + 1) = 0 := Nat.sub_self _
        simp
      · -- case `AT > BS + 1`: the deficit drops by 1
        have AT_ge : AT ≥ BS + 1 := le_of_lt hgt
        have AT_ge2 : AT ≥ BS + 2 := hgt
        unfold AT BS at hgt AT_ge AT_ge2 ⊢
        have h1 : BS + 1 < lowerCount T t := hgt
        have h2 : BS ≤ lowerCount T t := Nat.le_of_succ_le (Nat.le_of_lt h1)
        have h3 : BS - lowerCount T t = 0 := Nat.sub_eq_zero_of_le h2
        have h4 : lowerCount S t - lowerCount T t = 0 := h3
        have h5 : (BS + 1) ≤ lowerCount T t := Nat.le_of_lt h1
        have h6 : (BS + 1) - lowerCount T t = 0 := Nat.sub_eq_zero_of_le h5
        have h8 : (lowerCount S t + 1) - lowerCount T t = 0 := h6
        rw [h4, h8]
        simp only [add_zero]
        have : lowerCount T t - lowerCount S t - (lowerCount T t - (lowerCount S t + 1)) = 1 := by omega
        rw [this, ite_eq_left (Nat.le_of_lt h1)]
    -- multiply by the weight
    unfold wSymDeficit AT BS
    have h_fact : symDeficit T S t - symDeficit T S' t = if lowerCount T t ≥ lowerCount S t + 1 then 1 else 0 := by
      rw [this]
    by_cases h_case : lowerCount T t ≥ lowerCount S t + 1
    · -- case `lowerCount T t ≥ lowerCount S t + 1`
      have h1 : symDeficit T S t - symDeficit T S' t = 1 := by rw [h_fact]; rw [ite_eq_left h_case]
      have h2 : symDeficit T S t = symDeficit T S' t + 1 := by omega
      calc 2 ^ (t : ℕ) * symDeficit T S t - 2 ^ (t : ℕ) * symDeficit T S' t
          = 2 ^ (t : ℕ) * (symDeficit T S' t + 1) - 2 ^ (t : ℕ) * symDeficit T S' t := by rw [h2]
        _ = (2 ^ (t : ℕ) * symDeficit T S' t + 2 ^ (t : ℕ) * 1) - 2 ^ (t : ℕ) * symDeficit T S' t := by rw [Nat.mul_add]
        _ = 2 ^ (t : ℕ) * symDeficit T S' t + 2 ^ (t : ℕ) - 2 ^ (t : ℕ) * symDeficit T S' t := by rw [Nat.mul_one]
        _ = 2 ^ (t : ℕ) := by rw [Nat.add_comm (2 ^ (t : ℕ) * symDeficit T S' t)]; rw [Nat.add_sub_cancel]
        _ = 2 ^ (t : ℕ) * (if lowerCount T t ≥ lowerCount S t + 1 then 1 else 0) := by rw [ite_eq_left h_case]; simp
    · -- case `lowerCount T t < lowerCount S t + 1`
      have h0 : symDeficit T S t - symDeficit T S' t = 0 := by rw [h_fact]; rw [ite_eq_right h_case]
      have h_le : symDeficit T S t ≤ symDeficit T S' t := Nat.sub_eq_zero_iff_le.mp h0
      calc 2 ^ (t : ℕ) * symDeficit T S t - 2 ^ (t : ℕ) * symDeficit T S' t
          = 0 := by
            have : 2 ^ (t : ℕ) * symDeficit T S t ≤ 2 ^ (t : ℕ) * symDeficit T S' t := by
              exact Nat.mul_le_mul_left _ h_le
            exact Nat.sub_eq_zero_of_le this
        _ = 2 ^ (t : ℕ) * 0 := by rw [Nat.mul_zero]
        _ = 2 ^ (t : ℕ) * (if lowerCount T t ≥ lowerCount S t + 1 then 1 else 0) := by rw [ite_eq_right h_case]
  -- sum over the partition
  have sum_drop :
    (Finset.univ.sum (fun t => wSymDeficit T S t - wSymDeficit T S' t))
      = (W.sum (fun t => (2 : ℕ) ^ (t : ℕ) * (if lowerCount T t ≥ lowerCount S t + 1 then 1 else 0))) := by
    -- off-window contributes 0
    have offW_sum_zero : (Finset.univ.filter (fun t => ¬ (i ≤ t ∧ t < m))).sum
      (fun t => wSymDeficit T S t - wSymDeficit T S' t) = 0 := by
      refine Finset.sum_eq_zero ?z
      intro t ht; simp [offW t ht]
    have disj : Disjoint W (Finset.univ.filter (fun t => ¬ (i ≤ t ∧ t < m))) := by
      refine Finset.disjoint_left.mpr ?_
      intro t ht1 ht2
      have h1 := (Finset.mem_filter.mp ht1).2
      have h2 := (Finset.mem_filter.mp ht2).2
      exact h2 h1
    have sum_union_eq : (W ∪ Finset.univ.filter (fun t => ¬ (i ≤ t ∧ t < m))).sum (fun t => wSymDeficit T S t - wSymDeficit T S' t)
        = W.sum (fun t => wSymDeficit T S t - wSymDeficit T S' t)
        + (Finset.univ.filter (fun t => ¬ (i ≤ t ∧ t < m))).sum (fun t => wSymDeficit T S t - wSymDeficit T S' t) :=
      Finset.sum_union disj
    have offW' :
      (Finset.univ.filter (fun t => ¬ (i ≤ t ∧ t < m))).sum
        (fun t => wSymDeficit T S t - wSymDeficit T S' t) = 0 := offW_sum_zero
    have rewr :
      (Finset.univ.sum (fun t => wSymDeficit T S t - wSymDeficit T S' t))
        = (W.sum (fun t => wSymDeficit T S t - wSymDeficit T S' t)) +
          ((Finset.univ.filter (fun t => ¬ (i ≤ t ∧ t < m))).sum
            (fun t => wSymDeficit T S t - wSymDeficit T S' t)) := by
      rw [← sum_union_eq, ← window_eq]
    rw [rewr, offW']
    simp only [Nat.add_zero]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [onW t ht]
  -- bound the RHS sum from below by `2^(m-1)`
  -- there is at least one `t0 = pred m` inside W with `LC_T(t0) ≥ LC_S(t0)+1`
  -- (`prefix_gap_at_pred_of_max`), whose contribution to the sum is at least `2^(m-1)`.
  obtain ⟨t0, ht0_lt, hgap, ht0_eq_pred⟩ := prefix_gap_at_pred_of_max (T:=T) (S:=S) h
  have m_eq_choose : m = Classical.choose h := by
    -- Both m and Classical.choose h are maximal in the symmetric difference, so they must be equal
    have hm_prop := Classical.choose_spec h
    obtain ⟨hm_symm_choose, hmax_choose, hm_in_choose⟩ := hm_prop
    apply le_antisymm
    · have hm_in_symm : m ∈ (T.val \ S.val) ∪ (S.val \ T.val) := by
        simp only [Finset.mem_union, Finset.mem_sdiff]
        right
        exact ⟨hmS, hm_notT⟩
      exact hmax_choose m hm_in_symm
    · exact hm_max (Classical.choose h) hm_symm_choose
  have t0_eq_pred_early : (t0 : ℕ) = (m : ℕ) - 1 := by
    rw [m_eq_choose]
    exact ht0_eq_pred
  have t0_mem_W : t0 ∈ W := by
    have i_le_t0 : i ≤ t0 := by
      have hi_lt_m : (i : ℕ) < (m : ℕ) := hij
      have hi_le_pred : (i : ℕ) ≤ (m : ℕ) - 1 := Nat.le_pred_of_lt hi_lt_m
      rw [← t0_eq_pred_early] at hi_le_pred
      exact hi_le_pred
    have ht0_lt_m : t0 < m := by rw [m_eq_choose]; exact ht0_lt
    have : i ≤ t0 ∧ t0 < m := ⟨i_le_t0, ht0_lt_m⟩
    simpa [W]
  -- split W into `{t0}` and the rest, and bound
  have bound_drop :
    (W.sum (fun t => (2 : ℕ) ^ (t : ℕ) * (if lowerCount T t ≥ lowerCount S t + 1 then 1 else 0)))
      ≥ (2 : ℕ) ^ (t0 : ℕ) := by
    -- at `t0` the indicator is `1` because `hgap` says `LC_T(t0) ≥ LC_S(t0) + 1`
    have contrib_t0 :
      (2 : ℕ) ^ (t0 : ℕ) * (if lowerCount T t0 ≥ lowerCount S t0 + 1 then 1 else 0)
      = (2 : ℕ) ^ (t0 : ℕ) := by
      simp [hgap]
    calc (2 : ℕ) ^ (t0 : ℕ)
      _ = (2 : ℕ) ^ (t0 : ℕ) * (if lowerCount T t0 ≥ lowerCount S t0 + 1 then 1 else 0) := contrib_t0.symm
      _ ≤ W.sum (fun t => (2 : ℕ) ^ (t : ℕ) * (if lowerCount T t ≥ lowerCount S t + 1 then 1 else 0)) := by
          apply Finset.single_le_sum (fun t _ => Nat.zero_le _) t0_mem_W
  calc Finset.univ.sum (fun t => wSymDeficit T S t - wSymDeficit T S' t)
      _ = W.sum (fun t => (2 : ℕ) ^ (t : ℕ) * (if lowerCount T t ≥ lowerCount S t + 1 then 1 else 0)) := sum_drop
      _ ≥ (2 : ℕ) ^ (t0 : ℕ) := bound_drop
      _ = (2 : ℕ) ^ ((m : ℕ) - 1) := by rw [t0_eq_pred_early]

section
open Slice.UniqueTester

/-!
## Compression Convergence Theorem

The main result of this section: any family of slices can be compressed to a left-compressed
family of the same cardinality without increasing the edge energy. This is proved by strong
induction on the compression potential, which strictly decreases with each compression step.
-/

/-- **Compression convergence theorem.**

By repeatedly applying `compressStep`, any family `U` of slices can be transformed into a
left-compressed family `U'` with the same cardinality and no larger edge sum. The proof
uses strong induction on `compressionPotential`, which measures the "distance" from being
left-compressed and strictly decreases with each compression step. -/
lemma exists_leftCompressed_with_energy_le
  (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r)) :
  ∃ U' : Finset (Slice n r),
    LeftCompressed U' ∧
    U'.card = U.card ∧
    edgeSum (indicator U') ≤ edgeSum (indicator U) := by
  classical
  -- Strong induction on the potential
  have aux : ∀ (V : Finset (Slice n r)) (m : ℕ),
    compressionPotential V = m →
    ∃ V' : Finset (Slice n r),
      LeftCompressed V' ∧
      V'.card = V.card ∧
      edgeSum (indicator V') ≤ edgeSum (indicator V) := by
    intro V m
    induction m using Nat.strong_induction_on generalizing V with
    | ind m ih =>
    intro hpot
    -- Either V is left-compressed already, or there is a pair (i < j) that still compresses it.
    by_cases hLC : LeftCompressed V
    · exact ⟨V, hLC, rfl, le_rfl⟩
    · classical
      simp only [LeftCompressed] at hLC
      push Not at hLC
      rcases hLC with ⟨i, j, hij, h_not_closed⟩
      have hne : compressStep i j hij V ≠ V := by
        intro heq
        rcases h_not_closed with ⟨S, hS, hshift⟩
        have : Slice.shift i j hij S ∈ V := by
          rw [← heq]
          simp only [compressStep, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
          left
          exact ⟨S, hS, rfl⟩
        exact hshift this
      -- One (i,j)-compress step strictly lowers the potential
      have hpot_compress :
        compressionPotential (compressStep i j hij V)
          < compressionPotential V := by
        convert compressionPotential_strict_decrease_on_compress hij V (by convert hne)
      -- Apply the induction hypothesis to the strictly smaller potential
      set V₁ := compressStep i j hij V
      have hpot_lt : compressionPotential V₁ < m :=
        hpot.symm ▸ hpot_compress
      have := ih (compressionPotential V₁) hpot_lt V₁ rfl
      rcases this with ⟨V', hLC', hcard', hE'⟩
      -- Cards match along a single compress step
      have h_card_step :
        V₁.card = V.card :=
        card_compressStep i j hij (U:=V)
      -- Edge sum doesn't increase along a single compress step
      have hE_step :
        edgeSum (indicator V₁)
          ≤ edgeSum (indicator V) := by
        -- energy ≤ implies edgeSum ≤ since energy = edgeSum / c with c > 0
        have h_energy := compressStep_energy_le (hm:=hr) (hrn:=hrn) (i:=i) (j:=j) (hij:=hij) (U:=V)
        set c : ℝ := (2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ)
        have hc_pos : 0 < c := by
          have hcore : (0 : ℝ) < (Fintype.card (Slice n r) : ℝ) * (r : ℝ) * (n - r : ℝ) :=
            energy_denom_pos (hr:=hr) (hrn:=hrn)
          have : c = (2 : ℝ) * ((Fintype.card (Slice n r) : ℝ) * (r : ℝ) * (n - r : ℝ)) := by ring
          simpa [this] using mul_pos (by norm_num : (0 : ℝ) < 2) hcore
        have hc_ne : c ≠ 0 := ne_of_gt hc_pos
        show edgeSum (indicator (compressStep i j hij V)) ≤ edgeSum (indicator V)
        have hL : energy (indicator (compressStep i j hij V)) = edgeSum (indicator (compressStep i j hij V)) / c :=
          energy_eq_of_denom_ne_zero (f:=indicator (compressStep i j hij V)) hc_ne
        have hR : energy (indicator V) = edgeSum (indicator V) / c :=
          energy_eq_of_denom_ne_zero (f:=indicator V) hc_ne
        rw [hL, hR] at h_energy
        have := mul_le_mul_of_nonneg_right h_energy (le_of_lt hc_pos)
        simp only [div_mul_cancel₀ _ hc_ne] at this
        exact this
      refine ⟨V', hLC', ?_, ?_⟩
      · rw [hcard', h_card_step]
      · exact le_trans hE' hE_step
  exact aux U (compressionPotential U) rfl

  end
