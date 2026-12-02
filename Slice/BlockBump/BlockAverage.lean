import Mathlib.Data.Finset.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Interval.Finset.Nat
import Probability.Average.Basic
import Slice.Basic
import Slice.Influence.Normalized
import Slice.Fiber.ThresholdCharacterization
import Slice.Fiber.CardIdentities
import Slice.Fiber.MeanThreshold
import Slice.Fiber.EnergyThreshold
import Slice.Fiber.InfluenceThreshold
import Slice.Conditional.Mean
import Slice.Block
import Slice.PermOnBlock
import Slice.Blocks
import Slice.Conditional.MeanIndicator

/-!
# Block bump argument: random-block averages

Defines the functional `Ξ(U, F, A) = |F ∩ A| · T(F) + min(T(F), |A \ F|)` and computes its
average over all `m`-blocks `A` (`avg_over_blocks_Xi`): the result is
`(m(r-1)/n) · T + avgMinTail n r m T`, which depends on the fiber `F` only through its
threshold `T`. Along the way the file proves the binomial ratio `C(N-1, k-1)/C(N, k) = k/N`, the
expected intersection size `E_A[|F ∩ A|] = m(r-1)/n`, and the hypergeometric count showing that
sums over blocks of functions of `|A \ F|` depend only on `|F|`.
-/

noncomputable section
open BigOperators

namespace Slice
section
open Probability

variable {n m : ℕ} [DecidableEq (Fin n)]

/-! ## Binomial coefficient identities -/

/-- **Binomial coefficient ratio identity.**

For `0 < k ≤ N`, the ratio `C(N-1, k-1) / C(N, k) = k / N`.

This follows from the standard recurrence `C(N, k) * k = C(N-1, k-1) * N`. -/
lemma _root_.Slice.UniqueTester.binomial_ratio (N k : ℕ) (hk : 0 < k) (hkN : k ≤ N) :
    ((Nat.choose (N - 1) (k - 1) : ℝ) / (Nat.choose N k : ℝ)) = (k : ℝ) / (N : ℝ) := by
  have hN : 0 < N := Nat.lt_of_lt_of_le hk hkN
  have hchoose_pos : 0 < Nat.choose N k := Nat.choose_pos hkN
  have hN_pos : (N : ℝ) ≠ 0 := by norm_cast; omega
  have hk_pos : (k : ℝ) ≠ 0 := by norm_cast; omega
  have hchoose_ne_zero : (Nat.choose N k : ℝ) ≠ 0 := by norm_cast; omega
  -- `C(N, k) * k = C(N-1, k-1) * N`
  have key : (Nat.choose N k : ℝ) * k = (Nat.choose (N - 1) (k - 1) : ℝ) * N := by
    norm_cast
    have := Nat.choose_succ_right_eq (N - 1) (k - 1)
    have h1 : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.one_le_of_lt hk)
    have h2 : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.one_le_of_lt hN)
    rw [h1] at this
    have h3 : N - 1 - (k - 1) = N - k := by omega
    rw [h3] at this
    have h4 : Nat.choose N k = Nat.choose (N - 1) (k - 1) + Nat.choose (N - 1) k := by
      rw [← h1, ← h2]
      exact Nat.choose_succ_succ (N - 1) (k - 1)
    rw [h4, Nat.add_mul, this]
    have : (N - 1).choose (k - 1) * k + (N - 1).choose (k - 1) * (N - k) =
           (N - 1).choose (k - 1) * (k + (N - k)) := by ring
    rw [this]
    congr 1
    omega
  field_simp [hchoose_ne_zero, hN_pos]
  rw [key]

/-! ## The Xi functional -/

/-- The functional `Ξ(U, F, A) = |F ∩ A| · T(F) + min(T(F), |A \ F|)`, where `T(F)` is the
fiber threshold `fiberCount` of the `(r-1)`-set `F` with respect to the family `U`.

Averaging over all `m`-blocks `A` yields an expression depending on `F` only through `T(F)`
(`avg_over_blocks_Xi`). -/
def _root_.Slice.UniqueTester.Xi (U : Finset (Slice n r))
    (hr : 0 < r)
    (F : Slice n (r-1)) (A : Finset (Fin n)) : ℝ := by
  classical
  let T : ℕ := fiberCount hr U F
  let KcapA : ℕ := (F.1 ∩ A).card
  let AminusK : ℕ := (A \ F.1).card
  exact (KcapA : ℝ) * (T : ℝ) + (min T AminusK : ℝ)
open Slice.UniqueTester

/-! ## The intersection average: `E_A[|F ∩ A|] = m(r-1)/n` -/

/-- **Double-counting identity for intersection sizes.**

For a fixed `(r-1)`-fiber `F`, the sum of `|F ∩ A|` over all `m`-blocks equals
`C(n-1, m-1) * (r-1)`. Combined with `card_blocks`, this yields the average
`E_A[|F ∩ A|] = m(r-1)/n`.

Proof by Fubini: count pairs `(x, A)` with `x ∈ F` and `x ∈ A`. -/
lemma _root_.Slice.UniqueTester.sum_blocks_inter_card (F : Slice n (r-1)) (m : ℕ) (hm : 0 < m) :
  ∑ A ∈ blocks n m, ((F.1 ∩ A).card : ℝ)
  = (Nat.choose (n - 1) (m - 1) : ℝ) * ((r - 1 : ℕ) : ℝ) := by
  classical
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
  -- each `x` lies in `C(n-1, m-1)` of the `m`-blocks
  have hcount : ∀ x : Fin n,
      ((blocks n m).filter (fun A => x ∈ A)).card = Nat.choose (n - 1) (m - 1) := by
    intro x
    have h_card : ((Finset.univ : Finset (Fin n)).erase x).card = n - 1 := by
      rw [Finset.card_erase_of_mem (by simp : x ∈ Finset.univ)]
      simp [Fintype.card_fin]
    have key : ((blocks n m).filter (fun A => x ∈ A)).card
         = ((Finset.univ.erase x).powersetCard (m - 1)).card := by
      rw [blocks]
      exact card_filter_mem_powersetCard x (by simp) hm
    rw [key, Finset.card_powersetCard, h_card]

  have step1 : ∑ A ∈ blocks n m, ((F.1 ∩ A).card : ℝ)
             = ∑ A ∈ blocks n m, (∑ x ∈ F.1, if x ∈ A then (1:ℝ) else 0) := by
    congr 1
    funext A
    have inter_eq : (F.1 ∩ A).card = (F.1.filter (· ∈ A)).card := by
      rw [Finset.filter_mem_eq_inter, Finset.inter_comm]
    rw [inter_eq]
    have filter_eq : (F.1.filter (· ∈ A)).card = ∑ x ∈ F.1, if x ∈ A then 1 else 0 := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [filter_eq, Nat.cast_sum]
    congr 1
    funext x
    by_cases hx : x ∈ A <;> simp [hx]

  calc
    ∑ A ∈ blocks n m, ((F.1 ∩ A).card : ℝ)
        = ∑ A ∈ blocks n m, (∑ x ∈ F.1, if x ∈ A then (1:ℝ) else 0) := step1
    _   = ∑ x ∈ F.1, ∑ A ∈ blocks n m, (if x ∈ A then (1:ℝ) else 0) := by
            rw [Finset.sum_comm]
    _   = ∑ x ∈ F.1, (((blocks n m).filter (fun A => x ∈ A)).card : ℝ) := by
            congr 1
            funext x
            have : (∑ A ∈ blocks n m, if x ∈ A then (1:ℝ) else 0)
                 = ((blocks n m).filter (fun A => x ∈ A)).card := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
              simp only [Finset.sum_const, Finset.card_filter, nsmul_eq_mul, mul_one]
            simp [this]
    _   = ∑ x ∈ F.1, (Nat.choose (n - 1) (m - 1) : ℝ) := by
            congr 1
            funext x
            simp [hcount]
    _   = ((r - 1) : ℕ) * (Nat.choose (n - 1) (m - 1)) := by
            rw [Finset.sum_const, F.2]
            simp [nsmul_eq_mul]
    _   = (Nat.choose (n - 1) (m - 1) : ℝ) * ((r - 1 : ℕ) : ℝ) := by
            rw [mul_comm]

/-- **Expected intersection size.**

The average of `|F ∩ A|` over all `m`-blocks equals `m(r-1)/n`.
This follows from `sum_blocks_inter_card` and `binomial_ratio`. -/
lemma _root_.Slice.UniqueTester.avg_blocks_inter_card (F : Slice n (r-1)) (m : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
  (∑ A ∈ blocks n m, ((F.1 ∩ A).card : ℝ)) / (Nat.choose n m : ℝ)
  = ((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) := by
  classical
  have h1 := sum_blocks_inter_card F m hm
  have h2 : (blocks n m).card = Nat.choose n m := card_blocks
  have ratio :
    ((Nat.choose (n - 1) (m - 1) : ℝ) / (Nat.choose n m : ℝ)) = (m : ℝ) / (n : ℝ) := by
    simpa using binomial_ratio (N := n) (k := m) (hk := hm) (hkN := hmn)
  calc
    (∑ A ∈ blocks n m, ((F.1 ∩ A).card : ℝ)) / (Nat.choose n m : ℝ)
        = ((Nat.choose (n - 1) (m - 1) : ℝ) * ((r - 1 : ℕ) : ℝ)) / (Nat.choose n m : ℝ) := by
            simp [h1]
    _   = ((Nat.choose (n - 1) (m - 1) : ℝ) / (Nat.choose n m : ℝ)) * ((r - 1 : ℕ) : ℝ) := by
            field_simp
    _   = ((m : ℝ) / (n : ℝ)) * ((r - 1 : ℕ) : ℝ) := by simp [ratio]
    _   = ((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) := by
            field_simp

/-! ## The min-tail average depends only on `T` (and `n`, `r`, `m`), not on `F` -/

/-- **Hypergeometric counting formula.**

The number of `m`-blocks `A` with `|A ∩ F| = j` equals `C(|F|, j) * C(n - |F|, m - j)`
when `j ≤ min(m, |F|)` and `m - j ≤ n - |F|`, and zero otherwise.

This is the hypergeometric distribution: choosing `j` elements from `F`
and `m - j` elements from its complement. -/
lemma _root_.Slice.UniqueTester.card_blocks_with_inter_size_eq (F : Finset (Fin n)) (m j : ℕ) :
  ((blocks n m).filter (fun A => (A ∩ F).card = j)).card
  = if j ≤ min m F.card ∧ m - j ≤ n - F.card
    then Nat.choose F.card j * Nat.choose (n - F.card) (m - j)
    else 0 := by
  classical
  by_cases h : j ≤ min m F.card ∧ m - j ≤ n - F.card
  · simp only [h]
    -- bijection `{A : |A ∩ F| = j} ≃ {(B, C) : B ⊆ F, |B| = j, C ⊆ Fᶜ, |C| = m-j}`,
    -- `A ↦ (A ∩ F, A \ F)`
    have hj_le_m : j ≤ m := Nat.le_trans h.1 (Nat.min_le_left m F.card)
    have hj_le_F : j ≤ F.card := Nat.le_trans h.1 (Nat.min_le_right m F.card)
    have hmj_le : m - j ≤ n - F.card := h.2

    let Fc := (Finset.univ : Finset (Fin n)) \ F
    have hFc_card : Fc.card = n - F.card := by
      simp only [Fc]
      have hF_sub : F ⊆ (Finset.univ : Finset (Fin n)) := by intro x _; simp
      rw [Finset.card_sdiff_of_subset hF_sub, Finset.card_univ, Fintype.card_fin]

    let S := (blocks n m).filter (fun A => (A ∩ F).card = j)
    let T := F.powersetCard j ×ˢ Fc.powersetCard (m - j)

    have bij : S.card = T.card := by
      apply Finset.card_bij (i := fun A _ => (A ∩ F, A \ F))
      -- (i) Maps into target
      · intro A hA
        rw [Finset.mem_filter, mem_blocks] at hA
        simp only [T, Finset.mem_product]
        have hA_card : A.card = m := hA.1.2
        have hinter : (A ∩ F).card = j := hA.2
        constructor
        · rw [Finset.mem_powersetCard]
          constructor
          · exact Finset.inter_subset_right
          · exact hinter
        · rw [Finset.mem_powersetCard]
          constructor
          · intro x hx
            simp only [Fc, Finset.mem_sdiff]
            constructor
            · simp
            · exact (Finset.mem_sdiff.mp hx).2
          · have : (A ∩ F) ∪ (A \ F) = A := by
              ext x
              simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
              tauto
            have hdisj : Disjoint (A ∩ F) (A \ F) := by
              rw [Finset.disjoint_iff_inter_eq_empty]
              ext x
              simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty]
              tauto
            calc (A \ F).card = ((A ∩ F) ∪ (A \ F)).card - (A ∩ F).card := by
                  rw [Finset.card_union_of_disjoint hdisj]; omega
              _ = A.card - (A ∩ F).card := by rw [this]
              _ = m - j := by rw [hA_card, hinter]
      -- (ii) Injective
      · intro A₁ hA₁ A₂ hA₂ heq
        rw [Finset.mem_filter] at hA₁ hA₂
        have h1 : A₁ ∩ F = A₂ ∩ F := by simp only [Prod.ext_iff] at heq; exact heq.1
        have h2 : A₁ \ F = A₂ \ F := by simp only [Prod.ext_iff] at heq; exact heq.2
        ext x
        constructor <;> intro hx
        · by_cases hxF : x ∈ F
          · have : x ∈ A₁ ∩ F := Finset.mem_inter.mpr ⟨hx, hxF⟩
            rw [h1] at this
            exact Finset.mem_of_mem_inter_left this
          · have : x ∈ A₁ \ F := Finset.mem_sdiff.mpr ⟨hx, hxF⟩
            rw [h2] at this
            exact (Finset.mem_sdiff.mp this).1
        · by_cases hxF : x ∈ F
          · have : x ∈ A₂ ∩ F := Finset.mem_inter.mpr ⟨hx, hxF⟩
            rw [← h1] at this
            exact Finset.mem_of_mem_inter_left this
          · have : x ∈ A₂ \ F := Finset.mem_sdiff.mpr ⟨hx, hxF⟩
            rw [← h2] at this
            exact (Finset.mem_sdiff.mp this).1
      -- (iii) Surjective
      · intro ⟨B, C⟩ hBC
        simp only [T, Finset.mem_product] at hBC
        have hB_mem : B ∈ F.powersetCard j := hBC.1
        have hC_mem : C ∈ Fc.powersetCard (m - j) := hBC.2
        rw [Finset.mem_powersetCard] at hB_mem hC_mem
        have hB : B ⊆ F ∧ B.card = j := hB_mem
        have hC : C ⊆ Fc ∧ C.card = m - j := hC_mem
        use B ∪ C
        refine ⟨?_, ?_⟩
        · rw [Finset.mem_filter, mem_blocks]
          have hdisj : Disjoint B C := by
            apply Finset.disjoint_left.mpr
            intro x hxB hxC
            have : x ∈ F := hB.1 hxB
            have : x ∉ F := by
              have : x ∈ Fc := hC.1 hxC
              simp only [Fc, Finset.mem_sdiff] at this
              exact this.2
            contradiction
          have inter_eq : (B ∪ C) ∩ F = B := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · intro ⟨hxunion, hxF⟩
              cases hxunion with
              | inl hB_mem => exact hB_mem
              | inr hC_mem =>
                have : x ∈ Fc := hC.1 hC_mem
                simp only [Fc, Finset.mem_sdiff] at this
                exact absurd hxF this.2
            · intro hx
              exact ⟨Or.inl hx, hB.1 hx⟩
          constructor
          · constructor
            · intro x _; simp
            · rw [Finset.card_union_of_disjoint hdisj, hB.2, hC.2]; omega
          · rw [inter_eq, hB.2]
        · simp only [Prod.ext_iff]
          have inter_eq : (B ∪ C) ∩ F = B := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · intro ⟨hxunion, hxF⟩
              cases hxunion with
              | inl hB_mem => exact hB_mem
              | inr hC_mem =>
                have : x ∈ Fc := hC.1 hC_mem
                simp only [Fc, Finset.mem_sdiff] at this
                exact absurd hxF this.2
            · intro hx
              exact ⟨Or.inl hx, hB.1 hx⟩
          have sdiff_eq : (B ∪ C) \ F = C := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · intro ⟨hxunion, hxnF⟩
              cases hxunion with
              | inl hB_mem =>
                have : x ∈ F := hB.1 hB_mem
                contradiction
              | inr hC_mem => exact hC_mem
            · intro hx
              have : x ∉ F := by
                have : x ∈ Fc := hC.1 hx
                simp only [Fc, Finset.mem_sdiff] at this
                exact this.2
              exact ⟨Or.inr hx, this⟩
          exact ⟨inter_eq, sdiff_eq⟩

    calc ((blocks n m).filter (fun A => (A ∩ F).card = j)).card
        = T.card := bij
      _ = (F.powersetCard j).card * (Fc.powersetCard (m - j)).card := Finset.card_product _ _
      _ = Nat.choose F.card j * Nat.choose Fc.card (m - j) := by
          simp [Finset.card_powersetCard]
      _ = Nat.choose F.card j * Nat.choose (n - F.card) (m - j) := by
          rw [hFc_card]
  · simp only [h, ite_false]
    apply Finset.card_eq_zero.mpr
    rw [Finset.filter_eq_empty_iff]
    intro A hA hinter
    have hA_mem : A ∈ blocks n m := hA
    have hA_card : A.card = m := (mem_blocks.mp hA_mem).2
    -- a block with `|A ∩ F| = j` satisfies `j ≤ min m |F|` and `m - j ≤ n - |F|`
    have bound1 : (A ∩ F).card ≤ A.card := Finset.card_le_card (Finset.inter_subset_left)
    have bound2 : (A ∩ F).card ≤ F.card := Finset.card_le_card (Finset.inter_subset_right)
    have hj_bound : j ≤ min m F.card := by
      rw [← hinter, ← hA_card]
      exact Nat.le_min.mpr ⟨bound1, bound2⟩

    have hF_sub : F ⊆ (Finset.univ : Finset (Fin n)) := by intro x _; simp
    have huniv_card : (Finset.univ : Finset (Fin n)).card = n := by simp
    have bound : (A \ F).card ≤ ((Finset.univ : Finset (Fin n)) \ F).card := by
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_sdiff]
      have : x ∈ A \ F := hx
      have hxA : x ∈ A := (Finset.mem_sdiff.mp this).1
      have hxnF : x ∉ F := (Finset.mem_sdiff.mp this).2
      exact ⟨by simp, hxnF⟩
    have card_eq : (A \ F).card = m - j := by
      have : (A ∩ F) ∪ (A \ F) = A := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      have hdisj : Disjoint (A ∩ F) (A \ F) := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        ext x
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty]
        tauto
      calc (A \ F).card = ((A ∩ F) ∪ (A \ F)).card - (A ∩ F).card := by
            rw [Finset.card_union_of_disjoint hdisj]; omega
        _ = A.card - (A ∩ F).card := by rw [this]
        _ = m - j := by rw [hA_card, hinter]
    have univ_sdiff_card : ((Finset.univ : Finset (Fin n)) \ F).card = n - F.card := by
      rw [Finset.card_sdiff_of_subset hF_sub, huniv_card]
    have hmj_bound : m - j ≤ n - F.card := by
      calc m - j = (A \ F).card := card_eq.symm
        _ ≤ ((Finset.univ : Finset (Fin n)) \ F).card := bound
        _ = n - F.card := univ_sdiff_card

    exact h ⟨hj_bound, hmj_bound⟩

/-- **Block counting depends only on set cardinality.**

The number of `m`-blocks `A` with `|A \ K| = k` depends only on `|K|`, not on
the particular set `K`. This follows from the identity `|A \ K| = m - |A ∩ K|`
for `m`-blocks, reducing to the hypergeometric formula which depends only on `|K|`. -/
lemma _root_.Slice.UniqueTester.card_blocks_with_sdiff_size_eq_of_card_eq (m k : ℕ) (K K' : Finset (Fin n))
    (hcard : K.card = K'.card) :
  ((blocks n m).filter (fun A => (A \ K).card = k)).card
  = ((blocks n m).filter (fun A => (A \ K').card = k)).card := by
  classical
  -- for `m`-blocks, `|A \ K| = k` iff `|A ∩ K| = m - k`
  have hK : ((blocks n m).filter (fun A => (A \ K).card = k)).card
          = if k ≤ m
            then ((blocks n m).filter (fun A => (A ∩ K).card = m - k)).card
            else 0 := by
    by_cases hk : k ≤ m
    · simp only [hk, ite_true]
      congr 1
      ext A
      simp only [Finset.mem_filter, mem_blocks]
      constructor
      · intro ⟨hA, hsdiff⟩
        have hA_card : A.card = m := hA.2
        refine ⟨hA, ?_⟩
        have hdisj : Disjoint (A ∩ K) (A \ K) := by
          rw [Finset.disjoint_iff_inter_eq_empty]; ext x; simp
        have hunion : (A ∩ K) ∪ (A \ K) = A := by ext x; simp
        have : (A ∩ K).card + (A \ K).card = A.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        omega
      · intro ⟨hA, hinter⟩
        have hA_card : A.card = m := hA.2
        refine ⟨hA, ?_⟩
        have hdisj : Disjoint (A ∩ K) (A \ K) := by
          rw [Finset.disjoint_iff_inter_eq_empty]; ext x; simp
        have hunion : (A ∩ K) ∪ (A \ K) = A := by ext x; simp
        have : (A ∩ K).card + (A \ K).card = A.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        omega
    · simp only [hk, ite_false]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro A hA hsdiff
      push Not at hk
      have hA_card : A.card = m := (mem_blocks.mp hA).2
      have : (A \ K).card ≤ A.card := Finset.card_le_card (Finset.sdiff_subset)
      omega

  have hK' : ((blocks n m).filter (fun A => (A \ K').card = k)).card
           = if k ≤ m
             then ((blocks n m).filter (fun A => (A ∩ K').card = m - k)).card
             else 0 := by
    by_cases hk : k ≤ m
    · simp only [hk, ite_true]
      congr 1
      ext A
      simp only [Finset.mem_filter, mem_blocks]
      constructor
      · intro ⟨hA, hsdiff⟩
        have hA_card : A.card = m := hA.2
        refine ⟨hA, ?_⟩
        have hdisj : Disjoint (A ∩ K') (A \ K') := by
          rw [Finset.disjoint_iff_inter_eq_empty]; ext x; simp
        have hunion : (A ∩ K') ∪ (A \ K') = A := by ext x; simp <;> tauto
        have : (A ∩ K').card + (A \ K').card = A.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        omega
      · intro ⟨hA, hinter⟩
        have hA_card : A.card = m := hA.2
        refine ⟨hA, ?_⟩
        have hdisj : Disjoint (A ∩ K') (A \ K') := by
          rw [Finset.disjoint_iff_inter_eq_empty]; ext x; simp
        have hunion : (A ∩ K') ∪ (A \ K') = A := by ext x; simp
        have : (A ∩ K').card + (A \ K').card = A.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        omega
    · simp only [hk, ite_false]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro A hA hsdiff
      push Not at hk
      have hA_card : A.card = m := (mem_blocks.mp hA).2
      have : (A \ K').card ≤ A.card := Finset.card_le_card (Finset.sdiff_subset)
      omega

  rw [hK, hK']
  by_cases hk : k ≤ m
  · simp [hk]
    have key_K := card_blocks_with_inter_size_eq K m (m - k)
    have key_K' := card_blocks_with_inter_size_eq K' m (m - k)
    rw [key_K, key_K', hcard]
  · simp [hk]

/-- **Sum invariance under fiber choice.**

The sum of `h(|A \ F|)` over all `m`-blocks is independent of the particular
`(r-1)`-fiber `F`---it depends only on `|F| = r - 1`. This follows from
`card_blocks_with_sdiff_size_eq_of_card_eq`: for each value `k`, the number of
blocks achieving `|A \ F| = k` depends only on `|F|`. -/
lemma _root_.Slice.UniqueTester.sum_blocks_card_sdiff_invariant
  (m : ℕ)
  (h : ℕ → ℝ)
  (F F' : Slice n (r-1)) :
  ∑ A ∈ blocks n m, h ((A \ F.1).card)
  =
  ∑ A ∈ blocks n m, h ((A \ F'.1).card) := by
  classical
  have hF_card : F.1.card = r - 1 := F.2
  have hF'_card : F'.1.card = r - 1 := F'.2
  have count_eq : ∀ k : ℕ, ∀ (K : Finset (Fin n)) (hK : K.card = r - 1),
      ((blocks n m).filter (fun A => (A \ K).card = k)).card
      = ((blocks n m).filter (fun A => (A \ F.1).card = k)).card := by
    intro k K hK
    exact card_blocks_with_sdiff_size_eq_of_card_eq m k K F.1 (hK.trans hF_card.symm)
  have key : ∀ k : ℕ,
      ((blocks n m).filter (fun A => (A \ F'.1).card = k)).card
      = ((blocks n m).filter (fun A => (A \ F.1).card = k)).card := by
    intro k
    rw [count_eq k F'.1 hF'_card]
  -- partition the sum by `|A \ K|`
  have sum_by_fiber : ∀ (K : Finset (Fin n)),
      ∑ A ∈ blocks n m, h ((A \ K).card)
      = ∑ k ∈ Finset.range (m + 1), ∑ A ∈ (blocks n m).filter (fun A => (A \ K).card = k), h k := by
    intro K
    have : blocks n m = (Finset.range (m + 1)).biUnion (fun k => (blocks n m).filter (fun A => (A \ K).card = k)) := by
      ext A
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hA
        use (A \ K).card
        refine ⟨?_, hA, rfl⟩
        have : (A \ K).card ≤ A.card := Finset.card_le_card (Finset.sdiff_subset)
        have : A.card = m := (mem_blocks.mp hA).2
        omega
      · intro ⟨_, _, hA, _⟩
        exact hA
    conv_lhs => rw [this]
    rw [Finset.sum_biUnion]
    · congr 1
      funext k
      simp only [Finset.sum_filter]
      congr 1
      funext A
      by_cases hcard : (A \ K).card = k
      · simp [hcard]
      · simp [hcard]
    · intro i _ j _ hij
      apply Finset.disjoint_filter.mpr
      intro A _ hi hj
      exact absurd (Eq.trans hi.symm hj) hij

  have sum_reindex : ∀ (K : Finset (Fin n)),
      ∑ A ∈ blocks n m, h ((A \ K).card)
      = ∑ k ∈ Finset.range (m + 1), h k * (((blocks n m).filter (fun A => (A \ K).card = k)).card : ℝ) := by
    intro K
    rw [sum_by_fiber K]
    congr 1
    funext k
    rw [Finset.sum_const]
    simp [mul_comm]

  rw [sum_reindex F.1, sum_reindex F'.1]
  congr 1
  funext k
  congr 1
  rw [key k]

/-- A canonical reference fiber of size `m-1`, used to define `avgMinTail`.
This is the initial segment `{0, 1, ..., m-2}`. -/
def _root_.Slice.UniqueTester.avgMinTail_refFiber (n m : ℕ) (hm : m ≤ n) : Slice n (m-1) :=
  let hrm1 : m - 1 ≤ n := Nat.le_trans (Nat.sub_le m 1) hm
  ⟨block n (m-1) hrm1, by
    have : (block n (m-1) hrm1).card = m - 1 := card_block n (m-1) hrm1
    simp [this]⟩

/-- **Average min-tail term.**

The average of `min(T, |A \ F|)` over all `r`-subsets `A` of `Fin n`, for a fixed threshold `T`
and `F` the reference `(m-1)`-set `avgMinTail_refFiber`.  By `sum_blocks_card_sdiff_invariant`
every `(m-1)`-set `F` gives the same value (`sum_min_div_eq_avgMinTail`). -/
def _root_.Slice.UniqueTester.avgMinTail (n m r : ℕ) (hm : m ≤ n) (T : ℕ) : ℝ :=
  (∑ A ∈ blocks n r, (min T ((A \ (avgMinTail_refFiber n m hm).1).card) : ℝ)) / (Nat.choose n r : ℝ)

/-- The average min-tail is independent of the choice of `(m-1)`-fiber. -/
lemma _root_.Slice.UniqueTester.avgMinTail_independent (r : ℕ)
  (T : ℕ) (F F' : Slice n (m-1)) :
  (∑ A ∈ blocks n r, (min T ((A \ F.1).card) : ℝ)) / (Nat.choose n r : ℝ)
  =
  (∑ A ∈ blocks n r, (min T ((A \ F'.1).card) : ℝ)) / (Nat.choose n r : ℝ) := by
  classical
  have := sum_blocks_card_sdiff_invariant r (fun k => (min T k : ℝ)) F F'
  rw [this]

/-- For any `(m-1)`-fiber `F`, the normalized min-tail sum equals `avgMinTail`. -/
@[simp] lemma _root_.Slice.UniqueTester.sum_min_div_eq_avgMinTail (r : ℕ) (hm_bound : m ≤ n)
  (T : ℕ) (F : Slice n (m-1)) :
  (∑ A ∈ blocks n r, (min T ((A \ F.1).card) : ℝ)) / (Nat.choose n r : ℝ)
  = avgMinTail n m r hm_bound T := by
  classical
  unfold avgMinTail
  convert avgMinTail_independent r T F (avgMinTail_refFiber n m hm_bound)

/-! ## Main random-block averaging lemma for Xi -/

/-- **Random-block averaging for `Ξ`.**

For a family `U`, an `(r-1)`-set `F` with threshold `T := fiberCount U F`, and `0 < m ≤ n`,
averaging `Ξ(U, F, A)` over all `m`-blocks yields:
```
  (1/C(n,m)) * ∑_{|A|=m} Ξ(U,F,A) = (m(r-1)/n) * T + avgMinTail(n,r,m,T)
```
The first term is `E[|F ∩ A|] * T` and the second is `E[min(T, |A \ F|)]`.

In particular the block average of `Ξ` depends on `F` only through the threshold `T`. -/
lemma _root_.Slice.UniqueTester.avg_over_blocks_Xi
  (U : Finset (Slice n r)) (hr : 0 < r)
  (F : Slice n (r-1)) (m : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hr_bound : r ≤ n) :
  let T := fiberCount  hr U F
  (∑ A ∈ blocks n m, Xi  U hr F A) / (Nat.choose n m : ℝ)
  =
  ((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) * (T : ℝ)
  + avgMinTail n r m hr_bound T := by
  classical
  intro T
  -- expand `Ξ` into the intersection and min-tail terms
  have expand_Xi : ∑ A ∈ blocks n m, Xi U hr F A
       =
       ∑ A ∈ blocks n m, (((F.1 ∩ A).card : ℝ) * (T : ℝ))
       +
       ∑ A ∈ blocks n m, ((min T ((A \ F.1).card) : ℝ)) := by
    simp only [Xi, T]
    rw [← Finset.sum_add_distrib]
  have H1 :
    (∑ A ∈ blocks n m, ((F.1 ∩ A).card : ℝ)) / (Nat.choose n m : ℝ)
    = ((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) :=
    avg_blocks_inter_card F m hm hmn
  have H2 :
    (∑ A ∈ blocks n m, (min T ((A \ F.1).card) : ℝ)) / (Nat.choose n m : ℝ)
    = avgMinTail n r m hr_bound T :=
    sum_min_div_eq_avgMinTail m hr_bound T F
  calc (∑ A ∈ blocks n m, Xi U hr F A) / (Nat.choose n m : ℝ)
      = (∑ A ∈ blocks n m, (((F.1 ∩ A).card : ℝ) * (T : ℝ))
         + ∑ A ∈ blocks n m, ((min T ((A \ F.1).card) : ℝ))) / (Nat.choose n m : ℝ) := by
          rw [expand_Xi]
    _ = (∑ A ∈ blocks n m, (((F.1 ∩ A).card : ℝ) * (T : ℝ))) / (Nat.choose n m : ℝ)
        + (∑ A ∈ blocks n m, ((min T ((A \ F.1).card) : ℝ))) / (Nat.choose n m : ℝ) := by
          rw [add_div]
    _ = (∑ A ∈ blocks n m, ((F.1 ∩ A).card : ℝ)) * (T : ℝ) / (Nat.choose n m : ℝ)
        + (∑ A ∈ blocks n m, ((min T ((A \ F.1).card) : ℝ))) / (Nat.choose n m : ℝ) := by
          congr 1
          rw [← Finset.sum_mul]
    _ = ((∑ A ∈ blocks n m, ((F.1 ∩ A).card : ℝ)) / (Nat.choose n m : ℝ)) * (T : ℝ)
        + (∑ A ∈ blocks n m, ((min T ((A \ F.1).card) : ℝ))) / (Nat.choose n m : ℝ) := by
          congr 1
          rw [mul_comm, mul_div_assoc, mul_comm]
    _ = ((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) * (T : ℝ)
        + avgMinTail n r m hr_bound T := by
          rw [H1, H2]
end
end Slice
