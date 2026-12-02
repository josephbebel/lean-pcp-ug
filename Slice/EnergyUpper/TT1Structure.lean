import Slice.EnergyUpper.Kr2.PairsPositionAvg
open Finset
namespace Slice
section
open Slice.UniqueTester

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-!
# Structure of the overlap-`(r - 2)` moment polynomial

For a family `U` of `r`-subsets of `Fin n`, the threshold `T(F)` of an `(r - 1)`-subset `F` is
`fiberCount`, the number of ways to extend `F` to a member of `U`. A *kr2 pair* is a pair of
distinct `(r - 1)`-subsets meeting in `r - 2` elements, and `S_kr2 = offDiagonalK hr U (r - 2)`
is the sum of `innerCount` over kr2 pairs. This file proves:
1. When all thresholds are 0, `S_kr2 = 0` and `Q = ∑ T(F₁) T(F₂) = 0` over kr2 pairs.
2. If `S_kr2 = A · sumT_sq + B · sumT + D` holds for every family `U` with the same `A, B, D`,
   then `D = 0` (`kr2_polynomial_constant_zero`, from the empty family) and `B = -A`
   (`kr2_polynomial_linear_eq_neg_quad`, from the family `{{0, …, r-1}}`).
-/

/-- `innerCount U F₁ F₂ = 0` when the threshold of `F₁` is 0: no coordinate can have rank below
a zero threshold. -/
lemma _root_.Slice.UniqueTester.innerCount_zero_when_threshold_zero
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r)
    (U : Finset (Slice n r))
    (F₁ F₂ : Slice n (r - 1))
    (h_T1_zero : fiberCount (by omega : 0 < r) U F₁ = 0) :
    innerCount hr U F₁ F₂ = 0 := by
  unfold innerCount
  apply Finset.sum_eq_zero
  intro i _
  have hlt : ¬ fiberRank F₁ i < fiberCount (by omega : 0 < r) U F₁ := by
    simp only [h_T1_zero, not_lt_zero, not_false_eq_true]
  simp only [hlt, false_and, and_false, ↓reduceIte]

/-- `innerCount U F₁ F₂ = 0` when the threshold of `F₂` is 0. -/
lemma _root_.Slice.UniqueTester.innerCount_zero_when_threshold_zero'
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r)
    (U : Finset (Slice n r))
    (F₁ F₂ : Slice n (r - 1))
    (h_T2_zero : fiberCount (by omega : 0 < r) U F₂ = 0) :
    innerCount hr U F₁ F₂ = 0 := by
  unfold innerCount
  apply Finset.sum_eq_zero
  intro i _
  have hlt : ¬ fiberRank F₂ i < fiberCount (by omega : 0 < r) U F₂ := by
    simp only [h_T2_zero, not_lt_zero, not_false_eq_true]
  simp only [hlt, and_false, ↓reduceIte]

/-- If every threshold is 0, the quadratic moment `∑ T(F₁) T(F₂)` over kr2 pairs is 0. -/
lemma _root_.Slice.UniqueTester.kr2_quadratic_moment_zero_when_all_T_zero
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r)
    (U : Finset (Slice n r))
    (h_all_zero : ∀ F : Slice n (r - 1), fiberCount (by omega : 0 < r) U F = 0) :
    ∑ F₁ : Slice n (r - 1),
      ∑ F₂ ∈ kr2Neighbors F₁,
        (fiberCount (by omega : 0 < r) U F₁ : ℝ) *
        (fiberCount (by omega : 0 < r) U F₂ : ℝ) = 0 := by
  apply Finset.sum_eq_zero
  intro F₁ _
  apply Finset.sum_eq_zero
  intro F₂ _
  rw [h_all_zero F₁]
  simp

/-- If every threshold is 0, then `S_kr2 = offDiagonalK hr U (r - 2) = 0`. -/
lemma _root_.Slice.UniqueTester.offDiagonalK_kr2_zero_when_all_T_zero
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r)
    (U : Finset (Slice n r))
    (h_all_zero : ∀ F : Slice n (r - 1), fiberCount (by omega : 0 < r) U F = 0) :
    offDiagonalK hr U (r - 2) = 0 := by
  unfold offDiagonalK
  apply Finset.sum_eq_zero
  intro F₁ _
  apply Finset.sum_eq_zero
  intro F₂ _
  exact innerCount_zero_when_threshold_zero hr U F₁ F₂ (h_all_zero F₁)

/-- If `S_kr2 = A · sumT_sq + B · sumT + D` for every family `U`, the constant term `D` is 0.

Evaluate at the empty family: all thresholds vanish, so `S_kr2`, `sumT` and `sumT_sq` are 0
(`offDiagonalK_kr2_zero_when_all_T_zero`), leaving `0 = D`. -/
lemma _root_.Slice.UniqueTester.kr2_polynomial_constant_zero
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r)
    (A B D : ℝ)
    (h_universal : ∀ (U : Finset (Slice n r)),
      offDiagonalK hr U (r - 2) =
        A * sumT_sq hr U + B * sumT hr U + D) :
    D = 0 := by
  -- Evaluate at the empty family, where all thresholds are 0.
  let U₀ : Finset (Slice n r) := ∅
  have hLC₀ : Slice.LeftCompressed U₀ := by
    intro i j hij S hS
    exact absurd hS (Finset.notMem_empty _)
  have h_all_zero : ∀ F : Slice n (r - 1), fiberCount (by omega : 0 < r) U₀ F = 0 := by
    intro F
    unfold fiberCount
    have h_filter_empty : ((fiberChoices F).attach.filter fun x =>
        fiberMember (by omega : 0 < r) F x.1
          (by have : x.1 ∈ fiberChoices F := x.2
              exact (mem_fiberChoices (F:=F) (x:=x.1)).1 this)
          ∈ U₀) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _
      exact Finset.notMem_empty _
    simp only [h_filter_empty, Finset.card_empty]
  have h_S_zero : offDiagonalK hr U₀ (r - 2) = 0 :=
    offDiagonalK_kr2_zero_when_all_T_zero hr U₀ h_all_zero
  have h_sumT_zero : sumT hr U₀ = 0 := by
    unfold sumT fiberT
    apply Finset.sum_eq_zero
    intro F _
    have := h_all_zero F
    simp only [Nat.cast_eq_zero] at this ⊢
    exact this
  have h_sumT_sq_zero : sumT_sq hr U₀ = 0 := by
    unfold sumT_sq fiberT
    apply Finset.sum_eq_zero
    intro F _
    have := h_all_zero F
    simp [this]
  have h_poly := h_universal U₀
  rw [h_S_zero, h_sumT_zero, h_sumT_sq_zero] at h_poly
  linarith

/-- If fiber `F₀` has threshold 1 and every other fiber has threshold 0, then
`innerCount U F₁ F₂ = 0` for all `F₁ ≠ F₂`: one of `F₁, F₂` differs from `F₀` and so has threshold
0. -/
lemma _root_.Slice.UniqueTester.innerCount_zero_single_fiber_T1
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r)
    (U : Finset (Slice n r))
    (F₀ : Slice n (r - 1))
    (h_single : ∀ F : Slice n (r - 1),
      fiberCount (by omega : 0 < r) U F = if F = F₀ then 1 else 0)
    (F₁ F₂ : Slice n (r - 1))
    (h_ne : F₁ ≠ F₂) :
    innerCount hr U F₁ F₂ = 0 := by
  by_cases h1 : F₁ = F₀
  · have h2 : F₂ ≠ F₀ := by
      intro heq
      rw [h1, heq] at h_ne
      exact h_ne rfl
    have hT2 : fiberCount (by omega : 0 < r) U F₂ = 0 := by
      rw [h_single F₂]
      simp [h2]
    exact innerCount_zero_when_threshold_zero' hr U F₁ F₂ hT2
  · have hT1 : fiberCount (by omega : 0 < r) U F₁ = 0 := by
      rw [h_single F₁]
      simp [h1]
    exact innerCount_zero_when_threshold_zero hr U F₁ F₂ hT1

/-- If `S_kr2 = A · sumT_sq + B · sumT + D` for every family `U` and `D = 0`, then `B = -A`.

Evaluate at the left-compressed family `U₁ = {S₀}` with `S₀ = {0, …, r-1}` (this needs
`r < n`). Every threshold is 0 or 1, so `sumT_sq = sumT`, and `sumT ≥ 1` because the fiber
`{0, …, r-2}` has threshold 1. Moreover `S_kr2 = 0`: a coordinate `i` of rank 0 below the
threshold in both fibers of a kr2 pair would give `F₁ ∪ {i} = S₀ = F₂ ∪ {i}`, hence `F₁ = F₂`.
So `0 = (A + B) · sumT` with `sumT ≠ 0`.
-/
lemma _root_.Slice.UniqueTester.kr2_polynomial_linear_eq_neg_quad
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r) (hrn : r < n)
    (A B D : ℝ)
    (h_universal : ∀ (U : Finset (Slice n r)),
      offDiagonalK hr U (r - 2) =
        A * sumT_sq hr U + B * sumT hr U + D)
    (h_D_zero : D = 0) :
    B = -A := by
  -- Test family: `U₁ = {S₀}` with `S₀ = {0, …, r-1}`.

  let S₀_set : Finset (Fin n) := Finset.univ.filter (fun i => i.val < r)

  have hS₀_card : S₀_set.card = r := by
    change (Finset.univ.filter (fun i : Fin n => i.val < r)).card = r
    rw [← Fintype.card_subtype]
    convert Fintype.card_fin_lt_of_le (Nat.le_of_lt hrn) using 1

  let S₀ : Slice n r := ⟨S₀_set, hS₀_card⟩

  let U₁ : Finset (Slice n r) := {S₀}

  -- `U₁` is left-compressed: if `j ∈ S₀` and `i < j`, then `i ∈ S₀`, so no shift applies.
  have hLC₁ : Slice.LeftCompressed U₁ := by
    intro i j hij S hS
    simp only [U₁, Finset.mem_singleton] at hS ⊢
    subst hS
    have hS₀_initial : ∀ x : Fin n, x ∈ S₀_set ↔ x.val < r := by
      intro x; simp only [S₀_set, Finset.mem_filter, Finset.mem_univ, true_and]
    apply Slice.shift_of_not_applicable
    push Not
    intro hj
    rw [hS₀_initial] at hj ⊢
    exact Nat.lt_trans (Fin.lt_def.mp hij) hj

  -- The fiber `F₀ = {0, …, r-2}` has threshold 1: its only extension into `U₁` adds `r - 1`.
  let F₀_set : Finset (Fin n) := Finset.univ.filter (fun i => i.val < r - 1)

  have hF₀_card : F₀_set.card = r - 1 := by
    change (Finset.univ.filter (fun i : Fin n => i.val < r - 1)).card = r - 1
    rw [← Fintype.card_subtype]
    have h_le : r - 1 ≤ n := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le r 1) hrn)
    convert Fintype.card_fin_lt_of_le h_le using 1

  let F₀ : Slice n (r - 1) := ⟨F₀_set, hF₀_card⟩

  have h_T_F₀ : fiberCount (by omega : 0 < r) U₁ F₀ = 1 := by
    classical
    unfold fiberCount

    have hr1_lt_n : r - 1 < n := Nat.lt_of_le_of_lt (Nat.sub_le r 1) hrn
    let r1 : Fin n := ⟨r - 1, hr1_lt_n⟩

    have hr1_notin_F₀ : r1 ∉ F₀.1 := by
      simp only [F₀, F₀_set, Finset.mem_filter, Finset.mem_univ, true_and, r1]
      omega

    have h_fib_eq_S₀ : fiberMember (by omega : 0 < r) F₀ r1 hr1_notin_F₀ = S₀ := by
      apply Subtype.ext
      simp only [fiberMember, S₀, S₀_set, F₀, F₀_set]
      ext i
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        cases h with
        | inl h => rw [h]; simp only [r1]; omega
        | inr h => omega
      · intro h
        by_cases hi : i.val = r - 1
        · left; ext; simp [r1, hi]
        · right; omega

    have h_unique : ∀ x : Fin n, (hx_notin : x ∉ F₀.1) →
        fiberMember (by omega : 0 < r) F₀ x hx_notin = S₀ → x = r1 := by
      intro x hx_notin hfib_eq
      have hx_val : x.val = r - 1 := by
        have hval_eq : (fiberMember (by omega : 0 < r) F₀ x hx_notin).val = S₀.val := congrArg Subtype.val hfib_eq
        simp only [fiberMember, S₀, S₀_set, F₀, F₀_set] at hval_eq
        have hx_in_S₀ : x ∈ S₀_set := by
          have heq : insert x F₀_set = S₀_set := hval_eq
          rw [← heq]
          exact Finset.mem_insert_self x F₀_set
        simp only [S₀_set, Finset.mem_filter, Finset.mem_univ, true_and] at hx_in_S₀
        have hx_ge : x.val ≥ r - 1 := by
          simp only [F₀, F₀_set, Finset.mem_filter, Finset.mem_univ, true_and] at hx_notin
          omega
        omega
      ext; simp [r1, hx_val]

    have h_filter_eq : ((fiberChoices F₀).attach.filter fun x =>
        fiberMember (by omega : 0 < r) F₀ x.1 (fiberChoices_witness F₀ x) ∈ U₁) =
        {⟨r1, mem_fiberChoices.mpr hr1_notin_F₀⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_singleton, U₁]
      constructor
      · intro hfib_in_U₁
        have hx_notin : x ∉ F₀.1 := fiberChoices_witness F₀ ⟨x, hx⟩
        have heq := h_unique x hx_notin hfib_in_U₁
        ext
        simp [heq]
      · intro heq
        simp only [Subtype.mk.injEq] at heq
        subst heq
        convert h_fib_eq_S₀
    rw [h_filter_eq]
    simp

  -- Every threshold is at most 1: at most one `x` satisfies `F ∪ {x} = S₀`.

  have h_T_01 : ∀ F : Slice n (r - 1), fiberCount (by omega : 0 < r) U₁ F ≤ 1 := by
    intro F
    classical
    unfold fiberCount
    by_cases h : ∃ x : { x // x ∈ fiberChoices F }, fiberMember (by omega : 0 < r) F x.1 (fiberChoices_witness F x) = S₀
    · obtain ⟨⟨x, hx_mem⟩, hx_eq⟩ := h
      have h_unique : ∀ y : { y // y ∈ fiberChoices F },
          fiberMember (by omega : 0 < r) F y.1 (fiberChoices_witness F y) = S₀ → y.1 = x := by
        intro ⟨y, hy_mem⟩ hy_eq
        have hx_val : (fiberMember (by omega : 0 < r) F x (fiberChoices_witness F ⟨x, hx_mem⟩)).val = S₀.val :=
          congrArg Subtype.val hx_eq
        have hy_val : (fiberMember (by omega : 0 < r) F y (fiberChoices_witness F ⟨y, hy_mem⟩)).val = S₀.val :=
          congrArg Subtype.val hy_eq
        simp only [fiberMember] at hx_val hy_val
        have : insert x F.1 = insert y F.1 := hx_val.trans hy_val.symm
        have hx_notin : x ∉ F.1 := fiberChoices_witness F ⟨x, hx_mem⟩
        have hy_notin : y ∉ F.1 := fiberChoices_witness F ⟨y, hy_mem⟩
        by_contra hne
        have hx_in_insert_y : x ∈ insert y F.1 := by rw [← this]; exact Finset.mem_insert_self x F.1
        cases Finset.mem_insert.mp hx_in_insert_y with
        | inl heq => exact hne heq.symm
        | inr hx_in_F => exact hx_notin hx_in_F
      have h_card_le : ((fiberChoices F).attach.filter fun z =>
          fiberMember (by omega : 0 < r) F z.1 (fiberChoices_witness F z) ∈ U₁).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [Finset.mem_filter, Finset.mem_attach, true_and, U₁, Finset.mem_singleton] at ha hb
        have ha' := h_unique a ha
        have hb' := h_unique b hb
        apply Subtype.ext
        exact ha'.trans hb'.symm
      exact h_card_le
    · push Not at h
      have h_filter_empty : ((fiberChoices F).attach.filter fun z =>
          fiberMember (by omega : 0 < r) F z.1 (fiberChoices_witness F z) ∈ U₁) = ∅ := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_attach, true_and, U₁, Finset.mem_singleton,
                   Finset.notMem_empty, iff_false]
        exact h z
      rw [h_filter_empty]
      simp

  -- Hence `sumT_sq = sumT`.
  have h_sumT_sq_eq_sumT : sumT_sq hr U₁ = sumT hr U₁ := by
    unfold sumT_sq sumT fiberT
    apply Finset.sum_congr rfl
    intro F _
    have hT_le : fiberCount (by omega : 0 < r) U₁ F ≤ 1 := h_T_01 F
    cases Nat.le_one_iff_eq_zero_or_eq_one.mp hT_le with
    | inl h => simp [h]
    | inr h => simp [h]

  -- `sumT ≥ 1` because `T(F₀) = 1`.
  have h_sumT_pos : sumT hr U₁ ≥ 1 := by
    unfold sumT fiberT
    have h_le : (fiberCount (by omega : 0 < r) U₁ F₀ : ℝ) ≤
        ∑ F : Slice n (r - 1), (fiberCount (by omega : 0 < r) U₁ F : ℝ) :=
      Finset.single_le_sum (fun F _ => Nat.cast_nonneg _) (Finset.mem_univ F₀)
    calc (1 : ℝ) = (fiberCount (by omega : 0 < r) U₁ F₀ : ℝ) := by rw [h_T_F₀]; norm_num
      _ ≤ ∑ F : Slice n (r - 1), (fiberCount (by omega : 0 < r) U₁ F : ℝ) := h_le

  -- `S_kr2 = 0`: if `i` lies below the threshold in both fibers of a kr2 pair, then
  -- `F₁ ∪ {i} = S₀ = F₂ ∪ {i}` by `leftCompressed_threshold_characterization`, so `F₁ = F₂`.
  have h_S_kr2_0 : offDiagonalK hr U₁ (r - 2) = 0 := by
    unfold offDiagonalK innerCount
    apply Finset.sum_eq_zero
    intro F₁ _
    apply Finset.sum_eq_zero
    intro F₂ hF₂_mem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF₂_mem
    obtain ⟨hF₁_ne_F₂, _⟩ := hF₂_mem
    apply Finset.sum_eq_zero
    intro i _
    simp only [ite_eq_right_iff, one_ne_zero]
    intro ⟨hi_notin_F₁, hrank₁, hi_notin_F₂, hrank₂⟩
    have hT₁_le : fiberCount (by omega : 0 < r) U₁ F₁ ≤ 1 := h_T_01 F₁
    have hT₂_le : fiberCount (by omega : 0 < r) U₁ F₂ ≤ 1 := h_T_01 F₂
    have hrank₁_zero : fiberRank F₁ i = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le hrank₁ hT₁_le)
    have hrank₂_zero : fiberRank F₂ i = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le hrank₂ hT₂_le)
    have hT₁_pos : 0 < fiberCount (by omega : 0 < r) U₁ F₁ := Nat.pos_of_ne_zero (fun h => by simp [h] at hrank₁)
    have hT₂_pos : 0 < fiberCount (by omega : 0 < r) U₁ F₂ := Nat.pos_of_ne_zero (fun h => by simp [h] at hrank₂)
    have h_in_U₁ : fiberMember (by omega : 0 < r) F₁ i hi_notin_F₁ ∈ U₁ := by
      rw [leftCompressed_threshold_characterization (by omega : 0 < r) U₁ hLC₁ F₁ i hi_notin_F₁]
      exact hrank₁
    have h_in_U₂ : fiberMember (by omega : 0 < r) F₂ i hi_notin_F₂ ∈ U₁ := by
      rw [leftCompressed_threshold_characterization (by omega : 0 < r) U₁ hLC₁ F₂ i hi_notin_F₂]
      exact hrank₂
    simp only [U₁, Finset.mem_singleton] at h_in_U₁ h_in_U₂
    have heq : F₁ = F₂ := by
      apply Subtype.ext
      have h₁ : (fiberMember (by omega : 0 < r) F₁ i hi_notin_F₁).val = S₀.val := congrArg Subtype.val h_in_U₁
      have h₂ : (fiberMember (by omega : 0 < r) F₂ i hi_notin_F₂).val = S₀.val := congrArg Subtype.val h_in_U₂
      simp only [fiberMember] at h₁ h₂
      have h_insert_eq : insert i F₁.1 = insert i F₂.1 := h₁.trans h₂.symm
      ext x
      by_cases hx : x = i
      · subst hx
        constructor
        · intro h; exact (hi_notin_F₁ h).elim
        · intro h; exact (hi_notin_F₂ h).elim
      · constructor
        · intro hx_in_F₁
          have hx_in_ins : x ∈ insert i F₁.1 := Finset.mem_insert_of_mem hx_in_F₁
          rw [h_insert_eq] at hx_in_ins
          cases Finset.mem_insert.mp hx_in_ins with
          | inl heq => exact (hx heq).elim
          | inr h => exact h
        · intro hx_in_F₂
          have hx_in_ins : x ∈ insert i F₂.1 := Finset.mem_insert_of_mem hx_in_F₂
          rw [← h_insert_eq] at hx_in_ins
          cases Finset.mem_insert.mp hx_in_ins with
          | inl heq => exact (hx heq).elim
          | inr h => exact h
    exact hF₁_ne_F₂ heq

  -- `0 = (A + B) · sumT` with `sumT ≥ 1`.
  have h_poly := h_universal U₁
  rw [h_S_kr2_0, h_sumT_sq_eq_sumT, h_D_zero] at h_poly
  have h_factor : (A + B) * sumT hr U₁ = 0 := by linarith
  have h_sumT_ne_zero : sumT hr U₁ ≠ 0 := by linarith
  have h_sum : A + B = 0 := (mul_eq_zero.mp h_factor).resolve_right h_sumT_ne_zero
  linarith


end
end Slice
