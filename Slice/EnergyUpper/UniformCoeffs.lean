import Slice.EnergyUpper.TestFamilies

/-!
# Test families with independent threshold moments

`poly2_B_unique`: in an affine form `A x + B y + D`, the coefficient `B` is determined by two
values with distinct `y`. `exists_three_test_families_for_kr2`: for `1 < r` and `r + 2 < n` there
are three families of `r`-subsets of `Fin n` whose `(sumT_sq, sumT, 1)` vectors are affinely
independent (a nonzero `2 × 2` determinant), where `sumT` and `sumT_sq` are the sums of the fiber
thresholds and of their squares.
-/

open Finset
namespace Slice
section
open Slice.UniqueTester

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- If `A x₁ + B₁ y₁ + D = A x₁ + B₂ y₁ + D` and `A x₂ + B₁ y₂ + D = A x₂ + B₂ y₂ + D` with
`y₁ ≠ y₂`, then `B₁ = B₂`. -/
lemma _root_.Slice.UniqueTester.poly2_B_unique
    (A D : ℝ)
    {B₁ B₂ : ℝ}
    {x₁ x₂ : ℝ} {y₁ y₂ : ℝ}
    (h₁ : A * x₁ + B₁ * y₁ + D = A * x₁ + B₂ * y₁ + D)
    (h₂ : A * x₂ + B₁ * y₂ + D = A * x₂ + B₂ * y₂ + D)
    (h_y_ne : y₁ ≠ y₂) :
    B₁ = B₂ := by
  have eq₁ : (B₁ - B₂) * y₁ = 0 := by linarith
  have eq₂ : (B₁ - B₂) * y₂ = 0 := by linarith

  have h_diff : (B₁ - B₂) * (y₁ - y₂) = 0 := by
    calc (B₁ - B₂) * (y₁ - y₂)
        = (B₁ - B₂) * y₁ - (B₁ - B₂) * y₂ := by ring
      _ = 0 - 0 := by rw [eq₁, eq₂]
      _ = 0 := by ring

  have h_y_diff_ne : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr h_y_ne
  have : B₁ - B₂ = 0 := by
    by_contra h_ne
    have : (B₁ - B₂) * (y₁ - y₂) ≠ 0 := mul_ne_zero h_ne h_y_diff_ne
    exact this h_diff

  linarith

/-- For `1 < r` and `r + 2 < n`, there are three families `U₀, U₁, U₂` of `r`-sets with
`(sumT_sq U₁ - sumT_sq U₀)(sumT U₂ - sumT U₀) - (sumT_sq U₂ - sumT_sq U₀)(sumT U₁ - sumT U₀) ≠ 0`,
that is, whose `(sumT_sq, sumT, 1)` vectors are affinely independent.

The proof takes `U₀ = ∅`, `U₁ = {S₀}` and `U₂ = {S₀, S₁}` with `S₀ = {0, …, r-1}` and
`S₁ = {0, …, r-2, r}`; all three are left-compressed, but the statement does not record this.
All thresholds of `U₁` are at most 1, so `sumT_sq U₁ = sumT U₁ ≥ 1`, while the fiber
`{0, …, r-2}` has threshold 2 in `U₂`, so `sumT_sq U₂ - sumT U₂ ≥ 2`. The determinant is then
`sumT U₁ · (sumT U₂ - sumT_sq U₂) ≠ 0`. -/
lemma _root_.Slice.UniqueTester.exists_three_test_families_for_kr2
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r) (hrn : r + 2 < n) :  
  ∃ (U₀ U₁ U₂ : Finset (Slice n r)),
    -- affine independence: a nonzero determinant
    ((sumT_sq hr U₁ - sumT_sq hr U₀) * (sumT hr U₂ - sumT hr U₀) -
     (sumT_sq hr U₂ - sumT_sq hr U₀) * (sumT hr U₁ - sumT hr U₀)) ≠ 0 := by
  -- `U₀ = ∅`
  let U₀ : Finset (Slice n r) := ∅
  have hLC₀ : Slice.LeftCompressed U₀ := empty_leftCompressed

  -- `U₁ = {S₀}` with `S₀ = {0, …, r-1}`
  let S₀_set : Finset (Fin n) := Finset.univ.filter (fun i => i.val < r)
  have hS₀_card : S₀_set.card = r := by
    change (Finset.univ.filter (fun i : Fin n => i.val < r)).card = r
    rw [← Fintype.card_subtype]
    convert Fintype.card_fin_lt_of_le (Nat.le_of_lt (by omega : r < n)) using 1
  let S₀ : Slice n r := ⟨S₀_set, hS₀_card⟩
  let U₁ : Finset (Slice n r) := {S₀}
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

  -- `U₂ = {S₀, S₁}` with `S₁ = {0, …, r-2} ∪ {r}`
  let S₁_base : Finset (Fin n) := Finset.univ.filter (fun i => i.val < r - 1)
  have hr_lt_n : r < n := by omega
  let r_elem : Fin n := ⟨r, hr_lt_n⟩
  let S₁_set : Finset (Fin n) := S₁_base ∪ {r_elem}
  have hS₁_card : S₁_set.card = r := by
    simp only [S₁_set, S₁_base]
    rw [Finset.card_union_of_disjoint]
    · rw [Finset.card_singleton]
      have hbase : (Finset.univ.filter (fun i : Fin n => i.val < r - 1)).card = r - 1 := by
        rw [← Fintype.card_subtype]
        have h_le : r - 1 ≤ n := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le r 1) (by omega : r < n))
        convert Fintype.card_fin_lt_of_le h_le using 1
      rw [hbase]
      exact Nat.sub_add_cancel (Nat.one_le_of_lt hr)
    · simp only [Finset.disjoint_singleton_right, Finset.mem_filter, Finset.mem_univ, true_and, r_elem]
      omega
  let S₁ : Slice n r := ⟨S₁_set, hS₁_card⟩
  let U₂ : Finset (Slice n r) := {S₀, S₁}

  have hLC₂ : Slice.LeftCompressed U₂ := by
    intro i j hij S hS
    simp only [U₂, Finset.mem_insert, Finset.mem_singleton] at hS ⊢
    cases hS with
    | inl hS_eq_S₀ =>
      -- `S = S₀`: an initial segment, so the shift is the identity
      left
      subst hS_eq_S₀
      have hS₀_initial : ∀ x : Fin n, x ∈ S₀_set ↔ x.val < r := by
        intro x; simp only [S₀_set, Finset.mem_filter, Finset.mem_univ, true_and]
      conv_lhs => rw [Slice.shift_of_not_applicable (by
        push Not
        intro hj
        rw [hS₀_initial] at hj ⊢
        exact Nat.lt_trans (Fin.lt_def.mp hij) hj)]
    | inr hS_eq_S₁ =>
      -- `S = S₁`: an applicable shift must move `r` to `r - 1`, giving `S₀`
      subst hS_eq_S₁
      by_cases h_appl : j ∈ S₁.val ∧ i ∉ S₁.val
      · have hj_in : j ∈ S₁_set := h_appl.1
        have hi_notin : i ∉ S₁_set := h_appl.2
        simp only [S₁_set, S₁_base, r_elem, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_singleton] at hj_in hi_notin
        push Not at hi_notin
        have hi_ne_r_val : i.val ≠ r := by
          intro heq
          have : i = r_elem := Fin.ext heq
          exact hi_notin.2 this
        have hi_eq_rm1 : i.val = r - 1 := by
          have hi_ge : i.val ≥ r - 1 := hi_notin.1
          cases hj_in with
          | inl hj_lt =>
            have : i.val < r - 1 := Nat.lt_trans (Fin.lt_def.mp hij) hj_lt
            omega
          | inr hj_eq_r =>
            have hj_val : j.val = r := by simp only [hj_eq_r]
            omega
        have hj_eq_r : j.val = r := by
          cases hj_in with
          | inl hj_lt =>
            have : i.val < r - 1 := Nat.lt_trans (Fin.lt_def.mp hij) hj_lt
            omega
          | inr hj_eq => simp only [hj_eq]
        left
        have h_eq : Slice.shift i j hij S₁ = S₀ := by
          apply Subtype.ext
          have h_shift_val : (Slice.shift i j hij S₁).val = insert i (S₁.val.erase j) := by
            unfold Slice.shift
            rw [dite_eq_left h_appl]
          rw [h_shift_val]
          ext x
          simp only [S₀, S₀_set, S₁, S₁_set, S₁_base, r_elem, Finset.mem_insert,
            Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_singleton]
          constructor
          · intro hx
            rcases hx with rfl | ⟨hx_ne_j, hx_in⟩
            · omega
            · rcases hx_in with hlt | hx_eq_r
              · omega
              · exfalso
                have hx_val : x.val = r := by rw [hx_eq_r]
                have : x = j := Fin.ext (by omega)
                exact hx_ne_j this
          · intro hx_lt_r
            by_cases hx_eq_i : x = i
            · left; exact hx_eq_i
            · right
              refine ⟨?_, Or.inl ?_⟩
              · intro heq; rw [heq] at hx_lt_r; omega
              · omega
        exact h_eq
      · -- The shift is not applicable, so it fixes `S₁`
        right
        exact Slice.shift_of_not_applicable h_appl

  use U₀, U₁, U₂


  -- `U₀` has all thresholds 0.
  have h_sumT₀ : sumT hr U₀ = 0 := sumT_zero_when_empty hr U₀ rfl
  have h_sumT_sq₀ : sumT_sq hr U₀ = 0 := sumT_sq_zero_when_empty hr U₀ rfl




  simp only [h_sumT₀, h_sumT_sq₀, sub_zero]

  intro h_det_zero





  have hr_pos : 0 < r := by omega

  -- The fiber `F₀ = {0, …, r-2}`
  let F₀_set : Finset (Fin n) := Finset.univ.filter (fun i => i.val < r - 1)
  have hF₀_card : F₀_set.card = r - 1 := by
    change (Finset.univ.filter (fun i : Fin n => i.val < r - 1)).card = r - 1
    rw [← Fintype.card_subtype]
    have h_le : r - 1 ≤ n := Nat.le_of_lt (by omega : r - 1 < n)
    convert Fintype.card_fin_lt_of_le h_le using 1
  let F₀ : Slice n (r - 1) := ⟨F₀_set, hF₀_card⟩

  -- `T_{U₁}(F₀) = 1`: the only extension of `F₀` into `U₁` adds `r - 1`
  have hT_U₁_F₀ : fiberCount hr_pos U₁ F₀ = 1 := by
    classical
    unfold fiberCount
    have hr1_lt_n : r - 1 < n := Nat.lt_of_le_of_lt (Nat.sub_le r 1) (by omega : r < n)
    let r1 : Fin n := ⟨r - 1, hr1_lt_n⟩
    have hr1_notin_F₀ : r1 ∉ F₀.1 := by
      simp only [F₀, F₀_set, Finset.mem_filter, Finset.mem_univ, true_and, r1]
      omega
    have h_fib_eq_S₀ : fiberMember hr_pos F₀ r1 hr1_notin_F₀ = S₀ := by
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
        fiberMember hr_pos F₀ x hx_notin = S₀ → x = r1 := by
      intro x hx_notin hfib_eq
      have hx_val : x.val = r - 1 := by
        have hval_eq : (fiberMember hr_pos F₀ x hx_notin).val = S₀.val := congrArg Subtype.val hfib_eq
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
        fiberMember hr_pos F₀ x.1 (fiberChoices_witness F₀ x) ∈ U₁) =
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

  -- `T_{U₂}(F₀) = 2`: exactly `r - 1` and `r` extend `F₀` into `U₂`
  have hT_U₂_F₀ : fiberCount hr_pos U₂ F₀ = 2 := by
    classical
    unfold fiberCount
    have hr1_lt_n : r - 1 < n := Nat.lt_of_le_of_lt (Nat.sub_le r 1) (by omega : r < n)
    let r1 : Fin n := ⟨r - 1, hr1_lt_n⟩
    let r_fin : Fin n := r_elem
    have hr1_notin_F₀ : r1 ∉ F₀.1 := by
      simp only [F₀, F₀_set, Finset.mem_filter, Finset.mem_univ, true_and, r1]
      omega
    have hr_fin_notin_F₀ : r_fin ∉ F₀.1 := by
      simp only [F₀, F₀_set, Finset.mem_filter, Finset.mem_univ, true_and, r_fin, r_elem]
      omega
    have h_fib_r1_eq_S₀ : fiberMember hr_pos F₀ r1 hr1_notin_F₀ = S₀ := by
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
    have h_fib_r_eq_S₁ : fiberMember hr_pos F₀ r_fin hr_fin_notin_F₀ = S₁ := by
      apply Subtype.ext
      simp only [fiberMember, S₁, S₁_set, S₁_base, F₀, F₀_set, r_fin, r_elem]
      ext i
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
                 Finset.mem_union, Finset.mem_singleton]
      constructor
      · intro h
        cases h with
        | inl h =>
          right
          have hi_val : i.val = r := by rw [h]
          ext; exact hi_val
        | inr h => left; omega
      · intro h
        cases h with
        | inl h => right; omega
        | inr h => left; rw [h]
    have h_characterize : ∀ x : Fin n, (hx_notin : x ∉ F₀.1) →
        fiberMember hr_pos F₀ x hx_notin ∈ U₂ → x = r1 ∨ x = r_fin := by
      intro x hx_notin hfib_in_U₂
      simp only [U₂, Finset.mem_insert, Finset.mem_singleton] at hfib_in_U₂
      cases hfib_in_U₂ with
      | inl hfib_eq_S₀ =>
        left
        have hval_eq : (fiberMember hr_pos F₀ x hx_notin).val = S₀.val := congrArg Subtype.val hfib_eq_S₀
        simp only [fiberMember, S₀, S₀_set, F₀, F₀_set] at hval_eq
        have hx_in_S₀ : x ∈ S₀_set := by
          have heq : insert x F₀_set = S₀_set := hval_eq
          rw [← heq]
          exact Finset.mem_insert_self x F₀_set
        simp only [S₀_set, Finset.mem_filter, Finset.mem_univ, true_and] at hx_in_S₀
        have hx_ge : x.val ≥ r - 1 := by
          simp only [F₀, F₀_set, Finset.mem_filter, Finset.mem_univ, true_and] at hx_notin
          omega
        have hx_val : x.val = r - 1 := by omega
        ext; simp [r1, hx_val]
      | inr hfib_eq_S₁ =>
        right
        have hval_eq : (fiberMember hr_pos F₀ x hx_notin).val = S₁.val := congrArg Subtype.val hfib_eq_S₁
        simp only [fiberMember, S₁, S₁_set, S₁_base, F₀, F₀_set, r_elem] at hval_eq
        have hx_in_S₁ : x ∈ S₁_set := by
          have heq : insert x F₀_set = S₁_set := hval_eq
          rw [← heq]
          exact Finset.mem_insert_self x F₀_set
        simp only [S₁_set, S₁_base, r_elem, Finset.mem_union, Finset.mem_filter,
                   Finset.mem_univ, true_and, Finset.mem_singleton] at hx_in_S₁
        have hx_ge : x.val ≥ r - 1 := by
          simp only [F₀, F₀_set, Finset.mem_filter, Finset.mem_univ, true_and] at hx_notin
          omega
        cases hx_in_S₁ with
        | inl hlt => omega
        | inr heq => exact heq
    have hr1_ne_r_fin : r1 ≠ r_fin := by
      intro heq
      have : (r1 : Fin n).val = (r_fin : Fin n).val := congrArg Fin.val heq
      simp only [r1, r_fin, r_elem] at this
      omega
    have h_filter_eq : ((fiberChoices F₀).attach.filter fun x =>
        fiberMember hr_pos F₀ x.1 (fiberChoices_witness F₀ x) ∈ U₂) =
        {⟨r1, mem_fiberChoices.mpr hr1_notin_F₀⟩, ⟨r_fin, mem_fiberChoices.mpr hr_fin_notin_F₀⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_insert,
                 Finset.mem_singleton]
      constructor
      · intro hfib_in_U₂
        have hx_notin : x ∉ F₀.1 := fiberChoices_witness F₀ ⟨x, hx⟩
        have h_or := h_characterize x hx_notin hfib_in_U₂
        cases h_or with
        | inl heq => left; ext; simp [heq]
        | inr heq => right; ext; simp [heq]
      · intro h_or
        cases h_or with
        | inl heq =>
          simp only [Subtype.mk.injEq] at heq
          subst heq
          simp only [U₂, Finset.mem_insert, Finset.mem_singleton]
          left
          convert h_fib_r1_eq_S₀
        | inr heq =>
          simp only [Subtype.mk.injEq] at heq
          subst heq
          simp only [U₂, Finset.mem_insert, Finset.mem_singleton]
          right
          convert h_fib_r_eq_S₁
    rw [h_filter_eq]
    rw [Finset.card_insert_of_notMem]
    · simp
    · simp only [Finset.mem_singleton]
      intro heq
      simp only [Subtype.mk.injEq] at heq
      exact hr1_ne_r_fin heq



  -- `sumT U₁ ≥ 1`, from `F₀`
  have h_sumT₁_pos : sumT hr U₁ ≥ 1 := by
    unfold sumT fiberT
    have h_nonneg : ∀ F : Slice n (r - 1), (0 : ℝ) ≤ (fiberCount hr_pos U₁ F : ℝ) :=
      fun F => Nat.cast_nonneg _
    have h_F₀_mem : F₀ ∈ Finset.univ := Finset.mem_univ F₀
    have h_single := Finset.single_le_sum (f := fun F => (fiberCount hr_pos U₁ F : ℝ))
        (fun F _ => h_nonneg F) h_F₀_mem
    calc (1 : ℝ) = (fiberCount hr_pos U₁ F₀ : ℝ) := by rw [hT_U₁_F₀]; norm_num
      _ ≤ ∑ F ∈ Finset.univ, (fiberCount hr_pos U₁ F : ℝ) := h_single

  -- Every threshold of `U₁` is at most 1: two extensions `F ∪ {x} = F ∪ {y} = S₀` force `x = y`
  have h_T_le_1 : ∀ F : Slice n (r - 1), fiberCount hr_pos U₁ F ≤ 1 := by
    intro F
    by_contra h_gt
    push Not at h_gt
    have hT_ge_2 : fiberCount hr_pos U₁ F ≥ 2 := h_gt
    unfold fiberCount at hT_ge_2
    have h_card_le_1 : ((fiberChoices F).attach.filter fun x =>
        fiberMember hr_pos F x.1 (mem_fiberChoices.1 x.2) ∈ U₁).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro ⟨x, hx⟩ hx_mem ⟨y, hy⟩ hy_mem
      simp only [Finset.mem_filter, U₁, Finset.mem_singleton] at hx_mem hy_mem
      have hxy : fiberMember hr_pos F x (mem_fiberChoices.1 hx) =
                 fiberMember hr_pos F y (mem_fiberChoices.1 hy) := by
        rw [hx_mem.2, hy_mem.2]
      simp only [fiberMember, Subtype.mk.injEq] at hxy
      have hx_notin : x ∉ F.1 := mem_fiberChoices.1 hx
      have hy_notin : y ∉ F.1 := mem_fiberChoices.1 hy
      have h_x_eq_y : x = y := by
        by_contra h_ne
        have hx_in : x ∈ insert y F.1 := by
          have : x ∈ insert x F.1 := Finset.mem_insert_self x F.1
          rw [hxy] at this
          exact this
        simp only [Finset.mem_insert] at hx_in
        cases hx_in with
        | inl heq => exact h_ne heq
        | inr hx_in_F => exact hx_notin hx_in_F
      exact Subtype.ext h_x_eq_y
    omega

  -- Hence `sumT_sq U₁ = sumT U₁`
  have h_sumT_sq₁_eq_sumT₁ : sumT_sq hr U₁ = sumT hr U₁ := by
    unfold sumT_sq sumT fiberT
    have h_sq_eq : ∀ F : Slice n (r - 1),
        (fiberCount hr_pos U₁ F : ℝ)^2 = (fiberCount hr_pos U₁ F : ℝ) := by
      intro F
      have hT := h_T_le_1 F
      interval_cases fiberCount hr_pos U₁ F <;> simp
    congr 1; ext F; exact h_sq_eq F

  -- `sumT_sq U₂ - sumT U₂ ≥ 2`: each `T² - T ≥ 0`, and `F₀` contributes `4 - 2`
  have h_diff_ge_2 : sumT_sq hr U₂ - sumT hr U₂ ≥ 2 := by
    unfold sumT sumT_sq
    have h_diff : ∀ F : Slice n (r - 1),
        (fiberCount hr_pos U₂ F : ℝ)^2 - (fiberCount hr_pos U₂ F : ℝ) ≥ 0 := by
      intro F
      let T := fiberCount hr_pos U₂ F
      have heq : (T : ℝ)^2 - (T : ℝ) = (T : ℝ) * ((T : ℝ) - 1) := by ring
      rw [heq]
      by_cases hT : T = 0
      · simp only [hT, Nat.cast_zero, zero_mul, le_refl]
      · have hT_pos : T ≥ 1 := Nat.one_le_iff_ne_zero.mpr hT
        apply mul_nonneg
        · exact Nat.cast_nonneg T
        · have hT_cast : (T : ℝ) ≥ 1 := by
            have : (1 : ℕ) ≤ T := hT_pos
            exact Nat.one_le_cast.mpr this
          linarith
    have h_single := Finset.single_le_sum
        (f := fun F => (fiberCount hr_pos U₂ F : ℝ)^2 - (fiberCount hr_pos U₂ F : ℝ))
        (fun F _ => h_diff F) (Finset.mem_univ F₀)
    calc (∑ F : Slice n (r - 1), (fiberCount hr_pos U₂ F : ℝ)^2) -
           ∑ F : Slice n (r - 1), (fiberCount hr_pos U₂ F : ℝ)
        = ∑ F : Slice n (r - 1), ((fiberCount hr_pos U₂ F : ℝ)^2 -
            (fiberCount hr_pos U₂ F : ℝ)) := by rw [← Finset.sum_sub_distrib]
      _ ≥ (fiberCount hr_pos U₂ F₀ : ℝ)^2 - (fiberCount hr_pos U₂ F₀ : ℝ) := h_single
      _ = (2 : ℝ)^2 - 2 := by rw [hT_U₂_F₀]; norm_num
      _ = 2 := by norm_num

  -- `0 = det = sumT U₁ · (sumT U₂ - sumT_sq U₂)` contradicts `sumT U₁ ≥ 1`
  rw [h_sumT_sq₁_eq_sumT₁] at h_det_zero
  have h_factor : sumT hr U₁ * (sumT hr U₂ - sumT_sq hr U₂) = 0 := by linarith
  have h_sumT₁_ne_zero : sumT hr U₁ ≠ 0 := by linarith
  have h_diff_eq_zero : sumT hr U₂ - sumT_sq hr U₂ = 0 := by
    by_contra h_ne
    have : sumT hr U₁ = 0 := by
      have := mul_eq_zero.mp h_factor
      cases this with
      | inl h => exact h
      | inr h => exact absurd h h_ne
    exact h_sumT₁_ne_zero this
  linarith


end
end Slice
