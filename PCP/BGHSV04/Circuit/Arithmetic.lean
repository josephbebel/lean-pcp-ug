import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace PCP.BGHSV04
set_option linter.unusedVariables false

/-!
# Arithmetic, cardinality and `Finset`-fold helpers

General-purpose arithmetic and cardinality lemmas used by the circuit files of this component,
and `Finset.all`, a `Bool`-valued fold-AND over a finset, with its API.  Nothing here refers to
circuits.
-/

/-- A natural number `t` together with a proof of `2 ≤ t`, used for witness set sizes.  Carrying the
bound with `t` avoids separate cases for `t = 0` and `t = 1`. -/
structure TwoOrMore where
  t : ℕ
  h₂ : 2 ≤ t

/-- The `TwoOrMore` value `t = 2`. -/
def two_or_more : TwoOrMore := ⟨2, by norm_num⟩

@[simp] lemma two_or_more_t : two_or_more.t = 2 := rfl

/-- The value `T.t` of a `TwoOrMore` is at least `2`. -/
lemma TwoOrMore.t_ge_two (T : TwoOrMore) : 2 ≤ T.t := T.h₂

/-- `two_or_more.t` is at least `2`. -/
lemma two_or_more_ge_two : 2 ≤ two_or_more.t := by simp [two_or_more_t]


/-- If two finsets have sizes at most `m - 1` with `1 ≤ m`, both have size less than `m`. -/
lemma card_lt_of_proj_bound {n : ℕ} {W Wl Wr : Finset (Fin n)} {m : ℕ}
    (hpos : 1 ≤ m) (hm_ge : 2 ≤ m)
    (hWl_card : Wl.card ≤ m - 1) (hWr_card : Wr.card ≤ m - 1)
    (hWl_ne : Wl.Nonempty) (hWr_ne : Wr.Nonempty)
    (hsum : Wl.card + Wr.card = m) :
    Wl.card < m ∧ Wr.card < m := by
  constructor
  · exact Nat.lt_of_le_of_lt hWl_card (Nat.sub_lt hpos (by norm_num))
  · exact Nat.lt_of_le_of_lt hWr_card (Nat.sub_lt hpos (by norm_num))

/-- A nonempty finset has positive cardinality -/
lemma card_pos_of_nonempty {α} [DecidableEq α]
    {s : Finset α} (h : s.Nonempty) : 0 < s.card := by
  exact Finset.Nonempty.card_pos h

/-- For positive k, we have 2 ≤ 2k -/
lemma two_le_two_mul_of_pos {k : ℕ} (hk : 1 ≤ k) : 2 ≤ 2 * k := by
  have : 2 * 1 ≤ 2 * k := Nat.mul_le_mul_left 2 hk
  simpa using this

/-- A nonempty finset has cardinality at least 1 -/
lemma pos_card_of_nonempty {α : Type*} [DecidableEq α] {s : Finset α} (h : s.Nonempty) :
    1 ≤ s.card := by
  exact Finset.card_pos.2 h

/-- If a nonempty set is a subset of t, then t has cardinality at least 1 -/
lemma pos_card_of_subset {α : Type*} [DecidableEq α] {s t : Finset α}
    (hs : s.Nonempty) (hsub : s ⊆ t) : 1 ≤ t.card := by
  exact le_trans (pos_card_of_nonempty hs) (Finset.card_le_card hsub)

-- Elementary bound `n + 1 ≤ 2ⁿ`.
lemma succ_le_two_pow (n : ℕ) : n + 1 ≤ (2 : ℕ) ^ n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      -- 2ⁿ ≤ 2ⁿ⁺¹
      have double : (2 : ℕ) ^ n ≤ (2 : ℕ) ^ n.succ := by
        rw [Nat.pow_succ]
        linarith
      -- n + 2 ≤ 2ⁿ⁺¹
      have step : n + 2 ≤ (2 : ℕ) ^ n.succ := by
        calc n + 2
          = (n + 1) + 1 := by ring
          _ ≤ (2 : ℕ) ^ n + 1 := Nat.add_le_add ih (le_refl _)
          _ ≤ (2 : ℕ) ^ n + (2 : ℕ) ^ n := by
            have : 1 ≤ (2 : ℕ) ^ n := by
              have : 0 < (2 : ℕ) ^ n := by simp
              linarith
            exact Nat.add_le_add (le_refl _) this
          _ = 2 * (2 : ℕ) ^ n := by ring
          _ = (2 : ℕ) ^ n.succ := by simp [Nat.pow_succ, mul_comm]
      exact step

-- `a^(b-1) + a^(b-1) ≤ a^b` for `a ≥ 2` and `b ≥ 1`.

lemma add_self_pow_le_pow_succ {a b : ℕ}
    (hbase : 2 ≤ a) (hb : 1 ≤ b) :
    a^(b-1) + a^(b-1) ≤ a^b := by
  rw [← two_mul]
  have h_eq : a^b = a^(b-1) * a := by
    simp only [← Nat.pow_succ]
    congr 1
    omega
  rw [h_eq, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ hbase

/--  For `k ≥ 1` and `t ≥ 2` we have  `k ≤ (2*k)^(t-1)`. -/
lemma hk_le_exp {k t : ℕ} (hk : 1 ≤ k) (ht₂ : 2 ≤ t) :
    k ≤ (2 * k) ^ (t - 1) := by
  have ht_pos : 1 ≤ t - 1 := by
    omega
  have h_base : k ≤ 2 * k := by
    calc k
      = 1 * k := by ring
      _ ≤ 2 * k := Nat.mul_le_mul_right k (by norm_num)
  -- `k ≤ 2k ≤ (2k)^(t-1)`, since `t - 1 ≥ 1`.
  calc k
    ≤ 2 * k := h_base
    _ ≤ (2 * k) ^ (t - 1) := by
      if h : t - 1 = 1 then
        simp [h]
      else
        have h_ge_two : 2 ≤ t - 1 := by
          by_contra h_not
          push Not at h_not
          interval_cases (t - 1); simp_all
        have h_square : 2 * k ≤ (2 * k) ^ 2 := by
          rw [pow_two]
          exact Nat.le_mul_self (2 * k)
        calc 2 * k
          ≤ (2 * k) ^ 2 := h_square
          _ ≤ (2 * k) ^ (t - 1) := by
            apply Nat.pow_le_pow_right
            · linarith [hk]
            · exact h_ge_two

/-- If `k ≥ 1` and `a, b ≥ 1`, then `(2*k)^(a-1) + (2*k)^(b-1) ≤ (2*k)^(a+b-1)`. -/
lemma exp_sum_le_pow
    {k a b : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (2 * k) ^ (a - 1) + (2 * k) ^ (b - 1) ≤ (2 * k) ^ (a + b - 1) := by
  wlog hle : a ≤ b
  · have hle' : b ≤ a := le_of_not_ge hle
    have hsymm := this hk hb ha hle'
    simpa [add_comm, add_left_comm, add_assoc] using hsymm
  -- Case `a ≤ b`.
  -- Step 1: `(2k)^(a-1) ≤ (2k)^(b-1)`.
  have hpow : (2*k)^(a-1) ≤ (2*k)^(b-1) :=
    Nat.pow_le_pow_right (by linarith [hk])
                         (Nat.sub_le_sub_right hle 1)
  -- Step 2: `(2k)^(b-1) + (2k)^(b-1) ≤ (2k)^b`.
  have hbase : 2 ≤ 2*k := two_le_two_mul_of_pos hk
  have hdouble : (2*k)^(b-1) + (2*k)^(b-1) ≤ (2*k)^b :=
    add_self_pow_le_pow_succ (two_le_two_mul_of_pos hk) hb
  -- Step 3: hence `(2k)^(a-1) + (2k)^(b-1) ≤ (2k)^b`.
  have : (2*k)^(a-1) + (2*k)^(b-1)
        ≤ (2*k)^(b-1) + (2*k)^(b-1) :=
    Nat.add_le_add hpow (le_refl _)
  have := this.trans hdouble
  -- Step 4: `(2k)^b ≤ (2k)^(a+b-1)`.
  have htail : (2*k)^b ≤ (2*k)^(a+b-1) := by
    apply Nat.pow_le_pow_right
    · linarith [hk]
    · omega
  exact this.trans htail

-- Cardinality of a disjoint union whose parts have exponential bounds.
lemma union_card_exp_bound {α : Type*} [DecidableEq α] {k a b : ℕ} {s t : Finset α}
    (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hDisj : Disjoint s t) (hs : s.card ≤ (2 * k) ^ (a - 1)) (ht : t.card ≤ (2 * k) ^ (b - 1)) :
    (s ∪ t).card ≤ (2 * k) ^ (a + b - 1) := by
  calc (s ∪ t).card
    = s.card + t.card := Finset.card_union_of_disjoint hDisj
    _ ≤ (2 * k) ^ (a - 1) + (2 * k) ^ (b - 1) := Nat.add_le_add hs ht
    _ ≤ (2 * k) ^ (a + b - 1) := exp_sum_le_pow hk ha hb

-- `a ≤ b * c` implies `a / b ≤ c`, including the case `b = 0`.
lemma nat_div_le_of_le_mul' {a b c : ℕ} (h : a ≤ b * c) : a / b ≤ c := by
  by_cases hb : b = 0
  · simp [hb]
  · exact Nat.div_le_of_le_mul h

/-- Bijection between ordered pairs (i,j) with i < j and 2-element subsets -/
lemma ordered_pairs_eq_powersetCard_two (v : ℕ) :
    Fintype.card {p : Fin v × Fin v | p.1 < p.2} = ((Finset.univ : Finset (Fin v)).powersetCard 2).card := by
  -- There's a bijection between ordered pairs (i,j) with i < j and 2-element sets {i,j}
  let f : {p : Fin v × Fin v | p.1 < p.2} → (Finset.univ : Finset (Fin v)).powersetCard 2 :=
    fun p => ⟨{p.val.1, p.val.2}, by
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact Finset.card_pair (ne_of_lt p.property)⟩

  have f_inj : Function.Injective f := by
    intro ⟨⟨i₁, j₁⟩, h₁⟩ ⟨⟨i₂, j₂⟩, h₂⟩ heq
    simp only [f, Subtype.mk_eq_mk] at heq
    -- `{i₁, j₁} = {i₂, j₂}` with `i₁ < j₁` and `i₂ < j₂` forces `i₁ = i₂` and `j₁ = j₂`.
    have : i₁ = i₂ ∧ j₁ = j₂ := by
      have mem_iff : ∀ x, x ∈ ({i₁, j₁} : Finset (Fin v)) ↔ x ∈ ({i₂, j₂} : Finset (Fin v)) := by
        intro x; rw [heq]
      have i₁_mem : i₁ ∈ ({i₂, j₂} : Finset (Fin v)) := mem_iff i₁ |>.mp (by simp)
      have j₁_mem : j₁ ∈ ({i₂, j₂} : Finset (Fin v)) := mem_iff j₁ |>.mp (by simp)
      simp at i₁_mem j₁_mem
      cases i₁_mem with
      | inl h =>
        cases j₁_mem with
        | inl h' =>
          -- i₁ = i₂ and j₁ = i₂, so i₁ = j₁, contradicting i₁ < j₁
          exfalso; exact ne_of_lt h₁ (h.trans h'.symm)
        | inr h' => exact ⟨h, h'⟩
      | inr h =>
        cases j₁_mem with
        | inl h' =>
          -- i₁ = j₂ and j₁ = i₂, but this means i₁ < j₁ = i₂ < j₂ = i₁
          exfalso
          have : i₁ < i₁ := calc
            i₁ < j₁ := h₁
            _ = i₂ := h'
            _ < j₂ := h₂
            _ = i₁ := h.symm
          exact lt_irrefl i₁ this
        | inr h' =>
          -- i₁ = j₂ and j₁ = j₂, so i₁ = j₁, contradiction
          exfalso; exact ne_of_lt h₁ (h.trans h'.symm)
    simp only [this]

  have f_surj : Function.Surjective f := by
    intro ⟨s, hs⟩
    simp only [Finset.mem_powersetCard] at hs
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hs.2
    by_cases h : i < j
    · use ⟨(i, j), h⟩
    · have : j < i := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hij)
      use ⟨(j, i), this⟩
      simp only [f, Subtype.mk_eq_mk]
      exact Finset.pair_comm _ _

  have : Fintype.card {p : Fin v × Fin v | p.1 < p.2} = Fintype.card ((Finset.univ : Finset (Fin v)).powersetCard 2) :=
    Fintype.card_of_bijective ⟨f_inj, f_surj⟩
  simp only [Fintype.card_coe] at this
  exact this

/-- The total number of 2-element subsets equals v choose 2 -/
lemma powersetCard_two_eq_choose (v : ℕ) :
    ((Finset.univ : Finset (Fin v)).powersetCard 2).card = v.choose 2 := by
  simp [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- `v.choose 2 = v * (v - 1) / 2`. -/
lemma choose_two_eq (v : ℕ) : v.choose 2 = v * (v - 1) / 2 := by
  rw [Nat.choose_two_right]

/-- v * (v - 1) is always even -/
lemma mul_pred_even (v : ℕ) : 2 ∣ v * (v - 1) := by
  -- Either v is even or v-1 is even
  cases' Nat.even_or_odd v with hv_even hv_odd
  · -- v is even
    obtain ⟨k, hk⟩ := hv_even
    use k * (v - 1)
    rw [hk]; ring
  · -- v is odd, so v-1 is even
    have hv_sub_even: Even (v - 1) := by
      cases' hv_odd with k hk
      use k
      rw [hk]
      omega
    obtain ⟨k, hk⟩ := hv_sub_even
    use v * k
    rw [hk]; ring

/-- Powerset of size k has the right cardinality -/
lemma powersetCard_card {α : Type*} {s : Finset α} {k : ℕ} {t : Finset α}
    (ht : t ∈ Finset.powersetCard k s) : t.card = k := by
  exact (Finset.mem_powersetCard.mp ht).2

/-- Elements of powersetCard are subsets -/
lemma powersetCard_subset {α : Type*} {s : Finset α} {k : ℕ} {t : Finset α}
    (ht : t ∈ Finset.powersetCard k s) : t ⊆ s := by
  exact (Finset.mem_powersetCard.mp ht).1

/-- Extract two distinct elements from a 2-element set -/
lemma extract_pair_from_card_two {α : Type*} [DecidableEq α] {W : Finset α} (h : W.card = 2) :
    ∃ a b, a ≠ b ∧ W = {a, b} :=
  Finset.card_eq_two.mp h

/-- Extract three distinct elements from a 3-element set -/
lemma three_distinct_of_card_eq_three {α : Type*} [DecidableEq α] {B : Finset α} (h : B.card = 3) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∈ B ∧ b ∈ B ∧ c ∈ B := by
  obtain ⟨a, b, c, hab, hac, hbc, hB_eq⟩ := Finset.card_eq_three.mp h
  use a, b, c
  subst hB_eq
  simp [hab, hac, hbc]

/-! ### Finset-fold Boolean conjunction

`Finset.all` (a `Bool`-valued fold-AND over a finset) and its API, used to define a global function
as the conjunction of a per-block predicate.
-/

/-- Boolean conjunction over a finset -/
def _root_.Finset.all {α : Type*} (s : Finset α) (f : α → Bool) : Bool :=
  s.fold (· && ·) true f

/-- Finset.all is true iff all elements satisfy the predicate -/
lemma _root_.Finset.all_eq_true_iff_forall {α : Type*} [DecidableEq α] (s : Finset α) (f : α → Bool) :
    s.all f = true ↔ ∀ x ∈ s, f x = true := by
  induction s using Finset.induction with
  | empty => simp [Finset.all, Finset.fold_empty]
  | insert a s ha ih =>
    rw [Finset.all, Finset.fold_insert ha]
    simp only [Bool.and_eq_true]
    constructor
    · intro ⟨hfa, hs_fold⟩ x hx
      cases Finset.mem_insert.mp hx with
      | inl heq =>
        -- x = a
        rw [heq]; exact hfa
      | inr hxs =>
        -- `x ∈ s`: induction hypothesis
        have : s.all f = true := by simp [Finset.all]; exact hs_fold
        rw [ih] at this
        exact this x hxs
    · intro h
      constructor
      · -- f a = true
        exact h a (Finset.mem_insert_self a s)
      · have hs_all : s.all f = true := by
          rw [ih]
          intro x hxs
          exact h x (Finset.mem_insert_of_mem hxs)
        simp [Finset.all] at hs_all
        exact hs_all

/-- If two functions agree on all elements of a finset, then Finset.all gives the same result -/
lemma _root_.Finset.all_congr {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → Bool)
    (h : ∀ x ∈ s, f x = g x) : s.all f = s.all g := by
  induction s using Finset.induction with
  | empty => simp [Finset.all]
  | insert a s ha ih =>
    have ha_eq : f a = g a := h a (Finset.mem_insert_self a s)
    have hs_eq : ∀ x ∈ s, f x = g x := fun x hx => h x (Finset.mem_insert_of_mem hx)
    rw [Finset.all, Finset.all, Finset.fold_insert ha, Finset.fold_insert ha, ha_eq]
    congr 1
    exact ih hs_eq

/-- `Finset.all` over a disjoint union where `f` is true on one part equals `Finset.all` over the
other part. -/
lemma _root_.Finset.all_union_true {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α) (f : α → Bool)
    (h_disj : s₁ ∩ s₂ = ∅)
    (h_true : ∀ x ∈ s₂, f x = true) :
    Finset.all (s₁ ∪ s₂) f = Finset.all s₁ f := by
  by_cases h : ∀ x ∈ s₁, f x = true
  · -- Case `f` is true on all of `s₁`: both sides are `true`.
    have h_union : (s₁ ∪ s₂).all f = true := by
      rw [Finset.all_eq_true_iff_forall]
      intro x hx
      cases' Finset.mem_union.mp hx with h_in_s₁ h_in_s₂
      · exact h x h_in_s₁
      · exact h_true x h_in_s₂
    have h_s₁ : s₁.all f = true := by
      rw [Finset.all_eq_true_iff_forall]
      exact h
    rw [h_union, h_s₁]
  · -- Case `f x = false` for some `x ∈ s₁`: both sides are `false`.
    push Not at h
    obtain ⟨x, hx_mem, hx_false⟩ := h
    have h_union : (s₁ ∪ s₂).all f = false := by
      by_contra h_not_false
      have h_eq : (s₁ ∪ s₂).all f = true := by
        cases' heq : (s₁ ∪ s₂).all f
        · contradiction
        · rfl
      rw [Finset.all_eq_true_iff_forall] at h_eq
      have : f x = true := h_eq x (Finset.mem_union_left s₂ hx_mem)
      exact hx_false this
    have h_s₁ : s₁.all f = false := by
      by_contra h_not_false
      have h_eq : s₁.all f = true := by
        cases' heq : s₁.all f
        · contradiction
        · rfl
      rw [Finset.all_eq_true_iff_forall] at h_eq
      have : f x = true := h_eq x hx_mem
      exact hx_false this
    rw [h_union, h_s₁]

/-- Cardinality of a doubleton set -/
lemma _root_.Finset.card_doubleton {α : Type*} [DecidableEq α] {a b : α} (h : a ≠ b) :
    ({a, b} : Finset α).card = 2 := by
  rw [Finset.card_pair h]
end PCP.BGHSV04

