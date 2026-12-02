import Mathlib.Analysis.RCLike.Basic

/-!
# Finite uniform averages

The uniform average `avg f = (∑ x, f x) / |α|` over a finite type and its restriction `avgOn` to a
finite set, which serve as the expectation operator for finite probability spaces throughout the
library, with basic positivity, indicator and decomposition lemmas.  The file also collects some
elementary `Finset` counting facts (insertion/erasure injectivity, the `r`-subsets through a
point) used alongside averages in slice arguments.
-/

noncomputable section

open scoped BigOperators

namespace Probability

/-- Uniform average of a real-valued function over a finite type: `(∑ x, f x) / |α|`, the
expectation of `f` under the uniform distribution on `α`. It is `0` when `α` is empty. -/
def avg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ := by
  classical
  exact (Finset.univ.sum f) / (Fintype.card α : ℝ)

/-- Uniform average of a real-valued function over a finite subset.

Defined as `(∑ x ∈ s, f x) / |s|` when `s` is nonempty, and `0` when `s = ∅`. -/
def avgOn {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) : ℝ := by
  classical
  exact if h : s.card = 0 then 0 else (s.sum f) / (s.card : ℝ)

/-- Notation `E[f]` for the uniform average `avg f`. -/
notation "E[" f "]" => avg f

/-- The average over `Fin m` equals the sum divided by `m`. -/
@[simp]
lemma avg_fin_eq_sum_div {m : ℕ} (g : Fin m → ℝ) :
  avg g = (∑ i : Fin m, g i) / (m : ℝ) := by
  classical
  simp [avg, Fintype.card_fin]

/-- The average of a pointwise nonnegative function is nonnegative. -/
lemma avg_nonneg {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
  0 ≤ avg f := by
  classical
  unfold avg
  apply div_nonneg
  · exact Finset.sum_nonneg (fun x _ => hf x)
  · exact Nat.cast_nonneg _

/-- Pointwise equality implies equality of finite averages. -/
lemma avg_eq_of_const {α : Type*} [Fintype α] {f g : α → ℝ}
    (hfg : ∀ a, f a = g a) :
    avg f = avg g := by
  simp [avg, hfg]

/-- The average of a predicate indicator equals the fraction of elements satisfying the predicate.

For a predicate `P` on a finite type `α`, the average of the `{0,1}`-indicator
`x ↦ if P x then 1 else 0` equals `|{x : P x}| / |α|`. -/
lemma avg_dite_indicator {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] :
  avg (fun x : α => if P x then (1 : ℝ) else 0)
  = (Finset.card ((Finset.univ : Finset α).filter P) : ℝ) / (Fintype.card α : ℝ) := by
  classical
  have h' : (∑ x ∈ (Finset.univ : Finset α), (if P x then (1 : ℝ) else 0))
        = ∑ x ∈ (Finset.univ.filter P), (1 : ℝ) := by simp
  simp [Probability.avg, h']

/-- The average of a finite-set indicator equals the density of the set.

For `s : Finset α`, we have `avg (1_s) = |s| / |α|`. -/
lemma avg_indicator_finset {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) :
  avg (fun x : α => if x ∈ s then (1 : ℝ) else 0)
  = (s.card : ℝ) / (Fintype.card α : ℝ) := by
  classical
  have h := avg_dite_indicator (α := α) (P := fun x : α => x ∈ s)
  have : (Finset.univ.filter (fun x : α => x ∈ s)) = s := by
    ext x; by_cases hx : x ∈ s <;> simp [hx]
  simpa [this] using h

/-- Insertion is injective when the inserted element is fresh.

If `insert x A = insert x B` where `x ∉ A` and `x ∉ B`, then `A = B`. -/
lemma finset_insert_inj {α : Type*} [DecidableEq α] {A B : Finset α} {x : α}
    (hA : x ∉ A) (hB : x ∉ B) (h_eq : insert x A = insert x B) : A = B := by
  ext a
  constructor
  · intro ha_in_A
    have : a ∈ insert x A := Finset.mem_insert_of_mem ha_in_A
    rw [h_eq] at this
    cases Finset.mem_insert.mp this with
    | inl h_a_eq_x => exact (hA (h_a_eq_x.symm ▸ ha_in_A)).elim
    | inr h_a_in_B => exact h_a_in_B
  · intro ha_in_B
    have : a ∈ insert x B := Finset.mem_insert_of_mem ha_in_B
    rw [← h_eq] at this
    cases Finset.mem_insert.mp this with
    | inl h_a_eq_x => exact (hB (h_a_eq_x.symm ▸ ha_in_B)).elim
    | inr h_a_in_A => exact h_a_in_A

/-- The `r`-subsets of `s` containing `x` biject with the `(r-1)`-subsets of `s.erase x`.

The bijection is given by `A ↦ A.erase x` with inverse `B ↦ insert x B`. -/
lemma card_filter_mem_powersetCard {α : Type*} [DecidableEq α]
    {s : Finset α} {r : ℕ} (x : α) (hx : x ∈ s) (hr : r > 0) :
    (Finset.filter (fun A => x ∈ A) (Finset.powersetCard r s)).card =
    (Finset.powersetCard (r - 1) (s.erase x)).card := by
  apply Finset.card_bij (fun A hA => A.erase x)
  · -- Forward: A ∈ filter (x ∈ ·) implies A.erase x ∈ powersetCard (r-1) (s.erase x)
    intro A hA
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hA ⊢
    have xmem : x ∈ A := hA.2
    constructor
    · intro y hy
      simp only [Finset.mem_erase] at hy ⊢
      exact ⟨hy.1, hA.1.1 hy.2⟩
    · rw [Finset.card_erase_of_mem xmem, hA.1.2]
  · -- Injectivity: erase is injective on sets containing x
    intro A₁ hA₁ A₂ hA₂ heq
    simp only [Finset.mem_filter] at hA₁ hA₂
    have xmemA₁ : x ∈ A₁ := hA₁.2
    have xmemA₂ : x ∈ A₂ := hA₂.2
    rw [← Finset.insert_erase xmemA₁, ← Finset.insert_erase xmemA₂, heq]
  · -- Surjectivity: every (r-1)-subset B arises as (insert x B).erase x
    intro B hB
    simp only [Finset.mem_powersetCard] at hB
    have xnotB : x ∉ B := by
      intro hx_in_B
      have := hB.1 hx_in_B
      simp only [Finset.mem_erase] at this
      exact absurd rfl this.1
    use insert x B
    constructor
    · exact Finset.erase_insert xnotB
    · simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · constructor
        · intro y hy
          rw [Finset.mem_insert] at hy
          rcases hy with rfl | hy
          · exact hx
          · have := hB.1 hy
            simp only [Finset.mem_erase] at this
            exact this.2
        · rw [Finset.card_insert_of_notMem xnotB, hB.2]; omega
      · exact Finset.mem_insert_self x B

/-- Indicator identity: `[p ∧ q] + [p ∨ q] = [p] + [q]`.

The sum of the `{0,1}`-indicators for conjunction and disjunction equals the sum
of the individual indicators. Used in compression proofs for fiber membership counting. -/
lemma bool_indicator_and_or_eq (p q : Prop) [Decidable p] [Decidable q] :
    (if p ∧ q then (1 : ℕ) else 0) + (if p ∨ q then 1 else 0) =
    (if p then 1 else 0) + (if q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- Swapping distinct elements preserves cardinality.

Inserting `a` and erasing `b` from `s` preserves `|s|` when `a ∉ s`, `b ∈ s`, and `a ≠ b`. -/
lemma card_insert_erase {α : Type*} [DecidableEq α] (s : Finset α) (a b : α)
    (ha : a ∉ s) (hb : b ∈ s) (hab : a ≠ b) :
    (insert a (s.erase b)).card = s.card := by
  have ha_erase : a ∉ s.erase b := by simp [Finset.mem_erase, ha, hab]
  rw [Finset.card_insert_of_notMem ha_erase, Finset.card_erase_add_one hb]

/-- Erase is injective on sets containing the erased element.

If `s.erase a = t.erase a` where `a ∈ s` and `a ∈ t`, then `s = t`. -/
lemma Finset.eq_of_erase_eq_erase {α : Type*} [DecidableEq α] {s t : Finset α} {a : α}
    (ha : a ∈ s) (hb : a ∈ t) (h : s.erase a = t.erase a) : s = t := by
  rw [← Finset.insert_erase ha, ← Finset.insert_erase hb, h]

/-- A pointwise lower bound implies a lower bound on the average.

If `a ≤ f x` for all `x ∈ s`, then `a ≤ avgOn s f`. -/
lemma avgOn_ge_of_forall_ge {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) (a : ℝ)
    (h : ∀ x ∈ s, a ≤ f x) : a ≤ avgOn s f := by
  classical
  unfold avgOn
  have hcard_ne : s.card ≠ 0 := Finset.card_ne_zero.mpr hs
  simp only [hcard_ne, ↓reduceDIte]
  have hcard_pos : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have h_sum_lb : a * s.card ≤ s.sum f := by
    calc a * s.card = s.sum (fun _ => a) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ s.sum f := Finset.sum_le_sum (fun x hx => h x hx)
  -- Equivalence: a ≤ (sum f) / card iff a * card ≤ sum f (when card > 0)
  have h_eq : a ≤ s.sum f / ↑s.card ↔ a * ↑s.card ≤ s.sum f := by
    constructor
    · intro ha
      calc a * ↑s.card ≤ (s.sum f / ↑s.card) * ↑s.card := by nlinarith
        _ = s.sum f := by field_simp
    · intro ha
      have h1 : a * ↑s.card / ↑s.card ≤ s.sum f / ↑s.card := by
        apply div_le_div_of_nonneg_right ha (le_of_lt hcard_pos)
      have h2 : a * ↑s.card / ↑s.card = a := by field_simp
      rw [h2] at h1
      exact h1
  exact h_eq.mpr h_sum_lb

/-- The average of a pointwise nonnegative function is nonnegative. -/
lemma avgOn_nonneg_of_nonneg {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ avgOn s f := by
  classical
  unfold avgOn
  by_cases hs : s.card = 0
  · simp [hs]
  · simp only [hs, ↓reduceDIte]
    apply div_nonneg
    · exact Finset.sum_nonneg hf
    · exact Nat.cast_nonneg _

/-- The average over a set decomposes as a weighted sum over a predicate partition.

For a predicate `p` and its complement, we have:
```
avgOn s f = (|s.filter p| / |s|) * avgOn (s.filter p) f
          + (|s.filter (¬ p ·)| / |s|) * avgOn (s.filter (¬ p ·)) f
```
This is the law of total expectation for finite probability. -/
lemma avgOn_filter_add_compl {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] (f : α → ℝ) :
    avgOn s f = ((s.filter p).card : ℝ) / s.card * avgOn (s.filter p) f +
                ((s.filter (¬ p ·)).card : ℝ) / s.card * avgOn (s.filter (¬ p ·)) f := by
  classical
  unfold avgOn
  by_cases hs : s.card = 0
  · simp [hs]
  · simp only [hs, ↓reduceDIte]
    have h_disjoint : Disjoint (s.filter p) (s.filter (¬ p ·)) := by
      simp [Finset.disjoint_filter]
    have h_sum : s.sum f = (s.filter p).sum f + (s.filter (¬ p ·)).sum f := by
      have h_union : s = (s.filter p) ∪ (s.filter (¬ p ·)) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hx; by_cases hp : p x <;> [left; right] <;> exact ⟨hx, by assumption⟩
        · intro hx; rcases hx with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx
      conv_lhs => rw [h_union]
      exact Finset.sum_union h_disjoint
    have h_card : (s.card : ℝ) = (s.filter p).card + (s.filter (¬ p ·)).card := by
      have h_union : s = (s.filter p) ∪ (s.filter (¬ p ·)) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hx; by_cases hp : p x <;> [left; right] <;> exact ⟨hx, by assumption⟩
        · intro hx; rcases hx with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx
      have h_card_eq : s.card = (s.filter p).card + (s.filter (¬ p ·)).card := by
        conv_lhs => rw [h_union]
        exact Finset.card_union_of_disjoint h_disjoint
      simp [h_card_eq]
    -- Case analysis on which parts of the partition are nonempty
    by_cases hp_empty : (s.filter p).card = 0
    · simp only [hp_empty, Nat.cast_zero, zero_div, zero_mul, zero_add]
      have h_compl_eq : s.filter (¬ p ·) = s := by
        have hp_empty' := Finset.card_eq_zero.mp hp_empty
        ext x; simp only [Finset.mem_filter]
        constructor
        · intro ⟨hx, _⟩; exact hx
        · intro hx
          have : x ∉ s.filter p := by rw [hp_empty']; exact Finset.notMem_empty x
          simp only [Finset.mem_filter, not_and] at this
          exact ⟨hx, this hx⟩
      rw [h_compl_eq]
      simp [hs]
    · by_cases hc_empty : (s.filter (¬ p ·)).card = 0
      · simp only [hc_empty, Nat.cast_zero, zero_div, zero_mul, add_zero]
        have h_p_eq : s.filter p = s := by
          have hc_empty' := Finset.card_eq_zero.mp hc_empty
          ext x; simp only [Finset.mem_filter]
          constructor
          · intro ⟨hx, _⟩; exact hx
          · intro hx
            have : x ∉ s.filter (¬ p ·) := by rw [hc_empty']; exact Finset.notMem_empty x
            simp only [Finset.mem_filter, not_and, not_not] at this
            exact ⟨hx, this hx⟩
        rw [h_p_eq]
        simp [hs]
      · -- Both parts nonempty: algebraic manipulation
        simp only [hp_empty, hc_empty, ↓reduceDIte]
        have hs_pos : (0 : ℝ) < s.card := by exact_mod_cast Nat.pos_of_ne_zero hs
        have hp_pos : (0 : ℝ) < (s.filter p).card := by exact_mod_cast Nat.pos_of_ne_zero hp_empty
        have hc_pos : (0 : ℝ) < (s.filter (¬ p ·)).card := by exact_mod_cast Nat.pos_of_ne_zero hc_empty
        field_simp
        linarith [h_sum, h_card]

/-- Binomial identity: `n * C(n-1, r-1) = C(n, r) * r` for `0 < n` and `0 < r`.

It is `Nat.add_one_mul_choose_eq (n-1) (r-1)` after cancelling the shifts. -/
lemma choose_mul_eq_of_pos (hn : 0 < n) (hr : 0 < r) :
    n * Nat.choose (n - 1) (r - 1) = Nat.choose n r * r := by
  have h := Nat.add_one_mul_choose_eq (n - 1) (r - 1)
  have hn_sub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hr_sub : r - 1 + 1 = r := Nat.sub_add_cancel hr
  rw [hn_sub, hr_sub] at h
  exact h

end Probability
