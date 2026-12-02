import Slice.Fourier.Monomial.Indicator
import Slice.Profile.Identity
open Finset
/-!
# Coordinate and finite-set identities for slice Fourier analysis

Centered coordinate indicators take the values `1 - k/m` and `-k/m` according to
membership. The lemmas record these evaluations and their signs, indicator monomial
evaluations, and cardinality, product, and sum identities for finite subsets.
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m k : ℕ} [DecidableEq (Fin n)]

/-! ## Casts of natural numbers to `ℝ` -/

omit [DecidableEq (Fin n)] in
lemma natCast_pos {a : ℕ} (ha : 0 < a) : (0 : ℝ) < a :=
  Nat.cast_pos.mpr ha

omit [DecidableEq (Fin n)] in
lemma natCast_ne_zero {a : ℕ} (ha : a ≠ 0) : (a : ℝ) ≠ 0 :=
  (Nat.cast_ne_zero).2 ha

omit [DecidableEq (Fin n)] in
lemma natCast_ne_zero_of_pos {a : ℕ} (ha : 0 < a) : (a : ℝ) ≠ 0 :=
  natCast_ne_zero (a := a) (Nat.ne_of_gt ha)

omit [DecidableEq (Fin n)] in
lemma natCast_sub_pos_of_lt {a b : ℕ} (hab : a < b) : (0 : ℝ) < (b - a : ℕ) :=
  Nat.cast_pos.mpr (Nat.sub_pos_of_lt hab)

omit [DecidableEq (Fin n)] in
lemma natCast_sub_ne_zero_of_lt {a b : ℕ} (hab : a < b) : ((b - a : ℕ) : ℝ) ≠ 0 :=
  natCast_ne_zero (a := b - a) (Nat.sub_ne_zero_of_lt hab)

/-! ## Centered coordinate indicator values -/

/-- The value `ψ_plus m k = 1 - k/m` of a centered coordinate indicator at `S` when `i ∈ S`. -/
def ψ_plus (m k : ℕ) : ℝ := 1 - (k : ℝ) / m

/-- The value `ψ_minus m k = -k/m` of a centered coordinate indicator at `S` when `i ∉ S`. -/
def ψ_minus (m k : ℕ) : ℝ := -((k : ℝ) / m)

/-- When `i ∈ S`, the centered coordinate indicator equals `ψ_plus`. -/
lemma centeredCoordIndicator_eq_psi_plus (i : Fin m) (S : Slice m k)
    (hi : i ∈ (S : Finset (Fin m))) :
    centeredCoordIndicator i S = ψ_plus m k := by
  unfold centeredCoordIndicator coordIndicator ψ_plus
  simp only [hi, ↓reduceIte]

/-- When `i ∉ S`, the centered coordinate indicator equals `ψ_minus`. -/
lemma centeredCoordIndicator_eq_psi_minus (i : Fin m) (S : Slice m k)
    (hi : i ∉ (S : Finset (Fin m))) :
    centeredCoordIndicator i S = ψ_minus m k := by
  unfold centeredCoordIndicator coordIndicator ψ_minus
  simp only [hi, ↓reduceIte]
  ring

/-! ## Signs of `ψ_plus` and `ψ_minus` -/

/--
ψ_plus is positive when k < m.
-/
lemma psi_plus_pos (hk : k < m) : 0 < ψ_plus m k := by
  unfold ψ_plus
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le k) hk)
  have : (k : ℝ) / m < 1 := by
    rw [div_lt_one hm_pos]
    exact Nat.cast_lt.mpr hk
  linarith

/--
ψ_minus is negative when k > 0.
-/
lemma psi_minus_neg (hk : 0 < k) (hm : 0 < m) : ψ_minus m k < 0 := by
  unfold ψ_minus
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have : (k : ℝ) / m > 0 := div_pos hk_pos hm_pos
  linarith

/--
ψ_plus ≠ 0 when k < m.
-/
lemma psi_plus_ne_zero (hk : k < m) : ψ_plus m k ≠ 0 := by
  have := psi_plus_pos hk
  linarith

/--
ψ_minus ≠ 0 when k > 0 and m > 0.
-/
lemma psi_minus_ne_zero (hk : 0 < k) (hm : 0 < m) : ψ_minus m k ≠ 0 := by
  have := psi_minus_neg hk hm
  linarith

/-! ## Indicator monomial evaluation -/

/-- The indicator monomial is 1 when `I ⊆ S` and 0 otherwise. -/
lemma indicatorMonomial_cases (I : Finset (Fin m)) (S : Slice m k) :
    indicatorMonomial I S = if I ⊆ S.val then 1 else 0 := rfl

/-! ## Slice cardinality -/

/-- The cardinality of `Slice m k`, cast to `ℝ`, is positive when `k ≤ m`. -/
lemma slice_card_pos (hk : k ≤ m) : (0 : ℝ) < Fintype.card (Slice m k) := by
  have hne : Fintype.card (Slice m k) ≠ 0 := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
    exact Nat.pos_iff_ne_zero.mp (Nat.choose_pos hk)
  exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)

/--
The cardinality of Slice m k, cast to ℝ, is nonzero when k ≤ m.
-/
lemma slice_card_ne_zero (hk : k ≤ m) : (Fintype.card (Slice m k) : ℝ) ≠ 0 := by
  have := slice_card_pos hk
  linarith

/-! ## Cardinality and membership of finite sets -/

/-- Cardinality of a disjoint union when one cardinality is known. -/
lemma card_union_of_card_eq {α : Type*} [DecidableEq α]
    {I B : Finset α} {d : ℕ} (hd : I.card = d) (h_disj : Disjoint I B) :
    (I ∪ B).card = d + B.card := by
  rw [Finset.card_union_of_disjoint h_disj, hd]


/--
If two finsets have the same cardinality but are not equal, neither is a subset of the other.
The proof uses `Finset.eq_of_subset_of_card_le` to rule out containment.
-/
lemma not_subset_of_card_eq_ne {α : Type*} [DecidableEq α] {I J : Finset α}
    (h_card : I.card = J.card) (h_ne : I ≠ J) : ¬(I ⊆ J) := by
  intro h_sub
  exact h_ne (Finset.eq_of_subset_of_card_le h_sub (by omega))


/-- Partition a filtered universe into parts based on membership in a subset. -/
lemma filter_partition_by_mem {α : Type*} [Fintype α] [DecidableEq α]
    (I : Finset α) (p : α → Prop) [DecidablePred p] :
    Finset.univ.filter p =
      (I.filter p) ∪ ((Finset.univ \ I).filter p) := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_filter] at hx
    by_cases hI : x ∈ I
    · rw [Finset.mem_union]
      left
      rw [Finset.mem_filter]
      exact ⟨hI, hx.2⟩
    · rw [Finset.mem_union]
      right
      rw [Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨⟨Finset.mem_univ x, hI⟩, hx.2⟩
  · intro hx
    rw [Finset.mem_union] at hx
    rw [Finset.mem_filter]
    rcases hx with hL | hR
    · rw [Finset.mem_filter] at hL
      exact ⟨Finset.mem_univ x, hL.2⟩
    · rw [Finset.mem_filter] at hR
      exact ⟨Finset.mem_univ x, hR.2⟩

/--
The two parts of the membership partition are disjoint.
-/
lemma disjoint_filter_partition_mem {α : Type*} [Fintype α] [DecidableEq α]
    (I : Finset α) (p : α → Prop) [DecidablePred p] :
    Disjoint (I.filter p) ((Finset.univ \ I).filter p) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx1 hx2
  exact hx2.1 hx1.1


/-- If `x` is in a subset of `univ \ (t ∪ u)`, then `x ∉ t` and `x ∉ u`. -/
lemma mem_sdiff_union_implies {α : Type*} [Fintype α] [DecidableEq α]
    {x : α} {s t u : Finset α} (h_sub : s ⊆ Finset.univ \ (t ∪ u)) (hx : x ∈ s) :
    x ∉ t ∧ x ∉ u := by
  have := h_sub hx
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at this
  exact this

/-! ## Sum and product identities -/

/-- Distributing `f(x) * (a - b)` over a sum. -/
lemma sum_mul_sub {α : Type*} [Fintype α] (f : α → ℝ) (a b : ℝ) :
    ∑ x : α, f x * (a - b) = a * (∑ x : α, f x) - b * (∑ x : α, f x) := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- If `∑ f = 0`, then `∑ f(x) (a - b) = 0`. -/
lemma sum_mul_sub_of_sum_eq_zero {α : Type*} [Fintype α] (f : α → ℝ) (a b : ℝ)
    (hf_sum : ∑ x : α, f x = 0) :
    ∑ x : α, f x * (a - b) = 0 := by
  rw [sum_mul_sub, hf_sum]
  ring




/-- Equality of an `if p a then _ else _` expression with a target, by cases on `p a`. -/
lemma by_cases_indicator_ring {α : Type*} (p : α → Prop) [DecidablePred p]
    (f_in f_out : α → ℝ) (target : α → ℝ)
    (h_in : ∀ a, p a → f_in a = target a)
    (h_out : ∀ a, ¬p a → f_out a = target a) (a : α) :
    (if p a then f_in a else f_out a) = target a := by
  by_cases h : p a
  · simp [h, h_in a h]
  · simp [h, h_out a h]


/-- Extract a single factor `f a` from a `Finset` product over `I ∋ a`. -/
lemma prod_erase_mul_comm {α : Type*} [DecidableEq α] {I : Finset α} {a : α}
    (f : α → ℝ) (h_mem : a ∈ I) :
    ∏ i ∈ I, f i = f a * ∏ i ∈ I.erase a, f i := by
  rw [mul_comm, Finset.prod_erase_mul I f h_mem]

/-! ## Disjointness and membership in erased sets -/

/-- Disjointness in terms of no shared elements. -/
lemma disjoint_no_shared {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : Disjoint s t) : ∀ a ∈ s, ∀ b ∈ t, a ≠ b := by
  rw [Finset.disjoint_iff_ne] at h
  exact h


/-- Extract the inequality and the original membership from `mem_erase`. -/
lemma mem_erase_parts {α : Type*} [DecidableEq α] {I : Finset α} {a i : α}
    (h : i ∈ I.erase a) : i ≠ a ∧ i ∈ I := by
  exact Finset.mem_erase.mp h

/--
Get just the inequality part from `mem_erase`.
-/
lemma mem_erase_ne {α : Type*} [DecidableEq α] {I : Finset α} {a i : α}
    (h : i ∈ I.erase a) : i ≠ a :=
  (Finset.mem_erase.mp h).1

/--
Get just the membership part from `mem_erase`.
-/
lemma mem_erase_mem {α : Type*} [DecidableEq α] {I : Finset α} {a i : α}
    (h : i ∈ I.erase a) : i ∈ I :=
  (Finset.mem_erase.mp h).2


/-- Construct membership in an erased set from inequality and original membership. -/
lemma mem_erase_of_ne_of_mem {α : Type*} [DecidableEq α] {I : Finset α} {a i : α}
    (h_ne : i ≠ a) (h_mem : i ∈ I) : i ∈ I.erase a :=
  Finset.mem_erase.mpr ⟨h_ne, h_mem⟩

/-! ## Further sum, product and cardinality identities -/

/-- Cardinality of a disjoint union with known individual cardinalities. -/
lemma card_union_disjoint_eq {α : Type*} [DecidableEq α] {I B : Finset α} {d e : ℕ}
    (h_disj : Disjoint I B) (hI : I.card = d) (hB : B.card = e) :
    (I ∪ B).card = d + e := by
  rw [Finset.card_union_of_disjoint h_disj, hI, hB]


/-- Pointwise equality on `s` gives equality of the sums over `s` (a form of `Finset.sum_congr`). -/
lemma sum_eq_of_forall_eq {α : Type*} [DecidableEq α] {s : Finset α} {f g : α → ℝ}
    (h : ∀ i ∈ s, f i = g i) : ∑ i ∈ s, f i = ∑ i ∈ s, g i :=
  Finset.sum_congr rfl h

/-- Pointwise equality gives equality of the sums over the whole type. -/
lemma sum_univ_eq_of_forall_eq {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ i, f i = g i) : ∑ i : α, f i = ∑ i : α, g i :=
  Finset.sum_congr rfl (fun i _ => h i)


/-- The sum of a constant equals the cardinality times the constant. -/
lemma sum_const_eq_card_mul {α : Type*} [Fintype α] (c : ℝ) :
    ∑ _ : α, c = (Fintype.card α : ℝ) * c := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]


/--
Membership in `(I.erase a).erase b` gives `i ≠ b`, `i ≠ a` and `i ∈ I`.
-/
lemma mem_erase_erase_parts {α : Type*} [DecidableEq α] {I : Finset α} {a b i : α}
    (h : i ∈ (I.erase a).erase b) : i ≠ b ∧ i ≠ a ∧ i ∈ I := by
  have h1 := Finset.mem_erase.mp h
  have h2 := Finset.mem_erase.mp h1.2
  exact ⟨h1.1, h2.1, h2.2⟩


/--
Factor two distinct elements `a, b ∈ I` out of a product over `I`.
-/
lemma prod_erase_erase_mul_mul {α : Type*} [DecidableEq α] {I : Finset α} {a b : α}
    (f : α → ℝ) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) :
    ∏ i ∈ I, f i = f a * f b * ∏ i ∈ (I.erase a).erase b, f i := by
  have hb' : b ∈ I.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  rw [prod_erase_mul_comm f ha, prod_erase_mul_comm f hb']
  ring


/-- Convert a sum over filtered elements to a sum with an indicator. -/
lemma sum_filter_indicator {α : Type*} [Fintype α] {p : α → Prop} [DecidablePred p]
    (f : α → ℝ) :
    ∑ x ∈ Finset.univ.filter p, f x = ∑ x : α, if p x then f x else 0 := by
  rw [← Finset.sum_filter]

end Slice.Fourier
