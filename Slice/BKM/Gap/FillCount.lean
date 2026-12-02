import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Ring

/-!
# Fillings with a prescribed letter profile

Section 6 of the BKM multislice notes applies the two-coordinate contraction lemma of Section 5
on each fibre of an exposure map, and needs one combinatorial fact: in a word with prescribed
letter multiplicities, prescribing the letters at two coordinates cuts the number of words by a
factor proportional to the falling factorial of the corresponding multiplicities. This is the
statement that the letters at `k` coordinates are `k` draws without replacement from the
population.

The proofs use no factorials. The basic identity is the double count

`fillCount_key` : `|α| · fillCount (α \ {a₀}) (c - e_p) = c p · fillCount α c`,

proved by counting pairs `(φ, a)` with `φ` a filling of profile `c` and `φ a = p` in two ways.
Its two-point consequence `fillCount_key_two` is

`|α| (|α| - 1) · #{φ : φ a₁ = p₁, φ a₂ = p₂} = c p₁ · (c - e_{p₁}) p₂ · fillCount α c`,

whose right-hand side is the Section 5 `jointWeight` of the population `c`. The conditional
versions after exposing the letters on a set `W` are `fiber_two_point` and `fiber_one_point`.
-/

noncomputable section

namespace Slice.BKM.Gap

open scoped BigOperators

section FillCount

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The number of coordinates of `φ` carrying the letter `p`. -/
def profile (φ : α → P) (p : P) : ℕ :=
  (Finset.univ.filter (fun a : α => φ a = p)).card

omit [DecidableEq α] in
lemma sum_profile (φ : α → P) : ∑ p : P, profile φ p = Fintype.card α := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset P))
    (f := φ) (fun a _ => Finset.mem_univ _)
  rw [Finset.card_univ] at h
  exact h.symm

/-- The set of fillings of `α` by letters of `P` with prescribed multiplicities `c`. -/
def fills (α : Type*) [Fintype α] [DecidableEq α] (c : P → ℕ) : Finset (α → P) :=
  Finset.univ.filter (fun φ => ∀ p, profile φ p = c p)

/-- The number of such fillings. -/
def fillCount (α : Type*) [Fintype α] [DecidableEq α] (c : P → ℕ) : ℕ :=
  (fills α c).card

lemma mem_fills {c : P → ℕ} {φ : α → P} : φ ∈ fills α c ↔ ∀ p, profile φ p = c p := by
  simp [fills]

lemma sum_eq_card_of_mem_fills {c : P → ℕ} {φ : α → P} (hφ : φ ∈ fills α c) :
    ∑ p : P, c p = Fintype.card α := by
  rw [← sum_profile φ]
  exact Finset.sum_congr rfl (fun p _ => (mem_fills.mp hφ p).symm)

lemma fillCount_eq_zero_of_sum_ne (c : P → ℕ) (h : ∑ p : P, c p ≠ Fintype.card α) :
    fillCount α c = 0 := by
  rw [fillCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro φ hφ
  exact h (sum_eq_card_of_mem_fills hφ)

/-! ### Transport along a relabelling -/

omit [DecidableEq α] [Fintype P] in
lemma profile_comp_equiv {α' : Type*} [Fintype α'] [DecidableEq α']
    (e : α' ≃ α) (φ : α → P) (p : P) :
    profile (fun a' : α' => φ (e a')) p = profile φ p := by
  classical
  unfold profile
  rw [← Fintype.card_subtype (fun a' : α' => φ (e a') = p),
    ← Fintype.card_subtype (fun a : α => φ a = p)]
  exact Fintype.card_congr (e.subtypeEquiv (fun a' => Iff.rfl))

lemma fillCount_congr {α' : Type*} [Fintype α'] [DecidableEq α'] (e : α' ≃ α) (c : P → ℕ) :
    fillCount α c = fillCount α' c := by
  classical
  refine Finset.card_nbij' (fun φ => fun a' : α' => φ (e a'))
    (fun ψ => fun a : α => ψ (e.symm a)) ?_ ?_ ?_ ?_
  · intro φ hφ
    rw [Finset.mem_coe, mem_fills] at hφ ⊢
    intro p
    rw [profile_comp_equiv e φ p]
    exact hφ p
  · intro ψ hψ
    rw [Finset.mem_coe, mem_fills] at hψ ⊢
    intro p
    have := profile_comp_equiv e.symm ψ p
    rw [this]
    exact hψ p
  · intro φ _
    funext a
    simp
  · intro ψ _
    funext a'
    simp

lemma fillCount_eq_of_card_eq {α' : Type*} [Fintype α'] [DecidableEq α']
    (h : Fintype.card α' = Fintype.card α) (c : P → ℕ) :
    fillCount α c = fillCount α' c :=
  fillCount_congr (Fintype.equivOfCardEq h) c

/-! ### Deleting one coordinate -/

lemma card_subtype_ne (a₀ : α) : Fintype.card {b : α // b ≠ a₀} = Fintype.card α - 1 := by
  classical
  have h := Fintype.card_subtype_compl (fun b : α => b = a₀)
  simp only [Fintype.card_subtype_eq] at h
  exact h

omit [Fintype P] in
/-- Deleting the coordinate `a₀` removes exactly one copy of the letter `φ a₀`. -/
lemma profile_restrict (φ : α → P) (a₀ : α) (p : P) :
    profile (fun b : {b : α // b ≠ a₀} => φ b.1) p + (if φ a₀ = p then 1 else 0)
      = profile φ p := by
  classical
  have hsub : profile (fun b : {b : α // b ≠ a₀} => φ b.1) p
      = (Finset.univ.filter (fun b : α => b ≠ a₀ ∧ φ b = p)).card := by
    unfold profile
    rw [← Fintype.card_subtype (fun b : {b : α // b ≠ a₀} => φ b.1 = p),
      ← Fintype.card_subtype (fun b : α => b ≠ a₀ ∧ φ b = p)]
    exact Fintype.card_congr
      (Equiv.subtypeSubtypeEquivSubtypeInter (p := fun b : α => b ≠ a₀)
        (q := fun b : α => φ b = p))
  have hset : (Finset.univ.filter (fun b : α => b ≠ a₀ ∧ φ b = p))
      = (Finset.univ.filter (fun b : α => φ b = p)).erase a₀ := by
    ext b
    simp [Finset.mem_erase, and_comm]
  rw [hsub, hset]
  by_cases hp : φ a₀ = p
  · have hmem : a₀ ∈ Finset.univ.filter (fun b : α => φ b = p) := by simp [hp]
    rw [Finset.card_erase_of_mem hmem, ite_eq_left hp]
    have : 1 ≤ (Finset.univ.filter (fun b : α => φ b = p)).card :=
      Finset.card_pos.mpr ⟨a₀, hmem⟩
    unfold profile
    omega
  · have hmem : a₀ ∉ Finset.univ.filter (fun b : α => φ b = p) := by simp [hp]
    rw [Finset.erase_eq_of_notMem hmem, ite_eq_right hp]
    rfl

/-- Restricting a filling away from a coordinate whose letter is `p₀` gives a filling of the
deleted population. -/
lemma mem_fills_restrict {c : P → ℕ} {φ : α → P} (hφ : φ ∈ fills α c) (a₀ : α) (p₀ : P)
    (hval : φ a₀ = p₀) :
    (fun b : {b : α // b ≠ a₀} => φ b.1)
      ∈ fills {b : α // b ≠ a₀} (Function.update c p₀ (c p₀ - 1)) := by
  classical
  rw [mem_fills]
  intro p
  have hres := profile_restrict φ a₀ p
  have hc := (mem_fills.mp hφ) p
  by_cases hpp : p = p₀
  · subst hpp
    rw [Function.update_self]
    rw [ite_eq_left hval] at hres
    omega
  · rw [Function.update_of_ne hpp]
    rw [ite_eq_right (by rw [hval]; exact fun h => hpp h.symm)] at hres
    omega

omit [Fintype P] in
/-- Extending by the letter `p₀` at the deleted coordinate adds one copy of `p₀`. -/
lemma profile_extend {a₀ : α} (ψ : {b : α // b ≠ a₀} → P) (p₀ p : P) :
    profile (fun a : α => if h : a = a₀ then p₀ else ψ ⟨a, h⟩) p
      = profile ψ p + (if p₀ = p then 1 else 0) := by
  classical
  have hrestr : (fun b : {b : α // b ≠ a₀} =>
      (fun a : α => if h : a = a₀ then p₀ else ψ ⟨a, h⟩) b.1) = ψ := by
    funext b
    simp [b.2]
  have h := profile_restrict (fun a : α => if h : a = a₀ then p₀ else ψ ⟨a, h⟩) a₀ p
  rw [hrestr, dite_eq_left (rfl : a₀ = a₀)] at h
  exact h.symm

/-- Extending a filling of the deleted population by the letter `p₀` gives a filling. -/
lemma mem_fills_extend {c : P → ℕ} {a₀ : α} {p₀ : P} (hp : 0 < c p₀)
    {ψ : {b : α // b ≠ a₀} → P}
    (hψ : ψ ∈ fills {b : α // b ≠ a₀} (Function.update c p₀ (c p₀ - 1))) :
    (fun a : α => if h : a = a₀ then p₀ else ψ ⟨a, h⟩) ∈ fills α c := by
  classical
  rw [mem_fills] at hψ
  rw [mem_fills]
  intro p
  have hres := profile_extend ψ p₀ p
  have hc := hψ p
  rw [hres]
  by_cases hpp : p = p₀
  · subst hpp
    rw [Function.update_self] at hc
    simp
    omega
  · rw [Function.update_of_ne hpp] at hc
    rw [ite_eq_right (fun h => hpp h.symm)]
    omega

/-- Prescribing the letter at one coordinate: the count is the fill count of the deleted
population. -/
lemma card_filter_apply_eq (c : P → ℕ) (a₀ : α) (p₀ : P) (hp : 0 < c p₀) :
    ((fills α c).filter (fun φ => φ a₀ = p₀)).card
      = fillCount {b : α // b ≠ a₀} (Function.update c p₀ (c p₀ - 1)) := by
  classical
  refine Finset.card_nbij' (fun φ => fun b : {b : α // b ≠ a₀} => φ b.1)
    (fun ψ => fun a : α => if h : a = a₀ then p₀ else ψ ⟨a, h⟩) ?_ ?_ ?_ ?_
  · intro φ hφ
    simp only [Finset.mem_coe, Finset.mem_filter] at hφ
    exact mem_fills_restrict hφ.1 a₀ p₀ hφ.2
  · intro ψ hψ
    simp only [Finset.mem_coe, Finset.mem_filter] at hψ ⊢
    exact ⟨mem_fills_extend hp hψ, by simp⟩
  · intro φ hφ
    simp only [Finset.mem_coe, Finset.mem_filter] at hφ
    funext a
    by_cases ha : a = a₀
    · subst ha
      simp [hφ.2]
    · simp [ha]
  · intro ψ _
    funext b
    simp [b.2]

/-- **The key double count.** If `∑_p c p = |α|`, then
`|α| · fillCount (α \ {a₀}) (c - e_{p₀}) = c p₀ · fillCount α c`: prescribing the letter `p₀` at
one coordinate costs a factor `c p₀ / |α|`. The proof counts pairs `(φ, a)` with `φ a = p₀` by
rows and by columns. -/
theorem fillCount_key (c : P → ℕ) (hc : ∑ p : P, c p = Fintype.card α) (a₀ : α) (p₀ : P) :
    Fintype.card α * fillCount {b : α // b ≠ a₀} (Function.update c p₀ (c p₀ - 1))
      = c p₀ * fillCount α c := by
  classical
  rcases Nat.eq_zero_or_pos (c p₀) with hp0 | hp
  · -- no tokens of type `p₀` remain: both sides vanish
    have hupd : Function.update c p₀ (c p₀ - 1) = c := by
      funext p
      by_cases hpp : p = p₀
      · subst hpp; simp [hp0]
      · rw [Function.update_of_ne hpp]
    have hcard : Fintype.card {b : α // b ≠ a₀} = Fintype.card α - 1 := card_subtype_ne a₀
    have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a₀⟩
    have hzero : fillCount {b : α // b ≠ a₀} c = 0 := by
      refine fillCount_eq_zero_of_sum_ne c ?_
      rw [hc, hcard]
      omega
    rw [hupd, hzero, hp0]
    simp
  · have hswap : ∑ φ ∈ fills α c, profile φ p₀
        = ∑ a : α, ((fills α c).filter (fun φ => φ a = p₀)).card := by
      have hL : ∀ φ : α → P, profile φ p₀ = ∑ a : α, if φ a = p₀ then 1 else 0 := by
        intro φ
        unfold profile
        rw [Finset.card_filter]
      have hR : ∀ a : α, ((fills α c).filter (fun φ => φ a = p₀)).card
          = ∑ φ ∈ fills α c, if φ a = p₀ then 1 else 0 := by
        intro a
        rw [Finset.card_filter]
      simp only [hL, hR]
      rw [Finset.sum_comm]
    have hLHS : ∑ φ ∈ fills α c, profile φ p₀ = fillCount α c * c p₀ :=
      Finset.sum_const_nat (fun φ hφ => (mem_fills.mp hφ) p₀)
    have hRHS : ∀ a : α, ((fills α c).filter (fun φ => φ a = p₀)).card
        = fillCount {b : α // b ≠ a₀} (Function.update c p₀ (c p₀ - 1)) := by
      intro a
      rw [card_filter_apply_eq c a p₀ hp]
      exact fillCount_eq_of_card_eq
        (by rw [card_subtype_ne, card_subtype_ne]) _
    rw [hLHS, Finset.sum_const_nat (fun a _ => hRHS a), Finset.card_univ] at hswap
    rw [← hswap]
    ring

/-! ### Deleting two coordinates -/

/-- The two-point restriction bijection: prescribing the letters at `a₁ ≠ a₂` in `α` is
prescribing the letter at `a₂` in `α \ {a₁}`. -/
lemma card_filter_apply_two (c : P → ℕ) (a₁ a₂ : α) (h12 : a₁ ≠ a₂) (p₁ p₂ : P)
    (hp : 0 < c p₁) :
    ((fills α c).filter (fun φ => φ a₁ = p₁ ∧ φ a₂ = p₂)).card
      = ((fills {b : α // b ≠ a₁} (Function.update c p₁ (c p₁ - 1))).filter
          (fun ψ => ψ ⟨a₂, Ne.symm h12⟩ = p₂)).card := by
  classical
  refine Finset.card_nbij' (fun φ => fun b : {b : α // b ≠ a₁} => φ b.1)
    (fun ψ => fun a : α => if h : a = a₁ then p₁ else ψ ⟨a, h⟩) ?_ ?_ ?_ ?_
  · intro φ hφ
    simp only [Finset.mem_coe, Finset.mem_filter] at hφ ⊢
    exact ⟨mem_fills_restrict hφ.1 a₁ p₁ hφ.2.1, hφ.2.2⟩
  · intro ψ hψ
    simp only [Finset.mem_coe, Finset.mem_filter] at hψ ⊢
    refine ⟨mem_fills_extend hp hψ.1, by simp, ?_⟩
    rw [dite_eq_right (Ne.symm h12)]
    exact hψ.2
  · intro φ hφ
    simp only [Finset.mem_coe, Finset.mem_filter] at hφ
    funext a
    by_cases ha : a = a₁
    · subst ha
      simp [hφ.2.1]
    · simp [ha]
  · intro ψ _
    funext b
    simp [b.2]

/-- **The two-point key identity.** If `∑_p c p = |α|` and `a₁ ≠ a₂`, prescribing the letters at
`a₁` and `a₂` costs the falling factorial `c p₁ · (c - e_{p₁}) p₂ / (|α| (|α| - 1))`, the
Section 5 `jointWeight`. -/
theorem fillCount_key_two (c : P → ℕ) (hc : ∑ p : P, c p = Fintype.card α)
    (a₁ a₂ : α) (h12 : a₁ ≠ a₂) (p₁ p₂ : P) :
    Fintype.card α * (Fintype.card α - 1) *
        ((fills α c).filter (fun φ => φ a₁ = p₁ ∧ φ a₂ = p₂)).card
      = c p₁ * (Function.update c p₁ (c p₁ - 1) p₂) * fillCount α c := by
  classical
  set c' : P → ℕ := Function.update c p₁ (c p₁ - 1) with hc'
  have hcard₁ : Fintype.card {b : α // b ≠ a₁} = Fintype.card α - 1 := card_subtype_ne a₁
  rcases Nat.eq_zero_or_pos (c p₁) with hp0 | hp
  · -- no tokens of type `p₁`: the left side is empty and the right side vanishes
    have hempty : ((fills α c).filter (fun φ => φ a₁ = p₁ ∧ φ a₂ = p₂)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro φ hφ
      rw [Finset.mem_filter] at hφ
      have hc1 := (mem_fills.mp hφ.1) p₁
      have : a₁ ∈ Finset.univ.filter (fun a : α => φ a = p₁) := by simp [hφ.2.1]
      have hpos : 0 < profile φ p₁ := Finset.card_pos.mpr ⟨a₁, this⟩
      omega
    rw [hempty, hp0]
    ring
  · -- the inner count, inside `α \ {a₁}`
    have hsum' : ∑ p : P, c' p = Fintype.card {b : α // b ≠ a₁} := by
      have hsplit : ∑ p : P, c' p + 1 = ∑ p : P, c p := by
        rw [hc']
        rw [Finset.sum_update_of_mem (Finset.mem_univ p₁),
          ← Finset.add_sum_erase _ c (Finset.mem_univ p₁),
          Finset.sdiff_singleton_eq_erase]
        omega
      have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a₁⟩
      rw [hcard₁]
      omega
    have hinner := fillCount_key (α := {b : α // b ≠ a₁}) c' hsum' ⟨a₂, Ne.symm h12⟩ p₂
    have houter := fillCount_key (α := α) c hc a₁ p₁
    rw [card_filter_apply_two c a₁ a₂ h12 p₁ p₂ hp]
    have hcount : ((fills {b : α // b ≠ a₁} c').filter
        (fun ψ => ψ ⟨a₂, Ne.symm h12⟩ = p₂)).card
          = fillCount {b : {b : α // b ≠ a₁} // b ≠ ⟨a₂, Ne.symm h12⟩}
              (Function.update c' p₂ (c' p₂ - 1)) := by
      rcases Nat.eq_zero_or_pos (c' p₂) with hq0 | hq
      · have hempty : ((fills {b : α // b ≠ a₁} c').filter
            (fun ψ => ψ ⟨a₂, Ne.symm h12⟩ = p₂)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro ψ hψ
          rw [Finset.mem_filter] at hψ
          have hc2 := (mem_fills.mp hψ.1) p₂
          have hmem : (⟨a₂, Ne.symm h12⟩ : {b : α // b ≠ a₁})
              ∈ Finset.univ.filter (fun b : {b : α // b ≠ a₁} => ψ b = p₂) := by
            simp [hψ.2]
          have hpos : 0 < profile ψ p₂ := Finset.card_pos.mpr ⟨_, hmem⟩
          omega
        have hupd : Function.update c' p₂ (c' p₂ - 1) = c' := by
          funext p
          by_cases hpp : p = p₂
          · subst hpp; simp [hq0]
          · rw [Function.update_of_ne hpp]
        have hcard₂ : Fintype.card {b : {b : α // b ≠ a₁} // b ≠ ⟨a₂, Ne.symm h12⟩}
            = Fintype.card {b : α // b ≠ a₁} - 1 := card_subtype_ne _
        have hpos₁ : 0 < Fintype.card {b : α // b ≠ a₁} :=
          Fintype.card_pos_iff.mpr ⟨⟨a₂, Ne.symm h12⟩⟩
        rw [hempty, hupd]
        refine (fillCount_eq_zero_of_sum_ne c' ?_).symm
        rw [hsum', hcard₂]
        omega
      · exact card_filter_apply_eq c' (⟨a₂, Ne.symm h12⟩ : {b : α // b ≠ a₁}) p₂ hq
    rw [hcount]
    -- combine the two applications of `fillCount_key`
    rw [hcard₁] at hinner
    calc Fintype.card α * (Fintype.card α - 1) *
          fillCount {b : {b : α // b ≠ a₁} // b ≠ ⟨a₂, Ne.symm h12⟩}
            (Function.update c' p₂ (c' p₂ - 1))
        = Fintype.card α * ((Fintype.card α - 1) *
            fillCount {b : {b : α // b ≠ a₁} // b ≠ ⟨a₂, Ne.symm h12⟩}
              (Function.update c' p₂ (c' p₂ - 1))) := by ring
      _ = Fintype.card α * (c' p₂ * fillCount {b : α // b ≠ a₁} c') := by rw [hinner]
      _ = c' p₂ * (Fintype.card α * fillCount {b : α // b ≠ a₁} c') := by ring
      _ = c' p₂ * (c p₁ * fillCount α c) := by rw [houter]
      _ = c p₁ * c' p₂ * fillCount α c := by ring

/-! ### Deleting a set of coordinates: conditioning on an exposure

Exposing the letters on a set `W` replaces the population `c` by the residual population
`M = c - (profile of the exposure)`, and the fibre of the exposure map is a copy of the set of
fillings of the complement of `W` with population `M`. Combined with `fillCount_key` and
`fillCount_key_two`, this shows that the letters at two unexposed coordinates are two draws
without replacement from the residual population. -/

omit [Fintype P] in
/-- Deleting the coordinates in `W` removes exactly the letters used on `W`. -/
lemma profile_restrict_set (φ : α → P) (W : Finset α) (p : P) :
    profile (fun b : {b : α // b ∉ W} => φ b.1) p + (W.filter (fun a => φ a = p)).card
      = profile φ p := by
  classical
  have hsub : profile (fun b : {b : α // b ∉ W} => φ b.1) p
      = (Finset.univ.filter (fun b : α => b ∉ W ∧ φ b = p)).card := by
    unfold profile
    rw [← Fintype.card_subtype (fun b : {b : α // b ∉ W} => φ b.1 = p),
      ← Fintype.card_subtype (fun b : α => b ∉ W ∧ φ b = p)]
    exact Fintype.card_congr
      (Equiv.subtypeSubtypeEquivSubtypeInter (p := fun b : α => b ∉ W)
        (q := fun b : α => φ b = p))
  have hW : (W.filter (fun a => φ a = p)).card
      = (Finset.univ.filter (fun b : α => b ∈ W ∧ φ b = p)).card := by
    congr 1
    ext b
    simp [Finset.mem_filter]
  rw [hsub, hW, ← Finset.card_union_of_disjoint]
  · unfold profile
    congr 1
    ext b
    by_cases hb : b ∈ W <;> simp [hb]
  · refine Finset.disjoint_left.mpr (fun b hb hb' => ?_)
    simp only [Finset.mem_filter] at hb hb'
    exact hb.2.1 hb'.2.1

lemma card_subtype_notMem (W : Finset α) :
    Fintype.card {b : α // b ∉ W} = Fintype.card α - W.card := by
  classical
  have h := Fintype.card_subtype_compl (fun b : α => b ∈ W)
  have hW : Fintype.card {b : α // b ∈ W} = W.card := by
    rw [Fintype.card_subtype]
    congr 1
    ext b
    simp
  rw [hW] at h
  exact h

/-- **The conditioning bijection.** Fillings agreeing with `u` on `W` are exactly fillings of
the complement of `W` by the residual population `M`; this also holds with prescribed values at
two coordinates outside `W`. -/
lemma card_filter_restrict_set_two (c M : P → ℕ) (W : Finset α) (u : α → P)
    (hM : ∀ p, M p + (W.filter (fun a => u a = p)).card = c p)
    (i₁ i₂ : α) (h₁ : i₁ ∉ W) (h₂ : i₂ ∉ W) (p₁ p₂ : P) :
    ((fills α c).filter (fun φ => (∀ a ∈ W, φ a = u a) ∧ φ i₁ = p₁ ∧ φ i₂ = p₂)).card
      = ((fills {b : α // b ∉ W} M).filter
          (fun ψ => ψ ⟨i₁, h₁⟩ = p₁ ∧ ψ ⟨i₂, h₂⟩ = p₂)).card := by
  classical
  refine Finset.card_nbij' (fun φ => fun b : {b : α // b ∉ W} => φ b.1)
    (fun ψ => fun a : α => if h : a ∈ W then u a else ψ ⟨a, h⟩) ?_ ?_ ?_ ?_
  · intro φ hφ
    simp only [Finset.mem_coe, Finset.mem_filter] at hφ ⊢
    obtain ⟨hmem, hagree, hv₁, hv₂⟩ := hφ
    refine ⟨mem_fills.mpr (fun p => ?_), hv₁, hv₂⟩
    have hres := profile_restrict_set φ W p
    have hc := (mem_fills.mp hmem) p
    have heq : (W.filter (fun a => φ a = p)).card = (W.filter (fun a => u a = p)).card := by
      congr 1
      apply Finset.filter_congr
      intro a ha
      rw [hagree a ha]
    rw [heq] at hres
    have := hM p
    omega
  · intro ψ hψ
    simp only [Finset.mem_coe, Finset.mem_filter] at hψ ⊢
    obtain ⟨hmem, hv₁, hv₂⟩ := hψ
    rw [mem_fills] at hmem
    have hrestr : (fun b : {b : α // b ∉ W} =>
        (fun a : α => if h : a ∈ W then u a else ψ ⟨a, h⟩) b.1) = ψ := by
      funext b
      simp [b.2]
    refine ⟨mem_fills.mpr (fun p => ?_), fun a ha => by simp [ha], ?_, ?_⟩
    · have hres := profile_restrict_set
        (fun a : α => if h : a ∈ W then u a else ψ ⟨a, h⟩) W p
      rw [hrestr] at hres
      have heq : (W.filter (fun a => (if h : a ∈ W then u a else ψ ⟨a, h⟩) = p)).card
          = (W.filter (fun a => u a = p)).card := by
        congr 1
        apply Finset.filter_congr
        intro a ha
        simp [ha]
      rw [heq] at hres
      have := hM p
      have := hmem p
      omega
    · rw [dite_eq_right h₁]; exact hv₁
    · rw [dite_eq_right h₂]; exact hv₂
  · intro φ hφ
    simp only [Finset.mem_coe, Finset.mem_filter] at hφ
    funext a
    by_cases ha : a ∈ W
    · simp [ha, hφ.2.1 a ha]
    · simp [ha]
  · intro ψ _
    funext b
    simp [b.2]

/-- The same bijection with no extra prescribed values. -/
lemma card_filter_restrict_set (c M : P → ℕ) (W : Finset α) (u : α → P)
    (hM : ∀ p, M p + (W.filter (fun a => u a = p)).card = c p) :
    ((fills α c).filter (fun φ => ∀ a ∈ W, φ a = u a)).card = fillCount {b : α // b ∉ W} M := by
  classical
  refine Finset.card_nbij' (fun φ => fun b : {b : α // b ∉ W} => φ b.1)
    (fun ψ => fun a : α => if h : a ∈ W then u a else ψ ⟨a, h⟩) ?_ ?_ ?_ ?_
  · intro φ hφ
    simp only [Finset.mem_coe, Finset.mem_filter] at hφ ⊢
    obtain ⟨hmem, hagree⟩ := hφ
    refine mem_fills.mpr (fun p => ?_)
    have hres := profile_restrict_set φ W p
    have hc := (mem_fills.mp hmem) p
    have heq : (W.filter (fun a => φ a = p)).card = (W.filter (fun a => u a = p)).card := by
      congr 1
      apply Finset.filter_congr
      intro a ha
      rw [hagree a ha]
    rw [heq] at hres
    have := hM p
    omega
  · intro ψ hψ
    simp only [Finset.mem_coe, Finset.mem_filter] at hψ ⊢
    rw [mem_fills] at hψ
    have hrestr : (fun b : {b : α // b ∉ W} =>
        (fun a : α => if h : a ∈ W then u a else ψ ⟨a, h⟩) b.1) = ψ := by
      funext b
      simp [b.2]
    refine ⟨mem_fills.mpr (fun p => ?_), fun a ha => by simp [ha]⟩
    have hres := profile_restrict_set
      (fun a : α => if h : a ∈ W then u a else ψ ⟨a, h⟩) W p
    rw [hrestr] at hres
    have heq : (W.filter (fun a => (if h : a ∈ W then u a else ψ ⟨a, h⟩) = p)).card
        = (W.filter (fun a => u a = p)).card := by
      congr 1
      apply Finset.filter_congr
      intro a ha
      simp [ha]
    rw [heq] at hres
    have := hM p
    have := hψ p
    omega
  · intro φ hφ
    simp only [Finset.mem_coe, Finset.mem_filter] at hφ
    funext a
    by_cases ha : a ∈ W
    · simp [ha, hφ.2 a ha]
    · simp [ha]
  · intro ψ _
    funext b
    simp [b.2]

/-- **Two draws without replacement from the residual population.** Conditioned on the letters
exposed on `W`, the letters at two further distinct coordinates realize the pair `(p₁, p₂)` with
weight proportional to the falling factorial `M p₁ · (M - e_{p₁}) p₂`, the Section 5
`jointWeight`. -/
theorem fiber_two_point (c M : P → ℕ) (W : Finset α) (u : α → P)
    (hM : ∀ p, M p + (W.filter (fun a => u a = p)).card = c p)
    (hMsum : ∑ p : P, M p = Fintype.card α - W.card)
    (i₁ i₂ : α) (h₁ : i₁ ∉ W) (h₂ : i₂ ∉ W) (h12 : i₁ ≠ i₂) (p₁ p₂ : P) :
    (Fintype.card α - W.card) * (Fintype.card α - W.card - 1) *
        ((fills α c).filter (fun φ => (∀ a ∈ W, φ a = u a) ∧ φ i₁ = p₁ ∧ φ i₂ = p₂)).card
      = M p₁ * (Function.update M p₁ (M p₁ - 1) p₂) *
          ((fills α c).filter (fun φ => ∀ a ∈ W, φ a = u a)).card := by
  classical
  have hcard : Fintype.card {b : α // b ∉ W} = Fintype.card α - W.card := card_subtype_notMem W
  have hsum : ∑ p : P, M p = Fintype.card {b : α // b ∉ W} := by rw [hcard]; exact hMsum
  have h12' : (⟨i₁, h₁⟩ : {b : α // b ∉ W}) ≠ ⟨i₂, h₂⟩ := by
    intro hcon
    exact h12 (congrArg Subtype.val hcon)
  have hkey := fillCount_key_two (α := {b : α // b ∉ W}) M hsum ⟨i₁, h₁⟩ ⟨i₂, h₂⟩ h12' p₁ p₂
  rw [card_filter_restrict_set_two c M W u hM i₁ i₂ h₁ h₂ p₁ p₂,
    card_filter_restrict_set c M W u hM, hcard] at *
  exact hkey

/-- **One draw without replacement from the residual population.** Conditioned on the letters
exposed on `W`, the letter at one further coordinate is `p₁` with weight proportional to
`M p₁`. This turns the vanishing conditional sums of a degenerate junta into the Section 5
degeneracy conditions. -/
theorem fiber_one_point (c M : P → ℕ) (W : Finset α) (u : α → P)
    (hM : ∀ p, M p + (W.filter (fun a => u a = p)).card = c p)
    (hMsum : ∑ p : P, M p = Fintype.card α - W.card)
    (i₁ : α) (h₁ : i₁ ∉ W) (p₁ : P) :
    (Fintype.card α - W.card) *
        ((fills α c).filter (fun φ => (∀ a ∈ W, φ a = u a) ∧ φ i₁ = p₁)).card
      = M p₁ * ((fills α c).filter (fun φ => ∀ a ∈ W, φ a = u a)).card := by
  classical
  have hcard : Fintype.card {b : α // b ∉ W} = Fintype.card α - W.card := card_subtype_notMem W
  have hsum : ∑ p : P, M p = Fintype.card {b : α // b ∉ W} := by rw [hcard]; exact hMsum
  have hstep : ((fills α c).filter (fun φ => (∀ a ∈ W, φ a = u a) ∧ φ i₁ = p₁)).card
      = ((fills {b : α // b ∉ W} M).filter (fun ψ => ψ ⟨i₁, h₁⟩ = p₁)).card := by
    have h := card_filter_restrict_set_two c M W u hM i₁ i₁ h₁ h₁ p₁ p₁
    have hL : ((fills α c).filter (fun φ => (∀ a ∈ W, φ a = u a) ∧ φ i₁ = p₁ ∧ φ i₁ = p₁)).card
        = ((fills α c).filter (fun φ => (∀ a ∈ W, φ a = u a) ∧ φ i₁ = p₁)).card := by
      congr 1
      apply Finset.filter_congr
      intro φ _
      simp
    have hR : ((fills {b : α // b ∉ W} M).filter
        (fun ψ => ψ ⟨i₁, h₁⟩ = p₁ ∧ ψ ⟨i₁, h₁⟩ = p₁)).card
        = ((fills {b : α // b ∉ W} M).filter (fun ψ => ψ ⟨i₁, h₁⟩ = p₁)).card := by
      congr 1
      apply Finset.filter_congr
      intro ψ _
      simp
    rw [hL, hR] at h
    exact h
  rcases Nat.eq_zero_or_pos (M p₁) with hp0 | hp
  · have hempty : ((fills {b : α // b ∉ W} M).filter (fun ψ => ψ ⟨i₁, h₁⟩ = p₁)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro ψ hψ
      rw [Finset.mem_filter] at hψ
      have hc1 := (mem_fills.mp hψ.1) p₁
      have hmem : (⟨i₁, h₁⟩ : {b : α // b ∉ W})
          ∈ Finset.univ.filter (fun b : {b : α // b ∉ W} => ψ b = p₁) := by simp [hψ.2]
      have hpos : 0 < profile ψ p₁ := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    rw [hstep, hempty, hp0]
    ring
  · rw [hstep, card_filter_apply_eq (α := {b : α // b ∉ W}) M ⟨i₁, h₁⟩ p₁ hp,
      card_filter_restrict_set c M W u hM, ← hcard]
    exact fillCount_key M hsum ⟨i₁, h₁⟩ p₁

end FillCount

end Slice.BKM.Gap
