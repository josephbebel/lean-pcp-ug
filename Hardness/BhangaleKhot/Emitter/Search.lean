import Hardness.BhangaleKhot.Emitter.Defs

/-!
# `ffind` and `countBelow`

The two loops the emitter's numberings are written with: the least index below a bound with a
property (`ffind`, the bound when there is none) and the number of such indices (`countBelow`).
-/

namespace Hardness.BhangaleKhot.Poly.FE

theorem ffind_succ (n : ℕ) (p : ℕ → Bool) :
    ffind (n + 1) p = if ffind n p < n then ffind n p else if p n then n else n + 1 := by
  unfold ffind
  rw [List.range_succ, List.filter_append]
  rcases h : (List.range n).filter p with _ | ⟨a, l⟩
  · have hn : ¬ (List.headD [] n < n) := by simp
    rw [if_neg hn]
    cases hp : p n <;> simp [hp]
  · have ha : a ∈ (List.range n).filter p := by rw [h]; exact List.mem_cons_self
    have halt : a < n := List.mem_range.1 (List.mem_filter.1 ha).1
    simp [halt]

/-- **What `ffind` returns**: nothing below it satisfies `p`, it satisfies `p` when it is below
the bound, and it is at most the bound. -/
theorem ffind_spec (n : ℕ) (p : ℕ → Bool) :
    (∀ j < ffind n p, p j = false) ∧ (ffind n p < n → p (ffind n p) = true) ∧ ffind n p ≤ n := by
  induction n with
  | zero => simp [ffind]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [ffind_succ]
    by_cases hlt : ffind n p < n
    · rw [if_pos hlt]
      exact ⟨h1, fun _ => h2 hlt, by omega⟩
    · have heq : ffind n p = n := by omega
      rw [if_neg hlt]
      by_cases hp : p n = true
      · rw [if_pos hp]
        exact ⟨fun j hj => h1 j (by omega), fun _ => hp, by omega⟩
      · rw [if_neg hp]
        refine ⟨fun j hj => ?_, fun h => by omega, le_rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact h1 j (by omega)
        · simpa using hp

theorem ffind_le (n : ℕ) (p : ℕ → Bool) : ffind n p ≤ n := (ffind_spec n p).2.2

theorem ffind_min {n : ℕ} {p : ℕ → Bool} {j : ℕ} (hj : j < ffind n p) : p j = false :=
  (ffind_spec n p).1 j hj

theorem ffind_lt_of_exists {n : ℕ} {p : ℕ → Bool} (h : ∃ i < n, p i = true) : ffind n p < n := by
  obtain ⟨i, hi, hp⟩ := h
  by_contra hc
  have := ffind_min (n := n) (p := p) (j := i) (by omega)
  rw [hp] at this
  exact Bool.noConfusion this

theorem ffind_prop_of_exists {n : ℕ} {p : ℕ → Bool} (h : ∃ i < n, p i = true) :
    p (ffind n p) = true :=
  (ffind_spec n p).2.1 (ffind_lt_of_exists h)

theorem ffind_le_of {n : ℕ} {p : ℕ → Bool} {i : ℕ} (hi : i < n) (hp : p i = true) :
    ffind n p ≤ i := by
  by_contra hc
  have := ffind_min (n := n) (p := p) (j := i) (by omega)
  rw [hp] at this
  exact Bool.noConfusion this

/-- `ffind` is the least witness. -/
theorem ffind_eq {n : ℕ} {p : ℕ → Bool} {i : ℕ} (hi : i < n) (hp : p i = true)
    (hmin : ∀ j < i, p j = false) : ffind n p = i := by
  have hle := ffind_le_of hi hp
  have hlt : ffind n p < n := by omega
  have hpf := (ffind_spec n p).2.1 hlt
  by_contra hne
  have := hmin (ffind n p) (by omega)
  rw [hpf] at this
  exact Bool.noConfusion this

theorem ffind_congr {n : ℕ} {p q : ℕ → Bool} (h : ∀ i < n, p i = q i) : ffind n p = ffind n q := by
  unfold ffind
  congr 1
  refine List.filter_congr fun i hi => h i (List.mem_range.1 hi)

/-! ## `countBelow` -/

theorem countBelow_succ (n : ℕ) (p : ℕ → Bool) :
    countBelow (n + 1) p = countBelow n p + if p n then 1 else 0 := by
  unfold countBelow
  rw [List.range_succ, List.filter_append, List.length_append]
  cases hp : p n <;> simp [hp]

theorem countBelow_mono (p : ℕ → Bool) {a b : ℕ} (h : a ≤ b) : countBelow a p ≤ countBelow b p := by
  induction b with
  | zero => rw [Nat.le_zero.1 h]
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h) with h' | h'
    · rw [countBelow_succ]
      exact (ih (by omega)).trans (Nat.le_add_right _ _)
    · rw [h']

theorem countBelow_lt {p : ℕ → Bool} {a b : ℕ} (hab : a < b) (hp : p a = true) :
    countBelow a p < countBelow b p := by
  have h1 : countBelow (a + 1) p = countBelow a p + 1 := by rw [countBelow_succ, if_pos hp]
  have h2 := countBelow_mono p (show a + 1 ≤ b by omega)
  omega

/-- On the indices satisfying `p`, `countBelow · p` is injective. -/
theorem countBelow_inj {p : ℕ → Bool} {a b : ℕ} (ha : p a = true) (hb : p b = true)
    (h : countBelow a p = countBelow b p) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (Nat.ne_of_lt (countBelow_lt hab ha))
  · exact hab
  · exact absurd h.symm (Nat.ne_of_lt (countBelow_lt hab hb))

/-- Every count below the total is the count below some witness. -/
theorem exists_countBelow_eq {p : ℕ → Bool} {n i : ℕ} (hi : i < countBelow n p) :
    ∃ a < n, p a = true ∧ countBelow a p = i := by
  induction n with
  | zero => simp [countBelow] at hi
  | succ n ih =>
    rw [countBelow_succ] at hi
    by_cases hlt : i < countBelow n p
    · obtain ⟨a, ha, hp, hc⟩ := ih hlt
      exact ⟨a, by omega, hp, hc⟩
    · cases hp : p n
      · simp [hp] at hi; omega
      · simp [hp] at hi
        exact ⟨n, by omega, hp, by omega⟩

end Hardness.BhangaleKhot.Poly.FE
