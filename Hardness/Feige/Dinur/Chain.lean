import Hardness.Feige.Dinur.ListCNF

/-!
# Splitting a long clause into three-literal clauses

A clause on `M ≥ 4` literals `lit 0, ..., lit (M-1)` becomes `M - 2` three-literal clauses using
the `M - 3` fresh variables `aux 0, ..., aux (M-4)`:

`(l0 ∨ l1 ∨ a0)`, `(¬a(s-1) ∨ l(s+1) ∨ a s)`, ..., `(¬a(M-4) ∨ l(M-2) ∨ l(M-1))`.

An assignment violating every literal violates some chain clause whatever it gives the
auxiliaries (`chain_rejects`); an assignment satisfying some literal satisfies the whole chain
once `aux s` is set to whether some literal `lit j` with `j ≥ s + 2` is satisfied
(`chain_accepts`).
-/

noncomputable section

namespace Hardness.Feige.DinurCNF

/-- The `s`-th chain clause, for `s < M - 2`: its literals are `lit 0` (if `s = 0`) or
`¬aux (s-1)`, then `lit (s+1)`, then `lit (M-1)` (if `s = M - 3`) or `aux s`. -/
def chainClause (lit : ℕ → ℕ × Bool) (aux : ℕ → ℕ) (M s : ℕ) : Cl :=
  Cl.mk3 (if s = 0 then lit 0 else (aux (s - 1), false)) (lit (s + 1))
    (if s = M - 3 then lit (M - 1) else (aux s, true))

section

variable (lit : ℕ → ℕ × Bool) (aux : ℕ → ℕ) (τ : ℕ → Bool)

/-- If `τ` falsifies all `M ≥ 4` literals, it falsifies some chain clause, whatever its values
on the auxiliary variables. -/
theorem chain_rejects (M : ℕ) (hM : 4 ≤ M) (hl : ∀ ℓ < M, τ (lit ℓ).1 ≠ (lit ℓ).2) :
    ∃ s < M - 2, ¬ Cl.Sat τ (chainClause lit aux M s) := by
  by_contra h
  push Not at h
  have hall : ∀ s, s < M - 3 → τ (aux s) = true := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro hs
      have h1 := h s (by omega)
      rw [chainClause, Cl.sat_mk3] at h1
      have hl1 := hl (s + 1) (by omega)
      have hne : s ≠ M - 3 := by omega
      simp only [hne, if_false] at h1
      rcases h1 with h1 | h1 | h1
      · by_cases h0 : s = 0
        · subst h0
          simp only [if_true] at h1
          exact absurd h1 (hl 0 (by omega))
        · simp only [h0, if_false] at h1
          have := ih (s - 1) (by omega) (by omega)
          rw [h1] at this
          exact absurd this (by simp)
      · exact absurd h1 hl1
      · exact h1
  have h1 := h (M - 3) (by omega)
  rw [chainClause, Cl.sat_mk3] at h1
  simp only [if_true] at h1
  rcases h1 with h1 | h1 | h1
  · have h0 : M - 3 ≠ 0 := by omega
    simp only [h0, if_false] at h1
    have := hall (M - 3 - 1) (by omega)
    rw [h1] at this
    exact absurd this (by simp)
  · exact hl _ (by omega) h1
  · exact hl _ (by omega) h1

/-- If `τ` satisfies some literal and sets each `aux s` (`s < M - 3`) to whether some literal
`lit j` with `s + 2 ≤ j < M` is satisfied, then `τ` satisfies every chain clause. -/
theorem chain_accepts (M : ℕ) (hM : 4 ≤ M)
    (hex : ∃ j < M, τ (lit j).1 = (lit j).2)
    (haux : ∀ s < M - 3, τ (aux s) = true ↔
      ∃ j, s + 2 ≤ j ∧ j < M ∧ τ (lit j).1 = (lit j).2) :
    ∀ s < M - 2, Cl.Sat τ (chainClause lit aux M s) := by
  intro s hs
  rw [chainClause, Cl.sat_mk3]
  by_cases h3 : s = M - 3
  · have h0 : M - 3 ≠ 0 := by omega
    simp only [h3, if_true, h0, if_false]
    by_cases hA : τ (aux (M - 3 - 1)) = true
    · obtain ⟨j, hj1, hj2, hj3⟩ := (haux _ (by omega)).1 hA
      by_cases hj : j = M - 3 + 1
      · subst hj; right; left; exact hj3
      · have : j = M - 1 := by omega
        subst this; right; right; exact hj3
    · left; simpa using hA
  · have h3' : s < M - 3 := by omega
    simp only [h3, if_false]
    by_cases h0 : s = 0
    · subst h0
      simp only [if_true]
      by_cases hl0 : τ (lit 0).1 = (lit 0).2
      · left; exact hl0
      by_cases hl1 : τ (lit (0 + 1)).1 = (lit (0 + 1)).2
      · right; left; exact hl1
      right; right
      refine (haux 0 h3').2 ?_
      obtain ⟨j, hj, hj'⟩ := hex
      refine ⟨j, ?_, hj, hj'⟩
      by_contra hj2
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · exact hl0 hj'
      · exact hl1 hj'
    · simp only [h0, if_false]
      by_cases hA : τ (aux (s - 1)) = true
      · obtain ⟨j, hj1, hj2, hj3⟩ := (haux _ (by omega)).1 hA
        by_cases hj : j = s + 1
        · subst hj; right; left; exact hj3
        · right; right
          exact (haux s h3').2 ⟨j, by omega, hj2, hj3⟩
      · left; simpa using hA

/-- Every variable of a chain clause is the variable of one of the `M` literals or one of the
`M - 3` auxiliaries. -/
theorem chainClause_var (lit : ℕ → ℕ × Bool) (aux : ℕ → ℕ) (M s : ℕ) (hs : s < M - 2)
    (i : Fin 3) :
    (∃ ℓ < M, (lit ℓ).1 = (chainClause lit aux M s i).1) ∨
      ∃ t < M - 3, aux t = (chainClause lit aux M s i).1 := by
  fin_cases i
  · by_cases h : s = 0
    · left; exact ⟨0, by omega, by simp [chainClause, Cl.mk3, h]⟩
    · right; exact ⟨s - 1, by omega, by simp [chainClause, Cl.mk3, h]⟩
  · left; exact ⟨s + 1, by omega, by simp [chainClause, Cl.mk3]⟩
  · by_cases h : s = M - 3
    · left; exact ⟨M - 1, by omega, by simp [chainClause, Cl.mk3, h]⟩
    · right; exact ⟨s, by omega, by simp [chainClause, Cl.mk3, h]⟩

end

end Hardness.Feige.DinurCNF

end
