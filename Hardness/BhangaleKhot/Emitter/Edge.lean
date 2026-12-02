import Hardness.BhangaleKhot.Emitter.Tuple
import UniqueGames.DKKMS.Reduction.FoldedGame

/-!
# The restriction named by a restriction code

The first step towards identifying edge slots with the folded game's valid good edges (done in
`Hardness.BhangaleKhot.Emitter.EdgeMap` and `Hardness.BhangaleKhot.Emitter.Surj`). For a valid
tuple index `t`, `jOf` gives the position of an equation in the tuple, and `pOf r` is the
restriction named by the restriction code `r`: digit `rdig r j` keeps the `j`-th equation (`0`)
or singles out its variable `rdig r j - 1`. The restriction is valid (`validRestriction_pOf`) and
its kept variables are `Vset` (`restrVars_pOf`).
-/

noncomputable section

namespace Hardness.BhangaleKhot.Poly.FE

open UniqueGames.DKKMS UniqueGames.DKKMS.ThreeLin

open scoped BigOperators

/-! ## Congruence in the tuple index -/

section Congr

variable {I : BundledThreeLin} {k : ℕ} (hk : 0 < k)

theorem μ_congr {t t' : ℕ} (h : t = t') (ht : validT I k t = true) (ht' : validT I k t' = true) :
    μ hk ht = μ hk ht' := by
  subst h; rfl

theorem Uof_congr {t t' : ℕ} (h : t = t') (ht : validT I k t = true) (ht' : validT I k t' = true) :
    Uof hk ht = Uof hk ht' := by
  subst h; rfl

end Congr

/-! ## The restriction of a restriction code -/

section Restriction

variable {I : BundledThreeLin} {k : ℕ} (hk : 0 < k) {t : ℕ} (ht : validT I k t = true)

/-- The position `j < k` of the equation `e` in the tuple with index `t` (`k` if it does not
occur). -/
def jOf (I : BundledThreeLin) (k t : ℕ) (e : Fin I.m) : ℕ :=
  ffind k fun j => decide (eqOf I t j = e)

include hk ht

theorem jOf_spec {e : Fin I.m} (he : e ∈ Uof hk ht) :
    jOf I k t e < k ∧ eqF (m_pos_of_validT hk ht) t (jOf I k t e) = e := by
  obtain ⟨j, hj, rfl⟩ := (mem_Uof hk ht).1 he
  have hex : ∃ i < k, decide (eqOf I t i = (eqF (m_pos_of_validT hk ht) t j : ℕ)) = true :=
    ⟨j, hj, by simp [eqF]⟩
  have hlt := ffind_lt_of_exists hex
  have hp := ffind_prop_of_exists hex
  simp only [decide_eq_true_eq] at hp
  exact ⟨hlt, Fin.ext hp⟩

theorem jOf_eqF {j : ℕ} (hj : j < k) : jOf I k t (eqF (m_pos_of_validT hk ht) t j) = j := by
  have h := jOf_spec hk ht ((mem_Uof hk ht).2 ⟨j, hj, rfl⟩)
  exact eqOf_inj ht h.1 hj (congrArg Fin.val h.2)

theorem rdig_lt (r j : ℕ) : rdig r j < 4 := Nat.mod_lt _ (by norm_num)

theorem slot_lt {j : ℕ} (hj : j < k) (r : ℕ) : 3 * j + (rdig r j - 1) < 3 * k := by
  have := rdig_lt hk ht r j
  omega

/-- The restriction named by the restriction code `r`: an equation `e` of the tuple is kept
(`none`) when its digit `rdig r (jOf e)` is `0`, and otherwise its variable in slot
`rdig r (jOf e) - 1` is singled out. -/
def pOf (r : ℕ) : ∀ e ∈ Uof hk ht, Option (Fin I.n) := fun e he =>
  if rdig r (jOf I k t e) = 0 then none
  else some (μ hk ht ⟨3 * jOf I k t e + (rdig r (jOf I k t e) - 1),
    slot_lt hk ht (jOf_spec hk ht he).1 r⟩)

theorem pOf_eqF (r : ℕ) {j : ℕ} (hj : j < k) (he : eqF (m_pos_of_validT hk ht) t j ∈ Uof hk ht) :
    pOf hk ht r _ he = if rdig r j = 0 then none
      else some (μ hk ht ⟨3 * j + (rdig r j - 1), slot_lt hk ht hj r⟩) := by
  unfold pOf
  have h := jOf_eqF hk ht hj
  split_ifs with h1 h2 h2
  · rfl
  · rw [h] at h1; exact absurd h1 h2
  · rw [h] at h1; exact absurd h2 h1
  · congr 2
    apply Fin.ext
    simp only [h]

/-- The restriction is valid: every singled-out variable belongs to its equation. -/
theorem validRestriction_pOf (r : ℕ) :
    I.inst.ValidRestriction (Uof hk ht) (toRestriction (Uof hk ht) (pOf hk ht r)) := by
  intro e he i hi
  rw [toRestriction_mem he] at hi
  obtain ⟨hj, hej⟩ := jOf_spec hk ht he
  unfold pOf at hi
  split_ifs at hi with h0
  rw [Option.some_inj] at hi
  subst hi
  have hm := (mem_vars_eqF hk ht hj (μ hk ht ⟨3 * jOf I k t e + (rdig r (jOf I k t e) - 1),
    slot_lt hk ht hj r⟩)).2 ⟨_, by have := rdig_lt hk ht r (jOf I k t e); simp only; omega, rfl⟩
  rwa [hej] at hm

/-- **The kept variables are `Vset`.** -/
theorem restrVars_pOf (r : ℕ) :
    restrVars I.inst (Uof hk ht) (pOf hk ht r) = Vset hk ht r := by
  ext i
  rw [restrVars, mem_restrictVars, mem_Vset]
  constructor
  · rintro ⟨e, he, hi⟩
    obtain ⟨hj, hej⟩ := jOf_spec hk ht he
    unfold keptVars at hi
    rw [toRestriction_mem he] at hi
    unfold pOf at hi
    split_ifs at hi with h0
    · simp only [Option.elim] at hi
      rw [← hej] at hi
      obtain ⟨s, hs, rfl⟩ := (mem_vars_eqF hk ht hj i).1 hi
      refine ⟨s, Or.inl ?_, rfl⟩
      rw [hs]; exact h0
    · simp only [Option.elim, Finset.mem_singleton] at hi
      subst hi
      refine ⟨_, Or.inr ?_, rfl⟩
      have := rdig_lt hk ht r (jOf I k t e)
      simp only
      have h1 : (3 * jOf I k t e + (rdig r (jOf I k t e) - 1)) / 3 = jOf I k t e := by omega
      have h2 : (3 * jOf I k t e + (rdig r (jOf I k t e) - 1)) % 3 = rdig r (jOf I k t e) - 1 := by
        omega
      rw [h1, h2]
      omega
  · rintro ⟨s, hs, rfl⟩
    have hj : (s : ℕ) / 3 < k := by have := s.2; omega
    have he : eqF (m_pos_of_validT hk ht) t ((s : ℕ) / 3) ∈ Uof hk ht :=
      (mem_Uof hk ht).2 ⟨_, hj, rfl⟩
    refine ⟨_, he, ?_⟩
    unfold keptVars
    rw [toRestriction_mem he, pOf_eqF hk ht r hj he]
    rcases hs with hs | hs
    · rw [if_pos hs]
      simp only [Option.elim]
      exact (mem_vars_eqF hk ht hj _).2 ⟨s, rfl, rfl⟩
    · have hne : rdig r ((s : ℕ) / 3) ≠ 0 := by omega
      rw [if_neg hne]
      simp only [Option.elim, Finset.mem_singleton]
      congr 1
      apply Fin.ext
      simp only
      omega

end Restriction

end Hardness.BhangaleKhot.Poly.FE
