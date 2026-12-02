import PCP.Dinur.LongCode.Tester
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Encoding source alphabet values as long-code inputs (Dinur, Section 7)

For the long-code assignment tester of Dinur's Section 7, each constraint `c(e) ⊆ S × S` over a
finite alphabet `S` becomes a Boolean predicate `ψ_e` on `s_e = 2·|S|` Boolean variables (the
encoded values of the two endpoints), the first step of Dinur's Definition 5.1. We use the
one-hot encoding `enc : S → (Fin |S| → Bool)`, which is injective. Its distance plays no role:
the composition soundness bound `listDecoder_unsat_lb` is derived from the per-edge rejection
bound alone.

`psiE rel` is the predicate `ψ_e`: a point of the `s_e`-bit cube splits into its left and right
`|S|`-bit halves, and `ψ_e` accepts iff both halves are the one-hot encodings of a pair in
`rel`. Its properties: `∃ a, ψ_e a = true ↔ rel.Nonempty` (`psiE_sat_iff`), and a point whose
decoded pair is not in `rel` is rejected (`psiE_eq_false_of_dec_not_mem`).
-/

namespace PCP.Dinur
section
namespace LongCode

open scoped BigOperators

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The number of encoding bits per source value: `|S|`. -/
abbrev nS (S : Type*) [Fintype S] : ℕ := Fintype.card S

/-- The combined circuit-variable count for an edge gadget: `2·|S|` (the two endpoints). -/
abbrev sE (S : Type*) [Fintype S] : ℕ := nS S + nS S

/-- The **one-hot encoding** `enc s : Fin |S| → Bool`, `true` exactly at position `s`. -/
noncomputable def enc (s : S) : Fin (nS S) → Bool :=
  fun i => decide (i = Fintype.equivFin S s)

omit [DecidableEq S] in
theorem enc_injective : Function.Injective (enc (S := S)) := by
  intro s t h
  have hi := congrFun h (Fintype.equivFin S s)
  simp only [enc, decide_eq_decide] at hi
  exact (Fintype.equivFin S).injective (hi.mp trivial)

/-- The decoder `dec : (Fin |S| → Bool) → S`: the value at some `true` position (chosen by
`Classical.choose`), or `Classical.arbitrary S` when no bit is set. On one-hot inputs it inverts
`enc` (`dec_enc`). -/
noncomputable def dec [Nonempty S] (a : Fin (nS S) → Bool) : S :=
  if h : ∃ i, a i = true then (Fintype.equivFin S).symm (Classical.choose h)
  else Classical.arbitrary S

omit [DecidableEq S] in
theorem dec_enc [Nonempty S] (s : S) : dec (enc s) = s := by
  have hex : ∃ i, enc s i = true := ⟨Fintype.equivFin S s, by simp [enc]⟩
  have hch : Classical.choose hex = Fintype.equivFin S s := by
    have h := Classical.choose_spec hex
    change decide (Classical.choose hex = Fintype.equivFin S s) = true at h
    exact decide_eq_true_eq.mp h
  have hd : dec (enc s) = (Fintype.equivFin S).symm (Classical.choose hex) := dite_eq_left hex
  rw [hd]
  exact (Equiv.symm_apply_eq _).mpr hch

/-! ### The per-edge predicate `ψ_e` -/

/-- Split a point of the `s_e`-bit cube into its left `|S|`-bit half (the `u`-endpoint). -/
noncomputable def leftBits (a : Fin (sE S) → Bool) : Fin (nS S) → Bool :=
  fun i => a (finSumFinEquiv (Sum.inl i))

/-- Split a point of the `s_e`-bit cube into its right `|S|`-bit half (the `v`-endpoint). -/
noncomputable def rightBits (a : Fin (sE S) → Bool) : Fin (nS S) → Bool :=
  fun i => a (finSumFinEquiv (Sum.inr i))

/-- **The robustized predicate** `ψ_e` (Definition 5.1, step 1): accept `a` iff its two halves
are the one-hot encodings of a pair in `rel`. -/
noncomputable def psiE (rel : Finset (S × S)) : LongCodeInput (sE S) := by
  classical
  exact fun a => decide (∃ p ∈ rel, leftBits a = enc p.1 ∧ rightBits a = enc p.2)

omit [DecidableEq S] in
/-- `ψ_e` is satisfiable iff the local constraint `rel` is nonempty. -/
theorem psiE_sat_iff [Nonempty S] (rel : Finset (S × S)) :
    (∃ a : Fin (sE S) → Bool, psiE rel a = true) ↔ rel.Nonempty := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    simp only [psiE, decide_eq_true_eq] at ha
    obtain ⟨p, hp, _, _⟩ := ha
    exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩
    -- build the point whose halves are `enc p.1`, `enc p.2`
    refine ⟨fun k => Sum.elim (fun i => enc p.1 i) (fun i => enc p.2 i)
        (finSumFinEquiv.symm k), ?_⟩
    simp only [psiE, decide_eq_true_eq]
    refine ⟨p, hp, ?_, ?_⟩
    · funext i
      simp only [leftBits]
      rw [Equiv.symm_apply_apply, Sum.elim_inl]
    · funext i
      simp only [rightBits]
      rw [Equiv.symm_apply_apply, Sum.elim_inr]

omit [DecidableEq S] in
/-- If the decoded pair of a point is not in `rel`, then `ψ_e` rejects the point. -/
theorem psiE_eq_false_of_dec_not_mem [Nonempty S] (rel : Finset (S × S))
    (a : Fin (sE S) → Bool)
    (hdec : (dec (leftBits a), dec (rightBits a)) ∉ rel) :
    psiE rel a = false := by
  classical
  simp only [psiE, decide_eq_false_iff_not]
  rintro ⟨p, hp, hl, hr⟩
  apply hdec
  rw [hl, hr, dec_enc, dec_enc]
  exact hp

end LongCode
end
end PCP.Dinur
