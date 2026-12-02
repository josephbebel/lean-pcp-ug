import PCP.BGHSV04.Common.AllGood.CorrectedCktSAT
import PCP.RobustLTC.Proximity

/-!
# Closest bounded-degree polynomials and the negated alternatives of Lemma 8.8

In the all-good case of Lemma 8.8 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs
of Proximity, Shorter PCPs and Applications to Coding*, each field-valued proof table is replaced
by a closest polynomial of bounded total degree. The set of such polynomials has no `Fintype`
instance, but their evaluation tables form a subset of the finite space of functions
`F^m → F`, so `PCP.RobustLTC.Proximity.exists_closest_word` gives a closest table together with a
polynomial witness (`exists_closest_boundedMvPolynomial_eval`).

The remaining lemmas turn the negation of each alternative of Lemma 8.8 (identity,
zero-propagation, edge) into the corresponding identity for the close polynomials
(`terminalPolynomial_eval_eq_zero_of_not_identityAlternative`,
`zeroPropagationEquation_of_not_zeroAlternative`, `edgeIdentity_of_not_edgeAlternative`).
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC

noncomputable section

/-- Every table `g : F^m → F` has a closest polynomial of total degree `≤ d`: some such `P`
attains the distance from `g` to the code of degree-`≤ d` evaluation tables. -/
theorem exists_closest_boundedMvPolynomial_eval
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d : ℕ} (g : (Fin m → F) → F) :
    ∃ P : MvPolynomial (Fin m) F, P.totalDegree ≤ d ∧
      distanceToCode
          {v : (Fin m → F) → F |
            ∃ Q : MvPolynomial (Fin m) F,
              Q.totalDegree ≤ d ∧
                v = fun x => MvPolynomial.eval x Q} g =
        relativeDistance g (fun x => MvPolynomial.eval x P) := by
  let C : Set ((Fin m → F) → F) :=
    {v | ∃ Q : MvPolynomial (Fin m) F,
      Q.totalDegree ≤ d ∧ v = fun x => MvPolynomial.eval x Q}
  have hC : C.Nonempty := by
    refine ⟨fun _ => 0, ?_⟩
    exact ⟨0, by simp⟩
  obtain ⟨c, hc, hmin⟩ :=
    PCP.RobustLTC.Proximity.exists_closest_word (C := C) (r := g) hC
  rcases hc with ⟨P, hPdeg, hPc⟩
  refine ⟨P, hPdeg, ?_⟩
  rw [hmin]
  simp only [hPc]

/-- If `g` is at distance `< ε` from the code of degree-`≤ d` evaluation tables, some polynomial
of total degree `≤ d` is `ε`-close to `g`. -/
theorem exists_boundedMvPolynomial_eval_of_distanceToCode_lt
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d : ℕ} (g : (Fin m → F) → F) {ε : ℝ}
    (hclose :
      distanceToCode
          {v : (Fin m → F) → F |
            ∃ Q : MvPolynomial (Fin m) F,
              Q.totalDegree ≤ d ∧
                v = fun x => MvPolynomial.eval x Q} g < ε) :
    ∃ P : MvPolynomial (Fin m) F, P.totalDegree ≤ d ∧
      relativeDistance g (fun x => MvPolynomial.eval x P) < ε := by
  rcases exists_closest_boundedMvPolynomial_eval g with ⟨P, hPdeg, hmin⟩
  refine ⟨P, hPdeg, ?_⟩
  rw [← hmin]
  exact hclose

/-- Negated identity alternative: if every table `actual i b` is `ε`-close to `P i b` and no
`P i b` is both `ε`-close to its table and nonzero somewhere, then every `P i b` vanishes
identically. -/
theorem terminalPolynomial_eval_eq_zero_of_not_identityAlternative
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l m : ℕ}
    (actual : Fin l → Fin 2 → (Fin m → F) → F)
    (P : Fin l → Fin 2 → MvPolynomial (Fin m) F)
    {ε : ℝ}
    (hclose : ∀ i b,
      relativeDistance (actual i b)
          (fun x => MvPolynomial.eval x (P i b)) < ε)
    (hnot : ¬ ∃ i b,
      relativeDistance (actual i b)
          (fun x => MvPolynomial.eval x (P i b)) ≤ ε ∧
        ∃ x, MvPolynomial.eval x (P i b) ≠ 0) :
    ∀ i b x, MvPolynomial.eval x (P i b) = 0 := by
  intro i b x
  by_contra hne
  apply hnot
  exact ⟨i, b, le_of_lt (hclose i b), x, hne⟩

/-- Negated zero-propagation alternative: if every table is `ε`-close to its polynomial and no
consecutive pair of `ε`-close polynomials violates `zeroPropagationEquation`, then every
consecutive pair satisfies it. -/
theorem zeroPropagationEquation_of_not_zeroAlternative
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l m h : ℕ}
    (nodes : Fin h → F)
    (actual : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (P : Fin l → Fin (m + 1) → Fin 2 → MvPolynomial (Fin m) F)
    {ε : ℝ}
    (hclose : ∀ i j b,
      relativeDistance (actual i j b)
          (fun x => MvPolynomial.eval x (P i j b)) < ε)
    (hnot : ¬ ∃ i j b,
      relativeDistance (actual i j.succ b)
          (fun x => MvPolynomial.eval x (P i j.succ b)) ≤ ε ∧
        relativeDistance (actual i j.castSucc b)
          (fun x => MvPolynomial.eval x (P i j.castSucc b)) ≤ ε ∧
        ¬ zeroPropagationEquation nodes j
          (fun x => MvPolynomial.eval x (P i j.castSucc b))
          (fun x => MvPolynomial.eval x (P i j.succ b))) :
    ∀ i j b, zeroPropagationEquation nodes j
      (fun x => MvPolynomial.eval x (P i j.castSucc b))
      (fun x => MvPolynomial.eval x (P i j.succ b)) := by
  intro i j b
  by_contra hEquation
  apply hnot
  exact ⟨i, j, b, le_of_lt (hclose i j.succ b),
    le_of_lt (hclose i j.castSucc b), hEquation⟩

/-- Negated edge alternative: if every table is `ε`-close to its polynomial and no layer `i` with
`ε`-close tables has `(P i 0, P i 1) ≠ edgeTarget i` somewhere, then
`(P i 0, P i 1) = edgeTarget i` at every point for every layer. -/
theorem edgeIdentity_of_not_edgeAlternative
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l m : ℕ}
    (actualP : Fin l → Fin 2 → (Fin m → F) → F)
    (actualA : Fin l → (Fin m → F) → F)
    (P : Fin l → Fin 2 → MvPolynomial (Fin m) F)
    (A : Fin l → MvPolynomial (Fin m) F)
    (nextLayer : Fin l → Fin l)
    (edgeTarget : Fin l → (Fin m → F) → F × F)
    {ε : ℝ}
    (hcloseP : ∀ i b,
      relativeDistance (actualP i b)
          (fun x => MvPolynomial.eval x (P i b)) < ε)
    (hcloseA : ∀ i,
      relativeDistance (actualA i)
          (fun x => MvPolynomial.eval x (A i)) < ε)
    (hnot : ¬ ∃ i,
      relativeDistance (actualP i 0)
          (fun x => MvPolynomial.eval x (P i 0)) ≤ ε ∧
        relativeDistance (actualP i 1)
          (fun x => MvPolynomial.eval x (P i 1)) ≤ ε ∧
        relativeDistance (actualA i)
          (fun x => MvPolynomial.eval x (A i)) ≤ ε ∧
        relativeDistance (actualA (nextLayer i))
          (fun x => MvPolynomial.eval x (A (nextLayer i))) ≤ ε ∧
        ¬ ∀ x,
          (MvPolynomial.eval x (P i 0), MvPolynomial.eval x (P i 1)) =
            edgeTarget i x) :
    ∀ i x,
      (MvPolynomial.eval x (P i 0), MvPolynomial.eval x (P i 1)) =
        edgeTarget i x := by
  intro i x
  by_contra hx
  apply hnot
  refine ⟨i, le_of_lt (hcloseP i 0), le_of_lt (hcloseP i 1),
    le_of_lt (hcloseA i), le_of_lt (hcloseA (nextLayer i)), ?_⟩
  intro hall
  exact hx (hall x)

end

end
end PCP.BGHSV04
