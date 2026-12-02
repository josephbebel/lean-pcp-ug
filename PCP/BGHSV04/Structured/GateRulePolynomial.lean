import PCP.BGHSV04.Structured.Interpolation

/-!
# §6.2: finite-grid arithmetization of the gate rule

In the paper the gate coordinate and the three assignment coordinates range over different finite
sets of field elements. This file keeps the two sets separate and builds the 4-variate polynomial
used for `ψ₁` as a sum of products of one-variable Lagrange factors (`gateRuleInterpolate`). It
proves that the polynomial takes the prescribed values on the grid (`eval_gateRuleInterpolate`)
and bounds its degree in each variable (`degreeOf_gateRuleInterpolate`).
-/

namespace PCP.BGHSV04
section

open scoped BigOperators

noncomputable section

/-- The grid point of `F^4` for gate `t` and assignments `a`, `a0`, `a1`: the embedded gate,
followed by the three embedded assignments. -/
def gateRulePoint {F : Type*} {G B : Type*}
    (gateNodes : G → F) (assignmentNodes : B → F)
    (t : G) (a a0 a1 : B) : Fin 4 → F := fun i =>
  if i = 0 then gateNodes t
  else if i = 1 then assignmentNodes a
  else if i = 2 then assignmentNodes a0
  else assignmentNodes a1

/-- The Lagrange interpolant on the finite grid `gateNodes(G) × assignmentNodes(B)^3` of a gate rule
`rule : G → B → B → B → F`. -/
def gateRuleInterpolate {F : Type*} [Field F]
    {G B : Type*} [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    (gateNodes : G → F) (assignmentNodes : B → F)
    (rule : G → B → B → B → F) : MvPolynomial (Fin 4) F :=
  ∑ t : G, ∑ a : B, ∑ a0 : B, ∑ a1 : B,
    MvPolynomial.C (rule t a a0 a1) *
      mvLagrangeBasis 0 gateNodes t *
      mvLagrangeBasis 1 assignmentNodes a *
      mvLagrangeBasis 2 assignmentNodes a0 *
      mvLagrangeBasis 3 assignmentNodes a1

/-- When both node maps are injective, the gate-rule interpolant takes the value
`rule t a a0 a1` at the grid point of `(t, a, a0, a1)`. -/
theorem eval_gateRuleInterpolate
    {F : Type*} [Field F]
    {G B : Type*} [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    (gateNodes : G → F) (assignmentNodes : B → F)
    (hgate : Set.InjOn gateNodes (Set.univ : Set G))
    (hassign : Set.InjOn assignmentNodes (Set.univ : Set B))
    (rule : G → B → B → B → F) (t : G) (a a0 a1 : B) :
    MvPolynomial.aeval (gateRulePoint gateNodes assignmentNodes t a a0 a1)
        (gateRuleInterpolate gateNodes assignmentNodes rule) = rule t a a0 a1 := by
  classical
  have hterm (t' : G) (a' a0' a1' : B) :
      MvPolynomial.aeval (gateRulePoint gateNodes assignmentNodes t a a0 a1)
          (MvPolynomial.C (rule t' a' a0' a1') *
            mvLagrangeBasis 0 gateNodes t' *
            mvLagrangeBasis 1 assignmentNodes a' *
            mvLagrangeBasis 2 assignmentNodes a0' *
            mvLagrangeBasis 3 assignmentNodes a1') =
        rule t' a' a0' a1' *
          (if t' = t then 1 else 0) *
          (if a' = a then 1 else 0) *
          (if a0' = a0 then 1 else 0) *
          (if a1' = a1 then 1 else 0) := by
    simp only [map_mul, MvPolynomial.aeval_C]
    rw [mvLagrangeBasis_eval 0 gateNodes t' hgate _ t]
    · rw [mvLagrangeBasis_eval 1 assignmentNodes a' hassign _ a]
      · rw [mvLagrangeBasis_eval 2 assignmentNodes a0' hassign _ a0]
        · rw [mvLagrangeBasis_eval 3 assignmentNodes a1' hassign _ a1]
          · simp
          · simp [gateRulePoint]
        · simp [gateRulePoint]
      · simp [gateRulePoint]
    · simp [gateRulePoint]
  rw [gateRuleInterpolate, map_sum]
  simp only [map_sum]
  simp_rw [hterm]
  rw [Finset.sum_eq_single t]
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a0]
      · rw [Finset.sum_eq_single a1]
        · simp
        · intro b hb hne
          simp [hne]
        · simp
      · intro b hb hne
        simp [hne]
      · simp
    · intro b hb hne
      simp [hne]
    · simp
  · intro b hb hne
    simp [hne]
  · simp

theorem degreeOf_sum_le_of_forall
    {F : Type*} [CommSemiring F] {σ α : Type*} [Fintype α]
    (i : σ) (p : α → MvPolynomial σ F) (bound : ℕ)
    (hp : ∀ a, MvPolynomial.degreeOf i (p a) ≤ bound) :
    MvPolynomial.degreeOf i (∑ a : α, p a) ≤ bound := by
  classical
  calc
    _ ≤ (Finset.univ : Finset α).sup (fun a => MvPolynomial.degreeOf i (p a)) := by
      simpa using MvPolynomial.degreeOf_sum_le i Finset.univ p
    _ ≤ bound := Finset.sup_le fun a ha => hp a

/-- The gate-rule interpolant has degree at most `|G| - 1` in the gate variable and at most
`|B| - 1` in each assignment variable. -/
theorem degreeOf_gateRuleInterpolate
    {F : Type*} [Field F]
    {G B : Type*} [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    (gateNodes : G → F) (assignmentNodes : B → F)
    (rule : G → B → B → B → F) (i : Fin 4) :
    MvPolynomial.degreeOf i (gateRuleInterpolate gateNodes assignmentNodes rule) ≤
      if i = 0 then Fintype.card G - 1 else Fintype.card B - 1 := by
  classical
  have hprod (c : F) (p0 p1 p2 p3 : MvPolynomial (Fin 4) F) :
      MvPolynomial.degreeOf i (MvPolynomial.C c * p0 * p1 * p2 * p3) ≤
        MvPolynomial.degreeOf i p0 + MvPolynomial.degreeOf i p1 +
          MvPolynomial.degreeOf i p2 + MvPolynomial.degreeOf i p3 := by
    calc
      _ ≤ MvPolynomial.degreeOf i (MvPolynomial.C c * p0 * p1 * p2) +
          MvPolynomial.degreeOf i p3 := MvPolynomial.degreeOf_mul_le i _ _
      _ ≤ (MvPolynomial.degreeOf i (MvPolynomial.C c * p0 * p1) +
            MvPolynomial.degreeOf i p2) + MvPolynomial.degreeOf i p3 := by
        gcongr
        exact MvPolynomial.degreeOf_mul_le i _ _
      _ ≤ ((MvPolynomial.degreeOf i (MvPolynomial.C c * p0) +
              MvPolynomial.degreeOf i p1) + MvPolynomial.degreeOf i p2) +
            MvPolynomial.degreeOf i p3 := by
        gcongr
        exact MvPolynomial.degreeOf_mul_le i _ _
      _ ≤ ((MvPolynomial.degreeOf i p0 + MvPolynomial.degreeOf i p1) +
              MvPolynomial.degreeOf i p2) + MvPolynomial.degreeOf i p3 := by
        gcongr
        exact MvPolynomial.degreeOf_C_mul_le _ _ _
      _ = MvPolynomial.degreeOf i p0 + MvPolynomial.degreeOf i p1 +
          MvPolynomial.degreeOf i p2 + MvPolynomial.degreeOf i p3 := by
        simp [add_assoc]
  have hdeg0 (t : G) :
      MvPolynomial.degreeOf i (mvLagrangeBasis 0 gateNodes t) ≤
        if i = 0 then Fintype.card G - 1 else 0 := by
    by_cases hi : i = 0
    · subst i
      exact degree_mvLagrangeBasis _ _ _
    · simpa [hi] using (degree_mvLagrangeBasis_of_ne i 0 gateNodes t hi)
  have hdeg1 (a : B) :
      MvPolynomial.degreeOf i (mvLagrangeBasis 1 assignmentNodes a) ≤
        if i = 1 then Fintype.card B - 1 else 0 := by
    by_cases hi : i = 1
    · subst i
      exact degree_mvLagrangeBasis _ _ _
    · simpa [hi] using (degree_mvLagrangeBasis_of_ne i 1 assignmentNodes a hi)
  have hdeg2 (a : B) :
      MvPolynomial.degreeOf i (mvLagrangeBasis 2 assignmentNodes a) ≤
        if i = 2 then Fintype.card B - 1 else 0 := by
    by_cases hi : i = 2
    · subst i
      exact degree_mvLagrangeBasis _ _ _
    · simpa [hi] using (degree_mvLagrangeBasis_of_ne i 2 assignmentNodes a hi)
  have hdeg3 (a : B) :
      MvPolynomial.degreeOf i (mvLagrangeBasis 3 assignmentNodes a) ≤
        if i = 3 then Fintype.card B - 1 else 0 := by
    by_cases hi : i = 3
    · subst i
      exact degree_mvLagrangeBasis _ _ _
    · simpa [hi] using (degree_mvLagrangeBasis_of_ne i 3 assignmentNodes a hi)
  have hterm (t : G) (a a0 a1 : B) :
      MvPolynomial.degreeOf i
          (MvPolynomial.C (rule t a a0 a1) *
            mvLagrangeBasis 0 gateNodes t *
            mvLagrangeBasis 1 assignmentNodes a *
            mvLagrangeBasis 2 assignmentNodes a0 *
            mvLagrangeBasis 3 assignmentNodes a1) ≤
        if i = 0 then Fintype.card G - 1 else Fintype.card B - 1 := by
    calc
      _ ≤ (if i = 0 then Fintype.card G - 1 else 0) +
          (if i = 1 then Fintype.card B - 1 else 0) +
          (if i = 2 then Fintype.card B - 1 else 0) +
          (if i = 3 then Fintype.card B - 1 else 0) := by
        apply le_trans (hprod (rule t a a0 a1) _ _ _ _)
        gcongr
        · exact hdeg0 t
        · exact hdeg1 a
        · exact hdeg2 a0
        · exact hdeg3 a1
      _ ≤ if i = 0 then Fintype.card G - 1 else Fintype.card B - 1 := by
        fin_cases i <;> simp
  rw [gateRuleInterpolate]
  apply degreeOf_sum_le_of_forall
  intro t
  apply degreeOf_sum_le_of_forall
  intro a
  apply degreeOf_sum_le_of_forall
  intro a0
  apply degreeOf_sum_le_of_forall
  intro a1
  exact hterm t a a0 a1

end

end
end PCP.BGHSV04
