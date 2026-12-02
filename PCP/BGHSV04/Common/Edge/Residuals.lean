import Mathlib.RingTheory.Polynomial.Basic
import PCP.BGHSV04.Structured.CktSATProximity

/-!
# The edge residual polynomials

This file computes the two edge residuals of the Structured-CktSAT constraints when the corrected
tables are univariate polynomials on each layer. The AS-CktSAT constraint value is the pair of
edge rules applied to `A` (`structuredASConstraintValue_eq_structuredEdgeRules`); substituting the
line polynomials gives explicit residuals `r₀`, `r₁` (`structuredEdge_residualPolynomial_eval`)
with degree bounds (`structuredEdge_residualPolynomial_natDegree_le`); and if the edge identity
fails at some point of layer `i`, one of `r₀ i`, `r₁ i` is nonzero
(`structuredEdge_nonzero_residual_of_not_edgeCode_at`). The degree parameters and the case split
on the edge alternative are left to the callers.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree

noncomputable section

/-- The AS-CktSAT constraint value at `(i, x)` is the pair of edge rules `structuredEdgeRule₀`,
`structuredEdgeRule₁` applied to the values of `assignmentPolynomial i` at `x` and of the
successor layer's polynomial at `x` and at the structured neighbour of `x`. -/
theorem structuredASConstraintValue_eq_structuredEdgeRules
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial assignmentPolynomial : Fin l → MvPolynomial (Fin m) F)
    (i : Fin l) (x : Fin m → F) :
    structuredASConstraintValue basis hh4 hhf hm hhh hl
        psi1 gatePolynomial assignmentPolynomial i x =
      ((structuredEdgeRule₀ basis hh4) (i, x)
          (MvPolynomial.aeval x (assignmentPolynomial i))
          (MvPolynomial.aeval x (assignmentPolynomial
            (wrappedDeBruijnLayerSuccessor hl i)))
          (MvPolynomial.aeval
            (structuredNeighborOneAt basis hhf hm hhh i.1 x)
            (assignmentPolynomial (wrappedDeBruijnLayerSuccessor hl i))),
        (structuredEdgeRule₁ psi1 gatePolynomial) (i, x)
          (MvPolynomial.aeval x (assignmentPolynomial i))
          (MvPolynomial.aeval x (assignmentPolynomial
            (wrappedDeBruijnLayerSuccessor hl i)))
          (MvPolynomial.aeval
            (structuredNeighborOneAt basis hhf hm hhh i.1 x)
            (assignmentPolynomial (wrappedDeBruijnLayerSuccessor hl i)))) := by
  simp only [structuredASConstraintValue, structuredPsiPrime,
    structuredEdgeRule₀, structuredEdgeRule₁]
  apply Prod.ext
  · simp
  · apply congrArg (fun v : Fin 4 → F => MvPolynomial.eval v psi1)
    funext q
    fin_cases q <;> simp

/-- If the residual polynomials `r₀ i`, `r₁ i` evaluate to the two edge residuals on layer `i` and
the edge identity fails at some point of layer `i`, then `r₀ i ≠ 0` or `r₁ i ≠ 0`. -/
theorem structuredEdge_nonzero_residual_of_not_edgeCode_at
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l : ℕ} [Nonempty (Fin l)]
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (p₀' p₁' a' b₀' b₁' : (Fin l × (Fin 1 → F)) → F)
    (r₀ r₁ : Fin l → Polynomial F)
    (i : Fin l)
    (hpoly₀ : ∀ x : Fin 1 → F,
      (r₀ i).eval (x 0) =
        p₀' (i, x) - edgeRule₀ (i, x)
          (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)))
    (hpoly₁ : ∀ x : Fin 1 → F,
      (r₁ i).eval (x 0) =
        p₁' (i, x) - edgeRule₁ (i, x)
          (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)))
    (hnot : ¬ ∀ x : Fin 1 → F,
      (p₀' (i, x), p₁' (i, x)) =
        (edgeRule₀ (i, x) (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)),
         edgeRule₁ (i, x) (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)))) :
    r₀ i ≠ 0 ∨ r₁ i ≠ 0 := by
  by_contra hres
  push Not at hres
  apply hnot
  intro x
  have hzero₀ :
      p₀' (i, x) - edgeRule₀ (i, x)
          (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)) = 0 := by
    rw [← hpoly₀ x, hres.1]
    simp
  have hzero₁ :
      p₁' (i, x) - edgeRule₁ (i, x)
          (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)) = 0 := by
    rw [← hpoly₁ x, hres.2]
    simp
  exact Prod.ext (sub_eq_zero.mp hzero₀) (sub_eq_zero.mp hzero₁)

theorem structuredNeighborOneAt_canonicalLineRestriction_eval
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (hhf : h ≤ f)
    (hhh : 0 < h) (i : ℕ) (A : MvPolynomial (Fin 1) F)
    (x : Fin 1 → F) :
    (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
      (MvPolynomial.aeval
        (structuredNeighborOneAtPolynomial basis hhf (Nat.succ_pos 0) hhh i) A)).eval (x 0) =
      MvPolynomial.eval
        (structuredNeighborOneAt basis hhf (Nat.succ_pos 0) hhh i x) A := by
  rw [canonicalLineRestriction_eval]
  rw [MvPolynomial.aeval_eq_eval]
  rw [eval_aeval_eq_aeval_eval]
  rw [eval_structuredNeighborOneAtPolynomial]
  have hx : (fun i : Fin 1 => 0 + x 0 * 1) = x := by
    funext j
    fin_cases j
    simp
  rw [hx]
  rfl

theorem canonicalLineRestriction_one_eval
    {F : Type*} [Field F]
    (p : MvPolynomial (Fin 1) F) (x : Fin 1 → F) :
    (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1) p).eval (x 0) =
      MvPolynomial.eval x p := by
  rw [canonicalLineRestriction_eval]
  have hx : (fun i : Fin 1 => 0 + x 0 * 1) = x := by
    funext j
    fin_cases j
    simp
  rw [hx]
  rfl

/-- If the corrected edge tables are given on each layer by univariate polynomials
`q₀, q₁, qa, qb₀, qb₁`, then the residuals `r₀ = q₀ - (assignment polynomial) ∘ qa` and
`r₁ = q₁ - psi1(gate line, qa, qb₀, qb₁)` evaluate to `p₀' - edgeRule₀(…)` and
`p₁' - edgeRule₁(…)`. -/
theorem structuredEdge_residualPolynomial_eval
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (hh4 : 4 ≤ f)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin 1) F)
    (p₀' p₁' a' b₀' b₁' : (Fin l × (Fin 1 → F)) → F)
    (q₀ q₁ qa qb₀ qb₁ : Fin l → Polynomial F)
    (hp₀ : ∀ x, p₀' x = (q₀ x.1).eval (x.2 0))
    (hp₁ : ∀ x, p₁' x = (q₁ x.1).eval (x.2 0))
    (hpa : ∀ x, a' x = (qa x.1).eval (x.2 0))
    (hpb₀ : ∀ x, b₀' x = (qb₀ x.1).eval (x.2 0))
    (hpb₁ : ∀ x, b₁' x = (qb₁ x.1).eval (x.2 0)) :
    ∃ (r₀ r₁ : Fin l → Polynomial F),
      r₀ = (fun i => q₀ i - (structuredAssignmentPolynomial basis hh4).comp (qa i)) ∧
      r₁ = (fun i => q₁ i -
        MvPolynomial.aeval
          ![MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X) (gatePolynomial i),
            qa i, qb₀ i, qb₁ i] psi1) ∧
      (∀ x,
        (r₀ x.1).eval (x.2 0) =
          p₀' x - structuredEdgeRule₀ basis hh4 x (a' x) (b₀' x) (b₁' x)) ∧
      (∀ x,
        (r₁ x.1).eval (x.2 0) =
          p₁' x - structuredEdgeRule₁ psi1 gatePolynomial x
            (a' x) (b₀' x) (b₁' x)) := by
  let gateLine : Fin l → Polynomial F := fun i =>
    MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X) (gatePolynomial i)
  let r₀ : Fin l → Polynomial F := fun i =>
    q₀ i - (structuredAssignmentPolynomial basis hh4).comp (qa i)
  let r₁ : Fin l → Polynomial F := fun i =>
    q₁ i - MvPolynomial.aeval ![gateLine i, qa i, qb₀ i, qb₁ i] psi1
  refine ⟨r₀, r₁, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · intro x
    dsimp [r₀]
    rw [Polynomial.eval_sub, hp₀ x, Polynomial.eval_comp, hpa x]
    simp [structuredEdgeRule₀]
  · intro x
    let i := x.1
    have hgate :
        (gateLine i).eval (x.2 0) =
          MvPolynomial.eval (x.2) (gatePolynomial i) := by
      dsimp [gateLine]
      rw [← Polynomial.coe_aeval_eq_eval]
      rw [show Polynomial.aeval (x.2 0)
          (MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X) (gatePolynomial i)) =
          ((Polynomial.aeval (x.2 0)).restrictScalars F).comp
            (MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X)) (gatePolynomial i)
        from rfl]
      rw [MvPolynomial.comp_aeval]
      have hx : (fun _ : Fin 1 => x.2 0) = x.2 := by
        funext j
        have hj : j = 0 := Fin.eq_zero j
        subst j
        rfl
      simp [MvPolynomial.aeval_eq_eval, hx]
    have hsub (t : F) :
        (MvPolynomial.aeval ![gateLine i, qa i, qb₀ i, qb₁ i] psi1 : Polynomial F).eval t =
          MvPolynomial.aeval ![
            (gateLine i).eval t, (qa i).eval t, (qb₀ i).eval t, (qb₁ i).eval t] psi1 := by
      rw [← Polynomial.coe_aeval_eq_eval]
      rw [show Polynomial.aeval t
          (MvPolynomial.aeval ![gateLine i, qa i, qb₀ i, qb₁ i] psi1) =
          ((Polynomial.aeval t).restrictScalars F).comp
            (MvPolynomial.aeval ![gateLine i, qa i, qb₀ i, qb₁ i]) psi1
        from rfl]
      rw [MvPolynomial.comp_aeval]
      have hfun :
          (fun q : Fin 4 =>
              (AlgHom.restrictScalars F (Polynomial.aeval t))
                (![gateLine i, qa i, qb₀ i, qb₁ i] q)) =
            ![(Polynomial.aeval t) (gateLine i), (Polynomial.aeval t) (qa i),
              (Polynomial.aeval t) (qb₀ i), (Polynomial.aeval t) (qb₁ i)] := by
        funext q
        fin_cases q <;> rfl
      rw [hfun]
    dsimp [r₁]
    rw [Polynomial.eval_sub, hp₁ x, hsub, hgate, hpa x, hpb₀ x, hpb₁ x]
    simp [structuredEdgeRule₁, i]

/-- The residuals of `structuredEdge_residualPolynomial_eval`, together with the degree bounds
`deg r₀ ≤ max qDegree₀ (16 · assignmentDegree)` and
`deg r₁ ≤ max qDegree₁ (psiDegree · max gateDegree (max assignmentDegree (max b₀Degree b₁Degree)))`.
-/
theorem structuredEdge_residualPolynomial_natDegree_le
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (hh4 : 4 ≤ f)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin 1) F)
    (p₀' p₁' a' b₀' b₁' : (Fin l × (Fin 1 → F)) → F)
    (q₀ q₁ qa qb₀ qb₁ : Fin l → Polynomial F)
    (gateDegree assignmentDegree qDegree₀ qDegree₁ b₀Degree b₁Degree psiDegree : ℕ)
    (hp₀ : ∀ x, p₀' x = (q₀ x.1).eval (x.2 0))
    (hp₁ : ∀ x, p₁' x = (q₁ x.1).eval (x.2 0))
    (hpa : ∀ x, a' x = (qa x.1).eval (x.2 0))
    (hpb₀ : ∀ x, b₀' x = (qb₀ x.1).eval (x.2 0))
    (hpb₁ : ∀ x, b₁' x = (qb₁ x.1).eval (x.2 0))
    (hgate : ∀ i, (gatePolynomial i).totalDegree ≤ gateDegree)
    (hassignment : ∀ i, (qa i).natDegree ≤ assignmentDegree)
    (hq₀ : ∀ i, (q₀ i).natDegree ≤ qDegree₀)
    (hq₁ : ∀ i, (q₁ i).natDegree ≤ qDegree₁)
    (hqb₀ : ∀ i, (qb₀ i).natDegree ≤ b₀Degree)
    (hqb₁ : ∀ i, (qb₁ i).natDegree ≤ b₁Degree)
    (hpsi : psi1.totalDegree ≤ psiDegree) :
    ∃ (r₀ r₁ : Fin l → Polynomial F),
      r₀ = (fun i => q₀ i - (structuredAssignmentPolynomial basis hh4).comp (qa i)) ∧
      r₁ = (fun i => q₁ i -
        MvPolynomial.aeval
          ![MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X) (gatePolynomial i),
            qa i, qb₀ i, qb₁ i] psi1) ∧
      (∀ x,
        (r₀ x.1).eval (x.2 0) =
          p₀' x - structuredEdgeRule₀ basis hh4 x (a' x) (b₀' x) (b₁' x)) ∧
      (∀ x,
        (r₁ x.1).eval (x.2 0) =
          p₁' x - structuredEdgeRule₁ psi1 gatePolynomial x
            (a' x) (b₀' x) (b₁' x)) ∧
      (∀ i, (r₀ i).natDegree ≤
        max qDegree₀ (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree)) ∧
      (∀ i, (r₁ i).natDegree ≤
        max qDegree₁
          (psiDegree * max gateDegree
            (max assignmentDegree (max b₀Degree b₁Degree)))) := by
  obtain ⟨r₀, r₁, hr₀, hr₁, hev₀, hev₁⟩ :=
    structuredEdge_residualPolynomial_eval basis hh4 psi1 gatePolynomial
      p₀' p₁' a' b₀' b₁' q₀ q₁ qa qb₀ qb₁ hp₀ hp₁ hpa hpb₀ hpb₁
  refine ⟨r₀, r₁, hr₀, hr₁, hev₀, hev₁, ?_, ?_⟩
  · intro i
    rw [hr₀]
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le_max (hq₀ i)
    have hcomp :
        ((structuredAssignmentPolynomial basis hh4).comp (qa i)).natDegree ≤
          (structuredAssignmentPolynomial basis hh4).natDegree * (qa i).natDegree :=
      Polynomial.natDegree_comp_le
    have hcomp' :
        ((structuredAssignmentPolynomial basis hh4).comp (qa i)).natDegree ≤
          Fintype.card (Fin 4 → ZMod 2) * assignmentDegree := by
      calc
        _ ≤ (structuredAssignmentPolynomial basis hh4).natDegree * (qa i).natDegree := hcomp
        _ = Fintype.card (Fin 4 → ZMod 2) * (qa i).natDegree := by
          rw [natDegree_structuredAssignmentPolynomial_eq_card]
        _ ≤ Fintype.card (Fin 4 → ZMod 2) * assignmentDegree := by
          exact Nat.mul_le_mul_left _ (hassignment i)
    exact hcomp'
  · intro i
    rw [hr₁]
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le_max (hq₁ i)
    let gateLine : Polynomial F :=
      MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X) (gatePolynomial i)
    let coordinateBound :=
      max gateDegree (max assignmentDegree (max b₀Degree b₁Degree))
    have hgateLine : gateLine.natDegree ≤ coordinateBound := by
      have h := MvPolynomial.aeval_natDegree_le (m := gateDegree) (n := 1)
        (gatePolynomial i) (hgate i)
        (fun _ : Fin 1 => Polynomial.X) (fun _ => by simp)
      exact le_trans (by simpa [gateLine] using h) (le_max_left _ _)
    have hcoord : ∀ j : Fin 4,
        (![gateLine, qa i, qb₀ i, qb₁ i] j).natDegree ≤ coordinateBound := by
      intro j
      fin_cases j
      · exact hgateLine
      · exact le_trans (hassignment i)
          (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans (hqb₀ i)
          (le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _)))
      · exact le_trans (hqb₁ i)
          (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hae := MvPolynomial.aeval_natDegree_le psi1 hpsi
      (fun j : Fin 4 => ![gateLine, qa i, qb₀ i, qb₁ i] j) hcoord
    calc
      _ ≤ psiDegree * coordinateBound := by simpa [gateLine] using hae
      _ = psiDegree * max gateDegree
          (max assignmentDegree (max b₀Degree b₁Degree)) := by rfl


end

end
end PCP.BGHSV04
