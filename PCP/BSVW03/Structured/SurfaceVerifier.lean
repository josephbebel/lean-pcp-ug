import PCP.BSVW03.Structured.ConstraintSurface
import PCP.BSVW03.ThreeProver.ClauseVerifier

/-!
# The structured-constraint surface test

This is the local test of the structured three-prover verifier of Section 6.1 of
Ben-Sasson–Sudan–Vadhan–Wigderson (BSVW03). The point prover supplies one value at a random
point of the grouped ruled surface, and the surface prover supplies a bounded-degree bivariate
polynomial for the surface selected by `x`. The verifier checks the sampled point and evaluates
the complete structured local constraint at the tagged query coordinates. The soundness bound
`structuredConstraintSurfaceAccepts_eventProb_le` splits acceptance into three events:
disagreement of the point oracle with a candidate polynomial, satisfaction of the constraint by
that polynomial, and a Schwartz–Zippel collision of two distinct bivariate polynomials.
-/

namespace PCP.BSVW03
section

noncomputable section

/-- The bounded answer alphabet for the structured surface prover. -/
abbrev BoundedStructuredConstraintSurfacePolynomial
    (F : Type*) [Field F] (D : ℕ) :=
  {p : MvPolynomial (Fin 2) F // p.totalDegree ≤ D}

/-- The surface coordinates of a structured-constraint query. -/
def structuredConstraintSurfaceQueryCoordinates
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F) (hhf : h ≤ f)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F)
    (q : StructuredConstraintQuery h m l) : Fin 2 → F :=
  Fin.cons (lineTag (structuredConstraintQueryLine q))
    (fun _ : Fin 1 => structuredConstraintQueryParam basis hhf fs q)

/-- Values claimed by a structured surface answer at every local query. -/
def structuredConstraintSurfaceClaimedValues
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m D : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F) (hhf : h ≤ f)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F)
    (surface : BoundedStructuredConstraintSurfacePolynomial F D) :
    StructuredConstraintQuery h m l → F := fun q =>
  MvPolynomial.eval
    (structuredConstraintSurfaceQueryCoordinates basis hhf lineTag fs q) surface.1

/-- Acceptance of the structured local-constraint test at sample `(u,(v,x))`. -/
def structuredConstraintSurfaceAccepts
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m D : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin m) F)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F)
    (pointOracle : (Fin (m + 1) → F) → F)
    (surfaceOracle : (Fin m → F) →
      BoundedStructuredConstraintSurfacePolynomial F D)
    (sample : F × (F × (Fin m → F))) : Prop :=
  let u := sample.1
  let v := sample.2.1
  let x := sample.2.2
  MvPolynomial.eval (Fin.cons u (fun _ : Fin 1 => v)) (surfaceOracle x).1 =
      pointOracle (structuredConstraintSurfacePoint
        basis hhf hm hhh hl lineTag fs x u v) ∧
    structuredConstraintHolds basis hh4 hl psi1 gatePolynomial x
      (structuredConstraintSurfaceClaimedValues
        basis hhf lineTag fs (surfaceOracle x))

/-- If the surface answer is the honest restriction of a candidate ambient polynomial, the
surface test's local predicate is satisfaction of the structured constraint by that
polynomial. -/
theorem structuredConstraintSatisfiedBy_of_surfaceRestriction
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m D : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin m) F)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F)
    (P : MvPolynomial (Fin (m + 1)) F) (x : Fin m → F)
    (surface : BoundedStructuredConstraintSurfacePolynomial F D)
    (hconstraint : structuredConstraintHolds basis hh4 hl psi1 gatePolynomial x
      (structuredConstraintSurfaceClaimedValues basis hhf lineTag fs surface))
    (hsurface : surface.1 = structuredConstraintSurfaceRestriction
      basis hhf hm hhh hl lineTag fs P x) :
    structuredConstraintSatisfiedBy
      basis hh4 hhf hm hhh hl psi1 gatePolynomial fs P x := by
  unfold structuredConstraintSatisfiedBy
  convert hconstraint using 1
  funext q
  rw [structuredConstraintSurfaceClaimedValues, hsurface,
    structuredConstraintSurfaceRestriction, PCP.HarshaSudan.Variety.eval_restrict]
  rw [structuredConstraintSurfaceQueryCoordinates,
    structuredConstraintSurfaceVariety_evalAt]
  exact congrArg (fun y => MvPolynomial.eval y P)
    (structuredConstraintSurfacePoint_at_query
      basis hhf hm hhh hl lineTag fs x q).symm

/-- Failure of the point oracle to agree with a candidate ambient polynomial at the sampled
structured-surface point. -/
def structuredConstraintSurfacePointDisagreement
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F)
    (pointOracle : (Fin (m + 1) → F) → F)
    (P : MvPolynomial (Fin (m + 1)) F)
    (sample : F × (F × (Fin m → F))) : Prop :=
  pointOracle (structuredConstraintSurfacePoint basis hhf hm hhh hl lineTag fs
      sample.2.2 sample.1 sample.2.1) ≠
    MvPolynomial.eval
      (structuredConstraintSurfacePoint basis hhf hm hhh hl lineTag fs
        sample.2.2 sample.1 sample.2.1) P

/-- The event that the surface answer differs from the honest restriction but agrees with it at
the sampled surface point. -/
def structuredConstraintSurfacePolynomialCollision
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m D : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F)
    (surfaceOracle : (Fin m → F) →
      BoundedStructuredConstraintSurfacePolynomial F D)
    (P : MvPolynomial (Fin (m + 1)) F)
    (sample : F × (F × (Fin m → F))) : Prop :=
  (surfaceOracle sample.2.2).1 ≠
      structuredConstraintSurfaceRestriction
        basis hhf hm hhh hl lineTag fs P sample.2.2 ∧
    MvPolynomial.eval (Fin.cons sample.1 (fun _ : Fin 1 => sample.2.1))
        (surfaceOracle sample.2.2).1 =
      MvPolynomial.eval (Fin.cons sample.1 (fun _ : Fin 1 => sample.2.1))
        (structuredConstraintSurfaceRestriction
          basis hhf hm hhh hl lineTag fs P sample.2.2)

/-- Every accepting sample is explained by point disagreement, structured-constraint
satisfaction by the candidate polynomial, or a nonzero bivariate collision. -/
theorem structuredConstraintSurfaceAccepts_imp_soundness_events
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m D : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin m) F)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F)
    (pointOracle : (Fin (m + 1) → F) → F)
    (surfaceOracle : (Fin m → F) →
      BoundedStructuredConstraintSurfacePolynomial F D)
    (P : MvPolynomial (Fin (m + 1)) F)
    (sample : F × (F × (Fin m → F)))
    (haccept : structuredConstraintSurfaceAccepts basis hh4 hhf hm hhh hl
      psi1 gatePolynomial lineTag fs pointOracle surfaceOracle sample) :
    structuredConstraintSurfacePointDisagreement
        basis hhf hm hhh hl lineTag fs pointOracle P sample ∨
      structuredConstraintSatisfiedBy
          basis hh4 hhf hm hhh hl psi1 gatePolynomial fs P sample.2.2 ∨
        structuredConstraintSurfacePolynomialCollision
          basis hhf hm hhh hl lineTag fs surfaceOracle P sample := by
  rcases sample with ⟨u, v, x⟩
  change
    MvPolynomial.eval (Fin.cons u (fun _ : Fin 1 => v)) (surfaceOracle x).1 =
        pointOracle (structuredConstraintSurfacePoint
          basis hhf hm hhh hl lineTag fs x u v) ∧
      structuredConstraintHolds basis hh4 hl psi1 gatePolynomial x
        (structuredConstraintSurfaceClaimedValues
          basis hhf lineTag fs (surfaceOracle x)) at haccept
  by_cases hpoint :
      pointOracle (structuredConstraintSurfacePoint
          basis hhf hm hhh hl lineTag fs x u v) ≠
        MvPolynomial.eval (structuredConstraintSurfacePoint
          basis hhf hm hhh hl lineTag fs x u v) P
  · exact Or.inl hpoint
  by_cases hconstraint : structuredConstraintSatisfiedBy
      basis hh4 hhf hm hhh hl psi1 gatePolynomial fs P x
  · exact Or.inr (Or.inl hconstraint)
  refine Or.inr (Or.inr ⟨?_, ?_⟩)
  · intro hsurface
    exact hconstraint (structuredConstraintSatisfiedBy_of_surfaceRestriction
      basis hh4 hhf hm hhh hl psi1 gatePolynomial lineTag fs P x
      (surfaceOracle x) haccept.2 hsurface)
  · calc
      MvPolynomial.eval (Fin.cons u (fun _ : Fin 1 => v)) (surfaceOracle x).1 =
          pointOracle (structuredConstraintSurfacePoint
            basis hhf hm hhh hl lineTag fs x u v) := haccept.1
      _ = MvPolynomial.eval (structuredConstraintSurfacePoint
          basis hhf hm hhh hl lineTag fs x u v) P := not_ne_iff.mp hpoint
      _ = MvPolynomial.eval (Fin.cons u (fun _ : Fin 1 => v))
          (structuredConstraintSurfaceRestriction
            basis hhf hm hhh hl lineTag fs P x) :=
        (structuredConstraintSurfaceRestriction_eval
          basis hhf hm hhh hl lineTag fs P x u v).symm

/-- The probability that the point oracle disagrees with a candidate polynomial at the sampled
surface point is at most its ambient disagreement probability plus the singular-chart fraction
(by the grouped-surface sampler). -/
theorem structuredConstraintSurfacePointDisagreement_eventProb_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F)
    (pointOracle : (Fin (m + 1) → F) → F)
    (P : MvPolynomial (Fin (m + 1)) F) :
    Probability.eventProb (structuredConstraintSurfacePointDisagreement
      basis hhf hm hhh hl lineTag fs pointOracle P) ≤
      Probability.eventProb (fun y : Fin (m + 1) → F =>
        pointOracle y ≠ MvPolynomial.eval y P) +
      (((m + 1) * (structuredConstraintSurfaceLineCount l m - 1) : ℕ) : ℝ) /
        (Fintype.card F : ℝ) := by
  have hsampler := structuredConstraintSurface_eventProb_sub_uniform_abs_le
    basis hhf hm hhh hl lineTag fs
    (fun y : Fin (m + 1) → F => pointOracle y ≠ MvPolynomial.eval y P)
  have hsub :
      Probability.eventProb (structuredConstraintSurfacePointDisagreement
          basis hhf hm hhh hl lineTag fs pointOracle P) -
        Probability.eventProb (fun y : Fin (m + 1) → F =>
          pointOracle y ≠ MvPolynomial.eval y P) ≤
      (((m + 1) * (structuredConstraintSurfaceLineCount l m - 1) : ℕ) : ℝ) /
        (Fintype.card F : ℝ) := by
    exact (le_abs_self _).trans hsampler
  linarith

/-- Bivariate Schwartz–Zippel bounds the surface-collision event by `(D + d L)/|F|`, uniformly
in `x`. -/
theorem structuredConstraintSurfacePolynomialCollision_eventProb_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m d D : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F)
    (surfaceOracle : (Fin m → F) →
      BoundedStructuredConstraintSurfacePolynomial F D)
    (P : MvPolynomial (Fin (m + 1)) F) (hP : P.totalDegree ≤ d) :
    Probability.eventProb (structuredConstraintSurfacePolynomialCollision
      basis hhf hm hhh hl lineTag fs surfaceOracle P) ≤
      ((D + d * structuredConstraintSurfaceLineCount l m : ℕ) : ℝ) /
        (Fintype.card F : ℝ) := by
  let collisionOn : (Fin m → F) × (Fin 2 → F) → Prop := fun sample =>
    (surfaceOracle sample.1).1 ≠
        structuredConstraintSurfaceRestriction
          basis hhf hm hhh hl lineTag fs P sample.1 ∧
      MvPolynomial.eval sample.2 (surfaceOracle sample.1).1 =
        MvPolynomial.eval sample.2
          (structuredConstraintSurfaceRestriction
            basis hhf hm hhh hl lineTag fs P sample.1)
  have hreindex :
      Probability.eventProb (structuredConstraintSurfacePolynomialCollision
          basis hhf hm hhh hl lineTag fs surfaceOracle P) =
        Probability.eventProb collisionOn := by
    exact Probability.eventProb_equiv (clauseSurfaceSampleEquiv F (Fin m → F)) _ _
      (fun _ => Iff.rfl)
  rw [hreindex]
  refine Probability.eventProb_prod_le_of_right_fiber_bound collisionOn fun x => ?_
  by_cases heq : (surfaceOracle x).1 =
      structuredConstraintSurfaceRestriction
        basis hhf hm hhh hl lineTag fs P x
  · have hfalse : (fun y : Fin 2 → F => collisionOn (x, y)) =
        fun _ : Fin 2 → F => False := by
      funext y
      simp [collisionOn, heq]
    rw [hfalse, Probability.eventProb_const]
    have hzero : Probability.propIndicator False = 0 := by simp [Probability.propIndicator]
    rw [hzero]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · let difference : MvPolynomial (Fin 2) F :=
      (surfaceOracle x).1 - structuredConstraintSurfaceRestriction
        basis hhf hm hhh hl lineTag fs P x
    have hdifference : difference ≠ 0 := sub_ne_zero.mpr heq
    have hdeg : difference.totalDegree ≤
        D + d * structuredConstraintSurfaceLineCount l m := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (surfaceOracle x).2.trans (Nat.le_add_right _ _)
      · exact (structuredConstraintSurfaceRestriction_totalDegree_le
          basis hhf hm hhh hl lineTag fs P hP x).trans (Nat.le_add_left _ _)
    have hevent : (fun y : Fin 2 → F => collisionOn (x, y)) =
        fun y => MvPolynomial.eval y difference = 0 := by
      funext y
      apply propext
      constructor
      · intro hy
        simpa only [difference, MvPolynomial.eval_sub, sub_eq_zero] using hy.2
      · intro hy
        refine ⟨heq, ?_⟩
        simpa only [difference, MvPolynomial.eval_sub, sub_eq_zero] using hy
    rw [hevent]
    exact PCP.mvPolynomial_zero_eventProb_le_degree_div_card
      difference hdifference hdeg

/-- **Soundness of the structured local test.** For a candidate polynomial `P` of total degree
at most `d` satisfying the structured constraint with probability at most `epsilon`, the test
accepts with probability at most the ambient point disagreement with `P`, plus the
singular-chart fraction, plus `epsilon`, plus the collision bound `(D + d L)/|F|`. -/
theorem structuredConstraintSurfaceAccepts_eventProb_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m d D : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin m) F)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F)
    (pointOracle : (Fin (m + 1) → F) → F)
    (surfaceOracle : (Fin m → F) →
      BoundedStructuredConstraintSurfacePolynomial F D)
    (P : MvPolynomial (Fin (m + 1)) F) (hP : P.totalDegree ≤ d)
    (epsilon : ℝ)
    (hsatisfied : Probability.eventProb (structuredConstraintSatisfiedBy
      basis hh4 hhf hm hhh hl psi1 gatePolynomial fs P) ≤ epsilon) :
    Probability.eventProb (structuredConstraintSurfaceAccepts basis hh4 hhf hm hhh hl
      psi1 gatePolynomial lineTag fs pointOracle surfaceOracle) ≤
      (Probability.eventProb (fun y : Fin (m + 1) → F =>
          pointOracle y ≠ MvPolynomial.eval y P) +
        (((m + 1) * (structuredConstraintSurfaceLineCount l m - 1) : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) +
      epsilon +
        ((D + d * structuredConstraintSurfaceLineCount l m : ℕ) : ℝ) /
          (Fintype.card F : ℝ) := by
  refine Probability.eventProb_union3_le_of_bounds
    (structuredConstraintSurfaceAccepts_imp_soundness_events
      basis hh4 hhf hm hhh hl psi1 gatePolynomial lineTag fs
      pointOracle surfaceOracle P) ?_ ?_ ?_
  · exact structuredConstraintSurfacePointDisagreement_eventProb_le
      basis hhf hm hhh hl lineTag fs pointOracle P
  · rw [clauseSurface_constraintEvent_eventProb]
    exact hsatisfied
  · exact structuredConstraintSurfacePolynomialCollision_eventProb_le
      basis hhf hm hhh hl lineTag fs surfaceOracle P hP

end

end
end PCP.BSVW03
