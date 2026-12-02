import PCP.BSVW03.ThreeProver.ClauseSampling
import PCP.HarshaSudan.Varieties

/-!
# The clause-surface test

This file is the clause-test half of the three-prover verifier sketched in Section 6.1 of
Ben-Sasson–Sudan–Vadhan–Wigderson (BSVW03). The point prover supplies `f(Qₓ(u,v))`; the surface
prover supplies a bounded-degree bivariate polynomial for the surface determined by the
constraint point `x`. The test checks agreement at `(u,v)` and evaluates the selected algebraic
constraint at all of its query points on the surface.

The soundness theorem `clauseSurfaceAccepts_eventProb_le` bounds the acceptance probability by
the sum of four terms: the probability that a candidate polynomial satisfies the constraint, the
ambient disagreement of the point oracle with that polynomial, the clause-surface sampling error,
and a Schwartz–Zippel collision bound on the surface.
-/

namespace PCP.BSVW03
section

open scoped BigOperators

noncomputable section

/-- The bivariate polynomial variety whose evaluation is `clauseSurfacePoint`. -/
def clauseSurfaceVariety
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) (x : Fin m → F) :
    PCP.HarshaSudan.Variety F 2 (m + 1) := fun i =>
  Polynomial.toMvPolynomial 0
      (clauseSurfaceBasePolynomial lineTag fs rhoHat x i) +
    MvPolynomial.X 1 * Polynomial.toMvPolynomial 0
      (clauseSurfaceDirectionPolynomial lineTag i)

/-- Evaluating the polynomial variety gives `clauseSurfacePoint`. -/
theorem clauseSurfaceVariety_evalAt
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) (x : Fin m → F)
    (u v : F) :
    (clauseSurfaceVariety lineTag fs rhoHat x).evalAt
        (Fin.cons u (fun _ : Fin 1 => v)) =
      clauseSurfacePoint lineTag fs rhoHat x u v := by
  funext i
  simp [clauseSurfaceVariety, PCP.HarshaSudan.Variety.evalAt, clauseSurfacePoint]

/-- Every coordinate of the clause surface has total degree at most `m + 7`. -/
theorem clauseSurfaceVariety_degreeLE
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) (x : Fin m → F) :
    (clauseSurfaceVariety lineTag fs rhoHat x).DegreeLE (m + 7) := by
  intro i
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · calc
      (Polynomial.toMvPolynomial (0 : Fin 2)
        (clauseSurfaceBasePolynomial lineTag fs rhoHat x i)).totalDegree ≤
          (clauseSurfaceBasePolynomial lineTag fs rhoHat x i).natDegree :=
        Grassmann.Affine.FiniteDifference.totalDegree_toMvPolynomial_le_natDegree _ _
      _ ≤ m + 6 :=
        clauseSurfaceBasePolynomial_natDegree_le lineTag fs rhoHat x i
      _ ≤ m + 7 := by omega
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hx : (MvPolynomial.X (1 : Fin 2) :
        MvPolynomial (Fin 2) F).totalDegree ≤ 1 := by simp
    have hd :
        (Polynomial.toMvPolynomial (0 : Fin 2)
          (clauseSurfaceDirectionPolynomial lineTag i)).totalDegree ≤ m + 6 :=
      (Grassmann.Affine.FiniteDifference.totalDegree_toMvPolynomial_le_natDegree _ _).trans
        (clauseSurfaceDirectionPolynomial_natDegree_le lineTag i)
    exact (Nat.add_le_add hx hd).trans (by omega)

/-- The pair of surface coordinates at which a constraint-query slot lies. -/
def clauseSurfaceQueryCoordinates
    {F : Type*} [Field F] {m h : ℕ} (lineTag : ClauseSurfaceLine m ↪ F)
    (fs : Fin (m + 2) → F) (hs : Fin h → F) (x : Fin m → F)
    (a : PCP.HarshaSudan.QueryIdx m h) : Fin 2 → F :=
  Fin.cons (lineTag (clauseSurfaceQueryLine a))
    (fun _ : Fin 1 => clauseSurfaceQueryParam fs hs x a)

/-- Every structured constraint query is the evaluation of its clause surface at the stated
surface coordinates. -/
theorem clauseSurfaceVariety_evalAt_query
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m h : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (hs : Fin h → F) (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (x : Fin m → F) (a : PCP.HarshaSudan.QueryIdx m h) :
    (clauseSurfaceVariety lineTag fs rhoHat x).evalAt
        (clauseSurfaceQueryCoordinates lineTag fs hs x a) =
      PCP.HarshaSudan.queryPoint m h fs hs rhoHat x a := by
  rw [clauseSurfaceQueryCoordinates, clauseSurfaceVariety_evalAt]
  exact clauseSurfacePoint_at_query lineTag fs hs rhoHat x a

/-- The honest surface answer: the restriction of an ambient polynomial to the surface selected
by the constraint point. -/
def clauseSurfaceRestriction
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (P : MvPolynomial (Fin (m + 1)) F) (x : Fin m → F) :
    MvPolynomial (Fin 2) F :=
  (clauseSurfaceVariety lineTag fs rhoHat x).restrict P

/-- Restriction evaluation agrees with ambient evaluation at the ruled-surface point. -/
theorem clauseSurfaceRestriction_eval
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (P : MvPolynomial (Fin (m + 1)) F) (x : Fin m → F) (u v : F) :
    MvPolynomial.eval (Fin.cons u (fun _ : Fin 1 => v))
        (clauseSurfaceRestriction lineTag fs rhoHat P x) =
      MvPolynomial.eval (clauseSurfacePoint lineTag fs rhoHat x u v) P := by
  rw [clauseSurfaceRestriction, PCP.HarshaSudan.Variety.eval_restrict,
    clauseSurfaceVariety_evalAt]

/-- A degree-`d` ambient polynomial restricts to surface degree at most `d * (m + 7)`. -/
theorem clauseSurfaceRestriction_totalDegree_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (P : MvPolynomial (Fin (m + 1)) F) (hP : P.totalDegree ≤ d)
    (x : Fin m → F) :
    (clauseSurfaceRestriction lineTag fs rhoHat P x).totalDegree ≤ d * (m + 7) := by
  exact (PCP.HarshaSudan.Variety.totalDegree_restrict_le
    (clauseSurfaceVariety_degreeLE lineTag fs rhoHat x) P).trans
      (Nat.mul_le_mul_right (m + 7) hP)

/-- The surface prover's answer alphabet enforces its degree bound for every strategy. -/
abbrev BoundedClauseSurfacePolynomial (F : Type*) [Field F] (D : ℕ) :=
  {p : MvPolynomial (Fin 2) F // p.totalDegree ≤ D}

/-- Values claimed by a surface answer at all structured query nodes of its constraint. -/
def clauseSurfaceClaimedValues
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m h D : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (hs : Fin h → F) (x : Fin m → F)
    (surface : BoundedClauseSurfacePolynomial F D) :
    PCP.HarshaSudan.QueryIdx m h → F := fun a =>
  MvPolynomial.eval (clauseSurfaceQueryCoordinates lineTag fs hs x a) surface.1

/-- The constraint predicate at `x` holds on the values of an ambient polynomial at the
Harsha–Sudan query points. -/
def clauseConstraintSatisfiedBy
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m h : ℕ}
    (fs : Fin (m + 2) → F) (hs : Fin h → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (constraint : (Fin m → F) → (PCP.HarshaSudan.QueryIdx m h → F) → Prop)
    (P : MvPolynomial (Fin (m + 1)) F) (x : Fin m → F) : Prop :=
  constraint x (fun a => MvPolynomial.eval (PCP.HarshaSudan.queryPoint m h fs hs rhoHat x a) P)

/-- Acceptance of the clause-surface test against a point oracle and a bounded-degree surface
strategy. The random sample is `(u,(v,x))`, in the order of the sampler theorem. -/
def clauseSurfaceAccepts
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m h D : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (hs : Fin h → F) (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (constraint : (Fin m → F) → (PCP.HarshaSudan.QueryIdx m h → F) → Prop)
    (pointOracle : (Fin (m + 1) → F) → F)
    (surfaceOracle : (Fin m → F) → BoundedClauseSurfacePolynomial F D)
    (sample : F × (F × (Fin m → F))) : Prop :=
  let u := sample.1
  let v := sample.2.1
  let x := sample.2.2
  MvPolynomial.eval (Fin.cons u (fun _ : Fin 1 => v)) (surfaceOracle x).1 =
      pointOracle (clauseSurfacePoint lineTag fs rhoHat x u v) ∧
    constraint x (clauseSurfaceClaimedValues lineTag fs hs x (surfaceOracle x))

/-- If a surface answer is the honest restriction and passes the constraint check, then the
ambient polynomial itself satisfies that constraint. -/
theorem clauseConstraintSatisfiedBy_of_surfaceRestriction
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m h D : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (hs : Fin h → F) (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (constraint : (Fin m → F) → (PCP.HarshaSudan.QueryIdx m h → F) → Prop)
    (P : MvPolynomial (Fin (m + 1)) F) (x : Fin m → F)
    (surface : BoundedClauseSurfacePolynomial F D)
    (hconstraint : constraint x (clauseSurfaceClaimedValues lineTag fs hs x surface))
    (hsurface : surface.1 = clauseSurfaceRestriction lineTag fs rhoHat P x) :
    clauseConstraintSatisfiedBy fs hs rhoHat constraint P x := by
  unfold clauseConstraintSatisfiedBy
  convert hconstraint using 1
  funext a
  rw [clauseSurfaceClaimedValues, hsurface, clauseSurfaceRestriction,
    PCP.HarshaSudan.Variety.eval_restrict, clauseSurfaceVariety_evalAt_query]

/-- Regroup the verifier's `(u,(v,x))` sample as a constraint point followed by one point of
`F²`, so that one can condition on the selected surface. -/
def clauseSurfaceSampleEquiv (F X : Type*) :
    F × (F × X) ≃ X × (Fin 2 → F) where
  toFun sample :=
    (sample.2.2, Fin.cons sample.1 (fun _ : Fin 1 => sample.2.1))
  invFun sample := (sample.2 0, (sample.2 1, sample.1))
  left_inv sample := by
    rcases sample with ⟨u, v, x⟩
    rfl
  right_inv sample := by
    rcases sample with ⟨x, y⟩
    apply Prod.ext
    · rfl
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · fin_cases j
        rfl

/-- Failure of the point oracle to agree with a candidate polynomial at the sampled surface
point. -/
def clauseSurfacePointDisagreement
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (pointOracle : (Fin (m + 1) → F) → F)
    (P : MvPolynomial (Fin (m + 1)) F)
    (sample : F × (F × (Fin m → F))) : Prop :=
  pointOracle (clauseSurfacePoint lineTag fs rhoHat sample.2.2 sample.1 sample.2.1) ≠
    MvPolynomial.eval
      (clauseSurfacePoint lineTag fs rhoHat sample.2.2 sample.1 sample.2.1) P

/-- The event that the selected surface answer differs from the candidate polynomial's
restriction but agrees with it at the sampled surface point. -/
def clauseSurfacePolynomialCollision
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m D : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (surfaceOracle : (Fin m → F) → BoundedClauseSurfacePolynomial F D)
    (P : MvPolynomial (Fin (m + 1)) F)
    (sample : F × (F × (Fin m → F))) : Prop :=
  (surfaceOracle sample.2.2).1 ≠
      clauseSurfaceRestriction lineTag fs rhoHat P sample.2.2 ∧
    MvPolynomial.eval (Fin.cons sample.1 (fun _ : Fin 1 => sample.2.1))
        (surfaceOracle sample.2.2).1 =
      MvPolynomial.eval (Fin.cons sample.1 (fun _ : Fin 1 => sample.2.1))
        (clauseSurfaceRestriction lineTag fs rhoHat P sample.2.2)

/-- An accepting clause sample is explained by point disagreement, a constraint satisfied by the
candidate polynomial, or a nonzero surface-polynomial collision. -/
theorem clauseSurfaceAccepts_imp_soundness_events
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m h D : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (hs : Fin h → F) (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (constraint : (Fin m → F) → (PCP.HarshaSudan.QueryIdx m h → F) → Prop)
    (pointOracle : (Fin (m + 1) → F) → F)
    (surfaceOracle : (Fin m → F) → BoundedClauseSurfacePolynomial F D)
    (P : MvPolynomial (Fin (m + 1)) F)
    (sample : F × (F × (Fin m → F)))
    (haccept : clauseSurfaceAccepts lineTag fs hs rhoHat constraint
      pointOracle surfaceOracle sample) :
    clauseSurfacePointDisagreement lineTag fs rhoHat pointOracle P sample ∨
      clauseConstraintSatisfiedBy fs hs rhoHat constraint P sample.2.2 ∨
        clauseSurfacePolynomialCollision lineTag fs rhoHat surfaceOracle P sample := by
  rcases sample with ⟨u, v, x⟩
  change
    MvPolynomial.eval (Fin.cons u (fun _ : Fin 1 => v)) (surfaceOracle x).1 =
        pointOracle (clauseSurfacePoint lineTag fs rhoHat x u v) ∧
      constraint x (clauseSurfaceClaimedValues lineTag fs hs x (surfaceOracle x)) at haccept
  by_cases hpoint :
      pointOracle (clauseSurfacePoint lineTag fs rhoHat x u v) ≠
        MvPolynomial.eval (clauseSurfacePoint lineTag fs rhoHat x u v) P
  · exact Or.inl hpoint
  by_cases hconstraint : clauseConstraintSatisfiedBy fs hs rhoHat constraint P x
  · exact Or.inr (Or.inl hconstraint)
  refine Or.inr (Or.inr ⟨?_, ?_⟩)
  · intro hsurface
    exact hconstraint (clauseConstraintSatisfiedBy_of_surfaceRestriction
      lineTag fs hs rhoHat constraint P x (surfaceOracle x) haccept.2 hsurface)
  · calc
      MvPolynomial.eval (Fin.cons u (fun _ : Fin 1 => v)) (surfaceOracle x).1 =
          pointOracle (clauseSurfacePoint lineTag fs rhoHat x u v) := haccept.1
      _ = MvPolynomial.eval (clauseSurfacePoint lineTag fs rhoHat x u v) P :=
        not_ne_iff.mp hpoint
      _ = MvPolynomial.eval (Fin.cons u (fun _ : Fin 1 => v))
          (clauseSurfaceRestriction lineTag fs rhoHat P x) :=
        (clauseSurfaceRestriction_eval lineTag fs rhoHat P x u v).symm

/-- The sampler transfers ambient point-oracle disagreement to the correlated point selected by
the clause and surface coordinates, losing only the singular-chart fraction. -/
theorem clauseSurfacePointDisagreement_eventProb_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (pointOracle : (Fin (m + 1) → F) → F)
    (P : MvPolynomial (Fin (m + 1)) F) :
    Probability.eventProb (clauseSurfacePointDisagreement lineTag fs rhoHat pointOracle P) ≤
      Probability.eventProb (fun y : Fin (m + 1) → F =>
        pointOracle y ≠ MvPolynomial.eval y P) +
        (((m + 1) * (m + 6) : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  have hsampler := clauseSurface_eventProb_sub_uniform_abs_le lineTag fs rhoHat
    (fun y : Fin (m + 1) → F => pointOracle y ≠ MvPolynomial.eval y P)
  have hsub :
      Probability.eventProb (clauseSurfacePointDisagreement lineTag fs rhoHat pointOracle P) -
          Probability.eventProb (fun y : Fin (m + 1) → F =>
            pointOracle y ≠ MvPolynomial.eval y P) ≤
        (((m + 1) * (m + 6) : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    change
      Probability.eventProb (fun sample : F × (F × (Fin m → F)) =>
          pointOracle
              (clauseSurfacePoint lineTag fs rhoHat sample.2.2 sample.1 sample.2.1) ≠
            MvPolynomial.eval
              (clauseSurfacePoint lineTag fs rhoHat sample.2.2 sample.1 sample.2.1) P) -
          Probability.eventProb (fun y : Fin (m + 1) → F =>
            pointOracle y ≠ MvPolynomial.eval y P) ≤
        (((m + 1) * (m + 6) : ℕ) : ℝ) / (Fintype.card F : ℝ)
    exact (le_abs_self _).trans hsampler
  linarith

/-- An event depending only on the constraint point has the same probability before and after
adding the two uniform surface coordinates. -/
theorem clauseSurface_constraintEvent_eventProb
    {F X : Type*} [Fintype F] [Nonempty F] [Fintype X] (E : X → Prop) :
    Probability.eventProb (fun sample : F × (F × X) => E sample.2.2) =
      Probability.eventProb E := by
  calc
    Probability.eventProb (fun sample : F × (F × X) => E sample.2.2) =
        Probability.eventProb (fun sample : X × (Fin 2 → F) => E sample.1) :=
      Probability.eventProb_equiv (clauseSurfaceSampleEquiv F X) _ _ (fun _ => Iff.rfl)
    _ = Probability.eventProb E := by
      rw [Probability.eventProb_prod_eq_avg_right]
      show Probability.avg (fun x : X => Probability.eventProb (fun _ : Fin 2 → F => E x)) =
        Probability.eventProb E
      exact Probability.avg_eq_of_const fun x => Probability.eventProb_const (E x)

/-- Schwartz–Zippel bounds the probability of a surface-polynomial collision by
`(D + d (m + 7))/|F|`, uniformly over the selected constraint. -/
theorem clauseSurfacePolynomialCollision_eventProb_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d D : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (surfaceOracle : (Fin m → F) → BoundedClauseSurfacePolynomial F D)
    (P : MvPolynomial (Fin (m + 1)) F) (hP : P.totalDegree ≤ d) :
    Probability.eventProb
        (clauseSurfacePolynomialCollision lineTag fs rhoHat surfaceOracle P) ≤
      ((D + d * (m + 7) : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  let collisionOn : (Fin m → F) × (Fin 2 → F) → Prop := fun sample =>
    (surfaceOracle sample.1).1 ≠
        clauseSurfaceRestriction lineTag fs rhoHat P sample.1 ∧
      MvPolynomial.eval sample.2 (surfaceOracle sample.1).1 =
        MvPolynomial.eval sample.2
          (clauseSurfaceRestriction lineTag fs rhoHat P sample.1)
  have hreindex :
      Probability.eventProb
          (clauseSurfacePolynomialCollision lineTag fs rhoHat surfaceOracle P) =
        Probability.eventProb collisionOn := by
    exact Probability.eventProb_equiv (clauseSurfaceSampleEquiv F (Fin m → F)) _ _
      (fun _ => Iff.rfl)
  rw [hreindex]
  refine Probability.eventProb_prod_le_of_right_fiber_bound collisionOn fun x => ?_
  by_cases heq : (surfaceOracle x).1 =
      clauseSurfaceRestriction lineTag fs rhoHat P x
  · have hfalse : (fun y : Fin 2 → F => collisionOn (x, y)) =
        fun _ : Fin 2 → F => False := by
      funext y
      simp [collisionOn, heq]
    rw [hfalse, Probability.eventProb_const]
    have hzero : Probability.propIndicator False = 0 := by simp [Probability.propIndicator]
    rw [hzero]
    have hnum : (0 : ℝ) ≤ ((D + d * (m + 7) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hden : (0 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
    exact div_nonneg hnum hden
  · let difference : MvPolynomial (Fin 2) F :=
      (surfaceOracle x).1 - clauseSurfaceRestriction lineTag fs rhoHat P x
    have hdifference : difference ≠ 0 := sub_ne_zero.mpr heq
    have hdeg : difference.totalDegree ≤ D + d * (m + 7) := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (surfaceOracle x).2.trans (Nat.le_add_right _ _)
      · exact (clauseSurfaceRestriction_totalDegree_le
          lineTag fs rhoHat P hP x).trans (Nat.le_add_left _ _)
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
    exact PCP.mvPolynomial_zero_eventProb_le_degree_div_card difference hdifference hdeg

/-- **Soundness of the clause-surface test.** For a candidate polynomial `P` of total degree at
most `d` satisfying the constraint with probability at most `epsilon`, acceptance is at most the
point-oracle disagreement with `P`, plus the sampler error `(m + 1)(m + 6)/|F|`, plus `epsilon`,
plus the Schwartz–Zippel term `(D + d (m + 7))/|F|`. -/
theorem clauseSurfaceAccepts_eventProb_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m h d D : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (hs : Fin h → F) (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (constraint : (Fin m → F) → (PCP.HarshaSudan.QueryIdx m h → F) → Prop)
    (pointOracle : (Fin (m + 1) → F) → F)
    (surfaceOracle : (Fin m → F) → BoundedClauseSurfacePolynomial F D)
    (P : MvPolynomial (Fin (m + 1)) F) (hP : P.totalDegree ≤ d) (epsilon : ℝ)
    (hsatisfied : Probability.eventProb
      (clauseConstraintSatisfiedBy fs hs rhoHat constraint P) ≤ epsilon) :
    Probability.eventProb (clauseSurfaceAccepts lineTag fs hs rhoHat constraint
      pointOracle surfaceOracle) ≤
      (Probability.eventProb (fun y : Fin (m + 1) → F =>
          pointOracle y ≠ MvPolynomial.eval y P) +
        (((m + 1) * (m + 6) : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
      epsilon + ((D + d * (m + 7) : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  refine Probability.eventProb_union3_le_of_bounds
    (clauseSurfaceAccepts_imp_soundness_events lineTag fs hs rhoHat constraint
      pointOracle surfaceOracle P) ?_ ?_ ?_
  · exact clauseSurfacePointDisagreement_eventProb_le lineTag fs rhoHat pointOracle P
  · rw [clauseSurface_constraintEvent_eventProb]
    exact hsatisfied
  · exact clauseSurfacePolynomialCollision_eventProb_le
      lineTag fs rhoHat surfaceOracle P hP

end

end
end PCP.BSVW03
