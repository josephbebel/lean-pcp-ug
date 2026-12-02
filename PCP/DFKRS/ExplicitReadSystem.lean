import PCP.DFKRS.CurveExtension.SumcheckSystem

/-!
# Explicit read syntax for one coefficient equation

The full-coefficient curve equation of DFKRS §5.8 is affine in the values read from the
shared old LDF, the equation-specific old LDF, and the new curve LDF.  This
file writes that finite read decomposition out as explicit linear forms, the
representation in which the linearization systems can be composed with the
coefficient curve system.

The read syntax is first local to one coefficient equation
(`sumcheckCoefficientCurveFullCoeff_eval_eq_linearForm`), then split into active
new-curve reads and finite core reads
(`sumcheckCoefficientCurveFullCoeff_eval_eq_active_sub_core`), and finally prefixed by the
equation index so that all equations read from one common assignment
(`sumcheckCoefficientCurveFullCoeffSystem_evalEq_eq_globalLinearForm`).
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ### The coefficient terms and their finite reindex -/

/-- The scalar multiplying one new-curve read in the expanded coefficient
polynomial.  The index is the finite encoding used by the polynomial. -/
def sumcheckCoefficientCurveTermCoeff {d : ℕ} (H : Finset F)
    (coeff : SumcheckEquationTag d → F)
    (j : Fin (Fintype.card (SumcheckCoefficientTerm (F := F) d H))) : F :=
  match (sumcheckCoefficientTermEquiv H).symm j with
  | Sum.inl _ => coeff SumcheckEquationTag.root
  | Sum.inr (Sum.inl k) => coeff (SumcheckEquationTag.path k)
  | Sum.inr (Sum.inr (Sum.inl (k, _))) =>
      -coeff (SumcheckEquationTag.path k)
  | Sum.inr (Sum.inr (Sum.inr _)) => coeff SumcheckEquationTag.leaf

omit [Fintype F] [DecidableEq F] in
/-- Reindex the finite variable sum in the coefficient polynomial by its root,
path-left, path-right, and leaf constructor families. -/
theorem sumcheckCoefficientCurveTermCoeff_sum {d : ℕ} (H : Finset F)
    (coeff : SumcheckEquationTag d → F)
    (v : Fin (Fintype.card (SumcheckCoefficientTerm (F := F) d H)) → F) :
    (∑ j, sumcheckCoefficientCurveTermCoeff H coeff j * v j) =
      (∑ z : H, coeff SumcheckEquationTag.root *
        v ((sumcheckCoefficientTermEquiv H) (sumcheckCoefficientRoot z))) +
      (∑ k : Fin (d - 1), coeff (SumcheckEquationTag.path k) *
        v ((sumcheckCoefficientTermEquiv H)
          (sumcheckCoefficientPathLeft (H := H) k))) +
      (∑ k : Fin (d - 1), ∑ z : H,
        (-coeff (SumcheckEquationTag.path k)) *
          v ((sumcheckCoefficientTermEquiv H)
            (sumcheckCoefficientPathRight (H := H) k z))) +
      coeff SumcheckEquationTag.leaf *
        v ((sumcheckCoefficientTermEquiv H)
          (sumcheckCoefficientLeaf (H := H))) := by
  rw [← Fintype.sum_equiv (sumcheckCoefficientTermEquiv H)
    (fun u =>
      sumcheckCoefficientCurveTermCoeff H coeff
          ((sumcheckCoefficientTermEquiv H) u) *
        v ((sumcheckCoefficientTermEquiv H) u))
    (fun j => sumcheckCoefficientCurveTermCoeff H coeff j * v j)
    (fun u => rfl)]
  simp [sumcheckCoefficientCurveTermCoeff, sumcheckCoefficientRoot,
    sumcheckCoefficientPathLeft, sumcheckCoefficientPathRight,
    sumcheckCoefficientLeaf, Fintype.sum_sum_type, Fintype.sum_prod_type]
  ring_nf

omit [Fintype F] in
/-- Direct expansion of the coefficient polynomial into its constant term and
the finite sum of new-curve reads.  This is the polynomial-to-read step of
the coefficient-equation representation. -/
theorem sumcheckCoefficientPolynomial_eval_eq_const_add_termSum
    {d r : ℕ} (H : Finset F)
    (kappa : (Fin d → H) → F)
    (x : Fin d → F) (coeff : SumcheckEquationTag d → F)
    (old : LDF F d r) (rootValue : F)
    (v : Fin (Fintype.card (SumcheckCoefficientTerm (F := F) d H)) → F) :
    MvPolynomial.eval v
        (sumcheckCoefficientPolynomial H kappa x coeff old rootValue) =
      -coeff SumcheckEquationTag.root * rootValue -
        coeff SumcheckEquationTag.leaf *
          (sumcheckKappaLDF H kappa).eval x * old.eval x +
        ∑ j, sumcheckCoefficientCurveTermCoeff H coeff j * v j := by
  simp only [sumcheckCoefficientPolynomial, MvPolynomial.eval_add,
    MvPolynomial.eval_C, MvPolynomial.eval_sum, MvPolynomial.eval_mul,
    MvPolynomial.eval_X]
  rw [sumcheckCoefficientCurveTermCoeff_sum H coeff v]
  ring

/-! ### The finite local read syntax -/

/-- The four finite read families of one full-coefficient curve equation:
shared old value, equation-specific old curve value, new values at encoded
coefficient nodes, and new values at interpolation nodes. -/
abbrev SumcheckCoefficientCurveRead (d : ℕ) (H S : Finset F) :=
  Unit ⊕ (Unit ⊕
    (Fin (Fintype.card (SumcheckCoefficientTerm (F := F) d H)) ⊕ S))

/-- Add the coefficient equation's core index to the finite read variables. -/
abbrev SumcheckCoefficientCurveVariable (d : ℕ) (H S : Finset F)
    (OldEq : Type) :=
  SumcheckCoefficientCurveRead (F := F) d H S ⊕ OldEq

/-! ### Read evaluation and the explicit linear form -/

/-- Values of the four read families for one coefficient equation. -/
def sumcheckCoefficientCurveReadValue
    {n r rNew k : ℕ} {OldEq : Type}
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq) (t : F)
    (shared : LDF F (n + 1) r)
    (old : LDF F ((n + 1) + 1) r)
    (new : LDF F k rNew) :
    SumcheckCoefficientCurveRead (F := F) (n + 1) H S → F
  | Sum.inl _ =>
      shared.eval e.1.2
  | Sum.inr (Sum.inl _) =>
      old.eval (fun j =>
        MvPolynomial.eval (fun _ : Fin 1 => t) (Gamma e j))
  | Sum.inr (Sum.inr (Sum.inl j)) =>
      new.eval (curveExtensionFieldEmbedding Y (activeNode e j))
  | Sum.inr (Sum.inr (Sum.inr i)) =>
      new.eval (curveExtensionFieldEmbedding Y i)

/-- The corresponding assignment on read variables and core variables. -/
def sumcheckCoefficientCurveVariableValue
    {n r rNew k : ℕ} {OldEq : Type}
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq) (t : F)
    (shared : LDF F (n + 1) r)
    (old : LDF F ((n + 1) + 1) r)
    (new : LDF F k rNew) (core : OldEq → F) :
    SumcheckCoefficientCurveVariable (F := F) (n + 1) H S OldEq → F
  | Sum.inl v =>
      sumcheckCoefficientCurveReadValue H S Y activeNode Gamma e t shared old new v
  | Sum.inr q => core q

/-- The linear form whose evaluation is the full-coefficient curve equation.
Its support is the complete finite variable set, making the representation
explicit rather than hiding the read decomposition in a semantic evaluator. -/
def sumcheckCoefficientCurveLinearForm
    {n : ℕ} {OldEq : Type} [Fintype OldEq]
    (H S : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq) (t : F)
    (coeff : SumcheckEquationTag (n + 1) → F) (lambda : Fin 2 → F) :
    LinearForm F
      (SumcheckCoefficientCurveVariable (F := F) (n + 1) H S OldEq) := by
  classical
  exact
    { coeff := fun v =>
        match v with
        | Sum.inl (Sum.inl _) =>
            -lambda 0 * coeff SumcheckEquationTag.leaf *
              (sumcheckKappaLDF H (kappa e.1.1)).eval e.1.2
        | Sum.inl (Sum.inr (Sum.inl _)) =>
            -lambda 1
        | Sum.inl (Sum.inr (Sum.inr (Sum.inl j))) =>
            lambda 0 * sumcheckCoefficientCurveTermCoeff H coeff j
        | Sum.inl (Sum.inr (Sum.inr (Sum.inr i))) =>
            lambda 1 * curveInterpolationCoefficient S t i
        | Sum.inr q =>
            if q = e.1.1 then
              -(lambda 0 * coeff SumcheckEquationTag.root)
            else 0
      const := 0
      support := Finset.univ }

/-! ### The evaluation identity -/

omit [Fintype F] in
/-- The exact affine read representation of one full-coefficient curve
equation.  The left side is the two-residual linear combination indexed by
`lambda`; the right side is a finite linear form over the four read families
and the old core value. -/
theorem sumcheckCoefficientCurveFullCoeff_eval_eq_linearForm
    {n r rNew k : ℕ} {OldEq : Type} [Fintype OldEq]
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq) (t : F)
    (coeff : SumcheckEquationTag (n + 1) → F) (lambda : Fin 2 → F)
    (shared : LDF F (n + 1) r)
    (old : LDF F ((n + 1) + 1) r)
    (new : LDF F k rNew) (core : OldEq → F) :
    lambda 0 *
        MvPolynomial.eval
          (fun j => new.eval
            (curveExtensionFieldEmbedding Y (activeNode e j)))
          (sumcheckCoefficientPolynomial H (kappa e.1.1)
            e.1.2 coeff shared (core e.1.1)) +
      lambda 1 *
        ((∑ i : S, curveInterpolationCoefficient S t i *
            new.eval (curveExtensionFieldEmbedding Y i)) -
          old.eval (fun j =>
            MvPolynomial.eval (fun _ : Fin 1 => t) (Gamma e j))) =
      (sumcheckCoefficientCurveLinearForm H S kappa e t coeff lambda).eval
        (sumcheckCoefficientCurveVariableValue H S Y activeNode Gamma e t
          shared old new core) := by
  classical
  have hpoly :
      MvPolynomial.eval
          (fun j => new.eval
            (curveExtensionFieldEmbedding Y (activeNode e j)))
          (sumcheckCoefficientPolynomial H (kappa e.1.1)
            e.1.2 coeff shared (core e.1.1)) =
        -coeff SumcheckEquationTag.root * core e.1.1 -
          coeff SumcheckEquationTag.leaf *
            (sumcheckKappaLDF H (kappa e.1.1)).eval e.1.2 *
            shared.eval e.1.2 +
          ∑ j : Fin (Fintype.card
              (SumcheckCoefficientTerm (F := F) (n + 1) H)),
            sumcheckCoefficientCurveTermCoeff H coeff j *
              new.eval (curveExtensionFieldEmbedding Y (activeNode e j)) :=
    sumcheckCoefficientPolynomial_eval_eq_const_add_termSum H
      (kappa e.1.1) e.1.2 coeff shared (core e.1.1)
      (fun j => new.eval (curveExtensionFieldEmbedding Y (activeNode e j)))
  have hform :
      (sumcheckCoefficientCurveLinearForm H S kappa e t coeff lambda).eval
          (sumcheckCoefficientCurveVariableValue H S Y activeNode Gamma e t
            shared old new core) =
        -lambda 0 * coeff SumcheckEquationTag.leaf *
            (sumcheckKappaLDF H (kappa e.1.1)).eval e.1.2 *
            shared.eval e.1.2 -
          lambda 1 *
            old.eval (fun j =>
              MvPolynomial.eval (fun _ : Fin 1 => t) (Gamma e j)) +
          lambda 0 *
            (∑ j : Fin (Fintype.card
                (SumcheckCoefficientTerm (F := F) (n + 1) H)),
              sumcheckCoefficientCurveTermCoeff H coeff j *
                new.eval (curveExtensionFieldEmbedding Y (activeNode e j))) +
          lambda 1 *
            (∑ i : S, curveInterpolationCoefficient S t i *
              new.eval (curveExtensionFieldEmbedding Y i)) -
          lambda 0 * coeff SumcheckEquationTag.root * core e.1.1 := by
    simp [LinearForm.eval, sumcheckCoefficientCurveLinearForm,
      sumcheckCoefficientCurveVariableValue,
      sumcheckCoefficientCurveReadValue, Fintype.sum_sum_type]
    simp_rw [Finset.mul_sum]
    ring_nf
  rw [hpoly, hform]
  ring

/-! ### Active/core split for the linearization step -/

/-!
The local read form above records the complete affine
expression.  The paper's next representation step uses a sharper partition:
the new curve is the active domain, while the old curves and the original
core contribute finitely many core reads.  The following types and forms make
that partition explicit.
-/

/-- The active reads of one coefficient equation: encoded coefficient nodes
and interpolation nodes of its new curve. -/
abbrev SumcheckCoefficientCurveActiveRead (d : ℕ) (H S : Finset F) :=
  Fin (Fintype.card (SumcheckCoefficientTerm (F := F) d H)) ⊕ S

/-- The finite core reads of one coefficient equation: one shared-old read,
one equation-specific-old read, and one original core read for each old
equation. -/
abbrev SumcheckCoefficientCurveCoreRead {OldEq : Type} :=
  (Unit ⊕ Unit) ⊕ OldEq

/-- Values of the active new-curve reads. -/
def sumcheckCoefficientCurveActiveReadValue
    {n rNew k : ℕ} {OldEq : Type}
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq)
    (new : LDF F k rNew) :
    SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S → F
  | Sum.inl j =>
      new.eval (curveExtensionFieldEmbedding Y (activeNode e j))
  | Sum.inr i =>
      new.eval (curveExtensionFieldEmbedding Y i)

/-- Values of the finite shared-old, equation-specific-old, and original-core
reads. -/
def sumcheckCoefficientCurveCoreReadValue
    {n r : ℕ} {OldEq : Type}
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq) (t : F)
    (shared : LDF F (n + 1) r)
    (old : LDF F ((n + 1) + 1) r) (core : OldEq → F) :
    SumcheckCoefficientCurveCoreRead (OldEq := OldEq) → F
  | Sum.inl (Sum.inl _) => shared.eval e.1.2
  | Sum.inl (Sum.inr _) =>
      old.eval (fun j =>
        MvPolynomial.eval (fun _ : Fin 1 => t) (Gamma e j))
  | Sum.inr q => core q

/-- The active linear form for one coefficient equation. -/
def sumcheckCoefficientCurveActiveLinearForm
    {n : ℕ} (H S : Finset F)
    (coeff : SumcheckEquationTag (n + 1) → F) (t : F) (lambda : Fin 2 → F) :
    LinearForm F
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S) := by
  classical
  exact
    { coeff := fun v =>
        match v with
        | Sum.inl j => lambda 0 * sumcheckCoefficientCurveTermCoeff H coeff j
        | Sum.inr i => lambda 1 * curveInterpolationCoefficient S t i
      const := 0
      support := Finset.univ }

/-- The core linear form for one coefficient equation.  Its evaluation is the
positive quantity moved to the right-hand side of the restricted equation. -/
def sumcheckCoefficientCurveCoreLinearForm
    {n : ℕ} {OldEq : Type} [Fintype OldEq]
    (H : Finset F) (kappa : OldEq → (Fin (n + 1) → H) → F)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq)
    (coeff : SumcheckEquationTag (n + 1) → F) (lambda : Fin 2 → F) :
    LinearForm F (SumcheckCoefficientCurveCoreRead (OldEq := OldEq)) := by
  classical
  exact
    { coeff := fun v =>
        match v with
        | Sum.inl (Sum.inl _) =>
            lambda 0 * coeff SumcheckEquationTag.leaf *
              (sumcheckKappaLDF H (kappa e.1.1)).eval e.1.2
        | Sum.inl (Sum.inr _) => lambda 1
        | Sum.inr q =>
            if q = e.1.1 then lambda 0 * coeff SumcheckEquationTag.root else 0
      const := 0
      support := Finset.univ }

omit [Fintype F] in
/-- The full-coefficient curve equation is the active new-curve linear form
minus the finite core-read linear form.  This is the paper's restricted
equation immediately before final linearization. -/
theorem sumcheckCoefficientCurveFullCoeff_eval_eq_active_sub_core
    {n r rNew k : ℕ} {OldEq : Type} [Fintype OldEq]
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq) (t : F)
    (coeff : SumcheckEquationTag (n + 1) → F) (lambda : Fin 2 → F)
    (shared : LDF F (n + 1) r)
    (old : LDF F ((n + 1) + 1) r) (new : LDF F k rNew)
    (core : OldEq → F) :
    lambda 0 *
        MvPolynomial.eval
          (fun j => new.eval
            (curveExtensionFieldEmbedding Y (activeNode e j)))
          (sumcheckCoefficientPolynomial H (kappa e.1.1)
            e.1.2 coeff shared (core e.1.1)) +
      lambda 1 *
        ((∑ i : S, curveInterpolationCoefficient S t i *
            new.eval (curveExtensionFieldEmbedding Y i)) -
          old.eval (fun j =>
            MvPolynomial.eval (fun _ : Fin 1 => t) (Gamma e j))) =
      (sumcheckCoefficientCurveActiveLinearForm H S coeff t lambda).eval
          (sumcheckCoefficientCurveActiveReadValue H S Y activeNode e new) -
        (sumcheckCoefficientCurveCoreLinearForm H kappa e coeff lambda).eval
          (sumcheckCoefficientCurveCoreReadValue Gamma e t shared old core) := by
  classical
  rw [sumcheckCoefficientCurveFullCoeff_eval_eq_linearForm H S Y activeNode
    Gamma kappa e t coeff lambda shared old new core]
  simp [LinearForm.eval, sumcheckCoefficientCurveActiveLinearForm,
    sumcheckCoefficientCurveCoreLinearForm,
    sumcheckCoefficientCurveActiveReadValue,
    sumcheckCoefficientCurveCoreReadValue,
    sumcheckCoefficientCurveLinearForm,
    sumcheckCoefficientCurveVariableValue,
    sumcheckCoefficientCurveReadValue, Fintype.sum_sum_type]
  ring

/-! ### Equation-indexed active/core assembly -/

/-- The active reads of all coefficient equations, with the equation tag
retained so that every new curve remains part of one common assignment. -/
abbrev SumcheckCoefficientCurveGlobalActiveRead {n : ℕ} (H S : Finset F)
    (OldEq : Type) :=
  sumcheckCoefficientEquationIndex (F := F) n OldEq ×
    SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S

/-- The finite core reads of all coefficient equations.  The shared-old and
old-curve reads are tagged by `(e,t)`; the original core reads remain shared
across all equation fibers. -/
abbrev SumcheckCoefficientCurveGlobalCoreRead {n : ℕ} (OldEq : Type) :=
  ((sumcheckCoefficientEquationIndex (F := F) n OldEq × F) × (Unit ⊕ Unit)) ⊕
    OldEq

/-- Evaluate the equation-indexed active new-curve reads. -/
def sumcheckCoefficientCurveGlobalActiveReadValue
    {n rNew k : ℕ} {OldEq : Type}
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (new : sumcheckCoefficientEquationIndex (F := F) n OldEq → LDF F k rNew) :
    SumcheckCoefficientCurveGlobalActiveRead (F := F) (n := n) H S OldEq → F
  | (e, v) =>
      sumcheckCoefficientCurveActiveReadValue H S Y activeNode e (new e) v

/-- Evaluate the equation-indexed finite core reads. -/
def sumcheckCoefficientCurveGlobalCoreReadValue
    {n r : ℕ} {OldEq : Type}
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (shared : LDF F (n + 1) r)
    (old : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      LDF F ((n + 1) + 1) r) (core : OldEq → F) :
    SumcheckCoefficientCurveGlobalCoreRead (F := F) (n := n) OldEq → F
  | Sum.inl ((e, _t), Sum.inl _) => shared.eval e.1.2
  | Sum.inl ((e, t), Sum.inr _) =>
      (old e).eval (fun j =>
        MvPolynomial.eval (fun _ : Fin 1 => t) (Gamma e j))
  | Sum.inr q => core q

/-- Embed one equation's active reads into the equation-indexed active read
space. -/
def sumcheckCoefficientCurveActiveReadEmbedding
    {n : ℕ} {OldEq : Type} (H S : Finset F)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq) :
    SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S ↪
      SumcheckCoefficientCurveGlobalActiveRead (F := F) (n := n) H S OldEq :=
  { toFun := fun v => (e, v)
    inj' := by
      intro v w h
      exact Prod.mk.inj h |>.2 }

/-- Embed one equation's finite core reads into the equation-indexed core read
space. -/
def sumcheckCoefficientCurveCoreReadEmbedding
    {n : ℕ} {OldEq : Type}
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq) (t : F) :
    SumcheckCoefficientCurveCoreRead (OldEq := OldEq) ↪
      SumcheckCoefficientCurveGlobalCoreRead (F := F) (n := n) OldEq :=
  { toFun := fun v =>
      match v with
      | Sum.inl q => Sum.inl ((e, t), q)
      | Sum.inr q => Sum.inr q
    inj' := by
      intro v w h
      cases v <;> cases w <;> simp_all }

/-- The equation-indexed active linear form obtained from the local active
form by tagging its reads with the equation. -/
def sumcheckCoefficientCurveGlobalActiveLinearForm
    {n : ℕ} {OldEq : Type} [Fintype OldEq]
    (H S : Finset F) (e : sumcheckCoefficientEquationIndex (F := F) n OldEq)
    (coeff : SumcheckEquationTag (n + 1) → F) (t : F) (lambda : Fin 2 → F) :
    LinearForm F
      (SumcheckCoefficientCurveGlobalActiveRead (F := F) (n := n) H S OldEq) :=
  (sumcheckCoefficientCurveActiveLinearForm H S coeff t lambda).mapEmbedding
    (sumcheckCoefficientCurveActiveReadEmbedding H S e)

/-- The equation-indexed core linear form obtained from the local core form by
tagging its shared and equation-specific reads. -/
def sumcheckCoefficientCurveGlobalCoreLinearForm
    {n : ℕ} {OldEq : Type} [Fintype OldEq]
    (H : Finset F) (kappa : OldEq → (Fin (n + 1) → H) → F)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq) (t : F)
    (coeff : SumcheckEquationTag (n + 1) → F) (lambda : Fin 2 → F) :
    LinearForm F
      (SumcheckCoefficientCurveGlobalCoreRead (F := F) (n := n) OldEq) :=
  (sumcheckCoefficientCurveCoreLinearForm H kappa e coeff lambda).mapEmbedding
    (sumcheckCoefficientCurveCoreReadEmbedding e t)

omit [Fintype F] in
/-- The equation-indexed full-coefficient evaluator is the active new-curve
linear form minus the finite shared/core linear form. -/
theorem sumcheckCoefficientCurveGlobalFullCoeff_eval_eq_active_sub_core
    {n r rNew k : ℕ} {OldEq : Type} [Fintype OldEq]
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq) (t : F)
    (coeff : SumcheckEquationTag (n + 1) → F) (lambda : Fin 2 → F)
    (shared : LDF F (n + 1) r)
    (old : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      LDF F ((n + 1) + 1) r)
    (new : sumcheckCoefficientEquationIndex (F := F) n OldEq → LDF F k rNew)
    (core : OldEq → F) :
    lambda 0 * MvPolynomial.eval
          (fun j => (new e).eval
            (curveExtensionFieldEmbedding Y (activeNode e j)))
          (sumcheckCoefficientPolynomial H (kappa e.1.1)
            e.1.2 coeff shared (core e.1.1)) +
      lambda 1 * ((∑ i : S, curveInterpolationCoefficient S t i *
            (new e).eval (curveExtensionFieldEmbedding Y i)) -
          (old e).eval (fun j =>
            MvPolynomial.eval (fun _ : Fin 1 => t) (Gamma e j))) =
      (sumcheckCoefficientCurveGlobalActiveLinearForm H S e coeff t lambda).eval
          (sumcheckCoefficientCurveGlobalActiveReadValue H S Y activeNode new) -
        (sumcheckCoefficientCurveGlobalCoreLinearForm H kappa e t coeff lambda).eval
          (sumcheckCoefficientCurveGlobalCoreReadValue Gamma shared old core) := by
  classical
  rw [sumcheckCoefficientCurveFullCoeff_eval_eq_active_sub_core H S Y activeNode
    Gamma kappa e t coeff lambda shared (old e) (new e) core]
  simp only [sumcheckCoefficientCurveGlobalActiveLinearForm,
    sumcheckCoefficientCurveGlobalCoreLinearForm]
  rw [LinearForm.mapEmbedding_eval, LinearForm.mapEmbedding_eval]
  have hactive :
      (fun v =>
        sumcheckCoefficientCurveGlobalActiveReadValue H S Y activeNode new
          (sumcheckCoefficientCurveActiveReadEmbedding H S e v)) =
      sumcheckCoefficientCurveActiveReadValue H S Y activeNode e (new e) := by
    funext v
    cases v <;> rfl
  have hcore :
      (fun v =>
        sumcheckCoefficientCurveGlobalCoreReadValue Gamma shared old core
          (sumcheckCoefficientCurveCoreReadEmbedding e t v)) =
      sumcheckCoefficientCurveCoreReadValue Gamma e t shared (old e) core := by
    funext v
    cases v with
    | inl v =>
        cases v <;> rfl
    | inr v => rfl
  rw [hactive, hcore]

/-! ### Equation-indexed assembly -/

/-- The global read type tags each local read by its coefficient-equation and
curve point.  This keeps the assignment common to all generated equations
while allowing different equations to read different points of the shared,
old, and new LDFs. -/
abbrev SumcheckCoefficientCurveGlobalRead {n : ℕ} (H S : Finset F)
    (OldEq : Type) :=
  (sumcheckCoefficientEquationIndex (F := F) n OldEq × F) ×
    SumcheckCoefficientCurveRead (F := F) (n + 1) H S

/-- Add the old core variables to the equation-indexed read type. -/
abbrev SumcheckCoefficientCurveGlobalVariable {n : ℕ} (H S : Finset F)
    (OldEq : Type) :=
  SumcheckCoefficientCurveGlobalRead (F := F) (n := n) H S OldEq ⊕ OldEq

/-- Embed the local variables for one `(e,t)` equation into the global read
space.  Core variables are shared; only the finite LDF reads are tagged. -/
def sumcheckCoefficientCurveReadEmbedding
    {n : ℕ} {OldEq : Type}
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq) (t : F)
    (H S : Finset F) :
    SumcheckCoefficientCurveVariable (F := F) (n + 1) H S OldEq ↪
      SumcheckCoefficientCurveGlobalVariable (F := F) (n := n) H S OldEq :=
  { toFun := fun v =>
      match v with
      | Sum.inl q => Sum.inl ((e, t), q)
      | Sum.inr q => Sum.inr q
    inj' := by
      intro v w h
      cases v <;> cases w <;> simp_all }

/-- Evaluate an equation-indexed global read from one common family of old and
new active LDFs. -/
def sumcheckCoefficientCurveGlobalReadValue
    {n r rNew k : ℕ} {OldEq : Type}
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (shared : LDF F (n + 1) r)
    (old : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      LDF F ((n + 1) + 1) r)
    (new : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      LDF F k rNew) :
    SumcheckCoefficientCurveGlobalRead (F := F) (n := n) H S OldEq → F :=
  fun q =>
    sumcheckCoefficientCurveReadValue H S Y activeNode Gamma q.1.1 q.1.2
      shared (old q.1.1) (new q.1.1) q.2

/-- Evaluate global read variables and the common old core assignment. -/
def sumcheckCoefficientCurveGlobalVariableValue
    {n r rNew k : ℕ} {OldEq : Type}
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (shared : LDF F (n + 1) r)
    (old : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      LDF F ((n + 1) + 1) r)
    (new : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      LDF F k rNew) (core : OldEq → F) :
    SumcheckCoefficientCurveGlobalVariable (F := F) (n := n) H S OldEq → F
  | Sum.inl q =>
      sumcheckCoefficientCurveGlobalReadValue H S Y activeNode Gamma shared old new q
  | Sum.inr q => core q

/-- The equation-indexed form obtained by transporting the local form through
the global read embedding. -/
def sumcheckCoefficientCurveGlobalLinearForm
    {n : ℕ} {OldEq : Type} [Fintype OldEq]
    (H S : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq) (t : F)
    (coeff : SumcheckEquationTag (n + 1) → F) (lambda : Fin 2 → F) :
    LinearForm F
      (SumcheckCoefficientCurveGlobalVariable (F := F) (n := n) H S OldEq) :=
  (sumcheckCoefficientCurveLinearForm H S kappa e t coeff lambda).mapEmbedding
    (sumcheckCoefficientCurveReadEmbedding e t H S)

omit [Fintype F] [DecidableEq F] in
theorem sumcheckCoefficientCurveGlobalReadValue_embedding
    {n r rNew k : ℕ} {OldEq : Type}
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (shared : LDF F (n + 1) r)
    (old : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      LDF F ((n + 1) + 1) r)
    (new : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      LDF F k rNew)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq) (t : F)
    (core : OldEq → F)
    (v : SumcheckCoefficientCurveVariable (F := F) (n + 1) H S OldEq) :
    sumcheckCoefficientCurveGlobalVariableValue H S Y activeNode Gamma
        shared old new core (sumcheckCoefficientCurveReadEmbedding e t H S v) =
      sumcheckCoefficientCurveVariableValue H S Y activeNode Gamma e t
        shared (old e) (new e) core v := by
  cases v <;> rfl

omit [Fintype F] in
/-- The equation-indexed form evaluates to the same full-coefficient curve
equation as the local form, now using one common assignment for all old and
new active LDFs. -/
theorem sumcheckCoefficientCurveGlobalFullCoeff_eval_eq_linearForm
    {n r rNew k : ℕ} {OldEq : Type} [Fintype OldEq]
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq) (t : F)
    (coeff : SumcheckEquationTag (n + 1) → F) (lambda : Fin 2 → F)
    (shared : LDF F (n + 1) r)
    (old : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      LDF F ((n + 1) + 1) r)
    (new : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      LDF F k rNew) (core : OldEq → F) :
    lambda 0 *
        MvPolynomial.eval
          (fun j => (new e).eval
            (curveExtensionFieldEmbedding Y (activeNode e j)))
          (sumcheckCoefficientPolynomial H (kappa e.1.1)
            e.1.2 coeff shared (core e.1.1)) +
      lambda 1 *
        ((∑ i : S, curveInterpolationCoefficient S t i *
            (new e).eval (curveExtensionFieldEmbedding Y i)) -
          (old e).eval (fun j =>
            MvPolynomial.eval (fun _ : Fin 1 => t) (Gamma e j))) =
      (sumcheckCoefficientCurveGlobalLinearForm H S kappa e t coeff lambda).eval
        (sumcheckCoefficientCurveGlobalVariableValue H S Y activeNode Gamma
          shared old new core) := by
  classical
  calc
    lambda 0 *
          MvPolynomial.eval
            (fun j => (new e).eval
              (curveExtensionFieldEmbedding Y (activeNode e j)))
            (sumcheckCoefficientPolynomial H (kappa e.1.1)
              e.1.2 coeff shared (core e.1.1)) +
        lambda 1 *
          ((∑ i : S, curveInterpolationCoefficient S t i *
              (new e).eval (curveExtensionFieldEmbedding Y i)) -
            (old e).eval (fun j =>
              MvPolynomial.eval (fun _ : Fin 1 => t) (Gamma e j))) =
        (sumcheckCoefficientCurveLinearForm H S kappa e t coeff lambda).eval
          (sumcheckCoefficientCurveVariableValue H S Y activeNode Gamma e t
            shared (old e) (new e) core) :=
      sumcheckCoefficientCurveFullCoeff_eval_eq_linearForm H S Y activeNode
        Gamma kappa e t coeff lambda shared (old e) (new e) core
    _ = (sumcheckCoefficientCurveLinearForm H S kappa e t coeff lambda).eval
          (fun v =>
            sumcheckCoefficientCurveGlobalVariableValue H S Y activeNode Gamma
              shared old new core
              (sumcheckCoefficientCurveReadEmbedding e t H S v)) := by
      apply congrArg
        (fun A =>
          (sumcheckCoefficientCurveLinearForm H S kappa e t coeff lambda).eval A)
      funext v
      exact (sumcheckCoefficientCurveGlobalReadValue_embedding H S Y activeNode
        Gamma shared old new e t core v).symm
    _ = (sumcheckCoefficientCurveGlobalLinearForm H S kappa e t coeff lambda).eval
          (sumcheckCoefficientCurveGlobalVariableValue H S Y activeNode Gamma
            shared old new core) := by
      unfold sumcheckCoefficientCurveGlobalLinearForm
      rw [LinearForm.mapEmbedding_eval]

/-! ### The full-coefficient curve system -/

/-- The evaluator of the full-coefficient curve system is the
explicit global linear form `sumcheckCoefficientCurveGlobalLinearForm`.  The equation
index carries the old equation, leaf point, sum-check
coefficient vector, and curve coefficient vector, while all active reads are
made from one common assignment. -/
theorem sumcheckCoefficientCurveFullCoeffSystem_evalEq_eq_globalLinearForm
    {OldEq : Type} [Fintype OldEq] [Nonempty OldEq]
    {n s r k sNew rNew : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (hnewWindow : sNew ≤ rNew)
    (a : (sumcheckCoefficientCurveFullCoeffSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).Assignment)
    (p : (sumcheckCoefficientCurveFullCoeffSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).EqIdx) :
    (sumcheckCoefficientCurveFullCoeffSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).evalEq p a.active a.core =
      let b := sumcheckCoefficientCurveFullCoeffSystem_toConjunctionActive H kappa
        hsourceWindow hwindow S Y activeNode Gamma hnewWindow a
      let shared : LDF F (n + 1) r := b (Sum.inl ())
      let old : sumcheckCoefficientEquationIndex (F := F) n OldEq →
        LDF F ((n + 1) + 1) r :=
        fun e => b (Sum.inr (Sum.inl e))
      let new : sumcheckCoefficientEquationIndex (F := F) n OldEq →
        LDF F k rNew :=
        fun e => b (Sum.inr (Sum.inr e))
      (sumcheckCoefficientCurveGlobalLinearForm H S kappa p.1.1 p.1.2
        p.1.1.2 p.2).eval
        (sumcheckCoefficientCurveGlobalVariableValue H S Y activeNode Gamma
          shared old new a.core) := by
  rcases p with ⟨⟨e, t⟩, lambda⟩
  let b := sumcheckCoefficientCurveFullCoeffSystem_toConjunctionActive H kappa
    hsourceWindow hwindow S Y activeNode Gamma hnewWindow a
  let shared : LDF F (n + 1) r := by
    simpa only [sumcheckCoefficientCurveConjunctionSystem,
      sumcheckCoefficientCurveGlobalSystem, sharedCurveExtensionGlobalSystem,
      sumcheckDomain, curveExtensionDomain] using b (Sum.inl ())
  let old : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      LDF F ((n + 1) + 1) r := fun e => by
    simpa only [sumcheckCoefficientCurveConjunctionSystem,
      sumcheckCoefficientCurveGlobalSystem, sharedCurveExtensionGlobalSystem,
      sumcheckDomain, curveExtensionDomain] using
      b (Sum.inr (Sum.inl e))
  let new : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      LDF F k rNew := fun e => by
    simpa only [sumcheckCoefficientCurveConjunctionSystem,
      sumcheckCoefficientCurveGlobalSystem, sharedCurveExtensionGlobalSystem,
      sumcheckDomain, curveExtensionDomain] using
      b (Sum.inr (Sum.inr e))
  change (sumcheckCoefficientCurveFullCoeffSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).evalEq
      ((e, t), lambda) a.active a.core = _
  simp only [sumcheckCoefficientCurveFullCoeffSystem,
    RestrictedConjunctionSystem.fullCoeffSystem,
    sumcheckCoefficientCurveConjunctionSystem]
  simp only [Fin.sum_univ_two]
  dsimp
  exact sumcheckCoefficientCurveGlobalFullCoeff_eval_eq_linearForm H S Y activeNode
    Gamma kappa e t e.2 lambda shared old new a.core

end
end
end PCP.DFKRS
