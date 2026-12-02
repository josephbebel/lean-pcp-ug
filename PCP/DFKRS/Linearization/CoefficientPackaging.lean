import PCP.DFKRS.ExplicitReadSystem
import PCP.DFKRS.Linearization.GlobalSystem

/-!
# DFKRS §5.9: interpolating the active reads of a coefficient equation

Part of the formalization of §5.9 of Dinur–Fischer–Kindler–Raz–Safra (DFKRS), "PCP
characterizations of NP: towards a polynomially-small error-probability". A coefficient equation
of the curve-extended sum-check system reads the new low-degree function (LDF) at finitely many
*active* points: the encoded coefficient-term points and the curve-interpolation nodes. This file
interpolates a curve through these points coordinate by coordinate, on a parameter set `T` whose
cardinality is the number of reads. The curve then has degree at most `card Read - 1`
(`finiteReadInterpolationGamma_degree`) and its values at the nodes of `T` are the original points
(`finiteReadInterpolationGamma_eval`).

Consequently each coefficient equation is an equation of `linearizationSourceSystem`
(`sumcheckCoefficientCurveFullCoeff_eval_eq_linearizationSourceSystem`), and the whole family of
coefficient equations is the restricted system
`sumcheckCoefficientCurveLinearizationSourceSystem`, with one active LDF per base equation and the
remaining reads (shared LDF, old curve, original core values) as core variables
(`sumcheckCoefficientCurveFullCoeff_eval_eq_linearizationSourceFamily`).
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ### Interpolate an arbitrary finite family of active points -/

/-- The coordinate-wise curve through a finite family of read points.  The
parameter set has the same cardinality as the read type so that the
interpolant has degree at most `card Read - 1`. -/
def finiteReadInterpolationGamma {Read : Type*} [Fintype Read] {k : ℕ}
    (T : Finset F) (hcard : T.card = Fintype.card Read)
    (point : Read → Fin k → F) :
    Fin k → MvPolynomial (Fin 1) F :=
  fun j =>
    (curveInterpolationLDF T (fun z : T =>
      point ((Fintype.equivFin Read).symm
        (Fin.cast hcard ((Finset.equivFin T) z))) j)).poly

omit [Fintype F] in
theorem finiteReadInterpolationGamma_degree {Read : Type*} [Fintype Read]
    {k : ℕ} (T : Finset F) (hcard : T.card = Fintype.card Read)
    (point : Read → Fin k → F) :
    ∀ j, (finiteReadInterpolationGamma T hcard point j).totalDegree ≤
      Fintype.card Read - 1 := by
  intro j
  dsimp [finiteReadInterpolationGamma]
  simpa [hcard] using
    (curveInterpolationLDF T (fun z : T =>
      point ((Fintype.equivFin Read).symm
        (Fin.cast hcard ((Finset.equivFin T) z))) j)).total_degree_le

omit [Fintype F] in
/-- Evaluation of the interpolated curve at the transported parameter node
recovers the corresponding active point. -/
theorem finiteReadInterpolationGamma_eval {Read : Type*} [Fintype Read]
    {k : ℕ} (T : Finset F) (hcard : T.card = Fintype.card Read)
    (hD : Fintype.card Read ≤ T.card) (point : Read → Fin k → F)
    (i : Fin (Fintype.card Read)) (j : Fin k) :
    MvPolynomial.eval
        (fun _ : Fin 1 =>
          ((Finset.equivFin T).symm (Fin.castLE hD i) : F))
        (finiteReadInterpolationGamma T hcard point j) =
      point ((Fintype.equivFin Read).symm i) j := by
  have hcast : Fin.cast hcard (Fin.castLE hD i) = i := by
    apply Fin.ext
    rfl
  have hnode := curveInterpolationLDF_node T
    (fun z : T =>
      point ((Fintype.equivFin Read).symm
        (Fin.cast hcard ((Finset.equivFin T) z))) j)
      ((Finset.equivFin T).symm (Fin.castLE hD i))
  simpa [finiteReadInterpolationGamma, LDF.eval, hcast] using hnode

/-- The linear form on `Read` with coefficient `alpha (equivFin v)` at `v` and constant term `0`;
the coefficients are indexed by `Fin (card Read)`. -/
def finiteReadLinearForm {Read : Type*} [Fintype Read]
    (alpha : Fin (Fintype.card Read) → F) : LinearForm F Read :=
  { coeff := fun v => alpha (Fintype.equivFin Read v)
    const := 0
    support := Finset.univ }

/-! ### The finite reindex is the source-system equation -/

omit [Fintype F] in
/-- After interpolation, the weighted sum of `g` over the nodes of `T` equals the linear form
`finiteReadLinearForm alpha` evaluated on the values of `g` at the original read points. -/
theorem finiteReadInterpolation_sum {Read : Type*} [Fintype Read]
    {k r : ℕ} (T : Finset F) (hcard : T.card = Fintype.card Read)
    (hD : Fintype.card Read ≤ T.card) (point : Read → Fin k → F)
    (alpha : Fin (Fintype.card Read) → F) (g : LDF F k r) :
    (∑ i : Fin (Fintype.card Read), alpha i *
      g.eval (fun j => MvPolynomial.eval
        (fun _ : Fin 1 =>
          ((Finset.equivFin T).symm (Fin.castLE hD i) : F))
        (finiteReadInterpolationGamma T hcard point j))) =
      (finiteReadLinearForm alpha).eval (fun v => g.eval (point v)) := by
  classical
  calc
    (∑ i : Fin (Fintype.card Read), alpha i *
        g.eval (fun j => MvPolynomial.eval
          (fun _ : Fin 1 =>
            ((Finset.equivFin T).symm (Fin.castLE hD i) : F))
          (finiteReadInterpolationGamma T hcard point j))) =
        ∑ i : Fin (Fintype.card Read), alpha i *
          g.eval (point ((Fintype.equivFin Read).symm i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hpoint : (fun j => MvPolynomial.eval
          (fun _ : Fin 1 =>
            ((Finset.equivFin T).symm (Fin.castLE hD i) : F))
          (finiteReadInterpolationGamma T hcard point j)) =
          point ((Fintype.equivFin Read).symm i) := by
        funext j
        exact finiteReadInterpolationGamma_eval T hcard hD point i j
      rw [hpoint]
    _ = ∑ v : Read, alpha (Fintype.equivFin Read v) *
          g.eval (point v) := by
      rw [← Fintype.sum_equiv (Fintype.equivFin Read)
        (fun v => alpha (Fintype.equivFin Read v) * g.eval (point v))
        (fun i => alpha i * g.eval (point ((Fintype.equivFin Read).symm i)))
        (fun v => by simp)]
    _ = (finiteReadLinearForm alpha).eval (fun v => g.eval (point v)) := by
      simp [finiteReadLinearForm, LinearForm.eval]

/-! ### The coefficient curve's active points and coefficients -/

/-- The point of `F^k` read by one active coefficient variable: a coefficient-term read goes to the
embedded node `activeNode e j`, an interpolation read to the embedded node `i`. -/
def sumcheckCoefficientCurveActivePoint
    {n k : ℕ} {OldEq : Type}
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq) :
    SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S →
      (Fin k → F)
  | Sum.inl j => curveExtensionFieldEmbedding Y (activeNode e j)
  | Sum.inr i => curveExtensionFieldEmbedding Y i

/-- The coefficient of the active linear form at an active-read coordinate: `λ₀` times the
term coefficient for a coefficient-term read, `λ₁` times the interpolation coefficient at `t` for
an interpolation read. -/
def sumcheckCoefficientCurveActiveCoefficient
    {n : ℕ} (H S : Finset F)
    (coeff : SumcheckEquationTag (n + 1) → F) (t : F)
    (lambda : Fin 2 → F) :
    Fin (Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S)) → F :=
  fun i =>
    match (Fintype.equivFin
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S)).symm i with
    | Sum.inl j => lambda 0 * sumcheckCoefficientCurveTermCoeff H coeff j
    | Sum.inr i => lambda 1 * curveInterpolationCoefficient S t i

omit [Fintype F] [DecidableEq F] in
theorem sumcheckCoefficientCurveActivePoint_value
    {n rNew k : ℕ} {OldEq : Type}
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq)
    (new : LDF F k rNew) :
    (fun v => new.eval (sumcheckCoefficientCurveActivePoint H S Y activeNode e v)) =
      sumcheckCoefficientCurveActiveReadValue H S Y activeNode e new := by
  funext v
  cases v <;> rfl

/-- The interpolation curve, on the parameter set `T`, through all active reads of the coefficient
equation `e`. -/
def sumcheckCoefficientCurveActiveGamma
    {n k : ℕ} {OldEq : Type}
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq)
    (T : Finset F)
    (hcard : T.card = Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S)) :
    Fin k → MvPolynomial (Fin 1) F :=
  finiteReadInterpolationGamma T hcard
    (sumcheckCoefficientCurveActivePoint H S Y activeNode e)

omit [Fintype F] in
theorem sumcheckCoefficientCurveActiveGamma_degree
    {n k : ℕ} {OldEq : Type}
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq)
    (T : Finset F)
    (hcard : T.card = Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S)) :
    ∀ j, (sumcheckCoefficientCurveActiveGamma H S Y activeNode e T hcard j).totalDegree ≤
      Fintype.card (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S) - 1 := by
  intro j
  exact finiteReadInterpolationGamma_degree T hcard
    (sumcheckCoefficientCurveActivePoint H S Y activeNode e) j

omit [Fintype F] in
theorem sumcheckCoefficientCurveActiveGamma_eval
    {n k : ℕ} {OldEq : Type}
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq)
    (T : Finset F)
    (hcard : T.card = Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
    (hD : Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S) ≤ T.card)
    (i : Fin (Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))) (j : Fin k) :
    MvPolynomial.eval
        (fun _ : Fin 1 =>
          ((Finset.equivFin T).symm (Fin.castLE hD i) : F))
        (sumcheckCoefficientCurveActiveGamma H S Y activeNode e T hcard j) =
      sumcheckCoefficientCurveActivePoint H S Y activeNode e
        ((Fintype.equivFin
          (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S)).symm i) j := by
  exact finiteReadInterpolationGamma_eval T hcard hD
    (sumcheckCoefficientCurveActivePoint H S Y activeNode e) i j

/-! ### The active coefficient expression in source-system form -/

omit [Fintype F] in
theorem sumcheckCoefficientCurveActive_eval_eq_sourceSum
    {n rNew k : ℕ} {OldEq : Type}
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq)
    (T : Finset F)
    (hcard : T.card = Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
    (hD : Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S) ≤ T.card)
    (coeff : SumcheckEquationTag (n + 1) → F) (t : F) (lambda : Fin 2 → F)
    (new : LDF F k rNew) :
    (∑ i : Fin (Fintype.card
        (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S)),
      sumcheckCoefficientCurveActiveCoefficient H S coeff t lambda i *
        new.eval (fun j => MvPolynomial.eval
          (fun _ : Fin 1 =>
            ((Finset.equivFin T).symm (Fin.castLE hD i) : F))
          (sumcheckCoefficientCurveActiveGamma H S Y activeNode e T hcard j))) =
    (sumcheckCoefficientCurveActiveLinearForm H S coeff t lambda).eval
        (sumcheckCoefficientCurveActiveReadValue H S Y activeNode e new) := by
  simp only [sumcheckCoefficientCurveActiveGamma]
  rw [finiteReadInterpolation_sum T hcard hD
    (sumcheckCoefficientCurveActivePoint H S Y activeNode e)
    (sumcheckCoefficientCurveActiveCoefficient H S coeff t lambda) new]
  rw [← sumcheckCoefficientCurveActivePoint_value H S Y activeNode e new]
  simp [finiteReadLinearForm, sumcheckCoefficientCurveActiveCoefficient,
    sumcheckCoefficientCurveActiveLinearForm, LinearForm.eval,
    Fintype.sum_sum_type]

/-! ### Binding the active/core expression to the source system -/

/-- A full coefficient equation `λ₀ · (coefficient polynomial) + λ₁ · (interpolation − old curve)`
equals the evaluator of `linearizationSourceSystem` at the new LDF, after the active reads are
interpolated. The core linear form, evaluated on the core reads, is the system's scalar
right-hand side. -/
theorem sumcheckCoefficientCurveFullCoeff_eval_eq_linearizationSourceSystem
    {n r rNew k : ℕ} {OldEq : Type} [Fintype OldEq]
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq) (t : F)
    (coeff : SumcheckEquationTag (n + 1) → F) (lambda : Fin 2 → F)
    (shared : LDF F (n + 1) r) (old : LDF F ((n + 1) + 1) r)
    (new : LDF F k rNew) (core : OldEq → F)
    (T : Finset F)
    (hcard : T.card = Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
    (hD : Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S) ≤ T.card)
    (hwindow : 1 ≤ rNew) :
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
            MvPolynomial.eval (fun _ : Fin 1 => t) (Gamma j))) =
      (linearizationSourceSystem T hD
        (fun _ => sumcheckCoefficientCurveActiveCoefficient H S coeff t lambda)
        (fun _ =>
          (sumcheckCoefficientCurveCoreLinearForm H kappa e coeff lambda).eval
            (sumcheckCoefficientCurveCoreReadValue
              (fun _ => Gamma) e t shared old core))
        (curveExtensionDomain k 1 rNew hwindow)
        (sumcheckCoefficientCurveActiveGamma H S Y activeNode e T hcard)).evalEq
        () (fun _ => new) (fun _ => 0) := by
  rw [sumcheckCoefficientCurveFullCoeff_eval_eq_active_sub_core H S Y activeNode
      (fun _ => Gamma) kappa e t coeff lambda shared old new core]
  change
    (sumcheckCoefficientCurveActiveLinearForm H S coeff t lambda).eval
          (sumcheckCoefficientCurveActiveReadValue H S Y activeNode e new) -
        (sumcheckCoefficientCurveCoreLinearForm H kappa e coeff lambda).eval
          (sumcheckCoefficientCurveCoreReadValue
            (fun _ => Gamma) e t shared old core) =
      (∑ i : Fin (Fintype.card
          (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S)),
        sumcheckCoefficientCurveActiveCoefficient H S coeff t lambda i *
          new.eval (fun j => MvPolynomial.eval
            (fun _ : Fin 1 =>
              ((Finset.equivFin T).symm (Fin.castLE hD i) : F))
            (sumcheckCoefficientCurveActiveGamma H S Y activeNode e T hcard j))) -
        (sumcheckCoefficientCurveCoreLinearForm H kappa e coeff lambda).eval
          (sumcheckCoefficientCurveCoreReadValue
            (fun _ => Gamma) e t shared old core)
  rw [← sumcheckCoefficientCurveActive_eval_eq_sourceSum H S Y activeNode e
    T hcard hD coeff t lambda new]

/-! ### The equation-indexed source family -/

/-- The restricted system collecting all coefficient equations. There is one active LDF slot for
every base coefficient equation `e`, and the equations are indexed by `(e, t, λ)`. Each equation is
the interpolated active sum for `e` minus the global core linear form; the core variables are all
of `SumcheckCoefficientCurveGlobalCoreRead`. -/
noncomputable def sumcheckCoefficientCurveLinearizationSourceSystem
    {n k : ℕ} {OldEq : Type} [Fintype OldEq]
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (T : Finset F)
    (hcard : T.card = Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
    (hD : Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S) ≤ T.card)
    {rNew : ℕ} (hwindow : 1 ≤ rNew) :
    RestrictedEqSystem F := by
  classical
  exact
    { ActIdx := sumcheckCoefficientEquationIndex (F := F) n OldEq
      activeDomain := fun _ => curveExtensionDomain k 1 rNew hwindow
      CoreIdx := SumcheckCoefficientCurveGlobalCoreRead (F := F) (n := n) OldEq
      EqIdx := (sumcheckCoefficientEquationIndex (F := F) n OldEq × F) ×
        (Fin 2 → F)
      evalEq := fun p active core =>
        (∑ i : Fin (Fintype.card
            (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S)),
          sumcheckCoefficientCurveActiveCoefficient H S p.1.1.2 p.1.2 p.2 i *
            (active p.1.1).eval (fun j => MvPolynomial.eval
              (fun _ : Fin 1 =>
                ((Finset.equivFin T).symm (Fin.castLE hD i) : F))
              (sumcheckCoefficientCurveActiveGamma H S Y activeNode
                p.1.1 T hcard j))) -
          (sumcheckCoefficientCurveGlobalCoreLinearForm H kappa p.1.1
            p.1.2 p.1.1.2 p.2).eval core
      activeDep := fun _ => 1
      coreDep := fun _ => Fintype.card
        (SumcheckCoefficientCurveGlobalCoreRead (F := F) (n := n) OldEq) }

instance sumcheckCoefficientCurveLinearizationSourceSystem_eqIdxFintype
    {n k : ℕ} {OldEq : Type} [Fintype OldEq]
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (T : Finset F)
    (hcard : T.card = Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
    (hD : Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S) ≤ T.card)
    {rNew : ℕ} (hwindow : 1 ≤ rNew) :
    Fintype (sumcheckCoefficientCurveLinearizationSourceSystem H S Y activeNode
      kappa T hcard hD (rNew := rNew) hwindow).EqIdx := by
  dsimp [sumcheckCoefficientCurveLinearizationSourceSystem]
  infer_instance

instance sumcheckCoefficientCurveLinearizationSourceSystem_eqIdxNonempty
    {n k : ℕ} {OldEq : Type} [Fintype OldEq] [Nonempty OldEq]
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (T : Finset F)
    (hcard : T.card = Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
    (hD : Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S) ≤ T.card)
    {rNew : ℕ} (hwindow : 1 ≤ rNew) :
    Nonempty (sumcheckCoefficientCurveLinearizationSourceSystem H S Y activeNode
      kappa T hcard hD (rNew := rNew) hwindow).EqIdx := by
  dsimp [sumcheckCoefficientCurveLinearizationSourceSystem]
  infer_instance

/-! ### Family evaluator identity -/

/-- The evaluator of `sumcheckCoefficientCurveLinearizationSourceSystem` at `(e, t, λ)` is the
interpolated active sum minus the global core linear form (true by definition). -/
theorem sumcheckCoefficientCurveLinearizationSourceSystem_evalEq
    {n k : ℕ} {OldEq : Type} [Fintype OldEq]
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (T : Finset F)
    (hcard : T.card = Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
    (hD : Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S) ≤ T.card)
    {rNew : ℕ} (hwindow : 1 ≤ rNew)
    (p : (sumcheckCoefficientEquationIndex (F := F) n OldEq × F) ×
      (Fin 2 → F))
    (active : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      LDF F k rNew)
    (core : SumcheckCoefficientCurveGlobalCoreRead (F := F) (n := n) OldEq → F) :
    (sumcheckCoefficientCurveLinearizationSourceSystem H S Y activeNode kappa
      T hcard hD (rNew := rNew) hwindow).evalEq p active core =
      (∑ i : Fin (Fintype.card
          (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S)),
        sumcheckCoefficientCurveActiveCoefficient H S p.1.1.2 p.1.2 p.2 i *
          (active p.1.1).eval (fun j => MvPolynomial.eval
            (fun _ : Fin 1 =>
              ((Finset.equivFin T).symm (Fin.castLE hD i) : F))
            (sumcheckCoefficientCurveActiveGamma H S Y activeNode p.1.1
              T hcard j))) -
        (sumcheckCoefficientCurveGlobalCoreLinearForm H kappa p.1.1
          p.1.2 p.1.1.2 p.2).eval core := by
  rfl

/-- Every full coefficient equation of the family equals the evaluator of
`sumcheckCoefficientCurveLinearizationSourceSystem` at `((e, t), λ)` on the global core-read
assignment. The active curve is interpolated separately for each base equation `e`; the shared,
old-curve and original core values are read from the common core space. -/
theorem sumcheckCoefficientCurveFullCoeff_eval_eq_linearizationSourceFamily
    {n r rNew k : ℕ} {OldEq : Type} [Fintype OldEq]
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq) (t : F)
    (lambda : Fin 2 → F)
    (shared : LDF F (n + 1) r)
    (old : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      LDF F ((n + 1) + 1) r)
    (new : sumcheckCoefficientEquationIndex (F := F) n OldEq → LDF F k rNew)
    (core : OldEq → F)
    (T : Finset F)
    (hcard : T.card = Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
    (hD : Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S) ≤ T.card)
    (hwindow : 1 ≤ rNew) :
    lambda 0 *
        MvPolynomial.eval
          (fun j => (new e).eval
            (curveExtensionFieldEmbedding Y (activeNode e j)))
          (sumcheckCoefficientPolynomial H (kappa e.1.1)
            e.1.2 e.2 shared (core e.1.1)) +
      lambda 1 * ((∑ i : S, curveInterpolationCoefficient S t i *
            (new e).eval (curveExtensionFieldEmbedding Y i)) -
          (old e).eval (fun j =>
            MvPolynomial.eval (fun _ : Fin 1 => t) (Gamma e j))) =
      (sumcheckCoefficientCurveLinearizationSourceSystem H S Y activeNode kappa
        T hcard hD (rNew := rNew) hwindow).evalEq ((e, t), lambda) new
        (sumcheckCoefficientCurveGlobalCoreReadValue Gamma shared old core) := by
  rw [sumcheckCoefficientCurveFullCoeff_eval_eq_active_sub_core H S Y activeNode
    (fun _ => Gamma e) kappa e t e.2 lambda shared (old e) (new e) core]
  rw [sumcheckCoefficientCurveLinearizationSourceSystem_evalEq H S Y activeNode
    kappa T hcard hD (rNew := rNew) hwindow ((e, t), lambda) new
    (sumcheckCoefficientCurveGlobalCoreReadValue Gamma shared old core)]
  have hcore :
      (fun v =>
        sumcheckCoefficientCurveGlobalCoreReadValue Gamma shared old core
          (sumcheckCoefficientCurveCoreReadEmbedding e t v)) =
      sumcheckCoefficientCurveCoreReadValue (fun _ => Gamma e) e t shared
        (old e) core := by
    funext v
    cases v with
    | inl v =>
        cases v <;> rfl
    | inr v => rfl
  have hcore_eval :
        (sumcheckCoefficientCurveGlobalCoreLinearForm H kappa e t e.2 lambda).eval
          (sumcheckCoefficientCurveGlobalCoreReadValue Gamma shared old core) =
        (sumcheckCoefficientCurveCoreLinearForm H kappa e e.2 lambda).eval
          (sumcheckCoefficientCurveCoreReadValue (fun _ => Gamma e) e t shared
            (old e) core) := by
    simp only [sumcheckCoefficientCurveGlobalCoreLinearForm]
    rw [LinearForm.mapEmbedding_eval, hcore]
  change
    (sumcheckCoefficientCurveActiveLinearForm H S e.2 t lambda).eval
          (sumcheckCoefficientCurveActiveReadValue H S Y activeNode e (new e)) -
        (sumcheckCoefficientCurveCoreLinearForm H kappa e e.2 lambda).eval
          (sumcheckCoefficientCurveCoreReadValue
            (fun _ => Gamma e) e t shared (old e) core) =
      (∑ i : Fin (Fintype.card
          (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S)),
        sumcheckCoefficientCurveActiveCoefficient H S e.2 t lambda i *
          (new e).eval (fun j => MvPolynomial.eval
            (fun _ : Fin 1 =>
              ((Finset.equivFin T).symm (Fin.castLE hD i) : F))
            (sumcheckCoefficientCurveActiveGamma H S Y activeNode e T hcard j))) -
        (sumcheckCoefficientCurveGlobalCoreLinearForm H kappa e t e.2 lambda).eval
          (sumcheckCoefficientCurveGlobalCoreReadValue Gamma shared old core)
  rw [← sumcheckCoefficientCurveActive_eval_eq_sourceSum H S Y activeNode e
    T hcard hD e.2 t lambda (new e), hcore_eval]

end
end
end PCP.DFKRS
