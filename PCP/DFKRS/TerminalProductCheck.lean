import PCP.DFKRS.ConcreteSourcePackaging
import PCP.DFKRS.Linearization.System

/-!
# The linearization step as a quadratic table

In the linearization step of §5.9 of Dinur–Fischer–Kindler–Raz–Safra (DFKRS), "PCP
characterizations of NP: towards a polynomially-small error-probability", each conjunction
reads the new low-degree function (LDF) `f` at four points, and its three residual equations are
affine in those four values. This file writes these residuals as quadratic forms in the four
reads (`linearizationUniformResidualQuadratic`), combines them with coefficient vectors as in
the full-coefficient system `RestrictedConjunctionSystem.fullCoeffSystem`, and collects the
resulting finite table into a `ProductCheckInput` over the global table `F^(S.card)`
(`linearizationUniformProductCheckInput`), the input format of the product-check of Lemma 5.6.

The main results are that the raw value of each equation of this input is the corresponding
equation of the full-coefficient system
(`linearizationUniformProductCheckInput_rawEval_eq_fullCoeffSystem_eval`), and completeness:
if the old LDF satisfies the old equation, some assignment satisfies every equation
(`linearizationUniformProductCheckInput_complete`). The file starts from the
linearization data; it does not build that data from an arbitrary quadratic system.
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ### A finite quadratic family over a common global table -/

/-- Reindex a finite global variable type by its canonical `Fin` table. -/
def finiteQuadraticFamilyAssignment {Var : Type} [Fintype Var]
    (A : Var → F) : Fin (Fintype.card Var) → F :=
  fun i => A ((Fintype.equivFin Var).symm i)

/-- The `ProductCheckInput` of a finite family of quadratic forms in `K` local slots over a
common finite variable type `Var`: equation `e` applies `forms e` to the variables
`varMap e`, and the variables are placed at the points `xPt` of `F^d`, with `xI` representing
the constant `1`. The variable type is relabelled by `Fin (Fintype.card Var)`. -/
noncomputable def finiteQuadraticFamilyProductCheckInput
    {Var Eq : Type} [Fintype Var] [Fintype Eq]
    {K d : ℕ}
    (xPt : Var → (Fin d → F)) (xI : Fin d → F)
    (varMap : Eq → Fin K → Var)
    (forms : Eq → FiniteQuadratic (F := F) K) :
    ProductCheckInput F (Fintype.card Var) where
  EqIn := Eq
  queryArity := K
  d := d
  xPt := fun i => xPt ((Fintype.equivFin Var).symm i)
  xI := xI
  varMap := fun e i => Fintype.equivFin Var (varMap e i)
  cst := fun e => (forms e).cst
  lin := fun e i => (forms e).lin i
  quad := fun e i j => (forms e).quad i j

instance finiteQuadraticFamilyProductCheckInput_eqInFintype
    {Var Eq : Type} [Fintype Var] [Fintype Eq]
    {K d : ℕ}
    (xPt : Var → (Fin d → F)) (xI : Fin d → F)
    (varMap : Eq → Fin K → Var)
    (forms : Eq → FiniteQuadratic (F := F) K) :
    Fintype (finiteQuadraticFamilyProductCheckInput xPt xI varMap forms).EqIn := by
  change Fintype Eq
  infer_instance

instance finiteQuadraticFamilyProductCheckInput_eqInNonempty
    {Var Eq : Type} [Fintype Var] [Fintype Eq] [Nonempty Eq]
    {K d : ℕ}
    (xPt : Var → (Fin d → F)) (xI : Fin d → F)
    (varMap : Eq → Fin K → Var)
    (forms : Eq → FiniteQuadratic (F := F) K) :
    Nonempty (finiteQuadraticFamilyProductCheckInput xPt xI varMap forms).EqIn := by
  change Nonempty Eq
  infer_instance

omit [Fintype F] in
/-- The raw value of equation `e` of `finiteQuadraticFamilyProductCheckInput`, under the
relabelled assignment, is `forms e` evaluated at the variables `varMap e`. -/
theorem finiteQuadraticFamilyProductCheckInput_rawEval_eq
    {Var Eq : Type} [Fintype Var] [Fintype Eq]
    {K d : ℕ}
    (xPt : Var → (Fin d → F)) (xI : Fin d → F)
    (varMap : Eq → Fin K → Var)
    (forms : Eq → FiniteQuadratic (F := F) K)
    (e : Eq) (A : Var → F) :
    (finiteQuadraticFamilyProductCheckInput xPt xI varMap forms).rawEval e
        (finiteQuadraticFamilyAssignment A) =
      (forms e).eval (fun i => A (varMap e i)) := by
  have h_univ :
      @Finset.univ (Fin K) (Fin.fintype
        (finiteQuadraticFamilyProductCheckInput xPt xI varMap forms).queryArity) =
        @Finset.univ (Fin K) (Fin.fintype K) := by
    ext i
    constructor
    · intro _hi
      exact Finset.mem_univ i
    · intro _hi
      exact Finset.mem_univ i
  simp only [ProductCheckInput.rawEval, FiniteQuadratic.eval,
    finiteQuadraticFamilyProductCheckInput, finiteQuadraticFamilyAssignment]
  congr 1
  · congr 1
    apply Finset.sum_congr h_univ
    intro i hi
    simp
  · apply Finset.sum_congr h_univ
    intro i hi
    apply Finset.sum_congr h_univ
    intro j hj
    simp

/-- The fraction of equations `e` of a finite quadratic family satisfied by `A : Var → F`,
before the variable type is relabelled by `Fin`. -/
def finiteQuadraticFamilySatFrac
    {Var Eq : Type} [Fintype Var] [Fintype Eq]
    {K : ℕ} (varMap : Eq → Fin K → Var)
    (forms : Eq → FiniteQuadratic (F := F) K) (A : Var → F) : ℝ :=
  Probability.eventProb (fun e =>
    (forms e).eval (fun i => A (varMap e i)) = 0)

/-- The satisfied fraction of an assignment of the input system of
`finiteQuadraticFamilyProductCheckInput` equals the satisfied fraction of the quadratic family
under the corresponding assignment of `Var`. -/
theorem finiteQuadraticFamilyProductCheckInput_satFrac_eq
    {Var Eq : Type} [Fintype Var] [Fintype Eq] [Nonempty Eq]
    {K d : ℕ}
    (xPt : Var → (Fin d → F)) (xI : Fin d → F)
    (varMap : Eq → Fin K → Var)
    (forms : Eq → FiniteQuadratic (F := F) K)
    (a : (prodCheckInputSystem
      (finiteQuadraticFamilyProductCheckInput xPt xI varMap forms)).Assignment) :
    a.satFrac =
      finiteQuadraticFamilySatFrac varMap forms
        (fun v => a.core (Fintype.equivFin Var v)) := by
  classical
  unfold RestrictedEqSystem.Assignment.satFrac
  rw [dite_eq_right (Fintype.card_ne_zero :
    Fintype.card (prodCheckInputSystem
      (finiteQuadraticFamilyProductCheckInput xPt xI varMap forms)).EqIdx ≠ 0)]
  rw [← DHK.eventProb_eq_card_filter_div]
  congr 1

/-! ### The four-read linearization syntax -/

/-- The coordinate form that reads one of four local slots. -/
def linearizationCoordinateQuadratic (i : Fin 4) :
    FiniteQuadratic (F := F) 4 where
  cst := 0
  lin := fun j => if i = j then 1 else 0
  quad := fun _ _ => 0

omit [Fintype F] [DecidableEq F] in
theorem linearizationCoordinateQuadratic_eval (i : Fin 4) (A : Fin 4 → F) :
    (linearizationCoordinateQuadratic i).eval A = A i := by
  unfold FiniteQuadratic.eval linearizationCoordinateQuadratic
  simp only [zero_mul, zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _hb hne
    have hne' : i ≠ b := Ne.symm hne
    simp [hne']
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- The four points read by one uniform linearization conjunction. -/
def linearizationUniformProductCheckReadPoint
    {D : ℕ} (S : Finset F) (hD : D ≤ S.card)
    (alpha : Fin D → F) (p : linearizationConjunctionIndex S) :
    Fin 4 → (Fin S.card → F)
  | i => if i = 0 then linearizationActivePoint S hD alpha
    else if i = 1 then linearizationBasisPoint S p.1
    else if i = 2 then fun j => p.2.2 * p.2.1 j
    else p.2.1

omit [Fintype F] in
theorem linearizationUniformProductCheckReadPoint_zero
    {D : ℕ} (S : Finset F) (hD : D ≤ S.card)
    (alpha : Fin D → F) (p : linearizationConjunctionIndex S) :
    linearizationUniformProductCheckReadPoint S hD alpha p 0 =
      linearizationActivePoint S hD alpha := by
  simp [linearizationUniformProductCheckReadPoint]

omit [Fintype F] in
theorem linearizationUniformProductCheckReadPoint_one
    {D : ℕ} (S : Finset F) (hD : D ≤ S.card)
    (alpha : Fin D → F) (p : linearizationConjunctionIndex S) :
    linearizationUniformProductCheckReadPoint S hD alpha p 1 =
      linearizationBasisPoint S p.1 := by
  simp [linearizationUniformProductCheckReadPoint]

omit [Fintype F] in
theorem linearizationUniformProductCheckReadPoint_two
    {D : ℕ} (S : Finset F) (hD : D ≤ S.card)
    (alpha : Fin D → F) (p : linearizationConjunctionIndex S) :
    linearizationUniformProductCheckReadPoint S hD alpha p 2 =
      (fun j => p.2.2 * p.2.1 j) := by
  simp [linearizationUniformProductCheckReadPoint]

omit [Fintype F] in
theorem linearizationUniformProductCheckReadPoint_three
    {D : ℕ} (S : Finset F) (hD : D ≤ S.card)
    (alpha : Fin D → F) (p : linearizationConjunctionIndex S) :
    linearizationUniformProductCheckReadPoint S hD alpha p 3 = p.2.1 := by
  simp [linearizationUniformProductCheckReadPoint]

/-- The quadratic form, in the four local reads, of the residual equation with index `tag`
of a linearization conjunction `p = (x, y, t)`: `tag = 0` compares the read at the active point
with `coreValue`, `tag = 1` compares the read at the basis point of `x` with the old LDF `g` on
the curve `Gamma` at `x`, and `tag = 2` checks the linearity `f(t·y) = t·f(y)`. -/
def linearizationUniformResidualQuadratic
    {d r : ℕ} (S : Finset F) (coreValue : F)
    (g : LDF F d r) (Gamma : Fin d → MvPolynomial (Fin 1) F)
    (p : linearizationConjunctionIndex S) (tag : Fin 3) :
    FiniteQuadratic (F := F) 4 :=
  if tag = 0 then
    FiniteQuadratic.sub (linearizationCoordinateQuadratic 0)
      (FiniteQuadratic.const coreValue 4)
  else if tag = 1 then
    FiniteQuadratic.sub (linearizationCoordinateQuadratic 1)
      (FiniteQuadratic.const
        (g.eval (fun j => MvPolynomial.eval
          (fun _ : Fin 1 => p.1) (Gamma j))) 4)
  else
    FiniteQuadratic.sub (linearizationCoordinateQuadratic 2)
      (FiniteQuadratic.smul p.2.2 (linearizationCoordinateQuadratic 3))

omit [Fintype F] in
theorem linearizationUniformResidualQuadratic_eval
    {D d r : ℕ} (S : Finset F) (hD : D ≤ S.card)
    (alpha : Fin D → F) (coreValue : F)
    (g : LDF F d r) (Gamma : Fin d → MvPolynomial (Fin 1) F)
    (p : linearizationConjunctionIndex S) (tag : Fin 3)
    (A : (Fin S.card → F) → F) :
    (linearizationUniformResidualQuadratic S coreValue g Gamma p tag).eval
      (fun i => A (linearizationUniformProductCheckReadPoint S hD alpha p i)) =
      if tag = 0 then
        A (linearizationActivePoint S hD alpha) - coreValue
      else if tag = 1 then
        A (linearizationBasisPoint S p.1) -
          g.eval (fun j => MvPolynomial.eval
            (fun _ : Fin 1 => p.1) (Gamma j))
      else
        A (fun j => p.2.2 * p.2.1 j) -
          p.2.2 * A p.2.1 := by
  have hpoint0 := linearizationUniformProductCheckReadPoint_zero S hD alpha p
  have hpoint1 := linearizationUniformProductCheckReadPoint_one S hD alpha p
  have hpoint2 := linearizationUniformProductCheckReadPoint_two S hD alpha p
  have hpoint3 := linearizationUniformProductCheckReadPoint_three S hD alpha p
  by_cases h0 : tag = 0
  · simp [linearizationUniformResidualQuadratic, h0,
      FiniteQuadratic.eval_sub, linearizationCoordinateQuadratic_eval, hpoint0]
  · by_cases h1 : tag = 1
    · simp [linearizationUniformResidualQuadratic, h1,
        FiniteQuadratic.eval_sub, linearizationCoordinateQuadratic_eval, hpoint1]
    · simp [linearizationUniformResidualQuadratic, h0, h1,
        FiniteQuadratic.eval_sub, FiniteQuadratic.eval_smul,
        linearizationCoordinateQuadratic_eval, hpoint2, hpoint3]

/-! ### The residual conjunction and its full-coefficient form -/

/-- The restricted conjunction system of the uniform linearization family: one active domain
(the new LDF `f`), conjunctions indexed by `(x, y, t)`, and in each conjunction the three
residual equations of `linearizationUniformResidualQuadratic`, evaluated on `f`. -/
noncomputable def linearizationUniformResidualConjunctionSystem
    {D d rOld rNew : ℕ} (S : Finset F) (hD : D ≤ S.card)
    (alpha : Fin D → F) (coreValue : F)
    (g : LDF F d rOld)
    (Gamma : Fin d → MvPolynomial (Fin 1) F)
    (hwindow : 1 ≤ rNew) :
    RestrictedConjunctionSystem (F := F) where
  ActIdx := Unit
  activeDomain := fun _ => linearizationRepresentationDomain S rNew hwindow
  CoreIdx := Unit
  ConjIdx := linearizationConjunctionIndex S
  ResidualIdx := Fin 3
  evalResidual := fun p tag active _core =>
    if tag = 0 then
      (active ()).eval (linearizationActivePoint S hD alpha) - coreValue
    else if tag = 1 then
      (active ()).eval (linearizationBasisPoint S p.1) -
        g.eval (fun j => MvPolynomial.eval
          (fun _ : Fin 1 => p.1) (Gamma j))
    else
      (active ()).eval (fun j => p.2.2 * p.2.1 j) -
        p.2.2 * (active ()).eval p.2.1
  activeDep := fun _ _ => 4
  coreDep := fun _ _ => 0

/-- An LDF `f` satisfies every residual equation of the linearization conjunction system iff
every conjunction `(x, y, t)` holds (`linearizationUniformConjunctionSatisfied`). -/
theorem linearizationUniformResidualConjunctionSystem_fullySat_iff
    {D d rOld rNew : ℕ} (S : Finset F) (hD : D ≤ S.card)
    (alpha : Fin D → F) (coreValue : F)
    (g : LDF F d rOld)
    (Gamma : Fin d → MvPolynomial (Fin 1) F)
    (hwindow : 1 ≤ rNew)
    (f : LDF F S.card rNew) :
    (linearizationUniformResidualConjunctionSystem S hD alpha coreValue
      g Gamma hwindow).fullySat (fun _ => f) (fun _ => 0) ↔
      ∀ p : linearizationConjunctionIndex S,
        linearizationUniformConjunctionSatisfied S hD alpha coreValue
          f g Gamma p := by
  unfold RestrictedConjunctionSystem.fullySat
  constructor
  · intro h p
    have h0 := h p (0 : Fin 3)
    have h1 := h p (1 : Fin 3)
    have h2 := h p (2 : Fin 3)
    have h0' : f.eval (linearizationActivePoint S hD alpha) - coreValue = 0 := by
      simpa [linearizationUniformResidualConjunctionSystem] using h0
    have h1' : f.eval (linearizationBasisPoint S p.1) -
        g.eval (fun j => MvPolynomial.eval
          (fun _ : Fin 1 => p.1) (Gamma j)) = 0 := by
      simpa [linearizationUniformResidualConjunctionSystem] using h1
    have h2' : f.eval (fun j => p.2.2 * p.2.1 j) -
        p.2.2 * f.eval p.2.1 = 0 := by
      simpa [linearizationUniformResidualConjunctionSystem] using h2
    refine ⟨sub_eq_zero.mp h0', sub_eq_zero.mp h1', ?_⟩
    change f.eval (fun j => p.2.2 * p.2.1 j) =
      p.2.2 * f.eval p.2.1
    exact sub_eq_zero.mp h2'
  · intro h p tag
    have hp := h p
    rcases hp with ⟨h0, h1, h2⟩
    fin_cases tag
    · simpa [linearizationUniformResidualConjunctionSystem] using
        sub_eq_zero.mpr h0
    · simpa [linearizationUniformResidualConjunctionSystem] using
        sub_eq_zero.mpr h1
    · have h2' : f.eval (fun j => p.2.2 * p.2.1 j) =
          p.2.2 * f.eval p.2.1 := by
        change linearizationVerifierEvent f (Fin.cons p.2.2 p.2.1) at h2
        simpa [linearizationVerifierEvent] using h2
      simpa [linearizationUniformResidualConjunctionSystem] using
        sub_eq_zero.mpr h2'

/-- The full-coefficient quadratic form of one linearization conjunction: the combination
`∑ tag, coeff tag · (residual tag)` for a coefficient vector `coeff : Fin 3 → F`, which becomes
part of the equation index. -/
noncomputable def linearizationUniformFullCoeffQuadratic
    {d rOld : ℕ} (S : Finset F) (coreValue : F)
    (g : LDF F d rOld)
    (Gamma : Fin d → MvPolynomial (Fin 1) F)
    (p : linearizationConjunctionIndex S) (coeff : Fin 3 → F) :
    FiniteQuadratic (F := F) 4 :=
    FiniteQuadratic.sum (fun tag =>
    FiniteQuadratic.smul (coeff tag)
      (linearizationUniformResidualQuadratic S coreValue g Gamma p tag))

omit [Fintype F] in
theorem linearizationUniformFullCoeffQuadratic_eval_eq
    {D d rOld : ℕ} (S : Finset F) (hD : D ≤ S.card)
    (alpha : Fin D → F) (coreValue : F)
    (g : LDF F d rOld)
    (Gamma : Fin d → MvPolynomial (Fin 1) F)
    (p : linearizationConjunctionIndex S) (coeff : Fin 3 → F)
    (A : (Fin S.card → F) → F) :
    (linearizationUniformFullCoeffQuadratic S coreValue g Gamma p coeff).eval
        (fun i => A (linearizationUniformProductCheckReadPoint S hD alpha p i)) =
      ∑ tag, coeff tag *
        (if tag = 0 then
          A (linearizationActivePoint S hD alpha) - coreValue
        else if tag = 1 then
          A (linearizationBasisPoint S p.1) -
            g.eval (fun j => MvPolynomial.eval
              (fun _ : Fin 1 => p.1) (Gamma j))
        else
          A (fun j => p.2.2 * p.2.1 j) -
            p.2.2 * A p.2.1) := by
  unfold linearizationUniformFullCoeffQuadratic
  rw [FiniteQuadratic.eval_sum]
  simp_rw [FiniteQuadratic.eval_smul,
    linearizationUniformResidualQuadratic_eval]

/-! ### The four-query `ProductCheckInput` -/

/-- The full-coefficient linearization equations as one `ProductCheckInput`: equations are
indexed by a conjunction `(x, y, t)` and a coefficient vector, the global variables are the
points of `F^(S.card)` (an assignment is a function on that cube), and each equation reads four
of them. -/
noncomputable def linearizationUniformProductCheckInput
    {D d rOld : ℕ} (S : Finset F) (hD : D ≤ S.card)
    (alpha : Fin D → F) (coreValue : F)
    (g : LDF F d rOld)
    (Gamma : Fin d → MvPolynomial (Fin 1) F) :
    ProductCheckInput F (Fintype.card (Fin S.card → F)) :=
  finiteQuadraticFamilyProductCheckInput
    (fun v => v) (fun _ => 1)
    (fun e : linearizationConjunctionIndex S × (Fin 3 → F) =>
      linearizationUniformProductCheckReadPoint S hD alpha e.1)
    (fun e : linearizationConjunctionIndex S × (Fin 3 → F) =>
      linearizationUniformFullCoeffQuadratic S coreValue
        g Gamma e.1 e.2)

instance linearizationUniformProductCheckInput_eqInFintype
    {D d rOld : ℕ} (S : Finset F) (hD : D ≤ S.card)
    (alpha : Fin D → F) (coreValue : F)
    (g : LDF F d rOld)
    (Gamma : Fin d → MvPolynomial (Fin 1) F) :
    Fintype (linearizationUniformProductCheckInput S hD alpha coreValue g Gamma).EqIn := by
  change Fintype (linearizationConjunctionIndex S × (Fin 3 → F))
  infer_instance

instance linearizationUniformProductCheckInput_eqInNonempty
    {D d rOld : ℕ} (S : Finset F) (hD : D ≤ S.card)
    (alpha : Fin D → F) (coreValue : F)
    (g : LDF F d rOld)
    (Gamma : Fin d → MvPolynomial (Fin 1) F) :
    Nonempty (linearizationUniformProductCheckInput S hD alpha coreValue g Gamma).EqIn := by
  change Nonempty (linearizationConjunctionIndex S × (Fin 3 → F))
  infer_instance

@[simp] theorem linearizationUniformProductCheckInput_queryArity
    {D d rOld : ℕ} (S : Finset F) (hD : D ≤ S.card)
    (alpha : Fin D → F) (coreValue : F)
    (g : LDF F d rOld)
    (Gamma : Fin d → MvPolynomial (Fin 1) F) :
    (linearizationUniformProductCheckInput S hD alpha coreValue g Gamma).queryArity =
      4 := by
  simp [linearizationUniformProductCheckInput,
    finiteQuadraticFamilyProductCheckInput]

/-- The raw value of each equation `(p, coeff)` of `linearizationUniformProductCheckInput`,
under the assignment `v ↦ f.eval v`, equals the corresponding equation of the full-coefficient
system of `linearizationUniformResidualConjunctionSystem` at `f`. -/
theorem linearizationUniformProductCheckInput_rawEval_eq_fullCoeffSystem_eval
    {D d rOld rNew : ℕ} (S : Finset F) (hD : D ≤ S.card)
    (alpha : Fin D → F) (coreValue : F)
    (g : LDF F d rOld)
    (Gamma : Fin d → MvPolynomial (Fin 1) F)
    (hwindow : 1 ≤ rNew)
    (f : LDF F S.card rNew)
    (e : linearizationConjunctionIndex S × (Fin 3 → F)) :
    (linearizationUniformProductCheckInput S hD alpha coreValue g Gamma).rawEval e
        (finiteQuadraticFamilyAssignment (fun v => f.eval v)) =
      (RestrictedConjunctionSystem.fullCoeffSystem
        (linearizationUniformResidualConjunctionSystem S hD alpha coreValue
          g Gamma hwindow)).evalEq e (fun _ => f) (fun _ => 0) := by
  rcases e with ⟨p, coeff⟩
  unfold linearizationUniformProductCheckInput
  rw [finiteQuadraticFamilyProductCheckInput_rawEval_eq]
  unfold linearizationUniformFullCoeffQuadratic
  rw [FiniteQuadratic.eval_sum]
  simp_rw [FiniteQuadratic.eval_smul,
    linearizationUniformResidualQuadratic_eval]
  rfl

/-- Completeness of the linearization table: if the old LDF `g` of degree `s` satisfies the old
equation (`∑ᵢ αᵢ · g(Γ(xᵢ)) = coreValue`), `Γ` has degree at most `D - 1`,
`s · (D - 1) ≤ |S| - 1` and `1 ≤ rNew`, then some assignment of
`linearizationUniformProductCheckInput` satisfies every equation. The assignment is
`v ↦ f.eval v` for the encoding `linearizationEncodingLDF S g Gamma`. -/
theorem linearizationUniformProductCheckInput_complete
    {D d s rNew : ℕ} (S : Finset F) (hS : S.Nonempty)
    (hD : D ≤ S.card) (alpha : Fin D → F) (coreValue : F)
    (g : LDF F d s)
    (Gamma : Fin d → MvPolynomial (Fin 1) F)
    (hGamma : ∀ i, (Gamma i).totalDegree ≤ D - 1)
    (hdegree : s * (D - 1) ≤ S.card - 1)
    (hOld : (∑ i : Fin D, alpha i *
      g.eval (fun j => MvPolynomial.eval
        (fun _ : Fin 1 =>
          ((Finset.equivFin S).symm (Fin.castLE hD i) : F)) (Gamma j))) = coreValue)
    (hwindow : 1 ≤ rNew) :
    ∃ a : (prodCheckInputSystem
      (linearizationUniformProductCheckInput S hD alpha coreValue g Gamma)).Assignment,
      a.satFrac = 1 := by
  classical
  let f : LDF F S.card rNew :=
    (linearizationEncodingLDF S g Gamma).ofLE hwindow
  let a : (prodCheckInputSystem
      (linearizationUniformProductCheckInput S hD alpha coreValue g Gamma)).Assignment :=
    { active := fun e => Empty.elim e
      core := finiteQuadraticFamilyAssignment (fun v => f.eval v) }
  refine ⟨a, ?_⟩
  unfold RestrictedEqSystem.Assignment.satFrac
  rw [dite_eq_right (Fintype.card_ne_zero :
    Fintype.card (prodCheckInputSystem
      (linearizationUniformProductCheckInput S hD alpha coreValue g Gamma)).EqIdx ≠ 0)]
  have hconj : ∀ p : linearizationConjunctionIndex S,
      linearizationUniformConjunctionSatisfied S hD alpha coreValue
        f g Gamma p :=
    linearizationUniformConjunction_extension_of_sub_one
      S hS hD alpha coreValue g Gamma hGamma hdegree hOld
  have hraw : ∀ e : linearizationConjunctionIndex S × (Fin 3 → F),
      (linearizationUniformProductCheckInput S hD alpha coreValue g Gamma).rawEval e
          (finiteQuadraticFamilyAssignment (fun v => f.eval v)) = 0 := by
    intro e
    rcases e with ⟨p, coeff⟩
    rw [linearizationUniformProductCheckInput_rawEval_eq_fullCoeffSystem_eval
      S hD alpha coreValue g Gamma hwindow f (p, coeff)]
    have hfull :=
      (linearizationUniformResidualConjunctionSystem_fullySat_iff
        S hD alpha coreValue g Gamma hwindow f).2 hconj
    change ∑ tag, coeff tag *
      (linearizationUniformResidualConjunctionSystem S hD alpha coreValue
        g Gamma hwindow).evalResidual p tag (fun _ => f) (fun _ => 0) = 0
    apply Finset.sum_eq_zero
    intro tag _htag
    rw [hfull p tag, mul_zero]
  have hfilter :
      ((Finset.univ : Finset
        (linearizationUniformProductCheckInput S hD alpha coreValue g Gamma).EqIn).filter
        (fun e =>
          (prodCheckInputSystem
            (linearizationUniformProductCheckInput S hD alpha coreValue g Gamma)).evalEq
              e a.active a.core = 0)) = Finset.univ := by
    apply Finset.filter_eq_self.mpr
    intro e _he
    unfold linearizationUniformProductCheckInput at e ⊢
    change (linearizationUniformProductCheckInput S hD alpha coreValue g Gamma).rawEval
        e a.core = 0
    simpa [a] using hraw e
  rw [hfilter, Finset.card_univ]
  simp

end
end
end PCP.DFKRS
