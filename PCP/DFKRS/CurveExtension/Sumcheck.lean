import PCP.DFKRS.CurveExtension.SharedSystem
import PCP.DFKRS.SystemRepresentation

/-!
# DFKRS §5.8: the arithmetization coefficient family on a curve

After the §5.7 conjunction is replaced by full coefficient equations, the
equation-specific sum-check LDF occurs only through finitely many evaluations.
This file enumerates those evaluation sites (`SumcheckCoefficientTerm`) and forms the
polynomial `sumcheckCoefficientPolynomial` in the corresponding active variables, whose
value is the coefficient combination of the sum-check equations
(`sumcheckCoefficientPolynomial_eval_eq`).  This polynomial is the old equation fed to the
shared-active curve-extension system.
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ### The active evaluation sites -/

/-- The evaluation sites of one coefficient combination of sum-check equations: a root
site for each `z ∈ H`, a path site for each stage `k < d - 1`, a next-stage site for each
pair `(k, z)`, and one leaf site. -/
abbrev SumcheckCoefficientTerm (d : ℕ) (H : Finset F) :=
  H ⊕ (Fin (d - 1) ⊕ ((Fin (d - 1) × H) ⊕ Unit))

/-- The root evaluation site indexed by `z ∈ H`. -/
def sumcheckCoefficientRoot {d : ℕ} {H : Finset F} (z : H) :
    SumcheckCoefficientTerm (F := F) d H :=
  Sum.inl z

/-- The path evaluation site at stage `k`. -/
def sumcheckCoefficientPathLeft {d : ℕ} {H : Finset F} (k : Fin (d - 1)) :
    SumcheckCoefficientTerm (F := F) d H :=
  Sum.inr (Sum.inl k)

/-- The next-stage evaluation site of stage `k`, with last coordinate `z ∈ H`. -/
def sumcheckCoefficientPathRight {d : ℕ} {H : Finset F} (k : Fin (d - 1)) (z : H) :
    SumcheckCoefficientTerm (F := F) d H :=
  Sum.inr (Sum.inr (Sum.inl (k, z)))

/-- The leaf evaluation site. -/
def sumcheckCoefficientLeaf {d : ℕ} {H : Finset F} :
    SumcheckCoefficientTerm (F := F) d H :=
  Sum.inr (Sum.inr (Sum.inr ()))

/-- A fixed enumeration of the evaluation sites by `Fin` of their cardinality, used to
index the polynomial variables. -/
noncomputable def sumcheckCoefficientTermEquiv {d : ℕ} (H : Finset F) :
    SumcheckCoefficientTerm (F := F) d H ≃
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) d H)) :=
  Fintype.equivFin _

/-- The point of the `(d + 1)`-dimensional sum-check domain read at each evaluation site,
for the outer point `x`: the stage-`0` node at `(z, 0, …, 0)` for a root site, the stage-`k`
node at the prefix `(x₀, …, x_k)` padded by zeros for a path site, the next-stage node at
that prefix followed by `z` for a next-stage site, and the leaf-stage node at `x`. -/
def sumcheckCoefficientTermPoint {d : ℕ} (H : Finset F)
    (nodes : Fin d → F) (hd : 0 < d) (x : Fin d → F) :
    SumcheckCoefficientTerm (F := F) d H → (Fin (d + 1) → F)
  | Sum.inl z =>
      sumcheckStageNode nodes ⟨0, hd⟩
        (sumcheckZeroTail (by omega)
          (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F)))
  | Sum.inr (Sum.inl k) =>
      let u : Fin (k.val + 1) → F :=
        fun i => x (Fin.castLE (by omega) i)
      sumcheckStageNode nodes (sumcheckPathStage k)
        (sumcheckZeroTail (by omega) u)
  | Sum.inr (Sum.inr (Sum.inl (k, z))) =>
      let u : Fin (k.val + 1) → F :=
        fun i => x (Fin.castLE (by omega) i)
      sumcheckStageNode nodes (sumcheckPathNext k)
        (sumcheckZeroTail (by omega) (Fin.snoc u (z : F)))
  | Sum.inr (Sum.inr (Sum.inr ())) =>
      sumcheckStageNode nodes (sumcheckLeafStage hd) x

/-- `sumcheckCoefficientTermPoint` reindexed by the enumeration
`sumcheckCoefficientTermEquiv`: the active point read by each polynomial variable. -/
def sumcheckCoefficientActivePoint {d : ℕ} (H : Finset F)
    (nodes : Fin d → F) (hd : 0 < d) (x : Fin d → F) :
    Fin (Fintype.card (SumcheckCoefficientTerm (F := F) d H)) →
      (Fin (d + 1) → F) :=
  fun i => sumcheckCoefficientTermPoint H nodes hd x
    ((sumcheckCoefficientTermEquiv H).symm i)

/-! ### The exact coefficient polynomial -/

/-- The affine polynomial in the evaluation-site variables whose value at the sum-check
LDF's evaluations is `∑ tag, coeff tag * (equation tag at x)`
(`sumcheckCoefficientPolynomial_eval_eq`).  The constant term collects the parts that do
not read the sum-check LDF: the root value and the leaf term `κ̂(x) · old(x)`. -/
def sumcheckCoefficientPolynomial {d r : ℕ} (H : Finset F)
    (κ : (Fin d → H) → F) (x : Fin d → F)
    (coeff : SumcheckEquationTag d → F)
    (old : LDF F d r) (rootValue : F) :
    MvPolynomial (Fin (Fintype.card (SumcheckCoefficientTerm (F := F) d H))) F :=
  MvPolynomial.C
      (-coeff SumcheckEquationTag.root * rootValue -
        coeff SumcheckEquationTag.leaf *
          (sumcheckKappaLDF H κ).eval x * old.eval x) +
    (∑ z : H,
      MvPolynomial.C (coeff SumcheckEquationTag.root) *
        MvPolynomial.X ((sumcheckCoefficientTermEquiv H)
          (sumcheckCoefficientRoot z))) +
    (∑ k : Fin (d - 1),
      MvPolynomial.C (coeff (.path k)) *
        MvPolynomial.X ((sumcheckCoefficientTermEquiv H)
          (sumcheckCoefficientPathLeft (H := H) k))) +
    (∑ k : Fin (d - 1), ∑ z : H,
      MvPolynomial.C (-coeff (.path k)) *
        MvPolynomial.X ((sumcheckCoefficientTermEquiv H)
          (sumcheckCoefficientPathRight (H := H) k z))) +
    MvPolynomial.C (coeff SumcheckEquationTag.leaf) *
      MvPolynomial.X ((sumcheckCoefficientTermEquiv H)
        (sumcheckCoefficientLeaf (H := H)))

/-- The three constructor families of `SumcheckEquationTag` as one finite sum type. -/
def sumcheckEquationTagEquiv (d : ℕ) :
    (Unit ⊕ (Fin (d - 1) ⊕ Unit)) ≃ SumcheckEquationTag d where
  toFun
    | Sum.inl _ => SumcheckEquationTag.root
    | Sum.inr (Sum.inl k) => SumcheckEquationTag.path k
    | Sum.inr (Sum.inr _) => SumcheckEquationTag.leaf
  invFun
    | SumcheckEquationTag.root => Sum.inl ()
    | SumcheckEquationTag.path k => Sum.inr (Sum.inl k)
    | SumcheckEquationTag.leaf => Sum.inr (Sum.inr ())
  left_inv := by
    intro u
    cases u with
    | inl u => cases u; rfl
    | inr u =>
        cases u with
        | inl k => rfl
        | inr u => cases u; rfl
  right_inv := by
    intro tag
    cases tag with
    | root => rfl
    | path k => rfl
    | leaf => rfl

omit [Fintype F] in
/-- Evaluating `sumcheckCoefficientPolynomial` at the values of `f` on the active points
gives the coefficient combination `∑ tag, coeff tag * sumcheckEquationValue … tag x f core`
of the sum-check equations, where `core` holds `rootValue` and the old LDF's values. -/
theorem sumcheckCoefficientPolynomial_eval_eq {d r : ℕ} (H : Finset F)
    (κ : (Fin d → H) → F) (nodes : Fin d → F) (hd : 0 < d)
    (x : Fin d → F) (coeff : SumcheckEquationTag d → F)
    (old : LDF F d r) (rootValue : F)
    (f : LDF F (d + 1) r)
    (core : SumcheckCore (F := F) d → F)
    (hcore : core = fun c =>
      match c with
      | Sum.inl _ => rootValue
      | Sum.inr y => old.eval y) :
    MvPolynomial.eval
        (fun i => f.eval (sumcheckCoefficientActivePoint H nodes hd x i))
        (sumcheckCoefficientPolynomial H κ x coeff old rootValue) =
      ∑ tag : SumcheckEquationTag d, coeff tag *
        sumcheckEquationValue H κ nodes hd tag x f core := by
  subst hcore
  classical
  unfold sumcheckCoefficientPolynomial sumcheckCoefficientActivePoint
    sumcheckCoefficientTermPoint
  simp only [MvPolynomial.eval_add, MvPolynomial.eval_C, MvPolynomial.eval_sum,
    MvPolynomial.eval_mul, MvPolynomial.eval_X]
  simp only [Equiv.symm_apply_apply, sumcheckCoefficientRoot,
    sumcheckCoefficientPathLeft, sumcheckCoefficientPathRight,
    sumcheckCoefficientLeaf]
  rw [← Fintype.sum_equiv (sumcheckEquationTagEquiv d)
    (fun u => coeff ((sumcheckEquationTagEquiv d) u) *
      sumcheckEquationValue H κ nodes hd ((sumcheckEquationTagEquiv d) u) x f
        (fun c => match c with
        | Sum.inl _ => rootValue
        | Sum.inr y => old.eval y))
    (fun tag => coeff tag *
      sumcheckEquationValue H κ nodes hd tag x f
        (fun c => match c with
        | Sum.inl _ => rootValue
        | Sum.inr y => old.eval y))
    (fun u => rfl)]
  dsimp [sumcheckEquationValue]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [sumcheckEquationTagEquiv]
  simp_rw [← Finset.mul_sum]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  ring

end
end
end PCP.DFKRS
