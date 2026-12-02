import PCP.DFKRS.Linearization.Interpolation
import PCP.DFKRS.CurveExtension.Verifier

/-!
# DFKRS Claim 5.26: the linearization curve verifier

In the linearization step of Section 5 of Dinur–Fischer–Kindler–Raz–Safra, a new assignment `f`
is a homogeneous linear low-degree function (LDF) on `F^{|S|}`, indexed by the interpolation
nodes `S`. The verifier compares `f` at the interpolation-basis point of a random `x ∈ F` with the
old assignment `g` evaluated along the curve `Γ` at `x`. Claim 5.26: either the two agree at every
`x`, in which case `f` is the linear encoding of the values of `g` on the nodes (DFKRS (5.27)),
or they agree with probability less than `|F|^{-1/2}` (Schwartz–Zippel for univariate polynomials
of a common degree `R`).
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ### The linear-homogeneous evaluation identity -/

omit [Fintype F] [DecidableEq F] in
/-- A homogeneous polynomial of degree one is the linear form `y ↦ ∑ᵢ yᵢ · coeff(Xᵢ)`. -/
theorem linearizationHomogeneous_eval {m : ℕ}
    (p : MvPolynomial (Fin m) F) (hp : p.IsHomogeneous 1) :
    ∀ y : Fin m → F,
      MvPolynomial.eval y p =
        ∑ i : Fin m, y i * (p).coeff ((Finsupp.single i 1)) := by
  have hp' : p ∈ Submodule.span F (Set.range MvPolynomial.X) := by
    rw [← MvPolynomial.homogeneousSubmodule_one_eq_span_X]
    exact hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp'
  · intro x hx y
    rcases hx with ⟨i, rfl⟩
    rw [MvPolynomial.eval_X]
    simp only [MvPolynomial.coeff_X]
    simp [Finsupp.single_eq_single_iff]
  · intro y
    simp
  · intro p q hp hq ihp ihq y
    rw [MvPolynomial.eval_add, ihp y, ihq y]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
    rw [Finset.sum_add_distrib]
  · intro a p hp ihp y
    calc
      MvPolynomial.eval y (a • p) =
          a * MvPolynomial.eval y p := by
            rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul,
              MvPolynomial.eval_C]
      _ = a * ∑ i : Fin m,
          y i * (p).coeff ((Finsupp.single i 1)) := by rw [ihp y]
      _ = ∑ i : Fin m,
          y i * ((a • p)).coeff ((Finsupp.single i 1)) := by
        simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq,
          MvPolynomial.coeff_C_mul]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring

omit [Fintype F] in
theorem linearizationHomogeneous_eval_basis_node {S : Finset F}
    (f : LDF F S.card 1) (hf : f.poly.IsHomogeneous 1) (j : S) :
    f.eval (linearizationBasisPoint S (j : F)) =
      (f.poly).coeff ((Finsupp.single (Finset.equivFin S j) 1)) := by
  change MvPolynomial.eval (linearizationBasisPoint S (j : F)) f.poly = _
  rw [linearizationHomogeneous_eval f.poly hf]
  let e := Finset.equivFin S
  have hsum :
      (∑ i : Fin S.card,
        linearizationBasisPoint S (j : F) i *
          (f.poly).coeff ((Finsupp.single i 1))) =
        linearizationBasisPoint S (j : F) (e j) *
          (f.poly).coeff ((Finsupp.single (e j) 1)) := by
    refine Finset.sum_eq_single_of_mem (e j) (Finset.mem_univ _) ?_
    intro i _hi hne
    have hne' : (Finset.equivFin S).symm i ≠ j := by
      intro heq
      apply hne
      exact (e.symm_apply_eq).mp heq
    rw [linearizationBasisPoint_node_coord (S := S) i j, ite_eq_right hne']
    simp
  rw [hsum, linearizationBasisPoint_node_coord (S := S) (e j) j]
  simp [e]

/-! ### The curve-verifier event -/

/-- The new assignment `f` restricted to the interpolation curve: the univariate LDF
`x ↦ f(linearizationBasisPoint S x)` of degree at most `|S| - 1`. -/
noncomputable def linearizationCurveAssignmentLDF
    (S : Finset F) (f : LDF F S.card 1) : LDF F 1 (S.card - 1) :=
  ((f.comp (linearizationBasisSubstitution S)
      (linearizationBasisSubstitution_degree_le S)).ofLE (by
        simp))

omit [Fintype F] in
theorem linearizationCurveAssignmentLDF_eval
    (S : Finset F) (f : LDF F S.card 1) (x : F) :
    (linearizationCurveAssignmentLDF S f).eval (fun _ : Fin 1 => x) =
      f.eval (linearizationBasisPoint S x) := by
  unfold linearizationCurveAssignmentLDF
  rw [LDF.ofLE_eval, LDF.comp_eval]
  rfl

/-- The curve-verifier event at `x ∈ F`: the new assignment `f` at the interpolation-basis point
`linearizationBasisPoint S x` equals the old assignment `g` at the curve point `Γ(x)`. -/
def linearizationCurveVerifierEvent
    (S : Finset F) {d r : ℕ} (f : LDF F S.card 1)
    (g : LDF F d r) (Γ : Fin d → MvPolynomial (Fin 1) F) (x : F) : Prop :=
  f.eval (linearizationBasisPoint S x) =
    g.eval (fun j => MvPolynomial.eval (fun _ : Fin 1 => x) (Γ j))

omit [Fintype F] in
theorem linearizationCurveVerifierEvent_eq_common
    (S : Finset F) {d r D R : ℕ} (f : LDF F S.card 1)
    (g : LDF F d r) (Γ : Fin d → MvPolynomial (Fin 1) F)
    (hΓ : ∀ i, (Γ i).totalDegree ≤ D)
    (hleft : S.card - 1 ≤ R) (hright : r * D ≤ R) :
    (fun x : F => linearizationCurveVerifierEvent S f g Γ x) =
      (fun x : F => curveVerifierEvent
        (LDF.ofLE (r₂ := R) hleft (linearizationCurveAssignmentLDF S f))
        (LDF.ofLE (r₂ := R) hright (g.comp Γ hΓ)) x) := by
  funext x
  apply propext
  unfold linearizationCurveVerifierEvent curveVerifierEvent
  rw [LDF.ofLE_eval, LDF.ofLE_eval]
  rw [linearizationCurveAssignmentLDF_eval, LDF.comp_eval]

/-! ### Claim 5.26 -/

/-- **Claim 5.26 of DFKRS.** Let `f` be homogeneous linear, let the curve `Γ` have coordinates of
degree at most `D`, and let `R` bound both `|S| - 1` and `r * D` with `R / |F| < |F|^{-1/2}`.
Then either the curve-verifier event holds at every `x ∈ F` and `f(y) = ∑ᵢ yᵢ cᵢ` with `cᵢ` the
value of `g` along `Γ` at the `i`-th node (the encoding identity (5.27)), or the event has
probability less than `|F|^{-1/2}`. The common degree `R` is a parameter, supplied by the caller. -/
theorem linearizationCurveVerifierAlternative
    (S : Finset F) {d r D R : ℕ} (f : LDF F S.card 1)
    (hf : f.poly.IsHomogeneous 1)
    (g : LDF F d r)
    (Γ : Fin d → MvPolynomial (Fin 1) F)
    (hΓ : ∀ i, (Γ i).totalDegree ≤ D)
    (hleft : S.card - 1 ≤ R) (hright : r * D ≤ R)
    (herror : (R : ℝ) / (Fintype.card F : ℝ) <
      (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2)) :
    ((∀ x : F, linearizationCurveVerifierEvent S f g Γ x) ∧
      (∀ y : Fin S.card → F,
        f.eval y = ∑ i : Fin S.card,
          y i * linearizationEncodingCoefficients S g Γ i)) ∨
      Probability.eventProb (linearizationCurveVerifierEvent S f g Γ) <
        (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2) := by
  let fCurve : LDF F 1 R :=
    LDF.ofLE (r₂ := R) hleft (linearizationCurveAssignmentLDF S f)
  let gCurve : LDF F 1 R :=
    LDF.ofLE (r₂ := R) hright (g.comp Γ hΓ)
  have hevent :
      (fun x : F => linearizationCurveVerifierEvent S f g Γ x) =
        (fun x : F => curveVerifierEvent fCurve gCurve x) := by
    simpa [fCurve, gCurve] using
      (linearizationCurveVerifierEvent_eq_common S f g Γ hΓ hleft hright)
  by_cases heq : fCurve.poly = gCurve.poly
  · left
    have hall : ∀ x : F, linearizationCurveVerifierEvent S f g Γ x := by
      intro x
      have hx : curveVerifierEvent fCurve gCurve x := by
        unfold curveVerifierEvent
        change MvPolynomial.eval (fun _ : Fin 1 => x) fCurve.poly =
          MvPolynomial.eval (fun _ : Fin 1 => x) gCurve.poly
        rw [heq]
      have hfun := congrFun hevent x
      rw [hfun]
      exact hx
    refine ⟨hall, ?_⟩
    intro y
    change MvPolynomial.eval y f.poly = _
    rw [linearizationHomogeneous_eval f.poly hf]
    have hcoeff : ∀ i : Fin S.card,
        (f.poly).coeff ((Finsupp.single i 1)) =
          linearizationEncodingCoefficients S g Γ i := by
      intro i
      let e := Finset.equivFin S
      let j : S := e.symm i
      have hnode := hall (j : F)
      have hbasis := linearizationHomogeneous_eval_basis_node f hf j
      calc
        (f.poly).coeff ((Finsupp.single i 1)) =
            (f.poly).coeff ((Finsupp.single (e j) 1)) := by
              simp [j]
        _ = f.eval (linearizationBasisPoint S (j : F)) := hbasis.symm
        _ = g.eval (fun l =>
            MvPolynomial.eval (fun _ : Fin 1 => (j : F)) (Γ l)) := hnode
        _ = linearizationEncodingCoefficients S g Γ i := by
          simp [linearizationEncodingCoefficients, j, e]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hcoeff i]
  · right
    calc
      Probability.eventProb (linearizationCurveVerifierEvent S f g Γ) =
          Probability.eventProb (fun x : F => curveVerifierEvent fCurve gCurve x) := by
            exact congrArg (fun h : F → Prop => Probability.eventProb h) hevent
      _ < (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2) :=
        curveVerifierAgreement_lt fCurve gCurve heq herror

end
end
end PCP.DFKRS
