import PCP.DFKRS.CurveExtension.Lemma58

/-!
# DFKRS Claim 5.25: linearizing interpolation

Claim 5.25 of Dinur–Fischer–Kindler–Raz–Safra (DFKRS), "PCP characterizations of NP, towards a
polynomially-small error-probability". The linearization procedure stores the values of an old
low-degree function (LDF) `g` along a curve `Γ` at the nodes of `S` as the coefficients of a
homogeneous linear LDF `L_g` on `F^S.card` (`linearizationEncodingLDF`). Composing `L_g` with the
univariate Lagrange interpolation basis of `S` reconstructs `g ∘ Γ` on the whole curve
(`linearizationInterpolation_reconstruct`).
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The univariate LDF which is one at a selected node and zero at the other
interpolation nodes. -/
def linearizationBasisLDF {S : Finset F} (i : S) : LDF F 1 (S.card - 1) :=
  curveInterpolationLDF S (fun j => if i = j then 1 else 0)

/-- The interpolation basis, reindexed by the coordinate type `Fin S.card`. -/
def linearizationBasisSubstitution (S : Finset F) (i : Fin S.card) :
    MvPolynomial (Fin 1) F :=
  (linearizationBasisLDF ((Finset.equivFin S).symm i)).poly

omit [Fintype F] in
theorem linearizationBasisSubstitution_degree_le (S : Finset F) (i : Fin S.card) :
    (linearizationBasisSubstitution S i).totalDegree ≤ S.card - 1 := by
  exact (linearizationBasisLDF ((Finset.equivFin S).symm i)).total_degree_le

/-- The coefficient vector of the linear encoding `L_g`. -/
def linearizationEncodingCoefficients {d r : ℕ}
    (S : Finset F) (g : LDF F d r)
    (Γ : Fin d → MvPolynomial (Fin 1) F) : Fin S.card → F :=
  fun i => g.eval (fun j =>
    MvPolynomial.eval (fun _ : Fin 1 => ((Finset.equivFin S).symm i : F)) (Γ j))

/-- The homogeneous linear LDF `L_g` from DFKRS (5.24). -/
def linearizationEncodingLDF {d r : ℕ}
    (S : Finset F) (g : LDF F d r)
    (Γ : Fin d → MvPolynomial (Fin 1) F) : LDF F S.card 1 where
  poly := MvPolynomial.linearComb (linearizationEncodingCoefficients S g Γ)
  total_degree_le := MvPolynomial.linearComb_totalDegree_le _

omit [Fintype F] [DecidableEq F] in
theorem linearizationEncodingLDF_eval {d r : ℕ}
    (S : Finset F) (g : LDF F d r)
    (Γ : Fin d → MvPolynomial (Fin 1) F) (y : Fin S.card → F) :
    (linearizationEncodingLDF S g Γ).eval y =
      ∑ i : Fin S.card, y i * linearizationEncodingCoefficients S g Γ i := by
  change MvPolynomial.eval y
      (MvPolynomial.linearComb (linearizationEncodingCoefficients S g Γ)) = _
  exact MvPolynomial.linearComb_eval _ _

/-- The vector of basis values at a field point. -/
def linearizationBasisPoint (S : Finset F) (x : F) : Fin S.card → F :=
  fun i => (linearizationBasisLDF ((Finset.equivFin S).symm i)).eval
    (fun _ : Fin 1 => x)

omit [Fintype F] in
theorem linearizationBasisPoint_node_coord {S : Finset F}
    (i : Fin S.card) (j : S) :
    linearizationBasisPoint S (j : F) i =
      if (Finset.equivFin S).symm i = j then 1 else 0 := by
  unfold linearizationBasisPoint linearizationBasisLDF
  rw [curveInterpolationLDF_node]

omit [Fintype F] in
theorem linearizationEncodingLDF_eval_basis_node {d r : ℕ}
    (S : Finset F) (g : LDF F d r)
    (Γ : Fin d → MvPolynomial (Fin 1) F) (j : S) :
    (linearizationEncodingLDF S g Γ).eval (linearizationBasisPoint S (j : F)) =
      g.eval (fun l =>
        MvPolynomial.eval (fun _ : Fin 1 => (j : F)) (Γ l)) := by
  rw [linearizationEncodingLDF_eval]
  let e := Finset.equivFin S
  have hsum :
      (∑ i : Fin S.card,
        linearizationBasisPoint S (j : F) i *
          linearizationEncodingCoefficients S g Γ i) =
        linearizationBasisPoint S (j : F) (e j) *
          linearizationEncodingCoefficients S g Γ (e j) := by
    refine Finset.sum_eq_single_of_mem (e j) (Finset.mem_univ _) ?_
    intro i _hi hne
    have hne' : (Finset.equivFin S).symm i ≠ j := by
      intro heq
      apply hne
      exact (e.symm_apply_eq).mp heq
    rw [linearizationBasisPoint_node_coord (S := S) i j, ite_eq_right hne']
    simp
  rw [hsum]
  simp [linearizationBasisPoint_node_coord, linearizationEncodingCoefficients, e]

/-- The LDF obtained by composing `L_g` with the interpolation basis. -/
noncomputable def linearizationEncodingCurveLDF {d r : ℕ}
    (S : Finset F) (g : LDF F d r)
    (Γ : Fin d → MvPolynomial (Fin 1) F) : LDF F 1 (S.card - 1) :=
  ((linearizationEncodingLDF S g Γ).comp
      (linearizationBasisSubstitution S)
      (linearizationBasisSubstitution_degree_le S)).ofLE (by
        simp)

omit [Fintype F] in
theorem linearizationEncodingCurveLDF_eval {d r : ℕ}
    (S : Finset F) (g : LDF F d r)
    (Γ : Fin d → MvPolynomial (Fin 1) F) (x : F) :
    (linearizationEncodingCurveLDF S g Γ).eval (fun _ : Fin 1 => x) =
      (linearizationEncodingLDF S g Γ).eval (linearizationBasisPoint S x) := by
  unfold linearizationEncodingCurveLDF
  rw [LDF.ofLE_eval, LDF.comp_eval]
  rfl

/-! ### Claim 5.25 -/

omit [Fintype F] in
/-- **DFKRS Claim 5.25.** Let `S` be nonempty, `g` an LDF of degree at most `r`, and `Γ` a curve
with `deg Γᵢ ≤ D`, where `r · D ≤ |S| - 1`. Then the linear encoding `L_g` composed with the
interpolation basis of `S` is the polynomial `g ∘ Γ`. -/
theorem linearizationInterpolation_reconstruct {S : Finset F} {d r D : ℕ}
    (hS : S.Nonempty) (g : LDF F d r)
    (Γ : Fin d → MvPolynomial (Fin 1) F)
    (hΓ : ∀ i, (Γ i).totalDegree ≤ D)
    (hdegree : r * D ≤ S.card - 1) :
    (linearizationEncodingCurveLDF S g Γ).poly =
      (g.comp Γ hΓ).poly := by
  let v := curveExtensionNodeValues S g Γ
  have hleft : ∀ i : S,
      (linearizationEncodingCurveLDF S g Γ).eval (fun _ : Fin 1 => (i : F)) = v i := by
    intro i
    rw [linearizationEncodingCurveLDF_eval]
    exact linearizationEncodingLDF_eval_basis_node S g Γ i
  let right : LDF F 1 (S.card - 1) := (g.comp Γ hΓ).ofLE hdegree
  have hright : ∀ i : S, right.eval (fun _ : Fin 1 => (i : F)) = v i := by
    intro i
    change (g.comp Γ hΓ).eval (fun _ : Fin 1 => (i : F)) = _
    rw [LDF.comp_eval]
    rfl
  have hleft_poly := curveInterpolationLDF_unique S hS v hleft
  have hright_poly := curveInterpolationLDF_unique S hS v hright
  calc
    (linearizationEncodingCurveLDF S g Γ).poly = (curveInterpolationLDF S v).poly :=
      hleft_poly
    _ = right.poly := hright_poly.symm
    _ = (g.comp Γ hΓ).poly := rfl

omit [Fintype F] in
theorem linearizationInterpolation_reconstruct_eval {S : Finset F} {d r D : ℕ}
    (hS : S.Nonempty) (g : LDF F d r)
    (Γ : Fin d → MvPolynomial (Fin 1) F)
    (hΓ : ∀ i, (Γ i).totalDegree ≤ D)
    (hdegree : r * D ≤ S.card - 1) (x : F) :
    (linearizationEncodingCurveLDF S g Γ).eval (fun _ : Fin 1 => x) =
      g.eval (fun j => MvPolynomial.eval (fun _ : Fin 1 => x) (Γ j)) := by
  have hpoly := linearizationInterpolation_reconstruct hS g Γ hΓ hdegree
  change MvPolynomial.eval (fun _ : Fin 1 => x)
      (linearizationEncodingCurveLDF S g Γ).poly = _
  rw [hpoly]
  change (g.comp Γ hΓ).eval (fun _ : Fin 1 => x) = _
  exact LDF.comp_eval g Γ hΓ (fun _ : Fin 1 => x)

end
end
end PCP.DFKRS
