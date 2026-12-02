import PCP.DFKRS.Foundations
import PCP.DHK.ReedMuller.GridInterpolation

/-!
# DFKRS Claim 5.18: curve interpolation

For a finite set of distinct curve nodes `S ⊆ F`, this file constructs the univariate
low-degree function (`LDF`) of degree `≤ |S| - 1` interpolating prescribed values on `S`, used
by the curve-extension representation procedure of Dinur–Fischer–Kindler–Raz–Safra (DFKRS),
and proves Claim 5.18: the interpolation formula with Lagrange coefficients at every field
point, the Kronecker-delta values of the coefficients at the nodes, and uniqueness of the
interpolant.  The construction is the one-dimensional instance of the finite-grid Lagrange
interpolant, so its coefficients are evaluations of the grid-point indicators.
-/

namespace PCP.DFKRS
section

noncomputable section

open scoped BigOperators

variable {F : Type*} [Field F] [DecidableEq F]

/-! ### The one-dimensional grid and its interpolation basis -/

/-- The one-dimensional grid point corresponding to a node `i : S`. -/
def curveInterpolationNode {S : Finset F} (i : S) :
    DHK.ReedMuller.LDE.GridPoint S 1 :=
  fun _ => i

/-- The one-dimensional grid is canonically equivalent to its node set. -/
def curveInterpolationNodeEquiv (S : Finset F) :
    DHK.ReedMuller.LDE.GridPoint S 1 ≃ S where
  toFun y := y (0 : Fin 1)
  invFun i := curveInterpolationNode i
  left_inv := by
    intro y
    funext j
    have hj : j = (0 : Fin 1) := Fin.eq_zero j
    subst j
    rfl
  right_inv := by
    intro i
    rfl

/-- The univariate Lagrange interpolating polynomial for values on `S`. -/
def curveInterpolationPolynomial (S : Finset F) (v : S → F) :
    MvPolynomial (Fin 1) F :=
  DHK.ReedMuller.LDE.gridInterpolation S
    (fun y => v (y (0 : Fin 1)))

/-- The `[|S|-1, 1]` LDF interpolating the values `v` on `S`. -/
def curveInterpolationLDF (S : Finset F) (v : S → F) :
    LDF F 1 (S.card - 1) where
  poly := curveInterpolationPolynomial S v
  total_degree_le := by
    simpa [curveInterpolationPolynomial] using
      (DHK.ReedMuller.LDE.totalDegree_gridInterpolation_le S
        (fun y => v (y (0 : Fin 1))))

/-- The coefficient `κˣ(i)` is the value at `x` of the Lagrange basis at node `i`. -/
def curveInterpolationCoefficient (S : Finset F) (x : F) (i : S) : F :=
  MvPolynomial.eval (fun _ : Fin 1 => x)
    (DHK.ReedMuller.LDE.gridPointIndicator S (curveInterpolationNode i))

/-! ### Claim 5.18 identities -/

/-- The curve-interpolation formula at every field point. -/
theorem curveInterpolationLDF_eval (S : Finset F) (v : S → F) (x : F) :
    (curveInterpolationLDF S v).eval (fun _ => x) =
      ∑ i : S, curveInterpolationCoefficient S x i * v i := by
  unfold LDF.eval curveInterpolationLDF curveInterpolationPolynomial
  simp only [DHK.ReedMuller.LDE.gridInterpolation, map_sum, map_mul,
    MvPolynomial.eval_C]
  change
    (∑ y : DHK.ReedMuller.LDE.GridPoint S 1,
      v (y (0 : Fin 1)) *
        MvPolynomial.eval (fun _ : Fin 1 => x)
          (DHK.ReedMuller.LDE.gridPointIndicator S y)) =
      ∑ i : S,
        MvPolynomial.eval (fun _ : Fin 1 => x)
          (DHK.ReedMuller.LDE.gridPointIndicator S
            (curveInterpolationNode i)) * v i
  apply Fintype.sum_equiv (curveInterpolationNodeEquiv S)
  intro y
  have hy : y = curveInterpolationNode (y (0 : Fin 1)) := by
    funext j
    have hj : j = (0 : Fin 1) := Fin.eq_zero j
    subst j
    rfl
  rw [hy]
  exact mul_comm _ _

/-- The interpolant recovers its prescribed value at every interpolation node. -/
theorem curveInterpolationLDF_node (S : Finset F) (v : S → F) (i : S) :
    (curveInterpolationLDF S v).eval (fun _ => (i : F)) = v i := by
  unfold LDF.eval curveInterpolationLDF curveInterpolationPolynomial
  have hnode :
      (curveInterpolationNode i).val = (fun _ : Fin 1 => (i : F)) := by
    rfl
  rw [← hnode]
  exact DHK.ReedMuller.LDE.eval_gridInterpolation S
    (fun y => v (y (0 : Fin 1))) (curveInterpolationNode i)

/-- The interpolation coefficients have the Kronecker-delta values at the nodes. -/
theorem curveInterpolationCoefficient_node (S : Finset F) (i j : S) :
    curveInterpolationCoefficient S (j : F) i = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    unfold curveInterpolationCoefficient
    have hpoint :
        (fun _ : Fin 1 => (i : F)) =
          (curveInterpolationNode i).val := by
      rfl
    rw [hpoint]
    have hself := DHK.ReedMuller.LDE.eval_gridPointIndicator_self S
      (curveInterpolationNode i)
    simpa only [eq_self, ↓reduceIte] using hself
  · have hnode :
        curveInterpolationNode j ≠ curveInterpolationNode i := by
      intro h
      have hval : (j : F) = (i : F) := by
        exact congrArg (fun y => (y (0 : Fin 1) : F)) h
      apply hij
      exact Subtype.ext hval.symm
    simp only [hij, ↓reduceIte]
    unfold curveInterpolationCoefficient
    have hpoint :
        (fun _ : Fin 1 => (j : F)) =
          (curveInterpolationNode j).val := by
      rfl
    rw [hpoint]
    exact DHK.ReedMuller.LDE.eval_gridPointIndicator_eq_zero_of_ne S
      (curveInterpolationNode i) (curveInterpolationNode j) hnode

/--
Uniqueness in Claim 5.18: a total-degree `≤ |S|-1` univariate LDF with the
prescribed node values has the same polynomial as the constructed interpolant.
The hypothesis `S.Nonempty` is needed because `S.card - 1` truncates at `0`.
-/
theorem curveInterpolationLDF_unique (S : Finset F) (hS : S.Nonempty)
    (v : S → F) {p : LDF F 1 (S.card - 1)}
    (hp : ∀ i : S, p.eval (fun _ => (i : F)) = v i) :
    p.poly = (curveInterpolationLDF S v).poly := by
  let R : MvPolynomial (Fin 1) F :=
    p.poly - (curveInterpolationLDF S v).poly
  have hcard : S.card - 1 < S.card :=
    Nat.sub_lt (Finset.card_pos.mpr hS) (by decide)
  have hdeg : ∀ i : Fin 1, R.degreeOf i < S.card := by
    intro i
    have hi : i = (0 : Fin 1) := Fin.eq_zero i
    subst i
    have hpdeg :
        p.poly.degreeOf (0 : Fin 1) < S.card :=
      (MvPolynomial.degreeOf_le_totalDegree p.poly (0 : Fin 1)).trans_lt
        (p.total_degree_le.trans_lt hcard)
    have hqdeg :
        (curveInterpolationLDF S v).poly.degreeOf (0 : Fin 1) < S.card :=
      (MvPolynomial.degreeOf_le_totalDegree
        (curveInterpolationLDF S v).poly (0 : Fin 1)).trans_lt
        ((curveInterpolationLDF S v).total_degree_le.trans_lt hcard)
    exact (MvPolynomial.degreeOf_sub_le (0 : Fin 1) p.poly
      (curveInterpolationLDF S v).poly).trans_lt (max_lt hpdeg hqdeg)
  have heval :
      ∀ x : Fin 1 → F, (∀ i : Fin 1, x i ∈ S) → MvPolynomial.eval x R = 0 := by
    intro x hx
    have hxmem : x (0 : Fin 1) ∈ S := hx (0 : Fin 1)
    let i : S := ⟨x (0 : Fin 1), hxmem⟩
    have hxeq : x = (fun _ : Fin 1 => (i : F)) := by
      funext j
      have hj : j = (0 : Fin 1) := Fin.eq_zero j
      subst j
      rfl
    have hpval : MvPolynomial.eval x p.poly = v i := by
      rw [hxeq]
      exact hp i
    have hqval :
        MvPolynomial.eval x (curveInterpolationLDF S v).poly = v i := by
      rw [hxeq]
      exact curveInterpolationLDF_node S v i
    simp [R, hpval, hqval]
  have hRzero :=
    MvPolynomial.eq_zero_of_eval_zero_at_prod_finset R
      (fun _ : Fin 1 => S) hdeg heval
  exact sub_eq_zero.mp hRzero

end
end
end PCP.DFKRS
