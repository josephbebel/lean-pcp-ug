import PCP.DFKRS.CurveExtension.Verifier

/-!
# DFKRS Claim 5.20: curve-equation simulation

Claim 5.20 of Dinur–Fischer–Kindler–Raz–Safra (DFKRS): once the curve interpolant agrees with
the old low-degree function `g` on the whole curve, its values at the selected nodes agree with
the old active-variable values.  Any active polynomial equation therefore has the same value
before and after the replacement by the encoded nodal variables.  Core values and equation
coefficients may be absorbed into the polynomial `ψ`.
-/

namespace PCP.DFKRS
section

noncomputable section

variable {F : Type*} [Field F] [DecidableEq F]

/-- Agreement of the interpolant with the curve restriction transports the
values of all selected active variables to their encoded nodal variables. -/
theorem curveCondensedValues_eq_old
    (S : Finset F) (v : S → F)
    {d r D : ℕ} (g : LDF F d r)
    (Γ : Fin d → MvPolynomial (Fin 1) F)
    (hΓ : ∀ i, (Γ i).totalDegree ≤ D)
    (hcurve : (curveInterpolationLDF S v).poly =
      (g.comp Γ hΓ).poly)
    {m : ℕ} (activeNode : Fin m → S)
    (activePoint : Fin m → (Fin d → F))
    (hΓnode : ∀ j i,
      MvPolynomial.eval (fun _ : Fin 1 => (activeNode j : F)) (Γ i) =
        activePoint j i) :
    ∀ j, v (activeNode j) = g.eval (activePoint j) := by
  intro j
  have hnode :
      (g.comp Γ hΓ).eval (fun _ => (activeNode j : F)) =
        g.eval (activePoint j) := by
    rw [LDF.comp_eval]
    congr 1
    funext i
    exact hΓnode j i
  calc
    v (activeNode j) =
        (curveInterpolationLDF S v).eval
          (fun _ => (activeNode j : F)) := by
            symm
            exact curveInterpolationLDF_node S v (activeNode j)
    _ = (g.comp Γ hΓ).eval
          (fun _ => (activeNode j : F)) := by
            change MvPolynomial.eval (fun _ : Fin 1 => (activeNode j : F))
              (curveInterpolationLDF S v).poly =
              MvPolynomial.eval (fun _ : Fin 1 => (activeNode j : F))
                (g.comp Γ hΓ).poly
            rw [hcurve]
    _ = g.eval (activePoint j) := hnode

/--
DFKRS Claim 5.20.  Replacing the active values in an equation by the encoded
nodal values preserves the equation value whenever the curve interpolant is
the old assignment restricted to the curve.
-/
theorem curveEquation_simulation
    (S : Finset F) (v : S → F)
    {d r D : ℕ} (g : LDF F d r)
    (Γ : Fin d → MvPolynomial (Fin 1) F)
    (hΓ : ∀ i, (Γ i).totalDegree ≤ D)
    (hcurve : (curveInterpolationLDF S v).poly =
      (g.comp Γ hΓ).poly)
    {m : ℕ} (activeNode : Fin m → S)
    (activePoint : Fin m → (Fin d → F))
    (hΓnode : ∀ j i,
      MvPolynomial.eval (fun _ : Fin 1 => (activeNode j : F)) (Γ i) =
        activePoint j i)
    (ψ : MvPolynomial (Fin m) F) :
    MvPolynomial.eval (fun j => g.eval (activePoint j)) ψ =
      MvPolynomial.eval (fun j => v (activeNode j)) ψ := by
  have hvalues := curveCondensedValues_eq_old S v g Γ hΓ hcurve
    activeNode activePoint hΓnode
  have hfun : (fun j => v (activeNode j)) =
      (fun j => g.eval (activePoint j)) := by
    funext j
    exact hvalues j
  rw [hfun]

/-- The satisfaction predicate for an active equation is invariant under the
curve substitution. -/
theorem curveEquation_simulation_iff_zero
    (S : Finset F) (v : S → F)
    {d r D : ℕ} (g : LDF F d r)
    (Γ : Fin d → MvPolynomial (Fin 1) F)
    (hΓ : ∀ i, (Γ i).totalDegree ≤ D)
    (hcurve : (curveInterpolationLDF S v).poly =
      (g.comp Γ hΓ).poly)
    {m : ℕ} (activeNode : Fin m → S)
    (activePoint : Fin m → (Fin d → F))
    (hΓnode : ∀ j i,
      MvPolynomial.eval (fun _ : Fin 1 => (activeNode j : F)) (Γ i) =
        activePoint j i)
    (ψ : MvPolynomial (Fin m) F) :
    (MvPolynomial.eval (fun j => g.eval (activePoint j)) ψ = 0) ↔
      (MvPolynomial.eval (fun j => v (activeNode j)) ψ = 0) := by
  rw [curveEquation_simulation S v g Γ hΓ hcurve
    activeNode activePoint hΓnode ψ]

end
end
end PCP.DFKRS
