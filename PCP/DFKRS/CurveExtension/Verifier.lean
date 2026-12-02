import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PCP.DFKRS.CurveExtension.Interpolation

/-!
# DFKRS Claim 5.19: curve-verifier agreement

Claim 5.19 of Dinur–Fischer–Kindler–Raz–Safra (DFKRS).  The curve verifier compares the curve
restriction of an old feasible low-degree function (`LDF`) with the univariate interpolant
reconstructed from the encoded nodal values.  After promoting both LDFs to one common degree
window, the disagreement bound is the finite-field Schwartz–Zippel estimate.  The event is
indexed by `F`, as in the paper; the proof transfers it to the equivalent space `Fin 1 → F`
where the LDF disagreement theorem `LDF.disagree_fraction` applies.
-/

namespace PCP.DFKRS
section

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The constant-coordinate identification of `Fin 1 → F` with `F`. -/
def curveVerifierOneCoordinateEquiv (F : Type*) : (Fin 1 → F) ≃ F where
  toFun x := x (0 : Fin 1)
  invFun x := fun _ => x
  left_inv := by
    intro x
    funext i
    have hi : i = (0 : Fin 1) := Fin.eq_zero i
    subst i
    rfl
  right_inv := by
    intro x
    rfl

/-- Agreement of two common-degree univariate LDFs at a field point. -/
def curveVerifierEvent {R : ℕ} (f g : LDF F 1 R) (x : F) : Prop :=
  f.eval (fun _ => x) = g.eval (fun _ => x)

omit [DecidableEq F] in
/-- Uniform agreement over field points equals agreement over univariate points. -/
theorem curveVerifierEvent_equiv {R : ℕ} (f g : LDF F 1 R) :
    Probability.eventProb (fun z : Fin 1 → F => f.eval z = g.eval z) =
      Probability.eventProb (curveVerifierEvent f g) := by
  apply Probability.eventProb_equiv (curveVerifierOneCoordinateEquiv F)
  intro z
  have hz : z = (fun _ : Fin 1 => z (0 : Fin 1)) := by
    funext i
    have hi : i = (0 : Fin 1) := Fin.eq_zero i
    subst i
    rfl
  rw [hz]
  rfl

/-- Two univariate LDFs of degree `≤ R` with different polynomials agree at fewer than a
`|F|^(-1/2)` fraction of field points, provided `R/|F| < |F|^(-1/2)`. -/
theorem curveVerifierAgreement_lt {R : ℕ} (f g : LDF F 1 R)
    (hne : f.poly ≠ g.poly)
    (herror : (R : ℝ) / (Fintype.card F : ℝ) <
      (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2)) :
    Probability.eventProb (curveVerifierEvent f g) <
      (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hdis := LDF.disagree_fraction hne
  calc
    Probability.eventProb (curveVerifierEvent f g) =
        Probability.eventProb (fun z : Fin 1 → F => f.eval z = g.eval z) := by
      symm
      exact curveVerifierEvent_equiv f g
    _ ≤ (R : ℝ) / (Fintype.card F : ℝ) := hdis
    _ < (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2) := herror

/--
DFKRS Claim 5.19.  Let `g` be the old feasible LDF and let `Γ` be the
polynomial curve.  The interpolant of arbitrary encoded nodal values either
is exactly the curve restriction of `g` (so every curve-verifier equation is
satisfied), or fewer than a `|F|^(-1/2)` fraction of those equations are satisfied.

The hypotheses `hSdeg` and `hcompdeg` place both LDFs in the common degree window `R`, and
`herror` is the requirement `R/|F| < |F|^(-1/2)`.
-/
theorem curveVerifierAlternative
    (S : Finset F) (v : S → F)
    {d r D R : ℕ} (g : LDF F d r)
    (Γ : Fin d → MvPolynomial (Fin 1) F)
    (hΓ : ∀ i, (Γ i).totalDegree ≤ D)
    (hSdeg : S.card - 1 ≤ R) (hcompdeg : r * D ≤ R)
    (herror : (R : ℝ) / (Fintype.card F : ℝ) <
      (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2)) :
    (curveInterpolationLDF S v).poly =
        (g.comp Γ hΓ).poly ∧
      (∀ x : F, (curveInterpolationLDF S v).eval (fun _ => x) =
        (g.comp Γ hΓ).eval (fun _ => x)) ∨
      Probability.eventProb (curveVerifierEvent
        (LDF.ofLE (r₂ := R) hSdeg (curveInterpolationLDF S v))
        (LDF.ofLE (r₂ := R) hcompdeg (g.comp Γ hΓ))) <
        (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2) := by
  by_cases heq : (curveInterpolationLDF S v).poly =
      (g.comp Γ hΓ).poly
  · left
    refine ⟨heq, ?_⟩
    intro x
    change MvPolynomial.eval (fun _ : Fin 1 => x)
        (curveInterpolationLDF S v).poly =
      MvPolynomial.eval (fun _ : Fin 1 => x) (g.comp Γ hΓ).poly
    rw [heq]
  · right
    have hne :
        (LDF.ofLE (r₂ := R) hSdeg (curveInterpolationLDF S v)).poly ≠
          (LDF.ofLE (r₂ := R) hcompdeg (g.comp Γ hΓ)).poly := by
      intro h
      apply heq
      exact h
    exact curveVerifierAgreement_lt
      (LDF.ofLE (r₂ := R) hSdeg (curveInterpolationLDF S v))
      (LDF.ofLE (r₂ := R) hcompdeg (g.comp Γ hΓ)) hne herror

end
end
end PCP.DFKRS
