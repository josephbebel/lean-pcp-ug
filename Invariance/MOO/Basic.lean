import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Probability.FiniteMass.Basic

/-!
# Scalar hypercontractivity on finite probability spaces

This file contains the finite scalar probability-space version of the hypercontractivity
definitions of Mossel–O'Donnell–Oleszkiewicz (MOO), "Noise stability of functions with low
influences: invariance and optimality", Section 3.2. The paper calls a random variable `Y`
`(p,q,eta)`-hypercontractive when `‖a + eta Y‖_q ≤ ‖a + Y‖_p` for every scalar shift `a`.

The finite replacement arguments often use the root-free `2 → 4` form
`E (a + eta Y)^4 ≤ (E (a + Y)^2)^2`, so both the norm definition and that algebraic
fourth-moment form are defined here.
-/

namespace Invariance.MOO
section

open Probability

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/--
Finite weighted `L^q` moment with a natural-number exponent.

This is the moment under the finite probability mass, before taking the
`q`-th root.
-/
def lpMomentNat (P : FiniteProbabilityMass Ω) (q : ℕ) (X : Ω → ℝ) : ℝ :=
  P.avg fun ω : Ω => |X ω| ^ q

/-- Finite weighted `L^q` norm with a natural-number exponent. -/
def lpNormNat (P : FiniteProbabilityMass Ω) (q : ℕ) (X : Ω → ℝ) : ℝ :=
  Real.rpow (lpMomentNat P q X) ((q : ℝ)⁻¹)

/--
Finite weighted `L^q` moment with a real exponent.

This is the exponent convention of MOO's bounded-moment proposition (Section 3.2), where `q > 2`
is a real parameter.
-/
def lpMomentReal (P : FiniteProbabilityMass Ω) (q : ℝ) (X : Ω → ℝ) : ℝ :=
  P.avg fun ω : Ω => |X ω| ^ q

/-- Finite weighted `L^q` norm with a real exponent. -/
def lpNormReal (P : FiniteProbabilityMass Ω) (q : ℝ) (X : Ω → ℝ) : ℝ :=
  Real.rpow (lpMomentReal P q X) q⁻¹

/-- Finite weighted `L^2` norm. -/
def l2Norm (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) : ℝ :=
  Real.sqrt (P.secondMoment X)

lemma lpMomentReal_nonneg
    (P : FiniteProbabilityMass Ω) (q : ℝ) (X : Ω → ℝ) :
    0 ≤ lpMomentReal P q X := by
  exact P.avg_nonneg fun ω : Ω => Real.rpow_nonneg (abs_nonneg (X ω)) q

lemma lpNormReal_nonneg
    (P : FiniteProbabilityMass Ω) (q : ℝ) (X : Ω → ℝ) :
    0 ≤ lpNormReal P q X := by
  exact Real.rpow_nonneg (lpMomentReal_nonneg P q X) q⁻¹

lemma l2Norm_nonneg (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) :
    0 ≤ l2Norm P X := by
  exact Real.sqrt_nonneg _

@[simp] lemma lpMomentReal_two
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) :
    lpMomentReal P 2 X = P.secondMoment X := by
  unfold lpMomentReal FiniteProbabilityMass.secondMoment
  refine congrArg (FiniteProbabilityMass.avg P) ?_
  funext ω
  simp only [Real.rpow_ofNat, sq_abs]

@[simp] lemma lpNormReal_two_eq_l2Norm
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) :
    lpNormReal P 2 X = l2Norm P X := by
  unfold lpNormReal l2Norm
  rw [lpMomentReal_two]
  rw [Real.sqrt_eq_rpow]
  norm_num

/--
MOO scalar `(2,q,eta)` hypercontractivity for a finite random variable, with natural-number `q`:
`‖a + eta X‖_q ≤ ‖a + X‖_2` for every real `a`.
-/
def ScalarHypercontractive2qNat
    (P : FiniteProbabilityMass Ω) (q : ℕ) (eta : ℝ) (X : Ω → ℝ) : Prop :=
  ∀ a : ℝ, lpNormNat P q (fun ω : Ω => a + eta * X ω)
    ≤ l2Norm P (fun ω : Ω => a + X ω)

/--
MOO scalar `(2,q,eta)` hypercontractivity with real `q`: `‖a + eta X‖_q ≤ ‖a + X‖_2` for
every real `a`. This is the form used in MOO's bounded-moment proposition, where `q` is an
arbitrary real exponent.
-/
def ScalarHypercontractive2qReal
    (P : FiniteProbabilityMass Ω) (q eta : ℝ) (X : Ω → ℝ) : Prop :=
  ∀ a : ℝ, lpNormReal P q (fun ω : Ω => a + eta * X ω)
    ≤ l2Norm P (fun ω : Ω => a + X ω)

/--
Affine scalar `(2,q,eta)` hypercontractivity: `‖a + eta b X‖_q ≤ ‖a + b X‖_2` for all real
`a, b`.

MOO (Section 3.2) reduces hypercontractivity of an ensemble to that of all linear combinations
of its variables. For a single finite random variable, this is the two-parameter affine form.
-/
def ScalarAffineHypercontractive2qReal
    (P : FiniteProbabilityMass Ω) (q eta : ℝ) (X : Ω → ℝ) : Prop :=
  ∀ a b : ℝ, lpNormReal P q (fun ω : Ω => a + eta * b * X ω)
    ≤ l2Norm P (fun ω : Ω => a + b * X ω)

/--
Root-free scalar `2 → 4` hypercontractivity: `E |a + eta X|^4 ≤ (E (a + X)^2)^2` for every
real `a`.

This is equivalent to `(2,4,eta)` after taking fourth roots, but is the useful
form for the algebraic Wolff and replacement estimates.
-/
def ScalarFourthMomentHypercontractive
    (P : FiniteProbabilityMass Ω) (eta : ℝ) (X : Ω → ℝ) : Prop :=
  ∀ a : ℝ,
    P.fourthAbsMoment (fun ω : Ω => a + eta * X ω)
      ≤ (P.secondMoment (fun ω : Ω => a + X ω)) ^ (2 : ℕ)

@[simp] lemma lpMomentNat_four
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) :
    lpMomentNat P 4 X = P.fourthAbsMoment X := by
  rfl

lemma rpow_inv_four_le_sqrt_of_le_sq {A B : ℝ}
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hAB : A ≤ B ^ (2 : ℕ)) :
    Real.rpow A ((4 : ℝ)⁻¹) ≤ Real.sqrt B := by
  have hpow :
      Real.rpow A ((4 : ℝ)⁻¹)
        ≤ Real.rpow (B ^ (2 : ℕ)) ((4 : ℝ)⁻¹) :=
    Real.rpow_le_rpow hA0 hAB (by norm_num)
  calc
    Real.rpow A ((4 : ℝ)⁻¹)
        ≤ Real.rpow (B ^ (2 : ℕ)) ((4 : ℝ)⁻¹) := hpow
    _ = Real.sqrt B := by
        rw [← Real.rpow_natCast]
        change Real.rpow (Real.rpow B (2 : ℝ)) ((4 : ℝ)⁻¹) = Real.sqrt B
        calc
          Real.rpow (Real.rpow B (2 : ℝ)) ((4 : ℝ)⁻¹)
              = Real.rpow B (2 * ((4 : ℝ)⁻¹)) :=
                (Real.rpow_mul (x := B) hB0 (2 : ℝ) ((4 : ℝ)⁻¹)).symm
          _ = Real.sqrt B := by
              rw [Real.sqrt_eq_rpow]
              norm_num

/--
The root-free fourth-moment contraction implies scalar `(2,4,eta)` hypercontractivity in the
norm form `‖a + eta X‖_4 ≤ ‖a + X‖_2`.
-/
theorem scalarHypercontractive2qNat_four_of_fourthMoment
    {P : FiniteProbabilityMass Ω} {eta : ℝ} {X : Ω → ℝ}
    (h : ScalarFourthMomentHypercontractive P eta X) :
    ScalarHypercontractive2qNat P 4 eta X := by
  intro a
  have hA0 :
      0 ≤ P.fourthAbsMoment (fun ω : Ω => a + eta * X ω) :=
    P.avg_nonneg fun ω : Ω => pow_nonneg (abs_nonneg (a + eta * X ω)) 4
  have hB0 :
      0 ≤ P.secondMoment (fun ω : Ω => a + X ω) :=
    P.secondMoment_nonneg (fun ω : Ω => a + X ω)
  have hroot :=
    rpow_inv_four_le_sqrt_of_le_sq hA0 hB0 (h a)
  unfold lpNormNat l2Norm
  rw [lpMomentNat_four]
  exact hroot

end

end
end Invariance.MOO
