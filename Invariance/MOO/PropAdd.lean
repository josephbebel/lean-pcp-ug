import Invariance.MOO.PropBdd

/-!
# Hypercontractivity of Bernoulli-thinned random variables

The proposition of Mossel–O'Donnell–Oleszkiewicz (MOO), "Noise stability of functions with low
influences: invariance and optimality" (Section 3.2, proved in Appendix A), on thinned
variables: if `X` has mean zero and `V` is an independent Bernoulli variable with `P[V = 1] = rho`,
then `V X` is `(2,q,xi_q)`-hypercontractive with
`xi_q = ‖X‖_2 / (2 √(q-1) ‖X‖_q) · rho^(1/2 - 1/q)`.

This file proves the finite probability-space form of the Bernoulli-thinning argument. The
thinning bit is an independent coordinate of a product probability mass
(`bernoulliThinning`), not an assumed law of a random variable.
-/

namespace Invariance.MOO
section


open scoped BigOperators
open Probability

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- The Bernoulli law with `P[V = 1] = rho` and `P[V = 0] = 1 - rho`. -/
def bernoulliMass (rho : ℝ) (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1) :
    FiniteProbabilityMass Bool where
  weight b := if b then rho else 1 - rho
  nonneg b := by
    cases b <;> simp [hrho0, hrho1]
  total := by
    have h : (Finset.univ : Finset Bool) = {false, true} := by
      ext b
      cases b <;> simp
    rw [h]
    simp

@[simp] theorem bernoulliMass_avg {rho : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (F : Bool → ℝ) :
    (bernoulliMass rho hrho0 hrho1).avg F =
      (1 - rho) * F false + rho * F true := by
  unfold bernoulliMass FiniteProbabilityMass.avg
  have h : (Finset.univ : Finset Bool) = {false, true} := by
    ext b
    cases b <;> simp
  rw [h]
  simp

/-- The product law of an input and an independent Bernoulli thinning bit. -/
def bernoulliThinning (P : FiniteProbabilityMass Ω) (rho : ℝ)
    (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1) :
    FiniteProbabilityMass (Ω × Bool) :=
  P.prod (bernoulliMass rho hrho0 hrho1)

/-- The random variable `V * X`, represented on the product space. -/
def bernoulliThinnedValue (X : Ω → ℝ) : Ω × Bool → ℝ :=
  fun p => if p.2 then X p.1 else 0

/-! ### Exact moment and norm transport through the thinning bit -/

theorem bernoulliThinning_avg {rho : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) :
    (bernoulliThinning P rho hrho0 hrho1).avg (bernoulliThinnedValue X) =
      rho * P.avg X := by
  unfold bernoulliThinning
  have hprod := FiniteProbabilityMass.prod_avg P (bernoulliMass rho hrho0 hrho1)
    (fun x : Ω => fun b : Bool => bernoulliThinnedValue X (x, b))
  calc
    (P.prod (bernoulliMass rho hrho0 hrho1)).avg
        (fun p : Ω × Bool => bernoulliThinnedValue X p) =
        P.avg (fun x =>
          (bernoulliMass rho hrho0 hrho1).avg
            (fun b => bernoulliThinnedValue X (x, b))) := hprod
    _ = P.avg (fun x => rho * X x) := by
      congr 1
      funext x
      rw [bernoulliMass_avg hrho0 hrho1]
      simp [bernoulliThinnedValue]
    _ = rho * P.avg X := by
      unfold FiniteProbabilityMass.avg
      calc
        (∑ ω : Ω, P.weight ω * (rho * X ω)) =
            ∑ ω : Ω, rho * (P.weight ω * X ω) := by
              apply Finset.sum_congr rfl
              intro ω hω
              ring
        _ = rho * ∑ ω : Ω, P.weight ω * X ω := by
              rw [Finset.mul_sum]

theorem bernoulliThinning_lpMomentReal {rho q : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1) (hq : 0 < q)
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) :
    lpMomentReal (bernoulliThinning P rho hrho0 hrho1) q
        (bernoulliThinnedValue X) =
      rho * lpMomentReal P q X := by
  unfold bernoulliThinning lpMomentReal
  have hprod := FiniteProbabilityMass.prod_avg P (bernoulliMass rho hrho0 hrho1)
    (fun x : Ω => fun b : Bool =>
      |bernoulliThinnedValue X (x, b)| ^ q)
  calc
    (P.prod (bernoulliMass rho hrho0 hrho1)).avg
        (fun p : Ω × Bool => |bernoulliThinnedValue X p| ^ q) =
        P.avg (fun x =>
          (bernoulliMass rho hrho0 hrho1).avg
            (fun b => |bernoulliThinnedValue X (x, b)| ^ q)) := hprod
    _ = P.avg (fun x => rho * |X x| ^ q) := by
      congr 1
      funext x
      rw [bernoulliMass_avg hrho0 hrho1]
      simp [bernoulliThinnedValue, hq.ne']
    _ = rho * P.avg (fun x => |X x| ^ q) := by
      unfold FiniteProbabilityMass.avg
      calc
        (∑ ω : Ω, P.weight ω * (rho * |X ω| ^ q)) =
            ∑ ω : Ω, rho * (P.weight ω * |X ω| ^ q) := by
              apply Finset.sum_congr rfl
              intro ω hω
              ring
        _ = rho * ∑ ω : Ω, P.weight ω * |X ω| ^ q := by
              rw [Finset.mul_sum]

theorem bernoulliThinning_secondMoment {rho : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) :
    FiniteProbabilityMass.secondMoment
        (bernoulliThinning P rho hrho0 hrho1) (bernoulliThinnedValue X) =
      rho * FiniteProbabilityMass.secondMoment P X := by
  unfold bernoulliThinning FiniteProbabilityMass.secondMoment
  have hprod := FiniteProbabilityMass.prod_avg P (bernoulliMass rho hrho0 hrho1)
    (fun x : Ω => fun b : Bool =>
      (bernoulliThinnedValue X (x, b)) ^ (2 : ℕ))
  calc
    (P.prod (bernoulliMass rho hrho0 hrho1)).avg
        (fun p : Ω × Bool => (bernoulliThinnedValue X p) ^ (2 : ℕ)) =
        P.avg (fun x =>
          (bernoulliMass rho hrho0 hrho1).avg
            (fun b => (bernoulliThinnedValue X (x, b)) ^ (2 : ℕ))) := hprod
    _ = P.avg (fun x => rho * X x ^ (2 : ℕ)) := by
      congr 1
      funext x
      rw [bernoulliMass_avg hrho0 hrho1]
      simp [bernoulliThinnedValue]
    _ = rho * P.avg (fun x => X x ^ (2 : ℕ)) := by
      unfold FiniteProbabilityMass.avg
      calc
        (∑ ω : Ω, P.weight ω * (rho * X ω ^ (2 : ℕ))) =
            ∑ ω : Ω, rho * (P.weight ω * X ω ^ (2 : ℕ)) := by
              apply Finset.sum_congr rfl
              intro ω hω
              ring
        _ = rho * ∑ ω : Ω, P.weight ω * X ω ^ (2 : ℕ) := by
              rw [Finset.mul_sum]

theorem bernoulliThinning_lpNormReal {rho q : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1) (hq : 0 < q)
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) :
    lpNormReal (bernoulliThinning P rho hrho0 hrho1) q
        (bernoulliThinnedValue X) =
      rho ^ q⁻¹ * lpNormReal P q X := by
  unfold lpNormReal
  rw [bernoulliThinning_lpMomentReal hrho0 hrho1 hq]
  exact Real.mul_rpow hrho0 (lpMomentReal_nonneg P q X)

theorem bernoulliThinning_l2Norm {rho : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) :
    l2Norm (bernoulliThinning P rho hrho0 hrho1)
        (bernoulliThinnedValue X) =
      rho ^ ((1 : ℝ) / 2) * l2Norm P X := by
  unfold l2Norm
  rw [bernoulliThinning_secondMoment hrho0 hrho1]
  calc
    Real.sqrt (rho * FiniteProbabilityMass.secondMoment P X) =
        Real.sqrt rho * Real.sqrt (FiniteProbabilityMass.secondMoment P X) :=
      Real.sqrt_mul hrho0 _
    _ = rho ^ ((1 : ℝ) / 2) * l2Norm P X := by
      rw [Real.sqrt_eq_rpow]
      rfl

/-! ### Hypercontractivity of the thinned variable -/

/--
The finite affine form of MOO's thinning proposition: if `X` has mean zero, `2 ≤ q`, `0 ≤ eta`
and `eta · 2 √(q-1) ‖X‖_q ≤ ‖X‖_2`, then `V X` is affine
`(2,q,eta rho^(1/2 - 1/q))`-hypercontractive.

The hypothesis on `eta` is denominator-cleared, matching the finite form of the bounded-moment
proposition and remaining meaningful when `X` is zero. The conclusion uses the exact paper factor
`rho^(1/2 - 1/q)`.
-/
theorem scalarAffineHypercontractive2qReal_of_bernoulliThinning
    {rho q eta : ℝ}
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ)
    (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (hq : 2 ≤ q) (hmean : P.avg X = 0)
    (heta0 : 0 ≤ eta)
    (heta :
      eta * (2 * Real.sqrt (q - 1) * lpNormReal P q X) ≤ l2Norm P X) :
    ScalarAffineHypercontractive2qReal
      (bernoulliThinning P rho hrho0 hrho1) q
      (eta * rho ^ ((1 : ℝ) / 2 - q⁻¹))
      (bernoulliThinnedValue X) := by
  have hqpos : 0 < q := by linarith
  have hfac0 : 0 ≤ rho ^ ((1 : ℝ) / 2 - q⁻¹) :=
    Real.rpow_nonneg hrho0 _
  have hη0 : 0 ≤ eta * rho ^ ((1 : ℝ) / 2 - q⁻¹) :=
    mul_nonneg heta0 hfac0
  have hmean' :
      (bernoulliThinning P rho hrho0 hrho1).avg
          (bernoulliThinnedValue X) = 0 := by
    rw [bernoulliThinning_avg hrho0 hrho1, hmean]
    ring
  have hparam :
      (eta * rho ^ ((1 : ℝ) / 2 - q⁻¹)) *
          (2 * Real.sqrt (q - 1) *
            lpNormReal (bernoulliThinning P rho hrho0 hrho1) q
              (bernoulliThinnedValue X)) ≤
        l2Norm (bernoulliThinning P rho hrho0 hrho1)
          (bernoulliThinnedValue X) := by
    rw [bernoulliThinning_lpNormReal hrho0 hrho1 hqpos,
      bernoulliThinning_l2Norm hrho0 hrho1]
    by_cases hrho : rho = 0
    · simp [hrho, hqpos.ne']
    · have hrho_pos : 0 < rho := lt_of_le_of_ne hrho0 (Ne.symm hrho)
      calc
        (eta * rho ^ ((1 : ℝ) / 2 - q⁻¹)) *
            (2 * Real.sqrt (q - 1) *
              (rho ^ q⁻¹ * lpNormReal P q X)) =
            (rho ^ ((1 : ℝ) / 2 - q⁻¹) * rho ^ q⁻¹) *
              (eta * (2 * Real.sqrt (q - 1) * lpNormReal P q X)) := by
                ring
        _ ≤ (rho ^ ((1 : ℝ) / 2 - q⁻¹) * rho ^ q⁻¹) * l2Norm P X :=
          mul_le_mul_of_nonneg_left heta
            (mul_nonneg hfac0 (Real.rpow_nonneg hrho0 q⁻¹))
        _ = rho ^ ((1 : ℝ) / 2) * l2Norm P X := by
          rw [← Real.rpow_add hrho_pos]
          have hexp : (1 : ℝ) / 2 - q⁻¹ + q⁻¹ = (1 : ℝ) / 2 := by
            ring
          rw [hexp]
  exact scalarAffineHypercontractive2qReal_of_centered_finite
    (bernoulliThinning P rho hrho0 hrho1)
    (bernoulliThinnedValue X) hq hmean' hη0 hparam

/-- MOO's thinning proposition in the scalar form stated in the paper: `V X` is
`(2,q,‖X‖_2 / (2 √(q-1) ‖X‖_q) · rho^(1/2 - 1/q))`-hypercontractive. -/
theorem scalarHypercontractive2qReal_of_bernoulliThinning
    {rho q : ℝ}
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ)
    (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (hq : 2 ≤ q) (hmean : P.avg X = 0) :
    ScalarHypercontractive2qReal
      (bernoulliThinning P rho hrho0 hrho1) q
      ((l2Norm P X /
          (2 * Real.sqrt (q - 1) * lpNormReal P q X)) *
        rho ^ ((1 : ℝ) / 2 - q⁻¹))
      (bernoulliThinnedValue X) := by
  let eta : ℝ := l2Norm P X /
    (2 * Real.sqrt (q - 1) * lpNormReal P q X)
  have hden0 : 0 ≤ 2 * Real.sqrt (q - 1) * lpNormReal P q X := by
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (lpNormReal_nonneg P q X)
  have heta0 : 0 ≤ eta := by
    dsimp [eta]
    exact div_nonneg (l2Norm_nonneg P X) hden0
  have heta :
      eta * (2 * Real.sqrt (q - 1) * lpNormReal P q X) ≤ l2Norm P X := by
    dsimp [eta]
    by_cases hden : 2 * Real.sqrt (q - 1) * lpNormReal P q X = 0
    · simp [hden]
      exact l2Norm_nonneg P X
    · exact (div_mul_cancel₀ (l2Norm P X) hden).le
  have hAffine := scalarAffineHypercontractive2qReal_of_bernoulliThinning
    P X hrho0 hrho1 hq hmean heta0 heta
  intro a
  simpa [eta] using hAffine a 1

end

end
end Invariance.MOO
