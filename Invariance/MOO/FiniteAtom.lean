import Invariance.MOO.PropBdd
import Invariance.MOO.Wolff

/-!
# Finite-atom consequences of the bounded-moment proposition

This file combines the arbitrary-`q` finite form of the bounded-moment proposition of
Mossel–O'Donnell–Oleszkiewicz (MOO), "Noise stability of functions with low influences:
invariance and optimality" (a mean-zero `X` is `(2,q,‖X‖_2 / (2 √(q-1) ‖X‖_q))`-hypercontractive),
with moment bounds that follow from a lower bound on the atom masses; these are used in Mossel's
invariance principle for correlated spaces. The main case is `q = 3`: if every nonzero atom has
mass at least `alpha`, then a mean-zero variable is `(2,3,c alpha^(1/6))`-hypercontractive, with
the explicit non-sharp constant `c = (2 √2)^{-1}` given by the proposition.
-/

namespace Invariance.MOO
section

open Probability

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- Scaled fourth-moment bound from a finite atom lower bound. -/
theorem fourthAbsMoment_le_invAtom_mul_secondMoment_sq
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) {α : ℝ}
    (hα0 : 0 < α)
    (hatom : Invariance.MOO.nonzeroAtomMassAtLeast P α) :
    P.fourthAbsMoment X ≤ α⁻¹ * (P.secondMoment X) ^ (2 : ℕ) := by
  let s : ℝ := P.secondMoment X
  have hsecond_sum :
      (∑ ω : Ω, P.weight ω * X ω ^ (2 : ℕ)) = s := by
    rfl
  have hpoint :
      ∀ ω : Ω,
        P.weight ω * |X ω| ^ (4 : ℕ)
          ≤ α⁻¹ * s * (P.weight ω * X ω ^ (2 : ℕ)) := by
    intro ω
    by_cases hzero : P.weight ω = 0
    · simp [hzero]
    · have hsingle :
          P.weight ω * X ω ^ (2 : ℕ) ≤ s := by
        have hle :
            P.weight ω * X ω ^ (2 : ℕ)
              ≤ ∑ ν : Ω, P.weight ν * X ν ^ (2 : ℕ) :=
          Finset.single_le_sum
            (fun ν _hν => mul_nonneg (P.nonneg ν) (sq_nonneg (X ν)))
            (Finset.mem_univ ω)
        simpa [s, FiniteProbabilityMass.secondMoment, FiniteProbabilityMass.avg]
          using hle
      have hx2_le : X ω ^ (2 : ℕ) ≤ α⁻¹ * s := by
        have hαx2 : α * X ω ^ (2 : ℕ) ≤ s :=
          (mul_le_mul_of_nonneg_right (hatom ω hzero) (sq_nonneg (X ω))).trans
            hsingle
        have hscale : α * X ω ^ (2 : ℕ) ≤ α * (α⁻¹ * s) := by
          calc
            α * X ω ^ (2 : ℕ) ≤ s := hαx2
            _ = α * (α⁻¹ * s) := by
              rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hα0), one_mul]
        exact (mul_le_mul_iff_of_pos_left hα0).mp hscale
      have hx4 :
          |X ω| ^ (4 : ℕ) ≤ (α⁻¹ * s) * X ω ^ (2 : ℕ) := by
        rw [Invariance.MOO.real_abs_pow_four]
        nlinarith [sq_nonneg (X ω), hx2_le]
      calc
        P.weight ω * |X ω| ^ (4 : ℕ)
            ≤ P.weight ω * ((α⁻¹ * s) * X ω ^ (2 : ℕ)) :=
              mul_le_mul_of_nonneg_left hx4 (P.nonneg ω)
        _ = α⁻¹ * s * (P.weight ω * X ω ^ (2 : ℕ)) := by ring
  unfold FiniteProbabilityMass.fourthAbsMoment FiniteProbabilityMass.avg
  calc
    ∑ ω : Ω, P.weight ω * |X ω| ^ (4 : ℕ)
        ≤ ∑ ω : Ω, α⁻¹ * s * (P.weight ω * X ω ^ (2 : ℕ)) :=
          Finset.sum_le_sum fun ω _hω => hpoint ω
    _ = α⁻¹ * s * ∑ ω : Ω, P.weight ω * X ω ^ (2 : ℕ) := by
          rw [Finset.mul_sum]
    _ = α⁻¹ * s ^ (2 : ℕ) := by
          rw [hsecond_sum]
          ring

/-- The finite atom lower bound gives the sharp `L^3/L^2` growth exponent. -/
theorem thirdAbsMoment_le_sqrtInvAtom_mul_secondMoment_sqrt
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) {α : ℝ}
    (hα0 : 0 < α)
    (hatom : Invariance.MOO.nonzeroAtomMassAtLeast P α) :
    P.thirdAbsMoment X
      ≤ Real.sqrt (α⁻¹) * P.secondMoment X * Real.sqrt (P.secondMoment X) := by
  let s : ℝ := P.secondMoment X
  have hs : 0 ≤ s := by
    simpa [s] using P.secondMoment_nonneg X
  have hK : 0 ≤ Real.sqrt (α⁻¹) := Real.sqrt_nonneg _
  have hfourth :=
    fourthAbsMoment_le_invAtom_mul_secondMoment_sq P X hα0 hatom
  have hfourth_sq :
      P.fourthAbsMoment X ≤ (Real.sqrt (α⁻¹) * s) ^ (2 : ℕ) := by
    calc
      P.fourthAbsMoment X
          ≤ α⁻¹ * s ^ (2 : ℕ) := by
            simpa [s] using hfourth
      _ = (Real.sqrt (α⁻¹) * s) ^ (2 : ℕ) := by
            calc
              α⁻¹ * s ^ (2 : ℕ)
                  = (Real.sqrt (α⁻¹)) ^ (2 : ℕ) * s ^ (2 : ℕ) := by
                    rw [pow_two, ← sq, Real.sq_sqrt (inv_nonneg.mpr hα0.le)]
              _ = (Real.sqrt (α⁻¹) * s) ^ (2 : ℕ) := by ring
  have hsqrt_fourth :
      Real.sqrt (P.fourthAbsMoment X) ≤ Real.sqrt (α⁻¹) * s :=
    P.sqrt_fourthAbsMoment_le_of_fourthAbsMoment_le_sq X hs hK hfourth_sq
  have hthird :=
    P.thirdAbsMoment_le_of_sqrtFourthMomentBound
      X (α := s) (K := Real.sqrt (α⁻¹)) rfl hsqrt_fourth
  simpa [s] using hthird

lemma rpow_one_third_mul_sq_sqrt
    {K s : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) :
    (K * s * Real.sqrt s) ^ (1 / 3 : ℝ)
      = K ^ (1 / 3 : ℝ) * Real.sqrt s := by
  have hsqrt : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s
  have hsqrt_mul : Real.sqrt s * Real.sqrt s = s := by
    rw [← sq, Real.sq_sqrt hs]
  calc
    (K * s * Real.sqrt s) ^ (1 / 3 : ℝ)
        = (K * (Real.sqrt s) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
          congr 1
          rw [show (Real.sqrt s) ^ (3 : ℕ) =
              (Real.sqrt s * Real.sqrt s) * Real.sqrt s by ring]
          rw [hsqrt_mul]
          ring
    _ = K ^ (1 / 3 : ℝ) * ((Real.sqrt s) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
          rw [Real.mul_rpow hK (pow_nonneg hsqrt 3)]
    _ = K ^ (1 / 3 : ℝ) * Real.sqrt s := by
          congr 1
          rw [← Real.rpow_natCast]
          calc
            ((Real.sqrt s) ^ (3 : ℝ)) ^ (1 / 3 : ℝ)
                = (Real.sqrt s) ^ ((3 : ℝ) * (1 / 3 : ℝ)) :=
                  (Real.rpow_mul hsqrt (3 : ℝ) (1 / 3 : ℝ)).symm
            _ = Real.sqrt s := by norm_num

/-- The finite atom `L^3/L^2` estimate in `lpNormReal` form. -/
theorem lpNormReal_three_le_sqrtInvAtomRoot_mul_l2Norm
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) {α : ℝ}
    (hα0 : 0 < α)
    (hatom : Invariance.MOO.nonzeroAtomMassAtLeast P α) :
    lpNormReal P 3 X
      ≤ (Real.sqrt (α⁻¹)) ^ (1 / 3 : ℝ) * l2Norm P X := by
  have hmoment :
      lpMomentReal P 3 X = P.thirdAbsMoment X := by
    unfold lpMomentReal FiniteProbabilityMass.thirdAbsMoment
    refine congrArg (FiniteProbabilityMass.avg P) ?_
    funext ω
    norm_num
  have hthird :=
    thirdAbsMoment_le_sqrtInvAtom_mul_secondMoment_sqrt P X hα0 hatom
  have hpow :=
    Real.rpow_le_rpow
      (lpMomentReal_nonneg P 3 X)
      (by simpa [hmoment] using hthird)
      (by norm_num : 0 ≤ (3 : ℝ)⁻¹)
  have hroot :
      (Real.sqrt (α⁻¹) * P.secondMoment X * Real.sqrt (P.secondMoment X)) ^
          (3 : ℝ)⁻¹
        =
      (Real.sqrt (α⁻¹)) ^ ((3 : ℝ)⁻¹) * l2Norm P X := by
    rw [show (3 : ℝ)⁻¹ = 1 / 3 by norm_num]
    rw [rpow_one_third_mul_sq_sqrt
      (Real.sqrt_nonneg _) (P.secondMoment_nonneg X)]
    rfl
  calc
    lpNormReal P 3 X
        = (P.thirdAbsMoment X) ^ ((3 : ℝ)⁻¹) := by
          simp [lpNormReal, hmoment]
    _ ≤
        (Real.sqrt (α⁻¹) * P.secondMoment X * Real.sqrt (P.secondMoment X)) ^
          ((3 : ℝ)⁻¹) := by
          simpa [hmoment] using hpow
    _ = (Real.sqrt (α⁻¹)) ^ (1 / 3 : ℝ) * l2Norm P X := by
          rw [hroot]
          norm_num

/--
The non-sharp `q = 3` hypercontractivity parameter given by MOO's bounded-moment proposition
under a lower bound `α` on the nonzero atom masses.

It equals `(2 √2)^{-1} * α^(1/6)` for positive `α`. It is written as the inverse of
`2 √2 (√(α⁻¹))^(1/3)` so that the denominator-cleared condition of the proposition holds by
`propBddEta3_mul_denominator`.
-/
def propBddEta3 (α : ℝ) : ℝ :=
  (2 * Real.sqrt 2 * (Real.sqrt (α⁻¹)) ^ (1 / 3 : ℝ))⁻¹

theorem propBddEta3_pos {α : ℝ} (hα0 : 0 < α) :
    0 < propBddEta3 α := by
  unfold propBddEta3
  have hK : 0 < (Real.sqrt (α⁻¹)) ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (Real.sqrt_pos_of_pos (inv_pos.mpr hα0)) _
  exact inv_pos.mpr (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos_of_pos (by norm_num))) hK)

theorem propBddEta3_mul_denominator {α : ℝ} (hα0 : 0 < α) :
    propBddEta3 α *
      (2 * Real.sqrt 2 * (Real.sqrt (α⁻¹)) ^ (1 / 3 : ℝ)) = 1 := by
  unfold propBddEta3
  have hK : 0 < (Real.sqrt (α⁻¹)) ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (Real.sqrt_pos_of_pos (inv_pos.mpr hα0)) _
  have hden : 2 * Real.sqrt 2 * (Real.sqrt (α⁻¹)) ^ (1 / 3 : ℝ) ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos_of_pos (by norm_num))) hK)
  exact inv_mul_cancel₀ hden

theorem propBddEta3_le_one_of_nonzeroAtomMassAtLeast
    (P : FiniteProbabilityMass Ω) {α : ℝ}
    (hα0 : 0 < α)
    (hatom : Invariance.MOO.nonzeroAtomMassAtLeast P α) :
    propBddEta3 α ≤ 1 := by
  have hα1 : α ≤ 1 :=
    Invariance.MOO.nonzeroAtomMassAtLeast_le_one hatom
  have hinv_one : 1 ≤ α⁻¹ := (one_le_inv₀ hα0).mpr hα1
  have hsqrt_one : 1 ≤ Real.sqrt (α⁻¹) := by
    have hsqrt_sq : (Real.sqrt (α⁻¹)) ^ (2 : ℕ) = α⁻¹ := by
      rw [pow_two, ← sq, Real.sq_sqrt (inv_nonneg.mpr hα0.le)]
    nlinarith [Real.sqrt_nonneg (α⁻¹)]
  have hK_one : 1 ≤ (Real.sqrt (α⁻¹)) ^ (1 / 3 : ℝ) :=
    Real.one_le_rpow hsqrt_one (by norm_num : 0 ≤ (1 / 3 : ℝ))
  have hden_one :
      1 ≤ 2 * Real.sqrt 2 * (Real.sqrt (α⁻¹)) ^ (1 / 3 : ℝ) := by
    have hsqrt2_ge_one : 1 ≤ Real.sqrt 2 := by
      have hsqrt_sq : (Real.sqrt 2) ^ (2 : ℕ) = 2 := by
        rw [pow_two, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [Real.sqrt_nonneg (2 : ℝ)]
    nlinarith
  unfold propBddEta3
  exact inv_le_one_of_one_le₀ hden_one

/--
Finite-atom `q = 3` hypercontractivity from MOO's bounded-moment proposition: if every nonzero
atom has mass at least `α > 0` and `X` has mean zero, then `X` is affine
`(2,3,propBddEta3 α)`-hypercontractive.
-/
theorem scalarAffineHypercontractive23_of_nonzeroAtomMassAtLeast
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) {α : ℝ}
    (hα0 : 0 < α)
    (hatom : Invariance.MOO.nonzeroAtomMassAtLeast P α)
    (hmean : P.avg X = 0) :
    ScalarAffineHypercontractive2qReal P 3 (propBddEta3 α) X := by
  have heta0 : 0 ≤ propBddEta3 α := (propBddEta3_pos hα0).le
  have hlp :=
    lpNormReal_three_le_sqrtInvAtomRoot_mul_l2Norm P X hα0 hatom
  refine scalarAffineHypercontractive2qReal_of_centered_finite P X
    (q := 3) (eta := propBddEta3 α) (by norm_num) hmean heta0 ?_
  have hcoeff_nonneg :
      0 ≤ propBddEta3 α * (2 * Real.sqrt 2) :=
    mul_nonneg heta0 (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  calc
    propBddEta3 α * (2 * Real.sqrt (3 - 1) * lpNormReal P 3 X)
        = propBddEta3 α * (2 * Real.sqrt 2 * lpNormReal P 3 X) := by
          norm_num
    _ ≤ propBddEta3 α *
        (2 * Real.sqrt 2 *
          ((Real.sqrt (α⁻¹)) ^ (1 / 3 : ℝ) * l2Norm P X)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlp
              (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
            heta0
    _ = (propBddEta3 α *
          (2 * Real.sqrt 2 * (Real.sqrt (α⁻¹)) ^ (1 / 3 : ℝ))) *
        l2Norm P X := by
          ring
    _ = l2Norm P X := by
          rw [propBddEta3_mul_denominator hα0]
          ring

/-- A scalar affine `(2,3,eta)` estimate with `eta > 0` gives the moment bound
`‖X‖_3 ≤ eta⁻¹ ‖X‖_2`. -/
theorem l3_l2_of_scalarAffineHypercontractive23
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) {eta : ℝ}
    (heta : 0 < eta)
    (h : ScalarAffineHypercontractive2qReal P 3 eta X) :
    (P.thirdAbsMoment X) ^ (1 / 3 : ℝ)
      ≤ (1 / eta) * Real.sqrt (P.secondMoment X) := by
  have hnorm := h 0 eta⁻¹
  have hleft :
      lpNormReal P 3 (fun ω : Ω => 0 + eta * eta⁻¹ * X ω)
        = (P.thirdAbsMoment X) ^ (1 / 3 : ℝ) := by
    have heta_mul : eta * eta⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt heta)
    calc
      lpNormReal P 3 (fun ω : Ω => 0 + eta * eta⁻¹ * X ω)
          = lpNormReal P 3 X := by
            refine congrArg (lpNormReal P 3) ?_
            funext ω
            rw [heta_mul]
            ring
      _ = (P.thirdAbsMoment X) ^ (1 / 3 : ℝ) := by
            simp [lpNormReal, lpMomentReal, FiniteProbabilityMass.thirdAbsMoment]
  have hright :
      l2Norm P (fun ω : Ω => 0 + eta⁻¹ * X ω)
        = (1 / eta) * Real.sqrt (P.secondMoment X) := by
    calc
      l2Norm P (fun ω : Ω => 0 + eta⁻¹ * X ω)
          = l2Norm P (fun ω : Ω => eta⁻¹ * X ω) := by
            refine congrArg (l2Norm P) ?_
            funext ω
            ring
      _ = (1 / eta) * Real.sqrt (P.secondMoment X) := by
            rw [l2Norm_smul P eta⁻¹ X]
            rw [abs_of_nonneg (inv_nonneg.mpr heta.le)]
            simp [one_div, l2Norm]
  calc
    (P.thirdAbsMoment X) ^ (1 / 3 : ℝ)
        = lpNormReal P 3 (fun ω : Ω => 0 + eta * eta⁻¹ * X ω) := hleft.symm
    _ ≤ l2Norm P (fun ω : Ω => 0 + eta⁻¹ * X ω) := hnorm
    _ = (1 / eta) * Real.sqrt (P.secondMoment X) := hright

/-- The finite-atom `q = 3` `L3/L2` estimate with the `propBddEta3` constant. -/
theorem l3_l2_of_nonzeroAtomMassAtLeast_propBddEta3
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) {α : ℝ}
    (hα0 : 0 < α)
    (hatom : Invariance.MOO.nonzeroAtomMassAtLeast P α)
    (hmean : P.avg X = 0) :
    (P.thirdAbsMoment X) ^ (1 / 3 : ℝ)
      ≤ (1 / propBddEta3 α) * Real.sqrt (P.secondMoment X) := by
  exact l3_l2_of_scalarAffineHypercontractive23 P X (propBddEta3_pos hα0)
    (scalarAffineHypercontractive23_of_nonzeroAtomMassAtLeast P X hα0 hatom hmean)

end

end
end Invariance.MOO
