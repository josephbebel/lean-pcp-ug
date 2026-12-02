import Invariance.MOO.Basic
import Invariance.MOO.Wolff

/-!
# Fourth-moment hypercontractivity of bounded-moment random variables

The case `q = 4` of the bounded-moment proposition of Mossel–O'Donnell–Oleszkiewicz (MOO),
"Noise stability of functions with low influences: invariance and optimality" (Section 3.2,
proved in Appendix A): a mean-zero `X` is `(2,q,eta_q)`-hypercontractive with
`eta_q = ‖X‖_2 / (2 √(q-1) ‖X‖_q)`.

The paper proves the general case from the Bonami–Beckner theorem for a symmetric Bernoulli
variable, Jensen, Fubini and Minkowski (see `Invariance.MOO.PropBdd`). This file proves the
`q = 4` fourth-moment consequence used by the finite replacement arguments directly, via the
weak Wolff algebra of `Invariance.MOO.Wolff`.
-/

namespace Invariance.MOO
section

open Probability

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/--
A fourth-moment growth bound implies the corresponding third-moment growth bound: if
`E X^4 ≤ M^4 (E X^2)^2` and `1 ≤ M`, then `E |X|^3 ≤ M^3 (E X^2)^(3/2)`.
The weak Wolff `2 → 4` proof needs both bounds.
-/
theorem thirdAbsMoment_le_of_scaledFourthMomentBound
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) {M : ℝ}
    (hM1 : 1 ≤ M)
    (hfourth :
      P.fourthAbsMoment X ≤ M ^ (4 : ℕ) * (P.secondMoment X) ^ (2 : ℕ)) :
    P.thirdAbsMoment X
      ≤ M ^ (3 : ℕ) * P.secondMoment X * Real.sqrt (P.secondMoment X) := by
  let s : ℝ := P.secondMoment X
  have hs : 0 ≤ s := by
    simpa [s] using FiniteProbabilityMass.secondMoment_nonneg P X
  have hM0 : 0 ≤ M := le_trans zero_le_one hM1
  have hK0 : 0 ≤ M ^ (2 : ℕ) := sq_nonneg M
  have hfourth_sq :
      P.fourthAbsMoment X ≤ (M ^ (2 : ℕ) * s) ^ (2 : ℕ) := by
    calc
      P.fourthAbsMoment X
          ≤ M ^ (4 : ℕ) * s ^ (2 : ℕ) := by
            simpa [s] using hfourth
      _ = (M ^ (2 : ℕ) * s) ^ (2 : ℕ) := by ring
  have hsqrt :
      Real.sqrt (P.fourthAbsMoment X) ≤ M ^ (2 : ℕ) * s :=
    FiniteProbabilityMass.sqrt_fourthAbsMoment_le_of_fourthAbsMoment_le_sq
      P X hs hK0 hfourth_sq
  have hthird :
      P.thirdAbsMoment X ≤
        M ^ (2 : ℕ) * s * Real.sqrt s :=
    FiniteProbabilityMass.thirdAbsMoment_le_of_sqrtFourthMomentBound
      (P := P) (f := X) (α := s) (K := M ^ (2 : ℕ)) rfl hsqrt
  have hM2_le_M3 : M ^ (2 : ℕ) ≤ M ^ (3 : ℕ) := by
    calc
      M ^ (2 : ℕ) = M ^ (2 : ℕ) * 1 := by ring
      _ ≤ M ^ (2 : ℕ) * M :=
        mul_le_mul_of_nonneg_left hM1 (sq_nonneg M)
      _ = M ^ (3 : ℕ) := by ring
  have hs_sqrt_nonneg : 0 ≤ s * Real.sqrt s :=
    mul_nonneg hs (Real.sqrt_nonneg s)
  calc
    P.thirdAbsMoment X
        ≤ M ^ (2 : ℕ) * s * Real.sqrt s := hthird
    _ = M ^ (2 : ℕ) * (s * Real.sqrt s) := by ring
    _ ≤ M ^ (3 : ℕ) * (s * Real.sqrt s) :=
        mul_le_mul_of_nonneg_right hM2_le_M3 hs_sqrt_nonneg
    _ = M ^ (3 : ℕ) * P.secondMoment X * Real.sqrt (P.secondMoment X) := by
        simp [s]
        ring

/--
MOO's bounded-moment proposition at `q = 4`, in the root-free fourth-moment form: a mean-zero
finite random variable with `E X^4 ≤ M^4 (E X^2)^2`, `1 ≤ M`, is scalar `2 → 4`
hypercontractive for every `eta ≥ 0` with `6 eta^2 ≤ 1` and `eta M ≤ 1/2`. The third-moment
bound needed by the weak Wolff argument comes from
`thirdAbsMoment_le_of_scaledFourthMomentBound` rather than an extra hypothesis.
-/
theorem scalarFourthMomentHypercontractive_of_scaledFourthMomentBound
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) {eta M : ℝ}
    (hmean : P.avg X = 0)
    (hM1 : 1 ≤ M)
    (hfourth :
      P.fourthAbsMoment X ≤ M ^ (4 : ℕ) * (P.secondMoment X) ^ (2 : ℕ))
    (heta0 : 0 ≤ eta)
    (heta2 : 6 * eta ^ (2 : ℕ) ≤ 1)
    (hetaM : eta * M ≤ 1 / 2) :
    ScalarFourthMomentHypercontractive P eta X := by
  intro a
  have hthird :
      P.thirdAbsMoment X
        ≤ M ^ (3 : ℕ) * P.secondMoment X * Real.sqrt (P.secondMoment X) :=
    thirdAbsMoment_le_of_scaledFourthMomentBound P X hM1 hfourth
  exact
    Invariance.MOO.weakWolff24_fourthMoment_contraction_of_scaledMomentBounds
      P X a eta M hmean hthird hfourth heta0 (le_trans zero_le_one hM1) heta2 hetaM

/--
The same statement with the constant of the paper at `q = 4`.

MOO's bounded-moment proposition gives `eta_q = ‖X‖_2 / (2 √(q-1) ‖X‖_q)`. In fourth-moment
ratio form, `M ≥ ‖X‖_4 / ‖X‖_2`, this is `eta * M ≤ (2 √3)^{-1}`, which implies the smallness
conditions of `scalarFourthMomentHypercontractive_of_scaledFourthMomentBound`.
-/
theorem scalarFourthMomentHypercontractive_of_scaledFourthMomentBound_q4Constant
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) {eta M : ℝ}
    (hmean : P.avg X = 0)
    (hM1 : 1 ≤ M)
    (hfourth :
      P.fourthAbsMoment X ≤ M ^ (4 : ℕ) * (P.secondMoment X) ^ (2 : ℕ))
    (heta0 : 0 ≤ eta)
    (hetaM : eta * M ≤ (2 * Real.sqrt 3)⁻¹) :
    ScalarFourthMomentHypercontractive P eta X := by
  have hM0 : 0 ≤ M := le_trans zero_le_one hM1
  have heta_le_etaM : eta ≤ eta * M := by
    calc
      eta = eta * 1 := by ring
      _ ≤ eta * M := mul_le_mul_of_nonneg_left hM1 heta0
  have hsqrt3_ge_one : 1 ≤ Real.sqrt 3 := by
    have hsqrt_sq : (Real.sqrt 3) ^ (2 : ℕ) = 3 :=
      Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith [Real.sqrt_nonneg (3 : ℝ)]
  have hsqrt3_pos : 0 < Real.sqrt 3 := lt_of_lt_of_le zero_lt_one hsqrt3_ge_one
  have hconst_nonneg : 0 ≤ (2 * Real.sqrt 3)⁻¹ := by
    exact inv_nonneg.mpr (mul_nonneg (by norm_num) hsqrt3_pos.le)
  have hconst_half : (2 * Real.sqrt 3)⁻¹ ≤ 1 / 2 := by
    have hden_ge : (2 : ℝ) ≤ 2 * Real.sqrt 3 := by nlinarith
    simpa [one_div] using
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hden_ge)
  have hetaM_half : eta * M ≤ 1 / 2 := hetaM.trans hconst_half
  have heta_le_const : eta ≤ (2 * Real.sqrt 3)⁻¹ := heta_le_etaM.trans hetaM
  have heta_sq_le_const_sq :
      eta ^ (2 : ℕ) ≤ ((2 * Real.sqrt 3)⁻¹) ^ (2 : ℕ) :=
    pow_le_pow_left₀ heta0 heta_le_const 2
  have hconst_sq : ((2 * Real.sqrt 3)⁻¹) ^ (2 : ℕ) = 1 / 12 := by
    have hsqrt_sq : (Real.sqrt 3) ^ (2 : ℕ) = 3 := by
      exact Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    field_simp [hsqrt3_pos.ne', hsqrt_sq]
    nlinarith
  have heta2 : 6 * eta ^ (2 : ℕ) ≤ 1 := by
    calc
      6 * eta ^ (2 : ℕ)
          ≤ 6 * ((2 * Real.sqrt 3)⁻¹) ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_left heta_sq_le_const_sq (by norm_num)
      _ = 1 / 2 := by rw [hconst_sq]; norm_num
      _ ≤ 1 := by norm_num
  exact scalarFourthMomentHypercontractive_of_scaledFourthMomentBound
    P X hmean hM1 hfourth heta0 heta2 hetaM_half

/--
MOO's bounded-moment proposition at `q = 4`, in the norm form `‖a + eta X‖_4 ≤ ‖a + X‖_2`.

Obtained from the fourth-moment theorem above by taking roots:
if `M` bounds `‖X‖_4 / ‖X‖_2` and
`eta * M ≤ (2 √3)^{-1}`, then `X` is scalar `(2,4,eta)`
hypercontractive.
-/
theorem scalarHypercontractive24_of_scaledFourthMomentBound_q4Constant
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) {eta M : ℝ}
    (hmean : P.avg X = 0)
    (hM1 : 1 ≤ M)
    (hfourth :
      P.fourthAbsMoment X ≤ M ^ (4 : ℕ) * (P.secondMoment X) ^ (2 : ℕ))
    (heta0 : 0 ≤ eta)
    (hetaM : eta * M ≤ (2 * Real.sqrt 3)⁻¹) :
    ScalarHypercontractive2qNat P 4 eta X :=
  scalarHypercontractive2qNat_four_of_fourthMoment
    (scalarFourthMomentHypercontractive_of_scaledFourthMomentBound_q4Constant
      P X hmean hM1 hfourth heta0 hetaM)

/-- The finite-atom Wolff proxy `M_4(α) = α^(-1/4)` is at least one. -/
lemma one_le_weakWolffAtomM4_of_nonzeroAtomMassAtLeast
    (P : FiniteProbabilityMass Ω) {α : ℝ}
    (hα0 : 0 < α)
    (hatom : Invariance.MOO.nonzeroAtomMassAtLeast P α) :
    1 ≤ Invariance.MOO.weakWolffAtomM4 α := by
  have hα1 : α ≤ 1 :=
    Invariance.MOO.nonzeroAtomMassAtLeast_le_one hatom
  have hinv : 1 ≤ α⁻¹ := (one_le_inv₀ hα0).mpr hα1
  unfold Invariance.MOO.weakWolffAtomM4
  exact Real.one_le_rpow hinv (by norm_num : 0 ≤ (1 / 4 : ℝ))

/--
Finite-atom `q = 4` hypercontractivity in norm form: if every nonzero atom of `P` has mass at
least `α > 0` and `X` has mean zero and variance one, then `eta * M_4(α) ≤ (2 √3)^{-1}` implies
that `X` is scalar `(2,4,eta)` hypercontractive, where `M_4(α) = α^(-1/4)` bounds the `L4/L2`
ratio.
-/
theorem scalarHypercontractive24_of_nonzeroAtomMassAtLeast
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) {eta α : ℝ}
    (hα0 : 0 < α)
    (hatom : Invariance.MOO.nonzeroAtomMassAtLeast P α)
    (hmean : P.avg X = 0)
    (hsecond : P.secondMoment X = 1)
    (heta0 : 0 ≤ eta)
    (hetaα :
      eta * Invariance.MOO.weakWolffAtomM4 α ≤ (2 * Real.sqrt 3)⁻¹) :
    ScalarHypercontractive2qNat P 4 eta X := by
  let M : ℝ := Invariance.MOO.weakWolffAtomM4 α
  have hM1 : 1 ≤ M := by
    simpa [M] using one_le_weakWolffAtomM4_of_nonzeroAtomMassAtLeast
      P hα0 hatom
  have hfourth_atom :
      P.fourthAbsMoment X ≤ α⁻¹ :=
    Invariance.MOO.fourthAbsMoment_le_inv_of_nonzeroAtomMassAtLeast
      P X hα0 hatom hsecond
  have hfourth :
      P.fourthAbsMoment X ≤ M ^ (4 : ℕ) * (P.secondMoment X) ^ (2 : ℕ) := by
    rw [hsecond]
    have hM4 : M ^ (4 : ℕ) = α⁻¹ := by
      simpa [M] using Invariance.MOO.weakWolffAtomM4_pow_four hα0
    simpa [hM4] using hfourth_atom
  exact scalarHypercontractive24_of_scaledFourthMomentBound_q4Constant
    P X hmean hM1 hfourth heta0 (by simpa [M] using hetaα)

end

end
end Invariance.MOO
