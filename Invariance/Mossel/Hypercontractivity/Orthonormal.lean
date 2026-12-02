import Invariance.Mossel.Ensemble.TensorReindex
import Invariance.Mossel.Hypercontractivity.Bonami

/-!
# Orthonormal-ensemble norm consequences of Bonami bookkeeping

This file transfers the coefficient-level inverse-noise estimates to the `L^p` norms of the
finite tensor-product orthonormal ensemble. It is part of the finite formalization of
Proposition 3.15 of Mossel, *Gaussian bounds for noise correlation of functions*: if the tensor
sequence is `(2,q,η)`-hypercontractive, then every multilinear polynomial of degree at most `d`
satisfies `‖Q‖_q ≤ η^{-d} ‖Q‖₂`.
-/

namespace Invariance.Mossel


open scoped BigOperators
open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {m : ℕ}
variable {P : FiniteProbabilityMass Ω}

/--
Finite identical-ensemble version of the definition of a `(p,q,η)`-hypercontractive sequence in
Mossel's paper: for every multilinear polynomial `Q`, `‖(T_η Q)(X)‖_q ≤ ‖Q(X)‖_p`.

Here `T_η` is the coefficient-level Bonami operator `Q.noise η`, and `Q(X)` is interpreted by the
tensor-product orthonormal ensemble.
-/
def TensorHypercontractive
    (E : FiniteOrthonormalEnsemble P m) (p q η : ℝ) : Prop :=
  ∀ (n : ℕ) (Q : MultilinearCoefficientModel (n + 1) m),
    Invariance.MOO.lpNormReal
        (FiniteProbabilityMass.tensorPowerMass P n) q ((Q.noise η).tensorEval E)
      ≤
    Invariance.MOO.lpNormReal
        (FiniteProbabilityMass.tensorPowerMass P n) p (Q.tensorEval E)

end FiniteOrthonormalEnsemble

namespace MultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω] {m n : ℕ}
variable {P : FiniteProbabilityMass Ω}

/--
Second-moment coefficient form of the degree-`d` inverse-noise estimate:
for a model supported in degree at most `d`, applying `T_eta^{-1}` multiplies
the full coefficient second moment by at most `eta^{-2d}`.
-/
theorem secondMomentCoeff_noise_inv_le_degree_bound
    (Q : MultilinearCoefficientModel n m)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {d : ℕ} (hsupp : Q.supportedDegreeLE d) :
    (Q.noise η⁻¹).secondMomentCoeff
      ≤ (η⁻¹ ^ d) ^ (2 : ℕ) * Q.secondMomentCoeff := by
  unfold secondMomentCoeff
  calc
    (∑ σ : MultiIndex n m, (Q.noise η⁻¹).coeffSq σ)
        ≤
      ∑ σ : MultiIndex n m, (η⁻¹ ^ d) ^ (2 : ℕ) * Q.coeffSq σ := by
        refine Finset.sum_le_sum ?_
        intro σ _hσ
        by_cases hdeg : Q.degree σ ≤ d
        · exact Q.coeffSq_noise_inv_le_degree_bound hη0 hη1 hdeg
        · have hgt : d < Q.degree σ := Nat.lt_of_not_ge hdeg
          have hcoeff_zero : Q.coeff σ = 0 := hsupp σ hgt
          have hnoise_zero : (Q.noise η⁻¹).coeff σ = 0 := by
            simp [noise, hcoeff_zero]
          simp [hcoeff_zero, hnoise_zero, coeffSq]
    _ =
      (η⁻¹ ^ d) ^ (2 : ℕ) *
        ∑ σ : MultiIndex n m, Q.coeffSq σ := by
        rw [Finset.mul_sum]

/--
Tensor-product `L²` form of the inverse-noise estimate for a degree-`d` orthonormal expansion.

This is the step of Proposition 3.15 of Mossel's paper that follows the application of the
tensorized one-coordinate hypercontractive operator.
-/
theorem lpNormReal_two_tensorEval_noise_inv_le_degree_bound
    (Q : MultilinearCoefficientModel (n + 1) m)
    (E : FiniteOrthonormalEnsemble P m)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {d : ℕ} (hsupp : Q.supportedDegreeLE d) :
    Invariance.MOO.lpNormReal
        (FiniteProbabilityMass.tensorPowerMass P n) 2 ((Q.noise η⁻¹).tensorEval E)
      ≤
    (η⁻¹ ^ d) *
      Invariance.MOO.lpNormReal
        (FiniteProbabilityMass.tensorPowerMass P n) 2 (Q.tensorEval E) := by
  rw [(Q.noise η⁻¹).lpNormReal_two_tensorEval_eq_sqrt_secondMomentCoeff E]
  rw [Q.lpNormReal_two_tensorEval_eq_sqrt_secondMomentCoeff E]
  have hsecond :=
    Q.secondMomentCoeff_noise_inv_le_degree_bound hη0 hη1 hsupp
  have hc : 0 ≤ η⁻¹ ^ d := pow_nonneg (inv_nonneg.mpr hη0.le) d
  calc
    Real.sqrt (Q.noise η⁻¹).secondMomentCoeff
        ≤ Real.sqrt ((η⁻¹ ^ d) ^ (2 : ℕ) * Q.secondMomentCoeff) :=
          Real.sqrt_le_sqrt hsecond
    _ = (η⁻¹ ^ d) * Real.sqrt Q.secondMomentCoeff := by
          rw [pow_two]
          rw [Real.sqrt_mul (mul_self_nonneg (η⁻¹ ^ d))]
          rw [Real.sqrt_mul_self hc]

/--
Proposition 3.15 of Mossel's paper in the finite orthonormal-ensemble model: if the tensor
sequence is `(2,q,η)`-hypercontractive, then every degree-`d` multilinear polynomial satisfies
`‖Q‖_q ≤ η^{-d} ‖Q‖₂`.
-/
theorem lpNormReal_q_tensorEval_le_eta_inv_pow_mul_l2_of_tensorHypercontractive
    (Q : MultilinearCoefficientModel (n + 1) m)
    (E : FiniteOrthonormalEnsemble P m)
    {q η : ℝ} (hHC : E.TensorHypercontractive 2 q η)
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    {d : ℕ} (hsupp : Q.supportedDegreeLE d) :
    Invariance.MOO.lpNormReal
        (FiniteProbabilityMass.tensorPowerMass P n) q (Q.tensorEval E)
      ≤
    (η⁻¹ ^ d) *
      Invariance.MOO.lpNormReal
        (FiniteProbabilityMass.tensorPowerMass P n) 2 (Q.tensorEval E) := by
  have hnoise : (Q.noise η⁻¹).noise η = Q := by
    apply ext_coeff
    intro σ
    unfold noise
    change η ^ Q.degree σ * (η⁻¹ ^ Q.degree σ * Q.coeff σ) = Q.coeff σ
    calc
      η ^ Q.degree σ * (η⁻¹ ^ Q.degree σ * Q.coeff σ)
          = (η ^ Q.degree σ * η⁻¹ ^ Q.degree σ) * Q.coeff σ := by
            ring
      _ = ((η * η⁻¹) ^ Q.degree σ) * Q.coeff σ := by
            rw [mul_pow]
      _ = Q.coeff σ := by
            rw [mul_inv_cancel₀ hη0.ne']
            simp
  calc
    Invariance.MOO.lpNormReal
        (FiniteProbabilityMass.tensorPowerMass P n) q (Q.tensorEval E)
        =
      Invariance.MOO.lpNormReal
        (FiniteProbabilityMass.tensorPowerMass P n) q
        (((Q.noise η⁻¹).noise η).tensorEval E) := by
        rw [hnoise]
    _ ≤
      Invariance.MOO.lpNormReal
        (FiniteProbabilityMass.tensorPowerMass P n) 2
        ((Q.noise η⁻¹).tensorEval E) :=
        hHC n (Q.noise η⁻¹)
    _ ≤
      (η⁻¹ ^ d) *
        Invariance.MOO.lpNormReal
          (FiniteProbabilityMass.tensorPowerMass P n) 2 (Q.tensorEval E) :=
        Q.lpNormReal_two_tensorEval_noise_inv_le_degree_bound E hη0 hη1 hsupp

end MultilinearCoefficientModel

end

end Invariance.Mossel
