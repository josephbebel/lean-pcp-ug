import Invariance.Mossel.TensorPrefix.Orthonormal
import Invariance.Mossel.Hypercontractivity.Orthonormal

/-!
# Multilinear models on products of different orthonormal ensembles

This file evaluates a `MultiIndex` coefficient model on a product of different finite orthonormal
ensembles `E 0, …, E n` on one alphabet, proves Parseval for it, and defines hypercontractivity of
such a sequence (`TensorPrefixHypercontractive`, Definition 3.12 of Mossel, "Gaussian bounds for
noise correlation of functions"). The main result,
`lpNormReal_q_tensorPrefixEval_le_eta_inv_pow_mul_l2_of_tensorPrefixHypercontractive`, is
Proposition 3.15 in this setting: for a `(2, q, η)`-hypercontractive sequence, a polynomial of
degree at most `d` satisfies `‖Q‖_q ≤ η^{-d} ‖Q‖_2`.
-/

namespace Invariance.Mossel


open scoped BigOperators
open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace MultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω] {m n : ℕ}

/--
The evaluation `x ↦ ∑_σ Q.coeff σ ∏ᵢ (E i).basis σᵢ xᵢ` of a multilinear coefficient model on
the product of the ensembles `E 0, …, E n`, after reindexing `MultiIndex (n+1) m` to
basis-index arrays.
-/
def tensorPrefixEval
    (Q : MultilinearCoefficientModel (n + 1) m)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m) :
    NonemptyTensorPowerType Ω n → ℝ :=
  FiniteOrthonormalEnsemble.tensorPrefixLinearEval P E n Q.tensorCoeff

/--
Parseval: the second moment of `Q.tensorPrefixEval P E` under the product law is
`∑_σ (Q.coeff σ)²`.
-/
theorem secondMoment_tensorPrefixEval_eq_secondMomentCoeff
    (Q : MultilinearCoefficientModel (n + 1) m)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m) :
    (FiniteProbabilityMass.tensorPrefixMass P n).secondMoment
        (Q.tensorPrefixEval P E)
      = Q.secondMomentCoeff := by
  unfold tensorPrefixEval
  calc
    (FiniteProbabilityMass.tensorPrefixMass P n).secondMoment
        (FiniteOrthonormalEnsemble.tensorPrefixLinearEval P E n Q.tensorCoeff)
        =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        Q.tensorCoeff a ^ (2 : ℕ) :=
        FiniteOrthonormalEnsemble.secondMoment_tensorPrefixLinearEval P E n
          Q.tensorCoeff
    _ = Q.secondMomentCoeff :=
        Q.sum_tensorCoeff_sq_eq_secondMomentCoeff

/-- Parseval in norm form: `‖Q.tensorPrefixEval P E‖₂ = √(∑_σ (Q.coeff σ)²)`. -/
theorem lpNormReal_two_tensorPrefixEval_eq_sqrt_secondMomentCoeff
    (Q : MultilinearCoefficientModel (n + 1) m)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m) :
    Invariance.MOO.lpNormReal
        (FiniteProbabilityMass.tensorPrefixMass P n) 2 (Q.tensorPrefixEval P E)
      = Real.sqrt Q.secondMomentCoeff := by
  rw [Invariance.MOO.lpNormReal_two_eq_l2Norm]
  unfold Invariance.MOO.l2Norm
  rw [Q.secondMoment_tensorPrefixEval_eq_secondMomentCoeff P E]

/--
For `0 < η ≤ 1` and `Q` of degree at most `d`, the inverse noise satisfies
`‖(Q.noise η⁻¹).tensorPrefixEval P E‖₂ ≤ η^{-d} ‖Q.tensorPrefixEval P E‖₂`.
-/
theorem lpNormReal_two_tensorPrefixEval_noise_inv_le_degree_bound
    (Q : MultilinearCoefficientModel (n + 1) m)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {d : ℕ} (hsupp : Q.supportedDegreeLE d) :
    Invariance.MOO.lpNormReal
        (FiniteProbabilityMass.tensorPrefixMass P n) 2
        ((Q.noise η⁻¹).tensorPrefixEval P E)
      ≤
    (η⁻¹ ^ d) *
      Invariance.MOO.lpNormReal
        (FiniteProbabilityMass.tensorPrefixMass P n) 2 (Q.tensorPrefixEval P E) := by
  rw [(Q.noise η⁻¹).lpNormReal_two_tensorPrefixEval_eq_sqrt_secondMomentCoeff P E]
  rw [Q.lpNormReal_two_tensorPrefixEval_eq_sqrt_secondMomentCoeff P E]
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

end MultilinearCoefficientModel

namespace FiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {m : ℕ}

/--
The sequence of ensembles `E i` (on laws `P i`) is `(p, q, η)`-hypercontractive: for every `n`
and every multilinear model `Q` on `n + 1` coordinates, `‖T_η Q‖_q ≤ ‖Q‖_p` under the product law,
where `T_η` is the coefficient noise `Q.noise η`. This is Definition 3.12 of Mossel's paper for
products of finite ensembles on one alphabet.
-/
def TensorPrefixHypercontractive
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (p q η : ℝ) : Prop :=
  ∀ (n : ℕ) (Q : MultilinearCoefficientModel (n + 1) m),
    Invariance.MOO.lpNormReal
        (FiniteProbabilityMass.tensorPrefixMass P n) q
        ((Q.noise η).tensorPrefixEval P E)
      ≤
    Invariance.MOO.lpNormReal
        (FiniteProbabilityMass.tensorPrefixMass P n) p
        (Q.tensorPrefixEval P E)

/--
If each `T i` is an `L^p(P i) → L^q(P i)` contraction with `1 ≤ p ≤ q`, and the product operator
of the `T i` acts on multilinear evaluations as the coefficient noise `Q.noise η`, then the
sequence is `(p, q, η)`-hypercontractive.
-/
theorem tensorPrefixHypercontractive_of_tensorPrefixOp_action
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (T : ℕ → (Ω → ℝ) → Ω → ℝ)
    {p q η : ℝ} (hp1 : 1 ≤ p) (hpq : p ≤ q)
    (hT : ∀ i : ℕ, FiniteProbabilityMass.FiniteLpContraction (P i) p q (T i))
    (hnoise : ∀ (n : ℕ) (Q : MultilinearCoefficientModel (n + 1) m),
      FiniteProbabilityMass.tensorPrefixOp T n (Q.tensorPrefixEval P E)
        = (Q.noise η).tensorPrefixEval P E) :
    TensorPrefixHypercontractive P E p q η := by
  intro n Q
  rw [← hnoise n Q]
  exact
    (FiniteProbabilityMass.tensorPrefixOp_lpContraction P T hp1 hpq hT n)
      (Q.tensorPrefixEval P E)

end FiniteOrthonormalEnsemble

namespace MultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω] {m n : ℕ}

/--
Mossel's Proposition 3.15 for products of finite ensembles on one alphabet: if the sequence is
`(2, q, η)`-hypercontractive with `0 < η ≤ 1` and `Q` has degree at most `d`, then
`‖Q.tensorPrefixEval P E‖_q ≤ η^{-d} ‖Q.tensorPrefixEval P E‖₂`.
-/
theorem lpNormReal_q_tensorPrefixEval_le_eta_inv_pow_mul_l2_of_tensorPrefixHypercontractive
    (Q : MultilinearCoefficientModel (n + 1) m)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    {q η : ℝ} (hHC : FiniteOrthonormalEnsemble.TensorPrefixHypercontractive P E 2 q η)
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    {d : ℕ} (hsupp : Q.supportedDegreeLE d) :
    Invariance.MOO.lpNormReal
        (FiniteProbabilityMass.tensorPrefixMass P n) q (Q.tensorPrefixEval P E)
      ≤
    (η⁻¹ ^ d) *
      Invariance.MOO.lpNormReal
        (FiniteProbabilityMass.tensorPrefixMass P n) 2 (Q.tensorPrefixEval P E) := by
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
        (FiniteProbabilityMass.tensorPrefixMass P n) q (Q.tensorPrefixEval P E)
        =
      Invariance.MOO.lpNormReal
        (FiniteProbabilityMass.tensorPrefixMass P n) q
        (((Q.noise η⁻¹).noise η).tensorPrefixEval P E) := by
        rw [hnoise]
    _ ≤
      Invariance.MOO.lpNormReal
        (FiniteProbabilityMass.tensorPrefixMass P n) 2
        ((Q.noise η⁻¹).tensorPrefixEval P E) :=
        hHC n (Q.noise η⁻¹)
    _ ≤
      (η⁻¹ ^ d) *
        Invariance.MOO.lpNormReal
          (FiniteProbabilityMass.tensorPrefixMass P n) 2 (Q.tensorPrefixEval P E) :=
        Q.lpNormReal_two_tensorPrefixEval_noise_inv_le_degree_bound P E hη0 hη1 hsupp

end MultilinearCoefficientModel

end

end Invariance.Mossel
