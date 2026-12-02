import Invariance.Mossel.MIST.Hybrid.ScalarCertificate
import Invariance.Mossel.MIST.Zeta.Integrability

/-!
# Gaussian integrability in the ordered mixed hybrid

In the ordered mixed finite/Gaussian hybrid at step `t`, coordinates below `t` take Gaussian
inputs and the others finite inputs (`orderedMixedScalarEval`). For a fixed finite input `x`, the
evaluation is the Gaussian target evaluation of an ordinary coefficient model
(`orderedMixedScalarGaussianFiberModel`), whose coefficient at a head multi-index sums the
finite-tail contributions with that head. Integrability of `ζ_λ` of a Gaussian coefficient target
then gives integrability of `ζ_λ ∘ orderedMixedScalarEval` in the Gaussian variables, which is the
integrability hypothesis of `mixedFiniteGaussianZetaTarget_orderedMixedScalarStep_eq`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace MultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

/-- The head of a multi-index at step `t`: `σ` on the coordinates below `t` (the Gaussian ones)
and `0` on the others. -/
def orderedMixedScalarGaussianHeadIndex
    (t : ℕ) (σ : MultiIndex (n + 1) m) :
    MultiIndex (n + 1) m :=
  fun j : Fin (n + 1) => if (j : ℕ) < t then σ j else 0

/-- The product over the coordinates `j ≥ t` of the finite basis values `(E j).basis (σ j)` at
the finite input `x` (the factor `1` is used for `j < t`). -/
def orderedMixedScalarFiniteTailFactor
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (t : ℕ) (x : NonemptyTensorPowerType Ω n)
    (σ : MultiIndex (n + 1) m) : ℝ :=
  ∏ j : Fin (n + 1),
    if (j : ℕ) < t then
      1
    else
      (E j).basis (σ j)
        ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) j)

/--
For a fixed finite input `x`, the Gaussian coefficient model of the ordered mixed evaluation at
step `t`: the coefficient of a head multi-index `τ` is the sum of
`Q_σ · orderedMixedScalarFiniteTailFactor probSeq E t x σ` over all `σ` with head `τ`.
-/
def orderedMixedScalarGaussianFiberModel
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (t : ℕ) (x : NonemptyTensorPowerType Ω n) :
    MultilinearCoefficientModel (n + 1) m where
  coeff τ :=
    ∑ σ : MultiIndex (n + 1) m,
      if orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ = τ then
        Q.coeff σ * orderedMixedScalarFiniteTailFactor probSeq E t x σ
      else
        0

theorem gaussianMonomialEval_headIndex_mul_finiteTailFactor
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (t : ℕ)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n)
    (σ : MultiIndex (n + 1) m) :
    gaussianMonomialEval (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ) z *
        orderedMixedScalarFiniteTailFactor probSeq E t x σ
      =
    ∏ j : Fin (n + 1),
      orderedMixedScalarBasisValue probSeq E t z x j (σ j) := by
  unfold gaussianMonomialEval orderedMixedScalarFiniteTailFactor
    orderedMixedScalarGaussianHeadIndex orderedMixedScalarBasisValue
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro j _hj
  by_cases hj : (j : ℕ) < t <;> simp [hj]

theorem sum_fiberwise_mul
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (φ : α → β) (A : α → ℝ) (G : β → ℝ) :
    (∑ b : β, (∑ a : α, if φ a = b then A a else 0) * G b)
      =
    ∑ a : α, A a * G (φ a) := by
  classical
  calc
    (∑ b : β, (∑ a : α, if φ a = b then A a else 0) * G b)
        =
      ∑ b : β, ∑ a : α, (if φ a = b then A a else 0) * G b := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        rw [Finset.sum_mul]
    _ =
      ∑ a : α, ∑ b : β, (if φ a = b then A a else 0) * G b := by
        rw [Finset.sum_comm]
    _ =
      ∑ a : α, A a * G (φ a) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [Finset.sum_eq_single (φ a)]
        · simp
        · intro b _hb hb
          have hne : φ a ≠ b := fun h => hb h.symm
          simp [hne]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ (φ a)))

/--
For a fixed finite input `x`, the ordered mixed evaluation at `z` equals the Gaussian target
evaluation of `orderedMixedScalarGaussianFiberModel` at `z`.
-/
theorem orderedMixedScalarGaussianFiberModel_gaussianTargetEval
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (t : ℕ)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n) :
    (Q.orderedMixedScalarGaussianFiberModel probSeq E t x).gaussianTargetEval z =
      Q.orderedMixedScalarEval probSeq E t z x := by
  classical
  unfold orderedMixedScalarGaussianFiberModel gaussianTargetEval orderedMixedScalarEval
  rw [sum_fiberwise_mul
    (φ := orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t)
    (A := fun σ : MultiIndex (n + 1) m =>
      Q.coeff σ * orderedMixedScalarFiniteTailFactor probSeq E t x σ)
    (G := fun τ : MultiIndex (n + 1) m => gaussianMonomialEval τ z)]
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  calc
    Q.coeff σ * orderedMixedScalarFiniteTailFactor probSeq E t x σ *
        gaussianMonomialEval (orderedMixedScalarGaussianHeadIndex t σ) z
        =
      Q.coeff σ *
        (gaussianMonomialEval (orderedMixedScalarGaussianHeadIndex t σ) z *
          orderedMixedScalarFiniteTailFactor probSeq E t x σ) := by
        ring
    _ =
      Q.coeff σ *
        ∏ j : Fin (n + 1),
          orderedMixedScalarBasisValue probSeq E t z x j (σ j) := by
        rw [gaussianMonomialEval_headIndex_mul_finiteTailFactor probSeq E t z x σ]

/--
For `λ > 0` and a fixed finite input `x`, the function `z ↦ ζ_λ(orderedMixedScalarEval … t z x)`
(with `ζ_λ = UniqueGames.mooExplicitZeta lam`) is integrable for the standard Gaussian measure.
-/
theorem integrable_mooExplicitZeta_orderedMixedScalarEval
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (t : ℕ) (x : NonemptyTensorPowerType Ω n)
    {lam : ℝ} (hlam : 0 < lam) :
    Integrable
      (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
        UniqueGames.mooExplicitZeta lam
          (Q.orderedMixedScalarEval probSeq E t z x))
      (gaussianPi (gaussianCoeffTargetDim (n + 1) m)) := by
  have hbase :=
    (Q.orderedMixedScalarGaussianFiberModel probSeq E t x)
      |>.integrable_mooExplicitZeta_gaussianTargetEval hlam
  refine hbase.congr ?_
  filter_upwards with z
  rw [Q.orderedMixedScalarGaussianFiberModel_gaussianTargetEval probSeq E t z x]

/--
The target side of the mixed finite/Gaussian replacement at coordinate `i` equals the ordered
mixed smooth-`ζ_λ` mean at step `i + 1`. This is
`mixedFiniteGaussianZetaTarget_orderedMixedScalarStep_eq` with its integrability hypothesis
supplied by `integrable_mooExplicitZeta_orderedMixedScalarEval`.
-/
theorem mixedFiniteGaussianZetaTarget_orderedMixedScalarStep_eq_integrable
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1)) {lam : ℝ} (hlam : 0 < lam) :
    FiniteProbabilityMass.mixedFiniteGaussianZetaTarget
        (FiniteProbabilityMass.tensorPrefixMass probSeq n) i lam
        (Q.orderedMixedScalarStepBase probSeq E i)
        (Q.orderedMixedScalarStepCoeff probSeq E i)
      =
    Q.orderedMixedScalarSmoothZetaMean probSeq E ((i : ℕ) + 1) lam := by
  exact
    Q.mixedFiniteGaussianZetaTarget_orderedMixedScalarStep_eq probSeq E i hlam
      (fun x =>
        Q.integrable_mooExplicitZeta_orderedMixedScalarEval
          probSeq E ((i : ℕ) + 1) x hlam)

end MultilinearCoefficientModel

end

end Invariance.Mossel
