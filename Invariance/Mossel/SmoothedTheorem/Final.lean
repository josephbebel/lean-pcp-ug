import Invariance.Mossel.SmoothedTheorem.OrderedHybrid

/-!
# Mossel's Theorem 4.2 for vector multilinear coefficient models

This file proves the coefficient-level form of Theorem 4.2 of Mossel, *Gaussian bounds for noise
correlation of functions*, for a vector-valued multilinear polynomial `Q` evaluated on two
sequences of finite orthonormal ensembles whose bases match up to degree two. The invariance
principle of Theorem 4.1 (called CJ in Lean names) is applied through ordered hybrids, one
coordinate at a time. The constants of the smooth transition profile are chosen inside the
proof, so the statement only provides a threshold `K₀` above which both the `ζ = trunc` and the
`χ = truncProd` bounds hold.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace VectorMultilinearCoefficientModel
open ForMathlib

variable {Ω : Type*} [Fintype Ω]
variable {m n k : ℕ}

/--
The `ζ = trunc` conclusion of Mossel's Theorem 4.2 for `Q` with constants `c, C > 0`: for
`0 < γ < 1`, `0 < τ < 1/2` and `d = smoothedTruncationPowerDegree c K τ`, if both evaluations
of `Q` take values in `[0,1]^k`, each component of the degree-`≤ d` part has second moment at
most `1` under both laws, every low-degree influence is at most `τ`, the low-degree variance is
at most `1`, and the high-degree variance is at most `e^{-2γd}`, then the averages of `ζ(Q)`
under the source and target laws differ by at most `C τ^{cγ/K}`.
-/
def OrderedHybridTruncSmoothedEndpoint
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (K c C : ℝ) : Prop :=
  0 < c ∧ 0 < C ∧
    ∀ γ τ : ℝ,
      0 < γ →
      γ < 1 →
      0 < τ →
      τ < 1 / 2 →
      let d := smoothedTruncationPowerDegree c K τ
      (∀ x : NonemptyTensorPowerType Ω (n + 1), ∀ j : Fin k,
        0 ≤ Q.tensorPrefixEval PR ER x j ∧ Q.tensorPrefixEval PR ER x j ≤ 1) →
      (∀ x : NonemptyTensorPowerType Ω (n + 1), ∀ j : Fin k,
        0 ≤ Q.tensorPrefixEval PS ES x j ∧ Q.tensorPrefixEval PS ES x j ≤ 1) →
      (∀ j : Fin k,
        (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).secondMoment
            (fun x : NonemptyTensorPowerType Ω (n + 1) =>
              Q.lowDegreeTensorPrefixEval PR ER d x j)
          ≤ 1) →
      (∀ j : Fin k,
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).secondMoment
            (fun x : NonemptyTensorPowerType Ω (n + 1) =>
              Q.lowDegreeTensorPrefixEval PS ES d x j)
          ≤ 1) →
      (∀ i : Fin ((n + 1) + 1), Q.lowDegreeInfluence d i ≤ τ) →
      Q.lowDegreeVariance d ≤ 1 →
      Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) →
      |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            trunc (Q.tensorPrefixEval PR ER x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            trunc (Q.tensorPrefixEval PS ES x))|
        ≤ C * τ ^ (c * γ / K)

/--
The `χ = truncProd` conclusion of Mossel's Theorem 4.2 for `Q` with constants `c, C > 0`: for
`0 < γ < 1`, `0 < τ < 1/2` and `d = smoothedTruncationPowerDegree c K τ`, if every low-degree
influence is at most `τ`, the low-degree variance is at most `1`, and the high-degree variance
is at most `e^{-2γd}`, then the averages of `χ(Q)` under the source and target laws differ by
at most `C τ^{cγ/K}`.
-/
def OrderedHybridProductSmoothedEndpoint
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (K c C : ℝ) : Prop :=
  0 < c ∧ 0 < C ∧
    ∀ γ τ : ℝ,
      0 < γ →
      γ < 1 →
      0 < τ →
      τ < 1 / 2 →
      let d := smoothedTruncationPowerDegree c K τ
      (∀ i : Fin ((n + 1) + 1), Q.lowDegreeInfluence d i ≤ τ) →
      Q.lowDegreeVariance d ≤ 1 →
      Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) →
      |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncProd (Q.tensorPrefixEval PR ER x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncProd (Q.tensorPrefixEval PS ES x))|
        ≤ C * τ ^ (c * γ / K)

/--
Mossel's Theorem 4.2 for a vector multilinear coefficient model. Suppose every nonzero atom of
every source and target coordinate law has mass at least `α > 0`, and the source and target
bases agree in their moments up to degree two at each coordinate. Then there is `K₀` such that
for every `K ≥ K₀` both `OrderedHybridTruncSmoothedEndpoint` and
`OrderedHybridProductSmoothedEndpoint` hold for some constants. `K₀` depends only on `α`, the
output dimension `k` and the smooth transition profile chosen in the proof.
-/
theorem smoothedTheorem_orderedHybrid_exists_constants
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {α : ℝ}
    (hatomR : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PR i) α)
    (hatomS : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PS i) α)
    (hmatch : ∀ i : Fin ((n + 1) + 1),
      DegreeTwoMomentMatch (PR i) (PS i) (ER i).basis (ES i).basis)
    (hα0 : 0 < α) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
      (∃ cζ Cζ : ℝ,
        OrderedHybridTruncSmoothedEndpoint Q PR PS ER ES K cζ Cζ) ∧
      (∃ cχ Cχ : ℝ,
        OrderedHybridProductSmoothedEndpoint Q PR PS ER ES K cχ Cχ) := by
  rcases exists_smoothTransitionC3DerivativeBounds with
    ⟨M₀, M₁, M₂, M₃, Hprofile⟩
  let Kζ : ℝ := Real.log (explicitZetaCjAbsorbBase α k) + 1
  let Kχ : ℝ :=
    Real.log
        (transitionClampProductCjAbsorbBase α
          (transitionClampProductLineConstant M₀ M₁ M₂ M₃) k) + 1
  refine ⟨max 1 (max Kζ Kχ), ?_⟩
  intro K hK
  have hKζ : Kζ ≤ K := by
    exact (le_max_left Kζ Kχ).trans
      ((le_max_right (1 : ℝ) (max Kζ Kχ)).trans hK)
  have hKχ : Kχ ≤ K := by
    exact (le_max_right Kζ Kχ).trans
      ((le_max_right (1 : ℝ) (max Kζ Kχ)).trans hK)
  constructor
  · rcases Q.abs_avg_trunc_tensorPrefixEval_twoMass_le_powerLaw_of_orderedHybrid
        PR PS ER ES hatomR hatomS hmatch hα0 (by simpa [Kζ] using hKζ) with
      ⟨c, C, hc, hC, hend⟩
    exact ⟨c, C, hc, hC, hend⟩
  · rcases Q.abs_avg_truncProd_tensorPrefixEval_twoMass_le_powerLaw_of_orderedHybrid
        PR PS ER ES Hprofile hatomR hatomS hmatch hα0
        (by simpa [Kχ] using hKχ) with
      ⟨c, C, hc, hC, hend⟩
    exact ⟨c, C, hc, hC, hend⟩

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
