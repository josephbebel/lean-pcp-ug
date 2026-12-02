import Invariance.Mossel.CJ.TensorPrefix.ZetaTaylor
import Invariance.Mossel.CJ.ScalarTaylorMomentMatching

/-!
# Head-coordinate fiber decomposition for tensor prefixes

This file proves the tensor-prefix fiber algebra connecting the coordinate-active increment in the
proof of Theorem 4.1 of Mossel, *Gaussian bounds for noise correlation of functions*, to the
fiberwise moment-matching theorem `avg_prod_basisDegreeTwoEval_eq`. At the head coordinate, a
tensor-prefix linear evaluation is a one-coordinate linear basis expression whose coefficients are
functions of the tail.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {m n : ℕ}

/--
The head-coordinate coefficient obtained by freezing the tensor-prefix tail.
-/
def tensorPrefixHeadCoeff
    (prob : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (prob t) m)
    (n : ℕ)
    (c : NonemptyTensorPowerType (Fin (m + 1)) (n + 1) → ℝ)
    (xtail : NonemptyTensorPowerType Ω n) (a0 : Fin (m + 1)) : ℝ :=
  ∑ atail : NonemptyTensorPowerType (Fin (m + 1)) n,
    c (a0, atail) *
      tensorPrefixBasis (fun t : ℕ => prob (t + 1))
        (fun t : ℕ => E (t + 1)) n atail xtail

/--
Fiber decomposition of tensor-prefix linear evaluation at the head
coordinate.
-/
theorem tensorPrefixLinearEval_succ_eq_basisLinearEval_head
    (prob : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (prob t) m)
    (c : NonemptyTensorPowerType (Fin (m + 1)) (n + 1) → ℝ)
    (x0 : Ω) (xtail : NonemptyTensorPowerType Ω n) :
    tensorPrefixLinearEval prob E (n + 1) c (x0, xtail) =
      basisLinearEval (E 0).basis
        (tensorPrefixHeadCoeff prob E n c xtail) x0 := by
  let probTail : ℕ → FiniteProbabilityMass Ω := fun t : ℕ => prob (t + 1)
  let ETail : ∀ t : ℕ, FiniteOrthonormalEnsemble (probTail t) m :=
    fun t : ℕ => E (t + 1)
  unfold tensorPrefixLinearEval tensorPrefixHeadCoeff basisLinearEval
  calc
    (∑ a : NonemptyTensorPowerType (Fin (m + 1)) (n + 1),
        c a * tensorPrefixBasis prob E (n + 1) a (x0, xtail))
        =
      ∑ a : Fin (m + 1) × NonemptyTensorPowerType (Fin (m + 1)) n,
        c a * ((E 0).basis a.1 x0 *
          tensorPrefixBasis probTail ETail n a.2 xtail) := by
      rfl
    _ =
      ∑ a0 : Fin (m + 1),
        ∑ atail : NonemptyTensorPowerType (Fin (m + 1)) n,
          c (a0, atail) * ((E 0).basis a0 x0 *
            tensorPrefixBasis probTail ETail n atail xtail) := by
      rw [← Finset.univ_product_univ, Finset.sum_product]
    _ =
      ∑ a0 : Fin (m + 1),
        (∑ atail : NonemptyTensorPowerType (Fin (m + 1)) n,
          c (a0, atail) *
            tensorPrefixBasis probTail ETail n atail xtail) *
          (E 0).basis a0 x0 := by
      refine Finset.sum_congr rfl ?_
      intro a0 _ha0
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro atail _hatail
      ring

end FiniteOrthonormalEnsemble

namespace VectorMultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω] {m n k : ℕ}

/--
Tail-dependent one-coordinate coefficients for the head active increment of a
vector coefficient model.
-/
def tensorPrefixHeadActiveCoeff
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (prob : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (prob t) m)
    (j : Fin k) (xtail : NonemptyTensorPowerType Ω n) :
    Fin (m + 1) → ℝ :=
  FiniteOrthonormalEnsemble.tensorPrefixHeadCoeff prob E n
    (((Q.coord j).coordinateActivePart 0).tensorCoeff) xtail

/--
The head coordinate-active increment is linear in the active one-coordinate
basis, with tail-dependent coefficients.
-/
theorem tensorPrefixCoordinateActiveIncrement_head_eq_basisLinearEval
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (prob : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (prob t) m)
    (j : Fin k) (x0 : Ω) (xtail : NonemptyTensorPowerType Ω n) :
    Q.tensorPrefixCoordinateActiveIncrement prob E 0 j (x0, xtail) =
      basisLinearEval (E 0).basis
        (Q.tensorPrefixHeadActiveCoeff prob E j xtail) x0 := by
  unfold tensorPrefixCoordinateActiveIncrement tensorPrefixHeadActiveCoeff
  unfold MultilinearCoefficientModel.tensorPrefixEval
  exact
    FiniteOrthonormalEnsemble.tensorPrefixLinearEval_succ_eq_basisLinearEval_head
      prob E (((Q.coord j).coordinateActivePart 0).tensorCoeff) x0 xtail

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
