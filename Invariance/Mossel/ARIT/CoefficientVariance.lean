import Invariance.Mossel.ARIT.CoefficientInfluence
import Invariance.Mossel.Multilinear.Tail

/-!
# Variances of the role-block coefficient model

In Theorem 6.6 of Mossel, "Gaussian bounds for noise correlation of functions", each role function
is expanded in a combined orthonormal ensemble with one block of basis functions per role
(`FiniteProbabilityMass.roleCoefficientModel`). This file shows that this embedding does not change
variances: the low-degree and high-degree variances of the role-block coefficient model of a role
function equal those of the role's own prefix coefficient model
(`FiniteProbabilityMass.roleCoefficientModel_lowDegreeVariance`,
`FiniteProbabilityMass.roleCoefficientModel_highDegreeVariance`), and for a vector of role
functions they are the sums of the per-role variances
(`VectorMultilinearCoefficientModel.roleCoefficientModel_lowDegreeVariance`,
`VectorMultilinearCoefficientModel.roleCoefficientModel_highDegreeVariance`).
-/

namespace Invariance.Mossel


open Mossel.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {I Omega : Type*}

/-- When `decode 0 = none`, the embedded multi-index `roleMultiIndex decode i sigma` is the zero
multi-index exactly when `sigma` is. -/
theorem roleMultiIndex_eq_zeroMultiIndex_iff
    {m M r : Nat} (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none) (i : I) (sigma : MultiIndex r m) :
    roleMultiIndex decode i sigma = zeroMultiIndex r M ↔
      sigma = zeroMultiIndex r m := by
  constructor
  · intro h
    funext t
    apply (roleBasisIndex_eq_zero_iff decode hzero i (sigma t)).mp
    simpa [roleMultiIndex, zeroMultiIndex] using congrFun h t
  · intro h
    subst sigma
    funext t
    rfl

/-- The low-degree variance (the squared coefficients at nonzero multi-indices of degree at most
`d`) of the role-`i` coefficient model of `f` equals that of the prefix coefficient model of `f` in
the role-`i` marginal ensemble. -/
theorem roleCoefficientModel_lowDegreeVariance
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M : Nat}
    {Pseq : Nat -> FiniteProbabilityMass (I -> Omega)}
    (E : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble (coordinateMarginal (Pseq t) i) m)
    (n : Nat) (f : NonemptyTensorPowerType Omega n -> Real)
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none) (i : I) (d : Nat) :
    (roleCoefficientModel E n f decode i).lowDegreeVariance d =
      (CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
        (fun s => E s i) n f).lowDegreeVariance d := by
  let Q := roleCoefficientModel E n f decode i
  let S := CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
    (fun s => E s i) n f
  let embed := roleMultiIndex (r := n + 1) decode i
  let image := Finset.univ.image embed
  unfold MultilinearCoefficientModel.lowDegreeVariance
  calc
    (∑ tau : MultiIndex (n + 1) M,
        if tau = zeroMultiIndex (n + 1) M then 0 else
          if Q.degree tau ≤ d then Q.coeffSq tau else 0) =
        ∑ tau ∈ image,
          if tau = zeroMultiIndex (n + 1) M then 0 else
            if Q.degree tau ≤ d then Q.coeffSq tau else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ image)
      intro tau _htau htau
      have hout : ¬∃ sigma : MultiIndex (n + 1) m,
          roleMultiIndex decode i sigma = tau := by
        simpa [image, embed] using htau
      have hcoeff : Q.coeff tau = 0 := by
        exact roleCoefficientModel_coeff_eq_zero_of_not_mem_range
          E n f decode i tau hout
      simp [MultilinearCoefficientModel.coeffSq, hcoeff]
    _ = ∑ sigma : MultiIndex (n + 1) m,
        if embed sigma = zeroMultiIndex (n + 1) M then 0 else
          if Q.degree (embed sigma) ≤ d then Q.coeffSq (embed sigma) else 0 := by
      exact Finset.sum_image (Set.injOn_of_injective
        (roleMultiIndex_injective decode hzero i))
    _ = ∑ sigma : MultiIndex (n + 1) m,
        if sigma = zeroMultiIndex (n + 1) m then 0 else
          if S.degree sigma ≤ d then S.coeffSq sigma else 0 := by
      apply Finset.sum_congr rfl
      intro sigma _hsigma
      have hzeroIndex : embed sigma = zeroMultiIndex (n + 1) M ↔
          sigma = zeroMultiIndex (n + 1) m := by
        exact roleMultiIndex_eq_zeroMultiIndex_iff decode hzero i sigma
      have hdegree : Q.degree (embed sigma) = S.degree sigma := by
        exact degree_roleMultiIndex decode hzero i Q S sigma
      have hcoeff : Q.coeff (embed sigma) = S.coeff sigma := by
        exact roleCoefficientModel_coeff_roleMultiIndex
          E n f decode hzero i sigma
      simp only [hzeroIndex, hdegree]
      rw [show Q.coeffSq (embed sigma) = S.coeffSq sigma by
        simp [MultilinearCoefficientModel.coeffSq, hcoeff]]

/-- The high-degree variance (the squared coefficients at multi-indices of degree greater than `d`)
of the role-`i` coefficient model of `f` equals that of the prefix coefficient model of `f` in the
role-`i` marginal ensemble. -/
theorem roleCoefficientModel_highDegreeVariance
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M : Nat}
    {Pseq : Nat -> FiniteProbabilityMass (I -> Omega)}
    (E : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble (coordinateMarginal (Pseq t) i) m)
    (n : Nat) (f : NonemptyTensorPowerType Omega n -> Real)
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none) (i : I) (d : Nat) :
    (roleCoefficientModel E n f decode i).highDegreeVariance d =
      (CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
        (fun s => E s i) n f).highDegreeVariance d := by
  let Q := roleCoefficientModel E n f decode i
  let S := CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
    (fun s => E s i) n f
  let embed := roleMultiIndex (r := n + 1) decode i
  let image := Finset.univ.image embed
  unfold MultilinearCoefficientModel.highDegreeVariance
  calc
    (∑ tau : MultiIndex (n + 1) M,
        if d < Q.degree tau then Q.coeffSq tau else 0) =
        ∑ tau ∈ image,
          if d < Q.degree tau then Q.coeffSq tau else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ image)
      intro tau _htau htau
      have hout : ¬∃ sigma : MultiIndex (n + 1) m,
          roleMultiIndex decode i sigma = tau := by
        simpa [image, embed] using htau
      have hcoeff : Q.coeff tau = 0 := by
        exact roleCoefficientModel_coeff_eq_zero_of_not_mem_range
          E n f decode i tau hout
      simp [MultilinearCoefficientModel.coeffSq, hcoeff]
    _ = ∑ sigma : MultiIndex (n + 1) m,
        if d < Q.degree (embed sigma) then Q.coeffSq (embed sigma) else 0 := by
      exact Finset.sum_image (Set.injOn_of_injective
        (roleMultiIndex_injective decode hzero i))
    _ = ∑ sigma : MultiIndex (n + 1) m,
        if d < S.degree sigma then S.coeffSq sigma else 0 := by
      apply Finset.sum_congr rfl
      intro sigma _hsigma
      have hdegree : Q.degree (embed sigma) = S.degree sigma := by
        exact degree_roleMultiIndex decode hzero i Q S sigma
      have hcoeff : Q.coeff (embed sigma) = S.coeff sigma := by
        exact roleCoefficientModel_coeff_roleMultiIndex
          E n f decode hzero i sigma
      simp only [hdegree]
      rw [show Q.coeffSq (embed sigma) = S.coeffSq sigma by
        simp [MultilinearCoefficientModel.coeffSq, hcoeff]]

end FiniteProbabilityMass

namespace VectorMultilinearCoefficientModel

/-- The low-degree variance of the vector role coefficient model is the sum over roles `j` of the
low-degree variances of the prefix coefficient models of `f (role j)`. -/
theorem roleCoefficientModel_lowDegreeVariance
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M n k : Nat}
    {Pseq : Nat -> FiniteProbabilityMass (I -> Omega)}
    (E : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble
        (FiniteProbabilityMass.coordinateMarginal (Pseq t) i) m)
    (role : Fin k ≃ I)
    (f : I -> NonemptyTensorPowerType Omega n -> Real)
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none) (d : Nat) :
    (roleCoefficientModel E role f decode).lowDegreeVariance d =
      ∑ j : Fin k,
        (CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
          (fun s => E s (role j)) n (f (role j))).lowDegreeVariance d := by
  unfold VectorMultilinearCoefficientModel.lowDegreeVariance
  apply Finset.sum_congr rfl
  intro j _hj
  exact FiniteProbabilityMass.roleCoefficientModel_lowDegreeVariance
    E n (f (role j)) decode hzero (role j) d

/-- The high-degree variance of the vector role coefficient model is the sum over roles `j` of the
high-degree variances of the prefix coefficient models of `f (role j)`. -/
theorem roleCoefficientModel_highDegreeVariance
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M n k : Nat}
    {Pseq : Nat -> FiniteProbabilityMass (I -> Omega)}
    (E : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble
        (FiniteProbabilityMass.coordinateMarginal (Pseq t) i) m)
    (role : Fin k ≃ I)
    (f : I -> NonemptyTensorPowerType Omega n -> Real)
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none) (d : Nat) :
    (roleCoefficientModel E role f decode).highDegreeVariance d =
      ∑ j : Fin k,
        (CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
          (fun s => E s (role j)) n (f (role j))).highDegreeVariance d := by
  unfold VectorMultilinearCoefficientModel.highDegreeVariance
  apply Finset.sum_congr rfl
  intro j _hj
  exact FiniteProbabilityMass.roleCoefficientModel_highDegreeVariance
    E n (f (role j)) decode hzero (role j) d

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
