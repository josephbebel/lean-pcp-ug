import Invariance.Mossel.ARIT.RoleEvaluation

/-!
# Influences of the role-block coefficient model

The role-block coefficient model of a role function `f` has its nonzero coefficients exactly on
the image of the injective multi-index embedding `roleMultiIndex`, with the coefficients of the
role's own prefix coefficient model. Consequently its low-degree influences agree with those of
the role's prefix model (`roleCoefficientModel_lowDegreeInfluence`).
-/

namespace Invariance.Mossel


open Mossel.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {I Omega : Type*}

theorem roleBasisIndex_injective
    {m M : Nat} (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none) (i : I) :
    Function.Injective (roleBasisIndex decode i) := by
  intro a
  refine Fin.cases ?_ (fun u => ?_) a
  · intro b
    refine Fin.cases ?_ (fun v => ?_) b
    · intro _h
      rfl
    · intro h
      have hdecode := congrArg decode h
      simp [roleBasisIndex, hzero] at hdecode
  · intro b
    refine Fin.cases ?_ (fun v => ?_) b
    · intro h
      have hdecode := congrArg decode h
      simp [roleBasisIndex, hzero] at hdecode
    · intro h
      have hdecode := congrArg decode h
      simpa [roleBasisIndex] using hdecode

theorem roleBasisIndex_eq_zero_iff
    {m M : Nat} (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none) (i : I) (a : Fin (m + 1)) :
    roleBasisIndex decode i a = 0 ↔ a = 0 := by
  constructor
  · intro h
    apply roleBasisIndex_injective decode hzero i
    rw [h]
    rfl
  · intro h
    subst a
    rfl

/-- The combined multi-index obtained from a role-`i` multi-index by applying `roleBasisIndex` in
every position. -/
def roleMultiIndex
    {m M r : Nat} (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (i : I) (sigma : MultiIndex r m) : MultiIndex r M :=
  fun t => roleBasisIndex decode i (sigma t)

theorem roleMultiIndex_injective
    {m M r : Nat} (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none) (i : I) :
    Function.Injective (roleMultiIndex (r := r) decode i) := by
  intro sigma tau h
  funext t
  exact roleBasisIndex_injective decode hzero i (congrFun h t)

theorem roleMultiIndex_apply_ne_zero_iff
    {m M r : Nat} (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none) (i : I) (sigma : MultiIndex r m)
    (t : Fin r) :
    roleMultiIndex decode i sigma t ≠ 0 ↔ sigma t ≠ 0 := by
  unfold roleMultiIndex
  exact not_congr (roleBasisIndex_eq_zero_iff decode hzero i (sigma t))

theorem degree_roleMultiIndex
    {m M r : Nat} (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none) (i : I)
    (Q : MultilinearCoefficientModel r M)
    (S : MultilinearCoefficientModel r m) (sigma : MultiIndex r m) :
    Q.degree (roleMultiIndex decode i sigma) = S.degree sigma := by
  unfold MultilinearCoefficientModel.degree MultilinearCoefficientModel.support
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact roleMultiIndex_apply_ne_zero_iff decode hzero i sigma t

theorem nonemptyTensorPowerFinEquiv_tensorRoleBasisIndex
    {m M : Nat} (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (i : I) :
    forall (n : Nat) (a : NonemptyTensorPowerType (Fin (m + 1)) n),
      nonemptyTensorPowerFinEquiv (Fin (M + 1)) n
          (tensorRoleBasisIndex decode i n a) =
        roleMultiIndex decode i
          (nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a)
  | 0, _a => by
      funext t
      exact Fin.cases rfl (fun u => Fin.elim0 u) t
  | n + 1, a => by
      funext t
      refine Fin.cases ?_ (fun u => ?_) t
      · rfl
      · exact congrFun
          (nonemptyTensorPowerFinEquiv_tensorRoleBasisIndex
            decode i n a.2) u

theorem roleCoefficientModel_coeff_eq_sum_roleMultiIndex
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M : Nat}
    {Pseq : Nat -> FiniteProbabilityMass (I -> Omega)}
    (E : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble (coordinateMarginal (Pseq t) i) m)
    (n : Nat) (f : NonemptyTensorPowerType Omega n -> Real)
    (decode : Fin (M + 1) ≃ Option (I × Fin m)) (i : I)
    (tau : MultiIndex (n + 1) M) :
    (roleCoefficientModel E n f decode i).coeff tau =
      ∑ sigma : MultiIndex (n + 1) m,
        if roleMultiIndex decode i sigma = tau then
          (CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
            (fun t => E t i) n f).coeff sigma
        else 0 := by
  unfold roleCoefficientModel
  let e := nonemptyTensorPowerFinEquiv (Fin (m + 1)) n
  apply Fintype.sum_equiv e
  intro a
  have heq : tensorRoleBasisIndex decode i n a =
      (nonemptyTensorPowerFinEquiv (Fin (M + 1)) n).symm tau ↔
        roleMultiIndex decode i (e a) = tau := by
    rw [← nonemptyTensorPowerFinEquiv_tensorRoleBasisIndex decode i n a]
    constructor
    · intro h
      rw [h]
      simp
    · intro h
      apply (nonemptyTensorPowerFinEquiv (Fin (M + 1)) n).injective
      simpa using h
  by_cases h : tensorRoleBasisIndex decode i n a =
      (nonemptyTensorPowerFinEquiv (Fin (M + 1)) n).symm tau
  · simp only [h, heq.mp h, ite_true]
    exact (CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel_tensorCoeff
      (fun t => E t i) n f a).symm
  · simp only [h, mt heq.mpr h, ite_false]

theorem roleCoefficientModel_coeff_roleMultiIndex
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M : Nat}
    {Pseq : Nat -> FiniteProbabilityMass (I -> Omega)}
    (E : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble (coordinateMarginal (Pseq t) i) m)
    (n : Nat) (f : NonemptyTensorPowerType Omega n -> Real)
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none) (i : I)
    (sigma : MultiIndex (n + 1) m) :
    (roleCoefficientModel E n f decode i).coeff
        (roleMultiIndex decode i sigma) =
      (CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
        (fun t => E t i) n f).coeff sigma := by
  rw [roleCoefficientModel_coeff_eq_sum_roleMultiIndex]
  rw [Fintype.sum_eq_single sigma]
  · simp
  · intro tau hne
    have hmap : roleMultiIndex decode i tau ≠
        roleMultiIndex decode i sigma := by
      exact fun h => hne (roleMultiIndex_injective decode hzero i h)
    simp [hmap]

theorem roleCoefficientModel_coeff_eq_zero_of_not_mem_range
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M : Nat}
    {Pseq : Nat -> FiniteProbabilityMass (I -> Omega)}
    (E : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble (coordinateMarginal (Pseq t) i) m)
    (n : Nat) (f : NonemptyTensorPowerType Omega n -> Real)
    (decode : Fin (M + 1) ≃ Option (I × Fin m)) (i : I)
    (tau : MultiIndex (n + 1) M)
    (hout : ¬∃ sigma : MultiIndex (n + 1) m,
      roleMultiIndex decode i sigma = tau) :
    (roleCoefficientModel E n f decode i).coeff tau = 0 := by
  rw [roleCoefficientModel_coeff_eq_sum_roleMultiIndex]
  apply Finset.sum_eq_zero
  intro sigma _hsigma
  simp only [ite_eq_right_iff]
  exact fun h => False.elim (hout ⟨sigma, h⟩)

/-- The `d`-low-degree influence of coordinate `t` on the role coefficient model of `f` equals
that on role `i`'s own prefix coefficient model of `f`. -/
theorem roleCoefficientModel_lowDegreeInfluence
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M : Nat}
    {Pseq : Nat -> FiniteProbabilityMass (I -> Omega)}
    (E : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble (coordinateMarginal (Pseq t) i) m)
    (n : Nat) (f : NonemptyTensorPowerType Omega n -> Real)
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none) (i : I) (d : Nat) (t : Fin (n + 1)) :
    (roleCoefficientModel E n f decode i).lowDegreeInfluence d t =
      (CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
        (fun s => E s i) n f).lowDegreeInfluence d t := by
  let Q := roleCoefficientModel E n f decode i
  let S := CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
    (fun s => E s i) n f
  let embed := roleMultiIndex (r := n + 1) decode i
  let image := Finset.univ.image embed
  unfold MultilinearCoefficientModel.lowDegreeInfluence
  calc
    (∑ tau : MultiIndex (n + 1) M,
        if Q.degree tau ≤ d ∧ tau t ≠ 0 then Q.coeffSq tau else 0) =
        ∑ tau ∈ image,
          if Q.degree tau ≤ d ∧ tau t ≠ 0 then Q.coeffSq tau else 0 := by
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
        if Q.degree (embed sigma) ≤ d ∧ embed sigma t ≠ 0 then
          Q.coeffSq (embed sigma)
        else 0 := by
      exact Finset.sum_image (Set.injOn_of_injective
        (roleMultiIndex_injective decode hzero i))
    _ = ∑ sigma : MultiIndex (n + 1) m,
        if S.degree sigma ≤ d ∧ sigma t ≠ 0 then S.coeffSq sigma else 0 := by
      apply Finset.sum_congr rfl
      intro sigma _hsigma
      have hdegree : Q.degree (embed sigma) = S.degree sigma := by
        exact degree_roleMultiIndex decode hzero i Q S sigma
      have hnonzero : embed sigma t ≠ 0 ↔ sigma t ≠ 0 := by
        exact roleMultiIndex_apply_ne_zero_iff decode hzero i sigma t
      have hcoeff : Q.coeff (embed sigma) = S.coeff sigma := by
        exact roleCoefficientModel_coeff_roleMultiIndex
          E n f decode hzero i sigma
      simp only [hdegree, hnonzero]
      rw [show Q.coeffSq (embed sigma) = S.coeffSq sigma by
        simp [MultilinearCoefficientModel.coeffSq, hcoeff]]

end FiniteProbabilityMass

namespace VectorMultilinearCoefficientModel

/-- For the vector of role functions, the `d`-low-degree influence of coordinate `t` is the sum
over the `k` roles of the influences on each role's prefix coefficient model. -/
theorem roleCoefficientModel_lowDegreeInfluence
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M n k : Nat}
    {Pseq : Nat -> FiniteProbabilityMass (I -> Omega)}
    (E : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble
        (FiniteProbabilityMass.coordinateMarginal (Pseq t) i) m)
    (role : Fin k ≃ I)
    (f : I -> NonemptyTensorPowerType Omega n -> Real)
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none) (d : Nat) (t : Fin (n + 1)) :
    (roleCoefficientModel E role f decode).lowDegreeInfluence d t =
      ∑ j : Fin k,
        (CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
          (fun s => E s (role j)) n (f (role j))).lowDegreeInfluence d t := by
  unfold VectorMultilinearCoefficientModel.lowDegreeInfluence
  apply Finset.sum_congr rfl
  intro j _hj
  exact FiniteProbabilityMass.roleCoefficientModel_lowDegreeInfluence
    E n (f (role j)) decode hzero (role j) d t

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
