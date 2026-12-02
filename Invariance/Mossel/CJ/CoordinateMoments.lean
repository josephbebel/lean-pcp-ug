import Invariance.Mossel.TensorPrefix.Reindex

/-!
# Coordinate active increments for the invariance principle

This file proves an identity from the proof of Theorem 4.1 of Mossel, *Gaussian bounds for noise
correlation of functions* (the invariance principle, called CJ in Lean names): the
one-coordinate increment obtained by keeping precisely the monomials active in coordinate `i`
has mean zero and second moment equal to the influence of coordinate `i`.

The result is stated for evaluations on orthonormal tensor-prefix ensembles. It connects the
paper's ensemble expansion with the coefficient-level influence used by the Lindeberg estimate.
-/

namespace Invariance.Mossel


open scoped BigOperators
open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {m : ℕ}

/-- The all-constant tensor-prefix basis index. -/
def tensorPrefixZeroIndex (m : ℕ) :
    (n : ℕ) → NonemptyTensorPowerType (Fin (m + 1)) n
  | 0 => (0 : Fin (m + 1))
  | n + 1 => (0, tensorPrefixZeroIndex m n)

@[simp] theorem tensorPrefixZeroIndex_zero :
    tensorPrefixZeroIndex m 0 = (0 : Fin (m + 1)) := rfl

@[simp] theorem tensorPrefixZeroIndex_succ (n : ℕ) :
    tensorPrefixZeroIndex m (n + 1) =
      ((0 : Fin (m + 1)), tensorPrefixZeroIndex m n) := rfl

/-- The all-constant tensor-prefix basis vector is the constant `1` function. -/
theorem tensorPrefixBasis_zeroIndex
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m) :
    ∀ (n : ℕ) (x : NonemptyTensorPowerType Ω n),
      tensorPrefixBasis P E n (tensorPrefixZeroIndex m n) x = 1
  | 0, x => by
      simpa [tensorPrefixBasis, tensorPrefixZeroIndex] using
        congrFun (E 0).basis_zero x
  | n + 1, x => by
      rcases x with ⟨x0, xtail⟩
      let Ptail : ℕ → FiniteProbabilityMass Ω := fun i : ℕ => P (i + 1)
      let Etail : ∀ i : ℕ, FiniteOrthonormalEnsemble (Ptail i) m :=
        fun i : ℕ => E (i + 1)
      have hhead : (E 0).basis 0 x0 = 1 :=
        congrFun (E 0).basis_zero x0
      have htail :=
        tensorPrefixBasis_zeroIndex Ptail Etail n xtail
      simp [tensorPrefixBasis, tensorPrefixZeroIndex, hhead]
      simpa [Ptail, Etail] using htail

/--
Mean of a tensor-prefix linear expansion: only the all-constant coefficient
survives.
-/
theorem avg_tensorPrefixLinearEval
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (n : ℕ) (c : NonemptyTensorPowerType (Fin (m + 1)) n → ℝ) :
    (FiniteProbabilityMass.tensorPrefixMass P n).avg
        (tensorPrefixLinearEval P E n c)
      = c (tensorPrefixZeroIndex m n) := by
  classical
  let z : NonemptyTensorPowerType (Fin (m + 1)) n :=
    tensorPrefixZeroIndex m n
  let oneCoeff : NonemptyTensorPowerType (Fin (m + 1)) n → ℝ :=
    fun a => if a = z then 1 else 0
  have honeEval :
      tensorPrefixLinearEval P E n oneCoeff =
        tensorPrefixBasis P E n z := by
    funext x
    unfold tensorPrefixLinearEval oneCoeff z
    rw [Finset.sum_eq_single (tensorPrefixZeroIndex m n)]
    · simp
    · intro a _ha hane
      simp [hane]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  have hbasis_one :
      ∀ x : NonemptyTensorPowerType Ω n,
        tensorPrefixBasis P E n z x = 1 := by
    intro x
    exact tensorPrefixBasis_zeroIndex P E n x
  calc
    (FiniteProbabilityMass.tensorPrefixMass P n).avg
        (tensorPrefixLinearEval P E n c)
        =
      (FiniteProbabilityMass.tensorPrefixMass P n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          tensorPrefixLinearEval P E n c x *
            tensorPrefixBasis P E n z x) := by
        refine congrArg (FiniteProbabilityMass.avg _) ?_
        funext x
        rw [hbasis_one x]
        ring
    _ =
      (FiniteProbabilityMass.tensorPrefixMass P n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          tensorPrefixLinearEval P E n c x *
            tensorPrefixLinearEval P E n oneCoeff x) := by
        rw [honeEval]
    _ =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n, c a * oneCoeff a :=
        avg_tensorPrefixLinearEval_mul_tensorPrefixLinearEval P E n c oneCoeff
    _ = c z := by
        rw [Finset.sum_eq_single z]
        · simp [oneCoeff]
        · intro a _ha hane
          simp [oneCoeff, hane]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ z))

end FiniteOrthonormalEnsemble

namespace FiniteProbabilityMass

variable {m : ℕ}

/-- The tensor all-zero index reindexes to the all-zero `MultiIndex`. -/
theorem nonemptyTensorPowerFinEquiv_zeroIndex (m : ℕ) :
    ∀ n : ℕ,
      nonemptyTensorPowerFinEquiv (Fin (m + 1)) n
          (FiniteOrthonormalEnsemble.tensorPrefixZeroIndex m n)
        =
      zeroMultiIndex (n + 1) m
  | 0 => by
      change
        (piFinOneEquiv (fun _ : Fin 1 => Fin (m + 1))).symm (0 : Fin (m + 1)) =
          zeroMultiIndex 1 m
      funext i
      fin_cases i
      rfl
  | n + 1 => by
      have htail := nonemptyTensorPowerFinEquiv_zeroIndex m n
      funext i
      cases i using Fin.cases with
      | zero =>
          rfl
      | succ i =>
          exact congrFun htail i

end FiniteProbabilityMass

namespace MultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω] {m n : ℕ}

/--
The part of a multilinear coefficient model whose monomials are active in
coordinate `i`.
-/
def coordinateActivePart
    (Q : MultilinearCoefficientModel n m) (i : Fin n) :
    MultilinearCoefficientModel n m where
  coeff σ := if σ i = 0 then 0 else Q.coeff σ

@[simp] theorem coordinateActivePart_coeff
    (Q : MultilinearCoefficientModel n m) (i : Fin n) (σ : MultiIndex n m) :
    (Q.coordinateActivePart i).coeff σ =
      if σ i = 0 then 0 else Q.coeff σ := rfl

@[simp] theorem coordinateActivePart_degree
    (Q : MultilinearCoefficientModel n m) (i : Fin n) (σ : MultiIndex n m) :
    (Q.coordinateActivePart i).degree σ = Q.degree σ := rfl

/-- Active-coordinate increments have zero constant coefficient. -/
theorem meanCoeff_coordinateActivePart
    (Q : MultilinearCoefficientModel n m) (i : Fin n) :
    (Q.coordinateActivePart i).meanCoeff = 0 := by
  simp [meanCoeff, coordinateActivePart, zeroMultiIndex]

/--
Coefficient form of the second-moment identity in the proof of Theorem 4.1 of Mossel: the
squared coefficient norm of the coordinate-active part is the coordinate influence.
-/
theorem secondMomentCoeff_coordinateActivePart_eq_influence
    (Q : MultilinearCoefficientModel n m) (i : Fin n) :
    (Q.coordinateActivePart i).secondMomentCoeff = Q.influence i := by
  unfold secondMomentCoeff influence coeffSq coordinateActivePart
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases hσi : σ i = 0
  · simp [hσi]
  · simp [hσi]

/-- The variance of the coordinate-active part is also the coordinate influence. -/
theorem variance_coordinateActivePart_eq_influence
    (Q : MultilinearCoefficientModel n m) (i : Fin n) :
    (Q.coordinateActivePart i).variance = Q.influence i := by
  have hmoment :=
    (Q.coordinateActivePart i).secondMomentCoeff_eq_meanCoeff_sq_add_variance
  rw [meanCoeff_coordinateActivePart Q i,
    secondMomentCoeff_coordinateActivePart_eq_influence Q i] at hmoment
  nlinarith

/-- Degree support is preserved by passing to a coordinate-active part. -/
theorem coordinateActivePart_supportedDegreeLE
    (Q : MultilinearCoefficientModel n m) (i : Fin n) {d : ℕ}
    (hsupp : Q.supportedDegreeLE d) :
    (Q.coordinateActivePart i).supportedDegreeLE d := by
  intro σ hdeg
  by_cases hσi : σ i = 0
  · simp [coordinateActivePart, hσi]
  · simp [coordinateActivePart, hσi, hsupp σ hdeg]

/-- Mean of a tensor-prefix evaluation is the constant coefficient. -/
theorem avg_tensorPrefixEval_eq_meanCoeff
    (Q : MultilinearCoefficientModel (n + 1) m)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m) :
    (FiniteProbabilityMass.tensorPrefixMass P n).avg
        (Q.tensorPrefixEval P E)
      = Q.meanCoeff := by
  unfold tensorPrefixEval tensorCoeff meanCoeff
  rw [FiniteOrthonormalEnsemble.avg_tensorPrefixLinearEval]
  rw [FiniteProbabilityMass.nonemptyTensorPowerFinEquiv_zeroIndex m n]

/-- Coordinate-active tensor-prefix increments are mean zero. -/
theorem avg_tensorPrefixEval_coordinateActivePart
    (Q : MultilinearCoefficientModel (n + 1) m)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (i : Fin (n + 1)) :
    (FiniteProbabilityMass.tensorPrefixMass P n).avg
        ((Q.coordinateActivePart i).tensorPrefixEval P E)
      = 0 := by
  rw [avg_tensorPrefixEval_eq_meanCoeff]
  exact meanCoeff_coordinateActivePart Q i

/--
The second-moment identity in the proof of Theorem 4.1 of Mossel for orthonormal tensor-prefix
evaluations: the coordinate-active increment has second moment `Inf_i(Q)`.
-/
theorem secondMoment_tensorPrefixEval_coordinateActivePart_eq_influence
    (Q : MultilinearCoefficientModel (n + 1) m)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (i : Fin (n + 1)) :
    (FiniteProbabilityMass.tensorPrefixMass P n).secondMoment
        ((Q.coordinateActivePart i).tensorPrefixEval P E)
      = Q.influence i := by
  rw [secondMoment_tensorPrefixEval_eq_secondMomentCoeff]
  exact secondMomentCoeff_coordinateActivePart_eq_influence Q i

end MultilinearCoefficientModel

namespace VectorMultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω] {m n k : ℕ}

/-- Coordinate-active part of a vector-valued coefficient model. -/
def coordinateActivePart
    (Q : VectorMultilinearCoefficientModel n m k) (i : Fin n) :
    VectorMultilinearCoefficientModel n m k where
  coord j := (Q.coord j).coordinateActivePart i

/-- A component influence is bounded by the vector influence. -/
theorem coord_influence_le_influence
    (Q : VectorMultilinearCoefficientModel n m k) (j : Fin k) (i : Fin n) :
    (Q.coord j).influence i ≤ Q.influence i := by
  unfold influence
  exact Finset.single_le_sum
    (fun a _ha => (Q.coord a).influence_nonneg i)
    (Finset.mem_univ j)

/--
For a vector polynomial, each component's coordinate-active tensor-prefix
increment has second moment bounded by the vector coordinate influence.
-/
theorem secondMoment_tensorPrefixEval_coord_coordinateActivePart_le_influence
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (j : Fin k) (i : Fin (n + 1)) :
    (FiniteProbabilityMass.tensorPrefixMass P n).secondMoment
        (((Q.coord j).coordinateActivePart i).tensorPrefixEval P E)
      ≤ Q.influence i := by
  rw [MultilinearCoefficientModel.secondMoment_tensorPrefixEval_coordinateActivePart_eq_influence]
  exact Q.coord_influence_le_influence j i

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
