import Invariance.Mossel.Hypercontractivity.BonamiPrefix
import Invariance.Mossel.SmoothedTheorem.MeanMatching

/-!
# Bonami smoothing on finite product spaces

This file studies the smoothing operator used in the proof of Theorem 6.3 of Mossel, "Gaussian
bounds for noise correlation of functions" (the Majority Is Stablest type bound). The
one-coordinate Bonami operator `f ↦ η f + (1 - η) E f` is a Markov averaging operator, so its
product over the coordinates (`tensorPrefixOp`) preserves `[0,1]`-valuedness and means. When each
coordinate carries a complete orthonormal basis (`CompleteFiniteOrthonormalEnsemble`), the
product operator multiplies the coefficient of each multilinear monomial of degree `|σ|` by
`η^|σ|`. This identifies the paper's smoothed functions `T_{1-γ} f` (with `η = 1 - γ`) with the
coefficient-level noise `Q.noise η` used by the smoothed invariance theorem.

## Main results

* `sourceBonamiSmoothVector_mem_Icc`: smoothing preserves `[0,1]`-valued vector functions.
* `sourceBonamiSmoothVector_eq_noise_tensorPrefixEval`: smoothing equals coefficient noise.
* `avg_sourceBonamiSmoothVector_coord_eq_source_avg`: smoothing preserves coordinate means.
-/

namespace Invariance.Mossel


open Mossel.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

theorem avg_mem_Icc_of_mem_Icc
    (P : FiniteProbabilityMass Ω) {f : Ω → ℝ}
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) :
    0 ≤ P.avg f ∧ P.avg f ≤ 1 := by
  constructor
  · exact P.avg_nonneg fun ω : Ω => (hf ω).1
  · have hle :=
      P.avg_le_of_pointwise (f := f) (g := fun _ : Ω => (1 : ℝ))
        fun ω : Ω => (hf ω).2
    simpa [P.avg_const 1] using hle

/--
For `0 ≤ η ≤ 1`, the one-coordinate Bonami smoothing operator maps `[0,1]`-valued functions to
`[0,1]`-valued functions (the Markov property used in Mossel's Theorem 6.3).
-/
theorem bonamiNoiseOperator_mem_Icc
    (P : FiniteProbabilityMass Ω) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {f : Ω → ℝ}
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) :
    ∀ ω : Ω, 0 ≤ bonamiNoiseOperator P η f ω ∧
      bonamiNoiseOperator P η f ω ≤ 1 := by
  have havg := avg_mem_Icc_of_mem_Icc P hf
  intro ω
  have hηcomp : 0 ≤ 1 - η := by linarith
  constructor
  · unfold bonamiNoiseOperator
    exact add_nonneg (mul_nonneg hη0 (hf ω).1)
      (mul_nonneg hηcomp havg.1)
  · unfold bonamiNoiseOperator
    calc
      η * f ω + (1 - η) * P.avg f
          ≤ η * 1 + (1 - η) * 1 := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left (hf ω).2 hη0)
              (mul_le_mul_of_nonneg_left havg.2 hηcomp)
      _ = 1 := by ring

/--
The one-coordinate Bonami smoothing operator preserves means, as used in the proof of Mossel's
Theorem 6.3.
-/
theorem avg_bonamiNoiseOperator
    (P : FiniteProbabilityMass Ω) (η : ℝ) (f : Ω → ℝ) :
    P.avg (bonamiNoiseOperator P η f) = P.avg f := by
  unfold bonamiNoiseOperator
  rw [P.avg_add]
  rw [avg_const_mul_left P]
  rw [P.avg_const]
  ring

/-- Expectation commutes with complementing a scalar observable: `E[1 - f] = 1 - E f`. -/
theorem avg_one_sub (P : FiniteProbabilityMass Ω) (f : Ω → ℝ) :
    P.avg (fun ω : Ω => 1 - f ω) = 1 - P.avg f := by
  unfold Probability.FiniteProbabilityMass.avg
  calc
    (∑ ω : Ω, P.weight ω * (1 - f ω))
        =
      (∑ ω : Ω, P.weight ω) - ∑ ω : Ω, P.weight ω * f ω := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro ω _hω
        ring
    _ = 1 - ∑ ω : Ω, P.weight ω * f ω := by
        rw [P.total]

/-- One-coordinate Bonami smoothing commutes with complementing an observable. -/
theorem bonamiNoiseOperator_one_sub
    (P : FiniteProbabilityMass Ω) (η : ℝ) (f : Ω → ℝ) :
    bonamiNoiseOperator P η (fun ω : Ω => 1 - f ω) =
      fun ω : Ω => 1 - bonamiNoiseOperator P η f ω := by
  funext ω
  unfold bonamiNoiseOperator
  rw [avg_one_sub P]
  ring

/--
For `0 ≤ η ≤ 1`, the product Bonami smoothing operator on `n + 1` coordinates preserves
`[0,1]`-valued functions.
-/
theorem tensorPrefixOp_bonamiNoiseOperator_mem_Icc
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ∀ (n : ℕ) (P : ℕ → FiniteProbabilityMass Ω)
      (F : NonemptyTensorPowerType Ω n → ℝ),
      (∀ x : NonemptyTensorPowerType Ω n, 0 ≤ F x ∧ F x ≤ 1) →
      ∀ x : NonemptyTensorPowerType Ω n,
        0 ≤ tensorPrefixOp (fun i : ℕ => bonamiNoiseOperator (P i) η) n F x ∧
          tensorPrefixOp (fun i : ℕ => bonamiNoiseOperator (P i) η) n F x ≤ 1
  | 0, P, F, hF, x => by
      simpa [tensorPrefixOp] using
        bonamiNoiseOperator_mem_Icc (P 0) hη0 hη1 hF x
  | n + 1, P, F, hF, x => by
      let Ptail : ℕ → FiniteProbabilityMass Ω := fun i : ℕ => P (i + 1)
      let Ttail : ℕ → (Ω → ℝ) → Ω → ℝ :=
        fun i : ℕ => bonamiNoiseOperator (Ptail i) η
      have htailRange :
          ∀ x0 : Ω,
            0 ≤ tensorPrefixOp Ttail n
                  (fun y : NonemptyTensorPowerType Ω n => F (x0, y)) x.2 ∧
              tensorPrefixOp Ttail n
                  (fun y : NonemptyTensorPowerType Ω n => F (x0, y)) x.2 ≤ 1 := by
        intro x0
        exact tensorPrefixOp_bonamiNoiseOperator_mem_Icc hη0 hη1 n Ptail
          (fun y : NonemptyTensorPowerType Ω n => F (x0, y))
          (fun y : NonemptyTensorPowerType Ω n => hF (x0, y)) x.2
      have hhead :=
        bonamiNoiseOperator_mem_Icc (P 0) hη0 hη1
          (f := fun x0 : Ω =>
            tensorPrefixOp Ttail n
              (fun y : NonemptyTensorPowerType Ω n => F (x0, y)) x.2)
          htailRange x.1
      simpa [tensorPrefixOp, finiteProductTensorOp, Ptail, Ttail] using hhead

/-- The product Bonami smoothing operator commutes with complementing an observable. -/
theorem tensorPrefixOp_bonamiNoiseOperator_one_sub
    (η : ℝ) :
    ∀ (n : ℕ) (P : ℕ → FiniteProbabilityMass Ω)
      (F : NonemptyTensorPowerType Ω n → ℝ),
      tensorPrefixOp (fun i : ℕ => bonamiNoiseOperator (P i) η) n
          (fun x : NonemptyTensorPowerType Ω n => 1 - F x)
        =
      fun x : NonemptyTensorPowerType Ω n =>
        1 - tensorPrefixOp (fun i : ℕ => bonamiNoiseOperator (P i) η) n F x
  | 0, P, F => by
      funext x
      change
        bonamiNoiseOperator (P 0) η
            (fun ω : Ω => 1 - (fun x : NonemptyTensorPowerType Ω 0 => F x) ω) x =
          1 -
            bonamiNoiseOperator (P 0) η
              (fun ω : Ω => (fun x : NonemptyTensorPowerType Ω 0 => F x) ω) x
      exact congrFun
        (bonamiNoiseOperator_one_sub (P 0) η
          (fun ω : Ω => (fun x : NonemptyTensorPowerType Ω 0 => F x) ω)) x
  | n + 1, P, F => by
      let Ptail : ℕ → FiniteProbabilityMass Ω := fun i : ℕ => P (i + 1)
      let Ttail : ℕ → (Ω → ℝ) → Ω → ℝ :=
        fun i : ℕ => bonamiNoiseOperator (Ptail i) η
      funext x
      have htail :
          (fun x0 : Ω =>
              tensorPrefixOp Ttail n
                (fun y : NonemptyTensorPowerType Ω n => 1 - F (x0, y)) x.2)
            =
          fun x0 : Ω =>
            1 -
              tensorPrefixOp Ttail n
                (fun y : NonemptyTensorPowerType Ω n => F (x0, y)) x.2 := by
        funext x0
        have h :=
          congrFun
            (tensorPrefixOp_bonamiNoiseOperator_one_sub η n Ptail
              (fun y : NonemptyTensorPowerType Ω n => F (x0, y))) x.2
        exact h
      have hhead :=
        congrFun
          (bonamiNoiseOperator_one_sub (P 0) η
            (fun x0 : Ω =>
              tensorPrefixOp Ttail n
                (fun y : NonemptyTensorPowerType Ω n => F (x0, y)) x.2)) x.1
      simpa [tensorPrefixOp, finiteProductTensorOp, Ptail, Ttail, htail] using hhead

end FiniteProbabilityMass

namespace MultilinearCoefficientModel

variable {n m : ℕ} (Q : MultilinearCoefficientModel n m)

@[simp]
theorem meanCoeff_noise (η : ℝ) :
    (Q.noise η).meanCoeff = Q.meanCoeff := by
  simp [meanCoeff, noise, Q.degree_zeroMultiIndex]

end MultilinearCoefficientModel

namespace FiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

/--
A single product basis vector is the linear evaluation of the corresponding Kronecker-delta
coefficient array.
-/
theorem tensorPrefixLinearEval_single_eq_tensorPrefixBasis
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (n : ℕ) (a : NonemptyTensorPowerType (Fin (m + 1)) n) :
    tensorPrefixLinearEval P E n
        (fun b : NonemptyTensorPowerType (Fin (m + 1)) n =>
          if b = a then 1 else 0)
      =
    tensorPrefixBasis P E n a := by
  funext x
  unfold tensorPrefixLinearEval
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _hb hba
    simp [hba]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ a))

end FiniteOrthonormalEnsemble

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω]
variable {m n k : ℕ}

/--
Coordinatewise product Bonami smoothing of a vector-valued function on `n + 1` coordinates, with
coordinate `i` distributed as `PR i`. With `η = 1 - γ` this is the smoothing `T_{1-γ}` in the
proof of Mossel's Theorem 6.3.
-/
def sourceBonamiSmoothVector
    (PR : ℕ → FiniteProbabilityMass Ω)
    (n : ℕ) {k : ℕ} (η : ℝ)
    (F : NonemptyTensorPowerType Ω n → Fin k → ℝ) :
    NonemptyTensorPowerType Ω n → Fin k → ℝ :=
  fun x j =>
    FiniteProbabilityMass.tensorPrefixOp
      (fun i : ℕ => FiniteProbabilityMass.bonamiNoiseOperator (PR i) η)
      n (fun y : NonemptyTensorPowerType Ω n => F y j) x

/--
For `0 ≤ η ≤ 1`, `sourceBonamiSmoothVector` preserves coordinatewise `[0,1]` range.
-/
theorem sourceBonamiSmoothVector_mem_Icc
    (PR : ℕ → FiniteProbabilityMass Ω)
    (n : ℕ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {F : NonemptyTensorPowerType Ω n → Fin k → ℝ}
    (hF : ∀ x : NonemptyTensorPowerType Ω n, ∀ j : Fin k,
      0 ≤ F x j ∧ F x j ≤ 1) :
    ∀ x : NonemptyTensorPowerType Ω n, ∀ j : Fin k,
      0 ≤ sourceBonamiSmoothVector PR n η F x j ∧
        sourceBonamiSmoothVector PR n η F x j ≤ 1 := by
  intro x j
  exact
    FiniteProbabilityMass.tensorPrefixOp_bonamiNoiseOperator_mem_Icc
      hη0 hη1 n PR (fun y : NonemptyTensorPowerType Ω n => F y j)
      (fun y : NonemptyTensorPowerType Ω n => hF y j) x

/--
When each coordinate carries a complete orthonormal basis, product Bonami smoothing of
`F` is the evaluation of the coefficient noise `η^|σ|` applied to the multilinear expansion of `F`.
-/
theorem sourceBonamiSmoothVector_eq_noise_tensorPrefixEval
    (PR : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (n : ℕ) (η : ℝ)
    (F : NonemptyTensorPowerType Ω n → Fin k → ℝ) :
    sourceBonamiSmoothVector PR n η F =
      fun x : NonemptyTensorPowerType Ω n => fun j : Fin k =>
        (((vectorPrefixCoefficientModel ER n F).noise η).coord j).tensorPrefixEval
          PR (sequenceEnsemble ER) x := by
  funext x j
  let Qj := (vectorPrefixCoefficientModel ER n F).coord j
  have hsource :
      Qj.tensorPrefixEval PR (sequenceEnsemble ER) =
        fun y : NonemptyTensorPowerType Ω n => F y j := by
    change (prefixCoefficientModel ER n
        (fun y : NonemptyTensorPowerType Ω n => F y j)).tensorPrefixEval
          PR (sequenceEnsemble ER) =
        fun y : NonemptyTensorPowerType Ω n => F y j
    exact tensorPrefixEval_prefixCoefficientModel ER n
      (fun y : NonemptyTensorPowerType Ω n => F y j)
  have hdiag :
      FiniteOrthonormalEnsemble.OneCoordDiagonalAction
        PR (sequenceEnsemble ER)
        (fun i : ℕ => FiniteProbabilityMass.bonamiNoiseOperator (PR i) η) η :=
    FiniteOrthonormalEnsemble.oneCoordDiagonalAction_bonamiNoiseOperator
      PR (sequenceEnsemble ER) η
  have hnoise :=
    Qj.tensorPrefixOp_tensorPrefixEval_eq_noise PR (sequenceEnsemble ER)
      (fun i : ℕ => FiniteProbabilityMass.bonamiNoiseOperator (PR i) η)
      hdiag
  have hpoint := congrFun hnoise x
  rw [hsource] at hpoint
  simpa [sourceBonamiSmoothVector, Qj, VectorMultilinearCoefficientModel.noise]
    using hpoint

/--
Extracting coefficients, in a complete orthonormal basis, from the evaluation of a coefficient
model returns the original coefficients.
-/
theorem tensorPrefixCoeff_tensorPrefixEval
    (PR : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (n : ℕ) (Q : MultilinearCoefficientModel (n + 1) m)
    (a : NonemptyTensorPowerType (Fin (m + 1)) n) :
    tensorPrefixCoeff ER n (Q.tensorPrefixEval PR (sequenceEnsemble ER)) a =
      Q.tensorCoeff a := by
  let basisCoeff :
      NonemptyTensorPowerType (Fin (m + 1)) n → ℝ :=
    fun b => if b = a then 1 else 0
  have hbasis :
      FiniteOrthonormalEnsemble.tensorPrefixBasis PR (sequenceEnsemble ER) n a =
        FiniteOrthonormalEnsemble.tensorPrefixLinearEval PR (sequenceEnsemble ER)
          n basisCoeff := by
    exact
      (FiniteOrthonormalEnsemble.tensorPrefixLinearEval_single_eq_tensorPrefixBasis
        PR (sequenceEnsemble ER) n a).symm
  calc
    tensorPrefixCoeff ER n (Q.tensorPrefixEval PR (sequenceEnsemble ER)) a
        =
      (FiniteProbabilityMass.tensorPrefixMass PR n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          FiniteOrthonormalEnsemble.tensorPrefixLinearEval PR (sequenceEnsemble ER)
              n Q.tensorCoeff x *
            FiniteOrthonormalEnsemble.tensorPrefixLinearEval PR (sequenceEnsemble ER)
              n basisCoeff x) := by
        unfold tensorPrefixCoeff MultilinearCoefficientModel.tensorPrefixEval
        rw [hbasis]
    _ =
      ∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
        Q.tensorCoeff b * basisCoeff b := by
        exact
          FiniteOrthonormalEnsemble.avg_tensorPrefixLinearEval_mul_tensorPrefixLinearEval
            PR (sequenceEnsemble ER) n Q.tensorCoeff basisCoeff
    _ = Q.tensorCoeff a := by
        rw [Finset.sum_eq_single a]
        · simp [basisCoeff]
        · intro b _hb hba
          simp [basisCoeff, hba]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ a))

/--
Re-expanding the evaluation of a coefficient model in a complete orthonormal basis recovers the
coefficient model.
-/
theorem prefixCoefficientModel_tensorPrefixEval_eq
    (PR : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (n : ℕ) (Q : MultilinearCoefficientModel (n + 1) m) :
    prefixCoefficientModel ER n (Q.tensorPrefixEval PR (sequenceEnsemble ER)) = Q := by
  apply MultilinearCoefficientModel.ext_coeff
  intro σ
  let a :=
    (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n).symm σ
  have hcoeff := tensorPrefixCoeff_tensorPrefixEval PR ER n Q a
  change
    tensorPrefixCoeff ER n (Q.tensorPrefixEval PR (sequenceEnsemble ER)) a =
      Q.coeff σ
  simpa [a, MultilinearCoefficientModel.tensorCoeff] using hcoeff

/--
The multilinear expansion of the Bonami-smoothed function `sourceBonamiSmoothVector PR n η F` is
the coefficient noise `η^|σ|` applied to the expansion of `F`.
-/
theorem vectorPrefixCoefficientModel_sourceBonamiSmoothVector
    (PR : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (n : ℕ) (η : ℝ)
    (F : NonemptyTensorPowerType Ω n → Fin k → ℝ) :
    vectorPrefixCoefficientModel ER n (sourceBonamiSmoothVector PR n η F) =
      (vectorPrefixCoefficientModel ER n F).noise η := by
  apply VectorMultilinearCoefficientModel.ext_coord
  intro j
  let Qj := (vectorPrefixCoefficientModel ER n F).coord j
  have hsmooth :=
    sourceBonamiSmoothVector_eq_noise_tensorPrefixEval PR ER n η F
  have hfun :
      (fun x : NonemptyTensorPowerType Ω n =>
          sourceBonamiSmoothVector PR n η F x j)
        =
      (Qj.noise η).tensorPrefixEval PR (sequenceEnsemble ER) := by
    funext x
    have hpoint := congrFun (congrFun hsmooth x) j
    simpa [Qj, VectorMultilinearCoefficientModel.noise] using hpoint
  calc
    (vectorPrefixCoefficientModel ER n (sourceBonamiSmoothVector PR n η F)).coord j
        =
      prefixCoefficientModel ER n
        (fun x : NonemptyTensorPowerType Ω n =>
          sourceBonamiSmoothVector PR n η F x j) := rfl
    _ =
      prefixCoefficientModel ER n
        ((Qj.noise η).tensorPrefixEval PR (sequenceEnsemble ER)) := by
        rw [hfun]
    _ = Qj.noise η := prefixCoefficientModel_tensorPrefixEval_eq PR ER n (Qj.noise η)
    _ = ((vectorPrefixCoefficientModel ER n F).noise η).coord j := rfl

/--
Bonami smoothing preserves each coordinate mean of a vector function (the mean-preservation step
of Mossel's Theorem 6.3).
-/
theorem avg_sourceBonamiSmoothVector_coord_eq_source_avg
    (PR : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (n : ℕ) (η : ℝ)
    (F : NonemptyTensorPowerType Ω n → Fin k → ℝ) (j : Fin k) :
    (FiniteProbabilityMass.tensorPrefixMass PR n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          sourceBonamiSmoothVector PR n η F x j)
      =
    (FiniteProbabilityMass.tensorPrefixMass PR n).avg
        (fun x : NonemptyTensorPowerType Ω n => F x j) := by
  let Qj := (vectorPrefixCoefficientModel ER n F).coord j
  have hsmooth :=
    sourceBonamiSmoothVector_eq_noise_tensorPrefixEval PR ER n η F
  have hleft :
      (FiniteProbabilityMass.tensorPrefixMass PR n).avg
          (fun x : NonemptyTensorPowerType Ω n =>
            sourceBonamiSmoothVector PR n η F x j)
        =
      (((vectorPrefixCoefficientModel ER n F).noise η).coord j).meanCoeff := by
    rw [hsmooth]
    exact MultilinearCoefficientModel.avg_tensorPrefixEval_eq_meanCoeff
      (((vectorPrefixCoefficientModel ER n F).noise η).coord j) PR
        (sequenceEnsemble ER)
  have hmean_noise :
      (((vectorPrefixCoefficientModel ER n F).noise η).coord j).meanCoeff =
        Qj.meanCoeff := by
    simp [Qj, VectorMultilinearCoefficientModel.noise]
  have hsource :
      (FiniteProbabilityMass.tensorPrefixMass PR n).avg
          (fun x : NonemptyTensorPowerType Ω n => F x j)
        =
      Qj.meanCoeff := by
    have hsourceEval :
        Qj.tensorPrefixEval PR (sequenceEnsemble ER) =
          fun x : NonemptyTensorPowerType Ω n => F x j := by
      change (prefixCoefficientModel ER n
          (fun x : NonemptyTensorPowerType Ω n => F x j)).tensorPrefixEval
            PR (sequenceEnsemble ER) =
          fun x : NonemptyTensorPowerType Ω n => F x j
      exact tensorPrefixEval_prefixCoefficientModel ER n
        (fun x : NonemptyTensorPowerType Ω n => F x j)
    have hcoeff :=
      MultilinearCoefficientModel.avg_tensorPrefixEval_eq_meanCoeff
        Qj PR (sequenceEnsemble ER)
    rw [← hsourceEval]
    exact hcoeff
  calc
    (FiniteProbabilityMass.tensorPrefixMass PR n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          sourceBonamiSmoothVector PR n η F x j)
        =
      (((vectorPrefixCoefficientModel ER n F).noise η).coord j).meanCoeff :=
        hleft
    _ = Qj.meanCoeff := hmean_noise
    _ =
      (FiniteProbabilityMass.tensorPrefixMass PR n).avg
        (fun x : NonemptyTensorPowerType Ω n => F x j) :=
        hsource.symm

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
