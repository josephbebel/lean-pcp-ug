import Invariance.Mossel.Ensemble.TensorReindex
import Invariance.Mossel.TensorPrefix.Reindex
import Invariance.Mossel.Multilinear.Vector

/-!
# Complete finite orthonormal ensembles

Mossel, *Gaussian bounds for noise correlation of functions*, expands functions on a finite
product space in a full orthonormal basis of each one-coordinate space, not merely an
orthonormal family. This file defines such complete ensembles
(`CompleteFiniteOrthonormalEnsemble`) and proves that the tensor basis they generate reconstructs
every function on a tensor power (`tensorReconstruct_eq`), also when the basis varies from
coordinate to coordinate (`tensorPrefixReconstruct_eq`). As a consequence every real- or
vector-valued function on a finite product space is the evaluation of its coefficient model
(`coefficientModel`, `prefixCoefficientModel` and their vector-valued versions), the form to
which the invariance principle applies.
-/

namespace Invariance.Mossel


open scoped BigOperators
open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

/--
A complete finite one-coordinate orthonormal ensemble.

The coefficient of `f` along basis vector `a` is the finite inner product
`E[f * basis a]`, and completeness says that these coefficients reconstruct
`f` pointwise.
-/
structure CompleteFiniteOrthonormalEnsemble
    {Ω : Type*} [Fintype Ω] (P : FiniteProbabilityMass Ω) (m : ℕ) where
  ensemble : FiniteOrthonormalEnsemble P m
  complete :
    ∀ f : Ω → ℝ,
      ensemble.linearEval
          (fun a : Fin (m + 1) => P.avg (fun ω : Ω => f ω * ensemble.basis a ω))
        = f

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {m : ℕ}
variable {P : FiniteProbabilityMass Ω} (E : CompleteFiniteOrthonormalEnsemble P m)

/-- One-coordinate Fourier coefficient in a complete finite orthonormal ensemble. -/
def coeff (f : Ω → ℝ) (a : Fin (m + 1)) : ℝ :=
  P.avg fun ω : Ω => f ω * E.ensemble.basis a ω

/-- One-coordinate reconstruction from Fourier coefficients. -/
def reconstruct (f : Ω → ℝ) : Ω → ℝ :=
  E.ensemble.linearEval (E.coeff f)

@[simp]
theorem reconstruct_eq (f : Ω → ℝ) :
    E.reconstruct f = f := by
  change
    E.ensemble.linearEval
        (fun a : Fin (m + 1) => P.avg (fun ω : Ω => f ω * E.ensemble.basis a ω))
      = f
  exact E.complete f

@[simp]
theorem reconstruct_apply (f : Ω → ℝ) (ω : Ω) :
    E.reconstruct f ω = f ω := by
  exact congrFun (E.reconstruct_eq f) ω

/-- Tensor-product Fourier coefficient in the complete product basis. -/
def tensorCoeff (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ)
    (a : NonemptyTensorPowerType (Fin (m + 1)) n) : ℝ :=
  (FiniteProbabilityMass.tensorPowerMass P n).avg
    fun x : NonemptyTensorPowerType Ω n =>
      f x * E.ensemble.tensorBasis n a x

/-- Tensor-product reconstruction from Fourier coefficients. -/
def tensorReconstruct (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ) :
    NonemptyTensorPowerType Ω n → ℝ :=
  E.ensemble.tensorLinearEval n (E.tensorCoeff n f)

theorem tensorCoeff_succ_eq_headCoeff
    (n : ℕ) (f : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (a : NonemptyTensorPowerType (Fin (m + 1)) (n + 1)) :
    E.tensorCoeff (n + 1) f a =
      P.avg (fun x0 : Ω =>
        (FiniteProbabilityMass.tensorPowerMass P n).avg
          (fun xtail : NonemptyTensorPowerType Ω n =>
            f (x0, xtail) * E.ensemble.tensorBasis n a.2 xtail) *
        E.ensemble.basis a.1 x0) := by
  let tailMass := FiniteProbabilityMass.tensorPowerMass P n
  change
    (P.prod tailMass).avg
        (fun x : Ω × NonemptyTensorPowerType Ω n =>
          f (x.1, x.2) * (E.ensemble.basis a.1 x.1 *
            E.ensemble.tensorBasis n a.2 x.2))
      =
    P.avg (fun x0 : Ω =>
      tailMass.avg
        (fun xtail : NonemptyTensorPowerType Ω n =>
          f (x0, xtail) * E.ensemble.tensorBasis n a.2 xtail) *
      E.ensemble.basis a.1 x0)
  rw [FiniteProbabilityMass.prod_avg P tailMass
    (fun x0 xtail =>
      f (x0, xtail) * (E.ensemble.basis a.1 x0 *
        E.ensemble.tensorBasis n a.2 xtail))]
  refine congrArg (FiniteProbabilityMass.avg P) ?_
  funext x0
  calc
    tailMass.avg (fun xtail : NonemptyTensorPowerType Ω n =>
        f (x0, xtail) *
          (E.ensemble.basis a.1 x0 * E.ensemble.tensorBasis n a.2 xtail))
        =
      tailMass.avg (fun xtail : NonemptyTensorPowerType Ω n =>
        E.ensemble.basis a.1 x0 *
          (f (x0, xtail) * E.ensemble.tensorBasis n a.2 xtail)) := by
        refine congrArg (FiniteProbabilityMass.avg tailMass) ?_
        funext xtail
        ring
    _ =
      E.ensemble.basis a.1 x0 *
        tailMass.avg
          (fun xtail : NonemptyTensorPowerType Ω n =>
            f (x0, xtail) * E.ensemble.tensorBasis n a.2 xtail) := by
        rw [FiniteProbabilityMass.avg_const_mul_left]
    _ =
      tailMass.avg
          (fun xtail : NonemptyTensorPowerType Ω n =>
            f (x0, xtail) * E.ensemble.tensorBasis n a.2 xtail) *
        E.ensemble.basis a.1 x0 := by
        ring

/--
Tensor-product completeness: the tensor basis generated by a complete
one-coordinate finite orthonormal ensemble reconstructs every function on every
nonempty tensor power.
-/
theorem tensorReconstruct_eq :
    ∀ (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ),
      E.tensorReconstruct n f = f
  | 0, f => by
      funext x
      change E.reconstruct f x = f x
      exact E.reconstruct_apply f x
  | n + 1, f => by
      funext x
      let tailMass := FiniteProbabilityMass.tensorPowerMass P n
      let tailCoeff : Ω → NonemptyTensorPowerType (Fin (m + 1)) n → ℝ :=
        fun x0 atail =>
          tailMass.avg
            (fun xtail : NonemptyTensorPowerType Ω n =>
              f (x0, xtail) * E.ensemble.tensorBasis n atail xtail)
      have hhead :
          ∀ atail : NonemptyTensorPowerType (Fin (m + 1)) n,
            E.ensemble.linearEval
                (fun a0 : Fin (m + 1) =>
                  P.avg (fun x0 : Ω =>
                    tailCoeff x0 atail * E.ensemble.basis a0 x0))
                x.1 =
              tailCoeff x.1 atail := by
        intro atail
        have h := congrFun
          (E.complete (fun x0 : Ω => tailCoeff x0 atail)) x.1
        simpa [FiniteOrthonormalEnsemble.linearEval] using h
      have htail :=
        congrFun
          (tensorReconstruct_eq n (fun xtail : NonemptyTensorPowerType Ω n =>
            f (x.1, xtail))) x.2
      calc
        E.tensorReconstruct (n + 1) f x
            =
          ∑ atail : NonemptyTensorPowerType (Fin (m + 1)) n,
            E.ensemble.linearEval
                (fun a0 : Fin (m + 1) =>
                  P.avg (fun x0 : Ω =>
                    tailCoeff x0 atail * E.ensemble.basis a0 x0))
                x.1 *
              E.ensemble.tensorBasis n atail x.2 := by
            unfold tensorReconstruct tensorCoeff
            change
              (∑ a : Fin (m + 1) × NonemptyTensorPowerType (Fin (m + 1)) n,
                E.tensorCoeff (n + 1) f a *
                  (E.ensemble.basis a.1 x.1 *
                    E.ensemble.tensorBasis n a.2 x.2))
              =
              ∑ atail : NonemptyTensorPowerType (Fin (m + 1)) n,
                E.ensemble.linearEval
                    (fun a0 : Fin (m + 1) =>
                      P.avg (fun x0 : Ω =>
                        tailCoeff x0 atail * E.ensemble.basis a0 x0))
                    x.1 *
                  E.ensemble.tensorBasis n atail x.2
            rw [Fintype.sum_prod_type]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl ?_
            intro atail _hatail
            calc
              (∑ a0 : Fin (m + 1),
                  E.tensorCoeff (n + 1) f (a0, atail) *
                    (E.ensemble.basis a0 x.1 *
                      E.ensemble.tensorBasis n atail x.2))
                  =
                ∑ a0 : Fin (m + 1),
                  (P.avg (fun x0 : Ω =>
                    tailCoeff x0 atail * E.ensemble.basis a0 x0) *
                    E.ensemble.basis a0 x.1) *
                    E.ensemble.tensorBasis n atail x.2 := by
                  refine Finset.sum_congr rfl ?_
                  intro a0 _ha0
                  rw [E.tensorCoeff_succ_eq_headCoeff n f (a0, atail)]
                  ring
              _ =
                (∑ a0 : Fin (m + 1),
                  P.avg (fun x0 : Ω =>
                    tailCoeff x0 atail * E.ensemble.basis a0 x0) *
                    E.ensemble.basis a0 x.1) *
                  E.ensemble.tensorBasis n atail x.2 := by
                  rw [Finset.sum_mul]
              _ =
                E.ensemble.linearEval
                    (fun a0 : Fin (m + 1) =>
                      P.avg (fun x0 : Ω =>
                        tailCoeff x0 atail * E.ensemble.basis a0 x0))
                    x.1 *
                  E.ensemble.tensorBasis n atail x.2 := by
                  rfl
        _ =
          ∑ atail : NonemptyTensorPowerType (Fin (m + 1)) n,
            tailCoeff x.1 atail * E.ensemble.tensorBasis n atail x.2 := by
            refine Finset.sum_congr rfl ?_
            intro atail _hatail
            rw [hhead atail]
        _ = f x := by
            change
              E.ensemble.tensorLinearEval n
                  (E.tensorCoeff n
                    (fun xtail : NonemptyTensorPowerType Ω n => f (x.1, xtail))) x.2
                =
              f x
            exact htail

@[simp]
theorem tensorReconstruct_apply
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ)
    (x : NonemptyTensorPowerType Ω n) :
    E.tensorReconstruct n f x = f x := by
  exact congrFun (E.tensorReconstruct_eq n f) x

/--
The coefficient model of an arbitrary finite tensor-power function in a
complete orthonormal tensor basis.
-/
def coefficientModel (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ) :
    MultilinearCoefficientModel (n + 1) m where
  coeff σ :=
    E.tensorCoeff n f
      ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n).symm σ)

theorem coefficientModel_tensorCoeff
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ)
    (a : NonemptyTensorPowerType (Fin (m + 1)) n) :
    (E.coefficientModel n f).tensorCoeff a = E.tensorCoeff n f a := by
  unfold coefficientModel MultilinearCoefficientModel.tensorCoeff
  simp

/--
Evaluating the coefficient model of a function in the original complete
orthonormal tensor basis gives the function back pointwise.
-/
theorem tensorEval_coefficientModel
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ) :
    (E.coefficientModel n f).tensorEval E.ensemble = f := by
  funext x
  unfold MultilinearCoefficientModel.tensorEval
  have hcoeff :
      (fun a : NonemptyTensorPowerType (Fin (m + 1)) n =>
          (E.coefficientModel n f).tensorCoeff a)
        =
      E.tensorCoeff n f := by
    funext a
    exact E.coefficientModel_tensorCoeff n f a
  change
    E.ensemble.tensorLinearEval n
        (fun a : NonemptyTensorPowerType (Fin (m + 1)) n =>
          (E.coefficientModel n f).tensorCoeff a) x
      = f x
  rw [hcoeff]
  exact E.tensorReconstruct_apply n f x

/-- Vector-valued coefficient model of an arbitrary finite tensor-power function. -/
def vectorCoefficientModel
    (n : ℕ) {k : ℕ} (F : NonemptyTensorPowerType Ω n → Fin k → ℝ) :
    VectorMultilinearCoefficientModel (n + 1) m k where
  coord j := E.coefficientModel n (fun x => F x j)

/-- Fixed tensor-power evaluation of a vector-valued coefficient model. -/
def vectorTensorEval
    (n : ℕ) {k : ℕ} (Q : VectorMultilinearCoefficientModel (n + 1) m k) :
    NonemptyTensorPowerType Ω n → Fin k → ℝ :=
  fun x j => (Q.coord j).tensorEval E.ensemble x

/--
The vector-valued coefficient model of a function evaluates back to the
original function.
-/
theorem vectorTensorEval_vectorCoefficientModel
    (n : ℕ) {k : ℕ} (F : NonemptyTensorPowerType Ω n → Fin k → ℝ) :
    E.vectorTensorEval n (E.vectorCoefficientModel n F) = F := by
  funext x j
  exact congrFun (E.tensorEval_coefficientModel n (fun x => F x j)) x

/-- The underlying coordinate-varying orthonormal ensemble sequence. -/
def sequenceEnsemble
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m) :
    ∀ i : ℕ, FiniteOrthonormalEnsemble (Pseq i) m :=
  fun i => (Eseq i).ensemble

/-- Tensor-prefix coefficient for a coordinate-varying complete basis. -/
def tensorPrefixCoeff
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ)
    (a : NonemptyTensorPowerType (Fin (m + 1)) n) : ℝ :=
  (FiniteProbabilityMass.tensorPrefixMass Pseq n).avg
    fun x : NonemptyTensorPowerType Ω n =>
      f x *
        FiniteOrthonormalEnsemble.tensorPrefixBasis Pseq
          (sequenceEnsemble Eseq) n a x

/-- Tensor-prefix reconstruction for a coordinate-varying complete basis. -/
def tensorPrefixReconstruct
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ) :
    NonemptyTensorPowerType Ω n → ℝ :=
  FiniteOrthonormalEnsemble.tensorPrefixLinearEval Pseq
    (sequenceEnsemble Eseq) n (tensorPrefixCoeff Eseq n f)

theorem tensorPrefixCoeff_succ_eq_headCoeff
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (a : NonemptyTensorPowerType (Fin (m + 1)) (n + 1)) :
    tensorPrefixCoeff Eseq (n + 1) f a =
      (Pseq 0).avg (fun x0 : Ω =>
        tensorPrefixCoeff (fun i : ℕ => Eseq (i + 1)) n
          (fun xtail : NonemptyTensorPowerType Ω n => f (x0, xtail)) a.2 *
        (Eseq 0).ensemble.basis a.1 x0) := by
  let Ptail : ℕ → FiniteProbabilityMass Ω := fun i : ℕ => Pseq (i + 1)
  let Etail : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Ptail i) m :=
    fun i : ℕ => Eseq (i + 1)
  let tailMass := FiniteProbabilityMass.tensorPrefixMass Ptail n
  change
    ((Pseq 0).prod tailMass).avg
        (fun x : Ω × NonemptyTensorPowerType Ω n =>
          f (x.1, x.2) *
            ((Eseq 0).ensemble.basis a.1 x.1 *
              FiniteOrthonormalEnsemble.tensorPrefixBasis Ptail
                (sequenceEnsemble Etail) n a.2 x.2))
      =
    (Pseq 0).avg (fun x0 : Ω =>
      tensorPrefixCoeff Etail n
          (fun xtail : NonemptyTensorPowerType Ω n => f (x0, xtail)) a.2 *
        (Eseq 0).ensemble.basis a.1 x0)
  rw [FiniteProbabilityMass.prod_avg (Pseq 0) tailMass
    (fun x0 xtail =>
      f (x0, xtail) *
        ((Eseq 0).ensemble.basis a.1 x0 *
          FiniteOrthonormalEnsemble.tensorPrefixBasis Ptail
            (sequenceEnsemble Etail) n a.2 xtail))]
  refine congrArg (FiniteProbabilityMass.avg (Pseq 0)) ?_
  funext x0
  calc
    tailMass.avg (fun xtail : NonemptyTensorPowerType Ω n =>
        f (x0, xtail) *
          ((Eseq 0).ensemble.basis a.1 x0 *
            FiniteOrthonormalEnsemble.tensorPrefixBasis Ptail
              (sequenceEnsemble Etail) n a.2 xtail))
        =
      tailMass.avg (fun xtail : NonemptyTensorPowerType Ω n =>
        (Eseq 0).ensemble.basis a.1 x0 *
          (f (x0, xtail) *
            FiniteOrthonormalEnsemble.tensorPrefixBasis Ptail
              (sequenceEnsemble Etail) n a.2 xtail)) := by
        refine congrArg (FiniteProbabilityMass.avg tailMass) ?_
        funext xtail
        ring
    _ =
      (Eseq 0).ensemble.basis a.1 x0 *
        tailMass.avg
          (fun xtail : NonemptyTensorPowerType Ω n =>
            f (x0, xtail) *
              FiniteOrthonormalEnsemble.tensorPrefixBasis Ptail
                (sequenceEnsemble Etail) n a.2 xtail) := by
        rw [FiniteProbabilityMass.avg_const_mul_left]
    _ =
      tensorPrefixCoeff Etail n
          (fun xtail : NonemptyTensorPowerType Ω n => f (x0, xtail)) a.2 *
        (Eseq 0).ensemble.basis a.1 x0 := by
        simp [tensorPrefixCoeff, Etail, tailMass]
        ring

/--
Coordinate-varying tensor-prefix completeness for a sequence of complete
finite one-coordinate bases.
-/
theorem tensorPrefixReconstruct_eq
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m) :
    ∀ (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ),
      tensorPrefixReconstruct Eseq n f = f
  | 0, f => by
      funext x
      change
        (Eseq 0).ensemble.linearEval
            (fun a : Fin (m + 1) =>
              (Pseq 0).avg (fun ω : Ω => f ω * (Eseq 0).ensemble.basis a ω))
            x
          =
        f x
      exact congrFun ((Eseq 0).complete f) x
  | n + 1, f => by
      funext x
      let Ptail : ℕ → FiniteProbabilityMass Ω := fun i : ℕ => Pseq (i + 1)
      let Etail : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Ptail i) m :=
        fun i : ℕ => Eseq (i + 1)
      let tailCoeff : Ω → NonemptyTensorPowerType (Fin (m + 1)) n → ℝ :=
        fun x0 atail =>
          tensorPrefixCoeff Etail n
            (fun xtail : NonemptyTensorPowerType Ω n => f (x0, xtail)) atail
      have hhead :
          ∀ atail : NonemptyTensorPowerType (Fin (m + 1)) n,
            (Eseq 0).ensemble.linearEval
                (fun a0 : Fin (m + 1) =>
                  (Pseq 0).avg (fun x0 : Ω =>
                    tailCoeff x0 atail * (Eseq 0).ensemble.basis a0 x0))
                x.1 =
              tailCoeff x.1 atail := by
        intro atail
        exact congrFun
          ((Eseq 0).complete (fun x0 : Ω => tailCoeff x0 atail)) x.1
      have htail :=
        congrFun
          (tensorPrefixReconstruct_eq Etail n
            (fun xtail : NonemptyTensorPowerType Ω n => f (x.1, xtail))) x.2
      calc
        tensorPrefixReconstruct Eseq (n + 1) f x
            =
          ∑ atail : NonemptyTensorPowerType (Fin (m + 1)) n,
            (Eseq 0).ensemble.linearEval
                (fun a0 : Fin (m + 1) =>
                  (Pseq 0).avg (fun x0 : Ω =>
                    tailCoeff x0 atail * (Eseq 0).ensemble.basis a0 x0))
                x.1 *
              FiniteOrthonormalEnsemble.tensorPrefixBasis Ptail
                (sequenceEnsemble Etail) n atail x.2 := by
            unfold tensorPrefixReconstruct tensorPrefixCoeff
            change
              (∑ a : Fin (m + 1) × NonemptyTensorPowerType (Fin (m + 1)) n,
                tensorPrefixCoeff Eseq (n + 1) f a *
                  ((Eseq 0).ensemble.basis a.1 x.1 *
                    FiniteOrthonormalEnsemble.tensorPrefixBasis Ptail
                      (sequenceEnsemble Etail) n a.2 x.2))
              =
              ∑ atail : NonemptyTensorPowerType (Fin (m + 1)) n,
                (Eseq 0).ensemble.linearEval
                    (fun a0 : Fin (m + 1) =>
                      (Pseq 0).avg (fun x0 : Ω =>
                        tailCoeff x0 atail * (Eseq 0).ensemble.basis a0 x0))
                    x.1 *
                  FiniteOrthonormalEnsemble.tensorPrefixBasis Ptail
                    (sequenceEnsemble Etail) n atail x.2
            rw [Fintype.sum_prod_type]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl ?_
            intro atail _hatail
            calc
              (∑ a0 : Fin (m + 1),
                  tensorPrefixCoeff Eseq (n + 1) f (a0, atail) *
                    ((Eseq 0).ensemble.basis a0 x.1 *
                      FiniteOrthonormalEnsemble.tensorPrefixBasis Ptail
                        (sequenceEnsemble Etail) n atail x.2))
                  =
                ∑ a0 : Fin (m + 1),
                  ((Pseq 0).avg (fun x0 : Ω =>
                    tailCoeff x0 atail * (Eseq 0).ensemble.basis a0 x0) *
                    (Eseq 0).ensemble.basis a0 x.1) *
                    FiniteOrthonormalEnsemble.tensorPrefixBasis Ptail
                      (sequenceEnsemble Etail) n atail x.2 := by
                  refine Finset.sum_congr rfl ?_
                  intro a0 _ha0
                  rw [tensorPrefixCoeff_succ_eq_headCoeff Eseq n f (a0, atail)]
                  simp [tailCoeff, Etail]
                  ring
              _ =
                (∑ a0 : Fin (m + 1),
                  (Pseq 0).avg (fun x0 : Ω =>
                    tailCoeff x0 atail * (Eseq 0).ensemble.basis a0 x0) *
                    (Eseq 0).ensemble.basis a0 x.1) *
                  FiniteOrthonormalEnsemble.tensorPrefixBasis Ptail
                    (sequenceEnsemble Etail) n atail x.2 := by
                  rw [Finset.sum_mul]
              _ =
                (Eseq 0).ensemble.linearEval
                    (fun a0 : Fin (m + 1) =>
                      (Pseq 0).avg (fun x0 : Ω =>
                        tailCoeff x0 atail * (Eseq 0).ensemble.basis a0 x0))
                    x.1 *
                  FiniteOrthonormalEnsemble.tensorPrefixBasis Ptail
                    (sequenceEnsemble Etail) n atail x.2 := by
                  rfl
        _ =
          ∑ atail : NonemptyTensorPowerType (Fin (m + 1)) n,
            tailCoeff x.1 atail *
              FiniteOrthonormalEnsemble.tensorPrefixBasis Ptail
                (sequenceEnsemble Etail) n atail x.2 := by
            refine Finset.sum_congr rfl ?_
            intro atail _hatail
            rw [hhead atail]
        _ = f x := by
            change
              FiniteOrthonormalEnsemble.tensorPrefixLinearEval Ptail
                  (sequenceEnsemble Etail) n
                  (tensorPrefixCoeff Etail n
                    (fun xtail : NonemptyTensorPowerType Ω n => f (x.1, xtail))) x.2
                =
              f x
            exact htail

@[simp]
theorem tensorPrefixReconstruct_apply
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ)
    (x : NonemptyTensorPowerType Ω n) :
    tensorPrefixReconstruct Eseq n f x = f x := by
  exact congrFun (tensorPrefixReconstruct_eq Eseq n f) x

/-- Prefix coefficient model of an arbitrary function in a complete prefix basis. -/
def prefixCoefficientModel
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ) :
    MultilinearCoefficientModel (n + 1) m where
  coeff σ :=
    tensorPrefixCoeff Eseq n f
      ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n).symm σ)

theorem prefixCoefficientModel_tensorCoeff
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ)
    (a : NonemptyTensorPowerType (Fin (m + 1)) n) :
    (prefixCoefficientModel Eseq n f).tensorCoeff a =
      tensorPrefixCoeff Eseq n f a := by
  unfold prefixCoefficientModel MultilinearCoefficientModel.tensorCoeff
  simp

/--
The prefix coefficient model of a function evaluates back to the original
function under the same coordinate-varying complete basis.
-/
theorem tensorPrefixEval_prefixCoefficientModel
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ) :
    (prefixCoefficientModel Eseq n f).tensorPrefixEval Pseq (sequenceEnsemble Eseq) = f := by
  funext x
  unfold MultilinearCoefficientModel.tensorPrefixEval
  have hcoeff :
      (fun a : NonemptyTensorPowerType (Fin (m + 1)) n =>
          (prefixCoefficientModel Eseq n f).tensorCoeff a)
        =
      tensorPrefixCoeff Eseq n f := by
    funext a
    exact prefixCoefficientModel_tensorCoeff Eseq n f a
  change
    FiniteOrthonormalEnsemble.tensorPrefixLinearEval Pseq (sequenceEnsemble Eseq) n
        (fun a : NonemptyTensorPowerType (Fin (m + 1)) n =>
          (prefixCoefficientModel Eseq n f).tensorCoeff a) x
      = f x
  rw [hcoeff]
  exact tensorPrefixReconstruct_apply Eseq n f x

/-- Vector-valued prefix coefficient model of an arbitrary function. -/
def vectorPrefixCoefficientModel
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) {k : ℕ} (F : NonemptyTensorPowerType Ω n → Fin k → ℝ) :
    VectorMultilinearCoefficientModel (n + 1) m k where
  coord j := prefixCoefficientModel Eseq n (fun x => F x j)

/--
Coordinatewise evaluation of the vector prefix coefficient model returns the
original vector-valued function.
-/
theorem vectorPrefixEval_vectorPrefixCoefficientModel
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) {k : ℕ} (F : NonemptyTensorPowerType Ω n → Fin k → ℝ) :
    (fun x : NonemptyTensorPowerType Ω n => fun j : Fin k =>
        ((vectorPrefixCoefficientModel Eseq n F).coord j).tensorPrefixEval
          Pseq (sequenceEnsemble Eseq) x)
      =
    F := by
  funext x j
  exact congrFun
    (tensorPrefixEval_prefixCoefficientModel Eseq n (fun x => F x j)) x

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
