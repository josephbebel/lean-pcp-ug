import Invariance.Mossel.Ensemble.Complete
import Invariance.Mossel.TensorPrefix.Permutation

/-!
# Expansions of product functions

For a product function `x ↦ ∏ᵢ φᵢ(xᵢ)` on a finite product space with complete orthonormal
bases, the coefficient of a multi-index `a` is the product of the one-coordinate coefficients
`E[φᵢ · basis aᵢ]` (`tensorPrefixCoeff_productFunction`). Consequently `E[f · ∏ᵢ φᵢ]` is a
coefficient sum of `f`, and if some `φᵢ` has mean zero only multi-indices that are nonconstant
at `i` contribute.
-/

namespace Invariance.Mossel


open Mossel.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

universe u

@[simp]
theorem nonemptyTensorPowerFinEquiv_zero_apply
    {X : Type u} (x : NonemptyTensorPowerType X 0) :
    nonemptyTensorPowerFinEquiv X 0 x 0 = x := by
  rfl

@[simp]
theorem nonemptyTensorPowerFinEquiv_succ_zero
    {X : Type u} {n : ℕ} (x : NonemptyTensorPowerType X (n + 1)) :
    nonemptyTensorPowerFinEquiv X (n + 1) x 0 = x.1 := by
  rcases x with ⟨x0, xtail⟩
  rfl

@[simp]
theorem nonemptyTensorPowerFinEquiv_succ_succ
    {X : Type u} {n : ℕ} (x : NonemptyTensorPowerType X (n + 1))
    (i : Fin (n + 1)) :
    nonemptyTensorPowerFinEquiv X (n + 1) x i.succ =
      nonemptyTensorPowerFinEquiv X n x.2 i := by
  rcases x with ⟨x0, xtail⟩
  rfl

end FiniteProbabilityMass

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {m : ℕ}

/-- The product function `x ↦ ∏ᵢ φ i xᵢ` on `Ω^{n+1}`. -/
def tensorPrefixProductFunction {n : ℕ}
    (φ : (i : Fin (n + 1)) → Ω → ℝ) :
    NonemptyTensorPowerType Ω n → ℝ :=
  fun x =>
    ∏ i : Fin (n + 1),
      φ i ((nonemptyTensorPowerFinEquiv Ω n x) i)

/--
The coefficient `E_{Pseq i}[φ i · (Eseq i).basis a]` of `φ i` on basis function `a` at
coordinate `i`.
-/
def tensorPrefixProductCoordCoeff
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    {n : ℕ} (φ : (i : Fin (n + 1)) → Ω → ℝ)
    (i : Fin (n + 1)) (a : Fin (m + 1)) : ℝ :=
  (Pseq i).avg fun ω : Ω => φ i ω * (Eseq i).ensemble.basis a ω

/-- The constant one-coordinate coefficient is the coordinate mean. -/
theorem tensorPrefixProductCoordCoeff_zero
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    {n : ℕ} (φ : (i : Fin (n + 1)) → Ω → ℝ)
    (i : Fin (n + 1)) :
    tensorPrefixProductCoordCoeff Eseq φ i 0 =
      (Pseq i).avg (φ i) := by
  unfold tensorPrefixProductCoordCoeff
  have hzero := congrFun (Eseq i).ensemble.basis_zero
  refine congrArg ((Pseq i).avg) ?_
  funext ω
  rw [hzero ω]
  ring

/-- A mean-zero coordinate test has zero constant coefficient. -/
theorem tensorPrefixProductCoordCoeff_zero_of_avg_eq_zero
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    {n : ℕ} (φ : (i : Fin (n + 1)) → Ω → ℝ)
    (i : Fin (n + 1)) (havg : (Pseq i).avg (φ i) = 0) :
    tensorPrefixProductCoordCoeff Eseq φ i 0 = 0 := by
  rw [tensorPrefixProductCoordCoeff_zero Eseq φ i, havg]

/--
The coefficient of the product function `∏ᵢ φ i` at multi-index `a` is
`∏ᵢ tensorPrefixProductCoordCoeff Eseq φ i aᵢ`.
-/
theorem tensorPrefixCoeff_productFunction
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m) :
    ∀ (n : ℕ) (φ : (i : Fin (n + 1)) → Ω → ℝ)
      (a : NonemptyTensorPowerType (Fin (m + 1)) n),
      tensorPrefixCoeff Eseq n (tensorPrefixProductFunction φ) a =
        ∏ i : Fin (n + 1),
          tensorPrefixProductCoordCoeff Eseq φ i
            ((nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a) i)
  | 0, φ, a => by
      rw [Fin.prod_univ_one]
      simp [tensorPrefixCoeff, tensorPrefixProductFunction,
        tensorPrefixProductCoordCoeff, FiniteOrthonormalEnsemble.tensorPrefixBasis,
        FiniteProbabilityMass.tensorPrefixMass, sequenceEnsemble]
      rfl
  | n + 1, φ, a => by
      let Ptail : ℕ → FiniteProbabilityMass Ω := fun i : ℕ => Pseq (i + 1)
      let Etail : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Ptail i) m :=
        fun i : ℕ => Eseq (i + 1)
      let φtail : (i : Fin (n + 1)) → Ω → ℝ :=
        fun i => φ i.succ
      let tailCoeffProd : ℝ :=
        ∏ i : Fin (n + 1),
          tensorPrefixProductCoordCoeff Etail φtail i
            ((nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a.2) i)
      have htail_fun :
          ∀ x0 : Ω,
            tensorPrefixCoeff Etail n
                (fun xtail : NonemptyTensorPowerType Ω n =>
                  tensorPrefixProductFunction φ (x0, xtail)) a.2
              =
            φ 0 x0 * tailCoeffProd := by
        intro x0
        have hfun :
            (fun xtail : NonemptyTensorPowerType Ω n =>
                tensorPrefixProductFunction φ (x0, xtail))
              =
            fun xtail : NonemptyTensorPowerType Ω n =>
              φ 0 x0 * tensorPrefixProductFunction φtail xtail := by
          funext xtail
          unfold tensorPrefixProductFunction
          rw [Fin.prod_univ_succ]
          rw [FiniteProbabilityMass.nonemptyTensorPowerFinEquiv_succ_zero
            ((x0, xtail) : NonemptyTensorPowerType Ω (n + 1))]
          apply congrArg (φ 0 x0 * ·)
          apply Finset.prod_congr rfl
          intro i _hi
          rw [FiniteProbabilityMass.nonemptyTensorPowerFinEquiv_succ_succ
            ((x0, xtail) : NonemptyTensorPowerType Ω (n + 1)) i]
        rw [hfun]
        unfold tensorPrefixCoeff
        change
          (FiniteProbabilityMass.tensorPrefixMass Ptail n).avg
              (fun x : NonemptyTensorPowerType Ω n =>
                (φ 0 x0 * tensorPrefixProductFunction φtail x) *
                  FiniteOrthonormalEnsemble.tensorPrefixBasis Ptail
                    (sequenceEnsemble Etail) n a.2 x)
            =
          φ 0 x0 * tailCoeffProd
        rw [show
            (fun x : NonemptyTensorPowerType Ω n =>
                (φ 0 x0 * tensorPrefixProductFunction φtail x) *
                  FiniteOrthonormalEnsemble.tensorPrefixBasis Ptail
                    (sequenceEnsemble Etail) n a.2 x)
              =
            fun x : NonemptyTensorPowerType Ω n =>
              φ 0 x0 *
                (tensorPrefixProductFunction φtail x *
                  FiniteOrthonormalEnsemble.tensorPrefixBasis Ptail
                    (sequenceEnsemble Etail) n a.2 x) by
            funext x
            ring]
        rw [FiniteProbabilityMass.avg_const_mul_left]
        have htailcoeff :=
          tensorPrefixCoeff_productFunction Etail n φtail a.2
        unfold tensorPrefixCoeff at htailcoeff
        rw [htailcoeff]
      rw [tensorPrefixCoeff_succ_eq_headCoeff Eseq n
        (tensorPrefixProductFunction φ) a]
      calc
        (Pseq 0).avg
            (fun x0 : Ω =>
              tensorPrefixCoeff Etail n
                  (fun xtail : NonemptyTensorPowerType Ω n =>
                    tensorPrefixProductFunction φ (x0, xtail)) a.2 *
                (Eseq 0).ensemble.basis a.1 x0)
            =
          (Pseq 0).avg
            (fun x0 : Ω =>
              (φ 0 x0 * tailCoeffProd) *
                (Eseq 0).ensemble.basis a.1 x0) := by
            refine congrArg ((Pseq 0).avg) ?_
            funext x0
            rw [htail_fun x0]
        _ =
          tailCoeffProd *
            tensorPrefixProductCoordCoeff Eseq φ 0 a.1 := by
            unfold tensorPrefixProductCoordCoeff
            rw [show
                (fun x0 : Ω =>
                    (φ 0 x0 * tailCoeffProd) *
                      (Eseq 0).ensemble.basis a.1 x0)
                  =
                fun x0 : Ω =>
                  tailCoeffProd *
                    (φ 0 x0 * (Eseq 0).ensemble.basis a.1 x0) by
                funext x0
                ring]
            rw [FiniteProbabilityMass.avg_const_mul_left]
            simp
        _ =
          ∏ i : Fin ((n + 1) + 1),
            tensorPrefixProductCoordCoeff Eseq φ i
              ((nonemptyTensorPowerFinEquiv (Fin (m + 1)) (n + 1) a) i) := by
            rw [Fin.prod_univ_succ]
            have htailprod :
                (∏ x : Fin (n + 1),
                    tensorPrefixProductCoordCoeff Eseq φ x.succ
                      ((nonemptyTensorPowerFinEquiv (Fin (m + 1)) (n + 1) a) x.succ))
                  = tailCoeffProd := by
              refine Finset.prod_congr rfl ?_
              intro i _hi
              simp only [tensorPrefixProductCoordCoeff, Etail, φtail,
                FiniteProbabilityMass.nonemptyTensorPowerFinEquiv_succ_succ]
              rfl
            rw [htailprod]
            change
              tailCoeffProd * tensorPrefixProductCoordCoeff Eseq φ 0 a.1 =
                tensorPrefixProductCoordCoeff Eseq φ 0 a.1 * tailCoeffProd
            ring

/--
In complete orthonormal bases, `E[f · ∏ᵢ φ i]` is the sum over multi-indices `a` of the
coefficient of `f` at `a` times `∏ᵢ tensorPrefixProductCoordCoeff Eseq φ i aᵢ`.
-/
theorem tensorPrefix_avg_mul_productFunction
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ)
    (φ : (i : Fin (n + 1)) → Ω → ℝ) :
    (FiniteProbabilityMass.tensorPrefixMass Pseq n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          f x * tensorPrefixProductFunction φ x)
      =
    ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
      tensorPrefixCoeff Eseq n f a *
        ∏ i : Fin (n + 1),
          tensorPrefixProductCoordCoeff Eseq φ i
            ((nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a) i) := by
  let Qf := prefixCoefficientModel Eseq n f
  let Qφ := prefixCoefficientModel Eseq n (tensorPrefixProductFunction φ)
  have hf_eval :
      Qf.tensorPrefixEval Pseq (sequenceEnsemble Eseq) = f := by
    simpa [Qf] using tensorPrefixEval_prefixCoefficientModel Eseq n f
  have hφ_eval :
      Qφ.tensorPrefixEval Pseq (sequenceEnsemble Eseq) =
        tensorPrefixProductFunction φ := by
    simpa [Qφ] using
      tensorPrefixEval_prefixCoefficientModel Eseq n
        (tensorPrefixProductFunction φ)
  calc
    (FiniteProbabilityMass.tensorPrefixMass Pseq n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          f x * tensorPrefixProductFunction φ x)
        =
      (FiniteProbabilityMass.tensorPrefixMass Pseq n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          Qf.tensorPrefixEval Pseq (sequenceEnsemble Eseq) x *
            Qφ.tensorPrefixEval Pseq (sequenceEnsemble Eseq) x) := by
        rw [hf_eval, hφ_eval]
    _ =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        Qf.tensorCoeff a * Qφ.tensorCoeff a := by
        exact
          FiniteOrthonormalEnsemble.avg_tensorPrefixLinearEval_mul_tensorPrefixLinearEval
            Pseq (sequenceEnsemble Eseq) n Qf.tensorCoeff Qφ.tensorCoeff
    _ =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        tensorPrefixCoeff Eseq n f a *
          ∏ i : Fin (n + 1),
            tensorPrefixProductCoordCoeff Eseq φ i
              ((nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a) i) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [prefixCoefficientModel_tensorCoeff]
        have hprod := tensorPrefixCoeff_productFunction Eseq n φ a
        rw [show Qφ.tensorCoeff a =
            tensorPrefixCoeff Eseq n (tensorPrefixProductFunction φ) a by
          exact prefixCoefficientModel_tensorCoeff Eseq n
            (tensorPrefixProductFunction φ) a]
        rw [hprod]

/--
If `φ i` has mean zero, the sum for `E[f · ∏ⱼ φ j]` in `tensorPrefix_avg_mul_productFunction` may
be restricted to multi-indices `a` with `a i ≠ 0`.
-/
theorem tensorPrefix_avg_mul_productFunction_eq_sum_filter_coord_ne_zero
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ)
    (φ : (i : Fin (n + 1)) → Ω → ℝ)
    (i : Fin (n + 1)) (havg : (Pseq i).avg (φ i) = 0) :
    (FiniteProbabilityMass.tensorPrefixMass Pseq n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          f x * tensorPrefixProductFunction φ x)
      =
    ∑ a ∈ Finset.univ.filter
        (fun a : NonemptyTensorPowerType (Fin (m + 1)) n =>
          (nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a) i ≠ 0),
      tensorPrefixCoeff Eseq n f a *
        ∏ k : Fin (n + 1),
          tensorPrefixProductCoordCoeff Eseq φ k
            ((nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a) k) := by
  rw [tensorPrefix_avg_mul_productFunction Eseq n f φ]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro a _ha
  by_cases hai :
      (nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a) i ≠ 0
  · simp [hai]
  · have hcoord_zero :
        (nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a) i = 0 :=
      not_not.mp hai
    have hcoeff_zero :
        tensorPrefixProductCoordCoeff Eseq φ i
            ((nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a) i)
          =
        0 := by
      rw [hcoord_zero]
      exact tensorPrefixProductCoordCoeff_zero_of_avg_eq_zero Eseq φ i havg
    have hprod_zero :
        (∏ k : Fin (n + 1),
          tensorPrefixProductCoordCoeff Eseq φ k
            ((nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a) k))
          =
        0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hcoeff_zero
    simp [hai, hprod_zero]

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
