import Invariance.FKMW.PolySplit.L2CubeBridgeHalf
import Invariance.FKMW.PolySplit.ThirdMomentBridge
import Slice.Harmonic.Gaussian.Measure
import Invariance.FKMW.CubeGaussian.Moments.HigherHalf
import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer

/-!
# Stage second moments of `polySplitB` and `harmonicBoolDeriv` at `p = 1/2`

At `p = 1/2` the standardized bits are `±1`, so evaluating the scaled harmonic extension of `f`
(coefficient of `x_S` multiplied by `√(1/4)^|S|`) on them recovers `harmonicExtensionBool f`, and
its `k`-th derivative polynomial evaluates to `1/2` times the Boolean discrete derivative
`harmonicBoolDeriv f k`. Consequently the second moment of `polySplitB` at every stage `s` (the
hybrid vector `replaceOn X Y s`, Gaussian on `s`, standardized bits elsewhere) is
`(1/4) · cubeL2Sq (harmonicBoolDeriv f k)`
(`integral_polySplitB_abs_pow_two_replaceOn_half_eq_quarter_cubeL2_harmonicBoolDeriv`).
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian
open Boolean Slice

variable {n r : ℕ}

/-- `stdBool` at `p = 1/2` sends `true` to `1`. -/
lemma stdBool_half_true : stdBool (1 / 2 : ℝ) true = 1 := by
  norm_num [stdBool]

/-- `stdBool` at `p = 1/2` sends `false` to `-1`. -/
lemma stdBool_half_false : stdBool (1 / 2 : ℝ) false = -1 := by
  norm_num [stdBool]

/-- At `p = 1/2`, the derivative polynomial `discreteDerivativePoly q i` evaluated on standardized
bits is `1/2` times the Boolean discrete derivative in coordinate `i` of `evalOnStdBoolHalf q`. -/
lemma evalOnStdBoolHalf_discreteDerivativePoly_eq_half_discreteDerivativeBool
    (q : MultilinearPoly n) (i : Fin n) :
    evalOnStdBoolHalf (n := n) (discreteDerivativePoly q i)
      =
    fun x : Fin n → Bool =>
      (1 / 2 : ℝ) * discreteDerivativeBool (evalOnStdBoolHalf (n := n) q) i x := by
  funext x
  let z : Fin n → ℝ := fun j => stdBool (1 / 2 : ℝ) (x j)
  have hz1 : Function.update z i 1 = fun j => stdBool (1 / 2 : ℝ) ((Function.update x i true) j) := by
    funext j
    have htrue : stdBool (2⁻¹ : ℝ) true = 1 := by
      simpa [one_div] using stdBool_half_true
    by_cases h : j = i
    · subst h
      simp [z, htrue]
    · simp [z, h]
  have hzneg1 :
      Function.update z i (-1) = fun j => stdBool (1 / 2 : ℝ) ((Function.update x i false) j) := by
    funext j
    have hfalse : stdBool (2⁻¹ : ℝ) false = -1 := by
      simpa [one_div] using stdBool_half_false
    by_cases h : j = i
    · subst h
      simp [z, hfalse]
    · simp [z, h]
  have h0 :
      (discreteDerivativePoly q i).eval z =
        q.eval (Function.update z i 1) - q.eval (Function.update z i 0) := by
    simpa [z] using (discreteDerivativePoly_eval (p := q) (i := i) (x := z))
  have hneg : q.eval (Function.update z i (-1)) =
      (1 - (-1 : ℝ)) * q.eval (Function.update z i 0) +
        (-1 : ℝ) * q.eval (Function.update z i 1) := by
    simpa using (Slice.MultilinearPoly.eval_update (p := q) (x := z) (i := i) (-1 : ℝ))
  have hlin :
      q.eval (Function.update z i 1) - q.eval (Function.update z i 0)
        =
      (1 / 2 : ℝ) * (q.eval (Function.update z i 1) - q.eval (Function.update z i (-1))) := by
    linarith [hneg]
  calc
    evalOnStdBoolHalf (n := n) (discreteDerivativePoly q i) x
        = (discreteDerivativePoly q i).eval z := by rfl
    _ = q.eval (Function.update z i 1) - q.eval (Function.update z i 0) := h0
    _ = (1 / 2 : ℝ) * (q.eval (Function.update z i 1) - q.eval (Function.update z i (-1))) := hlin
    _ = (1 / 2 : ℝ) * discreteDerivativeBool (evalOnStdBoolHalf (n := n) q) i x := by
      simp [discreteDerivativeBool, evalOnStdBoolHalf, hz1, hzneg1]

/-- At `p = 1/2`, the harmonic extension of `f` with coefficients scaled by `√(p(1-p))^|S|`,
evaluated on standardized bits, is `harmonicExtensionBool f`. -/
lemma evalOnStdBoolHalf_scaled_harmonicExtension_eq_harmonicExtensionBool
    (f : Slice n r → ℝ) :
    evalOnStdBoolHalf (n := n)
      (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
        (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)))
      =
    harmonicExtensionBool (n := n) (r := r) f := by
  funext x
  let σ : ℝ := Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)))
  have hf_multi : IsMultilinearFn (harmonicExtension (n := n) (r := r) f) :=
    (harmonicExtension_spec f).multilinear
  have hq :
      (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)).eval
          (fun i => σ * stdBool (1 / 2 : ℝ) (x i))
        =
      harmonicExtension (n := n) (r := r) f (fun i => σ * stdBool (1 / 2 : ℝ) (x i)) := by
    simpa using
      (toMultilinearPoly_eval_eq_of_multilinear (n := n)
        (F := fun y : Fin n → ℝ => harmonicExtension (n := n) (r := r) f y) hf_multi
        (x := fun i => σ * stdBool (1 / 2 : ℝ) (x i)))
  have hscale :
      (MultilinearPoly.scaleByCard σ
          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval
            (fun i => stdBool (1 / 2 : ℝ) (x i))
        =
      (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)).eval
        (fun i => σ * stdBool (1 / 2 : ℝ) (x i)) := by
    simpa using (MultilinearPoly.eval_scaleByCard (n := n) (c := σ)
      (p := toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))
      (x := fun i => stdBool (1 / 2 : ℝ) (x i)))
  have hσstd :
      (fun i => σ * stdBool (1 / 2 : ℝ) (x i))
        =
      (fun i => (if x i then (1 : ℝ) else 0) - (1 / 2 : ℝ)) := by
    funext i
    have hσ : σ ≠ 0 := by
      have hσpos : 0 < σ := by
        have : 0 < (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) := by norm_num
        simpa [σ] using (Real.sqrt_pos.2 this)
      exact ne_of_gt hσpos
    have :
        σ * (((if x i then (1 : ℝ) else 0) - (1 / 2 : ℝ)) / σ) =
          ((if x i then (1 : ℝ) else 0) - (1 / 2 : ℝ)) := by
      simp [div_eq_mul_inv, hσ, mul_left_comm, mul_comm]
    simpa [stdBool, σ] using this
  have hshift :=
    MultilinearPoly.harmonicExtension_shift_invariant (f := f)
      (x := fun i => (if x i then (1 : ℝ) else 0) - (1 / 2 : ℝ)) (c := (1 / 2 : ℝ))
  have hhe :
      harmonicExtension (n := n) (r := r) f
        (fun i => (if x i then (1 : ℝ) else 0) - (1 / 2 : ℝ))
        =
      harmonicExtensionBool (n := n) (r := r) f x := by
    have hshift' :
        harmonicExtension (n := n) (r := r) f
          (fun i => (if x i then (1 : ℝ) else 0) - (1 / 2 : ℝ))
          =
        harmonicExtension (n := n) (r := r) f
          (fun i => ((if x i then (1 : ℝ) else 0) - (1 / 2 : ℝ)) + (1 / 2 : ℝ)) := by
      simpa [add_comm, add_left_comm, add_assoc] using hshift.symm
    have hbit :
        (fun i => ((if x i then (1 : ℝ) else 0) - (1 / 2 : ℝ)) + (1 / 2 : ℝ))
          =
        (fun i => if x i then (1 : ℝ) else 0) := by
      funext i
      by_cases hxi : x i <;> simp [hxi, sub_eq_add_neg, add_left_comm, add_comm]
    -- `simp [boolToReal]` rewrites only applied occurrences, so state the η-expanded form.
    have hbtr : boolToReal x = fun i => if x i then (1 : ℝ) else 0 := rfl
    simpa [harmonicExtensionBool, hbtr, hbit] using hshift'
  calc
    evalOnStdBoolHalf (n := n)
      (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
        (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) x
        =
      (MultilinearPoly.scaleByCard σ
          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval
        (fun i => stdBool (1 / 2 : ℝ) (x i)) := by
          rfl
    _ =
      (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)).eval
        (fun i => σ * stdBool (1 / 2 : ℝ) (x i)) := hscale
    _ = harmonicExtension (n := n) (r := r) f (fun i => σ * stdBool (1 / 2 : ℝ) (x i)) := hq
    _ = harmonicExtension (n := n) (r := r) f
        (fun i => (if x i then (1 : ℝ) else 0) - (1 / 2 : ℝ)) := by
          simpa [one_div] using congrArg (harmonicExtension (n := n) (r := r) f) hσstd
    _ = harmonicExtensionBool (n := n) (r := r) f x := hhe

/-- At `p = 1/2`, the `k`-th derivative polynomial of the scaled harmonic extension, evaluated on
standardized bits, is `(1/2) · harmonicBoolDeriv f k`. -/
lemma evalOnStdBoolHalf_discreteDerivative_scaled_harmonicExtension_eq_half_harmonicBoolDeriv
    (f : Slice n r → ℝ) (k : Fin n) :
    evalOnStdBoolHalf (n := n)
      (discreteDerivativePoly
        (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k)
      =
    fun x : Fin n → Bool =>
      (1 / 2 : ℝ) * harmonicBoolDeriv (n := n) (r := r) f k x := by
  have hfactor :=
    evalOnStdBoolHalf_discreteDerivativePoly_eq_half_discreteDerivativeBool
      (n := n)
      (q := MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
        (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)))
      (i := k)
  have hbase :
      evalOnStdBoolHalf (n := n)
        (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)))
        =
      harmonicExtensionBool (n := n) (r := r) f :=
    evalOnStdBoolHalf_scaled_harmonicExtension_eq_harmonicExtensionBool
      (n := n) (r := r) (f := f)
  have hbase' :
      evalOnStdBoolHalf (n := n)
        (MultilinearPoly.scaleByCard (Real.sqrt ((2⁻¹ : ℝ) * (1 - (2⁻¹ : ℝ))))
          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)))
        =
      harmonicExtensionBool (n := n) (r := r) f := by
    simpa [one_div] using hbase
  calc
    evalOnStdBoolHalf (n := n)
      (discreteDerivativePoly
        (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k)
        =
      (fun x : Fin n → Bool =>
        (1 / 2 : ℝ) * discreteDerivativeBool
          (evalOnStdBoolHalf (n := n)
            (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)))) k x) := hfactor
    _ =
      (fun x : Fin n → Bool =>
        (1 / 2 : ℝ) * discreteDerivativeBool (harmonicExtensionBool (n := n) (r := r) f) k x) := by
          funext x
          have htrue :
              evalOnStdBoolHalf (n := n)
                (MultilinearPoly.scaleByCard ((Real.sqrt (2 : ℝ))⁻¹ * Real.sqrt (1 - (2⁻¹ : ℝ)))
                  (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)))
                (Function.update x k true)
                =
              harmonicExtensionBool (n := n) (r := r) f (Function.update x k true) := by
            simpa [one_div] using congrFun hbase (Function.update x k true)
          have hfalse :
              evalOnStdBoolHalf (n := n)
                (MultilinearPoly.scaleByCard ((Real.sqrt (2 : ℝ))⁻¹ * Real.sqrt (1 - (2⁻¹ : ℝ)))
                  (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)))
                (Function.update x k false)
                =
              harmonicExtensionBool (n := n) (r := r) f (Function.update x k false) := by
            simpa [one_div] using congrFun hbase (Function.update x k false)
          simp [discreteDerivativeBool, htrue, hfalse]
    _ = fun x : Fin n → Bool =>
      (1 / 2 : ℝ) * harmonicBoolDeriv (n := n) (r := r) f k x := by
        rfl

/-- At `p = 1/2`, `cubeL2Sq` of the `k`-th derivative polynomial of the scaled harmonic extension,
evaluated on standardized bits, is `(1/4) · cubeL2Sq (harmonicBoolDeriv f k)`. -/
lemma cubeL2Sq_evalOnStdBoolHalf_discreteDerivative_scaled_harmonicExtension_eq_quarter_harmonicBoolDeriv
    (f : Slice n r → ℝ) (k : Fin n) :
    cubeL2Sq n (1 / 2 : ℝ)
      (evalOnStdBoolHalf (n := n)
        (discreteDerivativePoly
          (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
            (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k))
      =
    (1 / 4 : ℝ) *
      cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k) := by
  unfold cubeL2Sq
  have hfun :
      evalOnStdBoolHalf (n := n)
        (discreteDerivativePoly
          (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
            (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k)
        =
      (fun x : Fin n → Bool =>
        (1 / 2 : ℝ) * harmonicBoolDeriv (n := n) (r := r) f k x) :=
    evalOnStdBoolHalf_discreteDerivative_scaled_harmonicExtension_eq_half_harmonicBoolDeriv
      (n := n) (r := r) (f := f) (k := k)
  rw [hfun]
  calc
    ∑ x : Fin n → Bool,
        (((1 / 2 : ℝ) * harmonicBoolDeriv (n := n) (r := r) f k x) ^ (2 : ℕ))
          * MultilinearPoly.cubeWeight n (1 / 2 : ℝ) x
      =
    ∑ x : Fin n → Bool,
        ((1 / 4 : ℝ) * ((harmonicBoolDeriv (n := n) (r := r) f k x) ^ (2 : ℕ)))
          * MultilinearPoly.cubeWeight n (1 / 2 : ℝ) x := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          ring
    _ =
    (1 / 4 : ℝ) *
      ∑ x : Fin n → Bool,
        ((harmonicBoolDeriv (n := n) (r := r) f k x) ^ (2 : ℕ))
          * MultilinearPoly.cubeWeight n (1 / 2 : ℝ) x := by
            simp [Finset.mul_sum, mul_assoc]

/-- At `p = 1/2`, for every stage `s`, the second moment of the `polySplitB` term of the scaled
harmonic extension is
`∫ |polySplitB … k (replaceOn X Y s)|² = (1/4) · cubeL2Sq (harmonicBoolDeriv f k)`. -/
lemma integral_polySplitB_abs_pow_two_replaceOn_half_eq_quarter_cubeL2_harmonicBoolDeriv
    (f : Slice n r → ℝ) (k : Fin n) (s : Finset (Fin n)) :
    (∫ ω : Ω n,
      |Lindeberg.polySplitB
        (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
        (fun i => LindebergTelescope.replaceOn
          (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (2 : ℕ)
      ∂(μΩ (n := n) (1 / 2 : ℝ)))
      =
    (1 / 4 : ℝ) *
      cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k) := by
  let q : MultilinearPoly n :=
    discreteDerivativePoly
      (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
        (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
  have hpoly :
      (fun ω : Ω n =>
        Lindeberg.polySplitB
          (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
            (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω))
        =
      (fun ω : Ω n =>
        q.eval (fun i => LindebergTelescope.replaceOn
          (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) := by
    funext ω
    simpa [q] using
      (Lindeberg.polySplitB_eq_discreteDerivativePoly_eval
        (p := MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)))
        (k := k)
        (x := fun i => LindebergTelescope.replaceOn
          (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω))
  have hstage :
      (∫ ω : Ω n,
        |Lindeberg.polySplitB
          (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
            (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (2 : ℕ)
        ∂(μΩ (n := n) (1 / 2 : ℝ)))
        =
      cubeL2Sq n (1 / 2 : ℝ) (evalOnStdBoolHalf (n := n) q) := by
    have hq :=
      (integral_eval_abs_pow_two_replaceOn_half_eq_cubeL2Sq_evalOnStdBoolHalf
        (n := n) (q := q) (s := s))
    have hLHS :
        (∫ ω : Ω n,
          |Lindeberg.polySplitB
            (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
            (fun i => LindebergTelescope.replaceOn
              (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (2 : ℕ)
          ∂(μΩ (n := n) (1 / 2 : ℝ)))
          =
        (∫ ω : Ω n,
          |q.eval (fun i => LindebergTelescope.replaceOn
            (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (2 : ℕ)
          ∂(μΩ (n := n) (1 / 2 : ℝ))) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with ω
      simpa [hpoly] using congrArg (fun t => |t| ^ (2 : ℕ)) (congrFun hpoly ω)
    rw [hLHS]
    exact hq
  calc
    (∫ ω : Ω n,
      |Lindeberg.polySplitB
        (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
        (fun i => LindebergTelescope.replaceOn
          (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (2 : ℕ)
      ∂(μΩ (n := n) (1 / 2 : ℝ)))
      =
    cubeL2Sq n (1 / 2 : ℝ) (evalOnStdBoolHalf (n := n) q) := hstage
    _ =
    (1 / 4 : ℝ) *
      cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k) := by
      simpa [q] using
        (cubeL2Sq_evalOnStdBoolHalf_discreteDerivative_scaled_harmonicExtension_eq_quarter_harmonicBoolDeriv
          (n := n) (r := r) (f := f) (k := k))

end CubeGaussian

end

end Invariance.FKMW
