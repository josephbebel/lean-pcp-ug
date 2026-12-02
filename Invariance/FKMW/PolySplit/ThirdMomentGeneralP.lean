import Invariance.FKMW.PolySplit.Fourth.BoundGeneralP
import Invariance.FKMW.PolySplit.CubeL2FromFourthCore
import Invariance.FKMW.PolySplit.ThirdMomentBridge
import Invariance.FKMW.CubeGaussian.Bridge
import Invariance.FKMW.CubeGaussian.IntegrabilityCore
import Slice.Harmonic.Polynomial.Uniqueness
open Finset

/-!
# Third moments of `polySplitB` along the Lindeberg hybrids, general `p`

In the Lindeberg replacement argument for the invariance principle on the slice
(Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*), the scaled harmonic
extension of `f : Slice n r → ℝ` is evaluated on a hybrid input
`LindebergTelescope.replaceOn (X n p) (Y n) s` (a *stage* in the Lean names), whose coordinates in
`s` are Gaussian and whose other coordinates are standardized `p`-biased bits. Writing the
polynomial as `A + x_k B` with `A`, `B` independent of `x_k`, `Lindeberg.polySplitB poly k` is
`B`. This file bounds its third absolute moment at every hybrid `s` with `k ∉ s`
(`polySplitBStageThirdMoment`) by
`√((replaceOnK p ^ 2) ^ d · cubeL2Sq(harmonicBoolDeriv f k) ^ 3)` when `f` has degree at most `d`
(`stage_cubeL2_bound_lowDegree`). The proof combines:
- the `2 → 4` hypercontractive inequality on the hybrid space (constant `(replaceOnK p ^ 2) ^ d`);
- the fact that the `L²` norm of a multilinear polynomial depends only on its coefficients, so it
  is the same at every hybrid;
- Cauchy–Schwarz: `(∫ |u|³)² ≤ (∫ |u|²)(∫ |u|⁴)`;
- the identification of the `L²` norm at `s = ∅` with `p(1-p) · cubeL2Sq(harmonicBoolDeriv f k)`,
  where `p(1-p) ≤ 1`.

The last two lemmas take the maximum over hybrids (`polySplitBThirdMomentSup`) and express the
bound through the cube influence of the Boolean harmonic extension. The case `p = 1/2` is
`Invariance.FKMW.PolySplit.ThirdMomentHalf`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian
open Boolean Slice

variable {n r : ℕ}

lemma MultilinearPoly.hasDegreeAtMost_scaleByCard {n : ℕ} (c : ℝ) (q : MultilinearPoly n) (d : ℕ)
    (hq : q.hasDegreeAtMost d) :
    (MultilinearPoly.scaleByCard c q).hasDegreeAtMost d := by
  intro S hS
  -- Same support as `q`: scaling only multiplies coefficients.
  have : d < S.card := hS
  have h0 : q.coeff S = 0 := hq S this
  simp [MultilinearPoly.scaleByCard, h0]

lemma stdBool_true_sub_false_eq_inv_sqrt_mul (p : ℝ) :
    stdBool p true - stdBool p false = (Real.sqrt (p * (1 - p)))⁻¹ := by
  -- `stdBool p true = (1 - p)/σ`, `stdBool p false = (-p)/σ`.
  simp [stdBool, div_eq_mul_inv, sub_eq_add_neg]
  ring

/-- The scaled harmonic extension, evaluated at the standardized bits `stdBool p (x i)`, equals the
Boolean harmonic extension `harmonicExtensionBool f x`. -/
lemma scaled_harmonicExtension_eval_stdBool_eq_harmonicExtensionBool
    (f : Slice n r → ℝ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (x : Fin n → Bool) :
    (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
        (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval
        (fun i => stdBool p (x i))
      =
    harmonicExtensionBool (n := n) (r := r) f x := by
  classical
  set σ : ℝ := Real.sqrt (p * (1 - p))
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hpq_pos : 0 < p * (1 - p) := mul_pos hp0 hp1_pos
  have hσ : σ ≠ 0 := by
    simpa [σ] using (Real.sqrt_ne_zero'.2 hpq_pos)
  have hf_multi : IsMultilinearFn (harmonicExtension (n := n) (r := r) f) :=
    (harmonicExtension_spec f).multilinear
  -- Pull `σ` inside the polynomial evaluation.
  have hscale :
      (MultilinearPoly.scaleByCard σ
          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval
            (fun i => stdBool p (x i)) =
        (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)).eval
          (fun i => σ * stdBool p (x i)) := by
    simpa using
      (MultilinearPoly.eval_scaleByCard (n := n) (c := σ)
        (p := toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))
        (x := fun i => stdBool p (x i)))
  have hσstd :
      (fun i => σ * stdBool p (x i)) = fun i => ((if x i then (1 : ℝ) else 0) - p) := by
    funext i
    simp [σ, stdBool, div_eq_mul_inv, hσ, mul_left_comm, mul_comm]
  have hq :
      (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)).eval
          (fun i => σ * stdBool p (x i)) =
        harmonicExtension (n := n) (r := r) f (fun i => σ * stdBool p (x i)) := by
    simpa using
      (toMultilinearPoly_eval_eq_of_multilinear (n := n) (F := harmonicExtension (n := n) (r := r) f)
        hf_multi (fun i => σ * stdBool p (x i)))
  -- Remove the mean shift using harmonicity: `F(y - p) = F(y)`.
  have hcenter :
      harmonicExtension (n := n) (r := r) f (fun i => ((if x i then (1 : ℝ) else 0) - p)) =
        harmonicExtension (n := n) (r := r) f (fun i => if x i then 1 else 0) := by
    have hshift :=
      MultilinearPoly.harmonicExtension_shift_invariant (f := f)
        (x := fun i => ((if x i then (1 : ℝ) else 0) - p)) (c := p)
    -- `hshift` gives `F(p + (y - p)) = F(y - p)`, i.e. `F(y) = F(y - p)`.
    have :
        harmonicExtension (n := n) (r := r) f (fun i => if x i then 1 else 0) =
          harmonicExtension (n := n) (r := r) f (fun i => ((if x i then (1 : ℝ) else 0) - p)) := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hshift
    simpa using this.symm
  calc
    (MultilinearPoly.scaleByCard σ
          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))).eval
        (fun i => stdBool p (x i))
        =
      (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)).eval
        (fun i => σ * stdBool p (x i)) := by
        simpa [σ] using hscale
    _ =
      harmonicExtension (n := n) (r := r) f (fun i => σ * stdBool p (x i)) := by
        simpa using hq
    _ =
      harmonicExtension (n := n) (r := r) f (fun i => (if x i then (1 : ℝ) else 0) - p) := by
        simp [hσstd]
    _ =
      harmonicExtension (n := n) (r := r) f (fun i => if x i then 1 else 0) := hcenter
    _ = harmonicExtensionBool (n := n) (r := r) f x := by
        rfl

/-- On standardized Boolean inputs, `polySplitB` at coordinate `k` equals `√(p(1-p))` times the
discrete derivative of the Boolean harmonic extension in direction `k`. -/
lemma polySplitB_stdBool_eq_sqrt_mul_discreteDerivativeBool_harmonicExtensionBool
    (f : Slice n r → ℝ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (k : Fin n) (x : Fin n → Bool) :
    Lindeberg.polySplitB
        (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
        (fun i => stdBool p (x i))
      =
    (Real.sqrt (p * (1 - p))) *
      discreteDerivativeBool (harmonicExtensionBool (n := n) (r := r) f) k x := by
  classical
  set σ : ℝ := Real.sqrt (p * (1 - p))
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hpq_pos : 0 < p * (1 - p) := mul_pos hp0 hp1_pos
  have hσ_ne : σ ≠ 0 := by
    simpa [σ] using (Real.sqrt_ne_zero'.2 hpq_pos)
  let poly : MultilinearPoly n :=
    MultilinearPoly.scaleByCard σ (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))
  let z : Fin n → ℝ := fun i => stdBool p (x i)
  have hA_true :
      Lindeberg.polySplitA poly k (Function.update z k (stdBool p true)) = Lindeberg.polySplitA poly k z := by
    refine Lindeberg.polySplitA_congr_of_eq_off (p := poly) (k := k) ?_
    intro i hik
    simp [z, Function.update, hik]
  have hA_false :
      Lindeberg.polySplitA poly k (Function.update z k (stdBool p false)) = Lindeberg.polySplitA poly k z := by
    refine Lindeberg.polySplitA_congr_of_eq_off (p := poly) (k := k) ?_
    intro i hik
    simp [z, Function.update, hik]
  have hB_true :
      Lindeberg.polySplitB poly k (Function.update z k (stdBool p true)) = Lindeberg.polySplitB poly k z := by
    refine Lindeberg.polySplitB_congr_of_eq_off (p := poly) (k := k) ?_
    intro i hik
    simp [z, Function.update, hik]
  have hB_false :
      Lindeberg.polySplitB poly k (Function.update z k (stdBool p false)) = Lindeberg.polySplitB poly k z := by
    refine Lindeberg.polySplitB_congr_of_eq_off (p := poly) (k := k) ?_
    intro i hik
    simp [z, Function.update, hik]
  have hsplit_true :
      poly.eval (Function.update z k (stdBool p true)) =
        Lindeberg.polySplitA poly k z + (stdBool p true) * Lindeberg.polySplitB poly k z := by
    have h := Lindeberg.polySplit_eval (p := poly) (k := k) (x := Function.update z k (stdBool p true))
    simpa [hA_true, hB_true, z, Function.update] using h
  have hsplit_false :
      poly.eval (Function.update z k (stdBool p false)) =
        Lindeberg.polySplitA poly k z + (stdBool p false) * Lindeberg.polySplitB poly k z := by
    have h := Lindeberg.polySplit_eval (p := poly) (k := k) (x := Function.update z k (stdBool p false))
    simpa [hA_false, hB_false, z, Function.update] using h
  have hdiff :
      poly.eval (Function.update z k (stdBool p true)) - poly.eval (Function.update z k (stdBool p false))
        =
      (stdBool p true - stdBool p false) * Lindeberg.polySplitB poly k z := by
    -- Subtract the two split forms.
    simp [hsplit_true, hsplit_false, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    ring_nf
  have hdiff_bool :
      poly.eval (Function.update z k (stdBool p true)) - poly.eval (Function.update z k (stdBool p false))
        =
      discreteDerivativeBool (harmonicExtensionBool (n := n) (r := r) f) k x := by
    -- Replace `poly.eval (stdBool ...)` by `harmonicExtensionBool`.
    have hz_true :
        Function.update z k (stdBool p true) = fun i => stdBool p ((Function.update x k true) i) := by
      funext i
      by_cases hik : i = k
      · subst hik; simp [z]
      · simp [z, Function.update, hik]
    have hz_false :
        Function.update z k (stdBool p false) = fun i => stdBool p ((Function.update x k false) i) := by
      funext i
      by_cases hik : i = k
      · subst hik; simp [z]
      · simp [z, Function.update, hik]
    have hEval_true :
        poly.eval (fun i => stdBool p ((Function.update x k true) i)) =
          harmonicExtensionBool (n := n) (r := r) f (Function.update x k true) := by
      simpa [poly, σ] using
        scaled_harmonicExtension_eval_stdBool_eq_harmonicExtensionBool
          (n := n) (r := r) (f := f) (p := p) hp0 hp1 (x := Function.update x k true)
    have hEval_false :
        poly.eval (fun i => stdBool p ((Function.update x k false) i)) =
          harmonicExtensionBool (n := n) (r := r) f (Function.update x k false) := by
      simpa [poly, σ] using
        scaled_harmonicExtension_eval_stdBool_eq_harmonicExtensionBool
          (n := n) (r := r) (f := f) (p := p) hp0 hp1 (x := Function.update x k false)
    -- `discreteDerivativeBool` is a difference of the two cube evaluations.
    rw [hz_true, hz_false]
    have hEval_true' :
        poly.eval (fun i => stdBool p (Function.update x k true i)) =
          harmonicExtensionBool (n := n) (r := r) f (Function.update x k true) := by
      simpa using hEval_true
    have hEval_false' :
        poly.eval (fun i => stdBool p (Function.update x k false i)) =
          harmonicExtensionBool (n := n) (r := r) f (Function.update x k false) := by
      simpa using hEval_false
    rw [hEval_true', hEval_false']
    -- `discreteDerivativeBool` was defined using the default `DecidableEq (Fin n)`,
    -- so after unfolding we rewrite those `Function.update`s to the local instance `inst✝`.
    unfold discreteDerivativeBool
    have hupd_true :
        (@Function.update (Fin n) (fun _ => Bool) (instDecidableEqFin n) x k true) =
          (@Function.update (Fin n) (fun _ => Bool) (inferInstance : DecidableEq (Fin n)) x k true) := by
      funext i
      by_cases hi : i = k <;> simp [Function.update, hi]
    have hupd_false :
        (@Function.update (Fin n) (fun _ => Bool) (instDecidableEqFin n) x k false) =
          (@Function.update (Fin n) (fun _ => Bool) (inferInstance : DecidableEq (Fin n)) x k false) := by
      funext i
      by_cases hi : i = k <;> simp [Function.update, hi]
    simp [hupd_true, hupd_false]
  have hstd_sub : stdBool p true - stdBool p false = σ⁻¹ := by
    simpa [σ] using stdBool_true_sub_false_eq_inv_sqrt_mul (p := p)
  -- Solve for `polySplitB`.
  have hσmul : σ * (σ⁻¹) = (1 : ℝ) := by
    simpa using (mul_inv_cancel₀ hσ_ne)
  have hsolve :
      Lindeberg.polySplitB poly k z =
        σ * discreteDerivativeBool (harmonicExtensionBool (n := n) (r := r) f) k x := by
    -- From `σ⁻¹ * B = d`, multiply by `σ`.
    have hlin : σ⁻¹ * Lindeberg.polySplitB poly k z =
        discreteDerivativeBool (harmonicExtensionBool (n := n) (r := r) f) k x := by
      -- rewrite `(stdTrue - stdFalse)` as `σ⁻¹`
      have : (stdBool p true - stdBool p false) * Lindeberg.polySplitB poly k z =
          discreteDerivativeBool (harmonicExtensionBool (n := n) (r := r) f) k x := by
        simpa [hdiff_bool] using (hdiff.symm)
      simpa [hstd_sub] using this
    -- `σ * (σ⁻¹ * B) = B`.
    have hleft :
        σ * (σ⁻¹ * Lindeberg.polySplitB poly k z) = Lindeberg.polySplitB poly k z := by
      calc
        σ * (σ⁻¹ * Lindeberg.polySplitB poly k z)
            = (σ * σ⁻¹) * Lindeberg.polySplitB poly k z := by
                simp [mul_assoc]
        _ = (1 : ℝ) * Lindeberg.polySplitB poly k z := by
                simp [hσmul]
        _ = Lindeberg.polySplitB poly k z := by simp
    calc
      Lindeberg.polySplitB poly k z
          = σ * (σ⁻¹ * Lindeberg.polySplitB poly k z) := by
              simp [hleft]
      _ = σ * discreteDerivativeBool (harmonicExtensionBool (n := n) (r := r) f) k x := by
              simp [hlin]
  simpa [poly, z, σ, harmonicBoolDeriv] using hsolve

/-- At every hybrid `s`, the second moment of `polySplitB` at coordinate `k` is at most
`cubeL2Sq(harmonicBoolDeriv f k)`: it equals `p(1-p)` times that quantity. -/
lemma stage_polySplitB_abs_pow_two_le_cubeL2Sq_harmonicBoolDeriv
    (f : Slice n r → ℝ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (k : Fin n) (s : Finset (Fin n)) :
    (∫ ω : Ω n,
      |Lindeberg.polySplitB
        (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
        (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (2 : ℕ)
      ∂(μΩ (n := n) p))
      ≤
    cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k) := by
  classical
  have : MeasureTheory.IsProbabilityMeasure (μΩ (n := n) p) :=
    μ_isProbabilityMeasure (n := n) (p := p) hp0.le hp1.le
  set σ : ℝ := Real.sqrt (p * (1 - p))
  let poly : MultilinearPoly n :=
    MultilinearPoly.scaleByCard σ (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))
  let q : MultilinearPoly n := discreteDerivativePoly poly k
  -- The `L²` norm at hybrid `s` depends only on the coefficients, hence not on `s`.
  have hI2s :
      (∫ ω : Ω n,
          (q.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)) ^ (2 : ℕ)
          ∂(μΩ (n := n) p))
        =
      ∑ S : Finset (Fin n), (q.coeff S) ^ (2 : ℕ) := by
    simpa using
      integral_eval_sq_replaceOn_eq_sum_coeff_sq (n := n) (p0 := p) hp0 hp1 q s
  have hI2empty :
      (∫ ω : Ω n,
          (q.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p) (Y n) ∅ i ω)) ^ (2 : ℕ)
          ∂(μΩ (n := n) p))
        =
      ∑ S : Finset (Fin n), (q.coeff S) ^ (2 : ℕ) := by
    simpa using
      integral_eval_sq_replaceOn_eq_sum_coeff_sq (n := n) (p0 := p) hp0 hp1 q ∅
  have hstage_eq_empty :
      (∫ ω : Ω n,
          (q.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)) ^ (2 : ℕ)
          ∂(μΩ (n := n) p))
        =
      (∫ ω : Ω n,
          (q.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p) (Y n) ∅ i ω)) ^ (2 : ℕ)
          ∂(μΩ (n := n) p)) := by
    -- Both sides equal the same coefficient sum.
    rw [hI2s, hI2empty]
  -- Rewrite `polySplitB` as `q.eval` and then reduce to the `s = ∅` case.
  have hpolySplitB :
      (fun ω : Ω n =>
          Lindeberg.polySplitB poly k (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω))
        =
      fun ω : Ω n =>
          q.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω) := by
    funext ω
    simpa [poly, q] using
      (Lindeberg.polySplitB_eq_discreteDerivativePoly_eval
        (p := poly) (k := k) (x := fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω))
  have hpolySplitB0 :
      (fun ω : Ω n =>
          Lindeberg.polySplitB poly k (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p) (Y n) ∅ i ω))
        =
      fun ω : Ω n =>
          q.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p) (Y n) ∅ i ω) := by
    funext ω
    simpa [poly, q] using
      (Lindeberg.polySplitB_eq_discreteDerivativePoly_eval
        (p := poly) (k := k) (x := fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p) (Y n) ∅ i ω))
  have hI2_poly :
      (∫ ω : Ω n,
          (Lindeberg.polySplitB poly k (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)) ^ (2 : ℕ)
          ∂(μΩ (n := n) p))
        =
      (∫ ω : Ω n,
          (q.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)) ^ (2 : ℕ)
          ∂(μΩ (n := n) p)) := by
    have hfun :
        (fun ω : Ω n =>
            (Lindeberg.polySplitB poly k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)) ^ (2 : ℕ))
          =
        fun ω : Ω n =>
          (q.eval (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)) ^ (2 : ℕ) := by
      funext ω
      have hω := congrArg (fun t => t ^ (2 : ℕ)) (congrFun hpolySplitB ω)
      simpa using hω
    simp [hfun]
  have hI2_poly0 :
      (∫ ω : Ω n,
          (Lindeberg.polySplitB poly k (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p) (Y n) ∅ i ω)) ^ (2 : ℕ)
          ∂(μΩ (n := n) p))
        =
      (∫ ω : Ω n,
          (q.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p) (Y n) ∅ i ω)) ^ (2 : ℕ)
          ∂(μΩ (n := n) p)) := by
    -- Unfold `replaceOn` at `∅` to turn it into `X`, then use `polySplitB = q.eval`.
    have hX :
        (fun ω : Ω n => (Lindeberg.polySplitB poly k (fun i => X n p i ω)) ^ (2 : ℕ))
          =
        fun ω : Ω n => (q.eval (fun i => X n p i ω)) ^ (2 : ℕ) := by
      funext ω
      have hω :=
        (Lindeberg.polySplitB_eq_discreteDerivativePoly_eval
          (p := poly) (k := k) (x := fun i => X n p i ω))
      simpa [q] using congrArg (fun t => t ^ (2 : ℕ)) hω
    simp [LindebergTelescope.replaceOn, hX]
  have hI2_to_empty :
      (∫ ω : Ω n,
          (Lindeberg.polySplitB poly k (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)) ^ (2 : ℕ)
          ∂(μΩ (n := n) p))
        =
      (∫ ω : Ω n,
          (Lindeberg.polySplitB poly k (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p) (Y n) ∅ i ω)) ^ (2 : ℕ)
          ∂(μΩ (n := n) p)) := by
    rw [hI2_poly, hI2_poly0, hstage_eq_empty]
  -- Compute the `s = ∅` integral by mapping to `cubeMeanP`.
  have hμ : (μΩ (n := n) p) = (μ (n := n) p) := by rfl
  -- Integrand depends only on `projBool`.
  have hcube :
      (∫ ω : Ω n,
          (Lindeberg.polySplitB poly k (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p) (Y n) ∅ i ω)) ^ (2 : ℕ)
          ∂(μΩ (n := n) p))
        =
      cubeMeanP n p (fun x : Fin n → Bool =>
        (Lindeberg.polySplitB poly k (fun i => stdBool p (x i))) ^ (2 : ℕ)) := by
    -- `replaceOn ∅ = X`.
    have hfun :
        (fun ω : Ω n =>
            (Lindeberg.polySplitB poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p) (Y n) ∅ i ω)) ^ (2 : ℕ))
          =
        fun ω : Ω n =>
          (Lindeberg.polySplitB poly k (fun i =>
            X n p i ω)) ^ (2 : ℕ) := by
      funext ω
      simp [LindebergTelescope.replaceOn]
    -- Pushforward along `projBool`.
    have := integral_comp_projBool_eq_cubeMeanP (n := n) (p := p) hp0.le hp1.le
      (g := fun x : Fin n → Bool =>
        (Lindeberg.polySplitB poly k (fun i => stdBool p (x i))) ^ (2 : ℕ))
    -- `X n p i ω = stdBool p ((projBool n ω) i)`.
    simpa [μΩ, μ, projBool, X, hfun] using this
  -- Identify the cube integrand with `σ * harmonicBoolDeriv`.
  have hpoint :
      (fun x : Fin n → Bool =>
        (Lindeberg.polySplitB poly k (fun i => stdBool p (x i))) ^ (2 : ℕ))
        =
      fun x : Fin n → Bool =>
        (σ * harmonicBoolDeriv (n := n) (r := r) f k x) ^ (2 : ℕ) := by
    funext x
    have h :=
      polySplitB_stdBool_eq_sqrt_mul_discreteDerivativeBool_harmonicExtensionBool
        (n := n) (r := r) (f := f) (p := p) hp0 hp1 (k := k) x
    -- `harmonicBoolDeriv` is the cube discrete derivative.
    unfold harmonicBoolDeriv
    simp [poly, σ, h, pow_two, mul_assoc]
  have hnonneg : 0 ≤ cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k) := by
    unfold cubeL2Sq
    refine Finset.sum_nonneg ?_
    intro x hx
    have hw : 0 ≤ MultilinearPoly.cubeWeight n p x := cubeWeight_nonneg n (p := p) hp0 hp1 x
    have hs : 0 ≤ (harmonicBoolDeriv (n := n) (r := r) f k x) ^ (2 : ℕ) := by positivity
    exact mul_nonneg hs hw
  have hsigma2_le_one : σ ^ (2 : ℕ) ≤ 1 := by
    -- `σ^2 = p(1-p) ≤ 1` for `p ∈ (0,1)`.
    have hp_le_one : p ≤ 1 := le_of_lt hp1
    have hp1_le_one : 1 - p ≤ 1 := by linarith
    have hmul : p * (1 - p) ≤ 1 * 1 := by
      exact mul_le_mul hp_le_one hp1_le_one (by linarith) (by linarith)
    have hnonneg : 0 ≤ p * (1 - p) := mul_nonneg hp0.le (by linarith)
    have hsq : σ ^ 2 = p * (1 - p) := by
      simpa [σ, pow_two] using (Real.sq_sqrt hnonneg)
    simpa [pow_two, hsq] using hmul
  have hcubeL2 :
      cubeMeanP n p (fun x : Fin n → Bool =>
        (Lindeberg.polySplitB poly k (fun i => stdBool p (x i))) ^ (2 : ℕ))
        ≤
      cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k) := by
    -- `polySplitB = σ * harmonicBoolDeriv`, so the cube `L2` is `σ^2 * cubeL2Sq`.
    -- Then drop the factor `σ^2 ≤ 1`.
    have hEq :
        cubeMeanP n p (fun x : Fin n → Bool =>
          (Lindeberg.polySplitB poly k (fun i => stdBool p (x i))) ^ (2 : ℕ))
          =
        (σ ^ (2 : ℕ)) * cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k) := by
      -- Pointwise: `(σ*g)^2 = σ^2 * (g^2)`, then pull out the constant `σ^2`.
      calc
        cubeMeanP n p (fun x : Fin n → Bool =>
            (Lindeberg.polySplitB poly k (fun i => stdBool p (x i))) ^ (2 : ℕ))
            =
          cubeMeanP n p (fun x : Fin n → Bool =>
            (σ * harmonicBoolDeriv (n := n) (r := r) f k x) ^ (2 : ℕ)) := by
            simp [hpoint]
        _ =
          (σ ^ (2 : ℕ)) *
            cubeMeanP n p (fun x : Fin n → Bool =>
              (harmonicBoolDeriv (n := n) (r := r) f k x) ^ (2 : ℕ)) := by
            simp [cubeMeanP, pow_two, mul_assoc, mul_left_comm, mul_comm, Finset.mul_sum]
        _ =
          (σ ^ (2 : ℕ)) * cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k) := by
            have hsq :
                cubeMeanP n p (fun x : Fin n → Bool =>
                    (harmonicBoolDeriv (n := n) (r := r) f k x) ^ (2 : ℕ))
                  =
                cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k) := by
              simpa [pow_two] using
                (cubeMeanP_sq_eq_cubeL2Sq (n := n) (p := p)
                  (g := harmonicBoolDeriv (n := n) (r := r) f k))
            simp [hsq]
    -- `σ² A ≤ A`, since `σ² ≤ 1` and `A ≥ 0`.
    have : (σ ^ (2 : ℕ)) * cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k)
        ≤ cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k) := by
      have := mul_le_mul_of_nonneg_right hsigma2_le_one hnonneg
      simpa using this
    exact le_trans (le_of_eq hEq) this
  have hstage0 :
      (∫ ω : Ω n,
        |Lindeberg.polySplitB poly k (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p) (Y n) ∅ i ω)| ^ (2 : ℕ)
        ∂(μΩ (n := n) p))
        ≤ cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k) := by
    -- Even power: `|t|^2 = t^2`.
    have :
        (∫ ω : Ω n,
          (Lindeberg.polySplitB poly k (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p) (Y n) ∅ i ω)) ^ (2 : ℕ)
          ∂(μΩ (n := n) p))
          ≤ cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k) := by
      have := le_trans (le_of_eq hcube) hcubeL2
      simpa using this
    simpa [abs_pow_two_eq_pow_two] using this
  -- Reduce to `s = ∅`.
  have hstage_s :
      (∫ ω : Ω n,
        |Lindeberg.polySplitB poly k (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (2 : ℕ)
        ∂(μΩ (n := n) p))
        =
      (∫ ω : Ω n,
        |Lindeberg.polySplitB poly k (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p) (Y n) ∅ i ω)| ^ (2 : ℕ)
        ∂(μΩ (n := n) p)) := by
    -- `|t|² = t²`, then `hI2_to_empty`.
    have :
        (∫ ω : Ω n,
          (Lindeberg.polySplitB poly k (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)) ^ (2 : ℕ)
          ∂(μΩ (n := n) p))
          =
        (∫ ω : Ω n,
          (Lindeberg.polySplitB poly k (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p) (Y n) ∅ i ω)) ^ (2 : ℕ)
          ∂(μΩ (n := n) p)) := by
      simpa using hI2_to_empty
    simpa [abs_pow_two_eq_pow_two] using this
  exact le_trans (le_of_eq hstage_s) hstage0

/-- If `f` has degree at most `d`, then at every hybrid `s` with `k ∉ s` the third absolute moment
of `polySplitB` at coordinate `k` is at most
`√((replaceOnK p ^ 2) ^ d · cubeL2Sq(harmonicBoolDeriv f k) ^ 3)`, for `0 < p < 1`. -/
theorem stage_cubeL2_bound_lowDegree [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0) :
    ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
      polySplitBStageThirdMoment (n := n) (r := r) f p k s
        ≤
  Real.sqrt ((((replaceOnK p) ^ (2 : ℕ)) ^ d) *
          (cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k)) ^ (3 : ℕ)) := by
  classical
  -- Normalize the `DecidableEq (Fin n)` instance to avoid instance-argument mismatches in
  -- lemmas specialized to `instDecidableEqFin n`.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := Subsingleton.elim _ _
  subst hinst
  intro k s hk
  have : MeasureTheory.IsProbabilityMeasure (μΩ (n := n) p) :=
    μ_isProbabilityMeasure (n := n) (p := p) hp0.le hp1.le
  -- `u` is `polySplitB` at coordinate `k`, evaluated on the hybrid `s`.
  let poly : MultilinearPoly n :=
    MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
      (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))
  let u : Ω n → ℝ := fun ω =>
    Lindeberg.polySplitB poly k (fun i =>
      LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)
  have hu_meas : Measurable u := by
    simpa [u, poly] using
      measurable_polySplitB_replaceOn (n := n) (poly := poly) (p0 := p) (k := k) (s := s)
  -- Integrability of `|u|^4` via polynomial integrability.
  let q : MultilinearPoly n := discreteDerivativePoly poly k
  have hu4_int :
      MeasureTheory.Integrable (fun ω : Ω n => |u ω| ^ (4 : ℕ)) (μΩ (n := n) p) := by
    have hq4 :
        MeasureTheory.Integrable (fun ω : Ω n =>
          (q.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)) ^ (4 : ℕ))
          (μΩ (n := n) p) := by
      simpa [μΩ] using
        (integrable_eval_replaceOn_pow_four (n := n) (p0 := p) hp0 hp1 (s := s) (q := q))
    have habs4 :
        MeasureTheory.Integrable (fun ω : Ω n =>
          |q.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (4 : ℕ))
          (μΩ (n := n) p) := by
      refine hq4.congr ?_
      filter_upwards with ω
      simpa using
        (CubeGaussian.abs_pow_four_eq_pow_four
          (t := q.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω))).symm
    refine habs4.congr ?_
    filter_upwards with ω
    have hω :
        Lindeberg.polySplitB poly k (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)
          =
        q.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω) := by
      simpa [q] using
        (Lindeberg.polySplitB_eq_discreteDerivativePoly_eval
          (p := poly) (k := k) (x := fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω))
    simpa [u] using (congrArg (fun t => |t| ^ (4 : ℕ)) hω).symm
  have hu2_int :
      MeasureTheory.Integrable (fun ω : Ω n => |u ω| ^ (2 : ℕ)) (μΩ (n := n) p) := by
    exact MeasureTheory.integrable_pow_two_of_integrable_pow_four
      (μ := (μΩ (n := n) p))
      (by simpa only [Real.norm_eq_abs] using hu_meas.norm.aestronglyMeasurable) hu4_int
  -- Cauchy–Schwarz: `(∫ |u|³)² ≤ (∫ |u|²)(∫ |u|⁴)`.
  have h23_sq :
      ((∫ ω : Ω n, |u ω| ^ (3 : ℕ) ∂(μΩ (n := n) p)) ^ (2 : ℕ))
        ≤
      (∫ ω : Ω n, |u ω| ^ (2 : ℕ) ∂(μΩ (n := n) p)) *
        (∫ ω : Ω n, |u ω| ^ (4 : ℕ) ∂(μΩ (n := n) p)) := by
    exact integral_abs_pow_three_sq_le_mul_integral_abs_pow_two_integral_abs_pow_four
      (μ := (μΩ (n := n) p)) (u := u) hu_meas hu2_int hu4_int
  -- Bound the `L^2` term by `cubeL2Sq(harmonicBoolDeriv)`.
  have hI2 :
      (∫ ω : Ω n, |u ω| ^ (2 : ℕ) ∂(μΩ (n := n) p))
        ≤ cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k) := by
    simpa [u, poly] using
      stage_polySplitB_abs_pow_two_le_cubeL2Sq_harmonicBoolDeriv
        (n := n) (r := r) (f := f) (p := p) hp0 hp1 (k := k) (s := s)
  -- Hypercontractive `2 → 4` bound on the hybrid: `∫ |u|⁴ ≤ (K²)^d (∫ |u|²)²`.
  have hq_deg :
      (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)).hasDegreeAtMost d :=
    harmonicExtension_hasDegreeAtMost (n := n) (r := r) f d hd hdeg
  have hpoly_deg : poly.hasDegreeAtMost d := by
    simpa [poly, MultilinearPoly.hasDegreeAtMost_scaleByCard] using
      MultilinearPoly.hasDegreeAtMost_scaleByCard (n := n)
        (c := Real.sqrt (p * (1 - p)))
        (q := toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))
        (d := d) hq_deg
  have hderiv_deg : q.hasDegreeAtMost d :=
    discreteDerivativePoly_hasDegreeAtMost (p := poly) d hpoly_deg k
  have hI4_step :
      (∫ ω : Ω n, |u ω| ^ (4 : ℕ) ∂(μΩ (n := n) p))
        ≤
      (((replaceOnK p) ^ (2 : ℕ)) ^ d) *
        (∫ ω : Ω n, |u ω| ^ (2 : ℕ) ∂(μΩ (n := n) p)) ^ (2 : ℕ) := by
    have hbase :=
      integral_eval_replaceOn_abs_pow_four_le_pow_replaceOnK_sq_degree_mul_sq_integral_eval_replaceOn_abs_pow_two
        (n := n) (p0 := p) hp0 hp1 d q hderiv_deg s
    have huqω :
        ∀ ω : Ω n,
          Lindeberg.polySplitB poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)
            =
          q.eval (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω) := by
      intro ω
      simpa [q] using
        (Lindeberg.polySplitB_eq_discreteDerivativePoly_eval
          (p := poly) (k := k) (x := fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω))
    have hI4 :
        (∫ ω : Ω n,
            |q.eval (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (4 : ℕ)
            ∂(μΩ (n := n) p))
          =
        (∫ ω : Ω n, |u ω| ^ (4 : ℕ) ∂(μΩ (n := n) p)) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with ω
      simp [u, huqω ω]
    have hI2 :
        (∫ ω : Ω n,
            (q.eval (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)) ^ (2 : ℕ)
            ∂(μΩ (n := n) p))
          =
        (∫ ω : Ω n, (u ω) ^ (2 : ℕ) ∂(μΩ (n := n) p)) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with ω
      simp [u, huqω ω]
    have := hbase
    simpa [hI4, hI2, abs_pow_two_eq_pow_two] using this
  have hI4 :
      (∫ ω : Ω n, |u ω| ^ (4 : ℕ) ∂(μΩ (n := n) p))
        ≤
      (((replaceOnK p) ^ (2 : ℕ)) ^ d) *
        (cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ) := by
    have hI2_nonneg : 0 ≤ cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k) := by
      unfold cubeL2Sq
      refine Finset.sum_nonneg ?_
      intro x hx
      have hw : 0 ≤ MultilinearPoly.cubeWeight n p x := cubeWeight_nonneg n (p := p) hp0 hp1 x
      have hs : 0 ≤ (harmonicBoolDeriv (n := n) (r := r) f k x) ^ (2 : ℕ) := by positivity
      exact mul_nonneg hs hw
    have hpow2 :
        (∫ ω : Ω n, |u ω| ^ (2 : ℕ) ∂(μΩ (n := n) p)) ^ (2 : ℕ)
          ≤ (cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ) := by
      exact pow_le_pow_left₀ (by positivity) hI2 2
    have := mul_le_mul_of_nonneg_left hpow2 (by positivity : 0 ≤ (((replaceOnK p) ^ (2 : ℕ)) ^ d))
    exact le_trans hI4_step (by simpa [mul_assoc] using this)
  -- Combine and take square roots.
  have hsq :
      ((∫ ω : Ω n, |u ω| ^ (3 : ℕ) ∂(μΩ (n := n) p)) ^ (2 : ℕ))
        ≤
      (((replaceOnK p) ^ (2 : ℕ)) ^ d) *
        (cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k)) ^ (3 : ℕ) := by
    calc
      ((∫ ω : Ω n, |u ω| ^ (3 : ℕ) ∂(μΩ (n := n) p)) ^ (2 : ℕ))
          ≤
        (∫ ω : Ω n, |u ω| ^ (2 : ℕ) ∂(μΩ (n := n) p)) *
          (∫ ω : Ω n, |u ω| ^ (4 : ℕ) ∂(μΩ (n := n) p)) := h23_sq
      _ ≤
        (cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k)) *
          ((((replaceOnK p) ^ (2 : ℕ)) ^ d) *
            (cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ)) := by
          have hI4_nonneg :
              0 ≤ (∫ ω : Ω n, |u ω| ^ (4 : ℕ) ∂(μΩ (n := n) p)) := by
            refine MeasureTheory.integral_nonneg ?_
            intro ω
            positivity
          have hstep : (∫ ω : Ω n, |u ω| ^ (2 : ℕ) ∂(μΩ (n := n) p)) *
              (∫ ω : Ω n, |u ω| ^ (4 : ℕ) ∂(μΩ (n := n) p))
                ≤
              (cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k)) *
                (∫ ω : Ω n, |u ω| ^ (4 : ℕ) ∂(μΩ (n := n) p)) := by
            exact mul_le_mul_of_nonneg_right hI2 hI4_nonneg
          have hstep2 :
              (cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k)) *
                  (∫ ω : Ω n, |u ω| ^ (4 : ℕ) ∂(μΩ (n := n) p))
                ≤
              (cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k)) *
                  ((((replaceOnK p) ^ (2 : ℕ)) ^ d) *
                    (cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ)) := by
            exact mul_le_mul_of_nonneg_left hI4 (by
              -- cubeL2Sq is nonnegative
              unfold cubeL2Sq
              refine Finset.sum_nonneg ?_
              intro x hx
              have hw : 0 ≤ MultilinearPoly.cubeWeight n p x := cubeWeight_nonneg n (p := p) hp0 hp1 x
              have hs : 0 ≤ (harmonicBoolDeriv (n := n) (r := r) f k x) ^ (2 : ℕ) := by positivity
              exact mul_nonneg hs hw)
          exact le_trans hstep hstep2
      _ = (((replaceOnK p) ^ (2 : ℕ)) ^ d) *
          (cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k)) ^ (3 : ℕ) := by
          ring
  have hnonneg :
      0 ≤ (∫ ω : Ω n, |u ω| ^ (3 : ℕ) ∂(μΩ (n := n) p)) := by
    refine MeasureTheory.integral_nonneg ?_
    intro ω
    positivity
  have hroot :
      (∫ ω : Ω n, |u ω| ^ (3 : ℕ) ∂(μΩ (n := n) p))
        ≤
      Real.sqrt ((((replaceOnK p) ^ (2 : ℕ)) ^ d) *
        (cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k)) ^ (3 : ℕ)) := by
    exact Real.le_sqrt_of_sq_le (by simpa [pow_two] using hsq)
  simpa [polySplitBStageThirdMoment, u, poly] using hroot

/-! ### Bounds uniform over hybrids, in terms of cube influence -/

/-- For `f` of degree at most `d` and `0 < p < 1`, the maximum over hybrids of the third
moment of `polySplitB` at coordinate `k` is at most
`√((replaceOnK p ^ 2) ^ d · Inf_k ^ 3)`, where `Inf_k` is the `p`-biased cube influence of
coordinate `k` on the Boolean harmonic extension. This is the general-`p` analogue of
`CubeGaussian.lowDegree_lowInfluence_implies_polySplitBThirdMomentSup_half`. -/
lemma lowDegree_implies_polySplitBThirdMomentSup_le_of_cubeInfluence
    [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (d : ℕ)
    (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0) :
    ∀ k : Fin n,
      polySplitBThirdMomentSup (n := n) (r := r) f p k
        ≤ Real.sqrt ((((replaceOnK p) ^ (2 : ℕ)) ^ d) *
            (MultilinearPoly.cubeInfluenceBool n p
              (harmonicExtensionBool (n := n) (r := r) f) k) ^ (3 : ℕ)) := by
  classical
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  intro k
  -- The bound at each hybrid, with `cubeL2Sq(harmonicBoolDeriv)` rewritten as cube influence.
  have hInfl :
      cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k)
        =
      MultilinearPoly.cubeInfluenceBool n p
        (harmonicExtensionBool (n := n) (r := r) f) k := by
    unfold harmonicBoolDeriv
    simpa using
      cubeL2Sq_discreteDerivativeBool_eq_cubeInfluenceBool n p hp0 hp1
        (harmonicExtensionBool (n := n) (r := r) f) k
  have h_stage :
      ∀ s : Finset (Fin n), k ∉ s →
        polySplitBStageThirdMoment (n := n) (r := r) f p k s
          ≤ Real.sqrt ((((replaceOnK p) ^ (2 : ℕ)) ^ d) *
              (MultilinearPoly.cubeInfluenceBool n p
                (harmonicExtensionBool (n := n) (r := r) f) k) ^ (3 : ℕ)) := by
    intro s hk
    have hbase :=
      stage_cubeL2_bound_lowDegree (n := n) (r := r) (f := f) (p := p) hp0 hp1
        (d := d) hd hdeg k s hk
    simpa [hInfl] using hbase
  exact polySplitBThirdMomentSup_le_of_stage_uniform_bound
    (n := n) (r := r) (f := f) (p := p) (k := k)
    (B := Real.sqrt ((((replaceOnK p) ^ (2 : ℕ)) ^ d) *
      (MultilinearPoly.cubeInfluenceBool n p
        (harmonicExtensionBool (n := n) (r := r) f) k) ^ (3 : ℕ)))
    (h_stage := h_stage)

/-- If `f` has degree at most `d` and every cube influence of its Boolean harmonic extension is at
most `τ`, then for every coordinate `k` the maximum over hybrids of the third moment of
`polySplitB` is at most `√((replaceOnK p ^ 2) ^ d · τ ^ 3)`, for `0 < p < 1`. -/
lemma lowDegree_lowInfluence_implies_polySplitBThirdMomentSup
    (f : Slice n r → ℝ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (d : ℕ)
    (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (τ : ℝ)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ) :
    ∀ k : Fin n,
      polySplitBThirdMomentSup (n := n) (r := r) f p k
        ≤ Real.sqrt ((((replaceOnK p) ^ (2 : ℕ)) ^ d) * τ ^ (3 : ℕ)) := by
  classical
  intro k
  have hsupk :=
    lowDegree_implies_polySplitBThirdMomentSup_le_of_cubeInfluence
      (n := n) (r := r) (f := f) (p := p) hp0 hp1 (d := d) hd hdeg k
  have hcube_nonneg :
      0 ≤ MultilinearPoly.cubeInfluenceBool n p
        (harmonicExtensionBool (n := n) (r := r) f) k := by
    unfold MultilinearPoly.cubeInfluenceBool
    have hp1_pos : 0 < 1 - p := sub_pos.mpr hp1
    have hpq_pos : 0 < p * (1 - p) := mul_pos hp0 hp1_pos
    have hfac_nonneg : 0 ≤ (1 / (p * (1 - p))) := by
      exact one_div_nonneg.mpr (le_of_lt hpq_pos)
    have hsum_nonneg :
        0 ≤ ∑ S : Finset (Fin n),
          (@ite ℝ (k ∈ S) (@Finset.decidableMem (Fin n) (instDecidableEqFin n) k S)
            ((Boolean.MultilinearPoly.cubeFourierCoeff n p
                (harmonicExtensionBool (n := n) (r := r) f) S) ^ 2)
            0) := by
      exact Finset.sum_nonneg (fun S _ => by
        split_ifs <;> positivity)
    exact mul_nonneg hfac_nonneg hsum_nonneg
  have hpow :
      (MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k) ^ (3 : ℕ) ≤ τ ^ (3 : ℕ) := by
    exact pow_le_pow_left₀ hcube_nonneg (h_infl_le k) 3
  have hconst_nonneg : 0 ≤ (((replaceOnK p) ^ (2 : ℕ)) ^ d) := by positivity
  have hmul :
      (((replaceOnK p) ^ (2 : ℕ)) ^ d) *
          (MultilinearPoly.cubeInfluenceBool n p
              (harmonicExtensionBool (n := n) (r := r) f) k) ^ (3 : ℕ)
        ≤
      (((replaceOnK p) ^ (2 : ℕ)) ^ d) * τ ^ (3 : ℕ) :=
    mul_le_mul_of_nonneg_left hpow hconst_nonneg
  have hsqrt :
      Real.sqrt ((((replaceOnK p) ^ (2 : ℕ)) ^ d) *
          (MultilinearPoly.cubeInfluenceBool n p
              (harmonicExtensionBool (n := n) (r := r) f) k) ^ (3 : ℕ))
        ≤
      Real.sqrt ((((replaceOnK p) ^ (2 : ℕ)) ^ d) * τ ^ (3 : ℕ)) :=
    Real.sqrt_le_sqrt hmul
  exact hsupk.trans hsqrt

end CubeGaussian

end

end Invariance.FKMW
