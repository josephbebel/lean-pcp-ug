import Invariance.FKMW.PolySplit.Fourth.SupportHelpers
import Invariance.FKMW.PolySplit.Fourth.OneStepGeneralP
import Invariance.FKMW.PolySplit.L2Identity
import Invariance.FKMW.CubeGaussian.Moments.Integrable
import ForMathlib.MeasureTheory.IntegrablePow
import ForMathlib.Analysis.SpecialFunctions.SqrtBounds
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
open Finset

/-!
# The `2 → 4` hypercontractive inequality on the hybrid space for general `p`

In the Lindeberg replacement argument a *stage* `s` is the hybrid vector `replaceOn X Y s` on the
common cube/Gaussian space: Gaussian on the coordinates in `s`, standardized `p`-biased bits
elsewhere. For `0 < p < 1`, this file proves that every multilinear polynomial `q` of degree at
most `d` satisfies, at every stage,
`E |q|⁴ ≤ (K(p)²)^d · (E |q|²)²` (the last theorem of the file),
where `K(p) = replaceOnK p = max ((6 + 4 m₃²)/2) √(m₄ + 1)` and `m₃`, `m₄` bound the third and
fourth moments of a hybrid coordinate. This is the general-`p` counterpart of the `9^d` bound in
`Invariance.FKMW.PolySplit.Fourth.BoundHalfSupport`.

The proof is Bonami's induction on the variables. Splitting `q = A + x_k B`, the one-coordinate
inequality `E (A + X B)⁴ ≤ E (A² + K B²)²`
(`integral_abs_add_mul_pow_four_le_integral_sq_add_K_mul_sq_core`) is combined with the induction
hypotheses for `A` and `B` (degree `d - 1`), Cauchy–Schwarz on `E A²B²`, and the orthogonality
`E q² = E A² + E B²`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian
open ForMathlib Boolean

variable {n : ℕ}

/-! ### Even powers -/

lemma abs_pow_two_eq_pow_two (t : ℝ) : |t| ^ (2 : ℕ) = t ^ (2 : ℕ) := by
  have h1 : |t| ^ (2 : ℕ) = |t ^ (2 : ℕ)| := by
    simp [abs_pow]
  have h2 : |t ^ (2 : ℕ)| = t ^ (2 : ℕ) := by
    have ht : 0 ≤ t ^ (2 : ℕ) := by positivity
    simp [abs_of_nonneg ht]
  exact h1.trans h2

lemma abs_pow_four_eq_pow_four_local (t : ℝ) : |t| ^ (4 : ℕ) = t ^ (4 : ℕ) := by
  have h1 : |t| ^ (4 : ℕ) = |t ^ (4 : ℕ)| := by
    simp [abs_pow]
  have h2 : |t ^ (4 : ℕ)| = t ^ (4 : ℕ) := by
    have ht : 0 ≤ t ^ (4 : ℕ) := by positivity
    simp [abs_of_nonneg ht]
  exact h1.trans h2

/-! ### Square-root form of a fourth-moment bound -/

/-- If `∫ f⁴ ≤ (K²)^m · (∫ f²)²` with `K ≥ 0`, then `√(∫ f⁴) ≤ K^m · ∫ f²`. -/
lemma sqrt_bound_of_fourth_le_pow_mul_sq
    {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    (K : ℝ) (hk0 : 0 ≤ K) (m : ℕ) (f : α → ℝ)
    (h4 : (∫ x, (f x) ^ (4 : ℕ) ∂μ)
      ≤ ((K ^ (2 : ℕ)) ^ m) * (∫ x, (f x) ^ (2 : ℕ) ∂μ) ^ (2 : ℕ)) :
    Real.sqrt (∫ x, (f x) ^ (4 : ℕ) ∂μ)
      ≤
    K ^ m * (∫ x, (f x) ^ (2 : ℕ) ∂μ) := by
  have hI2_nonneg : 0 ≤ (∫ x, (f x) ^ (2 : ℕ) ∂μ) := by
    refine MeasureTheory.integral_nonneg ?_
    intro x
    positivity
  have hnonneg : 0 ≤ K ^ m * (∫ x, (f x) ^ (2 : ℕ) ∂μ) := by
    exact mul_nonneg (pow_nonneg hk0 m) hI2_nonneg
  have hkpow : (K ^ (2 : ℕ)) ^ m = (K ^ m) ^ (2 : ℕ) := by
    calc
      (K ^ (2 : ℕ)) ^ m = K ^ (2 * m) := by
        simp [pow_mul]
      _ = K ^ (m * 2) := by
        simp [Nat.mul_comm]
      _ = (K ^ m) ^ (2 : ℕ) := by
        simp [pow_mul]
  have hsq :
      (∫ x, (f x) ^ (4 : ℕ) ∂μ)
        ≤
      (K ^ m * (∫ x, (f x) ^ (2 : ℕ) ∂μ)) ^ (2 : ℕ) := by
    calc
      (∫ x, (f x) ^ (4 : ℕ) ∂μ)
          ≤ ((K ^ (2 : ℕ)) ^ m) * (∫ x, (f x) ^ (2 : ℕ) ∂μ) ^ (2 : ℕ) := h4
      _ = ((K ^ m) ^ (2 : ℕ)) * (∫ x, (f x) ^ (2 : ℕ) ∂μ) ^ (2 : ℕ) := by
            simp [hkpow]
      _ = (K ^ m * (∫ x, (f x) ^ (2 : ℕ) ∂μ)) ^ (2 : ℕ) := by
            simpa using (mul_pow (K ^ m) (∫ x, (f x) ^ (2 : ℕ) ∂μ) (2 : ℕ)).symm
  exact sqrt_le_of_sq_le hnonneg (by simpa [pow_two] using hsq)

/-! ### Measurability -/

lemma aestronglyMeasurable_eval_replaceOn
    (p0 : ℝ) (s : Finset (Fin n)) (q : MultilinearPoly n) :
    MeasureTheory.AEStronglyMeasurable
      (fun ω : Ω n =>
        q.eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))
      (μΩ (n := n) p0) := by
  have hEval : Measurable (fun z : Fin n → ℝ => q.eval z) := by
    unfold MultilinearPoly.eval
    fun_prop
  have hZ_meas : Measurable (fun ω : Ω n => fun i : Fin n =>
      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) := by
    refine measurable_pi_iff.2 ?_
    intro i
    simpa using (measurable_replaceOn (n := n) (p0 := p0) (s := s) (i := i))
  have : Measurable (fun ω : Ω n =>
      q.eval (fun i =>
        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) := by
    exact hEval.comp hZ_meas
  exact this.aestronglyMeasurable

/-! ### Coordinate moments (`replaceOn` has mean `0` and variance `1`) -/

lemma integral_replaceOn_coord_eq_zero
    (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (s : Finset (Fin n)) (i : Fin n) :
    ∫ ω : Ω n,
      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω
      ∂(μΩ (n := n) p0) = 0 := by
  classical
  by_cases hi : i ∈ s
  ·
    have hfun :
        (fun ω : Ω n =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) =
          fun ω : Ω n => (ω i).2 := by
      funext ω
      simp [LindebergTelescope.replaceOn, hi, Y]
    rw [hfun]
    simpa [μΩ] using integral_gaussCoord_eq_zero (n := n) (p0 := p0) hp0.le hp1.le i
  ·
    simpa [μΩ] using
      (integral_replaceOn_eq_zero_of_not_mem (n := n) (p0 := p0) hp0 hp1 s i hi)

lemma integral_replaceOn_coord_sq_eq_one
    (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (s : Finset (Fin n)) (i : Fin n) :
    ∫ ω : Ω n,
      (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) ^ (2 : ℕ)
      ∂(μΩ (n := n) p0) = 1 := by
  classical
  by_cases hi : i ∈ s
  ·
    have hfun :
        (fun ω : Ω n =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) =
          fun ω : Ω n => (ω i).2 := by
      funext ω
      simp [LindebergTelescope.replaceOn, hi, Y]
    have hfun2 :
        (fun ω : Ω n =>
            (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) ^ (2 : ℕ)) =
          fun ω : Ω n => ((ω i).2) ^ (2 : ℕ) := by
      funext ω
      simp [hfun]
    rw [hfun2]
    simpa [μΩ] using integral_gaussCoord_sq_eq_one (n := n) (p0 := p0) hp0.le hp1.le i
  ·
    simpa [μΩ] using
      (integral_replaceOn_sq_eq_one_of_not_mem (n := n) (p0 := p0) hp0 hp1 s i hi)

/-! ### `L²` identity at every stage (general `p`) -/

lemma integral_eval_sq_replaceOn_eq_sum_coeff_sq
    (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (q : MultilinearPoly n) (s : Finset (Fin n)) :
    ∫ ω : Ω n,
        (q.eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ (2 : ℕ)
        ∂(μΩ (n := n) p0)
      =
    ∑ S : Finset (Fin n), (q.coeff S) ^ (2 : ℕ) := by
  classical
  have : MeasureTheory.IsProbabilityMeasure (μΩ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le
  let Z : Fin n → Ω n → ℝ :=
    fun i ω => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω
  have hZ_meas : ∀ i, Measurable (Z i) := by
    intro i
    simpa [Z] using (measurable_replaceOn (n := n) (p0 := p0) (s := s) (i := i))
  have hZ_indep : ProbabilityTheory.iIndepFun Z (μΩ (n := n) p0) := by
    simpa [Z, μΩ] using
      iIndepFun_replaceOn (n := n) (p0 := p0) (hp0 := hp0.le) (hp1 := hp1.le) (s := s)
  have hmean0 : ∀ i : Fin n, ∫ ω, Z i ω ∂(μΩ (n := n) p0) = 0 := by
    intro i
    simpa [Z] using integral_replaceOn_coord_eq_zero (n := n) (p0 := p0) hp0 hp1 s i
  have hvar1 : ∀ i : Fin n, ∫ ω, (Z i ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0) = 1 := by
    intro i
    simpa [Z] using integral_replaceOn_coord_sq_eq_one (n := n) (p0 := p0) hp0 hp1 s i
  simpa [Z] using
    (integral_eval_sq_eq_sum_coeff_sq_of_iIndepFun_mean0_var1 (μ := (μΩ (n := n) p0))
      (p := q) (Z := Z) hZ_meas hZ_indep hmean0 hvar1)

lemma integral_eval_sq_split_replaceOn
    (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (q : MultilinearPoly n) (k : Fin n) (s : Finset (Fin n)) :
    (∫ ω : Ω n,
        (q.eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ (2 : ℕ)
        ∂(μΩ (n := n) p0))
      =
    (∫ ω : Ω n,
        ((PolySplitAsPoly.polySplitAPoly (n := n) q k).eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ (2 : ℕ)
        ∂(μΩ (n := n) p0))
      +
    (∫ ω : Ω n,
        ((PolySplitAsPoly.polySplitBPoly (n := n) q k).eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ (2 : ℕ)
        ∂(μΩ (n := n) p0)) := by
  have hq := integral_eval_sq_replaceOn_eq_sum_coeff_sq (n := n) (p0 := p0) hp0 hp1 q s
  have hA := integral_eval_sq_replaceOn_eq_sum_coeff_sq
    (n := n) (p0 := p0) hp0 hp1 (PolySplitAsPoly.polySplitAPoly (n := n) q k) s
  have hB := integral_eval_sq_replaceOn_eq_sum_coeff_sq
    (n := n) (p0 := p0) hp0 hp1 (PolySplitAsPoly.polySplitBPoly (n := n) q k) s
  have hsplit := sum_coeff_sq_split (n := n) q k
  linarith

/-! ### Degree-zero: `polySplitB` vanishes -/

lemma polySplitBPoly_eq_zero_of_hasDegreeAtMost_zero
    (q : MultilinearPoly n) (k : Fin n) (hdeg : q.hasDegreeAtMost 0) :
    PolySplitAsPoly.polySplitBPoly (n := n) q k = 0 := by
  ext S
  by_cases hkS : k ∈ S
  · simp [PolySplitAsPoly.polySplitBPoly_coeff, hkS]
  ·
    have hcard : 0 < (insert k S).card := Finset.card_pos.mpr (by simp)
    have hcoeff : q.coeff (insert k S) = 0 := hdeg (insert k S) hcard
    simp [PolySplitAsPoly.polySplitBPoly_coeff, hkS, hcoeff]

lemma eval_polySplitBPoly_eq_zero_of_hasDegreeAtMost_zero
    (q : MultilinearPoly n) (k : Fin n) (hdeg : q.hasDegreeAtMost 0) (x : Fin n → ℝ) :
    (PolySplitAsPoly.polySplitBPoly (n := n) q k).eval x = 0 := by
  have hzero := polySplitBPoly_eq_zero_of_hasDegreeAtMost_zero (n := n) q k hdeg
  rw [hzero]
  unfold MultilinearPoly.eval
  simp

lemma integral_eval_polySplitB_replaceOn_pow_two_eq_zero_of_hasDegreeAtMost_zero
    (p0 : ℝ)
    (q : MultilinearPoly n) (k : Fin n) (hdeg : q.hasDegreeAtMost 0) (s : Finset (Fin n)) :
    (∫ ω : Ω n,
        ((PolySplitAsPoly.polySplitBPoly (n := n) q k).eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ (2 : ℕ)
        ∂(μΩ (n := n) p0)) = 0 := by
  have hfun :
      (fun ω : Ω n =>
        ((PolySplitAsPoly.polySplitBPoly (n := n) q k).eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ (2 : ℕ))
        = fun _ : Ω n => (0 : ℝ) := by
    funext ω
    have hω :=
      eval_polySplitBPoly_eq_zero_of_hasDegreeAtMost_zero (n := n) q k hdeg
        (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)
    simpa using congrArg (fun t : ℝ => t ^ (2 : ℕ)) hω
  rw [hfun]
  simp

lemma integral_eval_polySplitB_replaceOn_pow_four_eq_zero_of_hasDegreeAtMost_zero
    (p0 : ℝ)
    (q : MultilinearPoly n) (k : Fin n) (hdeg : q.hasDegreeAtMost 0) (s : Finset (Fin n)) :
    (∫ ω : Ω n,
        ((PolySplitAsPoly.polySplitBPoly (n := n) q k).eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ (4 : ℕ)
        ∂(μΩ (n := n) p0)) = 0 := by
  have hfun :
      (fun ω : Ω n =>
        ((PolySplitAsPoly.polySplitBPoly (n := n) q k).eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ (4 : ℕ))
        = fun _ : Ω n => (0 : ℝ) := by
    funext ω
    have hω :=
      eval_polySplitBPoly_eq_zero_of_hasDegreeAtMost_zero (n := n) q k hdeg
        (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)
    simpa using congrArg (fun t : ℝ => t ^ (4 : ℕ)) hω
  rw [hfun]
  simp

/-! ### `1 ≤ K(p)` -/

lemma one_le_replaceOnK (p0 : ℝ) : (1 : ℝ) ≤ replaceOnK p0 := by
  -- `replaceOnK` dominates `sqrt(replaceOnFourthMomentBound p0 + 1) ≥ 1`.
  have hmax : Real.sqrt (replaceOnFourthMomentBound p0 + 1) ≤ replaceOnK p0 := by
    simp [replaceOnK]
  have hone : (1 : ℝ) ≤ Real.sqrt (replaceOnFourthMomentBound p0 + 1) := by
    have : (1 : ℝ) ≤ replaceOnFourthMomentBound p0 + 1 := by
      have : (3 : ℝ) ≤ replaceOnFourthMomentBound p0 := replaceOnFourthMomentBound_ge_three (p := p0)
      linarith
    exact (Real.one_le_sqrt).2 this
  exact le_trans hone hmax

/-! ### The `2 → 4` inequality by induction on the support -/

/-- The `2 → 4` inequality at stage `s`, for `0 < p < 1` and polynomials supported on a variable set
`vars`: if `q` is supported on `vars` and has degree at most `d`, then
`∫ q(replaceOn X Y s)⁴ ≤ (K(p)²)^d · (∫ q(replaceOn X Y s)²)²` with `K(p) = replaceOnK p`. Proved
by induction on `vars`. -/
theorem integral_eval_replaceOn_pow_four_le_pow_replaceOnK_sq_degree_mul_sq_integral_eval_replaceOn_pow_two_aux
    (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1) {n : ℕ} (s : Finset (Fin n)) :
    ∀ (vars : Finset (Fin n)),
      ∀ (d : ℕ) (q : MultilinearPoly n),
        supportedOn (n := n) q vars →
        q.hasDegreeAtMost d →
        (∫ ω : Ω n,
            (q.eval (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ (4 : ℕ)
            ∂(μΩ (n := n) p0))
          ≤
        (((replaceOnK p0) ^ (2 : ℕ)) ^ d) *
          (∫ ω : Ω n,
              (q.eval (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ (2 : ℕ)
              ∂(μΩ (n := n) p0)) ^ (2 : ℕ) := by
  classical
  intro vars
  refine vars.induction_on ?h0 ?hstep
  · intro d q hsup hdeg
    -- `q` is constant (only the empty coefficient can be nonzero).
    have hL4 :
        (∫ ω : Ω n,
            (q.eval (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ (4 : ℕ)
            ∂(μΩ (n := n) p0))
          =
        (q.coeff ∅) ^ (4 : ℕ) :=
      integral_eval_replaceOn_pow_eq_coeff_empty_pow
        (n := n) (p0 := p0) hp0 hp1 (s := s) (q := q) hsup 4
    have hL2 :
        (∫ ω : Ω n,
            (q.eval (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ (2 : ℕ)
            ∂(μΩ (n := n) p0))
          =
        (q.coeff ∅) ^ (2 : ℕ) :=
      integral_eval_replaceOn_pow_eq_coeff_empty_pow
        (n := n) (p0 := p0) hp0 hp1 (s := s) (q := q) hsup 2
    rw [hL4, hL2]
    have hpow : ((q.coeff ∅) ^ (2 : ℕ)) ^ (2 : ℕ) = (q.coeff ∅) ^ (4 : ℕ) := by
      ring_nf
    -- It suffices to show `1 ≤ ((replaceOnK p0)^2)^d`.
    have hk1 : (1 : ℝ) ≤ (replaceOnK p0) ^ (2 : ℕ) := by
      have : (1 : ℝ) ≤ replaceOnK p0 := one_le_replaceOnK (p0 := p0)
      have hnonneg : 0 ≤ replaceOnK p0 := le_trans (by norm_num) this
      have : (1 : ℝ) * 1 ≤ (replaceOnK p0) * (replaceOnK p0) :=
        mul_le_mul this this (by norm_num) hnonneg
      simpa [pow_two] using this
    have hkpow : (1 : ℝ) ≤ ((replaceOnK p0) ^ (2 : ℕ)) ^ d := one_le_pow₀ hk1
    have hle : (q.coeff ∅) ^ (4 : ℕ) ≤ ((replaceOnK p0) ^ (2 : ℕ)) ^ d * (q.coeff ∅) ^ (4 : ℕ) := by
      have hnonneg : 0 ≤ (q.coeff ∅) ^ (4 : ℕ) := by positivity
      simpa [one_mul, mul_assoc, mul_left_comm, mul_comm] using
        (mul_le_mul_of_nonneg_right hkpow hnonneg)
    simpa [hpow, mul_assoc, mul_left_comm, mul_comm] using hle
  · intro k vars hk_not_mem IH d q hsup hdeg
    -- Split `q` along coordinate `k`.
    let A : MultilinearPoly n := PolySplitAsPoly.polySplitAPoly (n := n) q k
    let B : MultilinearPoly n := PolySplitAsPoly.polySplitBPoly (n := n) q k
    have hsupA : supportedOn (n := n) A vars := by
      simpa [A] using supportedOn_polySplitAPoly (n := n) q k vars (by
        simpa [Finset.insert_comm] using hsup)
    have hsupB : supportedOn (n := n) B vars := by
      simpa [B] using supportedOn_polySplitBPoly (n := n) q k vars (by
        simpa [Finset.insert_comm] using hsup)
    have hdegA : A.hasDegreeAtMost d := by
      simpa [A] using PolySplitAsPoly.hasDegreeAtMost_polySplitAPoly (n := n) q k hdeg
    have hdegB : B.hasDegreeAtMost (Nat.pred d) := by
      simpa [B] using PolySplitAsPoly.hasDegreeAtMost_polySplitBPoly_pred (n := n) q k hdeg
    have hA4 := IH d A hsupA hdegA
    have hB4 := IH (Nat.pred d) B hsupB hdegB
    -- Define the stage coordinate and split evaluations.
    let Z : Fin n → Ω n → ℝ :=
      fun i ω => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω
    let a : Ω n → ℝ := fun ω => A.eval (fun i => Z i ω)
    let b : Ω n → ℝ := fun ω => B.eval (fun i => Z i ω)
    let x : Ω n → ℝ := fun ω => Z k ω
    have hsplit_eval : ∀ ω : Ω n,
        q.eval (fun i => Z i ω) = a ω + x ω * b ω := by
      intro ω
      have := eval_split (n := n) q k (fun i => Z i ω)
      simpa [A, B, a, b, x, Z, mul_assoc, add_assoc, add_left_comm, add_comm] using this
    -- Independence between `x` and `(a,b)`.
    have hind :
        IndepFun x (fun ω : Ω n => (Lindeberg.polySplitA q k (fun i => Z i ω),
          Lindeberg.polySplitB q k (fun i => Z i ω))) (μΩ (n := n) p0) := by
      by_cases hks : k ∈ s
      ·
        have hx : x = fun ω : Ω n => (ω k).2 := by
          funext ω
          simp [x, Z, LindebergTelescope.replaceOn, hks, Y]
        have h :=
          indep_gaussCoord_polySplits (n := n) (p0 := p0) hp0.le hp1.le q k s
        simpa [x, Z, hx] using h
      ·
        have h :=
          indep_replaceOn_coord_polySplits (n := n) (p0 := p0) hp0.le hp1.le q k s hks
        simpa [x, Z] using h
    have hab :
        (fun ω : Ω n => (a ω, b ω)) =
          fun ω : Ω n =>
            (Lindeberg.polySplitA q k (fun i => Z i ω),
             Lindeberg.polySplitB q k (fun i => Z i ω)) := by
      funext ω
      have hAeval :
          A.eval (fun i => Z i ω) = Lindeberg.polySplitA q k (fun i => Z i ω) := by
        simpa [A] using PolySplitAsPoly.polySplitAPoly_eval (n := n) q k (fun i => Z i ω)
      have hBeval :
          B.eval (fun i => Z i ω) = Lindeberg.polySplitB q k (fun i => Z i ω) := by
        simpa [B] using PolySplitAsPoly.polySplitBPoly_eval (n := n) q k (fun i => Z i ω)
      exact Prod.ext hAeval hBeval
    have hind' : IndepFun x (fun ω : Ω n => (a ω, b ω)) (μΩ (n := n) p0) := by
      simpa [hab] using hind

    have : MeasureTheory.IsProbabilityMeasure (μΩ (n := n) p0) :=
      μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le
    have : MeasureTheory.IsFiniteMeasure (μΩ (n := n) p0) :=
      MeasureTheory.isFiniteMeasure_of_isProbabilityMeasure (μΩ (n := n) p0)

    have hx_meas : MeasureTheory.AEStronglyMeasurable x (μΩ (n := n) p0) := by
      have : Measurable x := by
        simpa [x, Z] using (measurable_replaceOn (n := n) (p0 := p0) (s := s) (i := k))
      exact this.aestronglyMeasurable
    have ha_meas : MeasureTheory.AEStronglyMeasurable a (μΩ (n := n) p0) := by
      simpa [a, Z] using aestronglyMeasurable_eval_replaceOn (n := n) (p0 := p0) (s := s) A
    have hb_meas : MeasureTheory.AEStronglyMeasurable b (μΩ (n := n) p0) := by
      simpa [b, Z] using aestronglyMeasurable_eval_replaceOn (n := n) (p0 := p0) (s := s) B

    -- Integrability of `a^4`, `b^4`, `x^4`.
    have ha4_int : MeasureTheory.Integrable (fun ω : Ω n => (a ω) ^ (4 : ℕ)) (μΩ (n := n) p0) := by
      simpa [a, Z, μΩ] using
        (integrable_eval_replaceOn_pow_four (n := n) (p0 := p0) hp0 hp1 (s := s) (q := A))
    have hb4_int : MeasureTheory.Integrable (fun ω : Ω n => (b ω) ^ (4 : ℕ)) (μΩ (n := n) p0) := by
      simpa [b, Z, μΩ] using
        (integrable_eval_replaceOn_pow_four (n := n) (p0 := p0) hp0 hp1 (s := s) (q := B))
    have hx4_int : MeasureTheory.Integrable (fun ω : Ω n => (x ω) ^ (4 : ℕ)) (μΩ (n := n) p0) := by
      have hx_abs4_int :
          MeasureTheory.Integrable (fun ω : Ω n => |x ω| ^ (4 : ℕ)) (μΩ (n := n) p0) := by
        simpa [x, Z, μΩ] using
          (integrable_abs_pow_replaceOn_coord (n := n) (p0 := p0) hp0 hp1 (s := s) (k := k) (m := 4))
      refine hx_abs4_int.congr ?_
      filter_upwards with ω
      simp [abs_pow_four_eq_pow_four]

    -- Cauchy–Schwarz gives integrability of `a²b²`.
    have ha2b2_int :
        MeasureTheory.Integrable (fun ω : Ω n => (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ)) (μΩ (n := n) p0) := by
      have hf_meas :
          MeasureTheory.AEStronglyMeasurable (fun ω : Ω n => (a ω) ^ (2 : ℕ)) (μΩ (n := n) p0) := by
        simpa [Pi.pow_def] using (ha_meas.pow 2)
      have hg_meas :
          MeasureTheory.AEStronglyMeasurable (fun ω : Ω n => (b ω) ^ (2 : ℕ)) (μΩ (n := n) p0) := by
        simpa [Pi.pow_def] using (hb_meas.pow 2)
      have hf_sq :
          MeasureTheory.Integrable (fun ω : Ω n => ((a ω) ^ (2 : ℕ)) ^ (2 : ℕ)) (μΩ (n := n) p0) := by
        convert ha4_int using 1 with ω
        ring_nf
      have hg_sq :
          MeasureTheory.Integrable (fun ω : Ω n => ((b ω) ^ (2 : ℕ)) ^ (2 : ℕ)) (μΩ (n := n) p0) := by
        convert hb4_int using 1 with ω
        ring_nf
      simpa [mul_assoc] using
        (MeasureTheory.integrable_mul_of_integrable_sq (μ := (μΩ (n := n) p0))
          hf_meas hg_meas hf_sq hg_sq)

    -- Integrability of the mixed terms required by the one-coordinate lemma.
    have hx2_int : MeasureTheory.Integrable (fun ω : Ω n => (x ω) ^ (2 : ℕ)) (μΩ (n := n) p0) := by
      exact MeasureTheory.integrable_pow_two_of_integrable_pow_four (μ := (μΩ (n := n) p0))
        (by simpa using (hx_meas.pow 1)) hx4_int
    have ha2_int : MeasureTheory.Integrable (fun ω : Ω n => (a ω) ^ (2 : ℕ)) (μΩ (n := n) p0) := by
      exact MeasureTheory.integrable_pow_two_of_integrable_pow_four (μ := (μΩ (n := n) p0))
        (by simpa using (ha_meas.pow 1)) ha4_int
    have hb2_int : MeasureTheory.Integrable (fun ω : Ω n => (b ω) ^ (2 : ℕ)) (μΩ (n := n) p0) := by
      exact MeasureTheory.integrable_pow_two_of_integrable_pow_four (μ := (μΩ (n := n) p0))
        (by simpa using (hb_meas.pow 1)) hb4_int

    have hA2B2X2_int :
        MeasureTheory.Integrable (fun ω : Ω n => (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) * (x ω) ^ (2 : ℕ)) (μΩ (n := n) p0) := by
      -- Independence gives integrability of the product with `x²`.
      have hInd2 :
          ProbabilityTheory.IndepFun (fun ω : Ω n => (x ω) ^ (2 : ℕ))
            (fun ω : Ω n => (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ)) (μΩ (n := n) p0) := by
        have hpow2 : Measurable (fun t : ℝ => t ^ (2 : ℕ)) := by fun_prop
        have hφ : Measurable (fun p : ℝ × ℝ => (p.1 ^ (2 : ℕ)) * (p.2 ^ (2 : ℕ))) := by fun_prop
        -- `x` is independent of `(a, b)`; compose.
        have h0 := ProbabilityTheory.IndepFun.comp (μ := (μΩ (n := n) p0)) hind' hpow2 hφ
        simpa [Pi.pow_def, Function.comp_def] using h0
      have hx2_meas : MeasureTheory.AEStronglyMeasurable (fun ω : Ω n => (x ω) ^ (2 : ℕ)) (μΩ (n := n) p0) := by
        simpa [Pi.pow_def] using (hx_meas.pow 2)
      have hab_meas :
          MeasureTheory.AEStronglyMeasurable (fun ω : Ω n => (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ)) (μΩ (n := n) p0) := by
        fun_prop
      have hab_int : MeasureTheory.Integrable (fun ω : Ω n => (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ)) (μΩ (n := n) p0) := ha2b2_int
      have hx2_int' : MeasureTheory.Integrable (fun ω : Ω n => (x ω) ^ (2 : ℕ)) (μΩ (n := n) p0) := hx2_int
      have hmul_int :
          MeasureTheory.Integrable (fun ω : Ω n =>
            (x ω) ^ (2 : ℕ) * ((a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ))) (μΩ (n := n) p0) :=
        ProbabilityTheory.IndepFun.integrable_mul (μ := (μΩ (n := n) p0))
          hInd2 hx2_int' hab_int
      refine hmul_int.congr ?_
      filter_upwards with ω
      ring

    have hA3B_int : MeasureTheory.Integrable (fun ω : Ω n => (a ω) ^ (3 : ℕ) * (b ω)) (μΩ (n := n) p0) := by
      -- `(a^2) * (a*b)` with squares `a^4` and `a^2*b^2`.
      have hf_meas :
          MeasureTheory.AEStronglyMeasurable (fun ω : Ω n => (a ω) ^ (2 : ℕ)) (μΩ (n := n) p0) := by
        simpa [Pi.pow_def] using (ha_meas.pow 2)
      have hg_meas :
          MeasureTheory.AEStronglyMeasurable (fun ω : Ω n => (a ω) * (b ω)) (μΩ (n := n) p0) := by
        fun_prop
      have hf_sq :
          MeasureTheory.Integrable (fun ω : Ω n => ((a ω) ^ (2 : ℕ)) ^ (2 : ℕ)) (μΩ (n := n) p0) := by
        convert ha4_int using 1 with ω
        ring_nf
      have hg_sq :
          MeasureTheory.Integrable (fun ω : Ω n => ((a ω) * (b ω)) ^ (2 : ℕ)) (μΩ (n := n) p0) := by
        -- `((a*b)^2) = a^2*b^2`.
        have : (fun ω : Ω n => ((a ω) * (b ω)) ^ (2 : ℕ))
            = (fun ω : Ω n => (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ)) := by
          funext ω
          ring_nf
        simpa [this] using ha2b2_int
      have hmul :
          MeasureTheory.Integrable (fun ω : Ω n => ((a ω) ^ (2 : ℕ)) * ((a ω) * (b ω))) (μΩ (n := n) p0) :=
        MeasureTheory.integrable_mul_of_integrable_sq (μ := (μΩ (n := n) p0))
          hf_meas hg_meas hf_sq hg_sq
      refine hmul.congr ?_
      filter_upwards with ω
      ring

    have hAX_int :
        MeasureTheory.Integrable (fun ω : Ω n => (a ω) ^ (3 : ℕ) * (b ω) * (x ω)) (μΩ (n := n) p0) := by
      -- Use independence: `x` is independent of `a^3*b`.
      have hInd1 :
          ProbabilityTheory.IndepFun x (fun ω : Ω n => (a ω) ^ (3 : ℕ) * (b ω)) (μΩ (n := n) p0) := by
        have hφ : Measurable (fun p : ℝ × ℝ => p.1 ^ (3 : ℕ) * p.2) := by fun_prop
        simpa [Function.comp_def] using
          (ProbabilityTheory.IndepFun.comp (μ := (μΩ (n := n) p0)) hind' measurable_id hφ)
      have hx_int : MeasureTheory.Integrable x (μΩ (n := n) p0) :=
        MeasureTheory.integrable_of_integrable_sq (μ := (μΩ (n := n) p0)) hx_meas (by
          simpa [pow_two] using hx2_int)
      have h := ProbabilityTheory.IndepFun.integrable_mul (μ := (μΩ (n := n) p0))
        hInd1 hx_int (by
          exact hA3B_int)
      refine h.congr ?_
      filter_upwards with ω
      simp only [Pi.mul_apply, mul_assoc, mul_comm]

    have hAB3_int :
        MeasureTheory.Integrable (fun ω : Ω n => (a ω) * (b ω) ^ (3 : ℕ)) (μΩ (n := n) p0) := by
      -- `(a*b) * (b^2)` with squares `a^2*b^2` and `b^4`.
      have hf_meas :
          MeasureTheory.AEStronglyMeasurable (fun ω : Ω n => (a ω) * (b ω)) (μΩ (n := n) p0) := by
        fun_prop
      have hg_meas :
          MeasureTheory.AEStronglyMeasurable (fun ω : Ω n => (b ω) ^ (2 : ℕ)) (μΩ (n := n) p0) := by
        fun_prop
      have hf_sq :
          MeasureTheory.Integrable (fun ω : Ω n => ((a ω) * (b ω)) ^ (2 : ℕ)) (μΩ (n := n) p0) := by
        have : (fun ω : Ω n => ((a ω) * (b ω)) ^ (2 : ℕ))
            = (fun ω : Ω n => (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ)) := by
          funext ω
          ring_nf
        simpa [this] using ha2b2_int
      have hg_sq :
          MeasureTheory.Integrable (fun ω : Ω n => ((b ω) ^ (2 : ℕ)) ^ (2 : ℕ)) (μΩ (n := n) p0) := by
        convert hb4_int using 1 with ω
        ring_nf
      have hmul :
          MeasureTheory.Integrable (fun ω : Ω n => ((a ω) * (b ω)) * ((b ω) ^ (2 : ℕ))) (μΩ (n := n) p0) :=
        MeasureTheory.integrable_mul_of_integrable_sq (μ := (μΩ (n := n) p0))
          hf_meas hg_meas hf_sq hg_sq
      refine hmul.congr ?_
      filter_upwards with ω
      ring

    have hx3_int : MeasureTheory.Integrable (fun ω : Ω n => (x ω) ^ (3 : ℕ)) (μΩ (n := n) p0) := by
      have hx_abs4 : MeasureTheory.Integrable (fun ω : Ω n => |x ω| ^ (4 : ℕ)) (μΩ (n := n) p0) := by
        simpa [x, Z, μΩ] using
          (integrable_abs_pow_replaceOn_coord (n := n) (p0 := p0) hp0 hp1 (s := s) (k := k) (m := 4))
      have hsum :
          MeasureTheory.Integrable (fun ω : Ω n => (1 : ℝ) + |x ω| ^ (4 : ℕ)) (μΩ (n := n) p0) :=
        (MeasureTheory.integrable_const (μ := (μΩ (n := n) p0)) (c := (1 : ℝ))).add hx_abs4
      have hx3_meas :
          MeasureTheory.AEStronglyMeasurable (fun ω : Ω n => (x ω) ^ (3 : ℕ)) (μΩ (n := n) p0) :=
        hx_meas.pow 3
      refine MeasureTheory.Integrable.mono' hsum hx3_meas ?_
      filter_upwards with ω
      have hineq : |x ω| ^ (3 : ℕ) ≤ (1 : ℝ) + |x ω| ^ (4 : ℕ) := by
        by_cases hle : |x ω| ≤ 1
        ·
          have hu : 0 ≤ |x ω| := abs_nonneg (x ω)
          have hx2_le_one : |x ω| ^ (2 : ℕ) ≤ 1 := by
            -- Square both sides of `|x| ≤ 1` (both sides are nonnegative).
            have hmul : |x ω| * |x ω| ≤ (1 : ℝ) * 1 :=
              mul_le_mul hle hle hu (by norm_num)
            simpa [pow_two] using hmul
          have hx3_le : |x ω| ^ (3 : ℕ) ≤ 1 := by
            -- `|x|^3 = |x|^2 * |x| ≤ 1 * |x| ≤ 1`.
            have hx3_le_abs : |x ω| ^ (3 : ℕ) ≤ |x ω| := by
              have : |x ω| ^ (3 : ℕ) = (|x ω| ^ (2 : ℕ)) * |x ω| := by
                ring_nf
              have hmul : (|x ω| ^ (2 : ℕ)) * |x ω| ≤ 1 * |x ω| :=
                mul_le_mul_of_nonneg_right hx2_le_one hu
              simpa [this] using hmul
            exact le_trans hx3_le_abs hle
          have hpow_nonneg : 0 ≤ |x ω| ^ (4 : ℕ) := by positivity
          exact le_trans hx3_le (le_add_of_nonneg_right hpow_nonneg)
        ·
          have hgt : 1 < |x ω| := lt_of_not_ge hle
          have hpow3 : 1 ≤ |x ω| ^ (3 : ℕ) := one_le_pow₀ (le_of_lt hgt)
          have hpow4 : |x ω| ≤ |x ω| ^ (4 : ℕ) := by
            calc
              |x ω| = |x ω| * 1 := by ring
              _ ≤ |x ω| * (|x ω| ^ (3 : ℕ)) := by
                exact mul_le_mul_of_nonneg_left hpow3 (abs_nonneg _)
              _ = |x ω| ^ (4 : ℕ) := by ring
          nlinarith [hpow4]
      have hnorm : ‖(x ω) ^ (3 : ℕ)‖ = |x ω| ^ (3 : ℕ) := by
        simp only [norm_pow, norm_eq_abs]
      simpa [hnorm] using hineq

    have hAB3X3_int :
        MeasureTheory.Integrable (fun ω : Ω n => (a ω) * (b ω) ^ (3 : ℕ) * (x ω) ^ (3 : ℕ)) (μΩ (n := n) p0) := by
      -- Use independence between `x^3` and `a*b^3`.
      have hInd3 :
          ProbabilityTheory.IndepFun (fun ω : Ω n => (x ω) ^ (3 : ℕ))
            (fun ω : Ω n => (a ω) * (b ω) ^ (3 : ℕ)) (μΩ (n := n) p0) := by
        have hpow3 : Measurable (fun t : ℝ => t ^ (3 : ℕ)) := by fun_prop
        have hφ : Measurable (fun p : ℝ × ℝ => p.1 * (p.2 ^ (3 : ℕ))) := by fun_prop
        have h0 := ProbabilityTheory.IndepFun.comp (μ := (μΩ (n := n) p0)) hind' hpow3 hφ
        simpa [Pi.pow_def, Function.comp_def] using h0
      have hx3_meas : MeasureTheory.AEStronglyMeasurable (fun ω : Ω n => (x ω) ^ (3 : ℕ)) (μΩ (n := n) p0) := by
        simpa [Pi.pow_def] using (hx_meas.pow 3)
      have hab3_meas : MeasureTheory.AEStronglyMeasurable (fun ω : Ω n => (a ω) * (b ω) ^ (3 : ℕ)) (μΩ (n := n) p0) := by
        fun_prop
      have hmul_int :
          MeasureTheory.Integrable (fun ω : Ω n => (x ω) ^ (3 : ℕ) * ((a ω) * (b ω) ^ (3 : ℕ))) (μΩ (n := n) p0) :=
        ProbabilityTheory.IndepFun.integrable_mul (μ := (μΩ (n := n) p0))
          hInd3 hx3_int hAB3_int
      refine hmul_int.congr ?_
      filter_upwards with ω
      ring

    have hB4X4_int :
        MeasureTheory.Integrable (fun ω : Ω n => (b ω) ^ (4 : ℕ) * (x ω) ^ (4 : ℕ)) (μΩ (n := n) p0) := by
      have hInd4 :
          ProbabilityTheory.IndepFun (fun ω : Ω n => (x ω) ^ (4 : ℕ))
            (fun ω : Ω n => (b ω) ^ (4 : ℕ)) (μΩ (n := n) p0) := by
        have hpow4 : Measurable (fun t : ℝ => t ^ (4 : ℕ)) := by fun_prop
        have hφ : Measurable (fun p : ℝ × ℝ => (p.2) ^ (4 : ℕ)) := by fun_prop
        have h0 := ProbabilityTheory.IndepFun.comp (μ := (μΩ (n := n) p0)) hind' hpow4 hφ
        simpa [Pi.pow_def, Function.comp_def] using h0
      have hx4_meas : MeasureTheory.AEStronglyMeasurable (fun ω : Ω n => (x ω) ^ (4 : ℕ)) (μΩ (n := n) p0) := by
        simpa [Pi.pow_def] using (hx_meas.pow 4)
      have hb4_meas : MeasureTheory.AEStronglyMeasurable (fun ω : Ω n => (b ω) ^ (4 : ℕ)) (μΩ (n := n) p0) := by
        simpa [Pi.pow_def] using (hb_meas.pow 4)
      have hb4_int' : MeasureTheory.Integrable (fun ω : Ω n => (b ω) ^ (4 : ℕ)) (μΩ (n := n) p0) := hb4_int
      have hx4_int' : MeasureTheory.Integrable (fun ω : Ω n => (x ω) ^ (4 : ℕ)) (μΩ (n := n) p0) := hx4_int
      have hmul_int :
          MeasureTheory.Integrable (fun ω : Ω n => (x ω) ^ (4 : ℕ) * ((b ω) ^ (4 : ℕ))) (μΩ (n := n) p0) :=
        ProbabilityTheory.IndepFun.integrable_mul (μ := (μΩ (n := n) p0))
          hInd4 hx4_int' hb4_int'
      refine hmul_int.congr ?_
      filter_upwards with ω
      ring

    -- Moments of the coordinate `x`: mean `0`, variance `1`, and the bounds `m₃`, `m₄`.
    have hX0 : (∫ ω : Ω n, x ω ∂(μΩ (n := n) p0)) = 0 := by
      simpa [x, Z] using integral_replaceOn_coord_eq_zero (n := n) (p0 := p0) hp0 hp1 s k
    have hX2 : (∫ ω : Ω n, (x ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0)) = 1 := by
      simpa [x, Z] using integral_replaceOn_coord_sq_eq_one (n := n) (p0 := p0) hp0 hp1 s k
    have hX3_abs :
        |(∫ ω : Ω n, (x ω) ^ (3 : ℕ) ∂(μΩ (n := n) p0))| ≤ replaceOnThirdMomentBound p0 := by
      -- Gaussian case is `0`, otherwise use the cube bound.
      by_cases hk : k ∈ s
      ·
        have hx' : x = fun ω : Ω n => (ω k).2 := by
          funext ω
          simp [x, Z, LindebergTelescope.replaceOn, hk, Y]
        have hx3 : (∫ ω : Ω n, (x ω) ^ (3 : ℕ) ∂(μΩ (n := n) p0)) = 0 := by
          simpa [hx', μΩ] using integral_gaussCoord_pow_three_eq_zero (n := n) (p0 := p0) hp0.le hp1.le k
        have : 0 ≤ replaceOnThirdMomentBound p0 := replaceOnThirdMomentBound_nonneg (p := p0)
        simp [hx3, this]
      ·
        have := abs_integral_replaceOn_pow_three_le (n := n) (p0 := p0) hp0 hp1 (s := s) (k := k)
        simpa [x, Z, replaceOnThirdMomentBound, μΩ] using this
    have hX4 :
        (∫ ω : Ω n, (x ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0)) ≤ replaceOnFourthMomentBound p0 := by
      simpa [x, Z, replaceOnFourthMomentBound, μΩ] using
        integral_replaceOn_pow_four_le_max (n := n) (p0 := p0) hp0 hp1 (s := s) k

    -- Apply the one-coordinate core lemma.
    have hstep :
        (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
          ≤
        (∫ ω : Ω n, ((a ω) ^ (2 : ℕ) + (replaceOnK p0) * (b ω) ^ (2 : ℕ)) ^ (2 : ℕ) ∂(μΩ (n := n) p0)) := by
      have hLHS :
          (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
            =
          (∫ ω : Ω n, |a ω + x ω * b ω| ^ (4 : ℕ) ∂(μΩ (n := n) p0)) := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards with ω
        rw [hsplit_eval ω]
        simp [abs_pow_four_eq_pow_four]
      rw [hLHS]
      exact integral_abs_add_mul_pow_four_le_integral_sq_add_K_mul_sq_core
        (n := n) (μ := (μΩ (n := n) p0))
        (A := a) (B := b) (X := x)
        (m3 := replaceOnThirdMomentBound p0)
        (m4 := replaceOnFourthMomentBound p0)
        (K := replaceOnK p0)
        hind' ha_meas hb_meas hx_meas
        (hAX_int := by simpa [mul_assoc] using hAX_int)
        (hA2B2_int := ha2b2_int)
        (hA2B2X2_int := by simpa [mul_assoc] using hA2B2X2_int)
        (hAB3X3_int := by simpa [mul_assoc] using hAB3X3_int)
        (hB4X4_int := by simpa [mul_assoc] using hB4X4_int)
        hX0 hX2 hX3_abs hX4
        (replaceOnK_satisfies_hK3 (p := p0))
        (replaceOnK_satisfies_hK4 (p := p0))
        ha4_int hb4_int

    -- Expand the RHS square and bound the cross term by Cauchy–Schwarz.
    have hsq :
        (∫ ω : Ω n, ((a ω) ^ (2 : ℕ) + (replaceOnK p0) * (b ω) ^ (2 : ℕ)) ^ (2 : ℕ) ∂(μΩ (n := n) p0))
          =
        (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
          +
        (2 * replaceOnK p0) * (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0))
          +
        ((replaceOnK p0) ^ (2 : ℕ)) * (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0)) := by
      have hsquare :
          (fun ω => ((a ω) ^ (2 : ℕ) + (replaceOnK p0) * (b ω) ^ (2 : ℕ)) ^ (2 : ℕ))
            =
          (fun ω =>
            (a ω) ^ (4 : ℕ)
              + (2 * replaceOnK p0) * ((a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ))
              + ((replaceOnK p0) ^ (2 : ℕ)) * (b ω) ^ (4 : ℕ)) := by
        funext ω
        ring_nf
      have h0 :
          (∫ ω : Ω n, ((a ω) ^ (2 : ℕ) + (replaceOnK p0) * (b ω) ^ (2 : ℕ)) ^ (2 : ℕ) ∂(μΩ (n := n) p0))
            =
          ∫ ω : Ω n,
            (a ω) ^ (4 : ℕ)
              + (2 * replaceOnK p0) * ((a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ))
              + ((replaceOnK p0) ^ (2 : ℕ)) * (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0) := by
        simp [hsquare]
      rw [h0]
      have hcross_int :
          MeasureTheory.Integrable
            (fun ω : Ω n => (2 * replaceOnK p0) * ((a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ))) (μΩ (n := n) p0) :=
        ha2b2_int.const_mul (2 * replaceOnK p0)
      have hb4_int' :
          MeasureTheory.Integrable (fun ω : Ω n => ((replaceOnK p0) ^ (2 : ℕ)) * (b ω) ^ (4 : ℕ)) (μΩ (n := n) p0) :=
        hb4_int.const_mul ((replaceOnK p0) ^ (2 : ℕ))
      have hsumAB :
          MeasureTheory.Integrable (fun ω : Ω n => (a ω) ^ (4 : ℕ) + (2 * replaceOnK p0) * ((a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ))) (μΩ (n := n) p0) :=
        ha4_int.add hcross_int
      have hI1 :
          (∫ ω : Ω n,
              (a ω) ^ (4 : ℕ) + (2 * replaceOnK p0) * ((a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ))
                + ((replaceOnK p0) ^ (2 : ℕ)) * (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
            =
          (∫ ω : Ω n,
              (a ω) ^ (4 : ℕ) + (2 * replaceOnK p0) * ((a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ)) ∂(μΩ (n := n) p0))
            +
          (∫ ω : Ω n, ((replaceOnK p0) ^ (2 : ℕ)) * (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0)) := by
        simpa [MeasureTheory.integral_add, add_assoc] using
          (MeasureTheory.integral_add (μ := (μΩ (n := n) p0))
            (f := fun ω : Ω n =>
              (a ω) ^ (4 : ℕ) + (2 * replaceOnK p0) * ((a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ)))
            (g := fun ω : Ω n => ((replaceOnK p0) ^ (2 : ℕ)) * (b ω) ^ (4 : ℕ))
            hsumAB hb4_int')
      rw [hI1]
      have hI2 :
          (∫ ω : Ω n,
              (a ω) ^ (4 : ℕ) + (2 * replaceOnK p0) * ((a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ)) ∂(μΩ (n := n) p0))
            =
          (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
            +
          (∫ ω : Ω n, (2 * replaceOnK p0) * ((a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ)) ∂(μΩ (n := n) p0)) := by
        simp [MeasureTheory.integral_add, ha4_int, hcross_int]
      rw [hI2]
      have hIcross :
          (∫ ω : Ω n,
                (2 : ℝ) * (replaceOnK p0 * ((a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ))) ∂(μΩ (n := n) p0))
            =
          (2 : ℝ) *
              (replaceOnK p0 * (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0))) := by
        calc
          (∫ ω : Ω n,
                (2 : ℝ) * (replaceOnK p0 * ((a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ))) ∂(μΩ (n := n) p0))
              =
            (2 : ℝ) *
              (∫ ω : Ω n, replaceOnK p0 * ((a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ)) ∂(μΩ (n := n) p0)) := by
              simpa using
                (MeasureTheory.integral_const_mul (μ := (μΩ (n := n) p0)) (2 : ℝ)
                  (fun ω : Ω n => replaceOnK p0 * ((a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ))))
          _ =
            (2 : ℝ) *
              (replaceOnK p0 *
                (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0))) := by
              have hIK :
                  (∫ ω : Ω n, replaceOnK p0 * ((a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ)) ∂(μΩ (n := n) p0))
                    =
                  replaceOnK p0 *
                    (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0)) := by
                simpa using
                  (MeasureTheory.integral_const_mul (μ := (μΩ (n := n) p0)) (replaceOnK p0)
                    (fun ω : Ω n => (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ)))
              simp [hIK]
      have hIb4 :
          (∫ ω : Ω n, ((replaceOnK p0) ^ (2 : ℕ)) * (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
            =
          ((replaceOnK p0) ^ (2 : ℕ)) * (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0)) := by
        simpa using
          (MeasureTheory.integral_const_mul (μ := (μΩ (n := n) p0)) ((replaceOnK p0) ^ (2 : ℕ))
            (fun ω : Ω n => (b ω) ^ (4 : ℕ)))
      simp [hIcross, hIb4, add_assoc, mul_assoc]

    have hcs :
        (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0))
          ≤
        Real.sqrt (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0)) *
          Real.sqrt (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0)) := by
      -- Cauchy–Schwarz on `a²` and `b²`.
      have hf_meas :
          MeasureTheory.AEStronglyMeasurable (fun ω : Ω n => (a ω) ^ (2 : ℕ)) (μΩ (n := n) p0) := by
        simpa [Pi.pow_def] using (ha_meas.pow 2)
      have hg_meas :
          MeasureTheory.AEStronglyMeasurable (fun ω : Ω n => (b ω) ^ (2 : ℕ)) (μΩ (n := n) p0) := by
        simpa [Pi.pow_def] using (hb_meas.pow 2)
      have hf_sq :
          MeasureTheory.Integrable (fun ω : Ω n => ((a ω) ^ (2 : ℕ)) ^ (2 : ℕ)) (μΩ (n := n) p0) := by
        convert ha4_int using 1 with ω
        ring_nf
      have hg_sq :
          MeasureTheory.Integrable (fun ω : Ω n => ((b ω) ^ (2 : ℕ)) ^ (2 : ℕ)) (μΩ (n := n) p0) := by
        convert hb4_int using 1 with ω
        ring_nf
      have h0 :=
        integral_abs_mul_le_sqrt_mul_sqrt_local
          (μ := (μΩ (n := n) p0))
          (f := fun ω : Ω n => (a ω) ^ (2 : ℕ))
          (g := fun ω : Ω n => (b ω) ^ (2 : ℕ))
          hf_meas hg_meas hf_sq hg_sq
      -- Remove the absolute values: the integrand is nonnegative.
      have hnonneg : ∀ ω, 0 ≤ (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) := by
        intro ω
        positivity
      have h0' :
          (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0))
            ≤
          Real.sqrt (∫ ω : Ω n, ((a ω) ^ (2 : ℕ)) ^ (2 : ℕ) ∂(μΩ (n := n) p0)) *
            Real.sqrt (∫ ω : Ω n, ((b ω) ^ (2 : ℕ)) ^ (2 : ℕ) ∂(μΩ (n := n) p0)) := by
        simpa [abs_of_nonneg (hnonneg _)] using h0
      have hia :
          (∫ ω : Ω n, ((a ω) ^ (2 : ℕ)) ^ (2 : ℕ) ∂(μΩ (n := n) p0))
            =
          (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0)) := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards with ω
        simpa using (pow_mul (a ω) 2 2).symm
      have hib :
          (∫ ω : Ω n, ((b ω) ^ (2 : ℕ)) ^ (2 : ℕ) ∂(μΩ (n := n) p0))
            =
          (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0)) := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards with ω
        simpa using (pow_mul (b ω) 2 2).symm
      simpa [hia, hib] using h0'

    -- The induction hypotheses bound `∫ a⁴` and `∫ b⁴`.
    have hA4' :
        (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
          ≤
        (((replaceOnK p0) ^ (2 : ℕ)) ^ d) *
          (∫ ω : Ω n, (a ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0)) ^ (2 : ℕ) := by
      simpa [a, Z] using hA4
    have hB4' :
        (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
          ≤
        (((replaceOnK p0) ^ (2 : ℕ)) ^ (Nat.pred d)) *
          (∫ ω : Ω n, (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0)) ^ (2 : ℕ) := by
      simpa [b, Z] using hB4
    have hsqrtA :
        Real.sqrt (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
          ≤
        (replaceOnK p0) ^ d * (∫ ω : Ω n, (a ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0)) := by
      have hk0 : 0 ≤ replaceOnK p0 :=
        le_trans (by norm_num) (one_le_replaceOnK (p0 := p0))
      simpa using sqrt_bound_of_fourth_le_pow_mul_sq
        (μ := (μΩ (n := n) p0)) (K := replaceOnK p0) hk0 d a hA4'
    have hsqrtB :
        Real.sqrt (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
          ≤
        (replaceOnK p0) ^ (Nat.pred d) * (∫ ω : Ω n, (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0)) := by
      have hk0 : 0 ≤ replaceOnK p0 :=
        le_trans (by norm_num) (one_le_replaceOnK (p0 := p0))
      simpa using sqrt_bound_of_fourth_le_pow_mul_sq
        (μ := (μΩ (n := n) p0)) (K := replaceOnK p0) hk0 (Nat.pred d) b hB4'

    have hI2_split :
        (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (2 : ℕ) ∂(μΩ (n := n) p0))
          =
        (∫ ω : Ω n, (a ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0))
          +
        (∫ ω : Ω n, (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0)) := by
      have hsplit :=
        integral_eval_sq_split_replaceOn (n := n) (p0 := p0) hp0 hp1 q k s
      simpa [a, b, Z, A, B] using hsplit

    -- Combine: `L⁴(q) ≤ (K²)^d · L²(q)²`.
    have hmain :
        (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
          ≤
        (((replaceOnK p0) ^ (2 : ℕ)) ^ d) *
          (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (2 : ℕ) ∂(μΩ (n := n) p0)) ^ (2 : ℕ) := by
      -- The one-coordinate step, then Cauchy–Schwarz and the induction hypotheses.
      have hstep' : (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
          ≤
        (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
          +
        (2 * replaceOnK p0) * (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0))
          +
        ((replaceOnK p0) ^ (2 : ℕ)) * (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0)) := by
        have := le_trans hstep (le_of_eq hsq)
        simpa [add_assoc] using this
      cases d with
      | zero =>
          have hb2_zero :
              (∫ ω : Ω n, (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0)) = 0 := by
            simpa [b, B, Z] using
              integral_eval_polySplitB_replaceOn_pow_two_eq_zero_of_hasDegreeAtMost_zero
                (n := n) (p0 := p0) (q := q) (k := k) hdeg s
          have hb4_zero :
              (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0)) = 0 := by
            simpa [b, B, Z] using
              integral_eval_polySplitB_replaceOn_pow_four_eq_zero_of_hasDegreeAtMost_zero
                (n := n) (p0 := p0) (q := q) (k := k) hdeg s
          have hb_point : ∀ ω : Ω n, b ω = 0 := by
            intro ω
            dsimp [b, B, Z]
            exact eval_polySplitBPoly_eq_zero_of_hasDegreeAtMost_zero (n := n) q k hdeg
              (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)
          have hcross_zero :
              (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0)) = 0 := by
            have hfun :
                (fun ω : Ω n => (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ)) = fun _ : Ω n => (0 : ℝ) := by
              funext ω
              simp [hb_point ω]
            rw [hfun]
            simp
          have hq4_le :
              (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
                ≤
              (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0)) := by
            have htail0 :
                (2 * replaceOnK p0) * (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0))
                  +
                ((replaceOnK p0) ^ (2 : ℕ)) * (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
                  = 0 := by
              simp [hcross_zero, hb4_zero]
            calc
              (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
                  ≤
                (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
                  +
                (2 * replaceOnK p0) * (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0))
                  +
                ((replaceOnK p0) ^ (2 : ℕ)) * (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0)) := hstep'
              _ = (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0)) := by
                    have hassoc :
                        (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
                          +
                        (2 * replaceOnK p0) *
                            (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0))
                          +
                        ((replaceOnK p0) ^ (2 : ℕ)) *
                            (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
                          =
                        (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
                          +
                        ((2 * replaceOnK p0) *
                            (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0))
                          +
                          ((replaceOnK p0) ^ (2 : ℕ)) *
                            (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0))) := by
                      ring
                    rw [hassoc]
                    simp [htail0]
          have hI2q :
              (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (2 : ℕ) ∂(μΩ (n := n) p0))
                =
              (∫ ω : Ω n, (a ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0)) := by
            calc
              (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (2 : ℕ) ∂(μΩ (n := n) p0))
                  =
                (∫ ω : Ω n, (a ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0))
                  + (∫ ω : Ω n, (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0)) := hI2_split
              _ = (∫ ω : Ω n, (a ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0)) := by
                    simp [hb2_zero]
          calc
            (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
                ≤
              (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0)) := hq4_le
            _ ≤
              (((replaceOnK p0) ^ (2 : ℕ)) ^ (0 : ℕ)) *
                (∫ ω : Ω n, (a ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0)) ^ (2 : ℕ) := by
                  simpa using hA4'
            _ =
              (((replaceOnK p0) ^ (2 : ℕ)) ^ (0 : ℕ)) *
                (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (2 : ℕ) ∂(μΩ (n := n) p0)) ^ (2 : ℕ) := by
                  rw [hI2q]
      | succ d =>
          set Ia : ℝ := ∫ ω : Ω n, (a ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0)
          set Ib : ℝ := ∫ ω : Ω n, (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0)
          have hk0 : 0 ≤ replaceOnK p0 := le_trans (by norm_num) (one_le_replaceOnK (p0 := p0))
          have hIa_nonneg : 0 ≤ Ia := by
            dsimp [Ia]
            refine MeasureTheory.integral_nonneg ?_
            intro ω
            positivity
          have hIb_nonneg : 0 ≤ Ib := by
            dsimp [Ib]
            refine MeasureTheory.integral_nonneg ?_
            intro ω
            positivity
          have hsqrtB' :
              Real.sqrt (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
                ≤
              (replaceOnK p0) ^ d * Ib := by
            simpa [Nat.pred_succ, Ib] using hsqrtB
          have hcrossBase :
              (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0))
                ≤
              (((replaceOnK p0) ^ (Nat.succ d)) * Ia) * (((replaceOnK p0) ^ d) * Ib) := by
            have h1 :
                Real.sqrt (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0)) *
                    Real.sqrt (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
                  ≤
                (((replaceOnK p0) ^ (Nat.succ d)) * Ia) *
                    Real.sqrt (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0)) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
              simpa [Ia] using hsqrtA
            have hleft_nonneg : 0 ≤ ((replaceOnK p0) ^ (Nat.succ d)) * Ia :=
              mul_nonneg (pow_nonneg hk0 _) hIa_nonneg
            have h2 :
                (((replaceOnK p0) ^ (Nat.succ d)) * Ia) *
                    Real.sqrt (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
                  ≤
                (((replaceOnK p0) ^ (Nat.succ d)) * Ia) * (((replaceOnK p0) ^ d) * Ib) := by
              exact mul_le_mul_of_nonneg_left hsqrtB' hleft_nonneg
            exact le_trans (le_trans hcs h1) h2
          have hcross :
              (2 * replaceOnK p0) *
                  (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0))
                ≤
              2 * (((replaceOnK p0) ^ (2 : ℕ)) ^ (Nat.succ d)) * Ia * Ib := by
            have h2k_nonneg : 0 ≤ 2 * replaceOnK p0 := mul_nonneg (by norm_num) hk0
            have hmul :
                (2 * replaceOnK p0) *
                    (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0))
                  ≤
                (2 * replaceOnK p0) *
                    ((((replaceOnK p0) ^ (Nat.succ d)) * Ia) * (((replaceOnK p0) ^ d) * Ib)) := by
              exact mul_le_mul_of_nonneg_left hcrossBase h2k_nonneg
            have hconst' :
                (2 * replaceOnK p0) *
                    ((((replaceOnK p0) ^ (Nat.succ d)) * Ia) * (((replaceOnK p0) ^ d) * Ib))
                  =
                2 * (((replaceOnK p0) ^ (2 : ℕ)) ^ (Nat.succ d)) * Ia * Ib := by
              -- Algebra on powers of `K`.
              set K : ℝ := replaceOnK p0
              have hpow_add : K ^ (Nat.succ d) * K ^ d = K ^ (Nat.succ d + d) := by
                simp [pow_add]
              have hpow_succ' : K ^ (Nat.succ d + d) * K = K ^ (Nat.succ d + d + 1) := by
                simp [pow_succ]
              have hexp : Nat.succ d + d + 1 = 2 * Nat.succ d := by
                omega
              calc
                (2 * replaceOnK p0) *
                    ((((replaceOnK p0) ^ (Nat.succ d)) * Ia) * (((replaceOnK p0) ^ d) * Ib))
                    =
                  (2 * (K ^ (Nat.succ d) * K ^ d * K)) * Ia * Ib := by
                    dsimp [K]
                    ac_rfl
                _ =
                  (2 * (K ^ (Nat.succ d + d) * K)) * Ia * Ib := by
                    simp [hpow_add, mul_assoc]
                _ =
                  (2 * (K ^ (Nat.succ d + d + 1))) * Ia * Ib := by
                    simp [hpow_succ', mul_assoc]
                _ =
                  (2 * (K ^ (2 * Nat.succ d))) * Ia * Ib := by
                    simp [hexp]
                _ =
                  (2 * (((K ^ (2 : ℕ)) ^ (Nat.succ d)))) * Ia * Ib := by
                    simp [pow_mul]
                _ =
                  2 * (((replaceOnK p0) ^ (2 : ℕ)) ^ (Nat.succ d)) * Ia * Ib := by
                    dsimp [K]
            exact le_trans hmul (le_of_eq hconst')
          have hB4'succ :
              (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
                ≤
              (((replaceOnK p0) ^ (2 : ℕ)) ^ d) * Ib ^ (2 : ℕ) := by
            simpa [Nat.pred_succ, Ib] using hB4'
          have hbterm :
              ((replaceOnK p0) ^ (2 : ℕ)) *
                  (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
                ≤
              (((replaceOnK p0) ^ (2 : ℕ)) ^ (Nat.succ d)) * Ib ^ (2 : ℕ) := by
            have h := mul_le_mul_of_nonneg_left hB4'succ (by positivity : (0 : ℝ) ≤ (replaceOnK p0) ^ (2 : ℕ))
            simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h
          have hAterm :
              (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
                ≤
              (((replaceOnK p0) ^ (2 : ℕ)) ^ (Nat.succ d)) * Ia ^ (2 : ℕ) := by
            simpa [Ia] using hA4'
          have hsum :
              (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
                +
              (2 * replaceOnK p0) * (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0))
                +
              ((replaceOnK p0) ^ (2 : ℕ)) * (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
                ≤
              (((replaceOnK p0) ^ (2 : ℕ)) ^ (Nat.succ d)) * Ia ^ (2 : ℕ)
                + 2 * (((replaceOnK p0) ^ (2 : ℕ)) ^ (Nat.succ d)) * Ia * Ib
                + (((replaceOnK p0) ^ (2 : ℕ)) ^ (Nat.succ d)) * Ib ^ (2 : ℕ) := by
            have h12 :
                (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
                  +
                (2 * replaceOnK p0) * (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0))
                  ≤
                (((replaceOnK p0) ^ (2 : ℕ)) ^ (Nat.succ d)) * Ia ^ (2 : ℕ)
                  + 2 * (((replaceOnK p0) ^ (2 : ℕ)) ^ (Nat.succ d)) * Ia * Ib := by
              -- Use `add_le_add` directly: `simp` here produces `mul_eq_mul_left_iff` disjunctions.
              exact add_le_add hAterm (by simpa [mul_assoc] using hcross)
            have h123 := add_le_add h12 hbterm
            simpa [add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using h123
          have hfinal := le_trans hstep' hsum
          have hI2_split' : (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (2 : ℕ) ∂(μΩ (n := n) p0)) = Ia + Ib := by
            simpa [Ia, Ib] using hI2_split
          have hsq : (((replaceOnK p0) ^ (2 : ℕ)) ^ (Nat.succ d)) * (Ia + Ib) ^ (2 : ℕ)
              =
              (((replaceOnK p0) ^ (2 : ℕ)) ^ (Nat.succ d)) * (Ia ^ (2 : ℕ) + 2 * Ia * Ib + Ib ^ (2 : ℕ)) := by
            ring
          -- Put `hfinal` into the desired shape without triggering simp-cancellation.
          have hfinal' :
              (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
                ≤
              (((replaceOnK p0) ^ (2 : ℕ)) ^ (Nat.succ d)) * (Ia + Ib) ^ (2 : ℕ) := by
            have hreassoc :
                (((replaceOnK p0) ^ (2 : ℕ)) ^ (Nat.succ d)) * Ia ^ (2 : ℕ)
                    + 2 * (((replaceOnK p0) ^ (2 : ℕ)) ^ (Nat.succ d)) * Ia * Ib
                    + (((replaceOnK p0) ^ (2 : ℕ)) ^ (Nat.succ d)) * Ib ^ (2 : ℕ)
                  =
                (((replaceOnK p0) ^ (2 : ℕ)) ^ (Nat.succ d)) *
                    (Ia ^ (2 : ℕ) + 2 * Ia * Ib + Ib ^ (2 : ℕ)) := by
              ring
            have hfinal_fact :
                (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (4 : ℕ) ∂(μΩ (n := n) p0))
                  ≤
                (((replaceOnK p0) ^ (2 : ℕ)) ^ (Nat.succ d)) *
                    (Ia ^ (2 : ℕ) + 2 * Ia * Ib + Ib ^ (2 : ℕ)) := by
              simpa [hreassoc] using hfinal
            have : (((replaceOnK p0) ^ (2 : ℕ)) ^ (Nat.succ d)) *
                    (Ia ^ (2 : ℕ) + 2 * Ia * Ib + Ib ^ (2 : ℕ))
                  =
                (((replaceOnK p0) ^ (2 : ℕ)) ^ (Nat.succ d)) * (Ia + Ib) ^ (2 : ℕ) := by
              simpa using hsq.symm
            exact le_trans hfinal_fact (le_of_eq this)
          have : Ia + Ib = (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (2 : ℕ) ∂(μΩ (n := n) p0)) := by
            simpa using hI2_split'.symm
          simpa [this] using hfinal'
    simpa [Z] using hmain

/-- The `2 → 4` hypercontractive inequality at every stage, for `0 < p < 1`: for a multilinear
polynomial `q` of degree at most `d` and any `s`,
`∫ |q(replaceOn X Y s)|⁴ ≤ (K(p)²)^d · (∫ |q(replaceOn X Y s)|²)²` with `K(p) = replaceOnK p`. -/

theorem integral_eval_replaceOn_abs_pow_four_le_pow_replaceOnK_sq_degree_mul_sq_integral_eval_replaceOn_abs_pow_two
    (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (d : ℕ) {n : ℕ} (q : MultilinearPoly n) (hq : MultilinearPoly.hasDegreeAtMost q d)
    (s : Finset (Fin n)) :
    (∫ ω : Ω n,
        |q.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (4 : ℕ)
        ∂(μΩ (n := n) p0))
      ≤
    (((replaceOnK p0) ^ (2 : ℕ)) ^ d) *
      (∫ ω : Ω n,
          |q.eval (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)
          ∂(μΩ (n := n) p0)) ^ (2 : ℕ) := by
  classical
  have habs4 :
      (∫ ω : Ω n,
          |q.eval (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (4 : ℕ)
          ∂(μΩ (n := n) p0))
        =
      (∫ ω : Ω n,
          (q.eval (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ (4 : ℕ)
          ∂(μΩ (n := n) p0)) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with ω
    simp [abs_pow_four_eq_pow_four]
  have habs2 :
      (∫ ω : Ω n,
          |q.eval (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)
          ∂(μΩ (n := n) p0))
        =
      (∫ ω : Ω n,
          (q.eval (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ (2 : ℕ)
          ∂(μΩ (n := n) p0)) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with ω
    simp only [sq_abs]
  have hsup : supportedOn (n := n) q (Finset.univ : Finset (Fin n)) := by
    intro S _
    exact Finset.subset_univ _
  have hmain :=
    integral_eval_replaceOn_pow_four_le_pow_replaceOnK_sq_degree_mul_sq_integral_eval_replaceOn_pow_two_aux
      (p0 := p0) hp0 hp1 (n := n) (s := s) (vars := (Finset.univ : Finset (Fin n))) d q hsup hq
  rw [habs4, habs2]
  exact hmain

end CubeGaussian

end
