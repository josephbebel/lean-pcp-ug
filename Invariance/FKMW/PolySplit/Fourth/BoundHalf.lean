import Invariance.FKMW.PolySplit.L2Identity
import Invariance.FKMW.CubeGaussian.Moments.HigherHalf
import Invariance.FKMW.PolySplit.Fourth.BoundHalfSupport
import Invariance.FKMW.PolySplit.L2CubeBridgeHalf
import Invariance.FKMW.PolySplit.Fourth.OneStepCore
import Slice.Harmonic.Polynomial.Uniqueness
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
open Finset

/-!
# Fourth-moment bound on the hybrid cube/Gaussian distributions at `p = 1/2`

The Lindeberg replacement in the proof of the invariance principle passes through hybrid
distributions in which the coordinates in a set `s` are standard Gaussians and the others are
standardized uniform bits (`LindebergTelescope.replaceOn`). This file bounds the fourth moment of
the coefficient `polySplitB` of a replaced coordinate under such a hybrid distribution. It
contains three statements:

1. a one-coordinate fourth-moment bound for `replaceOn`,
2. a one-coordinate `2 → 4` inequality for `A + X·B` with `X` independent of `(A, B)`,
3. the resulting bound `9^d · ‖∂_k q‖₂⁴` for the `polySplitB` term of the harmonic extension
   (`stage_polySplitB_abs_pow_four_le_pow9_degree_mul_cubeL2Sq_sq`), which supplies the
   hypothesis `h_stage_fourth` in `Smooth.LipschitzConsequences`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian
open Boolean Slice

open Real MeasureTheory ProbabilityTheory

variable {n : ℕ}

/-!
### Helper facts for the `2 → 4` estimate

Measurability and rewriting lemmas used by the `2 → 4` hypercontractive estimate, which follows
the mixed hypercontractivity argument of Filmus–Kindler–Mossel–Wimmer.
-/

lemma abs_pow_four_eq_pow_four_local (t : ℝ) : |t| ^ (4 : ℕ) = t ^ (4 : ℕ) := by
  have h1 : |t| ^ (4 : ℕ) = |t ^ (4 : ℕ)| := by
    -- `abs_pow` is the standard identity `|t^n| = |t|^n`.
    simp [abs_pow]
  have h2 : |t ^ (4 : ℕ)| = t ^ (4 : ℕ) := by
    have ht : 0 ≤ t ^ (4 : ℕ) := by positivity
    simp [abs_of_nonneg ht]
  exact h1.trans h2

lemma abs_pow_two_eq_pow_two_local (t : ℝ) : |t| ^ (2 : ℕ) = t ^ (2 : ℕ) := by
  have h1 : |t| ^ (2 : ℕ) = |t ^ (2 : ℕ)| := by
    simp [abs_pow]
  have h2 : |t ^ (2 : ℕ)| = t ^ (2 : ℕ) := by
    have ht : 0 ≤ t ^ (2 : ℕ) := by positivity
    simp [abs_of_nonneg ht]
  exact h1.trans h2

lemma integral_eval_replaceOn_abs_pow_two_eq_integral_eval_replaceOn_pow_two
    (q : MultilinearPoly n) (s : Finset (Fin n)) :
    (∫ ω : Ω n,
        |q.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (2 : ℕ)
        ∂(μΩ (n := n) (1 / 2 : ℝ)))
      =
    (∫ ω : Ω n,
        (q.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (2 : ℕ)
        ∂(μΩ (n := n) (1 / 2 : ℝ))) := by
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards with ω
  simp

lemma integral_eval_replaceOn_abs_pow_four_eq_integral_eval_replaceOn_pow_four
    (q : MultilinearPoly n) (s : Finset (Fin n)) :
    (∫ ω : Ω n,
        |q.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (4 : ℕ)
        ∂(μΩ (n := n) (1 / 2 : ℝ)))
      =
    (∫ ω : Ω n,
        (q.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (4 : ℕ)
        ∂(μΩ (n := n) (1 / 2 : ℝ))) := by
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards with ω
  simp [abs_pow_four_eq_pow_four_local]

/-! ### One-coordinate fourth moment -/

lemma integral_replaceOn_pow_four_le_three_half_local (s : Finset (Fin n)) (k : Fin n) :
    (∫ ω : Ω n,
        (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s k ω) ^ (4 : ℕ)
        ∂(μΩ (n := n) (1 / 2 : ℝ))) ≤ (3 : ℝ) := by
  classical
  have hhalf : (1 / 2 : ℝ) = (2⁻¹ : ℝ) := by
    simp [one_div]
  -- Work with `μ` directly to avoid simp loops on the `μΩ` abbreviation.
  dsimp [μΩ]
  by_cases hk : k ∈ s
  · -- On `k ∈ s`, `replaceOn` is the Gaussian coordinate `Y`.
    have hEq :
        (∫ ω : Ω n,
            (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s k ω) ^ (4 : ℕ)
            ∂(μ (n := n) (1 / 2 : ℝ)))
          =
        (∫ ω : Ω n, ((ω k).2) ^ (4 : ℕ) ∂(μ (n := n) (1 / 2 : ℝ))) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with ω
      simp [LindebergTelescope.replaceOn, hk, Y]
    rw [hEq]
    -- The `k`-th Gaussian coordinate has fourth moment exactly `3`.
    have hGauss :
        (∫ ω : Ω n, ((ω k).2) ^ (4 : ℕ) ∂(μ (n := n) (1 / 2 : ℝ))) = 3 := by
      simpa using
        integral_gaussCoord_pow_four_eq_three (n := n) (p0 := (1 / 2 : ℝ)) (by norm_num) (by norm_num) k
    have hGauss' :
        (∫ ω : Ω n, ((ω k).2) ^ (4 : ℕ) ∂(μ (n := n) (2⁻¹ : ℝ))) = 3 := by
      simpa [hhalf] using hGauss
    -- The goal may print `1/2` as `2⁻¹`; normalize and close.
    simp [hGauss']
  · -- On `k ∉ s`, `replaceOn` is the standardized cube bit with fourth moment exactly `1`.
    have hEq :
        (∫ ω : Ω n,
            (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s k ω) ^ (4 : ℕ)
            ∂(μ (n := n) (1 / 2 : ℝ)))
          = 1 := by
      simpa using
        integral_replaceOn_pow_four_eq_one_of_not_mem_half (n := n) (s := s) (k := k) hk
    have h13 : (1 : ℝ) ≤ 3 := by norm_num
    linarith [hEq, h13]

/-!
### One-coordinate `2 → 4` step

The algebraic estimate behind the hypercontractive argument: if `X` is independent of `(A, B)`,
with `E X = E X³ = 0`, `E X² = 1` and `E X⁴ ≤ 3`, then `E |A + X B|⁴ ≤ E (A² + 3 B²)²`.
The lemma is stated in a form that applies directly to `polySplitA`/`polySplitB`.
-/

lemma integral_abs_add_mul_pow_four_le_integral_sq_add_three_mul_sq
    {μ : MeasureTheory.Measure (Ω n)} [MeasureTheory.IsProbabilityMeasure μ]
    (A B X : Ω n → ℝ)
    (hInd : ProbabilityTheory.IndepFun X (fun ω => (A ω, B ω)) μ)
    (hA_meas : MeasureTheory.AEStronglyMeasurable A μ)
    (hB_meas : MeasureTheory.AEStronglyMeasurable B μ)
    (hX_meas : MeasureTheory.AEStronglyMeasurable X μ)
    (hAX_int : MeasureTheory.Integrable (fun ω => (A ω) ^ (3 : ℕ) * (B ω) * (X ω)) μ)
    (hA2B2_int : MeasureTheory.Integrable (fun ω => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) μ)
    (hA2B2X2_int :
      MeasureTheory.Integrable (fun ω => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ)) μ)
    (hAB3X3_int :
      MeasureTheory.Integrable (fun ω => (A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ)) μ)
    (hB4X4_int :
      MeasureTheory.Integrable (fun ω => (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ)) μ)
    (hX0 : (∫ ω, X ω ∂μ) = 0)
    (hX2 : (∫ ω, (X ω) ^ (2 : ℕ) ∂μ) = 1)
    (hX3 : (∫ ω, (X ω) ^ (3 : ℕ) ∂μ) = 0)
    (hX4 : (∫ ω, (X ω) ^ (4 : ℕ) ∂μ) ≤ 3)
    (hA4 : MeasureTheory.Integrable (fun ω => (A ω) ^ (4 : ℕ)) μ)
    (hB4 : MeasureTheory.Integrable (fun ω => (B ω) ^ (4 : ℕ)) μ) :
    (∫ ω, |A ω + X ω * B ω| ^ (4 : ℕ) ∂μ)
      ≤
    (∫ ω, ((A ω) ^ (2 : ℕ) + 3 * (B ω) ^ (2 : ℕ)) ^ (2 : ℕ) ∂μ) := by
  simpa using
    integral_abs_add_mul_pow_four_le_integral_sq_add_three_mul_sq_core
      (n := n) (μ := μ) A B X hInd hA_meas hB_meas hX_meas
      hAX_int hA2B2_int hA2B2X2_int hAB3X3_int hB4X4_int
      hX0 hX2 hX3 hX4 hA4 hB4

/-! ### The fourth-moment bound for the `polySplitB` term -/

/-- Let `f` be a slice function whose degree projections above `d` vanish (with
`d ≤ harmonicExtensionDegree f`), and let `q` be its harmonic extension with the coefficient of
`x_S` scaled by `√(p(1-p))^|S|` at `p = 1/2`. On every hybrid distribution (Gaussian coordinates
in `s`, uniform bits elsewhere), the fourth moment of the coefficient `polySplitB q k` of `x_k` is
at most `9^d` times the square of the uniform-cube `L²` norm squared of the discrete derivative of
`q` in direction `k`. -/
theorem stage_polySplitB_abs_pow_four_le_pow9_degree_mul_cubeL2Sq_sq
    {n r d : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ)
    (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (k : Fin n) (s : Finset (Fin n)) :
    (∫ ω : Ω n,
        |Lindeberg.polySplitB
          (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
            (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
          (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (4 : ℕ)
        ∂(μΩ (n := n) (1 / 2 : ℝ)))
      ≤
    ((9 : ℝ) ^ d) *
  (cubeL2Sq n (1 / 2 : ℝ)
        (evalOnStdBoolHalf (n := n)
          (discreteDerivativePoly
            (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k))) ^ (2 : ℕ) := by
  classical
  -- Normalize the `DecidableEq (Fin n)` instance to avoid instance-argument mismatches in
  -- downstream lemmas that are specialized to `instDecidableEqFin n`.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := Subsingleton.elim _ _
  subst hinst
  have hhalf : (1 / 2 : ℝ) = (2⁻¹ : ℝ) := by norm_num
  -- The rescaled harmonic extension as a multilinear polynomial.
  let p : MultilinearPoly n :=
    MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
      (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))
  let q : MultilinearPoly n := discreteDerivativePoly p k
  have hp_deg0 :
      (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)).hasDegreeAtMost d :=
    harmonicExtension_hasDegreeAtMost (n := n) (r := r) f d hd hdeg
  have hp_deg : p.hasDegreeAtMost d := by
    intro S hS
    have : (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)).coeff S = 0 :=
      hp_deg0 S hS
    -- Avoid unfolding `toMultilinearPoly` coefficients.
    simp only [p, MultilinearPoly.scaleByCard_coeff, this, mul_zero]
  have hq_deg : q.hasDegreeAtMost d :=
    discreteDerivativePoly_hasDegreeAtMost (p := p) d hp_deg k
  -- Rewrite `polySplitB` as the derivative polynomial evaluation.
  have hpoly :
      (fun ω : Ω n =>
        Lindeberg.polySplitB p k
          (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω))
        =
      fun ω : Ω n =>
        q.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω) := by
    funext ω
    simpa [q, p] using
      (Lindeberg.polySplitB_eq_discreteDerivativePoly_eval (p := p) (k := k)
        (x := fun i =>
          LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω))
  -- Apply the hybrid `2 → 4` inequality to `q`.
  have h24 :=
    CubeGaussian.integral_eval_replaceOn_abs_pow_four_le_pow9_degree_mul_sq_integral_eval_replaceOn_pow_two
      (n := n) (d := d) q hq_deg s
  -- Rewrite the LHS using `hpoly`.
  have hLHS :
      (∫ ω : Ω n,
          |Lindeberg.polySplitB p k
            (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (4 : ℕ)
          ∂(μΩ (n := n) (1 / 2 : ℝ)))
        =
      (∫ ω : Ω n,
          |q.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (4 : ℕ)
          ∂(μΩ (n := n) (1 / 2 : ℝ))) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with ω
    have hω :
        Lindeberg.polySplitB p k
            (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)
          =
        q.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω) :=
      congrFun hpoly ω
    have hω' :
        Lindeberg.polySplitB p k
            (fun i => LindebergTelescope.replaceOn (n := n) (X n (2⁻¹ : ℝ)) (Y n) s i ω)
          =
        q.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n (2⁻¹ : ℝ)) (Y n) s i ω) := by
      simpa [hhalf] using hω
    simp [hω']
  -- Rewrite the hybrid `L²` norm as the uniform-cube `L²` norm of `evalOnStdBoolHalf q`.
  have hL2 :
      (∫ ω : Ω n,
          (q.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (2 : ℕ)
          ∂(μΩ (n := n) (1 / 2 : ℝ)))
        =
      cubeL2Sq n (1 / 2 : ℝ) (evalOnStdBoolHalf (n := n) q) := by
    -- Start from the `abs` statement and rewrite `|t|^2 = t^2`.
    have h0 :=
      (integral_eval_abs_pow_two_replaceOn_half_eq_cubeL2Sq_evalOnStdBoolHalf (n := n) (q := q) (s := s))
    -- Convert the LHS of `h0`.
    have habs :
        (∫ ω : Ω n,
            |q.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (2 : ℕ)
            ∂(μΩ (n := n) (1 / 2 : ℝ)))
          =
        (∫ ω : Ω n,
            (q.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (2 : ℕ)
            ∂(μΩ (n := n) (1 / 2 : ℝ))) := by
      simp
    simpa [habs] using h0
  -- Expand `p` back into the original statement.
  have h24' : (∫ ω : Ω n,
        |Lindeberg.polySplitB p k
          (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (4 : ℕ)
        ∂(μΩ (n := n) (1 / 2 : ℝ)))
      ≤
    ((9 : ℝ) ^ d) *
      (cubeL2Sq n (1 / 2 : ℝ) (evalOnStdBoolHalf (n := n) q)) ^ (2 : ℕ) := by
    -- `simp` is avoided here because it loops on these terms.
    have := h24
    rw [← hLHS] at this
    have hL2' :
        (∫ ω : Ω n,
            (q.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n (2⁻¹ : ℝ)) (Y n) s i ω)) ^ (2 : ℕ)
            ∂(μΩ (n := n) (2⁻¹ : ℝ)))
          =
        cubeL2Sq n (2⁻¹ : ℝ) (evalOnStdBoolHalf (n := n) q) := by
      simpa [hhalf] using hL2
    simpa [hL2'] using this
  -- Replace `p,q` with the original expressions.
  simpa [p, q] using h24'

end CubeGaussian

end
