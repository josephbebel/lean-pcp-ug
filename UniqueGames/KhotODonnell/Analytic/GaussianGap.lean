import UniqueGames.KhotODonnell.Analytic.CubeSoundness
import Probability.Tails.Gaussian

/-!
# The SDP gap on Gaussian space: soundness

This file proves the upper bound of the Gaussian SDP gap theorem of Khot–O'Donnell, *SDP gaps
and UGC-hardness for Max-Cut-Gain*, §5.2: there is a universal `C` such that for every
`f : (ℝᵈ, γ) → [-1,1]`,

  `⟨f, R_{1-ε} f⟩ ≤ C·ε / log(1/ε)`,

where `R_{1-ε} = P₁ - (1-ε)·id` is the Davie–Reeds operator and `P₁` the projection onto the
linear (level-1 Hermite) part.

The argument is the same dichotomy as on the cube (`exists_koGain_le_of_fhat_small` in
`UniqueGames.KhotODonnell.Analytic.CubeSoundness`), run on the identity of §5.1 in its
Gaussian form,

  `⟨f, R_{1-ε} f⟩ = ε‖P₁f‖² − (1−ε)‖f − P₁f‖²`,

which is `gaussianGain_eq` below, an immediate consequence of the Pythagorean splitting
`Gaussian.norm_sq_eq_level1Proj_add`.  Either `‖P₁f‖²` is below the threshold `8C/log(1/ε)`, and
the first term alone gives the bound, or it is above, and the heavy tail of `P₁f` forces
`‖f − P₁f‖² ≥ √ε`, making the gain negative.

One thing is simpler here than on the cube.  The Rademacher tail needs all coefficients to be
small (that is what "far from a dictator" means), so the cube statement carries a hypothesis
`|f̂(i)| ≤ 4/log(1/ε)`.  A Gaussian linear form has a heavy tail unconditionally, so this
statement has no such hypothesis: it is a supremum over all `[-1,1]`-valued `f`.  This asymmetry
is why the paper gets an SDP gap on Gaussian space directly but needs a Long Code test on
`{±1}ⁿ`.

The heavy tail is `exists_gaussian_linear_lower_tail` (module `Probability.Tails.Gaussian`).
The lower bound of the same theorem is in `UniqueGames.KhotODonnell.Analytic.GaussianCompleteness`.
-/

namespace UniqueGames.KhotODonnell
open Probability

open MeasureTheory Gaussian

noncomputable section

variable {d : ℕ}

/-- `L²` of `d`-dimensional Gaussian space. -/
abbrev GL2 (d : ℕ) := (Fin d → ℝ) →₂[Gaussian.gaussianPi d] ℝ

/-! ## The Davie–Reeds form on Gaussian space -/

/-- The Davie–Reeds operator `R_{1-ε} = P₁ - (1-ε)·id` on `L²(γᵈ)`. -/
def gaussianDR (eps : ℝ) (f : GL2 d) : GL2 d := level1Proj d f - (1 - eps) • f

/-- Its quadratic form `⟨f, R_{1-ε} f⟩`, the gain of `f`. -/
def gaussianGain (eps : ℝ) (f : GL2 d) : ℝ := inner ℝ f (gaussianDR eps f)

/-- The identity `⟨f, R_{1-ε} f⟩ = ε‖P₁f‖² − (1−ε)‖f − P₁f‖²` of Khot–O'Donnell §5.1 on Gaussian
space.  The paper's `⟨Δ₁f, f⟩` term is absent because `P₁` is an orthogonal projection. -/
theorem gaussianGain_eq (eps : ℝ) (f : GL2 d) :
    gaussianGain eps f
      = eps * ‖level1Proj d f‖ ^ 2 - (1 - eps) * ‖f - level1Proj d f‖ ^ 2 := by
  have h1 : (inner ℝ f (level1Proj d f) : ℝ) = ‖level1Proj d f‖ ^ 2 := by
    rw [real_inner_comm, inner_level1Proj_left, ← norm_sq_level1Proj]
  have h2 : (inner ℝ f f : ℝ) = ‖f‖ ^ 2 := real_inner_self_eq_norm_sq f
  have h3 := norm_sq_eq_level1Proj_add f
  rw [gaussianGain, gaussianDR, inner_sub_right, real_inner_smul_right, h1, h2, h3]
  ring

/-! ## A `[-1,1]`-valued function has `‖f‖₂ ≤ 1` -/

lemma norm_sq_le_one_of_abs_le {f : GL2 d} (hf : ∀ᵐ x ∂(Gaussian.gaussianPi d), |f x| ≤ 1) :
    ‖f‖ ^ 2 ≤ 1 := by
  have hnorm : ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂(Gaussian.gaussianPi d) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simp only [inner_real_eq_mul]; ring)
  have hint : Integrable (fun x => (f x) ^ 2) (Gaussian.gaussianPi d) := (Lp.memLp f).integrable_sq
  have hpt : (fun x => (f x) ^ 2) ≤ᵐ[Gaussian.gaussianPi d] fun _ => (1 : ℝ) := by
    filter_upwards [hf] with x hx
    nlinarith [abs_nonneg (f x), sq_abs (f x)]
  have hle : ∫ x, (f x) ^ 2 ∂(Gaussian.gaussianPi d) ≤ ∫ _x, (1 : ℝ) ∂(Gaussian.gaussianPi d) :=
    integral_mono_ae hint (integrable_const 1) hpt
  rw [hnorm]
  simpa using hle

/-! ## The residual dominates the tail -/

/-- Wherever `|P₁f| ≥ 2`, a `[-1,1]`-valued `f` has `|f − P₁f| ≥ 1`.  Hence the Gaussian measure
of that event is a lower bound for `‖f − P₁f‖²`.

This is the Gaussian counterpart of `UniqueGames.KhotODonnell.tail_le_rest`.  The level set is
taken of the *linear form* `level1Form`, which is continuous and hence gives a measurable set;
`Gaussian.level1Proj_ae` identifies it with `P₁f`. -/
theorem measureReal_tail_le_residual {f : GL2 d}
    (hf : ∀ᵐ x ∂(Gaussian.gaussianPi d), |f x| ≤ 1) :
    (Gaussian.gaussianPi d).real {x : Fin d → ℝ | 2 ≤ |level1Form d f x|}
      ≤ ‖f - level1Proj d f‖ ^ 2 := by
  classical
  set A : Set (Fin d → ℝ) := {x | 2 ≤ |level1Form d f x|} with hAdef
  have hAmeas : MeasurableSet A :=
    measurableSet_le measurable_const (measurable_level1Form d f).abs
  set g : GL2 d := f - level1Proj d f with hgdef
  have hnorm : ‖g‖ ^ 2 = ∫ x, (g x) ^ 2 ∂(Gaussian.gaussianPi d) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simp only [inner_real_eq_mul]; ring)
  have hint : Integrable (fun x => (g x) ^ 2) (Gaussian.gaussianPi d) := (Lp.memLp g).integrable_sq
  have hind : Integrable (A.indicator (1 : (Fin d → ℝ) → ℝ)) (Gaussian.gaussianPi d) :=
    (integrable_const (1 : ℝ)).indicator hAmeas
  have hpt : A.indicator (1 : (Fin d → ℝ) → ℝ) ≤ᵐ[Gaussian.gaussianPi d] fun x => (g x) ^ 2 := by
    filter_upwards [hf, Lp.coeFn_sub f (level1Proj d f), level1Proj_ae d f] with x h1 h2 h3
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      have hgx : g x = f x - level1Form d f x := by
        rw [hgdef]
        show (f - level1Proj d f : GL2 d) x = _
        rw [h2]
        simp only [Pi.sub_apply]
        rw [h3]
      have hlin : 2 ≤ |level1Form d f x| := hx
      have hdiff : (1 : ℝ) ≤ |f x - level1Form d f x| := by
        have hrev : |level1Form d f x| - |f x| ≤ |level1Form d f x - f x| :=
          abs_sub_abs_le_abs_sub _ _
        rw [abs_sub_comm] at hrev
        linarith
      rw [hgx]
      nlinarith [sq_abs (f x - level1Form d f x), abs_nonneg (f x - level1Form d f x)]
    · rw [Set.indicator_of_notMem hx]
      exact sq_nonneg _
  calc (Gaussian.gaussianPi d).real A = ∫ x, A.indicator 1 x ∂(Gaussian.gaussianPi d) :=
        (integral_indicator_one hAmeas).symm
    _ ≤ ∫ x, (g x) ^ 2 ∂(Gaussian.gaussianPi d) := integral_mono_ae hind hint hpt
    _ = ‖g‖ ^ 2 := hnorm.symm

/-! ## The dichotomy -/

lemma gaussianGain_le_mul_of_lvl1_le {eps : ℝ} (heps : 0 ≤ eps) (heps' : eps ≤ 1)
    {Θ : ℝ} {f : GL2 d} (h : ‖level1Proj d f‖ ^ 2 ≤ Θ) : gaussianGain eps f ≤ eps * Θ := by
  rw [gaussianGain_eq]
  have h1 : (0 : ℝ) ≤ (1 - eps) * ‖f - level1Proj d f‖ ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : eps * ‖level1Proj d f‖ ^ 2 ≤ eps * Θ := mul_le_mul_of_nonneg_left h heps
  linarith

lemma gaussianGain_le_sub_of_residual_ge {eps : ℝ} (heps : 0 ≤ eps) (heps' : eps ≤ 1)
    {β : ℝ} {f : GL2 d} (hf : ∀ᵐ x ∂(Gaussian.gaussianPi d), |f x| ≤ 1)
    (h : β ≤ ‖f - level1Proj d f‖ ^ 2) :
    gaussianGain eps f ≤ eps - (1 - eps) * β := by
  rw [gaussianGain_eq]
  have hb : ‖level1Proj d f‖ ^ 2 ≤ 1 :=
    le_trans (norm_sq_level1Proj_le f) (norm_sq_le_one_of_abs_le hf)
  have h1 : (1 - eps) * β ≤ (1 - eps) * ‖f - level1Proj d f‖ ^ 2 :=
    mul_le_mul_of_nonneg_left h (by linarith)
  have h2 : eps * ‖level1Proj d f‖ ^ 2 ≤ eps * 1 := mul_le_mul_of_nonneg_left hb heps
  linarith

/-! ## The soundness theorem -/

/-- The upper bound of the Gaussian SDP gap theorem (Khot–O'Donnell §5.2).

There is a universal constant `C > 0` such that for `0 < ε ≤ 1/100`, every `f : (ℝᵈ, γ) → [-1,1]`
satisfies `⟨f, R_{1-ε} f⟩ ≤ C·ε/log(1/ε)`.

Unlike the cube statement `exists_koGain_le_of_fhat_small`, there is no hypothesis on the level-1
coefficients: a Gaussian linear form is heavy-tailed however its mass is distributed.  The tail
bound used is `exists_gaussian_linear_lower_tail`. -/
theorem exists_gaussianGain_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (eps : ℝ), 0 < eps → eps ≤ 1 / 100 →
      ∀ f : GL2 d, (∀ᵐ x ∂(Gaussian.gaussianPi d), |f x| ≤ 1) →
      gaussianGain eps f ≤ C * eps / Real.log (1 / eps) := by
  obtain ⟨C, hC1, htail⟩ := exists_gaussian_linear_lower_tail
  have hC0 : (0 : ℝ) < C := by linarith
  refine ⟨8 * C, by linarith, ?_⟩
  intro d eps heps heps' f hf
  have hepsl : eps ≤ 1 := by linarith
  have hL0 : 0 < Real.log (1 / eps) := Real.log_pos ((one_lt_div heps).mpr (by linarith))
  set L : ℝ := Real.log (1 / eps) with hLdef
  have hLne : L ≠ 0 := ne_of_gt hL0
  have hgoal : 8 * C * eps / L = eps * (8 * C / L) := by ring
  rw [hgoal]
  by_cases hcase : ‖level1Proj d f‖ ^ 2 ≤ 8 * C / L
  · exact gaussianGain_le_mul_of_lvl1_le (le_of_lt heps) hepsl hcase
  -- the tail case: the gain is in fact negative
  replace hcase : 8 * C / L < ‖level1Proj d f‖ ^ 2 := not_le.mp hcase
  have h8 : 8 * C < ‖level1Proj d f‖ ^ 2 * L := by
    have h1 : 8 * C / L * L < ‖level1Proj d f‖ ^ 2 * L := mul_lt_mul_of_pos_right hcase hL0
    rwa [div_mul_cancel₀ _ hLne] at h1
  have hσpos : 0 < ‖level1Proj d f‖ ^ 2 := lt_trans (by positivity) hcase
  have hσle : ‖level1Proj d f‖ ^ 2 ≤ 1 :=
    le_trans (norm_sq_level1Proj_le f) (norm_sq_le_one_of_abs_le hf)
  have hvar : ∑ i, level1Coeff d f i ^ 2 = ‖level1Proj d f‖ ^ 2 := (norm_sq_level1Proj f).symm
  have htail' := htail d (fun i => level1Coeff d f i) (‖level1Proj d f‖ ^ 2) hσpos hσle hvar
  -- the tail set is exactly the level set of `level1Form`
  have hset : {x : Fin d → ℝ | 2 ≤ |∑ i, level1Coeff d f i * x i|}
      = {x : Fin d → ℝ | 2 ≤ |level1Form d f x|} := rfl
  rw [hset] at htail'
  have hres : Real.exp (-(4 * C) / ‖level1Proj d f‖ ^ 2) ≤ ‖f - level1Proj d f‖ ^ 2 :=
    le_trans htail' (measureReal_tail_le_residual hf)
  -- `exp(-(4C)/σ²) ≥ exp(-L/2) = √ε ≥ 10ε`
  have hb : 4 * C / ‖level1Proj d f‖ ^ 2 ≤ L / 2 := by
    rw [div_le_iff₀ hσpos]
    nlinarith [h8]
  have hexp : Real.exp (-L / 2) ≤ Real.exp (-(4 * C) / ‖level1Proj d f‖ ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    simp only [neg_div]
    linarith
  have hspos : 0 < Real.exp (-L / 2) := Real.exp_pos _
  have hssq : Real.exp (-L / 2) ^ 2 = eps := by rw [hLdef]; exact exp_neg_log_half_sq heps
  have hs10 : 10 * eps ≤ Real.exp (-L / 2) := ten_mul_le_of_sq_eq hspos hssq heps'
  have hkey := gaussianGain_le_sub_of_residual_ge (le_of_lt heps) hepsl hf
    (le_trans hexp hres)
  have hpos : 0 ≤ eps * (8 * C / L) := by positivity
  have hc : (0 : ℝ) ≤ 1 - eps := by linarith
  have hprod : (1 - eps) * (10 * eps) ≤ (1 - eps) * Real.exp (-L / 2) :=
    mul_le_mul_of_nonneg_left hs10 hc
  nlinarith

end

end UniqueGames.KhotODonnell
