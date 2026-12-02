import Gaussian.Anticoncentration.CarberyWright.AllQ

/-!
# Reverse Hölder for log-concave measures (weak form)

Theorem 7 of Carbery–Wright states
`‖p^#‖_q ≤ C (max(q,1) / max(r,1)) ‖p^#‖_r` for `0 < r ≤ q`. The proof there goes through
Proposition 1 (the `m → ∞` limit of Lemmas 1-3). What follows from Theorem 8 alone is the weaker
`‖p^#‖_q ≤ 2^(1 + 1/r) C max(q,1) ‖p^#‖_r`: apply Theorem 8 at the level `ε` with
`ε^(1/d) = (2 M_r)^(1/r)`, where Markov's inequality gives `μ{|p| ≤ ε} ≥ 1/2`. The sharp factor
`1 / max(r, 1)` and the `2^(1/r)`-free form are not claimed here.
-/

namespace Gaussian
section
namespace CarberyWright

open _root_.MeasureTheory

noncomputable section

/-- **Reverse Hölder for log-concave probability measures (weak form).** For all `q, r > 0` and
`f` with `LinePolyDeg f d` such that `|f - x|^(r/d)` is `μ`-integrable,
`(∫ |f - x|^(q/d) dμ)^(1/q) ≤ 2 C max(q,1) 2^(1/r) (∫ |f - x|^(r/d) dμ)^(1/r)`,
`C = cwNeedleConst`. -/
theorem logconcave_prob_reverseHolder {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] (F : (Fin n → ℝ) → ℝ) (hF : IsLogConcaveFun F) (hFm : Measurable F)
    (hμ : μ = volume.withDensity fun z => ENNReal.ofReal (F z))
    (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) (hf : LinePolyDeg f d) (x : ℝ)
    {q r : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hint : Integrable (fun z => |f z - x| ^ (r / d)) μ) :
    (∫ z, |f z - x| ^ (q / d) ∂μ) ^ (1 / q) ≤
      2 * cwNeedleConst * max q 1 * 2 ^ (1 / r) * (∫ z, |f z - x| ^ (r / d) ∂μ) ^ (1 / r) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hK := cwNeedleConst_nonneg
  have hg : Continuous fun z => |f z - x| := (hf.1.sub continuous_const).abs
  have hgm : Measurable fun z => |f z - x| := hg.measurable
  set Mr : ℝ := ∫ z, |f z - x| ^ (r / d) ∂μ with hMr
  have hMr0 : 0 ≤ Mr := integral_nonneg fun z => Real.rpow_nonneg (abs_nonneg _) _
  have hA0 : 0 ≤ (∫ z, |f z - x| ^ (q / d) ∂μ) ^ (1 / q) :=
    Real.rpow_nonneg (integral_nonneg fun z => Real.rpow_nonneg (abs_nonneg _) _) _
  have hRHS0 : 0 ≤ 2 * cwNeedleConst * max q 1 * 2 ^ (1 / r) * Mr ^ (1 / r) := by positivity
  rcases hMr0.eq_or_lt with hM | hM
  · -- `|f - x|^(r/d) = 0` a.e.
    have hae : (fun z => |f z - x| ^ (r / d)) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun z => Real.rpow_nonneg (abs_nonneg _) _) hint).mp hM.symm
    have hz : ∫ z, |f z - x| ^ (q / d) ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with z hz
      have h0 : |f z - x| = 0 := by
        by_contra hne
        have : 0 < |f z - x| ^ (r / d) :=
          Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) _
        simp only [Pi.zero_apply] at hz
        linarith
      simp [h0, Real.zero_rpow (by positivity : q / d ≠ 0)]
    rw [hz, Real.zero_rpow (by positivity : 1 / q ≠ 0)]
    exact hRHS0
  · set E1 : ℝ := (2 * Mr) ^ (1 / r) with hE1
    have hE1pos : 0 < E1 := Real.rpow_pos_of_pos (by positivity) _
    have hE1r : E1 ^ r = 2 * Mr := by
      rw [hE1, ← Real.rpow_mul (by positivity)]; field_simp; simp
    set ε : ℝ := E1 ^ d with hε
    have hεpos : 0 < ε := pow_pos hE1pos d
    have hε1 : ε ^ (1 / (d : ℝ)) = E1 := by
      rw [hε, ← Real.rpow_natCast, ← Real.rpow_mul hE1pos.le]
      field_simp; simp
    -- Markov
    have hmark : 2 * Mr * μ.real {z | 2 * Mr ≤ |f z - x| ^ (r / d)} ≤ Mr := by
      have := mul_meas_ge_le_integral_of_nonneg (μ := μ)
        (f := fun z => |f z - x| ^ (r / d)) (Filter.Eventually.of_forall fun z =>
          Real.rpow_nonneg (abs_nonneg _) _) hint (2 * Mr)
      exact this
    have hhalf : μ.real {z | 2 * Mr ≤ |f z - x| ^ (r / d)} ≤ 1 / 2 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have hsetm : MeasurableSet {z : Fin n → ℝ | 2 * Mr ≤ |f z - x| ^ (r / d)} :=
      measurableSet_le measurable_const (hgm.pow_const _)
    have hsub : {z : Fin n → ℝ | 2 * Mr ≤ |f z - x| ^ (r / d)}ᶜ ⊆
        {z : Fin n → ℝ | |f z - x| ≤ ε} := by
      intro z hz
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz
      simp only [Set.mem_ofPred_eq]
      have h1 : (|f z - x| ^ (r / d)) ^ ((d : ℝ) / r) ≤ (E1 ^ r) ^ ((d : ℝ) / r) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) (by rw [hE1r]; exact hz.le)
          (by positivity)
      rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hE1pos.le] at h1
      have e1 : r / d * (d / r) = 1 := by field_simp
      have e2 : r * (d / r) = d := by field_simp
      rw [e1, e2, Real.rpow_one, Real.rpow_natCast] at h1
      exact h1
    have hprob : (1 : ℝ) / 2 ≤ μ.real {z : Fin n → ℝ | |f z - x| ≤ ε} := by
      have h1 : μ.real {z : Fin n → ℝ | 2 * Mr ≤ |f z - x| ^ (r / d)}ᶜ =
          1 - μ.real {z : Fin n → ℝ | 2 * Mr ≤ |f z - x| ^ (r / d)} := by
        rw [measureReal_compl hsetm, probReal_univ]
      have h2 := measureReal_mono (μ := μ) hsub (measure_ne_top μ _)
      linarith
    have hmain := logconcave_prob_moment_smallBall_all μ F hF hFm hμ f d hd hf x ε hεpos hq
    rw [hε1] at hmain
    have hMrE : E1 = 2 ^ (1 / r) * Mr ^ (1 / r) := by
      rw [hE1, Real.mul_rpow (by norm_num) hMr0]
    calc (∫ z, |f z - x| ^ (q / d) ∂μ) ^ (1 / q)
        = (∫ z, |f z - x| ^ (q / d) ∂μ) ^ (1 / q) * 1 := (mul_one _).symm
      _ ≤ (∫ z, |f z - x| ^ (q / d) ∂μ) ^ (1 / q) *
            (2 * μ.real {z : Fin n → ℝ | |f z - x| ≤ ε}) := by
          gcongr; linarith
      _ = 2 * ((∫ z, |f z - x| ^ (q / d) ∂μ) ^ (1 / q) *
            μ.real {z : Fin n → ℝ | |f z - x| ≤ ε}) := by ring
      _ ≤ 2 * (cwNeedleConst * max q 1 * E1) := by gcongr
      _ = _ := by rw [hMrE]; ring

end

end CarberyWright
end
end Gaussian
