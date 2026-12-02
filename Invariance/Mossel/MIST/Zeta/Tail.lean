import Invariance.Mossel.MIST.Zeta.Approximation
import Invariance.Mossel.MIST.Target.ProductCloseness

/-!
# High-degree tail estimate for `ζ` under Gaussian inputs

This file proves the Gaussian counterpart of the high-degree tail step in the proof of
Theorem 4.2 of Mossel, "Gaussian bounds for noise correlation of functions". If a vector function
of a standard Gaussian input is written as `low + tail` and `low + tail` takes values in
`[0,1]^k`, then replacing `low + tail` by `low` changes the Gaussian mean of `ζ = trunc` by at
most `∑ᵢ (√E[lowᵢ²] √E[tailᵢ²] + E[tailᵢ²])`, the Cauchy–Schwarz bound for
`E ∑ᵢ (|lowᵢ tailᵢ| + tailᵢ²)`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory

noncomputable section

/--
On a probability space, if `f²` and `g²` are integrable then `|f| |g|` is integrable.
-/
theorem integrable_abs_mul_abs_of_integrable_sq
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f g : α → ℝ)
    (hf_meas : AEStronglyMeasurable f μ)
    (hg_meas : AEStronglyMeasurable g μ)
    (hf_sq : Integrable (fun x : α => f x ^ (2 : ℕ)) μ)
    (hg_sq : Integrable (fun x : α => g x ^ (2 : ℕ)) μ) :
    Integrable (fun x : α => |f x| * |g x|) μ := by
  have hf_memLp : MemLp f (2 : ENNReal) μ :=
    (memLp_two_iff_integrable_sq hf_meas).2 (by simpa [pow_two] using hf_sq)
  have hg_memLp : MemLp g (2 : ENNReal) μ :=
    (memLp_two_iff_integrable_sq hg_meas).2 (by simpa [pow_two] using hg_sq)
  have hf_abs_memLp :
      MemLp (fun x : α => |f x|) (2 : ENNReal) μ := by
    change MemLp |f| (2 : ENNReal) μ
    exact MeasureTheory.MemLp.abs (μ := μ) (p := (2 : ENNReal)) (f := f)
      hf_memLp
  have hg_abs_memLp :
      MemLp (fun x : α => |g x|) (2 : ENNReal) μ := by
    change MemLp |g| (2 : ENNReal) μ
    exact MeasureTheory.MemLp.abs (μ := μ) (p := (2 : ENNReal)) (f := g)
      hg_memLp
  have : ENNReal.HolderTriple (2 : ENNReal) (2 : ENNReal) (1 : ENNReal) := by
    infer_instance
  exact MeasureTheory.MemLp.integrable_mul (μ := μ) hf_abs_memLp hg_abs_memLp

/--
The Gaussian tail error `∑ᵢ (√E[lowᵢ²] √E[tailᵢ²] + E[tailᵢ²])`, the Cauchy–Schwarz bound for
`E ∑ᵢ (|lowᵢ tailᵢ| + tailᵢ²)` under the standard Gaussian law on `ℝ^N`. It is the Gaussian
counterpart of `truncSecondMomentTailBudget`.
-/
def gaussianTruncSecondMomentTailBudget {N k : ℕ}
    (low tail : (Fin N → ℝ) → Fin k → ℝ) : ℝ :=
  ∑ i : Fin k,
    (Real.sqrt (gaussianMean N fun z : Fin N → ℝ => (low z i) ^ (2 : ℕ)) *
        Real.sqrt (gaussianMean N fun z : Fin N → ℝ => (tail z i) ^ (2 : ℕ)) +
      gaussianMean N fun z : Fin N → ℝ => (tail z i) ^ (2 : ℕ))

/--
If `low + tail` takes values in `[0,1]^k` and the coordinates of `low` and `tail` are square
integrable under the standard Gaussian law, then the Gaussian means of `ζ(low + tail)` and
`ζ(low)` differ by at most `gaussianTruncSecondMomentTailBudget low tail`. This is the Gaussian
counterpart of `FiniteProbabilityMass.abs_avg_trunc_add_sub_avg_trunc_le_secondMoment_tail`.
-/
theorem abs_gaussianMean_trunc_add_sub_gaussianMean_trunc_le_secondMoment_tail
    {N k : ℕ}
    (low tail : (Fin N → ℝ) → Fin k → ℝ)
    (hfull_int :
      Integrable
        (fun z : Fin N → ℝ => trunc (fun i : Fin k => low z i + tail z i))
        (gaussianPi N))
    (hlow_int :
      Integrable (fun z : Fin N → ℝ => trunc (low z)) (gaussianPi N))
    (hlow_meas :
      ∀ i : Fin k, AEStronglyMeasurable (fun z : Fin N → ℝ => low z i)
        (gaussianPi N))
    (htail_meas :
      ∀ i : Fin k, AEStronglyMeasurable (fun z : Fin N → ℝ => tail z i)
        (gaussianPi N))
    (hlow_sq :
      ∀ i : Fin k,
        Integrable (fun z : Fin N → ℝ => (low z i) ^ (2 : ℕ)) (gaussianPi N))
    (htail_sq :
      ∀ i : Fin k,
        Integrable (fun z : Fin N → ℝ => (tail z i) ^ (2 : ℕ)) (gaussianPi N))
    (hmem : ∀ z : Fin N → ℝ, ∀ i : Fin k,
      0 ≤ low z i + tail z i ∧ low z i + tail z i ≤ 1) :
    |gaussianMean N (fun z : Fin N → ℝ =>
        trunc (fun i : Fin k => low z i + tail z i)) -
      gaussianMean N (fun z : Fin N → ℝ => trunc (low z))|
      ≤ gaussianTruncSecondMomentTailBudget low tail := by
  let μ := gaussianPi N
  let full : (Fin N → ℝ) → ℝ :=
    fun z => trunc (fun i : Fin k => low z i + tail z i)
  let lowTrunc : (Fin N → ℝ) → ℝ :=
    fun z => trunc (low z)
  let pointTail : (Fin N → ℝ) → ℝ :=
    fun z => ∑ i : Fin k, (|low z i * tail z i| + tail z i ^ (2 : ℕ))
  have : IsProbabilityMeasure μ := by
    dsimp [μ, gaussianPi]
    infer_instance
  have hfull_int_mu : Integrable full μ := by
    simpa [full, μ] using hfull_int
  have hlow_int_mu : Integrable lowTrunc μ := by
    simpa [lowTrunc, μ] using hlow_int
  have hdiff_int : Integrable (fun z : Fin N → ℝ => full z - lowTrunc z) μ :=
    hfull_int_mu.sub hlow_int_mu
  have hprod_int :
      ∀ i : Fin k,
        Integrable (fun z : Fin N → ℝ => |low z i * tail z i|) μ := by
    intro i
    have h :=
      integrable_abs_mul_abs_of_integrable_sq
        (μ := μ) (f := fun z : Fin N → ℝ => low z i)
        (g := fun z : Fin N → ℝ => tail z i)
        (hlow_meas i) (htail_meas i)
        (by simpa [μ] using hlow_sq i)
        (by simpa [μ] using htail_sq i)
    simpa [abs_mul] using h
  have hpointTail_int : Integrable pointTail μ := by
    unfold pointTail
    refine integrable_finsetSum
      (s := (Finset.univ : Finset (Fin k))) ?_
    intro i _hi
    exact (hprod_int i).add (by simpa [μ] using htail_sq i)
  have hmean_eq :
      gaussianMean N full - gaussianMean N lowTrunc =
        ∫ z : Fin N → ℝ, full z - lowTrunc z ∂μ := by
    unfold gaussianMean
    change (∫ z : Fin N → ℝ, full z ∂μ) -
        (∫ z : Fin N → ℝ, lowTrunc z ∂μ)
      = ∫ z : Fin N → ℝ, full z - lowTrunc z ∂μ
    rw [integral_sub hfull_int_mu hlow_int_mu]
  have habs :
      |∫ z : Fin N → ℝ, full z - lowTrunc z ∂μ|
        ≤ ∫ z : Fin N → ℝ, |full z - lowTrunc z| ∂μ :=
    MeasureTheory.abs_integral_le_integral_abs
  have hpoint :
      ∀ z : Fin N → ℝ, |full z - lowTrunc z| ≤ pointTail z := by
    intro z
    simpa [full, lowTrunc, pointTail] using
      abs_trunc_add_sub_trunc_le_sum_abs_mul_add_sq_tail
        (a := low z) (b := tail z) (hmem z)
  have hmono :
      (∫ z : Fin N → ℝ, |full z - lowTrunc z| ∂μ)
        ≤ ∫ z : Fin N → ℝ, pointTail z ∂μ :=
    integral_mono hdiff_int.abs hpointTail_int hpoint
  have htail_integral :
      (∫ z : Fin N → ℝ, pointTail z ∂μ)
        ≤ gaussianTruncSecondMomentTailBudget low tail := by
    unfold pointTail gaussianTruncSecondMomentTailBudget
    rw [integral_finsetSum]
    · refine Finset.sum_le_sum ?_
      intro i _hi
      rw [integral_add]
      · have hcs :=
          integral_abs_mul_abs_le_sqrt_integral_sq_mul_sqrt_integral_sq
            (μ := μ) (f := fun z : Fin N → ℝ => low z i)
            (g := fun z : Fin N → ℝ => tail z i)
            (hlow_meas i) (htail_meas i)
            (by simpa [μ] using hlow_sq i)
            (by simpa [μ] using htail_sq i)
        have hcs' :
            (∫ z : Fin N → ℝ, |low z i * tail z i| ∂μ)
              ≤
            Real.sqrt (∫ z : Fin N → ℝ, low z i ^ (2 : ℕ) ∂μ) *
              Real.sqrt (∫ z : Fin N → ℝ, tail z i ^ (2 : ℕ) ∂μ) := by
          simpa [abs_mul] using hcs
        calc
          (∫ z : Fin N → ℝ, |low z i * tail z i| ∂μ) +
              ∫ z : Fin N → ℝ, tail z i ^ (2 : ℕ) ∂μ
              ≤
            Real.sqrt (∫ z : Fin N → ℝ, low z i ^ (2 : ℕ) ∂μ) *
                Real.sqrt (∫ z : Fin N → ℝ, tail z i ^ (2 : ℕ) ∂μ) +
              ∫ z : Fin N → ℝ, tail z i ^ (2 : ℕ) ∂μ := by
              exact add_le_add hcs' (le_refl _)
          _ =
            Real.sqrt (gaussianMean N fun z : Fin N → ℝ =>
                low z i ^ (2 : ℕ)) *
                Real.sqrt (gaussianMean N fun z : Fin N → ℝ =>
                  tail z i ^ (2 : ℕ)) +
              gaussianMean N fun z : Fin N → ℝ => tail z i ^ (2 : ℕ) := by
              simp [gaussianMean, μ, gaussianPi]
      · exact hprod_int i
      · exact by simpa [μ] using htail_sq i
    · intro i _hi
      exact (hprod_int i).add (by simpa [μ] using htail_sq i)
  calc
    |gaussianMean N (fun z : Fin N → ℝ =>
        trunc (fun i : Fin k => low z i + tail z i)) -
      gaussianMean N (fun z : Fin N → ℝ => trunc (low z))|
        = |gaussianMean N full - gaussianMean N lowTrunc| := by
          simp [full, lowTrunc]
    _ = |∫ z : Fin N → ℝ, full z - lowTrunc z ∂μ| := by
          rw [hmean_eq]
    _ ≤ ∫ z : Fin N → ℝ, |full z - lowTrunc z| ∂μ := habs
    _ ≤ ∫ z : Fin N → ℝ, pointTail z ∂μ := hmono
    _ ≤ gaussianTruncSecondMomentTailBudget low tail := htail_integral

end

end Invariance.Mossel
