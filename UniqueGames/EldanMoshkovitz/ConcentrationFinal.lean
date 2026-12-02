import UniqueGames.EldanMoshkovitz.ConcentrationAnalytic

/-!
# Theorems 6.1 and 1.8 of Eldan–Moshkovitz

Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games* (ECCC TR20-093). This
file states the paper's two main analytic results for a uniformly random hyperplane and a
`0`-homogeneous `f`: the second-moment bound on the restriction defect (Theorem 6.1,
`concentration_second_moment`) and the concentration of the degree-`d` part (Theorem 1.8,
`concentration_degree_d`). Both are derived from the per-level bound
`exists_lintegral_sum_levelDefectSq_le`, proved in
`UniqueGames.EldanMoshkovitz.ConcentrationAnalytic`.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Filter

noncomputable section

/-- The per-level form of Theorem 6.1: for a uniform frame law `ν` and a measurable
`0`-homogeneous `f ∈ L²(γⁿ)`, the `ν`-average of `∑_{k ≤ d} ‖(f|_V)^{=k} − (f^{=k})|_V‖²` is at
most `C ‖f‖₂² / n²`, with `C` depending only on `d`. -/
theorem exists_lintegral_sum_levelDefectSq_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m n : ℕ), 2 ≤ n → m + 1 = n →
      ∀ (ν : Measure (Matrix (Fin m) (Fin n) ℝ)), IsUniformFrameLaw ν →
      ∀ (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n)),
        Measurable f →
        IsZeroHomogeneous f →
        ∀ hres : ∀ A : Matrix (Fin m) (Fin n) ℝ, MemLp (restrictFun A f) 2 (gaussianPi m),
        ∫⁻ A, ∑ k ∈ Finset.range (d + 1), levelDefectSq k f hres A ∂ν
          ≤ ENNReal.ofReal (C * ‖hf.toLp f‖ ^ 2 / (n : ℝ) ^ 2) :=
  scratch_exists_lintegral_sum_levelDefectSq_le d

/-- **Theorem 6.1 (second moment of the restriction defect).** For a uniformly random hyperplane
and `0`-homogeneous `f`,

`E_Θ ‖(f|_{Θ^⊥})^{≤ d} − (f^{≤ d})|_{Θ^⊥}‖₂² ≤ C_d · ‖f‖₂² / n²`.

This follows from the per-level form `exists_lintegral_sum_levelDefectSq_le`, which is what the
paper proves, by the Cauchy–Schwarz bound `lintegral_restrictionDefectSq_le_of_sum` of
`UniqueGames.EldanMoshkovitz.DefectAggregation`, with constant `(d + 1) · C`. -/
theorem concentration_second_moment (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m n : ℕ), 2 ≤ n → m + 1 = n →
      ∀ (ν : Measure (Matrix (Fin m) (Fin n) ℝ)), IsUniformFrameLaw ν →
      ∀ (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n)),
        Measurable f →
        IsZeroHomogeneous f →
        ∀ hres : ∀ A : Matrix (Fin m) (Fin n) ℝ, MemLp (restrictFun A f) 2 (gaussianPi m),
        ∫⁻ A, ENNReal.ofReal (‖restrictionDefect d f A (hres A)‖ ^ 2) ∂ν
          ≤ ENNReal.ofReal (C * ‖hf.toLp f‖ ^ 2 / (n : ℝ) ^ 2) := by
  obtain ⟨C0, hC0, hleaf⟩ := exists_lintegral_sum_levelDefectSq_le d
  refine ⟨((d : ℝ) + 1) * C0, by positivity, ?_⟩
  intro m n hn hmn ν hν f hf hfmeas hhom hres
  have hsum := hleaf m n hn hmn ν hν f hf hfmeas hhom hres
  have hagg := lintegral_restrictionDefectSq_le_of_sum (μ := ν) d f hres hsum
  refine le_trans hagg ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp

/-- **Theorem 1.8 (concentration of the degree-`d` part).** For every `d` and every `ε > 0` there
is a constant `C`, depending only on `d` and `ε` (not on the dimension, the law of the hyperplane,
or `f`), such that for a uniformly random hyperplane the restriction defect is at most
`C ‖f‖₂ / n` except on a set of hyperplanes of measure at most `ε`.

The conclusion bounds `ν.real` of the set of bad hyperplanes, which makes sense whether or not
that set is measurable. The hypothesis that the norm of the defect is `AEMeasurable` is needed to
apply Chebyshev's inequality.

The proof applies Chebyshev's inequality to `concentration_second_moment`, with
`C = √(C₀ / ε)` for the constant `C₀` of Theorem 6.1. When `‖f‖₂ = 0`, the second-moment bound
shows directly that the defect vanishes almost everywhere. -/
theorem concentration_degree_d (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m n : ℕ), 2 ≤ n → m + 1 = n →
      ∀ (ν : Measure (Matrix (Fin m) (Fin n) ℝ)), IsUniformFrameLaw ν →
      ∀ (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n)),
        Measurable f →
        IsZeroHomogeneous f →
        ∀ hres : ∀ A : Matrix (Fin m) (Fin n) ℝ, MemLp (restrictFun A f) 2 (gaussianPi m),
        AEMeasurable (fun A => ‖restrictionDefect d f A (hres A)‖) ν →
        ν.real {A : Matrix (Fin m) (Fin n) ℝ |
            ¬ (‖restrictionDefect d f A (hres A)‖ ≤ C * ‖hf.toLp f‖ / (n : ℝ))} ≤ ε := by
  obtain ⟨C0, hC0, hbound⟩ := concentration_second_moment d
  refine ⟨Real.sqrt (C0 / ε), Real.sqrt_pos.2 (div_pos hC0 hε), ?_⟩
  intro m n hn hmn ν hν f hf hfmeas hhom hres hmeas
  set C : ℝ := Real.sqrt (C0 / ε) with hCdef
  set L : ℝ := ‖hf.toLp f‖ with hLdef
  set g : Matrix (Fin m) (Fin n) ℝ → ENNReal :=
    fun A => ENNReal.ofReal (‖restrictionDefect d f A (hres A)‖ ^ 2) with hgdef
  set Bad : Set (Matrix (Fin m) (Fin n) ℝ) :=
    {A | ¬ (‖restrictionDefect d f A (hres A)‖ ≤ C * L / (n : ℝ))} with hBad
  have hgmeas : AEMeasurable g ν := (hmeas.pow_const 2).ennreal_ofReal
  have hint := hbound m n hn hmn ν hν f hf hfmeas hhom hres
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have hn1 : 1 ≤ n := by omega
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  have hCpos : 0 < C := Real.sqrt_pos.2 (div_pos hC0 hε)
  have hLnonneg : 0 ≤ L := norm_nonneg _
  by_cases hL : L = 0
  · -- Case `‖f‖₂ = 0`: the second moment vanishes, so the defect vanishes a.e.
    have hzero : ∫⁻ A, g A ∂ν = 0 := by
      refine le_antisymm ?_ bot_le
      have : ENNReal.ofReal (C0 * L ^ 2 / (n : ℝ) ^ 2) = 0 := by
        rw [hL]
        simp
      rw [← this]
      exact hint
    have hae : g =ᵐ[ν] 0 := (lintegral_eq_zero_iff' hgmeas).1 hzero
    have hsub : Bad ⊆ {A | g A ≠ 0} := by
      intro A hA
      simp only [hBad, Set.mem_ofPred_eq, not_le] at hA
      simp only [hgdef, Set.mem_ofPred_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      have hpos : 0 < ‖restrictionDefect d f A (hres A)‖ := by
        have h0 : C * L / (n : ℝ) = 0 := by rw [hL]; simp
        rw [h0] at hA
        exact hA
      positivity
    have hnull : ν {A | g A ≠ 0} = 0 := by
      have := hae
      rw [Filter.EventuallyEq, ae_iff] at this
      simpa using this
    have : ν Bad = 0 := measure_mono_null hsub hnull
    simp only [Measure.real, this]
    simpa using hε.le
  · -- Case `‖f‖₂ > 0`: Chebyshev's inequality.
    have hLpos : 0 < L := lt_of_le_of_ne hLnonneg (Ne.symm hL)
    set t : ℝ := C * L / (n : ℝ) with htdef
    have htpos : 0 < t := by positivity
    have hsub : Bad ⊆ {A | ENNReal.ofReal (t ^ 2) ≤ g A} := by
      intro A hA
      simp only [hBad, Set.mem_ofPred_eq, not_le] at hA
      simp only [hgdef, Set.mem_ofPred_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      exact pow_le_pow_left₀ htpos.le hA.le 2
    have hcheb : ν {A | ENNReal.ofReal (t ^ 2) ≤ g A}
        ≤ (∫⁻ A, g A ∂ν) / ENNReal.ofReal (t ^ 2) :=
      meas_ge_le_lintegral_div hgmeas
        (ENNReal.ofReal_pos.2 (by positivity : (0:ℝ) < t ^ 2)).ne' ENNReal.ofReal_ne_top
    have ht2 : t ^ 2 = C0 * L ^ 2 / (ε * (n : ℝ) ^ 2) := by
      have hC2 : C ^ 2 = C0 / ε := Real.sq_sqrt (le_of_lt (div_pos hC0 hε))
      rw [htdef, div_pow, mul_pow, hC2]
      field_simp
    have hratio : ENNReal.ofReal (C0 * L ^ 2 / (n : ℝ) ^ 2) / ENNReal.ofReal (t ^ 2)
        = ENNReal.ofReal ε := by
      rw [ht2, ← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1
      field_simp
    have hfinal : ν Bad ≤ ENNReal.ofReal ε := by
      refine le_trans (measure_mono hsub) (le_trans hcheb ?_)
      rw [← hratio]
      exact ENNReal.div_le_div_right hint _
    have : (ν Bad).toReal ≤ ε := by
      have h1 : (ν Bad).toReal ≤ (ENNReal.ofReal ε).toReal :=
        ENNReal.toReal_mono (by simp) hfinal
      simpa [ENNReal.toReal_ofReal hε.le] using h1
    simpa [Measure.real] using this


end

end UniqueGames.EldanMoshkovitz
