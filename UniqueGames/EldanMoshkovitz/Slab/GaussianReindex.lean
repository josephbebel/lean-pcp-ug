import UniqueGames.EldanMoshkovitz.Slab.FixedEquator
import Gaussian.Linear.PiSplitLast

/-!
# Gaussian reindexing of a coordinate slab

This file performs the change of variables at the start of the one-slab argument in
Proposition 6.2.2 of Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games*.
The sphere law is the normalization of a standard Gaussian vector, and `Gaussian.splitLast`
splits that vector into its first `N` coordinates `y` and its last coordinate `t`
(`integral_sphereLaw_last_slab_reindex`).  For fixed `y ≠ 0` and `0 < ε < 1`, the slab condition
`|θ_last| ≤ ε` becomes `|t| ≤ ε ‖y‖ / √(1 − ε²)` (`integral_coordinate_slab_eq_interval`).
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators ENNReal Interval Topology
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Set Filter

noncomputable section

/-- The slab integral over the sphere law, written as an iterated Gaussian integral over the
first `N` coordinates `y` and the last coordinate `t` of a Gaussian vector normalized to the
sphere. -/
theorem integral_sphereLaw_last_slab_reindex
    {N : ℕ} {ε : ℝ} {G : (Fin (N + 1) → ℝ) → ℝ}
    (hG : Integrable
      (fun θ => if |θ (Fin.last N)| ≤ ε then G θ else 0)
      (sphereLaw (N + 1))) :
    ∫ θ, (if |θ (Fin.last N)| ≤ ε then G θ else 0) ∂(sphereLaw (N + 1)) =
      ∫ y, ∫ t,
        (if |normalizePi (Slice.HarmonicDecomp.extendLast y t) (Fin.last N)| ≤ ε then
          G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
          ∂(gaussianReal 0 1) ∂(gaussianPi N) := by
  let F : (Fin (N + 1) → ℝ) → ℝ :=
    fun θ => if |θ (Fin.last N)| ≤ ε then G θ else 0
  have hF : Integrable F (sphereLaw (N + 1)) := by
    simpa [F] using hG
  have hm : MeasurePreserving
      (fun p : (Fin N → ℝ) × ℝ =>
        normalizePi ((Gaussian.splitLast N).symm p))
      ((gaussianPi N).prod (gaussianReal 0 1)) (sphereLaw (N + 1)) := by
    refine ⟨measurable_normalizePi.comp (Gaussian.splitLast N).symm.measurable, ?_⟩
    have hfun : (fun p : (Fin N → ℝ) × ℝ =>
        normalizePi ((Gaussian.splitLast N).symm p)) =
        normalizePi ∘ (Gaussian.splitLast N).symm := by
      rfl
    rw [sphereLaw, hfun, ← MeasureTheory.Measure.map_map measurable_normalizePi
      (Gaussian.splitLast N).symm.measurable,
      Gaussian.gaussianPi_map_splitLast_symm]
  have hFa : AEStronglyMeasurable F (sphereLaw (N + 1)) :=
    hF.aestronglyMeasurable
  have hFmap : AEStronglyMeasurable F
      (((gaussianPi N).prod (gaussianReal 0 1)).map
        (fun p : (Fin N → ℝ) × ℝ =>
          normalizePi ((Gaussian.splitLast N).symm p))) := by
    rw [hm.map_eq]
    exact hFa
  have hFp : Integrable
      (F ∘ fun p : (Fin N → ℝ) × ℝ =>
        normalizePi ((Gaussian.splitLast N).symm p))
      ((gaussianPi N).prod (gaussianReal 0 1)) := by
    rw [← integrable_map_measure hFmap hm.measurable.aemeasurable, hm.map_eq]
    exact hF
  have hmap :
      ∫ θ, F θ ∂(sphereLaw (N + 1)) =
        ∫ p, F ((fun p : (Fin N → ℝ) × ℝ =>
          normalizePi ((Gaussian.splitLast N).symm p)) p)
          ∂((gaussianPi N).prod (gaussianReal 0 1)) := by
    rw [← integral_map hm.measurable.aemeasurable hFmap, hm.map_eq]
  calc
    ∫ θ, (if |θ (Fin.last N)| ≤ ε then G θ else 0) ∂(sphereLaw (N + 1)) =
        ∫ θ, F θ ∂(sphereLaw (N + 1)) := by rfl
    _ = ∫ p, F ((fun p : (Fin N → ℝ) × ℝ =>
          normalizePi ((Gaussian.splitLast N).symm p)) p)
          ∂((gaussianPi N).prod (gaussianReal 0 1)) := hmap
    _ = ∫ y, ∫ t,
        (if |normalizePi (Slice.HarmonicDecomp.extendLast y t) (Fin.last N)| ≤ ε then
          G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
          ∂(gaussianReal 0 1) ∂(gaussianPi N) := by
      have hprod := integral_prod _ hFp
      simpa [Function.comp_def, F, Gaussian.splitLast,
        Slice.HarmonicDecomp.extendLast, Fin.lastCases] using hprod

/-- For `y ≠ 0` and `0 < ε < 1`, the Gaussian integral over `t` of the slab indicator equals the
integral of `G((y, t)/‖(y, t)‖) φ(t)` over `|t| ≤ ε ‖y‖ / √(1 − ε²)`, with `φ` the standard
Gaussian density. -/
theorem integral_coordinate_slab_eq_interval
    {N : ℕ} {y : Fin N → ℝ} (hy : y ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {G : (Fin (N + 1) → ℝ) → ℝ} :
    ∫ t, (if |normalizePi (Slice.HarmonicDecomp.extendLast y t) (Fin.last N)| ≤ ε then
      G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
      ∂(gaussianReal 0 1) =
      ∫ t in
        -((ε / Real.sqrt (1 - ε ^ 2)) * radialNorm y)..
        ((ε / Real.sqrt (1 - ε ^ 2)) * radialNorm y),
        G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
          gaussianPDFReal 0 1 t := by
  let a : ℝ := (ε / Real.sqrt (1 - ε ^ 2)) * radialNorm y
  let h : ℝ → ℝ := fun t =>
    G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
      gaussianPDFReal 0 1 t
  have hpdf :
      ∫ t, (if |normalizePi (Slice.HarmonicDecomp.extendLast y t) (Fin.last N)| ≤ ε then
        G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
        ∂(gaussianReal 0 1) =
      ∫ t, gaussianPDFReal 0 1 t *
        (if |normalizePi (Slice.HarmonicDecomp.extendLast y t) (Fin.last N)| ≤ ε then
          G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    congr 1
  have hfun :
      (fun t => gaussianPDFReal 0 1 t *
        (if |normalizePi (Slice.HarmonicDecomp.extendLast y t) (Fin.last N)| ≤ ε then
          G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)) =
      (Set.Icc (-a) a).indicator h := by
    funext t
    by_cases hc : |normalizePi (Slice.HarmonicDecomp.extendLast y t) (Fin.last N)| ≤ ε
    · have habs : |t| ≤ a := by
        dsimp [a]
        exact (slab_condition_extendLast hy hε hε1).1 hc
      have hi : t ∈ Set.Icc (-a) a := (abs_le).1 habs
      simp [h, hc, hi, mul_comm]
    · have hnabs : ¬ |t| ≤ a := by
        intro ht
        exact hc ((slab_condition_extendLast hy hε hε1).2 (by simpa [a] using ht))
      have hi : t ∉ Set.Icc (-a) a := by
        intro ht
        exact hnabs ((abs_le).2 ht)
      simp [h, hc, hi]
  calc
    ∫ t, (if |normalizePi (Slice.HarmonicDecomp.extendLast y t) (Fin.last N)| ≤ ε then
        G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
        ∂(gaussianReal 0 1) =
        ∫ t, gaussianPDFReal 0 1 t *
          (if |normalizePi (Slice.HarmonicDecomp.extendLast y t) (Fin.last N)| ≤ ε then
            G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0) := hpdf
    _ = ∫ t, (Set.Icc (-a) a).indicator h t := by
      rw [hfun]
    _ = ∫ t in Set.Icc (-a) a, h t := integral_indicator measurableSet_Icc
    _ = ∫ t in Set.Ioc (-a) a, h t := integral_Icc_eq_integral_Ioc
    _ = ∫ t in -a..a, h t := by
      rw [intervalIntegral.integral_of_le]
      have hq : 0 < y ⬝ᵥ y := dotProduct_self_pos hy
      have hr : 0 < radialNorm y := by
        change 0 < Real.sqrt (y ⬝ᵥ y)
        exact Real.sqrt_pos.2 hq
      have he : 0 < 1 - ε ^ 2 := by nlinarith
      have ha : 0 ≤ a := by
        dsimp [a]
        exact (mul_pos (div_pos hε (Real.sqrt_pos.2 he)) hr).le
      linarith
    _ = ∫ t in
        -((ε / Real.sqrt (1 - ε ^ 2)) * radialNorm y)..
        ((ε / Real.sqrt (1 - ε ^ 2)) * radialNorm y),
        G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
          gaussianPDFReal 0 1 t := by rfl

end
end UniqueGames.EldanMoshkovitz
