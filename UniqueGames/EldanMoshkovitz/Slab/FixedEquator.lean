import UniqueGames.EldanMoshkovitz.Slab.ScalarLimit
import UniqueGames.EldanMoshkovitz.Slab.RadialFactorization

/-!
# The coordinate slab for a fixed tail vector

In the one-slab part of Proposition 6.2.2 of Eldan–Moshkovitz, *Reduction From Non-Unique Games
To Boolean Unique Games*, the sphere law is the normalization of a Gaussian vector `(y, t)` with
`y ∈ ℝᴺ`.  This file fixes a nonzero `y` and computes the limit of the normalized integral over
the last Gaussian coordinate `t` (`tendsto_coordinate_slice`).
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators ENNReal Interval Topology
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Set Filter

noncomputable section

lemma dotProduct_extendLast {N : ℕ} (y : Fin N → ℝ) (t : ℝ) :
    Slice.HarmonicDecomp.extendLast y t ⬝ᵥ Slice.HarmonicDecomp.extendLast y t =
      y ⬝ᵥ y + t ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_castSucc,
    Slice.HarmonicDecomp.extendLast_castSucc, Slice.HarmonicDecomp.extendLast_last]
  ring

lemma normalizePi_extendLast_last {N : ℕ} (y : Fin N → ℝ) (t : ℝ) :
    normalizePi (Slice.HarmonicDecomp.extendLast y t) (Fin.last N) =
      (Real.sqrt (y ⬝ᵥ y + t ^ 2))⁻¹ * t := by
  simp [normalizePi, dotProduct_extendLast,
    Slice.HarmonicDecomp.extendLast_last]

lemma normalizePi_extendLast_zero {N : ℕ} (y : Fin N → ℝ) :
    normalizePi (Slice.HarmonicDecomp.extendLast y 0) =
      equatorialEmbedding N (Fin.last N) (normalizePi y) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [normalizePi, Pi.smul_apply, smul_eq_mul,
      dotProduct_extendLast, equatorialEmbedding_apply_same,
      Slice.HarmonicDecomp.extendLast_last]
    simp
  · intro j
    simp only [normalizePi, Pi.smul_apply, smul_eq_mul,
      dotProduct_extendLast, Slice.HarmonicDecomp.extendLast_castSucc]
    have hj : (Fin.last N).succAbove j = j.castSucc :=
      Fin.succAbove_last_apply j
    rw [← hj]
    rw [equatorialEmbedding_apply_succAbove]
    simp

lemma slab_condition_extendLast {N : ℕ} {y : Fin N → ℝ} {t ε : ℝ}
    (hy : y ≠ 0) (hε : 0 < ε) (hε1 : ε < 1) :
    |normalizePi (Slice.HarmonicDecomp.extendLast y t) (Fin.last N)| ≤ ε ↔
      |t| ≤ (ε / Real.sqrt (1 - ε ^ 2)) * radialNorm y := by
  have hq : 0 < y ⬝ᵥ y := dotProduct_self_pos hy
  have hqt : 0 < y ⬝ᵥ y + t ^ 2 := by positivity
  have hs : 0 < Real.sqrt (y ⬝ᵥ y + t ^ 2) := Real.sqrt_pos.2 hqt
  have he : 0 < 1 - ε ^ 2 := by nlinarith
  have hr : 0 < Real.sqrt (1 - ε ^ 2) := Real.sqrt_pos.2 he
  have hs2 : (Real.sqrt (y ⬝ᵥ y + t ^ 2)) ^ 2 = y ⬝ᵥ y + t ^ 2 :=
    Real.sq_sqrt hqt.le
  have hr2 : (Real.sqrt (1 - ε ^ 2)) ^ 2 = 1 - ε ^ 2 :=
    Real.sq_sqrt he.le
  have hy2 : (Real.sqrt (y ⬝ᵥ y)) ^ 2 = y ⬝ᵥ y :=
    Real.sq_sqrt hq.le
  rw [normalizePi_extendLast_last, abs_mul, abs_inv, abs_of_pos hs]
  rw [show (Real.sqrt (y ⬝ᵥ y + t ^ 2))⁻¹ * |t| =
      |t| / Real.sqrt (y ⬝ᵥ y + t ^ 2) by ring]
  rw [show (ε / Real.sqrt (1 - ε ^ 2)) * radialNorm y =
      (ε * Real.sqrt (y ⬝ᵥ y)) / Real.sqrt (1 - ε ^ 2) by
    simp [radialNorm]
    ring]
  rw [div_le_iff₀ hs, le_div_iff₀ hr]
  constructor
  · intro h
    have hsq : |t| ^ 2 ≤ (ε * Real.sqrt (y ⬝ᵥ y + t ^ 2)) ^ 2 :=
      (sq_le_sq₀ (abs_nonneg t) (mul_nonneg hε.le (Real.sqrt_nonneg _))).2 h
    have hcross : (|t| * Real.sqrt (1 - ε ^ 2)) ^ 2 ≤
        (ε * Real.sqrt (y ⬝ᵥ y)) ^ 2 := by
      nlinarith [sq_abs t, hs2, hr2, hy2]
    exact (sq_le_sq₀ (mul_nonneg (abs_nonneg t) (Real.sqrt_nonneg _))
      (mul_nonneg hε.le (Real.sqrt_nonneg _))).1 hcross
  · intro h
    have hsq : (|t| * Real.sqrt (1 - ε ^ 2)) ^ 2 ≤
        (ε * Real.sqrt (y ⬝ᵥ y)) ^ 2 :=
      (sq_le_sq₀ (mul_nonneg (abs_nonneg t) (Real.sqrt_nonneg _))
        (mul_nonneg hε.le (Real.sqrt_nonneg _))).2 h
    have hleft : |t| ^ 2 ≤ (ε * Real.sqrt (y ⬝ᵥ y + t ^ 2)) ^ 2 := by
      nlinarith [sq_abs t, hs2, hr2, hy2]
    exact (sq_le_sq₀ (abs_nonneg t) (mul_nonneg hε.le (Real.sqrt_nonneg _))).1 hleft

lemma continuous_normalize_extendLast {N : ℕ} {y : Fin N → ℝ} (hy : y ≠ 0) :
    Continuous (fun t : ℝ => normalizePi (Slice.HarmonicDecomp.extendLast y t)) := by
  have hq : 0 < y ⬝ᵥ y := dotProduct_self_pos hy
  have harg : Continuous (fun t : ℝ => y ⬝ᵥ y + t ^ 2) :=
    continuous_const.add (continuous_id.pow 2)
  have hroot : Continuous (fun t : ℝ => Real.sqrt (y ⬝ᵥ y + t ^ 2)) :=
    Real.continuous_sqrt.comp harg
  have hroot_ne : ∀ t : ℝ, Real.sqrt (y ⬝ᵥ y + t ^ 2) ≠ 0 := by
    intro t
    have hqt : 0 < y ⬝ᵥ y + t ^ 2 := by nlinarith [sq_nonneg t]
    exact (Real.sqrt_pos.2 hqt).ne'
  have hinv : Continuous (fun t : ℝ => (Real.sqrt (y ⬝ᵥ y + t ^ 2))⁻¹) :=
    hroot.inv₀ hroot_ne
  have hext : Continuous (fun t => Slice.HarmonicDecomp.extendLast y t) := by
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ ?_ i
    · convert (continuous_id : Continuous (id : ℝ → ℝ)) using 1
      ext t
      simp [Slice.HarmonicDecomp.extendLast]
    · intro j
      convert (continuous_const : Continuous (fun _ : ℝ => y j)) using 1
      ext t
      simp [Slice.HarmonicDecomp.extendLast]
  have heq : (fun t => normalizePi (Slice.HarmonicDecomp.extendLast y t)) =
      (fun t => (Real.sqrt (y ⬝ᵥ y + t ^ 2))⁻¹ •
        Slice.HarmonicDecomp.extendLast y t) := by
    funext t
    simp [normalizePi, dotProduct_extendLast]
  rw [heq]
  exact hinv.smul hext

/-- If `a ε → 0` with `a ε > 0` and `a ε / ε → r` as `ε → 0⁺`, then for continuous `φ`,
`ε⁻¹ ∫_{-a ε}^{a ε} φ → 2 r φ(0)`. -/
lemma tendsto_variable_symmetric_slab_integral_of_continuous
    {φ : ℝ → ℝ} (hφ : Continuous φ)
    {a : ℝ → ℝ} {r : ℝ}
    (ha0 : Tendsto a (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) (𝓝 (0 : ℝ)))
    (ha_pos : ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ), 0 < a ε)
    (haratio : Tendsto (fun ε => a ε / ε)
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) (𝓝 r)) :
    Tendsto (fun ε : ℝ => (1 / ε) * ∫ t in -(a ε)..a ε, φ t)
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝 (2 * r * φ 0)) := by
  let l : Filter ℝ := 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)
  have ha_within : Tendsto a l (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨ha0, ?_⟩
    filter_upwards [ha_pos] with ε hε
    exact hε
  have havg := (tendsto_symmetric_slab_integral_of_continuous hφ).comp ha_within
  have hprod := haratio.mul havg
  have hprod' : Tendsto
      (fun ε => (a ε / ε) * ((1 / a ε) * ∫ t in -(a ε)..a ε, φ t))
      l (𝓝 (2 * r * φ 0)) := by
    convert hprod using 1
    · simp only [Function.comp_apply]
    · ring_nf
  have hevent : ∀ᶠ ε in l, ε ≠ 0 ∧ a ε ≠ 0 := by
    filter_upwards [eventually_mem_nhdsWithin, ha_pos] with ε hε hεa
    exact ⟨ne_of_gt hε, ne_of_gt hεa⟩
  refine hprod'.congr' ?_
  filter_upwards [hevent] with ε hε
  rcases hε with ⟨hε0, haε0⟩
  field_simp

/-- For fixed nonzero `y ∈ ℝᴺ` and continuous `G`, as `ε → 0⁺`, the normalized integral over the
last coordinate `t ∈ [-a ε, a ε]`, `a ε = ε ‖y‖ / √(1 − ε²)`, of `G((y, t)/‖(y, t)‖) φ(t)`
tends to `2 ‖y‖ G(ι(y/‖y‖)) φ(0)`, where `φ` is the standard Gaussian density and `ι` the
equatorial embedding. -/
theorem tendsto_coordinate_slice {N : ℕ} {y : Fin N → ℝ} (hy : y ≠ 0)
    {G : (Fin (N + 1) → ℝ) → ℝ} (hG : Continuous G) :
    Tendsto
      (fun ε : ℝ =>
        (1 / ε) * ∫ t in
          -((ε / Real.sqrt (1 - ε ^ 2)) * radialNorm y)..
          ((ε / Real.sqrt (1 - ε ^ 2)) * radialNorm y),
          G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
            ProbabilityTheory.gaussianPDFReal 0 1 t)
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝 (2 * radialNorm y *
        (G (equatorialEmbedding N (Fin.last N) (normalizePi y)) *
          ProbabilityTheory.gaussianPDFReal 0 1 0))) := by
  let l : Filter ℝ := 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)
  let a : ℝ → ℝ := fun ε => (ε / Real.sqrt (1 - ε ^ 2)) * radialNorm y
  have hq : 0 < y ⬝ᵥ y := dotProduct_self_pos hy
  have hr : 0 < radialNorm y := by
    change 0 < Real.sqrt (y ⬝ᵥ y)
    exact Real.sqrt_pos.2 hq
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ l := by
    refine mem_nhdsWithin.2 ⟨Set.Iio 1, isOpen_Iio, ?_, ?_⟩
    · exact mem_Iio.2 one_pos
    · intro ε hε
      exact ⟨hε.2, hε.1⟩
  have hroot : Tendsto (fun ε : ℝ => Real.sqrt (1 - ε ^ 2)) l (𝓝 (1 : ℝ)) := by
    have hid : Tendsto (fun ε : ℝ => ε) l (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hpow : Tendsto (fun ε : ℝ => ε ^ 2) l (𝓝 (0 : ℝ)) := by
      have h := hid.pow 2
      norm_num at h
      exact h
    have hconst1 : Tendsto (fun _ : ℝ => (1 : ℝ)) l (𝓝 1) := tendsto_const_nhds
    have harg' := hconst1.sub hpow
    norm_num at harg'
    have hcomp := (Real.continuous_sqrt.tendsto (1 : ℝ)).comp harg'
    have hfun : (Real.sqrt ∘ (fun ε : ℝ => (1 : ℝ) - ε ^ 2)) =
        (fun ε : ℝ => Real.sqrt (1 - ε ^ 2)) := by
      funext ε
      rfl
    rw [hfun] at hcomp
    norm_num at hcomp
    exact hcomp
  have ha0 : Tendsto a l (𝓝 (0 : ℝ)) := by
    have hid : Tendsto (fun ε : ℝ => ε) l (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hquot : Tendsto (fun ε => ε / Real.sqrt (1 - ε ^ 2)) l (𝓝 (0 : ℝ)) := by
      have h := hid.div hroot one_ne_zero
      norm_num at h
      have hfun : ((fun ε : ℝ => ε) / (fun ε : ℝ => Real.sqrt (1 - ε ^ 2))) =
          (fun ε => ε / Real.sqrt (1 - ε ^ 2)) := by
        funext ε
        rfl
      rw [hfun] at h
      exact h
    have hconst : Tendsto (fun _ : ℝ => radialNorm y) l (𝓝 (radialNorm y)) :=
      tendsto_const_nhds
    have hmul := hquot.mul hconst
    simpa [a] using hmul
  have ha_pos : ∀ᶠ ε in l, 0 < a ε := by
    filter_upwards [hIoo] with ε hε
    dsimp [a]
    have he : 0 < 1 - ε ^ 2 := by nlinarith [hε.1, hε.2]
    exact mul_pos (div_pos hε.1 (Real.sqrt_pos.2 he)) hr
  have haratio : Tendsto (fun ε => a ε / ε) l (𝓝 (radialNorm y)) := by
    have hdiv : Tendsto (fun ε => radialNorm y / Real.sqrt (1 - ε ^ 2)) l
        (𝓝 (radialNorm y)) := by
      have hconst : Tendsto (fun _ : ℝ => radialNorm y) l (𝓝 (radialNorm y)) :=
        tendsto_const_nhds
      have h := hconst.div hroot one_ne_zero
      norm_num at h
      have hfun : ((fun _ : ℝ => radialNorm y) /
          (fun ε : ℝ => Real.sqrt (1 - ε ^ 2))) =
          (fun ε => radialNorm y / Real.sqrt (1 - ε ^ 2)) := by
        funext ε
        rfl
      rw [hfun] at h
      exact h
    refine hdiv.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    dsimp [a]
    field_simp [ne_of_gt hε]
  let φ : ℝ → ℝ := fun t =>
    G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
      ProbabilityTheory.gaussianPDFReal 0 1 t
  have hnorm : Continuous (fun t : ℝ =>
      normalizePi (Slice.HarmonicDecomp.extendLast y t)) :=
    continuous_normalize_extendLast hy
  have hpdf : Continuous (fun t : ℝ =>
      ProbabilityTheory.gaussianPDFReal 0 1 t) := by
    unfold ProbabilityTheory.gaussianPDFReal
    continuity
  have hφ : Continuous φ := by
    exact (hG.comp hnorm).mul hpdf
  have hmain := tendsto_variable_symmetric_slab_integral_of_continuous
    hφ ha0 ha_pos haratio
  simpa [a, φ, normalizePi_extendLast_zero y, l] using hmain

end
end UniqueGames.EldanMoshkovitz
