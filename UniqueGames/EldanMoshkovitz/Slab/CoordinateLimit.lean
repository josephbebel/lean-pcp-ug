import UniqueGames.EldanMoshkovitz.Slab.GaussianReindex

/-!
# The coordinate one-slab limit

For the one-slab argument of Proposition 6.2.2 of Eldan–Moshkovitz, *Reduction From Non-Unique
Games To Boolean Unique Games*, this file computes the limit as `ε → 0⁺` of the normalized slab
average `ε⁻¹ ∫ 1{|θ_last| ≤ ε} G(θ) dσ(θ)` over the uniform sphere law, for continuous `G`
(`tendsto_coordinate_slab_integral`).  After the Gaussian reindexing
`integral_sphereLaw_last_slab_reindex`, the pointwise limit in the first `N` coordinates `y` is
`tendsto_coordinate_slice`, and dominated convergence in `y ∈ ℝᴺ` applies with a multiple of the
Euclidean norm `‖y‖` as dominating function, which is Gaussian-integrable
(`integrable_radialNorm_gaussianPi`).
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators ENNReal Interval Topology
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Set Filter

noncomputable section

lemma radialNorm_le_sum_abs {N : ℕ} (y : Fin N → ℝ) :
    radialNorm y ≤ ∑ i : Fin N, |y i| := by
  simp only [radialNorm, dotProduct]
  rw [Real.sqrt_le_iff]
  constructor
  · exact Finset.sum_nonneg (fun i _ => abs_nonneg _)
  · simpa [pow_two] using
      (Finset.sum_sq_le_sq_sum_of_nonneg
        (s := (Finset.univ : Finset (Fin N)))
        (f := fun i : Fin N => |y i|)
        (by intro i hi; exact abs_nonneg _))

lemma integrable_radialNorm_gaussianPi {N : ℕ} :
    Integrable (radialNorm : (Fin N → ℝ) → ℝ) (gaussianPi N) := by
  have hsum : Integrable (fun y : Fin N → ℝ => ∑ i : Fin N, |y i|)
      (gaussianPi N) := by
    simpa [gaussianPi] using
      (Gaussian.integrable_sum_coord_rpow_gaussianPi (n := N) (m := 1) (by norm_num))
  refine hsum.mono' measurable_radialNorm.aestronglyMeasurable ?_
  filter_upwards with y
  simp only [radialNorm]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact radialNorm_le_sum_abs y

lemma normalizePi_mem_coordinate_cube {N : ℕ} (x : Fin N → ℝ) :
    normalizePi x ∈ Set.univ.pi (fun _ : Fin N => Set.Icc (-1 : ℝ) 1) := by
  by_cases hx : x = 0
  · subst x
    have hzero : normalizePi (0 : Fin N → ℝ) = 0 := by
      funext i
      simp [normalizePi]
    rw [hzero, Set.mem_pi]
    intro i hi
    exact ⟨by norm_num, by norm_num⟩
  · have hunit := dotProduct_self_normalizePi hx
    rw [Set.mem_pi]
    intro i hi
    have hcoord : (normalizePi x i) ^ 2 ≤ ∑ j : Fin N, (normalizePi x j) ^ 2 := by
      exact Finset.single_le_sum
        (s := (Finset.univ : Finset (Fin N)))
        (f := fun j : Fin N => (normalizePi x j) ^ 2)
        (fun j hj => sq_nonneg _)
        (Finset.mem_univ i)
    have hunit' : (∑ j : Fin N, (normalizePi x j) ^ 2) = 1 := by
      simpa [dotProduct, pow_two] using hunit
    have hcoord' : (normalizePi x i) ^ 2 ≤ (1 : ℝ) ^ 2 := by
      calc
        (normalizePi x i) ^ 2 ≤ ∑ j : Fin N, (normalizePi x j) ^ 2 := hcoord
        _ = 1 := hunit'
        _ = (1 : ℝ) ^ 2 := by norm_num
    have habs : |normalizePi x i| ≤ 1 := by
      simpa using (sq_le_sq.mp hcoord')
    exact (abs_le.mp habs)

lemma exists_bound_normalizePi_continuous {N : ℕ} {G : (Fin N → ℝ) → ℝ}
    (hG : Continuous G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin N → ℝ, ‖G (normalizePi x)‖ ≤ C := by
  let K : Set (Fin N → ℝ) := Set.univ.pi (fun _ : Fin N => Set.Icc (-1 : ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  rcases hK.bddAbove_image hG.norm.continuousOn with ⟨C, hC⟩
  have hC0 : 0 ≤ C := by
    have hmem : normalizePi (0 : Fin N → ℝ) ∈ K := by
      exact normalizePi_mem_coordinate_cube 0
    have hle := hC ⟨normalizePi (0 : Fin N → ℝ), hmem, rfl⟩
    exact le_trans (norm_nonneg _) hle
  refine ⟨C, hC0, ?_⟩
  intro x
  exact hC ⟨normalizePi x, normalizePi_mem_coordinate_cube x, rfl⟩

lemma integrable_coordinate_slab {N : ℕ} {G : (Fin (N + 1) → ℝ) → ℝ}
    (hG : Continuous G) (ε : ℝ) :
    Integrable
      (fun θ => if |θ (Fin.last N)| ≤ ε then G θ else 0)
      (sphereLaw (N + 1)) := by
  obtain ⟨C, hC, hGb⟩ := exists_bound_normalizePi_continuous hG
  have hcond : MeasurableSet {θ : (Fin (N + 1) → ℝ) |
      |θ (Fin.last N)| ≤ ε} := by
    exact measurableSet_le
      (measurable_abs.comp (measurable_pi_apply (Fin.last N))) measurable_const
  have hmeas : Measurable (fun θ : (Fin (N + 1) → ℝ) =>
      if |θ (Fin.last N)| ≤ ε then G θ else 0) :=
    Measurable.ite hcond hG.measurable measurable_const
  have hboundset : MeasurableSet {θ : (Fin (N + 1) → ℝ) |
      ‖if |θ (Fin.last N)| ≤ ε then G θ else 0‖ ≤ C} :=
    measurableSet_le hmeas.norm measurable_const
  refine (integrable_const C).mono' hmeas.aestronglyMeasurable ?_
  rw [sphereLaw, ae_map_iff measurable_normalizePi.aemeasurable]
  · filter_upwards [] with x
    by_cases hc : |normalizePi x (Fin.last N)| ≤ ε
    · simp [hc]
      exact hGb x
    · simp [hc, hC]
  · exact hboundset

lemma measurable_coordinate_slab_integrand {N : ℕ}
    {G : (Fin (N + 1) → ℝ) → ℝ} (hG : Continuous G) (ε : ℝ) :
    Measurable (fun p : (Fin N → ℝ) × ℝ =>
      if |normalizePi (Slice.HarmonicDecomp.extendLast p.1 p.2) (Fin.last N)| ≤ ε then
        G (normalizePi (Slice.HarmonicDecomp.extendLast p.1 p.2)) else 0) := by
  have hnorm : Measurable (fun p : (Fin N → ℝ) × ℝ =>
      normalizePi (Slice.HarmonicDecomp.extendLast p.1 p.2)) := by
    have h := measurable_normalizePi.comp
      (Gaussian.splitLast N).symm.measurable
    simpa [Function.comp_def, Gaussian.splitLast,
      Slice.HarmonicDecomp.extendLast, Fin.lastCases] using h
  have hcoord : Measurable (fun p : (Fin N → ℝ) × ℝ =>
      normalizePi (Slice.HarmonicDecomp.extendLast p.1 p.2) (Fin.last N)) :=
    measurable_pi_apply (Fin.last N) |>.comp hnorm
  have hcond : MeasurableSet {p : (Fin N → ℝ) × ℝ |
      |normalizePi (Slice.HarmonicDecomp.extendLast p.1 p.2) (Fin.last N)| ≤ ε} := by
    exact measurableSet_le (measurable_abs.comp hcoord) measurable_const
  exact Measurable.ite hcond (hG.measurable.comp hnorm) measurable_const

lemma gaussianPDFReal_standard_le_at_zero (t : ℝ) :
    gaussianPDFReal 0 1 t ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [Gaussian.gaussianPDFReal_standard_eq]
  have he : Real.exp (-(t ^ 2 / 2)) ≤ 1 :=
    (Real.exp_le_one_iff).2 (by nlinarith [sq_nonneg t])
  have hp : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  simpa using (mul_le_mul_of_nonneg_left he hp)

lemma norm_coordinate_slab_interval_le {N : ℕ}
    {G : (Fin (N + 1) → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hGb : ∀ x : Fin (N + 1) → ℝ, ‖G (normalizePi x)‖ ≤ C)
    {y : Fin N → ℝ} (hy : y ≠ 0) {ε : ℝ} (hε : 0 < ε) (hεhalf : ε < 1 / 2) :
    ‖(1 / ε) * ∫ t in
        -((ε / Real.sqrt (1 - ε ^ 2)) * radialNorm y)..
        ((ε / Real.sqrt (1 - ε ^ 2)) * radialNorm y),
        G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
          gaussianPDFReal 0 1 t‖ ≤
      4 * C * (Real.sqrt (2 * Real.pi))⁻¹ * radialNorm y := by
  let a : ℝ := (ε / Real.sqrt (1 - ε ^ 2)) * radialNorm y
  let p0 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hq : 0 < y ⬝ᵥ y := dotProduct_self_pos hy
  have hr : 0 < radialNorm y := by
    change 0 < Real.sqrt (y ⬝ᵥ y)
    exact Real.sqrt_pos.2 hq
  have he : 0 < 1 - ε ^ 2 := by nlinarith
  have hs : 0 < Real.sqrt (1 - ε ^ 2) := Real.sqrt_pos.2 he
  have hp0 : 0 ≤ p0 := by
    dsimp [p0]
    positivity
  have ha : 0 ≤ a := by
    dsimp [a]
    exact (mul_pos (div_pos hε hs) hr).le
  have hφ : ∀ t : ℝ, ‖G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
        gaussianPDFReal 0 1 t‖ ≤ C * p0 := by
    intro t
    have hpdfnorm : ‖gaussianPDFReal 0 1 t‖ = gaussianPDFReal 0 1 t := by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t)]
    rw [norm_mul, hpdfnorm]
    dsimp [p0]
    exact mul_le_mul (hGb _) (gaussianPDFReal_standard_le_at_zero t)
      (gaussianPDFReal_nonneg 0 1 t) hC
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -a) (b := a) (C := C * p0)
    (f := fun t : ℝ => G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
      gaussianPDFReal 0 1 t) (by
        intro t ht
        exact hφ t)
  have hI' : ‖∫ t in -a..a,
        G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
          gaussianPDFReal 0 1 t‖ ≤ (C * p0) * (2 * a) := by
    calc
      ‖∫ t in -a..a,
          G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
            gaussianPDFReal 0 1 t‖ ≤
          (C * p0) * |a - -a| := hI
      _ = (C * p0) * (2 * a) := by
        rw [show a - -a = a + a by ring, abs_of_nonneg (by positivity)]
        ring
  calc
    ‖(1 / ε) * ∫ t in -a..a,
        G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
          gaussianPDFReal 0 1 t‖ =
        (1 / ε) * ‖∫ t in -a..a,
          G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
            gaussianPDFReal 0 1 t‖ := by
          rw [norm_mul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hε)]
    _ ≤ (1 / ε) * ((C * p0) * (2 * a)) := by
          exact mul_le_mul_of_nonneg_left hI' (one_div_nonneg.mpr hε.le)
    _ = 2 * C * p0 * (a / ε) := by
          dsimp [a]
          field_simp [ne_of_gt hε]
    _ = 2 * C * p0 * (radialNorm y / Real.sqrt (1 - ε ^ 2)) := by
          dsimp [a]
          field_simp [ne_of_gt hε]
    _ ≤ 2 * C * p0 * (2 * radialNorm y) := by
          have hs_half : (1 / 2 : ℝ) ≤ Real.sqrt (1 - ε ^ 2) := by
            apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1
            rw [Real.sq_sqrt he.le]
            nlinarith [hεhalf]
          have hinv : 1 / Real.sqrt (1 - ε ^ 2) ≤ 2 := by
            apply (div_le_iff₀ hs).2
            nlinarith [hs_half]
          have hratio : radialNorm y / Real.sqrt (1 - ε ^ 2) ≤
              2 * radialNorm y := by
            calc
              radialNorm y / Real.sqrt (1 - ε ^ 2) =
                  radialNorm y * (1 / Real.sqrt (1 - ε ^ 2)) := by ring
              _ ≤ radialNorm y * 2 :=
                mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg _)
              _ = 2 * radialNorm y := by ring
          exact mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = 4 * C * p0 * radialNorm y := by ring
    _ = 4 * C * (Real.sqrt (2 * Real.pi))⁻¹ * radialNorm y := by rfl

lemma measurable_coordinate_slab_average {N : ℕ}
    {G : (Fin (N + 1) → ℝ) → ℝ} (hG : Continuous G) :
    let F : ℝ → (Fin N → ℝ) → ℝ := fun ε y =>
      (1 / ε) * ∫ t,
        (if |normalizePi (Slice.HarmonicDecomp.extendLast y t) (Fin.last N)| ≤ ε then
          G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
        ∂(gaussianReal 0 1)
    ∀ ε : ℝ, AEStronglyMeasurable (F ε) (gaussianPi N) := by
  dsimp
  intro ε
  have hH := measurable_coordinate_slab_integrand hG ε
  have hHa : AEStronglyMeasurable
      (fun p : (Fin N → ℝ) × ℝ =>
        if |normalizePi (Slice.HarmonicDecomp.extendLast p.1 p.2) (Fin.last N)| ≤ ε then
          G (normalizePi (Slice.HarmonicDecomp.extendLast p.1 p.2)) else 0)
      ((gaussianPi N).prod (gaussianReal 0 1)) :=
    hH.aestronglyMeasurable
  have hI := hHa.integral_prod_right'
  have hmul := hI.const_mul (1 / ε)
  simpa [Function.comp_def] using hmul

/-- The coordinate one-slab limit: for continuous `G` on `ℝᴺ⁺¹` with `0 < N`, as `ε → 0⁺`,
`ε⁻¹ ∫ 1{|θ_last| ≤ ε} G(θ) dσ(θ)` tends to
`∫ 2 ‖y‖ G(ι(y/‖y‖)) φ(0) dγᴺ(y)`, where `σ` is the sphere law, `ι` the equatorial embedding and
`φ` the standard Gaussian density. -/
theorem tendsto_coordinate_slab_integral
    {N : ℕ} (hN : 0 < N) {G : (Fin (N + 1) → ℝ) → ℝ}
    (hG : Continuous G) :
    Tendsto
      (fun ε : ℝ =>
        (1 / ε) * ∫ θ,
          (if |θ (Fin.last N)| ≤ ε then G θ else 0)
            ∂(sphereLaw (N + 1)))
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝 (∫ y,
        2 * radialNorm y *
          (G (equatorialEmbedding N (Fin.last N) (normalizePi y)) *
            gaussianPDFReal 0 1 0)
          ∂(gaussianPi N))) := by
  obtain ⟨C, hC, hGb⟩ := exists_bound_normalizePi_continuous hG
  let F : ℝ → (Fin N → ℝ) → ℝ := fun ε y =>
    (1 / ε) * ∫ t,
      (if |normalizePi (Slice.HarmonicDecomp.extendLast y t) (Fin.last N)| ≤ ε then
        G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
      ∂(gaussianReal 0 1)
  let l : Filter ℝ := 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)
  have hFmeas : ∀ ε : ℝ, AEStronglyMeasurable (F ε) (gaussianPi N) := by
    intro ε
    dsimp [F]
    exact measurable_coordinate_slab_average hG ε
  have hhalf : Set.Ioo (0 : ℝ) (1 / 2) ∈ l := by
    refine mem_nhdsWithin.2 ⟨Set.Iio (1 / 2), isOpen_Iio, ?_, ?_⟩
    · exact mem_Iio.2 (by norm_num)
    · intro ε hε
      exact ⟨hε.2, hε.1⟩
  have hbound : ∀ᶠ ε in l, ∀ᵐ y ∂(gaussianPi N),
      ‖F ε y‖ ≤ 4 * C * (Real.sqrt (2 * Real.pi))⁻¹ * radialNorm y := by
    filter_upwards [hhalf] with ε hε
    filter_upwards [ae_ne_zero_gaussianPi hN] with y hy
    dsimp [F]
    rw [integral_coordinate_slab_eq_interval hy hε.1 (by linarith [hε.2])]
    exact norm_coordinate_slab_interval_le hC hGb hy hε.1 hε.2
  have hlim : ∀ᵐ y ∂(gaussianPi N), Tendsto (fun ε => F ε y) l
      (𝓝 (2 * radialNorm y *
        (G (equatorialEmbedding N (Fin.last N) (normalizePi y)) *
          gaussianPDFReal 0 1 0))) := by
    filter_upwards [ae_ne_zero_gaussianPi hN] with y hy
    have hslice := tendsto_coordinate_slice hy hG
    refine hslice.congr' ?_
    filter_upwards [hhalf] with ε hε
    dsimp [F]
    rw [integral_coordinate_slab_eq_interval hy hε.1 (by linarith [hε.2])]
  have hrad := integrable_radialNorm_gaussianPi (N := N)
  have hbound_int :
      Integrable (fun y : Fin N → ℝ =>
        4 * C * (Real.sqrt (2 * Real.pi))⁻¹ * radialNorm y)
        (gaussianPi N) := by
    simpa [mul_assoc] using
      hrad.const_mul (4 * C * (Real.sqrt (2 * Real.pi))⁻¹)
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (fun y : Fin N → ℝ =>
      4 * C * (Real.sqrt (2 * Real.pi))⁻¹ * radialNorm y)
    (by filter_upwards [] with ε; exact hFmeas ε)
    hbound hbound_int hlim
  have hEq : ∀ ε : ℝ,
      (1 / ε) * ∫ θ,
          (if |θ (Fin.last N)| ≤ ε then G θ else 0)
            ∂(sphereLaw (N + 1)) =
        ∫ y, F ε y ∂(gaussianPi N) := by
    intro ε
    let I : (Fin N → ℝ) → ℝ := fun y =>
      ∫ t, (if |normalizePi (Slice.HarmonicDecomp.extendLast y t)
        (Fin.last N)| ≤ ε then
        G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
        ∂(gaussianReal 0 1)
    have hslab := integrable_coordinate_slab hG ε
    have hreindex := integral_sphereLaw_last_slab_reindex
      (G := G) (ε := ε) hslab
    have hreindex' :
        ∫ θ, (if |θ (Fin.last N)| ≤ ε then G θ else 0)
            ∂(sphereLaw (N + 1)) =
          ∫ y, I y ∂(gaussianPi N) := by
      simpa [I] using hreindex
    calc
      (1 / ε) * ∫ θ,
          (if |θ (Fin.last N)| ≤ ε then G θ else 0)
            ∂(sphereLaw (N + 1)) =
          (1 / ε) * ∫ y, I y ∂(gaussianPi N) := by
            rw [hreindex']
      _ = ∫ y, (1 / ε) * I y ∂(gaussianPi N) := by
        symm
        exact integral_const_mul (μ := gaussianPi N) (1 / ε) I
      _ = ∫ y, F ε y ∂(gaussianPi N) := by
        rfl
  have hDCT' : Tendsto (fun ε => ∫ y, F ε y ∂(gaussianPi N)) l
      (𝓝 (∫ y,
        2 * radialNorm y *
          (G (equatorialEmbedding N (Fin.last N) (normalizePi y)) *
            gaussianPDFReal 0 1 0)
          ∂(gaussianPi N))) := hDCT
  refine hDCT'.congr' ?_
  filter_upwards [] with ε
  exact (hEq ε).symm

end
end UniqueGames.EldanMoshkovitz
