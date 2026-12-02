import UniqueGames.EldanMoshkovitz.HermiteTensor.CoIsometry
import UniqueGames.EldanMoshkovitz.Frame.SphereBridge
import UniqueGames.EldanMoshkovitz.Restriction
import UniqueGames.EldanMoshkovitz.Sphere.ZeroHomogeneous

/-!
# Frame-averaged restriction mass

For a frame `A` distributed according to a uniform frame law (`IsUniformFrameLaw`), the image `Aᵀu`
of every fixed unit vector `u` is uniformly distributed on the sphere
(`lintegral_frame_transpose_mulVec_sphere_bridge`). Since a `0`-homogeneous function depends only
on the direction, averaging the Gaussian `L²` mass of the restriction `y ↦ f (Aᵀy)` over the frame
recovers the Gaussian `L²` mass of `f` exactly (`lintegral_restricted_norm_sq_eq_gaussian`).

This identity is used in the approximation argument of Proposition 6.2.1 of Eldan–Moshkovitz,
*Reduction From Non-Unique Games To Boolean Unique Games* (ECCC TR20-093).
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators ENNReal InnerProductSpace
open BigOperators MeasureTheory ProbabilityTheory Matrix

noncomputable section

/-- For a uniform frame law `ν` and a fixed unit vector `u ∈ ℝᵐ`, the law of `Aᵀu` under `ν` is the
uniform law on the sphere: `∫⁻ G(Aᵀu) dν = ∫⁻ G dσ` for measurable `G ≥ 0`. -/
theorem lintegral_frame_transpose_mulVec_sphere_bridge
    {m n : ℕ} (hn : 0 < n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ))
    (hν : IsUniformFrameLaw ν)
    {u : Fin m → ℝ} (hu : u ⬝ᵥ u = 1)
    {G : (Fin n → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ A, G (A.transpose *ᵥ u) ∂ν =
      ∫⁻ θ, G θ ∂(sphereLaw n) := by
  let hProbability : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let row : Matrix (Fin m) (Fin n) ℝ → (Fin n → ℝ) :=
    fun A => A.transpose *ᵥ u
  let θ₀ : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  have hθ₀ : θ₀ ⬝ᵥ θ₀ = 1 := by
    simp [θ₀, dotProduct, Pi.single_apply]
  have hrow : Measurable row := by
    dsimp [row]
    refine Measurable.of_eval fun j => ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.measurable_sum _ (fun i _ =>
      (((measurable_pi_apply i).eval :
        Measurable fun A : Matrix (Fin m) (Fin n) ℝ => A i j).mul
        measurable_const))
  have hrow_unit : ∀ᵐ A ∂ν, row A ⬝ᵥ row A = 1 := by
    filter_upwards [hν.coisometry] with A hA
    dsimp [row]
    rw [dotProduct_transpose_mulVec hA, hu]
  have hstep :
      ∀ (Q : Matrix.orthogonalGroup (Fin n) ℝ)
        (hQ : (Q : Matrix (Fin n) (Fin n) ℝ) *
          (Q : Matrix (Fin n) (Fin n) ℝ).transpose = 1),
        (∫⁻ A, G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A) ∂ν) =
          ∫⁻ A, G (row A) ∂ν := by
    intro Q hQ
    have hmulR : Measurable
        (fun A : Matrix (Fin m) (Fin n) ℝ =>
          A * (Q : Matrix (Fin n) (Fin n) ℝ)) :=
      measurable_matrix_mul.comp
        (measurable_id.prodMk
          (measurable_const : Measurable fun _ :
            Matrix (Fin m) (Fin n) ℝ => (Q : Matrix (Fin n) (Fin n) ℝ)))
    have hmap := hν.rightInvariant (Q : Matrix (Fin n) (Fin n) ℝ) hQ
    conv_rhs => rw [← hmap]
    rw [lintegral_map (μ := ν) (f := fun A => G (row A))
      (hG.comp hrow) hmulR]
    apply lintegral_congr
    intro A
    dsimp [row]
    congr 1
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
  have hjoint : Measurable fun p :
      Matrix.orthogonalGroup (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ =>
        G ((p.1 : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row p.2) := by
    have hmul : Measurable fun p :
        Matrix.orthogonalGroup (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ =>
          (p.1 : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row p.2 :=
      measurable_transpose_mulVec.comp
        ((measurable_orthogonalGroup_coe.comp measurable_fst).prodMk
          (hrow.comp measurable_snd))
    exact hG.comp hmul
  have hswap :
      ∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          ∫⁻ A, G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A)
            ∂ν ∂(Matrix.orthogonalHaar n) =
        ∫⁻ A, ∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A)
            ∂(Matrix.orthogonalHaar n) ∂ν :=
    lintegral_lintegral_swap (μ := Matrix.orthogonalHaar n) (ν := ν)
      (f := fun Q A => G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A))
      hjoint.aemeasurable
  have hleft :
      ∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          ∫⁻ A, G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A)
            ∂ν ∂(Matrix.orthogonalHaar n) =
        ∫⁻ A, G (row A) ∂ν := by
    have hinner_const :
        ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          (∫⁻ A, G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A)
            ∂ν) = ∫⁻ A, G (row A) ∂ν := by
      intro Q
      exact hstep Q
        ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 Q.2)
    simp_rw [hinner_const]
    simp only [lintegral_const, measure_univ, mul_one]
  have hinner : ∀ᵐ A ∂ν,
      (∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A)
            ∂(Matrix.orthogonalHaar n)) =
        haarSphereAvg n G θ₀ := by
    filter_upwards [hrow_unit] with A hunit
    exact haarSphereAvg_congr hG hunit hθ₀
  calc
    ∫⁻ A, G (A.transpose *ᵥ u) ∂ν =
        ∫⁻ A, G (row A) ∂ν := by rfl
    _ = ∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          ∫⁻ A, G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A)
            ∂ν ∂(Matrix.orthogonalHaar n) := by
          rw [hleft]
    _ = ∫⁻ A, ∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A)
            ∂(Matrix.orthogonalHaar n) ∂ν := hswap
    _ = ∫⁻ A, haarSphereAvg n G θ₀ ∂ν := by
          apply lintegral_congr_ae hinner
    _ = haarSphereAvg n G θ₀ := by
          simp only [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ θ, G θ ∂(sphereLaw n) :=
      (lintegral_sphereLaw_eq_haarSphereAvg hn hG hθ₀).symm

/-- For a uniform frame law `ν`, `m, n > 0` and a measurable `0`-homogeneous `G ≥ 0`, averaging
`G(Aᵀy)` over a standard Gaussian `y ∈ ℝᵐ` and over `A ∼ ν` gives the spherical average of `G`. -/
theorem lintegral_frame_gaussian_mulVec_eq_sphere
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ))
    (hν : IsUniformFrameLaw ν)
    {G : (Fin n → ℝ) → ℝ≥0∞} (hG : Measurable G)
    (hGhom : ∀ (c : ℝ), 0 < c → ∀ x, G (c • x) = G x) :
    ∫⁻ A, ∫⁻ y, G (A.transpose *ᵥ y) ∂(gaussianPi m) ∂ν =
      ∫⁻ θ, G θ ∂(sphereLaw n) := by
  let hProbability : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hmul : Measurable fun p :
      Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) =>
        p.1.transpose *ᵥ p.2 := by
    refine Measurable.of_eval fun j => ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.measurable_sum _ (fun i _ =>
      ((((measurable_pi_apply i).eval :
          Measurable fun A : Matrix (Fin m) (Fin n) ℝ => A i j).comp
          measurable_fst).mul
        ((measurable_pi_apply i :
          Measurable fun y : Fin m → ℝ => y i).comp measurable_snd)))
  have hswap :
      ∫⁻ A, ∫⁻ y, G (A.transpose *ᵥ y) ∂(gaussianPi m) ∂ν =
        ∫⁻ y, ∫⁻ A, G (A.transpose *ᵥ y) ∂ν ∂(gaussianPi m) :=
    lintegral_lintegral_swap (μ := ν) (ν := gaussianPi m)
      (f := fun A y => G (A.transpose *ᵥ y))
      (hG.comp hmul).aemeasurable
  have hinner : ∀ᵐ y ∂(gaussianPi m),
      (∫⁻ A, G (A.transpose *ᵥ y) ∂ν) =
        ∫⁻ θ, G θ ∂(sphereLaw n) := by
    filter_upwards [ae_ne_zero_gaussianPi (n := m) hm] with y hy
    have hrpos : 0 < Real.sqrt (y ⬝ᵥ y) :=
      Real.sqrt_pos.2 (dotProduct_self_pos hy)
    have hyrad : Real.sqrt (y ⬝ᵥ y) • normalizePi y = y := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, normalizePi]
      rw [← mul_assoc, mul_inv_cancel₀
        (Real.sqrt_ne_zero'.2 (dotProduct_self_pos hy)), one_mul]
    calc
      ∫⁻ A, G (A.transpose *ᵥ y) ∂ν =
          ∫⁻ A, G (A.transpose *ᵥ normalizePi y) ∂ν := by
        apply lintegral_congr
        intro A
        have hAy : A.transpose *ᵥ y =
            Real.sqrt (y ⬝ᵥ y) • (A.transpose *ᵥ normalizePi y) := by
          conv_lhs => rw [← hyrad]
          rw [Matrix.mulVec_smul]
        rw [hAy, hGhom (Real.sqrt (y ⬝ᵥ y)) hrpos]
      _ = ∫⁻ θ, G θ ∂(sphereLaw n) :=
        lintegral_frame_transpose_mulVec_sphere_bridge
          hn ν hν (dotProduct_self_normalizePi hy) hG
  calc
    ∫⁻ A, ∫⁻ y, G (A.transpose *ᵥ y) ∂(gaussianPi m) ∂ν =
        ∫⁻ y, ∫⁻ A, G (A.transpose *ᵥ y) ∂ν ∂(gaussianPi m) := hswap
    _ = ∫⁻ y, (∫⁻ θ, G θ ∂(sphereLaw n)) ∂(gaussianPi m) := by
      exact lintegral_congr_ae hinner
    _ = ∫⁻ θ, G θ ∂(sphereLaw n) := by
      simp only [lintegral_const, measure_univ, mul_one]

/-- **Restriction preserves the `L²` mass on average.** For a uniform frame law `ν`, `m, n > 0`
and a measurable `0`-homogeneous `f ∈ L²(γⁿ)`, the `ν`-average of `‖f ∘ Aᵀ‖²_{L²(γᵐ)}` equals
`‖f‖²_{L²(γⁿ)}`. -/
theorem lintegral_restricted_norm_sq_eq_gaussian
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ))
    (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 (gaussianPi n))
    (hfmeas : Measurable f)
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (gaussianPi m)) :
    ∫⁻ A, ENNReal.ofReal
        (‖(hres A).toLp (restrictFun A f)‖ ^ 2) ∂ν =
      ENNReal.ofReal (‖hf.toLp f‖ ^ 2) := by
  let G : (Fin n → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (f x ^ 2)
  have hG : Measurable G :=
    (hfmeas.pow_const 2).ennreal_ofReal
  have hGhom : ∀ (c : ℝ), 0 < c → ∀ x, G (c • x) = G x := by
    intro c hc x
    dsimp [G]
    rw [hhom c hc x]
  have hframe :
      ∫⁻ A, ∫⁻ y, G (A.transpose *ᵥ y) ∂(gaussianPi m) ∂ν =
        ∫⁻ θ, G θ ∂(sphereLaw n) :=
    lintegral_frame_gaussian_mulVec_eq_sphere hm hn ν hν hG hGhom
  have hnormres (A : Matrix (Fin m) (Fin n) ℝ) :
      ENNReal.ofReal (‖(hres A).toLp (restrictFun A f)‖ ^ 2) =
        ∫⁻ y, G (A.transpose *ᵥ y) ∂(gaussianPi m) := by
    have hnorm :
        ‖(hres A).toLp (restrictFun A f)‖ ^ 2 =
          ∫ y : Fin m → ℝ, (restrictFun A f y) ^ 2 ∂(gaussianPi m) := by
      calc
        ‖(hres A).toLp (restrictFun A f)‖ ^ 2 =
            ⟪(hres A).toLp (restrictFun A f),
              (hres A).toLp (restrictFun A f)⟫_ℝ := by
                symm
                exact real_inner_self_eq_norm_sq _
        _ = ∫ y : Fin m → ℝ,
            ⟪((hres A).toLp (restrictFun A f)) y,
              ((hres A).toLp (restrictFun A f)) y⟫_ℝ ∂(gaussianPi m) := by
              exact MeasureTheory.L2.inner_def _ _
        _ = ∫ y : Fin m → ℝ,
            (restrictFun A f y) ^ 2 ∂(gaussianPi m) := by
          apply integral_congr_ae
          filter_upwards [(hres A).coeFn_toLp] with y hy
          rw [hy]
          simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    change ENNReal.ofReal
        (∫ y : Fin m → ℝ, (restrictFun A f y) ^ 2 ∂(gaussianPi m)) =
      ∫⁻ y, ENNReal.ofReal ((restrictFun A f y) ^ 2) ∂(gaussianPi m)
    exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (hres A).integrable_sq (ae_of_all _ fun y => sq_nonneg _)
  have hsphere_f : MemLp f 2 (sphereLaw n) :=
    memLp_sphereLaw_of_memLp_gaussian_zeroHomogeneous hn f hf hfmeas hhom
  have hsphere_sq : Integrable (fun θ : Fin n → ℝ => f θ ^ 2)
      (sphereLaw n) := hsphere_f.integrable_sq
  have hmass :
      ∫ θ : Fin n → ℝ, f θ ^ 2 ∂(sphereLaw n) =
        ∫ x : Fin n → ℝ, f x ^ 2 ∂(gaussianPi n) :=
    integral_sq_sphereLaw_eq_integral_sq_gaussianPi
      hn hhom hfmeas.aestronglyMeasurable
  have hnormf :
      ‖hf.toLp f‖ ^ 2 =
        ∫ x : Fin n → ℝ, f x ^ 2 ∂(gaussianPi n) := by
    calc
      ‖hf.toLp f‖ ^ 2 = ⟪hf.toLp f, hf.toLp f⟫_ℝ := by
        symm
        exact real_inner_self_eq_norm_sq _
      _ = ∫ x : Fin n → ℝ,
          ⟪(hf.toLp f) x, (hf.toLp f) x⟫_ℝ ∂(gaussianPi n) := by
            exact MeasureTheory.L2.inner_def _ _
      _ = ∫ x : Fin n → ℝ, f x ^ 2 ∂(gaussianPi n) := by
        apply integral_congr_ae
        filter_upwards [hf.coeFn_toLp] with x hx
        rw [hx]
        simp [Real.norm_eq_abs, sq_abs]
  calc
    ∫⁻ A, ENNReal.ofReal
        (‖(hres A).toLp (restrictFun A f)‖ ^ 2) ∂ν =
        ∫⁻ A, ∫⁻ y, G (A.transpose *ᵥ y) ∂(gaussianPi m) ∂ν := by
      exact lintegral_congr hnormres
    _ = ∫⁻ θ, G θ ∂(sphereLaw n) := hframe
    _ = ENNReal.ofReal
        (∫ θ : Fin n → ℝ, f θ ^ 2 ∂(sphereLaw n)) := by
      symm
      exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        hsphere_sq (ae_of_all _ fun θ => sq_nonneg _)
    _ = ENNReal.ofReal
        (∫ x : Fin n → ℝ, f x ^ 2 ∂(gaussianPi n)) := by
      rw [hmass]
    _ = ENNReal.ofReal (‖hf.toLp f‖ ^ 2) := by
      rw [hnormf]

end

end UniqueGames.EldanMoshkovitz
