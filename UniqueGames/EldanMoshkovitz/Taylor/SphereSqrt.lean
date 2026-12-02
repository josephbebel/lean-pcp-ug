import UniqueGames.EldanMoshkovitz.Taylor.Sqrt
import UniqueGames.EldanMoshkovitz.Taylor.SphereSource
import UniqueGames.EldanMoshkovitz.H1.SourceRemainder

/-!
# The square-root Taylor remainder against an `L²(σ)` weight

For the `h₂` term of Proposition 6.2.1 of Eldan–Moshkovitz, *Reduction From Non-Unique Games To
Boolean Unique Games*, this file bounds the double `σ`-integral of
`|f(x)| |f(y)| |√(1 − ⟨y,x⟩²) − q(⟨y,x⟩)|`, for the polynomial `q` of
`exists_sqrtMaxOneSubSq_polynomial_remainder`, keeping the full order-`M` decay `n^{-M}` of the
angular moment.  The bounds are stated as `lintegral`s of nonnegative functions.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators ENNReal InnerProductSpace Topology
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Filter

noncomputable section

/-- For `n ≥ 16j + 1` and `f ∈ L²(σ)`,
`∫⁻∫⁻ |f(x)| |f(y)| |⟨x,y⟩|^{2j} dσ dσ ≤ ‖f‖²_{L²(σ)} · (√(4 (8j)!) · √((2/n)^{4j}))^{1/2}`. -/
lemma lintegral_sphere_double_weighted_direction_even_moment_le
    {n j : ℕ} (hn : 16 * j + 1 ≤ n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (sphereLaw n)) :
    ∫⁻ x : Fin n → ℝ, ∫⁻ y : Fin n → ℝ,
      ENNReal.ofReal (|f x| * |f y| * |x ⬝ᵥ y| ^ (2 * j))
      ∂(sphereLaw n) ∂(sphereLaw n) ≤
    ENNReal.ofReal
      ((∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂(sphereLaw n)) *
        (Real.sqrt (4 * ((8 * j).factorial : ℝ)) *
          Real.sqrt ((2 / (n : ℝ)) ^ (4 * j))) ^ (1 / (2 : ℝ))) := by
  let μ := sphereLaw n
  have hf1 : Integrable |f| μ :=
    hf.abs.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hunit : ∀ᵐ x ∂μ, x ⬝ᵥ x = 1 := by
    simpa [μ] using (ae_dotProduct_self_sphereLaw (n := n) (by omega))
  let w : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ :=
    fun z => |z.1 ⬝ᵥ z.2| ^ (2 * j)
  have hw : Measurable w := by
    dsimp [w]
    fun_prop
  have hwbound : ∀ᵐ z ∂(μ.prod μ), ‖w z‖ ≤ (1 : ℝ) := by
    have hset : MeasurableSet
        {z : ((Fin n → ℝ) × (Fin n → ℝ)) | ‖w z‖ ≤ (1 : ℝ)} :=
      measurableSet_le hw.norm measurable_const
    apply (Measure.ae_prod_iff_ae_ae hset).2
    filter_upwards [hunit] with x hx
    filter_upwards [hunit] with y hy
    have hsq := Gaussian.sq_dotProduct_le_one_of_unit hx hy
    have habs : |x ⬝ᵥ y| ≤ 1 := by
      by_cases hpos : 0 ≤ x ⬝ᵥ y
      · rw [abs_of_nonneg hpos]
        nlinarith [hsq]
      · rw [abs_of_nonpos (le_of_not_ge hpos)]
        nlinarith [hsq]
    have hp : 0 ≤ |x ⬝ᵥ y| ^ (2 * j) := pow_nonneg (abs_nonneg _) _
    dsimp [w]
    rw [abs_of_nonneg hp]
    exact pow_le_one₀ (abs_nonneg _) habs
  have hbase : Integrable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => |f z.1| * |f z.2|)
      (μ.prod μ) := hf1.mul_prod hf1
  let F : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun z =>
    |f z.1| * |f z.2| * w z
  have hFmeas : AEStronglyMeasurable F (μ.prod μ) := by
    dsimp [F]
    exact hbase.aestronglyMeasurable.mul hw.aestronglyMeasurable
  have hFbound : ∀ᵐ z ∂(μ.prod μ), ‖F z‖ ≤ |f z.1| * |f z.2| := by
    filter_upwards [hwbound] with z hz
    calc
      ‖F z‖ = ‖(|f z.1| * |f z.2|) * w z‖ := by rfl
      _ = (|f z.1| * |f z.2|) * ‖w z‖ := by
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      _ ≤ (|f z.1| * |f z.2|) * 1 := by gcongr
      _ = |f z.1| * |f z.2| := by ring
  have hFint : Integrable F (μ.prod μ) := hbase.mono' hFmeas hFbound
  have hFnn : ∀ᵐ z ∂(μ.prod μ), 0 ≤ F z :=
    ae_of_all _ (fun z => by dsimp [F, w]; positivity)
  have hFenn : AEMeasurable
      (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) => ENNReal.ofReal (F z))
      (μ.prod μ) := hFmeas.aemeasurable.ennreal_ofReal
  have hunc : AEMeasurable
      (Function.uncurry (fun x y => ENNReal.ofReal (F (x, y))))
      (μ.prod μ) := by
    convert hFenn using 1; rfl
  have hconv := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hFint hFnn
  have hmoment := sphere_double_weighted_direction_even_moment hn f hf
  calc
    ∫⁻ x : Fin n → ℝ, ∫⁻ y : Fin n → ℝ,
        ENNReal.ofReal (|f x| * |f y| * |x ⬝ᵥ y| ^ (2 * j)) ∂μ ∂μ =
        ∫⁻ z, ENNReal.ofReal (F z) ∂(μ.prod μ) := by
          simpa [F] using (MeasureTheory.lintegral_lintegral hunc)
    _ = ENNReal.ofReal (∫ z, F z ∂(μ.prod μ)) := hconv.symm
    _ = ENNReal.ofReal
        (∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ,
          |f x| * |f y| * |x ⬝ᵥ y| ^ (2 * j) ∂μ ∂μ) := by
      rw [MeasureTheory.integral_prod F hFint]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      simpa [μ] using hmoment

/-- There are a polynomial `q` of degree `≤ 2M + 2` and `C ≥ 0` such that for `n ≥ 16M + 1` and
measurable `f ∈ L²(σ)`,
`∫⁻∫⁻ |f(x)| |f(y)| |√(1 − ⟨y,x⟩²) − q(⟨y,x⟩)| dσ dσ
  ≤ 2C · ‖f‖²_{L²(σ)} · (√(4 (8M)!) · √((2/n)^{4M}))^{1/2}`. -/
theorem exists_sphere_sqrt_polynomial_remainder_lintegral_le
    (M : ℕ) :
    ∃ q : Polynomial ℝ, ∃ C : ℝ,
      0 ≤ C ∧ q.natDegree ≤ 2 * M + 2 ∧
      ∀ {n : ℕ}, 16 * M + 1 ≤ n →
      ∀ (f : (Fin n → ℝ) → ℝ), Measurable f →
      MemLp f 2 (sphereLaw n) →
      ∫⁻ x : Fin n → ℝ, ∫⁻ y : Fin n → ℝ,
          ENNReal.ofReal
            (|f x| * |f y| *
              |Real.sqrt (max (1 - (y ⬝ᵥ x) ^ 2) 0) - q.eval (y ⬝ᵥ x)|)
          ∂(sphereLaw n) ∂(sphereLaw n) ≤
        ENNReal.ofReal (2 * C) *
          ENNReal.ofReal
            ((∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂(sphereLaw n)) *
              (Real.sqrt (4 * ((8 * M).factorial : ℝ)) *
                Real.sqrt ((2 / (n : ℝ)) ^ (4 * M))) ^ (1 / (2 : ℝ))) := by
  obtain ⟨q, C, hC, hqdeg, hrem⟩ :=
    exists_sqrtMaxOneSubSq_polynomial_remainder M
  refine ⟨q, C, hC, hqdeg, ?_⟩
  intro n hn f hfmeas hf
  let W : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x y =>
    |f x| * |f y| * |x ⬝ᵥ y| ^ (2 * M)
  have hWmeas : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        ENNReal.ofReal (W z.1 z.2)) := by
    exact ENNReal.measurable_ofReal.comp (by dsimp [W]; fun_prop)
  have hunit : ∀ᵐ x ∂(sphereLaw n), x ⬝ᵥ x = 1 :=
    ae_dotProduct_self_sphereLaw (n := n) (by omega)
  calc
    ∫⁻ x : Fin n → ℝ, ∫⁻ y : Fin n → ℝ,
        ENNReal.ofReal
          (|f x| * |f y| *
            |Real.sqrt (max (1 - (y ⬝ᵥ x) ^ 2) 0) - q.eval (y ⬝ᵥ x)|)
        ∂(sphereLaw n) ∂(sphereLaw n) ≤
      ∫⁻ x : Fin n → ℝ, ∫⁻ y : Fin n → ℝ,
        ENNReal.ofReal (2 * C) * ENNReal.ofReal (W x y)
        ∂(sphereLaw n) ∂(sphereLaw n) := by
          apply lintegral_mono_ae
          filter_upwards [hunit] with x hx
          apply lintegral_mono_ae
          filter_upwards [hunit] with y hy
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * C)]
          apply ENNReal.ofReal_le_ofReal
          have hxy : (y ⬝ᵥ x) ^ 2 ≤ 1 :=
            Gaussian.sq_dotProduct_le_one_of_unit hy hx
          have h := hrem (y ⬝ᵥ x) hxy
          have hff : 0 ≤ |f x| * |f y| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
          calc
            |f x| * |f y| *
                |Real.sqrt (max (1 - (y ⬝ᵥ x) ^ 2) 0) - q.eval (y ⬝ᵥ x)| ≤
              |f x| * |f y| * (2 * C * |y ⬝ᵥ x| ^ (2 * M)) :=
                mul_le_mul_of_nonneg_left h hff
            _ = 2 * C * W x y := by
              dsimp [W]
              rw [dotProduct_comm y x]
              ring
    _ = ENNReal.ofReal (2 * C) *
        ∫⁻ x : Fin n → ℝ, ∫⁻ y : Fin n → ℝ,
          ENNReal.ofReal (W x y) ∂(sphereLaw n) ∂(sphereLaw n) := by
      exact lintegral_prod_const_mul _ _ _ _ hWmeas
    _ ≤ _ := by
      gcongr
      simpa [W, dotProduct_comm] using
        (lintegral_sphere_double_weighted_direction_even_moment_le hn f hf)

end

end UniqueGames.EldanMoshkovitz
