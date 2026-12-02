import UniqueGames.EldanMoshkovitz.Polynomial.GaussianCoefficient

/-!
# The perturbed §6.3 residual estimate (`T'_res`)

The second residual in §6.3 of Eldan–Moshkovitz has one extra independent Gaussian direction in
its radial denominator.  With `W, V` standard Gaussian and `R ∈ γ^N`, the scalar expression to
be bounded is

```text
  p(W / √((V² + ‖R‖²) / (N+2))) - p(W / √(‖R‖² / (N+2))).
```

The proof (`integral_perturbed_residual_le`) follows the paper in four steps:

* compare the two radial arguments through the dimensionless ratio `V / ‖R‖`;
* apply the polynomial Lipschitz estimate before squaring;
* dominate the squared weight by two separated even-power terms; and
* factor those terms under the product Gaussian law and use the inverse-radial moment bound.

The file also bounds the first bracket of the full residual, whose denominator contains `W²`
as well, and the full residual (`integral_full_perturbed_residual_le`).  The identification of
these scalar expectations with tensor coefficients is in
`UniqueGames.EldanMoshkovitz.Residual.Parseval`.
-/

open scoped BigOperators ENNReal NNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Set Function WithLp

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-! ## The perturbed product law and its null set -/

/-- The joint law `γ ⊗ γ ⊗ γ^N` of the two Gaussian coordinates `(W, V)` and the block `R`. -/
def perturbedResidualLaw (N : ℕ) :
    Measure (ℝ × (ℝ × (Fin N → ℝ))) :=
  (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (_root_.gaussianPi N))

instance (N : ℕ) : IsProbabilityMeasure (perturbedResidualLaw N) := by
  rw [perturbedResidualLaw]
  infer_instance

lemma perturbed_ae_snd_ne_zero (N : ℕ) (hN : 0 < N) :
    ∀ᵐ z : ℝ × (ℝ × (Fin N → ℝ)) ∂(perturbedResidualLaw N), z.2.2 ≠ 0 := by
  rw [Filter.eventually_iff, mem_ae_iff]
  have hset :
      {z : ℝ × (ℝ × (Fin N → ℝ)) | z.2.2 ≠ 0}ᶜ =
        Set.univ ×ˢ (Set.univ ×ˢ ({0} : Set (Fin N → ℝ))) := by
    ext z
    simp [Set.mem_prod]
  rw [hset, perturbedResidualLaw, Measure.prod_prod, Measure.prod_prod,
    gaussianPi_singleton_zero hN]
  simp

/-! ## The first denominator in the full `T'_res` split

The full rotated residual has the intermediate argument `W / √((V² + ‖R‖²)/(N+2))`.  Its radius
block `(R, V)` has dimension `N+1`, while the denominator uses the ambient dimension `N+2`; the
coordinate maps below keep the two dimensions distinct.
-/

/-- The map `(V, R) ↦ (R, V) ∈ ℝ^{N+1}`, carrying `γ ⊗ γ^N` to `γ^{N+1}`. -/
def perturbedRadiusCoordinateMap (N : ℕ) :
    (ℝ × (Fin N → ℝ)) → (Fin (N + 1) → ℝ) :=
  fun z => (Gaussian.splitLast N).symm (z.2, z.1)

/-- The map `(W, (V, R)) ↦ (W, (R, V))`, merging `V` and `R` into one radius block of
dimension `N+1`. -/
def perturbedFirstRadiusCoordinateMap (N : ℕ) :
    ℝ × (ℝ × (Fin N → ℝ)) → ℝ × (Fin (N + 1) → ℝ) :=
  fun z => (z.1, perturbedRadiusCoordinateMap N z.2)

/-- The radial argument `a / √(‖R‖² / D)` of `(a, R)`, with an explicit normalization `D` in
place of the dimension. -/
def scaledRadialArg {M : ℕ} (D : ℝ)
    (z : ℝ × (Fin M → ℝ)) : ℝ :=
  z.1 / Real.sqrt (gammaNorm z.2 ^ 2 / D)

lemma measurePreserving_perturbedRadiusCoordinateMap (N : ℕ) :
    MeasurePreserving (perturbedRadiusCoordinateMap N)
      ((gaussianReal 0 1).prod (_root_.gaussianPi N))
      (_root_.gaussianPi (N + 1)) := by
  let μR : Measure (Fin N → ℝ) := _root_.gaussianPi N
  let μV : Measure ℝ := gaussianReal 0 1
  have hsplit :
      MeasurePreserving (Gaussian.splitLast N).symm
        (μR.prod μV) (_root_.gaussianPi (N + 1)) :=
    ⟨(Gaussian.splitLast N).symm.measurable, by
      simpa [μR, μV] using Gaussian.gaussianPi_map_splitLast_symm N⟩
  have hswap :
      MeasurePreserving Prod.swap (μV.prod μR) (μR.prod μV) :=
    Measure.measurePreserving_swap
  have h := hsplit.comp hswap
  change MeasurePreserving
    (fun z : ℝ × (Fin N → ℝ) =>
      (Gaussian.splitLast N).symm (z.2, z.1))
    (μV.prod μR) (_root_.gaussianPi (N + 1))
  exact h

lemma measurePreserving_perturbedFirstRadiusCoordinateMap (N : ℕ) :
    MeasurePreserving (perturbedFirstRadiusCoordinateMap N)
      (perturbedResidualLaw N) (residualLaw (N + 1)) := by
  have hr := measurePreserving_perturbedRadiusCoordinateMap N
  have hprod := (MeasurePreserving.id (gaussianReal 0 1)).prod hr
  change MeasurePreserving
    (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
      (z.1, (Gaussian.splitLast N).symm (z.2.2, z.2.1)))
    ((gaussianReal 0 1).prod
      ((gaussianReal 0 1).prod (_root_.gaussianPi N)))
    ((gaussianReal 0 1).prod (_root_.gaussianPi (N + 1)))
  convert hprod using 1
  funext z
  rfl

lemma perturbedRadiusCoordinateMap_norm_sq {N : ℕ}
    (z : ℝ × (Fin N → ℝ)) :
    gammaNorm (perturbedRadiusCoordinateMap N z) ^ 2 =
      z.1 ^ 2 + gammaNorm z.2 ^ 2 := by
  have hnorm : gammaNorm z.2 ^ 2 = ∑ i : Fin N, z.2 i ^ 2 := by
    rw [gammaNorm, EuclideanSpace.norm_eq]
    rw [Real.sq_sqrt]
    · simp [Real.norm_eq_abs, sq_abs]
    · positivity
  rw [gammaNorm, EuclideanSpace.norm_eq]
  rw [Real.sq_sqrt]
  · rw [Fin.sum_univ_castSucc]
    simp [perturbedRadiusCoordinateMap, Gaussian.splitLast,
      Slice.HarmonicDecomp.extendLast, Fin.lastCases, Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    ring
  · positivity

lemma scaledRadialArg_pow_eq {M : ℕ} {D : ℝ} (hD : 0 < D)
    (i : ℕ) {z : ℝ × (Fin M → ℝ)} (hz : z.2 ≠ 0) :
    scaledRadialArg D z ^ (2 * i) =
      (D ^ i * z.1 ^ (2 * i)) *
        gammaNorm z.2 ^ (-((2 * i : ℕ) : ℝ)) := by
  have hr : 0 < gammaNorm z.2 := gammaNorm_pos hz
  have harg :
      scaledRadialArg D z = Real.sqrt D * z.1 / gammaNorm z.2 := by
    rw [scaledRadialArg, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hr.le]
    field_simp
  have hrpow : gammaNorm z.2 ^ (-((2 * i : ℕ) : ℝ)) =
      (gammaNorm z.2 ^ (2 * i))⁻¹ := by
    rw [Real.rpow_neg hr.le, Real.rpow_natCast]
  have hsq : Real.sqrt D ^ (2 * i) = D ^ i := by
    rw [pow_mul, Real.sq_sqrt hD.le]
  rw [harg, hrpow, div_pow, mul_pow, hsq]
  field_simp

lemma scaledRadialArg_le_radialArg {N i : ℕ} (hN : 0 < N)
    {z : ℝ × (Fin (N + 1) → ℝ)} (hz : z.2 ≠ 0) :
    scaledRadialArg ((N : ℝ) + 2) z ^ (2 * i) ≤
      radialArg z ^ (2 * i) := by
  have hleft := scaledRadialArg_pow_eq (D := (N : ℝ) + 2)
    (by positivity) i hz
  have hright := radialArg_pow_eq (N := N + 1) i hz
  have hrhs : ((N + 1 : ℕ) : ℝ) + 2 = (N : ℝ) + 3 := by
    push_cast
    ring
  rw [hrhs] at hright
  rw [hleft, hright]
  have hpow : ((N : ℝ) + 2) ^ i ≤ ((N : ℝ) + 3) ^ i := by
    apply pow_le_pow_left₀ (by positivity)
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  have hzpow : 0 ≤ z.1 ^ (2 * i) := even_pow_nonneg _ _
  have hr : 0 < gammaNorm z.2 := gammaNorm_pos hz
  have hinv : 0 ≤ gammaNorm z.2 ^ (-((2 * i : ℕ) : ℝ)) := by positivity
  have hcoef :
      ((N : ℝ) + 2) ^ i * z.1 ^ (2 * i) ≤
        ((N : ℝ) + 3) ^ i * z.1 ^ (2 * i) :=
    mul_le_mul_of_nonneg_right hpow hzpow
  exact mul_le_mul_of_nonneg_right hcoef hinv

lemma measurable_scaledRadialArg {M : ℕ} {D : ℝ} :
    Measurable (scaledRadialArg D : (ℝ × (Fin M → ℝ)) → ℝ) := by
  unfold scaledRadialArg
  have hgamma : Measurable (gammaNorm : (Fin M → ℝ) → ℝ) := by
    change Measurable (fun y : Fin M → ℝ =>
      ‖(WithLp.toLp (2 : ℝ≥0∞) y : EuclideanSpace ℝ (Fin M))‖)
    exact measurable_norm.comp
      (WithLp.measurable_toLp (2 : ℝ≥0∞) (Fin M → ℝ))
  have hr : Measurable (fun z : ℝ × (Fin M → ℝ) => gammaNorm z.2) :=
    hgamma.comp measurable_snd
  have hden : Measurable (fun z : ℝ × (Fin M → ℝ) =>
      gammaNorm z.2 ^ 2 / D) :=
    hr.pow_const 2 |>.div measurable_const
  exact measurable_fst.div hden.sqrt

theorem integral_perturbed_first_scaled_radialArg_pow_le {N i : ℕ}
    (hN : 4 * i + 1 ≤ N) :
    ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
        scaledRadialArg ((N : ℝ) + 2)
          (perturbedFirstRadiusCoordinateMap N z) ^ (2 * i)
        ∂(perturbedResidualLaw N) ≤
      6 ^ i * oneAddAbsMoment (2 * i) := by
  have hNpos : 0 < N := by omega
  have hmp := measurePreserving_perturbedFirstRadiusCoordinateMap N
  have hstd_int : Integrable
      (fun y : ℝ × (Fin (N + 1) → ℝ) => radialArg y ^ (2 * i))
      (residualLaw (N + 1)) :=
    integrable_radialArg_pow (N := N + 1) (i := i) (by omega)
  have hstd_bound := integral_radialArg_pow_le (N := N + 1) (i := i) (by omega)
  have htarget_nonneg : ∀ᵐ y ∂(residualLaw (N + 1)),
      0 ≤ scaledRadialArg ((N : ℝ) + 2) y ^ (2 * i) :=
    Filter.Eventually.of_forall (fun y => even_pow_nonneg _ _)
  have htarget_le : ∀ᵐ y ∂(residualLaw (N + 1)),
      scaledRadialArg ((N : ℝ) + 2) y ^ (2 * i) ≤ radialArg y ^ (2 * i) := by
    filter_upwards [ae_snd_ne_zero (N + 1) (by omega)] with y hy
    exact scaledRadialArg_le_radialArg hNpos hy
  have htarget_bound := integral_mono_of_nonneg htarget_nonneg hstd_int htarget_le
  have hmeas := (measurable_scaledRadialArg (M := N + 1)
    (D := (N : ℝ) + 2)).pow_const (2 * i)
  have hmap_meas : AEStronglyMeasurable
      (fun y : ℝ × (Fin (N + 1) → ℝ) =>
        scaledRadialArg ((N : ℝ) + 2) y ^ (2 * i))
      (Measure.map (perturbedFirstRadiusCoordinateMap N)
        (perturbedResidualLaw N)) := by
    rw [hmp.map_eq]
    exact hmeas.aestronglyMeasurable
  have hchange :
      ∫ y : ℝ × (Fin (N + 1) → ℝ),
          scaledRadialArg ((N : ℝ) + 2) y ^ (2 * i)
          ∂(residualLaw (N + 1)) =
        ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          scaledRadialArg ((N : ℝ) + 2)
            (perturbedFirstRadiusCoordinateMap N z) ^ (2 * i)
          ∂(perturbedResidualLaw N) := by
    calc
      (∫ y : ℝ × (Fin (N + 1) → ℝ),
          scaledRadialArg ((N : ℝ) + 2) y ^ (2 * i)
          ∂(residualLaw (N + 1))) =
          ∫ y : ℝ × (Fin (N + 1) → ℝ),
            scaledRadialArg ((N : ℝ) + 2) y ^ (2 * i)
            ∂(Measure.map (perturbedFirstRadiusCoordinateMap N)
              (perturbedResidualLaw N)) := by
        rw [hmp.map_eq]
      _ = _ := by
        exact integral_map hmp.measurable.aemeasurable hmap_meas
  rw [← hchange]
  exact htarget_bound.trans hstd_bound

/-! ## Pointwise radial and polynomial estimates -/

lemma perturbed_argument_sub_le {n : ℕ} (hn : 0 < n)
    {w v r : ℝ} (hr : 0 < r) :
    |w / Real.sqrt ((v ^ 2 + r ^ 2) / (n : ℝ)) -
        w / Real.sqrt (r ^ 2 / (n : ℝ))| ≤
      Real.sqrt (n : ℝ) * |w| / r * (v / r) ^ 2 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnsqrtpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
  have hsum : v ^ 2 + r ^ 2 = r ^ 2 * (1 + (v / r) ^ 2) := by
    field_simp [ne_of_gt hr]
    ring
  have hsqrt_sum : Real.sqrt (v ^ 2 + r ^ 2) =
      r * Real.sqrt (1 + (v / r) ^ 2) := by
    rw [hsum, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hden_sum : Real.sqrt ((v ^ 2 + r ^ 2) / (n : ℝ)) =
      Real.sqrt (v ^ 2 + r ^ 2) / Real.sqrt (n : ℝ) :=
    Real.sqrt_div (add_nonneg (sq_nonneg v) (sq_nonneg r)) _
  have hden_r : Real.sqrt (r ^ 2 / (n : ℝ)) =
      Real.sqrt (r ^ 2) / Real.sqrt (n : ℝ) :=
    Real.sqrt_div (sq_nonneg r) _
  have hratio_pos : 0 < Real.sqrt (1 + (v / r) ^ 2) := by
    apply Real.sqrt_pos.2
    positivity
  have harg :
      w / Real.sqrt ((v ^ 2 + r ^ 2) / (n : ℝ)) -
          w / Real.sqrt (r ^ 2 / (n : ℝ)) =
        Real.sqrt (n : ℝ) * (w / r) *
          (1 / Real.sqrt (1 + (v / r) ^ 2) - 1) := by
    rw [hden_sum, hden_r, hsqrt_sum, Real.sqrt_sq hr.le]
    field_simp [ne_of_gt hnsqrtpos, ne_of_gt hr, ne_of_gt hratio_pos]
  have hratio := abs_sqrt_ratio_sub_one_le (θ := (0 : ℝ)) (u := v / r) (by norm_num)
  norm_num at hratio
  have hratio' : |1 / Real.sqrt (1 + (v / r) ^ 2) - 1| ≤ (v / r) ^ 2 := by
    simpa [one_div] using hratio
  calc
    |w / Real.sqrt ((v ^ 2 + r ^ 2) / (n : ℝ)) -
          w / Real.sqrt (r ^ 2 / (n : ℝ))| =
        |Real.sqrt (n : ℝ) * (w / r) *
          (1 / Real.sqrt (1 + (v / r) ^ 2) - 1)| := congrArg abs harg
    _ = Real.sqrt (n : ℝ) * |w| / r *
          |1 / Real.sqrt (1 + (v / r) ^ 2) - 1| := by
      rw [abs_mul, abs_mul, abs_of_pos hnsqrtpos, abs_div, abs_of_pos hr]
      ring
    _ ≤ Real.sqrt (n : ℝ) * |w| / r * (v / r) ^ 2 := by
      exact mul_le_mul_of_nonneg_left hratio' (by positivity)

lemma perturbed_eval_sub_le (p : Polynomial ℝ) {n : ℕ} (hn : 0 < n)
    {w v r : ℝ} (hr : 0 < r) :
    |p.eval (w / Real.sqrt ((v ^ 2 + r ^ 2) / (n : ℝ))) -
      p.eval (w / Real.sqrt (r ^ 2 / (n : ℝ)))| ≤
      absCoeffSum p * (p.natDegree : ℝ) *
        (1 + |w / Real.sqrt (r ^ 2 / (n : ℝ))|) ^ p.natDegree *
        (Real.sqrt (n : ℝ) * |w| / r * (v / r) ^ 2) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdenrpos : 0 < Real.sqrt (r ^ 2 / (n : ℝ)) := by
    apply Real.sqrt_pos.2
    exact div_pos (sq_pos_of_pos hr) hnpos
  have hdenvpos : 0 < Real.sqrt ((v ^ 2 + r ^ 2) / (n : ℝ)) := by
    apply Real.sqrt_pos.2
    exact div_pos (by nlinarith [sq_nonneg v, sq_pos_of_pos hr]) hnpos
  have hdenle :
      Real.sqrt (r ^ 2 / (n : ℝ)) ≤
        Real.sqrt ((v ^ 2 + r ^ 2) / (n : ℝ)) := by
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_right
      (by nlinarith [sq_nonneg v]) (by positivity)
  have harg_le :
      |w / Real.sqrt ((v ^ 2 + r ^ 2) / (n : ℝ))| ≤
        |w / Real.sqrt (r ^ 2 / (n : ℝ))| := by
    rw [abs_div, abs_div, abs_of_pos hdenvpos, abs_of_pos hdenrpos]
    exact div_le_div_of_nonneg_left (abs_nonneg w) hdenrpos hdenle
  have hpoly := abs_eval_sub_eval_le p
    (w / Real.sqrt ((v ^ 2 + r ^ 2) / (n : ℝ)))
    (w / Real.sqrt (r ^ 2 / (n : ℝ)))
  rw [max_eq_right harg_le] at hpoly
  have harg := perturbed_argument_sub_le (n := n) (w := w) (v := v) (r := r) hn hr
  have hK : 0 ≤ absCoeffSum p * (p.natDegree : ℝ) :=
    mul_nonneg (absCoeffSum_nonneg p) (Nat.cast_nonneg _)
  have hweight : 0 ≤
      (1 + |w / Real.sqrt (r ^ 2 / (n : ℝ))|) ^ p.natDegree := by positivity
  calc
    |p.eval (w / Real.sqrt ((v ^ 2 + r ^ 2) / (n : ℝ))) -
        p.eval (w / Real.sqrt (r ^ 2 / (n : ℝ)))| ≤
        absCoeffSum p * (p.natDegree : ℝ) *
          (1 + |w / Real.sqrt (r ^ 2 / (n : ℝ))|) ^ p.natDegree *
          |w / Real.sqrt ((v ^ 2 + r ^ 2) / (n : ℝ)) -
            w / Real.sqrt (r ^ 2 / (n : ℝ))| := hpoly
    _ ≤ absCoeffSum p * (p.natDegree : ℝ) *
          (1 + |w / Real.sqrt (r ^ 2 / (n : ℝ))|) ^ p.natDegree *
          (Real.sqrt (n : ℝ) * |w| / r * (v / r) ^ 2) := by
      exact mul_le_mul_of_nonneg_left harg (mul_nonneg hK hweight)

lemma perturbed_sq_weight_le {n q : ℕ} (hn : 0 < n)
    {w v r : ℝ} (hr : 0 < r) :
    (1 + |w / Real.sqrt (r ^ 2 / (n : ℝ))|) ^ (2 * q) *
        (Real.sqrt (n : ℝ) * |w| / r * (v / r) ^ 2) ^ 2 ≤
      2 ^ (2 * q) *
        ((n : ℝ) * w ^ 2 * v ^ 4 * (r ^ 6)⁻¹ +
          (n : ℝ) ^ (q + 1) * w ^ (2 * q + 2) * v ^ 4 *
            (r ^ (2 * (q + 3)))⁻¹) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hraw :
      w / Real.sqrt (r ^ 2 / (n : ℝ)) =
        Real.sqrt (n : ℝ) * (w / r) := by
    rw [Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le]
    field_simp [ne_of_gt hr, ne_of_gt (Real.sqrt_pos.2 hnpos)]
  have hweight := one_add_abs_pow_le (w / Real.sqrt (r ^ 2 / (n : ℝ))) q
  have hfactor0 :
      (Real.sqrt (n : ℝ) * |w| / r * (v / r) ^ 2) ^ 2 =
        (n : ℝ) * w ^ 2 * v ^ 4 * (r ^ 6)⁻¹ := by
    have hsqrt : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hnpos.le
    field_simp [ne_of_gt hr]
    rw [sq_abs, hsqrt]
    ring
  have hfactorq :
      (Real.sqrt (n : ℝ) * (w / r)) ^ (2 * q) *
          (Real.sqrt (n : ℝ) * |w| / r * (v / r) ^ 2) ^ 2 =
        (n : ℝ) ^ (q + 1) * w ^ (2 * q + 2) * v ^ 4 *
          (r ^ (2 * (q + 3)))⁻¹ := by
    have hsqrt : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hnpos.le
    have hsqrtq : (Real.sqrt (n : ℝ)) ^ (2 * q) = (n : ℝ) ^ q := by
      rw [pow_mul, hsqrt]
    rw [mul_pow, div_pow, mul_pow, div_pow]
    simp only [mul_pow, div_pow]
    rw [sq_abs, hsqrt]
    field_simp [ne_of_gt hr]
    rw [hsqrtq]
    rw [show 2 * (q + 3) = 2 * q + 6 by omega, pow_add]
    ring
  calc
    (1 + |w / Real.sqrt (r ^ 2 / (n : ℝ))|) ^ (2 * q) *
        (Real.sqrt (n : ℝ) * |w| / r * (v / r) ^ 2) ^ 2 ≤
        2 ^ (2 * q) *
          (1 + (w / Real.sqrt (r ^ 2 / (n : ℝ))) ^ (2 * q)) *
            (Real.sqrt (n : ℝ) * |w| / r * (v / r) ^ 2) ^ 2 := by
      exact mul_le_mul_of_nonneg_right hweight (sq_nonneg _)
    _ = 2 ^ (2 * q) *
          ((Real.sqrt (n : ℝ) * |w| / r * (v / r) ^ 2) ^ 2 +
            (Real.sqrt (n : ℝ) * (w / r)) ^ (2 * q) *
              (Real.sqrt (n : ℝ) * |w| / r * (v / r) ^ 2) ^ 2) := by
      rw [hraw]
      ring
    _ = 2 ^ (2 * q) *
        ((n : ℝ) * w ^ 2 * v ^ 4 * (r ^ 6)⁻¹ +
          (n : ℝ) ^ (q + 1) * w ^ (2 * q + 2) * v ^ 4 *
            (r ^ (2 * (q + 3)))⁻¹) := by
      rw [hfactorq, hfactor0]

lemma perturbed_eval_sq_le (p : Polynomial ℝ) {n : ℕ} (hn : 0 < n)
    {w v r : ℝ} (hr : 0 < r) :
    (p.eval (w / Real.sqrt ((v ^ 2 + r ^ 2) / (n : ℝ))) -
      p.eval (w / Real.sqrt (r ^ 2 / (n : ℝ)))) ^ 2 ≤
      2 ^ (2 * p.natDegree) *
        (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
        ((n : ℝ) * w ^ 2 * v ^ 4 * (r ^ 6)⁻¹ +
          (n : ℝ) ^ (p.natDegree + 1) * w ^ (2 * p.natDegree + 2) * v ^ 4 *
            (r ^ (2 * (p.natDegree + 3)))⁻¹) := by
  have hpoly := perturbed_eval_sub_le p (n := n) (w := w) (v := v) (r := r) hn hr
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hpoly 2
  rw [sq_abs] at hsq
  have hweight := perturbed_sq_weight_le
    (n := n) (q := p.natDegree) (w := w) (v := v) (r := r) hn hr
  calc
    (p.eval (w / Real.sqrt ((v ^ 2 + r ^ 2) / (n : ℝ))) -
        p.eval (w / Real.sqrt (r ^ 2 / (n : ℝ)))) ^ 2 ≤
        (absCoeffSum p * (p.natDegree : ℝ) *
          (1 + |w / Real.sqrt (r ^ 2 / (n : ℝ))|) ^ p.natDegree *
          (Real.sqrt (n : ℝ) * |w| / r * (v / r) ^ 2)) ^ 2 := hsq
    _ = (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
        ((1 + |w / Real.sqrt (r ^ 2 / (n : ℝ))|) ^ (2 * p.natDegree) *
          (Real.sqrt (n : ℝ) * |w| / r * (v / r) ^ 2) ^ 2) := by ring
    _ ≤ (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
        (2 ^ (2 * p.natDegree) *
          ((n : ℝ) * w ^ 2 * v ^ 4 * (r ^ 6)⁻¹ +
            (n : ℝ) ^ (p.natDegree + 1) * w ^ (2 * p.natDegree + 2) * v ^ 4 *
              (r ^ (2 * (p.natDegree + 3)))⁻¹)) := by
      exact mul_le_mul_of_nonneg_left hweight
        (sq_nonneg (absCoeffSum p * (p.natDegree : ℝ)))
    _ = _ := by ring

/-- Pointwise (almost everywhere) bound on the squared first bracket of the full `T'_res`
split, which is the `θ = 0` radial comparison with radius `√(V² + ‖R‖²)`. -/

lemma perturbed_first_residual_sq_le_ae (p : Polynomial ℝ) {N : ℕ}
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N) :
    ∀ᵐ z : ℝ × (ℝ × (Fin N → ℝ)) ∂(perturbedResidualLaw N),
      (p.eval (z.1 / Real.sqrt ((z.1 ^ 2 + z.2.1 ^ 2 +
          gammaNorm z.2.2 ^ 2) / ((N : ℝ) + 2))) -
        p.eval (z.1 / Real.sqrt ((z.2.1 ^ 2 +
          gammaNorm z.2.2 ^ 2) / ((N : ℝ) + 2)))) ^ 2 ≤
      (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
        2 ^ (2 * (p.natDegree + 3)) *
        (1 / ((N : ℝ) + 2) ^ 2)) *
        (1 + scaledRadialArg ((N : ℝ) + 2)
          (perturbedFirstRadiusCoordinateMap N z) ^
            (2 * (p.natDegree + 3))) := by
  have hNpos : 0 < N := by omega
  filter_upwards [perturbed_ae_snd_ne_zero N hNpos] with z hz
  have hs : 0 < z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2 := by
    have hr : 0 < gammaNorm z.2.2 := gammaNorm_pos hz
    nlinarith [sq_nonneg z.2.1, sq_pos_of_pos hr]
  have hroot : 0 < Real.sqrt (z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) :=
    Real.sqrt_pos.2 hs
  have hpoint := sq_eval_radial_argument_sub_le p (n := N + 2)
    (by omega) (θ := (0 : ℝ)) (a := z.1)
    (r := Real.sqrt (z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2))
    hroot (by norm_num)
  have hcast : ((N + 2 : ℕ) : ℝ) = (N : ℝ) + 2 := by
    push_cast
    ring
  have hroot_sq :
      (Real.sqrt (z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2)) ^ 2 =
        z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2 :=
    Real.sq_sqrt hs.le
  rw [hcast, hroot_sq, residualExp] at hpoint
  norm_num at hpoint
  have harg :
      scaledRadialArg ((N : ℝ) + 2)
          (perturbedFirstRadiusCoordinateMap N z) =
        z.1 / Real.sqrt ((z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
          ((N : ℝ) + 2)) := by
    rw [scaledRadialArg]
    change z.1 / Real.sqrt
      (gammaNorm (perturbedRadiusCoordinateMap N z.2) ^ 2 /
        ((N : ℝ) + 2)) = _
    rw [perturbedRadiusCoordinateMap_norm_sq]
  have hbase :
      (p.eval (z.1 / Real.sqrt ((z.1 ^ 2 + z.2.1 ^ 2 +
          gammaNorm z.2.2 ^ 2) / ((N : ℝ) + 2))) -
        p.eval (scaledRadialArg ((N : ℝ) + 2)
          (perturbedFirstRadiusCoordinateMap N z))) ^ 2 ≤
      2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
        (1 + |scaledRadialArg ((N : ℝ) + 2)
          (perturbedFirstRadiusCoordinateMap N z)|) ^
            (2 * (p.natDegree + 3)) *
        (1 / ((N : ℝ) + 2) ^ 2) := by
    rw [harg]
    convert hpoint using 1 <;> ring_nf
  rw [← harg]
  have hweight := one_add_abs_pow_le
    (scaledRadialArg ((N : ℝ) + 2)
      (perturbedFirstRadiusCoordinateMap N z))
    (p.natDegree + 3)
  have hscale : (0 : ℝ) ≤ 1 / ((N : ℝ) + 2) ^ 2 := by positivity
  calc
    _ ≤ 2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
        (1 + |scaledRadialArg ((N : ℝ) + 2)
          (perturbedFirstRadiusCoordinateMap N z)|) ^
            (2 * (p.natDegree + 3)) *
        (1 / ((N : ℝ) + 2) ^ 2) := hbase
    _ ≤ (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
        2 ^ (2 * (p.natDegree + 3)) *
        (1 / ((N : ℝ) + 2) ^ 2)) *
        (1 + scaledRadialArg ((N : ℝ) + 2)
          (perturbedFirstRadiusCoordinateMap N z) ^
            (2 * (p.natDegree + 3))) := by
      calc
        _ = (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
            (1 / ((N : ℝ) + 2) ^ 2)) *
            (1 + |scaledRadialArg ((N : ℝ) + 2)
              (perturbedFirstRadiusCoordinateMap N z)|) ^
              (2 * (p.natDegree + 3)) := by ring
        _ ≤ (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
            (1 / ((N : ℝ) + 2) ^ 2)) *
            (2 ^ (2 * (p.natDegree + 3)) *
              (1 + scaledRadialArg ((N : ℝ) + 2)
                (perturbedFirstRadiusCoordinateMap N z) ^
                  (2 * (p.natDegree + 3)))) := by
          exact mul_le_mul_of_nonneg_left hweight
            (mul_nonneg (by positivity) hscale)
        _ = _ := by ring

/-- The first bracket of the full `T'_res` split satisfies
`𝔼 (p(W / √((W² + V² + ‖R‖²)/(N+2))) - p(W / √((V² + ‖R‖²)/(N+2))))² ≤ residualConst p / (N+2)²`
for `N ≥ 4(deg p + 3) + 1`. -/
theorem integral_perturbed_first_residual_le (p : Polynomial ℝ) {N : ℕ}
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N) :
    ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
        (p.eval (z.1 / Real.sqrt ((z.1 ^ 2 + z.2.1 ^ 2 +
            gammaNorm z.2.2 ^ 2) / ((N : ℝ) + 2))) -
          p.eval (z.1 / Real.sqrt ((z.2.1 ^ 2 +
            gammaNorm z.2.2 ^ 2) / ((N : ℝ) + 2)))) ^ 2
        ∂(perturbedResidualLaw N) ≤
      residualConst p / ((N : ℝ) + 2) ^ 2 := by
  have hNpos : 0 < N := by omega
  let i := p.natDegree + 3
  let T : (ℝ × (ℝ × (Fin N → ℝ))) → ℝ := fun z =>
    scaledRadialArg ((N : ℝ) + 2)
      (perturbedFirstRadiusCoordinateMap N z)
  have hstd_int : Integrable
      (fun y : ℝ × (Fin (N + 1) → ℝ) => radialArg y ^ (2 * i))
      (residualLaw (N + 1)) :=
    integrable_radialArg_pow (N := N + 1) (i := i) (by dsimp [i]; omega)
  have hscaled_meas : Measurable
      (fun y : ℝ × (Fin (N + 1) → ℝ) =>
        scaledRadialArg ((N : ℝ) + 2) y ^ (2 * i)) :=
    (measurable_scaledRadialArg (M := N + 1)
      (D := (N : ℝ) + 2)).pow_const (2 * i)
  have hscaled_le_norm : ∀ᵐ y ∂(residualLaw (N + 1)),
      ‖scaledRadialArg ((N : ℝ) + 2) y ^ (2 * i)‖ ≤
        radialArg y ^ (2 * i) := by
    filter_upwards [ae_snd_ne_zero (N + 1) (by omega)] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (even_pow_nonneg _ _)]
    exact scaledRadialArg_le_radialArg hNpos hy
  have hscaled_int_target : Integrable
      (fun y : ℝ × (Fin (N + 1) → ℝ) =>
        scaledRadialArg ((N : ℝ) + 2) y ^ (2 * i))
      (residualLaw (N + 1)) :=
    hstd_int.mono' hscaled_meas.aestronglyMeasurable hscaled_le_norm
  have hmp := measurePreserving_perturbedFirstRadiusCoordinateMap N
  have hscaled_int_source : Integrable
      (fun z => T z ^ (2 * i)) (perturbedResidualLaw N) := by
    have hcomp := (hmp.integrable_comp hscaled_meas.aestronglyMeasurable).2
      hscaled_int_target
    simpa [T, Function.comp_def] using hcomp
  have hone : Integrable (fun _ : ℝ × (ℝ × (Fin N → ℝ)) => (1 : ℝ))
      (perturbedResidualLaw N) := integrable_const _
  have hweight_int : Integrable
      (fun z => (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
        2 ^ (2 * (p.natDegree + 3)) *
        (1 / ((N : ℝ) + 2) ^ 2)) *
        (1 + T z ^ (2 * (p.natDegree + 3))))
      (perturbedResidualLaw N) := by
    have hsum := hone.add hscaled_int_source
    convert hsum.const_mul
      (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
        2 ^ (2 * (p.natDegree + 3)) *
        (1 / ((N : ℝ) + 2) ^ 2)) using 1
  have hnonneg : ∀ᵐ z ∂(perturbedResidualLaw N),
      0 ≤
        (p.eval (z.1 / Real.sqrt ((z.1 ^ 2 + z.2.1 ^ 2 +
            gammaNorm z.2.2 ^ 2) / ((N : ℝ) + 2))) -
          p.eval (z.1 / Real.sqrt ((z.2.1 ^ 2 +
            gammaNorm z.2.2 ^ 2) / ((N : ℝ) + 2)))) ^ 2 :=
    Filter.Eventually.of_forall (fun z => sq_nonneg _)
  have hle := perturbed_first_residual_sq_le_ae p hN
  have hmono := integral_mono_of_nonneg hnonneg hweight_int hle
  have hweight_eval :
      ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
            2 ^ (2 * (p.natDegree + 3)) *
            (1 / ((N : ℝ) + 2) ^ 2)) *
            (1 + T z ^ (2 * (p.natDegree + 3)))
          ∂(perturbedResidualLaw N) =
        (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
            2 ^ (2 * (p.natDegree + 3)) *
            (1 / ((N : ℝ) + 2) ^ 2)) *
          (1 + ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
            T z ^ (2 * (p.natDegree + 3)) ∂(perturbedResidualLaw N)) := by
    calc
      _ = (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
            2 ^ (2 * (p.natDegree + 3)) *
            (1 / ((N : ℝ) + 2) ^ 2)) *
          ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
            (1 + T z ^ (2 * (p.natDegree + 3)))
              ∂(perturbedResidualLaw N) := by
        rw [MeasureTheory.integral_const_mul]
      _ = (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
            2 ^ (2 * (p.natDegree + 3)) *
            (1 / ((N : ℝ) + 2) ^ 2)) *
          ((∫ z : ℝ × (ℝ × (Fin N → ℝ)), (1 : ℝ)
              ∂(perturbedResidualLaw N)) +
            ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
              T z ^ (2 * (p.natDegree + 3))
                ∂(perturbedResidualLaw N)) := by
        rw [MeasureTheory.integral_add hone hscaled_int_source]
      _ = _ := by
        simp [MeasureTheory.integral_const, MeasureTheory.probReal_univ]
  rw [hweight_eval] at hmono
  have hmoment' :
      ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          T z ^ (2 * (p.natDegree + 3)) ∂(perturbedResidualLaw N) ≤
        6 ^ (p.natDegree + 3) *
          oneAddAbsMoment (2 * (p.natDegree + 3)) := by
    simpa [T] using
      (integral_perturbed_first_scaled_radialArg_pow_le
        (N := N) (i := p.natDegree + 3) (by omega))
  have hmono' :
      (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
          2 ^ (2 * (p.natDegree + 3)) *
          (1 / ((N : ℝ) + 2) ^ 2)) *
        (1 + ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          T z ^ (2 * (p.natDegree + 3)) ∂(perturbedResidualLaw N)) ≤
      (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
          2 ^ (2 * (p.natDegree + 3)) *
          (1 / ((N : ℝ) + 2) ^ 2)) *
        (1 + 6 ^ (p.natDegree + 3) *
          oneAddAbsMoment (2 * (p.natDegree + 3))) := by
    exact mul_le_mul_of_nonneg_left (add_le_add_right hmoment' 1) (by positivity)
  calc
    _ ≤ (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
          2 ^ (2 * (p.natDegree + 3)) *
          (1 / ((N : ℝ) + 2) ^ 2)) *
        (1 + ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          T z ^ (2 * (p.natDegree + 3)) ∂(perturbedResidualLaw N)) := hmono
    _ ≤ _ := hmono'
    _ = residualConst p / ((N : ℝ) + 2) ^ 2 := by
      dsimp [residualConst]
      ring

theorem integrable_perturbed_first_residual (p : Polynomial ℝ) {N : ℕ}
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N) :
    Integrable
      (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
        (p.eval (z.1 / Real.sqrt ((z.1 ^ 2 + z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
            ((N : ℝ) + 2))) -
          p.eval (z.1 / Real.sqrt ((z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
            ((N : ℝ) + 2)))) ^ 2)
      (perturbedResidualLaw N) := by
  have hNpos : 0 < N := by omega
  let i := p.natDegree + 3
  let T : (ℝ × (ℝ × (Fin N → ℝ))) → ℝ := fun z =>
    scaledRadialArg ((N : ℝ) + 2)
      (perturbedFirstRadiusCoordinateMap N z)
  have hstd_int : Integrable
      (fun y : ℝ × (Fin (N + 1) → ℝ) => radialArg y ^ (2 * i))
      (residualLaw (N + 1)) :=
    integrable_radialArg_pow (N := N + 1) (i := i) (by dsimp [i]; omega)
  have hscaled_meas : Measurable
      (fun y : ℝ × (Fin (N + 1) → ℝ) =>
        scaledRadialArg ((N : ℝ) + 2) y ^ (2 * i)) :=
    (measurable_scaledRadialArg (M := N + 1)
      (D := (N : ℝ) + 2)).pow_const (2 * i)
  have hscaled_le_norm : ∀ᵐ y ∂(residualLaw (N + 1)),
      ‖scaledRadialArg ((N : ℝ) + 2) y ^ (2 * i)‖ ≤
        radialArg y ^ (2 * i) := by
    filter_upwards [ae_snd_ne_zero (N + 1) (by omega)] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (even_pow_nonneg _ _)]
    exact scaledRadialArg_le_radialArg hNpos hy
  have hscaled_int_target : Integrable
      (fun y : ℝ × (Fin (N + 1) → ℝ) =>
        scaledRadialArg ((N : ℝ) + 2) y ^ (2 * i))
      (residualLaw (N + 1)) :=
    hstd_int.mono' hscaled_meas.aestronglyMeasurable hscaled_le_norm
  have hmp := measurePreserving_perturbedFirstRadiusCoordinateMap N
  have hscaled_int_source : Integrable
      (fun z => T z ^ (2 * i)) (perturbedResidualLaw N) := by
    have hcomp := (hmp.integrable_comp hscaled_meas.aestronglyMeasurable).2
      hscaled_int_target
    simpa [T, Function.comp_def] using hcomp
  have hone : Integrable
      (fun _ : ℝ × (ℝ × (Fin N → ℝ)) => (1 : ℝ))
      (perturbedResidualLaw N) := integrable_const _
  have hweight_int : Integrable
      (fun z =>
        (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
          2 ^ (2 * (p.natDegree + 3)) *
          (1 / ((N : ℝ) + 2) ^ 2)) *
          (1 + T z ^ (2 * (p.natDegree + 3))))
      (perturbedResidualLaw N) := by
    have hsum := hone.add hscaled_int_source
    convert hsum.const_mul
      (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
        2 ^ (2 * (p.natDegree + 3)) *
        (1 / ((N : ℝ) + 2) ^ 2)) using 1
  have hgamma : Measurable (gammaNorm : (Fin N → ℝ) → ℝ) := by
    change Measurable (fun y : Fin N → ℝ =>
      ‖(WithLp.toLp (2 : ℝ≥0∞) y : EuclideanSpace ℝ (Fin N))‖)
    exact measurable_norm.comp
      (WithLp.measurable_toLp (2 : ℝ≥0∞) (Fin N → ℝ))
  have hWcoord : Measurable
      (fun z : ℝ × (ℝ × (Fin N → ℝ)) => z.1) := measurable_fst
  have hVcoord : Measurable
      (fun z : ℝ × (ℝ × (Fin N → ℝ)) => z.2.1) :=
    measurable_fst.comp measurable_snd
  have hRnorm : Measurable
      (fun z : ℝ × (ℝ × (Fin N → ℝ)) => gammaNorm z.2.2) :=
    hgamma.comp (measurable_snd.comp measurable_snd)
  have htotalArg : Measurable
      (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
        z.1 / Real.sqrt ((z.1 ^ 2 + z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
          ((N : ℝ) + 2))) := by
    have hsum := (hWcoord.pow_const 2).add (hVcoord.pow_const 2)
    have hsum' := hsum.add (hRnorm.pow_const 2)
    have hden : Measurable
        (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
          (z.1 ^ 2 + z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
            ((N : ℝ) + 2)) :=
      hsum'.div (measurable_const : Measurable
        (fun _ : ℝ × (ℝ × (Fin N → ℝ)) => ((N : ℝ) + 2)))
    exact hWcoord.div hden.sqrt
  have hinterArg : Measurable
      (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
        z.1 / Real.sqrt ((z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
          ((N : ℝ) + 2))) := by
    have hsum := (hVcoord.pow_const 2).add (hRnorm.pow_const 2)
    have hden : Measurable
        (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
          (z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
            ((N : ℝ) + 2)) :=
      hsum.div (measurable_const : Measurable
        (fun _ : ℝ × (ℝ × (Fin N → ℝ)) => ((N : ℝ) + 2)))
    exact hWcoord.div hden.sqrt
  have hp : Measurable (fun t : ℝ => p.eval t) := p.continuous.measurable
  have hmeas : Measurable
      (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
        (p.eval (z.1 / Real.sqrt ((z.1 ^ 2 + z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
            ((N : ℝ) + 2))) -
          p.eval (z.1 / Real.sqrt ((z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
            ((N : ℝ) + 2)))) ^ 2) := by
    exact ((hp.comp htotalArg).sub (hp.comp hinterArg)).pow_const 2
  have hnonneg : ∀ᵐ z ∂(perturbedResidualLaw N),
      0 ≤
        (p.eval (z.1 / Real.sqrt ((z.1 ^ 2 + z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
            ((N : ℝ) + 2))) -
          p.eval (z.1 / Real.sqrt ((z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
            ((N : ℝ) + 2)))) ^ 2 :=
    Filter.Eventually.of_forall (fun z => sq_nonneg _)
  have hle := perturbed_first_residual_sq_le_ae p hN
  have hle' : ∀ᵐ z ∂(perturbedResidualLaw N),
      ‖
        (p.eval (z.1 / Real.sqrt ((z.1 ^ 2 + z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
            ((N : ℝ) + 2))) -
          p.eval (z.1 / Real.sqrt ((z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
            ((N : ℝ) + 2)))) ^ 2‖ ≤
        (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
          2 ^ (2 * (p.natDegree + 3)) *
          (1 / ((N : ℝ) + 2) ^ 2)) *
          (1 + T z ^ (2 * (p.natDegree + 3))) := by
    filter_upwards [hle] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa [T] using hz
  exact hweight_int.mono' hmeas.aestronglyMeasurable hle'

/-! ## Product Gaussian factorization -/

lemma integral_perturbed_separated_even_inverse
    {N a b j : ℕ} (hN : 2 * j + 1 ≤ N) :
    ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
        z.1 ^ (2 * a) * z.2.1 ^ (2 * b) *
          gammaNorm z.2.2 ^ (-((2 * j : ℕ) : ℝ))
        ∂(perturbedResidualLaw N) =
      (∫ x : ℝ, x ^ (2 * a) ∂(gaussianReal 0 1)) *
        (∫ y : ℝ, y ^ (2 * b) ∂(gaussianReal 0 1)) *
          (∫ r : Fin N → ℝ,
            gammaNorm r ^ (-((2 * j : ℕ) : ℝ)) ∂(_root_.gaussianPi N)) := by
  have hw : Integrable (fun x : ℝ => x ^ (2 * a)) (gaussianReal 0 1) :=
    integrable_even_pow_gaussianReal a
  have hv : Integrable (fun y : ℝ => y ^ (2 * b)) (gaussianReal 0 1) :=
    integrable_even_pow_gaussianReal b
  have hr : Integrable
      (fun r : Fin N → ℝ => gammaNorm r ^ (-((2 * j : ℕ) : ℝ)))
      (_root_.gaussianPi N) := by
    simpa [gammaNorm] using
      integrable_inv_natPow_gaussianPi (n := N) (q := 2 * j) (by omega)
  have hvr : Integrable
      (fun z : ℝ × (Fin N → ℝ) =>
        z.1 ^ (2 * b) * gammaNorm z.2 ^ (-((2 * j : ℕ) : ℝ)))
      ((gaussianReal 0 1).prod (_root_.gaussianPi N)) := by
    exact Integrable.mul_prod hv hr
  have hfull : Integrable
      (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
        z.1 ^ (2 * a) *
          (z.2.1 ^ (2 * b) * gammaNorm z.2.2 ^ (-((2 * j : ℕ) : ℝ))))
      ((gaussianReal 0 1).prod
        ((gaussianReal 0 1).prod (_root_.gaussianPi N))) :=
    Integrable.mul_prod hw hvr
  have hrewrite :
      (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
        z.1 ^ (2 * a) * z.2.1 ^ (2 * b) *
          gammaNorm z.2.2 ^ (-((2 * j : ℕ) : ℝ))) =
      (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
        z.1 ^ (2 * a) *
          (z.2.1 ^ (2 * b) * gammaNorm z.2.2 ^ (-((2 * j : ℕ) : ℝ)))) := by
    funext z
    ring
  have hinnerG :
      ∫ y : ℝ × (Fin N → ℝ),
        y.1 ^ (2 * b) * gammaNorm y.2 ^ (-((2 * j : ℕ) : ℝ))
          ∂((gaussianReal 0 1).prod (_root_.gaussianPi N)) =
      (∫ y : ℝ, y ^ (2 * b) ∂(gaussianReal 0 1)) *
        (∫ r : Fin N → ℝ,
          gammaNorm r ^ (-((2 * j : ℕ) : ℝ)) ∂(_root_.gaussianPi N)) := by
    rw [MeasureTheory.integral_prod _ hvr]
    simp_rw [MeasureTheory.integral_const_mul]
    rw [MeasureTheory.integral_mul_const]
  rw [perturbedResidualLaw, hrewrite]
  rw [MeasureTheory.integral_prod _ hfull]
  have hinner :
      (fun x : ℝ => ∫ y : ℝ × (Fin N → ℝ),
        x ^ (2 * a) * (y.1 ^ (2 * b) *
          gammaNorm y.2 ^ (-((2 * j : ℕ) : ℝ)))
          ∂((gaussianReal 0 1).prod (_root_.gaussianPi N))) =
      (fun x : ℝ => x ^ (2 * a) *
        ((∫ y : ℝ, y ^ (2 * b) ∂(gaussianReal 0 1)) *
          (∫ r : Fin N → ℝ,
            gammaNorm r ^ (-((2 * j : ℕ) : ℝ)) ∂(_root_.gaussianPi N)))) := by
    funext x
    rw [MeasureTheory.integral_const_mul, hinnerG]
  rw [hinner]
  have houter :
      ∫ x : ℝ, x ^ (2 * a) *
          ((∫ y : ℝ, y ^ (2 * b) ∂(gaussianReal 0 1)) *
            (∫ r : Fin N → ℝ,
              gammaNorm r ^ (-((2 * j : ℕ) : ℝ)) ∂(_root_.gaussianPi N)))
          ∂(gaussianReal 0 1) =
      (∫ x : ℝ, x ^ (2 * a) ∂(gaussianReal 0 1)) *
        ((∫ y : ℝ, y ^ (2 * b) ∂(gaussianReal 0 1)) *
          (∫ r : Fin N → ℝ,
            gammaNorm r ^ (-((2 * j : ℕ) : ℝ)) ∂(_root_.gaussianPi N)) : ℝ) := by
    rw [MeasureTheory.integral_mul_const]
  rw [houter]
  ring

lemma integrable_perturbed_separated_even_inverse
    {N a b j : ℕ} (hN : 2 * j + 1 ≤ N) :
    Integrable
      (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
        z.1 ^ (2 * a) * z.2.1 ^ (2 * b) *
          gammaNorm z.2.2 ^ (-((2 * j : ℕ) : ℝ)))
      (perturbedResidualLaw N) := by
  have hw : Integrable (fun x : ℝ => x ^ (2 * a)) (gaussianReal 0 1) :=
    integrable_even_pow_gaussianReal a
  have hv : Integrable (fun y : ℝ => y ^ (2 * b)) (gaussianReal 0 1) :=
    integrable_even_pow_gaussianReal b
  have hr : Integrable
      (fun r : Fin N → ℝ => gammaNorm r ^ (-((2 * j : ℕ) : ℝ)))
      (_root_.gaussianPi N) := by
    simpa [gammaNorm] using
      integrable_inv_natPow_gaussianPi (n := N) (q := 2 * j) (by omega)
  have hvr : Integrable
      (fun z : ℝ × (Fin N → ℝ) =>
        z.1 ^ (2 * b) * gammaNorm z.2 ^ (-((2 * j : ℕ) : ℝ)))
      ((gaussianReal 0 1).prod (_root_.gaussianPi N)) :=
    Integrable.mul_prod hv hr
  rw [perturbedResidualLaw]
  simpa only [mul_assoc] using (Integrable.mul_prod hw hvr)

lemma integral_perturbed_separated_even_inverse_le
    {N a b j : ℕ} (hN : 4 * j + 1 ≤ N) :
    ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
        z.1 ^ (2 * a) * z.2.1 ^ (2 * b) *
          gammaNorm z.2.2 ^ (-((2 * j : ℕ) : ℝ))
        ∂(perturbedResidualLaw N) ≤
      oneAddAbsMoment (2 * a) * oneAddAbsMoment (2 * b) *
        (2 / (N : ℝ)) ^ j := by
  rw [integral_perturbed_separated_even_inverse (by omega)]
  have ha := integral_even_pow_le a
  have hb := integral_even_pow_le b
  have hj := integral_inv_even_gaussianPi_le (n := N) (j := j) hN
  have ha0 : 0 ≤ ∫ x : ℝ, x ^ (2 * a) ∂(gaussianReal 0 1) :=
    integral_nonneg (fun x => even_pow_nonneg x a)
  have hb0 : 0 ≤ ∫ y : ℝ, y ^ (2 * b) ∂(gaussianReal 0 1) :=
    integral_nonneg (fun y => even_pow_nonneg y b)
  have hj0 : 0 ≤ ∫ r : Fin N → ℝ,
      gammaNorm r ^ (-((2 * j : ℕ) : ℝ)) ∂(_root_.gaussianPi N) :=
    integral_nonneg (fun r => Real.rpow_nonneg (norm_nonneg _) _)
  have hab :
      (∫ x : ℝ, x ^ (2 * a) ∂(gaussianReal 0 1)) *
        (∫ y : ℝ, y ^ (2 * b) ∂(gaussianReal 0 1)) ≤
      oneAddAbsMoment (2 * a) * oneAddAbsMoment (2 * b) :=
    mul_le_mul ha hb hb0 (oneAddAbsMoment_nonneg _)
  exact mul_le_mul hab hj hj0
    (mul_nonneg (oneAddAbsMoment_nonneg _) (oneAddAbsMoment_nonneg _))

/-! ## The two dimension factors -/

lemma perturbed_first_scale_le {N : ℕ} (hN : 0 < N) :
    ((N : ℝ) + 2) * (2 / (N : ℝ)) ^ 3 ≤
      216 / ((N : ℝ) + 2) ^ 2 := by
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hN))
  have hn2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have hratio : (N : ℝ) + 2 ≤ 3 * (N : ℝ) := by nlinarith
  have hpow : ((N : ℝ) + 2) ^ 3 ≤ 27 * (N : ℝ) ^ 3 := by
    calc
      ((N : ℝ) + 2) ^ 3 ≤ (3 * (N : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hratio 3
      _ = 27 * (N : ℝ) ^ 3 := by ring
  rw [div_pow]
  field_simp [ne_of_gt hNp, ne_of_gt hn2]
  nlinarith [mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 8)]

lemma perturbed_second_scale_le {N q : ℕ} (hN : 0 < N) :
    ((N : ℝ) + 2) ^ (q + 1) * (2 / (N : ℝ)) ^ (q + 3) ≤
      (9 * 2 ^ (q + 3) * 3 ^ (q + 1)) / ((N : ℝ) + 2) ^ 2 := by
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hN))
  have hn2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have hratio : (N : ℝ) + 2 ≤ 3 * (N : ℝ) := by nlinarith
  have hpow' : ((N : ℝ) + 2) ^ (q + 3) ≤
      3 ^ (q + 3) * (N : ℝ) ^ (q + 3) := by
    calc
      ((N : ℝ) + 2) ^ (q + 3) ≤ (3 * (N : ℝ)) ^ (q + 3) :=
        pow_le_pow_left₀ (by positivity) hratio (q + 3)
      _ = 3 ^ (q + 3) * (N : ℝ) ^ (q + 3) := by rw [mul_pow]
  have hbound : ((N : ℝ) + 2) ^ (q + 3) ≤
      9 * 3 ^ (q + 1) * (N : ℝ) ^ (q + 3) := by
    calc
      ((N : ℝ) + 2) ^ (q + 3) ≤
          3 ^ (q + 3) * (N : ℝ) ^ (q + 3) := hpow'
      _ = 9 * 3 ^ (q + 1) * (N : ℝ) ^ (q + 3) := by
        rw [show q + 3 = (q + 1) + 2 by omega, pow_add]
        ring
  rw [div_pow]
  field_simp [ne_of_gt hNp, ne_of_gt hn2]
  have hpowadd :
      ((N : ℝ) + 2) ^ 2 * ((N : ℝ) + 2) ^ (q + 1) =
        ((N : ℝ) + 2) ^ (q + 3) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpowadd]
  simpa [mul_assoc, mul_comm, mul_left_comm] using hbound

/-! ## The integrated `T'_res` weight -/

/-- The weight dominating the squared `T'_res` integrand: the sum of the two separated
even-power terms produced by the squared Lipschitz estimate. -/
def perturbedResidualWeight (p : Polynomial ℝ) (N : ℕ) :
    (ℝ × (ℝ × (Fin N → ℝ))) → ℝ := by
  let q := p.natDegree
  let K := absCoeffSum p * (q : ℝ)
  exact fun z =>
    (2 ^ (2 * q) * K ^ 2) *
      (((N : ℝ) + 2) *
          (z.1 ^ 2 * z.2.1 ^ 4 *
            gammaNorm z.2.2 ^ (-((6 : ℕ) : ℝ))) +
        ((N : ℝ) + 2) ^ (q + 1) *
          (z.1 ^ (2 * (q + 1)) * z.2.1 ^ 4 *
            gammaNorm z.2.2 ^ (-((2 * (q + 3) : ℕ) : ℝ))))

lemma integrable_perturbedResidualWeight (p : Polynomial ℝ) {N : ℕ}
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N) :
    Integrable (perturbedResidualWeight p N) (perturbedResidualLaw N) := by
  let q := p.natDegree
  let K := absCoeffSum p * (q : ℝ)
  have h0 := integrable_perturbed_separated_even_inverse
    (N := N) (a := 1) (b := 2) (j := 3) (by omega)
  have h1 := integrable_perturbed_separated_even_inverse
    (N := N) (a := q + 1) (b := 2) (j := q + 3) (by omega)
  have h0' : Integrable (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
      ((N : ℝ) + 2) *
        (z.1 ^ 2 * z.2.1 ^ 4 *
          gammaNorm z.2.2 ^ (-((6 : ℕ) : ℝ))))
      (perturbedResidualLaw N) := by
    simpa [mul_assoc] using h0.const_mul ((N : ℝ) + 2)
  have h1' : Integrable (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
      ((N : ℝ) + 2) ^ (q + 1) *
        (z.1 ^ (2 * (q + 1)) * z.2.1 ^ 4 *
          gammaNorm z.2.2 ^ (-((2 * (q + 3) : ℕ) : ℝ))))
      (perturbedResidualLaw N) := by
    simpa [mul_assoc] using h1.const_mul (((N : ℝ) + 2) ^ (q + 1))
  dsimp [perturbedResidualWeight]
  exact (h0'.add h1').const_mul (2 ^ (2 * q) * K ^ 2)

lemma integral_perturbedResidualWeight_eq (p : Polynomial ℝ) {N : ℕ}
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N) :
    ∫ z, perturbedResidualWeight p N z ∂(perturbedResidualLaw N) =
      (2 ^ (2 * p.natDegree) *
        (absCoeffSum p * (p.natDegree : ℝ)) ^ 2) *
      (((N : ℝ) + 2) *
          ((∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1)) *
            (∫ y : ℝ, y ^ 4 ∂(gaussianReal 0 1)) *
              (∫ r : Fin N → ℝ,
                gammaNorm r ^ (-((6 : ℕ) : ℝ)) ∂(_root_.gaussianPi N))) +
        ((N : ℝ) + 2) ^ (p.natDegree + 1) *
          ((∫ x : ℝ, x ^ (2 * (p.natDegree + 1)) ∂(gaussianReal 0 1)) *
            (∫ y : ℝ, y ^ 4 ∂(gaussianReal 0 1)) *
              (∫ r : Fin N → ℝ,
                gammaNorm r ^ (-((2 * (p.natDegree + 3) : ℕ) : ℝ))
                  ∂(_root_.gaussianPi N)))) := by
  let q := p.natDegree
  let K := absCoeffSum p * (q : ℝ)
  have h0 := integrable_perturbed_separated_even_inverse
    (N := N) (a := 1) (b := 2) (j := 3) (by omega)
  have h1 := integrable_perturbed_separated_even_inverse
    (N := N) (a := q + 1) (b := 2) (j := q + 3) (by omega)
  have h0' : Integrable (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
      ((N : ℝ) + 2) *
        (z.1 ^ 2 * z.2.1 ^ 4 *
          gammaNorm z.2.2 ^ (-((6 : ℕ) : ℝ))))
      (perturbedResidualLaw N) := by
    simpa [mul_assoc] using h0.const_mul ((N : ℝ) + 2)
  have h1' : Integrable (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
      ((N : ℝ) + 2) ^ (q + 1) *
        (z.1 ^ (2 * (q + 1)) * z.2.1 ^ 4 *
          gammaNorm z.2.2 ^ (-((2 * (q + 3) : ℕ) : ℝ))))
      (perturbedResidualLaw N) := by
    simpa [mul_assoc] using h1.const_mul (((N : ℝ) + 2) ^ (q + 1))
  have hval0 := integral_perturbed_separated_even_inverse
    (N := N) (a := 1) (b := 2) (j := 3) (by omega)
  have hval1 := integral_perturbed_separated_even_inverse
    (N := N) (a := q + 1) (b := 2) (j := q + 3) (by omega)
  change ∫ z, (2 ^ (2 * q) * K ^ 2) *
      (((N : ℝ) + 2) *
          (z.1 ^ 2 * z.2.1 ^ 4 *
            gammaNorm z.2.2 ^ (-((6 : ℕ) : ℝ))) +
        ((N : ℝ) + 2) ^ (q + 1) *
          (z.1 ^ (2 * (q + 1)) * z.2.1 ^ 4 *
            gammaNorm z.2.2 ^ (-((2 * (q + 3) : ℕ) : ℝ))))
      ∂(perturbedResidualLaw N) = _
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add h0' h1',
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hval0' :
      ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          z.1 ^ 2 * z.2.1 ^ 4 *
            gammaNorm z.2.2 ^ (-((6 : ℕ) : ℝ))
          ∂(perturbedResidualLaw N) =
        (∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1)) *
          (∫ y : ℝ, y ^ 4 ∂(gaussianReal 0 1)) *
            (∫ r : Fin N → ℝ,
              gammaNorm r ^ (-((6 : ℕ) : ℝ)) ∂(_root_.gaussianPi N)) := by
    simpa using hval0
  have hval1' :
      ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          z.1 ^ (2 * (q + 1)) * z.2.1 ^ 4 *
            gammaNorm z.2.2 ^ (-((2 * (q + 3) : ℕ) : ℝ))
          ∂(perturbedResidualLaw N) =
        (∫ x : ℝ, x ^ (2 * (q + 1)) ∂(gaussianReal 0 1)) *
          (∫ y : ℝ, y ^ 4 ∂(gaussianReal 0 1)) *
            (∫ r : Fin N → ℝ,
              gammaNorm r ^ (-((2 * (q + 3) : ℕ) : ℝ)) ∂(_root_.gaussianPi N)) := by
    simpa using hval1
  rw [hval0', hval1']

/-! ## The scalar `T'_res` estimate -/

/-- The explicit constant, depending on `p` only through its coefficients and degree, in the
bound `integral_perturbed_residual_le` for the perturbed residual. -/
def perturbedResidualConst (p : Polynomial ℝ) : ℝ := by
  let q := p.natDegree
  let K := absCoeffSum p * (q : ℝ)
  exact 2 ^ (2 * q) * K ^ 2 *
    (216 * oneAddAbsMoment 2 * oneAddAbsMoment 4 +
      9 * 2 ^ (q + 3) * 3 ^ (q + 1) *
        oneAddAbsMoment (2 * (q + 1)) * oneAddAbsMoment 4)

lemma perturbedResidualConst_nonneg (p : Polynomial ℝ) :
    0 ≤ perturbedResidualConst p := by
  have h2 : 0 ≤ oneAddAbsMoment 2 := oneAddAbsMoment_nonneg _
  have h4 : 0 ≤ oneAddAbsMoment 4 := oneAddAbsMoment_nonneg _
  have hq : 0 ≤ oneAddAbsMoment (2 * (p.natDegree + 1)) :=
    oneAddAbsMoment_nonneg _
  have hsum : 0 ≤
      216 * oneAddAbsMoment 2 * oneAddAbsMoment 4 +
        9 * 2 ^ (p.natDegree + 3) * 3 ^ (p.natDegree + 1) *
          oneAddAbsMoment (2 * (p.natDegree + 1)) * oneAddAbsMoment 4 := by
    positivity
  have houter : 0 ≤
      2 ^ (2 * p.natDegree) *
        (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 := by positivity
  dsimp [perturbedResidualConst]
  exact mul_nonneg houter hsum

/-- On polynomials of degree at most `D`, `perturbedResidualConst p ≤ C ‖p‖²` for a constant `C`
depending only on `D`, where `‖p‖` is the Gaussian `L²` norm. -/

lemma perturbedResidualConst_le_of_natDegree_le (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Polynomial ℝ, p.natDegree ≤ D →
      perturbedResidualConst p ≤ C * ‖polynomialGaussianL2 p‖ ^ 2 := by
  obtain ⟨A, hApos, hA⟩ := exists_absCoeffSum_le_of_natDegree_le D
  let B : ℝ :=
    1 + (2 : ℝ) ^ (2 * D) * (A * (D : ℝ)) ^ 2 *
      (216 * oneAddAbsMoment 2 * oneAddAbsMoment 4 +
        9 * (2 : ℝ) ^ (D + 3) * (3 : ℝ) ^ (D + 1) *
          oneAddAbsMoment (2 * (D + 1)) * oneAddAbsMoment 4)
  have h2 : 0 ≤ oneAddAbsMoment 2 := oneAddAbsMoment_nonneg _
  have h4 : 0 ≤ oneAddAbsMoment 4 := oneAddAbsMoment_nonneg _
  have hDmom : 0 ≤ oneAddAbsMoment (2 * (D + 1)) :=
    oneAddAbsMoment_nonneg _
  have hbracketD : 0 ≤
      216 * oneAddAbsMoment 2 * oneAddAbsMoment 4 +
        9 * (2 : ℝ) ^ (D + 3) * (3 : ℝ) ^ (D + 1) *
          oneAddAbsMoment (2 * (D + 1)) * oneAddAbsMoment 4 := by
    positivity
  have houterD : 0 ≤
      (2 : ℝ) ^ (2 * D) * (A * (D : ℝ)) ^ 2 := by
    positivity
  have hBD : 0 ≤
      (2 : ℝ) ^ (2 * D) * (A * (D : ℝ)) ^ 2 *
        (216 * oneAddAbsMoment 2 * oneAddAbsMoment 4 +
          9 * (2 : ℝ) ^ (D + 3) * (3 : ℝ) ^ (D + 1) *
            oneAddAbsMoment (2 * (D + 1)) * oneAddAbsMoment 4) :=
    mul_nonneg houterD hbracketD
  have hBpos : 0 < B := by
    dsimp [B]
    linarith
  refine ⟨B, hBpos, ?_⟩
  intro p hp
  let q := p.natDegree
  let K := absCoeffSum p * (q : ℝ)
  have habs := hA p hp
  have hdeg : (q : ℝ) ≤ (D : ℝ) := by
    dsimp [q]
    exact_mod_cast hp
  have hmul :
      K ≤ (A * (D : ℝ)) * ‖polynomialGaussianL2 p‖ := by
    dsimp [K]
    calc
      absCoeffSum p * (q : ℝ) ≤
          (A * ‖polynomialGaussianL2 p‖) * (D : ℝ) :=
        mul_le_mul habs hdeg (Nat.cast_nonneg _) (by positivity)
      _ = (A * (D : ℝ)) * ‖polynomialGaussianL2 p‖ := by ring
  have hsqprod :
      K ^ 2 ≤ ((A * (D : ℝ)) * ‖polynomialGaussianL2 p‖) ^ 2 := by
    exact pow_le_pow_left₀
      (mul_nonneg (absCoeffSum_nonneg p) (by positivity)) hmul 2
  have hpow2outer :
      (2 : ℝ) ^ (2 * q) ≤ 2 ^ (2 * D) := by
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow2q :
      (2 : ℝ) ^ (q + 3) ≤ 2 ^ (D + 3) := by
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow3q :
      (3 : ℝ) ^ (q + 1) ≤ 3 ^ (D + 1) := by
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hmoment :
      oneAddAbsMoment (2 * (q + 1)) ≤ oneAddAbsMoment (2 * (D + 1)) :=
    oneAddAbsMoment_mono (by omega)
  have hpow23 :
      (2 : ℝ) ^ (q + 3) * 3 ^ (q + 1) ≤
        2 ^ (D + 3) * 3 ^ (D + 1) :=
    mul_le_mul hpow2q hpow3q (by positivity) (by positivity)
  have hqmom : 0 ≤ oneAddAbsMoment (2 * (q + 1)) :=
    oneAddAbsMoment_nonneg _
  have hpow23q_nonneg :
      0 ≤ (2 : ℝ) ^ (q + 3) * 3 ^ (q + 1) := by
    positivity
  have hpow23D_nonneg :
      0 ≤ (2 : ℝ) ^ (D + 3) * 3 ^ (D + 1) := by
    positivity
  have hpow23mom :
      ((2 : ℝ) ^ (q + 3) * 3 ^ (q + 1)) *
          oneAddAbsMoment (2 * (q + 1)) ≤
        (2 : ℝ) ^ (D + 3) * 3 ^ (D + 1) *
          oneAddAbsMoment (2 * (D + 1)) := by
    exact mul_le_mul hpow23 hmoment hqmom hpow23D_nonneg
  have hpow23Dmom_nonneg :
      0 ≤ (2 : ℝ) ^ (D + 3) * 3 ^ (D + 1) *
        oneAddAbsMoment (2 * (D + 1)) := by
    positivity
  have hpow23mom4 :
      (((2 : ℝ) ^ (q + 3) * 3 ^ (q + 1)) *
          oneAddAbsMoment (2 * (q + 1))) * oneAddAbsMoment 4 ≤
        ((2 : ℝ) ^ (D + 3) * 3 ^ (D + 1) *
          oneAddAbsMoment (2 * (D + 1))) * oneAddAbsMoment 4 := by
    exact mul_le_mul hpow23mom (le_refl _) h4 hpow23Dmom_nonneg
  have hterm :
      9 * (2 : ℝ) ^ (q + 3) * (3 : ℝ) ^ (q + 1) *
          oneAddAbsMoment (2 * (q + 1)) * oneAddAbsMoment 4 ≤
        9 * (2 : ℝ) ^ (D + 3) * (3 : ℝ) ^ (D + 1) *
          oneAddAbsMoment (2 * (D + 1)) * oneAddAbsMoment 4 := by
    calc
      9 * (2 : ℝ) ^ (q + 3) * (3 : ℝ) ^ (q + 1) *
            oneAddAbsMoment (2 * (q + 1)) * oneAddAbsMoment 4 =
          9 * ((((2 : ℝ) ^ (q + 3) * 3 ^ (q + 1)) *
            oneAddAbsMoment (2 * (q + 1))) * oneAddAbsMoment 4) := by ring
      _ ≤ 9 * (((2 : ℝ) ^ (D + 3) * 3 ^ (D + 1) *
            oneAddAbsMoment (2 * (D + 1))) * oneAddAbsMoment 4) := by
        exact mul_le_mul_of_nonneg_left hpow23mom4 (by norm_num)
      _ = 9 * (2 : ℝ) ^ (D + 3) * (3 : ℝ) ^ (D + 1) *
            oneAddAbsMoment (2 * (D + 1)) * oneAddAbsMoment 4 := by ring
  have hbracket :
      216 * oneAddAbsMoment 2 * oneAddAbsMoment 4 +
          9 * (2 : ℝ) ^ (q + 3) * (3 : ℝ) ^ (q + 1) *
            oneAddAbsMoment (2 * (q + 1)) * oneAddAbsMoment 4 ≤
        216 * oneAddAbsMoment 2 * oneAddAbsMoment 4 +
          9 * (2 : ℝ) ^ (D + 3) * (3 : ℝ) ^ (D + 1) *
            oneAddAbsMoment (2 * (D + 1)) * oneAddAbsMoment 4 :=
    add_le_add (le_refl _) hterm
  have hbase :
      (2 : ℝ) ^ (2 * q) * K ^ 2 ≤
        2 ^ (2 * D) * ((A * (D : ℝ)) * ‖polynomialGaussianL2 p‖) ^ 2 :=
    mul_le_mul hpow2outer hsqprod (by positivity) (by positivity)
  have hbaseR : 0 ≤
      (2 : ℝ) ^ (2 * D) * ((A * (D : ℝ)) * ‖polynomialGaussianL2 p‖) ^ 2 := by
    positivity
  have hbracketP : 0 ≤
      216 * oneAddAbsMoment 2 * oneAddAbsMoment 4 +
        9 * (2 : ℝ) ^ (q + 3) * (3 : ℝ) ^ (q + 1) *
          oneAddAbsMoment (2 * (q + 1)) * oneAddAbsMoment 4 := by
    positivity
  have hmain :
      (2 : ℝ) ^ (2 * q) * K ^ 2 *
          (216 * oneAddAbsMoment 2 * oneAddAbsMoment 4 +
            9 * (2 : ℝ) ^ (q + 3) * (3 : ℝ) ^ (q + 1) *
              oneAddAbsMoment (2 * (q + 1)) * oneAddAbsMoment 4) ≤
        2 ^ (2 * D) * ((A * (D : ℝ)) * ‖polynomialGaussianL2 p‖) ^ 2 *
          (216 * oneAddAbsMoment 2 * oneAddAbsMoment 4 +
            9 * (2 : ℝ) ^ (D + 3) * (3 : ℝ) ^ (D + 1) *
              oneAddAbsMoment (2 * (D + 1)) * oneAddAbsMoment 4) :=
    mul_le_mul hbase hbracket hbracketP hbaseR
  calc
    perturbedResidualConst p ≤
        2 ^ (2 * D) * ((A * (D : ℝ)) * ‖polynomialGaussianL2 p‖) ^ 2 *
          (216 * oneAddAbsMoment 2 * oneAddAbsMoment 4 +
            9 * (2 : ℝ) ^ (D + 3) * (3 : ℝ) ^ (D + 1) *
              oneAddAbsMoment (2 * (D + 1)) * oneAddAbsMoment 4) := by
      simpa [perturbedResidualConst, q, K] using hmain
    _ = (B - 1) * ‖polynomialGaussianL2 p‖ ^ 2 := by
      dsimp [B]
      ring
    _ ≤ B * ‖polynomialGaussianL2 p‖ ^ 2 := by
      have hnormsq : 0 ≤ ‖polynomialGaussianL2 p‖ ^ 2 := sq_nonneg _
      exact mul_le_mul_of_nonneg_right (by linarith) hnormsq

/-- The scalar `T'_res` estimate: for `N ≥ 4(deg p + 3) + 1`,
`𝔼 (p(W / √((V² + ‖R‖²)/(N+2))) - p(W / √(‖R‖²/(N+2))))² ≤ perturbedResidualConst p / (N+2)²`. -/
theorem integral_perturbed_residual_le (p : Polynomial ℝ) {N : ℕ}
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N) :
    ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
        (p.eval (z.1 / Real.sqrt ((z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
            ((N : ℝ) + 2))) -
          p.eval (z.1 / Real.sqrt (gammaNorm z.2.2 ^ 2 / ((N : ℝ) + 2)))) ^ 2
        ∂(perturbedResidualLaw N) ≤
      perturbedResidualConst p / ((N : ℝ) + 2) ^ 2 := by
  have hNpos : 0 < N := by omega
  have hcast : ((N + 2 : ℕ) : ℝ) = (N : ℝ) + 2 := by
    push_cast
    ring
  have hle : ∀ᵐ z : ℝ × (ℝ × (Fin N → ℝ)) ∂(perturbedResidualLaw N),
      (p.eval (z.1 / Real.sqrt ((z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
          ((N : ℝ) + 2))) -
        p.eval (z.1 / Real.sqrt (gammaNorm z.2.2 ^ 2 / ((N : ℝ) + 2)))) ^ 2 ≤
      perturbedResidualWeight p N z := by
    filter_upwards [perturbed_ae_snd_ne_zero N hNpos] with z hz
    have hr : 0 < gammaNorm z.2.2 := gammaNorm_pos hz
    have hpoint := perturbed_eval_sq_le p (n := N + 2)
      (w := z.1) (v := z.2.1) (r := gammaNorm z.2.2) (by omega) hr
    have hrpow0 : gammaNorm z.2.2 ^ (-((6 : ℕ) : ℝ)) =
        (gammaNorm z.2.2 ^ 6)⁻¹ := by
      rw [Real.rpow_neg hr.le, Real.rpow_natCast]
    have hrpowq : gammaNorm z.2.2 ^ (-((2 * (p.natDegree + 3) : ℕ) : ℝ)) =
        (gammaNorm z.2.2 ^ (2 * (p.natDegree + 3)))⁻¹ := by
      rw [Real.rpow_neg hr.le, Real.rpow_natCast]
    rw [hcast, ← hrpow0, ← hrpowq] at hpoint
    dsimp [perturbedResidualWeight]
    convert hpoint using 1; ring_nf
  have hnonneg : ∀ᵐ z : ℝ × (ℝ × (Fin N → ℝ)) ∂(perturbedResidualLaw N),
      0 ≤ (p.eval (z.1 / Real.sqrt ((z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
          ((N : ℝ) + 2))) -
        p.eval (z.1 / Real.sqrt (gammaNorm z.2.2 ^ 2 / ((N : ℝ) + 2)))) ^ 2 :=
    Filter.Eventually.of_forall (fun z => sq_nonneg _)
  have hmono := integral_mono_of_nonneg hnonneg
    (integrable_perturbedResidualWeight p hN) hle
  rw [integral_perturbedResidualWeight_eq p hN] at hmono
  let q := p.natDegree
  let K := absCoeffSum p * (q : ℝ)
  have hbase0 :
      (∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1)) *
          (∫ y : ℝ, y ^ 4 ∂(gaussianReal 0 1)) *
            (∫ r : Fin N → ℝ,
              gammaNorm r ^ (-((6 : ℕ) : ℝ)) ∂(_root_.gaussianPi N)) ≤
        oneAddAbsMoment 2 * oneAddAbsMoment 4 * (2 / (N : ℝ)) ^ 3 := by
    have h := integral_perturbed_separated_even_inverse_le
      (N := N) (a := 1) (b := 2) (j := 3) (by omega)
    rw [integral_perturbed_separated_even_inverse (by omega)] at h
    simpa using h
  have hbaseq :
      (∫ x : ℝ, x ^ (2 * (q + 1)) ∂(gaussianReal 0 1)) *
          (∫ y : ℝ, y ^ 4 ∂(gaussianReal 0 1)) *
            (∫ r : Fin N → ℝ,
              gammaNorm r ^ (-((2 * (q + 3) : ℕ) : ℝ))
                ∂(_root_.gaussianPi N)) ≤
        oneAddAbsMoment (2 * (q + 1)) * oneAddAbsMoment 4 *
          (2 / (N : ℝ)) ^ (q + 3) := by
    have h := integral_perturbed_separated_even_inverse_le
      (N := N) (a := q + 1) (b := 2) (j := q + 3) (by omega)
    rw [integral_perturbed_separated_even_inverse (by omega)] at h
    simpa using h
  have hscale0 :
      ((N : ℝ) + 2) *
          (oneAddAbsMoment 2 * oneAddAbsMoment 4 * (2 / (N : ℝ)) ^ 3) ≤
        216 * oneAddAbsMoment 2 * oneAddAbsMoment 4 /
          ((N : ℝ) + 2) ^ 2 := by
    calc
      ((N : ℝ) + 2) *
          (oneAddAbsMoment 2 * oneAddAbsMoment 4 * (2 / (N : ℝ)) ^ 3) =
        (oneAddAbsMoment 2 * oneAddAbsMoment 4) *
          (((N : ℝ) + 2) * (2 / (N : ℝ)) ^ 3) := by ring
      _ ≤ (oneAddAbsMoment 2 * oneAddAbsMoment 4) *
          (216 / ((N : ℝ) + 2) ^ 2) := by
        exact mul_le_mul_of_nonneg_left (perturbed_first_scale_le hNpos)
          (mul_nonneg (oneAddAbsMoment_nonneg _) (oneAddAbsMoment_nonneg _))
      _ = _ := by ring
  have hscaleq :
      ((N : ℝ) + 2) ^ (q + 1) *
          (oneAddAbsMoment (2 * (q + 1)) * oneAddAbsMoment 4 *
            (2 / (N : ℝ)) ^ (q + 3)) ≤
        (9 * 2 ^ (q + 3) * 3 ^ (q + 1) *
          oneAddAbsMoment (2 * (q + 1)) * oneAddAbsMoment 4) /
            ((N : ℝ) + 2) ^ 2 := by
    calc
      ((N : ℝ) + 2) ^ (q + 1) *
          (oneAddAbsMoment (2 * (q + 1)) * oneAddAbsMoment 4 *
            (2 / (N : ℝ)) ^ (q + 3)) =
        (oneAddAbsMoment (2 * (q + 1)) * oneAddAbsMoment 4) *
          (((N : ℝ) + 2) ^ (q + 1) * (2 / (N : ℝ)) ^ (q + 3)) := by ring
      _ ≤ (oneAddAbsMoment (2 * (q + 1)) * oneAddAbsMoment 4) *
          ((9 * 2 ^ (q + 3) * 3 ^ (q + 1)) /
            ((N : ℝ) + 2) ^ 2) := by
        exact mul_le_mul_of_nonneg_left (perturbed_second_scale_le hNpos)
          (mul_nonneg (oneAddAbsMoment_nonneg _) (oneAddAbsMoment_nonneg _))
      _ = _ := by ring
  have hsum :
      ((N : ℝ) + 2) *
          ((∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1)) *
            (∫ y : ℝ, y ^ 4 ∂(gaussianReal 0 1)) *
              (∫ r : Fin N → ℝ,
                gammaNorm r ^ (-((6 : ℕ) : ℝ)) ∂(_root_.gaussianPi N))) +
        ((N : ℝ) + 2) ^ (q + 1) *
          ((∫ x : ℝ, x ^ (2 * (q + 1)) ∂(gaussianReal 0 1)) *
            (∫ y : ℝ, y ^ 4 ∂(gaussianReal 0 1)) *
              (∫ r : Fin N → ℝ,
                gammaNorm r ^ (-((2 * (q + 3) : ℕ) : ℝ))
                  ∂(_root_.gaussianPi N))) ≤
        (216 * oneAddAbsMoment 2 * oneAddAbsMoment 4 +
          9 * 2 ^ (q + 3) * 3 ^ (q + 1) *
            oneAddAbsMoment (2 * (q + 1)) * oneAddAbsMoment 4) /
          ((N : ℝ) + 2) ^ 2 := by
    have hsum' := add_le_add
      (le_trans (mul_le_mul_of_nonneg_left hbase0 (by positivity)) hscale0)
      (le_trans (mul_le_mul_of_nonneg_left hbaseq (by positivity)) hscaleq)
    calc
      _ ≤ 216 * oneAddAbsMoment 2 * oneAddAbsMoment 4 /
            ((N : ℝ) + 2) ^ 2 +
          (9 * 2 ^ (q + 3) * 3 ^ (q + 1) *
            oneAddAbsMoment (2 * (q + 1)) * oneAddAbsMoment 4) /
            ((N : ℝ) + 2) ^ 2 := hsum'
      _ = _ := by ring
  calc
    ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
        (p.eval (z.1 / Real.sqrt ((z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
            ((N : ℝ) + 2))) -
          p.eval (z.1 / Real.sqrt (gammaNorm z.2.2 ^ 2 / ((N : ℝ) + 2)))) ^ 2
        ∂(perturbedResidualLaw N) ≤
      (2 ^ (2 * p.natDegree) *
        (absCoeffSum p * (p.natDegree : ℝ)) ^ 2) *
        (((N : ℝ) + 2) *
            ((∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1)) *
              (∫ y : ℝ, y ^ 4 ∂(gaussianReal 0 1)) *
                (∫ r : Fin N → ℝ,
                  gammaNorm r ^ (-((6 : ℕ) : ℝ)) ∂(_root_.gaussianPi N))) +
          ((N : ℝ) + 2) ^ (p.natDegree + 1) *
            ((∫ x : ℝ, x ^ (2 * (p.natDegree + 1)) ∂(gaussianReal 0 1)) *
              (∫ y : ℝ, y ^ 4 ∂(gaussianReal 0 1)) *
                (∫ r : Fin N → ℝ,
                  gammaNorm r ^ (-((2 * (p.natDegree + 3) : ℕ) : ℝ))
                    ∂(_root_.gaussianPi N)))) := hmono
    _ ≤ (2 ^ (2 * p.natDegree) *
        (absCoeffSum p * (p.natDegree : ℝ)) ^ 2) *
        ((216 * oneAddAbsMoment 2 * oneAddAbsMoment 4 +
          9 * 2 ^ (p.natDegree + 3) * 3 ^ (p.natDegree + 1) *
            oneAddAbsMoment (2 * (p.natDegree + 1)) * oneAddAbsMoment 4) /
          ((N : ℝ) + 2) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [q] using hsum
    _ = perturbedResidualConst p / ((N : ℝ) + 2) ^ 2 := by
      dsimp [perturbedResidualConst]
      ring

/-- The full rotated `T'_res` residual
`p(W / √((W² + V² + ‖R‖²)/(N+2))) - p(W / √(‖R‖²/(N+2)))` has second moment at most
`(2 residualConst p + 2 perturbedResidualConst p) / (N+2)²`.  It is the sum of the first bracket
(ambient denominator `N + 2`, radius block of dimension `N + 1`) and the second bracket bounded
by `integral_perturbed_residual_le`. -/

theorem integral_full_perturbed_residual_le (p : Polynomial ℝ) {N : ℕ}
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N) :
    ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
        (p.eval (z.1 / Real.sqrt ((z.1 ^ 2 + z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
            ((N : ℝ) + 2))) -
          p.eval (z.1 / Real.sqrt (gammaNorm z.2.2 ^ 2 / ((N : ℝ) + 2)))) ^ 2
        ∂(perturbedResidualLaw N) ≤
      (2 * residualConst p + 2 * perturbedResidualConst p) /
        ((N : ℝ) + 2) ^ 2 := by
  let a : (ℝ × (ℝ × (Fin N → ℝ))) → ℝ := fun z =>
    p.eval (z.1 / Real.sqrt ((z.1 ^ 2 + z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
      ((N : ℝ) + 2))) -
      p.eval (z.1 / Real.sqrt ((z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
        ((N : ℝ) + 2)))
  let b : (ℝ × (ℝ × (Fin N → ℝ))) → ℝ := fun z =>
    p.eval (z.1 / Real.sqrt ((z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
      ((N : ℝ) + 2))) -
      p.eval (z.1 / Real.sqrt (gammaNorm z.2.2 ^ 2 / ((N : ℝ) + 2)))
  let c : (ℝ × (ℝ × (Fin N → ℝ))) → ℝ := fun z =>
    p.eval (z.1 / Real.sqrt ((z.1 ^ 2 + z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
      ((N : ℝ) + 2))) -
      p.eval (z.1 / Real.sqrt (gammaNorm z.2.2 ^ 2 / ((N : ℝ) + 2)))
  let i := p.natDegree + 3
  let T : (ℝ × (ℝ × (Fin N → ℝ))) → ℝ := fun z =>
    scaledRadialArg ((N : ℝ) + 2)
      (perturbedFirstRadiusCoordinateMap N z)
  let W : (ℝ × (ℝ × (Fin N → ℝ))) → ℝ := fun z =>
    (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
      2 ^ (2 * (p.natDegree + 3)) *
      (1 / ((N : ℝ) + 2) ^ 2)) *
      (1 + T z ^ (2 * (p.natDegree + 3)))
  have hgamma : Measurable (gammaNorm : (Fin N → ℝ) → ℝ) := by
    change Measurable (fun y : Fin N → ℝ =>
      ‖(WithLp.toLp (2 : ℝ≥0∞) y : EuclideanSpace ℝ (Fin N))‖)
    exact measurable_norm.comp
      (WithLp.measurable_toLp (2 : ℝ≥0∞) (Fin N → ℝ))
  have hWcoord : Measurable
      (fun z : ℝ × (ℝ × (Fin N → ℝ)) => z.1) := measurable_fst
  have hVcoord : Measurable
      (fun z : ℝ × (ℝ × (Fin N → ℝ)) => z.2.1) :=
    measurable_fst.comp measurable_snd
  have hRnorm : Measurable
      (fun z : ℝ × (ℝ × (Fin N → ℝ)) => gammaNorm z.2.2) :=
    hgamma.comp (measurable_snd.comp measurable_snd)
  have htotalArg : Measurable
      (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
        z.1 / Real.sqrt ((z.1 ^ 2 + z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
          ((N : ℝ) + 2))) := by
    have hsum := (hWcoord.pow_const 2).add (hVcoord.pow_const 2)
    have hsum' := hsum.add (hRnorm.pow_const 2)
    have hden : Measurable
        (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
          (z.1 ^ 2 + z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
            ((N : ℝ) + 2)) :=
      hsum'.div (measurable_const : Measurable
        (fun _ : ℝ × (ℝ × (Fin N → ℝ)) => ((N : ℝ) + 2)))
    exact hWcoord.div hden.sqrt
  have hinterArg : Measurable
      (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
        z.1 / Real.sqrt ((z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
          ((N : ℝ) + 2))) := by
    have hsum := (hVcoord.pow_const 2).add (hRnorm.pow_const 2)
    have hden : Measurable
        (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
          (z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
            ((N : ℝ) + 2)) :=
      hsum.div (measurable_const : Measurable
        (fun _ : ℝ × (ℝ × (Fin N → ℝ)) => ((N : ℝ) + 2)))
    exact hWcoord.div hden.sqrt
  have hradArg : Measurable
      (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
        z.1 / Real.sqrt (gammaNorm z.2.2 ^ 2 / ((N : ℝ) + 2))) := by
    have hden : Measurable
        (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
          gammaNorm z.2.2 ^ 2 / ((N : ℝ) + 2)) :=
      (hRnorm.pow_const 2).div (measurable_const : Measurable
        (fun _ : ℝ × (ℝ × (Fin N → ℝ)) => ((N : ℝ) + 2)))
    exact hWcoord.div hden.sqrt
  have hp : Measurable (fun t : ℝ => p.eval t) := p.continuous.measurable
  have ha_meas : Measurable a := by
    dsimp [a]
    exact (hp.comp htotalArg).sub (hp.comp hinterArg)
  have hb_meas : Measurable b := by
    dsimp [b]
    exact (hp.comp hinterArg).sub (hp.comp hradArg)
  have hNpos : 0 < N := by omega
  have hstd_int : Integrable
      (fun y : ℝ × (Fin (N + 1) → ℝ) => radialArg y ^ (2 * i))
      (residualLaw (N + 1)) :=
    integrable_radialArg_pow (N := N + 1) (i := i) (by dsimp [i]; omega)
  have hscaled_meas : Measurable
      (fun y : ℝ × (Fin (N + 1) → ℝ) =>
        scaledRadialArg ((N : ℝ) + 2) y ^ (2 * i)) :=
    (measurable_scaledRadialArg (M := N + 1)
      (D := (N : ℝ) + 2)).pow_const (2 * i)
  have hscaled_le_norm : ∀ᵐ y ∂(residualLaw (N + 1)),
      ‖scaledRadialArg ((N : ℝ) + 2) y ^ (2 * i)‖ ≤
        radialArg y ^ (2 * i) := by
    filter_upwards [ae_snd_ne_zero (N + 1) (by omega)] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (even_pow_nonneg _ _)]
    exact scaledRadialArg_le_radialArg hNpos hy
  have hscaled_int_target : Integrable
      (fun y : ℝ × (Fin (N + 1) → ℝ) =>
        scaledRadialArg ((N : ℝ) + 2) y ^ (2 * i))
      (residualLaw (N + 1)) :=
    hstd_int.mono' hscaled_meas.aestronglyMeasurable hscaled_le_norm
  have hmp := measurePreserving_perturbedFirstRadiusCoordinateMap N
  have hscaled_int_source : Integrable
      (fun z => T z ^ (2 * i)) (perturbedResidualLaw N) := by
    have hcomp := (hmp.integrable_comp hscaled_meas.aestronglyMeasurable).2
      hscaled_int_target
    simpa [T, Function.comp_def] using hcomp
  have hone : Integrable
      (fun _ : ℝ × (ℝ × (Fin N → ℝ)) => (1 : ℝ))
      (perturbedResidualLaw N) := integrable_const _
  have hW_int : Integrable W (perturbedResidualLaw N) := by
    have hsum := hone.add hscaled_int_source
    convert hsum.const_mul
      (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
        2 ^ (2 * (p.natDegree + 3)) *
        (1 / ((N : ℝ) + 2) ^ 2)) using 1
  have hfirst := perturbed_first_residual_sq_le_ae p hN
  have hfirst' : ∀ᵐ z : ℝ × (ℝ × (Fin N → ℝ)) ∂(perturbedResidualLaw N),
      a z ^ 2 ≤ W z := by
    simpa [a, W, T] using hfirst
  have ha_norm : ∀ᵐ z : ℝ × (ℝ × (Fin N → ℝ)) ∂(perturbedResidualLaw N),
      ‖a z ^ 2‖ ≤ W z := by
    filter_upwards [hfirst'] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hz
  have ha_int : Integrable (fun z => a z ^ 2) (perturbedResidualLaw N) :=
    hW_int.mono' (ha_meas.pow_const 2).aestronglyMeasurable ha_norm
  have hsecond : ∀ᵐ z : ℝ × (ℝ × (Fin N → ℝ)) ∂(perturbedResidualLaw N),
      b z ^ 2 ≤ perturbedResidualWeight p N z := by
    filter_upwards [perturbed_ae_snd_ne_zero N hNpos] with z hz
    have hr : 0 < gammaNorm z.2.2 := gammaNorm_pos hz
    have hpoint := perturbed_eval_sq_le p (n := N + 2)
      (w := z.1) (v := z.2.1) (r := gammaNorm z.2.2) (by omega) hr
    have hrpow0 : gammaNorm z.2.2 ^ (-((6 : ℕ) : ℝ)) =
        (gammaNorm z.2.2 ^ 6)⁻¹ := by
      rw [Real.rpow_neg hr.le, Real.rpow_natCast]
    have hrpowq : gammaNorm z.2.2 ^ (-((2 * (p.natDegree + 3) : ℕ) : ℝ)) =
        (gammaNorm z.2.2 ^ (2 * (p.natDegree + 3)))⁻¹ := by
      rw [Real.rpow_neg hr.le, Real.rpow_natCast]
    have hcast : ((N + 2 : ℕ) : ℝ) = (N : ℝ) + 2 := by
      push_cast
      ring
    rw [hcast, ← hrpow0, ← hrpowq] at hpoint
    dsimp [b, perturbedResidualWeight]
    convert hpoint using 1; ring_nf
  have hsecond_norm : ∀ᵐ z : ℝ × (ℝ × (Fin N → ℝ)) ∂(perturbedResidualLaw N),
      ‖b z ^ 2‖ ≤ perturbedResidualWeight p N z := by
    filter_upwards [hsecond] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hz
  have hb_int : Integrable (fun z => b z ^ 2) (perturbedResidualLaw N) :=
    (integrable_perturbedResidualWeight p hN).mono'
      (hb_meas.pow_const 2).aestronglyMeasurable hsecond_norm
  have hsplit : ∀ z : ℝ × (ℝ × (Fin N → ℝ)), c z = a z + b z := by
    intro z
    dsimp [a, b, c]
    ring
  have hfull_nonneg : ∀ᵐ z : ℝ × (ℝ × (Fin N → ℝ)) ∂(perturbedResidualLaw N),
      0 ≤ c z ^ 2 := Filter.Eventually.of_forall (fun z => sq_nonneg _)
  have hfull_le : ∀ᵐ z : ℝ × (ℝ × (Fin N → ℝ)) ∂(perturbedResidualLaw N),
      c z ^ 2 ≤ 2 * a z ^ 2 + 2 * b z ^ 2 := by
    filter_upwards [] with z
    rw [hsplit z]
    nlinarith [sq_nonneg (a z - b z)]
  have hsum_int := (ha_int.const_mul (2 : ℝ)).add (hb_int.const_mul (2 : ℝ))
  have hmono := integral_mono_of_nonneg hfull_nonneg hsum_int hfull_le
  have ha_bound :
      (∫ z : ℝ × (ℝ × (Fin N → ℝ)), a z ^ 2 ∂(perturbedResidualLaw N)) ≤
        residualConst p / ((N : ℝ) + 2) ^ 2 := by
    simpa [a] using (integral_perturbed_first_residual_le p hN)
  have hb_bound :
      (∫ z : ℝ × (ℝ × (Fin N → ℝ)), b z ^ 2 ∂(perturbedResidualLaw N)) ≤
        perturbedResidualConst p / ((N : ℝ) + 2) ^ 2 := by
    simpa [b] using (integral_perturbed_residual_le p hN)
  calc
    ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
        (p.eval (z.1 / Real.sqrt ((z.1 ^ 2 + z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
            ((N : ℝ) + 2))) -
          p.eval (z.1 / Real.sqrt (gammaNorm z.2.2 ^ 2 / ((N : ℝ) + 2)))) ^ 2
        ∂(perturbedResidualLaw N) ≤
      _ := hmono
    _ = 2 * (∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          a z ^ 2 ∂(perturbedResidualLaw N)) +
        2 * (∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          b z ^ 2 ∂(perturbedResidualLaw N)) := by
      change (∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          2 * a z ^ 2 + 2 * b z ^ 2 ∂(perturbedResidualLaw N)) = _
      rw [integral_add (ha_int.const_mul 2) (hb_int.const_mul 2),
        integral_const_mul, integral_const_mul]
    _ ≤ 2 * (residualConst p / ((N : ℝ) + 2) ^ 2) +
        2 * (perturbedResidualConst p / ((N : ℝ) + 2) ^ 2) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left ha_bound (by positivity))
        (mul_le_mul_of_nonneg_left hb_bound (by positivity))
    _ = (2 * residualConst p + 2 * perturbedResidualConst p) /
        ((N : ℝ) + 2) ^ 2 := by ring

end

end UniqueGames.EldanMoshkovitz
