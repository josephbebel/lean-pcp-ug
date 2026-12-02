import Gaussian.Hypercontractivity.OU.Concrete

/-!
# The primal hypercontractive estimate at an arbitrary time

For every `T ≥ 0`, antitonicity of `gaussianΦε` on `Set.Icc 0 T` gives
`Φε T ≤ Φε 0`, i.e. the primal estimate

`‖P_T f‖_{q(T)} ≤ ‖f‖₂`,  `q(T) = 1 + e^{2T}`,  `P_T = U_{e^{-T}}`.

At `T = log √2`, this specializes to the `2 → 3` estimate; the corresponding dual parameter is
`s = e^{-2T}`. The final result, for bounded measurable `f`, is
`gaussianOUHypercontractive_of_bdd_general`.

## Integrability

Every statement below is about a function with values in `[0, 1]` (or bounded by an explicit `M`)
on the *probability* measure `γⁿ`, so all the Bochner integrals appearing are integrals of
bounded measurable functions and are finite; none of the inequalities is vacuous.
The `ε`-regularised statements additionally have integrands bounded below by `ε^{q} > 0`.

Sanity checks on the general-`T` statement: at `T = 0` it reads `(𝔼 (f+ε)²)^{1/2} ≤ (𝔼 (f+ε)²)^{1/2}`
(equality, `q(0) = 2`); at `T = log √2` it is
`mooGaussianOUHypercontractiveSqrtTwoNonnegEps_smooth_theorem`; for `f = 0` both sides are `ε`;
as `T → ∞` the exponent `q(T) → ∞` and the bound becomes `‖f‖_∞ ≤ ‖f‖₂` in the limit, which is
false for a *fixed* `f`, but there is no contradiction because `P_T f → 𝔼 f` at the same time.
-/

namespace Gaussian
namespace Hypercontractivity

open MeasureTheory Gaussian Gaussian

noncomputable section

/-! ## A uniform Lipschitz bound for `x ↦ x ^ q` on a bounded interval

These are the versions for a general real exponent `q ≥ 1` of the cube estimate
`abs_gaussianMean_shift_cube_sub_le_L1_of_range01`.
-/

/-- Bernoulli's inequality, rearranged: if `0 ≤ b ≤ a` and `1 ≤ q` then
`a ^ q - b ^ q ≤ q * a ^ (q - 1) * (a - b)`. -/
lemma rpow_sub_rpow_le_of_le {a b q : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hq : 1 ≤ q) :
    a ^ q - b ^ q ≤ q * a ^ (q - 1) * (a - b) := by
  have ha : 0 ≤ a := le_trans hb hba
  rcases eq_or_lt_of_le ha with ha0 | hapos
  · have hb0 : b = 0 := le_antisymm (by rw [← ha0] at hba; exact hba) hb
    subst hb0
    rw [← ha0]
    simp
  · set t : ℝ := (b - a) / a with ht
    have ht1 : (-1 : ℝ) ≤ t := by
      rw [ht, le_div_iff₀ hapos]
      linarith
    have hber : 1 + q * t ≤ (1 + t) ^ q := one_add_mul_self_le_rpow_one_add ht1 hq
    have h1t : 1 + t = b / a := by
      rw [ht]; field_simp; ring
    rw [h1t] at hber
    have hdiv : (b / a) ^ q = b ^ q / a ^ q := Real.div_rpow hb ha q
    rw [hdiv] at hber
    have haq : (0 : ℝ) < a ^ q := Real.rpow_pos_of_pos hapos q
    have hmul := mul_le_mul_of_nonneg_right hber haq.le
    rw [div_mul_cancel₀ _ haq.ne'] at hmul
    have hsplit : a ^ (q - 1) * a = a ^ q := by
      rw [Real.rpow_sub hapos, Real.rpow_one]
      field_simp
    have hta : t * a ^ q = (b - a) * a ^ (q - 1) := by
      rw [ht, ← hsplit]
      field_simp
    nlinarith [hmul, hta]

/-- Uniform Lipschitz bound for `x ↦ x ^ q` on `[0, C]`, valid for every real `q ≥ 1`. -/
lemma abs_rpow_sub_rpow_le {a b C q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haC : a ≤ C) (hbC : b ≤ C) (hq : 1 ≤ q) :
    |a ^ q - b ^ q| ≤ q * C ^ (q - 1) * |a - b| := by
  have key : ∀ u v : ℝ, 0 ≤ v → v ≤ u → u ≤ C →
      u ^ q - v ^ q ≤ q * C ^ (q - 1) * (u - v) := by
    intro u v hv hvu huC
    refine le_trans (rpow_sub_rpow_le_of_le hv hvu hq) ?_
    have hmono : u ^ (q - 1) ≤ C ^ (q - 1) :=
      Real.rpow_le_rpow (le_trans hv hvu) huC (by linarith)
    have hq0 : (0 : ℝ) ≤ q := le_trans zero_le_one hq
    have hsub : (0 : ℝ) ≤ u - v := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hq0) hsub
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (by
      have := Real.rpow_le_rpow hb h (le_trans zero_le_one hq)
      linarith), abs_of_nonneg (by linarith)]
    exact key a b hb h haC
  · rw [abs_of_nonpos (by
      have := Real.rpow_le_rpow ha h (le_trans zero_le_one hq)
      linarith), abs_of_nonpos (by linarith)]
    have := key b a ha h hbC
    linarith

/-! ## The primal estimate at an arbitrary time `T ≥ 0` -/

/-- The `ε`-regularised Gross/Nelson bound, for smooth input, at an **arbitrary** time `T ≥ 0`.

This is `Gaussian.mooGaussianOUHypercontractiveSqrtTwoNonnegEps_smooth_theorem` with the
right endpoint of the interval left free. The proof is the same: `Φε` is antitone on `[0, T]`
(from continuity and `deriv ≤ 0` on the interior), and we evaluate that
antitonicity at `T` instead of at `log √2`. The degenerate case `T = 0` is handled separately
(`Set.Icc 0 0` is a single point). -/
theorem gaussianOUHypercontractiveNonnegEps_smooth_general
    {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ)
    (hsmooth : MooGaussianAεSmoothInput n f) (hε : 0 < ε)
    (T : ℝ) (hT0 : 0 ≤ T) :
    (Gaussian.gaussianMean n
        (fun z => (ornsteinUhlenbeck' n T f z + ε) ^ gaussianGrossQ T)) ^
        (1 / gaussianGrossQ T) ≤
      (Gaussian.gaussianMean n (fun z => (f z + ε) ^ (2 : ℝ))) ^ (1 / 2 : ℝ) := by
  have hanti :
      AntitoneOn (gaussianΦε n f ε) (Set.Icc (0 : ℝ) T) := by
    rcases eq_or_lt_of_le hT0 with hT0' | hTpos
    · -- `T = 0`: the interval is the single point `{0}`.
      intro a ha b hb _
      have ha0 : a = 0 := le_antisymm (by rw [hT0']; exact ha.2) ha.1
      have hb0 : b = 0 := le_antisymm (by rw [hT0']; exact hb.2) hb.1
      rw [ha0, hb0]
    refine antitoneOn_of_deriv_nonpos (D := Set.Icc (0 : ℝ) T)
      (convex_Icc _ _) ?_ ?_ ?_
    · exact mooGaussianGrossNelsonSmoothContinuousOn_theorem hTpos f ε hsmooth hε
    · intro t ht
      have ht' : t ∈ Set.Ioo (0 : ℝ) T := by
        simpa [interior_Icc] using ht
      exact (gaussianΦε_differentiableAt_smooth_theorem f ε hsmooth hε t ht').differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ioo (0 : ℝ) T := by
        simpa [interior_Icc] using ht
      exact mooGaussianGrossNelsonDeriv_nonpos_smooth_theorem f ε hsmooth hε t ht'
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x => (hsmooth.range x).1
  have hA0 : 0 < gaussianAε n f ε 0 := by
    have hAint :
        Integrable (fun x => (gaussianUε n f ε 0 x) ^ gaussianGrossQ 0) (Gaussian.gaussianPi n) :=
      gaussianAε_integrable_of_smoothInput (T := T) hsmooth hε ⟨le_rfl, hT0⟩
    exact gaussianAε_pos (n := n) (f := f) (ε := ε) (t := 0) hf_nonneg hε hAint
  have hAT : 0 < gaussianAε n f ε T := by
    have hAint :
        Integrable (fun x => (gaussianUε n f ε T x) ^ gaussianGrossQ T) (Gaussian.gaussianPi n) :=
      gaussianAε_integrable_of_smoothInput (T := T) hsmooth hε ⟨hT0, le_rfl⟩
    exact gaussianAε_pos (n := n) (f := f) (ε := ε) (t := T) hf_nonneg hε hAint
  have hΦ : gaussianΦε n f ε T ≤ gaussianΦε n f ε 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT0⟩
    have hTmem : T ∈ Set.Icc (0 : ℝ) T := ⟨hT0, le_rfl⟩
    exact hanti h0 hTmem hT0
  have hA :=
    gaussianAε_rpow_le_of_gaussianΦε_le (n := n) (f := f) (ε := ε) hAT hA0 hΦ
  have hright :
      (gaussianAε n f ε 0) ^ (1 / gaussianGrossQ 0) =
        (Gaussian.gaussianMean n (fun z => (f z + ε) ^ (2 : ℝ))) ^ (1 / 2 : ℝ) := by
    rw [gaussianGrossQ_zero]
    unfold gaussianAε gaussianUε ornsteinUhlenbeck'
    simp [gaussianNoiseOp, Gaussian.gaussianMean, gaussianGrossQ_zero]
  rw [hright] at hA
  exact hA

/-! ## Removing the regularisation `ε` and the smoothness of the input

The argument is the one used at `T = log √2` for
`mooGaussianOUHypercontractiveSqrtTwo_of_bdd_exists_theorem`: apply the smooth statement to
`P_σ f` (which is smooth), let `σ → 0⁺`, then let `ε → 0⁺`, then rescale a bounded nonnegative
function into `[0,1]`, then dominate `|f|`. The only exponent-specific ingredient at `q = 3` is
the cube estimate `abs_gaussianMean_shift_cube_sub_le_L1_of_range01`; the two lemmas below are
its general-`q` versions.
-/

/-- `(u + ε)^q` is integrable on `γⁿ` when `u` takes values in `[0,1]`. -/
lemma integrable_rpow_shift_of_range01 {n : ℕ} {u : (Fin n → ℝ) → ℝ} {ε q : ℝ}
    (hu : Measurable u) (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hε : 0 ≤ ε) (hq : 0 ≤ q) :
    Integrable (fun z => (u z + ε) ^ q) (Gaussian.gaussianPi n) := by
  have hmeas : Measurable (fun z => (u z + ε) ^ q) :=
    (Real.continuous_rpow_const hq).measurable.comp (hu.add measurable_const)
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((1 + ε) ^ q) ?_
  filter_upwards with z
  have h0 : 0 ≤ u z + ε := by linarith [(hu01 z).1]
  have h1 : u z + ε ≤ 1 + ε := by linarith [(hu01 z).2]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 _)]
  exact Real.rpow_le_rpow h0 h1 hq

/-- General-`q` version of `abs_gaussianMean_shift_cube_sub_le_L1_of_range01`: the map
`u ↦ 𝔼 (u + ε)^q` is Lipschitz from `L¹` to `ℝ` on functions with values in `[0,1]`. -/
lemma abs_gaussianMean_rpow_shift_sub_le {n : ℕ} (u v : (Fin n → ℝ) → ℝ) {ε q : ℝ}
    (hu : Measurable u) (hv : Measurable v)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hv01 : ∀ x, 0 ≤ v x ∧ v x ≤ 1)
    (hε : 0 ≤ ε) (hq : 1 ≤ q) :
    |Gaussian.gaussianMean n (fun z => (u z + ε) ^ q) -
        Gaussian.gaussianMean n (fun z => (v z + ε) ^ q)|
      ≤ q * (1 + ε) ^ (q - 1) * ∫ x, ‖u x - v x‖ ∂(Gaussian.gaussianPi n) := by
  have hq0 : (0 : ℝ) ≤ q := le_trans zero_le_one hq
  have hIu := integrable_rpow_shift_of_range01 (n := n) (u := u) (ε := ε) (q := q) hu hu01 hε hq0
  have hIv := integrable_rpow_shift_of_range01 (n := n) (u := v) (ε := ε) (q := q) hv hv01 hε hq0
  have hIdiff : Integrable (fun z => (u z + ε) ^ q - (v z + ε) ^ q) (Gaussian.gaussianPi n) :=
    hIu.sub hIv
  have hnorm_meas : Measurable (fun z => ‖u z - v z‖) := (hu.sub hv).norm
  have hInorm : Integrable (fun z => ‖u z - v z‖) (Gaussian.gaussianPi n) := by
    refine Integrable.of_bound hnorm_meas.aestronglyMeasurable 1 ?_
    filter_upwards with z
    have hu0 := (hu01 z).1
    have hu1 := (hu01 z).2
    have hv0 := (hv01 z).1
    have hv1 := (hv01 z).2
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hsub :
      Gaussian.gaussianMean n (fun z => (u z + ε) ^ q) -
          Gaussian.gaussianMean n (fun z => (v z + ε) ^ q)
        = ∫ z, ((u z + ε) ^ q - (v z + ε) ^ q) ∂(Gaussian.gaussianPi n) :=
    (integral_sub hIu hIv).symm
  rw [hsub]
  refine le_trans (abs_integral_le_integral_abs) ?_
  have hptwise : ∀ z, |(u z + ε) ^ q - (v z + ε) ^ q| ≤
      q * (1 + ε) ^ (q - 1) * ‖u z - v z‖ := by
    intro z
    have hu0 : 0 ≤ u z + ε := by linarith [(hu01 z).1]
    have hv0 : 0 ≤ v z + ε := by linarith [(hv01 z).1]
    have hu1 : u z + ε ≤ 1 + ε := by linarith [(hu01 z).2]
    have hv1 : v z + ε ≤ 1 + ε := by linarith [(hv01 z).2]
    have h := abs_rpow_sub_rpow_le hu0 hv0 hu1 hv1 hq
    have habs : |u z + ε - (v z + ε)| = ‖u z - v z‖ := by
      rw [Real.norm_eq_abs]
      congr 1
      ring
    rwa [habs] at h
  have hIabs : Integrable (fun z => |(u z + ε) ^ q - (v z + ε) ^ q|) (Gaussian.gaussianPi n) :=
    hIdiff.abs
  have hIrhs : Integrable (fun z => q * (1 + ε) ^ (q - 1) * ‖u z - v z‖) (Gaussian.gaussianPi n) :=
    hInorm.const_mul _
  refine le_trans (integral_mono hIabs hIrhs hptwise) ?_
  rw [integral_const_mul]

/-- `ε ↦ 𝔼 (u + ε)^q` is continuous at `0⁺`, for `u` with values in `[0,1]` and `1 ≤ q`. -/
lemma tendsto_gaussianMean_rpow_shift_at_zero_of_range01 {n : ℕ} (u : (Fin n → ℝ) → ℝ) {q : ℝ}
    (hu : Measurable u) (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hq : 1 ≤ q) :
    Filter.Tendsto (fun ε => Gaussian.gaussianMean n (fun z => (u z + ε) ^ q))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Gaussian.gaussianMean n (fun z => (u z) ^ q))) := by
  have hq0 : (0 : ℝ) ≤ q := le_trans zero_le_one hq
  -- `|𝔼 (u+ε)^q − 𝔼 u^q| ≤ q (1+ε)^{q−1} ε`, and the right side tends to `0`.
  have hbound : ∀ ε : ℝ, 0 ≤ ε →
      |Gaussian.gaussianMean n (fun z => (u z + ε) ^ q) -
          Gaussian.gaussianMean n (fun z => (u z) ^ q)| ≤ q * (1 + ε) ^ (q - 1) * ε := by
    intro ε hε
    have hIu := integrable_rpow_shift_of_range01 (n := n) (u := u) (ε := ε) (q := q) hu hu01 hε hq0
    have hIu0 := integrable_rpow_shift_of_range01 (n := n) (u := u) (ε := (0 : ℝ)) (q := q)
      hu hu01 le_rfl hq0
    have hIu0' : Integrable (fun z => (u z) ^ q) (Gaussian.gaussianPi n) := by
      simpa using hIu0
    have hsub :
        Gaussian.gaussianMean n (fun z => (u z + ε) ^ q) - Gaussian.gaussianMean n (fun z => (u z) ^ q)
          = ∫ z, ((u z + ε) ^ q - (u z) ^ q) ∂(Gaussian.gaussianPi n) :=
      (integral_sub hIu hIu0').symm
    rw [hsub]
    refine le_trans (abs_integral_le_integral_abs) ?_
    have hptwise : ∀ z, |(u z + ε) ^ q - (u z) ^ q| ≤ q * (1 + ε) ^ (q - 1) * ε := by
      intro z
      have hu0 : 0 ≤ u z + ε := by linarith [(hu01 z).1]
      have hu1 : u z + ε ≤ 1 + ε := by linarith [(hu01 z).2]
      have hv1 : u z ≤ 1 + ε := by linarith [(hu01 z).2]
      have h := abs_rpow_sub_rpow_le hu0 (hu01 z).1 hu1 hv1 hq
      have habs : |u z + ε - u z| = ε := by
        rw [show u z + ε - u z = ε by ring, abs_of_nonneg hε]
      rwa [habs] at h
    have hIabs : Integrable (fun z => |(u z + ε) ^ q - (u z) ^ q|) (Gaussian.gaussianPi n) :=
      (hIu.sub hIu0').abs
    refine le_trans (integral_mono hIabs (integrable_const _) hptwise) ?_
    simp
  -- The right-hand side tends to `0` as `ε → 0⁺`.
  have hrhs : Filter.Tendsto (fun ε : ℝ => q * (1 + ε) ^ (q - 1) * ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hbase : Filter.Tendsto (fun ε : ℝ => 1 + ε) (nhds (0 : ℝ)) (nhds (1 : ℝ)) := by
      have hc : Continuous (fun ε : ℝ => 1 + ε) := continuous_const.add continuous_id
      simpa using hc.tendsto (0 : ℝ)
    have hpow : Filter.Tendsto (fun ε : ℝ => (1 + ε) ^ (q - 1)) (nhds (0 : ℝ))
        (nhds ((1 : ℝ) ^ (q - 1))) :=
      (Real.continuousAt_rpow_const (1 : ℝ) (q - 1) (Or.inl one_ne_zero)).tendsto.comp hbase
    have hmul : Filter.Tendsto (fun ε : ℝ => q * (1 + ε) ^ (q - 1) * ε) (nhds (0 : ℝ))
        (nhds (q * (1 : ℝ) ^ (q - 1) * 0)) :=
      (tendsto_const_nhds.mul hpow).mul Filter.tendsto_id
    have hmul0 : Filter.Tendsto (fun ε : ℝ => q * (1 + ε) ^ (q - 1) * ε) (nhds (0 : ℝ))
        (nhds 0) := by simpa using hmul
    exact hmul0.mono_left nhdsWithin_le_nhds
  have habs : Filter.Tendsto
      (fun ε => |Gaussian.gaussianMean n (fun z => (u z + ε) ^ q) -
        Gaussian.gaussianMean n (fun z => (u z) ^ q)|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs ?_ ?_
    · exact Filter.Eventually.of_forall fun ε => abs_nonneg _
    · refine Filter.mem_of_superset eventually_mem_nhdsWithin ?_
      intro ε hε
      exact hbound ε (le_of_lt hε)
  have hsub := (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
    hsub.const_add (Gaussian.gaussianMean n (fun z => (u z) ^ q))

/-- `σ ↦ 𝔼 (P_{T+σ} f + ε)^q` is continuous at `σ = 0⁺`, for `f` with values in `[0,1]`,
`0 ≤ T` and `1 ≤ q`.

This is the general-`q`, general-`T` version of
`Gaussian.tendsto_gaussianMean_shift_cube_ornsteinUhlenbeck_log_sqrt_two_at_zero_of_range01`.
The `L¹` input is `Gaussian.ornsteinUhlenbeck'_tendsto_L1_at_zero` together with the `L¹`
contractivity of the semigroup. -/
lemma tendsto_gaussianMean_rpow_ornsteinUhlenbeck_shift_at_zero_of_range01
    {n : ℕ} (f : (Fin n → ℝ) → ℝ) {T ε q : ℝ}
    (hf_meas : Measurable f) (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hT : 0 ≤ T) (hε : 0 ≤ ε) (hq : 1 ≤ q) :
    Filter.Tendsto
      (fun σ => Gaussian.gaussianMean n (fun z => (ornsteinUhlenbeck' n (T + σ) f z + ε) ^ q))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Gaussian.gaussianMean n (fun z => (ornsteinUhlenbeck' n T f z + ε) ^ q))) := by
  have hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M := by
    refine ⟨1, ?_⟩
    intro x
    have hx := hf_range x
    rw [abs_of_nonneg hx.1]
    linarith
  have hmeas : ∀ t : ℝ, Measurable (ornsteinUhlenbeck' n t f) := fun t =>
    (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) f hf_meas).measurable
  have hL1 := Gaussian.ornsteinUhlenbeck'_tendsto_L1_at_zero (f := f) hf_meas hf_bdd
  have hcontract :
      Filter.Tendsto
        (fun σ => ∫ x, ‖ornsteinUhlenbeck' n (T + σ) f x - ornsteinUhlenbeck' n T f x‖
            ∂(Gaussian.gaussianPi n))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hbound : ∀ σ : ℝ, 0 < σ →
        (∫ x, ‖ornsteinUhlenbeck' n (T + σ) f x - ornsteinUhlenbeck' n T f x‖
            ∂(Gaussian.gaussianPi n))
          ≤ ∫ x, ‖ornsteinUhlenbeck' n σ f x - f x‖ ∂(Gaussian.gaussianPi n) := by
      intro σ hσ
      rcases eq_or_lt_of_le hT with hT0 | hTpos
      · -- `T = 0`: the two sides are literally equal.
        subst hT0
        simp [Gaussian.RobustBorell.BorellTex.ornsteinUhlenbeck'_at_zero]
      · have hsg :
            ornsteinUhlenbeck' n (T + σ) f =
              ornsteinUhlenbeck' n T (ornsteinUhlenbeck' n σ f) :=
          (Gaussian.RobustBorell.BorellTex.ornsteinUhlenbeck'_semigroup_of_sq_lt_one
            (n := n) (t := T) (s := σ) hTpos hσ f hf_meas hf_bdd).symm
        rw [hsg]
        have hσ_bdd : ∃ M : ℝ, ∀ x, |ornsteinUhlenbeck' n σ f x| ≤ M := by
          refine ⟨1, ?_⟩
          intro x
          have hx := ornsteinUhlenbeck'_range_01 f hf_range σ x
          rw [abs_of_nonneg hx.1]
          linarith
        exact Gaussian.ornsteinUhlenbeck'_contraction_L1_of_pos
          (n := n) (f := ornsteinUhlenbeck' n σ f) (g := f)
          (hmeas σ) hf_meas hσ_bdd hf_bdd T hTpos
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL1 ?_ ?_
    · exact Filter.Eventually.of_forall fun σ =>
        integral_nonneg fun x => norm_nonneg _
    · refine Filter.mem_of_superset eventually_mem_nhdsWithin ?_
      intro σ hσ
      exact hbound σ hσ
  have hupper :
      Filter.Tendsto
        (fun σ => q * (1 + ε) ^ (q - 1) *
          ∫ x, ‖ornsteinUhlenbeck' n (T + σ) f x - ornsteinUhlenbeck' n T f x‖
            ∂(Gaussian.gaussianPi n))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (Filter.Tendsto.const_mul (q * (1 + ε) ^ (q - 1)) hcontract)
  have habs :
      Filter.Tendsto
        (fun σ =>
          |Gaussian.gaussianMean n (fun z => (ornsteinUhlenbeck' n (T + σ) f z + ε) ^ q) -
            Gaussian.gaussianMean n (fun z => (ornsteinUhlenbeck' n T f z + ε) ^ q)|)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · exact Filter.Eventually.of_forall fun σ => abs_nonneg _
    · refine Filter.Eventually.of_forall ?_
      intro σ
      exact abs_gaussianMean_rpow_shift_sub_le (n := n)
        (ornsteinUhlenbeck' n (T + σ) f) (ornsteinUhlenbeck' n T f)
        (hmeas (T + σ)) (hmeas T)
        (fun x => ornsteinUhlenbeck'_range_01 f hf_range (T + σ) x)
        (fun x => ornsteinUhlenbeck'_range_01 f hf_range T x) hε hq
  have hsub := (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
    hsub.const_add (Gaussian.gaussianMean n (fun z => (ornsteinUhlenbeck' n T f z + ε) ^ q))

/-! ## The primal estimate for `[0,1]`-valued, then bounded, measurable input -/

/-- The `ε`-regularised bound at an arbitrary time `T > 0`, for a merely **measurable**
`[0,1]`-valued input: apply the smooth statement to `P_σ f` and let `σ → 0⁺`. -/
theorem gaussianOUHypercontractiveNonnegEps_range01_general
    {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ)
    (hf_meas : Measurable f) (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hε : 0 < ε)
    (T : ℝ) (hT0 : 0 < T) :
    (Gaussian.gaussianMean n
        (fun z => (ornsteinUhlenbeck' n T f z + ε) ^ gaussianGrossQ T)) ^
        (1 / gaussianGrossQ T) ≤
      (Gaussian.gaussianMean n (fun z => (f z + ε) ^ (2 : ℝ))) ^ (1 / 2 : ℝ) := by
  have hq_pos : 0 < gaussianGrossQ T := lt_trans zero_lt_one (gaussianGrossQ_one_lt T)
  have hq_one : 1 ≤ gaussianGrossQ T := (gaussianGrossQ_one_lt T).le
  have hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M := by
    refine ⟨1, ?_⟩
    intro x
    have hx := hf_range x
    rw [abs_of_nonneg hx.1]
    linarith
  set lhsMoment : ℝ → ℝ := fun σ =>
    Gaussian.gaussianMean n
      (fun z => (ornsteinUhlenbeck' n (T + σ) f z + ε) ^ gaussianGrossQ T) with hlhsdef
  set rhsMoment : ℝ → ℝ := fun σ =>
    Gaussian.gaussianMean n
      (fun z => (ornsteinUhlenbeck' n (0 + σ) f z + ε) ^ (2 : ℝ)) with hrhsdef
  have hlhs :
      Filter.Tendsto lhsMoment (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Gaussian.gaussianMean n
          (fun z => (ornsteinUhlenbeck' n T f z + ε) ^ gaussianGrossQ T))) :=
    tendsto_gaussianMean_rpow_ornsteinUhlenbeck_shift_at_zero_of_range01
      (n := n) f hf_meas hf_range hT0.le hε.le hq_one
  have hrhs :
      Filter.Tendsto rhsMoment (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Gaussian.gaussianMean n (fun z => (f z + ε) ^ (2 : ℝ)))) := by
    have h := tendsto_gaussianMean_rpow_ornsteinUhlenbeck_shift_at_zero_of_range01
      (n := n) (f := f) (T := 0) (ε := ε) (q := 2) hf_meas hf_range le_rfl hε.le
      (by norm_num)
    simpa [hrhsdef, Gaussian.RobustBorell.BorellTex.ornsteinUhlenbeck'_at_zero] using h
  have hlhs_nonneg :
      0 ≤ Gaussian.gaussianMean n
        (fun z => (ornsteinUhlenbeck' n T f z + ε) ^ gaussianGrossQ T) :=
    integral_nonneg fun z => Real.rpow_nonneg
      (by linarith [(ornsteinUhlenbeck'_range_01 f hf_range T z).1, hε]) _
  have hrhs_nonneg :
      0 ≤ Gaussian.gaussianMean n (fun z => (f z + ε) ^ (2 : ℝ)) :=
    integral_nonneg fun z => Real.rpow_nonneg (by linarith [(hf_range z).1, hε]) _
  have hlhs_rpow :
      Filter.Tendsto (fun σ => lhsMoment σ ^ (1 / gaussianGrossQ T))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((Gaussian.gaussianMean n
          (fun z => (ornsteinUhlenbeck' n T f z + ε) ^ gaussianGrossQ T)) ^
            (1 / gaussianGrossQ T))) :=
    (Real.continuousAt_rpow_const _ _ (Or.inr (one_div_nonneg.2 hq_pos.le))).tendsto.comp hlhs
  have hrhs_rpow :
      Filter.Tendsto (fun σ => rhsMoment σ ^ (1 / 2 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((Gaussian.gaussianMean n (fun z => (f z + ε) ^ (2 : ℝ))) ^ (1 / 2 : ℝ))) :=
    (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))).tendsto.comp hrhs
  have hineq :
      ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0),
        lhsMoment σ ^ (1 / gaussianGrossQ T) ≤ rhsMoment σ ^ (1 / 2 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ_pos : 0 < σ := hσ
    have hsmooth : MooGaussianAεSmoothInput n (ornsteinUhlenbeck' n σ f) :=
      mooGaussianAεSmoothInput_of_ornsteinUhlenbeck_of_range01 hf_meas hf_range hσ_pos
    have hmain := gaussianOUHypercontractiveNonnegEps_smooth_general
      (n := n) (ornsteinUhlenbeck' n σ f) ε hsmooth hε T hT0.le
    have hsg :
        ornsteinUhlenbeck' n T (ornsteinUhlenbeck' n σ f) = ornsteinUhlenbeck' n (T + σ) f :=
      Gaussian.RobustBorell.BorellTex.ornsteinUhlenbeck'_semigroup_of_sq_lt_one
        (n := n) (t := T) (s := σ) hT0 hσ_pos f hf_meas hf_bdd
    rw [hsg] at hmain
    simpa [hlhsdef, hrhsdef] using hmain
  exact le_of_tendsto_of_tendsto hlhs_rpow hrhs_rpow hineq

/-- The bound at an arbitrary time `T > 0` for a `[0,1]`-valued measurable input,
after letting the regularisation `ε → 0⁺`. -/
theorem gaussianOUHypercontractive_range01_general
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (T : ℝ) (hT0 : 0 < T) :
    (Gaussian.gaussianMean n
        (fun z => (ornsteinUhlenbeck' n T f z) ^ gaussianGrossQ T)) ^ (1 / gaussianGrossQ T) ≤
      (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℝ))) ^ (1 / 2 : ℝ) := by
  have hq_pos : 0 < gaussianGrossQ T := lt_trans zero_lt_one (gaussianGrossQ_one_lt T)
  have hq_one : 1 ≤ gaussianGrossQ T := (gaussianGrossQ_one_lt T).le
  have hg_meas : Measurable (ornsteinUhlenbeck' n T f) :=
    (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-T)) f hf_meas).measurable
  have hg_range : ∀ x, 0 ≤ ornsteinUhlenbeck' n T f x ∧ ornsteinUhlenbeck' n T f x ≤ 1 :=
    fun x => ornsteinUhlenbeck'_range_01 f hf_range T x
  have hlhs :
      Filter.Tendsto
        (fun ε => Gaussian.gaussianMean n
          (fun z => (ornsteinUhlenbeck' n T f z + ε) ^ gaussianGrossQ T))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Gaussian.gaussianMean n
          (fun z => (ornsteinUhlenbeck' n T f z) ^ gaussianGrossQ T))) :=
    tendsto_gaussianMean_rpow_shift_at_zero_of_range01 (n := n)
      (ornsteinUhlenbeck' n T f) hg_meas hg_range hq_one
  have hrhs :
      Filter.Tendsto (fun ε => Gaussian.gaussianMean n (fun z => (f z + ε) ^ (2 : ℝ)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℝ)))) :=
    tendsto_gaussianMean_rpow_shift_at_zero_of_range01 (n := n) f hf_meas hf_range
      (by norm_num)
  have hlhs_rpow :
      Filter.Tendsto
        (fun ε => (Gaussian.gaussianMean n
          (fun z => (ornsteinUhlenbeck' n T f z + ε) ^ gaussianGrossQ T)) ^
            (1 / gaussianGrossQ T))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((Gaussian.gaussianMean n
          (fun z => (ornsteinUhlenbeck' n T f z) ^ gaussianGrossQ T)) ^
            (1 / gaussianGrossQ T))) :=
    (Real.continuousAt_rpow_const _ _ (Or.inr (one_div_nonneg.2 hq_pos.le))).tendsto.comp hlhs
  have hrhs_rpow :
      Filter.Tendsto
        (fun ε => (Gaussian.gaussianMean n (fun z => (f z + ε) ^ (2 : ℝ))) ^ (1 / 2 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℝ))) ^ (1 / 2 : ℝ))) :=
    (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))).tendsto.comp hrhs
  have hineq :
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
        (Gaussian.gaussianMean n
            (fun z => (ornsteinUhlenbeck' n T f z + ε) ^ gaussianGrossQ T)) ^
              (1 / gaussianGrossQ T)
          ≤ (Gaussian.gaussianMean n (fun z => (f z + ε) ^ (2 : ℝ))) ^ (1 / 2 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact gaussianOUHypercontractiveNonnegEps_range01_general
      (n := n) f ε hf_meas hf_range hε T hT0
  exact le_of_tendsto_of_tendsto hlhs_rpow hrhs_rpow hineq

/-- `𝔼 (c·u)^q = c^q · 𝔼 u^q` for `c ≥ 0` and `u ≥ 0`. -/
lemma gaussianMean_rpow_const_mul {n : ℕ} {c q : ℝ} (hc : 0 ≤ c)
    (u : (Fin n → ℝ) → ℝ) (hu : ∀ z, 0 ≤ u z) :
    Gaussian.gaussianMean n (fun z => (c * u z) ^ q)
      = c ^ q * Gaussian.gaussianMean n (fun z => (u z) ^ q) := by
  have hpt : ∀ z, (c * u z) ^ q = c ^ q * (u z) ^ q := fun z => Real.mul_rpow hc (hu z)
  simp only [hpt]
  exact integral_const_mul _ _

/-- `(u)^q` is integrable on `γⁿ` for `u` measurable with `0 ≤ u ≤ M`. -/
lemma integrable_rpow_of_bdd {n : ℕ} {u : (Fin n → ℝ) → ℝ} {M q : ℝ}
    (hu : Measurable u) (hu0 : ∀ x, 0 ≤ u x) (huM : ∀ x, u x ≤ M) (hq : 0 ≤ q) :
    Integrable (fun z => (u z) ^ q) (Gaussian.gaussianPi n) := by
  have hmeas : Measurable (fun z => (u z) ^ q) :=
    (Real.continuous_rpow_const hq).measurable.comp hu
  refine Integrable.of_bound hmeas.aestronglyMeasurable (M ^ q) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hu0 z) _)]
  exact Real.rpow_le_rpow (hu0 z) (huM z) hq

/-- The primal estimate at an arbitrary `T > 0`, for **bounded nonnegative** measurable
input, obtained from the `[0,1]` case by scaling. -/
theorem gaussianOUHypercontractive_nonneg_bdd_general
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hf_nonneg : ∀ z, 0 ≤ f z)
    {M : ℝ} (hM_pos : 0 < M) (hM : ∀ z, f z ≤ M)
    (T : ℝ) (hT0 : 0 < T) :
    (Gaussian.gaussianMean n
        (fun z => (ornsteinUhlenbeck' n T f z) ^ gaussianGrossQ T)) ^ (1 / gaussianGrossQ T) ≤
      (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℝ))) ^ (1 / 2 : ℝ) := by
  have hq_pos : 0 < gaussianGrossQ T := lt_trans zero_lt_one (gaussianGrossQ_one_lt T)
  set c : ℝ := M⁻¹ with hcdef
  have hc_pos : 0 < c := inv_pos.mpr hM_pos
  have hc_nonneg : 0 ≤ c := hc_pos.le
  set g : (Fin n → ℝ) → ℝ := fun z => c * f z with hgdef
  have hg_meas : Measurable g := measurable_const.mul hf_meas
  have hg_range : ∀ z, 0 ≤ g z ∧ g z ≤ 1 := by
    intro z
    have hgz : g z = M⁻¹ * f z := rfl
    refine ⟨by rw [hgz]; exact mul_nonneg (inv_pos.mpr hM_pos).le (hf_nonneg z), ?_⟩
    rw [hgz, inv_mul_eq_div, div_le_one hM_pos]
    exact hM z
  have hscaled := gaussianOUHypercontractive_range01_general (n := n) g hg_meas hg_range T hT0
  have hPnonneg : ∀ z, 0 ≤ ornsteinUhlenbeck' n T f z := fun z =>
    ornsteinUhlenbeck'_nonneg (n := n) (t := T) (f := f) (x := z) hf_nonneg
  have hPg : ornsteinUhlenbeck' n T g = fun z => c * ornsteinUhlenbeck' n T f z := by
    rw [hgdef]
    exact gaussianNoiseOp_const_mul (Real.exp (-T)) c f
  have hAnonneg :
      0 ≤ Gaussian.gaussianMean n (fun z => (ornsteinUhlenbeck' n T f z) ^ gaussianGrossQ T) :=
    integral_nonneg fun z => Real.rpow_nonneg (hPnonneg z) _
  have hBnonneg : 0 ≤ Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℝ)) :=
    integral_nonneg fun z => Real.rpow_nonneg (hf_nonneg z) _
  have hleft :
      (Gaussian.gaussianMean n (fun z => (ornsteinUhlenbeck' n T g z) ^ gaussianGrossQ T)) ^
          (1 / gaussianGrossQ T)
        = c * (Gaussian.gaussianMean n
            (fun z => (ornsteinUhlenbeck' n T f z) ^ gaussianGrossQ T)) ^
              (1 / gaussianGrossQ T) := by
    rw [hPg, gaussianMean_rpow_const_mul hc_nonneg _ hPnonneg,
      Real.mul_rpow (Real.rpow_nonneg hc_nonneg _) hAnonneg, ← Real.rpow_mul hc_nonneg]
    rw [mul_one_div, div_self hq_pos.ne', Real.rpow_one]
  have hright :
      (Gaussian.gaussianMean n (fun z => (g z) ^ (2 : ℝ))) ^ (1 / 2 : ℝ)
        = c * (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℝ))) ^ (1 / 2 : ℝ) := by
    rw [hgdef, gaussianMean_rpow_const_mul hc_nonneg _ hf_nonneg,
      Real.mul_rpow (Real.rpow_nonneg hc_nonneg _) hBnonneg, ← Real.rpow_mul hc_nonneg]
    norm_num
  rw [hleft, hright] at hscaled
  exact le_of_mul_le_mul_left hscaled hc_pos

/-- **The primal Gaussian hypercontractive estimate at an arbitrary time `T > 0`**, for
bounded measurable `f`:

`𝔼 |P_T f|^{q(T)} ≤ (𝔼 f²)^{q(T)/2}`,  `q(T) = 1 + e^{2T} ∈ (2, ∞)`.

At `T = log √2` (`q = 3`) this is
`Gaussian.mooGaussianOUHypercontractiveSqrtTwo_of_bdd_theorem`. -/
theorem gaussianOUHypercontractive_of_bdd_general
    {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f)
    {M : ℝ} (hM_pos : 0 < M) (hM : ∀ z, |f z| ≤ M)
    (T : ℝ) (hT0 : 0 < T) :
    Gaussian.gaussianMean n (fun z => |ornsteinUhlenbeck' n T f z| ^ gaussianGrossQ T)
      ≤ (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℝ))) ^ (gaussianGrossQ T / 2) := by
  have hq_pos : 0 < gaussianGrossQ T := lt_trans zero_lt_one (gaussianGrossQ_one_lt T)
  have hq_nonneg : 0 ≤ gaussianGrossQ T := hq_pos.le
  have habs_meas : Measurable (fun z => |f z|) := hf_meas.abs
  have habs_nonneg : ∀ z, 0 ≤ |f z| := fun z => abs_nonneg _
  -- The bounded-nonnegative statement applied to `|f|`.
  have habs_case := gaussianOUHypercontractive_nonneg_bdd_general (n := n) (fun z => |f z|)
    habs_meas habs_nonneg hM_pos hM T hT0
  -- `|P_T f| ≤ P_T |f|` pointwise, so the moments compare.
  have hPabs_nonneg : ∀ z, 0 ≤ ornsteinUhlenbeck' n T (fun y => |f y|) z := fun z =>
    ornsteinUhlenbeck'_nonneg (n := n) (t := T) (f := fun y => |f y|) (x := z) habs_nonneg
  have hPabs_le : ∀ z, ornsteinUhlenbeck' n T (fun y => |f y|) z ≤ M := by
    intro z
    have hz := Gaussian.abs_gaussianNoiseOp_le_of_abs_le
      (n := n) (ρ := Real.exp (-T)) (f := fun y => |f y|) (M := M)
      (fun x => by simpa [abs_abs] using hM x) z
    have : |ornsteinUhlenbeck' n T (fun y => |f y|) z| ≤ M := hz
    rwa [abs_of_nonneg (hPabs_nonneg z)] at this
  have hIright :
      Integrable
        (fun z => (ornsteinUhlenbeck' n T (fun y => |f y|) z) ^ gaussianGrossQ T)
        (Gaussian.gaussianPi n) :=
    integrable_rpow_of_bdd
      ((stronglyMeasurable_gaussianNoiseOp n (Real.exp (-T)) (fun y => |f y|)
        habs_meas).measurable) hPabs_nonneg hPabs_le hq_nonneg
  have hcompare :
      Gaussian.gaussianMean n (fun z => |ornsteinUhlenbeck' n T f z| ^ gaussianGrossQ T)
        ≤ Gaussian.gaussianMean n
            (fun z => (ornsteinUhlenbeck' n T (fun y => |f y|) z) ^ gaussianGrossQ T) := by
    refine integral_mono_of_nonneg ?_ hIright ?_
    · exact Filter.Eventually.of_forall fun z => Real.rpow_nonneg (abs_nonneg _) _
    · refine Filter.Eventually.of_forall ?_
      intro z
      have hle : |ornsteinUhlenbeck' n T f z| ≤ ornsteinUhlenbeck' n T (fun y => |f y|) z :=
        abs_gaussianNoiseOp_le_gaussianNoiseOp_abs (n := n) (ρ := Real.exp (-T)) f z
      exact Real.rpow_le_rpow (abs_nonneg _) hle hq_nonneg
  -- Undo the `1/q`-th root in `habs_case`.
  have hAnonneg :
      0 ≤ Gaussian.gaussianMean n
        (fun z => (ornsteinUhlenbeck' n T (fun y => |f y|) z) ^ gaussianGrossQ T) :=
    integral_nonneg fun z => Real.rpow_nonneg (hPabs_nonneg z) _
  have hBnonneg : 0 ≤ Gaussian.gaussianMean n (fun z => (|f z|) ^ (2 : ℝ)) :=
    integral_nonneg fun z => Real.rpow_nonneg (abs_nonneg _) _
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hAnonneg _) habs_case hq_nonneg
  rw [← Real.rpow_mul hAnonneg, one_div, inv_mul_cancel₀ hq_pos.ne', Real.rpow_one,
    ← Real.rpow_mul hBnonneg] at hpow
  have hsq : Gaussian.gaussianMean n (fun z => (|f z|) ^ (2 : ℝ))
      = Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℝ)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    show |f z| ^ (2 : ℝ) = (f z) ^ (2 : ℝ)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast, sq_abs]
  rw [hsq] at hpow
  refine hcompare.trans (hpow.trans (le_of_eq ?_))
  rw [show (1 : ℝ) / 2 * gaussianGrossQ T = gaussianGrossQ T / 2 by ring]

end

end Hypercontractivity
end Gaussian
