import UniqueGames.LongCodeMOO.Gaussian.FiniteHermiteApprox
import UniqueGames.LongCodeMOO.Gaussian.OUSemigroupReduction
import Gaussian.NoiseOp.L2Contraction

/-!
# Gaussian `L² → L³` hypercontractivity for finite Hermite sums

This file extends the bounded-input Ornstein–Uhlenbeck estimate `E|U_{1/√2} f|³ ≤ (E f²)^{3/2}` to
finite Hermite sums by bounded cutoffs, and derives from it the hypercontractive bound
`E|P|³ ≤ (2√2)^d (E P²)^{3/2}` for the degree-`d` finite-Hermite last-coordinate block `P`
(`mooGaussianFiniteHermiteL2Hypercontractive_of_concreteOU`), with no hypercontractivity
assumption on general functions.
-/

namespace UniqueGames
section

open MeasureTheory Gaussian
open scoped BigOperators

noncomputable section

lemma two_pow_rpow_threeHalves (d : ℕ) :
    ((2 : ℝ) ^ d) ^ (3 / 2 : ℝ) = (2 * Real.sqrt 2) ^ d := by
  induction d with
  | zero =>
      norm_num
  | succ d ih =>
      rw [pow_succ, Real.mul_rpow (by positivity) (by positivity), ih, pow_succ]
      have hsqrt : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
        calc
          (2 : ℝ) ^ (3 / 2 : ℝ)
              = (2 : ℝ) ^ ((1 : ℝ) + (1 / 2 : ℝ)) := by norm_num
          _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
          _ = 2 * Real.sqrt 2 := by
            rw [Real.rpow_one, Real.sqrt_eq_rpow]
      rw [hsqrt]

/-- `E|U_{1/√2} g|³ ≤ (E g²)^{3/2}` for every finite Hermite sum `g`, obtained from the bounded case
by passing to the limit along the cutoffs `mooCutoff m g`. -/
theorem mooGaussianOUHypercontractiveSqrtTwo_mooFiniteHermiteSum
    {n : ℕ} {ι : Type*} [Fintype ι]
    (s : Finset ι) (α : ι → Fin n → ℕ) (c : ι → ℝ) :
    Gaussian.gaussianMean n
      (fun z =>
        |gaussianNoiseOp n (1 / Real.sqrt 2)
          (mooFiniteHermiteSum (n := n) s α c) z| ^ (3 : ℕ))
      ≤
    (Gaussian.gaussianMean n
      (fun z => (mooFiniteHermiteSum (n := n) s α c z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  let μ := Gaussian.gaussianPi n
  let g := mooFiniteHermiteSum (n := n) s α c
  let gm : ℕ → (Fin n → ℝ) → ℝ := fun m => mooCutoff (m : ℝ) g
  let Pm : ℕ → (Fin n → ℝ) → ℝ := fun m =>
    gaussianNoiseOp n (1 / Real.sqrt 2) (gm m)
  let rhs : ℝ :=
    (Gaussian.gaussianMean n (fun z => (g z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ)
  let rhsm : ℕ → ℝ := fun m =>
    (Gaussian.gaussianMean n (fun z => (gm m z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ)
  have hgm_meas : ∀ m, Measurable (gm m) := by
    intro m
    exact measurable_mooCutoff (measurable_mooFiniteHermiteSum (n := n) s α c)
  have hgm_bdd : ∀ m, ∃ M : ℝ, ∀ z, |gm m z| ≤ M := by
    intro m
    refine ⟨m, ?_⟩
    intro z
    exact abs_mooCutoff_le (M := (m : ℝ)) (f := g) (by positivity) z
  have hPm_meas : ∀ m, Measurable (Pm m) := by
    intro m
    simpa [Pm] using (stronglyMeasurable_gaussianNoiseOp n (1 / Real.sqrt 2 : ℝ) (gm m) (hgm_meas m)).measurable
  have hPm_cube_int : ∀ m, Integrable (fun z => |Pm m z| ^ (3 : ℕ)) μ := by
    intro m
    rcases hgm_bdd m with ⟨M, hM⟩
    refine MeasureTheory.Integrable.of_bound (((hPm_meas m).norm.pow_const 3).aestronglyMeasurable) (M ^ (3 : ℕ)) ?_
    filter_upwards with z
    have hnonneg : 0 ≤ |Pm m z| ^ (3 : ℕ) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hbound :=
      Gaussian.abs_gaussianNoiseOp_le_of_abs_le (n := n) (ρ := (1 / Real.sqrt 2 : ℝ))
        (f := gm m) (M := M) hM z
    have hpow' : |Pm m z| ^ (3 : ℕ) ≤ M ^ (3 : ℕ) := by
      exact pow_le_pow_left₀ (abs_nonneg _) hbound 3
    simpa [Pm] using hpow'
  have h_rhsm :
      ∀ m,
        Gaussian.gaussianMean n (fun z => |Pm m z| ^ (3 : ℕ)) ≤ rhsm m := by
    intro m
    simpa [Pm, gm, rhsm, g]
      using mooGaussianOUHypercontractiveSqrtTwo_of_bdd_exists_theorem
        (n := n) (f := gm m) (hgm_meas m) (hgm_bdd m)
  have h_rhsm_tend :
      Filter.Tendsto rhsm Filter.atTop (nhds rhs) := by
    have hsq :=
      tendsto_gaussianMean_sq_mooCutoff_mooFiniteHermiteSum (n := n) s α c
    have hcont :
        ContinuousAt (fun x : ℝ => x ^ (3 / 2 : ℝ))
          (Gaussian.gaussianMean n (fun z => (g z) ^ (2 : ℕ))) := by
      have hq_nonneg : 0 ≤ (3 / 2 : ℝ) := by positivity
      exact Real.continuousAt_rpow_const
        (Gaussian.gaussianMean n (fun z => (g z) ^ (2 : ℕ))) (3 / 2 : ℝ)
        (Or.inr hq_nonneg)
    change Filter.Tendsto
      ((fun x : ℝ => x ^ (3 / 2 : ℝ)) ∘
        fun m => Gaussian.gaussianMean n (fun z => (gm m z) ^ (2 : ℕ)))
      Filter.atTop (nhds rhs)
    simpa [rhs, gm, g] using hcont.tendsto.comp hsq
  have hPm_pt :
      ∀ x, Filter.Tendsto (fun m => Pm m x) Filter.atTop
        (nhds (gaussianNoiseOp n (1 / Real.sqrt 2) g x)) := by
    intro x
    simpa [Pm] using
      tendsto_gaussianNoiseOp_mooCutoff_mooFiniteHermiteSum
        (n := n) (ρ := (1 / Real.sqrt 2 : ℝ)) s α c x
  have hF_meas :
      ∀ m, Measurable (fun z => ENNReal.ofReal (|Pm m z| ^ (3 : ℕ))) := by
    intro m
    exact ENNReal.measurable_ofReal.comp ((hPm_meas m).norm.pow_const 3)
  have hFatou :
      ∫⁻ z, ENNReal.ofReal (|gaussianNoiseOp n (1 / Real.sqrt 2) g z| ^ (3 : ℕ)) ∂μ
        ≤ Filter.liminf (fun m => ∫⁻ z, ENNReal.ofReal (|Pm m z| ^ (3 : ℕ)) ∂μ) Filter.atTop := by
    have hpt :
        ∀ᵐ z ∂μ,
          Filter.Tendsto (fun m => ENNReal.ofReal (|Pm m z| ^ (3 : ℕ))) Filter.atTop
            (nhds (ENNReal.ofReal (|gaussianNoiseOp n (1 / Real.sqrt 2) g z| ^ (3 : ℕ)))) := by
      refine Filter.Eventually.of_forall ?_
      intro z
      have hz' :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hPm_pt z).norm.pow 3)
      change
        Filter.Tendsto (ENNReal.ofReal ∘ fun m => |Pm m z| ^ (3 : ℕ)) Filter.atTop
          (nhds (ENNReal.ofReal (|gaussianNoiseOp n (1 / Real.sqrt 2) g z| ^ (3 : ℕ))))
      exact hz'
    have hEq :
        (fun z => Filter.liminf (fun m => ENNReal.ofReal (|Pm m z| ^ (3 : ℕ))) Filter.atTop)
          =ᵐ[μ]
        fun z => ENNReal.ofReal (|gaussianNoiseOp n (1 / Real.sqrt 2) g z| ^ (3 : ℕ)) := by
      filter_upwards [hpt] with z hz
      exact hz.liminf_eq
    calc
      ∫⁻ z, ENNReal.ofReal (|gaussianNoiseOp n (1 / Real.sqrt 2) g z| ^ (3 : ℕ)) ∂μ
          = ∫⁻ z, Filter.liminf (fun m => ENNReal.ofReal (|Pm m z| ^ (3 : ℕ))) Filter.atTop ∂μ := by
              exact lintegral_congr_ae hEq.symm
      _ ≤ Filter.liminf (fun m => ∫⁻ z, ENNReal.ofReal (|Pm m z| ^ (3 : ℕ)) ∂μ) Filter.atTop := by
            exact MeasureTheory.lintegral_liminf_le (fun m => hF_meas m)
  have hSeqBound :
      ∀ m,
        ∫⁻ z, ENNReal.ofReal (|Pm m z| ^ (3 : ℕ)) ∂μ ≤ ENNReal.ofReal (rhsm m) := by
    intro m
    have hnonneg : 0 ≤ᵐ[μ] fun z => |Pm m z| ^ (3 : ℕ) := Filter.Eventually.of_forall (fun _ => by positivity)
    have hlin_eq :
        ∫⁻ z, ENNReal.ofReal (|Pm m z| ^ (3 : ℕ)) ∂μ
          = ENNReal.ofReal (Gaussian.gaussianMean n (fun z => |Pm m z| ^ (3 : ℕ))) := by
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hPm_cube_int m) hnonneg]
    rw [hlin_eq]
    exact ENNReal.ofReal_le_ofReal (h_rhsm m)
  have hliminf_bound :
      Filter.liminf (fun m => ∫⁻ z, ENNReal.ofReal (|Pm m z| ^ (3 : ℕ)) ∂μ) Filter.atTop
        ≤ ENNReal.ofReal rhs := by
    have hmono :
        Filter.liminf (fun m => ∫⁻ z, ENNReal.ofReal (|Pm m z| ^ (3 : ℕ)) ∂μ) Filter.atTop
          ≤
        Filter.liminf (fun m => ENNReal.ofReal (rhsm m)) Filter.atTop := by
      exact Filter.liminf_le_liminf (Filter.Eventually.of_forall hSeqBound)
    have hrhs_enn :
        Filter.Tendsto (fun m => ENNReal.ofReal (rhsm m)) Filter.atTop (nhds (ENNReal.ofReal rhs)) := by
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_rhsm_tend
    simpa [hrhs_enn.liminf_eq] using hmono
  have hFinalL :
      ∫⁻ z, ENNReal.ofReal (|gaussianNoiseOp n (1 / Real.sqrt 2) g z| ^ (3 : ℕ)) ∂μ ≤ ENNReal.ofReal rhs :=
    le_trans hFatou hliminf_bound
  have hP_int :
      Integrable (fun z => |gaussianNoiseOp n (1 / Real.sqrt 2) g z| ^ (3 : ℕ)) μ := by
    refine ⟨(((stronglyMeasurable_gaussianNoiseOp n (1 / Real.sqrt 2 : ℝ) g
      (measurable_mooFiniteHermiteSum (n := n) s α c)).measurable.norm.pow_const 3)).aestronglyMeasurable, ?_⟩
    have hlt :
        (∫⁻ z, ENNReal.ofReal (|gaussianNoiseOp n (1 / Real.sqrt 2) g z| ^ (3 : ℕ)) ∂μ) <
          (⊤ : ENNReal) := by
      exact lt_of_le_of_lt hFinalL (by simp [rhs])
    rw [MeasureTheory.hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun z => by positivity))]
    exact hlt
  have hnonneg :
      0 ≤ᵐ[μ] fun z => |gaussianNoiseOp n (1 / Real.sqrt 2) g z| ^ (3 : ℕ) :=
    Filter.Eventually.of_forall (fun _ => by positivity)
  have hlin_eq :
      ∫⁻ z, ENNReal.ofReal (|gaussianNoiseOp n (1 / Real.sqrt 2) g z| ^ (3 : ℕ)) ∂μ
        =
      ENNReal.ofReal
        (Gaussian.gaussianMean n (fun z => |gaussianNoiseOp n (1 / Real.sqrt 2) g z| ^ (3 : ℕ))) := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hP_int hnonneg]
  have hrhs_nonneg : 0 ≤ rhs := by
    exact Real.rpow_nonneg (integral_nonneg (fun z => by positivity)) _
  rw [hlin_eq] at hFinalL
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nonneg).1 hFinalL

/-- The finite-Hermite last-coordinate block satisfies `E|P|³ ≤ (2√2)^d (E P²)^{3/2}`, i.e.
`MooUniformQaryGaussianLastCoordFiniteHermiteL2Hypercontractive q` holds. -/
theorem mooGaussianFiniteHermiteL2Hypercontractive_of_concreteOU
    {q : ℕ} [NeZero q] :
    MooUniformQaryGaussianLastCoordFiniteHermiteL2Hypercontractive q := by
  intro R _ d i h
  let n := longCodeCanonicalGaussianDim (q := q) (R := R) d
  let s := longCodeCanonicalGaussianLastCoordBlockSupport (q := q) (R := R) d i
  let α := longCodeCanonicalGaussianLastCoordBlockMultiIndex (q := q) (R := R) d
  let c := longCodeCanonicalGaussianLastCoordBlockCoeff (q := q) (R := R) d h
  have hdeg :
      ∀ v ∈ s, multiDegree (n := n) (α v) ≤ d := by
    intro v hv
    exact longCodeCanonicalGaussianLastCoordBlock_degreeBound
      (q := q) (R := R) d i v hv
  have hinj : Set.InjOn α (↑s : Set _) := by
    exact longCodeCanonicalGaussianLastCoordBlock_multiIndex_injOn
      (q := q) (R := R) d i
  let c' : _ := fun j =>
    (Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α j) * c j
  have hmain :=
    mooGaussianOUHypercontractiveSqrtTwo_mooFiniteHermiteSum (n := n) s α c'
  have hleft :
      Gaussian.gaussianMean n
        (fun z =>
          |gaussianNoiseOp n (1 / Real.sqrt 2)
            (mooFiniteHermiteSum (n := n) s α c') z| ^ (3 : ℕ))
      =
      Gaussian.gaussianMean n
        (fun z => |mooFiniteHermiteSum (n := n) s α c z| ^ (3 : ℕ)) := by
    congr 1
    funext z
    rw [← noiseOp_eq_gaussianNoiseOp (n := n) (ρ := (1 / Real.sqrt 2 : ℝ))
      (f := mooFiniteHermiteSum (n := n) s α c')]
    rw [noiseOp_mooFiniteHermiteSum (n := n) (ι := _) (ρ := (1 / Real.sqrt 2 : ℝ))
      ⟨by positivity, by
        have hsqrt2_ge_one : (1 : ℝ) ≤ Real.sqrt 2 := by
          exact (Real.one_le_sqrt).2 (by norm_num)
        have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
        have hsqrt2_ne : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt hsqrt2_pos
        field_simp [hsqrt2_ne]
        exact hsqrt2_ge_one⟩
      s α c' z]
    simp [c']
  rw [hleft] at hmain
  have hsq_c' :
      Gaussian.gaussianMean n (fun z => (mooFiniteHermiteSum (n := n) s α c' z) ^ (2 : ℕ))
        =
      Finset.sum s (fun i => (c' i) ^ (2 : ℕ)) := by
    rw [gaussianMean_sq_mooFiniteHermiteSum (n := n) s α c' hinj]
  rw [hsq_c'] at hmain
  have hsq_bound :
      Finset.sum s (fun i => (c' i) ^ (2 : ℕ))
        ≤
      (2 : ℝ) ^ d * Gaussian.gaussianMean n (fun z => (mooFiniteHermiteSum (n := n) s α c z) ^ (2 : ℕ)) := by
    rw [gaussianMean_sq_mooFiniteHermiteSum (n := n) s α c hinj]
    simpa [c'] using sum_sq_rescale_sqrtTwo_le (n := n) d s α c hdeg
  have hsq_nonneg :
      0 ≤ Finset.sum s (fun i => (c' i) ^ (2 : ℕ)) := by
    exact Finset.sum_nonneg fun i hi => by positivity
  have hmean_nonneg :
      0 ≤ Gaussian.gaussianMean n (fun z => (mooFiniteHermiteSum (n := n) s α c z) ^ (2 : ℕ)) := by
    exact MeasureTheory.integral_nonneg fun z => by positivity
  calc
    Gaussian.gaussianMean n
      (fun z =>
        |longCodeCanonicalGaussianLastCoordFiniteHermiteSum (q := q) (R := R) d i h z| ^ (3 : ℕ))
      =
    Gaussian.gaussianMean n
      (fun z => |mooFiniteHermiteSum (n := n) s α c z| ^ (3 : ℕ)) := by
        rw [longCodeCanonicalGaussianLastCoordFiniteHermiteSum_eq_mooFiniteHermiteSum
          (q := q) (R := R) d i h]
    _ ≤
      (2 * Real.sqrt 2) ^ d *
        (Gaussian.gaussianMean n (fun z => (mooFiniteHermiteSum (n := n) s α c z) ^ (2 : ℕ)))
          ^ (3 / 2 : ℝ) := by
      calc
        Gaussian.gaussianMean n
            (fun z => |mooFiniteHermiteSum (n := n) s α c z| ^ (3 : ℕ))
            ≤ (Finset.sum s (fun i => (c' i) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := hmain
        _ ≤
            ((2 : ℝ) ^ d *
              Gaussian.gaussianMean n (fun z => (mooFiniteHermiteSum (n := n) s α c z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
          exact Real.rpow_le_rpow hsq_nonneg hsq_bound (by positivity)
        _ =
            (2 * Real.sqrt 2) ^ d *
              (Gaussian.gaussianMean n (fun z => (mooFiniteHermiteSum (n := n) s α c z) ^ (2 : ℕ)))
                ^ (3 / 2 : ℝ) := by
          rw [Real.mul_rpow (by positivity) hmean_nonneg]
          rw [two_pow_rpow_threeHalves]
    _ =
      (2 * Real.sqrt 2) ^ d *
        (Gaussian.gaussianMean n
          (fun z =>
            (longCodeCanonicalGaussianLastCoordFiniteHermiteSum (q := q) (R := R) d i h z) ^ (2 : ℕ)))
          ^ (3 / 2 : ℝ) := by
        rw [longCodeCanonicalGaussianLastCoordFiniteHermiteSum_eq_mooFiniteHermiteSum
          (q := q) (R := R) d i h]

/-- `MooUniformQaryGaussianLastCoordFiniteHermiteHypercontractive q` holds: the cubic moment of the
last-coordinate block is at most `(8√q)^d` times the `3/2`-power of its block mass. -/
theorem mooUniformQaryGaussianLastCoordFiniteHermiteHypercontractive_of_concreteOU
    {q : ℕ} [NeZero q] :
    MooUniformQaryGaussianLastCoordFiniteHermiteHypercontractive q := by
  exact
    mooUniformQaryGaussianLastCoordFiniteHermiteHypercontractive_of_L2
      (q := q) (mooGaussianFiniteHermiteL2Hypercontractive_of_concreteOU (q := q))
