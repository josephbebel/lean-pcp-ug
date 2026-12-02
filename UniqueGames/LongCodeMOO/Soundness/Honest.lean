import UniqueGames.LongCodeMOO.Boundary
import UniqueGames.LongCodeMOO.Coordinates.Concrete.CanonicalStabilityExact
import UniqueGames.LongCodeMOO.Zeta.Explicit
import UniqueGames.LongCodeMOO.Invariance.Mean
import UniqueGames.LongCodeMOO.Coordinates.LowDegreeWeightedTail

/-!
# Smoothed-clipping witnesses for the MOO long-code test

This file proves the smoothed invariance / clipping estimate
`SmoothedInvarianceClipWitnessQary q ρ`, the hypothesis used by the local soundness argument for the
`q`-ary long-code test, from either of
two inputs, each combined with the `C^3` bound `MooExplicitZetaC3Bound` on the explicit family of
smooth test functions `mooExplicitZetaWitness`:

* the fixed-`ρ` exact canonical upgrade `MooUniformQaryExactCanonicalUpgrade q ρ`
  (`smoothedInvarianceClipWitnessQary_of_exactCanonicalUpgrade_of_explicitZeta_of_two_le`);
* the bounded-degree invariance bound of Mossel–O'Donnell–Oleszkiewicz (MOO) in the form
  `MooUniformQaryThirdDerivInvariancePaperBound q ρ`
  (`smoothedInvarianceClipWitnessQary_of_paperBound_of_explicitZeta`). Here one takes
  `γ = 1 - ρ`, so that the low-degree mass in the invariance bound is weighted by `ρ`, and bounds
  the high-degree Fourier tail separately.

The first part of the file fixes the auxiliary accuracies `η₀`, `η'`, the smoothing scale `lam`,
the degree `d` and the influence threshold `τ` used in these proofs.
-/

namespace UniqueGames
section

open Filter
open scoped BigOperators

noncomputable section

lemma exists_degree_for_pow_bound
    {ρ η : ℝ}
    (hρ : 0 ≤ ρ) (hρlt : ρ < 1) (hη : 0 < η) :
    ∃ d : ℕ, ρ ^ d ≤ η := by
  have ht :
      Tendsto (fun n : ℕ => ρ ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρlt
  have hsmall : ∀ᶠ n : ℕ in atTop, ρ ^ n < η :=
    ht (Iio_mem_nhds hη)
  rcases Filter.eventually_atTop.1 hsmall with ⟨N, hN⟩
  exact ⟨N, le_of_lt (hN N le_rfl)⟩

/-- The accuracy `η₀ = min η 1`, the target accuracy capped at `1`. -/
def mooSoundnessEta0 (η : ℝ) : ℝ :=
  min η 1

lemma mooSoundnessEta0_pos {η : ℝ} (hη : 0 < η) :
    0 < mooSoundnessEta0 η := by
  unfold mooSoundnessEta0
  apply lt_min hη
  norm_num

lemma mooSoundnessEta0_le {η : ℝ} :
    mooSoundnessEta0 η ≤ η := by
  unfold mooSoundnessEta0
  exact min_le_left _ _

lemma mooSoundnessEta0_le_one {η : ℝ} :
    mooSoundnessEta0 η ≤ 1 := by
  unfold mooSoundnessEta0
  exact min_le_right _ _

/-- The accuracy `η' = min η₀ η₀²`, used for the squared-distance bound before taking a square
root. -/
def mooSoundnessEtaPrime (η0 : ℝ) : ℝ :=
  min η0 (η0 ^ 2)

lemma mooSoundnessEtaPrime_pos {η0 : ℝ} (hη0 : 0 < η0) :
    0 < mooSoundnessEtaPrime η0 := by
  unfold mooSoundnessEtaPrime
  apply lt_min hη0
  positivity

lemma mooSoundnessEtaPrime_le {η0 : ℝ} :
    mooSoundnessEtaPrime η0 ≤ η0 := by
  unfold mooSoundnessEtaPrime
  exact min_le_left _ _

lemma mooSoundnessEtaPrime_le_sq {η0 : ℝ} :
    mooSoundnessEtaPrime η0 ≤ η0 ^ 2 := by
  unfold mooSoundnessEtaPrime
  exact min_le_right _ _

/-- The smoothing scale `lam = sqrt (η' / 16)`. -/
def mooSoundnessBaseLam (η' : ℝ) : ℝ :=
  Real.sqrt (η' / 16)

lemma mooSoundnessBaseLam_pos {η' : ℝ} (hη' : 0 < η') :
    0 < mooSoundnessBaseLam η' := by
  unfold mooSoundnessBaseLam
  positivity

lemma mooSoundnessBaseLam_quarter {η' : ℝ}
    (hη'_le_one : η' ≤ 1) :
    mooSoundnessBaseLam η' ≤ (1 : ℝ) / 4 := by
  unfold mooSoundnessBaseLam
  have hdiv :
      η' / 16 ≤ (1 : ℝ) / 16 := by
    exact div_le_div_of_nonneg_right hη'_le_one (by positivity)
  have hsq :
      Real.sqrt (η' / 16) ≤ Real.sqrt ((1 : ℝ) / 16) := by
    exact Real.sqrt_le_sqrt hdiv
  have hsixteen :
      Real.sqrt ((1 : ℝ) / 16) = (1 : ℝ) / 4 := by
    norm_num
  calc
    Real.sqrt (η' / 16) ≤ Real.sqrt ((1 : ℝ) / 16) := hsq
    _ = (1 : ℝ) / 4 := hsixteen

lemma mooSoundnessBaseLam_sq {η' : ℝ} (hη' : 0 ≤ η') :
    2 * (mooSoundnessBaseLam η') ^ 2 + 2 * (mooSoundnessBaseLam η') ^ 2 =
      η' / 4 := by
  unfold mooSoundnessBaseLam
  have hnonneg : 0 ≤ η' / 16 := by positivity
  rw [Real.sq_sqrt hnonneg]
  ring

/-- The smoothing scale `min (sqrt (η' / 16)) (sqrt 3 / (2q))`; the second term makes
`lam / sqrt 3 < 1 / q` (`mooSoundnessQLinkedLam_gap`). -/
def mooSoundnessQLinkedLam (q : ℕ) (η' : ℝ) : ℝ :=
  min (mooSoundnessBaseLam η') (Real.sqrt 3 / (2 * (q : ℝ)))

lemma mooSoundnessQLinkedLam_pos (q : ℕ) [NeZero q] {η' : ℝ} (hη' : 0 < η') :
    0 < mooSoundnessQLinkedLam q η' := by
  unfold mooSoundnessQLinkedLam
  apply lt_min
  · exact mooSoundnessBaseLam_pos hη'
  · have hq_pos : 0 < (q : ℝ) := by
      exact_mod_cast Nat.pos_of_neZero q
    positivity

lemma mooSoundnessQLinkedLam_quarter (q : ℕ) {η' : ℝ}
    (hη'_le_one : η' ≤ 1) :
    mooSoundnessQLinkedLam q η' ≤ (1 : ℝ) / 4 := by
  unfold mooSoundnessQLinkedLam
  exact le_trans (min_le_left _ _) (mooSoundnessBaseLam_quarter hη'_le_one)

lemma mooSoundnessQLinkedLam_gap (q : ℕ) [NeZero q] (η' : ℝ) :
    mooSoundnessQLinkedLam q η' / Real.sqrt 3 < 1 / (q : ℝ) := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := by positivity
  have hqlam1 :
      mooSoundnessQLinkedLam q η' ≤ Real.sqrt 3 / (2 * (q : ℝ)) := by
    unfold mooSoundnessQLinkedLam
    exact min_le_right _ _
  have hhalf :
      mooSoundnessQLinkedLam q η' / Real.sqrt 3 ≤ 1 / (2 * (q : ℝ)) := by
    calc
      mooSoundnessQLinkedLam q η' / Real.sqrt 3
        ≤ (Real.sqrt 3 / (2 * (q : ℝ))) / Real.sqrt 3 := by
            exact div_le_div_of_nonneg_right hqlam1 (le_of_lt hsqrt3_pos)
      _ = 1 / (2 * (q : ℝ)) := by
            field_simp [show (Real.sqrt 3) ≠ 0 by positivity]
  have hq_pos : 0 < (q : ℝ) := by
    exact_mod_cast Nat.pos_of_neZero q
  have hhalf_lt :
      (1 : ℝ) / (2 * (q : ℝ)) < 1 / (q : ℝ) := by
    have hinv_pos : 0 < 1 / (q : ℝ) := by positivity
    calc
      (1 : ℝ) / (2 * (q : ℝ)) = ((1 : ℝ) / 2) * (1 / (q : ℝ)) := by
          field_simp [hq_pos.ne']
      _ < 1 * (1 / (q : ℝ)) := by
          nlinarith
      _ = 1 / (q : ℝ) := by ring
  exact lt_of_le_of_lt hhalf hhalf_lt

lemma mooSoundnessQLinkedLam_sq_le (q : ℕ) [NeZero q] {η' : ℝ} (hη' : 0 ≤ η') :
    2 * (mooSoundnessQLinkedLam q η') ^ 2 +
        2 * (mooSoundnessQLinkedLam q η') ^ 2 ≤
      η' / 4 := by
  have hlam_le : mooSoundnessQLinkedLam q η' ≤ mooSoundnessBaseLam η' := by
    unfold mooSoundnessQLinkedLam
    exact min_le_left _ _
  have hlam_nonneg : 0 ≤ mooSoundnessQLinkedLam q η' := by
    unfold mooSoundnessQLinkedLam
    have hq_pos : 0 < (q : ℝ) := by
      exact_mod_cast Nat.pos_of_neZero q
    apply le_min
    · unfold mooSoundnessBaseLam
      positivity
    · positivity
  have hbase_nonneg : 0 ≤ mooSoundnessBaseLam η' := by
    unfold mooSoundnessBaseLam
    positivity
  have hsq :
      (mooSoundnessQLinkedLam q η') ^ 2 ≤ η' / 16 := by
    have hsq' :
        (mooSoundnessQLinkedLam q η') ^ 2 ≤ (mooSoundnessBaseLam η') ^ 2 := by
      nlinarith
    have hroot :
        (mooSoundnessBaseLam η') ^ 2 = η' / 16 := by
      unfold mooSoundnessBaseLam
      simpa [pow_two] using Real.sq_sqrt (show 0 ≤ η' / 16 by positivity)
    exact hsq'.trans_eq hroot
  nlinarith

lemma exists_mooSoundnessDegreeBounds
    {ρ γ η : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hγ : 0 < γ)
    (hη : 0 < η) :
    ∃ d : ℕ, ρ ^ (d + 1) ≤ η ∧ Real.exp (-γ * d) ≤ η / 2 := by
  have hηhalf : 0 < η / 2 := by positivity
  rcases exists_degree_for_pow_bound (hρ := le_of_lt hρ.1) (hρlt := hρ.2) (hη := hη) with
    ⟨dρ, hdρ⟩
  have hexp_lt : Real.exp (-γ) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  rcases exists_degree_for_pow_bound
      (hρ := by positivity) (hρlt := hexp_lt) (hη := hηhalf) with
    ⟨de, hde⟩
  let d : ℕ := dρ + de
  have hd_tail :
      ρ ^ (d + 1) ≤ η := by
    have hρle1 : ρ ≤ 1 := le_of_lt hρ.2
    have hdρ_nonneg : 0 ≤ ρ ^ dρ := by
      exact pow_nonneg (le_of_lt hρ.1) _
    calc
      ρ ^ (d + 1)
        = ρ ^ dρ * ρ ^ (de + 1) := by
            dsimp [d]
            rw [pow_add]
            ring_nf
      _ ≤ ρ ^ dρ * 1 := by
            exact mul_le_mul_of_nonneg_left
              (by simpa only using (pow_le_one₀ (n := de + 1) (le_of_lt hρ.1) hρle1))
              hdρ_nonneg
      _ = ρ ^ dρ := by ring
      _ ≤ η := hdρ
  have hd_exp :
      Real.exp (-γ * d) ≤ η / 2 := by
    calc
      Real.exp (-γ * d)
        = Real.exp ((d : ℝ) * (-γ)) := by
            congr 1
            ring
      _ = (Real.exp (-γ)) ^ d := by
            rw [Real.exp_nat_mul]
      _ = (Real.exp (-γ)) ^ dρ * (Real.exp (-γ)) ^ de := by
            dsimp [d]
            rw [pow_add]
      _ ≤ 1 * (Real.exp (-γ)) ^ de := by
            have hde_nonneg : 0 ≤ (Real.exp (-γ)) ^ de := by positivity
            exact mul_le_mul_of_nonneg_right
              (by simpa only using (pow_le_one₀ (n := dρ) (by positivity) (le_of_lt hexp_lt)))
              hde_nonneg
      _ = (Real.exp (-γ)) ^ de := by ring
      _ ≤ η / 2 := hde
  exact ⟨d, hd_tail, hd_exp⟩

/-- The factor `(M / lam) · (1/3) · d · (8 sqrt q)^d` multiplying `τ^(1/2)` in the test-function
error `mooUniformQaryPaperTestError q d τ (M / lam)`
(`mooUniformQaryPaperTestError_eq_mooSoundnessTauScale`). -/
def mooSoundnessTauScale
    (q : ℕ) [NeZero q] (d : ℕ) (M lam : ℝ) : ℝ :=
  (M / lam) * (((1 : ℝ) / 3) * d * (8 * Real.sqrt q) ^ d)

lemma mooUniformQaryPaperTestError_eq_mooSoundnessTauScale
    (q : ℕ) [NeZero q] (d : ℕ) (τ M lam : ℝ) :
    mooUniformQaryPaperTestError q d τ (M / lam) =
      mooSoundnessTauScale q d M lam * τ ^ (1 / 2 : ℝ) := by
  unfold mooUniformQaryPaperTestError mooUniformQaryPaperScalarError mooSoundnessTauScale
  ring

lemma exists_mooSoundnessTauBounds
    (q : ℕ) [NeZero q] (d : ℕ) {η M lam : ℝ}
    (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      mooSoundnessTauScale q d M lam * τ ^ (1 / 2 : ℝ) ≤ η / 4 ∧
      mooUniformQaryPaperTestError q d τ (M / lam) ≤ η / 4 := by
  let Craw : ℝ := mooSoundnessTauScale q d M lam
  let Cτ : ℝ := max 1 Craw
  have hCτ0 : 0 < Cτ := by
    dsimp [Cτ]
    positivity
  rcases exists_small_tau_of_rpow (a := (1 / 2 : ℝ)) (C := Cτ) (η := η / 4)
      (by norm_num) hCτ0 (by positivity) with
    ⟨τ, hτ0, hτ1, hτbound⟩
  have hraw :
      mooSoundnessTauScale q d M lam * τ ^ (1 / 2 : ℝ) ≤ η / 4 := by
    calc
      mooSoundnessTauScale q d M lam * τ ^ (1 / 2 : ℝ)
        = Craw * τ ^ (1 / 2 : ℝ) := by rfl
      _ ≤ Cτ * τ ^ (1 / 2 : ℝ) := by
            have hCraw : Craw ≤ Cτ := le_max_right _ _
            gcongr
      _ ≤ η / 4 := hτbound
  refine ⟨τ, hτ0, hτ1, hraw, ?_⟩
  calc
    mooUniformQaryPaperTestError q d τ (M / lam)
      = mooSoundnessTauScale q d M lam * τ ^ (1 / 2 : ℝ) := by
          exact mooUniformQaryPaperTestError_eq_mooSoundnessTauScale q d τ M lam
    _ ≤ η / 4 := hraw

/-- Choose `τ ∈ (0, 1/2)` so that both the scalar error `mooUniformQaryPaperScalarError` and one
explicit test-function error are small. -/
lemma exists_mooSoundnessTauBoundsWithScalar
    (q : ℕ) [NeZero q] (d : ℕ) {η M lam : ℝ}
    (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      mooUniformQaryPaperScalarError q d τ ≤ η / 4 ∧
      mooUniformQaryPaperTestError q d τ (M / lam) ≤ η / 4 := by
  let Cscalar : ℝ := ((1 : ℝ) / 3) * d * (8 * Real.sqrt q) ^ d
  let Ctest : ℝ := mooSoundnessTauScale q d M lam
  let Cτ : ℝ := max 1 (max Cscalar Ctest)
  have hCτ0 : 0 < Cτ := by
    dsimp [Cτ]
    positivity
  rcases exists_small_tau_of_rpow (a := (1 / 2 : ℝ)) (C := Cτ) (η := η / 4)
      (by norm_num) hCτ0 (by positivity) with
    ⟨τ, hτ0, hτ1, hτbound⟩
  have hτpow_nonneg : 0 ≤ τ ^ (1 / 2 : ℝ) := by
    exact Real.rpow_nonneg (le_of_lt hτ0) _
  have hscalar :
      mooUniformQaryPaperScalarError q d τ ≤ η / 4 := by
    calc
      mooUniformQaryPaperScalarError q d τ
        = Cscalar * τ ^ (1 / 2 : ℝ) := by
            unfold mooUniformQaryPaperScalarError Cscalar
            ring
      _ ≤ Cτ * τ ^ (1 / 2 : ℝ) := by
            exact mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _))
              hτpow_nonneg
      _ ≤ η / 4 := hτbound
  have htest :
      mooUniformQaryPaperTestError q d τ (M / lam) ≤ η / 4 := by
    calc
      mooUniformQaryPaperTestError q d τ (M / lam)
        = Ctest * τ ^ (1 / 2 : ℝ) := by
            dsimp [Ctest]
            exact mooUniformQaryPaperTestError_eq_mooSoundnessTauScale q d τ M lam
      _ ≤ Cτ * τ ^ (1 / 2 : ℝ) := by
            exact mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _))
              hτpow_nonneg
      _ ≤ η / 4 := hτbound
  exact ⟨τ, hτ0, hτ1, hscalar, htest⟩

lemma le_of_abs_sub_chain_two_errors
    {F G D H η e : ℝ}
    (hHD : |H - D| ≤ e)
    (hDG : |D - G| ≤ η / 4)
    (hGF : |G - F| ≤ e)
    (hH : H ≤ η / 2)
    (he : e + e ≤ η / 4) :
    F ≤ η := by
  have hD_le : D ≤ H + e := le_add_of_abs_sub_le hHD
  have hG_le : G ≤ D + η / 4 := le_add_of_abs_sub_le hDG
  have hF_le : F ≤ G + e := le_add_of_abs_sub_le hGF
  calc
    F ≤ G + e := hF_le
    _ ≤ (D + η / 4) + e := by linarith
    _ ≤ ((H + e) + η / 4) + e := by linarith
    _ ≤ ((η / 2 + e) + η / 4) + e := by linarith
    _ ≤ η := by linarith

lemma gaussianMean_zetaApprox_abs_sub_le
    (W : MooGaussianWitness) {ζ : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C)
    (hζmeas : Measurable ζ)
    (hζapprox : ∀ t : ℝ, |(Gaussian.distToUnitInterval t) ^ 2 - ζ t| ≤ C) :
    |gaussianMean W.n (fun z => (Gaussian.distToUnitInterval (W.s z)) ^ 2) -
        gaussianMean W.n (fun z => ζ (W.s z))| ≤ C := by
  let F : (Fin W.n → ℝ) → ℝ := fun z => (Gaussian.distToUnitInterval (W.s z)) ^ 2
  let G : (Fin W.n → ℝ) → ℝ := fun z => ζ (W.s z)
  let γn : MeasureTheory.Measure (Fin W.n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin W.n => ProbabilityTheory.gaussianReal 0 1)
  have hF_meas : Measurable F := by
    have hdist : Measurable (fun z : Fin W.n → ℝ => Gaussian.distToUnitInterval (W.s z)) :=
      _root_.Gaussian.distToUnitInterval_lipschitz.continuous.measurable.comp W.measurable
    change Measurable (fun z : Fin W.n → ℝ => Gaussian.distToUnitInterval (W.s z) ^ 2)
    exact hdist.pow_const 2
  have hG_meas : Measurable G := by
    dsimp [G]
    exact hζmeas.comp W.measurable
  have hF_int : MeasureTheory.Integrable F γn := by
    dsimp [F, γn]
    change MeasureTheory.Integrable
      (fun z : Fin W.n → ℝ => (Gaussian.distToUnitInterval (W.s z)) ^ (2 : ℕ)) γn
    have hfun :
        (fun z : Fin W.n → ℝ => (Gaussian.distToUnitInterval (W.s z)) ^ (2 : ℕ)) =
          fun z : Fin W.n → ℝ => (W.s z - Gaussian.clampFunction W.s z) ^ (2 : ℕ) := by
      funext z
      rw [Gaussian.distToUnitInterval_eq_abs_sub_clamp]
      simp [Gaussian.clampFunction, sq_abs]
    rw [hfun]
    exact W.integrableClampDiffSq
  have hdiff_int :
      MeasureTheory.Integrable (fun z => F z - G z) γn := by
    refine MeasureTheory.Integrable.of_bound ((hF_meas.sub hG_meas).aestronglyMeasurable)
      C ?_
    filter_upwards with z
    simpa [F, G] using hζapprox (W.s z)
  have hG_int : MeasureTheory.Integrable G γn := by
    refine (hF_int.sub hdiff_int).congr ?_
    filter_upwards with z
    dsimp [F, G]
    ring
  have hsub :
      gaussianMean W.n F - gaussianMean W.n G = ∫ z, (F z - G z) ∂γn := by
    simp [gaussianMean, γn, MeasureTheory.integral_sub hF_int hG_int]
  rw [show
    gaussianMean W.n (fun z => (Gaussian.distToUnitInterval (W.s z)) ^ 2) -
        gaussianMean W.n (fun z => ζ (W.s z)) =
      gaussianMean W.n F - gaussianMean W.n G by rfl]
  rw [hsub]
  refine Gaussian.abs_integral_le_of_bound (μ := γn) hC ?_
  intro z
  simpa [F, G] using hζapprox (W.s z)

lemma MooGaussianWitness.integrableDistToUnitIntervalSq
    (W : MooGaussianWitness) :
    MeasureTheory.Integrable
      (fun x => (Gaussian.distToUnitInterval (W.s x)) ^ 2)
      (MeasureTheory.Measure.pi (fun _ : Fin W.n => ProbabilityTheory.gaussianReal 0 1)) := by
  exact integrable_distToUnitInterval_sq_of_integrable_clampDiffSq W.integrableClampDiffSq

lemma gaussianMean_distToUnitInterval_le_sqrt_sq
    (W : MooGaussianWitness) :
    gaussianMean W.n (fun x => Gaussian.distToUnitInterval (W.s x))
      ≤ Real.sqrt (gaussianMean W.n (fun x => (Gaussian.distToUnitInterval (W.s x)) ^ 2)) := by
  exact gaussianMean_distToUnitInterval_le_sqrt_sq_of_integrable_clampDiffSq
    W.measurable W.integrableClampDiffSq

/-- The Gaussian witness `W` reproduces the expectation of every explicit test function
`mooExplicitZetaWitness lam` (`lam > 0`) on the smoothed degree-`≤ d` part of `h`, up to the error
`mooUniformQaryPaperTestError q d τ M`, where `M` bounds the test function's third derivative. -/
def IsMooUniformQaryPrimitiveWitnessForExplicitZeta
    (q : ℕ) [NeZero q]
    {R : ℕ} [NeZero R]
    (γ : ℝ) (d : ℕ) (τ : ℝ)
    (h : LongCodeRealFunc q R)
    (W : MooGaussianWitness) : Prop :=
  ∀ lam : ℝ, 0 < lam →
    ∀ M : ℝ,
      MooUniformThirdDerivBound (mooExplicitZetaWitness lam) M →
      |Probability.avg (fun x : LongCodePoint q R =>
          mooExplicitZetaWitness lam
            (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) -
          gaussianMean W.n (fun z => mooExplicitZetaWitness lam (W.s z))|
        ≤ mooUniformQaryPaperTestError q d τ M

/-- For every `0 < γ < 1`, degree `d` and `0 < τ < 1/2`, every `[0, 1]`-valued `h` with mean `1/q`
and degree-`≤ d` influences at most `τ` has a Gaussian witness that satisfies the explicit test
function comparison `IsMooUniformQaryPrimitiveWitnessForExplicitZeta` and is canonical at `ρ`
(`IsMooUniformQaryCanonicalWitnessAt`: its mean equals that of the smoothed low-degree part, and
its noise stability at `ρ` equals the `ρ`-weighted low-degree Fourier mass of `h`). This is a
strong universal hypothesis on `q` and `ρ`. -/
def MooUniformQaryExplicitZetaCanonicalWitnessFamily
    (q : ℕ) [NeZero q] (ρ : ℝ) : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∃ W : MooGaussianWitness,
        IsMooUniformQaryPrimitiveWitnessForExplicitZeta q γ d τ h W ∧
        IsMooUniformQaryCanonicalWitnessAt q ρ γ d h W

/-- The smoothed-clipping estimate `SmoothedInvarianceClipWitnessQary q ρ` follows from the
explicit-test canonical witness family `MooUniformQaryExplicitZetaCanonicalWitnessFamily q ρ` and
the `C^3` bound `MooExplicitZetaC3Bound`. -/
theorem smoothedInvarianceClipWitnessQary_of_explicitZetaCanonicalWitnessFamily_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (_hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hcanon : MooUniformQaryExplicitZetaCanonicalWitnessFamily q ρ)
    (hζc3 : MooExplicitZetaC3Bound) :
    SmoothedInvarianceClipWitnessQary q ρ := by
  rcases
      mooZetaSmoothApproximationC3Family_of_explicitZeta
        (mooExplicitZetaSmoothApproximation_of_c3Bound hζc3) with
    ⟨B, hB0, hζmeas, hζapprox, hζc3fam⟩
  intro η hη
  let η' : ℝ := mooSoundnessEtaPrime η
  have hη'0 : 0 < η' := mooSoundnessEtaPrime_pos hη
  let γ : ℝ := (1 : ℝ) / 2
  have hγ0 : 0 < γ := by norm_num [γ]
  have hγ1 : γ < 1 := by norm_num [γ]
  rcases exists_mooSoundnessDegreeBounds (ρ := ρ) (γ := γ) (η := η') hρ hγ0 hη'0 with
    ⟨d, hd_tail, hd_exp⟩
  let lam : ℝ := mooSoundnessBaseLam η'
  have hlam0 : 0 < lam := mooSoundnessBaseLam_pos hη'0
  have hlam_sq :
      2 * lam ^ 2 + 2 * lam ^ 2 = η' / 4 :=
    mooSoundnessBaseLam_sq (le_of_lt hη'0)
  rcases exists_mooSoundnessTauBounds (q := q) d (η := η') (M := B) (lam := lam) hη'0 with
    ⟨τ, hτ0, hτ1, _, hτpaper⟩
  refine ⟨τ, d, hτ0, ?_⟩
  intro R _ h hh0 hh1 hmean hinf
  rcases hcanon γ d τ hγ0 hγ1 hτ0 hτ1 (R := R) h hh0 hh1 hmean hinf with
    ⟨W, hζW, hcan⟩
  let F : (Fin W.n → ℝ) → ℝ := fun z => (Gaussian.distToUnitInterval (W.s z)) ^ 2
  let G : (Fin W.n → ℝ) → ℝ := fun z => mooExplicitZetaWitness lam (W.s z)
  let H : LongCodePoint q R → ℝ := fun x =>
    (Gaussian.distToUnitInterval
      (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) ^ 2
  let D : LongCodePoint q R → ℝ := fun x =>
    mooExplicitZetaWitness lam
      (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)
  have hdecomp :
      longCodeInner (q := q) (R := R) h (longCodeNoise (q := q) (R := R) ρ h)
        =
      longCodeLowDegreeWeightedFourierMass (q := q) (R := R) ρ d h +
        longCodeHighDegreeWeightedFourierMass (q := q) (R := R) ρ d h := by
    exact
      longCodeInner_eq_lowDegreeWeightedFourierMass_add_highDegreeWeightedFourierMass_of_nonneg
        (q := q) (R := R) ρ d h
  have hhigh_nonneg :
      0 ≤ longCodeHighDegreeWeightedFourierMass (q := q) (R := R) ρ d h := by
    exact longCodeHighDegreeWeightedFourierMass_nonneg (q := q) (R := R) ρ d h (le_of_lt hρ.1)
  have hhigh_le :
      longCodeHighDegreeWeightedFourierMass (q := q) (R := R) ρ d h ≤ η' := by
    have htail :=
      longCodeHighDegreeWeightedFourierMass_le_pow_mul_variance
        (q := q) (R := R) ρ d h (le_of_lt hρ.1) (le_of_lt hρ.2)
    have hvar : longCodeVariance h ≤ 1 :=
      longCodeVariance_le_one_of_unitInterval (q := q) (R := R) hh0 hh1
    have hpow_nonneg : 0 ≤ ρ ^ (d + 1) := by
      exact pow_nonneg (le_of_lt hρ.1) _
    calc
      longCodeHighDegreeWeightedFourierMass (q := q) (R := R) ρ d h
        ≤ ρ ^ (d + 1) * longCodeVariance h := htail
      _ ≤ ρ ^ (d + 1) * 1 := by
            gcongr
      _ ≤ η' := by
            simpa using hd_tail
  have hzeta_inv :
      |Probability.avg D - gaussianMean W.n G| ≤ η' / 4 := by
    have hbase := hζW lam hlam0 (B / lam) (hζc3fam lam hlam0)
    calc
      |Probability.avg D - gaussianMean W.n G|
        ≤ mooUniformQaryPaperTestError q d τ (B / lam) := hbase
      _ ≤ η' / 4 := hτpaper
  have hdisc_approx :
      |Probability.avg H - Probability.avg D| ≤ 2 * lam ^ 2 := by
    refine abs_avg_sub_le_of_pointwise_abs_sub_le H D ?_
    intro x
    simpa [H, D, abs_sub_comm] using
      hζapprox lam hlam0
        (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)
  have hgauss_approx :
      |gaussianMean W.n F - gaussianMean W.n G| ≤ 2 * lam ^ 2 := by
    simpa [F, G] using
      gaussianMean_zetaApprox_abs_sub_le W (by positivity) (hζmeas lam)
        (fun t => hζapprox lam hlam0 t)
  have hdisc_tail :
      Probability.avg H ≤ η' / 2 := by
    calc
      Probability.avg H
        ≤ Real.exp (-γ * d) := by
            simpa [H] using
              avg_distToUnitInterval_sq_smoothedLowDegreePart_le_noteExp
                (q := q) (R := R) γ d (le_of_lt hγ0) (le_of_lt hγ1) hh0 hh1
      _ ≤ η' / 2 := hd_exp
  have hsq_le :
      gaussianMean W.n F ≤ η' := by
    refine le_of_abs_sub_chain_two_errors
      (F := gaussianMean W.n F) (G := gaussianMean W.n G)
      (D := Probability.avg D) (H := Probability.avg H) (η := η') (e := 2 * lam ^ 2)
      hdisc_approx hzeta_inv ?_ hdisc_tail ?_
    · simpa [abs_sub_comm] using hgauss_approx
    · exact le_of_eq hlam_sq
  have hdist_le :
      gaussianMean W.n (fun x => Gaussian.distToUnitInterval (W.s x)) ≤ η := by
    have hsq_le' :
        gaussianMean W.n (fun x => (Gaussian.distToUnitInterval (W.s x)) ^ 2) ≤ η ^ 2 := by
      have hsq_leF :
          gaussianMean W.n (fun x => (Gaussian.distToUnitInterval (W.s x)) ^ 2) ≤ η' := by
        simpa [F] using hsq_le
      exact le_trans hsq_leF mooSoundnessEtaPrime_le_sq
    exact gaussianMean_distToUnitInterval_le_of_sq_le_sq hη
      W.measurable W.integrableClampDiffSq hsq_le'
  refine ⟨W.n, W.s, W.measurable, W.integrableClampDiff, W.integrableClampDiffSq, ?_, ?_, ?_, ?_⟩
  · calc
      |longCodeInner (q := q) (R := R) h
          (longCodeNoise (q := q) (R := R) ρ h) -
          Gaussian.gaussianNoiseStability W.n ρ W.s|
        = |longCodeHighDegreeWeightedFourierMass (q := q) (R := R) ρ d h| := by
            rw [hdecomp, hcan.2]
            ring_nf
      _ = longCodeHighDegreeWeightedFourierMass (q := q) (R := R) ρ d h := by
            simp [abs_of_nonneg hhigh_nonneg]
      _ ≤ η' := hhigh_le
      _ ≤ η := mooSoundnessEtaPrime_le
  · exact hdist_le
  · have hsq_leF :
        gaussianMean W.n (fun x => (Gaussian.distToUnitInterval (W.s x)) ^ 2) ≤ η' := by
      simpa [F] using hsq_le
    exact le_trans hsq_leF mooSoundnessEtaPrime_le
  · have hmean_eq : gaussianMean W.n W.s = 1 / q := by
      rw [hcan.1, longCodeMean_smoothedLowDegreePart_eq_mean (q := q) (R := R) γ d h, hmean]
    rw [hmean_eq]
    have : (0 : ℝ) ≤ η := le_of_lt hη
    simpa using this

/-- The smoothed-clipping estimate `SmoothedInvarianceClipWitnessQary q ρ` follows from the exact
canonical upgrade `MooUniformQaryExactCanonicalUpgrade q ρ` and the `C^3` bound
`MooExplicitZetaC3Bound`, by restricting the upgrade to the explicit test functions. -/
theorem smoothedInvarianceClipWitnessQary_of_exactCanonicalUpgrade_of_explicitZeta_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hexact : MooUniformQaryExactCanonicalUpgrade q ρ)
    (hζc3 : MooExplicitZetaC3Bound) :
    SmoothedInvarianceClipWitnessQary q ρ := by
  refine
    smoothedInvarianceClipWitnessQary_of_explicitZetaCanonicalWitnessFamily_of_two_le
      (q := q) ρ hq hρ ?_ hζc3
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf
  rcases hexact γ d τ hγ0 hγ1 hτ0 hτ1 (R := R) h hh0 hh1 hmean hinf with
    ⟨W, hW, hcan⟩
  refine ⟨W, ?_, hcan⟩
  intro lam hlam M hM
  exact hW (mooExplicitZetaWitness lam) M hM

/-- The smoothed-clipping estimate `SmoothedInvarianceClipWitnessQary q ρ` follows from the MOO
bounded-degree invariance bound `MooUniformQaryThirdDerivInvariancePaperBound q ρ` and the `C^3`
bound `MooExplicitZetaC3Bound`.

The invariance bound compares Gaussian stability with the low-degree mass at weight `1 - γ`; with
`γ = 1 - ρ` this weight is `ρ`. The smoothed-clipping estimate concerns the full noise form
`longCodeInner h (longCodeNoise ρ h)`, so the proof bounds the high-degree Fourier tail
separately. -/
theorem smoothedInvarianceClipWitnessQary_of_paperBound_of_explicitZeta
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hpaper : MooUniformQaryThirdDerivInvariancePaperBound q ρ)
    (hζc3 : MooExplicitZetaC3Bound) :
    SmoothedInvarianceClipWitnessQary q ρ := by
  rcases
      mooZetaSmoothApproximationC3Family_of_explicitZeta
        (mooExplicitZetaSmoothApproximation_of_c3Bound hζc3) with
    ⟨B, hB0, hζmeas, hζapprox, hζc3fam⟩
  intro η hη
  let η0 : ℝ := mooSoundnessEta0 η
  have hη0_pos : 0 < η0 := mooSoundnessEta0_pos hη
  have hη0_le_η : η0 ≤ η := mooSoundnessEta0_le
  let η' : ℝ := mooSoundnessEtaPrime η0
  have hη'0 : 0 < η' := mooSoundnessEtaPrime_pos hη0_pos
  have hη'_le_η0 : η' ≤ η0 := mooSoundnessEtaPrime_le
  have hη'_le_η0_sq : η' ≤ η0 ^ 2 := mooSoundnessEtaPrime_le_sq
  let γ : ℝ := 1 - ρ
  have hγ0 : 0 < γ := by
    dsimp [γ]
    linarith
  have hγ1 : γ < 1 := by
    dsimp [γ]
    linarith
  have hη'quarter0 : 0 < η' / 4 := by positivity
  rcases exists_mooSoundnessDegreeBounds (ρ := ρ) (γ := γ) (η := η' / 4)
      hρ hγ0 hη'quarter0 with
    ⟨d, hd_tail, hd_exp_quarter⟩
  have hd_exp : Real.exp (-γ * d) ≤ η' / 2 := by
    calc
      Real.exp (-γ * d) ≤ (η' / 4) / 2 := hd_exp_quarter
      _ ≤ η' / 2 := by nlinarith [le_of_lt hη'0]
  let lam : ℝ := mooSoundnessBaseLam η'
  have hlam0 : 0 < lam := mooSoundnessBaseLam_pos hη'0
  have hlam_sq :
      2 * lam ^ 2 + 2 * lam ^ 2 = η' / 4 :=
    mooSoundnessBaseLam_sq (le_of_lt hη'0)
  rcases exists_mooSoundnessTauBoundsWithScalar
      (q := q) d (η := η') (M := B) (lam := lam) hη'0 with
    ⟨τ, hτ0, hτ1, hτscalar, hτzeta⟩
  refine ⟨τ, d, hτ0, ?_⟩
  intro R _ h hh0 hh1 hmean hinf
  rcases hpaper γ d τ hγ0 hγ1 hτ0 hτ1 (R := R) h hh0 hh1 hmean hinf with
    ⟨n, s, hs_meas, hs_diff_int, hs_diff_sq_int, hmean_paper, hstab_paper, htest_paper⟩
  let W : MooGaussianWitness :=
    { n := n
      s := s
      measurable := hs_meas
      integrableClampDiff := hs_diff_int
      integrableClampDiffSq := hs_diff_sq_int }
  let LDρ : ℝ := longCodeLowDegreeWeightedFourierMass (q := q) (R := R) ρ d h
  let HD : ℝ := longCodeHighDegreeWeightedFourierMass (q := q) (R := R) ρ d h
  let F : (Fin W.n → ℝ) → ℝ := fun z => (Gaussian.distToUnitInterval (W.s z)) ^ 2
  let G : (Fin W.n → ℝ) → ℝ := fun z => mooExplicitZetaWitness lam (W.s z)
  let H : LongCodePoint q R → ℝ := fun x =>
    (Gaussian.distToUnitInterval
      (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) ^ 2
  let D : LongCodePoint q R → ℝ := fun x =>
    mooExplicitZetaWitness lam
      (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)
  have hdecomp :
      longCodeInner (q := q) (R := R) h
          (longCodeNoise (q := q) (R := R) ρ h)
        =
      LDρ + HD := by
    dsimp [LDρ, HD]
    exact
      longCodeInner_eq_lowDegreeWeightedFourierMass_add_highDegreeWeightedFourierMass_of_nonneg
        (q := q) (R := R) ρ d h
  have hhigh_nonneg : 0 ≤ HD := by
    dsimp [HD]
    exact longCodeHighDegreeWeightedFourierMass_nonneg (q := q) (R := R) ρ d h
      (le_of_lt hρ.1)
  have hhigh_le : HD ≤ η' / 4 := by
    have htail :=
      longCodeHighDegreeWeightedFourierMass_le_pow_mul_variance
        (q := q) (R := R) ρ d h (le_of_lt hρ.1) (le_of_lt hρ.2)
    have hvar : longCodeVariance h ≤ 1 :=
      longCodeVariance_le_one_of_unitInterval (q := q) (R := R) hh0 hh1
    have hpow_nonneg : 0 ≤ ρ ^ (d + 1) := by
      exact pow_nonneg (le_of_lt hρ.1) _
    calc
      HD ≤ ρ ^ (d + 1) * longCodeVariance h := by
        dsimp [HD]
        exact htail
      _ ≤ ρ ^ (d + 1) * 1 := by
            exact mul_le_mul_of_nonneg_left hvar hpow_nonneg
      _ = ρ ^ (d + 1) := by ring
      _ ≤ η' / 4 := hd_tail
  have hhigh_abs : |HD| ≤ η' / 4 := by
    rw [abs_of_nonneg hhigh_nonneg]
    exact hhigh_le
  have hweight : 1 - γ = ρ := by
    dsimp [γ]
    ring
  have hstab_paper_ρ :
      |LDρ - Gaussian.gaussianNoiseStability W.n ρ W.s| ≤ η' / 4 := by
    have hbase := hstab_paper
    rw [hweight] at hbase
    calc
      |LDρ - Gaussian.gaussianNoiseStability W.n ρ W.s|
        ≤ mooUniformQaryPaperScalarError q d τ := by
            simpa [LDρ, W, mooUniformQaryPaperScalarError] using hbase
      _ ≤ η' / 4 := hτscalar
  have hzeta_inv :
      |Probability.avg D - gaussianMean W.n G| ≤ η' / 4 := by
    have hbase := htest_paper (mooExplicitZetaWitness lam) (B / lam) (hζc3fam lam hlam0)
    calc
      |Probability.avg D - gaussianMean W.n G|
        ≤ mooUniformQaryPaperTestError q d τ (B / lam) := by
            dsimp [D, G, W, mooUniformQaryPaperTestError, mooUniformQaryPaperScalarError]
            convert hbase using 1
            ring
      _ ≤ η' / 4 := hτzeta
  have hdisc_approx :
      |Probability.avg H - Probability.avg D| ≤ 2 * lam ^ 2 := by
    refine abs_avg_sub_le_of_pointwise_abs_sub_le H D ?_
    intro x
    simpa [H, D, abs_sub_comm] using
      hζapprox lam hlam0
        (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)
  have hgauss_approx :
      |gaussianMean W.n F - gaussianMean W.n G| ≤ 2 * lam ^ 2 := by
    simpa [F, G] using
      gaussianMean_zetaApprox_abs_sub_le W (by positivity) (hζmeas lam)
        (fun t => hζapprox lam hlam0 t)
  have hdisc_tail :
      Probability.avg H ≤ η' / 2 := by
    calc
      Probability.avg H
        ≤ Real.exp (-γ * d) := by
            simpa [H] using
              avg_distToUnitInterval_sq_smoothedLowDegreePart_le_noteExp
                (q := q) (R := R) γ d (le_of_lt hγ0) (le_of_lt hγ1) hh0 hh1
      _ ≤ η' / 2 := hd_exp
  have hsq_le :
      gaussianMean W.n F ≤ η' := by
    refine le_of_abs_sub_chain_two_errors
      (F := gaussianMean W.n F) (G := gaussianMean W.n G)
      (D := Probability.avg D) (H := Probability.avg H) (η := η') (e := 2 * lam ^ 2)
      hdisc_approx hzeta_inv ?_ hdisc_tail ?_
    · simpa [abs_sub_comm] using hgauss_approx
    · exact le_of_eq hlam_sq
  have hdist_le :
      gaussianMean W.n (fun x => Gaussian.distToUnitInterval (W.s x)) ≤ η := by
    have hsq_le' :
        gaussianMean W.n (fun x => (Gaussian.distToUnitInterval (W.s x)) ^ 2) ≤ η0 ^ 2 := by
      have hsq_leF :
          gaussianMean W.n (fun x => (Gaussian.distToUnitInterval (W.s x)) ^ 2) ≤ η' := by
        simpa [F] using hsq_le
      exact le_trans hsq_leF hη'_le_η0_sq
    exact le_trans
      (gaussianMean_distToUnitInterval_le_of_sq_le_sq hη0_pos
        W.measurable W.integrableClampDiffSq hsq_le')
      hη0_le_η
  refine ⟨W.n, W.s, W.measurable, W.integrableClampDiff, W.integrableClampDiffSq, ?_, ?_, ?_, ?_⟩
  · calc
      |longCodeInner (q := q) (R := R) h
          (longCodeNoise (q := q) (R := R) ρ h) -
          Gaussian.gaussianNoiseStability W.n ρ W.s|
        = |(LDρ - Gaussian.gaussianNoiseStability W.n ρ W.s) + HD| := by
            rw [hdecomp]
            ring_nf
      _ ≤ |LDρ - Gaussian.gaussianNoiseStability W.n ρ W.s| + |HD| := abs_add_le _ _
      _ ≤ η' / 4 + η' / 4 := add_le_add hstab_paper_ρ hhigh_abs
      _ = η' / 2 := by ring
      _ ≤ η' := half_le_self (le_of_lt hη'0)
      _ ≤ η0 := hη'_le_η0
      _ ≤ η := hη0_le_η
  · exact hdist_le
  · have hsq_leF :
        gaussianMean W.n (fun x => (Gaussian.distToUnitInterval (W.s x)) ^ 2) ≤ η' := by
      simpa [F] using hsq_le
    exact le_trans hsq_leF (le_trans hη'_le_η0 hη0_le_η)
  · calc
      |gaussianMean W.n W.s - 1 / q|
        ≤ mooUniformQaryPaperScalarError q d τ := by
            simpa [W, mooUniformQaryPaperScalarError] using hmean_paper
      _ ≤ η' / 4 := hτscalar
      _ ≤ η' := by nlinarith [le_of_lt hη'0]
      _ ≤ η0 := hη'_le_η0
      _ ≤ η := hη0_le_η

end

end
end UniqueGames
