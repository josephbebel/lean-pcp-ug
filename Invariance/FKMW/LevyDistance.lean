import Slice.Harmonic.L2Orthogonality
import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer
import Slice.Harmonic.Gaussian.Measure
import Invariance.FKMW.Helpers.LinearArith
import Invariance.FKMW.Theorem.NoHalf
open Slice.MultilinearPoly
open Finset

/-!
# Lévy-distance corollary

Corollary 5.9 of Filmus, Kindler, Mossel and Wimmer, *Invariance principle on the slice*: the
distribution of a low-degree, low-influence slice function `f` is close in Lévy distance to that of
its harmonic extension under each endpoint measure (`Endpoint`: the Gaussian measure `𝒢_p` or the
product measure `μ_p`).

It is derived from the invariance theorem (Theorem 5.8) by the standard ramp-function argument:
the indicators `cdfIndicator σ` are compared with the piecewise-linear
ramps `smoothIndicatorLE t ε`, which are `1/ε`-Lipschitz.

## Main results
* `cor_levy_distance_explicit`: the bound with the explicit constant `levyXp p` and exponent
  `240`.
* `cor_levy_distance`: Corollary 5.9 with its constants quantified existentially, first.
-/

namespace Invariance.FKMW

attribute [local irreducible] IpPaper

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Boolean Probability


/-- Lower-tail indicator used in the distribution-distance corollaries. -/
def cdfIndicator (σ : ℝ) : ℝ → ℝ := fun x => if x ≤ σ then 1 else 0

lemma cdfIndicator_nonneg (σ x : ℝ) : 0 ≤ cdfIndicator σ x := by
  by_cases hx : x ≤ σ <;> simp [cdfIndicator, hx]

lemma cdfIndicator_le_one (σ x : ℝ) : cdfIndicator σ x ≤ 1 := by
  by_cases hx : x ≤ σ <;> simp [cdfIndicator, hx]

lemma measurable_cdfIndicator (σ : ℝ) : Measurable (cdfIndicator σ) := by
  have hEq :
      cdfIndicator σ = Set.indicator (Set.Iic σ) (fun _ : ℝ => (1 : ℝ)) := by
    funext x
    by_cases hx : x ≤ σ
    · simp [cdfIndicator, hx, Set.indicator, Set.mem_Iic]
    · simp [cdfIndicator, hx, Set.indicator, Set.mem_Iic]
  rw [hEq]
  exact measurable_const.indicator measurableSet_Iic

lemma smoothIndicatorLE_eq_clamp (t δ : ℝ) (hδ : 0 < δ) :
    smoothIndicatorLE t δ = fun x : ℝ => max 0 (min ((t - x) / δ) 1) := by
  funext x
  unfold smoothIndicatorLE
  by_cases hx1 : x ≤ t - δ
  · have hxdiv : 1 ≤ (t - x) / δ := by
      rw [one_le_div hδ]
      calc
        δ = t - (t - δ) := by ring
        _ ≤ t - x := by gcongr
    simp [hx1, hxdiv]
  · by_cases hx2 : x ≥ t
    · have hxdiv : (t - x) / δ ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg
        · exact sub_nonpos.mpr hx2
        · exact hδ.le
      simp [hx1, hx2, hxdiv]
    · have hxlt : x < t := by exact lt_of_not_ge hx2
      have hxgt : t - δ < x := by exact lt_of_not_ge hx1
      have hnum_pos : 0 < t - x := by exact sub_pos.mpr hxlt
      have hnum_lt : t - x < δ := by
        have htmp : t < x + δ := (sub_lt_iff_lt_add).mp hxgt
        exact (sub_lt_iff_lt_add').2 (by simpa [add_comm] using htmp)
      have hxdiv_pos : 0 < (t - x) / δ := by
        exact div_pos hnum_pos hδ
      have hxdiv_lt : (t - x) / δ < 1 := by
        rw [div_lt_one hδ]
        simpa using hnum_lt
      simp [hx1, hx2, le_of_lt hxdiv_pos, le_of_lt hxdiv_lt]

lemma lipschitzWith_smoothIndicatorLE (t δ : ℝ) (hδ : 0 < δ) :
    LipschitzWith ⟨1 / δ, by positivity⟩ (smoothIndicatorLE t δ) := by
  have hlin : LipschitzWith ⟨1 / δ, by positivity⟩ (fun x : ℝ => (t - x) / δ) := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    have habs :
        |(t - x) / δ - (t - y) / δ| = (1 / δ) * |x - y| := by
      have h1 : (t - x) / δ - (t - y) / δ = (y - x) / δ := by ring
      calc
        |(t - x) / δ - (t - y) / δ| = |(y - x) / δ| := by simp [h1]
        _ = |y - x| / |δ| := by simp [abs_div]
        _ = |x - y| / δ := by simp [abs_sub_comm, abs_of_pos hδ]
        _ = (1 / δ) * |x - y| := by simp [div_eq_mul_inv, mul_comm]
    have hdist :
        dist ((t - x) / δ) ((t - y) / δ) = (1 / δ) * dist x y := by
      simp [Real.dist_eq, habs]
    exact le_of_eq hdist
  have hclamp :
      LipschitzWith ⟨1 / δ, by positivity⟩ (fun x : ℝ => max 0 (min ((t - x) / δ) 1)) := by
    simpa using (hlin.min_const 1).const_max 0
  simpa [smoothIndicatorLE_eq_clamp t δ hδ] using hclamp

lemma measurable_smoothIndicatorLE (t δ : ℝ) (hδ : 0 < δ) :
    Measurable (smoothIndicatorLE t δ) := by
  rw [smoothIndicatorLE_eq_clamp t δ hδ]
  refine measurable_const.max ?_
  exact ((measurable_const.sub measurable_id).div_const δ).min measurable_const

lemma cdfIndicator_le_smoothIndicatorLE (σ ε x : ℝ) :
    cdfIndicator σ x ≤ smoothIndicatorLE (σ + ε) ε x := by
  by_cases hx : x ≤ σ
  · have hx' : x ≤ (σ + ε) - ε := by simpa using hx
    simp [cdfIndicator, hx, smoothIndicatorLE]
  · have hx' : ¬x ≤ σ := hx
    have : cdfIndicator σ x = 0 := by simp [cdfIndicator, hx']
    rw [this]
    exact smoothIndicatorLE_nonneg _ _ _

lemma smoothIndicatorLE_le_cdfIndicator (σ ε x : ℝ) (hε : 0 < ε) :
    smoothIndicatorLE (σ + ε) ε x ≤ cdfIndicator (σ + ε) x := by
  by_cases hx : x ≤ σ + ε
  · simpa [cdfIndicator, hx] using (smoothIndicatorLE_le_one (σ + ε) ε hε x)
  · have hx' : x ≥ σ + ε := le_of_lt (lt_of_not_ge hx)
    have hxσ : ¬x ≤ σ := by
      intro h
      exact hx (le_trans h (le_add_of_nonneg_right hε.le))
    simp [cdfIndicator, hx, smoothIndicatorLE, hx', hxσ]

lemma smoothIndicatorLE_shift_lower (σ ε x : ℝ) :
    cdfIndicator (σ - ε) x ≤ smoothIndicatorLE σ ε x := by
  by_cases hx : x ≤ σ - ε
  · simp [cdfIndicator, smoothIndicatorLE, hx]
  · rw [show cdfIndicator (σ - ε) x = 0 by simp [cdfIndicator, hx]]
    exact smoothIndicatorLE_nonneg _ _ _

lemma smoothIndicatorLE_shift_upper (σ ε x : ℝ) (hε : 0 < ε) :
    smoothIndicatorLE σ ε x ≤ cdfIndicator σ x := by
  by_cases hx : x ≤ σ
  · simpa [cdfIndicator, hx] using (smoothIndicatorLE_le_one σ ε hε x)
  · have hx' : x ≥ σ := le_of_lt (lt_of_not_ge hx)
    have hxσm : ¬x ≤ σ - ε := by
      intro h
      exact hx (le_trans h (sub_le_self _ hε.le))
    simp [cdfIndicator, hx, smoothIndicatorLE, hx', hxσm]

lemma cubeMeanP_le_of_forall_le
    (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    {f g : (Fin n → Bool) → ℝ} (hfg : ∀ x, f x ≤ g x) :
    cubeMeanP n p f ≤ cubeMeanP n p g := by
  unfold cubeMeanP
  have hpoint :
      ∀ x : Fin n → Bool,
        f x * ∏ i : Fin n, (if x i then p else (1 - p)) ≤
          g x * ∏ i : Fin n, (if x i then p else (1 - p)) := by
    intro x
    exact mul_le_mul_of_nonneg_right (hfg x) (cubeWeight_nonneg n p hp_pos hp_lt_one x)
  exact Finset.sum_le_sum fun x _hx => hpoint x

lemma gaussianMeanP_le_of_forall_le_of_bdd
    {n : ℕ} {p : ℝ} {f g : (Fin n → ℝ) → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hfg : ∀ x, f x ≤ g x)
    (hf_bound : ∀ x, |f x| ≤ 1)
    (hg_bound : ∀ x, |g x| ≤ 1) :
    gaussianMeanP n p f ≤ gaussianMeanP n p g := by
  classical
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hprob : MeasureTheory.IsProbabilityMeasure γn := by
    dsimp [γn]
    infer_instance
  have hf_int :
      MeasureTheory.Integrable
        (fun z : Fin n → ℝ => f (fun i => p + Real.sqrt (p * (1 - p)) * z i)) γn := by
    refine MeasureTheory.Integrable.of_bound ?_ (1 : ℝ) ?_
    · have hmeasAffine : Measurable (fun z : Fin n → ℝ => fun i => p + Real.sqrt (p * (1 - p)) * z i) := by
        fun_prop
      exact (hf_meas.comp hmeasAffine).aestronglyMeasurable
    · refine Filter.Eventually.of_forall ?_
      intro z
      simpa using hf_bound (fun i => p + Real.sqrt (p * (1 - p)) * z i)
  have hg_int :
      MeasureTheory.Integrable
        (fun z : Fin n → ℝ => g (fun i => p + Real.sqrt (p * (1 - p)) * z i)) γn := by
    refine MeasureTheory.Integrable.of_bound ?_ (1 : ℝ) ?_
    · have hmeasAffine : Measurable (fun z : Fin n → ℝ => fun i => p + Real.sqrt (p * (1 - p)) * z i) := by
        fun_prop
      exact (hg_meas.comp hmeasAffine).aestronglyMeasurable
    · refine Filter.Eventually.of_forall ?_
      intro z
      simpa using hg_bound (fun i => p + Real.sqrt (p * (1 - p)) * z i)
  unfold gaussianMeanP Gaussian.gaussianMean
  exact MeasureTheory.integral_mono_ae hf_int hg_int (Filter.Eventually.of_forall fun z => hfg _)

/-- The constant `Xp = IpPaper p * max 1 (2 (CpPaperCubeGauss p + CpPaperGaussian p))^120` of the
Lévy-distance corollary. -/
def levyXp (p : ℝ) : ℝ :=
  IpPaper p * max 1 (2 * (CpPaperCubeGauss p + CpPaperGaussian p)) ^ (120 : ℕ)

lemma mul_max_one_pow_pos (a b : ℝ) (k : ℕ) (ha : 0 < a) :
    0 < a * max 1 b ^ k := by
  have hb : (0 : ℝ) < max 1 b :=
    (show (0 : ℝ) < 1 from zero_lt_one).trans_le (le_max_left (1 : ℝ) b)
  exact mul_pos ha (pow_pos hb k)

set_option maxRecDepth 4096 in
lemma levyXp_pos (p : ℝ) : 0 < levyXp p := by
  rw [levyXp]
  exact mul_max_one_pow_pos (IpPaper p) (2 * (CpPaperCubeGauss p + CpPaperGaussian p))
    120 (IpPaper_pos p)

lemma levyXp_nonneg (p : ℝ) : 0 ≤ levyXp p := by
  unfold levyXp
  refine mul_nonneg (IpPaper_nonneg p) ?_
  have h0 : (0 : ℝ) ≤ max 1 (2 * (CpPaperCubeGauss p + CpPaperGaussian p)) :=
    le_trans (by norm_num : (0 : ℝ) ≤ (1 : ℝ)) (le_max_left _ _)
  exact pow_nonneg h0 _

set_option maxHeartbeats 50000 in
/-- Lévy-distance bound with explicit constants. Let `f` be a slice function on `Slice n r` of
degree at most `d`, variance at most `1` and slice influences at most `τslice`, with `p = r/n`.
If `0 < ε < 1/2`, `τslice ≤ levyXp p ^ (-d) * ε^240` and `levyXp p ^ d / ε^240 ≤ n`, then for both
endpoints and every `σ`,
`Pr_slice[f ≤ σ - ε] - ε ≤ Pr_π[f ≤ σ] ≤ Pr_slice[f ≤ σ + ε] + ε`. -/
theorem cor_levy_distance_explicit
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (τslice : ℝ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (ε : ℝ) (hε_pos : 0 < ε) (hε_lt_half : ε < 1 / 2)
    (hτ : τslice ≤ (levyXp p) ^ (-(d : ℝ)) * ε ^ (240 : ℝ))
    (hn : (levyXp p) ^ (d : ℝ) / ε ^ (240 : ℝ) ≤ (n : ℝ)) :
    ∀ ep : Endpoint, ∀ σ : ℝ,
      avg (fun S : Slice n r => cdfIndicator (σ - ε) (f S)) - ε
          ≤ endpointMean (n := n) (r := r) ep p f (cdfIndicator σ) ∧
        endpointMean (n := n) (r := r) ep p f (cdfIndicator σ)
          ≤ avg (fun S : Slice n r => cdfIndicator (σ + ε) (f S)) + ε := by
  classical
  by_cases hd0 : d = 0
  · intro ep σ
    have hr_pos : 0 < r := by
      by_contra hr0
      have hr0' : r = 0 := Nat.eq_zero_of_not_pos hr0
      have : p = 0 := by simp [hp, hr0']
      exact (ne_of_gt hp_pos) this
    have hr_lt_n : r < n := by
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn_pos)
      have hr_ne : r ≠ n := by
        intro hEq
        have : p = 1 := by simp [hp, hEq, hn0]
        exact (ne_of_lt hp_lt_one) this
      exact lt_of_le_of_ne hrn hr_ne
    have : Nonempty (Slice n r) :=
      ⟨⟨baseSet n r, _root_.Slice.Fourier.baseSet_card n r hr_pos hr_lt_n⟩⟩
    have hdeg0 : ∀ s : ℕ, 0 < s → degreeProj s f = 0 := by
      intro s hs
      have : d < s := by simpa [hd0] using hs
      exact hdeg s this
    have hf_const :
        f = fun _ : Slice n r => avg f :=
      slice_eq_const_avg_of_degreeProj_eq_zero_pos (n := n) (r := r)
        (hr := hr_pos) (hrn := hr_lt_n) (f := f) hdeg0
    have hconst_point : ∀ S : Slice n r, f S = avg f := by
      intro S
      simpa using congrArg (fun g => g S) hf_const
    constructor
    ·
      have hmean :
          endpointMean (n := n) (r := r) ep p f (cdfIndicator σ) = cdfIndicator σ (avg f) := by
        cases ep with
        | gaussian =>
            unfold endpointMean
            have hHE_const :
                harmonicExtension (n := n) (r := r) f = fun _ : Fin n → ℝ => avg f := by
              have hrew :=
                congrArg (fun g => harmonicExtension (n := n) (r := r) g) hf_const
              exact hrew.trans (harmonicExtension_const (n := n) (r := r) (hrn := hrn) (c := avg f))
            rw [hHE_const]
            unfold gaussianMeanP
            change _root_.gaussianMean n (fun _z : Fin n → ℝ => cdfIndicator σ (avg f)) =
              cdfIndicator σ (avg f)
            unfold _root_.gaussianMean
            simp
        | cube =>
            unfold endpointMean
            have hHE_const :
                harmonicExtension (n := n) (r := r) f = fun _ : Fin n → ℝ => avg f := by
              have hrew :=
                congrArg (fun g => harmonicExtension (n := n) (r := r) g) hf_const
              exact hrew.trans (harmonicExtension_const (n := n) (r := r) (hrn := hrn) (c := avg f))
            have hfun :
                (fun x => cdfIndicator σ (harmonicExtensionBool (n := n) (r := r) f x)) =
                  fun _ : Fin n → Bool => cdfIndicator σ (avg f) := by
              funext x
              simp [harmonicExtensionBool, hHE_const, cdfIndicator]
            simp [hfun, cubeMeanP_const]
      have havg1 :
          avg (fun S : Slice n r => cdfIndicator (σ - ε) (f S)) =
            cdfIndicator (σ - ε) (avg f) := by
        have hfun :
            (fun S : Slice n r => cdfIndicator (σ - ε) (f S)) =
              fun _ : Slice n r => cdfIndicator (σ - ε) (avg f) := by
          funext S
          simp [hconst_point]
        simpa [hfun] using
          (_root_.Slice.SpectralUtils.avg_const (n := n) (r := r) (hrn := hr_lt_n)
            (cdfIndicator (σ - ε) (avg f)))
      have hmono :
          cdfIndicator (σ - ε) (avg f) ≤ cdfIndicator σ (avg f) := by
        by_cases hle : avg f ≤ σ - ε
        · have hσ : avg f ≤ σ := by
            exact le_trans hle (sub_le_self _ hε_pos.le)
          simp [cdfIndicator, hle, hσ]
        · by_cases hσ : avg f ≤ σ
          · simp [cdfIndicator, hle, hσ]
          · simp [cdfIndicator, hle, hσ]
      calc
        avg (fun S : Slice n r => cdfIndicator (σ - ε) (f S)) - ε
            = cdfIndicator (σ - ε) (avg f) - ε := by rw [havg1]
        _ ≤ cdfIndicator (σ - ε) (avg f) := sub_le_self _ hε_pos.le
        _ ≤ cdfIndicator σ (avg f) := hmono
        _ = endpointMean (n := n) (r := r) ep p f (cdfIndicator σ) := hmean.symm
    ·
      have hmean :
          endpointMean (n := n) (r := r) ep p f (cdfIndicator σ) = cdfIndicator σ (avg f) := by
        cases ep with
        | gaussian =>
            unfold endpointMean
            have hHE_const :
                harmonicExtension (n := n) (r := r) f = fun _ : Fin n → ℝ => avg f := by
              have hrew :=
                congrArg (fun g => harmonicExtension (n := n) (r := r) g) hf_const
              exact hrew.trans (harmonicExtension_const (n := n) (r := r) (hrn := hrn) (c := avg f))
            rw [hHE_const]
            unfold gaussianMeanP
            change _root_.gaussianMean n (fun _z : Fin n → ℝ => cdfIndicator σ (avg f)) =
              cdfIndicator σ (avg f)
            unfold _root_.gaussianMean
            simp
        | cube =>
            unfold endpointMean
            have hHE_const :
                harmonicExtension (n := n) (r := r) f = fun _ : Fin n → ℝ => avg f := by
              have hrew :=
                congrArg (fun g => harmonicExtension (n := n) (r := r) g) hf_const
              exact hrew.trans (harmonicExtension_const (n := n) (r := r) (hrn := hrn) (c := avg f))
            have hfun :
                (fun x => cdfIndicator σ (harmonicExtensionBool (n := n) (r := r) f x)) =
                  fun _ : Fin n → Bool => cdfIndicator σ (avg f) := by
              funext x
              simp [harmonicExtensionBool, hHE_const, cdfIndicator]
            simp [hfun, cubeMeanP_const]
      have havg :
          avg (fun S : Slice n r => cdfIndicator (σ + ε) (f S)) =
            cdfIndicator (σ + ε) (avg f) := by
        have hfun :
            (fun S : Slice n r => cdfIndicator (σ + ε) (f S)) =
              fun _ : Slice n r => cdfIndicator (σ + ε) (avg f) := by
          funext S
          simp [hconst_point]
        simpa [hfun] using
          (_root_.Slice.SpectralUtils.avg_const (n := n) (r := r) (hrn := hr_lt_n)
            (cdfIndicator (σ + ε) (avg f)))
      have hmono :
          cdfIndicator σ (avg f) ≤ cdfIndicator (σ + ε) (avg f) := by
        by_cases hσ : avg f ≤ σ
        · have hσ' : avg f ≤ σ + ε := by
            exact le_trans hσ (le_add_of_nonneg_right hε_pos.le)
          simp [cdfIndicator, hσ, hσ']
        · by_cases hσ' : avg f ≤ σ + ε
          · simp [cdfIndicator, hσ, hσ']
          · simp [cdfIndicator, hσ, hσ']
      calc
        endpointMean (n := n) (r := r) ep p f (cdfIndicator σ)
            = cdfIndicator σ (avg f) := hmean
        _ ≤ cdfIndicator (σ + ε) (avg f) := hmono
        _ ≤ cdfIndicator (σ + ε) (avg f) + ε := le_add_of_nonneg_right hε_pos.le
        _ = avg (fun S : Slice n r => cdfIndicator (σ + ε) (f S)) + ε := by rw [havg]
  ·
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have hr_pos : 0 < r := by
      by_contra hr0
      have hr0' : r = 0 := Nat.eq_zero_of_not_pos hr0
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn_pos)
      have : p = 0 := by simp [hp, hr0']
      exact (ne_of_gt hp_pos) this
    have hr_lt_n : r < n := by
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn_pos)
      have hr_ne : r ≠ n := by
        intro hEq
        have : p = 1 := by simp [hp, hEq, hn0]
        exact (ne_of_lt hp_lt_one) this
      exact lt_of_le_of_ne hrn hr_ne
    have : Nonempty (Slice n r) :=
      ⟨⟨baseSet n r, _root_.Slice.Fourier.baseSet_card n r hr_pos hr_lt_n⟩⟩
    intro ep σ
    let Cp : ℝ := CpPaperCubeGauss p + CpPaperGaussian p
    let M : ℝ := max 1 (2 * Cp)
    let δ : ℝ := ε ^ (2 : ℕ) / M
    have hCp_nonneg : 0 ≤ Cp := by
      dsimp [Cp]
      exact add_nonneg (CpPaperCubeGauss_nonneg hp_pos hp_lt_one) (CpPaperGaussian_nonneg hp_pos hp_lt_one)
    have hM_ge_one : 1 ≤ M := by
      dsimp [M]
      exact le_max_left _ _
    have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hM_ge_one
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      positivity
    have hδ_le_one : δ ≤ 1 := by
      dsimp [δ]
      have hεsq : ε ^ (2 : ℕ) ≤ 1 := by
        have hε_le_one : ε ≤ 1 := by
          exact le_trans hε_lt_half.le (by norm_num)
        exact sq_le_one_of_nonneg_of_le_one hε_pos.le hε_le_one
      have hεsq_le_M : ε ^ (2 : ℕ) ≤ M := le_trans hεsq hM_ge_one
      exact (div_le_one hM_pos).2 hεsq_le_M
    have hδ_pow :
        δ ^ (120 : ℝ) = ε ^ (240 : ℝ) / M ^ (120 : ℝ) := by
      dsimp [δ]
      rw [div_rpow (show 0 ≤ ε ^ (2 : ℕ) by positivity) (le_of_lt hM_pos)]
      have hnum : (ε ^ (2 : ℕ) : ℝ) ^ (120 : ℝ) = ε ^ (240 : ℝ) := by
        have hε2 : (ε ^ (2 : ℕ) : ℝ) = ε ^ (2 : ℝ) := by
          simp
        have hε_nonneg : 0 ≤ ε := le_of_lt hε_pos
        rw [hε2]
        -- `(ε^2)^120 = ε^(2*120)` for `ε ≥ 0`.
        calc
          (ε ^ (2 : ℝ)) ^ (120 : ℝ) = ε ^ ((2 : ℝ) * (120 : ℝ)) := by
            simpa using (Real.rpow_mul hε_nonneg (2 : ℝ) (120 : ℝ)).symm
          _ = ε ^ (240 : ℝ) := by
            norm_num
      simp [hnum]
    have hτ_paper :
        τslice ≤ (IpPaper p) ^ (-(d : ℝ)) * δ ^ (120 : ℝ) := by
      dsimp [levyXp] at hτ hn
      have hXp : levyXp p = IpPaper p * M ^ (120 : ℕ) := by
        dsimp [levyXp, M, Cp]
        -- `dsimp` already reduces the goal to a definitional equality.
      have hfac :
          (levyXp p) ^ (-(d : ℝ)) * ε ^ (240 : ℝ)
            ≤ (IpPaper p) ^ (-(d : ℝ)) * δ ^ (120 : ℝ) := by
        have hMpow_le :
            (M ^ (120 : ℕ)) ^ (-(d : ℝ)) ≤ 1 / M ^ (120 : ℝ) := by
          have hbase_ge_one : (1 : ℝ) ≤ (M ^ (120 : ℕ) : ℝ) := by
            simpa using (one_le_pow₀ hM_ge_one (n := 120))
          have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hd_pos
          have hexp : (-(d : ℝ)) ≤ (-(1 : ℝ)) := by
            simpa using (neg_le_neg hd_ge_one)
          have hle :
              (M ^ (120 : ℕ) : ℝ) ^ (-(d : ℝ)) ≤ (M ^ (120 : ℕ) : ℝ) ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hbase_ge_one hexp
          have hcast : (M ^ (120 : ℕ) : ℝ) = M ^ (120 : ℝ) := by
            simp
          have hnegone :
              (M ^ (120 : ℕ) : ℝ) ^ (-(1 : ℝ)) = 1 / M ^ (120 : ℝ) := by
            have hnonneg : 0 ≤ (M ^ (120 : ℕ) : ℝ) := by positivity
            rw [Real.rpow_neg hnonneg]
            simp [Real.rpow_one]
          exact le_trans hle (le_of_eq hnegone)
        calc
          (levyXp p) ^ (-(d : ℝ)) * ε ^ (240 : ℝ)
              = ((IpPaper p) * M ^ (120 : ℕ)) ^ (-(d : ℝ)) * ε ^ (240 : ℝ) := by rw [hXp]
          _ =
              (IpPaper p) ^ (-(d : ℝ)) * ((M ^ (120 : ℕ)) ^ (-(d : ℝ))) * ε ^ (240 : ℝ) := by
                rw [mul_rpow (IpPaper_nonneg p) (show 0 ≤ (M ^ (120 : ℕ) : ℝ) by positivity)]
          _ ≤ (IpPaper p) ^ (-(d : ℝ)) * (1 / M ^ (120 : ℝ)) * ε ^ (240 : ℝ) := by
                have hIpPow_nonneg : 0 ≤ (IpPaper p) ^ (-(d : ℝ)) := by
                  simpa using Real.rpow_nonneg (IpPaper_nonneg p) (-(d : ℝ))
                have hεPow_nonneg : 0 ≤ ε ^ (240 : ℝ) := by positivity
                have hstep1 :
                    (IpPaper p) ^ (-(d : ℝ)) * ((M ^ (120 : ℕ) : ℝ) ^ (-(d : ℝ))) ≤
                      (IpPaper p) ^ (-(d : ℝ)) * (1 / M ^ (120 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hMpow_le hIpPow_nonneg
                have hstep2 :
                    (IpPaper p) ^ (-(d : ℝ)) * ((M ^ (120 : ℕ) : ℝ) ^ (-(d : ℝ))) * ε ^ (240 : ℝ) ≤
                      (IpPaper p) ^ (-(d : ℝ)) * (1 / M ^ (120 : ℝ)) * ε ^ (240 : ℝ) := by
                  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hstep1 hεPow_nonneg
                simpa only [mul_assoc] using hstep2
          _ = (IpPaper p) ^ (-(d : ℝ)) * (ε ^ (240 : ℝ) / M ^ (120 : ℝ)) := by
                field_simp [show M ^ (120 : ℝ) ≠ 0 by positivity]
          _ = (IpPaper p) ^ (-(d : ℝ)) * δ ^ (120 : ℝ) := by rw [hδ_pow]
      exact le_trans hτ hfac
    have hn_paper :
          (IpPaper p) ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ) := by
      dsimp [levyXp] at hτ hn
      have hXp : levyXp p = IpPaper p * M ^ (120 : ℕ) := by
        dsimp [levyXp, M, Cp]
        -- `dsimp` already reduces the goal to a definitional equality.
      have hfac :
          (IpPaper p) ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (levyXp p) ^ (d : ℝ) / ε ^ (240 : ℝ) := by
        rw [hδ_pow, div_div_eq_mul_div]
        have hεpow_pos : 0 < ε ^ (240 : ℝ) := by positivity
        have hεpow_nonneg : 0 ≤ ε ^ (240 : ℝ) := le_of_lt hεpow_pos
        have hnum :
            (IpPaper p) ^ (d : ℝ) * M ^ (120 : ℝ) ≤ (levyXp p) ^ (d : ℝ) := by
          -- Expand `levyXp` and compare `M^120` with `(M^120)^d`.
          rw [hXp]
          have hIp_nonneg : 0 ≤ IpPaper p := IpPaper_nonneg p
          have hM_nonneg : 0 ≤ M := le_of_lt hM_pos
          have hMpow_nonneg : 0 ≤ (M ^ (120 : ℕ) : ℝ) := by
            exact pow_nonneg hM_nonneg 120
          have hMpow_ge_one : 1 ≤ (M ^ (120 : ℕ) : ℝ) := by
            simpa using (one_le_pow₀ hM_ge_one (n := 120))
          have hd_ge_one : (1 : ℝ) ≤ d := by
            exact_mod_cast Nat.succ_le_of_lt hd_pos
          have hMpow_le : M ^ (120 : ℝ) ≤ (M ^ (120 : ℕ) : ℝ) ^ (d : ℝ) := by
            -- `M^120 = (M^120)^(1)` and `1 ≤ d`.
            have hstep :
                (M ^ (120 : ℕ) : ℝ) ^ (1 : ℝ) ≤ (M ^ (120 : ℕ) : ℝ) ^ (d : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hMpow_ge_one hd_ge_one
            simpa [Real.rpow_natCast] using hstep
          have hIpd_nonneg : 0 ≤ (IpPaper p) ^ (d : ℝ) := by
            simpa using Real.rpow_nonneg hIp_nonneg (d : ℝ)
          have hmul :
              ((IpPaper p) * M ^ (120 : ℕ)) ^ (d : ℝ) =
                (IpPaper p) ^ (d : ℝ) * ((M ^ (120 : ℕ) : ℝ) ^ (d : ℝ)) := by
            simpa using
              (mul_rpow hIp_nonneg hMpow_nonneg (x := IpPaper p) (y := (M ^ (120 : ℕ) : ℝ))
                (z := (d : ℝ)))
          -- Now `IpPaper^d * M^120 ≤ IpPaper^d * (M^120)^d = (IpPaper*M^120)^d`.
          have :
              (IpPaper p) ^ (d : ℝ) * M ^ (120 : ℝ) ≤
                (IpPaper p) ^ (d : ℝ) * ((M ^ (120 : ℕ) : ℝ) ^ (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hMpow_le hIpd_nonneg
          simpa [hmul, mul_assoc] using this
        exact div_le_div_of_nonneg_right hnum hεpow_nonneg
      exact le_trans hfac hn
    have hψ1_lip :
        LipschitzWith ⟨1 / ε, by positivity⟩ (smoothIndicatorLE (σ + ε) ε) :=
      lipschitzWith_smoothIndicatorLE _ _ hε_pos
    have hψ2_lip :
        LipschitzWith ⟨1 / ε, by positivity⟩ (smoothIndicatorLE σ ε) :=
      lipschitzWith_smoothIndicatorLE _ _ hε_pos
    have hbound1 :=
      thm_invariance_sigmaPaper_bothEndpoints_IpPaper_K120_noHalf
        (n := n) (r := r)
        (hrn := hrn) (hn_pos := hn_pos)
        (f := f)
        (d := d) (hd := hd) (hdeg := hdeg)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
          (ψ := smoothIndicatorLE (σ + ε) ε) (C := 1 / ε)
          (hC_nonneg := by positivity) (hψ_lip := hψ1_lip)
          (hVar := hVar)
          (τslice := τslice) (h_low_influence := h_low_influence)
          (δ := δ) (hδ_pos := hδ_pos) (hδ_le_one := hδ_le_one)
          (hτ_paper := hτ_paper) (hn_paper := hn_paper) ep
    have hbound2 :=
        thm_invariance_sigmaPaper_bothEndpoints_IpPaper_K120_noHalf
          (n := n) (r := r)
          (hrn := hrn) (hn_pos := hn_pos)
          (f := f)
          (d := d) (hd := hd) (hdeg := hdeg)
          (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
          (ψ := smoothIndicatorLE σ ε) (C := 1 / ε)
          (hC_nonneg := by positivity) (hψ_lip := hψ2_lip)
          (hVar := hVar)
          (τslice := τslice) (h_low_influence := h_low_influence)
          (δ := δ) (hδ_pos := hδ_pos) (hδ_le_one := hδ_le_one)
          (hτ_paper := hτ_paper) (hn_paper := hn_paper) ep
    have hCpδ :
          Cp * (1 / ε) * δ ≤ ε := by
        dsimp [Cp, M, δ]
        set Cp' : ℝ := CpPaperCubeGauss p + CpPaperGaussian p
        set M' : ℝ := max 1 (2 * Cp')
        have hMpos : 0 < M' :=
          lt_of_lt_of_le (by norm_num : (0 : ℝ) < (1 : ℝ)) (le_max_left _ _)
        have h2Cp_le : 2 * Cp' ≤ M' := by
          simp [M']
        have hCp_div : Cp' / M' ≤ (1 / 2 : ℝ) := by
          have hdiv : (2 * Cp') / M' ≤ (1 : ℝ) := (div_le_one hMpos).2 h2Cp_le
          -- Rewrite `(2 * Cp') / M'` as `2 * (Cp' / M')`.
          have hdiv' : 2 * (Cp' / M') ≤ (1 : ℝ) := by
            simpa [mul_div_assoc] using hdiv
          linarith [hdiv']
        have hεne : ε ≠ 0 := ne_of_gt hε_pos
        have hMne : M' ≠ 0 := ne_of_gt hMpos
        have hcalc :
            Cp' * (1 / ε) * (ε ^ (2 : ℕ) / M') = (Cp' / M') * ε := by
          field_simp [hεne, hMne]
        -- Reduce to `Cp'/M' ≤ 1/2`.
        have hle_half : (Cp' / M') * ε ≤ (1 / 2 : ℝ) * ε :=
          mul_le_mul_of_nonneg_right hCp_div (le_of_lt hε_pos)
        have hhalf_le : (1 / 2 : ℝ) * ε ≤ ε := by
          have hhalf_le_one : (1 / 2 : ℝ) ≤ (1 : ℝ) := by norm_num
          simpa using mul_le_mul_of_nonneg_right hhalf_le_one hε_pos.le
        have hmain : Cp' * (1 / ε) * (ε ^ (2 : ℕ) / M') ≤ ε := by
          rw [hcalc]
          exact le_trans hle_half hhalf_le
        simpa [Cp', M', mul_assoc] using hmain
    have hslice_upper :
        avg (fun S : Slice n r => smoothIndicatorLE (σ + ε) ε (f S))
          ≤ avg (fun S : Slice n r => cdfIndicator (σ + ε) (f S)) := by
      refine avg_le_avg_of_forall_le ?_
      intro S
      exact smoothIndicatorLE_le_cdfIndicator σ ε (f S) hε_pos
    have hslice_lower :
        avg (fun S : Slice n r => cdfIndicator (σ - ε) (f S))
          ≤ avg (fun S : Slice n r => smoothIndicatorLE σ ε (f S)) := by
      refine avg_le_avg_of_forall_le ?_
      intro S
      exact smoothIndicatorLE_shift_lower σ ε (f S)
    constructor
    ·
      have hep_lower :
          endpointMean (n := n) (r := r) ep p f (smoothIndicatorLE σ ε)
            ≤ endpointMean (n := n) (r := r) ep p f (cdfIndicator σ) := by
        cases ep with
        | gaussian =>
            unfold endpointMean
            apply gaussianMeanP_le_of_forall_le_of_bdd
            ·
              exact (measurable_smoothIndicatorLE σ ε hε_pos).comp
                (MultilinearPoly.harmonicExtension_continuous f).measurable
            ·
              exact (measurable_cdfIndicator σ).comp
                (MultilinearPoly.harmonicExtension_continuous f).measurable
            ·
              intro x
              exact smoothIndicatorLE_shift_upper σ ε
                (harmonicExtension (n := n) (r := r) f x) hε_pos
            ·
              intro x
              have hnonneg :
                  0 ≤ smoothIndicatorLE σ ε (harmonicExtension (n := n) (r := r) f x) :=
                smoothIndicatorLE_nonneg _ _ _
              have hone :
                  smoothIndicatorLE σ ε (harmonicExtension (n := n) (r := r) f x) ≤ 1 :=
                smoothIndicatorLE_le_one _ _ hε_pos _
              rw [abs_of_nonneg hnonneg]
              exact hone
            ·
              intro x
              have hnonneg :
                  0 ≤ cdfIndicator σ (harmonicExtension (n := n) (r := r) f x) :=
                cdfIndicator_nonneg _ _
              have hone :
                  cdfIndicator σ (harmonicExtension (n := n) (r := r) f x) ≤ 1 :=
                cdfIndicator_le_one _ _
              rw [abs_of_nonneg hnonneg]
              exact hone
        | cube =>
            unfold endpointMean
            exact cubeMeanP_le_of_forall_le n p hp_pos hp_lt_one (fun x =>
              smoothIndicatorLE_shift_upper σ ε
                (harmonicExtensionBool (n := n) (r := r) f x) hε_pos)
      have hslice_eq :
          sliceAvgBool n r (fun x => smoothIndicatorLE σ ε (harmonicExtensionBool (n := n) (r := r) f x)) =
            avg (fun S : Slice n r => smoothIndicatorLE σ ε (f S)) := by
        symm
        simpa using
          avg_psi_eq_sliceAvgBool_harmonicExtensionBool
            (n := n) (r := r)
            (hrn := hrn) (hn_pos := hn_pos)
            (f := f) (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
            (ψ := smoothIndicatorLE σ ε)
      have hslice_target :
          avg (fun S : Slice n r => cdfIndicator (σ - ε) (f S))
            ≤ avg (fun S : Slice n r => smoothIndicatorLE σ ε (f S)) := hslice_lower
      have hgoal :
          avg (fun S : Slice n r => cdfIndicator (σ - ε) (f S)) - ε
              ≤ endpointMean (n := n) (r := r) ep p f (cdfIndicator σ) := by
        rw [hslice_eq] at hbound2
        have hbound2' := (abs_sub_le_iff.mp hbound2)
        have hsmooth_lower :
            avg (fun S : Slice n r => smoothIndicatorLE σ ε (f S)) -
                Cp * (1 / ε) * δ
              ≤ endpointMean (n := n) (r := r) ep p f (smoothIndicatorLE σ ε) := by
          -- From `avg - endpointMean ≤ C`.
          have htmp := hbound2'.2
          linarith [htmp]
        have hcdf_lower :
            avg (fun S : Slice n r => cdfIndicator (σ - ε) (f S)) - ε ≤
              avg (fun S : Slice n r => smoothIndicatorLE σ ε (f S)) - Cp * (1 / ε) * δ := by
          have hleft :
              avg (fun S : Slice n r => cdfIndicator (σ - ε) (f S)) - ε ≤
                avg (fun S : Slice n r => smoothIndicatorLE σ ε (f S)) - ε :=
            sub_le_sub_right hslice_target ε
          have hright :
              avg (fun S : Slice n r => smoothIndicatorLE σ ε (f S)) - ε ≤
                avg (fun S : Slice n r => smoothIndicatorLE σ ε (f S)) -
                  Cp * (1 / ε) * δ := by
            linarith [hCpδ]
          exact le_trans hleft hright
        exact le_trans (le_trans hcdf_lower hsmooth_lower) hep_lower
      exact hgoal
    ·
      have hep_upper :
          endpointMean (n := n) (r := r) ep p f (cdfIndicator σ)
            ≤ endpointMean (n := n) (r := r) ep p f (smoothIndicatorLE (σ + ε) ε) := by
        cases ep with
        | gaussian =>
            unfold endpointMean
            apply gaussianMeanP_le_of_forall_le_of_bdd
            ·
              exact (measurable_cdfIndicator σ).comp
                (MultilinearPoly.harmonicExtension_continuous f).measurable
            ·
              exact (measurable_smoothIndicatorLE (σ + ε) ε hε_pos).comp
                (MultilinearPoly.harmonicExtension_continuous f).measurable
            ·
              intro x
              exact cdfIndicator_le_smoothIndicatorLE σ ε
                (harmonicExtension (n := n) (r := r) f x)
            ·
              intro x
              have hnonneg :
                  0 ≤ cdfIndicator σ (harmonicExtension (n := n) (r := r) f x) :=
                cdfIndicator_nonneg _ _
              have hone :
                  cdfIndicator σ (harmonicExtension (n := n) (r := r) f x) ≤ 1 :=
                cdfIndicator_le_one _ _
              rw [abs_of_nonneg hnonneg]
              exact hone
            ·
              intro x
              have hnonneg :
                  0 ≤ smoothIndicatorLE (σ + ε) ε (harmonicExtension (n := n) (r := r) f x) :=
                smoothIndicatorLE_nonneg _ _ _
              have hone :
                  smoothIndicatorLE (σ + ε) ε (harmonicExtension (n := n) (r := r) f x) ≤ 1 :=
                smoothIndicatorLE_le_one _ _ hε_pos _
              rw [abs_of_nonneg hnonneg]
              exact hone
        | cube =>
            unfold endpointMean
            exact cubeMeanP_le_of_forall_le n p hp_pos hp_lt_one (fun x =>
              cdfIndicator_le_smoothIndicatorLE σ ε
                (harmonicExtensionBool (n := n) (r := r) f x))
      have hslice_eq :
          sliceAvgBool n r (fun x => smoothIndicatorLE (σ + ε) ε (harmonicExtensionBool (n := n) (r := r) f x)) =
            avg (fun S : Slice n r => smoothIndicatorLE (σ + ε) ε (f S)) := by
        symm
        simpa using
          avg_psi_eq_sliceAvgBool_harmonicExtensionBool
            (n := n) (r := r)
            (hrn := hrn) (hn_pos := hn_pos)
            (f := f) (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
            (ψ := smoothIndicatorLE (σ + ε) ε)
      have hslice_target :
          avg (fun S : Slice n r => smoothIndicatorLE (σ + ε) ε (f S))
            ≤ avg (fun S : Slice n r => cdfIndicator (σ + ε) (f S)) := hslice_upper
      calc
        endpointMean (n := n) (r := r) ep p f (cdfIndicator σ)
            ≤ avg (fun S : Slice n r => cdfIndicator (σ + ε) (f S)) + ε := by
              rw [hslice_eq] at hbound1
              have hbound1' := (abs_sub_le_iff.mp hbound1)
              have hsmooth_upper :
                  endpointMean (n := n) (r := r) ep p f (smoothIndicatorLE (σ + ε) ε) ≤
                    avg (fun S : Slice n r => smoothIndicatorLE (σ + ε) ε (f S)) +
                      Cp * (1 / ε) * δ := by
                -- From `endpointMean - avg ≤ C`.
                have htmp := hbound1'.1
                exact (sub_le_iff_le_add').1 htmp
              have hcdf_upper :
                  avg (fun S : Slice n r => smoothIndicatorLE (σ + ε) ε (f S)) +
                        Cp * (1 / ε) * δ ≤
                      avg (fun S : Slice n r => cdfIndicator (σ + ε) (f S)) + ε := by
                have htmp := add_le_add_right hslice_target (Cp * (1 / ε) * δ)
                simpa [add_assoc, add_left_comm, add_comm] using
                  le_trans htmp (add_le_add_left hCpδ _)
              exact le_trans (le_trans hep_upper hsmooth_upper) hcdf_upper

section LevyDistanceExistence

set_option maxRecDepth 4096

/-- Corollary 5.9 (Lévy distance) in the paper's form. The parameters `Xp, X` are chosen first and
depend only on `p`: they are quantified before `n`, `f`, `d` and `τ` (a witness chosen after `n`
could make the regime hypothesis `Xp^d / ε^X ≤ n` fail and the statement vacuous). -/
theorem cor_levy_distance
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    ∃ Xp X : ℝ, 0 < Xp ∧ 0 < X ∧
      ∀ {n r : ℕ}, r ≤ n → 0 < n →
        ∀ (f : Slice n r → ℝ) (d : ℕ), d ≤ harmonicExtensionDegree f →
        (∀ s : ℕ, d < s → degreeProj s f = 0) →
        p = (r : ℝ) / n →
        ∀ (τslice : ℝ),
        avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1 →
        (∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice) →
        ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        τslice ≤ Xp ^ (-(d : ℝ)) * ε ^ X →
        Xp ^ (d : ℝ) / ε ^ X ≤ (n : ℝ) →
        ∀ ep : Endpoint, ∀ σ : ℝ,
          avg (fun S : Slice n r => cdfIndicator (σ - ε) (f S)) - ε
              ≤ endpointMean (n := n) (r := r) ep p f (cdfIndicator σ) ∧
      endpointMean (n := n) (r := r) ep p f (cdfIndicator σ)
                ≤ avg (fun S : Slice n r => cdfIndicator (σ + ε) (f S)) + ε := by
  refine ⟨levyXp p, (240 : ℝ), ?_, by norm_num, ?_⟩
  · exact levyXp_pos p
  · intro n r hrn hn_pos f d hd hdeg hp τslice hVar h_low_influence ε hε_pos hε_lt_half hτ hn ep σ
    exact cor_levy_distance_explicit
      (n := n) (r := r)
      (hrn := hrn) (hn_pos := hn_pos)
      (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (τslice := τslice)
      (hVar := hVar) (h_low_influence := h_low_influence)
      (ε := ε) (hε_pos := hε_pos) (hε_lt_half := hε_lt_half)
      (hτ := hτ) (hn := hn) ep σ

end LevyDistanceExistence

end

end

end

end Invariance.FKMW
