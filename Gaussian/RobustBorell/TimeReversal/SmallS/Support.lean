import Gaussian.RobustBorell.TimeReversal.SmallS.NormNoise
import Gaussian.NoiseStability.Indicator
import Gaussian.NoiseStability.MeasureFacts

/-!
# Time reversal: support lemmas for the small-`s` synchronization proposition

Measure, halfspace and `L²` lemmas used in the proof of the small-`s` synchronization
proposition: self-adjointness of the Ornstein–Uhlenbeck (OU) semigroup on indicators, a parallel
halfspace as a superlevel set of an OU-smoothed halfspace indicator, extremality of superlevel
sets among sets of equal Gaussian measure, an `L¹` bound on the change of a crossflow, a lossy
`L²` triangle inequality, and the arithmetic that absorbs the constants of the proof.
-/

namespace Gaussian.RobustBorell
open ForMathlib

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

lemma abs_exp_neg_lt_one_of_pos (t : ℝ) (ht : 0 < t) : |Real.exp (-t)| < 1 := by
  have hpos : 0 < Real.exp (-t) := Real.exp_pos _
  have hlt : Real.exp (-t) < 1 := by
    have : (-t) < 0 := by linarith
    exact (Real.exp_lt_one_iff.2 this)
  simpa [abs_of_pos hpos] using hlt

/-- Self-adjointness of the OU semigroup for indicators:
`E[1_A · P_t 1_{A'}] = E[P_t 1_A · 1_{A'}]`. -/
lemma gaussianMean_indicator_mul_ornsteinUhlenbeck'_indicator_eq
    (t : ℝ) (ht : 0 < t)
    (A A' : Set (Fin n → ℝ)) (hA : MeasurableSet A) (hA' : MeasurableSet A') :
    gaussianMean n (fun x =>
        gaussianIndicator (n := n) A x *
          ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A') x) =
      gaussianMean n (fun x =>
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A) x *
          gaussianIndicator (n := n) A' x) := by
  classical
  have hρ' : |Real.exp (-t)| < 1 := abs_exp_neg_lt_one_of_pos t ht

  -- Rewrite both sides as `gaussianExpectation`.
  have hL :
      gaussianMean n (fun x =>
          gaussianIndicator (n := n) A x *
            ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A') x) =
        gaussianExpectation (n := n) (Real.exp (-t))
          (fun x y => gaussianIndicator (n := n) A x * gaussianIndicator (n := n) A' y) := by
    simpa [ornsteinUhlenbeck'] using
      (NormNoiseSensPaper.gaussianMean_mul_gaussianNoiseOp_indicator_eq_gaussianExpectation
        (n := n) (ρ := Real.exp (-t)) (B := A) (B' := A') hA hA')

  have hR :
      gaussianMean n (fun x =>
          ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A) x *
            gaussianIndicator (n := n) A' x) =
        gaussianExpectation (n := n) (Real.exp (-t))
          (fun x y => gaussianIndicator (n := n) A' x * gaussianIndicator (n := n) A y) := by
    have :
        gaussianMean n (fun x =>
            gaussianIndicator (n := n) A' x *
              ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A) x) =
          gaussianExpectation (n := n) (Real.exp (-t))
            (fun x y => gaussianIndicator (n := n) A' x * gaussianIndicator (n := n) A y) := by
      simpa [ornsteinUhlenbeck'] using
        (NormNoiseSensPaper.gaussianMean_mul_gaussianNoiseOp_indicator_eq_gaussianExpectation
          (n := n) (ρ := Real.exp (-t)) (B := A') (B' := A) hA' hA)
    simpa [mul_comm] using this

  have h_int :
      MeasureTheory.Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          (gaussianIndicator (n := n) A (fun i => (xy i).1)) *
            gaussianIndicator (n := n) A' (fun i => (xy i).2))
        (MeasureTheory.Measure.pi fun _ : Fin n => bivariateGaussian (Real.exp (-t))) := by
    have hmeas :
        Measurable (fun xy : Fin n → ℝ × ℝ =>
          gaussianIndicator (n := n) A (fun i => (xy i).1) *
            gaussianIndicator (n := n) A' (fun i => (xy i).2)) := by
      have hfst :
          Measurable (fun xy : Fin n → ℝ × ℝ => fun i => (xy i).1) := by
        refine Measurable.of_eval (fun i => ?_)
        exact (measurable_fst.comp (measurable_pi_apply i))
      have hsnd :
          Measurable (fun xy : Fin n → ℝ × ℝ => fun i => (xy i).2) := by
        refine Measurable.of_eval (fun i => ?_)
        exact (measurable_snd.comp (measurable_pi_apply i))
      have hIndA : Measurable (gaussianIndicator (n := n) A) :=
        Gaussian.measurable_gaussianIndicator (n := n) A hA
      have hIndA' : Measurable (gaussianIndicator (n := n) A') :=
        Gaussian.measurable_gaussianIndicator (n := n) A' hA'
      exact (hIndA.comp hfst).mul (hIndA'.comp hsnd)
    refine MeasureTheory.Integrable.of_bound ?_ (1 : ℝ) ?_
    · exact hmeas.aestronglyMeasurable
    · refine Filter.Eventually.of_forall ?_
      intro xy
      have hA0 :
          0 ≤ gaussianIndicator (n := n) A (fun i => (xy i).1) ∧
            gaussianIndicator (n := n) A (fun i => (xy i).1) ≤ 1 := by
        by_cases hxy : (fun i => (xy i).1) ∈ A <;> simp [gaussianIndicator, setIndicator', hxy]
      have hA'0 :
          0 ≤ gaussianIndicator (n := n) A' (fun i => (xy i).2) ∧
            gaussianIndicator (n := n) A' (fun i => (xy i).2) ≤ 1 := by
        by_cases hxy : (fun i => (xy i).2) ∈ A' <;> simp [gaussianIndicator, setIndicator', hxy]
      have habs :
          |gaussianIndicator (n := n) A (fun i => (xy i).1) *
              gaussianIndicator (n := n) A' (fun i => (xy i).2)| ≤ 1 := by
        calc
          |gaussianIndicator (n := n) A (fun i => (xy i).1) *
              gaussianIndicator (n := n) A' (fun i => (xy i).2)|
              = |gaussianIndicator (n := n) A (fun i => (xy i).1)| *
                  |gaussianIndicator (n := n) A' (fun i => (xy i).2)| := by
                  simp [abs_mul]
          _ ≤ 1 * 1 := by
                refine mul_le_mul ?_ ?_ (abs_nonneg _) (by linarith)
                · simpa [abs_of_nonneg hA0.1] using hA0.2
                · simpa [abs_of_nonneg hA'0.1] using hA'0.2
          _ = 1 := by ring
      simpa [Real.norm_eq_abs] using habs

  have hswapE :
      gaussianExpectation (n := n) (Real.exp (-t))
          (fun x y => gaussianIndicator (n := n) A x * gaussianIndicator (n := n) A' y) =
        gaussianExpectation (n := n) (Real.exp (-t))
          (fun x y => gaussianIndicator (n := n) A' x * gaussianIndicator (n := n) A y) := by
    have h :=
      (gaussianExpectation_swap (n := n) (ρ := Real.exp (-t)) (hρ := hρ')
        (F := fun x y => gaussianIndicator (n := n) A x * gaussianIndicator (n := n) A' y)
        (hF_int := h_int))
    simpa [mul_comm, mul_left_comm, mul_assoc] using h.symm

  calc
    gaussianMean n (fun x =>
        gaussianIndicator (n := n) A x *
          ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A') x)
        = gaussianExpectation (n := n) (Real.exp (-t))
            (fun x y => gaussianIndicator (n := n) A x * gaussianIndicator (n := n) A' y) := hL
    _ = gaussianExpectation (n := n) (Real.exp (-t))
            (fun x y => gaussianIndicator (n := n) A' x * gaussianIndicator (n := n) A y) := hswapE
    _ = gaussianMean n (fun x =>
          ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A) x *
            gaussianIndicator (n := n) A' x) := by
          symm
          exact hR

/-- For `t > 0` and `a ≠ 0`, the halfspace `{⟪a,x⟫ ≥ c}` is a superlevel set `{θ ≤ P_t 1_H}` of the
OU-smoothed indicator of the parallel halfspace `H = {⟪a,x⟫ ≥ b}`, for some threshold `θ`. -/
lemma halfspace_eq_superlevel_ornsteinUhlenbeck'_halfspace
    (t : ℝ) (ht : 0 < t)
    (a : Fin n → ℝ) (b c : ℝ)
    (hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2) :
    ∃ θ : ℝ,
      ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ c} : Set (Fin n → ℝ)) =
        {x | θ ≤ ornsteinUhlenbeck' n t
          (gaussianIndicator (n := n) ({y : Fin n → ℝ | ∑ i : Fin n, a i * y i ≥ b} : Set (Fin n → ℝ))) x} := by
  classical
  let σ : ℝ := Real.sqrt (∑ i : Fin n, (a i) ^ 2)
  have hσ0 : 0 < σ := Real.sqrt_pos.2 hσ_pos
  let denom : ℝ := σ * Real.sqrt (1 - Real.exp (-(2 * t)))
  have hdenom_pos : 0 < denom := by
    have hsqrt_pos : 0 < Real.sqrt (1 - Real.exp (-(2 * t))) := by
      have hneg : (-(2 * t)) = -2 * t := by ring
      rw [hneg]
      exact sqrt_one_sub_exp_neg_two_t_pos t ht
    simpa [denom] using mul_pos hσ0 hsqrt_pos
  let θ : ℝ := stdNormalCDF ((Real.exp (-t) * c - b) / denom)
  refine ⟨θ, ?_⟩
  ext x
  have hform :=
    ornsteinUhlenbeck_general_halfspace (n := n) (t := t) (ht := ht)
      (a := a) (b := b) (hσ_pos := hσ_pos) (x := x)
  have hsum :
      (∑ i : Fin n, a i * (Real.exp (-t) * x i)) =
        Real.exp (-t) * (∑ i : Fin n, a i * x i) := by
    classical
    calc
      (∑ i : Fin n, a i * (Real.exp (-t) * x i)) =
          ∑ i : Fin n, Real.exp (-t) * (a i * x i) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            ring_nf
      _ = Real.exp (-t) * (∑ i : Fin n, a i * x i) := by
            simp [Finset.mul_sum]
  have hσ_sqrt : Real.sqrt (∑ i : Fin n, (a i) ^ 2) = σ := by simp [σ]
  have hdenom :
      Real.sqrt (∑ i : Fin n, (a i) ^ 2) * Real.sqrt (1 - Real.exp (-(2 * t))) = denom := by
    simp [denom, hσ_sqrt]
  -- Rewrite `P_t 1_B` as `Φ` of an affine function of `⟨a,x⟩`.
  have h1 :
      ornsteinUhlenbeck' n t
          (gaussianIndicator (n := n) ({y : Fin n → ℝ | ∑ i : Fin n, a i * y i ≥ b} : Set (Fin n → ℝ))) x =
        stdNormalCDF ((Real.exp (-t) * (∑ i : Fin n, a i * x i) - b) / denom) := by
    simpa [gaussianIndicator, setIndicator', σ, denom, hsum, hdenom] using hform
  -- Use strict monotonicity of `stdNormalCDF` and cancel positive denominators.
  have hρ_pos : 0 < Real.exp (-t) := Real.exp_pos _
  have harg :
      ((Real.exp (-t) * c - b) / denom ≤ (Real.exp (-t) * (∑ i : Fin n, a i * x i) - b) / denom) ↔
        c ≤ ∑ i : Fin n, a i * x i := by
    constructor
    · intro hle
      have hle' :
          Real.exp (-t) * c - b ≤ Real.exp (-t) * (∑ i : Fin n, a i * x i) - b :=
        (div_le_div_iff_of_pos_right hdenom_pos).1 hle
      have hle'' :
          Real.exp (-t) * c ≤ Real.exp (-t) * (∑ i : Fin n, a i * x i) := by
        linarith
      have hρ_ne : Real.exp (-t) ≠ 0 := ne_of_gt hρ_pos
      have hinv_nonneg : 0 ≤ (Real.exp (-t))⁻¹ := le_of_lt (inv_pos.2 hρ_pos)
      have hmul := mul_le_mul_of_nonneg_left hle'' hinv_nonneg
      -- Cancel the positive `exp(-t)` factor.
      simpa [mul_assoc, inv_mul_cancel_left₀ hρ_ne] using hmul
    · intro hle
      have : Real.exp (-t) * c ≤ Real.exp (-t) * (∑ i : Fin n, a i * x i) :=
        mul_le_mul_of_nonneg_left hle (le_of_lt hρ_pos)
      have : Real.exp (-t) * c - b ≤ Real.exp (-t) * (∑ i : Fin n, a i * x i) - b := by linarith
      exact (div_le_div_of_nonneg_right this (le_of_lt hdenom_pos))
  have :
      (θ ≤ ornsteinUhlenbeck' n t
          (gaussianIndicator (n := n) ({y : Fin n → ℝ | ∑ i : Fin n, a i * y i ≥ b} : Set (Fin n → ℝ))) x) ↔
        c ≤ ∑ i : Fin n, a i * x i := by
    simp only [ge_iff_le, h1, stdNormalCDF_strictMono.le_iff_le, harg, θ]
  simp only [ge_iff_le, Set.mem_ofPred_eq, this]

/-- `gaussianMean (g * 1_S)` is the integral of `g` over `S`. -/
lemma gaussianMean_mul_gaussianIndicator_eq_integral_restrict
    (g : (Fin n → ℝ) → ℝ)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) :
    gaussianMean n (fun x => g x * gaussianIndicator (n := n) S x) =
      ∫ x in S, g x ∂(gaussianPi n) := by
  classical
  have :
      (fun x => g x * gaussianIndicator (n := n) S x) = Set.indicator S g := by
    funext x
    by_cases hx : x ∈ S <;> simp [gaussianIndicator, setIndicator', Set.indicator, hx]
  rw [this]
  change (∫ x : Fin n → ℝ, Set.indicator S g x ∂_root_.gaussianPi n) =
    ∫ x in S, g x ∂_root_.gaussianPi n
  exact MeasureTheory.integral_indicator hS

/-- Superlevel sets maximize the integral: if `g` is integrable, `B = {θ ≤ g}` and `A` is a
measurable set with `γ(A) = γ(B)`, then `∫_A g ≤ ∫_B g`. -/
lemma integral_restrict_le_integral_restrict_of_superlevel
    (g : (Fin n → ℝ) → ℝ)
    (hg_int : MeasureTheory.Integrable g (gaussianPi n))
    (θ : ℝ)
    (A B : Set (Fin n → ℝ)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hμ : (gaussianPi n) A = (gaussianPi n) B)
    (hB_eq : B = {x | θ ≤ g x}) :
    (∫ x in A, g x ∂(gaussianPi n)) ≤ ∫ x in B, g x ∂(gaussianPi n) := by
  classical
  let μ : MeasureTheory.Measure (Fin n → ℝ) := gaussianPi n

  -- Difference set measures agree (in `ℝ`) since `μ A = μ B` (in `ℝ≥0∞`) and `μ` is finite.
  have hdiff_meas :
      ((μ (A \ B)).toReal) = ((μ (B \ A)).toReal) := by
    have htopAB : μ (A ∩ B) ≠ ⊤ := MeasureTheory.measure_ne_top (μ := μ) (A ∩ B)
    have htopAd : μ (A \ B) ≠ ⊤ := MeasureTheory.measure_ne_top (μ := μ) (A \ B)
    have htopBd : μ (B \ A) ≠ ⊤ := MeasureTheory.measure_ne_top (μ := μ) (B \ A)
    have hA' := MeasureTheory.measure_inter_add_sdiff (μ := μ) (s := A) (t := B) hB
    have hB' := MeasureTheory.measure_inter_add_sdiff (μ := μ) (s := B) (t := A) hA
    have hAto :
        (μ (A ∩ B)).toReal + (μ (A \ B)).toReal = (μ A).toReal := by
      have := congrArg ENNReal.toReal hA'
      simpa [ENNReal.toReal_add htopAB htopAd] using this
    have hBto :
        (μ (A ∩ B)).toReal + (μ (B \ A)).toReal = (μ B).toReal := by
      have := congrArg ENNReal.toReal hB'
      simpa [Set.inter_comm, ENNReal.toReal_add htopAB htopBd] using this
    have hμto : (μ A).toReal = (μ B).toReal := congrArg ENNReal.toReal hμ
    -- Cancel the common intersection term.
    linarith [hAto, hBto, hμto]

  -- On `A \ B`, we have `g ≤ θ` (since `x ∉ B = {θ ≤ g}`).
  have hA_diff_le :
      (∫ x in A \ B, g x ∂μ) ≤ ∫ x in A \ B, (θ : ℝ) ∂μ := by
    have hgi : MeasureTheory.Integrable (Set.indicator (A \ B) g) μ :=
      hg_int.indicator (hA.diff hB)
    have hci : MeasureTheory.Integrable (Set.indicator (A \ B) (fun _ : Fin n → ℝ => (θ : ℝ))) μ :=
      (MeasureTheory.integrable_const (θ : ℝ)).indicator (hA.diff hB)
    have hle : Set.indicator (A \ B) g ≤ Set.indicator (A \ B) (fun _ : Fin n → ℝ => (θ : ℝ)) := by
      intro x
      by_cases hx : x ∈ (A \ B)
      · have hxB : x ∉ B := hx.2
        have : ¬ θ ≤ g x := by
          simpa [hB_eq, Set.mem_ofPred_eq] using hxB
        have hgx : g x ≤ θ := le_of_not_ge this
        simp [Set.indicator, hx, hgx]
      · simp [Set.indicator, hx]
    have hmono := MeasureTheory.integral_mono (μ := μ) hgi hci hle
    simpa [MeasureTheory.integral_indicator, hA.diff hB] using hmono

  -- On `B \ A`, we have `θ ≤ g` (since `x ∈ B = {θ ≤ g}`).
  have hB_diff_le :
      (∫ x in B \ A, (θ : ℝ) ∂μ) ≤ ∫ x in B \ A, g x ∂μ := by
    have hgi : MeasureTheory.Integrable (Set.indicator (B \ A) g) μ :=
      hg_int.indicator (hB.diff hA)
    have hci : MeasureTheory.Integrable (Set.indicator (B \ A) (fun _ : Fin n → ℝ => (θ : ℝ))) μ :=
      (MeasureTheory.integrable_const (θ : ℝ)).indicator (hB.diff hA)
    have hle : Set.indicator (B \ A) (fun _ : Fin n → ℝ => (θ : ℝ)) ≤ Set.indicator (B \ A) g := by
      intro x
      by_cases hx : x ∈ (B \ A)
      · have hxB : x ∈ B := hx.1
        have hgx : θ ≤ g x := by
          simpa [hB_eq, Set.mem_ofPred_eq] using hxB
        simp [Set.indicator, hx, hgx]
      · simp [Set.indicator, hx]
    have hmono := MeasureTheory.integral_mono (μ := μ) hci hgi hle
    simpa [MeasureTheory.integral_indicator, hB.diff hA] using hmono

  -- Convert the constant integrals to measures.
  have hconstA :
      (∫ _x in A \ B, (θ : ℝ) ∂μ) = μ.real (A \ B) * θ := by
    simp [MeasureTheory.integral_const]
  have hconstB :
      (∫ _x in B \ A, (θ : ℝ) ∂μ) = μ.real (B \ A) * θ := by
    simp [MeasureTheory.integral_const]

  -- Decompose `∫_A g` and `∫_B g` into intersection + difference, then compare.
  have hA_decomp :
      (∫ x in A, g x ∂μ) = (∫ x in A ∩ B, g x ∂μ) + (∫ x in A \ B, g x ∂μ) := by
    have h :=
      (MeasureTheory.integral_inter_add_sdiff (μ := μ) (s := A) (t := B) (f := g) hB)
        (hg_int.integrableOn)
    simpa using h.symm
  have hB_decomp :
      (∫ x in B, g x ∂μ) = (∫ x in A ∩ B, g x ∂μ) + (∫ x in B \ A, g x ∂μ) := by
    have h :=
      (MeasureTheory.integral_inter_add_sdiff (μ := μ) (s := B) (t := A) (f := g) hA)
        (hg_int.integrableOn)
    simpa [Set.inter_comm, add_comm, add_left_comm, add_assoc] using h.symm

  have hdiff :
      (∫ x in A \ B, g x ∂μ) ≤ (∫ x in B \ A, g x ∂μ) := by
    have h1 : (∫ x in A \ B, g x ∂μ) ≤ θ * (μ (A \ B)).toReal := by
      have : (∫ x in A \ B, (θ : ℝ) ∂μ) = θ * (μ (A \ B)).toReal := by
        simp [MeasureTheory.measureReal_def, mul_comm]
      simpa [this] using hA_diff_le
    have h2 : θ * (μ (B \ A)).toReal ≤ (∫ x in B \ A, g x ∂μ) := by
      have : (∫ x in B \ A, (θ : ℝ) ∂μ) ≤ ∫ x in B \ A, g x ∂μ := hB_diff_le
      have hconstB' : (∫ x in B \ A, (θ : ℝ) ∂μ) = θ * (μ (B \ A)).toReal := by
        simp only [MeasureTheory.integral_const, MeasureTheory.measureReal_def, MeasurableSet.univ,
          MeasureTheory.Measure.restrict_apply, Set.univ_inter, smul_eq_mul, mul_comm]
      simpa [hconstB'] using this
    have hθ : θ * (μ (A \ B)).toReal = θ * (μ (B \ A)).toReal := by simp [hdiff_meas]
    have h1' : (∫ x in A \ B, g x ∂μ) ≤ θ * (μ (B \ A)).toReal := by
      simpa [hθ] using h1
    exact le_trans h1' h2

  calc
    (∫ x in A, g x ∂μ) = (∫ x in A ∩ B, g x ∂μ) + (∫ x in A \ B, g x ∂μ) := hA_decomp
    _ ≤ (∫ x in A ∩ B, g x ∂μ) + (∫ x in B \ A, g x ∂μ) := by
          have h := add_le_add_left hdiff (∫ x in A ∩ B, g x ∂μ)
          simpa [add_assoc, add_comm, add_left_comm] using h
    _ = (∫ x in B, g x ∂μ) := by
          simp only [hB_decomp]

/-! ## Lemmas for the small-`s` synchronization proof -/

lemma gaussianIsoProfile_le_one (u : ℝ) : gaussianIsoProfile u ≤ 1 := by
  unfold gaussianIsoProfile
  split_ifs
  · exact stdNormalPDF_le_one _
  · simp

lemma gaussianIsoProfile_mul_le_one (u v : ℝ) : gaussianIsoProfile u * gaussianIsoProfile v ≤ 1 := by
  have hu : gaussianIsoProfile u ≤ 1 := gaussianIsoProfile_le_one u
  have hv : gaussianIsoProfile v ≤ 1 := gaussianIsoProfile_le_one v
  have h0u : 0 ≤ gaussianIsoProfile u := gaussianIsoProfile_nonneg _
  have h0v : 0 ≤ gaussianIsoProfile v := gaussianIsoProfile_nonneg _
  calc
    gaussianIsoProfile u * gaussianIsoProfile v ≤ 1 * 1 := by
      exact mul_le_mul hu hv h0v (by linarith)
    _ = 1 := by ring

/-- Equality of the real-valued Gaussian measures `gaussianMeasure'` gives equality in `ℝ≥0∞`. -/
lemma gaussianPi_eq_of_gaussianMeasure'_eq
    (A B : Set (Fin n → ℝ))
    (h : gaussianMeasure' n A = gaussianMeasure' n B) :
    (gaussianPi n) A = (gaussianPi n) B := by
  have htoReal : ((gaussianPi n) A).toReal = ((gaussianPi n) B).toReal := by
    simpa [gaussianMeasure', gaussianPi] using h
  have hneA : (gaussianPi n) A ≠ ⊤ := MeasureTheory.measure_ne_top (μ := gaussianPi n) A
  have hneB : (gaussianPi n) B ≠ ⊤ := MeasureTheory.measure_ne_top (μ := gaussianPi n) B
  exact (ENNReal.toReal_eq_toReal_iff' hneA hneB).1 htoReal

/-- A halfspace `{⟪a,x⟫ ≥ b}` of Gaussian measure in `(0,1)` has `a ≠ 0`. -/
lemma sum_sq_pos_of_gaussianMeasure'_Ioo_of_halfspace
    (a : Fin n → ℝ) (b : ℝ)
    (hμ : gaussianMeasure' n ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)) ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ∑ i : Fin n, (a i) ^ 2 := by
  by_contra h
  have hsum0 : (∑ i : Fin n, (a i) ^ 2) = 0 := le_antisymm (le_of_not_gt h) (by
    have : (0 : ℝ) ≤ ∑ i : Fin n, (a i) ^ 2 := by
      exact Finset.sum_nonneg (fun i _ => sq_nonneg (a i))
    exact this)
  have ha0 : ∀ i : Fin n, a i = 0 := by
    intro i
    have hsq_nonneg : 0 ≤ (a i) ^ 2 := sq_nonneg _
    have hsq_le : (a i) ^ 2 ≤ ∑ j : Fin n, (a j) ^ 2 := by
      classical
      have : (a i) ^ 2 ≤ ∑ j : Fin n, (a j) ^ 2 := by
        -- `a i ^ 2` is one term in the sum.
        simpa using (Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i))
      exact this
    have : (a i) ^ 2 = 0 := by
      have : (a i) ^ 2 ≤ 0 := by simpa [hsum0] using le_trans hsq_le (le_of_eq hsum0)
      exact le_antisymm this (sq_nonneg _)
    exact sq_eq_zero_iff.mp this
  have hset :
      ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)) =
        (if b ≤ 0 then (Set.univ : Set (Fin n → ℝ)) else ∅) := by
    ext x
    have hsum : (∑ i : Fin n, a i * x i) = 0 := by
      classical
      simp [ha0]
    by_cases hb : b ≤ 0
    · simp [hsum, hb]
    · have hb' : ¬ b ≤ 0 := hb
      have hbpos : 0 < b := lt_of_not_ge hb'
      simp [hsum, hb]
  by_cases hb : b ≤ 0
  · have : gaussianMeasure' n ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)) = 1 := by
      simpa [hset, hb] using (gaussianMeasure'_univ n)
    have : (1 : ℝ) < 1 := by
      have := hμ.2
      linarith [this, this]
    exact lt_irrefl _ this
  · have : gaussianMeasure' n ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)) = 0 := by
      simpa [hset, hb] using (gaussianMeasure'_empty n)
    have : (0 : ℝ) < 0 := by
      have := hμ.1
      linarith [this]
    exact lt_irrefl _ this

/-- For `[0,1]`-valued measurable `g, h` and measurable `S`,
`|E[g 1_S] - E[h 1_S]| ≤ ‖g - h‖₁`. -/
lemma abs_gaussianMean_mul_indicator_sub_le_gaussianL1Distance'
    (g h : (Fin n → ℝ) → ℝ)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hh01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hg_meas : Measurable g) (hh_meas : Measurable h)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) :
    |gaussianMean n (fun x => g x * gaussianIndicator (n := n) S x) -
        gaussianMean n (fun x => h x * gaussianIndicator (n := n) S x)| ≤
      gaussianL1Distance' n g h := by
  classical
  let μ : MeasureTheory.Measure (Fin n → ℝ) := gaussianPi n
  have : MeasureTheory.IsFiniteMeasure μ := by infer_instance
  have hIndS_meas : Measurable (gaussianIndicator (n := n) S) :=
    Gaussian.measurable_gaussianIndicator (n := n) S hS
  have hgh_int :
      MeasureTheory.Integrable (fun x => (g x - h x) * gaussianIndicator (n := n) S x) μ := by
    have hmeas :
        MeasureTheory.AEStronglyMeasurable
          (fun x => (g x - h x) * gaussianIndicator (n := n) S x) μ := by
      exact ((hg_meas.sub hh_meas).mul hIndS_meas).aestronglyMeasurable
    refine MeasureTheory.Integrable.of_bound hmeas 1 ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    have habs : |g x - h x| ≤ 1 :=
      abs_sub_le_one_of_bounds (hg01 x).1 (hg01 x).2 (hh01 x).1 (hh01 x).2
    by_cases hx : x ∈ S
    · simp [gaussianIndicator, setIndicator', hx, habs]
    · simp [gaussianIndicator, setIndicator', hx]
  have habs_int :
      MeasureTheory.Integrable (fun x => |g x - h x|) μ := by
    have hmeas : MeasureTheory.AEStronglyMeasurable (fun x => |g x - h x|) μ :=
      ((hg_meas.sub hh_meas).abs).aestronglyMeasurable
    refine MeasureTheory.Integrable.of_bound hmeas 1 ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    have habs : |g x - h x| ≤ 1 :=
      abs_sub_le_one_of_bounds (hg01 x).1 (hg01 x).2 (hh01 x).1 (hh01 x).2
    simpa [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] using habs

  -- Rewrite the LHS as an integral of `(g-h) * 1_S`.
  have hrew :
      gaussianMean n (fun x => g x * gaussianIndicator (n := n) S x) -
          gaussianMean n (fun x => h x * gaussianIndicator (n := n) S x) =
        gaussianMean n (fun x => (g x - h x) * gaussianIndicator (n := n) S x) := by
    unfold gaussianMean
    have hg_int : MeasureTheory.Integrable (fun x => g x * gaussianIndicator (n := n) S x) μ := by
      have hmeas :
          MeasureTheory.AEStronglyMeasurable (fun x => g x * gaussianIndicator (n := n) S x) μ := by
        exact (hg_meas.mul hIndS_meas).aestronglyMeasurable
      refine MeasureTheory.Integrable.of_bound hmeas 1 ?_
      refine Filter.Eventually.of_forall ?_
      intro x
      have : |g x * gaussianIndicator (n := n) S x| ≤ 1 := by
        exact abs_mul_gaussianIndicator_le_one_of_mem_Icc (n := n) S x ⟨(hg01 x).1, (hg01 x).2⟩
      simpa [Real.norm_eq_abs] using this
    have hh_int : MeasureTheory.Integrable (fun x => h x * gaussianIndicator (n := n) S x) μ := by
      have hmeas :
          MeasureTheory.AEStronglyMeasurable (fun x => h x * gaussianIndicator (n := n) S x) μ := by
        exact (hh_meas.mul hIndS_meas).aestronglyMeasurable
      refine MeasureTheory.Integrable.of_bound hmeas 1 ?_
      refine Filter.Eventually.of_forall ?_
      intro x
      have : |h x * gaussianIndicator (n := n) S x| ≤ 1 := by
        exact abs_mul_gaussianIndicator_le_one_of_mem_Icc (n := n) S x ⟨(hh01 x).1, (hh01 x).2⟩
      simpa [Real.norm_eq_abs] using this
    have hsub := (MeasureTheory.integral_sub hg_int hh_int).symm
    have hfactor :
        (fun x => g x * gaussianIndicator (n := n) S x - h x * gaussianIndicator (n := n) S x) =
          fun x => (g x - h x) * gaussianIndicator (n := n) S x := by
      funext x
      ring
    simpa [μ, hfactor] using hsub

  -- Bound the integral by the L¹ distance.
  have habs_le :
      |gaussianMean n (fun x => (g x - h x) * gaussianIndicator (n := n) S x)| ≤
        ∫ x, |g x - h x| ∂μ := by
    unfold gaussianMean
    have h1 :
        |∫ x, (g x - h x) * gaussianIndicator (n := n) S x ∂μ| ≤
          ∫ x, |(g x - h x) * gaussianIndicator (n := n) S x| ∂μ :=
      MeasureTheory.abs_integral_le_integral_abs (f := fun x => (g x - h x) * gaussianIndicator (n := n) S x)
    refine le_trans h1 ?_
    have hmono :
        (fun x => |(g x - h x) * gaussianIndicator (n := n) S x|) ≤ᵐ[μ] fun x => |g x - h x| := by
      refine Filter.Eventually.of_forall ?_
      intro x
      by_cases hx : x ∈ S
      · simp [gaussianIndicator, setIndicator', hx]
      · simp [gaussianIndicator, setIndicator', hx]
    refine MeasureTheory.integral_mono_of_nonneg ?_ habs_int ?_
    · refine Filter.Eventually.of_forall ?_
      intro x
      exact abs_nonneg _
    · exact hmono
  have hL1 : gaussianL1Distance' n g h = ∫ x, |g x - h x| ∂μ := by
    change (∫ x : Fin n → ℝ, |g x - h x| ∂_root_.gaussianPi n) =
      ∫ x : Fin n → ℝ, |g x - h x| ∂μ
    simp [μ]
  have :
      |gaussianMean n (fun x => g x * gaussianIndicator (n := n) S x) -
          gaussianMean n (fun x => h x * gaussianIndicator (n := n) S x)| ≤
        ∫ x, |g x - h x| ∂μ := by
    simpa [hrew] using habs_le
  simpa [hL1] using this

/-- Lossy `L²` triangle inequality for `[0,1]`-valued functions,
`‖f - g‖₂ ≤ 2 (‖f - h‖₂ + ‖g - h‖₂)`, used in the small-`s` synchronization proposition. -/
lemma gaussianL2Distance'_triangle_lossy
    (f g h : (Fin n → ℝ) → ℝ)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hh01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hh_meas : Measurable h) :
    gaussianL2Distance' n f g ≤ 2 * (gaussianL2Distance' n f h + gaussianL2Distance' n g h) := by
  classical
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have : MeasureTheory.IsFiniteMeasure γn := by infer_instance

  -- Pointwise inequality: `(f-g)^2 ≤ 2 (f-h)^2 + 2 (g-h)^2`.
  have hsq :
      (fun x => (f x - g x) ^ 2) ≤ᵐ[γn]
        fun x => 2 * (f x - h x) ^ 2 + 2 * (g x - h x) ^ 2 := by
    refine Filter.Eventually.of_forall ?_
    intro x
    have hdecomp : f x - g x = (f x - h x) + (-(g x - h x)) := by ring
    calc
      (f x - g x) ^ 2 = ((f x - h x) + (-(g x - h x))) ^ 2 := by
        rw [hdecomp]
      _ ≤ 2 * ((f x - h x) ^ 2 + (-(g x - h x)) ^ 2) := by
        simpa using (add_sq_le (a := (f x - h x)) (b := (-(g x - h x))))
      _ = 2 * (f x - h x) ^ 2 + 2 * (g x - h x) ^ 2 := by
        ring_nf

  have hRHS_int :
      MeasureTheory.Integrable (fun x => 2 * (f x - h x) ^ 2 + 2 * (g x - h x) ^ 2) γn := by
    have hmeas :
        MeasureTheory.AEStronglyMeasurable (fun x => 2 * (f x - h x) ^ 2 + 2 * (g x - h x) ^ 2) γn := by
      have hfsub : MeasureTheory.AEStronglyMeasurable (fun x => f x - h x) γn :=
        (hf_meas.sub hh_meas).aestronglyMeasurable
      have hgsub : MeasureTheory.AEStronglyMeasurable (fun x => g x - h x) γn :=
        (hg_meas.sub hh_meas).aestronglyMeasurable
      have hsq1 : MeasureTheory.AEStronglyMeasurable (fun x => (f x - h x) ^ 2) γn := by
        have hfun :
            (fun x => (f x - h x) ^ 2) =
              (fun x => f x - h x) ^ (2 : ℕ) := by
          funext x
          simp [Pi.pow_apply]
        rw [hfun]
        exact MeasureTheory.AEStronglyMeasurable.pow hfsub 2
      have hsq2 : MeasureTheory.AEStronglyMeasurable (fun x => (g x - h x) ^ 2) γn := by
        have hfun :
            (fun x => (g x - h x) ^ 2) =
              (fun x => g x - h x) ^ (2 : ℕ) := by
          funext x
          simp [Pi.pow_apply]
        rw [hfun]
        exact MeasureTheory.AEStronglyMeasurable.pow hgsub 2
      exact (hsq1.const_mul (2 : ℝ)).add (hsq2.const_mul (2 : ℝ))
    refine MeasureTheory.Integrable.of_bound hmeas 4 ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    have habs1 : |f x - h x| ≤ 1 :=
      abs_sub_le_one_of_bounds (hf01 x).1 (hf01 x).2 (hh01 x).1 (hh01 x).2
    have habs2 : |g x - h x| ≤ 1 :=
      abs_sub_le_one_of_bounds (hg01 x).1 (hg01 x).2 (hh01 x).1 (hh01 x).2
    have hsq1 : (f x - h x) ^ 2 ≤ (1 : ℝ) := by
      have : (f x - h x) ^ 2 ≤ (1 : ℝ) ^ 2 := (sq_le_sq).2 (by simpa using habs1)
      simpa using this
    have hsq2 : (g x - h x) ^ 2 ≤ (1 : ℝ) := by
      have : (g x - h x) ^ 2 ≤ (1 : ℝ) ^ 2 := (sq_le_sq).2 (by simpa using habs2)
      simpa using this
    have hnonneg :
        0 ≤ 2 * (f x - h x) ^ 2 + 2 * (g x - h x) ^ 2 := by
      nlinarith [sq_nonneg (f x - h x), sq_nonneg (g x - h x)]
    have hle : 2 * (f x - h x) ^ 2 + 2 * (g x - h x) ^ 2 ≤ (4 : ℝ) := by
      nlinarith [hsq1, hsq2]
    simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hle

  have h_int :
      (∫ x, (f x - g x) ^ 2 ∂γn) ≤
        ∫ x, (2 * (f x - h x) ^ 2 + 2 * (g x - h x) ^ 2) ∂γn := by
    refine MeasureTheory.integral_mono_of_nonneg (μ := γn) ?_ hRHS_int hsq
    refine Filter.Eventually.of_forall ?_
    intro x
    exact sq_nonneg _

  have h0fh : 0 ≤ ∫ x, (f x - h x) ^ 2 ∂γn :=
    MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  have h0gh : 0 ≤ ∫ x, (g x - h x) ^ 2 ∂γn :=
    MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)

  -- `√(a + b) ≤ √a + √b` for `a, b ≥ 0`.
  have hsqrt_add :
      Real.sqrt ((∫ x, (f x - h x) ^ 2 ∂γn) + (∫ x, (g x - h x) ^ 2 ∂γn)) ≤
        Real.sqrt (∫ x, (f x - h x) ^ 2 ∂γn) + Real.sqrt (∫ x, (g x - h x) ^ 2 ∂γn) := by
    set a : ℝ := ∫ x, (f x - h x) ^ 2 ∂γn
    set b : ℝ := ∫ x, (g x - h x) ^ 2 ∂γn
    have ha0 : 0 ≤ a := by
      have : 0 ≤ ∫ x, (f x - h x) ^ 2 ∂γn := MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
      simpa [a] using this
    have hb0 : 0 ≤ b := by
      have : 0 ≤ ∫ x, (g x - h x) ^ 2 ∂γn := MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
      simpa [b] using this
    simpa [a, b] using sqrt_add_le ha0 hb0

  -- Take square roots and simplify constants.
  have hsqrt_main :
      Real.sqrt (∫ x, (f x - g x) ^ 2 ∂γn) ≤
        2 * (Real.sqrt (∫ x, (f x - h x) ^ 2 ∂γn) + Real.sqrt (∫ x, (g x - h x) ^ 2 ∂γn)) := by
    have h1 :
        Real.sqrt (∫ x, (f x - g x) ^ 2 ∂γn) ≤
          Real.sqrt (∫ x, (2 * (f x - h x) ^ 2 + 2 * (g x - h x) ^ 2) ∂γn) :=
      Real.sqrt_le_sqrt h_int
    refine le_trans h1 ?_
    have hsum_nonneg : 0 ≤ (∫ x, (f x - h x) ^ 2 ∂γn) + (∫ x, (g x - h x) ^ 2 ∂γn) := by
      linarith [h0fh, h0gh]
    -- Rewrite the integral on the RHS as `2*(I_fh + I_gh)`.
    have hRHS_rewrite :
        (∫ x, (2 * (f x - h x) ^ 2 + 2 * (g x - h x) ^ 2) ∂γn) =
          2 * ((∫ x, (f x - h x) ^ 2 ∂γn) + (∫ x, (g x - h x) ^ 2 ∂γn)) := by
      have hfh_int : MeasureTheory.Integrable (fun x => (f x - h x) ^ 2) γn := by
        have hmeas :
            MeasureTheory.AEStronglyMeasurable (fun x => (f x - h x) ^ 2) γn := by
          have hfsub : MeasureTheory.AEStronglyMeasurable (fun x => f x - h x) γn :=
            (hf_meas.sub hh_meas).aestronglyMeasurable
          have hfun :
              (fun x => (f x - h x) ^ 2) =
                (fun x => f x - h x) ^ (2 : ℕ) := by
            funext x
            simp [Pi.pow_apply]
          rw [hfun]
          exact MeasureTheory.AEStronglyMeasurable.pow hfsub 2
        refine MeasureTheory.Integrable.of_bound hmeas 1 ?_
        refine Filter.Eventually.of_forall ?_
        intro x
        have habs : |f x - h x| ≤ 1 :=
          abs_sub_le_one_of_bounds (hf01 x).1 (hf01 x).2 (hh01 x).1 (hh01 x).2
        have : (f x - h x) ^ 2 ≤ (1 : ℝ) := by
          have : (f x - h x) ^ 2 ≤ (1 : ℝ) ^ 2 := (sq_le_sq).2 (by simpa using habs)
          simpa using this
        have hnonneg : 0 ≤ (f x - h x) ^ 2 := sq_nonneg _
        simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using this
      have hgh_int : MeasureTheory.Integrable (fun x => (g x - h x) ^ 2) γn := by
        have hmeas :
            MeasureTheory.AEStronglyMeasurable (fun x => (g x - h x) ^ 2) γn := by
          have hgsub : MeasureTheory.AEStronglyMeasurable (fun x => g x - h x) γn :=
            (hg_meas.sub hh_meas).aestronglyMeasurable
          have hfun :
              (fun x => (g x - h x) ^ 2) =
                (fun x => g x - h x) ^ (2 : ℕ) := by
            funext x
            simp [Pi.pow_apply]
          rw [hfun]
          exact MeasureTheory.AEStronglyMeasurable.pow hgsub 2
        refine MeasureTheory.Integrable.of_bound hmeas 1 ?_
        refine Filter.Eventually.of_forall ?_
        intro x
        have habs : |g x - h x| ≤ 1 :=
          abs_sub_le_one_of_bounds (hg01 x).1 (hg01 x).2 (hh01 x).1 (hh01 x).2
        have : (g x - h x) ^ 2 ≤ (1 : ℝ) := by
          have : (g x - h x) ^ 2 ≤ (1 : ℝ) ^ 2 := (sq_le_sq).2 (by simpa using habs)
          simpa using this
        have hnonneg : 0 ≤ (g x - h x) ^ 2 := sq_nonneg _
        simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using this
      have h1_int : MeasureTheory.Integrable (fun x => 2 * (f x - h x) ^ 2) γn := hfh_int.const_mul 2
      have h2_int : MeasureTheory.Integrable (fun x => 2 * (g x - h x) ^ 2) γn := hgh_int.const_mul 2
      calc
        (∫ x, (2 * (f x - h x) ^ 2 + 2 * (g x - h x) ^ 2) ∂γn) =
            (∫ x, (2 * (f x - h x) ^ 2) ∂γn) + (∫ x, (2 * (g x - h x) ^ 2) ∂γn) := by
              simpa using (MeasureTheory.integral_add h1_int h2_int)
        _ = 2 * (∫ x, (f x - h x) ^ 2 ∂γn) + 2 * (∫ x, (g x - h x) ^ 2 ∂γn) := by
              have hf :
                  (∫ x, (2 : ℝ) * (f x - h x) ^ 2 ∂γn) =
                    (2 : ℝ) * (∫ x, (f x - h x) ^ 2 ∂γn) := by
                simpa using
                  (MeasureTheory.integral_const_mul (μ := γn) (r := (2 : ℝ))
                    (fun x => (f x - h x) ^ 2))
              have hg :
                  (∫ x, (2 : ℝ) * (g x - h x) ^ 2 ∂γn) =
                    (2 : ℝ) * (∫ x, (g x - h x) ^ 2 ∂γn) := by
                simpa using
                  (MeasureTheory.integral_const_mul (μ := γn) (r := (2 : ℝ))
                    (fun x => (g x - h x) ^ 2))
              simp only [hf, hg]
        _ = 2 * ((∫ x, (f x - h x) ^ 2 ∂γn) + (∫ x, (g x - h x) ^ 2 ∂γn)) := by ring
    rw [hRHS_rewrite]
    -- `√(2(a+b)) ≤ 2√(a+b)` since `2(a+b) ≤ 4(a+b)`.
    have h2le : (2 : ℝ) * ((∫ x, (f x - h x) ^ 2 ∂γn) + (∫ x, (g x - h x) ^ 2 ∂γn)) ≤
        4 * ((∫ x, (f x - h x) ^ 2 ∂γn) + (∫ x, (g x - h x) ^ 2 ∂γn)) := by
      nlinarith [hsum_nonneg]
    have hsqrt2 :
        Real.sqrt (2 * ((∫ x, (f x - h x) ^ 2 ∂γn) + (∫ x, (g x - h x) ^ 2 ∂γn))) ≤
          2 * Real.sqrt ((∫ x, (f x - h x) ^ 2 ∂γn) + (∫ x, (g x - h x) ^ 2 ∂γn)) := by
      have hsqrt_le := Real.sqrt_le_sqrt h2le
      -- `√(4a) = 2√a`.
      have hsqrt4 :
          Real.sqrt (4 * ((∫ x, (f x - h x) ^ 2 ∂γn) + (∫ x, (g x - h x) ^ 2 ∂γn))) =
            2 * Real.sqrt ((∫ x, (f x - h x) ^ 2 ∂γn) + (∫ x, (g x - h x) ^ 2 ∂γn)) := by
        have h4 : 0 ≤ (4 : ℝ) := by norm_num
        calc
          Real.sqrt (4 * ((∫ x, (f x - h x) ^ 2 ∂γn) + (∫ x, (g x - h x) ^ 2 ∂γn))) =
              Real.sqrt 4 * Real.sqrt ((∫ x, (f x - h x) ^ 2 ∂γn) + (∫ x, (g x - h x) ^ 2 ∂γn)) := by
                simp only [Nat.ofNat_nonneg', sqrt_mul]
          _ = 2 * Real.sqrt ((∫ x, (f x - h x) ^ 2 ∂γn) + (∫ x, (g x - h x) ^ 2 ∂γn)) := by
                have hs : Real.sqrt (4 : ℝ) = 2 := by norm_num
                simp [hs]
      exact le_trans hsqrt_le (le_of_eq hsqrt4)
    have hsqrt3 :
        Real.sqrt (2 * ((∫ x, (f x - h x) ^ 2 ∂γn) + (∫ x, (g x - h x) ^ 2 ∂γn))) ≤
          2 * (Real.sqrt (∫ x, (f x - h x) ^ 2 ∂γn) + Real.sqrt (∫ x, (g x - h x) ^ 2 ∂γn)) := by
      have := mul_le_mul_of_nonneg_left hsqrt_add (by norm_num : (0 : ℝ) ≤ 2)
      exact le_trans hsqrt2 (by simpa [mul_add, mul_assoc] using this)
    simpa [mul_assoc] using hsqrt3

  simpa [gaussianL2Distance', γn] using hsqrt_main

/-- If `C0 ≤ C`, `4 ≤ C`, `4 C0 ≤ C`, `0 < base ≤ 1` and `ε ≥ 0`, then
`2ε + 2 C0 ε / base^C0 ≤ C ε / base^C`. -/
lemma small_s_synchronization_absorb_constants
    (C0 C base ε : ℝ)
    (hC_ge_C0 : C0 ≤ C)
    (hC_div2_ge_two : (2 : ℝ) ≤ C / 2)
    (hcoeff : (2 : ℝ) * C0 ≤ C / 2)
    (hbase_pos : 0 < base)
    (hbase_le_one : base ≤ 1)
    (hε_nonneg : 0 ≤ ε) :
    (2 * ε) + 2 * (C0 * ε / (base ^ C0)) ≤ C * ε / (base ^ C) := by
  have hC_nonneg : 0 ≤ C := by nlinarith [hC_div2_ge_two]
  have hC_div2_nonneg : 0 ≤ C / 2 := by nlinarith [hC_div2_ge_two]
  have hbase_pow_pos : 0 < base ^ C := Real.rpow_pos_of_pos hbase_pos _
  have hbase_pow_pos0 : 0 < base ^ C0 := Real.rpow_pos_of_pos hbase_pos _
  have hbase_pow_le_one : base ^ C ≤ 1 := by
    have h0 : 0 ≤ base := le_of_lt hbase_pos
    exact Real.rpow_le_one h0 hbase_le_one hC_nonneg
  have hden_le : base ^ C ≤ base ^ C0 :=
    Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le_one hC_ge_C0

  have hfrac_le : ε / (base ^ C0) ≤ ε / (base ^ C) :=
    div_le_div_of_nonneg_left hε_nonneg hbase_pow_pos hden_le

  have h2half :
      2 * ε ≤ (C / 2) * ε / (base ^ C) := by
    have hmul : (2 : ℝ) * ε ≤ (C / 2) * ε :=
      mul_le_mul_of_nonneg_right hC_div2_ge_two hε_nonneg
    have hdiv :
        (C / 2) * ε ≤ (C / 2) * ε / (base ^ C) :=
      le_div_self (mul_nonneg hC_div2_nonneg hε_nonneg) hbase_pow_pos hbase_pow_le_one
    exact le_trans hmul hdiv

  have h3half :
      2 * (C0 * ε / (base ^ C0)) ≤ (C / 2) * ε / (base ^ C) := by
    have hnonneg_frac : 0 ≤ ε / (base ^ C0) := by
      exact div_nonneg hε_nonneg (le_of_lt hbase_pow_pos0)
    have hstep1 :
        (2 * C0) * (ε / (base ^ C0)) ≤ (C / 2) * (ε / (base ^ C0)) :=
      mul_le_mul_of_nonneg_right hcoeff hnonneg_frac
    have hstep2 : (C / 2) * (ε / (base ^ C0)) ≤ (C / 2) * (ε / (base ^ C)) := by
      have hfrac_le' : ε / (base ^ C0) ≤ ε / (base ^ C) := hfrac_le
      exact mul_le_mul_of_nonneg_left hfrac_le' hC_div2_nonneg
    have hchain : (2 * C0) * (ε / (base ^ C0)) ≤ (C / 2) * (ε / (base ^ C)) :=
      le_trans hstep1 hstep2
    have hrewrite : (2 * C0) * (ε / (base ^ C0)) = 2 * (C0 * (ε / (base ^ C0))) := by ring
    have hL : 2 * (C0 * ε / (base ^ C0)) = 2 * (C0 * (ε / (base ^ C0))) := by
      simp [mul_div_assoc]
    have hR : (C / 2) * ε / (base ^ C) = (C / 2) * (ε / (base ^ C)) := by
      simp [mul_div_assoc]
    simpa [hrewrite, hL, hR] using hchain

  have hsum :
      (2 * ε) + 2 * (C0 * ε / (base ^ C0)) ≤
        (C / 2) * ε / (base ^ C) + (C / 2) * ε / (base ^ C) :=
    add_le_add h2half h3half
  have : (C / 2) * ε / (base ^ C) + (C / 2) * ε / (base ^ C) = C * ε / (base ^ C) := by
    -- Factor `ε/(base^C)` and use `C/2 + C/2 = C`.
    calc
      (C / 2) * ε / (base ^ C) + (C / 2) * ε / (base ^ C) =
          (C / 2) * (ε / (base ^ C)) + (C / 2) * (ε / (base ^ C)) := by
            simp [mul_div_assoc]
      _ = ((C / 2) + (C / 2)) * (ε / (base ^ C)) := by ring
      _ = C * (ε / (base ^ C)) := by simp [add_halves]
      _ = C * ε / (base ^ C) := by simp [mul_div_assoc]
  exact le_trans hsum (le_of_eq this)
end

end Gaussian.RobustBorell
