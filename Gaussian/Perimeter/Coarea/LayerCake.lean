import Mathlib
import Boolean.Polynomial.InfluenceBounds
import Gaussian.NoiseStability.BooleanBridge
import Gaussian.Borell.HalfspaceIndicator
import Gaussian.OU.ViaNoiseOp
import Gaussian.Borell.CrossingCore

/-!
# Layer-cake formulas for the Gaussian `L¹` distance

This file proves the layer-cake identity that extends set-based `L¹` arguments to functions
`f : ℝⁿ → [0,1]` by integrating over superlevel sets.

The pointwise identity is

`|a - b| = ∫ u in (0,1], |1_{u<a} - 1_{u<b}| du` for `a,b ∈ [0,1]`.

Integrating it against the Gaussian measure and applying Fubini gives

`∫ |f-g| dγ = ∫₀¹ γ({f>u} △ {g>u}) du`,

proved for two functions (`gaussianL1Distance'_eq_integral_superlevel_symmDiff`) and for a
function and a set indicator (`gaussianL1Distance'_eq_integral_superlevel_symmDiff_indicator`).
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

noncomputable section

/-! ## Pointwise 1D identity -/

/-- The indicator `1_{u < a}`: equal to `1` if `u < a` and `0` otherwise. As a function of `u`
it is the indicator of `(-∞, a)`; the layer-cake identity integrates it over `u ∈ (0,1]`. -/
def superlevelIndicator (u a : ℝ) : ℝ :=
  if u < a then 1 else 0

lemma superlevelIndicator_eq_indicator (u a : ℝ) :
    superlevelIndicator u a = (Set.indicator (Set.Ioi u) (fun _ => (1 : ℝ)) a) := by
  by_cases h : u < a <;> simp [superlevelIndicator, h, Set.indicator, Set.mem_Ioi]

lemma abs_superlevelIndicator_sub_eq_indicator_Ico
    {a b u : ℝ} (hab : a ≤ b) :
    |superlevelIndicator u a - superlevelIndicator u b| =
      Set.indicator (Set.Ico a b) (fun _ => (1 : ℝ)) u := by
  by_cases hua : u < a
  · have hub : u < b := lt_of_lt_of_le hua hab
    simp [superlevelIndicator, hua, hub, Set.indicator, Set.mem_Ico, hua.not_ge]
  · have hua' : a ≤ u := le_of_not_gt hua
    by_cases hub : u < b
    · -- `a ≤ u < b` case: indicators differ
      simp [superlevelIndicator, hua, Set.indicator, Set.mem_Ico, hua', hub]
    · have hub' : b ≤ u := le_of_not_gt hub
      -- `u ≥ b` case: both indicators are `0`
      simp [superlevelIndicator, hua, hub, Set.indicator, Set.mem_Ico, hua']

lemma abs_sub_eq_integral_superlevelIndicator
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |a - b| = ∫ u in (Set.Ioc (0 : ℝ) 1),
      |superlevelIndicator u a - superlevelIndicator u b| := by
  -- The case `a ≤ b`.
  have h_of_le :
      ∀ {a b : ℝ}, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → a ≤ b →
        |a - b| = ∫ u in Set.Ioc (0 : ℝ) 1, |superlevelIndicator u a - superlevelIndicator u b| := by
    intro a b ha0 ha1 hb0 hb1 hab
    have h_id :
        (fun u => |superlevelIndicator u a - superlevelIndicator u b|) =
          (Set.indicator (Set.Ico a b) (fun _ => (1 : ℝ))) := by
      funext u
      simp [abs_superlevelIndicator_sub_eq_indicator_Ico (u := u) hab]
    have h_integral :
        (∫ u in Set.Ioc (0 : ℝ) 1, |superlevelIndicator u a - superlevelIndicator u b|) =
          (volume.restrict (Set.Ioc (0 : ℝ) 1)).real (Set.Ico a b) := by
      have hs : MeasurableSet (Set.Ico a b) := measurableSet_Ico
      simp [h_id]
    have h_real :
        (volume.restrict (Set.Ioc (0 : ℝ) 1)).real (Set.Ico a b) = b - a := by
      have hs : MeasurableSet (Set.Ico a b) := measurableSet_Ico
      have h_inter :
          (volume.restrict (Set.Ioc (0 : ℝ) 1)).real (Set.Ico a b) =
            volume.real (Set.Ico a b ∩ Set.Ioc (0 : ℝ) 1) := by
        simp only [measurableSet_Ico, measureReal_restrict_apply]
      rw [h_inter]
      by_cases ha : a = 0
      · subst ha
        have hset : Set.Ico (0 : ℝ) b ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioo (0 : ℝ) b := by
          ext u
          constructor <;> intro hu
          · exact ⟨hu.2.1, hu.1.2⟩
          · refine ⟨?_, ?_⟩
            · exact ⟨le_of_lt hu.1, hu.2⟩
            · exact ⟨hu.1, le_trans (le_of_lt hu.2) hb1⟩
        have hb_nonneg : 0 ≤ b := hb0
        simp [hset, hb_nonneg]
      · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
        have hset : Set.Ico a b ∩ Set.Ioc (0 : ℝ) 1 = Set.Ico a b := by
          ext u
          constructor
          · exact fun hu => hu.1
          · intro hu
            refine ⟨hu, ?_⟩
            have hu0 : 0 < u := lt_of_lt_of_le ha_pos hu.1
            have hu1 : u ≤ 1 := le_trans (le_of_lt hu.2) hb1
            exact ⟨hu0, hu1⟩
        have hab' : 0 ≤ b - a := sub_nonneg.2 hab
        simp [hset, hab']
    have hab_abs : |a - b| = b - a := by
      have hsub : a - b ≤ 0 := sub_nonpos.2 hab
      calc
        |a - b| = -(a - b) := abs_of_nonpos hsub
        _ = b - a := by simp
    calc
      |a - b| = b - a := hab_abs
      _ = ∫ u in Set.Ioc (0 : ℝ) 1, |superlevelIndicator u a - superlevelIndicator u b| := by
        symm
        rw [h_integral, h_real]

  rcases le_total a b with hab | hba
  · exact h_of_le ha0 ha1 hb0 hb1 hab
  · -- swap and use symmetry of `abs`
    have hswap := h_of_le hb0 hb1 ha0 ha1 hba
    simpa [abs_sub_comm, abs_sub_comm (superlevelIndicator · a) (superlevelIndicator · b)] using hswap

/-! ## Layer-cake for Gaussian `L¹` -/

/-- The superlevel set `{x | u < f x}`. -/
def superlevelSet (f : (Fin n → ℝ) → ℝ) (u : ℝ) : Set (Fin n → ℝ) :=
  {x | u < f x}

lemma measurableSet_superlevelSet {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) (u : ℝ) :
    MeasurableSet (superlevelSet (n := n) f u) := by
  -- `{x | u < f x}` is the preimage of `(u,∞)` under the measurable map `f`.
  have : superlevelSet (n := n) f u = f ⁻¹' Set.Ioi u := by
    ext x
    simp [superlevelSet, Set.mem_Ioi]
  simpa [this] using hf (measurableSet_Ioi : MeasurableSet (Set.Ioi u))

/--
Specialized layer-cake: distance to an indicator set `B`.

For `f : ℝⁿ → [0,1]` and a measurable set `B`,
`‖f - 1_B‖₁ = ∫₀¹ γ({f>u} △ B) du`.
-/
lemma gaussianL1Distance'_eq_integral_superlevel_symmDiff_indicator
    (f : (Fin n → ℝ) → ℝ) (B : Set (Fin n → ℝ))
    (hf_meas : Measurable f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hB : MeasurableSet B) :
    gaussianL1Distance' n f (gaussianIndicator B) =
      ∫ u in Set.Ioc (0 : ℝ) 1, gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) B) := by
  classical
  simp only [gaussianL1Distance', gaussianIndicator, setIndicator']
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  -- The indicator of `B` as a real function.
  let g : (Fin n → ℝ) → ℝ := fun x => if x ∈ B then (1 : ℝ) else 0

  have hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := by
    intro x
    by_cases hx : x ∈ B <;> simp [g, hx]

  -- Pointwise layer-cake identity at each `x`.
  have h_point :
      ∀ x,
        |f x - g x| =
          ∫ u in Set.Ioc (0 : ℝ) 1, |superlevelIndicator u (f x) - superlevelIndicator u (g x)| := by
    intro x
    exact abs_sub_eq_integral_superlevelIndicator (a := f x) (b := g x)
      (hf01 x).1 (hf01 x).2 (hg01 x).1 (hg01 x).2

  -- Integrability for Fubini: the integrand is bounded by 1.
  let ν : MeasureTheory.Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let F : (Fin n → ℝ) → ℝ → ℝ := fun x u =>
    |superlevelIndicator u (f x) - superlevelIndicator u (g x)|

  have hF_meas : Measurable (fun p : (Fin n → ℝ) × ℝ => F p.1 p.2) := by
    -- measurability of `u < f x` and `u < g x` and of `abs` and subtraction
    have hf' : Measurable fun p : (Fin n → ℝ) × ℝ => f p.1 := hf_meas.comp measurable_fst
    have hg' : Measurable fun p : (Fin n → ℝ) × ℝ => g p.1 := by
      have : Measurable g := by
        -- indicator of a measurable set is measurable
        change Measurable (B.indicator (fun _ : Fin n → ℝ => (1 : ℝ)))
        exact measurable_const.indicator hB
      exact this.comp measurable_fst
    have hu : Measurable fun p : (Fin n → ℝ) × ℝ => p.2 := measurable_snd
    have hsupl :
        Measurable fun p : (Fin n → ℝ) × ℝ => superlevelIndicator p.2 (f p.1) := by
      -- `if u < f x then 1 else 0`
      have hpred : MeasurableSet {p : (Fin n → ℝ) × ℝ | p.2 < f p.1} := by
        simpa using (hu.lt hf')
      simpa [superlevelIndicator] using (measurable_const.ite hpred measurable_const)
    have hsupr :
        Measurable fun p : (Fin n → ℝ) × ℝ => superlevelIndicator p.2 (g p.1) := by
      have hpred : MeasurableSet {p : (Fin n → ℝ) × ℝ | p.2 < g p.1} := by
        simpa using (hu.lt hg')
      simpa [superlevelIndicator] using (measurable_const.ite hpred measurable_const)
    simpa [F, Real.norm_eq_abs] using (hsupl.sub hsupr).abs

  have hF_int : MeasureTheory.Integrable (fun p : (Fin n → ℝ) × ℝ => F p.1 p.2) (γn.prod ν) := by
    refine MeasureTheory.Integrable.of_bound (C := (1 : ℝ)) ?_ ?_
    · exact hF_meas.aestronglyMeasurable
    · refine Filter.Eventually.of_forall ?_
      intro p
      have h0 : 0 ≤ F p.1 p.2 := abs_nonneg _
      -- `superlevelIndicator` takes values in `{0,1}`
      have hle : F p.1 p.2 ≤ 1 := by
        dsimp [F, superlevelIndicator]
        by_cases hfa : p.2 < f p.1 <;> by_cases hgb : p.2 < g p.1 <;> simp [hfa, hgb]
      simpa [Real.norm_eq_abs, abs_of_nonneg h0] using hle

  -- Swap integrals (Fubini) and rewrite using the pointwise identity.
  have h_swap :
      (∫ x, |f x - g x| ∂γn) =
        ∫ u, (∫ x, F x u ∂γn) ∂ν := by
    -- First replace `|f-g|` by the inner integral pointwise.
    have h1 :
        (∫ x, |f x - g x| ∂γn) =
          ∫ x, (∫ u, F x u ∂ν) ∂γn := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with x
      -- rewrite the set integral `∫ u in Ioc 0 1` as an integral w.r.t. `ν`
      simpa [ν, F] using (h_point x)
    -- Fubini: swap `∫x ∫u` into `∫u ∫x`.
    have h2 :
        (∫ x, (∫ u, F x u ∂ν) ∂γn) =
          ∫ u, (∫ x, F x u ∂γn) ∂ν := by
      simpa [MeasureTheory.integral_prod] using (MeasureTheory.integral_integral_swap (μ := γn) (ν := ν)
        (f := fun x u => F x u) hF_int)
    simpa [h1] using h2

  -- Identify the inner integral `∫ x, F x u` as the Gaussian measure of a symmetric difference,
  -- for almost every `u` (the only exceptional point is `u = 1`).
  have h_ae_u : ∀ᵐ u ∂ν, u ≠ (1 : ℝ) := by
    -- On the restricted measure, `{u | u = 1}` has measure zero.
    have : ν {u : ℝ | u = (1 : ℝ)} = 0 := by
      simp [ν]
    simp [MeasureTheory.ae_iff]

  have h_inner :
      (fun u => ∫ x, F x u ∂γn) =ᵐ[ν]
        fun u => gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) B) := by
    have h_mem : ∀ᵐ u ∂ν, u ∈ Set.Ioc (0 : ℝ) 1 := by
      simpa [ν] using (MeasureTheory.ae_restrict_mem (μ := volume)
        (s := Set.Ioc (0 : ℝ) 1) (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) 1)))
    filter_upwards [h_ae_u, h_mem] with u hu1 hu_mem
    have hu0 : 0 < u := hu_mem.1
    have hu_le1 : u ≤ (1 : ℝ) := hu_mem.2
    have hu_lt1 : u < (1 : ℝ) := lt_of_le_of_ne hu_le1 hu1

    -- Pointwise, `superlevelIndicator u (g x) = g x` for `0 < u < 1`.
    have h_g_simpl : ∀ x, superlevelIndicator u (g x) = g x := by
      intro x
      by_cases hx : x ∈ B
      · simp [g, hx, superlevelIndicator, hu_lt1]
      · have : ¬ u < (0 : ℝ) := not_lt.mpr (le_of_lt hu0)
        simp [g, hx, superlevelIndicator, this]

    -- Now rewrite the integrand as the indicator of the symmetric difference.
    have h_integrand :
        (fun x => F x u) = (fun x => (symmDiff (superlevelSet (n := n) f u) B).indicator (fun _ => (1 : ℝ)) x) := by
      funext x
      by_cases hxB : x ∈ B
      · -- On `B`, `g x = 1` and `superlevelIndicator u (g x) = 1` since `u < 1`.
        by_cases hxf : u < f x
        · simp [F, g, hxB, superlevelIndicator, hxf, hu_lt1, superlevelSet, symmDiff, Set.mem_sdiff,
            Set.mem_union, Set.indicator]
        · simp [F, g, hxB, superlevelIndicator, hxf, hu_lt1, superlevelSet, symmDiff, Set.mem_sdiff,
            Set.mem_union, Set.indicator]
      · -- Off `B`, `g x = 0` and `superlevelIndicator u 0 = 0` since `0 < u`.
        have hu0' : ¬ u < (0 : ℝ) := not_lt.mpr (le_of_lt hu0)
        by_cases hxf : u < f x
        · simp [F, g, hxB, superlevelIndicator, hxf, hu0', superlevelSet, symmDiff, Set.mem_sdiff,
            Set.mem_union, Set.indicator]
        · simp [F, g, hxB, superlevelIndicator, hxf, hu0', superlevelSet, symmDiff, Set.mem_sdiff,
            Set.mem_union, Set.indicator]

    -- Integrate and use `integral_indicator_one`.
    have hmeasA : MeasurableSet (superlevelSet (n := n) f u) :=
      measurableSet_superlevelSet (n := n) hf_meas u
    have hmeasSymm : MeasurableSet (symmDiff (superlevelSet (n := n) f u) B) :=
      (hmeasA.diff hB).union (hB.diff hmeasA)
    have h_eval :
        (∫ x, F x u ∂γn) = gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) B) := by
      -- `∫ 1_{S} = μ.real S`
      have h_ind :
          (∫ x, (symmDiff (superlevelSet (n := n) f u) B).indicator (fun _ => (1 : ℝ)) x ∂γn) =
            γn.real (symmDiff (superlevelSet (n := n) f u) B) := by
        change
          (∫ x, (symmDiff (superlevelSet (n := n) f u) B).indicator
            (1 : (Fin n → ℝ) → ℝ) x ∂γn) =
              γn.real (symmDiff (superlevelSet (n := n) f u) B)
        exact MeasureTheory.integral_indicator_one (μ := γn) hmeasSymm
      -- `gaussianMeasure'` is `toReal`, i.e. `μ.real`.
      simpa [h_integrand, gaussianMeasure', γn, MeasureTheory.measureReal_def] using h_ind
    exact h_eval

  have h_final :
      (∫ x, |f x - g x| ∂γn) =
        ∫ u in Set.Ioc (0 : ℝ) 1, gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) B) := by
    have :
        (∫ u, (∫ x, F x u ∂γn) ∂ν) =
          ∫ u, gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) B) ∂ν := by
      exact MeasureTheory.integral_congr_ae h_inner
    simpa [ν, h_swap] using this

  simp [g, γn, h_final]

/--
Layer-cake for two bounded functions.

For measurable `f,g : ℝⁿ → [0,1]`,

`∫ |f-g| dγ = ∫₀¹ γ({f>u} △ {g>u}) du`.
-/
lemma gaussianL1Distance'_eq_integral_superlevel_symmDiff
    (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    gaussianL1Distance' n f g =
      ∫ u in Set.Ioc (0 : ℝ) 1,
        gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) (superlevelSet (n := n) g u)) := by
  classical
  simp only [gaussianL1Distance']
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let ν : MeasureTheory.Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

  -- Pointwise layer-cake identity at each `x`.
  have h_point :
      ∀ x,
        |f x - g x| =
          ∫ u in Set.Ioc (0 : ℝ) 1, |superlevelIndicator u (f x) - superlevelIndicator u (g x)| := by
    intro x
    exact abs_sub_eq_integral_superlevelIndicator (a := f x) (b := g x)
      (hf01 x).1 (hf01 x).2 (hg01 x).1 (hg01 x).2

  -- Product-space integrand.
  let F : (Fin n → ℝ) → ℝ → ℝ := fun x u =>
    |superlevelIndicator u (f x) - superlevelIndicator u (g x)|

  have hF_meas : Measurable (fun p : (Fin n → ℝ) × ℝ => F p.1 p.2) := by
    have hf' : Measurable fun p : (Fin n → ℝ) × ℝ => f p.1 := hf_meas.comp measurable_fst
    have hg' : Measurable fun p : (Fin n → ℝ) × ℝ => g p.1 := hg_meas.comp measurable_fst
    have hu : Measurable fun p : (Fin n → ℝ) × ℝ => p.2 := measurable_snd
    have hsupl :
        Measurable fun p : (Fin n → ℝ) × ℝ => superlevelIndicator p.2 (f p.1) := by
      have hpred : MeasurableSet {p : (Fin n → ℝ) × ℝ | p.2 < f p.1} := by
        simpa using (hu.lt hf')
      simpa [superlevelIndicator] using (measurable_const.ite hpred measurable_const)
    have hsupr :
        Measurable fun p : (Fin n → ℝ) × ℝ => superlevelIndicator p.2 (g p.1) := by
      have hpred : MeasurableSet {p : (Fin n → ℝ) × ℝ | p.2 < g p.1} := by
        simpa using (hu.lt hg')
      simpa [superlevelIndicator] using (measurable_const.ite hpred measurable_const)
    simpa [F, Real.norm_eq_abs] using (hsupl.sub hsupr).abs

  have hF_int :
      MeasureTheory.Integrable (fun p : (Fin n → ℝ) × ℝ => F p.1 p.2) (γn.prod ν) := by
    refine MeasureTheory.Integrable.of_bound (C := (1 : ℝ)) ?_ ?_
    · exact hF_meas.aestronglyMeasurable
    · refine Filter.Eventually.of_forall ?_
      intro p
      have h0 : 0 ≤ F p.1 p.2 := abs_nonneg _
      have hle : F p.1 p.2 ≤ 1 := by
        dsimp [F, superlevelIndicator]
        by_cases hfa : p.2 < f p.1 <;> by_cases hgb : p.2 < g p.1 <;> simp [hfa, hgb]
      simpa [Real.norm_eq_abs, abs_of_nonneg h0] using hle

  -- Swap integrals (Fubini).
  have h_swap :
      (∫ x : Fin n → ℝ, |f x - g x| ∂γn) =
        ∫ u : ℝ, (∫ x : Fin n → ℝ, F x u ∂γn) ∂ν := by
    have h1 :
        (∫ x : Fin n → ℝ, |f x - g x| ∂γn) =
          ∫ x : Fin n → ℝ, (∫ u : ℝ, F x u ∂ν) ∂γn := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with x
      simpa [ν, F] using (h_point x)
    have h2 :
        (∫ x : Fin n → ℝ, (∫ u : ℝ, F x u ∂ν) ∂γn) =
          ∫ u : ℝ, (∫ x : Fin n → ℝ, F x u ∂γn) ∂ν := by
      simpa [MeasureTheory.integral_prod] using
        (MeasureTheory.integral_integral_swap (μ := γn) (ν := ν) (f := fun x u => F x u) hF_int)
    simpa [h1] using h2

  -- Identify the inner integral as symmetric-difference measure.
  have h_inner :
      (fun u : ℝ => ∫ x : Fin n → ℝ, F x u ∂γn) =
        fun u : ℝ => gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) (superlevelSet (n := n) g u)) := by
    funext u
    have hAu_meas : MeasurableSet (superlevelSet (n := n) f u) :=
      measurableSet_superlevelSet (n := n) hf_meas u
    have hBu_meas : MeasurableSet (superlevelSet (n := n) g u) :=
      measurableSet_superlevelSet (n := n) hg_meas u
    have hSymm_meas :
        MeasurableSet (symmDiff (superlevelSet (n := n) f u) (superlevelSet (n := n) g u)) :=
      (hAu_meas.diff hBu_meas).union (hBu_meas.diff hAu_meas)
    have h_integrand :
        (fun x : Fin n → ℝ => F x u) =
          fun x : Fin n → ℝ =>
            (symmDiff (superlevelSet (n := n) f u) (superlevelSet (n := n) g u)).indicator
              (fun _ : Fin n → ℝ => (1 : ℝ)) x := by
      funext x
      by_cases hfux : u < f x <;> by_cases hgux : u < g x <;>
        simp [F, superlevelIndicator, superlevelSet, symmDiff, Set.mem_sdiff, Set.mem_union, hfux, hgux,
          Set.indicator]
    have h_ind :
        (∫ x : Fin n → ℝ,
            (symmDiff (superlevelSet (n := n) f u) (superlevelSet (n := n) g u)).indicator
              (fun _ : Fin n → ℝ => (1 : ℝ)) x ∂γn) =
          γn.real (symmDiff (superlevelSet (n := n) f u) (superlevelSet (n := n) g u)) := by
      change
        (∫ x : Fin n → ℝ,
            (symmDiff (superlevelSet (n := n) f u) (superlevelSet (n := n) g u)).indicator
              (1 : (Fin n → ℝ) → ℝ) x ∂γn) =
          γn.real (symmDiff (superlevelSet (n := n) f u) (superlevelSet (n := n) g u))
      exact MeasureTheory.integral_indicator_one (μ := γn) hSymm_meas
    -- `gaussianMeasure'` is `toReal`, i.e. `μ.real`.
    simpa [h_integrand, gaussianMeasure', γn, MeasureTheory.measureReal_def] using h_ind

  have hν :
      (∫ u : ℝ, (∫ x : Fin n → ℝ, F x u ∂γn) ∂ν) =
        ∫ u in Set.Ioc (0 : ℝ) 1, (∫ x : Fin n → ℝ, F x u ∂γn) := by
    dsimp only [ν]

  calc
    (∫ x : Fin n → ℝ, |f x - g x| ∂γn)
        = ∫ u : ℝ, (∫ x : Fin n → ℝ, F x u ∂γn) ∂ν := h_swap
    _ = ∫ u in Set.Ioc (0 : ℝ) 1, (∫ x : Fin n → ℝ, F x u ∂γn) := by
          exact hν
    _ = ∫ u in Set.Ioc (0 : ℝ) 1,
          gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) (superlevelSet (n := n) g u)) := by
          simp [h_inner]

end

end Gaussian
