import Gaussian.RobustBorell.Epigraph.Reduction
import Gaussian.RobustBorell.TimeReversal.HalfspaceNormalize
import Gaussian.CDF.Basic
import Gaussian.RobustBorell.Epigraph.PerLevelL2FromSymmDiff
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Epigraph argument: the head coefficient must be negative

The epigraph argument applies a robust set theorem in dimension `n+1` to the epigraph set

`E(f) = {y : ℝⁿ⁺¹ | y 0 ≤ Φ⁻¹(f(tail y))}`.

To convert an approximating halfspace `H = {y | ⟨w,y⟩ ≥ c}` into a model `Φ(affine)`, we need
`w 0 < 0`, so that the inequality can be solved for the head coordinate `y 0`.

This file proves a geometric criterion (`head_coeff_neg_of_epigraph_symmDiff_small`): if `f`
takes values in `[ε0, 1 - ε0]` and `γ(E(f) △ H) ≤ ε < ε0`, then `w 0 < 0`.

The proof is a fiber argument under the splitting `γⁿ⁺¹ = γ1 × γⁿ`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "γ1" =>
  (ProbabilityTheory.gaussianReal 0 1)

local notation3 "γn" =>
  (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

local notation3 "γn1" =>
  (MeasureTheory.Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.gaussianReal 0 1))

namespace OneFunc

/-- The measurable equivalence `ℝ × ℝⁿ ≃ ℝⁿ⁺¹`, `(z, x) ↦ (z, x₁, …, xₙ)`, inserting `z` as the
head coordinate `0`. -/
def e :
    (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n + 1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm

lemma e_apply_zero (p : ℝ × (Fin n → ℝ)) :
    e (n := n) p 0 = p.1 := by
  simp [e]

lemma e_apply_succ (p : ℝ × (Fin n → ℝ)) (i : Fin n) :
    e (n := n) p (Fin.succ i) = p.2 i := by
  simp [e]

lemma tail0_e (p : ℝ × (Fin n → ℝ)) :
    tail0 (n := n) (e (n := n) p) = p.2 := by
  funext i
  simp [tail0, e]

lemma mem_epigraphSet_e_iff
    (f : (Fin n → ℝ) → ℝ) (p : ℝ × (Fin n → ℝ)) :
    e (n := n) p ∈ epigraphSet (n := n) f ↔ p.1 ≤ stdNormalQuantile (f p.2) := by
  simp [epigraphSet, tail0_e (n := n) p, e_apply_zero (n := n) p]

lemma mem_halfspaceSet_e_iff
    (w : Fin (n + 1) → ℝ) (c : ℝ) (p : ℝ × (Fin n → ℝ)) :
    e (n := n) p ∈ halfspaceSet (n := n + 1) w c ↔
      w 0 * p.1 + (∑ i : Fin n, w (Fin.succ i) * p.2 i) ≥ c := by
  have hs :
      (∑ j : Fin (n + 1), w j * e (n := n) p j) =
        w 0 * p.1 + ∑ i : Fin n, w (Fin.succ i) * p.2 i := by
    simp [Fin.sum_univ_succ, e_apply_zero (n := n), e_apply_succ (n := n)]
  simp [halfspaceSet, hs]

/-- The fiber over `x ∈ ℝⁿ` of `E(f) △ H` for the halfspace `H = halfspaceSet w c`: the set of
`z ∈ ℝ` with `(z, x) ∈ E(f) △ H`. -/
def sectionSet
    (f : (Fin n → ℝ) → ℝ) (w : Fin (n + 1) → ℝ) (c : ℝ) (x : Fin n → ℝ) :
    Set ℝ :=
  {z : ℝ | e (n := n) (z, x) ∈ symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)}

lemma toReal_Iic_eq_cdf (q : ℝ) :
    (γ1 (Set.Iic q)).toReal = stdNormalCDF q := by
  unfold stdNormalCDF
  simp only [ProbabilityTheory.cdf_eq_real, MeasureTheory.Measure.real]

lemma div_ineq_iff (hw0_pos : 0 < w) (z c S : ℝ) :
    (w * z + S ≥ c) ↔ z ≥ (c - S) / w := by
  constructor
  · intro h
    have hwz : w * z ≥ c - S := by linarith
    have : z ≥ (c - S) / w := by
      have hne : w ≠ 0 := ne_of_gt hw0_pos
      have : (c - S) / w ≤ z := by
        rw [div_le_iff₀ hw0_pos]
        linarith
      exact this
    exact this
  · intro h
    have hne : w ≠ 0 := ne_of_gt hw0_pos
    have : w * z ≥ c - S := by
      have := (div_le_iff₀ hw0_pos).mp h
      linarith
    linarith

/-- The distance `min u (1 - u)` of `u` from the endpoints of `[0, 1]`. -/
def min01 (u : ℝ) : ℝ := min u (1 - u)

lemma min01_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ min01 u := by
  unfold min01
  exact le_min hu0 (sub_nonneg.2 hu1)

private lemma toReal_Ioi_eq_one_sub_cdf (q : ℝ) :
    (γ1 (Set.Ioi q)).toReal = 1 - stdNormalCDF q := by
  exact stdNormalCDF_Ioi q

/-- If `f : ℝⁿ → (0,1)` and `w 0 ≥ 0`, then every fiber of `E(f) △ H` has `γ1`-measure at least
`min (f x) (1 - f x)`. -/
lemma sectionSet_lower_bound_min
    (f : (Fin n → ℝ) → ℝ)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (hw0 : 0 ≤ w 0) :
    ∀ x : Fin n → ℝ,
      min01 (f x) ≤ (γ1 (sectionSet (n := n) f w c x)).toReal := by
  intro x
  set q : ℝ := stdNormalQuantile (f x) with hq
  have hx01 : 0 < f x ∧ f x < 1 := hf_strict x
  have hq_spec : stdNormalCDF q = f x := by
    simpa [q, hq] using stdNormalQuantile_spec (f x) hx01.1 hx01.2

  have hIic : (γ1 (Set.Iic q)).toReal = stdNormalCDF q := toReal_Iic_eq_cdf q
  have hIoi : (γ1 (Set.Ioi q)).toReal = 1 - stdNormalCDF q := toReal_Ioi_eq_one_sub_cdf q

  set S : ℝ := ∑ i : Fin n, w (Fin.succ i) * x i with hS

  by_cases hw0' : w 0 = 0
  · have hH : ∀ z : ℝ,
        e (n := n) (z, x) ∈ halfspaceSet (n := n + 1) w c ↔ S ≥ c := by
      intro z
      have : w 0 * z + S = S := by simp [hw0']
      simp [mem_halfspaceSet_e_iff, S, this]

    by_cases hSc : S ≥ c
    · have hsub : Set.Ioi q ⊆ sectionSet (n := n) f w c x := by
        intro z hz
        have hzq : ¬ z ≤ q := not_le_of_gt hz
        have hE : ¬ (e (n := n) (z, x) ∈ epigraphSet (n := n) f) := by
          have : ¬ z ≤ stdNormalQuantile (f x) := by simpa [q, hq] using hzq
          simpa [mem_epigraphSet_e_iff, q, hq] using this
        have hH' : e (n := n) (z, x) ∈ halfspaceSet (n := n + 1) w c := by
          simp [hH z, hSc]
        exact Set.mem_symmDiff.mpr (Or.inr ⟨hH', hE⟩)
      have hmin_le : min01 (f x) ≤ 1 - f x := by
        unfold min01
        exact min_le_right _ _
      have : min01 (f x) ≤ (γ1 (Set.Ioi q)).toReal := by
        simpa [hIoi, hq_spec] using hmin_le
      exact le_trans this (ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _)
        (MeasureTheory.measure_mono hsub))
    · have hsub : Set.Iic q ⊆ sectionSet (n := n) f w c x := by
        intro z hz
        have hE : e (n := n) (z, x) ∈ epigraphSet (n := n) f := by
          have : z ≤ stdNormalQuantile (f x) := by simpa [q, hq] using hz
          simpa [mem_epigraphSet_e_iff] using this
        have hH' : ¬ (e (n := n) (z, x) ∈ halfspaceSet (n := n + 1) w c) := by
          simp [hH z, hSc]
        exact Set.mem_symmDiff.mpr (Or.inl ⟨hE, hH'⟩)
      have hmin_le : min01 (f x) ≤ f x := by
        unfold min01
        exact min_le_left _ _
      have : min01 (f x) ≤ (γ1 (Set.Iic q)).toReal := by
        simpa [hIic, hq_spec] using hmin_le
      exact le_trans this (ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _)
        (MeasureTheory.measure_mono hsub))
  · have hw0_pos : 0 < w 0 := lt_of_le_of_ne hw0 (Ne.symm hw0')
    set t : ℝ := (c - S) / (w 0) with ht
    have hH : ∀ z : ℝ,
        e (n := n) (z, x) ∈ halfspaceSet (n := n + 1) w c ↔ z ≥ t := by
      intro z
      have hlin : (w 0 * z + S ≥ c) ↔ z ≥ (c - S) / (w 0) := div_ineq_iff hw0_pos z c S
      simp [mem_halfspaceSet_e_iff, S, t, ht, hlin]

    by_cases htq : t ≤ q
    · have hsub : Set.Ioi q ⊆ sectionSet (n := n) f w c x := by
        intro z hz
        have hzq : ¬ z ≤ q := not_le_of_gt hz
        have hE : ¬ (e (n := n) (z, x) ∈ epigraphSet (n := n) f) := by
          have : ¬ z ≤ stdNormalQuantile (f x) := by simpa [q, hq] using hzq
          simpa [mem_epigraphSet_e_iff] using this
        have hH' : e (n := n) (z, x) ∈ halfspaceSet (n := n + 1) w c := by
          have : z ≥ t := le_trans htq (le_of_lt hz)
          simp [hH z, this]
        exact Set.mem_symmDiff.mpr (Or.inr ⟨hH', hE⟩)
      have hmin_le : min01 (f x) ≤ 1 - f x := by
        unfold min01
        exact min_le_right _ _
      have : min01 (f x) ≤ (γ1 (Set.Ioi q)).toReal := by
        simpa [hIoi, hq_spec] using hmin_le
      exact le_trans this (ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _)
        (MeasureTheory.measure_mono hsub))
    · have htq' : q < t := lt_of_not_ge htq
      have hsub : Set.Iic q ⊆ sectionSet (n := n) f w c x := by
        intro z hz
        have hzq : z ≤ q := hz
        have hE : e (n := n) (z, x) ∈ epigraphSet (n := n) f := by
          have : z ≤ stdNormalQuantile (f x) := by simpa [q, hq] using hzq
          simpa [mem_epigraphSet_e_iff] using this
        have hH' : ¬ (e (n := n) (z, x) ∈ halfspaceSet (n := n + 1) w c) := by
          have : ¬ z ≥ t := not_le_of_gt (lt_of_le_of_lt hzq htq')
          simp [hH z, this]
        exact Set.mem_symmDiff.mpr (Or.inl ⟨hE, hH'⟩)
      have hmin_le : min01 (f x) ≤ f x := by
        unfold min01
        exact min_le_left _ _
      have : min01 (f x) ≤ (γ1 (Set.Iic q)).toReal := by
        simpa [hIic, hq_spec] using hmin_le
      exact le_trans this (ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _)
        (MeasureTheory.measure_mono hsub))

private lemma sectionSet_lower_bound
    (ε0 : ℝ) (hε0_pos : 0 < ε0)
    (f : (Fin n → ℝ) → ℝ)
    (hf_interior : ∀ x, ε0 ≤ f x ∧ f x ≤ 1 - ε0)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (hw0 : 0 ≤ w 0) :
    ∀ x : Fin n → ℝ,
      ε0 ≤ (γ1 (sectionSet (n := n) f w c x)).toReal := by
  intro x
  have hf_strict : ∀ y : Fin n → ℝ, 0 < f y ∧ f y < 1 := by
    intro y
    have hy := hf_interior y
    refine ⟨lt_of_lt_of_le hε0_pos hy.1, ?_⟩
    have : 1 - ε0 < 1 := by linarith [hε0_pos]
    exact lt_of_le_of_lt hy.2 this
  have hε_min : ε0 ≤ min01 (f x) := by
    have hx := hf_interior x
    have hx_right : ε0 ≤ 1 - f x := by linarith [hx.2]
    unfold min01
    exact le_min hx.1 hx_right
  exact le_trans hε_min
    (sectionSet_lower_bound_min (n := n) (f := f) hf_strict (w := w) (c := c) hw0 x)

/--
If `f` is uniformly bounded away from `0` and `1` by `ε0`, then any halfspace which is closer than
`ε0` (in Gaussian symmetric difference) to the epigraph set `E(f)` must have negative head
coefficient.
-/
theorem head_coeff_neg_of_epigraph_symmDiff_small
    (ε0 : ℝ) (hε0_pos : 0 < ε0)
    (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f)
    (hf_interior : ∀ x, ε0 ≤ f x ∧ f x ≤ 1 - ε0)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (ε : ℝ) (hε : ε < ε0)
    (hclose :
      gaussianMeasure' (n + 1)
        (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤ ε) :
    w 0 < 0 := by
  classical
  by_contra hw0neg
  have hw0 : 0 ≤ w 0 := le_of_not_gt hw0neg

  -- Use the lower bound on section measure
  have hsec_bound := sectionSet_lower_bound (n := n) (ε0 := ε0) hε0_pos (f := f)
    hf_interior (w := w) (c := c) hw0

  -- The set `A = E(f) △ H` has measure at least `ε0`, by Fubini.

  -- Change variables to split γⁿ⁺¹ = γ1 × γⁿ
  have hmp :
      MeasureTheory.MeasurePreserving (e (n := n)) (MeasureTheory.Measure.prod γ1 γn) γn1 := by
    simpa [e, MeasureTheory.Measure.prod] using
      (MeasureTheory.measurePreserving_piFinSuccAbove (μ := fun _ : Fin (n + 1) => γ1)
        (i := (0 : Fin (n + 1)))).symm

  let A := symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)
  have hA_meas : MeasurableSet A := by
    have hE : MeasurableSet (epigraphSet (n := n) f) :=
      measurableSet_epigraphSet (n := n) (f := f) hf_meas
    have hH : MeasurableSet (halfspaceSet (n := n + 1) w c) := by
      classical
      have hterm : ∀ i : Fin (n + 1), Measurable fun y : Fin (n + 1) → ℝ => w i * y i :=
        fun i => (measurable_const.mul (measurable_pi_apply i))
      have hsum : Measurable fun y : Fin (n + 1) → ℝ => ∑ i : Fin (n + 1), w i * y i := by
        classical
        refine Finset.induction_on (s := (Finset.univ : Finset (Fin (n + 1)))) ?_ ?_
        · simp
        · intro i s his hmeas
          simp only [Finset.sum_insert his]
          exact (hterm i).add hmeas
      simp only [halfspaceSet, ge_iff_le]
      exact measurableSet_le measurable_const hsum
    simp only [A, symmDiff]
    exact (hE.diff hH).union (hH.diff hE)

  -- γn1(A) = (γ1 × γn)(e⁻¹'A) by measure-preserving
  have hA_eq : γn1 A = (MeasureTheory.Measure.prod γ1 γn) (e (n := n) ⁻¹' A) := by
    exact (hmp.measure_preimage hA_meas.nullMeasurableSet).symm

  -- The section at x is exactly {z | e(z,x) ∈ A} = sectionSet f w c x
  have hsec_eq_fiber : ∀ x : Fin n → ℝ,
      (fun z => (z, x)) ⁻¹' (e (n := n) ⁻¹' A) = sectionSet (n := n) f w c x := by
    intro x
    ext z
    simp only [Set.mem_preimage, sectionSet, Set.mem_ofPred_eq, A]

  -- Fubini: (γ1 × γn)(e⁻¹'A) = ∫ γ1(section_x) dγn(x), and each section has measure ≥ ε0,
  -- so the integral is ≥ ε0.
  have hA_ge : ε0 ≤ (γn1 A).toReal := by
    rw [hA_eq]

    -- Show the preimage is measurable
    have hpre_meas : MeasurableSet (e (n := n) ⁻¹' A) :=
      (e (n := n)).measurable hA_meas

    -- Use Fubini decomposition
    -- `prod_apply_symm` integrates over the second component `y : Fin n → ℝ` the `γ1`-measure
    -- of the fiber `(fun x => (x, y)) ⁻¹' _`.
    have hfub := MeasureTheory.Measure.prod_apply_symm (μ := γ1) (ν := γn)
      (s := e (n := n) ⁻¹' A) hpre_meas

    rw [hfub]

    -- Lower bound the lintegral (using matching variable names from hfub)
    have hlower : ENNReal.ofReal ε0 ≤
        ∫⁻ y : Fin n → ℝ, γ1 ((fun x => (x, y)) ⁻¹' (e (n := n) ⁻¹' A)) ∂γn := by
      have hconst : (∫⁻ _y : Fin n → ℝ, ENNReal.ofReal ε0 ∂γn) = ENNReal.ofReal ε0 := by
        simp only [MeasureTheory.lintegral_const, MeasureTheory.measure_univ,
          IsProbabilityMeasure.measure_univ, mul_one]
      rw [← hconst]
      apply MeasureTheory.lintegral_mono
      intro y
      -- γ1(section_y) ≥ ε0
      have hbound := hsec_bound y
      have hne_top : γ1 ((fun x => (x, y)) ⁻¹' (e (n := n) ⁻¹' A)) ≠ ⊤ :=
        MeasureTheory.measure_ne_top _ _
      have heq : (fun x => (x, y)) ⁻¹' (e (n := n) ⁻¹' A) = sectionSet (n := n) f w c y := by
        ext z
        simp only [Set.mem_preimage, sectionSet, Set.mem_ofPred_eq, A]
      show ENNReal.ofReal ε0 ≤ γ1 ((fun x => (x, y)) ⁻¹' (e (n := n) ⁻¹' A))
      rw [heq]
      rw [heq] at hne_top
      rw [← ENNReal.ofReal_toReal hne_top]
      exact ENNReal.ofReal_le_ofReal hbound

    -- Convert to toReal
    have hne_top : (∫⁻ y : Fin n → ℝ, γ1 ((fun x => (x, y)) ⁻¹' (e (n := n) ⁻¹' A)) ∂γn) ≠ ⊤ := by
      have hprod_ne_top : (MeasureTheory.Measure.prod γ1 γn) (e (n := n) ⁻¹' A) ≠ ⊤ :=
        MeasureTheory.measure_ne_top _ _
      rw [hfub] at hprod_ne_top
      exact hprod_ne_top
    calc ε0 = (ENNReal.ofReal ε0).toReal := by simp [ENNReal.toReal_ofReal (le_of_lt hε0_pos)]
      _ ≤ (∫⁻ y : Fin n → ℝ, γ1 ((fun x => (x, y)) ⁻¹' (e (n := n) ⁻¹' A)) ∂γn).toReal :=
          ENNReal.toReal_mono hne_top hlower

  have hA_ge' : ε0 ≤ gaussianMeasure' (n + 1) A := by
    simp only [gaussianMeasure', A]
    exact hA_ge

  have hle : gaussianMeasure' (n + 1) A ≤ ε := hclose
  have : gaussianMeasure' (n + 1) A < ε0 := lt_of_le_of_lt hle hε
  simp only [A] at this hA_ge'
  exact (not_le_of_gt this) hA_ge'

end OneFunc

end

end Gaussian.RobustBorell
