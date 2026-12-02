import Gaussian.RobustBorell.TimeReversal.Crossflow.Facts
import Gaussian.RobustBorell.TimeReversal.Crossflow.IndicatorBounds

/-!
# Cross-flow lower bound for a halfspace

For a halfspace `B = {x | ⟪a, x⟫ ≥ b}` and a measurable set `A`, this file proves
`crossflow_lower_bound`: after Ornstein–Uhlenbeck time `t`, the images of `1_{A \ B}` and
`1_{B \ A}` stay `L¹`-separated by `min (c S² / D) (S / 8)`, where `S = γ(A △ B)` and
`D = √(e^{2t} - 1)`. The proof combines the halfspace mass-transport bounds with the pointwise
cross-flow estimate for `min (P_t f) (P_t g)`.
-/

open Finset

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- Cross-flow lower bound: for a halfspace `B = {x | ⟪a, x⟫ ≥ b}` with `a ≠ 0`, a measurable
set `A` and `t > 0`, there is `c ≥ 1/64` with
`‖P_t 1_{A \ B} - P_t 1_{B \ A}‖₁ ≥ min (c S² / √(e^{2t} - 1)) (S / 8)`, where
`S = γ(A \ B) + γ(B \ A)`. -/
lemma crossflow_lower_bound (a : Fin n → ℝ) (b : ℝ)
    (A : Set (Fin n → ℝ)) (B : Set (Fin n → ℝ))
    (ha : a ≠ 0)
    (hA_meas : MeasurableSet A)
    (hB_eq : B = { x | ∑ i, a i * x i ≥ b })
    (t : ℝ) (ht : 0 < t) :
    ∃ (c : ℝ), 0 < c ∧ c ≥ 1/64 ∧
    l1Dist (ornsteinUhlenbeck' n t (gaussianIndicator (A \ B)))
           (ornsteinUhlenbeck' n t (gaussianIndicator (B \ A))) ≥
    min (c * (gaussianMeasure' n (A \ B) + gaussianMeasure' n (B \ A))^2 /
         Real.sqrt (Real.exp (2*t) - 1))
        ((1/8) * (gaussianMeasure' n (A \ B) + gaussianMeasure' n (B \ A))) := by
  /-
  Proof outline.

  Let f := 1_{A∖B} (supported on Bᶜ) and g := 1_{B∖A} (supported on B), with
  E_f := E[f] = γ(A ∖ B), E_g := E[g] = γ(B ∖ A) and S := E_f + E_g = γ(A △ B).
  Let D := √(e^{2t} - 1), and let B' = {⟨a,x⟩ ≥ e^{-t} b} be the shifted halfspace.
  After normalizing `a` to a unit vector:

  1. Mass transport. `halfspace_mass_transport_bound` for f, and
     `halfspace_mass_transport_bound_complement` for a modification g' of g that vanishes on
     the hyperplane {⟨a,x⟩ = b} (a Gaussian-null set), give
       E[(P_t f) · 1_{B'}] ≤ max((1/2)E_f - c₁·E_f²/D, (3/8)E_f),
       E[(P_t g) · 1_{B'ᶜ}] ≤ max((1/2)E_g - c₂·E_g²/D, (3/8)E_g),
     with c₁, c₂ ≥ 1/32.
  2. Crossflow. Since |u - v| = u + v - 2 min(u, v) and P_t preserves means,
       δ := E|P_t f - P_t g| = S - 2 E[min(P_t f, P_t g)],
     and pointwise min(P_t f, P_t g) ≤ 1_{B'} · P_t f + 1_{B'ᶜ} · P_t g.
  3. Adding the two mass-transport bounds, `crossflow_lower_bound_of_min_bound` gives
       δ ≥ min(c·S²/D, S/8) with c = min(c₁, c₂)/2 ≥ 1/64.
  -/


  let f := gaussianIndicator (A \ B)
  let g := gaussianIndicator (B \ A)
  let E_f := gaussianMeasure' n (A \ B)
  let E_g := gaussianMeasure' n (B \ A)
  let S := E_f + E_g
  let D := Real.sqrt (Real.exp (2*t) - 1)

  -- The shifted halfspace `B' = {⟨a, x⟩ ≥ e^{-t} b}`.
  let B' := { x : Fin n → ℝ | ∑ i, a i * x i ≥ Real.exp (-t) * b }

  -- `f = 1_{A∖B}` vanishes on `B`.
  have hf_support : ∀ x, (∑ i, a i * x i ≥ b) → f x = 0 := by
    intro x hx
    simp only [f, gaussianIndicator, setIndicator']
    have : x ∈ B := by simp only [hB_eq, Set.mem_ofPred]; exact hx
    have : x ∉ A \ B := Set.notMem_sdiff_of_mem this
    simp [this]

  -- `g = 1_{B∖A}` vanishes off `B`.
  have hg_support : ∀ x, (∑ i, a i * x i < b) → g x = 0 := by
    intro x hx
    simp only [g, gaussianIndicator, setIndicator']
    have : x ∉ B := by simp only [hB_eq, Set.mem_ofPred]; push Not; exact hx
    have : x ∉ B \ A := fun h => this (Set.sdiff_subset h)
    simp [this]

  -- `halfspace_mass_transport_bound_complement` needs `g = 0` on the hyperplane
  -- `{⟨a,x⟩ = b}`, which fails for `g = 1_{B\A}` unless `A` contains it. The hyperplane is
  -- Gaussian-null, so we replace `g` by `g'`, equal to `g` off the hyperplane and `0` on it;
  -- `gaussianMean_eq_of_eq_off_hyperplane` gives `gaussianMean g = gaussianMean g'`.
  let g' : (Fin n → ℝ) → ℝ := fun x => if ∑ i, a i * x i = b then 0 else g x

  have hg'_eq_g_off_boundary : ∀ x, ∑ i, a i * x i ≠ b → g' x = g x := by
    intro x hx; simp only [g', hx, ↓reduceIte]

  have hg'_boundary : ∀ x, (∑ i, a i * x i = b) → g' x = 0 := by
    intro x hx; simp only [g', hx, ↓reduceIte]

  have hg_mean_eq : gaussianMean n g = gaussianMean n g' := by
    symm
    apply gaussianMean_eq_of_eq_off_hyperplane g' g a b ha
    intro x hx
    exact hg'_eq_g_off_boundary x hx


  have hf_nonneg : ∀ x, 0 ≤ f x := fun x => by simp [f, gaussianIndicator, setIndicator']; split_ifs <;> linarith
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x => by simp [g, gaussianIndicator, setIndicator']; split_ifs <;> linarith
  have hf_le_one : ∀ x, f x ≤ 1 := fun x => by simp [f, gaussianIndicator, setIndicator']; split_ifs <;> linarith
  have hg_le_one : ∀ x, g x ≤ 1 := fun x => by simp [g, gaussianIndicator, setIndicator']; split_ifs <;> linarith

  have hB_meas : MeasurableSet B := by
    rw [hB_eq]
    exact measurableSet_le measurable_const (Finset.measurable_sum Finset.univ (fun i _ => (measurable_pi_apply i).const_mul _))

  have hf_meas : Measurable f := by
    simp only [f, gaussianIndicator]
    exact measurable_const.indicator (hA_meas.diff hB_meas)
  have hg_meas : Measurable g := by
    simp only [g, gaussianIndicator]
    exact measurable_const.indicator (hB_meas.diff hA_meas)






  have hPf_nonneg : ∀ x, 0 ≤ ornsteinUhlenbeck' n t f x := by
    intro x; apply ornsteinUhlenbeck'_nonneg; exact hf_nonneg
  have hPg_nonneg : ∀ x, 0 ≤ ornsteinUhlenbeck' n t g x := by
    intro x; apply ornsteinUhlenbeck'_nonneg; exact hg_nonneg

  -- Normalize the halfspace parameters to satisfy `∑ i, (a i)^2 = 1`.
  -- Scaling `a, b` by a positive factor does not change the halfspace.
  let σ : ℝ := Real.sqrt (∑ i : Fin n, (a i) ^ 2)
  have hσ_pos : 0 < σ := by
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, (a i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg (a i))
    have hsum_ne : (∑ i : Fin n, (a i) ^ 2) ≠ 0 := by
      intro h0
      have ha_all : ∀ i, a i = 0 := by
        intro i
        have hle : (a i) ^ 2 ≤ ∑ j : Fin n, (a j) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
        have hle0 : (a i) ^ 2 ≤ 0 := by simpa [h0] using hle
        have : (a i) ^ 2 = 0 := le_antisymm hle0 (sq_nonneg _)
        exact sq_eq_zero_iff.mp this
      have : a = 0 := by
        funext i
        exact ha_all i
      exact ha this
    have hsum_pos : 0 < ∑ i : Fin n, (a i) ^ 2 := lt_of_le_of_ne hsum_nonneg (Ne.symm hsum_ne)
    simpa [σ] using Real.sqrt_pos.2 hsum_pos
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos

  let aN : Fin n → ℝ := fun i => a i / σ
  let bN : ℝ := b / σ

  have haN_norm : ∑ i : Fin n, (aN i) ^ 2 = 1 := by
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, (a i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg (a i))
    have hσ_sq : σ ^ 2 = ∑ i : Fin n, (a i) ^ 2 := by
      dsimp [σ]
      simpa [pow_two] using (Real.sq_sqrt hsum_nonneg)
    have hσsq_ne : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ_ne
    calc
      ∑ i : Fin n, (aN i) ^ 2
          = ∑ i : Fin n, (a i) ^ 2 / σ ^ 2 := by
              simp [aN, div_pow]
      _ = (∑ i : Fin n, (a i) ^ 2) / σ ^ 2 := by
              calc
                (∑ i : Fin n, (a i) ^ 2 / σ ^ 2)
                    = ∑ i : Fin n, (a i) ^ 2 * (σ ^ 2)⁻¹ := by
                        simp [div_eq_mul_inv]
                _ = (∑ i : Fin n, (a i) ^ 2) * (σ ^ 2)⁻¹ := by
                        simpa using
                          (Finset.sum_mul (s := Finset.univ) (f := fun i : Fin n => (a i) ^ 2)
                            (a := (σ ^ 2)⁻¹)).symm
                _ = (∑ i : Fin n, (a i) ^ 2) / σ ^ 2 := by
                        simp [div_eq_mul_inv]
      _ = 1 := by
              simp [hσ_sq.symm, div_self hσsq_ne]

  have h_sum_aN (x : Fin n → ℝ) :
      (∑ i : Fin n, aN i * x i) = (∑ i : Fin n, a i * x i) / σ := by
    calc
      (∑ i : Fin n, aN i * x i) = ∑ i : Fin n, (a i / σ) * x i := by
        simp [aN]
      _ = ∑ i : Fin n, (a i * x i) / σ := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        simp [div_mul_eq_mul_div]
      _ = (∑ i : Fin n, a i * x i) / σ := by
        calc
          (∑ i : Fin n, (a i * x i) / σ) = ∑ i : Fin n, (a i * x i) * σ⁻¹ := by
            simp [div_eq_mul_inv]
          _ = (∑ i : Fin n, a i * x i) * σ⁻¹ := by
            simpa using
              (Finset.sum_mul (s := Finset.univ) (f := fun i : Fin n => a i * x i) (a := σ⁻¹)).symm
          _ = (∑ i : Fin n, a i * x i) / σ := by
            simp [div_eq_mul_inv]

  have h_ge_iff (x : Fin n → ℝ) :
      (∑ i : Fin n, aN i * x i ≥ bN) ↔ (∑ i : Fin n, a i * x i ≥ b) := by
    constructor
    · intro hx
      have hx' : b / σ ≤ (∑ i : Fin n, a i * x i) / σ := by
        simpa [h_sum_aN x, bN, ge_iff_le] using hx
      have : b ≤ ∑ i : Fin n, a i * x i := (div_le_div_iff_of_pos_right hσ_pos).1 hx'
      simpa [ge_iff_le] using this
    · intro hx
      have hx' : b ≤ ∑ i : Fin n, a i * x i := by
        simpa [ge_iff_le] using hx
      have : b / σ ≤ (∑ i : Fin n, a i * x i) / σ := (div_le_div_iff_of_pos_right hσ_pos).2 hx'
      simpa [h_sum_aN x, bN, ge_iff_le] using this

  have h_lt_iff (x : Fin n → ℝ) :
      (∑ i : Fin n, aN i * x i < bN) ↔ (∑ i : Fin n, a i * x i < b) := by
    constructor
    · intro hx
      have hx' : (∑ i : Fin n, a i * x i) / σ < b / σ := by
        simpa [h_sum_aN x, bN] using hx
      exact (div_lt_div_iff_of_pos_right hσ_pos).1 hx'
    · intro hx
      have : (∑ i : Fin n, a i * x i) / σ < b / σ := (div_lt_div_iff_of_pos_right hσ_pos).2 hx
      simpa [h_sum_aN x, bN] using this

  have h_eq_iff (x : Fin n → ℝ) :
      (∑ i : Fin n, aN i * x i = bN) ↔ (∑ i : Fin n, a i * x i = b) := by
    constructor
    · intro hEq
      have := congrArg (fun z => z * σ) hEq
      simpa [h_sum_aN x, bN, div_eq_mul_inv, mul_assoc, hσ_ne] using this
    · intro hEq
      have := congrArg (fun z => z / σ) hEq
      simpa [h_sum_aN x, bN, div_eq_mul_inv, mul_assoc] using this

  have hf_supportN : ∀ x, (∑ i : Fin n, aN i * x i ≥ bN) → f x = 0 := by
    intro x hx
    have hx' : (∑ i : Fin n, a i * x i ≥ b) := (h_ge_iff x).1 hx
    exact hf_support x hx'

  have hg'_supportN : ∀ x, (∑ i : Fin n, aN i * x i < bN) → g' x = 0 := by
    intro x hx
    have hx' : (∑ i : Fin n, a i * x i < b) := (h_lt_iff x).1 hx
    have hne : (∑ i : Fin n, a i * x i) ≠ b := ne_of_lt hx'
    have : g' x = g x := by simp [g', hne]
    simpa [this] using hg_support x hx'

  have hg'_boundaryN : ∀ x, (∑ i : Fin n, aN i * x i = bN) → g' x = 0 := by
    intro x hx
    have hx' : (∑ i : Fin n, a i * x i = b) := (h_eq_iff x).1 hx
    exact hg'_boundary x hx'

  have h_ge_iff_shifted (x : Fin n → ℝ) :
      (∑ i : Fin n, aN i * x i ≥ Real.exp (-t) * bN) ↔
        (∑ i : Fin n, a i * x i ≥ Real.exp (-t) * b) := by
    constructor
    · intro hx
      have hx' : (Real.exp (-t) * b) / σ ≤ (∑ i : Fin n, a i * x i) / σ := by
        simpa [h_sum_aN x, bN, ge_iff_le, mul_div_assoc] using hx
      have : (Real.exp (-t) * b) ≤ ∑ i : Fin n, a i * x i :=
        (div_le_div_iff_of_pos_right hσ_pos).1 hx'
      simpa [ge_iff_le] using this
    · intro hx
      have hx' : (Real.exp (-t) * b) ≤ ∑ i : Fin n, a i * x i := by
        simpa [ge_iff_le] using hx
      have : (Real.exp (-t) * b) / σ ≤ (∑ i : Fin n, a i * x i) / σ :=
        (div_le_div_iff_of_pos_right hσ_pos).2 hx'
      simpa [h_sum_aN x, bN, ge_iff_le, mul_div_assoc] using this

  have h_shifted_scale : shiftedHalfspaceIndicator aN bN t = shiftedHalfspaceIndicator a b t := by
    ext x
    simp [shiftedHalfspaceIndicator, h_ge_iff_shifted x]

  -- The mass transport bound for `f`, which is supported on `Bᶜ`.
  obtain ⟨c₁, hc₁_pos, hc₁_ge, h_mass_f⟩ :=
    halfspace_mass_transport_bound f aN bN haN_norm hf_nonneg hf_supportN hf_meas hf_le_one t ht

  -- The mass transport bound for `g'`, which is supported on `B` and vanishes on its boundary.
  have hg'_nonneg : ∀ x, 0 ≤ g' x := by
    intro x; simp only [g']; split_ifs <;> [linarith; exact hg_nonneg x]

  have hg'_le_one : ∀ x, g' x ≤ 1 := by
    intro x; simp only [g']; split_ifs <;> [linarith; exact hg_le_one x]

  have hg'_support : ∀ x, (∑ i, a i * x i < b) → g' x = 0 := by
    intro x hx; simp only [g']
    have hne : ∑ i, a i * x i ≠ b := ne_of_lt hx
    simp only [hne, ↓reduceIte]; exact hg_support x hx

  have hg'_meas : Measurable g' := by
    simp only [g']; apply Measurable.ite
    · exact measurableSet_eq_fun (Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).const_mul _)) measurable_const
    · exact measurable_const
    · exact hg_meas

  obtain ⟨c₂, hc₂_pos, hc₂_ge, h_mass_g'⟩ :=
    halfspace_mass_transport_bound_complement g' aN bN haN_norm
      hg'_nonneg hg'_supportN hg'_boundaryN hg'_meas hg'_le_one t ht

  have hD_pos : 0 < D := by
    simp only [D]; apply Real.sqrt_pos_of_pos
    have h1 : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr (by linarith : 0 < 2 * t)
    linarith

  have hS_nonneg : 0 ≤ S := by
    simp only [S, E_f, E_g, gaussianMeasure']
    apply add_nonneg <;> exact ENNReal.toReal_nonneg

  have hE_f_nonneg : 0 ≤ E_f := by simp only [E_f, gaussianMeasure']; exact ENNReal.toReal_nonneg
  have hE_g_nonneg : 0 ≤ E_g := by simp only [E_g, gaussianMeasure']; exact ENNReal.toReal_nonneg


  -- `L¹` decomposition:
  -- δ = ∫|P_t f - P_t g| = ∫(P_t f + P_t g - 2 min(P_t f, P_t g))
  -- = E[P_t f] + E[P_t g] - 2 E[min(P_t f, P_t g)]
  -- = E_f + E_g - 2 E[min(P_t f, P_t g)]  (`P_t` preserves the mean)
  -- = S - 2 E[min(P_t f, P_t g)]

  let Pf := ornsteinUhlenbeck' n t f
  let Pg := ornsteinUhlenbeck' n t g

  -- `|u - v| = u + v - 2 min(u, v)`.
  have h_abs_decomp : ∀ x, |Pf x - Pg x| = Pf x + Pg x - 2 * min (Pf x) (Pg x) := by
    intro x
    have h1 := hPf_nonneg x
    have h2 := hPg_nonneg x
    exact abs_sub_eq_add_sub_two_min

  -- Crossflow bound on `E[min]`:
  -- min(P_t f(x), P_t g(x)) ≤ 1_{B'}(x) · P_t f(x) + 1_{(B')^c}(x) · P_t g(x)
  have h_min_crossflow : ∀ x, min (Pf x) (Pg x) ≤
      gaussianIndicator B' x * Pf x + gaussianIndicator B'ᶜ x * Pg x := by
    intro x
    exact min_le_crossflow Pf Pg B' x

  -- Mass-transport bounds:
  -- for `f`: E[1_{B'} · P_t f] ≤ max((1/2)E_f - c₁·E_f²/D, (3/8)E_f)
  -- for `g'`: E[1_{(B')^c} · P_t g'] ≤ max((1/2)E_g' - c₂·E_g'²/D, (3/8)E_g')
  -- Since `g = g'` a.e., the second bound extends to `g`.

  -- `shiftedHalfspaceIndicator a b t` is the indicator of `B'`
  have h_shifted_eq_B' : shiftedHalfspaceIndicator a b t = gaussianIndicator B' := by
    ext x
    simp only [shiftedHalfspaceIndicator, ge_iff_le, gaussianIndicator, setIndicator',
      Set.mem_ofPred_eq, B']

  have h_mass_f_rewrite : gaussianMean n (fun x => Pf x * gaussianIndicator B' x) ≤
      max ((1/2) * gaussianMean n f - c₁ * (gaussianMean n f)^2 / D)
          ((3/8) * gaussianMean n f) := by
    -- `h_mass_f` is stated with the shifted halfspace indicator built from the normalized parameters.
    simpa [Pf, h_shifted_scale, h_shifted_eq_B'] using h_mass_f

  -- `1 - shiftedHalfspaceIndicator = 1_{B'ᶜ}` off the boundary hyperplane
  -- `{⟨a, x⟩ = e^{-t} b}`, which is Gaussian-null.
  have h_compl_eq : ∀ x, x ∉ {y | ∑ i, a i * y i = Real.exp (-t) * b} →
      1 - shiftedHalfspaceIndicator a b t x = gaussianIndicator B'ᶜ x := by
    intro x _
    simp only [shiftedHalfspaceIndicator, gaussianIndicator, setIndicator',
               Set.mem_compl_iff, Set.mem_ofPred_eq, B']
    by_cases hB : ∑ i, a i * x i ≥ Real.exp (-t) * b
    · -- `x ∈ B'`: both sides are 0
      simp only [hB, ↓reduceIte, sub_self, not_true_eq_false]
    · -- `x ∉ B'`: both sides are 1
      simp only [hB, ↓reduceIte, sub_zero, not_false_eq_true]



  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hf_int : MeasureTheory.Integrable f γn :=
    gaussianIndicator_integrable (A \ B) (hA_meas.diff hB_meas)
  have hg_int : MeasureTheory.Integrable g γn :=
    gaussianIndicator_integrable (B \ A) (hB_meas.diff hA_meas)

  have h_Pf_mean : gaussianMean n Pf = gaussianMean n f :=
    ornsteinUhlenbeck'_preserves_mean f hf_int t (le_of_lt ht)
  have h_Pg_mean : gaussianMean n Pg = gaussianMean n g :=
    ornsteinUhlenbeck'_preserves_mean g hg_int t (le_of_lt ht)

  -- `E[f] = γ(A ∖ B)`.
  have hf_mean_eq_Ef : gaussianMean n f = E_f := by
    simp only [gaussianMean, f, gaussianIndicator, E_f, gaussianMeasure']
    have hAB_meas : MeasurableSet (A \ B) := hA_meas.diff hB_meas
    have : (γn (A \ B)).toReal = γn.real (A \ B) := rfl
    rw [this, ← MeasureTheory.integral_indicator_one hAB_meas]
    congr 1

  have hg_mean_eq_Eg : gaussianMean n g = E_g := by
    simp only [gaussianMean, g, gaussianIndicator, E_g, gaussianMeasure']
    have hBA_meas : MeasurableSet (B \ A) := hB_meas.diff hA_meas
    have : (γn (B \ A)).toReal = γn.real (B \ A) := rfl
    rw [this, ← MeasureTheory.integral_indicator_one hBA_meas]
    congr 1

  have hPf_int : MeasureTheory.Integrable Pf γn :=
    ornsteinUhlenbeck'_gaussianIndicator_integrable (A \ B) (hA_meas.diff hB_meas) t
  have hPg_int : MeasureTheory.Integrable Pg γn :=
    ornsteinUhlenbeck'_gaussianIndicator_integrable (B \ A) (hB_meas.diff hA_meas) t

  -- `‖P_t f - P_t g‖₁ = E[P_t f] + E[P_t g] - 2 E[min(P_t f, P_t g)]`.
  have h_l1_decomp : l1Dist Pf Pg = gaussianMean n Pf + gaussianMean n Pg -
      2 * gaussianMean n (fun x => min (Pf x) (Pg x)) :=
    l1Dist_eq_sum_minus_two_min_of_nonneg Pf Pg hPf_int hPg_int

  have h_l1_as_S : l1Dist Pf Pg = S - 2 * gaussianMean n (fun x => min (Pf x) (Pg x)) := by
    rw [h_l1_decomp, h_Pf_mean, h_Pg_mean, hf_mean_eq_Ef, hg_mean_eq_Eg]






  have hB'_meas : MeasurableSet B' := by
    apply measurableSet_le measurable_const
    classical
    exact Finset.measurable_sum Finset.univ (fun i _ => (measurable_pi_apply i).const_mul _)

  have hPf_meas' : Measurable Pf := by
    simp only [Pf]
    exact (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) f hf_meas).measurable
  have hPg_meas' : Measurable Pg := by
    simp only [Pg]
    exact (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) g hg_meas).measurable

  have hPf_le_one : ∀ x, Pf x ≤ 1 := fun x => ornsteinUhlenbeck'_le_one hf_nonneg hf_le_one
  have hPg_le_one : ∀ x, Pg x ≤ 1 := fun x => ornsteinUhlenbeck'_le_one hg_nonneg hg_le_one

  -- Integrate the pointwise crossflow bound.
  have h_crossflow_integral : gaussianMean n (fun x => min (Pf x) (Pg x)) ≤
      gaussianMean n (fun x => gaussianIndicator B' x * Pf x) +
      gaussianMean n (fun x => gaussianIndicator B'ᶜ x * Pg x) := by
    exact gaussianMean_min_le_crossflow_terms_of_nonneg_le_one (n := n) B' Pf Pg
      hB'_meas hPf_meas' hPg_meas' hPf_nonneg hPg_nonneg hPf_le_one hPg_le_one h_min_crossflow


  have h_Pf_B'_bound : gaussianMean n (fun x => gaussianIndicator B' x * Pf x) ≤
      max ((1/2) * E_f - c₁ * E_f^2 / D) ((3/8) * E_f) := by
    have h_comm : (fun x => gaussianIndicator B' x * Pf x) = (fun x => Pf x * gaussianIndicator B' x) := by
      ext x; ring
    rw [h_comm]
    calc gaussianMean n (fun x => Pf x * gaussianIndicator B' x)
        ≤ max (1/2 * gaussianMean n f - c₁ * gaussianMean n f^2 / D) (3/8 * gaussianMean n f) :=
          h_mass_f_rewrite
      _ = max ((1/2) * E_f - c₁ * E_f^2 / D) ((3/8) * E_f) := by
          rw [hf_mean_eq_Ef]


  have h_Pg_B'c_bound : gaussianMean n (fun x => gaussianIndicator B'ᶜ x * Pg x) ≤
      max ((1/2) * E_g - c₂ * E_g^2 / D) ((3/8) * E_g) := by
    have hg'_meas : Measurable g' := by
      simp only [g']
      apply Measurable.ite
      · exact measurableSet_eq_fun
          (Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).const_mul _))
          measurable_const
      · exact measurable_const
      · exact hg_meas
    have h_mass_g'_ab :
        gaussianMean n (fun x => ornsteinUhlenbeck' n t g' x * (1 - shiftedHalfspaceIndicator a b t x)) ≤
          max (1 / 2 * gaussianMean n g' - c₂ * gaussianMean n g' ^ 2 / √(rexp (2 * t) - 1))
            (3 / 8 * gaussianMean n g') := by
      simpa [h_shifted_scale] using h_mass_g'
    exact crossflow_right_transport_bound (n := n) g g' a b t E_g D c₂
      ha ht hg'_eq_g_off_boundary hg_mean_eq hg_mean_eq_Eg h_mass_g'_ab rfl

  -- E[min] ≤ bound_f + bound_g where:
  -- bound_f = max((1/2)E_f - c₁·E_f²/D, (3/8)E_f)
  -- bound_g = max((1/2)E_g - c₂·E_g²/D, (3/8)E_g)

  have h_min_bound : gaussianMean n (fun x => min (Pf x) (Pg x)) ≤
      max ((1/2) * E_f - c₁ * E_f^2 / D) ((3/8) * E_f) +
      max ((1/2) * E_g - c₂ * E_g^2 / D) ((3/8) * E_g) := by
    calc gaussianMean n (fun x => min (Pf x) (Pg x))
        ≤ gaussianMean n (fun x => gaussianIndicator B' x * Pf x) +
          gaussianMean n (fun x => gaussianIndicator B'ᶜ x * Pg x) := h_crossflow_integral
      _ ≤ max ((1/2) * E_f - c₁ * E_f^2 / D) ((3/8) * E_f) +
          max ((1/2) * E_g - c₂ * E_g^2 / D) ((3/8) * E_g) := by
        apply add_le_add h_Pf_B'_bound h_Pg_B'c_bound


  -- `crossflow_lower_bound_of_min_bound` with `c₁, c₂ ≥ 1/32` gives
  -- `S - 2 * E[min] ≥ min (c * S²/D) (S/8)` for some `c ≥ 1/64`
  rw [h_l1_as_S]
  have h_tail := crossflow_lower_bound_of_min_bound
    hE_f_nonneg hE_g_nonneg hD_pos hc₁_pos hc₂_pos hc₁_ge hc₂_ge h_min_bound
  simpa [S, E_f, E_g, D, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h_tail

end Gaussian.RobustBorell
