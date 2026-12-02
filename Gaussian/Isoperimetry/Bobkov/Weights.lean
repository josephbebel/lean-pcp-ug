import Gaussian.Isoperimetry.Bobkov.GeneratorCommutation
import Gaussian.Isoperimetry.GaussianIntegrability
import Gaussian.Isoperimetry.PolynomialNorms
open Finset

/-!
# Range bounds, weight bounds and integrability for Bobkov's functional

Elementary facts used in the semigroup proof of Bobkov's inequality: the Ornstein–Uhlenbeck (OU)
semigroup `P_t` preserves pointwise bounds `a ≤ f ≤ b` (in particular `[0,1]` and `[ε, 1 - ε]`);
the Gaussian isoperimetric profile `I` satisfies `|I| ≤ 1` and `I(u) ≥ I(ε)` on `[ε, 1 - ε]`;
`‖∇P_t f‖` has polynomial growth; the Bobkov integrand `√(I(P_t f)² + ‖∇P_t f‖²)` is integrable;
and the Bobkov weight `1/√(I(u)² + ‖∇u‖²)` and `Φ⁻¹(u)` are bounded when `u` takes values in
`[ε, 1 - ε]`.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics
open BobkovHelpers

variable {n r : ℕ}

open Classical

/-! ### Range of `P_t f` and of the isoperimetric profile -/

/-- The Euclidean gradient norm `eGradNorm f x = √(∑ᵢ (∂ᵢf x)²)` is nonnegative. -/
lemma eGradNorm_nonneg {n : ℕ} (f : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) :
    0 ≤ eGradNorm f x :=
  Real.sqrt_nonneg _

/-- `|I(t)| ≤ 1` for every real `t`: on `(0,1)`, `I(t) = φ(Φ⁻¹(t))` and `stdNormalPDF ≤ 1`;
outside `(0,1)`, `I(t) = 0`. -/
lemma gaussianIsoProfile_abs_le_one {t : ℝ} :
    |gaussianIsoProfile t| ≤ 1 := by
  have h_nonneg : 0 ≤ gaussianIsoProfile t := gaussianIsoProfile_nonneg t
  rw [abs_of_nonneg h_nonneg]
  -- I(t) = φ(Φ⁻¹(t)) for t ∈ (0,1), and 0 outside
  by_cases ht_interior : 0 < t ∧ t < 1
  · -- In the interior: I(t) = stdNormalPDF(Φ⁻¹(t)) ≤ 1
    rw [gaussianIsoProfile_of_mem_Ioo ⟨ht_interior.1, ht_interior.2⟩]
    exact stdNormalPDF_le_one _
  · -- At boundary: I(t) = 0 ≤ 1
    push Not at ht_interior
    have ht_bdry : t ≤ 0 ∨ 1 ≤ t := by
      rcases le_or_gt t 0 with h | h
      · left; exact h
      · right; exact ht_interior h
    rw [gaussianIsoProfile_eq_zero_of_le ht_bdry]
    norm_num

/-- The OU semigroup preserves lower bounds: if `f` is measurable and `c ≤ f ≤ 1`, then
`c ≤ P_t f`. The proof applies `ornsteinUhlenbeck'_nonneg` to `f - c`. -/
lemma ornsteinUhlenbeckEuc_ge_of_forall_ge {n : ℕ} (f : GaussianSpaceEuc n → ℝ) (c : ℝ)
    (hf_meas : Measurable f) (hf_ge : ∀ x, c ≤ f x) (hf_le : ∀ x, f x ≤ 1)
    (t : ℝ) (x : GaussianSpaceEuc n) :
    c ≤ ornsteinUhlenbeckEuc n t f x := by
  simp only [ornsteinUhlenbeckEuc]
  set g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  have hg_ge : ∀ y, c ≤ g y := fun y => hf_ge (WithLp.toLp 2 y)
  have hg_le : ∀ y, g y ≤ 1 := fun y => hf_le (WithLp.toLp 2 y)
  -- P_t(g - c) ≥ 0 since g - c ≥ 0
  have h_shift : 0 ≤ ornsteinUhlenbeck' n t (fun y => g y - c) x.ofLp :=
    ornsteinUhlenbeck'_nonneg (fun y => by linarith [hg_ge y])
  -- (g - c) ≤ 1 - c
  have h_shift_le : ∀ y, (g y - c) ≤ 1 - c := fun y => by linarith [hg_le y, hg_ge y]
  have h_shift_ge : ∀ y, 0 ≤ g y - c := fun y => by linarith [hg_ge y]
  -- P_t g = P_t(g - c) + c  (by linearity, P_t c = c for constant c)
  have h_linear : ornsteinUhlenbeck' n t g x.ofLp =
      ornsteinUhlenbeck' n t (fun y => g y - c) x.ofLp + c := by
    simp only [ornsteinUhlenbeck', gaussianNoiseOp]
    set ρ := rexp (-t)
    set γn : Measure (Fin n → ℝ) := Measure.pi fun _ => ProbabilityTheory.gaussianReal 0 1
    set φ : Fin n → ℝ → ℝ := fun j z => ρ * x.ofLp j + Real.sqrt (1 - ρ^2) * z
    -- Shift is integrable
    have hc_le_one : c ≤ 1 := (hg_ge 0).trans (hg_le 0)
    have h_shift_int : MeasureTheory.Integrable (fun w => g (fun j => φ j (w j)) - c) γn := by
      have hg_meas : Measurable g := hf_meas.comp (WithLp.measurable_toLp 2 (Fin n → ℝ))
      have hmeas : AEStronglyMeasurable (fun w => g (fun j => φ j (w j)) - c) γn := by
        apply Measurable.aestronglyMeasurable
        apply Measurable.sub _ measurable_const
        apply hg_meas.comp
        exact Measurable.of_eval (fun j => by measurability)
      refine MeasureTheory.Integrable.of_bound hmeas (1 - c) ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_le]
      have hz := h_shift_ge (fun j => φ j (z j))
      have hz' := h_shift_le (fun j => φ j (z j))
      constructor <;> linarith
    calc ∫ w, g (fun j => φ j (w j)) ∂γn
        = ∫ w, ((g (fun j => φ j (w j)) - c) + c) ∂γn := by ring_nf
      _ = ∫ w, (g (fun j => φ j (w j)) - c) ∂γn + ∫ _, c ∂γn := by
          rw [MeasureTheory.integral_add h_shift_int (integrable_const c)]
      _ = ∫ w, (g (fun j => φ j (w j)) - c) ∂γn + c := by
          simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  linarith [h_shift, h_linear]

/-- The OU semigroup preserves upper bounds: if `f` is measurable and `0 ≤ f ≤ c`, then
`P_t f ≤ c`. The proof applies `ornsteinUhlenbeck'_nonneg` to `c - f`. -/
lemma ornsteinUhlenbeckEuc_le_of_forall_le {n : ℕ} (f : GaussianSpaceEuc n → ℝ) (c : ℝ)
    (hf_meas : Measurable f) (hf_ge : ∀ x, 0 ≤ f x) (hf_le : ∀ x, f x ≤ c)
    (t : ℝ) (x : GaussianSpaceEuc n) :
    ornsteinUhlenbeckEuc n t f x ≤ c := by
  simp only [ornsteinUhlenbeckEuc]
  set g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  have hg_ge : ∀ y, 0 ≤ g y := fun y => hf_ge (WithLp.toLp 2 y)
  have hg_le : ∀ y, g y ≤ c := fun y => hf_le (WithLp.toLp 2 y)
  -- P_t(c - g) ≥ 0 since c - g ≥ 0
  have h_shift : 0 ≤ ornsteinUhlenbeck' n t (fun y => c - g y) x.ofLp :=
    ornsteinUhlenbeck'_nonneg (fun y => by linarith [hg_le y])
  -- P_t g = c - P_t(c - g)  (by linearity, P_t c = c for constant c)
  have h_linear : ornsteinUhlenbeck' n t g x.ofLp =
      c - ornsteinUhlenbeck' n t (fun y => c - g y) x.ofLp := by
    simp only [ornsteinUhlenbeck', gaussianNoiseOp]
    set ρ := rexp (-t)
    set γn : Measure (Fin n → ℝ) := Measure.pi fun _ => ProbabilityTheory.gaussianReal 0 1
    set φ : Fin n → ℝ → ℝ := fun j z => ρ * x.ofLp j + Real.sqrt (1 - ρ^2) * z
    -- Shift is integrable
    have h_shift_int : MeasureTheory.Integrable (fun w => c - g (fun j => φ j (w j))) γn := by
      have hg_meas : Measurable g := hf_meas.comp (WithLp.measurable_toLp 2 (Fin n → ℝ))
      have hmeas : AEStronglyMeasurable (fun w => c - g (fun j => φ j (w j))) γn := by
        apply Measurable.aestronglyMeasurable
        apply Measurable.sub measurable_const
        apply hg_meas.comp
        exact Measurable.of_eval (fun j => by measurability)
      refine MeasureTheory.Integrable.of_bound hmeas c ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_le]
      have hz_ge := hg_ge (fun j => φ j (z j))
      have hz_le := hg_le (fun j => φ j (z j))
      constructor <;> linarith
    calc ∫ w, g (fun j => φ j (w j)) ∂γn
        = ∫ w, (c - (c - g (fun j => φ j (w j)))) ∂γn := by
            simp
      _ = ∫ _, c ∂γn - ∫ w, (c - g (fun j => φ j (w j))) ∂γn := by
          rw [MeasureTheory.integral_sub (integrable_const c) h_shift_int]
      _ = c - ∫ w, (c - g (fun j => φ j (w j))) ∂γn := by
          simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  linarith [h_shift, h_linear]

/-- The OU semigroup maps functions with values in `[0,1]` to functions with values in `[0,1]`,
by `ornsteinUhlenbeck'_nonneg` (`P_t f ≥ 0` when `f ≥ 0`) and `ornsteinUhlenbeck'_le_one`
(`P_t f ≤ 1` when `0 ≤ f ≤ 1`). -/
lemma ornsteinUhlenbeckEuc_range_01 {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (t : ℝ) (x : GaussianSpaceEuc n) :
    0 ≤ ornsteinUhlenbeckEuc n t f x ∧ ornsteinUhlenbeckEuc n t f x ≤ 1 := by
  simp only [ornsteinUhlenbeckEuc]
  set g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  have hg_nonneg : ∀ y, 0 ≤ g y := fun y => (hf_range (WithLp.toLp 2 y)).1
  have hg_le_one : ∀ y, g y ≤ 1 := fun y => (hf_range (WithLp.toLp 2 y)).2
  constructor
  · exact ornsteinUhlenbeck'_nonneg hg_nonneg
  · exact ornsteinUhlenbeck'_le_one hg_nonneg hg_le_one

/-- If `f` is measurable with `0 ≤ f ≤ 1` and `a ≤ f ≤ b`, then `a ≤ P_t f ≤ b`. -/
lemma ornsteinUhlenbeckEuc_bounds_of_forall_bounds {n : ℕ}
    (f : GaussianSpaceEuc n → ℝ) {a b : ℝ}
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_lower : ∀ x, a ≤ f x) (hf_upper : ∀ x, f x ≤ b)
    (t : ℝ) (x : GaussianSpaceEuc n) :
    a ≤ ornsteinUhlenbeckEuc n t f x ∧ ornsteinUhlenbeckEuc n t f x ≤ b := by
  constructor
  · exact
      ornsteinUhlenbeckEuc_ge_of_forall_ge (n := n) f a hf_meas
        hf_lower (fun y => (hf_range y).2) t x
  · exact
      ornsteinUhlenbeckEuc_le_of_forall_le (n := n) f b hf_meas
        (fun y => (hf_range y).1) hf_upper t x

/-- If `f` is measurable with values in `[ε, 1 - ε]`, `ε > 0`, then so is `P_t f`. -/
lemma ornsteinUhlenbeckEuc_mem_Icc_one_sub_of_uniform_bounds {n : ℕ}
    (f : GaussianSpaceEuc n → ℝ) {ε : ℝ}
    (hf_meas : Measurable f) (hε_pos : 0 < ε)
    (hf_bounds : ∀ y, ε ≤ f y ∧ f y ≤ 1 - ε)
    (t : ℝ) (x : GaussianSpaceEuc n) :
    ornsteinUhlenbeckEuc n t f x ∈ Set.Icc ε (1 - ε) := by
  constructor
  · exact
      ornsteinUhlenbeckEuc_ge_of_forall_ge (n := n) f ε hf_meas
        (fun y => (hf_bounds y).1)
        (fun y => (hf_bounds y).2.trans (sub_le_self 1 (le_of_lt hε_pos))) t x
  · exact
      ornsteinUhlenbeckEuc_le_of_forall_le (n := n) f (1 - ε) hf_meas
        (fun y => le_trans (le_of_lt hε_pos) (hf_bounds y).1)
        (fun y => (hf_bounds y).2) t x

lemma mem_Ioo_zero_one_of_mem_Icc_one_sub {ε u : ℝ}
    (hε_pos : 0 < ε) (hu : u ∈ Set.Icc ε (1 - ε)) :
    u ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · exact lt_of_lt_of_le hε_pos hu.1
  · linarith [hu.2, hε_pos]

/-- The standard normal quantile is bounded by its endpoint value on `[ε, 1 - ε]`. -/
lemma stdNormalQuantile_abs_le_abs_of_mem_Icc_one_sub {ε u : ℝ}
    (hε_pos : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hu : u ∈ Set.Icc ε (1 - ε)) :
    |stdNormalQuantile u| ≤ |stdNormalQuantile ε| := by
  have hu_pos_lt : u ∈ Set.Ioo (0 : ℝ) 1 :=
    mem_Ioo_zero_one_of_mem_Icc_one_sub hε_pos hu
  have hε_pos_lt : 0 < ε ∧ ε < 1 := ⟨hε_pos, by linarith⟩
  have h1mε_pos_lt : 0 < 1 - ε ∧ 1 - ε < 1 := ⟨by linarith, by linarith⟩
  have h_lower : stdNormalQuantile ε ≤ stdNormalQuantile u :=
    stdNormalQuantile_monotone_on ε u
      hε_pos_lt.1 hε_pos_lt.2 hu_pos_lt.1 hu_pos_lt.2 hu.1
  have h_upper : stdNormalQuantile u ≤ stdNormalQuantile (1 - ε) :=
    stdNormalQuantile_monotone_on u (1 - ε)
      hu_pos_lt.1 hu_pos_lt.2 h1mε_pos_lt.1 h1mε_pos_lt.2 hu.2
  have h_sym : stdNormalQuantile (1 - ε) = -stdNormalQuantile ε :=
    stdNormalQuantile_one_sub ε hε_pos (by linarith)
  rw [h_sym] at h_upper
  rw [abs_le]
  constructor
  · calc
      -|stdNormalQuantile ε| ≤ stdNormalQuantile ε := neg_abs_le _
      _ ≤ stdNormalQuantile u := h_lower
  · calc
      stdNormalQuantile u ≤ -stdNormalQuantile ε := h_upper
      _ ≤ |stdNormalQuantile ε| := neg_le_abs _

/-- For u ∈ [ε, 1-ε] with ε ≤ 1/2, we have I(u) ≥ I(ε).

The Gaussian isoperimetric profile I(t) = φ(Φ⁻¹(t)) is:
- Increasing on [0, 1/2] (since Φ⁻¹ is increasing and φ is increasing on (-∞, 0])
- Decreasing on [1/2, 1] (since Φ⁻¹ is increasing and φ is decreasing on [0, ∞))
- Maximal at t = 1/2 where I(1/2) = φ(0)
- Minimal at the endpoints for any symmetric interval [ε, 1-ε]

So for u ∈ [ε, 1-ε], the minimum of I(u) is at the endpoints I(ε) = I(1-ε). -/
lemma gaussianIsoProfile_ge_of_mem_Icc {ε : ℝ} (hε_pos : 0 < ε) (hε_half : ε ≤ 1/2)
    {u : ℝ} (hu : u ∈ Set.Icc ε (1 - ε)) :
    gaussianIsoProfile u ≥ gaussianIsoProfile ε := by
  by_cases h : u ≤ 1/2
  · -- Case u ≤ 1/2: I is monotone increasing on [0, 1/2]
    have hε_mem : ε ∈ Set.Icc 0 (1/2) := ⟨le_of_lt hε_pos, hε_half⟩
    have hu_mem : u ∈ Set.Icc 0 (1/2) := ⟨le_trans (le_of_lt hε_pos) hu.1, h⟩
    exact gaussianIsoProfile_monotoneOn_left hε_mem hu_mem hu.1
  · -- Case u > 1/2: I is antitone on [1/2, 1], so I(u) ≥ I(1-ε) = I(ε) by symmetry
    push Not at h
    have h1_ε_mem : (1 - ε) ∈ Set.Icc (1/2 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hu_mem : u ∈ Set.Icc (1/2 : ℝ) 1 := ⟨le_of_lt h, by linarith [hu.2]⟩
    -- I(u) ≥ I(1-ε) since u ≤ 1-ε and I is antitone on [1/2, 1]
    have h_antitone := gaussianIsoProfile_antitoneOn_right hu_mem h1_ε_mem hu.2
    -- I(1-ε) = I(ε) by symmetry
    have hε_interior : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε_pos, by linarith⟩
    rw [gaussianIsoProfile_symm hε_interior] at h_antitone
    exact h_antitone

/-! ### Polynomial growth of `∇P_t f` and integrability of Bobkov's integrand -/

/-- For `t > 0` and `f` of class `C²` with values in `[0,1]` whose gradient has polynomial
growth, the Euclidean gradient norm of `P_t f` has polynomial growth.

This rests on `∇(P_t f)(x) = e^{-t} · E[∇f(e^{-t}x + √(1-e^{-2t})Z)]`: if
`|∇f(y)| ≤ C(1 + |y|^m)`, then `|∇(P_t f)(x)| ≤ C'(1 + |x|^m)` for some `C'`. -/
lemma eGradNorm_ornsteinUhlenbeckEuc_polynomial_growth {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (t : ℝ) (ht : 0 < t) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, eGradNorm (ornsteinUhlenbeckEuc n t f) x ≤ C * (1 + ‖x‖^m) := by
  obtain ⟨C_grad, m_grad, hC_grad, hm_grad, h_grad⟩ := hf_grad_growth
  -- Define the coordinate model function
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  -- g has the same bounds as f
  have hg_bounded : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := fun y => hf_range _
  -- g is C²
  have hg_smooth : ContDiff ℝ 2 g := hf_smooth.comp PiLp.contDiff_toLp
  -- `∇g` has polynomial growth, since `eGrad f` is `gradient' g` in coordinates
  have hg_grad : ∀ i y, ‖gradient' g y i‖ ≤ C_grad * (1 + ‖y‖^m_grad) := fun i y => by
    have h := h_grad i (WithLp.toLp 2 y)
    simp only [eGrad] at h
    exact h
  -- Polynomial growth of `∇(P_t g)` (`gradient_ornsteinUhlenbeck'_polynomial_growth`)
  obtain ⟨C', hC'_gt_one, h_grad_Pt⟩ := gradient_ornsteinUhlenbeck'_polynomial_growth
    t ht g hg_bounded hg_smooth C_grad m_grad hC_grad hm_grad hg_grad
  -- `eGrad (P_t f)` is `gradient' (P_t g)` in coordinates
  have h_eGrad_eq : ∀ x i, eGrad (ornsteinUhlenbeckEuc n t f) x i =
      gradient' (ornsteinUhlenbeck' n t g) x.ofLp i := fun x i => rfl
  use C' * Real.sqrt n + 1, m_grad, by positivity, hm_grad
  intro x
  -- `eGradNorm = √(∑ᵢ (∂ᵢ P_t f)²) ≤ √n · maxᵢ |∂ᵢ P_t f|`
  simp only [eGradNorm]
  -- Bound each coordinate
  have h_each : ∀ i, (eGrad (ornsteinUhlenbeckEuc n t f) x i)^2 ≤
      (C' * (1 + ‖x.ofLp‖^m_grad))^2 := fun i => by
    have h := h_grad_Pt i x.ofLp
    rw [← h_eGrad_eq] at h
    have h_abs : |eGrad (ornsteinUhlenbeckEuc n t f) x i| ≤ C' * (1 + ‖x.ofLp‖^m_grad) := by
      rw [← Real.norm_eq_abs]; exact h
    have h_bound := sq_abs (eGrad (ornsteinUhlenbeckEuc n t f) x i)
    calc (eGrad (ornsteinUhlenbeckEuc n t f) x i)^2
        = |eGrad (ornsteinUhlenbeckEuc n t f) x i|^2 := h_bound.symm
      _ ≤ (C' * (1 + ‖x.ofLp‖^m_grad))^2 := by
          apply sq_le_sq'
          · have h_neg : -(C' * (1 + ‖x.ofLp‖^m_grad)) ≤ 0 := by
              have hC'_pos : 0 < C' := lt_trans one_pos hC'_gt_one
              have h_one_plus : 0 ≤ 1 + ‖x.ofLp‖^m_grad :=
                one_plus_norm_rpow_nonneg x.ofLp m_grad
              linarith [mul_nonneg (le_of_lt hC'_pos) h_one_plus]
            linarith [abs_nonneg (eGrad (ornsteinUhlenbeckEuc n t f) x i)]
          · exact h_abs
  -- Sum bound
  have h_sum : ∑ i : Fin n, (eGrad (ornsteinUhlenbeckEuc n t f) x i)^2 ≤
      n * (C' * (1 + ‖x.ofLp‖^m_grad))^2 := by
    calc ∑ i : Fin n, (eGrad (ornsteinUhlenbeckEuc n t f) x i)^2
        ≤ ∑ _ : Fin n, (C' * (1 + ‖x.ofLp‖^m_grad))^2 := Finset.sum_le_sum (fun i _ => h_each i)
      _ = n * (C' * (1 + ‖x.ofLp‖^m_grad))^2 := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  -- Take sqrt
  have h_C_nn : 0 ≤ C' * (1 + ‖x.ofLp‖^m_grad) :=
    mul_nonneg (le_of_lt (lt_trans one_pos hC'_gt_one)) (one_plus_norm_rpow_nonneg x.ofLp m_grad)
  -- `‖x.ofLp‖ ≤ ‖x‖` (sup norm ≤ Euclidean norm)
  have h_norm_le : ‖x.ofLp‖ ≤ ‖x‖ := by
    rw [PiLp.norm_eq_of_L2]
    -- Each coordinate satisfies ‖x.ofLp i‖ ≤ √(∑ j, ‖x.ofLp j‖^2)
    apply pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _) |>.mpr
    intro i
    calc ‖x.ofLp i‖ = Real.sqrt (‖x.ofLp i‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (∑ j : Fin n, ‖x.ofLp j‖^2) := by
          apply Real.sqrt_le_sqrt
          exact Finset.single_le_sum (f := fun j => ‖x.ofLp j‖^2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc Real.sqrt (∑ i : Fin n, (eGrad (ornsteinUhlenbeckEuc n t f) x i)^2)
      ≤ Real.sqrt (n * (C' * (1 + ‖x.ofLp‖^m_grad))^2) := Real.sqrt_le_sqrt h_sum
    _ = Real.sqrt n * |C' * (1 + ‖x.ofLp‖^m_grad)| := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq_eq_abs]
    _ = Real.sqrt n * (C' * (1 + ‖x.ofLp‖^m_grad)) := by rw [abs_of_nonneg h_C_nn]
    _ = Real.sqrt n * C' * (1 + ‖x.ofLp‖^m_grad) := by ring
    _ ≤ (C' * Real.sqrt n + 1) * (1 + ‖x.ofLp‖^m_grad) := by
        have h1 : Real.sqrt n * C' ≤ C' * Real.sqrt n + 1 := by linarith
        have h2 : 0 ≤ 1 + ‖x.ofLp‖^m_grad := one_plus_norm_rpow_nonneg x.ofLp m_grad
        nlinarith [Real.sqrt_nonneg n, sq_nonneg (Real.sqrt n)]
    _ ≤ (C' * Real.sqrt n + 1) * (1 + ‖x‖^m_grad) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h_rpow_mono : ‖x.ofLp‖^m_grad ≤ ‖x‖^m_grad :=
          Real.rpow_le_rpow (norm_nonneg _) h_norm_le hm_grad
        linarith

/-- For `t > 0` and `f` of class `C²` with values in `[0,1]` whose gradient has polynomial
growth, the Bobkov integrand `√(I(u)² + ‖∇u‖²)`, `u = P_t f`, is integrable against the
Gaussian measure: it is continuous, and of polynomial growth since `|I(u)| ≤ 1` and `‖∇u‖` has
polynomial growth. -/
lemma bobkovIntegrand_integrable {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (t : ℝ) (ht : 0 < t) :
    Integrable (fun x => Real.sqrt ((gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x))^2 +
      (eGradNorm (ornsteinUhlenbeckEuc n t f) x)^2)) (gaussianMeasureEuc n) := by
  let u := ornsteinUhlenbeckEuc n t f
  -- I(u) is bounded
  have hI_bound : ∀ x, |gaussianIsoProfile (u x)| ≤ 1 := fun x => gaussianIsoProfile_abs_le_one
  -- `‖∇u‖` has polynomial growth
  obtain ⟨C_grad, m_grad, hC_grad, hm_grad, h_grad_poly⟩ :=
    eGradNorm_ornsteinUhlenbeckEuc_polynomial_growth f hf_smooth hf_range hf_grad_growth t ht
  -- Combine bounds: √(I² + ‖∇u‖²) ≤ √(1 + ‖∇u‖²) has polynomial growth
  have h_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x,
      |Real.sqrt ((gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x))^2 +
        (eGradNorm (ornsteinUhlenbeckEuc n t f) x)^2)| ≤ C * (1 + ‖x‖^m) := by
    -- √(I² + ‖∇u‖²) ≤ |I| + ‖∇u‖ ≤ 1 + C_grad*(1 + ‖x‖^m_grad)
    use 1 + C_grad, m_grad, by linarith, hm_grad
    intro x
    have h_sqrt_nonneg : 0 ≤ Real.sqrt ((gaussianIsoProfile (u x))^2 + (eGradNorm u x)^2) :=
      Real.sqrt_nonneg _
    rw [abs_of_nonneg h_sqrt_nonneg]
    -- √(a² + b²) ≤ |a| + |b| ≤ 1 + ‖∇u‖
    have h_sqrt_le : Real.sqrt ((gaussianIsoProfile (u x))^2 + (eGradNorm u x)^2) ≤
        |gaussianIsoProfile (u x)| + eGradNorm u x := by
      have h1 : (gaussianIsoProfile (u x))^2 + (eGradNorm u x)^2 ≤
          (|gaussianIsoProfile (u x)| + eGradNorm u x)^2 := by
        have hI : |gaussianIsoProfile (u x)| ≥ 0 := abs_nonneg _
        have hN : eGradNorm u x ≥ 0 := eGradNorm_nonneg u x
        have h_sq : (gaussianIsoProfile (u x))^2 = |gaussianIsoProfile (u x)|^2 := by rw [sq_abs]
        rw [h_sq]
        nlinarith [sq_nonneg (|gaussianIsoProfile (u x)|), sq_nonneg (eGradNorm u x)]
      have h2 : Real.sqrt ((gaussianIsoProfile (u x))^2 + (eGradNorm u x)^2) ≤
          Real.sqrt ((|gaussianIsoProfile (u x)| + eGradNorm u x)^2) :=
        Real.sqrt_le_sqrt h1
      have h_sum_nonneg : 0 ≤ |gaussianIsoProfile (u x)| + eGradNorm u x :=
        add_nonneg (abs_nonneg _) (eGradNorm_nonneg u x)
      rw [Real.sqrt_sq h_sum_nonneg] at h2
      exact h2
    calc Real.sqrt ((gaussianIsoProfile (u x))^2 + (eGradNorm u x)^2)
        ≤ |gaussianIsoProfile (u x)| + eGradNorm u x := h_sqrt_le
      _ ≤ 1 + eGradNorm u x := by linarith [hI_bound x]
      _ ≤ 1 + C_grad * (1 + ‖x‖^m_grad) := by linarith [h_grad_poly x]
      _ ≤ (1 + C_grad) * (1 + ‖x‖^m_grad) := one_plus_mul_le_mul_one_plus C_grad _ (norm_rpow_nonneg x m_grad)
  obtain ⟨C, m, hC, hm, h_poly⟩ := h_bound
  -- Integrability from polynomial growth and measurability
  have h_meas : AEStronglyMeasurable (fun x => Real.sqrt
      ((gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x))^2 +
        (eGradNorm (ornsteinUhlenbeckEuc n t f) x)^2)) (gaussianMeasureEuc n) := by
    -- The integrand is continuous, hence a.e. strongly measurable.
    classical
    -- Work in the coordinate model.
    let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
    have hg_cont : Continuous g := hf_smooth.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))
    have hg_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖^m) := by
      -- Since `0 ≤ f ≤ 1`, we can take the trivial polynomial bound with `C = 1`, `m = 0`.
      refine ⟨1, 0, one_pos, le_rfl, fun y => ?_⟩
      have hy : 0 ≤ g y ∧ g y ≤ 1 := hf_range (WithLp.toLp 2 y)
      simp only [g, Real.rpow_zero]
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hPt_cont : Continuous (ornsteinUhlenbeck' n t g) :=
      ornsteinUhlenbeck'_continuous_poly t g hg_cont hg_bound
    have hu_cont : Continuous (ornsteinUhlenbeckEuc n t f) := by
      -- `ornsteinUhlenbeckEuc` is `ornsteinUhlenbeck'` transported through `WithLp`.
      change Continuous (fun x : GaussianSpaceEuc n => ornsteinUhlenbeck' n t g x.ofLp)
      exact hPt_cont.comp (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ))

    -- Continuity of the components of `eGrad u`, hence of `eGradNorm u`
    obtain ⟨Cgrad, mgrad, hCgrad, hmgrad, hf_grad_poly⟩ := hf_grad_growth
    have hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m) := by
      refine ⟨Cgrad, mgrad, hCgrad, hmgrad, ?_⟩
      intro i y
      have h := hf_grad_poly i (WithLp.toLp 2 y)
      -- `eGrad f (toLp y) i = gradient' g y i` and `(toLp y).ofLp = y`.
      simpa [eGrad, g] using h
    have hg_bounded : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := fun y => hf_range (WithLp.toLp 2 y)
    have hg_smooth : ContDiff ℝ 2 g := hf_smooth.comp PiLp.contDiff_toLp
    have hgrad_cont_coord : ∀ i, Continuous (fun y => gradient' (ornsteinUhlenbeck' n t g) y i) := by
      intro i
      exact gradient_ornsteinUhlenbeck'_continuous (n := n) t ht g hg_bounded hg_smooth hg_grad_growth i
    have heGrad_cont : ∀ i, Continuous (fun x => eGrad (ornsteinUhlenbeckEuc n t f) x i) := by
      intro i
      -- Reduce to continuity on the coordinate model and compose with `ofLp`.
      simpa [eGrad, ornsteinUhlenbeckEuc, g, Function.comp_def] using
        (hgrad_cont_coord i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ))
    have h_eGradNorm_cont : Continuous (fun x => eGradNorm (ornsteinUhlenbeckEuc n t f) x) := by
      -- `eGradNorm` is `sqrt` of a finite sum of continuous functions.
      unfold eGradNorm
      have h_sum_cont :
          Continuous (fun x =>
            ∑ i : Fin n, (eGrad (ornsteinUhlenbeckEuc n t f) x i)^2) := by
        simpa using (continuous_finsetSum (s := (Finset.univ : Finset (Fin n)))
          (f := fun i x => (eGrad (ornsteinUhlenbeckEuc n t f) x i)^2)
          (fun i _ => (heGrad_cont i).pow 2))
      simpa [Function.comp_def] using continuous_sqrt.comp h_sum_cont

    -- Continuity of `I(u(x))` using continuity of `I` on `[0,1]` and `u(x) ∈ [0,1]`.
    have hI_cont : Continuous (fun x => gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x)) := by
      apply ContinuousOn.comp_continuous gaussianIsoProfile_continuousOn hu_cont
      intro x
      have hu_range :=
        ornsteinUhlenbeckEuc_range_01 f hf_range t x
      exact ⟨hu_range.1, hu_range.2⟩

    -- Assemble the integrand.
    have h_inside_cont : Continuous (fun x =>
        (gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x))^2 +
          (eGradNorm (ornsteinUhlenbeckEuc n t f) x)^2) :=
      (hI_cont.pow 2).add (h_eGradNorm_cont.pow 2)
    exact (continuous_sqrt.comp h_inside_cont).aestronglyMeasurable
  exact polynomial_growth_integrable_gaussianMeasureEuc _ hm h_meas h_poly

/-! ### Bounds on the Bobkov weight and on the quantile -/

/-- If `u x ∈ [ε, 1 - ε]` with `0 < ε ≤ 1/2`, then `|bobkovWeightEuc u x| ≤ 1 / I(ε)`. -/
lemma bobkovWeightEuc_abs_le_inv_iso_of_mem_Icc_one_sub {n : ℕ}
    (u : GaussianSpaceEuc n → ℝ) (ε : ℝ)
    (hε_pos : 0 < ε) (hε_half : ε ≤ 1 / 2)
    {x : GaussianSpaceEuc n} (hu : u x ∈ Set.Icc ε (1 - ε)) :
    |bobkovWeightEuc u x| ≤ (gaussianIsoProfile ε)⁻¹ := by
  have hI_ε_pos : gaussianIsoProfile ε > 0 :=
    gaussianIsoProfile_pos ⟨hε_pos, by linarith⟩
  by_cases h : bobkovRadicandEuc u x > 0
  · simp only [bobkovWeightEuc, h, ite_true]
    have hI_u_ge : gaussianIsoProfile (u x) ≥ gaussianIsoProfile ε :=
      gaussianIsoProfile_ge_of_mem_Icc hε_pos hε_half hu
    have h_sqrt_ge : Real.sqrt (bobkovRadicandEuc u x) ≥ gaussianIsoProfile ε := by
      have hI_sq : (gaussianIsoProfile (u x)) ^ 2 ≥ (gaussianIsoProfile ε) ^ 2 :=
        sq_le_sq' (by linarith) hI_u_ge
      have hrad :
          bobkovRadicandEuc u x ≥ (gaussianIsoProfile ε) ^ 2 := by
        simp only [bobkovRadicandEuc]
        linarith [hI_sq, sq_nonneg (eGradNorm u x)]
      calc
        Real.sqrt (bobkovRadicandEuc u x)
            ≥ Real.sqrt ((gaussianIsoProfile ε) ^ 2) := Real.sqrt_le_sqrt hrad
        _ = gaussianIsoProfile ε := Real.sqrt_sq (le_of_lt hI_ε_pos)
    rw [abs_of_nonneg (by positivity)]
    simpa [one_div] using one_div_le_one_div_of_le hI_ε_pos h_sqrt_ge
  · simp only [bobkovWeightEuc, h, ite_false, abs_zero]
    positivity

/-- When `u` takes values in `[ε, 1-ε]` uniformly, the Bobkov weight `1/√(I² + ‖∇u‖²)` is bounded.

Since `I(u) ≥ I(ε) > 0` for `u ∈ [ε, 1-ε]`, the weight is at most `1/I(ε)`. -/
lemma bobkovWeight_bounded_of_uniform_interior {n : ℕ}
    (u : GaussianSpaceEuc n → ℝ)
    (ε : ℝ) (hε_pos : 0 < ε) (hε_half : ε ≤ 1/2)
    (hu_unif : ∀ x, ε ≤ u x ∧ u x ≤ 1 - ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, |bobkovWeightEuc u x| ≤ B := by
  have hI_ε_pos : gaussianIsoProfile ε > 0 :=
    gaussianIsoProfile_pos ⟨hε_pos, by linarith⟩
  use 1 / gaussianIsoProfile ε, by positivity
  intro x
  have hu_mem : u x ∈ Set.Icc ε (1 - ε) := hu_unif x
  simpa [one_div] using
    bobkovWeightEuc_abs_le_inv_iso_of_mem_Icc_one_sub u ε hε_pos hε_half hu_mem

/-- If `u` takes values in `[ε, 1 - ε]` with `0 < ε ≤ 1/2`, then `Φ⁻¹ ∘ u` is bounded. -/
lemma stdNormalQuantile_bounded_of_uniform_interior {n : ℕ}
    (u : GaussianSpaceEuc n → ℝ)
    (ε : ℝ) (hε_pos : 0 < ε) (hε_half : ε ≤ 1/2)
    (hu_unif : ∀ x, ε ≤ u x ∧ u x ≤ 1 - ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, |stdNormalQuantile (u x)| ≤ B := by
  refine ⟨|stdNormalQuantile ε| + 1, by positivity, fun x => ?_⟩
  have hu_mem : u x ∈ Set.Icc ε (1 - ε) := hu_unif x
  exact
    (stdNormalQuantile_abs_le_abs_of_mem_Icc_one_sub hε_pos hε_half hu_mem).trans
      (by linarith)

end Gaussian
