import Gaussian.RobustBorell.Poincare.SideVtBasics
import Gaussian.RobustBorell.Poincare.VtHermiteData

/-!
# Hermite/Poincaré hypotheses for `v_t`

Let `f` be `C²`, `[0,1]`-valued with polynomially growing gradient, and uniformly interior:
`ε ≤ f ≤ 1 - ε` for some `0 < ε ≤ 1/2`. Then for `t > 0` the function `v_t = Φ⁻¹ ∘ P_t f`
satisfies the hypotheses `HermitePoincareData` of the Poincaré step in Section 6 of Mossel–Neeman,
*Robust optimality of Gaussian noise stability*: `v_t` is bounded, `v_t`, its derivative and its
products with Hermite polynomials have polynomial growth, the degree-one coefficient identity
`hv_deg1` holds, and so does the shifted-gradient coefficient identity `hv_gradCoeff`. The main
results are `vtHermitePoincareData_of_uniformInterior`, `vtHermiteAffineData_of_uniformInterior`
and their versions for all `t > 0`.
-/

namespace Gaussian.RobustBorell

open Classical
open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

section HermiteSideConditions

open OrnsteinUhlenbeck
open scoped BigOperators


open OrnsteinUhlenbeck
open scoped BigOperators

/-- Pointwise bound for `v_t` under a uniform interior bound on `f`. -/
lemma norm_v_t_le_const_of_uniformInterior
    (t : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (ε : ℝ) (hε : 0 < ε) (_hε_half : ε ≤ 1 / 2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : Fin n → ℝ, ‖v_t t f x‖ ≤ M := by
  classical
  let q0 : ℝ := stdNormalQuantile ε
  let q1 : ℝ := stdNormalQuantile (1 - ε)
  let M0 : ℝ := max |q0| |q1|
  have hM0 : 0 ≤ M0 := by
    have : 0 ≤ |q0| := abs_nonneg _
    exact this.trans (le_max_left _ _)
  refine ⟨M0 + 1, by linarith [hM0], ?_⟩
  intro x
  have hxPt :
      ε ≤ ornsteinUhlenbeck' n t f x ∧ ornsteinUhlenbeck' n t f x ≤ 1 - ε :=
    ornsteinUhlenbeck'_mem_Icc (n := n) (t := t) (f := f) (a := ε) (b := 1 - ε)
      (hf := hf_uniform_interior) (hf_meas := hf_meas) x
  have hε_lt1 : ε < 1 := uniformInterior_eps_lt_one hε _hε_half
  have h1mε_pos : 0 < 1 - ε := uniformInterior_one_sub_pos hε _hε_half
  have h1mε_lt1 : 1 - ε < 1 := uniformInterior_one_sub_lt_one hε
  have hp0 : 0 < ornsteinUhlenbeck' n t f x := lt_of_lt_of_le hε hxPt.1
  have hp1 : ornsteinUhlenbeck' n t f x < 1 := lt_of_le_of_lt hxPt.2 h1mε_lt1
  have hlow :
      q0 ≤ stdNormalQuantile (ornsteinUhlenbeck' n t f x) := by
    refine stdNormalQuantile_monotone_on ε (ornsteinUhlenbeck' n t f x)
        hε hε_lt1 hp0 hp1 ?_
    exact hxPt.1
  have hupp :
      stdNormalQuantile (ornsteinUhlenbeck' n t f x) ≤ q1 := by
    refine stdNormalQuantile_monotone_on (ornsteinUhlenbeck' n t f x) (1 - ε)
        hp0 hp1 h1mε_pos h1mε_lt1 ?_
    exact hxPt.2
  have habs :
      |stdNormalQuantile (ornsteinUhlenbeck' n t f x)| ≤ M0 :=
    abs_le_max_abs_abs hlow hupp
  have hnorm :
      ‖v_t t f x‖ ≤ M0 := by
    simpa [v_t, v_t', Function.comp_apply, q0, q1, M0, Real.norm_eq_abs] using habs
  have hM0 : M0 ≤ M0 + 1 := by linarith
  exact hnorm.trans hM0

/-- Polynomial growth (exponent 0) for `v_t` under a uniform interior bound on `f`. -/
lemma v_t_has_poly_growth_of_uniformInterior
    (t : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (ε : ℝ) (hε : 0 < ε) (_hε_half : ε ≤ 1 / 2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖v_t t f x‖ ≤ C * (1 + ‖x‖ ^ m) := by
  rcases norm_v_t_le_const_of_uniformInterior (n := n) (t := t) (f := f) (hf_meas := hf_meas)
      (ε := ε) (hε := hε) (_hε_half := _hε_half) hf_uniform_interior with ⟨M, hMpos, hM⟩
  refine ⟨M, 0, hMpos, le_rfl, ?_⟩
  intro x
  have htwo : (1 + ‖x‖ ^ (0 : ℝ)) = 2 := by
    simp [Real.rpow_zero, one_add_one_eq_two]
  have hMle : M ≤ M * 2 := by
    have hM0 : 0 ≤ M := le_of_lt hMpos
    nlinarith [hM0]
  have hMle' : M ≤ M * (1 + ‖x‖ ^ (0 : ℝ)) := by
    rw [htwo]
    exact hMle
  exact (hM x).trans hMle'

/-- Polynomial growth for `fderiv (v_t t f)` under the smoothness and uniform interior
hypotheses. -/
lemma fderiv_v_t_has_poly_growth_of_uniformInterior
    (t : ℝ) (ht : 0 < t) (f : (Fin n → ℝ) → ℝ)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε : ℝ) (hε : 0 < ε)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖fderiv ℝ (v_t t f) x‖ ≤ C * (1 + ‖x‖ ^ m) := by
  have hv_smooth : ContDiff ℝ 1 (v_t t f) :=
    contDiff_v_t_of_uniformInterior (n := n) (t := t) (ht := ht) (f := f)
      (hf_smooth := hf_smooth) (hf_grad_growth := hf_grad_growth) (hf_range := hf_range)
      (ε := ε) (hε := hε) (hf_uniform_interior := hf_uniform_interior)
  have hv_grad_bound : ∀ i x, ‖gradient' (v_t t f) x i‖ ≤ (k_t t) * (1 + ‖x‖ ^ (0 : ℝ)) := by
    intro i x
    have hPt_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1 :=
      ornsteinUhlenbeck'_mem_Ioo_of_uniformInterior (n := n) (t := t) (f := f)
        hf_smooth.continuous.measurable (ε := ε) (hε := hε) hf_uniform_interior
    have habs : |gradient' (v_t t f) x i| ≤ k_t t :=
      abs_gradient_v_t_le_k_t_of_halfspace_extremality_smooth (n := n) (t := t) ht (f := f)
        (hf_smooth := hf_smooth) (hf_bound := fun y => ⟨(hf_range y).1, (hf_range y).2⟩)
        (hf_grad_growth := hf_grad_growth) (hf_interior := hPt_interior) x i
    have hnorm : ‖gradient' (v_t t f) x i‖ ≤ k_t t := by
      simpa [Real.norm_eq_abs] using habs
    have hk0 : 0 ≤ k_t t := (k_t_pos t ht).le
    have htwo : (1 + ‖x‖ ^ (0 : ℝ)) = 2 := by
      simp [Real.rpow_zero, one_add_one_eq_two]
    have hk_le : k_t t ≤ (k_t t) * (1 + ‖x‖ ^ (0 : ℝ)) := by
      have : k_t t ≤ (k_t t) * 2 := by nlinarith [hk0]
      rw [htwo]
      exact this
    exact hnorm.trans hk_le
  -- Convert coordinate gradient bounds to an `fderiv` bound.
  have hv_fderiv_bound :
      ∀ x, ‖fderiv ℝ (v_t t f) x‖ ≤ (n : ℝ) * (k_t t) * (1 + ‖x‖ ^ (0 : ℝ)) :=
    OrnsteinUhlenbeck.norm_fderiv_le_of_forall_norm_gradient_le (n := n) (g := v_t t f) hv_smooth
      (C := k_t t) (m := (0 : ℝ)) hv_grad_bound
  -- Make the constant positive (use `n.succ` to avoid the `n=0` edge case).
  refine ⟨(n.succ : ℝ) * k_t t, 0, ?_, le_rfl, ?_⟩
  · exact mul_pos (Nat.cast_pos.2 (Nat.succ_pos _)) (k_t_pos t ht)
  intro x
  have hk0 : 0 ≤ k_t t := (k_t_pos t ht).le
  have hn : (n : ℝ) * k_t t ≤ (n.succ : ℝ) * k_t t := by
    have : (n : ℝ) ≤ (n.succ : ℝ) := by exact_mod_cast Nat.le_succ n
    exact mul_le_mul_of_nonneg_right this hk0
  have hfac : 0 ≤ (1 + ‖x‖ ^ (0 : ℝ)) := by simp [Real.rpow_zero]
  have hn' :
      (n : ℝ) * k_t t * (1 + ‖x‖ ^ (0 : ℝ)) ≤
        (n.succ : ℝ) * k_t t * (1 + ‖x‖ ^ (0 : ℝ)) :=
    mul_le_mul_of_nonneg_right hn hfac
  exact (hv_fderiv_bound x).trans hn'

/-- The degree-one coefficient identity for `v_t`, `t > 0`: `E[∂ᵢ v_t]` equals the Hermite
coefficient of `v_t` at the unit multi-index `eᵢ`. -/
lemma hv_deg1_v_t_of_uniformInterior_core
    (t : ℝ) (ht : 0 < t) (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε) :
    ∀ i : Fin n,
      expectedGradient (n := n) (v_t t f) i =
        hermiteCoeff (n := n) (v_t t f) (unitMultiIndex (n := n) i) := by
  intro i
  have hv_smooth : ContDiff ℝ 1 (v_t t f) :=
    contDiff_v_t_of_uniformInterior (n := n) (t := t) (ht := ht) (f := f)
      (hf_smooth := hf_smooth) (hf_grad_growth := hf_grad_growth) (hf_range := hf_range)
      (ε := ε) (hε := hε) (hf_uniform_interior := hf_uniform_interior)
  have hv_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖v_t t f x‖ ≤ C * (1 + ‖x‖ ^ m) :=
    v_t_has_poly_growth_of_uniformInterior (n := n) (t := t) (f := f) (hf_meas := hf_meas)
      (ε := ε) (hε := hε) (_hε_half := hε_half) hf_uniform_interior
  have hv_fderiv_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖fderiv ℝ (v_t t f) x‖ ≤ C * (1 + ‖x‖ ^ m) :=
    fderiv_v_t_has_poly_growth_of_uniformInterior (n := n) (t := t) (ht := ht) (f := f)
      (hf_smooth := hf_smooth) (hf_grad_growth := hf_grad_growth) (hf_range := hf_range)
      (ε := ε) (hε := hε) hf_uniform_interior
  simpa using
    Hermite.expectedGradient_eq_hermiteCoeff_unitMultiIndex (n := n) (f := v_t t f) (i := i)
      (hf_smooth := hv_smooth) (hf_growth := hv_growth) (hf_fderiv_growth := hv_fderiv_growth)

/-- The degree-one coefficient identity `hv_deg1` for `v_t`, for `t ∈ (0,1)`. -/
lemma hv_deg1_v_t_of_uniformInterior
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε) :
    ∀ i : Fin n,
      expectedGradient (n := n) (v_t t f) i =
        hermiteCoeff (n := n) (v_t t f) (unitMultiIndex (n := n) i) := by
  exact hv_deg1_v_t_of_uniformInterior_core (n := n) (t := t) (ht := ht.1) (f := f)
    (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf_grad_growth := hf_grad_growth)
    (hf_range := hf_range) (ε := ε) (hε := hε) (hε_half := hε_half)
    (hf_uniform_interior := hf_uniform_interior)

/-!
### Variants with only `0 < t`

Versions of the lemmas above for every `t > 0`, used where the Ornstein–Uhlenbeck time can exceed
`1` (for example in the set-level conclusion).
-/

/-- The degree-one coefficient identity `hv_deg1` for `v_t`, for every `t > 0`. -/
lemma hv_deg1_v_t_of_uniformInterior_of_pos
    (t : ℝ) (ht : 0 < t) (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε) :
    ∀ i : Fin n,
      expectedGradient (n := n) (v_t t f) i =
        hermiteCoeff (n := n) (v_t t f) (unitMultiIndex (n := n) i) := by
  exact hv_deg1_v_t_of_uniformInterior_core (n := n) (t := t) (ht := ht) (f := f)
    (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf_grad_growth := hf_grad_growth)
    (hf_range := hf_range) (ε := ε) (hε := hε) (hε_half := hε_half)
    (hf_uniform_interior := hf_uniform_interior)

/-- Growth bound for `x ↦ v_t(x) * H_α(x)`, used for the Hermite derivative-coefficient
identity. -/
lemma v_t_mul_hermiteMulti_has_poly_growth_of_uniformInterior
    (t : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε)
    (α : Fin n → ℕ) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Fin n → ℝ, ‖(v_t t f x) * hermiteMulti (n := n) α x‖ ≤ C * (1 + ‖x‖ ^ m) := by
  classical
  rcases norm_v_t_le_const_of_uniformInterior (n := n) (t := t) (f := f) (hf_meas := hf_meas)
      (ε := ε) (hε := hε) (_hε_half := hε_half) hf_uniform_interior with ⟨Mv, hMv, hMv_bd⟩
  rcases hermiteMulti_polyGrowth (n := n) (α := α) with ⟨CH, mH, hCH, hmH, hH⟩
  refine ⟨Mv * CH, mH, mul_pos hMv hCH, hmH, ?_⟩
  intro x
  have hMv0 : 0 ≤ Mv := hMv.le
  calc
    ‖(v_t t f x) * hermiteMulti (n := n) α x‖
        = ‖v_t t f x‖ * ‖hermiteMulti (n := n) α x‖ := by simp [norm_mul]
    _ ≤ Mv * ‖hermiteMulti (n := n) α x‖ := by
          gcongr
          exact hMv_bd x
    _ ≤ Mv * (CH * (1 + ‖x‖ ^ mH)) := by
          gcongr
          exact hH x
    _ = (Mv * CH) * (1 + ‖x‖ ^ mH) := by ring

/-- Growth bound for the Fréchet derivative of `x ↦ v_t(x) * H_α(x)`. -/
lemma fderiv_v_t_mul_hermiteMulti_has_poly_growth_of_uniformInterior
    (t : ℝ) (ht : 0 < t) (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε)
    (α : Fin n → ℕ) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Fin n → ℝ,
        ‖fderiv ℝ (fun z : Fin n → ℝ => v_t t f z * hermiteMulti (n := n) α z) x‖ ≤
          C * (1 + ‖x‖ ^ m) := by
  classical
  have hv_smooth : ContDiff ℝ 1 (v_t t f) :=
    contDiff_v_t_of_uniformInterior (n := n) (t := t) (ht := ht) (f := f)
      (hf_smooth := hf_smooth) (hf_grad_growth := hf_grad_growth) (hf_range := hf_range)
      (ε := ε) (hε := hε) (hf_uniform_interior := hf_uniform_interior)
  have hH_smooth : ContDiff ℝ 1 (fun z : Fin n → ℝ => hermiteMulti (n := n) α z) := by
    simpa using (Hermite.contDiff_hermiteMulti (n := n) α (1 : WithTop ℕ∞))
  have hg_smooth :
      ContDiff ℝ 1 (fun z : Fin n → ℝ => v_t t f z * hermiteMulti (n := n) α z) := by
    simpa using hv_smooth.mul hH_smooth

  rcases norm_v_t_le_const_of_uniformInterior (n := n) (t := t) (f := f) (hf_meas := hf_meas)
      (ε := ε) (hε := hε) (_hε_half := hε_half) hf_uniform_interior with ⟨Mv, hMv, hMv_bd⟩

  have hPt_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1 :=
    ornsteinUhlenbeck'_mem_Ioo_of_uniformInterior (n := n) (t := t) (f := f)
      hf_smooth.continuous.measurable (ε := ε) (hε := hε) hf_uniform_interior

  have hgrad_vt : ∀ i x, ‖gradient' (v_t t f) x i‖ ≤ k_t t := by
    intro i x
    have habs : |gradient' (v_t t f) x i| ≤ k_t t :=
      abs_gradient_v_t_le_k_t_of_halfspace_extremality_smooth (n := n) (t := t) ht (f := f)
        (hf_smooth := hf_smooth) (hf_bound := fun y => ⟨(hf_range y).1, (hf_range y).2⟩)
        (hf_grad_growth := hf_grad_growth) (hf_interior := hPt_interior) x i
    simpa [Real.norm_eq_abs] using habs

  -- Growth of `H_α`.
  rcases hermiteMulti_polyGrowth (n := n) (α := α) with ⟨CH, mH, hCH, hmH, hH⟩

  -- For each coordinate `i`, pick a polynomial growth bound for `∂ᵢ H_α`.
  have hgradH_ex :
      ∀ i : Fin n, ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x : Fin n → ℝ,
          ‖gradient' (fun z : Fin n → ℝ => hermiteMulti (n := n) α z) x i‖ ≤ C * (1 + ‖x‖ ^ m) :=
    fun i => hermiteMulti_grad_has_poly_growth (n := n) α i
  classical
  choose CHg mHg hCHg hmHg hHg using hgradH_ex

  let mGSum : ℝ := ∑ i : Fin n, mHg i
  let m : ℝ := mH + mGSum

  have hmGSum : 0 ≤ mGSum := by
    classical
    refine Finset.sum_nonneg ?_
    intro i hi
    exact hmHg i
  have hm : 0 ≤ m := add_nonneg hmH hmGSum

  have hmH_le : mH ≤ m := le_add_of_nonneg_right hmGSum
  have hmHg_le : ∀ i, mHg i ≤ m := by
    classical
    intro i
    have hsum : mHg i ≤ mGSum := by
      -- Each term is bounded by the sum of nonnegative terms.
      simpa [mGSum] using
        (Finset.single_le_sum (f := fun j : Fin n => mHg j)
          (by intro j hj; exact hmHg j)
          (Finset.mem_univ i))
    exact hsum.trans (le_add_of_nonneg_left hmH)

  -- A uniform constant dominating all `CHg i`.
  let CHgSum : ℝ := ∑ i : Fin n, CHg i
  have hCHgSum0 : 0 ≤ CHgSum := by
    classical
    refine Finset.sum_nonneg ?_
    intro i hi
    exact (le_of_lt (hCHg i))
  have hCHg_le_sum : ∀ i, CHg i ≤ CHgSum := by
    classical
    intro i
    -- Each term is bounded by the sum of nonnegative terms.
    have h0 : 0 ≤ CHg i := le_of_lt (hCHg i)
    simpa [CHgSum] using
      (Finset.single_le_sum (f := fun j : Fin n => CHg j) (by intro j hj; exact le_of_lt (hCHg j))
        (Finset.mem_univ i))

  -- Upgrade `1 + r^a` to `2 * (1 + r^b)` when `a ≤ b` and `a ≥ 0`.
  have one_add_rpow_le_two_mul_one_add_rpow {r a b : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hab : a ≤ b) :
      1 + r ^ a ≤ 2 * (1 + r ^ b) := by
    have h : r ^ a ≤ 1 + r ^ b := rpow_le_one_add_rpow_of_le (r := r) hr ha hab
    have hb0 : 0 ≤ r ^ b := Real.rpow_nonneg hr _
    linarith

  -- Coordinate gradient bound for the product, with exponent `m`.
  have hgrad_prod :
      ∀ i x,
        ‖gradient' (fun z : Fin n → ℝ => v_t t f z * hermiteMulti (n := n) α z) x i‖ ≤
          (2 * (k_t t * CH + Mv * CHgSum)) * (1 + ‖x‖ ^ m) := by
    intro i x
    have hv_diff : DifferentiableAt ℝ (v_t t f) x := hv_smooth.differentiable_one.differentiableAt
    have hH_diff : DifferentiableAt ℝ (fun z : Fin n → ℝ => hermiteMulti (n := n) α z) x :=
      hH_smooth.differentiable_one.differentiableAt
    have hmul :
        gradient' (fun z : Fin n → ℝ => v_t t f z * hermiteMulti (n := n) α z) x i =
          gradient' (v_t t f) x i * hermiteMulti (n := n) α x +
            v_t t f x * gradient' (fun z : Fin n → ℝ => hermiteMulti (n := n) α z) x i := by
      change gradient' ((v_t t f) * (fun z : Fin n → ℝ => hermiteMulti (n := n) α z)) x i =
        gradient' (v_t t f) x i * hermiteMulti (n := n) α x +
          v_t t f x * gradient' (fun z : Fin n → ℝ => hermiteMulti (n := n) α z) x i
      exact gradient'_mul (n := n) (f := v_t t f)
        (g := fun z : Fin n → ℝ => hermiteMulti (n := n) α z) x hv_diff hH_diff i
    have hH_up : ‖hermiteMulti (n := n) α x‖ ≤ (2 * CH) * (1 + ‖x‖ ^ m) := by
      have hr : 0 ≤ ‖x‖ := norm_nonneg _
      have hstep : 1 + ‖x‖ ^ mH ≤ 2 * (1 + ‖x‖ ^ m) :=
        one_add_rpow_le_two_mul_one_add_rpow (r := ‖x‖) hr hmH hmH_le
      have hCH0 : 0 ≤ CH := le_of_lt hCH
      calc
        ‖hermiteMulti (n := n) α x‖ ≤ CH * (1 + ‖x‖ ^ mH) := hH x
        _ ≤ CH * (2 * (1 + ‖x‖ ^ m)) := by gcongr
        _ = (2 * CH) * (1 + ‖x‖ ^ m) := by ring
    have hgradH_up :
        ‖gradient' (fun z : Fin n → ℝ => hermiteMulti (n := n) α z) x i‖ ≤
          (2 * CHgSum) * (1 + ‖x‖ ^ m) := by
      have hr : 0 ≤ ‖x‖ := norm_nonneg _
      have hstep : 1 + ‖x‖ ^ (mHg i) ≤ 2 * (1 + ‖x‖ ^ m) :=
        one_add_rpow_le_two_mul_one_add_rpow (r := ‖x‖) hr (hmHg i) (hmHg_le i)
      have hCi : CHg i ≤ CHgSum := hCHg_le_sum i
      have hCi0 : 0 ≤ CHg i := le_of_lt (hCHg i)
      have hCiSum0 : 0 ≤ CHgSum := hCHgSum0
      calc
        ‖gradient' (fun z : Fin n → ℝ => hermiteMulti (n := n) α z) x i‖
            ≤ CHg i * (1 + ‖x‖ ^ (mHg i)) := hHg i x
        _ ≤ CHg i * (2 * (1 + ‖x‖ ^ m)) := by gcongr
        _ ≤ CHgSum * (2 * (1 + ‖x‖ ^ m)) := by
              exact mul_le_mul_of_nonneg_right hCi (by positivity)
        _ = (2 * CHgSum) * (1 + ‖x‖ ^ m) := by ring
    have hk0 : 0 ≤ k_t t := (k_t_pos t ht).le
    have hMv0 : 0 ≤ Mv := hMv.le
    have hCH0 : 0 ≤ CH := le_of_lt hCH
    have hCHgSum0 : 0 ≤ CHgSum := hCHgSum0
    calc
      ‖gradient' (fun z : Fin n → ℝ => v_t t f z * hermiteMulti (n := n) α z) x i‖
          = ‖gradient' (v_t t f) x i * hermiteMulti (n := n) α x +
              v_t t f x * gradient' (fun z : Fin n → ℝ => hermiteMulti (n := n) α z) x i‖ := by
              simp only [hmul, norm_eq_abs]
      _ ≤ ‖gradient' (v_t t f) x i‖ * ‖hermiteMulti (n := n) α x‖ +
            ‖v_t t f x‖ * ‖gradient' (fun z : Fin n → ℝ => hermiteMulti (n := n) α z) x i‖ := by
          -- triangle inequality + `‖a*b‖ = ‖a‖*‖b‖`
          have := norm_add_le (gradient' (v_t t f) x i * hermiteMulti (n := n) α x)
            (v_t t f x * gradient' (fun z : Fin n → ℝ => hermiteMulti (n := n) α z) x i)
          simpa [norm_mul, mul_add] using this
      _ ≤ (k_t t) * ((2 * CH) * (1 + ‖x‖ ^ m)) + Mv * ((2 * CHgSum) * (1 + ‖x‖ ^ m)) := by
          have h1 := hgrad_vt i x
          have h2 := hMv_bd x
          -- Multiply inequalities on each product term.
          have hleft :
              ‖gradient' (v_t t f) x i‖ * ‖hermiteMulti (n := n) α x‖ ≤
                (k_t t) * ((2 * CH) * (1 + ‖x‖ ^ m)) :=
            mul_le_mul h1 hH_up (norm_nonneg _) hk0
          have hright :
              ‖v_t t f x‖ * ‖gradient' (fun z : Fin n → ℝ => hermiteMulti (n := n) α z) x i‖ ≤
                Mv * ((2 * CHgSum) * (1 + ‖x‖ ^ m)) :=
            mul_le_mul h2 hgradH_up (norm_nonneg _) hMv0
          linarith
      _ = (2 * (k_t t * CH + Mv * CHgSum)) * (1 + ‖x‖ ^ m) := by ring

  -- Convert the coordinate bounds into an `fderiv` bound.
  refine ⟨(n.succ : ℝ) * (2 * (k_t t * CH + Mv * CHgSum)), m, ?_, hm, ?_⟩
  · have hkpos : 0 < k_t t := k_t_pos t ht
    have hpos : 0 < 2 * (k_t t * CH + Mv * CHgSum) := by
      have : 0 < k_t t * CH := mul_pos hkpos hCH
      have : 0 ≤ Mv * CHgSum := mul_nonneg hMv.le hCHgSum0
      nlinarith
    exact mul_pos (Nat.cast_pos.2 (Nat.succ_pos _)) hpos
  intro x
  have hfderiv0 :
      ‖fderiv ℝ (fun z : Fin n → ℝ => v_t t f z * hermiteMulti (n := n) α z) x‖ ≤
        (n : ℝ) * (2 * (k_t t * CH + Mv * CHgSum)) * (1 + ‖x‖ ^ m) :=
    OrnsteinUhlenbeck.norm_fderiv_le_of_forall_norm_gradient_le (n := n)
      (g := fun z : Fin n → ℝ => v_t t f z * hermiteMulti (n := n) α z)
      hg_smooth (C := (2 * (k_t t * CH + Mv * CHgSum))) (m := m) hgrad_prod x
  have hn : (n : ℝ) ≤ (n.succ : ℝ) := by exact_mod_cast Nat.le_succ n
  have hfac : 0 ≤ (2 * (k_t t * CH + Mv * CHgSum)) * (1 + ‖x‖ ^ m) := by
    have : 0 ≤ 2 * (k_t t * CH + Mv * CHgSum) := by
      have hk0 : 0 ≤ k_t t := (k_t_pos t ht).le
      have hCH0 : 0 ≤ CH := le_of_lt hCH
      have : 0 ≤ k_t t * CH := mul_nonneg hk0 hCH0
      have : 0 ≤ Mv * CHgSum := mul_nonneg hMv.le hCHgSum0
      nlinarith
    have : 0 ≤ (1 + ‖x‖ ^ m) := by
      have : 0 ≤ ‖x‖ ^ m := Real.rpow_nonneg (norm_nonneg _) _
      linarith
    nlinarith
  have hn' :
      (n : ℝ) * (2 * (k_t t * CH + Mv * CHgSum)) * (1 + ‖x‖ ^ m) ≤
        (n.succ : ℝ) * (2 * (k_t t * CH + Mv * CHgSum)) * (1 + ‖x‖ ^ m) := by
    have : (n : ℝ) * ((2 * (k_t t * CH + Mv * CHgSum)) * (1 + ‖x‖ ^ m)) ≤
        (n.succ : ℝ) * ((2 * (k_t t * CH + Mv * CHgSum)) * (1 + ‖x‖ ^ m)) :=
      mul_le_mul_of_nonneg_right hn hfac
    simpa [mul_assoc] using this
  exact hfderiv0.trans hn'

/-- The shifted-gradient coefficient identity for `v_t`, `t > 0`: the Hermite coefficients of
`∂ᵢ v_t` satisfy `ĉ(∂ᵢ v_t, α) = √(αᵢ + 1) · ĉ(v_t, α + eᵢ)`. -/
lemma hv_gradCoeff_v_t_of_uniformInterior_core
    (t : ℝ) (ht : 0 < t) (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε) :
    ∀ i : Fin n, ∀ α : Fin n → ℕ,
      hermiteCoeff (n := n) (fun x => gradient' (v_t t f) x i) α =
        Real.sqrt (α i + 1 : ℝ) *
          hermiteCoeff (n := n) (v_t t f) (addUnit (n := n) α i) := by
  intro i α
  have hv_smooth : ContDiff ℝ 1 (v_t t f) :=
    contDiff_v_t_of_uniformInterior (n := n) (t := t) (ht := ht) (f := f)
      (hf_smooth := hf_smooth) (hf_grad_growth := hf_grad_growth) (hf_range := hf_range)
      (ε := ε) (hε := hε) (hf_uniform_interior := hf_uniform_interior)
  have hv_L2 : MemLp (v_t t f) 2 (gaussianPi n) :=
    memLp_v_t_two_of_uniformInterior (n := n) (t := t) (f := f) hf_meas
      (ε := ε) (hε := hε) (_hε_half := hε_half) hf_uniform_interior
  have hgrad_L2 : MemLp (fun x => gradient' (v_t t f) x i) 2 (gaussianPi n) :=
    memLp_grad_v_t_two_of_uniformInterior (n := n) (t := t) (ht := ht) (f := f)
      (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf_range := hf_range)
      (hf_grad_growth := hf_grad_growth) (ε := ε) (hε := hε) (_hε_half := hε_half)
      (hf_uniform_interior := hf_uniform_interior) i
  have hprod_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x,
        ‖(v_t t f x) * hermiteMulti (n := n) α x‖ ≤ C * (1 + ‖x‖ ^ m) :=
    v_t_mul_hermiteMulti_has_poly_growth_of_uniformInterior (n := n) (t := t) (f := f)
      (hf_meas := hf_meas) (ε := ε) (hε := hε) (hε_half := hε_half)
      (hf_uniform_interior := hf_uniform_interior) α
  have hprod_fderiv_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x,
        ‖fderiv ℝ (fun z : Fin n → ℝ => v_t t f z * hermiteMulti (n := n) α z) x‖ ≤
          C * (1 + ‖x‖ ^ m) :=
    fderiv_v_t_mul_hermiteMulti_has_poly_growth_of_uniformInterior (n := n) (t := t) (ht := ht)
      (f := f) (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf_grad_growth := hf_grad_growth)
      (hf_range := hf_range) (ε := ε) (hε := hε) (hε_half := hε_half)
      (hf_uniform_interior := hf_uniform_interior) α
  simpa using
    Hermite.hermiteCoeff_gradient_eq_sqrt_mul_hermiteCoeff_addUnit (n := n) (f := v_t t f)
      (i := i) (α := α) (hf_L2 := hv_L2) (hgrad_L2 := hgrad_L2) (hf_smooth := hv_smooth)
      (hprod_growth := hprod_growth) (hprod_fderiv_growth := hprod_fderiv_growth)

/-- The shifted-gradient coefficient identity `hv_gradCoeff` for `v_t`, for `t ∈ (0,1)`. -/
lemma hv_gradCoeff_v_t_of_uniformInterior
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε) :
    ∀ i : Fin n, ∀ α : Fin n → ℕ,
      hermiteCoeff (n := n) (fun x => gradient' (v_t t f) x i) α =
        Real.sqrt (α i + 1 : ℝ) *
          hermiteCoeff (n := n) (v_t t f) (addUnit (n := n) α i) := by
  exact hv_gradCoeff_v_t_of_uniformInterior_core (n := n) (t := t) (ht := ht.1) (f := f)
    (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf_grad_growth := hf_grad_growth)
    (hf_range := hf_range) (ε := ε) (hε := hε) (hε_half := hε_half)
    (hf_uniform_interior := hf_uniform_interior)

/-- The shifted-gradient coefficient identity `hv_gradCoeff` for `v_t`, for every `t > 0`. -/
lemma hv_gradCoeff_v_t_of_uniformInterior_of_pos
    (t : ℝ) (ht : 0 < t) (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε) :
    ∀ i : Fin n, ∀ α : Fin n → ℕ,
      hermiteCoeff (n := n) (fun x => gradient' (v_t t f) x i) α =
        Real.sqrt (α i + 1 : ℝ) *
          hermiteCoeff (n := n) (v_t t f) (addUnit (n := n) α i) := by
  exact hv_gradCoeff_v_t_of_uniformInterior_core (n := n) (t := t) (ht := ht) (f := f)
    (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf_grad_growth := hf_grad_growth)
    (hf_range := hf_range) (ε := ε) (hε := hε) (hε_half := hε_half)
    (hf_uniform_interior := hf_uniform_interior)

/-- For `t ∈ (0,1)` and uniformly interior `f` (`ε ≤ f ≤ 1 - ε`), `v_t t f` satisfies
`HermitePoincareData`. -/
theorem vtHermitePoincareData_of_uniformInterior
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε) :
    VtHermitePoincareData n t f where
  memLp :=
    memLp_v_t_two_of_uniformInterior (n := n) (t := t) (f := f) hf_meas
      (ε := ε) (hε := hε) (_hε_half := hε_half) hf_uniform_interior
  gradMemLp := fun i =>
    memLp_grad_v_t_two_of_uniformInterior (n := n) (t := t) (ht := ht.1) (f := f)
      (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf_range := hf_range)
      (hf_grad_growth := hf_grad_growth) (ε := ε) (hε := hε) (_hε_half := hε_half)
      (hf_uniform_interior := hf_uniform_interior) i
  deg1 :=
    hv_deg1_v_t_of_uniformInterior (n := n) (t := t) (ht := ht) (f := f)
      (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf_grad_growth := hf_grad_growth)
      (hf_range := hf_range) (ε := ε) (hε := hε) (hε_half := hε_half)
      (hf_uniform_interior := hf_uniform_interior)
  gradCoeff :=
    hv_gradCoeff_v_t_of_uniformInterior (n := n) (t := t) (ht := ht) (f := f)
      (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf_grad_growth := hf_grad_growth)
      (hf_range := hf_range) (ε := ε) (hε := hε) (hε_half := hε_half)
      (hf_uniform_interior := hf_uniform_interior)

/--
For `t ∈ (0,1)` and uniformly interior `f`, `v_t t f` satisfies `HermiteAffineData`: the
Hermite/Poincaré hypotheses, measurability, and integrability of the squared residual from the
affine approximation.
-/
theorem vtHermiteAffineData_of_uniformInterior
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε) :
    VtHermiteAffineData n t f := by
  let hdata : VtHermitePoincareData n t f :=
    vtHermitePoincareData_of_uniformInterior (n := n) (t := t) (ht := ht) (f := f)
      (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf_grad_growth := hf_grad_growth)
      (hf_range := hf_range) (ε := ε) (hε := hε) (hε_half := hε_half)
      (hf_uniform_interior := hf_uniform_interior)
  refine
    { toHermitePoincareData := hdata
      measurable := DerivativeLowerBound.measurable_v_t (n := n) t f hf_meas
      affineResidualIntegrable := ?_ }
  simpa [gaussianPi] using
    (integrable_sq_sub_affineOfExpectedGradient (n := n) (v := v_t t f) (hv_L2 := hdata.memLp))

/-- For every `t > 0` and uniformly interior `f`, `v_t t f` satisfies `HermitePoincareData`. -/
theorem vtHermitePoincareData_of_uniformInterior_of_pos
    (t : ℝ) (ht : 0 < t) (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε) :
    VtHermitePoincareData n t f where
  memLp :=
    memLp_v_t_two_of_uniformInterior (n := n) (t := t) (f := f) hf_meas
      (ε := ε) (hε := hε) (_hε_half := hε_half) hf_uniform_interior
  gradMemLp := fun i =>
    memLp_grad_v_t_two_of_uniformInterior (n := n) (t := t) (ht := ht) (f := f)
      (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf_range := hf_range)
      (hf_grad_growth := hf_grad_growth) (ε := ε) (hε := hε) (_hε_half := hε_half)
      (hf_uniform_interior := hf_uniform_interior) i
  deg1 :=
    hv_deg1_v_t_of_uniformInterior_of_pos (n := n) (t := t) (ht := ht) (f := f)
      (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf_grad_growth := hf_grad_growth)
      (hf_range := hf_range) (ε := ε) (hε := hε) (hε_half := hε_half)
      (hf_uniform_interior := hf_uniform_interior)
  gradCoeff :=
    hv_gradCoeff_v_t_of_uniformInterior_of_pos (n := n) (t := t) (ht := ht) (f := f)
      (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf_grad_growth := hf_grad_growth)
      (hf_range := hf_range) (ε := ε) (hε := hε) (hε_half := hε_half)
      (hf_uniform_interior := hf_uniform_interior)

/--
For every `t > 0` and uniformly interior `f`, `v_t t f` satisfies `HermiteAffineData`.
-/
theorem vtHermiteAffineData_of_uniformInterior_of_pos
    (t : ℝ) (ht : 0 < t) (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε) :
    VtHermiteAffineData n t f := by
  let hdata : VtHermitePoincareData n t f :=
    vtHermitePoincareData_of_uniformInterior_of_pos (n := n) (t := t) (ht := ht) (f := f)
      (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf_grad_growth := hf_grad_growth)
      (hf_range := hf_range) (ε := ε) (hε := hε) (hε_half := hε_half)
      (hf_uniform_interior := hf_uniform_interior)
  refine
    { toHermitePoincareData := hdata
      measurable := DerivativeLowerBound.measurable_v_t (n := n) t f hf_meas
      affineResidualIntegrable := ?_ }
  simpa [gaussianPi] using
    (integrable_sq_sub_affineOfExpectedGradient (n := n) (v := v_t t f) (hv_L2 := hdata.memLp))

end HermiteSideConditions

end

end Gaussian.RobustBorell
