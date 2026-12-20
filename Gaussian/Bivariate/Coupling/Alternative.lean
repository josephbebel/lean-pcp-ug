import Mathlib
import Gaussian.Bivariate.Defs

/-!
# An alternative coupling for the bivariate Gaussian

For `0 ≤ ρ ≤ 1` and i.i.d. standard Gaussians `X, Z₁, Z₂`, the pair
`(√ρ X + √(1-ρ) Z₁, √ρ X + √(1-ρ) Z₂)` has law `bivariateGaussian ρ`
(`bivariateGaussian_alt_coupling`). Its `n`-dimensional consequence
`triple_integral_eq_double_integral` rewrites `E[f(X') f(Y')]` over the triple coupling as
the corresponding integral over `ρ`-correlated pairs.
-/

namespace Gaussian
open _root_.MeasureTheory

/-- The linear map `(x, z₁, z₂) ↦ (√ρ x + √(1-ρ) z₁, √ρ x + √(1-ρ) z₂)` on `ℝ × ℝ²`, which
pushes three i.i.d. standard Gaussians to a `ρ`-correlated pair. -/
noncomputable def altCoupling1D (ρ : ℝ) : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × ℝ where
  toFun p :=
    (Real.sqrt ρ * p.1 + Real.sqrt (1 - ρ) * p.2.1,
      Real.sqrt ρ * p.1 + Real.sqrt (1 - ρ) * p.2.2)
  map_add' := by
    rintro ⟨x, z₁, z₂⟩ ⟨x', z₁', z₂'⟩
    ext <;> dsimp <;> ring
  map_smul' := by
    rintro c ⟨x, z₁, z₂⟩
    ext <;> dsimp <;> ring
  cont := by fun_prop

@[simp]
lemma altCoupling1D_apply (ρ : ℝ) (x : ℝ × (ℝ × ℝ)) :
    altCoupling1D ρ x =
      (Real.sqrt ρ * x.1 + Real.sqrt (1 - ρ) * x.2.1,
        Real.sqrt ρ * x.1 + Real.sqrt (1 - ρ) * x.2.2) :=
  rfl

lemma measurable_altCoupling1D (ρ : ℝ) : Measurable (altCoupling1D ρ) := by
  exact (altCoupling1D ρ).measurable

lemma measurable_prod_coord_mul {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf_meas : Measurable f) :
    Measurable (fun xy : Fin n → ℝ × ℝ => f (fun i => (xy i).1) * f (fun i => (xy i).2)) := by
  refine (hf_meas.comp ?_).mul (hf_meas.comp ?_)
  · exact Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))
  · exact Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i))

lemma norm_mul_f_le_of_bdd {n : ℕ} {f : (Fin n → ℝ) → ℝ} {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) (u v : Fin n → ℝ) :
    ‖f u * f v‖ ≤ M * M := by
  rw [Real.norm_eq_abs, abs_mul]
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (f (fun _ => 0))) (hM _)
  exact mul_le_mul (hM u) (hM v) (abs_nonneg _) hM_nonneg

lemma integrable_mul_f_of_bdd {n : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : (Fin n → ℝ) → ℝ}
    [IsFiniteMeasure μ]
    (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M)
    {u v : α → Fin n → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Integrable (fun a => f (u a) * f (v a)) μ := by
  obtain ⟨M, hM⟩ := hf_bdd
  exact Integrable.of_bound ((hf_meas.comp hu).mul (hf_meas.comp hv)).aestronglyMeasurable (M * M)
    (Filter.Eventually.of_forall (fun a => norm_mul_f_le_of_bdd (f := f) hM (u a) (v a)))

lemma _root_.measurable_stdCouplingVec (n : ℕ) (ρ : ℝ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      fun i => ρ * p.1 i + Real.sqrt (1 - ρ ^ 2) * p.2 i) := by
  exact Measurable.of_eval fun i =>
    (measurable_const.mul (measurable_pi_apply i |>.comp measurable_fst)).add
      (measurable_const.mul (measurable_pi_apply i |>.comp measurable_snd))

lemma measurable_altLeftVec (n : ℕ) (ρ : ℝ) (x : Fin n → ℝ) :
    Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
      fun i => Real.sqrt ρ * x i + Real.sqrt (1 - ρ) * z.1 i) := by
  exact Measurable.of_eval fun i =>
    (measurable_const.mul measurable_const).add
      (measurable_const.mul (measurable_pi_apply i |>.comp measurable_fst))

lemma measurable_altRightVec (n : ℕ) (ρ : ℝ) (x : Fin n → ℝ) :
    Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
      fun i => Real.sqrt ρ * x i + Real.sqrt (1 - ρ) * z.2 i) := by
  exact Measurable.of_eval fun i =>
    (measurable_const.mul measurable_const).add
      (measurable_const.mul (measurable_pi_apply i |>.comp measurable_snd))

lemma measurable_altLeftVecTriple (n : ℕ) (ρ : ℝ) :
    Measurable (fun xz : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) =>
      fun i => Real.sqrt ρ * xz.1 i + Real.sqrt (1 - ρ) * xz.2.1 i) := by
  exact Measurable.of_eval fun i =>
    (measurable_const.mul (measurable_pi_apply i |>.comp measurable_fst)).add
      (measurable_const.mul (measurable_pi_apply i |>.comp (measurable_fst.comp measurable_snd)))

lemma measurable_altRightVecTriple (n : ℕ) (ρ : ℝ) :
    Measurable (fun xz : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) =>
      fun i => Real.sqrt ρ * xz.1 i + Real.sqrt (1 - ρ) * xz.2.2 i) := by
  exact Measurable.of_eval fun i =>
    (measurable_const.mul (measurable_pi_apply i |>.comp measurable_fst)).add
      (measurable_const.mul (measurable_pi_apply i |>.comp (measurable_snd.comp measurable_snd)))

/-- **Alternative coupling for the bivariate Gaussian.** For `0 ≤ ρ ≤ 1`, the law of
`(√ρ X + √(1-ρ) Z₁, √ρ X + √(1-ρ) Z₂)`, where `X, Z₁, Z₂` are i.i.d. standard Gaussians, is
`bivariateGaussian ρ`.

Both pairs are centered Gaussian vectors with unit variances and covariance `ρ`:
`Var(√ρ X + √(1-ρ) Z₁) = ρ + (1-ρ) = 1` and the covariance of the two coordinates is
`ρ · Var(X) = ρ`. The proof compares characteristic functions. -/
lemma bivariateGaussian_alt_coupling (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    let γ := ProbabilityTheory.gaussianReal 0 1
    let γ3 := γ.prod (γ.prod γ)
    let altCoupling : ℝ × (ℝ × ℝ) → ℝ × ℝ := altCoupling1D ρ
    γ3.map altCoupling = bivariateGaussian ρ := by
  intro γ γ3 altCoupling
  apply Measure.ext_of_charFunDual
  funext L
  let a : ℝ := L (1, 0)
  let b : ℝ := L (0, 1)
  have hL (x y : ℝ) : L (x, y) = a * x + b * y := by
    have h : (x, y) = x • ((1, 0) : ℝ × ℝ) + y • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [h, map_add, map_smul, map_smul]
    simp only [smul_eq_mul, a, b]
    ring
  have hγ (T : StrongDual ℝ ℝ) :
      charFunDual γ T = Complex.exp (-(↑(T 1) ^ 2 / 2)) := by
    have hT (x : ℝ) : T x = T 1 * x := by
      have hx : x = x • (1 : ℝ) := by simp
      calc
        T x = T (x • (1 : ℝ)) := congrArg T hx
        _ = T 1 * x := by rw [map_smul, smul_eq_mul, mul_comm]
    calc
      charFunDual γ T = charFun γ (T 1) := by
        rw [charFunDual_apply, charFun_apply_real]
        exact integral_congr_ae (ae_of_all _ fun x => by
          dsimp only
          rw [hT x, Complex.ofReal_mul])
      _ = _ := by
        unfold γ
        rw [ProbabilityTheory.charFun_gaussianReal]
        simp
  change charFunDual (γ3.map (altCoupling1D ρ)) L =
    charFunDual ((γ.prod γ).map (gaussianCoupling ρ)) L
  rw [charFunDual_map, charFunDual_map]
  simp only [γ3, charFunDual_prod, hγ, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
  change
    Complex.exp (-(↑(L (altCoupling1D ρ (1, 0, 0))) ^ 2 / 2)) *
      (Complex.exp (-(↑(L (altCoupling1D ρ (0, 1, 0))) ^ 2 / 2)) *
        Complex.exp (-(↑(L (altCoupling1D ρ (0, 0, 1))) ^ 2 / 2))) =
    Complex.exp (-(↑(L (gaussianCoupling ρ (1, 0))) ^ 2 / 2)) *
      Complex.exp (-(↑(L (gaussianCoupling ρ (0, 1))) ^ 2 / 2))
  simp only [altCoupling1D, gaussianCoupling, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, ContinuousLinearMap.prod_apply, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_zero, mul_one, add_zero, zero_add, hL]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  apply congrArg Complex.exp
  have hρsq : (↑(√ρ) : ℂ) ^ 2 = ↑ρ := by rw [← Complex.ofReal_pow, Real.sq_sqrt hρ]
  have hcompl : (↑(√(1 - ρ)) : ℂ) ^ 2 = 1 - ↑ρ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith), Complex.ofReal_sub, Complex.ofReal_one]
  have hcompsq : (↑(√(1 - ρ ^ 2)) : ℂ) ^ 2 = 1 - (↑ρ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith), Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_pow]
  simp only [← add_mul a b, Complex.ofReal_add, Complex.ofReal_mul, mul_pow,
    hρsq, hcompl, hcompsq]
  ring

/-- **Triple integral equals double integral via coupling.** For `0 ≤ ρ ≤ 1` and bounded
measurable `f` on `ℝⁿ`, integrating `f(X') f(Y')` with `X' = √ρ x + √(1-ρ) z₁` and
`Y' = √ρ x + √(1-ρ) z₂` over independent standard Gaussian `x, z₁, z₂` gives the same value as
integrating `f(z₁) f(ρ z₁ + √(1-ρ²) z₂)` over independent standard Gaussian `z₁, z₂`.

Both `(X', Y')` and `(z₁, ρ z₁ + √(1-ρ²) z₂)` are coordinatewise `ρ`-correlated Gaussian
pairs (`bivariateGaussian_alt_coupling`). -/
lemma triple_integral_eq_double_integral (n : ℕ) (ρ : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    ∫ (x : Fin n → ℝ), ∫ (z₁ : Fin n → ℝ), ∫ (z₂ : Fin n → ℝ),
      f (fun i => Real.sqrt ρ * x i + Real.sqrt (1 - ρ) * z₁ i) *
      f (fun i => Real.sqrt ρ * x i + Real.sqrt (1 - ρ) * z₂ i) ∂γn ∂γn ∂γn =
    ∫ (z₁ : Fin n → ℝ), ∫ (z₂ : Fin n → ℝ),
      f z₁ * f (fun i => ρ * z₁ i + Real.sqrt (1 - ρ^2) * z₂ i) ∂γn ∂γn := by
  -- Both sides are `∫ f(X) f(Y)` for `(X, Y) ∼ (bivariateGaussian ρ)ⁿ`, written in two couplings.
  intro γn
  let γ := ProbabilityTheory.gaussianReal 0 1
  have h_coupling := bivariateGaussian_alt_coupling ρ hρ hρ1
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  -- The right side is the integral of `f(π₁) f(π₂)` against `μn`.
  have h_rhs : ∫ (z₁ : Fin n → ℝ), ∫ (z₂ : Fin n → ℝ),
      f z₁ * f (fun i => ρ * z₁ i + Real.sqrt (1 - ρ^2) * z₂ i) ∂γn ∂γn =
      ∫ xy : Fin n → ℝ × ℝ, f (fun i => (xy i).1) * f (fun i => (xy i).2) ∂μn := by
    let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
    let c : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) := fun xy i => gaussianCoupling ρ (xy i)
    let g : (Fin n → ℝ × ℝ) → ℝ := fun xy => f (fun i => (xy i).1) * f (fun i => (xy i).2)
    have h_integrand : ∀ z₁ z₂ : Fin n → ℝ,
        f z₁ * f (fun i => ρ * z₁ i + Real.sqrt (1 - ρ^2) * z₂ i) = g (c (e.symm (z₁, z₂))) := by
      intro z₁ z₂
      simp only [g, c, gaussianCoupling_apply, e, MeasurableEquiv.arrowProdEquivProdArrow,
        Equiv.arrowProdEquivProdArrow, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_symm_mk]
    simp_rw [h_integrand]
    have h_mp := MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ => γ) (fun _ => γ)
    have h_pi_map : (MeasureTheory.Measure.pi (fun _ : Fin n => γ.prod γ)).map c = μn := by
      have h_c_form : c = fun xy i => gaussianCoupling ρ (xy i) := rfl
      rw [h_c_form]
      rw [MeasureTheory.Measure.pi_map_pi]
      · -- `bivariateGaussian ρ` is by definition `(γ.prod γ).map (gaussianCoupling ρ)`.
        rfl
      · intro i
        exact (gaussianCoupling ρ).measurable.aemeasurable
    let h : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p => g (c (e.symm p))
    change ∫ z₁, ∫ z₂, h (z₁, z₂) ∂γn ∂γn = ∫ xy, g xy ∂μn
    rw [← MeasureTheory.integral_prod]
    · -- Change variables along `e.symm`, then push forward along `c`.
      have h_mp_symm : MeasureTheory.MeasurePreserving e.symm (γn.prod γn)
          (MeasureTheory.Measure.pi (fun _ : Fin n => γ.prod γ)) := h_mp.symm e
      have h_comp : h = (g ∘ c) ∘ e.symm := rfl
      show ∫ z, (g ∘ c) (e.symm z) ∂(γn.prod γn) = ∫ xy, g xy ∂μn
      rw [h_mp_symm.integral_comp' (g ∘ c)]
      have hc_meas : Measurable c := by
        apply Measurable.of_eval
        intro i
        apply Measurable.prodMk
        · exact measurable_fst.comp (measurable_pi_apply i)
        · exact (measurable_fst.comp (measurable_pi_apply i)).const_mul ρ |>.add
            ((measurable_snd.comp (measurable_pi_apply i)).const_mul (Real.sqrt (1 - ρ^2)))
      have hg_meas : Measurable g := measurable_prod_coord_mul hf_meas
      simp only [Function.comp_apply]
      rw [← MeasureTheory.integral_map hc_meas.aemeasurable hg_meas.aestronglyMeasurable]
      rw [h_pi_map]
    · have h_int_std :
          Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
            f p.1 * f (fun i => ρ * p.1 i + Real.sqrt (1 - ρ ^ 2) * p.2 i)) (γn.prod γn) :=
        integrable_mul_f_of_bdd hf_meas hf_bdd measurable_fst (measurable_stdCouplingVec n ρ)
      simpa [h, g, c, e, MeasurableEquiv.arrowProdEquivProdArrow, gaussianCoupling,
        Equiv.arrowProdEquivProdArrow, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_symm_mk] using h_int_std
  -- The left side is the same integral, via the alternative coupling.
  have h_lhs : ∫ (x : Fin n → ℝ), ∫ (z₁ : Fin n → ℝ), ∫ (z₂ : Fin n → ℝ),
      f (fun i => Real.sqrt ρ * x i + Real.sqrt (1 - ρ) * z₁ i) *
      f (fun i => Real.sqrt ρ * x i + Real.sqrt (1 - ρ) * z₂ i) ∂γn ∂γn ∂γn =
      ∫ xy : Fin n → ℝ × ℝ, f (fun i => (xy i).1) * f (fun i => (xy i).2) ∂μn := by

    let altC1 : ℝ × (ℝ × ℝ) → ℝ × ℝ := altCoupling1D ρ
    let altC : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ × ℝ) :=
      fun ⟨x, z₁, z₂⟩ i => altC1 (x i, z₁ i, z₂ i)
    let g : (Fin n → ℝ × ℝ) → ℝ := fun xy => f (fun i => (xy i).1) * f (fun i => (xy i).2)


    have haltC_meas : Measurable altC := by
      apply Measurable.of_eval
      intro i
      apply Measurable.prodMk
      · exact ((measurable_const.mul (measurable_pi_apply i |>.comp measurable_fst)).add
          (measurable_const.mul (measurable_pi_apply i |>.comp (measurable_fst.comp measurable_snd))))
      · exact ((measurable_const.mul (measurable_pi_apply i |>.comp measurable_fst)).add
          (measurable_const.mul (measurable_pi_apply i |>.comp (measurable_snd.comp measurable_snd))))

    have hg_meas : Measurable g := measurable_prod_coord_mul hf_meas


    have h_integrand : ∀ x z₁ z₂ : Fin n → ℝ,
        f (fun i => Real.sqrt ρ * x i + Real.sqrt (1 - ρ) * z₁ i) *
        f (fun i => Real.sqrt ρ * x i + Real.sqrt (1 - ρ) * z₂ i) = g (altC (x, z₁, z₂)) := by
      intro x z₁ z₂; rfl
    simp_rw [h_integrand]

    let h' : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) → ℝ := g ∘ altC
    change ∫ x, ∫ z₁, ∫ z₂, h' (x, z₁, z₂) ∂γn ∂γn ∂γn = ∫ xy, g xy ∂μn

    have h_inner_int : ∀ x, MeasureTheory.Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        h' (x, z.1, z.2)) (γn.prod γn) := by
      intro x
      have h_inner_base :
          Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
            f (fun i => Real.sqrt ρ * x i + Real.sqrt (1 - ρ) * z.1 i) *
              f (fun i => Real.sqrt ρ * x i + Real.sqrt (1 - ρ) * z.2 i)) (γn.prod γn) :=
        integrable_mul_f_of_bdd hf_meas hf_bdd (measurable_altLeftVec n ρ x) (measurable_altRightVec n ρ x)
      simpa [h', Function.comp_apply, g, altC, altC1, altCoupling1D] using h_inner_base

    conv_lhs => arg 2; ext x; rw [← MeasureTheory.integral_prod _ (h_inner_int x)]

    have h_outer_int : MeasureTheory.Integrable (fun xz : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) =>
        h' xz) (γn.prod (γn.prod γn)) := by
      have h_outer_base :
          Integrable (fun xz : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) =>
            f (fun i => Real.sqrt ρ * xz.1 i + Real.sqrt (1 - ρ) * xz.2.1 i) *
              f (fun i => Real.sqrt ρ * xz.1 i + Real.sqrt (1 - ρ) * xz.2.2 i))
            (γn.prod (γn.prod γn)) :=
        integrable_mul_f_of_bdd hf_meas hf_bdd (measurable_altLeftVecTriple n ρ) (measurable_altRightVecTriple n ρ)
      simpa [h', Function.comp_apply, g, altC, altC1, altCoupling1D] using h_outer_base

    rw [← MeasureTheory.integral_prod _ h_outer_int]

    simp only [h', Function.comp_apply]
    rw [← MeasureTheory.integral_map haltC_meas.aemeasurable hg_meas.aestronglyMeasurable]



    -- The pushforward of `γn ⊗ γn ⊗ γn` under `altC` is `μn`: `altC` acts coordinatewise
    -- by `altC1`, which pushes `γ³` to `bivariateGaussian ρ`.


    let altC' : (Fin n → ℝ × ℝ × ℝ) → (Fin n → ℝ × ℝ) := fun xyz i => altC1 (xyz i)

    have haltC'_meas : Measurable altC' := by
      apply Measurable.of_eval
      intro i
      apply Measurable.prodMk
      · exact (measurable_const.mul (measurable_fst.comp (measurable_pi_apply i))).add
          (measurable_const.mul ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply i)))
      · exact (measurable_const.mul (measurable_fst.comp (measurable_pi_apply i))).add
          (measurable_const.mul ((measurable_snd.comp measurable_snd).comp (measurable_pi_apply i)))

    let e₃_symm : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ × ℝ × ℝ) :=
      fun ⟨x, z₁, z₂⟩ i => (x i, z₁ i, z₂ i)

    have h_meas_e₃_symm : Measurable e₃_symm := by
      apply Measurable.of_eval
      intro i
      apply Measurable.prodMk
      · exact measurable_pi_apply i |>.comp measurable_fst
      · apply Measurable.prodMk
        · exact measurable_pi_apply i |>.comp (measurable_fst.comp measurable_snd)
        · exact measurable_pi_apply i |>.comp (measurable_snd.comp measurable_snd)

    have h_factor : altC = altC' ∘ e₃_symm := by
      funext ⟨x, z₁, z₂⟩
      funext i
      rfl

    have h_pi_map_alt : (MeasureTheory.Measure.pi (fun _ : Fin n => γ.prod (γ.prod γ))).map altC' = μn := by
      rw [MeasureTheory.Measure.pi_map_pi]
      · congr 1
        funext _i
        exact h_coupling
      · intro i
        apply Measurable.aemeasurable
        apply Measurable.prodMk
        · exact (measurable_const.mul measurable_fst).add
            (measurable_const.mul (measurable_fst.comp measurable_snd))
        · exact (measurable_const.mul measurable_fst).add
            (measurable_const.mul (measurable_snd.comp measurable_snd))

    have h_e₃_eq : (γn.prod (γn.prod γn)).map e₃_symm = MeasureTheory.Measure.pi (fun _ : Fin n => γ.prod (γ.prod γ)) := by
      let e₃ : (Fin n → ℝ × ℝ × ℝ) → (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) :=
        fun xyz => (fun i => (xyz i).1, fun i => (xyz i).2.1, fun i => (xyz i).2.2)
      have h_e₃_inv : ∀ xyz, e₃_symm (e₃ xyz) = xyz := by
        intro xyz; funext i; rfl
      have h_e₃_symm_inv : ∀ p, e₃ (e₃_symm p) = p := by
        intro ⟨x, z₁, z₂⟩; rfl
      let e₃_equiv : (Fin n → ℝ × ℝ × ℝ) ≃ (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) :=
        ⟨e₃, e₃_symm, h_e₃_inv, h_e₃_symm_inv⟩
      have h_meas_e₃ : Measurable e₃ := by
        apply Measurable.prodMk
        · exact Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))
        · apply Measurable.prodMk
          · exact Measurable.of_eval (fun i => measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i)))
          · exact Measurable.of_eval (fun i => measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i)))
      let e₃_me : (Fin n → ℝ × ℝ × ℝ) ≃ᵐ (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) :=
        ⟨e₃_equiv, h_meas_e₃, h_meas_e₃_symm⟩

      have h_mp_triple : MeasureTheory.MeasurePreserving e₃_me
          (MeasureTheory.Measure.pi (fun _ : Fin n => γ.prod (γ.prod γ))) (γn.prod (γn.prod γn)) := by
        have h_mp1 := MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ (ℝ × ℝ) (Fin n)
          (fun _ => γ) (fun _ => γ.prod γ)
        have h_mp2 := MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => γ) (fun _ => γ)

        -- `e₃_me` is `e₁` followed by `id × e₂`.
        let e₁ := MeasurableEquiv.arrowProdEquivProdArrow ℝ (ℝ × ℝ) (Fin n)
        let e₂ := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)

        have h_eq : ⇑e₃_me = Prod.map id ⇑e₂ ∘ ⇑e₁ := by
          funext xyz
          simp only [e₃_me, e₃_equiv, e₃, e₁, e₂, Function.comp_apply, Prod.map, id_eq,
            MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
            MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

        constructor
        · exact e₃_me.measurable
        · rw [h_eq]
          rw [← MeasureTheory.Measure.map_map (Measurable.prodMap measurable_id e₂.measurable) e₁.measurable]
          rw [h_mp1.2]
          rw [← MeasureTheory.Measure.map_prod_map _ _ measurable_id e₂.measurable]
          simp only [MeasureTheory.Measure.map_id]
          congr 1
          exact h_mp2.2

      exact (h_mp_triple.symm e₃_me).2

    rw [h_factor]
    rw [← MeasureTheory.Measure.map_map haltC'_meas h_meas_e₃_symm]
    rw [h_e₃_eq, h_pi_map_alt]
  rw [h_lhs, h_rhs]

/-- For fixed `x` and bounded measurable `f`, the square of the Gaussian average
`∫ f(√ρ x + √(1-ρ) z) dγₙ(z)` equals the iterated integral of
`f(√ρ x + √(1-ρ) z₁) f(√ρ x + √(1-ρ) z₂)` over independent `z₁, z₂` (Fubini). -/
lemma sq_integral_eq_double_integral (n : ℕ) (ρ : ℝ) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ y, |f y| ≤ M) :
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    (∫ (z : Fin n → ℝ), f (fun i => Real.sqrt ρ * x i + Real.sqrt (1 - ρ) * z i) ∂γn)^2 =
    ∫ (z₁ : Fin n → ℝ), ∫ (z₂ : Fin n → ℝ),
      f (fun i => Real.sqrt ρ * x i + Real.sqrt (1 - ρ) * z₁ i) *
      f (fun i => Real.sqrt ρ * x i + Real.sqrt (1 - ρ) * z₂ i) ∂γn ∂γn := by
  intro γn
  rw [sq]
  rw [← MeasureTheory.integral_prod_mul]
  rw [MeasureTheory.integral_prod]
  exact integrable_mul_f_of_bdd hf_meas hf_bdd (measurable_altLeftVec n ρ x) (measurable_altRightVec n ρ x)
end Gaussian
