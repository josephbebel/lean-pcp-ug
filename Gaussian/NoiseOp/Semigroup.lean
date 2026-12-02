import Gaussian.Measure.L2Distance
import Gaussian.NoiseOp.L2Contraction
import Gaussian.NoiseOp.Linear
import Gaussian.NoiseOp.MeasurePreserving

/-!
# Semigroup property and `L²` contraction of the noise operator

For bounded measurable `f` and `ρ₁² < 1`, `ρ₂² < 1`, the Gaussian noise operator satisfies
`U_{ρ₁} (U_{ρ₂} f) = U_{ρ₁ρ₂} f`. For `ρ² ≤ 1` and bounded measurable `f`, `g` it contracts
`L²` distances: `‖U_ρ f - U_ρ g‖₂ ≤ ‖f - g‖₂`.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

section

variable {n : ℕ}

local notation3 "μg" => (gaussianPi n)

/-!
## Semigroup property for `gaussianNoiseOp`
-/

/-- Semigroup property of the Gaussian noise operator: for `ρ₁² < 1`, `ρ₂² < 1` and bounded
measurable `f`, `U_{ρ₁} (U_{ρ₂} f) = U_{ρ₁ρ₂} f`. The proof writes the left side as an integral
over two independent Gaussians and maps them to one Gaussian with `stdCouplingVec`. The strict
hypotheses `ρᵢ² < 1` exclude the degenerate cases in which a square root `√(1 - ρ²)` vanishes. -/
theorem gaussianNoiseOp_semigroup_of_sq_lt_one
    (ρ₁ ρ₂ : ℝ) (hρ₁ : ρ₁ ^ 2 < 1) (hρ₂ : ρ₂ ^ 2 < 1)
    (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    gaussianNoiseOp n ρ₁ (gaussianNoiseOp n ρ₂ f) = gaussianNoiseOp n (ρ₁ * ρ₂) f := by
  classical
  funext x
  let σ₁ : ℝ := Real.sqrt (1 - ρ₁ ^ 2)
  let σ₂ : ℝ := Real.sqrt (1 - ρ₂ ^ 2)
  let ρ : ℝ := ρ₁ * ρ₂
  let σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hρ₁_le : ρ₁ ^ 2 ≤ 1 := le_of_lt hρ₁
  have hρ₂_le : ρ₂ ^ 2 ≤ 1 := le_of_lt hρ₂
  have hρ_le : ρ ^ 2 ≤ 1 := by
    -- `(ρ₁ρ₂)^2 ≤ 1`
    nlinarith [hρ₁_le, hρ₂_le]
  have hσ₁_sq : 0 ≤ 1 - ρ₁ ^ 2 := sub_nonneg.2 hρ₁_le
  have hσ₂_sq : 0 ≤ 1 - ρ₂ ^ 2 := sub_nonneg.2 hρ₂_le
  have hσ_sq : 0 ≤ 1 - ρ ^ 2 := sub_nonneg.2 hρ_le
  have hσ_pos : 0 < σ := by
    have hρ_lt : ρ ^ 2 < 1 := by
      -- `ρ^2 = (ρ₁^2) * (ρ₂^2) < 1`.
      have hρ₁nn : 0 ≤ ρ₁ ^ 2 := sq_nonneg ρ₁
      have hρ₂le : ρ₂ ^ 2 ≤ 1 := le_of_lt hρ₂
      have hρ₂nn : 0 ≤ ρ₂ ^ 2 := sq_nonneg ρ₂
      have hmul : ρ₁ ^ 2 * ρ₂ ^ 2 < 1 := by
        by_cases hzero : ρ₂ ^ 2 = 0
        · simp [hzero]
        · have hρ₂pos : 0 < ρ₂ ^ 2 := lt_of_le_of_ne hρ₂nn (Ne.symm hzero)
          have hmul_lt := mul_lt_mul_of_pos_right hρ₁ hρ₂pos
          exact lt_of_lt_of_le (by simpa using hmul_lt) hρ₂le
      simpa [ρ, pow_two, mul_assoc, mul_left_comm, mul_comm] using hmul
    have : 0 < 1 - ρ ^ 2 := sub_pos.2 hρ_lt
    simpa [σ] using Real.sqrt_pos.2 this

  -- The doubly-smoothed integrand on `μg × μg`.
  let F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
    fun z₁z₂ =>
      f fun i =>
        ρ₂ * (ρ₁ * x i + σ₁ * z₁z₂.1 i) + σ₂ * z₁z₂.2 i

  have hF_meas : Measurable F := by
    have hlin :
        Measurable fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
          (fun i =>
            ρ₂ * (ρ₁ * x i + σ₁ * z₁z₂.1 i) + σ₂ * z₁z₂.2 i) := by
      refine Measurable.of_eval (fun i => ?_)
      have h1 : Measurable fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) => z₁z₂.1 i :=
        (measurable_pi_apply i).comp measurable_fst
      have h2 : Measurable fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) => z₁z₂.2 i :=
        (measurable_pi_apply i).comp measurable_snd
      have hA : Measurable fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
          ρ₁ * x i + σ₁ * z₁z₂.1 i :=
        measurable_const.add (measurable_const.mul h1)
      have hB : Measurable fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
          ρ₂ * (ρ₁ * x i + σ₁ * z₁z₂.1 i) :=
        measurable_const.mul hA
      have hC : Measurable fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) => σ₂ * z₁z₂.2 i :=
        measurable_const.mul h2
      change Measurable
        ((fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
            ρ₂ * (ρ₁ * x i + σ₁ * z₁z₂.1 i)) +
          fun z₁z₂ => σ₂ * z₁z₂.2 i)
      exact hB.add hC
    exact hf_meas.comp hlin

  have hF_int : Integrable F ((μg).prod μg) := by
    rcases hf_bdd with ⟨M, hM⟩
    refine Integrable.of_bound hF_meas.aestronglyMeasurable M ?_
    filter_upwards with z
    have : |F z| ≤ M := by simpa [F] using hM _
    simpa [Real.norm_eq_abs] using this

  -- the left side as an integral over `μg × μg`
  have hLHS :
      gaussianNoiseOp n ρ₁ (gaussianNoiseOp n ρ₂ f) x =
        ∫ z : (Fin n → ℝ) × (Fin n → ℝ), F z ∂((μg).prod μg) := by
    -- unfold both noise operators and use Fubini
    have h1 :
        gaussianNoiseOp n ρ₁ (gaussianNoiseOp n ρ₂ f) x =
          ∫ z₁ : Fin n → ℝ, (∫ z₂ : Fin n → ℝ, F (z₁, z₂) ∂μg) ∂μg := by
      simp [gaussianNoiseOp, Gaussian.gaussianPi, _root_.gaussianPi, F, σ₁, σ₂,
        mul_add, add_assoc, mul_left_comm, mul_comm]
    have hprod :
        (∫ z₁ : Fin n → ℝ, (∫ z₂ : Fin n → ℝ, F (z₁, z₂) ∂μg) ∂μg) =
          ∫ z : (Fin n → ℝ) × (Fin n → ℝ), F z ∂((μg).prod μg) := by
      simpa [MeasureTheory.integral_prod, Function.uncurry] using
        (MeasureTheory.integral_prod (μ := μg) (ν := μg) (f := fun z => F z) hF_int).symm
    simpa [hprod] using h1

  -- Choose a normalized coupling parameter for the linear combination of the two noises.
  let α : ℝ := (ρ₂ * σ₁) / σ
  have hα_sq : α ^ 2 ≤ 1 := by
    -- Since `(ρ₂σ₁)^2 + σ₂^2 = σ^2` and `σ₂^2 ≥ 0`, we have `(ρ₂σ₁)^2 ≤ σ^2`.
    have hσ₁_sq' : σ₁ ^ 2 = 1 - ρ₁ ^ 2 := by simpa [σ₁] using (Real.sq_sqrt hσ₁_sq)
    have hσ₂_sq' : σ₂ ^ 2 = 1 - ρ₂ ^ 2 := by simpa [σ₂] using (Real.sq_sqrt hσ₂_sq)
    have hσ_sq' : σ ^ 2 = 1 - ρ ^ 2 := by simpa [σ] using (Real.sq_sqrt hσ_sq)
    have hsum :
        (ρ₂ * σ₁) ^ 2 + σ₂ ^ 2 = σ ^ 2 := by
      -- Expand and use `σ₁^2 = 1-ρ₁^2`, `σ₂^2 = 1-ρ₂^2`, `σ^2 = 1-(ρ₁ρ₂)^2`.
      calc
        (ρ₂ * σ₁) ^ 2 + σ₂ ^ 2
            = (ρ₂ ^ 2) * (σ₁ ^ 2) + (σ₂ ^ 2) := by ring_nf
        _ = (ρ₂ ^ 2) * (1 - ρ₁ ^ 2) + (1 - ρ₂ ^ 2) := by simp [hσ₁_sq', hσ₂_sq']
        _ = 1 - (ρ₁ * ρ₂) ^ 2 := by ring_nf
        _ = 1 - ρ ^ 2 := by simp [ρ, pow_two, mul_left_comm, mul_comm]
        _ = σ ^ 2 := by simp [hσ_sq']
    have hle : (ρ₂ * σ₁) ^ 2 ≤ σ ^ 2 := by
      have : 0 ≤ σ₂ ^ 2 := sq_nonneg _
      linarith [hsum, this]
    have hσ2pos : 0 < σ ^ 2 := sq_pos_of_pos hσ_pos
    have : (ρ₂ * σ₁) ^ 2 / σ ^ 2 ≤ 1 := (div_le_one hσ2pos).2 hle
    simpa [α, pow_two, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this

  have hMeasPres :
      MeasurePreserving (stdCouplingVec (n := n) α) ((μg).prod μg) μg :=
    measurePreserving_stdCouplingVec (n := n) α hα_sq

  -- the right side as the same product integral, by measure preservation of the coupling
  have hRHS :
      gaussianNoiseOp n (ρ₁ * ρ₂) f x =
        ∫ z : (Fin n → ℝ) × (Fin n → ℝ), F z ∂((μg).prod μg) := by
    -- Let `G(z) = f(ρx + σz)`.
    let G : (Fin n → ℝ) → ℝ := fun z => f fun i => ρ * x i + σ * z i
    have hG_meas : Measurable G := by
      have hlin : Measurable fun z : Fin n → ℝ => (fun i => ρ * x i + σ * z i) := by
        refine Measurable.of_eval (fun i => ?_)
        exact measurable_const.add (measurable_const.mul (measurable_pi_apply i))
      exact hf_meas.comp hlin
    have hG_int : Integrable G μg := by
      rcases hf_bdd with ⟨M, hM⟩
      refine Integrable.of_bound hG_meas.aestronglyMeasurable M ?_
      filter_upwards with z
      have : |G z| ≤ M := by simpa [G] using hM _
      simpa [Real.norm_eq_abs] using this
    have hmap :
        ((μg).prod μg).map (stdCouplingVec (n := n) α) = μg :=
      gaussianPi_prod_map_stdCouplingVec (n := n) α hα_sq
    have hcomp : (∫ z, G z ∂μg) = ∫ z, G (stdCouplingVec (n := n) α z) ∂((μg).prod μg) := by
      have hT : Measurable (stdCouplingVec (n := n) α) :=
        measurable_stdCouplingVec (n := n) α
      calc
        (∫ z, G z ∂μg) = ∫ z, G z ∂(((μg).prod μg).map (stdCouplingVec (n := n) α)) := by
          simp [hmap]
        _ = ∫ z, G (stdCouplingVec (n := n) α z) ∂((μg).prod μg) := by
          simpa using
            (MeasureTheory.integral_map (μ := (μg).prod μg)
              (φ := (stdCouplingVec (n := n) α)) (f := G)
              hT.aemeasurable (hG_meas.aestronglyMeasurable))
    -- `G (stdCouplingVec α (z₁,z₂)) = F (z₁,z₂)` by coefficient matching.
    have hGF : (fun z => G (stdCouplingVec (n := n) α z)) = F := by
      funext z
      have hσα : σ * α = ρ₂ * σ₁ := by
        dsimp [α]
        field_simp [hσ_pos.ne']
      -- `σ √(1 - α²) = σ₂`, by squaring both sides
      have hσsqrt :
          σ * Real.sqrt (1 - α ^ 2) = σ₂ := by
        have hα1 : 0 ≤ 1 - α ^ 2 := by
          have : α ^ 2 ≤ 1 := hα_sq
          linarith
        have hσ₂nn : 0 ≤ σ₂ := Real.sqrt_nonneg _
        have hσnn : 0 ≤ σ := Real.sqrt_nonneg _
        have hsq :
            (σ * Real.sqrt (1 - α ^ 2)) ^ 2 = σ₂ ^ 2 := by
          -- Compute by reducing to `σ^2 - (ρ₂σ₁)^2 = σ₂^2`.
          have hσne : σ ≠ 0 := hσ_pos.ne'
          have hαsq : α ^ 2 = (ρ₂ * σ₁) ^ 2 / σ ^ 2 := by
            simp [α, pow_two, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
          have hsum :
              (ρ₂ * σ₁) ^ 2 + σ₂ ^ 2 = σ ^ 2 := by
            have hσ₁_sq' : σ₁ ^ 2 = 1 - ρ₁ ^ 2 := by simpa [σ₁] using (Real.sq_sqrt hσ₁_sq)
            have hσ₂_sq' : σ₂ ^ 2 = 1 - ρ₂ ^ 2 := by simpa [σ₂] using (Real.sq_sqrt hσ₂_sq)
            have hσ_sq' : σ ^ 2 = 1 - ρ ^ 2 := by simpa [σ] using (Real.sq_sqrt hσ_sq)
            calc
              (ρ₂ * σ₁) ^ 2 + σ₂ ^ 2
                  = (ρ₂ ^ 2) * (σ₁ ^ 2) + (σ₂ ^ 2) := by ring_nf
              _ = (ρ₂ ^ 2) * (1 - ρ₁ ^ 2) + (1 - ρ₂ ^ 2) := by simp [hσ₁_sq', hσ₂_sq']
              _ = 1 - (ρ₁ * ρ₂) ^ 2 := by ring_nf
              _ = 1 - ρ ^ 2 := by simp [ρ, pow_two, mul_left_comm, mul_comm]
              _ = σ ^ 2 := by simp [hσ_sq']
          calc
            (σ * Real.sqrt (1 - α ^ 2)) ^ 2
                = σ ^ 2 * (Real.sqrt (1 - α ^ 2) ^ 2) := by ring_nf
            _ = σ ^ 2 * (1 - α ^ 2) := by simp [Real.sq_sqrt hα1]
            _ = σ ^ 2 * (1 - (ρ₂ * σ₁) ^ 2 / σ ^ 2) := by simp [hαsq]
            _ = σ ^ 2 - (ρ₂ * σ₁) ^ 2 := by
                  field_simp [hσne]
            _ = σ₂ ^ 2 := by linarith [hsum]
        have hpos_left : 0 ≤ σ * Real.sqrt (1 - α ^ 2) :=
          mul_nonneg hσnn (Real.sqrt_nonneg _)
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hEq | hNeg
        · exact hEq
        · have hσ₂_le0 : σ₂ ≤ 0 := by
            have : 0 ≤ -σ₂ := by simpa [hNeg] using hpos_left
            linarith
          have hσ₂_eq0 : σ₂ = 0 := le_antisymm hσ₂_le0 hσ₂nn
          simp [hNeg, hσ₂_eq0]
      have harg :
          (fun i => ρ * x i + σ * (stdCouplingVec (n := n) α z) i) =
            fun i => ρ₂ * (ρ₁ * x i + σ₁ * z.1 i) + σ₂ * z.2 i := by
        funext i
        have hcoef :
            σ * (α * z.1 i) + σ * (Real.sqrt (1 - α ^ 2) * z.2 i) =
              ρ₂ * (σ₁ * z.1 i) + σ₂ * z.2 i := by
          calc
            σ * (α * z.1 i) + σ * (Real.sqrt (1 - α ^ 2) * z.2 i)
                = (σ * α) * z.1 i + (σ * Real.sqrt (1 - α ^ 2)) * z.2 i := by ring_nf
            _ = (ρ₂ * σ₁) * z.1 i + σ₂ * z.2 i := by simp [hσα, hσsqrt]
            _ = ρ₂ * (σ₁ * z.1 i) + σ₂ * z.2 i := by ring_nf
        simp [Gaussian.stdCouplingVec, ρ, hcoef, mul_add, add_assoc, mul_left_comm, mul_comm]
      simp [G, F, harg]
    have hR :
        gaussianNoiseOp n (ρ₁ * ρ₂) f x = ∫ z, G z ∂μg := by
      simp [gaussianNoiseOp, Gaussian.gaussianPi, _root_.gaussianPi, G, ρ, σ]
    simpa [hGF] using (hR.trans hcomp)

  exact (hLHS.trans hRHS.symm)

/-!
## `L²` contraction for distances under `gaussianNoiseOp`
-/

/-- For `ρ² ≤ 1` and bounded measurable `f`, `g`, the noise operator does not increase the
Gaussian `L²` distance: `‖U_ρ f - U_ρ g‖₂ ≤ ‖f - g‖₂`. -/
theorem gaussianL2Distance'_gaussianNoiseOp_le
    (ρ : ℝ) (hρ : ρ ^ 2 ≤ 1)
    (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) (hg_bdd : ∃ M : ℝ, ∀ x, |g x| ≤ M) :
    gaussianL2Distance' n (gaussianNoiseOp n ρ f) (gaussianNoiseOp n ρ g) ≤
      gaussianL2Distance' n f g := by
  classical
  let h : (Fin n → ℝ) → ℝ := fun x => f x - g x
  have hh_meas : Measurable h := hf_meas.sub hg_meas
  have hh_bdd : ∃ M : ℝ, ∀ x, |h x| ≤ M := by
    rcases hf_bdd with ⟨Mf, hMf⟩
    rcases hg_bdd with ⟨Mg, hMg⟩
    refine ⟨Mf + Mg, ?_⟩
    intro x
    have hf' : |f x| ≤ Mf := hMf x
    have hg' : |g x| ≤ Mg := hMg x
    have : |f x - g x| ≤ |f x| + |g x| := by
      -- triangle inequality
      simpa [sub_eq_add_neg, abs_neg] using (abs_add_le (f x) (-g x))
    linarith

  have hOp_sub :
      gaussianNoiseOp n ρ h = fun x => gaussianNoiseOp n ρ f x - gaussianNoiseOp n ρ g x := by
    funext x
    have hint (u : (Fin n → ℝ) → ℝ) (hu_meas : Measurable u) (hu_bdd : ∃ M, ∀ y, |u y| ≤ M) :
        Integrable (fun z => u (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i))
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
      rcases hu_bdd with ⟨M, hM⟩
      refine Integrable.of_bound ?_ M ?_
      ·
        have : Measurable fun z : Fin n → ℝ =>
            u (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) := by
          apply hu_meas.comp
          refine Measurable.of_eval (fun i => ?_)
          exact measurable_const.add (measurable_const.mul (measurable_pi_apply i))
        exact this.aestronglyMeasurable
      ·
        filter_upwards with z
        have : |u (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)| ≤ M := hM _
        simpa [Real.norm_eq_abs] using this
    -- linearity with `c₁ = 1`, `c₂ = -1`
    simpa [h, sub_eq_add_neg, gaussianNoiseOp, mul_add, add_assoc, add_left_comm, add_comm, mul_assoc,
      mul_left_comm, mul_comm] using
      (gaussianNoiseOp_linear n ρ (1 : ℝ) (-1 : ℝ)
        (f₁ := f) (f₂ := g) (x := x)
        (hint f hf_meas hf_bdd) (hint g hg_meas hg_bdd))

  -- the `L²` contraction applied to `f - g`
  have hcontr :=
    gaussianNoiseOp_contraction_L2 (n := n) (ρ := ρ) hρ h hh_meas hh_bdd

  have hpoint :
      ∀ x, gaussianNoiseOp n ρ f x - gaussianNoiseOp n ρ g x = gaussianNoiseOp n ρ h x := by
    intro x
    simp [hOp_sub]
  change
    Real.sqrt
        (∫ x : Fin n → ℝ, (gaussianNoiseOp n ρ f x - gaussianNoiseOp n ρ g x) ^ 2
          ∂gaussianPi n) ≤
      Real.sqrt (∫ x : Fin n → ℝ, (f x - g x) ^ 2 ∂gaussianPi n)
  simpa [h, hpoint] using hcontr

end

end

end Gaussian
