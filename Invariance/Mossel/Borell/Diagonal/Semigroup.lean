import Invariance.Mossel.Borell.Diagonal.Factorization
import Gaussian.NoiseOp.Basic

/-!
# Semigroup factorization for diagonal Gaussian noise

This file proves the common-scalar/diagonal identity used in the proof of Corollary 5.2 of Mossel,
*Gaussian bounds for noise correlation of functions*, after writing the diagonal correlations as
`c_i = ρ s_i`:

`U_ρ (U_s f) = U_{ρs} f`.

The proof is measure-theoretic rather than pointwise: two independent Gaussian
noise vectors are combined coordinatewise into one standard Gaussian vector.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "μg" => (gaussianPi n)

/-- Auxiliary coefficient used to combine the two noise vectors in `U_ρ ∘ U_s`. -/
def diagonalSemigroupCoeff (ρ s : ℝ) : ℝ :=
  (s * Real.sqrt (1 - ρ ^ 2)) / Real.sqrt (1 - (ρ * s) ^ 2)

lemma diagonalSemigroup_denom_pos {ρ s : ℝ} (hρ : ρ ^ 2 < 1) (hs : s ^ 2 ≤ 1) :
    0 < Real.sqrt (1 - (ρ * s) ^ 2) := by
  have hρs_sq_lt : (ρ * s) ^ 2 < 1 := by
    have hρsq_nonneg : 0 ≤ ρ ^ 2 := sq_nonneg ρ
    have hssq_nonneg : 0 ≤ s ^ 2 := sq_nonneg s
    have hmul : ρ ^ 2 * s ^ 2 ≤ ρ ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hs hρsq_nonneg
    have hprod : (ρ * s) ^ 2 = ρ ^ 2 * s ^ 2 := by ring
    nlinarith
  exact Real.sqrt_pos.2 (sub_pos.2 hρs_sq_lt)

lemma diagonalSemigroup_coeff_sq_le_one {ρ s : ℝ} (hρ : ρ ^ 2 < 1) (hs : s ^ 2 ≤ 1) :
    diagonalSemigroupCoeff ρ s ^ 2 ≤ 1 := by
  let σρ := Real.sqrt (1 - ρ ^ 2)
  let σc := Real.sqrt (1 - (ρ * s) ^ 2)
  have hρ_le : ρ ^ 2 ≤ 1 := le_of_lt hρ
  have hσρ_sq : σρ ^ 2 = 1 - ρ ^ 2 := by
    simpa [σρ] using Real.sq_sqrt (sub_nonneg.2 hρ_le)
  have hσc_pos : 0 < σc := by
    simpa [σc] using diagonalSemigroup_denom_pos hρ hs
  have hρs_sq_lt : (ρ * s) ^ 2 < 1 := by
    have hρsq_nonneg : 0 ≤ ρ ^ 2 := sq_nonneg ρ
    have hmul : ρ ^ 2 * s ^ 2 ≤ ρ ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hs hρsq_nonneg
    have hprod : (ρ * s) ^ 2 = ρ ^ 2 * s ^ 2 := by ring
    nlinarith
  have hσc_sq : σc ^ 2 = 1 - (ρ * s) ^ 2 := by
    simpa [σc] using Real.sq_sqrt (le_of_lt (sub_pos.2 hρs_sq_lt))
  have hnum_le : (s * σρ) ^ 2 ≤ σc ^ 2 := by
    calc
      (s * σρ) ^ 2 = s ^ 2 * (1 - ρ ^ 2) := by
        rw [mul_pow, hσρ_sq]
      _ ≤ 1 - (ρ * s) ^ 2 := by
        nlinarith [hs]
      _ = σc ^ 2 := by rw [hσc_sq]
  have hdiv : (s * σρ) ^ 2 / σc ^ 2 ≤ 1 := by
    exact (div_le_one (sq_pos_of_pos hσc_pos)).2 hnum_le
  simpa [diagonalSemigroupCoeff, σρ, σc, pow_two, div_eq_mul_inv, mul_assoc,
    mul_left_comm, mul_comm] using hdiv

lemma diagonalSemigroup_sqrt_mul_coeff {ρ s : ℝ} (hρ : ρ ^ 2 < 1) (hs : s ^ 2 ≤ 1) :
    Real.sqrt (1 - (ρ * s) ^ 2) * diagonalSemigroupCoeff ρ s =
      s * Real.sqrt (1 - ρ ^ 2) := by
  have hσc_pos := diagonalSemigroup_denom_pos hρ hs
  have hσc_norm_ne : Real.sqrt (1 - s ^ 2 * ρ ^ 2) ≠ 0 := by
    have harg : 1 - s ^ 2 * ρ ^ 2 = 1 - (ρ * s) ^ 2 := by ring
    rw [harg]
    exact hσc_pos.ne'
  unfold diagonalSemigroupCoeff
  rw [show (ρ * s) ^ 2 = s ^ 2 * ρ ^ 2 by ring]
  let A := Real.sqrt (1 - s ^ 2 * ρ ^ 2)
  let B := Real.sqrt (1 - ρ ^ 2)
  have hA : A ≠ 0 := by
    simpa [A] using hσc_norm_ne
  change A * (s * B / A) = s * B
  rw [div_eq_mul_inv]
  calc
    A * (s * B * A⁻¹) = s * B * (A * A⁻¹) := by ring
    _ = s * B * 1 := by rw [mul_inv_cancel₀ hA]
    _ = s * B := by ring

lemma diagonalSemigroup_sqrt_mul_sqrt_one_sub_coeff_sq
    {ρ s : ℝ} (hρ : ρ ^ 2 < 1) (hs : s ^ 2 ≤ 1) :
    Real.sqrt (1 - (ρ * s) ^ 2) *
        Real.sqrt (1 - diagonalSemigroupCoeff ρ s ^ 2) =
      Real.sqrt (1 - s ^ 2) := by
  let σρ := Real.sqrt (1 - ρ ^ 2)
  let σc := Real.sqrt (1 - (ρ * s) ^ 2)
  let a := diagonalSemigroupCoeff ρ s
  have hρ_le : ρ ^ 2 ≤ 1 := le_of_lt hρ
  have hs_nonneg : 0 ≤ 1 - s ^ 2 := sub_nonneg.2 hs
  have hσρ_sq : σρ ^ 2 = 1 - ρ ^ 2 := by
    simpa [σρ] using Real.sq_sqrt (sub_nonneg.2 hρ_le)
  have hσc_pos : 0 < σc := by
    simpa [σc] using diagonalSemigroup_denom_pos hρ hs
  have hρs_sq_lt : (ρ * s) ^ 2 < 1 := by
    have hρsq_nonneg : 0 ≤ ρ ^ 2 := sq_nonneg ρ
    have hmul : ρ ^ 2 * s ^ 2 ≤ ρ ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hs hρsq_nonneg
    have hprod : (ρ * s) ^ 2 = ρ ^ 2 * s ^ 2 := by ring
    nlinarith
  have hσc_sq : σc ^ 2 = 1 - (ρ * s) ^ 2 := by
    simpa [σc] using Real.sq_sqrt (le_of_lt (sub_pos.2 hρs_sq_lt))
  have ha_le : a ^ 2 ≤ 1 := by
    simpa [a] using diagonalSemigroup_coeff_sq_le_one hρ hs
  have ha_nonneg : 0 ≤ 1 - a ^ 2 := sub_nonneg.2 ha_le
  have ha_mul : σc ^ 2 * a ^ 2 = (s * σρ) ^ 2 := by
    have hσc_ne : σc ≠ 0 := hσc_pos.ne'
    calc
      σc ^ 2 * a ^ 2
          = σc ^ 2 * ((s * σρ) / σc) ^ 2 := by
              simp [a, diagonalSemigroupCoeff, σρ, σc]
      _ = (s * σρ) ^ 2 := by
              field_simp [hσc_ne]
  have hsq :
      (σc * Real.sqrt (1 - a ^ 2)) ^ 2 = (Real.sqrt (1 - s ^ 2)) ^ 2 := by
    calc
      (σc * Real.sqrt (1 - a ^ 2)) ^ 2
          = σc ^ 2 * (Real.sqrt (1 - a ^ 2)) ^ 2 := by ring
      _ = σc ^ 2 * (1 - a ^ 2) := by rw [Real.sq_sqrt ha_nonneg]
      _ = σc ^ 2 - (s * σρ) ^ 2 := by nlinarith [ha_mul]
      _ = 1 - s ^ 2 := by
            rw [hσc_sq]
            rw [show (s * σρ) ^ 2 = s ^ 2 * σρ ^ 2 by ring]
            rw [hσρ_sq]
            ring
      _ = (Real.sqrt (1 - s ^ 2)) ^ 2 := by rw [Real.sq_sqrt hs_nonneg]
  have hleft_nonneg : 0 ≤ σc * Real.sqrt (1 - a ^ 2) :=
    mul_nonneg (le_of_lt hσc_pos) (Real.sqrt_nonneg _)
  have hright_nonneg : 0 ≤ Real.sqrt (1 - s ^ 2) := Real.sqrt_nonneg _
  exact sq_eq_sq_iff_eq_or_eq_neg.1 hsq |>.elim
    (fun h => h)
    (fun hneg => by
      have hright_le_zero : Real.sqrt (1 - s ^ 2) ≤ 0 := by
        have : 0 ≤ -Real.sqrt (1 - s ^ 2) := by simpa [hneg] using hleft_nonneg
        linarith
      have hright_zero : Real.sqrt (1 - s ^ 2) = 0 := le_antisymm hright_le_zero hright_nonneg
      rw [hright_zero]
      rw [hright_zero] at hneg
      simpa using hneg)

/--
Coordinatewise diagonal Gaussian semigroup:
applying scalar noise `ρ` after diagonal noise `s` is the same as diagonal
noise with coefficients `ρ * s i`.
-/
theorem gaussianNoiseOp_diagonalGaussianNoiseOp_semigroup
    (ρ : ℝ) (hρ : ρ ^ 2 < 1) (s : Fin n → ℝ) (hs : ∀ i, s i ^ 2 ≤ 1)
    (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    Gaussian.gaussianNoiseOp n ρ (diagonalGaussianNoiseOp n s f) =
      diagonalGaussianNoiseOp n (fun i => ρ * s i) f := by
  classical
  funext x
  let σρ : ℝ := Real.sqrt (1 - ρ ^ 2)
  let c : Fin n → ℝ := fun i => ρ * s i
  let σc : Fin n → ℝ := fun i => Real.sqrt (1 - c i ^ 2)
  let a : Fin n → ℝ := fun i => diagonalSemigroupCoeff ρ (s i)
  let F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
    fun z =>
      f fun i => ρ * (s i * x i) +
        (s i * (z.1 i * σρ) + z.2 i * Real.sqrt (1 - s i ^ 2))
  have hF_meas : Measurable F := by
    have hlin : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        (fun i => ρ * (s i * x i) +
          (s i * (z.1 i * σρ) + z.2 i * Real.sqrt (1 - s i ^ 2))) := by
      refine Measurable.of_eval fun i => ?_
      have hz₁ : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.1 i :=
        (measurable_pi_apply i).comp measurable_fst
      have hz₂ : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.2 i :=
        (measurable_pi_apply i).comp measurable_snd
      exact measurable_const.add
        ((measurable_const.mul (hz₁.mul measurable_const)).add
          (hz₂.mul measurable_const))
    exact hf_meas.comp hlin
  have hF_int : Integrable F ((μg).prod μg) := by
    rcases hf_bdd with ⟨M, hM⟩
    refine Integrable.of_bound hF_meas.aestronglyMeasurable M ?_
    refine Filter.Eventually.of_forall fun z => ?_
    simpa [F, Real.norm_eq_abs] using hM _
  have hLHS :
      Gaussian.gaussianNoiseOp n ρ (diagonalGaussianNoiseOp n s f) x =
        ∫ z : (Fin n → ℝ) × (Fin n → ℝ), F z ∂((μg).prod μg) := by
    have hiter :
        Gaussian.gaussianNoiseOp n ρ (diagonalGaussianNoiseOp n s f) x =
          ∫ z₁ : Fin n → ℝ, ∫ z₂ : Fin n → ℝ, F (z₁, z₂) ∂μg ∂μg := by
      simp [Gaussian.gaussianNoiseOp, diagonalGaussianNoiseOp, F, σρ, mul_add, add_assoc,
        mul_left_comm, mul_comm, gaussianPi]
    have hprod :
        (∫ z₁ : Fin n → ℝ, ∫ z₂ : Fin n → ℝ, F (z₁, z₂) ∂μg ∂μg) =
          ∫ z : (Fin n → ℝ) × (Fin n → ℝ), F z ∂((μg).prod μg) := by
      simpa [integral_prod, Function.uncurry] using
        (integral_prod (μ := μg) (ν := μg) (f := fun z => F z) hF_int).symm
    exact hiter.trans hprod
  have ha_sq : ∀ i, a i ^ 2 ≤ 1 := by
    intro i
    exact diagonalSemigroup_coeff_sq_le_one hρ (hs i)
  let G : (Fin n → ℝ) → ℝ := fun z => f fun i => c i * x i + σc i * z i
  have hG_meas : Measurable G := by
    have hlin : Measurable fun z : Fin n → ℝ => (fun i => c i * x i + σc i * z i) := by
      refine Measurable.of_eval fun i => ?_
      exact measurable_const.add (measurable_const.mul (measurable_pi_apply i))
    exact hf_meas.comp hlin
  have hmap :
      ((μg).prod μg).map (diagonalGaussianCouplingVec (n := n) a) = μg :=
    gaussianPi_prod_map_diagonalGaussianCouplingVec (n := n) a ha_sq
  have hG_pull :
      (∫ z : Fin n → ℝ, G z ∂μg) =
        ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
          G (diagonalGaussianCouplingVec (n := n) a z) ∂((μg).prod μg) := by
    calc
      (∫ z : Fin n → ℝ, G z ∂μg)
          = ∫ z : Fin n → ℝ, G z
              ∂(((μg).prod μg).map (diagonalGaussianCouplingVec (n := n) a)) := by
              simp [hmap]
      _ = ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
          G (diagonalGaussianCouplingVec (n := n) a z) ∂((μg).prod μg) := by
              exact integral_map
                (measurable_diagonalGaussianCouplingVec (n := n) a).aemeasurable
                hG_meas.aestronglyMeasurable
  have hGF : (fun z => G (diagonalGaussianCouplingVec (n := n) a z)) = F := by
    funext z
    apply congrArg f
    funext i
    have hcoef₁ : σc i * a i = s i * σρ := by
      simpa [σc, a, c, σρ] using diagonalSemigroup_sqrt_mul_coeff hρ (hs i)
    have hcoef₂ :
        σc i * Real.sqrt (1 - a i ^ 2) = Real.sqrt (1 - s i ^ 2) := by
      simpa [σc, a, c] using
        diagonalSemigroup_sqrt_mul_sqrt_one_sub_coeff_sq hρ (hs i)
    calc
      c i * x i + σc i * (diagonalGaussianCouplingVec (n := n) a z i)
          = ρ * (s i * x i) +
              ((σc i * a i) * z.1 i +
                (σc i * Real.sqrt (1 - a i ^ 2)) * z.2 i) := by
                simp [diagonalGaussianCouplingVec, c]
                ring
      _ = ρ * (s i * x i) +
              ((s i * σρ) * z.1 i + Real.sqrt (1 - s i ^ 2) * z.2 i) := by
                rw [hcoef₁, hcoef₂]
      _ = ρ * (s i * x i) +
              (s i * (z.1 i * σρ) + z.2 i * Real.sqrt (1 - s i ^ 2)) := by
                ring
  have hRHS :
      diagonalGaussianNoiseOp n (fun i => ρ * s i) f x =
        ∫ z : (Fin n → ℝ) × (Fin n → ℝ), F z ∂((μg).prod μg) := by
    have hdiag :
        diagonalGaussianNoiseOp n (fun i => ρ * s i) f x =
          ∫ z : Fin n → ℝ, G z ∂μg := by
      simp [diagonalGaussianNoiseOp, G, c, σc]
    exact hdiag.trans (by simpa [hGF] using hG_pull)
  exact hLHS.trans hRHS.symm

end

end Invariance.Mossel
