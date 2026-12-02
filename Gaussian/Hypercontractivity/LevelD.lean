import Gaussian.Hypercontractivity.BonamiBeckner
import Gaussian.Hypercontractivity.LevelDArith
import Gaussian.Hypercontractivity.OU.DualGeneral

/-!
# The Gaussian level-`d` inequality

The **Gaussian level-`d` inequality** (Eldan–Moshkovitz, ECCC TR20-093, Lemma 2.2/2.3):

> if `A ⊆ ℝⁿ` has Gaussian measure `α`, `p` is a Hermite polynomial of degree `≤ d` with
> `‖p‖₂ = 1`, and `d ≤ 2 log(1/α)`, then `|𝔼[1_A · p]| ≤ (2e log(1/α)/d)^{d/2} · α`.

## Structure of the proof

The Boolean proof (`Boolean.Cube.level_d_inequality_bound`), transported to Gaussian space:

1. `p` has degree `≤ d`, so `⟪1_A, p⟫ = ⟪P_{≤d} 1_A, p⟫` (self-adjointness of the projection),
   and Cauchy–Schwarz gives `|𝔼[1_A p]| ≤ ‖P_{≤d} 1_A‖₂` since `‖p‖₂ = 1`.
2. `‖P_{≤d} 1_A‖₂²` is the low-degree Hermite mass, and
   `s^d ‖P_{≤d} 1_A‖₂² ≤ (∫ |1_A|^{1+s})^{2/(1+s)} = α^{2/(1+s)}`
   (`Gaussian.Hypercontractivity.lowDegreeCoeffMass_le_of_bdd`, which uses the dual Gaussian
   Bonami–Beckner inequality `gaussian_bonami_beckner_of_bdd`; the indicator takes values in
   `{0,1}`, so it satisfies the boundedness hypothesis).
3. Choose `s = d/(2 log(1/α))` and apply `levelD_arith_dual`, which gives the paper's constant
   `(2e/d · log(1/α))^{d/2}`.

The three steps are `abs_inner_le_norm_lowDegreeProj`, `norm_sq_lowDegreeProj_indicator_le`
and `levelD_arith_dual`.

## Relation to `UniqueGames.EldanMoshkovitz.gaussian_level_d_inequality`

`UniqueGames.EldanMoshkovitz.gaussian_level_d_inequality` states the degree hypothesis as
`hp.toLp p ∈ UniqueGames.EldanMoshkovitz.lowDegreeSpan n d`. The `Gaussian` toolkit does not
import the `UniqueGames.EldanMoshkovitz` component (which imports this file), so the hypothesis
is phrased here as

`lowDegreeProjL2 d (hp.toLp p) = hp.toLp p`,

which is equivalent to membership in `lowDegreeSpan` and follows from it by
`UniqueGames.EldanMoshkovitz.lowDegreeProjL2_eq_self_of_mem`. The theorem
`UniqueGames.EldanMoshkovitz.gaussian_level_d_inequality` is obtained from
`gaussian_level_d_inequality_of_proj` by that conversion.
-/

namespace Gaussian
namespace Hypercontractivity

open scoped BigOperators InnerProductSpace
open BigOperators Finset MeasureTheory ProbabilityTheory
open Gaussian.Hermite

noncomputable section

variable {n : ℕ}

/-! ## Self-adjointness of the low-degree projection

The same statement as `UniqueGames.EldanMoshkovitz.inner_lowDegreeProjL2_comm`, which is stated
in a module that imports this one. -/

/-- Expansion of `⟪G, P_{≤d} F⟫` in the Hermite basis. -/
lemma inner_lowDegreeProjL2_right' (d : ℕ)
    (F G : (Fin n → ℝ) →₂[_root_.gaussianPi n] ℝ) :
    ⟪G, lowDegreeProjL2 (n := n) d F⟫_ℝ
      = ∑ α ∈ lowDegreeMultiIndexFinset n d,
          ⟪hermiteL2 (n := n) α, F⟫_ℝ * ⟪hermiteL2 (n := n) α, G⟫_ℝ := by
  classical
  show ⟪G, ∑ α ∈ lowDegreeMultiIndexFinset n d,
      (⟪hermiteL2 (n := n) α, F⟫_ℝ) • hermiteL2 (n := n) α⟫_ℝ = _
  rw [inner_sum]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [real_inner_smul_right, real_inner_comm G (hermiteL2 (n := n) α)]

/-- `lowDegreeProjL2 d` is self-adjoint. -/
lemma inner_lowDegreeProjL2_comm' (d : ℕ)
    (F G : (Fin n → ℝ) →₂[_root_.gaussianPi n] ℝ) :
    ⟪G, lowDegreeProjL2 (n := n) d F⟫_ℝ = ⟪F, lowDegreeProjL2 (n := n) d G⟫_ℝ := by
  rw [inner_lowDegreeProjL2_right', inner_lowDegreeProjL2_right']
  exact Finset.sum_congr rfl (fun α _ => mul_comm _ _)

/-! ## Low-degree mass as a norm -/

/-- `lowDegreeCoeffMass d f = ‖P_{≤d} f‖²`: the `tsum` definition of low-degree Hermite mass
agrees with the norm of the finite-rank projection. -/
lemma lowDegreeCoeffMass_eq_norm_sq (d : ℕ)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n)) :
    lowDegreeCoeffMass (n := n) d f = ‖lowDegreeProjL2 (n := n) d (hf.toLp f)‖ ^ 2 := by
  classical
  rw [norm_sq_lowDegreeProjL2]
  unfold lowDegreeCoeffMass
  rw [tsum_eq_sum (s := lowDegreeMultiIndexFinset n d) ?_]
  · refine Finset.sum_congr rfl (fun α hα => ?_)
    have hdeg : multiDegree (n := n) α ≤ d :=
      multiDegree_le_of_mem_lowDegreeMultiIndexFinset (n := n) (d := d) hα
    simp only [hdeg, ↓reduceIte]
    rw [hermiteCoeff_eq_inner_hermiteL2_toLp (n := n) f hf α]
  · intro β hβ
    have hdeg : ¬ multiDegree (n := n) β ≤ d := by
      intro hle
      exact hβ (mem_lowDegreeMultiIndexFinset_of_multiDegree_le (n := n) (d := d) hle)
    simp only [hdeg, ↓reduceIte]

/-! ## The indicator function -/

/-- The real indicator of a measurable set is in `L²(γⁿ)`. -/
lemma memLp_indicator (A : Set (Fin n → ℝ)) (hAmeas : MeasurableSet A) :
    MemLp (A.indicator (fun _ => (1 : ℝ))) 2 (_root_.gaussianPi n) :=
  memLp_indicator_const 2 hAmeas.nullMeasurableSet 1 (Or.inr (measure_ne_top _ _))

/-- `∫ |1_A|^{1+s} dγ = γ(A)` for `s > -1`: the integrand is again the indicator. -/
lemma integral_abs_indicator_rpow (A : Set (Fin n → ℝ)) (hAmeas : MeasurableSet A)
    {s : ℝ} (hs : 0 < s) :
    (∫ x, |A.indicator (fun _ => (1 : ℝ)) x| ^ (1 + s) ∂(_root_.gaussianPi n))
      = (_root_.gaussianPi n).real A := by
  have hpt : ∀ x : Fin n → ℝ,
      |A.indicator (fun _ => (1 : ℝ)) x| ^ (1 + s)
        = A.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      simp
    · rw [Set.indicator_of_notMem hx]
      simp [Real.zero_rpow (by positivity : (1 : ℝ) + s ≠ 0)]
  simp only [hpt]
  rw [MeasureTheory.integral_indicator_const _ hAmeas]
  simp [MeasureTheory.measureReal_def]

/-! ## Pairing with an `L²` function -/

/-- The Bochner pairing is the `L²` inner product. -/
lemma integral_mul_eq_inner (f g : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 (_root_.gaussianPi n)) (hg : MemLp g 2 (_root_.gaussianPi n)) :
    (∫ x, f x * g x ∂(_root_.gaussianPi n)) = ⟪hf.toLp f, hg.toLp g⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def]
  refine (MeasureTheory.integral_congr_ae ?_).symm
  filter_upwards [MeasureTheory.MemLp.coeFn_toLp hf, MeasureTheory.MemLp.coeFn_toLp hg]
    with x hx hy
  simp [hx, hy, mul_comm]

/-! ## Step 1: Cauchy–Schwarz against the low-degree part -/

/-- If `p` has Hermite degree `≤ d` and `‖p‖₂ = 1`, then `|⟪F, p⟫| ≤ ‖P_{≤d} F‖`. -/
lemma abs_inner_le_norm_lowDegreeProj (d : ℕ)
    (F P : (Fin n → ℝ) →₂[_root_.gaussianPi n] ℝ)
    (hPdeg : lowDegreeProjL2 (n := n) d P = P) (hPnorm : ‖P‖ = 1) :
    |⟪F, P⟫_ℝ| ≤ ‖lowDegreeProjL2 (n := n) d F‖ := by
  have hrw : ⟪F, P⟫_ℝ = ⟪P, lowDegreeProjL2 (n := n) d F⟫_ℝ := by
    rw [inner_lowDegreeProjL2_comm' (n := n) d F P, hPdeg]
  rw [hrw]
  calc |⟪P, lowDegreeProjL2 (n := n) d F⟫_ℝ| ≤ ‖P‖ * ‖lowDegreeProjL2 (n := n) d F‖ :=
        abs_real_inner_le_norm _ _
    _ = ‖lowDegreeProjL2 (n := n) d F‖ := by rw [hPnorm, one_mul]

/-! ## Step 2: the hypercontractive bound on `‖P_{≤d} 1_A‖` -/

/-- For a bounded measurable `f` and `0 < s ≤ 1`,
`s^d · lowDegreeCoeffMass d f ≤ (∫ |f|^{1+s} dγ)^{2/(1+s)}`: the bounded-input case of
`lowDegreeCoeffMass_le`.

For `s ∈ (0,1)` this is the dual Gaussian Bonami–Beckner inequality
`Gaussian.Hypercontractivity.gaussian_bonami_beckner_of_bdd`, and the case `s = 1` is
`lowDegreeCoeffMass_le_one` (Parseval). The truncation argument behind `gaussian_bonami_beckner`
(for unbounded `f`) is not needed. The level-`d` inequality applies this lemma to an indicator,
which is bounded. -/
lemma lowDegreeCoeffMass_le_of_bdd {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (d : ℕ)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n)) (hf_meas : Measurable f)
    {M : ℝ} (hM_pos : 0 < M) (hM : ∀ z, |f z| ≤ M) :
    s ^ d * lowDegreeCoeffMass (n := n) d f
      ≤ (∫ x, |f x| ^ (1 + s) ∂(_root_.gaussianPi n)) ^ (2 / (1 + s)) := by
  rcases hs1.lt_or_eq with h | h
  · exact le_trans
      (rho_pow_mul_lowDegreeCoeffMass_le_gaussianExpectation (n := n) s ⟨hs0, h⟩ d f hf)
      (gaussian_bonami_beckner_of_bdd (n := n) s hs0 h f hf_meas M hM_pos hM)
  · subst h
    exact lowDegreeCoeffMass_le_one (n := n) d f hf

/-- `‖P_{≤d} 1_A‖² ≤ s^{-d} α^{2/(1+s)}` for `0 < s ≤ 1`. -/
lemma norm_sq_lowDegreeProj_indicator_le (d : ℕ)
    (A : Set (Fin n → ℝ)) (hAmeas : MeasurableSet A)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ‖lowDegreeProjL2 (n := n) d ((memLp_indicator A hAmeas).toLp
        (A.indicator (fun _ => (1 : ℝ))))‖ ^ 2
      ≤ (s ^ d)⁻¹ * ((_root_.gaussianPi n).real A) ^ (2 / (1 + s)) := by
  have hf := memLp_indicator (n := n) A hAmeas
  have hind_meas : Measurable (A.indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator hAmeas
  have hind_bdd : ∀ z, |A.indicator (fun _ => (1 : ℝ)) z| ≤ 1 := by
    intro z
    by_cases hz : z ∈ A <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hz]
  have hmass :=
    lowDegreeCoeffMass_le_of_bdd (n := n) hs0 hs1 d _ hf hind_meas
      (M := 1) one_pos hind_bdd
  rw [integral_abs_indicator_rpow (n := n) A hAmeas hs0] at hmass
  rw [← lowDegreeCoeffMass_eq_norm_sq (n := n) d _ hf]
  have hspow : (0 : ℝ) < s ^ d := pow_pos hs0 d
  rw [← le_div_iff₀' hspow] at hmass
  rw [div_eq_inv_mul] at hmass
  exact hmass

/-! ## The level-`d` inequality -/

/-- **Gaussian level-`d` inequality** (Eldan–Moshkovitz, Lemma 2.2/2.3). If `A` has Gaussian
measure `α ∈ (0,1)`, `0 < d ≤ 2 log(1/α)`, and `p ∈ L²` satisfies `P_{≤d} p = p` and
`‖p‖₂ = 1`, then `|𝔼[1_A p]| ≤ (2e/d · log(1/α))^{d/2} · α`.

This is `UniqueGames.EldanMoshkovitz.gaussian_level_d_inequality`, with the degree hypothesis
stated as `lowDegreeProjL2 d (hp.toLp p) = hp.toLp p` instead of membership in
`UniqueGames.EldanMoshkovitz.lowDegreeSpan n d` (see the module docstring;
`UniqueGames.EldanMoshkovitz.lowDegreeProjL2_eq_self_of_mem` converts between the two). -/
theorem gaussian_level_d_inequality_of_proj (d : ℕ) (hd : 0 < d)
    (A : Set (Fin n → ℝ)) (hAmeas : MeasurableSet A)
    (α : ℝ) (hα : (_root_.gaussianPi n).real A = α) (hα0 : 0 < α) (hα1 : α < 1)
    (hdα : (d : ℝ) ≤ 2 * Real.log (1 / α))
    (p : (Fin n → ℝ) → ℝ) (hp : MemLp p 2 (_root_.gaussianPi n))
    (hpdeg : lowDegreeProjL2 (n := n) d (hp.toLp p) = hp.toLp p)
    (hpnorm : ‖hp.toLp p‖ = 1) :
    |∫ x, A.indicator (fun _ => (1 : ℝ)) x * p x ∂(_root_.gaussianPi n)|
      ≤ (2 * Real.exp 1 / d * Real.log (1 / α)) ^ ((d : ℝ) / 2) * α := by
  classical
  set s : ℝ := levelDNoiseSq d α with hs
  have hs0 : 0 < s := levelDNoiseSq_pos hd hα0 hα1
  have hs1 : s ≤ 1 := levelDNoiseSq_le_one hα0 hα1 hdα
  have hfA := memLp_indicator (n := n) A hAmeas
  set F : (Fin n → ℝ) →₂[_root_.gaussianPi n] ℝ := hfA.toLp (A.indicator (fun _ => (1 : ℝ))) with hF
  -- Step 1: Cauchy–Schwarz.
  have hstep1 :
      |∫ x, A.indicator (fun _ => (1 : ℝ)) x * p x ∂(_root_.gaussianPi n)|
        ≤ ‖lowDegreeProjL2 (n := n) d F‖ := by
    rw [integral_mul_eq_inner (n := n) _ p hfA hp]
    exact abs_inner_le_norm_lowDegreeProj (n := n) d F (hp.toLp p) hpdeg hpnorm
  -- Step 2: the hypercontractive bound.
  have hstep2 : ‖lowDegreeProjL2 (n := n) d F‖ ^ 2 ≤ (s ^ d)⁻¹ * α ^ (2 / (1 + s)) := by
    have := norm_sq_lowDegreeProj_indicator_le (n := n) d A hAmeas hs0 hs1
    rwa [hα] at this
  -- Step 3: the optimization.
  have hstep3 :
      (s ^ d)⁻¹ * α ^ (2 / (1 + s))
        ≤ ((2 * Real.exp 1 / d * Real.log (1 / α)) ^ ((d : ℝ) / 2) * α) ^ 2 :=
    levelD_arith_dual hd hα0 hα1
  -- Combine: `x ≤ ‖P F‖` and `‖P F‖² ≤ C²` with `C ≥ 0` gives `x ≤ C`.
  have hCnonneg : (0 : ℝ) ≤ (2 * Real.exp 1 / d * Real.log (1 / α)) ^ ((d : ℝ) / 2) * α := by
    have hlog : 0 < Real.log (1 / α) := log_one_div_pos hα0 hα1
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hsq : ‖lowDegreeProjL2 (n := n) d F‖ ^ 2
      ≤ ((2 * Real.exp 1 / d * Real.log (1 / α)) ^ ((d : ℝ) / 2) * α) ^ 2 :=
    hstep2.trans hstep3
  have hnorm_le : ‖lowDegreeProjL2 (n := n) d F‖
      ≤ (2 * Real.exp 1 / d * Real.log (1 / α)) ^ ((d : ℝ) / 2) * α :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) hCnonneg (by norm_num)).1 hsq
  exact hstep1.trans hnorm_le

end

end Hypercontractivity
end Gaussian
