import Gaussian.KindlerODonnell.RotationSensitivity
import Gaussian.Bivariate.Coupling.CharFun

/-!
# Kindler–O'Donnell §2.2: subadditivity of rotation sensitivity

This file proves the subadditivity of Gaussian rotation sensitivity (Theorem 2.4) of
Kindler–O'Donnell, *Gaussian noise sensitivity and Fourier tails*, and its consequences
Theorems 1.1, 1.2 and 2.5.

## Main results

* Rotation coupling used in the proof of Theorem 2.4: for independent standard Gaussians `X, Y`,
  `Z(θ) = cos θ · X + sin θ · Y`, and `(Z(a), Z(b))` is `cos (b - a)`-correlated:
  `map_rotationPair_eq_bivariateGaussian` (one coordinate) and `map_rotationPairVec_eq_corrPairLaw`
  (`d` coordinates).
* Theorem 2.4 (subadditivity): `rotSens_sum_le`.
* Theorem 1.1: `rotSens_mul_le` (`(1/ℓ) RS_f(ℓε) ≤ RS_f(ε)`).
* Theorem 2.5: `rotSens_ge_var` (`ε = π/(2ℓ)`), `rotSens_ge_of_odd` (`ε = π/ℓ`, odd `f`).
* Theorem 1.2: `rotSensSet_ge_of_vol_half`.

## Implementation notes

The one-coordinate coupling is identified by characteristic functions
(`Gaussian.charFunDual_gaussianCoupling`): the map
`(x, y) ↦ (cos a x + sin a y, cos b x + sin b y)` pushes `N(0,1)⊗N(0,1)` to a centred Gaussian
with covariance `[[1, cos(b-a)], [cos(b-a), 1]]`, the same as `bivariateGaussian (cos (b - a))`.
`Measure.pi_map_pi` passes from one coordinate to `d` coordinates, and Theorem 2.4 is a union
bound along the chain `Z(θ₀), …, Z(θ_ℓ)`. Theorem 2.5 combines it with Fact 2.3
(`rotSens_pi_div_two_fun`, `rotSens_pi_of_odd`).
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace Gaussian.KindlerODonnell
section

/-- The rotation pair `(Z(a), Z(b))` for `Z(θ) = cos θ · x + sin θ · y` (one coordinate). -/
def rotationPair (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos a * p.1 + Real.sin a * p.2, Real.cos b * p.1 + Real.sin b * p.2)

/-- The `d`-dimensional rotation pair, applied coordinatewise to `(X, Y)` packed as
`Fin d → ℝ × ℝ`. -/
def rotationPairVec {d : ℕ} (a b : ℝ) (xy : Fin d → ℝ × ℝ) : Fin d → ℝ × ℝ :=
  fun i => rotationPair a b (xy i)

/-- `rotationPair a b` as a continuous linear map. -/
def rotationPairCLM (a b : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Real.cos a • ContinuousLinearMap.fst ℝ ℝ ℝ + Real.sin a • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (Real.cos b • ContinuousLinearMap.fst ℝ ℝ ℝ + Real.sin b • ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma coe_rotationPairCLM (a b : ℝ) : ⇑(rotationPairCLM a b) = rotationPair a b := by
  funext p
  simp [rotationPairCLM, rotationPair]

lemma measurable_rotationPair (a b : ℝ) : Measurable (rotationPair a b) := by
  rw [← coe_rotationPairCLM]
  exact (rotationPairCLM a b).measurable

/-- A continuous linear functional on `ℝ × ℝ` in coordinates. -/
lemma clm_prod_apply (L : ℝ × ℝ →L[ℝ] ℝ) (u v : ℝ) :
    L (u, v) = u * L (1, 0) + v * L (0, 1) := by
  have : (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The coupling behind Theorem 2.4: `(Z(a), Z(b))` is `cos(b-a)`-correlated. -/
theorem map_rotationPair_eq_bivariateGaussian (a b : ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (rotationPair a b) =
      bivariateGaussian (Real.cos (b - a)) := by
  rw [← coe_rotationPairCLM, ← bivariateGaussian_at_zero]
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_map, bivariateGaussian, bivariateGaussian,
    charFunDual_gaussianCoupling 0 (by norm_num),
    charFunDual_gaussianCoupling _ (Real.cos_sq_le_one _)]
  congr 1
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, coe_rotationPairCLM, rotationPair]
  simp only [mul_one, mul_zero, add_zero, zero_add]
  rw [clm_prod_apply L (Real.cos a) (Real.cos b), clm_prod_apply L (Real.sin a) (Real.sin b),
    Real.cos_sub]
  have hac := Complex.sin_sq_add_cos_sq (a : ℂ)
  have hbc := Complex.sin_sq_add_cos_sq (b : ℂ)
  push_cast
  linear_combination (-(L (1, 0) : ℂ) ^ 2 / 2) * hac + (-(L (0, 1) : ℂ) ^ 2 / 2) * hbc

/-- `d`-dimensional version: if `(X, Y)` are independent (`corrPairLaw d 0`), then
`(Z(a), Z(b))` has law `corrPairLaw d (cos (b - a))`. -/
theorem map_rotationPairVec_eq_corrPairLaw (d : ℕ) (a b : ℝ) :
    (corrPairLaw d 0).map (rotationPairVec a b) = corrPairLaw d (Real.cos (b - a)) := by
  rw [corrPairLaw, bivariateGaussian_at_zero]
  unfold rotationPairVec
  rw [Measure.pi_map_pi (fun _ => (measurable_rotationPair a b).aemeasurable)]
  simp_rw [map_rotationPair_eq_bivariateGaussian]

lemma measurable_rotationPairVec {d : ℕ} (a b : ℝ) :
    Measurable (rotationPairVec (d := d) a b) :=
  measurable_pi_iff.mpr fun i => (measurable_rotationPair a b).comp (measurable_pi_apply i)

/-- The disagreement event `{f X ≠ f Y}` is measurable for measurable `f`. -/
lemma measurableSet_disagree {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) :
    MeasurableSet {xy : Fin d → ℝ × ℝ | f (pairFst xy) ≠ f (pairSnd xy)} := by
  have h1 : Measurable (pairFst (d := d)) :=
    measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)
  have h2 : Measurable (pairSnd (d := d)) :=
    measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)
  exact (measurableSet_eq_fun (hf.comp h1) (hf.comp h2)).compl

/-- The rotation point `Z(θ) = cos θ · X + sin θ · Y` of a packed pair `(X, Y)`. -/
def rotPoint {d : ℕ} (θ : ℝ) (xy : Fin d → ℝ × ℝ) : Fin d → ℝ :=
  fun i => Real.cos θ * (xy i).1 + Real.sin θ * (xy i).2

/-- `Pr[f(Z(a)) ≠ f(Z(b))]` for independent `X, Y`. -/
def chainDisagree (d : ℕ) (f : (Fin d → ℝ) → ℝ) (a b : ℝ) : ℝ :=
  (corrPairLaw d 0).real {xy | f (rotPoint a xy) ≠ f (rotPoint b xy)}

/-- `RS_f(b - a) = Pr[f(Z(a)) ≠ f(Z(b))]`. -/
lemma rotSens_sub_eq_chainDisagree (d : ℕ) {f : (Fin d → ℝ) → ℝ} (hf : Measurable f)
    (a b : ℝ) : rotSens d f (b - a) = chainDisagree d f a b := by
  rw [rotSens, ← map_rotationPairVec_eq_corrPairLaw,
    map_measureReal_apply (measurable_rotationPairVec a b) (measurableSet_disagree hf)]
  rfl

lemma chainDisagree_self (d : ℕ) (f : (Fin d → ℝ) → ℝ) (a : ℝ) : chainDisagree d f a a = 0 := by
  simp [chainDisagree]

lemma chainDisagree_triangle (d : ℕ) (f : (Fin d → ℝ) → ℝ) (a b c : ℝ) :
    chainDisagree d f a c ≤ chainDisagree d f a b + chainDisagree d f b c := by
  unfold chainDisagree
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro xy hxy
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  exact hxy (h.1.trans h.2)

/-- Union bound along a chain `θ 0, θ 1, …, θ n`. -/
lemma chainDisagree_le_sum (d : ℕ) (f : (Fin d → ℝ) → ℝ) (θ : ℕ → ℝ) (n : ℕ) :
    chainDisagree d f (θ 0) (θ n) ≤
      ∑ k ∈ Finset.range n, chainDisagree d f (θ k) (θ (k + 1)) := by
  induction n with
  | zero => simp [chainDisagree_self]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (chainDisagree_triangle d f _ (θ n) _).trans (by linarith)

/-- **Theorem 2.4 (subadditivity).** `RS_f(ε₁ + ⋯ + ε_ℓ) ≤ RS_f(ε₁) + ⋯ + RS_f(ε_ℓ)`. -/
theorem rotSens_sum_le (d : ℕ) (f : (Fin d → ℝ) → ℝ) (hf : Measurable f)
    (ℓ : ℕ) (ε : Fin ℓ → ℝ) :
    rotSens d f (∑ i, ε i) ≤ ∑ i, rotSens d f (ε i) := by
  set ε' : ℕ → ℝ := fun i => if h : i < ℓ then ε ⟨i, h⟩ else 0 with hε'
  set θ : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, ε' i with hθ
  have hsum : ∀ g : ℝ → ℝ, ∑ i, g (ε i) = ∑ k ∈ Finset.range ℓ, g (ε' k) := by
    intro g
    rw [← Fin.sum_univ_eq_sum_range (fun k => g (ε' k)) ℓ]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hε', i.isLt]
  have hstep : ∀ k, θ (k + 1) - θ k = ε' k := by
    intro k; simp [hθ, Finset.sum_range_succ]
  have htot : ∑ i, ε i = θ ℓ - θ 0 := by
    have h := hsum id
    simp only [id] at h
    rw [h]; simp [hθ]
  rw [htot, rotSens_sub_eq_chainDisagree d hf, hsum (rotSens d f)]
  refine (chainDisagree_le_sum d f θ ℓ).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← rotSens_sub_eq_chainDisagree d hf, hstep]

/-- **Theorem 1.1.** `RS_f(ε) ≥ (1/ℓ) RS_f(ℓ ε)` for all `ε ∈ ℝ`, `ℓ ∈ ℕ`
(for `ℓ = 0` the left side is `0` by the convention `1/0 = 0`). -/
theorem rotSens_mul_le (d : ℕ) (f : (Fin d → ℝ) → ℝ) (hf : Measurable f)
    (ε : ℝ) (ℓ : ℕ) :
    (1 / (ℓ : ℝ)) * rotSens d f (ℓ * ε) ≤ rotSens d f ε := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simpa using rotSens_nonneg d f ε
  have h := rotSens_sum_le d f hf ℓ (fun _ => ε)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  rw [one_div, inv_mul_le_iff₀ hℓ']
  exact h

/-- **Theorem 2.5.** For measurable Boolean-valued `f` and `ε = π/(2ℓ)`, `ℓ ≥ 1`:
`RS_f(ε) ≥ (ε/π) Var[f]`. -/
theorem rotSens_ge_var (d : ℕ) (f : (Fin d → ℝ) → ℝ) (hf : Measurable f)
    (hb : IsBooleanValued f) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (Real.pi / (2 * ℓ)) / Real.pi * gaussVar d f ≤ rotSens d f (Real.pi / (2 * ℓ)) := by
  have h := rotSens_mul_le d f hf (Real.pi / (2 * ℓ)) ℓ
  have hℓ' : (ℓ : ℝ) ≠ 0 := by positivity
  have hmul : (ℓ : ℝ) * (Real.pi / (2 * ℓ)) = Real.pi / 2 := by field_simp
  rw [hmul, rotSens_pi_div_two_fun d f hf hb] at h
  convert h using 1
  field_simp [Real.pi_ne_zero]

/-- **Theorem 2.5, odd case.** If `f` is measurable, Boolean-valued and odd, then
`RS_f(ε) ≥ ε/π` for `ε = π/ℓ`, `ℓ ≥ 1`. -/
theorem rotSens_ge_of_odd (d : ℕ) (f : (Fin d → ℝ) → ℝ) (hf : Measurable f)
    (hb : IsBooleanValued f) (hodd : ∀ x, f (-x) = -f x) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (Real.pi / ℓ) / Real.pi ≤ rotSens d f (Real.pi / ℓ) := by
  have h := rotSens_mul_le d f hf (Real.pi / ℓ) ℓ
  have hℓ' : (ℓ : ℝ) ≠ 0 := by positivity
  have hmul : (ℓ : ℝ) * (Real.pi / ℓ) = Real.pi := by field_simp
  rw [hmul, rotSens_pi_of_odd d f hb hodd] at h
  convert h using 1
  field_simp [Real.pi_ne_zero]

/-- **Theorem 1.2** (and the volume-½ clause of Theorem 2.5): if `vol(A) = ½` then
`RS_A(ε) ≥ ε/π` for `ε = π/(2ℓ)`, `ℓ ≥ 1`. -/
theorem rotSensSet_ge_of_vol_half (d : ℕ) (A : Set (Fin d → ℝ)) (hA : MeasurableSet A)
    (hvol : gaussVol d A = 1 / 2) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (Real.pi / (2 * ℓ)) / Real.pi ≤ rotSensSet d A (Real.pi / (2 * ℓ)) := by
  have h := rotSens_ge_var d (pmIndicator A) (measurable_pmIndicator hA)
    (isBooleanValued_pmIndicator A) ℓ hℓ
  rw [gaussVar_pmIndicator d hA, hvol] at h
  rw [rotSensSet]
  convert h using 1
  norm_num

end
end Gaussian.KindlerODonnell
