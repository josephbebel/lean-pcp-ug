import Gaussian.KindlerODonnell.RotationSensitivity
import Gaussian.Borell.Crossing

/-!
# Kindler–O'Donnell §2.1–2.2: Sheppard's formula and the equality case (Remark 2.6)

This file proves Sheppard's formula for the rotation sensitivity of a halfspace through the
origin, and the resulting tightness statements of Kindler–O'Donnell, *Gaussian noise sensitivity
and Fourier tails*.

## Main results

* Sheppard's Formula (cited in the paper as an "easy result" [20]; we prove it):
  `rotSensSet_halfspace` : for a halfspace `H = {x | 0 ≤ ⟪a, x⟫}` through the origin (`a ≠ 0`),
  `RS_H(ε) = ε/π` for `ε ∈ [0, π]`.
* Remark 2.6 (equality in the union bound for halfspaces): `rotSensSet_halfspace_nsmul`.
* `gaussVol_halfspace` : `vol(H) = ½` (so halfspaces through the origin are admissible in
  Theorem 1.2 and witness its sharpness).

Erratum (`ERRATA.md`): the paper states `RS_H(ε) = ε/π` with no range; it holds for
`ε ∈ [0, π]` only (in general `RS_H(ε) = arccos(cos ε)/π`, the even `2π`-periodic extension of
`ε/π` from `[0, π]`).

## Implementation notes

The interior case `-1 < ρ < 1` of the sign-crossing probability comes from the orthant formula
`Gaussian.bivariate_gaussian_orthant_prob`; the endpoints `ρ = ±1` are handled directly. A
`d`-dimensional halfspace is reduced to one coordinate by
`Gaussian.bivariateGaussian_linearForm_map`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace Gaussian.KindlerODonnell
section

/-- The halfspace `{x | 0 ≤ ∑ i, a i * x i}` through the origin with normal `a`. -/
def halfspace {d : ℕ} (a : Fin d → ℝ) : Set (Fin d → ℝ) := {x | 0 ≤ ∑ i, a i * x i}

lemma measurableSet_halfspace {d : ℕ} (a : Fin d → ℝ) : MeasurableSet (halfspace a) :=
  measurableSet_le measurable_const (by fun_prop)

/-! ### One-dimensional and bivariate lemmas -/

/-- `Pr[Z < 0] = ½` for a standard Gaussian `Z`. -/
lemma gaussianReal_real_Iio_zero : (gaussianReal 0 1).real (Set.Iio (0 : ℝ)) = 1 / 2 := by
  have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0)
    (one_ne_zero : (1 : NNReal) ≠ 0)
  have hsymm : (gaussianReal 0 1).real (Set.Ioi (0 : ℝ)) =
      (gaussianReal 0 1).real (Set.Iio 0) := by
    have h := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at h
    conv_lhs => rw [← h]
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi]
    congr 1
    ext x
    simp
  have hIci : (gaussianReal 0 1).real (Set.Ici (0 : ℝ)) = (gaussianReal 0 1).real (Set.Ioi 0) :=
    measureReal_congr Ioi_ae_eq_Ici.symm
  have hc : (gaussianReal 0 1).real (Set.Iio (0 : ℝ)) =
      1 - (gaussianReal 0 1).real (Set.Ici 0) := by
    rw [← Set.compl_Ici, measureReal_compl measurableSet_Ici]
    simp
  linarith

/-- `Pr[Z ≥ 0] = ½` for a standard Gaussian `Z`. -/
lemma gaussianReal_real_Ici_zero : (gaussianReal 0 1).real (Set.Ici (0 : ℝ)) = 1 / 2 := by
  have hc : (gaussianReal 0 1).real (Set.Iio (0 : ℝ)) =
      1 - (gaussianReal 0 1).real (Set.Ici 0) := by
    rw [← Set.compl_Ici, measureReal_compl measurableSet_Ici]
    simp
  rw [gaussianReal_real_Iio_zero] at hc
  linarith

lemma bivariateGaussian_real_fst (ρ : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (bivariateGaussian ρ).real (Prod.fst ⁻¹' s) = (gaussianReal 0 1).real s := by
  rw [← bivariateGaussian_fst_marginal ρ, Measure.fst, map_measureReal_apply measurable_fst hs]

lemma bivariateGaussian_real_snd (ρ : ℝ) (hρ : |ρ| ≤ 1) {s : Set ℝ} (hs : MeasurableSet s) :
    (bivariateGaussian ρ).real (Prod.snd ⁻¹' s) = (gaussianReal 0 1).real s := by
  rw [← bivariateGaussian_snd_marginal ρ hρ, Measure.snd,
    map_measureReal_apply measurable_snd hs]

/-- The sign-crossing region `{(x, y) | sign x ≠ sign y}` (with the convention `sign 0 = +`). -/
def signCrossSet : Set (ℝ × ℝ) :=
  (Set.Ici 0 ×ˢ Set.Iio 0) ∪ (Set.Iio 0 ×ˢ Set.Ici 0)

lemma measurableSet_signCrossSet : MeasurableSet signCrossSet :=
  (measurableSet_Ici.prod measurableSet_Iio).union (measurableSet_Iio.prod measurableSet_Ici)

/-- Interior case of the sign-crossing probability: `Pr[sign X ≠ sign Y] = arccos ρ / π`. -/
lemma bivariateGaussian_real_signCrossSet_of_abs_lt (ρ : ℝ) (hρ : -1 < ρ ∧ ρ < 1) :
    (bivariateGaussian ρ).real signCrossSet = Real.arccos ρ / Real.pi := by
  set μ := bivariateGaussian ρ with hμ
  have hρabs : |ρ| ≤ 1 := abs_le.2 ⟨hρ.1.le, hρ.2.le⟩
  have horth : μ.real (Set.Ioi 0 ×ˢ Set.Iio 0) = Real.arccos ρ / (2 * Real.pi) :=
    Gaussian.bivariate_gaussian_orthant_prob ρ hρ
  -- `{0} × (-∞,0)` is null, so the closed and open quadrants agree.
  have hnull : μ.real ({(0 : ℝ)} ×ˢ Set.Iio (0 : ℝ)) = 0 := by
    refine measureReal_mono_null (s₂ := Prod.fst ⁻¹' {(0 : ℝ)}) ?_ ?_
    · intro p hp
      exact hp.1
    · rw [bivariateGaussian_real_fst ρ (measurableSet_singleton 0)]
      simp [Measure.real, gaussianReal_std_measure_singleton]
  have hA : μ.real (Set.Ici 0 ×ˢ Set.Iio 0) = Real.arccos ρ / (2 * Real.pi) := by
    have hsplit : Set.Ici (0 : ℝ) ×ˢ Set.Iio (0 : ℝ) =
        (Set.Ioi 0 ×ˢ Set.Iio 0) ∪ ({(0 : ℝ)} ×ˢ Set.Iio (0 : ℝ)) := by
      ext ⟨x, y⟩
      simp only [Set.mem_prod, Set.mem_Ici, Set.mem_Iio, Set.mem_union, Set.mem_Ioi,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx, hy⟩
        rcases hx.lt_or_eq with hx | hx
        · exact Or.inl ⟨hx, hy⟩
        · exact Or.inr ⟨hx.symm, hy⟩
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · exact ⟨hx.le, hy⟩
        · exact ⟨hx.symm.le, hy⟩
    rw [hsplit, measureReal_union, hnull, add_zero, horth]
    · rw [Set.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [Set.mem_prod, Set.mem_Ioi, Set.mem_singleton_iff] at h1 h2
      linarith [h1.1, h2.1]
    · exact (measurableSet_singleton 0).prod measurableSet_Iio
  -- The marginals give `Pr[X<0, Y≥0] = Pr[X≥0, Y<0]`.
  have hfst : μ.real (Set.Iio 0 ×ˢ Set.Iio 0) + μ.real (Set.Iio 0 ×ˢ Set.Ici 0) = 1 / 2 := by
    have h := bivariateGaussian_real_fst ρ (measurableSet_Iio (a := (0 : ℝ)))
    rw [gaussianReal_real_Iio_zero] at h
    have hset : Prod.fst ⁻¹' Set.Iio (0 : ℝ) =
        (Set.Iio 0 ×ˢ Set.Iio 0) ∪ (Set.Iio (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, Set.mem_prod, Set.mem_Ici]
      constructor
      · intro hx
        rcases lt_or_ge y 0 with hy | hy
        · exact Or.inl ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hy⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    rw [hset, measureReal_union] at h
    · exact h
    · rw [Set.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [Set.mem_prod, Set.mem_Iio, Set.mem_Ici] at h1 h2
      linarith [h1.2, h2.2]
    · exact measurableSet_Iio.prod measurableSet_Ici
  have hsnd : μ.real (Set.Iio 0 ×ˢ Set.Iio 0) + μ.real (Set.Ici 0 ×ˢ Set.Iio 0) = 1 / 2 := by
    have h := bivariateGaussian_real_snd ρ hρabs (measurableSet_Iio (a := (0 : ℝ)))
    rw [gaussianReal_real_Iio_zero] at h
    have hset : Prod.snd ⁻¹' Set.Iio (0 : ℝ) =
        (Set.Iio 0 ×ˢ Set.Iio 0) ∪ (Set.Ici (0 : ℝ) ×ˢ Set.Iio (0 : ℝ)) := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, Set.mem_prod, Set.mem_Ici]
      constructor
      · intro hy
        rcases lt_or_ge x 0 with hx | hx
        · exact Or.inl ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hy⟩
      · rintro (⟨_, hy⟩ | ⟨_, hy⟩) <;> exact hy
    rw [hset, measureReal_union] at h
    · exact h
    · rw [Set.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [Set.mem_prod, Set.mem_Iio, Set.mem_Ici] at h1 h2
      linarith [h1.1, h2.1]
    · exact measurableSet_Ici.prod measurableSet_Iio
  have hcross : μ.real signCrossSet =
      μ.real (Set.Ici 0 ×ˢ Set.Iio 0) + μ.real (Set.Iio 0 ×ˢ Set.Ici 0) := by
    rw [signCrossSet, measureReal_union]
    · rw [Set.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [Set.mem_prod, Set.mem_Iio, Set.mem_Ici] at h1 h2
      linarith [h1.1, h2.1]
    · exact measurableSet_Iio.prod measurableSet_Ici
  have hB : μ.real (Set.Iio 0 ×ˢ Set.Ici 0) = μ.real (Set.Ici 0 ×ˢ Set.Iio 0) := by linarith
  rw [hcross, hB, hA]
  field_simp
  ring

/-- The sign-crossing probability for `ρ`-correlated standard Gaussians, `ρ ∈ [-1, 1]`
(including the singular endpoints): `Pr[sign X ≠ sign Y] = arccos ρ / π`. -/
lemma bivariateGaussian_real_signCrossSet (ρ : ℝ) (h1 : -1 ≤ ρ) (h2 : ρ ≤ 1) :
    (bivariateGaussian ρ).real signCrossSet = Real.arccos ρ / Real.pi := by
  rcases h2.lt_or_eq with h2 | rfl
  · rcases h1.lt_or_eq with h1 | rfl
    · exact bivariateGaussian_real_signCrossSet_of_abs_lt ρ ⟨h1, h2⟩
    · -- `ρ = -1`: `Y = -X`, so the signs differ iff `X ≠ 0`.
      rw [bivariateGaussian, map_measureReal_apply (gaussianCoupling (-1)).measurable
        measurableSet_signCrossSet]
      have hset : gaussianCoupling (-1) ⁻¹' signCrossSet = Prod.fst ⁻¹' {(0 : ℝ)}ᶜ := by
        ext ⟨x, y⟩
        simp only [Set.mem_preimage, gaussianCoupling_apply, signCrossSet, Set.mem_union,
          Set.mem_prod, Set.mem_Ici, Set.mem_Iio, Set.mem_compl_iff, Set.mem_singleton_iff]
        norm_num
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> intro h <;> subst h <;> simp_all
        · intro hx
          rcases lt_or_gt_of_ne hx with hx | hx
          · exact Or.inr ⟨hx, by linarith⟩
          · exact Or.inl ⟨hx.le, by linarith⟩
      rw [hset, ← map_measureReal_apply measurable_fst
        (measurableSet_singleton (0 : ℝ)).compl, Measure.map_fst_prod]
      simp only [measure_univ, one_smul]
      rw [measureReal_compl (measurableSet_singleton 0)]
      simp [Measure.real, gaussianReal_std_measure_singleton, Real.pi_ne_zero]
  · -- `ρ = 1`: `Y = X`, so the signs never differ.
    rw [bivariateGaussian, map_measureReal_apply (gaussianCoupling 1).measurable
      measurableSet_signCrossSet]
    have hset : gaussianCoupling 1 ⁻¹' signCrossSet = ∅ := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, gaussianCoupling_apply, signCrossSet, Set.mem_union,
        Set.mem_prod, Set.mem_Ici, Set.mem_Iio, Set.mem_empty_iff_false, iff_false]
      norm_num
    rw [hset]
    simp

/-! ### Reduction of a halfspace to one coordinate -/

lemma sum_sq_pos_of_ne_zero {d : ℕ} {a : Fin d → ℝ} (ha : a ≠ 0) : 0 < ∑ i, a i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  have hi' : a i ≠ 0 := hi
  exact Finset.sum_pos' (fun j _ => sq_nonneg (a j)) ⟨i, Finset.mem_univ _, by positivity⟩

/-- The pair `(⟨a, X⟩/‖a‖₂, ⟨a, Y⟩/‖a‖₂)` of normalised linear forms of a correlated pair
`(X, Y)`. -/
def normPairForm {d : ℕ} (a : Fin d → ℝ) (xy : Fin d → ℝ × ℝ) : ℝ × ℝ :=
  (∑ i, a i * (xy i).1 / Real.sqrt (∑ i, a i ^ 2),
    ∑ i, a i * (xy i).2 / Real.sqrt (∑ i, a i ^ 2))

lemma corrPairLaw_real_normPairForm {d : ℕ} (a : Fin d → ℝ) (ha : 0 < ∑ i, a i ^ 2) (ρ : ℝ)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    (corrPairLaw d ρ).real (normPairForm a ⁻¹' S) = (bivariateGaussian ρ).real S := by
  have h := bivariateGaussian_linearForm_map d a ρ ha
  simp only at h
  rw [← h, map_measureReal_apply (by fun_prop) hS]
  rfl

lemma nonneg_sum_div_iff {d : ℕ} (a x : Fin d → ℝ) (ha : 0 < ∑ i, a i ^ 2) :
    0 ≤ ∑ i, a i * x i / Real.sqrt (∑ i, a i ^ 2) ↔ 0 ≤ ∑ i, a i * x i := by
  rw [← Finset.sum_div, le_div_iff₀ (Real.sqrt_pos.2 ha), zero_mul]

/-- The event `{1_H^±(X) ≠ 1_H^±(Y)}` is the sign-crossing event of the normalised projections. -/
lemma rotSens_event_halfspace {d : ℕ} (a : Fin d → ℝ) (ha : 0 < ∑ i, a i ^ 2) :
    {xy : Fin d → ℝ × ℝ |
        pmIndicator (halfspace a) (pairFst xy) ≠ pmIndicator (halfspace a) (pairSnd xy)} =
      normPairForm a ⁻¹' signCrossSet := by
  ext xy
  have h1 := nonneg_sum_div_iff a (fun i => (xy i).1) ha
  have h2 := nonneg_sum_div_iff a (fun i => (xy i).2) ha
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, normPairForm, signCrossSet, Set.mem_union,
    Set.mem_prod, Set.mem_Ici, Set.mem_Iio, pmIndicator, halfspace, pairFst, pairSnd] at h1 h2 ⊢
  rw [← not_le, ← not_le, h1, h2]
  by_cases hx : 0 ≤ ∑ i, a i * (xy i).1 <;> by_cases hy : 0 ≤ ∑ i, a i * (xy i).2 <;>
    simp [hx, hy] <;> norm_num

/-- A halfspace through the origin with nonzero normal has Gaussian volume `½`. -/
theorem gaussVol_halfspace {d : ℕ} (a : Fin d → ℝ) (ha : a ≠ 0) :
    gaussVol d (halfspace a) = 1 / 2 := by
  have hpos := sum_sq_pos_of_ne_zero ha
  have hmarg : (corrPairLaw d 1).map pairFst = _root_.gaussianPi d :=
    Gaussian.bivariateGaussianPi_map_projFst (n := d) 1
  have hset : pairFst ⁻¹' halfspace a = normPairForm a ⁻¹' (Prod.fst ⁻¹' Set.Ici 0) := by
    ext xy
    have h1 := nonneg_sum_div_iff a (fun i => (xy i).1) hpos
    simp only [Set.mem_preimage, halfspace, Set.mem_ofPred_eq, normPairForm, Set.mem_Ici,
      pairFst] at h1 ⊢
    exact h1.symm
  rw [gaussVol, ← hmarg, map_measureReal_apply (by fun_prop) (measurableSet_halfspace a), hset,
    corrPairLaw_real_normPairForm a hpos 1 (measurable_fst measurableSet_Ici),
    bivariateGaussian_real_fst 1 measurableSet_Ici, gaussianReal_real_Ici_zero]

/-- **Sheppard's Formula.** For a halfspace `H` through the origin, `RS_H(ε) = ε/π`,
`ε ∈ [0, π]`. -/
theorem rotSensSet_halfspace {d : ℕ} (a : Fin d → ℝ) (ha : a ≠ 0) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hεπ : ε ≤ Real.pi) :
    rotSensSet d (halfspace a) ε = ε / Real.pi := by
  have hpos := sum_sq_pos_of_ne_zero ha
  rw [rotSensSet, rotSens, rotSens_event_halfspace a hpos,
    corrPairLaw_real_normPairForm a hpos _ measurableSet_signCrossSet,
    bivariateGaussian_real_signCrossSet _ (Real.neg_one_le_cos ε) (Real.cos_le_one ε),
    Real.arccos_cos hε0 hεπ]

/-- **Remark 2.6.** For a halfspace through the origin the union bound in Theorem 2.4 is tight:
`RS_H(ℓ ε) = ℓ · RS_H(ε)` whenever `0 ≤ ε` and `ℓ ε ≤ π`; in particular Theorem 2.5 is tight
(`RS_H(π/(2ℓ)) = 1/(2ℓ)`). -/
theorem rotSensSet_halfspace_nsmul {d : ℕ} (a : Fin d → ℝ) (ha : a ≠ 0) (ε : ℝ) (hε0 : 0 ≤ ε)
    (ℓ : ℕ) (hℓ : ℓ * ε ≤ Real.pi) :
    rotSensSet d (halfspace a) (ℓ * ε) = ℓ * rotSensSet d (halfspace a) ε := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ1
  · simp only [Nat.cast_zero, zero_mul]
    rw [rotSensSet_halfspace a ha 0 le_rfl Real.pi_pos.le, zero_div]
  · have hℓ1' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
    have hεπ : ε ≤ Real.pi := le_trans (by nlinarith) hℓ
    rw [rotSensSet_halfspace a ha _ (mul_nonneg (Nat.cast_nonneg _) hε0) hℓ, rotSensSet_halfspace a ha ε hε0 hεπ]
    ring

end
end Gaussian.KindlerODonnell
