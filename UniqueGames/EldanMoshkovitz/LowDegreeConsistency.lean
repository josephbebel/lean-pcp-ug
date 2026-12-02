import UniqueGames.EldanMoshkovitz.Restriction
import Gaussian.Hypercontractivity.LevelD

/-!
# Lemma 4.2 — low-degree consistency in Gaussian space

Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games* (ECCC TR20-093),
Lemma 4.2:

> Let `f, g : ℝᵏ → {±1}` be anti-symmetric.  Let `1 ≤ d ≤ 2 ln(2/δ)`.  If `f = g` with
> probability `1 − δ` over Gaussian `x`, then `‖f^{≤d} − g^{≤d}‖₂ ≤ 2 (2e ln(2/δ)/d)^{d/2} δ`.

The paper's proof is short *given* the Gaussian level-`d` inequality (its Lemma 2.2, restated as
Lemma 2.3): let `p` be the degree-`≤ d` polynomial of unit `L²` norm maximizing `⟨f − g, p⟩`, note
`‖(f−g)^{≤d}‖₂ = ⟨f − g, p⟩`, that `p` is anti-symmetric because `f − g` is, that
`A = {x : f x > g x}` has measure `δ/2` (anti-symmetry pairs it with `{f < g}`), and that
`⟨f − g, p⟩ = 4 E[1_A · p]`; then apply the level-`d` inequality with `α = δ/2`.

Booleanity and anti-symmetry are required almost everywhere. Requiring both everywhere
would be inconsistent at the origin; the canonical polynomial maximizer is odd pointwise.

## Contents

* **Section A** — the duality `‖P_{≤d} F‖ = ⟨F, p⟩` for `p = P_{≤d}F/‖P_{≤d}F‖`, i.e.
  self-adjointness of `lowDegreeProjL2`.  The Boolean-cube
  analogue is the one-sided `Boolean.Cube.l2_norm_lowDegree_duality_le`.
* **Section B** — parity of the Hermite basis: `H_α(−x) = (−1)^{|α|} H_α(x)`.  Proved from
  `Polynomial.coeff_hermite_of_odd_add`.  This is what makes "`f` anti-symmetric ⟹ `f^{≤d}`
  anti-symmetric" work.
* **Section C** — the Gaussian level-`d` inequality (the paper's Lemmas 2.2/2.3), deduced from
  `Gaussian.Hypercontractivity.gaussian_level_d_inequality_of_proj`, which states the same bound
  with the degree hypothesis phrased as `lowDegreeProjL2 d (toLp p) = toLp p`;
  `lowDegreeProjL2_eq_self_of_mem` converts membership in `lowDegreeSpan n d` into that form.
  The hypercontractive input is `Gaussian.Hypercontractivity.gaussian_bonami_beckner` for
  `0 < s < 1`.
* **Section D** — Lemma 4.2 itself, `lowDegreeConsistency`, reduced to Section C.

## Degenerate cases

`d = 0` is excluded (`0 < d`): with `d = 0` the paper's constant `(2e ln(2/δ)/d)^{d/2}` has a
division by zero.  (The `d = 0` case of the conclusion is separately true and trivial: for
anti-symmetric `f, g` one has `f^{≤0} = g^{≤0} = 0`.)  `δ = 0` and `δ = 1` are excluded by
`0 < δ < 1`.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators InnerProductSpace
open BigOperators Finset MeasureTheory ProbabilityTheory
open Gaussian.Hermite

noncomputable section

variable {n : ℕ}

/-! ## Section A — self-adjointness and duality for `lowDegreeProjL2` -/

/-- Expansion of `⟪G, P_{≤d} F⟫` in the Hermite basis. -/
lemma inner_lowDegreeProjL2_right (d : ℕ) (F G : (Fin n → ℝ) →₂[gaussianPi n] ℝ) :
    ⟪G, lowDegreeProjL2 (n := n) d F⟫_ℝ
      = ∑ α ∈ lowDegreeMultiIndexFinset n d,
          ⟪Gaussian.hermiteL2 (n := n) α, F⟫_ℝ * ⟪Gaussian.hermiteL2 (n := n) α, G⟫_ℝ := by
  classical
  show ⟪G, ∑ α ∈ lowDegreeMultiIndexFinset n d,
      (⟪Gaussian.hermiteL2 (n := n) α, F⟫_ℝ) • Gaussian.hermiteL2 (n := n) α⟫_ℝ = _
  rw [inner_sum]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [real_inner_smul_right, real_inner_comm G (Gaussian.hermiteL2 (n := n) α)]

/-- `lowDegreeProjL2 d` is self-adjoint. -/
theorem inner_lowDegreeProjL2_comm (d : ℕ) (F G : (Fin n → ℝ) →₂[gaussianPi n] ℝ) :
    ⟪G, lowDegreeProjL2 (n := n) d F⟫_ℝ = ⟪F, lowDegreeProjL2 (n := n) d G⟫_ℝ := by
  rw [inner_lowDegreeProjL2_right, inner_lowDegreeProjL2_right]
  exact Finset.sum_congr rfl (fun α _ => mul_comm _ _)

/-- `⟪F, P_{≤d} F⟫ = ‖P_{≤d} F‖²`. -/
theorem inner_lowDegreeProjL2_self (d : ℕ) (F : (Fin n → ℝ) →₂[gaussianPi n] ℝ) :
    ⟪F, lowDegreeProjL2 (n := n) d F⟫_ℝ = ‖lowDegreeProjL2 (n := n) d F‖ ^ 2 := by
  have h1 : ⟪F, lowDegreeProjL2 (n := n) d F⟫_ℝ
      = ⟪lowDegreeProjL2 (n := n) d F, lowDegreeProjL2 (n := n) d F⟫_ℝ := by
    rw [inner_lowDegreeProjL2_comm (n := n) d F (lowDegreeProjL2 (n := n) d F),
      lowDegreeProjL2_idem]
  rw [h1, real_inner_self_eq_norm_sq]

/-- **Duality.**  `‖P_{≤d} F‖` is attained as `⟪F, p⟫` for an explicit degree-`≤ d` unit vector
`p`.  This is the Gaussian analogue of the Boolean `Boolean.Cube.l2_norm_lowDegree_duality_le`, and
it is an *equality*, with the maximizer exhibited. -/
theorem norm_lowDegreeProjL2_eq_inner (d : ℕ) (F : (Fin n → ℝ) →₂[gaussianPi n] ℝ)
    (hF : lowDegreeProjL2 (n := n) d F ≠ 0) :
    ⟪F, ‖lowDegreeProjL2 (n := n) d F‖⁻¹ • lowDegreeProjL2 (n := n) d F⟫_ℝ
      = ‖lowDegreeProjL2 (n := n) d F‖ := by
  have hne : ‖lowDegreeProjL2 (n := n) d F‖ ≠ 0 := norm_ne_zero_iff.2 hF
  rw [real_inner_smul_right, inner_lowDegreeProjL2_self]
  field_simp

/-- The normalizer used in `norm_lowDegreeProjL2_eq_inner` is a unit vector of degree `≤ d`. -/
theorem normalized_lowDegreeProj_mem (d : ℕ) (F : (Fin n → ℝ) →₂[gaussianPi n] ℝ) :
    ‖lowDegreeProjL2 (n := n) d F‖⁻¹ • lowDegreeProjL2 (n := n) d F ∈ lowDegreeSpan n d := by
  refine Submodule.smul_mem _ _ ?_
  show (∑ α ∈ lowDegreeMultiIndexFinset n d,
    (⟪Gaussian.hermiteL2 (n := n) α, F⟫_ℝ) • Gaussian.hermiteL2 (n := n) α) ∈ lowDegreeSpan n d
  refine Submodule.sum_mem _ (fun α hα => ?_)
  exact Submodule.smul_mem _ _
    (hermiteL2_mem_lowDegreeSpan
      (multiDegree_le_of_mem_lowDegreeMultiIndexFinset (n := n) (d := d) hα))

/-! ## Section B — parity of the Hermite basis

`H_j(−x) = (−1)^j H_j(x)`, hence `H_α(−x) = (−1)^{|α|} H_α(x)`.  Consequently the degree-`≤ d`
part of an anti-symmetric function is anti-symmetric, which is what the proof of Lemma 4.2 uses
to convert `⟨f − g, p⟩` into `4 E[1_A p]`. -/

/-- Parity of the univariate Hermite polynomials. -/
theorem aeval_hermite_neg (j : ℕ) (x : ℝ) :
    Polynomial.aeval (-x) (Polynomial.hermite j)
      = (-1) ^ j * Polynomial.aeval x (Polynomial.hermite j) := by
  classical
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases hpar : Even (j + k)
  · have hk : (-1 : ℝ) ^ k = (-1) ^ j := by
      rcases Nat.even_or_odd j with hj | hj
      · have hkev : Even k := (Nat.even_add.1 hpar).1 hj
        rw [hj.neg_one_pow, hkev.neg_one_pow]
      · have hkod : Odd k := by
          rcases Nat.even_or_odd k with hk' | hk'
          · exact absurd ((Nat.even_add.1 hpar).2 hk') (Nat.not_even_iff_odd.2 hj)
          · exact hk'
        rw [hj.neg_one_pow, hkod.neg_one_pow]
    have : (-x : ℝ) ^ k = (-1) ^ j * x ^ k := by
      rw [neg_pow, hk]
    rw [this]
    ring
  · have hodd : Odd (j + k) := Nat.not_even_iff_odd.1 hpar
    have hzero : (Polynomial.hermite j).coeff k = 0 :=
      Polynomial.coeff_hermite_of_odd_add hodd
    rw [hzero]
    simp

/-- Parity of the multivariate Hermite polynomials. -/
theorem hermiteMulti_neg (α : Fin n → ℕ) (x : Fin n → ℝ) :
    Gaussian.hermiteMulti (n := n) α (-x)
      = (-1) ^ (Gaussian.multiDegree (n := n) α) * Gaussian.hermiteMulti (n := n) α x := by
  classical
  show (∏ i, Polynomial.aeval ((-x) i) (Polynomial.hermite (α i)))
    = (-1) ^ (Gaussian.multiDegree (n := n) α) * ∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))
  have hstep : ∀ i : Fin n,
      Polynomial.aeval ((-x) i) (Polynomial.hermite (α i))
        = (-1 : ℝ) ^ (α i) * Polynomial.aeval (x i) (Polynomial.hermite (α i)) := by
    intro i
    show Polynomial.aeval (-(x i)) (Polynomial.hermite (α i)) = _
    exact aeval_hermite_neg (α i) (x i)
  rw [Finset.prod_congr rfl (fun i _ => hstep i), Finset.prod_mul_distrib]
  congr 1
  rw [Gaussian.multiDegree, ← Finset.prod_pow_eq_pow_sum]

/-- Parity of the normalized multivariate Hermite polynomials. -/
theorem hermiteNormalizedMulti_neg (α : Fin n → ℕ) (x : Fin n → ℝ) :
    Gaussian.hermiteNormalizedMulti (n := n) α (-x)
      = (-1) ^ (Gaussian.multiDegree (n := n) α) * Gaussian.hermiteNormalizedMulti (n := n) α x := by
  show Gaussian.hermiteMulti (n := n) α (-x) / _ = _ * (Gaussian.hermiteMulti (n := n) α x / _)
  rw [hermiteMulti_neg]
  ring

/-- The canonical polynomial representative of `f^{≤ d}` is anti-symmetric as soon as all the
Hermite coefficients of `f` in even degrees vanish — in particular for anti-symmetric `f`
(see `hermiteCoeff_eq_zero_of_even_of_antisymm`). -/
theorem mvEval_lowDegreeTruncMv_neg (d : ℕ) (f : (Fin n → ℝ) → ℝ)
    (heven : ∀ α : Fin n → ℕ, Even (Gaussian.multiDegree (n := n) α) → Gaussian.hermiteCoeff (n := n) f α = 0)
    (x : Fin n → ℝ) :
    mvEval (lowDegreeTruncMv (n := n) d f) (-x)
      = - mvEval (lowDegreeTruncMv (n := n) d f) x := by
  classical
  simp only [mvEval_lowDegreeTruncMv]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rcases Nat.even_or_odd (Gaussian.multiDegree (n := n) α) with hp | hp
  · rw [heven α hp]
    ring
  · rw [hermiteNormalizedMulti_neg, hp.neg_one_pow]
    ring

/-! ## Section C — the Gaussian level-`d` inequality

This is the paper's Lemma 2.2 (level-`k` inequality), in the reformulation of its Lemma 2.3.  It
is a consequence of the *Gaussian* hypercontractive inequality (its Lemma 2.1).

`Gaussian.Hypercontractivity.gaussian_level_d_inequality_of_proj` proves it by Cauchy–Schwarz
against the low-degree projection, the hypercontractive bound on `‖P_{≤d} 1_A‖`, and the
choice `s = d/(2 log(1/α))`.  The hypercontractive input is
`Gaussian.Hypercontractivity.gaussian_bonami_beckner`. -/

/-- **Lemma 2.3 (Gaussian level-`d` inequality).**  If `A` has Gaussian measure `α ∈ (0, 1)`,
`p` is a polynomial of degree `≤ d` with `‖p‖₂ = 1`, `0 < d` and `d ≤ 2 ln(1/α)`, then
`|E[1_A · p]| ≤ (2e ln(1/α)/d)^{d/2} α`.

This is `Gaussian.Hypercontractivity.gaussian_level_d_inequality_of_proj` with the degree
hypothesis stated as membership in `lowDegreeSpan n d`. -/
theorem gaussian_level_d_inequality (d : ℕ) (hd : 0 < d)
    (A : Set (Fin n → ℝ)) (hAmeas : MeasurableSet A)
    (α : ℝ) (hα : (gaussianPi n).real A = α) (hα0 : 0 < α) (hα1 : α < 1)
    (hdα : (d : ℝ) ≤ 2 * Real.log (1 / α))
    (p : (Fin n → ℝ) → ℝ) (hp : MemLp p 2 (gaussianPi n))
    (hpdeg : hp.toLp p ∈ lowDegreeSpan n d) (hpnorm : ‖hp.toLp p‖ = 1) :
    |∫ x, A.indicator (fun _ => (1 : ℝ)) x * p x ∂(gaussianPi n)|
      ≤ (2 * Real.exp 1 / d * Real.log (1 / α)) ^ ((d : ℝ) / 2) * α :=
  Gaussian.Hypercontractivity.gaussian_level_d_inequality_of_proj d hd A hAmeas α hα hα0 hα1
    hdα p hp (lowDegreeProjL2_eq_self_of_mem hpdeg) hpnorm

/-! ## Section D — Lemma 4.2

The reduction of Lemma 4.2 to Section C uses symmetry to relate the disagreement event to
the signed integral over `{f > g}`. -/

/-- The Gaussian measure on `ℝⁿ` is invariant under `x ↦ −x`.  Obtained from
`Invariance.Mossel.measurePreserving_gaussianPiOrthogonalMeasurableEquiv` applied to `-id`. -/
theorem measurePreserving_neg :
    MeasurePreserving (fun x : Fin n → ℝ => -x) (gaussianPi n) (gaussianPi n) := by
  have h := Invariance.Mossel.measurePreserving_gaussianPiOrthogonalMeasurableEquiv (n := n)
    (LinearIsometryEquiv.neg ℝ)
  have hfun : ⇑(Invariance.Mossel.gaussianPiOrthogonalMeasurableEquiv (n := n) (LinearIsometryEquiv.neg ℝ))
      = fun x : Fin n → ℝ => -x := by
    funext x
    rfl
  rw [hfun] at h
  exact h

theorem gaussianPi_map_neg :
    (gaussianPi n).map (fun x : Fin n → ℝ => -x) = gaussianPi n :=
  (measurePreserving_neg (n := n)).map_eq

/-- Change of variables `x ↦ −x` under the Gaussian measure. -/
theorem integral_neg_comp (F : (Fin n → ℝ) → ℝ) (hF : AEStronglyMeasurable F (gaussianPi n)) :
    ∫ x, F (-x) ∂(gaussianPi n) = ∫ x, F x ∂(gaussianPi n) := by
  have hmp := measurePreserving_neg (n := n)
  conv_rhs => rw [← hmp.map_eq]
  exact (integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])).symm

/-- For an almost-everywhere anti-symmetric `f`, all even-degree Hermite coefficients vanish. -/
theorem hermiteCoeff_eq_zero_of_even_of_antisymm (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 (gaussianPi n)) (hanti : ∀ᵐ x ∂gaussianPi n, f (-x) = - f x)
    (α : Fin n → ℕ) (hα : Even (Gaussian.multiDegree (n := n) α)) :
    Gaussian.hermiteCoeff (n := n) f α = 0 := by
  set I : ℝ := ∫ x, f x * Gaussian.hermiteMulti (n := n) α x ∂(gaussianPi n) with hI
  have hmeas : AEStronglyMeasurable (fun x => f x * Gaussian.hermiteMulti (n := n) α x)
      (gaussianPi n) := by
    refine hf.aestronglyMeasurable.mul ?_
    exact (hermiteMulti_memLp_two_gaussianPi (n := n) α).aestronglyMeasurable
  have hchange : ∫ x, f (-x) * Gaussian.hermiteMulti (n := n) α (-x) ∂(gaussianPi n) = I :=
    integral_neg_comp (n := n) (fun x => f x * Gaussian.hermiteMulti (n := n) α x) hmeas
  have hpt : ∀ᵐ x ∂gaussianPi n,
      f (-x) * Gaussian.hermiteMulti (n := n) α (-x) = - (f x * Gaussian.hermiteMulti (n := n) α x) := by
    filter_upwards [hanti] with x hx
    rw [hx, hermiteMulti_neg, hα.neg_one_pow]
    ring
  have hneg : ∫ x, f (-x) * Gaussian.hermiteMulti (n := n) α (-x) ∂(gaussianPi n) = -I := by
    rw [integral_congr_ae hpt, integral_neg]
  have hzero : I = 0 := by
    have h2 : I = -I := hchange.symm.trans hneg
    linarith
  show (∫ x, f x * Gaussian.hermiteMulti (n := n) α x ∂(gaussianPi n)) / _ = 0
  rw [← hI, hzero, zero_div]

/-! ### The disagreement sets `{f > g}` and `{f < g}` -/

/-- `x ↦ −x` exchanges `{f > g}` and `{f < g}` almost everywhere when `f, g` are odd
almost everywhere. -/
theorem preimage_neg_posDisagree (f g : (Fin n → ℝ) → ℝ)
    (hfanti : ∀ᵐ x ∂gaussianPi n, f (-x) = - f x)
    (hganti : ∀ᵐ x ∂gaussianPi n, g (-x) = - g x) :
    (fun x : Fin n → ℝ => -x) ⁻¹' {x | g x < f x} =ᵐ[gaussianPi n]
      {x | f x < g x} := by
  filter_upwards [hfanti, hganti] with x hfx hgx
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hfx, hgx, neg_lt_neg_iff]

/-- **`{f > g}` carries exactly half of the disagreement mass** when `f, g` are odd almost
everywhere: negation preserves Gaussian measure and exchanges `{f > g}` and `{f < g}`
almost everywhere, and those two sets partition `{f ≠ g}`. -/
theorem measureReal_posDisagree (f g : (Fin n → ℝ) → ℝ)
    (hfmeas : Measurable f) (hgmeas : Measurable g)
    (hfanti : ∀ᵐ x ∂gaussianPi n, f (-x) = - f x)
    (hganti : ∀ᵐ x ∂gaussianPi n, g (-x) = - g x)
    (δ : ℝ) (hδ : (gaussianPi n).real {x | f x ≠ g x} = δ) :
    (gaussianPi n).real {x | g x < f x} = δ / 2 := by
  have hA : MeasurableSet {x : Fin n → ℝ | g x < f x} := measurableSet_lt hgmeas hfmeas
  have hB : MeasurableSet {x : Fin n → ℝ | f x < g x} := measurableSet_lt hfmeas hgmeas
  have hdisj : Disjoint {x : Fin n → ℝ | g x < f x} {x : Fin n → ℝ | f x < g x} := by
    rw [Set.disjoint_left]
    intro x hx hx'
    simp only [Set.mem_ofPred_eq] at hx hx'
    linarith
  have hunion : {x : Fin n → ℝ | f x ≠ g x}
      = {x : Fin n → ℝ | g x < f x} ∪ {x : Fin n → ℝ | f x < g x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hx
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · exact Or.inr hlt
      · exact Or.inl hgt
    · rintro (hlt | hlt)
      · exact ne_of_gt hlt
      · exact ne_of_lt hlt
  have hBA : (gaussianPi n).real {x : Fin n → ℝ | f x < g x}
      = (gaussianPi n).real {x : Fin n → ℝ | g x < f x} := by
    rw [← measureReal_congr (preimage_neg_posDisagree (n := n) f g hfanti hganti)]
    exact (measurePreserving_neg (n := n)).measureReal_preimage hA.nullMeasurableSet
  rw [hunion, measureReal_union hdisj hB, hBA] at hδ
  linarith

/-- For `{±1}`-valued `f, g`, the difference is `2·1_{f>g} − 2·1_{f<g}` pointwise. -/
theorem sub_eq_two_indicator_sub (f g : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (hfbool : f x = 1 ∨ f x = -1) (hgbool : g x = 1 ∨ g x = -1) :
    f x - g x
      = 2 * {y : Fin n → ℝ | g y < f y}.indicator (fun _ => (1 : ℝ)) x
        - 2 * {y : Fin n → ℝ | f y < g y}.indicator (fun _ => (1 : ℝ)) x := by
  classical
  rcases hfbool with hfx | hfx <;> rcases hgbool with hgx | hgx <;>
    simp [ Set.mem_ofPred_eq, hfx, hgx] <;> norm_num

/-- `1_A(x) · p(x) = (1_A · p)(x)`. -/
theorem indicator_one_mul (A : Set (Fin n → ℝ)) (p : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    A.indicator (fun _ => (1 : ℝ)) x * p x = A.indicator p x := by
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_mul]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]

/-- `1_A · p` is integrable for `p ∈ L²(γⁿ)` (a probability measure, so `L² ⊆ L¹`). -/
theorem integrable_indicator_mul {A : Set (Fin n → ℝ)} (hA : MeasurableSet A)
    {p : (Fin n → ℝ) → ℝ} (hp : MemLp p 2 (gaussianPi n)) :
    Integrable (fun x => A.indicator (fun _ => (1 : ℝ)) x * p x) (gaussianPi n) := by
  have hIp : Integrable p (gaussianPi n) := hp.integrable one_le_two
  refine (hIp.indicator hA).congr ?_
  exact Filter.Eventually.of_forall (fun x => (indicator_one_mul (n := n) A p x).symm)

/-- **`⟨f − g, p⟩ = 4 E[1_{f>g} · p]`** for almost-everywhere odd and Boolean `f, g` and
pointwise odd `p`: the negation change of variables folds the `{f < g}` half onto the
`{f > g}` half with a sign. -/
theorem integral_sub_mul_eq_four_mul (f g p : (Fin n → ℝ) → ℝ)
    (hfmeas : Measurable f) (hgmeas : Measurable g)
    (hfbool : ∀ᵐ x ∂gaussianPi n, f x = 1 ∨ f x = -1)
    (hgbool : ∀ᵐ x ∂gaussianPi n, g x = 1 ∨ g x = -1)
    (hfanti : ∀ᵐ x ∂gaussianPi n, f (-x) = - f x)
    (hganti : ∀ᵐ x ∂gaussianPi n, g (-x) = - g x)
    (hp : MemLp p 2 (gaussianPi n)) (hpanti : ∀ x, p (-x) = - p x) :
    ∫ x, (f x - g x) * p x ∂(gaussianPi n)
      = 4 * ∫ x, {y : Fin n → ℝ | g y < f y}.indicator (fun _ => (1 : ℝ)) x * p x
            ∂(gaussianPi n) := by
  classical
  have hA : MeasurableSet {x : Fin n → ℝ | g x < f x} := measurableSet_lt hgmeas hfmeas
  have hB : MeasurableSet {x : Fin n → ℝ | f x < g x} := measurableSet_lt hfmeas hgmeas
  have hIA : Integrable
      (fun x => {y : Fin n → ℝ | g y < f y}.indicator (fun _ => (1 : ℝ)) x * p x)
      (gaussianPi n) := integrable_indicator_mul (n := n) hA hp
  have hIB : Integrable
      (fun x => {y : Fin n → ℝ | f y < g y}.indicator (fun _ => (1 : ℝ)) x * p x)
      (gaussianPi n) := integrable_indicator_mul (n := n) hB hp
  -- the `{f < g}` integral is the negative of the `{f > g}` integral
  have hswap :
      (∫ x, {y : Fin n → ℝ | f y < g y}.indicator (fun _ => (1 : ℝ)) x * p x ∂(gaussianPi n))
        = - ∫ x, {y : Fin n → ℝ | g y < f y}.indicator (fun _ => (1 : ℝ)) x * p x
              ∂(gaussianPi n) := by
    have hmem : ∀ᵐ x ∂gaussianPi n,
        ((-x) ∈ {y : Fin n → ℝ | g y < f y} ↔ x ∈ {y : Fin n → ℝ | f y < g y}) := by
      filter_upwards [hfanti, hganti] with x hfx hgx
      simp only [hfx, hgx, neg_lt_neg_iff]
    have hpt : ∀ᵐ x ∂gaussianPi n,
        {y : Fin n → ℝ | g y < f y}.indicator (fun _ => (1 : ℝ)) (-x) * p (-x)
          = - ({y : Fin n → ℝ | f y < g y}.indicator (fun _ => (1 : ℝ)) x * p x) := by
      filter_upwards [hmem] with x hxmem
      rw [hpanti x]
      by_cases hx : x ∈ {y : Fin n → ℝ | f y < g y}
      · rw [Set.indicator_of_mem (s := {y : Fin n → ℝ | g y < f y}) (hxmem.2 hx),
          Set.indicator_of_mem hx]
        ring
      · rw [Set.indicator_of_notMem (s := {y : Fin n → ℝ | g y < f y})
          (fun hc => hx (hxmem.1 hc)),
          Set.indicator_of_notMem hx]
        ring
    have h1 :
        (∫ x, {y : Fin n → ℝ | g y < f y}.indicator (fun _ => (1 : ℝ)) (-x) * p (-x)
            ∂(gaussianPi n))
          = ∫ x, {y : Fin n → ℝ | g y < f y}.indicator (fun _ => (1 : ℝ)) x * p x
              ∂(gaussianPi n) :=
      integral_neg_comp (n := n)
        (fun x => {y : Fin n → ℝ | g y < f y}.indicator (fun _ => (1 : ℝ)) x * p x)
        hIA.aestronglyMeasurable
    rw [integral_congr_ae hpt, integral_neg] at h1
    linarith
  have hpt : ∀ᵐ x ∂gaussianPi n,
      (f x - g x) * p x
        = 2 * ({y : Fin n → ℝ | g y < f y}.indicator (fun _ => (1 : ℝ)) x * p x)
          - 2 * ({y : Fin n → ℝ | f y < g y}.indicator (fun _ => (1 : ℝ)) x * p x) := by
    filter_upwards [hfbool, hgbool] with x hfx hgx
    rw [sub_eq_two_indicator_sub (n := n) f g x hfx hgx]
    ring
  rw [integral_congr_ae hpt,
    integral_sub (hIA.const_mul 2) (hIB.const_mul 2), integral_const_mul, integral_const_mul,
    hswap]
  ring

/-- **Lemma 4.2 (low-degree consistency), Gaussian version.**

For almost-everywhere anti-symmetric and Boolean `f, g` that disagree with probability
`δ ∈ (0, 1)`, and `1 ≤ d ≤ 2 ln(2/δ)`,

`‖f^{≤d} − g^{≤d}‖₂ ≤ 2 (2e ln(2/δ)/d)^{d/2} δ`.

The proof is the paper's: take `p = P_{≤d}(f−g)/‖P_{≤d}(f−g)‖` (Section A, with the
polynomial representative `mvEval (lowDegreeTruncMv d (f−g))`, so that anti-symmetry is a
pointwise statement); `p` is anti-symmetric (Section B); `A = {f > g}` has measure `δ/2` and
`⟨f−g, p⟩ = 4 E[1_A p]`; then apply Section C with `α = δ/2`.

`Measurable f`, `Measurable g` are assumed in addition to `MemLp`: the set `A = {f > g}` must be
measurable to apply the level-`d` inequality, and `MemLp` only gives an a.e.-measurable
representative.  The half-space encodings of `UniqueGames.EldanMoshkovitz.Basic` are
measurable. -/
theorem lowDegreeConsistency (d : ℕ) (hd : 0 < d)
    (f g : (Fin n → ℝ) → ℝ)
    (hfmeas : Measurable f) (hgmeas : Measurable g)
    (hf : MemLp f 2 (gaussianPi n)) (hg : MemLp g 2 (gaussianPi n))
    (hfbool : ∀ᵐ x ∂gaussianPi n, f x = 1 ∨ f x = -1)
    (hgbool : ∀ᵐ x ∂gaussianPi n, g x = 1 ∨ g x = -1)
    (hfanti : ∀ᵐ x ∂gaussianPi n, f (-x) = - f x)
    (hganti : ∀ᵐ x ∂gaussianPi n, g (-x) = - g x)
    (δ : ℝ) (hδ : (gaussianPi n).real {x | f x ≠ g x} = δ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hdδ : (d : ℝ) ≤ 2 * Real.log (2 / δ)) :
    ‖lowDegreeProjL2 (n := n) d (hf.toLp f) - lowDegreeProjL2 (n := n) d (hg.toLp g)‖
      ≤ 2 * (2 * Real.exp 1 / d * Real.log (2 / δ)) ^ ((d : ℝ) / 2) * δ := by
  classical
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ0).2 (by linarith))
  have hCnn : (0 : ℝ) ≤ (2 * Real.exp 1 / d * Real.log (2 / δ)) ^ ((d : ℝ) / 2) := by
    positivity
  -- the difference `h = f − g`
  have hh : MemLp (fun x => f x - g x) 2 (gaussianPi n) := hf.sub hg
  have hanti : ∀ᵐ x ∂gaussianPi n,
      (fun x => f x - g x) (-x) = - (fun x => f x - g x) x := by
    filter_upwards [hfanti, hganti] with x hfx hgx
    simp only [hfx, hgx]
    ring
  have hPh : lowDegreeProjL2 (n := n) d (hh.toLp (fun x => f x - g x))
      = lowDegreeProjL2 (n := n) d (hf.toLp f) - lowDegreeProjL2 (n := n) d (hg.toLp g) := by
    rw [← map_sub]
    congr 1
  rw [← hPh]
  by_cases hP0 : lowDegreeProjL2 (n := n) d (hh.toLp (fun x => f x - g x)) = 0
  · rw [hP0, norm_zero]
    have : (0 : ℝ) ≤ 2 * (2 * Real.exp 1 / d * Real.log (2 / δ)) ^ ((d : ℝ) / 2) * δ := by
      have h2 : (0 : ℝ) ≤ 2 * (2 * Real.exp 1 / d * Real.log (2 / δ)) ^ ((d : ℝ) / 2) :=
        mul_nonneg (by norm_num) hCnn
      exact mul_nonneg h2 hδ0.le
    exact this
  · -- the polynomial representative of `(f−g)^{≤d}`
    have hq : MemLp (mvEval (lowDegreeTruncMv (n := n) d (fun x => f x - g x))) 2
        (gaussianPi n) := memLp_mvEval _
    have hqL2 : hq.toLp (mvEval (lowDegreeTruncMv (n := n) d (fun x => f x - g x)))
        = lowDegreeProjL2 (n := n) d (hh.toLp (fun x => f x - g x)) :=
      mvL2_lowDegreeTruncMv (n := n) d (fun x => f x - g x) hh
    set N : ℝ := ‖lowDegreeProjL2 (n := n) d (hh.toLp (fun x => f x - g x))‖ with hN_def
    have hN0 : 0 < N := norm_pos_iff.2 hP0
    -- the normalized maximizer, as a function
    have hp : MemLp (fun x => N⁻¹ * mvEval (lowDegreeTruncMv (n := n) d (fun x => f x - g x)) x)
        2 (gaussianPi n) := hq.const_mul N⁻¹
    have hpL2 : hp.toLp (fun x => N⁻¹ *
          mvEval (lowDegreeTruncMv (n := n) d (fun x => f x - g x)) x)
        = N⁻¹ • lowDegreeProjL2 (n := n) d (hh.toLp (fun x => f x - g x)) := by
      rw [← hqL2, ← MemLp.toLp_const_smul (𝕜 := ℝ) N⁻¹ hq]
      exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (fun x => rfl))
    have hpnorm : ‖hp.toLp (fun x => N⁻¹ *
        mvEval (lowDegreeTruncMv (n := n) d (fun x => f x - g x)) x)‖ = 1 := by
      rw [hpL2, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hN0), ← hN_def,
        inv_mul_cancel₀ hN0.ne']
    have hpdeg : hp.toLp (fun x => N⁻¹ *
        mvEval (lowDegreeTruncMv (n := n) d (fun x => f x - g x)) x) ∈ lowDegreeSpan n d := by
      rw [hpL2, ← hqL2]
      exact Submodule.smul_mem _ _
        (mvL2_mem_lowDegreeSpan (totalDegree_lowDegreeTruncMv (n := n) d _))
    -- anti-symmetry of the maximizer
    have heven : ∀ α : Fin n → ℕ, Even (Gaussian.multiDegree (n := n) α) →
        Gaussian.hermiteCoeff (n := n) (fun x => f x - g x) α = 0 :=
      fun α hα => hermiteCoeff_eq_zero_of_even_of_antisymm (fun x => f x - g x) hh hanti α hα
    have hpanti : ∀ x, (N⁻¹ * mvEval (lowDegreeTruncMv (n := n) d (fun x => f x - g x)) (-x))
        = - (N⁻¹ * mvEval (lowDegreeTruncMv (n := n) d (fun x => f x - g x)) x) := by
      intro x
      rw [mvEval_lowDegreeTruncMv_neg (n := n) d (fun x => f x - g x) heven x]
      ring
    -- duality: the inner product against the maximizer is the norm
    have hdual : (∫ x, (fun x => f x - g x) x *
          (N⁻¹ * mvEval (lowDegreeTruncMv (n := n) d (fun x => f x - g x)) x)
          ∂(gaussianPi n)) = N := by
      rw [Gaussian.Hypercontractivity.integral_mul_eq_inner (fun x => f x - g x) _ hh hp, hpL2]
      exact norm_lowDegreeProjL2_eq_inner (n := n) d (hh.toLp (fun x => f x - g x)) hP0
    -- the four-fold identity
    have hfour : (∫ x, (f x - g x) *
          (N⁻¹ * mvEval (lowDegreeTruncMv (n := n) d (fun x => f x - g x)) x)
          ∂(gaussianPi n))
        = 4 * ∫ x, {y : Fin n → ℝ | g y < f y}.indicator (fun _ => (1 : ℝ)) x *
            (N⁻¹ * mvEval (lowDegreeTruncMv (n := n) d (fun x => f x - g x)) x)
            ∂(gaussianPi n) :=
      integral_sub_mul_eq_four_mul (n := n) f g _ hfmeas hgmeas hfbool hgbool hfanti hganti
        hp hpanti
    -- the level-`d` inequality at `α = δ/2`
    have hmeasA : MeasurableSet {x : Fin n → ℝ | g x < f x} := measurableSet_lt hgmeas hfmeas
    have hαA : (gaussianPi n).real {x : Fin n → ℝ | g x < f x} = δ / 2 :=
      measureReal_posDisagree (n := n) f g hfmeas hgmeas hfanti hganti δ hδ
    have hlogeq : Real.log (1 / (δ / 2)) = Real.log (2 / δ) := by
      congr 1
      field_simp
    have hlevel := gaussian_level_d_inequality (n := n) d hd _ hmeasA (δ / 2) hαA
      (by linarith) (by linarith) (by rw [hlogeq]; exact hdδ) _ hp hpdeg hpnorm
    rw [hlogeq] at hlevel
    have hNI : N = 4 * ∫ x, {y : Fin n → ℝ | g y < f y}.indicator (fun _ => (1 : ℝ)) x *
        (N⁻¹ * mvEval (lowDegreeTruncMv (n := n) d (fun x => f x - g x)) x)
        ∂(gaussianPi n) := hdual.symm.trans hfour
    calc N
        = 4 * ∫ x, {y : Fin n → ℝ | g y < f y}.indicator (fun _ => (1 : ℝ)) x *
            (N⁻¹ * mvEval (lowDegreeTruncMv (n := n) d (fun x => f x - g x)) x)
            ∂(gaussianPi n) := hNI
      _ ≤ 4 * |∫ x, {y : Fin n → ℝ | g y < f y}.indicator (fun _ => (1 : ℝ)) x *
            (N⁻¹ * mvEval (lowDegreeTruncMv (n := n) d (fun x => f x - g x)) x)
            ∂(gaussianPi n)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
      _ ≤ 4 * ((2 * Real.exp 1 / d * Real.log (2 / δ)) ^ ((d : ℝ) / 2) * (δ / 2)) :=
          mul_le_mul_of_nonneg_left hlevel (by norm_num)
      _ = 2 * (2 * Real.exp 1 / d * Real.log (2 / δ)) ^ ((d : ℝ) / 2) * δ := by ring

end

end UniqueGames.EldanMoshkovitz
