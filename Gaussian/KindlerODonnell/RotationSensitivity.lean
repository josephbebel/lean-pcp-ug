import Gaussian.Measure.Basic
import Gaussian.Bivariate.Defs
import Gaussian.Bivariate.Zero
import Gaussian.Bivariate.BoundaryCorrelation

/-!
# Kindler–O'Donnell §2.1: rotation sensitivity

Definitions 2.1–2.2 and Fact 2.3 of G. Kindler, R. O'Donnell, *Gaussian noise sensitivity and
Fourier tails*.

## Main definitions and results

* Definition 2.1 (`ρ`-correlated Gaussians): `corrPairLaw d ρ`, the law of the pair `(X, Y)` on
  `ℝ^d × ℝ^d`, encoded coordinatewise as `Fin d → ℝ × ℝ` with i.i.d. coordinates drawn from
  `bivariateGaussian ρ` (from `Gaussian.Bivariate.Defs`; for `|ρ| ≤ 1`, including the singular
  endpoints `ρ = ±1`, this is the standard `ρ`-correlated pair).
* Definition 2.2 (rotation sensitivity): `rotSens d f ε = Pr[f X ≠ f Y]` for `cos ε`-correlated
  `(X, Y)`; `rotSensSet d A ε` for the `±1`-indicator `pmIndicator A` of a set.
* `vol(A)` = `gaussVol d A`, `Var[f]` = `gaussVar d f`.
* Fact 2.3, items 1–3: `rotSens_zero`, `rotSens_pi_div_two`, `rotSens_pi_of_odd`.

## References

* G. Kindler, R. O'Donnell, *Gaussian noise sensitivity and Fourier tails*, CCC 2012.
-/

open MeasureTheory ProbabilityTheory
open scoped Classical

noncomputable section

namespace Gaussian.KindlerODonnell
section

/-- Definition 2.1: the joint law of `ρ`-correlated `d`-dimensional Gaussians `(X, Y)`,
as a measure on `Fin d → ℝ × ℝ` (coordinate `i` carries the pair `(X_i, Y_i)`). -/
abbrev corrPairLaw (d : ℕ) (ρ : ℝ) : Measure (Fin d → ℝ × ℝ) :=
  Measure.pi (fun _ : Fin d => bivariateGaussian ρ)

/-- First component `X` of a correlated pair. -/
abbrev pairFst {d : ℕ} (xy : Fin d → ℝ × ℝ) : Fin d → ℝ := fun i => (xy i).1

/-- Second component `Y` of a correlated pair. -/
abbrev pairSnd {d : ℕ} (xy : Fin d → ℝ × ℝ) : Fin d → ℝ := fun i => (xy i).2

/-- `f` is Boolean-valued (`±1`-valued). -/
def IsBooleanValued {d : ℕ} (f : (Fin d → ℝ) → ℝ) : Prop := ∀ x, f x = 1 ∨ f x = -1

/-- The `±1`-indicator of a set: `1` on `A`, `-1` off `A` (so `vol A = 𝔼[½ + ½ f]`). -/
def pmIndicator {d : ℕ} (A : Set (Fin d → ℝ)) : (Fin d → ℝ) → ℝ :=
  fun x => if x ∈ A then 1 else -1

/-- Gaussian volume `vol(A) = Pr_{X ∼ N(0,1)^d}[X ∈ A]`. -/
def gaussVol (d : ℕ) (A : Set (Fin d → ℝ)) : ℝ := (_root_.gaussianPi d).real A

/-- Gaussian variance `Var[f] = 𝔼[f²] - 𝔼[f]²`. -/
def gaussVar (d : ℕ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  (∫ x, f x ^ 2 ∂_root_.gaussianPi d) - (∫ x, f x ∂_root_.gaussianPi d) ^ 2

/-- Definition 2.2: rotation sensitivity `RS_f(ε) = Pr[f(X) ≠ f(Y)]`, `(X,Y)` `cos ε`-correlated. -/
def rotSens (d : ℕ) (f : (Fin d → ℝ) → ℝ) (ε : ℝ) : ℝ :=
  (corrPairLaw d (Real.cos ε)).real {xy | f (pairFst xy) ≠ f (pairSnd xy)}

/-- Rotation sensitivity of a set: `RS_A(ε) = RS_{1_A^{±}}(ε)`. -/
def rotSensSet (d : ℕ) (A : Set (Fin d → ℝ)) (ε : ℝ) : ℝ :=
  rotSens d (pmIndicator A) ε

lemma isBooleanValued_pmIndicator {d : ℕ} (A : Set (Fin d → ℝ)) :
    IsBooleanValued (pmIndicator A) := by
  intro x
  by_cases h : x ∈ A <;> simp [pmIndicator, h]

lemma rotSens_nonneg (d : ℕ) (f : (Fin d → ℝ) → ℝ) (ε : ℝ) : 0 ≤ rotSens d f ε :=
  measureReal_nonneg

lemma rotSens_le_one (d : ℕ) (f : (Fin d → ℝ) → ℝ) (ε : ℝ) : rotSens d f ε ≤ 1 :=
  measureReal_le_one

/-- `RS_f` is even in `ε` (it depends on `ε` only through `cos ε`). -/
lemma rotSens_neg (d : ℕ) (f : (Fin d → ℝ) → ℝ) (ε : ℝ) :
    rotSens d f (-ε) = rotSens d f ε := by
  simp [rotSens, Real.cos_neg]

/-! ### The degenerate correlations `ρ = 1` and `ρ = 0` -/

/-- `bivariateGaussian 1` is supported on the diagonal `{Y = X}`. -/
lemma bivariateGaussian_one_diag_compl :
    bivariateGaussian 1 {p : ℝ × ℝ | p.2 = p.1}ᶜ = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 = p.1} :=
    measurableSet_eq_fun measurable_snd measurable_fst
  rw [bivariateGaussian, Measure.map_apply (gaussianCoupling 1).measurable hmeas.compl]
  have : gaussianCoupling 1 ⁻¹' {p : ℝ × ℝ | p.2 = p.1}ᶜ = ∅ := by
    ext z; simp
  rw [this, measure_empty]

/-- Under `corrPairLaw d 1`, `Y = X` almost surely. -/
lemma corrPairLaw_one_ne_null (d : ℕ) :
    corrPairLaw d 1 {xy | pairSnd xy ≠ pairFst xy} = 0 := by
  have hsub : {xy : Fin d → ℝ × ℝ | pairSnd xy ≠ pairFst xy} ⊆
      ⋃ i, Function.eval i ⁻¹' {p : ℝ × ℝ | p.2 = p.1}ᶜ := by
    intro xy hxy
    by_contra hc
    simp only [Set.mem_iUnion, Set.mem_preimage, Function.eval, Set.mem_compl_iff,
      Set.mem_ofPred_eq, not_exists, not_not] at hc
    exact hxy (funext hc)
  refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
  exact Measure.pi_eval_preimage_null _ bivariateGaussian_one_diag_compl

/-- `corrPairLaw d 0` is the law of two independent standard Gaussians `X, Y` on `ℝ^d`. -/
lemma measurePreserving_corrPairLaw_zero (d : ℕ) :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d))
      (corrPairLaw d 0) ((_root_.gaussianPi d).prod (_root_.gaussianPi d)) := by
  have h := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)
    (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
  simpa [corrPairLaw, bivariateGaussian_at_zero] using h

/-- Fact 2.3(1): `RS_f(0) = 0` (1-correlated Gaussians coincide almost surely). -/
theorem rotSens_zero (d : ℕ) (f : (Fin d → ℝ) → ℝ) : rotSens d f 0 = 0 := by
  have hnull : corrPairLaw d (Real.cos 0) {xy | f (pairFst xy) ≠ f (pairSnd xy)} = 0 := by
    rw [Real.cos_zero]
    refine measure_mono_null (fun xy hxy => ?_) (corrPairLaw_one_ne_null d)
    intro h
    exact hxy (by rw [h])
  rw [rotSens, measureReal_def, hnull, ENNReal.toReal_zero]

/-- `pmIndicator A` is measurable for measurable `A`. -/
lemma measurable_pmIndicator {d : ℕ} {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    Measurable (pmIndicator A) :=
  Measurable.ite hA measurable_const measurable_const

/-- `𝔼[1_A^{±}] = 2 vol(A) - 1`. -/
lemma integral_pmIndicator (d : ℕ) {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    ∫ x, pmIndicator A x ∂_root_.gaussianPi d = 2 * gaussVol d A - 1 := by
  have h : pmIndicator A = A.piecewise (fun _ => (1 : ℝ)) (fun _ => -1) := by
    funext x; simp [pmIndicator, Set.piecewise]
  rw [h, integral_piecewise hA (integrableOn_const) (integrableOn_const),
    setIntegral_const, setIntegral_const, probReal_compl_eq_one_sub hA, gaussVol]
  simp only [smul_eq_mul]
  ring

/-- `Var[1_A^{±}] = 4 vol(A)(1 - vol(A))`. -/
lemma gaussVar_pmIndicator (d : ℕ) {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    gaussVar d (pmIndicator A) = 4 * gaussVol d A * (1 - gaussVol d A) := by
  have hsq : (fun x => pmIndicator A x ^ 2) = fun _ => (1 : ℝ) := by
    funext x; by_cases hx : x ∈ A <;> simp [pmIndicator, hx]
  rw [gaussVar, hsq, integral_pmIndicator d hA]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- Fact 2.3(2): `RS_f(π/2) = 2 vol(A)(1 - vol(A)) = ½ Var[f]` for `f = ±1_A`, `A` measurable. -/
theorem rotSens_pi_div_two (d : ℕ) (A : Set (Fin d → ℝ)) (hA : MeasurableSet A) :
    rotSensSet d A (Real.pi / 2) = 2 * gaussVol d A * (1 - gaussVol d A) ∧
      rotSensSet d A (Real.pi / 2) = gaussVar d (pmIndicator A) / 2 := by
  have hRS : rotSensSet d A (Real.pi / 2) = 2 * gaussVol d A * (1 - gaussVol d A) := by
    set S : Set ((Fin d → ℝ) × (Fin d → ℝ)) := A ×ˢ Aᶜ ∪ Aᶜ ×ˢ A with hSdef
    have hS : {xy : Fin d → ℝ × ℝ | pmIndicator A (pairFst xy) ≠ pmIndicator A (pairSnd xy)} =
        MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d) ⁻¹' S := by
      ext xy
      change _ ↔ (pairFst xy, pairSnd xy) ∈ S
      by_cases h1 : pairFst xy ∈ A <;> by_cases h2 : pairSnd xy ∈ A <;>
        simp [hSdef, pmIndicator, h1, h2] <;> norm_num
    have hSm : MeasurableSet S :=
      (hA.prod hA.compl).union (hA.compl.prod hA)
    have hdisj : Disjoint (A ×ˢ Aᶜ) (Aᶜ ×ˢ A) := by
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ ⟨hx, _⟩ ⟨hx', _⟩
      exact hx' hx
    rw [rotSensSet, rotSens, Real.cos_pi_div_two, hS,
      measureReal_def, (measurePreserving_corrPairLaw_zero d).measure_preimage
        hSm.nullMeasurableSet, ← measureReal_def, hSdef,
      measureReal_union hdisj (hA.compl.prod hA)]
    simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    simp only [← measureReal_def, probReal_compl_eq_one_sub hA, gaussVol]
    ring
  refine ⟨hRS, ?_⟩
  rw [hRS, gaussVar_pmIndicator d hA]
  ring

/-- A measurable Boolean-valued `f` is the `±1`-indicator of the measurable set `f⁻¹{1}`. -/
lemma eq_pmIndicator_of_isBooleanValued {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hb : IsBooleanValued f) : f = pmIndicator (f ⁻¹' {1}) := by
  funext x
  rcases hb x with h | h <;> simp [pmIndicator, h]

/-- Fact 2.3(2), function form: for measurable Boolean-valued `f`, `RS_f(π/2) = ½ Var[f]`. -/
theorem rotSens_pi_div_two_fun (d : ℕ) (f : (Fin d → ℝ) → ℝ) (hf : Measurable f)
    (hb : IsBooleanValued f) :
    rotSens d f (Real.pi / 2) = gaussVar d f / 2 := by
  rw [eq_pmIndicator_of_isBooleanValued hb]
  exact (rotSens_pi_div_two d _ (hf (measurableSet_singleton 1))).2

/-- Fact 2.3(3): if `f` is odd (`f(-x) = -f(x)`) and Boolean-valued, `RS_f(π) = 1`.
(Measurability of `f` is not needed: the event contains the full-measure anti-diagonal.) -/
theorem rotSens_pi_of_odd (d : ℕ) (f : (Fin d → ℝ) → ℝ)
    (hb : IsBooleanValued f) (hodd : ∀ x, f (-x) = -f x) :
    rotSens d f Real.pi = 1 := by
  set D : Set (Fin d → ℝ × ℝ) := Set.univ.pi (fun _ : Fin d => Gaussian.antiDiag) with hD
  have hsub : D ⊆ {xy | f (pairFst xy) ≠ f (pairSnd xy)} := by
    intro xy hxy
    have hY : pairSnd xy = -pairFst xy := by
      funext i
      exact hxy i (Set.mem_univ i)
    simp only [Set.mem_ofPred_eq, hY, hodd]
    rcases hb (pairFst xy) with h | h <;> rw [h] <;> norm_num
  have hone : corrPairLaw d (Real.cos Real.pi) {xy | f (pairFst xy) ≠ f (pairSnd xy)} = 1 := by
    rw [Real.cos_pi]
    refine le_antisymm prob_le_one ?_
    calc (1 : ENNReal) = corrPairLaw d (-1) D := (Gaussian.bivariateGaussian_neg_one_pi_antidiag d).symm
      _ ≤ _ := measure_mono hsub
  rw [rotSens, measureReal_def, hone, ENNReal.toReal_one]

end
end Gaussian.KindlerODonnell
