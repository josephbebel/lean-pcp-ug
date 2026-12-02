import Gaussian.KindlerODonnell.Subadditivity
import Gaussian.Measure.NormMean
import Gaussian.Linear.Form
import Gaussian.Isoperimetry.PathB
import Gaussian.Isoperimetry.DistanceCutoff
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Tools for Ledoux's Theorem A.1 (Kindler–O'Donnell, Appendix A)

This file proves, for the appendix of Kindler–O'Donnell, *Gaussian noise sensitivity and Fourier
tails*, the rotation inequality `E|f(X) - f(cos ε X + sin ε Z)| ≤ ε √(2/π) E‖∇f(X)‖` for
Euclidean-Lipschitz `f` (`rotDiff_le_integral_grad`), without differentiation under the integral,
and its consequence for sets (`rotSensSet_le_thickening`):
`RS_A(ε) ≤ γ(A^{+δ} \ A) · (ε √(2/π)/δ + 2)`.

* `rotDiff d f a b = E|f(Z(a)) - f(Z(b))|` along the rotation path `Z(θ) = cos θ X + sin θ Z`;
  it depends only on `b - a` (`rotDiff_eq_rotDiff_sub`), so the triangle inequality gives
  `rotDiff f 0 (N h) ≤ N rotDiff f 0 h` (`rotDiff_mul_le`).
* For Euclidean-Lipschitz `f`, `rotDiff f 0 h / h → E|⟨∇f(X), Z⟩|` as `h → 0⁺` (dominated
  convergence and Rademacher's theorem, `tendsto_rotDiff_div`), and
  `E_Z|⟨v, Z⟩| = √(2/π) ‖v‖₂` (`integral_abs_linearForm`).
* The distance cutoff `distCutoff d δ A = max 0 (1 - dist₂(·, A)/δ)` satisfies
  `|1_A - distCutoff| ≤ 1_{A^{+δ} \ A}` and has gradient norm at most `(1/δ) 1_{A^{+δ} \ A}`
  (`sqrt_sum_fderiv_distCutoff_le`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

noncomputable section

namespace Gaussian.KindlerODonnell
section

/-- The Euclidean open `δ`-thickening of `A ⊆ ℝ^d`, `A^{+δ} = {x : dist₂(x, A) < δ}`. -/
def euclidThickening (d : ℕ) (δ : ℝ) (A : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  WithLp.toLp 2 ⁻¹' Metric.thickening δ (WithLp.toLp 2 '' A : Set (EuclideanSpace ℝ (Fin d)))

/-- The Lipschitz cutoff `x ↦ max 0 (1 - dist₂(x, A)/δ)`. -/
def distCutoff (d : ℕ) (δ : ℝ) (A : Set (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  max 0 (1 - Metric.infDist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))
    (WithLp.toLp 2 '' A) / δ)

/-- `E|f(Z(a)) - f(Z(b))|` for the rotation path `Z(θ) = cos θ X + sin θ Y`, `X, Y` independent. -/
def rotDiff (d : ℕ) (f : (Fin d → ℝ) → ℝ) (a b : ℝ) : ℝ :=
  ∫ ω, |f (rotPoint a ω) - f (rotPoint b ω)| ∂corrPairLaw d 0

lemma measurable_rotPoint {d : ℕ} (θ : ℝ) : Measurable (rotPoint (d := d) θ) := by
  refine measurable_pi_iff.mpr fun i => ?_
  exact ((measurable_fst.comp (measurable_pi_apply i)).const_mul _).add
    ((measurable_snd.comp (measurable_pi_apply i)).const_mul _)

lemma rotPoint_eq_pairFst_rotationPairVec {d : ℕ} (a b : ℝ) (ω : Fin d → ℝ × ℝ) :
    rotPoint a ω = pairFst (rotationPairVec a b ω) := rfl

lemma rotPoint_eq_pairSnd_rotationPairVec {d : ℕ} (a b : ℝ) (ω : Fin d → ℝ × ℝ) :
    rotPoint b ω = pairSnd (rotationPairVec a b ω) := rfl

lemma measurable_pairFst {d : ℕ} : Measurable (pairFst (d := d)) :=
  measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)

lemma measurable_pairSnd {d : ℕ} : Measurable (pairSnd (d := d)) :=
  measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)

/-- `rotDiff f a b = E|f(X) - f(Y)|` for `cos (b - a)`-correlated `(X, Y)`. -/
lemma rotDiff_eq_corr (d : ℕ) {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) (a b : ℝ) :
    rotDiff d f a b =
      ∫ xy, |f (pairFst xy) - f (pairSnd xy)| ∂corrPairLaw d (Real.cos (b - a)) := by
  rw [← map_rotationPairVec_eq_corrPairLaw, integral_map (measurable_rotationPairVec a b).aemeasurable]
  · rfl
  · exact (((hf.comp measurable_pairFst).sub (hf.comp measurable_pairSnd)).abs).aestronglyMeasurable

lemma rotDiff_eq_rotDiff_sub (d : ℕ) {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) (a b : ℝ) :
    rotDiff d f a b = rotDiff d f 0 (b - a) := by
  rw [rotDiff_eq_corr d hf, rotDiff_eq_corr d hf, sub_zero]

lemma integrable_rotDiff_integrand {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (a b : ℝ) :
    Integrable (fun ω => |f (rotPoint a ω) - f (rotPoint b ω)|) (corrPairLaw d 0) := by
  refine Integrable.of_bound (C := 2)
    (((hf.comp (measurable_rotPoint a)).sub (hf.comp (measurable_rotPoint b))).abs
      |>.aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  have h1 := hb (rotPoint a ω)
  have h2 := hb (rotPoint b ω)
  calc |f (rotPoint a ω) - f (rotPoint b ω)| ≤ |f (rotPoint a ω)| + |f (rotPoint b ω)| :=
        abs_sub _ _
    _ ≤ 2 := by linarith

lemma rotDiff_triangle (d : ℕ) {f : (Fin d → ℝ) → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (a b c : ℝ) :
    rotDiff d f a c ≤ rotDiff d f a b + rotDiff d f b c := by
  unfold rotDiff
  rw [← integral_add (integrable_rotDiff_integrand hf hb a b)
    (integrable_rotDiff_integrand hf hb b c)]
  refine integral_mono (integrable_rotDiff_integrand hf hb a c)
    ((integrable_rotDiff_integrand hf hb a b).add (integrable_rotDiff_integrand hf hb b c))
    fun ω => ?_
  exact abs_sub_le _ _ _

/-- Subadditivity of `rotDiff` along the path: `rotDiff f 0 (N h) ≤ N rotDiff f 0 h`. -/
lemma rotDiff_mul_le (d : ℕ) {f : (Fin d → ℝ) → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (h : ℝ) (N : ℕ) :
    rotDiff d f 0 (N * h) ≤ N * rotDiff d f 0 h := by
  induction N with
  | zero => simp [rotDiff]
  | succ n ih =>
    have ht := rotDiff_triangle d hf hb 0 (n * h) ((n + 1 : ℕ) * h)
    rw [rotDiff_eq_rotDiff_sub d hf (n * h)] at ht
    have : ((n + 1 : ℕ) : ℝ) * h - n * h = h := by push_cast; ring
    rw [this] at ht
    push_cast at ht ⊢
    linarith


/-! ### Gaussian linear forms -/

/-- A linear functional in coordinates: `L z = ∑ᵢ L(eᵢ) zᵢ`. -/
lemma clm_apply_eq_sum {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ) (z : Fin d → ℝ) :
    L z = ∑ i, L (Pi.single i 1) * z i := by
  conv_lhs => rw [pi_eq_sum_univ' z]
  simp [map_sum, map_smul, mul_comm]

/-- `E_Z |⟨a, Z⟩| = √(2/π) ‖a‖₂` for a standard Gaussian vector `Z`. -/
lemma integral_abs_linearForm (d : ℕ) (a : Fin d → ℝ) :
    ∫ z, |∑ i, a i * z i| ∂_root_.gaussianPi d =
      Real.sqrt (2 / Real.pi) * Real.sqrt (∑ i, a i ^ 2) := by
  have hmap := gaussianReal_map_linearForm d a
  simp only at hmap
  have hL : Measurable (fun z : Fin d → ℝ => ∑ i, a i * z i) :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _
  have h1 : ∫ z, |∑ i, a i * z i| ∂_root_.gaussianPi d =
      ∫ y, |y| ∂((_root_.gaussianPi d).map fun z => ∑ i, a i * z i) := by
    rw [integral_map hL.aemeasurable continuous_abs.aestronglyMeasurable]
  set s : ℝ := ∑ i, a i ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => sq_nonneg _
  have key : (_root_.gaussianPi d).map (fun z => ∑ i, a i * z i) =
      (gaussianReal 0 1).map (Real.sqrt s * ·) := by
    rw [_root_.gaussianPi, hmap, gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp only [NNReal.coe_mk, mul_one]
    rw [Real.sq_sqrt hs0]
  rw [h1, key, integral_map (measurable_const_mul _).aemeasurable
    continuous_abs.aestronglyMeasurable]
  simp_rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)]
  rw [integral_const_mul, Gaussian.gaussian_first_abs_moment, mul_comm]

/-- `E_Z |L Z| = √(2/π) √(∑ L(e_i)²)`. -/
lemma integral_abs_clm (d : ℕ) (L : (Fin d → ℝ) →L[ℝ] ℝ) :
    ∫ z, |L z| ∂_root_.gaussianPi d =
      Real.sqrt (2 / Real.pi) * Real.sqrt (∑ i, L (Pi.single i 1) ^ 2) := by
  have h : (fun z => |L z|) = fun z => |∑ i, L (Pi.single i 1) * z i| :=
    funext fun z => by rw [clm_apply_eq_sum L z]
  rw [h]
  exact integral_abs_linearForm d _

/-! ### Euclidean length on `Fin d → ℝ` -/

/-- The Euclidean length `√(∑ xᵢ²)` is the norm of `x` in `EuclideanSpace ℝ (Fin d)`. -/
lemma sqrt_sum_sq_eq_norm {d : ℕ} (x : Fin d → ℝ) :
    Real.sqrt (∑ i, x i ^ 2) = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

lemma sqrt_sum_sq_add_smul_le {d : ℕ} (a b : ℝ) (x z : Fin d → ℝ) :
    Real.sqrt (∑ i, (a • x + b • z) i ^ 2) ≤
      |a| * Real.sqrt (∑ i, x i ^ 2) + |b| * Real.sqrt (∑ i, z i ^ 2) := by
  rw [sqrt_sum_sq_eq_norm, sqrt_sum_sq_eq_norm, sqrt_sum_sq_eq_norm]
  rw [WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

lemma sqrt_sum_sq_le_card_mul_norm {d : ℕ} (x : Fin d → ℝ) :
    Real.sqrt (∑ i, x i ^ 2) ≤ Real.sqrt d * ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm x i) 2
    _ = d * ‖x‖ ^ 2 := by simp

/-- A Euclidean-Lipschitz function is Lipschitz for the sup metric. -/
lemma lipschitzWith_of_euclid {d : ℕ} {f : (Fin d → ℝ) → ℝ} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x y, |f x - f y| ≤ K * Real.sqrt (∑ i, (x i - y i) ^ 2)) :
    LipschitzWith (Real.toNNReal (K * Real.sqrt d)) f := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  calc |f x - f y| ≤ K * Real.sqrt (∑ i, (x i - y i) ^ 2) := hK x y
    _ = K * Real.sqrt (∑ i, (x - y) i ^ 2) := rfl
    _ ≤ K * (Real.sqrt d * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (sqrt_sum_sq_le_card_mul_norm _) hK0
    _ = _ := by ring


/-! ### Moving between the packed pair and the product measure -/

lemma rotPoint_zero {d : ℕ} (ω : Fin d → ℝ × ℝ) : rotPoint 0 ω = pairFst ω := by
  funext i; simp [rotPoint]

lemma rotPoint_eq_smul {d : ℕ} (θ : ℝ) (ω : Fin d → ℝ × ℝ) :
    rotPoint θ ω = Real.cos θ • pairFst ω + Real.sin θ • pairSnd ω := by
  funext i; simp [rotPoint]

/-- `rotDiff f 0 h = E|f(X) - f(cos h X + sin h Z)|` over independent standard `X, Z`. -/
lemma rotDiff_zero_eq_prod (d : ℕ) (f : (Fin d → ℝ) → ℝ) (h : ℝ) :
    rotDiff d f 0 h = ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
      |f p.1 - f (Real.cos h • p.1 + Real.sin h • p.2)| ∂(_root_.gaussianPi d).prod (_root_.gaussianPi d) := by
  rw [← (measurePreserving_corrPairLaw_zero d).integral_comp']
  unfold rotDiff
  congr 1
  funext ω
  rw [rotPoint_zero, rotPoint_eq_smul]
  rfl

/-- Each rotation point `Z(θ)` is a standard Gaussian vector. -/
lemma map_rotPoint (d : ℕ) (θ : ℝ) :
    (corrPairLaw d 0).map (rotPoint θ) = _root_.gaussianPi d := by
  have h1 : rotPoint (d := d) θ = pairFst ∘ rotationPairVec θ (θ + Real.pi / 2) := rfl
  rw [h1, ← Measure.map_map measurable_pairFst (measurable_rotationPairVec _ _),
    map_rotationPairVec_eq_corrPairLaw, add_sub_cancel_left, Real.cos_pi_div_two]
  have h2 : pairFst (d := d) =
      Prod.fst ∘ MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d) := rfl
  rw [h2, ← Measure.map_map measurable_fst (MeasurableEquiv.measurable _),
    (measurePreserving_corrPairLaw_zero d).map_eq, Measure.map_fst_prod]
  simp

/-! ### The difference quotient along the rotation path -/

/-- At a point of differentiability, `(f(cos h x + sin h z) - f(x))/h → f'(x) z` as `h → 0`. -/
lemma tendsto_slope_rot {d : ℕ} {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (z : Fin d → ℝ)
    (hx : DifferentiableAt ℝ f x) :
    Tendsto (fun h : ℝ => (f (Real.cos h • x + Real.sin h • z) - f x) / h) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ f x z)) := by
  have hc : HasDerivAt (fun h : ℝ => Real.cos h • x + Real.sin h • z) z 0 := by
    have := ((Real.hasDerivAt_cos 0).smul_const x).add ((Real.hasDerivAt_sin 0).smul_const z)
    convert this using 1
    simp
  have hc0 : (fun h : ℝ => Real.cos h • x + Real.sin h • z) 0 = x := by simp
  have hfx : HasFDerivAt f (fderiv ℝ f x)
      ((fun h : ℝ => Real.cos h • x + Real.sin h • z) 0) := by
    rw [hc0]; exact hx.hasFDerivAt
  have hg := hfx.comp_hasDerivAt (0 : ℝ) hc
  have := hg.tendsto_slope_zero
  refine this.congr fun h => ?_
  simp [div_eq_inv_mul]

/-- Domination of the difference quotient for Euclidean-`K`-Lipschitz `f`: for `h > 0`,
`|f(x) - f(cos h x + sin h z)| / h ≤ K (‖x‖₂ + ‖z‖₂)`. -/
lemma abs_sub_rot_div_le {d : ℕ} {f : (Fin d → ℝ) → ℝ} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x y, |f x - f y| ≤ K * Real.sqrt (∑ i, (x i - y i) ^ 2))
    (x z : Fin d → ℝ) {h : ℝ} (hh : 0 < h) :
    |f x - f (Real.cos h • x + Real.sin h • z)| / h ≤
      K * (Real.sqrt (∑ i, x i ^ 2) + Real.sqrt (∑ i, z i ^ 2)) := by
  rw [div_le_iff₀ hh, abs_sub_comm]
  refine (hK _ _).trans ?_
  have heq : (∑ i, ((Real.cos h • x + Real.sin h • z) i - x i) ^ 2) =
      ∑ i, ((Real.cos h - 1) • x + Real.sin h • z) i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  have hcos : |Real.cos h - 1| ≤ h := by
    have := Real.abs_cos_sub_cos_le h 0
    rwa [Real.cos_zero, sub_zero, abs_of_pos hh] at this
  have hsin : |Real.sin h| ≤ h := by
    have := Real.abs_sin_le_abs (x := h)
    rwa [abs_of_pos hh] at this
  have hx0 := Real.sqrt_nonneg (∑ i, x i ^ 2)
  have hz0 := Real.sqrt_nonneg (∑ i, z i ^ 2)
  calc K * Real.sqrt (∑ i, ((Real.cos h - 1) • x + Real.sin h • z) i ^ 2)
      ≤ K * (|Real.cos h - 1| * Real.sqrt (∑ i, x i ^ 2) +
          |Real.sin h| * Real.sqrt (∑ i, z i ^ 2)) :=
        mul_le_mul_of_nonneg_left (sqrt_sum_sq_add_smul_le _ _ _ _) hK0
    _ ≤ K * (h * Real.sqrt (∑ i, x i ^ 2) + h * Real.sqrt (∑ i, z i ^ 2)) := by
        gcongr
    _ = _ := by ring

lemma continuous_of_euclid {d : ℕ} {f : (Fin d → ℝ) → ℝ} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x y, |f x - f y| ≤ K * Real.sqrt (∑ i, (x i - y i) ^ 2)) : Continuous f :=
  (lipschitzWith_of_euclid hK0 hK).continuous

/-- Rademacher: a Euclidean-Lipschitz `f` is differentiable at `X` almost surely, for the first
coordinate `X` of the product Gaussian. -/
lemma ae_differentiableAt_fst {d : ℕ} {f : (Fin d → ℝ) → ℝ} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x y, |f x - f y| ≤ K * Real.sqrt (∑ i, (x i - y i) ^ 2)) :
    ∀ᵐ p ∂(_root_.gaussianPi d).prod (_root_.gaussianPi d), DifferentiableAt ℝ f p.1 := by
  have hvol : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), DifferentiableAt ℝ f x :=
    (lipschitzWith_of_euclid hK0 hK).ae_differentiableAt
  have hγ : ∀ᵐ x ∂_root_.gaussianPi d, DifferentiableAt ℝ f x :=
    (Gaussian.coordinateGaussian_absolutelyContinuous_volume d).ae_le hvol
  set S := {x | DifferentiableAt ℝ f x}
  have hS : MeasurableSet S := measurableSet_of_differentiableAt ℝ f
  rw [ae_iff] at hγ ⊢
  have : {p : (Fin d → ℝ) × (Fin d → ℝ) | ¬DifferentiableAt ℝ f p.1} =
      {x | ¬DifferentiableAt ℝ f x} ×ˢ Set.univ := by
    ext p; simp
  rw [this, Measure.prod_prod, hγ, zero_mul]

/-- Dominated convergence for the rotation difference quotient: for Euclidean-Lipschitz `f` and
`ε > 0`, `rotDiff f 0 h / h → E_{X,Z} |f'(X) Z|` along `h = ε/(N+1)`. -/
lemma tendsto_rotDiff_div {d : ℕ} {f : (Fin d → ℝ) → ℝ} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x y, |f x - f y| ≤ K * Real.sqrt (∑ i, (x i - y i) ^ 2)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => rotDiff d f 0 (ε / (N + 1)) / (ε / (N + 1))) atTop
      (𝓝 (∫ p : (Fin d → ℝ) × (Fin d → ℝ), |fderiv ℝ f p.1 p.2|
        ∂(_root_.gaussianPi d).prod (_root_.gaussianPi d))) := by
  have hfc := continuous_of_euclid hK0 hK
  have hpos : ∀ N : ℕ, 0 < ε / (N + 1) := fun N => by positivity
  have heq : ∀ N : ℕ, rotDiff d f 0 (ε / (N + 1)) / (ε / (N + 1)) =
      ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
        |f p.1 - f (Real.cos (ε / (N + 1)) • p.1 + Real.sin (ε / (N + 1)) • p.2)| /
          (ε / (N + 1)) ∂(_root_.gaussianPi d).prod (_root_.gaussianPi d) := fun N => by
    rw [rotDiff_zero_eq_prod, integral_div]
  simp_rw [heq]
  refine tendsto_integral_of_dominated_convergence
    (fun p => K * (Real.sqrt (∑ i, p.1 i ^ 2) + Real.sqrt (∑ i, p.2 i ^ 2))) ?_ ?_ ?_ ?_
  · intro N
    refine (Continuous.aestronglyMeasurable ?_)
    fun_prop
  · refine Integrable.const_mul ?_ K
    exact ((integrable_sqrtSqSum_gaussianPi d).comp_fst _).add
      ((integrable_sqrtSqSum_gaussianPi d).comp_snd _)
  · intro N
    refine Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact abs_sub_rot_div_le hK0 hK p.1 p.2 (hpos N)
  · filter_upwards [ae_differentiableAt_fst hK0 hK] with p hp
    have hseq : Tendsto (fun N : ℕ => ε / ((N : ℝ) + 1)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun N => (hpos N).ne'⟩
      simpa using tendsto_const_div_atTop_nhds_zero_nat ε |>.comp (tendsto_add_atTop_nat 1)
        |>.congr (fun N => by simp only [Function.comp_apply]; push_cast; ring)
    have := ((tendsto_slope_rot p.2 hp).comp hseq).abs
    refine this.congr fun N => ?_
    simp only [Function.comp_apply]
    rw [abs_div, abs_of_pos (hpos N), abs_sub_comm]

/-- The limit of `tendsto_rotDiff_div` is at most `√(2/π) E[G]` for any integrable pointwise
bound `G` on the Euclidean gradient norm (Fubini and `E|⟨a, Z⟩| = √(2/π)‖a‖`). -/
lemma integral_abs_fderiv_le {d : ℕ} (f : (Fin d → ℝ) → ℝ) (G : (Fin d → ℝ) → ℝ)
    (hGi : Integrable G (_root_.gaussianPi d))
    (hG : ∀ x, Real.sqrt (∑ i, fderiv ℝ f x (Pi.single i 1) ^ 2) ≤ G x) :
    ∫ p : (Fin d → ℝ) × (Fin d → ℝ), |fderiv ℝ f p.1 p.2| ∂(_root_.gaussianPi d).prod (_root_.gaussianPi d) ≤
      Real.sqrt (2 / Real.pi) * ∫ x, G x ∂_root_.gaussianPi d := by
  have hgm : Measurable fun x => Real.sqrt (∑ i, fderiv ℝ f x (Pi.single i 1) ^ 2) :=
    (Finset.measurable_sum _ fun i _ =>
      (measurable_fderiv_apply_const ℝ f (Pi.single i 1)).pow_const 2).sqrt
  have hmeas : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) => |fderiv ℝ f p.1 p.2| := by
    have : (fun p : (Fin d → ℝ) × (Fin d → ℝ) => fderiv ℝ f p.1 p.2) =
        fun p => ∑ i, fderiv ℝ f p.1 (Pi.single i 1) * p.2 i :=
      funext fun p => clm_apply_eq_sum _ _
    have hm2 : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) => fderiv ℝ f p.1 p.2 := by
      rw [this]
      exact Finset.measurable_sum _ fun i _ =>
        ((measurable_fderiv_apply_const ℝ f (Pi.single i 1)).comp measurable_fst).mul
          ((measurable_pi_apply i).comp measurable_snd)
    exact hm2.abs
  have hint : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => |fderiv ℝ f p.1 p.2|)
      ((_root_.gaussianPi d).prod (_root_.gaussianPi d)) := by
    refine (hGi.mul_prod (integrable_sqrtSqSum_gaussianPi d)).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_abs, clm_apply_eq_sum]
    calc |∑ i, fderiv ℝ f p.1 (Pi.single i 1) * p.2 i|
        ≤ ∑ i, |fderiv ℝ f p.1 (Pi.single i 1)| * |p.2 i| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp [abs_mul]
      _ ≤ Real.sqrt (∑ i, |fderiv ℝ f p.1 (Pi.single i 1)| ^ 2) *
          Real.sqrt (∑ i, |p.2 i| ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ G p.1 * Real.sqrt (∑ i, p.2 i ^ 2) := by
          simp only [sq_abs]
          exact mul_le_mul_of_nonneg_right (hG _) (Real.sqrt_nonneg _)
  rw [integral_prod _ hint]
  simp only [integral_abs_clm]
  rw [← integral_const_mul]
  refine integral_mono ?_ (hGi.const_mul _) fun x => ?_
  · refine (Integrable.const_mul ?_ _)
    refine hGi.mono' hgm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hG x
  · exact mul_le_mul_of_nonneg_left (hG x) (Real.sqrt_nonneg _)

/-- **The rotation inequality.** For Euclidean-`K`-Lipschitz `f` with `|f| ≤ 1` and any pointwise
bound `G` on its Euclidean gradient norm, `E|f(X) - f(cos ε X + sin ε Z)| ≤ ε √(2/π) E[G]`. -/
theorem rotDiff_le_integral_grad {d : ℕ} {f : (Fin d → ℝ) → ℝ} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x y, |f x - f y| ≤ K * Real.sqrt (∑ i, (x i - y i) ^ 2))
    (hb : ∀ x, |f x| ≤ 1) (G : (Fin d → ℝ) → ℝ) (hGi : Integrable G (_root_.gaussianPi d))
    (hG : ∀ x, Real.sqrt (∑ i, fderiv ℝ f x (Pi.single i 1) ^ 2) ≤ G x)
    {ε : ℝ} (hε : 0 < ε) :
    rotDiff d f 0 ε ≤ ε * (Real.sqrt (2 / Real.pi) * ∫ x, G x ∂_root_.gaussianPi d) := by
  have hfm := (continuous_of_euclid hK0 hK).measurable
  have hlim := (tendsto_rotDiff_div hK0 hK hε).const_mul ε
  refine le_trans (ge_of_tendsto' hlim fun N => ?_)
    (mul_le_mul_of_nonneg_left (integral_abs_fderiv_le f G hGi hG) hε.le)
  have hN : (0 : ℝ) < N + 1 := by positivity
  have h := rotDiff_mul_le d hfm hb (ε / (N + 1)) (N + 1)
  push_cast at h
  rw [mul_div_cancel₀ _ hN.ne'] at h
  calc rotDiff d f 0 ε ≤ (N + 1) * rotDiff d f 0 (ε / (N + 1)) := h
    _ = ε * (rotDiff d f 0 (ε / (N + 1)) / (ε / (N + 1))) := by
        field_simp

/-! ### Gradient bound at a point of differentiability -/

/-- If `f` is Euclidean-`K`-Lipschitz and differentiable at `x`, its gradient has Euclidean norm
at most `K`. -/
lemma sqrt_sum_fderiv_sq_le {d : ℕ} {f : (Fin d → ℝ) → ℝ} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x y, |f x - f y| ≤ K * Real.sqrt (∑ i, (x i - y i) ^ 2)) {x : Fin d → ℝ}
    (hx : DifferentiableAt ℝ f x) :
    Real.sqrt (∑ i, fderiv ℝ f x (Pi.single i 1) ^ 2) ≤ K := by
  set L := fderiv ℝ f x
  set v : Fin d → ℝ := fun i => L (Pi.single i 1) with hv
  set S := ∑ i, v i ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hLv : L v = S := by
    rw [clm_apply_eq_sum]; simp [hS, hv, sq]
  -- the line `t ↦ f (x + t v)` is `K √S`-Lipschitz and has derivative `L v` at `0`
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hfx : HasFDerivAt f L ((fun t : ℝ => x + t • v) 0) := by
    simpa using hx.hasFDerivAt
  have hg := hfx.comp_hasDerivAt (0 : ℝ) hline
  have hlip : LipschitzWith (Real.toNNReal (K * Real.sqrt S)) (fun t : ℝ => f (x + t • v)) := by
    refine LipschitzWith.of_dist_le_mul fun t s => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    refine (hK _ _).trans (le_of_eq ?_)
    have : ∑ i, ((x + t • v) i - (x + s • v) i) ^ 2 = (t - s) ^ 2 * S := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    ring
  have hd := norm_deriv_le_of_lipschitz (x₀ := (0 : ℝ)) hlip
  rw [show (fun t : ℝ => f (x + t • v)) = f ∘ (fun t : ℝ => x + t • v) from rfl, hg.deriv,
    Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity)] at hd
  change |L v| ≤ K * Real.sqrt S at hd
  rw [hLv, abs_of_nonneg hS0] at hd
  change Real.sqrt S ≤ K
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0, Real.sqrt_zero]; exact hK0
  · have hsq := Real.sq_sqrt hS0
    have hsp : 0 < Real.sqrt S := Real.sqrt_pos.2 hpos
    nlinarith

/-! ### The distance cutoff -/

section Cutoff

variable {d : ℕ} {δ : ℝ} {A : Set (Fin d → ℝ)}

lemma dist_toLp_eq {d : ℕ} (x y : Fin d → ℝ) :
    dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y) =
      Real.sqrt (∑ i, (x i - y i) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Real.dist_eq, sq_abs]

lemma abs_distCutoff_sub_le (hδ : 0 < δ) (x y : Fin d → ℝ) :
    |distCutoff d δ A x - distCutoff d δ A y| ≤
      1 / δ * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
  unfold distCutoff
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  have h1 : |Metric.infDist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 '' A) -
      Metric.infDist (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 '' A)| ≤
      Real.sqrt (∑ i, (x i - y i) ^ 2) := by
    rw [← dist_toLp_eq, ← Real.dist_eq]
    simpa using (Metric.lipschitz_infDist_pt (WithLp.toLp 2 '' A :
      Set (EuclideanSpace ℝ (Fin d)))).dist_le_mul (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  have : (1 - Metric.infDist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 '' A) / δ) -
      (1 - Metric.infDist (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 '' A) / δ) =
      -((Metric.infDist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 '' A) -
      Metric.infDist (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 '' A)) / δ) := by
    ring
  rw [this, abs_neg, abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
  calc _ ≤ Real.sqrt (∑ i, (x i - y i) ^ 2) := h1
    _ = _ := by field_simp

lemma distCutoff_nonneg (x : Fin d → ℝ) : 0 ≤ distCutoff d δ A x := le_max_left _ _

lemma distCutoff_le_one (hδ : 0 < δ) (x : Fin d → ℝ) : distCutoff d δ A x ≤ 1 := by
  unfold distCutoff
  refine max_le zero_le_one ?_
  have := div_nonneg (Metric.infDist_nonneg (x := (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)))
    (s := WithLp.toLp 2 '' A)) hδ.le
  linarith

lemma abs_distCutoff_le (hδ : 0 < δ) (x : Fin d → ℝ) : |distCutoff d δ A x| ≤ 1 := by
  rw [abs_of_nonneg (distCutoff_nonneg x)]; exact distCutoff_le_one hδ x

lemma distCutoff_eq_one {x : Fin d → ℝ} (hx : x ∈ A) : distCutoff d δ A x = 1 := by
  unfold distCutoff
  rw [Metric.infDist_zero_of_mem (Set.mem_image_of_mem _ hx)]
  simp

lemma distCutoff_eq_zero (hδ : 0 < δ) (hA : A.Nonempty) {x : Fin d → ℝ}
    (hx : x ∉ euclidThickening d δ A) : distCutoff d δ A x = 0 := by
  unfold distCutoff
  unfold euclidThickening at hx
  rw [Set.mem_preimage, Metric.mem_thickening_iff_infDist_lt (hA.image _), not_lt] at hx
  have : 1 ≤ Metric.infDist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 '' A) / δ :=
    (one_le_div hδ).2 hx
  exact max_eq_left (by linarith)

lemma subset_euclidThickening (hδ : 0 < δ) : A ⊆ euclidThickening d δ A := fun _ hx =>
  Metric.self_subset_thickening hδ _ (Set.mem_image_of_mem _ hx)

lemma measurableSet_euclidThickening : MeasurableSet (euclidThickening d δ A) :=
  (Metric.isOpen_thickening.preimage (PiLp.lipschitzWith_toLp 2 (fun _ : Fin d => ℝ)).continuous
    ).measurableSet

/-- `|1_A - f_δ| ≤ 1_{A^{+δ} \ A}`. -/
lemma abs_indicator_sub_distCutoff_le (hδ : 0 < δ) (hA : A.Nonempty) (x : Fin d → ℝ) :
    |A.indicator 1 x - distCutoff d δ A x| ≤ (euclidThickening d δ A \ A).indicator 1 x := by
  by_cases hxA : x ∈ A
  · simp [hxA, distCutoff_eq_one hxA]
  by_cases hxT : x ∈ euclidThickening d δ A
  · rw [Set.indicator_of_notMem hxA, Set.indicator_of_mem ((Set.mem_sdiff x).2 ⟨hxT, hxA⟩), zero_sub, abs_neg,
      abs_of_nonneg (distCutoff_nonneg x)]
    exact distCutoff_le_one hδ x
  · rw [Set.indicator_of_notMem hxA, distCutoff_eq_zero hδ hA hxT]
    rw [sub_self, abs_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) x

/-- Gradient bound for the cutoff: `‖∇f_δ‖ ≤ (1/δ) 1_{A^{+δ} \ A}` everywhere. -/
lemma sqrt_sum_fderiv_distCutoff_le (hδ : 0 < δ) (hA : A.Nonempty) (x : Fin d → ℝ) :
    Real.sqrt (∑ i, fderiv ℝ (distCutoff d δ A) x (Pi.single i 1) ^ 2) ≤
      1 / δ * (euclidThickening d δ A \ A).indicator 1 x := by
  by_cases hdx : DifferentiableAt ℝ (distCutoff d δ A) x
  swap
  · rw [fderiv_zero_of_not_differentiableAt hdx]
    exact le_trans (le_of_eq (by simp))
      (mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
  by_cases hxA : x ∈ A
  · have hmax : IsLocalMax (distCutoff d δ A) x :=
      Eventually.of_forall fun y => by
        rw [distCutoff_eq_one hxA]; exact distCutoff_le_one hδ y
    rw [hmax.fderiv_eq_zero]
    exact le_trans (le_of_eq (by simp))
      (mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
  by_cases hxT : x ∈ euclidThickening d δ A
  · rw [Set.indicator_of_mem ((Set.mem_sdiff x).2 ⟨hxT, hxA⟩), Pi.one_apply, mul_one]
    exact sqrt_sum_fderiv_sq_le (by positivity) (abs_distCutoff_sub_le hδ) hdx
  · have hmin : IsLocalMin (distCutoff d δ A) x :=
      Eventually.of_forall fun y => by
        rw [distCutoff_eq_zero hδ hA hxT]; exact distCutoff_nonneg y
    rw [hmin.fderiv_eq_zero]
    exact le_trans (le_of_eq (by simp))
      (mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))

end Cutoff

/-! ### Assembly: rotation sensitivity versus the thickening -/

lemma integral_comp_rotPoint (d : ℕ) {g : (Fin d → ℝ) → ℝ} (hg : Measurable g) (θ : ℝ) :
    ∫ ω, g (rotPoint θ ω) ∂corrPairLaw d 0 = ∫ x, g x ∂_root_.gaussianPi d := by
  rw [← map_rotPoint d θ, integral_map (measurable_rotPoint θ).aemeasurable
    hg.aestronglyMeasurable]

lemma integrable_abs_sub_comp {d : ℕ} {g₁ g₂ : (Fin d → ℝ) → ℝ} (h₁ : Measurable g₁)
    (h₂ : Measurable g₂) (hb₁ : ∀ x, |g₁ x| ≤ 1) (hb₂ : ∀ x, |g₂ x| ≤ 1)
    (φ ψ : (Fin d → ℝ × ℝ) → Fin d → ℝ) (hφ : Measurable φ) (hψ : Measurable ψ) :
    Integrable (fun ω => |g₁ (φ ω) - g₂ (ψ ω)|) (corrPairLaw d 0) := by
  refine Integrable.of_bound (C := 2)
    (((h₁.comp hφ).sub (h₂.comp hψ)).abs.aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  have := hb₁ (φ ω)
  have := hb₂ (ψ ω)
  calc |g₁ (φ ω) - g₂ (ψ ω)| ≤ |g₁ (φ ω)| + |g₂ (ψ ω)| := abs_sub _ _
    _ ≤ 2 := by linarith

/-- Replacing `g₁` by `g₂` costs at most `2 E|g₁ - g₂|` (both endpoints are standard Gaussian). -/
lemma rotDiff_le_rotDiff_add (d : ℕ) {g₁ g₂ : (Fin d → ℝ) → ℝ} (h₁ : Measurable g₁)
    (h₂ : Measurable g₂) (hb₁ : ∀ x, |g₁ x| ≤ 1) (hb₂ : ∀ x, |g₂ x| ≤ 1) (ε : ℝ) :
    rotDiff d g₁ 0 ε ≤ rotDiff d g₂ 0 ε + 2 * ∫ x, |g₁ x - g₂ x| ∂_root_.gaussianPi d := by
  have m0 := measurable_rotPoint (d := d) 0
  have mε := measurable_rotPoint (d := d) ε
  have i1 := integrable_abs_sub_comp h₁ h₂ hb₁ hb₂ _ _ m0 m0
  have i2 := integrable_abs_sub_comp h₂ h₂ hb₂ hb₂ _ _ m0 mε
  have i3 := integrable_abs_sub_comp h₂ h₁ hb₂ hb₁ _ _ mε mε
  have hmarg : ∀ θ, ∫ ω, |g₁ (rotPoint θ ω) - g₂ (rotPoint θ ω)| ∂corrPairLaw d 0 =
      ∫ x, |g₁ x - g₂ x| ∂_root_.gaussianPi d := fun θ =>
    integral_comp_rotPoint d (h₁.sub h₂).abs θ
  have hmarg' : ∫ ω, |g₂ (rotPoint ε ω) - g₁ (rotPoint ε ω)| ∂corrPairLaw d 0 =
      ∫ x, |g₁ x - g₂ x| ∂_root_.gaussianPi d := by
    rw [← hmarg ε]; simp_rw [abs_sub_comm]
  unfold rotDiff
  calc ∫ ω, |g₁ (rotPoint 0 ω) - g₁ (rotPoint ε ω)| ∂corrPairLaw d 0
      ≤ ∫ ω, (|g₁ (rotPoint 0 ω) - g₂ (rotPoint 0 ω)| +
          |g₂ (rotPoint 0 ω) - g₂ (rotPoint ε ω)| +
          |g₂ (rotPoint ε ω) - g₁ (rotPoint ε ω)|) ∂corrPairLaw d 0 := by
        refine integral_mono (integrable_abs_sub_comp h₁ h₁ hb₁ hb₁ _ _ m0 mε)
          ((i1.add i2).add i3) fun ω => ?_
        dsimp only
        calc _ ≤ |g₁ (rotPoint 0 ω) - g₂ (rotPoint 0 ω)| +
              |g₂ (rotPoint 0 ω) - g₁ (rotPoint ε ω)| := abs_sub_le _ _ _
          _ ≤ _ := by
              have := abs_sub_le (g₂ (rotPoint 0 ω)) (g₂ (rotPoint ε ω)) (g₁ (rotPoint ε ω))
              linarith
    _ = _ := by
        have e1 := integral_add (i1.add i2) i3
        have e2 := integral_add i1 i2
        simp only [Pi.add_apply] at e1 e2
        rw [e1, e2, hmarg 0, hmarg']
        ring

/-- `RS_A(ε) = E|1_A(X) - 1_A(Y)|`. -/
lemma rotSensSet_eq_rotDiff (d : ℕ) {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) (ε : ℝ) :
    rotSensSet d A ε = rotDiff d (A.indicator 1) 0 ε := by
  have hpm := measurable_pmIndicator hA
  have hc := rotSens_sub_eq_chainDisagree d hpm 0 ε
  rw [sub_zero] at hc
  rw [rotSensSet, hc, chainDisagree, rotDiff]
  set S := {ω : Fin d → ℝ × ℝ | pmIndicator A (rotPoint 0 ω) ≠ pmIndicator A (rotPoint ε ω)}
  have hS : MeasurableSet S :=
    (measurableSet_eq_fun (hpm.comp (measurable_rotPoint _))
      (hpm.comp (measurable_rotPoint _))).compl
  rw [← integral_indicator_one hS]
  congr 1
  funext ω
  by_cases h1 : rotPoint 0 ω ∈ A <;> by_cases h2 : rotPoint ε ω ∈ A <;>
    simp [S, Set.indicator, pmIndicator, h1, h2] <;> norm_num

/-- **Ledoux's inequality before the limit.** For measurable nonempty `A`, `δ > 0`, `ε > 0`:
`RS_A(ε) ≤ γ(A^{+δ} \ A) · (ε √(2/π)/δ + 2)`. -/
theorem rotSensSet_le_thickening (d : ℕ) {A : Set (Fin d → ℝ)} (hA : MeasurableSet A)
    (hne : A.Nonempty) {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    rotSensSet d A ε ≤
      (_root_.gaussianPi d).real (euclidThickening d δ A \ A) * (ε * Real.sqrt (2 / Real.pi) / δ + 2) := by
  set T := euclidThickening d δ A \ A
  have hT : MeasurableSet T := measurableSet_euclidThickening.diff hA
  have hind : Measurable (A.indicator (1 : (Fin d → ℝ) → ℝ)) := measurable_one.indicator hA
  have hindb : ∀ x, |A.indicator (1 : (Fin d → ℝ) → ℝ) x| ≤ 1 := fun x => by
    by_cases hx : x ∈ A <;> simp [hx]
  have hfc : Continuous (distCutoff d δ A) :=
    continuous_of_euclid (by positivity) (abs_distCutoff_sub_le hδ)
  have hGi : Integrable (fun x => 1 / δ * T.indicator 1 x) (_root_.gaussianPi d) :=
    ((integrable_const (1 : ℝ)).indicator hT).const_mul _
  have hstep1 := rotDiff_le_rotDiff_add d hind hfc.measurable hindb (abs_distCutoff_le hδ) ε
  have hstep2 := rotDiff_le_integral_grad (by positivity) (abs_distCutoff_sub_le hδ)
    (abs_distCutoff_le hδ) _ hGi (sqrt_sum_fderiv_distCutoff_le hδ hne) hε
  have hint1 : ∫ x, 1 / δ * T.indicator 1 x ∂_root_.gaussianPi d = 1 / δ * (_root_.gaussianPi d).real T := by
    rw [integral_const_mul, integral_indicator_one hT]
  have hstep3 : ∫ x, |A.indicator 1 x - distCutoff d δ A x| ∂_root_.gaussianPi d ≤
      (_root_.gaussianPi d).real T := by
    rw [← integral_indicator_one hT]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      ((integrable_const (1 : ℝ)).indicator hT)
      (Eventually.of_forall fun x => abs_indicator_sub_distCutoff_le hδ hne x)
  rw [rotSensSet_eq_rotDiff d hA]
  rw [hint1] at hstep2
  have hT0 : 0 ≤ (_root_.gaussianPi d).real T := measureReal_nonneg
  calc rotDiff d (A.indicator 1) 0 ε
      ≤ ε * (Real.sqrt (2 / Real.pi) * (1 / δ * (_root_.gaussianPi d).real T)) +
          2 * (_root_.gaussianPi d).real T := by linarith
    _ = _ := by field_simp

end
end Gaussian.KindlerODonnell
