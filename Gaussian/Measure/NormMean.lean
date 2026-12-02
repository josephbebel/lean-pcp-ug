import Gaussian.Measure.HigherMoments
import Gaussian.Measure.Moments
import Gaussian.IBP.Basic

/-!
# The mean Euclidean length of a standard Gaussian vector

`E‖z‖₂ ≥ √n − 1/√n` for `z ~ γⁿ`.  This is the fact "the expected length of a random
`d`-dimensional Gaussian is at least `√d − C/√d`" that Khot and O'Donnell (*SDP gaps and
UGC-hardness for Max-Cut-Gain*) quote without proof in the completeness half of their SDP gap for
the Davie–Reeds operator on Gaussian space (§5; formalized in
`UniqueGames.KhotODonnell.Analytic.GaussianCompleteness`).

## Why it is stated with an explicit `∑ i, z i ^ 2`

The `Pi` norm on `Fin n → ℝ` is the sup norm, not the Euclidean one, so `‖z‖` would be the
wrong quantity.  Everything below therefore writes `Real.sqrt (∑ i, z i ^ 2)` out.

## The proof

Elementary, via the second and fourth moments of a one-dimensional Gaussian, with no
concentration inequality and no Gamma-function asymptotics.  Write `s z := ∑ i, z i ^ 2`.

* `integral_sqSum_gaussianPi`: `E[s] = n`, coordinatewise.
* `integral_sqSum_sq_gaussianPi`: `E[s²] = n² + 2n`, from `E[zᵢ⁴] = 3` on the diagonal and
  independence off it.  Equivalently `Var(s) = 2n`.
* `integral_sub_sqrt_sq_le_two`: `E[(√s − √n)²] ≤ 2` for `n > 0`.  The main inequality is
  `|√s − √n| = |s − n| / (√s + √n) ≤ |s − n| / √n`, so the deviation of the length is controlled
  by the deviation of the squared length, which is a sum of independent terms.
* `sqrt_sub_le_integral_sqrtSqSum`: expanding `E[(√s − √n)²] = 2n − 2√n·E[√s]` and rearranging.

The constant comes out as `1`, i.e. `E‖z‖ ≥ √n − 1/√n`; the true expansion is
`√n − 1/(4√n) + O(n^{-3/2})`.
-/

namespace Gaussian
open Real _root_.MeasureTheory ProbabilityTheory

open scoped BigOperators

noncomputable section

/-! ## Expanding `(F - c)²` under a finite measure -/

lemma integrable_sub_const_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {F : α → ℝ} (hF : Integrable F μ) (hF2 : Integrable (fun z => F z ^ 2) μ) (c : ℝ) :
    Integrable (fun z => (F z - c) ^ 2) μ := by
  have hpt : ∀ z, (F z - c) ^ 2 = (F z ^ 2 - (2 * c) * F z) + c ^ 2 := fun z => by ring
  refine Integrable.congr ?_ (Filter.Eventually.of_forall fun z => (hpt z).symm)
  exact (hF2.sub (hF.const_mul _)).add (integrable_const _)

lemma integral_sub_const_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {F : α → ℝ} (hF : Integrable F μ)
    (hF2 : Integrable (fun z => F z ^ 2) μ) (c : ℝ) :
    ∫ z, (F z - c) ^ 2 ∂μ = (∫ z, F z ^ 2 ∂μ) - 2 * c * (∫ z, F z ∂μ) + c ^ 2 := by
  have hpt : ∀ z, (F z - c) ^ 2 = (F z ^ 2 - (2 * c) * F z) + c ^ 2 := fun z => by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add (f := fun z => F z ^ 2 - (2 * c) * F z) (g := fun _ => c ^ 2)
      (hF2.sub (hF.const_mul _)) (integrable_const _),
    integral_sub hF2 (hF.const_mul _), integral_const_mul, integral_const]
  simp

/-! ## Coordinate integrals -/

/-- An integral of a function of one coordinate is a one-dimensional Gaussian integral. -/
lemma integral_coord_gaussianPi {n : ℕ} (i : Fin n) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ z : Fin n → ℝ, F (z i) ∂(_root_.gaussianPi n) = ∫ x, F x ∂(gaussianReal 0 1) := by
  have hmp : MeasurePreserving (Function.eval i) (_root_.gaussianPi n) (gaussianReal 0 1) :=
    MeasureTheory.measurePreserving_eval (μ := fun _ : Fin n => gaussianReal 0 1) i
  rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable hF.aestronglyMeasurable]

lemma integral_coord_sq_gaussianPi {n : ℕ} (i : Fin n) :
    ∫ z : Fin n → ℝ, (z i) ^ 2 ∂(_root_.gaussianPi n) = 1 := by
  rw [integral_coord_gaussianPi i (F := fun x => x ^ 2) (by fun_prop)]
  exact gaussian_moments.2

lemma integral_coord_pow_four_gaussianPi {n : ℕ} (i : Fin n) :
    ∫ z : Fin n → ℝ, (z i) ^ 4 ∂(_root_.gaussianPi n) = 3 := by
  rw [integral_coord_gaussianPi i (F := fun x => x ^ 4) (by fun_prop)]
  exact integral_pow_four_gaussianReal_zero_one

lemma integrable_coord_sq_gaussianPi {n : ℕ} (i : Fin n) :
    Integrable (fun z : Fin n → ℝ => (z i) ^ 2) (_root_.gaussianPi n) := by
  have h := integrable_coord_abs_pow_gaussianPi i 2
  refine h.congr ?_
  filter_upwards with z
  rw [← abs_pow, abs_of_nonneg (by positivity)]

lemma integrable_coord_pow_four_gaussianPi {n : ℕ} (i : Fin n) :
    Integrable (fun z : Fin n → ℝ => (z i) ^ 4) (_root_.gaussianPi n) := by
  have h := integrable_coord_abs_pow_gaussianPi i 4
  refine h.congr ?_
  filter_upwards with z
  rw [← abs_pow, abs_of_nonneg (by positivity)]

/-- The product of two coordinate squares is integrable, by AM–GM against the fourth powers. -/
lemma integrable_coord_sq_mul_gaussianPi {n : ℕ} (i j : Fin n) :
    Integrable (fun z : Fin n → ℝ => (z i) ^ 2 * (z j) ^ 2) (_root_.gaussianPi n) := by
  have hdom : Integrable
      (fun z : Fin n → ℝ => ((z i) ^ 4 + (z j) ^ 4) / 2) (_root_.gaussianPi n) :=
    ((integrable_coord_pow_four_gaussianPi i).add
      (integrable_coord_pow_four_gaussianPi j)).div_const 2
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg ((z i) ^ 2 - (z j) ^ 2)]

/-- For `i ≠ j`, `E[zᵢ² zⱼ²] = 1`: the two coordinates are independent, so the expectation
factors as `E[zᵢ²] E[zⱼ²]`. -/
lemma integral_coord_sq_mul_gaussianPi {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∫ z : Fin n → ℝ, (z i) ^ 2 * (z j) ^ 2 ∂(_root_.gaussianPi n) = 1 := by
  classical
  have hindep : iIndepFun (fun (k : Fin n) (z : Fin n → ℝ) => (z k) ^ 2) (_root_.gaussianPi n) := by
    have hbase : iIndepFun (fun (k : Fin n) (z : Fin n → ℝ) => z k) (_root_.gaussianPi n) :=
      iIndepFun_pi (X := fun _ : Fin n => (id : ℝ → ℝ)) fun _ => aemeasurable_id
    exact hbase.comp (fun _ => fun x : ℝ => x ^ 2) fun _ => by fun_prop
  rw [(hindep.indepFun hij).integral_fun_mul_eq_mul_integral
    ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable
    ((measurable_pi_apply j).pow_const 2).aestronglyMeasurable]
  show (∫ z : Fin n → ℝ, (z i) ^ 2 ∂(_root_.gaussianPi n)) *
    (∫ z : Fin n → ℝ, (z j) ^ 2 ∂(_root_.gaussianPi n)) = 1
  rw [integral_coord_sq_gaussianPi, integral_coord_sq_gaussianPi, mul_one]

/-! ## The squared length and its second moment -/

lemma integrable_sqSum_gaussianPi (n : ℕ) :
    Integrable (fun z : Fin n → ℝ => ∑ i, (z i) ^ 2) (_root_.gaussianPi n) :=
  integrable_finsetSum _ fun i _ => integrable_coord_sq_gaussianPi i

/-- `E‖z‖₂² = n` for `z ~ γⁿ`. -/
theorem integral_sqSum_gaussianPi (n : ℕ) :
    ∫ z : Fin n → ℝ, ∑ i, (z i) ^ 2 ∂(_root_.gaussianPi n) = (n : ℝ) := by
  rw [integral_finsetSum _ fun i _ => integrable_coord_sq_gaussianPi i]
  simp [integral_coord_sq_gaussianPi]

lemma integrable_sqSum_sq_gaussianPi (n : ℕ) :
    Integrable (fun z : Fin n → ℝ => (∑ i, (z i) ^ 2) ^ 2) (_root_.gaussianPi n) := by
  have hexp : ∀ z : Fin n → ℝ,
      (∑ i, (z i) ^ 2) ^ 2 = ∑ i, ∑ j, (z i) ^ 2 * (z j) ^ 2 := by
    intro z
    rw [sq, Finset.sum_mul_sum]
  refine (Integrable.congr ?_ (Filter.Eventually.of_forall fun z => (hexp z).symm))
  exact integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => integrable_coord_sq_mul_gaussianPi i j

/-- `E‖z‖₂⁴ = n² + 2n`; equivalently `Var(‖z‖₂²) = 2n`. -/
theorem integral_sqSum_sq_gaussianPi (n : ℕ) :
    ∫ z : Fin n → ℝ, (∑ i, (z i) ^ 2) ^ 2 ∂(_root_.gaussianPi n) = (n : ℝ) ^ 2 + 2 * n := by
  classical
  have hexp : ∀ z : Fin n → ℝ,
      (∑ i, (z i) ^ 2) ^ 2 = ∑ i, ∑ j, (z i) ^ 2 * (z j) ^ 2 := by
    intro z
    rw [sq, Finset.sum_mul_sum]
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp),
    integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => integrable_coord_sq_mul_gaussianPi i j]
  have hrow : ∀ i : Fin n,
      ∫ z : Fin n → ℝ, ∑ j, (z i) ^ 2 * (z j) ^ 2 ∂(_root_.gaussianPi n) = (n : ℝ) + 2 := by
    intro i
    rw [integral_finsetSum _ fun j _ => integrable_coord_sq_mul_gaussianPi i j]
    have hterm : ∀ j ∈ Finset.univ,
        ∫ z : Fin n → ℝ, (z i) ^ 2 * (z j) ^ 2 ∂(_root_.gaussianPi n)
          = if j = i then (3 : ℝ) else 1 := by
      intro j _
      split_ifs with hji
      · subst hji
        have hsq4 : ∀ z : Fin n → ℝ, (z j) ^ 2 * (z j) ^ 2 = (z j) ^ 4 := fun z => by ring
        rw [integral_congr_ae (Filter.Eventually.of_forall hsq4)]
        exact integral_coord_pow_four_gaussianPi j
      · exact integral_coord_sq_mul_gaussianPi (fun hc => hji hc.symm)
    have hsplit : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        (if j = i then (3 : ℝ) else 1) = 1 + (if j = i then (2 : ℝ) else 0) := by
      intro j _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq' Finset.univ i (fun _ => (2 : ℝ))]
    simp
  rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ## The length itself -/

lemma continuous_sqrtSqSum (n : ℕ) :
    Continuous (fun z : Fin n → ℝ => Real.sqrt (∑ i, (z i) ^ 2)) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)

lemma measurable_sqrtSqSum (n : ℕ) :
    Measurable (fun z : Fin n → ℝ => Real.sqrt (∑ i, (z i) ^ 2)) :=
  (continuous_sqrtSqSum n).measurable

lemma integrable_sqrtSqSum_gaussianPi (n : ℕ) :
    Integrable (fun z : Fin n → ℝ => Real.sqrt (∑ i, (z i) ^ 2)) (_root_.gaussianPi n) := by
  have hdom : Integrable (fun z : Fin n → ℝ => 1 + ∑ i, (z i) ^ 2) (_root_.gaussianPi n) :=
    (integrable_const 1).add (integrable_sqSum_gaussianPi n)
  refine hdom.mono' (measurable_sqrtSqSum n).aestronglyMeasurable ?_
  filter_upwards with z
  have hs : (0 : ℝ) ≤ ∑ i, (z i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases le_or_gt (∑ i, (z i) ^ 2) 1 with h | h
  · have := Real.sqrt_le_one.mpr h
    linarith
  · have h1 : Real.sqrt (∑ i, (z i) ^ 2) ≤ ∑ i, (z i) ^ 2 := by
      nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg (∑ i, (z i) ^ 2),
        Real.one_le_sqrt.mpr (le_of_lt h)]
    linarith

/-- `E[(√s)²] = n` for `s = ∑ᵢ zᵢ²`, since `(√s)² = s`. -/
lemma integral_sq_sqrtSqSum_gaussianPi (n : ℕ) :
    ∫ z : Fin n → ℝ, (Real.sqrt (∑ i, (z i) ^ 2)) ^ 2 ∂(_root_.gaussianPi n) = (n : ℝ) := by
  rw [← integral_sqSum_gaussianPi n]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **The deviation bound.**  For `n > 0`, `E[(‖z‖₂ − √n)²] ≤ 2`.

The main step is the pointwise inequality `|√s − √n| = |s − n|/(√s + √n) ≤ |s − n|/√n`, so the
deviation of the length is controlled by that of the squared length, whose variance is `2n`. -/
theorem integral_sub_sqrt_sq_le_two {n : ℕ} (hn : 0 < n) :
    ∫ z : Fin n → ℝ, (Real.sqrt (∑ i, (z i) ^ 2) - Real.sqrt n) ^ 2 ∂(_root_.gaussianPi n) ≤ 2 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrtn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  have h2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hnR)
  have hsqint : Integrable (fun z : Fin n → ℝ => (Real.sqrt (∑ i, (z i) ^ 2)) ^ 2)
      (_root_.gaussianPi n) := by
    refine (integrable_sqSum_gaussianPi n).congr ?_
    filter_upwards with z
    exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
  have hlhsint : Integrable
      (fun z : Fin n → ℝ => (Real.sqrt (∑ i, (z i) ^ 2) - Real.sqrt n) ^ 2) (_root_.gaussianPi n) :=
    integrable_sub_const_sq (integrable_sqrtSqSum_gaussianPi n) hsqint _
  have hdomint : Integrable
      (fun z : Fin n → ℝ => ((∑ i, (z i) ^ 2) - (n : ℝ)) ^ 2 / (n : ℝ)) (_root_.gaussianPi n) :=
    Integrable.div_const
      (integrable_sub_const_sq (integrable_sqSum_gaussianPi n)
        (integrable_sqSum_sq_gaussianPi n) _) _
  -- `Var(‖z‖₂²) = 2n`
  have hquad : ∫ z : Fin n → ℝ, ((∑ i, (z i) ^ 2) - (n : ℝ)) ^ 2 ∂(_root_.gaussianPi n) = 2 * n := by
    rw [integral_sub_const_sq (integrable_sqSum_gaussianPi n) (integrable_sqSum_sq_gaussianPi n),
      integral_sqSum_sq_gaussianPi, integral_sqSum_gaussianPi]
    ring
  -- Pointwise, `(√s − √n)² ≤ (s − n)²/n`.
  have hpt : ∀ z : Fin n → ℝ, (Real.sqrt (∑ i, (z i) ^ 2) - Real.sqrt n) ^ 2
      ≤ ((∑ i, (z i) ^ 2) - (n : ℝ)) ^ 2 / (n : ℝ) := by
    intro z
    set s : ℝ := ∑ i, (z i) ^ 2 with hsdef
    have hs : (0 : ℝ) ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs
    have hfact : (Real.sqrt s - Real.sqrt n) * (Real.sqrt s + Real.sqrt n) = s - (n : ℝ) := by
      nlinarith [h1, h2]
    rw [le_div_iff₀ hnR]
    have hbsq : Real.sqrt n ^ 2 ≤ (Real.sqrt s + Real.sqrt n) ^ 2 := by
      nlinarith [Real.sqrt_nonneg s, hsqrtn]
    calc (Real.sqrt s - Real.sqrt n) ^ 2 * (n : ℝ)
        = (Real.sqrt s - Real.sqrt n) ^ 2 * Real.sqrt n ^ 2 := by rw [h2]
      _ ≤ (Real.sqrt s - Real.sqrt n) ^ 2 * (Real.sqrt s + Real.sqrt n) ^ 2 :=
          mul_le_mul_of_nonneg_left hbsq (sq_nonneg _)
      _ = (s - (n : ℝ)) ^ 2 := by rw [← mul_pow, hfact]
  refine le_trans (integral_mono hlhsint hdomint hpt) ?_
  rw [integral_div, hquad, mul_div_assoc, div_self (ne_of_gt hnR), mul_one]

/-- **`E‖z‖₂ ≥ √n − 1/√n`.**

Khot–O'Donnell's "the expected length of a random `d`-dimensional Gaussian is at least
`√d − C/√d`", with `C = 1`.  It is used in the completeness half of their SDP gap on Gaussian
space (`UniqueGames.KhotODonnell.Analytic.GaussianCompleteness`).

At `n = 0` both sides are `0` (Lean's `1 / Real.sqrt 0 = 0`), so no positivity hypothesis is
required. -/
theorem sqrt_sub_le_integral_sqrtSqSum (n : ℕ) :
    Real.sqrt n - 1 / Real.sqrt n
      ≤ ∫ z : Fin n → ℝ, Real.sqrt (∑ i, (z i) ^ 2) ∂(_root_.gaussianPi n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrtn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  have h2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hnR)
  have hsqint : Integrable (fun z : Fin n → ℝ => (Real.sqrt (∑ i, (z i) ^ 2)) ^ 2)
      (_root_.gaussianPi n) := by
    refine (integrable_sqSum_gaussianPi n).congr ?_
    filter_upwards with z
    exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
  set m : ℝ := ∫ z : Fin n → ℝ, Real.sqrt (∑ i, (z i) ^ 2) ∂(_root_.gaussianPi n) with hmdef
  have hdev : ∫ z : Fin n → ℝ, (Real.sqrt (∑ i, (z i) ^ 2) - Real.sqrt n) ^ 2 ∂(_root_.gaussianPi n)
      = (n : ℝ) - 2 * Real.sqrt n * m + (n : ℝ) := by
    rw [integral_sub_const_sq (integrable_sqrtSqSum_gaussianPi n) hsqint,
      integral_sq_sqrtSqSum_gaussianPi, h2, ← hmdef]
  have hle := integral_sub_sqrt_sq_le_two (n := n) hn
  rw [hdev] at hle
  -- rearrange `2n - 2√n·m ≤ 2` into `m ≥ √n - 1/√n`
  have hone : Real.sqrt n * (1 / Real.sqrt n) = 1 := by field_simp
  have hkey : Real.sqrt n * (Real.sqrt n - 1 / Real.sqrt n) ≤ Real.sqrt n * m := by
    nlinarith [hle, h2, hone]
  exact le_of_mul_le_mul_left hkey hsqrtn

end
end Gaussian
