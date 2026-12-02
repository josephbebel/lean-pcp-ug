import UniqueGames.EldanMoshkovitz.Sphere.Moments
import UniqueGames.EldanMoshkovitz.Slab.CoordinateLimit
import UniqueGames.EldanMoshkovitz.Slab.DoubleLimit
import UniqueGames.EldanMoshkovitz.Slab.DoubleArbitraryLimit
import UniqueGames.EldanMoshkovitz.Radial.InverseEven
import Gaussian.Measure.AbsoluteMoment
import Gaussian.IBP.Basic
import Gaussian.Sphere.Transitivity
import Gaussian.Linear.PiSplitLast
import Mathlib.MeasureTheory.Integral.MeanInequalities
import ForMathlib.Analysis.SpecialFunctions.SqrtBounds

/-!
# Spherical moment and slab estimates for the Taylor remainder

This file proves the estimates on the uniform law `σ` on the sphere used by the Taylor remainder
in §6.2.3 of Eldan–Moshkovitz: even moments of a coordinate and of a direction,
`𝔼_σ |⟨θ, u⟩|^{4j} ≤ √(4 (8j)!) · (2/n)^{2j}` for `n ≥ 16j + 1`; their source-weighted versions
for `f ∈ L²(σ)`, ending in the `O_j(n⁻²)` bound on
`𝔼_{x,y} |f(x)| |f(y)| |⟨x, y⟩|^{2j}` for `j ≥ 2`; integrability of the codimension-two singular
factor `(1 - ⟨θ, u⟩²)^{-1/2}`, alone, against a bounded factor, and in a two-source kernel; and
finite-`ε` bounds on the one-slab and two-slab masses.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators InnerProductSpace Topology
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Filter
open Gaussian.Hermite

noncomputable section

/-- The coordinate even-moment bound `𝔼_σ |θ_i|^{4j} ≤ √(4 (8j)!) · √((2/n)^{4j})` for
`n ≥ 16j + 1`.  A spherical coordinate is written as a Gaussian coordinate times an inverse radial
power, and Cauchy–Schwarz combines the coordinate and inverse-radial moments. -/
lemma sphere_coordinate_even_moment {n j : ℕ} (hn : 16 * j + 1 ≤ n) (i : Fin n) :
    ∫ θ : Fin n → ℝ, |θ i| ^ (4 * j) ∂(sphereLaw n) ≤
      Real.sqrt (4 * ((8 * j).factorial : ℝ)) *
        Real.sqrt ((2 / (n : ℝ)) ^ (4 * j)) := by
  let f : (Fin n → ℝ) → ℝ := fun x => |x i| ^ (4 * j)
  let g : (Fin n → ℝ) → ℝ := fun x =>
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ (-(4 * j : ℝ))
  have hfmeas : Measurable f := by
    dsimp [f]
    fun_prop
  have hgmeas : Measurable g := by
    dsimp [g]
    fun_prop
  have hfmem : MemLp f 2 (_root_.gaussianPi n) := by
    apply (memLp_two_iff_integrable_sq hfmeas.aestronglyMeasurable).2
    have hcoord := Gaussian.integrable_coord_abs_pow_gaussianPi i (8 * j)
    apply (hcoord.congr ?_)
    filter_upwards [] with x
    dsimp [f]
    rw [← pow_mul]
    congr 1
    omega
  have hgmem : MemLp g 2 (_root_.gaussianPi n) := by
    apply (memLp_two_iff_integrable_sq hgmeas.aestronglyMeasurable).2
    have hginv := integrable_inv_natPow_gaussianPi (n := n) (q := 8 * j) (by omega)
    apply (hginv.congr ?_)
    filter_upwards [] with x
    dsimp [g]
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  have hfnonneg : 0 ≤ᵐ[_root_.gaussianPi n] f := by
    filter_upwards [] with x
    dsimp [f]
    exact pow_nonneg (abs_nonneg _) _
  have hgnonneg : 0 ≤ᵐ[_root_.gaussianPi n] g := by
    filter_upwards [] with x
    dsimp [g]
    exact Real.rpow_nonneg (norm_nonneg _) _
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := (2 : ℝ)) (q := (2 : ℝ))
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    hfnonneg hgnonneg (by simpa using hfmem) (by simpa using hgmem)
  have hrealint :
      Integrable (fun z : ℝ => |z| ^ (8 * j)) (gaussianReal 0 1) := by
    have h := Gaussian.integrable_abs_rpow_gaussianReal (m := (8 * j : ℝ)) (by positivity)
    convert h using 1
    funext z
    rw [← Real.rpow_natCast]
    norm_num
  have hcoord_integral :
      (∫ x : Fin n → ℝ, |x i| ^ (8 * j) ∂(_root_.gaussianPi n)) =
        ∫ z : ℝ, |z| ^ (8 * j) ∂(gaussianReal 0 1) := by
    simpa [gaussianPi] using
      (integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1)
        (i := i) (f := fun z : ℝ => |z| ^ (8 * j))
        hrealint.aestronglyMeasurable)
  have hf_sq :
      (∫ x, f x ^ 2 ∂(_root_.gaussianPi n)) ≤
        4 * ((8 * j).factorial : ℝ) := by
    calc
      (∫ x, f x ^ 2 ∂(_root_.gaussianPi n)) =
          ∫ x, |x i| ^ (8 * j) ∂(_root_.gaussianPi n) := by
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp [f]
        rw [← pow_mul]
        congr 1
        omega
      _ = ∫ z, |z| ^ (8 * j) ∂(gaussianReal 0 1) := hcoord_integral
      _ ≤ 4 * ((8 * j).factorial : ℝ) :=
        Gaussian.integral_abs_pow_gaussianReal_le (8 * j)
  have hg_sq :
      (∫ x, g x ^ 2 ∂(_root_.gaussianPi n)) ≤
        (2 / (n : ℝ)) ^ (4 * j) := by
    calc
      (∫ x, g x ^ 2 ∂(_root_.gaussianPi n)) =
          ∫ x,
            ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^
              (-((2 * (4 * j) : ℕ) : ℝ))
            ∂(_root_.gaussianPi n) := by
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp [g]
        rw [← Real.rpow_natCast]
        rw [← Real.rpow_mul (norm_nonneg _)]
        congr 1
        push_cast
        ring
      _ ≤ (2 / (n : ℝ)) ^ (4 * j) :=
        integral_inv_even_gaussianPi_le (n := n) (j := 4 * j) (by omega)
  have hf_sq' :
      (∫ x, f x ^ (2 : ℝ) ∂(_root_.gaussianPi n)) ≤
        4 * ((8 * j).factorial : ℝ) := by
    calc
      (∫ x, f x ^ (2 : ℝ) ∂(_root_.gaussianPi n)) =
          ∫ x, f x ^ (2 : ℕ) ∂(_root_.gaussianPi n) := by
        apply integral_congr_ae
        filter_upwards [] with x
        norm_num [Real.rpow_natCast]
      _ ≤ 4 * ((8 * j).factorial : ℝ) := hf_sq
  have hg_sq' :
      (∫ x, g x ^ (2 : ℝ) ∂(_root_.gaussianPi n)) ≤
        (2 / (n : ℝ)) ^ (4 * j) := by
    calc
      (∫ x, g x ^ (2 : ℝ) ∂(_root_.gaussianPi n)) =
          ∫ x, g x ^ (2 : ℕ) ∂(_root_.gaussianPi n) := by
        apply integral_congr_ae
        filter_upwards [] with x
        norm_num [Real.rpow_natCast]
      _ ≤ (2 / (n : ℝ)) ^ (4 * j) := hg_sq
  have hsource :
      ∀ᵐ x ∂(_root_.gaussianPi n),
        |normalizePi x i| ^ (4 * j) = f x * g x := by
    filter_upwards [ae_ne_zero_gaussianPi (n := n) (by omega)] with x hx
    have hdot : 0 < x ⬝ᵥ x := dotProduct_self_pos hx
    have hr : 0 < ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by
      rw [norm_toLp_eq_sqrt_dotProduct]
      exact Real.sqrt_pos.2 hdot
    have hsqrt : Real.sqrt (x ⬝ᵥ x) =
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ :=
      (norm_toLp_eq_sqrt_dotProduct x).symm
    rw [normalizePi, hsqrt]
    dsimp [f, g]
    simp only [abs_mul, abs_inv, abs_of_pos hr]
    have hprod :
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖⁻¹ * |x i| =
          |x i| / ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by
      field_simp
    rw [hprod, div_pow]
    have hnormpow :
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ (4 * j) =
          ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ (4 * (j : ℝ)) := by
      rw [← Real.rpow_natCast]
      norm_num
    rw [hnormpow, div_eq_mul_inv]
    rw [← Real.rpow_neg (le_of_lt hr)]
  have htheta_meas :
      Measurable (fun θ : Fin n → ℝ => |θ i| ^ (4 * j)) := by
    fun_prop
  have hmap := MeasureTheory.integral_map
    (μ := _root_.gaussianPi n)
    (φ := (normalizePi : (Fin n → ℝ) → Fin n → ℝ))
    (f := fun θ : Fin n → ℝ => |θ i| ^ (4 * j))
    measurable_normalizePi.aemeasurable htheta_meas.aestronglyMeasurable
  have hmap' :
      (∫ θ : Fin n → ℝ, |θ i| ^ (4 * j) ∂(sphereLaw n)) =
        ∫ x : Fin n → ℝ, |normalizePi x i| ^ (4 * j)
          ∂(_root_.gaussianPi n) := by
    simpa [sphereLaw] using hmap
  calc
    ∫ θ : Fin n → ℝ, |θ i| ^ (4 * j) ∂(sphereLaw n) =
        ∫ x : Fin n → ℝ, |normalizePi x i| ^ (4 * j)
          ∂(_root_.gaussianPi n) := hmap'
    _ = ∫ x, f x * g x ∂(_root_.gaussianPi n) := by
      apply integral_congr_ae
      exact hsource
    _ ≤
        (∫ x, f x ^ (2 : ℝ) ∂(_root_.gaussianPi n)) ^ (1 / (2 : ℝ)) *
          (∫ x, g x ^ (2 : ℝ) ∂(_root_.gaussianPi n)) ^ (1 / (2 : ℝ)) := hholder
    _ ≤
        (4 * ((8 * j).factorial : ℝ)) ^ (1 / (2 : ℝ)) *
          ((2 / (n : ℝ)) ^ (4 * j)) ^ (1 / (2 : ℝ)) := by
      gcongr
    _ = Real.sqrt (4 * ((8 * j).factorial : ℝ)) *
          Real.sqrt ((2 / (n : ℝ)) ^ (4 * j)) := by
      simp only [Real.sqrt_eq_rpow]

/-- The even-moment bound of `sphere_coordinate_even_moment` for the inner product with an
arbitrary unit vector `u`, obtained by rotating `u` to a coordinate axis. -/
lemma sphere_direction_even_moment {n j : ℕ} (hn : 16 * j + 1 ≤ n)
    {u : Fin n → ℝ} (hu : u ⬝ᵥ u = 1) :
    ∫ θ : Fin n → ℝ, |θ ⬝ᵥ u| ^ (4 * j) ∂(sphereLaw n) ≤
      Real.sqrt (4 * ((8 * j).factorial : ℝ)) *
        Real.sqrt ((2 / (n : ℝ)) ^ (4 * j)) := by
  let i : Fin n := ⟨0, by omega⟩
  have he : (Pi.single i (1 : ℝ)) ⬝ᵥ (Pi.single i (1 : ℝ)) = 1 := by
    simp
  have hrot := integral_comp_dotProduct_sphereLaw
    (n := n) (F := fun z : ℝ => |z| ^ (4 * j)) (by fun_prop) hu he
  have hcoord := sphere_coordinate_even_moment hn i
  calc
    ∫ θ : Fin n → ℝ, |θ ⬝ᵥ u| ^ (4 * j) ∂(sphereLaw n) =
        ∫ θ : Fin n → ℝ, |θ ⬝ᵥ Pi.single i (1 : ℝ)| ^ (4 * j)
          ∂(sphereLaw n) := hrot
    _ = ∫ θ : Fin n → ℝ, |θ i| ^ (4 * j) ∂(sphereLaw n) := by
      apply integral_congr_ae
      filter_upwards [] with θ
      rw [dotProduct_single_one]
    _ ≤ Real.sqrt (4 * ((8 * j).factorial : ℝ)) *
          Real.sqrt ((2 / (n : ℝ)) ^ (4 * j)) := hcoord

/-- The source-weighted direction moment: for `f ∈ L²(σ)` and a unit vector `u`,
`𝔼_σ |f(θ)| |⟨θ, u⟩|^{2j} ≤ (𝔼|f|²)^{1/2} · (√(4 (8j)!) · √((2/n)^{4j}))^{1/2}`, by
Cauchy–Schwarz and the direction moment. -/
lemma sphere_weighted_direction_even_moment {n j : ℕ} (hn : 16 * j + 1 ≤ n)
    {u : Fin n → ℝ} (hu : u ⬝ᵥ u = 1)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (sphereLaw n)) :
    ∫ θ : Fin n → ℝ, |f θ| * |θ ⬝ᵥ u| ^ (2 * j) ∂(sphereLaw n) ≤
      (∫ θ : Fin n → ℝ, |f θ| ^ (2 : ℝ) ∂(sphereLaw n)) ^ (1 / (2 : ℝ)) *
        (Real.sqrt (4 * ((8 * j).factorial : ℝ)) *
          Real.sqrt ((2 / (n : ℝ)) ^ (4 * j))) ^ (1 / (2 : ℝ)) := by
  let g : (Fin n → ℝ) → ℝ := fun θ => |θ ⬝ᵥ u| ^ (2 * j)
  have hgf : Measurable g := by
    dsimp [g]
    fun_prop
  have hbound : ∀ᵐ θ ∂(sphereLaw n), ‖g θ‖ ≤ (1 : ℝ) := by
    filter_upwards [ae_dotProduct_self_sphereLaw (n := n) (by omega)] with θ hθ
    have hsq := Gaussian.sq_dotProduct_le_one_of_unit hθ hu
    have habs : |θ ⬝ᵥ u| ≤ 1 := by
      by_cases hpos : 0 ≤ θ ⬝ᵥ u
      · rw [abs_of_nonneg hpos]
        nlinarith [hsq]
      · rw [abs_of_nonpos (le_of_not_ge hpos)]
        nlinarith [hsq]
    have hp : 0 ≤ |θ ⬝ᵥ u| ^ (2 * j) := pow_nonneg (abs_nonneg _) _
    calc
      ‖g θ‖ = |θ ⬝ᵥ u| ^ (2 * j) := by
        dsimp [g]
        rw [abs_of_nonneg hp]
      _ ≤ 1 := pow_le_one₀ (abs_nonneg _) habs
  have hg : MemLp g 2 (sphereLaw n) :=
    MemLp.of_bound hgf.aestronglyMeasurable 1 hbound
  have hfabs : MemLp (fun θ : Fin n → ℝ => |f θ|) 2 (sphereLaw n) := by
    convert hf.abs using 1
    ext θ
    rfl
  have hnonnegf : 0 ≤ᵐ[ sphereLaw n] (fun θ : Fin n → ℝ => |f θ|) := by
    filter_upwards [] with θ
    exact abs_nonneg _
  have hnonnegg : 0 ≤ᵐ[ sphereLaw n] g := by
    filter_upwards [] with θ
    dsimp [g]
    positivity
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := (2 : ℝ)) (q := (2 : ℝ))
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    hnonnegf hnonnegg (by simpa using hfabs) (by simpa using hg)
  have hmoment := sphere_direction_even_moment hn hu
  have hg_sq :
      (∫ θ, g θ ^ (2 : ℝ) ∂(sphereLaw n)) ≤
        Real.sqrt (4 * ((8 * j).factorial : ℝ)) *
          Real.sqrt ((2 / (n : ℝ)) ^ (4 * j)) := by
    calc
      (∫ θ, g θ ^ (2 : ℝ) ∂(sphereLaw n)) =
          ∫ θ, |θ ⬝ᵥ u| ^ (4 * j) ∂(sphereLaw n) := by
        apply integral_congr_ae
        filter_upwards [] with θ
        dsimp [g]
        norm_num [Real.rpow_natCast]
        rw [← pow_mul]
        congr 1
        omega
      _ ≤ _ := hmoment
  calc
    ∫ θ : Fin n → ℝ, |f θ| * |θ ⬝ᵥ u| ^ (2 * j) ∂(sphereLaw n) =
        ∫ θ, |f θ| * g θ ∂(sphereLaw n) := by
      rfl
    _ ≤
        (∫ θ, |f θ| ^ (2 : ℝ) ∂(sphereLaw n)) ^ (1 / (2 : ℝ)) *
          (∫ θ, g θ ^ (2 : ℝ) ∂(sphereLaw n)) ^ (1 / (2 : ℝ)) := hholder
    _ ≤
        (∫ θ, |f θ| ^ (2 : ℝ) ∂(sphereLaw n)) ^ (1 / (2 : ℝ)) *
          (Real.sqrt (4 * ((8 * j).factorial : ℝ)) *
            Real.sqrt ((2 / (n : ℝ)) ^ (4 * j))) ^ (1 / (2 : ℝ)) := by
      gcongr

/-- The two-source angular moment `𝔼_{x,y} |f(x)| |f(y)| |⟨x, y⟩|^{2j}` is at most `𝔼|f|²` times
`(√(4 (8j)!) · √((2/n)^{4j}))^{1/2}`.  The inner integral uses the weighted direction moment with
`x` as the unit direction; the outer step is `L¹ ≤ L²`. -/
lemma sphere_double_weighted_direction_even_moment {n j : ℕ} (hn : 16 * j + 1 ≤ n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (sphereLaw n)) :
    ∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ,
        |f x| * |f y| * |x ⬝ᵥ y| ^ (2 * j) ∂(sphereLaw n) ∂(sphereLaw n) ≤
      (∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂(sphereLaw n)) *
        (Real.sqrt (4 * ((8 * j).factorial : ℝ)) *
          Real.sqrt ((2 / (n : ℝ)) ^ (4 * j))) ^ (1 / (2 : ℝ)) := by
  let μ := sphereLaw n
  let M : ℝ :=
    Real.sqrt (4 * ((8 * j).factorial : ℝ)) *
      Real.sqrt ((2 / (n : ℝ)) ^ (4 * j))
  let S : ℝ := (∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
  have hf1 : Integrable |f| μ :=
    hf.abs.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hunit : ∀ᵐ x ∂μ, x ⬝ᵥ x = 1 := by
    simpa [μ] using (ae_dotProduct_self_sphereLaw (n := n) (by omega))
  have hweight_int : ∀ (u : Fin n → ℝ), u ⬝ᵥ u = 1 →
      Integrable (fun y : Fin n → ℝ => |f y| * |y ⬝ᵥ u| ^ (2 * j)) μ := by
    intro u hu
    let w : (Fin n → ℝ) → ℝ := fun y => |y ⬝ᵥ u| ^ (2 * j)
    have hw : Measurable w := by
      dsimp [w]
      fun_prop
    have hwbound : ∀ᵐ y ∂μ, ‖w y‖ ≤ (1 : ℝ) := by
      filter_upwards [hunit] with y hy
      have hsq := Gaussian.sq_dotProduct_le_one_of_unit hy hu
      have habs : |y ⬝ᵥ u| ≤ 1 := by
        by_cases hpos : 0 ≤ y ⬝ᵥ u
        · rw [abs_of_nonneg hpos]
          nlinarith [hsq]
        · rw [abs_of_nonpos (le_of_not_ge hpos)]
          nlinarith [hsq]
      have hp : 0 ≤ |y ⬝ᵥ u| ^ (2 * j) := pow_nonneg (abs_nonneg _) _
      calc
        ‖w y‖ = |y ⬝ᵥ u| ^ (2 * j) := by
          dsimp [w]
          rw [abs_of_nonneg hp]
        _ ≤ 1 := pow_le_one₀ (abs_nonneg _) habs
    have hprodmeas : AEStronglyMeasurable (fun y => |f y| * w y) μ := by
      exact hf1.aestronglyMeasurable.mul hw.aestronglyMeasurable
    have hprod : ∀ᵐ y ∂μ, ‖|f y| * w y‖ ≤ |f y| := by
      filter_upwards [hwbound] with y hy
      calc
        ‖|f y| * w y‖ = |f y| * ‖w y‖ := by
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
        _ ≤ |f y| * 1 := by gcongr
        _ = |f y| := by ring
    exact hf1.mono' hprodmeas hprod
  have hbase : Integrable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => |f z.1| * |f z.2|)
      (μ.prod μ) :=
    hf1.mul_prod hf1
  let w : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ :=
    fun z => |z.2 ⬝ᵥ z.1| ^ (2 * j)
  have hw : Measurable w := by
    dsimp [w]
    fun_prop
  have hwbound : ∀ᵐ z ∂(μ.prod μ), ‖w z‖ ≤ (1 : ℝ) := by
    have hset : MeasurableSet {z : ((Fin n → ℝ) × (Fin n → ℝ)) | ‖w z‖ ≤ (1 : ℝ)} :=
      measurableSet_le hw.norm measurable_const
    apply (Measure.ae_prod_iff_ae_ae hset).2
    filter_upwards [hunit] with x hx
    filter_upwards [hunit] with y hy
    have hsq := Gaussian.sq_dotProduct_le_one_of_unit hy hx
    have habs : |y ⬝ᵥ x| ≤ 1 := by
      by_cases hpos : 0 ≤ y ⬝ᵥ x
      · rw [abs_of_nonneg hpos]
        nlinarith [hsq]
      · rw [abs_of_nonpos (le_of_not_ge hpos)]
        nlinarith [hsq]
    have hp : 0 ≤ |y ⬝ᵥ x| ^ (2 * j) := pow_nonneg (abs_nonneg _) _
    dsimp [w]
    rw [abs_of_nonneg hp]
    exact pow_le_one₀ (abs_nonneg _) habs
  let F : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun z =>
    |f z.1| * |f z.2| * w z
  have hFmeas : AEStronglyMeasurable F (μ.prod μ) := by
    dsimp [F]
    exact hbase.aestronglyMeasurable.mul hw.aestronglyMeasurable
  have hFbound : ∀ᵐ z ∂(μ.prod μ), ‖F z‖ ≤ |f z.1| * |f z.2| := by
    filter_upwards [hwbound] with z hz
    calc
      ‖F z‖ = ‖(|f z.1| * |f z.2|) * w z‖ := by rfl
      _ = (|f z.1| * |f z.2|) * ‖w z‖ := by
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      _ ≤ (|f z.1| * |f z.2|) * 1 := by gcongr
      _ = |f z.1| * |f z.2| := by ring
  have hFint : Integrable F (μ.prod μ) :=
    hbase.mono' hFmeas hFbound
  have hinner : ∀ᵐ x ∂μ,
      (∫ y, |f x| * |f y| * |y ⬝ᵥ x| ^ (2 * j) ∂μ) ≤
        |f x| * S * M ^ (1 / (2 : ℝ)) := by
    filter_upwards [hunit] with x hx
    have hweighted := sphere_weighted_direction_even_moment
      (n := n) (j := j) hn hx f hf
    have hscale := mul_le_mul_of_nonneg_left hweighted (abs_nonneg (f x))
    calc
      (∫ y, |f x| * |f y| * |y ⬝ᵥ x| ^ (2 * j) ∂μ) =
          |f x| * (∫ y, |f y| * |y ⬝ᵥ x| ^ (2 * j) ∂μ) := by
            rw [show (fun y => |f x| * |f y| * |y ⬝ᵥ x| ^ (2 * j)) =
              (fun y => |f x| * (|f y| * |y ⬝ᵥ x| ^ (2 * j))) by
                funext y
                ring, integral_const_mul]
      _ ≤ |f x| * (S * M ^ (1 / (2 : ℝ))) := by
        simpa [S, M, μ] using hscale
      _ = |f x| * S * M ^ (1 / (2 : ℝ)) := by ring
  have hSnonneg : 0 ≤ S := by
    dsimp [S]
    exact Real.rpow_nonneg
      (integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _)) _
  have hM : 0 ≤ M := by
    dsimp [M]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hMnonneg : 0 ≤ M ^ (1 / (2 : ℝ)) :=
    Real.rpow_nonneg hM _
  have hupperint : Integrable
      (fun x : Fin n → ℝ => |f x| * S * M ^ (1 / (2 : ℝ))) μ := by
    simpa [mul_assoc] using hf1.mul_const (S * M ^ (1 / (2 : ℝ)))
  have hinner' : ∀ᵐ x ∂μ,
      (∫ y, F (x, y) ∂μ) ≤ |f x| * S * M ^ (1 / (2 : ℝ)) := by
    filter_upwards [hinner] with x hx
    simpa [F, w] using hx
  have houter := integral_mono_ae
    (hFint.integral_prod_left) hupperint hinner'
  have hL1 : ∫ x, |f x| ∂μ ≤ S := by
    have hfabs : MemLp (fun x : Fin n → ℝ => |f x|) 2 μ := by
      convert hf.abs using 1
      ext x
      rfl
    have hone : MemLp (fun _ : Fin n → ℝ => (1 : ℝ)) 2 μ :=
      memLp_const 1
    have hnonf : 0 ≤ᵐ[μ] (fun x : Fin n → ℝ => |f x|) :=
      Filter.Eventually.of_forall (fun x => abs_nonneg _)
    have hnonone : 0 ≤ᵐ[μ] (fun _ : Fin n → ℝ => (1 : ℝ)) :=
      Filter.Eventually.of_forall (fun _ => by norm_num)
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg
      (p := (2 : ℝ)) (q := (2 : ℝ))
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
      hnonf hnonone (by simpa using hfabs) (by simpa using hone)
    simpa [S, μ, Real.one_rpow] using h
  have hmain :
      ∫ x, ∫ y, F (x, y) ∂μ ∂μ ≤
        S * S * M ^ (1 / (2 : ℝ)) := by
    calc
      _ ≤ ∫ x, |f x| * S * M ^ (1 / (2 : ℝ)) ∂μ := houter
      _ = (∫ x, |f x| ∂μ) * S * M ^ (1 / (2 : ℝ)) := by
        rw [integral_mul_const (M ^ (1 / (2 : ℝ))),
          integral_mul_const S]
      _ ≤ S * S * M ^ (1 / (2 : ℝ)) := by
        calc
          (∫ x, |f x| ∂μ) * S * M ^ (1 / (2 : ℝ)) =
              (∫ x, |f x| ∂μ) * (S * M ^ (1 / (2 : ℝ))) := by ring
          _ ≤ S * (S * M ^ (1 / (2 : ℝ))) :=
            mul_le_mul_of_nonneg_right hL1 (mul_nonneg hSnonneg hMnonneg)
          _ = S * S * M ^ (1 / (2 : ℝ)) := by ring
  have hsq : S * S = ∫ x, |f x| ^ (2 : ℝ) ∂μ := by
    let a : ℝ := ∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂μ
    change a ^ (1 / (2 : ℝ)) * a ^ (1 / (2 : ℝ)) = a
    have ha : 0 ≤ a := by
      dsimp [a]
      exact integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _)
    by_cases ha0 : 0 < a
    · rw [← Real.rpow_add ha0]
      norm_num
    · have ha' : a = 0 := le_antisymm (le_of_not_gt ha0) ha
      rw [ha']
      norm_num
  have hcomm :
      (∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ,
          |f x| * |f y| * |x ⬝ᵥ y| ^ (2 * j) ∂μ ∂μ) =
        ∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ,
          |f x| * |f y| * |y ⬝ᵥ x| ^ (2 * j) ∂μ ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with x
    apply integral_congr_ae
    filter_upwards [] with y
    rw [dotProduct_comm]
  calc
    _ = ∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ,
        |f x| * |f y| * |y ⬝ᵥ x| ^ (2 * j) ∂μ ∂μ := hcomm
    _ = ∫ x, ∫ y, F (x, y) ∂μ ∂μ := by rfl
    _ ≤ S * S * M ^ (1 / (2 : ℝ)) := hmain
    _ = (∫ x, |f x| ^ (2 : ℝ) ∂μ) * M ^ (1 / (2 : ℝ)) := by rw [hsq]
    _ = _ := by simp [M, μ]

/-- The two-source angular moment in `O_j(n⁻²)` form, for `j ≥ 2`:
`𝔼_{x,y} |f(x)| |f(y)| |⟨x, y⟩|^{2j} ≤ 𝔼|f|² · (4 (8j)!)^{1/4} 2^j / n²`. -/
lemma sphere_double_weighted_direction_even_moment_nsq {n j : ℕ}
    (hn : 16 * j + 1 ≤ n) (hj : 2 ≤ j)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (sphereLaw n)) :
    ∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ,
        |f x| * |f y| * |x ⬝ᵥ y| ^ (2 * j) ∂(sphereLaw n) ∂(sphereLaw n) ≤
      (∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂(sphereLaw n)) *
        ((Real.sqrt (4 * ((8 * j).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
          (2 : ℝ) ^ j / (n : ℝ) ^ 2) := by
  have hmoment := sphere_double_weighted_direction_even_moment hn f hf
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have hn0 : 0 < n := by omega
    exact_mod_cast hn0
  have hden : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ j := by
    apply pow_le_pow_right₀
    · exact Gaussian.one_le_cast (by omega)
    · exact hj
  have hdiv : (2 : ℝ) ^ j / (n : ℝ) ^ j ≤
      (2 : ℝ) ^ j / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hpow : (2 / (n : ℝ)) ^ j = (2 : ℝ) ^ j / (n : ℝ) ^ j := by
    rw [div_pow]
  have hMhalf :
      (Real.sqrt (4 * ((8 * j).factorial : ℝ)) *
        Real.sqrt ((2 / (n : ℝ)) ^ (4 * j))) ^ (1 / (2 : ℝ)) =
        (Real.sqrt (4 * ((8 * j).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
          (2 / (n : ℝ)) ^ j := by
    rw [← Real.sqrt_eq_rpow]
    rw [Real.sqrt_mul (Real.sqrt_nonneg _)]
    have ha :
        Real.sqrt (Real.sqrt (4 * ((8 * j).factorial : ℝ))) =
          (Real.sqrt (4 * ((8 * j).factorial : ℝ))) ^ (1 / (2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow]
    have hb :
        Real.sqrt (Real.sqrt ((2 / (n : ℝ)) ^ (4 * j))) =
          (2 / (n : ℝ)) ^ j := by
      rw [show Real.sqrt ((2 / (n : ℝ)) ^ (4 * j)) =
          (2 / (n : ℝ)) ^ (2 * j) by
        have hpow' : 4 * j = (2 * j) * 2 := by omega
        rw [hpow', pow_mul]
        apply Real.sqrt_sq
        positivity]
      have hpow' : 2 * j = j * 2 := by omega
      rw [hpow', pow_mul]
      apply Real.sqrt_sq
      positivity
    rw [ha, hb]
  have hscalar :
      (Real.sqrt (4 * ((8 * j).factorial : ℝ)) *
        Real.sqrt ((2 / (n : ℝ)) ^ (4 * j))) ^ (1 / (2 : ℝ)) ≤
        (Real.sqrt (4 * ((8 * j).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
          (2 : ℝ) ^ j / (n : ℝ) ^ 2 := by
    rw [hMhalf, hpow]
    have hleft : 0 ≤
        (Real.sqrt (4 * ((8 * j).factorial : ℝ))) ^ (1 / (2 : ℝ)) := by
      positivity
    calc
      (Real.sqrt (4 * ((8 * j).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
          ((2 : ℝ) ^ j / (n : ℝ) ^ j) ≤
          (Real.sqrt (4 * ((8 * j).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
            ((2 : ℝ) ^ j / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hdiv hleft
      _ = (Real.sqrt (4 * ((8 * j).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
          (2 : ℝ) ^ j / (n : ℝ) ^ 2 := by ring
  calc
    _ ≤ (∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂(sphereLaw n)) *
        (Real.sqrt (4 * ((8 * j).factorial : ℝ)) *
          Real.sqrt ((2 / (n : ℝ)) ^ (4 * j))) ^ (1 / (2 : ℝ)) := hmoment
    _ ≤ _ := by
      have hF : 0 ≤ ∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂(sphereLaw n) :=
        integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _)
      exact mul_le_mul_of_nonneg_left hscalar hF

/-- `sphere_double_weighted_direction_even_moment_nsq` for lower integrals. -/
lemma lintegral_sphere_double_weighted_direction_even_moment_nsq {n j : ℕ}
    (hn : 16 * j + 1 ≤ n) (hj : 2 ≤ j)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (sphereLaw n)) :
    ∫⁻ x : Fin n → ℝ, ∫⁻ y : Fin n → ℝ,
      ENNReal.ofReal (|f x| * |f y| * |x ⬝ᵥ y| ^ (2 * j))
      ∂(sphereLaw n) ∂(sphereLaw n) ≤
    ENNReal.ofReal
      ((∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂(sphereLaw n)) *
        ((Real.sqrt (4 * ((8 * j).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
          (2 : ℝ) ^ j / (n : ℝ) ^ 2)) := by
  let μ := sphereLaw n
  have hf1 : Integrable |f| μ :=
    hf.abs.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hunit : ∀ᵐ x ∂μ, x ⬝ᵥ x = 1 := by
    simpa [μ] using (ae_dotProduct_self_sphereLaw (n := n) (by omega))
  let w : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ :=
    fun z => |z.1 ⬝ᵥ z.2| ^ (2 * j)
  have hw : Measurable w := by
    dsimp [w]
    fun_prop
  have hwbound : ∀ᵐ z ∂(μ.prod μ), ‖w z‖ ≤ (1 : ℝ) := by
    have hset : MeasurableSet
        {z : ((Fin n → ℝ) × (Fin n → ℝ)) | ‖w z‖ ≤ (1 : ℝ)} :=
      measurableSet_le hw.norm measurable_const
    apply (Measure.ae_prod_iff_ae_ae hset).2
    filter_upwards [hunit] with x hx
    filter_upwards [hunit] with y hy
    have hsq := Gaussian.sq_dotProduct_le_one_of_unit hx hy
    have habs : |x ⬝ᵥ y| ≤ 1 := by
      by_cases hpos : 0 ≤ x ⬝ᵥ y
      · rw [abs_of_nonneg hpos]
        nlinarith [hsq]
      · rw [abs_of_nonpos (le_of_not_ge hpos)]
        nlinarith [hsq]
    have hp : 0 ≤ |x ⬝ᵥ y| ^ (2 * j) := pow_nonneg (abs_nonneg _) _
    dsimp [w]
    rw [abs_of_nonneg hp]
    exact pow_le_one₀ (abs_nonneg _) habs
  have hbase : Integrable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => |f z.1| * |f z.2|)
      (μ.prod μ) :=
    hf1.mul_prod hf1
  let F : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun z =>
    |f z.1| * |f z.2| * w z
  have hFmeas : AEStronglyMeasurable F (μ.prod μ) := by
    dsimp [F]
    exact hbase.aestronglyMeasurable.mul hw.aestronglyMeasurable
  have hFbound : ∀ᵐ z ∂(μ.prod μ), ‖F z‖ ≤ |f z.1| * |f z.2| := by
    filter_upwards [hwbound] with z hz
    calc
      ‖F z‖ = ‖(|f z.1| * |f z.2|) * w z‖ := by rfl
      _ = (|f z.1| * |f z.2|) * ‖w z‖ := by
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      _ ≤ (|f z.1| * |f z.2|) * 1 := by gcongr
      _ = |f z.1| * |f z.2| := by ring
  have hFint : Integrable F (μ.prod μ) :=
    hbase.mono' hFmeas hFbound
  have hFnn : ∀ᵐ z ∂(μ.prod μ), 0 ≤ F z :=
    ae_of_all _ (fun z => by
      dsimp [F, w]
      positivity)
  have hFenn : AEMeasurable
      (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) => ENNReal.ofReal (F z))
      (μ.prod μ) :=
    hFmeas.aemeasurable.ennreal_ofReal
  have hunc : AEMeasurable
      (Function.uncurry (fun x y =>
        ENNReal.ofReal (F (x, y)))) (μ.prod μ) := by
    convert hFenn using 1; rfl
  have hconv := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hFint hFnn
  have hmoment := sphere_double_weighted_direction_even_moment_nsq hn hj f hf
  calc
    ∫⁻ x : Fin n → ℝ, ∫⁻ y : Fin n → ℝ,
        ENNReal.ofReal (|f x| * |f y| * |x ⬝ᵥ y| ^ (2 * j))
        ∂μ ∂μ =
        ∫⁻ z, ENNReal.ofReal (F z) ∂(μ.prod μ) := by
          simpa [F] using (MeasureTheory.lintegral_lintegral hunc)
    _ = ENNReal.ofReal (∫ z, F z ∂(μ.prod μ)) := hconv.symm
    _ = ENNReal.ofReal
        (∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ,
          |f x| * |f y| * |x ⬝ᵥ y| ^ (2 * j) ∂μ ∂μ) := by
      rw [MeasureTheory.integral_prod F hFint]
    _ ≤ ENNReal.ofReal
        ((∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂μ) *
          ((Real.sqrt (4 * ((8 * j).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
            (2 : ℝ) ^ j / (n : ℝ) ^ 2)) := by
      apply ENNReal.ofReal_le_ofReal
      simpa [μ] using hmoment

/-- Majorant for the codimension-two singular factor of the `h₁` kernel after splitting a
Gaussian into a tail `y` and a final coordinate `t`: with `θ = (y, t)/|(y, t)|`,
`(1 - θ_last²)^{-1/2} ≤ 1 + |t| / |y|`. -/
lemma inverse_sqrt_one_sub_last_sq_split_le {m : ℕ} {y : Fin m → ℝ} (t : ℝ) (hy : y ≠ 0) :
    (Real.sqrt (max (1 - (((normalizePi ((Gaussian.splitLast m).symm (y, t)))
      (Fin.last m)) ^ 2)) 0))⁻¹ ≤
      1 + |t| * ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))‖ ^ (-(1 : ℝ)) := by
  have hdot : 0 < y ⬝ᵥ y := dotProduct_self_pos hy
  have htotal : 0 < y ⬝ᵥ y + t ^ 2 := by positivity
  have hsqrt : 0 < Real.sqrt (y ⬝ᵥ y + t ^ 2) := Real.sqrt_pos.2 htotal
  have hysqrt : 0 < Real.sqrt (y ⬝ᵥ y) := Real.sqrt_pos.2 hdot
  have hfrac :
      1 - (t / Real.sqrt (y ⬝ᵥ y + t ^ 2)) ^ 2 =
        (y ⬝ᵥ y) / (y ⬝ᵥ y + t ^ 2) := by
    have hsqrt_sq : (Real.sqrt (y ⬝ᵥ y + t ^ 2)) ^ 2 = y ⬝ᵥ y + t ^ 2 :=
      Real.sq_sqrt htotal.le
    field_simp
    nlinarith
  have hratio_nonneg :
      0 ≤ (y ⬝ᵥ y) / (y ⬝ᵥ y + t ^ 2) := by positivity
  have hsqrt_ratio :
      Real.sqrt ((y ⬝ᵥ y) / (y ⬝ᵥ y + t ^ 2)) =
        Real.sqrt (y ⬝ᵥ y) / Real.sqrt (y ⬝ᵥ y + t ^ 2) := by
    rw [Real.sqrt_div hdot.le]
  have hmain :
      (Real.sqrt ((y ⬝ᵥ y) / (y ⬝ᵥ y + t ^ 2)))⁻¹ =
        Real.sqrt (y ⬝ᵥ y + t ^ 2) / Real.sqrt (y ⬝ᵥ y) := by
    rw [hsqrt_ratio, inv_div]
  have hlast :
      normalizePi ((Gaussian.splitLast m).symm (y, t)) (Fin.last m) =
        t / Real.sqrt (y ⬝ᵥ y + t ^ 2) := by
    let z : Fin (m + 1) → ℝ := (Gaussian.splitLast m).symm (y, t)
    have hzlast : z (Fin.last m) = t := by
      simp [z, Gaussian.splitLast, Slice.HarmonicDecomp.extendLast_last]
    have hzsq : z ⬝ᵥ z = y ⬝ᵥ y + t ^ 2 := by
      dsimp [z]
      simp only [Gaussian.splitLast, dotProduct, Fin.sum_univ_castSucc]
      simp [Slice.HarmonicDecomp.extendLast_castSucc,
        Slice.HarmonicDecomp.extendLast_last]
      ring
    change normalizePi z (Fin.last m) = _
    rw [normalizePi, Pi.smul_apply, hzlast, hzsq]
    ring
  rw [hlast, hfrac, max_eq_left hratio_nonneg, hmain]
  have hsqrt_add :
      Real.sqrt (y ⬝ᵥ y + t ^ 2) ≤ Real.sqrt (y ⬝ᵥ y) + |t| := by
    simpa [Real.sqrt_sq_eq_abs] using
      (ForMathlib.sqrt_add_le (le_of_lt hdot) (sq_nonneg t))
  have hsplit :
      Real.sqrt (y ⬝ᵥ y + t ^ 2) / Real.sqrt (y ⬝ᵥ y) ≤
        (Real.sqrt (y ⬝ᵥ y) + |t|) / Real.sqrt (y ⬝ᵥ y) :=
    div_le_div_of_nonneg_right hsqrt_add (le_of_lt hysqrt)
  have hnorm :
      ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))‖ = Real.sqrt (y ⬝ᵥ y) :=
    norm_toLp_eq_sqrt_dotProduct y
  rw [hnorm, Real.rpow_neg_one]
  calc
    Real.sqrt (y ⬝ᵥ y + t ^ 2) / Real.sqrt (y ⬝ᵥ y) ≤
        (Real.sqrt (y ⬝ᵥ y) + |t|) / Real.sqrt (y ⬝ᵥ y) := hsplit
    _ = 1 + |t| * (Real.sqrt (y ⬝ᵥ y))⁻¹ := by
      field_simp

lemma integrable_sphere_last_coordinate_inv_sqrt_one_sub_sq {m : ℕ} (hm : 2 ≤ m) :
    Integrable
      (fun θ : Fin (m + 1) → ℝ =>
        (Real.sqrt (max (1 - (θ (Fin.last m)) ^ 2) 0))⁻¹)
      (sphereLaw (m + 1)) := by
  let F : (Fin (m + 1) → ℝ) → ℝ :=
    fun θ => (Real.sqrt (max (1 - (θ (Fin.last m)) ^ 2) 0))⁻¹
  have hFmeas : Measurable F := by
    dsimp [F]
    fun_prop
  let μ : Measure ((Fin m → ℝ) × ℝ) :=
    (gaussianPi m).prod (gaussianReal 0 1)
  let φ : ((Fin m → ℝ) × ℝ) → (Fin (m + 1) → ℝ) :=
    (Gaussian.splitLast m).symm
  have hφmeas : Measurable φ := (Gaussian.splitLast m).symm.measurable
  have hφpres : MeasurePreserving φ μ (gaussianPi (m + 1)) := by
    refine ⟨hφmeas, ?_⟩
    simpa [φ, μ] using Gaussian.gaussianPi_map_splitLast_symm m
  have hInv : Integrable
      (fun y : Fin m → ℝ =>
        ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))‖ ^ (-(1 : ℝ)))
      (gaussianPi m) := by
    simpa using
      (integrable_inv_natPow_gaussianPi (n := m) (q := 1) (by omega))
  have hT : Integrable (fun t : ℝ => |t|) (gaussianReal 0 1) := by
    simpa using
      (Gaussian.integrable_abs_rpow_gaussianReal (m := (1 : ℝ)) (by norm_num))
  have hprod0 := hInv.mul_prod hT
  have hprod : Integrable
      (fun p : (Fin m → ℝ) × ℝ =>
        |p.2| * ‖(WithLp.toLp 2 p.1 : EuclideanSpace ℝ (Fin m))‖ ^ (-(1 : ℝ)))
      μ := by
    convert hprod0 using 1
    funext p
    dsimp
    ring
  have hconst : Integrable (fun _ : (Fin m → ℝ) × ℝ => (1 : ℝ)) μ :=
    integrable_const 1
  have hmajor : Integrable
      (fun p : (Fin m → ℝ) × ℝ =>
        1 + |p.2| * ‖(WithLp.toLp 2 p.1 : EuclideanSpace ℝ (Fin m))‖ ^ (-(1 : ℝ)))
      μ := by
    change Integrable
      ((fun _ : (Fin m → ℝ) × ℝ => (1 : ℝ)) +
        (fun p : (Fin m → ℝ) × ℝ =>
          |p.2| * (‖(WithLp.toLp 2 p.1 : EuclideanSpace ℝ (Fin m))‖ ^ (-(1 : ℝ))))) μ
    exact hconst.add hprod
  have hzero : ∀ᵐ p : (Fin m → ℝ) × ℝ ∂μ, p.1 ≠ 0 := by
    have hset : MeasurableSet
        {p : (Fin m → ℝ) × ℝ | p.1 ≠ 0} := by
      measurability
    change ∀ᵐ p : (Fin m → ℝ) × ℝ
      ∂((gaussianPi m).prod (gaussianReal 0 1)), p.1 ≠ 0
    apply (Measure.ae_prod_iff_ae_ae hset).2
    filter_upwards [ae_ne_zero_gaussianPi (n := m) (by omega)] with y hy
    exact Filter.Eventually.of_forall (fun t => hy)
  have hcompmeas : AEStronglyMeasurable
      (fun p : (Fin m → ℝ) × ℝ => F (normalizePi (φ p))) μ := by
    exact (hFmeas.comp (measurable_normalizePi.comp hφmeas)).aestronglyMeasurable
  have hbound : ∀ᵐ p : (Fin m → ℝ) × ℝ ∂μ,
      ‖F (normalizePi (φ p))‖ ≤
        1 + |p.2| * ‖(WithLp.toLp 2 p.1 : EuclideanSpace ℝ (Fin m))‖ ^ (-(1 : ℝ)) := by
    filter_upwards [hzero] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · simpa [F, φ] using
        (inverse_sqrt_one_sub_last_sq_split_le (y := p.1) (t := p.2) hp)
    · exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hcomp : Integrable
      (fun p : (Fin m → ℝ) × ℝ => F (normalizePi (φ p))) μ :=
    hmajor.mono' hcompmeas hbound
  have hcomp' : Integrable
      ((fun z : Fin (m + 1) → ℝ => F (normalizePi z)) ∘ φ) μ := by
    simpa [Function.comp_def] using hcomp
  have hnormint : Integrable
      (fun z : Fin (m + 1) → ℝ => F (normalizePi z))
      (gaussianPi (m + 1)) :=
    (hφpres.integrable_comp_emb
      (Gaussian.splitLast m).symm.measurableEmbedding).mp hcomp'
  rw [sphereLaw]
  exact (integrable_map_measure hFmeas.aestronglyMeasurable
    measurable_normalizePi.aemeasurable).mpr hnormint

/-- For `m ≥ 2` and a unit vector `u`, the singular factor `θ ↦ (1 - ⟨θ, u⟩²)^{-1/2}` is integrable
on the sphere in `ℝ^{m+1}`; the coordinate case gives the general one by rotation invariance. -/
lemma integrable_sphere_inv_sqrt_one_sub_dotProduct_sq {m : ℕ} (hm : 2 ≤ m)
    {u : Fin (m + 1) → ℝ} (hu : u ⬝ᵥ u = 1) :
    Integrable
      (fun θ : Fin (m + 1) → ℝ =>
        (Real.sqrt (max (1 - (θ ⬝ᵥ u) ^ 2) 0))⁻¹)
      (sphereLaw (m + 1)) := by
  let e : Fin (m + 1) → ℝ := Pi.single (Fin.last m) (1 : ℝ)
  have he : e ⬝ᵥ e = 1 := by
    dsimp [e]
    exact dotProduct_self_single_one _
  obtain ⟨Q, hQ, hQu⟩ := exists_rotation_map he hu
  let F : (Fin (m + 1) → ℝ) → ℝ :=
    fun θ => (Real.sqrt (max (1 - (θ ⬝ᵥ u) ^ 2) 0))⁻¹
  let G : (Fin (m + 1) → ℝ) → ℝ :=
    fun θ => (Real.sqrt (max (1 - (θ ⬝ᵥ e) ^ 2) 0))⁻¹
  have hG : Integrable G (sphereLaw (m + 1)) := by
    simpa [G, e] using
      (integrable_sphere_last_coordinate_inv_sqrt_one_sub_sq hm)
  have hpres : MeasurePreserving (fun θ : Fin (m + 1) → ℝ => Q *ᵥ θ)
      (sphereLaw (m + 1)) (sphereLaw (m + 1)) :=
    ⟨measurable_mulVec Q, sphereLaw_map_mulVec hQ⟩
  have hcomp : Integrable (G ∘ (fun θ : Fin (m + 1) → ℝ => Q *ᵥ θ))
      (sphereLaw (m + 1)) :=
    (hpres.integrable_comp hG.aestronglyMeasurable).2 hG
  have hEq : G ∘ (fun θ : Fin (m + 1) → ℝ => Q *ᵥ θ) = F := by
    funext θ
    change
      (Real.sqrt (max (1 - ((Q *ᵥ θ) ⬝ᵥ e) ^ 2) 0))⁻¹ =
        (Real.sqrt (max (1 - (θ ⬝ᵥ u) ^ 2) 0))⁻¹
    rw [← hQu]
    rw [dotProduct_mulVec_mulVec hQ]
  change Integrable F (sphereLaw (m + 1))
  rw [← hEq]
  exact hcomp

/-- An almost everywhere bounded measurable factor times the singular factor
`(1 - ⟨θ, u⟩²)^{-1/2}` is integrable on the sphere.  This is the `L¹` row estimate used when the
canonical `h₁` polynomial is evaluated at fixed source radii. -/
lemma integrable_bounded_mul_sphere_inv_sqrt_one_sub_dotProduct_sq {m : ℕ} (hm : 2 ≤ m)
    {u : Fin (m + 1) → ℝ} (hu : u ⬝ᵥ u = 1)
    {g : (Fin (m + 1) → ℝ) → ℝ} (hg : Measurable g)
    {C : ℝ} (hgbound : ∀ᵐ θ ∂(sphereLaw (m + 1)), ‖g θ‖ ≤ C) :
    Integrable
      (fun θ : Fin (m + 1) → ℝ =>
        g θ * (Real.sqrt (max (1 - (θ ⬝ᵥ u) ^ 2) 0))⁻¹)
      (sphereLaw (m + 1)) := by
  let s : (Fin (m + 1) → ℝ) → ℝ :=
    fun θ => (Real.sqrt (max (1 - (θ ⬝ᵥ u) ^ 2) 0))⁻¹
  have hs : Integrable s (sphereLaw (m + 1)) := by
    simpa [s] using integrable_sphere_inv_sqrt_one_sub_dotProduct_sq hm hu
  have hsm : Measurable s := by
    dsimp [s]
    fun_prop
  have hmeas : AEStronglyMeasurable (fun θ => g θ * s θ)
      (sphereLaw (m + 1)) :=
    (hg.mul hsm).aestronglyMeasurable
  have hmajor : Integrable (fun θ => C * s θ) (sphereLaw (m + 1)) :=
    hs.const_mul C
  apply hmajor.mono' hmeas
  filter_upwards [hgbound] with θ hθ
  have hsnn : 0 ≤ s θ := by
    dsimp [s]
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  calc
    ‖g θ * s θ‖ = ‖g θ‖ * ‖s θ‖ := norm_mul _ _
    _ ≤ C * ‖s θ‖ := mul_le_mul_of_nonneg_right hθ (norm_nonneg _)
    _ = C * s θ := by rw [Real.norm_of_nonneg hsnn]

/-- The two-source Schur kernel `|g(x)| |g(y)| (1 - ⟨x, y⟩²)^{-1/2}` is integrable on the product of
two spheres for `|g|² ∈ L¹(σ)` and `m ≥ 2`.  The singular row factor is controlled by rotation
invariance, and `2ab ≤ a² + b²` keeps both sources in `L²(σ)`. -/
lemma integrable_sphere_double_schur_singular_kernel {m : ℕ} (hm : 2 ≤ m)
    {g : (Fin (m + 1) → ℝ) → ℝ} (hg : Measurable g)
    (hgint : Integrable (fun u : Fin (m + 1) → ℝ => |g u| ^ 2)
      (sphereLaw (m + 1))) :
    Integrable
      (fun z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
        |g z.1| * |g z.2| *
          (Real.sqrt (max (1 - (z.2 ⬝ᵥ z.1) ^ 2) 0))⁻¹)
      ((sphereLaw (m + 1)).prod (sphereLaw (m + 1))) := by
  let μ : Measure (Fin (m + 1) → ℝ) := sphereLaw (m + 1)
  let s : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) → ℝ := fun z =>
    (Real.sqrt (max (1 - (z.2 ⬝ᵥ z.1) ^ 2) 0))⁻¹
  let F1 : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) → ℝ := fun z =>
    |g z.1| ^ 2 * s z
  have hs : Measurable s := by
    dsimp [s]
    fun_prop
  have hF1meas : Measurable F1 := by
    dsimp [F1]
    exact ((hg.abs.pow_const 2).comp measurable_fst).mul hs
  have hunit : ∀ᵐ x ∂μ, x ⬝ᵥ x = 1 := by
    simpa [μ] using
      (ae_dotProduct_self_sphereLaw (n := m + 1) (by omega))
  let e : Fin (m + 1) → ℝ := Pi.single (Fin.last m) (1 : ℝ)
  have he : e ⬝ᵥ e = 1 := by
    dsimp [e]
    exact dotProduct_self_single_one _
  let φ : ℝ → ℝ := fun t =>
    (Real.sqrt (max (1 - t ^ 2) 0))⁻¹
  have hφ : Measurable φ := by
    dsimp [φ]
    fun_prop
  have hrow0 : Integrable
      (fun y : Fin (m + 1) → ℝ => φ (y (Fin.last m))) μ := by
    simpa [φ, μ] using
      (integrable_sphere_last_coordinate_inv_sqrt_one_sub_sq hm)
  let c : ℝ := ∫ y : Fin (m + 1) → ℝ, φ (y (Fin.last m)) ∂μ
  have hrow_eq {u : Fin (m + 1) → ℝ} (hu : u ⬝ᵥ u = 1) :
      ∫ y : Fin (m + 1) → ℝ, s (u, y) ∂μ = c := by
    change ∫ y, φ (y ⬝ᵥ u) ∂μ = ∫ y, φ (y (Fin.last m)) ∂μ
    calc
      ∫ y, φ (y ⬝ᵥ u) ∂μ = ∫ y, φ (y ⬝ᵥ e) ∂μ :=
        integral_comp_dotProduct_sphereLaw hφ hu he
      _ = ∫ y, φ (y (Fin.last m)) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with y
        rw [dotProduct_single_one]
  have hfirst : ∀ᵐ x ∂μ, Integrable (fun y => F1 (x, y)) μ := by
    filter_upwards [hunit] with x hx
    have hrow : Integrable (fun y : Fin (m + 1) → ℝ => s (x, y)) μ := by
      simpa [s, μ, dotProduct_comm] using
        (integrable_sphere_inv_sqrt_one_sub_dotProduct_sq hm hx)
    simpa only [F1] using hrow.const_mul (|g x| ^ 2)
  have hnorm : ∀ x y, ‖F1 (x, y)‖ = |g x| ^ 2 * s (x, y) := by
    intro x y
    have hnon : 0 ≤ |g x| ^ 2 * s (x, y) :=
      mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    rw [Real.norm_eq_abs, abs_of_nonneg hnon]
  have hrow_norm {u : Fin (m + 1) → ℝ} (hu : u ⬝ᵥ u = 1) :
      ∫ y : Fin (m + 1) → ℝ, ‖F1 (u, y)‖ ∂μ = |g u| ^ 2 * c := by
    calc
      ∫ y, ‖F1 (u, y)‖ ∂μ =
          ∫ y, |g u| ^ 2 * s (u, y) ∂μ := by
            apply integral_congr_ae
            filter_upwards [] with y
            exact hnorm u y
      _ = |g u| ^ 2 * ∫ y, s (u, y) ∂μ := by
        rw [integral_const_mul]
      _ = |g u| ^ 2 * c := by rw [hrow_eq hu]
  have hsecond : Integrable (fun x => ∫ y, ‖F1 (x, y)‖ ∂μ) μ := by
    have hmajor : Integrable
        (fun x : Fin (m + 1) → ℝ => c * |g x| ^ 2) μ := by
      simpa [mul_comm] using hgint.const_mul c
    apply hmajor.congr
    filter_upwards [hunit] with x hx
    rw [hrow_norm hx]
    ring
  have hF1 : Integrable F1 (μ.prod μ) :=
    (MeasureTheory.integrable_prod_iff hF1meas.aestronglyMeasurable).2
      ⟨hfirst, hsecond⟩
  let F2 : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) → ℝ := fun z =>
    |g z.2| ^ 2 * s z
  have hF2 : Integrable F2 (μ.prod μ) := by
    have hsF1 : Integrable (F1 ∘ Prod.swap) (μ.prod μ) := hF1.swap
    apply hsF1.congr
    filter_upwards [] with z
    dsimp [F1, F2, s, Function.comp_def]
    rw [dotProduct_comm]
  let T : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) → ℝ := fun z =>
    |g z.1| * |g z.2| * s z
  have hTmeas : Measurable T := by
    dsimp [T]
    exact ((hg.abs.comp measurable_fst).mul (hg.abs.comp measurable_snd)).mul hs
  have hmaj : Integrable (fun z => (1 / 2 : ℝ) * (F1 z + F2 z))
      (μ.prod μ) := by
    exact (hF1.add hF2).const_mul (1 / 2)
  have hT := hmaj.mono' hTmeas.aestronglyMeasurable
  apply hT
  filter_upwards [] with z
  have hsnn : 0 ≤ s z := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hab : 2 * (|g z.1| * |g z.2|) ≤
      |g z.1| ^ 2 + |g z.2| ^ 2 := by
    nlinarith [sq_nonneg (|g z.1| - |g z.2|)]
  have hab' := mul_le_mul_of_nonneg_right hab hsnn
  dsimp only [T]
  rw [Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hsnn)]
  calc
    |g z.1| * |g z.2| * s z ≤
        (1 / 2 : ℝ) * ((|g z.1| ^ 2 * s z) + (|g z.2| ^ 2 * s z)) := by
      nlinarith [hab']
    _ = (1 / 2 : ℝ) * (F1 z + F2 z) := by rfl

/-- The one-slab mass bound `η⁻¹ σ{|θ_N| ≤ η} ≤ 4 (2π)^{-1/2} 𝔼_γ |y|` for `0 < η < 1/2`, used in
the near-collinear case of the finite-`ε` two-slab bound.  The Gaussian radial factor is kept
explicit so that it combines with the source moment estimates. -/
lemma sphere_coordinate_slab_probability_bound
    {N : ℕ} (hN : 0 < N) {η : ℝ} (hη : 0 < η) (hηhalf : η < 1 / 2) :
    (1 / η) * ∫ θ : Fin (N + 1) → ℝ,
        (if |θ (Fin.last N)| ≤ η then (1 : ℝ) else 0)
          ∂(sphereLaw (N + 1)) ≤
      4 * (Real.sqrt (2 * Real.pi))⁻¹ *
        (∫ y : Fin N → ℝ, radialNorm y ∂(gaussianPi N)) := by
  let G : (Fin (N + 1) → ℝ) → ℝ := fun _ => 1
  let F : (Fin N → ℝ) → ℝ := fun y =>
    (1 / η) * ∫ t : ℝ,
      (if |normalizePi (Slice.HarmonicDecomp.extendLast y t) (Fin.last N)| ≤ η
        then (1 : ℝ) else 0) ∂(gaussianReal 0 1)
  have hG : Continuous G := continuous_const
  have hslab : Integrable
      (fun θ : Fin (N + 1) → ℝ =>
        if |θ (Fin.last N)| ≤ η then G θ else 0)
      (sphereLaw (N + 1)) :=
    integrable_coordinate_slab hG η
  have hFmeas : AEStronglyMeasurable F (gaussianPi N) := by
    dsimp [F, G]
    exact measurable_coordinate_slab_average hG η
  have hpoint : ∀ᵐ y : Fin N → ℝ ∂(gaussianPi N),
      ‖F y‖ ≤ 4 * (Real.sqrt (2 * Real.pi))⁻¹ * radialNorm y := by
    filter_upwards [ae_ne_zero_gaussianPi hN] with y hy
    dsimp [F]
    have hi := integral_coordinate_slab_eq_interval
      (N := N) (y := y) (ε := η) (G := G) hy hη (by linarith [hηhalf])
    rw [hi]
    have h := norm_coordinate_slab_interval_le
      (G := G) (C := (1 : ℝ)) (by norm_num) (by
        intro x
        dsimp [G]
        norm_num) hy hη hηhalf
    simpa [G, Real.norm_eq_abs] using h
  have hrad := integrable_radialNorm_gaussianPi (N := N)
  have hmajor : Integrable
      (fun y : Fin N → ℝ =>
        4 * (Real.sqrt (2 * Real.pi))⁻¹ * radialNorm y)
      (gaussianPi N) := by
    simpa [mul_assoc] using
      hrad.const_mul (4 * (Real.sqrt (2 * Real.pi))⁻¹)
  have hFint : Integrable F (gaussianPi N) := by
    refine hmajor.mono' hFmeas ?_
    exact hpoint
  have hbound :
      (∫ y : Fin N → ℝ, F y ∂(gaussianPi N)) ≤
        ∫ y : Fin N → ℝ,
          4 * (Real.sqrt (2 * Real.pi))⁻¹ * radialNorm y ∂(gaussianPi N) := by
    apply integral_mono_ae hFint hmajor
    filter_upwards [hpoint] with y hpy
    have hy : 0 ≤ F y := by
      dsimp [F]
      exact mul_nonneg (one_div_nonneg.mpr hη.le)
        (integral_nonneg (fun t => by positivity))
    exact le_trans (by simpa [Real.norm_eq_abs] using le_abs_self (F y)) (by
      simpa [Real.norm_eq_abs] using hpy)
  have hEq :
      (1 / η) * ∫ θ : Fin (N + 1) → ℝ,
          (if |θ (Fin.last N)| ≤ η then (1 : ℝ) else 0)
            ∂(sphereLaw (N + 1)) =
        ∫ y : Fin N → ℝ, F y ∂(gaussianPi N) := by
    have hreindex := integral_sphereLaw_last_slab_reindex
      (N := N) (ε := η) (G := G) hslab
    calc
      (1 / η) * ∫ θ : Fin (N + 1) → ℝ,
          (if |θ (Fin.last N)| ≤ η then (1 : ℝ) else 0)
            ∂(sphereLaw (N + 1)) =
          (1 / η) * ∫ y : Fin N → ℝ, ∫ t : ℝ,
            (if |normalizePi (Slice.HarmonicDecomp.extendLast y t)
                (Fin.last N)| ≤ η then (1 : ℝ) else 0)
              ∂(gaussianReal 0 1) ∂(gaussianPi N) := by
        simpa [G] using congrArg (fun z => (1 / η) * z) hreindex
      _ = ∫ y : Fin N → ℝ, F y ∂(gaussianPi N) := by
        rw [← integral_const_mul]
  rw [hEq]
  calc
    (∫ y : Fin N → ℝ, F y ∂(gaussianPi N)) ≤
        ∫ y : Fin N → ℝ,
          4 * (Real.sqrt (2 * Real.pi))⁻¹ * radialNorm y ∂(gaussianPi N) := hbound
    _ = 4 * (Real.sqrt (2 * Real.pi))⁻¹ *
        (∫ y : Fin N → ℝ, radialNorm y ∂(gaussianPi N)) := by
      rw [integral_const_mul]

/-- The finite-`ε` two-slab mass bound, for a fixed Gaussian tail `y ≠ 0` and `0 < ε < 1/2`: the
probability over the two appended Gaussian coordinates that both coordinate slab conditions hold,
divided by `ε²`, is at most `16 (2π)⁻¹ |y|²`.  The two slab conditions are treated together, and
the bound does not involve the source. -/
lemma sphere_canonical_double_slab_tail_bound
    {N : ℕ} {ε : ℝ} (hε : 0 < ε) (hεhalf : ε < 1 / 2)
    {y : Fin N → ℝ} (hy : y ≠ 0) :
    (1 / ε ^ 2) * ∫ s : ℝ, ∫ t : ℝ,
        (if |normalizePi (doubleExtendLast y s t) (Fin.last (N + 1))| ≤ ε ∧
            |normalizePi (doubleExtendLast y s t) (Fin.castSucc (Fin.last N))| ≤ ε
          then (1 : ℝ) else 0)
          ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) ≤
      16 * (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 * radialNorm y ^ 2 := by
  let c : ℝ := ε * radialNorm y
  let p0 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let μbox : Measure (ℝ × ℝ) :=
    (volume.restrict (Set.Icc (-2 : ℝ) 2)).prod
      (volume.restrict (Set.Icc (-2 : ℝ) 2))
  let A : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
    if |θ (Fin.last (N + 1))| ≤ ε ∧
        |θ (Fin.castSucc (Fin.last N))| ≤ ε then (1 : ℝ) else 0
  let B : (ℝ × ℝ) → ℝ := fun z =>
    gaussianPDFReal 0 1 (c * z.1) *
      (gaussianPDFReal 0 1 (c * z.2) *
        A (normalizePi (doubleExtendLast y (c * z.1) (c * z.2))))
  have hc : 0 < c := by
    dsimp [c]
    exact mul_pos hε (Real.sqrt_pos.2 (dotProduct_self_pos hy))
  have hp0 : 0 ≤ p0 := by
    dsimp [p0]
    positivity
  have hBmeas : AEStronglyMeasurable B μbox := by
    have h := (measurable_double_scaled_integrand
      (G := fun _ : Fin (N + 2) → ℝ => (1 : ℝ)) continuous_const y ε).aestronglyMeasurable
      (μ := μbox)
    simpa [B, A, c] using h
  have hBbound : ∀ z : ℝ × ℝ, ‖B z‖ ≤ p0 ^ 2 := by
    intro z
    have hpdfu : gaussianPDFReal 0 1 (c * z.1) ≤ p0 := by
      simpa [p0] using gaussianPDFReal_standard_le_at_zero (c * z.1)
    have hpdfv : gaussianPDFReal 0 1 (c * z.2) ≤ p0 := by
      simpa [p0] using gaussianPDFReal_standard_le_at_zero (c * z.2)
    have hpdfunonneg := gaussianPDFReal_nonneg 0 1 (c * z.1)
    have hpdfvnonneg := gaussianPDFReal_nonneg 0 1 (c * z.2)
    have hA : ‖A (normalizePi (doubleExtendLast y (c * z.1) (c * z.2)))‖ ≤ 1 := by
      by_cases hcond :
          |normalizePi (doubleExtendLast y (c * z.1) (c * z.2))
              (Fin.last (N + 1))| ≤ ε ∧
            |normalizePi (doubleExtendLast y (c * z.1) (c * z.2))
              (Fin.castSucc (Fin.last N))| ≤ ε
      · simp [A, hcond]
      · simp [A, hcond]
    have hinner :
        gaussianPDFReal 0 1 (c * z.2) *
            ‖A (normalizePi (doubleExtendLast y (c * z.1) (c * z.2)))‖ ≤ p0 := by
      simpa using (mul_le_mul hpdfv hA (norm_nonneg _) hp0)
    calc
      ‖B z‖ =
          gaussianPDFReal 0 1 (c * z.1) *
            (gaussianPDFReal 0 1 (c * z.2) *
              ‖A (normalizePi (doubleExtendLast y (c * z.1) (c * z.2)))‖) := by
        rw [norm_mul, norm_mul]
        rw [Real.norm_eq_abs, abs_of_nonneg hpdfunonneg]
        rw [Real.norm_eq_abs, abs_of_nonneg hpdfvnonneg]
      _ ≤ p0 * p0 := mul_le_mul hpdfu hinner
        (mul_nonneg hpdfvnonneg (norm_nonneg _)) hp0
      _ = p0 ^ 2 := by ring
  have hBsupport : ∀ z : ℝ × ℝ, B z ≠ 0 → |z.1| ≤ 2 ∧ |z.2| ≤ 2 := by
    intro z hne
    by_contra hz
    by_cases hcond :
        |normalizePi (doubleExtendLast y (c * z.1) (c * z.2))
            (Fin.last (N + 1))| ≤ ε ∧
          |normalizePi (doubleExtendLast y (c * z.1) (c * z.2))
            (Fin.castSucc (Fin.last N))| ≤ ε
    · have hs := double_slab_scaled_support hy hε hεhalf z.1 z.2 (by
        simpa [A] using hcond)
      exact hz hs
    · have hzero : B z = 0 := by
        simp [B, A, hcond]
      exact (hne hzero).elim
  have hboxmass : μbox.real Set.univ = 16 := by
    change ENNReal.toReal
      (((volume.restrict (Set.Icc (-2 : ℝ) 2)).prod
        (volume.restrict (Set.Icc (-2 : ℝ) 2))) Set.univ) = 16
    rw [show (Set.univ : Set (ℝ × ℝ)) = Set.univ ×ˢ Set.univ by
      ext z
      simp]
    rw [Measure.prod_prod]
    rw [ENNReal.toReal_mul]
    rw [Measure.restrict_apply_univ]
    rw [Real.volume_Icc]
    norm_num
  have hBint : Integrable B μbox := by
    refine (integrable_const (p0 ^ 2)).mono' hBmeas ?_
    filter_upwards [] with z
    exact hBbound z
  have hBle : ∀ᵐ z ∂μbox, B z ≤ p0 ^ 2 := by
    filter_upwards [] with z
    exact le_trans (by simpa [Real.norm_eq_abs] using le_abs_self (B z)) (hBbound z)
  have hIntle :
      (∫ z, B z ∂μbox) ≤ 16 * p0 ^ 2 := by
    have h := integral_mono_ae hBint (integrable_const (p0 ^ 2)) hBle
    calc
      (∫ z, B z ∂μbox) ≤ ∫ z, p0 ^ 2 ∂μbox := h
      _ = p0 ^ 2 * μbox.real Set.univ := by
        rw [integral_const]
        simp only [smul_eq_mul]
        exact mul_comm _ _
      _ = 16 * p0 ^ 2 := by rw [hboxmass]; ring
  have hbox := integral_box_supported hBint hBsupport
  have hscale := integral_gaussian_prod_density_scale
    (H := fun s t => A (normalizePi (doubleExtendLast y s t))) hc
  calc
    (1 / ε ^ 2) * ∫ s : ℝ, ∫ t : ℝ,
        (if |normalizePi (doubleExtendLast y s t) (Fin.last (N + 1))| ≤ ε ∧
            |normalizePi (doubleExtendLast y s t) (Fin.castSucc (Fin.last N))| ≤ ε
          then (1 : ℝ) else 0)
          ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) =
        (1 / ε ^ 2) * (c ^ 2 * ∫ z, B z ∂μbox) := by
      rw [hscale]
      rw [hbox.symm]
    _ = radialNorm y ^ 2 * (∫ z, B z ∂μbox) := by
      dsimp [c]
      field_simp [ne_of_gt hε]
    _ ≤ radialNorm y ^ 2 * (16 * p0 ^ 2) :=
      mul_le_mul_of_nonneg_left hIntle (sq_nonneg _)
    _ = 16 * p0 ^ 2 * radialNorm y ^ 2 := by ring

/-- The affine non-collinear version of `sphere_canonical_double_slab_tail_bound`: under the
smallness condition `hsmall` on `ε`, the two-slab mass for the transformed pair condition, divided
by `ε²`, is at most `16 (2π)⁻¹ |y|² / (a b δ)`, where `1 / (a b δ)` is the affine Jacobian. -/
lemma sphere_affine_double_slab_tail_bound
    {N : ℕ} {ε a b δ ρ : ℝ}
    (hε : 0 < ε) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hsmall : ε ^ 2 *
      ((1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 +
        2 * (1 / (b * δ)) ^ 2) < 1 / 4)
    {y : Fin N → ℝ} (hy : y ≠ 0) :
    (1 / ε ^ 2) * ∫ s : ℝ, ∫ t : ℝ,
        (if
          |a * normalizePi (doubleExtendLast y s t)
              (Fin.castSucc (Fin.last N))| ≤ ε ∧
          |b * (ρ * normalizePi (doubleExtendLast y s t)
              (Fin.castSucc (Fin.last N)) +
            δ * normalizePi (doubleExtendLast y s t)
              (Fin.last (N + 1)))| ≤ ε
         then (1 : ℝ) else 0)
          ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) ≤
      (16 * (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 /
        (a * b * δ)) * radialNorm y ^ 2 := by
  let c : ℝ := ε * radialNorm y
  let p0 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let μbox : Measure (ℝ × ℝ) :=
    (volume.restrict (Set.Icc (-2 : ℝ) 2)).prod
      (volume.restrict (Set.Icc (-2 : ℝ) 2))
  let cond : (ℝ × ℝ) → Prop := fun z =>
    |a * normalizePi (doubleExtendLast y
        (ε * radialNorm y * (z.1 / a))
        (ε * radialNorm y *
          (z.2 / (b * δ) - ρ * z.1 / (a * δ))))
        (Fin.castSucc (Fin.last N))| ≤ ε ∧
      |b * (ρ * normalizePi (doubleExtendLast y
          (ε * radialNorm y * (z.1 / a))
          (ε * radialNorm y *
            (z.2 / (b * δ) - ρ * z.1 / (a * δ))))
          (Fin.castSucc (Fin.last N)) +
        δ * normalizePi (doubleExtendLast y
          (ε * radialNorm y * (z.1 / a))
          (ε * radialNorm y *
            (z.2 / (b * δ) - ρ * z.1 / (a * δ))))
          (Fin.last (N + 1)))| ≤ ε
  let B : (ℝ × ℝ) → ℝ := fun z =>
    gaussianPDFReal 0 1 (ε * radialNorm y * (z.1 / a)) *
      (gaussianPDFReal 0 1
          (ε * radialNorm y *
            (z.2 / (b * δ) - ρ * z.1 / (a * δ))) *
        (if cond z then (1 : ℝ) else 0))
  have hc : 0 < c := by
    dsimp [c]
    exact mul_pos hε (Real.sqrt_pos.2 (dotProduct_self_pos hy))
  have hp0 : 0 ≤ p0 := by
    dsimp [p0]
    positivity
  have hraw : Measurable (fun z : ℝ × ℝ =>
      doubleExtendLast y
        (ε * radialNorm y * (z.1 / a))
        (ε * radialNorm y *
          (z.2 / (b * δ) - ρ * z.1 / (a * δ)))) := by
    let cmap : ℝ × ℝ → ℝ × ℝ := fun z =>
      (z.1 / a, z.2 / (b * δ) - ρ * z.1 / (a * δ))
    have hmap : Measurable cmap := by
      fun_prop
    have h := (continuous_doubleExtendLast_pair y
      (ε * radialNorm y)).measurable.comp hmap
    simpa [cmap, Function.comp_def] using h
  have hnorm : Measurable (fun z : ℝ × ℝ =>
      normalizePi (doubleExtendLast y
        (ε * radialNorm y * (z.1 / a))
        (ε * radialNorm y *
          (z.2 / (b * δ) - ρ * z.1 / (a * δ))))) :=
    measurable_normalizePi.comp hraw
  have hleft : Measurable (fun z : ℝ × ℝ =>
      a * normalizePi (doubleExtendLast y
        (ε * radialNorm y * (z.1 / a))
        (ε * radialNorm y *
          (z.2 / (b * δ) - ρ * z.1 / (a * δ))))
        (Fin.castSucc (Fin.last N))) := by
    fun_prop
  have hright : Measurable (fun z : ℝ × ℝ =>
      b * (ρ * normalizePi (doubleExtendLast y
          (ε * radialNorm y * (z.1 / a))
          (ε * radialNorm y *
            (z.2 / (b * δ) - ρ * z.1 / (a * δ))))
          (Fin.castSucc (Fin.last N)) +
        δ * normalizePi (doubleExtendLast y
          (ε * radialNorm y * (z.1 / a))
          (ε * radialNorm y *
            (z.2 / (b * δ) - ρ * z.1 / (a * δ))))
          (Fin.last (N + 1)))) := by
    fun_prop
  have hcondset : MeasurableSet {z : ℝ × ℝ | cond z} := by
    dsimp [cond]
    exact (measurableSet_le (measurable_abs.comp hleft) measurable_const).inter
      (measurableSet_le (measurable_abs.comp hright) measurable_const)
  have hBmeas : AEStronglyMeasurable B μbox := by
    have hite : Measurable (fun z : ℝ × ℝ =>
        if cond z then (1 : ℝ) else 0) :=
      Measurable.ite hcondset measurable_const measurable_const
    have hpdfu : Measurable (fun z : ℝ × ℝ =>
        gaussianPDFReal 0 1 (ε * radialNorm y * (z.1 / a))) := by
      fun_prop
    have hpdfv : Measurable (fun z : ℝ × ℝ =>
        gaussianPDFReal 0 1
          (ε * radialNorm y *
            (z.2 / (b * δ) - ρ * z.1 / (a * δ)))) := by
      fun_prop
    have h := (hpdfu.mul (hpdfv.mul hite)).aestronglyMeasurable
      (μ := μbox)
    change AEStronglyMeasurable
      (fun z : ℝ × ℝ =>
        gaussianPDFReal 0 1 (ε * radialNorm y * (z.1 / a)) *
          (gaussianPDFReal 0 1
            (ε * radialNorm y *
              (z.2 / (b * δ) - ρ * z.1 / (a * δ))) *
            (if cond z then (1 : ℝ) else 0))) μbox
    exact h
  have hBbound : ∀ z : ℝ × ℝ, ‖B z‖ ≤ p0 ^ 2 := by
    intro z
    have hpdfu : gaussianPDFReal 0 1
        (ε * radialNorm y * (z.1 / a)) ≤ p0 := by
      simpa [p0] using gaussianPDFReal_standard_le_at_zero
        (ε * radialNorm y * (z.1 / a))
    have hpdfv : gaussianPDFReal 0 1
        (ε * radialNorm y *
          (z.2 / (b * δ) - ρ * z.1 / (a * δ))) ≤ p0 := by
      simpa [p0] using gaussianPDFReal_standard_le_at_zero
        (ε * radialNorm y *
          (z.2 / (b * δ) - ρ * z.1 / (a * δ)))
    have hpdfunonneg := gaussianPDFReal_nonneg 0 1
      (ε * radialNorm y * (z.1 / a))
    have hpdfvnonneg := gaussianPDFReal_nonneg 0 1
      (ε * radialNorm y *
        (z.2 / (b * δ) - ρ * z.1 / (a * δ)))
    have hite : ‖if cond z then (1 : ℝ) else 0‖ ≤ 1 := by
      by_cases hz : cond z <;> simp [hz]
    have hinner :
        gaussianPDFReal 0 1
            (ε * radialNorm y *
              (z.2 / (b * δ) - ρ * z.1 / (a * δ))) *
            ‖if cond z then (1 : ℝ) else 0‖ ≤ p0 := by
      simpa using (mul_le_mul hpdfv hite (norm_nonneg _) hp0)
    calc
      ‖B z‖ =
          gaussianPDFReal 0 1 (ε * radialNorm y * (z.1 / a)) *
            (gaussianPDFReal 0 1
              (ε * radialNorm y *
                (z.2 / (b * δ) - ρ * z.1 / (a * δ))) *
              ‖if cond z then (1 : ℝ) else 0‖) := by
        rw [norm_mul, norm_mul]
        rw [Real.norm_eq_abs, abs_of_nonneg hpdfunonneg]
        rw [Real.norm_eq_abs, abs_of_nonneg hpdfvnonneg]
      _ ≤ p0 * p0 :=
        mul_le_mul hpdfu hinner
          (mul_nonneg hpdfvnonneg (norm_nonneg _)) hp0
      _ = p0 ^ 2 := by ring
  have hBsupport : ∀ z : ℝ × ℝ, B z ≠ 0 →
      |z.1| ≤ 2 ∧ |z.2| ≤ 2 := by
    intro z hne
    by_contra hz
    by_cases hcond : cond z
    · have hs := (scaled_pair_condition (y := y) (a := a) (b := b)
          (δ := δ) (ρ := ρ) hy hε ha hb hδ z.1 z.2).mp (by
            simpa [cond] using hcond)
      have hκ : 0 ≤
          (1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 +
            2 * (1 / (b * δ)) ^ 2 := by
        positivity
      have hst : (z.1 / a) ^ 2 +
          (z.2 / (b * δ) - ρ * z.1 / (a * δ)) ^ 2 ≤
          ((1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 +
            2 * (1 / (b * δ)) ^ 2) * (z.1 ^ 2 + z.2 ^ 2) := by
        have hsq : (z.2 / (b * δ) - ρ * z.1 / (a * δ)) ^ 2 ≤
            2 * (z.2 / (b * δ)) ^ 2 +
              2 * (ρ * z.1 / (a * δ)) ^ 2 := by
          nlinarith [sq_nonneg (z.2 / (b * δ) + ρ * z.1 / (a * δ))]
        calc
          (z.1 / a) ^ 2 +
              (z.2 / (b * δ) - ρ * z.1 / (a * δ)) ^ 2 ≤
              (z.1 / a) ^ 2 + 2 * (z.2 / (b * δ)) ^ 2 +
                2 * (ρ * z.1 / (a * δ)) ^ 2 := by linarith
          _ = ((1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2) * z.1 ^ 2 +
              2 * (1 / (b * δ)) ^ 2 * z.2 ^ 2 := by ring
          _ ≤ ((1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 +
              2 * (1 / (b * δ)) ^ 2) * (z.1 ^ 2 + z.2 ^ 2) := by
            have h1 : 0 ≤ (1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 := by positivity
            have h2 : 0 ≤ 2 * (1 / (b * δ)) ^ 2 := by positivity
            nlinarith [mul_nonneg h1 (sq_nonneg z.2),
              mul_nonneg h2 (sq_nonneg z.1)]
      have hmul := mul_le_mul_of_nonneg_left hst (sq_nonneg ε)
      have hsum : z.1 ^ 2 + z.2 ^ 2 ≤ 4 := by
        by_cases hsumpos : 0 < z.1 ^ 2 + z.2 ^ 2
        · have hqmul := mul_lt_mul_of_pos_right hsmall hsumpos
          nlinarith only [hmul, hqmul, hs.1, hs.2,
            sq_nonneg z.1, sq_nonneg z.2]
        · have hsumzero : z.1 ^ 2 + z.2 ^ 2 = 0 :=
            le_antisymm (le_of_not_gt hsumpos) (by positivity)
          linarith
      have hu2 : z.1 ^ 2 ≤ 4 := by nlinarith [sq_nonneg z.2]
      have hv2 : z.2 ^ 2 ≤ 4 := by nlinarith [sq_nonneg z.1]
      have huabs : |z.1| ≤ 2 := by
        rw [abs_le]
        constructor <;> nlinarith only [hu2, sq_abs z.1]
      have hvabs : |z.2| ≤ 2 := by
        rw [abs_le]
        constructor <;> nlinarith only [hv2, sq_abs z.2]
      exact hz ⟨huabs, hvabs⟩
    · have hzero : B z = 0 := by
        simp [B, hcond]
      exact (hne hzero).elim
  have hboxmass : μbox.real Set.univ = 16 := by
    change ENNReal.toReal
      (((volume.restrict (Set.Icc (-2 : ℝ) 2)).prod
        (volume.restrict (Set.Icc (-2 : ℝ) 2))) Set.univ) = 16
    rw [show (Set.univ : Set (ℝ × ℝ)) = Set.univ ×ˢ Set.univ by
      ext z
      simp]
    rw [Measure.prod_prod]
    rw [ENNReal.toReal_mul]
    rw [Measure.restrict_apply_univ]
    rw [Real.volume_Icc]
    norm_num
  have hBint : Integrable B μbox := by
    refine (integrable_const (p0 ^ 2)).mono' hBmeas ?_
    filter_upwards [] with z
    exact hBbound z
  have hBle : ∀ᵐ z ∂μbox, B z ≤ p0 ^ 2 := by
    filter_upwards [] with z
    exact le_trans (by simpa [Real.norm_eq_abs] using le_abs_self (B z)) (hBbound z)
  have hIntle : (∫ z, B z ∂μbox) ≤ 16 * p0 ^ 2 := by
    have h := integral_mono_ae hBint (integrable_const (p0 ^ 2)) hBle
    calc
      (∫ z, B z ∂μbox) ≤ ∫ z, p0 ^ 2 ∂μbox := h
      _ = p0 ^ 2 * μbox.real Set.univ := by
        rw [integral_const]
        simp only [smul_eq_mul]
        exact mul_comm _ _
      _ = 16 * p0 ^ 2 := by rw [hboxmass]; ring
  have hbox := integral_box_supported hBint hBsupport
  let A : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
    if
      |a * θ (Fin.castSucc (Fin.last N))| ≤ ε ∧
      |b * (ρ * θ (Fin.castSucc (Fin.last N)) +
        δ * θ (Fin.last (N + 1)))| ≤ ε
    then (1 : ℝ) else 0
  let Hpair : ℝ → ℝ → ℝ := fun s t =>
    gaussianPDFReal 0 1 s *
      (gaussianPDFReal 0 1 t *
        A (normalizePi (doubleExtendLast y s t)))
  have hpair := integral_comp_pair_affine (H := Hpair)
    (c := c) (a := a) (b := b) (δ := δ) (ρ := ρ)
    hc ha hb hδ
  have hgauss := integral_gaussian_prod_density
    (H := fun s t => A (normalizePi (doubleExtendLast y s t)))
  have htrans :
      (∫ u, ∫ v, Hpair
          (c * (u / a))
          (c * (v / (b * δ) - ρ * u / (a * δ)))) =
        ∫ z, B z ∂μbox := by
    calc
      (∫ u, ∫ v, Hpair
          (c * (u / a))
          (c * (v / (b * δ) - ρ * u / (a * δ)))) =
          ∫ u, ∫ v, B (u, v) := by
            apply integral_congr_ae
            filter_upwards [] with u
            apply integral_congr_ae
            filter_upwards [] with v
            simp [Hpair, B, A, cond, c, abs_of_pos ha, abs_of_pos hb]
      _ = ∫ z, B z ∂μbox := hbox
  calc
    (1 / ε ^ 2) * ∫ s : ℝ, ∫ t : ℝ,
        (if
          |a * normalizePi (doubleExtendLast y s t)
              (Fin.castSucc (Fin.last N))| ≤ ε ∧
          |b * (ρ * normalizePi (doubleExtendLast y s t)
              (Fin.castSucc (Fin.last N)) +
            δ * normalizePi (doubleExtendLast y s t)
              (Fin.last (N + 1)))| ≤ ε
         then (1 : ℝ) else 0)
          ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) =
        (1 / ε ^ 2) * (∫ s, ∫ t, Hpair s t) := by
      rw [hgauss]
    _ = (1 / ε ^ 2) *
          ((c ^ 2 / (a * b * δ)) *
            (∫ u, ∫ v, Hpair
              (c * (u / a))
              (c * (v / (b * δ) - ρ * u / (a * δ))))) := by
      rw [hpair]
    _ = (1 / ε ^ 2) *
          ((c ^ 2 / (a * b * δ)) * (∫ z, B z ∂μbox)) := by
      rw [htrans]
    _ = (radialNorm y ^ 2 / (a * b * δ)) *
          (∫ z, B z ∂μbox) := by
      dsimp [c]
      field_simp [ne_of_gt hε, ne_of_gt ha, ne_of_gt hb, ne_of_gt hδ]
    _ ≤ (radialNorm y ^ 2 / (a * b * δ)) * (16 * p0 ^ 2) := by
      have hden : 0 ≤ a * b * δ := le_of_lt (mul_pos (mul_pos ha hb) hδ)
      exact mul_le_mul_of_nonneg_left hIntle
        (div_nonneg (sq_nonneg _) hden)
    _ = (16 * p0 ^ 2 / (a * b * δ)) * radialNorm y ^ 2 := by
      ring


end
end UniqueGames.EldanMoshkovitz
