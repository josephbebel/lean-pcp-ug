import Gaussian.Borell.J.Range
import Gaussian.Bivariate.Plackett.Monotonicity
import Slice.BlockBump.AvgMinTail

/-!
# Product domination for Borell's `J`

Borell's `J(x, y; ρ)` is singular at the boundary of `[0,1]²`. The regularization
`J_{ρ,δ}(x, y) = J(δ + (1 - 2δ)x, δ + (1 - 2δ)y; ρ)` (`borellJRegularized`) moves both
arguments into `[δ, 1 - δ]`. This file proves `x y ≤ J(x, y; ρ)` for `0 < ρ < 1`
(`mul_le_borellJ`), its regularized form `x y ≤ J_{ρ,δ}(x, y) + 3δ`, and the averaged form
`E[F G] ≤ E[J_{ρ,δ}(F, G)] + 3δ` over a finite uniform probability space; and it combines these
with a replacement bound for `J_{ρ,δ}` and a modulus of continuity of `J` to bound `E[F G]` by
`J(E F, E G; ρ)` plus error terms.
-/

namespace Gaussian
open Gaussian

noncomputable section

/-- The affine map `x ↦ δ + (1 - 2δ) x`, which sends `[0,1]` to `[δ, 1 - δ]`. -/
def borellJRegularizedCoord (δ x : ℝ) : ℝ :=
  δ + (1 - 2 * δ) * x

/-- The regularized Borell function `J_{ρ,δ}(x, y) = J(δ + (1 - 2δ)x, δ + (1 - 2δ)y; ρ)`.

For `0 < δ < 1/2` and `x, y ∈ [0,1]` both arguments lie in `[δ, 1 - δ]`, away from the boundary
where `J` is singular. -/
def borellJRegularized (ρ δ x y : ℝ) : ℝ :=
  borellJ (δ + (1 - 2 * δ) * x) (δ + (1 - 2 * δ) * y) ρ

/-- For `0 ≤ δ ≤ 1/2` and `x ∈ [0,1]`, `δ + (1 - 2δ) x` lies in `[δ, 1 - δ]`, hence in
`[0,1]`. -/
theorem borellJRegularizedCoord_bounds
    {δ x : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1 / 2) :
    0 ≤ borellJRegularizedCoord δ x ∧
      borellJRegularizedCoord δ x ≤ 1 ∧
      δ ≤ borellJRegularizedCoord δ x ∧
      borellJRegularizedCoord δ x ≤ 1 - δ := by
  have hcoef_nonneg : 0 ≤ 1 - 2 * δ := by linarith
  have hmul_nonneg : 0 ≤ (1 - 2 * δ) * x :=
    mul_nonneg hcoef_nonneg hx.1
  have hmul_le : (1 - 2 * δ) * x ≤ (1 - 2 * δ) * 1 :=
    mul_le_mul_of_nonneg_left hx.2 hcoef_nonneg
  constructor
  · exact add_nonneg hδ.1 hmul_nonneg
  constructor
  · dsimp [borellJRegularizedCoord]
    nlinarith
  constructor
  · dsimp [borellJRegularizedCoord]
    nlinarith
  · dsimp [borellJRegularizedCoord]
    nlinarith

/-- For `0 ≤ δ ≤ 1/2` and `x ∈ [0,1]`, `|δ + (1 - 2δ) x - x| ≤ δ`. -/
theorem borellJRegularizedCoord_dist_le_delta
    {δ x : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1 / 2) :
    |borellJRegularizedCoord δ x - x| ≤ δ := by
  have hfactor : |1 - 2 * x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hdiff : borellJRegularizedCoord δ x - x = δ * (1 - 2 * x) := by
    dsimp [borellJRegularizedCoord]
    ring
  calc
    |borellJRegularizedCoord δ x - x|
        = |δ| * |1 - 2 * x| := by rw [hdiff, abs_mul]
    _ = δ * |1 - 2 * x| := by rw [abs_of_nonneg hδ.1]
    _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hfactor hδ.1
    _ = δ := by ring

/-- For `x, y ∈ [0,1]`, `0 < ρ < 1` and `0 ≤ δ ≤ 1/2`, `J_{ρ,δ}(x, y) ∈ [0,1]`. -/
theorem borellJRegularized_range
    {x y ρ δ : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1 / 2) :
    0 ≤ borellJRegularized ρ δ x y ∧
      borellJRegularized ρ δ x y ≤ 1 := by
  let xδ := borellJRegularizedCoord δ x
  let yδ := borellJRegularizedCoord δ y
  have hxδ := borellJRegularizedCoord_bounds (x := x) hx hδ
  have hyδ := borellJRegularizedCoord_bounds (x := y) hy hδ
  have hJ :
      0 ≤ borellJ xδ yδ ρ ∧ borellJ xδ yδ ρ ≤ min xδ yδ :=
    borellJ_range xδ yδ ρ
      ⟨hxδ.1, hxδ.2.1⟩ ⟨hyδ.1, hyδ.2.1⟩ hρ
  constructor
  · simpa [borellJRegularized, borellJRegularizedCoord, xδ, yδ] using hJ.1
  · have hmin_le_one : min xδ yδ ≤ 1 :=
      le_trans (min_le_left xδ yδ) hxδ.2.1
    have hle : borellJ xδ yδ ρ ≤ 1 := le_trans hJ.2 hmin_le_one
    simpa [borellJRegularized, borellJRegularizedCoord, xδ, yδ] using hle

/-- If `|J(x', y'; ρ) - J(x, y; ρ)| ≤ ε` whenever `x', y' ∈ [0,1]` are within `δ` of `x` and `y`
(with `x, y ∈ [0,1]`, `0 ≤ δ ≤ 1/2`), then `|J_{ρ,δ}(x, y) - J(x, y; ρ)| ≤ ε`. -/
theorem borellJRegularized_close_of_coord_modulus
    {x y ρ δ ε : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1 / 2)
    (hmod :
      ∀ x' y',
        (0 ≤ x' ∧ x' ≤ 1) →
        (0 ≤ y' ∧ y' ≤ 1) →
        |x' - x| ≤ δ →
        |y' - y| ≤ δ →
        |borellJ x' y' ρ - borellJ x y ρ| ≤ ε) :
    |borellJRegularized ρ δ x y - borellJ x y ρ| ≤ ε := by
  let xδ := borellJRegularizedCoord δ x
  let yδ := borellJRegularizedCoord δ y
  have hxδ := borellJRegularizedCoord_bounds (x := x) hx hδ
  have hyδ := borellJRegularizedCoord_bounds (x := y) hy hδ
  have hxdist : |xδ - x| ≤ δ := by
    simpa [xδ] using borellJRegularizedCoord_dist_le_delta (x := x) hx hδ
  have hydist : |yδ - y| ≤ δ := by
    simpa [yδ] using borellJRegularizedCoord_dist_le_delta (x := y) hy hδ
  have hclose :
      |borellJ xδ yδ ρ - borellJ x y ρ| ≤ ε :=
    hmod xδ yδ ⟨hxδ.1, hxδ.2.1⟩ ⟨hyδ.1, hyδ.2.1⟩ hxdist hydist
  simpa [borellJRegularized, borellJRegularizedCoord, xδ, yδ] using hclose

/-- `x y ≤ J(x, y; ρ)` for `x, y ∈ [0,1]` and `0 < ρ < 1`: for positively correlated Gaussians
the lower quadrants are positively associated (Gaussian FKG inequality). -/
theorem mul_le_borellJ
    {x y ρ : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hρ : 0 < ρ ∧ ρ < 1) :
    x * y ≤ borellJ x y ρ := by
  unfold borellJ
  by_cases hx0 : x ≤ 0
  · have hx_eq : x = 0 := le_antisymm hx0 hx.1
    simp [hx_eq]
  · by_cases hy0 : y ≤ 0
    · have hy_eq : y = 0 := le_antisymm hy0 hy.1
      simp [hy_eq]
    · have hx_pos : 0 < x := lt_of_not_ge hx0
      have hy_pos : 0 < y := lt_of_not_ge hy0
      by_cases hx1 : 1 ≤ x
      · have hx_eq : x = 1 := le_antisymm hx.2 hx1
        by_cases hy1 : 1 ≤ y
        · have hy_eq : y = 1 := le_antisymm hy.2 hy1
          subst x
          subst y
          norm_num
        · have hnot0 : ¬(x ≤ 0 ∨ y ≤ 0) := by
            simp [hx_pos.not_ge, hy_pos.not_ge]
          have hnot11 : ¬(x ≥ 1 ∧ y ≥ 1) := by
            intro h
            exact hy1 h.2
          subst x
          norm_num [hy0, hy1]
      · by_cases hy1 : 1 ≤ y
        · have hy_eq : y = 1 := le_antisymm hy.2 hy1
          have hnot0 : ¬(x ≤ 0 ∨ y ≤ 0) := by
            simp [hx_pos.not_ge, hy_pos.not_ge]
          have hnot11 : ¬(x ≥ 1 ∧ y ≥ 1) := by
            intro h
            exact hx1 h.1
          subst y
          norm_num [hx0, hx1]
        · have hnot0 : ¬(x ≤ 0 ∨ y ≤ 0) := by
            simp [hx_pos.not_ge, hy_pos.not_ge]
          have hnot11 : ¬(x ≥ 1 ∧ y ≥ 1) := by
            intro h
            exact hx1 h.1
          have hx_lt : x < 1 := not_le.mp hx1
          have hy_lt : y < 1 := not_le.mp hy1
          simp only [hnot0, hx1, hy1, ↓reduceIte]
          let a := stdNormalQuantile x
          let b := stdNormalQuantile y
          have hcx : stdNormalCDF a = x :=
            stdNormalQuantile_spec x hx_pos hx_lt
          have hcy : stdNormalCDF b = y :=
            stdNormalQuantile_spec y hy_pos hy_lt
          calc
            x * y = stdNormalCDF a * stdNormalCDF b := by rw [hcx, hcy]
            _ ≤ (bivariateGaussian ρ).real (Set.Iic a ×ˢ Set.Iic b) :=
                gaussian_fkg_rectangle ρ a b hρ

/-- `x y ≤ J_{ρ,δ}(x, y) + 3δ` for `x, y ∈ [0,1]`, `0 < ρ < 1` and `0 ≤ δ ≤ 1/2`. -/
theorem mul_le_borellJRegularized_add_three_delta
    {x y ρ δ : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1 / 2) :
    x * y ≤ borellJRegularized ρ δ x y + 3 * δ := by
  let xδ := δ + (1 - 2 * δ) * x
  let yδ := δ + (1 - 2 * δ) * y
  have hcoef_nonneg : 0 ≤ 1 - 2 * δ := by linarith
  have hxδ_nonneg : 0 ≤ xδ := by
    exact add_nonneg hδ.1 (mul_nonneg hcoef_nonneg hx.1)
  have hyδ_nonneg : 0 ≤ yδ := by
    exact add_nonneg hδ.1 (mul_nonneg hcoef_nonneg hy.1)
  have hxδ_le_one : xδ ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hx.2 hcoef_nonneg
    dsimp [xδ]
    nlinarith
  have hyδ_le_one : yδ ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hy.2 hcoef_nonneg
    dsimp [yδ]
    nlinarith
  have hx_le : x ≤ xδ + δ := by
    dsimp [xδ]
    nlinarith [hx.1, hx.2, hδ.1]
  have hy_le : y ≤ yδ + δ := by
    dsimp [yδ]
    nlinarith [hy.1, hy.2, hδ.1]
  have hxδ_delta_nonneg : 0 ≤ xδ + δ := add_nonneg hxδ_nonneg hδ.1
  have hyδ_delta_nonneg : 0 ≤ yδ + δ := add_nonneg hyδ_nonneg hδ.1
  have hprod_shift : x * y ≤ (xδ + δ) * (yδ + δ) :=
    mul_le_mul hx_le hy_le hy.1 hxδ_delta_nonneg
  have hδ_le_one : δ ≤ 1 := by linarith
  have hshift_bound : (xδ + δ) * (yδ + δ) ≤ xδ * yδ + 3 * δ := by
    nlinarith [hxδ_nonneg, hyδ_nonneg, hxδ_le_one, hyδ_le_one,
      hδ.1, hδ_le_one, sq_nonneg δ]
  have hJ : xδ * yδ ≤ borellJ xδ yδ ρ :=
    mul_le_borellJ
      (x := xδ) (y := yδ) (ρ := ρ)
      ⟨hxδ_nonneg, hxδ_le_one⟩ ⟨hyδ_nonneg, hyδ_le_one⟩ hρ
  calc
    x * y ≤ (xδ + δ) * (yδ + δ) := hprod_shift
    _ ≤ xδ * yδ + 3 * δ := hshift_bound
    _ ≤ borellJRegularized ρ δ x y + 3 * δ := by
          dsimp [borellJRegularized, xδ, yδ] at hJ ⊢
          linarith

/-- For `[0,1]`-valued `F, G` on a finite uniform probability space, `0 < ρ < 1` and
`0 ≤ δ ≤ 1/2`: `E[F G] ≤ E[J_{ρ,δ}(F, G)] + 3δ`. -/
theorem avg_mul_le_avg_borellJRegularized_add_three_delta
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {ρ δ : ℝ} (F G : Ω → ℝ)
    (hF : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1)
    (hG : ∀ ω, 0 ≤ G ω ∧ G ω ≤ 1)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1 / 2) :
    Probability.avg (fun ω => F ω * G ω)
      ≤
    Probability.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω)) + 3 * δ := by
  have hpoint :
      ∀ ω, F ω * G ω ≤ borellJRegularized ρ δ (F ω) (G ω) + 3 * δ :=
    fun ω =>
      mul_le_borellJRegularized_add_three_delta
        (x := F ω) (y := G ω) (ρ := ρ) (δ := δ)
        (hF ω) (hG ω) hρ hδ
  have havg :
      Probability.avg (fun ω => F ω * G ω)
        ≤
      Probability.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω) + 3 * δ) :=
    Probability.avg_le_of_pointwise _ _ hpoint
  have havg_add :
      Probability.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω) + 3 * δ)
        =
      Probability.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω)) + 3 * δ := by
    unfold Probability.avg
    rw [Finset.sum_add_distrib]
    have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero)
    simp [Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard]
  linarith

/-- For `[0,1]`-valued `F, G` on a finite uniform probability space, `0 < ρ < 1` and
`0 ≤ δ ≤ 1/2`: if `E[J_{ρ,δ}(F, G)] ≤ J_{ρ,δ}(E F, E G) + R` (`hreplace`) and `J(·, ·; ρ)` varies
by at most `ε` within `δ` of `(E F, E G)` on `[0,1]²` (`hmod`), then
`E[F G] ≤ J(E F, E G; ρ) + R + 3δ + ε`.

The proof chains `avg_mul_le_avg_borellJRegularized_add_three_delta`, `hreplace` and
`borellJRegularized_close_of_coord_modulus`. -/
theorem avg_mul_le_borellJ_avg_add_of_regularizedReplacement
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {ρ δ ε R : ℝ} (F G : Ω → ℝ)
    (hF : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1)
    (hG : ∀ ω, 0 ≤ G ω ∧ G ω ≤ 1)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1 / 2)
    (hreplace :
      Probability.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω))
        ≤ borellJRegularized ρ δ (Probability.avg F) (Probability.avg G) + R)
    (hmod :
      ∀ x' y',
        (0 ≤ x' ∧ x' ≤ 1) →
        (0 ≤ y' ∧ y' ≤ 1) →
        |x' - Probability.avg F| ≤ δ →
        |y' - Probability.avg G| ≤ δ →
        |borellJ x' y' ρ - borellJ (Probability.avg F) (Probability.avg G) ρ| ≤ ε) :
    Probability.avg (fun ω => F ω * G ω)
      ≤ borellJ (Probability.avg F) (Probability.avg G) ρ + R + (3 * δ + ε) := by
  have hFavg_nonneg : 0 ≤ Probability.avg F :=
    Probability.avg_nonneg fun ω => (hF ω).1
  have hGavg_nonneg : 0 ≤ Probability.avg G :=
    Probability.avg_nonneg fun ω => (hG ω).1
  have hconst_one :
      Probability.avg (fun _ω : Ω => (1 : ℝ)) = 1 := by
    unfold Probability.avg
    have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero)
    simp [Finset.sum_const, nsmul_eq_mul]
  have hFavg_le_one : Probability.avg F ≤ 1 := by
    have hle :
        Probability.avg F ≤ Probability.avg (fun _ω : Ω => (1 : ℝ)) :=
      Probability.avg_le_of_pointwise F (fun _ω : Ω => (1 : ℝ)) fun ω => (hF ω).2
    linarith
  have hGavg_le_one : Probability.avg G ≤ 1 := by
    have hle :
        Probability.avg G ≤ Probability.avg (fun _ω : Ω => (1 : ℝ)) :=
      Probability.avg_le_of_pointwise G (fun _ω : Ω => (1 : ℝ)) fun ω => (hG ω).2
    linarith
  have hendpoint_close :
      |borellJRegularized ρ δ (Probability.avg F) (Probability.avg G) -
          borellJ (Probability.avg F) (Probability.avg G) ρ| ≤ ε :=
    borellJRegularized_close_of_coord_modulus
      (x := Probability.avg F) (y := Probability.avg G) (ρ := ρ) (δ := δ) (ε := ε)
      ⟨hFavg_nonneg, hFavg_le_one⟩ ⟨hGavg_nonneg, hGavg_le_one⟩ hδ hmod
  have hendpoint_upper :
      borellJRegularized ρ δ (Probability.avg F) (Probability.avg G)
        ≤ borellJ (Probability.avg F) (Probability.avg G) ρ + ε := by
    have habs := abs_sub_le_iff.mp hendpoint_close
    linarith
  have hprod :
      Probability.avg (fun ω => F ω * G ω)
        ≤ Probability.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω)) +
          3 * δ :=
    avg_mul_le_avg_borellJRegularized_add_three_delta F G hF hG hρ hδ
  calc
    Probability.avg (fun ω => F ω * G ω)
        ≤ Probability.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω)) +
          3 * δ := hprod
    _ ≤ (borellJRegularized ρ δ (Probability.avg F) (Probability.avg G) + R) +
          3 * δ := by linarith
    _ ≤ (borellJ (Probability.avg F) (Probability.avg G) ρ + ε + R) + 3 * δ := by
          linarith
    _ = borellJ (Probability.avg F) (Probability.avg G) ρ + R + (3 * δ + ε) := by ring

end
end Gaussian
