import UniqueGames.ConstantRegime.InfluenceList.Borell.CompactControls
import ForMathlib.Analysis.SegmentTaylor

/-!
# Compact pointwise calculus for the regularized Borell comparison

This file proves the paper-facing compact calculus package from the compact
derivative controls.  The proof stays local to the swept unit-square segments
instead of using global smoothness of the boundary-extended `borellJ`.
-/

namespace UniqueGames.ConstantRegime
open ForMathlib

open Gaussian

noncomputable section

theorem iteratedDeriv_two_eq_deriv_deriv (φ : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 φ x = deriv (fun s : ℝ => deriv φ s) x := by
  simp only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
    iteratedDeriv_zero]

theorem differentiableAt_borellJRegularized_xSection
    {ρ δ x y : ℝ}
    (hρ_abs : |ρ| < 1)
    (hcx :
      0 < borellJRegularizedCoord δ x ∧
        borellJRegularizedCoord δ x < 1)
    (hcy :
      0 < borellJRegularizedCoord δ y ∧
        borellJRegularizedCoord δ y < 1) :
    DifferentiableAt ℝ (fun u : ℝ => borellJRegularized ρ δ u y) x := by
  have hbase :=
    borellJ_hasDerivAt_x
      (borellJRegularizedCoord δ x) (borellJRegularizedCoord δ y) ρ
      hρ_abs hcx hcy
  have hcoord := borellJRegularizedCoord_hasDerivAt δ x
  change DifferentiableAt ℝ
    ((fun u : ℝ => borellJ u (borellJRegularizedCoord δ y) ρ) ∘
      borellJRegularizedCoord δ) x
  exact (hbase.comp x hcoord).differentiableAt

theorem differentiableAt_borellJRegularized_ySection
    {ρ δ x y : ℝ}
    (hρ_abs : |ρ| < 1)
    (hcx :
      0 < borellJRegularizedCoord δ x ∧
        borellJRegularizedCoord δ x < 1)
    (hcy :
      0 < borellJRegularizedCoord δ y ∧
        borellJRegularizedCoord δ y < 1) :
    DifferentiableAt ℝ (fun v : ℝ => borellJRegularized ρ δ x v) y := by
  have hbase :=
    borellJ_hasDerivAt_y
      (borellJRegularizedCoord δ x) (borellJRegularizedCoord δ y) ρ
      hρ_abs hcx hcy
  have hcoord := borellJRegularizedCoord_hasDerivAt δ y
  change DifferentiableAt ℝ
    ((fun v : ℝ => borellJ (borellJRegularizedCoord δ x) v ρ) ∘
      borellJRegularizedCoord δ) y
  exact (hbase.comp y hcoord).differentiableAt

theorem differentiableAt_borellJRegularized_oneCoordJx_xSection
    {ρ δ x y : ℝ}
    (hρ_abs : |ρ| < 1)
    (hcx :
      0 < borellJRegularizedCoord δ x ∧
        borellJRegularizedCoord δ x < 1)
    (hcy :
      0 < borellJRegularizedCoord δ y ∧
        borellJRegularizedCoord δ y < 1) :
    DifferentiableAt ℝ
      (fun u : ℝ =>
        oneCoordJx (fun s v : ℝ => borellJRegularized ρ δ s v) u y) x := by
  let s : ℝ := borellJRegularizedSlope δ
  let cx : ℝ := borellJRegularizedCoord δ x
  let cy : ℝ := borellJRegularizedCoord δ y
  let σ : ℝ := Real.sqrt (1 - ρ ^ (2 : ℕ))
  let inner : ℝ → ℝ :=
    fun u : ℝ =>
      (stdNormalQuantile cy - ρ * stdNormalQuantile (borellJRegularizedCoord δ u)) / σ
  have hcoord := borellJRegularizedCoord_hasDerivAt δ x
  have hquant_base :
      HasDerivAt stdNormalQuantile (gaussianPDF01 (stdNormalQuantile cx))⁻¹ cx :=
    stdNormalQuantile_hasDerivAt hcx.1 hcx.2
  have hquant :
      HasDerivAt (fun u : ℝ => stdNormalQuantile (borellJRegularizedCoord δ u))
        ((gaussianPDF01 (stdNormalQuantile cx))⁻¹ * s) x := by
    change HasDerivAt
      (stdNormalQuantile ∘ fun u : ℝ => borellJRegularizedCoord δ u)
        ((gaussianPDF01 (stdNormalQuantile cx))⁻¹ * s) x
    simpa [cx, s] using hquant_base.comp x hcoord
  have hnum :
      HasDerivAt
        (fun u : ℝ => stdNormalQuantile cy -
          ρ * stdNormalQuantile (borellJRegularizedCoord δ u))
        (-(ρ * ((gaussianPDF01 (stdNormalQuantile cx))⁻¹ * s))) x := by
    have hneg :
        HasDerivAt
          (-(fun u : ℝ => ρ * stdNormalQuantile (borellJRegularizedCoord δ u)))
          (-(ρ * ((gaussianPDF01 (stdNormalQuantile cx))⁻¹ * s))) x := by
      simpa [mul_assoc] using (hquant.const_mul ρ).neg
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      hneg.const_add (stdNormalQuantile cy)
  have hinner :
      HasDerivAt inner
        (-(ρ * ((gaussianPDF01 (stdNormalQuantile cx))⁻¹ * s)) / σ) x := by
    simpa [inner] using hnum.div_const σ
  have hformula :
      DifferentiableAt ℝ (fun u : ℝ => s * stdNormalCDF (inner u)) x :=
    (((stdNormalCDF_hasDerivAt (inner x)).comp x hinner).const_mul s).differentiableAt
  have hnear := eventually_borellJRegularizedCoord_interior hcx
  have heq :
      (fun u : ℝ =>
        oneCoordJx (fun s v : ℝ => borellJRegularized ρ δ s v) u y) =ᶠ[nhds x]
        (fun u : ℝ => s * stdNormalCDF (inner u)) := by
    filter_upwards [hnear] with u hu
    simpa [oneCoordJx, inner, s, cx, cy, σ] using
      (borellJRegularized_partial_x_formula_of_coord
        (ρ := ρ) (δ := δ) (x := u) (y := y) hρ_abs hu hcy)
  exact hformula.congr_of_eventuallyEq heq

theorem differentiableAt_borellJRegularized_oneCoordJy_ySection
    {ρ δ x y : ℝ}
    (hρ_abs : |ρ| < 1)
    (hcx :
      0 < borellJRegularizedCoord δ x ∧
        borellJRegularizedCoord δ x < 1)
    (hcy :
      0 < borellJRegularizedCoord δ y ∧
        borellJRegularizedCoord δ y < 1) :
    DifferentiableAt ℝ
      (fun v : ℝ =>
        oneCoordJy (fun s t : ℝ => borellJRegularized ρ δ s t) x v) y := by
  let s : ℝ := borellJRegularizedSlope δ
  let cx : ℝ := borellJRegularizedCoord δ x
  let cy : ℝ := borellJRegularizedCoord δ y
  let σ : ℝ := Real.sqrt (1 - ρ ^ (2 : ℕ))
  let inner : ℝ → ℝ :=
    fun v : ℝ =>
      (stdNormalQuantile cx - ρ * stdNormalQuantile (borellJRegularizedCoord δ v)) / σ
  have hcoord := borellJRegularizedCoord_hasDerivAt δ y
  have hquant_base :
      HasDerivAt stdNormalQuantile (gaussianPDF01 (stdNormalQuantile cy))⁻¹ cy :=
    stdNormalQuantile_hasDerivAt hcy.1 hcy.2
  have hquant :
      HasDerivAt (fun v : ℝ => stdNormalQuantile (borellJRegularizedCoord δ v))
        ((gaussianPDF01 (stdNormalQuantile cy))⁻¹ * s) y := by
    change HasDerivAt
      (stdNormalQuantile ∘ fun v : ℝ => borellJRegularizedCoord δ v)
        ((gaussianPDF01 (stdNormalQuantile cy))⁻¹ * s) y
    simpa [cy, s] using hquant_base.comp y hcoord
  have hnum :
      HasDerivAt
        (fun v : ℝ => stdNormalQuantile cx -
          ρ * stdNormalQuantile (borellJRegularizedCoord δ v))
        (-(ρ * ((gaussianPDF01 (stdNormalQuantile cy))⁻¹ * s))) y := by
    have hneg :
        HasDerivAt
          (-(fun v : ℝ => ρ * stdNormalQuantile (borellJRegularizedCoord δ v)))
          (-(ρ * ((gaussianPDF01 (stdNormalQuantile cy))⁻¹ * s))) y := by
      simpa [mul_assoc] using (hquant.const_mul ρ).neg
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      hneg.const_add (stdNormalQuantile cx)
  have hinner :
      HasDerivAt inner
        (-(ρ * ((gaussianPDF01 (stdNormalQuantile cy))⁻¹ * s)) / σ) y := by
    simpa [inner] using hnum.div_const σ
  have hformula :
      DifferentiableAt ℝ (fun v : ℝ => s * stdNormalCDF (inner v)) y :=
    (((stdNormalCDF_hasDerivAt (inner y)).comp y hinner).const_mul s).differentiableAt
  have hnear := eventually_borellJRegularizedCoord_interior hcy
  have heq :
      (fun v : ℝ =>
        oneCoordJy (fun s t : ℝ => borellJRegularized ρ δ s t) x v) =ᶠ[nhds y]
        (fun v : ℝ => s * stdNormalCDF (inner v)) := by
    filter_upwards [hnear] with v hv
    simpa [oneCoordJy, inner, s, cx, cy, σ] using
      (borellJRegularized_partial_y_formula_of_coord
        (ρ := ρ) (δ := δ) (x := x) (y := v) hρ_abs hcx hv)
  exact hformula.congr_of_eventuallyEq heq

theorem differentiableAt_borellJRegularized_oneCoordJx_ySection
    {ρ δ x y : ℝ}
    (hρ_abs : |ρ| < 1)
    (hcx :
      0 < borellJRegularizedCoord δ x ∧
        borellJRegularizedCoord δ x < 1)
    (hcy :
      0 < borellJRegularizedCoord δ y ∧
        borellJRegularizedCoord δ y < 1) :
    DifferentiableAt ℝ
      (fun v : ℝ =>
        oneCoordJx (fun s t : ℝ => borellJRegularized ρ δ s t) x v) y := by
  let s : ℝ := borellJRegularizedSlope δ
  let cx : ℝ := borellJRegularizedCoord δ x
  let cy : ℝ := borellJRegularizedCoord δ y
  let σ : ℝ := Real.sqrt (1 - ρ ^ (2 : ℕ))
  let inner : ℝ → ℝ :=
    fun v : ℝ =>
      (stdNormalQuantile (borellJRegularizedCoord δ v) -
          ρ * stdNormalQuantile cx) / σ
  have hcoord := borellJRegularizedCoord_hasDerivAt δ y
  have hquant_base :
      HasDerivAt stdNormalQuantile (gaussianPDF01 (stdNormalQuantile cy))⁻¹ cy :=
    stdNormalQuantile_hasDerivAt hcy.1 hcy.2
  have hquant :
      HasDerivAt (fun v : ℝ => stdNormalQuantile (borellJRegularizedCoord δ v))
        ((gaussianPDF01 (stdNormalQuantile cy))⁻¹ * s) y := by
    change HasDerivAt
      (stdNormalQuantile ∘ fun v : ℝ => borellJRegularizedCoord δ v)
        ((gaussianPDF01 (stdNormalQuantile cy))⁻¹ * s) y
    simpa [cy, s] using hquant_base.comp y hcoord
  have hinner :
      HasDerivAt inner
        (((gaussianPDF01 (stdNormalQuantile cy))⁻¹ * s) / σ) y := by
    simpa [inner] using (hquant.sub_const (ρ * stdNormalQuantile cx)).div_const σ
  have hformula :
      DifferentiableAt ℝ (fun v : ℝ => s * stdNormalCDF (inner v)) y :=
    (((stdNormalCDF_hasDerivAt (inner y)).comp y hinner).const_mul s).differentiableAt
  have hnear := eventually_borellJRegularizedCoord_interior hcy
  have heq :
      (fun v : ℝ =>
        oneCoordJx (fun s t : ℝ => borellJRegularized ρ δ s t) x v) =ᶠ[nhds y]
        (fun v : ℝ => s * stdNormalCDF (inner v)) := by
    filter_upwards [hnear] with v hv
    simpa [oneCoordJx, inner, s, cx, cy, σ] using
      (borellJRegularized_partial_x_formula_of_coord
        (ρ := ρ) (δ := δ) (x := x) (y := v) hρ_abs hcx hv)
  exact hformula.congr_of_eventuallyEq heq

theorem regularizedBorell_mixedSecondDifference_le_of_compactDerivativeControls
    {ρ δ C₃ c₀ x y a b : ℝ}
    (hcontrol : RegularizedBorellCompactDerivativeControls ρ δ C₃ c₀)
    (hρ_abs : |ρ| < 1)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hxa : x + a ∈ Set.Icc (0 : ℝ) 1)
    (hyb : y + b ∈ Set.Icc (0 : ℝ) 1) :
    mixedSecondDifference
        (fun u v : ℝ => borellJRegularized ρ δ u v) x y a b
      ≤
    borellJRegularizedMixedXY ρ δ x y * (a * b) +
      C₃ * (|a| ^ (2 : ℕ) * |b| + |a| * |b| ^ (2 : ℕ)) := by
  let J : ℝ → ℝ → ℝ := fun u v : ℝ => borellJRegularized ρ δ u v
  let G : ℝ → ℝ := fun u : ℝ => J u (y + b) - J u y
  let dX : ℝ → ℝ := fun u : ℝ => oneCoordJx J u (y + b) - oneCoordJx J u y
  have hC₃_nonneg : 0 ≤ C₃ := le_of_lt hcontrol.C3_pos
  have hGdiff :
      ∀ w : ℝ, w ∈ Set.uIcc x (x + a) → DifferentiableAt ℝ G w := by
    intro w hw
    have hw_unit : w ∈ Set.Icc (0 : ℝ) 1 :=
      Set.uIcc_subset_Icc hx hxa hw
    have hplus := differentiableAt_borellJRegularized_xSection
      (ρ := ρ) (δ := δ) (x := w) (y := y + b) hρ_abs
      (borellJRegularizedCoord_interior ⟨hw_unit.1, hw_unit.2⟩ hδ_pos hδ_lt)
      (borellJRegularizedCoord_interior ⟨hyb.1, hyb.2⟩ hδ_pos hδ_lt)
    have hbase := differentiableAt_borellJRegularized_xSection
      (ρ := ρ) (δ := δ) (x := w) (y := y) hρ_abs
      (borellJRegularizedCoord_interior ⟨hw_unit.1, hw_unit.2⟩ hδ_pos hδ_lt)
      (borellJRegularizedCoord_interior ⟨hy.1, hy.2⟩ hδ_pos hδ_lt)
    have hG_fun : G = ((fun u : ℝ => J u (y + b)) - fun u : ℝ => J u y) := by
      funext u
      simp [G]
    rw [hG_fun]
    exact hplus.sub hbase
  have hGderiv :
      ∀ w : ℝ, w ∈ Set.uIcc x (x + a) → deriv G w = dX w := by
    intro w hw
    have hw_unit : w ∈ Set.Icc (0 : ℝ) 1 :=
      Set.uIcc_subset_Icc hx hxa hw
    have hplus := differentiableAt_borellJRegularized_xSection
      (ρ := ρ) (δ := δ) (x := w) (y := y + b) hρ_abs
      (borellJRegularizedCoord_interior ⟨hw_unit.1, hw_unit.2⟩ hδ_pos hδ_lt)
      (borellJRegularizedCoord_interior ⟨hyb.1, hyb.2⟩ hδ_pos hδ_lt)
    have hbase := differentiableAt_borellJRegularized_xSection
      (ρ := ρ) (δ := δ) (x := w) (y := y) hρ_abs
      (borellJRegularizedCoord_interior ⟨hw_unit.1, hw_unit.2⟩ hδ_pos hδ_lt)
      (borellJRegularizedCoord_interior ⟨hy.1, hy.2⟩ hδ_pos hδ_lt)
    have hG_fun : G = ((fun u : ℝ => J u (y + b)) - fun u : ℝ => J u y) := by
      funext u
      simp [G]
    rw [hG_fun]
    simpa [dX, J, oneCoordJx] using (hplus.hasDerivAt.sub hbase.hasDerivAt).deriv
  have hdXdiffAt :
      ∀ w : ℝ, w ∈ Set.uIcc x (x + a) → DifferentiableAt ℝ dX w := by
    intro w hw
    have hw_unit : w ∈ Set.Icc (0 : ℝ) 1 :=
      Set.uIcc_subset_Icc hx hxa hw
    have hplus := differentiableAt_borellJRegularized_oneCoordJx_xSection
      (ρ := ρ) (δ := δ) (x := w) (y := y + b) hρ_abs
      (borellJRegularizedCoord_interior ⟨hw_unit.1, hw_unit.2⟩ hδ_pos hδ_lt)
      (borellJRegularizedCoord_interior ⟨hyb.1, hyb.2⟩ hδ_pos hδ_lt)
    have hbase := differentiableAt_borellJRegularized_oneCoordJx_xSection
      (ρ := ρ) (δ := δ) (x := w) (y := y) hρ_abs
      (borellJRegularizedCoord_interior ⟨hw_unit.1, hw_unit.2⟩ hδ_pos hδ_lt)
      (borellJRegularizedCoord_interior ⟨hy.1, hy.2⟩ hδ_pos hδ_lt)
    have hdX_fun :
        dX = ((fun u : ℝ => oneCoordJx J u (y + b)) - fun u : ℝ => oneCoordJx J u y) := by
      funext u
      simp [dX]
    rw [hdX_fun]
    exact hplus.sub hbase
  have hdXderiv :
      ∀ w : ℝ, w ∈ Set.uIcc x (x + a) →
        deriv dX w =
          oneCoordJxx J w (y + b) - oneCoordJxx J w y := by
    intro w hw
    have hw_unit : w ∈ Set.Icc (0 : ℝ) 1 :=
      Set.uIcc_subset_Icc hx hxa hw
    have hplus := differentiableAt_borellJRegularized_oneCoordJx_xSection
      (ρ := ρ) (δ := δ) (x := w) (y := y + b) hρ_abs
      (borellJRegularizedCoord_interior ⟨hw_unit.1, hw_unit.2⟩ hδ_pos hδ_lt)
      (borellJRegularizedCoord_interior ⟨hyb.1, hyb.2⟩ hδ_pos hδ_lt)
    have hbase := differentiableAt_borellJRegularized_oneCoordJx_xSection
      (ρ := ρ) (δ := δ) (x := w) (y := y) hρ_abs
      (borellJRegularizedCoord_interior ⟨hw_unit.1, hw_unit.2⟩ hδ_pos hδ_lt)
      (borellJRegularizedCoord_interior ⟨hy.1, hy.2⟩ hδ_pos hδ_lt)
    have hdX_fun :
        dX = ((fun u : ℝ => oneCoordJx J u (y + b)) - fun u : ℝ => oneCoordJx J u y) := by
      funext u
      simp [dX]
    rw [hdX_fun]
    simpa [oneCoordJx, oneCoordJxx, iteratedDeriv_two_eq_deriv_deriv] using
      (hplus.hasDerivAt.sub hbase.hasDerivAt).deriv
  have hdX_cont : ContinuousOn dX (Set.uIcc x (x + a)) := by
    intro w hw
    exact (hdXdiffAt w hw).continuousAt.continuousWithinAt
  have hdX_diff : DifferentiableOn ℝ dX (interior (Set.uIcc x (x + a))) := by
    intro w hw
    exact (hdXdiffAt w (interior_subset hw)).differentiableWithinAt
  have hdX_deriv_bound :
      ∀ w : ℝ, w ∈ interior (Set.uIcc x (x + a)) →
        |deriv dX w| ≤ C₃ * |b| := by
    intro w hw
    have hwseg : w ∈ Set.uIcc x (x + a) := interior_subset hw
    have hw_unit : w ∈ Set.Icc (0 : ℝ) 1 :=
      Set.uIcc_subset_Icc hx hxa hwseg
    rw [hdXderiv w hwseg]
    have h :=
      hcontrol.oneCoordJxx_lipschitz_unitSquare
        (ρ := ρ) (δ := δ) (C₃ := C₃) (c₀ := c₀)
        hρ_abs hδ_pos hδ_lt hw_unit hw_unit hy hyb
    simpa [J, add_sub_cancel_left, zero_add] using h
  have hdX_lip :
      ∀ w : ℝ, w ∈ Set.uIcc x (x + a) →
        |dX w - dX x| ≤ C₃ * |b| * |w - x| := by
    intro w hw
    have h :=
      abs_sub_le_of_deriv_abs_le_on_convex
        (D := Set.uIcc x (x + a)) (f := dX) (x := x) (y := w)
        (M := C₃ * |b|)
        (convex_uIcc x (x + a))
        hdX_cont hdX_diff hdX_deriv_bound
        Set.left_mem_uIcc hw
    simpa [mul_assoc] using h
  have hG_lip :
      ∀ w : ℝ, w ∈ Set.uIcc x (x + a) →
        |deriv G w - deriv G x| ≤ C₃ * |b| * |w - x| := by
    intro w hw
    have hxseg : x ∈ Set.uIcc x (x + a) := Set.left_mem_uIcc
    rw [hGderiv w hw, hGderiv x hxseg]
    exact hdX_lip w hw
  have hGrem :=
    linearDerivativeRemainder_abs_le_of_deriv_lipschitz_on_segment
      (d := G) (x := x) (z := x + a) (M := C₃ * |b|)
      (mul_nonneg hC₃_nonneg (abs_nonneg b)) hGdiff hG_lip
  have hinc :
      mixedSecondDifference J x y a b
        ≤ deriv G x * a + C₃ * |b| * |a| ^ (2 : ℕ) := by
    have hle :
        G (x + a) - G x - deriv G x * a
          ≤ C₃ * |b| * |a| ^ (2 : ℕ) := by
      have hupper := (le_abs_self _).trans hGrem
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc, mul_assoc] using hupper
    have hmixed :
        mixedSecondDifference J x y a b = G (x + a) - G x := by
      simp [mixedSecondDifference, G, J]
      ring
    rw [hmixed]
    linarith
  let dY : ℝ → ℝ := fun v : ℝ => oneCoordJx J x v
  have hdYdiff :
      ∀ v : ℝ, v ∈ Set.uIcc y (y + b) → DifferentiableAt ℝ dY v := by
    intro v hv
    have hv_unit : v ∈ Set.Icc (0 : ℝ) 1 :=
      Set.uIcc_subset_Icc hy hyb hv
    simpa [dY, J] using
      differentiableAt_borellJRegularized_oneCoordJx_ySection
        (ρ := ρ) (δ := δ) (x := x) (y := v) hρ_abs
        (borellJRegularizedCoord_interior ⟨hx.1, hx.2⟩ hδ_pos hδ_lt)
        (borellJRegularizedCoord_interior ⟨hv_unit.1, hv_unit.2⟩ hδ_pos hδ_lt)
  have hdYderiv :
      ∀ v : ℝ, v ∈ Set.uIcc y (y + b) →
        deriv dY v = borellJRegularizedMixedXY ρ δ x v := by
    intro v hv
    have hv_unit : v ∈ Set.Icc (0 : ℝ) 1 :=
      Set.uIcc_subset_Icc hy hyb hv
    have h :=
      borellJRegularizedMixedXY_eq_deriv_of_coord
        (ρ := ρ) (δ := δ) (x := x) (y := v) hρ_abs
        (borellJRegularizedCoord_interior ⟨hx.1, hx.2⟩ hδ_pos hδ_lt)
        (borellJRegularizedCoord_interior ⟨hv_unit.1, hv_unit.2⟩ hδ_pos hδ_lt)
    simpa [dY, J, oneCoordJx] using h.symm
  have hdY_lip :
      ∀ v : ℝ, v ∈ Set.uIcc y (y + b) →
        |deriv dY v - deriv dY y| ≤ C₃ * |v - y| := by
    intro v hv
    have hv_unit : v ∈ Set.Icc (0 : ℝ) 1 :=
      Set.uIcc_subset_Icc hy hyb hv
    rw [hdYderiv v hv, hdYderiv y Set.left_mem_uIcc]
    have h :=
      hcontrol.mixedXY_lipschitz_unitSquare
        (ρ := ρ) (δ := δ) (C₃ := C₃) (c₀ := c₀)
        hδ_pos hδ_lt hx hx hy hv_unit
    simpa [sub_self, zero_add] using h
  have hdYrem :=
    linearDerivativeRemainder_abs_le_of_deriv_lipschitz_on_segment
      (d := dY) (x := y) (z := y + b) (M := C₃)
      hC₃_nonneg hdYdiff hdY_lip
  have hder :
      |deriv G x - borellJRegularizedMixedXY ρ δ x y * b|
        ≤ C₃ * |b| ^ (2 : ℕ) := by
    have hxseg : x ∈ Set.uIcc x (x + a) := Set.left_mem_uIcc
    have hGx : deriv G x = dY (y + b) - dY y := by
      simpa [dX, dY, J] using hGderiv x hxseg
    have hdy : deriv dY y = borellJRegularizedMixedXY ρ δ x y := by
      exact hdYderiv y Set.left_mem_uIcc
    rw [hGx, ← hdy]
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hdYrem
  have herr :
      (deriv G x - borellJRegularizedMixedXY ρ δ x y * b) * a
        ≤ C₃ * |b| ^ (2 : ℕ) * |a| := by
    calc
      (deriv G x - borellJRegularizedMixedXY ρ δ x y * b) * a
          ≤ |deriv G x - borellJRegularizedMixedXY ρ δ x y * b| * |a| :=
        mul_le_abs_mul_abs _ _
      _ ≤ C₃ * |b| ^ (2 : ℕ) * |a| :=
        mul_le_mul_of_nonneg_right hder (abs_nonneg a)
  have hlinear :
      deriv G x * a
        ≤ borellJRegularizedMixedXY ρ δ x y * (a * b) +
          C₃ * |a| * |b| ^ (2 : ℕ) := by
    have hdecomp :
        deriv G x * a =
          borellJRegularizedMixedXY ρ δ x y * (a * b) +
            (deriv G x - borellJRegularizedMixedXY ρ δ x y * b) * a := by
      ring
    calc
      deriv G x * a =
          borellJRegularizedMixedXY ρ δ x y * (a * b) +
            (deriv G x - borellJRegularizedMixedXY ρ δ x y * b) * a := hdecomp
      _ ≤ borellJRegularizedMixedXY ρ δ x y * (a * b) +
            C₃ * |b| ^ (2 : ℕ) * |a| := by
        linarith
      _ = borellJRegularizedMixedXY ρ δ x y * (a * b) +
            C₃ * |a| * |b| ^ (2 : ℕ) := by
        ring
  calc
    mixedSecondDifference J x y a b
        ≤ deriv G x * a + C₃ * |b| * |a| ^ (2 : ℕ) := hinc
    _ ≤ (borellJRegularizedMixedXY ρ δ x y * (a * b) +
          C₃ * |a| * |b| ^ (2 : ℕ)) +
          C₃ * |b| * |a| ^ (2 : ℕ) := by
      linarith
    _ = borellJRegularizedMixedXY ρ δ x y * (a * b) +
          C₃ * (|a| ^ (2 : ℕ) * |b| + |a| * |b| ^ (2 : ℕ)) := by
      ring

theorem regularizedBorellCompactPointwiseCalculus :
    RegularizedBorellCompactPointwiseCalculus := by
  intro ρ δ C₃ c₀ hρ hδ_pos hδ_lt hcontrol
  have hρ_abs : |ρ| < 1 := by
    rw [abs_of_pos hρ.1]
    exact hρ.2
  refine
    { C3_pos := hcontrol.C3_pos
      c0_pos := hcontrol.c0_pos
      controls := ?_ }
  intro x y hx hy
  let J : ℝ → ℝ → ℝ := fun u v : ℝ => borellJRegularized ρ δ u v
  have hφx :
      ∀ w : ℝ, w ∈ Set.uIcc x (x + (0 : ℝ)) →
        DifferentiableAt ℝ (fun z : ℝ => borellJRegularized ρ δ z y) w := by
    intro w hw
    have hw_unit : w ∈ Set.Icc (0 : ℝ) 1 := by
      have hsub : Set.uIcc x (x + (0 : ℝ)) ⊆ Set.Icc (0 : ℝ) 1 :=
        Set.uIcc_subset_Icc hx (by simpa using hx)
      exact hsub hw
    exact differentiableAt_borellJRegularized_xSection hρ_abs
      (borellJRegularizedCoord_interior ⟨hw_unit.1, hw_unit.2⟩ hδ_pos hδ_lt)
      (borellJRegularizedCoord_interior ⟨hy.1, hy.2⟩ hδ_pos hδ_lt)
  refine
    { pureTaylorX := ?_
      pureTaylorY := ?_
      pureConcaveX := ?_
      pureConcaveY := ?_
      mixedPoint := ?_ }
  · intro a hxa
    have hdiff :
        ∀ w : ℝ, w ∈ Set.uIcc x (x + a) →
          DifferentiableAt ℝ (fun z : ℝ => borellJRegularized ρ δ z y) w := by
      intro w hw
      have hw_unit : w ∈ Set.Icc (0 : ℝ) 1 :=
        Set.uIcc_subset_Icc hx hxa hw
      exact differentiableAt_borellJRegularized_xSection hρ_abs
        (borellJRegularizedCoord_interior ⟨hw_unit.1, hw_unit.2⟩ hδ_pos hδ_lt)
        (borellJRegularizedCoord_interior ⟨hy.1, hy.2⟩ hδ_pos hδ_lt)
    have hderivdiff :
        ∀ w : ℝ, w ∈ Set.uIcc x (x + a) →
          DifferentiableAt ℝ
            (fun s : ℝ =>
              deriv (fun z : ℝ => borellJRegularized ρ δ z y) s) w := by
      intro w hw
      have hw_unit : w ∈ Set.Icc (0 : ℝ) 1 :=
        Set.uIcc_subset_Icc hx hxa hw
      simpa [oneCoordJx] using
        differentiableAt_borellJRegularized_oneCoordJx_xSection
          (ρ := ρ) (δ := δ) (x := w) (y := y) hρ_abs
          (borellJRegularizedCoord_interior ⟨hw_unit.1, hw_unit.2⟩ hδ_pos hδ_lt)
          (borellJRegularizedCoord_interior ⟨hy.1, hy.2⟩ hδ_pos hδ_lt)
    have hlip :
        ∀ w : ℝ, w ∈ Set.uIcc x (x + a) →
          |deriv (fun s : ℝ => deriv (fun z : ℝ => borellJRegularized ρ δ z y) s) w -
              deriv (fun s : ℝ => deriv (fun z : ℝ => borellJRegularized ρ δ z y) s) x|
            ≤ C₃ * |w - x| := by
      intro w hw
      have hw_unit : w ∈ Set.Icc (0 : ℝ) 1 :=
        Set.uIcc_subset_Icc hx hxa hw
      have h :=
        hcontrol.oneCoordJxx_lipschitz_unitSquare
          (ρ := ρ) (δ := δ) (C₃ := C₃) (c₀ := c₀)
          hρ_abs hδ_pos hδ_lt hx hw_unit hy hy
      simpa [oneCoordJxx, iteratedDeriv_two_eq_deriv_deriv] using h
    have htaylor :=
      secondOrderTaylor_le_of_deriv_lipschitz_on_segment
        (φ := fun z : ℝ => borellJRegularized ρ δ z y)
        (x := x) (t := x + a) (M := C₃)
        (le_of_lt hcontrol.C3_pos) hdiff hderivdiff hlip
    simpa [J, sub_eq_add_neg, oneCoordJx, oneCoordJxx,
      iteratedDeriv_two_eq_deriv_deriv] using htaylor
  · intro b hyb
    have hdiff :
        ∀ w : ℝ, w ∈ Set.uIcc y (y + b) →
          DifferentiableAt ℝ (fun z : ℝ => borellJRegularized ρ δ x z) w := by
      intro w hw
      have hw_unit : w ∈ Set.Icc (0 : ℝ) 1 :=
        Set.uIcc_subset_Icc hy hyb hw
      exact differentiableAt_borellJRegularized_ySection hρ_abs
        (borellJRegularizedCoord_interior ⟨hx.1, hx.2⟩ hδ_pos hδ_lt)
        (borellJRegularizedCoord_interior ⟨hw_unit.1, hw_unit.2⟩ hδ_pos hδ_lt)
    have hderivdiff :
        ∀ w : ℝ, w ∈ Set.uIcc y (y + b) →
          DifferentiableAt ℝ
            (fun s : ℝ =>
              deriv (fun z : ℝ => borellJRegularized ρ δ x z) s) w := by
      intro w hw
      have hw_unit : w ∈ Set.Icc (0 : ℝ) 1 :=
        Set.uIcc_subset_Icc hy hyb hw
      simpa [oneCoordJy] using
        differentiableAt_borellJRegularized_oneCoordJy_ySection
          (ρ := ρ) (δ := δ) (x := x) (y := w) hρ_abs
          (borellJRegularizedCoord_interior ⟨hx.1, hx.2⟩ hδ_pos hδ_lt)
          (borellJRegularizedCoord_interior ⟨hw_unit.1, hw_unit.2⟩ hδ_pos hδ_lt)
    have hlip :
        ∀ w : ℝ, w ∈ Set.uIcc y (y + b) →
          |deriv (fun s : ℝ => deriv (fun z : ℝ => borellJRegularized ρ δ x z) s) w -
              deriv (fun s : ℝ => deriv (fun z : ℝ => borellJRegularized ρ δ x z) s) y|
            ≤ C₃ * |w - y| := by
      intro w hw
      have hw_unit : w ∈ Set.Icc (0 : ℝ) 1 :=
        Set.uIcc_subset_Icc hy hyb hw
      have h :=
        hcontrol.oneCoordJyy_lipschitz_unitSquare
          (ρ := ρ) (δ := δ) (C₃ := C₃) (c₀ := c₀)
          hρ_abs hδ_pos hδ_lt hx hx hy hw_unit
      simpa [oneCoordJyy, iteratedDeriv_two_eq_deriv_deriv] using h
    have htaylor :=
      secondOrderTaylor_le_of_deriv_lipschitz_on_segment
        (φ := fun z : ℝ => borellJRegularized ρ δ x z)
        (x := y) (t := y + b) (M := C₃)
        (le_of_lt hcontrol.C3_pos) hdiff hderivdiff hlip
    simpa [J, sub_eq_add_neg, oneCoordJy, oneCoordJyy,
      iteratedDeriv_two_eq_deriv_deriv] using htaylor
  · intro a hxa
    have hdiff :
        ∀ w : ℝ, w ∈ Set.uIcc x (x + a) →
          DifferentiableAt ℝ (fun z : ℝ => borellJRegularized ρ δ z y) w := by
      intro w hw
      have hw_unit : w ∈ Set.Icc (0 : ℝ) 1 :=
        Set.uIcc_subset_Icc hx hxa hw
      exact differentiableAt_borellJRegularized_xSection hρ_abs
        (borellJRegularizedCoord_interior ⟨hw_unit.1, hw_unit.2⟩ hδ_pos hδ_lt)
        (borellJRegularizedCoord_interior ⟨hy.1, hy.2⟩ hδ_pos hδ_lt)
    have hderivdiff :
        ∀ w : ℝ, w ∈ Set.uIcc x (x + a) →
          DifferentiableAt ℝ
            (fun s : ℝ =>
              deriv (fun z : ℝ => borellJRegularized ρ δ z y) s) w := by
      intro w hw
      have hw_unit : w ∈ Set.Icc (0 : ℝ) 1 :=
        Set.uIcc_subset_Icc hx hxa hw
      simpa [oneCoordJx] using
        differentiableAt_borellJRegularized_oneCoordJx_xSection
          (ρ := ρ) (δ := δ) (x := w) (y := y) hρ_abs
          (borellJRegularizedCoord_interior ⟨hw_unit.1, hw_unit.2⟩ hδ_pos hδ_lt)
          (borellJRegularizedCoord_interior ⟨hy.1, hy.2⟩ hδ_pos hδ_lt)
    have hupper :
        ∀ w : ℝ, w ∈ Set.uIcc x (x + a) →
          deriv (fun s : ℝ => deriv (fun z : ℝ => borellJRegularized ρ δ z y) s) w
            ≤ -c₀ := by
      intro w hw
      have hw_unit : w ∈ Set.Icc (0 : ℝ) 1 :=
        Set.uIcc_subset_Icc hx hxa hw
      simpa [oneCoordJxx, iteratedDeriv_two_eq_deriv_deriv] using
        hcontrol.strongX w y hw_unit hy
    have hconc :=
      strongConcavityPointwise_le_of_secondDeriv_upper_on_segment
        (φ := fun z : ℝ => borellJRegularized ρ δ z y)
        (x := x) (t := x + a) (c := c₀)
        hdiff hderivdiff hupper
    simpa [J, sub_eq_add_neg, oneCoordJx] using hconc
  · intro b hyb
    have hdiff :
        ∀ w : ℝ, w ∈ Set.uIcc y (y + b) →
          DifferentiableAt ℝ (fun z : ℝ => borellJRegularized ρ δ x z) w := by
      intro w hw
      have hw_unit : w ∈ Set.Icc (0 : ℝ) 1 :=
        Set.uIcc_subset_Icc hy hyb hw
      exact differentiableAt_borellJRegularized_ySection hρ_abs
        (borellJRegularizedCoord_interior ⟨hx.1, hx.2⟩ hδ_pos hδ_lt)
        (borellJRegularizedCoord_interior ⟨hw_unit.1, hw_unit.2⟩ hδ_pos hδ_lt)
    have hderivdiff :
        ∀ w : ℝ, w ∈ Set.uIcc y (y + b) →
          DifferentiableAt ℝ
            (fun s : ℝ =>
              deriv (fun z : ℝ => borellJRegularized ρ δ x z) s) w := by
      intro w hw
      have hw_unit : w ∈ Set.Icc (0 : ℝ) 1 :=
        Set.uIcc_subset_Icc hy hyb hw
      simpa [oneCoordJy] using
        differentiableAt_borellJRegularized_oneCoordJy_ySection
          (ρ := ρ) (δ := δ) (x := x) (y := w) hρ_abs
          (borellJRegularizedCoord_interior ⟨hx.1, hx.2⟩ hδ_pos hδ_lt)
          (borellJRegularizedCoord_interior ⟨hw_unit.1, hw_unit.2⟩ hδ_pos hδ_lt)
    have hupper :
        ∀ w : ℝ, w ∈ Set.uIcc y (y + b) →
          deriv (fun s : ℝ => deriv (fun z : ℝ => borellJRegularized ρ δ x z) s) w
            ≤ -c₀ := by
      intro w hw
      have hw_unit : w ∈ Set.Icc (0 : ℝ) 1 :=
        Set.uIcc_subset_Icc hy hyb hw
      simpa [oneCoordJyy, iteratedDeriv_two_eq_deriv_deriv] using
        hcontrol.strongY x w hx hw_unit
    have hconc :=
      strongConcavityPointwise_le_of_secondDeriv_upper_on_segment
        (φ := fun z : ℝ => borellJRegularized ρ δ x z)
        (x := y) (t := y + b) (c := c₀)
        hdiff hderivdiff hupper
    simpa [J, sub_eq_add_neg, oneCoordJy] using hconc
  · intro a b hxa hyb
    simpa [J] using
      regularizedBorell_mixedSecondDifference_le_of_compactDerivativeControls
        (ρ := ρ) (δ := δ) (C₃ := C₃) (c₀ := c₀)
        (x := x) (y := y) (a := a) (b := b)
        hcontrol hρ_abs hδ_pos hδ_lt hx hy hxa hyb

end

end UniqueGames.ConstantRegime
