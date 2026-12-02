import Gaussian.RobustBorell.Section6.SymmDiffSharpCore
import Gaussian.RobustBorell.Section6.SymmDiffSharpPointwise

/-!
# The sharp Section 6 symmetric-difference bound from per-level Poincaré-type inequalities

The per-level Poincaré-type inequality for the strict superlevel sets of `f` and halfspaces
`B = {x | ⟪a, x⟫ ≥ b}`,

`γ({f > u} △ B) ≤ (1/(1-ρ)) · |∫ 1_{f>u} div_γ F dγ|`,

with `F` a Gaussian test field (`gaussianBoundaryFunctional`), is stated pointwise in `u ∈ (0,1]`
(`PerLevelPoincareGMTBoundaryFunctional`), for almost every `u`
(`PerLevelPoincareGMTBoundaryFunctionalAE`), and with a field depending on the halfspace
(`PerLevelPoincareGMTBoundaryFunctionalAEExistsField`). From each form, together with the
bound `E‖∇f‖ ≤ (1 - ρ) * section6Eta²` and the coarea formula, this file derives
`Section6SharpSymmDiffConclusion` (Section 6 of Mossel–Neeman, *Robust optimality of Gaussian
noise stability*). The boundary term is at most the Gaussian perimeter of `{f > u}`, whose
integral over `u ∈ (0,1]` is at most `E‖∇f‖`.

For `[0,1]`-valued `f` the pointwise forms fail at the level `u = 1`: there `{f > 1} = ∅`, the
boundary term vanishes, and the inequality for `B = ℝⁿ` (`a = 0`, `b = 0`) reads `1 ≤ 0`. The
theorems below that assume a pointwise form for all `u ∈ (0,1]` together with `0 ≤ f ≤ 1` are
therefore vacuous.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

noncomputable section

/-- The function `u ↦ |∫ 1_{f>u} div_γ F dγ|`: the absolute boundary functional of the strict
superlevel set `{f > u}` against the test field `F`. -/
def section6PerLevelEnergyGMT
    (f : (Fin n → ℝ) → ℝ)
    (F : GaussianTestField n) (u : ℝ) : ℝ :=
  |gaussianBoundaryFunctional (n := n)
      (A := Gaussian.superlevelSet (n := n) f u)
      (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|

lemma section6PerLevelEnergyGMT_nonneg
    (f : (Fin n → ℝ) → ℝ)
    (F : GaussianTestField n) (u : ℝ) :
    0 ≤ section6PerLevelEnergyGMT (n := n) f F u := by
  simp [section6PerLevelEnergyGMT]

/-- The per-level Poincaré-type inequality with test field `F`: for every halfspace
`B = {x | ⟪a, x⟫ ≥ b}` and every level `u ∈ (0,1]`,
`γ({f > u} △ B) ≤ (1/(1-ρ)) · |∫ 1_{f>u} div_γ F dγ|`. For `[0,1]`-valued `f` it is false
(take `u = 1` and `B = ℝⁿ`). -/
def PerLevelPoincareGMTBoundaryFunctional
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ)
    (F : GaussianTestField n) : Prop :=
  ∀ a : Fin n → ℝ, ∀ b : ℝ, ∀ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 →
    gaussianMeasure' n
      (symmDiff (Gaussian.superlevelSet (n := n) f u)
        ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ≤
      (1 / (1 - ρ)) *
        |gaussianBoundaryFunctional (n := n)
            (A := Gaussian.superlevelSet (n := n) f u)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|

/--
The per-level Poincaré-type inequality of `PerLevelPoincareGMTBoundaryFunctional`, required only for
almost every level `u ∈ (0,1]`, for every halfspace.
-/
def PerLevelPoincareGMTBoundaryFunctionalAE
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ)
    (F : GaussianTestField n) : Prop :=
  ∀ a : Fin n → ℝ, ∀ b : ℝ,
    (fun u : ℝ =>
      gaussianMeasure' n
        (symmDiff (Gaussian.superlevelSet (n := n) f u)
          ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
    (fun u : ℝ =>
      (1 / (1 - ρ)) *
        |gaussianBoundaryFunctional (n := n)
            (A := Gaussian.superlevelSet (n := n) f u)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|)

/--
The almost-every-level Poincaré-type inequality of `PerLevelPoincareGMTBoundaryFunctionalAE`, with
the test field `F` allowed to depend on the halfspace `(a, b)`.
-/
def PerLevelPoincareGMTBoundaryFunctionalAEExistsField
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ) : Prop :=
  ∀ a : Fin n → ℝ, ∀ b : ℝ,
    ∃ F : GaussianTestField n,
      (fun u : ℝ =>
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
      (fun u : ℝ =>
        (1 / (1 - ρ)) *
          |gaussianBoundaryFunctional (n := n)
              (A := Gaussian.superlevelSet (n := n) f u)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|)

lemma perLevelPoincareGMTBoundaryFunctionalAE_of_pointwise
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ)
    (F : GaussianTestField n)
    (hpoint :
      PerLevelPoincareGMTBoundaryFunctional (n := n) f ρ F) :
    PerLevelPoincareGMTBoundaryFunctionalAE (n := n) f ρ F := by
  intro a b
  exact section6_ae_of_pointwise_Ioc
    (lhs := fun u : ℝ =>
      gaussianMeasure' n
        (symmDiff (Gaussian.superlevelSet (n := n) f u)
          ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))))
    (rhs := fun u : ℝ =>
      (1 / (1 - ρ)) *
        |gaussianBoundaryFunctional (n := n)
            (A := Gaussian.superlevelSet (n := n) f u)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|)
    (hpoint := fun u hu => hpoint a b u hu)

/--
If `γ(A △ B) ≤ (1/(1-ρ)) · |∫ 1_A div_γ F dγ|` for all measurable `A` and all `B`, then
`PerLevelPoincareGMTBoundaryFunctionalAE f ρ F` holds for measurable `f`. The hypothesis is false
(take `A = ∅`, `B = ℝⁿ`; see `not_setLevelPoincareGMTBoundaryFunctional`).
-/
theorem perLevelPoincareGMTBoundaryFunctionalAE_of_setLevelPoincare
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ)
    (F : GaussianTestField n)
    (hf_meas : Measurable f)
    (hset_poincare :
      ∀ A : Set (Fin n → ℝ), ∀ B : Set (Fin n → ℝ),
        MeasurableSet A →
          gaussianMeasure' n (symmDiff A B) ≤
            (1 / (1 - ρ)) *
              |gaussianBoundaryFunctional (n := n) (A := A)
                  (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|) :
    PerLevelPoincareGMTBoundaryFunctionalAE (n := n) f ρ F := by
  intro a b
  refine (MeasureTheory.ae_restrict_iff' (s := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc).2 ?_
  refine Filter.Eventually.of_forall ?_
  intro u hu
  have hA_meas : MeasurableSet (Gaussian.superlevelSet (n := n) f u) :=
    measurableSet_superlevelSet (n := n) hf_meas u
  exact hset_poincare
    (Gaussian.superlevelSet (n := n) f u)
    ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))
    hA_meas

/-- A per-level bound by the boundary functional, restated with `section6PerLevelEnergyGMT`. -/
lemma section6_symmDiff_to_energyGMT_pointwise_of_boundaryFunctional_bound
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ)
    (a : Fin n → ℝ) (b : ℝ)
    (F : GaussianTestField n)
    (u : ℝ)
    (hbound :
      gaussianMeasure' n
        (symmDiff (Gaussian.superlevelSet (n := n) f u)
          ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ≤
        (1 / (1 - ρ)) *
          |gaussianBoundaryFunctional (n := n)
              (A := Gaussian.superlevelSet (n := n) f u)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|) :
    gaussianMeasure' n
      (symmDiff (Gaussian.superlevelSet (n := n) f u)
        ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ≤
      (1 / (1 - ρ)) * section6PerLevelEnergyGMT (n := n) f F u := by
  simpa [section6PerLevelEnergyGMT] using hbound

/-- `section6PerLevelEnergyGMT f F u ≤ Per_γ({f > u})` when the perimeter is finite. -/
lemma section6_energyGMT_le_perimeter_pointwise
    (f : (Fin n → ℝ) → ℝ)
    (F : GaussianTestField n)
    (u : ℝ)
    (hfin :
      gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u) ≠ ⊤) :
    section6PerLevelEnergyGMT (n := n) f F u ≤
      (gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)).toReal := by
  simpa [section6PerLevelEnergyGMT] using
    (abs_gaussianBoundaryFunctional_le_gaussianPerimeter_toReal
      (n := n) (A := Gaussian.superlevelSet (n := n) f u) (F := F) hfin)

/-- `section6PerLevelEnergyGMT f F u ≤ Per_γ({f > u})` for almost every `u ∈ (0,1]`, given that the
perimeter is finite for almost every such `u`. -/
lemma section6_energyGMT_le_perimeter_ae
    (f : (Fin n → ℝ) → ℝ)
    (F : GaussianTestField n)
    (hfin_ae :
      ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u) ≠ ⊤) :
    (fun u : ℝ => section6PerLevelEnergyGMT (n := n) f F u) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
      (fun u : ℝ => (gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)).toReal) := by
  filter_upwards [hfin_ae] with u hu_fin
  exact section6_energyGMT_le_perimeter_pointwise (n := n) (f := f) (F := F) (u := u) (hfin := hu_fin)

lemma section6_energyGMT_integrableOn
    (f : (Fin n → ℝ) → ℝ)
    (F : GaussianTestField n)
    (hf_meas : Measurable f) :
    MeasureTheory.IntegrableOn
      (section6PerLevelEnergyGMT (n := n) f F) (Set.Ioc (0 : ℝ) 1) := by
  change MeasureTheory.Integrable
    (section6PerLevelEnergyGMT (n := n) f F)
    (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))
  have henergy :
      section6PerLevelEnergyGMT (n := n) f F =
        fun u : ℝ =>
          |gaussianBoundaryFunctional (n := n)
              (A := Gaussian.superlevelSet (n := n) f u)
              (F := F.field)| := by
    funext u
    simp [section6PerLevelEnergyGMT]
  rw [henergy]
  exact integrable_abs_boundaryFunctional_superlevelSet
    (n := n) (u := f) (F := F) hf_meas

/-- For a `C¹` function `f` with values in `[0,1]` and integrable `‖∇f‖`, if
`E‖∇f‖ ≤ (1 - ρ) * section6Eta²` then `∫_{(0,1]} section6PerLevelEnergyGMT f F ≤
(1 - ρ) * section6Eta²`, by the perimeter bound and the coarea formula. -/
lemma section6_energyGMT_budget_of_contDiff
    (f : (Fin n → ℝ) → ℝ)
    (ρ δ r t : ℝ)
    (F : GaussianTestField n)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 1 f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' f x i))
        (gaussianPi n))
    (hgrad_budget :
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    (∫ u in Set.Ioc (0 : ℝ) 1, section6PerLevelEnergyGMT (n := n) f F u) ≤
      (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2 := by
  let perimeterTerm : ℝ → ℝ := section6SuperlevelPerimeterTerm (n := n) f
  let hstrictData : StrictCoareaIocInputs (n := n) f :=
    strictCoareaIocInputs_of_contDiff
      (n := n) (u := f) (hu_meas := hf_meas) (hu_smooth := hf_smooth) (hu01 := hf01)
      (hu_int := hf_grad_int)
  have henergy_nonneg_ae :
      0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
        (fun u : ℝ => section6PerLevelEnergyGMT (n := n) f F u) := by
    refine Filter.Eventually.of_forall ?_
    intro u
    exact section6PerLevelEnergyGMT_nonneg (n := n) (f := f) (F := F) (u := u)
  have henergy_le_perimeter_ae :
      (fun u : ℝ => section6PerLevelEnergyGMT (n := n) f F u) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
        perimeterTerm := by
    have hperimeter :
        perimeterTerm =
          fun u : ℝ =>
            (gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)).toReal := by
      funext u
      simp [perimeterTerm, section6SuperlevelPerimeterTerm]
    rw [hperimeter]
    exact section6_energyGMT_le_perimeter_ae
      (n := n) (f := f) (F := F) (hfin_ae := hstrictData.hfin_strict_ae)
  have hmono :
      (∫ u in Set.Ioc (0 : ℝ) 1, section6PerLevelEnergyGMT (n := n) f F u) ≤
        ∫ u in Set.Ioc (0 : ℝ) 1, perimeterTerm u := by
    let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)
    have hmono' :
        ∫ u, section6PerLevelEnergyGMT (n := n) f F u ∂μ ≤
          ∫ u, perimeterTerm u ∂μ := by
      have henergy_intg : MeasureTheory.Integrable (section6PerLevelEnergyGMT (n := n) f F) μ := by
        simpa [MeasureTheory.IntegrableOn, μ] using
          section6_energyGMT_integrableOn (n := n) (f := f) (F := F) hf_meas
      have hper_intg : MeasureTheory.Integrable perimeterTerm μ := by
        simpa [MeasureTheory.IntegrableOn, perimeterTerm, μ] using
          section6SuperlevelPerimeterTerm_integrableOn_of_contDiff
            (n := n) (f := f) hf_meas hf_smooth hf01 hf_grad_int
      exact MeasureTheory.integral_mono_of_nonneg henergy_nonneg_ae hper_intg henergy_le_perimeter_ae
    simpa [μ] using hmono'
  have hstrict :
      (∫ u in Set.Ioc (0 : ℝ) 1, perimeterTerm u) ≤
        ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n) := by
    simpa [perimeterTerm] using
      section6SuperlevelPerimeterTerm_integral_le_grad_of_contDiff
        (n := n) (f := f) hf_meas hf_smooth hf01 hf_grad_int
  exact le_trans (le_trans hmono hstrict) hgrad_budget

/--
`Section6SharpSymmDiffConclusion f ρ δ r t` for a `C¹` function `f` with values in `[0,1]`, from
the pointwise per-level bound `γ({f > u} △ B) ≤ (1/(1-ρ)) · section6PerLevelEnergyGMT f F u` for
all `u ∈ (0,1]` and halfspaces `B`, and `E‖∇f‖ ≤ (1 - ρ) * section6Eta²`. The per-level hypothesis
fails at `u = 1` for such `f`, so the theorem is vacuous.
-/
theorem section6_hsymm_sharp_from_strictCoarea_profile_of_energyGMT_pointwise
    (f : (Fin n → ℝ) → ℝ)
    (ρ δ r t : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 1 f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' f x i))
        (gaussianPi n))
    (F : GaussianTestField n)
    (hperlevel_energyGMT_pointwise :
      ∀ a : Fin n → ℝ, ∀ b : ℝ, ∀ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 →
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ≤
          (1 / (1 - ρ)) * section6PerLevelEnergyGMT (n := n) f F u)
    (hgrad_budget :
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    Section6SharpSymmDiffConclusion (n := n) f ρ δ r t := by
  -- The strict coarea formula gives finiteness of `Per_γ({f > u})` for almost every `u`.
  let hstrictData : StrictCoareaIocInputs (n := n) f :=
    strictCoareaIocInputs_of_contDiff
      (n := n) (u := f) (hu_meas := hf_meas) (hu_smooth := hf_smooth) (hu01 := hf01)
      (hu_int := hf_grad_int)
  have henergy_le_perimeter_ae :
      (fun u : ℝ => section6PerLevelEnergyGMT (n := n) f F u) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
        (fun u : ℝ => (gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)).toReal) :=
    section6_energyGMT_le_perimeter_ae (n := n) (f := f) (F := F) (hfin_ae := hstrictData.hfin_strict_ae)
  have hconst_nonneg : 0 ≤ (1 / (1 - ρ)) := by
    have h1mρ : 0 < (1 - ρ) := by nlinarith [hρ.2]
    exact one_div_nonneg.2 h1mρ.le
  have hperlevel_poincare_ae :
      ∀ a : Fin n → ℝ, ∀ b : ℝ,
        (fun u : ℝ =>
            gaussianMeasure' n
              (symmDiff (Gaussian.superlevelSet (n := n) f u)
                ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
          (fun u : ℝ =>
            (1 / (1 - ρ)) *
              (gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)).toReal) := by
    intro a b
    have hsymm_le_energy_ae :
        (fun u : ℝ =>
            gaussianMeasure' n
              (symmDiff (Gaussian.superlevelSet (n := n) f u)
                ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
          (fun u : ℝ =>
            (1 / (1 - ρ)) * section6PerLevelEnergyGMT (n := n) f F u) := by
      exact section6_ae_of_pointwise_Ioc
        (lhs := fun u : ℝ =>
          gaussianMeasure' n
            (symmDiff (Gaussian.superlevelSet (n := n) f u)
              ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))))
        (rhs := fun u : ℝ =>
          (1 / (1 - ρ)) * section6PerLevelEnergyGMT (n := n) f F u)
        (hpoint := fun u hu => hperlevel_energyGMT_pointwise a b u hu)
    have hmul :
        (fun u : ℝ =>
          (1 / (1 - ρ)) * section6PerLevelEnergyGMT (n := n) f F u) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
          (fun u : ℝ =>
            (1 / (1 - ρ)) * (gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)).toReal) := by
      filter_upwards [henergy_le_perimeter_ae] with u hu
      exact mul_le_mul_of_nonneg_left hu hconst_nonneg
    exact hsymm_le_energy_ae.trans hmul
  -- The coarea form, with the gradient bound.
  exact section6_hsymm_sharp_from_strictCoarea_profile (n := n)
    (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (hρ := hρ)
    (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf01 := hf01)
    (hf_grad_int := hf_grad_int)
    (hperlevel_poincare_ae := hperlevel_poincare_ae)
    (hgrad_budget := hgrad_budget)

/--
A per-level bound by the boundary functional `|∫ 1_{f>u} div_γ F dγ|`, restated with
`section6PerLevelEnergyGMT`.
-/
theorem section6_hperlevel_energyGMT_pointwise_of_boundaryFunctional
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ)
    (F : GaussianTestField n)
    (hperlevel_boundaryFunctional_pointwise :
      ∀ a : Fin n → ℝ, ∀ b : ℝ, ∀ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 →
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ≤
          (1 / (1 - ρ)) *
            |gaussianBoundaryFunctional (n := n)
                (A := Gaussian.superlevelSet (n := n) f u)
                (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|) :
    ∀ a : Fin n → ℝ, ∀ b : ℝ, ∀ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 →
      gaussianMeasure' n
        (symmDiff (Gaussian.superlevelSet (n := n) f u)
          ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ≤
      (1 / (1 - ρ)) * section6PerLevelEnergyGMT (n := n) f F u := by
  intro a b u hu
  exact section6_symmDiff_to_energyGMT_pointwise_of_boundaryFunctional_bound
    (n := n) (f := f) (ρ := ρ) (a := a) (b := b) (F := F) (u := u)
    (hbound := hperlevel_boundaryFunctional_pointwise a b u hu)

/--
`PerLevelPoincareGMTBoundaryFunctional f ρ F`, restated with `section6PerLevelEnergyGMT`.
-/
theorem section6_hperlevel_energyGMT_pointwise_of_perLevelPoincareGMTBoundaryFunctional
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ)
    (F : GaussianTestField n)
    (hperlevel :
      PerLevelPoincareGMTBoundaryFunctional (n := n) f ρ F) :
    ∀ a : Fin n → ℝ, ∀ b : ℝ, ∀ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 →
      gaussianMeasure' n
        (symmDiff (Gaussian.superlevelSet (n := n) f u)
          ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ≤
        (1 / (1 - ρ)) * section6PerLevelEnergyGMT (n := n) f F u :=
  section6_hperlevel_energyGMT_pointwise_of_boundaryFunctional (n := n) (f := f) (ρ := ρ)
    (F := F) (hperlevel_boundaryFunctional_pointwise := hperlevel)

/--
`Section6SharpSymmDiffConclusion` from the pointwise per-level inequality in boundary-functional
form and the gradient bound `E‖∇f‖ ≤ (1 - ρ) * section6Eta²`. Vacuous for `[0,1]`-valued `f`,
like `section6_hsymm_sharp_from_strictCoarea_profile_of_energyGMT_pointwise`.
-/
theorem section6_hsymm_sharp_from_strictCoarea_profile_of_boundaryFunctional_pointwise
    (f : (Fin n → ℝ) → ℝ)
    (ρ δ r t : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 1 f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' f x i))
        (gaussianPi n))
    (F : GaussianTestField n)
    (hperlevel_boundaryFunctional_pointwise :
      ∀ a : Fin n → ℝ, ∀ b : ℝ, ∀ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 →
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ≤
          (1 / (1 - ρ)) *
            |gaussianBoundaryFunctional (n := n)
                (A := Gaussian.superlevelSet (n := n) f u)
                (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|)
    (hgrad_budget :
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    Section6SharpSymmDiffConclusion (n := n) f ρ δ r t := by
  exact section6_hsymm_sharp_from_strictCoarea_profile_of_energyGMT_pointwise (n := n)
    (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (hρ := hρ)
    (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf01 := hf01)
    (hf_grad_int := hf_grad_int)
    (F := F)
    (hperlevel_energyGMT_pointwise :=
      section6_hperlevel_energyGMT_pointwise_of_boundaryFunctional
        (n := n) (f := f) (ρ := ρ) (F := F)
        (hperlevel_boundaryFunctional_pointwise := hperlevel_boundaryFunctional_pointwise))
    (hgrad_budget := hgrad_budget)

/--
`Section6SharpSymmDiffConclusion` from `PerLevelPoincareGMTBoundaryFunctional f ρ F` and the
gradient bound `E‖∇f‖ ≤ (1 - ρ) * section6Eta²`. Vacuous for `[0,1]`-valued `f`.
-/
theorem section6_hsymm_sharp_from_strictCoarea_profile_of_perLevelPoincareGMTBoundaryFunctional
    (f : (Fin n → ℝ) → ℝ)
    (ρ δ r t : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 1 f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' f x i))
        (gaussianPi n))
    (F : GaussianTestField n)
    (hperlevel :
      PerLevelPoincareGMTBoundaryFunctional (n := n) f ρ F)
    (hgrad_budget :
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    Section6SharpSymmDiffConclusion (n := n) f ρ δ r t := by
  exact section6_hsymm_sharp_from_strictCoarea_profile_of_boundaryFunctional_pointwise (n := n)
    (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (hρ := hρ)
    (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf01 := hf01)
    (hf_grad_int := hf_grad_int) (F := F)
    (hperlevel_boundaryFunctional_pointwise := hperlevel)
    (hgrad_budget := hgrad_budget)

/--
`Section6SharpSymmDiffConclusion` from the almost-every-level inequality
`PerLevelPoincareGMTBoundaryFunctionalAE f ρ F` and the gradient bound
`E‖∇f‖ ≤ (1 - ρ) * section6Eta²`, for a `C¹` function `f` with values in `[0,1]`.
-/
theorem section6_hsymm_sharp_from_strictCoarea_profile_of_perLevelPoincareGMTBoundaryFunctionalAE
    (f : (Fin n → ℝ) → ℝ)
    (ρ δ r t : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 1 f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' f x i))
        (gaussianPi n))
    (F : GaussianTestField n)
    (hperlevel_ae :
      PerLevelPoincareGMTBoundaryFunctionalAE (n := n) f ρ F)
    (hgrad_budget :
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    Section6SharpSymmDiffConclusion (n := n) f ρ δ r t := by
  intro a b
  have henergy_intg :
      MeasureTheory.IntegrableOn
        (section6PerLevelEnergyGMT (n := n) f F) (Set.Ioc (0 : ℝ) 1) :=
    section6_energyGMT_integrableOn (n := n) (f := f) (F := F) hf_meas
  have henergy_nonneg_ae :
      0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
        (fun u : ℝ => section6PerLevelEnergyGMT (n := n) f F u) := by
    refine Filter.Eventually.of_forall ?_
    intro u
    exact section6PerLevelEnergyGMT_nonneg (n := n) (f := f) (F := F) (u := u)
  have henergy_budget :
      (∫ u in Set.Ioc (0 : ℝ) 1, section6PerLevelEnergyGMT (n := n) f F u) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2 :=
    section6_energyGMT_budget_of_contDiff
      (n := n) (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (F := F)
      hf_meas hf_smooth hf01 hf_grad_int hgrad_budget
  have hpoincare_energy_ae :
      (fun u : ℝ =>
          gaussianMeasure' n
            (symmDiff (Gaussian.superlevelSet (n := n) f u)
              ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
        (fun u : ℝ => (1 / (1 - ρ)) * section6PerLevelEnergyGMT (n := n) f F u) := by
    have hbase := hperlevel_ae a b
    filter_upwards [hbase] with u hu
    simpa [section6PerLevelEnergyGMT] using hu
  exact section6_hsymm_sharp_of_perlevel_energy_bound (n := n)
    (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (hρ := hρ) (a := a) (b := b)
    (energy := section6PerLevelEnergyGMT (n := n) f F)
    (henergy_intg := henergy_intg)
    (hpoincare_ae := hpoincare_energy_ae)
    (henergy := henergy_budget)

/--
The bound `∫_{(0,1]} γ({f > u} △ B) du ≤ section6Eta²` for one halfspace `B = {x | ⟪a, x⟫ ≥ b}`,
from a test field `F` for which the almost-every-level inequality holds for this `B`, and the
gradient bound `E‖∇f‖ ≤ (1 - ρ) * section6Eta²`.
-/
theorem section6_hsymm_sharp_from_strictCoarea_profile_of_perLevelPoincareGMTBoundaryFunctionalAEExistsFieldAt
    (f : (Fin n → ℝ) → ℝ)
    (ρ δ r t : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 1 f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' f x i))
        (gaussianPi n))
    (a : Fin n → ℝ)
    (b : ℝ)
    (hperlevel_ae_at :
      ∃ F : GaussianTestField n,
        (fun u : ℝ =>
          gaussianMeasure' n
            (symmDiff (Gaussian.superlevelSet (n := n) f u)
              ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
        (fun u : ℝ =>
          (1 / (1 - ρ)) *
            |gaussianBoundaryFunctional (n := n)
                (A := Gaussian.superlevelSet (n := n) f u)
                (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|))
    (hgrad_budget :
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    (∫ u in Set.Ioc (0 : ℝ) 1,
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤
      (section6Eta (n := n) ρ δ r t f) ^ 2 := by
  rcases hperlevel_ae_at with ⟨F, hF⟩
  have henergy_intg :
      MeasureTheory.IntegrableOn
        (section6PerLevelEnergyGMT (n := n) f F) (Set.Ioc (0 : ℝ) 1) :=
    section6_energyGMT_integrableOn (n := n) (f := f) (F := F) hf_meas
  have henergy_nonneg_ae :
      0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
        (fun u : ℝ => section6PerLevelEnergyGMT (n := n) f F u) := by
    refine Filter.Eventually.of_forall ?_
    intro u
    exact section6PerLevelEnergyGMT_nonneg (n := n) (f := f) (F := F) (u := u)
  have henergy_budget :
      (∫ u in Set.Ioc (0 : ℝ) 1, section6PerLevelEnergyGMT (n := n) f F u) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2 :=
    section6_energyGMT_budget_of_contDiff
      (n := n) (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (F := F)
      hf_meas hf_smooth hf01 hf_grad_int hgrad_budget
  have hpoincare_energy_ae :
      (fun u : ℝ =>
          gaussianMeasure' n
            (symmDiff (Gaussian.superlevelSet (n := n) f u)
              ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
        (fun u : ℝ => (1 / (1 - ρ)) * section6PerLevelEnergyGMT (n := n) f F u) := by
    filter_upwards [hF] with u hu
    simpa [section6PerLevelEnergyGMT] using hu
  exact section6_hsymm_sharp_of_perlevel_energy_bound (n := n)
    (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (hρ := hρ) (a := a) (b := b)
    (energy := section6PerLevelEnergyGMT (n := n) f F)
    (henergy_intg := henergy_intg)
    (hpoincare_ae := hpoincare_energy_ae)
    (henergy := henergy_budget)

/--
`Section6SharpSymmDiffConclusion` from `PerLevelPoincareGMTBoundaryFunctionalAEExistsField f ρ` and
the gradient bound, by applying
`section6_hsymm_sharp_from_strictCoarea_profile_of_perLevelPoincareGMTBoundaryFunctionalAEExistsFieldAt`
to each halfspace.
-/
theorem section6_hsymm_sharp_from_strictCoarea_profile_of_perLevelPoincareGMTBoundaryFunctionalAEExistsField
    (f : (Fin n → ℝ) → ℝ)
    (ρ δ r t : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 1 f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' f x i))
        (gaussianPi n))
    (hperlevel_ae_exists :
      PerLevelPoincareGMTBoundaryFunctionalAEExistsField (n := n) f ρ)
    (hgrad_budget :
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    Section6SharpSymmDiffConclusion (n := n) f ρ δ r t := by
  intro a b
  exact section6_hsymm_sharp_from_strictCoarea_profile_of_perLevelPoincareGMTBoundaryFunctionalAEExistsFieldAt
    (n := n) (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (hρ := hρ)
    (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf01 := hf01)
    (hf_grad_int := hf_grad_int) (a := a) (b := b)
    (hperlevel_ae_at := hperlevel_ae_exists a b)
    (hgrad_budget := hgrad_budget)

/--
`Section6SharpSymmDiffConclusion` from a per-level inequality in which the test field may depend on
the halfspace and on the level `u`, and the gradient bound. Each witness's boundary term is
compared with `Per_γ({f > u})`. The hypothesis is required for every real `u`; for `u ≥ 1` and
`[0,1]`-valued `f` it fails (`{f > u} = ∅`, `B = ℝⁿ`), so the theorem is vacuous.
-/
theorem section6_hsymm_sharp_from_strictCoarea_profile_of_perLevelPoincareGMTBoundaryFunctionalPointwiseExistsField
    (f : (Fin n → ℝ) → ℝ)
    (ρ δ r t : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 1 f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' f x i))
        (gaussianPi n))
    (hperlevel_pointwise_exists :
      ∀ a : Fin n → ℝ, ∀ b : ℝ, ∀ u : ℝ,
        ∃ F : GaussianTestField n,
          gaussianMeasure' n
            (symmDiff (Gaussian.superlevelSet (n := n) f u)
              ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ≤
            (1 / (1 - ρ)) *
              |gaussianBoundaryFunctional (n := n)
                  (A := Gaussian.superlevelSet (n := n) f u)
                  (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|)
    (hgrad_budget :
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    Section6SharpSymmDiffConclusion (n := n) f ρ δ r t := by
  intro a b
  let perimeterTerm : ℝ → ℝ := section6SuperlevelPerimeterTerm (n := n) f
  have hper_intg :
      MeasureTheory.IntegrableOn perimeterTerm (Set.Ioc (0 : ℝ) 1) := by
    simpa [perimeterTerm] using
      section6SuperlevelPerimeterTerm_integrableOn_of_contDiff
        (n := n) (f := f) hf_meas hf_smooth hf01 hf_grad_int
  have hfin_ae :
      ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u) ≠ ⊤ :=
    section6SuperlevelPerimeterTerm_ae_ne_top_of_contDiff
      (n := n) (f := f) hf_meas hf_smooth hf01 hf_grad_int
  have hfactor_nonneg : 0 ≤ (1 / (1 - ρ)) := by
    have h1mρ : 0 < 1 - ρ := by linarith [hρ.2]
    exact one_div_nonneg.2 h1mρ.le
  have hpoincare_perimeter_ae :
      (fun u : ℝ =>
          gaussianMeasure' n
            (symmDiff (Gaussian.superlevelSet (n := n) f u)
              ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
        (fun u : ℝ => (1 / (1 - ρ)) * perimeterTerm u) := by
    filter_upwards [hfin_ae] with u hu
    rcases hperlevel_pointwise_exists a b u with ⟨F, hF⟩
    have henergy_le :
        section6PerLevelEnergyGMT (n := n) f F u ≤ perimeterTerm u :=
      section6_energyGMT_le_perimeter_pointwise (n := n) (f := f) (F := F) (u := u) hu
    have hsymm_energy :
        gaussianMeasure' n
            (symmDiff (Gaussian.superlevelSet (n := n) f u)
              ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ≤
          (1 / (1 - ρ)) * section6PerLevelEnergyGMT (n := n) f F u := by
      simpa [section6PerLevelEnergyGMT] using hF
    calc
      gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ≤
        (1 / (1 - ρ)) * section6PerLevelEnergyGMT (n := n) f F u := hsymm_energy
      _ ≤ (1 / (1 - ρ)) * perimeterTerm u :=
        mul_le_mul_of_nonneg_left henergy_le hfactor_nonneg
  have hcoarea_budget :
      (∫ u in Set.Ioc (0 : ℝ) 1, perimeterTerm u) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2 := by
    exact le_trans
      (by
        simpa [perimeterTerm] using
          section6SuperlevelPerimeterTerm_integral_le_grad_of_contDiff
            (n := n) (f := f) hf_meas hf_smooth hf01 hf_grad_int)
      hgrad_budget
  exact section6_hsymm_sharp_of_gmt_coarea_perimeter (n := n)
    (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (hρ := hρ)
    (a := a) (b := b) (perimeterTerm := perimeterTerm)
    (hper_intg := hper_intg)
    (hperlevel_poincare_ae := hpoincare_perimeter_ae)
    (hcoarea_budget := hcoarea_budget)

/--
`PerLevelPoincareGMTBoundaryFunctionalAEExistsField f ρ` from the same inequality required for every
level `u ∈ (0,1)` with a field depending only on the halfspace. Only `hperlevel_exists_fixedOnIoo`
is used; the other hypotheses play no role in the proof.
-/
theorem perLevelPoincareGMTBoundaryFunctionalAEExistsField_of_contDiff
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 1 f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' f x i))
        (gaussianPi n))
    (hperlevel_exists_fixedOnIoo :
      ∀ a : Fin n → ℝ, ∀ b : ℝ,
        ∃ F : GaussianTestField n,
          ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 →
            gaussianMeasure' n
              (symmDiff (Gaussian.superlevelSet (n := n) f u)
                ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ≤
              (1 / (1 - ρ)) *
                |gaussianBoundaryFunctional (n := n)
                    (A := Gaussian.superlevelSet (n := n) f u)
                    (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|) :
    PerLevelPoincareGMTBoundaryFunctionalAEExistsField (n := n) f ρ := by
  let _ := hρ
  let _ := hf_meas
  let _ := hf_smooth
  let _ := hf01
  let _ := hf_grad_int
  intro a b
  rcases hperlevel_exists_fixedOnIoo a b with ⟨F, hF⟩
  refine ⟨F, ?_⟩
  exact section6_ae_of_pointwise_Ioo
    (lhs := fun u : ℝ =>
      gaussianMeasure' n
        (symmDiff (Gaussian.superlevelSet (n := n) f u)
          ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))))
    (rhs := fun u : ℝ =>
      (1 / (1 - ρ)) *
        |gaussianBoundaryFunctional (n := n)
            (A := Gaussian.superlevelSet (n := n) f u)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|)
    (hpoint := by
      intro u hu
      simpa using hF u hu)

end

end Gaussian.RobustBorell
