import Gaussian.RobustBorell.PerLevel.PoincareGMT
import Gaussian.RobustBorell.PerLevel.SetLevelBoundaryNormal

/-!
# Section 6 symmetric-difference bound from the strict-level Poincaré/GMT hypothesis

The single-target form of the Section 6 argument of Mossel–Neeman, *Robust optimality of Gaussian
noise stability*: for a fixed halfspace `B = {x | ∑ a_i x_i ≥ b}`, the set-level Poincaré/GMT
(geometric measure theory) hypothesis on strict levels `u ∈ (0,1)`,
`SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo f ρ a b`, gives the sharp
Section 6 symmetric-difference bound `∫₀¹ γ({f>u} △ B) du ≤ η²`, where
`η = section6Eta ρ δ r t f`, provided `∫ ‖∇f‖ ≤ (1 - ρ) η²`.

The file derives the strict-level hypothesis from several forms: a pointwise inequality for one
fixed field (`setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo_of_core`), the
per-level form `PerLevelPoincareGMTBoundaryFunctional`, the form on levels `u ∈ (0,1]`, the
boundary-normal form `Section6.SetLevelPoincareGMTBoundaryNormalExistsFieldOnSuperlevelsAtIoo`, and
an `ε`-approximation argument from three ingredients (approximation in symmetric difference,
the inequality on approximants, transfer of the boundary functional). For the approximation and
transfer ingredients, the choice `Aε = {f > u}` gives them with zero error
(`setLevelPoincareGMT_hApprox_trivial`, `setLevelPoincareGMT_hBoundaryTransfer_trivial`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

/-- The fixed target halfspace `{x | ∑ a_i x_i ≥ b}` of the single-target Section 6 argument. -/
abbrev section6TargetHalfspace (a : Fin n → ℝ) (b : ℝ) : Set (Fin n → ℝ) :=
  {x | ∑ i : Fin n, a i * x i ≥ b}

/--
Fixed-target set-level Poincaré/GMT hypothesis on strict levels: there is one test field `F` such
that for every `u ∈ (0,1)`,
`γ({f > u} △ B) ≤ (1/(1-ρ)) |∫_{∂{f>u}} ⟨ν, F⟩|`, where `B = {x | ∑ a_i x_i ≥ b}`.
-/
def SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ)
    (a : Fin n → ℝ)
    (b : ℝ) : Prop :=
  ∃ F : GaussianTestField n,
    ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 →
      gaussianMeasure' n
        (symmDiff (Gaussian.superlevelSet (n := n) f u)
          (section6TargetHalfspace (n := n) a b)) ≤
        (1 / (1 - ρ)) *
          |gaussianBoundaryFunctional (n := n)
              (A := Gaussian.superlevelSet (n := n) f u)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|

/--
Approximation in symmetric difference at strict levels: the choice `Aε = {f > u}` has
`γ({f > u} △ Aε) = 0 ≤ ε/3`.
-/
lemma setLevelPoincareGMT_hApprox_trivial
    (f : (Fin n → ℝ) → ℝ) :
    ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ ε > 0,
      ∃ Aε : Set (Fin n → ℝ),
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u) Aε) ≤ ε / 3 := by
  intro u hu ε hε
  refine ⟨Gaussian.superlevelSet (n := n) f u, ?_⟩
  have hnonneg : (0 : ℝ) ≤ ε / 3 := by
    nlinarith
  calc
    gaussianMeasure' n
        (symmDiff (Gaussian.superlevelSet (n := n) f u)
          (Gaussian.superlevelSet (n := n) f u))
        = gaussianMeasure' n (⊥ : Set (Fin n → ℝ)) := by simp
    _ = 0 := by
      -- `⊥` is `∅` for sets by definition, but `simp` does not unfold it.
      change ((MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
        (∅ : Set (Fin n → ℝ))).toReal = 0
      simp
    _ ≤ ε / 3 := hnonneg

/--
Boundary-functional transfer for the approximant `Aε = {f > u}`: the boundary functional of
`{f > u}` exceeds itself by at most `(1 - ρ) ε/3`, for `ρ < 1` and `ε > 0`.
-/
lemma setLevelPoincareGMT_hBoundaryTransfer_trivial
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ)
    (hρ : ρ < 1)
    (F : GaussianTestField n) :
    ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ ε > 0,
      |gaussianBoundaryFunctional (n := n)
          (A := Gaussian.superlevelSet (n := n) f u)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| ≤
        |gaussianBoundaryFunctional (n := n)
            (A := Gaussian.superlevelSet (n := n) f u)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| + (1 - ρ) * (ε / 3) := by
  intro u hu ε hε
  have hnonneg : 0 ≤ (1 - ρ) * (ε / 3) := by
    nlinarith
  linarith

/--
The strict-level hypothesis from its pointwise form for one fixed field `F`: if
`γ({f > u} △ B) ≤ (1/(1-ρ)) |∫_{∂{f>u}} ⟨ν, F⟩|` for every `u ∈ (0,1)`, then
`SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo f ρ a b` holds.
-/
theorem setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo_of_core
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ)
    (a : Fin n → ℝ)
    (b : ℝ)
    (F : GaussianTestField n)
    (hcore :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 →
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            (section6TargetHalfspace (n := n) a b)) ≤
          (1 / (1 - ρ)) *
            |gaussianBoundaryFunctional (n := n)
                (A := Gaussian.superlevelSet (n := n) f u)
                (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|) :
    SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo
      (n := n) f ρ a b := by
  refine ⟨F, ?_⟩
  intro u hu
  exact hcore u hu

/--
The strict-level hypothesis for any target `(a, b)` from the per-level form
`PerLevelPoincareGMTBoundaryFunctional f ρ F` for one fixed field `F`.
-/
theorem setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo_of_perLevelPoincareGMTBoundaryFunctional
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ)
    (a : Fin n → ℝ)
    (b : ℝ)
    (F : GaussianTestField n)
    (hperlevel :
      PerLevelPoincareGMTBoundaryFunctional (n := n) f ρ F) :
    SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo
      (n := n) f ρ a b := by
  refine ⟨F, ?_⟩
  intro u hu
  exact hperlevel a b u ⟨hu.1, hu.2.le⟩

/--
The strict-level hypothesis by `ε`-approximation, for `ρ < 1`: for each `u ∈ (0,1)` and `ε > 0`,
some `Aε` has `γ({f > u} △ Aε) ≤ ε/3`; every set `Aε` satisfies the inequality up to `ε/3`; and
the boundary functional of every `Aε` exceeds that of `{f > u}` by at most `(1 - ρ) ε/3`.

The last two hypotheses quantify over all sets `Aε`. Taking `Aε = ∅` in `hPoincareApprox` gives
`γ(B) ≤ ε/3` for every `ε > 0`, so the hypotheses can hold only when `γ(B) = 0`.
-/
theorem setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo_of_epsApprox
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ)
    (hρ : ρ < 1)
    (a : Fin n → ℝ)
    (b : ℝ)
    (F : GaussianTestField n)
    (hApprox :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ ε > 0,
        ∃ Aε : Set (Fin n → ℝ),
          gaussianMeasure' n
            (symmDiff (Gaussian.superlevelSet (n := n) f u) Aε) ≤ ε / 3)
    (hPoincareApprox :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ ε > 0, ∀ Aε : Set (Fin n → ℝ),
        gaussianMeasure' n
          (symmDiff Aε (section6TargetHalfspace (n := n) a b)) ≤
            (1 / (1 - ρ)) *
              |gaussianBoundaryFunctional (n := n) (A := Aε)
                  (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| + ε / 3)
    (hBoundaryTransfer :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ ε > 0, ∀ Aε : Set (Fin n → ℝ),
        |gaussianBoundaryFunctional (n := n) (A := Aε)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| ≤
          |gaussianBoundaryFunctional (n := n)
              (A := Gaussian.superlevelSet (n := n) f u)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| + (1 - ρ) * (ε / 3)) :
    SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo
      (n := n) f ρ a b := by
  refine ⟨F, ?_⟩
  intro u hu
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  rcases hApprox u hu ε hε with ⟨Aε, hAAε⟩
  exact setLevelPoincareGMT_epsStep_of_symmDiff_transfer
    (n := n) (ρ := ρ) (hρ := hρ)
    (A := Gaussian.superlevelSet (n := n) f u)
    (B := section6TargetHalfspace (n := n) a b)
    (Aε := Aε) (F := F) (ε := ε) (hε := hε)
    (hAAε := hAAε)
    (happrox_Aε := hPoincareApprox u hu ε hε Aε)
    (hbf_transfer := hBoundaryTransfer u hu ε hε Aε)

/--
Section 6 sharp symmetric-difference bound for one halfspace `B = {x | ∑ a_i x_i ≥ b}`: for `C¹`,
`[0,1]`-valued `f` with integrable gradient, the strict-level hypothesis and
`∫ ‖∇f‖ ≤ (1 - ρ) η²` give `∫₀¹ γ({f>u} △ B) du ≤ η²`, with `η = section6Eta ρ δ r t f`.
-/
theorem section6_hsymm_sharp_from_strictCoarea_profile_of_setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo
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
    (hset_ioo :
      SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo
        (n := n) f ρ a b)
    (hgrad_budget :
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    (∫ u in Set.Ioc (0 : ℝ) 1,
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤
      (section6Eta (n := n) ρ δ r t f) ^ 2 := by
  rcases hset_ioo with ⟨F, hF⟩
  have hperlevel_ae_at :
      ∃ F : GaussianTestField n,
        (fun u : ℝ =>
          gaussianMeasure' n
            (symmDiff (Gaussian.superlevelSet (n := n) f u)
              ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
        (fun u : ℝ =>
          (1 / (1 - ρ)) *
            |gaussianBoundaryFunctional (n := n)
                (A := Gaussian.superlevelSet (n := n) f u)
                (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|) := by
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
      (hpoint := hF)
  exact section6_hsymm_sharp_from_strictCoarea_profile_of_perLevelPoincareGMTBoundaryFunctionalAEExistsFieldAt
    (n := n) (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (hρ := hρ)
    (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf01 := hf01)
    (hf_grad_int := hf_grad_int)
    (a := a) (b := b)
    (hperlevel_ae_at := hperlevel_ae_at)
    (hgrad_budget := hgrad_budget)

/-- Section 6 sharp symmetric-difference bound from the boundary-normal form
`Section6.SetLevelPoincareGMTBoundaryNormalExistsFieldOnSuperlevelsAtIoo`, using that the boundary
normal integral and `gaussianBoundaryFunctional` have the same absolute value. -/
theorem section6_hsymm_sharp_from_strictCoarea_profile_of_setLevelPoincareGMTBoundaryNormalExistsFieldOnSuperlevelsAtIoo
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
    (hMeas :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → MeasurableSet (Gaussian.superlevelSet (n := n) f u))
    (hPer :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → HasFiniteGaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u))
    (hset_ioo_normal :
      Section6.SetLevelPoincareGMTBoundaryNormalExistsFieldOnSuperlevelsAtIoo
        (n := n) f ρ a b hMeas hPer)
    (hgrad_budget :
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    (∫ u in Set.Ioc (0 : ℝ) 1,
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤
      (section6Eta (n := n) ρ δ r t f) ^ 2 := by
  have hset_ioo :
      SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo
        (n := n) f ρ a b :=
    by
      rcases hset_ioo_normal with ⟨F, hF⟩
      refine ⟨F, ?_⟩
      intro u hu
      have hmeas : MeasurableSet (Gaussian.superlevelSet (n := n) f u) := hMeas u hu
      have hper : HasFiniteGaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u) := hPer u hu
      have habs :
          |Gaussian.BV.boundaryNormalIntegral (n := n)
              (A := Gaussian.superlevelSet (n := n) f u)
              (hA_meas := hmeas)
              (hA := hper)
              F| =
            |gaussianBoundaryFunctional (n := n)
                (A := Gaussian.superlevelSet (n := n) f u)
                (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| := by
        simpa using
          (Gaussian.BV.abs_boundaryNormalIntegral_eq_abs_gaussianBoundaryFunctional (n := n)
            (A := Gaussian.superlevelSet (n := n) f u) hmeas hper F)
      simpa [habs] using hF u hu
  exact section6_hsymm_sharp_from_strictCoarea_profile_of_setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo
    (n := n) (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (hρ := hρ)
    (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf01 := hf01) (hf_grad_int := hf_grad_int)
    (a := a) (b := b) (hset_ioo := hset_ioo) (hgrad_budget := hgrad_budget)

/--
Section 6 sharp symmetric-difference bound from the three ingredients of
`setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo_of_epsApprox`: approximation
in symmetric difference, the inequality on approximants, and boundary-functional transfer.

The second ingredient `hPoincareApprox` is assumed for every set `Aε`; taking `Aε = ∅` shows that
the hypotheses can hold only when the target halfspace has `γ(B) = 0`.
-/
theorem section6_hsymm_sharp_from_strictCoarea_profile_of_three_gmt_ingredients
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
    (F : GaussianTestField n)
    (hApprox :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ ε > 0,
        ∃ Aε : Set (Fin n → ℝ),
          gaussianMeasure' n
            (symmDiff (Gaussian.superlevelSet (n := n) f u) Aε) ≤ ε / 3)
    (hPoincareApprox :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ ε > 0, ∀ Aε : Set (Fin n → ℝ),
        gaussianMeasure' n
          (symmDiff Aε (section6TargetHalfspace (n := n) a b)) ≤
            (1 / (1 - ρ)) *
              |gaussianBoundaryFunctional (n := n) (A := Aε)
                  (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| + ε / 3)
    (hBoundaryTransfer :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ ε > 0, ∀ Aε : Set (Fin n → ℝ),
        |gaussianBoundaryFunctional (n := n) (A := Aε)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| ≤
          |gaussianBoundaryFunctional (n := n)
              (A := Gaussian.superlevelSet (n := n) f u)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| + (1 - ρ) * (ε / 3))
    (hgrad_budget :
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    (∫ u in Set.Ioc (0 : ℝ) 1,
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤
      (section6Eta (n := n) ρ δ r t f) ^ 2 := by
  have hset_ioo :
      SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo
        (n := n) f ρ a b :=
    setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo_of_epsApprox
      (n := n) (f := f) (ρ := ρ) (hρ := hρ.2) (a := a) (b := b) (F := F)
      (hApprox := hApprox) (hPoincareApprox := hPoincareApprox)
      (hBoundaryTransfer := hBoundaryTransfer)
  exact section6_hsymm_sharp_from_strictCoarea_profile_of_setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo
    (n := n) (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (hρ := hρ)
    (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf01 := hf01)
    (hf_grad_int := hf_grad_int)
    (a := a) (b := b) (hset_ioo := hset_ioo)
    (hgrad_budget := hgrad_budget)

/--
Section 6 sharp symmetric-difference bound from the pointwise strict-level inequality for one
fixed field `F` (via `setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo_of_core`).
-/
theorem section6_hsymm_sharp_from_strictCoarea_profile_of_core_gmt_poincare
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
    (F : GaussianTestField n)
    (hcore :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 →
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            (section6TargetHalfspace (n := n) a b)) ≤
          (1 / (1 - ρ)) *
            |gaussianBoundaryFunctional (n := n)
                (A := Gaussian.superlevelSet (n := n) f u)
                (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|)
    (hgrad_budget :
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    (∫ u in Set.Ioc (0 : ℝ) 1,
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤
      (section6Eta (n := n) ρ δ r t f) ^ 2 := by
  have hset_ioo :
      SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo
        (n := n) f ρ a b :=
    setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo_of_core
      (n := n) (f := f) (ρ := ρ) (a := a) (b := b) (F := F) (hcore := hcore)
  exact section6_hsymm_sharp_from_strictCoarea_profile_of_setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo
    (n := n) (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (hρ := hρ)
    (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf01 := hf01)
    (hf_grad_int := hf_grad_int)
    (a := a) (b := b) (hset_ioo := hset_ioo)
    (hgrad_budget := hgrad_budget)

/--
Restrict the fixed-target set-level hypothesis on levels `u ∈ (0,1]` to strict levels `u ∈ (0,1)`.
-/
theorem setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo_of_Ioc
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ)
    (a : Fin n → ℝ)
    (b : ℝ)
    (hset_at :
      SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAt
        (n := n) f ρ a b) :
    SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo
      (n := n) f ρ a b := by
  rcases hset_at with ⟨F, hF⟩
  refine ⟨F, ?_⟩
  intro u hu
  exact hF u ⟨hu.1, hu.2.le⟩

end Gaussian.RobustBorell
