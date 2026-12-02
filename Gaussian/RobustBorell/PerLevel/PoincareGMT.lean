import Gaussian.RobustBorell.Section6.SymmDiffSharpCore
import Gaussian.RobustBorell.Section6.SymmDiffSharpAdapters
import Gaussian.NoiseStability.MeasureFacts

/-!
# Set-level Poincaré/GMT hypotheses for Section 6

In Section 6 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*, the
symmetric-difference bound follows from a Poincaré-type inequality
`γ(A △ B) ≤ (1/(1-ρ)) · |∫_{∂A} ⟨ν_A, F⟩|` for the superlevel sets `A = {f > u}` and a halfspace
`B`, with a Gaussian test field `F` (GMT: geometric measure theory, here the boundary functional
`gaussianBoundaryFunctional`). This file defines several set-level and per-level forms of this
inequality, derives the per-level and Section 6 symmetric-difference statements from them, and
proves that the strongest forms are inconsistent:

* `not_setLevelPoincareGMTBoundaryFunctional`,
  `not_setLevelPoincareGMTBoundaryFunctionalExistsField`:
  the forms quantified over all sets fail at `A = ∅`, `B = univ`;
* `not_setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevels_of_range` and
  `not_setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAt_family_of_range`:
  the forms quantified over all halfspaces fail for `[0,1]`-valued `f`;
* `not_perLevelPoincareGMTBoundaryFunctionalPointwiseExistsField_of_upperBound`: the pointwise
  per-level form fails when `f` has a global upper bound `< 1`.

Theorems that take one of these refuted forms as a hypothesis are vacuous. The single-target form
`SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAt f ρ a b`, for one fixed halfspace
`(a, b)`, is not refuted here.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

/-- Triangle inequality for Gaussian symmetric-difference measure. -/
lemma gaussianMeasure'_symmDiff_le_add
    (A B C : Set (Fin n → ℝ)) :
    gaussianMeasure' n (symmDiff A C) ≤
      gaussianMeasure' n (symmDiff A B) + gaussianMeasure' n (symmDiff B C) := by
  classical
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hle :
      γn (symmDiff A C) ≤ γn (symmDiff A B) + γn (symmDiff B C) :=
    MeasureTheory.measure_symmDiff_le A B C
  have hAC_ne : γn (symmDiff A C) ≠ ⊤ := by
    simp [γn]
  have hAB_ne : γn (symmDiff A B) ≠ ⊤ := by
    simp [γn]
  have hBC_ne : γn (symmDiff B C) ≠ ⊤ := by
    simp [γn]
  have hsum_ne : γn (symmDiff A B) + γn (symmDiff B C) ≠ ⊤ := by
    exact ENNReal.add_ne_top.2 ⟨hAB_ne, hBC_ne⟩
  have htoReal :
      (γn (symmDiff A C)).toReal ≤
        (γn (symmDiff A B) + γn (symmDiff B C)).toReal :=
    (ENNReal.toReal_le_toReal hAC_ne hsum_ne).2 hle
  simpa [gaussianMeasure', γn, ENNReal.toReal_add, hAB_ne, hBC_ne, add_comm, add_left_comm,
    add_assoc] using htoReal

/-- If `γ(A △ Aε) ≤ ε/3`, then `γ(A △ B) ≤ γ(Aε △ B) + ε/3`. -/
lemma setLevelPoincareGMT_transfer_from_symmDiff
    (A B Aε : Set (Fin n → ℝ))
    (ε : ℝ)
    (hAAε :
      gaussianMeasure' n (symmDiff A Aε) ≤ ε / 3) :
    gaussianMeasure' n (symmDiff A B) ≤ gaussianMeasure' n (symmDiff Aε B) + ε / 3 := by
  have htri :
      gaussianMeasure' n (symmDiff A B) ≤
        gaussianMeasure' n (symmDiff A Aε) + gaussianMeasure' n (symmDiff Aε B) :=
    gaussianMeasure'_symmDiff_le_add (n := n) A Aε B
  linarith

/--
Set-level Poincaré/GMT inequality with a fixed test field `F`, for all measurable `A` and all `B`.
It is inconsistent (`not_setLevelPoincareGMTBoundaryFunctional`).
-/
def SetLevelPoincareGMTBoundaryFunctional
    (ρ : ℝ) (F : GaussianTestField n) : Prop :=
  ∀ A : Set (Fin n → ℝ), ∀ B : Set (Fin n → ℝ),
    MeasurableSet A →
      gaussianMeasure' n (symmDiff A B) ≤
        (1 / (1 - ρ)) *
          |gaussianBoundaryFunctional (n := n) (A := A)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|

/--
Set-level form in which the test field may depend on `(A,B)`. It is inconsistent
(`not_setLevelPoincareGMTBoundaryFunctionalExistsField`).
-/
def SetLevelPoincareGMTBoundaryFunctionalExistsField
    (ρ : ℝ) : Prop :=
  ∀ A : Set (Fin n → ℝ), ∀ B : Set (Fin n → ℝ),
    MeasurableSet A →
      ∃ F : GaussianTestField n,
        gaussianMeasure' n (symmDiff A B) ≤
          (1 / (1 - ρ)) *
            |gaussianBoundaryFunctional (n := n) (A := A)
                (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|

/--
Set-level form on the superlevel family of a fixed `f`: for each halfspace `(a,b)`, there is one
field `F` that works for all levels `u ∈ (0,1]`. It is inconsistent for `[0,1]`-valued `f`
(`not_setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevels_of_range`).
-/
def SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevels
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ) : Prop :=
  ∀ a : Fin n → ℝ, ∀ b : ℝ,
    ∃ F : GaussianTestField n,
      ∀ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 →
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ≤
          (1 / (1 - ρ)) *
            |gaussianBoundaryFunctional (n := n)
                (A := Gaussian.superlevelSet (n := n) f u)
                (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|

/--
Set-level form for a fixed target halfspace `(a,b)`: one witness field works for all levels
`u ∈ (0,1]`. Asserting it for every `(a,b)` is inconsistent
(`not_setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAt_family_of_range`).
-/
def SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAt
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ)
    (a : Fin n → ℝ)
    (b : ℝ) : Prop :=
  ∃ F : GaussianTestField n,
    ∀ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 →
      gaussianMeasure' n
        (symmDiff (Gaussian.superlevelSet (n := n) f u)
          ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ≤
        (1 / (1 - ρ)) *
          |gaussianBoundaryFunctional (n := n)
              (A := Gaussian.superlevelSet (n := n) f u)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|

/--
Pointwise existential-field per-level boundary-functional inequality: for every halfspace and every
level there is a test field. It is inconsistent when `f` has a global upper bound `< 1`
(`not_perLevelPoincareGMTBoundaryFunctionalPointwiseExistsField_of_upperBound`).
-/
def PerLevelPoincareGMTBoundaryFunctionalPointwiseExistsField
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ) : Prop :=
  ∀ a : Fin n → ℝ, ∀ b : ℝ, ∀ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 →
    ∃ F : GaussianTestField n,
      gaussianMeasure' n
        (symmDiff (Gaussian.superlevelSet (n := n) f u)
          ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ≤
        (1 / (1 - ρ)) *
          |gaussianBoundaryFunctional (n := n)
              (A := Gaussian.superlevelSet (n := n) f u)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|

/--
`SetLevelPoincareGMTBoundaryFunctional` is inconsistent for every `ρ` and `F` (take `A = ∅`,
`B = univ`: the left side is `1` and the boundary functional of `∅` is `0`).
-/
theorem not_setLevelPoincareGMTBoundaryFunctional
    (ρ : ℝ) (F : GaussianTestField n) :
    ¬ SetLevelPoincareGMTBoundaryFunctional (n := n) ρ F := by
  intro hset
  have h0 :
      gaussianMeasure' n
          (symmDiff (∅ : Set (Fin n → ℝ)) (Set.univ : Set (Fin n → ℝ))) ≤
        (1 / (1 - ρ)) *
          |gaussianBoundaryFunctional (n := n) (A := (∅ : Set (Fin n → ℝ)))
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| :=
    hset (∅ : Set (Fin n → ℝ)) (Set.univ : Set (Fin n → ℝ)) (by simp)
  have hsymm : symmDiff (∅ : Set (Fin n → ℝ)) (Set.univ : Set (Fin n → ℝ)) = Set.univ := by
    ext x
    simp [symmDiff]
  have hleft : gaussianMeasure' n
      (symmDiff (∅ : Set (Fin n → ℝ)) (Set.univ : Set (Fin n → ℝ))) = 1 := by
    simpa [hsymm] using (gaussianMeasure'_univ (n := n))
  have hright :
      (1 / (1 - ρ)) *
          |gaussianBoundaryFunctional (n := n) (A := (∅ : Set (Fin n → ℝ)))
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| = 0 := by
    have hbf0 :
        gaussianBoundaryFunctional (n := n) (A := (∅ : Set (Fin n → ℝ)))
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) = 0 :=
      gaussianBoundaryFunctional_empty (n := n) (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))
    simp [hbf0]
  have : (1 : ℝ) ≤ 0 := by
    have h0' : 1 ≤ (1 / (1 - ρ)) * |gaussianBoundaryFunctional (n := n) (A := (∅ : Set (Fin n → ℝ)))
        (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| := by
      simpa [hleft] using h0
    exact hright ▸ h0'
  linarith

/-- `SetLevelPoincareGMTBoundaryFunctionalExistsField ρ` is inconsistent for every `ρ`
(take `A = ∅`, `B = univ`). -/
theorem not_setLevelPoincareGMTBoundaryFunctionalExistsField
    (ρ : ℝ) :
    ¬ SetLevelPoincareGMTBoundaryFunctionalExistsField (n := n) ρ := by
  intro hset
  rcases hset (∅ : Set (Fin n → ℝ)) (Set.univ : Set (Fin n → ℝ)) (by simp) with ⟨F, h0⟩
  have hsymm : symmDiff (∅ : Set (Fin n → ℝ)) (Set.univ : Set (Fin n → ℝ)) = Set.univ := by
    ext x
    simp [symmDiff]
  have hleft : gaussianMeasure' n
      (symmDiff (∅ : Set (Fin n → ℝ)) (Set.univ : Set (Fin n → ℝ))) = 1 := by
    simpa [hsymm] using (gaussianMeasure'_univ (n := n))
  have hright :
      (1 / (1 - ρ)) *
          |gaussianBoundaryFunctional (n := n) (A := (∅ : Set (Fin n → ℝ)))
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| = 0 := by
    have hbf0 :
        gaussianBoundaryFunctional (n := n) (A := (∅ : Set (Fin n → ℝ)))
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) = 0 :=
      gaussianBoundaryFunctional_empty (n := n) (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))
    simp [hbf0]
  have : (1 : ℝ) ≤ 0 := by
    have h0' : 1 ≤ (1 / (1 - ρ)) * |gaussianBoundaryFunctional (n := n) (A := (∅ : Set (Fin n → ℝ)))
        (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| := by
      simpa [hleft] using h0
    exact hright ▸ h0'
  linarith

/-- For `[0,1]`-valued `f`, `SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevels f ρ` is
inconsistent: at level `u = 1` the superlevel set is empty, and for `a = 0`, `b = 0` the
halfspace is `univ`. -/
theorem not_setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevels_of_range
    (f : (Fin n → ℝ) → ℝ)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ρ : ℝ) :
    ¬ SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevels (n := n) f ρ := by
  intro hset
  let a0 : Fin n → ℝ := fun _ => 0
  rcases hset a0 0 with ⟨F, hF⟩
  have hu1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by simp
  have h0 := hF 1 hu1
  have hsuper_empty : Gaussian.superlevelSet (n := n) f (1 : ℝ) = (∅ : Set (Fin n → ℝ)) := by
    ext x
    constructor
    · intro hx
      exact (not_lt_of_ge (hf01 x).2 hx).elim
    · intro hx
      simp at hx
  have hhalf_univ :
      ({x | ∑ i : Fin n, a0 i * x i ≥ (0 : ℝ)} : Set (Fin n → ℝ)) = Set.univ := by
    ext x
    simp [a0]
  have hleft :
      gaussianMeasure' n
        (symmDiff (Gaussian.superlevelSet (n := n) f (1 : ℝ))
          ({x | ∑ i : Fin n, a0 i * x i ≥ (0 : ℝ)} : Set (Fin n → ℝ))) = 1 := by
    simp [hsuper_empty, hhalf_univ, gaussianMeasure'_univ, symmDiff]
  have hright :
      (1 / (1 - ρ)) *
          |gaussianBoundaryFunctional (n := n)
              (A := Gaussian.superlevelSet (n := n) f (1 : ℝ))
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| = 0 := by
    have hbf0 :
        gaussianBoundaryFunctional (n := n)
          (A := Gaussian.superlevelSet (n := n) f (1 : ℝ))
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) = 0 := by
      simpa [hsuper_empty] using
        (gaussianBoundaryFunctional_empty (n := n) (F := (F : (Fin n → ℝ) → (Fin n → ℝ))))
    simp [hbf0]
  have : (1 : ℝ) ≤ 0 := by
    have h0' : 1 ≤ (1 / (1 - ρ)) *
      |gaussianBoundaryFunctional (n := n)
          (A := Gaussian.superlevelSet (n := n) f (1 : ℝ))
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| := by
      simpa [hleft] using h0
    exact hright ▸ h0'
  linarith

/--
The full family `∀ a b, SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAt f ρ a b`
is inconsistent for `[0,1]`-valued `f`: specializing to `a = 0`, `b = 0` yields the same
obstruction as `not_setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevels_of_range`.
-/
theorem not_setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAt_family_of_range
    (f : (Fin n → ℝ) → ℝ)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ρ : ℝ)
    (hset_at :
      ∀ a : Fin n → ℝ, ∀ b : ℝ,
        SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAt
          (n := n) f ρ a b) :
    False := by
  have hset_super :
      SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevels (n := n) f ρ := by
    intro a b
    exact hset_at a b
  exact (not_setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevels_of_range
    (n := n) (f := f) (hf01 := hf01) (ρ := ρ)) hset_super

/--
`PerLevelPoincareGMTBoundaryFunctionalPointwiseExistsField f ρ` is inconsistent when `f` has a
global upper bound `1 - ε < 1`: at a level above that bound the superlevel set is empty, and the
halfspace with `a = 0`, `b = 0` is `univ`.
-/
theorem not_perLevelPoincareGMTBoundaryFunctionalPointwiseExistsField_of_upperBound
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ)
    (ε : ℝ)
    (hupper : ∀ x, f x ≤ 1 - ε)
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) :
    ¬ PerLevelPoincareGMTBoundaryFunctionalPointwiseExistsField (n := n) f ρ := by
  intro hper
  let a0 : Fin n → ℝ := fun _ => 0
  let u0 : ℝ := 1 - ε / 2
  have hu0_mem : u0 ∈ Set.Ioc (0 : ℝ) 1 := by
    constructor
    · dsimp [u0]
      nlinarith [hε1]
    · dsimp [u0]
      linarith [hε0]
  rcases hper a0 0 u0 hu0_mem with ⟨F, hF⟩
  have hsuper_empty : Gaussian.superlevelSet (n := n) f u0 = (∅ : Set (Fin n → ℝ)) := by
    ext x
    constructor
    · intro hx
      have hxle : f x ≤ 1 - ε := hupper x
      have hlt : ¬ u0 < f x := by
        have : u0 > 1 - ε := by
          dsimp [u0]
          linarith [hε0]
        linarith
      exact (hlt hx).elim
    · intro hx
      simp at hx
  have hhalf_univ :
      ({x | ∑ i : Fin n, a0 i * x i ≥ (0 : ℝ)} : Set (Fin n → ℝ)) = Set.univ := by
    ext x
    simp [a0]
  have hleft :
      gaussianMeasure' n
        (symmDiff (Gaussian.superlevelSet (n := n) f u0)
          ({x | ∑ i : Fin n, a0 i * x i ≥ (0 : ℝ)} : Set (Fin n → ℝ))) = 1 := by
    simp [hsuper_empty, hhalf_univ, gaussianMeasure'_univ, symmDiff]
  have hright :
      (1 / (1 - ρ)) *
          |gaussianBoundaryFunctional (n := n)
              (A := Gaussian.superlevelSet (n := n) f u0)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| = 0 := by
    have hbf0 :
        gaussianBoundaryFunctional (n := n)
          (A := Gaussian.superlevelSet (n := n) f u0)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) = 0 := by
      simpa [hsuper_empty] using
        (gaussianBoundaryFunctional_empty (n := n) (F := (F : (Fin n → ℝ) → (Fin n → ℝ))))
    simp [hbf0]
  have : (1 : ℝ) ≤ 0 := by
    have h0' : 1 ≤ (1 / (1 - ρ)) *
      |gaussianBoundaryFunctional (n := n)
          (A := Gaussian.superlevelSet (n := n) f u0)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| := by
      simpa [hleft] using hF
    exact hright ▸ h0'
  linarith

/--
Epsilon-removal for the set-level Poincaré/GMT inequality: if `lhs ≤ rhs + ε` for every
`ε > 0`, then `SetLevelPoincareGMTBoundaryFunctional ρ F` holds.
-/
lemma setLevelPoincareGMTBoundaryFunctional_of_epsApprox
    (ρ : ℝ) (F : GaussianTestField n)
    (happrox :
      ∀ A : Set (Fin n → ℝ), ∀ B : Set (Fin n → ℝ), ∀ _hA : MeasurableSet A,
        ∀ ε > 0,
          gaussianMeasure' n (symmDiff A B) ≤
            (1 / (1 - ρ)) *
              |gaussianBoundaryFunctional (n := n) (A := A)
                  (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| + ε) :
    SetLevelPoincareGMTBoundaryFunctional (n := n) ρ F := by
  intro A B hA
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  exact happrox A B hA ε hε

/--
One `ε/3` approximation step for the set-level inequality: if passing from `A` to an approximant
`Aε` costs `ε/3` in `γ(· △ B)`, the inequality holds on `Aε` up to `ε/3`, and the boundary
functional of `Aε` exceeds that of `A` by at most `(1 - ρ) ε/3`, then for `ρ < 1`
`γ(A △ B) ≤ (1/(1-ρ)) |∫_{∂A} ⟨ν_A, F⟩| + ε`.
-/
lemma setLevelPoincareGMT_epsStep_of_transfer
    (ρ : ℝ)
    (hρ : ρ < 1)
    (A B Aε : Set (Fin n → ℝ))
    (F : GaussianTestField n)
    (ε : ℝ)
    (hε : 0 < ε)
    (htransfer :
      gaussianMeasure' n (symmDiff A B) ≤ gaussianMeasure' n (symmDiff Aε B) + ε / 3)
    (happrox_Aε :
      gaussianMeasure' n (symmDiff Aε B) ≤
        (1 / (1 - ρ)) *
          |gaussianBoundaryFunctional (n := n) (A := Aε)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| + ε / 3)
    (hbf_transfer :
      |gaussianBoundaryFunctional (n := n) (A := Aε)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| ≤
        |gaussianBoundaryFunctional (n := n) (A := A)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| + (1 - ρ) * (ε / 3)) :
    gaussianMeasure' n (symmDiff A B) ≤
      (1 / (1 - ρ)) *
        |gaussianBoundaryFunctional (n := n) (A := A)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| + ε := by
  let c : ℝ := 1 / (1 - ρ)
  have h1mρ : 0 < 1 - ρ := by linarith
  have h1mρ_ne : (1 - ρ) ≠ 0 := by linarith
  have hfactor_nonneg : 0 ≤ c := by
    unfold c
    exact one_div_nonneg.2 h1mρ.le
  have hmul :
      c *
          |gaussianBoundaryFunctional (n := n) (A := Aε)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| ≤
        c *
          (|gaussianBoundaryFunctional (n := n) (A := A)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| + (1 - ρ) * (ε / 3)) := by
    exact mul_le_mul_of_nonneg_left hbf_transfer hfactor_nonneg
  have hstep1 :
      gaussianMeasure' n (symmDiff A B) ≤
        c * |gaussianBoundaryFunctional (n := n) (A := Aε)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| + (2 * ε / 3) := by
    have happrox_Aε' :
        gaussianMeasure' n (symmDiff Aε B) ≤
          c * |gaussianBoundaryFunctional (n := n) (A := Aε)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| + ε / 3 := by
      simpa [c] using happrox_Aε
    linarith
  have hstep2 :
      gaussianMeasure' n (symmDiff A B) ≤
        c * (|gaussianBoundaryFunctional (n := n) (A := A)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| + (1 - ρ) * (ε / 3)) + (2 * ε / 3) := by
    linarith
  have hconst :
      c * (1 - ρ) * (ε / 3) = ε / 3 := by
    unfold c
    field_simp [h1mρ_ne]
  calc
    gaussianMeasure' n (symmDiff A B)
        ≤ c * (|gaussianBoundaryFunctional (n := n) (A := A)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| + (1 - ρ) * (ε / 3)) + (2 * ε / 3) := hstep2
    _ = c * |gaussianBoundaryFunctional (n := n) (A := A)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| + (c * (1 - ρ) * (ε / 3) + (2 * ε / 3)) := by ring
    _ = c * |gaussianBoundaryFunctional (n := n) (A := A)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| + (ε / 3 + (2 * ε / 3)) := by simp [hconst]
    _ = c * |gaussianBoundaryFunctional (n := n) (A := A)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| + ε := by ring
    _ = (1 / (1 - ρ)) *
          |gaussianBoundaryFunctional (n := n) (A := A)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| + ε := by simp [c]

/--
The `ε/3` approximation step of `setLevelPoincareGMT_epsStep_of_transfer`, with the transfer from
`A` to `Aε` derived from `γ(A △ Aε) ≤ ε/3` by the triangle inequality for `γ(· △ ·)`.
-/
lemma setLevelPoincareGMT_epsStep_of_symmDiff_transfer
    (ρ : ℝ)
    (hρ : ρ < 1)
    (A B Aε : Set (Fin n → ℝ))
    (F : GaussianTestField n)
    (ε : ℝ)
    (hε : 0 < ε)
    (hAAε :
      gaussianMeasure' n (symmDiff A Aε) ≤ ε / 3)
    (happrox_Aε :
      gaussianMeasure' n (symmDiff Aε B) ≤
        (1 / (1 - ρ)) *
          |gaussianBoundaryFunctional (n := n) (A := Aε)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| + ε / 3)
    (hbf_transfer :
      |gaussianBoundaryFunctional (n := n) (A := Aε)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| ≤
        |gaussianBoundaryFunctional (n := n) (A := A)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| + (1 - ρ) * (ε / 3)) :
    gaussianMeasure' n (symmDiff A B) ≤
      (1 / (1 - ρ)) *
        |gaussianBoundaryFunctional (n := n) (A := A)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| + ε := by
  refine setLevelPoincareGMT_epsStep_of_transfer (n := n)
    (ρ := ρ) (hρ := hρ) (A := A) (B := B) (Aε := Aε) (F := F) (ε := ε) (hε := hε) ?_
    (happrox_Aε := happrox_Aε) (hbf_transfer := hbf_transfer)
  exact setLevelPoincareGMT_transfer_from_symmDiff (n := n) (A := A) (B := B) (Aε := Aε)
    (ε := ε) hAAε

/--
The set-level inequality with a fixed field `F` implies the per-level a.e. form
`PerLevelPoincareGMTBoundaryFunctionalAE f ρ F` for measurable `f`. The hypothesis is
inconsistent (`not_setLevelPoincareGMTBoundaryFunctional`), so this theorem is vacuous.
-/
theorem perLevelPoincareGMTBoundaryFunctionalAE_of_setLevel
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ)
    (F : GaussianTestField n)
    (hf_meas : Measurable f)
    (hset :
      SetLevelPoincareGMTBoundaryFunctional (n := n) ρ F) :
    PerLevelPoincareGMTBoundaryFunctionalAE (n := n) f ρ F :=
  perLevelPoincareGMTBoundaryFunctionalAE_of_setLevelPoincare
    (n := n) (f := f) (ρ := ρ) (F := F)
    (hf_meas := hf_meas)
    (hset_poincare := hset)

/-- The set-level existential form specializes to the superlevel sets of a measurable `f` at every
level `u ∈ (0,1]`. The hypothesis is inconsistent
(`not_setLevelPoincareGMTBoundaryFunctionalExistsField`). -/
theorem perLevelPoincareGMTBoundaryFunctionalPointwiseExistsField_of_setLevel
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ)
    (hf_meas : Measurable f)
    (hset :
      SetLevelPoincareGMTBoundaryFunctionalExistsField (n := n) ρ) :
    ∀ a : Fin n → ℝ, ∀ b : ℝ, ∀ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 →
      ∃ F : GaussianTestField n,
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ≤
          (1 / (1 - ρ)) *
            |gaussianBoundaryFunctional (n := n) (A := Gaussian.superlevelSet (n := n) f u)
                (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| := by
  intro a b u hu
  exact hset
    (Gaussian.superlevelSet (n := n) f u)
    ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))
    (measurableSet_superlevelSet (n := n) hf_meas u)

/-- As `perLevelPoincareGMTBoundaryFunctionalPointwiseExistsField_of_setLevel`, for every level
`u`. The hypothesis is inconsistent (`not_setLevelPoincareGMTBoundaryFunctionalExistsField`). -/
theorem perLevelPoincareGMTBoundaryFunctionalPointwiseExistsField_of_setLevel_all_u
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ)
    (hf_meas : Measurable f)
    (hset :
      SetLevelPoincareGMTBoundaryFunctionalExistsField (n := n) ρ) :
    ∀ a : Fin n → ℝ, ∀ b : ℝ, ∀ u : ℝ,
      ∃ F : GaussianTestField n,
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ≤
          (1 / (1 - ρ)) *
            |gaussianBoundaryFunctional (n := n) (A := Gaussian.superlevelSet (n := n) f u)
                (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| := by
  intro a b u
  exact hset
    (Gaussian.superlevelSet (n := n) f u)
    ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))
    (measurableSet_superlevelSet (n := n) hf_meas u)

/-- The superlevel-family form implies the per-level a.e. existential-field form. For
`[0,1]`-valued `f` the hypothesis is inconsistent
(`not_setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevels_of_range`). -/
theorem perLevelPoincareGMTBoundaryFunctionalAEExistsField_of_setLevelOnSuperlevels
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ)
    (hset :
      SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevels (n := n) f ρ) :
    PerLevelPoincareGMTBoundaryFunctionalAEExistsField (n := n) f ρ := by
  intro a b
  rcases hset a b with ⟨F, hF⟩
  refine ⟨F, ?_⟩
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
    (hpoint := hF)

/--
Section 6 sharp symmetric-difference bound `∫₀¹ γ({f>u} △ B) du ≤ η²` (with
`η = section6Eta ρ δ r t f`) for every halfspace `B`, from the set-level existential form of the
Poincaré/GMT inequality and a gradient bound `∫ ‖∇f‖ ≤ (1 - ρ) η²`. The test field may depend on
the level. Its hypothesis is inconsistent (`not_setLevelPoincareGMTBoundaryFunctionalExistsField`),
so this theorem is vacuous.
-/
theorem section6_hsymm_sharp_from_strictCoarea_profile_of_setLevelPoincareGMTBoundaryFunctionalExistsField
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
    (hset :
      SetLevelPoincareGMTBoundaryFunctionalExistsField (n := n) ρ)
    (hgrad_budget :
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    ∀ a : Fin n → ℝ, ∀ b : ℝ,
      (∫ u in Set.Ioc (0 : ℝ) 1,
          gaussianMeasure' n
            (symmDiff (Gaussian.superlevelSet (n := n) f u)
              ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤
        (section6Eta (n := n) ρ δ r t f) ^ 2 := by
  exact section6_hsymm_sharp_from_strictCoarea_profile_of_perLevelPoincareGMTBoundaryFunctionalPointwiseExistsField
    (n := n) (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (hρ := hρ)
    (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf01 := hf01)
    (hf_grad_int := hf_grad_int)
    (hperlevel_pointwise_exists :=
      perLevelPoincareGMTBoundaryFunctionalPointwiseExistsField_of_setLevel_all_u
        (n := n) (f := f) (ρ := ρ) (hf_meas := hf_meas) (hset := hset))
    (hgrad_budget := hgrad_budget)

/--
Section 6 sharp symmetric-difference bound `∫₀¹ γ({f>u} △ B) du ≤ η²` for one fixed halfspace
`B = {⟪a, x⟫ ≥ b}`, from `SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAt f ρ a b`
and the gradient bound `∫ ‖∇f‖ ≤ (1 - ρ) η²`, where `η = section6Eta ρ δ r t f`.
-/
theorem section6_hsymm_sharp_from_strictCoarea_profile_of_setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAt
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
    (hset_at :
      SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAt
        (n := n) f ρ a b)
    (hgrad_budget :
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    (∫ u in Set.Ioc (0 : ℝ) 1,
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤
      (section6Eta (n := n) ρ δ r t f) ^ 2 := by
  rcases hset_at with ⟨F, hF⟩
  exact section6_hsymm_sharp_from_strictCoarea_profile_of_perLevelPoincareGMTBoundaryFunctionalAEExistsFieldAt
    (n := n) (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (hρ := hρ)
    (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf01 := hf01)
    (hf_grad_int := hf_grad_int) (a := a) (b := b)
    (hperlevel_ae_at := ⟨F, section6_ae_of_pointwise_Ioc
      (lhs := fun u : ℝ =>
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))))
      (rhs := fun u : ℝ =>
        (1 / (1 - ρ)) *
          |gaussianBoundaryFunctional (n := n)
              (A := Gaussian.superlevelSet (n := n) f u)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|)
      (hpoint := hF)⟩)
    (hgrad_budget := hgrad_budget)

/--
The fixed-halfspace set-level form, assumed for every `(a, b)`, gives for each `(a, b)` one test
field for which the per-level inequality holds at every level `u ∈ (0,1)`. For `[0,1]`-valued `f`
the hypothesis is inconsistent
(`not_setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAt_family_of_range`).
-/
theorem perLevelPoincareGMTBoundaryFunctionalFixedOnIoo_of_setLevelOnSuperlevelsAt
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ)
    (hset_at :
      ∀ a : Fin n → ℝ, ∀ b : ℝ,
        SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAt
          (n := n) f ρ a b) :
    ∀ a : Fin n → ℝ, ∀ b : ℝ,
      ∃ F : GaussianTestField n,
        ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 →
          gaussianMeasure' n
            (symmDiff (Gaussian.superlevelSet (n := n) f u)
              ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ≤
            (1 / (1 - ρ)) *
              |gaussianBoundaryFunctional (n := n)
                  (A := Gaussian.superlevelSet (n := n) f u)
                  (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| := by
  intro a b
  rcases hset_at a b with ⟨F, hF⟩
  refine ⟨F, ?_⟩
  intro u hu
  exact hF u ⟨hu.1, hu.2.le⟩

/--
The per-level a.e. existential-field form `PerLevelPoincareGMTBoundaryFunctionalAEExistsField f ρ`
from the fixed-halfspace set-level form assumed for every `(a, b)`, for `C¹`, `[0,1]`-valued `f`
with integrable gradient. Since `f` is `[0,1]`-valued, the hypothesis `hset_at` is inconsistent
(`not_setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAt_family_of_range`), so this
theorem is vacuous.
-/
theorem perLevelPoincareGMTBoundaryFunctionalAEExistsField_of_setLevelOnSuperlevelsAt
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
    (hset_at :
      ∀ a : Fin n → ℝ, ∀ b : ℝ,
        SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAt
          (n := n) f ρ a b) :
    PerLevelPoincareGMTBoundaryFunctionalAEExistsField (n := n) f ρ := by
  exact perLevelPoincareGMTBoundaryFunctionalAEExistsField_of_contDiff
    (n := n) (f := f) (ρ := ρ) (hρ := hρ)
    (hf_meas := hf_meas) (hf_smooth := hf_smooth)
    (hf01 := hf01) (hf_grad_int := hf_grad_int)
    (hperlevel_exists_fixedOnIoo :=
      perLevelPoincareGMTBoundaryFunctionalFixedOnIoo_of_setLevelOnSuperlevelsAt
        (n := n) (f := f) (ρ := ρ) (hset_at := hset_at))

end Gaussian.RobustBorell
