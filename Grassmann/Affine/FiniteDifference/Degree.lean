import Grassmann.Affine.FiniteDifference.Basic

/-!
# Finite-difference degree

The degree notion of the finite-difference low-degree test: `f` has degree at most `d`
(`DegreeLE d f`) if every `(d + 1)`-fold alternating cube sum of `f` vanishes. This file proves the
exact algebraic facts about it that do not need the polynomial characterization: constants have
degree `0` and degree-`0` functions are constant, the notion depends only on values, and a function
that agrees on every cube with a local function of zero alternating sum has degree `≤ d`.
-/

namespace Grassmann.Affine

noncomputable section

namespace FiniteDifference

variable {V K : Type*}

/--
Finite-difference degree at most `d`: every `(d + 1)`-dimensional Boolean-cube
alternating derivative vanishes.
-/
def DegreeLE [AddCommMonoid V] [Ring K] (d : ℕ) (f : V → K) : Prop :=
  ∀ (x : V) (dirs : Fin (d + 1) → V), alternatingCubeSum f x dirs = 0

/-- A constant function has finite-difference degree at most zero. -/
theorem degreeLE_zero_const [AddCommGroup V] [Ring K] (c : K) :
    DegreeLE (V := V) (K := K) 0 (fun _ : V => c) := by
  intro x dirs
  rw [alternatingCubeSum_fin_one]
  simp

/--
Exact degree-zero finite-difference characterization: a function whose first
additive derivative vanishes everywhere is constant.
-/
theorem exists_constant_of_degreeLE_zero
    [AddCommGroup V] [Ring K] [Nonempty V]
    {f : V → K} (hdeg : DegreeLE 0 f) :
    ∃ c : K, ∀ x : V, f x = c := by
  classical
  let x₀ : V := Classical.choice (inferInstance : Nonempty V)
  refine ⟨f x₀, ?_⟩
  intro x
  let dirs : Fin 1 → V := fun _ => x - x₀
  have hzero := hdeg x₀ dirs
  rw [alternatingCubeSum_fin_one] at hzero
  have hx : f (x₀ + dirs 0) = f x₀ := sub_eq_zero.mp hzero
  simpa [dirs] using hx

/-- Pointwise equality preserves finite-difference degree. -/
theorem degreeLE_of_eq [AddCommMonoid V] [Ring K]
    {d : ℕ} {f g : V → K} (hfg : ∀ x : V, f x = g x)
    (hg : DegreeLE d g) :
    DegreeLE d f := by
  intro x dirs
  have hsum := alternatingCubeSum_congr_on_vertices (K := K)
    (f := f) (g := g) (x := x) (dirs := dirs)
    (fun bits => hfg (cubePoint x dirs bits))
  rw [hsum]
  exact hg x dirs

/--
If every cube carries a local function with zero alternating sum, and `f` agrees with that local
function on all vertices of the cube, then `f` has finite-difference degree at most `d`.
-/
theorem degreeLE_of_local_models_on_cubes
    [AddCommMonoid V] [Ring K]
    {d : ℕ} (f : V → K) (localFn : V → (Fin (d + 1) → V) → V → K)
    (hlocalZero :
      ∀ (x : V) (dirs : Fin (d + 1) → V),
        alternatingCubeSum (localFn x dirs) x dirs = 0)
    (hagree :
      ∀ (x : V) (dirs : Fin (d + 1) → V) (bits : Fin (d + 1) → Bool),
        f (cubePoint x dirs bits) = localFn x dirs (cubePoint x dirs bits)) :
    DegreeLE d f := by
  intro x dirs
  have hsum := alternatingCubeSum_congr_on_vertices (K := K)
    (f := f) (g := localFn x dirs) (x := x) (dirs := dirs)
    (hagree x dirs)
  rw [hsum]
  exact hlocalZero x dirs

/--
A function of finite-difference degree at most `d` never rejects the
corresponding `(d + 1)`-fold derivative test.
-/
theorem not_sampleDerivativeReject_of_degreeLE
    {Sample : Type*} [AddCommMonoid V] [Ring K]
    {d : ℕ} {f : V → K} (hdeg : DegreeLE d f)
    (base : Sample → V) (dirs : Sample → Fin (d + 1) → V)
    (sample : Sample) :
    ¬ SampleDerivativeReject f base dirs sample := by
  intro hreject
  exact hreject (hdeg (base sample) (dirs sample))

end FiniteDifference

end

end Grassmann.Affine
