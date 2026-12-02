import Gaussian.RobustBorell.Epigraph.Reduction
import Gaussian.Bivariate.Decomposition

/-!
# Flipping the head coordinate

The epigraph argument uses the epigraph set
`E(f) = {y : ℝⁿ⁺¹ | y 0 ≤ Φ⁻¹(f(tail y))}`.

To handle complements (and an approximating halfspace whose head coefficient has the wrong sign),
it uses the involution `flipHead : (z,x) ↦ (-z,x)` that negates only the head coordinate.

This file proves:

* the standard Gaussian measure on `Fin (n+1) → ℝ` is invariant under `flipHead`;
* the epigraph set of `1 - f` pulls back under `flipHead` to the hypograph set `H(f)` of `f`.

That `H(f)` agrees with the complement of `E(f)` up to a null set is proved in
`Gaussian.RobustBorell.Epigraph.Complement`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "γ1" =>
  (ProbabilityTheory.gaussianReal 0 1)

local notation3 "γn1" =>
  (MeasureTheory.Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.gaussianReal 0 1))

/-- The involution `(z, x) ↦ (-z, x)` of `ℝⁿ⁺¹`, which negates the head coordinate `y 0`. -/
def flipHead (y : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i => if _ : i = 0 then -y 0 else y i

lemma flipHead_apply_zero (y : Fin (n + 1) → ℝ) : flipHead (n := n) y 0 = -y 0 := by
  simp [flipHead]

lemma flipHead_apply_succ (y : Fin (n + 1) → ℝ) (i : Fin n) :
    flipHead (n := n) y (Fin.succ i) = y (Fin.succ i) := by
  have : (Fin.succ i : Fin (n + 1)) ≠ 0 := by exact Fin.succ_ne_zero i
  simp [flipHead, this]

lemma measurable_flipHead : Measurable (flipHead (n := n)) := by
  classical
  -- Coordinatewise measurability.
  refine Measurable.of_eval (fun i => ?_)
  by_cases hi : i = 0
  · subst i
    have hmeas : Measurable (fun y : Fin (n + 1) → ℝ => y 0) := measurable_pi_apply 0
    change Measurable (fun y : Fin (n + 1) → ℝ => -y 0)
    exact hmeas.neg
  · -- For `i ≠ 0`, this is just `y ↦ y i`.
    have : (fun y : Fin (n + 1) → ℝ => flipHead (n := n) y i) = fun y => y i := by
      funext y; simp [flipHead, hi]
    simpa [this] using (measurable_pi_apply i)

/-- The standard Gaussian measure on `ℝⁿ⁺¹` is invariant under `flipHead`. -/
lemma gaussian_pi_map_flipHead :
    (γn1).map (flipHead (n := n)) = γn1 := by
  classical
  -- Use `Measure.pi_map_pi` with a coordinatewise map: neg at `0`, id elsewhere.
  let f : Fin (n + 1) → (ℝ → ℝ) :=
    fun i => if i = 0 then (fun x : ℝ => -x) else fun x : ℝ => x
  have hf_meas : ∀ i : Fin (n + 1), AEMeasurable (f i) γ1 := by
    intro i
    by_cases hi : i = 0
    · subst hi
      simpa [f] using (measurable_neg : Measurable (fun x : ℝ => -x)).aemeasurable
    · -- the identity on coordinates `i ≠ 0`
      have hid : AEMeasurable (fun x : ℝ => x) γ1 :=
        (measurable_id : Measurable (fun x : ℝ => x)).aemeasurable
      simpa [f, hi] using hid

  have hmap :
      (γn1).map (fun y : Fin (n + 1) → ℝ => fun i => f i (y i)) =
        MeasureTheory.Measure.pi (fun i : Fin (n + 1) => (γ1).map (f i)) := by
    simpa using (MeasureTheory.Measure.pi_map_pi
      (μ := fun _ : Fin (n + 1) => γ1)
      (f := fun i : Fin (n + 1) => f i) hf_meas)

  -- Identify the map with `flipHead`.
  have hflip :
      (fun y : Fin (n + 1) → ℝ => fun i => f i (y i)) = flipHead (n := n) := by
    funext y i
    by_cases hi : i = 0
    · subst hi; simp [flipHead, f]
    · simp [flipHead, f, hi]

  -- Simplify the target product measures.
  have hpi :
      (MeasureTheory.Measure.pi (fun i : Fin (n + 1) => (γ1).map (f i))) = γn1 := by
    -- Show that `(fun i => (γ1).map (f i)) = (fun _ => γ1)` by funext.
    have heq : (fun i : Fin (n + 1) => (γ1).map (f i)) = (fun _ => γ1) := by
      funext i
      by_cases hi : i = 0
      · subst hi
        simp only [f, ↓reduceIte]
        have : (γ1).map (fun x => -x) = γ1 := by
          have h := ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
          simp only [neg_zero] at h
          exact h
        exact this
      · -- `map id = id` on coordinates `i ≠ 0`
        simp only [f, hi, ↓reduceIte, Measure.map_id']
    rw [heq]

  simpa [hflip] using (hmap.trans hpi)

/-- `flipHead` preserves the standard Gaussian measure of measurable sets. -/
lemma gaussianMeasure'_preimage_flipHead
    (S : Set (Fin (n + 1) → ℝ)) (hS : MeasurableSet S) :
    gaussianMeasure' (n + 1) ((flipHead (n := n)) ⁻¹' S) =
      gaussianMeasure' (n + 1) S := by
  -- `μ(preimage) = (μ.map f)(S)`.
  have hmeas : Measurable (flipHead (n := n)) := measurable_flipHead (n := n)
  have :
      γn1 ((flipHead (n := n)) ⁻¹' S) = ((γn1).map (flipHead (n := n))) S := by
    rw [MeasureTheory.Measure.map_apply hmeas hS]
  -- Invariance of the Gaussian product measure under `flipHead`.
  simp [gaussianMeasure', this, gaussian_pi_map_flipHead (n := n)]

/-! ## Hypograph sets -/

/-- The vertical hypograph set `H(f) = {y | Φ⁻¹(f(tail y)) ≤ y 0}`. -/
def hypographSet (f : (Fin n → ℝ) → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {y | stdNormalQuantile (f (tail0 (n := n) y)) ≤ y 0}

/-- For `0 < f < 1`, the preimage under `flipHead` of the epigraph set of `1 - f` is the
hypograph set `H(f)`, by `Φ⁻¹(1-p) = -Φ⁻¹(p)`. -/
lemma flipHead_preimage_epigraphSet_one_sub_eq_hypographSet
    (f : (Fin n → ℝ) → ℝ) (hf_strict : ∀ x, 0 < f x ∧ f x < 1) :
    (flipHead (n := n)) ⁻¹' (epigraphSet (n := n) (fun x => 1 - f x)) =
      hypographSet (n := n) f := by
  classical
  ext y
  -- `flipHead` does not change the tail.
  have htail : tail0 (n := n) (flipHead (n := n) y) = tail0 (n := n) y := by
    funext i
    simp [tail0, flipHead_apply_succ]
  -- Use the quantile symmetry `Φ⁻¹(1-p) = -Φ⁻¹(p)`.
  have hx := hf_strict (tail0 (n := n) y)
  have hq :
      stdNormalQuantile (1 - f (tail0 (n := n) y)) = -stdNormalQuantile (f (tail0 (n := n) y)) :=
    stdNormalQuantile_one_sub (f (tail0 (n := n) y)) hx.1 hx.2

  simp only [Set.mem_preimage, epigraphSet, hypographSet, Set.mem_ofPred_eq,
    flipHead_apply_zero, htail]
  rw [hq]
  constructor
  · intro h; linarith
  · intro h; linarith

end

end Gaussian.RobustBorell
