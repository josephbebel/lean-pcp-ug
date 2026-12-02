import Gaussian.RobustBorell.Epigraph.Reduction
import Gaussian.Measure.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Graph sets are Gaussian-null

The epigraph argument replaces sets defined with `≤` by their complements or by the corresponding
sets defined with `≥`; the two differ only where equality holds.

This file proves that the graph set

`{y : ℝⁿ⁺¹ | y 0 = h(tail y)}`

has Gaussian measure zero for every measurable `h` (`gaussianMeasure'_graphSet_eq_zero`). As a
consequence, the hypograph set `{h(tail y) ≤ y 0}` differs from the complement of the epigraph set
`{y 0 ≤ h(tail y)}` by a null set
(`gaussianMeasure'_symmDiff_hypographSet'_compl_epigraphSet_eq_zero`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "γ1" =>
  (ProbabilityTheory.gaussianReal 0 1)

local notation3 "γn" =>
  (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

local notation3 "γn1" =>
  (MeasureTheory.Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.gaussianReal 0 1))

/-! ## Graph sets are null -/

/-- The graph set `{y | y 0 = h(tail0 y)}` in `ℝⁿ⁺¹`. -/
def graphSet (h : (Fin n → ℝ) → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {y | y 0 = h (tail0 (n := n) y)}

lemma measurableSet_graphSet (h : (Fin n → ℝ) → ℝ) (hh : Measurable h) :
    MeasurableSet (graphSet (n := n) h) := by
  classical
  unfold graphSet
  have htail : Measurable (tail0 (n := n)) := by
    unfold tail0
    exact Measurable.of_eval (fun i => measurable_pi_apply (Fin.succ i))
  have hh' : Measurable fun y : Fin (n + 1) → ℝ => h (tail0 (n := n) y) := hh.comp htail
  exact measurableSet_eq_fun (measurable_pi_apply (0 : Fin (n + 1))) hh'

/-- For measurable `h`, the graph set `{y | y 0 = h(tail y)}` has standard Gaussian measure `0`
in `ℝⁿ⁺¹`: each vertical section is a single point. -/
lemma gaussianMeasure'_graphSet_eq_zero (h : (Fin n → ℝ) → ℝ) (hh : Measurable h) :
    gaussianMeasure' (n + 1) (graphSet (n := n) h) = 0 := by
  classical
  -- Split `γⁿ⁺¹` as `γ1 × γn` via `piFinSuccAbove`.
  let e :
      (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have hmp :
      MeasureTheory.MeasurePreserving e (MeasureTheory.Measure.prod γ1 γn) γn1 := by
    simpa [e, MeasureTheory.Measure.prod] using
      (MeasureTheory.measurePreserving_piFinSuccAbove (μ := fun _ : Fin (n + 1) => γ1)
        (i := (0 : Fin (n + 1)))).symm

  have hgraph_meas : MeasurableSet (graphSet (n := n) h) :=
    measurableSet_graphSet (n := n) h hh

  -- Change variables along `e`.
  have hmap :
      γn1 (graphSet (n := n) h) =
        (MeasureTheory.Measure.prod γ1 γn) ((fun p : ℝ × (Fin n → ℝ) => e p) ⁻¹' graphSet (n := n) h) := by
    simpa using (hmp.measure_preimage (s := graphSet (n := n) h) hgraph_meas.nullMeasurableSet).symm

  -- Identify the preimage in split coordinates.
  have hpre :
      ((fun p : ℝ × (Fin n → ℝ) => e p) ⁻¹' graphSet (n := n) h) =
        {p : ℝ × (Fin n → ℝ) | p.1 = h p.2} := by
    ext p
    -- `e` sends `(z,x)` to the `Fin (n+1)` function with head `z` and tail `x`.
    simp only [Set.mem_preimage, graphSet, Set.mem_ofPred_eq, e]
    -- The tail of `(piFinSuccAbove ... 0).symm (z, x)` is `x`.
    have htail_eq : tail0 (n := n) ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm p) = p.2 := by
      unfold tail0
      ext i
      simp [MeasurableEquiv.piFinSuccAbove]
    have hhead_eq : ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm p) 0 = p.1 := by
      simp [MeasurableEquiv.piFinSuccAbove]
    simp only [htail_eq, hhead_eq]

  -- The product measure of `{(z,x) | z = h x}` is `0` since `γ1` has no atoms.
  have hprod0 :
      (MeasureTheory.Measure.prod γ1 γn) {p : ℝ × (Fin n → ℝ) | p.1 = h p.2} = 0 := by
    have hS : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 = h p.2} :=
      measurableSet_eq_fun measurable_fst (hh.comp measurable_snd)
    -- Integrate over the tail variable and use `measure_singleton` in the head coordinate.
    have happly :=
      (MeasureTheory.Measure.prod_apply_symm (μ := γ1) (ν := γn)
        (s := {p : ℝ × (Fin n → ℝ) | p.1 = h p.2}) hS)
    -- For each tail `x`, the section `{z | (z,x) ∈ S}` is the singleton `{h x}`.
    have hsec : ∀ x : Fin n → ℝ,
        γ1 {z : ℝ | (z, x) ∈ {p : ℝ × (Fin n → ℝ) | p.1 = h p.2}} = 0 := by
      intro x
      have heq : {z : ℝ | (z, x) ∈ {p : ℝ × (Fin n → ℝ) | p.1 = h p.2}} = {h x} := by
        ext z; simp
      rw [heq]
      -- Gaussian measure has no atoms, so singleton measure is zero.
      exact gaussianReal_std_measure_singleton (h x)
    rw [happly]
    have heq' : ∀ y : Fin n → ℝ, γ1 ((fun x => (x, y)) ⁻¹' {p | p.1 = h p.2}) = γ1 {h y} := by
      intro y
      have hset_eq : (fun x => (x, y)) ⁻¹' {p | p.1 = h p.2} = {h y} := by
        ext z
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      rw [hset_eq]
    simp only [heq']
    simp only [gaussianReal_std_measure_singleton]
    exact lintegral_zero

  -- Convert to `gaussianMeasure'` (toReal).
  have : (γn1 (graphSet (n := n) h)).toReal = 0 := by
    simp [hmap, hpre, hprod0]
  simpa [gaussianMeasure'] using this

/-! ## Epigraph/hypograph complements differ only on the boundary -/

/-- The vertical hypograph set `{y | h(tail y) ≤ y 0}`. -/
def hypographSet' (h : (Fin n → ℝ) → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {y | h (tail0 (n := n) y) ≤ y 0}

lemma hypographSet'_symmDiff_compl_epigraphSet_eq_graphSet (h : (Fin n → ℝ) → ℝ) :
    symmDiff (hypographSet' (n := n) h) (Set.compl {y | y 0 ≤ h (tail0 (n := n) y)}) =
      graphSet (n := n) h := by
  classical
  ext y
  -- With `A = hypographSet' h` and `B = {y | y 0 ≤ h(tail y)}ᶜ`: `y ∈ A ∆ B ↔ y 0 = h(tail y)`.
  constructor
  · intro hy
    rw [Set.mem_symmDiff] at hy
    rcases hy with ⟨hA, hnB⟩ | ⟨hB, hnA⟩
    · -- `y ∈ A \ B`: both inequalities hold
      have hle : h (tail0 (n := n) y) ≤ y 0 := hA
      have hge : y 0 ≤ h (tail0 (n := n) y) := not_not.mp hnB
      exact le_antisymm hge hle
    · -- `y ∈ B \ A`: the two strict inequalities contradict each other
      have hlt1 : h (tail0 (n := n) y) < y 0 := not_le.mp hB
      have hlt2 : y 0 < h (tail0 (n := n) y) := not_le.mp hnA
      exact False.elim (lt_irrefl _ (lt_trans hlt1 hlt2))
  · intro hy
    rw [Set.mem_symmDiff]
    left
    constructor
    · -- `y ∈ A`
      exact le_of_eq hy.symm
    · -- `y ∉ B`
      exact not_not.mpr (le_of_eq hy)

/-- For measurable `h`, the hypograph set `{h(tail y) ≤ y 0}` and the complement of the epigraph
set `{y 0 ≤ h(tail y)}` differ by a set of standard Gaussian measure `0`. -/
lemma gaussianMeasure'_symmDiff_hypographSet'_compl_epigraphSet_eq_zero
    (h : (Fin n → ℝ) → ℝ) (hh : Measurable h) :
    gaussianMeasure' (n + 1)
        (symmDiff (hypographSet' (n := n) h) (Set.compl {y | y 0 ≤ h (tail0 (n := n) y)})) = 0 := by
  -- The symmetric difference is exactly the graph boundary.
  have hEq := hypographSet'_symmDiff_compl_epigraphSet_eq_graphSet (n := n) h
  -- Apply the null graph lemma.
  simpa [hEq] using (gaussianMeasure'_graphSet_eq_zero (n := n) h hh)

end

end Gaussian.RobustBorell
