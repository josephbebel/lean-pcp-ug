import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.CompactlySupported
import ForMathlib.Topology.MetricSpace.DisjointThickenings

/-!
# Disjoint bump functions on finitely many compact sets

Given finitely many pairwise-disjoint compact sets `K i` in a locally compact metric space, with
open neighbourhoods `V i ⊇ K i`, `exists_cc_oneOn_isCompact_tsupport_subset_pairwiseDisjoint`
constructs bump functions `φ i : C_c(X,ℝ)` such that:

* `0 ≤ φ i ≤ 1`,
* `φ i = 1` on `K i`,
* `tsupport (φ i) ⊆ V i`,
* the topological supports `tsupport (φ i)` are pairwise disjoint.

It is used to approximate indicators of disjoint sets by compactly supported continuous functions
(`ForMathlib.Measure.exists_cc_Icc_integral_abs_indicator_sub_le_pairwiseDisjoint`) and, through
that, bounded vector fields on `ℝⁿ` by test fields (`Gaussian.Perimeter.TestField.Approx`):
because the supports are disjoint, a combination of the bumps with coefficient vectors of
Euclidean norm at most `1` still has pointwise Euclidean norm at most `1`.
-/

namespace ForMathlib

open Set _root_.Metric
open scoped CompactlySupported

noncomputable section

namespace Measure

open Topology

variable {ι X : Type*} [PseudoMetricSpace X] [T2Space X] [LocallyCompactSpace X]

/-- Disjoint bump functions supported in prescribed open neighbourhoods. For a finite index set
`t`, pairwise disjoint compact sets `K i` and open sets `V i ⊇ K i` (`i ∈ t`), there are
`φ i : C_c(X,ℝ)` with values in `[0,1]`, `φ i = 1` on `K i` and `tsupport (φ i) ⊆ V i` for
`i ∈ t`, and with pairwise disjoint topological supports on `t`.

The proof takes a uniform `δ > 0` for which the thickenings `thickening δ (K i)` are pairwise
disjoint and lie in `V i`, and applies Urysohn's lemma to `K i ⊆ thickening δ (K i)`. -/
theorem exists_cc_oneOn_isCompact_tsupport_subset_pairwiseDisjoint
    {t : Finset ι} (K V : ι → Set X)
    (hKc : ∀ i ∈ t, IsCompact (K i))
    (hVopen : ∀ i ∈ t, IsOpen (V i))
    (hKV : ∀ i ∈ t, K i ⊆ V i)
    (hdisj : (t : Set ι).Pairwise (fun i j => Disjoint (K i) (K j))) :
    ∃ φ : ι → C_c(X, ℝ),
      (∀ i ∈ t, (∀ x ∈ K i, (ContinuousMap.ofClass (φ i)) x = 1)) ∧
      (∀ i ∈ t, tsupport (ContinuousMap.ofClass (φ i)) ⊆ V i) ∧
      (∀ i ∈ t, ∀ x, (ContinuousMap.ofClass (φ i)) x ∈ Set.Icc (0 : ℝ) 1) ∧
      (t : Set ι).Pairwise (fun i j =>
        Disjoint (tsupport (ContinuousMap.ofClass (φ i))) (tsupport (ContinuousMap.ofClass (φ j)))) := by
  classical
  -- First get a uniform `δ` giving disjoint thickenings inside the prescribed opens.
  rcases ForMathlib.Metric.exists_thickening_pairwiseDisjoint_subset_of_isCompact (t := t) (K := K) (V := V)
      (hKc := hKc) (hVopen := hVopen) (hKV := hKV) (hdisj := hdisj) with
    ⟨δ, hδpos, hthick_sub, hthick_disj⟩
  -- Build bumps supported in `thickening δ (K i)` and hence in `V i`.
  have hthick_open : ∀ i ∈ t, IsOpen (Metric.thickening δ (K i)) := by
    intro i hi
    exact Metric.isOpen_thickening
  have hK_thick : ∀ i ∈ t, K i ⊆ Metric.thickening δ (K i) := by
    intro i hi
    exact Metric.self_subset_thickening hδpos (K i)
  -- Use Urysohn on each `K i ⊆ thickening δ (K i)`.
  choose f hfK hfcomp hftsupp hfIcc using fun i hi =>
    exists_continuousMap_one_of_isCompact_subset_isOpen (X := X)
      (K := K i) (V := Metric.thickening δ (K i)) (hKc i hi) (hthick_open i hi) (hK_thick i hi)
  let φ : ι → C_c(X, ℝ) := fun i =>
    if hi : i ∈ t then ⟨f i hi, by simpa [HasCompactSupport] using (hfcomp i hi)⟩ else 0
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · intro i hi x hx
    have : (f i hi : C(X, ℝ)) x = 1 := by
      exact (hfK i hi hx)
    simpa [φ, hi] using this
  · intro i hi
    -- `tsupport φ ⊆ thickening ⊆ V i`.
    have hts : tsupport (ContinuousMap.ofClass (φ i)) ⊆ Metric.thickening δ (K i) := by
      -- For `i ∈ t`, `φ i = f i hi`.
      have hφ : (ContinuousMap.ofClass (φ i)) = f i hi := by
        ext x
        have hit : i ∈ t := by simpa using hi
        simp [φ, hit]
      simpa [hφ] using (hftsupp i hi)
    exact hts.trans (hthick_sub i hi)
  · intro i hi x
    simpa [φ, hi] using (hfIcc i hi x)
  · intro i hi j hj hij
    -- Use disjointness of the containing open thickenings.
    have hts_i : tsupport (ContinuousMap.ofClass (φ i)) ⊆ Metric.thickening δ (K i) := by
      have hφ : (ContinuousMap.ofClass (φ i)) = f i hi := by
        ext x
        have hit : i ∈ t := by simpa using hi
        simp [φ, hit]
      simpa [hφ] using (hftsupp i hi)
    have hts_j : tsupport (ContinuousMap.ofClass (φ j)) ⊆ Metric.thickening δ (K j) := by
      have hφ : (ContinuousMap.ofClass (φ j)) = f j hj := by
        ext x
        have hjt : j ∈ t := by simpa using hj
        simp [φ, hjt]
      simpa [hφ] using (hftsupp j hj)
    have hdisj_thick : Disjoint (Metric.thickening δ (K i)) (Metric.thickening δ (K j)) :=
      hthick_disj hi hj hij
    exact hdisj_thick.mono hts_i hts_j

end Measure

end

end ForMathlib
