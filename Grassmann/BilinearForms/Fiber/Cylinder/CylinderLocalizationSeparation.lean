import Probability.Average.Basic
import Grassmann.BilinearForms.Fiber.Cylinder.CylinderLocalWindow
import Grassmann.BilinearForms.Fiber.Cylinder.CylinderAnchor
import Grassmann.BilinearForms.Fiber.Cylinder.AnchorAsymptoticObstruction

/-! A positive local moment ratio can coexist with arbitrarily small global capture. -/

noncomputable section

namespace Grassmann.BilinearForms.Cylinders

open Grassmann.BilinearForms Boolean Grassmann.BilinearForms.Anchors Classical
open scoped BigOperators

/-- The cylinder family satisfies the fixed-kappa hypothesis and has an actual
complexity-two window with ratio at least one half but arbitrarily small global
energy fraction. This proves the separation in (9.4), without claiming ratio limit one. -/
theorem exists_local_window_ratio_without_global_capture
    (eta : ℝ) (heta : 0 < eta) :
    ∃ (n : ℕ) (t : BinaryVector n) (i : Fin n), 2 ≤ n ∧ t ≠ 0 ∧
      0 < Probability.avg (crossCylinderUnionIndicator t) ∧
      (1 / 2 : ℝ) * Probability.avg (crossCylinderUnionIndicator t) ≤
        (∑ A : TensorSpace n n n, if IsPartitionRankAtMostTwo A ∧ A ≠ 0 then
          tensorFourierCoeff (crossCylinderUnionIndicator t) A ^ 2 else 0) ∧
      (crossCylinderAnchor i).complexity = 2 ∧
      0 < crossStripEnergy i (crossCylinderUnionIndicator t) ∧
      (1 / 2 : ℝ) ≤ Probability.avg (fun x =>
          crossStripProjection i (crossCylinderUnionIndicator t) x ^ 4) /
        crossStripEnergy i (crossCylinderUnionIndicator t) ∧
      crossStripEnergy i (crossCylinderUnionIndicator t) /
        Probability.avg (crossCylinderUnionIndicator t) < eta := by
  obtain ⟨N, hN⟩ := exists_uniform_anchor_energy_threshold 2 eta heta
  let n := max N 2
  have hn : 2 ≤ n := le_max_right _ _
  let i : Fin n := ⟨0, by omega⟩
  let t : BinaryVector n := Pi.single i 1
  have ht : t ≠ 0 := by
    intro hz
    have hi := congrFun hz i
    simp [t] at hi
  have hmean : Probability.avg (crossCylinderUnionIndicator t) = cylinderMean n :=
    avg_crossCylinderUnionIndicator t ht
  have hpos : 0 < cylinderMean n := cylinderMean_pos n hn
  refine ⟨n, t, i, hn, ht, ?_, ?_, complexity_crossCylinderAnchor i,
    crossStripEnergy_union_pos i t ht,
    half_le_crossStripProjection_fourth_moment_div_energy i t ht hn, ?_⟩
  · rw [hmean]
    exact hpos
  · rw [hmean, crossCylinderUnion_nonconstantLowRankEnergy t ht]
    exact half_cylinderMean_le_nonconstantEnergy n hn
  · have hsum : crossStripEnergy i (crossCylinderUnionIndicator t) ≤
        ∑ A ∈ (crossCylinderAnchor i).rankOneNeighborhood 0,
          tensorFourierCoeff (crossCylinderUnionIndicator t) A ^ 2 := by
      unfold crossStripEnergy
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro A hA
        have hfreq : A ∈ (crossCylinderAnchor i).frequencySpace := by
          rw [frequencySpace_crossCylinderAnchor]
          exact (Finset.mem_filter.mp hA).2
        simp only [ProperCutAnchor.rankOneNeighborhood, Finset.mem_filter,
          Finset.mem_univ, true_and]
        refine ⟨A, hfreq, ?_⟩
        simp only [sub_zero, sub_self]
        left
        refine ⟨0, 0, ?_⟩
        ext r c k
        simp [tensorOfU]
      · intro A _ _
        exact sq_nonneg _
    rw [hmean]
    apply (div_le_div_of_nonneg_right hsum hpos.le).trans_lt
    apply hN n (le_max_left _ _) t ht (crossCylinderAnchor i) _ 0
    rw [complexity_crossCylinderAnchor]

end Grassmann.BilinearForms.Cylinders
