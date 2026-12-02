import Probability.Average.Basic
import Grassmann.BilinearForms.Fiber.Cylinder.AnchorEnergyObstruction
import Grassmann.BilinearForms.Fiber.CylinderAsymptotics

/-! The uniform limit in Theorem 6.1 and the fixed-kappa obstruction of Section 6.3. -/

noncomputable section

namespace Grassmann.BilinearForms.Anchors

open Grassmann.BilinearForms Boolean
open Grassmann.BilinearForms.Cylinders Boolean
open Filter Topology Classical
open scoped BigOperators

/-- For fixed complexity the captured energy fraction tends to zero uniformly
over all actual anchors, affine offsets, and nonzero cylinder parameters. -/
theorem exists_uniform_anchor_energy_threshold (r : ℕ) (eta : ℝ) (heta : 0 < eta) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t : BinaryVector n, t ≠ 0 →
      ∀ D : ProperCutAnchor n, D.complexity ≤ r → ∀ A0 : TensorSpace n n n,
        (∑ A ∈ D.rankOneNeighborhood A0,
          tensorFourierCoeff (crossCylinderUnionIndicator t) A ^ 2) /
          cylinderMean n < eta := by
  have hevent : ∀ᶠ n : ℕ in atTop, cylinderAnchorError r n < eta :=
    (tendsto_cylinderAnchorError_atTop r).eventually (gt_mem_nhds heta)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  refine ⟨max N (r + 3), ?_⟩
  intro n hn t ht D hD A0
  have hlarge : r + 3 ≤ n := le_trans (le_max_right _ _) hn
  have herror : cylinderAnchorError r n < eta := hN n (le_trans (le_max_left _ _) hn)
  have hb := crossCylinderUnion_anchor_energy_le D hD hlarge t ht A0
  have hbound : (∑ A ∈ D.rankOneNeighborhood A0,
      tensorFourierCoeff (crossCylinderUnionIndicator t) A ^ 2) /
      cylinderMean n ≤ cylinderAnchorError r n := by
    unfold cylinderMean cylinderAnchorError
    convert hb using 1 <;> ring
  exact hbound.trans_lt herror

/-- Section 6.3: at fixed kappa=1/2, no dimension-independent bounded
anchor can be required to capture a positive fraction of the Fourier energy. -/
theorem exists_cylinder_no_anchor_capture (r : ℕ) (eta : ℝ) (heta : 0 < eta) :
    ∃ (n : ℕ) (t : BinaryVector n), t ≠ 0 ∧
      0 < Probability.avg (crossCylinderUnionIndicator t) ∧
      (1 / 2 : ℝ) * Probability.avg (crossCylinderUnionIndicator t) ≤
        (∑ A : TensorSpace n n n, if IsPartitionRankAtMostTwo A ∧ A ≠ 0 then
          tensorFourierCoeff (crossCylinderUnionIndicator t) A ^ 2 else 0) ∧
      ∀ D : ProperCutAnchor n, D.complexity ≤ r → ∀ A0 : TensorSpace n n n,
        (∑ A ∈ D.rankOneNeighborhood A0,
          tensorFourierCoeff (crossCylinderUnionIndicator t) A ^ 2) <
          eta * Probability.avg (crossCylinderUnionIndicator t) := by
  obtain ⟨N, hN⟩ := exists_uniform_anchor_energy_threshold r eta heta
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
  refine ⟨n, t, ht, ?_, ?_, ?_⟩
  · rw [hmean]
    exact hpos
  · rw [hmean, crossCylinderUnion_nonconstantLowRankEnergy t ht]
    exact half_cylinderMean_le_nonconstantEnergy n hn
  · intro D hD A0
    rw [hmean]
    exact (div_lt_iff₀ hpos).mp (hN n (le_max_left _ _) t ht D hD A0)

end Grassmann.BilinearForms.Anchors
