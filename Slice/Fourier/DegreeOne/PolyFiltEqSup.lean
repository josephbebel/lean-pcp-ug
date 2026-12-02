import Slice.Fourier.DegreeOne.FinrankPolyFilt

/-!
# The first filtration level as constants plus degree one

`polyFilt m k 1 = Edeg m k 0 ⊔ degreeSubspace m k 1`
(`polyFilt_one_eq_Edeg_zero_sup_degreeSubspace`), by dimension counting.
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

/-- `polyFilt 1 = Edeg 0 ⊔ degreeSubspace 1`: the polynomial filtration at degree 1 decomposes
as constants plus the span of the centered indicators.

This follows from dimension counting:
- `Edeg 0 ⊆ polyFilt 1` (constants are in `polyFilt 0 ⊆ polyFilt 1`)
- `degreeSubspace 1 ⊆ polyFilt 1` (by `degreeSubspace_le_polyFilt`)
- `Edeg 0 ⊓ degreeSubspace 1 = ⊥` (a constant `c` has mean `c`, while elements of
  `degreeSubspace 1` have mean 0)
- `finrank (Edeg 0 ⊔ degreeSubspace 1) = 1 + (m-1) = m = finrank (polyFilt 1)`
-/
lemma polyFilt_one_eq_Edeg_zero_sup_degreeSubspace (m k : ℕ) (hk : 0 < k) (hkm : k < m)
    (hd : 1 ≤ min k (m - k)) :
    polyFilt m k 1 = Edeg m k 0 ⊔ degreeSubspace m k 1 := by
  apply le_antisymm
  · -- polyFilt 1 ≤ Edeg 0 ⊔ degreeSubspace 1
    -- This follows from dimension counting: RHS has dimension m = dim(polyFilt 1),
    -- and RHS ⊆ polyFilt 1, so they must be equal.
    have h_sub : Edeg m k 0 ⊔ degreeSubspace m k 1 ≤ polyFilt m k 1 := by
      apply sup_le
      · -- Edeg 0 = degreeSubspace 0 ⊆ polyFilt 0 ⊆ polyFilt 1
        rw [Edeg_zero_eq_degreeSubspace m k hk hkm]
        exact le_trans (degreeSubspace_le_polyFilt m k 0) (polyFilt_le_of_le m k (by omega : 0 ≤ 1))
      · exact degreeSubspace_le_polyFilt m k 1
    have h_disjoint : Edeg m k 0 ⊓ degreeSubspace m k 1 = ⊥ := by
      -- Edeg 0 = degreeSubspace 0 = polyFilt 0 = span{1}
      rw [Edeg_zero_eq_degreeSubspace m k hk hkm]
      rw [degreeSubspace_zero_eq, ← polyFilt_zero]
      exact polyFilt_zero_inf_degreeSubspace_one_eq_bot m k hk hkm
    have h_Edeg0 : Module.finrank ℝ (Edeg m k 0) = 1 := finrank_Edeg_zero m k hk hkm
    have h_deg1 : Module.finrank ℝ (degreeSubspace m k 1) = m - 1 :=
      finrank_degreeSubspace_one m k hk hkm hd
    have h_pf1 : Module.finrank ℝ (polyFilt m k 1) = m := finrank_polyFilt_one m k hk hkm hd
    have h_finrank_sup : Module.finrank ℝ ↥(Edeg m k 0 ⊔ degreeSubspace m k 1) = m := by
      have hU : FiniteDimensionalRealSubmodule (Edeg m k 0) := by
        dsimp [FiniteDimensionalRealSubmodule]
        infer_instance
      have hV : FiniteDimensionalRealSubmodule (degreeSubspace m k 1) := by
        dsimp [FiniteDimensionalRealSubmodule]
        infer_instance
      rw [finrank_sup_of_disjoint _ _ hU hV h_disjoint, h_Edeg0, h_deg1]
      have hm_ge : m ≥ 1 := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (lt_trans hk hkm))
      omega
    have h_finrank_eq : Module.finrank ℝ ↥(Edeg m k 0 ⊔ degreeSubspace m k 1) = Module.finrank ℝ ↥(polyFilt m k 1) := by
      rw [h_finrank_sup, h_pf1]
    exact (Submodule.eq_of_le_of_finrank_eq h_sub h_finrank_eq).symm.le
  · -- Edeg 0 ⊔ degreeSubspace 1 ≤ polyFilt 1
    apply sup_le
    · rw [Edeg_zero_eq_degreeSubspace m k hk hkm]
      exact le_trans (degreeSubspace_le_polyFilt m k 0) (polyFilt_le_of_le m k (by omega : 0 ≤ 1))
    · exact degreeSubspace_le_polyFilt m k 1

end Slice.Fourier
