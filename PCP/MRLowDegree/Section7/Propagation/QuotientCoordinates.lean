import PCP.MRLowDegree.Section7.Selection.RichFamilies
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Quotient coordinates for the selected hyperplane families

The large-clique argument of Moshkovitz–Raz (MR), *Sub-constant error low degree test of
almost-linear size*, uses the following codimension-one fact: a linear hyperplane direction is
the kernel of a scalar linear functional, so cosets that are distinct modulo that direction have
distinct scalar coordinates.

This file proves that fact for the selected rich families
(`exists_selectedPairLinearFunctionalCoordinates`, `first_linearFunctionalCoordinate_injOn`,
`second_linearFunctionalCoordinate_injOn`). These coordinates can be used to build a
`PairwiseCutAgreementModel`.
-/

namespace PCP.MRLowDegree
section

noncomputable section

variable {K V Direction Slice : Type*}
variable [Field K] [AddCommGroup V] [Module K V]

/--
A codimension-one submodule is the kernel of a scalar linear functional.

The functional is obtained by composing the quotient map `V → V / W` with a
linear equivalence from the one-dimensional quotient to `K`.
-/
theorem exists_linearFunctional_ker_eq_of_quotient_finrank_one
    (W : Submodule K V) (hW : Module.finrank K (V ⧸ W) = 1) :
    ∃ coord : V →ₗ[K] K, LinearMap.ker coord = W := by
  classical
  let e : K ≃ₗ[K] V ⧸ W :=
    (Module.nonempty_linearEquiv_of_finrank_eq_one (R := K) (M := V ⧸ W) hW).some
  let coord : V →ₗ[K] K := e.symm.toLinearMap.comp W.mkQ
  refine ⟨coord, ?_⟩
  ext v
  constructor
  · intro hv
    have hq : W.mkQ v = 0 := by
      apply e.symm.injective
      simpa [coord, LinearMap.mem_ker] using hv
    exact (Submodule.Quotient.mk_eq_zero W).1 hq
  · intro hv
    rw [LinearMap.mem_ker]
    change e.symm (W.mkQ v) = 0
    have hq : W.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero W).2 hv
    rw [hq]
    simp

namespace SelectedRichTransverseFamilies

/--
The two directions selected by MR's large-clique averaging step have scalar
linear coordinates whose kernels are exactly those two directions.
-/
theorem exists_selectedPairLinearFunctionalCoordinates
    [FiniteDimensional K V]
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    (hdir_codim : ∀ a : Direction, Module.finrank K (V ⧸ dir a) = 1) :
    ∃ firstCoord secondCoord : V →ₗ[K] K,
      LinearMap.ker firstCoord = dir F.first ∧
        LinearMap.ker secondCoord = dir F.second := by
  rcases exists_linearFunctional_ker_eq_of_quotient_finrank_one
      (K := K) (V := V) (dir F.first) (hdir_codim F.first) with
    ⟨firstCoord, hfirst⟩
  rcases exists_linearFunctional_ker_eq_of_quotient_finrank_one
      (K := K) (V := V) (dir F.second) (hdir_codim F.second) with
    ⟨secondCoord, hsecond⟩
  exact ⟨firstCoord, secondCoord, hfirst, hsecond⟩

/--
A scalar coordinate whose kernel is the selected first direction separates
the first selected affine cosets, assuming the representatives are pairwise
distinct modulo that direction.
-/
theorem first_linearFunctionalCoordinate_injOn
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    (coord : V →ₗ[K] K) (hker : LinearMap.ker coord = dir F.first)
    (rep : Direction → Slice → V)
    (hdistinct :
      ∀ ⦃s t : Slice⦄, s ∈ F.firstSlices → t ∈ F.firstSlices → s ≠ t →
        rep F.first s - rep F.first t ∉ dir F.first) :
    Set.InjOn (fun s : Slice => coord (rep F.first s)) F.firstSlices := by
  intro s hs t ht hcoord
  by_contra hne
  have hdiff_zero : coord (rep F.first s - rep F.first t) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.2 (by simpa using hcoord)
  have hdiff_mem : rep F.first s - rep F.first t ∈ LinearMap.ker coord := by
    rw [LinearMap.mem_ker]
    exact hdiff_zero
  rw [hker] at hdiff_mem
  exact hdistinct hs ht hne hdiff_mem

/--
A scalar coordinate whose kernel is the selected second direction separates
the second selected affine cosets, assuming the representatives are pairwise
distinct modulo that direction.
-/
theorem second_linearFunctionalCoordinate_injOn
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    (coord : V →ₗ[K] K) (hker : LinearMap.ker coord = dir F.second)
    (rep : Direction → Slice → V)
    (hdistinct :
      ∀ ⦃s t : Slice⦄, s ∈ F.secondSlices → t ∈ F.secondSlices → s ≠ t →
        rep F.second s - rep F.second t ∉ dir F.second) :
    Set.InjOn (fun s : Slice => coord (rep F.second s)) F.secondSlices := by
  intro s hs t ht hcoord
  by_contra hne
  have hdiff_zero : coord (rep F.second s - rep F.second t) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.2 (by simpa using hcoord)
  have hdiff_mem : rep F.second s - rep F.second t ∈ LinearMap.ker coord := by
    rw [LinearMap.mem_ker]
    exact hdiff_zero
  rw [hker] at hdiff_mem
  exact hdistinct hs ht hne hdiff_mem

end SelectedRichTransverseFamilies

end

end
end PCP.MRLowDegree
