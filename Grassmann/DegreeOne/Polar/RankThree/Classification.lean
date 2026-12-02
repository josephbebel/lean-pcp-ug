import Grassmann.DegreeOne.Polar.RankThree.VerifiedBlocks

/-!
# Corrected rank-three polar classification

Every Boolean degree-one function on the isotropic two-spaces of a split
binary rank-three quadric, up to complement, is a disjoint union of point
fibres, hyperplane sections, and perpendicular sections with their defining
point fibres removed. Several hyperplane sections can occur.
-/

namespace Grassmann.DegreeOne.Polar.RankThree

open Grassmann.Affine

theorem exists_witness_of_mem_search {n : ℕ} (hn : n ∈ search 34 1 0) :
    ∃ flip items, witnessCode flip items = some n := by
  have hsplit : search 34 1 0 = (search 9 1 0).flatMap (search 25 10) :=
    search_split 9 25 1 0
  rw [hsplit] at hn
  obtain ⟨p, hp, hn⟩ := List.mem_flatMap.mp hn
  have hp' : p ∈ prefixes := by
    rw [prefixes, packedStart_eq, packedSearch_eq_search 9 1 0 (by decide) (by decide)]
    exact hp
  have hbounds : p % 2 = 0 ∧ p < 1024 :=
    of_decide_eq_true ((List.all_eq_true.mp prefixes_bound) p hp')
  obtain ⟨heven, hwidth⟩ := hbounds
  let i : Fin 512 := ⟨p / 2, by omega⟩
  have hi : 2 * i.1 = p := by dsimp [i]; omega
  have hpresent : prefixPresent i = true := (prefixPresent_iff i).mpr (by rwa [hi])
  have hcheck :
      packedSearch 25 10 (2 * i.1) (prefixState (2 * i.1) 10) = blockCodes i :=
    every_blockClaim i hpresent
  have hstate : prefixState (2 * i.1) 10 = packedState (2 * i.1) := by
    rw [prefixState_eq _ _ (by decide), Nat.mod_eq_of_lt (by rw [hi]; exact hwidth)]
  rw [hstate, packedSearch_eq_search 25 10 (2 * i.1) (by decide) (by rw [hi]; exact hwidth)] at hcheck
  rw [← hi, hcheck] at hn
  exact witness_of_mem_blockCodes hn

universe u

variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  {Q : QuadraticForm (ZMod 2) V}

local notation "PolarDegreeOne" =>
  IsBooleanDegreeOne
    (fun p : LinFlat (ZMod 2) V 1 =>
      GrassmannGraph.pointIndicator (k := 2) p ∘ toLinFlat (Q := Q) (k := 2))

lemma disjointUnionOfSections_or_compl_of_normalized_degreeOne
    (hV : Module.finrank (ZMod 2) V = 6) (hQ : IsPlusType Q 3)
    (e : V ≃ₗ[ZMod 2] Coordinates) (he : ∀ x, Q x = quadratic (e x))
    (f : IsotropicSpace Q 2 → ℝ) (hf : PolarDegreeOne f)
    (h0 : f (planeAt e he (selectedIndex 0)) = 0) :
    IsDisjointUnionOfSections hV hQ f ∨ IsDisjointUnionOfSections hV hQ (fun S => 1 - f S) := by
  obtain ⟨n, hn, hvalues⟩ := exists_code_mem_search_of_degreeOne e he f hf h0
  obtain ⟨flip, items, hw⟩ := exists_witness_of_mem_search hn
  exact disjointUnionOfSections_or_compl_of_witness hV hQ e he f hf hw hvalues

/-- The corrected classification of Boolean degree-one functions on
`C₂(3, 2, 0)`, the isotropic two-spaces of a split binary rank-three
quadric. The basic sections may be combined whenever their supports
are pairwise disjoint. -/
theorem isBooleanDegreeOne_iff_disjointUnionOfSections
    (hV : Module.finrank (ZMod 2) V = 6) (hQ : IsPlusType Q 3) (f : IsotropicSpace Q 2 → ℝ) :
    PolarDegreeOne f ↔
      IsDisjointUnionOfSections hV hQ f ∨ IsDisjointUnionOfSections hV hQ (fun S => 1 - f S) := by
  refine ⟨?_, isBooleanDegreeOne_of_disjointUnionOfSections_or_compl hV hQ⟩
  intro hf
  obtain ⟨e, he⟩ := exists_coordinates hV hQ
  rcases hf.1 (planeAt e he (selectedIndex 0)) with h0 | h1
  · exact disjointUnionOfSections_or_compl_of_normalized_degreeOne hV hQ e he f hf h0
  · have h := disjointUnionOfSections_or_compl_of_normalized_degreeOne hV hQ e he (fun S => 1 - f S)
      (isBooleanDegreeOne_compl hf) (by simp [h1])
    simpa only [sub_sub_cancel] using h.symm

end Grassmann.DegreeOne.Polar.RankThree
