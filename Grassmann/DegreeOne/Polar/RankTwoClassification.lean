import Grassmann.DegreeOne.Polar.RankTwoGeometry

/-!
# Boolean degree one in the split binary rank-two quadric

Point incidence has equal sums on the two families of maximal planes.
The affine description therefore balances the two sets of planes with
value one. A matching between them gives a pairwise noncollinear family of
points whose union of incidence indicators is the original function.
-/

namespace Grassmann.DegreeOne.Polar.RankTwo

open Grassmann.Affine
open scoped BigOperators Classical

universe u

variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  {Q : QuadraticForm (ZMod 2) V}

omit [Fintype V] in
/-- Each point coordinate has the same sum on both families of
maximal planes. A singular point contributes once to each family. -/
lemma pointIndicator_sum_column_eq_row (e : V ≃ₗ[ZMod 2] MatrixCoordinates)
    (he : ∀ x, Q x = det (e x)) (p : LinFlat (ZMod 2) V 1) :
    ∑ i, GrassmannGraph.pointIndicator p (columnPlane e he i).1 =
      ∑ j, GrassmannGraph.pointIndicator p (rowPlane e he j).1 := by
  classical
  by_cases hp : IsIsotropicSubmodule Q p.carrier
  · obtain ⟨i, j, rfl⟩ := exists_gridPoint_eq e he p hp
    simp [GrassmannGraph.pointIndicator, gridPoint_le_columnPlane_iff, gridPoint_le_rowPlane_iff]
  · have hcol (i : Fin 3) : ¬p.carrier ≤ (columnPlane e he i).1.carrier :=
      fun h => hp (isIsotropicSubmodule_mono (columnPlane e he i).2 h)
    have hrow (j : Fin 3) : ¬p.carrier ≤ (rowPlane e he j).1.carrier :=
      fun h => hp (isIsotropicSubmodule_mono (rowPlane e he j).2 h)
    simp [GrassmannGraph.pointIndicator, hcol, hrow]

/-- Every degree-one function has equal sums on the two families. -/
theorem degreeOne_sum_column_eq_row (e : V ≃ₗ[ZMod 2] MatrixCoordinates)
    (he : ∀ x, Q x = det (e x)) (f : IsotropicSpace Q 2 → ℝ)
    (hf : IsBooleanDegreeOne
      (fun p : LinFlat (ZMod 2) V 1 =>
        GrassmannGraph.pointIndicator (k := 2) p ∘ toLinFlat (Q := Q) (k := 2)) f) :
    ∑ i, f (columnPlane e he i) = ∑ j, f (rowPlane e he j) := by
  classical
  obtain ⟨_, c, a, h⟩ := hf
  simp_rw [h, Function.comp_apply, toLinFlat, Finset.sum_add_distrib]
  rw [Finset.sum_comm (t := (Finset.univ : Finset (LinFlat (ZMod 2) V 1))),
    Finset.sum_comm (t := (Finset.univ : Finset (LinFlat (ZMod 2) V 1)))]
  simp_rw [← Finset.mul_sum, pointIndicator_sum_column_eq_row e he]

omit [Fintype V] in
/-- A balanced Boolean function on the two families can be expressed as
a union of pairwise noncollinear point fibres. -/
theorem exists_noncollinear_point_family_of_balanced (e : V ≃ₗ[ZMod 2] MatrixCoordinates)
    (he : ∀ x, Q x = det (e x)) (f : IsotropicSpace Q 2 → ℝ) (hf : IsBoolean f)
    (hs : ∑ i, f (columnPlane e he i) = ∑ j, f (rowPlane e he j)) :
    ∃ P : Finset (LinFlat (ZMod 2) V 1), IsPairwiseNoncollinearPoints Q P ∧
      ∀ S, f S = if ∃ p ∈ P, p.carrier ≤ S.1.carrier then 1 else 0 := by
  classical
  have hval (S : IsotropicSpace Q 2) : f S = if f S = 1 then 1 else 0 := by
    rcases hf S with h | h <;> simp [h]
  let L := {i : Fin 3 // f (columnPlane e he i) = 1}
  let R := {j : Fin 3 // f (rowPlane e he j) = 1}
  have hcount (a : Fin 3 → IsotropicSpace Q 2) :
      ∑ i, f (a i) = (Fintype.card {i : Fin 3 // f (a i) = 1} : ℝ) := by
    rw [Fintype.card_subtype]
    calc
      ∑ i, f (a i) = ∑ i : Fin 3, if f (a i) = 1 then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl (fun i _ => hval (a i))
      _ = _ := by rw [← Finset.sum_filter]; simp
  have hcard : Fintype.card L = Fintype.card R := by
    have h := (hcount (columnPlane e he)).symm.trans (hs.trans (hcount (rowPlane e he)))
    exact_mod_cast h
  let m : L ≃ R := Fintype.equivOfCardEq hcard
  let point (i : L) := gridPoint e i.1 (m i).1
  let P := Finset.univ.image point
  have point_mem (i : L) : point i ∈ P := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  refine ⟨P, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact gridPoint_isotropic e he i.1 (m i).1
  · intro p hp q hq hpq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    have hij : i ≠ j := fun h => hpq (congrArg point h)
    exact gridPoint_not_perp e he (fun h => hij (Subtype.ext h))
      (fun h => hij (m.injective (Subtype.ext h)))
  · have hl (i : Fin 3) :
        (∃ p ∈ P, p.carrier ≤ (columnPlane e he i).1.carrier) ↔ f (columnPlane e he i) = 1 := by
      constructor
      · rintro ⟨p, hp, hpS⟩
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
        have hi := (gridPoint_le_columnPlane_iff e he a.1 (m a).1 i).mp hpS
        subst i
        exact a.2
      · intro hi
        let a : L := ⟨i, hi⟩
        exact ⟨point a, point_mem a, (gridPoint_le_columnPlane_iff e he i (m a).1 i).mpr rfl⟩
    have hr (j : Fin 3) :
        (∃ p ∈ P, p.carrier ≤ (rowPlane e he j).1.carrier) ↔ f (rowPlane e he j) = 1 := by
      constructor
      · rintro ⟨p, hp, hpS⟩
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
        have hj := (gridPoint_le_rowPlane_iff e he a.1 (m a).1 j).mp hpS
        subst j
        exact (m a).2
      · intro hj
        let b : R := ⟨j, hj⟩
        let a := m.symm b
        have hm : (m a).1 = j := congrArg (fun b : R => b.1) (m.apply_symm_apply b)
        exact ⟨point a, point_mem a, (gridPoint_le_rowPlane_iff e he a.1 (m a).1 j).mpr hm.symm⟩
    intro S
    rcases isotropic_plane_eq_column_or_row e he S with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · simpa only [hl] using hval (columnPlane e he i)
    · simpa only [hr] using hval (rowPlane e he j)

/-- The exceptional `(n,k) = (2,2)` case of Filmus–Ihringer Theorem 5.2.
In this rank the point-union form suffices for every Boolean degree-one function. -/
theorem isPolarTrivialForm_of_isBooleanDegreeOne_rank_two
    (hV : Module.finrank (ZMod 2) V = 4) (hQ : IsPlusType Q 2) (f : IsotropicSpace Q 2 → ℝ)
    (hf : IsBooleanDegreeOne
      (fun p : LinFlat (ZMod 2) V 1 =>
        GrassmannGraph.pointIndicator (k := 2) p ∘ toLinFlat (Q := Q) (k := 2)) f) :
    IsPolarTrivialForm Q 2 2 f := by
  obtain ⟨e, he⟩ := exists_det_coordinates hV hQ
  exact Or.inr (Or.inr (Or.inl (exists_noncollinear_point_family_of_balanced e he f hf.1
    (degreeOne_sum_column_eq_row e he f hf))))

end Grassmann.DegreeOne.Polar.RankTwo
