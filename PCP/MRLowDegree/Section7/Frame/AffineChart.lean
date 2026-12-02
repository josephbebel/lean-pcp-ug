import PCP.MRLowDegree.Section7.Propagation.TransverseCoordinates

/-!
# Affine quotient charts for the large-clique propagation

This file supports the last step of the proof of Lemma 7.3 of Moshkovitz–Raz,
*Sub-constant error low degree test of almost-linear size*.  When a target hyperplane
direction `S` is transverse to a selected family direction `W`, the quotient `S / (S ∩ W)` is
one-dimensional.  A `TransverseQuotientChart` is a choice of transverse axis and scalar
coordinate on that quotient; the file proves the affine-coset facts that identify
intersections of the target hyperplane with selected parallel hyperplanes as coordinate
slices, and shows such a chart exists for two distinct codimension-one directions
(`exists_transverseQuotientChart_of_codim_one_ne`).
-/

namespace PCP.MRLowDegree
section

noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/--
A scalar coordinate on the one-dimensional quotient `S / (S ∩ W)`.

The `axis` is a vector of `S` whose image in the quotient is nonzero, and
`coordinate x` is the scalar whose multiple of the axis equals the image of
`x` in the quotient.
-/
structure TransverseQuotientChart (W S : Submodule K V) where
  axis : S
  axis_not_mem : (axis : V) ∉ W
  coordinate : S → K
  coordinate_spec :
    ∀ x : S,
      coordinate x • (Submodule.Quotient.mk axis : S ⧸ W.comap S.subtype) =
        Submodule.Quotient.mk x

namespace TransverseQuotientChart

variable {W S : Submodule K V} (C : TransverseQuotientChart (K := K) W S)

/-- The chosen axis has nonzero quotient class. -/
theorem axis_quotient_ne_zero :
    (Submodule.Quotient.mk C.axis : S ⧸ W.comap S.subtype) ≠ 0 :=
  quotient_mk_ne_zero_of_mem_right_not_mem_left W S C.axis_not_mem

/-- The scalar coordinate is unique. -/
theorem coordinate_unique {x : S} {c : K}
    (hc :
      c • (Submodule.Quotient.mk C.axis : S ⧸ W.comap S.subtype) =
        Submodule.Quotient.mk x) :
    c = C.coordinate x := by
  have hzero :
      (c - C.coordinate x) •
          (Submodule.Quotient.mk C.axis : S ⧸ W.comap S.subtype) = 0 := by
    rw [sub_smul, hc, C.coordinate_spec x, sub_self]
  rcases smul_eq_zero.mp hzero with hscalar | haxis
  · exact sub_eq_zero.mp hscalar
  · exact False.elim (C.axis_quotient_ne_zero haxis)

/-- Equality of scalar coordinates is the same as equality in the quotient. -/
theorem coordinate_eq_iff_quotient_eq (x y : S) :
    C.coordinate x = C.coordinate y ↔
      (Submodule.Quotient.mk x : S ⧸ W.comap S.subtype) =
        Submodule.Quotient.mk y := by
  constructor
  · intro hcoord
    calc
      (Submodule.Quotient.mk x : S ⧸ W.comap S.subtype)
          = C.coordinate x •
              (Submodule.Quotient.mk C.axis : S ⧸ W.comap S.subtype) :=
            (C.coordinate_spec x).symm
      _ = C.coordinate y •
              (Submodule.Quotient.mk C.axis : S ⧸ W.comap S.subtype) := by
            rw [hcoord]
      _ = Submodule.Quotient.mk y := C.coordinate_spec y
  · intro hquot
    exact C.coordinate_unique (x := y) (c := C.coordinate x) (by
      rw [C.coordinate_spec x, hquot])

/-- Equality of scalar coordinates is membership of the difference in `W ∩ S`. -/
theorem coordinate_eq_iff_sub_mem_comap (x y : S) :
    C.coordinate x = C.coordinate y ↔ x - y ∈ W.comap S.subtype := by
  rw [C.coordinate_eq_iff_quotient_eq x y]
  exact Submodule.Quotient.eq (W.comap S.subtype)

/-- Ambient-vector form of the fiber criterion. -/
theorem coordinate_eq_iff_sub_mem_left (x y : S) :
    C.coordinate x = C.coordinate y ↔ ((x : V) - (y : V)) ∈ W := by
  rw [C.coordinate_eq_iff_sub_mem_comap x y]
  rfl

/--
Two target-hyperplane points lying in the same selected affine coset have the
same quotient coordinate.
-/
theorem coordinate_eq_of_two_points_in_same_left_coset
    {p q : V} {x y : S}
    (hx : q + (x : V) - p ∈ W)
    (hy : q + (y : V) - p ∈ W) :
    C.coordinate x = C.coordinate y := by
  rw [C.coordinate_eq_iff_sub_mem_left]
  have hdiff : (q + (x : V) - p) - (q + (y : V) - p) ∈ W :=
    W.sub_mem hx hy
  convert hdiff using 1
  abel

/--
Conversely, within a target hyperplane, fixing the quotient coordinate keeps
membership in any selected affine coset.
-/
theorem mem_left_coset_of_coordinate_eq_of_mem_left_coset
    {p q : V} {x y : S}
    (hcoord : C.coordinate x = C.coordinate y)
    (hx : q + (x : V) - p ∈ W) :
    q + (y : V) - p ∈ W := by
  have hxy : ((x : V) - (y : V)) ∈ W :=
    (C.coordinate_eq_iff_sub_mem_left x y).1 hcoord
  have hstep : (q + (x : V) - p) - ((x : V) - (y : V)) ∈ W :=
    W.sub_mem hx hxy
  convert hstep using 1
  abel

end TransverseQuotientChart

/--
If `W` and `S` span the ambient space, every affine `W`-coset intersects the
affine target hyperplane `q + S`.
-/
theorem exists_point_in_target_and_left_coset_of_sup_eq_top
    (W S : Submodule K V) (hsup : W ⊔ S = ⊤) (p q : V) :
    ∃ x : S, q + (x : V) - p ∈ W := by
  have hmem : p - q ∈ W ⊔ S := by
    rw [hsup]
    exact Submodule.mem_top
  rcases Submodule.mem_sup.mp hmem with ⟨w, hw, s, hs, hws⟩
  refine ⟨⟨s, hs⟩, ?_⟩
  have hcalc : q + s - p = -w := by
    have hp : p = q + (w + s) := by
      rw [hws]
      abel
    rw [hp]
    abel
  rw [hcalc]
  exact W.neg_mem hw

namespace TransverseQuotientChart

variable {W S : Submodule K V} (C : TransverseQuotientChart (K := K) W S)

/--
The scalar coordinate of the intersection of the selected affine coset
`p + W` with the target hyperplane `q + S`.
-/
def selectedCosetCoordinate (hsup : W ⊔ S = ⊤) (p q : V) : K :=
  C.coordinate
    (Classical.choose
      (exists_point_in_target_and_left_coset_of_sup_eq_top W S hsup p q))

/--
Every point of the intersection of `p + W` with `q + S` has the selected
coset coordinate.
-/
theorem coordinate_eq_selectedCosetCoordinate_of_mem_left_coset
    {hsup : W ⊔ S = ⊤} {p q : V} {x : S}
    (hx : q + (x : V) - p ∈ W) :
    C.coordinate x = C.selectedCosetCoordinate hsup p q := by
  unfold selectedCosetCoordinate
  exact C.coordinate_eq_of_two_points_in_same_left_coset hx
    (Classical.choose_spec
      (exists_point_in_target_and_left_coset_of_sup_eq_top W S hsup p q))

/--
If two selected affine cosets induce the same coordinate slice in the target
hyperplane, then their representatives differ by an element of `W`; i.e. they
are the same parallel `W`-coset.
-/
theorem sub_mem_left_of_selectedCosetCoordinate_eq
    {hsup : W ⊔ S = ⊤} {p₁ p₂ q : V}
    (heq :
      C.selectedCosetCoordinate hsup p₁ q =
        C.selectedCosetCoordinate hsup p₂ q) :
    p₁ - p₂ ∈ W := by
  let x₁ : S :=
    Classical.choose
      (exists_point_in_target_and_left_coset_of_sup_eq_top W S hsup p₁ q)
  let x₂ : S :=
    Classical.choose
      (exists_point_in_target_and_left_coset_of_sup_eq_top W S hsup p₂ q)
  have hx₁ : q + (x₁ : V) - p₁ ∈ W :=
    Classical.choose_spec
      (exists_point_in_target_and_left_coset_of_sup_eq_top W S hsup p₁ q)
  have hx₂ : q + (x₂ : V) - p₂ ∈ W :=
    Classical.choose_spec
      (exists_point_in_target_and_left_coset_of_sup_eq_top W S hsup p₂ q)
  have hcoord : C.coordinate x₁ = C.coordinate x₂ := by
    simpa [selectedCosetCoordinate, x₁, x₂] using heq
  have hx_sub : ((x₁ : V) - (x₂ : V)) ∈ W :=
    (C.coordinate_eq_iff_sub_mem_left x₁ x₂).1 hcoord
  have hmem :
      ((x₁ : V) - (x₂ : V)) - (q + (x₁ : V) - p₁) +
          (q + (x₂ : V) - p₂) ∈ W :=
    W.add_mem (W.sub_mem hx_sub hx₁) hx₂
  convert hmem using 1
  abel

/--
Distinct parallel `W`-cosets give distinct selected coordinates on the target
hyperplane.
-/
theorem selectedCosetCoordinate_ne_of_sub_not_mem_left
    {hsup : W ⊔ S = ⊤} {p₁ p₂ q : V}
    (hnot : p₁ - p₂ ∉ W) :
    C.selectedCosetCoordinate hsup p₁ q ≠
      C.selectedCosetCoordinate hsup p₂ q := by
  intro heq
  exact hnot (C.sub_mem_left_of_selectedCosetCoordinate_eq heq)

/--
For two distinct codimension-one subspaces `W ≠ S`, a transverse quotient chart exists.
This is the coordinate form of the closing geometric step of the proof of Lemma 7.3.
-/
theorem exists_transverseQuotientChart_of_codim_one_ne
    [FiniteDimensional K V] (W S : Submodule K V)
    (hW : Module.finrank K (V ⧸ W) = 1)
    (hS : Module.finrank K (V ⧸ S) = 1)
    (hne : W ≠ S) :
    Nonempty (TransverseQuotientChart (K := K) W S) := by
  have hquot : Module.finrank K (S ⧸ W.comap S.subtype) = 1 :=
    codim_one_inf_quotient_in_right_eq_one W S hW hS hne
  rcases exists_mem_right_not_mem_left_of_codim_one_ne W S hW hS hne with
    ⟨axis, haxis⟩
  have haxis_ne :
      (Submodule.Quotient.mk axis : S ⧸ W.comap S.subtype) ≠ 0 :=
    quotient_mk_ne_zero_of_mem_right_not_mem_left W S haxis
  let coordinate : S → K := fun x =>
    Classical.choose
      (quotient_generated_by_transverse_vector W S hquot haxis_ne x)
  refine ⟨{
    axis := axis
    axis_not_mem := haxis
    coordinate := coordinate
    coordinate_spec := ?_
  }⟩
  intro x
  exact Classical.choose_spec
    (quotient_generated_by_transverse_vector W S hquot haxis_ne x)

end TransverseQuotientChart

end

end
end PCP.MRLowDegree
