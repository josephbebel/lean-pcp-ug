import Grassmann.DegreeOne.Polar.SplitCoordinates
import Grassmann.DegreeOne.Polar.PointFibres

/-!
# The split binary rank-two quadric

In matrix coordinates the nonzero singular vectors are the nine nonzero
rank-one matrices. The maximal flats are the three fixed-column-direction
planes and the three fixed-row-direction planes.
-/

namespace Grassmann.DegreeOne.Polar.RankTwo

open Grassmann.Affine
open scoped BigOperators

abbrev BinaryPair := ZMod 2 × ZMod 2
abbrev MatrixCoordinates := BinaryPair × BinaryPair

/-- The determinant, written as a sum in characteristic two. -/
def det (x : MatrixCoordinates) : ZMod 2 := x.1.1 * x.2.2 + x.1.2 * x.2.1

/-- The three nonzero directions of the binary plane. -/
def direction (i : Fin 3) : BinaryPair :=
  if i = 0 then (1, 0) else if i = 1 then (0, 1) else (1, 1)

/-- A matrix with prescribed column direction and free row coordinates. -/
def columnMatrix (i : Fin 3) (v : BinaryPair) : MatrixCoordinates :=
  ((direction i).1 • v, (direction i).2 • v)

/-- A matrix with prescribed row direction and free column coordinates. -/
def rowMatrix (j : Fin 3) (v : BinaryPair) : MatrixCoordinates :=
  (v.1 • direction j, v.2 • direction j)

/-- The rank-one matrix with both directions prescribed. -/
def entry (i j : Fin 3) : MatrixCoordinates := columnMatrix i (direction j)

lemma entry_eq_row : ∀ i j, entry i j = rowMatrix j (direction i) := by decide

lemma entry_ne_zero : ∀ i j, entry i j ≠ 0 := by decide

lemma columnMatrix_singular : ∀ i v, det (columnMatrix i v) = 0 := by decide

lemma rowMatrix_singular : ∀ j v, det (rowMatrix j v) = 0 := by decide

lemma columnMatrix_injective : ∀ i (u v : BinaryPair), columnMatrix i u = columnMatrix i v → u = v := by
  decide

lemma rowMatrix_injective : ∀ j (u v : BinaryPair), rowMatrix j u = rowMatrix j v → u = v := by
  decide

lemma exists_entry_of_singular :
    ∀ x : MatrixCoordinates, x ≠ 0 → det x = 0 → ∃ i j, entry i j = x := by
  decide

lemma det_entry_add_eq_zero :
    ∀ i j r s, det (entry i j + entry r s) = 0 ↔ i = r ∨ j = s := by
  decide

lemma entry_in_column : ∀ i j r, (∃ v, columnMatrix r v = entry i j) ↔ r = i := by decide

lemma entry_in_row : ∀ i j s, (∃ v, rowMatrix s v = entry i j) ↔ s = j := by decide

def columnLinear (i : Fin 3) : BinaryPair →ₗ[ZMod 2] MatrixCoordinates :=
  ((direction i).1 • LinearMap.id).prod ((direction i).2 • LinearMap.id)

def rowLinear (j : Fin 3) : BinaryPair →ₗ[ZMod 2] MatrixCoordinates where
  toFun := rowMatrix j
  map_add' x y := by
    apply Prod.ext <;> simp [rowMatrix, add_smul]
  map_smul' c x := by
    apply Prod.ext <;> simp [rowMatrix, smul_smul, smul_eq_mul]

universe u

variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]
  {Q : QuadraticForm (ZMod 2) V}

/-- Split quadratic coordinates identify the rank-two form with a
binary two-by-two determinant. -/
theorem exists_det_coordinates [FiniteDimensional (ZMod 2) V]
    (hV : Module.finrank (ZMod 2) V = 4) (hQ : IsPlusType Q 2) :
    ∃ e : V ≃ₗ[ZMod 2] MatrixCoordinates, ∀ x, Q x = det (e x) := by
  obtain ⟨e, he⟩ := exists_split_coordinates (n := 2) hV Q hQ
  let t := LinearEquiv.finTwoArrow (ZMod 2) (ZMod 2)
  let s := t.trans (LinearEquiv.prodComm (ZMod 2) (ZMod 2) (ZMod 2))
  refine ⟨e.trans (t.prodCongr s), fun x => ?_⟩
  change Q x = (e x).1 0 * (e x).2 0 + (e x).1 1 * (e x).2 1
  simpa only [Fin.sum_univ_two] using he x

/-- Pull a two-dimensional isotropic coordinate plane back to the
original quadratic space. -/
def plane (e : V ≃ₗ[ZMod 2] MatrixCoordinates) (he : ∀ x, Q x = det (e x))
    (L : BinaryPair →ₗ[ZMod 2] MatrixCoordinates) (hL : Function.Injective L)
    (hdet : ∀ v, det (L v) = 0) : IsotropicSpace Q 2 :=
  ⟨⟨LinearMap.range (e.symm.toLinearMap.comp L), by
      rw [LinearMap.finrank_range_of_inj (f := e.symm.toLinearMap.comp L)
        (fun _ _ h => hL (e.symm.injective h))]
      simp [Module.finrank_prod]⟩,
    by
      rintro x ⟨v, rfl⟩
      rw [he]
      simpa using hdet v⟩

def columnPlane (e : V ≃ₗ[ZMod 2] MatrixCoordinates) (he : ∀ x, Q x = det (e x))
    (i : Fin 3) : IsotropicSpace Q 2 :=
  plane e he (columnLinear i) (fun _ _ h => columnMatrix_injective i _ _ h) (columnMatrix_singular i)

def rowPlane (e : V ≃ₗ[ZMod 2] MatrixCoordinates) (he : ∀ x, Q x = det (e x))
    (j : Fin 3) : IsotropicSpace Q 2 :=
  plane e he (rowLinear j) (fun _ _ h => rowMatrix_injective j _ _ h) (rowMatrix_singular j)

def gridPoint (e : V ≃ₗ[ZMod 2] MatrixCoordinates) (i j : Fin 3) : LinFlat (ZMod 2) V 1 :=
  ⟨Submodule.span (ZMod 2) {e.symm (entry i j)},
    finrank_span_singleton (fun h => entry_ne_zero i j (e.symm.injective (h.trans e.symm.map_zero.symm)))⟩

lemma gridPoint_isotropic (e : V ≃ₗ[ZMod 2] MatrixCoordinates) (he : ∀ x, Q x = det (e x))
    (i j : Fin 3) : IsIsotropicSubmodule Q (gridPoint e i j).carrier := by
  intro x hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [Q.map_smul, he, e.apply_symm_apply]
  change (c * c) • det (columnMatrix i (direction j)) = 0
  rw [columnMatrix_singular, smul_zero]

lemma gridPoint_le_columnPlane_iff
    (e : V ≃ₗ[ZMod 2] MatrixCoordinates) (he : ∀ x, Q x = det (e x)) (i j r : Fin 3) :
    (gridPoint e i j).carrier ≤ (columnPlane e he r).1.carrier ↔ r = i := by
  rw [show (gridPoint e i j).carrier = Submodule.span (ZMod 2) {e.symm (entry i j)} from rfl,
    Submodule.span_singleton_le_iff_mem]
  change (∃ v, e.symm (columnMatrix r v) = e.symm (entry i j)) ↔ r = i
  simp only [e.symm.injective.eq_iff, entry_in_column]

lemma gridPoint_le_rowPlane_iff
    (e : V ≃ₗ[ZMod 2] MatrixCoordinates) (he : ∀ x, Q x = det (e x)) (i j s : Fin 3) :
    (gridPoint e i j).carrier ≤ (rowPlane e he s).1.carrier ↔ s = j := by
  rw [show (gridPoint e i j).carrier = Submodule.span (ZMod 2) {e.symm (entry i j)} from rfl,
    Submodule.span_singleton_le_iff_mem]
  change (∃ v, e.symm (rowMatrix s v) = e.symm (entry i j)) ↔ s = j
  simp only [e.symm.injective.eq_iff, entry_in_row]

lemma gridPoint_not_perp (e : V ≃ₗ[ZMod 2] MatrixCoordinates) (he : ∀ x, Q x = det (e x))
    {i j r s : Fin 3} (hr : i ≠ r) (hs : j ≠ s) : ¬PolarPerp Q (gridPoint e i j) (gridPoint e r s) := by
  intro hp
  let x := e.symm (entry i j)
  let y := e.symm (entry r s)
  have hx : x ∈ (gridPoint e i j).carrier := Submodule.mem_span_singleton_self _
  have hy : y ∈ (gridPoint e r s).carrier := Submodule.mem_span_singleton_self _
  have hsum : Q (x + y) = 0 := by
    rw [QuadraticMap.map_add Q, gridPoint_isotropic e he i j x hx, gridPoint_isotropic e he r s y hy,
      ← QuadraticMap.polarBilin_apply_apply, hp x hx y hy]
    simp
  rw [he, map_add] at hsum
  have hz : det (entry i j + entry r s) = 0 := by simpa [x, y] using hsum
  exact ((det_entry_add_eq_zero i j r s).mp hz).elim hr hs

lemma exists_gridPoint_eq (e : V ≃ₗ[ZMod 2] MatrixCoordinates) (he : ∀ x, Q x = det (e x))
    (p : LinFlat (ZMod 2) V 1) (hp : IsIsotropicSubmodule Q p.carrier) :
    ∃ i j, gridPoint e i j = p := by
  have : FiniteDimensional (ZMod 2) V := Module.Finite.equiv e.symm
  obtain ⟨x, hx, hx0, hspan⟩ := exists_point_generator p
  have hx' : e x ≠ 0 := fun h => hx0 (e.injective (h.trans e.map_zero.symm))
  have hdet : det (e x) = 0 := (he x).symm.trans (hp x hx)
  obtain ⟨i, j, hij⟩ := exists_entry_of_singular (e x) hx' hdet
  refine ⟨i, j, LinFlat.ext ?_⟩
  change Submodule.span (ZMod 2) {e.symm (entry i j)} = p.carrier
  rwa [hij, e.symm_apply_apply]

theorem isotropic_plane_eq_column_or_row (e : V ≃ₗ[ZMod 2] MatrixCoordinates)
    (he : ∀ x, Q x = det (e x)) (S : IsotropicSpace Q 2) :
    (∃ i, S = columnPlane e he i) ∨ (∃ j, S = rowPlane e he j) := by
  have : FiniteDimensional (ZMod 2) V := Module.Finite.equiv e.symm
  let b := Module.finBasisOfFinrankEq (ZMod 2) S.1.carrier S.1.finrank_eq
  have hb0 (a : Fin 2) : e (b a : V) ≠ 0 := by
    intro h
    exact b.ne_zero a (Subtype.ext (e.injective (h.trans e.map_zero.symm)))
  have hsing (a : Fin 2) : det (e (b a : V)) = 0 := (he _).symm.trans (S.2 _ (b a).2)
  obtain ⟨i, j, h₁⟩ := exists_entry_of_singular _ (hb0 0) (hsing 0)
  obtain ⟨r, s, h₂⟩ := exists_entry_of_singular _ (hb0 1) (hsing 1)
  have hsum : det (entry i j + entry r s) = 0 := by
    rw [h₁, h₂, ← map_add, ← he]
    exact S.2 _ (S.1.carrier.add_mem (b 0).2 (b 1).2)
  have heq (T : IsotropicSpace Q 2) (h0 : (b 0 : V) ∈ T.1.carrier)
      (h1 : (b 1 : V) ∈ T.1.carrier) : S = T := by
    apply Subtype.ext
    apply LinFlat.ext
    refine Submodule.eq_of_le_of_finrank_eq ?_ (S.1.finrank_eq.trans T.1.finrank_eq.symm)
    intro x hx
    have hrepr := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
    rw [Fin.sum_univ_two] at hrepr
    rw [← show (b.repr ⟨x, hx⟩ 0 • (b 0 : V) + b.repr ⟨x, hx⟩ 1 • (b 1 : V)) = x from hrepr]
    exact T.1.carrier.add_mem (T.1.carrier.smul_mem _ h0) (T.1.carrier.smul_mem _ h1)
  rcases (det_entry_add_eq_zero i j r s).mp hsum with rfl | rfl
  · left
    refine ⟨i, heq (columnPlane e he i) ?_ ?_⟩
    · refine ⟨direction j, ?_⟩
      change e.symm (entry i j) = _
      rw [h₁, e.symm_apply_apply]
    · refine ⟨direction s, ?_⟩
      change e.symm (entry i s) = _
      rw [h₂, e.symm_apply_apply]
  · right
    refine ⟨j, heq (rowPlane e he j) ?_ ?_⟩
    · refine ⟨direction i, ?_⟩
      change e.symm (rowMatrix j (direction i)) = _
      rw [← entry_eq_row, h₁, e.symm_apply_apply]
    · refine ⟨direction r, ?_⟩
      change e.symm (rowMatrix j (direction r)) = _
      rw [← entry_eq_row, h₂, e.symm_apply_apply]

/-- The isotropic planes are parametrized by the disjoint union of the
three column directions and the three row directions. -/
noncomputable def planeEquiv (e : V ≃ₗ[ZMod 2] MatrixCoordinates)
    (he : ∀ x, Q x = det (e x)) : Fin 3 ⊕ Fin 3 ≃ IsotropicSpace Q 2 := by
  have hcol : Function.Injective (columnPlane e he) := by
    intro i r h
    have hle := (gridPoint_le_columnPlane_iff e he i 0 i).mpr rfl
    rw [h] at hle
    exact ((gridPoint_le_columnPlane_iff e he i 0 r).mp hle).symm
  have hrow : Function.Injective (rowPlane e he) := by
    intro j s h
    have hle := (gridPoint_le_rowPlane_iff e he 0 j j).mpr rfl
    rw [h] at hle
    exact ((gridPoint_le_rowPlane_iff e he 0 j s).mp hle).symm
  have hne (i j : Fin 3) : columnPlane e he i ≠ rowPlane e he j := by
    intro h
    obtain ⟨s, hs⟩ := exists_ne j
    have hle := (gridPoint_le_columnPlane_iff e he i s i).mpr rfl
    rw [h] at hle
    exact hs ((gridPoint_le_rowPlane_iff e he i s j).mp hle).symm
  refine Equiv.ofBijective (Sum.elim (columnPlane e he) (rowPlane e he)) ⟨?_, ?_⟩
  · rintro (i | j) (r | s) h
    · exact congrArg Sum.inl (hcol h)
    · exact (hne i s h).elim
    · exact (hne r j h.symm).elim
    · exact congrArg Sum.inr (hrow h)
  · intro S
    rcases isotropic_plane_eq_column_or_row e he S with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact ⟨Sum.inl i, hi.symm⟩
    · exact ⟨Sum.inr j, hj.symm⟩

/-- A split binary quadratic space of rank two has six isotropic planes. -/
theorem card_isotropic_plane [FiniteDimensional (ZMod 2) V]
    (hV : Module.finrank (ZMod 2) V = 4) (hQ : IsPlusType Q 2) :
    Nat.card (IsotropicSpace Q 2) = 6 := by
  obtain ⟨e, he⟩ := exists_det_coordinates hV hQ
  rw [← Nat.card_congr (planeEquiv e he), Nat.card_eq_fintype_card]
  simp

end Grassmann.DegreeOne.Polar.RankTwo
