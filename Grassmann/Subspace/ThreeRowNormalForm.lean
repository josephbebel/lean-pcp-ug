import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

/-!
# Three-row quotient primitives for Lemma 4.6

Lemma 4.6 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), concerns three rowspaces `A`, `B`, `C` with `A ⊓ B ⊓ C = ⊥`. It
quotients by the common part of the first two rowspaces, informally setting the shared `w`
variables to zero. This file proves the linear algebra of that step and of the resulting normal
form:

* after quotienting by `A ⊓ B`, the images of `A` and `B` are disjoint, containment in pairwise
  sums descends to the quotient, and the quotient map is injective on `C`;
* two subspaces split as a shared block `A ⊓ B` and private complements of it inside `A` and
  inside `B`, and the map summing the three blocks (`intersectionPrivateSumMap`) is
  injective with range `A ⊔ B`;
* in the canonical model `ThreeRowAmbient` with coordinates
  `(w, y_head, y_tail, z_head, z_tail)`, the rowspaces `Span(w, y_head, y_tail)`,
  `Span(w, z_head, z_tail)` and `Span(y_head + z_head, y_tail, z_tail)` have trivial triple
  intersection, the first two meet in the `w`-axis, and each lies in the sum of the other two.
-/

noncomputable section

namespace Grassmann

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/--
Quotienting by `A ⊓ B` makes the images of `A` and `B` disjoint.

This is the formal version of the Lemma 4.6 move where the common `w`-block of
the first two rowspaces is set to zero before applying Appendix A.1.
-/
theorem map_mkQ_inf_eq_bot (A B : Submodule R V) :
    A.map (A ⊓ B).mkQ ⊓ B.map (A ⊓ B).mkQ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rcases hx.1 with ⟨a, haA, hxa⟩
  rcases hx.2 with ⟨b, hbB, hxb⟩
  have hqeq : (A ⊓ B).mkQ a = (A ⊓ B).mkQ b := by
    rw [hxa, hxb]
  have hdiff : a - b ∈ A ⊓ B := by
    rw [Submodule.mkQ_apply] at hqeq
    exact (Submodule.Quotient.eq (A ⊓ B)).mp hqeq
  have haB : a ∈ B := by
    have hsum : a - b + b ∈ B := B.add_mem hdiff.2 hbB
    simpa using hsum
  have haInf : a ∈ A ⊓ B := ⟨haA, haB⟩
  have hqa : (A ⊓ B).mkQ a = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact haInf
  rw [Submodule.mem_bot]
  rw [← hxa, hqa]

/--
If `C ≤ A ⊔ B`, then the image of `C` in any quotient is contained in the sum
of the quotient images of `A` and `B`.
-/
theorem map_mkQ_le_sup_of_le_sup {A B C K : Submodule R V} (hC : C ≤ A ⊔ B) :
    C.map K.mkQ ≤ A.map K.mkQ ⊔ B.map K.mkQ := by
  calc
    C.map K.mkQ ≤ (A ⊔ B).map K.mkQ := Submodule.map_mono hC
    _ = A.map K.mkQ ⊔ B.map K.mkQ := by
          rw [Submodule.map_sup]

/--
The quotient map by `K` has trivial kernel on a submodule `C` disjoint from
`K`.
-/
theorem ker_mkQ_comp_subtype_eq_bot_of_disjoint {C K : Submodule R V}
    (hdis : Disjoint C K) :
    LinearMap.ker (K.mkQ.comp C.subtype) = ⊥ := by
  rw [Submodule.disjoint_def] at hdis
  ext x
  constructor
  · intro hx
    rw [LinearMap.mem_ker] at hx
    have hxK : (x : V) ∈ K := by
      change K.mkQ (x : V) = 0 at hx
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      exact hx
    have hx0 : (x : V) = 0 := hdis (x : V) x.2 hxK
    rw [Submodule.mem_bot]
    exact Subtype.ext hx0
  · intro hx
    rw [Submodule.mem_bot] at hx
    rw [hx]
    simp

/--
Equivalently, quotienting by `K` is injective on any submodule `C` disjoint
from `K`.
-/
theorem mkQ_comp_subtype_injective_of_disjoint {C K : Submodule R V}
    (hdis : Disjoint C K) :
    Function.Injective (fun x : C => K.mkQ (x : V)) := by
  have hker := ker_mkQ_comp_subtype_eq_bot_of_disjoint (C := C) (K := K) hdis
  intro x y hxy
  change K.mkQ (x : V) = K.mkQ (y : V) at hxy
  have hsubKer : x - y ∈ LinearMap.ker (K.mkQ.comp C.subtype) := by
    rw [LinearMap.mem_ker]
    change K.mkQ ((x : V) - (y : V)) = 0
    rw [map_sub, hxy, sub_self]
  rw [hker, Submodule.mem_bot] at hsubKer
  exact sub_eq_zero.mp hsubKer

/--
The triple-intersection hypothesis used in Lemma 4.6 gives disjointness of the
third rowspace from the quotient kernel `A ⊓ B`.
-/
theorem disjoint_of_inf_inf_eq_bot {A B C : Submodule R V}
    (hABC : A ⊓ B ⊓ C = ⊥) :
    Disjoint C (A ⊓ B) := by
  rw [Submodule.disjoint_def]
  intro x hxC hxAB
  have hx : x ∈ A ⊓ B ⊓ C := ⟨hxAB, hxC⟩
  rw [hABC] at hx
  exact hx

/--
Under the Lemma 4.6 triple-intersection hypothesis, quotienting by `A ⊓ B` is
injective on `C`.
-/
theorem mkQ_intersection_injective_on_third {A B C : Submodule R V}
    (hABC : A ⊓ B ⊓ C = ⊥) :
    Function.Injective (fun x : C => (A ⊓ B).mkQ (x : V)) :=
  mkQ_comp_subtype_injective_of_disjoint (disjoint_of_inf_inf_eq_bot hABC)

section Complements

variable {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]

/--
Inside a vector subspace `C`, split off a complement to `A ⊓ C`, then view that
complement back in the ambient space.

This is the algebraic operation used in TR18-006 Lemma 4.6 when an intersection
block is peeled away while keeping the remaining block inside one rowspace.
-/
theorem exists_inf_complement_inside (A C : Submodule K E) :
    ∃ D : Submodule K E,
      D ≤ C ∧ Disjoint (A ⊓ C) D ∧ (A ⊓ C) ⊔ D = C := by
  let AInC : Submodule K C := Submodule.comap C.subtype A
  rcases Submodule.exists_isCompl AInC with ⟨DInC, hDInC⟩
  let D : Submodule K E := Submodule.map C.subtype DInC
  refine ⟨D, ?_, ?_, ?_⟩
  · rintro x ⟨y, _hyD, rfl⟩
    exact y.2
  · rw [Submodule.disjoint_def]
    intro x hxAC hxD
    rcases hxD with ⟨y, hyD, hyx⟩
    have hyx' : (y : E) = x := hyx
    have hyA : y ∈ AInC := by
      change (y : E) ∈ A
      exact hyx'.symm ▸ hxAC.1
    have hdis : Disjoint AInC DInC := hDInC.disjoint
    rw [Submodule.disjoint_def] at hdis
    have hy0 : y = 0 := hdis y hyA hyD
    rw [← hyx', hy0]
    simp
  · apply le_antisymm
    · exact sup_le inf_le_right (by rintro x ⟨y, _hyD, rfl⟩; exact y.2)
    · intro x hxC
      let xc : C := ⟨x, hxC⟩
      have hxcTop : xc ∈ (⊤ : Submodule K C) := by simp
      rw [← hDInC.sup_eq_top] at hxcTop
      rcases Submodule.mem_sup.mp hxcTop with ⟨a, haA, d, hdD, hsum⟩
      have haAC : (a : E) ∈ A ⊓ C := ⟨haA, a.2⟩
      have hdD' : (d : E) ∈ D := ⟨d, hdD, rfl⟩
      have hxsum : x = (a : E) + (d : E) := by
        calc
          x = (xc : E) := rfl
          _ = ((a + d : C) : E) := by rw [hsum]
          _ = (a : E) + (d : E) := rfl
      rw [hxsum]
      exact Submodule.add_mem_sup haAC hdD'

/--
Split both sides of an intersection into their shared block plus internal
complements.  For rowspaces `A` and `B`, this is the finite-dimensional linear
algebra move that produces the shared `w`-block and the two private blocks.
-/
theorem exists_pair_inf_complements_inside (A B : Submodule K E) :
    ∃ A' B' : Submodule K E,
      A' ≤ A ∧ B' ≤ B ∧
        Disjoint (A ⊓ B) A' ∧ Disjoint (A ⊓ B) B' ∧
          (A ⊓ B) ⊔ A' = A ∧ (A ⊓ B) ⊔ B' = B := by
  rcases exists_inf_complement_inside B A with ⟨A', hA'le, hA'dis, hA'sup⟩
  rcases exists_inf_complement_inside A B with ⟨B', hB'le, hB'dis, hB'sup⟩
  refine ⟨A', B', hA'le, hB'le, ?_, hB'dis, ?_, hB'sup⟩
  · simpa [inf_comm] using hA'dis
  · simpa [inf_comm] using hA'sup

/--
A subspace of `A` disjoint from the shared part `A ⊓ B` is disjoint from all
of `B`.  After choosing the private `A`-block, this rules out accidental
overlap with the `B` rowspace.
-/
theorem disjoint_left_private_of_disjoint_inf {A B U : Submodule K E}
    (hU : U ≤ A) (hUdis : Disjoint (A ⊓ B) U) :
    Disjoint U B := by
  rw [Submodule.disjoint_def] at hUdis ⊢
  intro x hxU hxB
  exact hUdis x ⟨hU hxU, hxB⟩ hxU

/--
Private blocks chosen on the two sides of an intersection are mutually
disjoint.  This is the direct-sum fact used when turning intersection
decompositions into coordinates.
-/
theorem disjoint_private_blocks_of_disjoint_inf {A B U V : Submodule K E}
    (hU : U ≤ A) (hV : V ≤ B) (hUdis : Disjoint (A ⊓ B) U) :
    Disjoint U V :=
  Disjoint.mono_right hV (disjoint_left_private_of_disjoint_inf hU hUdis)

/--
Coordinates for the shared/private/private decomposition of two rowspaces:
`A ⊓ B`, a private block `U ≤ A`, and a private block `V ≤ B`.
-/
abbrev IntersectionPrivateCoordinates (A B U V : Submodule K E) :=
  (↥(A ⊓ B) × U) × V

/-- Sum the shared, left-private, and right-private coordinates in the ambient space. -/
def intersectionPrivateSumMap (A B U V : Submodule K E) :
    IntersectionPrivateCoordinates A B U V →ₗ[K] E where
  toFun x := (x.1.1 : E) + (x.1.2 : E) + (x.2 : E)
  map_add' x y := by
    change ((x.1.1 : E) + (y.1.1 : E)) + ((x.1.2 : E) + (y.1.2 : E)) +
        ((x.2 : E) + (y.2 : E)) =
      ((x.1.1 : E) + (x.1.2 : E) + (x.2 : E)) +
        ((y.1.1 : E) + (y.1.2 : E) + (y.2 : E))
    abel
  map_smul' c x := by
    change c • (x.1.1 : E) + c • (x.1.2 : E) + c • (x.2 : E) =
      c • ((x.1.1 : E) + (x.1.2 : E) + (x.2 : E))
    rw [smul_add, smul_add]

/--
The shared/private/private coordinate sum has trivial kernel as soon as the two
private blocks are internal complements to the shared part on their respective
sides.
-/
theorem intersectionPrivateSumMap_eq_zero {A B U V : Submodule K E}
    (hU : U ≤ A) (hV : V ≤ B)
    (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V)
    {x : IntersectionPrivateCoordinates A B U V}
    (hx : intersectionPrivateSumMap A B U V x = 0) :
    x = 0 := by
  rcases x with ⟨⟨w, u⟩, v⟩
  change (w : E) + (u : E) + (v : E) = 0 at hx
  have hwuA : (w : E) + (u : E) ∈ A := A.add_mem w.2.1 (hU u.2)
  have hwuB : (w : E) + (u : E) ∈ B := by
    have hsumB : (w : E) + (u : E) + (v : E) ∈ B := by
      rw [hx]
      exact B.zero_mem
    have hvB : (v : E) ∈ B := hV v.2
    have hsubB : ((w : E) + (u : E) + (v : E)) - (v : E) ∈ B :=
      B.sub_mem hsumB hvB
    have hsubEq :
        ((w : E) + (u : E) + (v : E)) - (v : E) = (w : E) + (u : E) := by
      abel
    rwa [hsubEq] at hsubB
  have hwuW : (w : E) + (u : E) ∈ A ⊓ B := ⟨hwuA, hwuB⟩
  have huW : (u : E) ∈ A ⊓ B := by
    have hsubW : ((w : E) + (u : E)) - (w : E) ∈ A ⊓ B :=
      (A ⊓ B).sub_mem hwuW w.2
    have hsubEq : ((w : E) + (u : E)) - (w : E) = (u : E) := by
      abel
    rwa [hsubEq] at hsubW
  have hUdis' : Disjoint (A ⊓ B) U := hUdis
  rw [Submodule.disjoint_def] at hUdis'
  have hu0E : (u : E) = 0 := hUdis' (u : E) huW u.2
  have hxwv : (w : E) + (v : E) = 0 := by
    simpa [hu0E, add_assoc] using hx
  have hvW : (v : E) ∈ A ⊓ B := by
    have hsumW : (w : E) + (v : E) ∈ A ⊓ B := by
      rw [hxwv]
      exact (A ⊓ B).zero_mem
    have hsubW : ((w : E) + (v : E)) - (w : E) ∈ A ⊓ B :=
      (A ⊓ B).sub_mem hsumW w.2
    have hsubEq : ((w : E) + (v : E)) - (w : E) = (v : E) := by
      abel
    rwa [hsubEq] at hsubW
  have hVdis' : Disjoint (A ⊓ B) V := hVdis
  rw [Submodule.disjoint_def] at hVdis'
  have hv0E : (v : E) = 0 := hVdis' (v : E) hvW v.2
  have hw0E : (w : E) = 0 := by
    simpa [hu0E, hv0E] using hx
  ext <;> simp [hw0E, hu0E, hv0E]

/--
The coordinate sum map for the shared/private/private decomposition is
injective.  This is the direct-sum half of the coordinate model for the first
two rowspaces.
-/
theorem intersectionPrivateSumMap_injective {A B U V : Submodule K E}
    (hU : U ≤ A) (hV : V ≤ B)
    (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V) :
    Function.Injective (intersectionPrivateSumMap A B U V) := by
  intro x y hxy
  have hzero : intersectionPrivateSumMap A B U V (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hsub0 : x - y = 0 :=
    intersectionPrivateSumMap_eq_zero hU hV hUdis hVdis hzero
  exact sub_eq_zero.mp hsub0

/--
If the shared block plus the two private blocks recover `A` and `B`, then the
coordinate sum map has range exactly `A ⊔ B`.
-/
theorem range_intersectionPrivateSumMap {A B U V : Submodule K E}
    (hU : U ≤ A) (hV : V ≤ B)
    (hUsup : (A ⊓ B) ⊔ U = A) (hVsup : (A ⊓ B) ⊔ V = B) :
    LinearMap.range (intersectionPrivateSumMap A B U V) = A ⊔ B := by
  apply le_antisymm
  · rintro x ⟨coord, rfl⟩
    have hleft : (coord.1.1 : E) + (coord.1.2 : E) ∈ A :=
      A.add_mem coord.1.1.2.1 (hU coord.1.2.2)
    have hright : (coord.2 : E) ∈ B := hV coord.2.2
    exact Submodule.add_mem_sup hleft hright
  · apply sup_le
    · intro a haA
      have haSup : a ∈ (A ⊓ B) ⊔ U := by
        rw [hUsup]
        exact haA
      rcases Submodule.mem_sup.mp haSup with ⟨w, hwW, u, huU, hsum⟩
      refine ⟨((⟨w, hwW⟩, ⟨u, huU⟩), (0 : V)), ?_⟩
      change w + u + (0 : E) = a
      simp [hsum]
    · intro b hbB
      have hbSup : b ∈ (A ⊓ B) ⊔ V := by
        rw [hVsup]
        exact hbB
      rcases Submodule.mem_sup.mp hbSup with ⟨w, hwW, v, hvV, hsum⟩
      refine ⟨((⟨w, hwW⟩, (0 : U)), ⟨v, hvV⟩), ?_⟩
      change w + (0 : E) + v = b
      simp [hsum]

end Complements

section Canonical

variable {W H Y Z : Type*}
variable [AddCommGroup W] [AddCommGroup H] [AddCommGroup Y] [AddCommGroup Z]
variable [Module R W] [Module R H] [Module R Y] [Module R Z]

/--
The ambient space of the canonical three-row normal form in Lemma 4.6, with coordinates
`(w, y_head, y_tail, z_head, z_tail)`; the two head coordinates range over the same space `H`.
In the paper the normal form describes the row spans of `M₁'`, `M₂'`, `M₃'`, the matrices left
after removing the rows spanning the triple intersection; `w` spans the intersection of the first
two row spans.
-/
abbrev ThreeRowAmbient (W H Y Z : Type*) :=
  (((W × H) × Y) × H) × Z

/-- First canonical rowspace: `Span(w, y_head, y_tail)`. -/
def canonicalFirstMap :
    ((W × H) × Y) →ₗ[R] ThreeRowAmbient W H Y Z where
  toFun x := (((x.1, x.2), 0), 0)
  map_add' x y := by
    ext <;> simp
  map_smul' c x := by
    ext <;> simp

/-- Second canonical rowspace: `Span(w, z_head, z_tail)`. -/
def canonicalSecondMap :
    ((W × H) × Z) →ₗ[R] ThreeRowAmbient W H Y Z where
  toFun x := ((((x.1.1, 0), 0), x.1.2), x.2)
  map_add' x y := by
    ext <;> simp
  map_smul' c x := by
    ext <;> simp

/-- Third canonical rowspace: `Span(y_head + z_head, y_tail, z_tail)`. -/
def canonicalThirdMap :
    ((H × Y) × Z) →ₗ[R] ThreeRowAmbient W H Y Z where
  toFun x := ((((0, x.1.1), x.1.2), x.1.1), x.2)
  map_add' x y := by
    ext <;> simp
  map_smul' c x := by
    ext <;> simp

/-- The first canonical rowspace from Lemma 4.6. -/
def canonicalFirstRowSpace : Submodule R (ThreeRowAmbient W H Y Z) :=
  LinearMap.range (canonicalFirstMap (R := R) (W := W) (H := H) (Y := Y) (Z := Z))

/-- The second canonical rowspace from Lemma 4.6. -/
def canonicalSecondRowSpace : Submodule R (ThreeRowAmbient W H Y Z) :=
  LinearMap.range (canonicalSecondMap (R := R) (W := W) (H := H) (Y := Y) (Z := Z))

/-- The third canonical rowspace from Lemma 4.6. -/
def canonicalThirdRowSpace : Submodule R (ThreeRowAmbient W H Y Z) :=
  LinearMap.range (canonicalThirdMap (R := R) (W := W) (H := H) (Y := Y) (Z := Z))

/-- The shared `w`-axis in the first two canonical rowspaces. -/
def canonicalSharedMap : W →ₗ[R] ThreeRowAmbient W H Y Z where
  toFun w := ((((w, 0), 0), 0), 0)
  map_add' x y := by
    ext <;> simp
  map_smul' c x := by
    ext <;> simp

/-- The shared `w`-axis as a submodule. -/
def canonicalSharedRowSpace : Submodule R (ThreeRowAmbient W H Y Z) :=
  LinearMap.range (canonicalSharedMap (R := R) (W := W) (H := H) (Y := Y) (Z := Z))

theorem canonicalFirstMap_injective :
    Function.Injective
      (canonicalFirstMap (R := R) (W := W) (H := H) (Y := Y) (Z := Z)) := by
  intro x y hxy
  exact congrArg (fun p : ThreeRowAmbient W H Y Z => p.1.1) hxy

theorem canonicalSecondMap_injective :
    Function.Injective
      (canonicalSecondMap (R := R) (W := W) (H := H) (Y := Y) (Z := Z)) := by
  intro x y hxy
  exact congrArg (fun p : ThreeRowAmbient W H Y Z => ((p.1.1.1.1, p.1.2), p.2)) hxy

theorem canonicalThirdMap_injective :
    Function.Injective
      (canonicalThirdMap (R := R) (W := W) (H := H) (Y := Y) (Z := Z)) := by
  intro x y hxy
  exact congrArg (fun p : ThreeRowAmbient W H Y Z => ((p.1.1.1.2, p.1.1.2), p.2)) hxy

theorem canonicalSharedMap_injective :
    Function.Injective
      (canonicalSharedMap (R := R) (W := W) (H := H) (Y := Y) (Z := Z)) := by
  intro x y hxy
  exact congrArg (fun p : ThreeRowAmbient W H Y Z => p.1.1.1.1) hxy

@[simp] theorem ker_canonicalFirstMap :
    LinearMap.ker (canonicalFirstMap (R := R) (W := W) (H := H) (Y := Y) (Z := Z)) =
      ⊥ := by
  ext x
  constructor
  · intro hx
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot]
    exact canonicalFirstMap_injective hx
  · intro hx
    rw [Submodule.mem_bot] at hx
    rw [hx]
    simp

@[simp] theorem ker_canonicalSecondMap :
    LinearMap.ker (canonicalSecondMap (R := R) (W := W) (H := H) (Y := Y) (Z := Z)) =
      ⊥ := by
  ext x
  constructor
  · intro hx
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot]
    exact canonicalSecondMap_injective hx
  · intro hx
    rw [Submodule.mem_bot] at hx
    rw [hx]
    simp

@[simp] theorem ker_canonicalThirdMap :
    LinearMap.ker (canonicalThirdMap (R := R) (W := W) (H := H) (Y := Y) (Z := Z)) =
      ⊥ := by
  ext x
  constructor
  · intro hx
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot]
    exact canonicalThirdMap_injective hx
  · intro hx
    rw [Submodule.mem_bot] at hx
    rw [hx]
    simp

@[simp] theorem ker_canonicalSharedMap :
    LinearMap.ker (canonicalSharedMap (R := R) (W := W) (H := H) (Y := Y) (Z := Z)) =
      ⊥ := by
  ext x
  constructor
  · intro hx
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot]
    exact canonicalSharedMap_injective hx
  · intro hx
    rw [Submodule.mem_bot] at hx
    rw [hx]
    simp

/-- In the canonical model, the first and second rowspaces meet exactly in the shared `w`-axis. -/
theorem canonicalFirst_inf_second_eq_shared :
    canonicalFirstRowSpace (R := R) (W := W) (H := H) (Y := Y) (Z := Z) ⊓
        canonicalSecondRowSpace (R := R) (W := W) (H := H) (Y := Y) (Z := Z) =
      canonicalSharedRowSpace (R := R) (W := W) (H := H) (Y := Y) (Z := Z) := by
  ext x
  constructor
  · rintro ⟨hxFirst, hxSecond⟩
    rcases hxFirst with ⟨a, rfl⟩
    rcases hxSecond with ⟨b, hb⟩
    rcases a with ⟨⟨w, h⟩, y⟩
    rcases b with ⟨⟨w', h'⟩, z⟩
    refine ⟨w, ?_⟩
    simp [canonicalFirstMap, canonicalSecondMap, canonicalSharedMap] at hb ⊢
    simp_all
  · rintro ⟨w, rfl⟩
    constructor
    · exact ⟨((w, 0), 0), rfl⟩
    · exact ⟨((w, 0), 0), rfl⟩

theorem canonicalShared_inf_third_eq_bot :
    canonicalSharedRowSpace (R := R) (W := W) (H := H) (Y := Y) (Z := Z) ⊓
        canonicalThirdRowSpace (R := R) (W := W) (H := H) (Y := Y) (Z := Z) =
      ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rcases hx.1 with ⟨w, rfl⟩
  rcases hx.2 with ⟨c, hc⟩
  rcases c with ⟨⟨h, y⟩, z⟩
  rw [Submodule.mem_bot]
  simp [canonicalSharedMap, canonicalThirdMap] at hc ⊢
  simp_all

/-- In the canonical model, the three rowspaces have trivial common intersection. -/
theorem canonicalFirst_second_third_inf_eq_bot :
    canonicalFirstRowSpace (R := R) (W := W) (H := H) (Y := Y) (Z := Z) ⊓
        canonicalSecondRowSpace (R := R) (W := W) (H := H) (Y := Y) (Z := Z) ⊓
          canonicalThirdRowSpace (R := R) (W := W) (H := H) (Y := Y) (Z := Z) =
      ⊥ := by
  rw [canonicalFirst_inf_second_eq_shared, canonicalShared_inf_third_eq_bot]

/-- In the canonical model, the first rowspace lies in the sum of the second and third. -/
theorem canonicalFirst_le_second_sup_third :
    canonicalFirstRowSpace (R := R) (W := W) (H := H) (Y := Y) (Z := Z) ≤
      canonicalSecondRowSpace (R := R) (W := W) (H := H) (Y := Y) (Z := Z) ⊔
        canonicalThirdRowSpace (R := R) (W := W) (H := H) (Y := Y) (Z := Z) := by
  rintro x ⟨a, rfl⟩
  let b : (W × H) × Z := ((a.1.1, -a.1.2), 0)
  let c : (H × Y) × Z := ((a.1.2, a.2), 0)
  have hb :
      canonicalSecondMap (R := R) (W := W) (H := H) (Y := Y) (Z := Z) b ∈
        canonicalSecondRowSpace (R := R) (W := W) (H := H) (Y := Y) (Z := Z) :=
    ⟨b, rfl⟩
  have hc :
      canonicalThirdMap (R := R) (W := W) (H := H) (Y := Y) (Z := Z) c ∈
        canonicalThirdRowSpace (R := R) (W := W) (H := H) (Y := Y) (Z := Z) :=
    ⟨c, rfl⟩
  convert Submodule.add_mem_sup hb hc using 1
  · ext <;> simp [canonicalFirstMap, canonicalSecondMap, canonicalThirdMap, b, c]

/-- In the canonical model, the second rowspace lies in the sum of the first and third. -/
theorem canonicalSecond_le_first_sup_third :
    canonicalSecondRowSpace (R := R) (W := W) (H := H) (Y := Y) (Z := Z) ≤
      canonicalFirstRowSpace (R := R) (W := W) (H := H) (Y := Y) (Z := Z) ⊔
        canonicalThirdRowSpace (R := R) (W := W) (H := H) (Y := Y) (Z := Z) := by
  rintro x ⟨b, rfl⟩
  let a : (W × H) × Y := ((b.1.1, -b.1.2), 0)
  let c : (H × Y) × Z := ((b.1.2, 0), b.2)
  have ha :
      canonicalFirstMap (R := R) (W := W) (H := H) (Y := Y) (Z := Z) a ∈
        canonicalFirstRowSpace (R := R) (W := W) (H := H) (Y := Y) (Z := Z) :=
    ⟨a, rfl⟩
  have hc :
      canonicalThirdMap (R := R) (W := W) (H := H) (Y := Y) (Z := Z) c ∈
        canonicalThirdRowSpace (R := R) (W := W) (H := H) (Y := Y) (Z := Z) :=
    ⟨c, rfl⟩
  convert Submodule.add_mem_sup ha hc using 1
  · ext <;> simp [canonicalFirstMap, canonicalSecondMap, canonicalThirdMap, a, c]

/-- In the canonical model, the third rowspace lies in the sum of the first and second. -/
theorem canonicalThird_le_first_sup_second :
    canonicalThirdRowSpace (R := R) (W := W) (H := H) (Y := Y) (Z := Z) ≤
      canonicalFirstRowSpace (R := R) (W := W) (H := H) (Y := Y) (Z := Z) ⊔
        canonicalSecondRowSpace (R := R) (W := W) (H := H) (Y := Y) (Z := Z) := by
  rintro x ⟨c, rfl⟩
  let a : (W × H) × Y := ((0, c.1.1), c.1.2)
  let b : (W × H) × Z := ((0, c.1.1), c.2)
  have ha :
      canonicalFirstMap (R := R) (W := W) (H := H) (Y := Y) (Z := Z) a ∈
        canonicalFirstRowSpace (R := R) (W := W) (H := H) (Y := Y) (Z := Z) :=
    ⟨a, rfl⟩
  have hb :
      canonicalSecondMap (R := R) (W := W) (H := H) (Y := Y) (Z := Z) b ∈
        canonicalSecondRowSpace (R := R) (W := W) (H := H) (Y := Y) (Z := Z) :=
    ⟨b, rfl⟩
  convert Submodule.add_mem_sup ha hb using 1
  · ext <;> simp [canonicalFirstMap, canonicalSecondMap, canonicalThirdMap, a, b]

end Canonical

end Grassmann
