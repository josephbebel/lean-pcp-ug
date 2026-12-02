import Grassmann.HGraph.PseudorandomRestriction

/-!
# Vertices of the Grassmann graph `Gr_{k,ℓ}`

Khot, Minzer and Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), work with two graphs: the Grassmann graph `Gr_{k,ℓ}` whose vertices are
the `ℓ`-dimensional subspaces of `F₂^k` (`GrVertex`), and the auxiliary graph `H_{k,ℓ}` whose
vertices are `ℓ`-tuples of vectors (`HVertex (Fin ℓ) V`).  Section 2.2 relates them through the
map sending a tuple to its span (`spanTuple`).

This file introduces the Grassmann side and proves the counting fact that the comparisons
between the two graphs rest on: the number of `ℓ`-tuples spanning a fixed `ℓ`-dimensional
subspace does not depend on the subspace (`card_spanFiber_eq_orderedBasisCount`,
`sum_grPullback`).  That is the formal content of the paper's "choosing `x ∈ S*` uniformly at
random corresponds to choosing `L ∈ S` uniformly at random and picking a random basis".

Throughout, the ambient module `V` plays the role of `F₂^k`, so `k` is
`Module.finrank F2 V`.
-/

noncomputable section

namespace Grassmann

open Boolean

universe u u'

variable {V : Type u} [AddCommGroup V] [Module F2 V]

/-- Vertices of the Grassmann graph: the `ell`-dimensional subspaces of `V`. -/
def GrVertex (ell : ℕ) (V : Type u) [AddCommGroup V] [Module F2 V] : Type u :=
  { L : Submodule F2 V // Module.finrank F2 L = ell }

namespace GrVertex

variable {ell : ℕ}

instance : CoeOut (GrVertex ell V) (Submodule F2 V) := ⟨Subtype.val⟩

instance instDecidableEq : DecidableEq (GrVertex ell V) := by
  classical
  exact fun _ _ => inferInstance

instance instFinite [Finite V] : Finite (GrVertex ell V) := by
  unfold GrVertex
  infer_instance

instance instFintype [Finite V] : Fintype (GrVertex ell V) :=
  Fintype.ofFinite _

theorem ext {L L' : GrVertex ell V} (h : (L : Submodule F2 V) = L') : L = L' :=
  Subtype.ext h

end GrVertex

/-- The span of an `H`-vertex, i.e. of an `ell`-tuple of ambient vectors. -/
def spanTuple {ell : ℕ} (x : HVertex (Fin ell) V) : Submodule F2 V :=
  Submodule.span F2 (Set.range x)

/-- A tuple is independent when its entries are linearly independent, i.e. it is an ordered
basis of its own span.  Only such tuples contribute to the set `S*` of TR18-006 Section 2.2. -/
def IndepTuple {ell : ℕ} (x : HVertex (Fin ell) V) : Prop :=
  LinearIndependent F2 x

theorem finrank_spanTuple {ell : ℕ} {x : HVertex (Fin ell) V} (hx : IndepTuple x) :
    Module.finrank F2 (spanTuple x) = ell := by
  rw [spanTuple, finrank_span_eq_card hx, Fintype.card_fin]

/-- Every entry of a tuple lies in its span. -/
theorem mem_spanTuple {ell : ℕ} (x : HVertex (Fin ell) V) (i : Fin ell) :
    x i ∈ spanTuple x :=
  Submodule.subset_span (Set.mem_range_self i)

/-- The Grassmann vertex spanned by an independent tuple. -/
def grVertexOfIndep {ell : ℕ} {x : HVertex (Fin ell) V} (hx : IndepTuple x) :
    GrVertex ell V :=
  ⟨spanTuple x, finrank_spanTuple hx⟩

@[simp] theorem grVertexOfIndep_coe {ell : ℕ} {x : HVertex (Fin ell) V}
    (hx : IndepTuple x) : ((grVertexOfIndep hx : GrVertex ell V) : Submodule F2 V) =
      spanTuple x :=
  rfl

/-! ## The fibers of the span map

The fiber of `spanTuple` over a subspace `L`, restricted to independent tuples, is
the set of ordered bases of `L`.  We record it twice: once as a subtype of ambient
tuples (the shape the applications need) and once as a subtype of `L`-valued tuples
(the shape that transports along a linear equivalence).
-/

/-- Ambient tuples that are ordered bases of `L`. -/
abbrev SpanFiber (ell : ℕ) (L : Submodule F2 V) : Type u :=
  { x : HVertex (Fin ell) V // IndepTuple x ∧ spanTuple x = L }

/-- `L`-valued tuples that are ordered bases of `L`. -/
abbrev OrderedBases (ell : ℕ) (L : Submodule F2 V) : Type u :=
  { x : Fin ell → L // LinearIndependent F2 x ∧ Submodule.span F2 (Set.range x) = ⊤ }

theorem mem_of_spanTuple_eq {ell : ℕ} {L : Submodule F2 V} {x : HVertex (Fin ell) V}
    (h : spanTuple x = L) (i : Fin ell) : x i ∈ L :=
  h ▸ mem_spanTuple x i

/-- The span of a lifted tuple is the image of the span of the lift. -/
theorem spanTuple_coe {ell : ℕ} {L : Submodule F2 V} (y : Fin ell → L) :
    spanTuple (fun i => (y i : V)) =
      Submodule.map L.subtype (Submodule.span F2 (Set.range y)) := by
  rw [spanTuple, Submodule.map_span, ← Set.range_comp]
  rfl

/-- An ambient ordered basis of `L` is the same thing as an `L`-valued one. -/
def spanFiberEquivOrderedBases (ell : ℕ) (L : Submodule F2 V) :
    SpanFiber ell L ≃ OrderedBases ell L where
  toFun x :=
    ⟨fun i => ⟨x.1 i, mem_of_spanTuple_eq x.2.2 i⟩, by
      refine ⟨LinearIndependent.of_comp L.subtype ?_, ?_⟩
      · exact x.2.1
      · apply Submodule.map_injective_of_injective (Submodule.injective_subtype L)
        rw [Submodule.map_top, Submodule.range_subtype,
          ← spanTuple_coe (L := L) (fun i => ⟨x.1 i, mem_of_spanTuple_eq x.2.2 i⟩)]
        exact x.2.2⟩
  invFun y :=
    ⟨fun i => (y.1 i : V), by
      refine ⟨?_, ?_⟩
      · exact y.2.1.map' L.subtype (Submodule.ker_subtype L)
      · rw [spanTuple_coe, y.2.2, Submodule.map_top, Submodule.range_subtype]⟩
  left_inv x := Subtype.ext (funext fun i => rfl)
  right_inv y := Subtype.ext (funext fun i => Subtype.ext rfl)

section Transport

variable {W : Type u'} [AddCommGroup W] [Module F2 W]

/-- Ordered bases transport along any linear equivalence of the two subspaces, even
when they live in different ambient modules. -/
def orderedBasesEquivOfLinearEquiv {ell : ℕ} {L : Submodule F2 V} {L' : Submodule F2 W}
    (e : L ≃ₗ[F2] L') : OrderedBases ell L ≃ OrderedBases ell L' where
  toFun y :=
    ⟨fun i => e (y.1 i), by
      refine ⟨y.2.1.map' (e : L →ₗ[F2] L') (LinearEquiv.ker e), ?_⟩
      have hmap : Submodule.map (e : L →ₗ[F2] L') (Submodule.span F2 (Set.range y.1)) = ⊤ := by
        rw [y.2.2, Submodule.map_top]
        exact LinearEquiv.range e
      rw [Submodule.map_span] at hmap
      rw [show (Set.range fun i => e (y.1 i)) = ((e : L →ₗ[F2] L') : L → L') '' Set.range y.1 by
        rw [← Set.range_comp]; rfl]
      exact hmap⟩
  invFun y :=
    ⟨fun i => e.symm (y.1 i), by
      refine ⟨y.2.1.map' (e.symm : L' →ₗ[F2] L) (LinearEquiv.ker e.symm), ?_⟩
      have hmap :
          Submodule.map (e.symm : L' →ₗ[F2] L) (Submodule.span F2 (Set.range y.1)) = ⊤ := by
        rw [y.2.2, Submodule.map_top]
        exact LinearEquiv.range e.symm
      rw [Submodule.map_span] at hmap
      rw [show (Set.range fun i => e.symm (y.1 i)) =
          ((e.symm : L' →ₗ[F2] L) : L' → L) '' Set.range y.1 by
        rw [← Set.range_comp]; rfl]
      exact hmap⟩
  left_inv y := Subtype.ext (funext fun i => by simp)
  right_inv y := Subtype.ext (funext fun i => by simp)

end Transport

/-- The number of ordered bases of an `ell`-dimensional `F₂`-space, computed in the
standard model `F₂^ell`. -/
def orderedBasisCount (ell : ℕ) : ℕ :=
  Nat.card (OrderedBases ell (⊤ : Submodule F2 (Fin ell → F2)))

/-- **The basis count of TR18-006 Section 2.2.**  The number of ordered bases of an
`ell`-dimensional subspace is `orderedBasisCount ell`, so the span map has constant fibers over
the Grassmann vertices.  This is the formal content of "choosing `x ∈ S*` uniformly
corresponds to choosing `L ∈ S` uniformly and picking a random basis". -/
theorem card_spanFiber_eq_orderedBasisCount {ell : ℕ} [Finite V] (L : GrVertex ell V) :
    Nat.card (SpanFiber ell (L : Submodule F2 V)) = orderedBasisCount ell := by
  have hrank : Module.finrank F2 (L : Submodule F2 V) =
      Module.finrank F2 (⊤ : Submodule F2 (Fin ell → F2)) := by
    rw [L.2, finrank_top, Module.finrank_fin_fun]
  obtain ⟨e⟩ :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
      (R := F2) (M := (L : Submodule F2 V))
      (M' := ((⊤ : Submodule F2 (Fin ell → F2)) : Submodule F2 (Fin ell → F2))) hrank
  exact Nat.card_congr
    ((spanFiberEquivOrderedBases ell (L : Submodule F2 V)).trans
      (orderedBasesEquivOfLinearEquiv (ell := ell) e))

/-- The fibers of the span map all have the same size. -/
theorem card_spanFiber_eq {ell : ℕ} [Finite V] (L L' : GrVertex ell V) :
    Nat.card (SpanFiber ell (L : Submodule F2 V)) =
      Nat.card (SpanFiber ell (L' : Submodule F2 V)) := by
  rw [card_spanFiber_eq_orderedBasisCount, card_spanFiber_eq_orderedBasisCount]

/-! ## Pulling a Grassmann weight back to the `H` graph

The paper's `S ↦ S*` map is the special case of `grPullback` where the weight is the
indicator of `S`.  Working with a general weight keeps the counting lemma below
independent of the set, and it is the form both Lemma 2.7 and Lemma 2.8 use.
-/

section Pullback

variable [Finite V]

open Boolean
open Classical in
/-- Pull a weight on Grassmann vertices back to the `H` graph: an independent tuple
receives the weight of its span, a dependent tuple receives `0`. -/
def grPullback {ell : ℕ} (g : GrVertex ell V → ℝ) (x : HVertex (Fin ell) V) : ℝ :=
  ∑ L : GrVertex ell V,
    if IndepTuple x ∧ spanTuple x = (L : Submodule F2 V) then g L else 0

theorem grPullback_of_indep {ell : ℕ} (g : GrVertex ell V → ℝ)
    {x : HVertex (Fin ell) V} (hx : IndepTuple x) :
    grPullback g x = g (grVertexOfIndep hx) := by
  classical
  have hterm : ∀ L : GrVertex ell V,
      (if IndepTuple x ∧ spanTuple x = (L : Submodule F2 V) then g L else 0) =
        (if grVertexOfIndep hx = L then g L else 0) := by
    intro L
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨-, h⟩
      exact Subtype.ext h
    · intro h
      exact ⟨hx, congrArg Subtype.val h⟩
  rw [grPullback, Finset.sum_congr rfl fun L _ => hterm L,
    Finset.sum_ite_eq Finset.univ (grVertexOfIndep hx) g]
  simp

theorem grPullback_of_not_indep {ell : ℕ} (g : GrVertex ell V → ℝ)
    {x : HVertex (Fin ell) V} (hx : ¬ IndepTuple x) : grPullback g x = 0 := by
  classical
  rw [grPullback]
  apply Finset.sum_eq_zero
  intro L _
  exact ite_eq_right fun h => hx h.1

open Boolean
open Classical in
/-- The set of ambient ordered bases of `L`, as a `Finset` of `H`-vertices, has the
constant size `orderedBasisCount ell`. -/
theorem card_filter_spanFiber {ell : ℕ} [Fintype V] [DecidableEq V] (L : GrVertex ell V) :
    (Finset.univ.filter fun x : HVertex (Fin ell) V =>
        IndepTuple x ∧ spanTuple x = (L : Submodule F2 V)).card =
      orderedBasisCount ell := by
  classical
  rw [← card_spanFiber_eq_orderedBasisCount L, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- **The uniform-basis correspondence.**  Summing a pulled-back weight over all
`H`-vertices is the same as summing over Grassmann vertices, up to the constant
number of ordered bases.  This is TR18-006's "choosing `x ∈ S*` uniformly at random
corresponds to choosing `L ∈ S` uniformly at random and picking a random basis". -/
theorem sum_grPullback {ell : ℕ} [Fintype V] [DecidableEq V] (g : GrVertex ell V → ℝ) :
    ∑ x : HVertex (Fin ell) V, grPullback g x =
      (orderedBasisCount ell : ℝ) * ∑ L : GrVertex ell V, g L := by
  classical
  rw [Finset.mul_sum]
  simp only [grPullback]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, card_filter_spanFiber L, nsmul_eq_mul]

end Pullback

end Grassmann
