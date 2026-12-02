import Grassmann.Graph.Expansion
import Grassmann.Graph.PseudorandomSet

/-!
# Definition 1.6 of Khot–Minzer–Safra: the interval subgraph `Gr_{k,ℓ}[A,B]`

Khot, Minzer and Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), Definition 1.6: for `A ⊆ B ⊆ F₂^k` the paper considers the induced subgraph on
the vertices `L` with `A ⊆ L ⊆ B`, notes that it is an isomorphic copy of `Gr_{k-a-b, ℓ-a}`, and
calls `a + b` the *co-order*.

The isomorphism is the classical one: the interval `[A, B]` in the subspace lattice
of `F₂^k` is order-isomorphic to the whole subspace lattice of `B ⧸ A`, an ambient
space of dimension `k - a - b` (`intervalOrderIso`). It restricts to a graph isomorphism
(`grIntervalEquiv`, `grIntervalEquiv_adjacent_iff`). Writing `ell = a + t` keeps the dimensions
free of truncated subtraction.
-/

noncomputable section

namespace Grassmann

open Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

/-- The co-order of `Gr_{k,ℓ}[A,B]` inside `Gr_{k,ℓ}`: `dim A + codim B`. -/
def grCoorder (A B : Submodule F2 V) : ℕ :=
  Module.finrank F2 A + submoduleCodim B

/-- The ambient space of the interval subgraph: `B ⧸ A`. -/
abbrev intervalAmbient (A B : Submodule F2 V) : Type u :=
  B ⧸ (A.comap B.subtype)

instance instFiniteIntervalAmbient [Finite V] (A B : Submodule F2 V) :
    Finite (intervalAmbient A B) :=
  Quotient.finite _

/-! ## Two dimension counts

Both directions of the Definition 1.6 isomorphism shift dimensions by `a = dim A`.
The shift is rank–nullity for the quotient map `B → B ⧸ A`, restricted to the
preimage of a subspace of the quotient.
-/

section Finrank

variable {W : Type*} [AddCommGroup W] [Module F2 W] [Finite W]

/-- **Rank–nullity for the correspondence theorem.**  Pulling a subspace of `W ⧸ p`
back along `mkQ` adds exactly `finrank p`. -/
theorem finrank_comap_mkQ (p : Submodule F2 W) (q : Submodule F2 (W ⧸ p)) :
    Module.finrank F2 (Submodule.comap p.mkQ q) =
      Module.finrank F2 q + Module.finrank F2 p := by
  have hle : p ≤ Submodule.comap p.mkQ q := Submodule.le_comap_mkQ p q
  have hrange : LinearMap.range (p.mkQ.domRestrict (Submodule.comap p.mkQ q)) = q := by
    rw [LinearMap.range_domRestrict, Submodule.map_comap_eq_self]
    rw [Submodule.range_mkQ]
    exact le_top
  have hker : LinearMap.ker (p.mkQ.domRestrict (Submodule.comap p.mkQ q)) =
      Submodule.comap (Submodule.comap p.mkQ q).subtype p := by
    rw [LinearMap.domRestrict, LinearMap.ker_comp, Submodule.ker_mkQ]
  have hkerrank : Module.finrank F2
      (LinearMap.ker (p.mkQ.domRestrict (Submodule.comap p.mkQ q))) = Module.finrank F2 p := by
    rw [hker]
    exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle)
  have h := LinearMap.finrank_range_add_finrank_ker
    (p.mkQ.domRestrict (Submodule.comap p.mkQ q))
  rw [hrange, hkerrank] at h
  exact h.symm

/-- Any dimension below the ambient one is realized by a subspace.  This is what makes
the Definition 1.6 slice nonempty in the expected range. -/
theorem exists_submodule_finrank_eq {d : ℕ} (hd : d ≤ Module.finrank F2 W) :
    ∃ p : Submodule F2 W, Module.finrank F2 p = d := by
  classical
  have _ : Module.Finite F2 W := Module.Finite.of_finite
  set b := Module.finBasis F2 W with hb
  have hli : LinearIndependent F2 fun i : Fin d => b (Fin.castLE hd i) :=
    b.linearIndependent.comp _ (Fin.castLE_injective hd)
  refine ⟨Submodule.span F2 (Set.range fun i : Fin d => b (Fin.castLE hd i)), ?_⟩
  rw [finrank_span_eq_card hli, Fintype.card_fin]

end Finrank

/-- The interval ambient has dimension `k - (a + b)`, stated without subtraction. -/
theorem finrank_intervalAmbient [Finite V] {A B : Submodule F2 V} (hAB : A ≤ B) :
    Module.finrank F2 (intervalAmbient A B) + grCoorder A B = Module.finrank F2 V := by
  have hA : Module.finrank F2 (A.comap B.subtype) = Module.finrank F2 A :=
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hAB)
  have hquot := Submodule.finrank_quotient_add_finrank (A.comap B.subtype)
  have hB : Module.finrank F2 B ≤ Module.finrank F2 V := Submodule.finrank_le B
  have hiq : Module.finrank F2 (intervalAmbient A B) =
      Module.finrank F2 (B ⧸ (A.comap B.subtype)) := rfl
  rw [hA] at hquot
  simp only [grCoorder, submoduleCodim]
  omega

/-! ## The Definition 1.6 order isomorphism

`Submodule.comapMkQRelIso` identifies the subspaces of `B ⧸ A` with the subspaces of
`B` above `A`; `Submodule.map B.subtype` identifies those with the subspaces of `V`
between `A` and `B`.  Working with order isomorphisms rather than bare equivalences
is what makes adjacency preservation a one-line dimension count: order isomorphisms
commute with `⊓`.
-/

/-- Subspaces of `B` above `A` are the same as subspaces of `V` between `A` and `B`. -/
def mapSubtypeIntervalOrderIso {A B : Submodule F2 V} (hAB : A ≤ B) :
    (Set.Ici (A.comap B.subtype)) ≃o { p : Submodule F2 V // A ≤ p ∧ p ≤ B } where
  toFun q :=
    ⟨Submodule.map B.subtype q.1, (le_map_subtype_iff hAB q.1).2 (Set.mem_Ici.1 q.2),
      Submodule.map_subtype_le B q.1⟩
  invFun p := ⟨Submodule.comap B.subtype p.1, Set.mem_Ici.2 (Submodule.comap_mono p.2.1)⟩
  left_inv q :=
    Subtype.ext (Submodule.comap_map_eq_of_injective (Submodule.injective_subtype B) q.1)
  right_inv p :=
    Subtype.ext (by
      show Submodule.map B.subtype (Submodule.comap B.subtype (p.1 : Submodule F2 V)) = p.1
      rw [Submodule.map_comap_subtype, inf_of_le_right p.2.2])
  map_rel_iff' {q₁ q₂} :=
    Submodule.map_le_map_iff_of_injective (Submodule.injective_subtype B) q₁.1 q₂.1

/-- **TR18-006 Definition 1.6, lattice form.**  The interval `[A, B]` of the subspace
lattice of `F₂^k` is order-isomorphic to the whole subspace lattice of `B ⧸ A`. -/
def intervalOrderIso {A B : Submodule F2 V} (hAB : A ≤ B) :
    Submodule F2 (intervalAmbient A B) ≃o { p : Submodule F2 V // A ≤ p ∧ p ≤ B } :=
  (Submodule.comapMkQRelIso (A.comap B.subtype)).trans (mapSubtypeIntervalOrderIso hAB)

@[simp] theorem intervalOrderIso_apply_coe {A B : Submodule F2 V} (hAB : A ≤ B)
    (q : Submodule F2 (intervalAmbient A B)) :
    ((intervalOrderIso hAB q : { p : Submodule F2 V // A ≤ p ∧ p ≤ B }) : Submodule F2 V) =
      Submodule.map B.subtype (Submodule.comap (A.comap B.subtype).mkQ q) :=
  rfl

/-- The Definition 1.6 isomorphism shifts every dimension by `a = dim A`. -/
theorem finrank_intervalOrderIso [Finite V] {A B : Submodule F2 V} (hAB : A ≤ B)
    (q : Submodule F2 (intervalAmbient A B)) :
    Module.finrank F2
        ((intervalOrderIso hAB q : { p : Submodule F2 V // A ≤ p ∧ p ≤ B }) :
          Submodule F2 V) =
      Module.finrank F2 q + Module.finrank F2 A := by
  rw [intervalOrderIso_apply_coe, Submodule.finrank_map_subtype_eq, finrank_comap_mkQ]
  congr 1
  exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hAB)

/-- The Definition 1.6 isomorphism commutes with intersections, as every order isomorphism
between lattices does. -/
theorem intervalOrderIso_inf {A B : Submodule F2 V} (hAB : A ≤ B)
    (q₁ q₂ : Submodule F2 (intervalAmbient A B)) :
    ((intervalOrderIso hAB (q₁ ⊓ q₂) : { p : Submodule F2 V // A ≤ p ∧ p ≤ B }) :
        Submodule F2 V) =
      ((intervalOrderIso hAB q₁ : { p : Submodule F2 V // A ≤ p ∧ p ≤ B }) :
          Submodule F2 V) ⊓
        ((intervalOrderIso hAB q₂ : { p : Submodule F2 V // A ≤ p ∧ p ≤ B }) :
          Submodule F2 V) := by
  rw [intervalOrderIso_apply_coe, intervalOrderIso_apply_coe, intervalOrderIso_apply_coe,
    Submodule.comap_inf, Submodule.map_inf _ (Submodule.injective_subtype B)]

/-- The dimension of an intersection, read on the two sides of the Definition 1.6
isomorphism: it shifts by `a = dim A`, exactly like every other dimension. -/
theorem finrank_inf_intervalOrderIso [Finite V] {A B : Submodule F2 V} (hAB : A ≤ B)
    (q q' : Submodule F2 (intervalAmbient A B)) :
    Module.finrank F2
        ((((intervalOrderIso hAB q : { p : Submodule F2 V // A ≤ p ∧ p ≤ B }) :
            Submodule F2 V) ⊓
          ((intervalOrderIso hAB q' : { p : Submodule F2 V // A ≤ p ∧ p ≤ B }) :
            Submodule F2 V) : Submodule F2 V)) =
      Module.finrank F2 ((q ⊓ q' : Submodule F2 (intervalAmbient A B))) +
        Module.finrank F2 A := by
  rw [← intervalOrderIso_inf hAB, finrank_intervalOrderIso hAB]

section Slice

variable [Finite V]

/-- The Grassmann slice is nonempty exactly in the expected dimension range. -/
theorem grSlice_nonempty_iff {A B : Submodule F2 V} (hAB : A ≤ B) :
    (grSlice ell A B).Nonempty ↔
      Module.finrank F2 A ≤ ell ∧ ell ≤ Module.finrank F2 B := by
  classical
  constructor
  · rintro ⟨L, hL⟩
    obtain ⟨hA, hB⟩ := mem_grSlice.1 hL
    have h1 : Module.finrank F2 A ≤ Module.finrank F2 (L : Submodule F2 V) :=
      Submodule.finrank_mono hA
    have h2 : Module.finrank F2 (L : Submodule F2 V) ≤ Module.finrank F2 B :=
      Submodule.finrank_mono hB
    rw [L.2] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hAB' : Module.finrank F2 (A.comap B.subtype) = Module.finrank F2 A :=
      LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hAB)
    have hquot := Submodule.finrank_quotient_add_finrank (A.comap B.subtype)
    rw [hAB'] at hquot
    have hiq : Module.finrank F2 (intervalAmbient A B) =
        Module.finrank F2 (B ⧸ (A.comap B.subtype)) := rfl
    have hd : ell - Module.finrank F2 A ≤ Module.finrank F2 (intervalAmbient A B) := by
      omega
    obtain ⟨q, hq⟩ := exists_submodule_finrank_eq (W := intervalAmbient A B) hd
    refine ⟨⟨((intervalOrderIso hAB q :
        { p : Submodule F2 V // A ≤ p ∧ p ≤ B }) : Submodule F2 V), ?_⟩, ?_⟩
    · rw [finrank_intervalOrderIso hAB q, hq]
      omega
    · exact mem_grSlice.2 (intervalOrderIso hAB q).2

/-- An empty slice makes the local density `0 / 0 = 0`. -/
theorem grLocalDensity_eq_zero_of_slice_empty (S : Finset (GrVertex ell V))
    {A B : Submodule F2 V} (h : grSlice ell A B = ∅) : grLocalDensity S A B = 0 := by
  classical
  rw [grLocalDensity, h]
  simp

/-- **TR18-006 Definition 1.6.**  The interval `Gr_{k,ℓ}[A,B]` is a copy of the Grassmann
graph `Gr_{k-a-b, ℓ-a}` on the ambient space `B ⧸ A`. -/
def grIntervalEquiv {A B : Submodule F2 V} (hAB : A ≤ B) {a t : ℕ}
    (ha : Module.finrank F2 A = a) (hell : ell = a + t) :
    { L : GrVertex ell V //
        A ≤ (L : Submodule F2 V) ∧ (L : Submodule F2 V) ≤ B } ≃
      GrVertex t (intervalAmbient A B) where
  toFun L :=
    ⟨(intervalOrderIso hAB).symm ⟨(L.1 : Submodule F2 V), L.2⟩, by
      have h := finrank_intervalOrderIso hAB
        ((intervalOrderIso hAB).symm ⟨(L.1 : Submodule F2 V), L.2⟩)
      rw [OrderIso.apply_symm_apply] at h
      simp only at h
      rw [L.1.2, ha] at h
      omega⟩
  invFun q :=
    ⟨⟨((intervalOrderIso hAB q : { p : Submodule F2 V // A ≤ p ∧ p ≤ B }) : Submodule F2 V), by
        rw [finrank_intervalOrderIso hAB q, q.2, ha, hell]
        omega⟩,
      (intervalOrderIso hAB q).2⟩
  left_inv L := by
    apply Subtype.ext
    apply Subtype.ext
    show ((intervalOrderIso hAB ((intervalOrderIso hAB).symm
      ⟨(L.1 : Submodule F2 V), L.2⟩) : { p : Submodule F2 V // A ≤ p ∧ p ≤ B }) :
        Submodule F2 V) = _
    rw [OrderIso.apply_symm_apply]
  right_inv q := by
    apply Subtype.ext
    have hq : (⟨((intervalOrderIso hAB q : { p : Submodule F2 V // A ≤ p ∧ p ≤ B }) :
        Submodule F2 V), (intervalOrderIso hAB q).2⟩ :
          { p : Submodule F2 V // A ≤ p ∧ p ≤ B }) = intervalOrderIso hAB q := rfl
    show (intervalOrderIso hAB).symm _ = q
    rw [hq, OrderIso.symm_apply_apply]

@[simp] theorem grIntervalEquiv_coe {A B : Submodule F2 V} (hAB : A ≤ B) {a t : ℕ}
    (ha : Module.finrank F2 A = a) (hell : ell = a + t)
    (L : { L : GrVertex ell V //
        A ≤ (L : Submodule F2 V) ∧ (L : Submodule F2 V) ≤ B }) :
    ((grIntervalEquiv hAB ha hell L : GrVertex t (intervalAmbient A B)) :
        Submodule F2 (intervalAmbient A B)) =
      (intervalOrderIso hAB).symm ⟨(L.1 : Submodule F2 V), L.2⟩ :=
  rfl

/-- **The Definition 1.6 isomorphism is a graph isomorphism.**

The hypothesis `0 < t` is needed: at `t = 0` the source graph has the single
vertex `A` and no edges when `ell = a > 0`; when `ell = a = 0`, it has a self-loop.
By comparison, `Gr_{·,0}` always has the single vertex `⊥` with a self-loop
under the convention `dim (L ⊓ L') = ell - 1` read with truncated subtraction.  The
paper's regime is `1 ≪ ℓ - a`, so `0 < t` is the intended reading. -/
theorem grIntervalEquiv_adjacent_iff {A B : Submodule F2 V} (hAB : A ≤ B) {a t : ℕ}
    (ha : Module.finrank F2 A = a) (hell : ell = a + t) (ht : 0 < t)
    (L L' : { L : GrVertex ell V //
        A ≤ (L : Submodule F2 V) ∧ (L : Submodule F2 V) ≤ B }) :
    GrVertex.Adjacent (grIntervalEquiv hAB ha hell L) (grIntervalEquiv hAB ha hell L') ↔
      GrVertex.Adjacent L.1 L'.1 := by
  have h := finrank_inf_intervalOrderIso hAB
    ((intervalOrderIso hAB).symm ⟨(L.1 : Submodule F2 V), L.2⟩)
    ((intervalOrderIso hAB).symm ⟨(L'.1 : Submodule F2 V), L'.2⟩)
  rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply, ha] at h
  simp only at h
  unfold GrVertex.Adjacent
  rw [grIntervalEquiv_coe, grIntervalEquiv_coe]
  omega

/-- The interval subgraph has the vertex count of the smaller Grassmann graph. -/
theorem card_grSlice_eq_card_grVertex {A B : Submodule F2 V} (hAB : A ≤ B) {a t : ℕ}
    (ha : Module.finrank F2 A = a) (hell : ell = a + t) :
    (grSlice ell A B).card = Fintype.card (GrVertex t (intervalAmbient A B)) := by
  classical
  rw [← Fintype.card_coe]
  exact Fintype.card_congr
    ((Equiv.subtypeEquivRight fun _ => mem_grSlice).trans (grIntervalEquiv hAB ha hell))

end Slice

end Grassmann
