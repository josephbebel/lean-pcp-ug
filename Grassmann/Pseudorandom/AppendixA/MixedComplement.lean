import Grassmann.Pseudorandom.AppendixA.PartialGraph
import Grassmann.Subspace.ThreeRowNormalForm

/-!
# Pure and mixed parts of a product submodule

Appendix A.1 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), splits a subspace `C ≤ A × B` into pure coordinate
pieces (vectors `(a, 0)` and `(0, b)` in `C`) and a remaining mixed piece.  The mixed piece is
parametrized as a graph over one of its projections, using `productFstRangeGraphLift` and
`productSndRangeReverseGraphLift` from `Grassmann.Pseudorandom.AppendixA.PartialGraph`.

This file proves the subspace split: the pure left/right coordinate parts
inside `C` have a complement `M` in `C`, and `M` has trivial
intersection with both coordinate axes. It then builds the resulting A.1 bases of `C`: bases of
the pure coordinate parts followed by the graph lift of a basis of a projection of `M`
(`productA1FstBasis`, `productA1SndBasis`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v w x y

variable {K : Type u} {A : Type v} {B : Type w} {ι : Type x} {κ : Type y}
variable [DivisionRing K] [AddCommGroup A] [AddCommGroup B]
variable [Module K A] [Module K B]

/-- The pure left part `C ⊓ (A × 0)` of a product submodule `C`. -/
def productPureLeft (C : Submodule K (A × B)) : Submodule K (A × B) :=
  C ⊓ LinearMap.range (LinearMap.inl K A B)

/-- The pure right part `C ⊓ (0 × B)` of a product submodule `C`. -/
def productPureRight (C : Submodule K (A × B)) : Submodule K (A × B) :=
  C ⊓ LinearMap.range (LinearMap.inr K A B)

/-- The sum of the pure coordinate parts of a product submodule. -/
def productPurePart (C : Submodule K (A × B)) : Submodule K (A × B) :=
  productPureLeft C ⊔ productPureRight C

/-- The subspace `{a | (a, 0) ∈ C}` of `A`, whose image under `a ↦ (a, 0)` is the pure left part. -/
def productPureLeftCoord (C : Submodule K (A × B)) : Submodule K A where
  carrier := {a | (a, 0) ∈ C}
  zero_mem' := C.zero_mem
  add_mem' ha hb := by
    simpa using C.add_mem ha hb
  smul_mem' c a ha := by
    simpa using C.smul_mem c ha

/-- The subspace `{b | (0, b) ∈ C}` of `B`, whose image under `b ↦ (0, b)` is the pure right part. -/
def productPureRightCoord (C : Submodule K (A × B)) : Submodule K B where
  carrier := {b | (0, b) ∈ C}
  zero_mem' := C.zero_mem
  add_mem' ha hb := by
    simpa using C.add_mem ha hb
  smul_mem' c b hb := by
    simpa using C.smul_mem c hb

/-- Embedding the left pure-coordinate subspace recovers the pure left part. -/
theorem map_productPureLeftCoord_inl (C : Submodule K (A × B)) :
    (productPureLeftCoord C).map (LinearMap.inl K A B) = productPureLeft C := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ha, ⟨a, rfl⟩⟩
  · rintro ⟨hxC, hxInl⟩
    rcases hxInl with ⟨a, rfl⟩
    exact ⟨a, hxC, rfl⟩

/-- Embedding the right pure-coordinate subspace recovers the pure right part. -/
theorem map_productPureRightCoord_inr (C : Submodule K (A × B)) :
    (productPureRightCoord C).map (LinearMap.inr K A B) = productPureRight C := by
  ext x
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨hb, ⟨b, rfl⟩⟩
  · rintro ⟨hxC, hxInr⟩
    rcases hxInr with ⟨b, rfl⟩
    exact ⟨b, hxC, rfl⟩

/-- The pure-coordinate family of the Appendix A.1 split: vectors `(u i, 0)` and `(0, v k)` for
bases `u`, `v` of `productPureLeftCoord C` and `productPureRightCoord C`. -/
def productPureCoordFamily (C : Submodule K (A × B))
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C)) : ι ⊕ κ → A × B :=
  Sum.elim (fun i => LinearMap.inl K A B ((u i : productPureLeftCoord C) : A))
    (fun k => LinearMap.inr K A B ((v k : productPureRightCoord C) : B))

/-- Every pure-coordinate family vector lies in the pure part. -/
theorem productPureCoordFamily_mem (C : Submodule K (A × B))
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C)) (s : ι ⊕ κ) :
    productPureCoordFamily C u v s ∈ productPurePart C := by
  cases s with
  | inl i =>
      exact (show productPureLeft C ≤ productPurePart C from le_sup_left) ⟨(u i).2,
        ⟨((u i : productPureLeftCoord C) : A), rfl⟩⟩
  | inr k =>
      exact (show productPureRight C ≤ productPurePart C from le_sup_right) ⟨(v k).2,
        ⟨((v k : productPureRightCoord C) : B), rfl⟩⟩

/-- The pure coordinate part is contained in the original product submodule. -/
theorem productPurePart_le (C : Submodule K (A × B)) :
    productPurePart C ≤ C :=
  sup_le inf_le_left inf_le_left

/-- The two coordinate axes in a product are disjoint. -/
theorem disjoint_range_inl_inr :
    Disjoint (LinearMap.range (LinearMap.inl K A B))
      (LinearMap.range (LinearMap.inr K A B)) := by
  rw [Submodule.disjoint_def]
  intro x hxInl hxInr
  rcases hxInl with ⟨a, rfl⟩
  rcases hxInr with ⟨b, hb⟩
  have ha0 : a = 0 := (congrArg Prod.fst hb).symm
  rw [ha0]
  rfl

/-- The pure left and pure right parts of a product submodule are disjoint. -/
theorem disjoint_productPureLeft_productPureRight (C : Submodule K (A × B)) :
    Disjoint (productPureLeft C) (productPureRight C) :=
  Disjoint.mono inf_le_right inf_le_right disjoint_range_inl_inr

/-- A basis of the left pure-coordinate subspace spans the pure left part. -/
theorem span_inl_productPureLeftCoord_basis (C : Submodule K (A × B))
    (u : Basis ι K (productPureLeftCoord C)) :
    Submodule.span K
        (Set.range (fun i => LinearMap.inl K A B ((u i : productPureLeftCoord C) : A))) =
      productPureLeft C := by
  let f : productPureLeftCoord C →ₗ[K] A × B :=
    (LinearMap.inl K A B).comp (productPureLeftCoord C).subtype
  calc
    Submodule.span K
        (Set.range (fun i => LinearMap.inl K A B ((u i : productPureLeftCoord C) : A))) =
        (Submodule.span K (Set.range (fun i => u i))).map f := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨i, rfl⟩
            exact ⟨u i, ⟨i, rfl⟩, rfl⟩
          · rintro ⟨a, ⟨i, rfl⟩, rfl⟩
            exact ⟨i, rfl⟩
    _ = (⊤ : Submodule K (productPureLeftCoord C)).map f := by
          rw [u.span_eq]
    _ = (productPureLeftCoord C).map (LinearMap.inl K A B) := by
          ext x
          constructor
          · rintro ⟨a, _ha, rfl⟩
            exact ⟨(a : A), a.2, rfl⟩
          · rintro ⟨a, ha, rfl⟩
            exact ⟨⟨a, ha⟩, trivial, rfl⟩
    _ = productPureLeft C := map_productPureLeftCoord_inl C

/-- A basis of the right pure-coordinate subspace spans the pure right part. -/
theorem span_inr_productPureRightCoord_basis (C : Submodule K (A × B))
    (v : Basis κ K (productPureRightCoord C)) :
    Submodule.span K
        (Set.range (fun k => LinearMap.inr K A B ((v k : productPureRightCoord C) : B))) =
      productPureRight C := by
  let f : productPureRightCoord C →ₗ[K] A × B :=
    (LinearMap.inr K A B).comp (productPureRightCoord C).subtype
  calc
    Submodule.span K
        (Set.range (fun k => LinearMap.inr K A B ((v k : productPureRightCoord C) : B))) =
        (Submodule.span K (Set.range (fun k => v k))).map f := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨k, rfl⟩
            exact ⟨v k, ⟨k, rfl⟩, rfl⟩
          · rintro ⟨b, ⟨k, rfl⟩, rfl⟩
            exact ⟨k, rfl⟩
    _ = (⊤ : Submodule K (productPureRightCoord C)).map f := by
          rw [v.span_eq]
    _ = (productPureRightCoord C).map (LinearMap.inr K A B) := by
          ext x
          constructor
          · rintro ⟨b, _hb, rfl⟩
            exact ⟨(b : B), b.2, rfl⟩
          · rintro ⟨b, hb, rfl⟩
            exact ⟨⟨b, hb⟩, trivial, rfl⟩
    _ = productPureRight C := map_productPureRightCoord_inr C

/-- The two pure-coordinate bases span the whole pure part. -/
theorem span_productPureCoordFamily (C : Submodule K (A × B))
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C)) :
    Submodule.span K (Set.range (productPureCoordFamily C u v)) = productPurePart C := by
  rw [productPureCoordFamily, Set.Sum.elim_range, Submodule.span_union,
    span_inl_productPureLeftCoord_basis C u, span_inr_productPureRightCoord_basis C v,
    productPurePart]

/-- A left pure-coordinate basis remains independent after embedding in the product. -/
theorem linearIndependent_inl_productPureLeftCoord_basis (C : Submodule K (A × B))
    (u : Basis ι K (productPureLeftCoord C)) :
    LinearIndependent K
      (fun i => LinearMap.inl K A B ((u i : productPureLeftCoord C) : A)) := by
  have hcoord : LinearIndependent K (fun i => ((u i : productPureLeftCoord C) : A)) := by
    simpa [Function.comp_def] using
      LinearIndependent.map (R := K) (v := fun i => u i) u.linearIndependent
        (f := (productPureLeftCoord C).subtype) (by
          rw [Submodule.ker_subtype]
          exact disjoint_bot_right)
  have hker : LinearMap.ker (LinearMap.inl K A B) = ⊥ := by
    ext a
    constructor
    · intro ha
      exact congrArg Prod.fst ha
    · intro ha
      rw [Submodule.mem_bot] at ha
      rw [ha]
      simp
  simpa [Function.comp_def] using
    LinearIndependent.map (R := K) (v := fun i => ((u i : productPureLeftCoord C) : A))
      hcoord (f := LinearMap.inl K A B) (by
        rw [hker]
        exact disjoint_bot_right)

/-- The combined pure-coordinate family is linearly independent. -/
theorem linearIndependent_productPureCoordFamily (C : Submodule K (A × B))
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C)) :
    LinearIndependent K (productPureCoordFamily C u v) := by
  have hrightCoord : LinearIndependent K (fun k => ((v k : productPureRightCoord C) : B)) := by
    simpa [Function.comp_def] using
      LinearIndependent.map (R := K) (v := fun k => v k) v.linearIndependent
        (f := (productPureRightCoord C).subtype) (by
          rw [Submodule.ker_subtype]
          exact disjoint_bot_right)
  refine LinearIndependent.sum_type (linearIndependent_inl_productPureLeftCoord_basis C u)
    (linearIndependent_inr (A := A) hrightCoord) ?_
  rw [span_inl_productPureLeftCoord_basis C u, span_inr_productPureRightCoord_basis C v]
  exact disjoint_productPureLeft_productPureRight C

/--
If a subtype-valued family spans the ambient submodule after coercion, then it
spans the whole subtype module.
-/
theorem span_submodule_family_eq_top_of_span_coe_eq {S : Submodule K (A × B)}
    {α : Type*} {f : α → S}
    (hspan : Submodule.span K (Set.range fun i => ((f i : S) : A × B)) = S) :
    Submodule.span K (Set.range f) = ⊤ := by
  let spanF : Submodule K S := Submodule.span K (Set.range f)
  have hmap :
      spanF.map S.subtype =
        Submodule.span K (Set.range fun i => ((f i : S) : A × B)) := by
    calc
      spanF.map S.subtype =
          Submodule.span K (Set.range fun i => S.subtype (f i)) := by
            rw [Submodule.map_span]
            congr 1
            ext x
            constructor
            · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
              exact ⟨i, rfl⟩
            · rintro ⟨i, rfl⟩
              exact ⟨f i, ⟨i, rfl⟩, rfl⟩
      _ = Submodule.span K (Set.range fun i => ((f i : S) : A × B)) := rfl
  apply le_antisymm le_top
  intro x _hx
  have hxamb :
      (x : A × B) ∈ Submodule.span K (Set.range fun i => ((f i : S) : A × B)) := by
    rw [hspan]
    exact x.2
  have hxmap : (x : A × B) ∈ spanF.map S.subtype := by
    rw [hmap]
    exact hxamb
  rcases hxmap with ⟨y, hy, hxy⟩
  have hyx : y = x := by
    apply Subtype.ext
    exact hxy
  rw [← hyx]
  exact hy

/--
The Appendix A.1 family of `C` with the mixed block `M` parametrized as a graph over its first
projection: the pure-coordinate family followed by the graph lifts of a basis `m` of
`productFstRange M`.
-/
def productA1FstFamily (C M : Submodule K (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr K A B)))
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C))
    (m : Basis τ K (productFstRange M)) : (ι ⊕ κ) ⊕ τ → A × B :=
  Sum.elim (productPureCoordFamily C u v)
    (fun t => productFstRangeGraphLift M hMInr (m t))

/--
If `M ≤ C`, every vector of `productA1FstFamily` lies in `C`.
-/
theorem productA1FstFamily_mem_of_le {C M : Submodule K (A × B)}
    (hM : M ≤ C)
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr K A B)))
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C))
    (m : Basis τ K (productFstRange M)) (s : (ι ⊕ κ) ⊕ τ) :
    productA1FstFamily C M hMInr u v m s ∈ C := by
  cases s with
  | inl p =>
      exact productPurePart_le C (productPureCoordFamily_mem C u v p)
  | inr t =>
      apply hM
      have hLiftRange :
          productFstRangeGraphLift M hMInr (m t) ∈
            LinearMap.range (productFstRangeGraphLift M hMInr) :=
        ⟨m t, rfl⟩
      change productFstRangeGraphLift M hMInr (m t) ∈ M
      simpa [range_productFstRangeGraphLift M hMInr] using hLiftRange

/-- A basis of the first projection of a graph-parametrized mixed block spans that block. -/
theorem span_productFstRangeGraphLift_basis (M : Submodule K (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr K A B)))
    (m : Basis τ K (productFstRange M)) :
    Submodule.span K (Set.range (fun t => productFstRangeGraphLift M hMInr (m t))) = M := by
  calc
    Submodule.span K (Set.range (fun t => productFstRangeGraphLift M hMInr (m t))) =
        (Submodule.span K (Set.range (fun t => m t))).map
          (productFstRangeGraphLift M hMInr) := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨t, rfl⟩
            exact ⟨m t, ⟨t, rfl⟩, rfl⟩
          · rintro ⟨a, ⟨t, rfl⟩, rfl⟩
            exact ⟨t, rfl⟩
    _ = (⊤ : Submodule K (productFstRange M)).map
          (productFstRangeGraphLift M hMInr) := by
          rw [m.span_eq]
    _ = LinearMap.range (productFstRangeGraphLift M hMInr) := by
          rw [Submodule.map_top]
    _ = M := range_productFstRangeGraphLift M hMInr

/-- The first-projection A.1 family spans the original product submodule. -/
theorem span_productA1FstFamily {C M : Submodule K (A × B)}
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr K A B)))
    (hSup : productPurePart C ⊔ M = C)
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C))
    (m : Basis τ K (productFstRange M)) :
    Submodule.span K (Set.range (productA1FstFamily C M hMInr u v m)) = C := by
  rw [productA1FstFamily, Set.Sum.elim_range, Submodule.span_union,
    span_productPureCoordFamily C u v, span_productFstRangeGraphLift_basis M hMInr m,
    hSup]

/-- The first-projection A.1 family is linearly independent. -/
theorem linearIndependent_productA1FstFamily {C M : Submodule K (A × B)}
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr K A B)))
    (hPureDis : Disjoint (productPurePart C) M)
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C))
    (m : Basis τ K (productFstRange M)) :
    LinearIndependent K (productA1FstFamily C M hMInr u v m) := by
  refine LinearIndependent.sum_type (linearIndependent_productPureCoordFamily C u v)
    (linearIndependent_productFstRangeGraphLift M hMInr m.linearIndependent) ?_
  rw [span_productPureCoordFamily C u v, span_productFstRangeGraphLift_basis M hMInr m]
  exact hPureDis

/-- The first-projection A.1 product family as vectors of the submodule `C`. -/
def productA1FstSubmoduleFamily {C M : Submodule K (A × B)}
    (hM : M ≤ C)
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr K A B)))
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C))
    (m : Basis τ K (productFstRange M)) : (ι ⊕ κ) ⊕ τ → C :=
  fun s =>
    ⟨productA1FstFamily C M hMInr u v m s,
      productA1FstFamily_mem_of_le hM hMInr u v m s⟩

@[simp] theorem productA1FstSubmoduleFamily_apply {C M : Submodule K (A × B)}
    (hM : M ≤ C)
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr K A B)))
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C))
    (m : Basis τ K (productFstRange M)) (s : (ι ⊕ κ) ⊕ τ) :
    ((productA1FstSubmoduleFamily hM hMInr u v m s : C) : A × B) =
      productA1FstFamily C M hMInr u v m s :=
  rfl

/-- The subtype-valued first-projection A.1 product family is linearly independent. -/
theorem linearIndependent_productA1FstSubmoduleFamily {C M : Submodule K (A × B)}
    (hM : M ≤ C)
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr K A B)))
    (hPureDis : Disjoint (productPurePart C) M)
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C))
    (m : Basis τ K (productFstRange M)) :
    LinearIndependent K (productA1FstSubmoduleFamily hM hMInr u v m) := by
  have hambient :
      LinearIndependent K
        (fun s => ((productA1FstSubmoduleFamily hM hMInr u v m s : C) : A × B)) := by
    simpa using linearIndependent_productA1FstFamily hMInr hPureDis u v m
  exact LinearIndependent.of_comp C.subtype hambient

/-- The subtype-valued first-projection A.1 product family spans `C`. -/
theorem span_productA1FstSubmoduleFamily_eq_top {C M : Submodule K (A × B)}
    (hM : M ≤ C)
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr K A B)))
    (hSup : productPurePart C ⊔ M = C)
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C))
    (m : Basis τ K (productFstRange M)) :
    Submodule.span K (Set.range (productA1FstSubmoduleFamily hM hMInr u v m)) = ⊤ := by
  apply span_submodule_family_eq_top_of_span_coe_eq
  simpa using span_productA1FstFamily hMInr hSup u v m

/-- The first-projection A.1 product basis of `C`. -/
def productA1FstBasis {C M : Submodule K (A × B)}
    (hM : M ≤ C)
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr K A B)))
    (hPureDis : Disjoint (productPurePart C) M)
    (hSup : productPurePart C ⊔ M = C)
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C))
    (m : Basis τ K (productFstRange M)) :
    Basis ((ι ⊕ κ) ⊕ τ) K C :=
  Basis.mk (linearIndependent_productA1FstSubmoduleFamily hM hMInr hPureDis u v m)
    (by
      rw [span_productA1FstSubmoduleFamily_eq_top hM hMInr hSup u v m])

/--
The Appendix A.1 family of `C` with the mixed block `M` parametrized as a reverse graph over its
second projection: the pure-coordinate family followed by the reverse graph lifts of a basis `m` of
`productSndRange M`.
-/
def productA1SndFamily (C M : Submodule K (A × B))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl K A B)))
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C))
    (m : Basis τ K (productSndRange M)) : (ι ⊕ κ) ⊕ τ → A × B :=
  Sum.elim (productPureCoordFamily C u v)
    (fun t => productSndRangeReverseGraphLift M hMInl (m t))

/--
If `M ≤ C`, every vector of `productA1SndFamily` lies in `C`.
-/
theorem productA1SndFamily_mem_of_le {C M : Submodule K (A × B)}
    (hM : M ≤ C)
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl K A B)))
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C))
    (m : Basis τ K (productSndRange M)) (s : (ι ⊕ κ) ⊕ τ) :
    productA1SndFamily C M hMInl u v m s ∈ C := by
  cases s with
  | inl p =>
      exact productPurePart_le C (productPureCoordFamily_mem C u v p)
  | inr t =>
      apply hM
      have hLiftRange :
          productSndRangeReverseGraphLift M hMInl (m t) ∈
            LinearMap.range (productSndRangeReverseGraphLift M hMInl) :=
        ⟨m t, rfl⟩
      change productSndRangeReverseGraphLift M hMInl (m t) ∈ M
      simpa [range_productSndRangeReverseGraphLift M hMInl] using hLiftRange

/-- A basis of the second projection of a reverse-graph mixed block spans that block. -/
theorem span_productSndRangeReverseGraphLift_basis (M : Submodule K (A × B))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl K A B)))
    (m : Basis τ K (productSndRange M)) :
    Submodule.span K (Set.range (fun t => productSndRangeReverseGraphLift M hMInl (m t))) =
      M := by
  calc
    Submodule.span K (Set.range (fun t => productSndRangeReverseGraphLift M hMInl (m t))) =
        (Submodule.span K (Set.range (fun t => m t))).map
          (productSndRangeReverseGraphLift M hMInl) := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨t, rfl⟩
            exact ⟨m t, ⟨t, rfl⟩, rfl⟩
          · rintro ⟨b, ⟨t, rfl⟩, rfl⟩
            exact ⟨t, rfl⟩
    _ = (⊤ : Submodule K (productSndRange M)).map
          (productSndRangeReverseGraphLift M hMInl) := by
          rw [m.span_eq]
    _ = LinearMap.range (productSndRangeReverseGraphLift M hMInl) := by
          rw [Submodule.map_top]
    _ = M := range_productSndRangeReverseGraphLift M hMInl

/-- The second-projection A.1 family spans the original product submodule. -/
theorem span_productA1SndFamily {C M : Submodule K (A × B)}
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl K A B)))
    (hSup : productPurePart C ⊔ M = C)
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C))
    (m : Basis τ K (productSndRange M)) :
    Submodule.span K (Set.range (productA1SndFamily C M hMInl u v m)) = C := by
  rw [productA1SndFamily, Set.Sum.elim_range, Submodule.span_union,
    span_productPureCoordFamily C u v, span_productSndRangeReverseGraphLift_basis M hMInl m,
    hSup]

/-- The second-projection A.1 family is linearly independent. -/
theorem linearIndependent_productA1SndFamily {C M : Submodule K (A × B)}
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl K A B)))
    (hPureDis : Disjoint (productPurePart C) M)
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C))
    (m : Basis τ K (productSndRange M)) :
    LinearIndependent K (productA1SndFamily C M hMInl u v m) := by
  refine LinearIndependent.sum_type (linearIndependent_productPureCoordFamily C u v)
    (linearIndependent_productSndRangeReverseGraphLift M hMInl m.linearIndependent) ?_
  rw [span_productPureCoordFamily C u v, span_productSndRangeReverseGraphLift_basis M hMInl m]
  exact hPureDis

/-- The second-projection A.1 product family as vectors of the submodule `C`. -/
def productA1SndSubmoduleFamily {C M : Submodule K (A × B)}
    (hM : M ≤ C)
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl K A B)))
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C))
    (m : Basis τ K (productSndRange M)) : (ι ⊕ κ) ⊕ τ → C :=
  fun s =>
    ⟨productA1SndFamily C M hMInl u v m s,
      productA1SndFamily_mem_of_le hM hMInl u v m s⟩

@[simp] theorem productA1SndSubmoduleFamily_apply {C M : Submodule K (A × B)}
    (hM : M ≤ C)
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl K A B)))
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C))
    (m : Basis τ K (productSndRange M)) (s : (ι ⊕ κ) ⊕ τ) :
    ((productA1SndSubmoduleFamily hM hMInl u v m s : C) : A × B) =
      productA1SndFamily C M hMInl u v m s :=
  rfl

/-- The subtype-valued second-projection A.1 product family is linearly independent. -/
theorem linearIndependent_productA1SndSubmoduleFamily {C M : Submodule K (A × B)}
    (hM : M ≤ C)
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl K A B)))
    (hPureDis : Disjoint (productPurePart C) M)
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C))
    (m : Basis τ K (productSndRange M)) :
    LinearIndependent K (productA1SndSubmoduleFamily hM hMInl u v m) := by
  have hambient :
      LinearIndependent K
        (fun s => ((productA1SndSubmoduleFamily hM hMInl u v m s : C) : A × B)) := by
    simpa using linearIndependent_productA1SndFamily hMInl hPureDis u v m
  exact LinearIndependent.of_comp C.subtype hambient

/-- The subtype-valued second-projection A.1 product family spans `C`. -/
theorem span_productA1SndSubmoduleFamily_eq_top {C M : Submodule K (A × B)}
    (hM : M ≤ C)
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl K A B)))
    (hSup : productPurePart C ⊔ M = C)
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C))
    (m : Basis τ K (productSndRange M)) :
    Submodule.span K (Set.range (productA1SndSubmoduleFamily hM hMInl u v m)) = ⊤ := by
  apply span_submodule_family_eq_top_of_span_coe_eq
  simpa using span_productA1SndFamily hMInl hSup u v m

/-- The second-projection A.1 product basis of `C`. -/
def productA1SndBasis {C M : Submodule K (A × B)}
    (hM : M ≤ C)
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl K A B)))
    (hPureDis : Disjoint (productPurePart C) M)
    (hSup : productPurePart C ⊔ M = C)
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C))
    (m : Basis τ K (productSndRange M)) :
    Basis ((ι ⊕ κ) ⊕ τ) K C :=
  Basis.mk (linearIndependent_productA1SndSubmoduleFamily hM hMInl hPureDis u v m)
    (by
      rw [span_productA1SndSubmoduleFamily_eq_top hM hMInl hSup u v m])

/--
Every product submodule has an internal complement to its pure coordinate part.
This complement is the mixed block in the Appendix A.1 decomposition.
-/
theorem exists_productMixedComplement (C : Submodule K (A × B)) :
    ∃ M : Submodule K (A × B),
      M ≤ C ∧ Disjoint (productPurePart C) M ∧ productPurePart C ⊔ M = C := by
  have hPureC : productPurePart C ≤ C := productPurePart_le C
  rcases exists_inf_complement_inside (productPurePart C) C with ⟨M, hMle, hdis, hsup⟩
  refine ⟨M, hMle, ?_, ?_⟩
  · simpa [inf_of_le_left hPureC] using hdis
  · simpa [inf_of_le_left hPureC] using hsup

/-- A mixed complement has no pure left-coordinate part. -/
theorem productMixedComplement_disjoint_range_inl {C M : Submodule K (A × B)}
    (hM : M ≤ C) (hdis : Disjoint (productPurePart C) M) :
    Disjoint M (LinearMap.range (LinearMap.inl K A B)) := by
  rw [Submodule.disjoint_def] at hdis ⊢
  intro x hxM hxInl
  have hxPureLeft : x ∈ productPureLeft C := ⟨hM hxM, hxInl⟩
  have hxPure : x ∈ productPurePart C :=
    (show productPureLeft C ≤ productPurePart C from le_sup_left) hxPureLeft
  exact hdis x hxPure hxM

/-- A mixed complement has no pure right-coordinate part. -/
theorem productMixedComplement_disjoint_range_inr {C M : Submodule K (A × B)}
    (hM : M ≤ C) (hdis : Disjoint (productPurePart C) M) :
    Disjoint M (LinearMap.range (LinearMap.inr K A B)) := by
  rw [Submodule.disjoint_def] at hdis ⊢
  intro x hxM hxInr
  have hxPureRight : x ∈ productPureRight C := ⟨hM hxM, hxInr⟩
  have hxPure : x ∈ productPurePart C :=
    (show productPureRight C ≤ productPurePart C from le_sup_right) hxPureRight
  exact hdis x hxPure hxM

/--
Every product submodule `C` has a complement `M` to its pure part inside `C`, and `M` meets both
coordinate axes trivially.
-/
theorem exists_productMixedComplement_disjoint_axes (C : Submodule K (A × B)) :
    ∃ M : Submodule K (A × B),
      M ≤ C ∧ Disjoint (productPurePart C) M ∧ productPurePart C ⊔ M = C ∧
        Disjoint M (LinearMap.range (LinearMap.inl K A B)) ∧
          Disjoint M (LinearMap.range (LinearMap.inr K A B)) := by
  rcases exists_productMixedComplement C with ⟨M, hM, hdis, hsup⟩
  exact ⟨M, hM, hdis, hsup, productMixedComplement_disjoint_range_inl hM hdis,
    productMixedComplement_disjoint_range_inr hM hdis⟩

end Grassmann.Pseudorandom
