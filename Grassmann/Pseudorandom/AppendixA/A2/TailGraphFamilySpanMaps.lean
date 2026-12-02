import Grassmann.Pseudorandom.AppendixA.A2.ThreeWayAGraphLift

/-!
# Lemma A.2: tail-graph families and their span maps

Part of the proof of Lemma A.2 (Appendix A) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006), the basis `A₁ ∪ … ∪ A₇` of
`W ⊆ A ⊕ Y ⊕ Z` that §5.3 uses for `rowspan(M₄)`. For a subspace `C ≤ A × Y × Z` on which the
`A` projection is injective, the graph lifts `threeWayAGraphLift` of a basis of the `A`-image of
`C` form a basis of `C`. The tail-graph family `AppendixA2.tailGraphFamily` is the tail family
`(0, y₅, z₅), (0, y₆, 0), (0, 0, z₇)` (the blocks `A₅ = {y_j + z_k}`, `A₆ = {y_j}`,
`A₇ = {z_k}` of Lemma A.2) followed by these graph lifts; the file computes the spans of its
`A`, `Y` and `Z` coordinates and of its projections, and proves it linearly independent.
-/

noncomputable section

namespace Grassmann.Pseudorandom

universe u v w x y₁ y₂ y₃ y₄ y₅ y₆ y₇

variable {R : Type u} {A : Type v} {Y : Type w} {Z : Type x}
variable [Ring R] [AddCommGroup A] [AddCommGroup Y] [AddCommGroup Z]
variable [Module R A] [Module R Y] [Module R Z]

/--
Any independent family in the `A` image of a three-way submodule remains
independent after coercion to the ambient `A` coordinate space.
-/
theorem linearIndependent_threeWayAImage_coe
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x} {ι : Type y₁}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    {a : ι → threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C}
    (ha : LinearIndependent K a) :
    LinearIndependent K
      (fun i => ((a i :
        threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C) : A₀)) := by
  simpa [Function.comp_def] using
    LinearIndependent.map (R := K) (v := a) ha
      (f := (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C).subtype)
      (by
        rw [Submodule.ker_subtype]
        exact disjoint_bot_right)

/-- A basis of the `A` image is independent after coercion to the ambient `A` space. -/
theorem linearIndependent_threeWayAImage_basis_coe
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x} {ι : Type y₁}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (u : Module.Basis ι K
      (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)) :
    LinearIndependent K
      (fun i => ((u i :
        threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C) : A₀)) := by
  simpa [Function.comp_def] using
    LinearIndependent.map (R := K) (v := fun i => u i) u.linearIndependent
      (f := (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C).subtype)
      (by
        rw [Submodule.ker_subtype]
        exact disjoint_bot_right)

/-- Graph lifts of an `A`-image basis span the `A`-injective submodule. -/
theorem span_threeWayAGraphLift_basis
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x} {ι : Type y₁}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (u : Module.Basis ι K
      (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)) :
    Submodule.span K (Set.range (fun i => threeWayAGraphLift C hdis (u i))) = C := by
  calc
    Submodule.span K (Set.range (fun i => threeWayAGraphLift C hdis (u i))) =
        (Submodule.span K (Set.range (fun i => u i))).map (threeWayAGraphLift C hdis) := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨i, rfl⟩
            exact ⟨u i, ⟨i, rfl⟩, rfl⟩
          · rintro ⟨a, ⟨i, rfl⟩, rfl⟩
            exact ⟨i, rfl⟩
    _ = (⊤ :
          Submodule K
            (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)).map
        (threeWayAGraphLift C hdis) := by
          rw [u.span_eq]
    _ = LinearMap.range (threeWayAGraphLift C hdis) := by
          rw [Submodule.map_top]
    _ = C := range_threeWayAGraphLift C hdis

/-- If a family spans the `A`-image of `C`, its graph lifts span `C`. -/
theorem span_threeWayAGraphLift_of_span_top
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x} {ι : Type y₁}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (a : ι →
      threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)
    (hspan :
      Submodule.span K (Set.range a) =
        (⊤ : Submodule K
          (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C))) :
    Submodule.span K (Set.range (fun i => threeWayAGraphLift C hdis (a i))) = C := by
  calc
    Submodule.span K (Set.range (fun i => threeWayAGraphLift C hdis (a i))) =
        (Submodule.span K (Set.range a)).map (threeWayAGraphLift C hdis) := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨i, rfl⟩
            exact ⟨a i, ⟨i, rfl⟩, rfl⟩
          · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
            exact ⟨i, rfl⟩
    _ = (⊤ :
          Submodule K
            (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)).map
        (threeWayAGraphLift C hdis) := by
          rw [hspan]
    _ = LinearMap.range (threeWayAGraphLift C hdis) := by
          rw [Submodule.map_top]
    _ = C := range_threeWayAGraphLift C hdis

/--
The tail family `(0, y₅, z₅), (0, y₆, 0), (0, 0, z₇)` followed by the graph lifts of a basis
`a` of the `A`-image of `C`.

In the proof of Lemma A.2 the graph part is then refined into the blocks `A₁, …, A₄`.
-/
def AppendixA2.tailGraphFamily
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇} {ιA : Type y₁}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (y₅ : ι₅ → Y₀) (z₅ : ι₅ → Z₀) (y₆ : ι₆ → Y₀) (z₇ : ι₇ → Z₀)
    (a : Module.Basis ιA K
      (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)) :
    (((ι₅ ⊕ ι₆) ⊕ ι₇) ⊕ ιA) → ThreeWayProduct A₀ Y₀ Z₀ :=
  Sum.elim (AppendixA2.tailFamily (A := A₀) y₅ z₅ y₆ z₇)
    (fun i => threeWayAGraphLift C hdis (a i))

/-- The `A` coordinates of the tail-graph family: `0` on the tail blocks and `a i` on the graph
lifts. -/
def AppendixA2.tailGraphAFamily
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇} {ιA : Type y₁}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (a : Module.Basis ιA K
      (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)) :
    (((ι₅ ⊕ ι₆) ⊕ ι₇) ⊕ ιA) → A₀ :=
  Sum.elim (fun _ => 0) (fun i => (a i : A₀))

/-- The `Y` coordinates of the tail-graph family: `y₅`, `y₆`, `0` on the tail blocks and the
graph `Y` coordinate of `a i` on the graph lifts. -/
def AppendixA2.tailGraphYFamily
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇} {ιA : Type y₁}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (y₅ : ι₅ → Y₀) (y₆ : ι₆ → Y₀)
    (a : Module.Basis ιA K
      (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)) :
    (((ι₅ ⊕ ι₆) ⊕ ι₇) ⊕ ιA) → Y₀ :=
  Sum.elim
    (Sum.elim (Sum.elim y₅ y₆) (fun _ => 0))
    (fun i => threeWayAGraphYMap C hdis (a i))

/-- The `Z` coordinates of the tail-graph family: `z₅`, `0`, `z₇` on the tail blocks and the
graph `Z` coordinate of `a i` on the graph lifts. -/
def AppendixA2.tailGraphZFamily
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇} {ιA : Type y₁}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (z₅ : ι₅ → Z₀) (z₇ : ι₇ → Z₀)
    (a : Module.Basis ιA K
      (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)) :
    (((ι₅ ⊕ ι₆) ⊕ ι₇) ⊕ ιA) → Z₀ :=
  Sum.elim
    (Sum.elim (Sum.elim z₅ (fun _ => 0)) z₇)
    (fun i => threeWayAGraphZMap C hdis (a i))

/-- The `A` projection of the tail-plus-graph span is the span of its `A` coordinates. -/
theorem map_span_AppendixA2.tailGraphFamily_threeWayA
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇} {ιA : Type y₁}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (y₅ : ι₅ → Y₀) (z₅ : ι₅ → Z₀) (y₆ : ι₆ → Y₀) (z₇ : ι₇ → Z₀)
    (a : Module.Basis ιA K
      (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)) :
    (Submodule.span K
        (Set.range (AppendixA2.tailGraphFamily C hdis y₅ z₅ y₆ z₇ a))).map
        (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)) =
      Submodule.span K (Set.range
        (AppendixA2.tailGraphAFamily (ι₅ := ι₅) (ι₆ := ι₆) (ι₇ := ι₇) C a)) := by
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨v, ⟨s, rfl⟩, rfl⟩
    exact ⟨s, by
      cases s with
      | inl s =>
          cases s with
          | inl s =>
              cases s <;> rfl
          | inr i =>
              rfl
      | inr i =>
          exact (threeWayA_graphLift C hdis (a i)).symm⟩
  · rintro ⟨s, rfl⟩
    refine ⟨AppendixA2.tailGraphFamily C hdis y₅ z₅ y₆ z₇ a s, ⟨s, rfl⟩, ?_⟩
    cases s with
    | inl s =>
        cases s with
        | inl s =>
            cases s <;> rfl
        | inr i =>
            rfl
    | inr i =>
        exact threeWayA_graphLift C hdis (a i)

/-- The `Y` projection of the tail-plus-graph span is the span of its `Y` coordinates. -/
theorem map_span_AppendixA2.tailGraphFamily_threeWayY
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇} {ιA : Type y₁}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (y₅ : ι₅ → Y₀) (z₅ : ι₅ → Z₀) (y₆ : ι₆ → Y₀) (z₇ : ι₇ → Z₀)
    (a : Module.Basis ιA K
      (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)) :
    (Submodule.span K
        (Set.range (AppendixA2.tailGraphFamily C hdis y₅ z₅ y₆ z₇ a))).map
        (threeWayY (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)) =
      Submodule.span K (Set.range
        (AppendixA2.tailGraphYFamily (ι₇ := ι₇) C hdis y₅ y₆ a)) := by
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨v, ⟨s, rfl⟩, rfl⟩
    exact ⟨s, by
      cases s with
      | inl s =>
          cases s with
          | inl s =>
              cases s <;> rfl
          | inr i =>
              rfl
      | inr i =>
          rfl⟩
  · rintro ⟨s, rfl⟩
    refine ⟨AppendixA2.tailGraphFamily C hdis y₅ z₅ y₆ z₇ a s, ⟨s, rfl⟩, ?_⟩
    cases s with
    | inl s =>
        cases s with
        | inl s =>
            cases s <;> rfl
        | inr i =>
            rfl
    | inr i =>
        rfl

/-- The `Z` projection of the tail-plus-graph span is the span of its `Z` coordinates. -/
theorem map_span_AppendixA2.tailGraphFamily_threeWayZ
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇} {ιA : Type y₁}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (y₅ : ι₅ → Y₀) (z₅ : ι₅ → Z₀) (y₆ : ι₆ → Y₀) (z₇ : ι₇ → Z₀)
    (a : Module.Basis ιA K
      (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)) :
    (Submodule.span K
        (Set.range (AppendixA2.tailGraphFamily C hdis y₅ z₅ y₆ z₇ a))).map
        (threeWayZ (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)) =
      Submodule.span K (Set.range
        (AppendixA2.tailGraphZFamily (ι₆ := ι₆) C hdis z₅ z₇ a)) := by
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨v, ⟨s, rfl⟩, rfl⟩
    exact ⟨s, by
      cases s with
      | inl s =>
          cases s with
          | inl s =>
              cases s <;> rfl
          | inr i =>
              rfl
      | inr i =>
          rfl⟩
  · rintro ⟨s, rfl⟩
    refine ⟨AppendixA2.tailGraphFamily C hdis y₅ z₅ y₆ z₇ a s, ⟨s, rfl⟩, ?_⟩
    cases s with
    | inl s =>
        cases s with
        | inl s =>
            cases s <;> rfl
        | inr i =>
            rfl
    | inr i =>
        rfl

/-- The `A` coordinate span of the tail-plus-graph family is exactly the graph `A` image. -/
theorem span_AppendixA2.tailGraphAFamily_eq
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇} {ιA : Type y₁}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (a : Module.Basis ιA K
      (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)) :
    Submodule.span K (Set.range
        (AppendixA2.tailGraphAFamily (ι₅ := ι₅) (ι₆ := ι₆) (ι₇ := ι₇) C a)) =
      threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C := by
  let Aimg : Submodule K A₀ :=
    threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C
  have hcoe :
      Submodule.span K (Set.range fun i => ((a i : Aimg) : A₀)) = Aimg := by
    calc
      Submodule.span K (Set.range fun i => ((a i : Aimg) : A₀)) =
          (Submodule.span K (Set.range fun i => a i)).map Aimg.subtype := by
            rw [Submodule.map_span]
            congr 1
            ext x
            constructor
            · rintro ⟨i, rfl⟩
              exact ⟨a i, ⟨i, rfl⟩, rfl⟩
            · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
              exact ⟨i, rfl⟩
      _ = (⊤ : Submodule K Aimg).map Aimg.subtype := by
            rw [a.span_eq]
      _ = Aimg := by
            ext x
            constructor
            · rintro ⟨y, _hy, rfl⟩
              exact y.2
            · intro hx
              exact ⟨⟨x, hx⟩, trivial, rfl⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨s, rfl⟩
    cases s with
    | inl s =>
        cases s with
        | inl s =>
            cases s <;> simp [AppendixA2.tailGraphAFamily]
        | inr i =>
            simp [AppendixA2.tailGraphAFamily]
    | inr i =>
        change ((a i : Aimg) : A₀) ∈ Aimg
        rw [← hcoe]
        exact Submodule.subset_span ⟨i, rfl⟩
  · change Aimg ≤ Submodule.span K (Set.range
        (AppendixA2.tailGraphAFamily (ι₅ := ι₅) (ι₆ := ι₆) (ι₇ := ι₇) C a))
    rw [← hcoe]
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact Submodule.subset_span ⟨Sum.inr i, rfl⟩

/-- The `Y` coordinate span of the tail-plus-graph family splits into tail and graph parts. -/
theorem span_AppendixA2.tailGraphYFamily_eq
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇} {ιA : Type y₁}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (y₅ : ι₅ → Y₀) (y₆ : ι₆ → Y₀)
    (a : Module.Basis ιA K
      (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)) :
    Submodule.span K (Set.range
        (AppendixA2.tailGraphYFamily (ι₇ := ι₇) C hdis y₅ y₆ a)) =
      Submodule.span K (Set.range (Sum.elim y₅ y₆)) ⊔
        Submodule.span K (Set.range (fun i => threeWayAGraphYMap C hdis (a i))) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨s, rfl⟩
    cases s with
    | inl s =>
        cases s with
        | inl s =>
            cases s with
            | inl i =>
                exact (show Submodule.span K (Set.range (Sum.elim y₅ y₆)) ≤ _ from
                  le_sup_left) (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
            | inr i =>
                exact (show Submodule.span K (Set.range (Sum.elim y₅ y₆)) ≤ _ from
                  le_sup_left) (Submodule.subset_span ⟨Sum.inr i, rfl⟩)
        | inr i =>
            simp [AppendixA2.tailGraphYFamily]
    | inr i =>
        exact (show Submodule.span K
              (Set.range (fun i => threeWayAGraphYMap C hdis (a i))) ≤
            _ from
          le_sup_right) (Submodule.subset_span ⟨i, rfl⟩)
  · apply sup_le
    · rw [Submodule.span_le]
      rintro x ⟨s, rfl⟩
      exact Submodule.subset_span ⟨Sum.inl (Sum.inl s), by
        cases s <;> rfl⟩
    · rw [Submodule.span_le]
      rintro x ⟨i, rfl⟩
      exact Submodule.subset_span ⟨Sum.inr i, rfl⟩

/-- The `Z` coordinate span of the tail-plus-graph family splits into tail and graph parts. -/
theorem span_AppendixA2.tailGraphZFamily_eq
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇} {ιA : Type y₁}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (z₅ : ι₅ → Z₀) (z₇ : ι₇ → Z₀)
    (a : Module.Basis ιA K
      (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)) :
    Submodule.span K (Set.range
        (AppendixA2.tailGraphZFamily (ι₆ := ι₆) C hdis z₅ z₇ a)) =
      Submodule.span K (Set.range (Sum.elim z₅ z₇)) ⊔
        Submodule.span K (Set.range (fun i => threeWayAGraphZMap C hdis (a i))) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨s, rfl⟩
    cases s with
    | inl s =>
        cases s with
        | inl s =>
            cases s with
            | inl i =>
                exact (show Submodule.span K (Set.range (Sum.elim z₅ z₇)) ≤
                    _ from
                  le_sup_left) (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
            | inr i =>
                simp [AppendixA2.tailGraphZFamily]
        | inr i =>
            exact (show Submodule.span K (Set.range (Sum.elim z₅ z₇)) ≤
                _ from
              le_sup_left) (Submodule.subset_span ⟨Sum.inr i, rfl⟩)
    | inr i =>
        exact (show Submodule.span K
              (Set.range (fun i => threeWayAGraphZMap C hdis (a i))) ≤
            _ from
          le_sup_right) (Submodule.subset_span ⟨i, rfl⟩)
  · apply sup_le
    · rw [Submodule.span_le]
      rintro x ⟨s, rfl⟩
      cases s with
      | inl i =>
          exact Submodule.subset_span ⟨Sum.inl (Sum.inl (Sum.inl i)), rfl⟩
      | inr i =>
          exact Submodule.subset_span ⟨Sum.inl (Sum.inr i), rfl⟩
    · rw [Submodule.span_le]
      rintro x ⟨i, rfl⟩
      exact Submodule.subset_span ⟨Sum.inr i, rfl⟩

/-- If `(y₅, y₆)` and `z₇` are linearly independent, the tail-graph family is linearly
independent. -/
theorem AppendixA2.tailGraphFamily_linearIndependent
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇} {ιA : Type y₁}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (y₅ : ι₅ → Y₀) (z₅ : ι₅ → Z₀) (y₆ : ι₆ → Y₀) (z₇ : ι₇ → Z₀)
    (a : Module.Basis ιA K
      (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C))
    (hY : LinearIndependent K (Sum.elim y₅ y₆))
    (hZ : LinearIndependent K z₇) :
    LinearIndependent K (AppendixA2.tailGraphFamily C hdis y₅ z₅ y₆ z₇ a) := by
  let tail := AppendixA2.tailFamily (A := A₀) y₅ z₅ y₆ z₇
  let graph : ιA → ThreeWayProduct A₀ Y₀ Z₀ := fun i => threeWayAGraphLift C hdis (a i)
  have hTail : LinearIndependent K tail :=
    AppendixA2.tailFamily_linearIndependent (A := A₀) y₅ z₅ y₆ z₇ hY hZ
  have hGraph : LinearIndependent K graph := by
    exact linearIndependent_threeWayAGraphLift C hdis a.linearIndependent
  have hTail_le_ker :
      Submodule.span K (Set.range tail) ≤
        LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)) := by
    rw [Submodule.span_le]
    rintro x ⟨s, rfl⟩
    cases s with
    | inl s =>
        cases s <;> simp [tail, AppendixA2.tailFamily, threeWayA]
    | inr i =>
        simp [tail, AppendixA2.tailFamily, threeWayA]
  have hGraphSpan : Submodule.span K (Set.range graph) = C := by
    simpa [graph] using span_threeWayAGraphLift_basis C hdis a
  have hDis :
      Disjoint (Submodule.span K (Set.range tail)) (Submodule.span K (Set.range graph)) := by
    rw [hGraphSpan]
    exact Disjoint.mono hTail_le_ker le_rfl hdis.symm
  have hsum : LinearIndependent K (Sum.elim tail graph) :=
    LinearIndependent.sum_type hTail hGraph hDis
  simpa [AppendixA2.tailGraphFamily, tail, graph] using hsum


end Grassmann.Pseudorandom
