import Grassmann.Pseudorandom.AppendixA.A2.TailFamilyProductA1Split

/-!
# Lemma A.2: the graph lift over the `A`-image

Part of the proof of Lemma A.2 (Appendix A) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006), the basis `A₁ ∪ … ∪ A₇` of
`W ⊆ A ⊕ Y ⊕ Z` that §5.3 uses for `rowspan(M₄)`. The lemmas concern subspaces `W` of a
three-way product `A × Y × Z`; the *tail family* `(0, y₅, z₅), (0, y₆, 0), (0, 0, z₇)` consists
of the blocks `A₅ = {y_j + z_k}`, `A₆ = {y_j}`, `A₇ = {z_k}` of Lemma A.2.

* If `W` has zero `A` coordinate and the `Y × Z` part of a tail family spans the `Y × Z`
  projection of `W`, the tail family spans `W`; with the product split of Lemma A.1 this
  settles that case (`AppendixA2.tailFamily_exists_productA1Split_of_le_ker_threeWayA`).
* Every `W` is the direct sum of its zero-`A` part and a complement `C` on which the
  `A` projection is injective (`exists_threeWayAKernelComplement`).
* For such `C`, `threeWayAGraphLift` inverts the `A` projection on its image, so `C` is the graph
  of the linear maps `threeWayAGraphYMap` and `threeWayAGraphZMap` over its `A`-image.
-/

noncomputable section

namespace Grassmann.Pseudorandom

universe u v w x y₁ y₂ y₃ y₄ y₅ y₆ y₇

variable {R : Type u} {A : Type v} {Y : Type w} {Z : Type x}
variable [Ring R] [AddCommGroup A] [AddCommGroup Y] [AddCommGroup Z]
variable [Module R A] [Module R Y] [Module R Z]

/--
Lifting a tail span through the `A = 0` kernel: if `W ≤ A × Y × Z` has zero `A` coordinate
and the tail family `AppendixA2.tailYZFamily` spans the `Y × Z` projection of `W`, then the
corresponding zero-`A` tail family `AppendixA2.tailFamily` spans `W` itself.
-/
theorem AppendixA2.tailFamily_span_eq_of_map_threeWayYZ_eq
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (W : Submodule R (ThreeWayProduct A Y Z))
    (hW : W ≤ LinearMap.ker (threeWayA (R := R) (A := A) (Y := Y) (Z := Z)))
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    (hspanYZ :
      Submodule.span R (Set.range (AppendixA2.tailYZFamily y₅ z₅ y₆ z₇)) =
        W.map (threeWayYZ (R := R) (A := A) (Y := Y) (Z := Z))) :
    Submodule.span R
        (Set.range (AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇)) =
      W := by
  let tailSpan : Submodule R (ThreeWayProduct A Y Z) :=
    Submodule.span R (Set.range (AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇))
  let tailYZSpan : Submodule R (Y × Z) :=
    Submodule.span R (Set.range (AppendixA2.tailYZFamily y₅ z₅ y₆ z₇))
  have htail_le : tailSpan ≤ W := by
    rw [Submodule.span_le]
    rintro x ⟨s, rfl⟩
    have hyz_mem : AppendixA2.tailYZFamily y₅ z₅ y₆ z₇ s ∈
        W.map (threeWayYZ (R := R) (A := A) (Y := Y) (Z := Z)) := by
      rw [← hspanYZ]
      exact Submodule.subset_span ⟨s, rfl⟩
    rcases hyz_mem with ⟨w, hwW, hwYZ⟩
    have hwA : threeWayA (R := R) (A := A) (Y := Y) (Z := Z) w = 0 :=
      LinearMap.mem_ker.mp (hW hwW)
    have htail_eq : AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇ s = w := by
      apply threeWay_eq_of_threeWayA_eq_zero_of_threeWayYZ_eq
        (R := R) (A := A) (Y := Y) (Z := Z)
      · cases s with
        | inl s =>
            cases s <;> simp [threeWayA, AppendixA2.tailFamily]
        | inr i =>
            simp [threeWayA, AppendixA2.tailFamily]
      · exact hwA
      · rw [hwYZ]
        cases s with
        | inl s =>
            cases s <;> rfl
        | inr i =>
            rfl
    rw [htail_eq]
    exact hwW
  apply le_antisymm htail_le
  intro w hwW
  have hyz_mem : threeWayYZ (R := R) (A := A) (Y := Y) (Z := Z) w ∈ tailYZSpan := by
    dsimp [tailYZSpan]
    rw [hspanYZ]
    exact ⟨w, hwW, rfl⟩
  have hmap :
      tailSpan.map (threeWayYZ (R := R) (A := A) (Y := Y) (Z := Z)) = tailYZSpan := by
    simpa [tailSpan, tailYZSpan] using
      map_span_AppendixA2.tailFamily_threeWayYZ (R := R) (A := A)
        (Y := Y) (Z := Z) y₅ z₅ y₆ z₇
  have hyz_mem_map :
      threeWayYZ (R := R) (A := A) (Y := Y) (Z := Z) w ∈
        tailSpan.map (threeWayYZ (R := R) (A := A) (Y := Y) (Z := Z)) := by
    rw [hmap]
    exact hyz_mem
  rcases hyz_mem_map with ⟨x, hxTail, hxYZ⟩
  have hxW : x ∈ W := htail_le hxTail
  have hwA : threeWayA (R := R) (A := A) (Y := Y) (Z := Z) w = 0 :=
    LinearMap.mem_ker.mp (hW hwW)
  have hxA : threeWayA (R := R) (A := A) (Y := Y) (Z := Z) x = 0 :=
    LinearMap.mem_ker.mp (hW hxW)
  have hx_eq_w : x = w := by
    exact threeWay_eq_of_threeWayA_eq_zero_of_threeWayYZ_eq hxA hwA hxYZ
  rw [← hx_eq_w]
  exact hxTail

/--
Base case for Lemma A.2 when the subspace has zero `A` coordinate.

In this case the full three-way problem reduces to the product Lemma A.1 split of
the `Y,Z` projection image, and the resulting tail family spans the
original subspace after lifting back through the `A=0` kernel.
-/
theorem AppendixA2.tailFamily_exists_productA1Split_of_le_ker_threeWayA
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (W : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hW : W ≤ LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))) :
    ∃ M : Submodule K (Y₀ × Z₀),
      M ≤ threeWayYZImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W ∧
        Disjoint
          (productPurePart (threeWayYZImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W))
          M ∧
        productPurePart (threeWayYZImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W) ⊔ M =
          threeWayYZImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W ∧
        ∃ hMInr : Disjoint M (LinearMap.range (LinearMap.inr K Y₀ Z₀)),
        Disjoint M (LinearMap.range (LinearMap.inl K Y₀ Z₀)) ∧
          (∀ {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
            (u : Module.Basis ι₆ K
              (productPureLeftCoord
                (threeWayYZImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W)))
            (v : Module.Basis ι₇ K
              (productPureRightCoord
                (threeWayYZImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W)))
            (m : Module.Basis ι₅ K (productFstRange M)),
            let y₅ : ι₅ → Y₀ := fun i => ((m i : productFstRange M) : Y₀)
            let z₅ : ι₅ → Z₀ := fun i => productFstRangeGraphMap M hMInr (m i)
            let y₆ : ι₆ → Y₀ := fun i =>
              ((u i :
                productPureLeftCoord
                  (threeWayYZImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W)) : Y₀)
            let z₇ : ι₇ → Z₀ := fun i =>
              ((v i :
                productPureRightCoord
                  (threeWayYZImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W)) : Z₀)
            LinearIndependent K (Sum.elim y₅ y₆) ∧
              LinearIndependent K (Sum.elim z₅ z₇) ∧
                Submodule.span K
                    (Set.range (AppendixA2.tailFamily (A := A₀) y₅ z₅ y₆ z₇)) =
                  W) := by
  let C : Submodule K (Y₀ × Z₀) :=
    threeWayYZImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W
  rcases AppendixA2.tailYZFamily_exists_productA1Split C with
    ⟨M, hM, hPureDis, hSup, hMInr, hMInl, hTail⟩
  refine ⟨M, hM, hPureDis, hSup, hMInr, hMInl, ?_⟩
  intro ι₅ ι₆ ι₇ u v m
  have h := hTail u v m
  refine ⟨h.1, h.2.1, ?_⟩
  exact AppendixA2.tailFamily_span_eq_of_map_threeWayYZ_eq
    (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W hW _ _ _ _ (by
      simpa [C, threeWayYZImage] using h.2.2)

/-- The zero-`A` part of a three-way submodule lies in the `A`-kernel. -/
theorem threeWayAKernelPart_le_ker
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    [Ring K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (W : Submodule K (ThreeWayProduct A₀ Y₀ Z₀)) :
    threeWayAKernelPart (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W ≤
      LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)) :=
  inf_le_right

/--
Split a three-way submodule into its zero-`A` kernel part and an
`A`-injective complement.
-/
theorem exists_threeWayAKernelComplement
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (W : Submodule K (ThreeWayProduct A₀ Y₀ Z₀)) :
    ∃ C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀),
      C ≤ W ∧
        Disjoint (threeWayAKernelPart (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W) C ∧
        threeWayAKernelPart (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W ⊔ C = W ∧
        Disjoint C (LinearMap.ker
          (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))) := by
  rcases exists_inf_complement_inside
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))) W with
    ⟨C, hC, hdis, hsup⟩
  refine ⟨C, hC, ?_, ?_, ?_⟩
  · simpa [threeWayAKernelPart, inf_comm] using hdis
  · simpa [threeWayAKernelPart, inf_comm] using hsup
  · rw [Submodule.disjoint_def] at hdis ⊢
    intro x hxC hxKer
    exact hdis x ⟨hxKer, hC hxC⟩ hxC

/--
The `A` projection of a kernel complement is the whole `A` projection of the
original three-way submodule.
-/
theorem map_threeWayA_kernelComplement_eq
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    {W C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀)}
    (hC : C ≤ W)
    (hSup :
      threeWayAKernelPart (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W ⊔ C = W) :
    C.map (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)) =
      threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W := by
  apply le_antisymm
  · rintro a ⟨c, hc, rfl⟩
    exact ⟨c, hC hc, rfl⟩
  · rintro a ⟨w, hw, rfl⟩
    have hwSup :
        w ∈
          threeWayAKernelPart (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W ⊔ C := by
      rw [hSup]
      exact hw
    rcases Submodule.mem_sup.mp hwSup with ⟨k, hk, c, hc, hkc⟩
    refine ⟨c, hc, ?_⟩
    have hkA :
        threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) k = 0 :=
      LinearMap.mem_ker.mp hk.2
    rw [← hkc]
    simp [hkA]

/--
If a three-way submodule is disjoint from the `A`-kernel, then `A` projection
identifies it with its `A`-image.
-/
def threeWayAImageEquiv
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)))) :
    C ≃ₗ[K] threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C :=
  LinearEquiv.ofBijective
    (threeWayAToImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)
    ⟨by
      intro x y hxy
      apply Subtype.ext
      have hAeq :
          threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) (x : ThreeWayProduct A₀ Y₀ Z₀) =
            threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)
              (y : ThreeWayProduct A₀ Y₀ Z₀) := by
        simpa using congrArg Subtype.val hxy
      have hdiffC : (x : ThreeWayProduct A₀ Y₀ Z₀) - y ∈ C :=
        C.sub_mem x.2 y.2
      have hdiffKer :
          (x : ThreeWayProduct A₀ Y₀ Z₀) - y ∈
            LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)) := by
        rw [LinearMap.mem_ker]
        simp [hAeq]
      have hzero := (Submodule.disjoint_def.mp hdis)
        ((x : ThreeWayProduct A₀ Y₀ Z₀) - y) hdiffC hdiffKer
      exact sub_eq_zero.mp hzero,
    by
      intro a
      rcases a.2 with ⟨c, hc, hcA⟩
      refine ⟨⟨c, hc⟩, ?_⟩
      apply Subtype.ext
      simpa using hcA⟩

/-- For `C` meeting the `A`-kernel trivially, the linear map sending `a` in the `A`-image of `C` to
the unique element of `C` with `A` coordinate `a`. -/
def threeWayAGraphLift
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)))) :
    threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C →ₗ[K]
      ThreeWayProduct A₀ Y₀ Z₀ :=
  C.subtype.comp (threeWayAImageEquiv C hdis).symm.toLinearMap

/-- The `Y` coordinate of `threeWayAGraphLift`: the linear map whose graph over the `A`-image,
together with `threeWayAGraphZMap`, is `C`. -/
def threeWayAGraphYMap
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)))) :
    threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C →ₗ[K] Y₀ :=
  (threeWayY (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)).comp
    (threeWayAGraphLift C hdis)

/-- The `Z` coordinate of `threeWayAGraphLift`, a linear map on the `A`-image of `C`. -/
def threeWayAGraphZMap
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)))) :
    threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C →ₗ[K] Z₀ :=
  (threeWayZ (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)).comp
    (threeWayAGraphLift C hdis)

/-- The `A` coordinate of the three-way graph lift is the chosen image vector. -/
@[simp] theorem threeWayA_graphLift
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (a : threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C) :
    threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)
        (threeWayAGraphLift C hdis a) =
      (a : A₀) := by
  let e := threeWayAImageEquiv C hdis
  change
    threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)
        ((e.symm a : C) : ThreeWayProduct A₀ Y₀ Z₀) =
      (a : A₀)
  have hval :
      ((threeWayAToImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C (e.symm a) :
          threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C) : A₀) =
        (a : A₀) :=
    congrArg Subtype.val (e.apply_symm_apply a)
  rw [← hval]
  exact (threeWayAToImage_apply (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C (e.symm a)).symm

@[simp] theorem threeWayY_graphLift
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (a : threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C) :
    threeWayY (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)
        (threeWayAGraphLift C hdis a) =
      threeWayAGraphYMap C hdis a :=
  rfl

@[simp] theorem threeWayZ_graphLift
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (a : threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C) :
    threeWayZ (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)
        (threeWayAGraphLift C hdis a) =
      threeWayAGraphZMap C hdis a :=
  rfl

/-- A graph lift is exactly its `A`, `Y`, and `Z` coordinate tuple. -/
theorem threeWayAGraphLift_eq_coordinates
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (a : threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C) :
    threeWayAGraphLift C hdis a =
      (((a : A₀), threeWayAGraphYMap C hdis a), threeWayAGraphZMap C hdis a) := by
  ext
  · exact threeWayA_graphLift C hdis a
  · rfl
  · rfl

/--
If the graph lift of `a` has zero `Z` coordinate, it is `(a, y, 0)` with `y` its `Y` coordinate
(an `A₄`-type vector `a + σ`).
-/
theorem threeWayAGraphLift_eq_A4_of_z_eq_zero
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (a : threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)
    (hz : threeWayAGraphZMap C hdis a = 0) :
    threeWayAGraphLift C hdis a =
      (((a : A₀), threeWayAGraphYMap C hdis a), 0) := by
  rw [threeWayAGraphLift_eq_coordinates C hdis a, hz]

/--
If the graph lift of `a` has zero `Y` coordinate, it is `(a, 0, z)` with `z` its `Z` coordinate
(an `A₃`-type vector `a + z`).
-/
theorem threeWayAGraphLift_eq_A3_of_y_eq_zero
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (a : threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)
    (hy : threeWayAGraphYMap C hdis a = 0) :
    threeWayAGraphLift C hdis a =
      (((a : A₀), 0), threeWayAGraphZMap C hdis a) := by
  rw [threeWayAGraphLift_eq_coordinates C hdis a, hy]

/-- If both the `Y` and `Z` coordinates of the graph lift of `a` vanish, the lift is `(a, 0, 0)`. -/
theorem threeWayAGraphLift_eq_A_of_yz_eq_zero
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (a : threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)
    (hy : threeWayAGraphYMap C hdis a = 0)
    (hz : threeWayAGraphZMap C hdis a = 0) :
    threeWayAGraphLift C hdis a = (((a : A₀), 0), 0) := by
  rw [threeWayAGraphLift_eq_coordinates C hdis a, hy, hz]

/-- The three-way graph lift has range exactly the original `A`-injective submodule. -/
theorem range_threeWayAGraphLift
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)))) :
    LinearMap.range (threeWayAGraphLift C hdis) = C := by
  let e := threeWayAImageEquiv C hdis
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact (e.symm a).2
  · intro hx
    let c : C := ⟨x, hx⟩
    refine ⟨e c, ?_⟩
    change ((e.symm (e c) : C) : ThreeWayProduct A₀ Y₀ Z₀) = x
    rw [e.symm_apply_apply c]

/-- The three-way graph lift preserves linear independence. -/
theorem linearIndependent_threeWayAGraphLift
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x} {ι : Type y₁}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    {a : ι → threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C}
    (ha : LinearIndependent K a) :
    LinearIndependent K (fun i => threeWayAGraphLift C hdis (a i)) := by
  have hker : LinearMap.ker (threeWayAGraphLift C hdis) = ⊥ := by
    ext a0
    constructor
    · intro ha0
      rw [Submodule.mem_bot]
      apply Subtype.ext
      have hA := congrArg (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)) ha0
      simpa using hA
    · intro ha0
      rw [Submodule.mem_bot] at ha0
      rw [ha0]
      simp
  simpa [Function.comp_def] using
    LinearIndependent.map (R := K) (v := a) ha (f := threeWayAGraphLift C hdis) (by
      rw [hker]
      exact disjoint_bot_right)


end Grassmann.Pseudorandom
