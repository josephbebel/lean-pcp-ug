import Grassmann.Pseudorandom.AppendixA.A2.SevenBlockIndependenceBasis

/-!
# Lemma A.2: tail families and the product Lemma A.1 split

Part of the proof of Lemma A.2 (Appendix A) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006), the basis `A₁ ∪ … ∪ A₇` of
`W ⊆ A ⊕ Y ⊕ Z` that §5.3 uses for `rowspan(M₄)`. The Lemma A.1 split of a subspace
`C ≤ Y × Z` (pure-`Y` vectors `(y, 0)`, pure-`Z` vectors `(0, z)`, and a mixed complement
meeting both axes trivially) gives the *tail blocks* `(y₅, z₅), (y₆, 0), (0, z₇)` of Lemma A.2,
that is, the families `A₅ = {y_j + z_k}`, `A₆ = {y_j}`, `A₇ = {z_k}`, with independent `Y` and
`Z` coordinates and span `C` (`AppendixA2.tailYZFamily_exists_productA1Split`). The remaining
lemmas concern membership in the span of the tail family in `A × Y × Z` (the *tail span*): a
vector with zero `A` coordinate lies in it when its `Y × Z` projection does, and a vector
`(a, y, z)` is congruent modulo the tail span to a vector of shape `(a, y₂, 0)`, `(a, 0, z₃)` or
`(a, σ, 0)` (blocks `A₂ = {a_i + y_j}`, `A₃ = {a_i + z_k}`, `A₄ = {a_i + σ}`) when `z`, `y`, or
both lie in the corresponding tail spans `Span(z₅, z₇)`, `Span(y₅, y₆)`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

universe u v w x y₁ y₂ y₃ y₄ y₅ y₆ y₇

variable {R : Type u} {A : Type v} {Y : Type w} {Z : Type x}
variable [Ring R] [AddCommGroup A] [AddCommGroup Y] [AddCommGroup Z]
variable [Module R A] [Module R Y] [Module R Z]

/--
The Lemma A.1 product split gives the tail blocks of Lemma A.2.

Let `M` be a mixed complement of the pure part of `C ≤ Y × Z`, disjoint from both axes. Take a
basis `y₆` of the pure-`Y` coordinates `{y | (y, 0) ∈ C}`, a basis `z₇` of the pure-`Z`
coordinates `{z | (0, z) ∈ C}`, and a basis `y₅` of the first projection of `M`, with `z₅` the
graph image of `y₅`. Then the blocks `(y₅, z₅)`, `(y₆, 0)`, `(0, z₇)` have linearly independent
`Y` coordinates `y₅, y₆` and `Z` coordinates `z₅, z₇`, and span `C`.
-/
theorem AppendixA2.tailYZFamily_of_productA1Split
    {K : Type u} {Y₀ : Type v} {Z₀ : Type w}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    [DivisionRing K] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K Y₀] [Module K Z₀]
    {C M : Submodule K (Y₀ × Z₀)}
    (hM : M ≤ C)
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr K Y₀ Z₀)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl K Y₀ Z₀)))
    (hPureDis : Disjoint (productPurePart C) M)
    (hSup : productPurePart C ⊔ M = C)
    (u : Module.Basis ι₆ K (productPureLeftCoord C))
    (v : Module.Basis ι₇ K (productPureRightCoord C))
    (m : Module.Basis ι₅ K (productFstRange M)) :
    let y₅ : ι₅ → Y₀ := fun i => ((m i : productFstRange M) : Y₀)
    let z₅ : ι₅ → Z₀ := fun i => productFstRangeGraphMap M hMInr (m i)
    let y₆ : ι₆ → Y₀ := fun i => ((u i : productPureLeftCoord C) : Y₀)
    let z₇ : ι₇ → Z₀ := fun i => ((v i : productPureRightCoord C) : Z₀)
    LinearIndependent K (Sum.elim y₅ y₆) ∧
      LinearIndependent K (Sum.elim z₅ z₇) ∧
        Submodule.span K (Set.range (AppendixA2.tailYZFamily y₅ z₅ y₆ z₇)) = C := by
  dsimp only
  let y₅ : ι₅ → Y₀ := fun i => ((m i : productFstRange M) : Y₀)
  let z₅ : ι₅ → Z₀ := fun i => productFstRangeGraphMap M hMInr (m i)
  let y₆ : ι₆ → Y₀ := fun i => ((u i : productPureLeftCoord C) : Y₀)
  let z₇ : ι₇ → Z₀ := fun i => ((v i : productPureRightCoord C) : Z₀)
  have hYbase :
      LinearIndependent K (productA1FstCoordinateFamily C M u m) :=
    linearIndependent_productA1FstCoordinateFamily hM hMInr hPureDis u v m
  let swapY : ι₅ ⊕ ι₆ → ι₆ ⊕ ι₅ := Sum.elim Sum.inr Sum.inl
  have hswapY : Function.Injective swapY := by
    intro s t hst
    cases s with
    | inl i =>
        cases t with
        | inl j =>
            simp [swapY] at hst
            exact congrArg Sum.inl hst
        | inr j =>
            simp [swapY] at hst
    | inr i =>
        cases t with
        | inl j =>
            simp [swapY] at hst
        | inr j =>
            simp [swapY] at hst
            exact congrArg Sum.inr hst
  have hY : LinearIndependent K (Sum.elim y₅ y₆) := by
    have hsub := hYbase.comp swapY hswapY
    have hfun :
        productA1FstCoordinateFamily C M u m ∘ swapY = Sum.elim y₅ y₆ := by
      funext s
      cases s <;> rfl
    rw [hfun] at hsub
    exact hsub
  have hZbase :
      LinearIndependent K
        (productA1SndCoordinateFamily C M v (productFstSndRangeBasis M hMInr hMInl m)) :=
    linearIndependent_productA1SndCoordinateFamily hM hMInl hPureDis u v
      (productFstSndRangeBasis M hMInr hMInl m)
  let swapZ : ι₅ ⊕ ι₇ → ι₇ ⊕ ι₅ := Sum.elim Sum.inr Sum.inl
  have hswapZ : Function.Injective swapZ := by
    intro s t hst
    cases s with
    | inl i =>
        cases t with
        | inl j =>
            simp [swapZ] at hst
            exact congrArg Sum.inl hst
        | inr j =>
            simp [swapZ] at hst
    | inr i =>
        cases t with
        | inl j =>
            simp [swapZ] at hst
        | inr j =>
            simp [swapZ] at hst
            exact congrArg Sum.inr hst
  have hZ : LinearIndependent K (Sum.elim z₅ z₇) := by
    have hsub := hZbase.comp swapZ hswapZ
    have hfun :
        productA1SndCoordinateFamily C M v (productFstSndRangeBasis M hMInr hMInl m) ∘
            swapZ =
          Sum.elim z₅ z₇ := by
      funext s
      cases s with
      | inl i =>
          simp [productA1SndCoordinateFamily, swapZ, z₅]
      | inr i =>
          rfl
    rw [hfun] at hsub
    exact hsub
  have hspanA1 :
      Submodule.span K (Set.range (productA1FstFamily C M hMInr u v m)) = C :=
    span_productA1FstFamily hMInr hSup u v m
  let tailSpan : Submodule K (Y₀ × Z₀) :=
    Submodule.span K (Set.range (AppendixA2.tailYZFamily y₅ z₅ y₆ z₇))
  have htail_le : tailSpan ≤ C := by
    rw [Submodule.span_le]
    rintro x ⟨s, rfl⟩
    cases s with
    | inl s =>
        cases s with
        | inl i =>
            apply hM
            have hLiftRange :
                productFstRangeGraphLift M hMInr (m i) ∈
                  LinearMap.range (productFstRangeGraphLift M hMInr) :=
              ⟨m i, rfl⟩
            simpa [tailSpan, AppendixA2.tailYZFamily, y₅, z₅,
              range_productFstRangeGraphLift M hMInr] using hLiftRange
        | inr i =>
            change (((u i : productPureLeftCoord C) : Y₀), (0 : Z₀)) ∈ C
            exact (u i : productPureLeftCoord C).2
    | inr i =>
        change ((0 : Y₀), ((v i : productPureRightCoord C) : Z₀)) ∈ C
        exact (v i : productPureRightCoord C).2
  have hA1_le_tail :
      Submodule.span K (Set.range (productA1FstFamily C M hMInr u v m)) ≤ tailSpan := by
    rw [Submodule.span_le]
    rintro x ⟨s, rfl⟩
    cases s with
    | inl s =>
        cases s with
        | inl i =>
            exact Submodule.subset_span
              ⟨Sum.inl (Sum.inr i), by
                simp [AppendixA2.tailYZFamily, productA1FstFamily,
                  productPureCoordFamily, y₆]⟩
        | inr i =>
            exact Submodule.subset_span
              ⟨Sum.inr i, by
                simp [AppendixA2.tailYZFamily, productA1FstFamily,
                  productPureCoordFamily, z₇]⟩
    | inr i =>
        exact Submodule.subset_span
          ⟨Sum.inl (Sum.inl i), by
            simp [AppendixA2.tailYZFamily, productA1FstFamily, y₅, z₅]⟩
  have hspan : tailSpan = C := by
    apply le_antisymm htail_le
    rw [← hspanA1]
    exact hA1_le_tail
  exact ⟨hY, hZ, hspan⟩

/--
Existence form of the tail split of Lemma A.2.

Every subspace `C ≤ Y × Z` has a mixed complement `M` of its pure part, disjoint from both
axes, such that for any bases of the pure-`Y` coordinates, the pure-`Z` coordinates and the first
projection of `M`, the tail blocks `(y₅, z₅)`, `(y₆, 0)`, `(0, z₇)` built from them have
independent `Y` and `Z` coordinates and span `C`.
-/
theorem AppendixA2.tailYZFamily_exists_productA1Split
    {K : Type u} {Y₀ : Type v} {Z₀ : Type w}
    [DivisionRing K] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K Y₀] [Module K Z₀]
    (C : Submodule K (Y₀ × Z₀)) :
    ∃ M : Submodule K (Y₀ × Z₀),
      M ≤ C ∧
        Disjoint (productPurePart C) M ∧
        productPurePart C ⊔ M = C ∧
        ∃ hMInr : Disjoint M (LinearMap.range (LinearMap.inr K Y₀ Z₀)),
        Disjoint M (LinearMap.range (LinearMap.inl K Y₀ Z₀)) ∧
          (∀ {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
            (u : Module.Basis ι₆ K (productPureLeftCoord C))
            (v : Module.Basis ι₇ K (productPureRightCoord C))
            (m : Module.Basis ι₅ K (productFstRange M)),
            let y₅ : ι₅ → Y₀ := fun i => ((m i : productFstRange M) : Y₀)
            let z₅ : ι₅ → Z₀ := fun i => productFstRangeGraphMap M hMInr (m i)
            let y₆ : ι₆ → Y₀ := fun i => ((u i : productPureLeftCoord C) : Y₀)
            let z₇ : ι₇ → Z₀ := fun i => ((v i : productPureRightCoord C) : Z₀)
            LinearIndependent K (Sum.elim y₅ y₆) ∧
              LinearIndependent K (Sum.elim z₅ z₇) ∧
                Submodule.span K
                    (Set.range (AppendixA2.tailYZFamily y₅ z₅ y₆ z₇)) =
                  C) := by
  rcases exists_productMixedComplement_disjoint_axes C with
    ⟨M, hM, hPureDis, hSup, hInl, hInr⟩
  refine ⟨M, hM, hPureDis, hSup, hInr, hInl, ?_⟩
  intro ι₅ ι₆ ι₇ u v m
  exact AppendixA2.tailYZFamily_of_productA1Split
    hM hInr hInl hPureDis hSup u v m

/--
In the three-way product, a vector with zero `A` coordinate is determined by
its `Y,Z` projection.
-/
theorem threeWay_eq_of_threeWayA_eq_zero_of_threeWayYZ_eq
    {x y : ThreeWayProduct A Y Z}
    (hx : threeWayA (R := R) (A := A) (Y := Y) (Z := Z) x = 0)
    (hy : threeWayA (R := R) (A := A) (Y := Y) (Z := Z) y = 0)
    (hxy : threeWayYZ (R := R) (A := A) (Y := Y) (Z := Z) x =
      threeWayYZ (R := R) (A := A) (Y := Y) (Z := Z) y) :
    x = y := by
  cases x with
  | mk xy xz =>
      cases xy with
      | mk xa xy' =>
          cases y with
          | mk yy yz =>
              cases yy with
              | mk ya yy' =>
                  simp [threeWayA, threeWayYZ] at hx hy hxy ⊢
                  constructor
                  · constructor
                    · exact hx.trans hy.symm
                    · exact hxy.1
                  · exact hxy.2

/--
A zero-`A` vector is in the tail span as soon as its `Y,Z` projection is
in the span of the tail family in `Y × Z`.
-/
theorem mem_span_AppendixA2.tailFamily_of_threeWayA_eq_zero_of_threeWayYZ_mem
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    {x : ThreeWayProduct A Y Z}
    (hA : threeWayA (R := R) (A := A) (Y := Y) (Z := Z) x = 0)
    (hYZ :
      threeWayYZ (R := R) (A := A) (Y := Y) (Z := Z) x ∈
        Submodule.span R (Set.range (AppendixA2.tailYZFamily y₅ z₅ y₆ z₇))) :
    x ∈ Submodule.span R
      (Set.range (AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇)) := by
  let tailSpan : Submodule R (ThreeWayProduct A Y Z) :=
    Submodule.span R (Set.range (AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇))
  have hmap :
      tailSpan.map (threeWayYZ (R := R) (A := A) (Y := Y) (Z := Z)) =
        Submodule.span R (Set.range (AppendixA2.tailYZFamily y₅ z₅ y₆ z₇)) := by
    simpa [tailSpan] using
      map_span_AppendixA2.tailFamily_threeWayYZ (R := R) (A := A)
        (Y := Y) (Z := Z) y₅ z₅ y₆ z₇
  have hxmap :
      threeWayYZ (R := R) (A := A) (Y := Y) (Z := Z) x ∈
        tailSpan.map (threeWayYZ (R := R) (A := A) (Y := Y) (Z := Z)) := by
    rw [hmap]
    exact hYZ
  rcases hxmap with ⟨t, htTail, htYZ⟩
  have htail_le :
      tailSpan ≤ LinearMap.ker (threeWayA (R := R) (A := A) (Y := Y) (Z := Z)) := by
    dsimp [tailSpan]
    rw [Submodule.span_le]
    rintro t ⟨s, rfl⟩
    cases s with
    | inl s =>
        cases s <;> simp [AppendixA2.tailFamily, threeWayA]
    | inr i =>
        simp [AppendixA2.tailFamily, threeWayA]
  have htA : threeWayA (R := R) (A := A) (Y := Y) (Z := Z) t = 0 :=
    LinearMap.mem_ker.mp (htail_le htTail)
  have ht_eq : t = x :=
    threeWay_eq_of_threeWayA_eq_zero_of_threeWayYZ_eq htA hA htYZ
  rw [← ht_eq]
  exact htTail

/--
Subtraction form of the tail-span membership lift.  To show that two
three-way vectors are congruent modulo the tail span, it is enough to
match their `A` coordinates and check the `Y,Z` projection of their difference.
-/
theorem sub_mem_span_AppendixA2.tailFamily_of_threeWayA_eq_of_threeWayYZ_sub_mem
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    {x y : ThreeWayProduct A Y Z}
    (hA :
      threeWayA (R := R) (A := A) (Y := Y) (Z := Z) x =
        threeWayA (R := R) (A := A) (Y := Y) (Z := Z) y)
    (hYZ :
      threeWayYZ (R := R) (A := A) (Y := Y) (Z := Z) (x - y) ∈
        Submodule.span R (Set.range (AppendixA2.tailYZFamily y₅ z₅ y₆ z₇))) :
    x - y ∈ Submodule.span R
      (Set.range (AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇)) := by
  refine mem_span_AppendixA2.tailFamily_of_threeWayA_eq_zero_of_threeWayYZ_mem
    y₅ z₅ y₆ z₇ ?_ hYZ
  simp [hA]

/--
A `Y`-tail coordinate can be lifted to a full three-way tail-span vector with
zero `A` coordinate and some matching `Z` correction.
-/
theorem exists_z_of_mem_span_AppendixA2.tailFamily_threeWayY
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    {y : Y} (hy : y ∈ Submodule.span R (Set.range (Sum.elim y₅ y₆))) :
    ∃ z : Z, ((0, y), z) ∈
      Submodule.span R
        (Set.range (AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇)) := by
  rcases exists_z_of_mem_span_AppendixA2.tailYZFamily_fst
      y₅ z₅ y₆ z₇ hy with
    ⟨z, hyz⟩
  refine ⟨z, ?_⟩
  refine mem_span_AppendixA2.tailFamily_of_threeWayA_eq_zero_of_threeWayYZ_mem
    y₅ z₅ y₆ z₇ ?_ ?_
  · simp [threeWayA]
  · change (y, z) ∈ Submodule.span R (Set.range (AppendixA2.tailYZFamily y₅ z₅ y₆ z₇))
    exact hyz

/--
A `Z`-tail coordinate can be lifted to a full three-way tail-span vector with
zero `A` coordinate and some matching `Y` correction.
-/
theorem exists_y_of_mem_span_AppendixA2.tailFamily_threeWayZ
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    {z : Z} (hz : z ∈ Submodule.span R (Set.range (Sum.elim z₅ z₇))) :
    ∃ y : Y, ((0, y), z) ∈
      Submodule.span R
        (Set.range (AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇)) := by
  rcases exists_y_of_mem_span_AppendixA2.tailYZFamily_snd
      y₅ z₅ y₆ z₇ hz with
    ⟨y, hyz⟩
  refine ⟨y, ?_⟩
  refine mem_span_AppendixA2.tailFamily_of_threeWayA_eq_zero_of_threeWayYZ_mem
    y₅ z₅ y₆ z₇ ?_ ?_
  · simp [threeWayA]
  · change (y, z) ∈ Submodule.span R (Set.range (AppendixA2.tailYZFamily y₅ z₅ y₆ z₇))
    exact hyz

/-- Vectors `(0, y, 0)` with `y ∈ Span(y₆)`, the span of the `A₆` block, lie in the tail span. -/
theorem mem_span_AppendixA2.tailFamily_of_mem_span_y6
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    {y : Y} (hy : y ∈ Submodule.span R (Set.range y₆)) :
    ((0, y), 0) ∈
      Submodule.span R
        (Set.range (AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇)) := by
  let L : Y →ₗ[R] ThreeWayProduct A Y Z := {
    toFun := fun y => ((0, y), 0)
    map_add' y y' := by
      ext <;> simp
    map_smul' c y := by
      ext <;> simp }
  have hmap :
      (Submodule.span R (Set.range y₆)).map L ≤
        Submodule.span R
          (Set.range (AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇)) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro x ⟨y', ⟨i, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Sum.inl (Sum.inr i), rfl⟩
  exact hmap ⟨y, hy, rfl⟩

/--
If `z` lies in the `Z` tail span, the vector `(a, y, z)` is congruent modulo the tail span to an
`A₂`-type vector `(a, y₂, 0)`, with `y - y₂` in the `Y` tail span.
-/
theorem exists_y2_sub_mem_tail_and_sub_A2_mem_span_tail
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    (a : A) (y : Y) {z : Z}
    (hz : z ∈ Submodule.span R (Set.range (Sum.elim z₅ z₇))) :
    ∃ y₂ : Y,
      y - y₂ ∈ Submodule.span R (Set.range (Sum.elim y₅ y₆)) ∧
        (((a, y), z) - ((a, y₂), 0) : ThreeWayProduct A Y Z) ∈
          Submodule.span R
            (Set.range (AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇)) := by
  rcases exists_y_of_mem_span_AppendixA2.tailYZFamily_snd y₅ z₅ y₆ z₇ hz with
    ⟨ycorr, hcorrYZ⟩
  have hcorr :
      ((0, ycorr), z) ∈
        Submodule.span R
          (Set.range (AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇)) := by
    refine mem_span_AppendixA2.tailFamily_of_threeWayA_eq_zero_of_threeWayYZ_mem
      y₅ z₅ y₆ z₇ ?_ ?_
    · simp [threeWayA]
    · change (ycorr, z) ∈
        Submodule.span R (Set.range (AppendixA2.tailYZFamily y₅ z₅ y₆ z₇))
      exact hcorrYZ
  have hycorr :
      ycorr ∈ Submodule.span R (Set.range (Sum.elim y₅ y₆)) := by
    have hmem :
        ycorr ∈
          (Submodule.span R
            (Set.range (AppendixA2.tailYZFamily y₅ z₅ y₆ z₇))).map
            (LinearMap.fst R Y Z) :=
      ⟨(ycorr, z), hcorrYZ, rfl⟩
    rw [map_span_AppendixA2.tailYZFamily_fst y₅ z₅ y₆ z₇] at hmem
    exact hmem
  refine ⟨y - ycorr, ?_, ?_⟩
  · have hy : y - (y - ycorr) = ycorr := by
      abel
    rw [hy]
    exact hycorr
  · have hdiff :
        (((a, y), z) - ((a, y - ycorr), 0) : ThreeWayProduct A Y Z) =
          ((0, ycorr), z) := by
      apply Prod.ext
      · apply Prod.ext
        · simp
        · change y - (y - ycorr) = ycorr
          exact sub_sub_cancel y ycorr
      · simp
    rw [hdiff]
    exact hcorr

/--
If `y` lies in the `Y` tail span, the vector `(a, y, z)` is congruent modulo the tail span to an
`A₃`-type vector `(a, 0, z₃)`, with `z - z₃` in the `Z` tail span.
-/
theorem exists_z3_sub_mem_tail_and_sub_A3_mem_span_tail
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    (a : A) {y : Y} (z : Z)
    (hy : y ∈ Submodule.span R (Set.range (Sum.elim y₅ y₆))) :
    ∃ z₃ : Z,
      z - z₃ ∈ Submodule.span R (Set.range (Sum.elim z₅ z₇)) ∧
        (((a, y), z) - ((a, 0), z₃) : ThreeWayProduct A Y Z) ∈
          Submodule.span R
            (Set.range (AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇)) := by
  rcases exists_z_of_mem_span_AppendixA2.tailYZFamily_fst y₅ z₅ y₆ z₇ hy with
    ⟨zcorr, hcorrYZ⟩
  have hcorr :
      ((0, y), zcorr) ∈
        Submodule.span R
          (Set.range (AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇)) := by
    refine mem_span_AppendixA2.tailFamily_of_threeWayA_eq_zero_of_threeWayYZ_mem
      y₅ z₅ y₆ z₇ ?_ ?_
    · simp [threeWayA]
    · change (y, zcorr) ∈
        Submodule.span R (Set.range (AppendixA2.tailYZFamily y₅ z₅ y₆ z₇))
      exact hcorrYZ
  have hzcorr :
      zcorr ∈ Submodule.span R (Set.range (Sum.elim z₅ z₇)) := by
    have hmem :
        zcorr ∈
          (Submodule.span R
            (Set.range (AppendixA2.tailYZFamily y₅ z₅ y₆ z₇))).map
            (LinearMap.snd R Y Z) :=
      ⟨(y, zcorr), hcorrYZ, rfl⟩
    rw [map_span_AppendixA2.tailYZFamily_snd y₅ z₅ y₆ z₇] at hmem
    exact hmem
  refine ⟨z - zcorr, ?_, ?_⟩
  · have hz : z - (z - zcorr) = zcorr := by
      abel
    rw [hz]
    exact hzcorr
  · have hdiff :
        (((a, y), z) - ((a, 0), z - zcorr) : ThreeWayProduct A Y Z) =
          ((0, y), zcorr) := by
      apply Prod.ext
      · apply Prod.ext
        · simp
        · simp
      · change z - (z - zcorr) = zcorr
        exact sub_sub_cancel z zcorr
    rw [hdiff]
    exact hcorr

/--
If `y` and `z` lie in the `Y` and `Z` tail spans, the vector `(a, y, z)` is congruent modulo the
tail span to an `A₄`-type vector `(a, σ, 0)` with `σ` in the span of `y₅`.
-/
theorem exists_sigma_mem_y5_span_and_sub_A4_mem_span_tail
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    (a : A) {y : Y} {z : Z}
    (hy : y ∈ Submodule.span R (Set.range (Sum.elim y₅ y₆)))
    (hz : z ∈ Submodule.span R (Set.range (Sum.elim z₅ z₇))) :
    ∃ σ : Y,
      σ ∈ Submodule.span R (Set.range y₅) ∧
        (((a, y), z) - ((a, σ), 0) : ThreeWayProduct A Y Z) ∈
          Submodule.span R
            (Set.range (AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇)) := by
  rcases exists_y_of_mem_span_AppendixA2.tailYZFamily_snd y₅ z₅ y₆ z₇ hz with
    ⟨ycorr, hcorrYZ⟩
  have hcorr :
      ((0, ycorr), z) ∈
        Submodule.span R
          (Set.range (AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇)) := by
    refine mem_span_AppendixA2.tailFamily_of_threeWayA_eq_zero_of_threeWayYZ_mem
      y₅ z₅ y₆ z₇ ?_ ?_
    · simp [threeWayA]
    · change (ycorr, z) ∈
        Submodule.span R (Set.range (AppendixA2.tailYZFamily y₅ z₅ y₆ z₇))
      exact hcorrYZ
  have hycorr :
      ycorr ∈ Submodule.span R (Set.range (Sum.elim y₅ y₆)) := by
    have hmem :
        ycorr ∈
          (Submodule.span R
            (Set.range (AppendixA2.tailYZFamily y₅ z₅ y₆ z₇))).map
            (LinearMap.fst R Y Z) :=
      ⟨(ycorr, z), hcorrYZ, rfl⟩
    rw [map_span_AppendixA2.tailYZFamily_fst y₅ z₅ y₆ z₇] at hmem
    exact hmem
  have hrestTail :
      y - ycorr ∈ Submodule.span R (Set.range (Sum.elim y₅ y₆)) :=
    (Submodule.span R (Set.range (Sum.elim y₅ y₆))).sub_mem hy hycorr
  rcases exists_left_sub_mem_span_right_of_mem_span_sum_elim y₅ y₆ hrestTail with
    ⟨σ, hσ, hrest⟩
  have hrestFull :
      ((0, (y - ycorr) - σ), 0) ∈
        Submodule.span R
          (Set.range (AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇)) :=
    mem_span_AppendixA2.tailFamily_of_mem_span_y6 y₅ z₅ y₆ z₇ hrest
  refine ⟨σ, hσ, ?_⟩
  have hdiff :
      (((a, y), z) - ((a, σ), 0) : ThreeWayProduct A Y Z) =
        ((0, ycorr), z) + ((0, (y - ycorr) - σ), 0) := by
    apply Prod.ext
    · apply Prod.ext
      · simp
      · change y - σ = ycorr + ((y - ycorr) - σ)
        abel
    · simp
  rw [hdiff]
  exact (Submodule.span R
    (Set.range (AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇))).add_mem hcorr hrestFull


end Grassmann.Pseudorandom
