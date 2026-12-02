import Grassmann.Pseudorandom.AppendixA.A2.ThreeWayFamiliesCore

/-!
# Lemma A.2: span maps of the seven-block family

Part of the proof of Lemma A.2 (Appendix A) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006), the basis `A₁ ∪ … ∪ A₇` of
`W ⊆ A ⊕ Y ⊕ Z` that §5.3 uses for `rowspan(M₄)`, with `A₁ = {a_i + y_j + z_k}`,
`A₂ = {a_i + y_j}`, `A₃ = {a_i + z_k}`, `A₄ = {a_i + σ}`, `A₅ = {y_j + z_k}`, `A₆ = {y_j}`,
`A₇ = {z_k}`. The lemmas compute the projections to `Y` and `Z` of the span of the tail family
`(y₅, z₅), (y₆, 0), (0, z₇)` (the blocks `A₅, A₆, A₇`), and the projections of the span of the
seven-block family to `A`, `Y` and `Z`; the `Y` projection is the span of the `Y` coordinates
when each `σ₄ i` lies in the span of `y₁, y₅`. They also prove linear independence of the blocks
`A₁, …, A₄`, of the tail family, and of the `Y`-coordinate family.
-/

noncomputable section

namespace Grassmann.Pseudorandom

universe u v w x y₁ y₂ y₃ y₄ y₅ y₆ y₇

variable {R : Type u} {A : Type v} {Y : Type w} {Z : Type x}
variable [Ring R] [AddCommGroup A] [AddCommGroup Y] [AddCommGroup Z]
variable [Module R A] [Module R Y] [Module R Z]

/-- The first projection of the span of the tail family in `Y × Z` is the `Y`-tail span
`Span(y₅, y₆)`. -/
theorem map_span_AppendixA2.tailYZFamily_fst
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z) :
    (Submodule.span R
        (Set.range (AppendixA2.tailYZFamily y₅ z₅ y₆ z₇))).map
        (LinearMap.fst R Y Z) =
      Submodule.span R (Set.range (Sum.elim y₅ y₆)) := by
  rw [Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro y ⟨p, ⟨s, rfl⟩, rfl⟩
    cases s with
    | inl s =>
        cases s with
        | inl i =>
            exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
        | inr i =>
            exact Submodule.subset_span ⟨Sum.inr i, rfl⟩
    | inr i =>
        simp [AppendixA2.tailYZFamily]
  · rw [Submodule.span_le]
    rintro y ⟨s, rfl⟩
    refine Submodule.subset_span ?_
    cases s with
    | inl i =>
        exact ⟨AppendixA2.tailYZFamily y₅ z₅ y₆ z₇ (Sum.inl (Sum.inl i)),
          ⟨Sum.inl (Sum.inl i), rfl⟩, rfl⟩
    | inr i =>
        exact ⟨AppendixA2.tailYZFamily y₅ z₅ y₆ z₇ (Sum.inl (Sum.inr i)),
          ⟨Sum.inl (Sum.inr i), rfl⟩, rfl⟩

/-- The second projection of the span of the tail family in `Y × Z` is the `Z`-tail span
`Span(z₅, z₇)`. -/
theorem map_span_AppendixA2.tailYZFamily_snd
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z) :
    (Submodule.span R
        (Set.range (AppendixA2.tailYZFamily y₅ z₅ y₆ z₇))).map
        (LinearMap.snd R Y Z) =
      Submodule.span R (Set.range (Sum.elim z₅ z₇)) := by
  rw [Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro z ⟨p, ⟨s, rfl⟩, rfl⟩
    cases s with
    | inl s =>
        cases s with
        | inl i =>
            exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
        | inr i =>
            simp [AppendixA2.tailYZFamily]
    | inr i =>
        exact Submodule.subset_span ⟨Sum.inr i, rfl⟩
  · rw [Submodule.span_le]
    rintro z ⟨s, rfl⟩
    refine Submodule.subset_span ?_
    cases s with
    | inl i =>
        exact ⟨AppendixA2.tailYZFamily y₅ z₅ y₆ z₇ (Sum.inl (Sum.inl i)),
          ⟨Sum.inl (Sum.inl i), rfl⟩, rfl⟩
    | inr i =>
        exact ⟨AppendixA2.tailYZFamily y₅ z₅ y₆ z₇ (Sum.inr i),
          ⟨Sum.inr i, rfl⟩, rfl⟩

/--
Any vector of the `Y`-tail span `Span(y₅, y₆)` is the first coordinate of some element of the
span of the tail family in `Y × Z`.
-/
theorem exists_z_of_mem_span_AppendixA2.tailYZFamily_fst
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    {y : Y} (hy : y ∈ Submodule.span R (Set.range (Sum.elim y₅ y₆))) :
    ∃ z : Z, (y, z) ∈
      Submodule.span R (Set.range (AppendixA2.tailYZFamily y₅ z₅ y₆ z₇)) := by
  have hymap :
      y ∈
        (Submodule.span R
          (Set.range (AppendixA2.tailYZFamily y₅ z₅ y₆ z₇))).map
          (LinearMap.fst R Y Z) := by
    rw [map_span_AppendixA2.tailYZFamily_fst y₅ z₅ y₆ z₇]
    exact hy
  rcases hymap with ⟨p, hp, hpY⟩
  rcases p with ⟨y', z⟩
  simp at hpY
  subst y'
  exact ⟨z, hp⟩

/--
Any vector of the `Z`-tail span `Span(z₅, z₇)` is the second coordinate of some element of the
span of the tail family in `Y × Z`.
-/
theorem exists_y_of_mem_span_AppendixA2.tailYZFamily_snd
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    {z : Z} (hz : z ∈ Submodule.span R (Set.range (Sum.elim z₅ z₇))) :
    ∃ y : Y, (y, z) ∈
      Submodule.span R (Set.range (AppendixA2.tailYZFamily y₅ z₅ y₆ z₇)) := by
  have hzmap :
      z ∈
        (Submodule.span R
          (Set.range (AppendixA2.tailYZFamily y₅ z₅ y₆ z₇))).map
          (LinearMap.snd R Y Z) := by
    rw [map_span_AppendixA2.tailYZFamily_snd y₅ z₅ y₆ z₇]
    exact hz
  rcases hzmap with ⟨p, hp, hpZ⟩
  rcases p with ⟨y, z'⟩
  simp at hpZ
  subst z'
  exact ⟨y, hp⟩

/-- The full seven-block span projects onto exactly the `A₁` through `A₄` `A` span. -/
theorem map_span_AppendixA2.sevenBlockFamily_threeWayA
    {ι₁ : Type y₁} {ι₂ : Type y₂} {ι₃ : Type y₃} {ι₄ : Type y₄}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y)
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z) :
    (Submodule.span R
        (Set.range
          (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
            z₇))).map
        (threeWayA (R := R) (A := A) (Y := Y) (Z := Z)) =
      Submodule.span R (Set.range (AppendixA2.aFamily a₁ a₂ a₃ a₄)) := by
  rw [Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨v, ⟨s, rfl⟩, rfl⟩
    cases s with
    | inl s =>
        refine Submodule.subset_span ?_
        refine ⟨s, ?_⟩
        cases s with
        | inl s =>
            cases s with
            | inl s =>
                cases s <;> rfl
            | inr _ =>
                rfl
        | inr _ =>
            rfl
    | inr s =>
        cases s with
        | inl s =>
            cases s <;> simp [AppendixA2.sevenBlockFamily,
              AppendixA2.tailFamily, threeWayA]
        | inr _ =>
            simp [AppendixA2.sevenBlockFamily, AppendixA2.tailFamily, threeWayA]
  · rw [Submodule.span_le]
    rintro x ⟨s, rfl⟩
    refine Submodule.subset_span ?_
    refine ⟨AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇
        (Sum.inl s), ⟨Sum.inl s, rfl⟩, ?_⟩
    cases s with
    | inl s =>
        cases s with
        | inl s =>
            cases s <;> rfl
        | inr _ =>
            rfl
    | inr _ =>
        rfl

/--
The `Y` coordinates `y₁, y₂, y₅, y₆` of the Lemma A.2 blocks all lie in the `Y`
projection of the full seven-block span.  This is one-sided because the
`A₄` block may contribute additional `σ₄` terms to the `Y` projection.
-/
theorem span_AppendixA2.yFamily_le_map_span_sevenBlock_threeWayY
    {ι₁ : Type y₁} {ι₂ : Type y₂} {ι₃ : Type y₃} {ι₄ : Type y₄}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y)
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z) :
    Submodule.span R (Set.range (AppendixA2.yFamily y₁ y₂ y₅ y₆)) ≤
      (Submodule.span R
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇))).map
          (threeWayY (R := R) (A := A) (Y := Y) (Z := Z)) := by
  rw [Submodule.map_span]
  rw [Submodule.span_le]
  rintro x ⟨s, rfl⟩
  refine Submodule.subset_span ?_
  cases s with
  | inl s =>
      cases s with
      | inl s =>
          cases s with
          | inl i =>
              refine ⟨AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄
                  y₅ z₅ y₆ z₇ (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))),
                ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl i))), rfl⟩, rfl⟩
          | inr i =>
              refine ⟨AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄
                  y₅ z₅ y₆ z₇ (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))),
                ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr i))), rfl⟩, rfl⟩
      | inr i =>
          refine ⟨AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄
              y₅ z₅ y₆ z₇ (Sum.inr (Sum.inl (Sum.inl i))),
            ⟨Sum.inr (Sum.inl (Sum.inl i)), rfl⟩, rfl⟩
  | inr i =>
      refine ⟨AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇
          (Sum.inr (Sum.inl (Sum.inr i))), ⟨Sum.inr (Sum.inl (Sum.inr i)), rfl⟩, rfl⟩

/--
The `Y` projection in Lemma A.2.

In the paper's seven-block normal form the `A₄` correction terms are not arbitrary: they are
linear combinations of the `Y` coordinates of the `A₁` and `A₅` blocks. Under that hypothesis,
the `Y` projection of the full seven-block span is exactly the span of `y₁, y₂, y₅, y₆`.
-/
theorem map_span_AppendixA2.sevenBlockFamily_threeWayY_of_sigma_mem
    {ι₁ : Type y₁} {ι₂ : Type y₂} {ι₃ : Type y₃} {ι₄ : Type y₄}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y)
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    (hσ : ∀ i,
      σ₄ i ∈ Submodule.span R (Set.range (Sum.elim y₁ y₅))) :
    (Submodule.span R
        (Set.range
          (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
            z₇))).map
        (threeWayY (R := R) (A := A) (Y := Y) (Z := Z)) =
      Submodule.span R (Set.range (AppendixA2.yFamily y₁ y₂ y₅ y₆)) := by
  let Yspan := Submodule.span R (Set.range (AppendixA2.yFamily y₁ y₂ y₅ y₆))
  have hsmall :
      Submodule.span R (Set.range (Sum.elim y₁ y₅)) ≤ Yspan := by
    rw [Submodule.span_le]
    rintro x ⟨s, rfl⟩
    refine Submodule.subset_span ?_
    cases s with
    | inl i =>
        refine ⟨Sum.inl (Sum.inl (Sum.inl i)), rfl⟩
    | inr i =>
        refine ⟨Sum.inl (Sum.inr i), rfl⟩
  apply le_antisymm
  · rw [Submodule.map_span]
    rw [Submodule.span_le]
    rintro x ⟨v, ⟨s, rfl⟩, rfl⟩
    cases s with
    | inl s =>
        cases s with
        | inl s =>
            cases s with
            | inl s =>
                cases s with
                | inl i =>
                    exact Submodule.subset_span ⟨Sum.inl (Sum.inl (Sum.inl i)), rfl⟩
                | inr i =>
                    exact Submodule.subset_span ⟨Sum.inl (Sum.inl (Sum.inr i)), rfl⟩
            | inr _ =>
                simp [AppendixA2.sevenBlockFamily, AppendixA2.leftFamily,
                  threeWayY]
        | inr i =>
            exact hsmall (hσ i)
    | inr s =>
        cases s with
        | inl s =>
            cases s with
            | inl i =>
                exact Submodule.subset_span ⟨Sum.inl (Sum.inr i), rfl⟩
            | inr i =>
                exact Submodule.subset_span ⟨Sum.inr i, rfl⟩
        | inr _ =>
            simp [AppendixA2.sevenBlockFamily, AppendixA2.tailFamily, threeWayY]
  · exact span_AppendixA2.yFamily_le_map_span_sevenBlock_threeWayY
      a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇

/-- The full seven-block span projects onto exactly the span of the `Z` coordinates
`z₁, z₃, z₅, z₇`. -/
theorem map_span_AppendixA2.sevenBlockFamily_threeWayZ
    {ι₁ : Type y₁} {ι₂ : Type y₂} {ι₃ : Type y₃} {ι₄ : Type y₄}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y)
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z) :
    (Submodule.span R
        (Set.range
          (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
            z₇))).map
        (threeWayZ (R := R) (A := A) (Y := Y) (Z := Z)) =
      Submodule.span R (Set.range (AppendixA2.zFamily z₁ z₃ z₅ z₇)) := by
  rw [Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨v, ⟨s, rfl⟩, rfl⟩
    cases s with
    | inl s =>
        cases s with
        | inl s =>
            cases s with
            | inl s =>
                cases s with
                | inl i =>
                    exact Submodule.subset_span ⟨Sum.inl (Sum.inl (Sum.inl i)), rfl⟩
                | inr _ =>
                    simp [AppendixA2.sevenBlockFamily,
                      AppendixA2.leftFamily, threeWayZ]
            | inr i =>
                exact Submodule.subset_span ⟨Sum.inl (Sum.inl (Sum.inr i)), rfl⟩
        | inr _ =>
            simp [AppendixA2.sevenBlockFamily, AppendixA2.leftFamily, threeWayZ]
    | inr s =>
        cases s with
        | inl s =>
            cases s with
            | inl i =>
                exact Submodule.subset_span ⟨Sum.inl (Sum.inr i), rfl⟩
            | inr _ =>
                simp [AppendixA2.sevenBlockFamily, AppendixA2.tailFamily, threeWayZ]
        | inr i =>
            exact Submodule.subset_span ⟨Sum.inr i, rfl⟩
  · rw [Submodule.span_le]
    rintro x ⟨s, rfl⟩
    refine Submodule.subset_span ?_
    cases s with
    | inl s =>
        cases s with
        | inl s =>
            cases s with
            | inl i =>
                refine ⟨AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄
                    y₅ z₅ y₆ z₇ (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))),
                  ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl i))), rfl⟩, rfl⟩
            | inr i =>
                refine ⟨AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄
                    y₅ z₅ y₆ z₇ (Sum.inl (Sum.inl (Sum.inr i))),
                  ⟨Sum.inl (Sum.inl (Sum.inr i)), rfl⟩, rfl⟩
        | inr i =>
            refine ⟨AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄
                y₅ z₅ y₆ z₇ (Sum.inr (Sum.inl (Sum.inl i))),
              ⟨Sum.inr (Sum.inl (Sum.inl i)), rfl⟩, rfl⟩
    | inr i =>
        refine ⟨AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇
            (Sum.inr (Sum.inr i)), ⟨Sum.inr (Sum.inr i), rfl⟩, rfl⟩

/-- The `A₁` through `A₄` blocks are independent if their `A` coordinates are. -/
theorem AppendixA2.leftFamily_linearIndependent
    {ι₁ : Type y₁} {ι₂ : Type y₂} {ι₃ : Type y₃} {ι₄ : Type y₄}
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y)
    (hA : LinearIndependent R (AppendixA2.aFamily a₁ a₂ a₃ a₄)) :
    LinearIndependent R (AppendixA2.leftFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄) := by
  have hproj :
      LinearIndependent R
        (threeWayA (R := R) (A := A) (Y := Y) (Z := Z) ∘
          AppendixA2.leftFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄) := by
    have hfun :
        threeWayA (R := R) (A := A) (Y := Y) (Z := Z) ∘
            AppendixA2.leftFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ =
          AppendixA2.aFamily a₁ a₂ a₃ a₄ := by
      funext s
      cases s with
      | inl s =>
          cases s with
          | inl s =>
              cases s <;> rfl
          | inr i =>
              rfl
      | inr i =>
          rfl
    rw [hfun]
    exact hA
  exact LinearIndependent.of_comp (threeWayA (R := R) (A := A) (Y := Y) (Z := Z)) hproj

/-- If `(y₅, y₆)` and `z₇` are linearly independent, the `A₅` through `A₇` tail family is
linearly independent in `Y × Z`. -/
theorem AppendixA2.tailYZFamily_linearIndependent
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    (hY : LinearIndependent R (Sum.elim y₅ y₆))
    (hZ : LinearIndependent R z₇) :
    LinearIndependent R (AppendixA2.tailYZFamily y₅ z₅ y₆ z₇) := by
  let left : ι₅ ⊕ ι₆ → Y × Z :=
    Sum.elim (fun i => (y₅ i, z₅ i)) (fun i => (y₆ i, 0))
  let right : ι₇ → Y × Z := fun i => (0, z₇ i)
  have hleftProj :
      LinearIndependent R ((LinearMap.fst R Y Z) ∘ left) := by
    have hfun : (LinearMap.fst R Y Z) ∘ left = Sum.elim y₅ y₆ := by
      funext s
      cases s <;> rfl
    rw [hfun]
    exact hY
  have hleft : LinearIndependent R left :=
    LinearIndependent.of_comp (LinearMap.fst R Y Z) hleftProj
  have hrightProj :
      LinearIndependent R ((LinearMap.snd R Y Z) ∘ right) := by
    simpa [right, Function.comp_def] using hZ
  have hright : LinearIndependent R right :=
    LinearIndependent.of_comp (LinearMap.snd R Y Z) hrightProj
  have hright_le :
      Submodule.span R (Set.range right) ≤ LinearMap.ker (LinearMap.fst R Y Z) := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    simp [right]
  have hdis :
      Disjoint (Submodule.span R (Set.range left)) (Submodule.span R (Set.range right)) :=
    Disjoint.mono_right hright_le (Submodule.range_ker_disjoint hleftProj)
  have hsum : LinearIndependent R (Sum.elim left right) :=
    LinearIndependent.sum_type hleft hright hdis
  simpa [AppendixA2.tailYZFamily, left, right] using hsum

/-- If `(y₅, y₆)` and `z₇` are linearly independent, the `A₅` through `A₇` tail family is
linearly independent in the three-way product. -/
theorem AppendixA2.tailFamily_linearIndependent
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    (hY : LinearIndependent R (Sum.elim y₅ y₆))
    (hZ : LinearIndependent R z₇) :
    LinearIndependent R (AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇) := by
  have hproj :
      LinearIndependent R
        (threeWayYZ (R := R) (A := A) (Y := Y) (Z := Z) ∘
          AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇) := by
    have hfun :
        threeWayYZ (R := R) (A := A) (Y := Y) (Z := Z) ∘
            AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇ =
          AppendixA2.tailYZFamily y₅ z₅ y₆ z₇ := by
      funext s
      cases s with
      | inl s =>
          cases s <;> rfl
      | inr i =>
          rfl
    rw [hfun]
    exact AppendixA2.tailYZFamily_linearIndependent y₅ z₅ y₆ z₇ hY hZ
  exact LinearIndependent.of_comp (threeWayYZ (R := R) (A := A) (Y := Y) (Z := Z))
    hproj

/--
The `Y`-coordinate family `y₁, y₂, y₅, y₆` of Lemma A.2 is linearly independent when
`(y₅, y₆)` is, and `(y₁, y₂)` is independent modulo the span of `(y₅, y₆)`.
-/
theorem AppendixA2.yFamily_linearIndependent_of_quotient_span
    {ι₁ : Type y₁} {ι₂ : Type y₂} {ι₅ : Type y₅} {ι₆ : Type y₆}
    (y₁ : ι₁ → Y) (y₂ : ι₂ → Y) (y₅ : ι₅ → Y) (y₆ : ι₆ → Y)
    (hTail : LinearIndependent R (Sum.elim y₅ y₆))
    (hQuot :
      LinearIndependent R
        ((Submodule.span R (Set.range (Sum.elim y₅ y₆))).mkQ ∘
          Sum.elim y₁ y₂)) :
    LinearIndependent R (AppendixA2.yFamily y₁ y₂ y₅ y₆) := by
  let newY : ι₁ ⊕ ι₂ → Y := Sum.elim y₁ y₂
  let tailY : ι₅ ⊕ ι₆ → Y := Sum.elim y₅ y₆
  have htwo : LinearIndependent R (Sum.elim newY tailY) :=
    linearIndependent_sum_elim_of_quotient_span_right tailY newY
      (by simpa [tailY] using hTail)
      (by simpa [newY, tailY, Function.comp_def] using hQuot)
  let e : (((ι₁ ⊕ ι₂) ⊕ ι₅) ⊕ ι₆) ≃ ((ι₁ ⊕ ι₂) ⊕ (ι₅ ⊕ ι₆)) :=
    Equiv.sumAssoc (ι₁ ⊕ ι₂) ι₅ ι₆
  have hcomp := htwo.comp e e.injective
  have hfun :
      (Sum.elim newY tailY) ∘ e = AppendixA2.yFamily y₁ y₂ y₅ y₆ := by
    funext s
    cases s with
    | inl s =>
        cases s with
        | inl s =>
            cases s <;> rfl
        | inr i =>
            rfl
    | inr i =>
        rfl
  rw [hfun] at hcomp
  exact hcomp


end Grassmann.Pseudorandom
