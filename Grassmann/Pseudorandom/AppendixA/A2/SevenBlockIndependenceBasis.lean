import Grassmann.Pseudorandom.AppendixA.A2.SevenBlockSpanMaps

/-!
# Lemma A.2: independence and span basis of the seven-block family

Part of Lemma A.2 (Appendix A) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006): the basis `A₁ ∪ … ∪ A₇` of `W ⊆ A ⊕ Y ⊕ Z`, with
`A₁ = {a_i + y_j + z_k}`, `A₂ = {a_i + y_j}`, `A₃ = {a_i + z_k}`, `A₄ = {a_i + σ}`,
`A₅ = {y_j + z_k}`, `A₆ = {y_j}`, `A₇ = {z_k}`, which §5.3 uses for `rowspan(M₄)`. The *tail*
blocks are `A₅, A₆, A₇`; their `Y` and `Z` coordinates are chosen first, and the remaining
coordinates are controlled modulo their spans.

The file proves independence of the `y`- and `z`-coordinate families from independence modulo
the tail spans, linear independence of the seven-block family (also in componentwise form), the
basis of its span and its finrank, and the existence theorem over a finite index type.
-/

noncomputable section

namespace Grassmann.Pseudorandom

universe u v w x y₁ y₂ y₃ y₄ y₅ y₆ y₇

variable {R : Type u} {A : Type v} {Y : Type w} {Z : Type x}
variable [Ring R] [AddCommGroup A] [AddCommGroup Y] [AddCommGroup Z]
variable [Module R A] [Module R Y] [Module R Z]

/--
The Lemma A.2 `Z`-coordinate family `z₁, z₃, z₅, z₇` is linearly independent when `z₅, z₇`
are, and the new coordinates `z₁, z₃` are independent modulo the `A₅`/`A₇` `Z` span.
-/
theorem AppendixA2.zFamily_linearIndependent_of_quotient_span
    {ι₁ : Type y₁} {ι₃ : Type y₃} {ι₅ : Type y₅} {ι₇ : Type y₇}
    (z₁ : ι₁ → Z) (z₃ : ι₃ → Z) (z₅ : ι₅ → Z) (z₇ : ι₇ → Z)
    (hTail : LinearIndependent R (Sum.elim z₅ z₇))
    (hQuot :
      LinearIndependent R
        ((Submodule.span R (Set.range (Sum.elim z₅ z₇))).mkQ ∘
          Sum.elim z₁ z₃)) :
    LinearIndependent R (AppendixA2.zFamily z₁ z₃ z₅ z₇) := by
  let newZ : ι₁ ⊕ ι₃ → Z := Sum.elim z₁ z₃
  let tailZ : ι₅ ⊕ ι₇ → Z := Sum.elim z₅ z₇
  have htwo : LinearIndependent R (Sum.elim newZ tailZ) :=
    linearIndependent_sum_elim_of_quotient_span_right tailZ newZ
      (by simpa [tailZ] using hTail)
      (by simpa [newZ, tailZ, Function.comp_def] using hQuot)
  let e : (((ι₁ ⊕ ι₃) ⊕ ι₅) ⊕ ι₇) ≃ ((ι₁ ⊕ ι₃) ⊕ (ι₅ ⊕ ι₇)) :=
    Equiv.sumAssoc (ι₁ ⊕ ι₃) ι₅ ι₇
  have hcomp := htwo.comp e e.injective
  have hfun :
      (Sum.elim newZ tailZ) ∘ e = AppendixA2.zFamily z₁ z₃ z₅ z₇ := by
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

/--
The Lemma A.2 `Y`-coordinate family `y₁, y₂, y₅, y₆` is linearly independent if `y₅, y₆` are and
the two new blocks have the given independent quotient coordinates modulo the `A₅`/`A₆` tail
span. This form is stable under replacing representatives by congruent ones modulo the tail.
-/
theorem AppendixA2.yFamily_linearIndependent_of_quotient_eq
    {ι₁ : Type y₁} {ι₂ : Type y₂} {ι₅ : Type y₅} {ι₆ : Type y₆}
    (y₁ : ι₁ → Y) (y₂ : ι₂ → Y) (y₅ : ι₅ → Y) (y₆ : ι₆ → Y)
    (qy₁ : ι₁ → Y ⧸ Submodule.span R (Set.range (Sum.elim y₅ y₆)))
    (qy₂ : ι₂ → Y ⧸ Submodule.span R (Set.range (Sum.elim y₅ y₆)))
    (hTail : LinearIndependent R (Sum.elim y₅ y₆))
    (hQuot : LinearIndependent R (Sum.elim qy₁ qy₂))
    (hy₁ : ∀ i,
      (Submodule.span R (Set.range (Sum.elim y₅ y₆))).mkQ (y₁ i) = qy₁ i)
    (hy₂ : ∀ i,
      (Submodule.span R (Set.range (Sum.elim y₅ y₆))).mkQ (y₂ i) = qy₂ i) :
    LinearIndependent R (AppendixA2.yFamily y₁ y₂ y₅ y₆) := by
  let Ytail : Submodule R Y := Submodule.span R (Set.range (Sum.elim y₅ y₆))
  have hfun : Ytail.mkQ ∘ Sum.elim y₁ y₂ = Sum.elim qy₁ qy₂ := by
    funext s
    cases s with
    | inl i =>
        exact hy₁ i
    | inr i =>
        exact hy₂ i
  refine AppendixA2.yFamily_linearIndependent_of_quotient_span
    (R := R) (Y := Y) y₁ y₂ y₅ y₆ hTail ?_
  change LinearIndependent R (Ytail.mkQ ∘ Sum.elim y₁ y₂)
  rw [hfun]
  exact hQuot

/--
The Lemma A.2 `Z`-coordinate family `z₁, z₃, z₅, z₇` is linearly independent if `z₅, z₇` are
and the two new blocks have the given independent quotient coordinates modulo the `A₅`/`A₇`
tail span. This is the `Z`-coordinate analogue of
`AppendixA2.yFamily_linearIndependent_of_quotient_eq`.
-/
theorem AppendixA2.zFamily_linearIndependent_of_quotient_eq
    {ι₁ : Type y₁} {ι₃ : Type y₃} {ι₅ : Type y₅} {ι₇ : Type y₇}
    (z₁ : ι₁ → Z) (z₃ : ι₃ → Z) (z₅ : ι₅ → Z) (z₇ : ι₇ → Z)
    (qz₁ : ι₁ → Z ⧸ Submodule.span R (Set.range (Sum.elim z₅ z₇)))
    (qz₃ : ι₃ → Z ⧸ Submodule.span R (Set.range (Sum.elim z₅ z₇)))
    (hTail : LinearIndependent R (Sum.elim z₅ z₇))
    (hQuot : LinearIndependent R (Sum.elim qz₁ qz₃))
    (hz₁ : ∀ i,
      (Submodule.span R (Set.range (Sum.elim z₅ z₇))).mkQ (z₁ i) = qz₁ i)
    (hz₃ : ∀ i,
      (Submodule.span R (Set.range (Sum.elim z₅ z₇))).mkQ (z₃ i) = qz₃ i) :
    LinearIndependent R (AppendixA2.zFamily z₁ z₃ z₅ z₇) := by
  let Ztail : Submodule R Z := Submodule.span R (Set.range (Sum.elim z₅ z₇))
  have hfun : Ztail.mkQ ∘ Sum.elim z₁ z₃ = Sum.elim qz₁ qz₃ := by
    funext s
    cases s with
    | inl i =>
        exact hz₁ i
    | inr i =>
        exact hz₃ i
  refine AppendixA2.zFamily_linearIndependent_of_quotient_span
    (R := R) (Z := Z) z₁ z₃ z₅ z₇ hTail ?_
  change LinearIndependent R (Ztail.mkQ ∘ Sum.elim z₁ z₃)
  rw [hfun]
  exact hQuot

/--
Linear independence of the displayed seven-block family of Lemma A.2, from independence of the
`A`-coordinate family, of the `A₅`/`A₆` `Y` tail and of the `A₇` `Z` tail.  The `σ₄` terms are
arbitrary because the `A₄` coefficients are already forced to vanish by the `A`-coordinate
projection.
-/
theorem AppendixA2.sevenBlockFamily_linearIndependent
    {ι₁ : Type y₁} {ι₂ : Type y₂} {ι₃ : Type y₃} {ι₄ : Type y₄}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y)
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    (hA : LinearIndependent R (AppendixA2.aFamily a₁ a₂ a₃ a₄))
    (hY : LinearIndependent R (Sum.elim y₅ y₆))
    (hZ : LinearIndependent R z₇) :
    LinearIndependent R
      (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇) := by
  let left := AppendixA2.leftFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄
  let tail := AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇
  have hleft : LinearIndependent R left :=
    AppendixA2.leftFamily_linearIndependent a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ hA
  have htail : LinearIndependent R tail :=
    AppendixA2.tailFamily_linearIndependent (A := A) y₅ z₅ y₆ z₇ hY hZ
  have hleftProj :
      LinearIndependent R
        (threeWayA (R := R) (A := A) (Y := Y) (Z := Z) ∘ left) := by
    have hfun :
        threeWayA (R := R) (A := A) (Y := Y) (Z := Z) ∘ left =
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
  have htail_le :
      Submodule.span R (Set.range tail) ≤
        LinearMap.ker (threeWayA (R := R) (A := A) (Y := Y) (Z := Z)) := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    cases i with
    | inl s =>
        cases s <;> simp [tail, AppendixA2.tailFamily, threeWayA]
    | inr i =>
        simp [tail, AppendixA2.tailFamily, threeWayA]
  have hdis :
      Disjoint (Submodule.span R (Set.range left)) (Submodule.span R (Set.range tail)) :=
    Disjoint.mono_right htail_le (Submodule.range_ker_disjoint hleftProj)
  have hsum : LinearIndependent R (Sum.elim left tail) :=
    LinearIndependent.sum_type hleft htail hdis
  simpa [AppendixA2.sevenBlockFamily, left, tail] using hsum

/--
Lemma A.2, independence part: if the component `a`, `y`, and `z` variables used by the seven
blocks are linearly independent in their respective coordinate spaces, then the displayed
seven-block family is linearly independent.
-/
theorem AppendixA2.sevenBlockFamily_linearIndependent_of_components
    {ι₁ : Type y₁} {ι₂ : Type y₂} {ι₃ : Type y₃} {ι₄ : Type y₄}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y)
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    (hA : LinearIndependent R (AppendixA2.aFamily a₁ a₂ a₃ a₄))
    (hYall : LinearIndependent R (AppendixA2.yFamily y₁ y₂ y₅ y₆))
    (hZall : LinearIndependent R (AppendixA2.zFamily z₁ z₃ z₅ z₇)) :
    LinearIndependent R
      (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇) := by
  let yTailEmbed : ι₅ ⊕ ι₆ → ((ι₁ ⊕ ι₂) ⊕ ι₅) ⊕ ι₆ :=
    Sum.elim (fun i => Sum.inl (Sum.inr i)) (fun i => Sum.inr i)
  have hyTailEmbed_inj : Function.Injective yTailEmbed := by
    intro s t hst
    cases s with
    | inl i =>
        cases t with
        | inl j =>
            simp [yTailEmbed] at hst
            exact congrArg Sum.inl hst
        | inr j =>
            simp [yTailEmbed] at hst
    | inr i =>
        cases t with
        | inl j =>
            simp [yTailEmbed] at hst
        | inr j =>
            simp [yTailEmbed] at hst
            exact congrArg Sum.inr hst
  have hY : LinearIndependent R (Sum.elim y₅ y₆) := by
    have hsub := hYall.comp yTailEmbed hyTailEmbed_inj
    have hfun : AppendixA2.yFamily y₁ y₂ y₅ y₆ ∘ yTailEmbed = Sum.elim y₅ y₆ := by
      funext s
      cases s <;> rfl
    rw [hfun] at hsub
    exact hsub
  let zTailEmbed : ι₇ → ((ι₁ ⊕ ι₃) ⊕ ι₅) ⊕ ι₇ := fun i => Sum.inr i
  have hzTailEmbed_inj : Function.Injective zTailEmbed := by
    intro i j hij
    exact Sum.inr.inj hij
  have hZ : LinearIndependent R z₇ := by
    have hsub := hZall.comp zTailEmbed hzTailEmbed_inj
    have hfun : AppendixA2.zFamily z₁ z₃ z₅ z₇ ∘ zTailEmbed = z₇ := by
      rfl
    rw [hfun] at hsub
    exact hsub
  exact AppendixA2.sevenBlockFamily_linearIndependent
    a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ hA hY hZ

/--
Lemma A.2, basis part: the basis of the span of the displayed seven-block family.

Once the component `A`, `Y`, and `Z` families are independent, the seven
displayed vectors form a basis of their own span in the three-way product.
-/
noncomputable def AppendixA2.sevenBlockSpanBasis
    {ι₁ : Type y₁} {ι₂ : Type y₂} {ι₃ : Type y₃} {ι₄ : Type y₄}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y)
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    (hA : LinearIndependent R (AppendixA2.aFamily a₁ a₂ a₃ a₄))
    (hYall : LinearIndependent R (AppendixA2.yFamily y₁ y₂ y₅ y₆))
    (hZall : LinearIndependent R (AppendixA2.zFamily z₁ z₃ z₅ z₇)) :
    Module.Basis (AppendixA2.SevenBlockIndex ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇) R
      (Submodule.span R
        (Set.range
          (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
            z₇))) := by
  let family : AppendixA2.SevenBlockIndex ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ →
      ThreeWayProduct A Y Z :=
    AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇
  let S : Submodule R (ThreeWayProduct A Y Z) := Submodule.span R (Set.range family)
  let basisFamily : AppendixA2.SevenBlockIndex ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ → S :=
    fun i => ⟨family i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hliAmbient : LinearIndependent R family :=
    AppendixA2.sevenBlockFamily_linearIndependent_of_components
      a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ hA hYall hZall
  have hli : LinearIndependent R basisFamily := by
    apply LinearIndependent.of_comp S.subtype
    simpa [family, basisFamily, Function.comp_def] using hliAmbient
  have hspan : Submodule.span R (Set.range basisFamily) = ⊤ := by
    let spanSub : Submodule R S := Submodule.span R (Set.range basisFamily)
    change spanSub = ⊤
    have hmap : spanSub.map S.subtype = S := by
      calc
        spanSub.map S.subtype =
            Submodule.span R (Set.range family) := by
              rw [Submodule.map_span]
              congr 1
              ext x
              constructor
              · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
                exact ⟨i, rfl⟩
              · rintro ⟨i, rfl⟩
                exact ⟨basisFamily i, ⟨i, rfl⟩, rfl⟩
        _ = S := rfl
    apply le_antisymm le_top
    intro x hx
    have hxmap : (x : ThreeWayProduct A Y Z) ∈ spanSub.map S.subtype := by
      rw [hmap]
      exact x.2
    rcases hxmap with ⟨y, hy, hxy⟩
    have hyx : y = x := Subtype.ext hxy
    simpa [spanSub, hyx] using hy
  exact Module.Basis.mk hli (by rw [hspan])

/--
Finite-rank form of the Lemma A.2 seven-block basis: the span of
the displayed family has dimension equal to the total number of displayed
vectors.
-/
theorem AppendixA2.sevenBlockSpan_finrank_eq
    {ι₁ : Type y₁} {ι₂ : Type y₂} {ι₃ : Type y₃} {ι₄ : Type y₄}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    [Fintype ι₅] [Fintype ι₆] [Fintype ι₇] [StrongRankCondition R]
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y)
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    (hA : LinearIndependent R (AppendixA2.aFamily a₁ a₂ a₃ a₄))
    (hYall : LinearIndependent R (AppendixA2.yFamily y₁ y₂ y₅ y₆))
    (hZall : LinearIndependent R (AppendixA2.zFamily z₁ z₃ z₅ z₇)) :
    Module.finrank R
        (Submodule.span R
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇))) =
      Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃ + Fintype.card ι₄ +
        Fintype.card ι₅ + Fintype.card ι₆ + Fintype.card ι₇ := by
  let b :=
    AppendixA2.sevenBlockSpanBasis
      a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ hA hYall hZall
  calc
    Module.finrank R
        (Submodule.span R
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇))) =
        Fintype.card (AppendixA2.SevenBlockIndex ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇) := by
          exact Module.finrank_eq_card_basis b
    _ = Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃ + Fintype.card ι₄ +
        Fintype.card ι₅ + Fintype.card ι₆ + Fintype.card ι₇ := by
          simp [AppendixA2.SevenBlockIndex, Nat.add_assoc]

/--
Lemma A.2, reindexed by `Fin n₁, ..., Fin n₇`: data indexed by arbitrary finite types
(independent `A`, `Y`, `Z` families, `σ₄` in the span of the `A₁`/`A₅` `Y` coordinates, and a
seven-block family spanning `W`) yields the same data indexed by `Fin n₁, ..., Fin n₇`, which is
the form of the existence statement in the paper.
-/
theorem AppendixA2.exists_fin_sevenBlockFamily_of_fintype
    {ι₁ : Type y₁} {ι₂ : Type y₂} {ι₃ : Type y₃} {ι₄ : Type y₄}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    [Fintype ι₅] [Fintype ι₆] [Fintype ι₇]
    (W : Submodule R (ThreeWayProduct A Y Z))
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y)
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    (hA : LinearIndependent R (AppendixA2.aFamily a₁ a₂ a₃ a₄))
    (hYall : LinearIndependent R (AppendixA2.yFamily y₁ y₂ y₅ y₆))
    (hZall : LinearIndependent R (AppendixA2.zFamily z₁ z₃ z₅ z₇))
    (hσ : ∀ i, σ₄ i ∈ Submodule.span R (Set.range (Sum.elim y₁ y₅)))
    (hspan :
      Submodule.span R
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄
              y₅ z₅ y₆ z₇)) =
        W) :
    ∃ n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ,
      ∃ (a₁' : Fin n₁ → A) (y₁' : Fin n₁ → Y) (z₁' : Fin n₁ → Z),
      ∃ (a₂' : Fin n₂ → A) (y₂' : Fin n₂ → Y),
      ∃ (a₃' : Fin n₃ → A) (z₃' : Fin n₃ → Z),
      ∃ (a₄' : Fin n₄ → A) (σ₄' : Fin n₄ → Y),
      ∃ (y₅' : Fin n₅ → Y) (z₅' : Fin n₅ → Z),
      ∃ (y₆' : Fin n₆ → Y) (z₇' : Fin n₇ → Z),
        LinearIndependent R (AppendixA2.aFamily a₁' a₂' a₃' a₄') ∧
          LinearIndependent R (AppendixA2.yFamily y₁' y₂' y₅' y₆') ∧
            LinearIndependent R (AppendixA2.zFamily z₁' z₃' z₅' z₇') ∧
              (∀ i, σ₄' i ∈ Submodule.span R (Set.range (Sum.elim y₁' y₅'))) ∧
                Submodule.span R
                    (Set.range
                      (AppendixA2.sevenBlockFamily a₁' y₁' z₁' a₂' y₂' a₃' z₃'
                        a₄' σ₄' y₅' z₅' y₆' z₇')) =
                  W := by
  let n₁ := Fintype.card ι₁
  let n₂ := Fintype.card ι₂
  let n₃ := Fintype.card ι₃
  let n₄ := Fintype.card ι₄
  let n₅ := Fintype.card ι₅
  let n₆ := Fintype.card ι₆
  let n₇ := Fintype.card ι₇
  let e₁ : Fin n₁ ≃ ι₁ := (Fintype.equivFin ι₁).symm
  let e₂ : Fin n₂ ≃ ι₂ := (Fintype.equivFin ι₂).symm
  let e₃ : Fin n₃ ≃ ι₃ := (Fintype.equivFin ι₃).symm
  let e₄ : Fin n₄ ≃ ι₄ := (Fintype.equivFin ι₄).symm
  let e₅ : Fin n₅ ≃ ι₅ := (Fintype.equivFin ι₅).symm
  let e₆ : Fin n₆ ≃ ι₆ := (Fintype.equivFin ι₆).symm
  let e₇ : Fin n₇ ≃ ι₇ := (Fintype.equivFin ι₇).symm
  let a₁' : Fin n₁ → A := fun i => a₁ (e₁ i)
  let y₁' : Fin n₁ → Y := fun i => y₁ (e₁ i)
  let z₁' : Fin n₁ → Z := fun i => z₁ (e₁ i)
  let a₂' : Fin n₂ → A := fun i => a₂ (e₂ i)
  let y₂' : Fin n₂ → Y := fun i => y₂ (e₂ i)
  let a₃' : Fin n₃ → A := fun i => a₃ (e₃ i)
  let z₃' : Fin n₃ → Z := fun i => z₃ (e₃ i)
  let a₄' : Fin n₄ → A := fun i => a₄ (e₄ i)
  let σ₄' : Fin n₄ → Y := fun i => σ₄ (e₄ i)
  let y₅' : Fin n₅ → Y := fun i => y₅ (e₅ i)
  let z₅' : Fin n₅ → Z := fun i => z₅ (e₅ i)
  let y₆' : Fin n₆ → Y := fun i => y₆ (e₆ i)
  let z₇' : Fin n₇ → Z := fun i => z₇ (e₇ i)
  let eA :
      ((((Fin n₁ ⊕ Fin n₂) ⊕ Fin n₃) ⊕ Fin n₄) ≃
        (((ι₁ ⊕ ι₂) ⊕ ι₃) ⊕ ι₄)) :=
    Equiv.sumCongr (Equiv.sumCongr (Equiv.sumCongr e₁ e₂) e₃) e₄
  let eY :
      ((((Fin n₁ ⊕ Fin n₂) ⊕ Fin n₅) ⊕ Fin n₆) ≃
        (((ι₁ ⊕ ι₂) ⊕ ι₅) ⊕ ι₆)) :=
    Equiv.sumCongr (Equiv.sumCongr (Equiv.sumCongr e₁ e₂) e₅) e₆
  let eZ :
      ((((Fin n₁ ⊕ Fin n₃) ⊕ Fin n₅) ⊕ Fin n₇) ≃
        (((ι₁ ⊕ ι₃) ⊕ ι₅) ⊕ ι₇)) :=
    Equiv.sumCongr (Equiv.sumCongr (Equiv.sumCongr e₁ e₃) e₅) e₇
  let e15 : Fin n₁ ⊕ Fin n₅ ≃ ι₁ ⊕ ι₅ := Equiv.sumCongr e₁ e₅
  let eSeven :
      AppendixA2.SevenBlockIndex (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄)
          (Fin n₅) (Fin n₆) (Fin n₇) ≃
        AppendixA2.SevenBlockIndex ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ :=
    Equiv.sumCongr eA (Equiv.sumCongr (Equiv.sumCongr e₅ e₆) e₇)
  refine ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, a₁', y₁', z₁', a₂', y₂',
    a₃', z₃', a₄', σ₄', y₅', z₅', y₆', z₇', ?_, ?_, ?_, ?_, ?_⟩
  · have hfun :
        AppendixA2.aFamily a₁' a₂' a₃' a₄' =
          AppendixA2.aFamily a₁ a₂ a₃ a₄ ∘ eA := by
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
    exact hA.comp eA eA.injective
  · have hfun :
        AppendixA2.yFamily y₁' y₂' y₅' y₆' =
          AppendixA2.yFamily y₁ y₂ y₅ y₆ ∘ eY := by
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
    exact hYall.comp eY eY.injective
  · have hfun :
        AppendixA2.zFamily z₁' z₃' z₅' z₇' =
          AppendixA2.zFamily z₁ z₃ z₅ z₇ ∘ eZ := by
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
    exact hZall.comp eZ eZ.injective
  · intro i
    have hsmallFun : Sum.elim y₁' y₅' = Sum.elim y₁ y₅ ∘ e15 := by
      funext s
      cases s <;> rfl
    have hsmall :
        Submodule.span R (Set.range (Sum.elim y₁' y₅')) =
          Submodule.span R (Set.range (Sum.elim y₁ y₅)) := by
      congr 1
      ext y
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨e15 s, by rw [hsmallFun]; rfl⟩
      · rintro ⟨s, rfl⟩
        exact ⟨e15.symm s, by rw [hsmallFun, Function.comp_apply, e15.apply_symm_apply]⟩
    rw [hsmall]
    exact hσ (e₄ i)
  · have hfamily :
        AppendixA2.sevenBlockFamily a₁' y₁' z₁' a₂' y₂' a₃' z₃'
            a₄' σ₄' y₅' z₅' y₆' z₇' =
          AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄
              y₅ z₅ y₆ z₇ ∘ eSeven := by
      funext s
      cases s with
      | inl s =>
          cases s with
          | inl s =>
              cases s with
              | inl s =>
                  cases s <;> rfl
              | inr i =>
                  rfl
          | inr i =>
              rfl
      | inr s =>
          cases s with
          | inl s =>
              cases s <;> rfl
          | inr i =>
              rfl
    have hrange :
        Set.range
            (AppendixA2.sevenBlockFamily a₁' y₁' z₁' a₂' y₂' a₃' z₃' a₄' σ₄'
              y₅' z₅' y₆' z₇') =
          Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄
              y₅ z₅ y₆ z₇) := by
      ext x
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨eSeven s, by rw [hfamily]; rfl⟩
      · rintro ⟨s, rfl⟩
        exact ⟨eSeven.symm s, by rw [hfamily, Function.comp_apply, eSeven.apply_symm_apply]⟩
    rw [hrange]
    exact hspan


end Grassmann.Pseudorandom
