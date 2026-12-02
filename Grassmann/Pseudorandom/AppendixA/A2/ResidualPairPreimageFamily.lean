import Grassmann.Pseudorandom.AppendixA.A2.ResidualPairMapKernel

/-!
# Lemma A.2: the residual pair preimage family

Part of the proof of Lemma A.2 (Appendix A) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006), the seven-block basis `A₁ ∪ … ∪ A₇` of
`W ⊆ A ⊕ Y ⊕ Z` that §5.3 uses for `rowspan(M₄)`. The residual pair map
`AppendixA2.residualPairMap` sends `d ∈ D` to `(f d, g d)` modulo the tail subspaces
`Ytail = Span(y₅, y₆)` and `Ztail = Span(z₅, z₇)`, the `Y` and `Z` coordinates of the families
`A₅ = {y_j + z_k}`, `A₆ = {y_j}`, `A₇ = {z_k}`. Its image has a finite Lemma A.1 split into
mixed, `Y`-only and `Z`-only blocks `(qy₅, qz₅), (qy₆, 0), (0, qz₇)`
(`AppendixA2.residualPairImage_exists_fin_tailYZFamily`). These blocks lift to a complement
`Cdom` of the kernel, and the lifts, collected in `AppendixA2.residualPairPreimageFamily`, form a
basis of `Cdom`. The file ends with a finite basis of the kernel
(`AppendixA2.residualPairMap_exists_fin_kernelBasis`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

universe u v w x y₁ y₂ y₃ y₄ y₅ y₆ y₇

variable {R : Type u} {A : Type v} {Y : Type w} {Z : Type x}
variable [Ring R] [AddCommGroup A] [AddCommGroup Y] [AddCommGroup Z]
variable [Module R A] [Module R Y] [Module R Z]

/--
Finite Lemma A.1 split of the residual image, for finite-dimensional `D`: there are finite
quotient families `qy₅, qz₅, qy₆, qz₇`, with `(qy₅, qy₆)` and `(qz₅, qz₇)` linearly independent,
whose blocks `(qy₅, qz₅), (qy₆, 0), (0, qz₇)` span the image of the residual pair map.
-/
theorem AppendixA2.residualPairImage_exists_fin_tailYZFamily
    {K : Type u} {D : Type y₁} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup D] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K D] [Module K Y₀] [Module K Z₀] [FiniteDimensional K D]
    (Ytail : Submodule K Y₀) (Ztail : Submodule K Z₀)
    (f : D →ₗ[K] Y₀) (g : D →ₗ[K] Z₀) :
    ∃ n₅ n₆ n₇ : ℕ,
      ∃ (qy₅ : Fin n₅ → Y₀ ⧸ Ytail) (qz₅ : Fin n₅ → Z₀ ⧸ Ztail)
        (qy₆ : Fin n₆ → Y₀ ⧸ Ytail) (qz₇ : Fin n₇ → Z₀ ⧸ Ztail),
        LinearIndependent K (Sum.elim qy₅ qy₆) ∧
          LinearIndependent K (Sum.elim qz₅ qz₇) ∧
            Submodule.span K
                (Set.range (AppendixA2.tailYZFamily qy₅ qz₅ qy₆ qz₇)) =
              AppendixA2.residualPairImage Ytail Ztail f g := by
  let C : Submodule K ((Y₀ ⧸ Ytail) × (Z₀ ⧸ Ztail)) :=
    AppendixA2.residualPairImage Ytail Ztail f g
  have : FiniteDimensional K C :=
    finiteDimensional_AppendixA2.residualPairImage_of_finite Ytail Ztail f g
  rcases AppendixA2.tailYZFamily_exists_productA1Split C with
    ⟨M, hM, _hPureDis, _hSup, hMInr, _hMInl, hTail⟩
  have : FiniteDimensional K M := Submodule.finiteDimensional_of_le hM
  have : FiniteDimensional K (productFstRange M) := by
    exact FiniteDimensional.of_surjective (productFstToRange M)
      (productFstToRange_surjective M)
  have : FiniteDimensional K (productPureLeftCoord C) :=
    finiteDimensional_productPureLeftCoord_of_finite C
  have : FiniteDimensional K (productPureRightCoord C) :=
    finiteDimensional_productPureRightCoord_of_finite C
  let n₅ := Module.finrank K (productFstRange M)
  let n₆ := Module.finrank K (productPureLeftCoord C)
  let n₇ := Module.finrank K (productPureRightCoord C)
  let m : Module.Basis (Fin n₅) K (productFstRange M) :=
    Module.finBasis K (productFstRange M)
  let u : Module.Basis (Fin n₆) K (productPureLeftCoord C) :=
    Module.finBasis K (productPureLeftCoord C)
  let v : Module.Basis (Fin n₇) K (productPureRightCoord C) :=
    Module.finBasis K (productPureRightCoord C)
  let qy₅ : Fin n₅ → Y₀ ⧸ Ytail := fun i => ((m i : productFstRange M) : Y₀ ⧸ Ytail)
  let qz₅ : Fin n₅ → Z₀ ⧸ Ztail := fun i => productFstRangeGraphMap M hMInr (m i)
  let qy₆ : Fin n₆ → Y₀ ⧸ Ytail := fun i =>
    ((u i : productPureLeftCoord C) : Y₀ ⧸ Ytail)
  let qz₇ : Fin n₇ → Z₀ ⧸ Ztail := fun i =>
    ((v i : productPureRightCoord C) : Z₀ ⧸ Ztail)
  have hTailData :
      LinearIndependent K (Sum.elim qy₅ qy₆) ∧
        LinearIndependent K (Sum.elim qz₅ qz₇) ∧
          Submodule.span K
              (Set.range (AppendixA2.tailYZFamily qy₅ qz₅ qy₆ qz₇)) =
            C := by
    simpa [qy₅, qz₅, qy₆, qz₇] using hTail u v m
  exact ⟨n₅, n₆, n₇, qy₅, qz₅, qy₆, qz₇, hTailData.1, hTailData.2.1,
    by simpa [C] using hTailData.2.2⟩

/--
If the residual pair map sends `Cdom` onto its image and the blocks
`(qy₅, qz₅), (qy₆, 0), (0, qz₇)` span that image, then each block vector has a preimage in
`Cdom`: there are `d₅, d₆, d₇` in `Cdom` mapping to `(qy₅ i, qz₅ i)`, `(qy₆ i, 0)` and
`(0, qz₇ i)` respectively.
-/
theorem AppendixA2.residualPairImage_tailYZFamily_lift_to_complement
    {K : Type u} {D : Type y₁} {Y₀ : Type w} {Z₀ : Type x}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    [DivisionRing K] [AddCommGroup D] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K D] [Module K Y₀] [Module K Z₀]
    (Ytail : Submodule K Y₀) (Ztail : Submodule K Z₀)
    (f : D →ₗ[K] Y₀) (g : D →ₗ[K] Z₀)
    (Cdom : Submodule K D)
    (hmap :
      Cdom.map (AppendixA2.residualPairMap Ytail Ztail f g) =
        AppendixA2.residualPairImage Ytail Ztail f g)
    (qy₅ : ι₅ → Y₀ ⧸ Ytail) (qz₅ : ι₅ → Z₀ ⧸ Ztail)
    (qy₆ : ι₆ → Y₀ ⧸ Ytail) (qz₇ : ι₇ → Z₀ ⧸ Ztail)
    (hspan :
      Submodule.span K
          (Set.range (AppendixA2.tailYZFamily qy₅ qz₅ qy₆ qz₇)) =
        AppendixA2.residualPairImage Ytail Ztail f g) :
    ∃ (d₅ : ι₅ → Cdom) (d₆ : ι₆ → Cdom) (d₇ : ι₇ → Cdom),
      (∀ i,
        AppendixA2.residualPairMap Ytail Ztail f g (d₅ i : D) =
          (qy₅ i, qz₅ i)) ∧
        (∀ i,
          AppendixA2.residualPairMap Ytail Ztail f g (d₆ i : D) =
            (qy₆ i, 0)) ∧
          (∀ i,
            AppendixA2.residualPairMap Ytail Ztail f g (d₇ i : D) =
              (0, qz₇ i)) := by
  let L := AppendixA2.residualPairMap Ytail Ztail f g
  have hex₅ : ∀ i, ∃ d : Cdom, L (d : D) = (qy₅ i, qz₅ i) := by
    intro i
    have hmem :
        (qy₅ i, qz₅ i) ∈
          AppendixA2.residualPairImage Ytail Ztail f g := by
      rw [← hspan]
      exact Submodule.subset_span ⟨Sum.inl (Sum.inl i), rfl⟩
    have hmemC : (qy₅ i, qz₅ i) ∈ Cdom.map L := by
      rw [hmap]
      exact hmem
    rcases hmemC with ⟨d, hdC, hd⟩
    exact ⟨⟨d, hdC⟩, hd⟩
  have hex₆ : ∀ i, ∃ d : Cdom, L (d : D) = (qy₆ i, 0) := by
    intro i
    have hmem :
        (qy₆ i, 0) ∈
          AppendixA2.residualPairImage Ytail Ztail f g := by
      rw [← hspan]
      exact Submodule.subset_span ⟨Sum.inl (Sum.inr i), rfl⟩
    have hmemC : (qy₆ i, 0) ∈ Cdom.map L := by
      rw [hmap]
      exact hmem
    rcases hmemC with ⟨d, hdC, hd⟩
    exact ⟨⟨d, hdC⟩, hd⟩
  have hex₇ : ∀ i, ∃ d : Cdom, L (d : D) = (0, qz₇ i) := by
    intro i
    have hmem :
        (0, qz₇ i) ∈
          AppendixA2.residualPairImage Ytail Ztail f g := by
      rw [← hspan]
      exact Submodule.subset_span ⟨Sum.inr i, rfl⟩
    have hmemC : (0, qz₇ i) ∈ Cdom.map L := by
      rw [hmap]
      exact hmem
    rcases hmemC with ⟨d, hdC, hd⟩
    exact ⟨⟨d, hdC⟩, hd⟩
  let d₅ : ι₅ → Cdom := fun i => Classical.choose (hex₅ i)
  let d₆ : ι₆ → Cdom := fun i => Classical.choose (hex₆ i)
  let d₇ : ι₇ → Cdom := fun i => Classical.choose (hex₇ i)
  refine ⟨d₅, d₆, d₇, ?_, ?_, ?_⟩
  · intro i
    exact Classical.choose_spec (hex₅ i)
  · intro i
    exact Classical.choose_spec (hex₆ i)
  · intro i
    exact Classical.choose_spec (hex₇ i)

/-- The concatenation of three families `d₅, d₆, d₇` in `Cdom`. In the proof of Lemma A.2 these
are preimages of the blocks of the Lemma A.1 split of the residual image. -/
def AppendixA2.residualPairPreimageFamily
    {K : Type u} {D : Type y₁}
    [Ring K] [AddCommGroup D] [Module K D]
    {Cdom : Submodule K D} {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (d₅ : ι₅ → Cdom) (d₆ : ι₆ → Cdom) (d₇ : ι₇ → Cdom) :
    ((ι₅ ⊕ ι₆) ⊕ ι₇) → Cdom :=
  Sum.elim (Sum.elim d₅ d₆) d₇

/--
If the kernel vectors `k` followed by the preimage family `d₅, d₆, d₇` are linearly independent
in the `A`-image of `C`, then their `A` coordinates, taken in the order `d₅, d₆, d₇, k` as the
blocks `a₁, a₂, a₃, a₄` of `AppendixA2.aFamily`, are linearly independent in `A`.
-/
theorem AppendixA2.aFamily_linearIndependent_of_aImage_preimageFamily
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    {ι₄ : Type y₄} {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (Ksub Cdom : Submodule K
      (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C))
    (k : ι₄ → Ksub) (d₅ : ι₅ → Cdom) (d₆ : ι₆ → Cdom) (d₇ : ι₇ → Cdom)
    (hLI :
      LinearIndependent K
        (Sum.elim
          (fun i => ((k i : Ksub) :
            threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C))
          (fun s : (ι₅ ⊕ ι₆) ⊕ ι₇ =>
            ((AppendixA2.residualPairPreimageFamily d₅ d₆ d₇ s : Cdom) :
              threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)))) :
    LinearIndependent K
      (AppendixA2.aFamily
        (fun i => (((d₅ i : Cdom) :
          threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C) : A₀))
        (fun i => (((d₆ i : Cdom) :
          threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C) : A₀))
        (fun i => (((d₇ i : Cdom) :
          threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C) : A₀))
        (fun i => (((k i : Ksub) :
          threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C) : A₀))) := by
  let Aimg : Submodule K A₀ :=
    threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C
  let a₁ : ι₅ → A₀ := fun i => (((d₅ i : Cdom) : Aimg) : A₀)
  let a₂ : ι₆ → A₀ := fun i => (((d₆ i : Cdom) : Aimg) : A₀)
  let a₃ : ι₇ → A₀ := fun i => (((d₇ i : Cdom) : Aimg) : A₀)
  let a₄ : ι₄ → A₀ := fun i => (((k i : Ksub) : Aimg) : A₀)
  let aRot : ι₄ ⊕ ((ι₅ ⊕ ι₆) ⊕ ι₇) → Aimg :=
    Sum.elim
      (fun i => ((k i : Ksub) : Aimg))
      (fun s : (ι₅ ⊕ ι₆) ⊕ ι₇ =>
        ((AppendixA2.residualPairPreimageFamily d₅ d₆ d₇ s : Cdom) : Aimg))
  have hAmbient : LinearIndependent K (fun s => ((aRot s : Aimg) : A₀)) :=
    linearIndependent_threeWayAImage_coe (K := K) (A₀ := A₀) (Y₀ := Y₀) (Z₀ := Z₀)
      C (a := aRot) (by simpa [Aimg, aRot] using hLI)
  have hRot :
      LinearIndependent K (Sum.elim a₄ (Sum.elim (Sum.elim a₁ a₂) a₃)) := by
    have hfun :
        (fun s => ((aRot s : Aimg) : A₀)) =
          Sum.elim a₄ (Sum.elim (Sum.elim a₁ a₂) a₃) := by
      funext s
      cases s with
      | inl i =>
          rfl
      | inr s =>
          cases s with
          | inl s =>
              cases s <;> rfl
          | inr i =>
              rfl
    rw [← hfun]
    exact hAmbient
  simpa [a₁, a₂, a₃, a₄] using
    AppendixA2.aFamily_linearIndependent_of_rotated
      (R := K) (A := A₀) a₁ a₂ a₃ a₄ hRot

/--
The lifts `d₅, d₆, d₇ ∈ Cdom` of the Lemma A.1 blocks of the residual image are linearly
independent.

The residual pair map sends the lifted families to the quotient tail family.
Since the quotient tail family is independent, the lifted family is independent
before applying the residual map.
-/
theorem AppendixA2.residualPairPreimageFamily_linearIndependent
    {K : Type u} {D : Type y₁} {Y₀ : Type w} {Z₀ : Type x}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    [DivisionRing K] [AddCommGroup D] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K D] [Module K Y₀] [Module K Z₀]
    (Ytail : Submodule K Y₀) (Ztail : Submodule K Z₀)
    (f : D →ₗ[K] Y₀) (g : D →ₗ[K] Z₀)
    (Cdom : Submodule K D)
    (qy₅ : ι₅ → Y₀ ⧸ Ytail) (qz₅ : ι₅ → Z₀ ⧸ Ztail)
    (qy₆ : ι₆ → Y₀ ⧸ Ytail) (qz₇ : ι₇ → Z₀ ⧸ Ztail)
    (hY : LinearIndependent K (Sum.elim qy₅ qy₆))
    (hZ : LinearIndependent K (Sum.elim qz₅ qz₇))
    (d₅ : ι₅ → Cdom) (d₆ : ι₆ → Cdom) (d₇ : ι₇ → Cdom)
    (hd₅ : ∀ i,
      AppendixA2.residualPairMap Ytail Ztail f g (d₅ i : D) =
        (qy₅ i, qz₅ i))
    (hd₆ : ∀ i,
      AppendixA2.residualPairMap Ytail Ztail f g (d₆ i : D) =
        (qy₆ i, 0))
    (hd₇ : ∀ i,
      AppendixA2.residualPairMap Ytail Ztail f g (d₇ i : D) =
        (0, qz₇ i)) :
    LinearIndependent K (AppendixA2.residualPairPreimageFamily d₅ d₆ d₇) := by
  let zEmb : ι₇ → ι₅ ⊕ ι₇ := fun i => Sum.inr i
  have hzEmb : Function.Injective zEmb := by
    intro i j hij
    exact Sum.inr.inj hij
  have hZ₇ : LinearIndependent K qz₇ := by
    have hsub := hZ.comp zEmb hzEmb
    simpa [zEmb, Function.comp_def] using hsub
  have hTail :
      LinearIndependent K (AppendixA2.tailYZFamily qy₅ qz₅ qy₆ qz₇) :=
    AppendixA2.tailYZFamily_linearIndependent qy₅ qz₅ qy₆ qz₇ hY hZ₇
  let family : ((ι₅ ⊕ ι₆) ⊕ ι₇) → Cdom :=
    AppendixA2.residualPairPreimageFamily d₅ d₆ d₇
  let Ldom : Cdom →ₗ[K] ((Y₀ ⧸ Ytail) × (Z₀ ⧸ Ztail)) :=
    (AppendixA2.residualPairMap Ytail Ztail f g).comp Cdom.subtype
  have hfun :
      Ldom ∘ family = AppendixA2.tailYZFamily qy₅ qz₅ qy₆ qz₇ := by
    funext s
    cases s with
    | inl s =>
        cases s with
        | inl i =>
            exact hd₅ i
        | inr i =>
            exact hd₆ i
    | inr i =>
        exact hd₇ i
  have hproj : LinearIndependent K (Ldom ∘ family) := by
    rw [hfun]
    exact hTail
  simpa [family] using LinearIndependent.of_comp Ldom hproj

/--
The lifts `d₅, d₆, d₇` of the Lemma A.1 blocks of the residual image span the chosen kernel
complement `Cdom`.

This is the span counterpart to
`AppendixA2.residualPairPreimageFamily_linearIndependent`: the quotient
tail family spans the residual image, and injectivity of the residual map on
`Cdom` pulls that spanning statement back to `Cdom`.
-/
theorem AppendixA2.residualPairPreimageFamily_span_eq_top
    {K : Type u} {D : Type y₁} {Y₀ : Type w} {Z₀ : Type x}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    [DivisionRing K] [AddCommGroup D] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K D] [Module K Y₀] [Module K Z₀]
    (Ytail : Submodule K Y₀) (Ztail : Submodule K Z₀)
    (f : D →ₗ[K] Y₀) (g : D →ₗ[K] Z₀)
    (Cdom : Submodule K D)
    (hinj :
      Function.Injective
        (fun x : Cdom => AppendixA2.residualPairMap Ytail Ztail f g (x : D)))
    (qy₅ : ι₅ → Y₀ ⧸ Ytail) (qz₅ : ι₅ → Z₀ ⧸ Ztail)
    (qy₆ : ι₆ → Y₀ ⧸ Ytail) (qz₇ : ι₇ → Z₀ ⧸ Ztail)
    (d₅ : ι₅ → Cdom) (d₆ : ι₆ → Cdom) (d₇ : ι₇ → Cdom)
    (hd₅ : ∀ i,
      AppendixA2.residualPairMap Ytail Ztail f g (d₅ i : D) =
        (qy₅ i, qz₅ i))
    (hd₆ : ∀ i,
      AppendixA2.residualPairMap Ytail Ztail f g (d₆ i : D) =
        (qy₆ i, 0))
    (hd₇ : ∀ i,
      AppendixA2.residualPairMap Ytail Ztail f g (d₇ i : D) =
        (0, qz₇ i))
    (hspan :
      Submodule.span K
          (Set.range (AppendixA2.tailYZFamily qy₅ qz₅ qy₆ qz₇)) =
        AppendixA2.residualPairImage Ytail Ztail f g) :
    Submodule.span K
        (Set.range (AppendixA2.residualPairPreimageFamily d₅ d₆ d₇)) =
      ⊤ := by
  let family : ((ι₅ ⊕ ι₆) ⊕ ι₇) → Cdom :=
    AppendixA2.residualPairPreimageFamily d₅ d₆ d₇
  let L := AppendixA2.residualPairMap Ytail Ztail f g
  let Ldom : Cdom →ₗ[K] ((Y₀ ⧸ Ytail) × (Z₀ ⧸ Ztail)) := L.comp Cdom.subtype
  have hfun :
      Ldom ∘ family = AppendixA2.tailYZFamily qy₅ qz₅ qy₆ qz₇ := by
    funext s
    cases s with
    | inl s =>
        cases s with
        | inl i =>
            exact hd₅ i
        | inr i =>
            exact hd₆ i
    | inr i =>
        exact hd₇ i
  let S : Submodule K Cdom := Submodule.span K (Set.range family)
  have hmapS :
      S.map Ldom = AppendixA2.residualPairImage Ytail Ztail f g := by
    calc
      S.map Ldom = Submodule.span K (Set.range (Ldom ∘ family)) := by
        rw [Submodule.map_span]
        congr 1
        ext x
        constructor
        · rintro ⟨y, ⟨s, rfl⟩, rfl⟩
          exact ⟨s, rfl⟩
        · rintro ⟨s, rfl⟩
          exact ⟨family s, ⟨s, rfl⟩, rfl⟩
      _ = Submodule.span K (Set.range (AppendixA2.tailYZFamily qy₅ qz₅ qy₆ qz₇)) := by
        rw [hfun]
      _ = AppendixA2.residualPairImage Ytail Ztail f g := hspan
  apply eq_top_iff.mpr
  intro x _hx
  have hxImage : Ldom x ∈ AppendixA2.residualPairImage Ytail Ztail f g := by
    exact ⟨(x : D), rfl⟩
  rw [← hmapS] at hxImage
  rcases hxImage with ⟨y, hyS, hyx⟩
  have hxy : y = x := hinj hyx
  simpa [S, family, hxy] using hyS

/-- The lifted residual preimage family spans its complement in the ambient graph domain. -/
theorem AppendixA2.residualPairPreimageFamily_span_eq_complement
    {K : Type u} {D : Type y₁} {Y₀ : Type w} {Z₀ : Type x}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    [DivisionRing K] [AddCommGroup D] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K D] [Module K Y₀] [Module K Z₀]
    (Ytail : Submodule K Y₀) (Ztail : Submodule K Z₀)
    (f : D →ₗ[K] Y₀) (g : D →ₗ[K] Z₀)
    (Cdom : Submodule K D)
    (hinj :
      Function.Injective
        (fun x : Cdom => AppendixA2.residualPairMap Ytail Ztail f g (x : D)))
    (qy₅ : ι₅ → Y₀ ⧸ Ytail) (qz₅ : ι₅ → Z₀ ⧸ Ztail)
    (qy₆ : ι₆ → Y₀ ⧸ Ytail) (qz₇ : ι₇ → Z₀ ⧸ Ztail)
    (d₅ : ι₅ → Cdom) (d₆ : ι₆ → Cdom) (d₇ : ι₇ → Cdom)
    (hd₅ : ∀ i,
      AppendixA2.residualPairMap Ytail Ztail f g (d₅ i : D) =
        (qy₅ i, qz₅ i))
    (hd₆ : ∀ i,
      AppendixA2.residualPairMap Ytail Ztail f g (d₆ i : D) =
        (qy₆ i, 0))
    (hd₇ : ∀ i,
      AppendixA2.residualPairMap Ytail Ztail f g (d₇ i : D) =
        (0, qz₇ i))
    (hspan :
      Submodule.span K
          (Set.range (AppendixA2.tailYZFamily qy₅ qz₅ qy₆ qz₇)) =
        AppendixA2.residualPairImage Ytail Ztail f g) :
    Submodule.span K
        (Set.range
          (fun s : (ι₅ ⊕ ι₆) ⊕ ι₇ =>
            ((AppendixA2.residualPairPreimageFamily d₅ d₆ d₇ s : Cdom) : D))) =
      Cdom := by
  let family : ((ι₅ ⊕ ι₆) ⊕ ι₇) → Cdom :=
    AppendixA2.residualPairPreimageFamily d₅ d₆ d₇
  have htop :
      Submodule.span K (Set.range family) = ⊤ :=
    AppendixA2.residualPairPreimageFamily_span_eq_top
      Ytail Ztail f g Cdom hinj qy₅ qz₅ qy₆ qz₇ d₅ d₆ d₇ hd₅ hd₆ hd₇ hspan
  calc
    Submodule.span K (Set.range (fun s => ((family s : Cdom) : D))) =
        (Submodule.span K (Set.range family)).map Cdom.subtype := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨s, rfl⟩
            exact ⟨family s, ⟨s, rfl⟩, rfl⟩
          · rintro ⟨y, ⟨s, rfl⟩, rfl⟩
            exact ⟨s, rfl⟩
    _ = (⊤ : Submodule K Cdom).map Cdom.subtype := by
          rw [htop]
    _ = Cdom := by
          ext x
          constructor
          · rintro ⟨y, _hy, rfl⟩
            exact y.2
          · intro hx
            exact ⟨⟨x, hx⟩, trivial, rfl⟩

/--
Finite basis for the residual-pair kernel, with the kernel condition expressed
as membership of the original `Y` and `Z` coordinates in the chosen tail spans.
-/
theorem AppendixA2.residualPairMap_exists_fin_kernelBasis
    {K : Type u} {D : Type y₁} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup D] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K D] [Module K Y₀] [Module K Z₀] [FiniteDimensional K D]
    (Ytail : Submodule K Y₀) (Ztail : Submodule K Z₀)
    (f : D →ₗ[K] Y₀) (g : D →ₗ[K] Z₀) :
    ∃ n₄ : ℕ,
      ∃ k : Fin n₄ →
          LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g),
        LinearIndependent K (fun i => ((k i :
          LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g)) : D)) ∧
          Submodule.span K
              (Set.range (fun i => ((k i :
                LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g)) : D))) =
            LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g) ∧
            (∀ i, f ((k i :
                LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g)) : D) ∈
                Ytail ∧
              g ((k i :
                LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g)) : D) ∈
                Ztail) := by
  let L := AppendixA2.residualPairMap Ytail Ztail f g
  let Ksub : Submodule K D := LinearMap.ker L
  have : FiniteDimensional K Ksub :=
    Submodule.finiteDimensional_of_le (show Ksub ≤ (⊤ : Submodule K D) from le_top)
  let n₄ := Module.finrank K Ksub
  let b : Module.Basis (Fin n₄) K Ksub := Module.finBasis K Ksub
  have hLI : LinearIndependent K (fun i => ((b i : Ksub) : D)) := by
    have hker : LinearMap.ker Ksub.subtype = ⊥ := Submodule.ker_subtype Ksub
    have hmap := LinearIndependent.map (R := K) (v := fun i : Fin n₄ => b i)
      b.linearIndependent (f := Ksub.subtype) (by
        rw [hker]
        exact disjoint_bot_right)
    simpa [Function.comp_def] using hmap
  have hspan :
      Submodule.span K (Set.range (fun i => ((b i : Ksub) : D))) = Ksub := by
    calc
      Submodule.span K (Set.range (fun i => ((b i : Ksub) : D))) =
          (Submodule.span K (Set.range (fun i => b i))).map Ksub.subtype := by
            rw [Submodule.map_span]
            congr 1
            ext x
            constructor
            · rintro ⟨i, rfl⟩
              exact ⟨b i, ⟨i, rfl⟩, rfl⟩
            · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
              exact ⟨i, rfl⟩
      _ = (⊤ : Submodule K Ksub).map Ksub.subtype := by
            rw [b.span_eq]
      _ = Ksub := by
            ext x
            constructor
            · rintro ⟨y, _hy, rfl⟩
              exact y.2
            · intro hx
              exact ⟨⟨x, hx⟩, trivial, rfl⟩
  have hmem : ∀ i, f ((b i : Ksub) : D) ∈ Ytail ∧ g ((b i : Ksub) : D) ∈ Ztail := by
    intro i
    have hb : ((b i : Ksub) : D) ∈ LinearMap.ker L := (b i).2
    simpa [L] using
      (mem_AppendixA2.residualPairMap_ker_iff Ytail Ztail f g).mp hb
  exact ⟨n₄, b, by simpa [Ksub, L] using hLI, by simpa [Ksub, L] using hspan,
    by simpa [Ksub, L] using hmem⟩


end Grassmann.Pseudorandom
