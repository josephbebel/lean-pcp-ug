import Grassmann.Pseudorandom.AppendixA.A2.ResidualPairPreimageFamily

/-!
# Lemma A.2: kernel-plus-preimage bases for the residual pair map

Part of the proof of Lemma A.2 (Appendix A) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). The lemma gives a basis `A₁ ∪ … ∪ A₇` of a
subspace `W ⊆ A ⊕ Y ⊕ Z`, with `A₁ = {a_i + y_j + z_k}`, `A₂ = {a_i + y_j}`, `A₃ = {a_i + z_k}`,
`A₄ = {a_i + σ}`, `A₅ = {y_j + z_k}`, `A₆ = {y_j}`, `A₇ = {z_k}`; §5.3 applies it to
`rowspan(M₄)` to obtain the first seven families of the basis (19).

The formal proof first spans the part of `W` with zero `A` coordinate by the *tail blocks*
`(0, y₅, z₅), (0, y₆, 0), (0, 0, z₇)`, which are the families `A₅, A₆, A₇`, and then treats a
complement `C` on which the `A` projection is injective. Such a `C` is the graph of two linear
maps `f : D → Y`, `g : D → Z` over its `A`-image `D`. The residual pair map
`AppendixA2.residualPairMap` sends `d ∈ D` to `(f d, g d)` modulo the spans
`Ytail = Span(y₅, y₆)`, `Ztail = Span(z₅, z₇)` of the tail blocks.

This file shows that a basis of the kernel of the residual pair map, followed by preimages of
the Lemma A.1 split of its image (into mixed vectors `(qy, qz)`, `Y`-only vectors `(qy, 0)` and
`Z`-only vectors `(0, qz)`), is a basis of `D`
(`AppendixA2.exists_ResidualPair_fin_kernelPreimageBasis`); that such a basis lifts along the
graph map to a basis of `C`
(`AppendixA2.residualPairKernelPreimageGraphFamily_linearIndependent_span`); and that this data,
together with the tail blocks, yields a finite seven-block family spanning `W`
(`AppendixA2.exists_fin_sevenBlockFamily_of_residualData`). In the lemmas about the residual
pair map alone, the preimages are named `d₅, d₆, d₇` after the shapes `(y, z)`, `(y, 0)`,
`(0, z)` of the image blocks they lift; in the assembled family they are `d₁, d₂, d₃`, whose
lifts give `A₁, A₂, A₃`, while the kernel vectors give `A₄`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

universe u v w x y₁ y₂ y₃ y₄ y₅ y₆ y₇

variable {R : Type u} {A : Type v} {Y : Type w} {Z : Type x}
variable [Ring R] [AddCommGroup A] [AddCommGroup Y] [AddCommGroup Z]
variable [Module R A] [Module R Y] [Module R Z]

/--
If `k` is a basis of the kernel of the residual pair map and the preimage family `d₅, d₆, d₇`
is a basis of a subspace `Cdom` disjoint from that kernel, then the kernel vectors followed by
the preimage vectors are linearly independent in `D`.
-/
theorem AppendixA2.residualPairKernelPreimageFamily_linearIndependent
    {K : Type u} {D : Type y₁} {Y₀ : Type w} {Z₀ : Type x}
    {ι₄ : Type y₄} {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    [DivisionRing K] [AddCommGroup D] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K D] [Module K Y₀] [Module K Z₀]
    (Ytail : Submodule K Y₀) (Ztail : Submodule K Z₀)
    (f : D →ₗ[K] Y₀) (g : D →ₗ[K] Z₀)
    (Cdom : Submodule K D)
    (hdis :
      Disjoint Cdom (LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g)))
    (k : ι₄ → LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g))
    (d₅ : ι₅ → Cdom) (d₆ : ι₆ → Cdom) (d₇ : ι₇ → Cdom)
    (hkLI : LinearIndependent K (fun i => ((k i :
      LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g)) : D)))
    (hkSpan :
      Submodule.span K (Set.range (fun i => ((k i :
        LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g)) : D))) =
        LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g))
    (hdLI : LinearIndependent K (AppendixA2.residualPairPreimageFamily d₅ d₆ d₇))
    (hdSpan :
      Submodule.span K
          (Set.range
            (fun s : (ι₅ ⊕ ι₆) ⊕ ι₇ =>
              ((AppendixA2.residualPairPreimageFamily d₅ d₆ d₇ s : Cdom) : D))) =
        Cdom) :
    LinearIndependent K
      (Sum.elim
        (fun i => ((k i :
          LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g)) : D))
        (fun s : (ι₅ ⊕ ι₆) ⊕ ι₇ =>
          ((AppendixA2.residualPairPreimageFamily d₅ d₆ d₇ s : Cdom) : D))) := by
  let preC : ((ι₅ ⊕ ι₆) ⊕ ι₇) → Cdom :=
    AppendixA2.residualPairPreimageFamily d₅ d₆ d₇
  let preD : ((ι₅ ⊕ ι₆) ⊕ ι₇) → D := fun s => ((preC s : Cdom) : D)
  have hpreLI : LinearIndependent K preD := by
    have hker : LinearMap.ker Cdom.subtype = ⊥ := Submodule.ker_subtype Cdom
    have hmap := LinearIndependent.map (R := K) (v := preC) hdLI
      (f := Cdom.subtype) (by
        rw [hker]
        exact disjoint_bot_right)
    simpa [preD, preC, Function.comp_def] using hmap
  have hspanDis :
      Disjoint
        (Submodule.span K (Set.range (fun i => ((k i :
          LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g)) : D))))
        (Submodule.span K (Set.range preD)) := by
    rw [hkSpan]
    have hpreSpan : Submodule.span K (Set.range preD) = Cdom := by
      simpa [preD, preC] using hdSpan
    rw [hpreSpan]
    exact hdis.symm
  simpa [preD, preC] using
    LinearIndependent.sum_type hkLI hpreLI hspanDis

/--
If the kernel of the residual pair map and `Cdom` together span `D`, `k` spans the kernel and
the preimage family `d₅, d₆, d₇` spans `Cdom`, then the kernel vectors followed by the preimage
vectors span `D`.
-/
theorem AppendixA2.residualPairKernelPreimageFamily_span_eq_top
    {K : Type u} {D : Type y₁} {Y₀ : Type w} {Z₀ : Type x}
    {ι₄ : Type y₄} {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    [DivisionRing K] [AddCommGroup D] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K D] [Module K Y₀] [Module K Z₀]
    (Ytail : Submodule K Y₀) (Ztail : Submodule K Z₀)
    (f : D →ₗ[K] Y₀) (g : D →ₗ[K] Z₀)
    (Cdom : Submodule K D)
    (hsup :
      LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g) ⊔ Cdom = ⊤)
    (k : ι₄ → LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g))
    (d₅ : ι₅ → Cdom) (d₆ : ι₆ → Cdom) (d₇ : ι₇ → Cdom)
    (hkSpan :
      Submodule.span K (Set.range (fun i => ((k i :
        LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g)) : D))) =
        LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g))
    (hdSpan :
      Submodule.span K
          (Set.range
            (fun s : (ι₅ ⊕ ι₆) ⊕ ι₇ =>
              ((AppendixA2.residualPairPreimageFamily d₅ d₆ d₇ s : Cdom) : D))) =
        Cdom) :
    Submodule.span K
        (Set.range
          (Sum.elim
            (fun i => ((k i :
              LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g)) : D))
            (fun s : (ι₅ ⊕ ι₆) ⊕ ι₇ =>
              ((AppendixA2.residualPairPreimageFamily d₅ d₆ d₇ s : Cdom) : D)))) =
      ⊤ := by
  rw [Set.Sum.elim_range, Submodule.span_union, hkSpan, hdSpan, hsup]

/--
Preimage families for the residual pair map, for finite-dimensional `D`. There is a complement
`Cdom` of the kernel that the map sends onto its image, finite quotient families
`qy₅, qz₅, qy₆, qz₇` with `(qy₅, qy₆)` and `(qz₅, qz₇)` independent whose blocks
`(qy₅, qz₅), (qy₆, 0), (0, qz₇)` span the image (the Lemma A.1 split), and lifts
`d₅, d₆, d₇` in `Cdom` of these blocks that form a basis of `Cdom`.
-/
theorem AppendixA2.exists_ResidualPair_fin_independent_preimageFamilies
    {K : Type u} {D : Type y₁} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup D] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K D] [Module K Y₀] [Module K Z₀] [FiniteDimensional K D]
    (Ytail : Submodule K Y₀) (Ztail : Submodule K Z₀)
    (f : D →ₗ[K] Y₀) (g : D →ₗ[K] Z₀) :
    ∃ Cdom : Submodule K D,
      Disjoint Cdom (LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g)) ∧
        LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g) ⊔ Cdom = ⊤ ∧
          Cdom.map (AppendixA2.residualPairMap Ytail Ztail f g) =
            AppendixA2.residualPairImage Ytail Ztail f g ∧
            ∃ n₅ n₆ n₇ : ℕ,
              ∃ (qy₅ : Fin n₅ → Y₀ ⧸ Ytail) (qz₅ : Fin n₅ → Z₀ ⧸ Ztail)
                (qy₆ : Fin n₆ → Y₀ ⧸ Ytail) (qz₇ : Fin n₇ → Z₀ ⧸ Ztail),
              ∃ (d₅ : Fin n₅ → Cdom) (d₆ : Fin n₆ → Cdom) (d₇ : Fin n₇ → Cdom),
                LinearIndependent K (Sum.elim qy₅ qy₆) ∧
                  LinearIndependent K (Sum.elim qz₅ qz₇) ∧
                    Submodule.span K
                        (Set.range (AppendixA2.tailYZFamily qy₅ qz₅ qy₆ qz₇)) =
                      AppendixA2.residualPairImage Ytail Ztail f g ∧
                    LinearIndependent K
                      (AppendixA2.residualPairPreimageFamily d₅ d₆ d₇) ∧
                    Submodule.span K
                        (Set.range
                          (fun s : (Fin n₅ ⊕ Fin n₆) ⊕ Fin n₇ =>
                            ((AppendixA2.residualPairPreimageFamily d₅ d₆ d₇ s :
                              Cdom) : D))) =
                      Cdom ∧
                      (∀ i,
                        AppendixA2.residualPairMap Ytail Ztail f g (d₅ i : D) =
                          (qy₅ i, qz₅ i)) ∧
                        (∀ i,
                          AppendixA2.residualPairMap Ytail Ztail f g (d₆ i : D) =
                            (qy₆ i, 0)) ∧
                          (∀ i,
                            AppendixA2.residualPairMap Ytail Ztail f g (d₇ i : D) =
                              (0, qz₇ i)) := by
  rcases AppendixA2.exists_ResidualPairKernelComplement Ytail Ztail f g with
    ⟨Cdom, hdis, hsup, hmap, hinj⟩
  rcases AppendixA2.residualPairImage_exists_fin_tailYZFamily Ytail Ztail f g with
    ⟨n₅, n₆, n₇, qy₅, qz₅, qy₆, qz₇, hY, hZ, hspan⟩
  rcases AppendixA2.residualPairImage_tailYZFamily_lift_to_complement
      Ytail Ztail f g Cdom hmap qy₅ qz₅ qy₆ qz₇ hspan with
    ⟨d₅, d₆, d₇, hd₅, hd₆, hd₇⟩
  have hdLI :
      LinearIndependent K (AppendixA2.residualPairPreimageFamily d₅ d₆ d₇) :=
    AppendixA2.residualPairPreimageFamily_linearIndependent
      Ytail Ztail f g Cdom qy₅ qz₅ qy₆ qz₇ hY hZ d₅ d₆ d₇ hd₅ hd₆ hd₇
  have hdSpan :
      Submodule.span K
          (Set.range
            (fun s : (Fin n₅ ⊕ Fin n₆) ⊕ Fin n₇ =>
              ((AppendixA2.residualPairPreimageFamily d₅ d₆ d₇ s : Cdom) : D))) =
        Cdom :=
    AppendixA2.residualPairPreimageFamily_span_eq_complement
      Ytail Ztail f g Cdom hinj qy₅ qz₅ qy₆ qz₇ d₅ d₆ d₇ hd₅ hd₆ hd₇ hspan
  exact ⟨Cdom, hdis, hsup, hmap, n₅, n₆, n₇, qy₅, qz₅, qy₆, qz₇,
    d₅, d₆, d₇, hY, hZ, hspan, hdLI, hdSpan, hd₅, hd₆, hd₇⟩

/--
A finite basis of `D` split into kernel and non-kernel parts, for finite-dimensional `D`.
The kernel part `k` is a basis of the kernel of the residual pair map, which consists of the
vectors `d` with `f d ∈ Ytail` and `g d ∈ Ztail`. The non-kernel part `d₅, d₆, d₇` lifts the
finite Lemma A.1 split of the image, as in
`AppendixA2.exists_ResidualPair_fin_independent_preimageFamilies`. The two families together
are linearly independent and span `D`.
-/
theorem AppendixA2.exists_ResidualPair_fin_kernelPreimageBasis
    {K : Type u} {D : Type y₁} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup D] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K D] [Module K Y₀] [Module K Z₀] [FiniteDimensional K D]
    (Ytail : Submodule K Y₀) (Ztail : Submodule K Z₀)
    (f : D →ₗ[K] Y₀) (g : D →ₗ[K] Z₀) :
    ∃ Cdom : Submodule K D,
      Disjoint Cdom (LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g)) ∧
        LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g) ⊔ Cdom = ⊤ ∧
          ∃ n₄ n₅ n₆ n₇ : ℕ,
            ∃ (k : Fin n₄ →
                LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g))
              (qy₅ : Fin n₅ → Y₀ ⧸ Ytail) (qz₅ : Fin n₅ → Z₀ ⧸ Ztail)
              (qy₆ : Fin n₆ → Y₀ ⧸ Ytail) (qz₇ : Fin n₇ → Z₀ ⧸ Ztail),
            ∃ (d₅ : Fin n₅ → Cdom) (d₆ : Fin n₆ → Cdom) (d₇ : Fin n₇ → Cdom),
              LinearIndependent K (Sum.elim qy₅ qy₆) ∧
                LinearIndependent K (Sum.elim qz₅ qz₇) ∧
                  Submodule.span K
                      (Set.range (AppendixA2.tailYZFamily qy₅ qz₅ qy₆ qz₇)) =
                    AppendixA2.residualPairImage Ytail Ztail f g ∧
                  LinearIndependent K (fun i => ((k i :
                    LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g)) : D)) ∧
                  Submodule.span K (Set.range (fun i => ((k i :
                    LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g)) : D))) =
                    LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g) ∧
                  (∀ i, f ((k i :
                      LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g)) : D) ∈
                      Ytail ∧
                    g ((k i :
                      LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g)) : D) ∈
                      Ztail) ∧
                  LinearIndependent K
                    (AppendixA2.residualPairPreimageFamily d₅ d₆ d₇) ∧
                  Submodule.span K
                      (Set.range
                        (fun s : (Fin n₅ ⊕ Fin n₆) ⊕ Fin n₇ =>
                          ((AppendixA2.residualPairPreimageFamily d₅ d₆ d₇ s :
                            Cdom) : D))) =
                    Cdom ∧
                  LinearIndependent K
                    (Sum.elim
                      (fun i => ((k i :
                        LinearMap.ker
                          (AppendixA2.residualPairMap Ytail Ztail f g)) : D))
                      (fun s : (Fin n₅ ⊕ Fin n₆) ⊕ Fin n₇ =>
                        ((AppendixA2.residualPairPreimageFamily d₅ d₆ d₇ s :
                          Cdom) : D))) ∧
                  Submodule.span K
                      (Set.range
                        (Sum.elim
                          (fun i => ((k i :
                            LinearMap.ker
                              (AppendixA2.residualPairMap Ytail Ztail f g)) : D))
                          (fun s : (Fin n₅ ⊕ Fin n₆) ⊕ Fin n₇ =>
                            ((AppendixA2.residualPairPreimageFamily d₅ d₆ d₇ s :
                              Cdom) : D)))) =
                    ⊤ ∧
                  (∀ i,
                    AppendixA2.residualPairMap Ytail Ztail f g (d₅ i : D) =
                      (qy₅ i, qz₅ i)) ∧
                  (∀ i,
                    AppendixA2.residualPairMap Ytail Ztail f g (d₆ i : D) =
                      (qy₆ i, 0)) ∧
                  (∀ i,
                    AppendixA2.residualPairMap Ytail Ztail f g (d₇ i : D) =
                      (0, qz₇ i)) := by
  rcases AppendixA2.exists_ResidualPair_fin_independent_preimageFamilies
      Ytail Ztail f g with
    ⟨Cdom, hdis, hsup, _hmap, n₅, n₆, n₇, qy₅, qz₅, qy₆, qz₇,
      d₅, d₆, d₇, hY, hZ, hresSpan, hdLI, hdSpan, hd₅, hd₆, hd₇⟩
  rcases AppendixA2.residualPairMap_exists_fin_kernelBasis Ytail Ztail f g with
    ⟨n₄, k, hkLI, hkSpan, hkMem⟩
  have hAllLI :
      LinearIndependent K
        (Sum.elim
          (fun i => ((k i :
            LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g)) : D))
          (fun s : (Fin n₅ ⊕ Fin n₆) ⊕ Fin n₇ =>
            ((AppendixA2.residualPairPreimageFamily d₅ d₆ d₇ s : Cdom) : D))) :=
    AppendixA2.residualPairKernelPreimageFamily_linearIndependent
      Ytail Ztail f g Cdom hdis k d₅ d₆ d₇ hkLI hkSpan hdLI hdSpan
  have hAllSpan :
      Submodule.span K
          (Set.range
            (Sum.elim
              (fun i => ((k i :
                LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g)) : D))
              (fun s : (Fin n₅ ⊕ Fin n₆) ⊕ Fin n₇ =>
                ((AppendixA2.residualPairPreimageFamily d₅ d₆ d₇ s : Cdom) : D)))) =
        ⊤ :=
    AppendixA2.residualPairKernelPreimageFamily_span_eq_top
      Ytail Ztail f g Cdom hsup k d₅ d₆ d₇ hkSpan hdSpan
  exact ⟨Cdom, hdis, hsup, n₄, n₅, n₆, n₇, k, qy₅, qz₅, qy₆, qz₇,
    d₅, d₆, d₇, hY, hZ, hresSpan, hkLI, hkSpan, hkMem, hdLI, hdSpan,
    hAllLI, hAllSpan, hd₅, hd₆, hd₇⟩

/--
If the `A` projection is injective on `C` and the kernel vectors `k` followed by the preimage
family form a basis of the `A`-image of `C`, then their lifts along `threeWayAGraphLift` are
linearly independent and span `C`.
-/
theorem AppendixA2.residualPairKernelPreimageGraphFamily_linearIndependent_span
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    {ι₄ : Type y₄} {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (Ytail : Submodule K Y₀) (Ztail : Submodule K Z₀)
    (Cdom : Submodule K
      (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C))
    (k : ι₄ → LinearMap.ker
      (AppendixA2.residualPairMap Ytail Ztail
        (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis)))
    (d₅ : ι₅ → Cdom) (d₆ : ι₆ → Cdom) (d₇ : ι₇ → Cdom)
    (hLI :
      LinearIndependent K
        (Sum.elim
          (fun i => ((k i :
            LinearMap.ker
              (AppendixA2.residualPairMap Ytail Ztail
                (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis))) :
              threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C))
          (fun s : (ι₅ ⊕ ι₆) ⊕ ι₇ =>
            ((AppendixA2.residualPairPreimageFamily d₅ d₆ d₇ s : Cdom) :
              threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C))))
    (hspan :
      Submodule.span K
          (Set.range
            (Sum.elim
              (fun i => ((k i :
                LinearMap.ker
                  (AppendixA2.residualPairMap Ytail Ztail
                    (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis))) :
                  threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C))
              (fun s : (ι₅ ⊕ ι₆) ⊕ ι₇ =>
                ((AppendixA2.residualPairPreimageFamily d₅ d₆ d₇ s : Cdom) :
                  threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)))) =
        ⊤) :
    LinearIndependent K
        (fun s =>
          threeWayAGraphLift C hdis
            (Sum.elim
              (fun i => ((k i :
                LinearMap.ker
                  (AppendixA2.residualPairMap Ytail Ztail
                    (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis))) :
                  threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C))
              (fun s : (ι₅ ⊕ ι₆) ⊕ ι₇ =>
                ((AppendixA2.residualPairPreimageFamily d₅ d₆ d₇ s : Cdom) :
                  threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C))
              s)) ∧
      Submodule.span K
          (Set.range
            (fun s =>
              threeWayAGraphLift C hdis
                (Sum.elim
                  (fun i => ((k i :
                    LinearMap.ker
                      (AppendixA2.residualPairMap Ytail Ztail
                        (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis))) :
                      threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C))
                  (fun s : (ι₅ ⊕ ι₆) ⊕ ι₇ =>
                    ((AppendixA2.residualPairPreimageFamily d₅ d₆ d₇ s : Cdom) :
                      threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C))
                  s))) =
        C := by
  let aFamily : ι₄ ⊕ ((ι₅ ⊕ ι₆) ⊕ ι₇) →
      threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C :=
    Sum.elim
      (fun i => ((k i :
        LinearMap.ker
          (AppendixA2.residualPairMap Ytail Ztail
            (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis))) :
        threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C))
      (fun s : (ι₅ ⊕ ι₆) ⊕ ι₇ =>
        ((AppendixA2.residualPairPreimageFamily d₅ d₆ d₇ s : Cdom) :
          threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C))
  have hGraphLI : LinearIndependent K (fun s => threeWayAGraphLift C hdis (aFamily s)) :=
    linearIndependent_threeWayAGraphLift C hdis hLI
  have hGraphSpan :
      Submodule.span K (Set.range (fun s => threeWayAGraphLift C hdis (aFamily s))) =
        C :=
    span_threeWayAGraphLift_of_span_top C hdis aFamily hspan
  simpa [aFamily] using And.intro hGraphLI hGraphSpan

/--
The seven-block family of Lemma A.2 from residual data. Suppose the tail blocks
`y₅, z₅, y₆, z₇` (with `(y₅, y₆)` and `(z₅, z₇)` independent) together with `C` span `W`, the
`A` projection is injective on `C`, and the kernel vectors `k` followed by the lifts
`d₁, d₂, d₃` of independent quotient blocks `(qy₁, qz₁), (qy₂, 0), (0, qz₃)` form a basis of the
`A`-image of `C`. Then there is a finite seven-block family spanning `W` whose `A`-, `Y`- and
`Z`-coordinate families are linearly independent, with each `σ₄ i` in the span of the `Y`
coordinates of its `A₁` and `A₅` blocks.

The lifts of `d₂`, `d₃` and `k` are corrected modulo the tail span to vectors of the shapes
`(a, y, 0)`, `(a, 0, z)` and `(a, σ, 0)` (blocks `A₂`, `A₃`, `A₄`), using the lemmas of
`Grassmann.Pseudorandom.AppendixA.A2.ResidualPairMapKernel`.
-/
theorem AppendixA2.exists_fin_sevenBlockFamily_of_residualData
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (W C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (y₅ : Fin n₅ → Y₀) (z₅ : Fin n₅ → Z₀)
    (y₆ : Fin n₆ → Y₀) (z₇ : Fin n₇ → Z₀)
    (hTailSup :
      Submodule.span K
          (Set.range (AppendixA2.tailFamily (A := A₀) y₅ z₅ y₆ z₇)) ⊔ C =
        W)
    (Cdom : Submodule K
      (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C))
    (k : Fin n₄ → LinearMap.ker
      (AppendixA2.residualPairMap
        (Submodule.span K (Set.range (Sum.elim y₅ y₆)))
        (Submodule.span K (Set.range (Sum.elim z₅ z₇)))
        (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis)))
    (qy₁ : Fin n₁ → Y₀ ⧸ Submodule.span K (Set.range (Sum.elim y₅ y₆)))
    (qz₁ : Fin n₁ → Z₀ ⧸ Submodule.span K (Set.range (Sum.elim z₅ z₇)))
    (qy₂ : Fin n₂ → Y₀ ⧸ Submodule.span K (Set.range (Sum.elim y₅ y₆)))
    (qz₃ : Fin n₃ → Z₀ ⧸ Submodule.span K (Set.range (Sum.elim z₅ z₇)))
    (d₁ : Fin n₁ → Cdom) (d₂ : Fin n₂ → Cdom) (d₃ : Fin n₃ → Cdom)
    (hYtail : LinearIndependent K (Sum.elim y₅ y₆))
    (hZtail : LinearIndependent K (Sum.elim z₅ z₇))
    (hYquot : LinearIndependent K (Sum.elim qy₁ qy₂))
    (hZquot : LinearIndependent K (Sum.elim qz₁ qz₃))
    (hAllLI :
      LinearIndependent K
        (Sum.elim
          (fun i => ((k i :
            LinearMap.ker
              (AppendixA2.residualPairMap
                (Submodule.span K (Set.range (Sum.elim y₅ y₆)))
                (Submodule.span K (Set.range (Sum.elim z₅ z₇)))
                (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis))) :
              threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C))
          (fun s : (Fin n₁ ⊕ Fin n₂) ⊕ Fin n₃ =>
            ((AppendixA2.residualPairPreimageFamily d₁ d₂ d₃ s : Cdom) :
              threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C))))
    (hAllSpan :
      Submodule.span K
          (Set.range
            (Sum.elim
              (fun i => ((k i :
                LinearMap.ker
                  (AppendixA2.residualPairMap
                    (Submodule.span K (Set.range (Sum.elim y₅ y₆)))
                    (Submodule.span K (Set.range (Sum.elim z₅ z₇)))
                    (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis))) :
                  threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C))
              (fun s : (Fin n₁ ⊕ Fin n₂) ⊕ Fin n₃ =>
                ((AppendixA2.residualPairPreimageFamily d₁ d₂ d₃ s : Cdom) :
                  threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)))) =
        ⊤)
    (hd₁ : ∀ i,
      AppendixA2.residualPairMap
          (Submodule.span K (Set.range (Sum.elim y₅ y₆)))
          (Submodule.span K (Set.range (Sum.elim z₅ z₇)))
          (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis) (d₁ i :
            threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C) =
        (qy₁ i, qz₁ i))
    (hd₂ : ∀ i,
      AppendixA2.residualPairMap
          (Submodule.span K (Set.range (Sum.elim y₅ y₆)))
          (Submodule.span K (Set.range (Sum.elim z₅ z₇)))
          (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis) (d₂ i :
            threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C) =
        (qy₂ i, 0))
    (hd₃ : ∀ i,
      AppendixA2.residualPairMap
          (Submodule.span K (Set.range (Sum.elim y₅ y₆)))
          (Submodule.span K (Set.range (Sum.elim z₅ z₇)))
          (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis) (d₃ i :
            threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C) =
        (0, qz₃ i)) :
    ∃ n₁' n₂' n₃' n₄' n₅' n₆' n₇' : ℕ,
      ∃ (a₁ : Fin n₁' → A₀) (y₁ : Fin n₁' → Y₀) (z₁ : Fin n₁' → Z₀),
      ∃ (a₂ : Fin n₂' → A₀) (y₂ : Fin n₂' → Y₀),
      ∃ (a₃ : Fin n₃' → A₀) (z₃ : Fin n₃' → Z₀),
      ∃ (a₄ : Fin n₄' → A₀) (σ₄ : Fin n₄' → Y₀),
      ∃ (y₅' : Fin n₅' → Y₀) (z₅' : Fin n₅' → Z₀),
      ∃ (y₆' : Fin n₆' → Y₀) (z₇' : Fin n₇' → Z₀),
        LinearIndependent K (AppendixA2.aFamily a₁ a₂ a₃ a₄) ∧
          LinearIndependent K (AppendixA2.yFamily y₁ y₂ y₅' y₆') ∧
            LinearIndependent K (AppendixA2.zFamily z₁ z₃ z₅' z₇') ∧
              (∀ i,
                σ₄ i ∈ Submodule.span K (Set.range (Sum.elim y₁ y₅'))) ∧
                Submodule.span K
                    (Set.range
                      (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃
                        a₄ σ₄ y₅' z₅' y₆' z₇')) =
                  W := by
  let Aimg : Submodule K A₀ :=
    threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C
  let Ytail : Submodule K Y₀ := Submodule.span K (Set.range (Sum.elim y₅ y₆))
  let Ztail : Submodule K Z₀ := Submodule.span K (Set.range (Sum.elim z₅ z₇))
  let tail : ((Fin n₅ ⊕ Fin n₆) ⊕ Fin n₇) → ThreeWayProduct A₀ Y₀ Z₀ :=
    AppendixA2.tailFamily (A := A₀) y₅ z₅ y₆ z₇
  have hex₂ : ∀ i, ∃ y₂i : Y₀,
      threeWayAGraphYMap C hdis ((d₂ i : Cdom) : Aimg) - y₂i ∈ Ytail ∧
        threeWayAGraphLift C hdis ((d₂ i : Cdom) : Aimg) -
            ((((((d₂ i : Cdom) : Aimg) : A₀), y₂i), (0 : Z₀)) :
              ThreeWayProduct A₀ Y₀ Z₀) ∈
          Submodule.span K (Set.range tail) := by
    intro i
    simpa [Ytail, Ztail, tail] using
      exists_y2_graphLift_sub_A2_mem_span_tail_of_residualPairMap_right_zero
        C hdis y₅ z₅ y₆ z₇ ((d₂ i : Cdom) : Aimg) (hd₂ i)
  have hex₃ : ∀ i, ∃ z₃i : Z₀,
      threeWayAGraphZMap C hdis ((d₃ i : Cdom) : Aimg) - z₃i ∈ Ztail ∧
        threeWayAGraphLift C hdis ((d₃ i : Cdom) : Aimg) -
            ((((((d₃ i : Cdom) : Aimg) : A₀), (0 : Y₀)), z₃i) :
              ThreeWayProduct A₀ Y₀ Z₀) ∈
          Submodule.span K (Set.range tail) := by
    intro i
    simpa [Ytail, Ztail, tail] using
      exists_z3_graphLift_sub_A3_mem_span_tail_of_residualPairMap_left_zero
        C hdis y₅ z₅ y₆ z₇ ((d₃ i : Cdom) : Aimg) (hd₃ i)
  have hex₄ : ∀ i, ∃ σ : Y₀,
      σ ∈ Submodule.span K (Set.range y₅) ∧
        threeWayAGraphLift C hdis
            ((k i :
              LinearMap.ker
                (AppendixA2.residualPairMap Ytail Ztail
                  (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis))) :
              Aimg) -
            ((((((k i :
              LinearMap.ker
                (AppendixA2.residualPairMap Ytail Ztail
                  (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis))) :
              Aimg) : A₀), σ), (0 : Z₀)) : ThreeWayProduct A₀ Y₀ Z₀) ∈
          Submodule.span K (Set.range tail) := by
    intro i
    simpa [Ytail, Ztail, tail] using
      exists_sigma_graphLift_sub_A4_mem_span_tail_of_residualPairKernel
        C hdis y₅ z₅ y₆ z₇ (k i)
  let y₂ : Fin n₂ → Y₀ := fun i => Classical.choose (hex₂ i)
  let z₃ : Fin n₃ → Z₀ := fun i => Classical.choose (hex₃ i)
  let σ₄ : Fin n₄ → Y₀ := fun i => Classical.choose (hex₄ i)
  let a₁ : Fin n₁ → A₀ := fun i => (((d₁ i : Cdom) : Aimg) : A₀)
  let y₁ : Fin n₁ → Y₀ := fun i => threeWayAGraphYMap C hdis ((d₁ i : Cdom) : Aimg)
  let z₁ : Fin n₁ → Z₀ := fun i => threeWayAGraphZMap C hdis ((d₁ i : Cdom) : Aimg)
  let a₂ : Fin n₂ → A₀ := fun i => (((d₂ i : Cdom) : Aimg) : A₀)
  let a₃ : Fin n₃ → A₀ := fun i => (((d₃ i : Cdom) : Aimg) : A₀)
  let a₄ : Fin n₄ → A₀ := fun i =>
    (((k i :
      LinearMap.ker
        (AppendixA2.residualPairMap Ytail Ztail
          (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis))) :
      Aimg) : A₀)
  have hy₂corr : ∀ i, threeWayAGraphYMap C hdis ((d₂ i : Cdom) : Aimg) - y₂ i ∈
      Ytail := by
    intro i
    exact (Classical.choose_spec (hex₂ i)).1
  have hmod₂ : ∀ i,
      threeWayAGraphLift C hdis ((d₂ i : Cdom) : Aimg) - ((a₂ i, y₂ i), 0) ∈
        Submodule.span K (Set.range tail) := by
    intro i
    simpa [a₂, y₂] using (Classical.choose_spec (hex₂ i)).2
  have hz₃corr : ∀ i, threeWayAGraphZMap C hdis ((d₃ i : Cdom) : Aimg) - z₃ i ∈
      Ztail := by
    intro i
    exact (Classical.choose_spec (hex₃ i)).1
  have hmod₃ : ∀ i,
      threeWayAGraphLift C hdis ((d₃ i : Cdom) : Aimg) - ((a₃ i, 0), z₃ i) ∈
        Submodule.span K (Set.range tail) := by
    intro i
    simpa [a₃, z₃] using (Classical.choose_spec (hex₃ i)).2
  have hσ₅ : ∀ i, σ₄ i ∈ Submodule.span K (Set.range y₅) := by
    intro i
    exact (Classical.choose_spec (hex₄ i)).1
  have hmod₄ : ∀ i,
      threeWayAGraphLift C hdis
          ((k i :
            LinearMap.ker
              (AppendixA2.residualPairMap Ytail Ztail
                (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis))) :
            Aimg) -
          ((a₄ i, σ₄ i), 0) ∈
        Submodule.span K (Set.range tail) := by
    intro i
    simpa [a₄, σ₄] using (Classical.choose_spec (hex₄ i)).2
  have hA : LinearIndependent K (AppendixA2.aFamily a₁ a₂ a₃ a₄) := by
    simpa [Aimg, Ytail, Ztail, a₁, a₂, a₃, a₄] using
      AppendixA2.aFamily_linearIndependent_of_aImage_preimageFamily
        (K := K) (A₀ := A₀) (Y₀ := Y₀) (Z₀ := Z₀)
        C
        (LinearMap.ker
          (AppendixA2.residualPairMap Ytail Ztail
            (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis)))
        Cdom k d₁ d₂ d₃
        (by simpa [Ytail, Ztail] using hAllLI)
  have hY : LinearIndependent K (AppendixA2.yFamily y₁ y₂ y₅ y₆) := by
    exact AppendixA2.yFamily_linearIndependent_of_residualPairMap_corrected
      (K := K) (D := Aimg) (Y₀ := Y₀) (Z₀ := Z₀)
      Ztail (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis)
      (fun i => ((d₁ i : Cdom) : Aimg)) (fun i => ((d₂ i : Cdom) : Aimg))
      y₂ y₅ y₆ qy₁ qz₁ qy₂ hYtail hYquot
      (by simpa [Ytail, Ztail] using hd₁)
      (by simpa [Ytail, Ztail] using hd₂)
      hy₂corr
  have hZ : LinearIndependent K (AppendixA2.zFamily z₁ z₃ z₅ z₇) := by
    exact AppendixA2.zFamily_linearIndependent_of_residualPairMap_corrected
      (K := K) (D := Aimg) (Y₀ := Y₀) (Z₀ := Z₀)
      Ytail (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis)
      (fun i => ((d₁ i : Cdom) : Aimg)) (fun i => ((d₃ i : Cdom) : Aimg))
      z₃ z₅ z₇ qy₁ qz₁ qz₃ hZtail hZquot
      (by simpa [Ytail, Ztail] using hd₁)
      (by simpa [Ytail, Ztail] using hd₃)
      hz₃corr
  have hσ : ∀ i, σ₄ i ∈ Submodule.span K (Set.range (Sum.elim y₁ y₅)) := by
    intro i
    have hle :
        Submodule.span K (Set.range y₅) ≤
          Submodule.span K (Set.range (Sum.elim y₁ y₅)) := by
      rw [Submodule.span_le]
      rintro y ⟨j, rfl⟩
      exact Submodule.subset_span ⟨Sum.inr j, rfl⟩
    exact hle (hσ₅ i)
  let g₁ : Fin n₁ → ThreeWayProduct A₀ Y₀ Z₀ :=
    fun i => threeWayAGraphLift C hdis ((d₁ i : Cdom) : Aimg)
  let g₂ : Fin n₂ → ThreeWayProduct A₀ Y₀ Z₀ :=
    fun i => threeWayAGraphLift C hdis ((d₂ i : Cdom) : Aimg)
  let g₃ : Fin n₃ → ThreeWayProduct A₀ Y₀ Z₀ :=
    fun i => threeWayAGraphLift C hdis ((d₃ i : Cdom) : Aimg)
  let g₄ : Fin n₄ → ThreeWayProduct A₀ Y₀ Z₀ :=
    fun i =>
      threeWayAGraphLift C hdis
        ((k i :
          LinearMap.ker
            (AppendixA2.residualPairMap Ytail Ztail
              (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis))) :
          Aimg)
  let graphPaper : (((Fin n₁ ⊕ Fin n₂) ⊕ Fin n₃) ⊕ Fin n₄) →
      ThreeWayProduct A₀ Y₀ Z₀ :=
    Sum.elim (Sum.elim (Sum.elim g₁ g₂) g₃) g₄
  let graphRot : Fin n₄ ⊕ ((Fin n₁ ⊕ Fin n₂) ⊕ Fin n₃) →
      ThreeWayProduct A₀ Y₀ Z₀ :=
    Sum.elim g₄ (Sum.elim (Sum.elim g₁ g₂) g₃)
  have hGraphRotSpan : Submodule.span K (Set.range graphRot) = C := by
    let graphFromResidual : Fin n₄ ⊕ ((Fin n₁ ⊕ Fin n₂) ⊕ Fin n₃) →
        ThreeWayProduct A₀ Y₀ Z₀ :=
      fun s =>
        threeWayAGraphLift C hdis
          (Sum.elim
            (fun i => ((k i :
              LinearMap.ker
                (AppendixA2.residualPairMap Ytail Ztail
                  (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis))) :
              Aimg))
            (fun s : (Fin n₁ ⊕ Fin n₂) ⊕ Fin n₃ =>
              ((AppendixA2.residualPairPreimageFamily d₁ d₂ d₃ s : Cdom) : Aimg))
            s)
    have h : Submodule.span K (Set.range graphFromResidual) = C := by
      change
        Submodule.span K
            (Set.range
              (fun s =>
                threeWayAGraphLift C hdis
                  (Sum.elim
                    (fun i => ((k i :
                      LinearMap.ker
                        (AppendixA2.residualPairMap Ytail Ztail
                          (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis))) :
                      Aimg))
                    (fun s : (Fin n₁ ⊕ Fin n₂) ⊕ Fin n₃ =>
                      ((AppendixA2.residualPairPreimageFamily d₁ d₂ d₃ s : Cdom) :
                        Aimg))
                    s))) =
          C
      exact
        (AppendixA2.residualPairKernelPreimageGraphFamily_linearIndependent_span
          (K := K) (A₀ := A₀) (Y₀ := Y₀) (Z₀ := Z₀)
          C hdis Ytail Ztail Cdom k d₁ d₂ d₃
          (by simpa [Ytail, Ztail] using hAllLI)
          (by simpa [Ytail, Ztail] using hAllSpan)).2
    have hfun : graphRot = graphFromResidual := by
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
    rw [hfun]
    exact h
  have hGraphPaperSpan : Submodule.span K (Set.range graphPaper) = C := by
    change
      Submodule.span K (Set.range (Sum.elim (Sum.elim (Sum.elim g₁ g₂) g₃) g₄)) = C
    rw [span_fourBlockFamily_eq_rotated g₁ g₂ g₃ g₄]
    change Submodule.span K (Set.range graphRot) = C
    exact hGraphRotSpan
  have hTailGraphSpan :
      Submodule.span K (Set.range (Sum.elim tail graphPaper)) = W :=
    span_sum_elim_eq_of_right_span_eq_of_sup_eq tail graphPaper hGraphPaperSpan hTailSup
  have hmod :
      ∀ s,
        AppendixA2.leftFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ s - graphPaper s ∈
          Submodule.span K (Set.range tail) := by
    intro s
    cases s with
    | inl s =>
        cases s with
        | inl s =>
            cases s with
            | inl i =>
                have hg : g₁ i = ((a₁ i, y₁ i), z₁ i) := by
                  simp [g₁, a₁, y₁, z₁,
                    threeWayAGraphLift_eq_coordinates C hdis ((d₁ i : Cdom) : Aimg)]
                change ((a₁ i, y₁ i), z₁ i) - g₁ i ∈
                  Submodule.span K (Set.range tail)
                rw [← hg]
                simp
            | inr i =>
                have h := (Submodule.span K (Set.range tail)).neg_mem (hmod₂ i)
                simpa [AppendixA2.leftFamily, graphPaper, a₂, y₂] using h
        | inr i =>
            have h := (Submodule.span K (Set.range tail)).neg_mem (hmod₃ i)
            simpa [AppendixA2.leftFamily, graphPaper, a₃, z₃] using h
    | inr i =>
        have h := (Submodule.span K (Set.range tail)).neg_mem (hmod₄ i)
        simpa [AppendixA2.leftFamily, graphPaper, a₄, σ₄] using h
  have hSevenSpan :
      Submodule.span K
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃
              a₄ σ₄ y₅ z₅ y₆ z₇)) =
        W := by
    calc
      Submodule.span K
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃
              a₄ σ₄ y₅ z₅ y₆ z₇)) =
          Submodule.span K (Set.range (Sum.elim tail graphPaper)) :=
            span_AppendixA2.sevenBlockFamily_eq_tail_graph_of_forall_sub_mem
              a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ graphPaper hmod
      _ = W := hTailGraphSpan
  exact ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, a₁, y₁, z₁, a₂, y₂, a₃, z₃, a₄,
    σ₄, y₅, z₅, y₆, z₇, hA, hY, hZ, hσ, hSevenSpan⟩


end Grassmann.Pseudorandom
