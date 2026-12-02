import Grassmann.Pseudorandom.AppendixA.A2.TailGraphKernelSplit

/-!
# Lemma A.2: residual pair maps and their kernels

Part of the proof of Lemma A.2 (Appendix A) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006): the basis `A₁ ∪ … ∪ A₇` of a subspace
`W ⊆ A ⊕ Y ⊕ Z` that §5.3 uses for `rowspan(M₄)`, with `A₁ = {a_i + y_j + z_k}`,
`A₂ = {a_i + y_j}`, `A₃ = {a_i + z_k}`, `A₄ = {a_i + σ}`, `A₅ = {y_j + z_k}`, `A₆ = {y_j}`,
`A₇ = {z_k}`. The *tail blocks* `(0, y₅, z₅), (0, y₆, 0), (0, 0, z₇)` are the families
`A₅, A₆, A₇`; the `Y`- and `Z`-tail spans are `Ytail = Span(y₅, y₆)` and
`Ztail = Span(z₅, z₇)`, and the tail span is the span of the tail blocks in `A × Y × Z`.

The residual pair map `AppendixA2.residualPairMap` sends a vector `d` of the `A`-image `D` of a
subspace `C` (on which the `A` projection is injective, so that `C` is a graph over `D`) to its
graph coordinates `(f d, g d)` modulo `Ytail` and `Ztail`. This module describes its image and
kernel, lifts independence of quotient coordinates to the corresponding `Y` and `Z` families,
and corrects graph lifts modulo the tail span to the shapes `(a, y, 0)`, `(a, 0, z)` and
`(a, σ, 0)` of `A₂`, `A₃` and `A₄`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

universe u v w x y₁ y₂ y₃ y₄ y₅ y₆ y₇

variable {R : Type u} {A : Type v} {Y : Type w} {Z : Type x}
variable [Ring R] [AddCommGroup A] [AddCommGroup Y] [AddCommGroup Z]
variable [Module R A] [Module R Y] [Module R Z]


@[simp] theorem AppendixA2.residualPairMap_apply
    {K : Type u} {D : Type y₁} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup D] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K D] [Module K Y₀] [Module K Z₀]
    (Ytail : Submodule K Y₀) (Ztail : Submodule K Z₀)
    (f : D →ₗ[K] Y₀) (g : D →ₗ[K] Z₀) (d : D) :
    AppendixA2.residualPairMap Ytail Ztail f g d =
      (Ytail.mkQ (f d), Ztail.mkQ (g d)) :=
  rfl

/-- The image of the residual pair map, the subspace of `(Y/Ytail) × (Z/Ztail)` to which Lemma A.1
is applied. -/
def AppendixA2.residualPairImage
    {K : Type u} {D : Type y₁} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup D] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K D] [Module K Y₀] [Module K Z₀]
    (Ytail : Submodule K Y₀) (Ztail : Submodule K Z₀)
    (f : D →ₗ[K] Y₀) (g : D →ₗ[K] Z₀) :
    Submodule K ((Y₀ ⧸ Ytail) × (Z₀ ⧸ Ztail)) :=
  LinearMap.range (AppendixA2.residualPairMap Ytail Ztail f g)

/--
The image of the residual pair map is finite-dimensional whenever its domain `D` is.
-/
theorem finiteDimensional_AppendixA2.residualPairImage_of_finite
    {K : Type u} {D : Type y₁} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup D] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K D] [Module K Y₀] [Module K Z₀] [FiniteDimensional K D]
    (Ytail : Submodule K Y₀) (Ztail : Submodule K Z₀)
    (f : D →ₗ[K] Y₀) (g : D →ₗ[K] Z₀) :
    FiniteDimensional K (AppendixA2.residualPairImage Ytail Ztail f g) := by
  let L := AppendixA2.residualPairMap Ytail Ztail f g
  let Img := AppendixA2.residualPairImage Ytail Ztail f g
  let LtoImg : D →ₗ[K] Img := L.codRestrict Img (by
    intro d
    exact ⟨d, rfl⟩)
  exact FiniteDimensional.of_surjective LtoImg (by
    intro q
    rcases q.2 with ⟨d, hd⟩
    exact ⟨d, Subtype.ext hd⟩)

theorem mem_AppendixA2.residualPairImage_iff
    {K : Type u} {D : Type y₁} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup D] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K D] [Module K Y₀] [Module K Z₀]
    (Ytail : Submodule K Y₀) (Ztail : Submodule K Z₀)
    (f : D →ₗ[K] Y₀) (g : D →ₗ[K] Z₀)
    {q : (Y₀ ⧸ Ytail) × (Z₀ ⧸ Ztail)} :
    q ∈ AppendixA2.residualPairImage Ytail Ztail f g ↔
      ∃ d : D, (Ytail.mkQ (f d), Ztail.mkQ (g d)) = q := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, hd⟩

/--
Residual-pair preimages give linearly independent `Y` coordinates once their
quotient `Y` coordinates are independent modulo the `A₅`/`A₆` tail span.
-/
theorem AppendixA2.yFamily_linearIndependent_of_residualPairMap
    {K : Type u} {D : Type y₁} {Y₀ : Type w} {Z₀ : Type x}
    {ι₁ : Type y₂} {ι₂ : Type y₃} {ι₅ : Type y₅} {ι₆ : Type y₆}
    [DivisionRing K] [AddCommGroup D] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K D] [Module K Y₀] [Module K Z₀]
    (Ztail : Submodule K Z₀)
    (f : D →ₗ[K] Y₀) (g : D →ₗ[K] Z₀)
    (d₁ : ι₁ → D) (d₂ : ι₂ → D)
    (y₅ : ι₅ → Y₀) (y₆ : ι₆ → Y₀)
    (qy₁ : ι₁ → Y₀ ⧸ Submodule.span K (Set.range (Sum.elim y₅ y₆)))
    (qz₁ : ι₁ → Z₀ ⧸ Ztail)
    (qy₂ : ι₂ → Y₀ ⧸ Submodule.span K (Set.range (Sum.elim y₅ y₆)))
    (hTail : LinearIndependent K (Sum.elim y₅ y₆))
    (hQuot : LinearIndependent K (Sum.elim qy₁ qy₂))
    (hd₁ : ∀ i,
      AppendixA2.residualPairMap
          (Submodule.span K (Set.range (Sum.elim y₅ y₆))) Ztail f g (d₁ i) =
        (qy₁ i, qz₁ i))
    (hd₂ : ∀ i,
      AppendixA2.residualPairMap
          (Submodule.span K (Set.range (Sum.elim y₅ y₆))) Ztail f g (d₂ i) =
        (qy₂ i, 0)) :
    LinearIndependent K
      (AppendixA2.yFamily (fun i => f (d₁ i)) (fun i => f (d₂ i)) y₅ y₆) := by
  have hfun :
      ((Submodule.span K (Set.range (Sum.elim y₅ y₆))).mkQ ∘
          Sum.elim (fun i => f (d₁ i)) (fun i => f (d₂ i))) =
        Sum.elim qy₁ qy₂ := by
    funext s
    cases s with
    | inl i =>
        exact congrArg Prod.fst (hd₁ i)
    | inr i =>
        exact congrArg Prod.fst (hd₂ i)
  have hQuot' :
      LinearIndependent K
        ((Submodule.span K (Set.range (Sum.elim y₅ y₆))).mkQ ∘
          Sum.elim (fun i => f (d₁ i)) (fun i => f (d₂ i))) := by
    rw [hfun]
    exact hQuot
  exact AppendixA2.yFamily_linearIndependent_of_quotient_span
    (R := K) (Y := Y₀) (fun i => f (d₁ i)) (fun i => f (d₂ i)) y₅ y₆ hTail hQuot'

/--
Residual-pair preimages give linearly independent `Z` coordinates once their
quotient `Z` coordinates are independent modulo the `A₅`/`A₇` tail span.
-/
theorem AppendixA2.zFamily_linearIndependent_of_residualPairMap
    {K : Type u} {D : Type y₁} {Y₀ : Type w} {Z₀ : Type x}
    {ι₁ : Type y₂} {ι₃ : Type y₃} {ι₅ : Type y₅} {ι₇ : Type y₇}
    [DivisionRing K] [AddCommGroup D] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K D] [Module K Y₀] [Module K Z₀]
    (Ytail : Submodule K Y₀)
    (f : D →ₗ[K] Y₀) (g : D →ₗ[K] Z₀)
    (d₁ : ι₁ → D) (d₃ : ι₃ → D)
    (z₅ : ι₅ → Z₀) (z₇ : ι₇ → Z₀)
    (qy₁ : ι₁ → Y₀ ⧸ Ytail)
    (qz₁ : ι₁ → Z₀ ⧸ Submodule.span K (Set.range (Sum.elim z₅ z₇)))
    (qz₃ : ι₃ → Z₀ ⧸ Submodule.span K (Set.range (Sum.elim z₅ z₇)))
    (hTail : LinearIndependent K (Sum.elim z₅ z₇))
    (hQuot : LinearIndependent K (Sum.elim qz₁ qz₃))
    (hd₁ : ∀ i,
      AppendixA2.residualPairMap Ytail
          (Submodule.span K (Set.range (Sum.elim z₅ z₇))) f g (d₁ i) =
        (qy₁ i, qz₁ i))
    (hd₃ : ∀ i,
      AppendixA2.residualPairMap Ytail
          (Submodule.span K (Set.range (Sum.elim z₅ z₇))) f g (d₃ i) =
        (0, qz₃ i)) :
    LinearIndependent K
      (AppendixA2.zFamily (fun i => g (d₁ i)) (fun i => g (d₃ i)) z₅ z₇) := by
  have hfun :
      ((Submodule.span K (Set.range (Sum.elim z₅ z₇))).mkQ ∘
          Sum.elim (fun i => g (d₁ i)) (fun i => g (d₃ i))) =
        Sum.elim qz₁ qz₃ := by
    funext s
    cases s with
    | inl i =>
        exact congrArg Prod.snd (hd₁ i)
    | inr i =>
        exact congrArg Prod.snd (hd₃ i)
  have hQuot' :
      LinearIndependent K
        ((Submodule.span K (Set.range (Sum.elim z₅ z₇))).mkQ ∘
          Sum.elim (fun i => g (d₁ i)) (fun i => g (d₃ i))) := by
    rw [hfun]
    exact hQuot
  exact AppendixA2.zFamily_linearIndependent_of_quotient_span
    (R := K) (Z := Z₀) (fun i => g (d₁ i)) (fun i => g (d₃ i)) z₅ z₇ hTail hQuot'

/--
Correcting the residual `A₂` representatives by `Y`-tail vectors preserves independence of the
Lemma A.2 `Y`-coordinate family: if `f (d₂ i) - y₂ i ∈ Ytail` for all `i`, then the family
`f ∘ d₁, y₂, y₅, y₆` is linearly independent. This passes from quotient preimages to the `Y`
coordinates `y₂` of the block `A₂`.
-/
theorem AppendixA2.yFamily_linearIndependent_of_residualPairMap_corrected
    {K : Type u} {D : Type y₁} {Y₀ : Type w} {Z₀ : Type x}
    {ι₁ : Type y₂} {ι₂ : Type y₃} {ι₅ : Type y₅} {ι₆ : Type y₆}
    [DivisionRing K] [AddCommGroup D] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K D] [Module K Y₀] [Module K Z₀]
    (Ztail : Submodule K Z₀)
    (f : D →ₗ[K] Y₀) (g : D →ₗ[K] Z₀)
    (d₁ : ι₁ → D) (d₂ : ι₂ → D) (y₂ : ι₂ → Y₀)
    (y₅ : ι₅ → Y₀) (y₆ : ι₆ → Y₀)
    (qy₁ : ι₁ → Y₀ ⧸ Submodule.span K (Set.range (Sum.elim y₅ y₆)))
    (qz₁ : ι₁ → Z₀ ⧸ Ztail)
    (qy₂ : ι₂ → Y₀ ⧸ Submodule.span K (Set.range (Sum.elim y₅ y₆)))
    (hTail : LinearIndependent K (Sum.elim y₅ y₆))
    (hQuot : LinearIndependent K (Sum.elim qy₁ qy₂))
    (hd₁ : ∀ i,
      AppendixA2.residualPairMap
          (Submodule.span K (Set.range (Sum.elim y₅ y₆))) Ztail f g (d₁ i) =
        (qy₁ i, qz₁ i))
    (hd₂ : ∀ i,
      AppendixA2.residualPairMap
          (Submodule.span K (Set.range (Sum.elim y₅ y₆))) Ztail f g (d₂ i) =
        (qy₂ i, 0))
    (hy₂ : ∀ i, f (d₂ i) - y₂ i ∈
      Submodule.span K (Set.range (Sum.elim y₅ y₆))) :
    LinearIndependent K
      (AppendixA2.yFamily (fun i => f (d₁ i)) y₂ y₅ y₆) := by
  let Ytail : Submodule K Y₀ := Submodule.span K (Set.range (Sum.elim y₅ y₆))
  have hy₁quot : ∀ i, Ytail.mkQ (f (d₁ i)) = qy₁ i := by
    intro i
    exact congrArg Prod.fst (hd₁ i)
  have hy₂quot : ∀ i, Ytail.mkQ (y₂ i) = qy₂ i := by
    intro i
    have hfd : Ytail.mkQ (f (d₂ i)) = qy₂ i := congrArg Prod.fst (hd₂ i)
    have hzero : Ytail.mkQ (f (d₂ i) - y₂ i) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hy₂ i
    have hsub : Ytail.mkQ (f (d₂ i)) - Ytail.mkQ (y₂ i) = 0 := by
      simpa using hzero
    exact (sub_eq_zero.mp hsub).symm.trans hfd
  exact AppendixA2.yFamily_linearIndependent_of_quotient_eq
    (R := K) (Y := Y₀) (fun i => f (d₁ i)) y₂ y₅ y₆ qy₁ qy₂
    hTail hQuot hy₁quot hy₂quot

/--
Correcting the residual `A₃` representatives by `Z`-tail vectors preserves independence of the
Lemma A.2 `Z`-coordinate family. This is the `Z`-coordinate analogue of the corrected `A₂`
statement above.
-/
theorem AppendixA2.zFamily_linearIndependent_of_residualPairMap_corrected
    {K : Type u} {D : Type y₁} {Y₀ : Type w} {Z₀ : Type x}
    {ι₁ : Type y₂} {ι₃ : Type y₃} {ι₅ : Type y₅} {ι₇ : Type y₇}
    [DivisionRing K] [AddCommGroup D] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K D] [Module K Y₀] [Module K Z₀]
    (Ytail : Submodule K Y₀)
    (f : D →ₗ[K] Y₀) (g : D →ₗ[K] Z₀)
    (d₁ : ι₁ → D) (d₃ : ι₃ → D) (z₃ : ι₃ → Z₀)
    (z₅ : ι₅ → Z₀) (z₇ : ι₇ → Z₀)
    (qy₁ : ι₁ → Y₀ ⧸ Ytail)
    (qz₁ : ι₁ → Z₀ ⧸ Submodule.span K (Set.range (Sum.elim z₅ z₇)))
    (qz₃ : ι₃ → Z₀ ⧸ Submodule.span K (Set.range (Sum.elim z₅ z₇)))
    (hTail : LinearIndependent K (Sum.elim z₅ z₇))
    (hQuot : LinearIndependent K (Sum.elim qz₁ qz₃))
    (hd₁ : ∀ i,
      AppendixA2.residualPairMap Ytail
          (Submodule.span K (Set.range (Sum.elim z₅ z₇))) f g (d₁ i) =
        (qy₁ i, qz₁ i))
    (hd₃ : ∀ i,
      AppendixA2.residualPairMap Ytail
          (Submodule.span K (Set.range (Sum.elim z₅ z₇))) f g (d₃ i) =
        (0, qz₃ i))
    (hz₃ : ∀ i, g (d₃ i) - z₃ i ∈
      Submodule.span K (Set.range (Sum.elim z₅ z₇))) :
    LinearIndependent K
      (AppendixA2.zFamily (fun i => g (d₁ i)) z₃ z₅ z₇) := by
  let Ztail : Submodule K Z₀ := Submodule.span K (Set.range (Sum.elim z₅ z₇))
  have hz₁quot : ∀ i, Ztail.mkQ (g (d₁ i)) = qz₁ i := by
    intro i
    exact congrArg Prod.snd (hd₁ i)
  have hz₃quot : ∀ i, Ztail.mkQ (z₃ i) = qz₃ i := by
    intro i
    have hgd : Ztail.mkQ (g (d₃ i)) = qz₃ i := congrArg Prod.snd (hd₃ i)
    have hzero : Ztail.mkQ (g (d₃ i) - z₃ i) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hz₃ i
    have hsub : Ztail.mkQ (g (d₃ i)) - Ztail.mkQ (z₃ i) = 0 := by
      simpa using hzero
    exact (sub_eq_zero.mp hsub).symm.trans hgd
  exact AppendixA2.zFamily_linearIndependent_of_quotient_eq
    (R := K) (Z := Z₀) (fun i => g (d₁ i)) z₃ z₅ z₇ qz₁ qz₃
    hTail hQuot hz₁quot hz₃quot

/-- A residual-pair equation with zero `Z` quotient puts the original `Z` coordinate in `Ztail`. -/
theorem snd_mem_of_AppendixA2.residualPairMap_eq_right_zero
    {K : Type u} {D : Type y₁} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup D] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K D] [Module K Y₀] [Module K Z₀]
    (Ytail : Submodule K Y₀) (Ztail : Submodule K Z₀)
    (f : D →ₗ[K] Y₀) (g : D →ₗ[K] Z₀)
    {d : D} {qy : Y₀ ⧸ Ytail}
    (hd : AppendixA2.residualPairMap Ytail Ztail f g d = (qy, 0)) :
    g d ∈ Ztail := by
  have hz : Ztail.mkQ (g d) = 0 := congrArg Prod.snd hd
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
  exact hz

/-- A residual-pair equation with zero `Y` quotient puts the original `Y` coordinate in `Ytail`. -/
theorem fst_mem_of_AppendixA2.residualPairMap_eq_left_zero
    {K : Type u} {D : Type y₁} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup D] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K D] [Module K Y₀] [Module K Z₀]
    (Ytail : Submodule K Y₀) (Ztail : Submodule K Z₀)
    (f : D →ₗ[K] Y₀) (g : D →ₗ[K] Z₀)
    {d : D} {qz : Z₀ ⧸ Ztail}
    (hd : AppendixA2.residualPairMap Ytail Ztail f g d = (0, qz)) :
    f d ∈ Ytail := by
  have hy : Ytail.mkQ (f d) = 0 := congrArg Prod.fst hd
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
  exact hy

/--
A graph lift whose residual `Z` quotient is zero is congruent modulo the tail span to an
`A₂`-type vector `(a, y₂, 0)`.
-/
theorem exists_y2_graphLift_sub_A2_mem_span_tail_of_residualPairMap_right_zero
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (y₅ : ι₅ → Y₀) (z₅ : ι₅ → Z₀) (y₆ : ι₆ → Y₀) (z₇ : ι₇ → Z₀)
    (a : threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)
    {qy : Y₀ ⧸ Submodule.span K (Set.range (Sum.elim y₅ y₆))}
    (hres :
      AppendixA2.residualPairMap
          (Submodule.span K (Set.range (Sum.elim y₅ y₆)))
          (Submodule.span K (Set.range (Sum.elim z₅ z₇)))
          (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis) a =
        (qy, 0)) :
    ∃ y₂ : Y₀,
      threeWayAGraphYMap C hdis a - y₂ ∈
          Submodule.span K (Set.range (Sum.elim y₅ y₆)) ∧
        threeWayAGraphLift C hdis a - (((a : A₀), y₂), 0) ∈
          Submodule.span K
            (Set.range (AppendixA2.tailFamily (A := A₀) y₅ z₅ y₆ z₇)) := by
  have hz :
      threeWayAGraphZMap C hdis a ∈
        Submodule.span K (Set.range (Sum.elim z₅ z₇)) :=
    snd_mem_of_AppendixA2.residualPairMap_eq_right_zero
      (Submodule.span K (Set.range (Sum.elim y₅ y₆)))
      (Submodule.span K (Set.range (Sum.elim z₅ z₇)))
      (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis) hres
  rcases exists_y2_sub_mem_tail_and_sub_A2_mem_span_tail
      (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)
      y₅ z₅ y₆ z₇ (a : A₀) (threeWayAGraphYMap C hdis a) hz with
    ⟨y₂, hy₂, hmem⟩
  refine ⟨y₂, hy₂, ?_⟩
  rw [threeWayAGraphLift_eq_coordinates C hdis a]
  exact hmem

/--
A graph lift whose residual `Y` quotient is zero is congruent modulo the tail span to an
`A₃`-type vector `(a, 0, z₃)`.
-/
theorem exists_z3_graphLift_sub_A3_mem_span_tail_of_residualPairMap_left_zero
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (y₅ : ι₅ → Y₀) (z₅ : ι₅ → Z₀) (y₆ : ι₆ → Y₀) (z₇ : ι₇ → Z₀)
    (a : threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)
    {qz : Z₀ ⧸ Submodule.span K (Set.range (Sum.elim z₅ z₇))}
    (hres :
      AppendixA2.residualPairMap
          (Submodule.span K (Set.range (Sum.elim y₅ y₆)))
          (Submodule.span K (Set.range (Sum.elim z₅ z₇)))
          (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis) a =
        (0, qz)) :
    ∃ z₃ : Z₀,
      threeWayAGraphZMap C hdis a - z₃ ∈
          Submodule.span K (Set.range (Sum.elim z₅ z₇)) ∧
        threeWayAGraphLift C hdis a - (((a : A₀), 0), z₃) ∈
          Submodule.span K
            (Set.range (AppendixA2.tailFamily (A := A₀) y₅ z₅ y₆ z₇)) := by
  have hy :
      threeWayAGraphYMap C hdis a ∈
        Submodule.span K (Set.range (Sum.elim y₅ y₆)) :=
    fst_mem_of_AppendixA2.residualPairMap_eq_left_zero
      (Submodule.span K (Set.range (Sum.elim y₅ y₆)))
      (Submodule.span K (Set.range (Sum.elim z₅ z₇)))
      (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis) hres
  rcases exists_z3_sub_mem_tail_and_sub_A3_mem_span_tail
      (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)
      y₅ z₅ y₆ z₇ (a : A₀) (threeWayAGraphZMap C hdis a) hy with
    ⟨z₃, hz₃, hmem⟩
  refine ⟨z₃, hz₃, ?_⟩
  rw [threeWayAGraphLift_eq_coordinates C hdis a]
  exact hmem

/--
A graph lift whose two residual coordinates lie in the tail spans is congruent modulo the tail
span to an `A₄`-type vector `(a, σ, 0)`, with `σ` in the span of the `A₅` `Y` coordinates `y₅`.
-/
theorem exists_sigma_graphLift_sub_A4_mem_span_tail_of_mem_tail
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (y₅ : ι₅ → Y₀) (z₅ : ι₅ → Z₀) (y₆ : ι₆ → Y₀) (z₇ : ι₇ → Z₀)
    (a : threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)
    (hy : threeWayAGraphYMap C hdis a ∈
      Submodule.span K (Set.range (Sum.elim y₅ y₆)))
    (hz : threeWayAGraphZMap C hdis a ∈
      Submodule.span K (Set.range (Sum.elim z₅ z₇))) :
    ∃ σ : Y₀,
      σ ∈ Submodule.span K (Set.range y₅) ∧
        threeWayAGraphLift C hdis a - (((a : A₀), σ), 0) ∈
          Submodule.span K
            (Set.range (AppendixA2.tailFamily (A := A₀) y₅ z₅ y₆ z₇)) := by
  rcases exists_sigma_mem_y5_span_and_sub_A4_mem_span_tail
      (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)
      y₅ z₅ y₆ z₇ (a : A₀) hy hz with
    ⟨σ, hσ, hmem⟩
  refine ⟨σ, hσ, ?_⟩
  rw [threeWayAGraphLift_eq_coordinates C hdis a]
  exact hmem

/-- The kernel of the residual pair map is the intersection of the two residual kernels. -/
theorem AppendixA2.residualPairMap_ker
    {K : Type u} {D : Type y₁} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup D] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K D] [Module K Y₀] [Module K Z₀]
    (Ytail : Submodule K Y₀) (Ztail : Submodule K Z₀)
    (f : D →ₗ[K] Y₀) (g : D →ₗ[K] Z₀) :
    LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g) =
      LinearMap.ker (Ytail.mkQ.comp f) ⊓ LinearMap.ker (Ztail.mkQ.comp g) := by
  ext d
  constructor
  · intro hd
    constructor
    · change Ytail.mkQ (f d) = 0
      exact congrArg Prod.fst hd
    · change Ztail.mkQ (g d) = 0
      exact congrArg Prod.snd hd
  · rintro ⟨hy, hz⟩
    change (Ytail.mkQ (f d), Ztail.mkQ (g d)) = 0
    ext <;> assumption

/-- Kernel membership for the residual pair map in tail-coordinate terms. -/
theorem mem_AppendixA2.residualPairMap_ker_iff
    {K : Type u} {D : Type y₁} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup D] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K D] [Module K Y₀] [Module K Z₀]
    (Ytail : Submodule K Y₀) (Ztail : Submodule K Z₀)
    (f : D →ₗ[K] Y₀) (g : D →ₗ[K] Z₀) {d : D} :
    d ∈ LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g) ↔
      f d ∈ Ytail ∧ g d ∈ Ztail := by
  constructor
  · intro hd
    have hy : Ytail.mkQ (f d) = 0 := congrArg Prod.fst hd
    have hz : Ztail.mkQ (g d) = 0 := congrArg Prod.snd hd
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
    exact ⟨hy, hz⟩
  · rintro ⟨hy, hz⟩
    have hy0 : Ytail.mkQ (f d) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hy
    have hz0 : Ztail.mkQ (g d) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hz
    change (Ytail.mkQ (f d), Ztail.mkQ (g d)) = 0
    ext <;> assumption

/--
Every kernel element of the residual pair map is a graph-domain input that can be corrected to
`A₄` form `(a, σ, 0)`, with `σ` in the span of the `A₅` `Y` coordinates, modulo the tail span.
-/
theorem exists_sigma_graphLift_sub_A4_mem_span_tail_of_residualPairKernel
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (y₅ : ι₅ → Y₀) (z₅ : ι₅ → Z₀) (y₆ : ι₆ → Y₀) (z₇ : ι₇ → Z₀)
    (a : LinearMap.ker
      (AppendixA2.residualPairMap
        (Submodule.span K (Set.range (Sum.elim y₅ y₆)))
        (Submodule.span K (Set.range (Sum.elim z₅ z₇)))
        (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis))) :
    ∃ σ : Y₀,
      σ ∈ Submodule.span K (Set.range y₅) ∧
        threeWayAGraphLift C hdis
            (a : threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C) -
            ((((a : threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C) : A₀),
              σ), 0) ∈
          Submodule.span K
            (Set.range (AppendixA2.tailFamily (A := A₀) y₅ z₅ y₆ z₇)) := by
  have hmem :=
    (mem_AppendixA2.residualPairMap_ker_iff
      (Submodule.span K (Set.range (Sum.elim y₅ y₆)))
      (Submodule.span K (Set.range (Sum.elim z₅ z₇)))
      (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis)).mp a.2
  exact exists_sigma_graphLift_sub_A4_mem_span_tail_of_mem_tail
    C hdis y₅ z₅ y₆ z₇
    (a : threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)
    hmem.1 hmem.2

/--
The residual-pair kernel has a complement on which the residual pair map is injective and whose
image is the full residual image.
-/
theorem AppendixA2.exists_ResidualPairKernelComplement
    {K : Type u} {D : Type y₁} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup D] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K D] [Module K Y₀] [Module K Z₀]
    (Ytail : Submodule K Y₀) (Ztail : Submodule K Z₀)
    (f : D →ₗ[K] Y₀) (g : D →ₗ[K] Z₀) :
    ∃ C : Submodule K D,
      Disjoint C (LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g)) ∧
        LinearMap.ker (AppendixA2.residualPairMap Ytail Ztail f g) ⊔ C = ⊤ ∧
          C.map (AppendixA2.residualPairMap Ytail Ztail f g) =
            AppendixA2.residualPairImage Ytail Ztail f g ∧
            Function.Injective
              (fun x : C => AppendixA2.residualPairMap Ytail Ztail f g (x : D)) := by
  let L := AppendixA2.residualPairMap Ytail Ztail f g
  rcases exists_inf_complement_inside (LinearMap.ker L) (⊤ : Submodule K D) with
    ⟨C, _hCtop, hdis, hsup⟩
  have hdis' : Disjoint C (LinearMap.ker L) := by
    simpa [inf_of_le_left (show LinearMap.ker L ≤ (⊤ : Submodule K D) from le_top)]
      using hdis.symm
  have hsup' : LinearMap.ker L ⊔ C = ⊤ := by
    simpa [inf_of_le_left (show LinearMap.ker L ≤ (⊤ : Submodule K D) from le_top)]
      using hsup
  refine ⟨C, hdis', hsup', ?_, ?_⟩
  · exact linearMap_map_eq_range_of_ker_sup_eq_top L hsup'
  · exact linearMap_injective_on_submodule_of_disjoint_ker L hdis'


end Grassmann.Pseudorandom
