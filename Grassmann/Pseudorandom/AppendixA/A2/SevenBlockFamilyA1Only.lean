import Grassmann.Pseudorandom.AppendixA.A2.ResidualPairKernelPreimageBasis

/-!
# Lemma A.2: existence of the seven-block family

Lemma A.2 (Appendix A) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), in existence form: every finite-dimensional subspace `W`
of a three-way product `A × Y × Z` is spanned by a finite family in the seven support patterns
`A₁ = {a_i + y_j + z_k}`, `A₂ = {a_i + y_j}`, `A₃ = {a_i + z_k}`, `A₄ = {a_i + σ}`,
`A₅ = {y_j + z_k}`, `A₆ = {y_j}`, `A₇ = {z_k}` of the lemma, with independent coordinate
families (`AppendixA2.exists_fin_sevenBlockFamily`). Section 5.3 applies the lemma to
`rowspan(M₄)` to obtain the first seven families of the basis (19).

The formal proof splits `W` into the *tail blocks* `A₅, A₆, A₇`, which span the part of `W` with
zero `A` coordinate, and the *graph part*: the lifts of a basis of the `A`-image of a complement
`C` on which the `A` projection is injective. The file also proves the special case in which the
graph part can serve as the block `A₁` by itself
(`AppendixA2.exists_fin_sevenBlockFamily_of_tailGraphA1`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

universe u v w x y₁ y₂ y₃ y₄ y₅ y₆ y₇

variable {R : Type u} {A : Type v} {Y : Type w} {Z : Type x}
variable [Ring R] [AddCommGroup A] [AddCommGroup Y] [AddCommGroup Z]
variable [Module R A] [Module R Y] [Module R Z]

/--
When `A₁` is the only nonempty block among `A₁, …, A₄`, the `A`-coordinate family
`AppendixA2.aFamily` is linearly independent as soon as `a₁` is.
-/
theorem AppendixA2.aFamily_linearIndependent_A1Only
    {K : Type u} {A₀ : Type v} {ι₁ : Type y₁}
    [DivisionRing K] [AddCommGroup A₀] [Module K A₀]
    (a₁ : ι₁ → A₀) (ha₁ : LinearIndependent K a₁) :
    LinearIndependent K
      (AppendixA2.aFamily a₁ (Empty.elim : Empty → A₀)
        (Empty.elim : Empty → A₀) (Empty.elim : Empty → A₀)) := by
  let e : ((((ι₁ ⊕ Empty) ⊕ Empty) ⊕ Empty) ≃ ι₁) := {
    toFun := fun s =>
      match s with
      | Sum.inl (Sum.inl (Sum.inl i)) => i
      | Sum.inl (Sum.inl (Sum.inr i)) => Empty.elim i
      | Sum.inl (Sum.inr i) => Empty.elim i
      | Sum.inr i => Empty.elim i
    invFun := fun i => Sum.inl (Sum.inl (Sum.inl i))
    left_inv := by
      intro s
      cases s with
      | inl s =>
          cases s with
          | inl s =>
              cases s with
              | inl i =>
                  rfl
              | inr i =>
                  cases i
          | inr i =>
              cases i
      | inr i =>
          cases i
    right_inv := by
      intro i
      rfl
  }
  have hfun :
      AppendixA2.aFamily a₁ (Empty.elim : Empty → A₀)
          (Empty.elim : Empty → A₀) (Empty.elim : Empty → A₀) =
        a₁ ∘ e := by
    funext s
    cases s with
    | inl s =>
        cases s with
        | inl s =>
            cases s with
            | inl i =>
                rfl
            | inr i =>
                cases i
        | inr i =>
            cases i
    | inr i =>
        cases i
  rw [hfun]
  exact ha₁.comp e e.injective

/--
The seven-block conclusion of Lemma A.2 in the case where the graph part can serve as the
block `A₁`. Suppose `W` is spanned by the tail blocks `y₅, z₅, y₆, z₇` together with the graph
lifts of a basis `a` of the `A`-image of `C` (the `A` projection being injective on `C`), and
the graph `Y` and `Z` coordinates of `a`, joined with the tail coordinates, are linearly
independent. Then `W` is spanned by a finite seven-block family satisfying the coordinate
independence conditions of `AppendixA2.exists_fin_sevenBlockFamily` (the proof takes the graph
lifts as `A₁` and leaves `A₂, A₃, A₄` empty).
-/
theorem AppendixA2.exists_fin_sevenBlockFamily_of_tailGraphA1
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇} {ιA : Type y₁}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    [Fintype ι₅] [Fintype ι₆] [Fintype ι₇] [Fintype ιA]
    (W C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (y₅ : ι₅ → Y₀) (z₅ : ι₅ → Z₀) (y₆ : ι₆ → Y₀) (z₇ : ι₇ → Z₀)
    (a : Module.Basis ιA K
      (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C))
    (hYall : LinearIndependent K
      (AppendixA2.yFamily
        (fun i : ιA => threeWayAGraphYMap C hdis (a i))
        (Empty.elim : Empty → Y₀) y₅ y₆))
    (hZall : LinearIndependent K
      (AppendixA2.zFamily
        (fun i : ιA => threeWayAGraphZMap C hdis (a i))
        (Empty.elim : Empty → Z₀) z₅ z₇))
    (hspan :
      Submodule.span K
          (Set.range (AppendixA2.tailGraphFamily C hdis y₅ z₅ y₆ z₇ a)) =
        W) :
    ∃ n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ,
      ∃ (a₁ : Fin n₁ → A₀) (y₁ : Fin n₁ → Y₀) (z₁ : Fin n₁ → Z₀),
      ∃ (a₂ : Fin n₂ → A₀) (y₂ : Fin n₂ → Y₀),
      ∃ (a₃ : Fin n₃ → A₀) (z₃ : Fin n₃ → Z₀),
      ∃ (a₄ : Fin n₄ → A₀) (σ₄ : Fin n₄ → Y₀),
      ∃ (y₅ : Fin n₅ → Y₀) (z₅ : Fin n₅ → Z₀),
      ∃ (y₆ : Fin n₆ → Y₀) (z₇ : Fin n₇ → Z₀),
        LinearIndependent K (AppendixA2.aFamily a₁ a₂ a₃ a₄) ∧
          LinearIndependent K (AppendixA2.yFamily y₁ y₂ y₅ y₆) ∧
            LinearIndependent K (AppendixA2.zFamily z₁ z₃ z₅ z₇) ∧
              (∀ i,
                σ₄ i ∈ Submodule.span K (Set.range (Sum.elim y₁ y₅))) ∧
                Submodule.span K
                    (Set.range
                      (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃
                        a₄ σ₄ y₅ z₅ y₆ z₇)) =
                  W := by
  let a₁ : ιA → A₀ := fun i => ((a i :
    threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C) : A₀)
  let y₁ : ιA → Y₀ := fun i => threeWayAGraphYMap C hdis (a i)
  let z₁ : ιA → Z₀ := fun i => threeWayAGraphZMap C hdis (a i)
  let a₂ : Empty → A₀ := Empty.elim
  let y₂ : Empty → Y₀ := Empty.elim
  let a₃ : Empty → A₀ := Empty.elim
  let z₃ : Empty → Z₀ := Empty.elim
  let a₄ : Empty → A₀ := Empty.elim
  let σ₄ : Empty → Y₀ := Empty.elim
  have hA₁ : LinearIndependent K a₁ := by
    simpa [a₁] using linearIndependent_threeWayAImage_basis_coe C a
  have hA : LinearIndependent K (AppendixA2.aFamily a₁ a₂ a₃ a₄) := by
    simpa [a₂, a₃, a₄] using
      AppendixA2.aFamily_linearIndependent_A1Only (K := K) a₁ hA₁
  have hY : LinearIndependent K (AppendixA2.yFamily y₁ y₂ y₅ y₆) := by
    simpa [y₁, y₂] using hYall
  have hZ : LinearIndependent K (AppendixA2.zFamily z₁ z₃ z₅ z₇) := by
    simpa [z₁, z₃] using hZall
  have hσ : ∀ i, σ₄ i ∈ Submodule.span K (Set.range (Sum.elim y₁ y₅)) := by
    intro i
    cases i
  have hRange :
      Set.range
          (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄
            y₅ z₅ y₆ z₇) =
        Set.range (AppendixA2.tailGraphFamily C hdis y₅ z₅ y₆ z₇ a) := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      cases s with
      | inl s =>
          cases s with
          | inl s =>
              cases s with
              | inl s =>
                  cases s with
                  | inl i =>
                      refine ⟨Sum.inr i, ?_⟩
                      simp [AppendixA2.tailGraphFamily, AppendixA2.sevenBlockFamily,
                        AppendixA2.leftFamily, a₁, y₁, z₁,
                        threeWayAGraphLift_eq_coordinates C hdis (a i)]
                  | inr i =>
                      cases i
              | inr i =>
                  cases i
          | inr i =>
              cases i
      | inr s =>
          exact ⟨Sum.inl s, rfl⟩
    · rintro ⟨s, rfl⟩
      cases s with
      | inl s =>
          exact ⟨Sum.inr s, rfl⟩
      | inr i =>
          refine ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl i))), ?_⟩
          simp [AppendixA2.tailGraphFamily, AppendixA2.sevenBlockFamily,
            AppendixA2.leftFamily, a₁, y₁, z₁,
            threeWayAGraphLift_eq_coordinates C hdis (a i)]
  have hSevenSpan :
      Submodule.span K
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄
              y₅ z₅ y₆ z₇)) =
        W := by
    rw [hRange, hspan]
  exact AppendixA2.exists_fin_sevenBlockFamily_of_fintype
    (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W
    a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ hA hY hZ hσ hSevenSpan

/--
Lemma A.2 of TR18-006, existence form.

Every finite-dimensional subspace `W` of the three-way product `A × Y × Z` is spanned by a
finite family in the seven displayed support patterns, such that the first four blocks have
linearly independent `A` coordinates, the `Y` coordinates `y₁, y₂, y₅, y₆` and the `Z`
coordinates `z₁, z₃, z₅, z₇` are linearly independent, and each correction term `σ₄ i` of the
`A₄` block lies in the span of the `Y` coordinates of the `A₁` and `A₅` blocks, as in the
paper. Such a family is linearly independent, hence a basis of `W`
(`AppendixA2.sevenBlockFamily_linearIndependent`).

The proof splits `W` into tail blocks and a complement `C` on which the `A` projection is
injective (`AppendixA2.exists_fin_tailGraphFamily`), chooses a kernel-plus-preimage basis of the
`A`-image of `C` (`AppendixA2.exists_ResidualPair_fin_kernelPreimageBasis`), and assembles the
blocks with `AppendixA2.exists_fin_sevenBlockFamily_of_residualData`.
-/
theorem AppendixA2.exists_fin_sevenBlockFamily
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K]
    [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (W : Submodule K (ThreeWayProduct A₀ Y₀ Z₀)) [Module.Finite K ↥W] :
    ∃ n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ,
      ∃ (a₁ : Fin n₁ → A₀) (y₁ : Fin n₁ → Y₀) (z₁ : Fin n₁ → Z₀),
      ∃ (a₂ : Fin n₂ → A₀) (y₂ : Fin n₂ → Y₀),
      ∃ (a₃ : Fin n₃ → A₀) (z₃ : Fin n₃ → Z₀),
      ∃ (a₄ : Fin n₄ → A₀) (σ₄ : Fin n₄ → Y₀),
      ∃ (y₅ : Fin n₅ → Y₀) (z₅ : Fin n₅ → Z₀),
      ∃ (y₆ : Fin n₆ → Y₀) (z₇ : Fin n₇ → Z₀),
        LinearIndependent K (AppendixA2.aFamily a₁ a₂ a₃ a₄) ∧
          LinearIndependent K (AppendixA2.yFamily y₁ y₂ y₅ y₆) ∧
            LinearIndependent K (AppendixA2.zFamily z₁ z₃ z₅ z₇) ∧
              (∀ i,
                σ₄ i ∈ Submodule.span K (Set.range (Sum.elim y₁ y₅))) ∧
                Submodule.span K
                    (Set.range
                      (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃
                        a₄ σ₄ y₅ z₅ y₆ z₇)) =
                  W := by
  rcases AppendixA2.exists_fin_tailGraphFamily
      (K := K) (A₀ := A₀) (Y₀ := Y₀) (Z₀ := Z₀) W with
    ⟨C, hdis, n₅, n₆, n₇, nA, y₅, z₅, y₆, z₇, a, _hC, _hSup,
      hYtail, hZtail, _hTailGraphLI, hTailGraphSpan⟩
  let Aimg : Submodule K A₀ :=
    threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C
  have hTailSup :
      Submodule.span K
          (Set.range (AppendixA2.tailFamily (A := A₀) y₅ z₅ y₆ z₇)) ⊔ C =
        W :=
    sup_span_AppendixA2.tailFamily_eq_of_tailGraph_span
      W C hdis y₅ z₅ y₆ z₇ a hTailGraphSpan
  have : FiniteDimensional K Aimg := by
    exact a.finiteDimensional_of_finite
  rcases AppendixA2.exists_ResidualPair_fin_kernelPreimageBasis
      (K := K) (D := Aimg) (Y₀ := Y₀) (Z₀ := Z₀)
      (Submodule.span K (Set.range (Sum.elim y₅ y₆)))
      (Submodule.span K (Set.range (Sum.elim z₅ z₇)))
      (threeWayAGraphYMap C hdis) (threeWayAGraphZMap C hdis) with
    ⟨Cdom, _hCdomDis, _hCdomSup, n₄, n₁, n₂, n₃, k, qy₁, qz₁, qy₂, qz₃,
      d₁, d₂, d₃, hYquot, hZquot, _hResSpan, _hkLI, _hkSpan, _hkMem,
      _hdLI, _hdSpan, hAllLI, hAllSpan, hd₁, hd₂, hd₃⟩
  exact AppendixA2.exists_fin_sevenBlockFamily_of_residualData
    (K := K) (A₀ := A₀) (Y₀ := Y₀) (Z₀ := Z₀)
    W C hdis y₅ z₅ y₆ z₇ hTailSup Cdom k qy₁ qz₁ qy₂ qz₃ d₁ d₂ d₃
    hYtail hZtail hYquot hZquot hAllLI hAllSpan hd₁ hd₂ hd₃


end Grassmann.Pseudorandom
