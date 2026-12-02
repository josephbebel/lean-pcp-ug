import Grassmann.Pseudorandom.AppendixA.A2.SevenBlockFamilyA1Only
import Grassmann.Pseudorandom.NormalForm.Pullback.Basis

/-!
# Lemma 5.2: pulling the seven Lemma A.2 blocks back to the rowspace

The proof of Lemma 5.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), applies Lemma A.2 of Appendix A to the image of a
rowspace `W` under a quotient map `q : W → A × Y × Z`, which yields seven blocks of vectors
spanning `range q` (the families `A₁, …, A₇` of basis (19), built from `a + y + z`, `a + y`,
`a + z`, `a`, `y + z`, `y`, `z` vectors). It then lifts these blocks back to `W` and completes
them by a basis of `ker q`.

This file proves the linear algebra of that step: the lifted blocks are linearly independent in
the ambient space `E`, still span `range q` after projection, and together with a basis of
`ker q` form a basis of `W` (`FourCorrelation.Lemma52.sevenBlockPullbackCompletionBasis`). Hence
`dim W` is the sum of the seven block sizes and `dim ker q`
(`FourCorrelation.Lemma52.finrank_eq_sevenBlock_card_add_kernel`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v w x y u₁ u₂ u₃ u₄ u₅ u₆ u₇ uκ

variable {K : Type u} {E : Type v} {A : Type w} {Y : Type x} {Z : Type y}
variable [DivisionRing K]
variable [AddCommGroup E] [AddCommGroup A] [AddCommGroup Y] [AddCommGroup Z]
variable [Module K E] [Module K A] [Module K Y] [Module K Z]

/-- The index type `(((ι₁ ⊕ ι₂) ⊕ ι₃) ⊕ ι₄) ⊕ ((ι₅ ⊕ ι₆) ⊕ ι₇)` of the seven blocks of
Lemma 5.2. -/
abbrev FourCorrelation.Lemma52.SevenBlockIndex
    (ι₁ : Type u₁) (ι₂ : Type u₂) (ι₃ : Type u₃) (ι₄ : Type u₄)
    (ι₅ : Type u₅) (ι₆ : Type u₆) (ι₇ : Type u₇) :=
  ((((ι₁ ⊕ ι₂) ⊕ ι₃) ⊕ ι₄) ⊕ ((ι₅ ⊕ ι₆) ⊕ ι₇))

section Lemma52

variable {ι₁ : Type u₁} {ι₂ : Type u₂} {ι₃ : Type u₃} {ι₄ : Type u₄}
variable {ι₅ : Type u₅} {ι₆ : Type u₆} {ι₇ : Type u₇} {κ : Type uκ}

/--
Lemma 5.2, the basis of `W`: if `lift` lifts the seven Lemma A.2 blocks through the quotient
map `q : W → A × Y × Z`, the blocks span `range q` and have linearly independent `A`-, `Y`- and
`Z`-components, and `kernel` is a basis of `ker q`, then the lifted blocks together with
`kernel` form a basis of `W`.
-/
noncomputable def FourCorrelation.Lemma52.sevenBlockPullbackCompletionBasis
    (W : Submodule K E)
    (q : W →ₗ[K] ThreeWayProduct A Y Z)
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y)
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    (lift : FourCorrelation.Lemma52.SevenBlockIndex ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ → W)
    (kernel : κ → W)
    (hlift :
      q ∘ lift =
        AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇)
    (hspan :
      Submodule.span K
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇)) =
        LinearMap.range q)
    (hA : LinearIndependent K (AppendixA2.aFamily a₁ a₂ a₃ a₄))
    (hY : LinearIndependent K (AppendixA2.yFamily y₁ y₂ y₅ y₆))
    (hZ : LinearIndependent K (AppendixA2.zFamily z₁ z₃ z₅ z₇))
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker q) :
    Basis (FourCorrelation.Lemma52.SevenBlockIndex ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ ⊕ κ) K W :=
  NormalForm.PullbackBasis.pullbackCompletionBasis q lift kernel
    (by
      rw [hlift]
      exact AppendixA2.sevenBlockFamily_linearIndependent_of_components
        a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ hA hY hZ)
    (by
      rw [Submodule.map_span, ← Set.range_comp, hlift, hspan])
    hk_ind hk_span

/--
Lemma 5.2: the lifted seven blocks span `range q` after projection by `q`.
-/
theorem FourCorrelation.Lemma52.sevenBlockPullback_quotient_span_eq
    (W : Submodule K E)
    (q : W →ₗ[K] ThreeWayProduct A Y Z)
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y)
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    (lift : FourCorrelation.Lemma52.SevenBlockIndex ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ → W)
    (hlift :
      q ∘ lift =
        AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇)
    (hspan :
      Submodule.span K
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇)) =
        LinearMap.range q) :
    (Submodule.span K (Set.range lift)).map q = LinearMap.range q := by
  rw [Submodule.map_span, ← Set.range_comp, hlift, hspan]

/--
Lemma 5.2: the lifted seven blocks are linearly independent as vectors of the ambient space `E`,
since their images under `q` are.
-/
theorem FourCorrelation.Lemma52.sevenBlockPullback_ambient_partial_linearIndependent
    (W : Submodule K E)
    (q : W →ₗ[K] ThreeWayProduct A Y Z)
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y)
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    (lift : FourCorrelation.Lemma52.SevenBlockIndex ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ → W)
    (hlift :
      q ∘ lift =
        AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇)
    (hA : LinearIndependent K (AppendixA2.aFamily a₁ a₂ a₃ a₄))
    (hY : LinearIndependent K (AppendixA2.yFamily y₁ y₂ y₅ y₆))
    (hZ : LinearIndependent K (AppendixA2.zFamily z₁ z₃ z₅ z₇)) :
    LinearIndependent K
      (fun s : FourCorrelation.Lemma52.SevenBlockIndex ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ =>
        ((lift s : W) : E)) := by
  have hq_ind : LinearIndependent K (q ∘ lift) := by
    rw [hlift]
    exact AppendixA2.sevenBlockFamily_linearIndependent_of_components
      a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ hA hY hZ
  have hliW : LinearIndependent K lift :=
    LinearIndependent.of_comp q hq_ind
  simpa [Function.comp_def] using
    LinearIndependent.map' (R := K) (v := lift) hliW
      (f := W.subtype) (Submodule.ker_subtype W)

/--
Lemma 5.2, existence of the lift: if the seven Lemma A.2 blocks span `range q`, there are
lifts in `W` whose images under `q` are the blocks; their images span `range q` and they are
linearly independent in `E`.
-/
theorem FourCorrelation.Lemma52.exists_sevenBlockPullback_ambient_partial_linearIndependent
    (W : Submodule K E)
    (q : W →ₗ[K] ThreeWayProduct A Y Z)
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y)
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    (hspan :
      Submodule.span K
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇)) =
        LinearMap.range q)
    (hA : LinearIndependent K (AppendixA2.aFamily a₁ a₂ a₃ a₄))
    (hY : LinearIndependent K (AppendixA2.yFamily y₁ y₂ y₅ y₆))
    (hZ : LinearIndependent K (AppendixA2.zFamily z₁ z₃ z₅ z₇)) :
    ∃ lift : FourCorrelation.Lemma52.SevenBlockIndex ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ → W,
      q ∘ lift =
          AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
            z₇ ∧
        (Submodule.span K (Set.range lift)).map q = LinearMap.range q ∧
          LinearIndependent K
            (fun s : FourCorrelation.Lemma52.SevenBlockIndex ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ =>
              ((lift s : W) : E)) := by
  classical
  let family :=
    AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇
  have hmem : ∀ s, family s ∈ LinearMap.range q := by
    intro s
    rw [← hspan]
    exact Submodule.subset_span ⟨s, rfl⟩
  let lift : FourCorrelation.Lemma52.SevenBlockIndex ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ → W :=
    fun s => Classical.choose (hmem s)
  have hlift : q ∘ lift = family := by
    funext s
    exact Classical.choose_spec (hmem s)
  refine ⟨lift, ?_, ?_, ?_⟩
  · exact hlift
  · exact FourCorrelation.Lemma52.sevenBlockPullback_quotient_span_eq W q a₁ y₁ z₁ a₂
      y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ lift hlift hspan
  · exact FourCorrelation.Lemma52.sevenBlockPullback_ambient_partial_linearIndependent
      W q a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ lift hlift hA hY hZ

/--
Lemma 5.2, existence of the completed basis: if the seven Lemma A.2 blocks span `range q` and
have linearly independent components, there are lifts in `W` with `q ∘ lift` equal to the blocks
such that the lifts together with the standard basis of `ker q` are linearly independent in `E`
and span `W`, and `dim W = |ι₁| + ... + |ι₇| + dim ker q`.
-/
theorem FourCorrelation.Lemma52.exists_sevenBlockPullbackCompletion_ambient_basis
    (W : Submodule K E)
    (q : W →ₗ[K] ThreeWayProduct A Y Z)
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y)
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    [Fintype ι₅] [Fintype ι₆] [Fintype ι₇]
    [Module.Finite K (LinearMap.ker q)]
    (hspan :
      Submodule.span K
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇)) =
        LinearMap.range q)
    (hA : LinearIndependent K (AppendixA2.aFamily a₁ a₂ a₃ a₄))
    (hY : LinearIndependent K (AppendixA2.yFamily y₁ y₂ y₅ y₆))
    (hZ : LinearIndependent K (AppendixA2.zFamily z₁ z₃ z₅ z₇)) :
    ∃ lift : FourCorrelation.Lemma52.SevenBlockIndex ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ → W,
      q ∘ lift =
          AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
            z₇ ∧
        LinearIndependent K
          (fun s :
              FourCorrelation.Lemma52.SevenBlockIndex ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ ⊕
                Fin (Module.finrank K (LinearMap.ker q)) =>
            ((Sum.elim lift (linearMapKernelBasisInclusion q) s : W) : E)) ∧
          Submodule.span K
              (Set.range fun s :
                  FourCorrelation.Lemma52.SevenBlockIndex ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ ⊕
                    Fin (Module.finrank K (LinearMap.ker q)) =>
                ((Sum.elim lift (linearMapKernelBasisInclusion q) s : W) : E)) =
            W ∧
            Module.finrank K W =
              Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃ +
                Fintype.card ι₄ + Fintype.card ι₅ + Fintype.card ι₆ +
                  Fintype.card ι₇ + Module.finrank K (LinearMap.ker q) := by
  rcases FourCorrelation.Lemma52.exists_sevenBlockPullback_ambient_partial_linearIndependent
      W q a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ hspan hA hY hZ with
    ⟨lift, hlift, _hquotSpan, _hpartial⟩
  let kernel := linearMapKernelBasisInclusion q
  have hk_ind : LinearIndependent K kernel := by
    dsimp [kernel]
    exact linearMapKernelBasisInclusion_linearIndependent q
  have hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker q := by
    dsimp [kernel]
    exact linearMapKernelBasisInclusion_span q
  have hq_ind : LinearIndependent K (q ∘ lift) := by
    rw [hlift]
    exact AppendixA2.sevenBlockFamily_linearIndependent_of_components
      a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ hA hY hZ
  refine ⟨lift, hlift, ?_, ?_, ?_⟩
  · exact NormalForm.PullbackBasis.pullback_ambient_linearIndependent W q lift kernel hq_ind
      hk_ind (by rw [hk_span])
  · exact NormalForm.PullbackBasis.pullback_ambient_span_eq W q lift kernel _hquotSpan
      (by rw [hk_span])
  · let b := NormalForm.PullbackBasis.pullbackCompletionBasis q lift kernel hq_ind
      _hquotSpan hk_ind hk_span
    calc
      Module.finrank K W =
          Fintype.card
            (FourCorrelation.Lemma52.SevenBlockIndex ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ ⊕
              Fin (Module.finrank K (LinearMap.ker q))) := by
            exact Module.finrank_eq_card_basis b
      _ =
          Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃ +
              Fintype.card ι₄ + Fintype.card ι₅ + Fintype.card ι₆ +
                Fintype.card ι₇ + Module.finrank K (LinearMap.ker q) := by
            simp [FourCorrelation.Lemma52.SevenBlockIndex, Nat.add_assoc]

/--
Lemma 5.2: if the seven blocks have linearly independent `A`-, `Y`- and `Z`-components, their
lifts together with any linearly independent family in `ker q` are linearly independent in the
ambient space `E`.
-/
theorem FourCorrelation.Lemma52.sevenBlockPullback_ambient_linearIndependent
    (W : Submodule K E)
    (q : W →ₗ[K] ThreeWayProduct A Y Z)
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y)
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    (lift : FourCorrelation.Lemma52.SevenBlockIndex ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ → W)
    (kernel : κ → W)
    (hlift :
      q ∘ lift =
        AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇)
    (hA : LinearIndependent K (AppendixA2.aFamily a₁ a₂ a₃ a₄))
    (hY : LinearIndependent K (AppendixA2.yFamily y₁ y₂ y₅ y₆))
    (hZ : LinearIndependent K (AppendixA2.zFamily z₁ z₃ z₅ z₇))
    (hk_ind : LinearIndependent K kernel)
    (hk_kernel : Submodule.span K (Set.range kernel) ≤ LinearMap.ker q) :
    LinearIndependent K
      (fun s : FourCorrelation.Lemma52.SevenBlockIndex ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ ⊕ κ =>
        ((Sum.elim lift kernel s : W) : E)) := by
  have hq_ind : LinearIndependent K (q ∘ lift) := by
    rw [hlift]
    exact AppendixA2.sevenBlockFamily_linearIndependent_of_components
      a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ hA hY hZ
  have hliW : LinearIndependent K (Sum.elim lift kernel) :=
    NormalForm.PullbackBasis.linearIndependent_pullback_completion q lift kernel hq_ind hk_ind
      hk_kernel
  simpa [Function.comp_def] using
    LinearIndependent.map' (R := K) (v := Sum.elim lift kernel) hliW
      (f := W.subtype) (Submodule.ker_subtype W)

/--
Lemma 5.2: the lifted seven blocks together with a family `kernel` whose span contains `ker q`
span `W`, as a subspace of the ambient space `E`.
-/
theorem FourCorrelation.Lemma52.sevenBlockPullback_ambient_span_eq
    (W : Submodule K E)
    (q : W →ₗ[K] ThreeWayProduct A Y Z)
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y)
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    (lift : FourCorrelation.Lemma52.SevenBlockIndex ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ → W)
    (kernel : κ → W)
    (hlift :
      q ∘ lift =
        AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇)
    (hspan :
      Submodule.span K
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇)) =
        LinearMap.range q)
    (hk_span : LinearMap.ker q ≤ Submodule.span K (Set.range kernel)) :
    Submodule.span K
        (Set.range fun s : FourCorrelation.Lemma52.SevenBlockIndex ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ ⊕ κ =>
          ((Sum.elim lift kernel s : W) : E)) =
      W := by
  have hu_span :
      (Submodule.span K (Set.range lift)).map q = LinearMap.range q := by
    rw [Submodule.map_span, ← Set.range_comp, hlift, hspan]
  exact NormalForm.PullbackBasis.pullback_ambient_span_eq W q lift kernel hu_span hk_span

/--
Lemma 5.2, block count: under the hypotheses of `sevenBlockPullbackCompletionBasis`,
`dim W = |ι₁| + ... + |ι₇| + |κ|`.
-/
theorem FourCorrelation.Lemma52.finrank_eq_sevenBlock_card_add_kernel
    (W : Submodule K E)
    (q : W →ₗ[K] ThreeWayProduct A Y Z)
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y)
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    (lift : FourCorrelation.Lemma52.SevenBlockIndex ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ → W)
    (kernel : κ → W)
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    [Fintype ι₅] [Fintype ι₆] [Fintype ι₇] [Fintype κ]
    (hlift :
      q ∘ lift =
        AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇)
    (hspan :
      Submodule.span K
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇)) =
        LinearMap.range q)
    (hA : LinearIndependent K (AppendixA2.aFamily a₁ a₂ a₃ a₄))
    (hY : LinearIndependent K (AppendixA2.yFamily y₁ y₂ y₅ y₆))
    (hZ : LinearIndependent K (AppendixA2.zFamily z₁ z₃ z₅ z₇))
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker q) :
    Module.finrank K W =
      Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃ + Fintype.card ι₄ +
        Fintype.card ι₅ + Fintype.card ι₆ + Fintype.card ι₇ + Fintype.card κ := by
  let b :=
    FourCorrelation.Lemma52.sevenBlockPullbackCompletionBasis W q a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄
      σ₄ y₅ z₅ y₆ z₇ lift kernel hlift hspan hA hY hZ hk_ind hk_span
  calc
    Module.finrank K W =
        Fintype.card
          (FourCorrelation.Lemma52.SevenBlockIndex ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ ⊕ κ) := by
          exact Module.finrank_eq_card_basis b
    _ = Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃ + Fintype.card ι₄ +
          Fintype.card ι₅ + Fintype.card ι₆ + Fintype.card ι₇ + Fintype.card κ := by
          simp [FourCorrelation.Lemma52.SevenBlockIndex, Nat.add_assoc]

end Lemma52

end Grassmann.Pseudorandom
