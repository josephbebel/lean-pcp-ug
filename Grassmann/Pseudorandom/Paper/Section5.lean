import Grassmann.Pseudorandom.FourCorrelation.FreshVanishing
import Grassmann.Pseudorandom.FourCorrelation.Lemma52
import Grassmann.Pseudorandom.FourCorrelation.Lemma53
import Grassmann.Pseudorandom.FourCorrelation.Lemma54
import Grassmann.Pseudorandom.Basis26.Construction

/-!
# Section 5 of Khot–Minzer–Safra: the normal form of four matrices

Numbered statements for Section 5 ("Four-wise Correlations: Getting the Matrices into Convenient
Form") of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006, cited below as TR18-006): the vanishing of four-wise correlations with a fresh row
(Lemma 5.1), the pullback of the seven-block quotient basis (Lemma 5.2), the pullback of a
quotient basis (Lemma 5.3), the completion of a quotient basis (Lemma 5.4), and the full normal
form construction of §§5.1–5.5.

Lemmas 5.2–5.4 are proved as general pullback-and-completion statements, for an arbitrary
quotient basis or an arbitrary Appendix A.2 family. The paper's `Δ`/`Ω`-indexed family for
Lemma 5.3, with its triangular `σ`-structure, is Lemma A.3, stated separately as
`Paper.AppendixA.lemmaA3_exists_triangularNormalForm`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Module Boolean

universe u v w x y u₁ u₂ u₃ u₄ u₅ u₆ u₇

/--
TR18-006 Lemma 5.1, symmetric form.

If one of the four row spaces of `M₁, …, M₄` is not contained in the span of the other three,
the four-wise correlation of the zoom-level table of Theorem 2.13, in the fixed order of
Theorem 2.15, is zero.
-/
theorem Paper.Section5.lemma51_theorem213ZoomLevelTable_eq_zero_of_exists_not_le
    {l : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (hnot : ∃ s : Fin 4, ¬ (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    Probability.avg (fun x : HVertex (Fin l) V =>
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (0 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (1 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (2 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A (3 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x)) =
      0 :=
  FourCorrelation.FreshVanishing.theorem213ZoomLevelTable_eq_zero_of_exists_not_le
    hBasis idx A hnot

/--
TR18-006 Lemma 5.2, existence form including the quotient-kernel completion.

Given the seven Appendix A.2 quotient blocks (`a₁,y₁,z₁,…,z₇`) spanning the
image of a quotient map `q : W →ₗ E'`, with the `a`/`y`/`z` families each
linearly independent, there is a lift of the seven blocks into `W` together
with a kernel completion that together form a basis of `W`, with the paper's
displayed block-count identity.
-/
theorem Paper.Section5.lemma52_exists_sevenBlockPullbackCompletion_ambient_basis
    {K : Type u} {E : Type v} {A : Type w} {Y : Type x} {Z : Type y}
    [DivisionRing K]
    [AddCommGroup E] [AddCommGroup A] [AddCommGroup Y] [AddCommGroup Z]
    [Module K E] [Module K A] [Module K Y] [Module K Z]
    {ι₁ : Type u₁} {ι₂ : Type u₂} {ι₃ : Type u₃} {ι₄ : Type u₄}
    {ι₅ : Type u₅} {ι₆ : Type u₆} {ι₇ : Type u₇}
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
                  Fintype.card ι₇ + Module.finrank K (LinearMap.ker q) :=
  FourCorrelation.Lemma52.exists_sevenBlockPullbackCompletion_ambient_basis
    W q a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ hspan hA hY hZ

/--
TR18-006 Lemma 5.3, for a general quotient basis, in existence form.

Given a basis of the image of a quotient map `proj : W →ₗ F` (the paper uses the
`Δ`/`Ω`-indexed basis of Lemma A.3, `Paper.AppendixA.lemmaA3_exists_triangularNormalForm`),
chosen preimages of the basis vectors together with a basis of the kernel form a basis of `W`.
-/
theorem Paper.Section5.lemma53_exists_quotientBasisPullbackCompletion_ambient_basis
    {K : Type u} {E : Type v} {F : Type w}
    [DivisionRing K] [AddCommGroup E] [AddCommGroup F] [Module K E] [Module K F]
    {θ : Type x}
    (W : Submodule K E)
    (proj : W →ₗ[K] F)
    (quotBasis : Basis θ K (LinearMap.range proj))
    [Fintype θ] [Module.Finite K (LinearMap.ker proj)] :
    ∃ lift : θ → W,
      (∀ i, proj (lift i) = quotBasis i) ∧
        LinearIndependent K
          (fun s : θ ⊕ Fin (Module.finrank K (LinearMap.ker proj)) =>
            ((Sum.elim lift (linearMapKernelBasisInclusion proj) s : W) : E)) ∧
          Submodule.span K
              (Set.range fun s : θ ⊕ Fin (Module.finrank K (LinearMap.ker proj)) =>
                ((Sum.elim lift (linearMapKernelBasisInclusion proj) s : W) : E)) =
            W ∧
            Module.finrank K W =
              Fintype.card θ + Module.finrank K (LinearMap.ker proj) :=
  FourCorrelation.Lemma53.exists_quotientBasisPullbackCompletion_ambient_basis
    W proj quotBasis

/--
TR18-006 Lemma 5.4, final submodule-quotient completion (existence form).

Given a basis of the quotient image `W.map N.mkQ` (the paper's `A₁₂` block
after quotienting by `N = Span(v,w)`), the chosen representatives together
with a basis of `N.comap W.subtype = W ∩ N` (the paper's `A₁₃` block) form a
basis of the remaining rowspace piece `W`.
-/
theorem Paper.Section5.lemma54_exists_submoduleQuotientCompletion_ambient_basis
    {K : Type u} {E : Type v}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    {γ : Type x}
    (W N : Submodule K E)
    (quotBasis : Basis γ K (W.map N.mkQ))
    [Fintype γ] [Module.Finite K (N.comap W.subtype)] :
    ∃ lift : γ → W,
      (∀ i, (N.mkQ.comp W.subtype) (lift i) = quotBasis i) ∧
        LinearIndependent K
          (fun s : γ ⊕ Fin (Module.finrank K (N.comap W.subtype)) =>
            ((Sum.elim lift (quotientKernelBasisInclusion W N) s : W) : E)) ∧
          Submodule.span K
              (Set.range fun s : γ ⊕ Fin (Module.finrank K (N.comap W.subtype)) =>
                ((Sum.elim lift (quotientKernelBasisInclusion W N) s : W) : E)) =
            W ∧
            Module.finrank K W =
              Fintype.card γ + Module.finrank K (N.comap W.subtype) :=
  FourCorrelation.Lemma54.exists_submoduleQuotientCompletion_ambient_basis
    W N quotBasis

/--
TR18-006 §§5.1–5.5: the normal form of four matrices.

Given four full-row-rank matrices `M₁, …, M₄` with `0 < i` whose row spaces each lie in the span
of the other three (the situation after §5.1), there is a normal form `Basis26.NormalForm A`, the
basis of forms (18)–(20) produced by the construction of §§5.2–5.5, whose form-(18) basis
`form18Basis` equals `migratedForm18Basis`, which is basis (26) reindexed by the form-(18)
variables. This
identity is what the assembly of §7 uses.
-/
theorem Paper.Section5.lemma51to55_exists_normalForm
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hi : 0 < i)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    Nonempty
      (Σ' data : Basis26.NormalForm A,
        data.form18Basis = data.migratedForm18Basis) :=
  Basis26.exists_normalForm A hi hnormal

end Grassmann.Pseudorandom
