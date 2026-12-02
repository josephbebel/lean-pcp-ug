import Probability.Average.Basic
import Probability.Average.Fubini
import Probability.Average.Lemmas
import Grassmann.Pseudorandom.Lemma72.RoleSupport.PaperRolesNormalFormEquiv
import Probability.Average.BlockAverages

/-!
# TR18-006 Lemma 7.2: folding the eleven averaged binders into one source tuple

`MainTheorem.Eq30.sourceSharedSupportNormalForm`
(`JointShearedPartialFourierSquares.lean`) averages over eleven separate
binders, in order:

```text
common, first, third, deltaP, deltaQ,
gammaBar1, firstLive₁, firstLive₂,
gammaBar2, thirdLive₁, thirdLive₂
```

Every one of these eleven binders has the SAME shape: it is `HVertex ιₖ V`
(i.e. `ιₖ → V`) for a concrete finite index type `ιₖ` -- `common` is
`Fin (termOneD1PrefixLength data) → V`, `first`/`third` are
`TermOneFirstPrivateIndex data → V`/`TermOneThirdPrivateIndex data → V`,
`deltaP`/`deltaQ` are `StaticDelta data V = Fin data.source.deltaTailCount →
V`, `gammaBar1`/`gammaBar2` are `StaticGammaBar data V = Fin
(FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis) → V`, and the
four `Live` binders are `HVertex data.source.simultaneousLiveIndex V`.

This is exactly the shape `supportedFourPullbackPoisson`
(`SupportedPoisson.lean`) consumes for its SINGLE source variable `u : HVertex
ι V`: since every binder is already `ιₖ → V`, bundling the eleven index types
into one `Sum` index `ι := ι₁ ⊕ ι₂ ⊕ ⋯ ⊕ ι₁₁` gives `HVertex ι V ≃ (ι₁ → V) ×
⋯ × (ι₁₁ → V)` via `Equiv.sumArrowEquivProdArrow`, and the eleven-fold nested
`Probability.avg` is literally the iterated average over that product (`Probability.avg_prod_eq_avg_avg`,
applied ten times as `avg_avg_avg_avg_eq_avg_prod4`/`avg_avg_avg_avg_avg_eq_avg_prod5`
already do for four/five binders in `AveragingHelpers.lean`).

This is a genuine index reassociation (`AGENTS.md:657-669`'s prohibition is
about modelling the SOURCE/TARGET CARRIER identification as a bare `Equiv`,
not about this kind of mechanical Fubini/reindex step, which introduces no
new mathematical content -- it only repackages eleven already-uniform
averages as one).

## Mass gate

Every step used below (`Probability.avg_prod_eq_avg_avg`, `avg_comp_equiv`) is an
EXACT equality of finite averages, not an approximation: `avg_prod_eq_avg_avg`
is literal Fubini for the normalized sum, and `avg_comp_equiv` is invariance
of a normalized sum under reindexing by a bijection. Specializing the
flatten theorem below to the constant integrand `f := fun _ _ _ _ _ _ _ _ _ _ _
=> (1 : ℝ)` gives `Probability.avg (fun _ => ⋯ Probability.avg (fun _ => 1) ⋯) = 1` on the
left (eleven nested `Probability.avg`s of the constant `1`, each individually `= 1`
by `Probability.avg_const`/`Probability.avg_eq_of_const`) and `Probability.avg (fun _ : ι → V => 1) =
1` on the right (a single `Probability.avg` of the constant `1`) -- both sides equal
`1` for any `Nonempty` domain, so the fold contributes exactly `1`, matching
each of the eleven `Probability.avg`s it replaces.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe v

/-- The eleven Lemma 7.2 physical/private/Gamma-bar/live index types, bundled
into a single flat `Sum` index, in the same order the eleven binders of
`sourceSharedSupportNormalForm` are averaged: `common, first, third, deltaP,
deltaQ, gammaBar1, firstLive₁, firstLive₂, gammaBar2, thirdLive₁,
thirdLive₂`. -/
abbrev MainTheorem.Eq30.TermOneElevenFoldIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) : Type :=
  Fin (termOneD1PrefixLength data) ⊕
    (MainTheorem.Eq30.TermOneFirstPrivateIndex data ⊕
      (MainTheorem.Eq30.TermOneThirdPrivateIndex data ⊕
        (Fin data.source.deltaTailCount ⊕
          (Fin data.source.deltaTailCount ⊕
            (Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis) ⊕
              (data.source.simultaneousLiveIndex ⊕
                (data.source.simultaneousLiveIndex ⊕
                  (Fin
                      (FinePartition.FourthRowRank.fourthGammaBar A
                        data.hPairDis) ⊕
                    (data.source.simultaneousLiveIndex ⊕
                      data.source.simultaneousLiveIndex)))))))))

/-- The right-nested product of the eleven spaces used by the Lemma 7.2 fold.

Naming this product keeps the flattening equivalence and its two finite-average
applications readable, and gives elaboration one shared type expression rather
than three independently written eleven-level products. -/
abbrev MainTheorem.Eq30.TermOneElevenFoldSpace
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) : Type v :=
  (Fin (termOneD1PrefixLength data) → V) ×
    ((MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) ×
      ((MainTheorem.Eq30.TermOneThirdPrivateIndex data → V) ×
        ((Fin data.source.deltaTailCount → V) ×
          ((Fin data.source.deltaTailCount → V) ×
            ((Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis) → V) ×
              ((data.source.simultaneousLiveIndex → V) ×
                ((data.source.simultaneousLiveIndex → V) ×
                  ((Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis) → V) ×
                    ((data.source.simultaneousLiveIndex → V) ×
                      (data.source.simultaneousLiveIndex → V))))))))))

/-- Registered top-level `Fintype` instances for the six DISTINCT leaf
`ιₖ → V` binder types (some of the eleven binders share a type: `deltaP`/
`deltaQ` both have type `Fin data.source.deltaTailCount → V`,
`gammaBar1`/`gammaBar2` both have type `Fin (fourthGammaBar ...) → V`, and
all four `Live` binders share `data.source.simultaneousLiveIndex → V`).

Each of these resolves automatically via `inferInstance` in isolation
(confirmed directly). Registering them as standalone top-level instances is
needed so that automatic search for `Fintype` of the eleven-fold PRODUCT of
these types (below, and in `termOneElevenFoldSplitEquiv`'s codomain) can find
each factor by a direct instance-cache hit; searching for all eleven leaf
facts freshly INSIDE the combined eleven-deep nested product's elaboration
context was confirmed (by direct experiment) to fail even though every
individual leaf fact is easy on its own -- not a mathematical gap, purely an
elaboration-order issue with instance search inside a large nested type. -/
instance MainTheorem.Eq30.instFintypeTermOneFirstPrivateIndexHVertex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) {V : Type v} [Fintype V] [AddCommGroup V] :
    Fintype (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) :=
  inferInstance

instance MainTheorem.Eq30.instFintypeTermOneThirdPrivateIndexHVertex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) {V : Type v} [Fintype V] [AddCommGroup V] :
    Fintype (MainTheorem.Eq30.TermOneThirdPrivateIndex data → V) :=
  inferInstance

instance MainTheorem.Eq30.instFintypeStaticDeltaHVertex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) {V : Type v} [Fintype V] [AddCommGroup V] :
    Fintype (Fin data.source.deltaTailCount → V) :=
  inferInstance

instance MainTheorem.Eq30.instFintypeStaticGammaBarHVertex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) {V : Type v} [Fintype V] [AddCommGroup V] :
    Fintype
      (Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis) → V) :=
  inferInstance

instance MainTheorem.Eq30.instFintypeSimultaneousLiveIndexHVertex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) {V : Type v} [Fintype V] [AddCommGroup V] :
    Fintype (data.source.simultaneousLiveIndex → V) :=
  inferInstance

/-- The flat eleven-fold index tuple space splits, via ten applications of
`Equiv.sumArrowEquivProdArrow`, into the right-nested product of the eleven
individual binder spaces, IN THE SAME ORDER. Each level's forward direction
is literally `fun f => (f ∘ Sum.inl, f ∘ Sum.inr)`
(`Equiv.sumArrowEquivProdArrow`'s definition), so this is pure coordinate
restriction with no value-level computation: a genuine index reassociation,
not a new mathematical identification. -/
def MainTheorem.Eq30.termOneElevenFoldSplitEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :
    (MainTheorem.Eq30.TermOneElevenFoldIndex data → V) ≃
      MainTheorem.Eq30.TermOneElevenFoldSpace data V :=
  let e10 :=
    Equiv.sumArrowEquivProdArrow data.source.simultaneousLiveIndex
      data.source.simultaneousLiveIndex V
  let e9 :=
    (Equiv.sumArrowEquivProdArrow
        (Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis))
        (data.source.simultaneousLiveIndex ⊕ data.source.simultaneousLiveIndex)
        V).trans
      (Equiv.prodCongr (Equiv.refl _) e10)
  let e8 :=
    (Equiv.sumArrowEquivProdArrow data.source.simultaneousLiveIndex
        (Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis) ⊕
          (data.source.simultaneousLiveIndex ⊕
            data.source.simultaneousLiveIndex)) V).trans
      (Equiv.prodCongr (Equiv.refl _) e9)
  let e7 :=
    (Equiv.sumArrowEquivProdArrow data.source.simultaneousLiveIndex
        (data.source.simultaneousLiveIndex ⊕
          (Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis) ⊕
            (data.source.simultaneousLiveIndex ⊕
              data.source.simultaneousLiveIndex))) V).trans
      (Equiv.prodCongr (Equiv.refl _) e8)
  let e6 :=
    (Equiv.sumArrowEquivProdArrow
        (Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis))
        (data.source.simultaneousLiveIndex ⊕
          (data.source.simultaneousLiveIndex ⊕
            (Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis) ⊕
              (data.source.simultaneousLiveIndex ⊕
                data.source.simultaneousLiveIndex)))) V).trans
      (Equiv.prodCongr (Equiv.refl _) e7)
  let e5 :=
    (Equiv.sumArrowEquivProdArrow (Fin data.source.deltaTailCount)
        (Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis) ⊕
          (data.source.simultaneousLiveIndex ⊕
            (data.source.simultaneousLiveIndex ⊕
              (Fin (FinePartition.FourthRowRank.fourthGammaBar A
                    data.hPairDis) ⊕
                (data.source.simultaneousLiveIndex ⊕
                  data.source.simultaneousLiveIndex))))) V).trans
      (Equiv.prodCongr (Equiv.refl _) e6)
  let e4 :=
    (Equiv.sumArrowEquivProdArrow (Fin data.source.deltaTailCount)
        (Fin data.source.deltaTailCount ⊕
          (Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis) ⊕
            (data.source.simultaneousLiveIndex ⊕
              (data.source.simultaneousLiveIndex ⊕
                (Fin (FinePartition.FourthRowRank.fourthGammaBar A
                      data.hPairDis) ⊕
                  (data.source.simultaneousLiveIndex ⊕
                    data.source.simultaneousLiveIndex)))))) V).trans
      (Equiv.prodCongr (Equiv.refl _) e5)
  let e3 :=
    (Equiv.sumArrowEquivProdArrow (MainTheorem.Eq30.TermOneThirdPrivateIndex data)
        (Fin data.source.deltaTailCount ⊕
          (Fin data.source.deltaTailCount ⊕
            (Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis) ⊕
              (data.source.simultaneousLiveIndex ⊕
                (data.source.simultaneousLiveIndex ⊕
                  (Fin (FinePartition.FourthRowRank.fourthGammaBar A
                        data.hPairDis) ⊕
                    (data.source.simultaneousLiveIndex ⊕
                      data.source.simultaneousLiveIndex))))))) V).trans
      (Equiv.prodCongr (Equiv.refl _) e4)
  let e2 :=
    (Equiv.sumArrowEquivProdArrow (MainTheorem.Eq30.TermOneFirstPrivateIndex data)
        (MainTheorem.Eq30.TermOneThirdPrivateIndex data ⊕
          (Fin data.source.deltaTailCount ⊕
            (Fin data.source.deltaTailCount ⊕
              (Fin (FinePartition.FourthRowRank.fourthGammaBar A
                    data.hPairDis) ⊕
                (data.source.simultaneousLiveIndex ⊕
                  (data.source.simultaneousLiveIndex ⊕
                    (Fin (FinePartition.FourthRowRank.fourthGammaBar A
                          data.hPairDis) ⊕
                      (data.source.simultaneousLiveIndex ⊕
                        data.source.simultaneousLiveIndex)))))))) V).trans
      (Equiv.prodCongr (Equiv.refl _) e3)
  (Equiv.sumArrowEquivProdArrow (Fin (termOneD1PrefixLength data))
      (MainTheorem.Eq30.TermOneFirstPrivateIndex data ⊕
        (MainTheorem.Eq30.TermOneThirdPrivateIndex data ⊕
          (Fin data.source.deltaTailCount ⊕
            (Fin data.source.deltaTailCount ⊕
              (Fin (FinePartition.FourthRowRank.fourthGammaBar A
                    data.hPairDis) ⊕
                (data.source.simultaneousLiveIndex ⊕
                  (data.source.simultaneousLiveIndex ⊕
                    (Fin (FinePartition.FourthRowRank.fourthGammaBar A
                          data.hPairDis) ⊕
                      (data.source.simultaneousLiveIndex ⊕
                        data.source.simultaneousLiveIndex))))))))) V).trans
    (Equiv.prodCongr (Equiv.refl _) e2)

/-- `termOneElevenFoldSplitEquiv`'s ten components are exactly the ten
restrictions of `u : TermOneElevenFoldIndex data → V` along the ten
`Sum.inl`/`Sum.inr` embeddings. Since `Equiv.sumArrowEquivProdArrow`'s forward
map is definitionally `fun f => (f ∘ Sum.inl, f ∘ Sum.inr)`, this bridge
closes by `rfl`: it is not a new fact, only unfolding the named `Equiv`
composition into its ten individual coordinate projections. -/
theorem MainTheorem.Eq30.termOneElevenFoldSplitEquiv_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    (u : MainTheorem.Eq30.TermOneElevenFoldIndex data → V) :
    MainTheorem.Eq30.termOneElevenFoldSplitEquiv data V u =
      (u ∘ Sum.inl,
        u ∘ (Sum.inr ∘ Sum.inl),
        u ∘ (Sum.inr ∘ Sum.inr ∘ Sum.inl),
        u ∘ (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl),
        u ∘ (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl),
        u ∘ (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl),
        u ∘ (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl),
        u ∘ (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘
          Sum.inl),
        u ∘ (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘
          Sum.inr ∘ Sum.inl),
        u ∘ (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘
          Sum.inr ∘ Sum.inr ∘ Sum.inl),
        u ∘ (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘
          Sum.inr ∘ Sum.inr ∘ Sum.inr)) := by
  rfl

/-- `TermOneElevenFoldIndex data → V` is finite, transported along
`termOneElevenFoldSplitEquiv` from the (automatically finite) right-nested
product of the eleven individual binder spaces. Registered as an `instance`
so `Probability.avg` over the flat tuple space resolves automatically without
needing `DecidableEq (TermOneElevenFoldIndex data)` (a direct `Pi.instFintype`
search over the raw eleven-level nested `Sum` index would additionally
require that instance, and generic automatic search over so deep a nested
`Sum` did not succeed; going through `Fintype.ofEquiv` from the PRODUCT side
sidesteps this entirely since `Prod.instFintype` needs no `DecidableEq`). -/
instance MainTheorem.Eq30.instFintypeTermOneElevenFoldIndexHVertex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) {V : Type v} [Fintype V] [AddCommGroup V] :
    Fintype (MainTheorem.Eq30.TermOneElevenFoldIndex data → V) :=
  Fintype.ofEquiv _ (MainTheorem.Eq30.termOneElevenFoldSplitEquiv data V).symm

/-- **Task 1, the eleven-variable fold.** The eleven nested `Probability.avg`s of
`sourceSharedSupportNormalForm` -- `common, first, third, deltaP, deltaQ,
gammaBar1, firstLive₁, firstLive₂, gammaBar2, thirdLive₁, thirdLive₂`, in
that order -- equal a SINGLE `Probability.avg` over the flat tuple space `HVertex
(TermOneElevenFoldIndex data) V`, with the integrand's eleven arguments
recovered as the ten `Sum.inl`/`Sum.inr`-embedding restrictions of the single
flat variable `u`.

Proof: flatten the eleven-fold nested average into one average over the
right-nested eleven-factor product (`Probability.avg_prod_eq_avg_avg`, applied ten
times by `simp`, exactly mirroring `avg_avg_avg_avg_eq_avg_prod4`/the
`flatten7`/`flatten4` helpers already in `AveragingHelpers.lean`), then
transport along `termOneElevenFoldSplitEquiv` by `avg_comp_equiv` (invariance
of a finite average under reindexing by a bijection). Both steps are EXACT
equalities -- Fubini for the normalized sum and bijection-invariance of the
normalized sum -- so the fold introduces no approximation and preserves mass
exactly (see the module docstring's mass-gate computation). -/
theorem MainTheorem.Eq30.avg_elevenFold_eq_avg_flat
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    {V : Type v} [Fintype V] [AddCommGroup V]
    (f : (Fin (termOneD1PrefixLength data) → V) →
      (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) →
      (MainTheorem.Eq30.TermOneThirdPrivateIndex data → V) →
      (Fin data.source.deltaTailCount → V) →
      (Fin data.source.deltaTailCount → V) →
      (Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis) → V) →
      (data.source.simultaneousLiveIndex → V) →
      (data.source.simultaneousLiveIndex → V) →
      (Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis) → V) →
      (data.source.simultaneousLiveIndex → V) →
      (data.source.simultaneousLiveIndex → V) → ℝ) :
    Probability.avg (fun common : Fin (termOneD1PrefixLength data) → V =>
      Probability.avg (fun first : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
        Probability.avg (fun third : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
          Probability.avg (fun deltaP : Fin data.source.deltaTailCount → V =>
            Probability.avg (fun deltaQ : Fin data.source.deltaTailCount → V =>
              Probability.avg (fun gammaBar1 :
                Fin (FinePartition.FourthRowRank.fourthGammaBar A
                    data.hPairDis) → V =>
                Probability.avg (fun firstLive₁ :
                    data.source.simultaneousLiveIndex → V =>
                  Probability.avg (fun firstLive₂ :
                      data.source.simultaneousLiveIndex → V =>
                    Probability.avg (fun gammaBar2 :
                        Fin (FinePartition.FourthRowRank.fourthGammaBar A
                          data.hPairDis) → V =>
                      Probability.avg (fun thirdLive₁ :
                          data.source.simultaneousLiveIndex → V =>
                        Probability.avg (fun thirdLive₂ :
                            data.source.simultaneousLiveIndex → V =>
                          f common first third deltaP deltaQ gammaBar1
                            firstLive₁ firstLive₂ gammaBar2 thirdLive₁
                            thirdLive₂)))))))))))
      = Probability.avg (fun u : MainTheorem.Eq30.TermOneElevenFoldIndex data → V =>
          f (u ∘ Sum.inl) (u ∘ (Sum.inr ∘ Sum.inl))
            (u ∘ (Sum.inr ∘ Sum.inr ∘ Sum.inl))
            (u ∘ (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl))
            (u ∘ (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl))
            (u ∘ (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl))
            (u ∘ (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘
              Sum.inl))
            (u ∘ (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘
              Sum.inr ∘ Sum.inl))
            (u ∘ (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘
              Sum.inr ∘ Sum.inr ∘ Sum.inl))
            (u ∘ (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘
              Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl))
            (u ∘ (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘
              Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr))) := by
  classical
  have hC : Nonempty (Fin (termOneD1PrefixLength data) → V) := ⟨fun _ => 0⟩
  have hF : Nonempty (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) :=
    ⟨fun _ => 0⟩
  have hT : Nonempty (MainTheorem.Eq30.TermOneThirdPrivateIndex data → V) :=
    ⟨fun _ => 0⟩
  have hDP : Nonempty (Fin data.source.deltaTailCount → V) := ⟨fun _ => 0⟩
  have hDQ : Nonempty (Fin data.source.deltaTailCount → V) := ⟨fun _ => 0⟩
  have hG1 : Nonempty
      (Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis) → V) :=
    ⟨fun _ => 0⟩
  have hL1 : Nonempty (data.source.simultaneousLiveIndex → V) := ⟨fun _ => 0⟩
  have hL2 : Nonempty (data.source.simultaneousLiveIndex → V) := ⟨fun _ => 0⟩
  have hG2 : Nonempty
      (Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis) → V) :=
    ⟨fun _ => 0⟩
  have hL3 : Nonempty (data.source.simultaneousLiveIndex → V) := ⟨fun _ => 0⟩
  have hL4 : Nonempty (data.source.simultaneousLiveIndex → V) := ⟨fun _ => 0⟩
  rw [show
    (Probability.avg (fun common : Fin (termOneD1PrefixLength data) → V =>
      Probability.avg (fun first : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
        Probability.avg (fun third : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
          Probability.avg (fun deltaP : Fin data.source.deltaTailCount → V =>
            Probability.avg (fun deltaQ : Fin data.source.deltaTailCount → V =>
              Probability.avg (fun gammaBar1 :
                  Fin (FinePartition.FourthRowRank.fourthGammaBar A
                    data.hPairDis) → V =>
                Probability.avg (fun firstLive₁ :
                    data.source.simultaneousLiveIndex → V =>
                  Probability.avg (fun firstLive₂ :
                      data.source.simultaneousLiveIndex → V =>
                    Probability.avg (fun gammaBar2 :
                        Fin (FinePartition.FourthRowRank.fourthGammaBar A
                          data.hPairDis) → V =>
                      Probability.avg (fun thirdLive₁ :
                          data.source.simultaneousLiveIndex → V =>
                        Probability.avg (fun thirdLive₂ :
                            data.source.simultaneousLiveIndex → V =>
                          f common first third deltaP deltaQ gammaBar1
                            firstLive₁ firstLive₂ gammaBar2 thirdLive₁
                            thirdLive₂))))))))))))
      = Probability.avg (fun p : MainTheorem.Eq30.TermOneElevenFoldSpace data V =>
        f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
          p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2) from by
      simp only [← Probability.avg_prod_eq_avg_avg]]
  rw [← avg_comp_equiv (MainTheorem.Eq30.termOneElevenFoldSplitEquiv data V)
    (fun p : MainTheorem.Eq30.TermOneElevenFoldSpace data V =>
      f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2)]
  rfl

/-- **Mass gate**, checked directly (not merely asserted): specializing
`avg_elevenFold_eq_avg_flat` to the constant integrand `1` shows the fold
contributes exactly `1` on both sides, matching each of the eleven
`Probability.avg`s it replaces (`Probability.avg` of a constant is that constant, for any
`Nonempty` finite domain -- both the eleven-fold nest and the single flat
average of the constant function `1` equal `1`). -/
theorem MainTheorem.Eq30.avg_elevenFold_const_one
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    {V : Type v} [Fintype V] [AddCommGroup V] :
    Probability.avg (fun _ : Fin (termOneD1PrefixLength data) → V =>
      Probability.avg (fun _ : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
        Probability.avg (fun _ : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
          Probability.avg (fun _ : Fin data.source.deltaTailCount → V =>
            Probability.avg (fun _ : Fin data.source.deltaTailCount → V =>
              Probability.avg (fun _ :
                  Fin (FinePartition.FourthRowRank.fourthGammaBar A
                    data.hPairDis) → V =>
                Probability.avg (fun _ :
                    data.source.simultaneousLiveIndex → V =>
                  Probability.avg (fun _ :
                      data.source.simultaneousLiveIndex → V =>
                    Probability.avg (fun _ :
                        Fin (FinePartition.FourthRowRank.fourthGammaBar A
                          data.hPairDis) → V =>
                      Probability.avg (fun _ :
                          data.source.simultaneousLiveIndex → V =>
                        Probability.avg (fun _ :
                            data.source.simultaneousLiveIndex → V =>
                          (1 : ℝ))))))))))))
      = Probability.avg (fun _u : MainTheorem.Eq30.TermOneElevenFoldIndex data → V =>
          (1 : ℝ)) := by
  classical
  have hC : Nonempty (Fin (termOneD1PrefixLength data) → V) := ⟨fun _ => 0⟩
  have hF : Nonempty (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) :=
    ⟨fun _ => 0⟩
  have hT : Nonempty (MainTheorem.Eq30.TermOneThirdPrivateIndex data → V) :=
    ⟨fun _ => 0⟩
  have hDP : Nonempty (Fin data.source.deltaTailCount → V) := ⟨fun _ => 0⟩
  have hDQ : Nonempty (Fin data.source.deltaTailCount → V) := ⟨fun _ => 0⟩
  have hG1 : Nonempty
      (Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis) → V) :=
    ⟨fun _ => 0⟩
  have hL1 : Nonempty (data.source.simultaneousLiveIndex → V) := ⟨fun _ => 0⟩
  have hL2 : Nonempty (data.source.simultaneousLiveIndex → V) := ⟨fun _ => 0⟩
  have hG2 : Nonempty
      (Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis) → V) :=
    ⟨fun _ => 0⟩
  have hL3 : Nonempty (data.source.simultaneousLiveIndex → V) := ⟨fun _ => 0⟩
  have hL4 : Nonempty (data.source.simultaneousLiveIndex → V) := ⟨fun _ => 0⟩
  have hU : Nonempty (MainTheorem.Eq30.TermOneElevenFoldIndex data → V) :=
    ⟨fun _ => 0⟩
  simp only [Probability.avg_const]

end Grassmann.Pseudorandom
