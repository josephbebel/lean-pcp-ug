import Grassmann.Pseudorandom.Eq30.Final.GammaCauchy
import Grassmann.Pseudorandom.Lemma73.M2ResidualMass
import Grassmann.Pseudorandom.AppendixA.A5
import Grassmann.Pseudorandom.Lemma72.OuterSplit
import Grassmann.Pseudorandom.Eq30.Second.ResidualZSupport
import Grassmann.Pseudorandom.Eq30.Second.OmegaPSquare
import Grassmann.Pseudorandom.Lemma72.PaperNativeTermOne

/-!
# Lemma 7.3 of Khot–Minzer–Safra: the conditional product bound for Term₂

This file proves the conditional-product bound of Lemma 7.3 of Khot–Minzer–Safra, *Pseudorandom
sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), for Term₂ of
equation (30). The outer expectation stays outside the product of the `M₄` and `M₂` factors
(distributing it over the product would be invalid):

```text
  Term₂ = E_{g,v,r(2),w,q_Ω} ∑_{W,Z,P,Q}
            [ ( E_{r(4)∖r(2),u_Γ,p_Ω,z_{Ψ7b},q_Δ}[ ∑_{Y,B,T,N} λ̂₄² ] )
              ( E_{z_{Ψ7b},q_Δ}[ ∑_{S,D,X} λ̂₂² ] ) ]
        ≤ ( max_{outer,(W,Z,P,Q)} E[ ∑_{Y,B,T,N} λ̂₄² ] ) · ( E[ ∑ λ̂₂² ] ).
```

Here `λ̂₄` and `λ̂₂` are the Fourier coefficients read through the fourth and second matrices
`M₄` and `M₂`. The letters `W, Z, P, Q, Y, B, T, N, S, D, X` are the paper's eleven blocks of a
frequency (`Eq29.PaperFrequency.Product`), grouped into the roles `shared = (W,Z,P,Q)`, read by
both factors, `left = (Y,B,T,N)` (the private-left roles), read only by `M₄`, and
`residual = (S,D,X)`. Basis (26) is indexed by static coordinates followed by live ones
(`Basis26.Source.basis26StaticLiveOriginalAmbientBasis`); the coefficients are taken in the
live coordinates at a fixed static assignment, and the expectations above run over static
coordinates.

`K2` and `K4` denote the cleared input blocks `K₂`, `K₄` of `λ₂`, `λ₄` (§7), the live variables
on which those factors are Fourier-expanded. Their coordinates are named by block: `Z₁, Z₃, Z₅, Z₀`
are `z_{Ψ₁}, z_{Ψ₃}, z_{Ψ₅}, z_{Ψ₇a}` and `Q₀, Q₀'', Q₁` are `q_{Δ₀'}, q_{Δ₀''}, q_{Δ₁}`. The
*K4 source* is the frequency on `K₄` at which `λ̂₄` is read.

The argument parallels the Term₁ bound of Lemma 7.2 (modules
`Grassmann.Pseudorandom.Lemma72.Hoisted.TermOne`, `.Formation` and `.PairBound`):

* the **outer split** `termTwoStaticOuterEquiv` regroups the outer coordinates into the key
  `TermTwoCommonOuterIndex`, the paper's `(g, v, r(2)∩r(4), w, q_Ω)`, and the block
  `TermTwoFourthPrivateIndex`, the paper's `(r(4)∖r(2), u_Γ, p_Ω)`, which only the `M₄` factor
  averages over; this is a regrouping of coordinate blocks together with a reindexing of the
  removed rows by their counts;
* the **role masses** `termTwoFourthRoleSquareMass` and `termTwoSecondRoleSquareMass` are the
  two factors of `MainTheorem.Eq30.finalFourthSecondBatchMass` at one paper frequency, written
  in its `(shared, left, residual)` roles;
* `M₄` does not depend on the residual roles: `Eq29.residualTranslation` fixes the K4 source
  (`Eq29.residualTranslation_apply`), and `eq29ClearedK4SourceOf` reads exactly
  `W₁,Y₂,Z₃,B₄,Y₅,T₆,Q₀,N₁ = (W,Y,Z,B,P,T,Q,N) = V₄`, with no `S,D,X`. This is the paper's
  "since `S,D,X` do not appear in `V₄`";
* the three facts about `M₂` are the reindexing of the residual sum that removes the
  dependence on the private-left roles (`sum_termTwoSecondRoleSquareMass_left_indep`), the
  independence of `M₂` from the `M₄`-private block
  (`termTwoSecondRoleSquareMass_fourthPrivate_indep`), and the bound of the `M₂` marginal by the
  total `M₂` mass (`avg_sum_termTwoSecondHoisted_le_totalM2Mass`). The last is a Bessel bound
  over an injective family of frequencies, not a Parseval identity.

The final result is `finalFourthSecondBatchMass_le_const_mul_totalM2Mass`: if the `M₄`
conditional mass is at most `C` at every key and shared role, Term₂ is at most `C` times the
total `M₂` mass.

Of the three blocks of `TermTwoFourthPrivateIndex`, the removed-row block `r(4)∖r(2)` is
empty: it is `Fin 0` by `Basis26.NormalForm.r24_eq_zero`. For general `NormalForm.Blocks`
data with `carriers.r24 > 0`, `M₂` does read the whole `rRows` block, which lies in a kernel
block of `ambientBasis`, where the predicate of `secondRowSpace_le_span_secondRowBlock` is
`fun _ => True`; so independence of `M₂` from that block holds only because it is empty.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

variable {l : ℕ} {idx : Fin (l + 1)}
  {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-! ## Count reindexing for the Lemma 7.3 roles

The basis-(26) block sizes and the equation-(29) normal form give the same block sizes on
different finite types; these three `Equiv.cast`s identify them, as
`MainTheorem.Eq30.{shared,left,residual}CountEquiv` do for Term₁.
-/

/-- Reindex the Lemma 7.3 shared role `(W,Z,P,Q)` to the normal-form counts. -/
def MainTheorem.Eq30.termTwoSharedCountEquiv
    (data : Basis26.NormalForm A) (V : Type v) :
    Eq29.ClearedFrequency.TermTwoShared V
        data.source.sharedA2.n1 data.source.sharedA2.n3
        data.source.sharedA2.n5 data.source.a7Rank ≃
      Eq29.ClearedFrequency.TermTwoShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma3
        data.HN.carriers.phi5 data.HN.carriers.psi7a :=
  Equiv.cast (by
    rw [data.countsMatch.sigma1_eq, data.countsMatch.sigma3_eq,
      data.countsMatch.phi5_eq, data.countsMatch.psi7a_eq])

/-- Reindex the Lemma 7.3 private-left role `(Y,B,T,N)` to the normal-form
counts. -/
def MainTheorem.Eq30.termTwoLeftCountEquiv
    (data : Basis26.NormalForm A) (V : Type v) :
    Eq29.ClearedFrequency.TermTwoLeft V
        data.source.sharedA2.n2 data.source.sharedA2.n4
        data.source.sharedA2.n6 data.source.delta1Count ≃
      Eq29.ClearedFrequency.TermTwoLeft V
        data.HN.carriers.sigma2 data.HN.carriers.sigma4
        data.HN.carriers.phi6 data.HN.carriers.delta1 :=
  Equiv.cast (by
    rw [data.countsMatch.sigma2_eq, data.countsMatch.sigma4_eq,
      data.countsMatch.phi6_eq, data.countsMatch.delta1_eq])

/-- Reindex the Lemma 7.3 residual role `(D,S,X)` to the normal-form counts. -/
def MainTheorem.Eq30.termTwoResidualCountEquiv
    (data : Basis26.NormalForm A) (V : Type v) :
    Eq29.PaperFrequency.TermTwoResidual V
        data.source.a7ComplementCount data.source.a7Rank
        data.source.delta1Count ≃
      Eq29.PaperFrequency.TermTwoResidual V
        data.HN.carriers.d0Right data.HN.carriers.psi7a
        data.HN.carriers.delta1 :=
  Equiv.cast (by
    rw [data.countsMatch.d0Right_eq, data.countsMatch.psi7a_eq,
      data.countsMatch.delta1_eq])

/-- The Lemma 7.3 role presentation of one paper frequency, in the normal-form
counts: `Eq29.PaperFrequency.productEquivTermTwoRoles` (a regrouping of the eleven paper
blocks) followed by the three count reindexings. -/
def MainTheorem.Eq30.termTwoRoleEquiv
    (data : Basis26.NormalForm A) (V : Type v) :
    Eq29.PaperFrequency.Product V
        data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count ≃
      (Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma3 data.HN.carriers.phi5
          data.HN.carriers.psi7a ×
        Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
            data.HN.carriers.sigma4 data.HN.carriers.phi6
            data.HN.carriers.delta1 ×
          Eq29.PaperFrequency.TermTwoResidual V data.HN.carriers.d0Right
            data.HN.carriers.psi7a data.HN.carriers.delta1) :=
  (Eq29.PaperFrequency.productEquivTermTwoRoles V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count).trans
    (Equiv.prodCongr (MainTheorem.Eq30.termTwoSharedCountEquiv data V)
      (Equiv.prodCongr (MainTheorem.Eq30.termTwoLeftCountEquiv data V)
        (MainTheorem.Eq30.termTwoResidualCountEquiv data V)))

/-- The paper frequency carrying one prescribed Lemma 7.3 role triple. -/
def MainTheorem.Eq30.termTwoPaperOfRoles
    (data : Basis26.NormalForm A) (V : Type v)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (residual : Eq29.PaperFrequency.TermTwoResidual V data.HN.carriers.d0Right
      data.HN.carriers.psi7a data.HN.carriers.delta1) :
    Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count :=
  (MainTheorem.Eq30.termTwoRoleEquiv data V).symm (shared, left, residual)

/-! ## The Lemma 7.3 outer split -/

/-- Split the removed-row block into the part common to `M₄` and `M₂` and the
paper's `r(4) \ r(2)`; a reindexing by counts, using `r24 ≤ rRows`. -/
def MainTheorem.Eq30.termTwoRemovedRowEquiv
    (data : Basis26.NormalForm A) :
    Fin data.HN.carriers.rRows ≃
      Fin (data.HN.carriers.rRows - data.HN.carriers.r24) ⊕
        Fin data.HN.carriers.r24 := by
  have hle : data.HN.carriers.r24 ≤ data.HN.carriers.rRows := by
    rw [data.HN.carriers.r24_eq_n1]
    show data.HN.carriers.n1 ≤
      data.HN.carriers.n0 + data.HN.carriers.n1 + data.HN.carriers.n2 +
        data.HN.carriers.n3
    omega
  exact (finCongr (Nat.sub_add_cancel hle).symm).trans finSumFinEquiv.symm

/-- The Lemma 7.3 key: the paper's `(g, v, r(2) ∩ r(4), w, q_{Ω₁∪Ω₂})`, the outer
coordinates over which the paper takes its `max` before Appendix A.5.

As in Term₁ this is an index of coordinate blocks, not a prefix of an adapted basis: both
factors read it only through `termTwoStaticOuterEquiv.symm`. -/
abbrev MainTheorem.Eq30.TermTwoCommonOuterIndex
    (data : Basis26.NormalForm A) :=
  (((Fin data.HN.carriers.g ⊕
        Fin (data.HN.carriers.rRows - data.HN.carriers.r24)) ⊕
      Fin data.HN.carriers.v) ⊕ Fin data.HN.carriers.w) ⊕
    (Fin data.HN.carriers.omega1 ⊕ Fin data.HN.carriers.omega2)

/-- The outer coordinates averaged only inside the `M₄` factor: the paper's
`(r(4) \ r(2), u_Γ, p_{Ω₁∪Ω₂})`. (`z_{Ψ7b}` and `q_{Δ_{2:m}}` are the separate
`FinalStaticPsi`/`FinalStaticDelta` batches, which both factors of
`finalFourthSecondBatchMass` already average over.) -/
abbrev MainTheorem.Eq30.TermTwoFourthPrivateIndex
    (data : Basis26.NormalForm A) :=
  (Fin data.HN.carriers.r24 ⊕ Fin data.HN.carriers.gamma) ⊕
    (Fin data.HN.carriers.omega1 ⊕ Fin data.HN.carriers.omega2)

/-- Reorder the static core coordinates and the two `Omega` copies into the
Lemma 7.3 common and `M₄`-private coordinates. -/
def MainTheorem.Eq30.termTwoStaticIndexEquiv
    (data : Basis26.NormalForm A) :
    (CleanKStaticCoreIndex data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.gamma data.HN.carriers.w ⊕
      ((Fin data.HN.carriers.omega1 ⊕ Fin data.HN.carriers.omega2) ⊕
        (Fin data.HN.carriers.omega1 ⊕ Fin data.HN.carriers.omega2))) ≃
      (MainTheorem.Eq30.TermTwoCommonOuterIndex data ⊕
        MainTheorem.Eq30.TermTwoFourthPrivateIndex data) where
  toFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl g)))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl g))))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr row)))) =>
        match MainTheorem.Eq30.termTwoRemovedRowEquiv data row with
        | Sum.inl common =>
            Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr common))))
        | Sum.inr private4 => Sum.inr (Sum.inl (Sum.inl private4))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr value))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inr value)))
    | Sum.inl (Sum.inl (Sum.inr gamma)) => Sum.inr (Sum.inl (Sum.inr gamma))
    | Sum.inl (Sum.inr value) => Sum.inl (Sum.inl (Sum.inr value))
    | Sum.inr (Sum.inl pOmega) => Sum.inr (Sum.inr pOmega)
    | Sum.inr (Sum.inr qOmega) => Sum.inl (Sum.inr qOmega)
  invFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl g)))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl g))))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr common)))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr
          ((MainTheorem.Eq30.termTwoRemovedRowEquiv data).symm
            (Sum.inl common))))))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr value))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inr value)))
    | Sum.inl (Sum.inl (Sum.inr value)) => Sum.inl (Sum.inr value)
    | Sum.inl (Sum.inr qOmega) => Sum.inr (Sum.inr qOmega)
    | Sum.inr (Sum.inl (Sum.inl private4)) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr
          ((MainTheorem.Eq30.termTwoRemovedRowEquiv data).symm
            (Sum.inr private4))))))
    | Sum.inr (Sum.inl (Sum.inr gamma)) => Sum.inl (Sum.inl (Sum.inr gamma))
    | Sum.inr (Sum.inr pOmega) => Sum.inr (Sum.inl pOmega)
  left_inv x := by
    rcases x with ((((g | row) | value) | gamma) | value) | (pOmega | qOmega)
    · rfl
    · generalize hrow :
        MainTheorem.Eq30.termTwoRemovedRowEquiv data row = split
      rcases split with common | private4
      · simp only [hrow]
        congr 4
        rw [← hrow, Equiv.symm_apply_apply]
      · simp only [hrow]
        congr 4
        rw [← hrow, Equiv.symm_apply_apply]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  right_inv x := by
    rcases x with ((((g | common) | value) | value) | qOmega) |
      ((private4 | gamma) | pOmega)
    · rfl
    · simp only
      rw [Equiv.apply_symm_apply]
    · rfl
    · rfl
    · rfl
    · simp only
      rw [Equiv.apply_symm_apply]
    · rfl
    · rfl

/-- The Lemma 7.3 outer-variable split: the static outer assignment after §5.5 Step 3,
regrouped into the key `TermTwoCommonOuterIndex` and the `M₄`-private block. -/
def MainTheorem.Eq30.termTwoStaticOuterEquiv
    (data : Basis26.NormalForm A) (V : Type v) :
    MainTheorem.Eq30.FinalStaticOuter data V ≃
      ((MainTheorem.Eq30.TermTwoCommonOuterIndex data → V) ×
        (MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V)) :=
  (MainTheorem.Eq30.termOneStaticCountEquiv data V).trans
    ((((Equiv.prodAssoc _ _ _).trans
          (Equiv.prodCongr (Equiv.refl _)
            (Equiv.sumArrowEquivProdArrow _ _ V).symm)).trans
        (Equiv.sumArrowEquivProdArrow _ _ V).symm).trans
      ((Equiv.arrowCongr (MainTheorem.Eq30.termTwoStaticIndexEquiv data)
          (Equiv.refl V)).trans
        (Equiv.sumArrowEquivProdArrow _ _ V)))

/-! ## The two Lemma 7.3 role masses -/

/-- The `M₄` factor of `finalFourthSecondBatchMass` at one outer assignment and
one role triple: the square of the `M₄` Fourier coefficient at the K4 frequency of the
translated source, averaged over the `Ψ7b` and `Δ_{2:m}` batches. -/
noncomputable def MainTheorem.Eq30.termTwoFourthRoleSquareMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (residual : Eq29.PaperFrequency.TermTwoResidual V data.HN.carriers.d0Right
      data.HN.carriers.psi7a data.HN.carriers.delta1) : ℝ :=
  Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
    Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
      MainTheorem.Eq30.finalPaperFourthBatchFourierCoeff data hnormal B F
          outer 0 psiValues 0 deltaQ
          (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal
            (MainTheorem.Eq30.termTwoPaperOfRoles data V shared left
              residual)).2.2.2 ^ 2))

/-- The `M₂` factor of `finalFourthSecondBatchMass` at one outer assignment and
one role triple. -/
noncomputable def MainTheorem.Eq30.termTwoSecondRoleSquareMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (residual : Eq29.PaperFrequency.TermTwoResidual V data.HN.carriers.d0Right
      data.HN.carriers.psi7a data.HN.carriers.delta1) : ℝ :=
  Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
    Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
      MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F
          (data.paperRows hnormal) outer 0 0 deltaQ 1
          (dualFrequencyAction (Basis26.SecondRow.k2Map data)
            (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal
              (MainTheorem.Eq30.termTwoPaperOfRoles data V shared left
                residual)).2.1)
          psiValues ^ 2))

/-- The `M₄` role mass is an average of squares. -/
theorem MainTheorem.Eq30.termTwoFourthRoleSquareMass_nonneg
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (residual : Eq29.PaperFrequency.TermTwoResidual V data.HN.carriers.d0Right
      data.HN.carriers.psi7a data.HN.carriers.delta1) :
    0 ≤ MainTheorem.Eq30.termTwoFourthRoleSquareMass data hnormal B F outer
      shared left residual := by
  unfold MainTheorem.Eq30.termTwoFourthRoleSquareMass
  exact Probability.avg_nonneg fun _ => Probability.avg_nonneg fun _ => sq_nonneg _

/-- The `M₂` role mass is an average of squares. -/
theorem MainTheorem.Eq30.termTwoSecondRoleSquareMass_nonneg
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (residual : Eq29.PaperFrequency.TermTwoResidual V data.HN.carriers.d0Right
      data.HN.carriers.psi7a data.HN.carriers.delta1) :
    0 ≤ MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F outer
      shared left residual := by
  unfold MainTheorem.Eq30.termTwoSecondRoleSquareMass
  exact Probability.avg_nonneg fun _ => Probability.avg_nonneg fun _ => sq_nonneg _

/-! ## `M₄` does not depend on the residual roles

The paper: "`λ₄` depends on `V₄ = (W,Y,Z,B,P,T,Q,N)`", i.e. the `M₄` square does not see the
residual roles `S,D,X`. Formally this combines two facts:

* `Eq29.residualTranslation_apply`: the K4 residual translation leaves the K4 source fixed,
  so the `M₄` frequency of `paperRoleTranslatedSource` is `eq29ClearedK4SourceOf` of the
  paper blocks;
* `eq29ClearedK4SourceOf` reads exactly `W₁,Y₂,Z₃,B₄,P₅,T₆,Q₀,N₁`, and under
  `Eq29.PaperFrequency.productEquivTermTwoRoles` these are `shared = (W,Z,P,Q)` together with
  `left = (Y,B,T,N)`.

Both are statements about which coordinates a formula reads; no geometry or averaging is
involved.
-/

/-- The K4 frequency of the translated source of a paper frequency depends only on its
`(shared, left)` roles. -/
theorem MainTheorem.Eq30.paperRoleTranslatedSource_fourth_termTwoRoles_indep
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (residual residual' :
      Eq29.PaperFrequency.TermTwoResidual V data.HN.carriers.d0Right
        data.HN.carriers.psi7a data.HN.carriers.delta1) :
    (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal
        (MainTheorem.Eq30.termTwoPaperOfRoles data V shared left
          residual)).2.2.2 =
      (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal
        (MainTheorem.Eq30.termTwoPaperOfRoles data V shared left
          residual')).2.2.2 := by
  classical
  funext k
  rcases k with ((((((i | i) | i) | i) | i) | i) | (i | i)) <;> rfl

/-- The `M₄` role mass does not read the residual roles. -/
theorem MainTheorem.Eq30.termTwoFourthRoleSquareMass_residual_indep
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (residual residual' :
      Eq29.PaperFrequency.TermTwoResidual V data.HN.carriers.d0Right
        data.HN.carriers.psi7a data.HN.carriers.delta1) :
    MainTheorem.Eq30.termTwoFourthRoleSquareMass data hnormal B F outer shared
        left residual =
      MainTheorem.Eq30.termTwoFourthRoleSquareMass data hnormal B F outer shared
        left residual' := by
  unfold MainTheorem.Eq30.termTwoFourthRoleSquareMass
  rw [MainTheorem.Eq30.paperRoleTranslatedSource_fourth_termTwoRoles_indep
    data hnormal shared left residual residual']

/-! ## The role regrouping of the equation-(30) Term₂ -/

/-- The zero Lemma 7.3 private-left role, at which the `M₂` factor is read
after the sigma-clearing reindex. -/
def MainTheorem.Eq30.termTwoZeroLeft
    (data : Basis26.NormalForm A) (V : Type v) [Zero V] :
    Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1 :=
  { Y := 0, B := 0, T := 0, N := 0 }

/-- The role presentation of Term₂: pure reindexing of the paper
frequency sum by `termTwoRoleEquiv`; no factor is touched. -/
theorem MainTheorem.Eq30.finalFourthSecondBatchMass_eq_avg_sum_roles
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.finalFourthSecondBatchMass data hnormal B F
        (data.paperRows hnormal) =
      Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
        ∑ shared : Eq29.ClearedFrequency.TermTwoShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma3
            data.HN.carriers.phi5 data.HN.carriers.psi7a,
          ∑ left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
              data.HN.carriers.sigma4 data.HN.carriers.phi6
              data.HN.carriers.delta1,
            ∑ residual : Eq29.PaperFrequency.TermTwoResidual V
                data.HN.carriers.d0Right data.HN.carriers.psi7a
                data.HN.carriers.delta1,
              MainTheorem.Eq30.termTwoFourthRoleSquareMass data hnormal B F
                  outer shared left residual *
                MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F
                  outer shared left residual) := by
  classical
  unfold MainTheorem.Eq30.finalFourthSecondBatchMass
  refine congrArg Probability.avg (funext fun outer => ?_)
  rw [← Equiv.sum_comp (MainTheorem.Eq30.termTwoRoleEquiv data V).symm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun shared _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

/-! ## Two facts about the dependence of `M₂`

These are the statements Lemma 7.3 makes about `λ₂`. They are equalities of sums over the
residual roles, not pointwise claims, because the shift absorbed by the reindexing is a
translation of the whole residual block, not of an individual residual role.
-/

/-! ### Removing the private-left roles by reindexing the residual sum

The K4 residual shift `Eq29.residualShift2 … (fourthK4ResidualAfterThirdShear …)` has no
component on the four shared K2 targets `Z₁, Z₃, Z₅, Z₀`
(`MainTheorem.Eq30.dualFrequencyAction_residualShift2_shared_eq_zero`), so it is supported on
the three residual targets `Q₀, Q₀'', Q₁`. The reindexing `residual ↦ residual + σ(Y,B,T,N)`
therefore absorbs the whole dependence of the `M₂` factor on `left`, as in Lemma 7.3.
-/

/-- The `M₂` role mass read as a function of the second Fourier source alone.
`termTwoSecondRoleSquareMass` is definitionally this at the translated K2
source. -/
noncomputable def MainTheorem.Eq30.termTwoSecondSourceSquareMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (k2 : Eq29.ClearedK2Index data.source.sharedA2.n1
      data.source.sharedA2.n3 data.source.sharedA2.n5 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count → V) : ℝ :=
  Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
    Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
      MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F
          (data.paperRows hnormal) outer 0 0 deltaQ 1
          (dualFrequencyAction (Basis26.SecondRow.k2Map data) k2)
          psiValues ^ 2))

/-- `termTwoSecondRoleSquareMass` reads its role triple only through the
translated K2 source. -/
theorem MainTheorem.Eq30.termTwoSecondRoleSquareMass_eq_sourceMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (residual : Eq29.PaperFrequency.TermTwoResidual V data.HN.carriers.d0Right
      data.HN.carriers.psi7a data.HN.carriers.delta1) :
    MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F outer
        shared left residual =
      MainTheorem.Eq30.termTwoSecondSourceSquareMass data hnormal B F outer
        (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal
          (MainTheorem.Eq30.termTwoPaperOfRoles data V shared left
            residual)).2.1 :=
  rfl

/-- The Lemma 7.3 paper frequency built directly from role blocks at the
*source* counts, i.e. before the three `Equiv.cast` count reindexings. -/
def MainTheorem.Eq30.termTwoSourcePaperOfRoles
    (data : Basis26.NormalForm A) (V : Type v) [AddCommGroup V] [Module F2 V]
    (S : Eq29.ClearedFrequency.TermTwoShared V data.source.sharedA2.n1
      data.source.sharedA2.n3 data.source.sharedA2.n5 data.source.a7Rank)
    (L : Eq29.ClearedFrequency.TermTwoLeft V data.source.sharedA2.n2
      data.source.sharedA2.n4 data.source.sharedA2.n6
      data.source.delta1Count)
    (R : Eq29.PaperFrequency.TermTwoResidual V data.source.a7ComplementCount
      data.source.a7Rank data.source.delta1Count) :
    Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count :=
  (Eq29.PaperFrequency.productEquivTermTwoRoles V
    data.source.sharedA2.n1 data.source.sharedA2.n2
    data.source.sharedA2.n3 data.source.sharedA2.n4
    data.source.sharedA2.n5 data.source.sharedA2.n6
    data.source.a7Rank data.source.a7ComplementCount
    data.source.delta1Count).symm (S, L, R)

/-- The count reindexings of `termTwoRoleEquiv` are transparent: the paper
frequency of a role triple is the source-count paper frequency of the
recast roles. -/
theorem MainTheorem.Eq30.termTwoPaperOfRoles_eq_sourcePaper
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (residual : Eq29.PaperFrequency.TermTwoResidual V data.HN.carriers.d0Right
      data.HN.carriers.psi7a data.HN.carriers.delta1) :
    MainTheorem.Eq30.termTwoPaperOfRoles data V shared left residual =
      MainTheorem.Eq30.termTwoSourcePaperOfRoles data V
        ((MainTheorem.Eq30.termTwoSharedCountEquiv data V).symm shared)
        ((MainTheorem.Eq30.termTwoLeftCountEquiv data V).symm left)
        ((MainTheorem.Eq30.termTwoResidualCountEquiv data V).symm residual) :=
  rfl

/-- The paper's `σ(Y,B,T,N)`: the K2 frequency shift that the K4 residual adds to the
second source at one `(shared, left)` pair. By `termTwoK4SourceOfRoles_residual_irrel` it does
not depend on the residual roles. -/
noncomputable def MainTheorem.Eq30.termTwoK2ResidualShift
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (S : Eq29.ClearedFrequency.TermTwoShared V data.source.sharedA2.n1
      data.source.sharedA2.n3 data.source.sharedA2.n5 data.source.a7Rank)
    (L : Eq29.ClearedFrequency.TermTwoLeft V data.source.sharedA2.n2
      data.source.sharedA2.n4 data.source.sharedA2.n6
      data.source.delta1Count) :
    Eq29.ClearedK2Index data.source.sharedA2.n1 data.source.sharedA2.n3
      data.source.sharedA2.n5 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count → V :=
  dualFrequencyAction
    (Eq29.residualShift2 data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count
      (MainTheorem.Eq30.fourthK4ResidualAfterThirdShear data hnormal))
    (Eq29.PaperFrequency.kSourceFourOfProduct
      (MainTheorem.Eq30.termTwoSourcePaperOfRoles data V S L 0)).2.2.2

/-- The translated K2 source is the clean role source plus the `σ(Y,B,T,N)`
shift.  This is `Eq29.residualTranslation_apply` at a role triple. -/
theorem MainTheorem.Eq30.termTwoSourcePaper_k2_eq
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (S : Eq29.ClearedFrequency.TermTwoShared V data.source.sharedA2.n1
      data.source.sharedA2.n3 data.source.sharedA2.n5 data.source.a7Rank)
    (L : Eq29.ClearedFrequency.TermTwoLeft V data.source.sharedA2.n2
      data.source.sharedA2.n4 data.source.sharedA2.n6
      data.source.delta1Count)
    (R : Eq29.PaperFrequency.TermTwoResidual V data.source.a7ComplementCount
      data.source.a7Rank data.source.delta1Count) :
    (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal
        (MainTheorem.Eq30.termTwoSourcePaperOfRoles data V S L R)).2.1 =
      fun k => Eq29.PaperFrequency.termTwoK2SourceOfRoles S L R k +
        MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L k := by
  have heq := Eq29.residualTranslation_apply
    data.source.sharedA2.n1 data.source.sharedA2.n2 data.source.sharedA2.n3
    data.source.sharedA2.n4 data.source.sharedA2.n5 data.source.sharedA2.n6
    data.source.a7Rank data.source.a7ComplementCount data.source.delta1Count
    (MainTheorem.Eq30.fourthK4ResidualAfterThirdShear data hnormal)
    (Eq29.PaperFrequency.kSourceFourOfProduct
      (MainTheorem.Eq30.termTwoSourcePaperOfRoles data V S L R))
  unfold MainTheorem.Eq30.paperRoleTranslatedSource
  rw [heq]
  unfold MainTheorem.Eq30.termTwoK2ResidualShift
  have hk4 :
      (Eq29.PaperFrequency.kSourceFourOfProduct
          (MainTheorem.Eq30.termTwoSourcePaperOfRoles data V S L R)).2.2.2 =
        (Eq29.PaperFrequency.kSourceFourOfProduct
          (MainTheorem.Eq30.termTwoSourcePaperOfRoles data V S L 0)).2.2.2 :=
    Eq29.PaperFrequency.termTwoK4SourceOfRoles_residual_irrel S L R 0
  rw [hk4]
  rfl

/-- The residual translation that absorbs the change of private-left role:
`σ(Y,B,T,N)` differs between `L` and `L'` only on the three *residual* K2
targets `Q₀, Q₀'', Q₁`, and this is that difference read as a residual role. -/
noncomputable def MainTheorem.Eq30.termTwoK2ShiftDiff
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (S : Eq29.ClearedFrequency.TermTwoShared V data.source.sharedA2.n1
      data.source.sharedA2.n3 data.source.sharedA2.n5 data.source.a7Rank)
    (L L' : Eq29.ClearedFrequency.TermTwoLeft V data.source.sharedA2.n2
      data.source.sharedA2.n4 data.source.sharedA2.n6
      data.source.delta1Count) :
    Eq29.PaperFrequency.TermTwoResidual V data.source.a7ComplementCount
      data.source.a7Rank data.source.delta1Count where
  D i := MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L'
      (eq29ClearedK2_Q0pp i) -
    MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
      (eq29ClearedK2_Q0pp i)
  S i := MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L'
      (eq29ClearedK2_Q0 i) -
    MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
      (eq29ClearedK2_Q0 i)
  X i := MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L'
      (eq29ClearedK2_Q1 i) -
    MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
      (eq29ClearedK2_Q1 i)

/-- Translating the residual role by `termTwoK2ShiftDiff` turns the translated K2 source
at private-left role `L` into the one at `L'`. This is the step of Lemma 7.3 that writes
`V₂ = (S,D,X,W,Z,P,Q)`; it holds because the K4 residual shift vanishes on the four shared
slots (`MainTheorem.Eq30.dualFrequencyAction_residualShift2_shared_eq_zero`). -/
theorem MainTheorem.Eq30.termTwoSourcePaper_k2_translate_left
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (S : Eq29.ClearedFrequency.TermTwoShared V data.source.sharedA2.n1
      data.source.sharedA2.n3 data.source.sharedA2.n5 data.source.a7Rank)
    (L L' : Eq29.ClearedFrequency.TermTwoLeft V data.source.sharedA2.n2
      data.source.sharedA2.n4 data.source.sharedA2.n6
      data.source.delta1Count)
    (R : Eq29.PaperFrequency.TermTwoResidual V data.source.a7ComplementCount
      data.source.a7Rank data.source.delta1Count) :
    (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal
        (MainTheorem.Eq30.termTwoSourcePaperOfRoles data V S L
          (R + MainTheorem.Eq30.termTwoK2ShiftDiff data hnormal S L L'))).2.1 =
      (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal
        (MainTheorem.Eq30.termTwoSourcePaperOfRoles data V S L' R)).2.1 := by
  obtain ⟨hz1, hz3, hz5, hz0⟩ :=
    MainTheorem.Eq30.dualFrequencyAction_residualShift2_shared_eq_zero
      data hnormal
      (Eq29.PaperFrequency.kSourceFourOfProduct
        (MainTheorem.Eq30.termTwoSourcePaperOfRoles data V S L 0)).2.2.2
  obtain ⟨hz1', hz3', hz5', hz0'⟩ :=
    MainTheorem.Eq30.dualFrequencyAction_residualShift2_shared_eq_zero
      data hnormal
      (Eq29.PaperFrequency.kSourceFourOfProduct
        (MainTheorem.Eq30.termTwoSourcePaperOfRoles data V S L' 0)).2.2.2
  rw [MainTheorem.Eq30.termTwoSourcePaper_k2_eq data hnormal S L,
    MainTheorem.Eq30.termTwoSourcePaper_k2_eq data hnormal S L']
  funext k
  rcases k with ((((i | i) | i) | (i | i)) | (i | i))
  · have h : MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))) = 0 := hz1 i
    have h' : MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L'
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))) = 0 := hz1' i
    rw [h, h', add_zero, add_zero]
    rfl
  · have h : MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) = 0 := hz3 i
    have h' : MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L'
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) = 0 := hz3' i
    rw [h, h', add_zero, add_zero]
    rfl
  · have h : MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
        (Sum.inl (Sum.inl (Sum.inr i))) = 0 := hz5 i
    have h' : MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L'
        (Sum.inl (Sum.inl (Sum.inr i))) = 0 := hz5' i
    rw [h, h', add_zero, add_zero]
    rfl
  · show (R + MainTheorem.Eq30.termTwoK2ShiftDiff data hnormal S L L').S i +
        MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
          (eq29ClearedK2_Q0 i) =
      R.S i + MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L'
        (eq29ClearedK2_Q0 i)
    rw [Eq29.PaperFrequency.TermTwoResidual.add_S]
    show R.S i + (MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L'
          (eq29ClearedK2_Q0 i) -
        MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
          (eq29ClearedK2_Q0 i)) +
      MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
        (eq29ClearedK2_Q0 i) = _
    abel
  · have h : MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
        (Sum.inl (Sum.inr (Sum.inr i))) = 0 := hz0 i
    have h' : MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L'
        (Sum.inl (Sum.inr (Sum.inr i))) = 0 := hz0' i
    rw [h, h', add_zero, add_zero]
    rfl
  · show (R + MainTheorem.Eq30.termTwoK2ShiftDiff data hnormal S L L').D i +
        MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
          (eq29ClearedK2_Q0pp i) =
      R.D i + MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L'
        (eq29ClearedK2_Q0pp i)
    rw [Eq29.PaperFrequency.TermTwoResidual.add_D]
    show R.D i + (MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L'
          (eq29ClearedK2_Q0pp i) -
        MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
          (eq29ClearedK2_Q0pp i)) +
      MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
        (eq29ClearedK2_Q0pp i) = _
    abel
  · show (R + MainTheorem.Eq30.termTwoK2ShiftDiff data hnormal S L L').X i +
        MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
          (eq29ClearedK2_Q1 i) =
      R.X i + MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L'
        (eq29ClearedK2_Q1 i)
    rw [Eq29.PaperFrequency.TermTwoResidual.add_X]
    show R.X i + (MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L'
          (eq29ClearedK2_Q1 i) -
        MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
          (eq29ClearedK2_Q1 i)) +
      MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
        (eq29ClearedK2_Q1 i) = _
    abel

/-- At the source counts, the sum of the `M₂` mass over the residual roles does not
depend on the private-left role: translating the residual by `termTwoK2ShiftDiff` is a
bijection of the residual group. -/
theorem MainTheorem.Eq30.sum_termTwoSecondSourceSquareMass_left_indep
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (S : Eq29.ClearedFrequency.TermTwoShared V data.source.sharedA2.n1
      data.source.sharedA2.n3 data.source.sharedA2.n5 data.source.a7Rank)
    (L L' : Eq29.ClearedFrequency.TermTwoLeft V data.source.sharedA2.n2
      data.source.sharedA2.n4 data.source.sharedA2.n6
      data.source.delta1Count) :
    (∑ R : Eq29.PaperFrequency.TermTwoResidual V
        data.source.a7ComplementCount data.source.a7Rank
        data.source.delta1Count,
      MainTheorem.Eq30.termTwoSecondSourceSquareMass data hnormal B F outer
        (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal
          (MainTheorem.Eq30.termTwoSourcePaperOfRoles data V S L R)).2.1) =
      ∑ R : Eq29.PaperFrequency.TermTwoResidual V
          data.source.a7ComplementCount data.source.a7Rank
          data.source.delta1Count,
        MainTheorem.Eq30.termTwoSecondSourceSquareMass data hnormal B F outer
          (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal
            (MainTheorem.Eq30.termTwoSourcePaperOfRoles data V S L' R)).2.1 := by
  classical
  refine (Fintype.sum_equiv
    (Equiv.addRight (MainTheorem.Eq30.termTwoK2ShiftDiff data hnormal S L L'))
    _ _ ?_).symm
  intro R
  exact congrArg
    (MainTheorem.Eq30.termTwoSecondSourceSquareMass data hnormal B F outer)
    (MainTheorem.Eq30.termTwoSourcePaper_k2_translate_left
      data hnormal S L L' R).symm

/-- The sum of the `M₂` role mass over the residual roles does not depend on the
private-left role. This is Lemma 7.3's "since `S, D, X` do not appear in `V₄`, we might as
well write `V₂ = (S,D,X,W,Z,P,Q)`": the private-left roles `(Y,B,T,N)` enter the `M₂` factor
only through the K4 residual shift `Eq29.residualShift2`, which translates the residual block
by `residual ↦ residual + σ(Y,B,T,N)`, so a sum over the whole residual group does not see
`left`.

The ingredients:

* `Eq29.residualTranslation_apply` gives
  `(paperRoleTranslatedSource … paper).2.1
     = eq29ClearedK2SourceOf (ofProduct paper)
       + dualFrequencyAction (Eq29.residualShift2 … fourthK4ResidualAfterThirdShear)
           (eq29ClearedK4SourceOf (ofProduct paper))`
  (`MainTheorem.Eq30.termTwoSourcePaper_k2_eq`);
* the first summand is `Eq29.PaperFrequency.termTwoK2SourceOfRoles shared left residual`,
  which does not read `left`, so `left` enters `M₂` only through the shift vector;
* the shift vanishes on the four shared slots `Z₁, Z₃, Z₅, Z₀`
  (`MainTheorem.Eq30.dualFrequencyAction_residualShift2_shared_eq_zero`).

That last fact has three parts. `fourthSigmaMap_k4_head_eq_zero` covers `Z₅`.

* `Z₁` and `Z₃` are the `z` coordinates `z_{Ψ₁}`, `z_{Ψ₃}` of the first and third Lemma A.2
  blocks. The lemmas used for `Z₅` (`simultaneousStaticLiveCoordinateEquiv_apply_clean`,
  `fullA7SimultaneousCoordinateEquiv_apply_clean`, `a2SigmaCoordinates_apply_clean`,
  `a7LiveCoordinate_nilpotent_eq_zero`) hold for an arbitrary `K_{AYZ}` coordinate; the only
  input specific to `Z₅` is the vanishing of the eq.-(19)/(20) tail `σ(y_{Φ₁,Φ₅})`, which is a
  pure `y` vector and so vanishes on every `z` copy, `Z₁` and `Z₃` included. Moreover
  `eq29ClearedT4` has `z₁ = W₁` and `z₃ = Z₃`, matching `cleanA2Row`.
* `Z₀ = z_{Ψ₇a}` is the pivot of the `A₇a` rows (the Step 2 lifts of a basis of the range of
  the `A₇` graph map), at which `Basis26.Source.fourthSourceLiveMap_apply_a7RangeZ`
  recovers the `K4` coordinate `Q₀` that `eq29ClearedT4` places there.

The proof reindexes the residual sum along `Equiv.addRight` (`Fintype.sum_equiv`), translating
by `MainTheorem.Eq30.termTwoK2ShiftDiff`. -/
theorem MainTheorem.Eq30.sum_termTwoSecondRoleSquareMass_left_indep
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left left' : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1) :
    (∑ residual : Eq29.PaperFrequency.TermTwoResidual V
        data.HN.carriers.d0Right data.HN.carriers.psi7a
        data.HN.carriers.delta1,
      MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F outer
        shared left residual) =
      ∑ residual : Eq29.PaperFrequency.TermTwoResidual V
          data.HN.carriers.d0Right data.HN.carriers.psi7a
          data.HN.carriers.delta1,
        MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F outer
          shared left' residual := by
  classical
  have key : ∀ (l0 : Eq29.ClearedFrequency.TermTwoLeft V
        data.HN.carriers.sigma2 data.HN.carriers.sigma4
        data.HN.carriers.phi6 data.HN.carriers.delta1)
      (r : Eq29.PaperFrequency.TermTwoResidual V data.HN.carriers.d0Right
        data.HN.carriers.psi7a data.HN.carriers.delta1),
      MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F outer
          shared l0 r =
        MainTheorem.Eq30.termTwoSecondSourceSquareMass data hnormal B F outer
          (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal
            (MainTheorem.Eq30.termTwoSourcePaperOfRoles data V
              ((MainTheorem.Eq30.termTwoSharedCountEquiv data V).symm shared)
              ((MainTheorem.Eq30.termTwoLeftCountEquiv data V).symm l0)
              ((MainTheorem.Eq30.termTwoResidualCountEquiv data V).symm
                r))).2.1 := by
    intro l0 r
    rw [MainTheorem.Eq30.termTwoSecondRoleSquareMass_eq_sourceMass,
      MainTheorem.Eq30.termTwoPaperOfRoles_eq_sourcePaper]
  have htrans : ∀ (l0 : Eq29.ClearedFrequency.TermTwoLeft V
        data.HN.carriers.sigma2 data.HN.carriers.sigma4
        data.HN.carriers.phi6 data.HN.carriers.delta1),
      (∑ r : Eq29.PaperFrequency.TermTwoResidual V data.HN.carriers.d0Right
          data.HN.carriers.psi7a data.HN.carriers.delta1,
        MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F outer
          shared l0 r) =
        ∑ R : Eq29.PaperFrequency.TermTwoResidual V
            data.source.a7ComplementCount data.source.a7Rank
            data.source.delta1Count,
          MainTheorem.Eq30.termTwoSecondSourceSquareMass data hnormal B F outer
            (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal
              (MainTheorem.Eq30.termTwoSourcePaperOfRoles data V
                ((MainTheorem.Eq30.termTwoSharedCountEquiv data V).symm shared)
                ((MainTheorem.Eq30.termTwoLeftCountEquiv data V).symm l0)
                R)).2.1 := by
    intro l0
    rw [← Equiv.sum_comp (MainTheorem.Eq30.termTwoResidualCountEquiv data V)
      (fun r => MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F
        outer shared l0 r)]
    refine Finset.sum_congr rfl (fun R _ => ?_)
    rw [key l0 ((MainTheorem.Eq30.termTwoResidualCountEquiv data V) R),
      Equiv.symm_apply_apply]
  rw [htrans left, htrans left']
  exact MainTheorem.Eq30.sum_termTwoSecondSourceSquareMass_left_indep
    data hnormal B F outer
    ((MainTheorem.Eq30.termTwoSharedCountEquiv data V).symm shared)
    ((MainTheorem.Eq30.termTwoLeftCountEquiv data V).symm left)
    ((MainTheorem.Eq30.termTwoLeftCountEquiv data V).symm left')

/-! ### The `M₄`-private block inside the reconstructed static core

Three `rfl` computation rules for `termTwoStaticOuterEquiv`, then two agreement lemmas that
isolate the three blocks of `TermTwoFourthPrivateIndex`.
-/

/-- The removed-row reindexing at a removed-row coordinate, split into the common and
`M₄`-private cases. The Term₂ analogue of
`MainTheorem.Eq30.termOneStaticCoreEquiv_rRows`. -/
theorem MainTheorem.Eq30.termTwoStaticIndexEquiv_rRows
    (data : Basis26.NormalForm A) (row : Fin data.HN.carriers.rRows) :
    MainTheorem.Eq30.termTwoStaticIndexEquiv data
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr row))))) =
      Sum.elim (fun cm => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr cm)))))
        (fun i => Sum.inr (Sum.inl (Sum.inl i)))
        (MainTheorem.Eq30.termTwoRemovedRowEquiv data row) := by
  rcases h : MainTheorem.Eq30.termTwoRemovedRowEquiv data row with cm | i <;>
    simp [MainTheorem.Eq30.termTwoStaticIndexEquiv, h]

/-- The removed-row coordinate of the reconstructed static core. -/
theorem MainTheorem.Eq30.termTwoStaticOuterEquiv_symm_core_rRows
    (data : Basis26.NormalForm A) (V : Type v)
    (common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V)
    (private4 : MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V)
    (row : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) :
    ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
        (common, private4)).1.1 (Sum.inl (Sum.inl (Sum.inl (Sum.inr row)))) =
      Sum.elim common private4
        (MainTheorem.Eq30.termTwoStaticIndexEquiv data
          (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr
            (finCongr data.countsMatch.rRows_eq.symm row))))))) := rfl

/-- The final `Gamma` coordinate of the reconstructed static core is the
`u_Γ` part of the `M₄`-private block, reindexed by block counts. -/
theorem MainTheorem.Eq30.termTwoStaticOuterEquiv_symm_core_gamma
    (data : Basis26.NormalForm A) (V : Type v)
    (common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V)
    (private4 : MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V)
    (j : Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
      A data.source.finePartition)) :
    ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
        (common, private4)).1.1 (Sum.inl (Sum.inr j)) =
      private4 (Sum.inl (Sum.inr
        (finCongr data.countsMatch.gamma_eq.symm j))) := rfl

/-- The reconstructed static core reads the `M₄`-private block only through its
non-`Ω` part. -/
theorem MainTheorem.Eq30.termTwoStaticOuterEquiv_symm_core_of_agree_inl
    (data : Basis26.NormalForm A) (V : Type v)
    (common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V)
    (private4 private4' : MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V)
    (hagree : ∀ x, private4 (Sum.inl x) = private4' (Sum.inl x)) :
    ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
        (common, private4)).1.1 =
      ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
        (common, private4')).1.1 := by
  funext c
  rcases c with (((gj | row) | vj) | gm) | wj
  · rfl
  · rw [MainTheorem.Eq30.termTwoStaticOuterEquiv_symm_core_rRows,
      MainTheorem.Eq30.termTwoStaticOuterEquiv_symm_core_rRows,
      MainTheorem.Eq30.termTwoStaticIndexEquiv_rRows]
    rcases hsplit : MainTheorem.Eq30.termTwoRemovedRowEquiv data
        (finCongr data.countsMatch.rRows_eq.symm row) with cm | i
    · rfl
    · exact hagree _
  · rfl
  · rw [MainTheorem.Eq30.termTwoStaticOuterEquiv_symm_core_gamma,
      MainTheorem.Eq30.termTwoStaticOuterEquiv_symm_core_gamma]
    exact hagree _
  · rfl

/-- Two assignments of the `M₄`-private block give the same reconstructed static core
away from the final `Gamma` block.

The only other private block is `r(4)∖r(2)`, and `Basis26.NormalForm.r24_eq_zero` makes it
`Fin 0`: `r24 = n1`, and in a `Basis26.NormalForm` the blocks `n1, n2, n3` are empty, so all
removed rows lie in the `n0` block, the paper's `r_123`. So the claim "λ₂ has zero coordinate
on the `r(4)∖r(2)` removed rows" holds here because the block is empty.

For general `NormalForm.Blocks` data with `r24 > 0` that claim is false: the `rRows` static
block is the kernel block of `ambientBasis` for the intersection of the first three row
spaces, every atom of which lies in `RS₁ ⊔ fourwise = RS₁`, so `M₂` reads the whole `rRows`
block (compare the `r(1)∖r(3)` analysis in
`Grassmann.Pseudorandom.Lemma72.RoleSupport.ThirdOmegaRoleTransfer`). This is also why the
predicate of `Basis26.secondRowSpace_le_span_secondRowBlock` on the kernel blocks is
`fun _ => True`. -/
theorem MainTheorem.Eq30.termTwoStaticOuterEquiv_symm_core_nonGamma
    (data : Basis26.NormalForm A) (V : Type v)
    (common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V)
    (private4 private4' : MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V)
    (c : CleanKStaticCoreIndex
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
        A data.source.finePartition)
      (NormalForm.BlockCounts.pureRightCount A))
    (hc : ∀ j : Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
        A data.source.finePartition),
      c ≠ Sum.inl (Sum.inr j)) :
    ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
        (common, private4)).1.1 c =
      ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
        (common, private4')).1.1 c := by
  rcases c with (((gj | row) | vj) | gm) | wj
  · rfl
  · rw [MainTheorem.Eq30.termTwoStaticOuterEquiv_symm_core_rRows,
      MainTheorem.Eq30.termTwoStaticOuterEquiv_symm_core_rRows,
      MainTheorem.Eq30.termTwoStaticIndexEquiv_rRows]
    rcases hsplit : MainTheorem.Eq30.termTwoRemovedRowEquiv data
        (finCongr data.countsMatch.rRows_eq.symm row) with cm | i
    · rfl
    · exfalso
      have h1 : (i : ℕ) < data.HN.carriers.r24 := i.isLt
      have h2 : data.HN.carriers.r24 = 0 := data.r24_eq_zero
      omega
  · rfl
  · exact absurd rfl (hc gm)
  · rfl

/-- The `Ω`-`P` part of the independence of `M₂` from the `M₄`-private block: two outer
assignments that agree off the `P` copy of the `Ω` block give the same `M₂` Fourier
coefficient. -/
theorem MainTheorem.Eq30.finalPaperBatchFourierCoeff_second_omegaP_indep_of_agree
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (outer outer' : MainTheorem.Eq30.FinalStaticOuter data V)
    (hcore : outer.1.1 = outer'.1.1) (hQ : outer.2 = outer'.2)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (frequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F rows outer
        gammaBarValues deltaP deltaQ 1 frequency psiValues =
      MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F rows outer'
        gammaBarValues deltaP deltaQ 1 frequency psiValues := by
  have h := MainTheorem.Eq30.finalPaperBatchFourierCoeff_second_omegaP_independent
    data hnormal B hB F rows hrows outer outer.1.2 outer'.1.2 gammaBarValues
    psiValues deltaP deltaQ frequency
  have hEq : ((outer.1.1, outer'.1.2), outer.2) = outer' :=
    Prod.ext (Prod.ext hcore rfl) hQ
  exact h.trans (congrArg (fun o =>
    MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F rows o
      gammaBarValues deltaP deltaQ 1 frequency psiValues) hEq)

/-- `λ₂` does not depend on the `M₄`-private outer block. Lemma 7.3: "we have pushed the
expectation over `r(4) ∖ r(2), u_Γ, p_{Ω₁∪Ω₂}` inside as `λ₂` does not depend on them". Under
`termTwoStaticOuterEquiv` that block is `TermTwoFourthPrivateIndex`.

As for its Term₁ analogues
`MainTheorem.Eq30.{firstSquareFinal_thirdPrivate_invariant, thirdSquareFinal_v_invariant}`,
this is a pointwise statement: the `M₂` row never reads those basis-(26) atoms.

The three blocks of `TermTwoFourthPrivateIndex` are handled separately, the `Ω` block first
and the `Γ` block second, through an intermediate assignment `mid` that agrees with
`private4` off `Ω` and with `private4'` on `Ω`:

* `p_{Ω₁∪Ω₂}`: `MainTheorem.Eq30.secondRowFiber_omegaP_independent`, whose geometric input is
  `Basis26.Source.secondRow_privateP_eq_zero` (proved atom by atom). Only the `P` copy is
  unread: `M₂x = g, r(2), v, q, w, z` by eq. (26), so `M₂` does read the `Q` copy.
* `u_Γ`: `MainTheorem.Eq30.finalPaperBatchFourierCoeff_second_finalGamma_independent`, the
  independence of `M₂` from the whole pure-left pair `(u_Γ, u_Γ̄)` before §5.5 Step 3
  (`secondRowFiber_gamma_independent` together with `secondRowFiber_gammaBar_independent`),
  transported across Step 3, which splits `A₁₁` and moves part of `Γ̄` into `Γ`.
* `r(4) ∖ r(2)`: the block is `Fin 0` by `Basis26.NormalForm.r24_eq_zero`; see
  `MainTheorem.Eq30.termTwoStaticOuterEquiv_symm_core_nonGamma`. -/
theorem MainTheorem.Eq30.termTwoSecondRoleSquareMass_fourthPrivate_indep
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V)
    (private4 private4' :
      MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (residual : Eq29.PaperFrequency.TermTwoResidual V data.HN.carriers.d0Right
      data.HN.carriers.psi7a data.HN.carriers.delta1) :
    MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F
        ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
          (common, private4)) shared left residual =
      MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F
        ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
          (common, private4')) shared left residual := by
  classical
  have hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace =
        (data.paperRows hnormal s).rowSpace := fun _ => rfl
  set mid : MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V :=
    Sum.elim (fun x => private4 (Sum.inl x))
      (fun o => private4' (Sum.inr o)) with hmid
  have hcore1 :
      ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
          (common, private4)).1.1 =
        ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
          (common, mid)).1.1 :=
    MainTheorem.Eq30.termTwoStaticOuterEquiv_symm_core_of_agree_inl data V
      common private4 mid (fun _ => rfl)
  have hQ1 :
      ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
          (common, private4)).2 =
        ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
          (common, mid)).2 := rfl
  have hP2 :
      ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
          (common, mid)).1.2 =
        ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
          (common, private4')).1.2 := rfl
  have hQ2 :
      ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
          (common, mid)).2 =
        ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
          (common, private4')).2 := rfl
  unfold MainTheorem.Eq30.termTwoSecondRoleSquareMass
  refine congrArg Probability.avg (funext fun deltaQ => ?_)
  refine congrArg Probability.avg (funext fun psiValues => ?_)
  refine congrArg (fun x : ℝ => x ^ 2) ?_
  refine Eq.trans
    (MainTheorem.Eq30.finalPaperBatchFourierCoeff_second_omegaP_indep_of_agree
      data hnormal B hB F (data.paperRows hnormal) hrows _ _ hcore1 hQ1
      0 psiValues 0 deltaQ _) ?_
  exact MainTheorem.Eq30.finalPaperBatchFourierCoeff_second_finalGamma_independent
    data hnormal B hB F (data.paperRows hnormal) hrows _ _
    (MainTheorem.Eq30.termTwoStaticOuterEquiv_symm_core_nonGamma data V common
      mid private4')
    hP2 hQ2 0 psiValues 0 deltaQ _

/-! ## The two conditional masses at the Lemma 7.3 key -/

/-- The `M₄` conditional square mass at the Lemma 7.3 key.

The paper's first factor
`E_{r(4)∖r(2), u_Γ, p_Ω, z_{Ψ7b}, q_{Δ_{2:m}}}[ ∑_{Y,B,T,N} λ̂₄² ]` at fixed
`(g, v, r(2)∩r(4), w, q_Ω)` and fixed `(W,Z,P,Q)`. The residual roles are set to zero, which
loses nothing by `termTwoFourthRoleSquareMass_residual_indep`. -/
noncomputable def MainTheorem.Eq30.termTwoFourthHoistedConditionalSquareMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a) :
    ℝ :=
  Probability.avg (fun private4 :
      MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V =>
    ∑ left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
        data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1,
      MainTheorem.Eq30.termTwoFourthRoleSquareMass data hnormal B F
        ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
          (common, private4)) shared left 0)

/-- The `M₂` conditional square mass at the same key.

The paper's second factor `E_{z_{Ψ7b}, q_{Δ_{2:m}}}[ ∑_{S,D,X} λ̂₂² ]`: the `M₄`-private outer
block is set to zero (no loss, by `termTwoSecondRoleSquareMass_fourthPrivate_indep`), and so
are the private-left roles (no loss, by `sum_termTwoSecondRoleSquareMass_left_indep`). -/
noncomputable def MainTheorem.Eq30.termTwoSecondHoistedConditionalSquareMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a) :
    ℝ :=
  ∑ residual : Eq29.PaperFrequency.TermTwoResidual V data.HN.carriers.d0Right
      data.HN.carriers.psi7a data.HN.carriers.delta1,
    MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F
      ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm (common, 0))
      shared (MainTheorem.Eq30.termTwoZeroLeft data V) residual

/-- The `M₄` conditional mass at the Lemma 7.3 key is nonnegative. -/
theorem MainTheorem.Eq30.termTwoFourthHoistedConditionalSquareMass_nonneg
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a) :
    0 ≤ MainTheorem.Eq30.termTwoFourthHoistedConditionalSquareMass data hnormal
      B F common shared := by
  unfold MainTheorem.Eq30.termTwoFourthHoistedConditionalSquareMass
  exact Probability.avg_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
    MainTheorem.Eq30.termTwoFourthRoleSquareMass_nonneg _ _ _ _ _ _ _ _

/-- The `M₂` conditional mass at the Lemma 7.3 key is nonnegative. -/
theorem MainTheorem.Eq30.termTwoSecondHoistedConditionalSquareMass_nonneg
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a) :
    0 ≤ MainTheorem.Eq30.termTwoSecondHoistedConditionalSquareMass data hnormal
      B F common shared := by
  unfold MainTheorem.Eq30.termTwoSecondHoistedConditionalSquareMass
  exact Finset.sum_nonneg fun _ _ =>
    MainTheorem.Eq30.termTwoSecondRoleSquareMass_nonneg _ _ _ _ _ _ _ _

/-! ## The formation equality for Term₂ -/

/-- At a fixed key `common`, the average over the `M₄`-private block of the sum over roles
factors as the product of the two conditional masses
`termTwoFourthHoistedConditionalSquareMass` and `termTwoSecondHoistedConditionalSquareMass`. -/
theorem MainTheorem.Eq30.avg_private_sum_roles_eq_hoisted_product
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a) :
    Probability.avg (fun private4 :
        MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V =>
      ∑ left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
          data.HN.carriers.sigma4 data.HN.carriers.phi6
          data.HN.carriers.delta1,
        ∑ residual : Eq29.PaperFrequency.TermTwoResidual V
            data.HN.carriers.d0Right data.HN.carriers.psi7a
            data.HN.carriers.delta1,
          MainTheorem.Eq30.termTwoFourthRoleSquareMass data hnormal B F
              ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
                (common, private4)) shared left residual *
            MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F
              ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
                (common, private4)) shared left residual) =
      MainTheorem.Eq30.termTwoFourthHoistedConditionalSquareMass data hnormal
          B F common shared *
        MainTheorem.Eq30.termTwoSecondHoistedConditionalSquareMass data hnormal
          B F common shared := by
  classical
  have hinner : ∀ (private4 :
      MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V)
      (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
        data.HN.carriers.sigma4 data.HN.carriers.phi6
        data.HN.carriers.delta1),
      (∑ residual : Eq29.PaperFrequency.TermTwoResidual V
          data.HN.carriers.d0Right data.HN.carriers.psi7a
          data.HN.carriers.delta1,
        MainTheorem.Eq30.termTwoFourthRoleSquareMass data hnormal B F
            ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
              (common, private4)) shared left residual *
          MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F
            ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
              (common, private4)) shared left residual) =
        MainTheorem.Eq30.termTwoFourthRoleSquareMass data hnormal B F
            ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
              (common, private4)) shared left 0 *
          MainTheorem.Eq30.termTwoSecondHoistedConditionalSquareMass data
            hnormal B F common shared := by
    intro private4 left
    have hM4 : ∀ residual : Eq29.PaperFrequency.TermTwoResidual V
        data.HN.carriers.d0Right data.HN.carriers.psi7a
        data.HN.carriers.delta1,
        MainTheorem.Eq30.termTwoFourthRoleSquareMass data hnormal B F
            ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
              (common, private4)) shared left residual =
          MainTheorem.Eq30.termTwoFourthRoleSquareMass data hnormal B F
            ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
              (common, private4)) shared left 0 := fun residual =>
      MainTheorem.Eq30.termTwoFourthRoleSquareMass_residual_indep data hnormal
        B F _ shared left residual 0
    rw [show (fun residual : Eq29.PaperFrequency.TermTwoResidual V
          data.HN.carriers.d0Right data.HN.carriers.psi7a
          data.HN.carriers.delta1 =>
        MainTheorem.Eq30.termTwoFourthRoleSquareMass data hnormal B F
            ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
              (common, private4)) shared left residual *
          MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F
            ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
              (common, private4)) shared left residual) =
        (fun residual : Eq29.PaperFrequency.TermTwoResidual V
            data.HN.carriers.d0Right data.HN.carriers.psi7a
            data.HN.carriers.delta1 =>
          MainTheorem.Eq30.termTwoFourthRoleSquareMass data hnormal B F
              ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
                (common, private4)) shared left 0 *
            MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F
              ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
                (common, private4)) shared left residual)
      from funext fun residual => by rw [hM4 residual]]
    rw [← Finset.mul_sum]
    refine congrArg (fun x : ℝ =>
      MainTheorem.Eq30.termTwoFourthRoleSquareMass data hnormal B F
        ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
          (common, private4)) shared left 0 * x) ?_
    unfold MainTheorem.Eq30.termTwoSecondHoistedConditionalSquareMass
    rw [MainTheorem.Eq30.sum_termTwoSecondRoleSquareMass_left_indep data hnormal
      B F _ shared left (MainTheorem.Eq30.termTwoZeroLeft data V)]
    exact Finset.sum_congr rfl fun residual _ =>
      MainTheorem.Eq30.termTwoSecondRoleSquareMass_fourthPrivate_indep data
        hnormal B hB F common private4 0 shared
        (MainTheorem.Eq30.termTwoZeroLeft data V) residual
  rw [show (fun private4 :
        MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V =>
      ∑ left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
          data.HN.carriers.sigma4 data.HN.carriers.phi6
          data.HN.carriers.delta1,
        ∑ residual : Eq29.PaperFrequency.TermTwoResidual V
            data.HN.carriers.d0Right data.HN.carriers.psi7a
            data.HN.carriers.delta1,
          MainTheorem.Eq30.termTwoFourthRoleSquareMass data hnormal B F
              ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
                (common, private4)) shared left residual *
            MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F
              ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
                (common, private4)) shared left residual) =
      (fun private4 :
          MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V =>
        (∑ left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
            data.HN.carriers.sigma4 data.HN.carriers.phi6
            data.HN.carriers.delta1,
          MainTheorem.Eq30.termTwoFourthRoleSquareMass data hnormal B F
            ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
              (common, private4)) shared left 0) *
          MainTheorem.Eq30.termTwoSecondHoistedConditionalSquareMass data
            hnormal B F common shared)
    from funext fun private4 => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun left _ => hinner private4 left]
  rw [avg_mul_right]
  rfl

/-- Term₂ of equation (30), after §5.5 Step 3, equals the Lemma 7.3 conditional product
over the key `TermTwoCommonOuterIndex`.

The outer expectation stays outside the `M₄`/`M₂` product, as in the paper; only the
`M₄`-private block `(r(4)∖r(2), u_Γ, p_Ω)` is moved inside, because `λ₂` does not read it. -/
theorem MainTheorem.Eq30.finalFourthSecondBatchMass_eq_hoisted
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.finalFourthSecondBatchMass data hnormal B F
        (data.paperRows hnormal) =
      Probability.avg (fun common :
          MainTheorem.Eq30.TermTwoCommonOuterIndex data → V =>
        ∑ shared : Eq29.ClearedFrequency.TermTwoShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma3
            data.HN.carriers.phi5 data.HN.carriers.psi7a,
          MainTheorem.Eq30.termTwoFourthHoistedConditionalSquareMass data
              hnormal B F common shared *
            MainTheorem.Eq30.termTwoSecondHoistedConditionalSquareMass data
              hnormal B F common shared) := by
  classical
  have : Nonempty V := ⟨0⟩
  rw [MainTheorem.Eq30.finalFourthSecondBatchMass_eq_avg_sum_roles
    data hnormal B F]
  rw [← avg_comp_equiv (MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm]
  rw [Probability.avg_prod_eq_avg_avg
    (fun common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V =>
      fun private4 : MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V =>
        ∑ shared : Eq29.ClearedFrequency.TermTwoShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma3
            data.HN.carriers.phi5 data.HN.carriers.psi7a,
          ∑ left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
              data.HN.carriers.sigma4 data.HN.carriers.phi6
              data.HN.carriers.delta1,
            ∑ residual : Eq29.PaperFrequency.TermTwoResidual V
                data.HN.carriers.d0Right data.HN.carriers.psi7a
                data.HN.carriers.delta1,
              MainTheorem.Eq30.termTwoFourthRoleSquareMass data hnormal B F
                  ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
                    (common, private4)) shared left residual *
                MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F
                  ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
                    (common, private4)) shared left residual)]
  refine congrArg Probability.avg (funext fun common => ?_)
  rw [Probability.avg_sum_comm]
  exact Finset.sum_congr rfl fun shared _ =>
    MainTheorem.Eq30.avg_private_sum_roles_eq_hoisted_product data hnormal B hB
      F common shared

/-! ## Appendix A.5 at the Lemma 7.3 key -/

/-- Appendix A.5 for Term₂: if the `M₄` conditional mass is at most `C` at every key and
shared role, Term₂ is at most `C` times the average over keys of the summed `M₂` conditional
mass.

This is `MainTheorem.Eq30.avg_sum_mul_le_const_mul_avg_sum` at the key `common`, the lemma
Term₁ uses in `paperNativeTermOneHoisted_le_bound_mul_zoomAvgSq`. -/
theorem MainTheorem.Eq30.finalFourthSecondBatchMass_le_const_mul_avg_sum_second
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (C : ℝ)
    (hC : ∀ (common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V)
        (shared : Eq29.ClearedFrequency.TermTwoShared V
          data.HN.carriers.sigma1 data.HN.carriers.sigma3
          data.HN.carriers.phi5 data.HN.carriers.psi7a),
      MainTheorem.Eq30.termTwoFourthHoistedConditionalSquareMass data hnormal
        B F common shared ≤ C) :
    MainTheorem.Eq30.finalFourthSecondBatchMass data hnormal B F
        (data.paperRows hnormal) ≤
      C *
        Probability.avg (fun common :
            MainTheorem.Eq30.TermTwoCommonOuterIndex data → V =>
          ∑ shared : Eq29.ClearedFrequency.TermTwoShared V
              data.HN.carriers.sigma1 data.HN.carriers.sigma3
              data.HN.carriers.phi5 data.HN.carriers.psi7a,
            MainTheorem.Eq30.termTwoSecondHoistedConditionalSquareMass data
              hnormal B F common shared) := by
  classical
  have : Nonempty V := ⟨0⟩
  rw [MainTheorem.Eq30.finalFourthSecondBatchMass_eq_hoisted data hnormal B hB
    F]
  exact MainTheorem.Eq30.avg_sum_mul_le_const_mul_avg_sum
    (fun common shared =>
      MainTheorem.Eq30.termTwoFourthHoistedConditionalSquareMass data hnormal
        B F common shared)
    (fun common shared =>
      MainTheorem.Eq30.termTwoSecondHoistedConditionalSquareMass data hnormal
        B F common shared)
    C hC
    (fun common shared =>
      MainTheorem.Eq30.termTwoSecondHoistedConditionalSquareMass_nonneg data
        hnormal B F common shared)

/-! ## Bounding the `M₂` marginal by the total `M₂` mass

The Term₂ analogue of
`MainTheorem.Eq30.avg_avg_sum_thirdHoistedConditionalSquareMass_le_zoomAvgSq`, for the `M₂`
row. Three ingredients:

* the frequency family `m2RoleLiveFrequency` and its injectivity: the K2 source map is
  injective in `(shared, residual)` at a fixed private-left role, and the translation by
  `σ(Y,B,T,N)` is absorbed by `termTwoK2ShiftResidual`, the shift read as a residual role;
* `avg_secondSquareFinal_batches_eq_avg_static`, which replaces the batch averages by an
  average over the static coordinates; it is easier than its `M₃` analogue because `M₂` does
  not depend on the final `GammaBar` batch or on the `P`-private `Delta` batch;
* `sum_comp_injective_le_sum_univ`, a Bessel bound over an injective family, not a Parseval
  identity.
-/

/-- The `σ(Y,B,T,N)` K2 shift read as a residual role. This is possible because
`MainTheorem.Eq30.dualFrequencyAction_residualShift2_shared_eq_zero` puts the shift on the
three residual K2 targets `Q₀, Q₀'', Q₁` only. -/
noncomputable def MainTheorem.Eq30.termTwoK2ShiftResidual
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (S : Eq29.ClearedFrequency.TermTwoShared V data.source.sharedA2.n1
      data.source.sharedA2.n3 data.source.sharedA2.n5 data.source.a7Rank)
    (L : Eq29.ClearedFrequency.TermTwoLeft V data.source.sharedA2.n2
      data.source.sharedA2.n4 data.source.sharedA2.n6
      data.source.delta1Count) :
    Eq29.PaperFrequency.TermTwoResidual V data.source.a7ComplementCount
      data.source.a7Rank data.source.delta1Count where
  D i := MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
    (eq29ClearedK2_Q0pp i)
  S i := MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
    (eq29ClearedK2_Q0 i)
  X i := MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
    (eq29ClearedK2_Q1 i)

/-- The translated K2 source is `termTwoK2SourceOfRoles` at a translated residual role: the
translation by `σ(Y,B,T,N)` is absorbed into the residual role itself. This is what makes the
`(shared, residual)` family injective. -/
theorem MainTheorem.Eq30.termTwoSourcePaper_k2_eq_role
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (S : Eq29.ClearedFrequency.TermTwoShared V data.source.sharedA2.n1
      data.source.sharedA2.n3 data.source.sharedA2.n5 data.source.a7Rank)
    (L : Eq29.ClearedFrequency.TermTwoLeft V data.source.sharedA2.n2
      data.source.sharedA2.n4 data.source.sharedA2.n6
      data.source.delta1Count)
    (R : Eq29.PaperFrequency.TermTwoResidual V data.source.a7ComplementCount
      data.source.a7Rank data.source.delta1Count) :
    (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal
        (MainTheorem.Eq30.termTwoSourcePaperOfRoles data V S L R)).2.1 =
      Eq29.PaperFrequency.termTwoK2SourceOfRoles S L
        (R + MainTheorem.Eq30.termTwoK2ShiftResidual data hnormal S L) := by
  obtain ⟨hz1, hz3, hz5, hz0⟩ :=
    MainTheorem.Eq30.dualFrequencyAction_residualShift2_shared_eq_zero
      data hnormal
      (Eq29.PaperFrequency.kSourceFourOfProduct
        (MainTheorem.Eq30.termTwoSourcePaperOfRoles data V S L 0)).2.2.2
  rw [MainTheorem.Eq30.termTwoSourcePaper_k2_eq data hnormal S L R]
  funext k
  rcases k with ((((i | i) | i) | (i | i)) | (i | i))
  · have h : MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))) = 0 := hz1 i
    rw [h, add_zero]
    rfl
  · have h : MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) = 0 := hz3 i
    rw [h, add_zero]
    rfl
  · have h : MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
        (Sum.inl (Sum.inl (Sum.inr i))) = 0 := hz5 i
    rw [h, add_zero]
    rfl
  · show R.S i + MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
        (eq29ClearedK2_Q0 i) =
      (R + MainTheorem.Eq30.termTwoK2ShiftResidual data hnormal S L).S i
    rw [Eq29.PaperFrequency.TermTwoResidual.add_S]
    rfl
  · have h : MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
        (Sum.inl (Sum.inr (Sum.inr i))) = 0 := hz0 i
    rw [h, add_zero]
    rfl
  · show R.D i + MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
        (eq29ClearedK2_Q0pp i) =
      (R + MainTheorem.Eq30.termTwoK2ShiftResidual data hnormal S L).D i
    rw [Eq29.PaperFrequency.TermTwoResidual.add_D]
    rfl
  · show R.X i + MainTheorem.Eq30.termTwoK2ResidualShift data hnormal S L
        (eq29ClearedK2_Q1 i) =
      (R + MainTheorem.Eq30.termTwoK2ShiftResidual data hnormal S L).X i
    rw [Eq29.PaperFrequency.TermTwoResidual.add_X]
    rfl

/-- The frequency at which the `M₂` factor is read, as a function of the
`(shared, residual)` role pair, with the private-left roles set to zero
(`sum_termTwoSecondRoleSquareMass_left_indep` says the residual sum does not depend on them).
The Term₂ analogue of `MainTheorem.Eq30.m3RoleLiveFrequency`. -/
noncomputable def MainTheorem.Eq30.m2RoleLiveFrequency
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (residual : Eq29.PaperFrequency.TermTwoResidual V data.HN.carriers.d0Right
      data.HN.carriers.psi7a data.HN.carriers.delta1) :
    data.source.simultaneousLiveIndex → V :=
  dualFrequencyAction (Basis26.SecondRow.k2Map data)
    (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal
      (MainTheorem.Eq30.termTwoPaperOfRoles data V shared
        (MainTheorem.Eq30.termTwoZeroLeft data V) residual)).2.1

/-- `m2RoleLiveFrequency` is injective, so the `(shared, residual)` role pairs index a
subfamily of the frequencies of row `1` (the paper's `M₂`).

It need not be surjective, which is why the `M₂` bound is an inequality (a Bessel bound), as
for `MainTheorem.Eq30.m3RoleLiveFrequency_injective`.

Proof: `Basis26.SecondRow.k2Map` is injective, hence so is its `dualFrequencyAction`; the
`σ(Y,B,T,N)` translation is absorbed into the residual role by
`MainTheorem.Eq30.termTwoSourcePaper_k2_eq_role`; and
`Eq29.PaperFrequency.termTwoK2SourceOfRoles` is injective in `(shared, residual)` at a fixed
`left` because the seven role blocks occupy disjoint K2 source slots. -/
theorem MainTheorem.Eq30.m2RoleLiveFrequency_injective
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    Function.Injective
      (fun p : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma3 data.HN.carriers.phi5
            data.HN.carriers.psi7a ×
          Eq29.PaperFrequency.TermTwoResidual V data.HN.carriers.d0Right
            data.HN.carriers.psi7a data.HN.carriers.delta1 =>
        MainTheorem.Eq30.m2RoleLiveFrequency data hnormal p.1 p.2) := by
  classical
  have hk2 : Function.Injective
      (dualFrequencyAction (Basis26.SecondRow.k2Map data) (V := V)) :=
    dualFrequencyAction_fullRowRank_injective
      (⟨Basis26.SecondRow.k2Map data, Basis26.SecondRow.k2Map_injective data⟩ :
        FullRowRankMap _ data.source.simultaneousLiveIndex)
  intro p q hpq
  have h := hk2 hpq
  rw [MainTheorem.Eq30.termTwoPaperOfRoles_eq_sourcePaper data p.1
      (MainTheorem.Eq30.termTwoZeroLeft data V) p.2,
    MainTheorem.Eq30.termTwoPaperOfRoles_eq_sourcePaper data q.1
      (MainTheorem.Eq30.termTwoZeroLeft data V) q.2,
    MainTheorem.Eq30.termTwoSourcePaper_k2_eq_role data hnormal,
    MainTheorem.Eq30.termTwoSourcePaper_k2_eq_role data hnormal] at h
  have hpair :
      ((MainTheorem.Eq30.termTwoSharedCountEquiv data V).symm p.1,
          (MainTheorem.Eq30.termTwoResidualCountEquiv data V).symm p.2 +
            MainTheorem.Eq30.termTwoK2ShiftResidual data hnormal
              ((MainTheorem.Eq30.termTwoSharedCountEquiv data V).symm p.1)
              ((MainTheorem.Eq30.termTwoLeftCountEquiv data V).symm
                (MainTheorem.Eq30.termTwoZeroLeft data V))) =
        ((MainTheorem.Eq30.termTwoSharedCountEquiv data V).symm q.1,
          (MainTheorem.Eq30.termTwoResidualCountEquiv data V).symm q.2 +
            MainTheorem.Eq30.termTwoK2ShiftResidual data hnormal
              ((MainTheorem.Eq30.termTwoSharedCountEquiv data V).symm q.1)
              ((MainTheorem.Eq30.termTwoLeftCountEquiv data V).symm
                (MainTheorem.Eq30.termTwoZeroLeft data V))) :=
    Eq29.PaperFrequency.termTwoK2SourceOfRoles_injective_shared_residual
      ((MainTheorem.Eq30.termTwoLeftCountEquiv data V).symm
        (MainTheorem.Eq30.termTwoZeroLeft data V)) h
  have hshared :
      (MainTheorem.Eq30.termTwoSharedCountEquiv data V).symm p.1 =
        (MainTheorem.Eq30.termTwoSharedCountEquiv data V).symm q.1 :=
    congrArg Prod.fst hpair
  have hres := congrArg Prod.snd hpair
  refine Prod.ext ?_ ?_
  · exact (MainTheorem.Eq30.termTwoSharedCountEquiv data V).symm.injective hshared
  · refine (MainTheorem.Eq30.termTwoResidualCountEquiv data V).symm.injective ?_
    rw [hshared] at hres
    exact add_right_cancel hres

/-- The `M₂` batch coefficient in the final coordinates does not depend on the
`P`-private `Delta` batch. The analogue after §5.5 Step 3 of
`MainTheorem.Eq30.secondBatchCoeff_pDelta_independent`: the batch equivalence of Step 3 moves
only the `Gamma`/`GammaBar` pair (`Psi` and both `Delta` batches pass through by `Equiv.refl`),
so the earlier statement transfers through
`MainTheorem.Eq30.semanticStaticOfFinalBatches_eq_staticBatches`. -/
theorem MainTheorem.Eq30.finalPaperBatchFourierCoeff_second_pDelta_independent
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaP' deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (frequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F rows outer
        gammaBarValues deltaP deltaQ 1 frequency psiValues =
      MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F rows outer
        gammaBarValues deltaP' deltaQ 1 frequency psiValues := by
  unfold MainTheorem.Eq30.finalPaperBatchFourierCoeff
  change MainTheorem.Eq30.paperSplitRowFourierCoeff data B F rows 1
      (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
        gammaBarValues psiValues deltaP deltaQ) frequency =
    MainTheorem.Eq30.paperSplitRowFourierCoeff data B F rows 1
      (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
        gammaBarValues psiValues deltaP' deltaQ) frequency
  rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_eq_staticBatches,
    MainTheorem.Eq30.semanticStaticOfFinalBatches_eq_staticBatches,
    MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
      data B hB F rows 1,
    MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
      data B hB F rows 1]
  unfold MainTheorem.Eq30.paperRowSourceFiber
  exact MainTheorem.Eq30.secondRowFiber_pDelta_independent
    data hnormal B F rows hrows _ _ psiValues deltaP deltaP' deltaQ
    (MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 1) frequency

/-- At fixed roles, averaging the square of the `M₂` coefficient in the final coordinates
over the outer, `Psi7b` and `Delta_Q` batches, with the final `GammaBar` and `Delta_P` batches
set to zero, equals averaging it over all static coordinates.

This is easier than its `M₃` analogue
`MainTheorem.Eq30.avg_thirdSquareFinal_batches_eq_avg_static`: `M₂` does not depend on the
final `GammaBar` batch or on `Delta_P`, so no `deltaP + deltaQ` translation step is needed. -/
theorem MainTheorem.Eq30.avg_secondSquareFinal_batches_eq_avg_static
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (residual : Eq29.PaperFrequency.TermTwoResidual V data.HN.carriers.d0Right
      data.HN.carriers.psi7a data.HN.carriers.delta1) :
    Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
      MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F outer
        shared (MainTheorem.Eq30.termTwoZeroLeft data V) residual) =
      Probability.avg (fun static :
          HVertex (data.source.simultaneousStaticIndex A) V =>
        MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
            (data.paperRows hnormal) 1 static
            (MainTheorem.Eq30.m2RoleLiveFrequency data hnormal shared residual)
          ^ 2) := by
  classical
  have hV : Nonempty V := ⟨0⟩
  set G : HVertex (data.source.simultaneousStaticIndex A) V → ℝ :=
    fun static =>
      MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
          (data.paperRows hnormal) 1 static
          (MainTheorem.Eq30.m2RoleLiveFrequency data hnormal shared residual) ^ 2
    with hG
  have hpoint : ∀ (outer : MainTheorem.Eq30.FinalStaticOuter data V)
      (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
      (psi : MainTheorem.Eq30.FinalStaticPsi data V)
      (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V),
      G (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer gammaBar
          psi deltaP deltaQ) =
        G (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer 0 psi 0
          deltaQ) := by
    intro outer gammaBar psi deltaP deltaQ
    rw [hG]
    refine congrArg (fun x : ℝ => x ^ 2) ?_
    calc
      MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F
            (data.paperRows hnormal) outer gammaBar deltaP deltaQ 1
            (MainTheorem.Eq30.m2RoleLiveFrequency data hnormal shared residual)
            psi =
          MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F
            (data.paperRows hnormal) outer 0 deltaP deltaQ 1
            (MainTheorem.Eq30.m2RoleLiveFrequency data hnormal shared residual)
            psi :=
        MainTheorem.Eq30.finalPaperBatchFourierCoeff_second_gammaBar_independent
          data hnormal B hB F (data.paperRows hnormal) (fun _ => rfl) outer
          gammaBar 0 psi deltaP deltaQ _
      _ =
          MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F
            (data.paperRows hnormal) outer 0 0 deltaQ 1
            (MainTheorem.Eq30.m2RoleLiveFrequency data hnormal shared residual)
            psi :=
        MainTheorem.Eq30.finalPaperBatchFourierCoeff_second_pDelta_independent
          data hnormal B hB F (data.paperRows hnormal) (fun _ => rfl) outer 0
          psi deltaP 0 deltaQ _
  have hbatch :
      Probability.avg G =
        Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
          Probability.avg (fun psi : MainTheorem.Eq30.FinalStaticPsi data V =>
            Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
              G (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer 0
                psi 0 deltaQ)))) := by
    rw [MainTheorem.Eq30.avg_semanticStatic_eq_finalBatchAverages data G]
    refine congrArg Probability.avg (funext fun outer => ?_)
    rw [show (fun gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V =>
          Probability.avg (fun psi : MainTheorem.Eq30.FinalStaticPsi data V =>
            Probability.avg (fun deltaP : MainTheorem.Eq30.FinalStaticDelta data V =>
              Probability.avg (fun deltaQ :
                  MainTheorem.Eq30.FinalStaticDelta data V =>
                G (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
                  gammaBar psi deltaP deltaQ))))) =
        (fun _ : MainTheorem.Eq30.FinalStaticGammaBar data V =>
          Probability.avg (fun psi : MainTheorem.Eq30.FinalStaticPsi data V =>
            Probability.avg (fun _ : MainTheorem.Eq30.FinalStaticDelta data V =>
              Probability.avg (fun deltaQ :
                  MainTheorem.Eq30.FinalStaticDelta data V =>
                G (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer 0
                  psi 0 deltaQ)))))
      from funext fun gammaBar => by
        refine congrArg Probability.avg (funext fun psi => ?_)
        refine congrArg Probability.avg (funext fun deltaP => ?_)
        refine congrArg Probability.avg (funext fun deltaQ => ?_)
        exact hpoint outer gammaBar psi deltaP deltaQ]
    rw [Probability.avg_const]
    refine congrArg Probability.avg (funext fun psi => ?_)
    rw [Probability.avg_const]
  have hmass : ∀ outer : MainTheorem.Eq30.FinalStaticOuter data V,
      MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F outer
          shared (MainTheorem.Eq30.termTwoZeroLeft data V) residual =
        Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun psi : MainTheorem.Eq30.FinalStaticPsi data V =>
            G (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer 0 psi
              0 deltaQ))) := fun _ => rfl
  rw [show (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
        MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F outer
          shared (MainTheorem.Eq30.termTwoZeroLeft data V) residual) = _
      from funext hmass]
  rw [hbatch]
  refine congrArg Probability.avg (funext fun outer => ?_)
  exact Probability.avg_avg_comm
    (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
      fun psi : MainTheorem.Eq30.FinalStaticPsi data V =>
        G (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer 0 psi 0
          deltaQ))

/-- Averaging the `M₂` role mass over the key `common`, with the `M₄`-private block set
to zero, equals averaging it over the whole static outer assignment after §5.5 Step 3, because
`M₂` does not read the private block
(`MainTheorem.Eq30.termTwoSecondRoleSquareMass_fourthPrivate_indep`). -/
theorem MainTheorem.Eq30.avg_common_termTwoSecondRoleSquareMass_eq_avg_outer
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (residual : Eq29.PaperFrequency.TermTwoResidual V data.HN.carriers.d0Right
      data.HN.carriers.psi7a data.HN.carriers.delta1) :
    Probability.avg (fun common :
        MainTheorem.Eq30.TermTwoCommonOuterIndex data → V =>
      MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F
        ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm (common, 0))
        shared left residual) =
      Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
        MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F outer
          shared left residual) := by
  classical
  have hV : Nonempty V := ⟨0⟩
  rw [← avg_comp_equiv (MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
    (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
      MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F outer
        shared left residual)]
  rw [Probability.avg_prod_eq_avg_avg
    (fun common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V =>
      fun private4 : MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V =>
        MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F
          ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
            (common, private4)) shared left residual)]
  refine congrArg Probability.avg (funext fun common => ?_)
  symm
  rw [show (fun private4 :
        MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V =>
      MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F
        ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
          (common, private4)) shared left residual) =
      (fun _ : MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V =>
        MainTheorem.Eq30.termTwoSecondRoleSquareMass data hnormal B F
          ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm (common, 0))
          shared left residual)
    from funext fun private4 =>
      MainTheorem.Eq30.termTwoSecondRoleSquareMass_fourthPrivate_indep data
        hnormal B hB F common private4 0 shared left residual]
  exact Probability.avg_const _

/-- The average over keys of the `M₂` conditional mass at one shared frequency, written
as an average over all static coordinates. The Term₂ analogue of
`MainTheorem.Eq30.avg_avg_thirdHoistedConditionalSquareMass_eq_sum_residual`. -/
theorem MainTheorem.Eq30.avg_termTwoSecondHoistedConditionalSquareMass_eq_sum_residual
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a) :
    Probability.avg (fun common :
        MainTheorem.Eq30.TermTwoCommonOuterIndex data → V =>
      MainTheorem.Eq30.termTwoSecondHoistedConditionalSquareMass data hnormal
        B F common shared) =
      ∑ residual : Eq29.PaperFrequency.TermTwoResidual V
          data.HN.carriers.d0Right data.HN.carriers.psi7a
          data.HN.carriers.delta1,
        Probability.avg (fun static :
            HVertex (data.source.simultaneousStaticIndex A) V =>
          MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
              (data.paperRows hnormal) 1 static
              (MainTheorem.Eq30.m2RoleLiveFrequency data hnormal shared
                residual) ^ 2) := by
  classical
  unfold MainTheorem.Eq30.termTwoSecondHoistedConditionalSquareMass
  rw [Probability.avg_sum_comm]
  refine Finset.sum_congr rfl fun residual _ => ?_
  rw [MainTheorem.Eq30.avg_common_termTwoSecondRoleSquareMass_eq_avg_outer data
    hnormal B hB F shared (MainTheorem.Eq30.termTwoZeroLeft data V) residual]
  exact MainTheorem.Eq30.avg_secondSquareFinal_batches_eq_avg_static data
    hnormal B hB F shared residual

/-- The average over keys of the summed `M₂` conditional mass is at most the total `M₂`
mass.

The Term₂ analogue of
`MainTheorem.Eq30.avg_avg_sum_thirdHoistedConditionalSquareMass_le_zoomAvgSq`. The right-hand
side is the total `M₂` mass, which
`sum_termTwoD1M2PaperFixedStaticSharedFrequencyMass_eq_zoomAvgSq` identifies with the square
mass `‖f₌ᵢ‖₂²` of row `1` (`M₂`) at the zoom level.

The `(shared, residual)` roles need not exhaust the frequencies of row `1`, so this is a
Bessel bound over the injective family `MainTheorem.Eq30.m2RoleLiveFrequency`
(`sum_comp_injective_le_sum_univ`): every summand is a square, so the missing frequencies only
increase the right-hand side. -/
theorem MainTheorem.Eq30.avg_sum_termTwoSecondHoisted_le_totalM2Mass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ) :
    Probability.avg (fun common :
        MainTheorem.Eq30.TermTwoCommonOuterIndex data → V =>
      ∑ shared : Eq29.ClearedFrequency.TermTwoShared V
          data.HN.carriers.sigma1 data.HN.carriers.sigma3
          data.HN.carriers.phi5 data.HN.carriers.psi7a,
        MainTheorem.Eq30.termTwoSecondHoistedConditionalSquareMass data hnormal
          B F common shared) ≤
      ∑ shared : Eq29.ClearedFrequency.TermTwoShared V
          data.HN.carriers.sigma1 data.HN.carriers.sigma3
          data.HN.carriers.phi5 data.HN.carriers.psi7a,
        termTwoD1M2PaperFixedStaticSharedFrequencyMass data B F shared := by
  classical
  have hV : Nonempty V := ⟨0⟩
  rw [sum_termTwoD1M2PaperFixedStaticSharedFrequencyMass_eq_zoomAvgSq data B hB
    F]
  rw [Probability.avg_sum_comm]
  rw [show (fun shared : Eq29.ClearedFrequency.TermTwoShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma3
        data.HN.carriers.phi5 data.HN.carriers.psi7a =>
      Probability.avg (fun common :
          MainTheorem.Eq30.TermTwoCommonOuterIndex data → V =>
        MainTheorem.Eq30.termTwoSecondHoistedConditionalSquareMass data hnormal
          B F common shared)) = _
    from funext fun shared =>
      MainTheorem.Eq30.avg_termTwoSecondHoistedConditionalSquareMass_eq_sum_residual
        data hnormal B hB F shared]
  rw [← MainTheorem.Eq30.sum_avg_paperSplitRowFourierCoeff_sq_eq_zoomAvgSq
    data (data.paperRows hnormal) B hB F 1]
  have hprod :
      ∑ p : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma3 data.HN.carriers.phi5
            data.HN.carriers.psi7a ×
          Eq29.PaperFrequency.TermTwoResidual V data.HN.carriers.d0Right
            data.HN.carriers.psi7a data.HN.carriers.delta1,
        Probability.avg (fun static :
            HVertex (data.source.simultaneousStaticIndex A) V =>
          MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
              (data.paperRows hnormal) 1 static
              (MainTheorem.Eq30.m2RoleLiveFrequency data hnormal p.1 p.2) ^
            2) =
        ∑ shared : Eq29.ClearedFrequency.TermTwoShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma3
            data.HN.carriers.phi5 data.HN.carriers.psi7a,
          ∑ residual : Eq29.PaperFrequency.TermTwoResidual V
              data.HN.carriers.d0Right data.HN.carriers.psi7a
              data.HN.carriers.delta1,
            Probability.avg (fun static :
                HVertex (data.source.simultaneousStaticIndex A) V =>
              MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
                  (data.paperRows hnormal) 1 static
                  (MainTheorem.Eq30.m2RoleLiveFrequency data hnormal shared
                    residual) ^
                2) :=
    Fintype.sum_prod_type _
  rw [← hprod]
  exact sum_comp_injective_le_sum_univ
    (fun p : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma3 data.HN.carriers.phi5
          data.HN.carriers.psi7a ×
        Eq29.PaperFrequency.TermTwoResidual V data.HN.carriers.d0Right
          data.HN.carriers.psi7a data.HN.carriers.delta1 =>
      MainTheorem.Eq30.m2RoleLiveFrequency data hnormal p.1 p.2)
    (MainTheorem.Eq30.m2RoleLiveFrequency_injective data hnormal)
    (fun liveFrequency =>
      Probability.avg (fun static :
          HVertex (data.source.simultaneousStaticIndex A) V =>
        MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
          (data.paperRows hnormal) 1 static liveFrequency ^ 2))
    (fun _ => Probability.avg_nonneg fun _ => sq_nonneg _)

/-- The Lemma 7.3 bound for Term₂: if the `M₄` conditional mass is at most `C` at every
key and shared role, Term₂ of equation (30) is at most `C` times the total `M₂` mass. The
proof combines Appendix A.5 (`finalFourthSecondBatchMass_le_const_mul_avg_sum_second`) with the
Bessel bound `avg_sum_termTwoSecondHoisted_le_totalM2Mass`. -/
theorem MainTheorem.Eq30.finalFourthSecondBatchMass_le_const_mul_totalM2Mass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (C : ℝ)
    (hC : ∀ (common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V)
        (shared : Eq29.ClearedFrequency.TermTwoShared V
          data.HN.carriers.sigma1 data.HN.carriers.sigma3
          data.HN.carriers.phi5 data.HN.carriers.psi7a),
      MainTheorem.Eq30.termTwoFourthHoistedConditionalSquareMass data hnormal
        B F common shared ≤ C) :
    MainTheorem.Eq30.finalFourthSecondBatchMass data hnormal B F
        (data.paperRows hnormal) ≤
      C *
        ∑ shared : Eq29.ClearedFrequency.TermTwoShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma3
            data.HN.carriers.phi5 data.HN.carriers.psi7a,
          termTwoD1M2PaperFixedStaticSharedFrequencyMass data B F shared := by
  classical
  have : Nonempty V := ⟨0⟩
  have hC0 : 0 ≤ C :=
    le_trans
      (MainTheorem.Eq30.termTwoFourthHoistedConditionalSquareMass_nonneg data
        hnormal B F 0 { W := 0, Z := 0, P := 0, Q := 0 })
      (hC 0 { W := 0, Z := 0, P := 0, Q := 0 })
  refine le_trans
    (MainTheorem.Eq30.finalFourthSecondBatchMass_le_const_mul_avg_sum_second
      data hnormal B hB F C hC) ?_
  exact mul_le_mul_of_nonneg_left
    (MainTheorem.Eq30.avg_sum_termTwoSecondHoisted_le_totalM2Mass data hnormal
      B hB F) hC0

end Grassmann.Pseudorandom
