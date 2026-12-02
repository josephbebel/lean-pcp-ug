import Grassmann.Pseudorandom.Lemma72.RoleSupport.PaperRolesNormalFormEquiv
import Grassmann.Pseudorandom.Lemma72.PaperConditionalFactorization
import Grassmann.Pseudorandom.AppendixA.A5
import Grassmann.Pseudorandom.Eq30.Final.M1PrivatePresentation
import Grassmann.Pseudorandom.Basis26.Genuine.LiveReadout
import Grassmann.Pseudorandom.Basis26.Genuine.K1Chart
import Grassmann.Pseudorandom.Lemma72.RoleSupport.ThirdOmegaRoleTransfer
import Grassmann.Pseudorandom.Eq30.Third.VFinalBatches

/-!
# Lemma 7.2: Term₁ as a conditional product over the common key

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), which bounds `Term₁` of equation (30), the pairing of
the factors of `M₁` and `M₃`.  This file defines `paperNativeTermOne`, the paper's
Term₁ as a conditional product keyed by the semantic common key of the equation-(30) source:

```text
paperNativeTermOne =
  avg commonKey, sum shared,
    firstConditionalSquareMass commonKey shared *
      thirdConditionalSquareMass commonKey shared.
```

It differs from `MainTheorem.Eq30.paperTermOne` in this choice of key.  The two factors need not
share a raw prefix point.  The M₁ factor is bounded by Lemma 3.20 through a prefix point that
exists for each key (`firstConditionalSquareMass_eq_somePrefixFirstFactor`), which is all the
one-sided argument of Lemma A.5 needs; the M₃ factor is bounded by Parseval.

The sums run over the *roles*, the frequency blocks `W, Y, Z, B, P, T, Q, N, S, D, X` of
equation (29), grouped into *shared* `(W, Y, D)` (read by both factors), *left* `(Q, N, P, T)`
(read only by `M₁`) and *residual* `(Z, B, S, X)` (read only by `M₃`).  A coordinate is
*private* to a factor when only that factor reads it; `Delta_P` and `Delta_Q` are the `P` and
`Q` copies of the private `Δ_{[2:m]}` batch, and `GammaBar` is the batch of `u_{Γ̄}`
coordinates.

The M₁ square is evaluated at zero M₃-private outer coordinates and the M₃ square at zero
M₁-private outer coordinates.  This is the paper's dependency factorization; it is justified by
the M₁/M₃ dependency laws (for M₃, `avg_thirdPrivate_thirdSquareFinal_indep_firstPrivate`).

## Main results

* `MainTheorem.Eq30.firstConditionalSquareMass`, `MainTheorem.Eq30.thirdConditionalSquareMass`
  and `MainTheorem.Eq30.paperNativeTermOne`: the two conditional masses and their product;
* `MainTheorem.Eq30.avg_thirdPrivate_thirdSquareFinal_indep_firstPrivate`: the averaged M₃
  dependency law;
* `MainTheorem.Eq30.avg_sum_thirdConditionalSquareMass_le_zoomAvgSq`: the M₃ marginal is at
  most the row-three zoom-level square mass (Parseval).

The M₁ half, from `MainTheorem.Eq30.m1PrivateChartPresentation` to
`FourWiseCorrelation.Equation30.paperNativeTermOne_le_pairBound`, is in
`Grassmann.Pseudorandom.Lemma72.PaperNativeFinish`, because it uses the hoisted chart of
`Grassmann.Pseudorandom.Lemma72.Hoisted.FirstFactor`, which imports this file.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The M₁ conditional square mass at a semantic common key.

The M₁ coefficient square averaged over the M₁-private block
(`firstPrivate × Delta_P × final GammaBar`) and summed over the M₁-only `left = (Q,N,P,T)`
roles, with the M₃-private outer coordinates set to zero (the M₁ square does not depend on
them). -/
noncomputable def MainTheorem.Eq30.firstConditionalSquareMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) : ℝ :=
  Probability.avg (fun firstPrivate :
      MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
    Probability.avg (fun deltaP : MainTheorem.Eq30.FinalStaticDelta data V =>
      Probability.avg (fun gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V =>
        ∑ left : Eq29.ClearedFrequency.TermOneLeft V
            data.HN.carriers.psi7a data.HN.carriers.delta1
            data.HN.carriers.phi5 data.HN.carriers.phi6,
          MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
            data hnormal B F shared left
            ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
              ((common, firstPrivate), 0))
            gammaBar deltaP)))

/-- The M₃ conditional square mass at the same semantic common key.

The M₃ coefficient square averaged over the M₃-private block
(`thirdPrivate × Delta_Q × final GammaBar`) and summed over the M₃-only
`residual = (Z,B,S,X)` roles, with the M₁-private outer coordinates set to zero.

The blocks `omega1`/`omega2` occur in both `TermOneFirstPrivateIndex` and
`TermOneThirdPrivateIndex`: these are the two copies (the `P` copy and the `Q` copy) produced by
Cauchy–Schwarz, not one shared block.  Row three of eq. (26) reads the two copies equally
(`Basis26.Source.thirdRow_privateP_eq_privateQ`), as it reads `Delta_P` and `Delta_Q` equally,
so setting the `P` copy to zero changes the M₃ square pointwise.  It does not change the average
over the `Q` copy; that is `avg_thirdPrivate_thirdSquareFinal_indep_firstPrivate`. -/
noncomputable def MainTheorem.Eq30.thirdConditionalSquareMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) : ℝ :=
  Probability.avg (fun thirdPrivate :
      MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
    Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
      Probability.avg (fun gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V =>
        ∑ residual : Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1,
          MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
            data hnormal B F shared residual
            ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
              ((common, 0), thirdPrivate))
            gammaBar deltaQ)))

/-- For a `Basis26.NormalForm`, the `Ω`-cleared M₁-private outer assignment
`Sum.elim (fun i => firstPrivate (Sum.inl i)) 0` agrees with `0` at every index `x` outside the
`v` block.

`MainTheorem.Eq30.TermOneFirstPrivateIndex data` is `(Fin r13 ⊕ Fin v) ⊕ (Fin ω₁ ⊕ Fin ω₂)`.
On the `Ω` half both sides are `0` by construction.  The `r(1)∖r(3)` half is empty because
`Basis26.NormalForm.r13_eq_zero` makes `Fin data.HN.carriers.r13` empty; for general
`NormalForm.Blocks` data with `n2 > 0` the statement fails on that half.

This is the hypothesis of
`MainTheorem.Eq30.thirdSplitRowFourierCoeff_termOneOuter_v_invariant`. -/
theorem MainTheorem.Eq30.termOneFirstPrivate_clearedOmega_eq_zero_off_v
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V]
    (data : Basis26.NormalForm A)
    (firstPrivate : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (x : MainTheorem.Eq30.TermOneFirstPrivateIndex data)
    (hx : ∀ i : Fin data.HN.carriers.v, x ≠ Sum.inl (Sum.inr i)) :
    Sum.elim (fun i => firstPrivate (Sum.inl i)) 0 x =
      (0 : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) x := by
  rcases x with (i | i) | i
  · -- `r(1)∖r(3)`: the index type `Fin data.HN.carriers.r13` is empty.
    have h0 : data.HN.carriers.r13 = 0 := data.r13_eq_zero
    exact absurd i.isLt (by omega)
  · exact absurd rfl (hx i)
  · rfl

/-- The M₃ dependency law in averaged form.

Once the M₃-private block `thirdPrivate` is averaged, the M₃ conditional square mass does not
depend on the M₁-private outer block, which may therefore be set to zero.

The pointwise statement is false.  `TermOneFirstPrivateIndex` is
`(r(1)∖r(3) ⊕ v) ⊕ (Ω₁ ⊕ Ω₂)`, where the two `Ω` blocks are the `P` copy (see
`TermOneFirstPrivateOuterIndex` in `Grassmann.Pseudorandom.Lemma72.OuterSplit`), and the `M₃`
static half of eq. (26) of TR18-006 reads the `P` and `Q` copies of every private
`Δ_[2:m]`/`Ω₁`/`Ω₂` coordinate equally, not as zero
(`Basis26.Source.thirdRow_privateP_eq_privateQ`).  So row three's static frequency does not
vanish on the `P` copy of `Ω`, and `…ThirdCoefficientSquareFinal` at
`((common, firstPrivate), thirdPrivate)` differs in general from its value at
`((common, 0), thirdPrivate)`.  Likewise the M₃ fiber is not independent of `Delta_P`; it depends
on `Delta_P` and `Delta_Q` only through their sum
(`thirdSplitRowFourierCoeff_finalBatches_zeroPsi_deltaSum`).

Proof.  The block `thirdPrivate` contains the `Q` copy of `Ω₁`/`Ω₂`; once it is averaged
uniformly, the `P` copy becomes a translation of the `Q` copy and drops out
(`MainTheorem.Eq30.avg_thirdPrivate_thirdSquareFinal_clear_firstOmega`, built on the
final-coordinate sum law `MainTheorem.Eq30.thirdSplitRowFourierCoeff_finalBatches_privatePQ_sum`).
The remaining `r(1)∖r(3) ⊕ v` block is handled by
`termOneFirstPrivate_clearedOmega_eq_zero_off_v`: the `r(1)∖r(3)` block is empty for a
`Basis26.NormalForm` (`Basis26.NormalForm.r13_eq_zero`), and row three does not read the `v`
block (`MainTheorem.Eq30.thirdSplitRowFourierCoeff_termOneOuter_v_invariant`).

The emptiness of `r(1)∖r(3)` is needed.  For general `NormalForm.Blocks` data with `n2 > 0` the
statement fails: that static block is a kernel block of the first-three intersection
`generatedFactorFirstThreeIntersection A = (Q₀ ⊓ Q₁) ⊓ Q₂ ≤ Q₂`, the kernel atoms of
`NormalForm.ambientBasis` lie in `RS₂`, and the later refinements leave the kernel blocks
untouched, so such an atom has basis-(26) coordinate `1` at its own `rRows` index and M₃ reads
the whole `rRows` block. -/
theorem MainTheorem.Eq30.avg_thirdPrivate_thirdSquareFinal_indep_firstPrivate
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (firstPrivate : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) :
    Probability.avg (fun thirdPrivate :
        MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
      Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
        Probability.avg (fun gammaBar :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.psi7a data.HN.carriers.delta1,
            MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
              data hnormal B F shared residual
              ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                ((common, firstPrivate), thirdPrivate))
              gammaBar deltaQ))) =
      Probability.avg (fun thirdPrivate :
          MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
        Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun gammaBar :
              MainTheorem.Eq30.FinalStaticGammaBar data V =>
            ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.psi7a data.HN.carriers.delta1,
              MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                data hnormal B F shared residual
                ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                  ((common, 0), thirdPrivate))
                gammaBar deltaQ))) := by
  -- The `Ω` part of the M1-private block drops out.
  rw [MainTheorem.Eq30.avg_thirdPrivate_thirdSquareFinal_clear_firstOmega
    data hnormal B hB F shared common firstPrivate]
  -- The remaining `r(1)∖r(3) ⊕ v` part: row three does not read the `v` block
  -- (`thirdSplitRowFourierCoeff_termOneOuter_v_invariant`), and the `r(1)∖r(3)` block is
  -- empty; `termOneFirstPrivate_clearedOmega_eq_zero_off_v` combines the two.
  refine congrArg Probability.avg (funext fun thirdPrivate => ?_)
  refine congrArg Probability.avg (funext fun deltaQ => ?_)
  refine congrArg Probability.avg (funext fun gammaBar => ?_)
  refine Finset.sum_congr rfl fun residual _ => ?_
  unfold MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
  exact congrArg (fun x : ℝ => x ^ 2)
    (MainTheorem.Eq30.thirdSplitRowFourierCoeff_termOneOuter_v_invariant
      data hnormal B hB F common _ _
      (MainTheorem.Eq30.termOneFirstPrivate_clearedOmega_eq_zero_off_v
        data firstPrivate)
      thirdPrivate gammaBar 0 0 deltaQ _)

/-- The M₃ conditional mass equals its average over the M₁-private outer block as well.

Immediate from `avg_thirdPrivate_thirdSquareFinal_indep_firstPrivate`.  With the M₁-private
block averaged, the triple `(common, firstPrivate, thirdPrivate)` ranges over all of
`FinalStaticOuter`, so `termOneStaticOuterEquiv` turns the iterated average into one average over
`outer`, to which Parseval applies. -/
theorem MainTheorem.Eq30.thirdConditionalSquareMass_eq_avg_firstPrivate
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) :
    MainTheorem.Eq30.thirdConditionalSquareMass
        data hnormal B F common shared =
      Probability.avg (fun firstPrivate :
          MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
        Probability.avg (fun thirdPrivate :
            MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
            Probability.avg (fun gammaBar :
                MainTheorem.Eq30.FinalStaticGammaBar data V =>
              ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                  data.HN.carriers.sigma3 data.HN.carriers.sigma4
                  data.HN.carriers.psi7a data.HN.carriers.delta1,
                MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                  data hnormal B F shared residual
                  ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                    ((common, firstPrivate), thirdPrivate))
                  gammaBar deltaQ)))) := by
  classical
  unfold MainTheorem.Eq30.thirdConditionalSquareMass
  rw [show (fun firstPrivate :
        MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
      Probability.avg (fun thirdPrivate :
          MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
        Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun gammaBar :
              MainTheorem.Eq30.FinalStaticGammaBar data V =>
            ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.psi7a data.HN.carriers.delta1,
              MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                data hnormal B F shared residual
                ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                  ((common, firstPrivate), thirdPrivate))
                gammaBar deltaQ)))) =
      (fun _ : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
        Probability.avg (fun thirdPrivate :
            MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
            Probability.avg (fun gammaBar :
                MainTheorem.Eq30.FinalStaticGammaBar data V =>
              ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                  data.HN.carriers.sigma3 data.HN.carriers.sigma4
                  data.HN.carriers.psi7a data.HN.carriers.delta1,
                MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                  data hnormal B F shared residual
                  ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                    ((common, 0), thirdPrivate))
                  gammaBar deltaQ)))) from ?_]
  · rw [Probability.avg_const]
  · funext firstPrivate
    exact
      MainTheorem.Eq30.avg_thirdPrivate_thirdSquareFinal_indep_firstPrivate
        data hnormal B hB F shared common firstPrivate

/-- The average of the M₃ conditional mass over the semantic common key is a single average
over the final static outer block `FinalStaticOuter`.

By `thirdConditionalSquareMass_eq_avg_firstPrivate` the triple
`(common, firstPrivate, thirdPrivate)` ranges over the codomain of `termOneStaticOuterEquiv`, so
the iterated average collapses to one average over `outer` by `avg_prod_eq_avg_avg` and
`avg_comp_equiv`. -/
theorem MainTheorem.Eq30.avg_thirdConditionalSquareMass_eq_avg_outer
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) :
    Probability.avg (fun common :
        MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
      MainTheorem.Eq30.thirdConditionalSquareMass
        data hnormal B F common shared) =
      Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
        Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun gammaBar :
              MainTheorem.Eq30.FinalStaticGammaBar data V =>
            ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.psi7a data.HN.carriers.delta1,
              MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                data hnormal B F shared residual outer gammaBar deltaQ))) := by
  classical
  let G : MainTheorem.Eq30.FinalStaticOuter data V → ℝ := fun outer =>
    Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
      Probability.avg (fun gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V =>
        ∑ residual : Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1,
          MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
            data hnormal B F shared residual outer gammaBar deltaQ))
  have hpin : ∀ common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V,
      MainTheorem.Eq30.thirdConditionalSquareMass
          data hnormal B F common shared =
        Probability.avg (fun firstPrivate :
            MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
          Probability.avg (fun thirdPrivate :
              MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
            G ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
              ((common, firstPrivate), thirdPrivate)))) := by
    intro common
    exact MainTheorem.Eq30.thirdConditionalSquareMass_eq_avg_firstPrivate
      data hnormal B hB F common shared
  calc
    Probability.avg (fun common :
        MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
        MainTheorem.Eq30.thirdConditionalSquareMass
          data hnormal B F common shared) =
        Probability.avg (fun common :
            MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
          Probability.avg (fun firstPrivate :
              MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
            Probability.avg (fun thirdPrivate :
                MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
              G ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                ((common, firstPrivate), thirdPrivate))))) := by
      exact congrArg Probability.avg (funext hpin)
    _ = Probability.avg (fun pair :
            ((MainTheorem.Eq30.TermOneCommonOuterIndex data → V) ×
              (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)) ×
            (MainTheorem.Eq30.TermOneThirdPrivateIndex data → V) =>
          G ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm pair)) := by
      rw [Probability.avg_prod_eq_avg_avg
        (fun p : (MainTheorem.Eq30.TermOneCommonOuterIndex data → V) ×
            (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) =>
          fun third : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
            G ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
              (p, third)))]
      rw [Probability.avg_prod_eq_avg_avg
        (fun common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
          fun first : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
            Probability.avg (fun third :
                MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
              G ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                ((common, first), third))))]
    _ = Probability.avg G :=
      avg_comp_equiv (MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm G

/-- The paper's Term₁: the conditional product over the semantic common key. -/
noncomputable def MainTheorem.Eq30.paperNativeTermOne
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ :=
  Probability.avg (fun common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
    ∑ shared : Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right,
      MainTheorem.Eq30.firstConditionalSquareMass
          data hnormal B F common shared *
        MainTheorem.Eq30.thirdConditionalSquareMass
          data hnormal B F common shared)

/-- The M₁ conditional mass is a sum of averages of squares. -/
theorem MainTheorem.Eq30.firstConditionalSquareMass_nonneg
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) :
    0 ≤ MainTheorem.Eq30.firstConditionalSquareMass
      data hnormal B F common shared := by
  unfold MainTheorem.Eq30.firstConditionalSquareMass
    MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
  exact Probability.avg_nonneg fun _ => Probability.avg_nonneg fun _ =>
    Probability.avg_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The M₃ conditional mass is a sum of averages of squares. -/
theorem MainTheorem.Eq30.thirdConditionalSquareMass_nonneg
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) :
    0 ≤ MainTheorem.Eq30.thirdConditionalSquareMass
      data hnormal B F common shared := by
  unfold MainTheorem.Eq30.thirdConditionalSquareMass
    MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
  exact Probability.avg_nonneg fun _ => Probability.avg_nonneg fun _ =>
    Probability.avg_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The live map of row `0` of `data.paperRows hnormal` (the map sending a coefficient vector of
the rows of `M₁` to its live coordinates) factors as
`Basis26.FirstRow.k1Map data ∘ data.m1GenuineK1SourceMap`.

This is the row-`0` analogue of `Basis26.NormalForm.paperLiveMap_fourth_factorization` and
supplies the hypotheses `hfirst`/`hfirstLive` of `paperSplitRowFourierCoeff_at_injectiveSource`
for the family `data.paperRows hnormal` itself.

Proof: `m1GenuineLiveCoeffMap_eq_K1Map_comp` factors `Basis26.NormalForm.m1GenuineLiveCoeffMap`
through `Basis26.FirstRow.k1Map data`, and `paperLiveMap_paperRow_apply` identifies the live map
of row `0` with it pointwise.  No basis hypothesis is needed; under `hb` the source map is
`Basis26.FirstRow.sourceMap data`
(`paperLiveMap_paperRows_zero_factorization_sourceMap`). -/
theorem MainTheorem.Eq30.paperLiveMap_paperRows_zero_factorization
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    data.paperLiveMap (data.paperRows hnormal 0) =
      (Basis26.FirstRow.k1Map data).comp data.m1GenuineK1SourceMap := by
  rw [Basis26.FirstRow.k1Map,
    ← Basis26.NormalForm.m1GenuineLiveCoeffMap_eq_K1Map_comp data]
  refine LinearMap.ext fun x => funext fun live => ?_
  exact data.paperLiveMap_paperRow_apply hnormal (data.HN.normalForm.C 0) x live

/-- Under the basis hypothesis `hb`, the live map of row `0` of `data.paperRows hnormal`
factors as `Basis26.FirstRow.k1Map data ∘ Basis26.FirstRow.sourceMap data`.

`Basis26.FirstRow.sourceMap data = funLeft (termOneFirstRowK1SourceRow …)` is the reindexing
along the layout `[prefix : s][Qt : t][roles : p+q]` of `termOnePrefixRankLayout_data`, so the
M₁ chart presentation is a statement about that prefix.  The proof rewrites
`paperLiveMap_paperRows_zero_factorization` with
`Basis26.NormalForm.m1GenuineK1SourceMap_eq_sourceMap`. -/
theorem MainTheorem.Eq30.paperLiveMap_paperRows_zero_factorization_sourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis) :
    data.paperLiveMap (data.paperRows hnormal 0) =
      (Basis26.FirstRow.k1Map data).comp (Basis26.FirstRow.sourceMap data) := by
  rw [MainTheorem.Eq30.paperLiveMap_paperRows_zero_factorization data hnormal,
    data.m1GenuineK1SourceMap_eq_sourceMap hb]

/-- A sum over an injective family of frequencies is at most the sum over the
whole frequency space, provided every summand is nonnegative. -/
theorem sum_comp_injective_le_sum_univ {ι κ : Type*} [Fintype ι] [Fintype κ]
    (phi : ι → κ) (hphi : Function.Injective phi) (g : κ → ℝ)
    (hg : ∀ q, 0 ≤ g q) :
    ∑ i : ι, g (phi i) ≤ ∑ q : κ, g q := by
  classical
  have himg :
      ∑ q ∈ (Finset.univ : Finset ι).image phi, g q = ∑ i : ι, g (phi i) :=
    Finset.sum_image (fun x _ y _ h => hphi h)
  rw [← himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun q _ _ => hg q)

/-- The live frequency at which the M₃ factor is read, as a function of the
`(shared, residual)` role pair.  The M₁-only `left = (Q,N,P,T)` roles are
pinned to zero: they belong to the M₁ factor. -/
noncomputable def MainTheorem.Eq30.m3RoleLiveFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1) :
    data.source.simultaneousLiveIndex → V :=
  dualFrequencyAction (Basis26.ThirdRow.k3Map data)
    (Eq29.PaperFrequency.termOneK3SourceOfRoles
      ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
      ({ Q := 0, N := 0, P := 0, T := 0 } :
        Eq29.ClearedFrequency.TermOneLeft V
          data.source.a7Rank data.source.delta1Count
          data.source.sharedA2.n5 data.source.sharedA2.n6)
      ((MainTheorem.Eq30.residualCountEquiv data V).symm residual))

/-- Row three at a final static batch does not read `Psi7b`, and reads the two private
`Delta` batches only through their sum: the coefficient is unchanged when `(psi, deltaP, deltaQ)`
is replaced by `(0, 0, deltaP + deltaQ)`.

This is the final-coordinate form of `Basis26.Source.basis26ThirdRowPsi_eq_zero` (through
`thirdRowSourceStaticFrequency_psi_eq_zero`) and of the matched static `P/Q` read-off (through
`thirdRowSourceStaticFrequency_pDelta_eq_qDelta`).  The batch equivalence
`semanticStaticBatchEquivFinal` changes only the `Gamma`/`GammaBar` pair and is the identity on
`Psi` and both `Delta` batches, so the proof reduces to
`thirdRowSourceFiber_eq_zeroPsi_deltaSum`. -/
theorem MainTheorem.Eq30.thirdSplitRowFourierCoeff_finalBatches_zeroPsi_deltaSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psi : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (liveFrequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
        (data.paperRows hnormal) 2
        (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer gammaBar
          psi deltaP deltaQ) liveFrequency =
      MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
        (data.paperRows hnormal) 2
        (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer gammaBar
          0 0 (deltaP + deltaQ)) liveFrequency := by
  rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_eq_staticBatches,
    MainTheorem.Eq30.semanticStaticOfFinalBatches_eq_staticBatches,
    MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
      data B hB F (data.paperRows hnormal) 2,
    MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
      data B hB F (data.paperRows hnormal) 2]
  exact MainTheorem.Eq30.thirdRowSourceFiber_eq_zeroPsi_deltaSum
    data hnormal B F (data.paperRows hnormal) (fun _ => rfl) _ _ psi
    deltaP deltaQ liveFrequency

/-- The M₃ batch/dependency reduction.

At fixed roles, averaging the final-coordinate M₃ coefficient square over the final static
batches (`outer`, `Delta_Q`, final `GammaBar`, with `Psi7b` and `Delta_P` set to zero) is the
same as averaging it over all semantic static assignments.

The batch map does not reach every static assignment (`Psi7b` and `Delta_P` are set to zero), so
this combines two facts: the final-coordinate batch reindex
`avg_semanticStatic_eq_finalBatchAverages`, and the M₃ dependency law
`thirdSplitRowFourierCoeff_finalBatches_zeroPsi_deltaSum` (the row-three coefficient square does
not read `Psi7b` and reads the two `Delta` batches only through their sum).  Once the inner square
is rewritten at `(0, 0, deltaP + deltaQ)`, the `Psi7b` average is constant and the `Delta_P`
average is removed by translation invariance (`avg_add_left_eq_avg`). -/
theorem MainTheorem.Eq30.avg_thirdSquareFinal_batches_eq_avg_static
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1) :
    Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
      Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
        Probability.avg (fun gammaBar :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
          MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
            data hnormal B F shared residual outer gammaBar deltaQ))) =
      Probability.avg (fun static :
          HVertex (data.source.simultaneousStaticIndex A) V =>
        MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
            (data.paperRows hnormal) 2 static
            (MainTheorem.Eq30.m3RoleLiveFrequency data shared
              residual) ^ 2) := by
  classical
  set G : HVertex (data.source.simultaneousStaticIndex A) V → ℝ :=
    fun static =>
      MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
        (data.paperRows hnormal) 2 static
        (MainTheorem.Eq30.m3RoleLiveFrequency data shared residual) ^ 2
    with hG
  have hinner : ∀ (outer : MainTheorem.Eq30.FinalStaticOuter data V)
      (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V),
      Probability.avg (fun psi : MainTheorem.Eq30.FinalStaticPsi data V =>
        Probability.avg (fun deltaP : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
            G (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
              gammaBar psi deltaP deltaQ)))) =
        Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
          G (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
            gammaBar 0 0 deltaQ)) := by
    intro outer gammaBar
    have hstep1 :
        Probability.avg (fun psi : MainTheorem.Eq30.FinalStaticPsi data V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.FinalStaticDelta data V =>
            Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
              G (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
                gammaBar psi deltaP deltaQ)))) =
          Probability.avg (fun _ : MainTheorem.Eq30.FinalStaticPsi data V =>
            Probability.avg (fun deltaP : MainTheorem.Eq30.FinalStaticDelta data V =>
              Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
                G (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
                  gammaBar 0 0 (deltaP + deltaQ))))) := by
      refine congrArg Probability.avg (funext fun psi => ?_)
      refine congrArg Probability.avg (funext fun deltaP => ?_)
      refine congrArg Probability.avg (funext fun deltaQ => ?_)
      rw [hG]
      exact congrArg (fun x : ℝ => x ^ 2)
        (MainTheorem.Eq30.thirdSplitRowFourierCoeff_finalBatches_zeroPsi_deltaSum
          data hnormal B hB F outer gammaBar psi deltaP deltaQ _)
    have hstep2 :
        Probability.avg (fun deltaP : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
            G (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
              gammaBar 0 0 (deltaP + deltaQ)))) =
          Probability.avg (fun _ : MainTheorem.Eq30.FinalStaticDelta data V =>
            Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
              G (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
                gammaBar 0 0 deltaQ))) := by
      refine congrArg Probability.avg (funext fun deltaP => ?_)
      exact avg_add_left_eq_avg deltaP
        (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
          G (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
            gammaBar 0 0 deltaQ))
    rw [hstep1, Probability.avg_const, hstep2, Probability.avg_const]
  have hbatches :
      Probability.avg G =
        Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
          Probability.avg (fun gammaBar :
              MainTheorem.Eq30.FinalStaticGammaBar data V =>
            Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
              G (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
                gammaBar 0 0 deltaQ)))) := by
    rw [MainTheorem.Eq30.avg_semanticStatic_eq_finalBatchAverages data G]
    refine congrArg Probability.avg (funext fun outer => ?_)
    refine congrArg Probability.avg (funext fun gammaBar => ?_)
    exact hinner outer gammaBar
  rw [hbatches]
  refine congrArg Probability.avg (funext fun outer => ?_)
  exact (Probability.avg_avg_comm
    (fun gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V =>
      fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
        G (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
          gammaBar 0 0 deltaQ))).symm

/-- The `(shared, residual)` role family is a subfamily of row three's live frequency
space: `m3RoleLiveFrequency` is injective.

Injectivity, not surjectivity: these roles need not exhaust the live frequencies (which is
why `termOneD1M3PaperFixedStaticSharedFrequencyMass` has a K3-complement sum), so the M₃
bound is an inequality.

Proof: `Basis26.ThirdRow.k3Map` is full row rank hence injective, `dualFrequencyAction` of an
injective map is injective, and `termOneK3SourceOfRoles` is injective in its `(shared, residual)`
arguments at a fixed `left` because the three role blocks occupy disjoint K3
source slots. -/
theorem MainTheorem.Eq30.m3RoleLiveFrequency_injective
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    Function.Injective
      (fun p : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right ×
          Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1 =>
        MainTheorem.Eq30.m3RoleLiveFrequency data p.1 p.2) := by
  classical
  have hk3 : Function.Injective
      (dualFrequencyAction (Basis26.ThirdRow.k3Map data) (V := V)) :=
    dualFrequencyAction_fullRowRank_injective
      (⟨Basis26.ThirdRow.k3Map data,
        Basis26.ThirdRow.k3Map_injective data hnormal⟩ :
        FullRowRankMap _ data.source.simultaneousLiveIndex)
  intro p q hpq
  have hsource :
      Eq29.PaperFrequency.termOneK3SourceOfRoles
          ((MainTheorem.Eq30.sharedCountEquiv data V).symm p.1)
          ({ Q := 0, N := 0, P := 0, T := 0 } :
            Eq29.ClearedFrequency.TermOneLeft V
              data.source.a7Rank data.source.delta1Count
              data.source.sharedA2.n5 data.source.sharedA2.n6)
          ((MainTheorem.Eq30.residualCountEquiv data V).symm p.2) =
        Eq29.PaperFrequency.termOneK3SourceOfRoles
          ((MainTheorem.Eq30.sharedCountEquiv data V).symm q.1)
          ({ Q := 0, N := 0, P := 0, T := 0 } :
            Eq29.ClearedFrequency.TermOneLeft V
              data.source.a7Rank data.source.delta1Count
              data.source.sharedA2.n5 data.source.sharedA2.n6)
          ((MainTheorem.Eq30.residualCountEquiv data V).symm q.2) :=
    hk3 hpq
  have hpair :
      ((MainTheorem.Eq30.sharedCountEquiv data V).symm p.1,
          (MainTheorem.Eq30.residualCountEquiv data V).symm p.2) =
        ((MainTheorem.Eq30.sharedCountEquiv data V).symm q.1,
          (MainTheorem.Eq30.residualCountEquiv data V).symm q.2) :=
    Eq29.PaperFrequency.termOneK3SourceOfRoles_injective_shared_residual
      ({ Q := 0, N := 0, P := 0, T := 0 } :
        Eq29.ClearedFrequency.TermOneLeft V
          data.source.a7Rank data.source.delta1Count
          data.source.sharedA2.n5 data.source.sharedA2.n6)
      hsource
  refine Prod.ext ?_ ?_
  · exact (MainTheorem.Eq30.sharedCountEquiv data V).symm.injective
      (congrArg Prod.fst hpair)
  · exact (MainTheorem.Eq30.residualCountEquiv data V).symm.injective
      (congrArg Prod.snd hpair)

/-- The M₃ marginal at one shared frequency, with the common key eliminated and the static
average taken over all semantic static assignments. -/
theorem MainTheorem.Eq30.avg_thirdConditionalSquareMass_eq_sum_residual
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) :
    Probability.avg (fun common :
        MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
      MainTheorem.Eq30.thirdConditionalSquareMass
        data hnormal B F common shared) =
      ∑ residual : Eq29.PaperFrequency.TermOneResidual V
          data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.psi7a data.HN.carriers.delta1,
        Probability.avg (fun static :
            HVertex (data.source.simultaneousStaticIndex A) V =>
          MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
              (data.paperRows hnormal) 2 static
              (MainTheorem.Eq30.m3RoleLiveFrequency data shared
                residual) ^ 2) := by
  classical
  rw [MainTheorem.Eq30.avg_thirdConditionalSquareMass_eq_avg_outer
    data hnormal B hB F shared]
  have h1 :
      Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
        Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun gammaBar :
              MainTheorem.Eq30.FinalStaticGammaBar data V =>
            ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.psi7a data.HN.carriers.delta1,
              MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                data hnormal B F shared residual outer gammaBar deltaQ))) =
        ∑ residual : Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1,
          Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
            Probability.avg (fun deltaQ :
                MainTheorem.Eq30.FinalStaticDelta data V =>
              Probability.avg (fun gammaBar :
                  MainTheorem.Eq30.FinalStaticGammaBar data V =>
                MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                  data hnormal B F shared residual outer gammaBar
                  deltaQ))) := by
    rw [show (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
            Probability.avg (fun gammaBar :
                MainTheorem.Eq30.FinalStaticGammaBar data V =>
              ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                  data.HN.carriers.sigma3 data.HN.carriers.sigma4
                  data.HN.carriers.psi7a data.HN.carriers.delta1,
                MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                  data hnormal B F shared residual outer gammaBar deltaQ))) =
        (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.psi7a data.HN.carriers.delta1,
            Probability.avg (fun deltaQ :
                MainTheorem.Eq30.FinalStaticDelta data V =>
              Probability.avg (fun gammaBar :
                  MainTheorem.Eq30.FinalStaticGammaBar data V =>
                MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                  data hnormal B F shared residual outer gammaBar deltaQ)))
        from ?_]
    · exact Probability.avg_sum_comm _
    · funext outer
      rw [← Probability.avg_sum_comm]
      exact congrArg Probability.avg (funext fun deltaQ => Probability.avg_sum_comm _)
  rw [h1]
  exact Finset.sum_congr rfl fun residual _ =>
    MainTheorem.Eq30.avg_thirdSquareFinal_batches_eq_avg_static
      data hnormal B hB F shared residual

/-- The average over the semantic common key of the M₃ conditional mass, summed over shared
frequencies, is at most the row-three zoom-level square mass
`avg z, (theorem213ZoomLevelTable F idx z)²`.

The `(shared, residual)` roles need not exhaust row three's live frequency space (which is why
`termOneD1M3PaperFixedStaticSharedFrequencyMass` has a K3-complement sum), so the statement is
an inequality; `FourCorrelation.termOneBound` takes its hypothesis `hpsiAvg` in `≤` form.  The
proof combines Fubini in final coordinates with the M₃ Parseval identity
`termOneCreprFin_fixedStaticParseval_eq_zoomAvgSq`, bounding the role-indexed subfamily by the
full frequency sum (every summand is a square). -/
theorem MainTheorem.Eq30.avg_sum_thirdConditionalSquareMass_le_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) :
    Probability.avg (fun common :
        MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
      ∑ shared : Eq29.ClearedFrequency.TermOneShared V
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.d0Right,
        MainTheorem.Eq30.thirdConditionalSquareMass
          data hnormal B F common shared) ≤
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  classical
  rw [Probability.avg_sum_comm]
  have hrow : ∀ shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right,
      Probability.avg (fun common :
          MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
        MainTheorem.Eq30.thirdConditionalSquareMass
          data hnormal B F common shared) =
        ∑ residual : Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1,
          Probability.avg (fun static :
              HVertex (data.source.simultaneousStaticIndex A) V =>
            MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
                (data.paperRows hnormal) 2 static
              (MainTheorem.Eq30.m3RoleLiveFrequency data shared
                  residual) ^ 2) := fun shared =>
    MainTheorem.Eq30.avg_thirdConditionalSquareMass_eq_sum_residual
      data hnormal B hB F shared
  rw [show (fun shared : Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right =>
      Probability.avg (fun common :
          MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
        MainTheorem.Eq30.thirdConditionalSquareMass
          data hnormal B F common shared)) = _ from funext hrow]
  rw [← MainTheorem.Eq30.sum_avg_paperSplitRowFourierCoeff_sq_eq_zoomAvgSq
    data (data.paperRows hnormal) B hB F 2]
  have hprod :
      ∑ p : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right ×
          Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1,
        Probability.avg (fun static :
            HVertex (data.source.simultaneousStaticIndex A) V =>
          MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
              (data.paperRows hnormal) 2 static
              (MainTheorem.Eq30.m3RoleLiveFrequency data p.1 p.2) ^
            2) =
        ∑ shared : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right,
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.psi7a data.HN.carriers.delta1,
            Probability.avg (fun static :
                HVertex (data.source.simultaneousStaticIndex A) V =>
              MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
                  (data.paperRows hnormal) 2 static
                  (MainTheorem.Eq30.m3RoleLiveFrequency data shared
                    residual) ^
                2) :=
    Fintype.sum_prod_type _
  rw [← hprod]
  exact sum_comp_injective_le_sum_univ
    (fun p : Eq29.ClearedFrequency.TermOneShared V
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.d0Right ×
        Eq29.PaperFrequency.TermOneResidual V
          data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.psi7a data.HN.carriers.delta1 =>
      MainTheorem.Eq30.m3RoleLiveFrequency data p.1 p.2)
    (MainTheorem.Eq30.m3RoleLiveFrequency_injective data hnormal)
    (fun liveFrequency =>
      Probability.avg (fun static :
          HVertex (data.source.simultaneousStaticIndex A) V =>
        MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
          (data.paperRows hnormal) 2 static liveFrequency ^ 2))
    (fun _ => Probability.avg_nonneg fun _ => sq_nonneg _)



end Grassmann.Pseudorandom
