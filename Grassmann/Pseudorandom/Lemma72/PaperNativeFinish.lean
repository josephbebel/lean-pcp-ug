import Grassmann.Pseudorandom.Lemma72.Hoisted.FirstFactor

/-!
# Lemma 7.2: the six-batch M1 chart and the final bound for `paperNativeTermOne`

This file completes the formal proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006), for `paperNativeTermOne`, the
paper's Term1 written as a conditional product over the semantic common key (defined in
`Grassmann.Pseudorandom.Lemma72.PaperNativeTermOne`).

The module `Grassmann.Pseudorandom.Lemma72.Hoisted.FirstFactor` proves, in
`MainTheorem.Eq30.m1HoistedPrivateChartPresentation`, a chart presentation of the M1
conditional mass at the five-batch `[prefix][Qt]` cut, with named witnesses.  This file derives
from it the six-batch statement `MainTheorem.Eq30.m1PrivateChartPresentation` and then the
bound of Lemma 7.2.  The six-batch statement is placed here, rather than in
`Grassmann.Pseudorandom.Lemma72.PaperNativeTermOne`, because the hoisted modules import that
module.

The two cuts differ only in which side of the `[prefix][Qt]` split the `Fin r13` block sits on:

```text
six-batch:  [ s ][ r13 | deltaTail omega1 omega2 v gammaBar ][ p + q ]
hoisted:    [ s + r13 ][ deltaTail omega1 omega2 v gammaBar ][ p + q ]
```

The reduction of one to the other is not geometric.  It uses
`Basis26.NormalForm.r13_eq_zero`: for a `Basis26.NormalForm` the paper's count `|r(1)∖r(3)|`
vanishes (field `hn2`), so the `r13` block is empty and the two cuts coincide.  For general
`NormalForm.Blocks` data with a nonempty `r13` block the six-batch statement does not follow
from the hoisted one, since the hoisted prefix then contains the `ρ` rows.  The lemmas below
with hypothesis `hr : data.HN.carriers.r13 = 0` are of this kind.

## Main results

* `termOneHoistedPrefixLength_eq`, `termOneHoistedQtLength_eq`: the two cuts have the same
  block lengths when `r13 = 0`;
* `MainTheorem.Eq30.termOneFirstPrivateRestEquiv`: when `r13 = 0`, the hoisted private-rest
  index is identified with the full M1-private index;
* `prefixFourierCoefficientFunction_lemma320PrefixFunction_cast`: the Lemma-3.20 prefix chart
  is compatible with reindexing along a pair of length equalities (no `r13` hypothesis);
* `MainTheorem.Eq30.m1PrivateChartPresentation`: the six-batch chart presentation;
* `MainTheorem.Eq30.firstConditionalSquareMass_le_final`: the Lemma-3.20 bound on the M1
  conditional mass at every common key;
* `FourWiseCorrelation.Equation30.paperNativeTermOne_le_pairBound`: Lemma 7.2.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

variable {l : ℕ} {idx : Fin (l + 1)}
  {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-! ## The two `[prefix][Qt]` cuts have the same block lengths

Both statements compare `n + r13` with `n`, so both use `r13 = 0`.
-/

/-- The hoisted prefix, which is by definition the six-batch prefix extended by the `ρ`
rows, has the six-batch prefix length when the `ρ` block is empty (`r13 = 0`). -/
theorem termOneHoistedPrefixLength_eq (data : Basis26.NormalForm A)
    (hr : data.HN.carriers.r13 = 0) :
    termOneHoistedPrefixLength data = termOneD1PrefixLength data := by
  show termOneD1PrefixLength data + data.HN.carriers.r13 =
    termOneD1PrefixLength data
  rw [hr, Nat.add_zero]

/-- When `r13 = 0`, the hoisted five-batch `Qt` block has the six-batch `Qt` length. -/
theorem termOneHoistedQtLength_eq (data : Basis26.NormalForm A)
    (hr : data.HN.carriers.r13 = 0) :
    termOneHoistedQtLength data =
      data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar := by
  show data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
      data.HN.carriers.omega2 + data.HN.carriers.v +
      data.HN.carriers.gammaBar = _
  omega

/-! ## Identifying the private batches when `r13 = 0` -/

/-- When `r13 = 0`, recombining a private-rest assignment with the zero `ρ` assignment is a
bijection onto the full M1-private index type, because the `ρ` block is empty.  Without
`r13 = 0` the `ρ` block is a coordinate of the hoisted key. -/
def MainTheorem.Eq30.termOneFirstPrivateRestEquiv
    (data : Basis26.NormalForm A) (V : Type v) [Zero V]
    (hr : data.HN.carriers.r13 = 0) :
    (MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V) ≃
      (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) where
  toFun rest := MainTheorem.Eq30.termOneFirstPrivateRecombine data V 0 rest
  invFun f := fun j =>
    match j with
    | Sum.inl i => f (Sum.inl (Sum.inr i))
    | Sum.inr o => f (Sum.inr o)
  left_inv := by
    intro rest
    funext j
    rcases j with j | j <;> rfl
  right_inv := by
    intro f
    funext j
    rcases j with (i | i) | i
    · exact absurd i.isLt (by omega)
    · rfl
    · rfl

/-- When `r13 = 0`, the six-batch M1-private batch and the hoisted five-batch M1-private batch
are equivalent: only the empty `ρ` block distinguishes them. -/
def MainTheorem.Eq30.finalM1PrivateBatchHoistedEquiv
    (data : Basis26.NormalForm A) (V : Type v) [Zero V]
    (hr : data.HN.carriers.r13 = 0) :
    MainTheorem.Eq30.FinalM1PrivateBatch data V ≃
      MainTheorem.Eq30.FinalM1HoistedPrivateBatch data V :=
  Equiv.prodCongr
    (Equiv.prodCongr
      (MainTheorem.Eq30.termOneFirstPrivateRestEquiv data V hr).symm
      (Equiv.refl _))
    (Equiv.refl _)

/-- The zero-`ρ` recombination undoes `termOneFirstPrivateRestEquiv`. -/
theorem MainTheorem.Eq30.termOneFirstPrivateRecombine_zero_restEquiv_symm
    (data : Basis26.NormalForm A) (V : Type v) [Zero V]
    (hr : data.HN.carriers.r13 = 0)
    (f : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) :
    MainTheorem.Eq30.termOneFirstPrivateRecombine data V 0
        ((MainTheorem.Eq30.termOneFirstPrivateRestEquiv data V hr).symm f) = f :=
  (MainTheorem.Eq30.termOneFirstPrivateRestEquiv data V hr).apply_symm_apply f

/-! ## Reindexing the Lemma-3.20 prefix chart

This holds for any pair of `[prefix][Qt]` cuts of the same total length; there is no `r13`
hypothesis.
-/

/-- Transporting the Lemma-3.20 fixed-prefix chart along an equality of prefix
lengths and an equality of `Qt` lengths transports the prefix point and the
`Qt` point by the corresponding `Fin`-tuple casts, leaving the role frequency
alone. -/
theorem prefixFourierCoefficientFunction_lemma320PrefixFunction_cast
    {s s' t t' p q m n : ℕ} {V : Type v}
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hs : s = s') (ht : t = t')
    (F : HVertex (Fin n) V → ℝ)
    (hz : (s + (t + (p + q))) + m = n)
    (hz' : (s' + (t' + (p + q))) + m = n)
    (a : HVertex (Fin s) V) (U : Fin (p + q) → V) (y : HVertex (Fin t) V) :
    prefixFourierCoefficientFunction B
        (lemma320PrefixFunction (recastTupleFunction hz F) a) U y =
      prefixFourierCoefficientFunction B
        (lemma320PrefixFunction (recastTupleFunction hz' F)
          (finTupleCast hs a)) U (finTupleCast ht y) := by
  subst hs
  subst ht
  rfl

/-- The M1 chart presentation at a fixed semantic common key, at the six-batch cut.

There exist a prefix point `pref`, a `Qt` translate `transl` and a bijection `E` from the final
M1-private batch onto the `Qt` block such that, for every private assignment `values` and every
M1-only role tuple `left`, the M1 coefficient square at the common key `common` (with zero
M3-private coordinates) equals the square of the Lemma-3.20 prefix coefficient of `F` at
`pref`, read at the role frequency `(shared, left)` and the `Qt` point `transl + E values`.

The witnesses may depend on `common` arbitrarily; Lemma 3.20 bounds the prefix coefficient
uniformly in the prefix, so this suffices.

The proof specializes `MainTheorem.Eq30.m1HoistedPrivateChartPresentation` to `rho := 0` and
re-cuts the layout using `r13 = 0`, as explained in the module docstring. -/
theorem MainTheorem.Eq30.m1PrivateChartPresentation
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V)
    (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) :
    ∃ (pref : HVertex (Fin (termOneD1PrefixLength data)) V)
      (transl : HVertex
        (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.v + data.HN.carriers.gammaBar)) V)
      (E : MainTheorem.Eq30.FinalM1PrivateBatch data V ≃
        HVertex
          (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar)) V),
      ∀ (values : MainTheorem.Eq30.FinalM1PrivateBatch data V)
        (left : Eq29.ClearedFrequency.TermOneLeft V
          data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6),
        MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
            data hnormal B F shared left
            ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
              ((common, values.1.1), 0))
            values.2 values.1.2 =
          (prefixFourierCoefficientFunction B
            (lemma320PrefixFunction
              (recastTupleFunction (termOneD1PrefixZoomLength data) F) pref)
            (Fin.append (termOneSharedTail shared) (termOneLeftTail left))
            (fun i => transl i + E values i)) ^ 2 := by
  classical
  -- `r13 = 0` for every `Basis26.NormalForm`; this empties the only
  -- block that distinguishes the six-batch cut from the hoisted one.
  have hr : data.HN.carriers.r13 = 0 := data.r13_eq_zero
  have hpre : termOneHoistedPrefixLength data = termOneD1PrefixLength data :=
    termOneHoistedPrefixLength_eq data hr
  have hqt : termOneHoistedQtLength data =
      data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar :=
    termOneHoistedQtLength_eq data hr
  obtain ⟨prefH, translH, EH, hEH⟩ :=
    MainTheorem.Eq30.m1HoistedPrivateChartPresentation
      data hnormal hb B F common 0 shared
  refine ⟨finTupleCast hpre prefH, finTupleCast hqt translH,
    (MainTheorem.Eq30.finalM1PrivateBatchHoistedEquiv data V hr).trans
      (EH.trans (finTupleCastEquiv hqt)), ?_⟩
  intro values left
  have hkey :
      MainTheorem.Eq30.termOneFirstPrivateRecombine data V 0
          ((MainTheorem.Eq30.finalM1PrivateBatchHoistedEquiv data V hr
            values).1.1) = values.1.1 :=
    MainTheorem.Eq30.termOneFirstPrivateRecombine_zero_restEquiv_symm
      data V hr values.1.1
  have h2 :=
    hEH (MainTheorem.Eq30.finalM1PrivateBatchHoistedEquiv data V hr values) left
  rw [hkey] at h2
  refine h2.trans (congrArg (fun r : ℝ => r ^ 2) ?_)
  exact prefixFourierCoefficientFunction_lemma320PrefixFunction_cast
    B hpre hqt F (termOneHoistedPrefixZoomLength data)
    (termOneD1PrefixZoomLength data) prefH
    (Fin.append (termOneSharedTail shared) (termOneLeftTail left))
    (fun i => translH i +
      EH (MainTheorem.Eq30.finalM1PrivateBatchHoistedEquiv data V hr values) i)

/-- Under the basis hypothesis `hb`, at each semantic common key and shared frequency, the M1
conditional mass equals the first factor `termOneD1PrefixFirstFactor` at some prefix point
`pref` (depending on the key).

The proof uses `MainTheorem.Eq30.m1PrivateChartPresentation`: the final M1-private assignment
maps bijectively onto the `Qt` block, so the uniform private average becomes the uniform `Qt`
average in the Lemma-3.20 prefix chart, and the `Qt` translate is removed by translation
invariance of the uniform average. -/
theorem MainTheorem.Eq30.firstConditionalSquareMass_eq_somePrefixFirstFactor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V)
    (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) :
    ∃ pref : HVertex (Fin (termOneD1PrefixLength data)) V,
      MainTheorem.Eq30.firstConditionalSquareMass
          data hnormal B F common shared =
        termOneD1PrefixFirstFactor data B F pref shared := by
  classical
  obtain ⟨pref, transl, E, hE⟩ :=
    MainTheorem.Eq30.m1PrivateChartPresentation
      data hnormal hb B F common shared
  refine ⟨pref, ?_⟩
  rw [termOneD1PrefixFirstFactor_eq_avg_prefixTailFiberMass]
  have hA : MainTheorem.Eq30.firstConditionalSquareMass
        data hnormal B F common shared =
      Probability.avg (fun firstPrivate :
          MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
        Probability.avg (fun deltaP : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun gammaBar :
              MainTheorem.Eq30.FinalStaticGammaBar data V =>
            termOneD1PrefixTailFiberMass data B F pref shared
              (fun i => transl i +
                E ((firstPrivate, deltaP), gammaBar) i)))) := by
    unfold MainTheorem.Eq30.firstConditionalSquareMass
      termOneD1PrefixTailFiberMass
    refine congrArg Probability.avg (funext fun firstPrivate => ?_)
    refine congrArg Probability.avg (funext fun deltaP => ?_)
    refine congrArg Probability.avg (funext fun gammaBar => ?_)
    exact Finset.sum_congr rfl fun left _ =>
      hE ((firstPrivate, deltaP), gammaBar) left
  have hB2 :
      Probability.avg (fun firstPrivate :
          MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
        Probability.avg (fun deltaP : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun gammaBar :
              MainTheorem.Eq30.FinalStaticGammaBar data V =>
            termOneD1PrefixTailFiberMass data B F pref shared
              (fun i => transl i +
                E ((firstPrivate, deltaP), gammaBar) i)))) =
        Probability.avg (fun values : MainTheorem.Eq30.FinalM1PrivateBatch data V =>
          termOneD1PrefixTailFiberMass data B F pref shared
            (fun i => transl i + E values i)) := by
    rw [← Probability.avg_prod_eq_avg_avg, ← Probability.avg_prod_eq_avg_avg]
  have hC :
      Probability.avg (fun values : MainTheorem.Eq30.FinalM1PrivateBatch data V =>
          termOneD1PrefixTailFiberMass data B F pref shared
            (fun i => transl i + E values i)) =
        Probability.avg (fun Qt : HVertex
            (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar)) V =>
          termOneD1PrefixTailFiberMass data B F pref shared
            (fun i => transl i + Qt i)) :=
    avg_comp_equiv E
      (fun Qt => termOneD1PrefixTailFiberMass data B F pref shared
        (fun i => transl i + Qt i))
  have hD :
      Probability.avg (fun Qt : HVertex
          (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar)) V =>
        termOneD1PrefixTailFiberMass data B F pref shared
          (fun i => transl i + Qt i)) =
        Probability.avg (termOneD1PrefixTailFiberMass data B F pref shared) :=
    avg_tuple_add_left transl
      (termOneD1PrefixTailFiberMass data B F pref shared)
  rw [hA, hB2, hC, hD]

/-- The M1 conditional mass is at most the Lemma-3.20 bound
`lemma320FinalBound idx.1 (termOneDim … * l) eps` at every semantic common key, for a Boolean,
basis-invariant, `eps`-pseudorandom `F` with `idx.1 < l`, under the basis hypothesis `hb`. -/
theorem MainTheorem.Eq30.firstConditionalSquareMass_le_final
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    {eps : ℝ} (hpr : HPseudorandom F idx.1 eps) (hidxlt : idx.1 < l)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) :
    MainTheorem.Eq30.firstConditionalSquareMass
        data hnormal B F common shared ≤
      lemma320FinalBound idx.1
        (FourWiseGeneral.termOneDim data.HN.carriers.r13
          data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.v data.HN.carriers.gammaBar
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.d0Right data.HN.carriers.psi7a
          data.HN.carriers.delta1 data.HN.carriers.phi5
          data.HN.carriers.phi6 * l) eps := by
  obtain ⟨pref, hpref⟩ :=
    MainTheorem.Eq30.firstConditionalSquareMass_eq_somePrefixFirstFactor
      data hnormal hb B F common shared
  rw [hpref]
  exact termOneD1PrefixFirstFactor_le_final
    data B hB F hBasis h01 hpr hidxlt pref shared

/-- Appendix A.5 applied to `paperNativeTermOne`: the conditional product is at most the
Lemma-3.20 bound times the average of the squared zoom-level table
`theorem213ZoomLevelTable F idx`, which bounds the M3 marginal. -/
theorem MainTheorem.Eq30.paperNativeTermOne_le_bound_mul_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    {eps : ℝ} (heps : 0 ≤ eps) (hpr : HPseudorandom F idx.1 eps)
    (hidxlt : idx.1 < l) :
    MainTheorem.Eq30.paperNativeTermOne data hnormal B F ≤
      lemma320FinalBound idx.1
          (FourWiseGeneral.termOneDim data.HN.carriers.r13
            data.HN.carriers.deltaTail data.HN.carriers.omega1
            data.HN.carriers.omega2 data.HN.carriers.v
            data.HN.carriers.gammaBar data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.d0Right
            data.HN.carriers.psi7a data.HN.carriers.delta1
            data.HN.carriers.phi5 data.HN.carriers.phi6 * l) eps *
        Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2) := by
  classical
  refine le_trans
    (MainTheorem.Eq30.avg_sum_mul_le_const_mul_avg_sum
      (fun common shared =>
        MainTheorem.Eq30.firstConditionalSquareMass
          data hnormal B F common shared)
      (fun common shared =>
        MainTheorem.Eq30.thirdConditionalSquareMass
          data hnormal B F common shared)
      _
      (fun common shared =>
        MainTheorem.Eq30.firstConditionalSquareMass_le_final
          data hnormal hb B hB F hBasis h01 hpr hidxlt common shared)
      (fun common shared =>
        MainTheorem.Eq30.thirdConditionalSquareMass_nonneg
          data hnormal B F common shared))
    ?_
  refine mul_le_mul_of_nonneg_left ?_ ?_
  · exact MainTheorem.Eq30.avg_sum_thirdConditionalSquareMass_le_zoomAvgSq
      data hnormal B hB F
  · exact lemma320FinalBound_nonneg _ _ heps

namespace FourWiseCorrelation.Equation30

/-- Lemma 7.2 of Khot–Minzer–Safra (TR18-006) for `paperNativeTermOne`: under the basis
hypothesis `hb`, for a Boolean, basis-invariant, `eps`-pseudorandom `F` (with `0 ≤ eps`,
`idx.1 < l`), Term1 is at most
`MainTheorem.Boundary.pairTermBound i d l η eps = 2^(7 i³) · η · eps / 2^((d + i) l)`, where
`i = idx.1`, `d = FourWiseGeneral.termOneDim …` and
`η = MainTheorem.Boundary.fourierLevelSqMass B F idx`.

The proof combines Appendix A.5 (`paperNativeTermOne_le_bound_mul_zoomAvgSq`) with
`FourCorrelation.termOneBound`. -/
theorem paperNativeTermOne_le_pairBound
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    {eps : ℝ} (heps : 0 ≤ eps) (hpr : HPseudorandom F idx.1 eps)
    (hidxlt : idx.1 < l) :
    MainTheorem.Eq30.paperNativeTermOne data hnormal B F ≤
      MainTheorem.Boundary.pairTermBound idx.1
        (FourWiseGeneral.termOneDim data.HN.carriers.r13
          data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.v
          data.HN.carriers.gammaBar data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right
          data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6)
        l (MainTheorem.Boundary.fourierLevelSqMass B F idx) eps := by
  classical
  let finalBound :=
    lemma320FinalBound idx.1
      (FourWiseGeneral.termOneDim data.HN.carriers.r13
        data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.v
        data.HN.carriers.gammaBar data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right
        data.HN.carriers.psi7a data.HN.carriers.delta1
        data.HN.carriers.phi5 data.HN.carriers.phi6 * l) eps
  let zoomMass :=
    Probability.avg (fun z : HVertex (Fin idx.1) V =>
      (theorem213ZoomLevelTable F idx z) ^ 2)
  apply FourCorrelation.termOneBound
    (Shared := Unit) (Right := Unit) B hB hBasis idx
    (MainTheorem.Eq30.paperNativeTermOne data hnormal B F)
    (fun _ : Unit => finalBound) (fun _ _ : Unit => zoomMass) heps
  · exact le_rfl
  · intro _
    unfold finalBound
    exact lemma320FinalBound_nonneg _ _ heps
  · intro _ _
    unfold zoomMass
    exact Probability.avg_nonneg fun _ => sq_nonneg _
  · calc
      MainTheorem.Eq30.paperNativeTermOne data hnormal B F ≤
          finalBound * zoomMass :=
        MainTheorem.Eq30.paperNativeTermOne_le_bound_mul_zoomAvgSq
          data hnormal hb B hB F hBasis h01 heps hpr hidxlt
      _ = Probability.avg (fun _ : Unit =>
          finalBound * Probability.avg (fun _ : Unit => zoomMass)) := by
        rw [Probability.avg_const, Probability.avg_const]
  · intro _
    exact le_rfl
  · rw [Probability.avg_const]

end FourWiseCorrelation.Equation30

end Grassmann.Pseudorandom
