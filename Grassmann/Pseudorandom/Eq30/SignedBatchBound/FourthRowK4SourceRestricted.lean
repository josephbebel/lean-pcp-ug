import Grassmann.Pseudorandom.Eq30.SignedBatchBound.FirstAbsoluteValuePostDelta

/-!
# The fourth row factor restricted to its K4 source

For equations (29) and (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006). The fourth row factor restricted to its paper `K4`
source (the §7 input `K₄` of `M₄`), and the collapse of the retained fourth-static frequency:
summing the complete `K4 ⊕ Static` fourth coefficient over the static block gives the `K4`
coefficient, and the static frequency does not translate the `K1`--`K3` sources.  Together these
identify the signed amplitude with the paper's equation-(29) coefficient product.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The fourth row factor restricted to its paper `K4` source is the
complete `K4 ⊕ Static` restricted factor evaluated at zero static source.
This is the source-side half of the retained-static collapse; it uses only
that `fourthK4SourceMap` is the left-summand projection of
`fourthCoefficientSourceMap`, never a support claim about the static
generators. -/
theorem MainTheorem.Eq30.restrictedPaperRowFactor_fourthK4_eq_sumElim_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (F : HVertex (Fin l) V → ℝ)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (u : HVertex (Basis26.FourthRow.K4Index data.source.sharedA2
      data.source.finePartition) V) :
    MainTheorem.Eq30.restrictedPaperRowFactor data F C
        (data.fourthK4SourceMap hnormal) static u =
      MainTheorem.Eq30.restrictedPaperRowFactor data F C
        (data.fourthCoefficientSourceMap hnormal) static
        (Sum.elim u (fun _ => (0 : V))) := by
  classical
  have haction :
      tupleLinearMapAction (data.fourthCoefficientSourceMap hnormal)
          (tupleLinearMapAction
            (LinearMap.funLeft F2 F2
              (fun j : Basis26.FourthRow.K4Index data.source.sharedA2
                  data.source.finePartition =>
                (Sum.inl j : Basis26.FourthRow.CoefficientSplitIndex
                  data.source.sharedA2 data.source.finePartition))) u) =
        tupleLinearMapAction
          ((LinearMap.funLeft F2 F2
              (fun j : Basis26.FourthRow.K4Index data.source.sharedA2
                  data.source.finePartition =>
                (Sum.inl j : Basis26.FourthRow.CoefficientSplitIndex
                  data.source.sharedA2 data.source.finePartition))).comp
            (data.fourthCoefficientSourceMap hnormal)) u :=
    tupleLinearMapAction_comp _ _ u
  rw [tupleLinearMapAction_funLeft_inl u] at haction
  have hmap :
      tupleLinearMapAction (data.fourthK4SourceMap hnormal) u =
        tupleLinearMapAction (data.fourthCoefficientSourceMap hnormal)
          (Sum.elim u (fun _ => (0 : V))) := by
    rw [Basis26.NormalForm.fourthK4SourceMap]
    exact haction.symm
  unfold MainTheorem.Eq30.restrictedPaperRowFactor
  rw [hmap]

/-- Character-orthogonality collapse of the retained fourth static frequency: summing the
complete `K4 ⊕ Static` fourth partial coefficient over the whole retained static block gives
exactly the paper's `K4` partial Fourier coefficient.

This is the fourth-factor half of the equation-(29) reindex in
`MainTheorem.Eq30.abs_signedBatchDiagonal_le_paperRoleAbsoluteSum`.  It is a
pure Fourier identity: it makes no use of the live action of the static
fourth-source generators.  (That action vanishes,
`Basis26.Source.fourthSourceLiveMap_static_eq_zero`, which is what the other
half of the reindex uses.) -/
theorem MainTheorem.Eq30.sum_fourthStatic_fourierCoeff_restrictedPaperRowFactor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (k : Basis26.FourthRow.K4Index data.source.sharedA2
      data.source.finePartition → V) :
    (∑ fs : Basis26.FourthRow.StaticIndex data.source.sharedA2
        data.source.finePartition → V,
      fourierCoeff B
        (MainTheorem.Eq30.restrictedPaperRowFactor data F C
          (data.fourthCoefficientSourceMap hnormal) static)
        (Sum.elim k fs)) =
      fourierCoeff B
        (MainTheorem.Eq30.restrictedPaperRowFactor data F C
          (data.fourthK4SourceMap hnormal) static) k := by
  classical
  rw [sum_fourierCoeff_sumElim_right B hB
    (MainTheorem.Eq30.restrictedPaperRowFactor data F C
      (data.fourthCoefficientSourceMap hnormal) static) k]
  refine congrArg (fun H => fourierCoeff B H k) ?_
  funext u
  exact (MainTheorem.Eq30.restrictedPaperRowFactor_fourthK4_eq_sumElim_zero
    data hnormal F C static u).symm

/-! ### The retained fourth-static frequency does not translate `K1`--`K3`

`Basis26.Source.fourthResidualAfterThirdShear_static_eq_zero` says the fourth-row residual
annihilates the `Static` summand of the fourth coefficient source: TR18-006
puts `A₉`--`A₁₃` and `z_{Ψ7b}` in `J₄` and writes equation (29)'s `λ̂₄(V₄)`
with the eight `K₄` blocks only.  The three lemmas below propagate that
through `dualFrequencyAction` and the equation-(29) residual translation.

On the `Static` summand the residual is the live map, and the live map is
itself zero there. -/

/-- The complete fourth residual kills every static basis frequency, in the `K1` shift form used
by `dualFrequencyAction`. -/
theorem MainTheorem.Eq30.firstResidualSourceShift_single_static_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (s : Basis26.FourthRow.StaticIndex data.source.sharedA2
      data.source.finePartition) :
    MainTheorem.Eq30.firstResidualSourceShift data hnormal
      (Pi.single (Sum.inr s) 1) = 0 := by
  unfold MainTheorem.Eq30.firstResidualSourceShift
  simp only [LinearMap.comp_apply,
    data.source.fourthResidualAfterThirdShear_single_static_eq_zero
      A hnormal data.hUsup s,
    map_zero]

/-- The retained fourth-static frequency leaves the equation-(29) `K1` source unchanged; only the
fourth source records it. -/
theorem MainTheorem.Eq30.translatedSource_first_static_irrel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    (MainTheorem.Eq30.translatedSource data hnormal fourthStatic
        paper).1.1 =
      (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal
        paper).1 := by
  classical
  rw [MainTheorem.Eq30.translatedSource_first]
  unfold MainTheorem.Eq30.paperRoleTranslatedSource
  rw [Eq29.residualTranslation_apply]
  refine congrArg
    (fun z =>
      (Eq29.PaperFrequency.kSourceFourOfProduct paper).1 + z) ?_
  funext coordinate
  unfold MainTheorem.Eq30.firstResidualFrequencyShift dualFrequencyAction
  rw [Fintype.sum_sum_type]
  have hstatic (s : Basis26.FourthRow.StaticIndex data.source.sharedA2
      data.source.finePartition) :
      (MainTheorem.Eq30.firstResidualSourceShift data hnormal)
        (Pi.single (Sum.inr s) 1) coordinate = 0 :=
    congrFun
      (MainTheorem.Eq30.firstResidualSourceShift_single_static_eq_zero
        data hnormal s) coordinate
  conv_lhs =>
    rhs
    rw [Finset.sum_eq_zero (fun a _ => by
      rw [hstatic a]
      exact zero_smul _ _)]
  rw [add_zero]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hsingle :
      (Sum.elimZeroRight :
          (Basis26.FourthRow.K4Index data.source.sharedA2
              data.source.finePartition → F2) →ₗ[F2]
            (Basis26.FourthRow.CoefficientSplitIndex data.source.sharedA2
              data.source.finePartition → F2))
          (Pi.single k 1) =
        Pi.single (Sum.inl k) (1 : F2) := by
    funext c
    rcases c with j | s
    · by_cases h : j = k
      · subst h
        simp
      · simp [Pi.single, h]
    · simp [Pi.single]
  have hcoeff :
      (MainTheorem.Eq30.firstResidualSourceShift data hnormal)
          (Pi.single (Sum.inl k) 1) coordinate =
        (Eq29.residualShift1 data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.sharedA2.n3 data.source.sharedA2.n4
            data.source.sharedA2.n5 data.source.sharedA2.n6
            data.source.a7Rank data.source.a7ComplementCount
            data.source.delta1Count
            (MainTheorem.Eq30.fourthK4ResidualAfterThirdShear data hnormal))
          (Pi.single k 1) coordinate := by
    rw [← hsingle]
    rfl
  rw [hcoeff]
  rfl

/-- The complete fourth residual kills every static basis frequency, in the `K2` shift form used
by `dualFrequencyAction`. -/
theorem MainTheorem.Eq30.secondResidualSourceShift_single_static_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (s : Basis26.FourthRow.StaticIndex data.source.sharedA2
      data.source.finePartition) :
    MainTheorem.Eq30.secondResidualSourceShift data hnormal
      (Pi.single (Sum.inr s) 1) = 0 := by
  unfold MainTheorem.Eq30.secondResidualSourceShift
  simp only [LinearMap.comp_apply,
    data.source.fourthResidualAfterThirdShear_single_static_eq_zero
      A hnormal data.hUsup s,
    map_zero]

/-- The retained fourth-static frequency leaves the equation-(29) `K2` source unchanged; only the
fourth source records it. -/
theorem MainTheorem.Eq30.translatedSource_second_static_irrel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    (MainTheorem.Eq30.translatedSource data hnormal fourthStatic
        paper).1.2.1 =
      (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal
        paper).2.1 := by
  classical
  rw [MainTheorem.Eq30.translatedSource_second]
  unfold MainTheorem.Eq30.paperRoleTranslatedSource
  rw [Eq29.residualTranslation_apply]
  refine congrArg
    (fun z =>
      (Eq29.PaperFrequency.kSourceFourOfProduct paper).2.1 + z) ?_
  funext coordinate
  unfold MainTheorem.Eq30.secondResidualFrequencyShift dualFrequencyAction
  rw [Fintype.sum_sum_type]
  have hstatic (s : Basis26.FourthRow.StaticIndex data.source.sharedA2
      data.source.finePartition) :
      (MainTheorem.Eq30.secondResidualSourceShift data hnormal)
        (Pi.single (Sum.inr s) 1) coordinate = 0 :=
    congrFun
      (MainTheorem.Eq30.secondResidualSourceShift_single_static_eq_zero
        data hnormal s) coordinate
  conv_lhs =>
    rhs
    rw [Finset.sum_eq_zero (fun a _ => by
      rw [hstatic a]
      exact zero_smul _ _)]
  rw [add_zero]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hsingle :
      (Sum.elimZeroRight :
          (Basis26.FourthRow.K4Index data.source.sharedA2
              data.source.finePartition → F2) →ₗ[F2]
            (Basis26.FourthRow.CoefficientSplitIndex data.source.sharedA2
              data.source.finePartition → F2))
          (Pi.single k 1) =
        Pi.single (Sum.inl k) (1 : F2) := by
    funext c
    rcases c with j | s
    · by_cases h : j = k
      · subst h
        simp
      · simp [Pi.single, h]
    · simp [Pi.single]
  have hcoeff :
      (MainTheorem.Eq30.secondResidualSourceShift data hnormal)
          (Pi.single (Sum.inl k) 1) coordinate =
        (Eq29.residualShift2 data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.sharedA2.n3 data.source.sharedA2.n4
            data.source.sharedA2.n5 data.source.sharedA2.n6
            data.source.a7Rank data.source.a7ComplementCount
            data.source.delta1Count
            (MainTheorem.Eq30.fourthK4ResidualAfterThirdShear data hnormal))
          (Pi.single k 1) coordinate := by
    rw [← hsingle]
    rfl
  rw [hcoeff]
  rfl

/-- The complete fourth residual kills every static basis frequency, in the `K3` shift form used
by `dualFrequencyAction`. -/
theorem MainTheorem.Eq30.thirdResidualSourceShift_single_static_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (s : Basis26.FourthRow.StaticIndex data.source.sharedA2
      data.source.finePartition) :
    MainTheorem.Eq30.thirdResidualSourceShift data hnormal
      (Pi.single (Sum.inr s) 1) = 0 := by
  unfold MainTheorem.Eq30.thirdResidualSourceShift
  simp only [LinearMap.comp_apply,
    data.source.fourthResidualAfterThirdShear_single_static_eq_zero
      A hnormal data.hUsup s,
    map_zero]

/-- The retained fourth-static frequency leaves the equation-(29) `K3` source unchanged; only the
fourth source records it. -/
theorem MainTheorem.Eq30.translatedSource_third_static_irrel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    (MainTheorem.Eq30.translatedSource data hnormal fourthStatic
        paper).1.2.2.1 =
      (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal
        paper).2.2.1 := by
  classical
  rw [MainTheorem.Eq30.translatedSource_third]
  unfold MainTheorem.Eq30.paperRoleTranslatedSource
  rw [Eq29.residualTranslation_apply]
  refine congrArg
    (fun z =>
      (Eq29.PaperFrequency.kSourceFourOfProduct paper).2.2.1 + z) ?_
  funext coordinate
  unfold MainTheorem.Eq30.thirdResidualFrequencyShift dualFrequencyAction
  rw [Fintype.sum_sum_type]
  have hstatic (s : Basis26.FourthRow.StaticIndex data.source.sharedA2
      data.source.finePartition) :
      (MainTheorem.Eq30.thirdResidualSourceShift data hnormal)
        (Pi.single (Sum.inr s) 1) coordinate = 0 :=
    congrFun
      (MainTheorem.Eq30.thirdResidualSourceShift_single_static_eq_zero
        data hnormal s) coordinate
  conv_lhs =>
    rhs
    rw [Finset.sum_eq_zero (fun a _ => by
      rw [hstatic a]
      exact zero_smul _ _)]
  rw [add_zero]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hsingle :
      (Sum.elimZeroRight :
          (Basis26.FourthRow.K4Index data.source.sharedA2
              data.source.finePartition → F2) →ₗ[F2]
            (Basis26.FourthRow.CoefficientSplitIndex data.source.sharedA2
              data.source.finePartition → F2))
          (Pi.single k 1) =
        Pi.single (Sum.inl k) (1 : F2) := by
    funext c
    rcases c with j | s
    · by_cases h : j = k
      · subst h
        simp
      · simp [Pi.single, h]
    · simp [Pi.single]
  have hcoeff :
      (MainTheorem.Eq30.thirdResidualSourceShift data hnormal)
          (Pi.single (Sum.inl k) 1) coordinate =
        (Eq29.residualShift3 data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.sharedA2.n3 data.source.sharedA2.n4
            data.source.sharedA2.n5 data.source.sharedA2.n6
            data.source.a7Rank data.source.a7ComplementCount
            data.source.delta1Count
            (MainTheorem.Eq30.fourthK4ResidualAfterThirdShear data hnormal))
          (Pi.single k 1) coordinate := by
    rw [← hsingle]
    rfl
  rw [hcoeff]
  rfl

/-- With the paper's canonical fourth representative already selected, the
role-row family is the given row family. -/
theorem MainTheorem.Eq30.paperRoleRows_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hfourth : rows 3 = data.paperRows hnormal 3) :
    MainTheorem.Eq30.paperRoleRows data hnormal rows = rows := by
  funext s
  unfold MainTheorem.Eq30.paperRoleRows
  by_cases h : s = 3
  · subst h
    rw [ite_eq_left rfl, hfourth]
  · rw [ite_eq_right h]

-- `maxHeartbeats` is raised: at the default, `whnf` times out on this
-- theorem's statement.
set_option maxHeartbeats 1000000 in
/-- The retained fourth-static sum is exactly the paper's equation-(29) coefficient product.

At a fixed simultaneous-static assignment and a fixed eleven-role frequency,
the signed amplitude, which still carries the retained `∑ fourthStatic`,
equals the paper's four-coefficient product with the `K4` partial
coefficient.  Two facts combine:

* the first three factors do not depend on `fourthStatic`
  (`translatedSource_{first,second,third}_static_irrel`, ultimately
  `Basis26.Source.fourthResidualAfterThirdShear_static_eq_zero`), so the sum
  passes them;
* the remaining `∑ fourthStatic` of the complete fourth coefficient is the
  `K4` coefficient
  (`sum_fourthStatic_fourierCoeff_restrictedPaperRowFactor`).

No absolute value and no Cauchy--Schwarz step is used. -/
theorem MainTheorem.Eq30.signedPaperFrequencyAmplitude_eq_paperRoleCoefficientProductAtStatic
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (hfirst : data.paperLiveMap (rows 0) =
      (Basis26.FirstRow.k1Map data).comp (Basis26.FirstRow.sourceMap data))
    (hsecond : data.paperLiveMap (rows 1) =
      (Basis26.SecondRow.k2Map data).comp
        (Basis26.SecondRow.sourceMap data hnormal))
    (hthird : data.paperLiveMap (rows 2) =
      (Basis26.ThirdRow.k3Map data).comp
        (Basis26.ThirdRow.sourceMap data hnormal))
    (hfourth : rows 3 = data.paperRows hnormal 3)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    MainTheorem.Eq30.signedPaperFrequencyAmplitude
        data hnormal B F rows static paper =
      MainTheorem.Eq30.paperRoleCoefficientProductAtStatic
        data hnormal B F rows static paper := by
  classical
  have hterm (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V) :
      MainTheorem.Eq30.paperCoefficientProduct
          data hnormal B F rows static paper fourthStatic =
        fourierCoeff B
            (MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 3)
              (data.fourthCoefficientSourceMap hnormal) static)
            (Sum.elim
              (Eq29.PaperFrequency.kSourceFourOfProduct paper).2.2.2
              fourthStatic) *
          (MainTheorem.Eq30.paperSplitRowFourierCoeff data B F rows 2 static
              (dualFrequencyAction (Basis26.ThirdRow.k3Map data)
                (MainTheorem.Eq30.paperRoleTranslatedSource
                  data hnormal paper).2.2.1) *
            MainTheorem.Eq30.paperSplitRowFourierCoeff data B F rows 1 static
              (dualFrequencyAction (Basis26.SecondRow.k2Map data)
                (MainTheorem.Eq30.paperRoleTranslatedSource
                  data hnormal paper).2.1) *
            MainTheorem.Eq30.paperSplitRowFourierCoeff data B F rows 0 static
              (dualFrequencyAction (Basis26.FirstRow.k1Map data)
                (MainTheorem.Eq30.paperRoleTranslatedSource
                  data hnormal paper).1)) := by
    unfold MainTheorem.Eq30.paperCoefficientProduct
    rw [MainTheorem.Eq30.restrictedSourceProduct_eq_partialCoefficients
      data hnormal B F rows static hfirst hsecond hthird]
    rw [MainTheorem.Eq30.translatedSource_first_static_irrel
      data hnormal fourthStatic paper]
    rw [MainTheorem.Eq30.translatedSource_second_static_irrel
      data hnormal fourthStatic paper]
    rw [MainTheorem.Eq30.translatedSource_third_static_irrel
      data hnormal fourthStatic paper]
    rw [MainTheorem.Eq30.translatedSource_completeFourthFrequency
      data hnormal fourthStatic paper]
    simp only [Eq29.fullFourthFrequency]
    ring
  unfold MainTheorem.Eq30.signedPaperFrequencyAmplitude
  rw [Finset.sum_congr rfl (fun fourthStatic _ => hterm fourthStatic)]
  rw [← Finset.sum_mul]
  rw [MainTheorem.Eq30.sum_fourthStatic_fourierCoeff_restrictedPaperRowFactor
    data hnormal B hB F (rows 3) static
    (Eq29.PaperFrequency.kSourceFourOfProduct paper).2.2.2]
  unfold MainTheorem.Eq30.paperRoleCoefficientProductAtStatic
  rw [MainTheorem.Eq30.paperRoleRows_eq data hnormal rows hfourth, hfourth]
  have hfourthFrequency :
      (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal paper).2.2.2 =
        (Eq29.PaperFrequency.kSourceFourOfProduct paper).2.2.2 := rfl
  simp only []
  rw [hfourthFrequency]
  ring


end Grassmann.Pseudorandom
