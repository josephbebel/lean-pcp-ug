import Grassmann.Pseudorandom.Eq30.SignedBatchBound.PaperRoleCoefficientStaticSum

/-!
# Cancellation of the residual characters

For equation (29) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006). The three residual characters introduced by the equation-(29)
frequency shear cancel the residual part of the fourth-row character
(`MainTheorem.Eq30.cleanKTranslatedCharacters_cancel_fourthResidual`). Consequently, for every
equation-(29) role and fourth-static frequency, the translated four-character kernel averages to
one over the shared clean-`K` assignment
(`MainTheorem.Eq30.avg_cleanKTranslatedPaperCharacters_eq_one`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- Pointwise cancellation of the residual characters: at every clean-`K` assignment `x`, the
product of the characters of `firstFrequency + Δ₁`, `secondFrequency + Δ₂`,
`thirdFrequency + Δ₃` on K1, K2, K3 and of `fourthFrequency` on `fourthMapAfterThirdShear`
equals the product of the characters of the untranslated frequencies on K1, K2, K3 and of
`fourthFrequency` on the clean fourth map `fourthCleanSourceMap`. Here `Δ_s` is the dual action of
the residual source shift `MainTheorem.Eq30.firstResidualSourceShift` (and its second and third
analogues) on `fourthFrequency`. -/
theorem MainTheorem.Eq30.cleanKTranslatedCharacters_cancel_fourthResidual
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (firstFrequency : Eq29.ClearedK1Index
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count → V)
    (secondFrequency : Eq29.ClearedK2Index
      data.source.sharedA2.n1 data.source.sharedA2.n3
      data.source.sharedA2.n5 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count → V)
    (thirdFrequency : Eq29.ClearedK3Index
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count → V)
    (fourthFrequency : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V)
    (x : CleanKVariableIndex
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count → V) :
    hCharacter B
          (firstFrequency +
            dualFrequencyAction
              (MainTheorem.Eq30.firstResidualSourceShift data hnormal)
              fourthFrequency)
          (tupleLinearMapAction
            (eq29ClearedK1Map data.source.sharedA2.n1
              data.source.sharedA2.n2 data.source.sharedA2.n3
              data.source.sharedA2.n4 data.source.sharedA2.n5
              data.source.sharedA2.n6 data.source.a7Rank
              data.source.a7ComplementCount data.source.delta1Count) x) *
        hCharacter B
          (secondFrequency +
            dualFrequencyAction
              (MainTheorem.Eq30.secondResidualSourceShift data hnormal)
              fourthFrequency)
          (tupleLinearMapAction
            (eq29ClearedK2Map data.source.sharedA2.n1
              data.source.sharedA2.n2 data.source.sharedA2.n3
              data.source.sharedA2.n4 data.source.sharedA2.n5
              data.source.sharedA2.n6 data.source.a7Rank
              data.source.a7ComplementCount data.source.delta1Count) x) *
      hCharacter B
        (thirdFrequency +
          dualFrequencyAction
            (MainTheorem.Eq30.thirdResidualSourceShift data hnormal)
            fourthFrequency)
        (tupleLinearMapAction
          (eq29ClearedK3Map data.source.sharedA2.n1
            data.source.sharedA2.n2 data.source.sharedA2.n3
            data.source.sharedA2.n4 data.source.sharedA2.n5
            data.source.sharedA2.n6 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count) x) *
      hCharacter B fourthFrequency
        (tupleLinearMapAction
          (data.source.fourthMapAfterThirdShear
            A hnormal data.hUsup) x) =
      hCharacter B firstFrequency
          (tupleLinearMapAction
            (eq29ClearedK1Map data.source.sharedA2.n1
              data.source.sharedA2.n2 data.source.sharedA2.n3
              data.source.sharedA2.n4 data.source.sharedA2.n5
              data.source.sharedA2.n6 data.source.a7Rank
              data.source.a7ComplementCount data.source.delta1Count) x) *
        hCharacter B secondFrequency
          (tupleLinearMapAction
            (eq29ClearedK2Map data.source.sharedA2.n1
              data.source.sharedA2.n2 data.source.sharedA2.n3
              data.source.sharedA2.n4 data.source.sharedA2.n5
              data.source.sharedA2.n6 data.source.a7Rank
              data.source.a7ComplementCount data.source.delta1Count) x) *
      hCharacter B thirdFrequency
        (tupleLinearMapAction
          (eq29ClearedK3Map data.source.sharedA2.n1
            data.source.sharedA2.n2 data.source.sharedA2.n3
            data.source.sharedA2.n4 data.source.sharedA2.n5
            data.source.sharedA2.n6 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count) x) *
      hCharacter B fourthFrequency
        (tupleLinearMapAction (data.source.fourthCleanSourceMap A) x) := by
  classical
  let firstMap := eq29ClearedK1Map data.source.sharedA2.n1
    data.source.sharedA2.n2 data.source.sharedA2.n3
    data.source.sharedA2.n4 data.source.sharedA2.n5
    data.source.sharedA2.n6 data.source.a7Rank
    data.source.a7ComplementCount data.source.delta1Count
  let secondMap := eq29ClearedK2Map data.source.sharedA2.n1
    data.source.sharedA2.n2 data.source.sharedA2.n3
    data.source.sharedA2.n4 data.source.sharedA2.n5
    data.source.sharedA2.n6 data.source.a7Rank
    data.source.a7ComplementCount data.source.delta1Count
  let thirdMap := eq29ClearedK3Map data.source.sharedA2.n1
    data.source.sharedA2.n2 data.source.sharedA2.n3
    data.source.sharedA2.n4 data.source.sharedA2.n5
    data.source.sharedA2.n6 data.source.a7Rank
    data.source.a7ComplementCount data.source.delta1Count
  let cleanMap := data.source.fourthCleanSourceMap A
  let residualMap :=
    data.source.fourthResidualAfterThirdShear A hnormal data.hUsup
  let fourthMap :=
    data.source.fourthMapAfterThirdShear A hnormal data.hUsup
  let firstAssignment := tupleLinearMapAction firstMap x
  let secondAssignment := tupleLinearMapAction secondMap x
  let thirdAssignment := tupleLinearMapAction thirdMap x
  let cleanAssignment := tupleLinearMapAction cleanMap x
  let residualAssignment := tupleLinearMapAction residualMap x
  let fourthAssignment := tupleLinearMapAction fourthMap x
  let firstShift := dualFrequencyAction
    (MainTheorem.Eq30.firstResidualSourceShift data hnormal) fourthFrequency
  let secondShift := dualFrequencyAction
    (MainTheorem.Eq30.secondResidualSourceShift data hnormal) fourthFrequency
  let thirdShift := dualFrequencyAction
    (MainTheorem.Eq30.thirdResidualSourceShift data hnormal) fourthFrequency
  change
    hCharacter B (firstFrequency + firstShift) firstAssignment *
          hCharacter B (secondFrequency + secondShift) secondAssignment *
        hCharacter B (thirdFrequency + thirdShift) thirdAssignment *
      hCharacter B fourthFrequency fourthAssignment =
    hCharacter B firstFrequency firstAssignment *
          hCharacter B secondFrequency secondAssignment *
        hCharacter B thirdFrequency thirdAssignment *
      hCharacter B fourthFrequency cleanAssignment
  have hfrequencyAdd {I : Type} [Fintype I]
      (first second : I → V) (assignment : I → V) :
      hCharacter B (first + second) assignment =
        hCharacter B first assignment * hCharacter B second assignment := by
    change hCharacter B (fun i => first i + second i) assignment = _
    exact hCharacter_add B first second assignment
  rw [hfrequencyAdd firstFrequency firstShift firstAssignment]
  rw [hfrequencyAdd secondFrequency secondShift secondAssignment]
  rw [hfrequencyAdd thirdFrequency thirdShift thirdAssignment]
  have hfourthMap :
      fourthAssignment =
        fun i => cleanAssignment i + residualAssignment i := by
    unfold fourthAssignment fourthMap cleanAssignment cleanMap
      residualAssignment residualMap
    rw [data.source.fourthMapAfterThirdShear_eq_eq29Map
      A hnormal data.hUsup]
    unfold Basis26.Source.fourthEq29Map tupleLinearMapAction
      frequencyCombination
    funext i
    simp only [LinearMap.add_apply, Pi.add_apply,
      Fintype.linearCombination_apply, add_smul, Finset.sum_add_distrib]
  have hfourthCharacter :
      hCharacter B fourthFrequency fourthAssignment =
        hCharacter B fourthFrequency cleanAssignment *
          hCharacter B fourthFrequency residualAssignment := by
    rw [hfourthMap]
    exact hCharacter_add_right B fourthFrequency
      cleanAssignment residualAssignment
  rw [hfourthCharacter]
  have hresidual :
      hCharacter B firstShift firstAssignment *
            hCharacter B secondShift secondAssignment *
          hCharacter B thirdShift thirdAssignment =
        hCharacter B fourthFrequency residualAssignment := by
    exact
      MainTheorem.Eq30.cleanKResidualCharacters_eq_fourthSigmaCharacter
        data hnormal B fourthFrequency x
  have hsquare :
      hCharacter B fourthFrequency residualAssignment ^ 2 = 1 :=
    hCharacter_sq B fourthFrequency residualAssignment
  calc
    _ =
        (hCharacter B firstFrequency firstAssignment *
              hCharacter B secondFrequency secondAssignment *
            hCharacter B thirdFrequency thirdAssignment *
          hCharacter B fourthFrequency cleanAssignment) *
        ((hCharacter B firstShift firstAssignment *
              hCharacter B secondShift secondAssignment *
            hCharacter B thirdShift thirdAssignment) *
          hCharacter B fourthFrequency residualAssignment) := by
      ring
    _ = _ := by
      rw [hresidual]
      rw [← sq, hsquare, mul_one]

/-- For every equation-(29) role `paper` and fourth-static frequency, the translated
four-character kernel averages to one over the shared clean-`K` assignment. The residual
characters cancel by `MainTheorem.Eq30.cleanKTranslatedCharacters_cancel_fourthResidual`, and the
remaining clean K1–K4 frequencies form the zero-sum paper source tuple. -/
theorem MainTheorem.Eq30.avg_cleanKTranslatedPaperCharacters_eq_one
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V) :
    let source := Eq29.PaperFrequency.kSourceFourOfProduct paper
    let fourthFrequency := Sum.elim source.2.2.2 fourthStatic
    Probability.avg (fun x : CleanKVariableIndex
        data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count → V =>
      hCharacter B
            (source.1 +
              dualFrequencyAction
                (MainTheorem.Eq30.firstResidualSourceShift data hnormal)
                fourthFrequency)
            (tupleLinearMapAction
              (eq29ClearedK1Map data.source.sharedA2.n1
                data.source.sharedA2.n2 data.source.sharedA2.n3
                data.source.sharedA2.n4 data.source.sharedA2.n5
                data.source.sharedA2.n6 data.source.a7Rank
                data.source.a7ComplementCount data.source.delta1Count) x) *
          hCharacter B
            (source.2.1 +
              dualFrequencyAction
                (MainTheorem.Eq30.secondResidualSourceShift data hnormal)
                fourthFrequency)
            (tupleLinearMapAction
              (eq29ClearedK2Map data.source.sharedA2.n1
                data.source.sharedA2.n2 data.source.sharedA2.n3
                data.source.sharedA2.n4 data.source.sharedA2.n5
                data.source.sharedA2.n6 data.source.a7Rank
                data.source.a7ComplementCount data.source.delta1Count) x) *
        hCharacter B
          (source.2.2.1 +
            dualFrequencyAction
              (MainTheorem.Eq30.thirdResidualSourceShift data hnormal)
              fourthFrequency)
          (tupleLinearMapAction
            (eq29ClearedK3Map data.source.sharedA2.n1
              data.source.sharedA2.n2 data.source.sharedA2.n3
              data.source.sharedA2.n4 data.source.sharedA2.n5
              data.source.sharedA2.n6 data.source.a7Rank
              data.source.a7ComplementCount data.source.delta1Count) x) *
        hCharacter B fourthFrequency
          (tupleLinearMapAction
            (data.source.fourthMapAfterThirdShear
              A hnormal data.hUsup) x)) = 1 := by
  classical
  dsimp only
  rw [show
      (fun x =>
        hCharacter B
              ((Eq29.PaperFrequency.kSourceFourOfProduct paper).1 +
                dualFrequencyAction
                  (MainTheorem.Eq30.firstResidualSourceShift data hnormal)
                  (Sum.elim
                    (Eq29.PaperFrequency.kSourceFourOfProduct paper).2.2.2
                    fourthStatic))
              (tupleLinearMapAction
                (eq29ClearedK1Map data.source.sharedA2.n1
                  data.source.sharedA2.n2 data.source.sharedA2.n3
                  data.source.sharedA2.n4 data.source.sharedA2.n5
                  data.source.sharedA2.n6 data.source.a7Rank
                  data.source.a7ComplementCount data.source.delta1Count) x) *
            hCharacter B
              ((Eq29.PaperFrequency.kSourceFourOfProduct paper).2.1 +
                dualFrequencyAction
                  (MainTheorem.Eq30.secondResidualSourceShift data hnormal)
                  (Sum.elim
                    (Eq29.PaperFrequency.kSourceFourOfProduct paper).2.2.2
                    fourthStatic))
              (tupleLinearMapAction
                (eq29ClearedK2Map data.source.sharedA2.n1
                  data.source.sharedA2.n2 data.source.sharedA2.n3
                  data.source.sharedA2.n4 data.source.sharedA2.n5
                  data.source.sharedA2.n6 data.source.a7Rank
                  data.source.a7ComplementCount data.source.delta1Count) x) *
          hCharacter B
            ((Eq29.PaperFrequency.kSourceFourOfProduct paper).2.2.1 +
              dualFrequencyAction
                (MainTheorem.Eq30.thirdResidualSourceShift data hnormal)
                (Sum.elim
                  (Eq29.PaperFrequency.kSourceFourOfProduct paper).2.2.2
                  fourthStatic))
            (tupleLinearMapAction
              (eq29ClearedK3Map data.source.sharedA2.n1
                data.source.sharedA2.n2 data.source.sharedA2.n3
                data.source.sharedA2.n4 data.source.sharedA2.n5
                data.source.sharedA2.n6 data.source.a7Rank
                data.source.a7ComplementCount data.source.delta1Count) x) *
          hCharacter B
            (Sum.elim
              (Eq29.PaperFrequency.kSourceFourOfProduct paper).2.2.2
              fourthStatic)
            (tupleLinearMapAction
              (data.source.fourthMapAfterThirdShear
                A hnormal data.hUsup) x)) =
        fun x =>
          hCharacter B (Eq29.PaperFrequency.kSourceFourOfProduct paper).1
                (tupleLinearMapAction
                  (eq29ClearedK1Map data.source.sharedA2.n1
                    data.source.sharedA2.n2 data.source.sharedA2.n3
                    data.source.sharedA2.n4 data.source.sharedA2.n5
                    data.source.sharedA2.n6 data.source.a7Rank
                    data.source.a7ComplementCount
                    data.source.delta1Count) x) *
              hCharacter B
                (Eq29.PaperFrequency.kSourceFourOfProduct paper).2.1
                (tupleLinearMapAction
                  (eq29ClearedK2Map data.source.sharedA2.n1
                    data.source.sharedA2.n2 data.source.sharedA2.n3
                    data.source.sharedA2.n4 data.source.sharedA2.n5
                    data.source.sharedA2.n6 data.source.a7Rank
                    data.source.a7ComplementCount
                    data.source.delta1Count) x) *
            hCharacter B
              (Eq29.PaperFrequency.kSourceFourOfProduct paper).2.2.1
              (tupleLinearMapAction
                (eq29ClearedK3Map data.source.sharedA2.n1
                  data.source.sharedA2.n2 data.source.sharedA2.n3
                  data.source.sharedA2.n4 data.source.sharedA2.n5
                  data.source.sharedA2.n6 data.source.a7Rank
                  data.source.a7ComplementCount data.source.delta1Count) x) *
            hCharacter B
              (Sum.elim
                (Eq29.PaperFrequency.kSourceFourOfProduct paper).2.2.2
                fourthStatic)
              (tupleLinearMapAction
                (data.source.fourthCleanSourceMap A) x) by
    funext x
    exact
      MainTheorem.Eq30.cleanKTranslatedCharacters_cancel_fourthResidual
        data hnormal B
          (Eq29.PaperFrequency.kSourceFourOfProduct paper).1
          (Eq29.PaperFrequency.kSourceFourOfProduct paper).2.1
          (Eq29.PaperFrequency.kSourceFourOfProduct paper).2.2.1
          (Sum.elim
            (Eq29.PaperFrequency.kSourceFourOfProduct paper).2.2.2
            fourthStatic) x]
  simp_rw [hCharacter_tupleLinearMapAction]
  let source := Eq29.PaperFrequency.kSourceFourOfProduct paper
  have hfourth :
      dualFrequencyAction (data.source.fourthCleanSourceMap A)
          (Sum.elim source.2.2.2 fourthStatic) =
        dualFrequencyAction
          (eq29ClearedK4Map data.source.sharedA2.n1
            data.source.sharedA2.n2 data.source.sharedA2.n3
            data.source.sharedA2.n4 data.source.sharedA2.n5
            data.source.sharedA2.n6 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count)
          source.2.2.2 := by
    unfold Basis26.Source.fourthCleanSourceMap
    rw [← dualFrequencyAction_comp]
    have hprojection :
        dualFrequencyAction (LinearMap.funLeft F2 F2 Sum.inl)
            (Sum.elim source.2.2.2 fourthStatic) =
          source.2.2.2 := by
      funext k
      rw [dualFrequencyAction_funLeft_apply]
      rfl
    rw [hprojection]
    have hclean :
        data.source.clearedFourthMap A =
          eq29ClearedK4Map data.source.sharedA2.n1
            data.source.sharedA2.n2 data.source.sharedA2.n3
            data.source.sharedA2.n4 data.source.sharedA2.n5
            data.source.sharedA2.n6 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count := by
      apply LinearMap.ext
      exact data.source.clearedFourthMap_eq_k4 A
    rw [hclean]
  rw [hfourth]
  rw [show
      (fun x =>
        hCharacter B
              (dualFrequencyAction
                (eq29ClearedK1Map data.source.sharedA2.n1
                  data.source.sharedA2.n2 data.source.sharedA2.n3
                  data.source.sharedA2.n4 data.source.sharedA2.n5
                  data.source.sharedA2.n6 data.source.a7Rank
                  data.source.a7ComplementCount data.source.delta1Count)
                source.1) x *
            hCharacter B
              (dualFrequencyAction
                (eq29ClearedK2Map data.source.sharedA2.n1
                  data.source.sharedA2.n2 data.source.sharedA2.n3
                  data.source.sharedA2.n4 data.source.sharedA2.n5
                  data.source.sharedA2.n6 data.source.a7Rank
                  data.source.a7ComplementCount data.source.delta1Count)
                source.2.1) x *
          hCharacter B
            (dualFrequencyAction
              (eq29ClearedK3Map data.source.sharedA2.n1
                data.source.sharedA2.n2 data.source.sharedA2.n3
                data.source.sharedA2.n4 data.source.sharedA2.n5
                data.source.sharedA2.n6 data.source.a7Rank
                data.source.a7ComplementCount data.source.delta1Count)
              source.2.2.1) x *
        hCharacter B
          (dualFrequencyAction
            (eq29ClearedK4Map data.source.sharedA2.n1
              data.source.sharedA2.n2 data.source.sharedA2.n3
              data.source.sharedA2.n4 data.source.sharedA2.n5
              data.source.sharedA2.n6 data.source.a7Rank
              data.source.a7ComplementCount data.source.delta1Count)
            source.2.2.2) x) =
        fun x =>
          hCharacter B
            (fun i =>
              dualFrequencyAction
                    (eq29ClearedK1Map data.source.sharedA2.n1
                      data.source.sharedA2.n2 data.source.sharedA2.n3
                      data.source.sharedA2.n4 data.source.sharedA2.n5
                      data.source.sharedA2.n6 data.source.a7Rank
                      data.source.a7ComplementCount
                      data.source.delta1Count) source.1 i +
                dualFrequencyAction
                    (eq29ClearedK2Map data.source.sharedA2.n1
                      data.source.sharedA2.n2 data.source.sharedA2.n3
                      data.source.sharedA2.n4 data.source.sharedA2.n5
                      data.source.sharedA2.n6 data.source.a7Rank
                      data.source.a7ComplementCount
                      data.source.delta1Count) source.2.1 i +
                  dualFrequencyAction
                    (eq29ClearedK3Map data.source.sharedA2.n1
                      data.source.sharedA2.n2 data.source.sharedA2.n3
                      data.source.sharedA2.n4 data.source.sharedA2.n5
                      data.source.sharedA2.n6 data.source.a7Rank
                      data.source.a7ComplementCount
                      data.source.delta1Count) source.2.2.1 i +
                dualFrequencyAction
                  (eq29ClearedK4Map data.source.sharedA2.n1
                    data.source.sharedA2.n2 data.source.sharedA2.n3
                    data.source.sharedA2.n4 data.source.sharedA2.n5
                    data.source.sharedA2.n6 data.source.a7Rank
                    data.source.a7ComplementCount
                    data.source.delta1Count) source.2.2.2 i) x by
    funext x
    exact hCharacter_mul_four_eq_hCharacter_sum B _ _ _ _ x]
  rw [avg_hCharacter_eq_if_forall_eq_zero B hB]
  rw [ite_eq_left]
  intro i
  exact Eq29.PaperFrequency.kSourceFourOfProduct_sum_eq_zero
    B hB paper i


end Grassmann.Pseudorandom
