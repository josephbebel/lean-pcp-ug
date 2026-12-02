import Grassmann.Pseudorandom.Eq30.SignedBatchBound.CommonLiveFourFactorExpansion

/-!
# The complete fourth-map character frequency

For equations (29) and (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006). The *complete* fourth source is `K4 ⊕ Static`: the
§7 input `K₄` together with the static generators of `M₄` that the paper puts in `J₄`. The
complete fourth-map character frequency is the concrete equation-(29) full-source frequency, so
the common-live orthogonality guard (the condition that the combined frequency vanishes on every
live coordinate) is the retained fourth-static source constraint.  The file also defines the row
representatives and the coefficient product `paperRoleCoefficientProduct` of equation (29).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The complete fourth-map character frequency is the concrete equation-(29) full-source
frequency.  This identifies the full common-live orthogonality guard with the retained
fourth-static source constraint. -/
theorem MainTheorem.Eq30.fullFourthSourceFrequency_eq_commonLiveFrequency
    {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule (F2) (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      source.sharedA2 source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      source.sharedA2 source.finePartition)]
    (frequency : Eq29.FullFourthSource V
        (Basis26.FourthRow.StaticIndex source.sharedA2 source.finePartition)
        source.sharedA2.n1 source.sharedA2.n2 source.sharedA2.n3
        source.sharedA2.n4 source.sharedA2.n5 source.sharedA2.n6
        source.a7Rank source.a7ComplementCount source.delta1Count) :
    Eq29.fullFourthSourceFrequency
        source.sharedA2.n1 source.sharedA2.n2 source.sharedA2.n3
        source.sharedA2.n4 source.sharedA2.n5 source.sharedA2.n6
        source.a7Rank source.a7ComplementCount source.delta1Count
        (source.fourthResidualAfterThirdShear A hnormal hUsup)
        frequency =
      Basis26.Source.commonLiveFrequency hnormal hUsup source frequency := by
  have hfrequency (i : source.simultaneousLiveIndex) :
      Eq29.fullFourthSourceFrequency
          source.sharedA2.n1 source.sharedA2.n2 source.sharedA2.n3
          source.sharedA2.n4 source.sharedA2.n5 source.sharedA2.n6
          source.a7Rank source.a7ComplementCount source.delta1Count
          (source.fourthResidualAfterThirdShear A hnormal hUsup)
          frequency i =
        Basis26.Source.commonLiveFrequency hnormal hUsup source frequency i := by
    unfold Eq29.fullFourthSourceFrequency
    rw [Eq29.fourSourceFrequency_zeroResidual]
    unfold Basis26.Source.commonLiveFrequency
    rw [source.fourthMapAfterThirdShear_eq_eq29Map A hnormal hUsup]
    unfold Basis26.Source.fourthEq29Map
    rw [dualFrequencyAction_addMap]
    unfold Basis26.Source.fourthCleanSourceMap
    rw [← dualFrequencyAction_comp]
    have hprojection :
        dualFrequencyAction (LinearMap.funLeft F2 F2 Sum.inl)
            (source.completeFourthFrequency frequency) =
          frequency.1.2.2.2 := by
      funext k
      rw [dualFrequencyAction_funLeft_apply]
      rfl
    rw [hprojection]
    have hclean :
        source.clearedFourthMap A =
          eq29ClearedK4Map source.sharedA2.n1 source.sharedA2.n2
            source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
            source.sharedA2.n6 source.a7Rank source.a7ComplementCount
            source.delta1Count := by
      apply LinearMap.ext
      exact source.clearedFourthMap_eq_k4 A
    rw [hclean]
    have hcomplete :
        Eq29.fullFourthFrequency
            (sigma1 := source.sharedA2.n1) (sigma2 := source.sharedA2.n2)
            (sigma3 := source.sharedA2.n3) (sigma4 := source.sharedA2.n4)
            (phi5 := source.sharedA2.n5) (phi6 := source.sharedA2.n6)
            (psi7a := source.a7Rank)
            (d0Right := source.a7ComplementCount)
            (delta1 := source.delta1Count) frequency =
          source.completeFourthFrequency frequency := by
      rfl
    rw [hcomplete]
    simp only [Pi.add_apply, add_assoc]
    apply congrArg₂ (fun x y : V => x + y)
    · rfl
    · apply congrArg₂ (fun x y : V => x + y)
      · rfl
      · apply congrArg₂ (fun x y : V => x + y)
        · rfl
        · apply congrArg₂ (fun x y : V => x + y)
          · rfl
          · congr 1
  funext i
  exact hfrequency i

/-- The complete equation-(29) source constraint and the common-live
orthogonality constraint have the same zero set. -/
theorem MainTheorem.Eq30.fullFourthSourceFrequency_zero_iff_commonLiveFrequency_zero
    {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      source.sharedA2 source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      source.sharedA2 source.finePartition)]
    (frequency : Eq29.FullFourthSource V
      (Basis26.FourthRow.StaticIndex source.sharedA2 source.finePartition)
      source.sharedA2.n1 source.sharedA2.n2 source.sharedA2.n3
      source.sharedA2.n4 source.sharedA2.n5 source.sharedA2.n6
      source.a7Rank source.a7ComplementCount source.delta1Count) :
    (∀ live,
      Eq29.fullFourthSourceFrequency
          source.sharedA2.n1 source.sharedA2.n2 source.sharedA2.n3
          source.sharedA2.n4 source.sharedA2.n5 source.sharedA2.n6
          source.a7Rank source.a7ComplementCount source.delta1Count
          (source.fourthResidualAfterThirdShear A hnormal hUsup)
          frequency live = 0) ↔
      ∀ live, Basis26.Source.commonLiveFrequency hnormal hUsup source
        frequency live = 0 := by
  have hfrequency :=
    MainTheorem.Eq30.fullFourthSourceFrequency_eq_commonLiveFrequency
      hnormal hUsup source frequency
  exact iff_of_eq <| congrArg
    (fun f : source.simultaneousLiveIndex → V => ∀ live, f live = 0)
    hfrequency

/-- The complete equation-(29) source constraint is the common-live
orthogonality indicator used by the full pullback expansion. -/
theorem MainTheorem.Eq30.fullFourthConstraintIndicator_eq_commonLiveIndicator
    {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      source.sharedA2 source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      source.sharedA2 source.finePartition)]
    (frequency : Eq29.FullFourthSource V
      (Basis26.FourthRow.StaticIndex source.sharedA2 source.finePartition)
      source.sharedA2.n1 source.sharedA2.n2 source.sharedA2.n3
      source.sharedA2.n4 source.sharedA2.n5 source.sharedA2.n6
      source.a7Rank source.a7ComplementCount source.delta1Count) :
    Eq29.fullFourthConstraintIndicator
        source.sharedA2.n1 source.sharedA2.n2 source.sharedA2.n3
        source.sharedA2.n4 source.sharedA2.n5 source.sharedA2.n6
        source.a7Rank source.a7ComplementCount source.delta1Count
        (source.fourthResidualAfterThirdShear A hnormal hUsup) frequency =
      if ∀ live, Basis26.Source.commonLiveFrequency hnormal hUsup source
          frequency live = 0 then 1 else 0 := by
  unfold Eq29.fullFourthConstraintIndicator
  apply if_congr
  · exact
      MainTheorem.Eq30.fullFourthSourceFrequency_zero_iff_commonLiveFrequency_zero
        hnormal hUsup source frequency
  · rfl
  · rfl

/-- The row representatives used by the equation-(29) coefficient product:
the normalized representatives for `M₁`–`M₃` and the canonical paper
representative for `M₄`. -/
def MainTheorem.Eq30.paperRoleRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4) :
    FullRowRankMap (Fin idx.1) (Fin data.paperDimension) :=
  if s = 3 then data.paperRows hnormal 3 else rows s

/-- A fixed-row batch coefficient reads only its selected row representative,
not the other three entries of the row family. -/
theorem MainTheorem.Eq30.paperBatchFourierCoeff_eq_of_row_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows rows' :
      Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4) (hrow : rows s = rows' s)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (liveFrequency : data.source.simultaneousLiveIndex → V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V) :
    MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
        gammaBarValues deltaP deltaQ s liveFrequency psiValues =
      MainTheorem.Eq30.paperBatchFourierCoeff data B F rows' outer
        gammaBarValues deltaP deltaQ s liveFrequency psiValues := by
  unfold MainTheorem.Eq30.paperBatchFourierCoeff
    MainTheorem.Eq30.paperSplitRowFactor
    CommonAmbient.Factor.commonAmbientFactor
  rw [hrow]

/-- The complete static-plus-source function whose live partial transform is
`restrictedPaperRowFactor`.  Its live index set may differ from the common paper live index set,
while its static index set is the same. -/
noncomputable def MainTheorem.Eq30.restrictedPaperRowFullFactor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {Source : Type*} [Fintype Source] [DecidableEq Source]
    {V : Type v} [Fintype V] [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (F : HVertex (Fin l) V → ℝ)
    (row : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (sourceMap : (Fin idx.1 → F2) →ₗ[F2] (Source → F2))
    (assignment :
      HVertex (data.source.simultaneousStaticIndex A ⊕ Source) V) : ℝ :=
  MainTheorem.Eq30.restrictedPaperRowFactor data F row sourceMap
    (fun static => assignment (Sum.inl static))
    (fun source => assignment (Sum.inr source))

/-- A full restricted row coefficient is the joint fiber selected by its simultaneous-static
frequency and its source frequency. -/
theorem MainTheorem.Eq30.restrictedPaperRowFullFactor_fourierCoeff_eq_sourceFiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {Source : Type*} [Fintype Source] [DecidableEq Source]
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (row : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (sourceMap : (Fin idx.1 → F2) →ₗ[F2] (Source → F2))
    (staticFrequency : data.source.simultaneousStaticIndex A → V)
    (sourceFrequency : Source → V) :
  fourierCoeff B
        (MainTheorem.Eq30.restrictedPaperRowFullFactor
          data F row sourceMap)
        (Sum.elim staticFrequency sourceFrequency) =
      ∑ originalFrequency : Fin idx.1 → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx) originalFrequency *
          (if dualFrequencyAction (data.paperStaticMap row) originalFrequency =
                  staticFrequency ∧
              dualFrequencyAction sourceMap originalFrequency =
                  sourceFrequency
            then 1 else 0) := by
  classical
  let fullMap :
      (Fin idx.1 → F2) →ₗ[F2]
        (data.source.simultaneousStaticIndex A ⊕ Source → F2) :=
    { toFun := fun frequency =>
        Sum.elim
          (data.paperStaticMap row frequency)
          (sourceMap frequency)
      map_add' := by
        intro first second
        funext coordinate
        rcases coordinate with static | source
        · simp
        · simp
      map_smul' := by
        intro scalar frequency
        funext coordinate
        rcases coordinate with static | source
        · simp
        · simp }
  rw [show
    MainTheorem.Eq30.restrictedPaperRowFullFactor data F row sourceMap =
      fun assignment =>
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction fullMap assignment) by
    funext assignment
    unfold MainTheorem.Eq30.restrictedPaperRowFullFactor
      MainTheorem.Eq30.restrictedPaperRowFactor
    apply congrArg (theorem213ZoomLevelTable F idx)
    funext coordinate
    unfold tupleLinearMapAction frequencyCombination
    repeat rw [Fintype.linearCombination_apply]
    conv_rhs => rw [Fintype.sum_sum_type]
    rfl]
  rw [fourierCoeff_tupleLinearMapAction_eq_sum_if B hB]
  apply Finset.sum_congr rfl
  intro originalFrequency _
  apply congrArg (fun guard : ℝ =>
    fourierCoeff B (theorem213ZoomLevelTable F idx) originalFrequency * guard)
  have hguard :
      dualFrequencyAction fullMap originalFrequency =
          Sum.elim staticFrequency sourceFrequency ↔
        dualFrequencyAction (data.paperStaticMap row) originalFrequency =
            staticFrequency ∧
          dualFrequencyAction sourceMap originalFrequency =
            sourceFrequency := by
    constructor
    · intro h
      constructor
      · funext static
        exact congrFun h (Sum.inl static)
      · funext source
        exact congrFun h (Sum.inr source)
    · rintro ⟨hstatic, hsource⟩
      funext coordinate
      rcases coordinate with static | source
      · exact congrFun hstatic static
      · exact congrFun hsource source
  by_cases h :
      dualFrequencyAction fullMap originalFrequency =
        Sum.elim staticFrequency sourceFrequency
  · rw [ite_eq_left h, ite_eq_left (hguard.mp h)]
  · rw [ite_eq_right h, ite_eq_right]
    exact fun hcomponents => h (hguard.mpr hcomponents)

/-- The four partial Fourier coefficients in one equation-(29) frequency block at a fixed clean
static assignment.  This is the coefficient product displayed in the paper; in particular, the
fourth factor is not expanded into a source fiber. -/
noncomputable def MainTheorem.Eq30.paperRoleCoefficientProductAtStatic
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex data.source.simultaneousStaticIndex V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) : ℝ :=
  let source :=
    MainTheorem.Eq30.paperRoleTranslatedSource data hnormal paper
  let frequency1 :=
    dualFrequencyAction (Basis26.FirstRow.k1Map data) source.1
  let frequency2 :=
    dualFrequencyAction (Basis26.SecondRow.k2Map data) source.2.1
  let frequency3 :=
    dualFrequencyAction
      (Basis26.ThirdRow.k3Map data) source.2.2.1
  let frequency4 :
      Basis26.FourthRow.K4Index data.source.sharedA2
          data.source.finePartition → V :=
    source.2.2.2
  let roleRows := MainTheorem.Eq30.paperRoleRows data hnormal rows
  MainTheorem.Eq30.paperSplitRowFourierCoeff data B F roleRows 0
        static frequency1 *
      MainTheorem.Eq30.paperSplitRowFourierCoeff data B F roleRows 1
        static frequency2 *
    MainTheorem.Eq30.paperSplitRowFourierCoeff data B F roleRows 2
      static frequency3 *
  fourierCoeff B
    (MainTheorem.Eq30.restrictedPaperRowFactor data F
      (data.paperRows hnormal 3) (data.fourthK4SourceMap hnormal) static)
    frequency4

/-- The fixed-static equation-(29) coefficient product evaluated in the five
static batches used by the paper's successive Cauchy--Schwarz steps. -/
noncomputable def MainTheorem.Eq30.paperRoleCoefficientProduct
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) : ℝ :=
  MainTheorem.Eq30.paperRoleCoefficientProductAtStatic data hnormal B F rows
    (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
      psiValues deltaP deltaQ) paper

/-- The common-live form of the equation-(29) coefficient product at a fixed static assignment:
the average over clean `K` variables `x` of the product of the four restricted paper-row factors,
evaluated at the cleared K1, K2, K3 maps applied to `x` and, for the fourth row, at the
third-shear fourth-row map restricted to `K4`. No absolute value is taken, and the fourth factor
stays one `K4` coefficient. -/

noncomputable def MainTheorem.Eq30.paperRoleCommonLivePullback
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V) : ℝ :=
  Probability.avg (fun x : CleanKVariableIndex
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count → V =>
    MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 0)
        (Basis26.FirstRow.sourceMap data) static
        (tupleLinearMapAction
          (eq29ClearedK1Map data.source.sharedA2.n1
            data.source.sharedA2.n2 data.source.sharedA2.n3
            data.source.sharedA2.n4 data.source.sharedA2.n5
            data.source.sharedA2.n6 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count) x) *
      MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 1)
        (Basis26.SecondRow.sourceMap data hnormal) static
        (tupleLinearMapAction
          (eq29ClearedK2Map data.source.sharedA2.n1
            data.source.sharedA2.n2 data.source.sharedA2.n3
            data.source.sharedA2.n4 data.source.sharedA2.n5
            data.source.sharedA2.n6 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count) x) *
      MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 2)
        (Basis26.ThirdRow.sourceMap data hnormal) static
        (tupleLinearMapAction
          (eq29ClearedK3Map data.source.sharedA2.n1
            data.source.sharedA2.n2 data.source.sharedA2.n3
            data.source.sharedA2.n4 data.source.sharedA2.n5
            data.source.sharedA2.n6 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count) x) *
      MainTheorem.Eq30.restrictedPaperRowFactor data F
        (data.paperRows hnormal 3)
        (data.fourthK4SourceMap hnormal) static
        (tupleLinearMapAction
          ((data.source.fourthMapAfterThirdShear
            A hnormal data.hUsup).comp
            (Sum.elimZeroRight :
              (Basis26.FourthRow.K4Index data.source.sharedA2
                  data.source.finePartition → F2) →ₗ[F2]
                (Basis26.FourthRow.CoefficientSplitIndex
                  data.source.sharedA2 data.source.finePartition → F2))) x))

end Grassmann.Pseudorandom
