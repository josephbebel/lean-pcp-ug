import Grassmann.Pseudorandom.Lemma73.QtSourceBridge

/-!
# Lemma 7.3 of Khot–Minzer–Safra: support of the fourth-row private static assignment

Part of the formalization of Lemma 7.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006), which bounds Term₂ of equation (30), the
term pairing the `M₄` and `M₂` Fourier coefficients. This is the fourth-row counterpart of the
support results of `Grassmann.Pseudorandom.Eq30.Final.M1PrivatePresentation`. In the prose,
"row 1" and "row 4" are the paper's `M₁` and `M₄` (Lean indices `0` and `3`).

The private variables of row 4 are the static coordinates `r(4) \ r(2)`, `q_{Δ_{[2:m]}}`,
`p_{Ω₁}`, `p_{Ω₂}`, `z_{Ψ₇b}` and `u_Γ` of basis (26) that Lemma 7.3 averages inside the row-4
factor. As inputs of that factor they form the block `Qt`, the `t`-block (averaged block) of
Lemma 3.20 as instantiated in Lemma 7.3; its six positions are the `t`-block slots
`FourthInputQtStaticIndex … ⊕ Fin gamma`.

The file proves the ingredients of `MainTheorem.Eq30.m4FinalPrivateStaticShift` (stated in
`Grassmann.Pseudorandom.Lemma73.ChartAssembly`): the shift that the static assignment of the
`M₄`-private variables (`m4FinalPrivateSemanticStatic`) induces on the fourth-row source
coordinates is the `Qt`-source shift of the same batch, reindexed bijectively by
`m4PrivateBatchCarrierEquiv` (`m4FinalPrivateShift_eq_carrier`).

The `Γ` slot of row 4 lies inside the outer private index
`MainTheorem.Eq30.TermTwoFourthPrivateIndex`, whereas the `u_Γ̄` block (`GammaBar`) of row 1 is
a separate final batch. The private variables of row 4 therefore split into five atomic blocks
and the `Γ` block, both inside the same outer assignment, and the two parts are treated
separately.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

variable {l : ℕ} {idx : Fin (l + 1)}
  {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- `MainTheorem.Eq30.paperStaticMap_single_apply`, which is stated only for the row index `0`
(`M₁`), for an arbitrary row index `s`. -/
theorem MainTheorem.Eq30.paperStaticMap_single_apply'
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (s : Fin 4) (i : Fin idx.1) :
    (data.paperStaticMap (data.paperRows hnormal s)) (Pi.single i 1) =
      fun static =>
        (data.basis26Basis hnormal).repr
          (data.HN.coeffMap s (Pi.single i 1)) (Sum.inl static) := by
  funext static
  unfold Basis26.NormalForm.paperStaticMap Basis26.NormalForm.paperRows
    Basis26.NormalForm.paperRow
  simp only [LinearMap.comp_apply, LinearMap.funLeft_apply,
    FullRowRankMap.coe_codomainLinEquivAction]
  exact data.paperCoordinateEquiv_apply_split hnormal
    (data.HN.coeffMap s (Pi.single i 1)) (Sum.inl static)

/-! ## The row-4 private outer block, coordinate by coordinate -/

section PrivateOuter

variable (data : Basis26.NormalForm A) (V : Type v)
  [AddCommMonoid V]
  (x : MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V)

/-- Row-4 analogue of `MainTheorem.Eq30.privateOuter_g`. -/
theorem MainTheorem.Eq30.privateOuterFour_g
    (gIdx : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) :
    ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
      (0, x)).1.1 (Sum.inl (Sum.inl (Sum.inl (Sum.inl gIdx)))) = 0 :=
  rfl

/-- Row-4 analogue of `MainTheorem.Eq30.privateOuter_w`. -/
theorem MainTheorem.Eq30.privateOuterFour_w
    (wIdx : Fin (NormalForm.BlockCounts.pureRightCount A)) :
    ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
      (0, x)).1.1 (Sum.inr wIdx) = 0 :=
  rfl

/-- The `v` slot of the row-4 private outer block is zero. -/
theorem MainTheorem.Eq30.privateOuterFour_v
    (vIdx : Fin (NormalForm.BlockCounts.coreIntersectionCount A)) :
    ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
      (0, x)).1.1 (Sum.inl (Sum.inl (Sum.inr vIdx))) = 0 :=
  rfl

/-- The `q_Ω` copy of the row-4 private outer block is zero: the `Q` copy is
shared with `M₂`, only the `P` copy is M₄-private. -/
theorem MainTheorem.Eq30.privateOuterFour_omegaQ :
    ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm (0, x)).2 = 0 := by
  funext o
  rcases o with o | o <;> rfl

/-- The `p_Ω` copy of the row-4 private outer block carries the private
`Ω` values. -/
theorem MainTheorem.Eq30.privateOuterFour_omegaP1
    (o : Fin data.source.omega1Count) :
    ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
        (0, x)).1.2 (Sum.inl o) =
      x (Sum.inr (Sum.inl (Fin.cast data.countsMatch.omega1_eq.symm o))) :=
  rfl

theorem MainTheorem.Eq30.privateOuterFour_omegaP2
    (o : Fin data.source.omega2Count) :
    ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
        (0, x)).1.2 (Sum.inr o) =
      x (Sum.inr (Sum.inr (Fin.cast data.countsMatch.omega2_eq.symm o))) :=
  rfl

/-- The `Γ` slot of the row-4 private outer block carries the private `u_Γ`
values. -/
theorem MainTheorem.Eq30.privateOuterFour_gamma
    (gammaIdx : Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
      A data.source.finePartition)) :
    ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
        (0, x)).1.1 (Sum.inl (Sum.inr gammaIdx)) =
      x (Sum.inl (Sum.inr (Fin.cast data.countsMatch.gamma_eq.symm gammaIdx))) :=
  rfl

end PrivateOuter

/-! ## The `Γ` part: an outer assignment supported on the pure-left block

Row 1 reaches the pure-left readout from a batch in which only the final `GammaBar` is nonzero
(`semanticStaticOfFinalBatches_zero_eq_pureLeftAction`). The `Γ` of row 4 lies in the outer
block instead, so the hypotheses below say that every non-`Γ` outer slot vanishes rather than
that the outer assignment vanishes.
-/

/-- `finalPureLeftCovariance`, which is stated only for `Sum.elim 0 gammaBar`, for an
arbitrary pure-left pair. -/
theorem finalPureLeftCovariance'
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (pair :
      (Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
          A data.source.finePartition) ⊕
        Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
          A data.source.finePartition)) → V)
    (coefficient :
      (Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
            A data.source.finePartition) ⊕
        Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
            A data.source.finePartition)) → F2) :
    frequencyCombination
        ((data.semanticPureLeftAssignmentEquivFinal V).symm pair)
        (data.finalToSemanticPureLeftCoordinateEquiv coefficient) =
      frequencyCombination pair coefficient := by
  change frequencyCombination
      (tupleLinearMapAction
        data.finalToSemanticPureLeftCoordinateEquiv.symm.toLinearMap
        pair)
      (data.finalToSemanticPureLeftCoordinateEquiv coefficient) = _
  rw [frequencyCombination_tupleLinearMapAction]
  exact congrArg (frequencyCombination pair)
    (data.finalToSemanticPureLeftCoordinateEquiv.symm_apply_apply coefficient)

/-- If every non-`Γ` slot of the outer assignment vanishes and the four batches are zero,
the static assignment is the contravariant image of the final pure-left pair `(u_Γ, 0)`.

The first-row analogue is `semanticStaticOfFinalBatches_zero_eq_pureLeftAction`. -/
theorem MainTheorem.Eq30.semanticStaticOfFinalBatches_gammaOnly_eq_pureLeftAction
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (hg : ∀ gIdx, outer.1.1 (Sum.inl (Sum.inl (Sum.inl (Sum.inl gIdx)))) = 0)
    (hrow : ∀ row, outer.1.1 (Sum.inl (Sum.inl (Sum.inl (Sum.inr row)))) = 0)
    (hv : ∀ vIdx, outer.1.1 (Sum.inl (Sum.inl (Sum.inr vIdx))) = 0)
    (hw : ∀ wIdx, outer.1.1 (Sum.inr wIdx) = 0)
    (homegaP : outer.1.2 = 0) (homegaQ : outer.2 = 0) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer 0 0 0 0 =
      tupleLinearMapAction (semanticPureLeftStaticRestriction data)
        ((data.semanticPureLeftAssignmentEquivFinal V).symm
          (Sum.elim (fun j => outer.1.1 (Sum.inl (Sum.inr j))) 0)) := by
  classical
  funext static
  unfold semanticPureLeftStaticRestriction
  by_cases hstatic : static ∈ Set.range (semanticPureLeftStaticIndex data)
  · obtain ⟨pureLeft, rfl⟩ := hstatic
    rw [tupleLinearMapAction_funLeft_apply_of_injective _
      (semanticPureLeftStaticIndex_injective data)]
    rcases pureLeft with gamma | gammaBarIndex
    · exact MainTheorem.Eq30.semanticStaticOfFinalBatches_gammaIndex
        data V outer 0 0 0 0 gamma
    · exact MainTheorem.Eq30.semanticStaticOfFinalBatches_gammaBarIndex
        data V outer 0 0 0 0 gammaBarIndex
  · rw [tupleLinearMapAction_funLeft_eq_zero_of_not_range _ _ _ hstatic]
    rcases static with ((((((((gIdx | row) | vIdx) | (dP | dQ)) | (o1P | o1Q)) |
      (o2P | o2Q)) | gammaIdx) | gammaBarIdx) | wIdx) | psiIdx
    · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_gIndex]; exact hg gIdx
    · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_rRowsIndex]
      exact hrow row
    · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_vIndex]; exact hv vIdx
    · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_deltaPIndex]; rfl
    · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_deltaQIndex]; rfl
    · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_omega1PIndex, homegaP]
      rfl
    · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_omega1QIndex, homegaQ]
      rfl
    · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_omega2PIndex, homegaP]
      rfl
    · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_omega2QIndex, homegaQ]
      rfl
    · exact absurd ⟨Sum.inl gammaIdx, rfl⟩ hstatic
    · exact absurd ⟨Sum.inr gammaBarIdx, rfl⟩ hstatic
    · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_wIndex]; exact hw wIdx
    · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_psiIndex]; rfl

/-- The static pairing of an outer assignment supported on `Γ` factors through the final
pure-left readout. The first-row analogue is `finalGammaBarStaticPairing_eq_pureLeftReadout`. -/
theorem MainTheorem.Eq30.gammaOnlyStaticPairing_eq_pureLeftReadout
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (hg : ∀ gIdx, outer.1.1 (Sum.inl (Sum.inl (Sum.inl (Sum.inl gIdx)))) = 0)
    (hrow : ∀ row, outer.1.1 (Sum.inl (Sum.inl (Sum.inl (Sum.inr row)))) = 0)
    (hv : ∀ vIdx, outer.1.1 (Sum.inl (Sum.inl (Sum.inr vIdx))) = 0)
    (hw : ∀ wIdx, outer.1.1 (Sum.inr wIdx) = 0)
    (homegaP : outer.1.2 = 0) (homegaQ : outer.2 = 0)
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) :
    frequencyCombination
        (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer 0 0 0 0)
        (fun static =>
          (data.basis26Basis hnormal).repr x (Sum.inl static)) =
      frequencyCombination
        (Sum.elim (fun j => outer.1.1 (Sum.inl (Sum.inr j))) 0)
        (Basis26.finalPureLeftAmbientReadout A hnormal data.hUsup
          data.source.finePartition x) := by
  rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_gammaOnly_eq_pureLeftAction
      data outer hg hrow hv hw homegaP homegaQ,
    frequencyCombination_tupleLinearMapAction,
    basis26PureLeftStaticRestriction,
    finalPureLeftCovariance']

/-- The final pure-left `Γ` readout of the row-4 coefficient map is the `Γ` component of the
row-4 `Qt` static source map; this is the row-4 counterpart of the identification row 1 makes
for `GammaBar`.

The `Γ` part of `Basis26.fourthQtCarrierReadout` is
`LinearMap.proj (Sum.inl (Fin.cast hgamma g))` composed with
`Basis26.physicalPureLeftReadout (NormalForm.ambientBasis …)`, which is
`Basis26.finalPureLeftAmbientReadout` unfolded. -/
theorem MainTheorem.Eq30.finalPureLeftAmbientReadout_gamma_eq_m4Source
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (z : Fin idx.1 → F2) (g : Fin data.HN.carriers.gamma) :
    Basis26.finalPureLeftAmbientReadout A hnormal data.hUsup
        data.source.finePartition (data.HN.coeffMap 3 z)
        (Sum.inl (Fin.cast data.countsMatch.gamma_eq g)) =
      data.m4PhysicalQtSourceMap z (Sum.inr g) := rfl

/-! ## The atomic part: the five non-`Γ` private static coordinates -/

/-- Away from `Γ`, the reconstructed static core of `(0, x)` vanishes. Immediate from
`MainTheorem.Eq30.termTwoStaticOuterEquiv_symm_core_nonGamma` and
`MainTheorem.Eq30.termTwoStaticOuterEquiv_symm_zero`.

For the `r(4)∖r(2)` slots this holds because that block is empty
(`Basis26.NormalForm.r24_eq_zero`). -/
theorem MainTheorem.Eq30.privateOuterFour_core_nonGamma
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V]
    (x : MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V)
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
    ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm (0, x)).1.1 c =
      0 := by
  rw [MainTheorem.Eq30.termTwoStaticOuterEquiv_symm_core_nonGamma data V 0 x 0
      c hc,
    MainTheorem.Eq30.termTwoStaticOuterEquiv_symm_zero data V]
  rfl

/-- If the private outer block `x` vanishes on `Γ`, the pure-left pair it determines is
zero. -/
theorem MainTheorem.Eq30.privateOuterFour_pureLeftPair_zero
    (data : Basis26.NormalForm A) (V : Type v)
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (x : MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V)
    (hx : ∀ g, x (Sum.inl (Sum.inr g)) = 0) :
    (data.semanticPureLeftAssignmentEquivFinal V).symm
        (Sum.elim
          (fun j => ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
            (0, x)).1.1 (Sum.inl (Sum.inr j)))
          (0 : MainTheorem.Eq30.FinalStaticGammaBar data V)) = 0 := by
  have h1 :
      (fun j => ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
          (0, x)).1.1 (Sum.inl (Sum.inr j))) =
        (0 : Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
          A data.source.finePartition) → V) := by
    funext j
    rw [MainTheorem.Eq30.privateOuterFour_gamma data V x j]
    exact hx _
  have h2 :
      Sum.elim
          (0 : Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
            A data.source.finePartition) → V)
          (0 : MainTheorem.Eq30.FinalStaticGammaBar data V) = 0 := by
    funext s
    rcases s with s | s <;> rfl
  rw [h1, h2]
  exact tupleLinearMapAction_zero
    data.finalToSemanticPureLeftCoordinateEquiv.symm.toLinearMap

/-- If the private outer block vanishes on `Γ`, the row-4 private static assignment
vanishes outside the five selected basis-(26) private static coordinates.

The first-row analogue is `MainTheorem.Eq30.m1FinalPrivateSemanticStatic_support`. -/
theorem MainTheorem.Eq30.m4FinalPrivateSemanticStatic_support
    (data : Basis26.NormalForm A) (V : Type v)
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (x : MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V)
    (hx : ∀ g, x (Sum.inl (Sum.inr g)) = 0)
    (deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (psi : MainTheorem.Eq30.FinalStaticPsi data V)
    (static : data.source.simultaneousStaticIndex A)
    (hstatic : static ∉ Set.range
      (Basis26.fourthSelectedPrivateStaticIndex
        (n0 := data.HN.carriers.n0) (n2 := data.HN.carriers.n2)
        (n3 := data.HN.carriers.n3)
        data.countsMatch.rRows_eq data.countsMatch.deltaTail_eq
        data.countsMatch.omega1_eq data.countsMatch.omega2_eq
        data.countsMatch.psi7b_eq)) :
    MainTheorem.Eq30.m4FinalPrivateSemanticStatic data V ((x, deltaQ), psi)
      static = 0 := by
  have hval :
      MainTheorem.Eq30.m4FinalPrivateSemanticStatic data V ((x, deltaQ), psi) =
        MainTheorem.Eq30.semanticStaticOfFinalBatches data V
          ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm (0, x))
          0 psi 0 deltaQ := rfl
  have hpure := MainTheorem.Eq30.privateOuterFour_pureLeftPair_zero data V x hx
  rw [hval]
  rcases static with ((((((((gIdx | row) | vIdx) | (dP | dQ)) | (o1P | o1Q)) |
    (o2P | o2Q)) | gammaIdx) | gammaBarIdx) | wIdx) | psiIdx
  · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_gIndex]
    exact MainTheorem.Eq30.privateOuterFour_core_nonGamma data V x _
      (by rintro j ⟨⟩)
  · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_rRowsIndex]
    exact MainTheorem.Eq30.privateOuterFour_core_nonGamma data V x _
      (by rintro j ⟨⟩)
  · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_vIndex]
    exact MainTheorem.Eq30.privateOuterFour_core_nonGamma data V x _
      (by rintro j ⟨⟩)
  · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_deltaPIndex]
    rfl
  · exfalso
    apply hstatic
    refine ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr
      (Fin.cast data.countsMatch.deltaTail_eq.symm dQ)))), ?_⟩
    simp [Basis26.fourthSelectedPrivateStaticIndex, cleanKStaticDeltaTailQIndex]
  · exfalso
    apply hstatic
    refine ⟨Sum.inl (Sum.inl (Sum.inr
      (Fin.cast data.countsMatch.omega1_eq.symm o1P))), ?_⟩
    simp [Basis26.fourthSelectedPrivateStaticIndex, cleanKStaticOmega1PIndex]
  · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_omega1QIndex,
      MainTheorem.Eq30.privateOuterFour_omegaQ data V x]
    rfl
  · exfalso
    apply hstatic
    refine ⟨Sum.inl (Sum.inr
      (Fin.cast data.countsMatch.omega2_eq.symm o2P)), ?_⟩
    simp [Basis26.fourthSelectedPrivateStaticIndex, cleanKStaticOmega2PIndex]
  · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_omega2QIndex,
      MainTheorem.Eq30.privateOuterFour_omegaQ data V x]
    rfl
  · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_gammaIndex, hpure]
    rfl
  · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_gammaBarIndex, hpure]
    rfl
  · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_wIndex]
    exact MainTheorem.Eq30.privateOuterFour_core_nonGamma data V x _
      (by rintro j ⟨⟩)
  · exfalso
    apply hstatic
    refine ⟨Sum.inr (Fin.cast data.countsMatch.psi7b_eq.symm psiIdx), ?_⟩
    simp [Basis26.fourthSelectedPrivateStaticIndex, cleanKStaticPsi7bIndex]

/-! ## The source shift outside the selected rows, and its two parts -/

/-- If the private outer block vanishes on `Γ`, the row-4 source shift of the private
static assignment vanishes at every source row outside the range of
`m4FourthRowPhysicalQtSourceRow`. The first-row analogue is
`MainTheorem.Eq30.m1PrivateSourceReadout_support`. -/
theorem MainTheorem.Eq30.m4PrivateSourceReadout_support
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (x : MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V)
    (hx : ∀ g, x (Sum.inl (Sum.inr g)) = 0)
    (deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (psi : MainTheorem.Eq30.FinalStaticPsi data V)
    (i : Fin idx.1)
    (hi : i ∉ Set.range data.m4FourthRowPhysicalQtSourceRow) :
    tupleLinearMapAction (data.paperStaticMap (data.paperRows hnormal 3))
        (MainTheorem.Eq30.m4FinalPrivateSemanticStatic data V
          ((x, deltaQ), psi)) i = 0 := by
  classical
  unfold tupleLinearMapAction
  rw [MainTheorem.Eq30.paperStaticMap_single_apply' data hnormal 3 i,
    frequencyCombination_comp_of_support
      (Basis26.fourthSelectedPrivateStaticIndex
        (n0 := data.HN.carriers.n0) (n2 := data.HN.carriers.n2)
        (n3 := data.HN.carriers.n3)
        data.countsMatch.rRows_eq data.countsMatch.deltaTail_eq
        data.countsMatch.omega1_eq data.countsMatch.omega2_eq
        data.countsMatch.psi7b_eq)
      (Basis26.fourthSelectedPrivateStaticIndex_injective
        (n0 := data.HN.carriers.n0) (n2 := data.HN.carriers.n2)
        (n3 := data.HN.carriers.n3)
        data.countsMatch.rRows_eq data.countsMatch.deltaTail_eq
        data.countsMatch.omega1_eq data.countsMatch.omega2_eq
        data.countsMatch.psi7b_eq) _ _
      (fun st hst => MainTheorem.Eq30.m4FinalPrivateSemanticStatic_support
        data V x hx deltaQ psi st hst)]
  unfold frequencyCombination
  rw [Fintype.linearCombination_apply]
  apply Finset.sum_eq_zero
  intro q _
  have hne : data.m4FourthRowPhysicalQtSourceRow (Sum.inl q) ≠ i := by
    intro hrow
    exact hi ⟨Sum.inl q, hrow⟩
  have hcoeff :
      (data.basis26Basis hnormal).repr
          (data.HN.coeffMap 3 (Pi.single i 1))
          (Sum.inl (Basis26.fourthSelectedPrivateStaticIndex
            (n0 := data.HN.carriers.n0) (n2 := data.HN.carriers.n2)
            (n3 := data.HN.carriers.n3)
            data.countsMatch.rRows_eq data.countsMatch.deltaTail_eq
            data.countsMatch.omega1_eq data.countsMatch.omega2_eq
            data.countsMatch.psi7b_eq q)) = 0 := by
    rw [MainTheorem.Eq30.basis26Repr_fourthSelectedPrivateStaticIndex
        data hnormal (Pi.single i 1) q,
      data.m4PhysicalQtSourceMap_eq_funLeft, LinearMap.funLeft_apply]
    simp [hne]
  rw [hcoeff, zero_smul]

/-- The atomic part of the row-4 source shift, as an explicit sum of Kronecker deltas over
the five atomic `t`-block slots. -/
theorem MainTheorem.Eq30.m4PrivateSourceReadout_eq_sum
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (x : MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V)
    (hx : ∀ g, x (Sum.inl (Sum.inr g)) = 0)
    (deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (psi : MainTheorem.Eq30.FinalStaticPsi data V)
    (i : Fin idx.1) :
    tupleLinearMapAction (data.paperStaticMap (data.paperRows hnormal 3))
        (MainTheorem.Eq30.m4FinalPrivateSemanticStatic data V
          ((x, deltaQ), psi)) i =
      ∑ q : FourthInputQtStaticIndex data.HN.carriers.n1
          data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.psi7b,
        (if data.m4FourthRowPhysicalQtSourceRow (Sum.inl q) = i then
            (1 : F2) else 0) •
          MainTheorem.Eq30.m4FinalPrivateSemanticStatic data V
            ((x, deltaQ), psi)
            (Basis26.fourthSelectedPrivateStaticIndex
              (n0 := data.HN.carriers.n0) (n2 := data.HN.carriers.n2)
              (n3 := data.HN.carriers.n3)
              data.countsMatch.rRows_eq data.countsMatch.deltaTail_eq
              data.countsMatch.omega1_eq data.countsMatch.omega2_eq
              data.countsMatch.psi7b_eq q) := by
  classical
  unfold tupleLinearMapAction
  rw [MainTheorem.Eq30.paperStaticMap_single_apply' data hnormal 3 i,
    frequencyCombination_comp_of_support
      (Basis26.fourthSelectedPrivateStaticIndex
        (n0 := data.HN.carriers.n0) (n2 := data.HN.carriers.n2)
        (n3 := data.HN.carriers.n3)
        data.countsMatch.rRows_eq data.countsMatch.deltaTail_eq
        data.countsMatch.omega1_eq data.countsMatch.omega2_eq
        data.countsMatch.psi7b_eq)
      (Basis26.fourthSelectedPrivateStaticIndex_injective
        (n0 := data.HN.carriers.n0) (n2 := data.HN.carriers.n2)
        (n3 := data.HN.carriers.n3)
        data.countsMatch.rRows_eq data.countsMatch.deltaTail_eq
        data.countsMatch.omega1_eq data.countsMatch.omega2_eq
        data.countsMatch.psi7b_eq) _ _
      (fun st hst => MainTheorem.Eq30.m4FinalPrivateSemanticStatic_support
        data V x hx deltaQ psi st hst)]
  unfold frequencyCombination
  rw [Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  rw [MainTheorem.Eq30.basis26Repr_fourthSelectedPrivateStaticIndex
      data hnormal (Pi.single i 1) q,
    data.m4PhysicalQtSourceMap_eq_funLeft, LinearMap.funLeft_apply,
    Pi.single_apply]

/-- The `Γ` part of the row-4 source shift (private outer block vanishing on `Ω`, other
batches zero), as an explicit sum of Kronecker deltas over the `Γ` slots. The first-row
analogue is `MainTheorem.Eq30.gammaBarSourceReadout_support`, which at row 1 only needs the
vanishing statement. -/
theorem MainTheorem.Eq30.m4GammaSourceReadout_eq_sum
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (x : MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V)
    (hxOmega : ∀ o, x (Sum.inr o) = 0)
    (i : Fin idx.1) :
    tupleLinearMapAction (data.paperStaticMap (data.paperRows hnormal 3))
        (MainTheorem.Eq30.m4FinalPrivateSemanticStatic data V
          ((x, 0), 0)) i =
      ∑ g : Fin data.HN.carriers.gamma,
        (if data.m4FourthRowPhysicalQtSourceRow (Sum.inr g) = i then
            (1 : F2) else 0) • x (Sum.inl (Sum.inr g)) := by
  classical
  have homegaP :
      ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm (0, x)).1.2 = 0 := by
    funext o
    rcases o with o | o
    · rw [MainTheorem.Eq30.privateOuterFour_omegaP1 data V x o]
      exact hxOmega _
    · rw [MainTheorem.Eq30.privateOuterFour_omegaP2 data V x o]
      exact hxOmega _
  have hval :
      MainTheorem.Eq30.m4FinalPrivateSemanticStatic data V ((x, 0), 0) =
        MainTheorem.Eq30.semanticStaticOfFinalBatches data V
          ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm (0, x))
          0 0 0 0 := rfl
  unfold tupleLinearMapAction
  rw [hval, MainTheorem.Eq30.paperStaticMap_single_apply' data hnormal 3 i,
    MainTheorem.Eq30.gammaOnlyStaticPairing_eq_pureLeftReadout data hnormal _
      (fun gIdx => MainTheorem.Eq30.privateOuterFour_core_nonGamma data V x _
        (by rintro j ⟨⟩))
      (fun row => MainTheorem.Eq30.privateOuterFour_core_nonGamma data V x _
        (by rintro j ⟨⟩))
      (fun vIdx => MainTheorem.Eq30.privateOuterFour_core_nonGamma data V x _
        (by rintro j ⟨⟩))
      (fun wIdx => MainTheorem.Eq30.privateOuterFour_core_nonGamma data V x _
        (by rintro j ⟨⟩))
      homegaP (MainTheorem.Eq30.privateOuterFour_omegaQ data V x)]
  unfold frequencyCombination
  rw [Fintype.linearCombination_apply, Fintype.sum_sum_type]
  have hsecond :
      (∑ k : Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
          A data.source.finePartition),
        Basis26.finalPureLeftAmbientReadout A hnormal data.hUsup
            data.source.finePartition
            (data.HN.coeffMap 3 (Pi.single i 1)) (Sum.inr k) •
          Sum.elim
            (fun j => ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
              (0, x)).1.1 (Sum.inl (Sum.inr j)))
            (0 : MainTheorem.Eq30.FinalStaticGammaBar data V) (Sum.inr k)) =
        0 :=
    Finset.sum_eq_zero fun k _ => by simp
  rw [hsecond, add_zero]
  refine (Fintype.sum_equiv (finCongr data.countsMatch.gamma_eq) _ _
    fun g => ?_).symm
  simp only [finCongr_apply]
  have hread :
      Basis26.finalPureLeftAmbientReadout A hnormal data.hUsup
          data.source.finePartition (data.HN.coeffMap 3 (Pi.single i 1))
          (Sum.inl (Fin.cast data.countsMatch.gamma_eq g)) =
        (if data.m4FourthRowPhysicalQtSourceRow (Sum.inr g) = i then
          (1 : F2) else 0) := by
    rw [MainTheorem.Eq30.finalPureLeftAmbientReadout_gamma_eq_m4Source
        data hnormal (Pi.single i 1) g,
      data.m4PhysicalQtSourceMap_eq_funLeft, LinearMap.funLeft_apply,
      Pi.single_apply]
  rw [hread]
  simp only [Sum.elim_inl]
  rw [MainTheorem.Eq30.privateOuterFour_gamma data V x
    (Fin.cast data.countsMatch.gamma_eq g)]
  rfl

/-! ## The bijection between the private batch and the `t`-block slots

At row 4 the private readout is diagonal, not merely block-triangular as at row 1: the `Γ`
slots read source rows distinct from the five atomic ones, so the two off-diagonal blocks
vanish by injectivity of `Basis26.NormalForm.m4FourthRowPhysicalQtSourceRow`. Hence
`bijective_of_blockTriangularSum` is not needed, and the bijection is an explicit
regrouping. -/

/-- The row-4 private batch read as an assignment on the six `t`-block slots
(`FourthInputQtStaticIndex … ⊕ Fin gamma`). A reindexing: `r24 ↦ n1`, `Δ_Q ↦ Δ_{2:m}`,
`p_{Ω₁}`, `p_{Ω₂}`, `Ψ7b`, `u_Γ`. -/
def MainTheorem.Eq30.m4PrivateBatchCarrierEquiv
    (data : Basis26.NormalForm A) (V : Type v) :
    MainTheorem.Eq30.FinalM4PrivateBatch data V ≃
      ((FourthInputQtStaticIndex data.HN.carriers.n1
          data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.psi7b ⊕
        Fin data.HN.carriers.gamma) → V) where
  toFun values
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl r)))) =>
        values.1.1 (Sum.inl (Sum.inl
          (Fin.cast data.HN.carriers.r24_eq_n1.symm r)))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr d)))) =>
        values.1.2 (Fin.cast data.countsMatch.deltaTail_eq d)
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr o1))) =>
        values.1.1 (Sum.inr (Sum.inl o1))
    | Sum.inl (Sum.inl (Sum.inr o2)) => values.1.1 (Sum.inr (Sum.inr o2))
    | Sum.inl (Sum.inr p) =>
        values.2 (Fin.cast data.countsMatch.psi7b_eq p)
    | Sum.inr g => values.1.1 (Sum.inl (Sum.inr g))
  invFun y :=
    (((fun index =>
          match index with
          | Sum.inl (Sum.inl r) =>
              y (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
                (Fin.cast data.HN.carriers.r24_eq_n1 r))))))
          | Sum.inl (Sum.inr g) => y (Sum.inr g)
          | Sum.inr (Sum.inl o1) =>
              y (Sum.inl (Sum.inl (Sum.inl (Sum.inr o1))))
          | Sum.inr (Sum.inr o2) => y (Sum.inl (Sum.inl (Sum.inr o2)))),
        fun d =>
          y (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr
            (Fin.cast data.countsMatch.deltaTail_eq.symm d))))))),
      fun p =>
        y (Sum.inl (Sum.inr (Fin.cast data.countsMatch.psi7b_eq.symm p))))
  left_inv values := by
    obtain ⟨⟨x, deltaQ⟩, psi⟩ := values
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext index
      rcases index with (r | g) | (o1 | o2) <;> rfl
    · funext d
      rfl
    · funext p
      rfl
  right_inv y := by
    funext q
    rcases q with ((((r | d) | o1) | o2) | p) | g <;> rfl

/-- The row-4 private static assignment, read at a selected atomic basis-(26) static
coordinate, is the corresponding slot of `m4PrivateBatchCarrierEquiv` of the batch.

Only the `Ω` part of the outer block is read, so the two outer blocks `x'` and `x` need only
agree on `Ω`; the `r(4)∖r(2)` block is empty by `Basis26.NormalForm.r24_eq_zero`. -/
theorem MainTheorem.Eq30.m4FinalPrivateSemanticStatic_selected
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V]
    (x' x : MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V)
    (homega : ∀ o, x' (Sum.inr o) = x (Sum.inr o))
    (deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (psi : MainTheorem.Eq30.FinalStaticPsi data V)
    (q : FourthInputQtStaticIndex data.HN.carriers.n1
      data.HN.carriers.deltaTail data.HN.carriers.omega1
      data.HN.carriers.omega2 data.HN.carriers.psi7b) :
    MainTheorem.Eq30.m4FinalPrivateSemanticStatic data V ((x', deltaQ), psi)
        (Basis26.fourthSelectedPrivateStaticIndex
          (n0 := data.HN.carriers.n0) (n2 := data.HN.carriers.n2)
          (n3 := data.HN.carriers.n3)
          data.countsMatch.rRows_eq data.countsMatch.deltaTail_eq
          data.countsMatch.omega1_eq data.countsMatch.omega2_eq
          data.countsMatch.psi7b_eq q) =
      MainTheorem.Eq30.m4PrivateBatchCarrierEquiv data V ((x, deltaQ), psi)
        (Sum.inl q) := by
  rcases q with (((r | d) | o1) | o2) | p
  · -- the `r(4)∖r(2)` block is empty: `Basis26.NormalForm.r24_eq_zero`
    exfalso
    have hr := r.isLt
    have h1 : data.HN.carriers.r24 = data.HN.carriers.n1 :=
      data.HN.carriers.r24_eq_n1
    have h2 : data.HN.carriers.r24 = 0 := data.r24_eq_zero
    omega
  · rfl
  · show MainTheorem.Eq30.semanticStaticOfFinalBatches data V
        ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm (0, x'))
        0 psi 0 deltaQ _ = _
    simp only [Basis26.fourthSelectedPrivateStaticIndex,
      cleanKStaticOmega1PIndex]
    rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_omega1PIndex,
      MainTheorem.Eq30.privateOuterFour_omegaP1 data V x']
    exact homega _
  · show MainTheorem.Eq30.semanticStaticOfFinalBatches data V
        ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm (0, x'))
        0 psi 0 deltaQ _ = _
    simp only [Basis26.fourthSelectedPrivateStaticIndex,
      cleanKStaticOmega2PIndex]
    rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_omega2PIndex,
      MainTheorem.Eq30.privateOuterFour_omegaP2 data V x']
    exact homega _
  · rfl

/-- The row-4 `Qt` source shift of an assignment on the `t`-block slots, split into its
atomic and `Γ` sums of Kronecker deltas. -/
theorem MainTheorem.Eq30.tupleLinearMapAction_m4PhysicalQtSourceMap_eq_sum
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (y : (FourthInputQtStaticIndex data.HN.carriers.n1
        data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.psi7b ⊕
      Fin data.HN.carriers.gamma) → V)
    (i : Fin idx.1) :
    tupleLinearMapAction data.m4PhysicalQtSourceMap y i =
      (∑ q : FourthInputQtStaticIndex data.HN.carriers.n1
          data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.psi7b,
        (if data.m4FourthRowPhysicalQtSourceRow (Sum.inl q) = i then
          (1 : F2) else 0) • y (Sum.inl q)) +
      ∑ g : Fin data.HN.carriers.gamma,
        (if data.m4FourthRowPhysicalQtSourceRow (Sum.inr g) = i then
          (1 : F2) else 0) • y (Sum.inr g) := by
  classical
  rw [data.m4PhysicalQtSourceMap_eq_funLeft]
  unfold tupleLinearMapAction frequencyCombination
  rw [Fintype.linearCombination_apply, Fintype.sum_sum_type]
  congr 1 <;>
    refine Finset.sum_congr rfl fun k _ => ?_ <;>
    rw [LinearMap.funLeft_apply, Pi.single_apply]

/-- The shift that the row-4 private static assignment induces on the row-4 source
coordinates is the `Qt`-source shift of the batch reindexed by
`MainTheorem.Eq30.m4PrivateBatchCarrierEquiv`. -/
theorem MainTheorem.Eq30.m4FinalPrivateShift_eq_carrier
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (values : MainTheorem.Eq30.FinalM4PrivateBatch data V) :
    tupleLinearMapAction (data.paperStaticMap (data.paperRows hnormal 3))
        (MainTheorem.Eq30.m4FinalPrivateSemanticStatic data V values) =
      tupleLinearMapAction data.m4PhysicalQtSourceMap
        (MainTheorem.Eq30.m4PrivateBatchCarrierEquiv data V values) := by
  classical
  obtain ⟨⟨x, deltaQ⟩, psi⟩ := values
  set xN : MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V :=
    Sum.elim (Sum.elim (fun r => x (Sum.inl (Sum.inl r))) (fun _ => 0))
      (fun o => x (Sum.inr o)) with hxNdef
  set xG : MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V :=
    Sum.elim (Sum.elim (fun _ => 0) (fun g => x (Sum.inl (Sum.inr g))))
      (fun _ => 0) with hxGdef
  have hsplit :
      (((x, deltaQ), psi) : MainTheorem.Eq30.FinalM4PrivateBatch data V) =
        ((xN, deltaQ), psi) +
          ((xG, (0 : MainTheorem.Eq30.FinalStaticDelta data V)),
            (0 : MainTheorem.Eq30.FinalStaticPsi data V)) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext index
      rcases index with (r | g) | (o1 | o2) <;>
        simp [hxNdef, hxGdef]
    · simp
    · simp
  conv_lhs => rw [hsplit]
  rw [MainTheorem.Eq30.m4FinalPrivateSemanticStatic_add]
  funext i
  rw [tupleLinearMapAction_add', Pi.add_apply,
    MainTheorem.Eq30.m4PrivateSourceReadout_eq_sum data hnormal xN
      (fun g => rfl) deltaQ psi i,
    MainTheorem.Eq30.m4GammaSourceReadout_eq_sum data hnormal xG
      (fun o => rfl) i,
    MainTheorem.Eq30.tupleLinearMapAction_m4PhysicalQtSourceMap_eq_sum data _ i]
  congr 1
  · refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    exact MainTheorem.Eq30.m4FinalPrivateSemanticStatic_selected data V xN x
      (fun o => rfl) deltaQ psi q

end Grassmann.Pseudorandom
