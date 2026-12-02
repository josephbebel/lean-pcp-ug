import Grassmann.Pseudorandom.Eq30.Final.GammaCauchy
import Grassmann.Pseudorandom.Lemma72.FinalTermOneFormation
import Grassmann.Pseudorandom.Lemma73.TermTwoIdentification

/-!
# The `K₁` residual shift in the first term of equation (30)

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), which bounds `Term₁` of equation (30). Here `K₁` is the
set of variables of the first-row restriction `λ₁` that §7 Fourier-expands (the *live*
variables of `M₁`). In `Term₁` at the final coordinates
(`MainTheorem.Eq30.finalFirstThirdBatchMass`), the first-row (`M₁ = A 0`) coefficient is read at
a source frequency moved by the residual translation `Eq29.residualTranslation`. This file shows:

* `finalPaperBatchFourierCoeff_eq_paperSplitRowFourierCoeff` and
  `finalPaperBatchFourierCoeff_eq_of_rowSpace_eq`: a final batch coefficient is a split-row
  coefficient at the corresponding static assignment, and it depends on its row only through the
  row space;
* `dualFrequencyAction_k1Map_paperRoleTranslatedSource_first`: the effect of the translation on
  the first-row live target is a translation by one fixed frequency `firstResidualLiveShift`;
* `avg_avg_finalPaperSplitRowFourierCoeff_firstResidualShift_sq_eq_of_shift_zero`: if this
  frequency vanishes, the averaged first-row square is unchanged when the translation is removed.

The shift is not shown to vanish, and the identification of the first term,
`MainTheorem.Eq30.finalFirstThirdBatchMass_eq_finalFirstThirdTradedRoleMass`, instead moves the
shift onto the third-row (`M₃`) factor by reindexing the shared eq. (29) roles `(W, Y, D)` in
the role sum.

The second term `Term₂` of equation (30) is used in the final coordinates, as
`MainTheorem.Eq30.finalFourthSecondBatchMass`. Identifying it with
`MainTheorem.Eq30.fourthSecondBatchMass` would need the second-row (`M₂`) and fourth-row (`M₄`)
squares to be pointwise independent of the batch of `u_{Γ̄}` coordinates. For the second row this
holds (`paperRoleSecondSquare_gammaBar_independent`); for the fourth row, passing from a general
`u_{Γ̄}` assignment to `0` is available only as an inequality, obtained by a shear of the whole
role sum.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- A final batch coefficient is the split-row coefficient `paperSplitRowFourierCoeff` at the
static assignment `semanticStaticOfFinalBatches` determined by the batches (true by `rfl`). -/
theorem MainTheorem.Eq30.finalPaperBatchFourierCoeff_eq_paperSplitRowFourierCoeff
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (row : Fin 4) (frequency : data.source.simultaneousLiveIndex → V)
    (psiValues : MainTheorem.Eq30.FinalStaticPsi data V) :
    MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F rows outer
        gammaBarValues deltaP deltaQ row frequency psiValues =
      MainTheorem.Eq30.paperSplitRowFourierCoeff data B F rows row
        (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
          gammaBarValues psiValues deltaP deltaQ)
        frequency := rfl

/-- A final batch coefficient is unchanged when its row is replaced by a map with the same row
space; the final-coordinate form of `MainTheorem.Eq30.paperBatchFourierCoeff_eq_of_rowSpace_eq`,
obtained from `paperSplitRowFourierCoeff_eq_of_rowSpace_eq`. -/
theorem MainTheorem.Eq30.finalPaperBatchFourierCoeff_eq_of_rowSpace_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (hF : BasisInvariant F)
    (rows rows' :
      Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4) (hrow : (rows s).rowSpace = (rows' s).rowSpace)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (frequency : data.source.simultaneousLiveIndex → V)
    (psiValues : MainTheorem.Eq30.FinalStaticPsi data V) :
    MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F rows outer
        gammaBarValues deltaP deltaQ s frequency psiValues =
      MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F rows' outer
        gammaBarValues deltaP deltaQ s frequency psiValues :=
  MainTheorem.Eq30.paperSplitRowFourierCoeff_eq_of_rowSpace_eq
    data B F hF rows rows' s hrow
    (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
      gammaBarValues psiValues deltaP deltaQ)
    frequency

/-- **The `K₁` residual live shift.** The fixed `simultaneousLiveIndex` frequency by which the
residual translation `Eq29.residualTranslation` moves the first-row target: the image under
`dualFrequencyAction (Basis26.FirstRow.k1Map data)` of the `K₁` component `Eq29.residualShift1`
of the residual shift, evaluated at the `K₄` source of `paper` (the inputs of `λ₄`). It depends
on `paper` only through `(kSourceFourOfProduct paper).2.2.2`. -/
noncomputable def MainTheorem.Eq30.firstResidualLiveShift
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    data.source.simultaneousLiveIndex → V :=
  dualFrequencyAction (Basis26.FirstRow.k1Map data)
    (dualFrequencyAction
      (Eq29.residualShift1 data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count
        (MainTheorem.Eq30.fourthK4ResidualAfterThirdShear data hnormal))
      (Eq29.PaperFrequency.kSourceFourOfProduct paper).2.2.2)

/-- **The `K₁` residual shift is one live translation.** The first-row live target read from the
translated source is the first-row live target read from the untranslated source, plus
`firstResidualLiveShift`. This is additivity of `dualFrequencyAction` applied to
`Eq29.residualTranslation_apply`. -/
theorem MainTheorem.Eq30.dualFrequencyAction_k1Map_paperRoleTranslatedSource_first
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    dualFrequencyAction (Basis26.FirstRow.k1Map data)
        (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal paper).1 =
      dualFrequencyAction (Basis26.FirstRow.k1Map data)
          (Eq29.PaperFrequency.kSourceFourOfProduct paper).1 +
        MainTheorem.Eq30.firstResidualLiveShift data hnormal paper := by
  unfold MainTheorem.Eq30.paperRoleTranslatedSource
    MainTheorem.Eq30.firstResidualLiveShift
  rw [Eq29.residualTranslation_apply]
  exact MainTheorem.Eq30.dualFrequencyAction_add (Basis26.FirstRow.k1Map data)
    _ _

/-- If `firstResidualLiveShift data hnormal paper = 0`, then the first-row square, averaged over
the `Γ̄` and `Δ_{[2:m]}` batches, is unchanged when the residual translation is removed from the
source. The two live targets are then equal, so the averages agree term by term. -/
theorem MainTheorem.Eq30.avg_avg_finalPaperSplitRowFourierCoeff_firstResidualShift_sq_eq_of_shift_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count)
    (hshift : MainTheorem.Eq30.firstResidualLiveShift data hnormal paper = 0) :
    Probability.avg (fun gammaBarValues :
        MainTheorem.Eq30.FinalStaticGammaBar data V =>
      Probability.avg (fun deltaP : MainTheorem.Eq30.FinalStaticDelta data V =>
        MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
            (data.paperRows hnormal) 0
            (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
              gammaBarValues 0 deltaP 0)
            (dualFrequencyAction (Basis26.FirstRow.k1Map data)
              (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal paper).1)
          ^ 2)) =
      Probability.avg (fun gammaBarValues :
          MainTheorem.Eq30.FinalStaticGammaBar data V =>
        Probability.avg (fun deltaP : MainTheorem.Eq30.FinalStaticDelta data V =>
          MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
              (data.paperRows hnormal) 0
              (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
                gammaBarValues 0 deltaP 0)
              (dualFrequencyAction (Basis26.FirstRow.k1Map data)
                (Eq29.PaperFrequency.kSourceFourOfProduct paper).1)
            ^ 2)) := by
  rw [MainTheorem.Eq30.dualFrequencyAction_k1Map_paperRoleTranslatedSource_first
    data hnormal paper, hshift, add_zero]

/-! ### Remark: the shift is needed in the hypothesis

For general `F` the hypothesis `firstResidualLiveShift data hnormal paper = 0` cannot be dropped
from `avg_avg_finalPaperSplitRowFourierCoeff_firstResidualShift_sq_eq_of_shift_zero`:

* For `PairingOrthogonal B`, `paperSplitRowFourierCoeff data B F rows 0 static t`
  is the fiber sum `∑_{f : liveMap₀ f = t} zoom f · χ_B(σ f, static)`
  (`MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber`), where
  `zoom f = fourierCoeff B (theorem213ZoomLevelTable F idx) f`,
  `σ = MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 0` and
  `liveMap₀ = MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 0`; both maps are additive.
* The fiber over `t` is a coset `f_t + K` with `K = ker liveMap₀`, and over `F2`,
  `σ (f_t + k) + σ (f_t + k') = σ (k + k')`. Averaging the square over the `Γ̄` and
  `Δ_{[2:m]}` batches gives
  `E[coeff (static γ̄ Δ) t ^ 2] = ∑_{k,k' ∈ K} G (k + k') · zoom (f_t+k) · zoom (f_t+k')`
  with `G` independent of `t` and `G 0 = 1`.
* `theorem213ZoomLevelTable F idx` can be an arbitrary function and, for orthogonal `B`,
  `fourierCoeff B` is invertible, so `zoom` can be concentrated at a single frequency `p`. Then
  the average at `t = liveMap₀ p` is `1` and at every other `t` it is `0`, so the two sides
  differ whenever the two live targets differ. No average over static assignments identifies two
  different live frequencies, which is why the fourth-row clearing
  `avg_qDelta_avg_psi_paperFourthBatchFourierCoeff_sq_eq_clear_pDelta`, which clears a static
  assignment, has no first-row analogue here.

Since `Basis26.FirstRow.k1Map` is injective (`Basis26.FirstRow.k1Map_injective`), the live shift
vanishes iff the `K₁` source shift does. By `MainTheorem.Eq30.firstResidualSourceShift_apply` the
latter is the fourth-row residual read at `eq29ClearedK1Target ·` (`Basis26.Source.a4YCorrection`
is the zero map). `MainTheorem.Eq30.fourthSigmaMap_k4_head_eq_zero` shows that it vanishes at the
head pivots `A₁,A₂,A₃,A₄,Z₅,Y₆` (live coordinates of pivots of the first six Lemma A.2 blocks,
`A₁ = a_{Σ₁}`, …, `Y₆ = y_{Φ₆}`), but the `K₁` targets are `Y₁,Y₂,Y₅,Y₆,P₀,P₀'',P₁`, of which only
`Y₆` is a head pivot. On `Y₁,Y₂,Y₅` what remains is `Basis26.FourthRow.a2SigmaYTail`, the `σ(B)`
term displayed in `V₁` of eq. (29), which `Eq29.residualTranslation` is there to absorb. (The
corresponding third-row statement `paperRoleTranslatedSource_third_eq` holds unconditionally,
because all `K₃` targets are `A` pivots.)
-/

end Grassmann.Pseudorandom
