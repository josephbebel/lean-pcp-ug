import Grassmann.Pseudorandom.Eq30.Final.PrivateReadout
import Grassmann.Pseudorandom.Eq30.StaticBatch.TransportLinear

/-!
# The `GammaBar` static frequency in the final Step-3 coordinates

Part of the proof of equation (30) (§7) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). The pure-left variables `u` split as `u_Γ`
(the pivots of the family `A₁₂ = {u_i + σ(v,w) : i ∈ Γ}` of basis (19)) and `u_{Γ̄}`
(`GammaBar`, the rest); a static frequency's `GammaBar` component is its part on `u_{Γ̄}`.
Step 3 of §5.5, which moves part of `Span(A₁₁)` into `A₁₂` and so enlarges `Γ`, replaces this
*semantic* (pre-Step-3) split `(Gamma, GammaBar)` by the adapted split
`(finalGamma, finalGammaBar)` (`FinePartition.A11.FinalPureLeftBasis`). This change is not a
permutation of indices: it is the dual action of the linear change of coordinates
`Basis26.NormalForm.finalToSemanticPureLeftCoordinateEquiv` on the pure-left coefficient space.
So there is no final `GammaBar` static index in the sense of `Basis26.Source.gammaBarStaticIndex`;
instead this file transports static frequencies to the final coordinates.

## Main definitions and results

* `MainTheorem.Eq30.finalGammaBarStaticFrequency`: the final `GammaBar` component of a static
  frequency, obtained by restricting the frequency to the semantic pure-left static coordinates
  (`semanticPureLeftStaticIndex`) and applying the dual of the Step-3 coordinate change.
* `MainTheorem.Eq30.hCharacter_semanticStaticOfFinalBatches_zero_gammaBar`: a static assignment
  supported on the final `GammaBar` batch pairs with a static frequency through that transport.
  This is the character form of `finalGammaBarStaticPairing_eq_pureLeftReadout`.
* `MainTheorem.Eq30.hCharacter_finalGammaBar_factor`: the final-coordinate analogue of
  `MainTheorem.Eq30.fourthRowCharacter_gammaBar_factor`. The static character factors as the
  character of the final `GammaBar` batch times the character of the assignment with that batch
  set to zero. It concerns static assignments only, so it holds for every row.
* `MainTheorem.Eq30.paperRowSourceAmplitude_finalGammaBar_factor`: the same factorization for
  the source amplitude of any row.

The splitting off of the `GammaBar` batch uses the additivity
`MainTheorem.Eq30.semanticStaticOfFinalBatches_add`, and the pure-left transport uses
`semanticStaticOfFinalBatches_zero_eq_pureLeftAction`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The semantic pure-left (`Gamma ⊕ GammaBar`) part of a semantic static
frequency. -/
def MainTheorem.Eq30.semanticPureLeftStaticFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (staticFrequency : data.source.simultaneousStaticIndex A → V) :
    (Fin (FinePartition.FourthRowRank.fourthGamma A data.hPairDis) ⊕
        Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)) → V :=
  fun i => staticFrequency (semanticPureLeftStaticIndex data i)

/-- The pure-left part of a static frequency in the final Step-3 coordinates: the dual action of
the Step-3 coefficient change `finalToSemanticPureLeftCoordinateEquiv.symm` on
`semanticPureLeftStaticFrequency`. On assignments the same change acts by
`Basis26.NormalForm.semanticPureLeftAssignmentEquivFinal`. -/
def MainTheorem.Eq30.finalPureLeftStaticFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (staticFrequency : data.source.simultaneousStaticIndex A → V) :
    (Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
          A data.source.finePartition) ⊕
        Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
          A data.source.finePartition)) → V :=
  dualFrequencyAction
    data.finalToSemanticPureLeftCoordinateEquiv.symm.toLinearMap
    (MainTheorem.Eq30.semanticPureLeftStaticFrequency data staticFrequency)

/-- The final `GammaBar` static frequency: the `finalGammaBar` component of
`finalPureLeftStaticFrequency`. It is the counterpart, after Step 3, of
`Basis26.Source.fourthGammaBarFrequency` for the semantic `GammaBar` block. It is defined on
static frequencies rather than on source frequencies of one row, since the Step-3 change is a
change of static coordinates; this makes the factorization lemmas below hold for every row. -/
def MainTheorem.Eq30.finalGammaBarStaticFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (staticFrequency : data.source.simultaneousStaticIndex A → V) :
    Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
      A data.source.finePartition) → V :=
  fun g =>
    MainTheorem.Eq30.finalPureLeftStaticFrequency data staticFrequency
      (Sum.inr g)

/-- A tuple character at the zero assignment is one. -/
theorem hCharacter_zero_assignment {ι : Type*} {V : Type v} [Fintype ι]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (T : ι → V) :
    hCharacter B T (0 : HVertex ι V) = 1 := by
  classical
  unfold hCharacter walsh
  simp

/-- Restricting a static frequency along `semanticPureLeftStaticIndex` is the
dual action of `semanticPureLeftStaticRestriction`. -/
theorem MainTheorem.Eq30.dualFrequencyAction_semanticPureLeftStaticRestriction
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (staticFrequency : data.source.simultaneousStaticIndex A → V) :
    dualFrequencyAction (semanticPureLeftStaticRestriction data)
        staticFrequency =
      MainTheorem.Eq30.semanticPureLeftStaticFrequency data staticFrequency := by
  classical
  funext i
  unfold semanticPureLeftStaticRestriction
    MainTheorem.Eq30.semanticPureLeftStaticFrequency
  exact dualFrequencyAction_funLeft_apply _ staticFrequency i

/-- A static assignment assembled from the final `GammaBar` batch alone (all other batches zero)
pairs with an arbitrary static frequency through `finalGammaBarStaticFrequency`. This is the
character form of `finalGammaBarStaticPairing_eq_pureLeftReadout`. -/
theorem MainTheorem.Eq30.hCharacter_semanticStaticOfFinalBatches_zero_gammaBar
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V)
    (staticFrequency : data.source.simultaneousStaticIndex A → V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V) :
    hCharacter B staticFrequency
        (MainTheorem.Eq30.semanticStaticOfFinalBatches data V 0
          gammaBarValues 0 0 0) =
      hCharacter B
        (MainTheorem.Eq30.finalGammaBarStaticFrequency data staticFrequency)
        gammaBarValues := by
  classical
  rw [semanticStaticOfFinalBatches_zero_eq_pureLeftAction,
    hCharacter_tupleLinearMapAction,
    MainTheorem.Eq30.dualFrequencyAction_semanticPureLeftStaticRestriction]
  have hact :
      (data.semanticPureLeftAssignmentEquivFinal V).symm
          (Sum.elim 0 gammaBarValues) =
        tupleLinearMapAction
          data.finalToSemanticPureLeftCoordinateEquiv.symm.toLinearMap
          (Sum.elim 0 gammaBarValues) := rfl
  rw [hact, hCharacter_tupleLinearMapAction]
  change hCharacter B
      (MainTheorem.Eq30.finalPureLeftStaticFrequency data staticFrequency)
      (Sum.elim (0 : HVertex (Fin
        (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
          A data.source.finePartition)) V) gammaBarValues) = _
  rw [hCharacter_sumElim, hCharacter_zero_assignment, one_mul]
  rfl

/-- A final-coordinate static assignment is the sum of the assignment with the `GammaBar` batch
set to zero and the assignment carrying only the `GammaBar` batch. -/
theorem MainTheorem.Eq30.semanticStaticOfFinalBatches_gammaBar_split
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
        gammaBarValues psiValues deltaP deltaQ =
      MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer 0
          psiValues deltaP deltaQ +
        MainTheorem.Eq30.semanticStaticOfFinalBatches data V 0
          gammaBarValues 0 0 0 := by
  rw [← MainTheorem.Eq30.semanticStaticOfFinalBatches_add data V
    outer 0 0 gammaBarValues psiValues 0 deltaP 0 deltaQ 0]
  simp

/-- The static character of a final-coordinate static assignment factors as the character of
`finalGammaBarStaticFrequency` on the `GammaBar` batch times the character of the assignment with
that batch set to zero. This is the final-coordinate analogue of
`MainTheorem.Eq30.fourthRowCharacter_gammaBar_factor`; it concerns static assignments only, so
it holds for every row. -/
theorem MainTheorem.Eq30.hCharacter_finalGammaBar_factor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V)
    (staticFrequency : data.source.simultaneousStaticIndex A → V)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V) :
    hCharacter B staticFrequency
        (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
          gammaBarValues psiValues deltaP deltaQ) =
      hCharacter B
          (MainTheorem.Eq30.finalGammaBarStaticFrequency data staticFrequency)
          gammaBarValues *
        hCharacter B staticFrequency
          (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer 0
            psiValues deltaP deltaQ) := by
  classical
  rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_gammaBar_split data
    outer gammaBarValues psiValues deltaP deltaQ]
  change hCharacter B staticFrequency
      (fun static =>
        MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer 0
          psiValues deltaP deltaQ static +
        MainTheorem.Eq30.semanticStaticOfFinalBatches data V 0
          gammaBarValues 0 0 0 static) = _
  rw [hCharacter_add_right,
    MainTheorem.Eq30.hCharacter_semanticStaticOfFinalBatches_zero_gammaBar]
  ring

/-- For every row `s`, the source amplitude at a final-coordinate static assignment factors as the
character of the final `GammaBar` static frequency of the source on the `GammaBar` batch times
the amplitude with that batch set to zero. -/
theorem MainTheorem.Eq30.paperRowSourceAmplitude_finalGammaBar_factor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (frequency : Fin idx.1 → V) :
    MainTheorem.Eq30.paperRowSourceAmplitude data B F rows s
        (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
          gammaBarValues psiValues deltaP deltaQ) frequency =
      hCharacter B
          (MainTheorem.Eq30.finalGammaBarStaticFrequency data
            (MainTheorem.Eq30.paperRowSourceStaticFrequency data rows s
              frequency))
          gammaBarValues *
        MainTheorem.Eq30.paperRowSourceAmplitude data B F rows s
          (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer 0
            psiValues deltaP deltaQ) frequency := by
  unfold MainTheorem.Eq30.paperRowSourceAmplitude
  rw [MainTheorem.Eq30.hCharacter_finalGammaBar_factor data B
    (MainTheorem.Eq30.paperRowSourceStaticFrequency data rows s frequency)
    outer gammaBarValues psiValues deltaP deltaQ]
  ring

end Grassmann.Pseudorandom
