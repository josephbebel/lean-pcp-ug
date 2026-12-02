import Grassmann.Pseudorandom.Eq30.Delta.FiberInvariantPairCauchy
import Grassmann.Pseudorandom.Eq30.FourthSquare.Translation
import Grassmann.Pseudorandom.Eq30.Physical.DeltaDependence
import Grassmann.Pseudorandom.Eq30.Physical.PsiCauchy

/-!
# Cauchy–Schwarz over the private `Δ` variables in equation (30)

Part of the proof of equation (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). This file applies one Cauchy–Schwarz
inequality, over the private-`Δ` values `P` and `Q` (the static batches `p_{Δ_{[2:m]}}` and
`q_{Δ_{[2:m]}}`), to the coefficients obtained after the `Psi7b` step (Cauchy–Schwarz over the
`z_{Ψ₇b}` coordinates of `A₇b`), for one triple of frequencies on the live index of basis (26).
`M₁` depends on `P`, `M₂` on `Q`, `M₃` on `P + Q`, and the joint `Q`/`Psi7b` square mass of `M₄`
does not depend on `P`. The `outer` and `GammaBar` (`u_{Γ̄}`) static coordinates stay fixed.
The result, `MainTheorem.Eq30.avg_postPsiThreeFrequencyTerm_le_postDelta`, bounds the `P`/`Q`
average by the product of the four square roots of equation (30).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The `M₁` square mass: the average over the private-`P` values of the squared `M₁` coefficient,
at fixed outer and `GammaBar` values and a fixed live frequency. -/
noncomputable def MainTheorem.Eq30.firstPhysicalSquareMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (frequency : data.source.simultaneousLiveIndex → V) : ℝ :=
  Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
    MainTheorem.Eq30.paperBatchFourierCoeff data B F
      (data.paperRows hnormal) outer gammaBarValues deltaP 0
      0 frequency 0 ^ 2)

/-- The `M₂` square mass: the average over the private-`Q` and `Psi7b` values of the squared `M₂`
coefficient. -/
noncomputable def MainTheorem.Eq30.secondPhysicalSquareMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (frequency : data.source.simultaneousLiveIndex → V) : ℝ :=
  Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
    Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      MainTheorem.Eq30.paperBatchFourierCoeff data B F
        (data.paperRows hnormal) outer gammaBarValues 0 deltaQ
        1 frequency psiValues ^ 2))

/-- The `M₃` square mass: the average over one private-`Δ` batch (in the `Q` slot, with `P = 0`)
of the squared `M₃` coefficient. Since `M₃` depends on `P` and `Q` only through `P + Q`
(`MainTheorem.Eq30.thirdBatchCoeff_delta_sum`), this is also its average over both batches. -/
noncomputable def MainTheorem.Eq30.thirdPhysicalSquareMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (frequency : data.source.simultaneousLiveIndex → V) : ℝ :=
  Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
    MainTheorem.Eq30.paperBatchFourierCoeff data B F
      (data.paperRows hnormal) outer gammaBarValues 0 delta
      2 frequency 0 ^ 2)

/-- The `M₄` square mass: the average over the private-`Q` and `Psi7b` values of the squared `M₄`
coefficient. -/
noncomputable def MainTheorem.Eq30.fourthPhysicalSquareMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (frequency : data.source.simultaneousLiveIndex → V) : ℝ :=
  Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
    Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      MainTheorem.Eq30.paperBatchFourierCoeff data B F
        (data.paperRows hnormal) outer gammaBarValues 0 deltaQ
        3 frequency psiValues ^ 2))

/-- The product of the square roots of the four square masses for live frequencies
`frequency1, frequency2, frequency3`, the fourth row being taken at their sum. -/
noncomputable def MainTheorem.Eq30.postDeltaThreeFrequencyTerm
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (frequency1 frequency2 frequency3 :
      data.source.simultaneousLiveIndex → V) : ℝ :=
  let frequency4 := frequency1 + frequency2 + frequency3
  Real.sqrt (MainTheorem.Eq30.firstPhysicalSquareMass
      data hnormal B F outer gammaBarValues frequency1) *
    Real.sqrt (MainTheorem.Eq30.secondPhysicalSquareMass
      data hnormal B F outer gammaBarValues frequency2) *
    Real.sqrt (MainTheorem.Eq30.thirdPhysicalSquareMass
      data hnormal B F outer gammaBarValues frequency3) *
    Real.sqrt (MainTheorem.Eq30.fourthPhysicalSquareMass
      data hnormal B F outer gammaBarValues frequency4)

/-- The average over the private-`P` and private-`Q` values of `postPsiThreeFrequencyTerm` is at
most `postDeltaThreeFrequencyTerm`, the product of the four square roots of equation (30). -/
theorem MainTheorem.Eq30.avg_postPsiThreeFrequencyTerm_le_postDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (frequency1 frequency2 frequency3 :
      data.source.simultaneousLiveIndex → V) :
    Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
      Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
        MainTheorem.Eq30.postPsiThreeFrequencyTerm data B F
          (data.paperRows hnormal) outer gammaBarValues deltaP deltaQ
          frequency1 frequency2 frequency3)) ≤
      MainTheorem.Eq30.postDeltaThreeFrequencyTerm data hnormal B F outer
        gammaBarValues frequency1 frequency2 frequency3 := by
  classical
  let frequency4 := frequency1 + frequency2 + frequency3
  let first := fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
    MainTheorem.Eq30.paperBatchFourierCoeff data B F
      (data.paperRows hnormal) outer gammaBarValues deltaP 0
      0 frequency1 0
  let second := fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
    Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      MainTheorem.Eq30.paperBatchFourierCoeff data B F
        (data.paperRows hnormal) outer gammaBarValues 0 deltaQ
        1 frequency2 psiValues ^ 2)
  let third := fun delta : MainTheorem.Eq30.StaticDelta data V =>
    MainTheorem.Eq30.paperBatchFourierCoeff data B F
      (data.paperRows hnormal) outer gammaBarValues 0 delta
      2 frequency3 0
  let fourth := fun
      (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) =>
    Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      MainTheorem.Eq30.paperBatchFourierCoeff data B F
        (data.paperRows hnormal) outer gammaBarValues deltaP deltaQ
        3 frequency4 psiValues ^ 2)
  have hfirst
      (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      MainTheorem.Eq30.paperBatchFourierCoeff data B F
          (data.paperRows hnormal) outer gammaBarValues deltaP deltaQ
          0 frequency1 0 =
        first deltaP := by
    exact MainTheorem.Eq30.firstBatchCoeff_qDelta_independent
      data hnormal B hB F (data.paperRows hnormal) (fun _ => rfl)
      outer gammaBarValues 0 deltaP deltaQ 0 frequency1
  have hsecond
      (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        MainTheorem.Eq30.paperBatchFourierCoeff data B F
          (data.paperRows hnormal) outer gammaBarValues deltaP deltaQ
          1 frequency2 psiValues ^ 2) =
        second deltaQ := by
    apply congrArg Probability.avg
    funext psiValues
    rw [MainTheorem.Eq30.secondBatchCoeff_pDelta_independent
      data hnormal B hB F (data.paperRows hnormal) (fun _ => rfl)
      outer gammaBarValues psiValues deltaP 0 deltaQ frequency2]
  have hthird
      (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      MainTheorem.Eq30.paperBatchFourierCoeff data B F
          (data.paperRows hnormal) outer gammaBarValues deltaP deltaQ
          2 frequency3 0 =
        third (deltaP + deltaQ) := by
    exact MainTheorem.Eq30.thirdBatchCoeff_delta_sum
      data hnormal B hB F (data.paperRows hnormal) (fun _ => rfl)
      outer gammaBarValues 0 deltaP deltaQ frequency3
  have hfourthAvg (deltaP : MainTheorem.Eq30.StaticDelta data V) :
      Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
        fourth deltaP deltaQ) =
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          fourth 0 deltaQ) := by
    exact
      MainTheorem.Eq30.avg_qDelta_avg_psi_fourthBatchCoeff_sq_eq_clear_pDelta
        data hnormal B hB F outer gammaBarValues deltaP frequency4
  have hsecondNonneg
      (deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      0 ≤ second deltaQ := by
    exact Probability.avg_nonneg fun _ => sq_nonneg _
  have hfourthNonneg
      (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      0 ≤ fourth deltaP deltaQ := by
    exact Probability.avg_nonneg fun _ => sq_nonneg _
  have hweight
      (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      MainTheorem.Eq30.postPsiThreeFrequencyTerm data B F
          (data.paperRows hnormal) outer gammaBarValues deltaP deltaQ
          frequency1 frequency2 frequency3 =
        |first deltaP| * Real.sqrt (second deltaQ) *
          |third (deltaP + deltaQ)| * Real.sqrt (fourth deltaP deltaQ) := by
    unfold MainTheorem.Eq30.postPsiThreeFrequencyTerm
    dsimp only
    rw [hfirst deltaP deltaQ, hsecond deltaP deltaQ,
      hthird deltaP deltaQ]
  calc
    Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          MainTheorem.Eq30.postPsiThreeFrequencyTerm data B F
            (data.paperRows hnormal) outer gammaBarValues deltaP deltaQ
            frequency1 frequency2 frequency3)) =
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            |first deltaP| * Real.sqrt (second deltaQ) *
              |third (deltaP + deltaQ)| *
                Real.sqrt (fourth deltaP deltaQ))) := by
      rw [Probability.avg_avg_comm]
      apply congrArg Probability.avg
      funext deltaQ
      apply congrArg Probability.avg
      funext deltaP
      exact hweight deltaP deltaQ
    _ ≤ Real.sqrt (Probability.avg (fun deltaP => first deltaP ^ 2)) *
          Real.sqrt (Probability.avg second) *
          Real.sqrt (Probability.avg (fun delta => third delta ^ 2)) *
          Real.sqrt (Probability.avg (fun deltaQ => fourth 0 deltaQ)) :=
      avg_add_four_sqrt_fiber_le_sqrt_avgs first third second fourth
        hsecondNonneg hfourthNonneg hfourthAvg
    _ = MainTheorem.Eq30.postDeltaThreeFrequencyTerm data hnormal B F outer
          gammaBarValues frequency1 frequency2 frequency3 := by
      unfold MainTheorem.Eq30.postDeltaThreeFrequencyTerm
      rfl

end Grassmann.Pseudorandom
