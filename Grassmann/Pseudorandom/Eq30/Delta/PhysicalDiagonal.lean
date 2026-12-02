import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.Pseudorandom.Eq30.Psi.StaticAverageCauchy
import Grassmann.Pseudorandom.Eq30.Physical.DeltaCauchy

/-!
# Support-preserving private-Delta step in equation (30)

This is the private-Delta Cauchy--Schwarz step on the four-frequency
post-`Psi7b` diagonal.  The fourth frequency and the zero-sum constraint stay
explicit, exactly as in the displayed proof of equation (30).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

universe v

/-- The four physical square roots after private-Delta Cauchy--Schwarz,
retaining the Fourier zero-sum constraint. -/
noncomputable def MainTheorem.Eq30.postDeltaDiagonalTerm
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
    (firstFrequency secondFrequency thirdFrequency fourthFrequency :
      data.source.simultaneousLiveIndex → V) : ℝ :=
  Real.sqrt (MainTheorem.Eq30.firstPhysicalSquareMass
      data hnormal B F outer gammaBarValues firstFrequency) *
    Real.sqrt (MainTheorem.Eq30.secondPhysicalSquareMass
      data hnormal B F outer gammaBarValues secondFrequency) *
    Real.sqrt (MainTheorem.Eq30.thirdPhysicalSquareMass
      data hnormal B F outer gammaBarValues thirdFrequency) *
    Real.sqrt (MainTheorem.Eq30.fourthPhysicalSquareMass
      data hnormal B F outer gammaBarValues fourthFrequency) *
    if ∀ live,
        firstFrequency live + secondFrequency live + thirdFrequency live +
          fourthFrequency live = 0 then 1 else 0

/-- The physical private-Delta Cauchy--Schwarz inequality before eliminating
the determined fourth frequency. -/
theorem MainTheorem.Eq30.avg_psiCauchyDiagonalTerm_le_postDeltaDiagonal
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
    (firstFrequency secondFrequency thirdFrequency fourthFrequency :
      data.source.simultaneousLiveIndex → V) :
    Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
      Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
        MainTheorem.Eq30.psiCauchyDiagonalTerm data B F
          (data.paperRows hnormal) outer gammaBarValues deltaP deltaQ
          firstFrequency secondFrequency thirdFrequency fourthFrequency)) ≤
      MainTheorem.Eq30.postDeltaDiagonalTerm data hnormal B F outer
        gammaBarValues firstFrequency secondFrequency thirdFrequency
        fourthFrequency := by
  classical
  let first := fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
    MainTheorem.Eq30.paperBatchFourierCoeff data B F
      (data.paperRows hnormal) outer gammaBarValues deltaP 0
      0 firstFrequency 0
  let second := fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
    Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      MainTheorem.Eq30.paperBatchFourierCoeff data B F
        (data.paperRows hnormal) outer gammaBarValues 0 deltaQ
        1 secondFrequency psiValues ^ 2)
  let third := fun delta : MainTheorem.Eq30.StaticDelta data V =>
    MainTheorem.Eq30.paperBatchFourierCoeff data B F
      (data.paperRows hnormal) outer gammaBarValues 0 delta
      2 thirdFrequency 0
  let fourth := fun
      (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) =>
    Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      MainTheorem.Eq30.paperBatchFourierCoeff data B F
        (data.paperRows hnormal) outer gammaBarValues deltaP deltaQ
        3 fourthFrequency psiValues ^ 2)
  have hfirst
      (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      MainTheorem.Eq30.paperBatchFourierCoeff data B F
          (data.paperRows hnormal) outer gammaBarValues deltaP deltaQ
          0 firstFrequency 0 =
        first deltaP := by
    exact MainTheorem.Eq30.firstBatchCoeff_qDelta_independent
      data hnormal B hB F (data.paperRows hnormal) (fun _ => rfl)
      outer gammaBarValues 0 deltaP deltaQ 0 firstFrequency
  have hsecond
      (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        MainTheorem.Eq30.paperBatchFourierCoeff data B F
          (data.paperRows hnormal) outer gammaBarValues deltaP deltaQ
          1 secondFrequency psiValues ^ 2) =
        second deltaQ := by
    apply congrArg Probability.avg
    funext psiValues
    rw [MainTheorem.Eq30.secondBatchCoeff_pDelta_independent
      data hnormal B hB F (data.paperRows hnormal) (fun _ => rfl)
      outer gammaBarValues psiValues deltaP 0 deltaQ secondFrequency]
  have hthird
      (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      MainTheorem.Eq30.paperBatchFourierCoeff data B F
          (data.paperRows hnormal) outer gammaBarValues deltaP deltaQ
          2 thirdFrequency 0 =
        third (deltaP + deltaQ) := by
    exact MainTheorem.Eq30.thirdBatchCoeff_delta_sum
      data hnormal B hB F (data.paperRows hnormal) (fun _ => rfl)
      outer gammaBarValues 0 deltaP deltaQ thirdFrequency
  have hfourthAvg (deltaP : MainTheorem.Eq30.StaticDelta data V) :
      Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
        fourth deltaP deltaQ) =
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          fourth 0 deltaQ) := by
    exact
      MainTheorem.Eq30.avg_qDelta_avg_psi_fourthBatchCoeff_sq_eq_clear_pDelta
        data hnormal B hB F outer gammaBarValues deltaP fourthFrequency
  have hsecondNonneg
      (deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      0 ≤ second deltaQ :=
    Probability.avg_nonneg fun _ => sq_nonneg _
  have hfourthNonneg
      (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      0 ≤ fourth deltaP deltaQ :=
    Probability.avg_nonneg fun _ => sq_nonneg _
  let support :=
    ∀ live,
      firstFrequency live + secondFrequency live + thirdFrequency live +
        fourthFrequency live = 0
  by_cases hs : support
  · unfold MainTheorem.Eq30.psiCauchyDiagonalTerm
      MainTheorem.Eq30.postDeltaDiagonalTerm
    rw [ite_eq_left hs]
    simp only [mul_one]
    simp_rw [hfirst, hsecond, hthird]
    calc
      Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            |first deltaP| * Real.sqrt (second deltaQ) *
              |third (deltaP + deltaQ)| *
                Real.sqrt (fourth deltaP deltaQ))) =
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
              |first deltaP| * Real.sqrt (second deltaQ) *
                |third (deltaP + deltaQ)| *
                  Real.sqrt (fourth deltaP deltaQ))) := Probability.avg_avg_comm _
      _ ≤ Real.sqrt (Probability.avg (fun deltaP => first deltaP ^ 2)) *
            Real.sqrt (Probability.avg second) *
            Real.sqrt (Probability.avg (fun delta => third delta ^ 2)) *
            Real.sqrt (Probability.avg (fun deltaQ => fourth 0 deltaQ)) :=
        avg_add_four_sqrt_fiber_le_sqrt_avgs first third second fourth
          hsecondNonneg hfourthNonneg hfourthAvg
      _ = _ := rfl
  · unfold MainTheorem.Eq30.psiCauchyDiagonalTerm
      MainTheorem.Eq30.postDeltaDiagonalTerm
    rw [ite_eq_right hs]
    simp only [mul_zero]
    rw [Probability.avg_const, Probability.avg_const]

/-- The complete support-preserving four-frequency mass after private-Delta
Cauchy--Schwarz. -/
noncomputable def MainTheorem.Eq30.postDeltaDiagonalMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ :=
  Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
    Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
      ∑ fourthFrequency : data.source.simultaneousLiveIndex → V,
        ∑ thirdFrequency : data.source.simultaneousLiveIndex → V,
          ∑ secondFrequency : data.source.simultaneousLiveIndex → V,
            ∑ firstFrequency : data.source.simultaneousLiveIndex → V,
              MainTheorem.Eq30.postDeltaDiagonalTerm data hnormal B F outer
                gammaBarValues firstFrequency secondFrequency thirdFrequency
                fourthFrequency))

/-- Finite Fubini lifts the support-preserving private-Delta inequality through
the complete post-`Psi7b` diagonal. -/
theorem MainTheorem.Eq30.postPsiDiagonalMass_le_postDeltaDiagonalMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.postPsiDiagonalMass data B F
        (data.paperRows hnormal) ≤
      MainTheorem.Eq30.postDeltaDiagonalMass data hnormal B F := by
  classical
  unfold MainTheorem.Eq30.postPsiDiagonalMass
    MainTheorem.Eq30.postDeltaDiagonalMass
  apply Probability.avg_le_avg
  intro outer
  apply Probability.avg_le_avg
  intro gammaBarValues
  simp_rw [Probability.avg_sum_comm]
  apply Finset.sum_le_sum
  intro fourthFrequency _
  apply Finset.sum_le_sum
  intro thirdFrequency _
  apply Finset.sum_le_sum
  intro secondFrequency _
  apply Finset.sum_le_sum
  intro firstFrequency _
  exact MainTheorem.Eq30.avg_psiCauchyDiagonalTerm_le_postDeltaDiagonal
    data hnormal B hB F outer gammaBarValues firstFrequency secondFrequency
      thirdFrequency fourthFrequency

end Grassmann.Pseudorandom
