import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.Pseudorandom.Eq30.Physical.CleanFrequencySum

/-!
# Summed physical mass after the private-Delta step

Finite Fubini moves the private P/Q averages through the three independent
live-frequency sums and applies the physical private-Delta inequality to each
frequency triple.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

universe v

/-- The summed physical square-root mass after private-Delta
Cauchy--Schwarz. -/
noncomputable def MainTheorem.Eq30.postDeltaThreeFrequencyMass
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
      ∑ frequency3 : data.source.simultaneousLiveIndex → V,
        ∑ frequency2 : data.source.simultaneousLiveIndex → V,
          ∑ frequency1 : data.source.simultaneousLiveIndex → V,
            MainTheorem.Eq30.postDeltaThreeFrequencyTerm data hnormal B F outer
              gammaBarValues frequency1 frequency2 frequency3))

/-- The complete physical post-`Psi7b` mass is bounded by the summed
post-Delta mass. -/
theorem MainTheorem.Eq30.postPsiThreeFrequencyMass_le_postDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.postPsiThreeFrequencyMass data B F
        (data.paperRows hnormal) ≤
      MainTheorem.Eq30.postDeltaThreeFrequencyMass data hnormal B F := by
  classical
  unfold MainTheorem.Eq30.postPsiThreeFrequencyMass
    MainTheorem.Eq30.postDeltaThreeFrequencyMass
  apply Probability.avg_le_avg
  intro outer
  apply Probability.avg_le_avg
  intro gammaBarValues
  simp_rw [Probability.avg_sum_comm]
  apply Finset.sum_le_sum
  intro frequency3 _
  apply Finset.sum_le_sum
  intro frequency2 _
  apply Finset.sum_le_sum
  intro frequency1 _
  exact MainTheorem.Eq30.avg_postPsiThreeFrequencyTerm_le_postDelta
    data hnormal B hB F outer gammaBarValues
    frequency1 frequency2 frequency3

/-- The complete post-Delta mass is exactly its clean K1/K2/K3
source-frequency presentation. -/
theorem MainTheorem.Eq30.postDeltaThreeFrequencyMass_eq_clean
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.postDeltaThreeFrequencyMass data hnormal B F =
      Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
          MainTheorem.Eq30.cleanPostDeltaFrequencySum
            data hnormal B F outer gammaBarValues)) := by
  unfold MainTheorem.Eq30.postDeltaThreeFrequencyMass
  apply congrArg Probability.avg
  funext outer
  apply congrArg Probability.avg
  funext gammaBarValues
  exact MainTheorem.Eq30.sum_postDeltaThreeFrequencyTerm_eq_clean
    data hnormal B hB F outer gammaBarValues

end Grassmann.Pseudorandom
