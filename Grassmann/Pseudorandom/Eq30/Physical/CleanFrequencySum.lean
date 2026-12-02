import Grassmann.Pseudorandom.Eq30.Physical.SquareSupport
import Grassmann.Pseudorandom.Eq30.Diagonal.CleanFrequency

/-!
# Reindexing the equation-(30) mass by the clean `K` frequencies

Part of the proof of equation (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). After the private-`Δ` step (Cauchy–Schwarz
over the static batches `p_{Δ_{[2:m]}}`, `q_{Δ_{[2:m]}}`), the bound is a sum of
`postDeltaThreeFrequencyTerm` over three independent frequencies on the live index of basis (26)
(its `K` variables). The terms vanish unless each frequency lies in the range of the
corresponding clean map `k1Map`, `k2Map`, `k3Map` (the `K₁`, `K₂`, `K₃` parts of the first three
rows of (26), with the `σ(·)` terms removed), so the sum is reindexed by the clean `K1`, `K2`,
`K3` frequencies (`MainTheorem.Eq30.sum_postDeltaThreeFrequencyTerm_eq_clean`). The fourth-row
coefficient is still evaluated at the sum of the three live frequencies.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The sum of `postDeltaThreeFrequencyTerm` over clean `K1`, `K2`, `K3` frequencies, each mapped
to the live index of basis (26) by the dual action of `k1Map`, `k2Map`, `k3Map`. -/
noncomputable def MainTheorem.Eq30.cleanPostDeltaFrequencySum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V) : ℝ :=
  ∑ third : MainTheorem.Eq30.ThirdCleanFrequency data V,
    ∑ second : MainTheorem.Eq30.SecondCleanFrequency data V,
      ∑ first : MainTheorem.Eq30.FirstCleanFrequency data V,
        MainTheorem.Eq30.postDeltaThreeFrequencyTerm data hnormal B F outer
          gammaBarValues
          (dualFrequencyAction (Basis26.FirstRow.k1Map data) first)
          (dualFrequencyAction (Basis26.SecondRow.k2Map data) second)
          (dualFrequencyAction (Basis26.ThirdRow.k3Map data) third)

/-- The sum of `postDeltaThreeFrequencyTerm` over three live frequencies equals
`cleanPostDeltaFrequencySum`: off the ranges of the clean maps the first, second or third square
mass vanishes, and the clean maps are injective. -/
theorem MainTheorem.Eq30.sum_postDeltaThreeFrequencyTerm_eq_clean
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V) :
    (∑ frequency3 : data.source.simultaneousLiveIndex → V,
      ∑ frequency2 : data.source.simultaneousLiveIndex → V,
        ∑ frequency1 : data.source.simultaneousLiveIndex → V,
          MainTheorem.Eq30.postDeltaThreeFrequencyTerm data hnormal B F outer
            gammaBarValues frequency1 frequency2 frequency3) =
      MainTheorem.Eq30.cleanPostDeltaFrequencySum
        data hnormal B F outer gammaBarValues := by
  classical
  unfold MainTheorem.Eq30.cleanPostDeltaFrequencySum
  calc
    (∑ frequency3 : data.source.simultaneousLiveIndex → V,
        ∑ frequency2 : data.source.simultaneousLiveIndex → V,
          ∑ frequency1 : data.source.simultaneousLiveIndex → V,
            MainTheorem.Eq30.postDeltaThreeFrequencyTerm data hnormal B F outer
              gammaBarValues frequency1 frequency2 frequency3) =
        ∑ third : MainTheorem.Eq30.ThirdCleanFrequency data V,
          ∑ frequency2 : data.source.simultaneousLiveIndex → V,
            ∑ frequency1 : data.source.simultaneousLiveIndex → V,
              MainTheorem.Eq30.postDeltaThreeFrequencyTerm data hnormal B F outer
                gammaBarValues frequency1 frequency2
                  (dualFrequencyAction
                    (Basis26.ThirdRow.k3Map data) third) := by
      apply MainTheorem.Eq30.sum_eq_sum_comp_of_injective_of_support
        (dualFrequencyAction
          (Basis26.ThirdRow.k3Map data) (V := V))
        (MainTheorem.Eq30.thirdCleanFrequency_injective data hnormal)
      intro target hnonzero
      by_contra hoffRange
      apply hnonzero
      apply Finset.sum_eq_zero
      intro frequency2 _
      apply Finset.sum_eq_zero
      intro frequency1 _
      unfold MainTheorem.Eq30.postDeltaThreeFrequencyTerm
      rw [MainTheorem.Eq30.thirdPhysicalSquareMass_eq_zero_of_offRange
        data hnormal B hB F outer gammaBarValues target hoffRange]
      simp
    _ = ∑ third : MainTheorem.Eq30.ThirdCleanFrequency data V,
          ∑ second : MainTheorem.Eq30.SecondCleanFrequency data V,
            ∑ frequency1 : data.source.simultaneousLiveIndex → V,
              MainTheorem.Eq30.postDeltaThreeFrequencyTerm data hnormal B F outer
                gammaBarValues frequency1
                  (dualFrequencyAction (Basis26.SecondRow.k2Map data) second)
                  (dualFrequencyAction
                    (Basis26.ThirdRow.k3Map data) third) := by
      apply Finset.sum_congr rfl
      intro third _
      apply MainTheorem.Eq30.sum_eq_sum_comp_of_injective_of_support
        (dualFrequencyAction (Basis26.SecondRow.k2Map data) (V := V))
        (MainTheorem.Eq30.secondCleanFrequency_injective data)
      intro target hnonzero
      by_contra hoffRange
      apply hnonzero
      apply Finset.sum_eq_zero
      intro frequency1 _
      unfold MainTheorem.Eq30.postDeltaThreeFrequencyTerm
      rw [MainTheorem.Eq30.secondPhysicalSquareMass_eq_zero_of_offRange
        data hnormal B hB F outer gammaBarValues target hoffRange]
      simp
    _ = ∑ third : MainTheorem.Eq30.ThirdCleanFrequency data V,
          ∑ second : MainTheorem.Eq30.SecondCleanFrequency data V,
            ∑ first : MainTheorem.Eq30.FirstCleanFrequency data V,
              MainTheorem.Eq30.postDeltaThreeFrequencyTerm data hnormal B F outer
                gammaBarValues
                  (dualFrequencyAction (Basis26.FirstRow.k1Map data) first)
                  (dualFrequencyAction (Basis26.SecondRow.k2Map data) second)
                  (dualFrequencyAction
                    (Basis26.ThirdRow.k3Map data) third) := by
      apply Finset.sum_congr rfl
      intro third _
      apply Finset.sum_congr rfl
      intro second _
      apply MainTheorem.Eq30.sum_eq_sum_comp_of_injective_of_support
        (dualFrequencyAction (Basis26.FirstRow.k1Map data) (V := V))
        (MainTheorem.Eq30.firstCleanFrequency_injective data)
      intro target hnonzero
      by_contra hoffRange
      apply hnonzero
      unfold MainTheorem.Eq30.postDeltaThreeFrequencyTerm
      rw [MainTheorem.Eq30.firstPhysicalSquareMass_eq_zero_of_offRange
        data hnormal B hB F outer gammaBarValues target hoffRange]
      simp

end Grassmann.Pseudorandom
