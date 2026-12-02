import Grassmann.Pseudorandom.Eq30.Diagonal.CleanFrequency
import Grassmann.Pseudorandom.Eq30.FiniteSupportReindex
import Grassmann.Pseudorandom.Eq30.Physical.FrequencyDiagonal
import Grassmann.Pseudorandom.Eq30.Physical.FrequencySupport
import Grassmann.Pseudorandom.Eq30.Diagonal.PaperSource

/-!
# The fixed-static Fourier sum over `K₁`, `K₂`, `K₃` frequencies

Part of the derivation of equation (30) in Section 7 of Khot–Minzer–Safra (KMS), "Pseudorandom sets
in Grassmann graph have near-perfect expansion" (ECCC TR18-006). The *live* coordinates of basis
(26) are the variables of the parts `K₁, …, K₄` of the §7 split `(J_s, K_s)`, on which the
restrictions `λ_s` are Fourier-expanded; the *static* coordinates are the others, held fixed
("fixed-static"). For fixed static coordinates, the live average of the product of the four row
factors `f_{=i}(M_s x)` is a sum, over three live frequencies, of a product of four Fourier
coefficients, the fourth taken at the sum of the other three. Since the Fourier coefficients of the
first three rows vanish outside the images of the `K₁`, `K₂`, `K₃` frequencies, the sum may be taken
over these frequencies instead (`MainTheorem.Eq30.fixedStaticLiveAvg_eq_cleanCoefficientDiagonal`).
The fourth coefficient is still evaluated at the sum and is not expanded further here.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- For fixed static values `static`, the sum over `K₃`-, `K₂`- and `K₁`-frequencies of the
product of the Fourier coefficients of the first three row factors at the induced live
frequencies `frequency1`, `frequency2`, `frequency3` and of the fourth row factor at
`frequency1 + frequency2 + frequency3`. -/
noncomputable def MainTheorem.Eq30.cleanFixedStaticCoefficientDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (data.source.simultaneousStaticIndex A) V) : ℝ :=
  ∑ third : MainTheorem.Eq30.ThirdCleanFrequency data V,
    ∑ second : MainTheorem.Eq30.SecondCleanFrequency data V,
      ∑ first : MainTheorem.Eq30.FirstCleanFrequency data V,
        let frequency1 :=
          dualFrequencyAction (Basis26.FirstRow.k1Map data) first
        let frequency2 :=
          dualFrequencyAction (Basis26.SecondRow.k2Map data) second
        let frequency3 :=
          dualFrequencyAction (Basis26.ThirdRow.k3Map data) third
        fourierCoeff B
              (MainTheorem.Eq30.paperSplitRowFactor
                data F (data.paperRows hnormal) 0 static)
              frequency1 *
            fourierCoeff B
              (MainTheorem.Eq30.paperSplitRowFactor
                data F (data.paperRows hnormal) 1 static)
              frequency2 *
          fourierCoeff B
            (MainTheorem.Eq30.paperSplitRowFactor
              data F (data.paperRows hnormal) 2 static)
            frequency3 *
        fourierCoeff B
          (MainTheorem.Eq30.paperSplitRowFactor
            data F (data.paperRows hnormal) 3 static)
          (frequency1 + frequency2 + frequency3)

/-- For an orthogonal pairing `B`, the fixed-static live average along `paperRows` equals
`cleanFixedStaticCoefficientDiagonal`. -/
theorem MainTheorem.Eq30.fixedStaticLiveAvg_eq_cleanCoefficientDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (data.source.simultaneousStaticIndex A) V) :
    MainTheorem.Eq30.paperFixedStaticLiveAverage
        data F (data.paperRows hnormal) static =
      MainTheorem.Eq30.cleanFixedStaticCoefficientDiagonal
        data hnormal B F static := by
  classical
  unfold MainTheorem.Eq30.paperFixedStaticLiveAverage
  rw [MainTheorem.Eq30.fixedStaticLiveAvg_eq_threeFrequencyDiagonal
    data B hB F (data.paperRows hnormal) static]
  have firstSupport
      (target : data.source.simultaneousLiveIndex → V)
      (hoffRange : ¬ ∃ first : MainTheorem.Eq30.FirstCleanFrequency data V,
        dualFrequencyAction (Basis26.FirstRow.k1Map data) first = target) :
      fourierCoeff B
          (MainTheorem.Eq30.paperSplitRowFactor
            data F (data.paperRows hnormal) 0 static)
          target = 0 := by
    change MainTheorem.Eq30.paperSplitRowFourierCoeff
      data B F (data.paperRows hnormal) 0 static target = 0
    rw [MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
      data B hB F (data.paperRows hnormal) 0 static target]
    unfold MainTheorem.Eq30.paperRowSourceFiber deltaFiberValue
    apply Finset.sum_eq_zero
    intro source _
    obtain ⟨first, hfirst⟩ :=
      MainTheorem.Eq30.firstPaperLiveFrequency_mem_k1Range
        data hnormal source
    have hne :
        MainTheorem.Eq30.paperRowSourceLiveFrequency
            data (data.paperRows hnormal) 0 source ≠ target := by
      intro heq
      exact hoffRange ⟨first, hfirst.trans heq⟩
    simp [hne]
  have secondSupport
      (target : data.source.simultaneousLiveIndex → V)
      (hoffRange : ¬ ∃ second : MainTheorem.Eq30.SecondCleanFrequency data V,
        dualFrequencyAction (Basis26.SecondRow.k2Map data) second = target) :
      fourierCoeff B
          (MainTheorem.Eq30.paperSplitRowFactor
            data F (data.paperRows hnormal) 1 static)
          target = 0 := by
    change MainTheorem.Eq30.paperSplitRowFourierCoeff
      data B F (data.paperRows hnormal) 1 static target = 0
    rw [MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
      data B hB F (data.paperRows hnormal) 1 static target]
    unfold MainTheorem.Eq30.paperRowSourceFiber deltaFiberValue
    apply Finset.sum_eq_zero
    intro source _
    obtain ⟨second, hsecond⟩ :=
      MainTheorem.Eq30.secondPaperLiveFrequency_mem_k2Range
        data hnormal source
    have hne :
        MainTheorem.Eq30.paperRowSourceLiveFrequency
            data (data.paperRows hnormal) 1 source ≠ target := by
      intro heq
      exact hoffRange ⟨second, hsecond.trans heq⟩
    simp [hne]
  have thirdSupport
      (target : data.source.simultaneousLiveIndex → V)
      (hoffRange : ¬ ∃ third : MainTheorem.Eq30.ThirdCleanFrequency data V,
        dualFrequencyAction
          (Basis26.ThirdRow.k3Map data) third = target) :
      fourierCoeff B
          (MainTheorem.Eq30.paperSplitRowFactor
            data F (data.paperRows hnormal) 2 static)
          target = 0 := by
    change MainTheorem.Eq30.paperSplitRowFourierCoeff
      data B F (data.paperRows hnormal) 2 static target = 0
    rw [MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
      data B hB F (data.paperRows hnormal) 2 static target]
    unfold MainTheorem.Eq30.paperRowSourceFiber deltaFiberValue
    apply Finset.sum_eq_zero
    intro source _
    obtain ⟨third, hthird⟩ :=
      MainTheorem.Eq30.thirdPaperLiveFrequency_mem_k3Range
        data hnormal source
    have hne :
        MainTheorem.Eq30.paperRowSourceLiveFrequency
            data (data.paperRows hnormal) 2 source ≠ target := by
      intro heq
      exact hoffRange ⟨third, hthird.trans heq⟩
    simp [hne]
  unfold MainTheorem.Eq30.cleanFixedStaticCoefficientDiagonal
  calc
    (∑ frequency3 : data.source.simultaneousLiveIndex → V,
        ∑ frequency2 : data.source.simultaneousLiveIndex → V,
          ∑ frequency1 : data.source.simultaneousLiveIndex → V,
            fourierCoeff B
                  (MainTheorem.Eq30.paperSplitRowFactor
                    data F (data.paperRows hnormal) 0 static)
                  frequency1 *
                fourierCoeff B
                  (MainTheorem.Eq30.paperSplitRowFactor
                    data F (data.paperRows hnormal) 1 static)
                  frequency2 *
              fourierCoeff B
                (MainTheorem.Eq30.paperSplitRowFactor
                  data F (data.paperRows hnormal) 2 static)
                frequency3 *
            fourierCoeff B
              (MainTheorem.Eq30.paperSplitRowFactor
                data F (data.paperRows hnormal) 3 static)
              (frequency1 + frequency2 + frequency3)) =
        ∑ third : MainTheorem.Eq30.ThirdCleanFrequency data V,
          ∑ frequency2 : data.source.simultaneousLiveIndex → V,
            ∑ frequency1 : data.source.simultaneousLiveIndex → V,
              fourierCoeff B
                    (MainTheorem.Eq30.paperSplitRowFactor
                      data F (data.paperRows hnormal) 0 static)
                    frequency1 *
                  fourierCoeff B
                    (MainTheorem.Eq30.paperSplitRowFactor
                      data F (data.paperRows hnormal) 1 static)
                    frequency2 *
                fourierCoeff B
                  (MainTheorem.Eq30.paperSplitRowFactor
                    data F (data.paperRows hnormal) 2 static)
                  (dualFrequencyAction
                    (Basis26.ThirdRow.k3Map data) third) *
              fourierCoeff B
                (MainTheorem.Eq30.paperSplitRowFactor
                  data F (data.paperRows hnormal) 3 static)
                (frequency1 + frequency2 +
                  dualFrequencyAction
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
      rw [thirdSupport target hoffRange]
      ring
    _ = ∑ third : MainTheorem.Eq30.ThirdCleanFrequency data V,
          ∑ second : MainTheorem.Eq30.SecondCleanFrequency data V,
            ∑ frequency1 : data.source.simultaneousLiveIndex → V,
              fourierCoeff B
                    (MainTheorem.Eq30.paperSplitRowFactor
                      data F (data.paperRows hnormal) 0 static)
                    frequency1 *
                  fourierCoeff B
                    (MainTheorem.Eq30.paperSplitRowFactor
                      data F (data.paperRows hnormal) 1 static)
                    (dualFrequencyAction
                      (Basis26.SecondRow.k2Map data) second) *
                fourierCoeff B
                  (MainTheorem.Eq30.paperSplitRowFactor
                    data F (data.paperRows hnormal) 2 static)
                  (dualFrequencyAction
                    (Basis26.ThirdRow.k3Map data) third) *
              fourierCoeff B
                (MainTheorem.Eq30.paperSplitRowFactor
                  data F (data.paperRows hnormal) 3 static)
                (frequency1 +
                    dualFrequencyAction
                      (Basis26.SecondRow.k2Map data) second +
                  dualFrequencyAction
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
      rw [secondSupport target hoffRange]
      ring
    _ = ∑ third : MainTheorem.Eq30.ThirdCleanFrequency data V,
          ∑ second : MainTheorem.Eq30.SecondCleanFrequency data V,
            ∑ first : MainTheorem.Eq30.FirstCleanFrequency data V,
              let frequency1 :=
                dualFrequencyAction (Basis26.FirstRow.k1Map data) first
              let frequency2 :=
                dualFrequencyAction (Basis26.SecondRow.k2Map data) second
              let frequency3 :=
                dualFrequencyAction
                  (Basis26.ThirdRow.k3Map data) third
              fourierCoeff B
                    (MainTheorem.Eq30.paperSplitRowFactor
                      data F (data.paperRows hnormal) 0 static)
                    frequency1 *
                  fourierCoeff B
                    (MainTheorem.Eq30.paperSplitRowFactor
                      data F (data.paperRows hnormal) 1 static)
                    frequency2 *
                fourierCoeff B
                  (MainTheorem.Eq30.paperSplitRowFactor
                    data F (data.paperRows hnormal) 2 static)
                  frequency3 *
              fourierCoeff B
                (MainTheorem.Eq30.paperSplitRowFactor
                  data F (data.paperRows hnormal) 3 static)
                (frequency1 + frequency2 + frequency3) := by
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
      rw [firstSupport target hoffRange]
      ring

end Grassmann.Pseudorandom
