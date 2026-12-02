import Grassmann.Pseudorandom.Section7.PartialDiagonal
import Grassmann.Pseudorandom.Eq30.Diagonal.CleanCoefficient
import Grassmann.Pseudorandom.Eq30.Diagonal.PartialFourierTransport

/-!
# The correlation (25) as a signed sum over full row frequencies

Part of the derivation of equation (30) in Section 7 of Khot–Minzer–Safra (KMS), "Pseudorandom sets
in Grassmann graph have near-perfect expansion" (ECCC TR18-006). The *live* coordinates of basis
(26) are the variables of the parts `K₁, …, K₄` of the §7 split `(J_s, K_s)`, on which the
restrictions `λ_s` are Fourier-expanded; the *static* coordinates are the others. After the live
frequencies of the first three rows are reindexed by their `K₁`, `K₂`, `K₃` frequencies, the
remaining average over the static coordinates is expanded in Fourier coefficients as well. The
result (`MainTheorem.Eq30.basis26Correlation_eq_cleanStaticFrequencyDiagonal`) writes the
correlation (25) in basis (26) as a signed sum of products of four Fourier coefficients of the full
row factors `f_{=i}(M_s x)`, each at a frequency with a static and a live part; the `M₄` coefficient
is not split further.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The sum over `K₃`-, `K₂`-, `K₁`-frequencies (with induced live frequencies `frequency1`,
`frequency2`, `frequency3` and `frequency4 = frequency1 + frequency2 + frequency3`) and over four
static frequencies summing to zero, of the product of the four Fourier coefficients of
`paperSemanticRowFactor` at the frequencies `Sum.elim staticᵢ frequencyᵢ`. -/
noncomputable def MainTheorem.Eq30.cleanStaticFrequencyDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ :=
  ∑ third : MainTheorem.Eq30.ThirdCleanFrequency data V,
    ∑ second : MainTheorem.Eq30.SecondCleanFrequency data V,
      ∑ first : MainTheorem.Eq30.FirstCleanFrequency data V,
        let frequency1 :=
          dualFrequencyAction (Basis26.FirstRow.k1Map data) first
        let frequency2 :=
          dualFrequencyAction (Basis26.SecondRow.k2Map data) second
        let frequency3 :=
          dualFrequencyAction (Basis26.ThirdRow.k3Map data) third
        let frequency4 := frequency1 + frequency2 + frequency3
        ∑ static4 : data.source.simultaneousStaticIndex A → V,
          ∑ static3 : data.source.simultaneousStaticIndex A → V,
            ∑ static2 : data.source.simultaneousStaticIndex A → V,
              ∑ static1 : data.source.simultaneousStaticIndex A → V,
                fourierCoeff B
                      (MainTheorem.Eq30.paperSemanticRowFactor
                        data hnormal F 0)
                      (Sum.elim static1 frequency1) *
                    fourierCoeff B
                      (MainTheorem.Eq30.paperSemanticRowFactor
                        data hnormal F 1)
                      (Sum.elim static2 frequency2) *
                  fourierCoeff B
                    (MainTheorem.Eq30.paperSemanticRowFactor
                      data hnormal F 2)
                    (Sum.elim static3 frequency3) *
                fourierCoeff B
                  (MainTheorem.Eq30.paperSemanticRowFactor
                    data hnormal F 3)
                  (Sum.elim static4 frequency4) *
                (if ∀ static,
                    static1 static + static2 static +
                        static3 static + static4 static = 0
                  then 1 else 0)

/-- For an orthogonal pairing `B`, the static average of `cleanFixedStaticCoefficientDiagonal`
equals `cleanStaticFrequencyDiagonal`. -/
theorem MainTheorem.Eq30.avg_cleanFixedStaticCoefficientDiagonal_eq_staticDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) :
    Probability.avg (fun static :
        HVertex (data.source.simultaneousStaticIndex A) V =>
      MainTheorem.Eq30.cleanFixedStaticCoefficientDiagonal
        data hnormal B F static) =
      MainTheorem.Eq30.cleanStaticFrequencyDiagonal
        data hnormal B F := by
  classical
  unfold MainTheorem.Eq30.cleanFixedStaticCoefficientDiagonal
    MainTheorem.Eq30.cleanStaticFrequencyDiagonal
  simp_rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro third _
  apply Finset.sum_congr rfl
  intro second _
  apply Finset.sum_congr rfl
  intro first _
  exact avg_partialFourierCoeff_product_four B hB
    (MainTheorem.Eq30.paperSemanticRowFactor data hnormal F 0)
    (MainTheorem.Eq30.paperSemanticRowFactor data hnormal F 1)
    (MainTheorem.Eq30.paperSemanticRowFactor data hnormal F 2)
    (MainTheorem.Eq30.paperSemanticRowFactor data hnormal F 3)
    (dualFrequencyAction (Basis26.FirstRow.k1Map data) first)
    (dualFrequencyAction (Basis26.SecondRow.k2Map data) second)
    (dualFrequencyAction (Basis26.ThirdRow.k3Map data) third)
    (dualFrequencyAction (Basis26.FirstRow.k1Map data) first +
      dualFrequencyAction (Basis26.SecondRow.k2Map data) second +
        dualFrequencyAction (Basis26.ThirdRow.k3Map data) third)

/-- `cleanStaticFrequencyDiagonal` with the zero-sum constraint solved: the sum runs over three
free static frequencies, and the fourth static frequency is their sum. -/
noncomputable def MainTheorem.Eq30.cleanThreeStaticFrequencyDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ :=
  ∑ third : MainTheorem.Eq30.ThirdCleanFrequency data V,
    ∑ second : MainTheorem.Eq30.SecondCleanFrequency data V,
      ∑ first : MainTheorem.Eq30.FirstCleanFrequency data V,
        let frequency1 :=
          dualFrequencyAction (Basis26.FirstRow.k1Map data) first
        let frequency2 :=
          dualFrequencyAction (Basis26.SecondRow.k2Map data) second
        let frequency3 :=
          dualFrequencyAction (Basis26.ThirdRow.k3Map data) third
        let frequency4 := frequency1 + frequency2 + frequency3
        ∑ static3 : data.source.simultaneousStaticIndex A → V,
          ∑ static2 : data.source.simultaneousStaticIndex A → V,
            ∑ static1 : data.source.simultaneousStaticIndex A → V,
              fourierCoeff B
                    (MainTheorem.Eq30.paperSemanticRowFactor
                      data hnormal F 0)
                    (Sum.elim static1 frequency1) *
                  fourierCoeff B
                    (MainTheorem.Eq30.paperSemanticRowFactor
                      data hnormal F 1)
                    (Sum.elim static2 frequency2) *
                fourierCoeff B
                  (MainTheorem.Eq30.paperSemanticRowFactor
                    data hnormal F 2)
                  (Sum.elim static3 frequency3) *
              fourierCoeff B
                (MainTheorem.Eq30.paperSemanticRowFactor
                  data hnormal F 3)
                (Sum.elim (static1 + static2 + static3) frequency4)

/-- `cleanStaticFrequencyDiagonal` equals its three-frequency form
`cleanThreeStaticFrequencyDiagonal`. -/
theorem MainTheorem.Eq30.cleanStaticFrequencyDiagonal_eq_threeStatic
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.cleanStaticFrequencyDiagonal data hnormal B F =
      MainTheorem.Eq30.cleanThreeStaticFrequencyDiagonal
        data hnormal B F := by
  classical
  unfold MainTheorem.Eq30.cleanStaticFrequencyDiagonal
    MainTheorem.Eq30.cleanThreeStaticFrequencyDiagonal
  apply Finset.sum_congr rfl
  intro third _
  apply Finset.sum_congr rfl
  intro second _
  apply Finset.sum_congr rfl
  intro first _
  exact sum_four_static_zero_reindex
    (fun static1 static2 static3 static4 =>
      fourierCoeff B
              (MainTheorem.Eq30.paperSemanticRowFactor
                data hnormal F 0)
              (Sum.elim static1
                (dualFrequencyAction (Basis26.FirstRow.k1Map data) first)) *
            fourierCoeff B
              (MainTheorem.Eq30.paperSemanticRowFactor
                data hnormal F 1)
              (Sum.elim static2
                (dualFrequencyAction (Basis26.SecondRow.k2Map data) second)) *
          fourierCoeff B
            (MainTheorem.Eq30.paperSemanticRowFactor
              data hnormal F 2)
            (Sum.elim static3
              (dualFrequencyAction
                (Basis26.ThirdRow.k3Map data) third)) *
        fourierCoeff B
          (MainTheorem.Eq30.paperSemanticRowFactor
            data hnormal F 3)
          (Sum.elim static4
            (dualFrequencyAction (Basis26.FirstRow.k1Map data) first +
              dualFrequencyAction (Basis26.SecondRow.k2Map data) second +
                dualFrequencyAction
                  (Basis26.ThirdRow.k3Map data) third)))

/-- For an orthogonal pairing `B`, the correlation (25) in basis (26), `basis26Correlation`,
equals the signed sum `cleanStaticFrequencyDiagonal` of products of four full-row Fourier
coefficients. No absolute values have been taken at this point. -/
theorem MainTheorem.Eq30.basis26Correlation_eq_cleanStaticFrequencyDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.basis26Correlation data hnormal F =
      MainTheorem.Eq30.cleanStaticFrequencyDiagonal
        data hnormal B F := by
  classical
  unfold MainTheorem.Eq30.basis26Correlation
  rw [MainTheorem.Eq30.commonAmbientCorrelation_eq_avg_paperSplit
    data F (data.paperRows hnormal)]
  change
    Probability.avg (fun static :
        HVertex (data.source.simultaneousStaticIndex A) V =>
      MainTheorem.Eq30.paperFixedStaticLiveAverage
        data F (data.paperRows hnormal) static) =
      MainTheorem.Eq30.cleanStaticFrequencyDiagonal data hnormal B F
  simp_rw [MainTheorem.Eq30.fixedStaticLiveAvg_eq_cleanCoefficientDiagonal
    data hnormal B hB F]
  exact MainTheorem.Eq30.avg_cleanFixedStaticCoefficientDiagonal_eq_staticDiagonal
    data hnormal B hB F

end Grassmann.Pseudorandom
