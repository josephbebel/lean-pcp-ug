import Grassmann.Pseudorandom.Section7.FrequencyGrouping
import Grassmann.Pseudorandom.Eq30.Diagonal.PaperStaticLive

/-!
# The equation-(29) Fourier diagonal over three live frequencies

Part of the proof of equation (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). The live coordinates are the `K` variables
of §7, on which the factors `λ₁, …, λ₄` are Fourier-expanded; the static coordinates are the
others. At fixed static coordinates, the average over the live coordinates of the product of
the four row factors is a sum over frequencies of the four Fourier coefficients, in which the
fourth frequency is determined by the first three. This file writes it as a sum over three free
live frequencies, keeping all four Fourier coefficients.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- At fixed static coordinates, the live average of the product of the four row factors is the
sum over three live frequencies of the product of the first three Fourier coefficients and the
fourth one at the `F2`-sum of the three frequencies. -/
theorem MainTheorem.Eq30.fixedStaticLiveAvg_eq_threeFrequencyDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V) :
    Probability.avg
        (fun live : HVertex data.source.simultaneousLiveIndex V =>
          ∏ s : Fin 4,
            MainTheorem.Eq30.paperSplitRowFactor data F rows s static live) =
      ∑ frequency3 : data.source.simultaneousLiveIndex → V,
        ∑ frequency2 : data.source.simultaneousLiveIndex → V,
          ∑ frequency1 : data.source.simultaneousLiveIndex → V,
            fourierCoeff B
                  (MainTheorem.Eq30.paperSplitRowFactor data F rows 0 static)
                  frequency1 *
                fourierCoeff B
                  (MainTheorem.Eq30.paperSplitRowFactor data F rows 1 static)
                  frequency2 *
              fourierCoeff B
                (MainTheorem.Eq30.paperSplitRowFactor data F rows 2 static)
                frequency3 *
            fourierCoeff B
              (MainTheorem.Eq30.paperSplitRowFactor data F rows 3 static)
              (frequency1 + frequency2 + frequency3) := by
  classical
  rw [MainTheorem.Eq30.fixedStaticLiveAvg_eq_fourierDiagonal
    data B hB F rows static]
  let coefficient : Fin 4 →
      (data.source.simultaneousLiveIndex → V) → ℝ := fun row frequency =>
    fourierCoeff B
      (MainTheorem.Eq30.paperSplitRowFactor data F rows row static) frequency
  have hzero (frequency1 frequency2 frequency3 frequency4 :
      data.source.simultaneousLiveIndex → V) :
      (∀ live,
          frequency1 live + frequency2 live + frequency3 live +
            frequency4 live = 0) ↔
        frequency1 + frequency2 + frequency3 + frequency4 = 0 := by
    constructor
    · intro h
      funext live
      exact h live
    · intro h live
      exact congrFun h live
  simp_rw [hzero]
  change
    (∑ frequency4, ∑ frequency3, ∑ frequency2, ∑ frequency1,
      coefficient 0 frequency1 * coefficient 1 frequency2 *
          coefficient 2 frequency3 * coefficient 3 frequency4 *
        (if frequency1 + frequency2 + frequency3 + frequency4 = 0
          then 1 else 0)) = _
  calc
    _ = ∑ frequency3, ∑ frequency2, ∑ frequency1, ∑ frequency4,
        coefficient 0 frequency1 * coefficient 1 frequency2 *
            coefficient 2 frequency3 * coefficient 3 frequency4 *
          (if frequency1 + frequency2 + frequency3 + frequency4 = 0
            then 1 else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro frequency3 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro frequency2 _
      rw [Finset.sum_comm]
    _ = _ := fourFrequencyDiagonal_eq_threeFrequencySum
      (coefficient 0) (coefficient 1) (coefficient 2) (coefficient 3)

end Grassmann.Pseudorandom
