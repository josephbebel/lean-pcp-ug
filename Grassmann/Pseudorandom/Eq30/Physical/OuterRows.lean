import Probability.Average.Basic
import Grassmann.Pseudorandom.Eq30.RowSource

/-!
# Equation (30) outer-row source expansion

At fixed static coordinates, only the M1 and M4 Fourier factors are expanded
back to their zoom-level source frequencies.  The M2 and M3 frequencies stay
on the live carrier, where equation (29) and Cauchy--Schwarz consume them.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open scoped BigOperators

universe v

/-- TR18-006 equation (30), exact mixed source/live expansion at fixed static
coordinates.  This is the finite-Fubini boundary immediately before the
equation-(29) source reindexing. -/
theorem MainTheorem.Eq30.fixedStaticLiveAvg_eq_outerSourceSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V) :
    Probability.avg
        (fun live : HVertex (termOneD1LiveIndex data) V =>
          termOneD1CommonAmbientSplitRowFactor data F 0 static live *
            termOneD1CommonAmbientSplitRowFactor data F 1 static live *
            termOneD1CommonAmbientSplitRowFactor data F 2 static live *
            termOneD1CommonAmbientSplitRowFactor data F 3 static live) =
      ∑ source4 : Fin idx.1 → V, ∑ source1 : Fin idx.1 → V,
        ∑ live3 : termOneD1LiveIndex data → V,
          ∑ live2 : termOneD1LiveIndex data → V,
            termOneD1FixedStaticRowSourceAmplitude data B F 3 static source4 *
                fourierCoeff B
                  (termOneD1CommonAmbientSplitRowFactor data F 2 static) live3 *
              fourierCoeff B
                  (termOneD1CommonAmbientSplitRowFactor data F 1 static) live2 *
                termOneD1FixedStaticRowSourceAmplitude data B F 0 static source1 *
              (if termOneD1RowSourceLiveFrequency data 3 source4 + live3 + live2 +
                    termOneD1RowSourceLiveFrequency data 0 source1 = 0
                then 1 else 0) := by
  rw [MainTheorem.Eq30.StaticLive.termOne_fixedStaticLiveAvg_eq_fourierDiagonal
    data B hB F static]
  let amplitude1 := termOneD1FixedStaticRowSourceAmplitude data B F 0 static
  let amplitude4 := termOneD1FixedStaticRowSourceAmplitude data B F 3 static
  let freq1 : (Fin idx.1 → V) → (termOneD1LiveIndex data → V) :=
    termOneD1RowSourceLiveFrequency data 0
  let freq4 : (Fin idx.1 → V) → (termOneD1LiveIndex data → V) :=
    termOneD1RowSourceLiveFrequency data 3
  let middle2 := fourierCoeff B
    (termOneD1CommonAmbientSplitRowFactor data F 1 static)
  let middle3 := fourierCoeff B
    (termOneD1CommonAmbientSplitRowFactor data F 2 static)
  have hrow1 (liveFreq : termOneD1LiveIndex data → V) :
      fourierCoeff B
          (termOneD1CommonAmbientSplitRowFactor data F 0 static) liveFreq =
        deltaFiberValue amplitude1 freq1 liveFreq := by
    rw [termOneD1CommonAmbientSplitRowFactor_fourierCoeff_eq_sum_sourceWeight
      data B hB F]
    exact sum_termOneD1FixedStaticRowSourceWeight_eq_deltaFiberValue
      data B F 0 static liveFreq
  have hrow4 (liveFreq : termOneD1LiveIndex data → V) :
      fourierCoeff B
          (termOneD1CommonAmbientSplitRowFactor data F 3 static) liveFreq =
        deltaFiberValue amplitude4 freq4 liveFreq := by
    rw [termOneD1CommonAmbientSplitRowFactor_fourierCoeff_eq_sum_sourceWeight
      data B hB F]
    exact sum_termOneD1FixedStaticRowSourceWeight_eq_deltaFiberValue
      data B F 3 static liveFreq
  simp_rw [hrow1, hrow4]
  calc
    _ = ∑ live4 : termOneD1LiveIndex data → V,
        ∑ live3 : termOneD1LiveIndex data → V,
          ∑ live2 : termOneD1LiveIndex data → V,
            ∑ live1 : termOneD1LiveIndex data → V,
              deltaFiberValue amplitude4 freq4 live4 * middle3 live3 *
                  middle2 live2 * deltaFiberValue amplitude1 freq1 live1 *
                (if live4 + live3 + live2 + live1 = 0 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro live4 _
      apply Finset.sum_congr rfl
      intro live3 _
      apply Finset.sum_congr rfl
      intro live2 _
      apply Finset.sum_congr rfl
      intro live1 _
      have hzero :
          (∀ i, live1 i + live2 i + live3 i + live4 i = 0) ↔
            live4 + live3 + live2 + live1 = 0 := by
        constructor
        · intro h
          funext i
          have hi := h i
          dsimp only [Pi.add_apply, Pi.zero_apply]
          rw [← hi]
          abel
        · intro h i
          have hi := congrFun h i
          dsimp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
          rw [← hi]
          abel
      rw [if_congr hzero rfl rfl]
      ring
    _ = ∑ live3 : termOneD1LiveIndex data → V,
        ∑ live2 : termOneD1LiveIndex data → V,
          ∑ live1 : termOneD1LiveIndex data → V,
            ∑ live4 : termOneD1LiveIndex data → V,
              deltaFiberValue amplitude4 freq4 live4 * middle3 live3 *
                  middle2 live2 * deltaFiberValue amplitude1 freq1 live1 *
                (if live4 + live3 + live2 + live1 = 0 then 1 else 0) := by
      calc
        _ = ∑ live3, ∑ live4, ∑ live2, ∑ live1,
            deltaFiberValue amplitude4 freq4 live4 * middle3 live3 *
                middle2 live2 * deltaFiberValue amplitude1 freq1 live1 *
              (if live4 + live3 + live2 + live1 = 0 then 1 else 0) := by
          rw [Finset.sum_comm]
        _ = ∑ live3, ∑ live2, ∑ live4, ∑ live1,
            deltaFiberValue amplitude4 freq4 live4 * middle3 live3 *
                middle2 live2 * deltaFiberValue amplitude1 freq1 live1 *
              (if live4 + live3 + live2 + live1 = 0 then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro live3 _
          rw [Finset.sum_comm]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro live3 _
          apply Finset.sum_congr rfl
          intro live2 _
          rw [Finset.sum_comm]
    _ = _ := sum_two_deltaFiberValue_indicator_eq
      amplitude1 freq1 amplitude4 freq4 middle2 middle3

end Grassmann.Pseudorandom
