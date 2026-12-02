import Grassmann.Pseudorandom.Eq30.Diagonal.PaperRowSource

/-!
# The fixed-static live average as a sum over row frequencies

Part of the derivation of equation (30) in Section 7 of Khot–Minzer–Safra (KMS), "Pseudorandom sets
in Grassmann graph have near-perfect expansion" (ECCC TR18-006). The *live* coordinates of basis
(26) are the variables of the parts `K₁, …, K₄` of the §7 split `(J_s, K_s)`; the *static*
coordinates are the others. For fixed static coordinates, the average over the live coordinates of
the product of the four row factors `f_{=i}(M_s x)` is expanded in Fourier coefficients; finite
Fubini turns it into a sum over the four row frequencies whose live parts sum to zero
(`MainTheorem.Eq30.fixedStaticLiveAvg_eq_sourceDiagonal`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe v

/-- For fixed static values `static`, the sum over the four row frequencies of the product of the
four row amplitudes `paperRowSourceAmplitude`, restricted to frequency tuples whose live parts
`paperRowSourceLiveFrequency` sum to zero. -/
noncomputable def MainTheorem.Eq30.paperFixedStaticSourceDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V) : ℝ :=
  ∑ frequency4 : Fin idx.1 → V, ∑ frequency1 : Fin idx.1 → V,
    ∑ frequency2 : Fin idx.1 → V, ∑ frequency3 : Fin idx.1 → V,
      MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 3 static frequency4 *
            MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2 static frequency3 *
          MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1 static frequency2 *
        MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 0 static frequency1 *
        (if
            MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 3 frequency4 +
                MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 2 frequency3 +
              MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 1 frequency2 +
            MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 0 frequency1 = 0
          then 1 else 0)

/-- For fixed static values `static`, the average over the live coordinates of the product of the
four row factors `paperSplitRowFactor`. -/
noncomputable def MainTheorem.Eq30.paperFixedStaticLiveAverage
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V) : ℝ :=
  Probability.avg
    (fun live : HVertex data.source.simultaneousLiveIndex V =>
      ∏ s : Fin 4,
        MainTheorem.Eq30.paperSplitRowFactor data F rows s static live)

/-- For an orthogonal pairing `B`, the fixed-static live average `paperFixedStaticLiveAverage`
equals the sum over row frequencies `paperFixedStaticSourceDiagonal`. -/
theorem MainTheorem.Eq30.fixedStaticLiveAvg_eq_sourceDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V) :
    MainTheorem.Eq30.paperFixedStaticLiveAverage data F rows static =
      MainTheorem.Eq30.paperFixedStaticSourceDiagonal data B F rows static := by
  unfold MainTheorem.Eq30.paperFixedStaticLiveAverage
  rw [MainTheorem.Eq30.fixedStaticLiveAvg_eq_fourierDiagonal
    data B hB F rows static]
  have hcoeff (s : Fin 4)
      (liveFrequency : data.source.simultaneousLiveIndex → V) :
      fourierCoeff B
          (MainTheorem.Eq30.paperSplitRowFactor data F rows s static) liveFrequency =
        deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows s static)
          (MainTheorem.Eq30.paperRowSourceLiveFrequency data rows s)
          liveFrequency := by
    change
      MainTheorem.Eq30.paperSplitRowFourierCoeff
          data B F rows s static liveFrequency =
        MainTheorem.Eq30.paperRowSourceFiber data B F rows s static liveFrequency
    exact MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
      data B hB F rows s static liveFrequency
  simp_rw [hcoeff]
  unfold MainTheorem.Eq30.paperFixedStaticSourceDiagonal
  calc
    _ = ∑ live4 : data.source.simultaneousLiveIndex → V,
        ∑ live3 : data.source.simultaneousLiveIndex → V,
          ∑ live2 : data.source.simultaneousLiveIndex → V,
            ∑ live1 : data.source.simultaneousLiveIndex → V,
              deltaFiberValue
                    (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 3 static)
                    (MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 3)
                    live4 *
                deltaFiberValue
                    (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2 static)
                    (MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 2)
                    live3 *
              deltaFiberValue
                    (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1 static)
                    (MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 1)
                    live2 *
                deltaFiberValue
                    (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 0 static)
                    (MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 0)
                    live1 *
                (if live4 + live3 + live2 + live1 = 0 then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro live4 _
          apply Finset.sum_congr rfl
          intro live3 _
          apply Finset.sum_congr rfl
          intro live2 _
          apply Finset.sum_congr rfl
          intro live1 _
          by_cases hzero : ∀ live,
              live1 live + live2 live + live3 live + live4 live = 0
          · have hzero' : live4 + live3 + live2 + live1 = 0 := by
              funext live
              calc
                live4 live + live3 live + live2 live + live1 live =
                    live1 live + live2 live + live3 live + live4 live := by abel
                _ = 0 := hzero live
            rw [ite_eq_left hzero, ite_eq_left hzero']
            ring
          · have hzero' : live4 + live3 + live2 + live1 ≠ 0 := by
              intro h
              apply hzero
              intro live
              calc
                live1 live + live2 live + live3 live + live4 live =
                    live4 live + live3 live + live2 live + live1 live := by abel
                _ = 0 := congrFun h live
            rw [ite_eq_right hzero, ite_eq_right hzero']
            ring
    _ = _ := by
      exact sum_four_deltaFiberValue_indicator_eq
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 3 static)
        (MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 3)
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2 static)
        (MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 2)
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1 static)
        (MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 1)
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 0 static)
        (MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 0)

end Grassmann.Pseudorandom
