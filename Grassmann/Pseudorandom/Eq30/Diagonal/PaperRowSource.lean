import Grassmann.Pseudorandom.Eq30.Diagonal.PaperStaticLive
import Grassmann.Pseudorandom.Section7.DeltaFubini
import Grassmann.Pseudorandom.Eq29.Fourier.FirstThreeSection
import Grassmann.Pseudorandom.Theorem215.TermTwo.SecondFactor

/-!
# Fixed-static Fourier coefficients of a row factor

Part of the derivation of equation (30) in Section 7 of Khot–Minzer–Safra (KMS), "Pseudorandom sets
in Grassmann graph have near-perfect expansion" (ECCC TR18-006). The *live* coordinates of basis
(26) are the variables of the parts `K₁, …, K₄` of the §7 split `(J_s, K_s)`; the *static*
coordinates are the others. "Renumbered basis-(26) coordinates" index basis (26) by
`Fin paperDimension` through `Basis26.NormalForm.paperSplit`. With the static coordinates fixed, the
Fourier coefficient of a row factor `f_{=i}(M_s x)` at a live frequency is the sum, over the
frequencies of the zoom-level table (the function representing `f_{=i}`) whose live part is that
frequency, of the table's Fourier coefficient times a character of the static values
(`MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber`). Applying this to all four rows
gives the sum over row frequencies used for equation (29).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe v

/-- For a common-ambient row factor and any splitting `Fin d ≃ Static ⊕ Live` of the coordinates,
with `static` fixed: the Fourier coefficient at `liveFrequency` equals the sum, over frequencies
`frequency` whose dual image has live part `liveFrequency`, of the Fourier coefficient of the
zoom-level table at `frequency` times the character of the static part evaluated at `static`.
Requires an orthogonal pairing `B`. -/
theorem MainTheorem.Eq30.fixedStaticFourierCoeff_eq_sourceFiber
    {l d : ℕ} {idx : Fin (l + 1)} {Static Live : Type*}
    [Fintype Static] [DecidableEq Static]
    [Fintype Live] [DecidableEq Live]
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s : Fin 4)
    (split : Fin d ≃ Static ⊕ Live) (static : HVertex Static V)
    (liveFrequency : Live → V) :
    fourierCoeff B
        (fun live : HVertex Live V =>
          CommonAmbient.Factor.commonAmbientFactor F idx rows s
            (fun coord => Sum.elim static live (split coord))) liveFrequency =
      deltaFiberValue
        (fun frequency : Fin idx.1 → V =>
          fourierCoeff B (theorem213ZoomLevelTable F idx) frequency *
            hCharacter B
              (fun staticCoord =>
                dualFrequencyAction
                  (MainTheorem.Boundary.commonAmbientCoeffMap rows s)
                  frequency (split.symm (Sum.inl staticCoord))) static)
        (fun frequency live =>
          dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap rows s)
            frequency (split.symm (Sum.inr live)))
        liveFrequency := by
  classical
  rw [commonAmbientFactor_fixedStatic_cleared B hB F idx rows s
    split static liveFrequency]
  unfold deltaFiberValue
  apply Finset.sum_congr rfl
  intro frequency _
  by_cases hfrequency :
      (fun live =>
        dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap rows s)
          frequency (split.symm (Sum.inr live))) = liveFrequency
  · have hfrequency' :
        (fun live =>
          dualFrequencyAction
            ((rows s : FullRowRankMap (Fin idx.1) (Fin d)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2))
            frequency (split.symm (Sum.inr live))) = liveFrequency := by
      simpa only [MainTheorem.Boundary.commonAmbientCoeffMap] using hfrequency
    simp [hfrequency', MainTheorem.Boundary.commonAmbientCoeffMap]
  · have hfrequency' :
        ¬ (fun live =>
          dualFrequencyAction
            ((rows s : FullRowRankMap (Fin idx.1) (Fin d)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2))
            frequency (split.symm (Sum.inr live))) = liveFrequency := by
      simpa only [MainTheorem.Boundary.commonAmbientCoeffMap] using hfrequency
    simp [hfrequency', MainTheorem.Boundary.commonAmbientCoeffMap]

/-- The live part of the dual image of a frequency under the `s`-th row: its image under the dual
of `paperLiveMap (rows s)`. -/
noncomputable def MainTheorem.Eq30.paperRowSourceLiveFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4) (frequency : Fin idx.1 → V) :
    data.source.simultaneousLiveIndex → V :=
  dualFrequencyAction (data.paperLiveMap (rows s)) frequency

/-- The static part of the dual image of a frequency under the `s`-th row. -/
noncomputable def MainTheorem.Eq30.paperRowSourceStaticFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4) (frequency : Fin idx.1 → V) :
    data.source.simultaneousStaticIndex A → V :=
  fun static =>
    dualFrequencyAction
      (MainTheorem.Boundary.commonAmbientCoeffMap rows s) frequency
      (data.paperSplit.symm (Sum.inl static))

/-- The Fourier coefficient of the zoom-level table at `frequency`, times the character of the
static part `paperRowSourceStaticFrequency` evaluated at the static values `static`. -/
noncomputable def MainTheorem.Eq30.paperRowSourceAmplitude
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (frequency : Fin idx.1 → V) : ℝ :=
  fourierCoeff B (theorem213ZoomLevelTable F idx) frequency *
    hCharacter B
      (MainTheorem.Eq30.paperRowSourceStaticFrequency
        data rows s frequency) static

/-- For a row `C` in renumbered basis-(26) coordinates, the live coordinates of its dual action
(read through `paperSplit`) are the dual action of `paperLiveMap C`. -/
theorem Basis26.NormalForm.dualFrequencyAction_paperLiveMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (frequency : Fin idx.1 → V) :
    dualFrequencyAction (data.paperLiveMap C) frequency =
      fun live =>
        dualFrequencyAction
          ((C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
            (Fin idx.1 → F2) →ₗ[F2] (Fin data.paperDimension → F2))
          frequency (data.paperSplit.symm (Sum.inr live)) := by
  classical
  unfold Basis26.NormalForm.paperLiveMap
  rw [← dualFrequencyAction_comp]
  funext live
  rw [dualFrequencyAction_funLeft_apply]

/-- The Fourier coefficient at a live frequency of the `s`-th row factor with static values
`static` fixed. -/
noncomputable def MainTheorem.Eq30.paperSplitRowFourierCoeff
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (liveFrequency : data.source.simultaneousLiveIndex → V) : ℝ :=
  fourierCoeff B
    (MainTheorem.Eq30.paperSplitRowFactor data F rows s static) liveFrequency

/-- The sum of `paperRowSourceAmplitude` over the frequencies whose live part
`paperRowSourceLiveFrequency` equals `liveFrequency`. -/
noncomputable def MainTheorem.Eq30.paperRowSourceFiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (liveFrequency : data.source.simultaneousLiveIndex → V) : ℝ :=
  deltaFiberValue
    (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows s static)
    (MainTheorem.Eq30.paperRowSourceLiveFrequency data rows s)
    liveFrequency

/-- For an orthogonal pairing `B`, `paperSplitRowFourierCoeff` equals `paperRowSourceFiber`. -/
theorem MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (liveFrequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.paperSplitRowFourierCoeff
        data B F rows s static liveFrequency =
      MainTheorem.Eq30.paperRowSourceFiber
        data B F rows s static liveFrequency := by
  classical
  unfold MainTheorem.Eq30.paperSplitRowFourierCoeff
    MainTheorem.Eq30.paperRowSourceFiber
    MainTheorem.Eq30.paperSplitRowFactor
  rw [MainTheorem.Eq30.fixedStaticFourierCoeff_eq_sourceFiber
    B hB F rows s data.paperSplit static liveFrequency]
  unfold deltaFiberValue MainTheorem.Eq30.paperRowSourceAmplitude
    MainTheorem.Eq30.paperRowSourceLiveFrequency
    MainTheorem.Eq30.paperRowSourceStaticFrequency
  apply Finset.sum_congr rfl
  intro frequency _
  rw [data.dualFrequencyAction_paperLiveMap (rows s) frequency]
  rfl

end Grassmann.Pseudorandom
