import Grassmann.Pseudorandom.Eq30.Diagonal.PaperRowSource
import Grassmann.Pseudorandom.Theorem215.Reindexing.StaticTailSourceSupportBound

/-!
# Row factors as pullbacks of their restrictions

Part of the derivation of equation (30) in Section 7 of Khot–Minzer–Safra (KMS), "Pseudorandom sets
in Grassmann graph have near-perfect expansion" (ECCC TR18-006). The *live* coordinates of basis
(26) are the variables of the parts `K₁, …, K₄` of the §7 split `(J_s, K_s)`; the *static*
coordinates are the others, and "renumbered basis-(26) coordinates" index basis (26) by
`Fin paperDimension` through `Basis26.NormalForm.paperSplit`. With the static coordinates fixed, a
row whose live coefficient map factors as `liveMap ∘ sourceMap` is the pullback along `liveMap` of
its restriction `λ_s = f_{=i}(J_s, ·)` to the source variables
(`MainTheorem.Eq30.paperSplitRowFactor_eq_restrictedPullback`). This file relates the Fourier
coefficients of the row factor, of the restriction, and of the zoom-level table (the function
representing `f_{=i}`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The static coordinates of a row in renumbered basis-(26) coordinates: its coefficient map
followed by restriction to the static index. -/
def Basis26.NormalForm.paperStaticMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
    (Fin idx.1 → F2) →ₗ[F2]
      (data.source.simultaneousStaticIndex A → F2) :=
  (LinearMap.funLeft F2 F2
    (fun static => data.paperSplit.symm (Sum.inl static))).comp
      ((C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
        (Fin idx.1 → F2) →ₗ[F2] (Fin data.paperDimension → F2))

/-- The restriction `λ_s` of a row: the zoom-level table of `F` at the static part `static` (read
through `paperStaticMap C`) plus the image of the source variables `source` under `sourceMap`. -/
noncomputable def MainTheorem.Eq30.restrictedPaperRowFactor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {Source : Type*} [Fintype Source] [DecidableEq Source]
    {V : Type v} [Fintype V] [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (F : HVertex (Fin l) V → ℝ)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (sourceMap : (Fin idx.1 → F2) →ₗ[F2] (Source → F2))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (source : HVertex Source V) : ℝ :=
  theorem213ZoomLevelTable F idx
    (fun k =>
      tupleLinearMapAction (data.paperStaticMap C) static k +
        tupleLinearMapAction sourceMap source k)

/-- If the live coefficient map of the `s`-th row factors as `liveMap ∘ sourceMap`, then for fixed
static values the row factor at `live` is `restrictedPaperRowFactor` at the tuple action of
`liveMap` on `live`. -/
theorem MainTheorem.Eq30.paperSplitRowFactor_eq_restrictedPullback
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {Source : Type*} [Fintype Source] [DecidableEq Source]
    {V : Type v} [Fintype V] [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4)
    (sourceMap : (Fin idx.1 → F2) →ₗ[F2] (Source → F2))
    (liveMap : (Source → F2) →ₗ[F2]
      (data.source.simultaneousLiveIndex → F2))
    (hlive : data.paperLiveMap (rows s) = liveMap.comp sourceMap)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (live : HVertex data.source.simultaneousLiveIndex V) :
    MainTheorem.Eq30.paperSplitRowFactor data F rows s static live =
      MainTheorem.Eq30.restrictedPaperRowFactor data F (rows s) sourceMap static
        (tupleLinearMapAction liveMap live) := by
  unfold MainTheorem.Eq30.paperSplitRowFactor
    CommonAmbient.Factor.commonAmbientFactor
    MainTheorem.Eq30.restrictedPaperRowFactor
  apply congrArg (theorem213ZoomLevelTable F idx)
  funext k
  rw [tupleLinearMapAction_comp, ← hlive]
  change frequencyCombination
      (fun coord => Sum.elim static live (data.paperSplit coord))
        (((rows s : FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
          (Fin idx.1 → F2) →ₗ[F2] (Fin data.paperDimension → F2))
            (Pi.single k 1)) = _
  rw [frequencyCombination_comp_equiv data.paperSplit]
  simp only [Equiv.apply_symm_apply]
  unfold tupleLinearMapAction frequencyCombination
  repeat rw [Fintype.linearCombination_apply]
  rw [Fintype.sum_sum_type]
  unfold Basis26.NormalForm.paperStaticMap Basis26.NormalForm.paperLiveMap
  simp only [LinearMap.comp_apply, LinearMap.funLeft_apply]
  rfl

/-- For an orthogonal pairing `B` and a row whose live coefficient map factors as
`liveMap ∘ sourceMap`, the fixed-static Fourier coefficient at `liveFrequency` is the sum of the
Fourier coefficients of the restriction `λ_s` over the source frequencies whose dual image under
`liveMap` is `liveFrequency`. For the fourth row this sum is squared as a whole in equation (30);
replacing its square by the sum of the squares would lose the cross terms. -/
theorem MainTheorem.Eq30.paperSplitRowFourierCoeff_eq_restrictedFrequencyFiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {Source : Type*} [Fintype Source] [DecidableEq Source]
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4)
    (sourceMap : (Fin idx.1 → F2) →ₗ[F2] (Source → F2))
    (liveMap : (Source → F2) →ₗ[F2]
      (data.source.simultaneousLiveIndex → F2))
    (hlive : data.paperLiveMap (rows s) = liveMap.comp sourceMap)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (liveFrequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.paperSplitRowFourierCoeff
        data B F rows s static liveFrequency =
      ∑ sourceFrequency : Source → V,
        fourierCoeff B
            (MainTheorem.Eq30.restrictedPaperRowFactor
              data F (rows s) sourceMap static)
            sourceFrequency *
          if dualFrequencyAction liveMap sourceFrequency = liveFrequency
            then 1 else 0 := by
  unfold MainTheorem.Eq30.paperSplitRowFourierCoeff
  rw [show MainTheorem.Eq30.paperSplitRowFactor data F rows s static =
      fun live =>
        MainTheorem.Eq30.restrictedPaperRowFactor
          data F (rows s) sourceMap static
            (tupleLinearMapAction liveMap live) by
    funext live
    exact MainTheorem.Eq30.paperSplitRowFactor_eq_restrictedPullback
      data F rows s sourceMap liveMap hlive static live]
  exact fourierCoeff_tupleLinearMapAction_eq_sum_if
    B hB liveMap
      (MainTheorem.Eq30.restrictedPaperRowFactor
        data F (rows s) sourceMap static)
      liveFrequency

/-- If the live coefficient map of the `s`-th row factors as `liveMap ∘ sourceMap` with `liveMap`
injective, then the fixed-static Fourier coefficient at the dual image of `sourceFrequency` under
`liveMap` is the Fourier coefficient of the restriction `λ_s` at `sourceFrequency`. -/
theorem MainTheorem.Eq30.paperSplitRowFourierCoeff_at_injectiveSource
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {Source : Type*} [Fintype Source] [DecidableEq Source]
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4)
    (sourceMap : (Fin idx.1 → F2) →ₗ[F2] (Source → F2))
    (liveMap : (Source → F2) →ₗ[F2]
      (data.source.simultaneousLiveIndex → F2))
    (hlive : data.paperLiveMap (rows s) = liveMap.comp sourceMap)
    (hliveInjective : Function.Injective liveMap)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (sourceFrequency : Source → V) :
    MainTheorem.Eq30.paperSplitRowFourierCoeff data B F rows s static
        (dualFrequencyAction liveMap sourceFrequency) =
      fourierCoeff B
        (MainTheorem.Eq30.restrictedPaperRowFactor
          data F (rows s) sourceMap static)
        sourceFrequency := by
  let fullLiveMap :
      FullRowRankMap Source data.source.simultaneousLiveIndex :=
    ⟨liveMap, hliveInjective⟩
  unfold MainTheorem.Eq30.paperSplitRowFourierCoeff
  rw [show MainTheorem.Eq30.paperSplitRowFactor data F rows s static =
      fun live =>
        MainTheorem.Eq30.restrictedPaperRowFactor
          data F (rows s) sourceMap static
            (tupleLinearMapAction liveMap live) by
    funext live
    exact MainTheorem.Eq30.paperSplitRowFactor_eq_restrictedPullback
      data F rows s sourceMap liveMap hlive static live]
  exact fourierCoeff_tupleLinearMapAction_fullRowRank
    B fullLiveMap
      (MainTheorem.Eq30.restrictedPaperRowFactor
        data F (rows s) sourceMap static)
      sourceFrequency

/-- For an orthogonal pairing `B`, the Fourier coefficient of the restriction `λ_s` at `target` is
the sum of the amplitudes `paperRowSourceAmplitude` over the row frequencies whose dual image
under `sourceMap` is `target`. -/
theorem MainTheorem.Eq30.restrictedPaperRowFactor_fourierCoeff_eq_sourceFiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {Source : Type*} [Fintype Source] [DecidableEq Source]
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4)
    (sourceMap : (Fin idx.1 → F2) →ₗ[F2] (Source → F2))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (target : Source → V) :
    fourierCoeff B
        (MainTheorem.Eq30.restrictedPaperRowFactor
          data F (rows s) sourceMap static) target =
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude
          data B F rows s static)
        (dualFrequencyAction sourceMap) target := by
  classical
  unfold MainTheorem.Eq30.restrictedPaperRowFactor
    MainTheorem.Eq30.paperRowSourceAmplitude
    MainTheorem.Eq30.paperRowSourceStaticFrequency
    MainTheorem.Boundary.commonAmbientCoeffMap
  let shift := tupleLinearMapAction (data.paperStaticMap (rows s)) static
  let shifted : HVertex (Fin idx.1) V → ℝ := fun input =>
    theorem213ZoomLevelTable F idx (fun k => shift k + input k)
  change fourierCoeff B
      (fun source => shifted (tupleLinearMapAction sourceMap source)) target = _
  rw [fourierCoeff_tupleLinearMapAction_eq_sum_if B hB]
  unfold deltaFiberValue
  apply Finset.sum_congr rfl
  intro frequency _
  change fourierCoeff B
      (fun input => theorem213ZoomLevelTable F idx
        (fun k => shift k + input k)) frequency * _ = _
  rw [fourierCoeff_tuple_add_left]
  rw [hCharacter_tupleLinearMapAction]
  change _ * _ * _ = if _ then
    fourierCoeff B (theorem213ZoomLevelTable F idx) frequency *
      hCharacter B
        (dualFrequencyAction (data.paperStaticMap (rows s)) frequency) static
    else 0
  by_cases hfrequency : dualFrequencyAction sourceMap frequency = target
  · simp [hfrequency]
    ring
  · simp [hfrequency]

end Grassmann.Pseudorandom
