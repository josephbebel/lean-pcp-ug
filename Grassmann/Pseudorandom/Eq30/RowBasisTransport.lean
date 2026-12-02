import Grassmann.Pseudorandom.Eq30.Diagonal.PaperRowSource
import Grassmann.Pseudorandom.FourCorrelation.FreshBlocks

/-!
# Source amplitudes under row-basis changes

Part of the proof of equation (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). A fixed-static *source amplitude*
(`MainTheorem.Eq30.paperRowSourceAmplitude`) is the Fourier coefficient of the zoom-level table at
a frequency of the `i` source rows, times the character that its image in basis (26) contributes
on a fixed assignment of the *static* coordinates (those outside the §7 inputs `K₁, …, K₄`, whose
variables are the *live* coordinates). This file transports such an amplitude through an
invertible change of the source-row basis. This invariance under the choice of row
representative is used in the mass comparisons of Lemmas 7.2 and 7.3.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u v

/-- The dual action of a square full-row-rank map as an equivalence of
frequency assignments. -/
noncomputable def _root_.Grassmann.FullRowRankMap.dualFrequencyEquiv
    {I : Type u} [Fintype I] [DecidableEq I]
    (Q : FullRowRankMap I I)
    (V : Type v) [Fintype V] [AddCommGroup V] [Module F2 V] :
    (I → V) ≃ (I → V) :=
  Equiv.ofBijective
    (dualFrequencyAction (Q : (I → F2) →ₗ[F2] (I → F2)))
    ⟨dualFrequencyAction_fullRowRank_injective Q,
      Finite.injective_iff_surjective.mp
        (dualFrequencyAction_fullRowRank_injective Q)⟩

@[simp] theorem _root_.Grassmann.FullRowRankMap.dualFrequencyEquiv_apply
    {I : Type u} [Fintype I] [DecidableEq I]
    (Q : FullRowRankMap I I)
    (V : Type v) [Fintype V] [AddCommGroup V] [Module F2 V]
    (frequency : I → V) :
    Q.dualFrequencyEquiv V frequency =
      dualFrequencyAction (Q : (I → F2) →ₗ[F2] (I → F2)) frequency := by
  rfl

/-- Changing the source-row basis transports the complete fixed-static source
amplitude by the dual row-frequency action. -/
theorem MainTheorem.Eq30.paperRowSourceAmplitude_comp
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (hBasis : BasisInvariant F)
    (rows rows' : Fin 4 →
      FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4) (Q : FullRowRankMap (Fin idx.1) (Fin idx.1))
    (hcomp : rows' s = (rows s).comp Q)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (frequency : Fin idx.1 → V) :
    MainTheorem.Eq30.paperRowSourceAmplitude data B F rows' s static frequency =
      MainTheorem.Eq30.paperRowSourceAmplitude data B F rows s static
        (dualFrequencyAction
          (Q : (Fin idx.1 → F2) →ₗ[F2] (Fin idx.1 → F2)) frequency) := by
  have hcoeff :
      fourierCoeff B (theorem213ZoomLevelTable F idx) frequency =
        fourierCoeff B (theorem213ZoomLevelTable F idx)
          (dualFrequencyAction
            (Q : (Fin idx.1 → F2) →ₗ[F2] (Fin idx.1 → F2)) frequency) := by
    rw [← FullRowRankMap.dualFrequencyAction_toLinearEquiv Q]
    exact fourierCoeff_eq_dualFrequencyAction B
      (theorem213ZoomLevelTable_basisInvariant hBasis idx) Q.toLinearEquiv frequency
  have hstatic :
      MainTheorem.Eq30.paperRowSourceStaticFrequency data rows' s frequency =
        MainTheorem.Eq30.paperRowSourceStaticFrequency data rows s
          (dualFrequencyAction
            (Q : (Fin idx.1 → F2) →ₗ[F2] (Fin idx.1 → F2)) frequency) := by
    unfold MainTheorem.Eq30.paperRowSourceStaticFrequency
    funext coord
    unfold MainTheorem.Boundary.commonAmbientCoeffMap
    rw [hcomp]
    change dualFrequencyAction
        ((((rows s).comp Q : FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
          (Fin idx.1 → F2) →ₗ[F2] (Fin data.paperDimension → F2))) frequency
          (data.paperSplit.symm (Sum.inl coord)) = _
    rw [FullRowRankMap.coe_comp, dualFrequencyAction_comp]
  unfold MainTheorem.Eq30.paperRowSourceAmplitude
  rw [hcoeff, hstatic]

/-- A row-basis change reindexes an entire transported-frequency source fiber.
The target frequency is unchanged; only the original row-frequency variable
and hence its source map are pulled back by the inverse dual action. -/
theorem MainTheorem.Eq30.paperRowSourceFiber_comp
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    {L : Type u} [DecidableEq L]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (hBasis : BasisInvariant F)
    (rows rows' : Fin 4 →
      FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4) (Q : FullRowRankMap (Fin idx.1) (Fin idx.1))
    (hcomp : rows' s = (rows s).comp Q)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (source : (Fin idx.1 → V) → L) (target : L) :
    deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows' s static)
        source target =
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows s static)
        (fun frequency => source ((Q.dualFrequencyEquiv V).symm frequency))
        target := by
  let reindex := Q.dualFrequencyEquiv V
  unfold deltaFiberValue
  calc
    (∑ frequency, if source frequency = target then
        MainTheorem.Eq30.paperRowSourceAmplitude data B F rows' s static frequency
      else 0) =
        ∑ frequency, if source (reindex.symm frequency) = target then
          MainTheorem.Eq30.paperRowSourceAmplitude data B F rows' s static
            (reindex.symm frequency)
        else 0 := by
          exact (Equiv.sum_comp reindex.symm
            (fun frequency => if source frequency = target then
              MainTheorem.Eq30.paperRowSourceAmplitude data B F rows' s static
                frequency
            else 0)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro frequency _
      by_cases hsource : source (reindex.symm frequency) = target
      · have hreindex :
            dualFrequencyAction
                (Q : (Fin idx.1 → F2) →ₗ[F2] (Fin idx.1 → F2))
                (reindex.symm frequency) = frequency := by
          exact reindex.apply_symm_apply frequency
        dsimp only [reindex] at hsource hreindex ⊢
        simp only [hsource, ↓reduceIte]
        rw [MainTheorem.Eq30.paperRowSourceAmplitude_comp
          data B F hBasis rows rows' s Q hcomp]
        exact congrArg
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows s static)
          hreindex
      · dsimp only [reindex] at hsource ⊢
        simp [hsource]

/-- Restricting a row-basis composition to the simultaneous live coordinates
commutes with that composition. -/
theorem Basis26.NormalForm.paperLiveMap_comp
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (Q : FullRowRankMap (Fin idx.1) (Fin idx.1)) :
    data.paperLiveMap (C.comp Q) =
      (data.paperLiveMap C).comp
        (Q : (Fin idx.1 → F2) →ₗ[F2] (Fin idx.1 → F2)) := by
  apply LinearMap.ext
  intro frequency
  funext live
  rfl

/-- Pulling a normalized source frequency back through the inverse row-basis action and then
embedding it into the simultaneous live index set gives the canonical row's paper live
frequency. -/
theorem MainTheorem.Eq30.sourceFrequency_under_rowBasisChange
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    {K : Type u} [Fintype K] [DecidableEq K]
    (data : Basis26.NormalForm A)
    (rows rows' : Fin 4 →
      FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4) (Q : FullRowRankMap (Fin idx.1) (Fin idx.1))
    (hcomp : rows' s = (rows s).comp Q)
    (sourceMap : (Fin idx.1 → F2) →ₗ[F2] (K → F2))
    (liveMap :
      (K → F2) →ₗ[F2] (data.source.simultaneousLiveIndex → F2))
    (hlive : data.paperLiveMap (rows' s) = liveMap.comp sourceMap)
    (frequency : Fin idx.1 → V) :
    dualFrequencyAction liveMap
        (dualFrequencyAction sourceMap
          ((Q.dualFrequencyEquiv V).symm frequency)) =
      MainTheorem.Eq30.paperRowSourceLiveFrequency data rows s frequency := by
  rw [dualFrequencyAction_comp]
  rw [← hlive]
  unfold MainTheorem.Eq30.paperRowSourceLiveFrequency
  rw [hcomp, data.paperLiveMap_comp, ← dualFrequencyAction_comp]
  have hinverse :
      dualFrequencyAction
          (Q : (Fin idx.1 → F2) →ₗ[F2] (Fin idx.1 → F2))
          ((Q.dualFrequencyEquiv V).symm frequency) = frequency := by
    exact (Q.dualFrequencyEquiv V).apply_symm_apply frequency
  exact congrArg (dualFrequencyAction (data.paperLiveMap (rows s))) hinverse

/-- A same-rowspace change of row representative leaves the paper-row source
fiber unchanged at a fixed simultaneous live frequency.  Unlike
`normalizedSourceFiber_eq_paperRowSourceFiber`, no injectivity hypothesis is
needed here: the live frequency is never transported, only the underlying
ambient row-frequency variable is reindexed through the row-basis change and
back via `paperRowSourceFiber_comp`. -/
theorem MainTheorem.Eq30.paperRowSourceFiber_eq_rowSpaceChange
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (hBasis : BasisInvariant F)
    (rows rows' : Fin 4 →
      FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4) (Q : FullRowRankMap (Fin idx.1) (Fin idx.1))
    (hcomp : rows' s = (rows s).comp Q)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (liveTarget : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.paperRowSourceFiber data B F rows' s static liveTarget =
      MainTheorem.Eq30.paperRowSourceFiber data B F rows s static liveTarget := by
  unfold MainTheorem.Eq30.paperRowSourceFiber
  rw [MainTheorem.Eq30.paperRowSourceFiber_comp
    data B F hBasis rows rows' s Q hcomp]
  apply congrArg
    (fun frequencyMap =>
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows s static)
        frequencyMap liveTarget)
  funext frequency
  unfold MainTheorem.Eq30.paperRowSourceLiveFrequency
  rw [hcomp, data.paperLiveMap_comp, ← dualFrequencyAction_comp]
  have hinverse :
      dualFrequencyAction
          (Q : (Fin idx.1 → F2) →ₗ[F2] (Fin idx.1 → F2))
          ((Q.dualFrequencyEquiv V).symm frequency) = frequency := by
    exact (Q.dualFrequencyEquiv V).apply_symm_apply frequency
  rw [hinverse]

/-- Summing the normalized source fibers (over a source index `K`) over one simultaneous
live-frequency fiber gives the corresponding canonical paper-row fiber.  This is the signed
regrouping used before the `M₁`/`M₃` squares of `Term₁` in (30) are formed. -/
theorem MainTheorem.Eq30.normalizedSourceFibers_sum_eq_paperRowSourceFiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    {K : Type u} [Fintype K] [DecidableEq K]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (hBasis : BasisInvariant F)
    (rows rows' : Fin 4 →
      FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4) (Q : FullRowRankMap (Fin idx.1) (Fin idx.1))
    (hcomp : rows' s = (rows s).comp Q)
    (sourceMap : (Fin idx.1 → F2) →ₗ[F2] (K → F2))
    (liveMap :
      (K → F2) →ₗ[F2] (data.source.simultaneousLiveIndex → F2))
    (hlive : data.paperLiveMap (rows' s) = liveMap.comp sourceMap)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (liveTarget : data.source.simultaneousLiveIndex → V) :
    (∑ sourceTarget : K → V,
        deltaFiberValue
            (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows' s static)
            (dualFrequencyAction sourceMap) sourceTarget *
          if dualFrequencyAction liveMap sourceTarget = liveTarget then 1 else 0) =
      MainTheorem.Eq30.paperRowSourceFiber
        data B F rows s static liveTarget := by
  classical
  let amplitude : (Fin idx.1 → V) → ℝ :=
    MainTheorem.Eq30.paperRowSourceAmplitude data B F rows' s static
  let source : (Fin idx.1 → V) → (K → V) :=
    dualFrequencyAction sourceMap
  calc
    (∑ sourceTarget : K → V,
        deltaFiberValue amplitude source sourceTarget *
          if dualFrequencyAction liveMap sourceTarget = liveTarget then 1 else 0) =
        deltaFiberValue amplitude
          (fun frequency => dualFrequencyAction liveMap (source frequency))
          liveTarget := by
            rw [sum_deltaFiberValue_mul]
            unfold deltaFiberValue
            apply Finset.sum_congr rfl
            intro frequency _
            by_cases hfrequency :
                dualFrequencyAction liveMap (source frequency) = liveTarget
            · simp [hfrequency]
            · simp [hfrequency]
    _ = MainTheorem.Eq30.paperRowSourceFiber
          data B F rows' s static liveTarget := by
            unfold MainTheorem.Eq30.paperRowSourceFiber
            apply congrArg
              (fun frequencyMap => deltaFiberValue amplitude frequencyMap liveTarget)
            funext frequency
            unfold source
            rw [dualFrequencyAction_comp, ← hlive]
            rfl
    _ = MainTheorem.Eq30.paperRowSourceFiber
          data B F rows s static liveTarget := by
            unfold MainTheorem.Eq30.paperRowSourceFiber
            rw [MainTheorem.Eq30.paperRowSourceFiber_comp
              data B F hBasis rows rows' s Q hcomp]
            apply congrArg
              (fun frequencyMap =>
                deltaFiberValue
                  (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows s static)
                  frequencyMap liveTarget)
            funext frequency
            unfold MainTheorem.Eq30.paperRowSourceLiveFrequency
            rw [hcomp, data.paperLiveMap_comp, ← dualFrequencyAction_comp]
            have hinverse :
                dualFrequencyAction
                    (Q : (Fin idx.1 → F2) →ₗ[F2] (Fin idx.1 → F2))
                    ((Q.dualFrequencyEquiv V).symm frequency) = frequency := by
              exact (Q.dualFrequencyEquiv V).apply_symm_apply frequency
            rw [hinverse]

/-- When the source embedding is injective on dual frequencies, one normalized
source fiber is already the corresponding canonical paper-row live fiber.
Unlike the summed transport above, this keeps the individual source target
needed by the shared-frequency square in Lemmas 7.2 and 7.3. -/
theorem MainTheorem.Eq30.normalizedSourceFiber_eq_paperRowSourceFiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    {K : Type u} [Fintype K] [DecidableEq K]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (hBasis : BasisInvariant F)
    (rows rows' : Fin 4 →
      FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4) (Q : FullRowRankMap (Fin idx.1) (Fin idx.1))
    (hcomp : rows' s = (rows s).comp Q)
    (sourceMap : (Fin idx.1 → F2) →ₗ[F2] (K → F2))
    (liveMap :
      (K → F2) →ₗ[F2] (data.source.simultaneousLiveIndex → F2))
    (hlive : data.paperLiveMap (rows' s) = liveMap.comp sourceMap)
    (hinjective : Function.Injective (dualFrequencyAction liveMap (V := V)))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (sourceTarget : K → V) :
    deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows' s static)
        (dualFrequencyAction sourceMap) sourceTarget =
      MainTheorem.Eq30.paperRowSourceFiber data B F rows s static
        (dualFrequencyAction liveMap sourceTarget) := by
  classical
  rw [← MainTheorem.Eq30.normalizedSourceFibers_sum_eq_paperRowSourceFiber
    data B F hBasis rows rows' s Q hcomp sourceMap liveMap hlive static]
  simp [hinjective.eq_iff]

end Grassmann.Pseudorandom
