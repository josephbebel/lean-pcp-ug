import Grassmann.Pseudorandom.Basis26.ThirdRowSupport.VSupport
import Grassmann.Pseudorandom.Eq30.Psi.Support
import Grassmann.Pseudorandom.Eq30.StaticBatch.Basic
import Grassmann.Pseudorandom.Eq30.StaticBatch.VBlock

/-!
# The `M₃` square does not depend on the static `v` block

`Basis26.Source.basis26ThirdRowV_eq_zero` states that every vector of the rowspace of the third
row `M₃` has zero basis-(26) coordinate on the static `v` block. Following the same three steps as
for `Ψ₇b` (`Eq30.Psi.Support`), this file transfers that fact, for equation (30) of the proof of
Lemma 7.2 of Khot–Minzer–Safra (ECCC TR18-006), to:

* the paper coordinates: `thirdRow_v_coordinate_eq_zero`;
* the dual source frequency: `thirdRowSourceStaticFrequency_v_eq_zero`;
* the row amplitude and its `δ`-fibers: `paperRowSourceAmplitude_eq_of_v`,
  `deltaFiberValue_paperRowSourceAmplitude_eq_of_v`, and in static batch coordinates
  `thirdRowFiber_v_invariant`.

The character step uses the general support lemma `hCharacter_eq_of_frequency_zero_on_diff`
instead of the `Left ⊕ Right` split used for `Ψ₇b`, since the `v` block is nested seven levels deep
inside `CleanKAmbientStaticIndex`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe u v w

/-- A character is unchanged when, at every coordinate, either the two
assignments agree or the frequency vanishes. -/
theorem hCharacter_eq_of_frequency_zero_on_diff
    {ι : Type u} {V : Type v} [Fintype ι] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (frequency : ι → V) (x y : HVertex ι V)
    (h : ∀ i, x i = y i ∨ frequency i = 0) :
    hCharacter B frequency x = hCharacter B frequency y := by
  classical
  unfold hCharacter
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rcases h i with hi | hi
  · rw [hi]
  · rw [hi]
    simp [walsh]

variable {l : ℕ} {idx : Fin (l + 1)}
  {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- Every vector of a same-rowspace `M₃` representative has zero coordinate on
the paper `v` block.  The `v` analogue of
`MainTheorem.Eq30.thirdRow_psi_coordinate_eq_zero`. -/
theorem MainTheorem.Eq30.thirdRow_v_coordinate_eq_zero
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hC : (data.paperRows hnormal 2).rowSpace = C.rowSpace)
    (x : Fin idx.1 → F2)
    (j : Fin (NormalForm.BlockCounts.coreIntersectionCount A)) :
    ((C : (Fin idx.1 → F2) →ₗ[F2]
        (Fin data.paperDimension → F2)) x)
        (data.paperSplit.symm
          (Sum.inl (data.source.vStaticIndex A j))) = 0 := by
  have hx :
      ((C : (Fin idx.1 → F2) →ₗ[F2]
        (Fin data.paperDimension → F2)) x) ∈
        (data.paperRows hnormal 2).rowSpace := by
    rw [hC]
    exact LinearMap.mem_range_self
      (C : (Fin idx.1 → F2) →ₗ[F2] (Fin data.paperDimension → F2)) x
  change ((C : (Fin idx.1 → F2) →ₗ[F2]
      (Fin data.paperDimension → F2)) x) ∈
    (data.paperRow hnormal (data.HN.normalForm.C 2)).rowSpace at hx
  rw [data.paperRow_rowSpace] at hx
  rcases hx with ⟨z, hz, hzx⟩
  rw [← hzx]
  exact (data.paperCoordinateEquiv_apply_static hnormal z
      (data.source.vStaticIndex A j)).trans
    (data.source.basis26ThirdRowV_eq_zero A hnormal data.hUsup
      ⟨z, data.HN.normalForm.rowSpace_eq 2 ▸ hz⟩ j)

/-- The third row's dual source frequency is zero on every static `v`
coordinate. -/
theorem MainTheorem.Eq30.thirdRowSourceStaticFrequency_v_eq_zero
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (frequency : Fin idx.1 → V)
    (j : Fin (NormalForm.BlockCounts.coreIntersectionCount A)) :
    MainTheorem.Eq30.paperRowSourceStaticFrequency
        data rows 2 frequency (data.source.vStaticIndex A j) = 0 := by
  classical
  unfold MainTheorem.Eq30.paperRowSourceStaticFrequency dualFrequencyAction
  apply Finset.sum_eq_zero
  intro k _
  rw [MainTheorem.Boundary.commonAmbientCoeffMap]
  rw [MainTheorem.Eq30.thirdRow_v_coordinate_eq_zero
    data hnormal (rows 2) (hrows 2) (Pi.single k 1) j]
  simp

/-- The `M₃` row amplitude is unchanged by any static assignment change
confined to the `v` block. -/
theorem MainTheorem.Eq30.paperRowSourceAmplitude_eq_of_v
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (static static' : HVertex (data.source.simultaneousStaticIndex A) V)
    (hdiff : ∀ i, static i = static' i ∨
      ∃ j : Fin (NormalForm.BlockCounts.coreIntersectionCount A),
        i = data.source.vStaticIndex A j)
    (frequency : Fin idx.1 → V) :
    MainTheorem.Eq30.paperRowSourceAmplitude
        data B F rows 2 static frequency =
      MainTheorem.Eq30.paperRowSourceAmplitude
        data B F rows 2 static' frequency := by
  unfold MainTheorem.Eq30.paperRowSourceAmplitude
  refine congrArg (fun character =>
    fourierCoeff B (theorem213ZoomLevelTable F idx) frequency * character) ?_
  refine hCharacter_eq_of_frequency_zero_on_diff B _ static static' ?_
  intro i
  rcases hdiff i with h | ⟨j, hj⟩
  · exact Or.inl h
  · refine Or.inr ?_
    subst hj
    exact MainTheorem.Eq30.thirdRowSourceStaticFrequency_v_eq_zero
      data hnormal rows hrows frequency j

/-- Every `δ`-fiber of the `M₃` amplitudes is unchanged by a static assignment
change confined to the `v` block. -/
theorem MainTheorem.Eq30.deltaFiberValue_paperRowSourceAmplitude_eq_of_v
    {Target : Type w} [DecidableEq Target]
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (static static' : HVertex (data.source.simultaneousStaticIndex A) V)
    (hdiff : ∀ i, static i = static' i ∨
      ∃ j : Fin (NormalForm.BlockCounts.coreIntersectionCount A),
        i = data.source.vStaticIndex A j)
    (sourceFrequency : (Fin idx.1 → V) → Target) (target : Target) :
    deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2 static)
        sourceFrequency target =
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2 static')
        sourceFrequency target := by
  classical
  unfold deltaFiberValue
  refine Finset.sum_congr rfl (fun frequency _ => ?_)
  rw [MainTheorem.Eq30.paperRowSourceAmplitude_eq_of_v
    data hnormal B F rows hrows static static' hdiff frequency]

/-- The `M₃` fiber, in the static batch coordinates before Step 3 of §5.5, is unchanged when the
static core is changed only on its `v` slot.

This is the statement "λ₃ does not depend on `v`" in the proof of Lemma 7.2 of TR18-006, in the
batch coordinates. It also covers the paper's `r(1)\r(3) = r₁₂₄`, whose directions lie inside the
same `v` block. -/
theorem MainTheorem.Eq30.thirdRowFiber_v_invariant
    {Target : Type w} [DecidableEq Target]
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (core core' : CleanKStaticCoreAssignment V
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
      (NormalForm.BlockCounts.pureRightCount A))
    (hcore : ∀ c, (∀ j : Fin (NormalForm.BlockCounts.coreIntersectionCount A),
        c ≠ Sum.inl (Sum.inl (Sum.inr j))) → core c = core' c)
    (pOmega qOmega : CleanKStaticOmegaAssignment V data.source.omega1Count
      data.source.omega2Count)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (sourceFrequency : (Fin idx.1 → V) → Target) (target : Target) :
    deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2
          (MainTheorem.Eq30.staticAssignmentOfBatches data V
            ((core, pOmega), qOmega) gammaBarValues psiValues deltaP deltaQ))
        sourceFrequency target =
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2
          (MainTheorem.Eq30.staticAssignmentOfBatches data V
            ((core', pOmega), qOmega) gammaBarValues psiValues deltaP deltaQ))
        sourceFrequency target := by
  classical
  refine MainTheorem.Eq30.deltaFiberValue_paperRowSourceAmplitude_eq_of_v
    data hnormal B F rows hrows _ _ ?_ sourceFrequency target
  intro i
  by_cases hi : ∃ j : Fin (NormalForm.BlockCounts.coreIntersectionCount A),
      i = data.source.vStaticIndex A j
  · exact Or.inr hi
  · refine Or.inl ?_
    unfold MainTheorem.Eq30.staticAssignmentOfBatches
    exact cleanKStaticBatchAssignmentEquiv_symm_nonV
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      data.source.deltaTailCount data.source.omega1Count
      data.source.omega2Count
      (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
      (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
      (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount V
      core core' hcore pOmega qOmega gammaBarValues psiValues deltaP deltaQ i
      (fun j hj => hi ⟨j, hj⟩)

end Grassmann.Pseudorandom
