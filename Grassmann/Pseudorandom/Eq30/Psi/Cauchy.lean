import Grassmann.Pseudorandom.Eq30.StaticBatch.Basic
import Grassmann.Pseudorandom.Eq30.Physical.SourceDiagonal
import Grassmann.Pseudorandom.Average.Bookkeeping

/-!
# Cauchy–Schwarz over `Psi7b` for one frequency tuple

Part of the proof of equation (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). For one frequency tuple of the equation-(29)
reindexing, the `M₁` and `M₃` fiber values do not depend on the `Psi7b` values, so Cauchy–Schwarz
over `Psi7b` applies to the `M₂` and `M₄` fiber values. The same step at the level of Fourier
coefficients is in `Grassmann.Pseudorandom.Eq30.Psi.CoefficientCauchy`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- A frequency tuple of the equation-(29) reindexing: the cleared equation-(29) frequencies of the
four rows together with a static fourth-row frequency (`Eq29.FullFourthSource`). -/
abbrev MainTheorem.Eq30.SourceTuple
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  Eq29.FullFourthSource V
    (Basis26.FourthRow.StaticIndex data.source.sharedA2 data.source.finePartition)
    data.source.sharedA2.n1 data.source.sharedA2.n2 data.source.sharedA2.n3
    data.source.sharedA2.n4 data.source.sharedA2.n5 data.source.sharedA2.n6
    data.source.a7Rank data.source.a7ComplementCount data.source.delta1Count

/-- For fixed outer, `GammaBar` and private-`Δ` values and one frequency tuple, the `Psi7b` average
of the absolute value of `physicalSourceWeight` is at most
`|M₁ fiber at 0| · √(avg M₂²) · |M₃ fiber at 0| · √(avg M₄²)`. -/
theorem MainTheorem.Eq30.physicalSourceWeight_psi_cauchySchwarz
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (source : MainTheorem.Eq30.SourceTuple data V) :
    let staticAt := fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
        psiValues deltaP deltaQ
    let first := fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 0
          (staticAt psiValues))
        (MainTheorem.Eq30.Canonical.firstSource data) source.1.1
    let second := fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
          (staticAt psiValues))
        (MainTheorem.Eq30.Canonical.secondSource data hnormal) source.1.2.1
    let third := fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2
          (staticAt psiValues))
        (MainTheorem.Eq30.Canonical.thirdSource data hnormal) source.1.2.2.1
    let fourth := fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 3
          (staticAt psiValues))
        (MainTheorem.Eq30.Canonical.fourthSource data hnormal)
        (data.source.completeFourthFrequency source)
    Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        |MainTheorem.Eq30.physicalSourceWeight data hnormal B F rows
          (staticAt psiValues) source|) ≤
      |first 0| * Real.sqrt (Probability.avg (fun psiValues => second psiValues ^ 2)) *
        |third 0| * Real.sqrt (Probability.avg (fun psiValues => fourth psiValues ^ 2)) := by
  dsimp only
  have hfirst (psiValues : MainTheorem.Eq30.StaticPsi data V) :
      deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 0
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues psiValues deltaP deltaQ))
          (MainTheorem.Eq30.Canonical.firstSource data) source.1.1 =
        deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 0
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues 0 deltaP deltaQ))
          (MainTheorem.Eq30.Canonical.firstSource data) source.1.1 := by
    exact MainTheorem.Eq30.paperRowDeltaFiber_staticBatches_psi_independent
      data hnormal B F rows hrows 0 (Or.inl rfl) outer gammaBarValues
      psiValues 0 deltaP deltaQ (MainTheorem.Eq30.Canonical.firstSource data)
      source.1.1
  have hthird (psiValues : MainTheorem.Eq30.StaticPsi data V) :
      deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues psiValues deltaP deltaQ))
          (MainTheorem.Eq30.Canonical.thirdSource data hnormal) source.1.2.2.1 =
        deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues 0 deltaP deltaQ))
          (MainTheorem.Eq30.Canonical.thirdSource data hnormal) source.1.2.2.1 := by
    exact MainTheorem.Eq30.paperRowDeltaFiber_staticBatches_psi_independent
      data hnormal B F rows hrows 2 (Or.inr rfl) outer gammaBarValues
      psiValues 0 deltaP deltaQ
      (MainTheorem.Eq30.Canonical.thirdSource data hnormal) source.1.2.2.1
  rw [show (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      |MainTheorem.Eq30.physicalSourceWeight data hnormal B F rows
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
          psiValues deltaP deltaQ) source|) =
      (fun psiValues =>
        |deltaFiberValue
            (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 0
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues 0 deltaP deltaQ))
            (MainTheorem.Eq30.Canonical.firstSource data) source.1.1| *
          |deltaFiberValue
            (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues psiValues deltaP deltaQ))
            (MainTheorem.Eq30.Canonical.secondSource data hnormal) source.1.2.1| *
          |deltaFiberValue
            (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues 0 deltaP deltaQ))
            (MainTheorem.Eq30.Canonical.thirdSource data hnormal) source.1.2.2.1| *
          |deltaFiberValue
            (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 3
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues psiValues deltaP deltaQ))
            (MainTheorem.Eq30.Canonical.fourthSource data hnormal)
            (data.source.completeFourthFrequency source)|) by
    funext psiValues
    unfold MainTheorem.Eq30.physicalSourceWeight
    rw [hfirst psiValues, hthird psiValues]
    simp only [abs_mul]
    ring]
  exact avg_const_abs_mul_abs_mul_le_const_mul_sqrt_avg_sq_mul _ _ _ _

end Grassmann.Pseudorandom
