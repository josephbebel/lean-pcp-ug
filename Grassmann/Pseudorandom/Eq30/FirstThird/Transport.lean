import Grassmann.Pseudorandom.Eq30.FirstThird.Mass
import Grassmann.Pseudorandom.Eq30.RowBasisTransport
import Grassmann.Pseudorandom.Lemma72.Kernel.RowRepresentativeCovariance
import Grassmann.Pseudorandom.RowSpace.Pairwise

/-!
# Representative transport for the M1 and M3 masses of equation (30)

The M1 and M3 private-Delta square masses of equation (30) (Khot–Minzer–Safra, *Pseudorandom
sets in Grassmann graph have near-perfect expansion*, ECCC TR18-006), which enter the bound of
`Term₁` in Lemma 7.2, are the squares of the `M₁` and `M₃` coefficients averaged over a private
batch of `Δ[2:m]` coordinates. They are computed at a chosen representative of each row,
whose live map (its coefficients on the live `K` variables) factors through the `K₁` or `K₃`
map. This file shows that they equal the same masses at the canonical
paper rows, for each fixed source frequency (`firstSquareMass_eq_paperRow`,
`thirdSquareMass_eq_paperRow`), and that a batch Fourier coefficient at any representative with
the canonical row space equals the canonical paper-row source fiber
(`paperBatchFourierCoeff_eq_paperRowSourceFiber_paperRows`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The first-row private-Delta square mass at a representative `rows 0` with the canonical row
space, whose live map factors through the K1 map, equals the same mass at the canonical paper
row. -/
theorem MainTheorem.Eq30.firstSquareMass_eq_paperRow
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (hBasis : BasisInvariant F)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrow : (data.paperRows hnormal 0).rowSpace = (rows 0).rowSpace)
    (hfirst : data.paperLiveMap (rows 0) =
      (Basis26.FirstRow.k1Map data).comp (Basis26.FirstRow.sourceMap data))
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (frequency : MainTheorem.Eq30.K1Frequency data V) :
    Probability.avg (MainTheorem.Eq30.firstDeltaFiberSquare
        data B F rows outer gammaBarValues frequency) =
      Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
        MainTheorem.Eq30.paperRowSourceFiber data B F
            (data.paperRows hnormal) 0
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues 0 delta 0)
            (dualFrequencyAction (Basis26.FirstRow.k1Map data) frequency) ^ 2) := by
  classical
  let Q1 := FullRowRankMap.rowSpaceChangeFullRowRankMap
    (data.paperRows hnormal 0) (rows 0) hrow
  have hcomp1 : rows 0 = (data.paperRows hnormal 0).comp Q1 := by
    exact (FullRowRankMap.comp_rowSpaceChangeFullRowRankMap
      (data.paperRows hnormal 0) (rows 0) hrow).symm
  have hinjective1 :
      Function.Injective
        (dualFrequencyAction (Basis26.FirstRow.k1Map data) (V := V)) := by
    unfold Basis26.FirstRow.k1Map
    exact dualFrequencyAction_eq29ClearedK1Map_injective
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count
  unfold MainTheorem.Eq30.firstDeltaFiberSquare
  apply congrArg Probability.avg
  funext delta
  apply congrArg (fun value : ℝ => value ^ 2)
  exact MainTheorem.Eq30.normalizedSourceFiber_eq_paperRowSourceFiber
    data B F hBasis (data.paperRows hnormal) rows 0 Q1 hcomp1
    (Basis26.FirstRow.sourceMap data) (Basis26.FirstRow.k1Map data)
    hfirst hinjective1
    (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
      gammaBarValues 0 delta 0)
    frequency

/-- The third-row private-Delta square mass at a representative `rows 2` with the canonical row
space, whose live map factors through the K3 map, equals the same mass at the canonical paper
row. -/
theorem MainTheorem.Eq30.thirdSquareMass_eq_paperRow
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (hBasis : BasisInvariant F)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrow : (data.paperRows hnormal 2).rowSpace = (rows 2).rowSpace)
    (hthird : data.paperLiveMap (rows 2) =
      (Basis26.ThirdRow.k3Map data).comp
        (Basis26.ThirdRow.sourceMap data hnormal))
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (frequency : MainTheorem.Eq30.K3Frequency data V) :
    Probability.avg (MainTheorem.Eq30.thirdDeltaFiberSquare
        data hnormal B F rows outer gammaBarValues frequency) =
      Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
        MainTheorem.Eq30.paperRowSourceFiber data B F
            (data.paperRows hnormal) 2
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues 0 0 delta)
            (dualFrequencyAction
              (Basis26.ThirdRow.k3Map data) frequency) ^ 2) := by
  classical
  let Q3 := FullRowRankMap.rowSpaceChangeFullRowRankMap
    (data.paperRows hnormal 2) (rows 2) hrow
  have hcomp3 : rows 2 = (data.paperRows hnormal 2).comp Q3 := by
    exact (FullRowRankMap.comp_rowSpaceChangeFullRowRankMap
      (data.paperRows hnormal 2) (rows 2) hrow).symm
  have hinjective3 :
      Function.Injective
        (dualFrequencyAction (Basis26.ThirdRow.k3Map data) (V := V)) := by
    intro first second heq
    apply dualFrequencyAction_eq29ClearedK3Map_injective
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count
    rw [← data.source.dualFrequencyAction_a4YShear_thirdRow
      A hnormal data.hUsup first]
    rw [← data.source.dualFrequencyAction_a4YShear_thirdRow
      A hnormal data.hUsup second]
    exact congrArg
      (dualFrequencyAction
        (data.source.a4YShear A hnormal data.hUsup).toLinearMap)
      heq
  unfold MainTheorem.Eq30.thirdDeltaFiberSquare
  apply congrArg Probability.avg
  funext delta
  apply congrArg (fun value : ℝ => value ^ 2)
  exact MainTheorem.Eq30.normalizedSourceFiber_eq_paperRowSourceFiber
    data B F hBasis (data.paperRows hnormal) rows 2 Q3 hcomp3
    (Basis26.ThirdRow.sourceMap data hnormal)
    (Basis26.ThirdRow.k3Map data) hthird hinjective3
    (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
      gammaBarValues 0 0 delta)
    frequency

/-- At a fixed representative `rows`, the batch Fourier coefficient `paperBatchFourierCoeff`
equals the paper-row source fiber for the same `rows` and the static assignment assembled from
the batches. -/
theorem MainTheorem.Eq30.paperBatchFourierCoeff_eq_paperRowSourceFiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (row : Fin 4) (frequency : data.source.simultaneousLiveIndex → V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V) :
    MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer gammaBarValues
        deltaP deltaQ row frequency psiValues =
      MainTheorem.Eq30.paperRowSourceFiber data B F rows row
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
          psiValues deltaP deltaQ)
        frequency := by
  unfold MainTheorem.Eq30.paperBatchFourierCoeff
  exact MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
    data B hB F rows row _ frequency

/-- At any representative `rows` whose row has the canonical row space, the batch Fourier
coefficient equals the canonical paper-row source fiber at the same live frequency. Only
row-space equality is assumed, no factorization of the live map. -/
theorem MainTheorem.Eq30.paperBatchFourierCoeff_eq_paperRowSourceFiber_paperRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (hBasis : BasisInvariant F)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (row : Fin 4)
    (hrow : (data.paperRows hnormal row).rowSpace = (rows row).rowSpace)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (frequency : data.source.simultaneousLiveIndex → V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V) :
    MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer gammaBarValues
        deltaP deltaQ row frequency psiValues =
      MainTheorem.Eq30.paperRowSourceFiber data B F (data.paperRows hnormal) row
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
          psiValues deltaP deltaQ)
        frequency := by
  let Q := FullRowRankMap.rowSpaceChangeFullRowRankMap
    (data.paperRows hnormal row) (rows row) hrow
  have hcomp : rows row = (data.paperRows hnormal row).comp Q :=
    (FullRowRankMap.comp_rowSpaceChangeFullRowRankMap
      (data.paperRows hnormal row) (rows row) hrow).symm
  rw [MainTheorem.Eq30.paperBatchFourierCoeff_eq_paperRowSourceFiber
    data B hB F rows outer gammaBarValues deltaP deltaQ row frequency psiValues]
  exact MainTheorem.Eq30.paperRowSourceFiber_eq_rowSpaceChange
    data B F hBasis (data.paperRows hnormal) rows row Q hcomp _ frequency

/-! ### Remark: the K1 residual shift cannot be removed by averaging

Consider the identity
`E_{γ̄,Δ}[paperRowSourceFiber (δ₁-shifted K1 frequency) ^ 2] =
  E_{γ̄,Δ}[paperRowSourceFiber (unshifted K1 frequency) ^ 2]`
in the semantic batch coordinates (the K1 case of identifying the first/third batch mass with
the Lemma 7.2 role mass). It does not follow from averaging. Both frequency maps are additive,
so the fibre over a live frequency `t` is a coset `f_t + K` of `K = ker liveMap₀`, and the
averaged square equals `∑_{k,k' ∈ K} G (k+k') · zoom (f_t+k) · zoom (f_t+k')` with `G`
independent of `t`. Since `theorem213ZoomLevelTable F idx` can be an arbitrary function and the
Fourier transform is invertible for orthogonal `B`, concentrating `zoom` at a single frequency
makes one side `1` and the other `0`. So the identity is equivalent to the vanishing of the K1
residual live shift (`Basis26.FourthRow.a2SigmaYTail` at the live copies `Y₁, Y₂, Y₅` of
`y_{Φ₁}, y_{Φ₂}, y_{Φ₅}`), as in the
final coordinates (`Grassmann.Pseudorandom.Lemma72.FinalTermOneIdentification`). The
identification of the first term uses the paper's change of variables in the shared slot
instead (`Grassmann.Pseudorandom.Lemma72.TradedTermOneIdentification`).
-/
end Grassmann.Pseudorandom
