import Grassmann.Pseudorandom.Eq30.Diagonal.CanonicalSource
import Grassmann.Pseudorandom.Eq30.FourthRow
import Grassmann.Pseudorandom.Eq30.Diagonal.RestrictedRowPullback

/-!
# Summing the fourth-source fiber over the static targets

This file proves two finite-Fubini identities for the fourth row of equation (30) in
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006). Summing the M4 fiber of the complete `K4 ⊕ Static` source over every static target
gives the fiber of the projected K4 source map (`sum_fourthStaticFiber_eq_k4Fiber`), and the
Fourier coefficient of the K4-restricted factor is the signed sum of the complete fourth-source
coefficients over the static frequency (`fourierCoeff_restrictedFourthK4_eq_sum_complete`).
In equation (30) the static targets correspond to the paper's `Qt` frequency and stay outside
the M4 square.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- Summing the complete M4 fiber over every static target gives the fiber of the projected K4
source map. -/
theorem MainTheorem.Eq30.sum_fourthStaticFiber_eq_k4Fiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (k4 : Basis26.FourthRow.K4Index data.source.sharedA2
      data.source.finePartition → V) :
    (letI : Fintype
        (Basis26.FourthRow.StaticIndex data.source.sharedA2
          data.source.finePartition → V) := Fintype.ofFinite _
      ∑ fourthStatic,
        deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 3 static)
          (MainTheorem.Eq30.Canonical.fourthSource data hnormal)
          (Sum.elim k4 fourthStatic)) =
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 3 static)
        (fun frequency k =>
          MainTheorem.Eq30.Canonical.fourthSource data hnormal frequency
            (Sum.inl k))
        k4 := by
  classical
  let : Fintype
      (Basis26.FourthRow.StaticIndex data.source.sharedA2
        data.source.finePartition → V) :=
    Fintype.ofFinite _
  change (∑ fourthStatic,
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 3 static)
        (MainTheorem.Eq30.Canonical.fourthSource data hnormal)
        (Sum.elim k4 fourthStatic)) = _
  unfold deltaFiberValue
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro frequency _
  by_cases hk4 :
      (fun k => MainTheorem.Eq30.Canonical.fourthSource data hnormal frequency
        (Sum.inl k)) = k4
  · let fourthStatic :
        Basis26.FourthRow.StaticIndex data.source.sharedA2
            data.source.finePartition → V :=
      fun k => MainTheorem.Eq30.Canonical.fourthSource data hnormal frequency
        (Sum.inr k)
    have hfrequency :
        MainTheorem.Eq30.Canonical.fourthSource data hnormal frequency =
          Sum.elim k4 fourthStatic := by
      funext k
      rcases k with k | k
      · exact congrFun hk4 k
      · rfl
    rw [hfrequency, ite_eq_left hk4]
    have helim (other :
        Basis26.FourthRow.StaticIndex data.source.sharedA2
          data.source.finePartition → V) :
        Sum.elim k4 fourthStatic = Sum.elim k4 other ↔
          other = fourthStatic := by
      constructor
      · intro heq
        funext k
        exact (congrFun heq (Sum.inr k)).symm
      · rintro rfl
        rfl
    simp_rw [helim]
    simp
  · have hfrequency
        (fourthStatic :
          Basis26.FourthRow.StaticIndex data.source.sharedA2
            data.source.finePartition → V) :
        MainTheorem.Eq30.Canonical.fourthSource data hnormal frequency ≠
          Sum.elim k4 fourthStatic := by
      intro h
      apply hk4
      funext k
      exact congrFun h (Sum.inl k)
    rw [ite_eq_right hk4]
    apply Finset.sum_eq_zero
    intro fourthStatic _
    rw [ite_eq_right (hfrequency fourthStatic)]

/-- The Fourier coefficient of the K4-restricted fourth-row factor at `k4` is the sum, over the
static frequency, of the complete fourth-source Fourier coefficients at `Sum.elim k4 _`. -/
theorem MainTheorem.Eq30.fourierCoeff_restrictedFourthK4_eq_sum_complete
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (k4 : Basis26.FourthRow.K4Index data.source.sharedA2
      data.source.finePartition → V) :
    fourierCoeff B
        (MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 3)
          (data.fourthK4SourceMap hnormal) static)
        k4 =
      (letI : Fintype
          (Basis26.FourthRow.StaticIndex data.source.sharedA2
            data.source.finePartition → V) := Fintype.ofFinite _
        ∑ fourthStatic,
          fourierCoeff B
            (MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 3)
              (data.fourthCoefficientSourceMap hnormal) static)
            (Sum.elim k4 fourthStatic)) := by
  classical
  rw [MainTheorem.Eq30.restrictedPaperRowFactor_fourierCoeff_eq_sourceFiber
    data B hB F rows 3 (data.fourthK4SourceMap hnormal) static]
  simp_rw [
    MainTheorem.Eq30.restrictedPaperRowFactor_fourierCoeff_eq_sourceFiber
      data B hB F rows 3 (data.fourthCoefficientSourceMap hnormal) static]
  symm
  exact MainTheorem.Eq30.sum_fourthStaticFiber_eq_k4Fiber
    data hnormal B F rows static k4

end Grassmann.Pseudorandom
