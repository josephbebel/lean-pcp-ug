import Grassmann.Pseudorandom.Eq30.FourthRange.Recovery
import Grassmann.Pseudorandom.Eq30.FourthSource.HeadRecovery
import Grassmann.Pseudorandom.Eq30.FourthSource.LiveImageVanishing
import Grassmann.Pseudorandom.Lemma72.RoleSupport.FirstResidualPQSupport

/-!
# Recovery of the fourth-row live source

The clean pivots recover all three constituent coordinate families of the
`K4` block. Since the fourth live map kills the static block, its kernel
consists exactly of the static sources.
-/

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
  (hnormal : ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
  (hUsup :
    NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
  (source : Basis26.Source A hPairDis)

/-- The fourth-source live map is injective on the pure `K4` block. -/
theorem Basis26.Source.fourthSourceLiveMap_k4_injective :
    Function.Injective
      (fun k : Basis26.FourthRow.K4Index source.sharedA2 source.finePartition → F2 =>
        source.fourthSourceLiveMap A hnormal hUsup (Sum.elim k 0)) := by
  intro k k' h
  funext c
  rcases c with head | (a7 | d)
  · have hpivot := congrFun h (source.fourthHeadLivePivot head)
    simpa only [source.fourthSourceLiveMap_apply_headLivePivot A hnormal hUsup,
      Sum.elim_inl] using hpivot
  · have hpivot := congrFun h (Sum.inr (cleanKPQ_Z0Index a7))
    simpa only [source.fourthSourceLiveMap_apply_a7RangeZ A hnormal hUsup,
      Sum.elim_inl] using hpivot
  · let e := Basis26.FourthRow.deltaOneIndexEquiv source.finePartition
    obtain ⟨j, rfl⟩ := e.surjective d
    have hpivot := congrFun h (Sum.inr (cleanKPQ_P1Index (source.deltaOneIndexEquiv j)))
    simpa only [source.fourthSourceLiveMap_k4_deltaOneP A hnormal hUsup] using hpivot

/-- Equality of live readouts is equivalent to equality of the `K4` coordinates. -/
theorem Basis26.Source.fourthSourceLiveMap_eq_iff
    (f g : Basis26.FourthRow.CoefficientSplitIndex source.sharedA2 source.finePartition → F2) :
    source.fourthSourceLiveMap A hnormal hUsup f =
      source.fourthSourceLiveMap A hnormal hUsup g ↔
      (fun c => f (Sum.inl c)) = fun c => g (Sum.inl c) := by
  have split (v : Basis26.FourthRow.CoefficientSplitIndex source.sharedA2 source.finePartition → F2) :
      v = Sum.elim (fun c => v (Sum.inl c))
          (0 : Basis26.FourthRow.StaticIndex source.sharedA2 source.finePartition → F2) +
        Sum.elim (0 : Basis26.FourthRow.K4Index source.sharedA2 source.finePartition → F2)
          (fun c => v (Sum.inr c)) := by
    funext c
    cases c <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_add, add_zero]
  have live (v : Basis26.FourthRow.CoefficientSplitIndex source.sharedA2 source.finePartition → F2) :
      source.fourthSourceLiveMap A hnormal hUsup v =
        source.fourthSourceLiveMap A hnormal hUsup (Sum.elim (fun c => v (Sum.inl c)) 0) := by
    conv_lhs => rw [split v]
    rw [map_add, source.fourthSourceLiveMap_static_eq_zero A hnormal hUsup, add_zero]
  rw [live f, live g]
  exact ⟨fun h => source.fourthSourceLiveMap_k4_injective A hnormal hUsup h, fun h =>
    congrArg (fun k => source.fourthSourceLiveMap A hnormal hUsup (Sum.elim k 0)) h⟩

/-- A shear from the static block to the `K4` block that matches their
live readouts vanishes on every static source. -/
theorem shearFold_eq_zero
    (T : (Basis26.FourthRow.StaticIndex source.sharedA2 source.finePartition → F2) →ₗ[F2]
      (Basis26.FourthRow.K4Index source.sharedA2 source.finePartition → F2))
    (hT : ∀ fs, source.fourthSourceLiveMap A hnormal hUsup (Sum.elim (T fs) 0) =
      source.fourthSourceLiveMap A hnormal hUsup (Sum.elim 0 fs)) :
    T = 0 := by
  apply LinearMap.ext
  intro fs
  have h := (source.fourthSourceLiveMap_eq_iff A hnormal hUsup _ _).mp (hT fs)
  exact h

end Grassmann.Pseudorandom
