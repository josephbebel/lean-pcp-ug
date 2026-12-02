import Grassmann.Pseudorandom.Eq30.SourceMass.CompleteFirstMass
import Grassmann.Pseudorandom.NormalForm.CoordinateBases.FirstThreeRows
import Grassmann.Pseudorandom.Theorem215.Boundary.FourRowSpaceSpanBridge

/-!
# Lemma 7.2 mass in block-ordered first-row coordinates

The physical first/third pair-square mass is unchanged when M1 is presented
in the Lemma 3.20 source order.  This places the signed Term1 mass on the
translated-prefix, static-tail, shared, and private coordinate blocks needed
for the Fourier disintegration.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open NormalForm.Generated

universe v

namespace MainTheorem.Lemma72

section

variable {l : ℕ} {idx : Fin (l + 1)}
variable {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- The equation-(26) rows with M1 replaced by its block-ordered physical basis. -/
noncomputable def orderedFirstEquation26Rows
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    Fin 4 → FullRowRankMap (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A)) :=
  Function.update (construction.physicalEquation26Rows hnormal) 0
    (FullRowRankMap.codomainEquivAction construction.ambientIndexEquiv
      (construction.orderedFirstFinRow hnormal))

/-- Replacing the first row by its block-ordered physical basis preserves the
rowspace of each member of the family. -/
theorem orderedFirstEquation26Rows_rowSpace
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (row : Fin 4) :
    (construction.physicalEquation26Rows hnormal row).rowSpace =
      (orderedFirstEquation26Rows construction hnormal row).rowSpace := by
  classical
  by_cases hr : row = 0
  · subst row
    rw [orderedFirstEquation26Rows, Function.update_self]
    change (construction.equation26Rows 0).rowSpace = _
    rw [congrFun construction.equation26Rows_eq_relabelled 0,
      FullRowRankMap.rowSpace_codomainEquivAction, FullRowRankMap.rowSpace_codomainEquivAction,
      construction.paperRows_orderedFirst_rowSpace hnormal]
  · rw [orderedFirstEquation26Rows, Function.update_of_ne hr]

/-- The signed live square mass after averaging over the outer assignment equals
the physical M1/M3 pair square in the Lemma 3.20 row order. -/
theorem avg_firstThirdLiveSquareMass_eq_orderedFirstPairSquare
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F) :
    Probability.avg (fun outer : HVertex construction.OuterIndex V =>
        MainTheorem.Eq30.firstThirdLiveSquareMass construction hnormal B F outer) =
      MainTheorem.Boundary.commonAmbientPairSqMass F idx
        (orderedFirstEquation26Rows construction hnormal) 0 2 := by
  rw [MainTheorem.Eq30.avg_firstThirdLiveSquareMass_eq_pairSquareMass construction hnormal B hB F]
  exact MainTheorem.Boundary.commonAmbientPairSqMass_eq_of_pair_rowSpace_eq hBasis idx
    (construction.physicalEquation26Rows hnormal) (orderedFirstEquation26Rows construction hnormal)
    (orderedFirstEquation26Rows_rowSpace construction hnormal 0)
    (orderedFirstEquation26Rows_rowSpace construction hnormal 2)

/-- The dual frequency of the first row is the sum over its actual block-ordered
basis vectors. -/
theorem orderedFirstEquation26Rows_frequency
    {V : Type v} [Fintype V] [AddCommMonoid V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (frequency : Fin idx.1 → V) :
    letI := FiniteDimensional.fintypeBasisIndex (construction.firstLemma320Basis hnormal)
    dualFrequencyAction
        (MainTheorem.Boundary.commonAmbientCoeffMap
          (orderedFirstEquation26Rows construction hnormal) 0) frequency =
      fun coordinate ↦ ∑ j : construction.FirstLemma320Index hnormal,
        construction.orderedFirstRowVector hnormal j
          (construction.ambientIndexEquiv.symm coordinate) •
          frequency (construction.firstLemma320SourceEquiv hnormal j) := by
  classical
  let := FiniteDimensional.fintypeBasisIndex (construction.firstLemma320Basis hnormal)
  funext coordinate
  let e := construction.firstLemma320SourceEquiv hnormal
  have hmap : orderedFirstEquation26Rows construction hnormal 0 =
      FullRowRankMap.codomainEquivAction construction.ambientIndexEquiv
        (construction.orderedFirstFinRow hnormal) := by
    rw [orderedFirstEquation26Rows, Function.update_self]
  unfold dualFrequencyAction MainTheorem.Boundary.commonAmbientCoeffMap
  rw [hmap]
  refine Fintype.sum_equiv e.symm _ _ ?_
  intro source
  have hrow := congrFun
    (construction.orderedFirstFinRow_apply_single hnormal (e.symm source))
    (construction.ambientIndexEquiv.symm coordinate)
  have hsource := e.apply_symm_apply source
  change (construction.orderedFirstFinRow hnormal :
    (Fin idx.1 → F2) →ₗ[F2] (construction.AmbientIndex → F2))
      (Pi.single (e (e.symm source)) 1) (construction.ambientIndexEquiv.symm coordinate) = _ at hrow
  rw [hsource] at hrow
  change _ • frequency source = _ • frequency (e (e.symm source))
  rw [hsource]
  exact congrArg (fun c : F2 => c • frequency source) hrow

end

end MainTheorem.Lemma72

end Grassmann.Pseudorandom
