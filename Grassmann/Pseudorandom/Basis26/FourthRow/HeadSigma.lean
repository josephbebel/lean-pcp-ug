import Grassmann.Pseudorandom.Basis26.FourthRow.CoefficientCoordinates
import Grassmann.Pseudorandom.Basis26.FourthRowA7.Aggregate
import Grassmann.Pseudorandom.Basis26.SecondRowZ.Transport
import Grassmann.Pseudorandom.Basis26.FourthRow.SigmaYTailSupport

/-!
# Fourth-row head sigma coordinates

Part of the construction of basis (26) in Khot–Minzer–Safra, "Pseudorandom sets in Grassmann
graph have near-perfect expansion" (ECCC TR18-006), §5.5. The first six fourth-row Lemma A.2
blocks (the head blocks, the families `A₁ … A₆` of basis (19), as opposed to the seventh block
`A₇ = {z_k}` that Step 2 treats separately) carry the clean displayed rows of equation (26)
together with arbitrary form-(18) core `σ` terms; the `A₄` block also carries the
`σ(y_{Φ₁,Φ₅})` tail of equations (19)/(20). This file computes the coordinates of a head lift
through the matched-core (Lemma A.3) and simultaneous A7 coordinate changes (the Step 2 change,
applied to the matched `p` and `q` variables at once), and then through the Step 1 and A11
shears of §5.5 (the A11 shear is Step 3, which moves part of `Span(A₁₁)`, `A₁₁ = {q_j}`, into
`A₁₂`): each is the sum of these `σ` terms, the A11 and Step 1 corrections, and the unchanged
clean row (`Basis26.FourthRow.fullBasisCoordinates_a2Head`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

section

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
variable {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
variable {hPairDis :
  Disjoint
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
variable (S : FinePartition.SevenBlockData A hPairDis)
variable (H : Basis26.FinePartition A hPairDis)

/-- The Lemma A.2 index of one of the six head blocks in the seven-block family. -/
def Basis26.FourthRow.headA2Index
    (head : Basis26.FourthRow.HeadIndex S) : S.a2Index :=
  (Basis26.FourthRow.a2IndexEquivHead
    (n1 := S.n1) (n2 := S.n2) (n3 := S.n3) (n4 := S.n4)
    (n5 := S.n5) (n6 := S.n6) (n7 := S.n7)).symm (Sum.inl head)

/-- The clean displayed row of one of the six head Lemma A.2 blocks, as a vector over the clean
`K_{AYZ}` coordinates (the live `a, y, z` coordinates of Lemma A.2, with the seventh block's
coordinates removed). -/
def Basis26.FourthRow.cleanHeadRow (head : Basis26.FourthRow.HeadIndex S) :
    CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6 →₀ F2 :=
  match head with
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl j)))) =>
      Finsupp.single (cleanKAYZ_A1Index j) 1 +
        Finsupp.single (cleanKAYZ_Y1Index j) 1 +
          Finsupp.single (cleanKAYZ_Z1Index j) 1
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))) =>
      Finsupp.single (cleanKAYZ_A2Index j) 1 +
        Finsupp.single (cleanKAYZ_Y2Index j) 1
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr j))) =>
      Finsupp.single (cleanKAYZ_A3Index j) 1 +
        Finsupp.single (cleanKAYZ_Z3Index j) 1
  | Sum.inl (Sum.inl (Sum.inr j)) =>
      Finsupp.single (cleanKAYZ_A4Index j) 1
  | Sum.inl (Sum.inr j) =>
      Finsupp.single (cleanKAYZ_Y5Index j) 1 +
        Finsupp.single (cleanKAYZ_Z5Index j) 1
  | Sum.inr j => Finsupp.single (cleanKAYZ_Y6Index j) 1

/-- The clean row of a head block has no seventh-block coordinate. -/
theorem Basis26.FourthRow.cleanA2Row_head
    (head : Basis26.FourthRow.HeadIndex S) :
    Basis26.FourthRow.cleanA2Row S (Basis26.FourthRow.headA2Index A S head) =
      Finsupp.mapDomain Sum.inl (Basis26.FourthRow.cleanHeadRow A S head) := by
  rcases head with (((((j | j) | j) | j) | j) | j) <;>
    simp [Basis26.FourthRow.cleanHeadRow, Basis26.FourthRow.cleanA2Row,
      Basis26.FourthRow.headA2Index, Basis26.FourthRow.a2IndexEquivHead,
      Finsupp.mapDomain_add]

/-- The simultaneous A7 coordinates of the core `σ(v, p, u, q, w)` term of the `j`-th Lemma A.2
lift.

The other part of the `σ(·)` term of equation (19), the `σ(y_{Φ₁,Φ₅})` tail of the `A₄` row,
which TR18-006 §5.5 Step 1 does not absorb into the `a` pivots, is
`Basis26.FourthRow.a2SigmaYTailCoordinates`. The two are kept apart because the tail lies on the
clean `K_{AYZ}` `Y` coordinates and the core term does not (`a2SigmaCoordinates_apply_clean`). -/
noncomputable def Basis26.FourthRow.a2SigmaCoordinates (j : S.a2Index) :
    S.fullA7SimultaneousCoefficientIndex H →₀ F2 :=
  S.fullA7SimultaneousCoordinateEquiv H
    (S.a7MatchedCoordinateEquiv H
      (Finsupp.mapDomain Sum.inl
        (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
          (Basis26.FourthRow.a2CoreSigma A S H j))))

/-- The simultaneous A7 coordinates of the `σ(y_{Φ₁,Φ₅})` tail of the `A₄` row of equations
(19)/(20). It is zero on the other six blocks. -/
noncomputable def Basis26.FourthRow.a2SigmaYTailCoordinates
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (j : S.a2Index) :
    S.fullA7SimultaneousCoefficientIndex H →₀ F2 :=
  S.fullA7SimultaneousCoordinateEquiv H
    (S.a7MatchedCoordinateEquiv H
      (Finsupp.mapDomain Sum.inr
        (Basis26.FourthRow.a2SigmaYTail A hnormal hUsup S j)))

/-- The A11 correction of the `j`-th Lemma A.2 lift (the image of the lift under the nilpotent
part of the A11 shear), in simultaneous A7 coordinates. -/
noncomputable def Basis26.FourthRow.a11CorrectionCoordinates
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (j : S.a2Index) :
    S.fullA7SimultaneousCoefficientIndex H →₀ F2 :=
  S.fullA7SimultaneousCoordinateEquiv H
    (S.fullA7CoordinateEquiv A hnormal hUsup H
      (FinePartition.A11.AmbientShear.fineA11AmbientNilpotent A H
        (S.a2CoefficientLift H j)))

/-- The basis-(26) coordinates of the Step 1 `y`-pivot correction of the `j`-th Lemma A.2 lift:
a pure core-`P` term, added before the A11, matched-core and A7 coordinate changes. -/
noncomputable def Basis26.FourthRow.step1YCorrectionCoordinates
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (j : S.a2Index) :
    S.fullA7SimultaneousCoefficientIndex H →₀ F2 :=
  S.fullA7SimultaneousCoordinateEquiv H
    (S.postStep1Basis26CoordinateEquiv A hnormal hUsup H
      (FinePartition.Step1.step1YAmbientNilpotent A U
        (FinePartition.Step1.step1YSupportedCorrection S H)
        (S.a2CoefficientLift H j)))

/-- The basis-(26) coordinates of the Step 1 `z`-pivot correction of the `j`-th Lemma A.2 lift:
TR18-006 §5.5 Step 1 absorbs `(v, q, w)` into the pivot `z` variables, and this is the
contribution of that substitution. -/
noncomputable def Basis26.FourthRow.step1ZCorrectionCoordinates
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (j : S.a2Index) :
    S.fullA7SimultaneousCoefficientIndex H →₀ F2 :=
  S.fullA7SimultaneousCoordinateEquiv H
    (S.postStep1Basis26CoordinateEquiv A hnormal hUsup H
      (FinePartition.Step1.step1ZAmbientNilpotent A U
        (FinePartition.Step1.step1ZSupportedCorrection S H)
        (S.a2CoefficientLift H j)))

/-- The basis-(26) coordinates of the Step 1 `p`-pivot correction of the `j`-th Lemma A.2 lift:
TR18-006 §5.5 Step 1 absorbs the `u` variables into the pivot `p` variables, and this is the
contribution of that substitution. -/
noncomputable def Basis26.FourthRow.step1PCorrectionCoordinates
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (j : S.a2Index) :
    S.fullA7SimultaneousCoefficientIndex H →₀ F2 :=
  S.fullA7SimultaneousCoordinateEquiv H
    (S.postStep1Basis26CoordinateEquiv A hnormal hUsup H
      (FinePartition.Step1.step1AmbientNilpotent A H
        (S.a2CoefficientLift H j)))

/-- Before the Step 1 and A11 shears, the simultaneous A7 coordinates of a head lift are its core
`σ` term, plus its `σ(y_{Φ₁,Φ₅})` tail, plus the clean row of equation (26). -/
theorem Basis26.FourthRow.fullA7SimultaneousCoordinates_a2Head
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (head : Basis26.FourthRow.HeadIndex S) :
    S.fullA7SimultaneousCoordinateEquiv H
        (S.fullA7CoordinateEquiv A hnormal hUsup H
          (S.a2CoefficientLift H (Basis26.FourthRow.headA2Index A S head))) =
      (Basis26.FourthRow.a2SigmaCoordinates A S H
            (Basis26.FourthRow.headA2Index A S head) +
          Basis26.FourthRow.a2SigmaYTailCoordinates A S H hnormal hUsup
            (Basis26.FourthRow.headA2Index A S head)) +
        Finsupp.mapDomain (fun c => Sum.inl (Sum.inl (Sum.inr c)))
          (Basis26.FourthRow.cleanHeadRow A S head) := by
  rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply,
    Basis26.FourthRow.fullA2FineMatchedCoordinateEquiv_a2CoefficientLift,
    Basis26.FourthRow.cleanA2Row_head, Finsupp.mapDomain_add]
  rw [show
      (Finsupp.mapDomain Sum.inl
          (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
            (Basis26.FourthRow.a2CoreSigma A S H
              (Basis26.FourthRow.headA2Index A S head))) +
        (Finsupp.mapDomain Sum.inr
            (Finsupp.mapDomain Sum.inl
              (Basis26.FourthRow.cleanHeadRow A S head)) +
          Finsupp.mapDomain Sum.inr
            (Basis26.FourthRow.a2SigmaYTail A hnormal hUsup S
              (Basis26.FourthRow.headA2Index A S head)))) =
      (Finsupp.mapDomain Sum.inl
          (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
            (Basis26.FourthRow.a2CoreSigma A S H
              (Basis26.FourthRow.headA2Index A S head))) +
        Finsupp.mapDomain Sum.inr
          (Basis26.FourthRow.a2SigmaYTail A hnormal hUsup S
            (Basis26.FourthRow.headA2Index A S head))) +
        Finsupp.mapDomain Sum.inr
          (Finsupp.mapDomain Sum.inl
            (Basis26.FourthRow.cleanHeadRow A S head)) from by abel]
  rw [map_add, map_add, Basis26.FourthRow.a2SigmaCoordinates,
    Basis26.FourthRow.a2SigmaYTailCoordinates, map_add, map_add]
  congr 1
  rw [← Finsupp.mapDomain_comp]
  exact S.fullA7SimultaneousCoordinateEquiv_clean H
    (Basis26.FourthRow.cleanHeadRow A S head)

/-- Under `postStep1Basis26CoordinateEquiv` (the A11 shear followed by the A7 coordinate change,
without the Step 1 shears), the simultaneous coordinates of a head lift are its core `σ` term
and `σ(y_{Φ₁,Φ₅})` tail, plus its A11 correction, plus the clean row of equation (26). -/
theorem Basis26.FourthRow.postStep1BasisCoordinates_a2Head
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (head : Basis26.FourthRow.HeadIndex S) :
    S.fullA7SimultaneousCoordinateEquiv H
        (S.postStep1Basis26CoordinateEquiv A hnormal hUsup H
          (S.a2CoefficientLift H (Basis26.FourthRow.headA2Index A S head))) =
      (Basis26.FourthRow.a2SigmaCoordinates A S H
            (Basis26.FourthRow.headA2Index A S head) +
          Basis26.FourthRow.a2SigmaYTailCoordinates A S H hnormal hUsup
            (Basis26.FourthRow.headA2Index A S head)) +
        Basis26.FourthRow.a11CorrectionCoordinates A S H hnormal hUsup
          (Basis26.FourthRow.headA2Index A S head) +
        Finsupp.mapDomain (fun c => Sum.inl (Sum.inl (Sum.inr c)))
          (Basis26.FourthRow.cleanHeadRow A S head) := by
  rw [FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply]
  change
    S.fullA7SimultaneousCoordinateEquiv H
        (S.fullA7CoordinateEquiv A hnormal hUsup H
          (S.a2CoefficientLift H (Basis26.FourthRow.headA2Index A S head) +
            FinePartition.A11.AmbientShear.fineA11AmbientNilpotent A H
              (S.a2CoefficientLift H
                (Basis26.FourthRow.headA2Index A S head)))) = _
  rw [map_add, map_add,
    Basis26.FourthRow.fullA7SimultaneousCoordinates_a2Head]
  unfold Basis26.FourthRow.a11CorrectionCoordinates
  abel

/-- In the full basis-(26) coordinates (the three Step 1 shears, then the A11 shear and the A7
coordinate change), a head lift is the sum of its core `σ` term, its `σ(y_{Φ₁,Φ₅})` tail, its
A11 correction, the Step 1 `p`-, `y`- and `z`-pivot corrections, and the clean row of
equation (26). -/
theorem Basis26.FourthRow.fullBasisCoordinates_a2Head
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (head : Basis26.FourthRow.HeadIndex S) :
    S.fullA7SimultaneousCoordinateEquiv H
        (S.fullBasis26CoordinateEquiv A hnormal hUsup H
          (S.a2CoefficientLift H (Basis26.FourthRow.headA2Index A S head))) =
      (Basis26.FourthRow.a2SigmaCoordinates A S H
            (Basis26.FourthRow.headA2Index A S head) +
          Basis26.FourthRow.a2SigmaYTailCoordinates A S H hnormal hUsup
            (Basis26.FourthRow.headA2Index A S head)) +
        Basis26.FourthRow.a11CorrectionCoordinates A S H hnormal hUsup
          (Basis26.FourthRow.headA2Index A S head) +
        Basis26.FourthRow.step1PCorrectionCoordinates A S H hnormal hUsup
          (Basis26.FourthRow.headA2Index A S head) +
        Basis26.FourthRow.step1YCorrectionCoordinates A S H hnormal hUsup
          (Basis26.FourthRow.headA2Index A S head) +
        Basis26.FourthRow.step1ZCorrectionCoordinates A S H hnormal hUsup
          (Basis26.FourthRow.headA2Index A S head) +
        Finsupp.mapDomain (fun c => Sum.inl (Sum.inl (Sum.inr c)))
          (Basis26.FourthRow.cleanHeadRow A S head) := by
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    FinePartition.Step1.step1ZAmbientShear_step1YAmbientShear_step1AmbientShear_apply,
    map_add, map_add, map_add, map_add, map_add, map_add,
    Basis26.FourthRow.postStep1BasisCoordinates_a2Head]
  unfold Basis26.FourthRow.step1PCorrectionCoordinates
    Basis26.FourthRow.step1YCorrectionCoordinates
    Basis26.FourthRow.step1ZCorrectionCoordinates
  abel

/-- A linear combination of head lifts has, in simultaneous A7 coordinates, the same combination
of core `σ` terms and `σ(y_{Φ₁,Φ₅})` tails plus the same combination of clean rows of
equation (26). -/
theorem Basis26.FourthRow.fullA7SimultaneousCoordinates_headCombination
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (w : Basis26.FourthRow.HeadIndex S → F2) :
    S.fullA7SimultaneousCoordinateEquiv H
        (S.fullA7CoordinateEquiv A hnormal hUsup H
          (frequencyCombination
            (fun head =>
              (S.a2CoefficientLift H
                  (Basis26.FourthRow.headA2Index A S head) :
                NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
                    A U →₀ F2)) w)) =
      frequencyCombination
          (fun head =>
            Basis26.FourthRow.a2SigmaCoordinates A S H
                (Basis26.FourthRow.headA2Index A S head) +
              Basis26.FourthRow.a2SigmaYTailCoordinates A S H hnormal hUsup
                (Basis26.FourthRow.headA2Index A S head)) w +
        Finsupp.mapDomain (fun c => Sum.inl (Sum.inl (Sum.inr c)))
          (frequencyCombination (Basis26.FourthRow.cleanHeadRow A S) w) := by
  classical
  unfold frequencyCombination
  simp only [Fintype.linearCombination_apply, map_sum, map_smul,
    Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_smul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro head _
  rw [Basis26.FourthRow.fullA7SimultaneousCoordinates_a2Head]
  rw [smul_add]

end

end Grassmann.Pseudorandom
