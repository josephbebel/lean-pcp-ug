import Grassmann.Pseudorandom.Basis26.FourthRow.CoefficientCoordinates
import Grassmann.Pseudorandom.Basis26.FourthRow.CoefficientRange
import Grassmann.Pseudorandom.Basis26.GraphBasis

/-!
# Fourth-row Delta0 correction

The first six Appendix A.2 rows may carry canonical matched `p_Delta0`
coordinates.  These coordinates are absent from the clean K4 display, so this
leaf records their single triangular correction in the common basis (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

/-- The two matched `p_Delta0` branches occupy the live `P0` and `P0''`
coordinates of equation (26). -/
def Basis26.FourthRow.pDeltaZeroTarget
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ} :
    (Fin psi7a ⊕ Fin d0Right) →
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
  | Sum.inl j => Sum.inr (cleanKPQ_P0Index j)
  | Sum.inr j => Sum.inr (cleanKPQ_P0ppIndex j)

/-- Express a matched `p_Delta0` vector in the common A7 range/complement
basis and place its two branches in the live `P0` and `P0''` coordinates. -/
noncomputable def Basis26.FourthRow.pDeltaZeroLiveMap
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    (H.delta0 →₀ F2) →ₗ[F2] Basis26.FourthRow.LiveSpace S H :=
  (Finsupp.linearEquivFunOnFinite F2 F2 (Basis26.FourthRow.LiveIndex S H)).toLinearMap.comp
    ((Finsupp.lmapDomain F2 F2 Basis26.FourthRow.pDeltaZeroTarget).comp
        (S.qDelta0CoordinateEquiv H).toLinearMap)

/-- The canonical physical correction to the clean K4 map.  It reads only the
first six A2 source blocks; the A7 range and A8 `Delta1` branches are zero. -/
noncomputable def Basis26.FourthRow.headCorrectionMap
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    Basis26.FourthRow.K4Space S H →ₗ[F2] Basis26.FourthRow.LiveSpace S H :=
  frequencyCombination fun
    | Sum.inl head =>
        Basis26.FourthRow.pDeltaZeroLiveMap S H
          (FinePartition.Wiring.finePartitionDelta0Proj H
            (NormalForm.BlockCount.corePProjOnFourth A hPairDis
              (S.a2CoefficientLift H
                ((Basis26.FourthRow.a2IndexEquivHead
                  (n1 := S.n1) (n2 := S.n2) (n3 := S.n3) (n4 := S.n4)
                  (n5 := S.n5) (n6 := S.n6) (n7 := S.n7)).symm
                    (Sum.inl head)))))
    | Sum.inr _ => 0

/-- The genuine fourth-row map in the common basis (26): the clean equation-(29)
rows plus the canonical first-six `p_Delta0` correction. -/
noncomputable def Basis26.FourthRow.correctedK4Map
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    Basis26.FourthRow.K4Space S H →ₗ[F2] Basis26.FourthRow.LiveSpace S H :=
  Basis26.FourthRow.k4Map S H + Basis26.FourthRow.headCorrectionMap S H

/-- A K4 source supported on the A7-range and A8 branches has no fourth-row
`Delta0` correction. -/
theorem Basis26.FourthRow.headCorrectionMap_eq_zero_of_head_eq_zero
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (T : Basis26.FourthRow.K4Space S H)
    (hT : ∀ head, T (Sum.inl head) = 0) :
    Basis26.FourthRow.headCorrectionMap S H T = 0 := by
  classical
  rw [Basis26.FourthRow.headCorrectionMap, frequencyCombination,
    Fintype.linearCombination_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases k with head | tail
  · rw [hT head, zero_smul]
  · simp

/-- The fourth-row head correction vanishes away from its two matched
`p_Delta0` target families. -/
theorem Basis26.FourthRow.headCorrectionMap_apply_of_not_pDeltaZero
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (T : Basis26.FourthRow.K4Space S H)
    (live : Basis26.FourthRow.LiveIndex S H)
    (hlive : ∀ pq, Basis26.FourthRow.pDeltaZeroTarget pq ≠ live) :
    Basis26.FourthRow.headCorrectionMap S H T live = 0 := by
  classical
  rw [Basis26.FourthRow.headCorrectionMap, frequencyCombination,
    Fintype.linearCombination_apply]
  simp only [Finset.sum_apply, Pi.smul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases k with head | tail
  · simp only [Basis26.FourthRow.pDeltaZeroLiveMap, LinearMap.comp_apply,
      smul_eq_zero]
    right
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨pq, hpq⟩
    exact hlive pq hpq
  · simp

/-- The physical fourth-row map remains injective after adding its triangular
`p_Delta0` correction to the clean equation-(29) `K4` rows. -/
theorem Basis26.FourthRow.correctedK4Map_injective
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    Function.Injective (Basis26.FourthRow.correctedK4Map S H) := by
  classical
  let pivot : Basis26.FourthRow.HeadIndex S → Basis26.FourthRow.LiveIndex S H
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl j)))) =>
        Sum.inl (cleanKAYZ_A1Index j)
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))) =>
        Sum.inl (cleanKAYZ_A2Index j)
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr j))) =>
        Sum.inl (cleanKAYZ_A3Index j)
    | Sum.inl (Sum.inl (Sum.inr j)) => Sum.inl (cleanKAYZ_A4Index j)
    | Sum.inl (Sum.inr j) => Sum.inl (cleanKAYZ_Y5Index j)
    | Sum.inr j => Sum.inl (cleanKAYZ_Y6Index j)
  have hclean (T : Basis26.FourthRow.K4Space S H)
      (head : Basis26.FourthRow.HeadIndex S) :
      Basis26.FourthRow.k4Map S H T (pivot head) = T (Sum.inl head) := by
    rcases head with (((((j | j) | j) | j) | j) | j) <;>
      simp [pivot, Basis26.FourthRow.k4Map,
        ← dualFrequencyAction_eq_linearMap_apply, eq29ClearedT4,
        cleanKVariableAssignmentEquiv, cleanKAYZAssignmentEquiv,
        cleanKAYZ_A1Index, cleanKAYZ_A2Index, cleanKAYZ_A3Index,
        cleanKAYZ_A4Index, cleanKAYZ_Y5Index, cleanKAYZ_Y6Index,
        eq29ClearedK4_W1, eq29ClearedK4_Y2, eq29ClearedK4_Z3,
        eq29ClearedK4_B4, eq29ClearedK4_P5, eq29ClearedK4_T6]
  have hcorrection (T : Basis26.FourthRow.K4Space S H)
      (head : Basis26.FourthRow.HeadIndex S) :
      Basis26.FourthRow.headCorrectionMap S H T (pivot head) = 0 := by
    apply Basis26.FourthRow.headCorrectionMap_apply_of_not_pDeltaZero
    intro pq
    rcases head with (((((j | j) | j) | j) | j) | j) <;>
      rcases pq with p | p <;>
        simp [pivot, Basis26.FourthRow.pDeltaZeroTarget]
  intro T R hTR
  have hhead : ∀ head, T (Sum.inl head) = R (Sum.inl head) := by
    intro head
    have hpivot := congrFun hTR (pivot head)
    change Basis26.FourthRow.k4Map S H T (pivot head) +
        Basis26.FourthRow.headCorrectionMap S H T (pivot head) =
      Basis26.FourthRow.k4Map S H R (pivot head) +
        Basis26.FourthRow.headCorrectionMap S H R (pivot head) at hpivot
    rw [hcorrection T head, hcorrection R head, add_zero, add_zero,
      hclean T head, hclean R head] at hpivot
    exact hpivot
  have hcorrectionEq :
      Basis26.FourthRow.headCorrectionMap S H T =
        Basis26.FourthRow.headCorrectionMap S H R := by
    have hzero := Basis26.FourthRow.headCorrectionMap_eq_zero_of_head_eq_zero
      S H (T - R) (by intro head; simp [hhead head])
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero
  have hcleanEq :
      Basis26.FourthRow.k4Map S H T = Basis26.FourthRow.k4Map S H R := by
    simpa only [Basis26.FourthRow.correctedK4Map, LinearMap.add_apply,
      hcorrectionEq, add_left_inj] using hTR
  apply dualFrequencyAction_eq29ClearedK4Map_injective
    S.n1 S.n2 S.n3 S.n4 S.n5 S.n6 (S.a7RangeRank H)
      (S.a7ComplementRank H) (Nat.card H.delta1)
  simpa only [Basis26.FourthRow.k4Map,
    dualFrequencyAction_eq_linearMap_apply] using hcleanEq

end Grassmann.Pseudorandom
