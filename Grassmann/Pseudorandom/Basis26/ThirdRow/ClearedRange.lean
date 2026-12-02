import Grassmann.Pseudorandom.Basis26.ThirdRow.Routing

/-!
# Basis-(26) K3 coordinate range

This leaf characterizes the seven-dimensional-block K3 image from equation
(26): four independent A blocks and three diagonal P/Q blocks.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

/-- The coordinate law of the third row in basis (26): only the four A blocks
and three P/Q pairs may be nonzero, and the two coordinates in each P/Q pair
agree. -/
def Basis26.isThirdRowLiveVector
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (x : CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1 → F2) : Prop :=
  (∀ c, ¬ Eq29.liveIsM3 sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1 c → x c = 0) ∧
  (∀ j : Fin psi7a,
    x (Sum.inr (cleanKPQ_P0Index (d0Right := d0Right) (delta1 := delta1) j)) =
      x (Sum.inr (cleanKPQ_Q0Index (d0Right := d0Right) (delta1 := delta1) j))) ∧
  (∀ j : Fin d0Right,
    x (Sum.inr (cleanKPQ_P0ppIndex (psi7a := psi7a) (delta1 := delta1) j)) =
      x (Sum.inr (cleanKPQ_Q0ppIndex (psi7a := psi7a) (delta1 := delta1) j))) ∧
  (∀ j : Fin delta1,
    x (Sum.inr (cleanKPQ_P1Index (psi7a := psi7a) (d0Right := d0Right) j)) =
      x (Sum.inr (cleanKPQ_Q1Index (psi7a := psi7a) (d0Right := d0Right) j)))

/-- The range of K3 consists exactly of the live vectors satisfying the third-row
support and matched-copy laws of equation (26). -/
theorem mem_range_eq29ClearedK3Map_iff
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (x : CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1 → F2) :
    x ∈ LinearMap.range
        (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1) ↔
      Basis26.isThirdRowLiveVector x := by
  classical
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc
      exact eq29ClearedK3Map_eq_zero_of_not_liveIsM3 w c hc
    · intro j
      let k :
          Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
            d0Right delta1 :=
        eq29ClearedK3_PQ0 j
      calc
        _ = dualFrequencyAction
            (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
              psi7a d0Right delta1) w
            (eq29ClearedK3TargetP (phi5 := phi5) (phi6 := phi6) k) :=
          congrFun (dualFrequencyAction_eq_linearMap_apply _ w).symm _
        _ = dualFrequencyAction
            (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
              psi7a d0Right delta1) w
            (eq29ClearedK3TargetQ (phi5 := phi5) (phi6 := phi6) k) :=
          dualFrequencyAction_eq29ClearedK3Map_targetP_eq_targetQ
            sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 w k
        _ = _ := congrFun (dualFrequencyAction_eq_linearMap_apply _ w) _
    · intro j
      let k :
          Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
            d0Right delta1 :=
        eq29ClearedK3_PQ0pp j
      calc
        _ = dualFrequencyAction
            (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
              psi7a d0Right delta1) w
            (eq29ClearedK3TargetP (phi5 := phi5) (phi6 := phi6) k) :=
          congrFun (dualFrequencyAction_eq_linearMap_apply _ w).symm _
        _ = dualFrequencyAction
            (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
              psi7a d0Right delta1) w
            (eq29ClearedK3TargetQ (phi5 := phi5) (phi6 := phi6) k) :=
          dualFrequencyAction_eq29ClearedK3Map_targetP_eq_targetQ
            sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 w k
        _ = _ := congrFun (dualFrequencyAction_eq_linearMap_apply _ w) _
    · intro j
      let k :
          Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
            d0Right delta1 :=
        eq29ClearedK3_PQ1 j
      calc
        _ = dualFrequencyAction
            (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
              psi7a d0Right delta1) w
            (eq29ClearedK3TargetP (phi5 := phi5) (phi6 := phi6) k) :=
          congrFun (dualFrequencyAction_eq_linearMap_apply _ w).symm _
        _ = dualFrequencyAction
            (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
              psi7a d0Right delta1) w
            (eq29ClearedK3TargetQ (phi5 := phi5) (phi6 := phi6) k) :=
          dualFrequencyAction_eq29ClearedK3Map_targetP_eq_targetQ
            sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 w k
        _ = _ := congrFun (dualFrequencyAction_eq_linearMap_apply _ w) _
  · rintro ⟨hoff, hpq0, hpq0pp, hpq1⟩
    let K3 :=
      eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1
    let w :
        Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
            delta1 → F2 :=
      fun k => x (eq29ClearedK3TargetP (phi5 := phi5) (phi6 := phi6) k)
    have honP : ∀ k, K3 w
        (eq29ClearedK3TargetP (phi5 := phi5) (phi6 := phi6) k) = w k := by
      intro k
      dsimp only [K3]
      rw [← dualFrequencyAction_eq_linearMap_apply,
        dualFrequencyAction_eq29ClearedK3Map_targetP]
    have honQ : ∀ k, K3 w
        (eq29ClearedK3TargetQ (phi5 := phi5) (phi6 := phi6) k) = w k := by
      intro k
      dsimp only [K3]
      rw [← dualFrequencyAction_eq_linearMap_apply,
        dualFrequencyAction_eq29ClearedK3Map_targetQ]
    refine ⟨w, ?_⟩
    change K3 w = x
    ext c
    by_cases hc : Eq29.liveIsM3 sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 c
    · rcases hc with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ |
        ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · change K3 w (eq29ClearedK3TargetP (eq29ClearedK3_A1 j)) = _
        rw [honP]
        rfl
      · change K3 w (eq29ClearedK3TargetP (eq29ClearedK3_A2 j)) = _
        rw [honP]
        rfl
      · change K3 w (eq29ClearedK3TargetP (eq29ClearedK3_A3 j)) = _
        rw [honP]
        rfl
      · change K3 w (eq29ClearedK3TargetP (eq29ClearedK3_A4 j)) = _
        rw [honP]
        rfl
      · change K3 w (eq29ClearedK3TargetP (eq29ClearedK3_PQ0 j)) = _
        rw [honP]
        rfl
      · change K3 w (eq29ClearedK3TargetQ (eq29ClearedK3_PQ0 j)) = _
        rw [honQ]
        exact hpq0 j
      · change K3 w (eq29ClearedK3TargetP (eq29ClearedK3_PQ0pp j)) = _
        rw [honP]
        rfl
      · change K3 w (eq29ClearedK3TargetQ (eq29ClearedK3_PQ0pp j)) = _
        rw [honQ]
        exact hpq0pp j
      · change K3 w (eq29ClearedK3TargetP (eq29ClearedK3_PQ1 j)) = _
        rw [honP]
        rfl
      · change K3 w (eq29ClearedK3TargetQ (eq29ClearedK3_PQ1 j)) = _
        rw [honQ]
        exact hpq1 j
    · dsimp only [K3]
      rw [eq29ClearedK3Map_eq_zero_of_not_liveIsM3 w c hc, hoff c hc]

end Grassmann.Pseudorandom
