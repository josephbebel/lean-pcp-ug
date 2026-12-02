import PCP.BGHSV04.Routing.EdgePath
import PCP.BGHSV04.Routing.Benes.TwoPacket
import PCP.BGHSV04.Routing.Butterfly.Wrapped

/-!
# Routing two permutations when `N = 1`

For `N = 1` and two permutations `p`, `q` of `1`-bit words, this file routes the four packets
`(x, slot)` in the wrapped de Bruijn graph with `5` layers: the packet `(x, 0)` goes from `(0, x)`
to `(0, p x)` and the packet `(x, 1)` to `(0, q x)`, along edge-disjoint walks
(`exists_smallOneWrappedRoute`). The general wrapped routing construction does not cover this
small case, which is checked by hand. The first four layers alternate the source-bit and slot
partitions, so each of them uses all four labelled edges exactly once; the last layer uses the
target bit to finish the two permutations.
-/

namespace PCP.BGHSV04
section



noncomputable section

/-- The edge label at step `s` of the walk of packet `z = (x, slot)` for `N = 1`: the slot bit at
steps `0, 1, 2`, the source bit `x 0` at step `3`, and at step `4` the slot bit XOR the target bit
(of `p x` for slot `0`, of `q x` for slot `1`). -/
def smallOneBranchNat (p q : (Fin 1 → Bool) ≃ (Fin 1 → Bool))
    (z : (Fin 1 → Bool) × Fin 2) (s : ℕ) : Bool :=
  if s < 3 then
    finTwoToBool z.2
  else if s = 3 then
    z.1 0
  else
    finTwoToBool z.2 ^^
      (if finTwoToBool z.2 then q z.1 else p z.1) 0

lemma smallOne_forwardStep_word (x : Fin 1 → Bool) (b : Bool) :
    (if b then
        Function.update (boolWordToZMod2 x) 0
          (boolWordToZMod2 x 0 + 1)
      else boolWordToZMod2 x) =
      boolWordToZMod2 (fun _ => x 0 ^^ b) := by
  cases b <;> simp
  all_goals
    funext q
    have hq : q = 0 := by omega
    subst q
    cases hx : x 0 <;>
      simp [hx, boolWordToZMod2, boolToZMod2, Function.update] <;> decide

/-- Edge `s` (`s < 5`) of the walk of packet `z` in the wrapped de Bruijn graph with `N = 1` and
`5` layers, following the labels `smallOneBranchNat`. -/
noncomputable def smallOneWrappedEdge
    (p q : (Fin 1 → Bool) ≃ (Fin 1 → Bool))
    (z : (Fin 1 → Bool) × Fin 2) (s : Fin 5) :
    WrappedDeBruijnEdge 1 5 :=
  wrappedDeBruijnRouteEdge (N := 1) (l := 5) (by omega) (by omega)
    (boolWordToZMod2 z.1) (smallOneBranchNat p q z) s

lemma smallOneWrappedEdge_state_zero
    (p q : (Fin 1 → Bool) ≃ (Fin 1 → Bool))
    (z : (Fin 1 → Bool) × Fin 2) :
    (smallOneWrappedEdge p q z ⟨0, by omega⟩).1.2 = boolWordToZMod2 z.1 := by
  simp [smallOneWrappedEdge, wrappedDeBruijnRouteEdge, wrappedDeBruijnWalk,
    smallOneBranchNat, finTwoToBool]

lemma smallOneWrappedEdge_state_one
    (p q : (Fin 1 → Bool) ≃ (Fin 1 → Bool))
    (z : (Fin 1 → Bool) × Fin 2) :
    (smallOneWrappedEdge p q z ⟨1, by decide⟩).1.2 =
    boolWordToZMod2 (fun _ => z.1 0 ^^ finTwoToBool z.2) := by
  change (wrappedDeBruijnWalk (N := 1) (l := 5) (by omega) (by omega)
      (⟨0, by omega⟩, boolWordToZMod2 z.1) (smallOneBranchNat p q z) 1).2 = _
  rw [forwardButterflyWalk_eq_wrappedWalk (N := 1) (l := 5) (by omega) (by omega)
    (boolWordToZMod2 z.1) (smallOneBranchNat p q z) (s := 1) (by omega)]
  simpa [forwardButterflyWalk, forwardButterflyStep, smallOneBranchNat] using
    smallOne_forwardStep_word z.1 (finTwoToBool z.2)

lemma smallOneWrappedEdge_state_two
    (p q : (Fin 1 → Bool) ≃ (Fin 1 → Bool))
    (z : (Fin 1 → Bool) × Fin 2) :
    (smallOneWrappedEdge p q z ⟨2, by decide⟩).1.2 = boolWordToZMod2 z.1 := by
  change (wrappedDeBruijnWalk (N := 1) (l := 5) (by omega) (by omega)
      (⟨0, by omega⟩, boolWordToZMod2 z.1) (smallOneBranchNat p q z) 2).2 = _
  rw [forwardButterflyWalk_eq_wrappedWalk (N := 1) (l := 5) (by omega) (by omega)
    (boolWordToZMod2 z.1) (smallOneBranchNat p q z) (s := 2) (by omega)]
  cases hb : finTwoToBool z.2 <;> cases hx : z.1 0
  all_goals
    funext q'
    have hq' : q' = 0 := by omega
    subst q'
    simp [forwardButterflyWalk, forwardButterflyStep, smallOneBranchNat, hb, hx,
      boolWordToZMod2, boolToZMod2, Function.update] <;> decide

lemma smallOneWrappedEdge_state_three
    (p q : (Fin 1 → Bool) ≃ (Fin 1 → Bool))
    (z : (Fin 1 → Bool) × Fin 2) :
    (smallOneWrappedEdge p q z ⟨3, by decide⟩).1.2 =
      boolWordToZMod2 (fun _ => z.1 0 ^^ finTwoToBool z.2) := by
  change (wrappedDeBruijnWalk (N := 1) (l := 5) (by omega) (by omega)
      (⟨0, by omega⟩, boolWordToZMod2 z.1) (smallOneBranchNat p q z) 3).2 = _
  rw [forwardButterflyWalk_eq_wrappedWalk (N := 1) (l := 5) (by omega) (by omega)
    (boolWordToZMod2 z.1) (smallOneBranchNat p q z) (s := 3) (by omega)]
  cases hb : finTwoToBool z.2 <;> cases hx : z.1 0
  all_goals
    funext q'
    have hq' : q' = 0 := by omega
    subst q'
    simp [forwardButterflyWalk, forwardButterflyStep, smallOneBranchNat, hb, hx,
      boolWordToZMod2, boolToZMod2, Function.update] <;> decide

lemma smallOneWrappedEdge_state_four
    (p q : (Fin 1 → Bool) ≃ (Fin 1 → Bool))
    (z : (Fin 1 → Bool) × Fin 2) :
    (smallOneWrappedEdge p q z ⟨4, by decide⟩).1.2 =
      boolWordToZMod2 (fun _ => finTwoToBool z.2) := by
  change (wrappedDeBruijnWalk (N := 1) (l := 5) (by omega) (by omega)
      (⟨0, by omega⟩, boolWordToZMod2 z.1) (smallOneBranchNat p q z) 4).2 = _
  rw [forwardButterflyWalk_eq_wrappedWalk (N := 1) (l := 5) (by omega) (by omega)
    (boolWordToZMod2 z.1) (smallOneBranchNat p q z) (s := 4) (by omega)]
  cases hb : finTwoToBool z.2 <;> cases hx : z.1 0
  all_goals
    funext q'
    have hq' : q' = 0 := by omega
    subst q'
    simp [forwardButterflyWalk, forwardButterflyStep, smallOneBranchNat, hb, hx,
      boolWordToZMod2, boolToZMod2, Function.update] <;> decide

lemma smallOneWrappedEdge_target
    (p q : (Fin 1 → Bool) ≃ (Fin 1 → Bool))
    (z : (Fin 1 → Bool) × Fin 2) (s : Fin 5)
    (hs : s.1 + 1 < 5) :
      wrappedDeBruijnEdgeTarget (by omega) (by omega)
        (smallOneWrappedEdge p q z s) =
      (smallOneWrappedEdge p q z ⟨s.1 + 1, by simpa using hs⟩).1 := by
  change wrappedDeBruijnEdgeTarget (by omega) (by omega)
      (wrappedDeBruijnRouteEdge (N := 1) (l := 5) (by omega) (by omega)
        (boolWordToZMod2 z.1) (smallOneBranchNat p q z) s) =
    wrappedDeBruijnWalk (N := 1) (l := 5) (by omega) (by omega)
      (⟨0, by omega⟩, boolWordToZMod2 z.1) (smallOneBranchNat p q z)
      (s.1 + 1)
  exact wrappedDeBruijnRouteEdge_target (by omega) (by omega)
    (boolWordToZMod2 z.1) (smallOneBranchNat p q z) s

lemma smallOneWrappedEdge_final_target
    (p q : (Fin 1 → Bool) ≃ (Fin 1 → Bool))
    (z : (Fin 1 → Bool) × Fin 2) :
    wrappedDeBruijnEdgeTarget (by omega) (by omega)
        (smallOneWrappedEdge p q z ⟨4, by omega⟩) =
      (⟨0, by omega⟩,
        boolWordToZMod2 (if z.2 = 0 then p z.1 else q z.1)) := by
  apply Prod.ext
  · apply Fin.ext
    simp [smallOneWrappedEdge, wrappedDeBruijnRouteEdge,
      wrappedDeBruijnEdgeTarget, wrappedDeBruijnNeighbor,
      wrappedDeBruijnLayerSuccessor, wrappedDeBruijnWalk_layer]
  · change (wrappedDeBruijnNeighbor (by omega) (by omega) 4
        (smallOneBranchNat p q z 4)
        (smallOneWrappedEdge p q z ⟨4, by decide⟩).1.2).2 =
      boolWordToZMod2 (if z.2 = 0 then p z.1 else q z.1)
    rw [smallOneWrappedEdge_state_four p q z]
    have hslot : z.2 = 0 ∨ z.2 = 1 := by omega
    rcases hslot with hzero | hone
    · cases ht : (p z.1) 0
      all_goals
        funext q'
        have hq' : q' = 0 := by omega
        subst q'
        simp [hzero, ht, smallOneBranchNat, finTwoToBool,
          wrappedDeBruijnNeighbor, wrappedDeBruijnNeighborOne,
          wrappedDeBruijnNeighborZero, boolWordToZMod2, boolToZMod2,
          Function.update]
    · cases ht : (q z.1) 0
      all_goals
        funext q'
        have hq' : q' = 0 := by omega
        subst q'
        simp [hone, ht, smallOneBranchNat, finTwoToBool,
          wrappedDeBruijnNeighbor, wrappedDeBruijnNeighborOne,
          wrappedDeBruijnNeighborZero, boolWordToZMod2, boolToZMod2,
          Function.update] <;> decide

lemma smallOneWrappedEdge_injective
    (p q : (Fin 1 → Bool) ≃ (Fin 1 → Bool)) :
    Function.Injective (fun z : ((Fin 1 → Bool) × Fin 2) × Fin 5 =>
      smallOneWrappedEdge p q z.1 z.2) := by
  rintro ⟨z, s⟩ ⟨w, t⟩ h
  have hlayer := congrArg (fun e : WrappedDeBruijnEdge 1 5 => e.1.1.1) h
  simp only [smallOneWrappedEdge, wrappedDeBruijnRouteEdge] at hlayer
  rw [wrappedDeBruijnWalk_layer, wrappedDeBruijnWalk_layer] at hlayer
  have hst : s = t := by
    apply Fin.ext
    simpa [Nat.mod_eq_of_lt s.isLt, Nat.mod_eq_of_lt t.isLt] using hlayer
  subst t
  have hstate := congrArg (fun e : WrappedDeBruijnEdge 1 5 => e.1.2) h
  have hbranch := congrArg (fun e : WrappedDeBruijnEdge 1 5 => e.2) h
  fin_cases s
  · have hword : z.1 = w.1 := by
      apply boolWordToZMod2_injective
      calc
        boolWordToZMod2 z.1 =
            (smallOneWrappedEdge p q z ⟨0, by decide⟩).1.2 :=
          (smallOneWrappedEdge_state_zero p q z).symm
        _ = (smallOneWrappedEdge p q w ⟨0, by decide⟩).1.2 := hstate
        _ = boolWordToZMod2 w.1 := smallOneWrappedEdge_state_zero p q w
    have hslotBool : finTwoToBool z.2 = finTwoToBool w.2 := by
      simpa [smallOneWrappedEdge, wrappedDeBruijnRouteEdge, smallOneBranchNat,
        finTwoToBool] using hbranch
    have hslot : z.2 = w.2 := by
      simpa only [boolToFinTwo_finTwoToBool] using congrArg boolToFinTwo hslotBool
    exact Prod.ext (Prod.ext hword hslot) rfl
  · have hwordXor :
        (fun _ : Fin 1 => z.1 0 ^^ finTwoToBool z.2) =
          (fun _ : Fin 1 => w.1 0 ^^ finTwoToBool w.2) := by
      apply boolWordToZMod2_injective
      calc
        boolWordToZMod2 (fun _ : Fin 1 => z.1 0 ^^ finTwoToBool z.2) =
            (smallOneWrappedEdge p q z ⟨1, by decide⟩).1.2 :=
          (smallOneWrappedEdge_state_one p q z).symm
        _ = (smallOneWrappedEdge p q w ⟨1, by decide⟩).1.2 := hstate
        _ = boolWordToZMod2 (fun _ : Fin 1 => w.1 0 ^^ finTwoToBool w.2) :=
          smallOneWrappedEdge_state_one p q w
    have hslotBool : finTwoToBool z.2 = finTwoToBool w.2 := by
      simpa [smallOneWrappedEdge, wrappedDeBruijnRouteEdge, smallOneBranchNat,
        finTwoToBool] using hbranch
    have hslot : z.2 = w.2 := by
      simpa only [boolToFinTwo_finTwoToBool] using congrArg boolToFinTwo hslotBool
    have hbit := congrFun hwordXor 0
    have hbit' : z.1 0 = w.1 0 := by
      cases hb : finTwoToBool z.2
      · have hbw : finTwoToBool w.2 = false := by
          calc
            finTwoToBool w.2 = finTwoToBool z.2 := hslotBool.symm
            _ = false := hb
        simpa [hb, hbw] using hbit
      · have hbw : finTwoToBool w.2 = true := by
          calc
            finTwoToBool w.2 = finTwoToBool z.2 := hslotBool.symm
            _ = true := hb
        simpa [hb, hbw] using hbit
    have hword : z.1 = w.1 := by
      funext q'
      have hq' : q' = 0 := by omega
      subst q'
      exact hbit'
    exact Prod.ext (Prod.ext hword hslot) rfl
  · have hword : z.1 = w.1 := by
      apply boolWordToZMod2_injective
      calc
        boolWordToZMod2 z.1 =
            (smallOneWrappedEdge p q z ⟨2, by decide⟩).1.2 :=
          (smallOneWrappedEdge_state_two p q z).symm
        _ = (smallOneWrappedEdge p q w ⟨2, by decide⟩).1.2 := hstate
        _ = boolWordToZMod2 w.1 := smallOneWrappedEdge_state_two p q w
    have hslotBool : finTwoToBool z.2 = finTwoToBool w.2 := by
      simpa [smallOneWrappedEdge, wrappedDeBruijnRouteEdge, smallOneBranchNat,
        finTwoToBool] using hbranch
    have hslot : z.2 = w.2 := by
      simpa only [boolToFinTwo_finTwoToBool] using congrArg boolToFinTwo hslotBool
    exact Prod.ext (Prod.ext hword hslot) rfl
  · have hwordXor :
        (fun _ : Fin 1 => z.1 0 ^^ finTwoToBool z.2) =
          (fun _ : Fin 1 => w.1 0 ^^ finTwoToBool w.2) := by
      apply boolWordToZMod2_injective
      calc
        boolWordToZMod2 (fun _ : Fin 1 => z.1 0 ^^ finTwoToBool z.2) =
            (smallOneWrappedEdge p q z ⟨3, by decide⟩).1.2 :=
          (smallOneWrappedEdge_state_three p q z).symm
        _ = (smallOneWrappedEdge p q w ⟨3, by decide⟩).1.2 := hstate
        _ = boolWordToZMod2 (fun _ : Fin 1 => w.1 0 ^^ finTwoToBool w.2) :=
          smallOneWrappedEdge_state_three p q w
    have hbitBranch : z.1 0 = w.1 0 := by
      simpa [smallOneWrappedEdge, wrappedDeBruijnRouteEdge, smallOneBranchNat,
        finTwoToBool] using hbranch
    have hbit := congrFun hwordXor 0
    have hslotBool : finTwoToBool z.2 = finTwoToBool w.2 := by
      cases hx : z.1 0
      · have hwx : w.1 0 = false := by
          calc
            w.1 0 = z.1 0 := hbitBranch.symm
            _ = false := hx
        simpa [hx, hwx] using hbit
      · have hwx : w.1 0 = true := by
          calc
            w.1 0 = z.1 0 := hbitBranch.symm
            _ = true := hx
        simpa [hx, hwx] using hbit
    have hslot : z.2 = w.2 := by
      simpa only [boolToFinTwo_finTwoToBool] using congrArg boolToFinTwo hslotBool
    have hword : z.1 = w.1 := by
      funext q'
      have hq' : q' = 0 := by omega
      subst q'
      exact hbitBranch
    exact Prod.ext (Prod.ext hword hslot) rfl
  · have hslotWord :
        (fun _ : Fin 1 => finTwoToBool z.2) =
          (fun _ : Fin 1 => finTwoToBool w.2) := by
      apply boolWordToZMod2_injective
      calc
        boolWordToZMod2 (fun _ : Fin 1 => finTwoToBool z.2) =
            (smallOneWrappedEdge p q z ⟨4, by decide⟩).1.2 :=
          (smallOneWrappedEdge_state_four p q z).symm
        _ = (smallOneWrappedEdge p q w ⟨4, by decide⟩).1.2 := hstate
        _ = boolWordToZMod2 (fun _ : Fin 1 => finTwoToBool w.2) :=
          smallOneWrappedEdge_state_four p q w
    have hslotBool : finTwoToBool z.2 = finTwoToBool w.2 :=
      congrFun hslotWord 0
    have hslot : z.2 = w.2 := by
      simpa only [boolToFinTwo_finTwoToBool] using congrArg boolToFinTwo hslotBool
    have hz0 : z.2 = 0 ∨ z.2 = 1 := by omega
    rcases hz0 with hz0 | hz1
    · have hw0 : w.2 = 0 := hslot.symm.trans hz0
      have htargetBit : p z.1 0 = p w.1 0 := by
        have hb := hbranch
        simp [smallOneWrappedEdge, wrappedDeBruijnRouteEdge, smallOneBranchNat,
          finTwoToBool, hz0, hw0] at hb
        exact hb
      have hword : z.1 = w.1 := by
        apply p.injective
        funext q'
        have hq' : q' = 0 := by omega
        subst q'
        exact htargetBit
      exact Prod.ext (Prod.ext hword hslot) rfl
    · have hw1 : w.2 = 1 := hslot.symm.trans hz1
      have htargetBit : q z.1 0 = q w.1 0 := by
        have hb := hbranch
        simp [smallOneWrappedEdge, wrappedDeBruijnRouteEdge, smallOneBranchNat,
          finTwoToBool, hz1, hw1] at hb
        exact hb
      have hword : z.1 = w.1 := by
        apply q.injective
        funext q'
        have hq' : q' = 0 := by omega
        subst q'
        exact htargetBit
      exact Prod.ext (Prod.ext hword hslot) rfl

/-- **Two permutations routed for `N = 1`.** The walks `smallOneWrappedEdge p q` of the four
packets are edge-disjoint and connected, and the walk of `(x, b)` ends at `(0, p x)` for `b = 0`
and at `(0, q x)` for `b = 1`. -/
theorem exists_smallOneWrappedRoute
    (p q : (Fin 1 → Bool) ≃ (Fin 1 → Bool)) :
    Function.Injective (fun z : ((Fin 1 → Bool) × Fin 2) × Fin 5 =>
      smallOneWrappedEdge p q z.1 z.2) ∧
    (∀ (z : (Fin 1 → Bool) × Fin 2) (s : Fin 5)
      (hs : s.1 + 1 < 5),
      wrappedDeBruijnEdgeTarget (by omega) (by omega)
          (smallOneWrappedEdge p q z s) =
        (smallOneWrappedEdge p q z ⟨s.1 + 1, by simpa using hs⟩).1) ∧
    (∀ (x : Fin 1 → Bool) (b : Bool),
      wrappedDeBruijnEdgeTarget (by omega) (by omega)
          (smallOneWrappedEdge p q (x, if b then 1 else 0) ⟨4, by omega⟩) =
        (⟨0, by omega⟩, boolWordToZMod2 (if b then q x else p x))) := by
  refine ⟨smallOneWrappedEdge_injective p q, ?_, ?_⟩
  · intro z s hs
    exact smallOneWrappedEdge_target p q z s hs
  · intro x b
    cases b
    · simpa using smallOneWrappedEdge_final_target p q (x, 0)
    · simpa using smallOneWrappedEdge_final_target p q (x, 1)

end

end
end PCP.BGHSV04
