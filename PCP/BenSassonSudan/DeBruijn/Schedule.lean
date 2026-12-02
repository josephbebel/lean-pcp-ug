import PCP.BenSassonSudan.DeBruijn.Routing
import Mathlib.Tactic

/-!
# Collision invariants for scheduled wrapped de Bruijn walks

In the packet-routing construction for Theorem 9 of Ben-Sasson and Sudan, every packet moves
through the wrapped de Bruijn graph according to a schedule: at each stage, a rule chooses the
edge label from the packet's current word. This file proves the local invariant behind
collision-freeness. If the rule depends only on the bits that survive the cyclic shift (the
shift-register tail), the induced map on words is injective (`scheduledWord_injective`). Hence
any finite list of such stages gives walks of equal length whose packets occupy distinct
vertices at every layer (`scheduledVertexAt_injective`, `scheduledPrefix_walk`).
-/

namespace PCP.BenSassonSudan
section

noncomputable section

/-- An edge-label rule `branch` respects the shift tail when its value depends only on the bits
of `cyclicShift w` other than the first one, that is, on the bits of `w` other than the last. -/
def branchRespectsShiftTail {k : ℕ} [NeZero k]
    (branch : (Fin k → Bool) → Bool) : Prop :=
  ∀ u v, (∀ j : Fin k, j ≠ firstBit →
    cyclicShift u j = cyclicShift v j) → branch u = branch v

theorem routingWordStep_tail {k : ℕ} [NeZero k]
    (branch : Bool) (w : Fin k → Bool) {j : Fin k}
    (hj : j ≠ firstBit) :
    routingWordStep branch w j = cyclicShift w j := by
  cases branch
  · rfl
  · exact toggleFirst_eq_self_of_ne (cyclicShift w) hj

theorem cyclicShift_succ_of_ne_last {k : ℕ} [NeZero k]
    (w : Fin k → Bool) {j : Fin k} (hj : j ≠ lastBit) :
    cyclicShift w ⟨j.val + 1, by
      have hjlast : j.val ≠ k - 1 := by
        intro h
        apply hj
        apply Fin.ext
        simp [lastBit, h]
      have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
      omega⟩ = w j := by
  have hjlast : j.val ≠ k - 1 := by
    intro h
    apply hj
    apply Fin.ext
    simp [lastBit, h]
  have hjlt : j.val < k - 1 := by
    have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    omega
  let q : Fin k := ⟨j.val + 1, by omega⟩
  have hq : q ≠ firstBit := by
    intro h
    have hval := congrArg Fin.val h
    simp [q, firstBit] at hval
  have hprev : (⟨q.val - 1, by
      have hq0 : q.val ≠ 0 := by
        intro hq0
        apply hq
        apply Fin.ext
        simp [firstBit, hq0]
      omega⟩ : Fin k) = j := by
    apply Fin.ext
    simp [q]
  change cyclicShift w q = w j
  calc
    cyclicShift w q = w (⟨q.val - 1, by
      have hq0 : q.val ≠ 0 := by
        intro hq0
        apply hq
        apply Fin.ext
        simp [firstBit, hq0]
      omega⟩ : Fin k) := cyclicShift_eq_previous w hq
    _ = w j := congrArg w hprev

/-- A word step whose edge label is chosen by a rule that respects the shift tail is injective
on words. -/
theorem routingWordStep_injective_of_branchRespectsShiftTail
    {k : ℕ} [NeZero k]
    (branch : (Fin k → Bool) → Bool)
    (hbranch : branchRespectsShiftTail branch) :
    Function.Injective (fun w => routingWordStep (branch w) w) := by
  intro u v h
  have htail : ∀ j : Fin k, j ≠ firstBit →
      cyclicShift u j = cyclicShift v j := by
    intro j hj
    have h' := congrFun h j
    change routingWordStep (branch u) u j =
      routingWordStep (branch v) v j at h'
    rw [routingWordStep_tail (branch u) u hj,
      routingWordStep_tail (branch v) v hj] at h'
    exact h'
  have hbranch' := hbranch u v htail
  have hfirst := congrFun h (firstBit : Fin k)
  change routingWordStep (branch u) u (firstBit : Fin k) =
    routingWordStep (branch v) v (firstBit : Fin k) at hfirst
  rw [routingWordStep_first, routingWordStep_first] at hfirst
  have hlast : u (lastBit : Fin k) = v (lastBit : Fin k) := by
    cases hbu : branch u <;> cases hu : u (lastBit : Fin k) <;>
      cases hv : v (lastBit : Fin k) <;> simp_all
  funext j
  by_cases hj : j = lastBit
  · simpa [hj] using hlast
  · have hjlast : j.val ≠ k - 1 := by
      intro hlast'
      apply hj
      apply Fin.ext
      simp [lastBit, hlast']
    have hjlt : j.val < k - 1 := by
      have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
      omega
    let q : Fin k := ⟨j.val + 1, by omega⟩
    have hqfirst : q ≠ firstBit := by
      intro hq
      have hval := congrArg Fin.val hq
      simp [q, firstBit] at hval
    have htailq := htail q hqfirst
    have hq_u := cyclicShift_succ_of_ne_last u hj
    have hq_v := cyclicShift_succ_of_ne_last v hj
    calc
      u j = cyclicShift u q := hq_u.symm
      _ = cyclicShift v q := htailq
      _ = v j := hq_v

/-- The word reached from `w` by applying the stages of `branches` in order, each stage choosing
its edge label from the current word. -/
def scheduledWord {k : ℕ} [NeZero k] :
    List ((Fin k → Bool) → Bool) → (Fin k → Bool) → Fin k → Bool
  | [], w => w
  | branch :: branches, w =>
      scheduledWord branches (routingWordStep (branch w) w)

/-- A schedule all of whose stages respect the shift tail induces an injective map on words. -/
theorem scheduledWord_injective
    {k : ℕ} [NeZero k]
    (branches : List ((Fin k → Bool) → Bool))
    (hbranches : ∀ branch ∈ branches, branchRespectsShiftTail branch) :
    Function.Injective (scheduledWord branches) := by
  revert hbranches
  induction branches with
  | nil =>
      intro _ u v h
      exact h
  | cons branch branches ih =>
      intro hbranches u v h
      have hbranch : branchRespectsShiftTail branch :=
        hbranches branch (by simp)
      have hrest : ∀ branch' ∈ branches,
          branchRespectsShiftTail branch' := by
        intro branch' hmem
        exact hbranches branch' (by simp [hmem])
      have hstep : routingWordStep (branch u) u =
          routingWordStep (branch v) v := by
        apply ih hrest
        exact h
      exact routingWordStep_injective_of_branchRespectsShiftTail
        branch hbranch hstep

theorem scheduledWord_bijective
    {k : ℕ} [NeZero k]
    (branches : List ((Fin k → Bool) → Bool))
    (hbranches : ∀ branch ∈ branches, branchRespectsShiftTail branch) :
    Function.Bijective (scheduledWord branches) := by
  refine ⟨scheduledWord_injective branches hbranches, ?_⟩
  exact Finite.surjective_of_injective
    (scheduledWord_injective branches hbranches)

theorem scheduledWord_walk_at
    {k m : ℕ} [NeZero k] [NeZero m]
    (branches : List ((Fin k → Bool) → Bool))
    (w : Fin k → Bool) (i : Fin m) :
    WrappedDeBruijnWalk branches.length (w, i)
      (scheduledWord branches w, wrappedLayerAdvance branches.length i) := by
  induction branches generalizing w i with
  | nil =>
      exact WrappedDeBruijnWalk.nil _
  | cons branch branches ih =>
      refine WrappedDeBruijnWalk.cons (branch := branch w) ?_
      change WrappedDeBruijnWalk branches.length
        (routingWordStep (branch w) w, wrappedNext i) _
      simpa [scheduledWord, wrappedLayerAdvance] using
        (ih (w := routingWordStep (branch w) w) (i := wrappedNext i))

/-- The vertex occupied after the first `t` stages of the schedule by the packet that starts at
word `w` in layer `i`. -/
def scheduledVertexAt {k m : ℕ} [NeZero k] [NeZero m]
    (branches : List ((Fin k → Bool) → Bool)) (t : ℕ)
    (w : Fin k → Bool) (i : Fin m) : WrappedDeBruijnVertex k m :=
  (scheduledWord (branches.take t) w, wrappedLayerAdvance t i)

/-- At every time `t`, packets starting in the same layer at distinct words occupy distinct
vertices: no two packets collide. -/
theorem scheduledVertexAt_injective
    {k m : ℕ} [NeZero k] [NeZero m]
    (branches : List ((Fin k → Bool) → Bool))
    (hbranches : ∀ branch ∈ branches, branchRespectsShiftTail branch)
    (t : ℕ) (i : Fin m) :
    Function.Injective (fun w => scheduledVertexAt branches t w i) := by
  intro u v h
  have hword := congrArg Prod.fst h
  apply scheduledWord_injective (branches.take t) ?_ hword
  intro branch hmem
  exact hbranches branch (List.mem_of_mem_take hmem)

/-- For `t` at most the schedule length, the first `t` stages trace a walk of length `t` from the
starting vertex to `scheduledVertexAt branches t w i`. -/
theorem scheduledPrefix_walk
    {k m : ℕ} [NeZero k] [NeZero m]
    (branches : List ((Fin k → Bool) → Bool))
    {t : ℕ} (ht : t ≤ branches.length)
    (w : Fin k → Bool) (i : Fin m) :
    WrappedDeBruijnWalk t (w, i) (scheduledVertexAt branches t w i) := by
  have htake : (branches.take t).length = t := List.length_take_of_le ht
  simpa [scheduledVertexAt, htake] using
    (scheduledWord_walk_at (branches := branches.take t) w i)

end
end
end PCP.BenSassonSudan
