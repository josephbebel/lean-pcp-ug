import PCP.BGHSV04.Bundle.Physical.Queries
import PCP.BGHSV04.Structured.Neighbor

/-!
# Two-line readback for the Edge-Consistency Test on the physical bundle

With the Equation (5) bundling, the values needed by the Edge-Consistency Test at the current
layer and at the two outgoing assignment locations are all read from one axis-parallel line `L`
or from its preimage `S^{-1}(L)` under the cyclic shift `S` (§8.2 of the paper). This file proves
the rotation and coordinate-update identities behind that readback, defines the five-point
query view on the two lines (`bundledPhysicalEdgePointView`), and shows that the field values
read there are the paper's (`bundledPhysicalEdgeFieldView_eq_paper`).
-/

namespace PCP.BGHSV04
section



noncomputable section

/-- The inverse of the right cyclic shift used in Equation (5). -/
def leftCyclicShift
    {F : Type*} {m : ℕ} (x : Fin m → F) : Fin m → F :=
  fun i => x ((finRotate m) i)

theorem rightCyclicShift_leftCyclicShift
    {F : Type*} {m : ℕ} (x : Fin m → F) :
    rightCyclicShift (leftCyclicShift x) = x := by
  funext i
  change x ((finRotate m) ((finRotate m).symm i)) = x i
  rw [Equiv.apply_symm_apply]

theorem leftCyclicShift_rightCyclicShift
    {F : Type*} {m : ℕ} (x : Fin m → F) :
    leftCyclicShift (rightCyclicShift x) = x := by
  funext i
  change x ((finRotate m).symm ((finRotate m) i)) = x i
  rw [Equiv.symm_apply_apply]

theorem rightCyclicShiftIterate_succ_leftCyclicShift
    {F : Type*} {m : ℕ} (k : ℕ) (x : Fin m → F) :
    rightCyclicShiftIterate (k + 1) (leftCyclicShift x) =
      rightCyclicShiftIterate k x := by
  change (rightCyclicShift (F := F))^[k + 1] (leftCyclicShift x) =
    (rightCyclicShift (F := F))^[k] x
  rw [show k + 1 = Nat.succ k by omega, Function.iterate_succ_apply]
  rw [rightCyclicShift_leftCyclicShift]

theorem finRotate_iterate_val
    {m : ℕ} (k : ℕ) (q : Fin m) :
    ((finRotate m)^[k] q).val = (q.val + k) % m := by
  induction k generalizing q with
  | zero =>
      simp [Nat.mod_eq_of_lt q.isLt]
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      have h := ih (q := finRotate m q)
      rw [h]
      simp [finRotate_apply, Fin.add_def, Nat.add_comm, Nat.add_left_comm]

theorem rightCyclicShiftIterate_eval_rotate
    {F : Type*} {m : ℕ} (k : ℕ) (x : Fin m → F) (q : Fin m) :
    rightCyclicShiftIterate k x ((finRotate m)^[k] q) = x q := by
  induction k generalizing x q with
  | zero =>
      simp [rightCyclicShiftIterate]
  | succ k ih =>
      change (rightCyclicShift (F := F))^[Nat.succ k] x
        ((finRotate m)^[Nat.succ k] q) = x q
      rw [Function.iterate_succ_apply (rightCyclicShift (F := F)) k x]
      rw [Function.iterate_succ_apply (finRotate m) k q]
      have h := ih (x := rightCyclicShift x) (q := finRotate m q)
      simp only [rightCyclicShiftIterate] at h
      rw [h]
      change x ((finRotate m).symm ((finRotate m) q)) = x q
      rw [Equiv.symm_apply_apply]

theorem rightCyclicShift_update
    {F : Type*} {m : ℕ} (x : Fin m → F) (q : Fin m) (v : F) :
    rightCyclicShift (Function.update x q v) =
      Function.update (rightCyclicShift x) (finRotate m q) v := by
  classical
  funext i
  by_cases hi : i = finRotate m q
  · subst i
    simp only [rightCyclicShift]
    rw [Equiv.symm_apply_apply, Function.update_self]
    exact (Function.update_self (finRotate m q) v (rightCyclicShift x)).symm
  · have hpre : (finRotate m).symm i ≠ q := by
      intro hpre
      apply hi
      exact (finRotate m).apply_symm_apply i |>.symm.trans
        (congrArg (finRotate m) hpre)
    simp only [rightCyclicShift]
    rw [Function.update_of_ne hpre, Function.update_of_ne hi]
    change x ((finRotate m).symm i) = x ((finRotate m).symm i)
    rfl

theorem rightCyclicShiftIterate_update
    {F : Type*} {m : ℕ} (k : ℕ) (x : Fin m → F) (q : Fin m) (v : F) :
    rightCyclicShiftIterate k (Function.update x q v) =
      Function.update (rightCyclicShiftIterate k x)
        ((finRotate m)^[k] q) v := by
  induction k generalizing x q v with
  | zero =>
      simp [rightCyclicShiftIterate]
  | succ k ih =>
      change (rightCyclicShift (F := F))^[Nat.succ k] (Function.update x q v) =
        Function.update ((rightCyclicShift (F := F))^[Nat.succ k] x)
          ((finRotate m)^[Nat.succ k] q) v
      rw [Function.iterate_succ_apply, rightCyclicShift_update]
      have h := ih (x := rightCyclicShift x) (q := finRotate m q) (v := v)
      simp only [rightCyclicShiftIterate] at h
      rw [h]
      simp only [Function.iterate_succ_apply]

theorem axisLinePoint_add_eq_update
    {F : Type*} [Field F] {m : ℕ} (direction : Fin m)
    (line : axisLineBase F m direction) (t c : F) :
    axisLinePoint direction line (t + c) =
      Function.update (axisLinePoint direction line t) direction
        ((axisLinePoint direction line t) direction + c) := by
  funext q
  by_cases hq : q = direction
  · subst q
    simp [axisLinePoint, Function.update]
  · simp [axisLinePoint, Function.update, hq]

/-- The §8.2 identity `Γ̃(S^k(x)) = S^k(x')` for an arbitrary free coordinate and shift.

Moving one step along an axis-parallel line by a `GF(2)`-basis vector, and then applying `k`
cyclic shifts, is the same as applying the shifts first and then toggling the coordinate that the
shift moved the free coordinate to.  This is the coordinate-free form of the computation displayed
in §8.2 of the paper (the Edge-Consistency paragraph): there the free coordinate is `0` and the
shift exponent is `⌊i/h⌋`, so the toggled coordinate is `⌊i/h⌋ mod m`, exactly the coordinate that
`Γ̃_{i,1}` updates. -/
theorem structuredNeighborOne_shifted_axisLinePoint
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hhf : h ≤ f)
    (k : ℕ) (u : Fin h) (q₀ : Fin m) (line : axisLineBase F m q₀) (t : F) :
    rightCyclicShiftIterate k
        (axisLinePoint q₀ line (t + b ⟨u.1, Nat.lt_of_lt_of_le u.2 hhf⟩)) =
      structuredNeighborOne b hhf ((finRotate m)^[k] q₀) u
        (rightCyclicShiftIterate k (axisLinePoint q₀ line t)) := by
  rw [axisLinePoint_add_eq_update q₀ line t (b ⟨u.1, Nat.lt_of_lt_of_le u.2 hhf⟩),
    rightCyclicShiftIterate_update k (axisLinePoint q₀ line t) q₀
      ((axisLinePoint q₀ line t) q₀ + b ⟨u.1, Nat.lt_of_lt_of_le u.2 hhf⟩)]
  unfold structuredNeighborOne
  rw [rightCyclicShiftIterate_eval_rotate k (axisLinePoint q₀ line t) q₀]

/-- The free coordinate `0` is carried by `S^k` to the coordinate `k mod m`. -/
theorem finRotate_iterate_zero
    {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (finRotate m)^[k] (⟨0, hm⟩ : Fin m) = ⟨k % m, Nat.mod_lt _ hm⟩ := by
  apply Fin.ext
  simpa using finRotate_iterate_val k (⟨0, hm⟩ : Fin m)

/-- The *last* coordinate of `F^{n+1}` is carried by `S^{k+1}` to the coordinate `k mod (n+1)`.

This is the last-axis-parallel-line analogue of `finRotate_iterate_zero`.  It is the reason the
bundling shift used with the `lastCoordinateFiberPoint` line convention of
`AlgebraicTestRandom.edgeFiber` must be `S^{⌊i/h⌋+1}` rather than the paper's `S^{⌊i/h⌋}`: the two
conventions differ by the single global relabeling `Π ↦ Π ∘ S`, which is exactly the difference
between first- and last-axis-parallel line partitions. -/
theorem finRotate_iterate_last
    {n : ℕ} (k : ℕ) :
    (finRotate (n + 1))^[k + 1] (Fin.last n) =
      ⟨k % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
  apply Fin.ext
  have h := finRotate_iterate_val (k + 1) (Fin.last n)
  rw [h]
  have : (Fin.last n).val + (k + 1) = k + (n + 1) := by
    simp [Fin.val_last]; omega
  rw [this, Nat.add_mod_right]

theorem structuredNeighborOneAt_shifted_update
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hhf : h ≤ f)
    (hm : 0 < m) (hhh : 0 < h) (i : ℕ) (line : axisLineBase F m ⟨0, hm⟩)
    (t : F) :
    rightCyclicShiftIterate (i / h)
        (axisLinePoint ⟨0, hm⟩ line
          (t + b ⟨i % h, Nat.lt_of_lt_of_le (Nat.mod_lt _ hhh) hhf⟩)) =
      structuredNeighborOneAt b hhf hm hhh i
        (rightCyclicShiftIterate (i / h)
          (axisLinePoint ⟨0, hm⟩ line t)) := by
  rw [structuredNeighborOne_shifted_axisLinePoint b hhf (i / h)
      (⟨i % h, Nat.mod_lt _ hhh⟩ : Fin h) (⟨0, hm⟩ : Fin m) line t,
    finRotate_iterate_zero hm (i / h)]
  rfl

/-- The Edge-Consistency neighbour identity for *last*-axis-parallel lines.

`AlgebraicTestRandom.edgeFiber` builds its line with the last coordinate free
(`lastCoordinateFiberPoint`), which by `lastCoordinateFiberPoint_eq_axisLinePoint` is the
`axisLinePoint` line at `Fin.last n`.  With that convention the paper's identity
`Γ̃_{i,1}(S^{k}(x)) = S^{k}(x')` holds for the shift exponent `k = ⌊i/h⌋ + 1` instead of
`k = ⌊i/h⌋`; see `finRotate_iterate_last`. -/
theorem structuredNeighborOneAt_shifted_update_last
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h n : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hhf : h ≤ f)
    (hhh : 0 < h) (i : ℕ) (line : axisLineBase F (n + 1) (Fin.last n)) (t : F) :
    rightCyclicShiftIterate (i / h + 1)
        (axisLinePoint (Fin.last n) line
          (t + b ⟨i % h, Nat.lt_of_lt_of_le (Nat.mod_lt _ hhh) hhf⟩)) =
      structuredNeighborOneAt b hhf (Nat.succ_pos n) hhh i
        (rightCyclicShiftIterate (i / h + 1)
          (axisLinePoint (Fin.last n) line t)) := by
  rw [structuredNeighborOne_shifted_axisLinePoint b hhf (i / h + 1)
      (⟨i % h, Nat.mod_lt _ hhh⟩ : Fin h) (Fin.last n) line t,
    finRotate_iterate_last (n := n) (i / h)]
  rfl

/-! ### The two-line carrier of the Robust Edge-Consistency Test

§8.2 of the paper shows that all values needed to check well-formedness of `P_{i,0}` at every
point of `S^{⌊i/h⌋}(L)`, for every component `i`, are obtained by querying `Π` on the two lines
`L` and `S^{-1}(L)` only. The following definitions record those `2|F|` physical points, and
`bundledPhysicalEdgePointView` is defined as a function of them. Consequently the Edge part of
the bundled physical query slot is indexed by `Fin 2 × F` and carries no factor `Fin l` for the
component. -/

/-- The physical point of the two-line Edge carrier: flag `0` selects the line `L` and flag `1`
selects `S^{-1}(L)`. -/
def bundledPhysicalEdgeLinePoint
    {F : Type*} [Field F] {m : ℕ} (q₀ : Fin m)
    (line : axisLineBase F m q₀) (q : Fin 2 × F) : Fin m → F :=
  if q.1 = 0 then axisLinePoint q₀ line q.2
  else leftCyclicShift (axisLinePoint q₀ line q.2)

/-- Which of the two queried lines carries the outgoing-layer values of component `i`.

`S^{⌊next(i)/h⌋}`, with `next = nextLayer`, is either `S^{⌊i/h⌋}` or `S^{⌊i/h⌋+1}`; in the first
case (flag `0`) the outgoing values sit on `L` and otherwise (flag `1`) on `S^{-1}(L)`. -/
def bundledPhysicalEdgeLineFlag
    {l : ℕ} (h : ℕ) (nextLayer : Fin l → Fin l) (i : Fin l) : Fin 2 :=
  if (nextLayer i).1 / h = i.1 / h then 0 else 1

/-- The `(line, parameter)` pair of the two-line carrier read by the `k`-th of the five Edge
occurrences of component `i` at line parameter `t`.

Occurrences `0,1,2` (the two `P_{i,0}` components and `Ã_i`) sit at `(L, t)`; occurrence `3`
(`Ã_{i+1}`) sits at `(·, t)` on the line selected by `bundledPhysicalEdgeLineFlag`; occurrence `4`
(`Ã_{i+1} ∘ Γ̃_{i,1}`) sits on the same line at the nudged parameter `t + e_{i mod h}`. -/
def bundledPhysicalEdgeSlotIndex
    {F : Type*} [Add F] {l : ℕ}
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (i : Fin l) (t : F) (k : Fin 5) : Fin 2 × F :=
  ![ (0, t), (0, t), (0, t), (edgeFlag i, t), (edgeFlag i, t + edgeNudge i) ] k

/-- The paper's `Γ̃_{i,1}` line-parameter step: the `GF(2)`-basis vector `e_{i mod h}`. -/
def bundledPhysicalEdgeBasisNudge
    {F : Type*} [Field F] [Algebra (ZMod 2) F] {f h l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (hhf : h ≤ f) (hhh : 0 < h)
    (i : Fin l) : F :=
  basis ⟨i.1 % h, Nat.lt_of_lt_of_le (Nat.mod_lt _ hhh) hhf⟩

/-- The `(line, parameter)` pair of the two-line carrier read by the `k`-th Edge occurrence of
component `i` at line parameter `t`, with the line flag `bundledPhysicalEdgeLineFlag` and the
basis step `bundledPhysicalEdgeBasisNudge`. -/
def bundledPhysicalEdgeLineSlot
    {F : Type*} [Field F] [Algebra (ZMod 2) F] {f h l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (hhf : h ≤ f) (hhh : 0 < h)
    (nextLayer : Fin l → Fin l) (i : Fin l) (t : F) (k : Fin 5) : Fin 2 × F :=
  bundledPhysicalEdgeSlotIndex (bundledPhysicalEdgeLineFlag h nextLayer)
    (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh) i t k

/-- The structured neighbour map `Γ̃_{i,1}` for an axis line with an arbitrary free coordinate
`direction`: the coordinate updated by the structured neighbour step is `direction` translated by
`⌊i/h⌋`, the coordinate to which the cyclic shift moves the free coordinate. This is the form
needed when the physical edge fiber is presented as a `Fin.last n` fiber. -/
def structuredNeighborOneAtDirection
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hhf : h ≤ f)
    (hm : 0 < m) (hhh : 0 < h) (direction : Fin m) (i : ℕ) (z : Fin m → F) :
    Fin m → F :=
  structuredNeighborOne b hhf
    ⟨(direction.1 + i / h) % m, Nat.mod_lt _ hm⟩
    ⟨i % h, Nat.mod_lt _ hhh⟩ z

theorem structuredNeighborOneAtDirection_shifted_update
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hhf : h ≤ f)
    (hm : 0 < m) (hhh : 0 < h) (direction : Fin m) (i : ℕ)
    (line : axisLineBase F m direction) (t : F) :
    rightCyclicShiftIterate (i / h)
        (axisLinePoint direction line
          (t + b ⟨i % h, Nat.lt_of_lt_of_le (Nat.mod_lt _ hhh) hhf⟩)) =
      structuredNeighborOneAtDirection b hhf hm hhh direction i
        (rightCyclicShiftIterate (i / h)
          (axisLinePoint direction line t)) := by
  let k : ℕ := i / h
  let q₀ : Fin m := direction
  let t' : Fin m := ⟨(direction.1 + i / h) % m, Nat.mod_lt _ hm⟩
  let u : Fin h := ⟨i % h, Nat.mod_lt _ hhh⟩
  let c : F := b ⟨u.1, Nat.lt_of_lt_of_le u.2 hhf⟩
  have hpoint :
      axisLinePoint q₀ line (t + c) =
        Function.update (axisLinePoint q₀ line t) q₀
          ((axisLinePoint q₀ line t) q₀ + c) := by
    exact axisLinePoint_add_eq_update q₀ line t c
  have hcoord : (finRotate m)^[k] q₀ = t' := by
    apply Fin.ext
    simpa [k, q₀, t'] using finRotate_iterate_val k q₀
  have hvalue : rightCyclicShiftIterate k (axisLinePoint q₀ line t) t' =
      (axisLinePoint q₀ line t) q₀ := by
    rw [← hcoord]
    exact rightCyclicShiftIterate_eval_rotate k (axisLinePoint q₀ line t) q₀
  rw [show i / h = k by rfl, hpoint,
    rightCyclicShiftIterate_update k (axisLinePoint q₀ line t) q₀
      ((axisLinePoint q₀ line t) q₀ + c)]
  unfold structuredNeighborOneAtDirection structuredNeighborOne
  rw [hcoord, hvalue]

/-- The five physical points read by the Edge test for component `i` at parameter `t` of the axis
line `line` (free coordinate `0`). -/
def bundledPhysicalEdgePointView
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hhh : 0 < h)
    (nextLayer : Fin l → Fin l) (hm : 0 < m)
    (line : axisLineBase F m ⟨0, hm⟩) (i : Fin l) (t : F) :
    Fin 5 → (Fin m → F) :=
  fun k => bundledPhysicalEdgeLinePoint ⟨0, hm⟩ line
    (bundledPhysicalEdgeLineSlot basis hhf hhh nextLayer i t k)

/-- The five Edge points are the paper's `x, x, x, y, y'`. -/
theorem bundledPhysicalEdgePointView_eq
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hhh : 0 < h)
    (nextLayer : Fin l → Fin l) (hm : 0 < m)
    (line : axisLineBase F m ⟨0, hm⟩) (i : Fin l) (t : F) :
    bundledPhysicalEdgePointView basis hhf hhh nextLayer hm line i t =
      (let x := axisLinePoint ⟨0, hm⟩ line t
       let c := basis ⟨i.1 % h, Nat.lt_of_lt_of_le (Nat.mod_lt _ hhh) hhf⟩
       let x' := axisLinePoint ⟨0, hm⟩ line (t + c)
       let y := if (nextLayer i).1 / h = i.1 / h then x else leftCyclicShift x
       let y' := if (nextLayer i).1 / h = i.1 / h then x' else leftCyclicShift x'
       ![x, x, x, y, y']) := by
  funext k
  by_cases hsame : (nextLayer i).1 / h = i.1 / h <;>
    fin_cases k <;>
      simp [bundledPhysicalEdgePointView, bundledPhysicalEdgeLinePoint,
        bundledPhysicalEdgeLineSlot, bundledPhysicalEdgeSlotIndex,
        bundledPhysicalEdgeBasisNudge, bundledPhysicalEdgeLineFlag, hsame]

/-- The five bundled proof symbols read by the Edge test: the physical bundle
`bundledPhysicalFieldOracle` at each of the five Edge points. -/
def bundledPhysicalEdgeBundleView
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hhh : 0 < h)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (nextLayer : Fin l → Fin l) (hm : 0 < m)
    (line : axisLineBase F m ⟨0, hm⟩) (i : Fin l) (t : F) :
    Fin 5 → bundledProofAlphabet F l m :=
  fun r => bundledPhysicalFieldOracle h assignment constraint
    (bundledPhysicalEdgePointView basis hhf hhh nextLayer hm line i t r)

/-- The proof position of the `r`-th Edge point. -/
def bundledPhysicalEdgeQueryPosition
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f h m l : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hhh : 0 < h)
    (nextLayer : Fin l → Fin l) (hm : 0 < m)
    (line : axisLineBase F m ⟨0, hm⟩) (i : Fin l) (t : F) (r : Fin 5) :
    Fin (bundledProofLength F m) :=
  bundledProofPosition
    (bundledPhysicalEdgePointView basis hhf hhh nextLayer hm line i t r)

/-- The five field values used by the Edge test: the two `P_{i,0}` components and `Ã_i` from
the first three bundles, and `Ã_{next(i)}` from the last two. -/
def bundledPhysicalEdgeFieldView
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hhh : 0 < h)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (nextLayer : Fin l → Fin l) (hm : 0 < m)
    (line : axisLineBase F m ⟨0, hm⟩) (i : Fin l) (t : F) : Fin 5 → F :=
  let view := bundledPhysicalEdgeBundleView basis hhf hhh assignment constraint
    nextLayer hm line i t
  ![ view 0 (constraintSlot i (0 : Fin (m + 1)) 0),
     view 1 (constraintSlot i (0 : Fin (m + 1)) 1),
     view 2 (assignmentSlot i),
     view 3 (assignmentSlot (nextLayer i)),
     view 4 (assignmentSlot (nextLayer i)) ]

theorem bundledPhysicalBinaryProof_edge_bundle_readback
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f h m l bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l m) ≤ 2 ^ bundleBits)
    (basis : Module.Basis (Fin f) (ZMod 2) F) (hhf : h ≤ f) (hhh : 0 < h)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (nextLayer : Fin l → Fin l) (hm : 0 < m)
    (line : axisLineBase F m ⟨0, hm⟩) (i : Fin l) (t : F) (r : Fin 5) :
    bundledPhysicalBinaryProof hcard h assignment constraint
        (bundledPhysicalEdgeQueryPosition basis hhf hhh nextLayer hm line i t r) =
      fieldSymbolEncode hcard
        (bundledPhysicalEdgeBundleView basis hhf hhh assignment constraint
          nextLayer hm line i t r) := by
  simpa [bundledPhysicalEdgeQueryPosition, bundledPhysicalEdgeBundleView] using
    (bundledPhysicalBinaryProof_at hcard h assignment constraint
      (bundledPhysicalEdgePointView basis hhf hhh nextLayer hm line i t r))

/-- If the next layer of `i` lies in the same or the following block of `h` layers, the five
field values read by the Edge test are the paper's: `P_{i,0}` (both components), `Ã_i` and
`Ã_{next(i)}` at `x = S^{⌊i/h⌋}(L(t))`, and `Ã_{next(i)}` at `Γ̃_{i,1}(x)`. -/
theorem bundledPhysicalEdgeFieldView_eq_paper
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hhh : 0 < h)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (nextLayer : Fin l → Fin l) (hm : 0 < m)
    (line : axisLineBase F m ⟨0, hm⟩) (i : Fin l) (t : F)
    (hnext : (nextLayer i).1 / h = i.1 / h ∨
      (nextLayer i).1 / h = i.1 / h + 1) :
    bundledPhysicalEdgeFieldView basis hhf hhh assignment constraint
        nextLayer hm line i t =
      ![ constraint i (0 : Fin (m + 1)) 0
          (rightCyclicShiftIterate (i.1 / h)
            (axisLinePoint ⟨0, hm⟩ line t)),
         constraint i (0 : Fin (m + 1)) 1
          (rightCyclicShiftIterate (i.1 / h)
            (axisLinePoint ⟨0, hm⟩ line t)),
         assignment i
          (rightCyclicShiftIterate (i.1 / h)
            (axisLinePoint ⟨0, hm⟩ line t)),
         assignment (nextLayer i)
          (rightCyclicShiftIterate (i.1 / h)
            (axisLinePoint ⟨0, hm⟩ line t)),
         assignment (nextLayer i)
          (structuredNeighborOneAt basis hhf hm hhh i.1
            (rightCyclicShiftIterate (i.1 / h)
              (axisLinePoint ⟨0, hm⟩ line t))) ] := by
  have hsource (z : Fin m → F) :
      rightCyclicShiftIterate ((nextLayer i).1 / h)
          (if (nextLayer i).1 / h = i.1 / h then
            z else leftCyclicShift z) =
        rightCyclicShiftIterate (i.1 / h) z := by
    rcases hnext with hsame | hsucc
    · simp [hsame]
    · have hneq' : i.1 / h + 1 ≠ i.1 / h := Nat.succ_ne_self _
      rw [hsucc]
      simp only [hneq']
      exact rightCyclicShiftIterate_succ_leftCyclicShift (i.1 / h) z
  have hneighbor :
      rightCyclicShiftIterate (i.1 / h)
          (axisLinePoint ⟨0, hm⟩ line
            (t + basis ⟨i.1 % h, Nat.lt_of_lt_of_le (Nat.mod_lt _ hhh) hhf⟩)) =
        structuredNeighborOneAt basis hhf hm hhh i.1
          (rightCyclicShiftIterate (i.1 / h) (axisLinePoint ⟨0, hm⟩ line t)) :=
    structuredNeighborOneAt_shifted_update basis hhf hm hhh i.1 line t
  funext r
  by_cases hsame : (nextLayer i).1 / h = i.1 / h <;>
    simp only [hsame, ite_true, ite_false] at hsource <;>
    fin_cases r <;>
      simp [bundledPhysicalEdgeFieldView, bundledPhysicalEdgeBundleView,
        bundledPhysicalEdgePointView, bundledPhysicalEdgeLinePoint,
        bundledPhysicalEdgeLineSlot, bundledPhysicalEdgeSlotIndex,
        bundledPhysicalEdgeBasisNudge, bundledPhysicalEdgeLineFlag, hsame,
        hsource, hneighbor,
        bundledPhysicalFieldOracle, constraintSlot, assignmentSlot]

end

end
end PCP.BGHSV04
