import PCP.BGHSV04.General.LowDegree.BundlingShift
import PCP.BGHSV04.Bundle.Physical.Edge

/-!
# The Edge-Consistency readback on last-axis-parallel lines

Part of §8.2 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter
PCPs and Applications to Coding*. `bundledPhysicalEdgeFieldView_eq_paper` (in
`PCP.BGHSV04.Bundle.Physical.Edge`) proves the two-line Edge-Consistency readback over a general
ambient space: querying the bundled proof `Π` on the two lines `L` and `S^{-1}(L)` and unbundling
with `bundledPhysicalEdgeSlotIndex` gives the five values
`P_{i,0}^{(0)}, P_{i,0}^{(1)}, Ã_i, Ã_{i+1}, Ã_{i+1}∘Γ̃_{i,1}` of the paper at the shifted point
`S^{⌊i/h⌋}(x)`.

That theorem is stated for a line `L` parallel to the first axis. The verifier's random string
(`AlgebraicTestRandom.edgeFiber`, via `bundledPhysicalAlgebraicEdgePoint`) uses a line parallel to
the last axis instead, and there the shift exponent is `⌊i/h⌋ + 1`
(`structuredNeighborOneAt_shifted_update_last`, `finRotate_iterate_last`). The two conventions
differ by the global relabelling `Π ↦ Π ∘ S`, which is `bundledPhysicalFieldOracle_precomp_shift`
(in `PCP.BGHSV04.General.LowDegree.BundlingShift`).

This file proves the last-axis analogue, `bundledPhysicalEdgeFieldViewLast_eq_paper`, together with
the facts about the cyclic shift `S` it needs (`S^m = id`, the inverse shift
`leftCyclicShiftIterate`, reduction of exponents modulo `m`).
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree

noncomputable section

/-- The five Edge query points on a last-axis-parallel line: `bundledPhysicalEdgeLinePoint` on that
line at the five indices `bundledPhysicalEdgeLineSlot … i t k`, `k : Fin 5`. -/
def bundledPhysicalEdgePointViewLast
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h n l : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hhh : 0 < h)
    (nextLayer : Fin l → Fin l)
    (line : axisLineBase F (n + 1) (Fin.last n)) (i : Fin l) (t : F) :
    Fin 5 → (Fin (n + 1) → F) :=
  fun k => bundledPhysicalEdgeLinePoint (Fin.last n) line
    (bundledPhysicalEdgeLineSlot basis hhf hhh nextLayer i t k)

/-- The five field values the Edge test reads on a last-axis-parallel line: the bundled oracle of
the relabelled tables `assignment ∘ S` and `constraint ∘ S`, read at the five points
`bundledPhysicalEdgePointViewLast` in the slots `P_{i,0}^{(0)}`, `P_{i,0}^{(1)}`, `A_i`, `A_{i+1}`,
`A_{i+1}`. -/
def bundledPhysicalEdgeFieldViewLast
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h n l : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hhh : 0 < h)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (nextLayer : Fin l → Fin l)
    (line : axisLineBase F (n + 1) (Fin.last n)) (i : Fin l) (t : F) : Fin 5 → F :=
  let view : Fin 5 → bundledProofAlphabet F l (n + 1) := fun k =>
    bundledPhysicalFieldOracle h
      (fun j z => assignment j (rightCyclicShift z))
      (fun j jj b z => constraint j jj b (rightCyclicShift z))
      (bundledPhysicalEdgePointViewLast basis hhf hhh nextLayer line i t k)
  ![ view 0 (constraintSlot i (0 : Fin (n + 2)) 0),
     view 1 (constraintSlot i (0 : Fin (n + 2)) 1),
     view 2 (assignmentSlot i),
     view 3 (assignmentSlot (nextLayer i)),
     view 4 (assignmentSlot (nextLayer i)) ]

/-- `S (S^k z) = S^{k+1} z`: one more shift raises the exponent by one. This is how reading the
relabelled bundle turns the exponent `⌊j/h⌋` into `⌊j/h⌋ + 1`. -/
theorem rightCyclicShiftIterate_succ_of_shift
    {F : Type*} {m : ℕ} (k : ℕ) (z : Fin m → F) :
    rightCyclicShift (rightCyclicShiftIterate k z) = rightCyclicShiftIterate (k + 1) z := by
  change rightCyclicShift ((rightCyclicShift (F := F))^[k] z) =
    (rightCyclicShift (F := F))^[k + 1] z
  rw [Function.iterate_succ_apply']

/-- Equation (5)'s cyclic shift has order dividing the ambient dimension: `S^m = id` on `F^m`. -/
theorem rightCyclicShiftIterate_dim
    {F : Type*} {m : ℕ} (x : Fin m → F) :
    rightCyclicShiftIterate m x = x := by
  funext q
  have hq : (finRotate m)^[m] q = q := by
    apply Fin.ext
    rw [finRotate_iterate_val, Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt]
  have h := rightCyclicShiftIterate_eval_rotate (F := F) m x q
  rw [hq] at h
  exact h

theorem rightCyclicShiftIterate_add_dim
    {F : Type*} {m : ℕ} (k : ℕ) (x : Fin m → F) :
    rightCyclicShiftIterate (k + m) x = rightCyclicShiftIterate k x := by
  change (rightCyclicShift (F := F))^[k + m] x = (rightCyclicShift (F := F))^[k] x
  rw [Function.iterate_add_apply]
  change (rightCyclicShift (F := F))^[k] (rightCyclicShiftIterate m x) = _
  rw [rightCyclicShiftIterate_dim]

theorem rightCyclicShiftIterate_add_mul_dim
    {F : Type*} {m : ℕ} (k c : ℕ) (x : Fin m → F) :
    rightCyclicShiftIterate (k + m * c) x = rightCyclicShiftIterate k x := by
  induction c with
  | zero => simp
  | succ c ih =>
      have hk : k + m * (c + 1) = (k + m * c) + m := by ring
      rw [hk, rightCyclicShiftIterate_add_dim, ih]

/-- The inverse of `rightCyclicShiftIterate`: `k` applications of `S^{-1}`.

The paper's Equation (6) prover needs it explicitly: the auxiliary stages `P_{i,j}` of §6.3 are
obtained by running the zero-propagation ladder on the *conjugated* stage zero
`P_{i,0} ∘ S^{⌊i/h⌋}` and then transporting the result back by `S^{-⌊i/h⌋}`. -/
def leftCyclicShiftIterate {F : Type*} {m : ℕ} (k : ℕ) (x : Fin m → F) : Fin m → F :=
  (leftCyclicShift (F := F) (m := m))^[k] x

theorem rightCyclicShiftIterate_leftCyclicShiftIterate
    {F : Type*} {m : ℕ} (k : ℕ) (x : Fin m → F) :
    rightCyclicShiftIterate k (leftCyclicShiftIterate k x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
      have hleft : leftCyclicShiftIterate (k + 1) x =
          leftCyclicShiftIterate k (leftCyclicShift x) := by
        change (leftCyclicShift (F := F))^[k + 1] x = (leftCyclicShift (F := F))^[k] _
        rw [Function.iterate_succ_apply]
      have hright : ∀ y : Fin m → F, rightCyclicShiftIterate (k + 1) y =
          rightCyclicShift (rightCyclicShiftIterate k y) := fun y => by
        change (rightCyclicShift (F := F))^[k + 1] y = rightCyclicShift _
        rw [Function.iterate_succ_apply']
        rfl
      rw [hleft, hright, ih, rightCyclicShift_leftCyclicShift]

/-- `S^{-k}` acts on `F^m` by precomposition with the `k`-th power of the coordinate rotation. -/
theorem leftCyclicShiftIterate_eq_comp
    {F : Type*} {m : ℕ} (k : ℕ) (x : Fin m → F) :
    leftCyclicShiftIterate k x = x ∘ ((finRotate m)^[k]) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
      funext q
      have hstep : leftCyclicShiftIterate (k + 1) x =
          leftCyclicShiftIterate k (leftCyclicShift x) := by
        change (leftCyclicShift (F := F))^[k + 1] x = (leftCyclicShift (F := F))^[k] _
        rw [Function.iterate_succ_apply]
      rw [hstep, ih]
      change x ((finRotate m) ((finRotate m)^[k] q)) = x ((finRotate m)^[k + 1] q)
      rw [Function.iterate_succ_apply']

theorem leftCyclicShiftIterate_rightCyclicShiftIterate
    {F : Type*} {m : ℕ} (k : ℕ) (x : Fin m → F) :
    leftCyclicShiftIterate k (rightCyclicShiftIterate k x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
      have hright : rightCyclicShiftIterate (k + 1) x =
          rightCyclicShiftIterate k (rightCyclicShift x) := by
        change (rightCyclicShift (F := F))^[k + 1] x = (rightCyclicShift (F := F))^[k] _
        rw [Function.iterate_succ_apply]
      have hleft : ∀ y : Fin m → F, leftCyclicShiftIterate (k + 1) y =
          leftCyclicShift (leftCyclicShiftIterate k y) := fun y => by
        change (leftCyclicShift (F := F))^[k + 1] y = leftCyclicShift _
        rw [Function.iterate_succ_apply']
        rfl
      rw [hright, hleft, ih, leftCyclicShift_rightCyclicShift]

/-- **Equation (5)'s shift exponents only matter modulo the ambient dimension.**

`S` is a cyclic permutation of the `m` coordinates, so `S^k = S^{k mod m}`.  This is what makes the
Edge-Consistency two-line collapse survive the *wrap-around* layer of the routing graph, where the
outgoing layer's block index drops back to `0` while the current layer's is `l/h - 1`. -/
theorem rightCyclicShiftIterate_mod
    {F : Type*} {m : ℕ} (k : ℕ) (x : Fin m → F) :
    rightCyclicShiftIterate k x = rightCyclicShiftIterate (k % m) x := by
  conv_lhs => rw [← Nat.mod_add_div k m]
  exact rightCyclicShiftIterate_add_mul_dim (k % m) (k / m) x

/-- The outgoing layer's shift exponent, on the line selected by `bundledPhysicalEdgeLineFlag`,
agrees with the current layer's.  This is the last-axis form of the `hsource` step of
`bundledPhysicalEdgeFieldView_eq_paper`.

The hypothesis is stated *modulo the ambient dimension* because `S^{n+1} = id`
(`rightCyclicShiftIterate_mod`). This is needed: for a wrapped routing graph the last
layer's successor is layer `0`, whose block index is `0` rather than `⌊(l-1)/h⌋ + 1`, so the
literal successor condition fails there while the congruence holds. -/
theorem edgeLast_outgoing_shift_eq
    {F : Type*} {h n l : ℕ} (nextLayer : Fin l → Fin l) (i : Fin l)
    (hnext : (nextLayer i).1 / h = i.1 / h ∨
      (nextLayer i).1 / h % (n + 1) = (i.1 / h + 1) % (n + 1))
    (z : Fin (n + 1) → F) :
    rightCyclicShiftIterate ((nextLayer i).1 / h + 1)
        (if (nextLayer i).1 / h = i.1 / h then z else leftCyclicShift z) =
      rightCyclicShiftIterate (i.1 / h + 1) z := by
  by_cases hsame : (nextLayer i).1 / h = i.1 / h
  · simp [hsame]
  · rcases hnext with hbad | hmod
    · exact absurd hbad hsame
    · rw [ite_eq_right hsame, rightCyclicShiftIterate_succ_leftCyclicShift,
        rightCyclicShiftIterate_mod ((nextLayer i).1 / h) z,
        rightCyclicShiftIterate_mod (i.1 / h + 1) z, hmod]

/-- **The Edge-Consistency readback on last-axis-parallel lines.**

The general-`m` analogue of `bundledPhysicalEdgeFieldView_eq_paper` for the line convention used
by the verifier's random string: the five values `bundledPhysicalEdgeFieldViewLast` are
`P_{i,0}^{(0)}, P_{i,0}^{(1)}, Ã_i, Ã_{i+1}, Ã_{i+1}∘Γ̃_{i,1}` of the paper at `S^{⌊i/h⌋+1}(x)`. -/
theorem bundledPhysicalEdgeFieldViewLast_eq_paper
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h n l : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hhh : 0 < h)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (nextLayer : Fin l → Fin l)
    (line : axisLineBase F (n + 1) (Fin.last n)) (i : Fin l) (t : F)
    (hnext : (nextLayer i).1 / h = i.1 / h ∨
      (nextLayer i).1 / h % (n + 1) = (i.1 / h + 1) % (n + 1)) :
    bundledPhysicalEdgeFieldViewLast basis hhf hhh assignment constraint nextLayer line i t =
      ![ constraint i (0 : Fin (n + 2)) 0
          (rightCyclicShiftIterate (i.1 / h + 1)
            (axisLinePoint (Fin.last n) line t)),
         constraint i (0 : Fin (n + 2)) 1
          (rightCyclicShiftIterate (i.1 / h + 1)
            (axisLinePoint (Fin.last n) line t)),
         assignment i
          (rightCyclicShiftIterate (i.1 / h + 1)
            (axisLinePoint (Fin.last n) line t)),
         assignment (nextLayer i)
          (rightCyclicShiftIterate (i.1 / h + 1)
            (axisLinePoint (Fin.last n) line t)),
         assignment (nextLayer i)
          (structuredNeighborOneAt basis hhf (Nat.succ_pos n) hhh i.1
            (rightCyclicShiftIterate (i.1 / h + 1)
              (axisLinePoint (Fin.last n) line t))) ] := by
  have hsource := edgeLast_outgoing_shift_eq (F := F) (n := n) nextLayer i hnext
  have hneighbor :
      rightCyclicShiftIterate (i.1 / h + 1)
          (axisLinePoint (Fin.last n) line
            (t + basis ⟨i.1 % h, Nat.lt_of_lt_of_le (Nat.mod_lt _ hhh) hhf⟩)) =
        structuredNeighborOneAt basis hhf (Nat.succ_pos n) hhh i.1
          (rightCyclicShiftIterate (i.1 / h + 1) (axisLinePoint (Fin.last n) line t)) :=
    structuredNeighborOneAt_shifted_update_last basis hhf hhh i.1 line t
  funext r
  by_cases hsame : (nextLayer i).1 / h = i.1 / h <;>
    simp only [hsame, ite_true, ite_false] at hsource <;>
    fin_cases r <;>
      simp [bundledPhysicalEdgeFieldViewLast, bundledPhysicalEdgePointViewLast,
        bundledPhysicalEdgeLinePoint, bundledPhysicalEdgeLineSlot,
        bundledPhysicalEdgeSlotIndex, bundledPhysicalEdgeBasisNudge,
        bundledPhysicalEdgeLineFlag, hsame, hsource, hneighbor,
        bundledPhysicalFieldOracle, constraintSlot, assignmentSlot,
        rightCyclicShiftIterate_succ_of_shift]

end

end
end PCP.BGHSV04
