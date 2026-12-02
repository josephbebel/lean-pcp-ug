import PCP.BGHSV04.Bundle.Physical.Edge
import PCP.BGHSV04.Verifier.RandomCarriers

/-!
# Partition fibers and axis-parallel lines for the Edge-Consistency query

The Edge-Consistency Test of §8.2 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust
PCPs of Proximity, Shorter PCPs and Applications to Coding*, reads the bundled proof on one
axis-parallel line. The verifier's randomness `AlgebraicTestRandom.edgeFiber` is a
`partitionRandom F n`, and the queried line is `lastCoordinateFiberPoint` (the last coordinate
free), while the two-line readback of `PCP.BGHSV04.Bundle.Physical.Edge` is stated with
`axisLineBase`/`axisLinePoint` and the coordinate `⟨0, hm⟩` free. This file shows that every
`lastCoordinateFiberPoint` line is an `axisLinePoint` line for the coordinate `Fin.last n`
(`lastCoordinateFiberPoint_eq_axisLinePoint`), and that at ambient dimension one the paper's
neighbour maps `Γ̃_{i,0}` and `Γ̃_{i,1}` are the identity and a parameter shift
(`structuredNeighborOneAt_eq_edgeNudgeNeighbor`).

The two conventions differ in the shift exponent. `structuredNeighborOneAt_shifted_update` uses
that the free coordinate `⟨0, hm⟩` has value `0`, so `(finRotate m)^[k] ⟨0, hm⟩ = k % m`
(`finRotate_iterate_zero`), which matches the target coordinate `⌊i/h⌋ mod m` of `Γ̃_{i,1}` at
`k = ⌊i/h⌋`. At `Fin.last n` the value is `n`, so the matching exponent is `k = ⌊i/h⌋ + 1`
(`finRotate_iterate_last`, `structuredNeighborOneAt_shifted_update_last`); equivalently, the two
conventions differ by the relabeling `Π ↦ Π ∘ S` of the bundled oracle, where `S` is the cyclic
shift. -/

namespace PCP.BGHSV04
section



noncomputable section

/-- The `axisLineBase` witness (at the last coordinate) corresponding to a partition fiber. -/
def partitionAxisBase {F : Type*} [Field F] {n : ℕ} (fiberIndex : partitionRandom F n) :
    axisLineBase F (n + 1) (Fin.last n) :=
  ⟨Fin.lastCases 0 fiberIndex, by simp⟩

/-- `lastCoordinateFiberPoint` is `axisLinePoint` at the last coordinate, with base point
`partitionAxisBase fiberIndex`: the partition-fiber lines of `AlgebraicTestRandom.edgeFiber` are
the axis-parallel lines of `PCP.BGHSV04.Bundle.Physical.Edge`. -/
theorem lastCoordinateFiberPoint_eq_axisLinePoint
    {F : Type*} [Field F] {n : ℕ} (fiberIndex : partitionRandom F n) (t : F) :
    lastCoordinateFiberPoint fiberIndex t =
      axisLinePoint (Fin.last n) (partitionAxisBase fiberIndex) t := by
  funext i
  induction i using Fin.lastCases with
  | last =>
      simp [lastCoordinateFiberPoint, axisLinePoint, partitionAxisBase]
  | cast j =>
      simp [lastCoordinateFiberPoint, axisLinePoint, partitionAxisBase]

/-- The paper's `Γ̃_{i,0}`: the identity neighbour map. -/
def edgeIdentityNeighbor {F : Type*} {l m : ℕ} :
    Fin l → (Fin m → F) → (Fin m → F) :=
  fun _ x => x

/-- The paper's `Γ̃_{i,1}` at ambient dimension one: adding `edgeNudge i` (in the construction,
the basis vector `e_{i mod h}`) to the single coordinate.

At `m = 1` the whole ambient space is one line, so `Γ̃_{i,1}` is the shift of the line parameter
by `edgeNudge i`, the parameter read by the fifth Edge query of `bundledPhysicalEdgeSlotIndex`. -/
def edgeNudgeNeighbor {F : Type*} [Add F] {l : ℕ} (edgeNudge : Fin l → F)
    (i : Fin l) (x : Fin 1 → F) : Fin 1 → F :=
  fun j => x j + edgeNudge i

theorem edgeIdentityNeighbor_lastCoordinateFiberPoint
    {F : Type*} [Field F] {l : ℕ}
    (fiberIndex : partitionRandom F 0) (i : Fin l) (t : F) :
    edgeIdentityNeighbor i (lastCoordinateFiberPoint fiberIndex t) =
      lastCoordinateFiberPoint fiberIndex t := rfl

theorem edgeNudgeNeighbor_lastCoordinateFiberPoint
    {F : Type*} [Field F] {l : ℕ} (edgeNudge : Fin l → F)
    (fiberIndex : partitionRandom F 0) (i : Fin l) (t : F) :
    edgeNudgeNeighbor edgeNudge i (lastCoordinateFiberPoint fiberIndex t) =
      lastCoordinateFiberPoint fiberIndex (t + edgeNudge i) := by
  funext j
  fin_cases j
  rfl

/-- At ambient dimension one, the structured neighbour map `Γ̃_{i,1}` of §6.2
(`structuredNeighborOneAt`) is `edgeNudgeNeighbor` with
`edgeNudge := bundledPhysicalEdgeBasisNudge basis hhf hhh`. So the Edge query of the bundled
construction, which reads the line parameter shifted by `edgeNudge i`, tests the paper's
neighbour relation. -/
theorem structuredNeighborOneAt_eq_edgeNudgeNeighbor
    {F : Type*} [Field F] [Algebra (ZMod 2) F] {f h l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (hhf : h ≤ f) (hhh : 0 < h) (i : Fin l) :
    structuredNeighborOneAt basis hhf Nat.one_pos hhh i.1 =
      edgeNudgeNeighbor (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh) i := by
  funext x j
  fin_cases j
  simp only [structuredNeighborOneAt, structuredNeighborOne, edgeNudgeNeighbor,
    bundledPhysicalEdgeBasisNudge, Nat.mod_one, Function.update_self]

end

end
end PCP.BGHSV04
