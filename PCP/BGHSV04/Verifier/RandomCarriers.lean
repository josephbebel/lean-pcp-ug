import PCP.BGHSV04.Verifier.QuerySlots
import PCP.BGHSV04.Claim85.LineSection

/-!
# Finite random carriers for the algebraic Short tests

The four algebraic tests use different finite samples.  This file makes those samples explicit:
canonical lines for the Low-Degree test, last-coordinate fibers for Edge Consistency and Identity,
and axis-parallel lines for Zero Propagation, with their cardinalities.  The direction set of the
canonical lines is a parameter; the paper's λ-biased choice is not made here.
-/

namespace PCP.BGHSV04
section



noncomputable section

/-- The point `base + t • direction y` of the canonical line `line = ⟨y, base⟩`, whose base point
has pivot coordinate `0`. -/
def canonicalLinePoint
    {F Y : Type*} [Field F] {n : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot) (t : F) : Fin (n + 1) → F :=
  line.2.1 + t • direction line.1

theorem canonicalLinePoint_zero
    {F Y : Type*} [Field F] {n : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot) :
    canonicalLinePoint direction pivot line 0 = line.2.1 := by
  simp [canonicalLinePoint]

theorem canonicalLinePoint_pivot_zero
    {F Y : Type*} [Field F] {n : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot) :
    canonicalLinePoint direction pivot line 0 (pivot line.1) = 0 := by
  have hbase := line.2.2
  simpa [canonicalLinePoint] using hbase

theorem canonicalLineRandom_card
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Y] {n : ℕ} (hn : 0 < n + 1)
    (pivot : Y → Fin (n + 1)) :
    Fintype.card (canonicalLineCarrier (F := F) pivot) =
      Fintype.card Y * Fintype.card F ^ n := by
  simpa [Nat.succ_sub_one] using
    (card_canonicalLineCarrier (F := F) (Y := Y) hn pivot)

/-- The random sample of the Edge Consistency and Identity tests: a prefix `a ∈ F^n`, selecting
the fiber `lastCoordinateFiber a`. -/
abbrev partitionRandom (F : Type*) (n : ℕ) := Fin n → F

/-- The point of the fiber selected by `fiberIndex` with last coordinate `t`. -/
def partitionPoint
    {F : Type*} {n : ℕ} (fiberIndex : partitionRandom F n) (t : F) :
    Fin (n + 1) → F :=
  lastCoordinateFiberPoint fiberIndex t

theorem partitionPoint_mem
    {F : Type*} {n : ℕ} (fiberIndex : partitionRandom F n) (t : F) :
    partitionPoint fiberIndex t ∈ lastCoordinateFiber fiberIndex := by
  exact (lastCoordinateFiberEquiv fiberIndex t).property

theorem partitionRandom_card
    {F : Type*} [Fintype F] (n : ℕ) :
    Fintype.card (partitionRandom F n) = Fintype.card F ^ n := by
  simp [partitionRandom]

/-- The random sample of the Zero Propagation test: a coordinate `j`, a layer `i`, a component
`b`, and the base point of an axis-parallel line in direction `j`. -/
abbrev zeroPropagationRandom (F : Type*) [OfNat F 0]
    (l d : ℕ) := Σ j : Fin d, Fin l × Fin 2 × axisLineBase F d j

theorem axisLineBase_card
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (j : Fin (n + 1)) :
    Fintype.card (axisLineBase F (n + 1) j) = Fintype.card F ^ n := by
  simpa [axisLineBase, Nat.succ_sub_one] using
    (canonicalLineSection_card_eq_pow_sub_one (F := F) (m := n + 1)
      (Nat.succ_pos n) j)

theorem zeroPropagationRandom_card
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l d : ℕ} (hd : 0 < d) :
    Fintype.card (zeroPropagationRandom F l d) =
      d * (l * 2 * Fintype.card F ^ (d - 1)) := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_prod, Fintype.card_fin]
  have hbase (j : Fin d) :
      Fintype.card (axisLineBase F d j) = Fintype.card F ^ (d - 1) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
    simpa [Nat.succ_sub_one] using axisLineBase_card (F := F) (n := n) j
  simp_rw [hbase]
  simp [Finset.sum_const,  Nat.mul_left_comm, Nat.mul_comm]

/-- `lowDegreeQueryPosition` on the canonical lines `canonicalLinePoint`. -/
def canonicalLowDegreeQueryPosition
    {F Y : Type*} [Field F] [Fintype F]
    {l n : ℕ} (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (q : lowDegreeQuerySlot F l (n + 1)) :
    Fin (proofOracleLength F l (n + 1)) :=
  lowDegreeQueryPosition
    (fun line' t => canonicalLinePoint direction pivot line' t) line q

/-- `edgeQueryPosition` for a fiber sampled from `partitionRandom`. -/
def partitionEdgeQueryPosition
    {F : Type*} [Field F] [Fintype F]
    {l n : ℕ} (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (fiberIndex : partitionRandom F n) (q : edgeQuerySlot F l) :
    Fin (proofOracleLength F l (n + 1)) :=
  edgeQueryPosition nextLayer gamma₀ gamma₁ fiberIndex q

/-- `identityQueryPosition` for a fiber sampled from `partitionRandom`. -/
def partitionIdentityQueryPosition
    {F : Type*} [Field F] [Fintype F]
    {l n : ℕ} (fiberIndex : partitionRandom F n)
    (q : identityQuerySlot F l) :
    Fin (proofOracleLength F l (n + 1)) :=
  identityQueryPosition fiberIndex q

/-- `zeroPropagationQueryPosition` with the random sample `r = ⟨j, i, b, base⟩` unpacked. -/
def zeroPropagationQueryPositionOfRandom
    {F : Type*} [Field F] [Fintype F]
    {l d h : ℕ} (nodes : Fin h → F)
    (r : zeroPropagationRandom F l d)
    (q : zeroPropagationQueryIndex F h) : Fin (proofOracleLength F l d) :=
  zeroPropagationQueryPosition nodes r.2.1 r.1 r.2.2.2 r.2.2.1 q

end

end
end PCP.BGHSV04
