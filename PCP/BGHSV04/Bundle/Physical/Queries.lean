import PCP.BGHSV04.Bundle.Physical.Proof
import PCP.BGHSV04.Verifier.QuerySlots

/-!
# One-line local views for the physical bundled proof

In the bundled layout of §8.2 a proof position is an ambient point, not a `(point, component)`
pair.  This file defines the local views and query positions of the axis-parallel tests on that
layout: a line parameter selects one whole bundled symbol, and the component is read only after
that symbol has been decoded.  The readback lemmas show that the binary proof at each query
position is the encoding of the corresponding view.

The interpolation-node and component coordinates stay visible in the local views.  These views are
the field-valued counterpart of the binary physical verifier; they keep the bundled alphabet
rather than the flattened proof-table carrier.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The bundled symbols of `bundledPhysicalFieldOracle` along the axis-parallel line `line` in
direction `direction`, as a function of the line parameter. -/
def bundledPhysicalLineView
    {F : Type*} [OfNat F 0] {l m : ℕ}
    (shiftHeight : ℕ)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (direction : Fin m) (line : axisLineBase F m direction) :
    F → bundledProofAlphabet F l m :=
  fun t => bundledPhysicalFieldOracle shiftHeight assignment constraint
    (axisLinePoint direction line t)

/-- The proof position of the point with parameter `t` on an axis-parallel line. -/
def bundledPhysicalLinePosition
    {F : Type*} [Fintype F] [OfNat F 0] {m : ℕ}
    (direction : Fin m) (line : axisLineBase F m direction) (t : F) :
    Fin (bundledProofLength F m) :=
  bundledProofPosition (axisLinePoint direction line t)

theorem bundledPhysicalLineView_assignment
    {F : Type*} [OfNat F 0] {l m : ℕ}
    (shiftHeight : ℕ)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (direction : Fin m) (line : axisLineBase F m direction) (i : Fin l) :
    (fun t => bundledPhysicalLineView shiftHeight assignment constraint direction line t
      (assignmentSlot i)) =
      (fun t => assignment i
        (rightCyclicShiftIterate (i.val / shiftHeight)
          (axisLinePoint direction line t))) := by
  rfl

theorem bundledPhysicalLineView_constraint
    {F : Type*} [OfNat F 0] {l m : ℕ}
    (shiftHeight : ℕ)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (direction : Fin m) (line : axisLineBase F m direction)
    (i : Fin l) (j : Fin (m + 1)) (b : Fin 2) :
    (fun t => bundledPhysicalLineView shiftHeight assignment constraint direction line t
      (constraintSlot i j b)) =
      (fun t => constraint i j b
        (rightCyclicShiftIterate (j.val + i.val / shiftHeight)
          (axisLinePoint direction line t))) := by
  rfl

theorem bundledPhysicalBinaryProof_line_readback
    {F : Type*} [Fintype F] [OfNat F 0] {l m bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l m) ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (direction : Fin m) (line : axisLineBase F m direction) (t : F) :
    bundledPhysicalBinaryProof hcard shiftHeight assignment constraint
        (bundledPhysicalLinePosition direction line t) =
      fieldSymbolEncode hcard
        (bundledPhysicalLineView shiftHeight assignment constraint direction line t) := by
  exact bundledPhysicalBinaryProof_at hcard shiftHeight assignment constraint
    (axisLinePoint direction line t)

/-- The bundled symbols read by the Zero-Propagation Test on a line: a line occurrence `(side, t)`
reads the symbol at parameter `t`, and a node occurrence `k` reads the symbol at `nodes k`. -/
def bundledPhysicalZeroPropagationView
    {F : Type*} [OfNat F 0] {l m h : ℕ}
    (shiftHeight : ℕ)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (nodes : Fin h → F) (direction : Fin m)
    (line : axisLineBase F m direction)
    (q : zeroPropagationQueryIndex F h) : bundledProofAlphabet F l m :=
  match q with
  | Sum.inl ⟨_, t⟩ =>
      bundledPhysicalLineView shiftHeight assignment constraint direction line t
  | Sum.inr k =>
      bundledPhysicalLineView shiftHeight assignment constraint direction line (nodes k)

/-- The field values that the Zero-Propagation Test reads for component `(i, j, b)`: a line
occurrence `(side, t)` reads constraint layer `j.succ` (side `0`) or `j.castSucc` (side `1`) at
parameter `t`, and a node occurrence `k` reads layer `j.castSucc` at `nodes k`. -/
def bundledPhysicalZeroPropagationComponent
    {F : Type*} [OfNat F 0] {l m h : ℕ}
    (shiftHeight : ℕ)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (nodes : Fin h → F) (direction : Fin m)
    (line : axisLineBase F m direction) (i : Fin l) (j : Fin m) (b : Fin 2)
    (q : zeroPropagationQueryIndex F h) : F :=
  match q with
  | Sum.inl ⟨side, t⟩ =>
      let stage : Fin (m + 1) := if side = 0 then j.succ else j.castSucc
      bundledPhysicalLineView shiftHeight assignment constraint direction line t
        (constraintSlot i stage b)
  | Sum.inr k =>
      bundledPhysicalLineView shiftHeight assignment constraint direction line (nodes k)
        (constraintSlot i j.castSucc b)

theorem bundledPhysicalZeroPropagationComponent_eq_constraint
    {F : Type*} [Field F] {l m h : ℕ}
    (shiftHeight : ℕ)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (nodes : Fin h → F) (direction : Fin m)
    (line : axisLineBase F m direction) (i : Fin l) (j : Fin m) (b : Fin 2)
    (q : zeroPropagationQueryIndex F h) :
    bundledPhysicalZeroPropagationComponent shiftHeight assignment constraint nodes direction
        line i j b q =
      match q with
      | Sum.inl ⟨side, t⟩ =>
          let stage : Fin (m + 1) := if side = 0 then j.succ else j.castSucc
          constraint i stage b
            (rightCyclicShiftIterate (stage.val + i.val / shiftHeight)
              (axisLinePoint direction line t))
      | Sum.inr k =>
          constraint i j.castSucc b
            (rightCyclicShiftIterate (j.val + i.val / shiftHeight)
              (axisLinePoint direction line (nodes k))) := by
  cases q with
  | inl q =>
      rcases q with ⟨side, t⟩
      fin_cases side <;>
        simp [bundledPhysicalZeroPropagationComponent,
          bundledPhysicalLineView,
          bundledPhysicalFieldOracle, constraintSlot]
  | inr k =>
      simp [bundledPhysicalZeroPropagationComponent,
        bundledPhysicalLineView,
        bundledPhysicalFieldOracle, constraintSlot]

/-- The proof positions read by the Zero-Propagation Test on a line. -/
def bundledPhysicalZeroPropagationQueryPosition
    {F : Type*} [Fintype F] [OfNat F 0] {m h : ℕ}
    (nodes : Fin h → F) (direction : Fin m)
    (line : axisLineBase F m direction)
    (q : zeroPropagationQueryIndex F h) : Fin (bundledProofLength F m) :=
  match q with
  | Sum.inl ⟨_, t⟩ => bundledPhysicalLinePosition direction line t
  | Sum.inr k => bundledPhysicalLinePosition direction line (nodes k)

theorem bundledPhysicalBinaryProof_zeroPropagation_readback
    {F : Type*} [Field F] [Fintype F] {l m h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l m) ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (nodes : Fin h → F) (direction : Fin m)
    (line : axisLineBase F m direction)
    (q : zeroPropagationQueryIndex F h) :
    bundledPhysicalBinaryProof hcard shiftHeight assignment constraint
        (bundledPhysicalZeroPropagationQueryPosition nodes direction line q) =
      fieldSymbolEncode hcard
        (bundledPhysicalZeroPropagationView shiftHeight assignment constraint nodes
          direction line q) := by
  cases q with
  | inl q =>
      rcases q with ⟨side, t⟩
      simpa [bundledPhysicalZeroPropagationQueryPosition,
        bundledPhysicalZeroPropagationView, bundledPhysicalLinePosition,
        bundledPhysicalLineView] using
        (bundledPhysicalBinaryProof_line_readback hcard shiftHeight assignment constraint
          direction line t)
  | inr k =>
      simpa [bundledPhysicalZeroPropagationQueryPosition,
        bundledPhysicalZeroPropagationView, bundledPhysicalLinePosition,
        bundledPhysicalLineView] using
        (bundledPhysicalBinaryProof_line_readback hcard shiftHeight assignment constraint
          direction line (nodes k))

/-- The bundled symbol read by Identity occurrence `(i, b, t)`: the symbol at parameter `t`. -/
def bundledPhysicalIdentityView
    {F : Type*} [OfNat F 0] {l m : ℕ}
    (shiftHeight : ℕ)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (direction : Fin m) (line : axisLineBase F m direction)
    (q : identityQuerySlot F l) : bundledProofAlphabet F l m :=
  bundledPhysicalLineView shiftHeight assignment constraint direction line q.2.2

/-- The field value read by Identity occurrence `(i, b, t)`: the last-layer constraint coordinate
`constraintSlot i (Fin.last m) b` of the symbol at parameter `t`. -/
def bundledPhysicalIdentityComponent
    {F : Type*} [OfNat F 0] {l m : ℕ}
    (shiftHeight : ℕ)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (direction : Fin m) (line : axisLineBase F m direction)
    (q : identityQuerySlot F l) : F :=
  bundledPhysicalIdentityView shiftHeight assignment constraint direction line q
    (constraintSlot q.1 (Fin.last m) q.2.1)

theorem bundledPhysicalIdentityComponent_eq_constraint
    {F : Type*} [Field F] {l m : ℕ}
    (shiftHeight : ℕ)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (direction : Fin m) (line : axisLineBase F m direction)
    (q : identityQuerySlot F l) :
    bundledPhysicalIdentityComponent shiftHeight assignment constraint direction line q =
      constraint q.1 (Fin.last m) q.2.1
        (rightCyclicShiftIterate ((Fin.last m).val + q.1.val / shiftHeight)
          (axisLinePoint direction line q.2.2)) := by
  rfl

/-- The proof position read by Identity occurrence `(i, b, t)`. -/
def bundledPhysicalIdentityQueryPosition
    {F : Type*} [Fintype F] [OfNat F 0] {l m : ℕ}
    (direction : Fin m) (line : axisLineBase F m direction)
    (q : identityQuerySlot F l) : Fin (bundledProofLength F m) :=
  bundledPhysicalLinePosition direction line q.2.2

theorem bundledPhysicalBinaryProof_identity_readback
    {F : Type*} [Field F] [Fintype F] {l m bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l m) ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (direction : Fin m) (line : axisLineBase F m direction)
    (q : identityQuerySlot F l) :
    bundledPhysicalBinaryProof hcard shiftHeight assignment constraint
        (bundledPhysicalIdentityQueryPosition direction line q) =
      fieldSymbolEncode hcard
        (bundledPhysicalIdentityView shiftHeight assignment constraint direction line q) := by
  rcases q with ⟨i, b, t⟩
  exact bundledPhysicalBinaryProof_line_readback hcard shiftHeight assignment constraint
    direction line t

end

end
end PCP.BGHSV04
