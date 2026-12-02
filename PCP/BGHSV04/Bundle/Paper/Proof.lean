import PCP.BGHSV04.Verifier.ProofOracle

/-!
# The Equation (5) bundled proof oracle

The robust verifier of the paper queries one symbol containing every layer and constraint
component at a point of the ambient space `F^m`. `PCP.BGHSV04.Verifier.ProofOracle` gives the
flattened layout used by the binary verifier, with one position per point and slot; this file
gives the bundled layout, with one position per point whose symbol is the whole bundle
(`paperBundleAlphabet`), together with its encoding into `answerBits`-bit symbols and the
readback of individual slots.

In the bundle at `x`, the assignment of layer `i` is read at the `⌊i / h⌋`-fold cyclic shift of
`x`, and the constraint component `(i, j, b)` at the `(j + ⌊i / h⌋)`-fold shift
(`paperBundledFieldOracle`).
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The bundled alphabet: one field value for each slot of `proofOracleSlot l m`. -/
abbrev paperBundleAlphabet (F : Type*) (l m : ℕ) :=
  proofOracleSlot l m → F

/-- The number of positions of the bundled proof: one per point of `F^m`. -/
abbrev paperBundledProofLength (F : Type*) [Fintype F] (m : ℕ) :=
  Fintype.card (Fin m → F)

/-- The cyclic shift of coordinates on `F^m`: `(paperCyclicShift x) i = x (i - 1)`. -/
def paperCyclicShift
    {F : Type*} {m : ℕ} [NeZero m]
    (x : Fin m → F) : Fin m → F :=
  fun i => x (i - 1)

/-- The `k`-fold cyclic shift `paperCyclicShift^[k]`. -/
def paperCyclicShiftIterate
    {F : Type*} {m : ℕ} [NeZero m]
    (k : ℕ) (x : Fin m → F) : Fin m → F :=
  (paperCyclicShift (F := F) (m := m))^[k] x

/-- The inverse cyclic shift: `(paperCyclicShiftInverse x) i = x (i + 1)`. -/
def paperCyclicShiftInverse
    {F : Type*} {m : ℕ} [NeZero m]
    (x : Fin m → F) : Fin m → F :=
  fun i => x (i + 1)

theorem paperCyclicShiftInverse_left
    {F : Type*} {m : ℕ} [NeZero m]
    (x : Fin m → F) :
    paperCyclicShiftInverse (paperCyclicShift x) = x := by
  funext i
  simp [paperCyclicShiftInverse, paperCyclicShift]

theorem paperCyclicShiftInverse_right
    {F : Type*} {m : ℕ} [NeZero m]
    (x : Fin m → F) :
    paperCyclicShift (paperCyclicShiftInverse x) = x := by
  funext i
  simp [paperCyclicShiftInverse, paperCyclicShift]

/-- The cyclic shift as a permutation of `F^m`. -/
def paperCyclicShiftPerm
    {F : Type*} {m : ℕ} [NeZero m] : Equiv.Perm (Fin m → F) where
  toFun := paperCyclicShift
  invFun := paperCyclicShiftInverse
  left_inv := paperCyclicShiftInverse_left
  right_inv := paperCyclicShiftInverse_right

/-- The `k`-th power of the cyclic-shift permutation. -/
def paperCyclicShiftPermIterate
    {F : Type*} {m : ℕ} [NeZero m]
    (k : ℕ) : Equiv.Perm (Fin m → F) :=
  paperCyclicShiftPerm ^ k

theorem paperCyclicShiftPermIterate_apply
    {F : Type*} {m : ℕ} [NeZero m]
    (k : ℕ) (x : Fin m → F) :
    paperCyclicShiftPermIterate k x = paperCyclicShiftIterate k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
      rw [show paperCyclicShiftPermIterate (k + 1) =
        paperCyclicShiftPermIterate k * paperCyclicShiftPerm from by
          simp [paperCyclicShiftPermIterate, pow_succ]]
      change paperCyclicShiftPermIterate k (paperCyclicShiftPerm x) = _
      rw [ih]
      rfl

/-- The inverse of the `k`-fold cyclic shift. -/
def paperCyclicShiftInverseIterate
    {F : Type*} {m : ℕ} [NeZero m]
    (k : ℕ) (x : Fin m → F) : Fin m → F :=
  (paperCyclicShiftPermIterate k).symm x

theorem paperCyclicShiftInverseIterate_shiftIterate
    {F : Type*} {m : ℕ} [NeZero m]
    (k : ℕ) (x : Fin m → F) :
    paperCyclicShiftInverseIterate k (paperCyclicShiftIterate k x) = x := by
  rw [← paperCyclicShiftPermIterate_apply]
  exact (paperCyclicShiftPermIterate k).symm_apply_apply x

theorem paperCyclicShiftIterate_inverseIterate
    {F : Type*} {m : ℕ} [NeZero m]
    (k : ℕ) (x : Fin m → F) :
    paperCyclicShiftIterate k (paperCyclicShiftInverseIterate k x) = x := by
  rw [← paperCyclicShiftPermIterate_apply]
  exact (paperCyclicShiftPermIterate k).apply_symm_apply x

/-- The number of cyclic shifts applied to the point before reading slot `s`: `⌊i / h⌋` for the
assignment slot of layer `i`, and `j + ⌊i / h⌋` for the constraint slot `(i, j, b)`. -/
def paperBundleShiftExponent
    {l m : ℕ} (h : ℕ) : proofOracleSlot l m → ℕ
  | Sum.inl i => i.1 / h
  | Sum.inr (i, j, _b) => j.1 + i.1 / h

/-- The Equation (5) bundle at the point `x`: slot `s` holds the corresponding assignment or
constraint polynomial evaluated at the `paperBundleShiftExponent h s`-fold cyclic shift of `x`. -/
def paperBundledFieldOracle
    {F : Type*} {l m : ℕ} [NeZero m]
    (layerAssignment : Fin l → (Fin m → F) → F)
    (layerConstraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (h : ℕ) (_hh : 0 < h) (x : Fin m → F) : paperBundleAlphabet F l m :=
  fun s => match s with
  | Sum.inl i =>
      layerAssignment i (paperCyclicShiftIterate (i.1 / h) x)
  | Sum.inr (i, j, b) =>
      layerConstraint i j b (paperCyclicShiftIterate (j.1 + i.1 / h) x)

theorem paperBundledFieldOracle_eq_bundledFieldOracle_shifted
    {F : Type*} {l m : ℕ} [NeZero m]
    (layerAssignment : Fin l → (Fin m → F) → F)
    (layerConstraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (h : ℕ) (hh : 0 < h) (x : Fin m → F) (s : proofOracleSlot l m) :
    paperBundledFieldOracle layerAssignment layerConstraint h hh x s =
      bundledFieldOracle layerAssignment layerConstraint
        (paperCyclicShiftIterate (paperBundleShiftExponent h s) x) s := by
  cases s with
  | inl i => rfl
  | inr q => rfl

theorem paperBundledFieldOracle_assignment
    {F : Type*} {l m : ℕ} [NeZero m]
    (layerAssignment : Fin l → (Fin m → F) → F)
    (layerConstraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (h : ℕ) (hh : 0 < h) (x : Fin m → F) (i : Fin l) :
    paperBundledFieldOracle layerAssignment layerConstraint h hh x (assignmentSlot i) =
      layerAssignment i (paperCyclicShiftIterate (i.1 / h) x) := by
  rfl

theorem paperBundledFieldOracle_constraint
    {F : Type*} {l m : ℕ} [NeZero m]
    (layerAssignment : Fin l → (Fin m → F) → F)
    (layerConstraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (h : ℕ) (hh : 0 < h) (x : Fin m → F) (i : Fin l) (j : Fin (m + 1)) (b : Fin 2) :
    paperBundledFieldOracle layerAssignment layerConstraint h hh x
        (constraintSlot i j b) =
      layerConstraint i j b (paperCyclicShiftIterate (j.1 + i.1 / h) x) := by
  rfl

theorem paperBundledProofLength_eq
    {F : Type*} [Fintype F] (m : ℕ) :
    paperBundledProofLength F m = Fintype.card F ^ m := by
  simp [paperBundledProofLength]

theorem paperBundleAlphabet_card
    {F : Type*} [Fintype F] (l m : ℕ) :
    Fintype.card (paperBundleAlphabet F l m) =
      Fintype.card F ^ Fintype.card (proofOracleSlot l m) := by
  simp [paperBundleAlphabet]

/-- Encode an element of a finite type `A` with at most `2 ^ answerBits` elements as an
`answerBits`-bit symbol, via `Fintype.equivFin`. -/
def paperBundleEncode
    {A : Type*} [Fintype A] {answerBits : ℕ}
    (hcard : Fintype.card A ≤ 2 ^ answerBits) :
    A → Fin (2 ^ answerBits) :=
  fun x => Fin.castLE hcard ((Fintype.equivFin A) x)

/-- Decode an `answerBits`-bit symbol as an element of `A`; symbols with value at least
`Fintype.card A` decode to `none`. Left inverse to `paperBundleEncode`. -/
def paperBundleDecode
    {A : Type*} [Fintype A] {answerBits : ℕ} :
    Fin (2 ^ answerBits) → Option A :=
  fun z =>
    if hz : z.val < Fintype.card A then
      some ((Fintype.equivFin A).symm ⟨z.val, hz⟩)
    else none

theorem paperBundleEncode_injective
    {A : Type*} [Fintype A] {answerBits : ℕ}
    (hcard : Fintype.card A ≤ 2 ^ answerBits) :
    Function.Injective (paperBundleEncode hcard) := by
  intro x y hxy
  apply (Fintype.equivFin A).injective
  apply Fin.castLE_injective hcard
  exact hxy

theorem paperBundleDecode_encode
    {A : Type*} [Fintype A] {answerBits : ℕ}
    (hcard : Fintype.card A ≤ 2 ^ answerBits) (x : A) :
    paperBundleDecode (paperBundleEncode hcard x) = some x := by
  simp [paperBundleDecode, paperBundleEncode]

theorem paperBundleEncode_decode_of_some
    {A : Type*} [Fintype A] {answerBits : ℕ}
    (hcard : Fintype.card A ≤ 2 ^ answerBits)
    {z : Fin (2 ^ answerBits)} {x : A}
    (hdecode : paperBundleDecode z = some x) :
    paperBundleEncode hcard x = z := by
  unfold paperBundleDecode at hdecode
  split at hdecode
  · simp only [Option.some.injEq] at hdecode
    apply Fin.ext
    have hval := congrArg (fun y : A => (Fintype.equivFin A) y) hdecode
    simpa [paperBundleEncode] using congrArg Fin.val hval.symm
  · simp at hdecode

/-- The honest bundled binary proof: at the position of the point `x`, the encoding of the
Equation (5) bundle at `x`. -/
def paperBundledBinaryProof
    {F : Type*} [Fintype F] {l m answerBits : ℕ} [NeZero m]
    (h : ℕ) (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F l m) ≤ 2 ^ answerBits)
    (layerAssignment : Fin l → (Fin m → F) → F)
    (layerConstraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F) :
    Fin (paperBundledProofLength F m) → Fin (2 ^ answerBits) :=
  fun p =>
    paperBundleEncode hcard
      (paperBundledFieldOracle layerAssignment layerConstraint h hh
        ((Fintype.equivFin (Fin m → F)).symm p))

theorem paperBundledBinaryProof_at
    {F : Type*} [Fintype F] {l m answerBits : ℕ} [NeZero m]
    (h : ℕ) (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F l m) ≤ 2 ^ answerBits)
    (layerAssignment : Fin l → (Fin m → F) → F)
    (layerConstraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (x : Fin m → F) :
    paperBundledBinaryProof h hh hcard layerAssignment layerConstraint
        (Fintype.equivFin (Fin m → F) x) =
      paperBundleEncode hcard
        (paperBundledFieldOracle layerAssignment layerConstraint h hh x) := by
  simp [paperBundledBinaryProof]

/-- Read slot `s` at position `p` of a bundled binary proof: decode the symbol and read the slot,
or `none` if the symbol does not decode. -/
def paperBundledFieldReadback
    {F : Type*} [Fintype F] {l m answerBits : ℕ}
    (proof : Fin (paperBundledProofLength F m) → Fin (2 ^ answerBits))
    (p : Fin (paperBundledProofLength F m)) (s : proofOracleSlot l m) : Option F :=
  (paperBundleDecode (A := paperBundleAlphabet F l m) (proof p)).map
    (fun bundle => bundle s)

theorem paperBundledFieldReadback_at
    {F : Type*} [Fintype F] {l m answerBits : ℕ} [NeZero m]
    (h : ℕ) (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F l m) ≤ 2 ^ answerBits)
    (layerAssignment : Fin l → (Fin m → F) → F)
    (layerConstraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (x : Fin m → F) (s : proofOracleSlot l m) :
      paperBundledFieldReadback
        (paperBundledBinaryProof h hh hcard layerAssignment layerConstraint)
        (Fintype.equivFin (Fin m → F) x) s =
      some (paperBundledFieldOracle layerAssignment layerConstraint h hh x s) := by
  unfold paperBundledFieldReadback
  rw [paperBundledBinaryProof_at]
  rw [paperBundleDecode_encode hcard]
  rfl

/-- The point of `F^m` underlying a position of the flattened proof oracle. -/
def paperBundlePointOfFlat
    {F : Type*} [Fintype F] {l m : ℕ} :
    Fin (proofOracleLength F l m) → (Fin m → F) :=
  fun p =>
    ((Fintype.equivFin ((Fin m → F) × proofOracleSlot l m)).symm p).1

/-- The bundled-proof position of the point underlying a flattened-oracle position. -/
def paperBundlePositionOfFlat
    {F : Type*} [Fintype F] {l m : ℕ} :
    Fin (proofOracleLength F l m) → Fin (paperBundledProofLength F m) :=
  fun p => Fintype.equivFin (Fin m → F) (paperBundlePointOfFlat p)

theorem paperBundlePointOfFlat_proofOraclePosition
    {F : Type*} [Fintype F] {l m : ℕ}
    (x : Fin m → F) (s : proofOracleSlot l m) :
    paperBundlePointOfFlat (proofOraclePosition x s) = x := by
  simp [paperBundlePointOfFlat, proofOraclePosition]

theorem paperBundlePositionOfFlat_proofOraclePosition
    {F : Type*} [Fintype F] {l m : ℕ}
    (x : Fin m → F) (s : proofOracleSlot l m) :
    paperBundlePositionOfFlat (proofOraclePosition x s) =
      Fintype.equivFin (Fin m → F) x := by
  simp [paperBundlePositionOfFlat, paperBundlePointOfFlat,
    proofOraclePosition]

end

end
end PCP.BGHSV04
