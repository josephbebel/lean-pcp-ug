import PCP.BGHSV04.Bundle.Paper.Proof
import PCP.BGHSV04.Verifier.CarrierAssembly

/-!
# The deduplicated local carrier for the Equation-(5) bundle

In the flattened proof layout (`proofOraclePosition`) every layer or constraint component at a
point is a separate proof position, so the algebraic test has one query slot per component query.
In the bundled layout of Equation (5) of the paper, one proof symbol holds all components at a
point (up to the cyclic shift `paperBundleShiftExponent`), so component queries at the same point
observe the same position. This file defines the deduplicated carriers (ranges of the position
maps), bounds their sizes, and shows that reading the honest bundled proof at these positions
returns the field values seen by the flattened verifier. The sampled input coordinates
(`proximityInputSlot`) form a separate summand of the carrier.

Most of the file treats the one-dimensional case `m = 1`, where the cyclic shift is trivial. There
it defines the local acceptance predicate `paperBundledOneDimensionalAccepts` and proves that the
honest proof passes it (`paperBundledOneDimensionalAccepts_canonical`).
-/

namespace PCP.BGHSV04
section



noncomputable section

/-- The proof queries of one algebraic test before deduplication: the algebraic-test queries
`algebraicQuerySlot` together with one query for each parameter `t` of the sampled
low-degree line. -/
abbrev paperBundledOldProofSlot
    (F : Type*) (l n h : ℕ) :=
  algebraicQuerySlot F l n h ⊕ F

/-- The bundled proof position read by each proof query before deduplication: an algebraic
query reads the bundle at the point of its flattened position (`paperBundlePositionOfFlat`), and
the line query `t` reads the bundle at `canonicalLinePoint direction pivot r.lowLine t`. -/
def paperBundledProofLocalPosition
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ} {pivot : Y → Fin (n + 1)}
    (direction : Y → (Fin (n + 1) → F))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n h pivot) :
    paperBundledOldProofSlot F l n h →
      Fin (paperBundledProofLength F (n + 1))
  | Sum.inl q =>
      paperBundlePositionOfFlat
        (algebraicTestQueryPosition direction pivot nodes nextLayer gamma₀ gamma₁ r q)
  | Sum.inr t =>
      Fintype.equivFin (Fin (n + 1) → F)
        (canonicalLinePoint direction pivot r.lowLine t)

/-- The deduplicated proof carrier of one algebraic test: the set of bundled proof positions that
are queried, i.e. the range of `paperBundledProofLocalPosition`. -/
def paperBundledProofLocalSlot
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ} {pivot : Y → Fin (n + 1)}
    (direction : Y → (Fin (n + 1) → F))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n h pivot) : Type :=
  Set.range (paperBundledProofLocalPosition direction nodes nextLayer gamma₀ gamma₁ r)

noncomputable instance paperBundledProofLocalSlotFinite
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ} {pivot : Y → Fin (n + 1)}
    (direction : Y → (Fin (n + 1) → F))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n h pivot) :
    Finite (paperBundledProofLocalSlot direction nodes nextLayer gamma₀ gamma₁ r) :=
  Finite.of_injective (fun q => q.1) Subtype.val_injective

noncomputable instance paperBundledProofLocalSlotFintype
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ} {pivot : Y → Fin (n + 1)}
    (direction : Y → (Fin (n + 1) → F))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n h pivot) :
    Fintype (paperBundledProofLocalSlot direction nodes nextLayer gamma₀ gamma₁ r) :=
  Fintype.ofFinite _

/-- The deduplicated slot observed by a proof query `q`. -/
def paperBundledProofLocalSlotOfOld
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ} {pivot : Y → Fin (n + 1)}
    (direction : Y → (Fin (n + 1) → F))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n h pivot)
    (q : paperBundledOldProofSlot F l n h) :
    paperBundledProofLocalSlot direction nodes nextLayer gamma₀ gamma₁ r :=
  ⟨paperBundledProofLocalPosition direction nodes nextLayer gamma₀ gamma₁ r q, ⟨q, rfl⟩⟩

@[simp]
theorem paperBundledProofLocalSlotOfOld_coe
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ} {pivot : Y → Fin (n + 1)}
    (direction : Y → (Fin (n + 1) → F))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n h pivot)
    (q : paperBundledOldProofSlot F l n h) :
    (paperBundledProofLocalSlotOfOld direction nodes nextLayer gamma₀ gamma₁ r q).1 =
      paperBundledProofLocalPosition direction nodes nextLayer gamma₀ gamma₁ r q := by
  rfl

theorem paperBundledProofLocalSlot_card_le
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ} {pivot : Y → Fin (n + 1)}
    (direction : Y → (Fin (n + 1) → F))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n h pivot) :
    Nat.card (paperBundledProofLocalSlot direction nodes nextLayer gamma₀ gamma₁ r) ≤
      Nat.card (paperBundledOldProofSlot F l n h) := by
  exact Finite.card_range_le
    (paperBundledProofLocalPosition direction nodes nextLayer gamma₀ gamma₁ r)

/-- The bundled proof positions on a sampled canonical line: the range of
`t ↦ canonicalLinePoint direction pivot line t`, indexed through `Fintype.equivFin`. -/
def paperBundledCanonicalLineSlot
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {n : ℕ} {pivot : Y → Fin (n + 1)}
    (direction : Y → (Fin (n + 1) → F))
    (line : canonicalLineCarrier (F := F) pivot) : Type :=
  Set.range (fun t : F =>
    Fintype.equivFin (Fin (n + 1) → F)
      (canonicalLinePoint direction pivot line t))

noncomputable instance paperBundledCanonicalLineSlotFinite
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {n : ℕ} {pivot : Y → Fin (n + 1)}
    (direction : Y → (Fin (n + 1) → F))
    (line : canonicalLineCarrier (F := F) pivot) :
    Finite (paperBundledCanonicalLineSlot direction line) :=
  Finite.of_injective (fun q => q.1) Subtype.val_injective

noncomputable instance paperBundledCanonicalLineSlotFintype
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {n : ℕ} {pivot : Y → Fin (n + 1)}
    (direction : Y → (Fin (n + 1) → F))
    (line : canonicalLineCarrier (F := F) pivot) :
    Fintype (paperBundledCanonicalLineSlot direction line) :=
  Fintype.ofFinite _

/-- The position of the line point with parameter `t`, as an element of
`paperBundledCanonicalLineSlot`. -/
def paperBundledCanonicalLineSlotOfParameter
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {n : ℕ} {pivot : Y → Fin (n + 1)}
    (direction : Y → (Fin (n + 1) → F))
    (line : canonicalLineCarrier (F := F) pivot) (t : F) :
    paperBundledCanonicalLineSlot direction line :=
  ⟨Fintype.equivFin (Fin (n + 1) → F)
      (canonicalLinePoint direction pivot line t), ⟨t, rfl⟩⟩

@[simp]
theorem paperBundledCanonicalLineSlotOfParameter_coe
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {n : ℕ} {pivot : Y → Fin (n + 1)}
    (direction : Y → (Fin (n + 1) → F))
    (line : canonicalLineCarrier (F := F) pivot) (t : F) :
    (paperBundledCanonicalLineSlotOfParameter direction line t).1 =
      Fintype.equivFin (Fin (n + 1) → F)
        (canonicalLinePoint direction pivot line t) := by
  rfl

theorem paperBundledCanonicalLineSlot_card_le
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {n : ℕ} {pivot : Y → Fin (n + 1)}
    (direction : Y → (Fin (n + 1) → F))
    (line : canonicalLineCarrier (F := F) pivot) :
    Nat.card (paperBundledCanonicalLineSlot direction line) ≤ Nat.card F := by
  exact Finite.card_range_le (fun t : F =>
    Fintype.equivFin (Fin (n + 1) → F)
      (canonicalLinePoint direction pivot line t))

theorem paperBundledCanonicalLineSlot_readback
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n answerBits : ℕ} {pivot : Y → Fin (n + 1)}
    (h : ℕ) (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F l (n + 1)) ≤ 2 ^ answerBits)
    (layerAssignment : Fin l → (Fin (n + 1) → F) → F)
    (layerConstraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (line : canonicalLineCarrier (F := F) pivot) (t : F)
    (s : proofOracleSlot l (n + 1)) :
    paperBundledFieldReadback
        (paperBundledBinaryProof h hh hcard layerAssignment layerConstraint)
        (paperBundledCanonicalLineSlotOfParameter direction line t).1 s =
      some (paperBundledFieldOracle layerAssignment layerConstraint h hh
        (canonicalLinePoint direction pivot line t) s) := by
  simpa only [paperBundledCanonicalLineSlotOfParameter_coe] using
    (paperBundledFieldReadback_at h hh hcard layerAssignment layerConstraint
      (canonicalLinePoint direction pivot line t) s)

/-- The bundled proof positions on two parametrised lines `line₀`, `line₁` in `F^m`: the range of
the combined map `F ⊕ F → Fin (|F|^m)`. -/
def paperBundledTwoLineSlot
    {F : Type} [Fintype F] {m : ℕ}
    (line₀ line₁ : F → (Fin m → F)) : Type :=
  Set.range (fun q : F ⊕ F =>
    Fintype.equivFin (Fin m → F)
      (match q with
      | Sum.inl t => line₀ t
      | Sum.inr t => line₁ t))

noncomputable instance paperBundledTwoLineSlotFinite
    {F : Type} [Fintype F] {m : ℕ}
    (line₀ line₁ : F → (Fin m → F)) :
    Finite (paperBundledTwoLineSlot line₀ line₁) :=
  Finite.of_injective (fun q => q.1) Subtype.val_injective

noncomputable instance paperBundledTwoLineSlotFintype
    {F : Type} [Fintype F] {m : ℕ}
    (line₀ line₁ : F → (Fin m → F)) :
    Fintype (paperBundledTwoLineSlot line₀ line₁) :=
  Fintype.ofFinite _

/-- The position of `line₀ t`, as an element of `paperBundledTwoLineSlot`. -/
def paperBundledTwoLineSlotOfLeft
    {F : Type} [Fintype F] {m : ℕ}
    (line₀ line₁ : F → (Fin m → F)) (t : F) :
    paperBundledTwoLineSlot line₀ line₁ :=
  ⟨Fintype.equivFin (Fin m → F) (line₀ t), ⟨Sum.inl t, rfl⟩⟩

/-- The position of `line₁ t`, as an element of `paperBundledTwoLineSlot`. -/
def paperBundledTwoLineSlotOfRight
    {F : Type} [Fintype F] {m : ℕ}
    (line₀ line₁ : F → (Fin m → F)) (t : F) :
    paperBundledTwoLineSlot line₀ line₁ :=
  ⟨Fintype.equivFin (Fin m → F) (line₁ t), ⟨Sum.inr t, rfl⟩⟩

@[simp]
theorem paperBundledTwoLineSlotOfLeft_coe
    {F : Type} [Fintype F] {m : ℕ}
    (line₀ line₁ : F → (Fin m → F)) (t : F) :
    (paperBundledTwoLineSlotOfLeft line₀ line₁ t).1 =
      Fintype.equivFin (Fin m → F) (line₀ t) := by
  rfl

@[simp]
theorem paperBundledTwoLineSlotOfRight_coe
    {F : Type} [Fintype F] {m : ℕ}
    (line₀ line₁ : F → (Fin m → F)) (t : F) :
    (paperBundledTwoLineSlotOfRight line₀ line₁ t).1 =
      Fintype.equivFin (Fin m → F) (line₁ t) := by
  rfl

theorem paperBundledTwoLineSlot_card_le
    {F : Type} [Fintype F] {m : ℕ}
    (line₀ line₁ : F → (Fin m → F)) :
    Nat.card (paperBundledTwoLineSlot line₀ line₁) ≤
      Nat.card F + Nat.card F := by
  change Nat.card (Set.range (fun q : F ⊕ F =>
      Fintype.equivFin (Fin m → F)
        (match q with
        | Sum.inl t => line₀ t
        | Sum.inr t => line₁ t))) ≤
    Nat.card F + Nat.card F
  simpa only [Nat.card_sum] using
    (Finite.card_range_le (fun q : F ⊕ F =>
      Fintype.equivFin (Fin m → F)
        (match q with
        | Sum.inl t => line₀ t
        | Sum.inr t => line₁ t)))

theorem paperBundledTwoLineSlot_readback_left
    {F : Type} [Fintype F] {l m answerBits : ℕ} [NeZero m]
    (h : ℕ) (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F l m) ≤ 2 ^ answerBits)
    (layerAssignment : Fin l → (Fin m → F) → F)
    (layerConstraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (line₀ line₁ : F → (Fin m → F)) (t : F)
    (s : proofOracleSlot l m) :
    paperBundledFieldReadback
        (paperBundledBinaryProof h hh hcard layerAssignment layerConstraint)
        (paperBundledTwoLineSlotOfLeft line₀ line₁ t).1 s =
      some (paperBundledFieldOracle layerAssignment layerConstraint h hh (line₀ t) s) := by
  simpa only [paperBundledTwoLineSlotOfLeft_coe] using
    (paperBundledFieldReadback_at h hh hcard layerAssignment layerConstraint (line₀ t) s)

theorem paperBundledTwoLineSlot_readback_right
    {F : Type} [Fintype F] {l m answerBits : ℕ} [NeZero m]
    (h : ℕ) (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F l m) ≤ 2 ^ answerBits)
    (layerAssignment : Fin l → (Fin m → F) → F)
    (layerConstraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (line₀ line₁ : F → (Fin m → F)) (t : F)
    (s : proofOracleSlot l m) :
    paperBundledFieldReadback
        (paperBundledBinaryProof h hh hcard layerAssignment layerConstraint)
        (paperBundledTwoLineSlotOfRight line₀ line₁ t).1 s =
      some (paperBundledFieldOracle layerAssignment layerConstraint h hh (line₁ t) s) := by
  simpa only [paperBundledTwoLineSlotOfRight_coe] using
    (paperBundledFieldReadback_at h hh hcard layerAssignment layerConstraint (line₁ t) s)

/-- The point whose bundle stores component `s` of the line point `line₀ t` (for `Sum.inl t`) or
`line₁ t` (for `Sum.inr t`): the line point moved back by `paperBundleShiftExponent h s`
inverse cyclic shifts, since `paperBundledFieldOracle` reads component `s` at the shifted point. -/
def paperBundledShiftedTwoLinePoint
    {F : Type} {l m : ℕ} [NeZero m]
    (h : ℕ) (s : proofOracleSlot l m)
    (line₀ line₁ : F → (Fin m → F)) (q : F ⊕ F) : Fin m → F :=
  paperCyclicShiftInverseIterate (paperBundleShiftExponent h s)
    (match q with
    | Sum.inl t => line₀ t
    | Sum.inr t => line₁ t)

/-- The bundled proof positions holding component `s` along two lines: the range of
`paperBundledShiftedTwoLinePoint h s line₀ line₁`. -/
def paperBundledShiftedTwoLineSlot
    {F : Type} [Fintype F] {l m : ℕ} [NeZero m]
    (h : ℕ) (s : proofOracleSlot l m)
    (line₀ line₁ : F → (Fin m → F)) : Type :=
  Set.range (fun q : F ⊕ F =>
    Fintype.equivFin (Fin m → F)
      (paperBundledShiftedTwoLinePoint h s line₀ line₁ q))

noncomputable instance paperBundledShiftedTwoLineSlotFinite
    {F : Type} [Fintype F] {l m : ℕ} [NeZero m]
    (h : ℕ) (s : proofOracleSlot l m)
    (line₀ line₁ : F → (Fin m → F)) :
    Finite (paperBundledShiftedTwoLineSlot h s line₀ line₁) :=
  Finite.of_injective (fun q => q.1) Subtype.val_injective

noncomputable instance paperBundledShiftedTwoLineSlotFintype
    {F : Type} [Fintype F] {l m : ℕ} [NeZero m]
    (h : ℕ) (s : proofOracleSlot l m)
    (line₀ line₁ : F → (Fin m → F)) :
    Fintype (paperBundledShiftedTwoLineSlot h s line₀ line₁) :=
  Fintype.ofFinite _

/-- The position storing component `s` of `line₀ t`, as an element of
`paperBundledShiftedTwoLineSlot`. -/
def paperBundledShiftedTwoLineSlotOfLeft
    {F : Type} [Fintype F] {l m : ℕ} [NeZero m]
    (h : ℕ) (s : proofOracleSlot l m)
    (line₀ line₁ : F → (Fin m → F)) (t : F) :
    paperBundledShiftedTwoLineSlot h s line₀ line₁ :=
  ⟨Fintype.equivFin (Fin m → F)
      (paperCyclicShiftInverseIterate (paperBundleShiftExponent h s) (line₀ t)),
    ⟨Sum.inl t, rfl⟩⟩

/-- The position storing component `s` of `line₁ t`, as an element of
`paperBundledShiftedTwoLineSlot`. -/
def paperBundledShiftedTwoLineSlotOfRight
    {F : Type} [Fintype F] {l m : ℕ} [NeZero m]
    (h : ℕ) (s : proofOracleSlot l m)
    (line₀ line₁ : F → (Fin m → F)) (t : F) :
    paperBundledShiftedTwoLineSlot h s line₀ line₁ :=
  ⟨Fintype.equivFin (Fin m → F)
      (paperCyclicShiftInverseIterate (paperBundleShiftExponent h s) (line₁ t)),
    ⟨Sum.inr t, rfl⟩⟩

@[simp]
theorem paperBundledShiftedTwoLineSlotOfLeft_coe
    {F : Type} [Fintype F] {l m : ℕ} [NeZero m]
    (h : ℕ) (s : proofOracleSlot l m)
    (line₀ line₁ : F → (Fin m → F)) (t : F) :
    (paperBundledShiftedTwoLineSlotOfLeft h s line₀ line₁ t).1 =
      Fintype.equivFin (Fin m → F)
        (paperCyclicShiftInverseIterate (paperBundleShiftExponent h s) (line₀ t)) := by
  rfl

@[simp]
theorem paperBundledShiftedTwoLineSlotOfRight_coe
    {F : Type} [Fintype F] {l m : ℕ} [NeZero m]
    (h : ℕ) (s : proofOracleSlot l m)
    (line₀ line₁ : F → (Fin m → F)) (t : F) :
    (paperBundledShiftedTwoLineSlotOfRight h s line₀ line₁ t).1 =
      Fintype.equivFin (Fin m → F)
        (paperCyclicShiftInverseIterate (paperBundleShiftExponent h s) (line₁ t)) := by
  rfl

theorem paperBundledShiftedTwoLineSlot_card_le
    {F : Type} [Fintype F] {l m : ℕ} [NeZero m]
    (h : ℕ) (s : proofOracleSlot l m)
    (line₀ line₁ : F → (Fin m → F)) :
    Nat.card (paperBundledShiftedTwoLineSlot h s line₀ line₁) ≤
      Nat.card F + Nat.card F := by
  change Nat.card (Set.range (fun q : F ⊕ F =>
      Fintype.equivFin (Fin m → F)
        (paperBundledShiftedTwoLinePoint h s line₀ line₁ q))) ≤
    Nat.card F + Nat.card F
  simpa only [Nat.card_sum] using
    (Finite.card_range_le (fun q : F ⊕ F =>
      Fintype.equivFin (Fin m → F)
        (paperBundledShiftedTwoLinePoint h s line₀ line₁ q)))

theorem paperBundledShiftedTwoLineSlot_readback_left
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {l m answerBits : ℕ} [NeZero m]
    (h : ℕ) (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F l m) ≤ 2 ^ answerBits)
    (layerAssignment : Fin l → (Fin m → F) → F)
    (layerConstraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (line₀ line₁ : F → (Fin m → F)) (t : F)
    (s : proofOracleSlot l m) :
    paperBundledFieldReadback
        (paperBundledBinaryProof h hh hcard layerAssignment layerConstraint)
        (paperBundledShiftedTwoLineSlotOfLeft h s line₀ line₁ t).1 s =
      some (bundledFieldOracle layerAssignment layerConstraint (line₀ t) s) := by
  rw [paperBundledShiftedTwoLineSlotOfLeft_coe]
  rw [paperBundledFieldReadback_at]
  rw [paperBundledFieldOracle_eq_bundledFieldOracle_shifted]
  rw [paperCyclicShiftIterate_inverseIterate]

theorem paperBundledShiftedTwoLineSlot_readback_right
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {l m answerBits : ℕ} [NeZero m]
    (h : ℕ) (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F l m) ≤ 2 ^ answerBits)
    (layerAssignment : Fin l → (Fin m → F) → F)
    (layerConstraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (line₀ line₁ : F → (Fin m → F)) (t : F)
    (s : proofOracleSlot l m) :
    paperBundledFieldReadback
        (paperBundledBinaryProof h hh hcard layerAssignment layerConstraint)
        (paperBundledShiftedTwoLineSlotOfRight h s line₀ line₁ t).1 s =
      some (bundledFieldOracle layerAssignment layerConstraint (line₁ t) s) := by
  rw [paperBundledShiftedTwoLineSlotOfRight_coe]
  rw [paperBundledFieldReadback_at]
  rw [paperBundledFieldOracle_eq_bundledFieldOracle_shifted]
  rw [paperCyclicShiftIterate_inverseIterate]

/-- For a flattened proof position `p` and a component `s`, the point whose bundle stores
component `s` of the point of `p`. -/
def paperBundledShiftedPointOfFlat
    {F : Type} [Fintype F] {l m : ℕ} [NeZero m]
    (h : ℕ) (p : Fin (proofOracleLength F l m)) (s : proofOracleSlot l m) :
    Fin m → F :=
  paperCyclicShiftInverseIterate (paperBundleShiftExponent h s)
    (paperBundlePointOfFlat p)

/-- The bundled proof position of `paperBundledShiftedPointOfFlat h p s`. -/
def paperBundledShiftedPositionOfFlat
    {F : Type} [Fintype F] {l m : ℕ} [NeZero m]
    (h : ℕ) (p : Fin (proofOracleLength F l m)) (s : proofOracleSlot l m) :
    Fin (paperBundledProofLength F m) :=
  Fintype.equivFin (Fin m → F) (paperBundledShiftedPointOfFlat h p s)

theorem paperBundledShiftedPositionOfFlat_proofOraclePosition
    {F : Type} [Fintype F] {l m : ℕ} [NeZero m]
    (h : ℕ) (x : Fin m → F) (s : proofOracleSlot l m) :
    paperBundledShiftedPositionOfFlat h (proofOraclePosition x s) s =
      Fintype.equivFin (Fin m → F)
        (paperCyclicShiftInverseIterate (paperBundleShiftExponent h s) x) := by
  unfold paperBundledShiftedPositionOfFlat paperBundledShiftedPointOfFlat
  rw [paperBundlePointOfFlat_proofOraclePosition]

/-- Reading the honest bundled proof at the shifted position of the flattened position `(x, s)`
returns component `s` of the unbundled field oracle at `x`. -/
theorem paperBundledShiftedFieldReadback_proofOraclePosition
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {l m answerBits : ℕ} [NeZero m]
    (h : ℕ) (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F l m) ≤ 2 ^ answerBits)
    (layerAssignment : Fin l → (Fin m → F) → F)
    (layerConstraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (x : Fin m → F) (s : proofOracleSlot l m) :
    paperBundledFieldReadback
        (paperBundledBinaryProof h hh hcard layerAssignment layerConstraint)
        (paperBundledShiftedPositionOfFlat h (proofOraclePosition x s) s) s =
      some (bundledFieldOracle layerAssignment layerConstraint x s) := by
  rw [paperBundledShiftedPositionOfFlat_proofOraclePosition]
  rw [paperBundledFieldReadback_at]
  rw [paperBundledFieldOracle_eq_bundledFieldOracle_shifted]
  rw [paperCyclicShiftIterate_inverseIterate]

/-- The point read by a low-degree-test query: the point of the sampled canonical line at the
query's parameter `t`. -/
def paperBundledLowDegreePoint
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n : ℕ} {pivot : Y → Fin (n + 1)}
    (direction : Y → (Fin (n + 1) → F))
    (line : canonicalLineCarrier (F := F) pivot)
    (q : lowDegreeQuerySlot F l (n + 1)) : Fin (n + 1) → F :=
  match q with
  | Sum.inl ⟨_i, t⟩ => canonicalLinePoint direction pivot line t
  | Sum.inr ⟨_i, _j, _b, t⟩ => canonicalLinePoint direction pivot line t

/-- The bundle component read by a low-degree-test query: the assignment slot of layer `i`, or the
constraint slot `(i, j, b)`. -/
def paperBundledLowDegreeSlot
    {F : Type} {l n : ℕ} [Field F]
    (q : lowDegreeQuerySlot F l (n + 1)) : proofOracleSlot l (n + 1) :=
  match q with
  | Sum.inl ⟨i, _t⟩ => assignmentSlot i
  | Sum.inr ⟨i, j, b, _t⟩ => constraintSlot i j b

/-- The field value of a low-degree-test query in the honest bundled proof: component
`paperBundledLowDegreeSlot q` of `paperBundledFieldOracle` at `paperBundledLowDegreePoint`. -/
def paperBundledLowDegreeFieldView
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n : ℕ} {pivot : Y → Fin (n + 1)}
    (layerAssignment : Fin l → (Fin (n + 1) → F) → F)
    (layerConstraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (h : ℕ) (hh : 0 < h)
    (direction : Y → (Fin (n + 1) → F))
    (line : canonicalLineCarrier (F := F) pivot)
    (q : lowDegreeQuerySlot F l (n + 1)) : F :=
  paperBundledFieldOracle layerAssignment layerConstraint h hh
    (paperBundledLowDegreePoint direction line q) (paperBundledLowDegreeSlot q)

theorem paperBundledLowDegreeFieldReadback
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n answerBits : ℕ}
    (h : ℕ) (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F l (n + 1)) ≤ 2 ^ answerBits)
    (layerAssignment : Fin l → (Fin (n + 1) → F) → F)
    (layerConstraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (q : lowDegreeQuerySlot F l (n + 1)) :
    paperBundledFieldReadback
        (paperBundledBinaryProof h hh hcard layerAssignment layerConstraint)
        (Fintype.equivFin (Fin (n + 1) → F)
          (paperBundledLowDegreePoint direction line q))
        (paperBundledLowDegreeSlot q) =
      some (paperBundledLowDegreeFieldView layerAssignment layerConstraint h hh
        direction line q) := by
  exact paperBundledFieldReadback_at h hh hcard layerAssignment layerConstraint
    (paperBundledLowDegreePoint direction line q) (paperBundledLowDegreeSlot q)

/-- The point of `F^(n+1)` read by each algebraic-test query: line points for the low-degree test;
the five points `x, x, x, γ₀ x, γ₁ x` at the sampled fibre point `x` for the edge test;
axis-line points (at a parameter or at an interpolation node) for the zero-propagation test; and
the fibre point for the identity test. -/
def paperBundledAlgebraicPoint
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ} {pivot : Y → Fin (n + 1)}
    (direction : Y → (Fin (n + 1) → F))
    (nodes : Fin h → F)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n h pivot)
    (q : algebraicQuerySlot F l n h) : Fin (n + 1) → F :=
  match q with
  | Sum.inl q => paperBundledLowDegreePoint direction r.lowLine q
  | Sum.inr (Sum.inl q) =>
      let x := lastCoordinateFiberPoint r.edgeFiber q.2.2
      ![x, x, x, gamma₀ q.1 x, gamma₁ q.1 x] q.2.1
  | Sum.inr (Sum.inr (Sum.inl q)) =>
      match q with
      | Sum.inl ⟨_side, t⟩ =>
          axisLinePoint r.zeroLine.1 r.zeroLine.2.2.2 t
      | Sum.inr k =>
          axisLinePoint r.zeroLine.1 r.zeroLine.2.2.2 (nodes k)
  | Sum.inr (Sum.inr (Sum.inr q)) =>
      lastCoordinateFiberPoint r.identityFiber q.2.2

/-- The bundle component read by each algebraic-test query, matching
`paperBundledAlgebraicPoint`: for the edge test the constraint components `(i, 0, 0)` and
`(i, 0, 1)` and the assignments of layers `i` and `nextLayer i` (twice); for the zero-propagation
test constraint components at the sampled axis; for the identity test the last constraint
component. -/
def paperBundledAlgebraicSlot
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ} {pivot : Y → Fin (n + 1)}
    (nextLayer : Fin l → Fin l)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (q : algebraicQuerySlot F l n h) : proofOracleSlot l (n + 1) :=
  match q with
  | Sum.inl q => paperBundledLowDegreeSlot q
  | Sum.inr (Sum.inl q) =>
      ![ constraintSlot q.1 (0 : Fin (n + 2)) 0,
         constraintSlot q.1 (0 : Fin (n + 2)) 1,
         assignmentSlot q.1,
         assignmentSlot (nextLayer q.1),
         assignmentSlot (nextLayer q.1) ] q.2.1
  | Sum.inr (Sum.inr (Sum.inl q)) =>
      match q with
      | Sum.inl ⟨side, _t⟩ =>
          constraintSlot r.zeroLine.2.1
            (if side = 0 then r.zeroLine.1.succ else r.zeroLine.1.castSucc)
            r.zeroLine.2.2.1
      | Sum.inr _k =>
          constraintSlot r.zeroLine.2.1 r.zeroLine.1.castSucc r.zeroLine.2.2.1
  | Sum.inr (Sum.inr (Sum.inr q)) =>
      constraintSlot q.1 (Fin.last (n + 1)) q.2.1

/-- Each flattened algebraic-test position is `proofOraclePosition` of the point
`paperBundledAlgebraicPoint` and the component `paperBundledAlgebraicSlot`. -/
theorem paperBundledAlgebraicQueryPosition_eq
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ} {pivot : Y → Fin (n + 1)}
    (direction : Y → (Fin (n + 1) → F))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n h pivot)
    (q : algebraicQuerySlot F l n h) :
    algebraicTestQueryPosition direction pivot nodes nextLayer gamma₀ gamma₁ r q =
      proofOraclePosition
        (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r q)
        (paperBundledAlgebraicSlot nextLayer r q) := by
  cases q with
  | inl q =>
      cases q with
      | inl q => rfl
      | inr q => rfl
  | inr q =>
      cases q with
      | inl q =>
          rcases q with ⟨i, k, t⟩
          fin_cases k <;> rfl
      | inr q =>
          cases q with
          | inl q =>
              cases q with
              | inl q =>
                  rcases q with ⟨side, t⟩
                  fin_cases side <;>
                    simp [algebraicTestQueryPosition, paperBundledAlgebraicPoint,
                      paperBundledAlgebraicSlot, zeroPropagationQueryPositionOfRandom,
                      zeroPropagationQueryPosition]
              | inr k => rfl
          | inr q => rfl

/-- Reading the honest bundled proof at the shifted position of each algebraic query returns the
field value `algebraicTestFieldView` seen by the flattened verifier. -/
theorem paperBundledAlgebraicFieldReadback
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n answerBits : ℕ} {pivot : Y → Fin (n + 1)}
    (h : ℕ) (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F l (n + 1)) ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n h pivot)
    (q : algebraicQuerySlot F l n h) :
    paperBundledFieldReadback
        (paperBundledBinaryProof h hh hcard assignment constraint)
        (paperBundledShiftedPositionOfFlat h
          (algebraicTestQueryPosition direction pivot nodes nextLayer gamma₀ gamma₁ r q)
          (paperBundledAlgebraicSlot nextLayer r q))
        (paperBundledAlgebraicSlot nextLayer r q) =
      some (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ r q) := by
  rw [paperBundledAlgebraicQueryPosition_eq]
  rw [paperBundledShiftedFieldReadback_proofOraclePosition]
  cases q with
  | inl q =>
      cases q <;> rfl
  | inr q =>
      cases q with
      | inl q =>
          rcases q with ⟨i, k, t⟩
          fin_cases k <;> rfl
      | inr q =>
          cases q with
          | inl q =>
              cases q with
              | inl q =>
                  rcases q with ⟨side, t⟩
                  fin_cases side <;>
                    simp [algebraicTestFieldView, paperBundledAlgebraicPoint,
                      paperBundledAlgebraicSlot, zeroPropagationFieldViewOfRandom,
                      zeroPropagationFieldView]
              | inr k => rfl
          | inr q => rfl

theorem paperCyclicShiftIterate_one_eq
    {F : Type*} (k : ℕ) (x : Fin 1 → F) :
    paperCyclicShiftIterate k x = x := by
  have hshift : paperCyclicShift (m := 1) x = x := by
    funext i
    fin_cases i
    rfl
  induction k with
  | zero => rfl
  | succ k ih =>
      change paperCyclicShiftIterate k (paperCyclicShift x) = x
      rw [hshift, ih]

/-- The point `![t]` of `F^1`. -/
def paperBundledOneDimensionalPoint {F : Type*} (t : F) : Fin 1 → F :=
  ![t]

theorem paperBundledOneDimensionalPoint_eq
    {F : Type*} (x : Fin 1 → F) :
    paperBundledOneDimensionalPoint (x 0) = x := by
  funext i
  fin_cases i
  rfl

/-- In dimension one, the bundled proof positions as the range of `t ↦ ![t]`; this is every
position of the bundled proof, one per field element. -/
def paperBundledOneDimensionalSlot
    {F : Type*} [Fintype F] : Type :=
  Set.range (fun t : F =>
    Fintype.equivFin (Fin 1 → F) (paperBundledOneDimensionalPoint t))

noncomputable instance paperBundledOneDimensionalSlotFinite
    {F : Type*} [Fintype F] :
    Finite (paperBundledOneDimensionalSlot (F := F)) :=
  Finite.of_injective (fun q => q.1) Subtype.val_injective

noncomputable instance paperBundledOneDimensionalSlotFintype
    {F : Type*} [Fintype F] :
    Fintype (paperBundledOneDimensionalSlot (F := F)) :=
  Fintype.ofFinite _

/-- The position of the point `![t]`, as an element of `paperBundledOneDimensionalSlot`. -/
def paperBundledOneDimensionalSlotOfParameter
    {F : Type*} [Fintype F] (t : F) :
    paperBundledOneDimensionalSlot (F := F) :=
  ⟨Fintype.equivFin (Fin 1 → F) (paperBundledOneDimensionalPoint t), ⟨t, rfl⟩⟩

@[simp]
theorem paperBundledOneDimensionalSlotOfParameter_coe
    {F : Type*} [Fintype F] (t : F) :
    (paperBundledOneDimensionalSlotOfParameter t).1 =
      Fintype.equivFin (Fin 1 → F) (paperBundledOneDimensionalPoint t) := by
  rfl

theorem paperBundledOneDimensionalSlot_card_le
    {F : Type*} [Fintype F] :
    Nat.card (paperBundledOneDimensionalSlot (F := F)) ≤ Nat.card F := by
  change Nat.card (Set.range (fun t : F =>
      Fintype.equivFin (Fin 1 → F) (paperBundledOneDimensionalPoint t))) ≤ Nat.card F
  exact Finite.card_range_le _

/-- The position of a point `x : Fin 1 → F`, as an element of `paperBundledOneDimensionalSlot`. -/
def paperBundledOneDimensionalSlotOfPoint
    {F : Type*} [Fintype F] (x : Fin 1 → F) :
    paperBundledOneDimensionalSlot (F := F) :=
  ⟨Fintype.equivFin (Fin 1 → F) x,
    ⟨x 0, congrArg (Fintype.equivFin (Fin 1 → F))
      (paperBundledOneDimensionalPoint_eq x)⟩⟩

@[simp]
theorem paperBundledOneDimensionalSlotOfPoint_coe
    {F : Type*} [Fintype F] (x : Fin 1 → F) :
    (paperBundledOneDimensionalSlotOfPoint x).1 =
      Fintype.equivFin (Fin 1 → F) x := by
  rfl

theorem paperBundledOneDimensionalSlot_readback
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l answerBits : ℕ}
    (h : ℕ) (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (layerAssignment : Fin l → (Fin 1 → F) → F)
    (layerConstraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (t : F) (s : proofOracleSlot l 1) :
    paperBundledFieldReadback
        (paperBundledBinaryProof h hh hcard layerAssignment layerConstraint)
        (paperBundledOneDimensionalSlotOfParameter t).1 s =
      some (paperBundledFieldOracle layerAssignment layerConstraint h hh
        (paperBundledOneDimensionalPoint t) s) := by
  simpa only [paperBundledOneDimensionalSlotOfParameter_coe] using
    (paperBundledFieldReadback_at h hh hcard layerAssignment layerConstraint
      (paperBundledOneDimensionalPoint t) s)

/-- In dimension one the cyclic shift is trivial, so reading the honest bundled proof at the
unshifted algebraic point returns `algebraicTestFieldView`. -/
theorem paperBundledAlgebraicFieldReadback_oneDimensional
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l answerBits h : ℕ} {pivot : Y → Fin 1}
    (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (q : algebraicQuerySlot F l 0 h) :
    paperBundledFieldReadback
        (paperBundledBinaryProof h hh hcard assignment constraint)
        (Fintype.equivFin (Fin 1 → F)
          (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r q))
        (paperBundledAlgebraicSlot nextLayer r q) =
      some (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ r q) := by
  rw [paperBundledFieldReadback_at]
  rw [paperBundledFieldOracle_eq_bundledFieldOracle_shifted]
  rw [paperCyclicShiftIterate_one_eq]
  cases q with
  | inl q =>
      cases q <;> rfl
  | inr q =>
      cases q with
      | inl q =>
          rcases q with ⟨i, k, t⟩
          fin_cases k <;> rfl
      | inr q =>
          cases q with
          | inl q =>
              cases q with
              | inl q =>
                  rcases q with ⟨side, t⟩
                  fin_cases side <;>
                    simp [algebraicTestFieldView, paperBundledAlgebraicPoint,
                      paperBundledAlgebraicSlot, zeroPropagationFieldViewOfRandom,
                      zeroPropagationFieldView]
              | inr k => rfl
          | inr q => rfl

/-- The field value that a view of the one-dimensional bundled proof gives an algebraic query: the
query's component of the decoded symbol at the query's point, or `none` if that symbol does not
decode. -/
def paperBundledOneDimensionalAlgebraicFieldView
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l h answerBits : ℕ} {pivot : Y → Fin 1}
    (direction : Y → (Fin 1 → F))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (view : paperBundledOneDimensionalSlot (F := F) → Fin (2 ^ answerBits))
    (q : algebraicQuerySlot F l 0 h) : Option F :=
  (paperBundleDecode (A := paperBundleAlphabet F l 1)
      (view (paperBundledOneDimensionalSlotOfPoint
        (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r q)))).map
    (fun bundle => bundle (paperBundledAlgebraicSlot nextLayer r q))

/-- The algebraic test accepts a view of the one-dimensional bundled proof: every queried symbol
decodes, and the decoded field values pass `algebraicTestFieldAccepts`. -/
def paperBundledOneDimensionalAlgebraicAccepts
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l h answerBits : ℕ} {pivot : Y → Fin 1}
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (direction : Y → (Fin 1 → F))
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (view : paperBundledOneDimensionalSlot (F := F) → Fin (2 ^ answerBits)) : Prop :=
  ∃ fieldView : algebraicQuerySlot F l 0 h → F,
    (∀ q, paperBundledOneDimensionalAlgebraicFieldView direction nodes nextLayer
      gamma₀ gamma₁ r view q = some (fieldView q)) ∧
      algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ r fieldView

theorem paperBundledOneDimensionalAlgebraicFieldView_binaryProof
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l answerBits h : ℕ} {pivot : Y → Fin 1}
    (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (q : algebraicQuerySlot F l 0 h) :
    paperBundledOneDimensionalAlgebraicFieldView direction nodes nextLayer
        gamma₀ gamma₁ r
        (fun p => paperBundledBinaryProof h hh hcard assignment constraint p.1) q =
      some (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ r q) := by
  unfold paperBundledOneDimensionalAlgebraicFieldView
  simp only [paperBundledOneDimensionalSlotOfPoint_coe]
  exact paperBundledAlgebraicFieldReadback_oneDimensional hh hcard assignment constraint
    direction nodes nextLayer gamma₀ gamma₁ r q

/-- Completeness of the algebraic part in dimension one: if the honest field oracle passes the
algebraic test, the encoded bundled proof is accepted. -/
theorem paperBundledOneDimensionalAlgebraicAccepts_canonical
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l answerBits h : ℕ} {pivot : Y → Fin 1}
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (direction : Y → (Fin 1 → F))
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hfield : algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
      edgeRule₀ edgeRule₁ r
      (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ r)) :
    paperBundledOneDimensionalAlgebraicAccepts assignmentDegree constraintDegree nodes
      edgeRule₀ edgeRule₁ direction nextLayer gamma₀ gamma₁ r
      (fun p => paperBundledBinaryProof h hh hcard assignment constraint p.1) := by
  refine ⟨algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
    gamma₀ gamma₁ r, ?_, hfield⟩
  intro q
  exact paperBundledOneDimensionalAlgebraicFieldView_binaryProof hh hcard assignment constraint
    direction nodes nextLayer gamma₀ gamma₁ r q

theorem paperBundledProofLength_one_eq_card
    {F : Type} [Fintype F] :
    paperBundledProofLength F 1 = Fintype.card F := by
  simp [paperBundledProofLength]

/-- The local carrier of the one-dimensional bundled verifier: all bundled proof positions, plus
the input coordinates whose assignment points lie on the sampled line. -/
def paperBundledOneDimensionalLocalSlot
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F)) : Type :=
  paperBundledOneDimensionalSlot (F := F) ⊕
    proximityInputSlot direction pivot line assignmentPoint

noncomputable instance paperBundledOneDimensionalProximityInputSlotFintype
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F)) :
    Fintype (proximityInputSlot direction pivot line assignmentPoint) := by
  classical
  letI : Finite (proximityInputSlot direction pivot line assignmentPoint) :=
    Finite.of_injective (fun i => i.1) Subtype.val_injective
  exact Fintype.ofFinite _

noncomputable instance paperBundledOneDimensionalLocalSlotFintype
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F)) :
    Fintype (paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint) := by
  classical
  change Fintype (paperBundledOneDimensionalSlot (F := F) ⊕
    proximityInputSlot direction pivot line assignmentPoint)
  infer_instance

theorem paperBundledOneDimensionalLocalSlot_card_le
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint) :
    Nat.card (paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint) ≤
      Nat.card F + Nat.card F := by
  have hinput :
      Nat.card (proximityInputSlot direction pivot line assignmentPoint) ≤ Nat.card F :=
    proximityInputSlot_card_le hinj
  let : Finite (proximityInputSlot direction pivot line assignmentPoint) :=
    Finite.of_injective (fun i => i.1) Subtype.val_injective
  change Nat.card (paperBundledOneDimensionalSlot (F := F) ⊕
    proximityInputSlot direction pivot line assignmentPoint) ≤ Nat.card F + Nat.card F
  rw [Nat.card_sum]
  have hproof : Nat.card (paperBundledOneDimensionalSlot (F := F)) ≤ Nat.card F :=
    paperBundledOneDimensionalSlot_card_le
  omega

theorem paperBundledOneDimensionalLocalSlot_fintype_card_le
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint) :
    Fintype.card (paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint) ≤
      2 * Fintype.card F := by
  simpa only [Nat.card_eq_fintype_card, two_mul] using
    (paperBundledOneDimensionalLocalSlot_card_le direction pivot line assignmentPoint hinj)

theorem paperBundledOneDimensionalLocalSlot_fintype_card_pos
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F)) :
    0 < Fintype.card (paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint) := by
  let : Nonempty (paperBundledOneDimensionalSlot (F := F)) :=
    ⟨paperBundledOneDimensionalSlotOfParameter (0 : F)⟩
  have hproof : 0 < Fintype.card (paperBundledOneDimensionalSlot (F := F)) :=
    Fintype.card_pos_iff.mpr (by infer_instance)
  change 0 < Fintype.card (paperBundledOneDimensionalSlot (F := F) ⊕
    proximityInputSlot direction pivot line assignmentPoint)
  rw [Fintype.card_sum]
  omega

/-- An enumeration of `paperBundledOneDimensionalLocalSlot`. -/
noncomputable def paperBundledOneDimensionalLocalSlot_equivFin
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F)) :
    paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint ≃
      Fin (Fintype.card (paperBundledOneDimensionalLocalSlot direction pivot line
        assignmentPoint)) :=
  Fintype.equivFin _

theorem paperBundledOneDimensionalLocalSlot_repeat_spec
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint) :
    Fintype.card (paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint) *
        factorialQueryRepeat (2 * Fintype.card F)
          (Fintype.card (paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint)) =
      factorialQueryCount (2 * Fintype.card F) := by
  apply factorialQueryRepeat_spec
  · exact paperBundledOneDimensionalLocalSlot_fintype_card_pos direction pivot line assignmentPoint
  · exact paperBundledOneDimensionalLocalSlot_fintype_card_le direction pivot line assignmentPoint hinj

/-- The view of the fixed-arity query interface obtained by repeating a local view: the local
carrier has `t` copies inside the `(2|F|)!` queries, and query `q` reads local slot number
`q / t`. -/
def paperBundledOneDimensionalRepeatedView
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K : ℕ} {pivot : Y → Fin 1} {α : Type*}
    (direction : Y → (Fin 1 → F))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    {t : ℕ}
    (hRepeat : Fintype.card (paperBundledOneDimensionalLocalSlot direction pivot line
      assignmentPoint) * t = factorialQueryCount (2 * Fintype.card F))
    (localView : paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint → α)
    (q : Fin (factorialQueryCount (2 * Fintype.card F))) : α :=
  localView ((paperBundledOneDimensionalLocalSlot_equivFin direction pivot line assignmentPoint).symm
    ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1))

/-- The queries of one run of the one-dimensional verifier before deduplication: algebraic-test
queries and proximity queries (line points and sampled input coordinates). -/
def paperBundledOneDimensionalLocalQuerySlot
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h : ℕ} {pivot : Y → Fin 1}
    (direction : Y → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (assignmentPoint : Fin K → (Fin 1 → F)) : Type :=
  algebraicQuerySlot F l 0 h ⊕
    proximityQuerySlot direction pivot r.lowLine assignmentPoint

/-- The position in the combined oracle (the `K` input symbols followed by the bundled proof) read
by each query of `paperBundledOneDimensionalLocalQuerySlot`. -/
def paperBundledOneDimensionalQueryPosition
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h : ℕ} {pivot : Y → Fin 1}
    (direction : Y → (Fin 1 → F))
    (nodes : Fin h → F)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (q : paperBundledOneDimensionalLocalQuerySlot direction r assignmentPoint) :
    Fin (K + paperBundledProofLength F 1) :=
  match q with
  | Sum.inl q =>
      Fin.natAdd K
        (paperBundledOneDimensionalSlotOfPoint
          (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r q)).1
  | Sum.inr q =>
      match q with
      | Sum.inl t =>
          Fin.natAdd K
            (paperBundledOneDimensionalSlotOfPoint
              (canonicalLinePoint direction pivot r.lowLine t)).1
      | Sum.inr i => Fin.castAdd (paperBundledProofLength F 1) i.1

@[simp]
theorem paperBundledOneDimensionalQueryPosition_algebraic
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h : ℕ} {pivot : Y → Fin 1}
    (direction : Y → (Fin 1 → F))
    (nodes : Fin h → F)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (q : algebraicQuerySlot F l 0 h) :
    paperBundledOneDimensionalQueryPosition direction nodes gamma₀ gamma₁ r
        assignmentPoint (Sum.inl q) =
      Fin.natAdd K
        (paperBundledOneDimensionalSlotOfPoint
          (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r q)).1 := by
  rfl

@[simp]
theorem paperBundledOneDimensionalQueryPosition_line
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h : ℕ} {pivot : Y → Fin 1}
    (direction : Y → (Fin 1 → F))
    (nodes : Fin h → F)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (assignmentPoint : Fin K → (Fin 1 → F)) (t : F) :
    paperBundledOneDimensionalQueryPosition direction nodes gamma₀ gamma₁ r
        assignmentPoint (Sum.inr (Sum.inl t)) =
      Fin.natAdd K
        (paperBundledOneDimensionalSlotOfPoint
          (canonicalLinePoint direction pivot r.lowLine t)).1 := by
  rfl

@[simp]
theorem paperBundledOneDimensionalQueryPosition_input
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h : ℕ} {pivot : Y → Fin 1}
    (direction : Y → (Fin 1 → F))
    (nodes : Fin h → F)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (i : proximityInputSlot direction pivot r.lowLine assignmentPoint) :
    paperBundledOneDimensionalQueryPosition direction nodes gamma₀ gamma₁ r
        assignmentPoint (Sum.inr (Sum.inr i)) =
      Fin.castAdd (paperBundledProofLength F 1) i.1 := by
  rfl

/-- The slot of the local carrier observed by each query of
`paperBundledOneDimensionalLocalQuerySlot`. -/
def paperBundledOneDimensionalLocalSlotOfQuery
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h : ℕ} {pivot : Y → Fin 1}
    (direction : Y → (Fin 1 → F))
    (nodes : Fin h → F)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (q : paperBundledOneDimensionalLocalQuerySlot direction r assignmentPoint) :
    paperBundledOneDimensionalLocalSlot direction pivot r.lowLine assignmentPoint :=
  match q with
  | Sum.inl q =>
      Sum.inl (paperBundledOneDimensionalSlotOfPoint
        (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r q))
  | Sum.inr q =>
      match q with
      | Sum.inl t =>
          Sum.inl (paperBundledOneDimensionalSlotOfPoint
            (canonicalLinePoint direction pivot r.lowLine t))
      | Sum.inr i => Sum.inr i

/-- The honest local view: a proof slot carries the encoded bundle `paperBundledFieldOracle` at
its point, an input slot carries the input symbol. -/
def paperBundledOneDimensionalCanonicalView
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l answerBits : ℕ}
    (h : ℕ) (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (input : Fin K → Fin (2 ^ answerBits))
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (q : paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint) :
    Fin (2 ^ answerBits) :=
  match q with
  | Sum.inl p =>
      paperBundleEncode hcard
        (paperBundledFieldOracle assignment constraint h hh
          ((Fintype.equivFin (Fin 1 → F)).symm p.1))
  | Sum.inr i => input i.1

@[simp]
theorem paperBundledOneDimensionalCanonicalView_proof
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l answerBits : ℕ}
    (h : ℕ) (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (input : Fin K → Fin (2 ^ answerBits))
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (p : paperBundledOneDimensionalSlot (F := F)) :
    paperBundledOneDimensionalCanonicalView h hh hcard assignment constraint input
        direction pivot line assignmentPoint (Sum.inl p) =
      paperBundledBinaryProof h hh hcard assignment constraint p.1 := by
  rfl

@[simp]
theorem paperBundledOneDimensionalCanonicalView_input
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l answerBits : ℕ}
    (h : ℕ) (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (input : Fin K → Fin (2 ^ answerBits))
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (i : proximityInputSlot direction pivot line assignmentPoint) :
    paperBundledOneDimensionalCanonicalView h hh hcard assignment constraint input
        direction pivot line assignmentPoint (Sum.inr i) = input i.1 := by
  rfl

/-- The field value a view gives the line query at `t`: the first layer's assignment component of
the decoded symbol at the line point, or `none` if it does not decode. -/
def paperBundledOneDimensionalLineFieldView
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l answerBits : ℕ} {pivot : Y → Fin 1}
    (hl : 0 < l)
    (direction : Y → (Fin 1 → F))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (view : paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint →
      Fin (2 ^ answerBits))
    (t : F) : Option F :=
  (paperBundleDecode (A := paperBundleAlphabet F l 1)
      (view (Sum.inl (paperBundledOneDimensionalSlotOfPoint
        (canonicalLinePoint direction pivot line t))))).map
    (fun bundle => bundle (assignmentSlot ⟨0, hl⟩))

/-- The proximity test accepts a local view: there is a polynomial `p` of degree at most
`degreeBound` such that the line values are `p(t)`, and every sampled input coordinate whose
point is the line point at `t` carries the bit given by basis coordinate `2` of `p(t)`, encoded
by `binarySymbolEncode`. -/
def paperBundledOneDimensionalProximityAccepts
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {K l answerBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (degreeBound : ℕ)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (hl : 0 < l)
    (view : paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint →
      Fin (2 ^ answerBits)) : Prop :=
  ∃ p : Polynomial F,
    p.natDegree ≤ degreeBound ∧
      (∀ t : F,
        paperBundledOneDimensionalLineFieldView hl direction line assignmentPoint view t =
          some (p.eval t)) ∧
      (∀ (i : proximityInputSlot direction pivot line assignmentPoint) (t : F),
        assignmentPoint i.1 = canonicalLinePoint direction pivot line t →
          ∃ b : Fin 2,
            structuredBasisCoordinateValue basis ⟨2, by omega⟩ (p.eval t) =
                binaryFieldValue b ∧
              view (Sum.inr i) = binarySymbolEncode hbits b)

/-- The one-dimensional bundled local verifier accepts a view: the algebraic test and the proximity
test both accept. -/
def paperBundledOneDimensionalAccepts
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {K l h answerBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hl : 0 < l)
    (view : paperBundledOneDimensionalLocalSlot direction pivot r.lowLine assignmentPoint →
      Fin (2 ^ answerBits)) : Prop :=
  paperBundledOneDimensionalAlgebraicAccepts assignmentDegree constraintDegree nodes
      edgeRule₀ edgeRule₁ direction nextLayer gamma₀ gamma₁ r
      (fun p => view (Sum.inl p)) ∧
    paperBundledOneDimensionalProximityAccepts basis hh4 assignmentPoint hbits degreeBound
      direction pivot r.lowLine hl view

theorem paperBundledOneDimensionalLineFieldView_canonical
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l answerBits : ℕ}
    (hl : 0 < l)
    (h : ℕ) (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (input : Fin K → Fin (2 ^ answerBits))
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F)) (t : F) :
    paperBundledOneDimensionalLineFieldView hl direction line assignmentPoint
        (paperBundledOneDimensionalCanonicalView h hh hcard assignment constraint input
          direction pivot line assignmentPoint) t =
      some (assignment ⟨0, hl⟩ (canonicalLinePoint direction pivot line t)) := by
  simp [paperBundledOneDimensionalLineFieldView,
    paperBundledOneDimensionalCanonicalView, paperBundledOneDimensionalSlotOfPoint_coe,
    paperBundleDecode_encode, paperBundledFieldOracle, paperCyclicShiftIterate, assignmentSlot]

theorem paperBundledOneDimensionalAlgebraicFieldView_canonical
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l answerBits h : ℕ} {pivot : Y → Fin 1}
    (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (input : Fin K → Fin (2 ^ answerBits))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (q : algebraicQuerySlot F l 0 h) :
    paperBundledOneDimensionalAlgebraicFieldView direction nodes nextLayer gamma₀ gamma₁ r
        (fun p => paperBundledOneDimensionalCanonicalView h hh hcard assignment constraint input
          direction pivot line assignmentPoint (Sum.inl p)) q =
      some (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ r q) := by
  simpa [paperBundledOneDimensionalCanonicalView, paperBundledBinaryProof] using
    (paperBundledOneDimensionalAlgebraicFieldView_binaryProof hh hcard assignment constraint
      direction nodes nextLayer gamma₀ gamma₁ r q)

/-- Completeness of the one-dimensional bundled local verifier: if the honest field oracle passes
the algebraic test, and the first layer's assignment on the sampled line is a polynomial of
degree at most `degreeBound` whose basis coordinate `2` matches the input bits on the line, then
the honest local view is accepted. -/
theorem paperBundledOneDimensionalAccepts_canonical
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {K l h answerBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hl : 0 < l)
    (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (input : Fin K → Fin (2 ^ answerBits))
    (hfield : algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
      edgeRule₀ edgeRule₁ r
      (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ r))
    (hproximity :
      ∃ p : Polynomial F,
        p.natDegree ≤ degreeBound ∧
          (∀ t : F,
            assignment ⟨0, hl⟩ (canonicalLinePoint direction pivot r.lowLine t) = p.eval t) ∧
          (∀ (i : proximityInputSlot direction pivot r.lowLine assignmentPoint) (t : F),
            assignmentPoint i.1 = canonicalLinePoint direction pivot r.lowLine t →
              ∃ b : Fin 2,
                structuredBasisCoordinateValue basis ⟨2, by omega⟩ (p.eval t) =
                    binaryFieldValue b ∧
                  input i.1 = binarySymbolEncode hbits b)) :
    paperBundledOneDimensionalAccepts basis hh4 assignmentPoint hbits assignmentDegree
      constraintDegree degreeBound nodes direction pivot nextLayer gamma₀ gamma₁
      edgeRule₀ edgeRule₁ r hl
      (fun q => paperBundledOneDimensionalCanonicalView h hh hcard assignment constraint input
        direction pivot r.lowLine assignmentPoint q) := by
  unfold paperBundledOneDimensionalAccepts
  constructor
  · refine ⟨algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
      gamma₀ gamma₁ r, ?_, hfield⟩
    intro q
    exact paperBundledOneDimensionalAlgebraicFieldView_canonical hh hcard assignment constraint
      direction nodes nextLayer gamma₀ gamma₁ r input r.lowLine assignmentPoint q
  · rcases hproximity with ⟨p, hpdeg, hpline, hpinput⟩
    refine ⟨p, hpdeg, ?_, ?_⟩
    · intro t
      rw [paperBundledOneDimensionalLineFieldView_canonical hl h hh hcard assignment constraint
        input direction pivot r.lowLine assignmentPoint t]
      rw [hpline t]
    · intro i t hi
      rcases hpinput i t hi with ⟨b, hb, hbi⟩
      refine ⟨b, hb, ?_⟩
      change input i.1 = binarySymbolEncode hbits b
      exact hbi

/-- The local carrier of the bundled verifier in dimension `n + 1`: the deduplicated proof
positions `paperBundledProofLocalSlot` together with the sampled input coordinates. -/
def paperBundledLocalSlot
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n h : ℕ} {pivot : Y → Fin (n + 1)}
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (direction : Y → (Fin (n + 1) → F))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n h pivot) : Type :=
  paperBundledProofLocalSlot direction nodes nextLayer gamma₀ gamma₁ r ⊕
    proximityInputSlot (F := F) (Y := Y) (K := K) (n := n)
      direction pivot r.lowLine assignmentPoint

/-- The local carrier has at most as many slots as there are proof queries before deduplication,
plus the sampled input coordinates. -/
theorem paperBundledLocalSlot_card_le
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n h : ℕ} {pivot : Y → Fin (n + 1)}
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (direction : Y → (Fin (n + 1) → F))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n h pivot) :
    Nat.card (paperBundledLocalSlot assignmentPoint direction nodes nextLayer gamma₀ gamma₁ r) ≤
    Nat.card (paperBundledOldProofSlot F l n h) +
        Nat.card (proximityInputSlot (F := F) (Y := Y) (K := K) (n := n)
          direction pivot r.lowLine assignmentPoint) := by
  let : Finite (proximityInputSlot (F := F) (Y := Y) (K := K) (n := n)
      direction pivot r.lowLine assignmentPoint) :=
    Finite.of_injective (fun i => i.1) Subtype.val_injective
  change Nat.card (paperBundledProofLocalSlot direction nodes nextLayer gamma₀ gamma₁ r ⊕
      proximityInputSlot direction pivot r.lowLine assignmentPoint) ≤
    Nat.card (paperBundledOldProofSlot F l n h) +
      Nat.card (proximityInputSlot direction pivot r.lowLine assignmentPoint)
  rw [Nat.card_sum]
  exact Nat.add_le_add
    (paperBundledProofLocalSlot_card_le direction nodes nextLayer gamma₀ gamma₁ r)
    (le_refl _)

end

end
end PCP.BGHSV04
