import PCP.BGHSV05.PhysicalCircuit.Edge

/-!
# Circuit for the tiled proximity linkage

The proximity test of the tiled Main-Construct verifier links the low-degree line to the explicit
input: whenever the input point of a tiled input query lies on the line, at parameter `t`, basis
coordinate `2` of assignment component `0` at `t` must be a bit `b`, and the input symbol must be
the binary symbol encoding `b`. This file decides that clause with a Boolean circuit that compares
the field bit with bit zero of the little-endian input symbol and requires every higher input bit
to be false. The main results are `structuredPhysicalTiledLinkageSharedCircuit_eval_eq_true_iff`,
its gate bound `structuredPhysicalTiledLinkageSharedCircuit_size_le`, and
`bundledPhysicalGeneralProximityAcceptsTiled_of_structuredPhysical`, which recovers the proximity
part of the verifier's predicate from the low-degree and linkage clauses.
-/

namespace PCP.BGHSV05
section

noncomputable section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit
open PCP.BGHSV04
open PCP.MRLowDegree

/-- The little-endian bits of the symbol encoding one Boolean value: bit zero is `bit` and all
higher bits are false. -/
def binaryLinkageExpectedBits {a : ℕ} (bit : Bool) : Fin a → Bool :=
  fun j => if j.val = 0 then bit else false

theorem structuredBasisCoordinateValue_eq_binaryFieldValue_iff_bit
    {F : Type} [Field F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (coordinate : Fin f) (z : F) (b : Fin 2) :
    structuredBasisCoordinateValue basis coordinate z =
        binaryFieldValue (F := F) b ↔
      fieldBasisBitsEquiv basis z coordinate = decide (b ≠ 0) := by
  fin_cases b <;>
    rcases zmodTwo_cases (basis.repr z coordinate) with h | h <;>
    simp [structuredBasisCoordinateValue, binaryFieldValue,
      fieldBasisBitsEquiv, ForMathlib.binaryBasisBitsEquiv_apply, finTwoEquiv, h]

theorem symbolBits_binarySymbolEncode
    {a : ℕ} (hbits : 2 ≤ 2 ^ a) (b : Fin 2) :
    symbolBits (binarySymbolEncode hbits b) =
      binaryLinkageExpectedBits (decide (b ≠ 0)) := by
  funext j
  fin_cases b
  · simp [binarySymbolEncode, symbolBits, binaryLinkageExpectedBits]
  · simp [binarySymbolEncode, symbolBits, binaryLinkageExpectedBits]
    by_cases hj : j.val = 0
    · simp [hj]
    · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj
      simp [hj, Nat.testBit_eq_false_of_lt]

/-- The input symbol has the bits `binaryLinkageExpectedBits` of basis coordinate `coordinate` of
`z` iff that coordinate of `z` is some bit `b` and the input symbol is the binary encoding of
`b`. -/
theorem binaryLinkageBits_iff
    {F : Type} [Field F] [Algebra (ZMod 2) F] {f a : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (coordinate : Fin f) (hbits : 2 ≤ 2 ^ a)
    (z : F) (input : Fin (2 ^ a)) :
    symbolBits input =
        binaryLinkageExpectedBits (fieldBasisBitsEquiv basis z coordinate) ↔
      ∃ b : Fin 2,
        structuredBasisCoordinateValue basis coordinate z =
            binaryFieldValue (F := F) b ∧
          input = binarySymbolEncode hbits b := by
  constructor
  · intro h
    cases hcoord : fieldBasisBitsEquiv basis z coordinate with
    | false =>
        refine ⟨0,
          (structuredBasisCoordinateValue_eq_binaryFieldValue_iff_bit
            basis coordinate z 0).mpr ?_, ?_⟩
        · simp [hcoord]
        · apply symbolBits_injective
          rw [h, symbolBits_binarySymbolEncode]
          simp [hcoord]
    | true =>
        refine ⟨1,
          (structuredBasisCoordinateValue_eq_binaryFieldValue_iff_bit
            basis coordinate z 1).mpr ?_, ?_⟩
        · simp [hcoord]
        · apply symbolBits_injective
          rw [h, symbolBits_binarySymbolEncode]
          simp [hcoord]
  · rintro ⟨b, hcoord, rfl⟩
    rw [symbolBits_binarySymbolEncode,
      (structuredBasisCoordinateValue_eq_binaryFieldValue_iff_bit
        basis coordinate z b).mp hcoord]

/-- The circuit accepting iff input bit `inputBit 0` equals `fieldBit` and every other
`inputBit j` is false. -/
def binaryLinkageSymbolSharedCircuit
    {inputs a : ℕ} (ha : 0 < a)
    (fieldBit : Fin inputs) (inputBit : Fin a → Fin inputs) :
    SharedBinaryEncoderCircuit inputs 1 :=
  compose
    (parallel
      (indexedEqualityDecisionSharedCircuit
        (fun _ : Fin 1 => fieldBit)
        (fun _ : Fin 1 => inputBit ⟨0, ha⟩))
      (compose (wireCircuit inputBit)
        (allFalseMaskSharedCircuit fun j => decide (j.val ≠ 0))))
    andGateSharedCircuit

theorem binaryLinkageSymbolSharedCircuit_eval_eq_true_iff
    {inputs a : ℕ} (ha : 0 < a)
    (fieldBit : Fin inputs) (inputBit : Fin a → Fin inputs)
    (x : Fin inputs → Bool) :
    (binaryLinkageSymbolSharedCircuit ha fieldBit inputBit).evalOutputs x 0 = true ↔
      (fun j => x (inputBit j)) = binaryLinkageExpectedBits (x fieldBit) := by
  rw [binaryLinkageSymbolSharedCircuit, parallelDecisionAnd_eval_eq_true_iff,
    indexedEqualityDecisionSharedCircuit_eval_eq_true_iff,
    compose_evalOutputs, allFalseMaskSharedCircuit_eval,
    allFalseMaskValue_eq_true_iff, wireCircuit_evalOutputs]
  constructor
  · rintro ⟨hzero, hhigh⟩
    funext j
    by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, ha⟩ := Fin.ext hj
      subst j
      simpa [binaryLinkageExpectedBits] using (hzero (0 : Fin 1)).symm
    · have hjmask : decide (j.val ≠ 0) = true := by simp [hj]
      simpa [binaryLinkageExpectedBits, hj] using hhigh j hjmask
  · intro h
    constructor
    · intro j
      have hj : j = 0 := Fin.eq_zero j
      subst j
      have hz := congrFun h ⟨0, ha⟩
      simpa [binaryLinkageExpectedBits] using hz.symm
    · intro j hjmask
      have hj : j.val ≠ 0 := by simpa using hjmask
      have hjv := congrFun h j
      simpa [binaryLinkageExpectedBits, hj] using hjv

theorem binaryLinkageSymbolSharedCircuit_size_le
    {inputs a : ℕ} (ha : 0 < a)
    (fieldBit : Fin inputs) (inputBit : Fin a → Fin inputs) :
    (binaryLinkageSymbolSharedCircuit ha fieldBit inputBit).size ≤ 2 * a + 6 := by
  rw [binaryLinkageSymbolSharedCircuit, compose_size, parallel_size,
    andGateSharedCircuit_size]
  have heq := indexedEqualityDecisionSharedCircuit_size_le
    (fun _ : Fin 1 => fieldBit)
    (fun _ : Fin 1 => inputBit ⟨0, ha⟩)
  have hhigh := allFalseMaskSharedCircuit_size_le
    (fun j : Fin a => decide (j.val ≠ 0))
  rw [compose_size, wireCircuit_size, zero_add]
  omega

theorem bitWidth_pos_of_two_le_pow {a : ℕ} (hbits : 2 ≤ 2 ^ a) : 0 < a := by
  by_contra ha
  have hzero : a = 0 := Nat.eq_zero_of_not_pos ha
  subst a
  norm_num at hbits

/-- The value of assignment component `0` at point `t` of the tiled proximity line, decoded from
the full answer word. -/
noncomputable def structuredPhysicalProximityLineValueTiled
    (w : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hl : 0 < l)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)))
    (t : F) : F :=
  (bundleBasisSymbolEquiv (proofOracleSlot l (n + 1)) basis).symm
    (view (structuredFullProximityLineSlotFin w F h t))
    (assignmentSlot ⟨0, hl⟩)

/-- The binary input symbol at tiled input query `i`, read from the full answer word. -/
noncomputable def structuredPhysicalProximityInputValueTiled
    (w : ℕ) (F : Type) [Field F] [Fintype F]
    {f l n h : ℕ}
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)))
    (i : proximityInputSlotTiled w) :
    Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)) :=
  view (Fintype.equivFin _ (Sum.inr (Sum.inr i)))

/-- The position, in the full answer word, of basis bit `coordinate` of assignment component `0`
at point `t` of the proximity line. -/
noncomputable def structuredPhysicalProximityLineBitIndexTiled
    (w : ℕ) (F : Type) [Field F] [Fintype F]
    {f l n h : ℕ} (hl : 0 < l) (t : F) (coordinate : Fin f) :
    Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
      (Fintype.card (proofOracleSlot l (n + 1)) * f)) :=
  finProdFinEquiv
    (structuredFullProximityLineSlotFin w F h t,
      finProdFinEquiv
        (Fintype.equivFin _ (assignmentSlot ⟨0, hl⟩), coordinate))

/-- The position, in the full answer word, of bit `j` of the input symbol at tiled query `i`. -/
noncomputable def structuredPhysicalProximityInputBitIndexTiled
    (w : ℕ) (F : Type) [Field F] [Fintype F]
    {f l n h : ℕ}
    (i : proximityInputSlotTiled w)
    (j : Fin (Fintype.card (proofOracleSlot l (n + 1)) * f)) :
    Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
      (Fintype.card (proofOracleSlot l (n + 1)) * f)) :=
  finProdFinEquiv
    (Fintype.equivFin _ (Sum.inr (Sum.inr i)), j)

theorem structuredPhysicalProximityLineBitIndex_symbolWordBits
    (w : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hl : 0 < l)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)))
    (t : F) (coordinate : Fin f) :
    symbolWordBits view
        (structuredPhysicalProximityLineBitIndexTiled w F hl t coordinate) =
      fieldBasisBitsEquiv basis
        (structuredPhysicalProximityLineValueTiled w basis hl view t) coordinate := by
  rw [structuredPhysicalProximityLineValueTiled,
    bundleBasisSymbolEquiv_symm_coordinate]
  simp [symbolWordBits, structuredPhysicalProximityLineBitIndexTiled]

theorem structuredPhysicalProximityInputBitIndex_symbolWordBits
    (w : ℕ) (F : Type) [Field F] [Fintype F]
    {f l n h : ℕ}
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)))
    (i : proximityInputSlotTiled w)
    (j : Fin (Fintype.card (proofOracleSlot l (n + 1)) * f)) :
    symbolWordBits view
        (structuredPhysicalProximityInputBitIndexTiled w F i j) =
      symbolBits (structuredPhysicalProximityInputValueTiled w F view i) j := by
  simp [symbolWordBits, structuredPhysicalProximityInputBitIndexTiled,
    structuredPhysicalProximityInputValueTiled]

/-- The linkage check between tiled input query `i` and line point `t`: basis coordinate `2` of
the line value is the bit encoded by the input symbol. -/
noncomputable def structuredPhysicalTiledLinkagePointSharedCircuit
    (w : ℕ) (F : Type) [Field F] [Fintype F]
    {f l n h : ℕ} (hh4 : 4 ≤ f) (hl : 0 < l)
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (i : proximityInputSlotTiled w) (t : F) :
    SharedBinaryEncoderCircuit
      (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) 1 :=
  binaryLinkageSymbolSharedCircuit
    (bitWidth_pos_of_two_le_pow hbits)
    (structuredPhysicalProximityLineBitIndexTiled w F hl t ⟨2, by omega⟩)
    (structuredPhysicalProximityInputBitIndexTiled w F i)

theorem structuredPhysicalTiledLinkagePointSharedCircuit_eval_eq_true_iff
    (w : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)))
    (i : proximityInputSlotTiled w) (t : F) :
    (structuredPhysicalTiledLinkagePointSharedCircuit
        w F hh4 hl hbits i t).evalOutputs (symbolWordBits view) 0 = true ↔
      ∃ b : Fin 2,
        structuredBasisCoordinateValue basis ⟨2, by omega⟩
            (structuredPhysicalProximityLineValueTiled w basis hl view t) =
          binaryFieldValue (F := F) b ∧
        structuredPhysicalProximityInputValueTiled w F view i =
          binarySymbolEncode hbits b := by
  rw [structuredPhysicalTiledLinkagePointSharedCircuit,
    binaryLinkageSymbolSharedCircuit_eval_eq_true_iff,
    structuredPhysicalProximityLineBitIndex_symbolWordBits]
  have hinput :
      (fun j =>
        symbolWordBits view
          (structuredPhysicalProximityInputBitIndexTiled w F i j)) =
        symbolBits (structuredPhysicalProximityInputValueTiled w F view i) := by
    funext j
    rw [structuredPhysicalProximityInputBitIndex_symbolWordBits]
  rw [hinput]
  exact binaryLinkageBits_iff basis ⟨2, by omega⟩ hbits
    (structuredPhysicalProximityLineValueTiled w basis hl view t)
    (structuredPhysicalProximityInputValueTiled w F view i)

theorem structuredPhysicalTiledLinkagePointSharedCircuit_size_le
    (w : ℕ) (F : Type) [Field F] [Fintype F]
    {f l n h : ℕ} (hh4 : 4 ≤ f) (hl : 0 < l)
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (i : proximityInputSlotTiled w) (t : F) :
    (structuredPhysicalTiledLinkagePointSharedCircuit
      (h := h) w F hh4 hl hbits i t).size ≤
      2 * (Fintype.card (proofOracleSlot l (n + 1)) * f) + 6 :=
  binaryLinkageSymbolSharedCircuit_size_le
    (bitWidth_pos_of_two_le_pow hbits)
    (structuredPhysicalProximityLineBitIndexTiled w F hl t ⟨2, by omega⟩)
    (structuredPhysicalProximityInputBitIndexTiled w F i)

/-- The linkage check for tiled input query `i`: if the input point of `i` lies on the line, the
linkage check at a line parameter of that point (chosen by `Classical.choose`; it is unique when
the line direction is nonzero at its pivot), and otherwise the constant-true circuit. -/
noncomputable def structuredPhysicalTiledLinkageTileSharedCircuit
    (w : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K f l n h : ℕ}
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (i : proximityInputSlotTiled w) :
    SharedBinaryEncoderCircuit
      (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) 1 :=
  if hmatch :
      ∃ t : F,
        inputPoint (proximityInputTileIndex w hK direction pivot line inputPoint i) =
          canonicalLinePoint direction pivot line t then
    structuredPhysicalTiledLinkagePointSharedCircuit
      w F hh4 hl hbits i (Classical.choose hmatch)
  else
    constTrueSharedCircuit _

theorem structuredPhysicalTiledLinkageTileSharedCircuit_eval_eq_true_iff
    (w : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {K f l n h : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (hdir : direction line.1 (pivot line.1) ≠ 0)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)))
    (i : proximityInputSlotTiled w) :
    (structuredPhysicalTiledLinkageTileSharedCircuit
        w hh4 hl hK inputPoint hbits direction pivot line i).evalOutputs
        (symbolWordBits view) 0 = true ↔
      ∀ t : F,
        inputPoint (proximityInputTileIndex w hK direction pivot line inputPoint i) =
            canonicalLinePoint direction pivot line t →
          ∃ b : Fin 2,
            structuredBasisCoordinateValue basis ⟨2, by omega⟩
                (structuredPhysicalProximityLineValueTiled w basis hl view t) =
              binaryFieldValue (F := F) b ∧
            structuredPhysicalProximityInputValueTiled w F view i =
              binarySymbolEncode hbits b := by
  classical
  rw [structuredPhysicalTiledLinkageTileSharedCircuit]
  split_ifs with hmatch
  · rw [structuredPhysicalTiledLinkagePointSharedCircuit_eval_eq_true_iff]
    constructor
    · intro hpoint t ht
      have hchosen := Classical.choose_spec hmatch
      have hcanon :
          canonicalLinePoint direction pivot line t =
            canonicalLinePoint direction pivot line (Classical.choose hmatch) :=
        ht.symm.trans hchosen
      have htchoose : t = Classical.choose hmatch :=
        canonicalLinePoint_injective line hdir hcanon
      subst t
      exact hpoint
    · intro hall
      exact hall (Classical.choose hmatch) (Classical.choose_spec hmatch)
  · have htrue := congrFun
      (constTrueSharedCircuit_eval
        (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
          (Fintype.card (proofOracleSlot l (n + 1)) * f))
        (symbolWordBits view)) (0 : Fin 1)
    rw [htrue]
    constructor
    · intro _ t ht
      exact False.elim (hmatch ⟨t, ht⟩)
    · intro _
      rfl

theorem structuredPhysicalTiledLinkageTileSharedCircuit_size_le
    (w : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K f l n h : ℕ}
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (i : proximityInputSlotTiled w) :
    (structuredPhysicalTiledLinkageTileSharedCircuit
      (h := h) w hh4 hl hK inputPoint hbits direction pivot line i).size ≤
      2 * (Fintype.card (proofOracleSlot l (n + 1)) * f) + 6 := by
  classical
  rw [structuredPhysicalTiledLinkageTileSharedCircuit]
  split_ifs with hmatch
  · exact structuredPhysicalTiledLinkagePointSharedCircuit_size_le
      w F hh4 hl hbits i (Classical.choose hmatch)
  · rw [constTrueSharedCircuit_size]
    omega

/-- The conjunction of the linkage checks over all `w` tiled input queries. -/
noncomputable def structuredPhysicalTiledLinkageSharedCircuit
    (w : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K f l n h : ℕ}
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot) :
    SharedBinaryEncoderCircuit
      (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) 1 :=
  andDecisionFamilySharedCircuit (fun i : proximityInputSlotTiled w =>
    structuredPhysicalTiledLinkageTileSharedCircuit
      w hh4 hl hK inputPoint hbits direction pivot line i)

/-- If the line direction is nonzero at its pivot, the linkage circuit accepts the encoded word
iff, for every tiled input query `i` and line parameter `t` at its input point, basis coordinate `2`
of the line value at `t` is a bit `b` and the input symbol of `i` encodes `b`. -/
theorem structuredPhysicalTiledLinkageSharedCircuit_eval_eq_true_iff
    (w : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {K f l n h : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (hdir : direction line.1 (pivot line.1) ≠ 0)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) :
    (structuredPhysicalTiledLinkageSharedCircuit
        w hh4 hl hK inputPoint hbits direction pivot line).evalOutputs
        (symbolWordBits view) 0 = true ↔
      ∀ (i : proximityInputSlotTiled w) (t : F),
        inputPoint (proximityInputTileIndex w hK direction pivot line inputPoint i) =
            canonicalLinePoint direction pivot line t →
          ∃ b : Fin 2,
            structuredBasisCoordinateValue basis ⟨2, by omega⟩
                (structuredPhysicalProximityLineValueTiled w basis hl view t) =
              binaryFieldValue (F := F) b ∧
            structuredPhysicalProximityInputValueTiled w F view i =
              binarySymbolEncode hbits b := by
  rw [structuredPhysicalTiledLinkageSharedCircuit,
    andDecisionFamilySharedCircuit_eval_eq_true_iff]
  constructor
  · intro hall i
    exact (structuredPhysicalTiledLinkageTileSharedCircuit_eval_eq_true_iff
      w basis hh4 hl hK inputPoint hbits direction pivot line hdir view i).mp (hall i)
  · intro hall i
    exact (structuredPhysicalTiledLinkageTileSharedCircuit_eval_eq_true_iff
      w basis hh4 hl hK inputPoint hbits direction pivot line hdir view i).mpr
        (hall i)

/-- The linkage circuit has at most `w · (2 · a + 6) + w + 1` gates, where `a` is the symbol bit
width. -/
theorem structuredPhysicalTiledLinkageSharedCircuit_size_le
    (w : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K f l n h : ℕ}
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot) :
    (structuredPhysicalTiledLinkageSharedCircuit
      (h := h) w hh4 hl hK inputPoint hbits direction pivot line).size ≤
      w * (2 * (Fintype.card (proofOracleSlot l (n + 1)) * f) + 6) + w + 1 := by
  apply andDecisionFamilySharedCircuit_size_le
  intro i
  exact structuredPhysicalTiledLinkageTileSharedCircuit_size_le
    w hh4 hl hK inputPoint hbits direction pivot line i

/-- The word read by the proximity test: the bundle symbols on the proximity line, relabeled to
the `Fintype.equivFin` alphabet, and the binary input symbols unchanged. -/
noncomputable def structuredPhysicalProximityLegacyViewTiled
    (w : ℕ) {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) :
    proximityQuerySlotTiled w F →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
  | Sum.inl t =>
      structuredToLegacyBundleEquiv (proofOracleSlot l (n + 1)) basis
        (view (structuredFullProximityLineSlotFin w F h t))
  | Sum.inr i => structuredPhysicalProximityInputValueTiled w F view i

theorem fieldSymbolDecode_structuredPhysicalProximityLegacyViewTiled
    (w : ℕ) {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)))
    (t : F) :
    fieldSymbolDecode
        (structuredPhysicalProximityLegacyViewTiled w basis view (Sum.inl t)) =
      some ((bundleBasisSymbolEquiv (proofOracleSlot l (n + 1)) basis).symm
        (view (structuredFullProximityLineSlotFin w F h t))) := by
  exact fieldSymbolDecode_structuredToLegacyBundleEquiv
    (proofOracleSlot l (n + 1)) basis _

/-- If assignment component `0` on the proximity line is a Reed–Solomon codeword of degree at
most `degreeBound` and the linkage clause holds, then the relabeled word satisfies the proximity
predicate `bundledPhysicalGeneralProximityAcceptsTiled`. -/
theorem bundledPhysicalGeneralProximityAcceptsTiled_of_structuredPhysical
    (w : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {K f l n h : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (degreeBound : ℕ)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)))
    (hlow :
      lowDegreeLineAccepts degreeBound
        (structuredPhysicalProximityLineValueTiled w basis hl view))
    (hlink :
      ∀ (i : proximityInputSlotTiled w) (t : F),
        inputPoint (proximityInputTileIndex w hK direction pivot line inputPoint i) =
            canonicalLinePoint direction pivot line t →
          ∃ b : Fin 2,
            structuredBasisCoordinateValue basis ⟨2, by omega⟩
                (structuredPhysicalProximityLineValueTiled w basis hl view t) =
              binaryFieldValue (F := F) b ∧
            structuredPhysicalProximityInputValueTiled w F view i =
              binarySymbolEncode hbits b) :
    bundledPhysicalGeneralProximityAcceptsTiled
      w basis hh4 hl hK inputPoint hbits degreeBound direction pivot line
      (structuredPhysicalProximityLegacyViewTiled w basis view) := by
  rcases hlow with ⟨p, hdegree, hp⟩
  refine ⟨p, hdegree, ?_, ?_⟩
  · intro t
    refine ⟨(bundleBasisSymbolEquiv (proofOracleSlot l (n + 1)) basis).symm
      (view (structuredFullProximityLineSlotFin w F h t)), ?_, hp t⟩
    exact fieldSymbolDecode_structuredPhysicalProximityLegacyViewTiled w basis view t
  · intro i t hit
    rcases hlink i t hit with ⟨b, hcoordinate, hinput⟩
    refine ⟨b, ?_, hinput⟩
    rw [← hp t]
    exact hcoordinate

end

end
end PCP.BGHSV05
