import PCP.BGHSV05.CSP.Universality

/-!
# The uniform circuit for the vertex type assignment

This is the uniformity witness of Definition 4.3(5) of Ben-Sasson, Goldreich, Harsha, Sudan and
Vadhan, *Short PCPs Verifiable in Polylogarithmic Time*: the vertex type `vTypeOf t v` of a vertex
of the de Bruijn graph `𝒟ℬ_{t+3,(t+3)²}` is computed by a Boolean circuit of size polynomial in
`t`. The `vTypeOf` definition is the semantic function. This file gives it an explicit
little-endian binary interface (layer bits followed by name bits on the input, a 16-bit code on
the output) and builds the corresponding family in the `BoolCircuit` model of
`PCP.BGHSV05.Arithmetization`. It does not use `BoolCircuit.ofFun` on all `t+3` name bits: only a
fixed eleven-bit feature function is enumerated, while the variable-length tests are built from
balanced Boolean trees.

## Main definitions

* `vTypeEncode` / `vTypeDecode`: the 16-bit code of an `L47VType`, with `vTypeDecode_encode`.
* `vTypeCircuit t`: the circuit family, one circuit per output bit.

## Main results

* `vTypeCircuit_eval`: the circuit family computes `vTypeOf`.
* `size_vTypeOutputBit_poly_le`, `depth_vTypeOutputBit_le`: its size and depth bounds.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-! ## The fixed feature interface -/

/-- The number of Boolean features (eleven) through which `vTypeOf` depends on a vertex name
once the layer is fixed. -/
abbrev vTypeFeatureCount : ℕ := 11

/-- The Boolean `b` as a natural number: `1` if `b` holds, `0` otherwise. -/
def vTypeBoolNat (b : Bool) : ℕ := if b then 1 else 0

/-- The eleven Boolean features of a vertex name `w` (at a fixed layer) that determine its vertex
type; `featureOf` computes them and `featureVType` reads the type off them. -/
structure VTypeFeatures where
  rootBelow : Bool
  rootAt : Bool
  nodeTau : Bool
  nodeC0 : Bool
  nodeC1 : Bool
  blockBit : Bool
  prefixZero : Bool
  check0 : Bool
  check1 : Bool
  check2 : Bool
  checkActive : Bool
  deriving DecidableEq

/-- The element of `Fin 4` with little-endian binary digits `lo`, `hi`. -/
def fin4OfBits (lo hi : Bool) : Fin 4 :=
  ⟨vTypeBoolNat lo + 2 * vTypeBoolNat hi, by
    cases lo <;> cases hi <;> simp [vTypeBoolNat]⟩

/-- The element of `Fin 8` with little-endian binary digits `b0`, `b1`, `b2`. -/
def fin8OfBits (b0 b1 b2 : Bool) : Fin 8 :=
  ⟨vTypeBoolNat b0 + 2 * vTypeBoolNat b1 +
      4 * vTypeBoolNat b2, by
    cases b0 <;> cases b1 <;> cases b2 <;> simp [vTypeBoolNat]⟩

/-- Reads a feature record off an eleven-bit vector, in the field order of `VTypeFeatures`. -/
def featuresFromVector (z : Fin vTypeFeatureCount → Bool) : VTypeFeatures where
  rootBelow := z 0
  rootAt := z 1
  nodeTau := z 2
  nodeC0 := z 3
  nodeC1 := z 4
  blockBit := z 5
  prefixZero := z 6
  check0 := z 7
  check1 := z 8
  check2 := z 9
  checkActive := z 10

/-- The features of the name `w` at layer number `layer = i·(t+3) + i'`: the comparison of the
cell index with the head start cell `2·2^t = 2^(t+1)` (`rootBelow`, `rootAt`), the name bits at
positions `t - i + 1`, `t - i + 2`, `t - i + 3` (`nodeC0`, `nodeC1`, `nodeTau`), the bit at
position `i'` (`blockBit`), whether bits `0, …, i' - 1` all vanish (`prefixZero`), the top three
bits `t`, `t + 1`, `t + 2` (`check0`–`check2`), and whether the cell index is at least
`2^(t+1) + 2` (`checkActive`). -/
def featureOf (t layer : ℕ) (w : Fin (t + 3) → Bool) : VTypeFeatures where
  rootBelow := decide (rootPos t w = 0)
  rootAt := decide (rootPos t w = 1)
  nodeTau := decide (bitAt w (t - layer / (t + 3) + 3) = 1)
  nodeC0 := decide (bitAt w (t - layer / (t + 3) + 1) = 1)
  nodeC1 := decide (bitAt w (t - layer / (t + 3) + 2) = 1)
  blockBit := decide (bitAt w (layer % (t + 3)) = 1)
  prefixZero := decide (bitField w 0 (layer % (t + 3)) = 0)
  check0 := decide (bitAt w t = 1)
  check1 := decide (bitAt w (t + 1) = 1)
  check2 := decide (bitAt w (t + 2) = 1)
  checkActive := decide (2 ^ (t + 1) + 2 ≤ bitField w 0 (t + 3))

/-- The vertex type at layer number `layer` as a function of the features `f`; it agrees with
`vTypeOf` on `featureOf` (`featureVType_featureOf`). -/
def featureVType (t layer : ℕ) (f : VTypeFeatures) : L47VType :=
  let i := layer / (t + 3)
  let i' := layer % (t + 3)
  { arrival :=
      if i' ≠ 0 then ArrivalKind.inert
      else if i = 0 then ArrivalKind.root
        (if f.rootBelow then 0 else if f.rootAt then 1 else 2)
      else if i ≤ t then ArrivalKind.node f.nodeTau (fin4OfBits f.nodeC0 f.nodeC1)
      else if i = t + 1 then ArrivalKind.leaf
      else ArrivalKind.inert
    transport :=
      if i ≤ t then
        if i' < t - i then TransportKind.low (decide (i' = 0))
        else if h : i' ≤ t - i + 2 then
          TransportKind.block (decide (i' = 0))
            ⟨i' - (t - i), by omega⟩ f.blockBit
        else TransportKind.high (decide (i' = 0))
      else TransportKind.inert
    blankSrc := decide (i' = 0)
    blankBranch := if i = 0 then some f.prefixZero else none
    blankCheck :=
      if i = 1 ∧ i' = 0 ∧ f.checkActive then
        some (fin8OfBits f.check0 f.check1 f.check2)
      else none }

lemma fin4OfBits_bitField (w : Fin k → Bool) (lo : ℕ) :
    fin4OfBits (decide (bitAt w lo = 1)) (decide (bitAt w (lo + 1) = 1)) =
      ⟨bitField w lo 2, bitField_lt w lo 2⟩ := by
  apply Fin.ext
  simp [fin4OfBits, vTypeBoolNat, bitField]
  have h0 : bitAt w lo = 0 ∨ bitAt w lo = 1 := by
    have := bitAt_le_one w lo
    omega
  have h1 : bitAt w (lo + 1) = 0 ∨ bitAt w (lo + 1) = 1 := by
    have := bitAt_le_one w (lo + 1)
    omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    simp [h0, h1]

lemma fin8OfBits_bitField (w : Fin k → Bool) (lo : ℕ) :
    fin8OfBits (decide (bitAt w lo = 1)) (decide (bitAt w (lo + 1) = 1))
        (decide (bitAt w (lo + 2) = 1)) =
      ⟨bitField w lo 3, bitField_lt w lo 3⟩ := by
  apply Fin.ext
  simp [fin8OfBits, vTypeBoolNat, bitField]
  have h0 : bitAt w lo = 0 ∨ bitAt w lo = 1 := by
    have := bitAt_le_one w lo
    omega
  have h1 : bitAt w (lo + 1) = 0 ∨ bitAt w (lo + 1) = 1 := by
    have := bitAt_le_one w (lo + 1)
    omega
  have h2 : bitAt w (lo + 2) = 0 ∨ bitAt w (lo + 2) = 1 := by
    have := bitAt_le_one w (lo + 2)
    omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2 <;> simp [h0, h1, h2]

lemma rootChoice_decide (r : Fin 3) :
    (if decide (r = 0) then (0 : Fin 3)
      else if decide (r = 1) then 1 else 2) = r := by
  fin_cases r <;> simp

lemma rootPos_choice (t : ℕ) (w : Fin (t + 3) → Bool) :
    (if decide (rootPos t w = 0) then (0 : Fin 3)
      else if decide (rootPos t w = 1) then 1 else 2) = rootPos t w := by
  exact rootChoice_decide _

lemma rootPos_choice_prop (t : ℕ) (w : Fin (t + 3) → Bool) :
    (if rootPos t w = 0 then (0 : Fin 3)
      else if rootPos t w = 1 then 1 else 2) = rootPos t w := by
  simpa using rootPos_choice t w

lemma vType_ext {a b : L47VType}
    (harrival : a.arrival = b.arrival)
    (htransport : a.transport = b.transport)
    (hblankSrc : a.blankSrc = b.blankSrc)
    (hblankBranch : a.blankBranch = b.blankBranch)
    (hblankCheck : a.blankCheck = b.blankCheck) : a = b := by
  cases a
  cases b
  cases harrival
  cases htransport
  cases hblankSrc
  cases hblankBranch
  cases hblankCheck
  rfl

/-- The feature-based description of the vertex type agrees with `vTypeOf`. -/
lemma featureVType_featureOf (t : ℕ)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    featureVType t v.layer.val (featureOf t v.layer.val v.bits) = vTypeOf t v := by
  apply vType_ext
  · simp only [featureVType, featureOf, vTypeOf]
    rw [fin4OfBits_bitField]
    have hroot :
        (if rootPos t v.bits = 0 then (0 : Fin 3)
          else if rootPos t v.bits = 1 then 1 else 2) = rootPos t v.bits :=
      rootPos_choice_prop t v.bits
    by_cases hi : v.layer.val / (t + 3) ≤ t <;>
      by_cases hz : v.layer.val % (t + 3) = 0 <;>
        simp [hroot, hi, hz, arrivalOf]
  · simp only [featureVType, featureOf, vTypeOf]
    by_cases hi : v.layer.val / (t + 3) ≤ t <;>
      by_cases hj : v.layer.val % (t + 3) <
          t - v.layer.val / (t + 3) <;>
        by_cases hk : v.layer.val % (t + 3) ≤
            t - v.layer.val / (t + 3) + 2 <;>
          simp [hi, hj, hk, transportOf]
  · simp only [featureVType, featureOf, vTypeOf]
  · simp only [featureVType, featureOf, vTypeOf]
  · simp only [featureVType, featureOf, vTypeOf]
    rw [fin8OfBits_bitField]
    by_cases hcheck : v.layer.val / (t + 3) = 1 ∧
        v.layer.val % (t + 3) = 0 ∧
          2 ^ (t + 1) + 2 ≤ bitField v.bits 0 (t + 3) <;>
      simp [hcheck]

/-! ## Encodings -/

/-- The number `⌈log₂ (t+3)²⌉` of bits used to write a layer number in binary. -/
abbrev vTypeLayerBits (t : ℕ) : ℕ := Nat.clog 2 ((t + 3) ^ 2)

/-- The input width of the vertex-type circuit: the layer bits followed by the `t + 3` name bits. -/
abbrev vTypeInputBits (t : ℕ) : ℕ := vTypeLayerBits t + (t + 3)

lemma vTypeLayerFits (t : ℕ) : (t + 3) ^ 2 ≤ 2 ^ vTypeLayerBits t := by
  exact Nat.le_pow_clog (by norm_num) _

/-- The circuit input for layer `layer` and name `w`: the little-endian binary digits of the layer
number, followed by `w`. -/
def vTypeVertexEncodeParts (t : ℕ) (layer : Fin ((t + 3) ^ 2))
    (w : Fin (t + 3) → Bool) : Fin (vTypeInputBits t) → Bool :=
  Fin.append (natToDeBruijnBits (vTypeLayerBits t) layer.val) w

/-- The circuit input encoding a de Bruijn vertex (`vTypeVertexEncodeParts` of its layer and
name). -/
def vTypeVertexEncode (t : ℕ)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) : Fin (vTypeInputBits t) → Bool :=
  vTypeVertexEncodeParts t v.layer v.bits

/-- The all-inert vertex type: no arrival check, no transport, no blank channel. -/
def vTypeDefault : L47VType where
  arrival := .inert
  transport := .inert
  blankSrc := false
  blankBranch := none
  blankCheck := none

/-! The output code uses fixed-width component codes rather than enumerating the whole product
type.  This is still a constant-size output, but leaves the uniformity proof independent of the
implementation cost of `Fintype.equivFin` for the nested inductive product. -/

/-- The code in `Fin 16` of an arrival kind (`0` for inert, `1–3` for root, `4–11` for node, `12`
for leaf); `vTypeArrivalDecode` inverts it. -/
def vTypeArrivalCode : ArrivalKind → Fin 16
  | .inert => 0
  | .root pos => ⟨1 + pos.val, by have := pos.isLt; omega⟩
  | .node tau c =>
      ⟨4 + (if tau then 4 else 0) + c.val, by
        have := c.isLt
        cases tau <;> simp <;> omega⟩
  | .leaf => 12

/-- Decodes `vTypeArrivalCode`; unused codes decode to `.inert`. -/
def vTypeArrivalDecode (a : Fin 16) : ArrivalKind :=
  if h0 : a.val = 0 then .inert
  else if h1 : a.val ≤ 3 then .root ⟨a.val - 1, by omega⟩
  else if h2 : a.val ≤ 7 then .node false ⟨a.val - 4, by omega⟩
  else if h3 : a.val ≤ 11 then .node true ⟨a.val - 8, by omega⟩
  else if h4 : a.val = 12 then .leaf
  else .inert

@[simp] lemma vTypeArrivalDecode_code (a : ArrivalKind) :
    vTypeArrivalDecode (vTypeArrivalCode a) = a := by
  cases a with
  | inert => simp [vTypeArrivalCode, vTypeArrivalDecode]
  | root pos => fin_cases pos <;> simp [vTypeArrivalCode, vTypeArrivalDecode]
  | node tau c => cases tau <;> fin_cases c <;>
      simp [vTypeArrivalCode, vTypeArrivalDecode]
  | leaf => simp [vTypeArrivalCode, vTypeArrivalDecode]

/-- The code in `Fin 32` of a transport kind (`0` for inert, `1–2` for low, `3–4` for high,
`5–16` for block); `vTypeTransportDecode` inverts it. -/
def vTypeTransportCode : TransportKind → Fin 32
  | .inert => 0
  | .low src => ⟨1 + vTypeBoolNat src, by cases src <;> simp [vTypeBoolNat]⟩
  | .high src => ⟨3 + vTypeBoolNat src, by cases src <;> simp [vTypeBoolNat]⟩
  | .block src s bit =>
      ⟨5 + 6 * vTypeBoolNat src + 2 * s.val + vTypeBoolNat bit, by
        have := s.isLt
        cases src <;> cases bit <;> simp [vTypeBoolNat] <;> omega⟩

/-- Decodes `vTypeTransportCode`; unused codes decode to `.inert`. -/
def vTypeTransportDecode (a : Fin 32) : TransportKind :=
  if h0 : a.val = 0 then .inert
  else if h1 : a.val ≤ 2 then .low (decide (a.val = 2))
  else if h2 : a.val ≤ 4 then .high (decide (a.val = 4))
  else if h3 : a.val ≤ 10 then
    .block false ⟨(a.val - 5) / 2, by omega⟩
      (decide ((a.val - 5) % 2 = 1))
  else if h4 : a.val ≤ 16 then
    .block true ⟨(a.val - 11) / 2, by omega⟩
      (decide ((a.val - 11) % 2 = 1))
  else .inert

@[simp] lemma vTypeTransportDecode_code (a : TransportKind) :
    vTypeTransportDecode (vTypeTransportCode a) = a := by
  cases a with
  | inert => simp [vTypeTransportCode, vTypeTransportDecode]
  | low src => cases src <;> simp [vTypeTransportCode, vTypeTransportDecode, vTypeBoolNat]
  | high src => cases src <;> simp [vTypeTransportCode, vTypeTransportDecode, vTypeBoolNat]
  | block src s bit => cases src <;> fin_cases s <;> cases bit <;>
      simp [vTypeTransportCode, vTypeTransportDecode, vTypeBoolNat]

/-- The code in `Fin 4` of a blank-branch value (`0` for `none`, `1 + b` for `some b`). -/
def vTypeBranchCode : Option Bool → Fin 4
  | none => 0
  | some b => ⟨1 + vTypeBoolNat b, by cases b <;> simp [vTypeBoolNat]⟩

/-- Decodes `vTypeBranchCode`; unused codes decode to `none`. -/
def vTypeBranchDecode (a : Fin 4) : Option Bool :=
  if a.val = 1 then some false else if a.val = 2 then some true else none

@[simp] lemma vTypeBranchDecode_code (a : Option Bool) :
    vTypeBranchDecode (vTypeBranchCode a) = a := by
  cases a with
  | none => simp [vTypeBranchCode, vTypeBranchDecode]
  | some b => cases b <;> simp [vTypeBranchCode, vTypeBranchDecode, vTypeBoolNat]

/-- The code in `Fin 16` of a blank-check value (`0` for `none`, `1 + d` for `some d`). -/
def vTypeCheckCode : Option (Fin 8) → Fin 16
  | none => 0
  | some d => ⟨1 + d.val, by have hd := d.isLt; omega⟩

/-- Decodes `vTypeCheckCode`; unused codes decode to `none`. -/
def vTypeCheckDecode (a : Fin 16) : Option (Fin 8) :=
  if h0 : a.val = 0 then none
  else if h1 : a.val ≤ 8 then some ⟨a.val - 1, by omega⟩ else none

@[simp] lemma vTypeCheckDecode_code (a : Option (Fin 8)) :
    vTypeCheckDecode (vTypeCheckCode a) = a := by
  cases a with
  | none => simp [vTypeCheckCode, vTypeCheckDecode]
  | some d => fin_cases d <;> simp [vTypeCheckCode, vTypeCheckDecode]

/-- The output width (sixteen bits) of the vertex-type circuit. -/
abbrev vTypeOutputBits : ℕ := 16

/-- The code of a vertex type as a natural number below `2^16`: the five component codes in mixed
radix `16 · 32 · 2 · 4 · 16`, arrival code lowest. -/
def vTypeCodeNat (a : L47VType) : ℕ :=
  (vTypeArrivalCode a.arrival).val +
      16 * ((vTypeTransportCode a.transport).val +
        32 * (vTypeBoolNat a.blankSrc +
          2 * ((vTypeBranchCode a.blankBranch).val +
            4 * (vTypeCheckCode a.blankCheck).val)))

lemma vTypeCodeNat_lt (a : L47VType) : vTypeCodeNat a < 2 ^ vTypeOutputBits := by
  unfold vTypeCodeNat
  have ha := (vTypeArrivalCode a.arrival).isLt
  have ht := (vTypeTransportCode a.transport).isLt
  have hb := (vTypeBranchCode a.blankBranch).isLt
  have hc := (vTypeCheckCode a.blankCheck).isLt
  cases a.blankSrc <;> norm_num [vTypeBoolNat] at * <;> omega

/-- `vTypeCodeNat` as an element of `Fin (2 ^ vTypeOutputBits)`. -/
def vTypeCode (a : L47VType) : Fin (2 ^ vTypeOutputBits) :=
  ⟨vTypeCodeNat a, vTypeCodeNat_lt a⟩

@[simp] lemma vTypeCode_val (a : L47VType) : (vTypeCode a).val = vTypeCodeNat a := rfl

/-- The 16-bit little-endian binary encoding of a vertex type. -/
def vTypeEncode (a : L47VType) : Fin vTypeOutputBits → Bool :=
  natToDeBruijnBits vTypeOutputBits (vTypeCode a).val

/-- The arrival digit (radix 16) of a 16-bit code. -/
def vTypeArrivalPart (code : Fin (2 ^ vTypeOutputBits)) : Fin 16 :=
  ⟨code.val % 16, Nat.mod_lt _ (by norm_num)⟩

/-- The transport digit (radix 32) of a 16-bit code. -/
def vTypeTransportPart (code : Fin (2 ^ vTypeOutputBits)) : Fin 32 :=
  ⟨(code.val / 16) % 32, Nat.mod_lt _ (by norm_num)⟩

/-- The `blankSrc` bit of a 16-bit code. -/
def vTypeBlankSrcPart (code : Fin (2 ^ vTypeOutputBits)) : Bool :=
  decide ((code.val / 16 / 32) % 2 = 1)

/-- The blank-branch digit (radix 4) of a 16-bit code. -/
def vTypeBranchPart (code : Fin (2 ^ vTypeOutputBits)) : Fin 4 :=
  ⟨(code.val / 16 / 32 / 2) % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The blank-check digit (radix 16) of a 16-bit code. -/
def vTypeCheckPart (code : Fin (2 ^ vTypeOutputBits)) : Fin 16 :=
  ⟨(code.val / 16 / 32 / 2 / 4) % 16, Nat.mod_lt _ (by norm_num)⟩

/-- Decodes a 16-bit code into a vertex type, component by component. -/
def vTypeDecodeCode (code : Fin (2 ^ vTypeOutputBits)) : L47VType :=
  { arrival := vTypeArrivalDecode (vTypeArrivalPart code)
    transport := vTypeTransportDecode (vTypeTransportPart code)
    blankSrc := vTypeBlankSrcPart code
    blankBranch := vTypeBranchDecode (vTypeBranchPart code)
    blankCheck := vTypeCheckDecode (vTypeCheckPart code) }

/-- Decodes a 16-bit little-endian string into a vertex type; `vTypeDecode_encode` shows it inverts
`vTypeEncode`. -/
def vTypeDecode (b : Fin vTypeOutputBits → Bool) : L47VType :=
  vTypeDecodeCode ⟨bitField b 0 vTypeOutputBits, bitField_lt b 0 vTypeOutputBits⟩

lemma vTypeCodeNat_div16 (a : L47VType) :
    vTypeCodeNat a / 16 =
      (vTypeTransportCode a.transport).val +
        32 * (vTypeBoolNat a.blankSrc +
          2 * ((vTypeBranchCode a.blankBranch).val +
            4 * (vTypeCheckCode a.blankCheck).val)) := by
  unfold vTypeCodeNat
  have ha := (vTypeArrivalCode a.arrival).isLt
  omega

lemma vTypeCodeNat_div16_div32 (a : L47VType) :
    vTypeCodeNat a / 16 / 32 =
      vTypeBoolNat a.blankSrc +
        2 * ((vTypeBranchCode a.blankBranch).val +
          4 * (vTypeCheckCode a.blankCheck).val) := by
  rw [vTypeCodeNat_div16]
  have ht := (vTypeTransportCode a.transport).isLt
  omega

lemma vTypeCodeNat_div16_div32_div2 (a : L47VType) :
    vTypeCodeNat a / 16 / 32 / 2 =
      (vTypeBranchCode a.blankBranch).val +
        4 * (vTypeCheckCode a.blankCheck).val := by
  rw [vTypeCodeNat_div16_div32]
  cases a.blankSrc <;> simp [vTypeBoolNat] ;
    have hb := (vTypeBranchCode a.blankBranch).isLt ; omega

lemma vTypeCodeNat_div16_div32_div2_div4 (a : L47VType) :
    vTypeCodeNat a / 16 / 32 / 2 / 4 =
      (vTypeCheckCode a.blankCheck).val := by
  rw [vTypeCodeNat_div16_div32_div2]
  have hb := (vTypeBranchCode a.blankBranch).isLt
  omega

lemma vTypeArrivalPart_code (a : L47VType) :
    vTypeArrivalPart (vTypeCode a) = vTypeArrivalCode a.arrival := by
  apply Fin.ext
  simp only [vTypeArrivalPart, vTypeCode_val, vTypeCodeNat]
  have ha := (vTypeArrivalCode a.arrival).isLt
  omega

lemma vTypeTransportPart_code (a : L47VType) :
    vTypeTransportPart (vTypeCode a) = vTypeTransportCode a.transport := by
  apply Fin.ext
  simp only [vTypeTransportPart, vTypeCode_val, vTypeCodeNat]
  have ha := (vTypeArrivalCode a.arrival).isLt
  have ht := (vTypeTransportCode a.transport).isLt
  omega

lemma vTypeBlankSrcPart_code (a : L47VType) :
    vTypeBlankSrcPart (vTypeCode a) = a.blankSrc := by
  have hs :
      (vTypeCodeNat a / 16 / 32) % 2 = vTypeBoolNat a.blankSrc := by
    unfold vTypeCodeNat
    have ha := (vTypeArrivalCode a.arrival).isLt
    have ht := (vTypeTransportCode a.transport).isLt
    have hb := (vTypeBranchCode a.blankBranch).isLt
    have hc := (vTypeCheckCode a.blankCheck).isLt
    cases a.blankSrc <;> norm_num [vTypeBoolNat] at * <;> omega
  rw [vTypeBlankSrcPart, vTypeCode_val, hs]
  cases a.blankSrc <;> simp [vTypeBoolNat]

lemma vTypeBranchPart_code (a : L47VType) :
    vTypeBranchPart (vTypeCode a) = vTypeBranchCode a.blankBranch := by
  apply Fin.ext
  simp only [vTypeBranchPart, vTypeCode_val]
  rw [vTypeCodeNat_div16_div32_div2]
  omega

lemma vTypeCheckPart_code (a : L47VType) :
    vTypeCheckPart (vTypeCode a) = vTypeCheckCode a.blankCheck := by
  apply Fin.ext
  simp only [vTypeCheckPart, vTypeCode_val]
  rw [vTypeCodeNat_div16_div32_div2_div4]
  omega

set_option maxHeartbeats 1000000 in
/-- Decoding the 16-bit code of a vertex type recovers it. -/
@[simp] lemma vTypeDecode_encode (a : L47VType) : vTypeDecode (vTypeEncode a) = a := by
  have hfield :
      bitField (natToDeBruijnBits vTypeOutputBits (vTypeCode a).val)
          0 vTypeOutputBits = (vTypeCode a).val :=
    bitField_natToDeBruijnBits_full _ _ (vTypeCode a).isLt
  have hcode :
      (⟨bitField (natToDeBruijnBits vTypeOutputBits (vTypeCode a).val)
          0 vTypeOutputBits, bitField_lt _ _ _⟩ : Fin (2 ^ vTypeOutputBits)) =
        vTypeCode a := by
    apply Fin.ext
    exact hfield
  change vTypeDecodeCode
      ⟨bitField (natToDeBruijnBits vTypeOutputBits (vTypeCode a).val)
          0 vTypeOutputBits, bitField_lt _ _ _⟩ = a
  have hdecode := congrArg vTypeDecodeCode hcode
  rw [hdecode]
  apply vType_ext
  · change vTypeArrivalDecode (vTypeArrivalPart (vTypeCode a)) = a.arrival
    rw [vTypeArrivalPart_code, vTypeArrivalDecode_code]
  · change vTypeTransportDecode (vTypeTransportPart (vTypeCode a)) = a.transport
    rw [vTypeTransportPart_code, vTypeTransportDecode_code]
  · change vTypeBlankSrcPart (vTypeCode a) = a.blankSrc
    exact vTypeBlankSrcPart_code a
  · change vTypeBranchDecode (vTypeBranchPart (vTypeCode a)) = a.blankBranch
    rw [vTypeBranchPart_code, vTypeBranchDecode_code]
  · change vTypeCheckDecode (vTypeCheckPart (vTypeCode a)) = a.blankCheck
    rw [vTypeCheckPart_code, vTypeCheckDecode_code]

/-! ## Balanced Boolean folds -/

/-- The disjunction of two circuits, written with `not` and `and` gates. -/
def vTypeOr {n : ℕ} (a b : BoolCircuit n) : BoolCircuit n :=
  .not (.and (.not a) (.not b))

/-- The conjunction of `n` circuits as a balanced binary tree of `and` gates (the constant
`true` for `n = 0`). -/
def vTypeBalancedAnd {m : ℕ} :
    {n : ℕ} → (Fin n → BoolCircuit m) → BoolCircuit m
  | 0, _ => .const true
  | 1, x => x 0
  | n + 2, x =>
      let left := (n + 2) / 2
      let right := n + 2 - left
      .and
        (vTypeBalancedAnd (fun i : Fin left => x ⟨i.val, by omega⟩))
        (vTypeBalancedAnd (fun i : Fin right => x ⟨left + i.val, by omega⟩))
termination_by n => n

/-- The disjunction of `n` circuits, by De Morgan from `vTypeBalancedAnd`. -/
def vTypeBalancedOr {n m : ℕ} (x : Fin n → BoolCircuit m) : BoolCircuit m :=
  .not (vTypeBalancedAnd (fun i => .not (x i)))

lemma eval_vTypeBalancedAnd {m n : ℕ} (x : Fin n → BoolCircuit m) (ρ : Fin m → Bool) :
    (vTypeBalancedAnd x).eval ρ = decide (∀ i, (x i).eval ρ) := by
  revert x ρ
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro x ρ
      cases n with
      | zero => simp [vTypeBalancedAnd, BoolCircuit.eval]
      | succ n =>
          cases n with
          | zero => simp [vTypeBalancedAnd]
          | succ n =>
              let left := (n + 2) / 2
              let right := n + 2 - left
              have hleft : left < n + 2 := by
                dsimp [left]
                omega
              have hright : right < n + 2 := by
                dsimp [right]
                omega
              have hsplit :
                  (∀ i : Fin (n + 2), (x i).eval ρ) ↔
                    (∀ i : Fin left, (x ⟨i.val, by omega⟩).eval ρ) ∧
                      (∀ i : Fin right, (x ⟨left + i.val, by omega⟩).eval ρ) := by
                constructor
                · intro h
                  constructor
                  · intro i
                    have hi := h ⟨i.val, by omega⟩
                    exact hi
                  · intro i
                    have hi := h ⟨left + i.val, by omega⟩
                    exact hi
                · rintro ⟨hl, hr⟩ i
                  by_cases hi : i.val < left
                  · exact hl ⟨i.val, hi⟩
                  · have hir : i.val - left < right := by
                      dsimp [right]
                      omega
                    have hri := hr ⟨i.val - left, hir⟩
                    have heq :
                        (⟨left + (i.val - left), by omega⟩ : Fin (n + 2)) = i := by
                      apply Fin.ext
                      change left + (i.val - left) = i.val
                      omega
                    simpa [heq] using hri
              simp only [vTypeBalancedAnd, BoolCircuit.eval]
              rw [ih left hleft (fun i : Fin left => x ⟨i.val, by omega⟩) ρ,
                ih right hright (fun i : Fin right => x ⟨left + i.val, by omega⟩) ρ]
              simp [hsplit]

lemma eval_vTypeBalancedOr {m n : ℕ} (x : Fin n → BoolCircuit m) (ρ : Fin m → Bool) :
    (vTypeBalancedOr x).eval ρ = decide (∃ i, (x i).eval ρ) := by
  classical
  simp only [vTypeBalancedOr, BoolCircuit.eval, eval_vTypeBalancedAnd]
  have hnot :
      (∀ i : Fin n, (!(x i).eval ρ) = true) ↔
        ¬ ∃ i : Fin n, (x i).eval ρ = true := by
    constructor
    · intro hall hex
      obtain ⟨i, hi⟩ := hex
      have := hall i
      simp [hi] at this
    · intro h i
      cases hi : (x i).eval ρ with
      | false => simp
      | true => exact False.elim (h ⟨i, hi⟩)
  by_cases h : ∃ i : Fin n, (x i).eval ρ = true
  · have hforall : ¬ ∀ i : Fin n, (!(x i).eval ρ) = true := fun hf => hnot.mp hf h
    simp [h]
  · have hforall : ∀ i : Fin n, (!(x i).eval ρ) = true := hnot.mpr h
    simp [h, hforall]

/-- The conjunction of `2^h` circuits as a perfect binary tree of `and` gates of depth `h`. -/
def vTypeBalancedAndPow {m : ℕ} :
    (h : ℕ) → (Fin (2 ^ h) → BoolCircuit m) → BoolCircuit m
  | 0, x => x 0
  | h + 1, x =>
      let hp : 2 ^ h + 2 ^ h = 2 ^ (h + 1) := by
        rw [pow_succ]
        ring
      .and
        (vTypeBalancedAndPow h (fun i => x (Fin.cast hp (Fin.castAdd (2 ^ h) i))))
        (vTypeBalancedAndPow h (fun i => x (Fin.cast hp (Fin.natAdd (2 ^ h) i))))

lemma eval_vTypeBalancedAndPow {m h : ℕ} (x : Fin (2 ^ h) → BoolCircuit m)
    (ρ : Fin m → Bool) :
    (vTypeBalancedAndPow h x).eval ρ = decide (∀ i, (x i).eval ρ) := by
  induction h with
  | zero => simp [vTypeBalancedAndPow]
  | succ h ih =>
      let hp : 2 ^ h + 2 ^ h = 2 ^ (h + 1) := by
        rw [pow_succ]
        ring
      simp only [vTypeBalancedAndPow, BoolCircuit.eval]
      rw [ih (fun i => x (Fin.cast hp (Fin.castAdd (2 ^ h) i))),
        ih (fun i => x (Fin.cast hp (Fin.natAdd (2 ^ h) i)))]
      have hsplit :
          (∀ i : Fin (2 ^ (h + 1)), (x i).eval ρ) ↔
            (∀ i : Fin (2 ^ h),
                (x (Fin.cast hp (Fin.castAdd (2 ^ h) i))).eval ρ) ∧
              (∀ i : Fin (2 ^ h),
                (x (Fin.cast hp (Fin.natAdd (2 ^ h) i))).eval ρ) := by
        constructor
        · intro hall
          constructor
          · intro i
            exact hall (Fin.cast hp (Fin.castAdd (2 ^ h) i))
          · intro i
            exact hall (Fin.cast hp (Fin.natAdd (2 ^ h) i))
        · rintro ⟨hleft, hright⟩ i
          have hi : i.val < 2 ^ h + 2 ^ h := by
            rw [hp]
            exact i.isLt
          obtain hi | hi := Nat.lt_or_ge i.val (2 ^ h)
          · exact hleft ⟨i.val, by omega⟩
          · have hj : i.val - 2 ^ h < 2 ^ h := by omega
            have hright' := hright ⟨i.val - 2 ^ h, hj⟩
            have heq :
                Fin.cast hp (Fin.natAdd (2 ^ h) ⟨i.val - 2 ^ h, hj⟩) = i := by
              apply Fin.ext
              simp [Fin.cast]
              omega
            rw [← heq]
            exact hright'
      simp [hsplit]

lemma size_vTypeBalancedAndPow_le {m h : ℕ} (x : Fin (2 ^ h) → BoolCircuit m)
    (s : ℕ) (hs : ∀ i, (x i).size ≤ s) :
    (vTypeBalancedAndPow h x).size ≤ 2 ^ h * (s + 1) - 1 := by
  induction h with
  | zero =>
      simpa [vTypeBalancedAndPow, BoolCircuit.size] using hs 0
  | succ h ih =>
      let hp : 2 ^ h + 2 ^ h = 2 ^ (h + 1) := by
        rw [pow_succ]
        ring
      have hleft := ih
        (fun i : Fin (2 ^ h) => x (Fin.cast hp (Fin.castAdd (2 ^ h) i)))
        (fun i => hs _)
      have hright := ih
        (fun i : Fin (2 ^ h) => x (Fin.cast hp (Fin.natAdd (2 ^ h) i)))
        (fun i => hs _)
      simp only [vTypeBalancedAndPow, BoolCircuit.size]
      have hbound :
          (2 ^ h * (s + 1) - 1) + (2 ^ h * (s + 1) - 1) + 1 ≤
            2 ^ (h + 1) * (s + 1) - 1 := by
        have hpow : 2 ^ (h + 1) * (s + 1) =
            2 * (2 ^ h * (s + 1)) := by
          rw [pow_succ]
          ring
        rw [hpow]
        have hgeneric : ∀ A : ℕ, 0 < A →
            (A - 1) + (A - 1) + 1 ≤ 2 * A - 1 := by
          intro A hA
          omega
        exact hgeneric _ (by positivity)
      omega

lemma depth_vTypeBalancedAndPow_le {m h : ℕ} (x : Fin (2 ^ h) → BoolCircuit m)
    (d : ℕ) (hd : ∀ i, (x i).depth ≤ d) :
    (vTypeBalancedAndPow h x).depth ≤ d + h := by
  induction h with
  | zero =>
      simpa [vTypeBalancedAndPow, BoolCircuit.depth] using hd 0
  | succ h ih =>
      let hp : 2 ^ h + 2 ^ h = 2 ^ (h + 1) := by
        rw [pow_succ]
        ring
      have hleft := ih
        (fun i : Fin (2 ^ h) => x (Fin.cast hp (Fin.castAdd (2 ^ h) i)))
        (fun i => hd _)
      have hright := ih
        (fun i : Fin (2 ^ h) => x (Fin.cast hp (Fin.natAdd (2 ^ h) i)))
        (fun i => hd _)
      simp [BoolCircuit.depth] at hleft hright
      have hmax := max_le hleft hright
      have hstep := Nat.add_le_add_right hmax 1
      simpa [vTypeBalancedAndPow, BoolCircuit.depth, BoolCircuit.depthIn,
        Nat.add_assoc] using hstep

/-- The conjunction of `n` circuits, padded with `true` to `2^⌈log₂ n⌉` inputs and taken by
`vTypeBalancedAndPow`, so that size and depth bounds are uniform in `n`. -/
def vTypeBalancedAndPadded {m n : ℕ} (x : Fin n → BoolCircuit m) : BoolCircuit m :=
  let h := Nat.clog 2 n
  vTypeBalancedAndPow h (fun i => if hi : i.val < n then x ⟨i.val, hi⟩ else .const true)

lemma eval_vTypeBalancedAndPadded {m n : ℕ} (x : Fin n → BoolCircuit m)
    (ρ : Fin m → Bool) :
    (vTypeBalancedAndPadded x).eval ρ = decide (∀ i, (x i).eval ρ) := by
  classical
  rw [vTypeBalancedAndPadded, eval_vTypeBalancedAndPow]
  have hfit : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) _
  have hiff :
      (∀ i : Fin (2 ^ Nat.clog 2 n),
        (if hi : i.val < n then x ⟨i.val, hi⟩ else (.const true : BoolCircuit m)).eval ρ) ↔
        (∀ i : Fin n, (x i).eval ρ) := by
    constructor
    · intro hall i
      simpa using hall ⟨i.val, lt_of_lt_of_le i.isLt hfit⟩
    · intro hall i
      by_cases hi : i.val < n
      · simpa [hi] using hall ⟨i.val, hi⟩
      · simp [hi, BoolCircuit.eval]
  by_cases hA : ∀ i : Fin (2 ^ Nat.clog 2 n),
      (if hi : i.val < n then x ⟨i.val, hi⟩ else (.const true : BoolCircuit m)).eval ρ
  · have hB := hiff.mp hA
    simp [hA, hB]
  · have hB : ¬ ∀ i : Fin n, (x i).eval ρ := fun h => hA (hiff.mpr h)
    simp [hA, hB]

lemma size_vTypeBalancedAndPadded_le {m n : ℕ} (x : Fin n → BoolCircuit m)
    (s : ℕ) (hs : ∀ i, (x i).size ≤ s) (hs1 : 1 ≤ s) :
    (vTypeBalancedAndPadded x).size ≤
      2 ^ Nat.clog 2 n * (s + 1) - 1 := by
  have hs' : ∀ i : Fin (2 ^ Nat.clog 2 n),
      (if hi : i.val < n then x ⟨i.val, hi⟩ else (.const true : BoolCircuit m)).size ≤ s := by
    intro i
    by_cases hi : i.val < n
    · simp [hi]
      exact hs ⟨i.val, hi⟩
    · simp [hi, BoolCircuit.size]
      omega
  change (vTypeBalancedAndPow (Nat.clog 2 n)
      (fun i => if hi : i.val < n then x ⟨i.val, hi⟩ else (.const true : BoolCircuit m))).size ≤
    2 ^ Nat.clog 2 n * (s + 1) - 1
  have htree := size_vTypeBalancedAndPow_le
    (fun i => if hi : i.val < n then x ⟨i.val, hi⟩ else (.const true : BoolCircuit m))
    s hs'
  omega

lemma depth_vTypeBalancedAndPadded_le {m n : ℕ} (x : Fin n → BoolCircuit m)
    (d : ℕ) (hd : ∀ i, (x i).depth ≤ d) :
    (vTypeBalancedAndPadded x).depth ≤ d + Nat.clog 2 n := by
  have hd' : ∀ i : Fin (2 ^ Nat.clog 2 n),
      (if hi : i.val < n then x ⟨i.val, hi⟩ else (.const true : BoolCircuit m)).depth ≤ d := by
    intro i
    by_cases hi : i.val < n
    · simp [hi]
      exact hd ⟨i.val, hi⟩
    · simp [hi, BoolCircuit.depth, BoolCircuit.depthIn]
  change (vTypeBalancedAndPow (Nat.clog 2 n)
      (fun i => if hi : i.val < n then x ⟨i.val, hi⟩ else (.const true : BoolCircuit m))).depth ≤
    d + Nat.clog 2 n
  exact depth_vTypeBalancedAndPow_le
    (fun i => if hi : i.val < n then x ⟨i.val, hi⟩ else (.const true : BoolCircuit m))
    d hd'

/-- The disjunction of `n` circuits, by De Morgan from `vTypeBalancedAndPadded`. -/
def vTypeBalancedOrPadded {n m : ℕ} (x : Fin n → BoolCircuit m) : BoolCircuit m :=
  .not (vTypeBalancedAndPadded (fun i => .not (x i)))

lemma eval_vTypeBalancedOrPadded {m n : ℕ} (x : Fin n → BoolCircuit m)
    (ρ : Fin m → Bool) :
    (vTypeBalancedOrPadded x).eval ρ = decide (∃ i, (x i).eval ρ) := by
  classical
  simp only [vTypeBalancedOrPadded, BoolCircuit.eval, eval_vTypeBalancedAndPadded]
  have hnot :
      (∀ i : Fin n, (!(x i).eval ρ) = true) ↔
        ¬ ∃ i : Fin n, (x i).eval ρ = true := by
    constructor
    · intro hall hex
      obtain ⟨i, hi⟩ := hex
      have := hall i
      simp [hi] at this
    · intro h i
      cases hi : (x i).eval ρ with
      | false => simp
      | true => exact False.elim (h ⟨i, hi⟩)
  by_cases h : ∃ i : Fin n, (x i).eval ρ = true
  · have hforall : ¬ ∀ i : Fin n, (!(x i).eval ρ) = true := fun hf => hnot.mp hf h
    simp [h]
  · have hforall : ∀ i : Fin n, (!(x i).eval ρ) = true := hnot.mpr h
    simp [h, hforall]

lemma size_vTypeBalancedOrPadded_le {m n : ℕ} (x : Fin n → BoolCircuit m)
    (s : ℕ) (hs : ∀ i, (x i).size ≤ s) (hs1 : 1 ≤ s) :
    (vTypeBalancedOrPadded x).size ≤
      2 ^ Nat.clog 2 n * (s + 2) := by
  have hs' : ∀ i, (BoolCircuit.not (x i)).size ≤ s + 1 := by
    intro i
    simp [BoolCircuit.size]
    exact hs i
  have htree := size_vTypeBalancedAndPadded_le
    (fun i : Fin n => BoolCircuit.not (x i)) (s + 1) hs' (by omega)
  change (vTypeBalancedAndPadded (fun i : Fin n => BoolCircuit.not (x i))).size + 1 ≤
    2 ^ Nat.clog 2 n * (s + 2)
  have hsadd : s + 1 + 1 = s + 2 := by omega
  rw [hsadd] at htree
  have hprod : 0 < 2 ^ Nat.clog 2 n * (s + 2) := by positivity
  generalize hB : 2 ^ Nat.clog 2 n * (s + 2) = B at htree hprod ⊢
  omega

lemma depth_vTypeBalancedOrPadded_le {m n : ℕ} (x : Fin n → BoolCircuit m)
    (d : ℕ) (hd : ∀ i, (x i).depth ≤ d) :
    (vTypeBalancedOrPadded x).depth ≤ d + Nat.clog 2 n + 2 := by
  have hd' : ∀ i, (BoolCircuit.not (x i)).depth ≤ d + 1 := by
    intro i
    simp [BoolCircuit.depth, BoolCircuit.depthIn]
    simpa [BoolCircuit.depth] using hd i
  have htree := depth_vTypeBalancedAndPadded_le
    (fun i : Fin n => BoolCircuit.not (x i)) (d + 1) hd'
  change (vTypeBalancedAndPadded (fun i : Fin n => BoolCircuit.not (x i))).depth + 1 ≤
    d + Nat.clog 2 n + 2
  omega

lemma pow_clog_two_le {n : ℕ} (hn : 0 < n) :
    2 ^ Nat.clog 2 n ≤ 2 * n := by
  by_cases hsmall : n ≤ 1
  · have hn1 : n = 1 := by omega
    subst hn1
    simp
  · have hn2 : 1 < n := by omega
    have hc : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) hn2
    have hpred : 2 ^ (Nat.clog 2 n - 1) < n :=
      Nat.pow_pred_clog_lt_self 2 hn2
    have hsplit : Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 := by omega
    rw [hsplit, pow_succ]
    omega

lemma pow_clog_two_mono {a b : ℕ} (hab : a ≤ b) :
    2 ^ Nat.clog 2 a ≤ 2 ^ Nat.clog 2 b := by
  exact Nat.pow_le_pow_right (by norm_num) (Nat.clog_mono_right 2 hab)

/-! ## Circuits for the variable-length bit tests -/

/-- The input wire carrying name bit `q`. -/
def vTypeNameWire (t : ℕ) (q : Fin (t + 3)) : BoolCircuit (vTypeInputBits t) :=
  .var (Fin.natAdd (vTypeLayerBits t) q)

/-- The input wire carrying name bit `q`, or the constant `false` when `q ≥ t + 3` (matching
`bitAt`, which is `0` out of range). -/
def vTypeNameWireNat (t q : ℕ) : BoolCircuit (vTypeInputBits t) :=
  if h : q < t + 3 then vTypeNameWire t ⟨q, h⟩ else .const false

lemma size_vTypeNameWireNat_le (t q : ℕ) :
    (vTypeNameWireNat t q).size ≤ 1 := by
  by_cases hq : q < t + 3 <;>
    simp [vTypeNameWireNat, hq, vTypeNameWire, BoolCircuit.size]

lemma depth_vTypeNameWireNat_le (t q : ℕ) :
    (vTypeNameWireNat t q).depth ≤ 0 := by
  by_cases hq : q < t + 3 <;>
    simp [vTypeNameWireNat, hq, vTypeNameWire, BoolCircuit.depth, BoolCircuit.depthIn]

lemma eval_vTypeNameWire (t : ℕ) (q : Fin (t + 3))
    (inputLayer : Fin ((t + 3) ^ 2)) (w : Fin (t + 3) → Bool) :
    (vTypeNameWire t q).eval (vTypeVertexEncodeParts t inputLayer w) = w q := by
  change (Fin.append (natToDeBruijnBits (vTypeLayerBits t) inputLayer.val) w)
      (Fin.natAdd (vTypeLayerBits t) q) = w q
  exact Fin.append_right _ _ _

@[simp] lemma vTypeVertexEncode_name (t : ℕ)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (q : Fin (t + 3)) :
    vTypeVertexEncode t v (Fin.natAdd (vTypeLayerBits t) q) = v.bits q := by
  change (Fin.append (natToDeBruijnBits (vTypeLayerBits t) v.layer.val) v.bits)
      (Fin.natAdd (vTypeLayerBits t) q) = v.bits q
  exact Fin.append_right _ _ _

@[simp] lemma vTypeVertexEncodeParts_name (t : ℕ)
    (layer : Fin ((t + 3) ^ 2)) (w : Fin (t + 3) → Bool) (q : Fin (t + 3)) :
    vTypeVertexEncodeParts t layer w (Fin.natAdd (vTypeLayerBits t) q) = w q := by
  change (Fin.append (natToDeBruijnBits (vTypeLayerBits t) layer.val) w)
      (Fin.natAdd (vTypeLayerBits t) q) = w q
  exact Fin.append_right _ _ _

@[simp] lemma vTypeVertexEncodeParts_nameVal (t : ℕ)
    (layer : Fin ((t + 3) ^ 2)) (w : Fin (t + 3) → Bool) (q : ℕ) (hq : q < t + 3) :
    vTypeVertexEncodeParts t layer w
        ⟨vTypeLayerBits t + q, Nat.add_lt_add_left hq (vTypeLayerBits t)⟩ = w ⟨q, hq⟩ := by
  have hidx :
      (⟨vTypeLayerBits t + q, Nat.add_lt_add_left hq (vTypeLayerBits t)⟩ :
        Fin (vTypeInputBits t)) = Fin.natAdd (vTypeLayerBits t) ⟨q, hq⟩ := by
    apply Fin.ext
    rfl
  rw [hidx, vTypeVertexEncodeParts_name]

@[simp] lemma vTypeVertexEncode_nameVal (t : ℕ)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (q : ℕ) (hq : q < t + 3) :
    vTypeVertexEncode t v ⟨vTypeLayerBits t + q,
      Nat.add_lt_add_left hq (vTypeLayerBits t)⟩ = v.bits ⟨q, hq⟩ := by
  have hidx :
      (⟨vTypeLayerBits t + q,
        Nat.add_lt_add_left hq (vTypeLayerBits t)⟩ : Fin (vTypeInputBits t)) =
        Fin.natAdd (vTypeLayerBits t) ⟨q, hq⟩ := by
    apply Fin.ext
    rfl
  rw [hidx, vTypeVertexEncode_name]

lemma eval_vTypeNameWireNat (t q : ℕ) (inputLayer : Fin ((t + 3) ^ 2))
    (w : Fin (t + 3) → Bool) :
    (vTypeNameWireNat t q).eval (vTypeVertexEncodeParts t inputLayer w) =
      decide (bitAt w q = 1) := by
  by_cases hq : q < t + 3
  · rw [vTypeNameWireNat, dite_eq_left hq]
    rw [eval_vTypeNameWire]
    simp [bitAt_of_lt w hq]
  · simp [vTypeNameWireNat, BoolCircuit.eval, bitAt, hq]

/-- The circuit testing that name bits `0, …, n - 1` all vanish. -/
def vTypePrefixZeroCircuit (t n : ℕ) (hn : n ≤ t + 3) :
    BoolCircuit (vTypeInputBits t) :=
  vTypeBalancedAndPadded (fun q : Fin n =>
    .not (vTypeNameWire t ⟨q.val, by omega⟩))

/-- The circuit testing that some name bit among `lo, …, lo + n - 1` is set. -/
def vTypeAnyCircuit (t lo n : ℕ) (hn : lo + n ≤ t + 3) :
    BoolCircuit (vTypeInputBits t) :=
  vTypeBalancedOrPadded (fun q : Fin n =>
    vTypeNameWire t ⟨lo + q.val, by omega⟩)

lemma size_vTypePrefixZeroCircuit_le (t n : ℕ) (hn : n ≤ t + 3) :
    (vTypePrefixZeroCircuit t n hn).size ≤
      3 * 2 ^ Nat.clog 2 n - 1 := by
  rw [vTypePrefixZeroCircuit]
  have hbound := size_vTypeBalancedAndPadded_le
    (fun q : Fin n => .not (vTypeNameWire t ⟨q.val, by omega⟩)) 2
    (by
      intro q
      simp [vTypeNameWire, BoolCircuit.size]) (by norm_num)
  simpa [Nat.mul_comm] using hbound

lemma depth_vTypePrefixZeroCircuit_le (t n : ℕ) (hn : n ≤ t + 3) :
    (vTypePrefixZeroCircuit t n hn).depth ≤ Nat.clog 2 n + 1 := by
  rw [vTypePrefixZeroCircuit]
  have hbound := depth_vTypeBalancedAndPadded_le
    (fun q : Fin n => .not (vTypeNameWire t ⟨q.val, by omega⟩)) 1
    (by
      intro q
      simp [vTypeNameWire, BoolCircuit.depth, BoolCircuit.depthIn])
  simpa [Nat.add_comm] using hbound

lemma size_vTypeAnyCircuit_le (t lo n : ℕ) (hn : lo + n ≤ t + 3) :
    (vTypeAnyCircuit t lo n hn).size ≤ 3 * 2 ^ Nat.clog 2 n := by
  rw [vTypeAnyCircuit]
  have hbound := size_vTypeBalancedOrPadded_le
    (fun q : Fin n => vTypeNameWire t ⟨lo + q.val, by omega⟩) 1
    (by
      intro q
      simp [vTypeNameWire, BoolCircuit.size]) (by norm_num)
  simpa [Nat.mul_comm] using hbound

lemma depth_vTypeAnyCircuit_le (t lo n : ℕ) (hn : lo + n ≤ t + 3) :
    (vTypeAnyCircuit t lo n hn).depth ≤ Nat.clog 2 n + 2 := by
  rw [vTypeAnyCircuit]
  have hbound := depth_vTypeBalancedOrPadded_le
    (fun q : Fin n => vTypeNameWire t ⟨lo + q.val, by omega⟩) 0
    (by
      intro q
      simp [vTypeNameWire, BoolCircuit.depth, BoolCircuit.depthIn])
  simpa using hbound

lemma eval_vTypePrefixZeroCircuit (t n : ℕ) (hn : n ≤ t + 3)
    (inputLayer : Fin ((t + 3) ^ 2)) (w : Fin (t + 3) → Bool) :
    (vTypePrefixZeroCircuit t n hn).eval
        (vTypeVertexEncodeParts t inputLayer w) =
      decide (∀ q : Fin n, w ⟨q.val, by omega⟩ = false) := by
  rw [vTypePrefixZeroCircuit, eval_vTypeBalancedAndPadded]
  simp only [BoolCircuit.eval, vTypeNameWire]
  have hprop :
      (∀ i : Fin n,
        (!(vTypeVertexEncodeParts t inputLayer w
          ⟨vTypeLayerBits t + i.val, by
            exact Nat.add_lt_add_left (lt_of_lt_of_le i.isLt hn) (vTypeLayerBits t)⟩)) = true) ↔
        (∀ i : Fin n, w ⟨i.val, by omega⟩ = false) := by
    constructor
    · intro hall i
      have hi := hall i
      have hqi : i.val < t + 3 := lt_of_lt_of_le i.isLt hn
      change (!(vTypeVertexEncodeParts t inputLayer w
        ⟨vTypeLayerBits t + i.val, Nat.add_lt_add_left hqi (vTypeLayerBits t)⟩)) = true at hi
      have henc := vTypeVertexEncodeParts_nameVal t inputLayer w i.val hqi
      rw [henc] at hi
      simpa using hi
    · intro hall i
      have hqi : i.val < t + 3 := lt_of_lt_of_le i.isLt hn
      change (!(vTypeVertexEncodeParts t inputLayer w
        ⟨vTypeLayerBits t + i.val, Nat.add_lt_add_left hqi (vTypeLayerBits t)⟩)) = true
      have henc := vTypeVertexEncodeParts_nameVal t inputLayer w i.val hqi
      rw [henc]
      simpa using hall i
  by_cases hA : ∀ i : Fin n,
      (!(vTypeVertexEncodeParts t inputLayer w
        ⟨vTypeLayerBits t + i.val,
          Nat.add_lt_add_left (lt_of_lt_of_le i.isLt hn) (vTypeLayerBits t)⟩)) = true
  · have hB := hprop.mp hA
    simp [hA, hB]
  · have hB : ¬ ∀ i : Fin n, w ⟨i.val, by omega⟩ = false := fun h => hA (hprop.mpr h)
    have hb : ∃ i : Fin n, w ⟨i.val, by omega⟩ = true := by
      by_contra hnone
      apply hB
      intro i
      by_cases hi : w ⟨i.val, by omega⟩ = false
      · exact hi
      · have ht : w ⟨i.val, by omega⟩ = true := by
          cases hw : w ⟨i.val, by omega⟩ <;> simp_all
        exact False.elim (hnone ⟨i, ht⟩)
    have hb' : ∃ i : Fin n,
        vTypeVertexEncodeParts t inputLayer w
            ⟨vTypeLayerBits t + i.val,
              Nat.add_lt_add_left (lt_of_lt_of_le i.isLt hn) (vTypeLayerBits t)⟩ = true := by
      obtain ⟨i, hi⟩ := hb
      refine ⟨i, ?_⟩
      have hqi : i.val < t + 3 := lt_of_lt_of_le i.isLt hn
      rw [vTypeVertexEncodeParts_nameVal t inputLayer w i.val hqi, hi]
    simp [hB, hb']

lemma eval_vTypeAnyCircuit (t lo n : ℕ) (hn : lo + n ≤ t + 3)
    (inputLayer : Fin ((t + 3) ^ 2)) (w : Fin (t + 3) → Bool) :
    (vTypeAnyCircuit t lo n hn).eval
        (vTypeVertexEncodeParts t inputLayer w) =
      decide (∃ q : Fin n, w ⟨lo + q.val, by omega⟩ = true) := by
  rw [vTypeAnyCircuit, eval_vTypeBalancedOrPadded]
  simp only [BoolCircuit.eval, vTypeNameWire]
  have hprop :
      (∃ i : Fin n,
        vTypeVertexEncodeParts t inputLayer w
          ⟨vTypeLayerBits t + (lo + i.val), by
            exact Nat.add_lt_add_left (by omega) (vTypeLayerBits t)⟩ = true) ↔
        (∃ i : Fin n, w ⟨lo + i.val, by omega⟩ = true) := by
    constructor
    · rintro ⟨i, hi⟩
      have hli : lo + i.val < t + 3 :=
        lt_of_lt_of_le (Nat.add_lt_add_left i.isLt lo) hn
      change vTypeVertexEncodeParts t inputLayer w
        ⟨vTypeLayerBits t + (lo + i.val), Nat.add_lt_add_left hli (vTypeLayerBits t)⟩ = true at hi
      have henc := vTypeVertexEncodeParts_nameVal t inputLayer w (lo + i.val) hli
      rw [henc] at hi
      exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have hli : lo + i.val < t + 3 :=
        lt_of_lt_of_le (Nat.add_lt_add_left i.isLt lo) hn
      change vTypeVertexEncodeParts t inputLayer w
        ⟨vTypeLayerBits t + (lo + i.val), Nat.add_lt_add_left hli (vTypeLayerBits t)⟩ = true
      have henc := vTypeVertexEncodeParts_nameVal t inputLayer w (lo + i.val) hli
      rw [henc]
      exact hi
  by_cases hA : ∃ i : Fin n,
      vTypeVertexEncodeParts t inputLayer w
        ⟨vTypeLayerBits t + (lo + i.val),
          Nat.add_lt_add_left (by omega) (vTypeLayerBits t)⟩ = true
  · have hB := hprop.mp hA
    simp [hA, hB]
  · have hB : ¬ ∃ i : Fin n, w ⟨lo + i.val, by omega⟩ = true := fun h => hA (hprop.mpr h)
    simp [hA, hB]

/-! ## The fixed-layer feature circuits -/

/-- The eleven circuits computing the features `featureOf t layer w` from the encoded vertex, for a
fixed layer (`eval_vTypeFeatureCircuits`); the layer bits of the input are not read. -/
def vTypeFeatureCircuits (t : ℕ) (layer : Fin ((t + 3) ^ 2)) :
    Fin vTypeFeatureCount → BoolCircuit (vTypeInputBits t) :=
  let i := layer.val / (t + 3)
  let i' := layer.val % (t + 3)
  let rootHigh := vTypeNameWire t ⟨t + 1, by omega⟩
  let rootTop := vTypeNameWire t ⟨t + 2, by omega⟩
  let rootBelow := .and (.not rootHigh) (.not rootTop)
  let rootAt :=
    .and (.and rootHigh (.not rootTop))
      (vTypePrefixZeroCircuit t (t + 1) (by omega))
  let nodeTau := vTypeNameWireNat t (t - i + 3)
  let nodeC0 := vTypeNameWireNat t (t - i + 1)
  let nodeC1 := vTypeNameWireNat t (t - i + 2)
  let blockBit := vTypeNameWire t ⟨i', by
    exact Nat.mod_lt _ (by omega)⟩
  let prefixZero := vTypePrefixZeroCircuit t i' (by
    have hm := Nat.mod_lt layer.val (show 0 < t + 3 by omega)
    omega)
  let check0 := vTypeNameWire t ⟨t, by omega⟩
  let check1 := vTypeNameWire t ⟨t + 1, by omega⟩
  let check2 := vTypeNameWire t ⟨t + 2, by omega⟩
  let checkActive :=
    vTypeOr rootTop
      (.and rootHigh (vTypeAnyCircuit t 1 t (by omega)))
  ![rootBelow, rootAt, nodeTau, nodeC0, nodeC1, blockBit, prefixZero,
    check0, check1, check2, checkActive]

lemma size_vTypeFeatureCircuits_le (t : ℕ)
    (layer : Fin ((t + 3) ^ 2)) (j : Fin vTypeFeatureCount) :
    (vTypeFeatureCircuits t layer j).size ≤
      3 * 2 ^ Nat.clog 2 (t + 3) + 10 := by
  let P := 2 ^ Nat.clog 2 (t + 3)
  have hP : 1 ≤ P := by
    dsimp [P]
    have hpos : 0 < 2 ^ Nat.clog 2 (t + 3) := by positivity
    omega
  have hroot :
      (vTypePrefixZeroCircuit t (t + 1) (by omega)).size ≤ 3 * P - 1 := by
    have h := size_vTypePrefixZeroCircuit_le t (t + 1) (by omega)
    have hp := pow_clog_two_mono (show t + 1 ≤ t + 3 by omega)
    dsimp [P]
    omega
  have hmod : layer.val % (t + 3) ≤ t + 3 := by
    have h := Nat.mod_lt layer.val (show 0 < t + 3 by omega)
    omega
  have hprefix :
      (vTypePrefixZeroCircuit t (layer.val % (t + 3)) (by
        have h := Nat.mod_lt layer.val (show 0 < t + 3 by omega)
        omega)).size ≤ 3 * P - 1 := by
    have h := size_vTypePrefixZeroCircuit_le t (layer.val % (t + 3)) (by
      have hm := Nat.mod_lt layer.val (show 0 < t + 3 by omega)
      omega)
    have hp := pow_clog_two_mono hmod
    dsimp [P]
    omega
  have hany :
      (vTypeAnyCircuit t 1 t (by omega)).size ≤ 3 * P := by
    have h := size_vTypeAnyCircuit_le t 1 t (by omega)
    have hp := pow_clog_two_mono (show t ≤ t + 3 by omega)
    dsimp [P]
    omega
  have hnodeTau := size_vTypeNameWireNat_le t
    (t - layer.val / (t + 3) + 3)
  have hnodeC0 := size_vTypeNameWireNat_le t
    (t - layer.val / (t + 3) + 1)
  have hnodeC1 := size_vTypeNameWireNat_le t
    (t - layer.val / (t + 3) + 2)
  fin_cases j <;>
    simp [vTypeFeatureCircuits, BoolCircuit.size,
      vTypeNameWire, vTypeOr] at * <;> omega

lemma depth_vTypeFeatureCircuits_le (t : ℕ)
    (layer : Fin ((t + 3) ^ 2)) (j : Fin vTypeFeatureCount) :
    (vTypeFeatureCircuits t layer j).depth ≤
      Nat.clog 2 (t + 3) + 6 := by
  let D := Nat.clog 2 (t + 3)
  have hroot :
      (vTypePrefixZeroCircuit t (t + 1) (by omega)).depth ≤ D + 1 := by
    have h := depth_vTypePrefixZeroCircuit_le t (t + 1) (by omega)
    have hc := Nat.clog_mono_right 2 (show t + 1 ≤ t + 3 by omega)
    dsimp [D]
    omega
  have hmod : layer.val % (t + 3) ≤ t + 3 := by
    have h := Nat.mod_lt layer.val (show 0 < t + 3 by omega)
    omega
  have hprefix :
      (vTypePrefixZeroCircuit t (layer.val % (t + 3)) (by
        have h := Nat.mod_lt layer.val (show 0 < t + 3 by omega)
        omega)).depth ≤ D + 1 := by
    have h := depth_vTypePrefixZeroCircuit_le t (layer.val % (t + 3)) (by
      have hm := Nat.mod_lt layer.val (show 0 < t + 3 by omega)
      omega)
    have hc := Nat.clog_mono_right 2 hmod
    dsimp [D]
    omega
  have hany :
      (vTypeAnyCircuit t 1 t (by omega)).depth ≤ D + 2 := by
    have h := depth_vTypeAnyCircuit_le t 1 t (by omega)
    have hc := Nat.clog_mono_right 2 (show t ≤ t + 3 by omega)
    dsimp [D]
    omega
  have hnodeTau := depth_vTypeNameWireNat_le t
    (t - layer.val / (t + 3) + 3)
  have hnodeC0 := depth_vTypeNameWireNat_le t
    (t - layer.val / (t + 3) + 1)
  have hnodeC1 := depth_vTypeNameWireNat_le t
    (t - layer.val / (t + 3) + 2)
  fin_cases j <;>
    simp [vTypeFeatureCircuits, BoolCircuit.depth, BoolCircuit.depthIn,
      vTypeNameWire, vTypeOr] at * <;> omega

lemma vTypeFeatures_ext {a b : VTypeFeatures}
    (h0 : a.rootBelow = b.rootBelow) (h1 : a.rootAt = b.rootAt)
    (h2 : a.nodeTau = b.nodeTau) (h3 : a.nodeC0 = b.nodeC0)
    (h4 : a.nodeC1 = b.nodeC1) (h5 : a.blockBit = b.blockBit)
    (h6 : a.prefixZero = b.prefixZero) (h7 : a.check0 = b.check0)
    (h8 : a.check1 = b.check1) (h9 : a.check2 = b.check2)
    (h10 : a.checkActive = b.checkActive) : a = b := by
  cases a
  cases b
  simp_all

lemma bitField_root_split (t : ℕ) (w : Fin (t + 3) → Bool) :
    bitField w 0 (t + 3) =
      bitField w 0 (t + 1) + 2 ^ (t + 1) * bitField w (t + 1) 2 := by
  simpa [Nat.zero_add, show (t + 1) + 2 = t + 3 by omega] using
    bitField_split w 0 (t + 1) 2

lemma bitField_root_two (t : ℕ) (w : Fin (t + 3) → Bool) :
    bitField w (t + 1) 2 =
      bitAt w (t + 1) + 2 * bitAt w (t + 2) := by
  rw [show (2 : ℕ) = 1 + 1 by omega, bitField_succ, bitField_succ]
  simp

lemma bitField_zero_iff (k len : ℕ) (w : Fin k → Bool) (hlen : len ≤ k) :
    bitField w 0 len = 0 ↔
      ∀ q : Fin len, w ⟨q.val, by omega⟩ = false := by
  revert hlen
  induction len with
  | zero => intro; simp
  | succ n ih =>
      intro hlen
      constructor
      · intro h q
        have ht := testBit_bitField w 0 (n + 1) q.val q.isLt
        rw [h] at ht
        have hb : bitAt w q.val = 0 := by
          have hdec : decide (bitAt w q.val = 1) = false := by simpa using ht
          have hle := bitAt_le_one w q.val
          have hne : ¬bitAt w q.val = 1 := by simpa using hdec
          omega
        have hne : w ⟨q.val, by omega⟩ ≠ true := by
          intro htrue
          have hone : bitAt w q.val = 1 :=
            (bitAt_eq_one_iff w (by omega)).mpr htrue
          omega
        cases hw : w ⟨q.val, by omega⟩ <;> simp_all
      · intro hall
        rw [bitField_succ]
        have hlow : bitField w 0 n = 0 :=
          (ih (by omega)).mpr (fun q => hall ⟨q.val, by omega⟩)
        have hlast : bitAt w n = 0 := by
          have h := hall ⟨n, by omega⟩
          rw [bitAt_of_lt w (by omega)]
          simp [h]
        simp [hlow, hlast]

lemma rootPos_zero_iff (t : ℕ) (w : Fin (t + 3) → Bool) :
    rootPos t w = 0 ↔
      bitAt w (t + 1) = 0 ∧ bitAt w (t + 2) = 0 := by
  have hsplit := bitField_root_split t w
  have hupper := bitField_lt w (t + 1) 2
  have hlow := bitField_lt w 0 (t + 1)
  have htwo := bitField_root_two t w
  have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
  have hp : 0 < 2 ^ t := by positivity
  have hb1 : bitAt w (t + 1) = 0 ∨ bitAt w (t + 1) = 1 := by
    have h := bitAt_le_one w (t + 1)
    omega
  have hb2 : bitAt w (t + 2) = 0 ∨ bitAt w (t + 2) = 1 := by
    have h := bitAt_le_one w (t + 2)
    omega
  unfold rootPos
  rcases hb1 with hb1 | hb1 <;> rcases hb2 with hb2 | hb2
  all_goals simp [hb1, hb2] at htwo
  all_goals simp [hpow, htwo] at hsplit
  · have hlt : bitField w 0 (t + 3) < 2 ^ (t + 1) := by
      omega
    simp [hb1, hb2, hlt]
  · have hnlt : ¬bitField w 0 (t + 3) < 2 ^ (t + 1) := by
      omega
    have hneq : bitField w 0 (t + 3) ≠ 2 ^ (t + 1) := by
      omega
    simp [hb1, hb2, hnlt, hneq]
  · have hnlt : ¬bitField w 0 (t + 3) < 2 ^ (t + 1) := by
      omega
    by_cases heq : bitField w 0 (t + 3) = 2 ^ (t + 1) <;>
      simp [hb1, hb2, hnlt, heq]
  · have hnlt : ¬bitField w 0 (t + 3) < 2 ^ (t + 1) := by
      omega
    have hneq : bitField w 0 (t + 3) ≠ 2 ^ (t + 1) := by
      omega
    simp [hb1, hb2, hnlt, hneq]

lemma rootPos_one_iff (t : ℕ) (w : Fin (t + 3) → Bool) :
    rootPos t w = 1 ↔
      bitAt w (t + 1) = 1 ∧ bitAt w (t + 2) = 0 ∧
        bitField w 0 (t + 1) = 0 := by
  have hsplit := bitField_root_split t w
  have hupper := bitField_lt w (t + 1) 2
  have hlow := bitField_lt w 0 (t + 1)
  have htwo := bitField_root_two t w
  have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
  have hp : 0 < 2 ^ t := by positivity
  have hb1 : bitAt w (t + 1) = 0 ∨ bitAt w (t + 1) = 1 := by
    have h := bitAt_le_one w (t + 1)
    omega
  have hb2 : bitAt w (t + 2) = 0 ∨ bitAt w (t + 2) = 1 := by
    have h := bitAt_le_one w (t + 2)
    omega
  unfold rootPos
  rcases hb1 with hb1 | hb1 <;> rcases hb2 with hb2 | hb2
  all_goals simp [hb1, hb2] at htwo
  all_goals simp [hpow, htwo] at hsplit
  · have hlt : bitField w 0 (t + 3) < 2 ^ (t + 1) := by
      omega
    simp [hb1, hb2, hlt]
  · have hnlt : ¬bitField w 0 (t + 3) < 2 ^ (t + 1) := by
      omega
    have hneq : bitField w 0 (t + 3) ≠ 2 ^ (t + 1) := by
      omega
    simp [hb1, hb2, hnlt, hneq]
  · by_cases hzero : bitField w 0 (t + 1) = 0
    · have heq : bitField w 0 (t + 3) = 2 ^ (t + 1) := by omega
      simp [hb1, hb2, hzero, heq]
    · have hneq : bitField w 0 (t + 3) ≠ 2 ^ (t + 1) := by omega
      have hnlt : ¬bitField w 0 (t + 3) < 2 ^ (t + 1) := by omega
      simp [hb1, hb2, hzero, hneq, hnlt]
  · have hnlt : ¬bitField w 0 (t + 3) < 2 ^ (t + 1) := by
      omega
    have hneq : bitField w 0 (t + 3) ≠ 2 ^ (t + 1) := by
      omega
    simp [hb1, hb2, hnlt, hneq]

lemma bitField_zero_iff_at (k lo len : ℕ) (w : Fin k → Bool)
    (hlen : lo + len ≤ k) :
    bitField w lo len = 0 ↔
      ∀ q : Fin len, w ⟨lo + q.val, by omega⟩ = false := by
  revert hlen
  induction len with
  | zero => intro; simp
  | succ n ih =>
      intro hlen
      constructor
      · intro h q
        have ht := testBit_bitField w lo (n + 1) q.val q.isLt
        rw [h] at ht
        have hdec : decide (bitAt w (lo + q.val) = 1) = false := by simpa using ht
        have hne : ¬bitAt w (lo + q.val) = 1 := by simpa using hdec
        have hbit : bitAt w (lo + q.val) = 0 := by
          have hle := bitAt_le_one w (lo + q.val)
          omega
        have hfalse : w ⟨lo + q.val, by omega⟩ ≠ true := by
          intro htrue
          have hone : bitAt w (lo + q.val) = 1 :=
            (bitAt_eq_one_iff w (by omega)).mpr htrue
          omega
        cases hw : w ⟨lo + q.val, by omega⟩ <;> simp_all
      · intro hall
        rw [bitField_succ]
        have hlow : bitField w lo n = 0 :=
          (ih (by omega)).mpr (fun q => hall ⟨q.val, by omega⟩)
        have hlast : bitAt w (lo + n) = 0 := by
          have h := hall ⟨n, by omega⟩
          rw [bitAt_of_lt w (by omega)]
          simp [h]
        simp [hlow, hlast]

lemma checkActive_iff (t : ℕ) (w : Fin (t + 3) → Bool) :
    2 ^ (t + 1) + 2 ≤ bitField w 0 (t + 3) ↔
      bitAt w (t + 2) = 1 ∨
        (bitAt w (t + 1) = 1 ∧
          ∃ q : Fin t, w ⟨1 + q.val, by omega⟩ = true) := by
  have hsplit := bitField_root_split t w
  have htwo := bitField_root_two t w
  have hlow := bitField_split w 0 1 t
  have hlow' : bitField w 0 (t + 1) =
      bitAt w 0 + 2 * bitField w 1 t := by
    simpa [bitField_one, pow_one, Nat.zero_add, Nat.add_comm] using hlow
  have hupper := bitField_lt w (t + 1) 2
  have hmid := bitField_lt w 1 t
  have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
  have hp : 0 < 2 ^ t := by positivity
  have htop : 2 ≤ 2 ^ (t + 1) := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (t + 1) := by
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hb0 : bitAt w 0 = 0 ∨ bitAt w 0 = 1 := by
    have h := bitAt_le_one w 0
    omega
  have hb1 : bitAt w (t + 1) = 0 ∨ bitAt w (t + 1) = 1 := by
    have h := bitAt_le_one w (t + 1)
    omega
  have hb2 : bitAt w (t + 2) = 0 ∨ bitAt w (t + 2) = 1 := by
    have h := bitAt_le_one w (t + 2)
    omega
  have hmid_zero : bitField w 1 t = 0 ↔
      ¬ ∃ q : Fin t, w ⟨1 + q.val, by omega⟩ = true := by
    rw [bitField_zero_iff_at (t + 3) 1 t w (by omega)]
    constructor
    · intro hall hex
      obtain ⟨q, hq⟩ := hex
      simp [hall q] at hq
    · intro h q
      by_contra hq
      apply h
      exact ⟨q, by
        cases hw : w ⟨1 + q.val, by omega⟩ <;> simp_all⟩
  have hmid_exists :
      (∃ q : Fin t, w ⟨1 + q.val, by omega⟩ = true) ↔
        bitField w 1 t ≠ 0 := by
    constructor
    · intro hex hzero
      exact (hmid_zero.mp hzero) hex
    · intro hne
      by_contra hnot
      exact hne (hmid_zero.mpr hnot)
  rcases hb0 with hb0 | hb0 <;> rcases hb1 with hb1 | hb1 <;>
    rcases hb2 with hb2 | hb2
  all_goals simp [hb1, hb2] at htwo
  all_goals rw [hlow', htwo, hpow] at hsplit
  all_goals simp [hb0, hb1, hb2, hmid_exists] at * ; omega

lemma eval_vTypeFeatureCircuits (t : ℕ)
    (layer : Fin ((t + 3) ^ 2))
    (inputLayer : Fin ((t + 3) ^ 2))
    (w : Fin (t + 3) → Bool) :
      featuresFromVector
        (fun j => (vTypeFeatureCircuits t layer j).eval
          (vTypeVertexEncodeParts t inputLayer w)) =
      featureOf t layer.val w := by
  have hwire (q : Fin (t + 3)) :
      w q = decide (bitAt w q.val = 1) := by
    have hi : (bitAt w q.val = 1) ↔ w q = true := bitAt_eq_one_iff w q.isLt
    cases hw : w q <;> simp [hw, hi]
  apply vTypeFeatures_ext
  · simp [featuresFromVector, vTypeFeatureCircuits, BoolCircuit.eval,
      eval_vTypeNameWire, featureOf, rootPos_zero_iff, bitAt_of_lt]
  · have hzero := bitField_zero_iff (t + 3) (t + 1) w (by omega)
    simp [featuresFromVector, vTypeFeatureCircuits, BoolCircuit.eval,
      eval_vTypeNameWire, eval_vTypePrefixZeroCircuit, rootPos_one_iff,
      hzero, featureOf, bitAt_of_lt, Bool.and_assoc]
  · simp [featuresFromVector, vTypeFeatureCircuits, BoolCircuit.eval,
      eval_vTypeNameWireNat, featureOf, bitAt_of_lt]
  · simp [featuresFromVector, vTypeFeatureCircuits, BoolCircuit.eval,
      eval_vTypeNameWireNat, featureOf, bitAt_of_lt]
  · simp [featuresFromVector, vTypeFeatureCircuits, BoolCircuit.eval,
      eval_vTypeNameWireNat, featureOf, bitAt_of_lt]
  · have hm : layer.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega)
    simpa [featuresFromVector, vTypeFeatureCircuits, BoolCircuit.eval,
      eval_vTypeNameWire, featureOf] using hwire ⟨layer.val % (t + 3), hm⟩
  · have hzero := bitField_zero_iff (t + 3) (layer.val % (t + 3)) w (by
      have hm := Nat.mod_lt layer.val (show 0 < t + 3 by omega)
      omega)
    simp [featuresFromVector, vTypeFeatureCircuits, BoolCircuit.eval,
      eval_vTypeNameWire, eval_vTypePrefixZeroCircuit, featureOf, hzero]
  · have ht : t < t + 3 := by omega
    simpa [featuresFromVector, vTypeFeatureCircuits, BoolCircuit.eval,
      eval_vTypeNameWire, featureOf] using hwire ⟨t, ht⟩
  · have ht : t + 1 < t + 3 := by omega
    simpa [featuresFromVector, vTypeFeatureCircuits, BoolCircuit.eval,
      eval_vTypeNameWire, featureOf] using hwire ⟨t + 1, ht⟩
  · have ht : t + 2 < t + 3 := by omega
    simpa [featuresFromVector, vTypeFeatureCircuits, BoolCircuit.eval,
      eval_vTypeNameWire, featureOf] using hwire ⟨t + 2, ht⟩
  · have hcheck := checkActive_iff t w
    simp [featuresFromVector, vTypeFeatureCircuits, BoolCircuit.eval,
      vTypeOr, eval_vTypeNameWire, eval_vTypeAnyCircuit, featureOf,
      hcheck, bitAt_of_lt]

/-! ## Fixed-layer branches and guarded selection -/

/-- Substitutes the circuit `s i` for each input variable `i` of a circuit (under a `letIn`, the
bound variable is kept and the substituted circuits are shifted). -/
def vTypeSubstitute {n m : ℕ} (s : Fin n → BoolCircuit m) :
    BoolCircuit n → BoolCircuit m
  | .var i => s i
  | .const b => .const b
  | .not a => .not (vTypeSubstitute s a)
  | .and a b => .and (vTypeSubstitute s a) (vTypeSubstitute s b)
  | .letIn e b =>
      let s' : Fin (n + 1) → BoolCircuit (m + 1) :=
        Fin.lastCases (.var (Fin.last m))
          (fun i => BoolCircuit.mapVar Fin.castSucc (s i))
      .letIn (vTypeSubstitute s e) (vTypeSubstitute s' b)

lemma eval_vTypeSubstitute {n m : ℕ} (s : Fin n → BoolCircuit m)
    (C : BoolCircuit n) (x : Fin m → Bool) :
    (vTypeSubstitute s C).eval x = C.eval (fun i => (s i).eval x) := by
  induction C generalizing m with
  | var i => rfl
  | const b => rfl
  | not a ih => simp [vTypeSubstitute, BoolCircuit.eval, ih]
  | and a b iha ihb => simp [vTypeSubstitute, BoolCircuit.eval, iha, ihb]
  | letIn e b ihe ihb =>
      let s' : Fin (_ + 1) → BoolCircuit (_ + 1) :=
        Fin.lastCases (.var (Fin.last _))
          (fun i => BoolCircuit.mapVar Fin.castSucc (s i))
      simp only [vTypeSubstitute, BoolCircuit.eval]
      rw [ihb]
      have he : (vTypeSubstitute s e).eval x = e.eval (fun i => (s i).eval x) :=
        ihe s x
      congr 1
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [BoolCircuit.eval, he]
      · intro j
        simp [BoolCircuit.eval_mapVar]

lemma size_vTypeSubstitute_le {n m : ℕ} (σ : Fin n → BoolCircuit m)
    (C : BoolCircuit n) (S : ℕ) (hS : 1 ≤ S)
    (hσ : ∀ i, (σ i).size ≤ S) :
    (vTypeSubstitute σ C).size ≤ C.size * S := by
  induction C generalizing m with
  | var i =>
      simpa [vTypeSubstitute, BoolCircuit.size] using hσ i
  | const b =>
      simp [vTypeSubstitute, BoolCircuit.size]
      omega
  | not a ih =>
      have ha := ih σ hσ
      simp only [vTypeSubstitute, BoolCircuit.size]
      have hstep : (vTypeSubstitute σ a).size + 1 ≤ a.size * S + 1 :=
        Nat.add_le_add_right ha 1
      have halg : a.size * S + 1 ≤ (a.size + 1) * S := by
        rw [Nat.add_mul]
        omega
      exact hstep.trans halg
  | and a b iha ihb =>
      have ha := iha σ hσ
      have hb := ihb σ hσ
      simp only [vTypeSubstitute, BoolCircuit.size]
      have hstep :
          (vTypeSubstitute σ a).size + (vTypeSubstitute σ b).size + 1 ≤
            a.size * S + b.size * S + 1 := by omega
      have halg : a.size * S + b.size * S + 1 ≤
          (a.size + b.size + 1) * S := by
        rw [Nat.add_mul, Nat.add_mul]
        omega
      exact hstep.trans halg
  | letIn e b ihe ihb =>
      let σ' : Fin (_ + 1) → BoolCircuit (m + 1) :=
        Fin.lastCases (.var (Fin.last m))
          (fun i => BoolCircuit.mapVar Fin.castSucc (σ i))
      have he := ihe σ hσ
      have hσ' : ∀ i, (σ' i).size ≤ S := by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · simp [σ', BoolCircuit.size]
          omega
        · intro j
          simp [σ']
          exact hσ j
      have hb := ihb σ' hσ'
      simp only [vTypeSubstitute, BoolCircuit.size]
      have hstep :
          (vTypeSubstitute σ e).size + (vTypeSubstitute σ' b).size ≤
            e.size * S + b.size * S := by omega
      have halg : e.size * S + b.size * S = (e.size + b.size) * S := by
        rw [Nat.add_mul]
      exact hstep.trans_eq halg

lemma depthIn_vTypeSubstitute_le {n m : ℕ} (σ : Fin n → BoolCircuit m)
    (C : BoolCircuit n) (x : Fin n → ℕ) (y : Fin m → ℕ)
    (hσ : ∀ i, (σ i).depthIn y ≤ x i) :
    (vTypeSubstitute σ C).depthIn y ≤ C.depthIn x := by
  induction C generalizing m with
  | var i => exact hσ i
  | const b => simp [vTypeSubstitute, BoolCircuit.depthIn]
  | not a ih =>
      have ha := ih σ x y hσ
      simp only [vTypeSubstitute, BoolCircuit.depthIn]
      omega
  | and a b iha ihb =>
      have ha := iha σ x y hσ
      have hb := ihb σ x y hσ
      simp only [vTypeSubstitute, BoolCircuit.depthIn]
      omega
  | letIn e b ihe ihb =>
      let σ' : Fin (_ + 1) → BoolCircuit (m + 1) :=
        Fin.lastCases (.var (Fin.last m))
          (fun i => BoolCircuit.mapVar Fin.castSucc (σ i))
      let y' : Fin (m + 1) → ℕ :=
        Fin.snoc y ((vTypeSubstitute σ e).depthIn y)
      let x' : Fin (_ + 1) → ℕ := Fin.snoc x (e.depthIn x)
      have he := ihe σ x y hσ
      have hσ' : ∀ i, (σ' i).depthIn y' ≤ x' i := by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · simp [σ', y', x', BoolCircuit.depthIn]
          exact he
        · intro j
          simp [σ', y', x', BoolCircuit.depthIn_mapVar]
          exact hσ j
      have hb := ihb σ' x' y' hσ'
      simpa [vTypeSubstitute, y', x', BoolCircuit.depthIn] using hb

/-- The circuit testing that the layer bits of the input encode the layer number `layer`. -/
def vTypeLayerGuard (t : ℕ) (layer : Fin ((t + 3) ^ 2)) :
    BoolCircuit (vTypeInputBits t) :=
  BoolCircuit.ofFunOn (vTypeInputBits t)
    (fun q : Fin (vTypeLayerBits t) => Fin.castAdd (t + 3) q)
    (fun b => bitField b 0 (vTypeLayerBits t) = layer.val)

lemma size_vTypeLayerGuard_le (t : ℕ) (layer : Fin ((t + 3) ^ 2)) :
    (vTypeLayerGuard t layer).size ≤ 10 * 2 ^ vTypeLayerBits t := by
  simpa [vTypeLayerGuard] using
    (BoolCircuit.size_ofFunOn_le
      (fun q : Fin (vTypeLayerBits t) => Fin.castAdd (t + 3) q)
      (fun b => bitField b 0 (vTypeLayerBits t) = layer.val))

lemma depth_vTypeLayerGuard_le (t : ℕ) (layer : Fin ((t + 3) ^ 2)) :
    (vTypeLayerGuard t layer).depth ≤ 4 * vTypeLayerBits t + 1 := by
  simpa [vTypeLayerGuard] using
    (BoolCircuit.depth_ofFunOn_le
      (fun q : Fin (vTypeLayerBits t) => Fin.castAdd (t + 3) q)
      (fun b => bitField b 0 (vTypeLayerBits t) = layer.val))

lemma eval_vTypeLayerGuard (t : ℕ)
    (layer : Fin ((t + 3) ^ 2))
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    (vTypeLayerGuard t layer).eval (vTypeVertexEncode t v) =
      decide (v.layer = layer) := by
  have hv : v.layer.val < 2 ^ vTypeLayerBits t :=
    lt_of_lt_of_le v.layer.isLt (vTypeLayerFits t)
  have hfield := bitField_natToDeBruijnBits_full
    (vTypeLayerBits t) v.layer.val hv
  have hbits :
      (fun q : Fin (vTypeLayerBits t) =>
        vTypeVertexEncode t v (Fin.castAdd (t + 3) q)) =
        natToDeBruijnBits (vTypeLayerBits t) v.layer.val := by
    funext q
    change (Fin.append (natToDeBruijnBits (vTypeLayerBits t) v.layer.val) v.bits)
        (Fin.castAdd (t + 3) q) = natToDeBruijnBits (vTypeLayerBits t) v.layer.val q
    exact Fin.append_left _ _ _
  have hbits' :
      vTypeVertexEncode t v ∘ (fun q : Fin (vTypeLayerBits t) => Fin.castAdd (t + 3) q) =
        natToDeBruijnBits (vTypeLayerBits t) v.layer.val := by
    funext q
    exact congrFun hbits q
  simp only [vTypeLayerGuard, BoolCircuit.eval_ofFunOn]
  rw [hbits', hfield]
  congr 1
  apply propext
  constructor
  · intro h
    exact Fin.ext h
  · intro h
    exact congrArg Fin.val h

/-- Output bit `r` of the vertex type at the fixed layer `layer`: the truth table of the bit as a
function of the eleven features, with the feature circuits substituted for its inputs. -/
def vTypeLayerBranch (t : ℕ) (layer : Fin ((t + 3) ^ 2))
    (r : Fin vTypeOutputBits) : BoolCircuit (vTypeInputBits t) :=
    vTypeSubstitute (vTypeFeatureCircuits t layer)
    (BoolCircuit.ofFun vTypeFeatureCount
      (fun z => vTypeEncode (featureVType t layer.val (featuresFromVector z)) r))

lemma depthIn_ofFun_le : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (D : ℕ),
    (BoolCircuit.ofFun n f).depthIn (fun _ => D) ≤ D + 4 * n + 1
  | 0, f, D => by
      simp [BoolCircuit.ofFun, BoolCircuit.depthIn]
  | n + 1, f, D => by
      have h0 := depthIn_ofFun_le n (fun y => f (Fin.snoc y false)) D
      have h1 := depthIn_ofFun_le n (fun y => f (Fin.snoc y true)) D
      have hc : ((fun _ : Fin (n + 1) => D) ∘ (Fin.castSucc : Fin n → Fin (n + 1))) =
          fun _ : Fin n => D := rfl
      simp only [BoolCircuit.ofFun, BoolCircuit.depthIn, BoolCircuit.depthIn_mapVar, hc] at h0 h1 ⊢
      omega

lemma eval_vTypeLayerBranch (t : ℕ)
    (layer : Fin ((t + 3) ^ 2)) (r : Fin vTypeOutputBits)
    (inputLayer : Fin ((t + 3) ^ 2)) (w : Fin (t + 3) → Bool) :
    (vTypeLayerBranch t layer r).eval (vTypeVertexEncodeParts t inputLayer w) =
      vTypeEncode (vTypeOf (t := t) (layer, w)) r := by
  rw [vTypeLayerBranch, eval_vTypeSubstitute, BoolCircuit.eval_ofFun]
  rw [show featuresFromVector
      (fun j => (vTypeFeatureCircuits t layer j).eval
        (vTypeVertexEncodeParts t inputLayer w)) = featureOf t layer.val w by
        exact eval_vTypeFeatureCircuits t layer inputLayer w]
  exact congrArg (fun a => vTypeEncode a r) (featureVType_featureOf t (layer, w))

lemma size_vTypeLayerBranch_le (t : ℕ)
    (layer : Fin ((t + 3) ^ 2)) (r : Fin vTypeOutputBits) :
    (vTypeLayerBranch t layer r).size ≤
      (10 * 2 ^ vTypeFeatureCount) *
        (3 * 2 ^ Nat.clog 2 (t + 3) + 10) := by
  let S := 3 * 2 ^ Nat.clog 2 (t + 3) + 10
  have hS : 1 ≤ S := by
    dsimp [S]
    have hpos : 0 < 2 ^ Nat.clog 2 (t + 3) := by positivity
    omega
  have hfeatures : ∀ i, (vTypeFeatureCircuits t layer i).size ≤ S := by
    intro i
    exact size_vTypeFeatureCircuits_le t layer i
  have hsub := size_vTypeSubstitute_le
    (vTypeFeatureCircuits t layer)
    (BoolCircuit.ofFun vTypeFeatureCount
      (fun z => vTypeEncode (featureVType t layer.val (featuresFromVector z)) r))
    S hS hfeatures
  have hfun := BoolCircuit.size_ofFun_le vTypeFeatureCount
    (fun z => vTypeEncode (featureVType t layer.val (featuresFromVector z)) r)
  change (vTypeSubstitute (vTypeFeatureCircuits t layer)
      (BoolCircuit.ofFun vTypeFeatureCount
        (fun z => vTypeEncode (featureVType t layer.val (featuresFromVector z)) r))).size ≤ _
  have hmul := Nat.mul_le_mul_right S hfun
  dsimp [S] at hsub hmul ⊢
  exact hsub.trans hmul

lemma depth_vTypeLayerBranch_le (t : ℕ)
    (layer : Fin ((t + 3) ^ 2)) (r : Fin vTypeOutputBits) :
    (vTypeLayerBranch t layer r).depth ≤
      Nat.clog 2 (t + 3) + 6 + 4 * vTypeFeatureCount + 1 := by
  let D := Nat.clog 2 (t + 3) + 6
  let y : Fin (vTypeInputBits t) → ℕ := fun _ => 0
  let x : Fin vTypeFeatureCount → ℕ := fun _ => D
  have hD : ∀ i, (vTypeFeatureCircuits t layer i).depthIn y ≤ x i := by
    intro i
    have h := depth_vTypeFeatureCircuits_le t layer i
    simpa [BoolCircuit.depth, y, x] using h
  have hsub := depthIn_vTypeSubstitute_le
    (vTypeFeatureCircuits t layer)
    (BoolCircuit.ofFun vTypeFeatureCount
      (fun z => vTypeEncode (featureVType t layer.val (featuresFromVector z)) r))
    x y hD
  have hfun := depthIn_ofFun_le vTypeFeatureCount
    (fun z => vTypeEncode (featureVType t layer.val (featuresFromVector z)) r) D
  change (vTypeSubstitute (vTypeFeatureCircuits t layer)
      (BoolCircuit.ofFun vTypeFeatureCount
        (fun z => vTypeEncode (featureVType t layer.val (featuresFromVector z)) r))).depthIn y ≤ _
  have hbound := hsub.trans hfun
  dsimp [D, y, x] at hbound ⊢
  exact hbound

/-- The term for layer `layer` of output bit `r`: the layer guard conjoined with the fixed-layer
branch. -/
def vTypeLayerTerm (t : ℕ) (layer : Fin ((t + 3) ^ 2))
    (r : Fin vTypeOutputBits) : BoolCircuit (vTypeInputBits t) :=
  .and (vTypeLayerGuard t layer) (vTypeLayerBranch t layer r)

lemma size_vTypeLayerTerm_le (t : ℕ)
    (layer : Fin ((t + 3) ^ 2)) (r : Fin vTypeOutputBits) :
    (vTypeLayerTerm t layer r).size ≤
      10 * 2 ^ vTypeLayerBits t +
        (10 * 2 ^ vTypeFeatureCount) *
          (3 * 2 ^ Nat.clog 2 (t + 3) + 10) + 1 := by
  have hguard := size_vTypeLayerGuard_le t layer
  have hbranch := size_vTypeLayerBranch_le t layer r
  simp only [vTypeLayerTerm, BoolCircuit.size]
  omega

lemma depth_vTypeLayerTerm_le (t : ℕ)
    (layer : Fin ((t + 3) ^ 2)) (r : Fin vTypeOutputBits) :
    (vTypeLayerTerm t layer r).depth ≤
      (4 * vTypeLayerBits t + 1) +
        (Nat.clog 2 (t + 3) + 6 + 4 * vTypeFeatureCount + 1) + 1 := by
  have hguard := depth_vTypeLayerGuard_le t layer
  have hbranch := depth_vTypeLayerBranch_le t layer r
  simp [BoolCircuit.depth] at hguard hbranch
  simp only [vTypeLayerTerm, BoolCircuit.depth, BoolCircuit.depthIn]
  omega

/-- Output bit `r` of the vertex-type circuit: the disjunction over all `(t+3)²` layers of
`vTypeLayerTerm`. -/
def vTypeOutputBit (t : ℕ) (r : Fin vTypeOutputBits) :
    BoolCircuit (vTypeInputBits t) :=
  vTypeBalancedOrPadded (fun layer : Fin ((t + 3) ^ 2) => vTypeLayerTerm t layer r)

lemma size_vTypeOutputBit_le (t : ℕ) (r : Fin vTypeOutputBits) :
    (vTypeOutputBit t r).size ≤
      2 ^ Nat.clog 2 ((t + 3) ^ 2) *
        (10 * 2 ^ vTypeLayerBits t +
          (10 * 2 ^ vTypeFeatureCount) *
            (3 * 2 ^ Nat.clog 2 (t + 3) + 10) + 3) := by
  let S := 10 * 2 ^ vTypeLayerBits t +
    (10 * 2 ^ vTypeFeatureCount) *
      (3 * 2 ^ Nat.clog 2 (t + 3) + 10) + 1
  have hS : 1 ≤ S := by
    dsimp [S]
    omega
  have hterm : ∀ layer : Fin ((t + 3) ^ 2),
      (vTypeLayerTerm t layer r).size ≤ S := by
    intro layer
    exact size_vTypeLayerTerm_le t layer r
  rw [vTypeOutputBit]
  have h := size_vTypeBalancedOrPadded_le
    (fun layer : Fin ((t + 3) ^ 2) => vTypeLayerTerm t layer r) S hterm hS
  dsimp [S] at h ⊢
  simpa [Nat.add_assoc] using h

/-- Each output bit of the vertex-type circuit has size `O(t⁴)`, with the explicit constants
below. -/
lemma size_vTypeOutputBit_poly_le (t : ℕ) (r : Fin vTypeOutputBits) :
    (vTypeOutputBit t r).size ≤
      2 * (t + 3) ^ 2 *
        (20 * (t + 3) ^ 2 +
          (10 * 2 ^ vTypeFeatureCount) * (6 * (t + 3) + 10) + 3) := by
  have h := size_vTypeOutputBit_le t r
  have hlayer : 2 ^ vTypeLayerBits t ≤ 2 * (t + 3) ^ 2 := by
    exact pow_clog_two_le (by positivity)
  have hname : 2 ^ Nat.clog 2 (t + 3) ≤ 2 * (t + 3) := by
    exact pow_clog_two_le (by omega)
  have hlayers : 2 ^ Nat.clog 2 ((t + 3) ^ 2) ≤ 2 * (t + 3) ^ 2 := by
    exact pow_clog_two_le (by positivity)
  have hinner :
      10 * 2 ^ vTypeLayerBits t +
          (10 * 2 ^ vTypeFeatureCount) *
            (3 * 2 ^ Nat.clog 2 (t + 3) + 10) + 3 ≤
        20 * (t + 3) ^ 2 +
          (10 * 2 ^ vTypeFeatureCount) * (6 * (t + 3) + 10) + 3 := by
    have hA : 10 * 2 ^ vTypeLayerBits t ≤ 20 * (t + 3) ^ 2 := by
      omega
    have hB : 3 * 2 ^ Nat.clog 2 (t + 3) + 10 ≤ 6 * (t + 3) + 10 := by
      omega
    have hC := Nat.mul_le_mul_left (10 * 2 ^ vTypeFeatureCount) hB
    exact add_le_add (add_le_add hA hC) (le_refl 3)
  exact h.trans (Nat.mul_le_mul hlayers hinner)

/-- The depth bound for each output bit of the vertex-type circuit: `O(log t)`. -/
lemma depth_vTypeOutputBit_le (t : ℕ) (r : Fin vTypeOutputBits) :
    (vTypeOutputBit t r).depth ≤
      (4 * vTypeLayerBits t + 1) +
        (Nat.clog 2 (t + 3) + 6 + 4 * vTypeFeatureCount + 1) +
        Nat.clog 2 ((t + 3) ^ 2) + 3 := by
  let D := (4 * vTypeLayerBits t + 1) +
    (Nat.clog 2 (t + 3) + 6 + 4 * vTypeFeatureCount + 1) + 1
  have hterm : ∀ layer : Fin ((t + 3) ^ 2),
      (vTypeLayerTerm t layer r).depth ≤ D := by
    intro layer
    exact depth_vTypeLayerTerm_le t layer r
  rw [vTypeOutputBit]
  have h := depth_vTypeBalancedOrPadded_le
    (fun layer : Fin ((t + 3) ^ 2) => vTypeLayerTerm t layer r) D hterm
  dsimp [D] at h ⊢
  convert h using 1 ; omega

lemma eval_vTypeOutputBit (t : ℕ) (r : Fin vTypeOutputBits)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    (vTypeOutputBit t r).eval (vTypeVertexEncode t v) =
      vTypeEncode (vTypeOf t v) r := by
  rcases v with ⟨layer, w⟩
  rw [vTypeOutputBit, eval_vTypeBalancedOrPadded]
  simp only [vTypeLayerTerm, BoolCircuit.eval]
  have hguard (layer' : Fin ((t + 3) ^ 2)) :
      (vTypeLayerGuard t layer').eval (vTypeVertexEncode t (layer, w)) =
        decide (layer = layer') :=
    eval_vTypeLayerGuard t layer' (layer, w)
  have hbranch (layer' : Fin ((t + 3) ^ 2)) :
      (vTypeLayerBranch t layer' r).eval (vTypeVertexEncode t (layer, w)) =
        vTypeEncode (vTypeOf t (layer', w)) r :=
    eval_vTypeLayerBranch t layer' r layer w
  simp only [hguard, hbranch]
  simp

/-! ## The circuit family for `vTypeOf` -/

/-- A family of Boolean circuits, one per output bit, on the encoded vertices of the de Bruijn graph
`𝒟ℬ_{t+3,(t+3)²}`. -/
structure VTypeCircuit (t : ℕ) where
  bits : Fin vTypeOutputBits → BoolCircuit (vTypeInputBits t)

/-- The circuit family computing the vertex type assignment `vTypeOf t` (`vTypeCircuit_eval`). -/
def vTypeCircuit (t : ℕ) : VTypeCircuit t where
  bits := vTypeOutputBit t

/-- The vertex type computed by a circuit family: decode the output bits on the encoded vertex. -/
def VTypeCircuit.eval {t : ℕ} (C : VTypeCircuit t)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) : L47VType :=
  vTypeDecode (fun r => (C.bits r).eval (vTypeVertexEncode t v))

/-- **Uniformity of the vertex type assignment** (Definition 4.3(5)): the circuit family
`vTypeCircuit t` computes `vTypeOf t`. -/
@[simp] lemma vTypeCircuit_eval (t : ℕ)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    (vTypeCircuit t).eval v = vTypeOf t v := by
  change vTypeDecode (fun r => (vTypeOutputBit t r).eval (vTypeVertexEncode t v)) =
    vTypeOf t v
  rw [show (fun r => (vTypeOutputBit t r).eval (vTypeVertexEncode t v)) =
      vTypeEncode (vTypeOf t v) by
        funext r
        exact eval_vTypeOutputBit t r v]
  exact vTypeDecode_encode _

end
end
end PCP.BGHSV05
