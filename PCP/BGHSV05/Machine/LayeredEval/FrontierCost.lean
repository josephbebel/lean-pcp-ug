import PCP.BGHSV05.Machine.LayeredEval.Merged

/-! Amortized bounds for the layered evaluator, independent of its machine model. -/

namespace PCP.BGHSV05

/-! ### 1. The bits still to be read -/

/-- The number of bits `encodeRequest` spends on the layers still to be run. -/
def programBits (P : LayeredProgram) : ℕ := ((P.map encodeLayer).flatten).length

@[simp] theorem programBits_nil : programBits [] = 0 := rfl

theorem programBits_cons (layer : List LayerGate) (rest : LayeredProgram) :
    programBits (layer :: rest) = (encodeLayer layer).length + programBits rest := by
  simp [programBits]

/-- Every gate costs at least three bits. -/
theorem three_mul_length_le_gateBits (gs : List LayerGate) :
    3 * gs.length ≤ ((gs.map LayerGate.encode).flatten).length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
      have hg := three_le_length_encode g
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
      omega

/-- **A layer's encoding dominates both its gate count and its gate bits.**  This is what lets one
potential pay for the emit pass, which reads the bits, and for the apply pass, which reads the
gates. -/
theorem three_mul_length_lt_encodeLayer (layer : List LayerGate) :
    3 * layer.length + 1 ≤ (encodeLayer layer).length := by
  have hg := three_mul_length_le_gateBits layer
  simp only [encodeLayer, List.length_append, length_layerTerm]
  omega

theorem gateBits_lt_encodeLayer (layer : List LayerGate) :
    ((layer.map LayerGate.encode).flatten).length + 1 ≤ (encodeLayer layer).length := by
  simp only [encodeLayer, List.length_append, length_layerTerm]
  omega

/-! ### 2. One iteration's charge, and the potential it is paid from -/

/-- **What one iteration reads**: the layer's encoded bits, the current value vector, and one unit
for the layer header. -/
def layerCharge (layer : List LayerGate) (v : List Bool) : ℕ :=
  (encodeLayer layer).length + v.length + 1

theorem one_le_layerCharge (layer : List LayerGate) (v : List Bool) :
    1 ≤ layerCharge layer v := by
  simp only [layerCharge]
  omega

/-- The amortization potential of a loop state, in bits rather than in gates. -/
def evalPotential (s : LayeredProgram × List Bool) : ℕ := 3 * programBits s.1 + s.2.length

/-- **The telescoping identity.**  One iteration's charge is covered by the potential drop: the
layer's encoding leaves the program tape, and the value vector is replaced by one bit per gate. -/
theorem evalPotential_step (layer : List LayerGate) (rest : LayeredProgram) (v : List Bool) :
    layerCharge layer v + evalPotential (layerStep (layer :: rest, v)) ≤
      evalPotential (layer :: rest, v) := by
  have hlay := three_mul_length_lt_encodeLayer layer
  simp only [layerStep_cons, evalPotential, layerCharge, programBits_cons, List.length_map]
  omega

/-- The potential never exceeds three times the request length. -/
theorem evalPotential_le_length (P : LayeredProgram) (x : List Bool) :
    evalPotential (P, x) ≤ 3 * (encodeRequest P x).length := by
  simp only [evalPotential, encodeRequest, programBits, List.length_append, length_progTerm]
  omega

theorem evalPotential_le_of_le {P : LayeredProgram} {x : List Bool} {l : ℕ}
    (hl : (encodeRequest P x).length ≤ l) : evalPotential (P, x) ≤ 3 * l :=
  le_trans (evalPotential_le_length P x) (by omega)

/-- Sum a pass's charges along the actual sequence of value vectors. -/
def layerRunCost (cost : List LayerGate → List Bool → ℕ) :
    LayeredProgram → List Bool → ℕ
  | [], _ => 0
  | layer :: rest, values =>
      cost layer values + layerRunCost cost rest (layer.map (LayerGate.eval values))

/-- If a pass costs at most a fixed multiple of the local charge, its total cost
is covered by the initial potential at the same multiple. -/
theorem layerRunCost_add_output_le
    (cost : List LayerGate → List Bool → ℕ) (factor : ℕ)
    (hcost : ∀ layer values, cost layer values ≤ factor * layerCharge layer values)
    (program : LayeredProgram) (values : List Bool) :
    layerRunCost cost program values + factor * (program.eval values).length ≤
      factor * evalPotential (program, values) := by
  induction program generalizing values with
  | nil => simp [layerRunCost, LayeredProgram.eval, evalPotential]
  | cons layer rest ih =>
      have hlocal := hcost layer values
      have hstep := Nat.mul_le_mul_left factor (evalPotential_step layer rest values)
      rw [Nat.mul_add] at hstep
      have hrest := ih (layer.map (LayerGate.eval values))
      simp only [layerStep_cons] at hstep
      simp only [layerRunCost, LayeredProgram.eval]
      omega

/-- The sum of the layer costs is linear in the input length for a fixed per-bit factor.
The factor can be chosen from the record width of the initial request. -/
theorem layerRunCost_le_request_length
    (cost : List LayerGate → List Bool → ℕ) (factor : ℕ)
    (hcost : ∀ layer values, cost layer values ≤ factor * layerCharge layer values)
    (program : LayeredProgram) (values : List Bool) :
    layerRunCost cost program values ≤ factor * (3 * (encodeRequest program values).length) :=
  (Nat.le_add_right _ _).trans
    ((layerRunCost_add_output_le cost factor hcost program values).trans
      (Nat.mul_le_mul_left factor (evalPotential_le_length program values)))

/-! ### 3. The five passes, against the charge

The record counts of the two sorts.  The first sort sees one value record per position `j ≤ |v|`
and two request records per gate (`emitMerged`); the fetch pass drops the value records, so the
second sort sees only the two per gate. -/

/-- The number of records the source sort handles. -/
def sortRecords₁ (layer : List LayerGate) (v : List Bool) : ℕ := (v.length + 1) + 2 * layer.length

/-- The number of records the slot sort handles. -/
def sortRecords₂ (layer : List LayerGate) : ℕ := 2 * layer.length

theorem sortRecords₁_le (layer : List LayerGate) (v : List Bool) :
    sortRecords₁ layer v + 2 ≤ 3 * layerCharge layer v := by
  have hlay := three_mul_length_lt_encodeLayer layer
  simp only [sortRecords₁, layerCharge]
  omega

theorem sortRecords₂_le (layer : List LayerGate) (v : List Bool) :
    sortRecords₂ layer + 2 ≤ 3 * layerCharge layer v := by
  have hlay := three_mul_length_lt_encodeLayer layer
  simp only [sortRecords₂, layerCharge]
  omega

/-! ### 3a. Record accounting

The number and width of the records each pass receives: these discharge the record hypotheses of
the five passes' Hoare triples (`∀ r ∈ rs, r.length = 3 * w + 1`, and the record counts the bounds
are stated at). -/

/-- **The emit pass writes `sortRecords₁` records**: one per value position, two per gate. -/
theorem length_emitMerged (w : ℕ) (v : List Bool) (layer : List LayerGate) :
    (emitMerged w v layer).length = sortRecords₁ layer v := by
  simp only [emitMerged, sortRecords₁, List.length_append, List.length_map, List.length_range,
    layerCoded, length_layerCodedFrom]

/-- Every record the emit pass writes has the body width. -/
theorem width_emitMerged (w : ℕ) (v : List Bool) (layer : List LayerGate) :
    ∀ r ∈ emitMerged w v layer, r.length = 3 * w + 1 := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    exact length_mkRec3 _ _ _ _ _
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp h
    exact length_mkRec3 _ _ _ _ _

/-- **The fetch pass drops records, never adds them.** -/
theorem length_fetchStream_le (w : ℕ) :
    ∀ (cur : Bool) (rs : List (List Bool)), (fetchStream w cur rs).length ≤ rs.length := by
  intro cur rs
  induction rs generalizing cur with
  | nil => simp [fetchStream]
  | cons r rest ih =>
      by_cases h : recF2 w r = valueCode
      · have := ih (recVal3 w r)
        simp only [fetchStream, h, ↓reduceIte, List.length_cons]
        omega
      · have := ih cur
        simp only [fetchStream, h, ↓reduceIte, List.length_cons]
        omega

/-- Every record the fetch pass writes has the body width. -/
theorem width_fetchStream (w : ℕ) :
    ∀ (cur : Bool) (rs : List (List Bool)) (r : List Bool),
      r ∈ fetchStream w cur rs → r.length = 3 * w + 1 := by
  intro cur rs
  induction rs generalizing cur with
  | nil => intro r hr; simp [fetchStream] at hr
  | cons q rest ih =>
      intro r hr
      by_cases h : recF2 w q = valueCode
      · rw [fetchStream, ite_eq_left h] at hr
        exact ih _ r hr
      · rw [fetchStream, ite_eq_right h] at hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact length_mkRec3 _ _ _ _ _
        · exact ih _ r hr'

/-- The emit pass's three arguments, against the charge. -/
theorem emitArgs_le (layer : List LayerGate) (v : List Bool) :
    v.length + layer.length + ((layer.map LayerGate.encode).flatten).length + 1 ≤
      2 * layerCharge layer v := by
  have hlay := three_mul_length_lt_encodeLayer layer
  have hbits := gateBits_lt_encodeLayer layer
  simp only [layerCharge]
  omega

/-- `3 ≤ w` is all the width the opcode field needs. -/
theorem valueCode_lt_of_three_le {w : ℕ} (hw : 3 ≤ w) : valueCode < 2 ^ w := by
  have h : (2 : ℕ) ^ 3 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  simp only [valueCode]
  omega

/-- **The five passes' outputs compose to the layer.**  Substituting the list functions the five
machines compute (`emitMerged`, `radixSortList`, `fetchStream`, `radixSortList`,
`applyCoded ∘ decodeBody`) in order gives `layerMergedRadix`, which `layerMergedRadix_eq`
identifies with `layer.map (LayerGate.eval v)`.  This is the correctness part of
`PCP.BGHSV05.exists_layerBodyTM`; the rest of that proof places the passes on tapes. -/
theorem layerChain_eq {w : ℕ} (hw : 3 ≤ w) (v : List Bool) (layer : List LayerGate)
    (hv : v.length < 2 ^ w) (hslot : 2 * layer.length + 1 < 2 ^ w) :
    applyCoded ((chunkRecords (3 * w + 1)
        (radixSortList (3 * w + 1)
          (fetchStream w false (chunkRecords (3 * w + 1)
            (radixSortList (3 * w + 1) (emitMerged w v layer).flatten))).flatten)).map
        (decodeBody w))
      = layer.map (LayerGate.eval v) :=
  layerMergedRadix_eq w v layer hv hslot (valueCode_lt_of_three_le hw)

/-- The width chosen from the original request still fits the addresses of any
layer whose potential is bounded by that request. -/
theorem layerRecordAddresses_fit {layer : List LayerGate} {rest : LayeredProgram}
    {values : List Bool} {l : ℕ}
    (hpotential : evalPotential (layer :: rest, values) ≤ 3 * l) :
    values.length < 2 ^ bodyWidth l ∧ 2 * layer.length + 1 < 2 ^ bodyWidth l := by
  have hlog : l + 1 < 2 ^ (Nat.log 2 (l + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) (l + 1)
  have hwidth : 4 * (l + 1) < 2 ^ bodyWidth l := by
    change 4 * (l + 1) < 2 ^ (Nat.log 2 (l + 1) + 3)
    rw [show Nat.log 2 (l + 1) + 3 = 2 + (Nat.log 2 (l + 1) + 1) by omega, pow_add]
    omega
  have hsize := three_mul_length_lt_encodeLayer layer
  simp only [evalPotential, programBits_cons] at hpotential
  omega

end PCP.BGHSV05
