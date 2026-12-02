import PCP.BGHSV05.EccStar.LayeredProgram

/-! The three words written by the ECC request generator. -/

namespace PCP.BGHSV05

open Codes.Spielman Codes.Spielman.VariableLength

noncomputable section

/-! ### 4c. The request word, in three segments

`encodeRequest P x = (P.map encodeLayer).flatten ++ progTerm ++ x` and `eccStarProgram D t m =
circuitLiveProgram C ++ [eccStarAdapterLayer D t m]`, so the word the generator has to write is a
**concatenation of three pieces**:

* `eccStarProgramSegment`: the encoded live-node layering of the Spielman circuit. Writing it
  involves decoding the request, `O(log l)`-bit arithmetic, the backward liveness sweep
  (`liveFinset_eq_liveSweep`) and the depth computation (`depthRelax_eq_nodeDepth_of_live`).
* `eccStarAdapterSegment`: the encoded adapter layer, `2t` gates read off `i % L`.
* `eccStarTailSegment`: the program terminator and the self-delimiting payload.

Splitting the *word* rather than the machine makes the decomposition checkable:
`Complexity.TM.ComputesInTime` constrains exactly the output word, so a segment identity proved
here is a statement about what the machine must output.  A malformed request gives
`[] ++ [] ++ progTerm`, which is `encodeRequest [] []`, so the segments cover every input. -/

/-- Segment 1: the encoded live-node layering of the Spielman systematic circuit. -/
def eccStarProgramSegment (D : StrongRecursiveData) (bits : List Bool) : List Bool :=
  match bghsv2DecodeUnary bits with
  | none => []
  | some (t, u) =>
      if eccStarLength D u.length ≤ t then
        ((circuitLiveProgram (spielmanSystematicCircuit D (dyadicScale u.length))).map
          encodeLayer).flatten
      else []

/-- Segment 2: the encoded adapter layer. -/
def eccStarAdapterSegment (D : StrongRecursiveData) (bits : List Bool) : List Bool :=
  match bghsv2DecodeUnary bits with
  | none => []
  | some (t, u) =>
      if eccStarLength D u.length ≤ t then encodeLayer (eccStarAdapterLayer D t u.length)
      else []

/-- Segment 3: the program terminator followed by the self-delimiting payload. -/
def eccStarTailSegment (D : StrongRecursiveData) (bits : List Bool) : List Bool :=
  match bghsv2DecodeUnary bits with
  | none => progTerm
  | some (t, u) =>
      if eccStarLength D u.length ≤ t then
        progTerm ++ List.ofFn (selfDelimitingPayload (N := dyadicScale u.length) u.get)
      else progTerm

/-- **The request word is the three segments, on every input.** -/
theorem eccStarRequest_eq_segments (D : StrongRecursiveData) (bits : List Bool) :
    eccStarRequest D bits =
      eccStarProgramSegment D bits ++ eccStarAdapterSegment D bits ++ eccStarTailSegment D bits := by
  cases hdec : bghsv2DecodeUnary bits with
  | none =>
      simp [eccStarRequest, eccStarProgramSegment, eccStarAdapterSegment, eccStarTailSegment,
        hdec, encodeRequest]
  | some p =>
      obtain ⟨t, u⟩ := p
      by_cases hL : eccStarLength D u.length ≤ t
      · simp [eccStarRequest, eccStarProgramSegment, eccStarAdapterSegment, eccStarTailSegment,
          hdec, hL, encodeRequest, eccStarProgram, List.append_assoc]
      · simp [eccStarRequest, eccStarProgramSegment, eccStarAdapterSegment, eccStarTailSegment,
          hdec, hL, encodeRequest]

/-- Zero-extension, as a list: the word, then the `false` padding. -/
theorem ofFn_zeroExtendWord {a N : ℕ} (h : a ≤ N) (x : Fin a → Bool) :
    List.ofFn (zeroExtendWord (outputs := N) x) =
      List.ofFn x ++ List.replicate (N - a) false := by
  refine List.ext_getElem (by simp; omega) ?_
  intro i h1 h2
  simp only [List.getElem_ofFn, zeroExtendWord]
  by_cases hi : i < a
  · rw [List.getElem_append_left (by simpa using hi)]
    simp [hi]
  · rw [List.getElem_append_right (by simpa using hi)]
    simp [hi]

/-- The unary length frame, the delimiter, and the message — as a list. -/
theorem ofFn_payloadCore {m : ℕ} (u : Fin m → Bool) :
    List.ofFn (payloadCore u) = List.replicate m true ++ false :: List.ofFn u := by
  rw [payloadCore, List.ofFn_fin_append]
  have hsnoc : List.ofFn (Fin.snoc (fun _ : Fin m => true) false) =
      List.replicate m true ++ [false] := by
    rw [List.ofFn_succ']
    simp
  rw [hsnoc, List.append_assoc]
  rfl

/-- **The payload the tail pass writes**, as an explicit list: `m` ones, the delimiter, the
message word itself, and the zero padding out to the dyadic scale. -/
theorem ofFn_selfDelimitingPayload {N : ℕ} (u : List Bool)
    (h : u.length + 1 + u.length ≤ N) :
    List.ofFn (selfDelimitingPayload (N := N) u.get) =
      List.replicate u.length true ++ false ::
        (u ++ List.replicate (N - (u.length + 1 + u.length)) false) := by
  rw [selfDelimitingPayload, ofFn_zeroExtendWord h, ofFn_payloadCore, List.ofFn_get,
    List.append_assoc, List.cons_append]

/-- **The acceptance test is in closed form.**  At a dyadic scale the Spielman block length is
`eccStarLength D m = 2 * (8 * D.n₀ + 1) * dyadicScale m`. -/
theorem eccStarLength_dyadic_eq (D : StrongRecursiveData) (m : ℕ) :
    eccStarLength D m = 2 * (8 * D.n₀ + 1) * dyadicScale m := by
  have hd : dyadicScale m = 2 ^ dyadicDimension m := rfl
  rw [eccStarLength, hd, spielmanSystematicBlockLength_dyadic]
  ring

/-- **Segment 3, written out.**  Everything the tail pass writes after the prefix it is given. -/
theorem eccStarTailSegment_eq (D : StrongRecursiveData) {bits u : List Bool} {t : ℕ}
    (hdec : bghsv2DecodeUnary bits = some (t, u))
    (hL : eccStarLength D u.length ≤ t) :
    eccStarTailSegment D bits =
      progTerm ++ (List.replicate u.length true ++ false ::
        (u ++ List.replicate (dyadicScale u.length - (u.length + 1 + u.length)) false)) := by
  simp only [eccStarTailSegment, hdec, hL, ↓reduceIte]
  rw [ofFn_selfDelimitingPayload u (dyadicPayload_bound u.length)]

/-- An `ℕ`-indexed `List.ofFn` is a map over `List.range` — the shape a running counter walks. -/
theorem ofFn_val_eq_map_range {α : Type*} (k : ℕ) (g : ℕ → α) :
    (List.ofFn fun i : Fin k => g i.val) = (List.range k).map g := by
  refine List.ext_getElem (by simp) ?_
  intro i h1 h2
  simp

/-- **The block gate, without the dependent index.**  Inside one `eccStar` block the case
distinction on `j / 2 < K` always takes the first branch, and the tag is the Hadamard bit of
`(j / 2) % N`. -/
theorem eccStarBlockGate_of_lt (D : StrongRecursiveData) {m j : ℕ}
    (hj : j < eccStarLength D m) :
    eccStarBlockGate D m j =
      if j % 2 = 1 then LayerGate.copy (j / 2)
      else LayerGate.const (hadamardTagFin (dyadicDimension m) m
        ⟨(j / 2) % dyadicScale m, Nat.mod_lt _ (dyadicScale_pos m)⟩) := by
  have hjK : j / 2 < spielmanSystematicBlockLength D (dyadicScale m) := by
    have : j < spielmanSystematicBlockLength D (dyadicScale m) +
        spielmanSystematicBlockLength D (dyadicScale m) := hj
    omega
  rw [eccStarBlockGate, dite_eq_left hjK]
  by_cases hpar : j % 2 = 1
  · rw [ite_eq_left hpar, ite_eq_left hpar]
  · rw [ite_eq_right hpar, ite_eq_right hpar, eccStarTag_apply]

/-- A parity of `d` bitwise conjunctions, as a `foldr` over `List.range d` — a running XOR, which
is what a machine keeps in its finite control. -/
theorem xorLinearValue_eq_foldr (d : ℕ) (c x : ℕ → Bool) :
    xorLinearValue (fun k : Fin d => c k.val) (fun k : Fin d => x k.val) =
      (List.range d).foldr (fun k b => (c k && x k) ^^ b) false := by
  induction d generalizing c x with
  | zero => simp [xorLinearValue]
  | succ d ih =>
      have hstep :
          xorLinearValue (fun k : Fin (d + 1) => c k.val) (fun k : Fin (d + 1) => x k.val) =
            ((if c 0 then x 0 else false) ^^
              xorLinearValue (fun k : Fin d => c (k.val + 1))
                (fun k : Fin d => x (k.val + 1))) := rfl
      rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map, hstep,
        ih (fun k => c (k + 1)) (fun k => x (k + 1))]
      cases c 0 <;> simp

/-- **The tag bit, as arithmetic.**  `eccStarTag`'s Hadamard bit is the parity of the bitwise
conjunction of `m` with the index — a running XOR over the `d` low bit positions, with no `Equiv`
and no `Fin`-indexed family left in it. -/
theorem hadamardTagFin_eq_foldr (d m : ℕ) (i : Fin (2 ^ d)) :
    hadamardTagFin d m i =
      (List.range d).foldr (fun k b => (m.testBit k && (i : ℕ).testBit k) ^^ b) false := by
  show xorLinearValue (naturalBits d m) (finToBits d i) = _
  rw [show naturalBits d m = fun k : Fin d => Nat.testBit m k.val from rfl,
    show finToBits d i = fun k : Fin d => Nat.testBit (i : ℕ) k.val from rfl,
    xorLinearValue_eq_foldr]

/-- **The adapter gate, fully arithmetic.**  At position `i` the gate depends only on the running
remainder `j = i % L` and its half: an odd `j` copies data cell `j / 2`, an even `j` writes the tag
bit, and past the repeated region the gate is the constant `false`.  No `Fin`-indexed family, no
`Equiv` and no dependent index appear on the right. -/
theorem eccStarAdapterGate_eq (D : StrongRecursiveData) (t m i : ℕ) :
    eccStarAdapterGate D t m i =
      if i < repeatCount t (eccStarLength D m) * eccStarLength D m then
        (if (i % eccStarLength D m) % 2 = 1 then
          LayerGate.copy ((i % eccStarLength D m) / 2)
        else
          LayerGate.const ((List.range (dyadicDimension m)).foldr
            (fun k b =>
              (m.testBit k &&
                (((i % eccStarLength D m) / 2) % dyadicScale m).testBit k) ^^ b) false))
      else LayerGate.const false := by
  rw [eccStarAdapterGate]
  split
  · rw [eccStarBlockGate_of_lt D (Nat.mod_lt _ (eccStarLength_pos D m))]
    split
    · rfl
    · exact congrArg LayerGate.const (hadamardTagFin_eq_foldr (dyadicDimension m) m _)
  · rfl

/-- **Segment 2, written out.**  The adapter layer is a `flatMap` over `List.range (2 * t)`:
`2 * t` gate encodings and the layer terminator, with no `Fin` indexing left. -/
theorem eccStarAdapterSegment_eq (D : StrongRecursiveData) {bits u : List Bool} {t : ℕ}
    (hdec : bghsv2DecodeUnary bits = some (t, u))
    (hL : eccStarLength D u.length ≤ t) :
    eccStarAdapterSegment D bits =
      ((List.range (2 * t)).map
        (fun i => (eccStarAdapterGate D t u.length i).encode)).flatten ++ layerTerm := by
  simp only [eccStarAdapterSegment, hdec, hL, ↓reduceIte, encodeLayer, eccStarAdapterLayer]
  rw [List.map_ofFn,
    ← ofFn_val_eq_map_range (2 * t) fun j => (eccStarAdapterGate D t u.length j).encode]
  rfl

end

end PCP.BGHSV05
