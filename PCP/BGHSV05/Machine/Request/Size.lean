import PCP.BGHSV05.Machine.Transducer.Circuit

/-!
# The length of a layered-program request

A machine generating `layeredEvalList` requests can run in quasi-linear time only if the word it
writes has quasi-linear length. This file bounds that length: `length_encodeRequest_le` bounds
`(encodeRequest P x).length` by

  `natFieldWidth M * (1 + P.depth + 3 * P.size) + x.length`

where `M` bounds every numeral the encoding writes (each gate's tag and its two argument
positions) and `natFieldWidth M = 2 * (log₂ (M + 1) + 1) + 1` is the width of one canonical numeral
framed by `bghsv2Frame`.

The encoding ends each layer, and the program, with a terminator field rather than a count, and a
terminator costs at most seven bits however many gates or layers precede it. The hypothesis
`hlen` of `length_encodeRequest_le` (every layer has at most `M` gates) is not used in the bound;
it is only passed on to `length_layers_flatten_le`.

The main arithmetic input is `length_encodeNat_le_log`: `Computability.encodeNat` is binary, so a
numeral bounded by `M` costs `O(log M)` bits. The linear bound `length_encodeNat_le` would not
suffice: a program with `Θ(l · log l)` gates whose fields cost `Θ(l)` bits each would give a
request of length `Θ(l²)`.

The file also checks the hypotheses of `length_encodeRequest_le` for `circuitLayeredProgram C`,
and proves bounds on `Nat.log 2` of quasi-linear quantities (`logQuasiLinear_le`).
-/

namespace PCP.BGHSV05
section

open Computability

noncomputable section

/-! ### 1. A canonical binary numeral is `O(log n)` bits -/

/-- A positive binary numeral with `k` digits has value at least `2^(k-1)`, stated without
truncated subtraction as `2^k ≤ 2 * p`. -/
theorem length_encodePosNum_pow_le (p : PosNum) :
    2 ^ (encodePosNum p).length ≤ 2 * (p : ℕ) := by
  induction p with
  | one => simp [encodePosNum]
  | bit0 p ih =>
      have hp : (1 : ℕ) ≤ (p : ℕ) := p.one_le_cast
      have hcast : ((PosNum.bit0 p : PosNum) : ℕ) = (p : ℕ) + (p : ℕ) := PosNum.cast_bit0 p
      simp only [encodePosNum, List.length_cons, pow_succ, hcast]
      omega
  | bit1 p ih =>
      have hp : (1 : ℕ) ≤ (p : ℕ) := p.one_le_cast
      have hcast : ((PosNum.bit1 p : PosNum) : ℕ) = ((p : ℕ) + (p : ℕ)) + 1 := PosNum.cast_bit1 p
      simp only [encodePosNum, List.length_cons, pow_succ, hcast]
      omega

theorem length_encodeNat_pow_le (n : ℕ) :
    2 ^ (encodeNat n).length ≤ 2 * n + 1 := by
  have hcast : (((n : Num)) : ℕ) = n := Num.to_of_nat n
  cases h : (n : Num) with
  | zero =>
      rw [h] at hcast
      simp [encodeNat, encodeNum, ← hcast]
  | pos p =>
      rw [h] at hcast
      have := length_encodePosNum_pow_le p
      simp only [encodeNat, h, encodeNum]
      simp only [Num.cast_pos] at hcast
      omega

/-- The step from `2 ^ L ≤ 2 * n + 1` to `L ≤ log₂ (n+1) + 1`. -/
theorem le_log_of_pow_le {n L : ℕ} (h : 2 ^ L ≤ 2 * n + 1) :
    L ≤ Nat.log 2 (n + 1) + 1 := by
  have hlt : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := Nat.lt_pow_succ_log_self (by omega) _
  have h2 : 2 ^ L < 2 ^ (Nat.log 2 (n + 1) + 2) := by
    have : (2 : ℕ) ^ (Nat.log 2 (n + 1) + 2) = 2 * 2 ^ (Nat.log 2 (n + 1) + 1) := by ring
    omega
  have := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).mp h2
  omega

/-- **A canonical numeral has logarithmic length**: `(encodeNat n).length ≤ log₂ (n + 1) + 1`. -/
theorem length_encodeNat_le_log (n : ℕ) :
    (encodeNat n).length ≤ Nat.log 2 (n + 1) + 1 :=
  le_log_of_pow_le (length_encodeNat_pow_le n)

/-! ### 2. One framed field -/

/-- The width `2 * (log₂ (M + 1) + 1) + 1` of one numeral bounded by `M` framed by `bghsv2Frame`:
the unary length header doubles the binary length, and adds one bit. -/
def natFieldWidth (M : ℕ) : ℕ := 2 * (Nat.log 2 (M + 1) + 1) + 1

theorem length_natField (n : ℕ) :
    (natField n).length = 2 * (encodeNat n).length + 1 := by
  simp only [natField, bghsv2Frame, bghsv2UnaryNat, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

theorem length_natField_le {n M : ℕ} (h : n ≤ M) :
    (natField n).length ≤ natFieldWidth M := by
  have hlog : Nat.log 2 (n + 1) ≤ Nat.log 2 (M + 1) := Nat.log_mono_right (by omega)
  have := length_encodeNat_le_log n
  rw [length_natField, natFieldWidth]
  omega

theorem natFieldWidth_mono {M M' : ℕ} (h : M ≤ M') : natFieldWidth M ≤ natFieldWidth M' := by
  have := Nat.log_mono_right (b := 2) (show M + 1 ≤ M' + 1 by omega)
  simp only [natFieldWidth]
  omega

/-! #### The two terminator fields fit in one field width

`encodeLayer` ends a layer with `layerTerm` and `encodeRequest` ends the program with `progTerm`
(both in `PCP.BGHSV05.Machine.Transducer.Circuit`). They have three and five bits, both below the
seven bits of `natFieldWidth 4`, so each is covered by one field width `natFieldWidth M`. The
discussion just before `PCP.BGHSV05.layerTerm` explains why these codes are also easy to
recognize while scanning. -/

theorem seven_le_natFieldWidth {M : ℕ} (hM : 4 ≤ M) : 7 ≤ natFieldWidth M := by
  have hlog : Nat.log 2 5 ≤ Nat.log 2 (M + 1) := Nat.log_mono_right (by omega)
  have h5 : Nat.log 2 5 = 2 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  rw [natFieldWidth]
  omega

theorem length_layerTerm_le {M : ℕ} (hM : 4 ≤ M) :
    layerTerm.length ≤ natFieldWidth M := by
  rw [length_layerTerm]; have := seven_le_natFieldWidth hM; omega

theorem length_progTerm_le {M : ℕ} (hM : 4 ≤ M) :
    progTerm.length ≤ natFieldWidth M := by
  rw [length_progTerm]; have := seven_le_natFieldWidth hM; omega

/-! ### 3. One gate, one layer, one request -/

/-- Both argument positions of the gate `g` are at most `M`. -/
def GateBounded (M : ℕ) (g : LayerGate) : Prop := g.args.1 ≤ M ∧ g.args.2 ≤ M

theorem length_LayerGate_encode_le {M : ℕ} (hM : 4 ≤ M) {g : LayerGate} (hg : GateBounded M g) :
    g.encode.length ≤ 3 * natFieldWidth M := by
  obtain ⟨h1, h2⟩ := hg
  have key : ∀ a b c : ℕ, a ≤ M → b ≤ M → c ≤ M →
      (natField a ++ natField b ++ natField c).length ≤ 3 * natFieldWidth M := by
    intro a b c ha hb hc
    have := length_natField_le ha
    have := length_natField_le hb
    have := length_natField_le hc
    simp only [List.length_append]
    omega
  cases g with
  | const b =>
      simp only [LayerGate.args] at h1 h2
      exact key 0 (cond b 1 0) 0 (by omega) (by cases b <;> simp; omega) (by omega)
  | copy i =>
      simp only [LayerGate.args] at h1 h2
      exact key 1 i 0 (by omega) h1 (by omega)
  | neg i =>
      simp only [LayerGate.args] at h1 h2
      exact key 2 i 0 (by omega) h1 (by omega)
  | conj i j =>
      simp only [LayerGate.args] at h1 h2
      exact key 3 i j (by omega) h1 h2
  | excl i j =>
      simp only [LayerGate.args] at h1 h2
      exact key 4 i j (by omega) h1 h2

theorem length_gates_flatten_le {M : ℕ} (hM : 4 ≤ M) (gs : List LayerGate)
    (hgs : ∀ g ∈ gs, GateBounded M g) :
    ((gs.map LayerGate.encode).flatten).length ≤ gs.length * (3 * natFieldWidth M) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
      have hg := length_LayerGate_encode_le hM (hgs g (by simp))
      have hrest := ih fun g' hg' => hgs g' (by simp [hg'])
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
      calc g.encode.length + ((gs.map LayerGate.encode).flatten).length
          ≤ 3 * natFieldWidth M + gs.length * (3 * natFieldWidth M) := by omega
        _ = (gs.length + 1) * (3 * natFieldWidth M) := by ring

theorem length_encodeLayer_le {M : ℕ} (hM : 4 ≤ M) (gs : List LayerGate)
    (hgs : ∀ g ∈ gs, GateBounded M g) :
    (encodeLayer gs).length ≤ natFieldWidth M + gs.length * (3 * natFieldWidth M) := by
  have h1 := length_layerTerm_le hM
  have h2 := length_gates_flatten_le hM gs hgs
  simp only [encodeLayer, List.length_append]
  omega

theorem length_layers_flatten_le {M : ℕ} (hM : 4 ≤ M) (P : LayeredProgram)
    (hlen : ∀ l ∈ P, l.length ≤ M) (hgs : ∀ l ∈ P, ∀ g ∈ l, GateBounded M g) :
    ((P.map encodeLayer).flatten).length ≤
      natFieldWidth M * (P.depth + 3 * P.size) := by
  induction P with
  | nil => simp [LayeredProgram.depth, LayeredProgram.size]
  | cons l rest ih =>
      have hl := length_encodeLayer_le hM l (hgs l (by simp))
      have hrest := ih (fun l' hl' => hlen l' (by simp [hl']))
        (fun l' hl' => hgs l' (by simp [hl']))
      simp only [List.map_cons, List.flatten_cons, List.length_append,
        LayeredProgram.depth, LayeredProgram.size, List.map_cons, List.sum_cons,
        List.length_cons] at *
      calc (encodeLayer l).length + ((rest.map encodeLayer).flatten).length
          ≤ (natFieldWidth M + l.length * (3 * natFieldWidth M)) +
              natFieldWidth M * (rest.length + 3 * (rest.map List.length).sum) := by omega
        _ = natFieldWidth M * (rest.length + 1 + 3 * (l.length + (rest.map List.length).sum)) := by
              ring

/-- **The request word's length.** If `4 ≤ M` and every gate argument is at most `M`, then
`(encodeRequest P x).length ≤ natFieldWidth M * (1 + P.depth + 3 * P.size) + x.length`: the
encoder writes `1 + depth` terminators, three fields per gate, and the input word, and each field
has at most `natFieldWidth M` bits. -/
theorem length_encodeRequest_le {M : ℕ} (hM : 4 ≤ M) (P : LayeredProgram) (x : List Bool)
    (hlen : ∀ l ∈ P, l.length ≤ M)
    (hgs : ∀ l ∈ P, ∀ g ∈ l, GateBounded M g) :
    (encodeRequest P x).length ≤
      natFieldWidth M * (1 + P.depth + 3 * P.size) + x.length := by
  have h1 := length_progTerm_le hM
  have h2 := length_layers_flatten_le hM P hlen hgs
  simp only [encodeRequest, List.length_append, LayeredProgram.depth] at *
  have hexp : natFieldWidth M * (1 + P.length + 3 * P.size) =
      natFieldWidth M + natFieldWidth M * (P.length + 3 * P.size) := by ring
  omega

/-! ### 4. The request of a layered circuit

`circuitLayeredProgram C` is the layered program computed by the shared circuit `C`. Its layers are
indexed by the node set or by the output wires, and every gate argument is a node index or an
input index, which gives the hypotheses of `length_encodeRequest_le` for it. -/

open Codes.Spielman

theorem gateBounded_circuitLayerGate {inputs outputs M : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs)
    (hnodes : C.nNodes ≤ M) (hin : inputs ≤ M) (k : ℕ) (g : Fin C.nNodes) :
    GateBounded M (circuitLayerGate C k g) := by
  by_cases hk : nodeDepth C g < k
  · exact ⟨by simpa [circuitLayerGate, hk, LayerGate.args] using le_of_lt (lt_of_lt_of_le g.2 hnodes),
      by simp [circuitLayerGate, hk, LayerGate.args]⟩
  · cases h : C.node g with
    | var i =>
        exact ⟨by simpa [circuitLayerGate, hk, h, LayerGate.args] using
            le_of_lt (lt_of_lt_of_le i.2 hin),
          by simp [circuitLayerGate, hk, h, LayerGate.args]⟩
    | const b => exact ⟨by simp [circuitLayerGate, hk, h, LayerGate.args],
        by simp [circuitLayerGate, hk, h, LayerGate.args]⟩
    | wire w =>
        exact ⟨by simpa [circuitLayerGate, hk, h, LayerGate.args] using
            le_of_lt (lt_of_lt_of_le w.2 hnodes),
          by simp [circuitLayerGate, hk, h, LayerGate.args]⟩
    | not w =>
        exact ⟨by simpa [circuitLayerGate, hk, h, LayerGate.args] using
            le_of_lt (lt_of_lt_of_le w.2 hnodes),
          by simp [circuitLayerGate, hk, h, LayerGate.args]⟩
    | and l r =>
        exact ⟨by simpa [circuitLayerGate, hk, h, LayerGate.args] using
            le_of_lt (lt_of_lt_of_le l.2 hnodes),
          by simpa [circuitLayerGate, hk, h, LayerGate.args] using
            le_of_lt (lt_of_lt_of_le r.2 hnodes)⟩
    | xor l r =>
        exact ⟨by simpa [circuitLayerGate, hk, h, LayerGate.args] using
            le_of_lt (lt_of_lt_of_le l.2 hnodes),
          by simpa [circuitLayerGate, hk, h, LayerGate.args] using
            le_of_lt (lt_of_lt_of_le r.2 hnodes)⟩

theorem gateBounded_of_mem_circuitLayeredProgram {inputs outputs M : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs)
    (hnodes : C.nNodes ≤ M) (hin : inputs ≤ M)
    {l : List LayerGate} (hl : l ∈ circuitLayeredProgram C) {g : LayerGate} (hg : g ∈ l) :
    GateBounded M g := by
  simp only [circuitLayeredProgram, List.mem_append, List.mem_map, List.mem_range,
    List.mem_singleton] at hl
  rcases hl with ⟨k, _, rfl⟩ | rfl
  · rw [circuitNodeLayer, List.mem_ofFn] at hg
    obtain ⟨i, rfl⟩ := hg
    exact gateBounded_circuitLayerGate C hnodes hin k i
  · rw [circuitOutputLayer, List.mem_ofFn] at hg
    obtain ⟨j, rfl⟩ := hg
    exact gateBounded_circuitLayerGate C hnodes hin _ _

theorem length_of_mem_circuitLayeredProgram {inputs outputs M : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs)
    (hnodes : C.nNodes ≤ M) (hout : outputs ≤ M)
    {l : List LayerGate} (hl : l ∈ circuitLayeredProgram C) :
    l.length ≤ M := by
  simp only [circuitLayeredProgram, List.mem_append, List.mem_map, List.mem_range,
    List.mem_singleton] at hl
  rcases hl with ⟨k, _, rfl⟩ | rfl
  · simpa [circuitNodeLayer] using hnodes
  · simpa [circuitOutputLayer] using hout

/-! ### 5. Logarithms of quasi-linear quantities

`Nat.log` of a quasi-linear quantity in `l` is `O(log l)`. This is what keeps the composition of a
constant number of quasi-linear machines quasi-linear. -/

/-- `log₂ (x * y) ≤ log₂ x + log₂ y + 1`. -/
theorem log_mul_le {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    Nat.log 2 (x * y) ≤ Nat.log 2 x + Nat.log 2 y + 1 := by
  have hxlt : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by omega) x
  have hylt : y < 2 ^ (Nat.log 2 y + 1) := Nat.lt_pow_succ_log_self (by omega) y
  have hlt : x * y < 2 ^ (Nat.log 2 x + Nat.log 2 y + 2) := by
    have hmul : x * y < 2 ^ (Nat.log 2 x + 1) * 2 ^ (Nat.log 2 y + 1) :=
      Nat.mul_lt_mul_of_lt_of_lt hxlt hylt
    calc x * y < 2 ^ (Nat.log 2 x + 1) * 2 ^ (Nat.log 2 y + 1) := hmul
      _ = 2 ^ (Nat.log 2 x + Nat.log 2 y + 2) := by rw [← pow_add]; ring_nf
  have h := Nat.log_lt_of_lt_pow (y := x * y) (by positivity) hlt
  omega

/-- `log₂ (x ^ k) ≤ k * (log₂ x + 1)`. -/
theorem log_pow_le {x : ℕ} (hx : 0 < x) (k : ℕ) :
    Nat.log 2 (x ^ k) ≤ k * (Nat.log 2 x + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hxk : 0 < x ^ k := Nat.pow_pos hx
      have h := log_mul_le hxk hx
      rw [pow_succ]
      calc Nat.log 2 (x ^ k * x) ≤ Nat.log 2 (x ^ k) + Nat.log 2 x + 1 := h
        _ ≤ k * (Nat.log 2 x + 1) + Nat.log 2 x + 1 := by omega
        _ = (k + 1) * (Nat.log 2 x + 1) := by ring

/-- `Nat.log 2 (l + 1) + 1 ≤ l + 1`: the logarithm never exceeds its argument. -/
theorem log_succ_le (l : ℕ) : Nat.log 2 (l + 1) + 1 ≤ l + 1 := by
  have h := Nat.log_lt_self 2 (x := l + 1) (by omega)
  omega

/-- A crude polynomial bound on a quasi-linear quantity:
`a (l + 1) (log₂ (l + 1) + 1)^b + 1 ≤ (a + 1) (l + 1)^(b + 1)`. -/
theorem quasiLinear_le_pow (a b l : ℕ) :
    a * (l + 1) * (Nat.log 2 (l + 1) + 1) ^ b + 1 ≤ (a + 1) * (l + 1) ^ (b + 1) := by
  have hpow : (Nat.log 2 (l + 1) + 1) ^ b ≤ (l + 1) ^ b :=
    Nat.pow_le_pow_left (log_succ_le l) b
  have hone : 1 ≤ (l + 1) ^ (b + 1) := Nat.one_le_pow _ _ (by omega)
  calc a * (l + 1) * (Nat.log 2 (l + 1) + 1) ^ b + 1
      ≤ a * (l + 1) * (l + 1) ^ b + 1 := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hpow) 1
    _ = a * (l + 1) ^ (b + 1) + 1 := by ring
    _ ≤ a * (l + 1) ^ (b + 1) + (l + 1) ^ (b + 1) := by omega
    _ = (a + 1) * (l + 1) ^ (b + 1) := by ring

/-- **`log₂` of a quasi-linear quantity is `O(log l)`**:
`log₂ (a (l + 1) (log₂ (l + 1) + 1)^b + 1) + 1 ≤ (log₂ (a + 1) + b + 3) (log₂ (l + 1) + 1)`. -/
theorem logQuasiLinear_le (a b l : ℕ) :
    Nat.log 2 (a * (l + 1) * (Nat.log 2 (l + 1) + 1) ^ b + 1) + 1 ≤
      (Nat.log 2 (a + 1) + b + 3) * (Nat.log 2 (l + 1) + 1) := by
  set Lg := Nat.log 2 (l + 1) with hLg
  have hmono : Nat.log 2 (a * (l + 1) * (Lg + 1) ^ b + 1) ≤
      Nat.log 2 ((a + 1) * (l + 1) ^ (b + 1)) :=
    Nat.log_mono_right (quasiLinear_le_pow a b l)
  have hsplit : Nat.log 2 ((a + 1) * (l + 1) ^ (b + 1)) ≤
      Nat.log 2 (a + 1) + Nat.log 2 ((l + 1) ^ (b + 1)) + 1 :=
    log_mul_le (by omega) (Nat.pow_pos (by omega))
  have hpow : Nat.log 2 ((l + 1) ^ (b + 1)) ≤ (b + 1) * (Lg + 1) :=
    log_pow_le (by omega) (b + 1)
  have hexpand : (Nat.log 2 (a + 1) + b + 3) * (Lg + 1) =
      (b + 1) * (Lg + 1) + (Nat.log 2 (a + 1) + 2) * (Lg + 1) := by ring
  have hlin : Nat.log 2 (a + 1) + 2 ≤ (Nat.log 2 (a + 1) + 2) * (Lg + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega
end

end
end PCP.BGHSV05
