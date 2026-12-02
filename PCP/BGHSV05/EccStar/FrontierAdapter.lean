import PCP.BGHSV05.EccStar.FrontierTail
import PCP.BGHSV05.Machine.LayeredEval.FrontierGate
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming

/-! Native preparation of the ECC adapter layer's gate stream. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman Codes.Spielman.VariableLength

/-- The named inputs of the adapter gate writer: padding, message length, dyadic scale, and
repeated-block length. -/
abbrev EccAdapterHeader := ℕ × (ℕ × (ℕ × ℕ))

abbrev eccAdapterHeaderEncoding : EccAdapterHeader ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat encNat))

/-- Only a parsed request whose ECC block fits can generate an adapter layer. -/
noncomputable def eccAdapterHeader? (D : StrongRecursiveData) (bits : List Bool) :
    Option EccAdapterHeader :=
  match bghsv2DecodeUnary bits with
  | none => none
  | some (t, u) =>
    let m := u.length
    let L := eccStarLength D m
    if L ≤ t then some (t, m, dyadicScale m, L) else none

theorem computableInO_eccAdapterHeaderFields (D : StrongRecursiveData) :
    ComputableInO (fun p : ℕ × (ℕ × List Bool) =>
      (p.2.1, p.2.2.length, p.1, 2 * (8 * D.n₀ + 1) * p.1)) eccTailFieldsEncoding
      eccAdapterHeaderEncoding
      (fun p => (eccTailFieldsEncoding p).length) (fun p => (eccTailFieldsEncoding p).length) := by
  have hn := ComputableInO.fst encUnary (encPair encUnary encBits)
  have hp := ComputableInO.snd encUnary (encPair encUnary encBits)
  have henc : ComputableInO (fun n : ℕ => n) encUnary encNat
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) :=
    ComputableInO.unaryToNat.mono_le
      (fun n => by simp [encUnary_apply]) (fun n => by simp [encUnary_apply])
  have ht := henc.comp_linear hp.fst'
  have hm := ComputableInO.lengthNat.comp_linear hp.snd'
  have hN := henc.comp_linear hn
  have hL := henc.comp_linear ((computableInO_eccUnaryMul (2 * (8 * D.n₀ + 1))).comp_linear hn)
  refine ((ht.prod (hm.prod (hN.prod hL))).of_enc_eq fun _ => rfl).mono 4
    (fun _ => ?_) (fun _ => ?_)
  all_goals unfold eccTailFieldsEncoding; omega

theorem computableInO_eccAdapterFit (D : StrongRecursiveData) :
    ComputableInO (fun p : ℕ × (ℕ × List Bool) =>
      decide (2 * (8 * D.n₀ + 1) * p.1 ≤ p.2.1)) eccTailFieldsEncoding encBool
      (fun p => (eccTailFieldsEncoding p).length) (fun p => (eccTailFieldsEncoding p).length) := by
  have hn := ComputableInO.fst encUnary (encPair encUnary encBits)
  have ht := (ComputableInO.snd encUnary (encPair encUnary encBits)).fst'
  have hL := (computableInO_eccUnaryMul (2 * (8 * D.n₀ + 1))).comp_linear hn
  refine ((computableInO_eccUnaryLe.comp_linear (hL.prod ht)).of_enc_eq fun _ => rfl).mono 2
    (fun _ => ?_) (fun _ => ?_)
  all_goals unfold eccTailFieldsEncoding; omega

/-- The complete accepted-header computation takes linear time and space. -/
theorem computableInO_eccAdapterHeader (D : StrongRecursiveData) :
    ComputableInO (eccAdapterHeader? D) encBits (encOption eccAdapterHeaderEncoding)
      List.length List.length := by
  have hdecode := computableInO_bghsv2DecodeUnary.optionIsSome
  have hfit := (computableInO_eccAdapterFit D).comp_linear computableInO_eccTailFields
  have hheader := (computableInO_eccAdapterHeaderFields D).comp_linear
    computableInO_eccTailFields
  have hs := ComputableInO.some'.comp_linear hheader
  have h := (hdecode.and' hfit).ite hs (ComputableInO.const none)
  refine (h.of_enc_eq fun w => ?_).mono 3 (fun w => ?_) (fun w => ?_)
  · cases hd : bghsv2DecodeUnary w with
    | none => simp [eccAdapterHeader?, hd]
    | some p =>
      obtain ⟨t, u⟩ := p
      by_cases hfit : 2 * (8 * D.n₀ + 1) * dyadicScale u.length ≤ t <;>
        simp [eccAdapterHeader?, eccStarLength_dyadic_eq, eccTailFields, Function.comp_apply,
          hd, hfit]
  all_goals simp only [encBits_apply]; split <;> omega

def eccParityT : Transducer Bool Bool where
  q₀ := false
  step p b := (p ^^ b, [])
  final p := [p]
  length_step_le _ _ := by simp
  length_final_le _ := by simp

theorem eccParityT_run (p : Bool) (w : List Bool) :
    eccParityT.run p w = [p ^^ w.foldr Bool.xor false] := by
  induction w generalizing p with
  | nil => simp [Transducer.run, eccParityT]
  | cons b w ih =>
    rw [Transducer.run_cons]
    change eccParityT.run (p ^^ b) w = [p ^^ (b ^^ w.foldr Bool.xor false)]
    rw [ih, Bool.xor_assoc]

theorem computableInPolyTime_eccParity :
    ComputableInPolyTime (fun n : ℕ => n.bits.foldr Bool.xor false) encNat encBool :=
  (ComputableInDegree.of_transducer eccParityT fun n => by
    rw [show eccParityT.q₀ = false by rfl, eccParityT_run]
    simp [encBool_apply]).computableInPolyTime

theorem eccParity_replicate_false (n : ℕ) : (List.replicate n false).foldr Bool.xor false = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem eccParity_range {d z : ℕ} (hz : z < 2 ^ d) :
    (List.range d).foldr (fun k b => z.testBit k ^^ b) false = z.bits.foldr Bool.xor false := by
  have hlen : z.bits.length ≤ d := by simpa [Nat.size_eq_bits_len] using Nat.size_le.mpr hz
  have hbits : (List.range d).map z.testBit =
      z.bits ++ List.replicate (d - z.bits.length) false := by
    apply List.ext_getElem
    · simp; omega
    · intro n hn _
      simp only [List.getElem_map, List.getElem_range]
      by_cases hi : n < z.bits.length
      · rw [List.getElem_append_left hi, Nat.testBit_eq_inth, List.getI_eq_getElem]
      · rw [List.getElem_append_right (by omega), List.getElem_replicate]
        apply Nat.testBit_eq_false_of_lt
        exact Nat.size_le.mp (by rw [← Nat.size_eq_bits_len]; omega)
  rw [← List.foldr_map, hbits, List.foldr_append, eccParity_replicate_false]

/-- Adapter state stores the running gate index and the four binary header fields. -/
abbrev EccAdapterState := ℕ × EccAdapterHeader

abbrev eccAdapterStateEncoding : EccAdapterState ↪ List Bool :=
  encPair encNat eccAdapterHeaderEncoding

def eccAdapterGateWord (p : EccAdapterState) : List Bool :=
  let (i, t, m, N, L) := p
  let j := i % L
  if i < repeatCount t L * L then
    if j % 2 = 1 then (LayerGate.copy (j / 2)).encode
    else (LayerGate.const ((m &&& ((j / 2) % N)).bits.foldr Bool.xor false)).encode
  else (LayerGate.const false).encode

theorem eccAdapterGateWord_eq (D : StrongRecursiveData) (t m i : ℕ) :
    eccAdapterGateWord (i, t, m, dyadicScale m, eccStarLength D m) =
      (eccStarAdapterGate D t m i).encode := by
  rw [eccStarAdapterGate_eq]
  unfold eccAdapterGateWord
  by_cases h : i < repeatCount t (eccStarLength D m) * eccStarLength D m
  · simp only [h, ite_true]
    split
    · rfl
    · let z := m &&& (((i % eccStarLength D m) / 2) % dyadicScale m)
      have hz : z < 2 ^ dyadicDimension m :=
        Nat.and_le_right.trans_lt (Nat.mod_lt _ (dyadicScale_pos m))
      have he := eccParity_range hz
      simp only [z, Nat.testBit_land] at he
      rw [he]
  · simp [h]

/-- The small binary fields of one gate in the adapter stream. -/
def eccAdapterGateFields (p : EccAdapterState) : ℕ × (ℕ × ℕ) :=
  let (i, t, m, N, L) := p
  let j := i % L
  if i < repeatCount t L * L then
    if j % 2 = 1 then (1, j / 2, 0)
    else (0, ((m &&& ((j / 2) % N)).bits.foldr Bool.xor false).toNat, 0)
  else (0, 0, 0)

theorem computableInPolyTime_eccAdapterGateFields :
    ComputableInPolyTime eccAdapterGateFields eccAdapterStateEncoding
      (encPair encNat (encPair encNat encNat)) := by
  let encH := eccAdapterHeaderEncoding
  let encMN := encPair encNat (encPair encNat encNat)
  let encNL := encPair encNat encNat
  open ComputableInPolyTime in
  have hi := fst encNat encH
  have hh := snd encNat encH
  have ht := (fst encNat encMN).comp hh
  have hmnl := (snd encNat encMN).comp hh
  have hm := (fst encNat encNL).comp hmnl
  have hnL := (snd encNat encNL).comp hmnl
  have hN := hnL.fst'
  have hL := hnL.snd'
  open ComputableInPolyTime in
  have hsum := binary_sub' (binary_add' ht hL) (const 1)
  have hrep := binary_div' hsum hL
  have htotal := binary_mul.comp (hrep.prod hL)
  have hactive := binary_lt' hi htotal
  have hj := binary_mod' hi hL
  have hhalf := binary_div' hj (const 2)
  have hodd := binary_lt' (const 0) (binary_mod' hj (const 2))
  have htag := computableInPolyTime_eccParity.comp (binary_and' hm (binary_mod' hhalf hN))
  have hnat : ComputableInPolyTime Bool.toNat encBool encNat :=
    (ComputableInDegree.of_finite Bool.toNat).computableInPolyTime
  have hzero := const (encIn := eccAdapterStateEncoding) (encOut := encNat) 0
  have hone := const (encIn := eccAdapterStateEncoding) (encOut := encNat) 1
  have hcopy := hone.prod (hhalf.prod hzero)
  have hbit := hzero.prod ((hnat.comp htag).prod hzero)
  have h := hactive.ite (hodd.ite hcopy hbit) (hzero.prod (hzero.prod hzero))
  refine h.of_enc_eq fun ⟨i, t, m, N, L⟩ => ?_
  have ho : 0 < (i % L) % 2 ↔ (i % L) % 2 = 1 := by omega
  by_cases ha : i < (t + L - 1) / L * L <;>
    by_cases hb : i % L % 2 = 1 <;>
    simp [eccAdapterGateFields, Function.comp_apply, repeatCount, ho, ha, hb]

theorem eccAdapterGateWord_eq_fields (p : EccAdapterState) :
    let q := eccAdapterGateFields p
    eccAdapterGateWord p = natField q.1 ++ (natField q.2.1 ++ natField q.2.2) := by
  obtain ⟨i, t, m, N, L⟩ := p
  unfold eccAdapterGateWord eccAdapterGateFields
  dsimp only
  split
  · split
    · simp [LayerGate.encode, List.append_assoc]
    · cases (m &&& (i % L / 2 % N)).bits.foldr Bool.xor false <;>
        simp [LayerGate.encode, List.append_assoc]
  · rfl

theorem computableInPolyTime_eccAdapterGateWord :
    ComputableInPolyTime eccAdapterGateWord eccAdapterStateEncoding encBits := by
  have hb : PolyBounded
      (fun p : ℕ × ℕ × ℕ => (encPair encNat (encPair encNat encNat) p).length)
      (fun p => (encPair encNat (encPair encNat encNat) p).length) :=
    .of_forall_le 1 1 (fun _ => by simp)
  have h := computableInO_encodeGateFields.computableInPolyTime hb hb
  exact (h.comp computableInPolyTime_eccAdapterGateFields).of_enc_eq fun p =>
    congrArg encBits (eccAdapterGateWord_eq_fields p)

theorem eccAdapterGateWord_length (p : EccAdapterState) :
    (eccAdapterGateWord p).length ≤ 2 * p.1.size + 7 := by
  obtain ⟨i, t, m, N, L⟩ := p
  have hf (n : ℕ) : (natField n).length = 2 * n.size + 1 := by
    simp [natField, bghsv2Frame, bghsv2UnaryNat, encodeNat_eq_encNat, Nat.size_eq_bits_len]
    omega
  have hi : (i % L / 2).size ≤ i.size :=
    Nat.size_le_size ((Nat.div_le_self _ _).trans (Nat.mod_le _ _))
  unfold eccAdapterGateWord
  dsimp only
  split
  · split
    · simp only [LayerGate.encode, List.length_append, hf, Nat.size_zero, Nat.size_one]; omega
    · cases (m &&& (i % L / 2 % N)).bits.foldr Bool.xor false <;>
        simp [LayerGate.encode, hf]
  · simp [LayerGate.encode, hf]

def eccAdapterAdvance (p : EccAdapterState) : EccAdapterState :=
  (p.1 + 1, p.2)

theorem eccAdapterAdvance_iterate (n : ℕ) (p : EccAdapterState) :
    eccAdapterAdvance^[n] p = (p.1 + n, p.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

theorem computableInPolyTime_eccAdapterAdvance :
    ComputableInPolyTime eccAdapterAdvance eccAdapterStateEncoding eccAdapterStateEncoding := by
  open ComputableInPolyTime in
  exact ((binary_add' (fst encNat eccAdapterHeaderEncoding) (const 1)).prod
    (snd encNat eccAdapterHeaderEncoding)).of_enc_eq fun _ => rfl

def eccAdapterStream (x : EccAdapterState × ℕ) : List Bool :=
  ((List.range x.2).map fun i => eccAdapterGateWord (x.1.1 + i, x.1.2)).flatten ++ layerTerm

def eccAdapterStreamWidth (x : EccAdapterState × ℕ) : ℕ :=
  (eccAdapterStateEncoding (x.1.1 + x.2, x.1.2)).length

theorem eccAdapterStreamWidth_bounds (x : EccAdapterState × ℕ) {i : ℕ} (hi : i ≤ x.2) :
    (eccAdapterStateEncoding (eccAdapterAdvance^[i] x.1)).length ≤ eccAdapterStreamWidth x := by
  rw [eccAdapterAdvance_iterate]
  have h := Nat.size_le_size (Nat.add_le_add_left hi x.1.1)
  simp only [eccAdapterStreamWidth, eccAdapterStateEncoding, length_encPair,
    encNat_apply, Nat.size_eq_bits_len]
  omega

theorem eccAdapterStream_index_size (x : EccAdapterState × ℕ) {i : ℕ} (hi : i ≤ x.2) :
    (x.1.1 + i).size ≤ eccAdapterStreamWidth x := by
  have hs := eccAdapterStreamWidth_bounds x hi
  rw [eccAdapterAdvance_iterate] at hs
  have hm := length_le_encPair_left encNat eccAdapterHeaderEncoding (x.1.1 + i, x.1.2)
  exact (by
    simpa only [encNat_apply, Nat.size_eq_bits_len, eccAdapterStateEncoding] using hm.trans hs)

theorem eccAdapterStream_length (x : EccAdapterState × ℕ) :
    (eccAdapterStream x).length ≤
      x.2 * (2 * eccAdapterStreamWidth x + 7) + layerTerm.length := by
  unfold eccAdapterStream
  rw [List.length_append, List.length_flatten, List.map_map]
  apply Nat.add_le_add_right
  have h := List.sum_le_sum (l := List.range x.2)
    (f := fun i => (eccAdapterGateWord (x.1.1 + i, x.1.2)).length)
    (g := fun _ => 2 * eccAdapterStreamWidth x + 7) (by
      intro i hi
      have hwidth := eccAdapterStream_index_size x (List.mem_range.mp hi).le
      have hout := eccAdapterGateWord_length (x.1.1 + i, x.1.2)
      change (eccAdapterGateWord (x.1.1 + i, x.1.2)).length ≤ 2 * (x.1.1 + i).size + 7 at hout
      omega)
  change (List.map (fun i => (eccAdapterGateWord (x.1.1 + i, x.1.2)).length)
    (List.range x.2)).sum ≤ _
  simpa using h

/-- Stream one gate per round without retaining or recopying the emitted gate words. -/
theorem computableInO_eccAdapterStream
    : ∃ d : ℕ, ComputableInO eccAdapterStream (encPair eccAdapterStateEncoding encUnary) encBits
      (fun x => (x.2 + 1) * (eccAdapterStreamWidth x + 1) ^ d)
      (fun x => (x.2 + 1) * (eccAdapterStreamWidth x + 1) ^ d) := by
  obtain ⟨cn, dn, kn, Qn, hQn, Mn, hn⟩ :=
    Internal.NormalForm.polyTime computableInPolyTime_eccAdapterAdvance
  obtain ⟨ce, de, ke, Qe, hQe, Me, he⟩ :=
    Internal.NormalForm.polyTime computableInPolyTime_eccAdapterGateWord
  obtain ⟨cf, hf⟩ := computableInTimeAndSpace_of_const
    (encIn := eccAdapterStateEncoding) (encOut := encBits) layerTerm
  let d := dn + de + 1
  let P := fun x : EccAdapterState × ℕ => (eccAdapterStreamWidth x + 1) ^ d
  have hP (x : EccAdapterState × ℕ) : eccAdapterStreamWidth x + 1 ≤ P x :=
    Nat.le_self_pow (by dsimp [d]; omega) _
  have hPn (x : EccAdapterState × ℕ) {i : ℕ} (hi : i ≤ x.2) :
      ((eccAdapterStateEncoding (eccAdapterAdvance^[i] x.1)).length + 1) ^ dn ≤ P x :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right (eccAdapterStreamWidth_bounds x hi) 1) dn).trans
      (Nat.pow_le_pow_right (by omega) (by dsimp [d]; omega))
  have hPe (x : EccAdapterState × ℕ) {i : ℕ} (hi : i ≤ x.2) :
      ((eccAdapterStateEncoding (eccAdapterAdvance^[i] x.1)).length + 1) ^ de ≤ P x :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right (eccAdapterStreamWidth_bounds x hi) 1) de).trans
      (Nat.pow_le_pow_right (by omega) (by dsimp [d]; omega))
  obtain ⟨c, h⟩ := ComputableInTimeAndSpace.iterate_unary_stream_sum
    ⟨kn, Qn, hQn, Mn, fun p => (hn p).computesInTimeAndSpace⟩
    ⟨ke, Qe, hQe, Me, fun p => (he p).computesInTimeAndSpace⟩ hf
    (B := eccAdapterStreamWidth) (Q := fun x => (cn + ce) * P x)
    (R := fun x _ => (cn + ce + 3) * P x)
    (fun x i hi => by
      have h₁ := Nat.mul_le_mul_left cn (hPn x hi.le)
      have h₂ := Nat.mul_le_mul_left ce (hPe x hi.le)
      have h₃ := eccAdapterStreamWidth_bounds x hi.le
      have h₄ := eccAdapterStreamWidth_bounds x (i := i + 1) (by omega)
      have h₅ := hP x
      rw [Nat.add_mul, Nat.add_mul]
      omega)
    (fun x i hi => by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left cn (hPn x hi.le))
        (Nat.mul_le_mul_left ce (hPe x hi.le)))
    (fun x _ hi => eccAdapterStreamWidth_bounds x hi)
  let K := c * (cf + cn + ce + 5) + layerTerm.length + 9
  have hbudget (x : EccAdapterState × ℕ) : 1 ≤ P x := by have := hP x; omega
  have hPW (x : EccAdapterState × ℕ) : P x ≤ (x.2 + 1) * P x := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  refine ⟨d, ?_⟩
  have hbound := ComputableInO.of_bounds h K (T := fun x => (x.2 + 1) * P x)
    (S := fun x => (x.2 + 1) * P x) ?_ ?_ ?_
  · exact hbound.of_enc_eq fun x => by
      simp only [eccAdapterStream, eccAdapterAdvance_iterate, Function.const_apply]
  · intro x
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hp := hP x
    have hcf := Nat.mul_le_mul_left cf (hbudget x)
    rw [Nat.mul_one] at hcf
    have hsum : cf + x.2 * ((cn + ce + 3) * P x) + eccAdapterStreamWidth x + 1 ≤
        (cf + cn + ce + 5) * ((x.2 + 1) * P x) := by
      calc
        _ ≤ cf * P x + x.2 * ((cn + ce + 3) * P x) + P x := by omega
        _ = (cf + x.2 * (cn + ce + 3) + 1) * P x := by ring
        _ ≤ ((cf + cn + ce + 5) * (x.2 + 1)) * P x := by
          apply Nat.mul_le_mul_right
          nlinarith [Nat.zero_le (cf * x.2)]
        _ = _ := by ring
    calc
      _ ≤ c * ((cf + cn + ce + 5) * ((x.2 + 1) * P x)) := Nat.mul_le_mul_left _ hsum
      _ = (c * (cf + cn + ce + 5)) * ((x.2 + 1) * P x) := by ring
      _ ≤ _ := Nat.mul_le_mul (by dsimp [K]; omega) (by omega)

  · intro x
    have hp := hP x
    have hs : 0 + (cn + ce) * P x + eccAdapterStreamWidth x + 1 ≤
        (cf + cn + ce + 5) * ((x.2 + 1) * P x) := by
      calc
        _ ≤ (cn + ce + 1) * P x := by simp only [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ _ := Nat.mul_le_mul (by omega) (hPW x)
    calc
      _ ≤ c * ((cf + cn + ce + 5) * ((x.2 + 1) * P x)) := Nat.mul_le_mul_left _ hs
      _ = (c * (cf + cn + ce + 5)) * ((x.2 + 1) * P x) := by ring
      _ ≤ _ := Nat.mul_le_mul (by dsimp [K]; omega) (by omega)
  · intro x
    simp only [encBits_apply, eccAdapterAdvance_iterate, Function.const_apply]
    have hl := eccAdapterStream_length x
    have hp := hP x
    have hm := Nat.mul_le_mul_left x.2 (show 2 * eccAdapterStreamWidth x + 7 ≤ 7 * P x by omega)
    have he := Nat.mul_le_mul_left layerTerm.length ((hbudget x).trans (hPW x))
    rw [Nat.mul_one] at he
    have hw : x.2 * P x ≤ (x.2 + 1) * P x := Nat.mul_le_mul_right _ (by omega)
    change (eccAdapterStream x).length ≤ _
    calc
      _ ≤ x.2 * (7 * P x) + layerTerm.length := hl.trans (Nat.add_le_add_right hm _)
      _ = 7 * (x.2 * P x) + layerTerm.length := by ring
      _ ≤ 7 * ((x.2 + 1) * P x) + layerTerm.length * ((x.2 + 1) * P x) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hw) he
      _ = (7 + layerTerm.length) * ((x.2 + 1) * P x) := by ring
      _ ≤ _ := Nat.mul_le_mul (by dsimp [K]; omega) (by omega)

/-- The adapter starts at index zero with a unary clock for its `2t` output gates. -/
noncomputable def eccAdapterInit (D : StrongRecursiveData) (w : List Bool) :
    EccAdapterState × ℕ :=
  let h := (eccAdapterHeader? D w).getD (0, 0, 0, 0)
  let t := ((bghsv2DecodeUnary w).getD (0, [])).1
  ((0, h), 2 * t)

theorem computableInO_eccAdapterInit (D : StrongRecursiveData) :
    ComputableInO (eccAdapterInit D) encBits (encPair eccAdapterStateEncoding encUnary)
      List.length List.length := by
  have hh := (computableInO_eccAdapterHeader D).optionGetD (0, 0, 0, 0)
  have hzero : ComputableInO (fun _ : List Bool => (0 : ℕ)) encBits encNat
      List.length List.length := ComputableInO.const 0
  have hn := (computableInO_bghsv2DecodeUnary.optionGetD (0, [])).fst'
  have hclock := (computableInO_eccUnaryMul 2).comp_linear hn
  refine (((hzero.prod hh).prod hclock).of_enc_eq fun _ => rfl).mono 3
    (fun w => ?_) (fun w => ?_)
  all_goals omega

theorem eccAdapterInit_clock_le (D : StrongRecursiveData) (w : List Bool) :
    (eccAdapterInit D w).2 ≤ 2 * w.length := by
  cases h : bghsv2DecodeUnary w with
  | none => simp [eccAdapterInit, h]
  | some p =>
    obtain ⟨t, u⟩ := p
    have hw := bghsv2DecodeUnary_eq_some_iff.mp h
    have hl := congrArg List.length hw
    simp [bghsv2UnaryNat] at hl
    simp [eccAdapterInit, h]
    omega

theorem eccAdapterHeader_bounds (D : StrongRecursiveData) (w : List Bool) :
    let p := (eccAdapterHeader? D w).getD (0, 0, 0, 0)
    p.1 ≤ w.length ∧ p.2.1 ≤ w.length ∧ p.2.2.1 ≤ w.length ∧ p.2.2.2 ≤ w.length := by
  cases h : bghsv2DecodeUnary w with
  | none => simp [eccAdapterHeader?, h]
  | some p =>
    obtain ⟨t, u⟩ := p
    have hw := bghsv2DecodeUnary_eq_some_iff.mp h
    have hl := congrArg List.length hw
    simp [bghsv2UnaryNat] at hl
    by_cases hf : eccStarLength D u.length ≤ t
    · have hN : dyadicScale u.length ≤ eccStarLength D u.length := by
        rw [eccStarLength_dyadic_eq]
        exact Nat.le_mul_of_pos_left _ (by omega)
      simp [eccAdapterHeader?, h, hf]
      omega
    · simp [eccAdapterHeader?, h, hf]

theorem eccAdapterInit_width_le (D : StrongRecursiveData) (w : List Bool) :
    eccAdapterStreamWidth (eccAdapterInit D w) + 1 ≤ 18 * (w.length.log2 + 1) := by
  obtain ⟨ht, hm, hN, hL⟩ := eccAdapterHeader_bounds D w
  have hc := eccAdapterInit_clock_le D w
  have hs : (2 * w.length).size ≤ w.length.size + 1 := by
    have h := Nat.size_le_size (Nat.le_succ (2 * w.length))
    have hbit : Nat.bit true w.length = 2 * w.length + 1 := rfl
    change (2 * w.length).size ≤ (2 * w.length + 1).size at h
    rw [← hbit, Nat.size_bit (by rw [hbit]; omega)] at h
    exact h
  have hclock := (Nat.size_le_size hc).trans hs
  change (2 * ((bghsv2DecodeUnary w).getD (0, [])).1).size ≤ w.length.size + 1 at hclock
  have hlog : w.length.size ≤ w.length.log2 + 1 := by
    by_cases h : w.length = 0
    · simp [h]
    · rw [eccSize_eq_succ_log2 h]
  have ht' := Nat.size_le_size ht
  have hm' := Nat.size_le_size hm
  have hN' := Nat.size_le_size hN
  have hL' := Nat.size_le_size hL
  simp only [eccAdapterStreamWidth, eccAdapterStateEncoding, eccAdapterInit, length_encPair,
    eccAdapterHeaderEncoding, encNat_apply, Nat.size_eq_bits_len, Nat.zero_add] at *
  omega

theorem eccAdapterSegment_eq_stream (D : StrongRecursiveData) (w : List Bool) :
    eccStarAdapterSegment D w =
      if (eccAdapterHeader? D w).isSome then eccAdapterStream (eccAdapterInit D w) else [] := by
  cases hd : bghsv2DecodeUnary w with
  | none => simp [eccStarAdapterSegment, eccAdapterHeader?, hd]
  | some p =>
    obtain ⟨t, u⟩ := p
    by_cases hf : eccStarLength D u.length ≤ t
    · rw [eccStarAdapterSegment_eq D hd hf]
      simp [eccAdapterHeader?, eccAdapterInit, eccAdapterStream, hd, hf, eccAdapterGateWord_eq]
    · simp [eccStarAdapterSegment, eccAdapterHeader?, hd, hf]

/-- The ECC adapter streams the exact encoded layer in quasi-linear time and charged space. -/
theorem computableInO_eccStarAdapterSegment (D : StrongRecursiveData) :
    ∃ d : ℕ, ComputableInO (eccStarAdapterSegment D) encBits encBits
      (fun w => (w.length + 1) * (w.length.log2 + 1) ^ d)
      (fun w => (w.length + 1) * (w.length.log2 + 1) ^ d) := by
  obtain ⟨d, hstream⟩ := computableInO_eccAdapterStream
  have hinit := computableInO_eccAdapterInit D
  have hgood := (computableInO_eccAdapterHeader D).optionIsSome
  have h := hgood.ite (hstream.comp' hinit) (ComputableInO.const [])
  let T := fun w : List Bool => (w.length + 1) * (w.length.log2 + 1) ^ d
  have hlen (w : List Bool) : w.length ≤ T w := by
    have hpow : 1 ≤ (w.length.log2 + 1) ^ d := Nat.one_le_pow _ _ (by omega)
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hpow)
  have hwork (w : List Bool) :
      ((eccAdapterInit D w).2 + 1) * (eccAdapterStreamWidth (eccAdapterInit D w) + 1) ^ d
        ≤ (2 * 18 ^ d) * T w := by
    calc
      _ ≤ (2 * (w.length + 1)) * (18 * (w.length.log2 + 1)) ^ d :=
        Nat.mul_le_mul (by have := eccAdapterInit_clock_le D w; omega)
          (Nat.pow_le_pow_left (eccAdapterInit_width_le D w) d)
      _ = _ := by unfold T; rw [Nat.mul_pow]; ring
  refine ⟨d, (h.of_enc_eq fun w => congrArg encBits (eccAdapterSegment_eq_stream D w)).mono
    (2 * 18 ^ d + 2) (fun w => ?_) (fun w => ?_)⟩
  all_goals
    change w.length + (if (eccAdapterHeader? D w).isSome = true then
      w.length + _ else w.length) ≤ (2 * 18 ^ d + 2) * (T w + 1)
    have hleft := hlen w
    have hright := hwork w
    have hT : (2 * 18 ^ d + 2) * T w ≤ (2 * 18 ^ d + 2) * (T w + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [Nat.add_mul] at hT ⊢
    rw [Nat.add_mul, Nat.one_mul] at hright
    split <;> omega

end PCP.BGHSV05
