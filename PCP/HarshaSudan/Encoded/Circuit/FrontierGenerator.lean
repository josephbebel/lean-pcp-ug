import CslibFrontier.Computability.Circuit.Boolean.Encoding
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

namespace PCP.HarshaSudan.BinaryPolynomial

open Cslib.Circuits Cslib.Circuits.Boolean

def frontierUnaryCode (n : ℕ) : List Bool := List.replicate n true ++ [false]

/-- Serialize one Frontier gate, bounding its references by the allocated wire count. -/
def frontierGateBits (cap : ℕ) (gate : Op × List ℕ) : List Bool :=
  let i := frontierUnaryCode (min cap (gate.2.getD 0 0))
  let j := frontierUnaryCode (min cap (gate.2.getD 1 0))
  match gate.1 with
  | .const b => [!b, false, true, false, false]
  | .not => [true, true, true] ++ (i ++ i)
  | .and => [true, false, false] ++ (i ++ j)
  | .or => [false, false, false] ++ (i ++ j)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierGateBits_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × (Op × List ℕ) =>
      frontierGateBits p.1 p.2)
      (encPair encUnary encGate) encBits := by
  let input := encPair encUnary encGate
  have hcap := fst encUnary encGate
  have hgate := snd encUnary encGate
  have hop := (fst encOp (encList encNat)).comp hgate
  have hargs := (snd encOp (encList encNat)).comp hgate
  have hnat : ComputableInPolyTime frontierUnaryCode encUnary encBits :=
    bitsAppend (bitsReplicate true) (const [false])
  have harg (i : ℕ) := hnat.comp (binary_min_unary' hcap (listGetDWithInput hargs (const i) 0))
  have hand := bitsAppend (const [true, false, false]) (bitsAppend (harg 0) (harg 1))
  have hor := bitsAppend (const [false, false, false]) (bitsAppend (harg 0) (harg 1))
  have hnot := bitsAppend (const [true, true, true]) (bitsAppend (harg 0) (harg 0))
  let gfalse := [true, false, true, false, false]
  let gtrue := [false, false, true, false, false]
  have h := ComputableInPolyTime.ite (decide_eq' hop (const (.const false))) (const gfalse )
    (ComputableInPolyTime.ite (decide_eq' hop (const (.const true))) (const gtrue )
      (ComputableInPolyTime.ite (decide_eq' hop (const .not)) hnot
        (ComputableInPolyTime.ite (decide_eq' hop (const .and)) hand hor)))
  apply h.of_enc_eq
  rintro ⟨cap, op, args⟩
  cases op with
  | const b => cases b <;> rfl
  | not | and | or =>
    cases args with
    | nil => simp [frontierGateBits, frontierUnaryCode, List.append_assoc]
    | cons a args =>
      cases args <;> simp [frontierGateBits, frontierUnaryCode, List.append_assoc]

def frontierCircuitBits (p : ℕ × (List (Op × List ℕ) × List ℕ)) : List Bool :=
  let cap := p.1 + p.2.1.length
  let output := frontierUnaryCode (min cap (p.2.2.getD 0 0))
  frontierUnaryCode (p.2.1.length + 1) ++
    (p.2.1.flatMap (frontierGateBits cap) ++ ([true, false, false] ++ (output ++ output)))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierCircuitBits_computableInPolyTime :
    ComputableInPolyTime frontierCircuitBits
      (encPair encUnary encCode) encBits := by
  let input := encPair encUnary encCode
  have hn := fst encUnary encCode
  have hcode := snd encUnary encCode
  have hgates := (fst (encList encGate) (encList encNat)).comp hcode
  have houtputs := (snd (encList encGate) (encList encNat)).comp hcode
  have hlen := (length_list encGate).comp hgates
  have hcap := unary_add' hn hlen
  have hnat : ComputableInPolyTime frontierUnaryCode encUnary encBits :=
    bitsAppend (bitsReplicate true) (const [false])
  have hheader := hnat.comp (unary_add' hlen (const 1))
  have hbody := flatMapToBitsWithInput
    (f := fun (p : ℕ × (List (Op × List ℕ) × List ℕ)) (g : Op × List ℕ) =>
      frontierGateBits (p.1 + p.2.1.length) g)
    hgates
    (frontierGateBits_computableInPolyTime.comp
      ((hcap.comp (fst input encGate)).prod (snd input encGate)))
  have ho := hnat.comp (binary_min_unary' hcap (listGetDWithInput houtputs (const 0) 0))
  have hlast := bitsAppend (const [true, false, false]) (bitsAppend ho ho)
  apply (bitsAppend hheader (bitsAppend hbody hlast)).of_enc_eq
  intro p
  simp [frontierCircuitBits, frontierUnaryCode, List.append_assoc]

/-- Use a uniform Frontier circuit family as the width-indexed generator read by the verifier. -/
def frontierCircuitGenerator (circuits : (n : ℕ) → Circuit signature n 1)
    (width : List Bool) : List Bool :=
  true :: frontierCircuitBits (width.length, (circuits width.length).code)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierCircuitGenerator_computableInPolyTime
    (circuits : (n : ℕ) → Circuit signature n 1)
    (h : ComputableInPolyTime (fun n => (circuits n).code) encUnary encCode) :
    ComputableInPolyTime (frontierCircuitGenerator circuits) encBits encBits := by
  have hcode := frontierCircuitBits_computableInPolyTime.comp
    (length_bits.prod (h.comp length_bits))
  exact bitsAppend (const [true]) hcode

open Turing.MultiTapeTM in
/-- The emitted gate-count header bounds the size of a uniform circuit family. -/
theorem frontierCircuitGenerator_size_bound (circuits : (n : ℕ) → Circuit signature n 1)
    (h : ComputableInPolyTime (fun n => (circuits n).code) encUnary encCode) :
    ∃ B d : ℕ, ∀ n, (circuits n).size + 1 ≤ B * (n + 1) ^ d := by
  obtain ⟨B, d, hb⟩ :=
    (frontierCircuitGenerator_computableInPolyTime circuits h).polyBounded_length.exists_le
  refine ⟨B, d, fun n => ?_⟩
  have hheader : (circuits n).size + 1 ≤
      (frontierCircuitGenerator circuits (List.replicate n true)).length := by
    rw [frontierCircuitGenerator, List.length_replicate]
    simp only [frontierCircuitBits, frontierUnaryCode,
      List.length_replicate, List.length_cons, List.length_append,
      (circuits n).length_code_fst]
    omega
  exact hheader.trans (by simpa using hb (List.replicate n true))

open Turing.MultiTapeTM Polynomial in
/-- Prefix binding adds one gate per bound input bit while preserving a polynomial gate bound. -/
theorem frontierCircuit_bound_after_binding (circuits : (n : ℕ) → Circuit signature n 1)
    (h : ComputableInPolyTime (fun n => (circuits n).code) encUnary encCode) (K m : ℕ) :
    ∃ z : ℕ, ∀ a n : ℕ, n + 1 ≤ K * (a + 1) ^ m →
      n + ((circuits n).size + 1) ≤ (a + 2) ^ z := by
  obtain ⟨B, d, hB⟩ := frontierCircuitGenerator_size_bound circuits h
  let p : Polynomial ℕ := C K * (X + 1) ^ m + C B * (C K * (X + 1) ^ m) ^ d
  obtain ⟨b, k, hb⟩ := Cslib.polynomiallyBounded_iff_le.mp
    (Cslib.PolynomiallyBounded.polynomial_eval p)
  refine ⟨b + k, fun a n hn => ?_⟩
  have hp : n + ((circuits n).size + 1) ≤ p.eval a := by
    simp only [p, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one]
    exact Nat.add_le_add (Nat.le_of_succ_le hn)
      ((hB n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn d)))
  have hb' : b ≤ (a + 2) ^ b :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  exact hp.trans ((hb a).trans (by
    rw [pow_add]
    exact Nat.mul_le_mul hb' (Nat.pow_le_pow_left (by omega) _)))

end PCP.HarshaSudan.BinaryPolynomial
