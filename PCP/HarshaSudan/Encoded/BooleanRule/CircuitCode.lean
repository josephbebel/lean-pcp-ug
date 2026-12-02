import PCP.HarshaSudan.Encoded.BooleanRule.ArithmeticCircuit
import PCP.HarshaSudan.Encoded.BinaryField.FrontierArithmetic

/-! # Serialized word arithmetic circuits for the color rule

`colorCircuitCode` serializes a `ColorWordCircuit` as a binary word: each node is a pair of a
kind tag (`[]` variable, `[false]` constant, `[true, false]` addition, `[true, true]`
multiplication) and its payload, children paired with the length-delimited pairing `pair`.
`parseColorCircuit` inverts it when its fuel is at least the circuit size, in particular with fuel
equal to the code length (`parseColorCircuit_code`). `evalColorCircuitCode` parses a code and
evaluates it with the encoded quotient-field addition and multiplication;
`evalColorConstraintCode_reflect` shows that on the code of the `φ₁` circuit it computes `φ₁`. -/

namespace PCP.HarshaSudan
section

open PCP.BGHSV05 BinaryPolynomial UniqueGames.DKKMS

namespace ColorWordCircuit

/-- Renames the variables of a circuit along `f : Fin m → Fin n`, keeping every node; used to place
the four color variables into variable slots of the `AP'` rule. -/
def mapVar {m n : ℕ} (f : Fin m → Fin n) : ColorWordCircuit m → ColorWordCircuit n
  | .var i => .var (f i)
  | .const w => .const w
  | .add a b => .add (mapVar f a) (mapVar f b)
  | .mul a b => .mul (mapVar f a) (mapVar f b)

theorem mapVar_poly (lower : List Bool) {m n : ℕ}
    (f : Fin m → Fin n) (c : ColorWordCircuit m) :
    ((mapVar f c).toField lower).poly =
      MvPolynomial.rename f ((c.toField lower).poly) := by
  induction c with
  | var i => simp [mapVar, toField, AlgCircuit.poly, AlgCircuit.toPoly]
  | const w => simp [mapVar, toField, AlgCircuit.poly, AlgCircuit.toPoly]
  | add a b iha ihb =>
    dsimp only [AlgCircuit.poly] at iha ihb
    simp [mapVar, toField, AlgCircuit.poly, AlgCircuit.toPoly, iha, ihb]
  | mul a b iha ihb =>
    dsimp only [AlgCircuit.poly] at iha ihb
    simp [mapVar, toField, AlgCircuit.poly, AlgCircuit.toPoly, iha, ihb]

end ColorWordCircuit

/-- The binary serialization of a circuit: a variable `i` is `wirePair [] (bits of i)`, a constant `w`
is `wirePair [false] w`, and a sum or product is `wirePair tag (wirePair codeA codeB)` with tag `[true, false]`
or `[true, true]`. -/
def colorCircuitCode {n : ℕ} : ColorWordCircuit n → List Bool
  | .var i => wirePair [] (Cslib.BitString.lowBits n i.val)
  | .const w => wirePair [false] w
  | .add a b =>
      wirePair [true, false] (wirePair (colorCircuitCode a) (colorCircuitCode b))
  | .mul a b =>
      wirePair [true, true] (wirePair (colorCircuitCode a) (colorCircuitCode b))

/-- Parses a serialized circuit with the given recursion fuel, returning `none` when the fuel runs
out or a tag is invalid. Variable indices are read modulo `n`. -/
def parseColorCircuit (n : ℕ) : ℕ → List Bool → Option (ColorWordCircuit n)
  | 0, _ => none
  | fuel + 1, z =>
      match wirePairPrefix z with
      | [] =>
          if hn : 0 < n then
            some (.var ⟨Cslib.BitString.lsbValue (wirePairSuffix z) % n, Nat.mod_lt _ hn⟩)
          else none
      | [false] => some (.const (wirePairSuffix z))
      | [true, false] =>
          let p := wirePairSuffix z
          do
            let a ← parseColorCircuit n fuel (wirePairPrefix p)
            let b ← parseColorCircuit n fuel (wirePairSuffix p)
            pure (.add a b)
      | [true, true] =>
          let p := wirePairSuffix z
          do
            let a ← parseColorCircuit n fuel (wirePairPrefix p)
            let b ← parseColorCircuit n fuel (wirePairSuffix p)
            pure (.mul a b)
      | _ => none

theorem colorCircuitCode_length_pos {n : ℕ} (c : ColorWordCircuit n) :
    0 < (colorCircuitCode c).length := by
  cases c <;> simp [colorCircuitCode, wirePair_length]

theorem colorCircuitCode_size_le_length {n : ℕ} (c : ColorWordCircuit n) :
    c.size ≤ (colorCircuitCode c).length := by
  induction c with
  | var i => simp [ColorWordCircuit.size, colorCircuitCode, wirePair_length]; omega
  | const w =>
      simp only [ColorWordCircuit.size, colorCircuitCode, wirePair_length,
        List.length_cons, List.length_nil]
      omega
  | add a b iha ihb =>
      simp only [ColorWordCircuit.size, colorCircuitCode, wirePair_length,
        List.length_cons, List.length_nil]
      omega
  | mul a b iha ihb =>
      simp only [ColorWordCircuit.size, colorCircuitCode, wirePair_length,
        List.length_cons, List.length_nil]
      omega

theorem parseColorCircuit_code {n : ℕ} (c : ColorWordCircuit n) (fuel : ℕ)
    (hf : c.size ≤ fuel) :
    parseColorCircuit n fuel (colorCircuitCode c) = some c := by
  induction c generalizing fuel with
  | var i =>
      cases fuel with
      | zero => simp [ColorWordCircuit.size] at hf
      | succ fuel =>
          have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
          have hi : i.val < 2 ^ n := lt_trans i.isLt Nat.lt_two_pow_self
          simp [colorCircuitCode, parseColorCircuit, hn,
            Cslib.BitString.lsbValue_lowBits hi, Nat.mod_eq_of_lt i.isLt]
  | const w =>
      cases fuel with
      | zero => simp [ColorWordCircuit.size] at hf
      | succ fuel => simp [colorCircuitCode, parseColorCircuit]
  | add a b iha ihb =>
      cases fuel with
      | zero => simp [ColorWordCircuit.size] at hf
      | succ fuel =>
          have ha : a.size ≤ fuel := by
            simp [ColorWordCircuit.size] at hf
            omega
          have hb : b.size ≤ fuel := by
            simp [ColorWordCircuit.size] at hf
            omega
          simp [colorCircuitCode, parseColorCircuit, iha fuel ha, ihb fuel hb]
  | mul a b iha ihb =>
      cases fuel with
      | zero => simp [ColorWordCircuit.size] at hf
      | succ fuel =>
          have ha : a.size ≤ fuel := by
            simp [ColorWordCircuit.size] at hf
            omega
          have hb : b.size ≤ fuel := by
            simp [ColorWordCircuit.size] at hf
            omega
          simp [colorCircuitCode, parseColorCircuit, iha fuel ha, ihb fuel hb]

/-- The `φ₁` circuit `colorConstraintWordCircuit lower` is recovered from its serialization with
fuel equal to the code length. -/
theorem parseColorConstraintCode (lower : List Bool) :
    parseColorCircuit 4 (colorCircuitCode (colorConstraintWordCircuit lower)).length
      (colorCircuitCode (colorConstraintWordCircuit lower)) =
      some (colorConstraintWordCircuit lower) :=
  parseColorCircuit_code _ _
    (colorCircuitCode_size_le_length _)

/-- Evaluates a circuit on input words `values` with the encoded quotient-field programs:
`polyAdd` for sums and `frontierGraphModularMul` modulo `modulus lower` for products. Constants
and inputs may carry trailing zero coefficients. -/
def evalColorWordCircuit (lower : List Bool) {n : ℕ} (values : Fin n → List Bool) :
    ColorWordCircuit n → List Bool
  | .var i => values i
  | .const w => w
  | .add a b =>
      Cslib.AffineDisperser.Li.polyAdd
        (evalColorWordCircuit lower values a) (evalColorWordCircuit lower values b)
  | .mul a b =>
      BinaryPolynomial.frontierGraphModularMul lower
        (evalColorWordCircuit lower values a) (evalColorWordCircuit lower values b)

theorem evalColorWordCircuit_reflect (lower : List Bool)
    {n : ℕ} (values : Fin n → List Bool) (c : ColorWordCircuit n) :
    AdjoinRoot.mk (BinaryPolynomial.modulus lower)
      (BinaryPolynomial.decode (evalColorWordCircuit lower values c)) =
    (c.toField lower).eval
      (fun i => AdjoinRoot.mk (BinaryPolynomial.modulus lower)
        (BinaryPolynomial.decode (values i))) := by
  induction c with
  | var i =>
      simp [evalColorWordCircuit, ColorWordCircuit.toField, PCP.BGHSV05.AlgCircuit.eval]
  | const w =>
      simp [evalColorWordCircuit, ColorWordCircuit.toField, PCP.BGHSV05.AlgCircuit.eval]
  | add a b iha ihb =>
      simp only [evalColorWordCircuit, ColorWordCircuit.toField,
        PCP.BGHSV05.AlgCircuit.eval]
      rw [BinaryPolynomial.decode_frontierPolyAdd,
        map_add, iha, ihb]
  | mul a b iha ihb =>
      simp only [evalColorWordCircuit, ColorWordCircuit.toField,
        PCP.BGHSV05.AlgCircuit.eval]
      rw [BinaryPolynomial.frontierGraphModularMul_reflect, iha, ihb]

/-- Parses `code` with fuel `code.length` and evaluates the result on `values`; returns `[]` when
parsing fails. -/
def evalColorCircuitCode (lower : List Bool) {n : ℕ} (values : Fin n → List Bool)
    (code : List Bool) : List Bool :=
  match parseColorCircuit n code.length code with
  | none => []
  | some c => evalColorWordCircuit lower values c

/-- Over an irreducible modulus of degree at least `12`, evaluating the serialized `φ₁` circuit on
any four input words gives the value of the interpolation polynomial `φ₁` (`colorConstraintPoly`)
at the corresponding quotient-field elements. -/
theorem evalColorConstraintCode_reflect (lower : List Bool)
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (hmonic : (BinaryPolynomial.modulus lower).Monic)
    (hdegree : (BinaryPolynomial.modulus lower).natDegree = lower.length)
    [Fact (Irreducible (BinaryPolynomial.modulus lower))]
    (values : Fin 4 → List Bool) :
    AdjoinRoot.mk (BinaryPolynomial.modulus lower)
      (BinaryPolynomial.decode
        (evalColorCircuitCode lower values
          (colorCircuitCode (colorConstraintWordCircuit lower)))) =
      MvPolynomial.eval
        (fun i => AdjoinRoot.mk (BinaryPolynomial.modulus lower)
          (BinaryPolynomial.decode (values i)))
        (colorConstraintPoly booleanRuleColorProblem
          (booleanRuleTheoremFieldCode (BinaryPolynomial.modulus lower)
            lower.length hcap)
          (booleanRuleProofFieldCode (BinaryPolynomial.modulus lower)
            lower.length hcap)) := by
  rw [evalColorCircuitCode, parseColorConstraintCode,
    evalColorWordCircuit_reflect]
  rw [← PCP.BGHSV05.AlgCircuit.eval_poly]
  rw [colorConstraintWordCircuit_poly lower he hcap hmonic hdegree]

end
end PCP.HarshaSudan
