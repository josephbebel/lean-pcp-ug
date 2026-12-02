import PCP.HarshaSudan.Encoded.FrontierField.Eval

/-! Word circuits and lifted evaluation for the Frontier color check. -/

namespace PCP.HarshaSudan

open BinaryPolynomial

/-- Arithmetic circuits in the variables `Fin n` with addition, multiplication and constants
given as coefficient words (residues modulo a binary modulus). -/
inductive ColorWordCircuit (n : ℕ)
  | var : Fin n → ColorWordCircuit n
  | const : List Bool → ColorWordCircuit n
  | add : ColorWordCircuit n → ColorWordCircuit n → ColorWordCircuit n
  | mul : ColorWordCircuit n → ColorWordCircuit n → ColorWordCircuit n

namespace ColorWordCircuit

/-- The product of a list of circuits, right-nested, with `1` for the empty list. -/
def listProduct {n : ℕ} : List (ColorWordCircuit n) → ColorWordCircuit n
  | [] => .const [true]
  | c :: cs => .mul c (listProduct cs)

open Cslib.AffineDisperser.Li in
/-- Evaluate a circuit while embedding its constant coefficients into the outer quotient. -/
def frontierEvalLifted {n : ℕ} (outer beta : List Bool) (values : List (List Bool)) :
    ColorWordCircuit n → List Bool
  | .var i => values[i.val]?.getD []
  | .const w => frontierEval outer beta w
  | .add a b => polyAdd (frontierEvalLifted outer beta values a) (frontierEvalLifted outer beta values b)
  | .mul a b => frontierGraphModularMul outer
      (frontierEvalLifted outer beta values a) (frontierEvalLifted outer beta values b)

open Turing.MultiTapeTM in
abbrev frontierLiftedCircuitInput :=
  Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits)
    (encList encBits)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierEvalLifted_computableInPolyTime {n : ℕ} (c : ColorWordCircuit n) :
    ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List (List Bool) => frontierEvalLifted p.1.1 p.1.2 p.2 c)
      frontierLiftedCircuitInput encBits := by
  let fields := Turing.MultiTapeTM.encPair encBits encBits
  let words := encList encBits
  have hf := fst fields words
  induction c with
  | var i =>
    exact ((listGetD (encL := words) (encA := encBits) []).comp
      ((snd fields words).prod (ComputableInPolyTime.const i.val))).of_enc_eq fun _ => rfl
  | const w =>
    exact frontierEval_computableInPolyTime.comp (hf.prod (ComputableInPolyTime.const w))
  | add a b ha hb => exact frontierPolyAdd_computableInPolyTime.comp (ha.prod hb)
  | mul a b ha hb =>
    exact frontierGraphModularMul_computableInPolyTime.comp (hf.fst'.prod (ha.prod hb))

end ColorWordCircuit

/-- The equality term `φ₂ = X₄ - X₅`, written as `X₄ + X₅`, which is the same polynomial in
characteristic `2`. -/
def colorEqualityCircuit : ColorWordCircuit 7 :=
  .add (.var 4) (.var 5)

/-- The coefficient word of the tag `X^(j+1)` for `j : Fin 4`. -/
def colorTagWord (j : Fin 4) : List Bool :=
  List.replicate (j.val + 1) false ++ [true]

/-- The Lagrange denominator `∏_{u ≠ j} (X^(j+1) + X^(u+1))` of the `j`-th tag selector, as a
coefficient word (`colorTagDenominatorWord_paper` identifies it with `∏_{u ≠ j} (t_j - t_u)` in
the quotient field). -/
def colorTagDenominatorWord (j : Fin 4) : List Bool :=
  ((List.finRange 4).filter (· != j)).foldl
    (fun acc u => BinaryPolynomial.mul acc
      (BinaryPolynomial.add (colorTagWord j) (colorTagWord u))) [true]

/-- The Lagrange numerator `∏_{u ≠ j} (X₆ + t_u)` of the `j`-th tag selector, a product of three
linear factors in the seventh variable `t = X₆`. -/
def colorTagNumeratorCircuit (j : Fin 4) : ColorWordCircuit 7 :=
  ColorWordCircuit.listProduct
    (((List.finRange 4).filter (· != j)).map fun u =>
      ColorWordCircuit.add (.var 6) (.const (colorTagWord u)))

end PCP.HarshaSudan
