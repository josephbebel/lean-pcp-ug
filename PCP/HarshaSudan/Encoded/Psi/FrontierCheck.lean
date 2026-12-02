import PCP.HarshaSudan.Encoded.Psi.FrontierInterpolation
import PCP.HarshaSudan.Encoded.Psi.FrontierCircuit
import PCP.HarshaSudan.Encoded.BooleanRule.ColorTable

/-! The Frontier color constraint and residual check. -/

namespace PCP.HarshaSudan

open BinaryPolynomial

open Turing.MultiTapeTM in
abbrev frontierColorQuadEncoding :=
  Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary
    (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary encBits)))

/-- Tabulate the ranks and indicator of each color quadruple in the constraint. -/
def frontierColorQuadTable : List (ℕ × ℕ × ℕ × ℕ × List Bool) :=
  colorQuadCodes.map fun q =>
    (q.1.val, q.2.1.val, q.2.2.1.val, q.2.2.2.val,
      colorRuleIndicatorWord (theoremColorOfCode q.1, proofColorOfCode q.2.1,
        proofColorOfCode q.2.2.1, proofColorOfCode q.2.2.2))

/-- Evaluate the interpolation term indexed by one row of the color table. -/
def frontierColorQuadTerm (inner outer beta : List Bool) (values : List (List Bool))
    (q : ℕ × ℕ × ℕ × ℕ × List Bool) : List Bool :=
  let t := frontierColorLagrange inner outer beta (values[0]?.getD []) 2049 q.1
  let a := frontierColorLagrange inner outer beta (values[1]?.getD []) 4 q.2.1
  let b := frontierColorLagrange inner outer beta (values[2]?.getD []) 4 q.2.2.1
  let c := frontierColorLagrange inner outer beta (values[3]?.getD []) 4 q.2.2.2.1
  let mul := frontierGraphModularMul outer
  mul (frontierEval outer beta q.2.2.2.2) (mul (mul (mul t a) b) c)

open Cslib.AffineDisperser.Li in
/-- Add the term at one row to the constraint accumulator. -/
def frontierColorQuadStep (inner outer beta : List Bool) (values : List (List Bool))
    (acc : List Bool) (q : ℕ × ℕ × ℕ × ℕ × List Bool) : List Bool :=
  polyAdd acc (frontierColorQuadTerm inner outer beta values q)

open Turing.MultiTapeTM in
abbrev frontierColorInput :=
  Turing.MultiTapeTM.encPair
    (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits) encBits)
    (encList encBits)

attribute [local irreducible] frontierColorLagrange frontierColorQuadTable

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierColorQuadStep_computableInPolyTime :
    ComputableInPolyTime
      (fun p : ((((List Bool × List Bool) × List Bool) × List (List Bool)) × List Bool) ×
        (ℕ × ℕ × ℕ × ℕ × List Bool) =>
        frontierColorQuadStep p.1.1.1.2 p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair frontierColorInput encBits)
        frontierColorQuadEncoding) encBits := by
  let state := Turing.MultiTapeTM.encPair frontierColorInput encBits
  let input := Turing.MultiTapeTM.encPair state frontierColorQuadEncoding
  have hp := fst state frontierColorQuadEncoding
  have hq := snd state frontierColorQuadEncoding
  have hf := hp.fst'.fst'
  have ho := hf.fst'.fst'
  have ht (i count : ℕ) {rank : _ → ℕ} (hr : ComputableInPolyTime rank input encUnary) :=
    frontierColorLagrange_computableInPolyTime.comp
      (hf.prod (((listGetD (encL := encList encBits) (encA := encBits) []).comp
        (hp.fst'.snd'.prod (const i))).prod ((const count).prod hr)))
  have ha := ht 0 2049 hq.fst'
  have hb := ht 1 4 hq.snd'.fst'
  have hc := ht 2 4 hq.snd'.snd'.fst'
  have hd := ht 3 4 hq.snd'.snd'.snd'.fst'
  have hi := frontierEval_computableInPolyTime.comp (hf.fst'.prod hq.snd'.snd'.snd'.snd')
  have mul {a b : _ → List Bool} (ha : ComputableInPolyTime a input encBits)
      (hb : ComputableInPolyTime b input encBits) :=
    frontierGraphModularMul_computableInPolyTime.comp (ho.prod (ha.prod hb))
  exact frontierPolyAdd_computableInPolyTime.comp (hp.snd'.prod (mul hi (mul (mul (mul ha hb) hc) hd)))

/-- Scan all interpolation terms of the four-input color constraint. -/
def frontierColorConstraint (inner outer beta : List Bool) (values : List (List Bool)) : List Bool :=
  frontierColorQuadTable.foldl (frontierColorQuadStep inner outer beta values) []

attribute [local irreducible] frontierColorQuadStep

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.AffineDisperser.Li in
theorem frontierColorConstraint_computableInPolyTime :
    ComputableInPolyTime (fun p : ((List Bool × List Bool) × List Bool) × List (List Bool) =>
      frontierColorConstraint p.1.2 p.1.1.1 p.1.1.2 p.2) frontierColorInput encBits := by
  have ho := length_bits.comp (id' (encIn := frontierColorInput)).fst'.fst'.fst'
  unfold frontierColorConstraint
  refine foldlWith_of_bounded_growth
    (id' (encIn := frontierColorInput))
    (const (encOut := encList frontierColorQuadEncoding) frontierColorQuadTable)
    (const (encOut := encBits) []) frontierColorQuadStep_computableInPolyTime
    ho.polyBounded_length ?_
  intro p acc q _
  simp only [encBits_apply, encUnary_apply, List.length_replicate, Function.comp_apply]
  unfold frontierColorQuadStep frontierColorQuadTerm
  dsimp only
  refine (length_polyAdd_le _ _).trans (max_le (Nat.le_add_right _ _) ?_)
  unfold frontierGraphModularMul
  exact (frontierRemainder_length_le p.1.1.1 _).trans (Nat.le_add_left _ _)

/-- Evaluate one lifted tag selector, using Frontier arithmetic for its inverse and numerator. -/
def frontierColorTagSelector (inner outer beta : List Bool) (values : List (List Bool))
    (j : Fin 4) : List Bool :=
  let inverse := frontierModularInverse inner (colorTagDenominatorWord j)
  let numerator := (colorTagNumeratorCircuit j).frontierEvalLifted outer beta values
  frontierGraphModularMul outer (frontierEval outer beta inverse) numerator

attribute [local irreducible] frontierEval
  ColorWordCircuit.frontierEvalLifted

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierColorTagSelector_computableInPolyTime (j : Fin 4) :
    ComputableInPolyTime
      (fun p : List Bool × ((List Bool × List Bool) × List (List Bool)) =>
        frontierColorTagSelector p.1 p.2.1.1 p.2.1.2 p.2.2 j)
      (Turing.MultiTapeTM.encPair encBits ColorWordCircuit.frontierLiftedCircuitInput) encBits := by
  let args := ColorWordCircuit.frontierLiftedCircuitInput
  have hi := fst encBits args
  have ho := snd encBits args
  have hc := frontierModularInverse_computableInPolyTime.comp
    (hi.prod (const (colorTagDenominatorWord j)))
  have hl := frontierEval_computableInPolyTime.comp (ho.fst'.prod hc)
  have hn := (ColorWordCircuit.frontierEvalLifted_computableInPolyTime
    (colorTagNumeratorCircuit j)).comp ho
  exact frontierGraphModularMul_computableInPolyTime.comp (ho.fst'.fst'.prod (hl.prod hn))

open Cslib.AffineDisperser.Li in
/-- Evaluate the four branches of the lifted Ψ rule with Frontier arithmetic. -/
def frontierColorPsiWithCounts (inner outer beta : List Bool) (values : List (List Bool))
    (proofCount theoremCount : ℕ) : List Bool :=
  let term := fun j v => frontierGraphModularMul outer (frontierColorTagSelector inner outer beta values j) v
  let c := term 0 (frontierColorConstraint inner outer beta values)
  let e := term 1 (colorEqualityCircuit.frontierEvalLifted outer beta values)
  let p := term 2 (frontierColorMembership inner outer beta (values[1]?.getD []) proofCount)
  let t := term 3 (frontierColorMembership inner outer beta (values[0]?.getD []) theoremCount)
  polyAdd (polyAdd (polyAdd c e) p) t

def frontierColorPsi (inner outer beta : List Bool) (values : List (List Bool)) : List Bool :=
  frontierColorPsiWithCounts inner outer beta values 4 2049

attribute [local irreducible] frontierColorConstraint frontierColorTagSelector
  frontierColorMembership frontierGraphModularMul colorEqualityCircuit

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierColorPsiTerm_computableInPolyTime (j : Fin 4)
    {g : (((List Bool × List Bool) × List Bool) × List (List Bool)) → List Bool}
    (hg : ComputableInPolyTime g frontierColorInput encBits) :
    ComputableInPolyTime (fun p =>
      frontierGraphModularMul p.1.1.1 (frontierColorTagSelector p.1.2 p.1.1.1 p.1.1.2 p.2 j)
        (g p)) frontierColorInput encBits := by
  have hp := id' (encIn := frontierColorInput)
  have hf := hp.fst'
  have hargs := hf.fst'.prod hp.snd'
  exact frontierGraphModularMul_computableInPolyTime.comp (hf.fst'.fst'.prod
    (((frontierColorTagSelector_computableInPolyTime j).comp (hf.snd'.prod hargs)).prod hg))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierColorPsiWithCounts_computableInPolyTime (proofCount theoremCount : ℕ) :
    ComputableInPolyTime (fun p : ((List Bool × List Bool) × List Bool) × List (List Bool) =>
      frontierColorPsiWithCounts p.1.2 p.1.1.1 p.1.1.2 p.2 proofCount theoremCount)
      frontierColorInput encBits := by
  have hp := id' (encIn := frontierColorInput)
  have hf := hp.fst'
  have hargs := hf.fst'.prod hp.snd'
  have value (i : ℕ) : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List (List Bool) => p.2[i]?.getD [])
      frontierColorInput encBits :=
    ((listGetD (encA := encBits) (encL := encList encBits) []).comp
      (hp.snd'.prod (const i))).of_enc_eq fun _ => rfl
  have member (i count : ℕ) := frontierColorMembership_computableInPolyTime.comp
    (hf.prod ((value i).prod (const count)))
  have c := frontierColorPsiTerm_computableInPolyTime 0 frontierColorConstraint_computableInPolyTime
  have e := frontierColorPsiTerm_computableInPolyTime 1
    ((ColorWordCircuit.frontierEvalLifted_computableInPolyTime colorEqualityCircuit).comp hargs)
  have p := frontierColorPsiTerm_computableInPolyTime 2 (member 1 proofCount)
  have t := frontierColorPsiTerm_computableInPolyTime 3 (member 0 theoremCount)
  have ce := frontierPolyAdd_computableInPolyTime.comp (c.prod e)
  have cep := frontierPolyAdd_computableInPolyTime.comp (ce.prod p)
  unfold frontierColorPsiWithCounts
  dsimp only
  simpa only [Function.comp_def] using frontierPolyAdd_computableInPolyTime.comp (cep.prod t)

open Turing.MultiTapeTM in
theorem frontierColorPsi_computableInPolyTime :
    ComputableInPolyTime (fun p : ((List Bool × List Bool) × List Bool) × List (List Bool) =>
      frontierColorPsi p.1.2 p.1.1.1 p.1.1.2 p.2) frontierColorInput encBits :=
  frontierColorPsiWithCounts_computableInPolyTime 4 2049

open Cslib.AffineDisperser.Li in
/-- Check whether the supplied next answer equals the Frontier Ψ value in the outer quotient. -/
def frontierColorPsiResidual (inner outer beta : List Bool)
    (values : List (List Bool)) (answer : List Bool) : Bool :=
  (polyMod (polyAdd answer (frontierColorPsi inner outer beta values)) (outer ++ [true])).isEmpty

attribute [local irreducible] frontierColorPsi

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierColorPsiResidual_computableInPolyTime :
    ComputableInPolyTime
      (fun p : (((List Bool × List Bool) × List Bool) × List (List Bool)) × List Bool =>
        frontierColorPsiResidual p.1.1.2 p.1.1.1.1 p.1.1.1.2 p.1.2 p.2)
      (Turing.MultiTapeTM.encPair frontierColorInput encBits) encBool := by
  have hp := fst frontierColorInput encBits
  have hv := frontierColorPsi_computableInPolyTime.comp hp
  have hd := frontierPolyAdd_computableInPolyTime.comp ((snd frontierColorInput encBits).prod hv)
  have hm := bitsAppend hp.fst'.fst'.fst' (const [true])
  exact bitsIsEmpty.comp (frontierPolyMod_computableInPolyTime.comp (hd.prod hm))

end PCP.HarshaSudan
