import PCP.HarshaSudan.Encoded.Circuit.FrontierReader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

namespace PCP.HarshaSudan

open UniqueGames.DKKMS

/-- Read the native Tseitin literal selected by the cube rank, returning its unary wire
number and polarity. The packed inputs are the two input dimensions, circuit bits and rank. -/
def frontierNativeCubeLiteral (j : Fin 3) (bits : List Bool) : List Bool :=
  let params := wirePairPrefix bits
  let rest := wirePairSuffix bits
  let n := (wirePairPrefix params).length * (wirePairSuffix params).length
  let literal := frontierReadCircuitLiteral n (wirePairSuffix rest).length j (wirePairPrefix rest)
  wirePair (List.replicate literal.1 true) [literal.2]

open Turing.MultiTapeTM ComputableInPolyTime in
theorem frontierNativeCubeLiteral_computableInPolyTime (j : Fin 3) :
    ComputableInPolyTime (frontierNativeCubeLiteral j) encBits encBits := by
  have head := wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have hn := unary_mul' (length_bits.comp (head.comp head)) (length_bits.comp (tail.comp head))
  have hr := length_bits.comp (tail.comp tail)
  have hcode := head.comp tail
  have hlit := (frontierReadCircuitLiteral_computableInPolyTime j).comp
    (hn.prod (hr.prod hcode))
  have hwire := (bitsReplicate true).comp ((fst encUnary encBool).comp hlit)
  have hpol := ComputableInPolyTime.ite' ((snd encUnary encBool).comp hlit)
    (const (encOut := encBits) [true]) (const [false])
  apply (wirePair_computableInPolyTime.comp (hwire.prod hpol)).of_enc_eq
  intro bits
  simp only [frontierNativeCubeLiteral, Function.comp_def]
  split <;> simp_all

open BinaryPolynomial Cslib.Circuits Cslib.Circuits.Boolean AroraSafra in
theorem frontierNativeCubeLiteral_code {p aa : ℕ} [NeZero (p * aa)]
    (c : Circuit signature (p * aa) 1) (rank : ℕ) (j : Fin 3) :
    let formula := frontierCircuitThreeCNF c
    let cl := frontierCircuitCNFClauseAtRank c rank
    frontierNativeCubeLiteral j
        (wirePair (wirePair (List.replicate p false) (List.replicate aa false))
          (wirePair (frontierCircuitBits (p * aa, c.code)) (List.replicate rank true))) =
      wirePair (List.replicate (formula.lit j cl).val true) [formula.pol j cl] := by
  simp only [frontierNativeCubeLiteral, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate, frontierReadCircuitLiteral_code, frontierCodeLiteralAtRank_code]
  rfl

/-- Read one literal of the Tseitin clause selected by a cube rank. -/
def frontierCubeLiteral (j : Fin 3) (bits : List Bool) : List Bool :=
  let params := wirePairPrefix bits
  let rest := wirePairSuffix bits
  let code := wirePairPrefix rest
  let selected := (wirePairSuffix rest).length % (3 * (code.takeWhile id).length + 1)
  let inputs := (wirePairPrefix params).length * (wirePairSuffix params).length
  frontierTseitinQuery j (wirePair (List.replicate inputs true) (wirePair code
    (wirePair (List.replicate (selected / 3) true) (List.replicate (selected % 3) true))))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierCubeLiteral_computableInPolyTime (j : Fin 3) :
    ComputableInPolyTime (frontierCubeLiteral j) encBits encBits := by
  have head := wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have pack := wirePair_computableInPolyTime
  have hc := head.comp tail
  have hr := length_bits.comp (tail.comp tail)
  have hn := unary_mul' (length_bits.comp (head.comp head)) (length_bits.comp (tail.comp head))
  have hcount := length_bits.comp (circuitLeadingOnes_computableInPolyTime.comp hc)
  have hsel := unary_mod' hr (unary_add' (unary_mul' (const 3) hcount) (const 1))
  have hg := binary_div' (unary_to_binary.comp hsel) (const 3)
  have hgate := (bitsReplicate true).comp (binary_min_unary' hsel hg)
  have hcl := (bitsReplicate true).comp (unary_mod' hsel (const 3))
  have h := (frontierTseitinQuery_computableInPolyTime j).comp (pack.comp
    (((bitsReplicate true).comp hn).prod (pack.comp (hc.prod (pack.comp (hgate.prod hcl))))))
  exact h.of_enc_eq fun _ => by
    simp only [frontierCubeLiteral, Function.comp_def, min_eq_right (Nat.div_le_self _ _)]

/-- The prover tag or base-grid digit of a wire address. -/
def frontierCubeWireCoordinate (p aa k wire coord : List Bool) : List Bool :=
  List.replicate (if coord.length = 0 then
    (if wire.length < p.length * aa.length then wire.length / aa.length else p.length)
  else
    ((if wire.length < p.length * aa.length then wire.length % aa.length else wire.length) /
      k.length ^ (coord.length - 1)) % k.length) true

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierCubeWireCoordinate_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {p aa k wire coord : α → List Bool}
    (hp : ComputableInPolyTime p enc encBits) (haa : ComputableInPolyTime aa enc encBits)
    (hk : ComputableInPolyTime k enc encBits) (hw : ComputableInPolyTime wire enc encBits)
    (hi : ComputableInPolyTime coord enc encBits) :
    ComputableInPolyTime (fun a => frontierCubeWireCoordinate (p a) (aa a) (k a) (wire a) (coord a))
      enc encBits := by
  have hp' := length_bits.comp hp
  have ha := length_bits.comp haa
  have hw' := length_bits.comp hw
  have hi' := length_bits.comp hi
  have htest := unary_lt' hw' (unary_mul' hp' ha)
  have hdiv := binary_div' (unary_to_binary.comp hw') (unary_to_binary.comp ha)
  have hhead := ComputableInPolyTime.ite' htest (binary_min_unary' hw' hdiv) hp'
  have htail := ComputableInPolyTime.ite' htest (unary_mod' hw' ha) hw'
  have hbase := unary_to_binary.comp (length_bits.comp hk)
  have hpow := binary_pow' hbase (unary_sub' hi' (const 1))
  have hdigit := binary_mod' (binary_div' (unary_to_binary.comp htail) hpow) hbase
  have h := (bitsReplicate true).comp (ComputableInPolyTime.ite'
    (decide_eq' hi' (const 0)) hhead (binary_min_unary' hw' hdigit))
  apply h.of_enc_eq
  intro a
  simp only [frontierCubeWireCoordinate, Function.comp_def, decide_eq_true_eq]
  have hle : ((if (wire a).length < (p a).length * (aa a).length then
      (wire a).length % (aa a).length else (wire a).length) /
        (k a).length ^ ((coord a).length - 1)) % (k a).length ≤ (wire a).length := by
    refine (Nat.mod_le _ _).trans ((Nat.div_le_self _ _).trans ?_)
    split_ifs
    · exact Nat.mod_le _ _
    · exact le_rfl
  rw [min_eq_right hle, min_eq_right (Nat.div_le_self _ _)]


/-- Read one address coordinate and the polarity of the selected literal. -/
def frontierCubeLiteralCoordinate (j : Fin 3) (params k code rank coord : List Bool)
    (reader : List Bool → List Bool := frontierCubeLiteral j) : List Bool :=
  let lit := reader (wirePair params (wirePair code rank))
  wirePair (frontierCubeWireCoordinate (wirePairPrefix params) (wirePairSuffix params) k
    (wirePairPrefix lit) coord) (wirePairSuffix lit)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierCubeLiteralCoordinate_withReader_computableInPolyTime
    {α : Type} {enc : α ↪ List Bool}
    (j : Fin 3) {params k code rank coord : α → List Bool}
    {reader : List Bool → List Bool} (hreader : ComputableInPolyTime reader encBits encBits)
    (hp : ComputableInPolyTime params enc encBits) (hk : ComputableInPolyTime k enc encBits)
    (hc : ComputableInPolyTime code enc encBits) (hr : ComputableInPolyTime rank enc encBits)
    (hi : ComputableInPolyTime coord enc encBits) :
    ComputableInPolyTime (fun a => frontierCubeLiteralCoordinate j
      (params a) (k a) (code a) (rank a) (coord a) reader) enc encBits := by
  have head := wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have pack := wirePair_computableInPolyTime
  have hl := hreader.comp
    (pack.comp (hp.prod (pack.comp (hc.prod hr))))
  have hw := frontierCubeWireCoordinate_computableInPolyTime
    (head.comp hp) (tail.comp hp) hk (head.comp hl) hi
  exact (pack.comp (hw.prod (tail.comp hl))).of_enc_eq fun _ => by
    simp only [frontierCubeLiteralCoordinate, Function.comp_def]

open Turing.MultiTapeTM ComputableInPolyTime in
theorem frontierCubeLiteralCoordinate_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (j : Fin 3) {params k code rank coord : α → List Bool}
    (hp : ComputableInPolyTime params enc encBits) (hk : ComputableInPolyTime k enc encBits)
    (hc : ComputableInPolyTime code enc encBits) (hr : ComputableInPolyTime rank enc encBits)
    (hi : ComputableInPolyTime coord enc encBits) :
    ComputableInPolyTime (fun a => frontierCubeLiteralCoordinate j
      (params a) (k a) (code a) (rank a) (coord a)) enc encBits :=
  frontierCubeLiteralCoordinate_withReader_computableInPolyTime j
    (frontierCubeLiteral_computableInPolyTime j) hp hk hc hr hi

end PCP.HarshaSudan
