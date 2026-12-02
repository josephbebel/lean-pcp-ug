import PCP.MRTwoQuery.Encoded.Alphabet
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import PCP.EncodedLabelCover.Succinct.CircuitWriter

/-! # Uniform Frontier circuits for the succinct local projection test -/

namespace PCP.MRTwoQuery
open UniqueGames.DKKMS

/-- The Frontier test on a source, fair tape, and two supplied labels. -/
def frontierReaderLocalVerdict (W : Cslib.Complexity.PCPVerifier (List Bool))
    (scale count degree : List Bool → ℕ) (R : ℕ → ℕ) (k : ℕ)
    (p : (List Bool × List Bool) × (List Bool × List Bool)) : Bool :=
  frontierReaderBlockVerdict W scale count degree R k
    (frontierReaderFairContext (fun s => 2^(R s.length)) scale count k p.1,p.2)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderLocalVerdict_runtime_computableInPolyTime
    {scale count degree arity : List Bool → ℕ} {R : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits)
    (ht : ComputableInPolyTime (fun s : List Bool => 2^(R s.length)) encBits encUnary)
    (hk : ComputableInPolyTime arity encBits encUnary) :
    ComputableInPolyTime (fun p : (List Bool × List Bool) × (List Bool × List Bool) =>
      frontierReaderLocalVerdict W scale count degree R (arity p.1.1) p)
      (encPair (encPair encBits encBits) (encPair encBits encBits)) encBool := by
  let words := encPair encBits encBits
  exact (frontierReaderBlockVerdict_runtime_computableInPolyTime hs hc hd hR hW hk).comp
    (((frontierReaderFairContext_runtime_computableInPolyTime ht hs hc hk).comp (fst words words)).prod
      (snd words words))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderLocalVerdict_computableInPolyTime
    {scale count degree : List Bool → ℕ} {R : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits)
    (ht : ComputableInPolyTime (fun s : List Bool => 2^(R s.length)) encBits encUnary) (k : ℕ) :
    ComputableInPolyTime (frontierReaderLocalVerdict W scale count degree R k)
      (encPair (encPair encBits encBits) (encPair encBits encBits)) encBool :=
  (frontierReaderLocalVerdict_runtime_computableInPolyTime hs hc hd hR hW ht (const k)).of_enc_eq
    (fun _ => rfl)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
  Cslib.Complexity.CircuitValue Cslib.Circuits Cslib.Circuits.Boolean in
/-- The uniform Frontier circuit family evaluates the two-label edge test. -/
theorem exists_frontierReaderLocalCircuits
    {scale count degree : List Bool → ℕ} {R : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits)
    (ht : ComputableInPolyTime (fun s : List Bool => 2^(R s.length)) encBits encUnary) (k : ℕ) :
    ∃ circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1,
      ComputableInPolyTime (fun n => (circuits n).code) encUnary encCode ∧
      ∀ p : (List Bool × List Bool) × (List Bool × List Bool),
        let input := encPair (encPair encBits encBits) (encPair encBits encBits) p
        (circuits input.length).eval interpretation (fun i => input[i]) 0 =
          frontierReaderLocalVerdict W scale count degree R k p :=
  exists_uniformCircuits (frontierReaderLocalVerdict_computableInPolyTime hs hc hd hR hW ht k)

open UniqueGames.DKKMS in
/-- Read the local verdict in the existing succinct instance's wire format. -/
def frontierReaderWireVerdict (W : Cslib.Complexity.PCPVerifier (List Bool))
    (scale count degree : List Bool → ℕ) (R : ℕ → ℕ) (k : ℕ) (bits : List Bool) : Bool :=
  let rest := wirePairSuffix bits
  let labels := wirePairSuffix rest
  frontierReaderLocalVerdict W scale count degree R k
    ((wirePairPrefix bits,wirePairPrefix rest),wirePairPrefix labels,wirePairSuffix labels)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierReaderWireVerdict_runtime_computableInPolyTime
    {scale count degree arity : List Bool → ℕ} {R : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits)
    (ht : ComputableInPolyTime (fun s : List Bool => 2^(R s.length)) encBits encUnary)
    (hk : ComputableInPolyTime arity encBits encUnary) :
    ComputableInPolyTime (fun bits => frontierReaderWireVerdict W scale count degree R (arity (wirePairPrefix bits)) bits) encBits encBool := by
  have hf := wirePairPrefix_computableInPolyTime
  have ht' := wirePairSuffix_computableInPolyTime
  have ha := ht'.comp ht'
  exact (frontierReaderLocalVerdict_runtime_computableInPolyTime hs hc hd hR hW ht hk).comp
    ((hf.prod (hf.comp ht')).prod ((hf.comp ha).prod (ht'.comp ha)))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierReaderWireVerdict_computableInPolyTime
    {scale count degree : List Bool → ℕ} {R : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits)
    (ht : ComputableInPolyTime (fun s : List Bool => 2^(R s.length)) encBits encUnary) (k : ℕ) :
    ComputableInPolyTime (frontierReaderWireVerdict W scale count degree R k) encBits encBool :=
  (frontierReaderWireVerdict_runtime_computableInPolyTime hs hc hd hR hW ht (const k)).of_enc_eq
    (fun _ => rfl)

open UniqueGames.DKKMS in
theorem frontierReaderWireVerdict_pair (W : Cslib.Complexity.PCPVerifier (List Bool))
    (scale count degree : List Bool → ℕ) (R : ℕ → ℕ) (k : ℕ)
    (source tape left right : List Bool) :
    frontierReaderWireVerdict W scale count degree R k
      (wirePair source (wirePair tape (wirePair left right))) =
    frontierReaderLocalVerdict W scale count degree R k ((source,tape),left,right) := by
  simp only [frontierReaderWireVerdict,wirePairPrefix_wirePair,wirePairSuffix_wirePair]


/-- The exact length of the packed input `wirePair source (wirePair tape (wirePair leftWord rightWord))`
for full coin tapes and complete labels (`readerCircuitArity_packed`). -/
def readerCircuitArity (scale degree : List Bool → ℕ) (B : ℕ → ℕ) (source : List Bool) : ℕ :=
  2*source.length+2*B source.length+
    2*((degree source+1)^4*readerFieldDegree (scale source))+readerFieldDegree (scale source)+6


open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem readerCircuitArity_computableInPolyTime {scale degree : List Bool → ℕ} {B : ℕ → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime (readerCircuitArity scale degree B) encBits encUnary :=
  unary_add' (unary_add' (unary_add' (unary_add'
    (unary_mul' (const 2) length_bits) (unary_mul' (const 2) (hB.comp length_bits)))
    (unary_mul' (const 2) (readerLeftWidth_computableInPolyTime hs hd)))
    (readerFieldDegree_computableInPolyTime hs)) (const 6)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
  PCP.HarshaSudan.BinaryPolynomial in
/-- Emit Frontier-compiled circuit code in the succinct instance's existing wire format. -/
theorem exists_frontierReaderRuntimeWireCircuitCode
    {scale count degree arity : List Bool → ℕ} {R B : ℕ → ℕ}
    {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits)
    (ht : ComputableInPolyTime (fun s : List Bool => 2^(R s.length)) encBits encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hk : ComputableInPolyTime arity encBits encUnary) :
    ∃ code : List Bool → List Bool, ComputableInPolyTime code encBits encBits ∧
      ∀ source input : List Bool, input.length = readerCircuitArity scale degree B source →
        PCP.Succinct.circuitFamilyAccept (code source, input) =
          frontierReaderWireVerdict W scale count degree R (arity (UniqueGames.DKKMS.wirePairPrefix input)) input := by
  obtain ⟨circuits,hcode,heval⟩ := Cslib.Complexity.CircuitValue.exists_uniformCircuits
    (frontierReaderWireVerdict_runtime_computableInPolyTime hs hc hd hR hW ht hk)
  let code := fun source => PCP.Succinct.writeFrontierCircuitFamily circuits
    (List.replicate (readerCircuitArity scale degree B source) true)
  refine ⟨code,(PCP.Succinct.writeFrontierCircuitFamily_computableInPolyTime circuits hcode).comp
    ((bitsReplicate true).comp (readerCircuitArity_computableInPolyTime hs hd hB)),?_⟩
  intro source input hlen
  have hn : 0 < input.length := by rw [hlen]; unfold readerCircuitArity; omega
  let x : Fin input.length → Bool := fun i => input[i]
  have hx : List.ofFn x = input := List.ofFn_get input
  have hvalue := PCP.Succinct.writeFrontierCircuitFamily_eval circuits hn x
  rw [hx] at hvalue
  change PCP.Succinct.circuitFamilyAccept (PCP.Succinct.writeFrontierCircuitFamily circuits
    (List.replicate (readerCircuitArity scale degree B source) true), input) = _
  rw [← hlen, hvalue]
  exact heval input

section

attribute [local irreducible] frontierReaderWireVerdict

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem exists_frontierReaderWireCircuitCode
    {scale count degree : List Bool → ℕ} {R B : ℕ → ℕ}
    {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits)
    (ht : ComputableInPolyTime (fun s : List Bool => 2^(R s.length)) encBits encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary) (k : ℕ) :
    ∃ code : List Bool → List Bool, ComputableInPolyTime code encBits encBits ∧
      ∀ source input : List Bool, input.length = readerCircuitArity scale degree B source →
        PCP.Succinct.circuitFamilyAccept (code source, input) =
          frontierReaderWireVerdict W scale count degree R k input := by
  obtain ⟨code, hcode, heval⟩ := exists_frontierReaderRuntimeWireCircuitCode hs hc hd hR hW ht hB
    (const (encIn := encBits) (encOut := encUnary) k)
  exact ⟨code, hcode, heval⟩

end

theorem readerCircuitArity_packed (scale degree : List Bool → ℕ) (B : ℕ → ℕ)
    (source : List Bool) (coins : Fin (B source.length) → Bool)
    (left : Fin ((degree source+1)^4*readerFieldDegree (scale source)) → Bool)
    (right : Fin (readerFieldDegree (scale source)) → Bool) :
    (wirePair source (wirePair (List.ofFn coins) (wirePair (List.ofFn left) (List.ofFn right)))).length =
      readerCircuitArity scale degree B source := by
  simp only [wirePair_length,List.length_ofFn,readerCircuitArity]
  omega


attribute [local irreducible] frontierReaderWordGraph frontierReaderBlockVerdict
  frontierReaderFairContext

open Turing.MultiTapeTM Cslib.Complexity.CircuitValue Cslib.Circuits Cslib.Circuits.Boolean in
/-- Uniform Frontier circuits decide the local predicate of the Frontier projection graph. -/
theorem exists_uniform_frontier_circuitReader (ε : ℝ) (hε : 0<ε) (hε1 : ε≤1) :
    ∃ (count : List Bool → ℕ) (t : ℕ) (R : ℕ → ℕ) (W : Cslib.Complexity.PCPVerifier (List Bool))
      (margin : ℕ) (B : ℕ → ℕ) (C : ℝ)
      (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1),
      ComputableInPolyTime count encBits encUnary ∧ 0<t ∧ ComputableInPolyTime R encUnary encUnary ∧
      W.PolyTime encBits ∧ ComputableInPolyTime (fun source : List Bool => 2^(R source.length)) encBits encUnary ∧
      ComputableInPolyTime B encUnary encUnary ∧
      ComputableInPolyTime (fun source : List Bool => 2^(B source.length)) encBits encUnary ∧ 0<C ∧
      (∀ n : ℕ, (B n:ℝ) ≤ C*PCP.logInputSize n) ∧
      ComputableInPolyTime (fun n => (circuits n).code) encUnary encCode ∧
      (let scale := fun source : List Bool => 5+Nat.clog 2 (count source)+16*t+margin
       let degree := fun source => (16*t+1)*(readerGridDimension (scale source) (count source)*(scale source-1))
       ComputableInPolyTime scale encBits encUnary ∧ ComputableInPolyTime degree encBits encUnary ∧
       ComputableInPolyTime (readerProofLength scale count (fun source => 2^(R source.length)) degree) encBits encUnary ∧
       ComputableInPolyTime (frontierReaderFairContext (fun source => 2^(R source.length)) scale count (16*t))
         (encPair encBits encBits) (encPair encBits encUnary) ∧
       ComputableInPolyTime (frontierReaderBlockQueries scale count degree R W (16*t))
         (encPair encBits encUnary) (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) ∧
       ComputableInPolyTime (frontierReaderProjection W scale count degree R (16*t))
         (encPair (encPair encBits encUnary) encBits) encBits ∧
       ∀ (source : List Bool) ,
         ∃ hpos : 0 < readerEdgeCount (2^(R source.length)) (scale source) (count source) (16*t),
           let G := frontierReaderWordGraph W scale count degree R (16*t) source hpos (B source.length)
           (source ∈ PCP.HarshaSudan.frontierThreeSATLanguage → G.CompletelySatisfiable) ∧
           (source ∉ PCP.HarshaSudan.frontierThreeSATLanguage → G.ValueAtMost ε) ∧
           ∀ left right (tape : Fin (B source.length) → Bool),
             let input := encPair (encPair encBits encBits) (encPair encBits encBits)
               ((source,List.ofFn tape),List.ofFn (left (G.left tape)),List.ofFn (right (G.right tape)))
             (circuits input.length).eval interpretation (fun i => input[i]) 0 = true ↔
               G.SatisfiesEdge (left,right) tape) := by
  obtain ⟨count,t,R,W,margin,B,C,hc,ht,hR,hW,htapes,hB,hfull,hC,hlog,hs,hd,
    hlen,hcontext,hquery,hproj,hsource⟩ := exists_uniform_frontier_wordProjectionReader ε hε hε1
  obtain ⟨circuits,hcode,heval⟩ := exists_frontierReaderLocalCircuits hs hc hd hR hW htapes (16*t)
  refine ⟨count,t,R,W,margin,B,C,circuits,hc,ht,hR,hW,htapes,hB,hfull,hC,hlog,hcode,
    hs,hd,hlen,hcontext,hquery,hproj,?_⟩
  intro source
  obtain ⟨hpos,hyes,hno⟩ := hsource source
  refine ⟨hpos,hyes,hno,?_⟩
  intro left right tape
  let scale := fun s : List Bool => 5+Nat.clog 2 (count s)+16*t+margin
  let degree := fun s => (16*t+1)*(readerGridDimension (scale s) (count s)*(scale s-1))
  let G := frontierReaderWordGraph W scale count degree R (16*t) source hpos (B source.length)
  let p := ((source,List.ofFn tape),List.ofFn (left (G.left tape)),List.ofFn (right (G.right tape)))
  let input := encPair (encPair encBits encBits) (encPair encBits encBits) p
  change (circuits input.length).eval interpretation (fun i => input[i]) 0 = true ↔
    G.SatisfiesEdge (left,right) tape
  rw [show (circuits input.length).eval interpretation (fun i => input[i]) 0 =
    frontierReaderLocalVerdict W scale count degree R (16*t) p from heval p]
  exact (frontierReaderWordGraph_satisfies_iff W scale count degree R (16*t) source hpos
    (B source.length) left right tape).symm

end PCP.MRTwoQuery
