import PCP.MRTwoQuery.Encoded.Sampling
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-! # A length-only Frontier coin budget -/

namespace PCP.MRTwoQuery


open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem readerEdgeTapeLength_frontierRuntimeBudget {tapes scale count arity : List Bool → ℕ}
    (htapes : ComputableInPolyTime tapes encBits encUnary)
    (hscale : ComputableInPolyTime scale encBits encUnary)
    (hcount : ComputableInPolyTime count encBits encUnary)
    (hk : ComputableInPolyTime arity encBits encUnary) :
    ∃ (B : ℕ → ℕ) (C : ℝ), ComputableInPolyTime B encUnary encUnary ∧
      ComputableInPolyTime (fun source : List Bool => 2^(B source.length)) encBits encUnary ∧ 0<C ∧
      (∀ source, readerEdgeTapeLength tapes scale count (arity source) source ≤ B source.length) ∧
      ∀ n : ℕ, (B n:ℝ) ≤ C*PCP.logInputSize n := by
  have hcensus := unary_max' (readerEdgeCount_runtime_computableInPolyTime htapes hscale hcount hk) (const 1)
  obtain ⟨A,d,hAd⟩ := hcensus.polyBounded_length.exists_le
  let a := Nat.clog 2 (A+1)
  let B := fun n : ℕ => a+d*(Nat.clog 2 (max n 2)+1)
  have hB : ComputableInPolyTime B encUnary encUnary := by
    have hn := unary_max' (id' (encIn := encUnary)) (const 2)
    have hl := binary_clog_two.comp (unary_to_binary.comp hn)
    exact unary_add' (const a) (unary_mul' (const d) (unary_add' hl (const 1)))
  have hpow (n : ℕ) : 2^(B n) ≤ 2^a*(4*max n 2)^d := by
    dsimp only [B]
    rw [Nat.mul_comm d (Nat.clog 2 (max n 2)+1),pow_add,pow_mul]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    rw [pow_succ]
    have hh := PCP.HarshaSudan.AroraSudan.two_pow_clog_le (max n 2) (by omega)
    omega
  have hfull : ComputableInPolyTime (fun source : List Bool => 2^(B source.length)) encBits encUnary :=
    binary_to_unary_bounded (binary_two_pow.comp (hB.comp length_bits))
      (unary_mul' (const (2^a)) ((unary_pow d).comp
        (unary_mul' (const 4) (unary_max' length_bits (const 2)))))
      (fun source => hpow source.length)
  refine ⟨B,(a:ℝ)+3*d+1,hB,hfull,by positivity,?_,?_⟩
  · intro source
    apply Nat.clog_le_of_le_pow
    have hh := hAd source
    simp only [encUnary_apply,List.length_replicate,encBits_apply] at hh
    have hcoeff : A ≤ 2^a := (by omega : A ≤ A+1).trans (Nat.le_pow_clog (by decide) (A+1))
    have hinput : source.length+1 ≤ 2^(Nat.clog 2 (max source.length 2)+1) := by
      rw [pow_succ]
      have hm := Nat.le_pow_clog (by decide : 1<2) (max source.length 2)
      omega
    calc
      max (readerEdgeCount (tapes source) (scale source) (count source) (arity source)) 1 ≤
          A*(source.length+1)^d := hh
      _ ≤ 2^a*(2^(Nat.clog 2 (max source.length 2)+1))^d :=
        Nat.mul_le_mul hcoeff (Nat.pow_le_pow_left hinput d)
      _ = 2^(B source.length) := by
        rw [← pow_mul,← pow_add]
        congr 1
        dsimp only [B]
        ring
  · intro n
    let ell := PCP.logInputSize n
    have hell : 1≤ell := by
      have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
      change 1 ≤ Real.log ((max n 2:ℕ):ℝ)/Real.log 2
      rw [le_div_iff₀ hlog2,one_mul]
      apply Real.log_le_log (by norm_num)
      exact_mod_cast (le_max_right n 2)
    have hclog : (Nat.clog 2 (max n 2):ℝ) ≤ ell+1 := by
      have heq : Nat.clog 2 (max n 2)=⌈ell⌉₊ := by
        rw [← Real.natCeil_logb_natCast]
        rfl
      rw [heq]
      exact (Nat.ceil_lt_add_one (by linarith : 0≤ell)).le
    have ha := mul_le_mul_of_nonneg_left hell (Nat.cast_nonneg a)
    have hd := mul_le_mul_of_nonneg_left hclog (Nat.cast_nonneg d)
    have hdell := mul_le_mul_of_nonneg_left hell (Nat.cast_nonneg d)
    dsimp only [B]
    push_cast
    nlinarith only [hell,ha,hd,hdell]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem readerEdgeTapeLength_frontierBudget {tapes scale count : List Bool → ℕ}
    (htapes : ComputableInPolyTime tapes encBits encUnary)
    (hscale : ComputableInPolyTime scale encBits encUnary)
    (hcount : ComputableInPolyTime count encBits encUnary) (k : ℕ) :
    ∃ (B : ℕ → ℕ) (C : ℝ), ComputableInPolyTime B encUnary encUnary ∧
      ComputableInPolyTime (fun source : List Bool => 2^(B source.length)) encBits encUnary ∧ 0<C ∧
      (∀ source, readerEdgeTapeLength tapes scale count k source ≤ B source.length) ∧
      ∀ n : ℕ, (B n:ℝ) ≤ C*PCP.logInputSize n :=
  readerEdgeTapeLength_frontierRuntimeBudget htapes hscale hcount (const k)


theorem frontierReaderFairVerdict_prefix (W : Cslib.Complexity.PCPVerifier (List Bool))
    (scale count degree : List Bool → ℕ) (R : ℕ → ℕ) (k : ℕ)
    (source tape proof : List Bool) :
    frontierReaderFairVerdict W scale count degree R k (source,
      tape.take (readerEdgeTapeLength (fun s => 2^(R s.length)) scale count k source),proof) =
      frontierReaderFairVerdict W scale count degree R k (source,tape,proof) := by
  simp only [frontierReaderFairVerdict,List.take_take,min_self]

attribute [local irreducible] frontierReaderFairVerdict

open Turing.MultiTapeTM in
/-- The Frontier fair-coin reader with a length-only logarithmic tape budget. -/
theorem exists_uniform_frontier_logReader (ε : ℝ) (hε : 0<ε) (hε1 : ε≤1) :
    ∃ (count : List Bool → ℕ) (t : ℕ) (R : ℕ → ℕ) (W : Cslib.Complexity.PCPVerifier (List Bool))
      (margin : ℕ) (B : ℕ → ℕ) (C : ℝ),
      ComputableInPolyTime count encBits encUnary ∧ 0<t ∧ ComputableInPolyTime R encUnary encUnary ∧
      W.PolyTime encBits ∧ ComputableInPolyTime (fun source : List Bool => 2^(R source.length)) encBits encUnary ∧
      ComputableInPolyTime B encUnary encUnary ∧
      ComputableInPolyTime (fun source : List Bool => 2^(B source.length)) encBits encUnary ∧ 0<C ∧
      (∀ n : ℕ, (B n:ℝ) ≤ C*PCP.logInputSize n) ∧
      (let scale := fun source : List Bool => 5+Nat.clog 2 (count source)+16*t+margin
       let degree := fun source => (16*t+1)*(readerGridDimension (scale source) (count source)*(scale source-1))
       ComputableInPolyTime scale encBits encUnary ∧ ComputableInPolyTime degree encBits encUnary ∧
       (∀ source, readerEdgeTapeLength (fun s => 2^(R s.length)) scale count (16*t) source ≤ B source.length) ∧
       ComputableInPolyTime (readerProofLength scale count (fun source => 2^(R source.length)) degree) encBits encUnary ∧
       ComputableInPolyTime (frontierReaderFairVerdict W scale count degree R (16*t))
         (encPair encBits (encPair encBits encBits)) encBool ∧
       ∀ (source : List Bool) [DecidableEq (ReaderField (scale source))],
         0 < readerEdgeCount (2^(R source.length)) (scale source) (count source) (16*t) ∧
         (source ∈ PCP.HarshaSudan.frontierThreeSATLanguage →
           ∃ proof : List Bool,
             proof.length=readerProofLength scale count (fun s => 2^(R s.length)) degree source ∧
             ∀ tape : Fin (B source.length) → Bool,
               frontierReaderFairVerdict W scale count degree R (16*t) (source,List.ofFn tape,proof) = true) ∧
         (source ∉ PCP.HarshaSudan.frontierThreeSATLanguage →
           ∀ proof : List Bool,
             Probability.eventProb (fun tape : Fin (B source.length) → Bool =>
               frontierReaderFairVerdict W scale count degree R (16*t) (source,List.ofFn tape,proof) = true) ≤ ε)) := by
  obtain ⟨count,t,R,W,margin,hcount,ht,hR,hW,htapes,hreader⟩ :=
    exists_uniform_frontier_fairReader ε hε hε1
  let scale := fun source : List Bool => 5+Nat.clog 2 (count source)+16*t+margin
  let degree := fun source => (16*t+1)*(readerGridDimension (scale source) (count source)*(scale source-1))
  dsimp only at hreader
  obtain ⟨hscale,hdegree,_,hlength,hpred,hsource⟩ := hreader
  obtain ⟨B,C,hB,hfull,hC,hdom,hlog⟩ := readerEdgeTapeLength_frontierBudget htapes hscale hcount (16*t)
  refine ⟨count,t,R,W,margin,B,C,hcount,ht,hR,hW,htapes,hB,hfull,hC,hlog,
    hscale,hdegree,hdom,hlength,hpred,?_⟩
  intro source _
  obtain ⟨hpos,hyes,hno⟩ := hsource source
  refine ⟨hpos,?_,?_⟩
  · intro hsat
    obtain ⟨proof,hlen,hall⟩ := hyes hsat
    refine ⟨proof,hlen,?_⟩
    intro tape
    let r := readerEdgeTapeLength (fun s => 2^(R s.length)) scale count (16*t) source
    have hpref : ((List.ofFn tape).take r).length=r := by
      simp only [List.length_take,List.length_ofFn]
      exact Nat.min_eq_left (hdom source)
    have hh := hall (Cslib.BitString.ofList r ((List.ofFn tape).take r))
    change frontierReaderFairVerdict W scale count degree R (16*t)
      (source,List.ofFn (Cslib.BitString.ofList r ((List.ofFn tape).take r)),proof) = true at hh
    rw [Cslib.BitString.ofFn_ofList hpref] at hh
    rw [frontierReaderFairVerdict_prefix] at hh
    exact hh
  · intro hnot proof
    have heq := PCP.HarshaSudan.BinaryPolynomial.sourceCoinEvent_take (hdom source)
      (fun tape => frontierReaderFairVerdict W scale count degree R (16*t) (source,tape,proof) = true)
    have heq' : Probability.eventProb (fun tape : Fin (B source.length) → Bool =>
        frontierReaderFairVerdict W scale count degree R (16*t) (source,List.ofFn tape,proof) = true) =
        Probability.eventProb (fun tape : Fin (readerEdgeTapeLength (fun s => 2^(R s.length))
          scale count (16*t) source) → Bool =>
          frontierReaderFairVerdict W scale count degree R (16*t) (source,List.ofFn tape,proof) = true) := by
      convert heq using 1
      apply congrArg Probability.eventProb
      funext tape
      exact congrArg (fun b : Bool => b = true)
        (frontierReaderFairVerdict_prefix W scale count degree R (16*t) source (List.ofFn tape) proof).symm
    exact heq'.trans_le (hno hnot proof)

end PCP.MRTwoQuery

