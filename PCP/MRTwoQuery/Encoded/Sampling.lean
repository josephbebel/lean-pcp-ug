import PCP.MRTwoQuery.Encoded.Correctness

/-! # Fair-bit sampling of Frontier reader edges -/

namespace PCP.MRTwoQuery
open PCP.HarshaSudan.AroraSudan

/-- The number `⌈log₂ (max N 1)⌉` of fair bits the edge sampler reads, where `N` is the number of
constrained edges. -/
def readerEdgeTapeLength (tapes scale count : List Bool → ℕ) (k : ℕ) (source : List Bool) : ℕ :=
  Nat.clog 2 (max (readerEdgeCount (tapes source) (scale source) (count source) k) 1)


open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem readerEdgeCount_runtime_computableInPolyTime {α : Type} {input : α ↪ List Bool}
    {tapes scale count arity : α → ℕ} (ht : ComputableInPolyTime tapes input encUnary)
    (hs : ComputableInPolyTime scale input encUnary) (hc : ComputableInPolyTime count input encUnary)
    (hk : ComputableInPolyTime arity input encUnary) :
    ComputableInPolyTime (fun s => readerEdgeCount (tapes s) (scale s) (count s) (arity s))
      input encUnary :=
  unary_mul' (readerLeftCount_computableInPolyTime hs hc ht)
    (readerConstrainedLabelCount_runtime_computableInPolyTime hs hk)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem readerEdgeCount_computableInPolyTime {α : Type} {input : α ↪ List Bool}
    {tapes scale count : α → ℕ} (ht : ComputableInPolyTime tapes input encUnary)
    (hs : ComputableInPolyTime scale input encUnary) (hc : ComputableInPolyTime count input encUnary)
    (k : ℕ) :
    ComputableInPolyTime (fun s => readerEdgeCount (tapes s) (scale s) (count s) k) input encUnary :=
  readerEdgeCount_runtime_computableInPolyTime ht hs hc (const k)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem readerEdgeTapeLength_computableInPolyTime {tapes scale count : List Bool → ℕ}
    (ht : ComputableInPolyTime tapes encBits encUnary) (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary) (k : ℕ) :
    ComputableInPolyTime (readerEdgeTapeLength tapes scale count k) encBits encUnary :=
  binary_clog_two.comp (unary_to_binary.comp
    (unary_max' (readerEdgeCount_computableInPolyTime ht hs hc k) (const 1)))

/-- Sample a numbered edge from a binary tape. -/
def frontierReaderEdgeSampleIndex (tapes scale count : List Bool → ℕ) (k : ℕ)
    (p : List Bool × List Bool) : ℕ :=
  let n := max (readerEdgeCount (tapes p.1) (scale p.1) (count p.1) k) 1
  min (Turing.MultiTapeTM.ofBits p.2) (2^(Nat.clog 2 n)) % n

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderEdgeSampleIndex_runtime_computableInPolyTime {tapes scale count arity : List Bool → ℕ}
    (ht : ComputableInPolyTime tapes encBits encUnary) (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hk : ComputableInPolyTime arity encBits encUnary) :
    ComputableInPolyTime (fun p : List Bool × List Bool =>
      frontierReaderEdgeSampleIndex tapes scale count (arity p.1) p)
      (encPair encBits encBits) encUnary := by
  have hx := fst encBits encBits
  have hn := unary_max' ((readerEdgeCount_runtime_computableInPolyTime ht hs hc hk).comp hx) (const 1)
  have hcap := unary_pow_clog_const hn 2 2
  have hvalue := bitsToNat.comp (snd encBits encBits)
  apply (unary_mod' (hcap.binary_min_unary' hvalue) hn).of_enc_eq
  intro p
  simp only [frontierReaderEdgeSampleIndex,Function.comp_def,Nat.min_comm]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderEdgeSampleIndex_computableInPolyTime {tapes scale count : List Bool → ℕ}
    (ht : ComputableInPolyTime tapes encBits encUnary) (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary) (k : ℕ) :
    ComputableInPolyTime (frontierReaderEdgeSampleIndex tapes scale count k)
      (encPair encBits encBits) encUnary :=
  (frontierReaderEdgeSampleIndex_runtime_computableInPolyTime ht hs hc
    (const (encIn := encBits) (encOut := encUnary) k)).of_enc_eq (fun _ => rfl)

theorem frontierReaderEdgeSampleIndex_reflect (tapes scale count : List Bool → ℕ) (k : ℕ)
    (source : List Bool) (hpos : 0 < readerEdgeCount (tapes source) (scale source) (count source) k)
    (tape : Fin (readerEdgeTapeLength tapes scale count k source) → Bool) :
    frontierReaderEdgeSampleIndex tapes scale count k (source,List.ofFn tape) =
      Turing.MultiTapeTM.ofBits (List.ofFn tape)%readerEdgeCount (tapes source) (scale source) (count source) k := by
  have hn : max (readerEdgeCount (tapes source) (scale source) (count source) k) 1=
      readerEdgeCount (tapes source) (scale source) (count source) k := max_eq_left hpos
  have hbits : Turing.MultiTapeTM.ofBits (List.ofFn tape) < 2^(readerEdgeTapeLength tapes scale count k source) := by
    simpa only [List.length_ofFn] using Turing.MultiTapeTM.ofBits_lt_two_pow (List.ofFn tape)
  simp only [readerEdgeTapeLength,hn] at hbits
  simp only [frontierReaderEdgeSampleIndex,hn]
  exact congrArg (fun n => n%readerEdgeCount (tapes source) (scale source) (count source) k) (min_eq_left hbits.le)

/-- Under fair bits of the sampler's length, every event of the sampled edge index has at most
twice its probability under the uniform distribution on edges. -/
theorem frontierReaderEdgeSampleIndex_eventProb (tapes scale count : List Bool → ℕ) (k : ℕ)
    (source : List Bool) (hpos : 0 < readerEdgeCount (tapes source) (scale source) (count source) k)
    (P : ℕ → Prop) :
    Probability.eventProb (fun tape : Fin (readerEdgeTapeLength tapes scale count k source) → Bool =>
      P (frontierReaderEdgeSampleIndex tapes scale count k (source,List.ofFn tape))) ≤
        2*Probability.eventProb (fun index : Fin (readerEdgeCount (tapes source) (scale source) (count source) k) => P index.val) := by
  classical
  let N := readerEdgeCount (tapes source) (scale source) (count source) k
  have hr : readerEdgeTapeLength tapes scale count k source=Nat.clog 2 N := by
    simp only [readerEdgeTapeLength,max_eq_left (show 1 ≤ readerEdgeCount (tapes source) (scale source) (count source) k from hpos),N]
  simp_rw [frontierReaderEdgeSampleIndex_reflect tapes scale count k source hpos]
  have heq : Probability.eventProb (fun tape : Fin (readerEdgeTapeLength tapes scale count k source) → Bool =>
      P (Turing.MultiTapeTM.ofBits (List.ofFn tape)%N)) =
      Probability.eventProb (fun i : Fin (2^(readerEdgeTapeLength tapes scale count k source)) => P (i.val%N)) := by
    apply Probability.eventProb_equiv (Cslib.BitString.equivFin _)
    intro tape
    simp only [Turing.MultiTapeTM.ofBits_ofFn]
  rw [heq,hr,eventProb_eq_card_div',eventProb_eq_card_div']
  simp only [Fintype.card_fin]
  let H := 2^(Nat.clog 2 N)
  let e := (Finset.univ.filter (fun i : Fin N => P i.val)).card
  have hcount := card_preimage_mod_le H N hpos (fun i : Fin N => P i.val)
  have hcover : N ≤ H := Nat.le_pow_clog (by decide) N
  have hfactor : (H/N+1)*N ≤ 2*H := by
    have hdiv := Nat.div_mul_le_self H N
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hNR : (0:ℝ)<N := by exact_mod_cast hpos
  have hHR : (0:ℝ)<H := by dsimp only [H]; positivity
  calc
    _ ≤ ((e*(H/N+1):ℕ):ℝ)/H :=
      (div_le_div_iff_of_pos_right hHR).mpr (by exact_mod_cast hcount)
    _ ≤ 2*((e:ℝ)/N) := by
      rw [← mul_div_assoc,div_le_div_iff₀ hHR hNR]
      have hfactorR : ((H/N+1:ℕ):ℝ)*N ≤ 2*H := by exact_mod_cast hfactor
      have hh := mul_le_mul_of_nonneg_left hfactorR (Nat.cast_nonneg e)
      push_cast at hh ⊢
      nlinarith only [hh]


/-- Evaluate the Frontier filtered edge verdict on fair binary coins. -/
def frontierReaderFairVerdict (W : Cslib.Complexity.PCPVerifier (List Bool))
    (scale count degree : List Bool → ℕ) (R : ℕ → ℕ) (k : ℕ)
    (p : List Bool × (List Bool × List Bool)) : Bool :=
  let tapes := fun s : List Bool => 2^(R s.length)
  let tape := p.2.1.take (readerEdgeTapeLength tapes scale count k p.1)
  frontierReaderFilteredVerdict W scale count degree R k
    (p.1,frontierReaderEdgeSampleIndex tapes scale count k (p.1,tape),p.2.2)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderFairVerdict_computableInPolyTime
    {scale count degree : List Bool → ℕ} {R : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (ht : ComputableInPolyTime (fun s : List Bool => 2^(R s.length)) encBits encUnary)
    (k : ℕ) (hv : ComputableInPolyTime (frontierReaderFilteredVerdict W scale count degree R k)
      (encPair encBits (encPair encUnary encBits)) encBool) :
    ComputableInPolyTime (frontierReaderFairVerdict W scale count degree R k)
      (encPair encBits (encPair encBits encBits)) encBool := by
  have hx := fst encBits (encPair encBits encBits)
  have hp := snd encBits (encPair encBits encBits)
  have hl := (readerEdgeTapeLength_computableInPolyTime ht hs hc k).comp hx
  have hcoins := bitsTakeWithInput ((fst encBits encBits).comp hp) hl
  have hi := (frontierReaderEdgeSampleIndex_computableInPolyTime ht hs hc k).comp (hx.prod hcoins)
  apply (hv.comp (hx.prod (hi.prod ((snd encBits encBits).comp hp)))).of_enc_eq
  intro p
  rfl

theorem frontierReaderFairVerdict_fullTape (W : Cslib.Complexity.PCPVerifier (List Bool))
    (scale count degree : List Bool → ℕ) (R : ℕ → ℕ) (k : ℕ)
    (source proof : List Bool)
    (tape : Fin (readerEdgeTapeLength (fun s => 2^(R s.length)) scale count k source) → Bool) :
    frontierReaderFairVerdict W scale count degree R k (source,List.ofFn tape,proof) =
    frontierReaderFilteredVerdict W scale count degree R k (source,
      frontierReaderEdgeSampleIndex (fun s => 2^(R s.length)) scale count k (source,List.ofFn tape),
      proof) := by
  have htake : (List.ofFn tape).take
      (readerEdgeTapeLength (fun s => 2^(R s.length)) scale count k source) = List.ofFn tape := by
    apply List.take_of_length_le
    simp only [List.length_ofFn,le_rfl]
  simp only [frontierReaderFairVerdict,htake]


open Turing.MultiTapeTM in
/-- The Frontier filtered reader with fair coins and a prescribed soundness error. -/
theorem exists_uniform_frontier_fairReader (ε : ℝ) (hε : 0<ε) (hε1 : ε≤1) :
    ∃ (count : List Bool → ℕ) (t : ℕ) (R : ℕ → ℕ) (W : Cslib.Complexity.PCPVerifier (List Bool))
      (margin : ℕ),
      ComputableInPolyTime count encBits encUnary ∧ 0<t ∧ ComputableInPolyTime R encUnary encUnary ∧
      W.PolyTime encBits ∧ ComputableInPolyTime (fun source : List Bool => 2^(R source.length)) encBits encUnary ∧
      (let scale := fun source : List Bool => 5+Nat.clog 2 (count source)+16*t+margin
       let degree := fun source => (16*t+1)*(readerGridDimension (scale source) (count source)*(scale source-1))
       ComputableInPolyTime scale encBits encUnary ∧ ComputableInPolyTime degree encBits encUnary ∧
       ComputableInPolyTime (readerEdgeTapeLength (fun source => 2^(R source.length)) scale count (16*t)) encBits encUnary ∧
       ComputableInPolyTime (readerProofLength scale count (fun source => 2^(R source.length)) degree) encBits encUnary ∧
       ComputableInPolyTime (frontierReaderFairVerdict W scale count degree R (16*t))
         (encPair encBits (encPair encBits encBits)) encBool ∧
       ∀ (source : List Bool) [DecidableEq (ReaderField (scale source))],
         0 < readerEdgeCount (2^(R source.length)) (scale source) (count source) (16*t) ∧
         (source ∈ PCP.HarshaSudan.frontierThreeSATLanguage →
           ∃ proof : List Bool,
             proof.length=readerProofLength scale count (fun s => 2^(R s.length)) degree source ∧
             ∀ tape : Fin (readerEdgeTapeLength (fun s => 2^(R s.length)) scale count (16*t) source) → Bool,
               frontierReaderFairVerdict W scale count degree R (16*t) (source,List.ofFn tape,proof) = true) ∧
         (source ∉ PCP.HarshaSudan.frontierThreeSATLanguage →
           ∀ proof : List Bool,
             Probability.eventProb (fun tape : Fin (readerEdgeTapeLength (fun s => 2^(R s.length)) scale count (16*t) source) → Bool =>
               frontierReaderFairVerdict W scale count degree R (16*t) (source,List.ofFn tape,proof) = true) ≤ ε)) := by
  let C := section10ExactSoundnessConstant
  have hC : 0<C := section10ExactSoundnessConstant_pos
  let δ := ε/(4*(C+1))
  have hδpos : 0<δ := by dsimp only [δ]; positivity
  have hδlt : δ<1 := by
    dsimp only [δ]
    apply (div_lt_one (by positivity)).mpr
    linarith
  let η := ε*δ/8
  have hη : 0<η := by dsimp only [η]; positivity
  have hη1 : η≤1 := by
    have hm := mul_le_mul_of_nonneg_left hδlt.le hε.le
    dsimp only [η]
    nlinarith only [hm,hε1]
  obtain ⟨margin,hmargin⟩ := exists_nat_ge (1/δ)
  obtain ⟨count,hcount,hfamily⟩ := exists_uniform_frontier_filteredReader margin
  obtain ⟨t,R,W,ht,hR,hW,_,htapes,hcorrect,hsource⟩ := hfamily η hη hη1
  let scale := fun source : List Bool => 5+Nat.clog 2 (count source)+16*t+margin
  let degree := fun source => (16*t+1)*(readerGridDimension (scale source) (count source)*(scale source-1))
  dsimp only at hcorrect
  obtain ⟨hscale,hdegree,hpred,hlength⟩ := hcorrect
  refine ⟨count,t,R,W,margin,hcount,ht,hR,hW,htapes,hscale,hdegree,
    readerEdgeTapeLength_computableInPolyTime htapes hscale hcount (16*t),hlength,
    frontierReaderFairVerdict_computableInPolyTime hscale hcount htapes (16*t) hpred,?_⟩
  intro source _
  obtain ⟨hpos,hyes,hno⟩ := hsource source
  refine ⟨hpos,?_,?_⟩
  · intro hsat
    obtain ⟨proof,hlen,hall⟩ := hyes hsat
    refine ⟨proof,hlen,fun tape => ?_⟩
    rw [frontierReaderFairVerdict_fullTape,frontierReaderEdgeSampleIndex_reflect _ _ _ _ _ hpos tape]
    exact hall ⟨_,Nat.mod_lt _ hpos⟩
  · intro hnot proof
    have hb : (0:ℝ)<scale source := by dsimp only [scale]; positivity
    have hmarginLe : (margin:ℝ) ≤ scale source := by
      exact_mod_cast (show margin ≤ scale source by dsimp only [scale]; omega)
    have hinverse : 1/δ ≤ scale source := hmargin.trans hmarginLe
    have hδfloor : 1/(scale source:ℝ) ≤ δ := by
      apply (div_le_iff₀ hb).mpr
      have hh := (div_le_iff₀ hδpos).mp hinverse
      nlinarith only [hh]
    have herror : 2*(C*δ+2*η/δ) ≤ ε := by
      have heq : 2*η/δ=ε/4 := by dsimp only [η]; field_simp; ring
      rw [heq]
      have hfirst : C*δ ≤ ε/4 := by
        dsimp only [δ]
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by positivity : (0:ℝ)<4*(C+1))).mpr
        nlinarith only [hC,hε]
      linarith
    calc
      _ ≤ 2*Probability.eventProb (fun index : Fin (readerEdgeCount (2^(R source.length)) (scale source) (count source) (16*t)) =>
          frontierReaderFilteredVerdict W scale count degree R (16*t) (source,index.val,proof) = true) :=
        by
          simp_rw [frontierReaderFairVerdict_fullTape]
          exact frontierReaderEdgeSampleIndex_eventProb _ _ _ _ _ hpos
            (fun index => frontierReaderFilteredVerdict W scale count degree R (16*t) (source,index,proof) = true)
      _ ≤ 2*(C*δ+2*η/δ) := mul_le_mul_of_nonneg_left (hno hnot δ hδfloor hδlt proof) (by norm_num)
      _ ≤ ε := herror


end PCP.MRTwoQuery

