import PCP.MRTwoQuery.Encoded.Blocks
import PCP.MRTwoQuery.Reduction.ErrorSchedule

/-!
# The manifold reader with inverse-polylogarithmic error

For each `q`, `exists_uniform_frontier_loglog_reader` instantiates the reader built from
Moshkovitz–Raz (MR), "Two Query PCP with Sub-Constant Error", with the repeated 3SAT verifier of
`exists_uniform_frontier_loglog_source`, an arity, field scale and degree computed from the source
length, and the logarithmic coin length of `readerEdgeTapeLength_frontierRuntimeBudget`. All of
these are fixed before the source. On every input size the reader has perfect completeness, and on
unsatisfiable formulas every proof is accepted on at most a `1 / sourceLoglogBase n ^ (q+1)`
fraction of the coin tapes, where `sourceLoglogBase n` is about `log₂ n`.

`exists_loglog_reader_error_schedule` chooses the field scale large enough that the soundness
bound of the reader on a fixed scale (`frontierReaderFilteredVerdict_soundness`) and the loss of the coin
sampler stay below this error.
-/

namespace PCP.MRTwoQuery

/-- There are constants `A > 0` and `d` such that for all `q`, `n` and every field scale
`b ≥ A · H^(q+1)`, where `H = sourceLoglogBase n`, the parameters `ε = 1 / H^(q+1)`,
`δ = ε / (4 (C + 1))` and `η = ε δ / 8` (with `C = section10ExactSoundnessConstant`) satisfy
`0 < ε < 1`, `0 < δ < 1`, `1 / b ≤ δ`, `1 / H^(2(q+1)+d+1) ≤ η` and `2 (C δ + 2 η / δ) ≤ ε`. -/
theorem exists_loglog_reader_error_schedule :
    ∃ A d : ℕ, 0<A ∧
      ∀ (q n b : ℕ), A*(sourceLoglogBase n)^(q+1) ≤ b →
        let ε := 1/(sourceLoglogBase n:ℝ)^(q+1)
        let δ := ε/(4*(section10ExactSoundnessConstant+1))
        let η := ε*δ/8
        0<ε ∧ ε<1 ∧ 0<δ ∧ δ<1 ∧
        1/(b:ℝ)≤δ ∧
        1/(sourceLoglogBase n:ℝ)^(2*(q+1)+d+1)≤η ∧
        2*(section10ExactSoundnessConstant*δ+2*η/δ)≤ε := by
  let C := section10ExactSoundnessConstant
  have hC : 0<C := section10ExactSoundnessConstant_pos
  obtain ⟨A,hA⟩ := exists_nat_ge (32*(C+1))
  have hApos : 0<A := by exact_mod_cast (by linarith : (0:ℝ)<A)
  let d := Nat.clog 2 A
  refine ⟨A,d,hApos,?_⟩
  intro q n b hb
  let H := (sourceLoglogBase n:ℝ)
  have hH : 2≤H := by
    dsimp only [H,sourceLoglogBase]
    exact_mod_cast (Nat.le_max_right (Nat.clog 2 (max n 2)) 2)
  have hHp : 0<H := by linarith
  have hpow : 1<H^(q+1) := by
    exact one_lt_pow₀ (by linarith) (by omega)
  let ε := 1/H^(q+1)
  let δ := ε/(4*(C+1))
  let η := ε*δ/8
  have hε : 0<ε := by dsimp only [ε]; positivity
  have hε1 : ε<1 := (div_lt_one (pow_pos hHp _)).mpr hpow
  have hδ : 0<δ := by dsimp only [δ]; positivity
  have hδ1 : δ<1 := by
    apply (div_lt_one (by positivity : (0:ℝ)<4*(C+1))).mpr
    linarith
  have hbig : 32*(C+1)≤H^d := by
    calc
      32*(C+1)≤(A:ℝ) := hA
      _≤(2:ℝ)^d := by exact_mod_cast Nat.le_pow_clog (by decide : 1<2) A
      _≤H^d := pow_le_pow_left₀ (by norm_num) hH d
  have hden : 32*(C+1)*H^(2*(q+1))≤H^(2*(q+1)+d+1) := by
    calc
      _≤H^d*H^(2*(q+1)) := mul_le_mul_of_nonneg_right hbig (by positivity)
      _=H^(2*(q+1)+d) := by rw [pow_add]; ring
      _≤H^(2*(q+1)+d+1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hηeq : η=1/(32*(C+1)*H^(2*(q+1))) := by
    dsimp only [η,δ,ε]
    rw [pow_mul]
    field_simp
    ring
  have hsource : 1/H^(2*(q+1)+d+1)≤η := by
    rw [hηeq]
    exact one_div_le_one_div_of_le (by positivity) hden
  have hmargin : 4*(C+1)*H^(q+1)≤(b:ℝ) := by
    have hsmall : 4*(C+1)≤(A:ℝ) := by linarith
    have hcast : (A:ℝ)*H^(q+1)≤(b:ℝ) := by
      dsimp only [H]
      exact_mod_cast hb
    exact (mul_le_mul_of_nonneg_right hsmall (by positivity)).trans hcast
  have hfloor : 1/(b:ℝ)≤δ := by
    have heq : δ=1/(4*(C+1)*H^(q+1)) := by
      dsimp only [δ,ε]
      field_simp
    rw [heq]
    exact one_div_le_one_div_of_le (by positivity) hmargin
  have herror : 2*(C*δ+2*η/δ)≤ε := by
    have heq : 2*η/δ=ε/4 := by dsimp only [η]; field_simp; ring
    rw [heq]
    have hfirst : C*δ≤ε/4 := by
      dsimp only [δ]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : (0:ℝ)<4*(C+1))).mpr
      nlinarith only [hC,hε]
    linarith
  exact ⟨hε,hε1,hδ,hδ1,hfloor,hsource,herror⟩

theorem frontierReaderFilteredVerdict_degree_congr (W : Cslib.Complexity.PCPVerifier (List Bool))
    (scale count degree₁ degree₂ : List Bool → ℕ) (R : ℕ → ℕ) (k : ℕ)
    (source : List Bool) (index : ℕ) (proof : List Bool)
    (hdegree : degree₁ source = degree₂ source) :
    frontierReaderFilteredVerdict W scale count degree₁ R k (source,index,proof) =
      frontierReaderFilteredVerdict W scale count degree₂ R k (source,index,proof) := by
  rw [frontierReaderFilteredVerdict_blocks, frontierReaderFilteredVerdict_blocks]
  simp only [frontierReaderBlockVerdict, frontierReaderBlockQueries,
    frontierReaderLabelTupleBits, frontierReaderLabelEval, hdegree]
  rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem exists_uniform_frontier_loglog_reader (q : ℕ) :
    ∃ (count arity scale degree : List Bool → ℕ) (R B : ℕ → ℕ)
      (W : Cslib.Complexity.PCPVerifier (List Bool)),
      ComputableInPolyTime count encBits encUnary ∧ ComputableInPolyTime arity encBits encUnary ∧
      ComputableInPolyTime scale encBits encUnary ∧ ComputableInPolyTime degree encBits encUnary ∧
      ComputableInPolyTime R encUnary encUnary ∧ W.PolyTime encBits ∧
      ComputableInPolyTime (fun source : List Bool => 2^(R source.length)) encBits encUnary ∧
      ComputableInPolyTime B encUnary encUnary ∧
      ComputableInPolyTime (fun source : List Bool => 2^(B source.length)) encBits encUnary ∧
      ∀ source : List Bool,
        0 < readerEdgeCount (2^(R source.length)) (scale source) (count source) (arity source) ∧
        (source ∈ PCP.HarshaSudan.frontierThreeSATLanguage →
          ∃ proof : List Bool,
            proof.length = readerProofLength scale count (fun s => 2^(R s.length)) degree source ∧
            ∀ tape : Fin (B source.length) → Bool,
              frontierReaderFairVerdict W scale count degree R (arity source)
                (source,List.ofFn tape,proof) = true) ∧
        (source ∉ PCP.HarshaSudan.frontierThreeSATLanguage → ∀ proof : List Bool,
          Probability.eventProb (fun tape : Fin (B source.length) → Bool =>
            frontierReaderFairVerdict W scale count degree R (arity source)
              (source,List.ofFn tape,proof) = true) ≤ 1/(sourceLoglogBase source.length:ℝ)^(q+1)) := by
  classical
  obtain ⟨A,d,_,herrors⟩ := exists_loglog_reader_error_schedule
  obtain ⟨count,hcount,hfamily⟩ := exists_uniform_frontier_loglog_source
  let Q := 2*(q+1)+d
  obtain ⟨R,W,hR,hfull,hW,_,hsource⟩ := hfamily Q
  let arity := fun source : List Bool => (sourceLoglogRounds Q source.length+1)*16
  let scale := fun source : List Bool =>
    5+Nat.clog 2 (count source)+arity source+A*(sourceLoglogBase source.length)^(q+1)
  let degree := fun source =>
    (arity source+1)*(readerGridDimension (scale source) (count source)*(scale source-1))
  have harity : ComputableInPolyTime arity encBits encUnary :=
    unary_mul' (unary_add' ((sourceLoglogRounds_computableInPolyTime Q).comp length_bits) (const 1))
      (const 16)
  have hbase := sourceLoglogBase_computableInPolyTime.comp length_bits
  have hscale : ComputableInPolyTime scale encBits encUnary :=
    unary_add' (unary_add' (unary_add' (const 5) ((unary_clog_const 2).comp hcount)) harity)
      (unary_mul' (const A) ((unary_pow (q+1)).comp hbase))
  have hdegree : ComputableInPolyTime degree encBits encUnary :=
    unary_mul' (unary_add' harity (const 1))
      (unary_mul' (readerGridDimension_computableInPolyTime hscale hcount) (unary_sub' hscale (const 1)))
  obtain ⟨B,_,hB,hBfull,_,hdom,_⟩ :=
    readerEdgeTapeLength_frontierRuntimeBudget hfull hscale hcount harity
  refine ⟨count,arity,scale,degree,R,B,W,hcount,harity,hscale,hdegree,hR,hW,hfull,hB,hBfull,?_⟩
  intro source
  obtain ⟨hlen,haddr,hyes,hno⟩ := hsource source
  let tuple (i : Fin (2^(R source.length))) (j : Fin (arity source)) : Fin (count source) :=
    let row := W.queries (source,Cslib.BitString.lowBits (R source.length) i.val)
    let hj : j.val < row.length := by rw [show row.length = arity source from hlen _]; exact j.isLt
    ⟨row[j.val]'hj,haddr _ _ (List.getElem_mem _)⟩
  have hpositions (i : Fin (2^(R source.length))) :
      W.queries (source,Cslib.BitString.lowBits (R source.length) i.val) =
        List.ofFn (fun j => (tuple i j).val) := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, hlen, arity]
    · intro j hj hj'
      simp only [List.getElem_ofFn, tuple]
  have hb : 5 ≤ scale source := by dsimp only [scale]; omega
  have hL : 1 ≤ count source :=
    Nat.zero_lt_of_lt (tuple ⟨0,pow_pos (by decide) _⟩ ⟨0,by simp [arity]⟩).isLt
  have hlog : Nat.clog 2 (count source) ≤ scale source := by dsimp only [scale]; omega
  have hk : arity source+1 ≤ scale source := by dsimp only [scale]; omega
  have hcap : count source ≤ (scale source)^(readerGridDimension (scale source) (count source)) := by
    unfold readerGridDimension
    rw [max_eq_left (by omega : 2 ≤ scale source)]
    exact (Nat.le_pow_clog (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hfield := hk.trans (readerGridScale_le_card (scale source))
  have hQ : 1 < 2^(readerFieldDegree (scale source)) :=
    lt_of_lt_of_le (by omega : 1 < scale source) (readerGridScale_le_card _)
  have hpos : 0 < readerEdgeCount (2^(R source.length)) (scale source) (count source) (arity source) := by
    unfold readerEdgeCount
    apply Nat.mul_pos
    · simp only [readerLeftCount, readerPointCount]
      positivity
    · exact Nat.mul_pos (by omega : 0 < 2^(readerFieldDegree (scale source))-arity source)
        (Nat.mul_pos (by omega : 0 < 2^(readerFieldDegree (scale source))-1)
          (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)))
  let k := arity source
  let fixedDegree := fun s => (k+1)*(readerGridDimension (scale s) (count s)*(scale s-1))
  let tapes := fun s : List Bool => 2^(R s.length)
  let r := readerEdgeTapeLength tapes scale count k source
  have hsame (index : ℕ) (proof : List Bool) :=
    frontierReaderFilteredVerdict_degree_congr W scale count degree fixedDegree R k source index proof rfl
  refine ⟨hpos, ?_, ?_⟩
  · intro hsat
    obtain ⟨baseProof,_,haccept⟩ := hyes hsat
    obtain ⟨proof,hproof,hall⟩ := frontierReaderFilteredVerdict_completeness W scale count R k source
      (by omega) hL hcap hfield tuple hpositions baseProof (fun tape _ => haccept tape)
    refine ⟨proof,hproof,fun tape => ?_⟩
    let index := frontierReaderEdgeSampleIndex tapes scale count k (source,(List.ofFn tape).take r)
    have hi : index < readerEdgeCount (tapes source) (scale source) (count source) k := by
      unfold index frontierReaderEdgeSampleIndex
      rw [max_eq_left hpos]
      exact Nat.mod_lt _ hpos
    change frontierReaderFilteredVerdict W scale count degree R k (source,index,proof) = true
    rw [hsame]
    exact hall ⟨index,hi⟩
  · intro hnot proof
    have hmargin : A*(sourceLoglogBase source.length)^(q+1) ≤ scale source := by
      dsimp only [scale]
      omega
    obtain ⟨hε,_,hδ,hδ1,hfloor,hsmall,herror⟩ :=
      herrors q source.length (scale source) hmargin
    let ε := 1/(sourceLoglogBase source.length:ℝ)^(q+1)
    let δ := ε/(4*(section10ExactSoundnessConstant+1))
    let η := ε*δ/8
    have hfinite : Probability.eventProb (fun index : Fin
        (readerEdgeCount (tapes source) (scale source) (count source) k) =>
        frontierReaderFilteredVerdict W scale count degree R k (source,index.val,proof) = true) ≤
        section10ExactSoundnessConstant*δ+2*η/δ := by
      simp only [hsame]
      exact frontierReaderFilteredVerdict_soundness W scale count R k source hb hL hlog hk
        hcap tuple hpositions η δ (by dsimp only [η]; positivity) hfloor hδ1
        (fun baseProof => (hno hnot baseProof).trans hsmall) proof
    have hprefix := PCP.HarshaSudan.BinaryPolynomial.sourceCoinEvent_take (hdom source)
      (fun tape => frontierReaderFairVerdict W scale count degree R k (source,tape,proof) = true)
    have hprefix' : Probability.eventProb (fun tape : Fin (B source.length) → Bool =>
        frontierReaderFairVerdict W scale count degree R k (source,List.ofFn tape,proof) = true) =
        Probability.eventProb (fun tape : Fin r → Bool =>
          frontierReaderFairVerdict W scale count degree R k (source,List.ofFn tape,proof) = true) := by
      convert hprefix using 1
      apply congrArg Probability.eventProb
      funext tape
      exact congrArg (fun b : Bool => b = true)
        (frontierReaderFairVerdict_prefix W scale count degree R k source (List.ofFn tape) proof).symm
    change Probability.eventProb (fun tape : Fin (B source.length) → Bool =>
      frontierReaderFairVerdict W scale count degree R k (source,List.ofFn tape,proof) = true) ≤ ε
    rw [hprefix']
    calc
      _ ≤ 2*Probability.eventProb (fun index : Fin
          (readerEdgeCount (tapes source) (scale source) (count source) k) =>
          frontierReaderFilteredVerdict W scale count degree R k (source,index.val,proof) = true) := by
        simp_rw [frontierReaderFairVerdict_fullTape]
        exact frontierReaderEdgeSampleIndex_eventProb tapes scale count k source hpos
          (fun index => frontierReaderFilteredVerdict W scale count degree R k
            (source,index,proof) = true)
      _ ≤ 2*(section10ExactSoundnessConstant*δ+2*η/δ) :=
        mul_le_mul_of_nonneg_left hfinite (by norm_num)
      _ ≤ ε := herror

end PCP.MRTwoQuery
