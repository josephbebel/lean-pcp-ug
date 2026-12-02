import PCP.MRTwoQuery.Encoded.Filter
import PCP.MRTwoQuery.Theorem5.ReaderParameters

/-! # Completeness and soundness of the Frontier reader -/

namespace PCP.MRTwoQuery

theorem readerBitValue_decide {F : Type} [Field F] [DecidableEq F] (b : Bool) :
    decide ((if b then (1 : F) else 0) = 1) = b := by
  cases b <;> simp



/-- Soundness of the source-filtered graph: if the source verifier accepts every proof with
probability at most `η`, then every left and right assignment `CA`, `CB` satisfies at most a
`section10ExactSoundnessConstant·δ + 2η/δ` fraction of the constrained edges, for
`1/b ≤ δ < 1`. -/
theorem frontierReaderFilteredGraph_soundness
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (R : ℕ → ℕ) (source : List Bool)
    (b L k : ℕ) [DecidableEq (ReaderField b)] (hb : 5 ≤ b) (hL : 1 ≤ L) (hlog : Nat.clog 2 L ≤ b)
    (hk : k+1 ≤ b)
    (hcap : L ≤ b^(readerGridDimension b L))
    (position : Fin (2^(R source.length)) → Fin k → Fin L)
    (hpositions : ∀ i, W.queries (source, Cslib.BitString.lowBits (R source.length) i.val)=
      List.ofFn (fun j => (position i j).val))
    (η δ : ℝ) (hη : 0 ≤ η) (hδ : 1/(b:ℝ) ≤ δ) (hδlt : δ < 1)
    (hno : ∀ proof : List Bool,
      Probability.eventProb (fun tape : Fin (R source.length) → Bool =>
        W.accepts source proof (List.ofFn tape) = true) ≤ η) :
    let m := readerGridDimension b L
    let d := m*(b-1)
    let scalars := fun j : Fin (k+1) => readerFieldDecode b (Cslib.BitString.lowBits (readerFieldDegree b) j.val)
    let points := fun i j => readerGridPoint b m L hcap (position i j)
    ∀ (CA : Section10Left (ReaderField b) m (2^(R source.length)) →
        (section10SigmaA (F := ReaderField b) k d ((k+1)*d) le_rfl).Decoded)
      (CB : Section10Right (ReaderField b) m → (section10Target (F := ReaderField b)).Decoded),
      Probability.eventProb (fun e =>
        (frontierReaderFilteredGraph W R source d ((k+1)*d) le_rfl scalars points).SatisfiesEdgeUnder CA CB e)
        ≤ section10ExactSoundnessConstant*δ + 2*η/δ := by
  classical
  dsimp only
  intro CA CB
  obtain ⟨profile,hq,hdim,henc,_,_,_,_,_,_,_,_,_,_,hfields⟩ :=
    theorem5Polynomial_readerSchedule b L k hb hL hlog hk
  have hcard : Fintype.card (ReaderField b)=profile.fieldCard := by
    rw [readerField_card,hq,readerFieldDegree,max_eq_left (by omega : 2 ≤ b)]
  obtain ⟨_,_,_,_,hinstances⟩ := hfields (ReaderField b) hcard
  have hdimension : profile.dimension=readerGridDimension b L := by
    rw [hdim,readerGridDimension,max_eq_left (by omega : 2 ≤ b)]
  have hcapScalars : k+1 ≤ 2^(readerFieldDegree b) := hk.trans (readerGridScale_le_card b)
  let scalars := fun j : Fin (k+1) => readerFieldDecode b (Cslib.BitString.lowBits (readerFieldDegree b) j.val)
  have hscalars : Function.Injective scalars := readerFieldDecode_lowBits_injective b (k+1) hcapScalars
  rw [henc,hdimension] at hinstances
  obtain ⟨_,hsound⟩ := hinstances (2^(R source.length)) (pow_pos (by decide) _) scalars
  obtain ⟨messages,hlen,hbad⟩ := hsound hscalars
    (fun i j => readerGridPoint b _ L hcap (position i j)) CB δ hδ hδlt
  let m := readerGridDimension b L
  let d := m*(b-1)
  let points := fun i j => readerGridPoint b m L hcap (position i j)
  let bitProof (f : (Fin m → ReaderField b) → ReaderField b) : List Bool :=
    List.ofFn (fun i : Fin L => decide (f (readerGridPoint b m L hcap i)=1))
  have hcoin (proof : List Bool) :
      Probability.eventProb (fun i : Fin (2^(R source.length)) =>
        W.accepts source proof (Cslib.BitString.lowBits (R source.length) i.val) = true) ≤ η := by
    have hh := hno proof
    have heq : Probability.eventProb (fun tape : Fin (R source.length) → Bool =>
        W.accepts source proof (List.ofFn tape) = true) =
        Probability.eventProb (fun i : Fin (2^(R source.length)) =>
          W.accepts source proof (Cslib.BitString.lowBits (R source.length) i.val) = true) := by
      apply Probability.eventProb_equiv (Cslib.BitString.equivFin (R source.length))
      intro tape
      have ht : Cslib.BitString.lowBits (R source.length)
          ((Cslib.BitString.equivFin (R source.length)) tape).val = List.ofFn tape := by
        rw [← Turing.MultiTapeTM.ofBits_ofFn,
          Turing.MultiTapeTM.ofBits_eq_lsbValue]
        simpa only [List.length_ofFn] using Cslib.BitString.lowBits_lsbValue (List.ofFn tape)
      rw [ht]
    rw [← heq]
    exact hh
  let Edge := section10ConstrainedEdge (m := m) (N := 2^(R source.length)) scalars
  let index : Edge → Fin (2^(R source.length)) := fun e => e.1.1.1
  have hregular : ∀ i : Fin (2^(R source.length)),
      Fintype.card {e : Edge // index e=i} =
        Fintype.card (ReaderField b)^(3*m) * Fintype.card (section10ConstrainedLabel scalars) := by
    intro i
    let equiv : {e : Edge // index e=i} ≃
        ((Fin m → ReaderField b) × (Fin m → ReaderField b) × (Fin m → ReaderField b)) ×
          section10ConstrainedLabel scalars := {
      toFun := fun e => (e.1.1.1.2,⟨e.1.1.2,e.1.2⟩)
      invFun := fun p => ⟨⟨((i,p.1),p.2.1),p.2.2⟩,rfl⟩
      left_inv := by
        rintro ⟨⟨⟨⟨i',xyz⟩,label⟩,hlabel⟩,hi⟩
        change i'=i at hi
        subst i'
        rfl
      right_inv := by intro p; rfl }
    rw [Fintype.card_congr equiv]
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    rw [show 3*m=m+m+m by omega,pow_add,pow_add]
    ring
  let Bad : Edge → Prop := section10EdgeBadPred d ((k+1)*d) le_rfl scalars hscalars points CB messages CA
  let Decoded : Edge → Prop := fun e =>
    ∃ f ∈ messages, W.accepts source (bitProof f.1) (Cslib.BitString.lowBits (R source.length) (index e).val) = true
  have hcover : ∀ e : Edge,
      (frontierReaderFilteredGraph W R source d ((k+1)*d) le_rfl scalars points).SatisfiesEdgeUnder CA CB e →
      Bad e ∨ Decoded e := by
    intro e he
    by_cases hagree : ∃ f ∈ messages, ∀ j : Fin k,
        section10Eval scalars (CA e.1.1).1 j=f.1 (points (index e) j)
    · obtain ⟨f,hf,hfagree⟩ := hagree
      refine Or.inr ⟨f,hf,?_⟩
      change W.verdict ((source, Cslib.BitString.lowBits (R source.length) (index e).val),
        Cslib.Complexity.PCPVerifier.answers (bitProof f.1)
          (W.queries (source, Cslib.BitString.lowBits (R source.length) (index e).val))) = true
      rw [hpositions]
      have hrow : Cslib.Complexity.PCPVerifier.answers (bitProof f.1) (List.ofFn (fun j => (position (index e) j).val)) =
          List.ofFn (fun j : Fin k => decide (section10Eval scalars (CA e.1.1).1 j=1)) := by
        unfold Cslib.Complexity.PCPVerifier.answers
        rw [List.map_ofFn]
        apply congrArg List.ofFn
        funext j
        simp [bitProof,(position (index e) j).isLt,← hfagree j,points]
      rw [hrow]
      exact he.1
    · refine Or.inl ⟨⟨trivial,he.2⟩,?_⟩
      intro f hf hread
      apply hagree
      refine ⟨f,hf,?_⟩
      exact hread.1
  have hdecoded : Probability.eventProb Decoded ≤ (2/δ)*η := by
    let accepts (i : Fin messages.length) (coin : Fin (2^(R source.length))) : Prop :=
      W.accepts source (bitProof (messages.get i).1) (Cslib.BitString.lowBits (R source.length) coin.val) = true
    let acceptsEdge (i : Fin messages.length) (e : Edge) : Prop := accepts i (index e)
    have heq : Decoded = fun e : Edge => ∃ i : Fin messages.length, acceptsEdge i e := by
      funext e
      exact propext List.exists_mem_iff_get
    have haccepts (i : Fin messages.length) : Probability.eventProb (accepts i) ≤ η :=
      hcoin (bitProof (messages.get i).1)
    have hfiber (i : Fin messages.length) :
        Probability.eventProb (acceptsEdge i) ≤ Probability.eventProb (accepts i) :=
      Probability.eventProb_comp_le_of_fiber_card_const index (accepts i) hregular
    rw [heq]
    calc
      _ ≤ ∑ i : Fin messages.length, Probability.eventProb (acceptsEdge i) :=
        Probability.eventProb_exists_le_sum acceptsEdge
      _ ≤ ∑ _i : Fin messages.length, η := by
        apply Finset.sum_le_sum
        intro i _
        exact (hfiber i).trans (haccepts i)
      _ = (messages.length:ℝ)*η := by simp [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (2/δ)*η := mul_le_mul_of_nonneg_right hlen hη
  have hunion := Probability.eventProb_union3_le_of_bounds
    (A := Bad) (B := Decoded) (C := fun _ : Edge => False)
    (fun e he => (hcover e he).elim Or.inl (fun h => Or.inr (Or.inl h)))
    (hbad CA) hdecoded (le_refl _)
  dsimp only [d,m,scalars,points] at hunion
  simp only [Probability.eventProb_false,add_zero,div_mul_eq_mul_div] at hunion
  convert hunion using 1
  rfl

/-- Completeness of the source-filtered graph: if the source verifier accepts `proof` with
probability `1`, then interpolating the proof's bits on the grid and restricting that
polynomial to every manifold gives assignments satisfying every edge. -/
theorem frontierReaderFilteredGraph_completeness
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (R : ℕ → ℕ) (source : List Bool)
    (b L k : ℕ) [DecidableEq (ReaderField b)]
    (hcap : L ≤ b^(readerGridDimension b L)) (hk : k+1 ≤ 2^(readerFieldDegree b))
    (position : Fin (2^(R source.length)) → Fin k → Fin L)
    (hpositions : ∀ i, W.queries (source, Cslib.BitString.lowBits (R source.length) i.val)=
      List.ofFn (fun j => (position i j).val))
    (proof : List Bool) (hyes : ∀ tape : List Bool, tape.length = R source.length → W.accepts source proof tape = true) :
    let m := readerGridDimension b L
    let d := m*(b-1)
    let scalars := fun j : Fin (k+1) => readerFieldDecode b (Cslib.BitString.lowBits (readerFieldDegree b) j.val)
    let points := fun i j => readerGridPoint b m L hcap (position i j)
    ∃ (CA : Section10Left (ReaderField b) m (2^(R source.length)) →
        (section10SigmaA (F := ReaderField b) k d ((k+1)*d) le_rfl).Decoded)
      (CB : Section10Right (ReaderField b) m → (section10Target (F := ReaderField b)).Decoded),
      ∀ e, (frontierReaderFilteredGraph W R source d ((k+1)*d) le_rfl scalars points).SatisfiesEdgeUnder CA CB e := by
  classical
  dsimp only
  let m := readerGridDimension b L
  let d := m*(b-1)
  let scalars := fun j : Fin (k+1) => readerFieldDecode b (Cslib.BitString.lowBits (readerFieldDegree b) j.val)
  have hscalars : Function.Injective scalars := readerFieldDecode_lowBits_injective b (k+1) hk
  let points := fun i j => readerGridPoint b m L hcap (position i j)
  let grid := readerGridPoint b m L hcap
  let data := ConcreteInnerRMHad.rmInterpolationDataOfGrid (readerGridAlphabet b) m grid
    (readerGridPoint_mem b m L hcap) (readerGridPoint_injective b m L hcap)
  let values : Fin L → ReaderField b := fun i => if proof.getD i.val false then 1 else 0
  let P := data.interp values
  have hdegree : P.totalDegree ≤ d := by
    apply (data.interp_deg values).trans
    rw [readerGridAlphabet_card]
  have hgrid (i : Fin L) : MvPolynomial.eval (grid i) P=values i := data.interp_eval values i
  let CA : Section10Left (ReaderField b) m (2^(R source.length)) →
      (section10SigmaA (F := ReaderField b) k d ((k+1)*d) le_rfl).Decoded := fun a =>
    ⟨fun x => MvPolynomial.eval x (section10ManifoldRestrictionPoly scalars points a P),
      ⟨section10ManifoldRestrictionPoly scalars points a P,
        (section10ManifoldRestrictionPoly_totalDegree_le scalars hscalars points a P).trans (by
          calc P.totalDegree*(k+1) ≤ d*(k+1) := Nat.mul_le_mul_right _ hdegree
               _ = (k+1)*d := by ring),rfl⟩⟩
  let CB : Section10Right (ReaderField b) m → (section10Target (F := ReaderField b)).Decoded :=
    fun point => fieldValueDecoded (MvPolynomial.eval point P)
  refine ⟨CA,CB,?_⟩
  intro e
  have htuple (j : Fin k) :
      section10Eval scalars (CA e.1.1).1 j=values (position e.1.1.1 j) :=
    (section10ManifoldRestrictionPoly_eval_tupleNode scalars hscalars points e.1.1 P j).trans
      (hgrid (position e.1.1.1 j))
  refine ⟨?_,?_⟩
  · change W.verdict ((source, Cslib.BitString.lowBits (R source.length) e.1.1.1.val),
      List.ofFn (fun j : Fin k => decide (section10Eval scalars (CA e.1.1).1 j=1))) = true
    have hrow : List.ofFn (fun j : Fin k => decide (section10Eval scalars (CA e.1.1).1 j=1))=
        Cslib.Complexity.PCPVerifier.answers proof (W.queries (source, Cslib.BitString.lowBits (R source.length) e.1.1.1.val)) := by
      rw [hpositions]
      unfold Cslib.Complexity.PCPVerifier.answers
      rw [List.map_ofFn]
      apply congrArg List.ofFn
      funext j
      rw [htuple]
      dsimp only [values,Function.comp_def]
      exact readerBitValue_decide _
    rw [hrow]
    exact hyes _ (Cslib.BitString.length_lowBits _ _)
  · change fieldValueDecoded
      (MvPolynomial.eval (section10LabelPoint e.1.2) (section10ManifoldRestrictionPoly scalars points e.1.1 P)) =
        fieldValueDecoded (MvPolynomial.eval (section10Manifold scalars points e.1.1 e.1.2) P)
    rw [section10ManifoldRestrictionPoly_eval_labelPoint]

theorem frontierReaderFilteredVerdict_soundness
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (scale count : List Bool → ℕ) (R : ℕ → ℕ)
    (k : ℕ) (source : List Bool) [DecidableEq (ReaderField (scale source))]
    (hb : 5 ≤ scale source) (hL : 1 ≤ count source) (hlog : Nat.clog 2 (count source) ≤ scale source)
    (hk : k+1 ≤ scale source)
    (hcap : count source ≤ (scale source)^(readerGridDimension (scale source) (count source)))
    (position : Fin (2^(R source.length)) → Fin k → Fin (count source))
    (hpositions : ∀ i, W.queries (source, Cslib.BitString.lowBits (R source.length) i.val)=
      List.ofFn (fun j => (position i j).val))
    (η δ : ℝ) (hη : 0 ≤ η) (hδ : 1/(scale source:ℝ) ≤ δ) (hδlt : δ < 1)
    (hno : ∀ proof : List Bool,
      Probability.eventProb (fun tape : Fin (R source.length) → Bool =>
        W.accepts source proof (List.ofFn tape) = true) ≤ η) :
    let degree := fun s => (k+1)*(readerGridDimension (scale s) (count s)*(scale s-1))
    ∀ proof : List Bool,
      Probability.eventProb (fun index : Fin (readerEdgeCount (2^(R source.length)) (scale source) (count source) k) =>
        frontierReaderFilteredVerdict W scale count degree R k (source,index.val,proof) = true) ≤
            section10ExactSoundnessConstant*δ + 2*η/δ := by
  intro degree proof
  have hfield : k ≤ 2^(readerFieldDegree (scale source)) :=
    (by omega : k ≤ scale source).trans (readerGridScale_le_card _)
  rw [frontierReaderFilteredVerdict_eventProb W scale count degree R k
    (readerGridDimension (scale source) (count source)*(scale source-1)) source proof
    (by omega) hL hcap hfield le_rfl position hpositions]
  exact frontierReaderFilteredGraph_soundness W R source (scale source) (count source) k
    hb hL hlog hk hcap position hpositions η δ hη hδ hδlt hno _ _

/-- Completeness of the encoded filtered verdict: if the source verifier accepts `baseProof`
with probability `1`, one raw proof of the exact length passes every numbered edge. -/
theorem frontierReaderFilteredVerdict_completeness
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (scale count : List Bool → ℕ) (R : ℕ → ℕ)
    (k : ℕ) (source : List Bool) [DecidableEq (ReaderField (scale source))]
    (hb : 2 ≤ scale source) (hL : 1 ≤ count source)
    (hcap : count source ≤ (scale source)^(readerGridDimension (scale source) (count source)))
    (hk : k+1 ≤ 2^(readerFieldDegree (scale source)))
    (position : Fin (2^(R source.length)) → Fin k → Fin (count source))
    (hpositions : ∀ i, W.queries (source, Cslib.BitString.lowBits (R source.length) i.val)=
      List.ofFn (fun j => (position i j).val))
    (baseProof : List Bool) (hyes : ∀ tape : List Bool, tape.length = R source.length → W.accepts source baseProof tape = true) :
    let degree := fun s => (k+1)*(readerGridDimension (scale s) (count s)*(scale s-1))
    ∃ proof : List Bool,
      proof.length=readerProofLength scale count (fun s => 2^(R s.length)) degree source ∧
      ∀ index : Fin (readerEdgeCount (2^(R source.length)) (scale source) (count source) k),
        frontierReaderFilteredVerdict W scale count degree R k (source,index.val,proof) = true := by
  intro degree
  obtain ⟨CA,CB,hall⟩ := frontierReaderFilteredGraph_completeness W R source
    (scale source) (count source) k hcap hk position hpositions baseProof hyes
  obtain ⟨proof,hlen,hreflect⟩ := frontierReaderFilteredProof_represent W scale count degree R k
    (readerGridDimension (scale source) (count source)*(scale source-1)) source hb hL hcap
    (by omega : k ≤ 2^(readerFieldDegree (scale source))) le_rfl position hpositions CA CB
  exact ⟨proof,hlen,fun index => (hreflect index).mpr (hall _)⟩

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- A uniform Frontier filtered reader for 3SAT at each fixed source soundness error. -/
theorem exists_uniform_frontier_filteredReader (margin : ℕ := 0) :
    ∃ count : List Bool → ℕ, ComputableInPolyTime count encBits encUnary ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 →
        ∃ (t : ℕ) (R : ℕ → ℕ) (W : Cslib.Complexity.PCPVerifier (List Bool)),
          0 < t ∧ ComputableInPolyTime R encUnary encUnary ∧ W.PolyTime encBits ∧
          W.coins = (fun source => R source.length) ∧
          ComputableInPolyTime (fun source : List Bool => 2^(R source.length)) encBits encUnary ∧
          (let scale := fun source : List Bool => 5+Nat.clog 2 (count source)+16*t+margin
           let degree := fun source => (16*t+1)*(readerGridDimension (scale source) (count source)*(scale source-1))
           ComputableInPolyTime scale encBits encUnary ∧ ComputableInPolyTime degree encBits encUnary ∧
           ComputableInPolyTime (frontierReaderFilteredVerdict W scale count degree R (16*t))
             (encPair encBits (encPair encUnary encBits)) encBool ∧
           ComputableInPolyTime (readerProofLength scale count (fun source => 2^(R source.length)) degree)
             encBits encUnary) ∧
          ∀ (source : List Bool) [DecidableEq (ReaderField (5+Nat.clog 2 (count source)+16*t+margin))],
            let scale := fun source : List Bool => 5+Nat.clog 2 (count source)+16*t+margin
            let degree := fun source => (16*t+1)*(readerGridDimension (scale source) (count source)*(scale source-1))
            0 < readerEdgeCount (2^(R source.length)) (scale source) (count source) (16*t) ∧
            (source ∈ PCP.HarshaSudan.frontierThreeSATLanguage →
              ∃ proof : List Bool,
                proof.length = readerProofLength scale count (fun source => 2^(R source.length)) degree source ∧
                ∀ index : Fin (readerEdgeCount (2^(R source.length)) (scale source) (count source) (16*t)),
                  frontierReaderFilteredVerdict W scale count degree R (16*t) (source,index.val,proof) = true) ∧
            (source ∉ PCP.HarshaSudan.frontierThreeSATLanguage →
              ∀ δ : ℝ, 1/(scale source:ℝ) ≤ δ → δ<1 → ∀ proof : List Bool,
                Probability.eventProb (fun index : Fin (readerEdgeCount (2^(R source.length))
                    (scale source) (count source) (16*t)) =>
                  frontierReaderFilteredVerdict W scale count degree R (16*t) (source,index.val,proof) = true) ≤
                    section10ExactSoundnessConstant*δ+2*η/δ) := by
  obtain ⟨_,count,_,_,_,_,_,_,hc,_,hfamily⟩ := exists_uniform_frontier_lowError_queryTable
  refine ⟨count,hc,?_⟩
  intro η hη hη1
  obtain ⟨t,R,W,tuple,ht,_,hR,_,hW,hcoins,htapes,_,_,hcorrect⟩ := hfamily η hη hη1
  let scale := fun source : List Bool => 5+Nat.clog 2 (count source)+16*t+margin
  let degree := fun source => (16*t+1)*(readerGridDimension (scale source) (count source)*(scale source-1))
  have hscale : ComputableInPolyTime scale encBits encUnary :=
    unary_add' (unary_add' (unary_add' (const 5)
      (binary_clog_two.comp (unary_to_binary.comp hc))) (const (16*t))) (const margin)
  have hdimension := readerGridDimension_computableInPolyTime hscale hc
  have hdegree : ComputableInPolyTime degree encBits encUnary :=
    unary_mul' (const (16*t+1)) (unary_mul' hdimension (unary_sub' hscale (const 1)))
  refine ⟨t,R,W,ht,hR,hW,hcoins,htapes,⟨hscale,hdegree,
    frontierReaderFilteredVerdict_computableInPolyTime hscale hc hdegree hR hW htapes (16*t),
    readerProofLength_computableInPolyTime hscale hc htapes hdegree⟩,?_⟩
  intro source _
  dsimp only
  have hb : 5 ≤ scale source := by dsimp only [scale]; omega
  have hL : 1 ≤ count source := by
    have hh := (tuple source ⟨0,pow_pos (by decide) _⟩ ⟨0,by omega⟩).isLt
    omega
  have hlog : Nat.clog 2 (count source) ≤ scale source := by dsimp only [scale]; omega
  have hk : 16*t+1 ≤ scale source := by dsimp only [scale]; omega
  have hcap : count source ≤ (scale source)^(readerGridDimension (scale source) (count source)) := by
    unfold readerGridDimension
    rw [max_eq_left (by omega : 2 ≤ scale source)]
    exact (Nat.le_pow_clog (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hfield : 16*t+1 ≤ 2^(readerFieldDegree (scale source)) := hk.trans (readerGridScale_le_card _)
  have hQ : 1 < 2^(readerFieldDegree (scale source)) := by omega
  have hpositions (i : Fin (2^(R source.length))) :
      W.queries (source, Cslib.BitString.lowBits (R source.length) i.val) = List.ofFn (fun h => (tuple source i h).val) :=
    congrFun (List.ofFn_injective (show List.ofFn (fun i => W.queries (source, Cslib.BitString.lowBits (R source.length) i.val)) =
      List.ofFn (fun i => List.ofFn (fun h => (tuple source i h).val)) from by
        simpa only [frontierSourceQueryTable] using
          (hcorrect source).2.2.1)) i
  refine ⟨?_,?_,?_⟩
  · unfold readerEdgeCount
    apply Nat.mul_pos
    · simp only [readerLeftCount,readerPointCount]
      positivity
    · have hfirst : 0 < 2^(readerFieldDegree (scale source))-16*t := by omega
      have hsecond : 0 < 2^(readerFieldDegree (scale source))-1 := by omega
      exact Nat.mul_pos hfirst (Nat.mul_pos hsecond
        (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)))
  · intro hsat
    obtain ⟨baseProof,_,hyes⟩ := (hcorrect source).2.2.2.2.2.1 hsat
    exact frontierReaderFilteredVerdict_completeness W scale count R (16*t) source
      (by omega) hL hcap hfield (tuple source) hpositions baseProof (fun tape _ => hyes tape)
  · intro hno δ hδ hδlt proof
    exact frontierReaderFilteredVerdict_soundness W scale count R (16*t) source hb hL hlog hk
      hcap (tuple source) hpositions η δ hη.le hδ hδlt ((hcorrect source).2.2.2.2.2.2 hno) proof

end PCP.MRTwoQuery

