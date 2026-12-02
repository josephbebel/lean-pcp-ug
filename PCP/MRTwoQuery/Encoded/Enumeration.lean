import PCP.MRTwoQuery.Encoded.Numbering

/-!
# Enumeration of reader field elements, labels and edges

Explicit numberings used by the encoded reader: field elements by their little-endian
coefficient words (`readerFieldNumber`), constrained labels `(t, t0, t1, t2)`
(`readerConstrainedLabelCount`, `readerConstrainedLabelNumber`), and constrained edges
(`readerEdgeNumber`), together with the FP programs writing a numbered label or edge and the
left and right endpoint addresses of a numbered edge.
-/

namespace PCP.MRTwoQuery
open PCP.HarshaSudan.BinaryPolynomial
attribute [local irreducible] readerLowerWord readerFieldEquiv

/-- The numbering of reader field elements by the value of their little-endian coefficient
words. -/
noncomputable def readerFieldNumber (b : ℕ) : ReaderField b ≃ Fin (2^(readerFieldDegree b)) where
  toFun x := ⟨Turing.MultiTapeTM.ofBits (readerFieldEncode b x),by
    have h := Turing.MultiTapeTM.ofBits_lt_two_pow (readerFieldEncode b x)
    simpa only [readerFieldEncode,List.length_ofFn] using h⟩
  invFun i := readerFieldDecode b (Cslib.BitString.lowBits (readerFieldDegree b) i.val)
  left_inv x := by
    have hw : (readerFieldEncode b x).length = readerFieldDegree b := by
      simp only [readerFieldEncode,List.length_ofFn]
    have hbound := Turing.MultiTapeTM.ofBits_lt_two_pow (readerFieldEncode b x)
    rw [hw] at hbound
    have h : Cslib.BitString.lowBits (readerFieldDegree b)
        (Turing.MultiTapeTM.ofBits (readerFieldEncode b x)) = readerFieldEncode b x :=
      Turing.MultiTapeTM.ofBits_injective_of_length_eq
        ((Cslib.BitString.length_lowBits _ _).trans hw.symm)
        (Turing.MultiTapeTM.ofBits_lowBits hbound)
    dsimp only
    rw [h,readerFieldDecode_encode]
  right_inv i := by
    apply Fin.ext
    dsimp only
    rw [readerFieldEncode_decode b _ (Cslib.BitString.length_lowBits _ _),
      Turing.MultiTapeTM.ofBits_lowBits i.isLt]

theorem readerFieldNumber_zero (b : ℕ) : ((readerFieldNumber b) 0).val=0 := by
  have hz : Cslib.BitString.lowBits (readerFieldDegree b) 0 =
      List.replicate (readerFieldDegree b) false := by
    apply Turing.MultiTapeTM.ofBits_injective_of_length_eq
    · simp only [Cslib.BitString.length_lowBits, List.length_replicate]
    · rw [Turing.MultiTapeTM.ofBits_lowBits (pow_pos (by decide) _),
        Turing.MultiTapeTM.ofBits_replicate_false]
  have hzero : (readerFieldNumber b).symm ⟨0,pow_pos (by decide) _⟩=0 := by
    change readerFieldDecode b (Cslib.BitString.lowBits (readerFieldDegree b) 0)=0
    unfold readerFieldDecode
    rw [hz,decode_zero_run,map_zero]
    rfl
  rw [← hzero]
  exact congrArg Fin.val ((readerFieldNumber b).apply_symm_apply _)

theorem readerFieldNumber_eq_zero (b : ℕ) (x : ReaderField b) :
    ((readerFieldNumber b) x).val=0 ↔ x=0 := by
  constructor
  · intro h
    apply (readerFieldNumber b).injective
    exact Fin.ext (h.trans (readerFieldNumber_zero b).symm)
  · rintro rfl
    exact readerFieldNumber_zero b

/-- A field element avoids the first `k` scalar nodes (the elements numbered `0, …, k-1`)
exactly when its number is at least `k`. -/
theorem readerFieldNumber_avoids_prefix (b k : ℕ) (hk : k ≤ 2^(readerFieldDegree b))
    [DecidableEq (ReaderField b)] (x : ReaderField b) :
    x ∉ Finset.image (fun j : Fin k => readerFieldDecode b
      (Cslib.BitString.lowBits (readerFieldDegree b) j.val)) Finset.univ ↔ k ≤ ((readerFieldNumber b) x).val := by
  constructor
  · intro h
    by_contra hn
    have hlt : ((readerFieldNumber b) x).val < k := by omega
    apply h
    refine Finset.mem_image.mpr ⟨⟨((readerFieldNumber b) x).val,hlt⟩,Finset.mem_univ _,?_⟩
    exact (readerFieldNumber b).symm_apply_apply x
  · intro h hbad
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hbad
    have heq := congrArg (fun y => ((readerFieldNumber b) y).val) hj
    have hjval : ((readerFieldNumber b) (readerFieldDecode b
        (Cslib.BitString.lowBits (readerFieldDegree b) j.val))).val=j.val :=
      congrArg Fin.val ((readerFieldNumber b).apply_symm_apply ⟨j.val,j.isLt.trans_le hk⟩)
    rw [hjval] at heq
    have hjlt := j.isLt
    omega

/-- Constrained labels `(t, t0, t1, t2)` as digit tuples: `t` is shifted down by `k` (it avoids
the first `k` scalar nodes), `t0` down by `1` (it is nonzero), and `t1, t2` are unrestricted. -/
noncomputable def readerConstrainedLabelDigits (b k : ℕ) (hk : k ≤ 2^(readerFieldDegree b))
    [DecidableEq (ReaderField b)] :
    section10ConstrainedLabel (fun j : Fin (k+1) => readerFieldDecode b
      (Cslib.BitString.lowBits (readerFieldDegree b) j.val)) ≃
      Fin (2^(readerFieldDegree b)-k) × Fin (2^(readerFieldDegree b)-1) ×
        Fin (2^(readerFieldDegree b)) × Fin (2^(readerFieldDegree b)) where
  toFun label :=
    (⟨((readerFieldNumber b) label.1.1).val-k,by
      have hb := ((readerFieldNumber b) label.1.1).isLt
      have hlo : k ≤ ((readerFieldNumber b) label.1.1).val :=
        (readerFieldNumber_avoids_prefix b k hk _).mp (by simpa only [Fin.val_castSucc] using label.2)
      omega⟩,
    ⟨((readerFieldNumber b) label.1.2.1.1).val-1,by
      have hb := ((readerFieldNumber b) label.1.2.1.1).isLt
      have hn : ((readerFieldNumber b) label.1.2.1.1).val ≠ 0 :=
        fun h => label.1.2.1.2 ((readerFieldNumber_eq_zero b _).mp h)
      omega⟩,
    (readerFieldNumber b) label.1.2.2.1,(readerFieldNumber b) label.1.2.2.2)
  invFun digits :=
    ⟨((readerFieldNumber b).symm ⟨digits.1.val+k,by have h := digits.1.isLt; omega⟩,
      ⟨(readerFieldNumber b).symm ⟨digits.2.1.val+1,by have h := digits.2.1.isLt; omega⟩,by
        intro hz
        have heq := congrArg (fun y => ((readerFieldNumber b) y).val) hz
        rw [Equiv.apply_symm_apply,readerFieldNumber_zero] at heq
        change digits.2.1.val+1=0 at heq
        omega⟩,
      (readerFieldNumber b).symm digits.2.2.1,(readerFieldNumber b).symm digits.2.2.2),by
      apply (readerFieldNumber_avoids_prefix b k hk _).mpr
      rw [Equiv.apply_symm_apply]
      change k ≤ digits.1.val+k
      omega⟩
  left_inv label := by
    apply Subtype.ext
    apply Prod.ext
    · apply (readerFieldNumber b).injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      have hlo := (readerFieldNumber_avoids_prefix b k hk label.1.1).mp
        (by simpa only [Fin.val_castSucc] using label.2)
      exact Nat.sub_add_cancel hlo
    · apply Prod.ext
      · apply Subtype.ext
        apply (readerFieldNumber b).injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        change (((readerFieldNumber b) label.1.2.1.1).val-1)+1=((readerFieldNumber b) label.1.2.1.1).val
        have hn : ((readerFieldNumber b) label.1.2.1.1).val ≠ 0 :=
          fun h => label.1.2.1.2 ((readerFieldNumber_eq_zero b _).mp h)
        omega
      · simp only [Equiv.symm_apply_apply]
  right_inv digits := by
    apply Prod.ext
    · apply Fin.ext
      simp only [Equiv.apply_symm_apply]
      omega
    · apply Prod.ext
      · apply Fin.ext
        simp only [Equiv.apply_symm_apply]
        omega
      · simp only [Equiv.apply_symm_apply]

/-- The number `(Q - k) (Q - 1) Q²` of constrained labels, `Q = 2^(readerFieldDegree b)`;
truncated subtraction makes it `0` when `k ≥ Q`. -/
def readerConstrainedLabelCount (b k : ℕ) : ℕ :=
  (2^(readerFieldDegree b)-k)*((2^(readerFieldDegree b)-1)*(2^(readerFieldDegree b)*2^(readerFieldDegree b)))

/-- The numbering of constrained labels by `Fin (readerConstrainedLabelCount b k)`, mixed radix
over the digits of `readerConstrainedLabelDigits` with `t` most significant. -/
noncomputable def readerConstrainedLabelNumber (b k : ℕ) (hk : k ≤ 2^(readerFieldDegree b))
    [DecidableEq (ReaderField b)] :
    section10ConstrainedLabel (fun j : Fin (k+1) => readerFieldDecode b
      (Cslib.BitString.lowBits (readerFieldDegree b) j.val)) ≃ Fin (readerConstrainedLabelCount b k) :=
  (readerConstrainedLabelDigits b k hk).trans
    ((Equiv.prodCongr (Equiv.refl _)
      ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans finProdFinEquiv)

/-- Serialize the four field words of a numbered constrained edge label. -/
def frontierReaderLabelWord (scale : List Bool → ℕ) (k : ℕ) (p : List Bool × ℕ) : List Bool :=
  let width := readerFieldDegree (scale p.1)
  let q := 2^width
  let tailSize := (q-1)*(q*q)
  let residual := p.2 % tailSize
  let finalPair := residual % (q*q)
  Cslib.BitString.lowBits width (p.2/tailSize+k) ++ Cslib.BitString.lowBits width (residual/(q*q)+1) ++
    Cslib.BitString.lowBits width (finalPair/q) ++ Cslib.BitString.lowBits width (finalPair%q)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem readerFieldCard_computableInPolyTime {α : Type} {input : α ↪ List Bool}
    {scale : α → ℕ} (hs : ComputableInPolyTime scale input encUnary) :
    ComputableInPolyTime (fun x => 2^(readerFieldDegree (scale x))) input encUnary :=
  binary_to_unary_bounded (binary_two_pow.comp (readerFieldDegree_computableInPolyTime hs))
    ((unary_pow 128).comp (unary_max' hs (const 2))) (fun x => readerFieldCard_le (scale x))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem readerConstrainedLabelCount_runtime_computableInPolyTime {α : Type} {input : α ↪ List Bool}
    {scale arity : α → ℕ} (hs : ComputableInPolyTime scale input encUnary)
    (hk : ComputableInPolyTime arity input encUnary) :
    ComputableInPolyTime (fun x => readerConstrainedLabelCount (scale x) (arity x)) input encUnary := by
  have hq := readerFieldCard_computableInPolyTime hs
  exact unary_mul' (unary_sub' hq hk) (unary_mul' (unary_sub' hq (const 1)) (unary_mul' hq hq))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem readerConstrainedLabelCount_computableInPolyTime {α : Type} {input : α ↪ List Bool}
    {scale : α → ℕ} (hs : ComputableInPolyTime scale input encUnary) (k : ℕ) :
    ComputableInPolyTime (fun x => readerConstrainedLabelCount (scale x) k) input encUnary :=
  readerConstrainedLabelCount_runtime_computableInPolyTime hs (const k)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderLabelWord_runtime_computableInPolyTime {scale arity : List Bool → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hk : ComputableInPolyTime arity encBits encUnary) :
    ComputableInPolyTime (fun p : List Bool × ℕ => frontierReaderLabelWord scale (arity p.1) p)
      (encPair encBits encUnary) encBits := by
  have hx := fst encBits encUnary
  have hs' := hs.comp hx
  have hw := readerFieldDegree_computableInPolyTime hs'
  have hq := readerFieldCard_computableInPolyTime hs'
  have hqq := unary_mul' hq hq
  have htail := unary_mul' (unary_sub' hq (const 1)) hqq
  have hi := snd encBits encUnary
  have hr := unary_mod' hi htail
  have hp := unary_mod' hr hqq
  have hw0 := bitsLow hw
    (unary_to_binary.comp (unary_add' (unary_div' hi htail) (hk.comp hx)))
  have hw1 := bitsLow hw
    (unary_to_binary.comp (unary_add' (unary_div' hr hqq) (const 1)))
  have hw2 := bitsLow hw (unary_to_binary.comp (unary_div' hp hq))
  have hw3 := bitsLow hw (unary_to_binary.comp (unary_mod' hp hq))
  exact (bitsAppend (bitsAppend (bitsAppend hw0 hw1) hw2) hw3).of_enc_eq fun _ => rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderLabelWord_computableInPolyTime {scale : List Bool → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary) (k : ℕ) :
    ComputableInPolyTime (frontierReaderLabelWord scale k) (encPair encBits encUnary) encBits :=
  (frontierReaderLabelWord_runtime_computableInPolyTime hs
    (const (encIn := encBits) (encOut := encUnary) k)).of_enc_eq (fun _ => rfl)

theorem frontierReaderLabelWord_reflect (scale : List Bool → ℕ) (k : ℕ) (source : List Bool)
    (hk : k ≤ 2^(readerFieldDegree (scale source))) [DecidableEq (ReaderField (scale source))]
    (index : Fin (readerConstrainedLabelCount (scale source) k)) :
    frontierReaderLabelWord scale k (source,index.val) =
      readerPointEncode (scale source) 4 (section10LabelPoint
        ((readerConstrainedLabelNumber (scale source) k hk).symm index).1) := by
  let Q := 2^(readerFieldDegree (scale source))
  let outer : Fin (Q-k) × Fin ((Q-1)*(Q*Q)) := finProdFinEquiv.symm index
  let middle : Fin (Q-1) × Fin (Q*Q) := finProdFinEquiv.symm outer.2
  let inner : Fin Q × Fin Q := finProdFinEquiv.symm middle.2
  let t : Fin Q := ⟨outer.1.val+k,by have h := outer.1.isLt; omega⟩
  let t0 : Fin Q := ⟨middle.1.val+1,by have h := middle.1.isLt; omega⟩
  have hencode (i : Fin Q) : readerFieldEncode (scale source) ((readerFieldNumber (scale source)).symm i) =
      Cslib.BitString.lowBits (readerFieldDegree (scale source)) i.val :=
    readerFieldEncode_decode _ _ (Cslib.BitString.length_lowBits _ _)
  change (Cslib.BitString.lowBits (readerFieldDegree (scale source)) t.val ++
    Cslib.BitString.lowBits (readerFieldDegree (scale source)) t0.val ++
    Cslib.BitString.lowBits (readerFieldDegree (scale source)) inner.1.val ++
    Cslib.BitString.lowBits (readerFieldDegree (scale source)) inner.2.val) =
      (List.ofFn (fun j : Fin 4 => readerFieldEncode (scale source)
        (if j=0 then (readerFieldNumber (scale source)).symm t
         else if j=1 then (readerFieldNumber (scale source)).symm t0
         else if j=2 then (readerFieldNumber (scale source)).symm inner.1
         else (readerFieldNumber (scale source)).symm inner.2))).flatten
  simp only [List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.append_nil,
    Fin.reduceEq,ite_true,ite_false,hencode]
  simp [Fin.ext_iff,hencode,List.append_assoc]

/-- The number of constrained edges: left vertices times constrained labels. -/
def readerEdgeCount (N b L k : ℕ) : ℕ := readerLeftCount N b L*readerConstrainedLabelCount b k

/-- The numbering of constrained edges: the left vertex number times the label count, plus the
label number. -/
noncomputable def readerEdgeNumber (b m N k : ℕ) (hk : k ≤ 2^(readerFieldDegree b))
    [DecidableEq (ReaderField b)] :
    section10ConstrainedEdge (m := m) (N := N) (fun j : Fin (k+1) => readerFieldDecode b
      (Cslib.BitString.lowBits (readerFieldDegree b) j.val)) ≃
      Fin ((N*(2^(m*readerFieldDegree b)*(2^(m*readerFieldDegree b)*2^(m*readerFieldDegree b))))*
        readerConstrainedLabelCount b k) :=
  (section10ConstrainedEdgeEquiv _).trans
    ((Equiv.prodCongr (readerLeftNumber b m N) (readerConstrainedLabelNumber b k hk)).trans finProdFinEquiv)

theorem readerEdgeLeftIndex_reflect (scale count : List Bool → ℕ) (k : ℕ) (source : List Bool)
    (hk : k ≤ 2^(readerFieldDegree (scale source))) [DecidableEq (ReaderField (scale source))]
    (N : ℕ) (index : Fin (readerEdgeCount N (scale source) (count source) k)) :
    let e := (readerEdgeNumber (scale source) (readerGridDimension (scale source) (count source)) N k hk).symm index
    index.val / readerConstrainedLabelCount (scale source) k =
      ((readerLeftNumber (scale source) _ N) e.1.1).val := by
  let outer : Fin (readerLeftCount N (scale source) (count source)) ×
      Fin (readerConstrainedLabelCount (scale source) k) := finProdFinEquiv.symm index
  change outer.1.val=((readerLeftNumber (scale source) _ N) ((readerLeftNumber (scale source) _ N).symm outer.1)).val
  exact (congrArg Fin.val ((readerLeftNumber (scale source) _ N).apply_symm_apply outer.1)).symm

/-- Decode a numbered edge and compute its Frontier right endpoint. -/
def frontierReaderEdgeRightAddress (scale count : List Bool → ℕ) (R : ℕ → ℕ)
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (k : ℕ) (p : List Bool × ℕ) : ℕ :=
  let c := readerConstrainedLabelCount (scale p.1) k
  let left := frontierReaderLeftWord scale count (p.1,p.2/c)
  let label := frontierReaderLabelWord scale k (p.1,p.2%c)
  frontierReaderManifoldAddress scale count R W k (p.1,left.1,label,left.2)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderEdgeRightAddress_runtime_computableInPolyTime
    {scale count arity : List Bool → ℕ} {R : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits)
    (hk : ComputableInPolyTime arity encBits encUnary) :
    ComputableInPolyTime (fun p : List Bool × ℕ =>
      frontierReaderEdgeRightAddress scale count R W (arity p.1) p)
      (encPair encBits encUnary) encUnary := by
  have hx := fst encBits encUnary
  have hi := snd encBits encUnary
  have hn := readerConstrainedLabelCount_runtime_computableInPolyTime (hs.comp hx) (hk.comp hx)
  have hleft := (frontierReaderLeftWord_computableInPolyTime hs hc).comp
    (hx.prod (unary_div' hi hn))
  have hlabel := (frontierReaderLabelWord_runtime_computableInPolyTime hs hk).comp
    (hx.prod (unary_mod' hi hn))
  apply ((frontierReaderManifoldAddress_runtime_computableInPolyTime hs hc hR hW hk).comp
    (hx.prod (hleft.fst'.prod (hlabel.prod hleft.snd')))).of_enc_eq
  intro p
  rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderEdgeRightAddress_computableInPolyTime
    {scale count : List Bool → ℕ} {R : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits) (k : ℕ) :
    ComputableInPolyTime (frontierReaderEdgeRightAddress scale count R W k)
      (encPair encBits encUnary) encUnary :=
  (frontierReaderEdgeRightAddress_runtime_computableInPolyTime hs hc hR hW (const k)).of_enc_eq
    (fun _ => rfl)

theorem frontierReaderEdgeRightAddress_reflect (scale count : List Bool → ℕ) (R : ℕ → ℕ)
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (k : ℕ) (source : List Bool)
    (hb : 2 ≤ scale source) (hL : 1 ≤ count source)
    (hcap : count source ≤ (scale source)^(readerGridDimension (scale source) (count source)))
    (hk : k ≤ 2^(readerFieldDegree (scale source)))
    (position : Fin (2^(R source.length)) → Fin k → Fin (count source))
    (hpositions : ∀ i, W.queries (source, Cslib.BitString.lowBits (R source.length) i.val) =
      List.ofFn (fun h => (position i h).val))
    [DecidableEq (ReaderField (scale source))]
    (index : Fin (readerEdgeCount (2^(R source.length)) (scale source) (count source) k)) :
    let e := (readerEdgeNumber (scale source) (readerGridDimension (scale source) (count source))
      (2^(R source.length)) k hk).symm index
    frontierReaderEdgeRightAddress scale count R W k (source,index.val) =
      ((readerPointNumber (scale source) _) (section10ConstrainedEdgeRight
        (fun j : Fin (k+1) => readerFieldDecode (scale source)
          (Cslib.BitString.lowBits (readerFieldDegree (scale source)) j.val))
        (fun a h => readerGridPoint (scale source) _ (count source) hcap (position a h)) e)).val := by
  intro e
  let c := readerConstrainedLabelCount (scale source) k
  let outer : Fin (readerLeftCount (2^(R source.length)) (scale source) (count source)) ×
      Fin c := finProdFinEquiv.symm index
  unfold frontierReaderEdgeRightAddress
  change frontierReaderManifoldAddress scale count R W k
    (source,(frontierReaderLeftWord scale count (source,outer.1.val)).1,
      frontierReaderLabelWord scale k (source,outer.2.val),
      (frontierReaderLeftWord scale count (source,outer.1.val)).2) = _
  rw [frontierReaderLeftWord_reflect scale count source (2^(R source.length)) outer.1,
    frontierReaderLabelWord_reflect scale k source hk]
  exact frontierReaderManifoldAddress_reflect scale count R W k source hb hL hcap _ _
    (hpositions _) _ _ _ _

end PCP.MRTwoQuery
