import PCP.MRTwoQuery.Encoded.Curve
import PCP.EncodedLabelCover.Succinct.Tables

/-!
# Numbering of points and left vertices

Explicit numberings used by the encoded reader: points of `ReaderField b ^ m` by their
concatenated coefficient words (`readerPointEncode`, `readerPointNumber`), the right-vertex
count `readerPointCount`, left vertices `(tape index, x, y₁, y₂)` (`readerLeftNumber`), and FP
programs and address functions converting between numbered vertices and their encoded words.
-/

namespace PCP.MRTwoQuery
open PCP.HarshaSudan.BinaryPolynomial
open scoped BigOperators
attribute [local irreducible] readerLowerWord readerFieldEquiv

/-- The binary word of a point of `ReaderField b ^ m`: the coefficient words of its coordinates,
concatenated in increasing coordinate order. -/
noncomputable def readerPointEncode (b m : ℕ) (point : Fin m → ReaderField b) : List Bool :=
  (List.ofFn (fun s => readerFieldEncode b (point s))).flatten

theorem readerPointEncode_length (b m : ℕ) (point : Fin m → ReaderField b) :
    (readerPointEncode b m point).length=m*readerFieldDegree b := by
  simp only [readerPointEncode,List.length_flatten,List.map_ofFn,Function.comp_def,
    readerFieldEncode,List.length_ofFn,List.sum_ofFn,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]

/-- Decode a word into a point of `ReaderField b ^ m`: coordinate `s` is the field element whose
coefficient word is the `s`-th block of width `readerFieldDegree b`.  Inverse to
`readerPointEncode` on words of length `m * readerFieldDegree b`. -/
noncomputable def readerPointDecode (b m : ℕ) (word : List Bool) : Fin m → ReaderField b :=
  fun s => readerFieldDecode b (frontierReaderBlock (readerFieldDegree b) word s.val)

theorem readerPointDecode_encode (b m : ℕ) (point : Fin m → ReaderField b) :
    readerPointDecode b m (readerPointEncode b m point)=point := by
  funext s
  simp only [readerPointDecode, readerPointEncode, readerFieldBlock_encode, readerFieldDecode_encode]

theorem readerPointEncode_decode (b m : ℕ) (word : List Bool)
    (hlen : word.length=m*readerFieldDegree b) :
    readerPointEncode b m (readerPointDecode b m word)=word := by
  let w := readerFieldDegree b
  let f (i : Fin (m*w)) := word[i.val]'(by rw [hlen]; exact i.isLt)
  have hword : List.ofFn f = word := by
    apply List.ext_getElem
    · exact (List.length_ofFn).trans hlen.symm
    · intro i hi hj
      rw [List.getElem_ofFn]
  let rows := List.ofFn fun i : Fin m => List.ofFn fun j : Fin w =>
    f ⟨i.val*w+j.val, (Nat.add_lt_add_left j.isLt _).trans_le (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right w i.isLt)⟩
  have hrows : rows.flatten = word := (List.ofFn_mul f).symm.trans hword
  have hw : ∀ row ∈ rows, row.length = w := by
    intro row hrow
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
    exact List.length_ofFn
  have hread (i : Fin m) : frontierReaderBlock w word i.val =
      rows[i.val]'(by simpa only [rows, List.length_ofFn] using i.isLt) := by
    rw [← hrows]
    exact PCP.Succinct.take_drop_flatten_row w rows hw i.val _
  calc
    _ = rows.flatten := by
      apply congrArg List.flatten
      apply List.ext_getElem
      · simp only [rows, List.length_ofFn]
      · intro i hi hj
        let j : Fin m := ⟨i, by simpa only [rows, List.length_ofFn] using hj⟩
        change (List.ofFn (fun s => readerFieldEncode b (readerPointDecode b m word s)))[i] = _
        rw [List.getElem_ofFn]
        change readerFieldEncode b (readerFieldDecode b (frontierReaderBlock w word j.val)) = _
        rw [hread j]
        exact readerFieldEncode_decode _ _ (hw _ (List.getElem_mem _))
    _ = word := hrows

/-- The numbering of points of `ReaderField b ^ m` by the little-endian value of their words
`readerPointEncode`, with inverse given by `readerPointDecode`. -/
noncomputable def readerPointNumber (b m : ℕ) :
    (Fin m → ReaderField b) ≃ Fin (2^(m*readerFieldDegree b)) where
  toFun point := ⟨Turing.MultiTapeTM.ofBits (readerPointEncode b m point),by
    have h := Turing.MultiTapeTM.ofBits_lt_two_pow (readerPointEncode b m point)
    rwa [readerPointEncode_length] at h⟩
  invFun index := readerPointDecode b m (Cslib.BitString.lowBits (m*readerFieldDegree b) index.val)
  left_inv point := by
    have hbound := Turing.MultiTapeTM.ofBits_lt_two_pow (readerPointEncode b m point)
    rw [readerPointEncode_length] at hbound
    have h : Cslib.BitString.lowBits (m*readerFieldDegree b)
        (Turing.MultiTapeTM.ofBits (readerPointEncode b m point)) = readerPointEncode b m point :=
      Turing.MultiTapeTM.ofBits_injective_of_length_eq
        ((Cslib.BitString.length_lowBits _ _).trans (readerPointEncode_length b m point).symm)
        (Turing.MultiTapeTM.ofBits_lowBits hbound)
    dsimp only
    rw [h,readerPointDecode_encode]
  right_inv index := by
    apply Fin.ext
    dsimp only
    rw [readerPointEncode_decode b m _ (Cslib.BitString.length_lowBits _ _),
      Turing.MultiTapeTM.ofBits_lowBits index.isLt]

/-- The number of right vertices: the number `2^(m * readerFieldDegree b)` of points of
`ReaderField b ^ m` at the grid dimension `m = readerGridDimension b L`. -/
def readerPointCount (b L : ℕ) : ℕ := 2^(readerGridDimension b L*readerFieldDegree b)

theorem readerPointCount_le (b L : ℕ) :
    readerPointCount b L ≤ ((max b 2)^5*max L 1)^128 := by
  let B := max b 2
  let C := max L 1
  have hB : 2 ≤ B := Nat.le_max_right _ _
  have hC : 1 ≤ C := Nat.le_max_right _ _
  have hm : readerGridDimension b L ≤ readerGridDimension B C := by
    unfold readerGridDimension
    rw [max_eq_left hB]
    exact max_le_max le_rfl (Nat.clog_mono_right B (Nat.le_max_left _ _))
  calc
    readerPointCount b L = (2^(readerFieldDegree b))^(readerGridDimension b L) := by
      rw [readerPointCount,← pow_mul,Nat.mul_comm]
    _ ≤ (B^128)^(readerGridDimension b L) := Nat.pow_le_pow_left (readerFieldCard_le b) _
    _ = (B^(readerGridDimension b L))^128 := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _ ≤ (B^(readerGridDimension B C))^128 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) hm) _
    _ ≤ (B^5*C)^128 := Nat.pow_le_pow_left (readerGridPower_le B C hB hC) _

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem readerPointCount_computableInPolyTime {α : Type} {input : α ↪ List Bool}
    {scale count : α → ℕ} (hs : ComputableInPolyTime scale input encUnary)
    (hc : ComputableInPolyTime count input encUnary) :
    ComputableInPolyTime (fun x => readerPointCount (scale x) (count x)) input encUnary := by
  have hw := unary_mul' (readerGridDimension_computableInPolyTime hs hc)
    (readerFieldDegree_computableInPolyTime hs)
  have hcap := (unary_pow 128).comp (unary_mul' ((unary_pow 5).comp (unary_max' hs (const 2)))
    (unary_max' hc (const 1)))
  exact binary_to_unary_bounded (binary_two_pow.comp hw) hcap
    (fun x => readerPointCount_le (scale x) (count x))

/-- Decode the point number from the fixed-width prefix of its field words. -/
def frontierReaderPointAddress (scale count : List Bool → ℕ) (p : List Bool × List Bool) : ℕ :=
  Turing.MultiTapeTM.ofBits (p.2.take
    (readerGridDimension (scale p.1) (count p.1) * readerFieldDegree (scale p.1)))

theorem frontierReaderPointAddress_lt (scale count : List Bool → ℕ) (source word : List Bool) :
    frontierReaderPointAddress scale count (source,word) <
      readerPointCount (scale source) (count source) :=
  (Turing.MultiTapeTM.ofBits_lt_two_pow _).trans_le
    (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))

theorem frontierReaderPointAddress_reflect (scale count : List Bool → ℕ) (source : List Bool)
    (point : Fin (readerGridDimension (scale source) (count source)) → ReaderField (scale source)) :
    frontierReaderPointAddress scale count (source,readerPointEncode (scale source) _ point) =
      ((readerPointNumber (scale source) _) point).val := by
  simp only [frontierReaderPointAddress, ← readerPointEncode_length (scale source) _ point,
    List.take_length]
  rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderPointAddress_computableInPolyTime {scale count : List Bool → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary) :
    ComputableInPolyTime (frontierReaderPointAddress scale count) (encPair encBits encBits) encUnary := by
  have hx := fst encBits encBits
  have hw := unary_mul' (readerGridDimension_computableInPolyTime (hs.comp hx) (hc.comp hx))
    (readerFieldDegree_computableInPolyTime (hs.comp hx))
  have hsize := (readerPointCount_computableInPolyTime hs hc).comp hx
  exact binary_to_unary_bounded (bitsToNat.comp (bitsTakeWithInput (snd encBits encBits) hw))
    hsize (fun p => (ofBits_lt_two_pow _).le.trans
      (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _)))

/-- The numbering of left vertices `(tape index, x, y₁, y₂)` by mixed radix over the tape index
and the three point numbers `readerPointNumber`, with the tape index most significant. -/
noncomputable def readerLeftNumber (b m N : ℕ) :
    Section10Left (ReaderField b) m N ≃
      Fin (N*(2^(m*readerFieldDegree b)*(2^(m*readerFieldDegree b)*2^(m*readerFieldDegree b)))) :=
  (Equiv.prodCongr (Equiv.refl (Fin N))
    ((Equiv.prodCongr (readerPointNumber b m)
      ((Equiv.prodCongr (readerPointNumber b m) (readerPointNumber b m)).trans finProdFinEquiv)).trans
        finProdFinEquiv)).trans finProdFinEquiv

/-- The number of left vertices: `N` tape indices times the cube of the point count. -/
def readerLeftCount (N b L : ℕ) : ℕ :=
  N*(readerPointCount b L*(readerPointCount b L*readerPointCount b L))

/-- Decode a numbered left vertex into its tape index and three field vectors. -/
def frontierReaderLeftWord (scale count : List Bool → ℕ) (p : List Bool × ℕ) :
    ℕ × (List Bool × (List Bool × List Bool)) :=
  let n := readerPointCount (scale p.1) (count p.1)
  let width := readerGridDimension (scale p.1) (count p.1)*readerFieldDegree (scale p.1)
  let residual := p.2%(n*(n*n))
  let finalPair := residual%(n*n)
  (p.2/(n*(n*n)), Cslib.BitString.lowBits width (residual/(n*n)),
    Cslib.BitString.lowBits width (finalPair/n), Cslib.BitString.lowBits width (finalPair%n))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderLeftWord_computableInPolyTime {scale count : List Bool → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary) :
    ComputableInPolyTime (frontierReaderLeftWord scale count) (encPair encBits encUnary)
      (encPair encUnary (encPair encBits (encPair encBits encBits))) := by
  have hx := fst encBits encUnary
  have hn := (readerPointCount_computableInPolyTime hs hc).comp hx
  have hw := unary_mul' (readerGridDimension_computableInPolyTime (hs.comp hx) (hc.comp hx))
    (readerFieldDegree_computableInPolyTime (hs.comp hx))
  have hnn := unary_mul' hn hn
  have hnnn := unary_mul' hn hnn
  have hi := snd encBits encUnary
  have hr := unary_mod' hi hnnn
  have hp := unary_mod' hr hnn
  have hword {rank : List Bool × ℕ → ℕ}
      (h : ComputableInPolyTime rank (encPair encBits encUnary) encUnary) :=
    bitsLow hw (unary_to_binary.comp h)
  apply ((unary_div' hi hnnn).prod ((hword (unary_div' hr hnn)).prod
    ((hword (unary_div' hp hn)).prod (hword (unary_mod' hp hn))))).of_enc_eq
  intro p
  rfl

theorem frontierReaderLeftWord_reflect (scale count : List Bool → ℕ) (source : List Bool) (N : ℕ)
    (index : Fin (readerLeftCount N (scale source) (count source))) :
    let a := (readerLeftNumber (scale source) (readerGridDimension (scale source) (count source)) N).symm index
    frontierReaderLeftWord scale count (source,index.val) =
      (a.1.val, readerPointEncode (scale source) _ a.2.1,
        readerPointEncode (scale source) _ a.2.2.1, readerPointEncode (scale source) _ a.2.2.2) := by
  let P := readerPointCount (scale source) (count source)
  let w := readerGridDimension (scale source) (count source)*readerFieldDegree (scale source)
  let outer : Fin N × Fin (P*(P*P)) := finProdFinEquiv.symm index
  let middle : Fin P × Fin (P*P) := finProdFinEquiv.symm outer.2
  let inner : Fin P × Fin P := finProdFinEquiv.symm middle.2
  have hpoint (i : Fin P) : Cslib.BitString.lowBits w i.val =
      readerPointEncode (scale source) _ ((readerPointNumber (scale source) _).symm i) :=
    (readerPointEncode_decode _ _ _ (Cslib.BitString.length_lowBits _ _)).symm
  change (outer.1.val, Cslib.BitString.lowBits w middle.1.val, Cslib.BitString.lowBits w inner.1.val,
    Cslib.BitString.lowBits w inner.2.val) = _
  rw [hpoint middle.1, hpoint inner.1, hpoint inner.2]
  rfl

/-- Number the right endpoint computed by the Frontier manifold reader. -/
def frontierReaderManifoldAddress (scale count : List Bool → ℕ) (R : ℕ → ℕ)
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (k : ℕ)
    (p : List Bool × (ℕ × (List Bool × (List Bool × (List Bool × List Bool))))) : ℕ :=
  frontierReaderPointAddress scale count (p.1,frontierReaderManifold scale count R W k p)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderManifoldAddress_runtime_computableInPolyTime
    {scale count arity : List Bool → ℕ} {R : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits)
    (hk : ComputableInPolyTime arity encBits encUnary) :
    ComputableInPolyTime (fun p : List Bool × (ℕ × (List Bool × (List Bool × (List Bool × List Bool)))) =>
      frontierReaderManifoldAddress scale count R W (arity p.1) p)
      (encPair encBits (encPair encUnary (encPair encBits (encPair encBits (encPair encBits encBits)))))
      encUnary := by
  have hm := frontierReaderManifold_runtime_computableInPolyTime hs hc hR hW hk
  exact (frontierReaderPointAddress_computableInPolyTime hs hc).comp ((fst encBits _).prod hm)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderManifoldAddress_computableInPolyTime
    {scale count : List Bool → ℕ} {R : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits) (k : ℕ) :
    ComputableInPolyTime (frontierReaderManifoldAddress scale count R W k)
      (encPair encBits (encPair encUnary (encPair encBits (encPair encBits (encPair encBits encBits)))))
      encUnary :=
  (frontierReaderManifoldAddress_runtime_computableInPolyTime hs hc hR hW (const k)).of_enc_eq
    (fun _ => rfl)

theorem frontierReaderManifoldAddress_reflect
    (scale count : List Bool → ℕ) (R : ℕ → ℕ) (W : Cslib.Complexity.PCPVerifier (List Bool))
    (k : ℕ) (source : List Bool) (hb : 2 ≤ scale source) (hL : 1 ≤ count source)
    (hcap : count source ≤ (scale source)^(readerGridDimension (scale source) (count source)))
    (i : Fin (2^(R source.length))) (position : Fin k → Fin (count source))
    (hpositions : W.queries (source, Cslib.BitString.lowBits (R source.length) i.val) =
      List.ofFn (fun h => (position h).val))
    [DecidableEq (ReaderField (scale source))]
    (x y1 y2 : Fin (readerGridDimension (scale source) (count source)) → ReaderField (scale source))
    (label : Section10Label (ReaderField (scale source))) :
    frontierReaderManifoldAddress scale count R W k (source,i.val,
      (List.ofFn (fun j => readerFieldEncode (scale source) (section10LabelPoint label j))).flatten,
      readerPointEncode (scale source) _ x, readerPointEncode (scale source) _ y1,
      readerPointEncode (scale source) _ y2) =
      ((readerPointNumber (scale source) _) (section10Manifold
        (fun j : Fin (k+1) => readerFieldDecode (scale source)
          (Cslib.BitString.lowBits (readerFieldDegree (scale source)) j.val))
        (fun _ h => readerGridPoint (scale source) _ (count source) hcap (position h))
        (i,x,y1,y2) label)).val := by
  unfold frontierReaderManifoldAddress
  unfold readerPointEncode
  rw [frontierReaderManifold_reflect scale count R W k source hb hL hcap i position hpositions]
  exact frontierReaderPointAddress_reflect scale count source _

end PCP.MRTwoQuery
