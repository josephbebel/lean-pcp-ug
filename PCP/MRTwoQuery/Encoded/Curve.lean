import PCP.MRTwoQuery.Encoded.Grid
import PCP.MRTwoQuery.Section10.RMLPRConstruction
import PCP.MRTwoQuery.Encoded.Field
import PCP.MRTwoQuery.Encoded.Queries

/-!
# Frontier curve and manifold-coordinate programs

The encoded reader evaluates the §10 manifold of Moshkovitz–Raz from a Frontier verifier's
query tuple, a free point, and the edge label. The reflection lemmas identify the serialized
result with the manifold defined over the reader field.
-/

namespace PCP.MRTwoQuery
open PCP.HarshaSudan.BinaryPolynomial
open scoped BigOperators
attribute [local irreducible] readerLowerWord readerFieldEquiv

/-- The product of the differences from every interpolation node except `h`. -/
def frontierReaderNodeProduct (scale : List Bool → ℕ) : List ℕ → ℕ →
    List Bool × List Bool → List Bool
  | [], _, _ => [true]
  | j::slots, h, p =>
    if j = h then frontierReaderNodeProduct scale slots h p
    else frontierReaderFieldMul scale (p.1,
      frontierReaderFieldAdd scale (p.1,p.2,Cslib.BitString.lowBits (readerFieldDegree (scale p.1)) j),
      frontierReaderNodeProduct scale slots h p)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderNodeProduct_computableInPolyTime {scale : List Bool → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary) (slots : List ℕ) (h : ℕ) :
    ComputableInPolyTime (frontierReaderNodeProduct scale slots h) (encPair encBits encBits) encBits := by
  have hx := fst encBits encBits
  have hy := snd encBits encBits
  have hw := readerFieldDegree_computableInPolyTime (hs.comp hx)
  induction slots with
  | nil => exact const [true]
  | cons j slots ih =>
    by_cases hj : j = h
    · simpa only [frontierReaderNodeProduct,hj,ite_true] using ih
    · have hn := bitsLow hw (const j)
      have ha := (frontierReaderFieldAdd_computableInPolyTime hs).comp (hx.prod (hy.prod hn))
      apply ((frontierReaderFieldMul_computableInPolyTime hs).comp (hx.prod (ha.prod ih))).of_enc_eq
      intro p
      simp only [frontierReaderNodeProduct,hj,ite_false,Function.comp_def]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderNodeProduct_runtime_computableInPolyTime {scale : List Bool → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary) :
    ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × ℕ) × List ℕ =>
        frontierReaderNodeProduct scale p.2 p.1.2 p.1.1)
      (encPair (encPair (encPair encBits encBits) encUnary) (encList encUnary)) encBits := by
  let data := encPair (encPair encBits encBits) encUnary
  let input := encPair data (encList encUnary)
  let step (p : (List Bool × List Bool) × ℕ) (acc : List Bool) (j : ℕ) :=
    if j = p.2 then acc else frontierReaderFieldMul scale (p.1.1,
      frontierReaderFieldAdd scale (p.1.1,p.1.2,Cslib.BitString.lowBits (readerFieldDegree (scale p.1.1)) j),
      acc)
  have hpar := fst data (encList encUnary)
  have hstate := fst (encPair data encBits) encUnary
  have hj := snd (encPair data encBits) encUnary
  have hx := hstate.fst'.fst'.fst'
  have hy := hstate.fst'.fst'.snd'
  have hn := bitsLow
    (readerFieldDegree_computableInPolyTime (hs.comp hx)) (unary_to_binary.comp hj)
  have ha := (frontierReaderFieldAdd_computableInPolyTime hs).comp (hx.prod (hy.prod hn))
  have hm := (frontierReaderFieldMul_computableInPolyTime hs).comp (hx.prod (ha.prod hstate.snd'))
  have hstep : ComputableInPolyTime
      (fun p : (((List Bool × List Bool) × ℕ) × List Bool) × ℕ => step p.1.1 p.1.2 p.2)
      (encPair (encPair data encBits) encUnary) encBits :=
    (ComputableInPolyTime.ite (decide_eq' hj hstate.fst'.snd') hstate.snd' hm).of_enc_eq
      (fun p => by simp only [step, decide_eq_true_eq, Function.comp_def])
  have hg := readerFieldDegree_computableInPolyTime (hs.comp hpar.fst'.fst')
  have hfold := foldlWith_of_bounded_growth (step := step)
    hpar (listReverseWithInput (snd data (encList encUnary)))
    (const (encIn := input) [true]) hstep hg.polyBounded (fun x acc j _ => by
      simp only [encBits_apply, step, Function.comp_def]
      split
      · exact Nat.le_add_right _ _
      · exact (List.length_take_le _ _).trans (Nat.le_add_left _ _))
  apply hfold.of_enc_eq
  rintro ⟨⟨p,h⟩, slots⟩
  change encBits (frontierReaderNodeProduct scale slots h p) =
    encBits (slots.reverse.foldl (step (p,h)) [true])
  congr 1
  induction slots with
  | nil => rfl
  | cons j slots ih =>
    rw [List.reverse_cons, List.foldl_append, ← ih]
    rfl

theorem readerLagrange_basis_value {F : Type} [Field F] [CharP F 2]
    (n : ℕ) (scalars : Fin n → F) (h : Fin n) (t : F) :
    Polynomial.eval t (Lagrange.basis Finset.univ scalars h) =
      (∏ j : Fin n, if j=h then 1 else t+scalars j) *
        (∏ j : Fin n, if j=h then 1 else scalars h+scalars j)⁻¹ := by
  have hprod (f : Fin n → F) : (∏ j ∈ (Finset.univ : Finset (Fin n)).erase h, f j) =
      ∏ j : Fin n, if j=h then 1 else f j := by
    rw [← Finset.prod_ite_mem_eq (Finset.univ.erase h)]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j=h <;> simp [hj]
  simp only [Lagrange.basis,Polynomial.eval_prod,Lagrange.basisDivisor,Polynomial.eval_mul,
    Polynomial.eval_C,CharTwo.sub_eq_add]
  rw [Finset.prod_mul_distrib,← Finset.prod_inv_distrib,hprod,hprod]
  simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,apply_ite,inv_one]
  exact mul_comm _ _

/-- Evaluate the Lagrange basis at a reader-field parameter. -/
def frontierReaderLagrange (scale : List Bool → ℕ) (n h : ℕ)
    (p : List Bool × List Bool) : List Bool :=
  let nodes := List.range n
  let numerator := frontierReaderNodeProduct scale nodes h p
  let denominator := frontierReaderNodeProduct scale nodes h
    (p.1, Cslib.BitString.lowBits (readerFieldDegree (scale p.1)) h)
  frontierReaderFieldMul scale (p.1,numerator,frontierReaderFieldInv scale (p.1,denominator))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderLagrange_computableInPolyTime {scale : List Bool → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary) (n : ℕ) (h : Fin n) :
    ComputableInPolyTime (frontierReaderLagrange scale n h) (encPair encBits encBits) encBits := by
  have hx := fst encBits encBits
  have hp := frontierReaderNodeProduct_computableInPolyTime hs (List.range n) h.val
  have hn := bitsLow
    (readerFieldDegree_computableInPolyTime (hs.comp hx)) (const h.val)
  have hd := hp.comp (hx.prod hn)
  have hi := (frontierReaderFieldInv_computableInPolyTime hs).comp (hx.prod hd)
  apply ((frontierReaderFieldMul_computableInPolyTime hs).comp (hx.prod (hp.prod hi))).of_enc_eq
  intro p
  rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderLagrange_runtime_computableInPolyTime {scale : List Bool → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary) :
    ComputableInPolyTime
      (fun p : (List Bool × List Bool) × (ℕ × ℕ) =>
        frontierReaderLagrange scale p.2.1 p.2.2 p.1)
      (encPair (encPair encBits encBits) (encPair encUnary encUnary)) encBits := by
  let args := encPair encUnary encUnary
  have hp := fst (encPair encBits encBits) args
  have hx := hp.fst'
  have hargs := snd (encPair encBits encBits) args
  have hh := hargs.snd'
  have hslots := unary_range' hargs.fst'
  have hn := bitsLow
    (readerFieldDegree_computableInPolyTime (hs.comp hx)) (unary_to_binary.comp hh)
  have hproduct := frontierReaderNodeProduct_runtime_computableInPolyTime hs
  have hnum := hproduct.comp ((hp.prod hh).prod hslots)
  have hden := hproduct.comp (((hx.prod hn).prod hh).prod hslots)
  have hinv := (frontierReaderFieldInv_computableInPolyTime hs).comp (hx.prod hden)
  exact ((frontierReaderFieldMul_computableInPolyTime hs).comp (hx.prod (hnum.prod hinv))).of_enc_eq
    (fun _ => rfl)

theorem frontierReaderNodeProduct_value (scale : List Bool → ℕ) (slots : List ℕ) (h : ℕ)
    (source word : List Bool) (hw : word.length ≤ readerFieldDegree (scale source)) :
    readerFieldDecode (scale source) (frontierReaderNodeProduct scale slots h (source,word)) =
      (slots.map (fun j => if j=h then 1 else readerFieldDecode (scale source) word+
        readerFieldDecode (scale source) (Cslib.BitString.lowBits (readerFieldDegree (scale source)) j))).prod := by
  induction slots with
  | nil =>
    change AdjoinRoot.mk _ (decode [true]) = 1
    simp [decode,bit]
    rfl
  | cons j slots ih =>
    by_cases hj : j=h
    · simpa only [frontierReaderNodeProduct,hj,ite_true,List.map_cons,List.prod_cons,one_mul] using ih
    · simp only [frontierReaderNodeProduct,hj,ite_false,List.map_cons,List.prod_cons]
      rw [frontierReaderFieldMul_reflect,readerFieldDecode_encode,ih,
        frontierReaderFieldAdd_reflect scale source _ _ hw (Cslib.BitString.length_lowBits _ _).le,
        readerFieldDecode_encode]

theorem frontierReaderLagrange_reflect (scale : List Bool → ℕ) (n : ℕ) (h : Fin n)
    (source word : List Bool) (hw : word.length ≤ readerFieldDegree (scale source)) :
    frontierReaderLagrange scale n h (source,word) =
      readerFieldEncode (scale source) (Polynomial.eval (readerFieldDecode (scale source) word)
        (Lagrange.basis Finset.univ (fun j : Fin n =>
          readerFieldDecode (scale source) (Cslib.BitString.lowBits (readerFieldDegree (scale source)) j.val)) h)) := by
  simp only [frontierReaderLagrange]
  rw [frontierReaderFieldMul_reflect,frontierReaderFieldInv_reflect,readerFieldDecode_encode,
    frontierReaderNodeProduct_value scale _ _ source word hw,
    frontierReaderNodeProduct_value scale _ _ source _ (Cslib.BitString.length_lowBits _ _).le]
  congr 1
  rw [← List.map_coe_finRange_eq_range]
  simp only [← List.ofFn_eq_map, List.map_ofFn, List.prod_ofFn, Function.comp_def, ← Fin.ext_iff]
  exact (readerLagrange_basis_value n
    (fun j => readerFieldDecode (scale source) (Cslib.BitString.lowBits (readerFieldDegree (scale source)) j.val))
    h (readerFieldDecode (scale source) word)).symm

/-- Sum the selected interpolation terms in a serialized column. -/
def frontierReaderCurve (scale : List Bool → ℕ) {n : ℕ} :
    List (Fin n) → List Bool × (List Bool × List Bool) → List Bool
  | [], p => List.replicate (readerFieldDegree (scale p.1)) false
  | h::slots, p =>
    let value := frontierReaderBlock (readerFieldDegree (scale p.1)) p.2.2 h.val
    let basis := frontierReaderLagrange scale n h (p.1,p.2.1)
    let term := frontierReaderFieldMul scale (p.1,value,basis)
    frontierReaderFieldAdd scale (p.1,term,frontierReaderCurve scale slots p)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderCurve_computableInPolyTime {scale : List Bool → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary) {n : ℕ} (slots : List (Fin n)) :
    ComputableInPolyTime (frontierReaderCurve scale slots)
      (encPair encBits (encPair encBits encBits)) encBits := by
  let args := encPair encBits encBits
  have hx := fst encBits args
  have ht := snd encBits args
  have hw := readerFieldDegree_computableInPolyTime (hs.comp hx)
  induction slots with
  | nil => exact (bitsReplicate false).comp hw
  | cons h slots ih =>
    have hv := frontierReaderBlock_computableInPolyTime hw (const h.val)
      ((snd encBits encBits).comp ht)
    have hb := (frontierReaderLagrange_computableInPolyTime hs n h).comp
      (hx.prod ((fst encBits encBits).comp ht))
    have hm := (frontierReaderFieldMul_computableInPolyTime hs).comp (hx.prod (hv.prod hb))
    apply ((frontierReaderFieldAdd_computableInPolyTime hs).comp (hx.prod (hm.prod ih))).of_enc_eq
    intro p
    rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderCurve_runtime_computableInPolyTime {scale : List Bool → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary) :
    ComputableInPolyTime
      (fun p : (List Bool × (List Bool × List Bool)) × ℕ =>
        frontierReaderCurve scale (List.finRange p.2) p.1)
      (encPair (encPair encBits (encPair encBits encBits)) encUnary) encBits := by
  let data := encPair encBits (encPair encBits encBits)
  let input := encPair data encUnary
  let step (p : (List Bool × (List Bool × List Bool)) × ℕ) (acc : List Bool) (j : ℕ) :=
    let value := frontierReaderBlock (readerFieldDegree (scale p.1.1)) p.1.2.2 j
    let basis := frontierReaderLagrange scale p.2 j (p.1.1,p.1.2.1)
    frontierReaderFieldAdd scale (p.1.1,frontierReaderFieldMul scale (p.1.1,value,basis),acc)
  have hp := fst (encPair input encBits) encUnary
  have hi := snd (encPair input encBits) encUnary
  have hx := hp.fst'.fst'.fst'
  have hargs := hp.fst'.fst'.snd'
  have hv := frontierReaderBlock_computableInPolyTime
    (readerFieldDegree_computableInPolyTime (hs.comp hx)) hi hargs.snd'
  have hb := (frontierReaderLagrange_runtime_computableInPolyTime hs).comp
    ((hx.prod hargs.fst').prod (hp.fst'.snd'.prod hi))
  have hm := (frontierReaderFieldMul_computableInPolyTime hs).comp (hx.prod (hv.prod hb))
  have hstep : ComputableInPolyTime
      (fun p : (((List Bool × (List Bool × List Bool)) × ℕ) × List Bool) × ℕ =>
        step p.1.1 p.1.2 p.2) (encPair (encPair input encBits) encUnary) encBits :=
    ((frontierReaderFieldAdd_computableInPolyTime hs).comp (hx.prod (hm.prod hp.snd'))).of_enc_eq
      (fun _ => rfl)
  have hn := snd data encUnary
  have hw := readerFieldDegree_computableInPolyTime (hs.comp (fst data encUnary).fst')
  have hfold := foldlWith_of_bounded_growth (step := step) (id' (encIn := input))
    (listReverseWithInput (unary_range' hn)) ((bitsReplicate false).comp hw)
    hstep hw.polyBounded (fun x acc j _ => by
      exact (List.length_take_le _ _).trans (Nat.le_add_left _ _))
  apply hfold.of_enc_eq
  rintro ⟨p,n⟩
  change encBits (frontierReaderCurve scale (List.finRange n) p) =
    encBits ((List.range n).reverse.foldl (step (p,n)) _)
  rw [← List.map_coe_finRange_eq_range, ← List.map_reverse, List.foldl_map]
  congr 1
  generalize List.finRange n = slots
  induction slots with
  | nil => rfl
  | cons j slots ih =>
    rw [List.reverse_cons, List.foldl_append, ← ih]
    rfl

theorem frontierReaderCurve_reflect (scale : List Bool → ℕ) {n : ℕ} (slots : List (Fin n))
    (source parameter column : List Bool) (hp : parameter.length ≤ readerFieldDegree (scale source)) :
    frontierReaderCurve scale slots (source,parameter,column) =
      readerFieldEncode (scale source) ((slots.map fun h =>
        readerFieldDecode (scale source) (frontierReaderBlock (readerFieldDegree (scale source)) column h.val) *
        Polynomial.eval (readerFieldDecode (scale source) parameter)
          (Lagrange.basis Finset.univ
            (fun j : Fin n => readerFieldDecode (scale source)
              (Cslib.BitString.lowBits (readerFieldDegree (scale source)) j.val)) h)).sum) := by
  induction slots with
  | nil =>
    simp only [frontierReaderCurve, List.map_nil, List.sum_nil]
    rw [← readerFieldEncode_decode (scale source) _ (List.length_replicate ..)]
    congr 1
    unfold readerFieldDecode
    rw [decode_zero_run, map_zero]
    rfl
  | cons h slots ih =>
    simp only [frontierReaderCurve, List.map_cons, List.sum_cons]
    rw [ih, frontierReaderFieldMul_reflect, frontierReaderLagrange_reflect scale n h source parameter hp]
    rw [frontierReaderFieldAdd_reflect]
    · simp only [readerFieldDecode_encode]
    all_goals simp only [readerFieldEncode, List.length_ofFn, le_refl]

/-- Evaluate one manifold coordinate from the label, column, and two direction words. -/
def frontierReaderManifoldCoordinate (scale : List Bool → ℕ) (n : ℕ)
    (p : List Bool × (List Bool × (List Bool × (List Bool × List Bool)))) : List Bool :=
  let source := p.1
  let label := frontierReaderBlock (readerFieldDegree (scale source)) p.2.1
  let curve := frontierReaderCurve scale (List.finRange n) (source,label 0,p.2.2.1)
  let term0 := frontierReaderFieldMul scale (source,label 1,curve)
  let term1 := frontierReaderFieldMul scale (source,label 2,p.2.2.2.1)
  let term2 := frontierReaderFieldMul scale (source,label 3,p.2.2.2.2)
  frontierReaderFieldAdd scale (source,frontierReaderFieldAdd scale (source,term0,term1),term2)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderManifoldCoordinate_runtime_computableInPolyTime {scale arity : List Bool → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hn : ComputableInPolyTime arity encBits encUnary) :
    ComputableInPolyTime (fun p : List Bool × (List Bool × (List Bool × (List Bool × List Bool))) =>
      frontierReaderManifoldCoordinate scale (arity p.1) p)
      (encPair encBits (encPair encBits (encPair encBits (encPair encBits encBits)))) encBits := by
  let dirs := encPair encBits encBits
  let body := encPair encBits dirs
  let args := encPair encBits body
  have hx := fst encBits args
  have ht := snd encBits args
  have hl := (fst encBits body).comp ht
  have hb := (snd encBits body).comp ht
  have hc := (fst encBits dirs).comp hb
  have hy := (snd encBits dirs).comp hb
  have hw := readerFieldDegree_computableInPolyTime (hs.comp hx)
  have hlabel (j : ℕ) := frontierReaderBlock_computableInPolyTime hw (const j) hl
  have hcurve := (frontierReaderCurve_runtime_computableInPolyTime hs).comp
    ((hx.prod ((hlabel 0).prod hc)).prod (hn.comp hx))
  have hmul := frontierReaderFieldMul_computableInPolyTime hs
  have hadd := frontierReaderFieldAdd_computableInPolyTime hs
  have h0 := hmul.comp (hx.prod ((hlabel 1).prod hcurve))
  have h1 := hmul.comp (hx.prod ((hlabel 2).prod ((fst encBits encBits).comp hy)))
  have h2 := hmul.comp (hx.prod ((hlabel 3).prod ((snd encBits encBits).comp hy)))
  have h01 := hadd.comp (hx.prod (h0.prod h1))
  apply (hadd.comp (hx.prod (h01.prod h2))).of_enc_eq
  intro p
  rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderManifoldCoordinate_computableInPolyTime {scale : List Bool → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary) (n : ℕ) :
    ComputableInPolyTime (frontierReaderManifoldCoordinate scale n)
      (encPair encBits (encPair encBits (encPair encBits (encPair encBits encBits)))) encBits :=
  (frontierReaderManifoldCoordinate_runtime_computableInPolyTime hs (const n)).of_enc_eq
    (fun _ => rfl)

/-- The field words in one manifold column, read from Frontier queries and the free point. -/
def frontierReaderSourceColumn (scale count : List Bool → ℕ) (R : ℕ → ℕ)
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (k : ℕ)
    (p : List Bool × (ℕ × (ℕ × List Bool))) : List Bool :=
  let width := readerFieldDegree (scale p.1)
  (List.range (k+1)).flatMap fun j =>
    if j < k then frontierSourceTupleCoordinate scale count R W ((p.1,p.2.1,j),p.2.2.1)
    else ((p.2.2.2.drop (p.2.2.1 * width)) ++ List.replicate width false).take width

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderSourceColumn_runtime_computableInPolyTime
    {scale count arity : List Bool → ℕ} {R : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits)
    (hk : ComputableInPolyTime arity encBits encUnary) :
    ComputableInPolyTime (fun p : List Bool × (ℕ × (ℕ × List Bool)) =>
      frontierReaderSourceColumn scale count R W (arity p.1) p)
      (encPair encBits (encPair encUnary (encPair encUnary encBits))) encBits := by
  let encTail := encPair encUnary encBits
  let encIn := encPair encBits (encPair encUnary encTail)
  have hp := fst encIn encUnary
  have hj := snd encIn encUnary
  have hsource := (fst encBits (encPair encUnary encTail)).comp hp
  have hargs := (snd encBits (encPair encUnary encTail)).comp hp
  have htape := (fst encUnary encTail).comp hargs
  have htail := (snd encUnary encTail).comp hargs
  have hcoord := (fst encUnary encBits).comp htail
  have hfree := (snd encUnary encBits).comp htail
  have hwidth := unary_mul' (const 64) (binary_clog_two.comp
    (unary_to_binary.comp (unary_max' (hs.comp hsource) (const 2))))
  have hquery := (frontierSourceTupleCoordinate_computableInPolyTime hs hc hR hW).comp
    ((hsource.prod (htape.prod hj)).prod hcoord)
  have hlast := bitsTakeWithInput (bitsAppend (bitsDropWithInput hfree (unary_mul' hcoord hwidth))
    ((bitsReplicate false).comp hwidth)) hwidth
  have htest := unary_lt' hj (hk.comp hsource)
  let entry := fun (p : List Bool × (ℕ × (ℕ × List Bool))) (j : ℕ) =>
    if j < arity p.1 then frontierSourceTupleCoordinate scale count R W ((p.1,p.2.1,j),p.2.2.1)
    else ((p.2.2.2.drop (p.2.2.1 * readerFieldDegree (scale p.1))) ++
      List.replicate (readerFieldDegree (scale p.1)) false).take (readerFieldDegree (scale p.1))
  have he : ComputableInPolyTime (fun p => entry p.1 p.2) (encPair encIn encUnary) encBits := by
    apply (ite' htest hquery hlast).of_enc_eq
    intro p
    by_cases h : p.2 < arity p.1.1 <;> simp [entry, Function.comp_def, readerFieldDegree, h]
  have hcolumn := flatMapToBitsWithInput (f := entry)
    (unary_range' (unary_add' (hk.comp (fst encBits (encPair encUnary encTail))) (const 1))) he
  apply hcolumn.of_enc_eq
  intro p
  rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderSourceColumn_computableInPolyTime
    {scale count : List Bool → ℕ} {R : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits) (k : ℕ) :
    ComputableInPolyTime (frontierReaderSourceColumn scale count R W k)
      (encPair encBits (encPair encUnary (encPair encUnary encBits))) encBits :=
  (frontierReaderSourceColumn_runtime_computableInPolyTime hs hc hR hW (const k)).of_enc_eq
    (fun _ => rfl)

/-- Serialize the manifold point from a Frontier verifier's query tuple and an edge label. -/
def frontierReaderManifold (scale count : List Bool → ℕ) (R : ℕ → ℕ)
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (k : ℕ)
    (p : List Bool × (ℕ × (List Bool × (List Bool × (List Bool × List Bool))))) : List Bool :=
  let source := p.1
  let width := readerFieldDegree (scale source)
  (List.range (readerGridDimension (scale source) (count source))).flatMap fun j =>
    frontierReaderManifoldCoordinate scale (k+1)
      (source,p.2.2.1,frontierReaderSourceColumn scale count R W k (source,p.2.1,j,p.2.2.2.1),
        frontierReaderBlock width p.2.2.2.2.1 j,frontierReaderBlock width p.2.2.2.2.2 j)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderManifold_runtime_computableInPolyTime
    {scale count arity : List Bool → ℕ} {R : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits)
    (hk : ComputableInPolyTime arity encBits encUnary) :
    ComputableInPolyTime (fun p : List Bool × (ℕ × (List Bool × (List Bool × (List Bool × List Bool)))) =>
      frontierReaderManifold scale count R W (arity p.1) p)
      (encPair encBits (encPair encUnary (encPair encBits (encPair encBits (encPair encBits encBits)))))
      encBits := by
  let dirs := encPair encBits encBits
  let points := encPair encBits dirs
  let edge := encPair encBits points
  let args := encPair encUnary edge
  let input := encPair encBits args
  have hp := fst input encUnary
  have hj := snd input encUnary
  have hx := (fst encBits args).comp hp
  have hargs := (snd encBits args).comp hp
  have hi := (fst encUnary edge).comp hargs
  have he := (snd encUnary edge).comp hargs
  have hl := (fst encBits points).comp he
  have hpts := (snd encBits points).comp he
  have hf := (fst encBits dirs).comp hpts
  have hy := (snd encBits dirs).comp hpts
  have hw := readerFieldDegree_computableInPolyTime (hs.comp hx)
  have hy1 := frontierReaderBlock_computableInPolyTime hw hj ((fst encBits encBits).comp hy)
  have hy2 := frontierReaderBlock_computableInPolyTime hw hj ((snd encBits encBits).comp hy)
  have hcol := (frontierReaderSourceColumn_runtime_computableInPolyTime hs hc hR hW hk).comp
    (hx.prod (hi.prod (hj.prod hf)))
  have hdim := (readerGridDimension_computableInPolyTime hs hc).comp (fst encBits args)
  let entry := fun (p : List Bool × (ℕ × (List Bool × (List Bool × (List Bool × List Bool)))))
      (j : ℕ) => frontierReaderManifoldCoordinate scale (arity p.1+1)
        (p.1,p.2.2.1,frontierReaderSourceColumn scale count R W (arity p.1) (p.1,p.2.1,j,p.2.2.2.1),
          frontierReaderBlock (readerFieldDegree (scale p.1)) p.2.2.2.2.1 j,
          frontierReaderBlock (readerFieldDegree (scale p.1)) p.2.2.2.2.2 j)
  have hentry : ComputableInPolyTime (fun p => entry p.1 p.2) (encPair input encUnary) encBits := by
    apply ((frontierReaderManifoldCoordinate_runtime_computableInPolyTime hs (unary_add' hk (const 1))).comp
      (hx.prod (hl.prod (hcol.prod (hy1.prod hy2))))).of_enc_eq
    intro p
    rfl
  apply (flatMapToBitsWithInput (f := entry) (unary_range' hdim) hentry).of_enc_eq
  intro p
  rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderManifold_computableInPolyTime
    {scale count : List Bool → ℕ} {R : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits) (k : ℕ) :
    ComputableInPolyTime (frontierReaderManifold scale count R W k)
      (encPair encBits (encPair encUnary (encPair encBits (encPair encBits (encPair encBits encBits)))))
      encBits :=
  (frontierReaderManifold_runtime_computableInPolyTime hs hc hR hW (const k)).of_enc_eq
    (fun _ => rfl)

/-- The Frontier column agrees with the query-grid entries and free point. -/
theorem frontierReaderSourceColumn_reflect (scale count : List Bool → ℕ) (R : ℕ → ℕ)
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (k : ℕ) (source : List Bool)
    (hb : 2 ≤ scale source) (hL : 1 ≤ count source)
    (hcap : count source ≤ (scale source)^(readerGridDimension (scale source) (count source)))
    (i : Fin (2^(R source.length))) (position : Fin k → Fin (count source))
    (hpositions : W.queries (source, Cslib.BitString.lowBits (R source.length) i.val) =
      List.ofFn (fun h => (position h).val))
    (x : Fin (readerGridDimension (scale source) (count source)) → ReaderField (scale source))
    (s : Fin (readerGridDimension (scale source) (count source))) :
    frontierReaderSourceColumn scale count R W k
      (source,i.val,s.val,(List.ofFn (fun j => readerFieldEncode (scale source) (x j))).flatten) =
      (List.ofFn (fun h : Fin (k+1) => readerFieldEncode (scale source)
        (if hh : h.val < k then
          readerGridPoint (scale source) _ (count source) hcap (position ⟨h.val,hh⟩) s
        else x s))).flatten := by
  simp only [frontierReaderSourceColumn, List.flatMap]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range,List.length_ofFn]
  · intro h hh hh'
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    by_cases hk : h < k
    · simp only [hk,dite_true,ite_true,frontierSourceTupleCoordinate]
      have hj : h < (W.queries (source, Cslib.BitString.lowBits (R source.length) i.val)).length := by
        simpa only [hpositions,List.length_ofFn] using hk
      have hpos : (W.queries (source, Cslib.BitString.lowBits (R source.length) i.val))[h] =
          (position ⟨h,hk⟩).val := by simp only [hpositions,List.getElem_ofFn]
      rw [frontierSourceTupleAddress_eq _ _ _ _ _ _ hj (hpos ▸ (position ⟨h,hk⟩).isLt), hpos]
      exact frontierReaderGridCoordinate_reflect scale count source hb hL hcap (position ⟨h,hk⟩) s
    · simp only [hk,dite_false,ite_false]
      let width := readerFieldDegree (scale source)
      let tailWord := (List.ofFn (fun j => readerFieldEncode (scale source) (x j))).flatten.drop
        (s.val * width)
      have hblock : tailWord.take width = readerFieldEncode (scale source) (x s) := by
        exact readerFieldBlock_encode (scale source) _ x s
      have hwidth : width ≤ tailWord.length := by
        have hl := congrArg List.length hblock
        simp only [List.length_take, readerFieldEncode, List.length_ofFn] at hl
        change min width tailWord.length = width at hl
        omega
      change (tailWord ++ List.replicate width false).take width = _
      rw [List.take_append_of_le_length hwidth, hblock]

theorem frontierReaderManifoldCoordinate_reflect (scale : List Bool → ℕ) (n : ℕ)
    (source : List Bool) [DecidableEq (ReaderField (scale source))]
    (values : Fin n → ReaderField (scale source))
    (label : Section10Label (ReaderField (scale source))) (y1 y2 : ReaderField (scale source)) :
    frontierReaderManifoldCoordinate scale n
      (source, (List.ofFn (fun j => readerFieldEncode (scale source) (section10LabelPoint label j))).flatten,
        (List.ofFn (fun h => readerFieldEncode (scale source) (values h))).flatten,
        readerFieldEncode (scale source) y1, readerFieldEncode (scale source) y2) =
      readerFieldEncode (scale source) (label.2.1.1 * Polynomial.eval label.1
        (Lagrange.interpolate Finset.univ
          (fun j : Fin n => readerFieldDecode (scale source) (Cslib.BitString.lowBits (readerFieldDegree (scale source)) j.val))
          values) + label.2.2.1*y1 + label.2.2.2*y2) := by
  have hblock {m : ℕ} (f : Fin m → ReaderField (scale source)) (j : Fin m) :
      frontierReaderBlock (readerFieldDegree (scale source))
        (List.ofFn (fun s => readerFieldEncode (scale source) (f s))).flatten j.val =
      readerFieldEncode (scale source) (f j) :=
    readerFieldBlock_encode (scale source) m f j
  have hwidth (a : ReaderField (scale source)) :
      (readerFieldEncode (scale source) a).length ≤ readerFieldDegree (scale source) := by
    simp only [readerFieldEncode, List.length_ofFn, le_refl]
  simp only [frontierReaderManifoldCoordinate]
  have hlabel (j : Fin 4) := hblock (section10LabelPoint label) j
  have h0 := hlabel 0
  have h1 := hlabel 1
  have h2 := hlabel 2
  have h3 := hlabel 3
  change frontierReaderBlock _ _ 0 = _ at h0
  change frontierReaderBlock _ _ 1 = _ at h1
  change frontierReaderBlock _ _ 2 = _ at h2
  change frontierReaderBlock _ _ 3 = _ at h3
  rw [h0, h1, h2, h3]
  rw [frontierReaderCurve_reflect _ _ _ _ _ (hwidth _)]
  simp_rw [hblock values, readerFieldDecode_encode]
  simp only [List.finRange, List.map_ofFn, Function.comp_def, List.sum_ofFn]
  simp only [frontierReaderFieldMul_reflect, readerFieldDecode_encode]
  have hadd (a b : ReaderField (scale source)) :
      frontierReaderFieldAdd scale (source, readerFieldEncode (scale source) a,
        readerFieldEncode (scale source) b) = readerFieldEncode (scale source) (a + b) := by
    rw [frontierReaderFieldAdd_reflect _ _ _ _ (hwidth _) (hwidth _)]
    simp only [readerFieldDecode_encode]
  rw [hadd, hadd]
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C]
  rfl

/-- The Frontier manifold reader evaluates the Section 10 manifold on encoded edge data. -/
theorem frontierReaderManifold_reflect (scale count : List Bool → ℕ) (R : ℕ → ℕ)
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (k : ℕ) (source : List Bool)
    (hb : 2 ≤ scale source) (hL : 1 ≤ count source)
    (hcap : count source ≤ (scale source)^(readerGridDimension (scale source) (count source)))
    (i : Fin (2^(R source.length))) (position : Fin k → Fin (count source))
    (hpositions : W.queries (source, Cslib.BitString.lowBits (R source.length) i.val) =
      List.ofFn (fun h => (position h).val))
    [DecidableEq (ReaderField (scale source))]
    (x y1 y2 : Fin (readerGridDimension (scale source) (count source)) → ReaderField (scale source))
    (label : Section10Label (ReaderField (scale source))) :
    frontierReaderManifold scale count R W k (source,i.val,
      (List.ofFn (fun j => readerFieldEncode (scale source) (section10LabelPoint label j))).flatten,
      (List.ofFn (fun j => readerFieldEncode (scale source) (x j))).flatten,
      (List.ofFn (fun j => readerFieldEncode (scale source) (y1 j))).flatten,
      (List.ofFn (fun j => readerFieldEncode (scale source) (y2 j))).flatten) =
      (List.ofFn (fun s => readerFieldEncode (scale source)
        (section10Manifold
          (fun j : Fin (k+1) => readerFieldDecode (scale source)
            (Cslib.BitString.lowBits (readerFieldDegree (scale source)) j.val))
          (fun _ h => readerGridPoint (scale source) _ (count source) hcap (position h))
          (i,x,y1,y2) label s))).flatten := by
  have hblock {n : ℕ} (f : Fin n → ReaderField (scale source)) (j : Fin n) :
      frontierReaderBlock (readerFieldDegree (scale source))
        (List.ofFn (fun s => readerFieldEncode (scale source) (f s))).flatten j.val =
      readerFieldEncode (scale source) (f j) :=
    readerFieldBlock_encode (scale source) n f j
  simp only [frontierReaderManifold,List.flatMap]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range,List.length_ofFn]
  · intro s hs hs'
    let coordinate : Fin (readerGridDimension (scale source) (count source)) := ⟨s,by simpa using hs'⟩
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    rw [frontierReaderSourceColumn_reflect scale count R W k source hb hL hcap i position
      hpositions x coordinate, hblock y1 coordinate, hblock y2 coordinate,
      frontierReaderManifoldCoordinate_reflect]
    congr 1
    simp only [section10Manifold,section10Curve,PCP.MRAlmostLinear.ppcptoInterpolatingCurve,
      PCP.MRAlmostLinear.ppcptoInterpolatingCoordinatePolynomial,MvPolynomial.eval_toMvPolynomial]
    congr 3
    congr 2
    funext h
    split <;> rfl

end PCP.MRTwoQuery
