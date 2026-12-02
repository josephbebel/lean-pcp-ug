import UniqueGames.KMS.Encoding.FrontierEdgeRank

namespace UniqueGames.KMS.ComputationalEncoding

open ExecutableColorEncoding ExecutableRowReduction
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- The Boolean dot product of two encoded basis-coordinate vectors. -/
def frontierBasisDotProduct (left right : List Bool) : Bool :=
  (List.range left.length).foldr
    (fun i acc => Bool.xor (left.getD i false && right.getD i false) acc) false

theorem frontierBasisDotProduct_computableInPolyTime :
    ComputableInPolyTime (fun x : List Bool × List Bool => frontierBasisDotProduct x.1 x.2)
      (encPair encBits encBits) encBool := by
  let input := encPair encBits encBits
  have hn := length_bits.comp (fst encBits encBits)
  have hp := fst input encUnary
  have hi := snd input encUnary
  have hrev := mapWithInput (range.comp hn)
    (f := fun x i => x.1.length - 1 - i)
    (unary_sub' (unary_sub' (hn.comp hp) (const 1)) hi)
  have hlist : ComputableInPolyTime (fun x : List Bool × List Bool => (List.range x.1.length).reverse)
      input (encList encUnary) := by
    apply hrev.of_enc_eq
    intro x
    simp only [Function.comp_def, List.range_eq_range', List.reverse_range', Nat.zero_add]
  let state := encPair input encBool
  have hx := fst state encUnary
  have hleft := hx.fst'.fst'
  have hright := hx.fst'.snd'
  have hidx := snd state encUnary
  have hboth := bool_and' (bitsGetDWithInput hleft hidx false) (bitsGetDWithInput hright hidx false)
  have hstep := bool_xor.comp (hboth.prod hx.snd')
  have hfold := foldlWith_of_bounded_growth (par := id) (step := fun x acc i =>
    Bool.xor (x.1.getD i false && x.2.getD i false) acc)
    (id' (encIn := input)) hlist (const false)
    (by simpa only [Function.comp_def] using hstep)
    (PolyBounded.const 0) (by intro x acc i _; exact Nat.le_refl 1)
  apply hfold.of_enc_eq
  intro x
  simp only [frontierBasisDotProduct, List.foldl_reverse, id_eq]

theorem frontierBasisDotProduct_eq_raw {n : ℕ} (left right : Fin n → Bool) :
    frontierBasisDotProduct (List.ofFn left) (List.ofFn right) = rawBasisDotProduct left right := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold frontierBasisDotProduct rawBasisDotProduct at *
    simp only [List.length_ofFn, List.range_succ_eq_map, List.foldr_cons, List.foldr_map,
      rawBasisDotProductAux]
    rw [← ih (fun i => left i.succ) (fun i => right i.succ)]
    simp [List.ofFn_succ, Function.comp_def, List.getD_eq_getElem?_getD]

/-- Eliminate the next pivot and record whether its row was used. -/
def frontierBasisTraceStep (state : List Bool × List Bool) (pivot : ℕ × List Bool) :
    List Bool × List Bool :=
  (frontierEliminateAt pivot.1 pivot.2 state.1, state.2 ++ [state.1.getD pivot.1 false])

/-- Recover the coordinates by eliminating each pivot, retaining the residual for the span test. -/
def frontierBasisTrace (basis : List (ℕ × List Bool)) (target : List Bool) :
    List Bool × List Bool :=
  basis.foldl frontierBasisTraceStep (target, [])

theorem frontierBasisTrace_computableInPolyTime :
    ComputableInPolyTime (fun x : List (ℕ × List Bool) × List Bool => frontierBasisTrace x.1 x.2)
      (encPair (encList (encPair encUnary encBits)) encBits) (encPair encBits encBits) := by
  let entry := encPair encUnary encBits
  let state := encPair encBits encBits
  have hs := fst state entry
  have hp := snd state entry
  have hrow := frontierEliminateAt_computableInPolyTime.comp (hp.fst'.prod (hp.snd'.prod hs.fst'))
  have hb := bitsGetDWithInput hs.fst' hp.fst' false
  have hsingle : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
    (id' (encIn := encBool)).of_enc_eq (fun _ => rfl)
  have hcoeff := bitsAppend hs.snd' (hsingle.comp hb)
  have hstep : ComputableInPolyTime (fun x : (List Bool × List Bool) × (ℕ × List Bool) =>
      frontierBasisTraceStep x.1 x.2) (encPair state entry) state := by
    simpa only [frontierBasisTraceStep, Function.comp_def] using hrow.prod hcoeff
  let input := encPair (encList entry) encBits
  exact foldl_of_bounded_growth (fst (encList entry) encBits)
    ((snd (encList entry) encBits).prod (const []))
    (step := frontierBasisTraceStep) hstep (growth := 1) (by
      intro s b
      simp [frontierBasisTraceStep, Nat.add_assoc])

theorem frontierBasisTrace_fst (basis : List (ℕ × List Bool)) (target : List Bool) :
    (frontierBasisTrace basis target).1 = frontierReduceAgainst basis target := by
  have h (basis : List (ℕ × List Bool)) (state : List Bool × List Bool) :
      (basis.foldl frontierBasisTraceStep state).1 = frontierReduceAgainst basis state.1 := by
    induction basis generalizing state with
    | nil => rfl
    | cons b basis ih =>
      simp only [List.foldl_cons, frontierReduceAgainst]
      exact ih (frontierBasisTraceStep state b)
  exact h basis (target, [])

theorem frontierBasisTrace_of_combination {n : ℕ} (basis : List (PivotRow n))
    (hbasis : ReducedBasis basis) (coeff : Fin basis.length → Bool) :
    frontierBasisTrace (basis.map (fun b => (b.1.val, List.ofFn b.2)))
        (List.ofFn (rawBasisCombination basis coeff)) =
      (List.replicate n false, List.ofFn coeff) := by
  have hfold (basis : List (PivotRow n)) (hbasis : ReducedBasis basis)
      (coeff : Fin basis.length → Bool) (prefixBits : List Bool) :
      (basis.map (fun b => (b.1.val, List.ofFn b.2))).foldl frontierBasisTraceStep
        (List.ofFn (rawBasisCombination basis coeff), prefixBits) =
        (List.replicate n false, prefixBits ++ List.ofFn coeff) := by
    induction basis generalizing prefixBits with
    | nil => simp [rawBasisCombination, List.ofFn_const]
    | cons b basis ih =>
      let tail := rawBasisCombination basis (fun i => coeff i.succ)
      let row := rawBasisCombination (b :: basis) coeff
      have hp : row b.1 = coeff 0 := rawBasisCombination_at_head_of_reduced hbasis coeff
      have hclear : eliminateAt b.1 b.2 row = tail := by
        funext i
        change (if row b.1 then xorVector row b.2 else row) i = tail i
        rw [hp]
        cases hcoeff : coeff 0 with
        | false => simp [hcoeff, row, tail, rawBasisCombination, rawBasisCombinationStep]
        | true =>
          simp only [hcoeff, ite_true, row, rawBasisCombination, rawBasisCombinationStep]
          change Bool.xor (Bool.xor (tail i) (b.2 i)) (b.2 i) = tail i
          cases tail i <;> cases b.2 i <;> rfl
      have hget : (List.ofFn row).getD b.1.val false = row b.1 := by
        have hi : b.1.val < (List.ofFn row).length := by simp
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        simp only [List.getElem_ofFn, Option.getD_some]
      simp only [List.map_cons, List.foldl_cons]
      change (_ : List (ℕ × List Bool)).foldl frontierBasisTraceStep
        (frontierBasisTraceStep (List.ofFn row, prefixBits) (b.1.val, List.ofFn b.2)) = _
      simp only [frontierBasisTraceStep, frontierEliminateAt_eq, hclear, hget, hp]
      rw [ih hbasis.2.2 (fun i => coeff i.succ) (prefixBits ++ [coeff 0])]
      simp only [List.ofFn_succ, List.append_assoc, List.singleton_append]
  simpa only [frontierBasisTrace, List.nil_append] using hfold basis hbasis coeff []

theorem rawBasisCombination_exists_of_reduceAgainst_zero {n : ℕ}
    (basis : List (PivotRow n)) (target : BoolVector n)
    (hzero : reduceAgainst basis target = fun _ => false) :
    ∃ coeff, rawBasisCombination basis coeff = target := by
  induction basis generalizing target with
  | nil =>
    exact ⟨Fin.elim0, hzero.symm⟩
  | cons b basis ih =>
    have hz : reduceAgainst basis (eliminateAt b.1 b.2 target) = fun _ => false := hzero
    obtain ⟨tail, ht⟩ := ih _ hz
    refine ⟨Fin.cons (α := fun _ => Bool) (target b.1) tail, ?_⟩
    have htail : (fun i : Fin basis.length => Fin.cons (α := fun _ => Bool) (target b.1) tail i.succ) = tail := by
      funext i
      exact Fin.cons_succ _ _ _
    simp only [rawBasisCombination, Fin.cons_zero, htail, rawBasisCombinationStep, ht]
    by_cases hp : target b.1 = true
    · simp only [eliminateAt, hp, ite_true]
      funext i
      change Bool.xor (Bool.xor (target i) (b.2 i)) (b.2 i) = target i
      cases target i <;> cases b.2 i <;> rfl
    · simp [eliminateAt, hp]

theorem frontierBasisTrace_zero_iff {n : ℕ} (basis : List (PivotRow n))
    (hbasis : ReducedBasis basis) (target : BoolVector n) :
    (frontierBasisTrace (basis.map (fun b => (b.1.val, List.ofFn b.2)))
      (List.ofFn target)).1 = List.replicate n false ↔ (rawBasisCoordinates? basis target).isSome := by
  constructor
  · intro hz
    rw [frontierBasisTrace_fst, frontierReduceAgainst_eq, ← List.ofFn_const] at hz
    obtain ⟨coeff, hc⟩ := rawBasisCombination_exists_of_reduceAgainst_zero basis target
      (List.ofFn_injective hz)
    exact rawBasisCoordinates?_some_of_combination basis target coeff hc
  · cases hc : rawBasisCoordinates? basis target with
    | none => simp
    | some coeff =>
      intro _
      have hcomb : rawBasisCombination basis coeff = target := by
        obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp hc
        have hm : coeff ∈ rawBasisCombinationCandidates basis target := by simp [hrest]
        exact (rawBasisCombinationCheck?_iff basis coeff target).mp (List.mem_filter.mp hm).2
      rw [← hcomb, frontierBasisTrace_of_combination basis hbasis coeff]

/-- Evaluate a basis functional, returning a validity flag and the resulting bit. -/
def frontierBasisFunctional (basis : List (ℕ × List Bool)) (coeff target : List Bool) : Bool × Bool :=
  let trace := frontierBasisTrace basis target
  let valid := decide (trace.1 = List.replicate target.length false)
  (valid, valid && frontierBasisDotProduct coeff trace.2)

theorem frontierBasisFunctional_computableInPolyTime :
    ComputableInPolyTime
      (fun x : (List (ℕ × List Bool) × List Bool) × List Bool =>
        frontierBasisFunctional x.1.1 x.1.2 x.2)
      (encPair (encPair (encList (encPair encUnary encBits)) encBits) encBits)
      (encPair encBool encBool) := by
  let input := encPair (encList (encPair encUnary encBits)) encBits
  have hx := fst input encBits
  have ht := snd input encBits
  have htrace := frontierBasisTrace_computableInPolyTime.comp (hx.fst'.prod ht)
  have hz := (bitsReplicate false).comp (length_bits.comp ht)
  have hv := decide_eq' htrace.fst' hz
  have hdot := frontierBasisDotProduct_computableInPolyTime.comp (hx.snd'.prod htrace.snd')
  exact hv.prod (bool_and' hv hdot)

theorem frontierBasisFunctional_eq_raw {n : ℕ} (basis : List (PivotRow n))
    (hbasis : ReducedBasis basis) (coeff : Fin basis.length → Bool) (target : BoolVector n) :
    let result := frontierBasisFunctional (basis.map (fun b => (b.1.val, List.ofFn b.2)))
      (List.ofFn coeff) (List.ofFn target)
    (if result.1 then some result.2 else none) = rawBasisFunctionalValue? basis coeff target := by
  have hvalid := frontierBasisTrace_zero_iff basis hbasis target
  cases hc : rawBasisCoordinates? basis target with
  | none =>
    have hn : (frontierBasisTrace (basis.map (fun b => (b.1.val, List.ofFn b.2)))
        (List.ofFn target)).1 ≠ List.replicate n false := by
      intro h
      simpa [hc] using hvalid.mp h
    simp [frontierBasisFunctional, rawBasisFunctionalValue?, hc, hn]
  | some coords =>
    obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp hc
    have hm : coords ∈ rawBasisCombinationCandidates basis target := by simp [hrest]
    have hcomb := (rawBasisCombinationCheck?_iff basis coords target).mp (List.mem_filter.mp hm).2
    simp only [rawBasisFunctionalValue?, hc, Option.map_some, frontierBasisFunctional, List.length_ofFn]
    rw [← hcomb, frontierBasisTrace_of_combination basis hbasis coords]
    simp [frontierBasisDotProduct_eq_raw]

/-- A colour must give the prescribed right-hand side on every selected equation. -/
def frontierSideColorValid (basis : List (ℕ × List Bool)) (p : SourcePayload)
    (header coeff : List Bool) : Bool :=
  (List.range p.2.1).all fun e =>
    if header.getD e false then
      let row := (List.range p.1).map (frontierSourceBit p e)
      let value := frontierBasisFunctional basis coeff row
      value.1 && decide (value.2 = frontierSourceBit p e p.1)
    else true

theorem frontierSideColorValid_computableInPolyTime :
    ComputableInPolyTime
      (fun x : (List (ℕ × List Bool) × SourcePayload) × (List Bool × List Bool) =>
        frontierSideColorValid x.1.1 x.1.2 x.2.1 x.2.2)
      (encPair (encPair (encList (encPair encUnary encBits)) (encPair encUnary (encPair encUnary encBits)))
        (encPair encBits encBits)) encBool := by
  let basis := encList (encPair encUnary encBits)
  let source := encPair encUnary (encPair encUnary encBits)
  let input := encPair (encPair basis source) (encPair encBits encBits)
  let row := encPair input encUnary
  have hx := fst input encUnary
  have he := snd input encUnary
  have hp := hx.fst'.snd'
  have hn := hp.fst'
  have hidx := fst row encUnary
  have hcell := frontierSourceBit_computableInPolyTime.comp
    (((hp.comp hidx).prod (he.comp hidx)).prod (snd row encUnary))
  have hrow := mapToBitsWithInput (range.comp hn) (f := fun x i => frontierSourceBit x.1.1.2 x.2 i)
    (by simpa only [Function.comp_def] using hcell)
  have hv := frontierBasisFunctional_computableInPolyTime.comp
    ((hx.fst'.fst'.prod hx.snd'.snd').prod hrow)
  have hrhs := frontierSourceBit_computableInPolyTime.comp ((hp.prod he).prod hn)
  have hok := bool_and' hv.fst' (decide_eq' hv.snd' hrhs)
  have hselected := bitsGetDWithInput hx.snd'.fst' he false
  exact allWithInput (range.comp (fst (encPair basis source) (encPair encBits encBits)).snd'.snd'.fst')
    (test := fun x e => if x.2.1.getD e false then
      let value := frontierBasisFunctional x.1.1 x.2.2 ((List.range x.1.2.1).map (frontierSourceBit x.1.2 e))
      value.1 && decide (value.2 = frontierSourceBit x.1.2 e x.1.2.1)
      else true)
    (by simpa only [Function.comp_def] using hselected.ite hok (const true))

open ExecutableSourceEncoding.Raw in
theorem frontierSideColorValid_eq_raw (n m : ℕ) (bits : List Bool) (header : Fin m → Bool)
    (basis : List (PivotRow n)) (hbasis : ReducedBasis basis) (coeff : Fin basis.length → Bool) :
    frontierSideColorValid (basis.map (fun b => (b.1.val, List.ofFn b.2))) (n, m, bits)
      (List.ofFn header) (List.ofFn coeff) =
      rawBasisSideRestrictionCheck? basis (sourceTableDecode (rawSourceBitsOfList n m bits))
        header coeff := by
  let T := sourceTableDecode (rawSourceBitsOfList n m bits)
  have hget (e : Fin m) : (List.ofFn header).getD e.val false = header e := by
    have he : e.val < (List.ofFn header).length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]
    simp only [List.getElem_ofFn, Option.getD_some]
  have hrow (e : Fin m) : (List.range n).map (frontierSourceBit (n, m, bits) e.val) =
      List.ofFn (T.vars e) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rfl
  unfold frontierSideColorValid rawBasisSideRestrictionCheck?
  change (List.range m).all _ = _
  rw [sourceRange_all, List.all_filter]
  apply congrArg ((finList m).all)
  funext e
  simp only [hget]
  cases h : header e
  · simp
  · simp only [Bool.not_true, Bool.false_or, hrow]
    have hv := frontierBasisFunctional_eq_raw basis hbasis coeff (T.vars e)
    rw [← hv]
    clear hv
    generalize frontierBasisFunctional (basis.map (fun b => (b.1.val, List.ofFn b.2)))
      (List.ofFn coeff) (List.ofFn (T.vars e)) = value
    obtain ⟨valid, b⟩ := value
    cases valid <;> apply Bool.eq_iff_iff.mpr <;> simp [h] <;> rfl

/-- Enumerate coefficient words in descending numeral order, with a fixed width cap. -/
def frontierCoefficientCodes (cap width : ℕ) : List (List Bool) :=
  ((List.range (min (2 ^ cap) (2 ^ width))).reverse).map fun code =>
    (List.range width).map (Nat.testBit code)

theorem frontierCoefficientCodes_computableInPolyTime (cap : ℕ) :
    ComputableInPolyTime (frontierCoefficientCodes cap) encUnary (encList encBits) := by
  have hcount := binary_min_unary' (const (2 ^ cap))
    (binary_two_pow.comp (id' (encIn := encUnary)))
  have hw := fst encUnary encUnary
  have hi := snd encUnary encUnary
  have hcode := unary_sub' (unary_sub' (hcount.comp hw) (const 1)) hi
  let input := encPair encUnary encUnary
  have hx := fst input encUnary
  have hj := snd input encUnary
  have hbit := unary_testBit' (hcode.comp hx) hj
  have hword := mapToBitsWithInput (range.comp hw)
    (f := fun x j => (min (2 ^ cap) (2 ^ x.1) - 1 - x.2).testBit j)
    (by simpa only [Function.comp_def, id_eq] using hbit)
  apply (mapWithInput (range.comp hcount)
    (f := fun width i => (List.range width).map ((min (2 ^ cap) (2 ^ width) - 1 - i).testBit))
    (by simpa only [Function.comp_def] using hword)).of_enc_eq
  intro width
  simp only [frontierCoefficientCodes, List.range_eq_range', List.reverse_range', Nat.zero_add,
    List.map_map, Function.comp_def, id_eq]

open ExecutableCandidateEnumeration ExecutableSourceEncoding.Raw in
theorem frontierCoefficientCodes_eq_raw {n cap : ℕ} (basis : List (PivotRow n))
    (hwidth : basis.length ≤ cap) :
    frontierCoefficientCodes cap basis.length = (rawBasisCoefficientCodes basis).map List.ofFn := by
  unfold frontierCoefficientCodes rawBasisCoefficientCodes
  rw [min_eq_right (Nat.pow_le_pow_right (by decide) hwidth), ← sourceFinList_map_val,
    List.map_map, List.map_map]
  apply List.map_congr_left
  intro code _
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [rawLocalBoolVectorDecode]

/-- Enumerate the coefficient words satisfying the right-hand sides of the selected equations. -/
def frontierSideColors (cap : ℕ) (basis : List (ℕ × List Bool)) (p : SourcePayload)
    (header : List Bool) : List (List Bool) :=
  (frontierCoefficientCodes cap basis.length).filter (frontierSideColorValid basis p header)

theorem frontierSideColors_computableInPolyTime (cap : ℕ) :
    ComputableInPolyTime
      (fun x : (List (ℕ × List Bool) × SourcePayload) × List Bool =>
        frontierSideColors cap x.1.1 x.1.2 x.2)
      (encPair (encPair (encList (encPair encUnary encBits)) (encPair encUnary (encPair encUnary encBits)))
        encBits) (encList encBits) := by
  let basis := encList (encPair encUnary encBits)
  let context := encPair basis (encPair encUnary (encPair encUnary encBits))
  let input := encPair context encBits
  have hn := (length_list (encPair encUnary encBits)).comp (fst context encBits).fst'
  have hx := fst input encBits
  have ht := frontierSideColorValid_computableInPolyTime.comp
    (hx.fst'.prod (hx.snd'.prod (snd input encBits)))
  exact filterWithInput ((frontierCoefficientCodes_computableInPolyTime cap).comp hn)
    (test := fun x bits => frontierSideColorValid x.1.1 x.1.2 x.2 bits)
    (by simpa only [Function.comp_def] using ht)

open ExecutableSourceEncoding.Raw in
theorem frontierSideColors_eq_raw (n m cap : ℕ) (bits : List Bool) (header : Fin m → Bool)
    (basis : List (PivotRow n)) (hbasis : ReducedBasis basis) (hcap : basis.length ≤ cap) :
    frontierSideColors cap (basis.map (fun b => (b.1.val, List.ofFn b.2))) (n, m, bits)
      (List.ofFn header) =
      ((rawBasisCoefficientCodes basis).filter
        (rawBasisSideRestrictionCheck? basis (sourceTableDecode (rawSourceBitsOfList n m bits)) header)).map
        List.ofFn := by
  simp only [frontierSideColors, List.length_map, frontierCoefficientCodes_eq_raw basis hcap,
    List.filter_map, Function.comp_def, frontierSideColorValid_eq_raw n m bits header basis hbasis]

/-- Write the value of a functional on each target basis row, using false outside its span. -/
def frontierFunctionalOnBasis (basis : List (ℕ × List Bool)) (coeff : List Bool)
    (target : List (ℕ × List Bool)) : List Bool :=
  target.map fun row => (frontierBasisFunctional basis coeff row.2).2

attribute [local irreducible] frontierBasisFunctional in
theorem frontierFunctionalOnBasis_computableInPolyTime :
    ComputableInPolyTime
      (fun x : (List (ℕ × List Bool) × List Bool) × List (ℕ × List Bool) =>
        frontierFunctionalOnBasis x.1.1 x.1.2 x.2)
      (encPair (encPair (encList (encPair encUnary encBits)) encBits)
        (encList (encPair encUnary encBits))) encBits := by
  let entry := encPair encUnary encBits
  let basis := encList entry
  let input := encPair (encPair basis encBits) basis
  have hx := fst input entry
  have hr := snd input entry
  have hval := (frontierBasisFunctional_computableInPolyTime.comp (hx.fst'.prod hr.snd')).snd'
  exact mapToBitsWithInput (snd (encPair basis encBits) basis)
    (f := fun x row => (frontierBasisFunctional x.1.1 x.1.2 row.2).2)
    (by simpa only [Function.comp_def] using hval)

theorem frontierFunctionalOnBasis_eq_raw {n : ℕ} (basis target : List (PivotRow n))
    (hbasis : ReducedBasis basis) (coeff : Fin basis.length → Bool) :
    frontierFunctionalOnBasis (basis.map (fun b => (b.1.val, List.ofFn b.2))) (List.ofFn coeff)
        (target.map (fun b => (b.1.val, List.ofFn b.2))) =
      target.map (fun b => (rawBasisFunctionalValue? basis coeff b.2).getD false) := by
  unfold frontierFunctionalOnBasis
  rw [List.map_map]
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_def]
  have hv := frontierBasisFunctional_eq_raw basis hbasis coeff b.2
  rw [← hv]
  generalize h : frontierBasisFunctional _ _ _ = value
  obtain ⟨valid, result⟩ := value
  cases valid
  · have hz : result = false := by
      have hf := congrArg Prod.fst h
      simp only [frontierBasisFunctional, Prod.fst] at hf
      simpa only [frontierBasisFunctional, Prod.snd, hf, Bool.false_and] using (congrArg Prod.snd h).symm
    simp [hz]
  · rfl

/-- Compare the two functionals on each source pivot row, requiring both to be defined. -/
def frontierFunctionalAgreement (joint source : List (ℕ × List Bool))
    (sourceCoeff jointCoeff : List Bool) : Bool :=
  source.all fun row =>
    let a := frontierBasisFunctional joint jointCoeff row.2
    let b := frontierBasisFunctional source sourceCoeff row.2
    a.1 && b.1 && decide (a.2 = b.2)

attribute [local irreducible] frontierBasisFunctional in
theorem frontierFunctionalAgreement_computableInPolyTime :
    ComputableInPolyTime
      (fun x : (List (ℕ × List Bool) × List (ℕ × List Bool)) × (List Bool × List Bool) =>
        frontierFunctionalAgreement x.1.1 x.1.2 x.2.1 x.2.2)
      (encPair (encPair (encList (encPair encUnary encBits)) (encList (encPair encUnary encBits)))
        (encPair encBits encBits)) encBool := by
  let entry := encPair encUnary encBits
  let basis := encList entry
  let input := encPair (encPair basis basis) (encPair encBits encBits)
  have hx := fst input entry
  have hr := (snd input entry).snd'
  have ha := frontierBasisFunctional_computableInPolyTime.comp
    ((hx.fst'.fst'.prod hx.snd'.snd').prod hr)
  have hb := frontierBasisFunctional_computableInPolyTime.comp
    ((hx.fst'.snd'.prod hx.snd'.fst').prod hr)
  exact allWithInput (fst (encPair basis basis) (encPair encBits encBits)).snd'
    (test := fun x row =>
      let a := frontierBasisFunctional x.1.1 x.2.2 row.2
      let b := frontierBasisFunctional x.1.2 x.2.1 row.2
      a.1 && b.1 && decide (a.2 = b.2))
    (by simpa only [Function.comp_def] using
      bool_and' (bool_and' ha.fst' hb.fst') (decide_eq' ha.snd' hb.snd'))

theorem frontierFunctionalAgreement_eq_raw {n : ℕ} (joint source : List (PivotRow n))
    (hj : ReducedBasis joint) (hs : ReducedBasis source)
    (sourceCoeff : Fin source.length → Bool) (jointCoeff : Fin joint.length → Bool) :
    frontierFunctionalAgreement (joint.map (fun b => (b.1.val, List.ofFn b.2)))
      (source.map (fun b => (b.1.val, List.ofFn b.2))) (List.ofFn sourceCoeff) (List.ofFn jointCoeff) =
      rawBasisFunctionalAgreement? joint source sourceCoeff jointCoeff := by
  unfold frontierFunctionalAgreement rawBasisFunctionalAgreement?
  rw [List.all_map]
  apply congrArg (fun f => source.all f)
  funext row
  simp only [Function.comp_def]
  rw [← frontierBasisFunctional_eq_raw joint hj jointCoeff row.2,
    ← frontierBasisFunctional_eq_raw source hs sourceCoeff row.2]
  generalize frontierBasisFunctional (joint.map (fun b => (b.1.val, List.ofFn b.2)))
    (List.ofFn jointCoeff) (List.ofFn row.2) = a
  generalize frontierBasisFunctional (source.map (fun b => (b.1.val, List.ofFn b.2)))
    (List.ofFn sourceCoeff) (List.ofFn row.2) = b
  obtain ⟨av, ax⟩ := a
  obtain ⟨bv, bx⟩ := b
  cases av <;> cases bv <;> cases ax <;> cases bx <;> rfl

/-- Find the first compatible joint colour and read it on the target basis. -/
def frontierTargetColor (cap : ℕ) (joint target : List (ℕ × List Bool))
    (p : SourcePayload) (header : List Bool) (source : List (ℕ × List Bool)) (coeff : List Bool) :
    Bool × List Bool :=
  let compatible := (frontierSideColors cap joint p header).filter
    (frontierFunctionalAgreement joint source coeff)
  (decide (0 < compatible.length), frontierFunctionalOnBasis joint (compatible.getD 0 []) target)

attribute [local irreducible] frontierSideColors frontierFunctionalAgreement frontierFunctionalOnBasis in
theorem frontierTargetColor_computableInPolyTime (cap : ℕ) :
    ComputableInPolyTime
      (fun x : (List (ℕ × List Bool) × List (ℕ × List Bool)) ×
          ((SourcePayload × List Bool) × (List (ℕ × List Bool) × List Bool)) =>
        frontierTargetColor cap x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)
      (encPair (encPair (encList (encPair encUnary encBits)) (encList (encPair encUnary encBits)))
        (encPair (encPair (encPair encUnary (encPair encUnary encBits)) encBits)
          (encPair (encList (encPair encUnary encBits)) encBits)))
      (encPair encBool encBits) := by
  let basis := encList (encPair encUnary encBits)
  let payload := encPair encUnary (encPair encUnary encBits)
  let params := encPair (encPair payload encBits) (encPair basis encBits)
  let input := encPair (encPair basis basis) params
  have hl := fst (encPair basis basis) params
  have hr := snd (encPair basis basis) params
  have hs := (frontierSideColors_computableInPolyTime cap).comp
    ((hl.fst'.prod hr.fst'.fst').prod hr.fst'.snd')
  have hx := fst input encBits
  have hb := frontierFunctionalAgreement_computableInPolyTime.comp
    (((hl.fst'.comp hx).prod (hr.snd'.fst'.comp hx)).prod
      ((hr.snd'.snd'.comp hx).prod (snd input encBits)))
  have hm := filterWithInput hs
    (test := fun x b => frontierFunctionalAgreement x.1.1 x.2.2.1 x.2.2.2 b)
    (by simpa only [Function.comp_def] using hb)
  have hw := listGetDWithInput hm (const 0) []
  have hout := frontierFunctionalOnBasis_computableInPolyTime.comp ((hl.fst'.prod hw).prod hl.snd')
  exact (unary_lt' (const 0) ((length_list encBits).comp hm)).prod hout

open ExecutableSourceEncoding.Raw in
theorem frontierTargetColor_eq_raw {n m cap : ℕ} (bits : List Bool) (header : Fin m → Bool)
    (joint target source : List (PivotRow n)) (hj : ReducedBasis joint) (hs : ReducedBasis source)
    (hcap : joint.length ≤ cap) (coeff : Fin source.length → Bool) :
    let encode := fun bs : List (PivotRow n) => bs.map (fun b => (b.1.val, List.ofFn b.2))
    let result := frontierTargetColor cap (encode joint) (encode target) (n, m, bits)
      (List.ofFn header) (encode source) (List.ofFn coeff)
    (if result.1 then some result.2 else none) =
      (rawBasisFunctionalTargetCode? joint target (sourceTableDecode (rawSourceBitsOfList n m bits))
        header source coeff).map List.ofFn := by
  let T := sourceTableDecode (rawSourceBitsOfList n m bits)
  let eligible := fun c => rawBasisFunctionalAgreement? joint source coeff c &&
    rawBasisSideRestrictionCheck? joint T header c
  let codes := (rawBasisCoefficientCodes joint).filter eligible
  have hf : ((frontierSideColors cap (joint.map (fun b => (b.1.val, List.ofFn b.2))) (n, m, bits)
      (List.ofFn header)).filter (frontierFunctionalAgreement (joint.map (fun b => (b.1.val, List.ofFn b.2)))
        (source.map (fun b => (b.1.val, List.ofFn b.2))) (List.ofFn coeff))) =
      codes.map List.ofFn := by
    rw [frontierSideColors_eq_raw n m cap bits header joint hj hcap, List.filter_map, List.filter_filter]
    simp only [Function.comp_def, frontierFunctionalAgreement_eq_raw joint source hj hs]
    rfl
  dsimp only [frontierTargetColor]
  rw [hf]
  have hfind : (rawBasisCoefficientCodes joint).find? eligible = codes.head? :=
    List.head?_filter.symm
  unfold rawBasisFunctionalTargetCode?
  change _ = (((rawBasisCoefficientCodes joint).find? eligible).map _).map List.ofFn
  rw [hfind]
  cases codes with
  | nil => rfl
  | cons c rest =>
    simp only [List.map_cons, List.length_cons, Nat.zero_lt_succ, decide_true, ite_true,
      List.getD_cons_zero, List.head?_cons, Option.map_some]
    rw [frontierFunctionalOnBasis_eq_raw joint target hj c]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      have hlt : i < target.length := by simpa using hi
      simp only [List.getElem_map, List.getElem_ofFn, List.get_eq_getElem]
      cases rawBasisFunctionalValue? joint c (target[i]'hlt).2 <;> rfl

/-- Find an encoded colour in its ordered label list and check the expected alphabet size. -/
def frontierColorIndex (ell : ℕ) (colors : List (List Bool)) (code : List Bool) : Bool × ℕ :=
  let i := colors.idxOf code
  (decide (colors.length = 2 ^ ell) && decide (i < colors.length), i)

theorem frontierColorIndex_computableInPolyTime (ell : ℕ) :
    ComputableInPolyTime (fun x : List (List Bool) × List Bool => frontierColorIndex ell x.1 x.2)
      (encPair (encList encBits) encBits) (encPair encBool encUnary) := by
  have hl := fst (encList encBits) encBits
  have hc := snd (encList encBits) encBits
  have hi : ComputableInPolyTime (fun x : List (List Bool) × List Bool => x.1.idxOf x.2)
      (encPair (encList encBits) encBits) encUnary := by
    apply (idxOfWithInput hl hc).of_enc_eq
    intro x
    apply congrArg encUnary
    unfold List.idxOf
    congr 1
    funext word
    apply Bool.eq_iff_iff.mpr
    simp
  have hn := (length_list encBits).comp hl
  apply ((bool_and' (unary_eq' hn (const (2 ^ ell))) (unary_lt' hi hn)).prod hi).of_enc_eq
  intro x
  simp only [frontierColorIndex, Function.comp_def]

theorem frontierColorIndex_eq_raw {q : ℕ} (ell : ℕ)
    (colors : List (Fin q → Bool)) (code : Fin q → Bool) (hcount : colors.length = 2 ^ ell) :
    let result := frontierColorIndex ell (colors.map List.ofFn) (List.ofFn code)
    (if result.1 then some result.2 else none) =
      (rawBasisCodeIndexFin? (ell := ell) colors code).map Fin.val := by
  have hidx : (colors.map List.ofFn).idxOf (List.ofFn code) = colors.idxOf code := by
    clear hcount
    induction colors with
    | nil => rfl
    | cons c cs ih =>
      by_cases h : c = code
      · subst c
        simp
      · simp [h, ih]
  dsimp only [frontierColorIndex]
  rw [rawBasisCodeIndexFin_eq_semantic colors hcount, hidx, List.length_map]
  by_cases h : code ∈ colors
  · have hlt : colors.idxOf code < 2 ^ ell := hcount ▸ List.idxOf_lt_length_of_mem h
    simp [hcount, h, hlt]
  · simp [hcount, h]

/-- Transfer one colour to another basis and find its index in the target alphabet. -/
def frontierTransferIndex (cap ell : ℕ) (joint target : List (ℕ × List Bool))
    (p : SourcePayload) (header : List Bool) (source : List (ℕ × List Bool))
    (coeff : List Bool) (colors : List (List Bool)) : Bool × ℕ :=
  let transferred := frontierTargetColor cap joint target p header source coeff
  let idx := frontierColorIndex ell colors transferred.2
  (transferred.1 && idx.1, idx.2)

attribute [local irreducible] frontierTargetColor frontierColorIndex in
theorem frontierTransferIndex_computableInPolyTime (cap ell : ℕ) :
    ComputableInPolyTime
      (fun x : ((List (ℕ × List Bool) × List (ℕ × List Bool)) ×
          ((SourcePayload × List Bool) × (List (ℕ × List Bool) × List Bool))) × List (List Bool) =>
        frontierTransferIndex cap ell x.1.1.1 x.1.1.2 x.1.2.1.1 x.1.2.1.2 x.1.2.2.1 x.1.2.2.2 x.2)
      (encPair (encPair (encPair (encList (encPair encUnary encBits)) (encList (encPair encUnary encBits)))
        (encPair (encPair (encPair encUnary (encPair encUnary encBits)) encBits)
          (encPair (encList (encPair encUnary encBits)) encBits))) (encList encBits))
      (encPair encBool encUnary) := by
  let basis := encList (encPair encUnary encBits)
  let payload := encPair encUnary (encPair encUnary encBits)
  let input := encPair (encPair basis basis) (encPair (encPair payload encBits) (encPair basis encBits))
  have hx := fst input (encList encBits)
  have hc := snd input (encList encBits)
  have ht := (frontierTargetColor_computableInPolyTime cap).comp hx
  have hi := (frontierColorIndex_computableInPolyTime ell).comp (hc.prod ht.snd')
  exact (bool_and' ht.fst' hi.fst').prod hi.snd'

open ExecutableSourceEncoding.Raw in
theorem frontierTransferIndex_eq_raw {n m cap : ℕ} (ell : ℕ) (bits : List Bool)
    (header : Fin m → Bool) (joint target source : List (PivotRow n))
    (hj : ReducedBasis joint) (hs : ReducedBasis source) (hcap : joint.length ≤ cap)
    (coeff : Fin source.length → Bool) (colors : List (Fin target.length → Bool))
    (hcount : colors.length = 2 ^ ell) :
    let encode := fun bs : List (PivotRow n) => bs.map (fun b => (b.1.val, List.ofFn b.2))
    let result := frontierTransferIndex cap ell (encode joint) (encode target) (n, m, bits)
      (List.ofFn header) (encode source) (List.ofFn coeff) (colors.map List.ofFn)
    (if result.1 then some result.2 else none) =
      ((rawBasisFunctionalTargetCode? joint target (sourceTableDecode (rawSourceBitsOfList n m bits))
        header source coeff).bind (rawBasisCodeIndexFin? (ell := ell) colors)).map Fin.val := by
  dsimp only [frontierTransferIndex]
  have htransfer := frontierTargetColor_eq_raw bits header joint target source hj hs hcap coeff
  dsimp only at htransfer
  generalize frontierTargetColor cap
    (joint.map (fun b => (b.1.val, List.ofFn b.2))) (target.map (fun b => (b.1.val, List.ofFn b.2)))
    (n, m, bits) (List.ofFn header) (source.map (fun b => (b.1.val, List.ofFn b.2)))
    (List.ofFn coeff) = result at htransfer ⊢
  obtain ⟨valid, word⟩ := result
  cases hc : rawBasisFunctionalTargetCode? joint target
    (sourceTableDecode (rawSourceBitsOfList n m bits)) header source coeff with
  | none => cases valid <;> simp_all
  | some code =>
    cases valid
    · simp [hc] at htransfer
    · have he : word = List.ofFn code := by simpa [hc] using htransfer
      subst word
      simpa using frontierColorIndex_eq_raw ell colors code hcount

/-- Evaluate a Boolean linear combination of encoded basis rows. -/
def frontierBasisCombination (n : ℕ) (basis : List (ℕ × List Bool))
    (coeff : List Bool) : List Bool :=
  (List.range n).map fun i =>
    frontierBasisDotProduct coeff (basis.map fun row => row.2.getD i false)

theorem frontierBasisCombination_computableInPolyTime :
    ComputableInPolyTime (fun x : ℕ × (List (ℕ × List Bool) × List Bool) =>
      frontierBasisCombination x.1 x.2.1 x.2.2)
      (encPair encUnary (encPair (encList (encPair encUnary encBits)) encBits)) encBits := by
  let pivot := encPair encUnary encBits
  let input := encPair encUnary (encPair (encList pivot) encBits)
  have hx := fst input encUnary
  have hi := snd input encUnary
  have hcol := mapToBitsWithInput hx.snd'.fst'
    (f := fun x row => row.2.getD x.2 false)
    (bitsGetDWithInput (snd (encPair input encUnary) pivot).snd'
      (hi.comp (fst (encPair input encUnary) pivot)) false)
  exact mapToBitsWithInput (range.comp (fst encUnary (encPair (encList pivot) encBits)))
    (f := fun x i => frontierBasisDotProduct x.2.2 (x.2.1.map fun row => row.2.getD i false))
    (by simpa only [Function.comp_def] using
      frontierBasisDotProduct_computableInPolyTime.comp (hx.snd'.snd'.prod hcol))

theorem frontierBasisCombination_eq_raw {n : ℕ} (basis : List (PivotRow n))
    (coeff : Fin basis.length → Bool) :
    frontierBasisCombination n (basis.map (fun b => (b.1.val, List.ofFn b.2))) (List.ofFn coeff) =
      List.ofFn (rawBasisCombination basis coeff) := by
  have hget (row : BoolVector n) (i : Fin n) : (List.ofFn row).getD i.val false = row i := by
    have hi : i.val < (List.ofFn row).length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp
  have hcol (bs : List (PivotRow n)) (i : Fin n) :
      bs.map (fun b => (List.ofFn b.2).getD i.val false) =
        List.ofFn (fun j : Fin bs.length => (bs.get j).2 i) := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, List.ofFn_succ]
      change (List.ofFn b.2).getD i.val false :: _ = b.2 i :: _
      rw [hget, ih]
      rfl
  have hdot (bs : List (PivotRow n)) (c : Fin bs.length → Bool) (i : Fin n) :
      rawBasisDotProduct c (fun j => (bs.get j).2 i) = rawBasisCombination bs c i := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      change Bool.xor (c 0 && b.2 i)
        (rawBasisDotProduct (fun j => c j.succ) (fun j => (bs.get j).2 i)) = _
      rw [ih]
      cases hc : c 0 <;> simp [rawBasisCombination, rawBasisCombinationStep, hc, xorVector,
        Bool.xor_comm]
  apply List.ext_getElem
  · simp [frontierBasisCombination]
  · intro i hi hj
    let j : Fin n := ⟨i, by simpa using hj⟩
    simp only [frontierBasisCombination, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.map_map, Function.comp_def]
    rw [hcol basis j, frontierBasisDotProduct_eq_raw, hdot]

/-- Reduce the ordered left-span vectors that also belong to the right span. -/
def frontierIntersectionBasis (cap n : ℕ) (left right : List (ℕ × List Bool)) :
    List (ℕ × List Bool) :=
  let rows := (frontierCoefficientCodes cap left.length).map (frontierBasisCombination n left)
  frontierPivotBasis (rows.filter fun row =>
    decide (frontierReduceAgainst right row = List.replicate row.length false))

attribute [local irreducible] frontierBasisCombination frontierCoefficientCodes frontierPivotBasis
  frontierReduceAgainst in
theorem frontierIntersectionBasis_computableInPolyTime (cap : ℕ) :
    ComputableInPolyTime (fun x : ℕ × (List (ℕ × List Bool) × List (ℕ × List Bool)) =>
      frontierIntersectionBasis cap x.1 x.2.1 x.2.2)
      (encPair encUnary (encPair (encList (encPair encUnary encBits)) (encList (encPair encUnary encBits))))
      (encList (encPair encUnary encBits)) := by
  let pivot := encPair encUnary encBits
  let basis := encList pivot
  let input := encPair encUnary (encPair basis basis)
  have hl := (snd encUnary (encPair basis basis)).fst'
  have hc := (frontierCoefficientCodes_computableInPolyTime cap).comp ((length_list pivot).comp hl)
  have hx := fst input encBits
  have hw := snd input encBits
  have hrows := mapWithInput hc (f := fun x coeff => frontierBasisCombination x.1 x.2.1 coeff)
    (by simpa only [Function.comp_def] using
      (frontierBasisCombination_computableInPolyTime.comp (hx.fst'.prod (hx.snd'.fst'.prod hw))))
  have htest := decide_eq'
    (frontierReduceAgainst_computableInPolyTime.comp (hx.snd'.snd'.prod hw))
    ((bitsReplicate false).comp (length_bits.comp hw))
  exact frontierPivotBasis_computableInPolyTime.comp (filterWithInput hrows
    (test := fun x row => decide (frontierReduceAgainst x.2.2 row = List.replicate row.length false))
    (by simpa only [Function.comp_def] using htest))

theorem frontierIntersectionBasis_eq_raw {cap n : ℕ} (left right : List (PivotRow n))
    (hl : left.length ≤ cap) (hr : ReducedBasis right) :
    let encode := fun bs : List (PivotRow n) => bs.map (fun b => (b.1.val, List.ofFn b.2))
    frontierIntersectionBasis cap n (encode left) (encode right) =
      encode (rawBasisIntersectionBasis left right) := by
  dsimp only [frontierIntersectionBasis]
  rw [List.length_map, frontierCoefficientCodes_eq_raw left hl, List.map_map]
  have hrows : ∀ cs : List (Fin left.length → Bool),
      ((cs.map (fun c => List.ofFn (rawBasisCombination left c))).filter fun row =>
        decide (frontierReduceAgainst (right.map (fun b => (b.1.val, List.ofFn b.2))) row =
          List.replicate row.length false)) =
        (cs.filterMap fun c =>
          if (rawBasisCoordinates? right (rawBasisCombination left c)).isSome then
            some (rawBasisCombination left c) else none).map List.ofFn := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      have h := frontierBasisTrace_zero_iff right hr (rawBasisCombination left c)
      rw [frontierBasisTrace_fst] at h
      simp only [List.length_ofFn, List.map_cons, List.filter_cons, List.filterMap_cons, h, ih]
      split <;> simp_all
  simp only [Function.comp_def, frontierBasisCombination_eq_raw]
  rw [hrows, frontierPivotBasis_eq]
  rfl

open ExecutableSourceEncoding.Raw in
theorem rawBasisIntersectionBasis_length_le {n cap : ℕ} (left right : List (PivotRow n))
    (hl : left.length ≤ cap) : (rawBasisIntersectionBasis left right).length ≤ 2 ^ cap := by
  unfold rawBasisIntersectionBasis
  refine (reduceRows_length_le _).trans ((List.length_filterMap_le _ _).trans ?_)
  have hlen := congrArg List.length (sourceFinList_map_val (2 ^ left.length))
  simp only [List.length_map, List.length_reverse, List.length_range] at hlen
  simpa only [rawBasisCoefficientCodes, List.length_map, hlen] using
    (Nat.pow_le_pow_right (by decide : 0 < 2) hl)

end UniqueGames.KMS.ComputationalEncoding
