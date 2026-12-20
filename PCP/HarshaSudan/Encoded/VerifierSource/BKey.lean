import PCP.HarshaSudan.Encoded.VerifierSource.Folding

/-!
# Address keys for the B table

In the composed verifier of Harsha–Sudan (TR00-061, §4) each of the seven B queries is a function
on the satisfying set of the inner circuit `C`, and it is looked up in the B table under a key: the
outer random tape paired with the truth table of the canonical representative of the query wirePair
`{f, −f}` (`canonQuery`), extended by `false` outside the satisfying set (`extendQuery`). The
truth table is listed in the `Encodable` order of answer tuples. The programs here compute this
key: the B bit of each tuple is XORed with the folding bit (the B bit at the first satisfying
tuple) and then masked by the predicate row, so the table is `false` outside the satisfying set.

## Main results

* `composedBCanonicalRow_key_eq_iff`: two keys agree exactly when the outer tapes and the
  extended canonical queries agree.
* `composedSourceBKeyProgram_reflect`: the source-driven key program computes the key.
* `sourceHSBKeyProgram_mem_FP`: the key at the Harsha–Sudan parameters is in `FP`.
-/

namespace PCP.HarshaSudan
section
open UniqueGames.DKKMS

attribute [local irreducible] composedBRowProgram composedBFullTapeBitProgram
  composedFirstSatBit

/-- Entry `i` of the canonical B row, on input
`wirePair (wirePair flags (wirePair rawBits foldingFlag)) (unary i)`: `rawBits[i] xor foldingFlag[0]` when
`flags[i]` is set, and `false` otherwise. -/
def composedBCanonicalEntry (z : List Bool) : List Bool :=
  let control := wirePairPrefix z
  let idx := (wirePairSuffix z).length
  let data := wirePairSuffix control
  let flag := (wirePairPrefix control).getD idx false
  let raw := (wirePairPrefix data).getD idx false
  let flip := (wirePairSuffix data).getD 0 false
  [if flag then Bool.xor raw flip else false]

/-- The canonical B row: `composedBCanonicalEntry` at every index below the length of the
predicate row. -/
def composedBCanonicalRow (z : List Bool) : List Bool :=
  (List.range (wirePairPrefix z).length).flatMap fun i =>
    composedBCanonicalEntry (wirePair z (List.replicate i true))

theorem composedBCanonicalEntry_eq (flags bits flip : List Bool) (i : ℕ) :
    composedBCanonicalEntry (wirePair (wirePair flags (wirePair bits flip))
      (List.replicate i true)) =
      [if flags.getD i false then Bool.xor (bits.getD i false) (flip.getD 0 false) else false] := by
  simp only [composedBCanonicalEntry, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate]

theorem composedBCanonicalRow_wireMap {α : Type} (xs : List α)
    (P B : α → Bool) (flip : Bool) :
    composedBCanonicalRow (wirePair (xs.map P) (wirePair (xs.map B) [flip])) =
      xs.map (fun x => if P x then Bool.xor (B x) flip else false) := by
  simp only [composedBCanonicalRow, wirePairPrefix_wirePair, List.length_map,
    composedBCanonicalEntry_eq, List.getD_cons_zero]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.length_cons, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map,
      List.singleton_append]
    congr 1

theorem composedBCanonicalRow_extendQuery {p r a : ℕ} (hp : 1 ≤ p)
    (C : (Fin p → Answer a) → Bool)
    (R : RandTape (r + innerBits p a)) (k : Fin 7) :
    let flags := (Encodable.sortedUniv (Fin p → Answer a)).map
      (fun x => decide (C x = true))
    let bits := composedBRowProgram p (wirePair (List.ofFn R)
      (wirePair (List.replicate r false)
        (wirePair (List.replicate a false) (List.replicate k.val false))))
    composedBCanonicalRow (wirePair flags
      (wirePair bits (composedFirstSatBit (wirePair flags bits)))) =
      (Encodable.sortedUniv (Fin p → Answer a)).map
        (extendQuery C (canonQuery (bQueries C
          (toInnerRand C (innerTapeEquiv p a
            ((splitTape r (innerBits p a) R).2))) k))) := by
  dsimp only
  rw [composedBRowProgram_canonFlip hp C R k, composedBRowProgram_reflect,
    composedBCanonicalRow_wireMap]
  apply List.map_congr_left
  intro x _
  by_cases hx : C x = true
  · have hdrop : (List.ofFn R).drop r =
        List.ofFn ((splitTape r (innerBits p a) R).2) := by
      apply List.ext_getElem
      · simp
      · intro i hi hi'
        simp only [List.getElem_drop, List.getElem_ofFn]
        rfl
    have hb := composedBQueryBitProgram_reflect hp
      ((splitTape r (innerBits p a) R).2) C ⟨x,hx⟩ k
    simp only [hx, decide_true, ite_true, extendQuery,
      composedBFullTapeBitProgram_wirePair,
      List.length_replicate, hdrop, hb, List.headD_cons]
    let g := bQueries C (toInnerRand C (innerTapeEquiv p a
      ((splitTape r (innerBits p a) R).2))) k
    change Bool.xor (g ⟨x,hx⟩) (canonFlip g) = canonQuery g ⟨x,hx⟩
    cases hf : canonFlip g <;> simp [canonQuery, hf, PCP.BoolCube.neg]
  · simp [hx, extendQuery]

theorem composedBKey_table_eq_iff {p r a : ℕ}
    (R R' : RandTape r) (f g : (Fin p → Answer a) → Bool) :
    wirePair (List.ofFn R) ((Encodable.sortedUniv (Fin p → Answer a)).map f) =
      wirePair (List.ofFn R') ((Encodable.sortedUniv (Fin p → Answer a)).map g) ↔
      (R, f) = (R', g) := by
  constructor
  · intro h
    have hr := congrArg wirePairPrefix h
    have ht := congrArg wirePairSuffix h
    simp only [wirePairPrefix_wirePair] at hr
    simp only [wirePairSuffix_wirePair] at ht
    have hrr := List.ofFn_inj.mp hr
    have hfg : f = g := by
      funext x
      exact List.map_inj_left.mp ht x (Encodable.mem_sortedUniv x)
    exact Prod.ext hrr hfg
  · intro h
    have hr := congrArg Prod.fst h
    have hf := congrArg Prod.snd h
    change R = R' at hr
    change f = g at hf
    rw [hr, hf]

/-- Two B keys are equal exactly when their outer tapes and their extended canonical queries are
equal. -/
theorem composedBCanonicalRow_key_eq_iff {p r a : ℕ} (hp : 1 ≤ p)
    (C C' : (Fin p → Answer a) → Bool)
    (R R' : RandTape (r + innerBits p a)) (k k' : Fin 7) :
    let flags := fun D : (Fin p → Answer a) → Bool =>
      (Encodable.sortedUniv (Fin p → Answer a)).map (fun x => decide (D x = true))
    let bits := fun (T : RandTape (r + innerBits p a)) (j : Fin 7) =>
      composedBRowProgram p (wirePair (List.ofFn T)
        (wirePair (List.replicate r false)
          (wirePair (List.replicate a false) (List.replicate j.val false))))
    let key := fun (D : (Fin p → Answer a) → Bool)
        (T : RandTape (r + innerBits p a)) (j : Fin 7) =>
      wirePair (List.ofFn ((splitTape r (innerBits p a) T).1))
        (composedBCanonicalRow (wirePair (flags D)
          (wirePair (bits T j) (composedFirstSatBit (wirePair (flags D) (bits T j))))))
    key C R k = key C' R' k' ↔
      ((splitTape r (innerBits p a) R).1,
        extendQuery C (canonQuery (bQueries C (toInnerRand C
          (innerTapeEquiv p a ((splitTape r (innerBits p a) R).2))) k))) =
      ((splitTape r (innerBits p a) R').1,
        extendQuery C' (canonQuery (bQueries C' (toInnerRand C'
          (innerTapeEquiv p a ((splitTape r (innerBits p a) R').2))) k'))) := by
  dsimp only
  have h := composedBCanonicalRow_extendQuery hp C R k
  have h' := composedBCanonicalRow_extendQuery hp C' R' k'
  rw [h, h']
  exact composedBKey_table_eq_iff _ _ _ _

attribute [local irreducible] composedPredicateRowProgram composedSourceBRowProgram
  composedSourceBFoldProgram

/-- The key of the `k`-th B query on input `wirePair source tape`: the outer part of the random tape
(its first `(ruler source).length` bits) paired with the canonical B row, computed from the
predicate row, the B-bit row and the folding bit of the source-driven verifier. -/
def composedSourceBKeyProgram (p : ℕ) (width : List Bool → ℕ)
    (ruler decision : List Bool → List Bool) (k : Fin 7) (bits : List Bool) : List Bool :=
  let source := UniqueGames.DKKMS.wirePairPrefix bits
  let outer := (UniqueGames.DKKMS.wirePairSuffix bits).take (ruler source).length
  let flags := composedPredicateRowProgram p width ruler decision bits
  let row := composedSourceBRowProgram p width ruler k bits
  UniqueGames.DKKMS.wirePair outer (BinaryPolynomial.frontierCanonicalBRow flags row)

theorem frontierCanonicalBRow_eq_program (flags bits : List Bool) :
    BinaryPolynomial.frontierCanonicalBRow flags bits =
      composedBCanonicalRow (wirePair flags
        (wirePair bits [frontierComposedFirstSatBit flags bits])) := by
  simp only [BinaryPolynomial.frontierCanonicalBRow, composedBCanonicalRow, wirePairPrefix_wirePair,
    composedBCanonicalEntry_eq, List.getD_cons_zero]
  rw [List.map_eq_flatMap]
  apply List.flatMap_congr
  intro i _
  cases flags.getD i false <;> rfl

open UniqueGames.DKKMS in
theorem composedSourceBKeyProgram_eq_wire (p : ℕ) (width : List Bool → ℕ)
    (ruler decision : List Bool → List Bool) (k : Fin 7) (bits : List Bool) :
    let flags := composedPredicateRowProgram p width ruler decision bits
    let row := composedSourceBRowProgram p width ruler k bits
    let flip := composedSourceBFoldProgram p width ruler decision k bits
    composedSourceBKeyProgram p width ruler decision k bits =
      wirePair ((wirePairSuffix bits).take (ruler (wirePairPrefix bits)).length)
        (composedBCanonicalRow (wirePair flags (wirePair row flip))) := by
  simp only [composedSourceBKeyProgram, composedSourceBFoldProgram,
    frontierCanonicalBRow_eq_program]


open UniqueGames.DKKMS in
theorem composedSourceBKeyProgram_eq_legacy (p : ℕ) (width : List Bool → ℕ)
    (ruler decision : List Bool → List Bool) (k : Fin 7) (bits : List Bool) :
    let flags := composedPredicateRowProgram p width ruler decision bits
    let row := composedSourceBRowProgram p width ruler k bits
    let flip := composedSourceBFoldProgram p width ruler decision k bits
    composedSourceBKeyProgram p width ruler decision k bits =
      wirePair ((wirePairSuffix bits).take (ruler (wirePairPrefix bits)).length)
        (composedBCanonicalRow (wirePair flags (wirePair row flip))) := by
  exact
    composedSourceBKeyProgram_eq_wire p width ruler decision k bits

attribute [local irreducible] composedSourceBKeyProgram

/-- Correctness of `composedSourceBKeyProgram`: on a source and a random tape it outputs the outer
tape paired with the truth table of the extended canonical `k`-th B query. -/
theorem composedSourceBKeyProgram_reflect (p : ℕ) (hp : 1≤p)
    (width : List Bool → ℕ) (ruler decision : List Bool → List Bool) (source : List Bool) :
    let a := width source
    let r := (ruler source).length
    ∀ (R : RandTape (r+innerBits p a)) (k : Fin 7),
      let C := fun x : Fin p → Answer a => decide (decision (wirePair source
        (wirePair (List.ofFn ((splitTape r (innerBits p a) R).1))
          (List.ofFn fun i : Fin p => List.ofFn (x i)).flatten))=[true])
      composedSourceBKeyProgram p width ruler decision k (wirePair source (List.ofFn R)) =
        wirePair (List.ofFn ((splitTape r (innerBits p a) R).1))
          ((Encodable.sortedUniv (Fin p → Answer a)).map
            (extendQuery C (canonQuery (bQueries C
              (toInnerRand C (innerTapeEquiv p a
                ((splitTape r (innerBits p a) R).2))) k)))) := by
  dsimp only
  intro R k
  let C := fun x : Fin p → Answer (width source) => decide (decision (wirePair source
    (wirePair (List.ofFn ((splitTape (ruler source).length (innerBits p (width source)) R).1))
      (List.ofFn fun i : Fin p => List.ofFn (x i)).flatten))=[true])
  have hrow : composedPredicateRowProgram p width ruler decision (wirePair source (List.ofFn R)) =
      (Encodable.sortedUniv (Fin p → Answer (width source))).map (fun x => decide (C x=true)) := by
    have hrow := composedPredicateRowProgram_reflect p width ruler decision source R
    rw [hrow]
    simp only [C,decide_eq_true_eq]
  have htape : (List.ofFn R).take (ruler source).length =
      List.ofFn ((splitTape (ruler source).length (innerBits p (width source)) R).1) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp only [List.getElem_take,List.getElem_ofFn]
      rfl
  rw [composedSourceBKeyProgram_eq_wire]
  simp only [composedSourceBFoldProgram, composedSourceBRowProgram,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, frontierComposedBRow_eq_program, hrow, htape]
  rw [composedFirstSatBit_wirePair]
  rw [composedBCanonicalRow_extendQuery hp C R k]

namespace BinaryPolynomial


/-- A B-query key consisting of the outer tape and the canonical B row on accepted tuples. -/
def frontierHSBKey (C scale u : ℕ) (k : Fin 7) (source tape : List Bool) : List Bool × List Bool :=
  let r := frontierHSOuterRandomWidth C scale u source
  let flags := frontierHSPredicateRow C scale u source tape
  let bits := frontierComposedBRow 3 k tape r (frontierHSPaddedAnswerWidth C scale u source)
  (tape.take r, frontierCanonicalBRow flags bits)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSBKey_computableInPolyTime (C scale u : ℕ) (k : Fin 7) :
    ComputableInPolyTime (fun x : List Bool × List Bool => frontierHSBKey C scale u k x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits) (Turing.MultiTapeTM.encPair encBits encBits) := by
  have hs := fst encBits encBits
  have ht := snd encBits encBits
  have hr := (frontierHSOuterRandomWidth_computableInPolyTime C scale u).comp hs
  have ha := (frontierHSPaddedAnswerWidth_computableInPolyTime C scale u).comp hs
  have hf := frontierHSPredicateRow_computableInPolyTime C scale u
  have hb := (frontierComposedBRow_computableInPolyTime 3 k).comp (ht.prod (hr.prod ha))
  simpa only [frontierHSBKey, Function.comp_def] using
    (bitsTakeWithInput ht hr).prod (frontierCanonicalBRow_computableInPolyTime.comp (hf.prod hb))

theorem frontierHSBKey_eq_canonicalRow (C scale u : ℕ) (k : Fin 7)
    (source tape : List Bool) :
    let r := frontierHSOuterRandomWidth C scale u source
    let a := frontierHSPaddedAnswerWidth C scale u source
    let flags := frontierHSPredicateRow C scale u source tape
    let bits := composedBRowProgram 3 (wirePair tape (wirePair (List.replicate r false)
      (wirePair (List.replicate a false) (List.replicate k.val false))))
    frontierHSBKey C scale u k source tape =
      (tape.take r, composedBCanonicalRow (wirePair flags
        (wirePair bits (composedFirstSatBit (wirePair flags bits))))) := by
  dsimp only
  rw [frontierHSBKey]
  dsimp only
  rw [frontierCanonicalBRow_eq_program, frontierComposedBRow_eq_program]
  rw [composedFirstSatBit_wirePair]


attribute [local irreducible] frontierHSBKey frontierHSPredicateRow frontierHSFullAccept
  frontierHSOuterRandomWidth frontierHSPaddedAnswerWidth

theorem frontierCanonicalBKey_of_tape {r a : ℕ} (R : RandTape (r + innerBits 3 a))
    (accept : (Fin 3 → Answer a) → Bool) (k : Fin 7) :
    let flags := (Encodable.sortedUniv (Fin 3 → Answer a)).map accept
    let bits := composedBRowProgram 3 (wirePair (List.ofFn R) (wirePair (List.replicate r false)
      (wirePair (List.replicate a false) (List.replicate k.val false))))
    ((List.ofFn R).take r, composedBCanonicalRow (wirePair flags
      (wirePair bits (composedFirstSatBit (wirePair flags bits))))) =
      (List.ofFn ((splitTape r (innerBits 3 a) R).1),
        (Encodable.sortedUniv (Fin 3 → Answer a)).map
          (extendQuery accept (canonQuery (bQueries accept
            (toInnerRand accept (innerTapeEquiv 3 a ((splitTape r (innerBits 3 a) R).2))) k)))) := by
  dsimp only
  congr 1
  · apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp only [List.getElem_take, List.getElem_ofFn]
      rfl
  · simpa only [Bool.decide_eq_true] using
      composedBCanonicalRow_extendQuery (p := 3) (by decide) accept R k

theorem frontierHSBKey_reflect (C scale u : ℕ) (k : Fin 7) (source : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length) :
    let a := (sourceHSAnswerWidthProgram C scale u true source).length
    let r := (sourceHSOuterRandomRuler C scale u source).length
    ∀ R : RandTape (r + innerBits 3 a),
      let outer := List.ofFn ((splitTape r (innerBits 3 a) R).1)
      let accept := fun x : Fin 3 → Answer a =>
        frontierHSFullAccept C scale u source outer
          (List.ofFn fun i : Fin 3 => List.ofFn (x i)).flatten
      frontierHSBKey C scale u k source (List.ofFn R) =
        (outer, (Encodable.sortedUniv (Fin 3 → Answer a)).map
          (extendQuery accept (canonQuery (bQueries accept
            (toInnerRand accept (innerTapeEquiv 3 a ((splitTape r (innerBits 3 a) R).2))) k)))) := by
  dsimp only
  intro R
  rw [frontierHSBKey_eq_canonicalRow]
  simp only [frontierHSOuterRandomWidth_eq_legacy,
    frontierHSPaddedAnswerWidth_eq_legacy C scale u source he hu hc,
    frontierHSPredicateRow_reflect C scale u source he hu hc]
  exact frontierCanonicalBKey_of_tape R _ k

attribute [local irreducible] sourceHSPredicateRowProgram sourceHSBRowProgram
  sourceHSBFoldBitProgram sourceHSOuterRandomRuler composedBCanonicalRow

/-- The key of the `k`-th B query at the Harsha–Sudan parameters: the outer random tape paired
with the canonical B row, computed from the predicate row, the B-bit row and the folding bit. -/
noncomputable def sourceHSBKeyProgram (C scale u : ℕ) (k : Fin 7)
    (z : List Bool) : List Bool :=
  composedSourceBKeyProgram 3
    (fun source => (sourceHSAnswerWidthProgram C scale u true source).length)
    (sourceHSOuterRandomRuler C scale u) (sourceHSFullAcceptProgram C scale u) k z

theorem sourceHSBKeyProgram_eq_legacy (C scale u : ℕ) (k : Fin 7) (z : List Bool) :
  let flags := sourceHSPredicateRowProgram C scale u z
  let bits := sourceHSBRowProgram C scale u k z
  let flip := sourceHSBFoldBitProgram C scale u k z
  sourceHSBKeyProgram C scale u k z =
    wirePair ((wirePairSuffix z).take (sourceHSOuterRandomRuler C scale u (wirePairPrefix z)).length)
      (composedBCanonicalRow (wirePair flags (wirePair bits flip))) := by
  simp only [sourceHSBKeyProgram, composedSourceBKeyProgram_eq_legacy,
    sourceHSPredicateRowProgram, sourceHSBRowProgram, sourceHSBFoldBitProgram]

theorem frontierHSBQuery_eq_wire_of_row (C scale u : ℕ) (k : Fin 7)
    (source tape : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length)
    (hrow : frontierHSPredicateRow C scale u source tape =
      sourceHSPredicateRowProgram C scale u (wirePair source tape)) :
    (let key := frontierHSBKey C scale u k source tape
     wirePair key.1 key.2) = sourceHSBKeyProgram C scale u k (wirePair source tape) ∧
    [frontierHSBFoldBit C scale u k source tape] =
      sourceHSBFoldBitProgram C scale u k (wirePair source tape) := by
  have ha := frontierHSPaddedAnswerWidth_eq_legacy C scale u source he hu hc
  have hr := frontierHSOuterRandomWidth_eq_legacy C scale u source
  have hrows : frontierComposedBRow 3 k tape (frontierHSOuterRandomWidth C scale u source)
      (frontierHSPaddedAnswerWidth C scale u source) =
      composedSourceBRowProgram 3
        (fun s => (sourceHSAnswerWidthProgram C scale u true s).length)
        (sourceHSOuterRandomRuler C scale u) k (wirePair source tape) := by
    simp only [composedSourceBRowProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, ha, hr]
  rw [sourceHSPredicateRowProgram] at hrow
  constructor
  · simp only [frontierHSBKey, sourceHSBKeyProgram, composedSourceBKeyProgram,
      wirePairPrefix_wirePair, wirePairSuffix_wirePair, hrows, hrow]
    rw [hr]
  · simp only [frontierHSBFoldBit, sourceHSBFoldBitProgram, composedSourceBFoldProgram,
      hrows, hrow]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem composedSourceBKeyProgram_computableInPolyTime (p : ℕ) {width : List Bool → ℕ}
    {ruler decision : List Bool → List Bool}
    (hw : ComputableInPolyTime width encBits encUnary)
    (hr : ComputableInPolyTime ruler encBits encBits)
    (hd : ComputableInPolyTime decision encBits encBits) (k : Fin 7) :
    ComputableInPolyTime (composedSourceBKeyProgram p width ruler decision k) encBits encBits := by
  have houter := length_bits.comp (hr.comp wirePairPrefix_computableInPolyTime)
  have htape := bitsTakeWithInput wirePairSuffix_computableInPolyTime houter
  have hflags := composedPredicateRowProgram_computableInPolyTime p hw hr hd
  have hrow := composedSourceBRowProgram_computableInPolyTime p hw hr k
  have hmasked := frontierCanonicalBRow_computableInPolyTime.comp (hflags.prod hrow)
  apply (wirePair_computableInPolyTime.comp (htape.prod hmasked)).of_enc_eq
  intro bits
  simp only [Function.comp_def, composedSourceBKeyProgram]

open UniqueGames.DKKMS in
theorem frontierComposedBQuery_eq_source (p : ℕ) (width : List Bool → ℕ)
    (ruler decision : List Bool → List Bool) (k : Fin 7) (bits : List Bool) :
    frontierComposedBQuery p width ruler decision k bits =
      wirePair (composedSourceBKeyProgram p width ruler decision k bits)
        (composedSourceBFoldProgram p width ruler decision k bits) := by
  simp only [frontierComposedBQuery, composedSourceBKeyProgram, composedSourceBRowProgram,
    ← composedPredicateRowProgram_eq_frontier, composedSourceBFoldProgram]


end BinaryPolynomial

end
end PCP.HarshaSudan
