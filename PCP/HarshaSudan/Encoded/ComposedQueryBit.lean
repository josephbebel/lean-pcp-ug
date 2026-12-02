import PCP.HarshaSudan.Encoded.FrontierBRows
import PCP.HarshaSudan.Encoded.ComposedTableRead
import UniqueGames.DKKMS.WirePair
import PCP.HarshaSudan.Encoded.ComposedFirstSat

/-!
# The seven B-query bits of the composed verifier in polynomial time

The composed verifier reads seven B queries (`bQueries`, §4 of Harsha–Sudan): the five random
tables `f, g₁, g₂, h₁, h₂` on the full answer space, and `g = f ⊕ g₁g₂ ⊕ π` and
`h = f ⊕ h₁h₂ ⊕ π`, where `π` is the XOR of the projected cells `fᵢ(xᵢ)` of the A tables. This
file computes the value of each of the seven queries at a given answer tuple in `FP`, directly
from the random tape, and proves that the computed bits are those of the composed verifier
(`composedBFullTapeBitProgram_reflect`). The last theorem identifies the folding correction of
the B queries, using the `Encodable.sortedUniv` order on answer tuples; the enumeration of
that order is in `PCP.HarshaSudan.Encoded.ComposedRows`.
-/

namespace PCP.HarshaSudan
section
open UniqueGames.DKKMS


/-- The `i`-th slot of a concatenated answer tuple is the `i`-th answer word. -/
theorem jointAnswerSlot_reflect {p a : ℕ} (x : Fin p → Answer a) (i : Fin p) :
    (((List.ofFn fun j : Fin p => List.ofFn (x j)).flatten).drop (i.val * a)).take a =
      List.ofFn (x i) := by
  rw [← jointAnswerWord_eq_ofFn x]
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    have hi := Nat.mul_le_mul_right a (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hi
    omega
  · intro j hj hj'
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    have hja : j < a := by simpa only [List.length_ofFn] using hj'
    have he : (⟨i.val*a+j, by
        have hi := Nat.mul_le_mul_right a (Nat.succ_le_of_lt i.isLt)
        rw [Nat.succ_mul] at hi
        omega⟩ : Fin (p*a)) = finProdFinEquiv (i, ⟨j, by simpa using hj'⟩) := by
      apply Fin.ext
      change i.val*a+j = j+a*i.val
      ring
    rw [he, Equiv.symm_apply_apply]

attribute [local irreducible] composedFsBitProgram composedBsBitProgram innerTapeEquiv

/-- The projected product `π = ⊕ᵢ fᵢ(xᵢ)` of an answer tuple `x`, as a one-bit word. The input is
`wirePair innerTape (wirePair answerWidth (wirePair answerTuple _))`, the layout of `composedBsBitProgram`. -/
def composedFsProductProgram (p : ℕ) (z : List Bool) : List Bool :=
  let query := wirePairSuffix z
  [frontierComposedFsProduct p (wirePairPrefix z) (wirePairPrefix query).length
    (wirePairPrefix (wirePairSuffix query))]


theorem frontierComposedFsProduct_eq_legacy (p : ℕ) (tape : List Bool) (a : ℕ)
    (word suffix : List Bool) :
    [frontierComposedFsProduct p tape a word] =
      composedFsProductProgram p (wirePair tape (wirePair (List.replicate a false) (wirePair word suffix))) := by
  simp only [composedFsProductProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate]


theorem composedFsProductProgram_reflect {p a : ℕ} (hp : 1 ≤ p)
    (R : RandTape (innerBits p a)) (C : (Fin p → Answer a) → Bool)
    (x : Inner.SatSet C) (k : ℕ) :
    composedFsProductProgram p (wirePair (List.ofFn R)
      (wirePair (List.replicate a false)
        (wirePair (List.ofFn fun i : Fin p => List.ofFn (x.val i)).flatten
          (List.replicate k false)))) =
      [Inner.projProduct C (toInnerRand C (innerTapeEquiv p a R)).fs x] := by
  rw [← frontierComposedFsProduct_eq_legacy]
  let word := (List.ofFn fun i : Fin p => List.ofFn (x.val i)).flatten
  have hslot (i : Fin p) : (word.drop (i.val * a)).take a = List.ofFn (x.val i) := by
    exact jointAnswerSlot_reflect x.val i
  have hbit (i : Fin p) :
      frontierComposedFsBit (List.ofFn R) ((word.drop (i.val * a)).take a) i.val =
        (innerTapeEquiv p a R).1 (i, x.val i) := by
    rw [hslot]
    exact List.singleton_inj.mp ((frontierComposedFsBit_eq_program (List.ofFn R)
      (List.ofFn (x.val i)) i.val).trans (composedFsBitProgram_reflect hp R i (x.val i)))
  change [(List.finRange p).foldr (fun i acc =>
    Bool.xor (frontierComposedFsBit (List.ofFn R) ((word.drop (i.val * a)).take a) i.val) acc)
      false] = [(List.finRange p).foldr
    (fun i acc => Bool.xor ((innerTapeEquiv p a R).1 (i, x.val i)) acc) false]
  simp only [hbit]


/-- Bit `k < 7` of the B queries `f, g₁, g₂, h₁, h₂, g, h` at an answer tuple. The input is
`wirePair innerTape (wirePair answerWidth (wirePair answerTuple k))`, with `k` in unary. -/
def composedBQueryBitProgram (p : ℕ) (z : List Bool) : List Bool :=
  let tape := wirePairPrefix z
  let query := wirePairSuffix z
  let address := wirePairSuffix query
  let k := (wirePairSuffix address).length
  [if hk : k < 7 then
    frontierComposedBQueryBit p ⟨k, hk⟩ tape (wirePairPrefix query).length
      (wirePairPrefix address)
  else false]


theorem frontierComposedBQueryBit_eq_program (p : ℕ) (k : Fin 7) (tape : List Bool)
    (a : ℕ) (word : List Bool) :
    [frontierComposedBQueryBit p k tape a word] =
      composedBQueryBitProgram p (wirePair tape (wirePair (List.replicate a false)
        (wirePair word (List.replicate k.val false)))) := by
  simp only [composedBQueryBitProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate, dite_eq_left k.isLt]


theorem composedBQueryBitProgram_reflect {p a : ℕ} (hp : 1 ≤ p)
    (R : RandTape (innerBits p a)) (C : (Fin p → Answer a) → Bool)
    (x : Inner.SatSet C) (k : Fin 7) :
    composedBQueryBitProgram p (wirePair (List.ofFn R)
      (wirePair (List.replicate a false)
        (wirePair (List.ofFn fun i : Fin p => List.ofFn (x.val i)).flatten
          (List.replicate k.val false)))) =
      [bQueries C (toInnerRand C (innerTapeEquiv p a R)) k x] := by
  rw [← frontierComposedBQueryBit_eq_program]
  let word := (List.ofFn fun i : Fin p => List.ofFn (x.val i)).flatten
  have hbase (j : Fin 5) : frontierComposedBsBit p (List.ofFn R) a word j.val =
      (innerTapeEquiv p a R).2 (j, x.val) := by
    exact (List.singleton_inj.mp ((frontierComposedBsBit_eq_program p (List.ofFn R)
      a word j.val).trans (composedBsBitProgram_reflect hp R j x.val)))
  have hprod : frontierComposedFsProduct p (List.ofFn R) a word =
      Inner.projProduct C (toInnerRand C (innerTapeEquiv p a R)).fs x := by
    exact (List.singleton_inj.mp ((frontierComposedFsProduct_eq_legacy p (List.ofFn R)
      a word (List.replicate k.val false)).trans (composedFsProductProgram_reflect hp R C x k.val)))
  change [frontierComposedBQueryBit p k (List.ofFn R) a word] = _
  unfold frontierComposedBQueryBit
  have h0 := hbase 0
  have h1 := hbase 1
  have h2 := hbase 2
  have h3 := hbase 3
  have h4 := hbase 4
  change frontierComposedBsBit p (List.ofFn R) a word 0 = _ at h0
  change frontierComposedBsBit p (List.ofFn R) a word 1 = _ at h1
  change frontierComposedBsBit p (List.ofFn R) a word 2 = _ at h2
  change frontierComposedBsBit p (List.ofFn R) a word 3 = _ at h3
  change frontierComposedBsBit p (List.ofFn R) a word 4 = _ at h4
  fin_cases k <;> simp [h0, h1, h2, h3, h4, hprod,
    bQueries, Inner.gQuery, Inner.hQuery, toInnerRand]


/-- `composedBQueryBitProgram` read from the full random tape: the input is
`wirePair fullTape (wirePair outerRandomness (wirePair answerWidth (wirePair answerTuple k)))`, and the first
`outerRandomness.length` bits of the tape (the outer verifier's randomness) are skipped. -/
def composedBFullTapeBitProgram (p : ℕ) (z : List Bool) : List Bool :=
  let query := wirePairSuffix z
  composedBQueryBitProgram p (wirePair
    ((wirePairPrefix z).drop (wirePairPrefix query).length) (wirePairSuffix query))

theorem composedBFullTapeBitProgram_wirePair (p : ℕ) (tape random query : List Bool) :
    composedBFullTapeBitProgram p (wirePair tape (wirePair random query)) =
      composedBQueryBitProgram p (wirePair (tape.drop random.length) query) := by
  simp only [composedBFullTapeBitProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

/-- The computed bit is the value of the `k`-th B query of the composed verifier at a satisfying
answer tuple. -/
theorem composedBFullTapeBitProgram_reflect {p r a : ℕ} (hp : 1 ≤ p)
    {Stmt Question : Type*} [Fintype Question]
    (V : MIPVerifier p Stmt Question r a) (φ : Stmt)
    (R : RandTape (r+innerBits p a))
    (x : Inner.SatSet (outerCircuit V φ (outerRand R))) (k : Fin 7) :
    composedBFullTapeBitProgram p (wirePair (List.ofFn R)
      (wirePair (List.replicate r false) (wirePair (List.replicate a false)
        (wirePair (List.ofFn fun i : Fin p => List.ofFn (x.val i)).flatten
          (List.replicate k.val false))))) =
      [bQueries (outerCircuit V φ (outerRand R)) (innerRandOf V φ R) k x] := by
  have hdrop : (List.ofFn R).drop r = List.ofFn ((splitTape r (innerBits p a) R).2) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp only [List.getElem_drop, List.getElem_ofFn]
      rfl
  simp only [composedBFullTapeBitProgram_wirePair, List.length_replicate, hdrop]
  exact composedBQueryBitProgram_reflect hp _ _ x k

/-- The folding correction of the `k`-th B query is the computed bit at the first satisfying
answer tuple in the `Encodable` order. -/
theorem composedBFullTapeBitProgram_queryFlip_B {p r a : ℕ} (hp : 1 ≤ p)
    {Stmt Question : Type*} [Fintype Question]
    (V : MIPVerifier p Stmt Question r a) (φ : Stmt)
    (R : RandTape (r+innerBits p a)) (k : Fin 7) :
    let xs := Encodable.sortedUniv (Fin p → Answer a)
    let C := outerCircuit V φ (outerRand R)
    composedFirstSatBit (wirePair
      (xs.map (fun x => decide (C x = true)))
      (xs.map (fun x => if C x = true then
        (composedBFullTapeBitProgram p (wirePair (List.ofFn R)
          (wirePair (List.replicate r false) (wirePair (List.replicate a false)
            (wirePair (List.ofFn fun i : Fin p => List.ofFn (x i)).flatten
              (List.replicate k.val false)))))).headD false else false))) =
      [queryFlip V φ R (Sum.inr k)] := by
  dsimp only
  have hrow :
      (fun x : Fin p → Answer a => if outerCircuit V φ (outerRand R) x = true then
        (composedBFullTapeBitProgram p (wirePair (List.ofFn R)
          (wirePair (List.replicate r false) (wirePair (List.replicate a false)
            (wirePair (List.ofFn fun i : Fin p => List.ofFn (x i)).flatten
              (List.replicate k.val false)))))).headD false else false) =
      (fun x => if h : outerCircuit V φ (outerRand R) x = true then
        bQueries _ (innerRandOf V φ R) k ⟨x,h⟩ else false) := by
    funext x
    by_cases hx : outerCircuit V φ (outerRand R) x = true
    · have hb := composedBFullTapeBitProgram_reflect hp V φ R ⟨x,hx⟩ k
      simp only [ite_eq_left hx, dite_eq_left hx, hb, List.headD_cons]
    · simp only [ite_eq_right hx, dite_eq_right hx]
  rw [hrow]
  exact composedFirstSatBit_queryFlip_B V φ R k

end
end PCP.HarshaSudan
