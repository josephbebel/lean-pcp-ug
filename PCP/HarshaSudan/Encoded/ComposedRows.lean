import PCP.HarshaSudan.Encoded.FrontierBRows
import PCP.HarshaSudan.Encoded.ComposedTupleOrder
import PCP.HarshaSudan.Encoded.ComposedQueryBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import PCP.HarshaSudan.Encoded.CNF.RouteInitializer

/-!
# The row of a B query over all answer tuples

For a fixed number `p` of provers, `composedBRowProgram p` lists the bits of the `k`-th B query
at all `2 ^ (p a)` answer tuples, in the `Encodable` order of `Fin p → Answer a`, computed from
the full random tape. The number of entries is capped by the tape length.
`composedBRowProgram_queryFlip_B` shows that the folding
correction of the B query is the entry at the first answer tuple accepted by the outer circuit,
selected with the predicate row of the outer circuit, so entries at rejected tuples are never
selected. The predicate row is computed in `PCP.HarshaSudan.Encoded.ComposedPredicate`, and the
masking of proof-address keys outside the accepting set in
`PCP.HarshaSudan.Encoded.VerifierSource.BKey`.
-/

namespace PCP.HarshaSudan
section
open UniqueGames.DKKMS


/-- The `j`-th answer tuple in the `Encodable` order, as the concatenation of its `p` answer
words of width `a`; the input is `wirePair a j` with `a` and `j` in unary
(`composedParentWordProgram_reflect`). -/
def composedParentWordProgram (p : ℕ) (z : List Bool) : List Bool :=
  Cslib.BitString.lowBits (p * (wirePairPrefix z).length) (wirePairSuffix z).length

theorem composedParentWordProgram_wirePair (p : ℕ) (width index : List Bool) :
    composedParentWordProgram p (wirePair width index) =
      Cslib.BitString.lowBits (p * width.length) index.length := by
  simp only [composedParentWordProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

theorem composedParentWordProgram_reflect (p a : ℕ) (j : Fin (2^(p*a))) :
    composedParentWordProgram p (wirePair (List.replicate a false) (List.replicate j.val true)) =
      (List.ofFn fun i : Fin p => List.ofFn ((parentTupleLittleIndex p a).symm j i)).flatten := by
  simp only [composedParentWordProgram_wirePair, List.length_replicate, parentTupleLittleIndex_lowBits]

attribute [local irreducible] composedBFullTapeBitProgram composedParentWordProgram

/-- The bit of the `k`-th B query at the `j`-th answer tuple. The input is `wirePair control j`,
where `control` is `wirePair fullTape (wirePair outerRandomness (wirePair answerWidth k))` and the numbers
are in unary. -/
def composedBRowEntryProgram (p : ℕ) (z : List Bool) : List Bool :=
  let control := wirePairPrefix z
  let tape := wirePairPrefix control
  let query := wirePairSuffix control
  let r := wirePairPrefix query
  let address := wirePairSuffix query
  let aw := wirePairPrefix address
  let k := wirePairSuffix address
  let word := composedParentWordProgram p (wirePair aw (wirePairSuffix z))
  composedBFullTapeBitProgram p (wirePair tape (wirePair r (wirePair aw (wirePair word k))))

theorem composedBRowEntryProgram_wirePair (p : ℕ) (tape r aw k index : List Bool) :
    composedBRowEntryProgram p (wirePair (wirePair tape (wirePair r (wirePair aw k))) index) =
      composedBFullTapeBitProgram p
        (wirePair tape (wirePair r (wirePair aw (wirePair (composedParentWordProgram p (wirePair aw index)) k)))) := by
  simp only [composedBRowEntryProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

/-- The bits of the `k`-th B query at all answer tuples, in the `Encodable` order
(`composedBRowProgram_reflect`). The input is the `control` word of `composedBRowEntryProgram`;
on arbitrary inputs the number of entries is capped by the length of the tape. -/
def composedBRowProgram (p : ℕ) (z : List Bool) : List Bool :=
  let tape := wirePairPrefix z
  let aw := wirePairPrefix (wirePairSuffix (wirePairSuffix z))
  let count := min tape.length (2 ^ (p * aw.length))
  (List.range count).flatMap fun i =>
    composedBRowEntryProgram p (wirePair z (List.replicate i true))

theorem composedBRowProgram_wirePair (p : ℕ) (tape r aw k : List Bool) :
    composedBRowProgram p (wirePair tape (wirePair r (wirePair aw k))) =
      (List.range (min tape.length (2 ^ (p * aw.length)))).flatMap (fun i =>
        composedBRowEntryProgram p (wirePair (wirePair tape (wirePair r (wirePair aw k)))
          (List.replicate i true))) := by
  simp only [composedBRowProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

theorem frontierComposedBRow_eq_program (p : ℕ) (k : Fin 7) (tape : List Bool) (r a : ℕ) :
    frontierComposedBRow p k tape r a =
      composedBRowProgram p (wirePair tape (wirePair (List.replicate r false)
        (wirePair (List.replicate a false) (List.replicate k.val false)))) := by
  simp only [frontierComposedBRow, composedBRowProgram_wirePair, List.length_replicate]
  rw [List.map_eq_flatMap]
  apply List.flatMap_congr
  intro j hj
  simp only [composedBRowEntryProgram_wirePair, composedParentWordProgram_wirePair, List.length_replicate]
  simp only [composedBFullTapeBitProgram_wirePair, List.length_replicate]
  exact frontierComposedBQueryBit_eq_program p k (tape.drop r) a (Cslib.BitString.lowBits (p * a) j)

theorem composedBRowProgram_reflect {p r a : ℕ} (R : RandTape (r+innerBits p a)) (k : Fin 7) :
    composedBRowProgram p (wirePair (List.ofFn R)
      (wirePair (List.replicate r false) (wirePair (List.replicate a false) (List.replicate k.val false)))) =
      (Encodable.sortedUniv (Fin p → Answer a)).map (fun x =>
        (composedBFullTapeBitProgram p (wirePair (List.ofFn R)
          (wirePair (List.replicate r false) (wirePair (List.replicate a false)
            (wirePair (List.ofFn fun i : Fin p => List.ofFn (x i)).flatten
              (List.replicate k.val false)))))).headD false) := by
  have hcap : 2^(p*a) ≤ r+innerBits p a := by
    unfold innerBits
    omega
  simp only [composedBRowProgram_wirePair, List.length_replicate, List.length_ofFn,
    Nat.min_eq_right hcap]
  rw [sortedUniv_parentTuple_eq_littleIndex]
  rw [List.map_ofFn]
  have hentry (i : Fin (2^(p*a))) :
      composedBRowEntryProgram p (wirePair
        (wirePair (List.ofFn R) (wirePair (List.replicate r false)
          (wirePair (List.replicate a false) (List.replicate k.val false))))
        (List.replicate i.val true)) =
      [(composedBFullTapeBitProgram p (wirePair (List.ofFn R)
        (wirePair (List.replicate r false) (wirePair (List.replicate a false)
          (wirePair (List.ofFn fun j : Fin p => List.ofFn ((parentTupleLittleIndex p a).symm i j)).flatten
            (List.replicate k.val false)))))).headD false] := by
    simp only [composedBRowEntryProgram_wirePair, composedParentWordProgram_reflect]
    unfold composedBFullTapeBitProgram composedBQueryBitProgram
    simp only [List.headD_cons]
  have hrange : (List.finRange (2^(p*a))).map Fin.val = List.range (2^(p*a)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp
  rw [← hrange]
  rw [List.flatMap_map]
  simp only [hentry]
  have hflat {α β : Type} (zs : List α) (f : α → β) :
      zs.flatMap (fun z => [f z]) = zs.map f := by
    induction zs with
    | nil => rfl
    | cons z zs ih => simp [ih]
  rw [hflat, ← List.ofFn_eq_map]
  rfl

/-- The folding correction `queryFlip` of the `k`-th B query is the first entry of the B row at
an answer tuple accepted by the outer circuit. -/
theorem composedBRowProgram_queryFlip_B {p r a : ℕ} (hp : 1 ≤ p)
    {Stmt Question : Type*} [Fintype Question]
    (V : MIPVerifier p Stmt Question r a) (φ : Stmt)
    (R : RandTape (r+innerBits p a)) (k : Fin 7) :
    let xs := Encodable.sortedUniv (Fin p → Answer a)
    let C := outerCircuit V φ (outerRand R)
    composedFirstSatBit (wirePair (xs.map (fun x => decide (C x=true)))
      (composedBRowProgram p (wirePair (List.ofFn R)
        (wirePair (List.replicate r false) (wirePair (List.replicate a false) (List.replicate k.val false)))))) =
      [queryFlip V φ R (Sum.inr k)] := by
  dsimp only
  rw [composedBRowProgram_reflect]
  erw [composedFirstSatBit_map]
  rw [queryFlip_B_firstSat]
  cases hh : ((Encodable.sortedUniv (Fin p → Answer a)).filter
      (fun x => decide (outerCircuit V φ (outerRand R) x=true))).head? with
  | none => simp
  | some x =>
    have hm : x ∈ (Encodable.sortedUniv (Fin p → Answer a)).filter
        (fun x => decide (outerCircuit V φ (outerRand R) x=true)) :=
      List.mem_of_mem_head? (by rw [hh]; rfl)
    have hx : outerCircuit V φ (outerRand R) x=true := by
      simpa using (List.mem_filter.mp hm).2
    have hb := composedBFullTapeBitProgram_reflect hp V φ R ⟨x,hx⟩ k
    simp only [Option.map_some, Option.getD_some, dite_eq_left hx, hb, List.headD_cons]

end
end PCP.HarshaSudan

