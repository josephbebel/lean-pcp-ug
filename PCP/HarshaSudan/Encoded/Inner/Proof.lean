import PCP.HarshaSudan.Encoded.Inner.Queries
import PCP.HarshaSudan.Encoded.Inner.FrontierProof
import PCP.HarshaSudan.Encoded.Inner.Randomness
/-!
# Compact one-bit proof tables for the composed verifier

The proof oracle of the composed verifier in the proof of Lemma 6 of Harsha–Sudan, *Small PCPs
with low query complexity*, is laid out as a table with one bit per distinct query key. The keys
of all `p + 7` query slots over all random tapes are enumerated (`composedSourceOccurrenceProgram`),
and each distinct key gets a dense address (`proofKeyRepresentatives`, `proofKeyAddress`). This
file defines the table length and the addresses, the programs that read the answers and decide on
them, shows that every assignment of bits to keys is realized by a table of exactly that length
(`composedSourceProofTable_exists`), and certifies the table length, addresses, and readers
in Frontier's polynomial-time model.
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open UniqueGames.DKKMS
attribute [local irreducible] composedSourceQueryProgram composedSourceRandomnessProgram

theorem composedSourceOccurrenceProgram_ofFn {p : ℕ} (width : List Bool → ℕ)
    (ruler : List Bool → List Bool) (question : Fin p → List Bool → List Bool)
    (decision : List Bool → List Bool) (source : List Bool) :
    let r := (composedSourceRandomnessProgram p width ruler source).length
    ∀ (R : RandTape r) (slot : Fin (p+7)),
      composedSourceOccurrenceProgram width ruler question decision
        (wirePair source (List.replicate ((p+7)*Cslib.BitString.lsbValue (List.ofFn R)+slot.val) true)) =
        wirePairPrefix (composedSourceQueryProgram width ruler question decision (finSumFinEquiv.symm slot)
          (wirePair source (List.ofFn R))) := by
  intro r R slot
  have hdiv : ((p+7)*Cslib.BitString.lsbValue (List.ofFn R)+slot.val)/(p+7)=Cslib.BitString.lsbValue (List.ofFn R) := by
    rw [Nat.mul_add_div (by omega)]
    simp only [Nat.div_eq_of_lt slot.isLt,Nat.add_zero]
  have hmod : ((p+7)*Cslib.BitString.lsbValue (List.ofFn R)+slot.val)%(p+7)=slot.val := by
    have hh := Nat.mod_add_div ((p+7)*Cslib.BitString.lsbValue (List.ofFn R)+slot.val) (p+7)
    rw [hdiv] at hh
    omega
  have htape := Cslib.BitString.lowBits_lsbValue (List.ofFn R)
  simp only [List.length_ofFn] at htape
  simp only [composedSourceOccurrenceProgram, 
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate, hdiv, hmod]
  change (List.finRange (p+7)).foldr (fun j acc => if slot.val=j.val then
    wirePairPrefix (composedSourceQueryProgram width ruler question decision (finSumFinEquiv.symm j)
      (wirePair source (Cslib.BitString.lowBits r (Cslib.BitString.lsbValue (List.ofFn R))))) else acc) [] = _
  rw [htape]
  let f := fun j : Fin (p+7) => wirePairPrefix
    (composedSourceQueryProgram width ruler question decision (finSumFinEquiv.symm j) (wirePair source (List.ofFn R)))
  have hlookup (slots : List (Fin (p+7))) (hm : slot ∈ slots) :
      slots.foldr (fun j acc => if slot.val=j.val then f j else acc) []=f slot := by
    induction slots with
    | nil => cases hm
    | cons j slots ih =>
      by_cases hj : slot=j
      · subst j
        simp only [List.foldr_cons,ite_true]
      · have hne : slot.val ≠ j.val := fun h => hj (Fin.ext h)
        simp only [List.foldr_cons,ite_eq_right hne]
        exact ih ((List.mem_cons.mp hm).resolve_left hj)
  exact hlookup _ (List.mem_finRange slot)

/-- The proof table has one cell per distinct query key: its length is the number of distinct keys
(at most `(p + 7)·2^r`), every address is below that length, and two occurrences get the same
address exactly when they query the same key. -/
theorem composedSourceAddresses_correct {p : ℕ} (width : List Bool → ℕ)
    (ruler : List Bool → List Bool) (question : Fin p → List Bool → List Bool)
    (decision : List Bool → List Bool) (source : List Bool) :
    let r := (composedSourceRandomnessProgram p width ruler source).length
    let n := (p+7)*2^r
    let key := fun i => composedSourceOccurrenceProgram width ruler question decision
      (wirePair source (List.replicate i true))
    composedSourceProofCountValue width ruler question decision source =
      ((Finset.range n).image key).card ∧
    composedSourceProofCountValue width ruler question decision source ≤ n ∧
    ∀ (R : RandTape r) (slot : Fin (p+7)),
      composedSourceAddressValue width ruler question decision slot (wirePair source (List.ofFn R)) <
        composedSourceProofCountValue width ruler question decision source ∧
      ∀ (T : RandTape r) (other : Fin (p+7)),
        composedSourceAddressValue width ruler question decision slot (wirePair source (List.ofFn R)) =
          composedSourceAddressValue width ruler question decision other (wirePair source (List.ofFn T)) ↔
        wirePairPrefix (composedSourceQueryProgram width ruler question decision (finSumFinEquiv.symm slot)
          (wirePair source (List.ofFn R))) =
        wirePairPrefix (composedSourceQueryProgram width ruler question decision (finSumFinEquiv.symm other)
          (wirePair source (List.ofFn T))) := by
  let r := (composedSourceRandomnessProgram p width ruler source).length
  let n := (p+7)*2^r
  let key := fun i => composedSourceOccurrenceProgram width ruler question decision
    (wirePair source (List.replicate i true))
  have hindex (R : RandTape r) (slot : Fin (p+7)) :
      (p+7)*Cslib.BitString.lsbValue (List.ofFn R)+slot.val < n := by
    have h := Cslib.BitString.lsbValue_lt (List.ofFn R)
    simp only [List.length_ofFn] at h
    change Cslib.BitString.lsbValue (List.ofFn R) < 2^r at h
    calc
      _ < (p+7)*Cslib.BitString.lsbValue (List.ofFn R)+(p+7) := Nat.add_lt_add_left slot.isLt _
      _ = (p+7)*(Cslib.BitString.lsbValue (List.ofFn R)+1) := by ring
      _ ≤ n := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h)
  refine ⟨proofKeyRepresentatives_card n key,?_,?_⟩
  · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range n)
  · intro R slot
    have hkey := composedSourceOccurrenceProgram_ofFn width ruler question decision source R slot
    change key ((p+7)*Cslib.BitString.lsbValue (List.ofFn R)+slot.val)=_ at hkey
    constructor
    · simp only [composedSourceAddressValue,composedSourceProofCountValue,wirePairPrefix_wirePair]
      rw [← hkey]
      exact proofKeyAddress_lt n key (hindex R slot)
    · intro T other
      have hother := composedSourceOccurrenceProgram_ofFn width ruler question decision source T other
      change key ((p+7)*Cslib.BitString.lsbValue (List.ofFn T)+other.val)=_ at hother
      simp only [composedSourceAddressValue,wirePairPrefix_wirePair]
      rw [← hkey,← hother]
      exact proofKeyAddress_eq_iff n key (hindex R slot) (hindex T other)


/-- Every assignment `answer` of bits to query keys is realized by a compact proof table of length
exactly `composedSourceProofCountValue`: on every random tape, the bits read are the answers to the
keys queried. -/
theorem composedSourceProofTable_exists {p : ℕ} (width : List Bool → ℕ)
    (ruler : List Bool → List Bool) (question : Fin p → List Bool → List Bool)
    (decision : List Bool → List Bool) (source : List Bool) :
    let r := (composedSourceRandomnessProgram p width ruler source).length
    ∀ answer : List Bool → Bool, ∃ proof : List Bool,
      proof.length = composedSourceProofCountValue width ruler question decision source ∧
      ∀ R : RandTape r,
        composedSourceProofAnswersProgram width ruler question decision
          (wirePair source (wirePair (List.ofFn R) proof)) =
        List.ofFn (fun slot : Fin (p+7) => answer
          (wirePairPrefix (composedSourceQueryProgram width ruler question decision (finSumFinEquiv.symm slot)
            (wirePair source (List.ofFn R))))) := by
  let r := (composedSourceRandomnessProgram p width ruler source).length
  let n := (p+7)*2^r
  let key := fun i => composedSourceOccurrenceProgram width ruler question decision
    (wirePair source (List.replicate i true))
  dsimp only
  intro answer
  let cellAnswer : List Bool → Fin 1 → Bool := fun key _ => answer key
  refine ⟨proofKeyTable n key 1 cellAnswer,?_,?_⟩
  · simpa only [Nat.mul_one,composedSourceProofCountValue] using proofKeyTable_length n key 1 cellAnswer
  · intro R
    simp only [composedSourceProofAnswersProgram,wirePairPrefix_wirePair,wirePairSuffix_wirePair]
    have hread (slot : Fin (p+7)) : proofReadBlock 1
        (composedSourceAddressValue width ruler question decision slot (wirePair source (List.ofFn R)))
        (proofKeyTable n key 1 cellAnswer) =
        [answer (wirePairPrefix (composedSourceQueryProgram width ruler question decision (finSumFinEquiv.symm slot)
          (wirePair source (List.ofFn R))))] := by
      have hi : (p+7)*Cslib.BitString.lsbValue (List.ofFn R)+slot.val < n := by
        have h := Cslib.BitString.lsbValue_lt (List.ofFn R)
        simp only [List.length_ofFn] at h
        calc
          _ < (p+7)*Cslib.BitString.lsbValue (List.ofFn R)+(p+7) := Nat.add_lt_add_left slot.isLt _
          _ = (p+7)*(Cslib.BitString.lsbValue (List.ofFn R)+1) := by ring
          _ ≤ n := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h)
      have hkey := composedSourceOccurrenceProgram_ofFn width ruler question decision source R slot
      change key ((p+7)*Cslib.BitString.lsbValue (List.ofFn R)+slot.val)=_ at hkey
      have hh := proofReadBlock_table n key 1 cellAnswer hi
      rw [hkey] at hh
      simpa only [composedSourceAddressValue,wirePairPrefix_wirePair,cellAnswer,List.ofFn_succ,List.ofFn_zero] using hh
    have heq : (fun slot : Fin (p+7) => proofReadBlock 1
        (composedSourceAddressValue width ruler question decision slot (wirePair source (List.ofFn R)))
        (proofKeyTable n key 1 cellAnswer)) =
        (fun slot => [answer (wirePairPrefix (composedSourceQueryProgram width ruler question decision
          (finSumFinEquiv.symm slot) (wirePair source (List.ofFn R))))]) := funext hread
    rw [heq]
    have hflat {α : Type} (xs : List α) (f : α → Bool) :
        (xs.map (fun x => [f x])).flatten=xs.map f := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [ih]
    simp only [List.ofFn_eq_map,hflat]

end PCP.HarshaSudan.BinaryPolynomial
