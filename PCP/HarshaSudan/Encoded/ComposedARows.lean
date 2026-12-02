import PCP.HarshaSudan.Encoded.FrontierARows
import PCP.HarshaSudan.Encoded.VerifierSource.BKey

/-!
# The A queries of the composed verifier in polynomial time

The inner verifier's random tape contains, for each prover `i`, a random table
`fᵢ : Answer a → Bool` (the first component of `innerTapeEquiv`). An A query of the composed
verifier is the folded version `canonQuery fᵢ` of this table. This file computes in `FP`, from
the full random tape: the row of `fᵢ` listed in the `Encodable` order of `Answer a`
(`composedARowProgram`), its folding bit `canonFlip fᵢ` (`composedAFoldBitProgram`), and the
canonical row (`composedACanonicalRowProgram`). Unlike the B queries, no accepting-set mask is
applied to these tables.
-/

namespace PCP.HarshaSudan
section
open UniqueGames.DKKMS

/-- The `Encodable` order on `Answer a` is the order of the little-endian index
`littleAnswerIndex a`. -/
theorem sortedUniv_answer_eq_littleIndex (a : ℕ) :
    Encodable.sortedUniv (Answer a) = List.ofFn (littleAnswerIndex a).symm := by
  classical
  have hn : (List.ofFn (littleAnswerIndex a).symm).Nodup :=
    List.nodup_ofFn.mpr (littleAnswerIndex a).symm.injective
  have hu : (List.ofFn (littleAnswerIndex a).symm).toFinset = Finset.univ := by
    ext x
    simp only [List.mem_toFinset, List.mem_ofFn, Finset.mem_univ, iff_true]
    exact ⟨littleAnswerIndex a x, (littleAnswerIndex a).symm_apply_apply x⟩
  have hs : (List.ofFn (littleAnswerIndex a).symm).Pairwise
      (Encodable.encode' (Answer a) ⁻¹'o (· ≤ ·)) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    apply le_of_lt
    change Encodable.encode ((littleAnswerIndex a).symm i) <
      Encodable.encode ((littleAnswerIndex a).symm j)
    rw [encode_answer_lt_iff, ← littleAnswerIndex_val, ← littleAnswerIndex_val,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hij
  have hh := (List.toFinset_sort (Encodable.encode' (Answer a) ⁻¹'o (· ≤ ·)) hn).mpr hs
  rw [hu] at hh
  exact hh

theorem composedParentWordProgram_one_reflect (a : ℕ) (j : Fin (2 ^ a)) :
    composedParentWordProgram 1 (wirePair (List.replicate a false) (List.replicate j.val true)) =
      List.ofFn ((littleAnswerIndex a).symm j) := by
  rw [composedParentWordProgram_wirePair]
  simp only [List.length_replicate, one_mul]
  let word := List.ofFn ((littleAnswerIndex a).symm j)
  have hvalue : Cslib.BitString.lsbValue word = j.val := by
    rw [← littleAnswerIndex_val, Equiv.apply_symm_apply]
  simpa only [word, List.length_ofFn, hvalue] using
    (Cslib.BitString.lowBits_lsbValue word)

attribute [local irreducible] composedParentWordProgram composedFsBitProgram


/-- The bit `fᵢ(x_j)` of the table of prover `i` at the `j`-th answer word. The input is
`wirePair (wirePair tape (wirePair outerWidth (wirePair answerWidth prover))) j`; the inner tape is the part of
`tape` after the first `outerWidth.length` bits. -/
def composedARowEntryProgram (z : List Bool) : List Bool :=
  let control := wirePairPrefix z
  let tape := wirePairPrefix control
  let r := wirePairPrefix (wirePairSuffix control)
  let aw := wirePairPrefix (wirePairSuffix (wirePairSuffix control))
  let prover := wirePairSuffix (wirePairSuffix (wirePairSuffix control))
  let word := composedParentWordProgram 1 (wirePair aw (wirePairSuffix z))
  composedFsBitProgram (wirePair (tape.drop r.length) (wirePair word prover))

/-- The row of the table `fᵢ` of prover `i`, listed over all `2 ^ a` answers in the `Encodable`
order (`composedARowProgram_reflect`). The input is
`wirePair tape (wirePair outerWidth (wirePair answerWidth prover))`. -/
def composedARowProgram (z : List Bool) : List Bool :=
  let tape := wirePairPrefix z
  let aw := wirePairPrefix (wirePairSuffix (wirePairSuffix z))
  let count := min tape.length (2 ^ aw.length)
  (List.range count).flatMap fun i =>
    composedARowEntryProgram (wirePair z (List.replicate i true))

theorem frontierComposedARow_eq_program (prover : ℕ) (tape : List Bool) (r a : ℕ) :
    frontierComposedARow prover tape r a =
      composedARowProgram (wirePair tape (wirePair (List.replicate r false)
        (wirePair (List.replicate a false) (List.replicate prover false)))) := by
  simp only [frontierComposedARow, composedARowProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate]
  rw [List.map_eq_flatMap]
  apply List.flatMap_congr
  intro j hj
  have hword := composedParentWordProgram_wirePair 1
  simp only [composedARowEntryProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, hword,
    List.length_replicate, one_mul]
  exact frontierComposedFsBit_eq_program (tape.drop r) (Cslib.BitString.lowBits a j) prover


theorem composedARowEntryProgram_reflect {p r a : ℕ} (hp : 1 ≤ p)
    (R : RandTape (r + innerBits p a)) (i : Fin p) (j : Fin (2 ^ a)) :
    composedARowEntryProgram (wirePair
      (wirePair (List.ofFn R) (wirePair (List.replicate r false)
        (wirePair (List.replicate a false) (List.replicate i.val false))))
      (List.replicate j.val true)) =
      [(innerTapeEquiv p a ((splitTape r (innerBits p a) R).2)).1
        (i, (littleAnswerIndex a).symm j)] := by
  have hdrop : (List.ofFn R).drop r =
      List.ofFn ((splitTape r (innerBits p a) R).2) := by
    apply List.ext_getElem
    · simp
    · intro q hq hq'
      simp only [List.getElem_drop, List.getElem_ofFn]
      rfl
  have hword := composedParentWordProgram_one_reflect a j
  simp only [composedARowEntryProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate, hword, hdrop]
  exact composedFsBitProgram_reflect hp _ i _

theorem composedARowProgram_reflect {p r a : ℕ} (hp : 1 ≤ p)
    (R : RandTape (r + innerBits p a)) (i : Fin p) :
    composedARowProgram (wirePair (List.ofFn R) (wirePair (List.replicate r false)
      (wirePair (List.replicate a false) (List.replicate i.val false)))) =
      (Encodable.sortedUniv (Answer a)).map (fun x =>
        (innerTapeEquiv p a ((splitTape r (innerBits p a) R).2)).1 (i,x)) := by
  have hcap : 2 ^ a ≤ r + innerBits p a := by
    have h := Nat.le_mul_of_pos_left (2 ^ a) hp
    unfold innerBits
    omega
  simp only [composedARowProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate,
    List.length_ofFn, Nat.min_eq_right hcap]
  rw [sortedUniv_answer_eq_littleIndex, List.map_ofFn]
  have hrange : (List.finRange (2 ^ a)).map Fin.val = List.range (2 ^ a) := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp
  rw [← hrange, List.flatMap_map]
  simp only [composedARowEntryProgram_reflect hp R i]
  have hflat {α β : Type} (xs : List α) (f : α → β) :
      xs.flatMap (fun x => [f x]) = xs.map f := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [hflat, ← List.ofFn_eq_map]
  rfl

attribute [local irreducible] composedARowProgram

/-- The folding bit `canonFlip fᵢ`, the first bit of the row of `fᵢ`. -/
def composedAFoldBitProgram (z : List Bool) : List Bool :=
  [(composedARowProgram z).getD 0 false]

theorem composedAFoldBitProgram_reflect {p r a : ℕ} (hp : 1 ≤ p)
    (R : RandTape (r + innerBits p a)) (i : Fin p) :
    composedAFoldBitProgram (wirePair (List.ofFn R) (wirePair (List.replicate r false)
      (wirePair (List.replicate a false) (List.replicate i.val false)))) =
      [canonFlip (fun x => (innerTapeEquiv p a
        ((splitTape r (innerBits p a) R).2)).1 (i,x))] := by
  rw [composedAFoldBitProgram, composedARowProgram_reflect hp, canonFlip_eq_sortedHead]

  cases hx : Encodable.sortedUniv (Answer a) with
  | nil => simp
  | cons x xs => simp

/-- The row of the folded table `canonQuery fᵢ`: the row of `fᵢ` XORed with its folding bit. -/
def composedACanonicalRowProgram (z : List Bool) : List Bool :=
  let bits := composedARowProgram z
  composedBCanonicalRow (wirePair (List.replicate bits.length true)
    (wirePair bits (composedAFoldBitProgram z)))

theorem frontierFoldARow_eq_legacy (input : List Bool) :
    frontierFoldARow (composedARowProgram input) =
      (composedACanonicalRowProgram input, (composedAFoldBitProgram input).headD false) := by
  let bits := composedARowProgram input
  let flip := bits.getD 0 false
  have hf : composedAFoldBitProgram input = [flip] := by
    rfl
  have hr := composedBCanonicalRow_wireMap bits (fun _ => true) id flip
  simp only [List.map_const', List.map_id, ite_true, id_eq] at hr
  unfold frontierFoldARow composedACanonicalRowProgram
  simp only [hf]
  exact Prod.ext hr.symm rfl

theorem composedACanonicalRowProgram_reflect {p r a : ℕ} (hp : 1 ≤ p)
    (R : RandTape (r + innerBits p a)) (i : Fin p) :
    composedACanonicalRowProgram (wirePair (List.ofFn R) (wirePair (List.replicate r false)
      (wirePair (List.replicate a false) (List.replicate i.val false)))) =
      (Encodable.sortedUniv (Answer a)).map
        (canonQuery (fun x => (innerTapeEquiv p a
          ((splitTape r (innerBits p a) R).2)).1 (i,x))) := by
  rw [composedACanonicalRowProgram, composedARowProgram_reflect hp,
    composedAFoldBitProgram_reflect hp]
  let xs := Encodable.sortedUniv (Answer a)
  have hflags : List.replicate xs.length true = xs.map (fun _ => true) := by simp
  simp only [List.length_map]
  rw [hflags, composedBCanonicalRow_wireMap]
  apply List.map_congr_left
  intro x _
  simp only [ite_true]
  cases hf : canonFlip (fun x => (innerTapeEquiv p a
      ((splitTape r (innerBits p a) R).2)).1 (i,x)) <;>
    simp [canonQuery, hf, PCP.BoolCube.neg]

end
end PCP.HarshaSudan
