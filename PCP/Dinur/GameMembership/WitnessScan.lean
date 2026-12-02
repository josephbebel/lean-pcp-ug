import PCP.Dinur.GameMembership.Scan

/-!
# Validation of one-hot certificate tables

Polynomial-time validation of both one-hot tables of a bundled-game certificate. An input
`wirePair G.encode y` splits `y` into a left table of `nA * sA` bits and a right table of
`nB * sB` bits, and checks each with `gameOneHotTableLanguage`. The main result,
`gameWitnessOneHotLanguage_pair_iff`, identifies the resulting language with
`ValidBundledGameWitness`.
-/

namespace PCP.Dinur
section

open UniqueGames.DKKMS
/-- A unary string of length `nA * sA` (left vertices times left labels), read from the game
encoding in the first component of `z`; its length is the size of the left table. -/
def gameWitnessLeftRuler (z : List Bool) : List Bool :=
  let w := wirePairPrefix z
  List.replicate ((gameFieldA w).length * (gameFieldSA w).length) false

/-- A unary string of length `nB * sB` (right vertices times right labels), read from the game
encoding in the first component of `z`; its length is the size of the right table. -/
def gameWitnessRightRuler (z : List Bool) : List Bool :=
  let w := wirePairPrefix z
  List.replicate ((gameFieldB w).length * (gameFieldSB w).length) false

/-- The left table of the certificate: the first `nA * sA` bits of the second component of
`z`. -/
def gameWitnessLeft (z : List Bool) : List Bool :=
  (wirePairSuffix z).take (gameWitnessLeftRuler z).length

/-- The right table of the certificate: the second component of `z` with its first `nA * sA`
bits removed. -/
def gameWitnessRight (z : List Bool) : List Bool :=
  (wirePairSuffix z).drop (gameWitnessLeftRuler z).length

/-- The inputs `z` whose certificate has length exactly `nA * sA + nB * sB`. -/
noncomputable def gameWitnessLengthLanguage : Set (List Bool) :=
  {z | (wirePairSuffix z).length =
    (gameWitnessLeftRuler z).length + (gameWitnessRightRuler z).length}

/-- The input to `gameOneHotTableLanguage` for the left table: the table, the label count `sA`
and the vertex count `nA`, both in unary. -/
def gameWitnessLeftArg (z : List Bool) : List Bool :=
  wirePair
    (wirePair (gameWitnessLeft z) (gameFieldSA (wirePairPrefix z)))
    (gameFieldA (wirePairPrefix z))

/-- The input to `gameOneHotTableLanguage` for the right table: the table, the label count
`sB` and the vertex count `nB`, both in unary. -/
def gameWitnessRightArg (z : List Bool) : List Bool :=
  wirePair
    (wirePair (gameWitnessRight z) (gameFieldSB (wirePairPrefix z)))
    (gameFieldB (wirePairPrefix z))

/-- The inputs whose certificate has the right total length and splits into a one-hot left
table and a one-hot right table. -/
noncomputable def gameWitnessOneHotLanguage : Set (List Bool) :=
  gameWitnessLengthLanguage ∩
    (gameWitnessLeftArg ⁻¹' gameOneHotTableLanguage) ∩
    (gameWitnessRightArg ⁻¹' gameOneHotTableLanguage)

open UniqueGames.DKKMS in
/-- Check the total certificate length and both one-hot labeling tables. -/
def gameWitnessOneHotCheck (z : List Bool) : Bool :=
  let word := wirePairPrefix z
  let witness := wirePairSuffix z
  let leftSize := (gameFieldA word).length * (gameFieldSA word).length
  let rightSize := (gameFieldB word).length * (gameFieldSB word).length
  decide (witness.length = leftSize + rightSize) &&
    gameOneHotTableCheck (wirePair (wirePair (witness.take leftSize) (gameFieldSA word))
      (gameFieldA word)) &&
    gameOneHotTableCheck (wirePair (wirePair (witness.drop leftSize) (gameFieldSB word))
      (gameFieldB word))

open UniqueGames.DKKMS in
theorem gameWitnessOneHotCheck_eq_true (z : List Bool) :
    gameWitnessOneHotCheck z = true ↔ z ∈ gameWitnessOneHotLanguage := by
  simp only [gameWitnessOneHotCheck, Bool.and_eq_true, decide_eq_true_eq,
    gameOneHotTableCheck_eq_true]
  simp [gameWitnessOneHotLanguage, gameWitnessLengthLanguage,
    gameWitnessLeftArg, gameWitnessRightArg, gameWitnessLeft, gameWitnessRight,
    gameWitnessLeftRuler, gameWitnessRightRuler]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem gameWitnessOneHotCheck_computableInPolyTime :
    ComputableInPolyTime gameWitnessOneHotCheck encBits encBool := by
  have hw := wirePairPrefix_computableInPolyTime
  have hy := wirePairSuffix_computableInPolyTime
  have hb := wirePairSuffix_computableInPolyTime.comp hw
  have hsa := wirePairSuffix_computableInPolyTime.comp hb
  have hsb := wirePairSuffix_computableInPolyTime.comp hsa
  have ha : ComputableInPolyTime (fun z => gameFieldA (wirePairPrefix z)) encBits encBits :=
    wirePairPrefix_computableInPolyTime.comp hw
  have hb' : ComputableInPolyTime (fun z => gameFieldB (wirePairPrefix z)) encBits encBits :=
    wirePairPrefix_computableInPolyTime.comp hb
  have hsa' : ComputableInPolyTime (fun z => gameFieldSA (wirePairPrefix z)) encBits encBits :=
    wirePairPrefix_computableInPolyTime.comp hsa
  have hsb' : ComputableInPolyTime (fun z => gameFieldSB (wirePairPrefix z)) encBits encBits :=
    wirePairPrefix_computableInPolyTime.comp hsb
  have hleft := unary_mul' (length_bits.comp ha) (length_bits.comp hsa')
  have hright := unary_mul' (length_bits.comp hb') (length_bits.comp hsb')
  have hlength := decide_eq' (length_bits.comp hy) (unary_add' hleft hright)
  let pack := fun {f g : List Bool → List Bool}
      (hf : ComputableInPolyTime f encBits encBits)
      (hg : ComputableInPolyTime g encBits encBits) =>
    wirePair_computableInPolyTime.comp (hf.prod hg)
  have hleftCheck := gameOneHotTableCheck_computableInPolyTime.comp
    (pack (pack (bitsTakeWithInput hy hleft) hsa') ha)
  have hrightCheck := gameOneHotTableCheck_computableInPolyTime.comp
    (pack (pack (bitsDropWithInput hy hleft) hsb') hb')
  unfold gameWitnessOneHotCheck
  simpa only [Function.comp_def] using
    bool_and.comp ((bool_and.comp (hlength.prod hleftCheck)).prod hrightCheck)

/-- On an input `wirePair G.encode y`, membership in `gameWitnessOneHotLanguage` is exactly
`ValidBundledGameWitness G y`. -/
theorem gameWitnessOneHotLanguage_pair_iff
    (G : UniqueGames.DKKMS.BundledGame) (y : List Bool) :
    wirePair G.encode y ∈ gameWitnessOneHotLanguage ↔
      ValidBundledGameWitness G y := by
  simp only [gameWitnessOneHotLanguage, Set.mem_inter_iff,
    Set.mem_preimage, gameWitnessLengthLanguage, Set.mem_ofPred_eq,
    wirePairSuffix_wirePair]
  simp only [gameWitnessLeftArg, gameWitnessRightArg]
  rw [gameOneHotTableLanguage_pair_iff, gameOneHotTableLanguage_pair_iff]
  simp [gameWitnessLeft, gameWitnessRight,
    gameWitnessLeftRuler, gameWitnessRightRuler,
    gameFieldA, gameFieldB, gameFieldSA, gameFieldSB,
    UniqueGames.DKKMS.BundledGame.encode, UniqueGames.DKKMS.unary,
    ValidBundledGameWitness]
  tauto

end
end PCP.Dinur
