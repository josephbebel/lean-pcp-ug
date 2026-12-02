import PCP.Dinur.GameMembership.WitnessScan
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut

/-!
# A flat scan of the dense constraint table

The functions below take `z = wirePair (wirePair w y) k`, where `w` encodes a bundled game, `y` a
one-hot labeling, and `k` (in unary) an address of the dense constraint table of `w`. The address
is split into an edge slot (a wirePair of questions) and a label-wirePair slot, and the local check at
that address (if the questions form an edge and the labeling selects those labels, the wirePair is
allowed) is decided in polynomial time (`gameFlatLocalLanguage_mem_P`).
`gameFlatEdgeScanLanguage` asks that every address pass the check; it is in P
(`gameFlatEdgeScanLanguage`).
-/

namespace PCP.Dinur
section

open UniqueGames.DKKMS
/-- The number of label pairs, represented by its unary length. -/
def gameFlatLabelWidth (z : List Bool) : List Bool :=
  List.replicate ((gameFieldSA (wirePairPrefix (wirePairPrefix z))).length *
    (gameFieldSB (wirePairPrefix (wirePairPrefix z))).length) false

/-- Pair the label-wirePair width with the flat address for division. -/
def gameFlatIndexArg (z : List Bool) : List Bool :=
  wirePair (gameFlatLabelWidth z) (wirePairSuffix z)

/-- The edge slot containing flat constraint address `k`. -/
def gameFlatEdgeIndex (z : List Bool) : List Bool :=
  List.replicate ((wirePairSuffix z).length / (gameFlatLabelWidth z).length) true

/-- The label-wirePair slot within that edge, obtained as the flat remainder. -/
noncomputable def gameFlatLabelIndex (z : List Bool) : List Bool :=
  (wirePairSuffix z).drop
    ((gameFlatEdgeIndex z).length * (gameFlatLabelWidth z).length)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem gameFlatLabelWidth_computableInPolyTime :
    ComputableInPolyTime gameFlatLabelWidth encBits encBits := by
  have hp := wirePairPrefix_computableInPolyTime
  have hs := wirePairSuffix_computableInPolyTime
  have hw := hp.comp hp
  have hbeforeA := hs.comp (hs.comp hw)
  have ha := length_bits.comp (hp.comp hbeforeA)
  have hb := length_bits.comp (hp.comp (hs.comp hbeforeA))
  apply ((bitsReplicate false).comp (unary_mul' ha hb)).of_enc_eq
  intro z
  simp only [gameFlatLabelWidth, gameFieldSA, gameFieldSB, Function.comp_apply]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem gameFlatEdgeIndex_computableInPolyTime :
    ComputableInPolyTime gameFlatEdgeIndex encBits encBits := by
  have hk := length_bits.comp wirePairSuffix_computableInPolyTime
  have hw := length_bits.comp gameFlatLabelWidth_computableInPolyTime
  apply ((bitsReplicate true).comp (unary_div.comp (hk.prod hw))).of_enc_eq
  intro z
  simp only [gameFlatEdgeIndex, Function.comp_apply]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem gameFlatLabelIndex_computableInPolyTime :
    ComputableInPolyTime gameFlatLabelIndex encBits encBits := by
  have hstart := unary_mul' (length_bits.comp gameFlatEdgeIndex_computableInPolyTime)
    (length_bits.comp gameFlatLabelWidth_computableInPolyTime)
  apply (ComputableInDegree.bitsDrop.computableInPolyTime.comp
    (wirePairSuffix_computableInPolyTime.prod hstart)).of_enc_eq
  intro z
  simp only [gameFlatLabelIndex, Function.comp_apply]

/-- Left endpoint of the edge index, divided by the right vertex count. -/
def gameFlatLeftVertex (z : List Bool) : List Bool :=
  List.replicate ((gameFlatEdgeIndex z).length /
    (gameFieldB (wirePairPrefix (wirePairPrefix z))).length) true

/-- Right endpoint, as the remainder of the edge index. -/
noncomputable def gameFlatRightVertex (z : List Bool) : List Bool :=
  (gameFlatEdgeIndex z).drop
    ((gameFlatLeftVertex z).length * (gameFieldB (wirePairPrefix (wirePairPrefix z))).length)

/-- Left label of the label-wirePair index. -/
noncomputable def gameFlatLeftLabel (z : List Bool) : List Bool :=
  List.replicate ((gameFlatLabelIndex z).length /
    (gameFieldSB (wirePairPrefix (wirePairPrefix z))).length) true

/-- Right label, as the remainder of the label-wirePair index. -/
noncomputable def gameFlatRightLabel (z : List Bool) : List Bool :=
  (gameFlatLabelIndex z).drop
    ((gameFlatLeftLabel z).length * (gameFieldSB (wirePairPrefix (wirePairPrefix z))).length)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem gameFlatVertexReaders_computableInPolyTime :
    ComputableInPolyTime gameFlatLeftVertex encBits encBits ∧
      ComputableInPolyTime gameFlatRightVertex encBits encBits := by
  have hp := wirePairPrefix_computableInPolyTime
  have hs := wirePairSuffix_computableInPolyTime
  have hwidth := length_bits.comp (hp.comp (hs.comp (hp.comp hp)))
  have hindex := gameFlatEdgeIndex_computableInPolyTime
  have hquot := unary_div.comp ((length_bits.comp hindex).prod hwidth)
  have hleft : ComputableInPolyTime gameFlatLeftVertex encBits encBits :=
    ((bitsReplicate true).comp hquot).of_enc_eq fun z => by
      simp only [gameFlatLeftVertex, gameFieldB, Function.comp_apply]
  refine ⟨hleft, ?_⟩
  have hstart := unary_mul' (length_bits.comp hleft) hwidth
  apply (ComputableInDegree.bitsDrop.computableInPolyTime.comp (hindex.prod hstart)).of_enc_eq
  intro z
  simp only [gameFlatRightVertex, gameFieldB, Function.comp_apply]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem gameFlatLabelReaders_computableInPolyTime :
    ComputableInPolyTime gameFlatLeftLabel encBits encBits ∧
      ComputableInPolyTime gameFlatRightLabel encBits encBits := by
  have hp := wirePairPrefix_computableInPolyTime
  have hs := wirePairSuffix_computableInPolyTime
  have hw := hp.comp hp
  have hwidth := length_bits.comp (hp.comp (hs.comp (hs.comp (hs.comp hw))))
  have hindex := gameFlatLabelIndex_computableInPolyTime
  have hquot := unary_div.comp ((length_bits.comp hindex).prod hwidth)
  have hleft : ComputableInPolyTime gameFlatLeftLabel encBits encBits :=
    ((bitsReplicate true).comp hquot).of_enc_eq fun z => by
      simp only [gameFlatLeftLabel, gameFieldSB, Function.comp_apply]
  refine ⟨hleft, ?_⟩
  have hstart := unary_mul' (length_bits.comp hleft) hwidth
  apply (ComputableInDegree.bitsDrop.computableInPolyTime.comp (hindex.prod hstart)).of_enc_eq
  intro z
  simp only [gameFlatRightLabel, gameFieldSB, Function.comp_apply]

/-- The edge-table suffix beginning at the selected edge slot. -/
noncomputable def gameFlatEdgeTail (z : List Bool) : List Bool :=
  (gameFieldEdges (wirePairPrefix (wirePairPrefix z))).drop (gameFlatEdgeIndex z).length

/-- The bit strings whose first bit is `true`. -/
noncomputable def gameHeadTrueLanguage : Set (List Bool) :=
  {tail | tail.head? = some true}

theorem gameHeadTrueLanguage_drop_iff (bits : List Bool) (i : ℕ) :
    bits.drop i ∈ gameHeadTrueLanguage ↔ UniqueGames.DKKMS.bitAt bits i = true := by
  simp [gameHeadTrueLanguage, UniqueGames.DKKMS.bitAt, List.getD]
  cases h : bits[i]? <;> simp

/-- The selected left-witness suffix at its row-major address. -/
noncomputable def gameFlatLeftTail (z : List Bool) : List Bool :=
  (gameWitnessLeft (wirePairPrefix z)).drop
    ((gameFlatLeftVertex z).length * (gameFieldSA (wirePairPrefix (wirePairPrefix z))).length +
      (gameFlatLeftLabel z).length)

/-- The selected right-witness suffix at its row-major address. -/
noncomputable def gameFlatRightTail (z : List Bool) : List Bool :=
  (gameWitnessRight (wirePairPrefix z)).drop
    ((gameFlatRightVertex z).length * (gameFieldSB (wirePairPrefix (wirePairPrefix z))).length +
      (gameFlatRightLabel z).length)

/-- The constraint-table suffix at the original flat address. -/
def gameFlatConstraintTail (z : List Bool) : List Bool :=
  (gameFieldConstraints (wirePairPrefix (wirePairPrefix z))).drop (wirePairSuffix z).length

/-- True incidence at the edge slot named by a flat constraint address. -/
noncomputable def gameFlatEdgeTrue : Set (List Bool) :=
  gameFlatEdgeTail ⁻¹' gameHeadTrueLanguage

/-- True selected left-label bit at that address. -/
noncomputable def gameFlatLeftTrue : Set (List Bool) :=
  gameFlatLeftTail ⁻¹' gameHeadTrueLanguage

/-- True selected right-label bit at that address. -/
noncomputable def gameFlatRightTrue : Set (List Bool) :=
  gameFlatRightTail ⁻¹' gameHeadTrueLanguage

/-- True allowed-wirePair bit at the original flat address. -/
noncomputable def gameFlatConstraintTrue : Set (List Bool) :=
  gameFlatConstraintTail ⁻¹' gameHeadTrueLanguage

/-- The local check at one flat address: if the selected question wirePair is an edge and the
labeling selects both labels of the slot, the label wirePair is allowed. -/
noncomputable def gameFlatLocalLanguage : Set (List Bool) :=
  gameFlatEdgeTrueᶜ ∪ gameFlatLeftTrueᶜ ∪
    gameFlatRightTrueᶜ ∪ gameFlatConstraintTrue


/-- The pairs `p = wirePair w y` such that every address of the constraint table of `w` passes the
local check `gameFlatLocalLanguage`. -/
noncomputable def gameFlatEdgeScanLanguage : Set (List Bool) :=
  {p | ∀ k < (gameFieldConstraints (wirePairPrefix p)).length,
    wirePair p (List.replicate k true) ∈ gameFlatLocalLanguage}

theorem gameFlatRemainder_eq (k width : ℕ) :
    k - (k / width) * width = k % width := by
  have h := Nat.mod_add_div k width
  rw [Nat.mul_comm (k / width) width]
  omega


theorem gameFlatEdgeIndex_length (w y : List Bool) (k : ℕ)
    (_hwidth : 0 < (gameFieldSA w).length * (gameFieldSB w).length) :
    (gameFlatEdgeIndex (wirePair (wirePair w y) (List.replicate k true))).length =
      k / ((gameFieldSA w).length * (gameFieldSB w).length) := by
  simp only [gameFlatEdgeIndex, gameFlatLabelWidth, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate]

theorem gameFlatLabelIndex_length (w y : List Bool) (k : ℕ)
    (hwidth : 0 < (gameFieldSA w).length * (gameFieldSB w).length) :
    (gameFlatLabelIndex (wirePair (wirePair w y) (List.replicate k true))).length =
      k % ((gameFieldSA w).length * (gameFieldSB w).length) := by
  simp only [gameFlatLabelIndex, wirePairSuffix_wirePair, List.length_drop,
    List.length_replicate]
  rw [gameFlatEdgeIndex_length w y k hwidth]
  simp only [gameFlatLabelWidth, wirePairPrefix_wirePair, List.length_replicate]
  exact gameFlatRemainder_eq k _

theorem gameFlatLeftVertex_length (w y : List Bool) (k : ℕ)
    (_hB : 0 < (gameFieldB w).length) :
    (gameFlatLeftVertex (wirePair (wirePair w y) (List.replicate k true))).length =
      (gameFlatEdgeIndex (wirePair (wirePair w y) (List.replicate k true))).length /
        (gameFieldB w).length := by
  simp only [gameFlatLeftVertex, wirePairPrefix_wirePair, List.length_replicate]

theorem gameFlatRightVertex_length (w y : List Bool) (k : ℕ)
    (hB : 0 < (gameFieldB w).length) :
    (gameFlatRightVertex (wirePair (wirePair w y) (List.replicate k true))).length =
      (gameFlatEdgeIndex (wirePair (wirePair w y) (List.replicate k true))).length %
        (gameFieldB w).length := by
  simp only [gameFlatRightVertex, List.length_drop,
    wirePairPrefix_wirePair]
  rw [gameFlatLeftVertex_length w y k hB]
  exact gameFlatRemainder_eq _ _

theorem gameFlatLeftLabel_length (w y : List Bool) (k : ℕ)
    (_hSB : 0 < (gameFieldSB w).length) :
    (gameFlatLeftLabel (wirePair (wirePair w y) (List.replicate k true))).length =
      (gameFlatLabelIndex (wirePair (wirePair w y) (List.replicate k true))).length /
        (gameFieldSB w).length := by
  simp only [gameFlatLeftLabel, wirePairPrefix_wirePair, List.length_replicate]

theorem gameFlatRightLabel_length (w y : List Bool) (k : ℕ)
    (hSB : 0 < (gameFieldSB w).length) :
    (gameFlatRightLabel (wirePair (wirePair w y) (List.replicate k true))).length =
      (gameFlatLabelIndex (wirePair (wirePair w y) (List.replicate k true))).length %
        (gameFieldSB w).length := by
  simp only [gameFlatRightLabel, List.length_drop,
    wirePairPrefix_wirePair]
  rw [gameFlatLeftLabel_length w y k hSB]
  exact gameFlatRemainder_eq _ _

theorem gameFlatEdgeTail_pair_iff (w y : List Bool) (k : ℕ)
    (hwidth : 0 < (gameFieldSA w).length * (gameFieldSB w).length) :
    gameFlatEdgeTail (wirePair (wirePair w y) (List.replicate k true)) ∈
      gameHeadTrueLanguage ↔
      UniqueGames.DKKMS.bitAt (gameFieldEdges w)
        (k / ((gameFieldSA w).length * (gameFieldSB w).length)) = true := by
  rw [gameFlatEdgeTail, wirePairPrefix_wirePair, wirePairPrefix_wirePair,
    gameHeadTrueLanguage_drop_iff,
    gameFlatEdgeIndex_length w y k hwidth]

theorem gameFlatLeftTail_pair_iff (w y : List Bool) (k : ℕ)
    (hwidth : 0 < (gameFieldSA w).length * (gameFieldSB w).length)
    (hB : 0 < (gameFieldB w).length)
    (hSB : 0 < (gameFieldSB w).length) :
    gameFlatLeftTail (wirePair (wirePair w y) (List.replicate k true)) ∈
      gameHeadTrueLanguage ↔
      UniqueGames.DKKMS.bitAt (gameWitnessLeft (wirePair w y))
        ((k / ((gameFieldSA w).length * (gameFieldSB w).length) /
              (gameFieldB w).length) * (gameFieldSA w).length +
          (k % ((gameFieldSA w).length * (gameFieldSB w).length) /
              (gameFieldSB w).length)) = true := by
  rw [gameFlatLeftTail, wirePairPrefix_wirePair, gameHeadTrueLanguage_drop_iff]
  rw [gameFlatLeftVertex_length w y k hB,
    gameFlatLeftLabel_length w y k hSB,
    gameFlatEdgeIndex_length w y k hwidth,
    gameFlatLabelIndex_length w y k hwidth]
  simp only [wirePairPrefix_wirePair]

theorem gameFlatRightTail_pair_iff (w y : List Bool) (k : ℕ)
    (hwidth : 0 < (gameFieldSA w).length * (gameFieldSB w).length)
    (hB : 0 < (gameFieldB w).length)
    (hSB : 0 < (gameFieldSB w).length) :
    gameFlatRightTail (wirePair (wirePair w y) (List.replicate k true)) ∈
      gameHeadTrueLanguage ↔
      UniqueGames.DKKMS.bitAt (gameWitnessRight (wirePair w y))
        ((k / ((gameFieldSA w).length * (gameFieldSB w).length) %
              (gameFieldB w).length) * (gameFieldSB w).length +
          (k % ((gameFieldSA w).length * (gameFieldSB w).length) %
              (gameFieldSB w).length)) = true := by
  rw [gameFlatRightTail, wirePairPrefix_wirePair, gameHeadTrueLanguage_drop_iff]
  rw [gameFlatRightVertex_length w y k hB,
    gameFlatRightLabel_length w y k hSB,
    gameFlatEdgeIndex_length w y k hwidth,
    gameFlatLabelIndex_length w y k hwidth]
  simp only [wirePairPrefix_wirePair]

theorem gameFlatConstraintTail_pair_iff (w y : List Bool) (k : ℕ) :
    gameFlatConstraintTail (wirePair (wirePair w y) (List.replicate k true)) ∈
      gameHeadTrueLanguage ↔ UniqueGames.DKKMS.bitAt (gameFieldConstraints w) k = true := by
  rw [gameFlatConstraintTail, wirePairPrefix_wirePair, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    gameHeadTrueLanguage_drop_iff, List.length_replicate]

theorem gameFlatBoolean_iff (A B C D : Set (List Bool)) (z : List Bool) :
    z ∈ Aᶜ ∪ Bᶜ ∪ Cᶜ ∪ D ↔
      (z ∈ A → z ∈ B → z ∈ C → z ∈ D) := by
  simp only [Set.mem_union, Set.mem_compl_iff]
  tauto

theorem gameFlatLocalLanguage_iff_atomic (z : List Bool) :
    z ∈ gameFlatLocalLanguage ↔
      (z ∈ gameFlatEdgeTrue → z ∈ gameFlatLeftTrue →
       z ∈ gameFlatRightTrue → z ∈ gameFlatConstraintTrue) := by
  exact gameFlatBoolean_iff _ _ _ _ z

theorem gameFlatLocalLanguage_pair_iff (w y : List Bool) (k : ℕ)
    (hwidth : 0 < (gameFieldSA w).length * (gameFieldSB w).length)
    (hB : 0 < (gameFieldB w).length)
    (hSB : 0 < (gameFieldSB w).length) :
    wirePair (wirePair w y) (List.replicate k true) ∈ gameFlatLocalLanguage ↔
      (UniqueGames.DKKMS.bitAt (gameFieldEdges w)
        (k / ((gameFieldSA w).length * (gameFieldSB w).length)) = true →
       UniqueGames.DKKMS.bitAt (gameWitnessLeft (wirePair w y))
        ((k / ((gameFieldSA w).length * (gameFieldSB w).length) /
              (gameFieldB w).length) * (gameFieldSA w).length +
          (k % ((gameFieldSA w).length * (gameFieldSB w).length) /
              (gameFieldSB w).length)) = true →
       UniqueGames.DKKMS.bitAt (gameWitnessRight (wirePair w y))
        ((k / ((gameFieldSA w).length * (gameFieldSB w).length) %
              (gameFieldB w).length) * (gameFieldSB w).length +
          (k % ((gameFieldSA w).length * (gameFieldSB w).length) %
              (gameFieldSB w).length)) = true →
       UniqueGames.DKKMS.bitAt (gameFieldConstraints w) k = true) := by
  rw [gameFlatLocalLanguage_iff_atomic]
  constructor
  · intro h he hl hr
    apply (gameFlatConstraintTail_pair_iff w y k).mp
    apply h
    · exact (gameFlatEdgeTail_pair_iff w y k hwidth).mpr he
    · exact (gameFlatLeftTail_pair_iff w y k hwidth hB hSB).mpr hl
    · exact (gameFlatRightTail_pair_iff w y k hwidth hB hSB).mpr hr
  · intro h he hl hr
    apply (gameFlatConstraintTail_pair_iff w y k).mpr
    apply h
    · exact (gameFlatEdgeTail_pair_iff w y k hwidth).mp he
    · exact (gameFlatLeftTail_pair_iff w y k hwidth hB hSB).mp hl
    · exact (gameFlatRightTail_pair_iff w y k hwidth hB hSB).mp hr


end
end PCP.Dinur
