import PCP.Dinur.GameMembership.Witness
import UniqueGames.DKKMS.WirePairReader

/-!
# Polynomial-time checks for the bundled-game codec

Syntactic checks, each decidable in polynomial time, that identify exact bundled-game encodings: the
nested-wirePair shape, unary size fields, table lengths matching the declared sizes, and a nonempty edge
table (`gameCanonicalLanguage`).
-/

namespace PCP.Dinur
section

open UniqueGames.DKKMS

/-- The first size field of the nested codec, the left question count `nA` (as a raw string). -/
def gameFieldA (w : List Bool) : List Bool := wirePairPrefix w
/-- The second size field, the right question count `nB`. -/
def gameFieldB (w : List Bool) : List Bool := wirePairPrefix (wirePairSuffix w)
/-- The third size field, the left answer-alphabet size `sA`. -/
def gameFieldSA (w : List Bool) : List Bool := wirePairPrefix (wirePairSuffix (wirePairSuffix w))
/-- The fourth size field, the right answer-alphabet size `sB`. -/
def gameFieldSB (w : List Bool) : List Bool :=
  wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix w)))

/-- A string is unary precisely when every bit is `true`. -/
noncomputable def unaryFieldLanguage : Set (List Bool) :=
  {s | s = List.replicate s.length true}

/-- The four declared game sizes are all canonically written in unary. -/
noncomputable def gameUnaryFieldsLanguage : Set (List Bool) :=
  (gameFieldA ⁻¹' unaryFieldLanguage) ∩
    (gameFieldB ⁻¹' unaryFieldLanguage) ∩
    (gameFieldSA ⁻¹' unaryFieldLanguage) ∩
    (gameFieldSB ⁻¹' unaryFieldLanguage)

/-- The raw wirePair containing the two dense bit tables. -/
def gameFieldTables (w : List Bool) : List Bool :=
  wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix w)))

/-- The raw edge table. -/
def gameFieldEdges (w : List Bool) : List Bool := wirePairPrefix (gameFieldTables w)
/-- The raw constraint table. -/
def gameFieldConstraints (w : List Bool) : List Bool := wirePairSuffix (gameFieldTables w)

/-- Expected edge-table length, materialized as unary marks. -/
def gameEdgeLengthRuler (w : List Bool) : List Bool :=
  List.replicate ((gameFieldA w).length * (gameFieldB w).length) true

/-- Expected constraint-table length, materialized as unary marks. -/
def gameConstraintLengthRuler (w : List Bool) : List Bool :=
  List.replicate
    ((gameFieldEdges w).length *
      ((gameFieldSA w).length * (gameFieldSB w).length)) true

/-- Both dense tables have exactly the lengths declared by the four sizes. -/
noncomputable def gameTableLengthsLanguage : Set (List Bool) :=
  {w | List.replicate (gameFieldEdges w).length true = gameEdgeLengthRuler w} ∩
    {w | List.replicate (gameFieldConstraints w).length true = gameConstraintLengthRuler w}

/-- Rebuild the exact five-wirePair codec from its six raw projections. -/
def gameReassembled (w : List Bool) : List Bool :=
  wirePair (gameFieldA w)
    (wirePair (gameFieldB w)
      (wirePair (gameFieldSA w)
        (wirePair (gameFieldSB w)
          (wirePair (gameFieldEdges w) (gameFieldConstraints w)))))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem gameReassembled_computableInPolyTime :
    ComputableInPolyTime gameReassembled encBits encBits := by
  let pack := fun {f g : List Bool → List Bool}
      (hf : ComputableInPolyTime f encBits encBits)
      (hg : ComputableInPolyTime g encBits encBits) =>
    wirePair_computableInPolyTime.comp (hf.prod hg)
  have hprefix := wirePairPrefix_computableInPolyTime
  have hsuffix := wirePairSuffix_computableInPolyTime
  have htwo := hsuffix.comp hsuffix
  have hthree := hsuffix.comp htwo
  have htables := hsuffix.comp hthree
  exact pack hprefix (pack (hprefix.comp hsuffix) (pack (hprefix.comp htwo)
    (pack (hprefix.comp hthree) (pack (hprefix.comp htables) (hsuffix.comp htables)))))

/-- Exact nested-wirePair shape, checked against the entire input. -/
noncomputable def gamePairShapeLanguage : Set (List Bool) :=
  {w | w = gameReassembled w}

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- Frontier decides the exact framing check by comparing the input with its reconstructed word. -/
theorem gamePairShape_computableInPolyTime :
    ComputableInPolyTime (fun w => decide (w = gameReassembled w)) encBits encBool :=
  decide_eq' id' gameReassembled_computableInPolyTime

/-- Read one edge incidence bit at the unary index paired with the input. -/
def gameEdgeAtFlag (z : List Bool) : List Bool :=
  if UniqueGames.DKKMS.bitAt (gameFieldEdges (wirePairPrefix z)) (wirePairSuffix z).length then
    [false]
  else []

/-- The pairs `(w, i)` (with `i` in unary) such that bit `i` of the edge table of `w` is
`true`. -/
noncomputable def gameEdgeAtLanguage : Set (List Bool) :=
  {z | gameEdgeAtFlag z = [false]}

/-- The edge table has at least one true bit. -/
noncomputable def gameNonemptyEdgeLanguage : Set (List Bool) :=
  {w | ∃ i < (gameFieldEdges w).length,
    wirePair w (List.replicate i true) ∈ gameEdgeAtLanguage}

theorem gameEdgeAtFlag_pair_iff (w : List Bool) (i : ℕ) :
    gameEdgeAtFlag (wirePair w (List.replicate i true)) = [false] ↔
      UniqueGames.DKKMS.bitAt (gameFieldEdges w) i = true := by
  simp only [gameEdgeAtFlag, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]
  cases UniqueGames.DKKMS.bitAt (gameFieldEdges w) i <;> simp

theorem gameNonemptyEdgeLanguage_iff (w : List Bool) :
    w ∈ gameNonemptyEdgeLanguage ↔
      ∃ i < (gameFieldEdges w).length,
        UniqueGames.DKKMS.bitAt (gameFieldEdges w) i = true := by
  simp only [gameNonemptyEdgeLanguage, Set.mem_ofPred_eq, gameEdgeAtLanguage,
    gameEdgeAtFlag_pair_iff]

/-- All syntactic checks needed to identify an exact bundled-game encoding. -/
noncomputable def gameCanonicalLanguage : Set (List Bool) :=
  gamePairShapeLanguage ∩ gameUnaryFieldsLanguage ∩
    gameTableLengthsLanguage ∩ gameNonemptyEdgeLanguage

/-- The syntactic checks on the native bundled-game wire format. -/
def gameCanonicalCheck (w : List Bool) : Bool :=
  decide (w = gameReassembled w) &&
    (decide (gameFieldA w = List.replicate (gameFieldA w).length true) &&
      decide (gameFieldB w = List.replicate (gameFieldB w).length true) &&
      decide (gameFieldSA w = List.replicate (gameFieldSA w).length true) &&
      decide (gameFieldSB w = List.replicate (gameFieldSB w).length true)) &&
    (decide ((gameFieldEdges w).length = (gameFieldA w).length * (gameFieldB w).length) &&
      decide ((gameFieldConstraints w).length =
        (gameFieldEdges w).length * ((gameFieldSA w).length * (gameFieldSB w).length))) &&
    !decide (gameFieldEdges w = List.replicate (gameFieldEdges w).length false)

theorem gameCanonicalCheck_eq_true (w : List Bool) :
    gameCanonicalCheck w = true ↔ w ∈ gameCanonicalLanguage := by
  have hedge : (gameFieldEdges w ≠ List.replicate (gameFieldEdges w).length false) ↔
      w ∈ gameNonemptyEdgeLanguage := by
    change (¬ gameFieldEdges w = List.replicate (gameFieldEdges w).length false) ↔ _
    rw [gameNonemptyEdgeLanguage_iff, List.eq_replicate_length]
    push Not
    simp only [List.mem_iff_getElem, UniqueGames.DKKMS.bitAt]
    constructor
    · rintro ⟨b, ⟨i, hi, rfl⟩, hb⟩
      exact ⟨i, hi, by simpa [List.getD, List.getElem?_eq_getElem hi] using hb⟩
    · rintro ⟨i, hi, hb⟩
      exact ⟨_, ⟨i, hi, rfl⟩, by simpa [List.getD, List.getElem?_eq_getElem hi] using hb⟩
  simp only [gameCanonicalCheck, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, hedge, gameCanonicalLanguage, gamePairShapeLanguage,
    gameUnaryFieldsLanguage, unaryFieldLanguage, gameTableLengthsLanguage,
    gameEdgeLengthRuler, gameConstraintLengthRuler, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_preimage, List.replicate_inj, or_true, and_true, and_assoc]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem gameCanonicalCheck_computableInPolyTime :
    ComputableInPolyTime gameCanonicalCheck encBits encBool := by
  have hprefix := wirePairPrefix_computableInPolyTime
  have hsuffix := wirePairSuffix_computableInPolyTime
  have htwo := hsuffix.comp hsuffix
  have hthree := hsuffix.comp htwo
  have htables := hsuffix.comp hthree
  have ha : ComputableInPolyTime gameFieldA encBits encBits := hprefix
  have hb : ComputableInPolyTime gameFieldB encBits encBits := hprefix.comp hsuffix
  have hsa : ComputableInPolyTime gameFieldSA encBits encBits := hprefix.comp htwo
  have hsb : ComputableInPolyTime gameFieldSB encBits encBits := hprefix.comp hthree
  have he : ComputableInPolyTime gameFieldEdges encBits encBits := hprefix.comp htables
  have hc : ComputableInPolyTime gameFieldConstraints encBits encBits := hsuffix.comp htables
  have hunary {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits) :=
    decide_eq' hf ((bitsReplicate true).comp (length_bits.comp hf))
  have hand {f g : List Bool → Bool} (hf : ComputableInPolyTime f encBits encBool)
      (hg : ComputableInPolyTime g encBits encBool) :
      ComputableInPolyTime (fun w => f w && g w) encBits encBool :=
    bool_and.comp (hf.prod hg)
  have hsize := hand (decide_eq' (length_bits.comp he)
    (unary_mul' (length_bits.comp ha) (length_bits.comp hb)))
    (decide_eq' (length_bits.comp hc) (unary_mul' (length_bits.comp he)
      (unary_mul' (length_bits.comp hsa) (length_bits.comp hsb))))
  have hnonempty := bool_not.comp
    (decide_eq' he ((bitsReplicate false).comp (length_bits.comp he)))
  exact hand (hand (hand gamePairShape_computableInPolyTime
    (hand (hand (hand (hunary ha) (hunary hb)) (hunary hsa)) (hunary hsb))) hsize) hnonempty

end
end PCP.Dinur
