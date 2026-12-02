import PCP.BGHSV04.General.LowDegree.Branch

/-!
# Binary local distance dominates decoded field distance for the general-`m` verifier

The robustness claims of §8.1 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan are statements about
field-valued polynomial tables, while the verifier reads binary encodings of field symbols.  For
`m = 1`, `bundledPhysicalAlgebraicVerifier_fieldDistance_le_localDistance_of_valid` shows that
when every symbol read decodes, the verifier's binary local distance to acceptance is at least
the decoded field distance to the field accepting code.  This file proves the same for
`bundledPhysicalGeneralVerifier`, whose queries are the slots `bundledPhysicalGeneralQuerySlot`
of the two test lines.

The argument is the same: `fieldSymbolEncode` is injective, so on decodable symbols a symbol
mismatch is a binary mismatch and conversely; and the verifier numbers its queries through an
`Equiv` with `Fin`, so reindexing preserves `distanceToCode` exactly.  The main results are
`bundledPhysicalGeneralVerifier_fieldDistance_le_localDistance_of_valid` (pointwise) and
`bundledPhysicalGeneralVerifier_binaryDistanceMass_ge_of_valid` (averaged).
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC
open PCP.RobustLTC.Proximity

noncomputable section

/-- The binary local views accepted by `bundledPhysicalGeneralBinaryAccepts` at the random choice
`r`: those whose symbols decode to an accepted field-valued view of the two test lines. -/
def bundledPhysicalGeneralBinaryAcceptingCode
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (pivot : Y → Fin (n + 1))
    (shiftHeight assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot) :
    Set (bundledPhysicalGeneralQuerySlot F h → Fin (2 ^ bundleBits)) :=
  {answers | bundledPhysicalGeneralBinaryAccepts pivot shiftHeight assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r answers}

/-- The binary accepting code is nonempty: encoding an accepted field-valued view symbol by symbol
gives an accepted binary view. -/
theorem bundledPhysicalGeneralBinaryAcceptingCode_nonempty
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (pivot : Y → Fin (n + 1))
    (shiftHeight assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot) :
    (bundledPhysicalGeneralBinaryAcceptingCode (bundleBits := bundleBits) pivot
      shiftHeight assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r).Nonempty := by
  obtain ⟨fieldView, hfield⟩ :=
    bundledPhysicalGeneralFieldAcceptingCode_nonempty pivot shiftHeight assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r
  refine ⟨fun q => fieldSymbolEncode hcard (fieldView q), ?_⟩
  change bundledPhysicalGeneralBinaryAccepts pivot shiftHeight assignmentDegree
    constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r _
  refine ⟨fieldView, ?_, hfield⟩
  intro q
  exact fieldSymbolDecode_encode hcard (fieldView q)

set_option maxHeartbeats 1200000 in
/-- If every binary answer decodes (`answers q` decodes to `decoded q`) and the binary accepting
code is nonempty, then the distance of `decoded` to the field accepting code is at most the
distance of `answers` to the binary accepting code. -/
theorem bundledPhysicalGeneralBinaryDistance_ge_fieldDistance_of_valid
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (pivot : Y → Fin (n + 1))
    (shiftHeight assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (answers : bundledPhysicalGeneralQuerySlot F h → Fin (2 ^ bundleBits))
    (decoded : bundledPhysicalGeneralQuerySlot F h →
      bundledProofAlphabet F l (n + 1))
    (hdecode : ∀ q, fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1))
      (answers q) = some (decoded q))
    (hC : (bundledPhysicalGeneralBinaryAcceptingCode (bundleBits := bundleBits)
      pivot shiftHeight assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r).Nonempty) :
    distanceToCode
        (bundledPhysicalGeneralFieldAcceptingCode pivot shiftHeight assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
        decoded ≤
      distanceToCode
        (bundledPhysicalGeneralBinaryAcceptingCode (bundleBits := bundleBits) pivot
          shiftHeight assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge
          edgeRule₀ edgeRule₁ r)
        answers := by
  classical
  obtain ⟨c, hc, hmin⟩ := exists_closest_word
    (C := bundledPhysicalGeneralBinaryAcceptingCode (bundleBits := bundleBits)
      pivot shiftHeight assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r)
    (r := answers) hC
  change bundledPhysicalGeneralBinaryAccepts pivot shiftHeight assignmentDegree
    constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r c at hc
  rcases hc with ⟨bundleView, hcdecode, hfield⟩
  have hfield' : bundleView ∈
      bundledPhysicalGeneralFieldAcceptingCode pivot shiftHeight assignmentDegree
        constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r := hfield
  have hfield_le := distanceToCode_le
    (C := bundledPhysicalGeneralFieldAcceptingCode pivot shiftHeight assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
    (r := decoded)
    (c := bundleView) hfield'
  have hview_encode :
      (fun q => fieldSymbolEncode hcard (decoded q)) = answers := by
    funext q
    exact fieldSymbolEncode_decode_of_some hcard (hdecode q)
  have hc_encode :
      (fun q => fieldSymbolEncode hcard (bundleView q)) = c := by
    funext q
    exact fieldSymbolEncode_decode_of_some hcard (hcdecode q)
  have hham :
      hammingDistance decoded bundleView = hammingDistance answers c := by
    unfold hammingDistance
    apply congrArg Finset.card
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← congrFun hview_encode q, ← congrFun hc_encode q]
    exact (fieldSymbolEncode_injective hcard).ne_iff.symm
  rw [hmin]
  exact hfield_le.trans (by
    unfold relativeDistance
    rw [hham])

set_option maxHeartbeats 1200000 in
/-- Reindexing the general-`m` binary accepting code along the verifier's enumeration of its query
slots by `Fin` preserves the local distance exactly. -/
theorem bundledPhysicalGeneralBinaryAcceptingCode_fin_reindex
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (pivot : Y → Fin (n + 1))
    (shiftHeight assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (hC : (bundledPhysicalGeneralBinaryAcceptingCode (bundleBits := bundleBits)
      pivot shiftHeight assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r).Nonempty)
    (x : Fin (bundledPhysicalGeneralQueryCount F h) → Fin (2 ^ bundleBits)) :
    distanceToCode
        {y : Fin (bundledPhysicalGeneralQueryCount F h) → Fin (2 ^ bundleBits) |
          (fun q => y (Fintype.equivFin
            (bundledPhysicalGeneralQuerySlot F h) q)) ∈
            bundledPhysicalGeneralBinaryAcceptingCode (bundleBits := bundleBits)
              pivot shiftHeight assignmentDegree constraintDegree nodes nextLayer edgeFlag
              edgeNudge edgeRule₀ edgeRule₁ r}
        x =
      distanceToCode
        (bundledPhysicalGeneralBinaryAcceptingCode (bundleBits := bundleBits)
          pivot shiftHeight assignmentDegree constraintDegree nodes nextLayer edgeFlag
          edgeNudge edgeRule₀ edgeRule₁ r)
        (fun q => x (Fintype.equivFin (bundledPhysicalGeneralQuerySlot F h) q)) := by
  let e : Fin (bundledPhysicalGeneralQueryCount F h) ≃
      bundledPhysicalGeneralQuerySlot F h :=
    (Fintype.equivFin (bundledPhysicalGeneralQuerySlot F h)).symm
  have hreindex (y : Fin (bundledPhysicalGeneralQueryCount F h) →
      Fin (2 ^ bundleBits)) :
      PCP.RobustLTC.MProduct.reindexWord e y =
        (fun q => y (Fintype.equivFin (bundledPhysicalGeneralQuerySlot F h) q)) := by
    funext q
    simp [PCP.RobustLTC.MProduct.reindexWord, e]
  have hcode :
      {y : Fin (bundledPhysicalGeneralQueryCount F h) → Fin (2 ^ bundleBits) |
        PCP.RobustLTC.MProduct.reindexWord e y ∈
          bundledPhysicalGeneralBinaryAcceptingCode (bundleBits := bundleBits)
            pivot shiftHeight assignmentDegree constraintDegree nodes nextLayer edgeFlag
            edgeNudge edgeRule₀ edgeRule₁ r} =
        {y : Fin (bundledPhysicalGeneralQueryCount F h) → Fin (2 ^ bundleBits) |
          (fun q => y (Fintype.equivFin
            (bundledPhysicalGeneralQuerySlot F h) q)) ∈
            bundledPhysicalGeneralBinaryAcceptingCode (bundleBits := bundleBits)
              pivot shiftHeight assignmentDegree constraintDegree nodes nextLayer edgeFlag
              edgeNudge edgeRule₀ edgeRule₁ r} := by
    ext y
    change
      (PCP.RobustLTC.MProduct.reindexWord e y ∈
        bundledPhysicalGeneralBinaryAcceptingCode (bundleBits := bundleBits)
          pivot shiftHeight assignmentDegree constraintDegree nodes nextLayer edgeFlag
          edgeNudge edgeRule₀ edgeRule₁ r) ↔
      ((fun q => y (Fintype.equivFin
        (bundledPhysicalGeneralQuerySlot F h) q)) ∈
        bundledPhysicalGeneralBinaryAcceptingCode (bundleBits := bundleBits)
          pivot shiftHeight assignmentDegree constraintDegree nodes nextLayer edgeFlag
          edgeNudge edgeRule₀ edgeRule₁ r)
    rw [hreindex y]
  have hgen := PCP.RobustLTC.MProduct.distanceToCode_reindex_eq e
    (bundledPhysicalGeneralBinaryAcceptingCode (bundleBits := bundleBits)
      pivot shiftHeight assignmentDegree constraintDegree nodes nextLayer edgeFlag
      edgeNudge edgeRule₀ edgeRule₁ r)
    hC x
  rw [hcode, hreindex x] at hgen
  exact hgen

set_option maxHeartbeats 1200000 in
/-- **Binary local distance dominates decoded field distance.**

For answers of `bundledPhysicalGeneralVerifier` (indexed by `Fin`) that all decode, the distance of
the decoded field view to the field accepting code is at most the verifier's local distance to
acceptance. -/
theorem bundledPhysicalGeneralVerifier_fieldDistance_le_localDistance_of_valid
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (shiftHeight assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (r : GeneralTestRandom F Y l n h pivot)
    (answers : Fin (bundledPhysicalGeneralQueryCount F h) → Fin (2 ^ bundleBits))
    (decoded : bundledPhysicalGeneralQuerySlot F h →
      bundledProofAlphabet F l (n + 1))
    (hdecode : ∀ q, fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1))
      (answers (Fintype.equivFin (bundledPhysicalGeneralQuerySlot F h) q)) =
        some (decoded q))
    (hC : (bundledPhysicalGeneralBinaryAcceptingCode (bundleBits := bundleBits)
      pivot shiftHeight assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r.1).Nonempty) :
    distanceToCode
        (bundledPhysicalGeneralFieldAcceptingCode pivot shiftHeight assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r.1)
        decoded ≤
      distanceToCode
        {w : Fin (bundledPhysicalGeneralQueryCount F h) → Fin (2 ^ bundleBits) |
          (bundledPhysicalGeneralVerifier hcard shiftHeight direction pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
            assignment constraint).acceptLocal () r w}
        answers := by
  let C := bundledPhysicalGeneralBinaryAcceptingCode (bundleBits := bundleBits)
    pivot shiftHeight assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge
    edgeRule₀ edgeRule₁ r.1
  have hphys := bundledPhysicalGeneralBinaryDistance_ge_fieldDistance_of_valid
    hcard pivot shiftHeight assignmentDegree constraintDegree nodes nextLayer edgeFlag
    edgeNudge edgeRule₀ edgeRule₁ r.1
    (fun q => answers (Fintype.equivFin (bundledPhysicalGeneralQuerySlot F h) q))
    decoded hdecode hC
  have hreindex := bundledPhysicalGeneralBinaryAcceptingCode_fin_reindex
    pivot shiftHeight assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge
    edgeRule₀ edgeRule₁ r.1 hC answers
  have hcode :
      {w : Fin (bundledPhysicalGeneralQueryCount F h) → Fin (2 ^ bundleBits) |
          (bundledPhysicalGeneralVerifier hcard shiftHeight direction pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
            assignment constraint).acceptLocal () r w} =
        {w : Fin (bundledPhysicalGeneralQueryCount F h) → Fin (2 ^ bundleBits) |
          (fun q => w (Fintype.equivFin
            (bundledPhysicalGeneralQuerySlot F h) q)) ∈ C} := by
    ext w
    change bundledPhysicalGeneralBinaryAccepts pivot shiftHeight assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r.1
      (fun q => w (Fintype.equivFin (bundledPhysicalGeneralQuerySlot F h) q)) ↔
      (fun q => w (Fintype.equivFin (bundledPhysicalGeneralQuerySlot F h) q)) ∈ C
    rfl
  calc
    distanceToCode
          (bundledPhysicalGeneralFieldAcceptingCode pivot shiftHeight assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r.1)
          decoded ≤
        distanceToCode C
          (fun q => answers (Fintype.equivFin
            (bundledPhysicalGeneralQuerySlot F h) q)) := hphys
    _ = distanceToCode
          {w : Fin (bundledPhysicalGeneralQueryCount F h) → Fin (2 ^ bundleBits) |
            (fun q => w (Fintype.equivFin
              (bundledPhysicalGeneralQuerySlot F h) q)) ∈ C} answers :=
      hreindex.symm
    _ = distanceToCode
          {w : Fin (bundledPhysicalGeneralQueryCount F h) → Fin (2 ^ bundleBits) |
            (bundledPhysicalGeneralVerifier hcard shiftHeight direction pivot assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
              assignment constraint).acceptLocal () r w} answers := by
      rw [hcode]

set_option maxHeartbeats 2400000 in
/-- **Averaged field-to-binary distance transfer.**

If every symbol of a binary proof decodes to one global oracle `decodedOracle`, then any lower
bound `fieldMass` on the scaled average field distance of `decodedOracle` to the field accepting
code is also a lower bound on the scaled average local binary distance of
`bundledPhysicalGeneralVerifier` on that proof. -/
theorem bundledPhysicalGeneralVerifier_binaryDistanceMass_ge_of_valid
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l n h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (shiftHeight assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (proof : Fin (bundledProofLength F (n + 1)) → Fin (2 ^ bundleBits))
    (decodedOracle : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1))
    (hdecode : ∀ x,
      fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1))
          (proof (bundledProofPosition x)) = some (decodedOracle x))
    (fieldMass : ℝ)
    (hfieldMass : fieldMass ≤
      (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
        Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
          distanceToCode
            (bundledPhysicalGeneralFieldAcceptingCode pivot shiftHeight assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
            (fun q => decodedOracle
              (bundledPhysicalGeneralPoint direction pivot nodes R.1 R.2 q)))) :
    fieldMass ≤
      (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
        Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
          distanceToCode
            {w : Fin (bundledPhysicalGeneralQueryCount F h) → Fin (2 ^ bundleBits) |
              (bundledPhysicalGeneralVerifier hcard shiftHeight direction pivot assignmentDegree
                constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
                assignment constraint).acceptLocal () R w}
            ((bundledPhysicalGeneralVerifier hcard shiftHeight direction pivot assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
              assignment constraint).localView () proof R)) := by
  have hpoint (R : GeneralTestRandom F Y l n h pivot) :
      distanceToCode
          (bundledPhysicalGeneralFieldAcceptingCode pivot shiftHeight assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
          (fun q => decodedOracle
            (bundledPhysicalGeneralPoint direction pivot nodes R.1 R.2 q)) ≤
        distanceToCode
          {w : Fin (bundledPhysicalGeneralQueryCount F h) → Fin (2 ^ bundleBits) |
            (bundledPhysicalGeneralVerifier hcard shiftHeight direction pivot assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
              assignment constraint).acceptLocal () R w}
          ((bundledPhysicalGeneralVerifier hcard shiftHeight direction pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
            assignment constraint).localView () proof R) := by
    apply bundledPhysicalGeneralVerifier_fieldDistance_le_localDistance_of_valid hcard direction
      pivot shiftHeight assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ assignment constraint R
    · intro q
      simpa [PCP.QueryPCPVerifier.localView, bundledPhysicalGeneralVerifier,
        bundledPhysicalGeneralQueryPosition] using
        hdecode (bundledPhysicalGeneralPoint direction pivot nodes R.1 R.2 q)
    · exact bundledPhysicalGeneralBinaryAcceptingCode_nonempty hcard pivot shiftHeight
        assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀
        edgeRule₁ R.1
  have havg := Probability.avg_le_avg hpoint
  exact hfieldMass.trans (mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg _))

end

end
end PCP.BGHSV04
