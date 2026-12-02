import PCP.BGHSV04.Bundle.Physical.FieldDistance
import PCP.BGHSV04.Bundle.Physical.ECC
import PCP.BGHSV04.Bundle.Physical.ProofSplit
import PCP.BGHSV04.Robustness.TailDistance
import PCP.BGHSV04.Binary.MixedDistance

/-!
# Mixed-symbol distance transport for the physical bundled verifier

This file relates the whole-symbol physical field distance to the distance in the compatible mixed
alphabet used by the error-correcting-code (ECC) layer, and then to the binary distance after the
per-position Spielman encoding.  The query carrier is unchanged: only the answer representation is
converted from one `Fin (2^a)` symbol to an `a`-bit block inside the proof part.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.RobustLTC
open MixedQueryPCPVerifier

noncomputable section

/-- A nonempty symbol-valued accepting code gives a nonempty compatible code after the zero-input
symbol lift. -/
theorem zeroInputSymbolLift_acceptingCode_nonempty_of_symbol_code
    {Rand : Type*} [Fintype Rand]
    {proofLen answerBits queryCount : ℕ}
    (V : QueryPCPVerifier Unit proofLen answerBits queryCount Rand)
    (hbits : 2 ≤ 2 ^ answerBits) (R : Rand)
    (hC : ({w : Fin queryCount → Fin (2 ^ answerBits) |
      V.acceptLocal () R w}).Nonempty) :
    ({w : Fin queryCount → MixedQueryAnswer answerBits |
      (zeroInputSymbolLift V hbits).acceptLocal () R w}).Nonempty := by
  rcases hC with ⟨c, hc⟩
  refine ⟨fun j => Sum.inr (symbolBits (c j)), ?_⟩
  change
    (∀ j, mixedAnswerCompatible
      (symbolQueryTarget ((zeroInputQueryVerifier V).query () R j))
      (Sum.inr (symbolBits (c j)))) ∧
      V.acceptLocal () R
        (fun j => mixedSymbolAnswer hbits (Sum.inr (symbolBits (c j))))
  constructor
  · intro j
    have htarget :
        symbolQueryTarget ((zeroInputQueryVerifier V).query () R j) =
          Sum.inr (V.query () R j) := by
      change Fin.addCases Sum.inl Sum.inr
        (Fin.cast (Eq.symm (Nat.zero_add proofLen)) (V.query () R j)) =
        Sum.inr (V.query () R j)
      have hcast :
          Fin.cast (Eq.symm (Nat.zero_add proofLen)) (V.query () R j) =
            Fin.natAdd 0 (V.query () R j) := by
        apply Fin.ext
        simp
      calc
        Fin.addCases Sum.inl Sum.inr
              (Fin.cast (Eq.symm (Nat.zero_add proofLen)) (V.query () R j)) =
            Fin.addCases Sum.inl Sum.inr
              (Fin.natAdd 0 (V.query () R j)) := by rw [hcast]
        _ = Sum.inr (V.query () R j) := by
          exact Fin.addCases_right _
    rw [htarget]
    simp [mixedAnswerCompatible]
  · change V.acceptLocal () R (fun j => Fin.ofBits (symbolBits (c j)))
    have hbits' : (fun j => Fin.ofBits (symbolBits (c j))) = c := by
      funext j
      exact ofBits_symbolBits _
    rw [hbits']
    exact hc

/-- An accepting zero-input symbol word is automatically compatible with the mixed query tags. -/
theorem zeroInputSymbolLift_acceptLocal_queryCompatible
    {Rand : Type*} [Fintype Rand]
    {proofLen answerBits queryCount : ℕ}
    (V : QueryPCPVerifier Unit proofLen answerBits queryCount Rand)
    (hbits : 2 ≤ 2 ^ answerBits) (R : Rand)
    (w : Fin queryCount → MixedQueryAnswer answerBits)
    (hw : (zeroInputSymbolLift V hbits).acceptLocal () R w) :
    (zeroInputSymbolLift V hbits).queryCompatible () R w := by
  change
    (∀ j, mixedAnswerCompatible
      (symbolQueryTarget ((zeroInputQueryVerifier V).query () R j)) (w j)) ∧ _ at hw
  intro j
  have hcompat := hw.1 j
  have htarget :
      symbolQueryTarget ((zeroInputQueryVerifier V).query () R j) =
        Sum.inr (V.query () R j) := by
    change Fin.addCases Sum.inl Sum.inr
      (Fin.cast (Eq.symm (Nat.zero_add proofLen)) (V.query () R j)) =
      Sum.inr (V.query () R j)
    have hcast :
        Fin.cast (Eq.symm (Nat.zero_add proofLen)) (V.query () R j) =
          Fin.natAdd 0 (V.query () R j) := by
      apply Fin.ext
      simp
    calc
      Fin.addCases Sum.inl Sum.inr
            (Fin.cast (Eq.symm (Nat.zero_add proofLen)) (V.query () R j)) =
          Fin.addCases Sum.inl Sum.inr
            (Fin.natAdd 0 (V.query () R j)) := by rw [hcast]
      _ = Sum.inr (V.query () R j) := by
        exact Fin.addCases_right _
  rw [htarget] at hcompat
  have hMquery :
      (zeroInputSymbolLift V hbits).query () R j =
        Sum.inr (V.query () R j) := by
    change symbolQueryTarget ((zeroInputQueryVerifier V).query () R j) = _
    exact htarget
  rw [hMquery]
  cases hwj : w j with
  | inl b =>
      rw [hwj] at hcompat
      simp [mixedAnswerCompatible] at hcompat
  | inr bits =>
      exact ⟨bits, rfl⟩

/-- The physical bundled field distance survives the symbol-to-mixed transition used before the
per-position ECC factor. -/
theorem bundledPhysicalAlgebraicVerifier_fieldDistance_le_mixedLocalDistance_of_valid
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (π : Fin (bundledProofLength F (n + 1)) → Fin bundleBits → Bool)
    (decoded : bundledPhysicalAlgebraicQuerySlot F h →
      bundledProofAlphabet F l (n + 1))
    (hdecode : ∀ q, fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1))
      ((zeroInputQueryVerifier
        (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
          assignment constraint)).localView ()
          (Fin.append (fun i : Fin 0 => boolSymbol hbits (Fin.elim0 i))
            (fun i => Fin.ofBits (π i))) r
          (Fintype.equivFin (bundledPhysicalAlgebraicQuerySlot F h) q)) =
        some (decoded q))
    (hC : (bundledPhysicalAlgebraicBinaryAcceptingCode (bundleBits := bundleBits)
      pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r).Nonempty) :
    distanceToCode
        (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
        decoded ≤
      MixedQueryPCPVerifier.localDistToAccept
        (zeroInputSymbolLift
          (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
            assignment constraint) hbits)
        ()
        ((zeroInputSymbolLift
          (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
            assignment constraint) hbits).localView ()
          (fun i : Fin 0 => Fin.elim0 i) π r) r := by
  let V := bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
    constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let V₀ := zeroInputQueryVerifier V
  let M := zeroInputSymbolLift V hbits
  let empty : Fin 0 → Bool := fun i => Fin.elim0 i
  let answers : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) :=
    V₀.localView ()
      (Fin.append (fun i : Fin 0 => boolSymbol hbits (empty i))
        (fun i => Fin.ofBits (π i))) r
  have hCfin : ({w : Fin (bundledPhysicalAlgebraicQueryCount F h) →
      Fin (2 ^ bundleBits) | V.acceptLocal () r w}).Nonempty := by
    rcases hC with ⟨c, hc⟩
    let e := Fintype.equivFin (bundledPhysicalAlgebraicQuerySlot F h)
    refine ⟨fun j => c (e.symm j), ?_⟩
    change bundledPhysicalAlgebraicBinaryAccepts pivot assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r c at hc
    change bundledPhysicalAlgebraicBinaryAccepts pivot assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r
      (fun q => c (e.symm (e q)))
    simpa [e] using hc
  have hCmixPlain : ({w : Fin (bundledPhysicalAlgebraicQueryCount F h) →
      MixedQueryAnswer bundleBits | M.acceptLocal () r w}).Nonempty := by
    exact zeroInputSymbolLift_acceptingCode_nonempty_of_symbol_code V hbits r hCfin
  have hCmixCompat : ({w : Fin (bundledPhysicalAlgebraicQueryCount F h) →
      MixedQueryAnswer bundleBits |
        M.acceptLocal () r w ∧ M.queryCompatible () r w}).Nonempty := by
    rcases hCmixPlain with ⟨mixedWitness, hmixedWitness⟩
    exact ⟨mixedWitness, hmixedWitness,
      zeroInputSymbolLift_acceptLocal_queryCompatible V hbits r mixedWitness
        hmixedWitness⟩
  have hfield := bundledPhysicalAlgebraicVerifier_fieldDistance_le_localDistance_of_valid
    hcard direction pivot assignmentDegree constraintDegree nodes nextLayer
    edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint r answers decoded
    (by simpa [answers, V₀, V, empty] using hdecode) hC
  have hmix := symbolQueryLift_localDistToAccept_ge V₀ hbits () empty π r hCmixPlain
  have hmix' :
      distanceToCode
          {w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
            V.acceptLocal () r w} answers ≤
        distanceToCode
          {w : Fin (bundledPhysicalAlgebraicQueryCount F h) →
            MixedQueryAnswer bundleBits | M.acceptLocal () r w}
          (M.localView () empty π r) := by
    simpa [M, V₀, V, answers, empty, zeroInputSymbolLift,
      zeroInputQueryVerifier] using hmix
  have hmono :
      distanceToCode
          {w : Fin (bundledPhysicalAlgebraicQueryCount F h) →
            MixedQueryAnswer bundleBits | M.acceptLocal () r w} 
          (M.localView () empty π r) ≤
        distanceToCode
          {w : Fin (bundledPhysicalAlgebraicQueryCount F h) →
            MixedQueryAnswer bundleBits |
              M.acceptLocal () r w ∧ M.queryCompatible () r w}
          (M.localView () empty π r) := by
    refine distanceToCode_mono_of_subset ?_ hCmixCompat _
    intro w hw
    exact hw.1
  have hfield' :
      distanceToCode
          (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r) decoded ≤
        distanceToCode
          {w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
            V.acceptLocal () r w} answers := by
    simpa [V] using hfield
  calc
    distanceToCode
          (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r) decoded ≤
        distanceToCode
          {w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
            V.acceptLocal () r w} answers := hfield'
    _ ≤ MixedQueryPCPVerifier.localDistToAccept M ()
          (M.localView () empty π r) r := by
      calc
        distanceToCode
              {w : Fin (bundledPhysicalAlgebraicQueryCount F h) →
                Fin (2 ^ bundleBits) | V.acceptLocal () r w} answers ≤
            distanceToCode
              {w : Fin (bundledPhysicalAlgebraicQueryCount F h) →
                MixedQueryAnswer bundleBits | M.acceptLocal () r w}
              (M.localView () empty π r) := by
          exact hmix'
        _ ≤ distanceToCode
              {w : Fin (bundledPhysicalAlgebraicQueryCount F h) →
                MixedQueryAnswer bundleBits |
                  M.acceptLocal () r w ∧ M.queryCompatible () r w}
              (M.localView () empty π r) := hmono
        _ = MixedQueryPCPVerifier.localDistToAccept M ()
              (M.localView () empty π r) r := by rfl

/-- When the proof symbols are obtained by nearest-codeword decoding of a binary proof `z`, the
symbol-level local distance of `V` is at most the local distance to acceptance of the mixed lift
`zeroInputSymbolLift V hbits`.  This holds whether or not the decoded symbols are well formed. -/
theorem zeroInputSymbolLift_decodedLocalDistToAccept_ge_symbolLocalDistance
    {Rand : Type*} [Fintype Rand]
    {proofLen answerBits queryCount : ℕ}
    (V : QueryPCPVerifier Unit proofLen answerBits queryCount Rand)
    (hbits : 2 ≤ 2 ^ answerBits)
    (z : Fin (binaryProofLength answerBits proofLen) → Fin 2) (R : Rand)
    (hC : ({w : Fin queryCount → Fin (2 ^ answerBits) |
      V.acceptLocal () R w}).Nonempty) :
    distanceToCode
        {w : Fin queryCount → Fin (2 ^ answerBits) |
          V.acceptLocal () R w}
        (V.localView () (fun i =>
          Fin.ofBits (binaryDecodedProofNearest (zeroInputBinaryProof z) i)) R) ≤
      (zeroInputSymbolLift V hbits).localDistToAccept ()
        ((zeroInputSymbolLift V hbits).localView () (fun i : Fin 0 => Fin.elim0 i)
          (binaryDecodedProofNearest (zeroInputBinaryProof z)) R) R := by
  let V₀ := zeroInputQueryVerifier V
  let M := zeroInputSymbolLift V hbits
  let empty : Fin 0 → Bool := fun i => Fin.elim0 i
  let z₀ := zeroInputBinaryProof z
  let π := binaryDecodedProofNearest z₀
  have hCfin : ({w : Fin queryCount → Fin (2 ^ answerBits) |
      V₀.acceptLocal () R w}).Nonempty := by
    simpa [V₀, zeroInputQueryVerifier] using hC
  have hCmix : ({w : Fin queryCount → MixedQueryAnswer answerBits |
      M.acceptLocal () R w}).Nonempty := by
    exact zeroInputSymbolLift_acceptingCode_nonempty_of_symbol_code V hbits R hCfin
  have htransport := symbolQueryLift_localDistToAccept_ge V₀ hbits () empty π R hCmix
  have hview :
      V₀.localView ()
          (Fin.append (fun i : Fin 0 => boolSymbol hbits (empty i))
            (fun i => Fin.ofBits (π i))) R =
        V.localView () (fun i =>
          Fin.ofBits (binaryDecodedProofNearest (zeroInputBinaryProof z) i)) R := by
    funext j
    change
      (Fin.append (fun i : Fin 0 => boolSymbol hbits (empty i))
        (fun i => Fin.ofBits (π i)))
        (Fin.cast (Eq.symm (Nat.zero_add proofLen)) (V.query () R j)) =
      Fin.ofBits (binaryDecodedProofNearest (zeroInputBinaryProof z) (V.query () R j))
    have hcast (i : Fin proofLen) :
        Fin.cast (Eq.symm (Nat.zero_add proofLen)) i = Fin.natAdd 0 i := by
      apply Fin.ext
      simp
    rw [hcast]
    exact Fin.addCases_right _
  rw [hview] at htransport
  change
    distanceToCode
        {w : Fin queryCount → Fin (2 ^ answerBits) |
          V.acceptLocal () R w}
        (V.localView () (fun i =>
          Fin.ofBits (binaryDecodedProofNearest (zeroInputBinaryProof z) i)) R) ≤
      distanceToCode
        {w : Fin queryCount → MixedQueryAnswer answerBits |
          M.acceptLocal () R w}
        (M.localView () empty π R) at htransport
  have hCmixCompat : ({w : Fin queryCount → MixedQueryAnswer answerBits |
      M.acceptLocal () R w ∧ M.queryCompatible () R w}).Nonempty := by
    rcases hCmix with ⟨mixedWitness, hmixedWitness⟩
    exact ⟨mixedWitness, hmixedWitness,
      zeroInputSymbolLift_acceptLocal_queryCompatible V hbits R mixedWitness
        hmixedWitness⟩
  have hmono :
      distanceToCode
          {w : Fin queryCount → MixedQueryAnswer answerBits |
            M.acceptLocal () R w}
          (M.localView () empty π R) ≤
        distanceToCode
          {w : Fin queryCount → MixedQueryAnswer answerBits |
            M.acceptLocal () R w ∧ M.queryCompatible () R w}
          (M.localView () empty π R) := by
    refine distanceToCode_mono_of_subset ?_ hCmixCompat _
    intro w hw
    exact hw.1
  calc
    distanceToCode
        {w : Fin queryCount → Fin (2 ^ answerBits) |
          V.acceptLocal () R w}
        (V.localView () (fun i =>
          Fin.ofBits (binaryDecodedProofNearest (zeroInputBinaryProof z) i)) R) ≤
      distanceToCode
        {w : Fin queryCount → MixedQueryAnswer answerBits |
          M.acceptLocal () R w}
        (M.localView () empty π R) := htransport
    _ ≤ M.localDistToAccept () (M.localView () empty π R) R := by
      simpa [M, MixedQueryPCPVerifier.localDistToAccept] using hmono

/-- The physical field branch after the complete per-position Spielman ECC transport. -/
theorem bundledPhysicalAlgebraicVerifier_fieldDistance_le_binaryEccDistance_of_valid
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits) (hA : 0 < bundleBits)
    (hQ : 0 < bundledPhysicalAlgebraicQueryCount F h)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (z : Fin (binaryProofLength bundleBits (bundledProofLength F (n + 1))) → Fin 2)
    (decoded : bundledPhysicalAlgebraicQuerySlot F h →
      bundledProofAlphabet F l (n + 1))
    (hdecode : ∀ q, fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1))
      ((zeroInputQueryVerifier
        (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
          assignment constraint)).localView ()
          (Fin.append (fun i : Fin 0 => boolSymbol hbits (Fin.elim0 i))
            (fun i => Fin.ofBits
              (binaryDecodedProofNearest (zeroInputBinaryProof z) i))) r
          (Fintype.equivFin (bundledPhysicalAlgebraicQuerySlot F h) q)) =
        some (decoded q))
    (hC : (bundledPhysicalAlgebraicBinaryAcceptingCode (bundleBits := bundleBits)
      pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r).Nonempty) :
    spielmanRobustFactor bundleBits *
        distanceToCode
          (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
          decoded ≤
      zeroInputBinaryLocalDistToAccept
        (zeroInputSymbolLift
          (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
            assignment constraint) hbits)
        hA z r := by
  let V := bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
    constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let M := zeroInputSymbolLift V hbits
  let empty : Fin 0 → Bool := fun i => Fin.elim0 i
  let z₀ := zeroInputBinaryProof z
  let π := binaryDecodedProofNearest z₀
  have hfield := bundledPhysicalAlgebraicVerifier_fieldDistance_le_mixedLocalDistance_of_valid
    hcard hbits direction pivot assignmentDegree constraintDegree nodes nextLayer
    edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint r π decoded
    (by simpa [V, z₀, π, empty] using hdecode) hC
  have hinput : binaryExtractInput z₀ = empty := by
    funext i
    exact Fin.elim0 i
  have hview :
      M.localView () empty π r =
        binaryDecodedLocalViewNearest M hA () z₀ r := by
    rw [binaryDecodedLocalViewNearest_eq_localView_extracted M hA () z₀ r]
    rw [hinput]
  have hfactor := zeroInputBinaryLocalDistToAccept_ge_factor_mul_mixed
    M hA hQ z r
  have hscaled := mul_le_mul_of_nonneg_left hfield
    (spielmanRobustFactor_nonneg (a := bundleBits))
  calc
    spielmanRobustFactor bundleBits *
          distanceToCode
            (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r) decoded ≤
        spielmanRobustFactor bundleBits *
          MixedQueryPCPVerifier.localDistToAccept M ()
            (M.localView () empty π r) r := hscaled
    _ = spielmanRobustFactor bundleBits *
          MixedQueryPCPVerifier.localDistToAccept M ()
            (binaryDecodedLocalViewNearest M hA () z₀ r) r := by rw [hview]
    _ ≤ zeroInputBinaryLocalDistToAccept M hA z r := hfactor

/-- The valid-decoded physical branch mass survives the complete per-position ECC transport. -/
theorem bundledPhysicalAlgebraicVerifier_branchDistance_le_binaryEccDistance_of_valid
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits) (hA : 0 < bundleBits)
    (hQ : 0 < bundledPhysicalAlgebraicQueryCount F h)
    (hl : 0 < l)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (z : Fin (binaryProofLength bundleBits (bundledProofLength F (n + 1))) → Fin 2)
    (decoded : bundledPhysicalAlgebraicQuerySlot F h →
      bundledProofAlphabet F l (n + 1))
    (hdecode : ∀ q, fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1))
      ((zeroInputQueryVerifier
        (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
          assignment constraint)).localView ()
          (Fin.append (fun i : Fin 0 => boolSymbol hbits (Fin.elim0 i))
            (fun i => Fin.ofBits
              (binaryDecodedProofNearest (zeroInputBinaryProof z) i))) r
          (Fintype.equivFin (bundledPhysicalAlgebraicQuerySlot F h) q)) =
        some (decoded q))
    (hC : (bundledPhysicalAlgebraicBinaryAcceptingCode (bundleBits := bundleBits)
      pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r).Nonempty) :
    spielmanRobustFactor bundleBits *
          ((Fintype.card F : ℝ) *
              distanceToCode
                (bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
                  (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
                (fun t => decoded (Sum.inl t)) +
            (Fintype.card F : ℝ) *
              distanceToCode
                {view : edgeQuerySlot F l → F |
                  algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
                (fun q => decoded (Sum.inr (Sum.inl (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge q.1 q.2.2 q.2.1)))
                  (bundledPhysicalAlgebraicEdgeSlot nextLayer q.1 q.2.1)) +
            (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 *
              distanceToCode
                {view : zeroPropagationQueryIndex F h → F |
                  algebraicZeroPropagationAccepts constraintDegree nodes view}
                (bundledPhysicalAlgebraicZeroFieldProjection pivot r
                  (fun q => decoded (Sum.inr (Sum.inr (Sum.inl q))))) +
            (Fintype.card F : ℝ) *
              distanceToCode
                (bundledPhysicalAlgebraicIdentityAcceptingCode F (l := l) (n := n))
                (fun q => decoded (Sum.inr (Sum.inr (Sum.inr q))))) ≤
      (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
        zeroInputBinaryLocalDistToAccept
          (zeroInputSymbolLift
            (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
              assignment constraint) hbits)
          hA z r := by
  have hCfield :
      (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree constraintDegree nodes
        nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r).Nonempty := by
    rcases hC with ⟨c, hc⟩
    change bundledPhysicalAlgebraicBinaryAccepts pivot assignmentDegree constraintDegree nodes
      nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r c at hc
    rcases hc with ⟨bundleView, hdecodeC, hfield⟩
    exact ⟨bundleView, hfield⟩
  have hbranch := bundledPhysicalAlgebraicFieldDistance_ge_branch_sum
    hl pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r hCfield decoded
  have hECC := bundledPhysicalAlgebraicVerifier_fieldDistance_le_binaryEccDistance_of_valid
    hcard hbits hA hQ direction pivot assignmentDegree constraintDegree nodes nextLayer
    edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint r z decoded hdecode hC
  have hscaled := mul_le_mul_of_nonneg_left hbranch
    (spielmanRobustFactor_nonneg (a := bundleBits))
  have hcarrier := mul_le_mul_of_nonneg_left hECC
    (show (0 : ℝ) ≤
      (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) from Nat.cast_nonneg _)
  calc
    spielmanRobustFactor bundleBits *
          ((Fintype.card F : ℝ) *
              distanceToCode
                (bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
                  (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
                (fun t => decoded (Sum.inl t)) +
            (Fintype.card F : ℝ) *
              distanceToCode
                {view : edgeQuerySlot F l → F |
                  algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
                (fun q => decoded (Sum.inr (Sum.inl (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge q.1 q.2.2 q.2.1)))
                  (bundledPhysicalAlgebraicEdgeSlot nextLayer q.1 q.2.1)) +
            (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 *
              distanceToCode
                {view : zeroPropagationQueryIndex F h → F |
                  algebraicZeroPropagationAccepts constraintDegree nodes view}
                (bundledPhysicalAlgebraicZeroFieldProjection pivot r
                  (fun q => decoded (Sum.inr (Sum.inr (Sum.inl q))))) +
            (Fintype.card F : ℝ) *
              distanceToCode
                (bundledPhysicalAlgebraicIdentityAcceptingCode F (l := l) (n := n))
                (fun q => decoded (Sum.inr (Sum.inr (Sum.inr q))))) ≤
        spielmanRobustFactor bundleBits *
          ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
            distanceToCode
              (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree constraintDegree
                nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r) decoded) := hscaled
    _ = (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
          (spielmanRobustFactor bundleBits *
            distanceToCode
              (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree constraintDegree
                nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r) decoded) := by
      ring
    _ ≤ (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
          zeroInputBinaryLocalDistToAccept
            (zeroInputSymbolLift
              (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
                constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
                assignment constraint) hbits)
            hA z r := hcarrier

end

end
end PCP.BGHSV04
