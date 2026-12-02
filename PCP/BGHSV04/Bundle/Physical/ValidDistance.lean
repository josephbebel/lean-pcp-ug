import PCP.BGHSV04.Bundle.Physical.Readback
import PCP.BGHSV04.Bundle.Physical.MixedDistance
import PCP.BGHSV04.Bundle.Physical.MalformedAverage
import PCP.BGHSV04.LowDegree.FarAlternative
import PCP.BGHSV04.Common.Identity.Alternative
import PCP.BGHSV04.Common.Edge.CorrectedIdentity
import PCP.BGHSV04.Common.Edge.SelectedLayer
import PCP.BGHSV04.Robustness.ComponentDistance

/-!
# Global valid-symbol transport for the bundled physical verifier

The per-sample ECC bound of `PCP.BGHSV04.Bundle.Physical.MixedDistance` takes a decoded local
view.  This file obtains that view from the global nearest-decoded bundled proof table, with the
physical point as the only reindexing.  It then proves, for a proof whose symbols all decode to the
bundled oracle of some assignment and constraint tables, average lower bounds on the four branch
distances (Low-Degree, Edge, Zero-Propagation, Identity) in the cases of the soundness analysis of
§8.3 (the Identity, Edge and Zero-Propagation cases are Claims 8.2, 8.3 and 8.4), both on the
logical carriers and per component, and combines them into case analyses on the total branch mass
(`bundledPhysicalAlgebraicVerifier_branchMass_avg_ge_of_corrected_alternatives` and
`bundledPhysicalAlgebraicVerifier_componentBranchMass_avg_ge_of_corrected_alternatives`).  The
last theorem splits an arbitrary proof into a malformed case and this valid case.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.RobustLTC

noncomputable section

/-- A globally decodable nearest-decoded proof table feeds the physical field-distance ECC bound. -/
theorem bundledPhysicalAlgebraicVerifier_fieldDistance_le_binaryEccDistance_of_global_decode
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits) (hA : 0 < bundleBits)
    (hQ : 0 < bundledPhysicalAlgebraicQueryCount F h)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (z : Fin (binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1)
    (hdecodeAt : ∀ x,
      fieldSymbolDecode (F := bundledProofAlphabet F l 1)
        (Fin.ofBits (binaryDecodedProofNearest (zeroInputBinaryProof z)
          (bundledProofPosition x))) = some (decodedAt x))
    (hC : (bundledPhysicalAlgebraicBinaryAcceptingCode (bundleBits := bundleBits)
      pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r).Nonempty) :
    spielmanRobustFactor bundleBits *
        distanceToCode
          (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
          (fun q => decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r q)) ≤
      zeroInputBinaryLocalDistToAccept
        (zeroInputSymbolLift
          (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
            assignment constraint) hbits)
        hA z r := by
  let V := bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
    constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let V₀ := zeroInputQueryVerifier V
  let empty : Fin 0 → Bool := fun i => Fin.elim0 i
  let π := binaryDecodedProofNearest (zeroInputBinaryProof z)
  have hview :
      V₀.localView ()
          (Fin.append (fun i : Fin 0 => boolSymbol hbits (empty i))
            (fun i => Fin.ofBits (π i))) r =
        V.localView () (fun i => Fin.ofBits (π i)) r := by
    funext j
    change
      (Fin.append (fun i : Fin 0 => boolSymbol hbits (empty i))
        (fun i => Fin.ofBits (π i)))
        (Fin.cast (Eq.symm (Nat.zero_add (bundledProofLength F 1)))
          (V.query () r j)) =
      Fin.ofBits (π (V.query () r j))
    have hcast (i : Fin (bundledProofLength F 1)) :
        Fin.cast (Eq.symm (Nat.zero_add (bundledProofLength F 1))) i =
          Fin.natAdd 0 i := by
      apply Fin.ext
      simp
    rw [hcast]
    exact Fin.addCases_right _
  have hdecode :
      ∀ q, fieldSymbolDecode (F := bundledProofAlphabet F l 1)
        (V₀.localView ()
          (Fin.append (fun i : Fin 0 => boolSymbol hbits (empty i))
            (fun i => Fin.ofBits (π i))) r
          (Fintype.equivFin (bundledPhysicalAlgebraicQuerySlot F h) q)) =
        some (decodedAt
          (bundledPhysicalAlgebraicPoint direction pivot nodes r q)) := by
    intro q
    have hglobal := bundledPhysicalAlgebraicVerifier_localDecode_of_global
      hcard direction pivot assignmentDegree constraintDegree nodes nextLayer
        edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
        (fun p => Fin.ofBits (π p)) decodedAt hdecodeAt r q
    rw [← hview] at hglobal
    exact hglobal
  have hvalid := bundledPhysicalAlgebraicVerifier_fieldDistance_le_binaryEccDistance_of_valid
    hcard hbits hA hQ direction pivot assignmentDegree constraintDegree nodes nextLayer
      edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint r z
      (fun q => decodedAt
        (bundledPhysicalAlgebraicPoint direction pivot nodes r q))
      hdecode hC
  simpa [V, π] using hvalid

/-- The complete physical low/Edge/Zero/Identity branch mass survives global valid decoding. -/
theorem bundledPhysicalAlgebraicVerifier_branchDistance_le_binaryEccDistance_of_global_decode
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l h bundleBits : ℕ}
    (hl : 0 < l)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits) (hA : 0 < bundleBits)
    (hQ : 0 < bundledPhysicalAlgebraicQueryCount F h)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (z : Fin (binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1)
    (hdecodeAt : ∀ x,
      fieldSymbolDecode (F := bundledProofAlphabet F l 1)
        (Fin.ofBits (binaryDecodedProofNearest (zeroInputBinaryProof z)
          (bundledProofPosition x))) = some (decodedAt x))
    (hC : (bundledPhysicalAlgebraicBinaryAcceptingCode (bundleBits := bundleBits)
      pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r).Nonempty) :
    let decoded : bundledPhysicalAlgebraicQuerySlot F h →
        bundledProofAlphabet F l 1 := fun q => decodedAt
          (bundledPhysicalAlgebraicPoint direction pivot nodes r q)
    spielmanRobustFactor bundleBits *
          ((Fintype.card F : ℝ) *
              distanceToCode
                (bundledLowDegreeCode (F := F) (l := l) (m := 1)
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
                (bundledPhysicalAlgebraicIdentityAcceptingCode F (l := l) (n := 0))
                (fun q => decoded (Sum.inr (Sum.inr (Sum.inr q))))) ≤
      (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
        zeroInputBinaryLocalDistToAccept
          (zeroInputSymbolLift
            (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
              assignment constraint) hbits)
          hA z r := by
  dsimp
  let V := bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
    constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let V₀ := zeroInputQueryVerifier V
  let empty : Fin 0 → Bool := fun i => Fin.elim0 i
  let π := binaryDecodedProofNearest (zeroInputBinaryProof z)
  have hview :
      V₀.localView ()
          (Fin.append (fun i : Fin 0 => boolSymbol hbits (empty i))
            (fun i => Fin.ofBits (π i))) r =
        V.localView () (fun i => Fin.ofBits (π i)) r := by
    funext j
    change
      (Fin.append (fun i : Fin 0 => boolSymbol hbits (empty i))
        (fun i => Fin.ofBits (π i)))
        (Fin.cast (Eq.symm (Nat.zero_add (bundledProofLength F 1)))
          (V.query () r j)) =
      Fin.ofBits (π (V.query () r j))
    have hcast (i : Fin (bundledProofLength F 1)) :
        Fin.cast (Eq.symm (Nat.zero_add (bundledProofLength F 1))) i =
          Fin.natAdd 0 i := by
      apply Fin.ext
      simp
    rw [hcast]
    exact Fin.addCases_right _
  have hdecode :
      ∀ q, fieldSymbolDecode (F := bundledProofAlphabet F l 1)
        (V₀.localView ()
          (Fin.append (fun i : Fin 0 => boolSymbol hbits (empty i))
            (fun i => Fin.ofBits (π i))) r
          (Fintype.equivFin (bundledPhysicalAlgebraicQuerySlot F h) q)) =
        some (decodedAt
          (bundledPhysicalAlgebraicPoint direction pivot nodes r q)) := by
    intro q
    have hglobal := bundledPhysicalAlgebraicVerifier_localDecode_of_global
      hcard direction pivot assignmentDegree constraintDegree nodes nextLayer
        edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
        (fun p => Fin.ofBits (π p)) decodedAt hdecodeAt r q
    rw [← hview] at hglobal
    exact hglobal
  have hbranch := bundledPhysicalAlgebraicVerifier_branchDistance_le_binaryEccDistance_of_valid
    (n := 0) hcard hbits hA hQ hl direction pivot assignmentDegree constraintDegree nodes
      nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint r z
      (fun q => decodedAt
        (bundledPhysicalAlgebraicPoint direction pivot nodes r q))
      hdecode hC
  simpa [V, π] using hbranch

/-- The global valid physical branch mass can be averaged without changing its carrier factor. -/
theorem bundledPhysicalAlgebraicVerifier_branchDistance_avg_le_binaryEccDistance_of_global_decode
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l h bundleBits : ℕ}
    (hl : 0 < l)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits) (hA : 0 < bundleBits)
    (hQ : 0 < bundledPhysicalAlgebraicQueryCount F h)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (z : Fin (binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1)
    (hdecodeAt : ∀ x,
      fieldSymbolDecode (F := bundledProofAlphabet F l 1)
        (Fin.ofBits (binaryDecodedProofNearest (zeroInputBinaryProof z)
          (bundledProofPosition x))) = some (decodedAt x))
    (hC : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      (bundledPhysicalAlgebraicBinaryAcceptingCode (bundleBits := bundleBits)
        pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r).Nonempty) :
    spielmanRobustFactor bundleBits *
          Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
            (Fintype.card F : ℝ) *
                distanceToCode
                  (bundledLowDegreeCode (F := F) (l := l) (m := 1)
                    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
                  (fun t => decodedAt
                    (bundledPhysicalAlgebraicPoint direction pivot nodes r
                      (Sum.inl t))) +
              (Fintype.card F : ℝ) *
                distanceToCode
                  {view : edgeQuerySlot F l → F |
                    algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
                  (fun q => decodedAt
                    (bundledPhysicalAlgebraicPoint direction pivot nodes r
                      (Sum.inr (Sum.inl (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge q.1 q.2.2 q.2.1))))
                    (bundledPhysicalAlgebraicEdgeSlot nextLayer q.1 q.2.1)) +
              (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 *
                distanceToCode
                  {view : zeroPropagationQueryIndex F h → F |
                    algebraicZeroPropagationAccepts constraintDegree nodes view}
                  (bundledPhysicalAlgebraicZeroFieldProjection pivot r
                    (fun q => decodedAt
                      (bundledPhysicalAlgebraicPoint direction pivot nodes r
                        (Sum.inr (Sum.inr (Sum.inl q)))))) +
              (Fintype.card F : ℝ) *
                distanceToCode
                  (bundledPhysicalAlgebraicIdentityAcceptingCode F (l := l) (n := 0))
                  (fun q => decodedAt
                    (bundledPhysicalAlgebraicPoint direction pivot nodes r
                      (Sum.inr (Sum.inr (Sum.inr q)))))) ≤
      (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
        Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
          zeroInputBinaryLocalDistToAccept
            (zeroInputSymbolLift
              (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
                constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
                assignment constraint) hbits)
            hA z r) := by
  let mass : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
    (Fintype.card F : ℝ) *
          distanceToCode
            (bundledLowDegreeCode (F := F) (l := l) (m := 1)
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
            (fun t => decodedAt
              (bundledPhysicalAlgebraicPoint direction pivot nodes r
                (Sum.inl t))) +
      (Fintype.card F : ℝ) *
          distanceToCode
            {view : edgeQuerySlot F l → F |
              algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
            (fun q => decodedAt
              (bundledPhysicalAlgebraicPoint direction pivot nodes r
                (Sum.inr (Sum.inl (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge q.1 q.2.2 q.2.1))))
              (bundledPhysicalAlgebraicEdgeSlot nextLayer q.1 q.2.1)) +
        (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 *
          distanceToCode
            {view : zeroPropagationQueryIndex F h → F |
              algebraicZeroPropagationAccepts constraintDegree nodes view}
            (bundledPhysicalAlgebraicZeroFieldProjection pivot r
              (fun q => decodedAt
                (bundledPhysicalAlgebraicPoint direction pivot nodes r
                  (Sum.inr (Sum.inr (Sum.inl q)))))) +
        (Fintype.card F : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicIdentityAcceptingCode F (l := l) (n := 0))
            (fun q => decodedAt
              (bundledPhysicalAlgebraicPoint direction pivot nodes r
                (Sum.inr (Sum.inr (Sum.inr q)))))
  change spielmanRobustFactor bundleBits * Probability.avg mass ≤
    (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        zeroInputBinaryLocalDistToAccept
          (zeroInputSymbolLift
            (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
              assignment constraint) hbits)
          hA z r)
  have hpoint : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      spielmanRobustFactor bundleBits * mass r ≤
        (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
          zeroInputBinaryLocalDistToAccept
            (zeroInputSymbolLift
              (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
                constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
                assignment constraint) hbits)
            hA z r := by
    intro r
    have hbranch :=
      bundledPhysicalAlgebraicVerifier_branchDistance_le_binaryEccDistance_of_global_decode
        hl hcard hbits hA hQ direction pivot assignmentDegree constraintDegree nodes nextLayer
          edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint r z decodedAt hdecodeAt (hC r)
    simpa [mass] using hbranch
  calc
    spielmanRobustFactor bundleBits * Probability.avg mass =
        Probability.avg (fun r => spielmanRobustFactor bundleBits * mass r) := by
      rw [Probability.avg_mul_left]
    _ ≤ Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
          zeroInputBinaryLocalDistToAccept
            (zeroInputSymbolLift
              (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
                constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
                assignment constraint) hbits)
            hA z r) := Probability.avg_le_avg hpoint
    _ = (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
        Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
          zeroInputBinaryLocalDistToAccept
            (zeroInputSymbolLift
              (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
                constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
                assignment constraint) hbits)
            hA z r) := by
      rw [Probability.avg_mul_left]

set_option maxHeartbeats 12000000 in
/-- **Low-Degree branch.** If the decoded symbols are the bundled oracle of `assignment` and
`constraint`, every canonical line has nonzero direction, and some assignment or constraint table
is at distance at least `8ε` from the polynomials of its degree bound, then the average Low-Degree
distance of the decoded line view, scaled by `|F|`, is at least `|F| * 8ε`. -/
theorem bundledPhysicalAlgebraicVerifier_lowDegreeDistance_avg_ge_of_global_decode
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h : ℕ} {assignmentDegree constraintDegree : ℕ} {ε : ℝ}
    (hl : 0 < l)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1)
    (hphysical : ∀ x,
      bundledPhysicalFieldOracle 1 assignment constraint x = decodedAt x)
    (hbranch :
      (∃ i,
        (8 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin 1 → F) → F |
              ∃ Q : MvPolynomial (Fin 1) F,
                Q.totalDegree ≤ assignmentDegree ∧
                  v = fun x => MvPolynomial.eval x Q} (assignment i)) ∨
      (∃ i j b,
        (8 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin 1 → F) → F |
              ∃ Q : MvPolynomial (Fin 1) F,
                Q.totalDegree ≤ constraintDegree ∧
                  v = fun x => MvPolynomial.eval x Q} (constraint i j b))) :
    (Fintype.card F : ℝ) * (8 * ε) ≤
      (Fintype.card F : ℝ) *
        Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
          distanceToCode
            (bundledLowDegreeCode (F := F) (l := l) (m := 1)
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
            (fun t : F =>
              decodedAt
                (bundledPhysicalAlgebraicPoint direction pivot nodes r
                  (Sum.inl t)))) := by
  classical
  let dLow : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
    distanceToCode
      (bundledLowDegreeCode (F := F) (l := l) (m := 1)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
      (fun t : F =>
        decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r
              (Sum.inl t)))
  let : Nonempty (AlgebraicTestRandom F Y l 0 h pivot) := by
    let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
      obtain ⟨y⟩ := (inferInstance : Nonempty Y)
      exact ⟨⟨y, ⟨0, by simp⟩⟩⟩
    let : Nonempty (partitionRandom F 0) := by
      exact ⟨fun x => Fin.elim0 x⟩
    let zeroSample : zeroPropagationRandom F l 1 :=
      ⟨0, ⟨⟨0, hl⟩, ⟨0, ⟨0, by simp⟩⟩⟩⟩
    exact ⟨{
      lowLine := Classical.choice (inferInstance :
        Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot))
      edgeFiber := Classical.choice (inferInstance : Nonempty (partitionRandom F 0))
      zeroLine := zeroSample
      identityFiber := Classical.choice (inferInstance : Nonempty (partitionRandom F 0)) }⟩
  have htransport :
      ∀ (s : proofOracleSlot l 1) (oracle : (Fin 1 → F) → F),
        8 * ε ≤
            Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
              distanceToCode
                (bundledLowDegreeComponentCode (F := F) (l := l) (m := 1)
                  (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree) s)
                (fun t : F => oracle (canonicalLinePoint direction pivot line t))) →
        (∀ r : AlgebraicTestRandom F Y l 0 h pivot, ∀ t : F,
          decodedAt
              (bundledPhysicalAlgebraicPoint direction pivot nodes r
                (Sum.inl t)) s =
            oracle (canonicalLinePoint direction pivot r.lowLine t)) →
        (Fintype.card F : ℝ) * (8 * ε) ≤
          (Fintype.card F : ℝ) * Probability.avg dLow := by
    intro s oracle hline hview
    let componentDistance : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
      distanceToCode
        (bundledLowDegreeComponentCode (F := F) (l := l) (m := 1)
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree) s)
        (fun t : F => oracle (canonicalLinePoint direction pivot r.lowLine t))
    have hcomponent : 8 * ε ≤ Probability.avg componentDistance := by
      let f : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → ℝ := fun line =>
        distanceToCode
          (bundledLowDegreeComponentCode (F := F) (l := l) (m := 1)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree) s)
          (fun t : F => oracle (canonicalLinePoint direction pivot line t))
      calc
        8 * ε ≤ Probability.avg f := hline
        _ = Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot => f r.lowLine) :=
          (algebraicTestRandom_avg_comp_lowLine hl pivot f).symm
        _ = Probability.avg componentDistance := by rfl
    have hpoint : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
        componentDistance r ≤ dLow r := by
      intro r
      have hbundle :=
        distanceToCode_bundledLowDegree_ge_component
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (w := fun t : F =>
            decodedAt
              (bundledPhysicalAlgebraicPoint direction pivot nodes r
                (Sum.inl t))) s
      have hview' :
          (fun t : F =>
            decodedAt
              (bundledPhysicalAlgebraicPoint direction pivot nodes r
                (Sum.inl t)) s) =
            (fun t : F => oracle (canonicalLinePoint direction pivot r.lowLine t)) := by
        funext t
        exact hview r t
      change
        distanceToCode
            (bundledLowDegreeComponentCode (F := F) (l := l) (m := 1)
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree) s)
            (fun t : F => oracle (canonicalLinePoint direction pivot r.lowLine t)) ≤
          distanceToCode
            (bundledLowDegreeCode (F := F) (l := l) (m := 1)
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
            (fun t : F =>
              decodedAt
                (bundledPhysicalAlgebraicPoint direction pivot nodes r
                  (Sum.inl t)))
      rw [← hview']
      exact hbundle
    have havg : 8 * ε ≤ Probability.avg dLow := by
      exact hcomponent.trans (Probability.avg_le_avg hpoint)
    exact mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg _)
  rcases hbranch with hA | hP
  · rcases hA with ⟨i, hi⟩
    apply htransport (assignmentSlot i) (assignment i)
    · have hfar := boundedMvPolynomialCode_far_implies_univariateFarness
        (assignment i) hi
      simpa [bundledLowDegreeComponentCode, assignmentSlot] using
        (lowDegreeDimensionOne_avg_distance_ge_of_univariate_farness
          direction pivot hdir (assignment i) hfar)
    · intro r t
      have hq :=
        bundledPhysicalAlgebraicFieldView_n0_eq_algebraicTestFieldView_of_decoded
          assignment constraint 1 direction pivot nodes nextLayer edgeFlag edgeNudge r decodedAt
          hphysical (Sum.inl (Sum.inl (i, t)))
      simpa [bundledPhysicalAlgebraicFieldView, bundledPhysicalAlgebraicPoint,
        algebraicTestFieldView, lowDegreeFieldView] using hq
  · rcases hP with ⟨i, j, b, hijb⟩
    apply htransport (constraintSlot i j b) (constraint i j b)
    · have hfar := boundedMvPolynomialCode_far_implies_univariateFarness
        (constraint i j b) hijb
      simpa [bundledLowDegreeComponentCode, constraintSlot] using
        (lowDegreeDimensionOne_avg_distance_ge_of_univariate_farness
          direction pivot hdir (constraint i j b) hfar)
    · intro r t
      have hq :=
        bundledPhysicalAlgebraicFieldView_n0_eq_algebraicTestFieldView_of_decoded
          assignment constraint 1 direction pivot nodes nextLayer edgeFlag edgeNudge r decodedAt
          hphysical (Sum.inl (Sum.inr (i, j, b, t)))
      simpa [bundledPhysicalAlgebraicFieldView, bundledPhysicalAlgebraicPoint,
        algebraicTestFieldView, lowDegreeFieldView] using hq

set_option maxHeartbeats 8000000 in
/-- **Identity branch.** In the terminal case `commonTwoIndexTerminalAlternative ε constraint P`
(with `d / |F| ≤ ε` and decoded symbols equal to the bundled oracle of the tables), the average
distance of the physical Identity view to `bundledPhysicalAlgebraicIdentityAcceptingCode` is at
least `1 - 9ε`. -/
theorem bundledPhysicalAlgebraicVerifier_identityDistance_avg_ge_of_terminal
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h d : ℕ} {ε : ℝ}
    (hl : 0 < l)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (P : Fin l → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F)
    (hdegree : ∀ i j b, (P i j b).totalDegree ≤ d)
    (hterminal : commonTwoIndexTerminalAlternative ε constraint P)
    (hroot : (d : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1)
    (hphysical : ∀ x,
      bundledPhysicalFieldOracle 1 assignment constraint x = decodedAt x) :
    (1 - 9 * ε) ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        distanceToCode
          (bundledPhysicalAlgebraicIdentityAcceptingCode (l := l) (n := 0) F)
          (fun t : F => decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r
              (Sum.inr (Sum.inr (Sum.inr t)))))) := by
  classical
  rcases commonTwoIndex_terminalAlternative_identityComponentDistance
      constraint P hdegree hterminal hroot with ⟨i, b, hcomponent⟩
  let eOne : F ≃ (Fin 1 → F) :=
    { toFun := fun t => fun _ => t
      invFun := fun x => x 0
      left_inv := by
        intro t
        rfl
      right_inv := by
        intro x
        funext j
        have hj : j = 0 := Fin.eq_zero j
        subst j
        rfl }
  have hcomponentAvg :
      1 - 9 * ε ≤
        Probability.avg (fun t : F =>
          identityTestDistance
            (fun z : Fin 1 → F => constraint i (Fin.last 1) b z)
            (fun _ : Fin 1 => t)) := by
    have hcomponent' := hcomponent
    rw [distanceToZeroCode_eq_avg_identityTestDistance] at hcomponent'
    calc
      1 - 9 * ε ≤
          Probability.avg (fun z : Fin 1 → F =>
            identityTestDistance
              (fun x : Fin 1 → F => constraint i (Fin.last 1) b x) z) := hcomponent'
      _ = Probability.avg (fun t : F =>
          identityTestDistance
            (fun z : Fin 1 → F => constraint i (Fin.last 1) b z)
            (fun _ : Fin 1 => t)) := by
        symm
        simpa [eOne] using
          (Probability.avg_equiv eOne (fun z : Fin 1 → F =>
            identityTestDistance
              (fun x : Fin 1 → F => constraint i (Fin.last 1) b x) z))
  have hcomponentF :
      1 - 9 * ε ≤
        distanceToCode ({fun _ => 0} : Set (F → F))
          (fun t : F => constraint i (Fin.last 1) b (fun _ : Fin 1 => t)) := by
    rw [distanceToZeroCode_eq_avg_identityTestDistance]
    simpa [identityTestDistance] using hcomponentAvg
  let physicalView : AlgebraicTestRandom F Y l 0 h pivot → F →
      bundledProofAlphabet F l 1 := fun r t => decodedAt
        (bundledPhysicalAlgebraicPoint direction pivot nodes r
          (Sum.inr (Sum.inr (Sum.inr t))))
  have hcomponentWord : ∀ r : AlgebraicTestRandom F Y l 0 h pivot, ∀ t : F,
      physicalView r t (constraintSlot i (Fin.last 1) b) =
        constraint i (Fin.last 1) b (fun _ : Fin 1 => t) := by
    intro r t
    have hq :=
      bundledPhysicalAlgebraicFieldView_n0_eq_algebraicTestFieldView_of_decoded
        assignment constraint 1 direction pivot nodes nextLayer edgeFlag edgeNudge r decodedAt
        hphysical (Sum.inr (Sum.inr (Sum.inr (i, b, t))))
    have hfiber : lastCoordinateFiberPoint r.identityFiber t =
        (fun _ : Fin 1 => t) := by
      funext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rfl
      · exact Fin.elim0 k
    simpa [physicalView, bundledPhysicalAlgebraicFieldView,
      bundledPhysicalAlgebraicPoint, algebraicTestFieldView,
      identityQueryFieldValue, lastCoordinateFiberPoint, hfiber] using hq
  have hpoint : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      1 - 9 * ε ≤
        distanceToCode
          (bundledPhysicalAlgebraicIdentityAcceptingCode (l := l) (n := 0) F)
          (physicalView r) := by
    intro r
    have hprojection :=
      bundledPhysicalAlgebraicIdentityDistance_ge_componentDistance
        (l := l) (n := 0) i b (physicalView r)
    have hword :
        (fun t : F => physicalView r t (constraintSlot i (Fin.last 1) b)) =
          (fun t : F => constraint i (Fin.last 1) b (fun _ : Fin 1 => t)) := by
      funext t
      exact hcomponentWord r t
    calc
      1 - 9 * ε ≤
          distanceToCode ({fun _ => 0} : Set (F → F))
            (fun t : F => constraint i (Fin.last 1) b (fun _ : Fin 1 => t)) :=
        hcomponentF
      _ = distanceToCode ({fun _ => 0} : Set (F → F))
          (fun t : F => physicalView r t (constraintSlot i (Fin.last 1) b)) := by
        rw [hword]
      _ ≤ distanceToCode
          (bundledPhysicalAlgebraicIdentityAcceptingCode (l := l) (n := 0) F)
          (physicalView r) := hprojection
  let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨fun _ => 0, by simp⟩⟩⟩
  let zeroSample : zeroPropagationRandom F l 1 :=
    ⟨0, ⟨⟨0, hl⟩, ⟨0, ⟨fun _ => 0, by simp⟩⟩⟩⟩
  let : Nonempty (AlgebraicTestRandom F Y l 0 h pivot) := by
    obtain ⟨line⟩ := (inferInstance :
      Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot))
    exact ⟨{
      lowLine := line
      edgeFiber := fun i => Fin.elim0 i
      zeroLine := zeroSample
      identityFiber := fun i => Fin.elim0 i }⟩
  calc
    1 - 9 * ε = Probability.avg (fun _ : AlgebraicTestRandom F Y l 0 h pivot => 1 - 9 * ε) := by
      rw [Probability.avg_const]
    _ ≤ Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        distanceToCode
          (bundledPhysicalAlgebraicIdentityAcceptingCode (l := l) (n := 0) F)
          (physicalView r)) :=
      Probability.avg_le_avg hpoint
    _ = _ := by rfl

set_option maxHeartbeats 12000000 in
/-- **Zero-Propagation branch** (Claim 8.4).  If some pair of consecutive constraint layers
`(i, j, b)` is `8ε`-close to polynomials of degree at most `d` that violate the zero-propagation
equation, then the average distance of the physical Zero-Propagation view at the sampled component
to the logical accepting code is at least `(1/(2l)) * (2|F| / |zeroPropagationQueryIndex F h|) *
(1 - 19ε)/2`. -/
theorem bundledPhysicalAlgebraicVerifier_zeroDistance_avg_ge_of_corrected_alternative
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h d : ℕ} {ε : ℝ}
    (hl : 0 < l)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (P : Fin l → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F)
    (hdegree : ∀ i j b, (P i j b).totalDegree ≤ d)
    (hzero :
      ∃ (i : Fin l) (j : Fin 1) (b : Fin 2),
        relativeDistance (constraint i j.succ b)
            (fun x => MvPolynomial.eval x (P i j.succ b)) ≤ 8 * ε ∧
        relativeDistance (constraint i j.castSucc b)
            (fun x => MvPolynomial.eval x (P i j.castSucc b)) ≤ 8 * ε ∧
        ¬ zeroPropagationEquation nodes j
            (fun x => MvPolynomial.eval x (P i j.castSucc b))
            (fun x => MvPolynomial.eval x (P i j.succ b)))
    (hroot : (d : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1)
    (hphysical : ∀ x,
      bundledPhysicalFieldOracle 1 assignment constraint x = decodedAt x) :
    (1 / (Fintype.card (Fin l × Fin 2) : ℝ)) *
        ((Fintype.card (Fin 2 × F) : ℝ) /
          (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
        ((1 - 19 * ε) / 2) ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        distanceToCode
          {view : zeroPropagationQueryIndex F h → F |
            algebraicZeroPropagationAccepts d nodes view}
          (bundledPhysicalAlgebraicZeroFieldProjection pivot r
            (fun q => decodedAt
              (bundledPhysicalAlgebraicPoint direction pivot nodes r
                (Sum.inr (Sum.inr (Sum.inl q))))))) := by
  classical
  let physicalWord : AlgebraicTestRandom F Y l 0 h pivot →
      zeroPropagationQueryIndex F h → F := fun r =>
    bundledPhysicalAlgebraicZeroFieldProjection pivot r
      (fun q => decodedAt
        (bundledPhysicalAlgebraicPoint direction pivot nodes r
          (Sum.inr (Sum.inr (Sum.inl q)))))
  let fieldWord : AlgebraicTestRandom F Y l 0 h pivot →
      zeroPropagationQueryIndex F h → F := fun r q =>
    algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
      edgeIdentityNeighbor (edgeNudgeNeighbor edgeNudge) r (Sum.inr (Sum.inr (Sum.inl q)))
  rcases hzero with ⟨i, j, b, hcurr, hprev, hfail⟩
  have hj : j = (0 : Fin 1) := Fin.eq_zero j
  subst j
  have hnonidentity : ∃ t : F,
      (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
        (P i (1 : Fin (1 + 1)) b)).eval t ≠
      (zeroPropagationInterpolant
        (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
          (P i (0 : Fin (1 + 1)) b)) nodes).eval t := by
    by_contra hnone
    push Not at hnone
    apply hfail
    intro x
    have hx : x = (fun _ : Fin 1 => x 0) := by
      funext k
      fin_cases k
      rfl
    rw [hx]
    have heq := hnone (x 0)
    rw [canonicalLineRestriction_eval] at heq
    have heval := eval_zeroPropagationInterpolant
      (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
        (P i (0 : Fin (1 + 1)) b)) nodes (x 0)
    rw [heval] at heq
    have hnode : ∀ k : Fin h,
        (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
          (P i (0 : Fin (1 + 1)) b)).eval (nodes k) =
          MvPolynomial.eval (fun _ : Fin 1 => nodes k)
            (P i (0 : Fin (1 + 1)) b) := by
      intro k
      rw [canonicalLineRestriction_eval]
      simp
    have hsum :
        (∑ k : Fin h,
          (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
            (P i (0 : Fin (1 + 1)) b)).eval (nodes k) * (x 0) ^ (k : ℕ)) =
        ∑ k : Fin h,
          (MvPolynomial.eval (fun _ : Fin 1 => nodes k)
            (P i (0 : Fin (1 + 1)) b)) * (x 0) ^ (k : ℕ) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hnode k]
    have hupdate : ∀ k : Fin h,
        (fun _ : Fin 1 => nodes k) = Function.update (fun _ : Fin 1 => x 0) 0 (nodes k) := by
      intro k
      funext z
      fin_cases z
      simp [Function.update]
    rw [hsum] at heq
    simpa [hupdate, zeroPropagationEquation] using heq
  have hzeroField := algebraicTestFieldView_zeroPropagationDistance_avg_ge_claim84_at_correctedConstraint
    hl assignment constraint direction pivot nodes nextLayer edgeIdentityNeighbor (edgeNudgeNeighbor edgeNudge) i b P
    (fun j b => hdegree i j b)
    (by simpa using hprev)
    (by simpa using hcurr)
    hnonidentity hroot
  have hword : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      physicalWord r = fieldWord r := by
    intro r
    funext q
    cases q with
    | inl q =>
        rcases q with ⟨side, t⟩
        by_cases hs : side = 0
        · subst side
          have hq :=
            bundledPhysicalAlgebraicFieldView_n0_eq_algebraicTestFieldView_of_decoded
              assignment constraint 1 direction pivot nodes nextLayer edgeFlag edgeNudge r decodedAt
              hphysical (Sum.inr (Sum.inr (Sum.inl (Sum.inl (0, t)))))
          simpa [physicalWord, fieldWord, bundledPhysicalAlgebraicZeroFieldProjection,
            bundledPhysicalAlgebraicZeroCoordinate, bundledPhysicalAlgebraicFieldView,
            bundledPhysicalAlgebraicPoint, algebraicTestFieldView,
            zeroPropagationFieldViewOfRandom, zeroPropagationFieldView, axisLinePoint] using hq
        · have hq :=
            bundledPhysicalAlgebraicFieldView_n0_eq_algebraicTestFieldView_of_decoded
              assignment constraint 1 direction pivot nodes nextLayer edgeFlag edgeNudge r decodedAt
              hphysical (Sum.inr (Sum.inr (Sum.inl (Sum.inl (side, t)))))
          simpa [hs, physicalWord, fieldWord,
            bundledPhysicalAlgebraicZeroFieldProjection,
            bundledPhysicalAlgebraicZeroCoordinate, bundledPhysicalAlgebraicFieldView,
            bundledPhysicalAlgebraicPoint, algebraicTestFieldView,
            zeroPropagationFieldViewOfRandom, zeroPropagationFieldView, axisLinePoint] using hq
    | inr k =>
        have hq :=
          bundledPhysicalAlgebraicFieldView_n0_eq_algebraicTestFieldView_of_decoded
            assignment constraint 1 direction pivot nodes nextLayer edgeFlag edgeNudge r decodedAt
            hphysical (Sum.inr (Sum.inr (Sum.inl (Sum.inr k))))
        simpa [physicalWord, fieldWord, bundledPhysicalAlgebraicZeroFieldProjection,
          bundledPhysicalAlgebraicZeroCoordinate, bundledPhysicalAlgebraicFieldView,
          bundledPhysicalAlgebraicPoint, algebraicTestFieldView,
          zeroPropagationFieldViewOfRandom, zeroPropagationFieldView, axisLinePoint] using hq
  calc
    (1 / (Fintype.card (Fin l × Fin 2) : ℝ)) *
          ((Fintype.card (Fin 2 × F) : ℝ) /
            (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
          ((1 - 19 * ε) / 2) ≤
        Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
          distanceToCode
            {view : zeroPropagationQueryIndex F h → F |
              algebraicZeroPropagationAccepts d nodes view}
            (fieldWord r)) := hzeroField
    _ = Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        distanceToCode
          {view : zeroPropagationQueryIndex F h → F |
            algebraicZeroPropagationAccepts d nodes view}
          (physicalWord r)) := by
      apply congrArg Probability.avg
      funext r
      exact congrArg
        (fun w : zeroPropagationQueryIndex F h → F =>
          distanceToCode
            {view : zeroPropagationQueryIndex F h → F |
              algebraicZeroPropagationAccepts d nodes view} w)
        (hword r).symm
    _ = _ := by rfl

set_option maxHeartbeats 12000000 in
/-- **Edge branch** (Claim 8.3).  If for some component `i` the layer-`0` constraint tables and the
assignment tables are `8ε`-close to polynomials that violate the Edge-Consistency rule, with
difference polynomials `q₀ i`, `q₁ i` of degree at most `d`, then `|F|` times the average logical
Edge distance of the physical view is at least `|F| * (1/l) * (1 - 41ε)/5`. -/
theorem bundledPhysicalAlgebraicVerifier_edgeDistance_avg_ge_of_corrected_alternative
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h d : ℕ} {ε : ℝ}
    (hl : 0 < l)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (A : Fin l → MvPolynomial (Fin 1) F)
    (P : Fin l → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F)
    (hedge :
      ∃ (i : Fin l) (q₀ q₁ : Fin l → Polynomial F),
        relativeDistance (constraint i 0 0)
            (fun x => MvPolynomial.eval x (P i 0 0)) ≤ 8 * ε ∧
        relativeDistance (constraint i 0 1)
            (fun x => MvPolynomial.eval x (P i 0 1)) ≤ 8 * ε ∧
        relativeDistance (assignment i)
            (fun x => MvPolynomial.eval x (A i)) ≤ 8 * ε ∧
        Probability.eventProb (fun x : Fin 1 → F =>
          bundledFieldOracle assignment constraint (edgeIdentityNeighbor i x)
              (assignmentSlot (nextLayer i)) ≠
            MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i))) ≤ 8 * ε ∧
        Probability.eventProb (fun x : Fin 1 → F =>
          bundledFieldOracle assignment constraint (edgeNudgeNeighbor edgeNudge i x)
              (assignmentSlot (nextLayer i)) ≠
            MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i))) ≤ 8 * ε ∧
        (¬ ∀ x : Fin 1 → F,
          (MvPolynomial.eval x (P i 0 0), MvPolynomial.eval x (P i 0 1)) =
            (edgeRule₀ (i, x) (MvPolynomial.eval x (A i))
              (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
              (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i))),
             edgeRule₁ (i, x) (MvPolynomial.eval x (A i))
              (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
              (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i))))
        ) ∧
        (∀ x : Fin 1 → F,
          (q₀ i).eval (x 0) =
            MvPolynomial.eval x (P i 0 0) -
              edgeRule₀ (i, x) (MvPolynomial.eval x (A i))
                (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
                (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i)))) ∧
        (∀ x : Fin 1 → F,
          (q₁ i).eval (x 0) =
            MvPolynomial.eval x (P i 0 1) -
              edgeRule₁ (i, x) (MvPolynomial.eval x (A i))
                (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
                (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i)))) ∧
        (q₀ i).natDegree ≤ d ∧ (q₁ i).natDegree ≤ d)
    (hroot : (d : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1)
    (hphysical : ∀ x,
      bundledPhysicalFieldOracle 1 assignment constraint x = decodedAt x) :
    (Fintype.card F : ℝ) *
        ((1 / (Fintype.card (Fin l) : ℝ)) * ((1 - 41 * ε) / 5)) ≤
      (Fintype.card F : ℝ) *
        Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
          distanceToCode
            {view : edgeQuerySlot F l → F |
              algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
            (fun q : edgeQuerySlot F l =>
              decodedAt
                (bundledPhysicalAlgebraicPoint direction pivot nodes r
                  (Sum.inr (Sum.inl (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge q.1 q.2.2 q.2.1))))
                (bundledPhysicalAlgebraicEdgeSlot nextLayer q.1 q.2.1))) := by
  classical
  let : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let physicalWord : AlgebraicTestRandom F Y l 0 h pivot → edgeQuerySlot F l → F :=
    fun r q =>
      decodedAt
        (bundledPhysicalAlgebraicPoint direction pivot nodes r
          (Sum.inr (Sum.inl (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge q.1 q.2.2 q.2.1))))
        (bundledPhysicalAlgebraicEdgeSlot nextLayer q.1 q.2.1)
  let fieldWord : AlgebraicTestRandom F Y l 0 h pivot → edgeQuerySlot F l → F :=
    fun r q =>
      algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        edgeIdentityNeighbor (edgeNudgeNeighbor edgeNudge) r (Sum.inr (Sum.inl q))
  rcases hedge with
    ⟨i, q₀, q₁, hP₀, hP₁, hA, hB₀, hB₁, hnot, hpoly₀, hpoly₁, hdeg₀, hdeg₁⟩
  let p₀' : (Fin l × (Fin 1 → F)) → F := fun z =>
    MvPolynomial.eval z.2 (P z.1 0 0)
  let p₁' : (Fin l × (Fin 1 → F)) → F := fun z =>
    MvPolynomial.eval z.2 (P z.1 0 1)
  let a' : (Fin l × (Fin 1 → F)) → F := fun z =>
    MvPolynomial.eval z.2 (A z.1)
  let b₀' : (Fin l × (Fin 1 → F)) → F := fun z =>
    MvPolynomial.eval (edgeIdentityNeighbor z.1 z.2) (A (nextLayer z.1))
  let b₁' : (Fin l × (Fin 1 → F)) → F := fun z =>
    MvPolynomial.eval (edgeNudgeNeighbor edgeNudge z.1 z.2) (A (nextLayer z.1))
  have hrel (u v : (Fin 1 → F) → F) :
      relativeDistance u v = Probability.eventProb (fun x : Fin 1 → F => u x ≠ v x) := by
    unfold relativeDistance hammingDistance
    rw [Probability.eventProb_eq_filter_card_div]
    simp
  have hP₀' : Probability.eventProb (fun x : Fin 1 → F =>
      constraint i 0 0 x ≠ MvPolynomial.eval x (P i 0 0)) ≤ 8 * ε := by
    rw [← hrel]
    exact hP₀
  have hP₁' : Probability.eventProb (fun x : Fin 1 → F =>
      constraint i 0 1 x ≠ MvPolynomial.eval x (P i 0 1)) ≤ 8 * ε := by
    rw [← hrel]
    exact hP₁
  have hA' : Probability.eventProb (fun x : Fin 1 → F =>
      assignment i x ≠ MvPolynomial.eval x (A i)) ≤ 8 * ε := by
    rw [← hrel]
    exact hA
  have hclose₀ : Probability.eventProb (fun x : Fin 1 → F =>
      bundledFieldOracle assignment constraint x (constraintSlot i 0 0) ≠
        p₀' (i, x)) ≤ 8 * ε := by
    simpa [p₀', bundledFieldOracle, constraintSlot] using hP₀'
  have hclose₁ : Probability.eventProb (fun x : Fin 1 → F =>
      bundledFieldOracle assignment constraint x (constraintSlot i 0 1) ≠
        p₁' (i, x)) ≤ 8 * ε := by
    simpa [p₁', bundledFieldOracle, constraintSlot] using hP₁'
  have hclose₂ : Probability.eventProb (fun x : Fin 1 → F =>
      bundledFieldOracle assignment constraint x (assignmentSlot i) ≠
        a' (i, x)) ≤ 8 * ε := by
    simpa [a', bundledFieldOracle, assignmentSlot] using hA'
  have hclose₃ : Probability.eventProb (fun x : Fin 1 → F =>
      bundledFieldOracle assignment constraint (edgeIdentityNeighbor i x)
          (assignmentSlot (nextLayer i)) ≠ b₀' (i, x)) ≤ 8 * ε := by
    simpa [b₀'] using hB₀
  have hclose₄ : Probability.eventProb (fun x : Fin 1 → F =>
      bundledFieldOracle assignment constraint (edgeNudgeNeighbor edgeNudge i x)
          (assignmentSlot (nextLayer i)) ≠ b₁' (i, x)) ≤ 8 * ε := by
    simpa [b₁'] using hB₁
  have hpoly₀' : ∀ x : Fin 1 → F,
      (q₀ i).eval (x 0) =
        p₀' (i, x) - edgeRule₀ (i, x) (a' (i, x))
          (b₀' (i, x)) (b₁' (i, x)) := by
    intro x
    simpa [p₀', a', b₀', b₁'] using hpoly₀ x
  have hpoly₁' : ∀ x : Fin 1 → F,
      (q₁ i).eval (x 0) =
        p₁' (i, x) - edgeRule₁ (i, x) (a' (i, x))
          (b₀' (i, x)) (b₁' (i, x)) := by
    intro x
    simpa [p₁', a', b₀', b₁'] using hpoly₁ x
  have hnot' : ¬ ∀ x : Fin 1 → F,
      (p₀' (i, x), p₁' (i, x)) =
        (edgeRule₀ (i, x) (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)),
         edgeRule₁ (i, x) (a' (i, x)) (b₀' (i, x)) (b₁' (i, x))) := by
    simpa [p₀', p₁', a', b₀', b₁'] using hnot
  have hnonzero : q₀ i ≠ 0 ∨ q₁ i ≠ 0 :=
    structuredEdge_nonzero_residual_of_not_edgeCode_at
      edgeRule₀ edgeRule₁ p₀' p₁' a' b₀' b₁' q₀ q₁ i hpoly₀' hpoly₁' hnot'
  have hfield :=
    algebraicTestFieldView_edgeDistance_avg_ge_claim83_at_of_univariate_identity
      assignment constraint direction pivot nodes nextLayer edgeIdentityNeighbor (edgeNudgeNeighbor edgeNudge)
      edgeRule₀ edgeRule₁ i p₀' p₁' a' b₀' b₁' q₀ q₁
      hclose₀ hclose₁ hclose₂ hclose₃ hclose₄ hpoly₀' hpoly₁' hdeg₀ hdeg₁ hnonzero hroot
  have hword : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      physicalWord r = fieldWord r := by
    intro r
    funext q
    have hq :=
      bundledPhysicalAlgebraicFieldView_n0_eq_algebraicTestFieldView_of_decoded
        assignment constraint 1 direction pivot nodes nextLayer edgeFlag edgeNudge r decodedAt
        hphysical (Sum.inr (Sum.inl q))
    simpa [physicalWord, fieldWord, bundledPhysicalAlgebraicFieldView,
      bundledPhysicalAlgebraicPoint, algebraicTestFieldView, edgeConsistencyFieldView,
      bundledPhysicalAlgebraicEdgePoint, bundledPhysicalEdgeSlotIndex,
      bundledPhysicalEdgeLinePoint, edgeIdentityNeighbor, edgeNudgeNeighbor, bundledPhysicalAlgebraicEdgeSlot] using hq
  have hphysicalField :
      (1 / (Fintype.card (Fin l) : ℝ)) * ((1 - 41 * ε) / 5) ≤
        Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
          distanceToCode
            {view : edgeQuerySlot F l → F |
              algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
            (physicalWord r)) := by
    calc
      (1 / (Fintype.card (Fin l) : ℝ)) * ((1 - 41 * ε) / 5) ≤
          Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
            distanceToCode
              {view : edgeQuerySlot F l → F |
                algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
              (fieldWord r)) := hfield
      _ = Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
          distanceToCode
            {view : edgeQuerySlot F l → F |
              algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
            (physicalWord r)) := by
        apply congrArg Probability.avg
        funext r
        exact congrArg
          (fun w : edgeQuerySlot F l → F =>
            distanceToCode
              {view : edgeQuerySlot F l → F |
                algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view} w)
          (hword r).symm
  exact mul_le_mul_of_nonneg_left hphysicalField (Nat.cast_nonneg _)

set_option maxHeartbeats 8000000 in
/-- **Identity branch on the physical carrier, per component.**

Under the hypotheses of `bundledPhysicalAlgebraicVerifier_identityDistance_avg_ge_of_terminal`,
there is a component `(i, b)` whose own last-layer coordinate on the Identity line has average
distance at least `1 - 9ε` from the zero word.  A bound on the `l`-component logical carrier
`identityQuerySlot F l` would instead carry a factor `1 / (2l)`. -/
theorem bundledPhysicalAlgebraicVerifier_identityComponentDistance_avg_ge_of_terminal
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h d : ℕ} {ε : ℝ}
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (P : Fin l → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F)
    (hdegree : ∀ i j b, (P i j b).totalDegree ≤ d)
    (hterminal : commonTwoIndexTerminalAlternative ε constraint P)
    (hroot : (d : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1)
    (hphysical : ∀ x,
      bundledPhysicalFieldOracle 1 assignment constraint x = decodedAt x) :
    ∃ (i : Fin l) (b : Fin 2),
      1 - 9 * ε ≤
        Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
          distanceToCode ({fun _ => 0} : Set (F → F))
            (fun t : F =>
              decodedAt
                  (bundledPhysicalAlgebraicPoint direction pivot nodes r
                    (Sum.inr (Sum.inr (Sum.inr t))))
                (constraintSlot i (Fin.last 1) b))) := by
  classical
  obtain ⟨i, b, hfield⟩ :=
    commonTwoIndex_terminalAlternative_identityComponentFieldDistance
      (Y := Y) (h := h) assignment constraint direction pivot nodes nextLayer
      edgeIdentityNeighbor (edgeNudgeNeighbor edgeNudge) P hdegree hterminal hroot
  refine ⟨i, b, ?_⟩
  have hword : ∀ (r : AlgebraicTestRandom F Y l 0 h pivot) (t : F),
      algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          edgeIdentityNeighbor (edgeNudgeNeighbor edgeNudge) r
          (Sum.inr (Sum.inr (Sum.inr (i, b, t)))) =
        decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r
              (Sum.inr (Sum.inr (Sum.inr t))))
          (constraintSlot i (Fin.last 1) b) := by
    intro r t
    have hq :=
      bundledPhysicalAlgebraicFieldView_n0_eq_algebraicTestFieldView_of_decoded
        assignment constraint 1 direction pivot nodes nextLayer edgeFlag edgeNudge r decodedAt
        hphysical (Sum.inr (Sum.inr (Sum.inr (i, b, t))))
    simpa [bundledPhysicalAlgebraicFieldView, bundledPhysicalAlgebraicPoint] using hq.symm
  refine hfield.trans (le_of_eq ?_)
  apply congrArg Probability.avg
  funext r
  exact congrArg (distanceToCode ({fun _ => 0} : Set (F → F)))
    (funext fun t => hword r t)

set_option maxHeartbeats 12000000 in
/-- **Undiluted Edge branch on the physical carrier.**

Same as `bundledPhysicalAlgebraicVerifier_edgeDistance_avg_ge_of_corrected_alternative`, but the
certified distance is that of the violating component's own `Fin 5 × F` sub-carrier rather than of
`edgeQuerySlot F l`, so Claim 8.3's `(1 - 41ε)/5` survives with no `1 / l`. -/
theorem bundledPhysicalAlgebraicVerifier_edgeComponentDistance_avg_ge_of_corrected_alternative
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h d : ℕ} {ε : ℝ}
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (A : Fin l → MvPolynomial (Fin 1) F)
    (P : Fin l → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F)
    (hedge :
      ∃ (i : Fin l) (q₀ q₁ : Fin l → Polynomial F),
        relativeDistance (constraint i 0 0)
            (fun x => MvPolynomial.eval x (P i 0 0)) ≤ 8 * ε ∧
        relativeDistance (constraint i 0 1)
            (fun x => MvPolynomial.eval x (P i 0 1)) ≤ 8 * ε ∧
        relativeDistance (assignment i)
            (fun x => MvPolynomial.eval x (A i)) ≤ 8 * ε ∧
        Probability.eventProb (fun x : Fin 1 → F =>
          bundledFieldOracle assignment constraint (edgeIdentityNeighbor i x)
              (assignmentSlot (nextLayer i)) ≠
            MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i))) ≤ 8 * ε ∧
        Probability.eventProb (fun x : Fin 1 → F =>
          bundledFieldOracle assignment constraint (edgeNudgeNeighbor edgeNudge i x)
              (assignmentSlot (nextLayer i)) ≠
            MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i))) ≤ 8 * ε ∧
        (¬ ∀ x : Fin 1 → F,
          (MvPolynomial.eval x (P i 0 0), MvPolynomial.eval x (P i 0 1)) =
            (edgeRule₀ (i, x) (MvPolynomial.eval x (A i))
              (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
              (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i))),
             edgeRule₁ (i, x) (MvPolynomial.eval x (A i))
              (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
              (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i))))
        ) ∧
        (∀ x : Fin 1 → F,
          (q₀ i).eval (x 0) =
            MvPolynomial.eval x (P i 0 0) -
              edgeRule₀ (i, x) (MvPolynomial.eval x (A i))
                (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
                (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i)))) ∧
        (∀ x : Fin 1 → F,
          (q₁ i).eval (x 0) =
            MvPolynomial.eval x (P i 0 1) -
              edgeRule₁ (i, x) (MvPolynomial.eval x (A i))
                (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
                (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i)))) ∧
        (q₀ i).natDegree ≤ d ∧ (q₁ i).natDegree ≤ d)
    (hroot : (d : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1)
    (hphysical : ∀ x,
      bundledPhysicalFieldOracle 1 assignment constraint x = decodedAt x) :
    ∃ i : Fin l,
      (1 - 41 * ε) / 5 ≤
        Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
          distanceToCode
            (bundledPhysicalAlgebraicEdgeComponentCode pivot edgeRule₀ edgeRule₁ r i)
            (fun q : Fin 5 × F =>
              decodedAt
                  (bundledPhysicalAlgebraicPoint direction pivot nodes r
                    (Sum.inr (Sum.inl
                      (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i q.2 q.1))))
                (bundledPhysicalAlgebraicEdgeSlot nextLayer i q.1))) := by
  classical
  rcases hedge with
    ⟨i, q₀, q₁, hP₀, hP₁, hA, hB₀, hB₁, hnot, hpoly₀, hpoly₁, hdeg₀, hdeg₁⟩
  refine ⟨i, ?_⟩
  let : Nonempty (Fin l) := ⟨i⟩
  let p₀' : (Fin l × (Fin 1 → F)) → F := fun z =>
    MvPolynomial.eval z.2 (P z.1 0 0)
  let p₁' : (Fin l × (Fin 1 → F)) → F := fun z =>
    MvPolynomial.eval z.2 (P z.1 0 1)
  let a' : (Fin l × (Fin 1 → F)) → F := fun z =>
    MvPolynomial.eval z.2 (A z.1)
  let b₀' : (Fin l × (Fin 1 → F)) → F := fun z =>
    MvPolynomial.eval (edgeIdentityNeighbor z.1 z.2) (A (nextLayer z.1))
  let b₁' : (Fin l × (Fin 1 → F)) → F := fun z =>
    MvPolynomial.eval (edgeNudgeNeighbor edgeNudge z.1 z.2) (A (nextLayer z.1))
  have hrel (u v : (Fin 1 → F) → F) :
      relativeDistance u v = Probability.eventProb (fun x : Fin 1 → F => u x ≠ v x) := by
    unfold relativeDistance hammingDistance
    rw [Probability.eventProb_eq_filter_card_div]
    simp
  have hP₀' : Probability.eventProb (fun x : Fin 1 → F =>
      constraint i 0 0 x ≠ MvPolynomial.eval x (P i 0 0)) ≤ 8 * ε := by
    rw [← hrel]
    exact hP₀
  have hP₁' : Probability.eventProb (fun x : Fin 1 → F =>
      constraint i 0 1 x ≠ MvPolynomial.eval x (P i 0 1)) ≤ 8 * ε := by
    rw [← hrel]
    exact hP₁
  have hA' : Probability.eventProb (fun x : Fin 1 → F =>
      assignment i x ≠ MvPolynomial.eval x (A i)) ≤ 8 * ε := by
    rw [← hrel]
    exact hA
  have hclose₀ : Probability.eventProb (fun x : Fin 1 → F =>
      bundledFieldOracle assignment constraint x (constraintSlot i 0 0) ≠
        p₀' (i, x)) ≤ 8 * ε := by
    simpa [p₀', bundledFieldOracle, constraintSlot] using hP₀'
  have hclose₁ : Probability.eventProb (fun x : Fin 1 → F =>
      bundledFieldOracle assignment constraint x (constraintSlot i 0 1) ≠
        p₁' (i, x)) ≤ 8 * ε := by
    simpa [p₁', bundledFieldOracle, constraintSlot] using hP₁'
  have hclose₂ : Probability.eventProb (fun x : Fin 1 → F =>
      bundledFieldOracle assignment constraint x (assignmentSlot i) ≠
        a' (i, x)) ≤ 8 * ε := by
    simpa [a', bundledFieldOracle, assignmentSlot] using hA'
  have hclose₃ : Probability.eventProb (fun x : Fin 1 → F =>
      bundledFieldOracle assignment constraint (edgeIdentityNeighbor i x)
          (assignmentSlot (nextLayer i)) ≠ b₀' (i, x)) ≤ 8 * ε := by
    simpa [b₀'] using hB₀
  have hclose₄ : Probability.eventProb (fun x : Fin 1 → F =>
      bundledFieldOracle assignment constraint (edgeNudgeNeighbor edgeNudge i x)
          (assignmentSlot (nextLayer i)) ≠ b₁' (i, x)) ≤ 8 * ε := by
    simpa [b₁'] using hB₁
  have hpoly₀' : ∀ x : Fin 1 → F,
      (q₀ i).eval (x 0) =
        p₀' (i, x) - edgeRule₀ (i, x) (a' (i, x))
          (b₀' (i, x)) (b₁' (i, x)) := by
    intro x
    simpa [p₀', a', b₀', b₁'] using hpoly₀ x
  have hpoly₁' : ∀ x : Fin 1 → F,
      (q₁ i).eval (x 0) =
        p₁' (i, x) - edgeRule₁ (i, x) (a' (i, x))
          (b₀' (i, x)) (b₁' (i, x)) := by
    intro x
    simpa [p₁', a', b₀', b₁'] using hpoly₁ x
  have hnot' : ¬ ∀ x : Fin 1 → F,
      (p₀' (i, x), p₁' (i, x)) =
        (edgeRule₀ (i, x) (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)),
         edgeRule₁ (i, x) (a' (i, x)) (b₀' (i, x)) (b₁' (i, x))) := by
    simpa [p₀', p₁', a', b₀', b₁'] using hnot
  have hnonzero : q₀ i ≠ 0 ∨ q₁ i ≠ 0 :=
    structuredEdge_nonzero_residual_of_not_edgeCode_at
      edgeRule₀ edgeRule₁ p₀' p₁' a' b₀' b₁' q₀ q₁ i hpoly₀' hpoly₁' hnot'
  have hfield :=
    algebraicTestFieldView_edgeComponentDistance_avg_ge_claim83_at_of_univariate_identity
      (Y := Y) (h := h) assignment constraint direction pivot nodes nextLayer
      edgeIdentityNeighbor (edgeNudgeNeighbor edgeNudge)
      edgeRule₀ edgeRule₁ i p₀' p₁' a' b₀' b₁' q₀ q₁
      hclose₀ hclose₁ hclose₂ hclose₃ hclose₄ hpoly₀' hpoly₁' hdeg₀ hdeg₁ hnonzero hroot
  have hword : ∀ (r : AlgebraicTestRandom F Y l 0 h pivot) (q : Fin 5 × F),
      algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          edgeIdentityNeighbor (edgeNudgeNeighbor edgeNudge) r
          (Sum.inr (Sum.inl (i, q.1, q.2))) =
        decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r
              (Sum.inr (Sum.inl
                (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i q.2 q.1))))
          (bundledPhysicalAlgebraicEdgeSlot nextLayer i q.1) := by
    intro r q
    have hq :=
      bundledPhysicalAlgebraicFieldView_n0_eq_algebraicTestFieldView_of_decoded
        assignment constraint 1 direction pivot nodes nextLayer edgeFlag edgeNudge r decodedAt
        hphysical (Sum.inr (Sum.inl (i, q.1, q.2)))
    simpa [bundledPhysicalAlgebraicFieldView, bundledPhysicalAlgebraicPoint] using hq.symm
  refine hfield.trans (le_of_eq ?_)
  apply congrArg Probability.avg
  funext r
  exact congrArg
    (distanceToCode (bundledPhysicalAlgebraicEdgeComponentCode pivot edgeRule₀ edgeRule₁ r i))
    (funext fun q => hword r q)

set_option maxHeartbeats 16000000 in
/-- **The four-way case analysis on the branch mass.**  In each case of the soundness analysis
(a table far from low degree, the terminal case, a Zero-Propagation violation, an Edge violation),
the average of the branch mass (`|F|` times the Low-Degree, Edge and Identity distances plus
`|zeroPropagationQueryIndex F h| / 2` times the Zero-Propagation distance) is at least the
corresponding bound: `|F| * 8ε`, `|F| * (1 - 9ε)`, the Zero-Propagation bound, or
`|F| * (1/l) * (1 - 41ε)/5`. -/
theorem bundledPhysicalAlgebraicVerifier_branchMass_avg_ge_of_corrected_alternatives
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h d assignmentDegree constraintDegree : ℕ} {ε : ℝ}
    (hl : 0 < l)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (A : Fin l → MvPolynomial (Fin 1) F)
    (P : Fin l → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F)
    (hdegree : ∀ i j b, (P i j b).totalDegree ≤ d)
    (hbranch :
      ((∃ i,
        (8 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin 1 → F) → F |
              ∃ Q : MvPolynomial (Fin 1) F,
                Q.totalDegree ≤ assignmentDegree ∧
                  v = fun x => MvPolynomial.eval x Q} (assignment i)) ∨
      (∃ i j b,
        (8 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin 1 → F) → F |
              ∃ Q : MvPolynomial (Fin 1) F,
                Q.totalDegree ≤ constraintDegree ∧
                  v = fun x => MvPolynomial.eval x Q} (constraint i j b))) ∨
      commonTwoIndexTerminalAlternative ε constraint P ∨
      (∃ (i : Fin l) (j : Fin 1) (b : Fin 2),
        relativeDistance (constraint i j.succ b)
            (fun x => MvPolynomial.eval x (P i j.succ b)) ≤ 8 * ε ∧
        relativeDistance (constraint i j.castSucc b)
            (fun x => MvPolynomial.eval x (P i j.castSucc b)) ≤ 8 * ε ∧
        ¬ zeroPropagationEquation nodes j
            (fun x => MvPolynomial.eval x (P i j.castSucc b))
            (fun x => MvPolynomial.eval x (P i j.succ b))) ∨
      (∃ (i : Fin l) (q₀ q₁ : Fin l → Polynomial F),
        relativeDistance (constraint i 0 0)
            (fun x => MvPolynomial.eval x (P i 0 0)) ≤ 8 * ε ∧
        relativeDistance (constraint i 0 1)
            (fun x => MvPolynomial.eval x (P i 0 1)) ≤ 8 * ε ∧
        relativeDistance (assignment i)
            (fun x => MvPolynomial.eval x (A i)) ≤ 8 * ε ∧
        Probability.eventProb (fun x : Fin 1 → F =>
          bundledFieldOracle assignment constraint (edgeIdentityNeighbor i x)
              (assignmentSlot (nextLayer i)) ≠
            MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i))) ≤ 8 * ε ∧
        Probability.eventProb (fun x : Fin 1 → F =>
          bundledFieldOracle assignment constraint (edgeNudgeNeighbor edgeNudge i x)
              (assignmentSlot (nextLayer i)) ≠
            MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i))) ≤ 8 * ε ∧
        (¬ ∀ x : Fin 1 → F,
          (MvPolynomial.eval x (P i 0 0), MvPolynomial.eval x (P i 0 1)) =
            (edgeRule₀ (i, x) (MvPolynomial.eval x (A i))
              (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
              (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i))),
             edgeRule₁ (i, x) (MvPolynomial.eval x (A i))
              (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
              (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i))))) ∧
        (∀ x : Fin 1 → F,
          (q₀ i).eval (x 0) =
            MvPolynomial.eval x (P i 0 0) -
              edgeRule₀ (i, x) (MvPolynomial.eval x (A i))
                (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
                (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i)))) ∧
        (∀ x : Fin 1 → F,
          (q₁ i).eval (x 0) =
            MvPolynomial.eval x (P i 0 1) -
              edgeRule₁ (i, x) (MvPolynomial.eval x (A i))
                (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
                (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i)))) ∧
        (q₀ i).natDegree ≤ d ∧ (q₁ i).natDegree ≤ d))
    (hroot : (d : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1)
    (hphysical : ∀ x,
      bundledPhysicalFieldOracle 1 assignment constraint x = decodedAt x) :
    let branchMass : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
      (Fintype.card F : ℝ) *
          distanceToCode
            (bundledLowDegreeCode (F := F) (l := l) (m := 1)
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
            (fun t : F =>
              decodedAt
                (bundledPhysicalAlgebraicPoint direction pivot nodes r
                  (Sum.inl t))) +
        (Fintype.card F : ℝ) *
          distanceToCode
            {view : edgeQuerySlot F l → F |
              algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
            (fun q : edgeQuerySlot F l =>
              decodedAt
                (bundledPhysicalAlgebraicPoint direction pivot nodes r
                  (Sum.inr (Sum.inl (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge q.1 q.2.2 q.2.1))))
                (bundledPhysicalAlgebraicEdgeSlot nextLayer q.1 q.2.1)) +
        (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 *
          distanceToCode
            {view : zeroPropagationQueryIndex F h → F |
              algebraicZeroPropagationAccepts d nodes view}
            (bundledPhysicalAlgebraicZeroFieldProjection pivot r
              (fun q =>
                decodedAt
                  (bundledPhysicalAlgebraicPoint direction pivot nodes r
                    (Sum.inr (Sum.inr (Sum.inl q)))))) +
        (Fintype.card F : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicIdentityAcceptingCode (l := l) (n := 0) F)
            (fun t : F =>
              decodedAt
                (bundledPhysicalAlgebraicPoint direction pivot nodes r
                  (Sum.inr (Sum.inr (Sum.inr t)))))
    ((Fintype.card F : ℝ) * (8 * ε) ≤ Probability.avg branchMass ∨
      (Fintype.card F : ℝ) *
          (1 - 9 * ε) ≤
        Probability.avg branchMass ∨
      ((Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2) *
          ((1 / (Fintype.card (Fin l × Fin 2) : ℝ)) *
            ((Fintype.card (Fin 2 × F) : ℝ) /
              (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
            ((1 - 19 * ε) / 2)) ≤ Probability.avg branchMass ∨
      (Fintype.card F : ℝ) *
          ((1 / (Fintype.card (Fin l) : ℝ)) * ((1 - 41 * ε) / 5)) ≤
        Probability.avg branchMass) := by
  classical
  let dLow : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
    distanceToCode
      (bundledLowDegreeCode (F := F) (l := l) (m := 1)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
      (fun t : F =>
        decodedAt
          (bundledPhysicalAlgebraicPoint direction pivot nodes r
            (Sum.inl t)))
  let dEdge : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
    distanceToCode
      {view : edgeQuerySlot F l → F |
        algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
      (fun q : edgeQuerySlot F l =>
        decodedAt
          (bundledPhysicalAlgebraicPoint direction pivot nodes r
            (Sum.inr (Sum.inl (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge q.1 q.2.2 q.2.1))))
          (bundledPhysicalAlgebraicEdgeSlot nextLayer q.1 q.2.1))
  let dZero : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
    distanceToCode
      {view : zeroPropagationQueryIndex F h → F |
        algebraicZeroPropagationAccepts d nodes view}
      (bundledPhysicalAlgebraicZeroFieldProjection pivot r
        (fun q =>
          decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r
              (Sum.inr (Sum.inr (Sum.inl q))))))
  let dIdentity : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
    distanceToCode
      (bundledPhysicalAlgebraicIdentityAcceptingCode (l := l) (n := 0) F)
      (fun t : F =>
        decodedAt
          (bundledPhysicalAlgebraicPoint direction pivot nodes r
            (Sum.inr (Sum.inr (Sum.inr t)))))
  let lowMass : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
    (Fintype.card F : ℝ) * dLow r
  let edgeMass : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
    (Fintype.card F : ℝ) * dEdge r
  let zeroMass : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
    (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 * dZero r
  let identityMass : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
    (Fintype.card F : ℝ) * dIdentity r
  let branchMass : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
    lowMass r + edgeMass r + zeroMass r + identityMass r
  change
    ((Fintype.card F : ℝ) * (8 * ε) ≤ Probability.avg branchMass ∨
      (Fintype.card F : ℝ) *
          (1 - 9 * ε) ≤
        Probability.avg branchMass ∨
      ((Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2) *
          ((1 / (Fintype.card (Fin l × Fin 2) : ℝ)) *
            ((Fintype.card (Fin 2 × F) : ℝ) /
              (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
            ((1 - 19 * ε) / 2)) ≤ Probability.avg branchMass ∨
      (Fintype.card F : ℝ) *
          ((1 / (Fintype.card (Fin l) : ℝ)) * ((1 - 41 * ε) / 5)) ≤
        Probability.avg branchMass)
  have hnonnegLow : ∀ r, 0 ≤ lowMass r := by
    intro r
    exact mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
  have hnonnegEdge : ∀ r, 0 ≤ edgeMass r := by
    intro r
    exact mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
  have hnonnegZero : ∀ r, 0 ≤ zeroMass r := by
    intro r
    exact mul_nonneg (by positivity) (distanceToCode_nonneg _ _)
  have hnonnegIdentity : ∀ r, 0 ≤ identityMass r := by
    intro r
    exact mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
  have hLowLift : ∀ lower : ℝ,
      lower ≤ Probability.avg lowMass → lower ≤ Probability.avg branchMass := by
    intro lower hlow
    apply hlow.trans
    apply Probability.avg_le_avg
    intro r
    dsimp [branchMass]
    linarith [hnonnegEdge r, hnonnegZero r, hnonnegIdentity r]
  have hEdgeLift : ∀ lower : ℝ,
      lower ≤ Probability.avg edgeMass → lower ≤ Probability.avg branchMass := by
    intro lower hedge
    apply hedge.trans
    apply Probability.avg_le_avg
    intro r
    dsimp [branchMass]
    linarith [hnonnegLow r, hnonnegZero r, hnonnegIdentity r]
  have hZeroLift : ∀ lower : ℝ,
      lower ≤ Probability.avg zeroMass → lower ≤ Probability.avg branchMass := by
    intro lower hzero
    apply hzero.trans
    apply Probability.avg_le_avg
    intro r
    dsimp [branchMass]
    linarith [hnonnegLow r, hnonnegEdge r, hnonnegIdentity r]
  have hIdentityLift : ∀ lower : ℝ,
      lower ≤ Probability.avg identityMass → lower ≤ Probability.avg branchMass := by
    intro lower hidentity
    apply hidentity.trans
    apply Probability.avg_le_avg
    intro r
    dsimp [branchMass]
    linarith [hnonnegLow r, hnonnegEdge r, hnonnegZero r]
  rcases hbranch with hlow | hbranch
  · left
    apply hLowLift
    have hlow' :=
      bundledPhysicalAlgebraicVerifier_lowDegreeDistance_avg_ge_of_global_decode
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        hl direction pivot hdir assignment constraint nodes nextLayer edgeFlag edgeNudge decodedAt
        hphysical hlow
    calc
      (Fintype.card F : ℝ) * (8 * ε) ≤
          (Fintype.card F : ℝ) * Probability.avg dLow := hlow'
      _ = Probability.avg lowMass := by rw [Probability.avg_mul_left]
  · rcases hbranch with hterminal | hbranch
    · right
      left
      apply hIdentityLift
      have hidentity :=
        bundledPhysicalAlgebraicVerifier_identityDistance_avg_ge_of_terminal
          hl assignment constraint direction pivot nodes nextLayer edgeFlag edgeNudge P hdegree
          hterminal hroot decodedAt hphysical
      calc
        (Fintype.card F : ℝ) * (1 - 9 * ε) ≤
            (Fintype.card F : ℝ) * Probability.avg dIdentity := by
              simpa [dIdentity] using
                (mul_le_mul_of_nonneg_left hidentity (Nat.cast_nonneg _))
        _ = Probability.avg identityMass := by rw [Probability.avg_mul_left]
    · rcases hbranch with hzero | hedge
      · right
        right
        left
        apply hZeroLift
        have hzero' :=
          bundledPhysicalAlgebraicVerifier_zeroDistance_avg_ge_of_corrected_alternative
            hl assignment constraint direction pivot nodes nextLayer edgeFlag edgeNudge P hdegree
            hzero hroot decodedAt hphysical
        calc
          ((Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2) *
              ((1 / (Fintype.card (Fin l × Fin 2) : ℝ)) *
                ((Fintype.card (Fin 2 × F) : ℝ) /
                  (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
                ((1 - 19 * ε) / 2)) ≤
              ((Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2) *
                Probability.avg dZero := by
                  exact mul_le_mul_of_nonneg_left hzero' (by positivity)
          _ = Probability.avg zeroMass := by rw [Probability.avg_mul_left]
      · right
        right
        right
        apply hEdgeLift
        have hedge' :=
          bundledPhysicalAlgebraicVerifier_edgeDistance_avg_ge_of_corrected_alternative
            hl assignment constraint direction pivot nodes nextLayer edgeFlag edgeNudge
            edgeRule₀ edgeRule₁ A P hedge hroot decodedAt hphysical
        calc
          (Fintype.card F : ℝ) *
              ((1 / (Fintype.card (Fin l) : ℝ)) * ((1 - 41 * ε) / 5)) ≤
              (Fintype.card F : ℝ) * Probability.avg dEdge := by
                exact hedge'
          _ = Probability.avg edgeMass := by rw [Probability.avg_mul_left]

set_option maxHeartbeats 12000000 in
/-- **Undiluted zero-propagation branch on the physical carrier.**

Same as `bundledPhysicalAlgebraicVerifier_zeroDistance_avg_ge_of_corrected_alternative`, but the
certified distance is that of the violating component `(i, b)` rather than of the component
`AlgebraicTestRandom.zeroLine` happens to sample, so Claim 8.4's `(1 - 19ε)/2` survives with no
`1 / (2l)`.  This is sound precisely because
`bundledPhysicalAlgebraicZeroPropagationAccepts` is the paper's all-component Robust Zero
Propagation Test. -/
theorem bundledPhysicalAlgebraicVerifier_zeroComponentDistance_avg_ge_of_corrected_alternative
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h d : ℕ} {ε : ℝ}
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (P : Fin l → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F)
    (hdegree : ∀ i j b, (P i j b).totalDegree ≤ d)
    (hzero :
      ∃ (i : Fin l) (j : Fin 1) (b : Fin 2),
        relativeDistance (constraint i j.succ b)
            (fun x => MvPolynomial.eval x (P i j.succ b)) ≤ 8 * ε ∧
        relativeDistance (constraint i j.castSucc b)
            (fun x => MvPolynomial.eval x (P i j.castSucc b)) ≤ 8 * ε ∧
        ¬ zeroPropagationEquation nodes j
            (fun x => MvPolynomial.eval x (P i j.castSucc b))
            (fun x => MvPolynomial.eval x (P i j.succ b)))
    (hroot : (d : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1)
    (hphysical : ∀ x,
      bundledPhysicalFieldOracle 1 assignment constraint x = decodedAt x) :
    ∃ (i : Fin l) (b : Fin 2),
      ((Fintype.card (Fin 2 × F) : ℝ) /
          (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
          ((1 - 19 * ε) / 2) ≤
        Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
          distanceToCode
            {w : zeroPropagationQueryIndex F h → F |
              algebraicZeroPropagationAccepts d nodes w}
            (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b
              (fun q => decodedAt
                (bundledPhysicalAlgebraicPoint direction pivot nodes r
                  (Sum.inr (Sum.inr (Sum.inl q))))))) := by
  classical
  rcases hzero with ⟨i, j, b, hcurr, hprev, hfail⟩
  have hj : j = (0 : Fin 1) := Fin.eq_zero j
  subst j
  refine ⟨i, b, ?_⟩
  let : Nonempty (Fin l) := ⟨i⟩
  let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨fun _ => 0, by simp⟩⟩⟩
  let : Nonempty (AlgebraicTestRandom F Y l 0 h pivot) :=
    ⟨{ lowLine := Classical.choice inferInstance
       edgeFiber := fun _ => 0
       zeroLine := ⟨0, ⟨i, ⟨0, ⟨fun _ => 0, by simp⟩⟩⟩⟩
       identityFiber := fun _ => 0 }⟩
  have hnonidentity : ∃ t : F,
      (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
        (P i (1 : Fin (1 + 1)) b)).eval t ≠
      (zeroPropagationInterpolant
        (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
          (P i (0 : Fin (1 + 1)) b)) nodes).eval t := by
    by_contra hnone
    push Not at hnone
    apply hfail
    intro x
    have hx : x = (fun _ : Fin 1 => x 0) := by
      funext k
      fin_cases k
      rfl
    rw [hx]
    have heq := hnone (x 0)
    rw [canonicalLineRestriction_eval] at heq
    have heval := eval_zeroPropagationInterpolant
      (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
        (P i (0 : Fin (1 + 1)) b)) nodes (x 0)
    rw [heval] at heq
    have hnode : ∀ k : Fin h,
        (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
          (P i (0 : Fin (1 + 1)) b)).eval (nodes k) =
          MvPolynomial.eval (fun _ : Fin 1 => nodes k)
            (P i (0 : Fin (1 + 1)) b) := by
      intro k
      rw [canonicalLineRestriction_eval]
      simp
    have hsum :
        (∑ k : Fin h,
          (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
            (P i (0 : Fin (1 + 1)) b)).eval (nodes k) * (x 0) ^ (k : ℕ)) =
        ∑ k : Fin h,
          (MvPolynomial.eval (fun _ : Fin 1 => nodes k)
            (P i (0 : Fin (1 + 1)) b)) * (x 0) ^ (k : ℕ) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hnode k]
    have hupdate : ∀ k : Fin h,
        (fun _ : Fin 1 => nodes k) = Function.update (fun _ : Fin 1 => x 0) 0 (nodes k) := by
      intro k
      funext z
      fin_cases z
      simp [Function.update]
    rw [hsum] at heq
    simpa [hupdate, zeroPropagationEquation] using heq
  have hfixed := zeroPropagationFieldView_distance_ge_claim84_at
    assignment constraint nodes i b P (fun j b' => hdegree i j b')
    (by simpa using hprev) (by simpa using hcurr) hnonidentity hroot
  have hword : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      bundledPhysicalAlgebraicZeroComponentProjection pivot r i b
          (fun q => decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r
              (Sum.inr (Sum.inr (Sum.inl q))))) =
        zeroPropagationFieldViewOfRandom assignment constraint nodes
          (⟨0, ⟨i, ⟨b, ⟨fun _ : Fin 1 => 0, by simp⟩⟩⟩⟩ :
            zeroPropagationRandom F l 1) := by
    intro r
    have hshift (k : ℕ) (x : Fin 1 → F) :
        rightCyclicShiftIterate k x = x := by
      change (rightCyclicShift (F := F))^[k] x = x
      have hright : rightCyclicShift (F := F) (m := 1) = id := by
        funext x
        funext j
        fin_cases j
        rfl
      rw [hright]
      simp
    have hview : ∀ x : Fin 1 → F,
        decodedAt x = bundledFieldOracle assignment constraint x := by
      intro x
      calc
        decodedAt x = bundledPhysicalFieldOracle 1 assignment constraint x :=
          (hphysical x).symm
        _ = bundledFieldOracle assignment constraint x := by
          funext s
          cases s with
          | inl s => simp [bundledPhysicalFieldOracle, bundledFieldOracle, hshift]
          | inr s =>
              rcases s with ⟨i', j', b'⟩
              simp [bundledPhysicalFieldOracle, bundledFieldOracle, hshift]
    rcases r with ⟨lowLine, edgeFiber, ⟨jz, ⟨iz, ⟨bz, base⟩⟩⟩, identityFiber⟩
    have hjz : jz = (0 : Fin 1) := Fin.eq_zero jz
    subst jz
    have hbase : base = (⟨fun _ : Fin 1 => 0, by simp⟩ : axisLineBase F 1 0) := by
      apply Subtype.ext
      funext x
      fin_cases x
      simpa using base.property
    subst base
    funext q
    cases q with
    | inl q =>
        rcases q with ⟨side, t⟩
        simp [bundledPhysicalAlgebraicZeroComponentProjection,
          bundledPhysicalAlgebraicZeroComponentCoordinate,
          bundledPhysicalAlgebraicPoint, zeroPropagationFieldViewOfRandom,
          zeroPropagationFieldView, hview]
    | inr k =>
        simp [bundledPhysicalAlgebraicZeroComponentProjection,
          bundledPhysicalAlgebraicZeroComponentCoordinate,
          bundledPhysicalAlgebraicPoint, zeroPropagationFieldViewOfRandom,
          zeroPropagationFieldView, hview]
  calc
    ((Fintype.card (Fin 2 × F) : ℝ) /
          (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
        ((1 - 19 * ε) / 2) ≤
        distanceToCode
          {w : zeroPropagationQueryIndex F h → F |
            algebraicZeroPropagationAccepts d nodes w}
          (zeroPropagationFieldViewOfRandom assignment constraint nodes
            (⟨0, ⟨i, ⟨b, ⟨fun _ : Fin 1 => 0, by simp⟩⟩⟩⟩ :
              zeroPropagationRandom F l 1)) := hfixed
    _ = Probability.avg (fun _ : AlgebraicTestRandom F Y l 0 h pivot =>
        distanceToCode
          {w : zeroPropagationQueryIndex F h → F |
            algebraicZeroPropagationAccepts d nodes w}
          (zeroPropagationFieldViewOfRandom assignment constraint nodes
            (⟨0, ⟨i, ⟨b, ⟨fun _ : Fin 1 => 0, by simp⟩⟩⟩⟩ :
              zeroPropagationRandom F l 1))) := by
      rw [Probability.avg_const]
    _ = _ := by
      apply congrArg Probability.avg
      funext r
      exact congrArg
        (distanceToCode {w : zeroPropagationQueryIndex F h → F |
          algebraicZeroPropagationAccepts d nodes w}) (hword r).symm

set_option maxHeartbeats 16000000 in
/-- **The four-way case analysis on the per-component branch mass.**

Same case analysis as `bundledPhysicalAlgebraicVerifier_branchMass_avg_ge_of_corrected_alternatives`,
but the Edge, Zero-Propagation and Identity terms of the branch mass are the distances of a single
component `(i, b)`.  The Edge bound becomes `|F| * (1 - 41ε)/5` instead of
`|F| * (1/l) * (1 - 41ε)/5`, and the Zero-Propagation bound keeps Claim 8.4's `(1 - 19ε)/2` without
the factor `1 / (2l)`
(`bundledPhysicalAlgebraicVerifier_zeroComponentDistance_avg_ge_of_corrected_alternative`); the
Low-Degree and Identity bounds are unchanged. -/
theorem bundledPhysicalAlgebraicVerifier_componentBranchMass_avg_ge_of_corrected_alternatives
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h d assignmentDegree constraintDegree : ℕ} {ε : ℝ}
    (hl : 0 < l)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (A : Fin l → MvPolynomial (Fin 1) F)
    (P : Fin l → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F)
    (hdegree : ∀ i j b, (P i j b).totalDegree ≤ d)
    (hbranch :
      ((∃ i,
        (8 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin 1 → F) → F |
              ∃ Q : MvPolynomial (Fin 1) F,
                Q.totalDegree ≤ assignmentDegree ∧
                  v = fun x => MvPolynomial.eval x Q} (assignment i)) ∨
      (∃ i j b,
        (8 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin 1 → F) → F |
              ∃ Q : MvPolynomial (Fin 1) F,
                Q.totalDegree ≤ constraintDegree ∧
                  v = fun x => MvPolynomial.eval x Q} (constraint i j b))) ∨
      commonTwoIndexTerminalAlternative ε constraint P ∨
      (∃ (i : Fin l) (j : Fin 1) (b : Fin 2),
        relativeDistance (constraint i j.succ b)
            (fun x => MvPolynomial.eval x (P i j.succ b)) ≤ 8 * ε ∧
        relativeDistance (constraint i j.castSucc b)
            (fun x => MvPolynomial.eval x (P i j.castSucc b)) ≤ 8 * ε ∧
        ¬ zeroPropagationEquation nodes j
            (fun x => MvPolynomial.eval x (P i j.castSucc b))
            (fun x => MvPolynomial.eval x (P i j.succ b))) ∨
      (∃ (i : Fin l) (q₀ q₁ : Fin l → Polynomial F),
        relativeDistance (constraint i 0 0)
            (fun x => MvPolynomial.eval x (P i 0 0)) ≤ 8 * ε ∧
        relativeDistance (constraint i 0 1)
            (fun x => MvPolynomial.eval x (P i 0 1)) ≤ 8 * ε ∧
        relativeDistance (assignment i)
            (fun x => MvPolynomial.eval x (A i)) ≤ 8 * ε ∧
        Probability.eventProb (fun x : Fin 1 → F =>
          bundledFieldOracle assignment constraint (edgeIdentityNeighbor i x)
              (assignmentSlot (nextLayer i)) ≠
            MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i))) ≤ 8 * ε ∧
        Probability.eventProb (fun x : Fin 1 → F =>
          bundledFieldOracle assignment constraint (edgeNudgeNeighbor edgeNudge i x)
              (assignmentSlot (nextLayer i)) ≠
            MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i))) ≤ 8 * ε ∧
        (¬ ∀ x : Fin 1 → F,
          (MvPolynomial.eval x (P i 0 0), MvPolynomial.eval x (P i 0 1)) =
            (edgeRule₀ (i, x) (MvPolynomial.eval x (A i))
              (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
              (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i))),
             edgeRule₁ (i, x) (MvPolynomial.eval x (A i))
              (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
              (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i))))) ∧
        (∀ x : Fin 1 → F,
          (q₀ i).eval (x 0) =
            MvPolynomial.eval x (P i 0 0) -
              edgeRule₀ (i, x) (MvPolynomial.eval x (A i))
                (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
                (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i)))) ∧
        (∀ x : Fin 1 → F,
          (q₁ i).eval (x 0) =
            MvPolynomial.eval x (P i 0 1) -
              edgeRule₁ (i, x) (MvPolynomial.eval x (A i))
                (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
                (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i)))) ∧
        (q₀ i).natDegree ≤ d ∧ (q₁ i).natDegree ≤ d))
    (hroot : (d : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1)
    (hphysical : ∀ x,
      bundledPhysicalFieldOracle 1 assignment constraint x = decodedAt x) :
    ∃ (i : Fin l) (b : Fin 2),
      let branchMass : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
        (Fintype.card F : ℝ) *
            distanceToCode
              (bundledLowDegreeCode (F := F) (l := l) (m := 1)
                (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
              (fun t : F =>
                decodedAt
                  (bundledPhysicalAlgebraicPoint direction pivot nodes r
                    (Sum.inl t))) +
          (Fintype.card F : ℝ) *
            distanceToCode
              (bundledPhysicalAlgebraicEdgeComponentCode pivot edgeRule₀ edgeRule₁ r i)
              (fun q : Fin 5 × F =>
                decodedAt
                    (bundledPhysicalAlgebraicPoint direction pivot nodes r
                      (Sum.inr (Sum.inl
                        (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i q.2 q.1))))
                  (bundledPhysicalAlgebraicEdgeSlot nextLayer i q.1)) +
          (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 *
            distanceToCode
              {w : zeroPropagationQueryIndex F h → F |
                algebraicZeroPropagationAccepts d nodes w}
              (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b
                (fun q =>
                  decodedAt
                    (bundledPhysicalAlgebraicPoint direction pivot nodes r
                      (Sum.inr (Sum.inr (Sum.inl q)))))) +
          (Fintype.card F : ℝ) *
            distanceToCode ({fun _ => 0} : Set (F → F))
              (fun t : F =>
                decodedAt
                    (bundledPhysicalAlgebraicPoint direction pivot nodes r
                      (Sum.inr (Sum.inr (Sum.inr t))))
                  (constraintSlot i (Fin.last 1) b))
      ((Fintype.card F : ℝ) * (8 * ε) ≤ Probability.avg branchMass ∨
        (Fintype.card F : ℝ) * (1 - 9 * ε) ≤ Probability.avg branchMass ∨
        ((Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2) *
            (((Fintype.card (Fin 2 × F) : ℝ) /
                (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
              ((1 - 19 * ε) / 2)) ≤ Probability.avg branchMass ∨
        (Fintype.card F : ℝ) * ((1 - 41 * ε) / 5) ≤ Probability.avg branchMass) := by
  classical
  let dLow : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
    distanceToCode
      (bundledLowDegreeCode (F := F) (l := l) (m := 1)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
      (fun t : F =>
        decodedAt
          (bundledPhysicalAlgebraicPoint direction pivot nodes r
            (Sum.inl t)))
  let dEdge : Fin l → AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun i r =>
    distanceToCode
      (bundledPhysicalAlgebraicEdgeComponentCode pivot edgeRule₀ edgeRule₁ r i)
      (fun q : Fin 5 × F =>
        decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r
              (Sum.inr (Sum.inl
                (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i q.2 q.1))))
          (bundledPhysicalAlgebraicEdgeSlot nextLayer i q.1))
  let dZero : Fin l → Fin 2 → AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun i b r =>
    distanceToCode
      {w : zeroPropagationQueryIndex F h → F |
        algebraicZeroPropagationAccepts d nodes w}
      (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b
        (fun q =>
          decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r
              (Sum.inr (Sum.inr (Sum.inl q))))))
  let dIdentity : Fin l → Fin 2 → AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun i b r =>
    distanceToCode ({fun _ => 0} : Set (F → F))
      (fun t : F =>
        decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r
              (Sum.inr (Sum.inr (Sum.inr t))))
          (constraintSlot i (Fin.last 1) b))
  let lowMass : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
    (Fintype.card F : ℝ) * dLow r
  let edgeMass : Fin l → AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun i r =>
    (Fintype.card F : ℝ) * dEdge i r
  let zeroMass : Fin l → Fin 2 → AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun i b r =>
    (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 * dZero i b r
  let identityMass : Fin l → Fin 2 → AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun i b r =>
    (Fintype.card F : ℝ) * dIdentity i b r
  let branchMass : Fin l → Fin 2 → AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun i b r =>
    lowMass r + edgeMass i r + zeroMass i b r + identityMass i b r
  have hnonnegLow : ∀ r, 0 ≤ lowMass r := by
    intro r
    exact mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
  have hnonnegEdge : ∀ i r, 0 ≤ edgeMass i r := by
    intro i r
    exact mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
  have hnonnegZero : ∀ i b r, 0 ≤ zeroMass i b r := by
    intro i b r
    exact mul_nonneg (by positivity) (distanceToCode_nonneg _ _)
  have hnonnegIdentity : ∀ i b r, 0 ≤ identityMass i b r := by
    intro i b r
    exact mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
  have hLowLift : ∀ (i : Fin l) (b : Fin 2) (lower : ℝ),
      lower ≤ Probability.avg lowMass → lower ≤ Probability.avg (branchMass i b) := by
    intro i b lower hlow
    refine hlow.trans (Probability.avg_le_avg ?_)
    intro r
    dsimp [branchMass]
    linarith [hnonnegEdge i r, hnonnegZero i b r, hnonnegIdentity i b r]
  have hEdgeLift : ∀ (i : Fin l) (b : Fin 2) (lower : ℝ),
      lower ≤ Probability.avg (edgeMass i) → lower ≤ Probability.avg (branchMass i b) := by
    intro i b lower hedge
    refine hedge.trans (Probability.avg_le_avg ?_)
    intro r
    dsimp [branchMass]
    linarith [hnonnegLow r, hnonnegZero i b r, hnonnegIdentity i b r]
  have hZeroLift : ∀ (i : Fin l) (b : Fin 2) (lower : ℝ),
      lower ≤ Probability.avg (zeroMass i b) → lower ≤ Probability.avg (branchMass i b) := by
    intro i b lower hzero
    refine hzero.trans (Probability.avg_le_avg ?_)
    intro r
    dsimp [branchMass]
    linarith [hnonnegLow r, hnonnegEdge i r, hnonnegIdentity i b r]
  have hIdentityLift : ∀ (i : Fin l) (b : Fin 2) (lower : ℝ),
      lower ≤ Probability.avg (identityMass i b) → lower ≤ Probability.avg (branchMass i b) := by
    intro i b lower hidentity
    refine hidentity.trans (Probability.avg_le_avg ?_)
    intro r
    dsimp [branchMass]
    linarith [hnonnegLow r, hnonnegEdge i r, hnonnegZero i b r]
  rcases hbranch with hlow | hbranch
  · refine ⟨⟨0, hl⟩, 0, ?_⟩
    refine Or.inl ?_
    refine hLowLift ⟨0, hl⟩ 0 _ ?_
    have hlow' :=
      bundledPhysicalAlgebraicVerifier_lowDegreeDistance_avg_ge_of_global_decode
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        hl direction pivot hdir assignment constraint nodes nextLayer edgeFlag edgeNudge decodedAt
        hphysical hlow
    calc
      (Fintype.card F : ℝ) * (8 * ε) ≤
          (Fintype.card F : ℝ) * Probability.avg dLow := hlow'
      _ = Probability.avg lowMass := by rw [Probability.avg_mul_left]
  · rcases hbranch with hterminal | hbranch
    · obtain ⟨i, b, hidentity⟩ :=
        bundledPhysicalAlgebraicVerifier_identityComponentDistance_avg_ge_of_terminal
          (Y := Y) (h := h) assignment constraint direction pivot nodes nextLayer
          edgeFlag edgeNudge P hdegree hterminal hroot decodedAt hphysical
      refine ⟨i, b, ?_⟩
      refine Or.inr (Or.inl ?_)
      refine hIdentityLift i b _ ?_
      calc
        (Fintype.card F : ℝ) * (1 - 9 * ε) ≤
            (Fintype.card F : ℝ) * Probability.avg (dIdentity i b) :=
          mul_le_mul_of_nonneg_left hidentity (Nat.cast_nonneg _)
        _ = Probability.avg (identityMass i b) := by rw [Probability.avg_mul_left]
    · rcases hbranch with hzero | hedge
      · obtain ⟨i, b, hzero'⟩ :=
          bundledPhysicalAlgebraicVerifier_zeroComponentDistance_avg_ge_of_corrected_alternative
            (Y := Y) (h := h) assignment constraint direction pivot nodes P hdegree
            hzero hroot decodedAt hphysical
        refine ⟨i, b, ?_⟩
        refine Or.inr (Or.inr (Or.inl ?_))
        refine hZeroLift i b _ ?_
        calc
          ((Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2) *
              (((Fintype.card (Fin 2 × F) : ℝ) /
                  (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
                ((1 - 19 * ε) / 2)) ≤
              ((Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2) *
                Probability.avg (dZero i b) :=
            mul_le_mul_of_nonneg_left hzero' (by positivity)
          _ = Probability.avg (zeroMass i b) := by rw [Probability.avg_mul_left]
      · obtain ⟨i, hedge'⟩ :=
          bundledPhysicalAlgebraicVerifier_edgeComponentDistance_avg_ge_of_corrected_alternative
            (Y := Y) (h := h) assignment constraint direction pivot nodes nextLayer
            edgeFlag edgeNudge edgeRule₀ edgeRule₁ A P hedge hroot decodedAt hphysical
        refine ⟨i, 0, ?_⟩
        refine Or.inr (Or.inr (Or.inr ?_))
        refine hEdgeLift i 0 _ ?_
        calc
          (Fintype.card F : ℝ) * ((1 - 41 * ε) / 5) ≤
              (Fintype.card F : ℝ) * Probability.avg (dEdge i) :=
            mul_le_mul_of_nonneg_left hedge' (Nat.cast_nonneg _)
          _ = Probability.avg (edgeMass i) := by rw [Probability.avg_mul_left]

/-- The quantitative malformed branch and the globally reconstructed valid branch share the same
nearest-decoded proof table.  This is the physical proof-side split before the input branch is
combined. -/
theorem bundledPhysicalAlgebraicVerifier_malformed_or_valid_global
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h bundleBits : ℕ}
    (hl : 0 < l)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits) (hA : 0 < bundleBits)
    (hQ : 0 < bundledPhysicalAlgebraicQueryCount F h)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (z : Fin (binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hC : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      ({w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
        (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
          assignment constraint).acceptLocal () r w}).Nonempty) :
    let V := bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    let rawProof : Fin (bundledProofLength F 1) → Fin (2 ^ bundleBits) := fun p =>
      Fin.ofBits (binaryDecodedProofNearest (zeroInputBinaryProof z) p)
    (spielmanRobustFactor bundleBits *
        ((1 : ℝ) / bundledPhysicalAlgebraicQueryCount F h) ≤
          Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
            zeroInputBinaryLocalDistToAccept (zeroInputSymbolLift V hbits) hA z r)) ∨
      (∃ assignment' : Fin l → (Fin 1 → F) → F,
        ∃ constraint' : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F,
          (∀ x,
            fieldSymbolDecode (F := bundledProofAlphabet F l 1)
              (rawProof (bundledProofPosition x)) =
                some (bundledPhysicalFieldOracle 1 assignment' constraint' x)) ∧
          (∀ x,
            fieldSymbolEncode hcard (bundledPhysicalFieldOracle 1 assignment' constraint' x) =
              rawProof (bundledProofPosition x))) := by
  classical
  let V := bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
    constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let rawProof : Fin (bundledProofLength F 1) → Fin (2 ^ bundleBits) := fun p =>
    Fin.ofBits (binaryDecodedProofNearest (zeroInputBinaryProof z) p)
  dsimp only
  rcases bundledPhysicalProof_unbundle_or_invalid hcard 1 rawProof with hbad | hvalid
  · left
    simpa [V, rawProof] using
      (bundledPhysicalMalformed_binaryLocalDistance_avg_ge_of_malformed
        hl hcard hbits hA hQ direction pivot assignmentDegree constraintDegree nodes nextLayer
          edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z hdir hbad hC)
  · right
    rcases hvalid with ⟨assignment', constraint', hdecode, hencode⟩
    refine ⟨assignment', constraint', ?_, ?_⟩
    · simpa [rawProof] using hdecode
    · simpa [rawProof] using hencode

end

end
end PCP.BGHSV04
