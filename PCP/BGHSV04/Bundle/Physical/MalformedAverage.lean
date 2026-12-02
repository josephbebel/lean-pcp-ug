import PCP.BGHSV04.Bundle.Physical.MalformedDistance
import PCP.BGHSV04.LowDegree.AverageAssembly

/-!
# Low-degree coverage of malformed physical symbols

For the one-dimensional ambient space (`n = 0`) of the algebraic test, a nonzero canonical
direction makes the sampled Low-Degree line surjective onto the ambient point space.  So every
random sample queries a given malformed proof position, and the fixed-query bound
`bundledPhysicalMalformed_localDistance_ge` becomes a bound on the average local distance over all
random samples, without enlarging the physical query carrier.  The last theorem transfers the
bound to the binary ECC-encoded proof.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.RobustLTC

noncomputable section

/-- If the Low-Degree line of `r` has nonzero direction and the proof symbol at ambient point `x`
does not decode, then the local view at `r` has distance at least `1 / |Q|` from the local
accepting code: the line passes through `x`, so some query reads the malformed symbol. -/
theorem bundledPhysicalMalformed_localDistance_ge_of_lowDegreeCoverage
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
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
    (proof : Fin (bundledProofLength F 1) → Fin (2 ^ bundleBits))
    (x : Fin 1 → F)
    (hdir : direction r.lowLine.1 (pivot r.lowLine.1) ≠ 0)
    (hbad : fieldSymbolDecode (F := bundledProofAlphabet F l 1)
      (proof (bundledProofPosition x)) = none)
    (hC : ({w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
      (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
        constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
        assignment constraint).acceptLocal () r w}).Nonempty) :
    (1 : ℝ) / bundledPhysicalAlgebraicQueryCount F h ≤
      distanceToCode
        {w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
          (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
            assignment constraint).acceptLocal () r w}
        ((bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
          assignment constraint).localView () proof r) := by
  obtain ⟨t, ht⟩ :=
    canonicalLinePoint_surjective_dim_one direction pivot r.lowLine hdir x
  have hbad' : fieldSymbolDecode (F := bundledProofAlphabet F l 1)
      (proof (bundledProofPosition
        (bundledPhysicalAlgebraicPoint direction pivot nodes r
          (Sum.inl t)))) = none := by
    simpa [bundledPhysicalAlgebraicPoint, ht] using hbad
  exact bundledPhysicalMalformed_localDistance_ge
    hcard hQ direction pivot assignmentDegree constraintDegree nodes nextLayer
      edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint r proof (Sum.inl t)
      hbad' hC

/-- If every canonical line has nonzero direction and the proof symbol at ambient point `x` does not
decode, then the average over random samples of the local distance to the accepting code is at
least `1 / |Q|`. -/
theorem bundledPhysicalMalformed_localDistance_avg_ge
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h bundleBits : ℕ}
    (hl : 0 < l)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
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
    (proof : Fin (bundledProofLength F 1) → Fin (2 ^ bundleBits))
    (x : Fin 1 → F)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hbad : fieldSymbolDecode (F := bundledProofAlphabet F l 1)
      (proof (bundledProofPosition x)) = none)
    (hC : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      ({w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
        (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
          assignment constraint).acceptLocal () r w}).Nonempty) :
    (1 : ℝ) / bundledPhysicalAlgebraicQueryCount F h ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        distanceToCode
          {w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
            (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
              assignment constraint).acceptLocal () r w}
          ((bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
            assignment constraint).localView () proof r)) := by
  let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨fun _ => 0, by simp⟩⟩⟩
  let i₀ : Fin l := ⟨0, hl⟩
  let zeroSample : zeroPropagationRandom F l 1 :=
    ⟨0, ⟨i₀, ⟨0, ⟨fun _ => 0, by simp⟩⟩⟩⟩
  let line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot :=
    Classical.choice (inferInstance :
      Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot))
  let : Nonempty (AlgebraicTestRandom F Y l 0 h pivot) := by
    exact ⟨{
      lowLine := line
      edgeFiber := fun _ => 0
      zeroLine := zeroSample
      identityFiber := fun _ => 0 }⟩
  have hpoint :
      ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
        (1 : ℝ) / bundledPhysicalAlgebraicQueryCount F h ≤
          distanceToCode
            {w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
              (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
                constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
                assignment constraint).acceptLocal () r w}
            ((bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
              assignment constraint).localView () proof r) := by
    intro r
    exact bundledPhysicalMalformed_localDistance_ge_of_lowDegreeCoverage
      hcard hQ direction pivot assignmentDegree constraintDegree nodes nextLayer
        edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint r proof x
        (hdir r.lowLine) hbad (hC r)
  calc
    (1 : ℝ) / bundledPhysicalAlgebraicQueryCount F h =
        Probability.avg (fun _ : AlgebraicTestRandom F Y l 0 h pivot =>
          (1 : ℝ) / bundledPhysicalAlgebraicQueryCount F h) := by
      symm
      exact Probability.avg_const _
    _ ≤ Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        distanceToCode
          {w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
            (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
              assignment constraint).acceptLocal () r w}
          ((bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
            assignment constraint).localView () proof r)) :=
      Probability.avg_le_avg hpoint

/-- If the nearest-codeword decoding of a binary proof `z` has a malformed bundled symbol at some
proof position, then the average over random samples of the binary local distance to acceptance of
the zero-input lifted verifier is at least `spielmanRobustFactor bundleBits / |Q|`.  The malformed
symbol is a fixed physical proof position, read by every random sample through its Low-Degree
line. -/
theorem bundledPhysicalMalformed_binaryLocalDistance_avg_ge_of_malformed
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
    (hbad : ∃ p : Fin (bundledProofLength F 1),
      fieldSymbolDecode (F := bundledProofAlphabet F l 1)
        (Fin.ofBits (binaryDecodedProofNearest (zeroInputBinaryProof z) p)) = none)
    (hC : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      ({w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
        (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
          assignment constraint).acceptLocal () r w}).Nonempty) :
    spielmanRobustFactor bundleBits *
        ((1 : ℝ) / bundledPhysicalAlgebraicQueryCount F h) ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        zeroInputBinaryLocalDistToAccept
          (zeroInputSymbolLift
            (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
              assignment constraint) hbits)
          hA z r) := by
  let rawProof : Fin (bundledProofLength F 1) → Fin (2 ^ bundleBits) := fun p =>
    Fin.ofBits (binaryDecodedProofNearest (zeroInputBinaryProof z) p)
  let V := bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
    constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let M := zeroInputSymbolLift V hbits
  rcases hbad with ⟨p, hp⟩
  let x : Fin 1 → F :=
    (Fintype.equivFin (Fin 1 → F)).symm p
  have hx : bundledProofPosition x = p := by
    simp [x, bundledProofPosition]
  have hbadAt :
      fieldSymbolDecode (F := bundledProofAlphabet F l 1)
        (rawProof (bundledProofPosition x)) = none := by
    rw [hx]
    exact hp
  have hmal := bundledPhysicalMalformed_localDistance_avg_ge
    hl hcard hQ direction pivot assignmentDegree constraintDegree nodes nextLayer
      edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint rawProof x hdir hbadAt hC
  have hmal' :
      (1 : ℝ) / bundledPhysicalAlgebraicQueryCount F h ≤
        Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
          distanceToCode
            {w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
              V.acceptLocal () r w}
            (V.localView () rawProof r)) := by
    simpa [V] using hmal
  have hpoint :
      ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
        spielmanRobustFactor bundleBits *
            distanceToCode
              {w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
                V.acceptLocal () r w}
              (V.localView () rawProof r) ≤
          zeroInputBinaryLocalDistToAccept M hA z r := by
    intro r
    have htransport :=
      zeroInputSymbolLift_decodedLocalDistToAccept_ge_symbolLocalDistance
        V hbits z r (by simpa [V] using hC r)
    have hfactor := zeroInputBinaryLocalDistToAccept_ge_factor_mul_mixed
      M hA hQ z r
    let empty : Fin 0 → Bool := fun i => Fin.elim0 i
    let π := binaryDecodedProofNearest (zeroInputBinaryProof z)
    have hinput :
        binaryExtractInput (zeroInputBinaryProof z) = empty := by
      funext i
      exact Fin.elim0 i
    have hview :
        M.localView () empty π r =
          binaryDecodedLocalViewNearest M hA ()
            (zeroInputBinaryProof z) r := by
      rw [binaryDecodedLocalViewNearest_eq_localView_extracted]
      rw [hinput]
    have hfactor' :
        spielmanRobustFactor bundleBits *
            M.localDistToAccept () (M.localView () empty π r) r ≤
          zeroInputBinaryLocalDistToAccept M hA z r := by
      rw [hview]
      exact hfactor
    have hscaled := mul_le_mul_of_nonneg_left htransport
      (spielmanRobustFactor_nonneg (a := bundleBits))
    calc
      spielmanRobustFactor bundleBits *
            distanceToCode
              {w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
                V.acceptLocal () r w}
              (V.localView () rawProof r) ≤
          spielmanRobustFactor bundleBits *
            M.localDistToAccept () (M.localView () empty π r) r := by
        simpa [M, V, rawProof, empty, π] using hscaled
      _ ≤ zeroInputBinaryLocalDistToAccept M hA z r := hfactor'
  have havg :
      spielmanRobustFactor bundleBits *
          Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
            distanceToCode
              {w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
                V.acceptLocal () r w}
              (V.localView () rawProof r)) ≤
        Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
          zeroInputBinaryLocalDistToAccept M hA z r) := by
    calc
      spielmanRobustFactor bundleBits *
          Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
            distanceToCode
              {w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
                V.acceptLocal () r w}
              (V.localView () rawProof r)) =
          Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
            spielmanRobustFactor bundleBits *
              distanceToCode
                {w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
                  V.acceptLocal () r w}
                (V.localView () rawProof r)) := by
        rw [Probability.avg_mul_left]
      _ ≤ Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
          zeroInputBinaryLocalDistToAccept M hA z r) :=
        Probability.avg_le_avg hpoint
  calc
    spielmanRobustFactor bundleBits *
          ((1 : ℝ) / bundledPhysicalAlgebraicQueryCount F h) ≤
        spielmanRobustFactor bundleBits *
          Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
            distanceToCode
              {w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
                V.acceptLocal () r w}
              (V.localView () rawProof r)) := by
      exact mul_le_mul_of_nonneg_left hmal'
        (spielmanRobustFactor_nonneg (a := bundleBits))
    _ ≤ Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        zeroInputBinaryLocalDistToAccept M hA z r) := havg
    _ = Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        zeroInputBinaryLocalDistToAccept
          (zeroInputSymbolLift
            (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
              assignment constraint) hbits)
          hA z r) := by
      rfl

end

end
end PCP.BGHSV04
