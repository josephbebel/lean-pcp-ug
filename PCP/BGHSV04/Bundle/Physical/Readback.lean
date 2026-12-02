import PCP.BGHSV04.Bundle.Physical.FieldDistance
import PCP.BGHSV04.Bundle.Physical.ProofSplit

/-!
# Valid physical readback in dimension one

The physical bundle stores all assignment and constraint coordinates at one ambient point.  In
the concrete Short-PCP construction the algebraic test uses `n = 0`, so the ambient words have one
coordinate and every cyclic shift in Equation (5) is the identity.  This file shows that, when
every proof symbol decodes to the bundled oracle of some assignment and constraint tables, the
decoded physical field view equals the four-test algebraic field view
`algebraicTestFieldView` of those tables, and hence that physical acceptance yields logical
acceptance.  The physical query carrier is not enlarged.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree

noncomputable section

theorem bundledPhysicalAlgebraicVerifier_localDecode_of_global
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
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
    (proof : Fin (bundledProofLength F (n + 1)) → Fin (2 ^ bundleBits))
    (decodedAt : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1))
    (hdecodeAt : ∀ x,
      fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1))
        (proof (bundledProofPosition x)) = some (decodedAt x))
    (r : AlgebraicTestRandom F Y l n h pivot)
    (q : bundledPhysicalAlgebraicQuerySlot F h) :
    fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1))
      ((bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
        constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
        assignment constraint).localView () proof r
        (Fintype.equivFin (bundledPhysicalAlgebraicQuerySlot F h) q)) =
      some (decodedAt
        (bundledPhysicalAlgebraicPoint direction pivot nodes r q)) := by
  simpa [PCP.QueryPCPVerifier.localView, bundledPhysicalAlgebraicVerifier,
    bundledPhysicalAlgebraicQueryPosition] using
    hdecodeAt (bundledPhysicalAlgebraicPoint direction pivot nodes r q)

/-- For `n = 0`, if the decoded symbols `decodedAt` are the bundled oracle of `assignment` and
`constraint`, the physical field view at every logical query equals `algebraicTestFieldView` of
those tables. -/
theorem bundledPhysicalAlgebraicFieldView_n0_eq_algebraicTestFieldView_of_decoded
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l h : ℕ}
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (shiftHeight : ℕ)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1)
    (hphysical : ∀ x,
      bundledPhysicalFieldOracle shiftHeight assignment constraint x = decodedAt x)
    (q : algebraicQuerySlot F l 0 h) :
    bundledPhysicalAlgebraicFieldView pivot nextLayer edgeFlag edgeNudge r
        (fun q => decodedAt
          (bundledPhysicalAlgebraicPoint direction pivot nodes r q)) q =
      algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        edgeIdentityNeighbor (edgeNudgeNeighbor edgeNudge) r q := by
  have hgamma₀ := edgeIdentityNeighbor_lastCoordinateFiberPoint (l := l) r.edgeFiber
  have hgamma₁ := edgeNudgeNeighbor_lastCoordinateFiberPoint edgeNudge r.edgeFiber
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
  have hview (x : Fin 1 → F) :
      decodedAt x = bundledFieldOracle assignment constraint x := by
    calc
      decodedAt x = bundledPhysicalFieldOracle shiftHeight assignment constraint x :=
        (hphysical x).symm
      _ = bundledFieldOracle assignment constraint x := by
        funext s
        cases s with
        | inl i =>
            simp [bundledPhysicalFieldOracle, bundledFieldOracle, hshift]
        | inr q =>
            rcases q with ⟨i, j, b⟩
            simp [bundledPhysicalFieldOracle, bundledFieldOracle, hshift]
  cases q with
  | inl q =>
      cases q with
      | inl q =>
          rcases q with ⟨i, t⟩
          simpa [bundledPhysicalAlgebraicFieldView, bundledPhysicalAlgebraicPoint,
            algebraicTestFieldView, lowDegreeFieldView] using
            congrFun (hview (canonicalLinePoint direction pivot r.lowLine t))
              (assignmentSlot i)
      | inr q =>
          rcases q with ⟨i, j, b, t⟩
          simpa [bundledPhysicalAlgebraicFieldView, bundledPhysicalAlgebraicPoint,
            algebraicTestFieldView, lowDegreeFieldView] using
            congrFun (hview (canonicalLinePoint direction pivot r.lowLine t))
              (constraintSlot i j b)
  | inr q =>
      cases q with
      | inl q =>
          rcases q with ⟨i, k, t⟩
          let x : Fin 1 → F := lastCoordinateFiberPoint r.edgeFiber t
          have hleft (z : Fin 1 → F) : leftCyclicShift z = z := by
            funext j
            fin_cases j
            rfl
          have hpoint (j : Fin 2) (s : F) :
              bundledPhysicalAlgebraicEdgePoint r.edgeFiber (j, s) =
                lastCoordinateFiberPoint r.edgeFiber s := by
            have hax : axisLinePoint (Fin.last 0) (partitionAxisBase r.edgeFiber) s =
                lastCoordinateFiberPoint r.edgeFiber s :=
              (lastCoordinateFiberPoint_eq_axisLinePoint r.edgeFiber s).symm
            by_cases hj : j = 0
            · simpa [bundledPhysicalAlgebraicEdgePoint, bundledPhysicalEdgeLinePoint, hj]
                using hax
            · simpa [bundledPhysicalAlgebraicEdgePoint, bundledPhysicalEdgeLinePoint, hj, hleft]
                using hax
          fin_cases k
          · simpa [x, bundledPhysicalAlgebraicFieldView,
              bundledPhysicalAlgebraicPoint, algebraicTestFieldView,
              edgeConsistencyFieldView, bundledPhysicalEdgeSlotIndex, hpoint,
              bundledPhysicalAlgebraicEdgeSlot] using
              congrFun (hview x) (constraintSlot i (0 : Fin 2) 0)
          · simpa [x, bundledPhysicalAlgebraicFieldView,
              bundledPhysicalAlgebraicPoint, algebraicTestFieldView,
              edgeConsistencyFieldView, bundledPhysicalEdgeSlotIndex, hpoint,
              bundledPhysicalAlgebraicEdgeSlot] using
              congrFun (hview x) (constraintSlot i (0 : Fin 2) 1)
          · simpa [x, bundledPhysicalAlgebraicFieldView,
              bundledPhysicalAlgebraicPoint, algebraicTestFieldView,
              edgeConsistencyFieldView, bundledPhysicalEdgeSlotIndex, hpoint,
              bundledPhysicalAlgebraicEdgeSlot] using
              congrFun (hview x) (assignmentSlot i)
          · simpa [x, bundledPhysicalAlgebraicFieldView,
              bundledPhysicalAlgebraicPoint, algebraicTestFieldView,
              edgeConsistencyFieldView, bundledPhysicalEdgeSlotIndex, hpoint,
              hgamma₀, bundledPhysicalAlgebraicEdgeSlot] using
              congrFun (hview x) (assignmentSlot (nextLayer i))
          · simpa [x, bundledPhysicalAlgebraicFieldView,
              bundledPhysicalAlgebraicPoint, algebraicTestFieldView,
              edgeConsistencyFieldView, bundledPhysicalEdgeSlotIndex, hpoint,
              hgamma₁, bundledPhysicalAlgebraicEdgeSlot] using
              congrFun (hview (lastCoordinateFiberPoint r.edgeFiber (t + edgeNudge i)))
                (assignmentSlot (nextLayer i))
      | inr q =>
          cases q with
          | inl q =>
              cases q with
              | inl q =>
                  rcases q with ⟨side, t⟩
                  by_cases hs : side = 0
                  · subst side
                    simpa [bundledPhysicalAlgebraicFieldView,
                      bundledPhysicalAlgebraicPoint, algebraicTestFieldView,
                      zeroPropagationFieldViewOfRandom, zeroPropagationFieldView,
                      axisLinePoint] using
                      congrFun (hview
                        (axisLinePoint r.zeroLine.1 r.zeroLine.2.2.2 t))
                        (constraintSlot r.zeroLine.2.1 r.zeroLine.1.succ
                          r.zeroLine.2.2.1)
                  · simpa [hs, bundledPhysicalAlgebraicFieldView,
                      bundledPhysicalAlgebraicPoint, algebraicTestFieldView,
                      zeroPropagationFieldViewOfRandom, zeroPropagationFieldView,
                      axisLinePoint] using
                      congrFun (hview
                        (axisLinePoint r.zeroLine.1 r.zeroLine.2.2.2 t))
                        (constraintSlot r.zeroLine.2.1 r.zeroLine.1.castSucc
                          r.zeroLine.2.2.1)
              | inr k =>
                  simpa [bundledPhysicalAlgebraicFieldView,
                    bundledPhysicalAlgebraicPoint, algebraicTestFieldView,
                    zeroPropagationFieldViewOfRandom, zeroPropagationFieldView,
                    axisLinePoint] using
                    congrFun (hview
                      (axisLinePoint r.zeroLine.1 r.zeroLine.2.2.2 (nodes k)))
                      (constraintSlot r.zeroLine.2.1 r.zeroLine.1.castSucc
                        r.zeroLine.2.2.1)
          | inr q =>
              rcases q with ⟨i, b, t⟩
              simpa [bundledPhysicalAlgebraicFieldView,
                bundledPhysicalAlgebraicPoint, algebraicTestFieldView,
                identityQueryFieldValue, lastCoordinateFiberPoint] using
                congrFun (hview (lastCoordinateFiberPoint r.identityFiber t))
                  (constraintSlot i (Fin.last 1) b)

/-- For `n = 0` and decoded symbols equal to the bundled oracle of `assignment` and `constraint`,
the physical field predicate holds iff the logical algebraic predicate holds for those tables and
the physical all-component Zero-Propagation predicate holds. -/
theorem bundledPhysicalAlgebraicFieldAccepts_n0_iff_of_decoded
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l h assignmentDegree constraintDegree : ℕ}
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (shiftHeight : ℕ)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1)
    (hphysical : ∀ x,
      bundledPhysicalFieldOracle shiftHeight assignment constraint x = decodedAt x) :
    bundledPhysicalAlgebraicFieldAccepts pivot assignmentDegree constraintDegree nodes
        nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r
        (fun q => decodedAt
          (bundledPhysicalAlgebraicPoint direction pivot nodes r q)) ↔
      (algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ r
        (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          edgeIdentityNeighbor (edgeNudgeNeighbor edgeNudge) r) ∧
        bundledPhysicalAlgebraicZeroPropagationAccepts pivot constraintDegree nodes r
          (fun q => decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r
              (Sum.inr (Sum.inr (Sum.inl q)))))) := by
  have hview :
      bundledPhysicalAlgebraicFieldView pivot nextLayer edgeFlag edgeNudge r
          (fun q => decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r q)) =
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          edgeIdentityNeighbor (edgeNudgeNeighbor edgeNudge) r := by
    funext q
    exact bundledPhysicalAlgebraicFieldView_n0_eq_algebraicTestFieldView_of_decoded
      assignment constraint shiftHeight direction pivot nodes nextLayer
      edgeFlag edgeNudge r decodedAt hphysical q
  unfold bundledPhysicalAlgebraicFieldAccepts
  rw [hview]

/-- For `n = 0`: if the decoded symbols of `proof` pass the physical field predicate at `r`, then
either some proof symbol does not decode, or there are assignment and constraint tables whose
logical algebraic field view passes at `r` and whose bundled oracle encodes to `proof`. -/
theorem bundledPhysicalProof_unbundle_or_invalid_n0_fieldAccepts
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l h bundleBits assignmentDegree constraintDegree : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (proof : Fin (bundledProofLength F 1) → Fin (2 ^ bundleBits))
    (decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1)
    (hdecodeAt : ∀ x,
      fieldSymbolDecode (F := bundledProofAlphabet F l 1)
        (proof (bundledProofPosition x)) = some (decodedAt x))
    (hfield : bundledPhysicalAlgebraicFieldAccepts pivot assignmentDegree constraintDegree
      nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r
      (fun q => decodedAt
        (bundledPhysicalAlgebraicPoint direction pivot nodes r q))) :
    (∃ p, fieldSymbolDecode (F := bundledProofAlphabet F l 1) (proof p) = none) ∨
      (∃ assignment : Fin l → (Fin 1 → F) → F,
        ∃ constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F,
          algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
            edgeRule₀ edgeRule₁ r
            (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              edgeIdentityNeighbor (edgeNudgeNeighbor edgeNudge) r) ∧
          (∀ x,
            fieldSymbolEncode hcard (bundledPhysicalFieldOracle 1 assignment constraint x) =
              proof (bundledProofPosition x))) := by
  rcases bundledPhysicalProof_unbundle_or_invalid hcard 1 proof with hbad | hvalid
  · exact Or.inl hbad
  · rcases hvalid with ⟨assignment, constraint, hdecode, hencode⟩
    right
    refine ⟨assignment, constraint, ?_, hencode⟩
    have hphysical (x : Fin 1 → F) :
        bundledPhysicalFieldOracle 1 assignment constraint x = decodedAt x := by
      apply Option.some.inj
      exact (hdecode x).symm.trans (hdecodeAt x)
    exact ((bundledPhysicalAlgebraicFieldAccepts_n0_iff_of_decoded
      assignment constraint 1 direction pivot nodes nextLayer edgeRule₀ edgeRule₁
      edgeFlag edgeNudge r decodedAt hphysical).mp hfield).1

end

end
end PCP.BGHSV04
