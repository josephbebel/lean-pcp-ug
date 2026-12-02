import PCP.HarshaSudan.Encoded.VerifierSource.SelectedVarietyKey
import PCP.HarshaSudan.Encoded.MIP.TapeSlot
import PCP.HarshaSudan.Encoded.VerifierSource.SelectedCapacity
import PCP.HarshaSudan.Encoded.Verifier.FullTapeVanishing
import PCP.HarshaSudan.Encoded.BinaryField.QuotientListWordInjective
import PCP.HarshaSudan.Encoded.MIP.VarietyQuestionKey
import PCP.HarshaSudan.Encoded.VerifierSource.QuestionKey
import PCP.HarshaSudan.Encoded.MIP.FirstQuestionKey
import PCP.HarshaSudan.Encoded.Verifier.WeightedVZero

/-!
# The variety key is the selected variety

`sourceHSVarietyKeyProgram_selected`: the key computed by `sourceHSVarietyKeyProgram` describes
the variety queried in step 2 of the Harsha–Sudan verifier (TR00-061) selected from the source,
and equality of computed question keys is equivalent to equality of the verifier's questions.
The proof reads the packed node matrix and the sampled variety coordinates back as random tapes,
recovers the terms of the interpolation sum that defines `α`, and compares words blockwise in the
quotient field.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan UniqueGames.DKKMS Polynomial

/-- The field slot at a row-major matrix address is the corresponding field
slot of that selected row. -/
theorem selectedAlpha_nestedBlock (lower matrix : List Bool) (k stride : ℕ)
    (j : Fin k) (i : Fin stride) :
    frontierFieldSlot lower.length
      (frontierFieldSlot (stride * lower.length) matrix j.val) i.val =
    frontierFieldSlot lower.length matrix (j.val * stride + i.val) := by
  have h := frontierSampleRange_slot lower.length matrix (j.val * stride) stride i.val i.isLt
  simpa only [frontierFieldSlot, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

/-- A packed row-major matrix word of length `lower.length * (k * stride)`, read as a random tape:
the tape lists back to the matrix, and its field slot at address `j * stride + i` is block `i` of
row `j`. -/
theorem selectedAlpha_matrixSlots (lower matrix : List Bool) (k stride : ℕ)
    (hlen : matrix.length = lower.length * (k * stride)) :
    let tape : RandTape (lower.length * (k * stride)) :=
      fun q => matrix.getD q.val false
    List.ofFn tape = matrix ∧
      ∀ (j : Fin k) (i : Fin stride),
        let slot : Fin (k * stride) :=
          ⟨j.val * stride + i.val, by
            calc
              j.val * stride + i.val < j.val * stride + stride :=
                Nat.add_lt_add_left i.isLt _
              _ = (j.val + 1) * stride := by ring
              _ ≤ k * stride := Nat.mul_le_mul_right stride
                (Nat.succ_le_of_lt j.isLt)⟩
        List.ofFn (mipTapeSlots lower.length (k * stride) tape slot) =
          frontierFieldSlot lower.length
            (frontierFieldSlot (stride * lower.length) matrix j.val) i.val := by
  dsimp only
  let tape : RandTape (lower.length * (k * stride)) :=
    fun q => matrix.getD q.val false
  have hrepr : List.ofFn tape = matrix := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hi'
      simp [tape, List.getD, hi']
  refine ⟨hrepr, ?_⟩
  intro j i
  let slot : Fin (k * stride) :=
    ⟨j.val * stride + i.val, by
      calc
        j.val * stride + i.val < j.val * stride + stride :=
          Nat.add_lt_add_left i.isLt _
        _ = (j.val + 1) * stride := by ring
        _ ≤ k * stride := Nat.mul_le_mul_right stride
          (Nat.succ_le_of_lt j.isLt)⟩
  change List.ofFn (mipTapeSlots lower.length (k * stride) tape slot) = _
  have h := tapeFieldSlotProgram_reflect_wire tape slot
  rw [hrepr] at h
  simp only [tapeFieldSlotProgram_eq_wire, UniqueGames.DKKMS.wirePairPrefix_wirePair,
    UniqueGames.DKKMS.wirePairSuffix_wirePair, List.length_replicate] at h
  have hread : frontierFieldSlot lower.length matrix slot.val =
      List.ofFn (mipTapeSlots lower.length (k * stride) tape slot) := by
    simpa only [frontierFieldSlot, Nat.mul_comm] using h
  rw [← hread]
  exact (selectedAlpha_nestedBlock lower matrix k stride j i).symm

/-- The variety part of the sampled coordinates, read as a random tape `Z`: `Z` lists back to it,
and its field slots decode to the variety coordinates of the full random tape. -/
theorem selectedAlpha_sampledVarietyTape
    (lower : List Bool) (m r : ℕ)
    [Fact (Irreducible (modulus lower))]
    (R : RandTape (lower.length * (3 * m + 2 + r))) :
    let flat := wirePairSuffix (hsSampleCoordinatesProgram r
      (wirePair lower (wirePair (List.replicate m false) (List.ofFn R))))
    let Z : RandTape (lower.length * r) := fun q => flat.getD q.val false
    List.ofFn Z = flat ∧
      ∀ t : Fin r,
        AdjoinRoot.mk (modulus lower)
          (decode (List.ofFn (mipTapeSlots lower.length r Z t))) =
          (fullMIPCoeffTapeEquiv (modulus lower) lower.length m r
            (modulus_monic lower)
            (Polynomial.natDegree_eq_of_degree_eq_some
              (modulus_degree lower)) R).2 t := by
  dsimp only
  let flat := wirePairSuffix (hsSampleCoordinatesProgram r
    (wirePair lower (wirePair (List.replicate m false) (List.ofFn R))))
  let Z : RandTape (lower.length * r) := fun q => flat.getD q.val false
  have hlen : flat.length = lower.length * r := by
    have h := (hsSampleCoordinatesProgram_length lower m r R).2
    dsimp only [flat]
    rw [h, Nat.mul_comm]
  have hrepr : List.ofFn Z = flat := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hi'
      simp [Z, List.getD, hi']
  refine ⟨hrepr, ?_⟩
  intro t
  have hslot := tapeFieldSlotProgram_reflect_wire Z t
  rw [hrepr] at hslot
  simp only [tapeFieldSlotProgram_eq_wire, UniqueGames.DKKMS.wirePairPrefix_wirePair,
    UniqueGames.DKKMS.wirePairSuffix_wirePair,
    List.length_replicate] at hslot
  have hz := hsSampleCoordinatesProgram_variety_reflect lower m r R t
  change AdjoinRoot.mk (modulus lower)
    (decode (frontierFieldSlot lower.length flat t.val)) = _ at hz
  have hread : frontierFieldSlot lower.length flat t.val =
      List.ofFn (mipTapeSlots lower.length r Z t) := by
    simpa only [frontierFieldSlot, Nat.mul_comm] using hslot
  rw [hread] at hz
  exact hz

/-- The lengths of the two components of the variety key: the node matrix has one row of width
`sourceMIPMatrixRowWidth` per query, and the `α` vector has `mm + 3` field words of the outer field
width. -/
theorem sourceHSVarietyKeyProgram_lengths (C scale u : ℕ)
    (input : List Bool) :
    (wirePairPrefix (sourceHSVarietyKeyProgram C scale u input)).length =
        (sourceHSQueryRuler C scale (wirePairPrefix input)).length *
          sourceMIPMatrixRowWidth C scale u (wirePairPrefix input) ∧
    (wirePairSuffix (sourceHSVarietyKeyProgram C scale u input)).length =
        ((sourceMIPMatrixMMWord C scale u (wirePairPrefix input)).length + 3) *
          (wirePairPrefix (wirePairPrefix (wirePairPrefix
            (graphSourceSearchInput C scale u (wirePair (wirePairPrefix input) []))))).length := by
  constructor
  · simp only [sourceHSVarietyKeyProgram, wirePairPrefix_wirePair]
    exact sourceMIPMatrixProgram_length C scale u input
  · simp only [sourceHSVarietyKeyProgram, wirePairSuffix_wirePair]
    rw [hsAlphaVectorProgram_length]
    simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair, sourceMIPMatrixMMWord,
      List.length_replicate]

/-- Two words of length `n * lower.length` with the same `n` blocks are equal. -/
theorem flatWord_eq_of_all_blocks (lower a b : List Bool) (n : ℕ)
    (ha : a.length = n * lower.length)
    (hb : b.length = n * lower.length)
    (h : ∀ i : Fin n, frontierFieldSlot lower.length a i.val = frontierFieldSlot lower.length b i.val) :
    a = b := by
  calc
    a = (List.ofFn (fun i : Fin n => frontierFieldSlot lower.length a i.val)).flatten :=
      (frontierSampleSlots_flatten lower.length a n ha).symm
    _ = (List.ofFn (fun i : Fin n => frontierFieldSlot lower.length b i.val)).flatten := by
      exact congrArg List.flatten (congrArg List.ofFn (funext h))
    _ = b := frontierSampleSlots_flatten lower.length b n hb

/-- Two words of length `n * lower.length` are equal exactly when their blocks have the same
values in the quotient field `𝔽₂[X]/(modulus lower)`. -/
theorem flatWord_eq_iff_quotient_blocks (lower a b : List Bool) (n : ℕ)
    (ha : a.length = n * lower.length)
    (hb : b.length = n * lower.length) :
    a = b ↔ ∀ i : Fin n,
      AdjoinRoot.mk (modulus lower) (decode (frontierFieldSlot lower.length a i.val)) =
      AdjoinRoot.mk (modulus lower) (decode (frontierFieldSlot lower.length b i.val)) := by
  constructor
  · intro h i
    rw [h]
  · intro h
    apply flatWord_eq_of_all_blocks lower a b n ha hb
    intro i
    exact quotientListWord_injective (modulus lower) lower.length
      (modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
      _ _
      (frontierFieldSlot_length_of_flat lower a n i.val ha i.isLt)
      (frontierFieldSlot_length_of_flat lower b n i.val hb i.isLt) (h i)

/-- Two row-major matrix words with `k` rows of `stride` field slots are equal exactly when all
their field slots have the same values in the quotient field. -/
theorem matrixWord_eq_iff_quotient_blocks (lower a b : List Bool)
    (k stride : ℕ)
    (ha : a.length = k * (stride * lower.length))
    (hb : b.length = k * (stride * lower.length)) :
    a = b ↔ ∀ j : Fin k, ∀ row : Fin stride,
      AdjoinRoot.mk (modulus lower)
        (decode (frontierFieldSlot lower.length
          (frontierFieldSlot (stride * lower.length) a j.val)
          row.val)) =
      AdjoinRoot.mk (modulus lower)
        (decode (frontierFieldSlot lower.length
          (frontierFieldSlot (stride * lower.length) b j.val)
          row.val)) := by
  let rowWord := List.replicate (stride * lower.length) false
  have ha' : a.length = k * rowWord.length := by simpa [rowWord] using ha
  have hb' : b.length = k * rowWord.length := by simpa [rowWord] using hb
  constructor
  · intro h j row
    rw [h]
  · intro h
    apply flatWord_eq_of_all_blocks rowWord a b k ha' hb'
    intro j
    apply (flatWord_eq_iff_quotient_blocks lower
      (frontierFieldSlot rowWord.length a j.val) (frontierFieldSlot rowWord.length b j.val) stride
      (by simpa [rowWord] using
        frontierFieldSlot_length_of_flat rowWord a k j.val ha' j.isLt)
      (by simpa [rowWord] using
        frontierFieldSlot_length_of_flat rowWord b k j.val hb' j.isLt)).2
    intro row
    simpa only [rowWord, List.length_replicate] using h j row

set_option maxHeartbeats 800000 in
set_option linter.style.haveILetI false in
/-- Step 2 of the Harsha–Sudan verifier (TR00-061) on the source-selected instance. At the fields
selected from the source:

* on a tape whose variety coordinates lie off the grid `S`, the matrix component of the variety
  key decodes to the node values `J.x (pointIndex x)` of the queried variety, and its `α`
  component to `alphaOf` of those values;
* for two off-grid tapes, the variety keys are equal exactly when the third questions of
  `hsFullQuestions` are equal;
* for any two tapes and question slots, on or off the grid, the computed question keys are equal
  exactly when the corresponding questions of `hsFullQuestions` are equal. -/
theorem sourceHSVarietyKeyProgram_selected
    (C scale c₁ u L : ℕ) (source : List Bool) (mm e : ℕ)
    [NeZero mm]
    (hmm : mm = Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) /
        (scale * Nat.clog 2 (Nat.clog 2
          (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))))
    (he : e = (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + (mm - 1)) / mm)
    (hepos : 0 < e) (hupos : 0 < u)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale)
    (hQ : 1 < C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))
    (hpad : mm * e < Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm)
    (hcapacity : 40 * PCP.threeSATSize
      (PCP.DHK.EncodedThreeSAT.decode source) ≤ 2 ^ (mm * e))
    (hcolor : 2049 ≤ 2 ^ e) (hscale : 2 ≤ scale)
    (hL : 2 ≤ Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (hlarge : max 12 (2 * (2066 + 1) * 2 ^ (scale + 1) + 2) ≤
      Nat.clog 2
        (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (hmmLe : mm ≤ Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (heScale : scale * Nat.clog 2
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ≤ e)
    (houterTarget : scale + 9 + c₁ ≤ scale * u)
    (heUpper : e ≤ scale * Nat.clog 2 (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))) + 1) :
    ∃ inner : Fin e → Bool, ∃ outer : Fin (e * u) → Bool,
      ∃ hirr : Irreducible (modulus (List.ofFn inner)),
      ∃ horr : Irreducible (modulus (List.ofFn outer)),
      let innerW := List.ofFn inner
      let outerW := List.ofFn outer
      let beta := rootSearchProgram
        (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
      ∃ (_ : graphSourceSearchInput C scale u (wirePair source []) =
        wirePair (wirePair (wirePair outerW (wirePair beta
          (wirePair innerW (List.replicate mm false))))
          (wirePair [] (List.replicate (5 * (mm * e)) false)))
          (graphSourceFuelProgram C source)),
      letI : Fact (Irreducible (modulus innerW)) := ⟨hirr⟩
      letI : Fact (Irreducible (modulus outerW)) := ⟨horr⟩
      letI : NeZero (mm * e) :=
        ⟨Nat.mul_ne_zero (NeZero.ne mm) (Nat.ne_of_gt hepos)⟩
      letI : Fintype (AdjoinRoot (modulus innerW)) :=
        Module.fintypeOfFintype
          (AdjoinRoot.powerBasis (modulus_monic innerW).ne_zero).basis
      letI : Fintype (AdjoinRoot (modulus outerW)) :=
        Module.fintypeOfFintype
          (AdjoinRoot.powerBasis (modulus_monic outerW).ne_zero).basis
      letI : DecidableEq (AdjoinRoot (modulus innerW)) := Classical.decEq _
      letI : DecidableEq (AdjoinRoot (modulus outerW)) := Classical.decEq _
      ∃ hroot : Polynomial.aeval
        (AdjoinRoot.mk (modulus outerW) (decode beta)) (modulus innerW) = 0,
      ∃ hinnerCard : Fintype.card (AdjoinRoot (modulus innerW)) = 2 ^ e,
      ∃ houterCard : Fintype.card (AdjoinRoot (modulus outerW)) = 2 ^ (e * u),
      let iota := (AdjoinRoot.liftAlgHom (modulus innerW)
        (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outerW)))
        (AdjoinRoot.mk (modulus outerW) (decode beta)) hroot).toRingHom
      let ctrl := sourceHSControlProgram C scale source
      let N := (wirePairPrefix (wirePairSuffix ctrl)).length
      let k := gapPCSQueryCount (mm + 2) (gridOf iota).card
      ∃ hcap : N ≤ 2 ^ outerW.length,
      ∃ hk : k ≤ N ^ scale,
      let outerBits := quotientCoeffEquiv (modulus outerW) outerW.length
        (modulus_monic outerW)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW))
      let S := canonicalGrid outerBits hcap
      let E := canonicalGridTupleEmbedding outerBits hcap hk
      let innerCA := colorPsiCanonicalCA innerW
        (by simpa [innerW] using hcolor)
        (modulus_monic innerW)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))
      let n := PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)
      let phi : PCP.SizedThreeSAT n :=
        ⟨PCP.DHK.EncodedThreeSAT.decode source, rfl⟩
      let T := frontierThreeSATColorTable phi (mm * e) hcapacity
      let TH := colorAPPrimeSourceTable booleanRuleColorProblem none T
        (modulus innerW) (AdjoinRoot (modulus innerW)) (RingHom.id _) innerCA
      let tag : Fin 4 → AdjoinRoot (modulus innerW) :=
        fun i => (AdjoinRoot.root (modulus innerW)) ^ (i.val + 1)
      let I := colorAPPrimeInstance TH tag innerCA
        (AdjoinRoot.root (modulus innerW)) L
      let fs : Fin (mm + 4) → AdjoinRoot (modulus outerW) :=
        fun i => (AdjoinRoot.mk (modulus outerW) (decode beta)) ^ (i.val + 1)
      let pointIndex := selectedPointEquiv outerBits
        (by simpa [outerW] using houterCard)
      let enum := canonicalPrimeGridEnum iota innerW.length
        (quotientCoeffEquiv (modulus innerW) innerW.length
          (modulus_monic innerW)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW)))
        (by simpa [innerW] using hinnerCard)
      let J := colorPsiGapPCSInstance innerW outerW beta iota I fs
        pointIndex enum
      (∀ (R : RandTape ((e * u) * (3 * (mm + 3) + 2 + scale))),
        let Rt : RandTape (outerW.length * (3 * (mm + 3) + 2 + scale)) :=
          fun i => R ⟨i.val, by simpa [outerW] using i.isLt⟩
        let omega := fullMIPCoeffTapeEquiv (modulus outerW) outerW.length
          (mm + 3) scale (modulus_monic outerW)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW)) Rt
        let x : Fin (mm + 2) → AdjoinRoot (modulus outerW) :=
          fun i => omega.1.1.2.1 i.succ
        (∀ t : Fin scale, omega.2 t ∉ S) →
        (∀ (j : Fin (gapPCSQueryCount (mm + 2) (gridOf iota).card))
            (row : Fin (mm + 3)),
          AdjoinRoot.mk (modulus outerW) (decode (frontierFieldSlot outerW.length
            (frontierFieldSlot (sourceMIPMatrixRowWidth C scale u source)
              (wirePairPrefix (sourceHSVarietyKeyProgram C scale u
                (wirePair source (List.ofFn R)))) j.val) row.val)) =
            (J.x (pointIndex x) j) row) ∧
        ∀ i : Fin (mm + 3),
          AdjoinRoot.mk (modulus outerW) (decode (frontierFieldSlot outerW.length
            (wirePairSuffix (sourceHSVarietyKeyProgram C scale u
              (wirePair source (List.ofFn R)))) i.val)) =
          alphaOf S E (fun j => J.x (pointIndex x) j) omega.2
            (omega.1.1.pointAt omega.1.2) i) ∧
      (∀ (R T : RandTape ((e * u) * (3 * (mm + 3) + 2 + scale))),
        let Rt : RandTape (outerW.length * (3 * (mm + 3) + 2 + scale)) :=
          fun i => R ⟨i.val, by simpa [outerW] using i.isLt⟩
        let Tt : RandTape (outerW.length * (3 * (mm + 3) + 2 + scale)) :=
          fun i => T ⟨i.val, by simpa [outerW] using i.isLt⟩
        let omegaR := fullMIPCoeffTapeEquiv (modulus outerW) outerW.length
          (mm + 3) scale (modulus_monic outerW)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW)) Rt
        let omegaT := fullMIPCoeffTapeEquiv (modulus outerW) outerW.length
          (mm + 3) scale (modulus_monic outerW)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW)) Tt
        let jSel := UniformConstraintSelector.dropHead
          (AdjoinRoot (modulus outerW)) (mm + 2)
          (tailEquiv := pointIndex)
        omegaR.OffGrid S → omegaT.OffGrid S →
        (sourceHSVarietyKeyProgram C scale u (wirePair source (List.ofFn R)) =
          sourceHSVarietyKeyProgram C scale u (wirePair source (List.ofFn T)) ↔
        (hsFullQuestions J S E jSel omegaR) 2 =
          (hsFullQuestions J S E jSel omegaT) 2)) ∧
      ∀ (R T : RandTape ((e * u) * (3 * (mm + 3) + 2 + scale)))
        (slotR slotT : Fin 3),
        let Rt : RandTape (outerW.length * (3 * (mm + 3) + 2 + scale)) :=
          fun i => R ⟨i.val, by simpa [outerW] using i.isLt⟩
        let Tt : RandTape (outerW.length * (3 * (mm + 3) + 2 + scale)) :=
          fun i => T ⟨i.val, by simpa [outerW] using i.isLt⟩
        let omegaR := fullMIPCoeffTapeEquiv (modulus outerW) outerW.length
          (mm + 3) scale (modulus_monic outerW)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW)) Rt
        let omegaT := fullMIPCoeffTapeEquiv (modulus outerW) outerW.length
          (mm + 3) scale (modulus_monic outerW)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW)) Tt
        let jSel := UniformConstraintSelector.dropHead
          (AdjoinRoot (modulus outerW)) (mm + 2)
          (tailEquiv := pointIndex)
        sourceHSQuestionKeyProgram C scale u slotR
          (wirePair source (List.ofFn R)) =
          sourceHSQuestionKeyProgram C scale u slotT
            (wirePair source (List.ofFn T)) ↔
          (hsFullQuestions J S E jSel omegaR) slotR =
            (hsFullQuestions J S E jSel omegaT) slotT := by
  classical
  obtain ⟨inner, outer, hirr, horr, hgraph, hroot, hinnerCard,
      houterCard, hquery⟩ := sourceMIPMatrixProgram_selected_x C scale u
    source mm e hmm he hepos hupos hroute hQ hpad hscale hmmLe heUpper
  let innerW := List.ofFn inner
  let outerW := List.ofFn outer
  haveI : Fact (Irreducible (modulus innerW)) := ⟨hirr⟩
  haveI : Fact (Irreducible (modulus outerW)) := ⟨horr⟩
  letI : Fintype (AdjoinRoot (modulus innerW)) :=
    Module.fintypeOfFintype
      (AdjoinRoot.powerBasis (modulus_monic innerW).ne_zero).basis
  letI : Fintype (AdjoinRoot (modulus outerW)) :=
    Module.fintypeOfFintype
      (AdjoinRoot.powerBasis (modulus_monic outerW).ne_zero).basis
  letI : DecidableEq (AdjoinRoot (modulus innerW)) := Classical.decEq _
  letI : DecidableEq (AdjoinRoot (modulus outerW)) := Classical.decEq _
  haveI : NeZero (mm * e) :=
    ⟨Nat.mul_ne_zero (NeZero.ne mm) (Nat.ne_of_gt hepos)⟩
  have heSrc : (sourceEProgram C scale (sourceSizeRuler source)).length = e := by
    rw [sourceEProgram_length, sourceSizeRuler_length, ← hmm]
    exact he.symm
  have hmmSrc : (sourceMMProgram C scale (sourceSizeRuler source)).length = mm := by
    rw [sourceMMProgram_length, sourceSizeRuler_length, ← hmm]
  have hcapacity' := sourceHSControlProgram_capacity C scale 2066 c₁ u source
    hscale hL hlarge (by rw [hmmSrc]; exact hmmLe)
    (by rw [heSrc]; exact hroute)
    (by rw [heSrc]; exact heScale) houterTarget
  have hN : 0 < (wirePairPrefix (wirePairSuffix (sourceHSControlProgram C scale source))).length :=
    hcapacity'.1
  have hcap : (wirePairPrefix (wirePairSuffix (sourceHSControlProgram C scale source))).length ≤
      2 ^ (List.ofFn outer).length := by
    simpa only [List.length_ofFn, ← heSrc] using hcapacity'.2.1.le
  have hk : gapPCSQueryCount (mm + 2)
      (gridOf (AdjoinRoot.liftAlgHom (modulus (List.ofFn inner))
        (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus (List.ofFn outer))))
        (AdjoinRoot.mk (modulus (List.ofFn outer))
          (decode (rootSearchProgram (wirePair
            (wirePair (List.ofFn outer) (List.ofFn inner))
            (sourceOuterCapProgram C scale u source))))) hroot).toRingHom).card ≤
      (wirePairPrefix (wirePairSuffix (sourceHSControlProgram C scale source))).length ^ scale := by
    have hgrid : (gridOf (AdjoinRoot.liftAlgHom (modulus (List.ofFn inner))
        (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus (List.ofFn outer))))
        (AdjoinRoot.mk (modulus (List.ofFn outer))
          (decode (rootSearchProgram (wirePair
            (wirePair (List.ofFn outer) (List.ofFn inner))
            (sourceOuterCapProgram C scale u source))))) hroot).toRingHom).card =
        2 ^ e := by
      rw [card_gridOf]
      exact hinnerCard
    rw [hgrid]
    have hctrl := sourceHSControlProgram_reflect C scale source
      (by rw [heSrc]; exact hroute)
    have hkPhys :
        (wirePairSuffix (wirePairSuffix (sourceHSControlProgram C scale source))).length =
          gapPCSQueryCount (mm + 2) (2 ^ e) := by
      simpa only [← hmm, ← he] using hctrl.2.2
    rw [← hkPhys]
    exact hcapacity'.2.2
  let beta := rootSearchProgram
    (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
  let iota := (AdjoinRoot.liftAlgHom (modulus innerW)
    (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outerW)))
    (AdjoinRoot.mk (modulus outerW) (decode beta)) hroot).toRingHom
  let innerCA := colorPsiCanonicalCA innerW
    (by simpa [innerW] using hcolor)
    (modulus_monic innerW)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))
  let n := PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)
  let phi : PCP.SizedThreeSAT n :=
    ⟨PCP.DHK.EncodedThreeSAT.decode source, rfl⟩
  let sourceT := frontierThreeSATColorTable phi (mm * e) hcapacity
  let TH := colorAPPrimeSourceTable booleanRuleColorProblem none sourceT
    (modulus innerW) (AdjoinRoot (modulus innerW)) (RingHom.id _) innerCA
  let tag : Fin 4 → AdjoinRoot (modulus innerW) :=
    fun t => (AdjoinRoot.root (modulus innerW)) ^ (t.val + 1)
  let I := colorAPPrimeInstance TH tag innerCA
    (AdjoinRoot.root (modulus innerW)) L
  let fs : Fin (mm + 4) → AdjoinRoot (modulus outerW) :=
    fun t => (AdjoinRoot.mk (modulus outerW) (decode beta)) ^ (t.val + 1)
  let outerBits := quotientCoeffEquiv (modulus outerW) outerW.length
    (modulus_monic outerW)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW))
  let pointIndex :
      (Fin (mm + 2) → AdjoinRoot (modulus outerW)) ≃
        Fin (Fintype.card (AdjoinRoot (modulus outerW)) ^ (mm + 2)) :=
    selectedPointEquiv outerBits (by simpa [outerW] using houterCard)
  let enum := canonicalPrimeGridEnum iota innerW.length
    (quotientCoeffEquiv (modulus innerW) innerW.length
      (modulus_monic innerW)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW)))
    (by simpa [innerW] using hinnerCard)
  let J := colorPsiGapPCSInstance innerW outerW beta iota I fs
    pointIndex enum
  let N := (wirePairPrefix (wirePairSuffix (sourceHSControlProgram C scale source))).length
  let k := gapPCSQueryCount (mm + 2) (gridOf iota).card
  let S := canonicalGrid outerBits hcap
  let E := canonicalGridTupleEmbedding outerBits hcap hk
  refine ⟨inner, outer, hirr, horr, hgraph, hroot, hinnerCard,
    houterCard, hcap, hk, ?_⟩
  dsimp only
  have hsem :
      ∀ (R : RandTape ((e * u) * (3 * (mm + 3) + 2 + scale))),
        let Rt : RandTape (outerW.length * (3 * (mm + 3) + 2 + scale)) :=
          fun i => R ⟨i.val, by simpa [outerW] using i.isLt⟩
        let omega := fullMIPCoeffTapeEquiv (modulus outerW) outerW.length
          (mm + 3) scale (modulus_monic outerW)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW)) Rt
        let x : Fin (mm + 2) → AdjoinRoot (modulus outerW) :=
          fun i => omega.1.1.2.1 i.succ
        (∀ t : Fin scale, omega.2 t ∉ S) →
        (∀ (j : Fin k) (row : Fin (mm + 3)),
          AdjoinRoot.mk (modulus outerW) (decode (frontierFieldSlot outerW.length
            (frontierFieldSlot (sourceMIPMatrixRowWidth C scale u source)
              (wirePairPrefix (sourceHSVarietyKeyProgram C scale u
                (wirePair source (List.ofFn R)))) j.val) row.val)) =
            (J.x (pointIndex x) j) row) ∧
        ∀ i : Fin (mm + 3),
          AdjoinRoot.mk (modulus outerW) (decode (frontierFieldSlot outerW.length
            (wirePairSuffix (sourceHSVarietyKeyProgram C scale u
              (wirePair source (List.ofFn R)))) i.val)) =
          alphaOf S E (fun j => J.x (pointIndex x) j) omega.2
            (omega.1.1.pointAt omega.1.2) i := by
    dsimp only
    intro R hoff
    let M := List.replicate (mm + 3) false
    let Nword := List.replicate
      (wirePairPrefix (wirePairSuffix (sourceHSControlProgram C scale source))).length false
    let kword := List.replicate
      (wirePairSuffix (wirePairSuffix (sourceHSControlProgram C scale source))).length false
    let aFlat := planePointVectorProgram
      (UniqueGames.DKKMS.wirePair outerW (UniqueGames.DKKMS.wirePair M (List.ofFn R)))
    let zFlat := wirePairSuffix (hsSampleCoordinatesProgram scale
      (wirePair outerW (wirePair M (List.ofFn R))))
    let matrix := sourceMIPMatrixProgram C scale u (wirePair source (List.ofFn R))
    let vFlat := HSArbitraryGridProduct.hsWeightedV0VectorProgram scale
      (wirePair outerW (wirePair Nword (wirePair kword (wirePair M (wirePair zFlat matrix)))))
    let Zword := HSVanishingProduct.vanishingProgram scale
      (wirePair outerW (wirePair (List.replicate Nword.length true) zFlat))
    have hkeyAlpha : wirePairSuffix (sourceHSVarietyKeyProgram C scale u
        (wirePair source (List.ofFn R))) =
        hsAlphaVectorProgram (wirePair outerW (wirePair M
          (wirePair aFlat (wirePair vFlat Zword)))) := by
      simp only [sourceHSVarietyKeyProgram, wirePairSuffix_wirePair, wirePairPrefix_wirePair,
        hgraph, List.length_replicate, M, Nword, kword, aFlat,
        zFlat, matrix, vFlat, Zword]
      rfl
    let beta := rootSearchProgram
      (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
    let iota := (AdjoinRoot.liftAlgHom (modulus innerW)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outerW)))
      (AdjoinRoot.mk (modulus outerW) (decode beta)) hroot).toRingHom
    let innerCA := colorPsiCanonicalCA innerW
      (by simpa [innerW] using hcolor)
      (modulus_monic innerW)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))
    let n := PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)
    let phi : PCP.SizedThreeSAT n :=
      ⟨PCP.DHK.EncodedThreeSAT.decode source, rfl⟩
    let T := frontierThreeSATColorTable phi (mm * e) hcapacity
    let TH := colorAPPrimeSourceTable booleanRuleColorProblem none T
      (modulus innerW) (AdjoinRoot (modulus innerW)) (RingHom.id _) innerCA
    let tag : Fin 4 → AdjoinRoot (modulus innerW) :=
      fun t => (AdjoinRoot.root (modulus innerW)) ^ (t.val + 1)
    let I := colorAPPrimeInstance TH tag innerCA
      (AdjoinRoot.root (modulus innerW)) L
    let fs : Fin (mm + 4) → AdjoinRoot (modulus outerW) :=
      fun t => (AdjoinRoot.mk (modulus outerW) (decode beta)) ^ (t.val + 1)
    let outerBits := quotientCoeffEquiv (modulus outerW) outerW.length
      (modulus_monic outerW)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW))
    let pointIndex :
        (Fin (mm + 2) → AdjoinRoot (modulus outerW)) ≃
          Fin (Fintype.card (AdjoinRoot (modulus outerW)) ^ (mm + 2)) :=
      selectedPointEquiv outerBits
        (by simpa [outerW] using houterCard)
    let enum := canonicalPrimeGridEnum iota innerW.length
      (quotientCoeffEquiv (modulus innerW) innerW.length
        (modulus_monic innerW)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW)))
      (by simpa [innerW] using hinnerCard)
    let J := colorPsiGapPCSInstance innerW outerW beta iota I fs
      pointIndex enum
    let Rt : RandTape (outerW.length * (3 * (mm + 3) + 2 + scale)) :=
      fun j => R ⟨j.val, by simpa [outerW] using j.isLt⟩
    let omega := fullMIPCoeffTapeEquiv (modulus outerW) outerW.length
      (mm + 3) scale (modulus_monic outerW)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW)) Rt
    let x : Fin (mm + 2) → AdjoinRoot (modulus outerW) :=
      fun j => omega.1.1.2.1 j.succ
    have hmatrix (j : Fin (gapPCSQueryCount (mm + 2) (gridOf iota).card))
        (row : Fin (mm + 3)) :
        AdjoinRoot.mk (modulus outerW) (decode (frontierFieldSlot outerW.length
          (frontierFieldSlot (sourceMIPMatrixRowWidth C scale u source)
        matrix j.val) row.val)) = (J.x (pointIndex x) j) row := by
      exact hquery TH tag innerCA L R j row
    have hkeyMatrix : UniqueGames.DKKMS.wirePairPrefix (sourceHSVarietyKeyProgram C scale u
        (wirePair source (List.ofFn R))) = matrix := by
      simp only [sourceHSVarietyKeyProgram, UniqueGames.DKKMS.wirePairPrefix_wirePair]
      rfl
    refine ⟨?_, ?_⟩
    · intro j row
      rw [hkeyMatrix]
      exact hmatrix j row
    intro i
    have hRtWord : List.ofFn Rt = List.ofFn R := by
      apply List.ext_getElem
      · simp only [List.length_ofFn, outerW]
      · intro j hj hj'
        simp only [List.getElem_ofFn]
        rfl
    let N := (wirePairPrefix (wirePairSuffix (sourceHSControlProgram C scale source))).length
    have hZN : Zword = HSVanishingProduct.vanishingProgram scale
        (wirePair outerW (wirePair (List.replicate N true) zFlat)) := by
      simp only [Zword, Nword, List.length_replicate, N]
    have hZnonzero : AdjoinRoot.mk (modulus outerW) (decode Zword) ≠ 0 := by
      rw [hZN]
      have hz := PCP.HarshaSudan.HSFullTapeVanishing.sampledVanishing_ne_zero_of_offGrid
        scale outerW (mm + 3) N Rt hN hcap
      rw [hRtWord] at hz
      exact hz hoff
    have hanchor : AdjoinRoot.mk (modulus outerW)
        (decode (frontierFieldSlot outerW.length aFlat i.val)) =
        omega.1.1.pointAt omega.1.2 i := by
      have ha := planePointVectorProgram_reflect outerW (mm + 3) scale Rt i
      rw [hRtWord] at ha
      exact ha
    have hdegree : 0 < outerW.length := by
      simp only [outerW, List.length_ofFn]
      exact Nat.mul_pos hepos hupos
    have halpha := hsAlphaVectorProgram_row_reflect outerW M aFlat vFlat Zword
      (show Fin M.length from ⟨i.val, by simp only [M, List.length_replicate]; exact i.isLt⟩)
      hdegree hZnonzero
    let kNat := (wirePairSuffix (wirePairSuffix (sourceHSControlProgram C scale source))).length
    have hmatrixLen : matrix.length = outerW.length * (kNat * (mm + 3)) := by
      have hrowWidth : sourceMIPMatrixRowWidth C scale u source =
          (mm + 3) * outerW.length := by
        simp [sourceMIPMatrixRowWidth, hgraph, outerW]
      have hfuel : (sourceHSQueryRuler C scale source).length = kNat := by
        simp only [kNat, sourceHSControlProgram, wirePairSuffix_wirePair]
      dsimp only [matrix]
      rw [sourceMIPMatrixProgram_length]
      simp only [wirePairPrefix_wirePair]
      rw [hfuel, hrowWidth]
      ring
    let k := gapPCSQueryCount (mm + 2) (gridOf iota).card
    have hgridCard : (gridOf iota).card = 2 ^ e := by
      rw [card_gridOf]
      exact hinnerCard
    have hkJ : kNat = k := by
      have hctrl := sourceHSControlProgram_reflect C scale source
        (by rw [heSrc]; exact hroute)
      have hphys : kNat = gapPCSQueryCount (mm + 2) (2 ^ e) := by
        simpa only [kNat, ← hmm, ← he] using hctrl.2.2
      simpa only [k, hgridCard] using hphys
    have hmatrixLenJ : matrix.length = outerW.length * (k * (mm + 3)) := by
      rw [← hkJ]
      exact hmatrixLen
    let matrixTape : RandTape (outerW.length * (k * (mm + 3))) :=
      fun q => matrix.getD q.val false
    have hmatrixSlots := selectedAlpha_matrixSlots outerW matrix k (mm + 3)
      hmatrixLenJ
    have hmatrixRepr : List.ofFn matrixTape = matrix := hmatrixSlots.1
    have hrowWidth : sourceMIPMatrixRowWidth C scale u source =
        (mm + 3) * outerW.length := by
      simp [sourceMIPMatrixRowWidth, hgraph, outerW]
    let xTape : Fin k → Fin (mm + 3) → AdjoinRoot (modulus outerW) :=
      fun j row => outerBits (mipTapeSlots outerW.length (k * (mm + 3))
        matrixTape ⟨j.val * (mm + 3) + row.val, by
          calc
            j.val * (mm + 3) + row.val < j.val * (mm + 3) + (mm + 3) :=
              Nat.add_lt_add_left row.isLt _
            _ = (j.val + 1) * (mm + 3) := by ring
            _ ≤ k * (mm + 3) := Nat.mul_le_mul_right (mm + 3)
              (Nat.succ_le_of_lt j.isLt)⟩)
    have hxTape (j : Fin k) (row : Fin (mm + 3)) :
        xTape j row = (J.x (pointIndex x) j) row := by
      have hs := hmatrixSlots.2 j row
      dsimp only at hs
      rw [← hrowWidth] at hs
      change AdjoinRoot.mk (modulus outerW)
        (decode (List.ofFn (mipTapeSlots outerW.length (k * (mm + 3))
          matrixTape ⟨j.val * (mm + 3) + row.val, by
            calc
              j.val * (mm + 3) + row.val < j.val * (mm + 3) + (mm + 3) :=
                Nat.add_lt_add_left row.isLt _
              _ = (j.val + 1) * (mm + 3) := by ring
              _ ≤ k * (mm + 3) := Nat.mul_le_mul_right (mm + 3)
                (Nat.succ_le_of_lt j.isLt)⟩))) = (J.x (pointIndex x) j) row
      rw [hs]
      exact hmatrix j row
    let Ztape : RandTape (outerW.length * scale) :=
      fun q => zFlat.getD q.val false
    have hsampleTape := selectedAlpha_sampledVarietyTape outerW (mm + 3)
      scale Rt
    rw [hRtWord] at hsampleTape
    have hZtapeRepr : List.ofFn Ztape = zFlat := hsampleTape.1
    have hZcoord (t : Fin scale) :
        AdjoinRoot.mk (modulus outerW)
          (decode (List.ofFn (mipTapeSlots outerW.length scale Ztape t))) =
        omega.2 t := hsampleTape.2 t
    have hkword : kword = List.replicate k false := by
      change List.replicate kNat false = List.replicate k false
      rw [hkJ]
    have hNwordEq : Nword = List.replicate N false := by
      simp only [Nword, N]
    have hVscalar := HSArbitraryGridProduct.hsWeightedV0Program_varietyZero
      scale outerW (List.replicate N false) N k (mm + 3) i Ztape matrixTape hdegree
      (by simp only [List.length_replicate]) hN hcap hk
    have hVrow := HSArbitraryGridProduct.hsWeightedV0VectorProgram_row_decode
      scale outerW Nword kword M zFlat matrix
      (show Fin M.length from ⟨i.val,
        by simp only [M, List.length_replicate]; exact i.isLt⟩)
    rw [hkword] at hVrow
    rw [hNwordEq] at hVrow
    dsimp only at hVscalar
    rw [hZtapeRepr, hmatrixRepr] at hVscalar
    have hzFun :
        (fun t : Fin scale => outerBits (mipTapeSlots outerW.length scale
          Ztape t)) = omega.2 := by
      funext t
      have h := hZcoord t
      change outerBits (mipTapeSlots outerW.length scale Ztape t) = omega.2 t at h
      exact h
    have hxFun : xTape = fun j row => (J.x (pointIndex x) j) row := by
      funext j row
      exact hxTape j row
    rw [hzFun] at hVscalar
    have hxLiteral :
        (fun j : Fin k => fun v : Fin (mm + 3) =>
          outerBits (mipTapeSlots outerW.length (k * (mm + 3)) matrixTape
            ⟨j.val * (mm + 3) + v.val, by
              calc
                j.val * (mm + 3) + v.val < j.val * (mm + 3) + (mm + 3) :=
                  Nat.add_lt_add_left v.isLt _
                _ = (j.val + 1) * (mm + 3) := by ring
                _ ≤ k * (mm + 3) := Nat.mul_le_mul_right (mm + 3)
                  (Nat.succ_le_of_lt j.isLt)⟩)) =
          (fun j v => (J.x (pointIndex x) j) v) := by
      funext j v
      exact hxTape j v
    rw [hxLiteral] at hVscalar
    have hVfield := congrArg (AdjoinRoot.mk (modulus outerW)) hVrow
    simp only [M] at hVfield
    rw [hVscalar] at hVfield
    have hden := PCP.HarshaSudan.HSFullTapeVanishing.sampledVanishing_eq_fullTape
      scale outerW (mm + 3) N Rt hN hcap
    dsimp only at hden
    rw [hRtWord] at hden
    rw [← hZN] at hden
    change AdjoinRoot.mk (modulus outerW) (decode Zword) =
      MvPolynomial.eval omega.2 (zS (canonicalGrid outerBits hcap)) at hden
    dsimp only at halpha
    have hslotA : tapeFieldSlotProgram
        (UniqueGames.DKKMS.wirePair (List.replicate outerW.length false)
          (UniqueGames.DKKMS.wirePair (List.replicate i.val true) aFlat)) =
        frontierFieldSlot outerW.length aFlat i.val := by
      simp only [tapeFieldSlotProgram_eq_wire, UniqueGames.DKKMS.wirePairPrefix_wirePair,
        UniqueGames.DKKMS.wirePairSuffix_wirePair,
        List.length_replicate, frontierFieldSlot, Nat.mul_comm]
    have hslotV : tapeFieldSlotProgram
        (UniqueGames.DKKMS.wirePair (List.replicate outerW.length false)
          (UniqueGames.DKKMS.wirePair (List.replicate i.val true) vFlat)) =
        frontierFieldSlot outerW.length vFlat i.val := by
      simp only [tapeFieldSlotProgram_eq_wire, UniqueGames.DKKMS.wirePairPrefix_wirePair,
        UniqueGames.DKKMS.wirePairSuffix_wirePair,
        List.length_replicate, frontierFieldSlot, Nat.mul_comm]
    rw [hslotA, hslotV] at halpha
    rw [hanchor] at halpha
    dsimp only [vFlat, M] at halpha
    rw [hkword] at halpha
    rw [hNwordEq] at halpha
    rw [hVfield] at halpha
    rw [hden] at halpha
    rw [hkeyAlpha]
    simp only [alphaOf]
    change _ = (omega.1.1.pointAt omega.1.2 i -
      MvPolynomial.eval omega.2
        (varietyZero (canonicalGrid outerBits hcap)
          (canonicalGridTupleEmbedding outerBits hcap hk)
          (fun j v => (J.x (pointIndex x) j) v) i)) /
      MvPolynomial.eval omega.2 (zS (canonicalGrid outerBits hcap))
    dsimp only [M, vFlat, outerBits]
    rw [hkword]
    rw [hNwordEq]
    exact halpha
  have hthird :
      ∀ (R T : RandTape ((e * u) * (3 * (mm + 3) + 2 + scale))),
        let Rt : RandTape (outerW.length * (3 * (mm + 3) + 2 + scale)) :=
          fun i => R ⟨i.val, by simpa [outerW] using i.isLt⟩
        let Tt : RandTape (outerW.length * (3 * (mm + 3) + 2 + scale)) :=
          fun i => T ⟨i.val, by simpa [outerW] using i.isLt⟩
        let omegaR := fullMIPCoeffTapeEquiv (modulus outerW) outerW.length
          (mm + 3) scale (modulus_monic outerW)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW)) Rt
        let omegaT := fullMIPCoeffTapeEquiv (modulus outerW) outerW.length
          (mm + 3) scale (modulus_monic outerW)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW)) Tt
        let jSel := UniformConstraintSelector.dropHead
          (AdjoinRoot (modulus outerW)) (mm + 2)
          (tailEquiv := pointIndex)
        omegaR.OffGrid S → omegaT.OffGrid S →
        (sourceHSVarietyKeyProgram C scale u (wirePair source (List.ofFn R)) =
          sourceHSVarietyKeyProgram C scale u (wirePair source (List.ofFn T)) ↔
        (hsFullQuestions J S E jSel omegaR) 2 =
          (hsFullQuestions J S E jSel omegaT) 2) := by
    intro R T
    dsimp only
    intro hoffR hoffT
    let keyR := sourceHSVarietyKeyProgram C scale u
      (wirePair source (List.ofFn R))
    let keyT := sourceHSVarietyKeyProgram C scale u
      (wirePair source (List.ofFn T))
    let matrixR := wirePairPrefix keyR
    let matrixT := wirePairPrefix keyT
    let alphaR := wirePairSuffix keyR
    let alphaT := wirePairSuffix keyT
    have hR := hsem R hoffR
    have hT := hsem T hoffT
    have hgridCard : (gridOf iota).card = 2 ^ e := by
      rw [card_gridOf]
      exact hinnerCard
    have hqueryLen : (sourceHSQueryRuler C scale source).length = k := by
      have hctrl := sourceHSControlProgram_reflect C scale source
        (by rw [heSrc]; exact hroute)
      have hphys : (sourceHSQueryRuler C scale source).length =
          gapPCSQueryCount (mm + 2) (2 ^ e) := by
        simpa only [sourceHSControlProgram, wirePairSuffix_wirePair, ← hmm, ← he]
          using hctrl.2.2
      simpa only [k, hgridCard] using hphys
    have hrowWidth : sourceMIPMatrixRowWidth C scale u source =
        (mm + 3) * outerW.length := by
      simp [sourceMIPMatrixRowWidth, hgraph, outerW]
    have hlenR := sourceHSVarietyKeyProgram_lengths C scale u
      (wirePair source (List.ofFn R))
    have hlenT := sourceHSVarietyKeyProgram_lengths C scale u
      (wirePair source (List.ofFn T))
    have hmR : matrixR.length = k * ((mm + 3) * outerW.length) := by
      simpa only [matrixR, keyR, wirePairPrefix_wirePair, hqueryLen, hrowWidth] using hlenR.1
    have hmT : matrixT.length = k * ((mm + 3) * outerW.length) := by
      simpa only [matrixT, keyT, wirePairPrefix_wirePair, hqueryLen, hrowWidth] using hlenT.1
    have haR : alphaR.length = (mm + 3) * outerW.length := by
      simpa [alphaR, keyR, sourceMIPMatrixMMWord, hgraph, outerW]
        using hlenR.2
    have haT : alphaT.length = (mm + 3) * outerW.length := by
      simpa [alphaT, keyT, sourceMIPMatrixMMWord, hgraph, outerW]
        using hlenT.2
    let Rt : RandTape (outerW.length * (3 * (mm + 3) + 2 + scale)) :=
      fun i => R ⟨i.val, by simpa [outerW] using i.isLt⟩
    let Tt : RandTape (outerW.length * (3 * (mm + 3) + 2 + scale)) :=
      fun i => T ⟨i.val, by simpa [outerW] using i.isLt⟩
    let omegaR := fullMIPCoeffTapeEquiv (modulus outerW) outerW.length
      (mm + 3) scale (modulus_monic outerW)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW)) Rt
    let omegaT := fullMIPCoeffTapeEquiv (modulus outerW) outerW.length
      (mm + 3) scale (modulus_monic outerW)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW)) Tt
    let xR : Fin (mm + 2) → AdjoinRoot (modulus outerW) :=
      fun i => omegaR.1.1.2.1 i.succ
    let xT : Fin (mm + 2) → AdjoinRoot (modulus outerW) :=
      fun i => omegaT.1.1.2.1 i.succ
    have hMR (j : Fin k) (row : Fin (mm + 3)) :
        AdjoinRoot.mk (modulus outerW)
          (decode (frontierFieldSlot outerW.length
            (frontierFieldSlot ((mm + 3) * outerW.length)
              matrixR j.val) row.val)) = (J.x (pointIndex xR) j) row := by
      have h := hR.1 j row
      rw [hrowWidth] at h
      exact h
    have hMT (j : Fin k) (row : Fin (mm + 3)) :
        AdjoinRoot.mk (modulus outerW)
          (decode (frontierFieldSlot outerW.length
            (frontierFieldSlot ((mm + 3) * outerW.length)
              matrixT j.val) row.val)) = (J.x (pointIndex xT) j) row := by
      have h := hT.1 j row
      rw [hrowWidth] at h
      exact h
    have hAR (i : Fin (mm + 3)) :
        AdjoinRoot.mk (modulus outerW)
          (decode (frontierFieldSlot outerW.length alphaR i.val)) =
        alphaOf S E (J.x (pointIndex xR)) omegaR.2
          (omegaR.1.1.pointAt omegaR.1.2) i := hR.2 i
    have hAT (i : Fin (mm + 3)) :
        AdjoinRoot.mk (modulus outerW)
          (decode (frontierFieldSlot outerW.length alphaT i.val)) =
        alphaOf S E (J.x (pointIndex xT)) omegaT.2
          (omegaT.1.1.pointAt omegaT.1.2) i := hT.2 i
    have hM : matrixR = matrixT ↔
        J.x (pointIndex xR) = J.x (pointIndex xT) := by
      constructor
      · intro h
        funext j row
        calc
          (J.x (pointIndex xR) j) row =
              AdjoinRoot.mk (modulus outerW)
                (decode (frontierFieldSlot outerW.length
                  (frontierFieldSlot ((mm + 3) * outerW.length)
                    matrixR j.val) row.val)) := (hMR j row).symm
          _ = AdjoinRoot.mk (modulus outerW)
                (decode (frontierFieldSlot outerW.length
                  (frontierFieldSlot ((mm + 3) * outerW.length)
                    matrixT j.val) row.val)) := by rw [h]
          _ = (J.x (pointIndex xT) j) row := hMT j row
      · intro h
        apply (matrixWord_eq_iff_quotient_blocks outerW matrixR matrixT
          k (mm + 3) hmR hmT).2
        intro j row
        calc
          AdjoinRoot.mk (modulus outerW)
              (decode (frontierFieldSlot outerW.length
                (frontierFieldSlot ((mm + 3) * outerW.length)
                  matrixR j.val) row.val)) = (J.x (pointIndex xR) j) row :=
            hMR j row
          _ = (J.x (pointIndex xT) j) row := by rw [h]
          _ = AdjoinRoot.mk (modulus outerW)
              (decode (frontierFieldSlot outerW.length
                (frontierFieldSlot ((mm + 3) * outerW.length)
                  matrixT j.val) row.val)) := (hMT j row).symm
    have hA : alphaR = alphaT ↔
        alphaOf S E (J.x (pointIndex xR)) omegaR.2
          (omegaR.1.1.pointAt omegaR.1.2) =
        alphaOf S E (J.x (pointIndex xT)) omegaT.2
          (omegaT.1.1.pointAt omegaT.1.2) := by
      constructor
      · intro h
        funext i
        calc
          alphaOf S E (J.x (pointIndex xR)) omegaR.2
              (omegaR.1.1.pointAt omegaR.1.2) i =
            AdjoinRoot.mk (modulus outerW)
              (decode (frontierFieldSlot outerW.length alphaR i.val)) := (hAR i).symm
          _ = AdjoinRoot.mk (modulus outerW)
              (decode (frontierFieldSlot outerW.length alphaT i.val)) := by rw [h]
          _ = alphaOf S E (J.x (pointIndex xT)) omegaT.2
              (omegaT.1.1.pointAt omegaT.1.2) i := hAT i
      · intro h
        apply (flatWord_eq_iff_quotient_blocks outerW alphaR alphaT
          (mm + 3) haR haT).2
        intro i
        calc
          AdjoinRoot.mk (modulus outerW)
              (decode (frontierFieldSlot outerW.length alphaR i.val)) =
            alphaOf S E (J.x (pointIndex xR)) omegaR.2
              (omegaR.1.1.pointAt omegaR.1.2) i := hAR i
          _ = alphaOf S E (J.x (pointIndex xT)) omegaT.2
              (omegaT.1.1.pointAt omegaT.1.2) i := by rw [h]
          _ = AdjoinRoot.mk (modulus outerW)
              (decode (frontierFieldSlot outerW.length alphaT i.val)) := (hAT i).symm
    have hkeyR : keyR = wirePair matrixR alphaR := by
      simp only [keyR, matrixR, alphaR, sourceHSVarietyKeyProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
    have hkeyT : keyT = wirePair matrixT alphaT := by
      simp only [keyT, matrixT, alphaT, sourceHSVarietyKeyProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
    have hraw : keyR = keyT ↔ matrixR = matrixT ∧ alphaR = alphaT := by
      constructor
      · intro h
        exact ⟨congrArg wirePairPrefix h, congrArg wirePairSuffix h⟩
      · rintro ⟨hm, ha⟩
        rw [hkeyR, hkeyT, hm, ha]
    let paramR :=
      (J.x (pointIndex xR),
        alphaOf S E (J.x (pointIndex xR)) omegaR.2
          (omegaR.1.1.pointAt omegaR.1.2))
    let paramT :=
      (J.x (pointIndex xT),
        alphaOf S E (J.x (pointIndex xT)) omegaT.2
          (omegaT.1.1.pointAt omegaT.1.2))
    have hpair : (matrixR = matrixT ∧ alphaR = alphaT) ↔
        paramR = paramT := by
      constructor
      · rintro ⟨hm, ha⟩
        exact Prod.ext (hM.mp hm) (hA.mp ha)
      · intro hp
        exact ⟨hM.mpr (congrArg Prod.fst hp),
          hA.mpr (congrArg Prod.snd hp)⟩
    let jSel := UniformConstraintSelector.dropHead
      (AdjoinRoot (modulus outerW)) (mm + 2)
      (tailEquiv := pointIndex)
    let omegaR' : MIPRand (AdjoinRoot (modulus outerW)) (mm + 3) scale S :=
      fullMIPRandOffGridEquiv S ⟨omegaR, hoffR⟩
    let omegaT' : MIPRand (AdjoinRoot (modulus outerW)) (mm + 3) scale S :=
      fullMIPRandOffGridEquiv S ⟨omegaT, hoffT⟩
    have hqR : (hsFullQuestions J S E jSel omegaR) 2 =
        HSQuestion.toBounded S.card
          (Sum.inr (Sum.inr (mipVariety J S E jSel omegaR'))) := by
      dsimp only [hsFullQuestions]
      split_ifs with h
      · rfl
      · exact False.elim (h hoffR)
    have hqT : (hsFullQuestions J S E jSel omegaT) 2 =
        HSQuestion.toBounded S.card
          (Sum.inr (Sum.inr (mipVariety J S E jSel omegaT'))) := by
      dsimp only [hsFullQuestions]
      split_ifs with h
      · rfl
      · exact False.elim (h hoffT)
    have hq := hsMIPThirdQuestion_parameter_key_iff J S E jSel
      (by omega) omegaR' omegaT'
    have hparam : paramR = paramT ↔
        (hsFullQuestions J S E jSel omegaR) 2 =
          (hsFullQuestions J S E jSel omegaT) 2 := by
      rw [hqR, hqT]
      exact hq.symm
    exact hraw.trans (hpair.trans hparam)
  refine ⟨hsem, hthird, ?_⟩
  intro R T slotR slotT
  let Rt : RandTape (outerW.length * (3 * (mm + 3) + 2 + scale)) :=
    fun i => R ⟨i.val, by simpa [outerW] using i.isLt⟩
  let Tt : RandTape (outerW.length * (3 * (mm + 3) + 2 + scale)) :=
    fun i => T ⟨i.val, by simpa [outerW] using i.isLt⟩
  let omegaR := fullMIPCoeffTapeEquiv (modulus outerW) outerW.length
    (mm + 3) scale (modulus_monic outerW)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW)) Rt
  let omegaT := fullMIPCoeffTapeEquiv (modulus outerW) outerW.length
    (mm + 3) scale (modulus_monic outerW)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW)) Tt
  let jSel := UniformConstraintSelector.dropHead
    (AdjoinRoot (modulus outerW)) (mm + 2)
    (tailEquiv := pointIndex)
  have hstrict : N < 2 ^ outerW.length := by
    simpa only [N, outerW, List.length_ofFn, ← heSrc] using hcapacity'.2.1
  have hNword : sourceHSGridRuler C source = List.replicate N false := by
    simp only [N, sourceHSControlProgram, wirePairSuffix_wirePair, wirePairPrefix_wirePair,
      sourceHSGridRuler, List.length_replicate]
  have hRt : List.ofFn Rt = List.ofFn R := by
    simp only [Rt, outerW, List.length_ofFn]
    rfl
  have hTt : List.ofFn Tt = List.ofFn T := by
    simp only [Tt, outerW, List.length_ofFn]
    rfl
  let queryR := wirePair outerW (wirePair (List.replicate (mm + 3) false)
    (wirePair (List.replicate N false)
      (wirePair (List.replicate scale false) (List.ofFn Rt))))
  let queryT := wirePair outerW (wirePair (List.replicate (mm + 3) false)
    (wirePair (List.replicate N false)
      (wirePair (List.replicate scale false) (List.ofFn Tt))))
  have hflagR : wirePairPrefix (planeQuestionProgram queryR) = [true] ↔
      omegaR.OffGrid S := by
    simp only [queryR, planeQuestionProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
    exact offGridProgram_reflect outerW (mm + 3) scale N Rt
      outerBits hcap hstrict
  have hflagT : wirePairPrefix (planeQuestionProgram queryT) = [true] ↔
      omegaT.OffGrid S := by
    simp only [queryT, planeQuestionProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
    exact offGridProgram_reflect outerW (mm + 3) scale N Tt
      outerBits hcap hstrict
  have hflagCasesR : wirePairPrefix (planeQuestionProgram queryR) = [true] ∨
      wirePairPrefix (planeQuestionProgram queryR) = [false] := by
    simp only [queryR, planeQuestionProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
    erw [offGridProgram_eq]
    exact offGridFoldFlags_flag _ scale
  have hflagCasesT : wirePairPrefix (planeQuestionProgram queryT) = [true] ∨
      wirePairPrefix (planeQuestionProgram queryT) = [false] := by
    simp only [queryT, planeQuestionProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
    erw [offGridProgram_eq]
    exact offGridFoldFlags_flag _ scale
  have hflagFalseR : wirePairPrefix (planeQuestionProgram queryR) = [false] ↔
      ¬ omegaR.OffGrid S := by
    constructor
    · intro hfalse hoff
      have htrue := hflagR.mpr hoff
      rw [hfalse] at htrue
      cases htrue
    · intro hnot
      rcases hflagCasesR with htrue | hfalse
      · exact False.elim (hnot (hflagR.mp htrue))
      · exact hfalse
  have hflagFalseT : wirePairPrefix (planeQuestionProgram queryT) = [false] ↔
      ¬ omegaT.OffGrid S := by
    constructor
    · intro hfalse hoff
      have htrue := hflagT.mpr hoff
      rw [hfalse] at htrue
      cases htrue
    · intro hnot
      rcases hflagCasesT with htrue | hfalse
      · exact False.elim (hnot (hflagT.mp htrue))
      · exact hfalse
  have hpointR : sourceHSQuestionKeyProgram C scale u 0
      (wirePair source (List.ofFn R)) = wirePair [] (firstQuestionProgram queryR) := by
    simp only [sourceHSQuestionKeyProgram_eq_pair, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
      hgraph, hNword, hRt, queryR, List.length_replicate, ite_true]
    rfl
  have hkeyR (slot : Fin 3) :
      sourceHSQuestionKeyProgram C scale u slot
        (wirePair source (List.ofFn R)) =
        if slot = 0 then wirePair [] (firstQuestionProgram queryR)
        else if (wirePairPrefix (planeQuestionProgram queryR)).head? = some true then
          if slot = 1 then wirePair [false] (wirePairSuffix (planeQuestionProgram queryR))
          else wirePair [true] (sourceHSVarietyKeyProgram C scale u (wirePair source (List.ofFn R)))
        else if (wirePairPrefix (planeQuestionProgram queryR)).head? = some false then
          wirePair [] (firstQuestionProgram queryR)
        else [] := by
    simp only [sourceHSQuestionKeyProgram_eq_pair, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
      hgraph, hNword, hRt, queryR, List.length_replicate]
    rfl
  have hkeyT (slot : Fin 3) :
      sourceHSQuestionKeyProgram C scale u slot
        (wirePair source (List.ofFn T)) =
        if slot = 0 then wirePair [] (firstQuestionProgram queryT)
        else if (wirePairPrefix (planeQuestionProgram queryT)).head? = some true then
          if slot = 1 then wirePair [false] (wirePairSuffix (planeQuestionProgram queryT))
          else wirePair [true] (sourceHSVarietyKeyProgram C scale u (wirePair source (List.ofFn T)))
        else if (wirePairPrefix (planeQuestionProgram queryT)).head? = some false then
          wirePair [] (firstQuestionProgram queryT)
        else [] := by
    simp only [sourceHSQuestionKeyProgram_eq_pair, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
      hgraph, hNword, hTt, queryT, List.length_replicate]
    rfl
  have hfirst0 := hsFullQuestions_canonicalGrid_firstQuestion_key_iff
    outerW (mm + 3) scale N k _ _ hcap hstrict J E jSel Rt Tt
  have hfirst : firstQuestionProgram queryR = firstQuestionProgram queryT ↔
      (hsFullQuestions J S E jSel omegaR) 0 =
        (hsFullQuestions J S E jSel omegaT) 0 := by
    exact hfirst0
  have hsecond0 := hsFullQuestions_canonicalGrid_secondQuestion_key_iff
    outerW (mm + 3) scale N k _ _ hcap hstrict J E jSel Rt Tt
  have hsecond : planeQuestionProgram queryR = planeQuestionProgram queryT ↔
      (hsFullQuestions J S E jSel omegaR) 1 =
        (hsFullQuestions J S E jSel omegaT) 1 := by
    exact hsecond0
  have hthird' (hoffR : omegaR.OffGrid S)
      (hoffT : omegaT.OffGrid S) :
      sourceHSVarietyKeyProgram C scale u (wirePair source (List.ofFn R)) =
        sourceHSVarietyKeyProgram C scale u (wirePair source (List.ofFn T)) ↔
      (hsFullQuestions J S E jSel omegaR) 2 =
        (hsFullQuestions J S E jSel omegaT) 2 := by
    exact hthird R T hoffR hoffT
  have hzeroR (hnotR : ¬ omegaR.OffGrid S) :
      firstQuestionProgram queryR =
        List.replicate ((mm + 3) * outerW.length) false := by
    have hf := hflagFalseR.mpr hnotR
    simp only [queryR, planeQuestionProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair] at hf
    have hz := firstQuestionProgram_false outerW
      (List.replicate (mm + 3) false) (List.replicate N false)
      (List.replicate scale false) (List.ofFn Rt) hf
    simpa only [queryR, List.length_replicate,
      Nat.mul_comm] using hz
  have hzeroT (hnotT : ¬ omegaT.OffGrid S) :
      firstQuestionProgram queryT =
        List.replicate ((mm + 3) * outerW.length) false := by
    have hf := hflagFalseT.mpr hnotT
    simp only [queryT, planeQuestionProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair] at hf
    have hz := firstQuestionProgram_false outerW
      (List.replicate (mm + 3) false) (List.replicate N false)
      (List.replicate scale false) (List.ofFn Tt) hf
    simpa only [queryT, List.length_replicate,
      Nat.mul_comm] using hz
  have hqR0 (hoffR : omegaR.OffGrid S) :
      (hsFullQuestions J S E jSel omegaR) 0 =
        Sum.inl (omegaR.1.1.pointAt omegaR.1.2) := by
    simp [hsFullQuestions, hoffR, fullMIPRandOffGridEquiv,
      HSQuestion.toBounded, mipPoint]
  have hqT0 (hoffT : omegaT.OffGrid S) :
      (hsFullQuestions J S E jSel omegaT) 0 =
        Sum.inl (omegaT.1.1.pointAt omegaT.1.2) := by
    simp [hsFullQuestions, hoffT, fullMIPRandOffGridEquiv,
      HSQuestion.toBounded, mipPoint]
  have hqR1 (hoffR : omegaR.OffGrid S) :
      (hsFullQuestions J S E jSel omegaR) 1 =
        Sum.inr (Sum.inl omegaR.1.1) := by
    simp [hsFullQuestions, hoffR, fullMIPRandOffGridEquiv,
      HSQuestion.toBounded]
  have hqT1 (hoffT : omegaT.OffGrid S) :
      (hsFullQuestions J S E jSel omegaT) 1 =
        Sum.inr (Sum.inl omegaT.1.1) := by
    simp [hsFullQuestions, hoffT, fullMIPRandOffGridEquiv,
      HSQuestion.toBounded]
  have hqR2 (hoffR : omegaR.OffGrid S) :
      (hsFullQuestions J S E jSel omegaR) 2 =
        HSQuestion.toBounded S.card
          (Sum.inr (Sum.inr (mipVariety J S E jSel
            (fullMIPRandOffGridEquiv S ⟨omegaR, hoffR⟩)))) := by
    simp [hsFullQuestions, hoffR]
  have hqT2 (hoffT : omegaT.OffGrid S) :
      (hsFullQuestions J S E jSel omegaT) 2 =
        HSQuestion.toBounded S.card
          (Sum.inr (Sum.inr (mipVariety J S E jSel
            (fullMIPRandOffGridEquiv S ⟨omegaT, hoffT⟩)))) := by
    simp [hsFullQuestions, hoffT]
  have hqRgrid (hnotR : ¬ omegaR.OffGrid S) (slot : Fin 3) :
      (hsFullQuestions J S E jSel omegaR) slot = Sum.inl 0 := by
    simp [hsFullQuestions, hnotR]
  have hqTgrid (hnotT : ¬ omegaT.OffGrid S) (slot : Fin 3) :
      (hsFullQuestions J S E jSel omegaT) slot = Sum.inl 0 := by
    simp [hsFullQuestions, hnotT]
  have hgridKeyR (hnotR : ¬ omegaR.OffGrid S) (slot : Fin 3) :
      sourceHSQuestionKeyProgram C scale u slot
        (wirePair source (List.ofFn R)) =
        wirePair [] (List.replicate ((mm + 3) * outerW.length) false) := by
    rw [hkeyR slot]
    have hf := hflagFalseR.mpr hnotR
    have hz := hzeroR hnotR
    fin_cases slot <;>
      simp [hf, hz]
  have hgridKeyT (hnotT : ¬ omegaT.OffGrid S) (slot : Fin 3) :
      sourceHSQuestionKeyProgram C scale u slot
        (wirePair source (List.ofFn T)) =
        wirePair [] (List.replicate ((mm + 3) * outerW.length) false) := by
    rw [hkeyT slot]
    have hf := hflagFalseT.mpr hnotT
    have hz := hzeroT hnotT
    fin_cases slot <;>
      simp [hf, hz]
  have hfirstZeroT (hnotT : ¬ omegaT.OffGrid S) :
      firstQuestionProgram queryR =
        List.replicate ((mm + 3) * outerW.length) false ↔
      (hsFullQuestions J S E jSel omegaR) 0 = Sum.inl 0 := by
    have h := hfirst
    rw [hzeroT hnotT, hqTgrid hnotT 0] at h
    exact h
  have hfirstZeroR (hnotR : ¬ omegaR.OffGrid S) :
      List.replicate ((mm + 3) * outerW.length) false =
        firstQuestionProgram queryT ↔
      Sum.inl 0 = (hsFullQuestions J S E jSel omegaT) 0 := by
    have h := hfirst
    rw [hzeroR hnotR, hqRgrid hnotR 0] at h
    exact h
  change sourceHSQuestionKeyProgram C scale u slotR
      (wirePair source (List.ofFn R)) =
      sourceHSQuestionKeyProgram C scale u slotT
        (wirePair source (List.ofFn T)) ↔
      (hsFullQuestions J S E jSel omegaR) slotR =
        (hsFullQuestions J S E jSel omegaT) slotT
  by_cases hoffR : omegaR.OffGrid S
  · by_cases hoffT : omegaT.OffGrid S
    · have hfR := hflagR.mpr hoffR
      have hfT := hflagT.mpr hoffT
      have hOffR := hfR
      have hOffT := hfT
      simp only [queryR, planeQuestionProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair] at hOffR
      simp only [queryT, planeQuestionProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair] at hOffT
      have hplaneR := planeQuestionProgram_true outerW
        (List.replicate (mm + 3) false) (List.replicate N false)
        (List.replicate scale false) (List.ofFn Rt) hOffR
      have hplaneT := planeQuestionProgram_true outerW
        (List.replicate (mm + 3) false) (List.replicate N false)
        (List.replicate scale false) (List.ofFn Tt) hOffT
      have hplanePayload :
          wirePairSuffix (planeQuestionProgram queryR) =
            wirePairSuffix (planeQuestionProgram queryT) ↔
          planeQuestionProgram queryR = planeQuestionProgram queryT := by
        constructor
        · intro hp
          have hpr : planeQuestionProgram queryR =
              wirePair [true] ((List.ofFn Rt).take
                (3 * (List.replicate (mm + 3) false).length * outerW.length)) :=
            hplaneR
          have hpt : planeQuestionProgram queryT =
              wirePair [true] ((List.ofFn Tt).take
                (3 * (List.replicate (mm + 3) false).length * outerW.length)) :=
            hplaneT
          rw [hpr, hpt] at hp ⊢
          simp only [wirePairSuffix_wirePair] at hp
          rw [hp]
        · intro h
          exact congrArg wirePairSuffix h
      rw [hkeyR slotR, hkeyT slotT]
      fin_cases slotR <;> fin_cases slotT
      · change wirePair [] (firstQuestionProgram queryR) =
          wirePair [] (firstQuestionProgram queryT) ↔
          (hsFullQuestions J S E jSel omegaR) 0 =
            (hsFullQuestions J S E jSel omegaT) 0
        calc
          (wirePair [] (firstQuestionProgram queryR) =
            wirePair [] (firstQuestionProgram queryT)) ↔
              firstQuestionProgram queryR = firstQuestionProgram queryT := by
                constructor
                · intro h
                  have hs := congrArg wirePairSuffix h
                  simpa only [wirePairSuffix_wirePair] using hs
                · intro h
                  rw [h]
          _ ↔ _ := hfirst
      · simp only [hfR, hfT, List.head?_cons, ite_true]
        change wirePair [] (firstQuestionProgram queryR) =
          wirePair [false] (wirePairSuffix (planeQuestionProgram queryT)) ↔
          (hsFullQuestions J S E jSel omegaR) 0 =
            (hsFullQuestions J S E jSel omegaT) 1
        rw [hqR0 hoffR, hqT1 hoffT]
        constructor
        · intro h
          have ht := congrArg wirePairPrefix h
          simp only [wirePairPrefix_wirePair] at ht
          cases ht
        · intro h
          cases h
      · simp only [hfR, hfT, List.head?_cons, ite_true]
        change wirePair [] (firstQuestionProgram queryR) =
          wirePair [true] (sourceHSVarietyKeyProgram C scale u
            (wirePair source (List.ofFn T))) ↔
          (hsFullQuestions J S E jSel omegaR) 0 =
            (hsFullQuestions J S E jSel omegaT) 2
        rw [hqR0 hoffR, hqT2 hoffT]
        constructor
        · intro h
          have ht := congrArg wirePairPrefix h
          simp only [wirePairPrefix_wirePair] at ht
          cases ht
        · intro h
          cases h
      · simp only [hfR, hfT, List.head?_cons, ite_true]
        change wirePair [false] (wirePairSuffix (planeQuestionProgram queryR)) =
          wirePair [] (firstQuestionProgram queryT) ↔
          (hsFullQuestions J S E jSel omegaR) 1 =
            (hsFullQuestions J S E jSel omegaT) 0
        rw [hqR1 hoffR, hqT0 hoffT]
        constructor
        · intro h
          have ht := congrArg wirePairPrefix h
          simp only [wirePairPrefix_wirePair] at ht
          cases ht
        · intro h
          cases h
      · simp only [hfR, hfT, List.head?_cons, ite_true]
        change wirePair [false] (wirePairSuffix (planeQuestionProgram queryR)) =
          wirePair [false] (wirePairSuffix (planeQuestionProgram queryT)) ↔
          (hsFullQuestions J S E jSel omegaR) 1 =
            (hsFullQuestions J S E jSel omegaT) 1
        calc
          (wirePair [false] (wirePairSuffix (planeQuestionProgram queryR)) =
            wirePair [false] (wirePairSuffix (planeQuestionProgram queryT))) ↔
              wirePairSuffix (planeQuestionProgram queryR) =
                wirePairSuffix (planeQuestionProgram queryT) := by
                constructor
                · intro h
                  have hs := congrArg wirePairSuffix h
                  simpa only [wirePairSuffix_wirePair] using hs
                · intro h
                  rw [h]
          _ ↔ planeQuestionProgram queryR = planeQuestionProgram queryT :=
            hplanePayload
          _ ↔ _ := hsecond
      · simp only [hfR, hfT, List.head?_cons, ite_true]
        change wirePair [false] (wirePairSuffix (planeQuestionProgram queryR)) =
          wirePair [true] (sourceHSVarietyKeyProgram C scale u
            (wirePair source (List.ofFn T))) ↔
          (hsFullQuestions J S E jSel omegaR) 1 =
            (hsFullQuestions J S E jSel omegaT) 2
        rw [hqR1 hoffR, hqT2 hoffT]
        constructor
        · intro h
          have ht := congrArg wirePairPrefix h
          simp only [wirePairPrefix_wirePair] at ht
          cases ht
        · intro h
          cases h
      · simp only [hfR, hfT, List.head?_cons, ite_true]
        change wirePair [true] (sourceHSVarietyKeyProgram C scale u
            (wirePair source (List.ofFn R))) =
          wirePair [] (firstQuestionProgram queryT) ↔
          (hsFullQuestions J S E jSel omegaR) 2 =
            (hsFullQuestions J S E jSel omegaT) 0
        rw [hqR2 hoffR, hqT0 hoffT]
        constructor
        · intro h
          have ht := congrArg wirePairPrefix h
          simp only [wirePairPrefix_wirePair] at ht
          cases ht
        · intro h
          cases h
      · simp only [hfR, hfT, List.head?_cons, ite_true]
        change wirePair [true] (sourceHSVarietyKeyProgram C scale u
            (wirePair source (List.ofFn R))) =
          wirePair [false] (wirePairSuffix (planeQuestionProgram queryT)) ↔
          (hsFullQuestions J S E jSel omegaR) 2 =
            (hsFullQuestions J S E jSel omegaT) 1
        rw [hqR2 hoffR, hqT1 hoffT]
        constructor
        · intro h
          have ht := congrArg wirePairPrefix h
          simp only [wirePairPrefix_wirePair] at ht
          cases ht
        · intro h
          cases h
      · simp only [hfR, hfT, List.head?_cons, ite_true]
        change wirePair [true] (sourceHSVarietyKeyProgram C scale u
            (wirePair source (List.ofFn R))) =
          wirePair [true] (sourceHSVarietyKeyProgram C scale u
            (wirePair source (List.ofFn T))) ↔
          (hsFullQuestions J S E jSel omegaR) 2 =
            (hsFullQuestions J S E jSel omegaT) 2
        calc
          (wirePair [true] (sourceHSVarietyKeyProgram C scale u
            (wirePair source (List.ofFn R))) =
            wirePair [true] (sourceHSVarietyKeyProgram C scale u
              (wirePair source (List.ofFn T)))) ↔
            sourceHSVarietyKeyProgram C scale u
              (wirePair source (List.ofFn R)) =
            sourceHSVarietyKeyProgram C scale u
              (wirePair source (List.ofFn T)) := by
              constructor
              · intro h
                have hs := congrArg wirePairSuffix h
                simpa only [wirePairSuffix_wirePair] using hs
              · intro h
                rw [h]
          _ ↔ _ := hthird' hoffR hoffT
    · have hfR := hflagR.mpr hoffR
      rw [hgridKeyT hoffT slotT, hqTgrid hoffT slotT,
        hkeyR slotR]
      fin_cases slotR
      · change wirePair [] (firstQuestionProgram queryR) =
          wirePair [] (List.replicate ((mm + 3) * outerW.length) false) ↔
          (hsFullQuestions J S E jSel omegaR) 0 = Sum.inl 0
        calc
          (wirePair [] (firstQuestionProgram queryR) =
            wirePair [] (List.replicate ((mm + 3) * outerW.length) false)) ↔
              firstQuestionProgram queryR =
                List.replicate ((mm + 3) * outerW.length) false := by
                constructor
                · intro h
                  have hs := congrArg wirePairSuffix h
                  simpa only [wirePairSuffix_wirePair] using hs
                · intro h
                  rw [h]
          _ ↔ _ := hfirstZeroT hoffT
      · simp only [hfR, List.head?_cons, ite_true]
        change wirePair [false] (wirePairSuffix (planeQuestionProgram queryR)) =
          wirePair [] (List.replicate ((mm + 3) * outerW.length) false) ↔
          (hsFullQuestions J S E jSel omegaR) 1 = Sum.inl 0
        rw [hqR1 hoffR]
        constructor
        · intro h
          have ht := congrArg wirePairPrefix h
          simp only [wirePairPrefix_wirePair] at ht
          cases ht
        · intro h
          cases h
      · simp only [hfR, List.head?_cons, ite_true]
        change wirePair [true] (sourceHSVarietyKeyProgram C scale u
            (wirePair source (List.ofFn R))) =
          wirePair [] (List.replicate ((mm + 3) * outerW.length) false) ↔
          (hsFullQuestions J S E jSel omegaR) 2 = Sum.inl 0
        rw [hqR2 hoffR]
        constructor
        · intro h
          have ht := congrArg wirePairPrefix h
          simp only [wirePairPrefix_wirePair] at ht
          cases ht
        · intro h
          cases h
  · by_cases hoffT : omegaT.OffGrid S
    · have hfT := hflagT.mpr hoffT
      rw [hgridKeyR hoffR slotR, hqRgrid hoffR slotR,
        hkeyT slotT]
      fin_cases slotT
      · change wirePair [] (List.replicate ((mm + 3) * outerW.length) false) =
          wirePair [] (firstQuestionProgram queryT) ↔
          Sum.inl 0 = (hsFullQuestions J S E jSel omegaT) 0
        calc
          (wirePair [] (List.replicate ((mm + 3) * outerW.length) false) =
            wirePair [] (firstQuestionProgram queryT)) ↔
              List.replicate ((mm + 3) * outerW.length) false =
                firstQuestionProgram queryT := by
                constructor
                · intro h
                  have hs := congrArg wirePairSuffix h
                  simpa only [wirePairSuffix_wirePair] using hs
                · intro h
                  rw [h]
          _ ↔ _ := hfirstZeroR hoffR
      · simp only [hfT, List.head?_cons, ite_true]
        change wirePair [] (List.replicate ((mm + 3) * outerW.length) false) =
          wirePair [false] (wirePairSuffix (planeQuestionProgram queryT)) ↔
          Sum.inl 0 = (hsFullQuestions J S E jSel omegaT) 1
        rw [hqT1 hoffT]
        constructor
        · intro h
          have ht := congrArg wirePairPrefix h
          simp only [wirePairPrefix_wirePair] at ht
          cases ht
        · intro h
          cases h
      · simp only [hfT, List.head?_cons, ite_true]
        change wirePair [] (List.replicate ((mm + 3) * outerW.length) false) =
          wirePair [true] (sourceHSVarietyKeyProgram C scale u
            (wirePair source (List.ofFn T))) ↔
          Sum.inl 0 = (hsFullQuestions J S E jSel omegaT) 2
        rw [hqT2 hoffT]
        constructor
        · intro h
          have ht := congrArg wirePairPrefix h
          simp only [wirePairPrefix_wirePair] at ht
          cases ht
        · intro h
          cases h
    · rw [hgridKeyR hoffR slotR, hgridKeyT hoffT slotT,
        hqRgrid hoffR slotR, hqTgrid hoffT slotT]
      simp

end BinaryPolynomial
end
end PCP.HarshaSudan
