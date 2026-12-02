import PCP.BGHSV04.General.Tiled.Index
import PCP.BGHSV04.General.Tiled.Claim85Width

/-!
# The weighted Claim-8.5 category split with fixed-width input queries

Claim 8.5 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan (*Robust PCPs of Proximity*, §8) splits
the distance of an accepting local view from the decoded local view into an input part and a proof
part. This file proves the split at the weighted level for the tiled verifier, whose input queries
are `w` positions tiled over the sampled line's input slot (`proximityInputSlotTiled w = Fin w`).
It is the fixed-width analogue of `bundledPhysicalGeneral_goodLine_weightedCategorySplitRep`,
where each input location is repeated a line-dependent number of times.

The proof composes two results that are generic in the input type `I`:

* `bundledPhysicalGeneral_localClaim85CategorySplitTile` gives the local split at `I = Fin w`,
  with the input alternative weakened from `τ` to `τ - loss`, where `loss` bounds the tiling's
  imbalance;
* `bundledPhysicalShort_weightedClaim85CategorySplitRep` transports a local split through the
  factorial repetition of the queries, given an equivalence `A ⊕ (F ⊕ I) ≃ Fin N` of query slots.

The remaining step is to identify the verifier's input query addresses with the tiling, which is
`proximityInputTileIndex_eq`: the address map agrees with the tiling on every line whose input
slot is nonempty, in particular on the lines carrying a Claim-8.5 obligation.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open Classical

noncomputable section

set_option maxHeartbeats 24000000 in
/-- **The Claim-8.5 category split at the weighted level, with fixed-width input queries.**  Let
`c` be an accepting answer vector of the tiled verifier on a random string `R` whose line
satisfies the local repair event at threshold `τ`, and let the line's input slot be nonempty with at
most `w` elements and imbalance `|slot|/w ≤ loss`. Then `c` differs from the decoded local view
either on the input queries, in weighted relative distance at least `τ - loss`, or on the proof
queries, in weighted relative distance at least `|F| / (|S| + |F|) · 1/2`, where
`S = bundledPhysicalGeneralQuerySlot F h`.

The width `w` and the bound `loss` are parameters; `PCP.BGHSV04.General.TiledWindow.InputBudget`
fixes the values used in §8.3. -/
theorem bundledPhysicalGeneral_goodLine_weightedCategorySplitTiled
    {w : ℕ} {loss : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound
      inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (hwpos : 0 < w)
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F (n + 1))) → Fin 2)
    (R : GeneralTestRandom F Y l n h pivot)
    (hdir : direction R.1.lowLine.1 (pivot R.1.lowLine.1) ≠ 0)
    (decodedAt : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1))
    (hdecodeAt : ∀ x,
      fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1))
        (Fin.ofBits (binaryDecodedProofNearest z (bundledProofPosition x))) = some (decodedAt x))
    (p₀ : Polynomial F)
    (correctedWord : Fin K → Fin 2)
    (hcorrected : ∀ i : proximityInputSlot direction pivot R.1.lowLine inputPoint,
      ∀ t : F,
        inputPoint i.1 = canonicalLinePoint direction pivot R.1.lowLine t →
          correctedWord i.1 =
            if zmodTwoToBool (basis.repr (p₀.eval t) ⟨2, by omega⟩)
            then 1 else 0)
    {τ : ℝ}
    (hrepair : claim85LocalRepairEvent
      (fun _ t => decodedAt (canonicalLinePoint direction pivot R.1.lowLine t)
        (assignmentSlot ⟨0, hl⟩))
      (fun _ => p₀)
      (fun s => claim85InputRepairDistance
        (fun s => finiteFieldLineEventDensity (inputLocationEvent inputPoint) direction
          (s.1, s.2.1))
        (fun s => finiteFieldLineEventDensity
          (inputMismatchEvent inputPoint
            (fun i => eccBoolToFinTwo (binaryExtractInput z i)) correctedWord)
          direction (s.1, s.2.1)) s)
      degreeBound τ R.1.lowLine)
    (hw : Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint) ≤ w)
    (hloss : (Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint) : ℝ) / (w : ℝ) ≤
      loss)
    (c : Fin (factorialQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h)) →
      MixedQueryAnswer bundleBits)
    (hc : c ∈ exactWeightedAcceptingBaseCandidates
      (bundledPhysicalGeneralSymbolQueryVerifierTiled w
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
      () R)
    (hIpos : 0 < Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint)) :
    let MV := bundledPhysicalGeneralSymbolQueryVerifierTiled w
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    (τ - loss ≤ weightedInputRelativeDistance (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat)
        MV () R (MV.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R) c) ∨
      ((Fintype.card F : ℝ) /
          (Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F : ℕ) *
            (1 / 2 : ℝ) ≤
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat)
          MV () R (MV.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R) c) := by
  classical
  dsimp only
  let Vfull := bundledPhysicalGeneralFullQueryVerifierTiled w
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let MV := symbolQueryLift Vfull hbits
  let I₀ := proximityInputSlot direction pivot R.1.lowLine inputPoint
  let S := bundledPhysicalGeneralFullQuerySlotTiled w F h
  let N := Nat.card S
  let hRepeat := bundledPhysicalGeneralFullQuerySlotTiled_repeat_spec w F h
  let e : S ≃ Fin N := bundledPhysicalGeneralFullQuerySlotTiled_equivFin w F h
  let eQ : (bundledPhysicalGeneralQuerySlot F h ⊕ (F ⊕ proximityInputSlotTiled w)) ≃ Fin N := e
  let t := factorialQueryRepeat (bundledPhysicalGeneralFullQueryCountTiled w F h) N
  let : Fintype I₀ := Fintype.ofFinite _
  let : Nonempty I₀ := (Nat.card_pos_iff.mp hIpos).1
  let actualInput : Fin K → Fin 2 := fun i => eccBoolToFinTwo (binaryExtractInput z i)
  let word₀ : I₀ → Fin 2 := fun i => actualInput i.1
  let corrected₀ : I₀ → Fin 2 := fun i => correctedWord i.1
  let actual : F → F := fun s =>
    decodedAt (canonicalLinePoint direction pivot R.1.lowLine s) (assignmentSlot ⟨0, hl⟩)
  let ambient : Fin (K + bundledProofLength F (n + 1)) → Fin (2 ^ bundleBits) :=
    Fin.append (fun i => boolSymbol hbits (binaryExtractInput z i))
      (fun i => Fin.ofBits (binaryDecodedProofNearest z i))
  let baseView : S → Fin (2 ^ bundleBits) := fun s =>
    ambient (bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes inputPoint R s)
  let uLocal : Fin N → Fin (2 ^ bundleBits) := PCP.RobustLTC.MProduct.reindexWord e baseView
  let P : Fin N → Prop := fun i => localProofTag (eQ.symm i)
  let PI : Fin N → Prop := fun i => localInputTag (eQ.symm i)
  let : DecidablePred P := fun i => Classical.propDecidable _
  let : DecidablePred PI := fun i => Classical.propDecidable _
  have hI₀pos : 0 < Fintype.card I₀ := by simpa [I₀, Nat.card_eq_fintype_card] using hIpos
  have hRepeat' : N * t = factorialQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) :=
    hRepeat
  have hQ : 0 < factorialQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) :=
    Nat.factorial_pos _
  have ht : 0 < t := by
    have : 0 < N * t := by rw [hRepeat']; exact hQ
    exact Nat.pos_of_mul_pos_left this
  let T : Fin (factorialQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h)) →
      MixedQueryTarget K (bundledProofLength F (n + 1)) :=
    fun q => symbolQueryTarget (Vfull.query () R q)
  have hV : ∀ q, MV.query () R q = T q := fun _ => rfl
  have hPInput : ∀ q, mixedQueryTargetIsInput (T q) ↔
      PI (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
    intro q
    let qLocal : S := e.symm (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
    change mixedQueryTargetIsInput (symbolQueryTarget (Vfull.query () R q)) ↔
      localInputTag qLocal
    have hq : Vfull.query () R q =
        bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes inputPoint R
          qLocal := rfl
    rw [hq]
    cases hqLocal : qLocal with
    | inl q =>
        simp [bundledPhysicalGeneralFullQueryPositionTiled, symbolQueryTarget,
          mixedQueryTargetIsInput, localInputTag]
    | inr q =>
        cases hq' : q with
        | inl s =>
            simp [bundledPhysicalGeneralFullQueryPositionTiled, symbolQueryTarget,
              mixedQueryTargetIsInput, localInputTag]
        | inr i =>
            simp [bundledPhysicalGeneralFullQueryPositionTiled, symbolQueryTarget,
              mixedQueryTargetIsInput, localInputTag]
  have hPProof : ∀ q, mixedQueryTargetIsProof (T q) ↔
      P (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
    intro q
    let qLocal : S := e.symm (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
    change mixedQueryTargetIsProof (symbolQueryTarget (Vfull.query () R q)) ↔
      localProofTag qLocal
    have hq : Vfull.query () R q =
        bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes inputPoint R
          qLocal := rfl
    rw [hq]
    cases hqLocal : qLocal with
    | inl q =>
        simp [bundledPhysicalGeneralFullQueryPositionTiled, symbolQueryTarget,
          mixedQueryTargetIsProof, localProofTag]
    | inr q =>
        cases hq' : q with
        | inl s =>
            simp [bundledPhysicalGeneralFullQueryPositionTiled, symbolQueryTarget,
              mixedQueryTargetIsProof, localProofTag]
        | inr i =>
            simp [bundledPhysicalGeneralFullQueryPositionTiled, symbolQueryTarget,
              mixedQueryTargetIsProof, localProofTag]
  have hUCompat : ∀ q, mixedAnswerCompatible (T q)
      (MV.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R q) := fun q =>
    symbolQueryLift_localView_compatible Vfull hbits () (binaryExtractInput z)
      (binaryDecodedProofNearest z) R q
  have hc' : MV.acceptLocal () R c ∧ MV.queryCompatible () R c := (Finset.mem_filter.mp hc).2
  have hCCompat : ∀ q, mixedAnswerCompatible (T q) (c q) := fun q => hc'.1.1 q
  have hacc := hc'.1
  change (∀ q, mixedAnswerCompatible (symbolQueryTarget (Vfull.query () R q)) (c q)) ∧
    Vfull.acceptLocal () R (fun q => mixedSymbolAnswer hbits (c q)) at hacc
  rcases hacc.2 with ⟨view, hview, hread⟩
  rcases hview.2 with ⟨p, hpdeg, hpfield, hpinput⟩
  let cLocal : Fin N → Fin (2 ^ bundleBits) := PCP.RobustLTC.MProduct.reindexWord e view
  have hUDecode : ∀ q, mixedSymbolAnswer hbits
      (MV.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R q) =
        uLocal (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
    intro q
    let qLocal : S := e.symm (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
    have hreadU := congrFun (symbolQueryLift_localView_eq Vfull hbits ()
      (binaryExtractInput z) (binaryDecodedProofNearest z) R) q
    have hq : Vfull.query () R q =
        bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes inputPoint R
          qLocal := rfl
    calc
      mixedSymbolAnswer hbits
          (MV.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R q) =
          Vfull.localView () ambient R q := by simpa [ambient, MV] using hreadU
      _ = ambient (Vfull.query () R q) := rfl
      _ = ambient (bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes
          inputPoint R qLocal) := by rw [hq]
      _ = uLocal (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
        simp [uLocal, baseView, qLocal, PCP.RobustLTC.MProduct.reindexWord, e]
  have hCDecode : ∀ q, mixedSymbolAnswer hbits (c q) =
      cLocal (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
    intro q
    let qLocal : S := e.symm (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
    calc
      mixedSymbolAnswer hbits (c q) =
          bundledPhysicalGeneralFullRepeatedViewTiled w hRepeat view q := hread q
      _ = cLocal (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
        simp [cLocal, PCP.RobustLTC.MProduct.reindexWord,
          bundledPhysicalGeneralFullRepeatedViewTiled, e]
  let source : (bundledPhysicalGeneralQuerySlot F h ⊕ (F ⊕ proximityInputSlotTiled w)) → Fin (2 ^ bundleBits) :=
    fun s => uLocal (eQ s)
  let candidate : (bundledPhysicalGeneralQuerySlot F h ⊕ (F ⊕ proximityInputSlotTiled w)) → Fin (2 ^ bundleBits) :=
    fun s => cLocal (eQ s)
  have hsourceField : ∀ s : F,
      ∃ bundle : bundledProofAlphabet F l (n + 1),
        fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1))
            (source (Sum.inr (Sum.inl s))) = some bundle ∧
          bundle (assignmentSlot ⟨0, hl⟩) = actual s := by
    intro s
    have heq : source (Sum.inr (Sum.inl s)) =
        ambient (bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes inputPoint
          R (Sum.inr (Sum.inl s))) := by
      change ambient (bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes
          inputPoint R (eQ.symm (eQ (Sum.inr (Sum.inl s))))) =
        ambient (bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes
          inputPoint R (Sum.inr (Sum.inl s)))
      rw [eQ.symm_apply_apply]
    refine ⟨decodedAt (canonicalLinePoint direction pivot R.1.lowLine s), ?_, rfl⟩
    rw [heq]
    simpa [ambient, bundledPhysicalGeneralFullQueryPositionTiled] using
      hdecodeAt (canonicalLinePoint direction pivot R.1.lowLine s)
  have hcandidateField : ∀ s : F,
      ∃ bundle : bundledProofAlphabet F l (n + 1),
        fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1))
            (candidate (Sum.inr (Sum.inl s))) = some bundle ∧
          bundle (assignmentSlot ⟨0, hl⟩) = p.eval s := by
    intro s
    rcases hpfield s with ⟨bundle, hdecode, hvalue⟩
    have heq : candidate (Sum.inr (Sum.inl s)) = view (Sum.inr (Sum.inl s)) := by
      change view (eQ.symm (eQ (Sum.inr (Sum.inl s)))) = view (Sum.inr (Sum.inl s))
      rw [eQ.symm_apply_apply]
    exact ⟨bundle, heq ▸ hdecode, hvalue⟩
  let encode := binarySymbolEncode hbits
  have hencode : Function.Injective encode := fun x y hxy => Fin.castLE_injective hbits hxy
  have hsourceInput : ∀ i : proximityInputSlotTiled w,
      source (Sum.inr (Sum.inr i)) = encode (word₀ (proximityInputTiling w i)) := by
    intro i
    have heq : source (Sum.inr (Sum.inr i)) =
        ambient (bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes inputPoint
          R (Sum.inr (Sum.inr i))) := by
      change ambient (bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes
          inputPoint R (eQ.symm (eQ (Sum.inr (Sum.inr i))))) =
        ambient (bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes
          inputPoint R (Sum.inr (Sum.inr i)))
      rw [eQ.symm_apply_apply]
    have hidx := proximityInputTileIndex_eq w hK (direction := direction) (pivot := pivot)
      (line := R.1.lowLine) (inputPoint := inputPoint) i
    rw [heq]
    simp [ambient, bundledPhysicalGeneralFullQueryPositionTiled, hidx, word₀, actualInput,
      encode, binarySymbolEncode, boolSymbol, eccBoolToFinTwo]
  have hcandidateInput : p = p₀ → ∀ i : proximityInputSlotTiled w,
      candidate (Sum.inr (Sum.inr i)) = encode (corrected₀ (proximityInputTiling w i)) := by
    intro hp0 i
    set s := proximityInputTiling w (direction := direction) (pivot := pivot)
      (line := R.1.lowLine) (assignmentPoint := inputPoint) i with hsDef
    have hidx := proximityInputTileIndex_eq w hK (direction := direction) (pivot := pivot)
      (line := R.1.lowLine) (inputPoint := inputPoint) i
    have hpoint : inputPoint (proximityInputTileIndex w hK direction pivot R.1.lowLine inputPoint i)
        = canonicalLinePoint direction pivot R.1.lowLine (proximityInputWitness s) := by
      rw [hidx]; exact Classical.choose_spec s.2
    rcases hpinput i (proximityInputWitness s) hpoint with ⟨b, hcoord, hviewInput⟩
    rw [hp0] at hcoord
    have hbbool := zmodTwoToBool_eq_of_structuredBasisCoordinateValue_eq_binaryFieldValue
      basis ⟨2, by omega⟩ (p₀.eval (proximityInputWitness s)) b hcoord
    have hcorrected' : corrected₀ s =
        if zmodTwoToBool (basis.repr (p₀.eval (proximityInputWitness s)) ⟨2, by omega⟩)
          then 1 else 0 := by
      simpa [corrected₀] using hcorrected s (proximityInputWitness s) (Classical.choose_spec s.2)
    have henc : encode b = encode (corrected₀ s) := by
      rw [hcorrected', hbbool]
      fin_cases b <;> rfl
    have heq : candidate (Sum.inr (Sum.inr i)) = view (Sum.inr (Sum.inr i)) := by
      change view (eQ.symm (eQ (Sum.inr (Sum.inr i)))) = view (Sum.inr (Sum.inr i))
      rw [eQ.symm_apply_apply]
    rw [heq]
    exact hviewInput.trans henc
  have hrepair' :
      (p = p₀ → τ ≤ ((Finset.univ.filter fun i : I₀ => word₀ i ≠ corrected₀ i).card : ℝ) /
        Fintype.card I₀) ∧
      (p ≠ p₀ → (1 / 2 : ℝ) ≤ relativeDistance actual fun s : F => p.eval s) := by
    have hline := hrepair p hpdeg
    refine ⟨fun hp0 => ?_, fun hpne => by simpa [actual] using hline.2 hpne⟩
    have hinputArm := hline.1 hp0
    have heq := relativeDistance_proximityInputSlot_eq_claim85InputRepairDistance
      R.1.lowLine hdir inputPoint hinj actualInput correctedWord
    calc
      τ ≤ claim85InputRepairDistance
          (fun s => finiteFieldLineEventDensity (inputLocationEvent inputPoint) direction
            (s.1, s.2.1))
          (fun s => finiteFieldLineEventDensity
            (inputMismatchEvent inputPoint actualInput correctedWord)
            direction (s.1, s.2.1)) R.1.lowLine := by
        simpa [claim85LocalRepairEvent] using hinputArm
      _ = relativeDistance word₀ corrected₀ := heq.symm
      _ = ((Finset.univ.filter fun i : I₀ => word₀ i ≠ corrected₀ i).card : ℝ) /
          Fintype.card I₀ := by simp [relativeDistance, hammingDistance]
  have hw' : Fintype.card I₀ ≤ w := by rwa [← Nat.card_eq_fintype_card (α := I₀)]
  have hloss' : (Fintype.card I₀ : ℝ) / (w : ℝ) ≤ loss := by
    rwa [← Nat.card_eq_fintype_card (α := I₀)]
  have hsplitLocal := bundledPhysicalGeneral_localClaim85CategorySplitTile
    (A := bundledPhysicalGeneralQuerySlot F h)
    hl hwpos hw' hloss' source candidate encode hencode actual p p₀ word₀ corrected₀ τ
    hsourceField hcandidateField hsourceInput hcandidateInput hrepair'
  have hInputNum :
      (Finset.univ.filter (fun s : bundledPhysicalGeneralQuerySlot F h ⊕ (F ⊕ proximityInputSlotTiled w) =>
        localInputTag s ∧ source s ≠ candidate s)).card =
      (Finset.univ.filter (fun i : Fin N =>
        localInputTag (eQ.symm i) ∧ uLocal i ≠ cLocal i)).card := by
    simpa only [source, candidate, Equiv.apply_symm_apply] using
      (card_filter_equivFin eQ (fun s : bundledPhysicalGeneralQuerySlot F h ⊕ (F ⊕ proximityInputSlotTiled w) =>
        localInputTag s ∧ uLocal (eQ s) ≠ cLocal (eQ s)))
  have hInputDen :
      (Finset.univ.filter (fun s : bundledPhysicalGeneralQuerySlot F h ⊕ (F ⊕ proximityInputSlotTiled w) =>
        localInputTag s)).card =
      (Finset.univ.filter (fun i : Fin N => localInputTag (eQ.symm i))).card :=
    card_filter_equivFin eQ _
  have hProofNum :
      (Finset.univ.filter (fun s : bundledPhysicalGeneralQuerySlot F h ⊕ (F ⊕ proximityInputSlotTiled w) =>
        localProofTag s ∧ source s ≠ candidate s)).card =
      (Finset.univ.filter (fun i : Fin N =>
        localProofTag (eQ.symm i) ∧ uLocal i ≠ cLocal i)).card := by
    simpa only [source, candidate, Equiv.apply_symm_apply] using
      (card_filter_equivFin eQ (fun s : bundledPhysicalGeneralQuerySlot F h ⊕ (F ⊕ proximityInputSlotTiled w) =>
        localProofTag s ∧ uLocal (eQ s) ≠ cLocal (eQ s)))
  have hProofDen :
      (Finset.univ.filter (fun s : bundledPhysicalGeneralQuerySlot F h ⊕ (F ⊕ proximityInputSlotTiled w) =>
        localProofTag s)).card =
      (Finset.univ.filter (fun i : Fin N => localProofTag (eQ.symm i))).card :=
    card_filter_equivFin eQ _
  have hcat :
      (τ - loss ≤ ((Finset.univ.filter (fun i : Fin N =>
          localInputTag (eQ.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) /
          (Finset.univ.filter (fun i : Fin N => localInputTag (eQ.symm i))).card) ∨
      ((Fintype.card F : ℝ) /
          (Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F : ℕ) *
            (1 / 2 : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin N =>
          localProofTag (eQ.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) /
          (Finset.univ.filter (fun i : Fin N => localProofTag (eQ.symm i))).card) := by
    simpa only [hInputNum, hInputDen, hProofNum, hProofDen] using hsplitLocal
  have hInputPcard : 0 < (Finset.univ.filter PI).card := by
    refine Finset.card_pos.mpr ⟨eQ (Sum.inr (Sum.inr ⟨0, hwpos⟩)), ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change localInputTag (eQ.symm (eQ (Sum.inr (Sum.inr (⟨0, hwpos⟩ : proximityInputSlotTiled w)))))
    rw [eQ.symm_apply_apply]
    simp [localInputTag]
  have hProofPcard : 0 < (Finset.univ.filter P).card := by
    refine Finset.card_pos.mpr ⟨eQ (Sum.inl (Sum.inl 0)), ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change localProofTag (eQ.symm (eQ (Sum.inl (Sum.inl 0))))
    rw [eQ.symm_apply_apply]
    simp [localProofTag]
  have hweighted := bundledPhysicalShort_weightedClaim85CategorySplitRep
    (F := F) (A := bundledPhysicalGeneralQuerySlot F h) (I := proximityInputSlotTiled w)
    (X := Unit) (Rand := GeneralTestRandom F Y l n h pivot)
    (K := K) (proofLen := bundledProofLength F (n + 1)) (bundleBits := bundleBits)
    (queryCount := factorialQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h))
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) (N := N) (t := t)
    MV () R eQ T hRepeat' hV hPInput hPProof ht hInput hProof hbits
    (MV.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R) c
    uLocal cLocal hUCompat hCCompat hUDecode hCDecode hInputPcard hProofPcard hcat
  exact hweighted

end

end
end PCP.BGHSV04
