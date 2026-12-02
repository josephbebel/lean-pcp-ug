import PCP.BGHSV04.General.Tiled.Shares
import PCP.BGHSV04.General.Tiled.Binary
import PCP.BGHSV04.Binary.ExactWeightedDistance

/-!
# The four algebraic cases of Lemma 8.8 for the tiled verifier

In four of the five cases of the soundness proof (Lemma 8.8 of Ben-Sasson, Goldreich, Harsha, Sudan
and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*), the local view on
the proof positions is far from the accepting code; the "physical mass" `physicalMass` is a lower
bound on the number of proof positions (`bundledPhysicalGeneralQuerySlot`) times the expected
distance of the proof part of the local view from `bundledPhysicalGeneralBinaryAcceptingCode`.
This file turns such a bound into a lower bound on the expected binary distance to acceptance of
the tiled verifier with the §8.3 weighting. It is the tiled analogue of
`PCP.BGHSV04.General.FullCarrier.WeightedPhysical`.

There is no deviation loss here. `PCP.BGHSV04.General.Window.PhysicalArm` has to restrict the
pointwise coefficient `proofRepeat / N(R) / (inputRepeat + proofRepeat)` to a good event, because
the size `N(R)` of the query set with repeated input positions depends on the line and only the
Sampling upper tail bounds it by the window `W`; the contribution of the exceptional lines is lost,
and that loss is `generalWindowDeviationLoss`. For the tiled verifier `N` is the same on every line
and equals the query count (`bundledPhysicalGeneralFullQuerySlotTiled_card`), so the bound
`hNbound` is `le_of_eq` and the coefficient holds on every line: there is no good event, no
`badProb`, and no deviation loss.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit

noncomputable section

set_option maxHeartbeats 30000000 in
/-- For each random string `R` and each compatible accepting candidate `c` of the tiled verifier, if
`physicalMass` is at most `|proof slots|` times the distance of the proof part of the local view
from the accepting code, then `physicalMass ≤ (|proof slots| + |F|) · d`, where `d` is the
weighted proof-side relative distance (`weightedProofRelativeDistance`) of the local view from
`c`. -/
theorem bundledPhysicalGeneral_weightedProofRelativeDistance_ge_of_physicalDistanceTiled (w : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound
      inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hProof : 0 < proofRepeat)
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F (n + 1))) → Fin 2)
    (c : Fin (factorialQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h)) →
      MixedQueryAnswer bundleBits)
    (R : GeneralTestRandom F Y l n h pivot)
    (hc : c ∈ exactWeightedAcceptingBaseCandidates
      (bundledPhysicalGeneralSymbolQueryVerifierTiled w
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
      () R)
    (physicalMass : ℝ)
    (hphysicalMass : physicalMass ≤
      (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
        distanceToCode
          (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
          (fun q =>
            (Fin.append
              (fun i => boolSymbol hbits (binaryExtractInput z i))
              (fun i => Fin.ofBits (binaryDecodedProofNearest z i)))
            (Fin.natAdd K
              (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q)))) :
    physicalMass ≤
      ((Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F : ℕ) : ℝ) *
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat)
          (bundledPhysicalGeneralSymbolQueryVerifierTiled w
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
            direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
          () R
          ((bundledPhysicalGeneralSymbolQueryVerifierTiled w
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
            direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
            constraint).localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R) c := by
  classical
  let Vfull := bundledPhysicalGeneralFullQueryVerifierTiled w
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let Vsym := symbolQueryLift Vfull hbits
  let S := bundledPhysicalGeneralFullQuerySlotTiled w F h
  let N := Nat.card S
  let hRepeat := bundledPhysicalGeneralFullQuerySlotTiled_repeat_spec w F h
  let e : S ≃ Fin N :=
    bundledPhysicalGeneralFullQuerySlotTiled_equivFin w F h
  let ambient : Fin (K + bundledProofLength F (n + 1)) → Fin (2 ^ bundleBits) :=
    Fin.append
      (fun i => boolSymbol hbits (binaryExtractInput z i))
      (fun i => Fin.ofBits (binaryDecodedProofNearest z i))
  let baseView : S → Fin (2 ^ bundleBits) := fun s =>
    ambient (bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes inputPoint R s)
  let uLocal : Fin N → Fin (2 ^ bundleBits) :=
    PCP.RobustLTC.MProduct.reindexWord e baseView
  let P : Fin N → Prop := fun i => localProofTag (e.symm i)
  let : DecidablePred P := fun i => Classical.propDecidable _
  let t := factorialQueryRepeat (bundledPhysicalGeneralFullQueryCountTiled w F h) N
  have hRepeat' : N * t =
      factorialQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) := hRepeat
  have hQ : 0 < factorialQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) := by
    exact Nat.factorial_pos _
  have hprod : 0 < N * t := by
    rw [hRepeat']
    exact hQ
  have ht : 0 < t := Nat.pos_of_mul_pos_left hprod
  have hP : ∀ q, mixedQueryTargetIsProof
      (symbolQueryTarget (Vfull.query () R q)) ↔
      P (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
    intro q
    let qLocal : S := e.symm (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
    change mixedQueryTargetIsProof (symbolQueryTarget (Vfull.query () R q)) ↔
      localProofTag qLocal
    have hq : Vfull.query () R q =
        bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes inputPoint R
          qLocal := by
      rfl
    rw [hq]
    cases hqLocal : qLocal with
    | inl qphys =>
        simp [bundledPhysicalGeneralFullQueryPositionTiled, symbolQueryTarget,
          mixedQueryTargetIsProof, localProofTag]
    | inr qprox =>
        cases hqCase : qprox with
        | inl t =>
            simp [bundledPhysicalGeneralFullQueryPositionTiled, symbolQueryTarget,
              mixedQueryTargetIsProof, localProofTag]
        | inr i =>
            simp [bundledPhysicalGeneralFullQueryPositionTiled, symbolQueryTarget,
              mixedQueryTargetIsProof, localProofTag]
  have hV : ∀ q, Vsym.query () R q = symbolQueryTarget (Vfull.query () R q) := by
    intro q
    rfl
  have hUCompat : ∀ q, mixedAnswerCompatible
      (symbolQueryTarget (Vfull.query () R q))
      (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R q) := by
    intro q
    exact symbolQueryLift_localView_compatible Vfull hbits ()
      (binaryExtractInput z) (binaryDecodedProofNearest z) R q
  have hc' : Vsym.acceptLocal () R c ∧ Vsym.queryCompatible () R c := by
    change c ∈ exactWeightedAcceptingBaseCandidates Vsym () R at hc
    exact (Finset.mem_filter.mp hc).2
  have hCCompat : ∀ q, mixedAnswerCompatible
      (symbolQueryTarget (Vfull.query () R q)) (c q) := by
    intro q
    exact hc'.1.1 q
  have hacc := hc'.1
  change
    (∀ q, mixedAnswerCompatible (symbolQueryTarget (Vfull.query () R q)) (c q)) ∧
      Vfull.acceptLocal () R (fun q => mixedSymbolAnswer hbits (c q)) at hacc
  rcases hacc.2 with ⟨view, hview, hread⟩
  let cLocal : Fin N → Fin (2 ^ bundleBits) :=
    PCP.RobustLTC.MProduct.reindexWord e view
  have hUDecode : ∀ q, mixedSymbolAnswer hbits
      (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R q) =
        uLocal (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
    intro q
    let qLocal : S := e.symm (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
    have hreadU := congrFun (symbolQueryLift_localView_eq Vfull hbits ()
      (binaryExtractInput z) (binaryDecodedProofNearest z) R) q
    have hq : Vfull.query () R q =
        bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes inputPoint R
          qLocal := by
      rfl
    calc
      mixedSymbolAnswer hbits
          (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R q) =
          Vfull.localView () ambient R q := hreadU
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
          bundledPhysicalGeneralFullRepeatedViewTiled w hRepeat
            view q := hread q
      _ = cLocal (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
        simp [cLocal, PCP.RobustLTC.MProduct.reindexWord,
          bundledPhysicalGeneralFullRepeatedViewTiled, e]
  have hPcard : 0 < (Finset.univ.filter P).card := by
    let s : S := Sum.inl (Sum.inl 0)
    have hs : localProofTag s := by simp [s, localProofTag]
    have hPes : P (e s) := by
      change localProofTag (e.symm (e s))
      rw [e.symm_apply_apply]
      exact hs
    apply Finset.card_pos.mpr
    exact ⟨e s, by simpa [P] using hPes⟩
  let weighted := weightedProofRelativeDistance (inputRepeat := inputRepeat)
    (proofRepeat := proofRepeat) Vsym () R
    (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R) c
  have hWeighted : weighted =
      ((Finset.univ.filter (fun i => P i ∧ uLocal i ≠ cLocal i)).card : ℝ) /
        (Finset.univ.filter P).card := by
    dsimp [weighted]
    exact weightedProofRelativeDistance_eq_local_repeated
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (V := Vsym) (x := ()) (R := R) (P := P)
      (T := fun q => symbolQueryTarget (Vfull.query () R q))
      hRepeat' hV hP ht hProof hbits
      (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R) c
      uLocal cLocal hUCompat hCCompat hUDecode hCDecode hPcard
  let physWord : bundledPhysicalGeneralQuerySlot F h → Fin (2 ^ bundleBits) :=
    fun q => uLocal (e (Sum.inl q))
  let candidatePhysWord : bundledPhysicalGeneralQuerySlot F h → Fin (2 ^ bundleBits) :=
    fun q => cLocal (e (Sum.inl q))
  have hcphys : candidatePhysWord ∈
      bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
        constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1 := by
    have hviewPhys := hview.1
    change bundledPhysicalGeneralBinaryAccepts pivot shiftHeight assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1
        candidatePhysWord
    simpa [candidatePhysWord, cLocal, PCP.RobustLTC.MProduct.reindexWord, e] using hviewPhys
  have hbinaryLe : distanceToCode
      (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
        constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1) physWord ≤
      relativeDistance physWord candidatePhysWord :=
    distanceToCode_le hcphys
  have hPphysical : ∀ q : bundledPhysicalGeneralQuerySlot F h, P (e (Sum.inl q)) := by
    intro q
    simp [P, localProofTag]
  have htagCard : (Finset.univ.filter P).card =
      Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F := by
    exact localProofTag_reindexed_card e
  have hmis :
      ((Finset.univ : Finset (bundledPhysicalGeneralQuerySlot F h)).filter
        (fun q => uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card ≤
        (Finset.univ.filter (fun i : Fin N => P i ∧ uLocal i ≠ cLocal i)).card := by
    let eA : bundledPhysicalGeneralQuerySlot F h ↪ Fin N :=
      ⟨fun q => e (Sum.inl q), by
        intro q₁ q₂ hq
        apply Sum.inl_injective
        exact e.injective hq⟩
    have hsub :
        ((Finset.univ : Finset (bundledPhysicalGeneralQuerySlot F h)).filter
          (fun q => uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).map eA ⊆
          (Finset.univ : Finset (Fin N)).filter
            (fun i => P i ∧ uLocal i ≠ cLocal i) := by
      intro i hi
      rcases Finset.mem_map.mp hi with ⟨q, hq, rfl⟩
      have hq' : uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)) := by
        simpa using (Finset.mem_filter.mp hq).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hPphysical q, hq'⟩
    simpa [eA] using Finset.card_le_card hsub
  have hApos : (0 : ℝ) < Fintype.card (bundledPhysicalGeneralQuerySlot F h) := by
    exact_mod_cast (Fintype.card_pos :
      0 < Fintype.card (bundledPhysicalGeneralQuerySlot F h))
  have htagPos : (0 : ℝ) < (Finset.univ.filter P).card := by
    exact_mod_cast hPcard
  have hcardMismatch :
      (((Finset.univ : Finset (bundledPhysicalGeneralQuerySlot F h)).filter
        (fun q => uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin N => P i ∧ uLocal i ≠ cLocal i)).card : ℝ) := by
    exact_mod_cast hmis
  have hsource : physWord = fun q =>
      ambient (Fin.natAdd K
        (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q)) := by
    funext q
    simp [physWord, uLocal, baseView, PCP.RobustLTC.MProduct.reindexWord, e,
      bundledPhysicalGeneralFullQueryPositionTiled]
  have hphysical : physicalMass ≤
      ((Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F : ℕ) : ℝ) *
        weighted := by
    calc
      physicalMass ≤
          (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
            distanceToCode
              (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
                constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
              physWord := by
        rw [hsource]
        simpa [ambient] using hphysicalMass
      _ ≤ (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
          relativeDistance physWord candidatePhysWord :=
        mul_le_mul_of_nonneg_left hbinaryLe (by positivity)
      _ = (((Finset.univ : Finset (bundledPhysicalGeneralQuerySlot F h)).filter
          (fun q => uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card : ℝ) := by
        simp only [relativeDistance, hammingDistance, physWord, candidatePhysWord]
        field_simp [ne_of_gt hApos]
      _ ≤ ((Finset.univ.filter (fun i : Fin N =>
          P i ∧ uLocal i ≠ cLocal i)).card : ℝ) := hcardMismatch
      _ = ((Finset.univ.filter (fun i : Fin N =>
          P i ∧ uLocal i ≠ cLocal i)).card : ℝ) /
          (Finset.univ.filter P).card * ((Finset.univ.filter P).card : ℝ) := by
        field_simp [ne_of_gt htagPos]
      _ = weighted * ((Finset.univ.filter P).card : ℝ) := by
        rw [← hWeighted]
      _ = ((Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F : ℕ) : ℝ) *
          weighted := by
        rw [htagCard]
        ring
  simpa [weighted, Vsym, Vfull, bundledPhysicalGeneralSymbolQueryVerifierTiled] using hphysical

set_option maxHeartbeats 30000000 in
/-- If `physicalMass` is at most `|proof slots|` times the expected distance of the proof part of
the local view from the accepting code, then the expected binary distance to acceptance of the
§8.3 weighted mix of the tiled verifier is at least
`spielmanRobustFactor bundleBits · (proofRepeat / M / (inputRepeat + proofRepeat)) · physicalMass`,
with `M = bundledPhysicalGeneralFullQueryCountTiled w F h`. The proof part receives exactly its
share `proofRepeat / (inputRepeat + proofRepeat)` of the weighting. -/
theorem bundledPhysicalGeneral_outerWeighted_binaryLocalDistance_avg_ge_of_physicalMassTiled (w : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound
      inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (hA : 0 < bundleBits)
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F (n + 1))) → Fin 2)
    (physicalMass : ℝ)
    (hphysicalMass : physicalMass ≤
      (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
        Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
          distanceToCode
            (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
            (fun q =>
              (Fin.append
                (fun i => boolSymbol hbits (binaryExtractInput z i))
                (fun i => Fin.ofBits (binaryDecodedProofNearest z i)))
              (Fin.natAdd K
                (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q))))) :
    spielmanRobustFactor bundleBits *
        ((proofRepeat : ℝ) / (bundledPhysicalGeneralFullQueryCountTiled w F h : ℝ) /
          (inputRepeat + proofRepeat : ℝ)) * physicalMass ≤
      Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
        binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier
            (bundledPhysicalGeneralSymbolQueryVerifierTiled w
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight
              nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
              constraint)
            hK (by
              rw [bundledProofLength_eq]
              positivity)
            hInput hProof)
          hA () z R) := by
  classical
  let Vfull := bundledPhysicalGeneralFullQueryVerifierTiled w
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let Vsym := symbolQueryLift Vfull hbits
  let M := bundledPhysicalGeneralFullQueryCountTiled w F h
  let proofCard :=
    Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F
  let proofDecoded : Fin (K + bundledProofLength F (n + 1)) → Fin (2 ^ bundleBits) :=
    Fin.append
      (fun i => boolSymbol hbits (binaryExtractInput z i))
      (fun i => Fin.ofBits (binaryDecodedProofNearest z i))
  let branchMass : GeneralTestRandom F Y l n h pivot → ℝ := fun R =>
    (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
      distanceToCode
        (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
        (fun q => proofDecoded (Fin.natAdd K
          (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q)))
  have hQ : 0 < factorialQueryCount M := Nat.factorial_pos _
  have hProofLen : 0 < bundledProofLength F (n + 1) := by
    rw [bundledProofLength_eq]
    positivity
  have hsum : 0 < inputRepeat + proofRepeat := by omega
  have hsumReal : (0 : ℝ) < inputRepeat + proofRepeat := by
    exact_mod_cast hsum
  have hMposNat : 0 < M := by
    dsimp [M, bundledPhysicalGeneralFullQueryCountTiled]
    have hbase := bundledPhysicalGeneralQueryCount_pos F h
    omega
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hMposNat
  have hproofCard : (0 : ℝ) < proofCard := by
    dsimp [proofCard]
    positivity
  have hbranchNonneg (R : GeneralTestRandom F Y l n h pivot) : 0 ≤ branchMass R := by
    dsimp [branchMass]
    exact mul_nonneg (by positivity) (distanceToCode_nonneg _ _)
  have hC : ∀ R, (exactWeightedAcceptingBaseCandidates Vsym () R).Nonempty := by
    intro R
    rcases bundledPhysicalGeneralSymbolAcceptingCodeTiled_nonempty
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) w basis hh4 hl hK inputPoint hcard hbits shiftHeight
      nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint R
      with ⟨c, hacc, hcompat⟩
    refine ⟨c, ?_⟩
    simp only [exactWeightedAcceptingBaseCandidates, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨hacc, hcompat⟩
  have hP : ∀ R, 0 < (weightedProofCarrier
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) Vsym () R).card := by
    intro R
    let S := bundledPhysicalGeneralFullQuerySlotTiled w F h
    let N := Nat.card S
    let t := factorialQueryRepeat M N
    have hRepeat := bundledPhysicalGeneralFullQuerySlotTiled_repeat_spec w F h
    have hRepeat' : N * t = factorialQueryCount M := hRepeat
    have hprod : 0 < N * t := by
      rw [hRepeat']
      exact hQ
    have ht : 0 < t := Nat.pos_of_mul_pos_left hprod
    have hcards := bundledPhysicalGeneral_weightedCarrier_cardsTiled w
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint R
    have hcardEq : (weightedProofCarrier
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) Vsym () R).card =
        proofRepeat * t * proofCard := by
      simpa [Vsym, Vfull, M, N, S, t, proofCard,
        bundledPhysicalGeneralSymbolQueryVerifierTiled] using hcards.1
    rw [hcardEq]
    exact Nat.mul_pos (Nat.mul_pos hProof ht) (by positivity)
  have hrho : ∀ R c, c ∈ exactWeightedAcceptingBaseCandidates Vsym () R →
      branchMass R / (proofCard : ℝ) ≤
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) Vsym () R
          (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R) c := by
    intro R c hc
    have hfixed := bundledPhysicalGeneral_weightedProofRelativeDistance_ge_of_physicalDistanceTiled
      w (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits hProof shiftHeight
      nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
      z c R (by simpa [Vsym, Vfull, bundledPhysicalGeneralSymbolQueryVerifierTiled] using hc)
      (branchMass R) (by
        dsimp [branchMass, proofDecoded]
        exact le_rfl)
    have hfixed' : branchMass R ≤ (proofCard : ℝ) *
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) Vsym () R
          (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R) c := by
      simpa [proofCard, Vsym, Vfull, bundledPhysicalGeneralSymbolQueryVerifierTiled] using hfixed
    apply (div_le_iff₀ hproofCard).2
    simpa only [mul_comm] using hfixed'
  have htransport :=
    exactWeightedBinaryLocalDistToAccept_avg_ge_of_weightedProofRelativeDistance
      Vsym hQ hK hProofLen hInput hProof hA () (fun _ => z)
      (fun R => branchMass R / (proofCard : ℝ)) hC hP hrho
  have hcoef (R : GeneralTestRandom F Y l n h pivot) :
      (proofRepeat : ℝ) / (M : ℝ) / (inputRepeat + proofRepeat : ℝ) ≤
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          Vsym () R).card : ℝ) /
          (weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat : ℝ) *
          (1 / (proofCard : ℝ)) := by
    let S := bundledPhysicalGeneralFullQuerySlotTiled w F h
    let N := Nat.card S
    let t := factorialQueryRepeat M N
    have hRepeat := bundledPhysicalGeneralFullQuerySlotTiled_repeat_spec w F h
    have hRepeat' : N * t = factorialQueryCount M := hRepeat
    have hprod : 0 < N * t := by
      rw [hRepeat']
      exact hQ
    have hNpos : 0 < N := Nat.pos_of_mul_pos_right hprod
    have ht : 0 < t := Nat.pos_of_mul_pos_left hprod
    have hNbound : N ≤ M := le_of_eq (bundledPhysicalGeneralFullQuerySlotTiled_card w F h)
    have hNReal : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hNboundReal : (N : ℝ) ≤ M := by exact_mod_cast hNbound
    have hrepeatReal : (N : ℝ) * (t : ℝ) = factorialQueryCount M := by
      exact_mod_cast hRepeat'
    have hcards := bundledPhysicalGeneral_weightedCarrier_cardsTiled w
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint R
    have hcardEq : (weightedProofCarrier
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) Vsym () R).card =
        proofRepeat * t * proofCard := by
      simpa [Vsym, Vfull, M, N, S, t, proofCard,
        bundledPhysicalGeneralSymbolQueryVerifierTiled] using hcards.1
    have heq :
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          Vsym () R).card : ℝ) /
            (weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat : ℝ) *
            (1 / (proofCard : ℝ)) =
          (proofRepeat : ℝ) / (N : ℝ) / (inputRepeat + proofRepeat : ℝ) := by
      rw [hcardEq]
      dsimp [weightedQueryCount]
      norm_num [Nat.cast_mul, Nat.cast_add]
      rw [← hrepeatReal]
      field_simp [ne_of_gt hNReal, ne_of_gt hsumReal, ne_of_gt ht, ne_of_gt hproofCard]
    calc
      (proofRepeat : ℝ) / (M : ℝ) / (inputRepeat + proofRepeat : ℝ) ≤
          (proofRepeat : ℝ) / (N : ℝ) / (inputRepeat + proofRepeat : ℝ) := by
        apply div_le_div_of_nonneg_right
        · apply div_le_div_of_nonneg_left
          · positivity
          · exact hNReal
          · exact hNboundReal
        · exact hsumReal.le
      _ = _ := heq.symm
  have hpoint (R : GeneralTestRandom F Y l n h pivot) :
      ((proofRepeat : ℝ) / (M : ℝ) / (inputRepeat + proofRepeat : ℝ)) *
          branchMass R ≤
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          Vsym () R).card : ℝ) /
          (weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat : ℝ) *
          (branchMass R / (proofCard : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right (hcoef R) (hbranchNonneg R)
    calc
      ((proofRepeat : ℝ) / (M : ℝ) / (inputRepeat + proofRepeat : ℝ)) *
          branchMass R ≤
        (((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          Vsym () R).card : ℝ) /
          (weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat : ℝ) *
          (1 / (proofCard : ℝ))) * branchMass R := hmul
      _ = ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          Vsym () R).card : ℝ) /
          (weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat : ℝ) *
          (branchMass R / (proofCard : ℝ)) := by ring
  have havgPoint := Probability.avg_le_avg hpoint
  have hmassAvg : physicalMass ≤ Probability.avg branchMass := by
    calc
      physicalMass ≤
          (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
            Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
              distanceToCode
                (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
                  constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
                (fun q => proofDecoded (Fin.natAdd K
                  (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q)))) := by
        simpa [proofDecoded] using hphysicalMass
      _ = Probability.avg branchMass := by
        rw [Probability.avg_mul_left]
  have hcoefNonneg : 0 ≤
      (proofRepeat : ℝ) / (M : ℝ) / (inputRepeat + proofRepeat : ℝ) := by
    positivity
  have hAvgCoef :
      Probability.avg (fun R =>
          ((proofRepeat : ℝ) / (M : ℝ) / (inputRepeat + proofRepeat : ℝ)) *
            branchMass R) =
        ((proofRepeat : ℝ) / (M : ℝ) / (inputRepeat + proofRepeat : ℝ)) *
          Probability.avg branchMass :=
    Probability.avg_mul_left _ _
  calc
    spielmanRobustFactor bundleBits *
        ((proofRepeat : ℝ) / (M : ℝ) / (inputRepeat + proofRepeat : ℝ)) * physicalMass ≤
      spielmanRobustFactor bundleBits *
        ((proofRepeat : ℝ) / (M : ℝ) / (inputRepeat + proofRepeat : ℝ)) *
          Probability.avg branchMass :=
      mul_le_mul_of_nonneg_left hmassAvg
        (mul_nonneg spielmanRobustFactor_nonneg hcoefNonneg)
    _ = spielmanRobustFactor bundleBits * Probability.avg (fun R =>
        ((proofRepeat : ℝ) / (M : ℝ) / (inputRepeat + proofRepeat : ℝ)) *
          branchMass R) := by
      rw [hAvgCoef]
      ring
    _ ≤ spielmanRobustFactor bundleBits * Probability.avg (fun R =>
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          Vsym () R).card : ℝ) /
          (weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat : ℝ) *
          (branchMass R / (proofCard : ℝ))) :=
      mul_le_mul_of_nonneg_left havgPoint spielmanRobustFactor_nonneg
    _ ≤ Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier Vsym hK hProofLen hInput hProof)
          hA () z R) := htransport
    _ = _ := by
      rfl


end

end
end PCP.BGHSV04
