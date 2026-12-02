import PCP.BGHSV04.Bundle.Paper.PaddedVerifier
import PCP.BGHSV04.Binary.ExactWeightedQuery
import PCP.BGHSV04.Binary.SymbolLift

/-!
# Fixed-width exact-weighted bundled verifier

This file composes the fixed-width bundled query verifier
`commonTwoIndexPaperBundledPaddedQueryVerifier` with the exact input/proof weighting
`exactWeightedMixedQueryVerifier` and proves completeness of the result. It also shows that
restricting proof answers to the circuit's own layer count (`paperBundleActiveMixedAnswer`) maps
accepted base candidates of the padded verifier to accepted base candidates of the circuit-specific
verifier without increasing the weighted proof distance; soundness itself (Lemma 8.11 of the
paper) is not proved here.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-- The restriction of a mixed-alphabet answer from the `L`-layer to the `l`-layer bundle alphabet:
input bits are unchanged, and a proof symbol is replaced by its `paperBundleActiveSymbol`. -/
def paperBundleActiveMixedAnswer
    {F : Type*} [Fintype F] [Inhabited F]
    {l L answerBits : ℕ}
    (hslot : l ≤ L)
    (hactive : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits) :
    MixedQueryAnswer answerBits → MixedQueryAnswer answerBits
  | Sum.inl b => Sum.inl b
  | Sum.inr bits =>
      Sum.inr (symbolBits (paperBundleActiveSymbol hslot hactive (Fin.ofBits bits)))

theorem paperBundleActiveMixedAnswer_symbol_eq
    {K proofLen answerBits : ℕ}
    {F : Type*} [Fintype F] [Inhabited F]
    {l L : ℕ}
    (hslot : l ≤ L)
    (hactive : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (hbits : 2 ≤ 2 ^ answerBits)
    (target : MixedQueryTarget K proofLen)
    (answer : MixedQueryAnswer answerBits)
    (hanswer : mixedAnswerCompatible target answer) :
    mixedSymbolAnswer hbits (paperBundleActiveMixedAnswer hslot hactive answer) =
      match target with
      | Sum.inl _ => mixedSymbolAnswer hbits answer
      | Sum.inr _ => paperBundleActiveSymbol hslot hactive (mixedSymbolAnswer hbits answer) := by
  cases target with
  | inl k =>
      cases answer with
      | inl b => simp [paperBundleActiveMixedAnswer, mixedSymbolAnswer]
      | inr bits => simp [mixedAnswerCompatible] at hanswer
  | inr p =>
      cases answer with
      | inl b => simp [mixedAnswerCompatible] at hanswer
      | inr bits =>
          simp [paperBundleActiveMixedAnswer, mixedSymbolAnswer, ofBits_symbolBits]

/-- For two verifiers with the same queries, restricting the answers of `source` and `candidate`
with `paperBundleActiveMixedAnswer` does not increase their weighted proof distance. -/
theorem paperBundleActiveWeightedProofRelativeDistance_le
    {X Rand : Type*} {K proofLen answerBits queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    {F : Type*} [Fintype F] [Inhabited F]
    {l L : ℕ}
    (hslot : l ≤ L)
    (hactive : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    {Vactive Vpadded : MixedQueryPCPVerifier X K proofLen answerBits queryCount Rand}
    (hquery : ∀ (x : X) (R : Rand) (j : Fin queryCount),
      Vactive.query x R j = Vpadded.query x R j)
    (x : X) (R : Rand)
    (source candidate : Fin queryCount → MixedQueryAnswer answerBits) :
    weightedProofRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        Vactive x R
        (fun j => paperBundleActiveMixedAnswer hslot hactive (source j))
        (fun j => paperBundleActiveMixedAnswer hslot hactive (candidate j)) ≤
      weightedProofRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        Vpadded x R source candidate := by
  classical
  have hcarrier :
      weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          Vactive x R =
        weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          Vpadded x R := by
    ext js
    simp [weightedProofCarrier, hquery]
  have hsub :
      (weightedProofMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        Vactive x R
        (fun j => paperBundleActiveMixedAnswer hslot hactive (source j))
        (fun j => paperBundleActiveMixedAnswer hslot hactive (candidate j))).card ≤
        (weightedProofMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          Vpadded x R source candidate).card := by
    rw [weightedProofMismatchSet_eq_carrier_filter Vactive x R
      (fun j => paperBundleActiveMixedAnswer hslot hactive (source j))
      (fun j => paperBundleActiveMixedAnswer hslot hactive (candidate j)),
      weightedProofMismatchSet_eq_carrier_filter Vpadded x R source candidate,
      hcarrier]
    apply Finset.card_le_card
    intro js hjs
    have hjs' := Finset.mem_filter.mp hjs
    refine Finset.mem_filter.mpr ⟨hjs'.1, ?_⟩
    intro heq
    apply hjs'.2
    exact congrArg (fun w => paperBundleActiveMixedAnswer hslot hactive w) heq
  unfold weightedProofRelativeDistance
  rw [hcarrier]
  apply div_le_div_of_nonneg_right
  · exact_mod_cast hsub
  · positivity

/-- The fixed-width bundled two-index Circuit Value verifier with exact input/proof weighting: the
mixed-alphabet lift of `commonTwoIndexPaperBundledPaddedQueryVerifier`, passed through
`exactWeightedMixedQueryVerifier`. -/
noncomputable def commonTwoIndexPaperBundledPaddedExactWeightedMixedQueryVerifier
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hn : 0 < n)
    (hProofLen : 0 < paperBundledProofLength F 1)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat) :
    MixedQueryPCPVerifier (CircuitValueInput n) n (paperBundledProofLength F 1) answerBits
      (weightedQueryCount (factorialQueryCount (2 * Fintype.card F)) inputRepeat proofRepeat)
      (AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :=
  exactWeightedMixedQueryVerifier
    (symbolQueryLift
      (commonTwoIndexPaperBundledPaddedQueryVerifier
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot)
      hbits)
    hn hProofLen hInput hProof

/-- Restricting the proof answers of an accepted, compatible base candidate of the fixed-width
verifier to the circuit's own layer count gives an accepted, compatible base candidate of the
circuit-specific verifier `commonTwoIndexPaperBundledQueryVerifier`. -/
theorem commonTwoIndexPaperBundledPaddedAcceptingBaseCandidate_to_active
    {n B f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Inhabited F]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (hactive : Fintype.card (paperBundleAlphabet F
        (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) ≤
      2 ^ answerBits)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (c : Fin (factorialQueryCount (2 * Fintype.card F)) → MixedQueryAnswer answerBits)
    (hc : c ∈ exactWeightedAcceptingBaseCandidates
      (symbolQueryLift
        (commonTwoIndexPaperBundledPaddedQueryVerifier
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot)
        hbits) X R) :
    (fun j => paperBundleActiveMixedAnswer
      (Nat.mul_le_mul_left 5 (commonTwoIndexRouteDimension_le X hB)) hactive (c j)) ∈
      exactWeightedAcceptingBaseCandidates
        (symbolQueryLift
          (commonTwoIndexPaperBundledQueryVerifier
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot)
          hbits) X R := by
  classical
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hslot : 5 * hX ≤ 5 * B := Nat.mul_le_mul_left 5 hXle
  let hactive' : Fintype.card (paperBundleAlphabet F (5 * hX) 1) ≤ 2 ^ answerBits := by
    simpa [D, hX] using hactive
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let inputPoint : Fin n → (Fin 1 → F) := commonTwoIndexInputPoint basis hBf hB X
  have hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let N := Fintype.card
    (paperBundledOneDimensionalLocalSlot direction pivot rX.lowLine inputPoint)
  have hRepeat : N * factorialQueryRepeat (2 * Fintype.card F) N =
      factorialQueryCount (2 * Fintype.card F) := by
    dsimp [N]
    exact paperBundledOneDimensionalLocalSlot_repeat_spec direction pivot rX.lowLine
      inputPoint hinj
  let QVa := commonTwoIndexPaperBundledQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let QVp := commonTwoIndexPaperBundledPaddedQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let MVa := symbolQueryLift QVa hbits
  let MVp := symbolQueryLift QVp hbits
  let map := fun answer : MixedQueryAnswer answerBits =>
    paperBundleActiveMixedAnswer hslot hactive' answer
  have hc' : MVp.acceptLocal X R c ∧ MVp.queryCompatible X R c := by
    simpa [exactWeightedAcceptingBaseCandidates, MVp] using hc
  have hCaccept := hc'.1
  change
      (∀ q, mixedAnswerCompatible (symbolQueryTarget (QVp.query X R q)) (c q)) ∧
        QVp.acceptLocal X R (fun q => mixedSymbolAnswer hbits (c q)) at hCaccept
  have hCcompat := hCaccept.1
  have hCraw := hCaccept.2
  have hcompatActive : ∀ q,
      mixedAnswerCompatible (symbolQueryTarget (QVa.query X R q)) (map (c q)) := by
    intro q
    have hquery : QVa.query X R q = QVp.query X R q := by
      rfl
    rw [hquery]
    cases hq : symbolQueryTarget (QVp.query X R q) with
    | inl k =>
        cases hcq : c q with
        | inl b =>
            simp [map, paperBundleActiveMixedAnswer, mixedAnswerCompatible]
        | inr bits =>
            have hcompat := hCcompat q
            rw [hq, hcq] at hcompat
            simp [mixedAnswerCompatible] at hcompat
    | inr p =>
        cases hcq : c q with
        | inl b =>
            have hcompat := hCcompat q
            rw [hq, hcq] at hcompat
            simp [mixedAnswerCompatible] at hcompat
        | inr bits =>
            simp [map, paperBundleActiveMixedAnswer, mixedAnswerCompatible]
  have hXpos : 0 < hX := by
    exact inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2
  change paperBundledOneDimensionalPaddedRepeatedAccepts hslot basis hh4 inputPoint hbits
      assignmentDegree constraintDegree degreeBound (structuredHNodes basis hXf)
      direction pivot (wrappedDeBruijnLayerSuccessor hlX) (fun _ x => x)
      (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) hXpos j.1 x)
      (structuredEdgeRule₀ basis hh4) (commonTwoIndexEdgeRule₁ basis hh4 X hXf
        hGateCardCommon) rX hlX hRepeat (fun q => mixedSymbolAnswer hbits (c q)) at hCraw
  have hrawEq :
      (fun q => mixedSymbolAnswer hbits (map (c q))) =
        paperBundledPaddedToActiveRepeatedView hslot hactive' direction rX.lowLine
          inputPoint hRepeat (fun q => mixedSymbolAnswer hbits (c q)) := by
    funext q
    have hcompat := hCcompat q
    have hqslot : QVp.query X R q =
        paperBundledOneDimensionalLocalSlotPosition direction rX.lowLine inputPoint
          ((paperBundledOneDimensionalLocalSlot_equivFin direction pivot rX.lowLine inputPoint).symm
            ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1)) := by
      rfl
    unfold paperBundledPaddedToActiveRepeatedView
    cases hs : (paperBundledOneDimensionalLocalSlot_equivFin direction pivot rX.lowLine
        inputPoint).symm ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1) with
    | inl p =>
        have hcompat' := hcompat
        rw [hqslot, hs] at hcompat'
        cases hcq : c q with
        | inl b =>
            simp [hcq, symbolQueryTarget,
              paperBundledOneDimensionalLocalSlotPosition, mixedAnswerCompatible] at hcompat'
        | inr bits =>
            have hcompat'' : mixedAnswerCompatible
                (K := n) (proofLen := paperBundledProofLength F 1)
                (Sum.inr (p.1 : Fin (paperBundledProofLength F 1))) (Sum.inr bits) := by
              simp [mixedAnswerCompatible]
            have hsymbol := paperBundleActiveMixedAnswer_symbol_eq hslot hactive' hbits
              (Sum.inr (p.1 : Fin (paperBundledProofLength F 1))) (Sum.inr bits) hcompat''
            simpa [map, hcq, mixedSymbolAnswer, ofBits_symbolBits] using hsymbol
    | inr i =>
        have hcompat' := hcompat
        rw [hqslot, hs] at hcompat'
        cases hcq : c q with
        | inl b =>
            simp [hcq, symbolQueryTarget,
              paperBundledOneDimensionalLocalSlotPosition, mixedAnswerCompatible] at hcompat'
            simp [map, hcq, paperBundleActiveMixedAnswer, mixedSymbolAnswer]
        | inr bits =>
            simp [hcq, symbolQueryTarget,
              paperBundledOneDimensionalLocalSlotPosition, mixedAnswerCompatible] at hcompat'
  have hCrawActive : QVa.acceptLocal X R (fun q => mixedSymbolAnswer hbits (map (c q))) := by
    change paperBundledOneDimensionalRepeatedAccepts basis hh4 inputPoint hbits
      assignmentDegree constraintDegree degreeBound (structuredHNodes basis hXf)
      direction pivot (wrappedDeBruijnLayerSuccessor hlX) (fun _ x => x)
      (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) hXpos j.1 x)
      (structuredEdgeRule₀ basis hh4) (commonTwoIndexEdgeRule₁ basis hh4 X hXf
        hGateCardCommon) rX hlX hRepeat (fun q => mixedSymbolAnswer hbits (map (c q)))
    rw [hrawEq]
    exact paperBundledOneDimensionalPaddedRepeatedAccepts_to_active hslot basis hh4 inputPoint
      hbits hactive' assignmentDegree constraintDegree degreeBound (structuredHNodes basis hXf)
      direction pivot (wrappedDeBruijnLayerSuccessor hlX) (fun _ x => x)
      (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) hXpos j.1 x)
      (structuredEdgeRule₀ basis hh4) (commonTwoIndexEdgeRule₁ basis hh4 X hXf
        hGateCardCommon) rX hlX hRepeat (fun q => mixedSymbolAnswer hbits (c q)) hCraw
  have hlocalActive : MVa.acceptLocal X R (fun q => map (c q)) := by
    change
      (∀ q, mixedAnswerCompatible (symbolQueryTarget (QVa.query X R q)) (map (c q))) ∧
        QVa.acceptLocal X R (fun q => mixedSymbolAnswer hbits (map (c q)))
    exact ⟨hcompatActive, hCrawActive⟩
  have hqueryCompatActive : MVa.queryCompatible X R (fun q => map (c q)) := by
    intro q
    dsimp [MVa, MixedQueryPCPVerifier.queryCompatible, symbolQueryLift]
    have h := hcompatActive q
    generalize htarget : symbolQueryTarget (QVa.query X R q) = target at h ⊢
    cases target with
    | inl k =>
        cases hcq : c q with
        | inl b =>
            simp [map, paperBundleActiveMixedAnswer]
        | inr bits =>
            rw [hcq] at h
            simp [map, paperBundleActiveMixedAnswer, mixedAnswerCompatible] at h
    | inr p =>
        cases hcq : c q with
        | inl b =>
            rw [hcq] at h
            simp [map, paperBundleActiveMixedAnswer, mixedAnswerCompatible] at h
        | inr bits =>
            simp [map, paperBundleActiveMixedAnswer]
  have hresult : (fun q => map (c q)) ∈
      exactWeightedAcceptingBaseCandidates MVa X R := by
    simpa [exactWeightedAcceptingBaseCandidates] using ⟨hlocalActive, hqueryCompatActive⟩
  simpa [MVa, QVa, map, hslot, hX, D] using hresult

/-- Completeness of the fixed-width exact-weighted bundled verifier: for every satisfying assignment
`y` of the circuit `X` there is a proof that is accepted on every random string. -/
theorem commonTwoIndexPaperBundledPaddedExactWeightedMixedQueryVerifier_completeness
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Inhabited F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hmax : Fintype.card (paperBundleAlphabet F (5 * B) 1) ≤ 2 ^ answerBits)
    (hassignment : ∀ X : CircuitValueInput n,
      1 * Fintype.card (Fin (RouteDimension
        (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤
        assignmentDegree)
    (hdegree : ∀ X : CircuitValueInput n,
      1 * Fintype.card (Fin (RouteDimension
        (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤
        degreeBound)
    (hconstraint : ∀ X : CircuitValueInput n,
      commonTwoIndexConstraintBound (constraintDegree := constraintDegree) X)
    (hn : 0 < n)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (hProofLen : 0 < paperBundledProofLength F 1)
    (X : CircuitValueInput n)
    (y : ImplicitInput n 1)
    (hy : circuitValueLanguage n X y) :
    ∃ π : Fin (paperBundledProofLength F 1) → Fin answerBits → Bool,
      ∀ R, (commonTwoIndexPaperBundledPaddedExactWeightedMixedQueryVerifier
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) (basis := basis) (hh4 := hh4) (hBf := hBf) (hB := hB)
        (hGateCardCommon := hGateCardCommon) (hbits := hbits) (direction := direction)
        (pivot := pivot)
        hn hProofLen hInput hProof).accepts X (fun i => eccFinTwoToBool (y i)) π R := by
  let input : Fin n → Fin (2 ^ answerBits) := fun i => Fin.castLE hbits (y i)
  have hinput : ∀ i, input i = Fin.castLE hbits (y i) := by
    intro i
    rfl
  have hinputBits :
      (fun i => boolSymbol hbits (eccFinTwoToBool (y i))) = input := by
    funext i
    have hi : (y i).val = 0 ∨ (y i).val = 1 := by omega
    rcases hi with hzero | hone
    · have hzero' : y i = 0 := Fin.ext hzero
      simp [hzero', boolSymbol, eccFinTwoToBool, input]
    · have hone' : y i = 1 := Fin.ext hone
      simp [hone', boolSymbol, eccFinTwoToBool, input]
  obtain ⟨proof, hproof⟩ := commonTwoIndexPaperBundledPaddedQueryVerifier_completeness
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    hcard hmax hassignment hdegree hconstraint X y hy input hinput
  let V := symbolQueryLift
    (commonTwoIndexPaperBundledPaddedQueryVerifier
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot)
    hbits
  refine ⟨fun i => symbolBits (proof i), ?_⟩
  intro R
  have hbase : V.accepts X (fun i => eccFinTwoToBool (y i))
      (fun i => symbolBits (proof i)) R := by
    rw [symbolQueryLift_accepts_iff]
    rw [hinputBits]
    simpa [V, input, combineProof, ofBits_symbolBits] using hproof R
  exact (exactWeightedMixedQueryVerifier_accepts_iff V hn hProofLen hInput hProof
    X (fun i => eccFinTwoToBool (y i)) (fun i => symbolBits (proof i)) R).2 hbase

/-- For a satisfiable input, every random string of the fixed-width bundled verifier has an
accepted, compatible base candidate (the local view of the honest proof). -/
theorem commonTwoIndexPaperBundledPaddedExactWeightedAcceptingBaseCandidates_nonempty
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Inhabited F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hmax : Fintype.card (paperBundleAlphabet F (5 * B) 1) ≤ 2 ^ answerBits)
    (hassignment : ∀ X : CircuitValueInput n,
      1 * Fintype.card (Fin (RouteDimension
        (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤
        assignmentDegree)
    (hdegree : ∀ X : CircuitValueInput n,
      1 * Fintype.card (Fin (RouteDimension
        (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤
        degreeBound)
    (hconstraint : ∀ X : CircuitValueInput n,
      commonTwoIndexConstraintBound (constraintDegree := constraintDegree) X)
    (hn : 0 < n)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (hProofLen : 0 < paperBundledProofLength F 1)
    (X : CircuitValueInput n)
    (y : ImplicitInput n 1)
    (hy : circuitValueLanguage n X y) :
    ∀ R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot,
      (exactWeightedAcceptingBaseCandidates
        (symbolQueryLift
          (commonTwoIndexPaperBundledPaddedQueryVerifier
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot)
          hbits)
        X R).Nonempty := by
  obtain ⟨π, hπ⟩ := commonTwoIndexPaperBundledPaddedExactWeightedMixedQueryVerifier_completeness
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    hcard hmax hassignment hdegree hconstraint hn hInput hProof hProofLen X y hy
  intro R
  let QV := commonTwoIndexPaperBundledPaddedQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let MV := symbolQueryLift QV hbits
  let c := MV.localView X (fun i => eccFinTwoToBool (y i)) π R
  have hbase : MV.accepts X (fun i => eccFinTwoToBool (y i)) π R := by
    apply (exactWeightedMixedQueryVerifier_accepts_iff MV hn hProofLen hInput hProof
      X (fun i => eccFinTwoToBool (y i)) π R).mp
    simpa [MV, QV, commonTwoIndexPaperBundledPaddedExactWeightedMixedQueryVerifier] using hπ R
  change MV.acceptLocal X R (MV.localView X (fun i => eccFinTwoToBool (y i)) π R) at hbase
  have hc : MV.acceptLocal X R c ∧ MV.queryCompatible X R c := by
    refine ⟨?_, ?_⟩
    · simpa [c] using hbase
    · simpa [c] using
        (MixedQueryPCPVerifier.localView_queryCompatible MV X
          (fun i => eccFinTwoToBool (y i)) π R)
  have hC : (exactWeightedAcceptingBaseCandidates MV X R).Nonempty := by
    refine ⟨c, ?_⟩
    simpa [exactWeightedAcceptingBaseCandidates] using hc
  simpa [MV, QV] using hC

end

end
end PCP.BGHSV04
