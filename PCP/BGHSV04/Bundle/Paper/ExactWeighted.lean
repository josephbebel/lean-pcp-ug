import PCP.BGHSV04.Bundle.Paper.WeightedAggregate

/-!
# Exact-weighted mixed verifier for the bundled two-index construction

This file composes the bundled two-index Circuit Value verifier
(`commonTwoIndexPaperBundledQueryVerifier`, lifted to the mixed alphabet by `symbolQueryLift`)
with the exact input/proof weighting `exactWeightedMixedQueryVerifier`, and proves completeness of
the result. It also shows that for a satisfiable input every random string has an accepted,
compatible base candidate, and that the one-dimensional bundled carrier has `|F|` positions.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-- The bundled two-index Circuit Value verifier with exact input/proof weighting: the
mixed-alphabet lift of `commonTwoIndexPaperBundledQueryVerifier`, passed through
`exactWeightedMixedQueryVerifier` with repetition parameters `inputRepeat` and `proofRepeat`. -/
noncomputable def commonTwoIndexPaperBundledExactWeightedMixedQueryVerifier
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
      (commonTwoIndexPaperBundledQueryVerifier
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot)
      hbits)
    hn hProofLen hInput hProof

/-- Completeness of the exact-weighted bundled verifier: for every satisfying assignment `y` of the
circuit `X` there is a proof that is accepted on every random string. -/
theorem commonTwoIndexPaperBundledExactWeightedMixedQueryVerifier_completeness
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
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hbundle : ∀ X : CircuitValueInput n,
      Fintype.card (paperBundleAlphabet F
        (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) ≤
        2 ^ answerBits)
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
      ∀ R, (commonTwoIndexPaperBundledExactWeightedMixedQueryVerifier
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
  obtain ⟨proof, hproof⟩ := commonTwoIndexPaperBundledQueryVerifier_completeness
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    hcard hbundle hassignment hdegree hconstraint X y hy input hinput
  let V := symbolQueryLift
    (commonTwoIndexPaperBundledQueryVerifier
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

/-- For a satisfiable input, every random string of the bundled verifier has an accepted, compatible
base candidate (the local view of the honest proof). -/
theorem commonTwoIndexPaperBundledExactWeightedAcceptingBaseCandidates_nonempty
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
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hbundle : ∀ X : CircuitValueInput n,
      Fintype.card (paperBundleAlphabet F
        (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) ≤
        2 ^ answerBits)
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
          (commonTwoIndexPaperBundledQueryVerifier
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot)
          hbits)
        X R).Nonempty := by
  obtain ⟨π, hπ⟩ := commonTwoIndexPaperBundledExactWeightedMixedQueryVerifier_completeness
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    hcard hbundle hassignment hdegree hconstraint hn hInput hProof hProofLen X y hy
  intro R
  let QV := commonTwoIndexPaperBundledQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let MV := symbolQueryLift QV hbits
  let c := MV.localView X (fun i => eccFinTwoToBool (y i)) π R
  have hbase : MV.accepts X (fun i => eccFinTwoToBool (y i)) π R := by
    apply (exactWeightedMixedQueryVerifier_accepts_iff MV hn hProofLen hInput hProof
      X (fun i => eccFinTwoToBool (y i)) π R).mp
    simpa [MV, QV, commonTwoIndexPaperBundledExactWeightedMixedQueryVerifier] using hπ R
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

/-- The one-dimensional bundled carrier has exactly `|F|` positions. -/
theorem paperBundledOneDimensionalSlot_fintype_card_eq
    {F : Type*} [Fintype F] :
    Fintype.card (paperBundledOneDimensionalSlot (F := F)) = Fintype.card F := by
  classical
  let g : F → Fin (Fintype.card (Fin 1 → F)) := fun t =>
    Fintype.equivFin (Fin 1 → F) (paperBundledOneDimensionalPoint t)
  have hg : Function.Injective g := by
    intro s t hst
    have hpoint : paperBundledOneDimensionalPoint s =
        paperBundledOneDimensionalPoint t :=
      (Fintype.equivFin (Fin 1 → F)).injective hst
    have hcoord := congrArg (fun x : Fin 1 → F => x 0) hpoint
    simpa [paperBundledOneDimensionalPoint] using hcoord
  let e : F ≃ Set.range g :=
    { toFun := fun t => ⟨g t, ⟨t, rfl⟩⟩
      invFun := fun z => Classical.choose z.2
      left_inv := by
        intro t
        apply hg
        exact Classical.choose_spec (show g t ∈ Set.range g from ⟨t, rfl⟩)
      right_inv := by
        intro z
        apply Subtype.ext
        exact Classical.choose_spec z.2 }
  calc
    Fintype.card (paperBundledOneDimensionalSlot (F := F)) =
        Nat.card (paperBundledOneDimensionalSlot (F := F)) :=
      (Nat.card_eq_fintype_card).symm
    _ = Nat.card (Set.range g) := by rfl
    _ = Nat.card F := (Nat.card_congr e).symm
    _ = Fintype.card F := Nat.card_eq_fintype_card

end

end
end PCP.BGHSV04
