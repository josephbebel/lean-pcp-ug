import PCP.BGHSV04.Bundle.Paper.ValidSymbolAggregate
import PCP.BGHSV04.Common.WeightedProjection

/-!
# Proof share of the weighted query carrier for the bundled verifier

The local carrier of the bundled verifier consists of the bundled proof positions on the sampled
line and the proximity-input slots. Its proof part has the cardinality of the field, while the
whole local carrier has at most twice that cardinality. This file transports these counts
through the repeated factorial query carrier used by the exact weighting, giving a lower bound
on the fraction of weighted queries that go to the proof.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-- For the binary lift of the bundled two-index verifier, the weighted proof carrier is at least
a `proofRepeat / 2 / (inputRepeat + proofRepeat)` fraction of the
`weightedQueryCount (factorialQueryCount (2 * |F|)) inputRepeat proofRepeat` weighted queries. -/
theorem commonTwoIndexPaperBundled_weightedProofCarrier_lower
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (X : CircuitValueInput n)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :
    let QV := commonTwoIndexPaperBundledQueryVerifier
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    let V := symbolQueryLift QV hbits
    let proofWeight : ℝ :=
      (proofRepeat : ℝ) / 2 / (inputRepeat + proofRepeat : ℝ)
    proofWeight ≤
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card : ℝ) /
        (weightedQueryCount (factorialQueryCount (2 * Fintype.card F)) inputRepeat proofRepeat : ℝ) := by
  classical
  let : Nonempty (paperBundledOneDimensionalSlot (F := F)) :=
    ⟨paperBundledOneDimensionalSlotOfParameter (0 : F)⟩
  dsimp
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let inputPoint : Fin n → (Fin 1 → F) := commonTwoIndexInputPoint basis hBf hB X
  have hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let N := Fintype.card
    (paperBundledOneDimensionalLocalSlot direction pivot rX.lowLine inputPoint)
  let e := paperBundledOneDimensionalLocalSlot_equivFin direction pivot rX.lowLine inputPoint
  let hRepeat : N * factorialQueryRepeat (2 * Fintype.card F) N =
      factorialQueryCount (2 * Fintype.card F) := by
    dsimp [N]
    exact paperBundledOneDimensionalLocalSlot_repeat_spec direction pivot rX.lowLine
      inputPoint hinj
  let QV := commonTwoIndexPaperBundledQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let V := symbolQueryLift QV hbits
  let embed : paperBundledOneDimensionalSlot (F := F) →
      paperBundledOneDimensionalLocalSlot direction pivot rX.lowLine inputPoint :=
    fun p => Sum.inl p
  let P : Fin N → Prop := fun i => ∃ p, e (embed p) = i
  let : DecidablePred P := fun i => Classical.propDecidable (P i)
  let idx : Fin (factorialQueryCount (2 * Fintype.card F)) → Fin N := fun q =>
    (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1
  have hslotQuery (q : Fin (factorialQueryCount (2 * Fintype.card F))) :
      QV.query X R q = paperBundledOneDimensionalLocalSlotPosition direction rX.lowLine
        inputPoint (e.symm (idx q)) := by
    rfl
  have hV : ∀ q, V.query X R q = symbolQueryTarget (QV.query X R q) := by
    intro q
    rfl
  have hP : ∀ q, mixedQueryTargetIsProof (symbolQueryTarget (QV.query X R q)) ↔
      P (idx q) := by
    intro q
    rw [hslotQuery q]
    cases hs : e.symm (idx q) with
    | inl p =>
        have hidx : e (embed p) = idx q := by
          simpa [embed] using (congrArg e hs).symm
        have hPidx : P (idx q) := ⟨p, hidx⟩
        simpa [P, paperBundledOneDimensionalLocalSlotPosition,
          symbolQueryTarget, mixedQueryTargetIsProof] using hPidx
    | inr i =>
        have hidx : idx q = e (Sum.inr i) := by
          simpa using congrArg e hs
        have hnot : ¬ P (idx q) := by
          rintro ⟨p, hp⟩
          have hsum : embed p = Sum.inr i := by
            apply e.injective
            exact hp.trans hidx
          dsimp [embed] at hsum
          cases hsum
        simpa [P, paperBundledOneDimensionalLocalSlotPosition,
          symbolQueryTarget, mixedQueryTargetIsProof] using hnot
  have hcarrier := weightedProofCarrier_eq_filter_of_queryTag
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V X R
    (P := fun q => P (idx q))
    (T := fun q => symbolQueryTarget (QV.query X R q)) hV hP
  have hqcard :
      (Finset.univ.filter (fun q : Fin (factorialQueryCount (2 * Fintype.card F)) =>
        P (idx q))).card =
        factorialQueryRepeat (2 * Fintype.card F) N * (Finset.univ.filter P).card := by
    simpa [idx] using (card_filter_cast_repeated hRepeat P)
  let esub : {i : Fin N // P i} ≃
      paperBundledOneDimensionalSlot (F := F) :=
    { toFun := fun i => Classical.choose i.2
      invFun := fun p => ⟨e (embed p), by exact ⟨p, rfl⟩⟩
      left_inv := by
        intro i
        apply Subtype.ext
        exact Classical.choose_spec i.2
      right_inv := by
        intro p
        apply Subtype.ext
        have hchoose := Classical.choose_spec
          (show P (e (embed p)) from ⟨p, rfl⟩)
        have hembed : embed (Classical.choose
            (show P (e (embed p)) from ⟨p, rfl⟩)) = embed p :=
          e.injective hchoose
        dsimp [embed] at hembed
        exact congrArg Subtype.val (Sum.inl.inj hembed) }
  have hPcard : (Finset.univ.filter P).card =
      Fintype.card (paperBundledOneDimensionalSlot (F := F)) := by
    calc
      (Finset.univ.filter P).card = Fintype.card {i : Fin N // P i} :=
        (Fintype.card_subtype P).symm
      _ = Fintype.card (paperBundledOneDimensionalSlot (F := F)) :=
        Fintype.card_congr esub
  have hcarrierCard :
      (weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card =
        proofRepeat * factorialQueryRepeat (2 * Fintype.card F) N *
          Fintype.card (paperBundledOneDimensionalSlot (F := F)) := by
    rw [hcarrier]
    rw [card_filter_proof_copies (P := fun q : Fin (factorialQueryCount
      (2 * Fintype.card F)) => P (idx q))]
    rw [hqcard, hPcard]
    simp [Nat.mul_assoc]
  have hQ : 0 < factorialQueryCount (2 * Fintype.card F) := by
    dsimp [factorialQueryCount]
    exact Nat.factorial_pos _
  have hprod : 0 < N * factorialQueryRepeat (2 * Fintype.card F) N := by
    rw [hRepeat]
    exact hQ
  have hrepeatPos : 0 < factorialQueryRepeat (2 * Fintype.card F) N :=
    Nat.pos_of_mul_pos_left hprod
  have hNpos : 0 < N := by
    dsimp [N]
    exact paperBundledOneDimensionalLocalSlot_fintype_card_pos direction pivot
      rX.lowLine inputPoint
  have hNbound : N ≤ 2 * Fintype.card F := by
    dsimp [N]
    exact paperBundledOneDimensionalLocalSlot_fintype_card_le direction pivot
      rX.lowLine inputPoint hinj
  have hcardBundle :
      Fintype.card (paperBundledOneDimensionalSlot (F := F)) = Fintype.card F :=
    paperBundledOneDimensionalSlot_fintype_card_eq
  have hNReal : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hsum : 0 < inputRepeat + proofRepeat := by omega
  have hsumReal : (0 : ℝ) < inputRepeat + proofRepeat := by exact_mod_cast hsum
  have hrepeatReal :
      (N : ℝ) * (factorialQueryRepeat (2 * Fintype.card F) N : ℝ) =
        factorialQueryCount (2 * Fintype.card F) := by
    exact_mod_cast hRepeat
  let total := weightedQueryCount (factorialQueryCount (2 * Fintype.card F))
    inputRepeat proofRepeat
  have htotal : (0 : ℝ) < total := by
    dsimp [total, weightedQueryCount]
    exact_mod_cast Nat.mul_pos hQ hsum
  have hratio :
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card : ℝ) / total =
        (proofRepeat : ℝ) / (N : ℝ) / (inputRepeat + proofRepeat : ℝ) *
          (Fintype.card (paperBundledOneDimensionalSlot (F := F)) : ℝ) := by
    rw [hcarrierCard]
    dsimp [total, weightedQueryCount]
    simp only [Nat.cast_mul, Nat.cast_add]
    rw [← hrepeatReal]
    field_simp [ne_of_gt hNReal, ne_of_gt hsumReal, ne_of_gt hrepeatPos]
  have hNboundReal : (N : ℝ) ≤ 2 * (Fintype.card F : ℝ) := by
    exact_mod_cast hNbound
  have hshare : (1 / 2 : ℝ) ≤
      (Fintype.card (paperBundledOneDimensionalSlot (F := F)) : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ hNReal]
    rw [hcardBundle]
    nlinarith
  let proofWeight : ℝ := (proofRepeat : ℝ) / 2 / (inputRepeat + proofRepeat : ℝ)
  have hresult : proofWeight ≤
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card : ℝ) / total := by
    have hleft : 0 ≤ (proofRepeat : ℝ) / (inputRepeat + proofRepeat : ℝ) := by
      positivity
    calc
      proofWeight = (proofRepeat : ℝ) / (inputRepeat + proofRepeat : ℝ) * (1 / 2) := by
        dsimp [proofWeight]
        ring
      _ ≤ (proofRepeat : ℝ) / (inputRepeat + proofRepeat : ℝ) *
          ((Fintype.card (paperBundledOneDimensionalSlot (F := F)) : ℝ) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hshare hleft
      _ = ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V X R).card : ℝ) / total := by
        rw [hratio]
        ring
  simpa only [proofWeight, total, V, QV, D, hX, hXle, hXf, rX] using hresult

end

end
end PCP.BGHSV04
