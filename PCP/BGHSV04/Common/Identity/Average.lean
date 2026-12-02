import PCP.BGHSV04.Common.CaseSplit
import PCP.BGHSV04.Common.Identity.BinaryTransfer
import PCP.BGHSV04.Common.RepeatedDistance
import PCP.BGHSV04.Common.Identity.TailTransport

/-!
# Averaged terminal alternative for the common two-index verifier

This file averages the terminal (identity-test) case of the §8.2 soundness argument of
Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan (*Robust PCPs of Proximity*) over the random line of
the common two-index verifier. In the terminal alternative, the expected identity-test distance of
the projected algebraic view is at least `(1 - 9ε) / (2 · 5h)`, where `5h` is the number of layers
(`commonTwoIndex_terminalAlternative_identityDistance_avg_lower`); combined with the transfer from
field symbols to binary symbols, the expected weighted distance of the explicit short-query
verifier satisfies `|F| (1 - 9ε) ≤ (|A| + 2|F|) · E[distance]`
(`commonTwoIndex_terminalAlternative_weightedDistance_lower`). The average over the projected
zero-layer coordinate is taken through the fibers of the projection, since that coordinate is not
uniformly distributed.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC
open PCP.MRLowDegree
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutPadding
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

set_option maxHeartbeats 12000000 in
/-- In the terminal alternative, with `constraintDegree / |F| ≤ ε`, the identity-test distance of
the projected algebraic test view, averaged over the random line `R`, is at least
`(1 - 9ε) / |Fin (5h) × Fin 2|`. -/
theorem commonTwoIndex_terminalAlternative_identityDistance_avg_lower
    {n B f constraintDegree : ℕ}
    {ε : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (assignment : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (P : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F)
    (hdegree : ∀ i j b, (P i j b).totalDegree ≤ constraintDegree)
    (hterminal : commonTwoIndexTerminalAlternative ε constraint P)
    (hroot : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hXf : hX ≤ f := hXle.trans hBf
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let rX : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot →
        AlgebraicTestRandom F Y (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2)) pivot := fun R =>
      projectAlgebraicTestRandom pivot hlX R
    let nodes : Fin (Fintype.card (Fin hX → ZMod 2)) → F :=
      structuredHNodes basis hXf
    let nextLayer : Fin (5 * hX) → Fin (5 * hX) :=
      fun j => wrappedDeBruijnLayerSuccessor hlX j
    let gamma₀ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
      fun _ x => x
    let gamma₁ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
      fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x
    let identityDistance :
        AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
      distanceToCode
        {view : identityQuerySlot F (5 * hX) → F | algebraicIdentityAccepts view}
        (fun q : identityQuerySlot F (5 * hX) =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inr (Sum.inr q))))
    (1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) * (1 - 9 * ε) ≤
      Probability.avg identityDistance := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot →
      AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot := fun R =>
    projectAlgebraicTestRandom pivot hlX R
  let nodes : Fin (Fintype.card (Fin hX → ZMod 2)) → F :=
    structuredHNodes basis hXf
  let nextLayer : Fin (5 * hX) → Fin (5 * hX) :=
    fun j => wrappedDeBruijnLayerSuccessor hlX j
  let gamma₀ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
    fun _ x => x
  let gamma₁ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
    fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x
  let identityDistance :
      AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    distanceToCode
      {view : identityQuerySlot F (5 * hX) → F | algebraicIdentityAccepts view}
      (fun q : identityQuerySlot F (5 * hX) =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ (rX R) (Sum.inr (Sum.inr (Sum.inr q))))
  have hBpos : 0 < B := by
    exact (Nat.clog_pos (by omega) (by omega)).trans_le hB
  have hterminalField := commonTwoIndex_terminalAlternative_identityFieldDistance
    (l := 5 * hX) (h := Fintype.card (Fin hX → ZMod 2))
    hlX assignment constraint direction pivot nodes nextLayer gamma₀ gamma₁ P hdegree
    hterminal hroot
  have hprojected := algebraicTestFieldView_identityDistance_projected_avg_eq
    (l := 5 * hX) (L := 5 * B)
    (h := Fintype.card (Fin hX → ZMod 2)) (H := 2 ^ B)
    hlX (by omega) assignment constraint direction pivot nodes nextLayer gamma₀ gamma₁
  calc
    _ ≤ Probability.avg (fun r : AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot =>
      distanceToCode
        {view : identityQuerySlot F (5 * hX) → F | algebraicIdentityAccepts view}
        (fun q : identityQuerySlot F (5 * hX) =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr q))))) := hterminalField
    _ = Probability.avg identityDistance := by
      simpa [identityDistance, rX] using hprojected.symm

set_option maxHeartbeats 12000000 in
/-- In the terminal alternative, with `constraintDegree / |F| ≤ ε`, if `proof` encodes the bundled
field oracle of `assignment` and `constraint`, then
`|F| (1 - 9ε) ≤ (|A| + 2|F|) · E_R[weightedDistance R]`, where `A` is the algebraic query slot and
`weightedDistance` is the distance of the explicit short-query weighted verifier on the projected
line. -/
theorem commonTwoIndex_terminalAlternative_weightedDistance_lower
    {n B f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    {ε : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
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
    (X : CircuitValueInput n)
    (proof : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits))
    (assignment : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → Fin 2 → Fin 2 →
        (Fin 1 → F) → F)
    (P : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → Fin (1 + 1) → Fin 2 →
        MvPolynomial (Fin 1) F)
    (hdegree : ∀ i j b, (P i j b).totalDegree ≤ constraintDegree)
    (hterminal : commonTwoIndexTerminalAlternative ε constraint P)
    (hroot : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        proof (Fin.castLE
          (inputPadded_proofOracleLength_le_common X
            (commonTwoIndexRouteDimension_le X hB))
          (Fin.natAdd n (proofOraclePosition x s)))) :
    let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hXf : hX ≤ f := hXle.trans hBf
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let inputPoint : Fin n → (Fin (0 + 1) → F) :=
      commonTwoIndexInputPoint basis hBf hB X
    let hinj : Function.Injective inputPoint :=
      commonTwoIndexInputPoint_injective basis hBf hB X
    let edgeRule₀ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
      structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
    let edgeRule₁ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
      commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
    let word : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
      fun q => proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) q)
    let inputLocal : Fin n → Fin (2 ^ answerBits) :=
      fun i => word (Fin.castAdd (proofOracleLength F (5 * hX) 1) i)
    let proofLocal : Fin (proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
      fun j => word (Fin.natAdd n j)
    let weightedDistance : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
      explicitShortQueryWeightedDistance (H := Fintype.card (Fin hX → ZMod 2))
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 inputPoint hinj hbits direction pivot
        edgeRule₀ edgeRule₁ hlX (structuredHNodes basis hXf)
        (fun j => wrappedDeBruijnLayerSuccessor hlX j)
        (fun _ x => x)
        (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
          (by omega) j.1 x)
        (projectAlgebraicTestRandom pivot hlX R)
        inputLocal proofLocal
    (Fintype.card F : ℝ) * (1 - 9 * ε) ≤
      ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ) *
        Probability.avg weightedDistance := by
  classical
  dsimp
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let inputPoint : Fin n → (Fin (0 + 1) → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let edgeRule₀ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
    structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
  let edgeRule₁ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
    commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
  let word : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
    fun q => proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) q)
  let inputLocal : Fin n → Fin (2 ^ answerBits) :=
    fun i => word (Fin.castAdd (proofOracleLength F (5 * hX) 1) i)
  let proofLocal : Fin (proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
    fun j => word (Fin.natAdd n j)
  have hencodeLocal : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        proofLocal (proofOraclePosition x s) := by
    intro x s
    simpa [proofLocal, word] using hencode x s
  let nodes : Fin (Fintype.card (Fin hX → ZMod 2)) → F :=
    structuredHNodes basis hXf
  let nextLayer : Fin (5 * hX) → Fin (5 * hX) :=
    fun j => wrappedDeBruijnLayerSuccessor hlX j
  let gamma₀ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
    fun _ x => x
  let gamma₁ : Fin (5 * hX) → (Fin 1 → F) → (Fin 1 → F) :=
    fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) (by omega) j.1 x
  let : Nonempty (identityQuerySlot F (5 * hX)) :=
    ⟨(⟨0, hlX⟩, 0, 0)⟩
  let dIdentity : (Fin (5 * hX) × Fin 2) → ℝ := fun ib =>
    Probability.avg (fun x : Fin 1 → F =>
      identityTestDistance
        (fun y : Fin 1 → F => constraint ib.1 (Fin.last 1) ib.2 y) x)
  let dQuery : identityQuerySlot F (5 * hX) → ℝ := fun q =>
    identityTestDistance
      (fun y : Fin 1 → F => constraint q.1 (Fin.last 1) q.2.1 y)
      (fun _ => q.2.2)
  let identityDistance : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    distanceToCode
      {view : identityQuerySlot F (5 * hX) → F | algebraicIdentityAccepts view}
      (fun q : identityQuerySlot F (5 * hX) =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ (projectAlgebraicTestRandom pivot hlX R)
          (Sum.inr (Sum.inr (Sum.inr q))))
  have hidentityFixed : ∀ R, identityDistance R = Probability.avg dQuery := by
    intro R
    have hcode :
        {view : identityQuerySlot F (5 * hX) → F | algebraicIdentityAccepts view} =
          ({fun _ => 0} : Set (identityQuerySlot F (5 * hX) → F)) := by
      ext view
      constructor
      · intro hv
        funext q
        rcases q with ⟨i, b, t⟩
        have hb := hv i t
        refine Fin.cases ?_ (fun j => ?_) b
        · simpa using hb.1
        · have hj : j = 0 := Fin.eq_zero j
          subst j
          simpa using hb.2
      · intro hv
        rw [Set.mem_singleton_iff] at hv
        subst view
        intro i t
        exact ⟨rfl, rfl⟩
    change distanceToCode
        {view : identityQuerySlot F (5 * hX) → F | algebraicIdentityAccepts view}
        (fun q : identityQuerySlot F (5 * hX) =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ (projectAlgebraicTestRandom pivot hlX R)
            (Sum.inr (Sum.inr (Sum.inr q)))) = Probability.avg dQuery
    rw [hcode]
    have hzero := distanceToZeroCode_eq_avg_identityTestDistance
      (fun q : identityQuerySlot F (5 * hX) =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ (projectAlgebraicTestRandom pivot hlX R)
          (Sum.inr (Sum.inr (Sum.inr q))))
    calc
      _ = Probability.avg (fun q : identityQuerySlot F (5 * hX) =>
          identityTestDistance
            (fun q : identityQuerySlot F (5 * hX) =>
              algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
                gamma₀ gamma₁ (projectAlgebraicTestRandom pivot hlX R)
                (Sum.inr (Sum.inr (Sum.inr q)))) q) := hzero
      _ = Probability.avg dQuery := by
        apply congrArg Probability.avg
        funext q
        rcases q with ⟨i, b, t⟩
        have hfiber : lastCoordinateFiberPoint
            (projectAlgebraicTestRandom (h := Fintype.card (Fin hX → ZMod 2)) pivot hlX R).identityFiber t =
            (fun _ : Fin 1 => t) := by
          funext j
          refine Fin.lastCases ?_ (fun k => ?_) j
          · rfl
          · exact Fin.elim0 k
        simp [dQuery, algebraicTestFieldView, identityQueryFieldValue, bundledFieldOracle,
          constraintSlot]
        unfold identityTestDistance
        simp [hfiber]
  let eQuery : (Fin (5 * hX) × Fin 2) × F ≃ identityQuerySlot F (5 * hX) :=
    { toFun := fun p => (p.1.1, p.1.2, p.2)
      invFun := fun q => ((q.1, q.2.1), q.2.2)
      left_inv := by
        intro p
        rcases p with ⟨⟨i, b⟩, t⟩
        rfl
      right_inv := by
        intro q
        rcases q with ⟨i, b, t⟩
        rfl }
  let eOne : F ≃ (Fin 1 → F) :=
    { toFun := fun t => fun _ => t
      invFun := fun x => x 0
      left_inv := by
        intro t
        rfl
      right_inv := by
        intro x
        funext i
        have hi : i = 0 := Fin.eq_zero i
        subst i
        rfl }
  let : Nonempty (Fin (5 * hX) × Fin 2) :=
    ⟨(⟨0, hlX⟩, 0)⟩
  have hqueryAmbient : Probability.avg dQuery = Probability.avg dIdentity := by
    calc
      Probability.avg dQuery = Probability.avg (fun p : (Fin (5 * hX) × Fin 2) × F =>
          dQuery (eQuery p)) := (Probability.avg_equiv eQuery dQuery).symm
      _ = Probability.avg (fun ib : Fin (5 * hX) × Fin 2 =>
          Probability.avg (fun t : F => dQuery (eQuery (ib, t)))) := by
        simpa using
          (Probability.avg_prod_eq_avg_avg
            (fun ib t => dQuery (eQuery (ib, t))))
      _ = Probability.avg dIdentity := by
        apply congrArg Probability.avg
        funext ib
        have he := Probability.avg_equiv eOne
          (fun x : Fin 1 → F =>
            identityTestDistance
              (fun y : Fin 1 → F => constraint ib.1 (Fin.last 1) ib.2 y) x)
        simpa [dQuery, dIdentity, eQuery, eOne] using he
  let weightedDistance : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
    explicitShortQueryWeightedDistance (H := Fintype.card (Fin hX → ZMod 2))
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 inputPoint hinj hbits direction pivot
      edgeRule₀ edgeRule₁ hlX nodes nextLayer gamma₀ gamma₁
      (projectAlgebraicTestRandom pivot hlX R) inputLocal proofLocal
  have hpoint : ∀ R, (Fintype.card (identityQuerySlot F (5 * hX)) : ℝ) *
      identityDistance R ≤
        ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
            (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ) *
          weightedDistance R := by
    intro R
    let rX := projectAlgebraicTestRandom (h := Fintype.card (Fin hX → ZMod 2))
      pivot hlX R
    let : Fintype (proximityQuerySlot direction pivot rX.lowLine inputPoint) :=
      shortProximityQueryFintype direction pivot rX.lowLine inputPoint hinj
    let : DecidableEq (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2))) := shortAlgebraicQueryDecidableEq
    let : DecidableEq (proximityQuerySlot direction pivot rX.lowLine inputPoint) :=
      shortProximityQueryDecidableEq direction pivot rX.lowLine inputPoint
    let : Fintype (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) ⊕
        proximityQuerySlot direction pivot rX.lowLine inputPoint) := inferInstance
    let : DecidableEq (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) ⊕
        proximityQuerySlot direction pivot rX.lowLine inputPoint) := inferInstance
    let : Nonempty (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2))) :=
      ⟨Sum.inl (Sum.inl (⟨0, hlX⟩, 0))⟩
    let : Nonempty (proximityQuerySlot direction pivot rX.lowLine inputPoint) :=
      ⟨Sum.inl 0⟩
    let : Fintype (shortQuerySlotOfRandom inputPoint direction pivot rX) :=
      (inferInstance : Fintype (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) ⊕
        proximityQuerySlot direction pivot rX.lowLine inputPoint))
    let : DecidableEq (shortQuerySlotOfRandom inputPoint direction pivot rX) :=
      (inferInstance : DecidableEq (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) ⊕
        proximityQuerySlot direction pivot rX.lowLine inputPoint))
    let localWord : shortQuerySlotOfRandom inputPoint direction pivot rX →
        Fin (2 ^ answerBits) := fun q => combineProof inputLocal proofLocal
      (Fin.cast (by simp)
        (shortQueryPositionOfRandom (F := F) (Y := Y) (K := n)
          (l := 5 * hX) (n := 0)
          (H := Fintype.card (Fin hX → ZMod 2)) hlX inputPoint direction pivot
          nodes nextLayer gamma₀ gamma₁ rX q))
    have htransfer := identityAlternative_valid_shortQueryDistance_ge
      (F := F) (Y := Y) (l := 5 * hX)
      (H := Fintype.card (Fin hX → ZMod 2)) (K := n) (f := f)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 inputPoint hinj hbits direction pivot
      edgeRule₀ edgeRule₁ hlX assignment constraint nodes nextLayer gamma₀ gamma₁ rX
      inputLocal proofLocal hcard hencodeLocal
    have hweighted := explicitShortQueryWeightedDistance_eq_of_fullWord
      (F := F) (Y := Y) (l := 5 * hX)
      (H := Fintype.card (Fin hX → ZMod 2)) (K := n) (f := f)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 inputPoint hinj hbits direction pivot
      edgeRule₀ edgeRule₁ hlX nodes nextLayer gamma₀ gamma₁ rX
      word
    have hfullweighted := shortQueryDistanceToAccept_eq_weighted
      (F := F) (Y := Y) (l := 5 * hX) (n := 0)
      (H := Fintype.card (Fin hX → ZMod 2)) (K := n) (f := f)
      basis hh4 inputPoint hbits assignmentDegree constraintDegree degreeBound nodes
      direction pivot edgeRule₀ edgeRule₁ rX localWord
      (by
        rcases shortQueryAccepts_nonempty basis hh4 inputPoint hbits
            assignmentDegree constraintDegree degreeBound nodes direction pivot edgeRule₀
            edgeRule₁ rX hcard with
          ⟨localView, hlocal, _⟩
        exact ⟨localView, hlocal⟩)
    have hcombine : combineProof inputLocal proofLocal = word := by
      simpa [inputLocal, proofLocal] using combineProof_split_fullWord word
    calc
      _ ≤ ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ) *
          distanceToCode
            {view : shortQuerySlotOfRandom inputPoint direction pivot rX →
                Fin (2 ^ answerBits) |
              shortQueryAccepts basis hh4 inputPoint hbits assignmentDegree
                constraintDegree degreeBound nodes direction pivot edgeRule₀ edgeRule₁ rX view}
            localWord := by
        exact htransfer
      _ = _ := by
        change ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
            (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ) *
            distanceToCode
              {view : (algebraicQuerySlot F (5 * hX) 0
                  (Fintype.card (Fin hX → ZMod 2)) ⊕
                  proximityQuerySlot direction pivot rX.lowLine inputPoint) →
                  Fin (2 ^ answerBits) |
                shortQueryAccepts basis hh4 inputPoint hbits assignmentDegree
                  constraintDegree degreeBound nodes direction pivot edgeRule₀ edgeRule₁ rX view}
              localWord = _
        rw [hfullweighted]
        simp only [localWord, hcombine]
        dsimp only [weightedDistance, rX] at hweighted ⊢
        have hmul := congrArg
          (fun z : ℝ =>
            ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
              (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ) * z)
          hweighted.symm
        simpa [rX, shortQueryPositionOfRandom] using hmul
  have hterminalField := commonTwoIndex_terminalAlternative_identityFieldDistance
    (l := 5 * hX) (h := Fintype.card (Fin hX → ZMod 2))
    hlX assignment constraint direction pivot nodes nextLayer gamma₀ gamma₁ P hdegree
    hterminal hroot
  have hlocalIdentityAverage :=
    algebraicTestFieldView_identityDistance_avg_eq
      (l := 5 * hX) (h := Fintype.card (Fin hX → ZMod 2))
      assignment constraint direction pivot nodes nextLayer gamma₀ gamma₁
  have houterIdentityAverage : Probability.avg identityDistance = Probability.avg dIdentity := by
    have hBpos : 0 < B := by
      exact (Nat.clog_pos (by omega) (by omega)).trans_le hB
    have h5B : 0 < 5 * B := by omega
    let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
      obtain ⟨y⟩ := (inferInstance : Nonempty Y)
      exact ⟨⟨y, ⟨fun _ => 0, by simp⟩⟩⟩
    let i₀ : Fin (5 * B) := ⟨0, h5B⟩
    let zeroSample : zeroPropagationRandom F (5 * B) 1 :=
      ⟨0, ⟨i₀, ⟨0, ⟨fun _ => 0, by simp⟩⟩⟩⟩
    let line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot :=
      Classical.choice (inferInstance :
        Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot))
    let : Nonempty (AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) := by
      exact ⟨{
        lowLine := line
        edgeFiber := fun _ => 0
        zeroLine := zeroSample
        identityFiber := fun _ => 0 }⟩
    calc
      Probability.avg identityDistance =
          Probability.avg (fun _ : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot =>
            Probability.avg dQuery) := by
        apply congrArg Probability.avg
        funext R
        exact hidentityFixed R
      _ = Probability.avg dQuery := by rw [Probability.avg_const]
      _ = Probability.avg dIdentity := hqueryAmbient
  have hidentityAverage : (1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
      (1 - 9 * ε) ≤ Probability.avg identityDistance := by
    calc
      _ ≤ Probability.avg (fun r : AlgebraicTestRandom F Y (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2)) pivot =>
        distanceToCode
          {view : identityQuerySlot F (5 * hX) → F | algebraicIdentityAccepts view}
          (fun q : identityQuerySlot F (5 * hX) =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr q))))) := by
        exact hterminalField
      _ = Probability.avg dIdentity := by
        simpa [dIdentity] using hlocalIdentityAverage
      _ = Probability.avg identityDistance := houterIdentityAverage.symm
  have hcardIdentityPos : (0 : ℝ) < Fintype.card (identityQuerySlot F (5 * hX)) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (identityQuerySlot F (5 * hX)))
  have hcardPairPos : (0 : ℝ) < Fintype.card (Fin (5 * hX) × Fin 2) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin (5 * hX) × Fin 2))
  have hscaled : (Fintype.card F : ℝ) * (1 - 9 * ε) ≤
      (Fintype.card (identityQuerySlot F (5 * hX)) : ℝ) *
        Probability.avg identityDistance := by
    have hmul := mul_le_mul_of_nonneg_left hidentityAverage
      (le_of_lt hcardIdentityPos)
    calc
      (Fintype.card F : ℝ) * (1 - 9 * ε) =
          (Fintype.card (identityQuerySlot F (5 * hX)) : ℝ) *
            ((1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) * (1 - 9 * ε)) := by
        rw [identityQuerySlot_card]
        simp only [Fintype.card_prod, Fintype.card_fin]
        field_simp [ne_of_gt hcardPairPos]
        (norm_num [Nat.cast_mul]; ring)
      _ ≤ _ := hmul
  have havg := Probability.avg_le_avg hpoint
  calc
    (Fintype.card F : ℝ) * (1 - 9 * ε) ≤
        (Fintype.card (identityQuerySlot F (5 * hX)) : ℝ) *
          Probability.avg identityDistance := hscaled
    _ = Probability.avg (fun R => (Fintype.card (identityQuerySlot F (5 * hX)) : ℝ) *
        identityDistance R) := by rw [Probability.avg_mul_left]
    _ ≤ Probability.avg (fun R =>
        ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
            (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ) *
          weightedDistance R) := havg
    _ = ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ) *
        Probability.avg weightedDistance := by rw [Probability.avg_mul_left]

end

end
end PCP.BGHSV04
