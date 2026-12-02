import PCP.BGHSV04.Common.RepeatedDistance
import PCP.BGHSV04.LowDegree.AverageAssembly

/-!
# The common two-index distance as an explicit weighted distance

The common two-index verifier reads its proof through the factorial repetition of the instance's
local queries. This file shows that its distance from acceptance on a random line equals the
explicit short-query weighted distance `explicitShortQueryWeightedDistance` of the projected line,
evaluated on the input prefix and proof suffix of the word under the splitting
`Fin (n + proofLen) = Fin n ⊕ Fin proofLen`
(`commonTwoIndex_distanceToAccept_eq_explicitWeighted`, and its average over lines). With this
identity it restates two cases of Lemma 8.8 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan
(*Robust PCPs of Proximity*) in explicit weighted form: the low-degree case
(`commonTwoIndex_valid_lowDegree_avg_ge_explicitWeighted`) and the invalid-symbol case
(`commonTwoIndex_invalid_avg_ge_explicitWeighted`).
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

set_option maxHeartbeats 8000000 in
/-- For each random line `R`, the distance of the common two-index view of `proof` from the views
`commonTwoIndexAccepts` accepts equals the explicit short-query weighted distance on the
projected line, applied to the input prefix and proof suffix of `proof`. -/
theorem commonTwoIndex_distanceToAccept_eq_explicitWeighted
    {n B f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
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
    (X : CircuitValueInput n)
    (proof : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits))
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :
    let D := PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hXf : hX ≤ f := hXle.trans hBf
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let rX : AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot :=
      projectAlgebraicTestRandom pivot hlX R
    let inputPoint : Fin n → (Fin 1 → F) :=
      commonTwoIndexInputPoint basis hBf hB X
    let hinj : Function.Injective inputPoint :=
      commonTwoIndexInputPoint_injective basis hBf hB X
    let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
      2 * Fintype.card F
    let edgeRule₀ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
      structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
    let edgeRule₁ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
      commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
    let commonCode : Set (Fin (factorialQueryCount M) → Fin (2 ^ answerBits)) :=
      {view |
        commonTwoIndexAccepts (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
          basis hh4 hBf hB X
          hGateCardCommon
          hbits direction pivot R view}
    let commonWord : Fin (factorialQueryCount M) → Fin (2 ^ answerBits) :=
      fun q => proof (commonTwoIndexQueryPosition basis hBf hB direction pivot X R q)
    let word : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
      fun p => proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) p)
    PCP.RobustLTC.distanceToCode commonCode commonWord =
      explicitShortQueryWeightedDistance
        (H := Fintype.card (Fin hX → ZMod 2)) (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 inputPoint hinj hbits direction pivot edgeRule₀ edgeRule₁ hlX
        (structuredHNodes basis hXf)
        (fun j => wrappedDeBruijnLayerSuccessor hlX j)
        (fun _ x => x)
        (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
          (by omega) j.1 x)
        rX
        (fun i => word (Fin.castAdd (proofOracleLength F (5 * hX) 1) i))
        (fun j => word (Fin.natAdd n j)) := by
  classical
  dsimp
  have hcommon := commonTwoIndex_distanceToAccept_eq_weighted
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    hcard X proof R
  have hfull := explicitShortQueryWeightedDistance_eq_of_fullWord
    (H := Fintype.card (Fin (RouteDimension
      (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4
    (assignmentPoint := commonTwoIndexInputPoint basis hBf hB X)
    (hinj := commonTwoIndexInputPoint_injective basis hBf hB X)
    hbits direction pivot
    (structuredEdgeRule₀ (l := 5 * RouteDimension
      (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2))
      (m := 0 + 1) basis hh4)
    (commonTwoIndexEdgeRule₁ basis hh4 X
      ((commonTwoIndexRouteDimension_le X hB).trans hBf) hGateCardCommon)
    (commonTwoIndexLayerPos X)
    (structuredHNodes basis ((commonTwoIndexRouteDimension_le X hB).trans hBf))
    (fun j => wrappedDeBruijnLayerSuccessor (commonTwoIndexLayerPos X) j)
    (fun _ x => x)
    (fun j x => structuredNeighborOneAt basis
      ((commonTwoIndexRouteDimension_le X hB).trans hBf) (Nat.succ_pos 0)
      (by
        exact lt_of_lt_of_le (by decide) (commonTwoIndexRouteDimension_ge_five X)) j.1 x)

    (projectAlgebraicTestRandom pivot (commonTwoIndexLayerPos X) R)
    (fun p => proof (Fin.castLE
      (inputPadded_proofOracleLength_le_common X (commonTwoIndexRouteDimension_le X hB)) p))

  simpa [commonTwoIndexRouteDimension_le, commonTwoIndexLayerPos,
    commonTwoIndexInputPoint, commonTwoIndexInputPoint_injective,
    commonTwoIndexEdgeRule₁, commonTwoIndexAccepts] using hcommon.trans hfull.symm

set_option maxHeartbeats 8000000 in
/-- The average over random lines of `commonTwoIndex_distanceToAccept_eq_explicitWeighted`. -/
theorem commonTwoIndex_distanceToAccept_avg_eq_explicitWeighted
    {n B f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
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
    (X : CircuitValueInput n)
    (proof : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits)) :
    let D := PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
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
    let proofLocal : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
      fun p => proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) p)
    let word : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
      proofLocal
    let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
      2 * Fintype.card F
    Probability.avg (fun R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot =>
      PCP.RobustLTC.distanceToCode
        {view : Fin (factorialQueryCount M) → Fin (2 ^ answerBits) |
          commonTwoIndexAccepts (assignmentDegree := assignmentDegree)
            (constraintDegree := constraintDegree) (degreeBound := degreeBound)
            basis hh4 hBf hB X
            hGateCardCommon
            hbits direction pivot R view}
        (fun q => proof (commonTwoIndexQueryPosition basis hBf hB direction pivot X R q))) =
      Probability.avg (fun R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot =>
        explicitShortQueryWeightedDistance
          (H := Fintype.card (Fin hX → ZMod 2))
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 inputPoint hinj hbits direction pivot
          edgeRule₀ edgeRule₁ hlX (structuredHNodes basis hXf)
          (fun j => wrappedDeBruijnLayerSuccessor hlX j)
          (fun _ x => x)
          (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
            (by omega) j.1 x)

          (projectAlgebraicTestRandom pivot hlX R)
          (fun i => word (Fin.castAdd (proofOracleLength F (5 * hX) 1) i))
          (fun j => word (Fin.natAdd n j))) := by
  classical
  dsimp
  apply Probability.avg_eq_of_const
  intro R
  exact commonTwoIndex_distanceToAccept_eq_explicitWeighted
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    hcard X proof R

set_option maxHeartbeats 12000000 in
/-- Low-degree case of Lemma 8.8: if `proof` encodes the bundled oracle of `assignment` and
`constraint`, and some assignment or constraint table is at distance at least `8ε` from the
polynomials of the corresponding degree, then
`|F| · 8ε ≤ (|A| + 2|F|) · E_R[explicit weighted distance]`. -/
theorem commonTwoIndex_valid_lowDegree_avg_ge_explicitWeighted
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
    (R₀ : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (assignment : Fin (5 * RouteDimension
      (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
      (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        proof (Fin.castLE
          (inputPadded_proofOracleLength_le_common X
            (commonTwoIndexRouteDimension_le X hB))
          (Fin.natAdd n (proofOraclePosition x s))))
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
    let D := PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hXf : hX ≤ f := hXle.trans hBf
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let inputPoint : Fin n → (Fin 1 → F) :=
      commonTwoIndexInputPoint basis hBf hB X
    let hinj : Function.Injective inputPoint :=
      commonTwoIndexInputPoint_injective basis hBf hB X
    let edgeRule₀ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
      structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
    let edgeRule₁ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
      commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
    let word : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
      fun p => proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) p)
    (Fintype.card F : ℝ) * (8 * ε) ≤
      ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ) *
        Probability.avg (fun R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot =>
          explicitShortQueryWeightedDistance
            (H := Fintype.card (Fin hX → ZMod 2))
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 inputPoint hinj hbits direction pivot
            edgeRule₀ edgeRule₁ hlX (structuredHNodes basis hXf)
            (fun j => wrappedDeBruijnLayerSuccessor hlX j)
            (fun _ x => x)
            (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
              (by omega) j.1 x)
            (projectAlgebraicTestRandom pivot hlX R)
            (fun i => word (Fin.castAdd (proofOracleLength F (5 * hX) 1) i))
            (fun j => word (Fin.natAdd n j))) := by
  classical
  dsimp
  let D := PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let edgeRule₀ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
    structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
  let edgeRule₁ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
    commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
  let project : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot →
      AlgebraicTestRandom F Y (5 * hX) 0 (Fintype.card (Fin hX → ZMod 2)) pivot :=
    fun R => projectAlgebraicTestRandom pivot hlX R
  let word : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
    fun p => proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) p)
  have hBpos : 0 < B := by
    exact (Nat.clog_pos (by omega) (by omega)).trans_le hB
  have hL : 0 < 5 * B := by omega
  have hvalid := lowDegreeAlternative_valid_shortQueryWeightedDistance_avg_ge_explicit
    (L := 5 * B) (l := 5 * hX) (Hout := 2 ^ B)
    (Hin := Fintype.card (Fin hX → ZMod 2))
    (K := n) (f := f) (assignmentDegree := assignmentDegree)
    (constraintDegree := constraintDegree) (degreeBound := degreeBound)
    (ε := ε) basis hh4 inputPoint hinj hbits direction pivot edgeRule₀ edgeRule₁
    hL hlX hdir assignment constraint (structuredHNodes basis hXf)
    (fun j => wrappedDeBruijnLayerSuccessor hlX j)
    (fun _ x => x)
    (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
      (by omega) j.1 x)
    (project R₀) project
    (by intro R; rfl) (fun i => word (Fin.castAdd (proofOracleLength F (5 * hX) 1) i))
    (fun j => word (Fin.natAdd n j)) hcard
    (by
      intro x s
      simpa [word] using hencode x s)
    hbranch
  simpa [project, word, hX, hXle, hXf, hlX, inputPoint, hinj, edgeRule₀, edgeRule₁] using hvalid

set_option maxHeartbeats 12000000 in
/-- Invalid-symbol case of Lemma 8.8: if some proof symbol decodes to `none`, then
`(|A| + 2|F|)⁻¹ ≤ E_R[explicit weighted distance]`. -/
theorem commonTwoIndex_invalid_avg_ge_explicitWeighted
    {n B f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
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
    (R₀ : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (p : Fin (proofOracleLength F
      (5 * RouteDimension
        (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1))
    (hbad : fieldSymbolDecode (F := F)
      (proof (Fin.castLE
        (inputPadded_proofOracleLength_le_common X
          (commonTwoIndexRouteDimension_le X hB))
        (Fin.natAdd n p))) = none) :
    let D := PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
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
    (Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℝ)⁻¹ ≤
      Probability.avg (fun R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot =>
        explicitShortQueryWeightedDistance
          (H := Fintype.card (Fin hX → ZMod 2))
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 inputPoint hinj hbits direction pivot
          edgeRule₀ edgeRule₁ hlX (structuredHNodes basis hXf)
          (fun j => wrappedDeBruijnLayerSuccessor hlX j)
          (fun _ x => x)
          (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
            (by omega) j.1 x)
          (projectAlgebraicTestRandom pivot hlX R)
          (fun i => word (Fin.castAdd (proofOracleLength F (5 * hX) 1) i))
          (fun j => word (Fin.natAdd n j))) := by
  classical
  dsimp
  let D := PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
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
  let project : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot →
      AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot :=
    fun R => projectAlgebraicTestRandom pivot hlX R
  let word : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
    fun q => proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) q)
  let inputLocal : Fin n → Fin (2 ^ answerBits) :=
    fun i => word (Fin.castAdd (proofOracleLength F (5 * hX) 1) i)
  let proofLocal : Fin (proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
    fun j => word (Fin.natAdd n j)
  have hbadLocal : fieldSymbolDecode (F := F) (proofLocal p) = none := by
    simpa [proofLocal, word] using hbad
  have hinvalid := explicitShortQueryDistance_avg_ge_inv_carrier_of_invalid_projected
    (L := 5 * B) (l := 5 * hX) (Hout := 2 ^ B)
    (Hin := Fintype.card (Fin hX → ZMod 2)) (K := n) (f := f)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 inputPoint hinj hbits direction pivot
    edgeRule₀ edgeRule₁ hlX (structuredHNodes basis hXf)
    (fun j => wrappedDeBruijnLayerSuccessor hlX j)
    (fun _ x => x)
    (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
      (by omega) j.1 x)
    R₀ project inputLocal proofLocal hcard hdir p hbadLocal
  have hweighted :
      (Fintype.card (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℝ)⁻¹ ≤
        Probability.avg (fun R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot =>
          explicitShortQueryWeightedDistance
            (H := Fintype.card (Fin hX → ZMod 2))
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 inputPoint hinj hbits direction pivot
            edgeRule₀ edgeRule₁ hlX (structuredHNodes basis hXf)
            (fun j => wrappedDeBruijnLayerSuccessor hlX j)
            (fun _ x => x)
            (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
              (by omega) j.1 x)
            (project R) inputLocal proofLocal) := by
    refine hinvalid.trans_eq ?_
    apply Probability.avg_eq_of_const
    intro R
    exact explicitShortQueryDistance_eq_weighted
      (H := Fintype.card (Fin hX → ZMod 2))
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 inputPoint hinj hbits direction pivot
      edgeRule₀ edgeRule₁ hlX (structuredHNodes basis hXf)
      (fun j => wrappedDeBruijnLayerSuccessor hlX j)
      (fun _ x => x)
      (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
        (by omega) j.1 x)
      (project R) inputLocal proofLocal hcard
  simpa [project, word, inputLocal, proofLocal, hX, hXle, hXf, hlX, inputPoint, hinj,
    edgeRule₀, edgeRule₁] using hweighted

end

end
end PCP.BGHSV04
