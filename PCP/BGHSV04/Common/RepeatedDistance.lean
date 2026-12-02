import PCP.BGHSV04.Verifier.LocalAcceptingCode
import PCP.BGHSV04.Common.UniformCarrier
import PCP.BGHSV04.Binary.MixedDistance
import PCP.BGHSV04.Binary.SymbolLift
import PCP.BGHSV04.Verifier.LocalDistance

/-!
# Repeated local views of the common two-index verifier

The common verifier, which serves every instance of size `n` from one random carrier, repeats
each instance's local query view a fixed number of times so that all instances make the same
number of queries. This file identifies its accepting code with the repeated local accepting code
(`commonTwoIndex_acceptingCode_eq_repeated`), shows that distance to the repeated code equals the
local distance (`commonRepeated_distanceToCode_eq_local`), expresses the distance to acceptance as a
weighted local distance (`commonTwoIndex_distanceToAccept_eq_weighted`), and transfers the resulting
average bounds to the mixed and binary local distances
(`commonTwoIndex_mixedDistance_avg_ge_homogeneous`,
`commonTwoIndex_binaryLocalDistance_avg_ge_factor`).
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

/-- A word is accepted by the repeated code of `Cfin` iff it repeats some local view, indexed by
`S ≃ Fin N`, that `C` accepts. -/
theorem commonRepeatedAccepts_equiv_iff
    {S A : Type*} {N t Q : ℕ}
    (e : S ≃ Fin N)
    (hRepeat : N * t = Q)
    (C : (S → A) → Prop)
    (Cfin : (Fin N → A) → Prop)
    (hC : ∀ v, Cfin v ↔ C (fun s => v (e s)))
    (view : Fin Q → A) :
    commonRepeatedAccepts hRepeat Cfin view ↔
      ∃ localView : S → A, C localView ∧
        ∀ q, view q =
          localView (e.symm ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1)) := by
  constructor
  · rintro ⟨v, hv, hview⟩
    refine ⟨fun s => v (e s), (hC v).mp hv, ?_⟩
    intro q
    rw [hview]
    simp [commonRepeatedView]
  · rintro ⟨localView, hlocal, hview⟩
    let v : Fin N → A := fun i => localView (e.symm i)
    refine ⟨v, ?_, ?_⟩
    · apply (hC v).mpr
      have hv : (fun s => v (e s)) = localView := by
        funext s
        simp [v]
      rw [hv]
      exact hlocal
    · intro q
      rw [hview]
      simp [v, commonRepeatedView]

/-- The accepting code of the common verifier on random string `R` is the repetition of the
short-query accepting code of the instance `X` on the projected random string. -/
theorem commonTwoIndex_acceptingCode_eq_repeated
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
    (X : CircuitValueInput n)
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
    let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
    let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
      2 * Fintype.card F
    let hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
      dsimp [N, M, inputPoint, rX]
      exact shortQuerySlot_instance_repeat_to_common hXle
        inputPoint hinj direction pivot rX
    let edgeRule₀ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
      structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
    let edgeRule₁ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
      commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
    let e := shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX
    {view : Fin (factorialQueryCount M) → Fin (2 ^ answerBits) |
        commonTwoIndexAccepts (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
          basis hh4 hBf hB X
          hGateCardCommon
          hbits direction pivot R view} =
      {view : Fin (factorialQueryCount M) → Fin (2 ^ answerBits) |
        commonRepeatedAccepts hRepeat
          (fun localView =>
            shortQueryAccepts basis hh4 inputPoint hbits assignmentDegree
              constraintDegree degreeBound (structuredHNodes basis hXf) direction pivot edgeRule₀ edgeRule₁ rX
              (fun s => localView (e s))) view} := by
  let D := PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  have hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
    dsimp [N, M, inputPoint, rX]
    exact shortQuerySlot_instance_repeat_to_common hXle
      inputPoint hinj direction pivot rX
  let edgeRule₀ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
    structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
  let edgeRule₁ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
    commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
  let e := shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX
  let : Fintype (shortQuerySlotOfRandom inputPoint direction pivot rX) :=
    shortQuerySlotOfRandomFintype inputPoint hinj direction pivot rX
  have hslotEquiv :
      commonTwoIndexSlotEquiv basis hBf hB direction pivot X R = e := by
    dsimp [commonTwoIndexSlotEquiv, e, inputPoint, hinj, hXf, rX]
  let Cfin : (Fin N → Fin (2 ^ answerBits)) → Prop := fun localView =>
    shortQueryAccepts basis hh4 inputPoint hbits assignmentDegree
      constraintDegree degreeBound (structuredHNodes basis hXf) direction pivot edgeRule₀ edgeRule₁ rX
      (fun s => localView (e s))
  let C : (shortQuerySlotOfRandom inputPoint direction pivot rX →
      Fin (2 ^ answerBits)) → Prop := fun localView =>
    shortQueryAccepts basis hh4 inputPoint hbits assignmentDegree
      constraintDegree degreeBound (structuredHNodes basis hXf) direction pivot edgeRule₀ edgeRule₁ rX localView
  have hC (v : Fin N → Fin (2 ^ answerBits)) :
      Cfin v ↔ C (fun s => v (e s)) := by
    simp [Cfin, C]
  ext view
  have hcommon :
      commonTwoIndexAccepts (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
          basis hh4 hBf hB X
          hGateCardCommon
          hbits direction pivot R view ↔
        commonRepeatedAccepts hRepeat Cfin view := by
    change commonRepeatedAccepts _ _ view ↔ commonRepeatedAccepts hRepeat Cfin view
    rw [hslotEquiv]
  change
    commonTwoIndexAccepts (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB X
        hGateCardCommon
        hbits direction pivot R view ↔
      commonRepeatedAccepts hRepeat Cfin view
  exact hcommon

/-- The distance of a repeated word to the repeated code of a nonempty code equals the distance of
the local word to the local code. -/
theorem commonRepeated_distanceToCode_eq_local
    {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    {N t Q : ℕ}
    (e : S ≃ Fin N)
    (hN : 0 < N)
    (ht : 0 < t)
    (hRepeat : N * t = Q)
    (Cfin : Set (Fin N → A))
    (hCfin : Cfin.Nonempty)
    (localCode : Set (S → A))
    (hpre :
      {view : S → A | PCP.RobustLTC.MProduct.reindexWord e view ∈ Cfin} =
        localCode)
    (baseView : S → A) :
    PCP.RobustLTC.distanceToCode
        {view : Fin Q → A | commonRepeatedAccepts hRepeat (· ∈ Cfin) view}
        (fun q => repeatQueryWord (t := t)
          (PCP.RobustLTC.MProduct.reindexWord e baseView)
          (Fin.cast hRepeat.symm q)) =
      PCP.RobustLTC.distanceToCode localCode baseView := by
  classical
  let repeatedCode : Set (Fin Q → A) :=
    {view | ∃ c ∈ Cfin, view = fun q => repeatQueryWord (t := t) c
      (Fin.cast hRepeat.symm q)}
  have hcode :
      {view : Fin Q → A | commonRepeatedAccepts hRepeat (· ∈ Cfin) view} =
        repeatedCode := by
    ext view
    constructor
    · rintro ⟨c, hc, hview⟩
      refine ⟨c, hc, ?_⟩
      funext q
      simpa [commonRepeatedView, repeatQueryWord] using hview q
    · rintro ⟨c, hc, hview⟩
      refine ⟨c, hc, ?_⟩
      intro q
      simpa [commonRepeatedView, repeatQueryWord] using congrFun hview q
  have hdist :
      PCP.RobustLTC.distanceToCode
          {view : Fin Q → A | commonRepeatedAccepts hRepeat (· ∈ Cfin) view}
          (fun q => repeatQueryWord (t := t)
            (PCP.RobustLTC.MProduct.reindexWord e baseView)
            (Fin.cast hRepeat.symm q)) =
        PCP.RobustLTC.distanceToCode Cfin
          (PCP.RobustLTC.MProduct.reindexWord e baseView) := by
    rw [hcode]
    exact repeatedQueryCode_cast_distanceToCode hN ht hRepeat Cfin
      (PCP.RobustLTC.MProduct.reindexWord e baseView)
  have hreindex :=
    PCP.RobustLTC.MProduct.distanceToCode_reindex_eq e Cfin hCfin baseView
  rw [hpre] at hreindex
  calc
    PCP.RobustLTC.distanceToCode
        {view : Fin Q → A | commonRepeatedAccepts hRepeat (· ∈ Cfin) view}
        (fun q => repeatQueryWord (t := t)
          (PCP.RobustLTC.MProduct.reindexWord e baseView)
          (Fin.cast hRepeat.symm q)) =
        PCP.RobustLTC.distanceToCode Cfin
          (PCP.RobustLTC.MProduct.reindexWord e baseView) := hdist
    _ = PCP.RobustLTC.distanceToCode localCode baseView := hreindex.symm

theorem commonTwoIndex_localAcceptingCode_reindex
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
    (X : CircuitValueInput n)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :
    let hX := RouteDimension
      (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)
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
    let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
    let edgeRule₀ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
      structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
    let edgeRule₁ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
      commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
    let e := shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX
    {view : shortQuerySlotOfRandom inputPoint direction pivot rX →
        Fin (2 ^ answerBits) |
        PCP.RobustLTC.MProduct.reindexWord e view ∈
          {v : Fin N → Fin (2 ^ answerBits) |
            shortQueryAccepts basis hh4 inputPoint hbits assignmentDegree
              constraintDegree degreeBound (structuredHNodes basis hXf) direction pivot edgeRule₀ edgeRule₁ rX
              (fun s => v (e s))}} =
      {view : shortQuerySlotOfRandom inputPoint direction pivot rX →
        Fin (2 ^ answerBits) |
        shortQueryAccepts basis hh4 inputPoint hbits assignmentDegree
          constraintDegree degreeBound (structuredHNodes basis hXf) direction pivot edgeRule₀ edgeRule₁ rX view} := by
  dsimp
  let D := PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
  let edgeRule₀ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
    structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
  let edgeRule₁ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
    commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
  let e := shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX
  ext view
  constructor <;> intro hview
  · simpa [N, e, PCP.RobustLTC.MProduct.reindexWord] using hview
  · simpa [N, e, PCP.RobustLTC.MProduct.reindexWord] using hview

theorem commonTwoIndex_queryWord_eq_repeatedLocal
    {n B f answerBits : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (X : CircuitValueInput n)
    (proof : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits))
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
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
    let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
    let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
      2 * Fintype.card F
    let hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
      dsimp [N, M, inputPoint, rX]
      exact shortQuerySlot_instance_repeat_to_common hXle
        inputPoint hinj direction pivot rX
    let e := shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX
    let proofLocal : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
      fun p => proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) p)
    (fun q => proof (commonTwoIndexQueryPosition basis hBf hB direction pivot X R q)) =
      (fun q => repeatQueryWord (t := factorialQueryRepeat M N)
        (PCP.RobustLTC.MProduct.reindexWord e
          (fun s => proofLocal
            (shortQueryPositionOfRandom hlX inputPoint direction pivot
              (structuredHNodes basis hXf)
              (fun j => wrappedDeBruijnLayerSuccessor hlX j)
              (fun _ x => x)
              (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
                (by omega) j.1 x) rX s)))
        (Fin.cast hRepeat.symm q)) := by
  dsimp
  let D := PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  have hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
    dsimp [N, M, inputPoint, rX]
    exact shortQuerySlot_instance_repeat_to_common hXle
      inputPoint hinj direction pivot rX
  let e := shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX
  let proofLocal : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
    fun p => proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) p)
  have hquery (q : Fin (factorialQueryCount M)) :
      commonTwoIndexQueryPosition basis hBf hB direction pivot X R q =
        Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
          (shortQueryPositionOfRandom hlX inputPoint direction pivot
            (structuredHNodes basis hXf)
            (fun j => wrappedDeBruijnLayerSuccessor hlX j)
            (fun _ x => x)
            (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
              (by omega) j.1 x) rX
            (e.symm ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1))) := by
    simpa [D, hX, hXle, hXf, hlX, rX, inputPoint, hinj, N, M, hRepeat, e,
      commonTwoIndexQuerySlot] using
      (commonTwoIndexQueryPosition_eq_local basis hBf hB direction pivot X R q)
  funext q
  rw [hquery]
  rfl

/-- The proximity-query slots on a line form a finite type when the input points are distinct. -/
@[instance_reducible]
noncomputable def shortProximityQueryFintype
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K n : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective assignmentPoint) :
    Fintype (proximityQuerySlot direction pivot line assignmentPoint) := by
  letI : Finite (proximityInputSlot direction pivot line assignmentPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := line) (assignmentPoint := assignmentPoint))
      (proximityInputWitness_injective hinj)
  letI : Finite (proximityQuerySlot direction pivot line assignmentPoint) := by
    dsimp [proximityQuerySlot]
    infer_instance
  exact Fintype.ofFinite _

/-- Decidable equality on algebraic query slots, chosen classically. -/
noncomputable def shortAlgebraicQueryDecidableEq
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {l n H : ℕ} : DecidableEq (algebraicQuerySlot F l n H) :=
  Classical.decEq _

/-- Decidable equality on proximity-query slots, chosen classically. -/
noncomputable def shortProximityQueryDecidableEq
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K n : ℕ} (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin (n + 1) → F)) :
    DecidableEq (proximityQuerySlot direction pivot line assignmentPoint) :=
  Classical.decEq _

theorem commonTwoIndex_distanceToAccept_eq_local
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
    let hX := RouteDimension
      (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)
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
    let proofLocal : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
      fun p => proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) p)
    let commonCode : Set (Fin (factorialQueryCount M) → Fin (2 ^ answerBits)) :=
      {view |
        commonTwoIndexAccepts (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
          basis hh4 hBf hB X
          hGateCardCommon
          hbits direction pivot R view}
    let commonWord : Fin (factorialQueryCount M) → Fin (2 ^ answerBits) :=
      fun q => proof (commonTwoIndexQueryPosition basis hBf hB direction pivot X R q)
    let localCode : Set
        (shortQuerySlotOfRandom inputPoint direction pivot rX →
          Fin (2 ^ answerBits)) :=
      {view |
        shortQueryAccepts basis hh4 inputPoint hbits assignmentDegree constraintDegree
          degreeBound (structuredHNodes basis hXf) direction pivot edgeRule₀ edgeRule₁ rX view}
    let localWord : shortQuerySlotOfRandom inputPoint direction pivot rX →
        Fin (2 ^ answerBits) :=
      fun q => proofLocal
        (shortQueryPositionOfRandom hlX inputPoint direction pivot
          (structuredHNodes basis hXf)
          (fun j => wrappedDeBruijnLayerSuccessor hlX j)
          (fun _ x => x)
          (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
            (by omega) j.1 x) rX q)
    letI : Fintype (proximityQuerySlot direction pivot rX.lowLine inputPoint) :=
      shortProximityQueryFintype direction pivot rX.lowLine inputPoint hinj
    letI : DecidableEq (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2))) := shortAlgebraicQueryDecidableEq
    letI : DecidableEq (proximityQuerySlot direction pivot rX.lowLine inputPoint) :=
      shortProximityQueryDecidableEq direction pivot rX.lowLine inputPoint
    letI : Fintype (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) ⊕
      proximityQuerySlot direction pivot rX.lowLine inputPoint) := inferInstance
    letI : DecidableEq (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) ⊕
      proximityQuerySlot direction pivot rX.lowLine inputPoint) := inferInstance
    letI : Fintype (shortQuerySlotOfRandom inputPoint direction pivot rX) :=
      (inferInstance : Fintype (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) ⊕
          proximityQuerySlot direction pivot rX.lowLine inputPoint))
    letI : DecidableEq (shortQuerySlotOfRandom inputPoint direction pivot rX) :=
      (inferInstance : DecidableEq (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) ⊕
          proximityQuerySlot direction pivot rX.lowLine inputPoint))
    PCP.RobustLTC.distanceToCode commonCode commonWord =
      PCP.RobustLTC.distanceToCode localCode localWord := by
  dsimp
  let D := PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  have hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
    dsimp [N, M, inputPoint, rX]
    exact shortQuerySlot_instance_repeat_to_common hXle
      inputPoint hinj direction pivot rX
  let edgeRule₀ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
    structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
  let edgeRule₁ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
    commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
  let e := shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX
  let proofLocal : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
    fun p => proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) p)
  let Cfin : Set (Fin N → Fin (2 ^ answerBits)) :=
    {view |
      shortQueryAccepts basis hh4 inputPoint hbits assignmentDegree constraintDegree
        degreeBound (structuredHNodes basis hXf) direction pivot edgeRule₀ edgeRule₁ rX
        (fun s => view (e s))}
  let baseView : shortQuerySlotOfRandom inputPoint direction pivot rX →
      Fin (2 ^ answerBits) :=
    fun q => proofLocal
      (shortQueryPositionOfRandom hlX inputPoint direction pivot
        (structuredHNodes basis hXf)
        (fun j => wrappedDeBruijnLayerSuccessor hlX j)
        (fun _ x => x)
        (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
          (by omega) j.1 x) rX q)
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
  let : Fintype (shortQuerySlotOfRandom inputPoint direction pivot rX) :=
    (inferInstance : Fintype (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) ⊕
        proximityQuerySlot direction pivot rX.lowLine inputPoint))
  let : DecidableEq (shortQuerySlotOfRandom inputPoint direction pivot rX) :=
    (inferInstance : DecidableEq (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) ⊕
        proximityQuerySlot direction pivot rX.lowLine inputPoint))
  have hN : 0 < N := by
    exact shortQuerySlotOfRandom_card_pos inputPoint hinj direction pivot rX
  have hQ : 0 < factorialQueryCount M := by
    dsimp [factorialQueryCount, M]
    exact Nat.factorial_pos _
  have ht : 0 < factorialQueryRepeat M N := by
    have hprod : 0 < N * factorialQueryRepeat M N := by
      rw [hRepeat]
      exact hQ
    exact Nat.pos_of_mul_pos_left hprod
  have hCfin : Cfin.Nonempty := by
    rcases shortQueryAccepts_nonempty basis hh4 inputPoint hbits assignmentDegree
      constraintDegree degreeBound (structuredHNodes basis hXf) direction pivot edgeRule₀ edgeRule₁ rX hcard with
      ⟨localView, hlocal, _⟩
    refine ⟨fun i => localView (e.symm i), ?_⟩
    simpa [Cfin, PCP.RobustLTC.MProduct.reindexWord] using hlocal
  have hpre :
      {view : shortQuerySlotOfRandom inputPoint direction pivot rX →
          Fin (2 ^ answerBits) |
        PCP.RobustLTC.MProduct.reindexWord e view ∈ Cfin} =
        {view : shortQuerySlotOfRandom inputPoint direction pivot rX →
          Fin (2 ^ answerBits) |
          shortQueryAccepts basis hh4 inputPoint hbits assignmentDegree constraintDegree
          degreeBound (structuredHNodes basis hXf) direction pivot edgeRule₀ edgeRule₁ rX view} := by
    ext view
    change
      shortQueryAccepts basis hh4 inputPoint hbits assignmentDegree constraintDegree
        degreeBound (structuredHNodes basis hXf) direction pivot edgeRule₀ edgeRule₁ rX
        (fun s => (PCP.RobustLTC.MProduct.reindexWord e view) (e s)) ↔
      shortQueryAccepts basis hh4 inputPoint hbits assignmentDegree constraintDegree
        degreeBound (structuredHNodes basis hXf) direction pivot edgeRule₀ edgeRule₁ rX view
    simp [PCP.RobustLTC.MProduct.reindexWord]
  have hdist := commonRepeated_distanceToCode_eq_local e hN ht hRepeat Cfin hCfin
    {view : shortQuerySlotOfRandom inputPoint direction pivot rX →
        Fin (2 ^ answerBits) |
      shortQueryAccepts basis hh4 inputPoint hbits assignmentDegree constraintDegree
        degreeBound (structuredHNodes basis hXf) direction pivot edgeRule₀ edgeRule₁ rX view}
    hpre baseView
  have hcode := commonTwoIndex_acceptingCode_eq_repeated
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot X R
  have hword := commonTwoIndex_queryWord_eq_repeatedLocal
    basis hBf hB X proof direction pivot R
  rw [hcode, hword]
  exact hdist

/-- The distance of the common verifier's view to its accepting code is the weighted sum of the
distances of the algebraic part and the proximity part of the instance's local view, each weighted
by its share of the query slots. -/
theorem commonTwoIndex_distanceToAccept_eq_weighted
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
    let hX := RouteDimension
      (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)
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
    let proofLocal : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
      fun p => proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) p)
    let commonCode : Set (Fin (factorialQueryCount M) → Fin (2 ^ answerBits)) :=
      {view |
        commonTwoIndexAccepts (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
          basis hh4 hBf hB X
          hGateCardCommon
          hbits direction pivot R view}
    let commonWord : Fin (factorialQueryCount M) → Fin (2 ^ answerBits) :=
      fun q => proof (commonTwoIndexQueryPosition basis hBf hB direction pivot X R q)
    let localWord : shortQuerySlotOfRandom inputPoint direction pivot rX →
        Fin (2 ^ answerBits) :=
      fun q => proofLocal
        (shortQueryPositionOfRandom hlX inputPoint direction pivot
          (structuredHNodes basis hXf)
          (fun j => wrappedDeBruijnLayerSuccessor hlX j)
          (fun _ x => x)
          (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
            (by omega) j.1 x) rX q)
    letI : Fintype (proximityQuerySlot direction pivot rX.lowLine inputPoint) :=
      shortProximityQueryFintype direction pivot rX.lowLine inputPoint hinj
    letI : DecidableEq (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2))) := shortAlgebraicQueryDecidableEq
    letI : DecidableEq (proximityQuerySlot direction pivot rX.lowLine inputPoint) :=
      shortProximityQueryDecidableEq direction pivot rX.lowLine inputPoint
    letI : Fintype (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) ⊕
      proximityQuerySlot direction pivot rX.lowLine inputPoint) := inferInstance
    letI : DecidableEq (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) ⊕
      proximityQuerySlot direction pivot rX.lowLine inputPoint) := inferInstance
    letI : Fintype (shortQuerySlotOfRandom inputPoint direction pivot rX) :=
      (inferInstance : Fintype (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) ⊕
          proximityQuerySlot direction pivot rX.lowLine inputPoint))
    letI : DecidableEq (shortQuerySlotOfRandom inputPoint direction pivot rX) :=
      (inferInstance : DecidableEq (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) ⊕
          proximityQuerySlot direction pivot rX.lowLine inputPoint))
    PCP.RobustLTC.distanceToCode commonCode commonWord =
      (Fintype.card (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2))) : ℝ) /
          (Fintype.card (algebraicQuerySlot F (5 * hX) 0
            (Fintype.card (Fin hX → ZMod 2)) ⊕
              proximityQuerySlot direction pivot rX.lowLine inputPoint) : ℝ) *
        PCP.RobustLTC.distanceToCode
          {view : algebraicQuerySlot F (5 * hX) 0
              (Fintype.card (Fin hX → ZMod 2)) → Fin (2 ^ answerBits) |
            algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree
              (structuredHNodes basis hXf) edgeRule₀ edgeRule₁ rX view}
          (fun q => localWord (Sum.inl q)) +
      (Fintype.card (proximityQuerySlot direction pivot rX.lowLine inputPoint) : ℝ) /
          (Fintype.card (algebraicQuerySlot F (5 * hX) 0
            (Fintype.card (Fin hX → ZMod 2)) ⊕
              proximityQuerySlot direction pivot rX.lowLine inputPoint) : ℝ) *
        PCP.RobustLTC.distanceToCode
          {view : proximityQuerySlot direction pivot rX.lowLine inputPoint →
              Fin (2 ^ answerBits) |
            structuredProximityAccepts basis hh4 inputPoint hbits degreeBound
              direction pivot rX.lowLine view}
          (fun q => localWord (Sum.inr q)) := by
  classical
  let D := PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let edgeRule₀ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
    structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
  let edgeRule₁ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
    commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
  let proofLocal : Fin (n + proofOracleLength F (5 * hX) 1) → Fin (2 ^ answerBits) :=
    fun p => proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) p)
  let localWord : shortQuerySlotOfRandom inputPoint direction pivot rX →
      Fin (2 ^ answerBits) :=
    fun q => proofLocal
      (shortQueryPositionOfRandom hlX inputPoint direction pivot
        (structuredHNodes basis hXf)
        (fun j => wrappedDeBruijnLayerSuccessor hlX j)
        (fun _ x => x)
        (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
          (by omega) j.1 x) rX q)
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
  let : Fintype (shortQuerySlotOfRandom inputPoint direction pivot rX) :=
    (inferInstance : Fintype (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) ⊕
        proximityQuerySlot direction pivot rX.lowLine inputPoint))
  let : DecidableEq (shortQuerySlotOfRandom inputPoint direction pivot rX) :=
    (inferInstance : DecidableEq (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) ⊕
        proximityQuerySlot direction pivot rX.lowLine inputPoint))
  let : Nonempty (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))) :=
    ⟨Sum.inl (Sum.inl (⟨0, hlX⟩, 0))⟩
  let : Nonempty (proximityQuerySlot direction pivot rX.lowLine inputPoint) :=
    ⟨Sum.inl 0⟩
  let haccepted :
      ∃ localView : (algebraicQuerySlot F (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2)) ⊕
        proximityQuerySlot direction pivot rX.lowLine inputPoint) →
          Fin (2 ^ answerBits),
        shortQueryAccepts basis hh4 inputPoint hbits assignmentDegree constraintDegree
          degreeBound (structuredHNodes basis hXf) direction pivot edgeRule₀ edgeRule₁ rX localView := by
    rcases shortQueryAccepts_nonempty basis hh4 inputPoint hbits assignmentDegree
        constraintDegree degreeBound (structuredHNodes basis hXf) direction pivot edgeRule₀ edgeRule₁ rX hcard with
      ⟨localView, hlocal, _⟩
    exact ⟨localView, hlocal⟩
  have hlocal :=
    commonTwoIndex_distanceToAccept_eq_local
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon
      hbits direction pivot hcard X proof R
  have hweighted :=
    @shortQueryDistanceToAccept_eq_weighted
      F Y inferInstance inferInstance inferInstance inferInstance inferInstance
      f (Fintype.card (Fin hX → ZMod 2)) n (5 * hX) 0 answerBits
      basis hh4 inputPoint hbits assignmentDegree constraintDegree degreeBound
      (structuredHNodes basis hXf) direction pivot edgeRule₀ edgeRule₁ rX
      inferInstance shortAlgebraicQueryDecidableEq
      (shortProximityQueryFintype direction pivot rX.lowLine inputPoint hinj)
      (shortProximityQueryDecidableEq direction pivot rX.lowLine inputPoint)
      inferInstance inferInstance localWord haccepted
  calc
    _ = _ := hlocal
    _ = _ := hweighted

theorem commonTwoIndex_distanceToAccept_avg_eq_weighted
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
    let commonDistance : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ :=
      fun R =>
        PCP.RobustLTC.distanceToCode
          {view : Fin (factorialQueryCount
              (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
                2 * Fintype.card F)) → Fin (2 ^ answerBits) |
            commonTwoIndexAccepts (assignmentDegree := assignmentDegree)
              (constraintDegree := constraintDegree) (degreeBound := degreeBound)
              basis hh4 hBf hB X
              hGateCardCommon
              hbits direction pivot R view}
          (fun q => proof (commonTwoIndexQueryPosition basis hBf hB direction pivot X R q))
    let weightedDistance : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot → ℝ := fun R =>
      let rX : AlgebraicTestRandom F Y (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2)) pivot :=
        projectAlgebraicTestRandom pivot hlX R
      let localWord : shortQuerySlotOfRandom inputPoint direction pivot rX →
          Fin (2 ^ answerBits) :=
        fun q => proofLocal
          (shortQueryPositionOfRandom hlX inputPoint direction pivot
            (structuredHNodes basis hXf)
            (fun j => wrappedDeBruijnLayerSuccessor hlX j)
            (fun _ x => x)
            (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
              (by omega) j.1 x) rX q)
      letI : Fintype (proximityQuerySlot direction pivot rX.lowLine inputPoint) :=
        shortProximityQueryFintype direction pivot rX.lowLine inputPoint hinj
      letI : DecidableEq (algebraicQuerySlot F (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2))) := shortAlgebraicQueryDecidableEq
      letI : DecidableEq (proximityQuerySlot direction pivot rX.lowLine inputPoint) :=
        shortProximityQueryDecidableEq direction pivot rX.lowLine inputPoint
      letI : Fintype (algebraicQuerySlot F (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2)) ⊕
        proximityQuerySlot direction pivot rX.lowLine inputPoint) := inferInstance
      letI : DecidableEq (algebraicQuerySlot F (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2)) ⊕
        proximityQuerySlot direction pivot rX.lowLine inputPoint) := inferInstance
      (Fintype.card (algebraicQuerySlot F (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2))) : ℝ) /
          (Fintype.card (algebraicQuerySlot F (5 * hX) 0
            (Fintype.card (Fin hX → ZMod 2)) ⊕
              proximityQuerySlot direction pivot rX.lowLine inputPoint) : ℝ) *
        PCP.RobustLTC.distanceToCode
          {view : algebraicQuerySlot F (5 * hX) 0
              (Fintype.card (Fin hX → ZMod 2)) → Fin (2 ^ answerBits) |
            algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree
              (structuredHNodes basis hXf) edgeRule₀ edgeRule₁ rX view}
          (fun q => localWord (Sum.inl q)) +
      (Fintype.card (proximityQuerySlot direction pivot rX.lowLine inputPoint) : ℝ) /
          (Fintype.card (algebraicQuerySlot F (5 * hX) 0
            (Fintype.card (Fin hX → ZMod 2)) ⊕
              proximityQuerySlot direction pivot rX.lowLine inputPoint) : ℝ) *
        PCP.RobustLTC.distanceToCode
          {view : proximityQuerySlot direction pivot rX.lowLine inputPoint →
              Fin (2 ^ answerBits) |
            structuredProximityAccepts basis hh4 inputPoint hbits degreeBound
              direction pivot rX.lowLine view}
          (fun q => localWord (Sum.inr q))
    Probability.avg commonDistance = Probability.avg weightedDistance := by
  dsimp
  apply Probability.avg_eq_of_const
  intro R
  exact commonTwoIndex_distanceToAccept_eq_weighted
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    hcard X proof R

theorem commonTwoIndex_mixedAcceptingCode_nonempty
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
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :
    ∃ view : Fin (factorialQueryCount
        (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
          2 * Fintype.card F)) → MixedQueryAnswer answerBits,
      let V := symbolQueryLift
        (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
          basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
      V.acceptLocal X R view ∧ V.queryCompatible X R view := by
  let D := PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  have hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
    dsimp [N, M, inputPoint, rX]
    exact shortQuerySlot_instance_repeat_to_common hXle
      inputPoint hinj direction pivot rX
  let slotEquiv := commonTwoIndexSlotEquiv basis hBf hB direction pivot X R
  let edgeRule₀ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
    structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4
  let edgeRule₁ : (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F :=
    commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon
  rcases shortQueryAccepts_nonempty basis hh4 inputPoint hbits assignmentDegree
      constraintDegree degreeBound (structuredHNodes basis hXf) direction pivot edgeRule₀ edgeRule₁ rX hcard with
    ⟨localView, hlocal, hzero⟩
  let commonView : Fin N → Fin (2 ^ answerBits) :=
    fun s => localView (slotEquiv.symm s)
  let qIndex : Fin (factorialQueryCount M) → Fin N :=
    fun q => (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1
  let qLocal : Fin (factorialQueryCount M) →
      shortQuerySlotOfRandom inputPoint direction pivot rX :=
    fun q => slotEquiv.symm (qIndex q)
  have hslotEquiv :
      slotEquiv =
        shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX := by
    dsimp [slotEquiv, commonTwoIndexSlotEquiv, inputPoint, hinj, hXf, rX]
  let mixedView : Fin (factorialQueryCount M) → MixedQueryAnswer answerBits :=
    fun q =>
      match qLocal q with
      | Sum.inl s => Sum.inr (symbolBits (localView (Sum.inl s)))
      | Sum.inr (Sum.inl t) =>
          Sum.inr (symbolBits (localView (Sum.inr (Sum.inl t))))
      | Sum.inr (Sum.inr i) => Sum.inl false
  have hdecode (q : Fin (factorialQueryCount M)) :
      mixedSymbolAnswer hbits (mixedView q) =
        commonRepeatedView hRepeat commonView q := by
    change mixedSymbolAnswer hbits
        (match qLocal q with
        | Sum.inl s => Sum.inr (symbolBits (localView (Sum.inl s)))
        | Sum.inr (Sum.inl t) =>
            Sum.inr (symbolBits (localView (Sum.inr (Sum.inl t))))
        | Sum.inr (Sum.inr i) => Sum.inl false) =
      localView (qLocal q)
    cases hq : qLocal q with
    | inl s =>
        change Fin.ofBits (symbolBits (localView (Sum.inl s))) = localView (Sum.inl s)
        exact ofBits_symbolBits _
    | inr q' =>
        cases ht : q' with
        | inl t =>
            change Fin.ofBits (symbolBits (localView (Sum.inr (Sum.inl t)))) =
              localView (Sum.inr (Sum.inl t))
            exact ofBits_symbolBits _
        | inr i =>
            have hi := hzero i
            change Fin.castLE hbits 0 = localView (Sum.inr (Sum.inr i))
            rw [hi]
            simp [binarySymbolEncode]
  have hquery (q : Fin (factorialQueryCount M)) :
      commonTwoIndexQueryPosition basis hBf hB direction pivot X R q =
        Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
          (shortQueryPositionOfRandom hlX inputPoint direction pivot
            (structuredHNodes basis hXf)
            (fun j => wrappedDeBruijnLayerSuccessor hlX j)
            (fun _ x => x)
            (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
              (by omega) j.1 x)
            rX (qLocal q)) := by
    simpa [D, hX, hXle, hXf, hlX, rX, inputPoint, hinj, N, M, hRepeat,
      slotEquiv, hslotEquiv, qIndex, qLocal, commonTwoIndexQuerySlot] using
      (commonTwoIndexQueryPosition_eq_local basis hBf hB direction pivot X R q)
  have hcompat (q : Fin (factorialQueryCount M)) :
      mixedAnswerCompatible
        (symbolQueryTarget
          (commonTwoIndexQueryPosition basis hBf hB direction pivot X R q))
        (mixedView q) := by
    rw [hquery]
    let pView : proximityQuerySlot direction pivot rX.lowLine inputPoint →
        Fin (2 ^ answerBits) := fun s => localView (Sum.inr s)
    have hclass (q₀ : shortQuerySlotOfRandom inputPoint direction pivot rX) :=
      shortQueryPosition_mixedAnswerCompatible
        (proofLen' := proofOracleLength F (5 * B) 1)
        (assignmentPoint := inputPoint)
        (hl := hlX) (direction := direction) (pivot := pivot)
        (nodes := structuredHNodes basis hXf)
        (nextLayer := fun j => wrappedDeBruijnLayerSuccessor hlX j)
        (gamma₀ := fun _ x => x)
        (gamma₁ := fun j x => structuredNeighborOneAt basis hXf
          (Nat.succ_pos 0) (by omega) j.1 x)
        (r := rX)
        (hlen := inputPadded_proofOracleLength_le_common X hXle)
        (q := q₀)
        (aView := fun s => localView (Sum.inl s))
        (pView := pView)
    cases hq : qLocal q with
    | inl s =>
        simpa [mixedView, hq, pView] using hclass (Sum.inl s)
    | inr s =>
        cases ht : s with
        | inl t =>
            simpa [mixedView, hq, ht, pView] using
              hclass (Sum.inr (Sum.inl t))
        | inr i =>
            simpa [mixedView, hq, ht, pView] using
              hclass (Sum.inr (Sum.inr i))
  refine ⟨mixedView, ?_, ?_⟩
  · change
      (∀ q, mixedAnswerCompatible
        (symbolQueryTarget
          (commonTwoIndexQueryPosition basis hBf hB direction pivot X R q))
        (mixedView q)) ∧
        commonTwoIndexAccepts (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
          basis hh4 hBf hB X
        hGateCardCommon
          hbits direction pivot R
          (fun q => mixedSymbolAnswer hbits (mixedView q))
    constructor
    · intro q
      exact hcompat q
    · unfold commonTwoIndexAccepts
      refine ⟨commonView, ?_, ?_⟩
      · simpa [commonView, slotEquiv, commonTwoIndexSlotEquiv,
          inputPoint, hXf, hlX, rX, edgeRule₀, edgeRule₁, D, hX] using hlocal
      · intro q
        exact hdecode q
  · unfold MixedQueryPCPVerifier.queryCompatible
    dsimp only [symbolQueryLift, commonTwoIndexQueryVerifier]
    intro q
    have hc := hcompat q
    cases htarget : symbolQueryTarget
        (commonTwoIndexQueryPosition basis hBf hB direction pivot X R q) with
    | inl k =>
        cases hv : mixedView q with
        | inl b => exact ⟨b, rfl⟩
        | inr bits => simp [mixedAnswerCompatible, htarget, hv] at hc
    | inr k =>
        cases hv : mixedView q with
        | inl b => simp [mixedAnswerCompatible, htarget, hv] at hc
        | inr bits => exact ⟨bits, rfl⟩

/-- The average distance to acceptance of the field verifier on the proof formed by the input bits
`y` and the proof blocks `π` is at most the average local distance of its symbol lift, a mixed
Boolean/symbol verifier. -/
theorem commonTwoIndex_mixedDistance_avg_ge_homogeneous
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
    (y : Fin n → Bool)
    (π : Fin (proofOracleLength F (5 * B) 1) → Fin answerBits → Bool) :
    let V := commonTwoIndexQueryVerifier
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    Probability.avg (fun R =>
      distanceToCode
        {w | V.acceptLocal X R w}
        (V.localView X
          (Fin.append (fun i => boolSymbol hbits (y i))
            (fun i => Fin.ofBits (π i))) R)) ≤
      Probability.avg (fun R =>
        MixedQueryPCPVerifier.localDistToAccept
          (symbolQueryLift V hbits) X
          ((symbolQueryLift V hbits).localView X y π R) R) := by
  dsimp
  let V := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  apply Probability.avg_le_avg
  intro R
  have hC := commonTwoIndex_mixedAcceptingCode_nonempty
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    hcard X R
  have hC' : Set.Nonempty
      {w : Fin (factorialQueryCount
        (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) + 2 * Fintype.card F)) →
        MixedQueryAnswer answerBits |
        (symbolQueryLift V hbits).acceptLocal X R w} := by
    rcases hC with ⟨view, hview⟩
    exact ⟨view, hview.1⟩
  have hCconj : Set.Nonempty
      {w : Fin (factorialQueryCount
        (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) + 2 * Fintype.card F)) →
        MixedQueryAnswer answerBits |
        (symbolQueryLift V hbits).acceptLocal X R w ∧
          (symbolQueryLift V hbits).queryCompatible X R w} := by
    rcases hC with ⟨view, hview⟩
    exact ⟨view, hview⟩
  -- `symbolQueryLift_localDistToAccept_ge` bounds the distance to the plain accepting set
  -- `{w | acceptLocal}`; `localDistToAccept` measures distance to the smaller compatible set, so
  -- the two are reconciled by monotonicity in the code.
  refine (symbolQueryLift_localDistToAccept_ge V hbits X y π R hC').trans ?_
  refine distanceToCode_mono_of_subset ?_ hCconj _
  intro w hw
  exact hw.1

/-- The binary local distance of the binary common verifier is, on average, at least the Spielman
robustness factor times the average distance to acceptance of the field verifier on the decoded
proof. -/
theorem commonTwoIndex_binaryLocalDistance_avg_ge_factor
    {n B f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (hA : 0 < answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2) :
    let V := commonTwoIndexQueryVerifier
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    let MV := symbolQueryLift V hbits
    let y := binaryExtractInput z
    let π := binaryDecodedProofNearest z
    let proofDecoded := Fin.append
      (fun i => boolSymbol hbits (y i))
      (fun i => Fin.ofBits (π i))
    spielmanRobustFactor answerBits *
        Probability.avg (fun R =>
          PCP.RobustLTC.distanceToCode
            {w | V.acceptLocal X R w}
            (V.localView X proofDecoded R)) ≤
      Probability.avg (fun R => binaryLocalDistToAccept MV hA X z R) := by
  dsimp
  let V := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let MV := symbolQueryLift V hbits
  let y := binaryExtractInput z
  let π := binaryDecodedProofNearest z
  let proofDecoded := Fin.append
    (fun i => boolSymbol hbits (y i))
    (fun i => Fin.ofBits (π i))
  have hQ : 0 < factorialQueryCount
      (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
        2 * Fintype.card F) := by
    dsimp [factorialQueryCount]
    exact Nat.factorial_pos _
  have hmix := commonTwoIndex_mixedDistance_avg_ge_homogeneous
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    hcard X y π
  have hpoint : ∀ R,
      spielmanRobustFactor answerBits *
          MixedQueryPCPVerifier.localDistToAccept MV X
            (MV.localView X y π R) R ≤
        binaryLocalDistToAccept MV hA X z R := by
    intro R
    dsimp [y, π]
    rw [← binaryDecodedLocalViewNearest_eq_localView_extracted MV hA X z R]
    exact binaryLocalDistToAccept_ge_factor_mul_mixed MV hA hQ X z R
  calc
    spielmanRobustFactor answerBits *
        Probability.avg (fun R =>
          PCP.RobustLTC.distanceToCode
            {w | V.acceptLocal X R w}
            (V.localView X proofDecoded R)) ≤
        spielmanRobustFactor answerBits *
          Probability.avg (fun R =>
            MixedQueryPCPVerifier.localDistToAccept MV
              X (MV.localView X y π R) R) := by
      apply mul_le_mul_of_nonneg_left
      · simpa [MV, V, y, π, proofDecoded, Function.comp_def] using hmix
      · exact spielmanRobustFactor_nonneg
    _ = Probability.avg (fun R =>
          spielmanRobustFactor answerBits *
            MixedQueryPCPVerifier.localDistToAccept MV
              X (MV.localView X y π R) R) := by
      rw [Probability.avg_mul_left]
    _ ≤ Probability.avg (fun R => binaryLocalDistToAccept MV hA X z R) :=
      Probability.avg_le_avg hpoint

end

end
end PCP.BGHSV04
