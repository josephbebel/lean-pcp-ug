import PCP.BGHSV04.Binary.MixedDistance
import PCP.BGHSV04.Common.UniformCarrier
import PCP.BGHSV04.Binary.WeightedQuery
import PCP.BGHSV04.Binary.ExactWeightedQuery

/-!
# Query-carrier projection of the common two-index verifier

The common two-index verifier `commonTwoIndexQueryVerifier` repeats each local query of the
instance's short query slot `shortQuerySlotOfRandom` a factorial number of times, so that all
instances of a given size have the same query count.  This file classifies its queries into
proof queries (algebraic and line slots) and input queries (proximity input slots), counts the
proof and input carriers of the repeat-weighted verifier
(`commonTwoIndex_weightedProofCarrier_card`, `commonTwoIndex_weightedInputCarrier_card`), and expresses the weighted proof and input relative
distances as relative distances on the local slot
(`commonTwoIndex_weightedProofRelativeDistance_eq_local_repeated`,
`commonTwoIndex_weightedInputRelativeDistance_eq_local_repeated`), in the form used by the
weighted §8.3 construction.
-/

namespace PCP.BGHSV04.TwoIndex
namespace FanoutCircuit

open Classical
open PCP.MRLowDegree
open PCP.BGHSV04
open PCP.RobustLTC
open FanoutPadding
open FanoutRoute

noncomputable section

/-- A mixed query target is a proof query (it lands in the proof oracle). -/
def mixedQueryTargetIsProof {K proofLen : ℕ} (q : MixedQueryTarget K proofLen) : Prop :=
  match q with
  | Sum.inl _ => False
  | Sum.inr _ => True

/-- A mixed query target is an input query (it lands in the input oracle). -/
def mixedQueryTargetIsInput {K proofLen : ℕ} (q : MixedQueryTarget K proofLen) : Prop :=
  match q with
  | Sum.inl _ => True
  | Sum.inr _ => False

/-- A local query slot `A ⊕ (F ⊕ I)` is a proof query: it lies in the algebraic part `A` or the
field part `F`. -/
def localProofTag {A F I : Type*} (s : A ⊕ (F ⊕ I)) : Prop :=
  match s with
  | Sum.inl _ => True
  | Sum.inr t =>
      match t with
      | Sum.inl _ => True
      | Sum.inr _ => False

/-- A local query slot `A ⊕ (F ⊕ I)` is an input query: it lies in the input part `I`. -/
def localInputTag {A F I : Type*} (s : A ⊕ (F ⊕ I)) : Prop :=
  match s with
  | Sum.inl _ => False
  | Sum.inr t =>
      match t with
      | Sum.inl _ => False
      | Sum.inr _ => True

/-- The local short query slot read by query `q` of the common two-index verifier on randomness
`R`: `q` is split into a slot index and a repetition index, and the slot index is read in
`shortQuerySlotOfRandom` for the projected randomness. -/
noncomputable def commonTwoIndexLocalQuery
    {n B f : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (R : PCP.BGHSV04.AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (q : Fin (factorialQueryCount
      (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) + 2 * Fintype.card F))) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let rX : PCP.BGHSV04.AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot :=
      projectAlgebraicTestRandom pivot hlX R
    let inputPoint : Fin n → (Fin 1 → F) :=
      commonTwoIndexInputPoint basis hBf hB X
    let hinj : Function.Injective inputPoint :=
      commonTwoIndexInputPoint_injective basis hBf hB X
    let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
    let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
      2 * Fintype.card F
    let _hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
      dsimp [N, M, inputPoint, rX]
      exact shortQuerySlot_instance_repeat_to_common hXle
        inputPoint hinj direction pivot rX
    shortQuerySlotOfRandom inputPoint direction pivot rX := by
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : PCP.BGHSV04.AlgebraicTestRandom F Y (5 * hX) 0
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
  exact (shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX).symm
    ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1)

theorem commonTwoIndex_queryTarget_isProof_iff
    {n B f : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (R : PCP.BGHSV04.AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (q : Fin (factorialQueryCount
      (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) + 2 * Fintype.card F))) :
    mixedQueryTargetIsProof
        (PCP.BGHSV04.symbolQueryTarget
          (commonTwoIndexQueryPosition basis hBf hB direction pivot X R q)) ↔
      localProofTag (commonTwoIndexQuerySlot basis hBf hB direction pivot X R q) := by
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : PCP.BGHSV04.AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let qLocal := commonTwoIndexQuerySlot basis hBf hB direction pivot X R q
  have htail : proofOracleLength F (5 * hX) 1 ≤ proofOracleLength F (5 * B) 1 := by
    exact proofOracleLength_one_mono (Nat.mul_le_mul_left 5 hXle)
  have hnatAdd (i : Fin (proofOracleLength F (5 * hX) 1)) :
      Fin.castLE (inputPadded_proofOracleLength_le_common X
        (commonTwoIndexRouteDimension_le X hB))
          (Fin.natAdd n i) =
        Fin.natAdd n (Fin.castLE htail i) := by
    apply Fin.ext
    simp
  cases hq : qLocal with
  | inl q =>
      simp [mixedQueryTargetIsProof, localProofTag, commonTwoIndexQueryPosition, qLocal, hq,
        shortQueryPositionOfRandom, algebraicTestQueryPosition, symbolQueryTarget, hnatAdd]
  | inr q =>
      cases q with
      | inl t =>
          simp [mixedQueryTargetIsProof, localProofTag, commonTwoIndexQueryPosition, qLocal, hq,
            shortQueryPositionOfRandom, proximityQueryPosition, symbolQueryTarget, hnatAdd]
      | inr t =>
          have hinput :
              Fin.castLE (inputPadded_proofOracleLength_le_common X
                (commonTwoIndexRouteDimension_le X hB))
                  (Fin.castAdd (proofOracleLength F
                    (5 * RouteDimension
                      (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) t.1) =
                Fin.castAdd (proofOracleLength F (5 * B) 1) t.1 :=
            by
              apply Fin.ext
              simp
          simp [mixedQueryTargetIsProof, localProofTag, commonTwoIndexQueryPosition, qLocal, hq,
            shortQueryPositionOfRandom, proximityQueryPosition, symbolQueryTarget, hinput]

theorem commonTwoIndex_queryTarget_isInput_iff
    {n B f : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (R : PCP.BGHSV04.AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (q : Fin (factorialQueryCount
      (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) + 2 * Fintype.card F))) :
    mixedQueryTargetIsInput
        (PCP.BGHSV04.symbolQueryTarget
          (commonTwoIndexQueryPosition basis hBf hB direction pivot X R q)) ↔
      localInputTag (commonTwoIndexQuerySlot basis hBf hB direction pivot X R q) := by
  have hproof := commonTwoIndex_queryTarget_isProof_iff basis hBf hB direction pivot X R q
  have htarget :
      mixedQueryTargetIsInput
          (PCP.BGHSV04.symbolQueryTarget
            (commonTwoIndexQueryPosition basis hBf hB direction pivot X R q)) ↔
        ¬ mixedQueryTargetIsProof
          (PCP.BGHSV04.symbolQueryTarget
            (commonTwoIndexQueryPosition basis hBf hB direction pivot X R q)) := by
    cases hq : PCP.BGHSV04.symbolQueryTarget
        (commonTwoIndexQueryPosition basis hBf hB direction pivot X R q) <;>
      simp [mixedQueryTargetIsInput, mixedQueryTargetIsProof]
  have hlocal :
      (¬ localProofTag (commonTwoIndexQuerySlot basis hBf hB direction pivot X R q)) ↔
        localInputTag (commonTwoIndexQuerySlot basis hBf hB direction pivot X R q) := by
    cases hq : commonTwoIndexQuerySlot basis hBf hB direction pivot X R q with
    | inl a =>
        simp [localProofTag, localInputTag]
    | inr s =>
        cases hs : s with
        | inl f =>
            simp [localProofTag, localInputTag]
        | inr i =>
            simp [localProofTag, localInputTag]
  exact htarget.trans ((not_congr hproof).trans hlocal)

theorem localProofTag_card
    {A F I : Type*} [Fintype A] [Fintype F] :
    Nat.card {s : A ⊕ (F ⊕ I) // localProofTag s} =
      Fintype.card A + Fintype.card F := by
  classical
  let e : A ⊕ F ≃ {s : A ⊕ (F ⊕ I) // localProofTag s} :=
    { toFun := fun x =>
        match x with
        | Sum.inl a => ⟨Sum.inl a, by simp [localProofTag]⟩
        | Sum.inr f => ⟨Sum.inr (Sum.inl f), by simp [localProofTag]⟩
      invFun := fun ⟨s, hs⟩ =>
        match s with
        | Sum.inl a => Sum.inl a
        | Sum.inr t =>
            match t with
            | Sum.inl f => Sum.inr f
            | Sum.inr i => by
                exfalso
                exact hs
      left_inv := by
        intro x
        cases x <;> rfl
      right_inv := by
        intro s
        rcases s with ⟨s, hs⟩
        cases s with
        | inl a => rfl
        | inr t =>
            cases t with
            | inl f => rfl
            | inr i => exact False.elim hs }
  calc
    _ = Nat.card (A ⊕ F) := (Nat.card_congr e).symm
    _ = Nat.card A + Nat.card F := Nat.card_sum
    _ = Fintype.card A + Fintype.card F := by
      simp only [Nat.card_eq_fintype_card]

theorem localInputTag_card
    {A F I : Type*} :
    Nat.card {s : A ⊕ (F ⊕ I) // localInputTag s} = Nat.card I := by
  classical
  let e : I ≃ {s : A ⊕ (F ⊕ I) // localInputTag s} :=
    { toFun := fun i => ⟨Sum.inr (Sum.inr i), by simp [localInputTag]⟩
      invFun := fun ⟨s, hs⟩ =>
        match s with
        | Sum.inl a => by
            exfalso
            exact hs
        | Sum.inr t =>
            match t with
            | Sum.inl f => by
                exfalso
                exact hs
            | Sum.inr i => i
      left_inv := by
        intro i
        rfl
      right_inv := by
        intro s
        rcases s with ⟨s, hs⟩
        cases s with
        | inl a => exact False.elim hs
        | inr t =>
            cases t with
            | inl f => exact False.elim hs
            | inr i => rfl }
  exact (Nat.card_congr e).symm

theorem localProofTag_reindexed_card
    {A F I N : Type*} [Fintype A] [Fintype F] [Fintype I] [Fintype N]
    (e : A ⊕ (F ⊕ I) ≃ N) :
    (Finset.univ.filter (fun i : N => localProofTag (e.symm i))).card =
      Fintype.card A + Fintype.card F := by
  classical
  let esub : {s : A ⊕ (F ⊕ I) // localProofTag s} ≃
      {i : N // localProofTag (e.symm i)} :=
    { toFun := fun s => ⟨e s, by simpa using s.property⟩
      invFun := fun i => ⟨e.symm i, by simpa using i.property⟩
      left_inv := by
        intro s
        simp
      right_inv := by
        intro i
        simp }
  calc
    (Finset.univ.filter (fun i : N => localProofTag (e.symm i))).card =
        Fintype.card {i : N // localProofTag (e.symm i)} :=
      (Fintype.card_subtype (fun i : N => localProofTag (e.symm i))).symm
    _ = Fintype.card {s : A ⊕ (F ⊕ I) // localProofTag s} :=
      Fintype.card_congr esub.symm
    _ = Nat.card {s : A ⊕ (F ⊕ I) // localProofTag s} :=
      (Nat.card_eq_fintype_card).symm
    _ = Fintype.card A + Fintype.card F := localProofTag_card

/-- The inclusion of the proof part `A ⊕ F` into the local query slot `A ⊕ (F ⊕ I)`. -/
def localProofCarrierEmbedding {A F I : Type*} : A ⊕ F → A ⊕ (F ⊕ I)
  | Sum.inl a => Sum.inl a
  | Sum.inr f => Sum.inr (Sum.inl f)

theorem localProofMismatch_ge_inv_card_of_invalid
    {A J I D : Type*} [Fintype A] [Fintype J] [Fintype I] [Fintype D]
    {N answerBits : ℕ}
    (e : A ⊕ (J ⊕ I) ≃ Fin N)
    (source candidate : Fin N → Fin (2 ^ answerBits))
    (candidateDecode :
      ∀ q : A ⊕ J, ∃ z : D,
        fieldSymbolDecode (F := D)
          (candidate (e (localProofCarrierEmbedding q))) = some z)
    (q : A ⊕ J)
    (hbad : fieldSymbolDecode (F := D)
      (source (e (localProofCarrierEmbedding q))) = none) :
    1 / (Finset.univ.filter
      (fun i : Fin N => localProofTag (e.symm i))).card ≤
      ((Finset.univ.filter
        (fun i : Fin N =>
          localProofTag (e.symm i) ∧ source i ≠ candidate i)).card : ℝ) /
        (Finset.univ.filter
          (fun i : Fin N => localProofTag (e.symm i))).card := by
  classical
  let P : Fin N → Prop := fun i => localProofTag (e.symm i)
  let Q : Fin N → Prop := fun i => localProofTag (e.symm i) ∧ source i ≠ candidate i
  have hden : 0 < (Finset.univ.filter P).card := by
    let i : Fin N := e (localProofCarrierEmbedding q)
    apply Finset.card_pos.mpr
    refine ⟨i, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases q <;> simp [P, i, localProofCarrierEmbedding, localProofTag]
  have hneq : source (e (localProofCarrierEmbedding q)) ≠
      candidate (e (localProofCarrierEmbedding q)) := by
    intro heq
    obtain ⟨z, hz⟩ := candidateDecode q
    rw [← heq, hbad] at hz
    cases hz
  have hnum : 1 ≤ (Finset.univ.filter Q).card := by
    apply Finset.card_pos.mpr
    let i : Fin N := e (localProofCarrierEmbedding q)
    refine ⟨i, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, hneq⟩
    change P i
    cases q <;> simp [P, i, localProofCarrierEmbedding, localProofTag]
  have hdenR : (0 : ℝ) < (Finset.univ.filter P).card := by
    exact_mod_cast hden
  rw [div_le_div_iff_of_pos_right hdenR]
  exact_mod_cast hnum

theorem localProofMismatch_invalid_or_valid
    {A F I : Type*} [Fintype A] [Fintype F] [Fintype I]
    {N answerBits : ℕ}
    (e : A ⊕ (F ⊕ I) ≃ Fin N)
    (source candidate : Fin N → Fin (2 ^ answerBits))
    (candidateDecode :
      ∀ q : A ⊕ F, ∃ z : F,
        fieldSymbolDecode (F := F)
          (candidate (e (localProofCarrierEmbedding q))) = some z) :
    (∃ q : A ⊕ F,
        fieldSymbolDecode (F := F)
            (source (e (localProofCarrierEmbedding q))) = none ∧
          1 / (Finset.univ.filter
            (fun i : Fin N => localProofTag (e.symm i))).card ≤
            ((Finset.univ.filter
              (fun i : Fin N =>
                localProofTag (e.symm i) ∧ source i ≠ candidate i)).card : ℝ) /
              (Finset.univ.filter
                (fun i : Fin N => localProofTag (e.symm i))).card) ∨
      (∀ q : A ⊕ F, ∃ z : F,
        fieldSymbolDecode (F := F)
          (source (e (localProofCarrierEmbedding q))) = some z) := by
  classical
  by_cases hvalid : ∀ q : A ⊕ F, ∃ z : F,
      fieldSymbolDecode (F := F)
        (source (e (localProofCarrierEmbedding q))) = some z
  · exact Or.inr hvalid
  · left
    obtain ⟨q, hq⟩ := Classical.not_forall.mp hvalid
    have hnone : fieldSymbolDecode (F := F)
        (source (e (localProofCarrierEmbedding q))) = none := by
      cases hd : fieldSymbolDecode (F := F)
          (source (e (localProofCarrierEmbedding q))) with
      | none => rfl
      | some z => exact (hq ⟨z, hd⟩).elim
    exact ⟨q, hnone,
      localProofMismatch_ge_inv_card_of_invalid e source candidate candidateDecode q hnone⟩

theorem shortQueryAccepts_localProofCarrierDecode
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f H K l n answerBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin H → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n H pivot)
    (view : shortQuerySlotOfRandom assignmentPoint direction pivot r →
      Fin (2 ^ answerBits))
    (hview : shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree
      constraintDegree degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view) :
    ∀ q : algebraicQuerySlot F l n H ⊕ F, ∃ z : F,
      fieldSymbolDecode (F := F)
        (view (localProofCarrierEmbedding
          (A := algebraicQuerySlot F l n H) (F := F)
          (I := proximityInputSlot (F := F) (Y := Y) (K := K) (n := n)
            direction pivot r.lowLine assignmentPoint) q)) = some z := by
  rcases hview with ⟨halg, hprox⟩
  rcases halg with ⟨fieldView, hdecode, _⟩
  rcases hprox with ⟨p, _, hproximityDecode, _⟩
  intro q
  cases q with
  | inl q =>
      refine ⟨fieldView q, ?_⟩
      change fieldSymbolDecode (view (Sum.inl q)) = some (fieldView q)
      exact hdecode q
  | inr q =>
      refine ⟨p.eval q, ?_⟩
      change fieldSymbolDecode (view (Sum.inr (Sum.inl q))) = some (p.eval q)
      exact hproximityDecode q

theorem shortQueryAccepts_localProximityInputReadback
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f H K l n answerBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin H → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n H pivot)
    (view : shortQuerySlotOfRandom assignmentPoint direction pivot r →
      Fin (2 ^ answerBits))
    (hview : shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree
      constraintDegree degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view) :
    ∃ p : Polynomial F,
      ∀ (i : proximityInputSlot direction pivot r.lowLine assignmentPoint) (t : F),
        assignmentPoint i.1 = canonicalLinePoint direction pivot r.lowLine t →
          ∃ b : Fin 2,
            structuredBasisCoordinateValue basis ⟨2, by omega⟩ (p.eval t) =
                binaryFieldValue b ∧
              view (Sum.inr (Sum.inr i)) = binarySymbolEncode hbits b := by
  rcases hview with ⟨_, hprox⟩
  rcases hprox with ⟨p, _, _, hinput⟩
  exact ⟨p, hinput⟩

theorem localProofMismatch_ge_half_of_fieldDistance
    {A I : Type*} {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype A] [Fintype I]
    {answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (source candidate : A ⊕ (F ⊕ I) → Fin (2 ^ answerBits))
    (actual : F → F)
    (p : Polynomial F)
    (hsource : ∀ t : F,
      fieldSymbolDecode (F := F) (source (Sum.inr (Sum.inl t))) = some (actual t))
    (hcandidate : ∀ t : F,
      fieldSymbolDecode (F := F) (candidate (Sum.inr (Sum.inl t))) = some (p.eval t))
    (hfield : (1 / 2 : ℝ) ≤ relativeDistance actual (fun t : F => p.eval t)) :
    (Fintype.card F : ℝ) /
        (Fintype.card A + Fintype.card F : ℕ) * (1 / 2 : ℝ) ≤
      ((Finset.univ.filter (fun s : A ⊕ (F ⊕ I) =>
        localProofTag s ∧ source s ≠ candidate s)).card : ℝ) /
        (Finset.univ.filter (fun s : A ⊕ (F ⊕ I) => localProofTag s)).card := by
  classical
  let e : F ↪ A ⊕ (F ⊕ I) :=
    ⟨fun t => Sum.inr (Sum.inl t), by
      intro x y hxy
      exact Sum.inl_injective (Sum.inr_injective hxy)⟩
  let mismatch : Finset (A ⊕ (F ⊕ I)) := Finset.univ.filter (fun s =>
    localProofTag s ∧ source s ≠ candidate s)
  have hsubset :
      (Finset.univ.filter (fun t : F => actual t ≠ p.eval t)).map e ⊆ mismatch := by
    intro s hs
    rcases Finset.mem_map.mp hs with ⟨t, ht, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    constructor
    · change localProofTag (Sum.inr (Sum.inl t))
      simp [localProofTag]
    · intro heq
      apply (Finset.mem_filter.mp ht).2
      apply (fieldSymbolEncode_injective hcard)
      calc
        fieldSymbolEncode hcard (actual t) = source (Sum.inr (Sum.inl t)) :=
          fieldSymbolEncode_decode_of_some hcard (hsource t)
        _ = candidate (Sum.inr (Sum.inl t)) := heq
        _ = fieldSymbolEncode hcard (p.eval t) :=
          (fieldSymbolEncode_decode_of_some hcard (hcandidate t)).symm
  have hham : hammingDistance actual (fun t : F => p.eval t) ≤ mismatch.card := by
    have hcard' := Finset.card_le_card hsubset
    simpa [hammingDistance, mismatch, e] using hcard'
  have htagCard :
      (Finset.univ.filter (fun s : A ⊕ (F ⊕ I) => localProofTag s)).card =
        Fintype.card A + Fintype.card F := by
    calc
      (Finset.univ.filter (fun s : A ⊕ (F ⊕ I) => localProofTag s)).card =
          Fintype.card {s : A ⊕ (F ⊕ I) // localProofTag s} :=
        (Fintype.card_subtype localProofTag).symm
      _ = Nat.card {s : A ⊕ (F ⊕ I) // localProofTag s} :=
        (Nat.card_eq_fintype_card).symm
      _ = Fintype.card A + Fintype.card F := localProofTag_card
  have htagPos :
      0 < (Finset.univ.filter (fun s : A ⊕ (F ⊕ I) => localProofTag s)).card := by
    rw [htagCard]
    exact Nat.add_pos_right _ Fintype.card_pos
  have hdenNat : 0 < Fintype.card A + Fintype.card F := by
    rw [← htagCard]
    exact htagPos
  have hdenPos : (0 : ℝ) < (Fintype.card A + Fintype.card F : ℕ) := by
    exact_mod_cast hdenNat
  have hcardFPos : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hratioNonneg :
      0 ≤ (Fintype.card F : ℝ) / (Fintype.card A + Fintype.card F : ℕ) := by
    positivity
  have hhamBound :
      ((hammingDistance actual (fun t : F => p.eval t) : ℝ) /
        (Fintype.card A + Fintype.card F : ℕ)) ≤
        (mismatch.card : ℝ) /
          (Fintype.card A + Fintype.card F : ℕ) := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast hham) (le_of_lt hdenPos)
  calc
    (Fintype.card F : ℝ) /
          (Fintype.card A + Fintype.card F : ℕ) * (1 / 2 : ℝ) ≤
        (Fintype.card F : ℝ) /
          (Fintype.card A + Fintype.card F : ℕ) *
            relativeDistance actual (fun t : F => p.eval t) :=
      mul_le_mul_of_nonneg_left hfield hratioNonneg
    _ = (hammingDistance actual (fun t : F => p.eval t) : ℝ) /
          (Fintype.card A + Fintype.card F : ℕ) := by
      unfold relativeDistance
      field_simp [ne_of_gt hcardFPos, ne_of_gt hdenPos]
    _ ≤ (mismatch.card : ℝ) /
          (Fintype.card A + Fintype.card F : ℕ) := hhamBound
    _ = ((Finset.univ.filter (fun s : A ⊕ (F ⊕ I) =>
        localProofTag s ∧ source s ≠ candidate s)).card : ℝ) /
          (Finset.univ.filter (fun s : A ⊕ (F ⊕ I) => localProofTag s)).card := by
      simp [mismatch, htagCard]

theorem localInputMismatch_ge_of_encodedReadback
    {A F I β : Type*} [Fintype A] [Fintype F] [Fintype I] [DecidableEq β]
    (source candidate : A ⊕ (F ⊕ I) → β)
    (encode : Fin 2 → β)
    (hencode : Function.Injective encode)
    (word corrected : I → Fin 2)
    (hsource : ∀ i : I,
      source (Sum.inr (Sum.inr i)) = encode (word i))
    (hcandidate : ∀ i : I,
      candidate (Sum.inr (Sum.inr i)) = encode (corrected i))
    (hIpos : 0 < Fintype.card I) :
    ((Finset.univ.filter (fun i : I => word i ≠ corrected i)).card : ℝ) /
        Fintype.card I ≤
      ((Finset.univ.filter (fun s : A ⊕ (F ⊕ I) =>
        localInputTag s ∧ source s ≠ candidate s)).card : ℝ) /
        (Finset.univ.filter (fun s : A ⊕ (F ⊕ I) => localInputTag s)).card := by
  classical
  let e : I ↪ A ⊕ (F ⊕ I) :=
    ⟨fun i => Sum.inr (Sum.inr i), by
      intro x y hxy
      exact Sum.inr_injective (Sum.inr_injective hxy)⟩
  let mismatch : Finset (A ⊕ (F ⊕ I)) := Finset.univ.filter (fun s =>
    localInputTag s ∧ source s ≠ candidate s)
  have hsubset :
      (Finset.univ.filter (fun i : I => word i ≠ corrected i)).map e ⊆ mismatch := by
    intro s hs
    rcases Finset.mem_map.mp hs with ⟨i, hi, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    constructor
    · change localInputTag (Sum.inr (Sum.inr i))
      simp [localInputTag]
    · intro heq
      apply (Finset.mem_filter.mp hi).2
      apply hencode
      calc
        encode (word i) = source (Sum.inr (Sum.inr i)) := (hsource i).symm
        _ = candidate (Sum.inr (Sum.inr i)) := heq
        _ = encode (corrected i) := hcandidate i
  have hcard :
      (Finset.univ.filter (fun i : I => word i ≠ corrected i)).card ≤ mismatch.card := by
    have hcard' := Finset.card_le_card hsubset
    simpa [mismatch, e] using hcard'
  have htagCard :
      (Finset.univ.filter (fun s : A ⊕ (F ⊕ I) => localInputTag s)).card =
        Fintype.card I := by
    calc
      (Finset.univ.filter (fun s : A ⊕ (F ⊕ I) => localInputTag s)).card =
          Fintype.card {s : A ⊕ (F ⊕ I) // localInputTag s} :=
        (Fintype.card_subtype localInputTag).symm
      _ = Nat.card {s : A ⊕ (F ⊕ I) // localInputTag s} :=
        (Nat.card_eq_fintype_card).symm
      _ = Nat.card I := localInputTag_card
      _ = Fintype.card I := by simp
  have hdenPos : (0 : ℝ) < (Fintype.card I : ℕ) := by
    exact_mod_cast hIpos
  calc
    ((Finset.univ.filter (fun i : I => word i ≠ corrected i)).card : ℝ) /
          Fintype.card I ≤
        (mismatch.card : ℝ) / Fintype.card I := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard)
        (le_of_lt hdenPos)
    _ = ((Finset.univ.filter (fun s : A ⊕ (F ⊕ I) =>
        localInputTag s ∧ source s ≠ candidate s)).card : ℝ) /
          (Finset.univ.filter (fun s : A ⊕ (F ⊕ I) => localInputTag s)).card := by
      simp [mismatch, htagCard]

theorem localValidSource_claim85CategorySplit
    {A I : Type*} {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype A] [Fintype I]
    {answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (source candidate : A ⊕ (F ⊕ I) → Fin (2 ^ answerBits))
    (encode : Fin 2 → Fin (2 ^ answerBits))
    (hencode : Function.Injective encode)
    (actual : F → F)
    (p p₀ : Polynomial F)
    (word corrected : I → Fin 2)
    (τ : ℝ)
    (hsourceField : ∀ t : F,
      fieldSymbolDecode (F := F) (source (Sum.inr (Sum.inl t))) = some (actual t))
    (hcandidateField : ∀ t : F,
      fieldSymbolDecode (F := F) (candidate (Sum.inr (Sum.inl t))) = some (p.eval t))
    (hsourceInput : ∀ i : I,
      source (Sum.inr (Sum.inr i)) = encode (word i))
    (hcandidateInput : p = p₀ → ∀ i : I,
      candidate (Sum.inr (Sum.inr i)) = encode (corrected i))
    (hIpos : 0 < Fintype.card I)
    (hrepair :
      (p = p₀ → τ ≤
        ((Finset.univ.filter (fun i : I => word i ≠ corrected i)).card : ℝ) /
          Fintype.card I) ∧
      (p ≠ p₀ → (1 / 2 : ℝ) ≤
        relativeDistance actual (fun t : F => p.eval t))) :
    (τ ≤
        ((Finset.univ.filter (fun s : A ⊕ (F ⊕ I) =>
          localInputTag s ∧ source s ≠ candidate s)).card : ℝ) /
          (Finset.univ.filter (fun s : A ⊕ (F ⊕ I) => localInputTag s)).card) ∨
      ((Fintype.card F : ℝ) /
          (Fintype.card A + Fintype.card F : ℕ) * (1 / 2 : ℝ) ≤
        ((Finset.univ.filter (fun s : A ⊕ (F ⊕ I) =>
          localProofTag s ∧ source s ≠ candidate s)).card : ℝ) /
          (Finset.univ.filter (fun s : A ⊕ (F ⊕ I) => localProofTag s)).card) := by
  classical
  by_cases hp : p = p₀
  · left
    exact (hrepair.1 hp).trans
      (localInputMismatch_ge_of_encodedReadback source candidate encode hencode word corrected
        hsourceInput (hcandidateInput hp) hIpos)
  · right
    exact localProofMismatch_ge_half_of_fieldDistance hcard source candidate actual p
      hsourceField hcandidateField (hrepair.2 hp)

theorem card_filter_input_copies
    {Q inputRepeat proofRepeat : ℕ}
    (P : Fin Q → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun js : Fin Q × Fin (inputRepeat + proofRepeat) =>
      P js.1 ∧ js.2.1 < inputRepeat)).card =
      inputRepeat * (Finset.univ.filter P).card := by
  classical
  have hhead :
      (Finset.univ.filter (fun s : Fin (inputRepeat + proofRepeat) =>
        s.1 < inputRepeat)).card = inputRepeat := by
    have huniv : (Finset.univ : Finset (Fin inputRepeat)).card = inputRepeat := by
      simp
    calc
      (Finset.univ.filter (fun s : Fin (inputRepeat + proofRepeat) =>
          s.1 < inputRepeat)).card =
          (Finset.univ : Finset (Fin inputRepeat)).card := by
        symm
        apply Finset.card_bij
          (fun k _ => (⟨k.1, by omega⟩ : Fin (inputRepeat + proofRepeat)))
          (by
            intro k hk
            simp)
          (by
            intro k hk l hl hkl
            apply Fin.ext
            have hkl' := congrArg (fun z : Fin (inputRepeat + proofRepeat) => z.1) hkl
            exact hkl')
          (by
            intro b hb
            have hb' : b.1 < inputRepeat := (Finset.mem_filter.mp hb).2
            let k : Fin inputRepeat := ⟨b.1, hb'⟩
            exact ⟨k, by simp, by rfl⟩)
      _ = inputRepeat := huniv
  have hprod :
      (Finset.univ.filter (fun js : Fin Q × Fin (inputRepeat + proofRepeat) =>
        P js.1 ∧ js.2.1 < inputRepeat)) =
        (Finset.univ.filter P) ×ˢ
          (Finset.univ.filter (fun s : Fin (inputRepeat + proofRepeat) =>
            s.1 < inputRepeat)) := by
    ext js
    simp
  rw [hprod, Finset.card_product, hhead]
  simp [Nat.mul_comm]

theorem card_filter_proof_copies
    {Q inputRepeat proofRepeat : ℕ}
    (P : Fin Q → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun js : Fin Q × Fin (inputRepeat + proofRepeat) =>
      P js.1 ∧ inputRepeat ≤ js.2.1)).card =
      proofRepeat * (Finset.univ.filter P).card := by
  classical
  have htail :
      (Finset.univ.filter (fun s : Fin (inputRepeat + proofRepeat) =>
        inputRepeat ≤ s.1)).card = proofRepeat := by
    have huniv : (Finset.univ : Finset (Fin proofRepeat)).card = proofRepeat := by
      simp
    calc
      (Finset.univ.filter (fun s : Fin (inputRepeat + proofRepeat) =>
          inputRepeat ≤ s.1)).card =
          (Finset.univ : Finset (Fin proofRepeat)).card := by
        symm
        apply Finset.card_bij
          (fun k _ => (⟨inputRepeat + k.1, by omega⟩ :
            Fin (inputRepeat + proofRepeat)))
          (by
            intro k hk
            simp)
          (by
            intro k hk l hl hkl
            apply Fin.ext
            have hkl' := congrArg
              (fun z : Fin (inputRepeat + proofRepeat) => z.1) hkl
            simp at hkl'
            omega)
          (by
            intro b hb
            have hb' : inputRepeat ≤ b.1 := (Finset.mem_filter.mp hb).2
            let k : Fin proofRepeat := ⟨b.1 - inputRepeat, by omega⟩
            refine ⟨k, by simp, ?_⟩
            apply Fin.ext
            change inputRepeat + (b.1 - inputRepeat) = b.1
            omega)
      _ = proofRepeat := huniv
  have hprod :
      (Finset.univ.filter (fun js : Fin Q × Fin (inputRepeat + proofRepeat) =>
        P js.1 ∧ inputRepeat ≤ js.2.1)) =
        (Finset.univ.filter P) ×ˢ
          (Finset.univ.filter (fun s : Fin (inputRepeat + proofRepeat) =>
            inputRepeat ≤ s.1)) := by
    ext js
    simp
  rw [hprod, Finset.card_product, htail]
  simp [Nat.mul_comm]

theorem commonTwoIndex_card_filter_querySlot
    {n B f : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (R : PCP.BGHSV04.AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (P : shortQuerySlotOfRandom
      (commonTwoIndexInputPoint basis hBf hB X) direction pivot
      (projectAlgebraicTestRandom
        (h := Fintype.card (Fin (RouteDimension
          (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
        pivot (commonTwoIndexLayerPos X) R) → Prop)
    [DecidablePred P] :
    (Finset.univ.filter (fun q : Fin
      (factorialQueryCount
        (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
          2 * Fintype.card F)) =>
      P (commonTwoIndexQuerySlot basis hBf hB direction pivot X R q))).card =
      factorialQueryRepeat
          (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
            2 * Fintype.card F)
          (Nat.card (shortQuerySlotOfRandom
            (commonTwoIndexInputPoint basis hBf hB X) direction pivot
            (projectAlgebraicTestRandom
              (h := Fintype.card (Fin (RouteDimension
                (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
              pivot (commonTwoIndexLayerPos X) R))) *
        Nat.card {s :
          shortQuerySlotOfRandom
            (commonTwoIndexInputPoint basis hBf hB X) direction pivot
            (projectAlgebraicTestRandom
              (h := Fintype.card (Fin (RouteDimension
                (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
              pivot (commonTwoIndexLayerPos X) R) // P s} := by
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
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
  let S := shortQuerySlotOfRandom inputPoint direction pivot rX
  let N := Nat.card S
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  let e := shortQuerySlotOfRandom_equivFin inputPoint hinj
    direction pivot rX
  let : Fintype S := Fintype.ofEquiv (Fin N) e.symm
  let hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
    dsimp [N, M, S, inputPoint, rX]
    exact shortQuerySlot_instance_repeat_to_common hXle
      inputPoint hinj direction pivot rX
  have hcard := card_filter_cast_repeated hRepeat
    (fun i : Fin N => P (e.symm i))
  have hlocal :
      (Finset.univ.filter (fun i : Fin N => P (e.symm i))).card =
        Nat.card {s : S // P s} := by
    calc
      (Finset.univ.filter (fun i : Fin N => P (e.symm i))).card =
          (Finset.univ.filter (fun s : S => P s)).card := by
        apply Finset.card_bijective e.symm e.symm.bijective
        intro i
        simp
      _ = Fintype.card {s : S // P s} := (Fintype.card_subtype P).symm
      _ = Nat.card {s : S // P s} := (Nat.card_eq_fintype_card).symm
  rw [hlocal] at hcard
  simpa [commonTwoIndexQuerySlot, D, hX, hXle, hXf, hlX, rX, inputPoint,
    hinj, S, N, M, e, hRepeat] using hcard

theorem commonTwoIndex_card_filter_localProofTag
    {n B f : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (R : PCP.BGHSV04.AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :
    (Finset.univ.filter (fun q : Fin
      (factorialQueryCount
        (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
          2 * Fintype.card F)) =>
      localProofTag (commonTwoIndexQuerySlot basis hBf hB direction pivot X R q))).card =
      factorialQueryRepeat
          (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
            2 * Fintype.card F)
          (Nat.card (shortQuerySlotOfRandom
            (commonTwoIndexInputPoint basis hBf hB X) direction pivot
            (projectAlgebraicTestRandom
              (h := Fintype.card (Fin (RouteDimension
                (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
              pivot (commonTwoIndexLayerPos X) R))) *
        (Fintype.card (algebraicQuerySlot F
          (5 * RouteDimension
            (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) 0
          (Fintype.card (Fin
            (RouteDimension
              (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))) +
          Fintype.card F) := by
  classical
  let P : shortQuerySlotOfRandom
    (commonTwoIndexInputPoint basis hBf hB X) direction pivot
    (projectAlgebraicTestRandom
      (h := Fintype.card (Fin (RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
      pivot (commonTwoIndexLayerPos X) R) → Prop :=
    fun s => localProofTag s
  let : DecidablePred P := fun s => Classical.propDecidable _
  have h := commonTwoIndex_card_filter_querySlot basis hBf hB direction pivot X R
    (P := P)
  simpa [P, shortQuerySlotOfRandom, shortQuerySlot, proximityQuerySlot,
    localProofTag_card] using h

theorem commonTwoIndex_card_filter_localInputTag
    {n B f : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (R : PCP.BGHSV04.AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :
    (Finset.univ.filter (fun q : Fin
      (factorialQueryCount
        (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
          2 * Fintype.card F)) =>
      localInputTag (commonTwoIndexQuerySlot basis hBf hB direction pivot X R q))).card =
      factorialQueryRepeat
          (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
            2 * Fintype.card F)
          (Nat.card (shortQuerySlotOfRandom
            (commonTwoIndexInputPoint basis hBf hB X) direction pivot
            (projectAlgebraicTestRandom
              (h := Fintype.card (Fin (RouteDimension
                (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
              pivot (commonTwoIndexLayerPos X) R))) *
        Nat.card (proximityInputSlot direction pivot
          (projectAlgebraicTestRandom
            (h := Fintype.card (Fin (RouteDimension
              (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
            pivot (commonTwoIndexLayerPos X) R).lowLine
          (commonTwoIndexInputPoint basis hBf hB X)) := by
  classical
  let P : shortQuerySlotOfRandom
    (commonTwoIndexInputPoint basis hBf hB X) direction pivot
    (projectAlgebraicTestRandom
      (h := Fintype.card (Fin (RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
      pivot (commonTwoIndexLayerPos X) R) → Prop :=
    fun s => localInputTag s
  let : DecidablePred P := fun s => Classical.propDecidable _
  have h := commonTwoIndex_card_filter_querySlot basis hBf hB direction pivot X R
    (P := P)
  simpa [P, shortQuerySlotOfRandom, shortQuerySlot, proximityQuerySlot,
    localInputTag_card] using h

theorem weightedProofCarrier_eq_filter_of_queryTag
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (P : Fin queryCount → Prop) [DecidablePred P]
    (T : Fin queryCount → MixedQueryTarget K proofLen)
    (hV : ∀ q, V.query x R q = T q)
    (hP : ∀ q, mixedQueryTargetIsProof (T q) ↔ P q) :
    weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R =
      Finset.univ.filter (fun js : Fin queryCount × Fin (inputRepeat + proofRepeat) =>
        P js.1 ∧ inputRepeat ≤ js.2.1) := by
  classical
  ext js
  have hPT :
      mixedQueryTargetIsProof (V.query x R js.1) ↔ P js.1 := by
    rw [hV js.1]
    exact hP js.1
  cases hq : V.query x R js.1 with
  | inl k =>
      have hnot : ¬ P js.1 := by
        intro hp
        have hfalse := hPT.mpr hp
        simp [mixedQueryTargetIsProof, hq] at hfalse
      simp [weightedProofCarrier, hq, hnot]
  | inr p =>
      have htag : P js.1 := by
        apply hPT.mp
        simp [mixedQueryTargetIsProof, hq]
      simp [weightedProofCarrier, hq, htag]

theorem weightedInputCarrier_eq_filter_of_queryTag
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (P : Fin queryCount → Prop) [DecidablePred P]
    (T : Fin queryCount → MixedQueryTarget K proofLen)
    (hV : ∀ q, V.query x R q = T q)
    (hP : ∀ q, mixedQueryTargetIsInput (T q) ↔ P q) :
    weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R =
      Finset.univ.filter (fun js : Fin queryCount × Fin (inputRepeat + proofRepeat) =>
        P js.1 ∧ js.2.1 < inputRepeat) := by
  classical
  ext js
  have hPT :
      mixedQueryTargetIsInput (V.query x R js.1) ↔ P js.1 := by
    rw [hV js.1]
    exact hP js.1
  cases hq : V.query x R js.1 with
  | inl k =>
      have htag : P js.1 := by
        apply hPT.mp
        simp [mixedQueryTargetIsInput, hq]
      simp [weightedInputCarrier, hq, htag]
  | inr p =>
      have hnot : ¬ P js.1 := by
        intro hp
        have hfalse := hPT.mpr hp
        simp [mixedQueryTargetIsInput, hq] at hfalse
      simp [weightedInputCarrier, hq, hnot]

theorem commonTwoIndex_weightedProofCarrier_eq_filter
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
    (X : CircuitValueInput n)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      V X R =
      Finset.univ.filter (fun js : Fin
          (factorialQueryCount
            (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
              2 * Fintype.card F)) × Fin (inputRepeat + proofRepeat) =>
        localProofTag (commonTwoIndexQuerySlot basis hBf hB direction pivot X R js.1) ∧
          inputRepeat ≤ js.2.1) := by
  classical
  dsimp
  let V := symbolQueryLift
    (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
      (constraintDegree := constraintDegree) (degreeBound := degreeBound)
      basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
  apply weightedProofCarrier_eq_filter_of_queryTag
    (P := fun q => localProofTag (commonTwoIndexQuerySlot basis hBf hB direction pivot X R q))
    (T := fun q => symbolQueryTarget
      (commonTwoIndexQueryPosition basis hBf hB direction pivot X R q))
  · intro q
    dsimp [V, symbolQueryLift, commonTwoIndexQueryVerifier]
  · intro q
    exact commonTwoIndex_queryTarget_isProof_iff basis hBf hB direction pivot X R q

theorem commonTwoIndex_weightedInputCarrier_eq_filter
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
    (X : CircuitValueInput n)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      V X R =
      Finset.univ.filter (fun js : Fin
          (factorialQueryCount
            (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
              2 * Fintype.card F)) × Fin (inputRepeat + proofRepeat) =>
        localInputTag (commonTwoIndexQuerySlot basis hBf hB direction pivot X R js.1) ∧
          js.2.1 < inputRepeat) := by
  classical
  dsimp
  let V := symbolQueryLift
    (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
      (constraintDegree := constraintDegree) (degreeBound := degreeBound)
      basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
  apply weightedInputCarrier_eq_filter_of_queryTag
    (P := fun q => localInputTag (commonTwoIndexQuerySlot basis hBf hB direction pivot X R q))
    (T := fun q => symbolQueryTarget
      (commonTwoIndexQueryPosition basis hBf hB direction pivot X R q))
  · intro q
    dsimp [V, symbolQueryLift, commonTwoIndexQueryVerifier]
  · intro q
    exact commonTwoIndex_queryTarget_isInput_iff basis hBf hB direction pivot X R q

theorem weightedProofMismatchSet_card_eq_copy_mul
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (P : Fin queryCount → Prop) [DecidablePred P]
    (T : Fin queryCount → MixedQueryTarget K proofLen)
    (hV : ∀ q, V.query x R q = T q)
    (hP : ∀ q, mixedQueryTargetIsProof (T q) ↔ P q)
    (u c : Fin queryCount → MixedQueryAnswer a) :
    (weightedProofMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      V x R u c).card =
      proofRepeat * (Finset.univ.filter (fun q => P q ∧ u q ≠ c q)).card := by
  classical
  have hcarrier := weightedProofCarrier_eq_filter_of_queryTag
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R P T hV hP
  have hset :
      weightedProofMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R u c =
        Finset.univ.filter (fun js : Fin queryCount × Fin (inputRepeat + proofRepeat) =>
          (P js.1 ∧ u js.1 ≠ c js.1) ∧ inputRepeat ≤ js.2.1) := by
    rw [weightedProofMismatchSet_eq_carrier_filter, hcarrier]
    ext js
    simp [and_assoc, and_left_comm, and_comm]
  rw [hset]
  exact card_filter_proof_copies (fun q => P q ∧ u q ≠ c q)

theorem weightedInputMismatchSet_card_eq_copy_mul
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (P : Fin queryCount → Prop) [DecidablePred P]
    (T : Fin queryCount → MixedQueryTarget K proofLen)
    (hV : ∀ q, V.query x R q = T q)
    (hP : ∀ q, mixedQueryTargetIsInput (T q) ↔ P q)
    (u c : Fin queryCount → MixedQueryAnswer a) :
    (weightedInputMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      V x R u c).card =
      inputRepeat * (Finset.univ.filter (fun q => P q ∧ u q ≠ c q)).card := by
  classical
  have hcarrier := weightedInputCarrier_eq_filter_of_queryTag
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R P T hV hP
  have hset :
      weightedInputMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R u c =
        Finset.univ.filter (fun js : Fin queryCount × Fin (inputRepeat + proofRepeat) =>
          (P js.1 ∧ u js.1 ≠ c js.1) ∧ js.2.1 < inputRepeat) := by
    rw [weightedInputMismatchSet_eq_carrier_filter, hcarrier]
    ext js
    simp [and_assoc, and_left_comm, and_comm]
  rw [hset]
  exact card_filter_input_copies (fun q => P q ∧ u q ≠ c q)

theorem weightedProofRelativeDistance_eq_local_repeated
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    {N t : ℕ}
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand)
    (P : Fin N → Prop) [DecidablePred P]
    (T : Fin queryCount → MixedQueryTarget K proofLen)
    (hRepeat : N * t = queryCount)
    (hV : ∀ q, V.query x R q = T q)
    (hP : ∀ q, mixedQueryTargetIsProof (T q) ↔
      P (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1)
    (ht : 0 < t) (hProof : 0 < proofRepeat)
    (hbits : 2 ≤ 2 ^ a)
    (u c : Fin queryCount → MixedQueryAnswer a)
    (uLocal cLocal : Fin N → Fin (2 ^ a))
    (hUCompat : ∀ q, mixedAnswerCompatible (T q) (u q))
    (hCCompat : ∀ q, mixedAnswerCompatible (T q) (c q))
    (hUDecode : ∀ q, mixedSymbolAnswer hbits
      (u q) = uLocal (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1)
    (hCDecode : ∀ q, mixedSymbolAnswer hbits
      (c q) = cLocal (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1)
    (hPcard : 0 < (Finset.univ.filter P).card) :
    weightedProofRelativeDistance (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R u c =
      ((Finset.univ.filter (fun i => P i ∧ uLocal i ≠ cLocal i)).card : ℝ) /
        (Finset.univ.filter P).card := by
  classical
  let idx : Fin queryCount → Fin N := fun q =>
    (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1
  have hP' : ∀ q, mixedQueryTargetIsProof (T q) ↔ P (idx q) := by
    intro q
    simpa [idx] using hP q
  have hcarrier := weightedProofCarrier_eq_filter_of_queryTag
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R
    (P := fun q => P (idx q)) T hV hP'
  have hmis := weightedProofMismatchSet_card_eq_copy_mul
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R
    (P := fun q => P (idx q)) T hV hP' u c
  have hcardcarrier :
      (weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R).card =
        proofRepeat * (Finset.univ.filter (fun q : Fin queryCount => P (idx q))).card := by
    rw [hcarrier]
    exact card_filter_proof_copies (fun q => P (idx q))
  have hqcard :
      (Finset.univ.filter (fun q : Fin queryCount => P (idx q))).card =
        t * (Finset.univ.filter P).card := by
    simpa [idx] using (card_filter_cast_repeated hRepeat P)
  have hneq (q : Fin queryCount) :
      (u q ≠ c q) ↔ (uLocal (idx q) ≠ cLocal (idx q)) := by
    constructor
    · intro hne heq
      apply hne
      apply mixedSymbolAnswer_injective_of_compatible hbits
        (hUCompat q) (hCCompat q)
      calc
        mixedSymbolAnswer hbits (u q) = uLocal (idx q) := by
          simpa [idx] using hUDecode q
        _ = cLocal (idx q) := heq
        _ = mixedSymbolAnswer hbits (c q) := by
          simpa [idx] using (hCDecode q).symm
    · intro hne heq
      apply hne
      calc
        uLocal (idx q) = mixedSymbolAnswer hbits (u q) := by
          simpa [idx] using (hUDecode q).symm
        _ = mixedSymbolAnswer hbits (c q) := by rw [heq]
        _ = cLocal (idx q) := by
          simpa [idx] using hCDecode q
  have hqmis :
      (Finset.univ.filter (fun q : Fin queryCount =>
        P (idx q) ∧ u q ≠ c q)).card =
        t * (Finset.univ.filter (fun i => P i ∧ uLocal i ≠ cLocal i)).card := by
    have hfilter :
        Finset.univ.filter (fun q : Fin queryCount =>
          P (idx q) ∧ u q ≠ c q) =
          Finset.univ.filter (fun q : Fin queryCount =>
            P (idx q) ∧ uLocal (idx q) ≠ cLocal (idx q)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hneq q]
    rw [hfilter]
    simpa [idx] using
      (card_filter_cast_repeated hRepeat
        (fun i => P i ∧ uLocal i ≠ cLocal i))
  unfold weightedProofRelativeDistance
  rw [hmis, hcardcarrier, hqmis, hqcard]
  push_cast
  have hproofRepeat : (proofRepeat : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hProof)
  have htReal : (t : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt ht)
  have hPReal : ((Finset.univ.filter P).card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hPcard)
  field_simp [hproofRepeat, htReal, hPReal]

theorem weightedInputRelativeDistance_eq_local_repeated
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    {N t : ℕ}
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand)
    (P : Fin N → Prop) [DecidablePred P]
    (T : Fin queryCount → MixedQueryTarget K proofLen)
    (hRepeat : N * t = queryCount)
    (hV : ∀ q, V.query x R q = T q)
    (hP : ∀ q, mixedQueryTargetIsInput (T q) ↔
      P (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1)
    (ht : 0 < t) (hInput : 0 < inputRepeat)
    (hbits : 2 ≤ 2 ^ a)
    (u c : Fin queryCount → MixedQueryAnswer a)
    (uLocal cLocal : Fin N → Fin (2 ^ a))
    (hUCompat : ∀ q, mixedAnswerCompatible (T q) (u q))
    (hCCompat : ∀ q, mixedAnswerCompatible (T q) (c q))
    (hUDecode : ∀ q, mixedSymbolAnswer hbits
      (u q) = uLocal (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1)
    (hCDecode : ∀ q, mixedSymbolAnswer hbits
      (c q) = cLocal (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1)
    (hPcard : 0 < (Finset.univ.filter P).card) :
    weightedInputRelativeDistance (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R u c =
      ((Finset.univ.filter (fun i => P i ∧ uLocal i ≠ cLocal i)).card : ℝ) /
        (Finset.univ.filter P).card := by
  classical
  let idx : Fin queryCount → Fin N := fun q =>
    (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1
  have hP' : ∀ q, mixedQueryTargetIsInput (T q) ↔ P (idx q) := by
    intro q
    simpa [idx] using hP q
  have hcarrier := weightedInputCarrier_eq_filter_of_queryTag
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R
    (P := fun q => P (idx q)) T hV hP'
  have hmis := weightedInputMismatchSet_card_eq_copy_mul
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R
    (P := fun q => P (idx q)) T hV hP' u c
  have hcardcarrier :
      (weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R).card =
        inputRepeat * (Finset.univ.filter (fun q : Fin queryCount => P (idx q))).card := by
    rw [hcarrier]
    exact card_filter_input_copies (fun q => P (idx q))
  have hqcard :
      (Finset.univ.filter (fun q : Fin queryCount => P (idx q))).card =
        t * (Finset.univ.filter P).card := by
    simpa [idx] using (card_filter_cast_repeated hRepeat P)
  have hneq (q : Fin queryCount) :
      (u q ≠ c q) ↔ (uLocal (idx q) ≠ cLocal (idx q)) := by
    constructor
    · intro hne heq
      apply hne
      apply mixedSymbolAnswer_injective_of_compatible hbits
        (hUCompat q) (hCCompat q)
      calc
        mixedSymbolAnswer hbits (u q) = uLocal (idx q) := by
          simpa [idx] using hUDecode q
        _ = cLocal (idx q) := heq
        _ = mixedSymbolAnswer hbits (c q) := by
          simpa [idx] using (hCDecode q).symm
    · intro hne heq
      apply hne
      calc
        uLocal (idx q) = mixedSymbolAnswer hbits (u q) := by
          simpa [idx] using (hUDecode q).symm
        _ = mixedSymbolAnswer hbits (c q) := by rw [heq]
        _ = cLocal (idx q) := by
          simpa [idx] using hCDecode q
  have hqmis :
      (Finset.univ.filter (fun q : Fin queryCount =>
        P (idx q) ∧ u q ≠ c q)).card =
        t * (Finset.univ.filter (fun i => P i ∧ uLocal i ≠ cLocal i)).card := by
    have hfilter :
        Finset.univ.filter (fun q : Fin queryCount =>
          P (idx q) ∧ u q ≠ c q) =
          Finset.univ.filter (fun q : Fin queryCount =>
            P (idx q) ∧ uLocal (idx q) ≠ cLocal (idx q)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hneq q]
    rw [hfilter]
    simpa [idx] using
      (card_filter_cast_repeated hRepeat
        (fun i => P i ∧ uLocal i ≠ cLocal i))
  unfold weightedInputRelativeDistance
  rw [hmis, hcardcarrier, hqmis, hqcard]
  push_cast
  have hinputRepeat : (inputRepeat : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hInput)
  have htReal : (t : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt ht)
  have hPReal : ((Finset.univ.filter P).card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hPcard)
  field_simp [hinputRepeat, htReal, hPReal]

theorem relativeMismatch_ge_subset_mass_mul
    {N : ℕ} {β : Type*} [DecidableEq β]
    (P Q : Fin N → Prop) [DecidablePred P] [DecidablePred Q]
    (hQP : ∀ i, Q i → P i)
    (u c : Fin N → β)
    (hPcard : 0 < (Finset.univ.filter P).card)
    (hQcard : 0 < (Finset.univ.filter Q).card) :
    ((Finset.univ.filter (fun i => P i ∧ u i ≠ c i)).card : ℝ) /
        (Finset.univ.filter P).card ≥
      ((Finset.univ.filter Q).card : ℝ) /
          (Finset.univ.filter P).card *
        ((Finset.univ.filter (fun i => Q i ∧ u i ≠ c i)).card : ℝ) /
          (Finset.univ.filter Q).card := by
  classical
  have hcard_le :
      (Finset.univ.filter (fun i => Q i ∧ u i ≠ c i)).card ≤
        (Finset.univ.filter (fun i => P i ∧ u i ≠ c i)).card := by
    apply Finset.card_le_card
    intro i hi
    have hi' : Q i ∧ u i ≠ c i := by simpa using hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hQP i hi'.1, hi'.2⟩
  have hPReal : ((Finset.univ.filter P).card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hPcard)
  have hQReal : ((Finset.univ.filter Q).card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hQcard)
  field_simp [hPReal, hQReal]
  exact_mod_cast hcard_le

theorem commonRepeatedView_local_decode_at
    {A : Type*} {S : Type*} {N Q t : ℕ}
    (hRepeat : N * t = Q)
    (e : S ≃ Fin N)
    (localView : Fin N → A)
    (view : Fin Q → A)
    (hdecode : ∀ q, view q = commonRepeatedView hRepeat localView q)
    (s : S) (j : Fin t) :
    view (Fin.cast hRepeat (finProdFinEquiv (e s, j))) = localView (e s) := by
  rw [hdecode]
  unfold commonRepeatedView
  rw [finProdFinEquiv_cast_fst hRepeat hRepeat (e s) j]

theorem commonTwoIndex_mixedLocalView_repeated_decode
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
    (y : Fin n → Bool)
    (π : Fin (proofOracleLength F (5 * B) 1) → Fin answerBits → Bool)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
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
    ∃ localWord : Fin N → Fin (2 ^ answerBits),
      ∀ q, mixedSymbolAnswer hbits
          ((symbolQueryLift
            (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
              (constraintDegree := constraintDegree) (degreeBound := degreeBound)
              basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits).localView
            X y π R q) =
        commonRepeatedView hRepeat localWord q := by
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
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
  let proof : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits) :=
    Fin.append (fun i => boolSymbol hbits (y i))
      (fun i => Fin.ofBits (π i))
  let baseLocal : shortQuerySlotOfRandom inputPoint direction pivot rX →
      Fin (2 ^ answerBits) := fun s =>
    proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
      (shortQueryPositionOfRandom hlX inputPoint direction pivot
        (structuredHNodes basis hXf)
        (fun j => wrappedDeBruijnLayerSuccessor hlX j)
        (fun _ x => x)
        (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
          (by omega) j.1 x) rX s))
  let localWord : Fin N → Fin (2 ^ answerBits) :=
    PCP.RobustLTC.MProduct.reindexWord e baseLocal
  let qIndex : Fin (factorialQueryCount M) → Fin N :=
    fun q => (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1
  let qLocal : Fin (factorialQueryCount M) →
      shortQuerySlotOfRandom inputPoint direction pivot rX :=
    fun q => commonTwoIndexQuerySlot basis hBf hB direction pivot X R q
  let V := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  refine ⟨localWord, ?_⟩
  intro q
  have hview := symbolQueryLift_localView_eq V hbits X y π R
  have hquery :
      commonTwoIndexQueryPosition basis hBf hB direction pivot X R q =
        Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
          (shortQueryPositionOfRandom hlX inputPoint direction pivot
            (structuredHNodes basis hXf)
            (fun j => wrappedDeBruijnLayerSuccessor hlX j)
            (fun _ x => x)
            (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
              (by omega) j.1 x) rX (qLocal q)) := by
    simpa [D, hX, hXle, hXf, hlX, rX, inputPoint, hinj, N, M, hRepeat,
      e, qIndex, qLocal] using
      (commonTwoIndexQueryPosition_eq_local basis hBf hB direction pivot X R q)
  calc
    mixedSymbolAnswer hbits
        ((symbolQueryLift V hbits).localView X y π R q) =
        V.localView X proof R q := congrFun hview q
    _ = proof (commonTwoIndexQueryPosition basis hBf hB direction pivot X R q) := by
      simp only [PCP.QueryPCPVerifier.localView, V, commonTwoIndexQueryVerifier]
    _ = proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
          (shortQueryPositionOfRandom hlX inputPoint direction pivot
            (structuredHNodes basis hXf)
            (fun j => wrappedDeBruijnLayerSuccessor hlX j)
            (fun _ x => x)
            (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
              (by omega) j.1 x) rX (qLocal q))) := by rw [hquery]
    _ = commonRepeatedView hRepeat localWord q := by
      have hqLocal : qLocal q = e.symm (qIndex q) := by
        rfl
      rw [hqLocal]
      simp only [commonRepeatedView, localWord, PCP.RobustLTC.MProduct.reindexWord,
        baseLocal, qIndex]

theorem commonTwoIndex_mixedLocalView_repeated_input_readback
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
    (y : Fin n → Bool)
    (π : Fin (proofOracleLength F (5 * B) 1) → Fin answerBits → Bool)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let rX : AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot :=
      projectAlgebraicTestRandom pivot hlX R
    let inputPoint : Fin n → (Fin 1 → F) :=
      commonTwoIndexInputPoint basis hBf hB X
    let hinj : Function.Injective inputPoint :=
      commonTwoIndexInputPoint_injective basis hBf hB X
    let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
    ∃ localWord : Fin N → Fin (2 ^ answerBits),
      ∀ i : proximityInputSlot direction pivot rX.lowLine inputPoint,
        localWord
            ((shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX)
              (Sum.inr (Sum.inr i))) =
          boolSymbol hbits (y i.1) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  have hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  have hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
    dsimp [N, M, inputPoint, rX]
    exact shortQuerySlot_instance_repeat_to_common hXle
      inputPoint hinj direction pivot rX
  let e := shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX
  let V := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  obtain ⟨localWord, hUDecode⟩ :=
    commonTwoIndex_mixedLocalView_repeated_decode
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      X y π R
  refine ⟨localWord, ?_⟩
  let proof : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits) :=
    Fin.append (fun i => boolSymbol hbits (y i))
      (fun i => Fin.ofBits (π i))
  intro i
  let s : shortQuerySlotOfRandom inputPoint direction pivot rX :=
    Sum.inr (Sum.inr i)
  let j : Fin (factorialQueryRepeat M N) :=
    ⟨0, by
      have hQ : 0 < factorialQueryCount M := by
        dsimp [factorialQueryCount]
        exact Nat.factorial_pos _
      have hprod : 0 < N * factorialQueryRepeat M N := by
        rw [hRepeat]
        exact hQ
      exact Nat.pos_of_mul_pos_left hprod⟩
  let q : Fin (factorialQueryCount M) :=
    Fin.cast hRepeat (finProdFinEquiv (e s, j))
  let qLocal : shortQuerySlotOfRandom inputPoint direction pivot rX :=
    commonTwoIndexQuerySlot basis hBf hB direction pivot X R q
  have hlocal := commonRepeatedView_local_decode_at hRepeat e localWord
    (fun q => mixedSymbolAnswer hbits ((symbolQueryLift V hbits).localView X y π R q))
    hUDecode s j
  have hview := symbolQueryLift_localView_eq V hbits X y π R
  have hqLocal :
      qLocal = s := by
    change e.symm
        ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1) = s
    dsimp [q]
    have hfst :
        (finProdFinEquiv.symm (finProdFinEquiv (e s, j))).1 = e s := by
      simp
    rw [hfst, e.symm_apply_apply]
  have hquery :
      commonTwoIndexQueryPosition basis hBf hB direction pivot X R q =
        Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
          (shortQueryPositionOfRandom hlX inputPoint direction pivot
            (structuredHNodes basis hXf)
            (fun j => wrappedDeBruijnLayerSuccessor hlX j)
            (fun _ x => x)
            (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
              (by omega) j.1 x) rX qLocal) := by
    have hquery' := commonTwoIndexQueryPosition_eq_local basis hBf hB direction pivot X R q
    simpa [D, hX, hXle, hXf, hlX, rX, inputPoint, hinj, N, M, hRepeat,
      e, q, qLocal] using hquery'
  rw [hqLocal] at hquery
  have hsource :
      mixedSymbolAnswer hbits ((symbolQueryLift V hbits).localView X y π R q) =
        boolSymbol hbits (y i.1) := by
    calc
      mixedSymbolAnswer hbits ((symbolQueryLift V hbits).localView X y π R q) =
          V.localView X proof R q := congrFun hview q
      _ = proof (commonTwoIndexQueryPosition basis hBf hB direction pivot X R q) := by
        simp only [PCP.QueryPCPVerifier.localView, V, commonTwoIndexQueryVerifier]
      _ = proof (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
          (shortQueryPositionOfRandom hlX inputPoint direction pivot
            (structuredHNodes basis hXf)
            (fun j => wrappedDeBruijnLayerSuccessor hlX j)
            (fun _ x => x)
            (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
              (by omega) j.1 x) rX s)) := by
        rw [hquery]
      _ = boolSymbol hbits (y i.1) := by
        simp only [proof, s, shortQueryPositionOfRandom, proximityQueryPosition]
        have hcast :
            Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
                (Fin.castAdd (proofOracleLength F (5 * hX) 1) i.1) =
              Fin.castAdd (proofOracleLength F (5 * B) 1) i.1 := by
          rfl
        rw [hcast, Fin.append_left]
  rw [hsource] at hlocal
  simpa [s, e] using hlocal.symm

theorem commonTwoIndex_mixedLocalView_repeated_field_readback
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
    (y : Fin n → Bool)
    (π : Fin (proofOracleLength F (5 * B) 1) → Fin answerBits → Bool)
    (assignment : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let rX : AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot :=
      projectAlgebraicTestRandom pivot hlX R
    let inputPoint : Fin n → (Fin (0 + 1) → F) :=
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
    (∀ x s,
      fieldSymbolDecode (F := F)
          ((Fin.append (fun i => boolSymbol hbits (y i))
            (fun i => Fin.ofBits (π i)))
            (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
              (Fin.natAdd n (proofOraclePosition x s)))) =
        some (bundledFieldOracle assignment constraint x s)) →
    ∃ localWord : Fin N → Fin (2 ^ answerBits),
      (∀ q, mixedSymbolAnswer hbits
          ((symbolQueryLift
            (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
              (constraintDegree := constraintDegree) (degreeBound := degreeBound)
              basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits).localView
            X y π R q) = commonRepeatedView hRepeat localWord q) ∧
      ∀ t : F,
        fieldSymbolDecode (F := F) (localWord (e (Sum.inr (Sum.inl t)))) =
          some (bundledFieldOracle assignment constraint
            (canonicalLinePoint direction pivot rX.lowLine t)
            (assignmentSlot ⟨0, hlX⟩)) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let inputPoint : Fin n → (Fin (0 + 1) → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  have hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  have hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
    dsimp [N, M, inputPoint, rX]
    exact shortQuerySlot_instance_repeat_to_common hXle
      inputPoint hinj direction pivot rX
  let e := shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX
  intro hdecode
  let V := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  obtain ⟨localWord, hUDecode⟩ :=
    commonTwoIndex_mixedLocalView_repeated_decode
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      X y π R
  refine ⟨localWord, hUDecode, ?_⟩
  intro t
  let s : shortQuerySlotOfRandom inputPoint direction pivot rX :=
    Sum.inr (Sum.inl t)
  let j : Fin (factorialQueryRepeat M N) :=
    ⟨0, by
      have hQ : 0 < factorialQueryCount M := by
        dsimp [factorialQueryCount]
        exact Nat.factorial_pos _
      have hprod : 0 < N * factorialQueryRepeat M N := by
        rw [hRepeat]
        exact hQ
      exact Nat.pos_of_mul_pos_left hprod⟩
  let q : Fin (factorialQueryCount M) :=
    Fin.cast hRepeat (finProdFinEquiv (e s, j))
  let qLocal : shortQuerySlotOfRandom inputPoint direction pivot rX :=
    commonTwoIndexQuerySlot basis hBf hB direction pivot X R q
  have hlocal := commonRepeatedView_local_decode_at hRepeat e localWord
    (fun q => mixedSymbolAnswer hbits ((symbolQueryLift V hbits).localView X y π R q))
    hUDecode s j
  have hview := symbolQueryLift_localView_eq V hbits X y π R
  have hqLocal : qLocal = s := by
    change e.symm
        ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1) = s
    dsimp [q]
    have hfst :
        (finProdFinEquiv.symm (finProdFinEquiv (e s, j))).1 = e s := by
      simp
    rw [hfst, e.symm_apply_apply]
  have hquery :
      commonTwoIndexQueryPosition basis hBf hB direction pivot X R q =
        Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
          (shortQueryPositionOfRandom hlX inputPoint direction pivot
            (structuredHNodes basis hXf)
            (fun j => wrappedDeBruijnLayerSuccessor hlX j)
            (fun _ x => x)
            (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
              (by omega) j.1 x) rX qLocal) := by
    have hquery' := commonTwoIndexQueryPosition_eq_local basis hBf hB direction pivot X R q
    simpa [D, hX, hXle, hXf, hlX, rX, inputPoint, hinj, N, M, hRepeat,
      e, q, qLocal] using hquery'
  rw [hqLocal] at hquery
  have hsource :
      fieldSymbolDecode (F := F)
          (mixedSymbolAnswer hbits
            ((symbolQueryLift V hbits).localView X y π R q)) =
        some (bundledFieldOracle assignment constraint
          (canonicalLinePoint direction pivot rX.lowLine t)
          (assignmentSlot ⟨0, hlX⟩)) := by
    calc
      fieldSymbolDecode (F := F)
          (mixedSymbolAnswer hbits
            ((symbolQueryLift V hbits).localView X y π R q)) =
          fieldSymbolDecode (F := F) (V.localView X
            (Fin.append (fun i => boolSymbol hbits (y i))
              (fun i => Fin.ofBits (π i))) R q) := by
        rw [congrFun hview q]
      _ = fieldSymbolDecode (F := F)
          ((Fin.append (fun i => boolSymbol hbits (y i))
            (fun i => Fin.ofBits (π i)))
            (commonTwoIndexQueryPosition basis hBf hB direction pivot X R q)) := by
        simp only [PCP.QueryPCPVerifier.localView, V, commonTwoIndexQueryVerifier]
      _ = fieldSymbolDecode (F := F)
          ((Fin.append (fun i => boolSymbol hbits (y i))
            (fun i => Fin.ofBits (π i)))
            (Fin.castLE (inputPadded_proofOracleLength_le_common X hXle)
              (shortQueryPositionOfRandom hlX inputPoint direction pivot
                (structuredHNodes basis hXf)
                (fun j => wrappedDeBruijnLayerSuccessor hlX j)
                (fun _ x => x)
                (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
                  (by omega) j.1 x) rX s))) := by
        rw [hquery]
      _ = some (bundledFieldOracle assignment constraint
          (canonicalLinePoint direction pivot rX.lowLine t)
          (assignmentSlot ⟨0, hlX⟩)) := by
        simpa [s, shortQueryPositionOfRandom, proximityQueryPosition] using
          hdecode (canonicalLinePoint direction pivot rX.lowLine t)
            (assignmentSlot ⟨0, hlX⟩)
  have hlocal' :
      mixedSymbolAnswer hbits
          ((symbolQueryLift V hbits).localView X y π R q) =
        localWord (e s) := by
    simpa [commonRepeatedView] using hlocal
  calc
    fieldSymbolDecode (F := F) (localWord (e s)) =
        fieldSymbolDecode (F := F)
          (mixedSymbolAnswer hbits
            ((symbolQueryLift V hbits).localView X y π R q)) := by
      rw [hlocal']
    _ = some (bundledFieldOracle assignment constraint
        (canonicalLinePoint direction pivot rX.lowLine t)
        (assignmentSlot ⟨0, hlX⟩)) := hsource

theorem commonTwoIndex_candidateInputReadback_eq_corrected
    {n B f answerBits : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (A : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      MvPolynomial (Fin 1) F)
    (correctedWord : Fin n → Fin 2)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let rX : AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot :=
      projectAlgebraicTestRandom pivot hlX R
    let inputPoint : Fin n → (Fin (0 + 1) → F) :=
      commonTwoIndexInputPoint basis hBf hB X
    let hinj : Function.Injective inputPoint :=
      commonTwoIndexInputPoint_injective basis hBf hB X
    let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
    let e := shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX
    (∀ i : proximityInputSlot direction pivot rX.lowLine inputPoint, ∀ t : F,
      inputPoint i.1 = canonicalLinePoint direction pivot rX.lowLine t →
      correctedWord i.1 =
        if zmodTwoToBool (basis.repr
          ((canonicalLineRestriction rX.lowLine.2.1 (direction rX.lowLine.1)
            (A ⟨0, commonTwoIndexLayerPos X⟩)).eval t) ⟨2, by omega⟩)
        then 1 else 0) →
    ∀ (localView : Fin N → Fin (2 ^ answerBits)) (p : Polynomial F),
      (∀ i : proximityInputSlot direction pivot rX.lowLine inputPoint, ∀ t : F,
        inputPoint i.1 = canonicalLinePoint direction pivot rX.lowLine t →
          ∃ b : Fin 2,
            structuredBasisCoordinateValue basis ⟨2, by omega⟩ (p.eval t) =
                binaryFieldValue b ∧
              localView (e (Sum.inr (Sum.inr i))) = binarySymbolEncode hbits b) →
      ∀ i : proximityInputSlot direction pivot rX.lowLine inputPoint, ∀ t : F,
        inputPoint i.1 = canonicalLinePoint direction pivot rX.lowLine t →
        p = canonicalLineRestriction rX.lowLine.2.1 (direction rX.lowLine.1)
          (A ⟨0, commonTwoIndexLayerPos X⟩) →
        localView (e (Sum.inr (Sum.inr i))) =
          binarySymbolEncode hbits (correctedWord i.1) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let inputPoint : Fin n → (Fin (0 + 1) → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  have hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
  let e := shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX
  intro hcorrected localView p hread i t hpoint hp
  obtain ⟨b, hcoord, hview⟩ := hread i t hpoint
  have hcoord' := hcoord
  rw [hp] at hcoord'
  have hmap : algebraMap (ZMod 2) F
      (basis.repr
        ((canonicalLineRestriction rX.lowLine.2.1 (direction rX.lowLine.1)
          (A ⟨0, commonTwoIndexLayerPos X⟩)).eval t) ⟨2, by omega⟩) =
      algebraMap (ZMod 2) F (if b = 0 then 0 else 1) := by
    simpa [structuredBasisCoordinateValue, binaryFieldValue] using hcoord'
  have hrepr : basis.repr
      ((canonicalLineRestriction rX.lowLine.2.1 (direction rX.lowLine.1)
        (A ⟨0, commonTwoIndexLayerPos X⟩)).eval t) ⟨2, by omega⟩ =
      if b = 0 then 0 else 1 :=
    FaithfulSMul.algebraMap_injective (ZMod 2) F hmap
  have hbbool : zmodTwoToBool (basis.repr
      ((canonicalLineRestriction rX.lowLine.2.1 (direction rX.lowLine.1)
        (A ⟨0, commonTwoIndexLayerPos X⟩)).eval t) ⟨2, by omega⟩) =
      if b = 0 then false else true := by
    rw [hrepr]
    fin_cases b <;> simp [zmodTwoToBool]
  have hb : correctedWord i.1 = b := by
    rw [hcorrected i t hpoint, hbbool]
    fin_cases b <;> simp
  rw [hb]
  exact hview

theorem commonTwoIndex_mixedCandidate_repeated_decode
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
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (c : Fin (factorialQueryCount
      (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) + 2 * Fintype.card F)) →
      MixedQueryAnswer answerBits)
    (hc : c ∈ exactWeightedAcceptingBaseCandidates
      (symbolQueryLift
        (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
          basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits) X R) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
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
    let slotEquiv := commonTwoIndexSlotEquiv basis hBf hB direction pivot X R
    ∃ localView : Fin N → Fin (2 ^ answerBits),
      shortQueryAccepts basis hh4 inputPoint hbits assignmentDegree
        constraintDegree degreeBound (structuredHNodes basis hXf) direction pivot
        (structuredEdgeRule₀ basis hh4)
        (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) rX
        (fun s => localView (slotEquiv s)) ∧
      (∀ q, mixedSymbolAnswer hbits (c q) = commonRepeatedView hRepeat localView q) := by
  dsimp
  let V := symbolQueryLift
    (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
      (constraintDegree := constraintDegree) (degreeBound := degreeBound)
      basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
  have hc' : V.acceptLocal X R c ∧ V.queryCompatible X R c := by
    exact (Finset.mem_filter.mp hc).2
  have hacc := hc'.1
  change
    (∀ q, mixedAnswerCompatible
      (symbolQueryTarget
        (commonTwoIndexQueryPosition basis hBf hB direction pivot X R q)) (c q)) ∧
      commonTwoIndexAccepts (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB X
        hGateCardCommon
        hbits direction pivot R
        (fun q => mixedSymbolAnswer hbits (c q)) at hacc
  have hcommon := hacc.2
  unfold commonTwoIndexAccepts at hcommon
  rcases hcommon with ⟨localView, hlocal, hdecode⟩
  exact ⟨localView, hlocal, hdecode⟩

theorem commonTwoIndex_mixedCandidate_repeated_input_readback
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
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (c : Fin (factorialQueryCount
      (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) + 2 * Fintype.card F)) →
      MixedQueryAnswer answerBits)
    (hc : c ∈ exactWeightedAcceptingBaseCandidates
      (symbolQueryLift
        (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
          basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits) X R) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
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
    ∃ localView : Fin N → Fin (2 ^ answerBits),
      ∃ p : Polynomial F,
        shortQueryAccepts basis hh4 inputPoint hbits assignmentDegree
          constraintDegree degreeBound (structuredHNodes basis hXf) direction pivot
          (structuredEdgeRule₀ basis hh4)
          (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) rX
          (fun s => localView
            ((shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX) s)) ∧
        (∀ (i : proximityInputSlot direction pivot rX.lowLine inputPoint) (t : F),
          inputPoint i.1 = canonicalLinePoint direction pivot rX.lowLine t →
            ∃ b : Fin 2,
              structuredBasisCoordinateValue basis ⟨2, by omega⟩ (p.eval t) =
                  binaryFieldValue b ∧
                localView
                    ((shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX)
                      (Sum.inr (Sum.inr i))) = binarySymbolEncode hbits b) ∧
        (∀ q, mixedSymbolAnswer hbits (c q) = commonRepeatedView hRepeat localView q) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  have hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  have hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
    dsimp [N, M, inputPoint, rX]
    exact shortQuerySlot_instance_repeat_to_common hXle
      inputPoint hinj direction pivot rX
  let e := shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX
  obtain ⟨localView, hlocal, hdecode⟩ :=
    commonTwoIndex_mixedCandidate_repeated_decode
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot X R c hc
  have hslotEquiv :
      commonTwoIndexSlotEquiv basis hBf hB direction pivot X R = e := by
    dsimp [commonTwoIndexSlotEquiv, e, inputPoint, hinj, hXf, rX]
  have haccept :
      shortQueryAccepts basis hh4 inputPoint hbits assignmentDegree
        constraintDegree degreeBound (structuredHNodes basis hXf) direction pivot
        (structuredEdgeRule₀ basis hh4)
        (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) rX
        (fun s => localView (e s)) := by
    simpa [hslotEquiv, e] using hlocal
  obtain ⟨p, hp⟩ := shortQueryAccepts_localProximityInputReadback
    basis hh4 inputPoint hbits assignmentDegree constraintDegree degreeBound
      (structuredHNodes basis hXf) direction pivot
      (structuredEdgeRule₀ basis hh4)
      (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) rX
      (fun s => localView (e s)) haccept
  exact ⟨localView, p, haccept, hp, hdecode⟩

theorem commonTwoIndex_mixedCandidate_repeated_corrected_input_readback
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
    (A : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      MvPolynomial (Fin 1) F)
    (correctedWord : Fin n → Fin 2)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (c : Fin (factorialQueryCount
      (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) + 2 * Fintype.card F)) →
      MixedQueryAnswer answerBits)
    (hc : c ∈ exactWeightedAcceptingBaseCandidates
      (symbolQueryLift
        (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
          basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits) X R) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let rX : AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot :=
      projectAlgebraicTestRandom pivot hlX R
    let inputPoint : Fin n → (Fin (0 + 1) → F) :=
      commonTwoIndexInputPoint basis hBf hB X
    let hinj : Function.Injective inputPoint :=
      commonTwoIndexInputPoint_injective basis hBf hB X
    let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
    let e := shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX
    (∀ i : proximityInputSlot direction pivot rX.lowLine inputPoint, ∀ t : F,
      inputPoint i.1 = canonicalLinePoint direction pivot rX.lowLine t →
      correctedWord i.1 =
        if zmodTwoToBool (basis.repr
          ((canonicalLineRestriction rX.lowLine.2.1 (direction rX.lowLine.1)
            (A ⟨0, commonTwoIndexLayerPos X⟩)).eval t) ⟨2, by omega⟩)
        then 1 else 0) →
    ∃ localView : Fin N → Fin (2 ^ answerBits),
      ∃ p : Polynomial F,
        ∀ i : proximityInputSlot direction pivot rX.lowLine inputPoint, ∀ t : F,
          inputPoint i.1 = canonicalLinePoint direction pivot rX.lowLine t →
          p = canonicalLineRestriction rX.lowLine.2.1 (direction rX.lowLine.1)
            (A ⟨0, commonTwoIndexLayerPos X⟩) →
          localView (e (Sum.inr (Sum.inr i))) =
            binarySymbolEncode hbits (correctedWord i.1) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let inputPoint : Fin n → (Fin (0 + 1) → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  have hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  have hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
    dsimp [N, M, inputPoint, rX]
    exact shortQuerySlot_instance_repeat_to_common hXle
      inputPoint hinj direction pivot rX
  let e := shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX
  intro hcorrected
  obtain ⟨localView, p, ⟨_haccept, hread, _hdecode⟩⟩ :=
    commonTwoIndex_mixedCandidate_repeated_input_readback
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      X R c hc
  refine ⟨localView, p, ?_⟩
  exact commonTwoIndex_candidateInputReadback_eq_corrected
    basis hh4 hBf hB hbits direction pivot X A correctedWord R
    hcorrected localView p hread

/-- The weighted proof relative distance between the common verifier's local view and a candidate
view `c` equals the relative distance on the proof-tagged local slots between some local word and
some local candidate. -/
theorem commonTwoIndex_weightedProofRelativeDistance_eq_local_repeated
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (hProof : 0 < proofRepeat)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (y : Fin n → Bool)
    (π : Fin (proofOracleLength F (5 * B) 1) → Fin answerBits → Bool)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (c : Fin (factorialQueryCount
      (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) + 2 * Fintype.card F)) →
      MixedQueryAnswer answerBits)
    (hc : c ∈ exactWeightedAcceptingBaseCandidates
      (symbolQueryLift
        (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
          basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits) X R) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let rX : AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot :=
      projectAlgebraicTestRandom pivot hlX R
    let inputPoint : Fin n → (Fin 1 → F) :=
      commonTwoIndexInputPoint basis hBf hB X
    let hinj : Function.Injective inputPoint :=
      commonTwoIndexInputPoint_injective basis hBf hB X
    let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
    let e := shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX
    ∃ localWord candidateLocal : Fin N → Fin (2 ^ answerBits),
      weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat)
          (symbolQueryLift
            (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
              (constraintDegree := constraintDegree) (degreeBound := degreeBound)
              basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits)
          X R
          ((symbolQueryLift
            (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
              (constraintDegree := constraintDegree) (degreeBound := degreeBound)
              basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits).localView
            X y π R) c =
        ((Finset.univ.filter (fun i : Fin N =>
          localProofTag (e.symm i) ∧ localWord i ≠ candidateLocal i)).card : ℝ) /
          (Finset.univ.filter (fun i : Fin N => localProofTag (e.symm i))).card := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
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
  let QV := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let MV := symbolQueryLift QV hbits
  let P : Fin N → Prop := fun i => localProofTag (e.symm i)
  let : DecidablePred P := fun i => Classical.propDecidable (P i)
  have hQ : 0 < factorialQueryCount M := by
    dsimp [factorialQueryCount]
    exact Nat.factorial_pos _
  have hprod : 0 < N * factorialQueryRepeat M N := by
    rw [hRepeat]
    exact hQ
  have ht : 0 < factorialQueryRepeat M N :=
    Nat.pos_of_mul_pos_left hprod
  obtain ⟨uLocal, hUDecode⟩ :=
    commonTwoIndex_mixedLocalView_repeated_decode
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      X y π R
  obtain ⟨cLocal, _hcLocal, hCDecode⟩ :=
    commonTwoIndex_mixedCandidate_repeated_decode
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      X R c hc
  have hP : ∀ q, mixedQueryTargetIsProof
      (symbolQueryTarget (QV.query X R q)) ↔
        P (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
    intro q
    have hqLocal :
        commonTwoIndexQuerySlot basis hBf hB direction pivot X R q =
          e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
      rfl
    have htag := commonTwoIndex_queryTarget_isProof_iff basis hBf hB direction pivot X R q
    rw [hqLocal] at htag
    change mixedQueryTargetIsProof
        (symbolQueryTarget (QV.query X R q)) ↔
      localProofTag (e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1) at htag
    exact htag
  have hUCompat : ∀ q, mixedAnswerCompatible
      (symbolQueryTarget (QV.query X R q))
      (MV.localView X y π R q) := by
    intro q
    exact symbolQueryLift_localView_compatible QV hbits X y π R q
  have hc' : MV.acceptLocal X R c ∧ MV.queryCompatible X R c := by
    exact (Finset.mem_filter.mp hc).2
  have hCCompat : ∀ q, mixedAnswerCompatible
      (symbolQueryTarget (QV.query X R q))
      (c q) := by
    intro q
    exact (hc'.1).1 q
  have hUDecode' : ∀ q, mixedSymbolAnswer hbits
      (MV.localView X y π R q) = uLocal
        (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
    intro q
    simpa only [commonRepeatedView] using hUDecode q
  have hCDecode' : ∀ q, mixedSymbolAnswer hbits (c q) = cLocal
      (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
    intro q
    simpa [commonRepeatedView] using hCDecode q
  have hPcard : 0 < (Finset.univ.filter P).card := by
    let S := shortQuerySlotOfRandom inputPoint direction pivot rX
    let s : S := Sum.inl (Sum.inl (Sum.inl ⟨⟨0, hlX⟩, 0⟩))
    have hs : localProofTag s := by
      simp [s, localProofTag]
    have hPes : P (e s) := by
      change localProofTag (e.symm (e s))
      rw [e.symm_apply_apply]
      exact hs
    apply Finset.card_pos.mpr
    exact ⟨e s, by simp [hPes]⟩
  refine ⟨uLocal, cLocal, ?_⟩
  apply weightedProofRelativeDistance_eq_local_repeated
    (V := MV) (x := X) (R := R) (P := P)
    (T := fun q => symbolQueryTarget (QV.query X R q))
    hRepeat (fun _ => rfl) hP ht hProof hbits
    (MV.localView X y π R) c uLocal cLocal hUCompat hCCompat hUDecode' hCDecode' hPcard

/-- When some local slot is input-tagged, the weighted input relative distance between the common
verifier's local view and a candidate view `c` equals the relative distance on the input-tagged
local slots between some local word and some local candidate. -/
theorem commonTwoIndex_weightedInputRelativeDistance_eq_local_repeated
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (hInput : 0 < inputRepeat)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (y : Fin n → Bool)
    (π : Fin (proofOracleLength F (5 * B) 1) → Fin answerBits → Bool)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (c : Fin (factorialQueryCount
      (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) + 2 * Fintype.card F)) →
      MixedQueryAnswer answerBits)
    (hc : c ∈ exactWeightedAcceptingBaseCandidates
      (symbolQueryLift
        (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
          basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits) X R) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let rX : AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot :=
      projectAlgebraicTestRandom pivot hlX R
    let inputPoint : Fin n → (Fin 1 → F) :=
      commonTwoIndexInputPoint basis hBf hB X
    let hinj : Function.Injective inputPoint :=
      commonTwoIndexInputPoint_injective basis hBf hB X
    let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
    let e := shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX
    0 < (Finset.univ.filter (fun i : Fin N => localInputTag (e.symm i))).card →
    ∃ localWord candidateLocal : Fin N → Fin (2 ^ answerBits),
      weightedInputRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat)
          (symbolQueryLift
            (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
              (constraintDegree := constraintDegree) (degreeBound := degreeBound)
              basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits)
          X R
          ((symbolQueryLift
            (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
              (constraintDegree := constraintDegree) (degreeBound := degreeBound)
              basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits).localView
            X y π R) c =
        ((Finset.univ.filter (fun i : Fin N =>
          localInputTag (e.symm i) ∧ localWord i ≠ candidateLocal i)).card : ℝ) /
          (Finset.univ.filter (fun i : Fin N => localInputTag (e.symm i))).card := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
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
  let QV := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let MV := symbolQueryLift QV hbits
  let P : Fin N → Prop := fun i => localInputTag (e.symm i)
  let : DecidablePred P := fun i => Classical.propDecidable (P i)
  have hQ : 0 < factorialQueryCount M := by
    dsimp [factorialQueryCount]
    exact Nat.factorial_pos _
  have hprod : 0 < N * factorialQueryRepeat M N := by
    rw [hRepeat]
    exact hQ
  have ht : 0 < factorialQueryRepeat M N :=
    Nat.pos_of_mul_pos_left hprod
  obtain ⟨uLocal, hUDecode⟩ :=
    commonTwoIndex_mixedLocalView_repeated_decode
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      X y π R
  obtain ⟨cLocal, _hcLocal, hCDecode⟩ :=
    commonTwoIndex_mixedCandidate_repeated_decode
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      X R c hc
  have hP : ∀ q, mixedQueryTargetIsInput
      (symbolQueryTarget (QV.query X R q)) ↔
        P (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
    intro q
    have hqLocal :
        commonTwoIndexQuerySlot basis hBf hB direction pivot X R q =
          e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
      rfl
    have htag := commonTwoIndex_queryTarget_isInput_iff basis hBf hB direction pivot X R q
    rw [hqLocal] at htag
    change mixedQueryTargetIsInput
        (symbolQueryTarget (QV.query X R q)) ↔
      localInputTag (e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1) at htag
    exact htag
  have hUCompat : ∀ q, mixedAnswerCompatible
      (symbolQueryTarget (QV.query X R q))
      (MV.localView X y π R q) := by
    intro q
    exact symbolQueryLift_localView_compatible QV hbits X y π R q
  have hc' : MV.acceptLocal X R c ∧ MV.queryCompatible X R c := by
    exact (Finset.mem_filter.mp hc).2
  have hCCompat : ∀ q, mixedAnswerCompatible
      (symbolQueryTarget (QV.query X R q)) (c q) := by
    intro q
    exact (hc'.1).1 q
  have hUDecode' : ∀ q, mixedSymbolAnswer hbits
      (MV.localView X y π R q) = uLocal
        (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
    intro q
    simpa only [commonRepeatedView] using hUDecode q
  have hCDecode' : ∀ q, mixedSymbolAnswer hbits (c q) = cLocal
      (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1 := by
    intro q
    simpa [commonRepeatedView] using hCDecode q
  intro hPcard
  refine ⟨uLocal, cLocal, ?_⟩
  apply weightedInputRelativeDistance_eq_local_repeated
    (V := MV) (x := X) (R := R) (P := P)
    (T := fun q => symbolQueryTarget (QV.query X R q))
    hRepeat (fun _ => rfl) hP ht hInput hbits
    (MV.localView X y π R) c uLocal cLocal hUCompat hCCompat hUDecode' hCDecode' hPcard

/-- The proof carrier of the repeat-weighted common verifier has
`proofRepeat * (factorial repetition count) * (Aalg + |F|)` elements. -/
theorem commonTwoIndex_weightedProofCarrier_card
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
    (X : CircuitValueInput n)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    (weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      V X R).card =
      proofRepeat * factorialQueryRepeat
          (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
            2 * Fintype.card F)
          (Nat.card (shortQuerySlotOfRandom
            (commonTwoIndexInputPoint basis hBf hB X) direction pivot
            (projectAlgebraicTestRandom
              (h := Fintype.card (Fin (RouteDimension
                (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
              pivot (commonTwoIndexLayerPos X) R))) *
        (Fintype.card (algebraicQuerySlot F
          (5 * RouteDimension
            (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) 0
          (Fintype.card (Fin
            (RouteDimension
              (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))) +
          Fintype.card F) := by
  classical
  dsimp
  let V := symbolQueryLift
    (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
      (constraintDegree := constraintDegree) (degreeBound := degreeBound)
      basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
  have hcarrier := commonTwoIndex_weightedProofCarrier_eq_filter
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    basis hh4 hBf hB hGateCardCommon hbits direction pivot X R
  have hcopy := card_filter_proof_copies
    (Q := factorialQueryCount
      (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) + 2 * Fintype.card F))
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    (fun q => localProofTag (commonTwoIndexQuerySlot basis hBf hB direction pivot X R q))
  have hlocal := commonTwoIndex_card_filter_localProofTag basis hBf hB direction pivot X R
  rw [hcarrier, hcopy, hlocal]
  ring

/-- The input carrier of the repeat-weighted common verifier has
`inputRepeat * (factorial repetition count) * |proximity input slot|` elements. -/
theorem commonTwoIndex_weightedInputCarrier_card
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
    (X : CircuitValueInput n)
    (R : PCP.BGHSV04.AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    (weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      V X R).card =
      inputRepeat * factorialQueryRepeat
          (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
            2 * Fintype.card F)
          (Nat.card (shortQuerySlotOfRandom
            (commonTwoIndexInputPoint basis hBf hB X) direction pivot
            (projectAlgebraicTestRandom
              (h := Fintype.card (Fin (RouteDimension
                (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
              pivot (commonTwoIndexLayerPos X) R))) *
        Nat.card (proximityInputSlot direction pivot
          (projectAlgebraicTestRandom
            (h := Fintype.card (Fin (RouteDimension
              (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
            pivot (commonTwoIndexLayerPos X) R).lowLine
          (commonTwoIndexInputPoint basis hBf hB X)) := by
  classical
  dsimp
  let V := symbolQueryLift
    (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
      (constraintDegree := constraintDegree) (degreeBound := degreeBound)
      basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
  have hcarrier := commonTwoIndex_weightedInputCarrier_eq_filter
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    basis hh4 hBf hB hGateCardCommon hbits direction pivot X R
  have hcopy := card_filter_input_copies
    (Q := factorialQueryCount
      (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) + 2 * Fintype.card F))
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    (fun q => localInputTag (commonTwoIndexQuerySlot basis hBf hB direction pivot X R q))
  have hlocal := commonTwoIndex_card_filter_localInputTag basis hBf hB direction pivot X R
  rw [hcarrier, hcopy, hlocal]
  ring

end
end FanoutCircuit
