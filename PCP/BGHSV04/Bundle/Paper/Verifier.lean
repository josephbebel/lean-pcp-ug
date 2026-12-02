import PCP.BGHSV04.Bundle.Paper.Carrier
import PCP.BGHSV04.Common.UniformCarrier
import PCP.BGHSV04.LowDegree.AverageAssembly

/-!
# Query interface for the Equation (5) bundled verifier

This file defines the bundled local verifier as a `QueryPCPVerifier`
(`commonTwoIndexPaperBundledQueryVerifier`) and proves its completeness. The local carrier of
`PCP.BGHSV04.Bundle.Paper.Carrier` consists of the complete proof-bundle positions on the sampled
line together with the line's input coordinates. The verifier makes a fixed number
`factorialQueryCount (2 * |F|)` of queries, repeating each carrier slot equally often, and maps
each query to a position of the combined input/proof oracle.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-- The carrier slot read by query `q`, when the `factorialQueryCount (2 * |F|)` queries are
split into blocks of `t` consecutive queries per slot. -/
def paperBundledOneDimensionalRepeatedSlot
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K : ℕ} {pivot : Y → Fin 1}
    (direction : Y → (Fin 1 → F))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    {t : ℕ}
    (hRepeat : Fintype.card (paperBundledOneDimensionalLocalSlot direction pivot line
      assignmentPoint) * t = factorialQueryCount (2 * Fintype.card F))
    (q : Fin (factorialQueryCount (2 * Fintype.card F))) :
    paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint :=
  (paperBundledOneDimensionalLocalSlot_equivFin direction pivot line assignmentPoint).symm
    ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1)

theorem paperBundledOneDimensionalRepeatedSlot_view
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K : ℕ} {pivot : Y → Fin 1} {α : Type*}
    (direction : Y → (Fin 1 → F))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    {t : ℕ}
    (hRepeat : Fintype.card (paperBundledOneDimensionalLocalSlot direction pivot line
      assignmentPoint) * t = factorialQueryCount (2 * Fintype.card F))
    (localView : paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint → α)
    (q : Fin (factorialQueryCount (2 * Fintype.card F))) :
    paperBundledOneDimensionalRepeatedView direction line assignmentPoint hRepeat localView q =
      localView (paperBundledOneDimensionalRepeatedSlot direction line assignmentPoint hRepeat q) := by
  rfl

/-- The position in the combined input/proof oracle of a local carrier slot: a proof slot goes to
the proof position after the `K` input positions, an input slot to its input position. -/
def paperBundledOneDimensionalLocalSlotPosition
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K : ℕ} {pivot : Y → Fin 1}
    (direction : Y → (Fin 1 → F))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (s : paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint) :
    Fin (K + paperBundledProofLength F 1) :=
  match s with
  | Sum.inl p => Fin.natAdd K p.1
  | Sum.inr i => Fin.castAdd (paperBundledProofLength F 1) i.1

@[simp]
theorem paperBundledOneDimensionalLocalSlotPosition_proof
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K : ℕ} {pivot : Y → Fin 1}
    (direction : Y → (Fin 1 → F))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (p : paperBundledOneDimensionalSlot (F := F)) :
    paperBundledOneDimensionalLocalSlotPosition direction line assignmentPoint (Sum.inl p) =
      Fin.natAdd K p.1 := by
  rfl

@[simp]
theorem paperBundledOneDimensionalLocalSlotPosition_input
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K : ℕ} {pivot : Y → Fin 1}
    (direction : Y → (Fin 1 → F))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (i : proximityInputSlot direction pivot line assignmentPoint) :
    paperBundledOneDimensionalLocalSlotPosition direction line assignmentPoint (Sum.inr i) =
      Fin.castAdd (paperBundledProofLength F 1) i.1 := by
  rfl

/-- The honest combined oracle: the given input symbols followed by the bundled binary proof of
the polynomials `assignment` and `constraint`. -/
def paperBundledOneDimensionalCanonicalOracle
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {K l answerBits : ℕ}
    (h : ℕ) (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (input : Fin K → Fin (2 ^ answerBits)) :
    Fin (K + paperBundledProofLength F 1) → Fin (2 ^ answerBits) :=
  combineProof input (paperBundledBinaryProof h hh hcard assignment constraint)

theorem paperBundledOneDimensionalCanonicalOracle_localSlot_readback
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l answerBits : ℕ}
    (h : ℕ) (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (input : Fin K → Fin (2 ^ answerBits))
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (q : paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint) :
    paperBundledOneDimensionalCanonicalOracle (F := F) (l := l) h hh hcard assignment constraint input
        (paperBundledOneDimensionalLocalSlotPosition direction line assignmentPoint q) =
      paperBundledOneDimensionalCanonicalView (F := F) (Y := Y) (K := K) (l := l)
        (answerBits := answerBits) h hh hcard assignment constraint input
        direction pivot line assignmentPoint q := by
  cases q <;>
    simp [paperBundledOneDimensionalCanonicalOracle,
      paperBundledOneDimensionalLocalSlotPosition,
      paperBundledOneDimensionalCanonicalView, paperBundledBinaryProof, combineProof]

theorem paperBundledOneDimensionalCanonicalOracle_repeated_readback
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l answerBits : ℕ}
    (h : ℕ) (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (input : Fin K → Fin (2 ^ answerBits))
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    {t : ℕ}
    (hRepeat : Fintype.card (paperBundledOneDimensionalLocalSlot direction pivot line
      assignmentPoint) * t = factorialQueryCount (2 * Fintype.card F))
    (q : Fin (factorialQueryCount (2 * Fintype.card F))) :
    paperBundledOneDimensionalCanonicalOracle (F := F) (l := l) h hh hcard assignment constraint input
        (paperBundledOneDimensionalLocalSlotPosition direction line assignmentPoint
          (paperBundledOneDimensionalRepeatedSlot direction line assignmentPoint hRepeat q)) =
      paperBundledOneDimensionalRepeatedView direction line assignmentPoint hRepeat
        (paperBundledOneDimensionalCanonicalView (F := F) (Y := Y) (K := K) (l := l)
          (answerBits := answerBits) h hh hcard assignment constraint input
          direction pivot line assignmentPoint) q := by
  change paperBundledOneDimensionalCanonicalOracle (F := F) (l := l) h hh hcard assignment constraint input
      (paperBundledOneDimensionalLocalSlotPosition direction line assignmentPoint
        (paperBundledOneDimensionalRepeatedSlot direction line assignmentPoint hRepeat q)) =
    paperBundledOneDimensionalCanonicalView (F := F) (Y := Y) (K := K) (l := l)
      (answerBits := answerBits) h hh hcard assignment constraint input
      direction pivot line assignmentPoint
      (paperBundledOneDimensionalRepeatedSlot direction line assignmentPoint hRepeat q)
  exact paperBundledOneDimensionalCanonicalOracle_localSlot_readback h hh hcard assignment
    constraint input direction pivot line assignmentPoint _

/-- Acceptance of a repeated local view: `view` is the repetition of some local view on the
carrier of `r.lowLine` that the one-dimensional bundled local test
`paperBundledOneDimensionalAccepts` accepts. -/
def paperBundledOneDimensionalRepeatedAccepts
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {K l h answerBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hl : 0 < l)
    (hRepeat : Fintype.card (paperBundledOneDimensionalLocalSlot direction pivot r.lowLine
      assignmentPoint) * t = factorialQueryCount (2 * Fintype.card F))
    (view : Fin (factorialQueryCount (2 * Fintype.card F)) → Fin (2 ^ answerBits)) : Prop :=
  ∃ localView : paperBundledOneDimensionalLocalSlot direction pivot r.lowLine assignmentPoint →
      Fin (2 ^ answerBits),
    paperBundledOneDimensionalAccepts basis hh4 assignmentPoint hbits assignmentDegree
      constraintDegree degreeBound nodes direction pivot nextLayer gamma₀ gamma₁ edgeRule₀ edgeRule₁ r
      hl localView ∧
      ∀ q, view q = paperBundledOneDimensionalRepeatedView direction r.lowLine assignmentPoint
        hRepeat localView q

theorem paperBundledOneDimensionalRepeatedAccepts_canonical
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {K l h answerBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hl : 0 < l)
    (hRepeat : Fintype.card (paperBundledOneDimensionalLocalSlot direction pivot r.lowLine
      assignmentPoint) * t = factorialQueryCount (2 * Fintype.card F))
    (h : ℕ) (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (input : Fin K → Fin (2 ^ answerBits))
    (haccept : paperBundledOneDimensionalAccepts basis hh4 assignmentPoint hbits
      assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer gamma₀ gamma₁
      edgeRule₀ edgeRule₁ r hl
      (fun q => paperBundledOneDimensionalCanonicalView h hh hcard assignment constraint input
        direction pivot r.lowLine assignmentPoint q)) :
    paperBundledOneDimensionalRepeatedAccepts basis hh4 assignmentPoint hbits
      assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer gamma₀ gamma₁
      edgeRule₀ edgeRule₁ r hl hRepeat
      (fun q => paperBundledOneDimensionalCanonicalOracle (F := F) (l := l) h hh hcard assignment
        constraint input
        (paperBundledOneDimensionalLocalSlotPosition direction r.lowLine assignmentPoint
          (paperBundledOneDimensionalRepeatedSlot direction r.lowLine assignmentPoint hRepeat q))) := by
  refine ⟨fun q => paperBundledOneDimensionalCanonicalView h hh hcard assignment constraint input
    direction pivot r.lowLine assignmentPoint q, haccept, ?_⟩
  intro q
  symm
  simpa using (paperBundledOneDimensionalCanonicalOracle_repeated_readback h hh hcard assignment
    constraint input direction pivot r.lowLine assignmentPoint hRepeat q).symm

theorem paperBundledOneDimensionalProximityAccepts_malformed_bundle_ne
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {K l answerBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (degreeBound : ℕ)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (hl : 0 < l)
    (hdir : direction line.1 (pivot line.1) ≠ 0)
    (view : paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint →
      Fin (2 ^ answerBits))
    (haccept : paperBundledOneDimensionalProximityAccepts basis hh4 assignmentPoint hbits
      degreeBound direction pivot line hl view)
    (p : paperBundledOneDimensionalSlot (F := F))
    (z : Fin (2 ^ answerBits))
    (hbad : paperBundleDecode (A := paperBundleAlphabet F l 1) z = none) :
    view (Sum.inl p) ≠ z := by
  intro hview
  let x : Fin 1 → F := (Fintype.equivFin (Fin 1 → F)).symm p.1
  obtain ⟨t, ht⟩ := canonicalLinePoint_surjective_dim_one direction pivot line hdir x
  have hslot : paperBundledOneDimensionalSlotOfPoint
      (canonicalLinePoint direction pivot line t) = p := by
    apply Subtype.ext
    simp [paperBundledOneDimensionalSlotOfPoint, x, ht]
  obtain ⟨poly, _hdegree, hpoly, _hinput⟩ := haccept
  have hnone : paperBundledOneDimensionalLineFieldView hl direction line assignmentPoint view t =
      none := by
    simp [paperBundledOneDimensionalLineFieldView, hslot, hview, hbad]
  have hpoly' := hpoly t
  rw [hnone] at hpoly'
  cases hpoly'

theorem paperBundledOneDimensionalProximityAccepts_bundle_decode
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {K l answerBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (degreeBound : ℕ)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (hl : 0 < l)
    (hdir : direction line.1 (pivot line.1) ≠ 0)
    (view : paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint →
      Fin (2 ^ answerBits))
    (haccept : paperBundledOneDimensionalProximityAccepts basis hh4 assignmentPoint hbits
      degreeBound direction pivot line hl view) :
    ∀ p : paperBundledOneDimensionalSlot (F := F),
      ∃ z : paperBundleAlphabet F l 1,
        paperBundleDecode (A := paperBundleAlphabet F l 1) (view (Sum.inl p)) = some z := by
  intro p
  let x : Fin 1 → F := (Fintype.equivFin (Fin 1 → F)).symm p.1
  obtain ⟨t, ht⟩ := canonicalLinePoint_surjective_dim_one direction pivot line hdir x
  have hslot : paperBundledOneDimensionalSlotOfPoint
      (canonicalLinePoint direction pivot line t) = p := by
    apply Subtype.ext
    simp [paperBundledOneDimensionalSlotOfPoint, x, ht]
  obtain ⟨poly, _hdegree, hpoly, _hinput⟩ := haccept
  have hfield := hpoly t
  simp only [paperBundledOneDimensionalLineFieldView] at hfield
  rw [hslot] at hfield
  cases hdecode : paperBundleDecode (A := paperBundleAlphabet F l 1) (view (Sum.inl p)) with
  | none => simp [hdecode] at hfield
  | some z => exact ⟨z, rfl⟩

/-- The bundled two-index verifier for Circuit Value as a query verifier. For a circuit input `X`
it projects the randomness to the dimension of the padded circuit, queries every slot of the
local carrier of the sampled line `factorialQueryCount (2 * |F|) / N` times (`N` the carrier
size), and accepts by `paperBundledOneDimensionalRepeatedAccepts` with the structured de Bruijn
layer data of the circuit. -/
noncomputable def commonTwoIndexPaperBundledQueryVerifier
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
    (pivot : Y → Fin 1) :
    QueryPCPVerifier (CircuitValueInput n)
      (n + paperBundledProofLength F 1) answerBits
      (factorialQueryCount (2 * Fintype.card F))
      (AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) where
  query := fun X R q => by
    let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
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
    exact paperBundledOneDimensionalLocalSlotPosition direction rX.lowLine inputPoint
      (paperBundledOneDimensionalRepeatedSlot direction rX.lowLine inputPoint hRepeat q)
  acceptLocal := fun X R view => by
    let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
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
    have hRepeat : N * factorialQueryRepeat (2 * Fintype.card F) N =
        factorialQueryCount (2 * Fintype.card F) := by
      dsimp [N]
      exact paperBundledOneDimensionalLocalSlot_repeat_spec direction pivot rX.lowLine
        inputPoint hinj
    have hXpos : 0 < hX := by
      exact inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2
    exact paperBundledOneDimensionalRepeatedAccepts basis hh4 inputPoint hbits
      assignmentDegree constraintDegree degreeBound (structuredHNodes basis hXf)
      direction pivot (wrappedDeBruijnLayerSuccessor hlX) (fun _ x => x)
      (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) hXpos j.1 x)
      (structuredEdgeRule₀ basis hh4)
      (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon)
      rX hlX hRepeat view
  validProof := fun _ _ => True

/-- Completeness of the bundled two-index verifier: if `y` satisfies the circuit `X` and the input
oracle encodes `y`, then some proof is accepted together with the input for every choice of
randomness. The proof is the bundled binary proof of the canonical assignment and constraint
polynomials. -/
theorem commonTwoIndexPaperBundledQueryVerifier_completeness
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
    (X : CircuitValueInput n)
    (y : ImplicitInput n 1)
    (hy : circuitValueLanguage n X y)
    (input : ImplicitInput n answerBits)
    (hinput : ∀ i, input i = Fin.castLE hbits (y i)) :
    ∃ proof : Fin (paperBundledProofLength F 1) → Fin (2 ^ answerBits),
      ∀ R, (commonTwoIndexPaperBundledQueryVerifier
        (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot).accepts X
        (combineProof input proof) R := by
  let D := PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  have hXf : hX ≤ f := hXle.trans hBf
  let hNF := commonTwoIndexOneInputNodePerVar X
  let hN : 5 ≤ hX := commonTwoIndexRouteDimension_ge_five X
  have hXpos : 0 < hX := by
    exact PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit_routeDimension_pos
      X.2.1 X.1.2
  have hfreqpos : 0 < Fintype.card (Fin hX → ZMod 2) := by
    simp
  let hLpos : 0 < 5 * hX := commonTwoIndexLayerPos X
  let σ : Fin n → Bool := fun i => decide (y i = 1)
  change X.2.1.satByInput
    (fun i => decide (y (Fin.castLE X.1.2 i) = 1)) at hy
  have hD : D.eval σ D.output = true := by
    calc
      D.eval σ D.output = X.2.1.value
          (fun i => σ (Fin.castLE X.1.2 i)) X.2.1.output := by
        simpa [D] using
          (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit_eval_of_input
            X.2.1 X.1.2 σ)
      _ = true := by
        simpa [σ, PCP.Circuit.satByInput] using hy
  have houtput : (fanoutCircuit D).eval σ (fanoutCircuit D).output = true := by
    rw [fanoutCircuit_preserves_function]
    exact hD
  have hGateCardX : Fintype.card ConstantGateType ≤ Fintype.card F :=
    (constantGateType_card_le_common (n := n)).trans hGateCardCommon
  have hcardX : Fintype.card (paperBundleAlphabet F (5 * hX) 1) ≤
      2 ^ answerBits := by
    simpa [D, hX] using hbundle X
  let edge := canonicalFullEdge D hN
  let assignmentTable : Fin (5 * hX) → (Fin (1 * hX) → ZMod 2) →
      (Fin 4 → ZMod 2) := fullAssignmentTableBlock D σ hN edge
  let gateNodes : ConstantGateType → F := canonicalConstantGateNodesOf hGateCardX
  let gateTable : Fin (5 * hX) → (Fin (1 * hX) → ZMod 2) → ConstantGateType :=
    canonicalConstantGateTable D hN
  let rule : ConstantGateType → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) → F := constantGateRule
  let assignment : Fin (5 * hX) → (Fin 1 → F) → F := fun j x =>
    MvPolynomial.aeval x
      (structuredAssignmentInterpolants basis hh4 hXf assignmentTable j)
  let constraint : Fin (5 * hX) → Fin 2 → Fin 2 → (Fin 1 → F) → F :=
    fun j' k b x => structuredConstraintFamily (structuredHNodes basis hXf)
      (structuredCanonicalConstraint₀ basis hh4 hXf hXpos hLpos gateNodes rule gateTable
        assignmentTable)
      (structuredCanonicalConstraint₁ basis hh4 hXf hXpos hLpos gateNodes rule gateTable
        assignmentTable) j' k b x
  have hgate : Set.InjOn gateNodes (Set.univ : Set ConstantGateType) := by
    exact canonicalConstantGateNodesOf_injective hGateCardX
  have hlegal : structuredCktSatLegal (m := 1) (by decide) hXpos hLpos rule gateTable
      assignmentTable := by
    simpa [rule, assignmentTable, edge] using
      (canonicalFullGateTable_constantGateLegal (F := F) D hN σ houtput)
  have hconstraintX : ∀ (_i : Fin (5 * hX)) (j : Fin 2) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            (1 * Fintype.card (Fin hX → ZMod 2))
        else
          ((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            (1 * Fintype.card (Fin hX → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin hX → ZMod 2) - 1) ≤ constraintDegree := by
    intro i j b
    simpa [commonTwoIndexConstraintBound, D, hX] using hconstraint X i j b
  let inputPoint : Fin n → (Fin 1 → F) := commonTwoIndexInputPoint basis hBf hB X
  have hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let proof : Fin (paperBundledProofLength F 1) → Fin (2 ^ answerBits) :=
    paperBundledBinaryProof (Fintype.card (Fin hX → ZMod 2)) hfreqpos hcardX assignment constraint
  refine ⟨proof, ?_⟩
  intro R
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hLpos R
  have hfield₀ := structuredCanonical_algebraicTestFieldAccepts_of_legal
    (F := F) (Y := Y) (Gate := ConstantGateType) (n := 0) (l := 5 * hX)
    basis hh4 hXf hXpos hLpos gateNodes hgate rule gateTable assignmentTable hlegal
    direction pivot rX (hassignment X) hconstraintX
  have hfield : algebraicTestFieldAccepts pivot assignmentDegree constraintDegree
      (structuredHNodes basis hXf) (structuredEdgeRule₀ basis hh4)
      (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) rX
      (algebraicTestFieldView assignment constraint direction pivot
        (structuredHNodes basis hXf) (wrappedDeBruijnLayerSuccessor hLpos)
        (fun _ x => x)
        (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
          hXpos
          j.1 x) rX) := by
    simpa [rX, assignment, constraint, rule, gateNodes, gateTable, assignmentTable,
      edge, commonTwoIndexEdgeRule₁, commonTwoIndexGateRulePolynomial,
      commonTwoIndexGateInterpolants, D, hX] using hfield₀
  have hinputσ : ∀ i : Fin n,
      input i = binarySymbolEncode hbits (if σ i then 1 else 0) := by
    intro i
    calc
      input i = Fin.castLE hbits (y i) := hinput i
      _ = binarySymbolEncode hbits (if σ i then 1 else 0) := by
        have hyval : (y i).val = 0 ∨ (y i).val = 1 := by omega
        rcases hyval with hzero | hone
        · have hzero' : y i = 0 := Fin.ext hzero
          simp [binarySymbolEncode, σ, hzero']
        · have hone' : y i = 1 := Fin.ext hone
          simp [binarySymbolEncode, σ, hone']
  rcases canonicalFullRoute_spec D hN with ⟨hdisj, hsource, hzeroSource, _⟩
  have hprox₀ := twoIndex_structuredProximityAccepts D basis hh4 hXf hNF σ hN edge
    hdisj hsource hzeroSource hbits hcard input hinputσ direction pivot rX.lowLine
    (by simpa [D, hX] using hdegree X)
  rcases hprox₀ with ⟨p, hpdeg, hpline, hpinput⟩
  have hproximity :
      ∃ p : Polynomial F,
        p.natDegree ≤ degreeBound ∧
          (∀ t : F,
            assignment ⟨0, hLpos⟩ (canonicalLinePoint direction pivot rX.lowLine t) = p.eval t) ∧
          (∀ (i : proximityInputSlot direction pivot rX.lowLine
              (commonTwoIndexInputPoint basis hBf hB X)) (t : F),
            commonTwoIndexInputPoint basis hBf hB X i.1 =
                canonicalLinePoint direction pivot rX.lowLine t →
              ∃ b : Fin 2,
                structuredBasisCoordinateValue basis ⟨2, by omega⟩ (p.eval t) =
                    binaryFieldValue b ∧
                  input i.1 = binarySymbolEncode hbits b) := by
    refine ⟨p, hpdeg, ?_, ?_⟩
    · intro t
      simpa [twoIndexProximityView, assignment, assignmentTable, edge,
        fieldSymbolDecode_encode] using hpline t
    · intro i t hi
      simpa [twoIndexProximityView, assignmentTable, edge] using hpinput i t hi
  let N := Fintype.card (paperBundledOneDimensionalLocalSlot direction pivot rX.lowLine inputPoint)
  have hRepeat : N * factorialQueryRepeat (2 * Fintype.card F) N =
      factorialQueryCount (2 * Fintype.card F) := by
    dsimp [N, inputPoint]
    exact paperBundledOneDimensionalLocalSlot_repeat_spec direction pivot rX.lowLine
      inputPoint hinj
  have haccept := paperBundledOneDimensionalAccepts_canonical basis hh4 inputPoint hbits
    assignmentDegree constraintDegree degreeBound (structuredHNodes basis hXf)
    direction pivot (wrappedDeBruijnLayerSuccessor hLpos) (fun _ x => x)
    (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
      hXpos j.1 x)
    (structuredEdgeRule₀ basis hh4) (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon)
    rX hLpos hfreqpos hcardX assignment constraint input hfield hproximity
  have hcanonical := paperBundledOneDimensionalRepeatedAccepts_canonical basis hh4 inputPoint
    hbits assignmentDegree constraintDegree degreeBound (structuredHNodes basis hXf)
    direction pivot (wrappedDeBruijnLayerSuccessor hLpos) (fun _ x => x)
    (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
      hXpos j.1 x)
    (structuredEdgeRule₀ basis hh4) (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon)
    rX hLpos hRepeat (Fintype.card (Fin hX → ZMod 2)) hfreqpos hcardX assignment constraint
      input haccept
  change (commonTwoIndexPaperBundledQueryVerifier
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot).acceptLocal
      X R
      ((commonTwoIndexPaperBundledQueryVerifier
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot).localView
        X (combineProof input proof) R)
  change paperBundledOneDimensionalRepeatedAccepts basis hh4 inputPoint hbits
      assignmentDegree constraintDegree degreeBound (structuredHNodes basis hXf)
      direction pivot (wrappedDeBruijnLayerSuccessor hLpos) (fun _ x => x)
      (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) hXpos j.1 x)
      (structuredEdgeRule₀ basis hh4) (commonTwoIndexEdgeRule₁ basis hh4 X hXf
        hGateCardCommon) rX hLpos hRepeat
      (fun q => combineProof input proof
        (paperBundledOneDimensionalLocalSlotPosition direction rX.lowLine inputPoint
          (paperBundledOneDimensionalRepeatedSlot direction rX.lowLine inputPoint hRepeat q)))
  exact hcanonical

end

end
end PCP.BGHSV04
