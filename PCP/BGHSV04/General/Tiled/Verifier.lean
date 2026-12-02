import PCP.BGHSV04.General.FullCarrier.Basic
import PCP.BGHSV04.General.Tiled.Carrier

/-!
# The general-`m` full verifier with fixed-width input queries

The analogue of the repeated verifier `bundledPhysicalGeneralFullQueryVerifierRep` of
`PCP.BGHSV04.General.FullCarrier.Basic`, with the input-side repetition
`Fin rep × proximityInputSlot` replaced by the line-independent tiling
`proximityInputSlotTiled w`.

This simplifies two things.

* The query slot type `bundledPhysicalGeneralFullQuerySlotTiled w F h` is a plain `Fintype` that
  does not depend on the sampled random string and needs no injectivity hypothesis `hinj`, so its
  enumeration `bundledPhysicalGeneralFullQuerySlotTiled_equivFin` is just `Fintype.equivFin`.
* The input clause of the proximity test is stated at the global input coordinate
  `proximityInputTileIndex w hK … i : Fin K` rather than at an element of the line's own slot, so
  the predicate is defined on every line. On a line whose input slot is empty every tiled position
  addresses coordinate `0`, which does not lie on the line, so the clause's hypothesis
  `inputPoint 0 = canonicalLinePoint … t` fails for every `t` and the clause is vacuous, as the
  repeated clause is when the slot is empty.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC

noncomputable section

instance instFintypeBundledPhysicalGeneralFullQuerySlotTiled (w : ℕ) (F : Type) [Field F]
    [Fintype F] [DecidableEq F] (h : ℕ) :
    Fintype (bundledPhysicalGeneralFullQuerySlotTiled w F h) := by
  dsimp [bundledPhysicalGeneralFullQuerySlotTiled, proximityQuerySlotTiled]
  infer_instance

/-- The enumeration of the tiled query slot type by `Fin` of its cardinality, used to repeat
the queries to a uniform arity. Compare `bundledPhysicalGeneralFullQuerySlot_equivFinRep`, which
needs `hinj` for the repeated slot type to be finite. -/
def bundledPhysicalGeneralFullQuerySlotTiled_equivFin (w : ℕ) (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (h : ℕ) :
    bundledPhysicalGeneralFullQuerySlotTiled w F h ≃
      Fin (Nat.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) :=
  (Fintype.equivFin _).trans
    ((Fin.castOrderIso (Nat.card_eq_fintype_card
      (α := bundledPhysicalGeneralFullQuerySlotTiled w F h))).symm.toEquiv)

/-- The factorial repetition of a tiled local view: query `q` reads the view at the slot that
`q` is a copy of, under `Fin (N · t) ≃ Fin N × Fin t`. -/
def bundledPhysicalGeneralFullRepeatedViewTiled (w : ℕ)
    {F : Type} {A : Type*} [Field F] [Fintype F] [DecidableEq F] {h t : ℕ}
    (hRepeat : Nat.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) * t =
      factorialQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h))
    (view : bundledPhysicalGeneralFullQuerySlotTiled w F h → A)
    (q : Fin (factorialQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h))) : A :=
  view ((bundledPhysicalGeneralFullQuerySlotTiled_equivFin w F h).symm
    ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1))

/-- The factorial repetition of the tiled query position map: query `q` is sent to the proof or
input position that `bundledPhysicalGeneralFullQueryPositionTiled` assigns to the slot `q` is a
copy of. -/
def bundledPhysicalGeneralFullRepeatedPositionTiled (w : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n h t : ℕ} (hK : 0 < K)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (R : GeneralTestRandom F Y l n h pivot)
    (hRepeat : Nat.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) * t =
      factorialQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h))
    (q : Fin (factorialQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h))) :
    Fin (K + bundledProofLength F (n + 1)) :=
  bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes inputPoint R
    ((bundledPhysicalGeneralFullQuerySlotTiled_equivFin w F h).symm
      ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1))

/-- **The tiled proximity test.**  The local view passes if there is a polynomial `p` of degree
at most `degreeBound` such that at every line parameter `t` the field symbol decodes to a bundle
whose assignment slot is `p(t)`, and every tiled input position whose addressed input point is the
line point at parameter `t` holds the binary symbol of basis coordinate `2` of `p(t)`. Compare
`bundledPhysicalGeneralProximityAcceptsRep`; positions addressing the same coordinate are
constrained identically, as the `rep` copies are there. -/
def bundledPhysicalGeneralProximityAcceptsTiled (w : ℕ)
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {Y : Type*} [Fintype Y]
    {f K l n bundleBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ bundleBits) (degreeBound : ℕ)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (view : proximityQuerySlotTiled w F → Fin (2 ^ bundleBits)) : Prop :=
  ∃ p : Polynomial F,
    p.natDegree ≤ degreeBound ∧
      (∀ t : F,
        ∃ bundle : bundledProofAlphabet F l (n + 1),
          fieldSymbolDecode (view (Sum.inl t)) = some bundle ∧
            bundle (assignmentSlot ⟨0, hl⟩) = p.eval t) ∧
      (∀ (i : proximityInputSlotTiled w) (t : F),
        inputPoint (proximityInputTileIndex w hK direction pivot line inputPoint i) =
            canonicalLinePoint direction pivot line t →
          ∃ b : Fin 2,
            structuredBasisCoordinateValue basis ⟨2, by omega⟩ (p.eval t) =
                binaryFieldValue b ∧
              view (Sum.inr i) = binarySymbolEncode hbits b)

/-- The local acceptance predicate of the tiled verifier: the binary test
`bundledPhysicalGeneralBinaryAccepts` on the field-query part of the view and the tiled proximity
test on the line-and-input part. -/
def bundledPhysicalGeneralFullAcceptsTiled (w : ℕ)
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {Y : Type*} [Fintype Y]
    {f K l n h bundleBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ bundleBits)
    (shiftHeight assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (R : GeneralTestRandom F Y l n h pivot)
    (view : bundledPhysicalGeneralFullQuerySlotTiled w F h → Fin (2 ^ bundleBits)) : Prop :=
  bundledPhysicalGeneralBinaryAccepts pivot shiftHeight assignmentDegree constraintDegree nodes
      nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1 (fun q => view (Sum.inl q)) ∧
    bundledPhysicalGeneralProximityAcceptsTiled w basis hh4 hl hK inputPoint hbits degreeBound
      direction pivot R.1.lowLine (fun q => view (Sum.inr q))

/-- **The fixed-arity tiled full verifier**, before the bit-level error-correcting-code
expansion. It queries the factorial repetition of the tiled query positions and accepts a view
that is the factorial repetition of a local view satisfying
`bundledPhysicalGeneralFullAcceptsTiled`. Its query count
`factorialQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h)` is built from the exact
slot count (`bundledPhysicalGeneralFullQuerySlotTiled_card`). Compare
`bundledPhysicalGeneralFullQueryVerifierRep`. -/
def bundledPhysicalGeneralFullQueryVerifierTiled (w : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F) :
    PCP.QueryPCPVerifier Unit (K + bundledProofLength F (n + 1)) bundleBits
      (factorialQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h))
      (GeneralTestRandom F Y l n h pivot) where
  query := fun _ R q =>
    bundledPhysicalGeneralFullRepeatedPositionTiled w hK direction pivot nodes inputPoint R
      (bundledPhysicalGeneralFullQuerySlotTiled_repeat_spec w F h) q
  acceptLocal := fun _ R view =>
    ∃ localView : bundledPhysicalGeneralFullQuerySlotTiled w F h → Fin (2 ^ bundleBits),
      bundledPhysicalGeneralFullAcceptsTiled w basis hh4 hl hK inputPoint hbits shiftHeight
        assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
        edgeNudge edgeRule₀ edgeRule₁ R localView ∧
      ∀ q, view q = bundledPhysicalGeneralFullRepeatedViewTiled w
        (bundledPhysicalGeneralFullQuerySlotTiled_repeat_spec w F h) localView q
  validProof := fun _ proof =>
    ∃ input : Fin K → Fin (2 ^ bundleBits),
      proof = Fin.append input
        (bundledPhysicalBinaryProof hcard shiftHeight assignment constraint)

/-- The tiled full verifier lifted to mixed symbol queries (`symbolQueryLift`); the bit-level
error-correcting-code construction is applied to this verifier. -/
def bundledPhysicalGeneralSymbolQueryVerifierTiled (w : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F) :=
  symbolQueryLift
    (bundledPhysicalGeneralFullQueryVerifierTiled w
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits
      shiftHeight nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
      assignment constraint) hbits

/-- The set of local views on the tiled query slot type, before repetition, that satisfy the
tiled local acceptance predicate on random string `R`. -/
def bundledPhysicalGeneralFullAcceptingCodeTiled (w : ℕ)
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {Y : Type*} [Fintype Y]
    {f K l n h bundleBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ bundleBits)
    (shiftHeight assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (R : GeneralTestRandom F Y l n h pivot) :
    Set (bundledPhysicalGeneralFullQuerySlotTiled w F h → Fin (2 ^ bundleBits)) :=
  {view | bundledPhysicalGeneralFullAcceptsTiled w basis hh4 hl hK inputPoint hbits shiftHeight
    assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
    edgeNudge edgeRule₀ edgeRule₁ R view}

/-- A zero polynomial and zero input symbols give a tiled Proximity-accepting local word. -/
theorem bundledPhysicalGeneralProximityAcceptsTiled_nonempty (w : ℕ)
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {Y : Type*} [Fintype Y]
    {f K l n bundleBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ bundleBits) (degreeBound : ℕ)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits) :
    ∃ view : proximityQuerySlotTiled w F → Fin (2 ^ bundleBits),
      bundledPhysicalGeneralProximityAcceptsTiled w basis hh4 hl hK inputPoint hbits degreeBound
        direction pivot line view := by
  let view : proximityQuerySlotTiled w F → Fin (2 ^ bundleBits) := fun q =>
    match q with
    | Sum.inl _ => fieldSymbolEncode hcard (fun _ => (0 : F))
    | Sum.inr _ => binarySymbolEncode hbits 0
  refine ⟨view, 0, by simp, ?_, ?_⟩
  · intro t
    exact ⟨fun _ => (0 : F), fieldSymbolDecode_encode hcard _, by simp⟩
  · intro i t _
    refine ⟨0, ?_, ?_⟩
    · simp [structuredBasisCoordinateValue, binaryFieldValue]
    · simp [view, binarySymbolEncode]

/-- The tiled accepting code is nonempty: an accepting binary-test view and an accepting
proximity-test view on the disjoint parts of the slot type combine into an accepting view. -/
theorem bundledPhysicalGeneralFullAcceptingCodeTiled_nonempty (w : ℕ)
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {Y : Type*} [Fintype Y]
    {f K l n h bundleBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (shiftHeight assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (R : GeneralTestRandom F Y l n h pivot) :
    (bundledPhysicalGeneralFullAcceptingCodeTiled w basis hh4 hl hK inputPoint hbits shiftHeight
      assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
      edgeNudge edgeRule₀ edgeRule₁ R).Nonempty := by
  obtain ⟨physicalView, hphysical⟩ :=
    bundledPhysicalGeneralBinaryAcceptingCode_nonempty hcard pivot shiftHeight assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1
  obtain ⟨proximityView, hproximity⟩ :=
    bundledPhysicalGeneralProximityAcceptsTiled_nonempty w basis hh4 hl hK inputPoint hbits
      degreeBound direction pivot R.1.lowLine hcard
  exact ⟨Sum.elim physicalView proximityView, ⟨hphysical, hproximity⟩⟩

end

end
end PCP.BGHSV04
