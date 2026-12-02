import PCP.BGHSV04.General.BinaryCaseSplit
import PCP.BGHSV04.General.FullCarrier.InputSlot
import PCP.BGHSV04.Verifier.ArityReindex
import PCP.BGHSV04.Verifier.CarrierDistance
import PCP.BGHSV04.Binary.SymbolLift

/-!
# The repeated full query carrier at general ambient dimension

The full query carrier of §8.2–§8.3 for general ambient dimension: the two-line physical
algebraic queries together with the Proximity line and `rep` repeated input slots, where both
proof-side summands address the same bundled proof oracle. The random seed is
`GeneralTestRandom`, which keeps its separate first-axis Zero-Propagation base. The file also
reindexes the carrier to the fixed arity `factorialQueryCount` by repeating each query, and
proves that the full accepting code is nonempty and that its distance dominates the distance of
the physical part.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC

noncomputable section

/-- Physical general-dimensional queries together with the Proximity line and repeated input
queries. -/
abbrev bundledPhysicalGeneralFullQuerySlotRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n h : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (R : GeneralTestRandom F Y l n h pivot) : Type :=
  bundledPhysicalGeneralQuerySlot F h ⊕
    proximityQuerySlotRep rep direction pivot R.1.lowLine inputPoint

/-- An upper bound, independent of the random seed, for the size of the full carrier. -/
abbrev bundledPhysicalGeneralFullQueryCountRep (rep : ℕ)
    (F : Type*) [Fintype F] (h : ℕ) : ℕ :=
  bundledPhysicalGeneralQueryCount F h + Fintype.card F + rep * Fintype.card F

/-- The global input/proof position addressed by one full-carrier query. -/
def bundledPhysicalGeneralFullQueryPositionRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n h : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (R : GeneralTestRandom F Y l n h pivot)
    (q : bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) :
    Fin (K + bundledProofLength F (n + 1)) :=
  match q with
  | Sum.inl q =>
      Fin.natAdd K (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q)
  | Sum.inr (Sum.inl t) =>
      Fin.natAdd K (bundledProofPosition
        (canonicalLinePoint direction pivot R.1.lowLine t))
  | Sum.inr (Sum.inr i) =>
      Fin.castAdd (bundledProofLength F (n + 1)) i.2.1

theorem bundledPhysicalGeneralFullQuerySlot_card_leRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n h : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (R : GeneralTestRandom F Y l n h pivot)
    (hinj : Function.Injective inputPoint) :
    Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) ≤
      bundledPhysicalGeneralFullQueryCountRep rep F h := by
  classical
  let : Finite (proximityInputSlot direction pivot R.1.lowLine inputPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := R.1.lowLine) (assignmentPoint := inputPoint))
      (proximityInputWitness_injective hinj)
  let : Fintype (proximityInputSlot direction pivot R.1.lowLine inputPoint) :=
    Fintype.ofFinite _
  let : Fintype (proximityInputSlotRep rep direction pivot R.1.lowLine inputPoint) := by
    unfold proximityInputSlotRep
    infer_instance
  let : Fintype (proximityQuerySlotRep rep direction pivot R.1.lowLine inputPoint) := by
    unfold proximityQuerySlotRep
    infer_instance
  have hinput :
      Nat.card (proximityInputSlotRep rep direction pivot R.1.lowLine inputPoint) ≤
        rep * Nat.card F :=
    proximityInputSlotRep_card_le rep hinj
  change Nat.card (bundledPhysicalGeneralQuerySlot F h ⊕
      (F ⊕ proximityInputSlotRep rep direction pivot R.1.lowLine inputPoint)) ≤ _
  rw [Nat.card_sum]
  simp only [Nat.card_eq_fintype_card] at hinput ⊢
  dsimp [bundledPhysicalGeneralFullQueryCountRep]
  simp only [Fintype.card_sum]
  omega

theorem bundledPhysicalGeneralFullQuerySlot_repeat_specRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n h : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (R : GeneralTestRandom F Y l n h pivot)
    (hinj : Function.Injective inputPoint) :
    Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) *
        factorialQueryRepeat (bundledPhysicalGeneralFullQueryCountRep rep F h)
          (Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R)) =
      factorialQueryCount (bundledPhysicalGeneralFullQueryCountRep rep F h) := by
  classical
  let : Finite (proximityInputSlot direction pivot R.1.lowLine inputPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := R.1.lowLine) (assignmentPoint := inputPoint))
      (proximityInputWitness_injective hinj)
  let : Finite (proximityQuerySlotRep rep direction pivot R.1.lowLine inputPoint) := by
    unfold proximityQuerySlotRep proximityInputSlotRep
    infer_instance
  apply factorialQueryRepeat_spec
  · change 0 < Nat.card (bundledPhysicalGeneralQuerySlot F h ⊕
      proximityQuerySlotRep rep direction pivot R.1.lowLine inputPoint)
    rw [Nat.card_sum]
    have hphysical : 0 < Nat.card (bundledPhysicalGeneralQuerySlot F h) := by
      simp only [Nat.card_eq_fintype_card]
      exact Fintype.card_pos
    omega
  · exact bundledPhysicalGeneralFullQuerySlot_card_leRep rep direction pivot inputPoint R hinj

/-- An enumeration of the full carrier by `Fin` of its cardinality. -/
noncomputable def bundledPhysicalGeneralFullQuerySlot_equivFinRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n h : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (R : GeneralTestRandom F Y l n h pivot)
    (hinj : Function.Injective inputPoint) :
    bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R ≃
      Fin (Nat.card
        (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R)) := by
  classical
  let : Finite (proximityInputSlot direction pivot R.1.lowLine inputPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := R.1.lowLine) (assignmentPoint := inputPoint))
      (proximityInputWitness_injective hinj)
  let : Finite (proximityQuerySlotRep rep direction pivot R.1.lowLine inputPoint) := by
    unfold proximityQuerySlotRep proximityInputSlotRep
    infer_instance
  let : Finite (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) := by
    dsimp [bundledPhysicalGeneralFullQuerySlotRep]
    infer_instance
  let : Fintype (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) :=
    Fintype.ofFinite _
  let e := Fintype.equivFin
    (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R)
  exact e.trans ((Fin.castOrderIso (Nat.card_eq_fintype_card (α :=
    bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R))).symm.toEquiv)

/-- The view on the fixed-arity carrier `Fin (factorialQueryCount _)`: query `q` reads the slot
of the full carrier that it repeats, given `hRepeat`, which says each slot is repeated `t`
times. -/
noncomputable def bundledPhysicalGeneralFullRepeatedViewRep (rep : ℕ)
    {F : Type} {Y A : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n h t : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (R : GeneralTestRandom F Y l n h pivot)
    (hinj : Function.Injective inputPoint)
    (hRepeat : Nat.card
        (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) * t =
      factorialQueryCount (bundledPhysicalGeneralFullQueryCountRep rep F h))
    (view : bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R → A)
    (q : Fin (factorialQueryCount
      (bundledPhysicalGeneralFullQueryCountRep rep F h))) : A :=
  view ((bundledPhysicalGeneralFullQuerySlot_equivFinRep rep direction pivot inputPoint R
    hinj).symm ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1))

/-- The global input/proof position read by query `q` of the fixed-arity carrier, as in
`bundledPhysicalGeneralFullRepeatedViewRep`. -/
def bundledPhysicalGeneralFullRepeatedPositionRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n h t : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (R : GeneralTestRandom F Y l n h pivot)
    (hinj : Function.Injective inputPoint)
    (hRepeat : Nat.card
        (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) * t =
      factorialQueryCount (bundledPhysicalGeneralFullQueryCountRep rep F h))
    (q : Fin (factorialQueryCount
      (bundledPhysicalGeneralFullQueryCountRep rep F h))) :
    Fin (K + bundledProofLength F (n + 1)) :=
  bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint R
    ((bundledPhysicalGeneralFullQuerySlot_equivFinRep rep direction pivot inputPoint R
      hinj).symm ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1))

/-- The general-dimensional Proximity predicate on the common bundled proof line and repeated
input slots. -/
def bundledPhysicalGeneralProximityAcceptsRep (rep : ℕ)
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {Y : Type*} [Fintype Y]
    {f K l n bundleBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ bundleBits) (degreeBound : ℕ)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (view : proximityQuerySlotRep rep direction pivot line inputPoint →
      Fin (2 ^ bundleBits)) : Prop :=
  ∃ p : Polynomial F,
    p.natDegree ≤ degreeBound ∧
      (∀ t : F,
        ∃ bundle : bundledProofAlphabet F l (n + 1),
          fieldSymbolDecode (view (Sum.inl t)) = some bundle ∧
            bundle (assignmentSlot ⟨0, hl⟩) = p.eval t) ∧
      (∀ (j : Fin rep) (i : proximityInputSlot direction pivot line inputPoint) (t : F),
        inputPoint i.1 = canonicalLinePoint direction pivot line t →
          ∃ b : Fin 2,
            structuredBasisCoordinateValue basis ⟨2, by omega⟩ (p.eval t) =
                binaryFieldValue b ∧
              view (Sum.inr (j, i)) = binarySymbolEncode hbits b)

/-- The full general-dimensional local predicate. -/
def bundledPhysicalGeneralFullAcceptsRep (rep : ℕ)
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {Y : Type*} [Fintype Y]
    {f K l n h bundleBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ bundleBits)
    (shiftHeight assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (R : GeneralTestRandom F Y l n h pivot)
    (view : bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R →
      Fin (2 ^ bundleBits)) : Prop :=
  bundledPhysicalGeneralBinaryAccepts pivot shiftHeight assignmentDegree constraintDegree nodes
      nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1 (fun q => view (Sum.inl q)) ∧
    bundledPhysicalGeneralProximityAcceptsRep rep basis hh4 hl inputPoint hbits degreeBound
      direction pivot R.1.lowLine (fun q => view (Sum.inr q))

/-- The fixed-arity repeated full verifier before the final bit-level ECC expansion. -/
noncomputable def bundledPhysicalGeneralFullQueryVerifierRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F) :
    PCP.QueryPCPVerifier Unit (K + bundledProofLength F (n + 1)) bundleBits
      (factorialQueryCount (bundledPhysicalGeneralFullQueryCountRep rep F h))
      (GeneralTestRandom F Y l n h pivot) where
  query := fun _ R q =>
    bundledPhysicalGeneralFullRepeatedPositionRep rep direction pivot nodes inputPoint R hinj
      (bundledPhysicalGeneralFullQuerySlot_repeat_specRep rep direction pivot inputPoint R hinj) q
  acceptLocal := fun _ R view =>
    ∃ localView : bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R →
        Fin (2 ^ bundleBits),
      bundledPhysicalGeneralFullAcceptsRep rep basis hh4 hl inputPoint hbits shiftHeight
        assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
        edgeNudge edgeRule₀ edgeRule₁ R localView ∧
      ∀ q, view q = bundledPhysicalGeneralFullRepeatedViewRep rep direction pivot inputPoint R hinj
        (bundledPhysicalGeneralFullQuerySlot_repeat_specRep rep direction pivot inputPoint R hinj)
        localView q
  validProof := fun _ proof =>
    ∃ input : Fin K → Fin (2 ^ bundleBits),
      proof = Fin.append input
        (bundledPhysicalBinaryProof hcard shiftHeight assignment constraint)

/-- The mixed symbol verifier to which the bit-level ECC construction is applied. -/
noncomputable def bundledPhysicalGeneralSymbolQueryVerifierRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F) :=
  symbolQueryLift
    (bundledPhysicalGeneralFullQueryVerifierRep rep
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits
      shiftHeight nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
      assignment constraint) hbits

/-- The accepting code on the unpadded general-dimensional full carrier. -/
def bundledPhysicalGeneralFullAcceptingCodeRep (rep : ℕ)
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {Y : Type*} [Fintype Y]
    {f K l n h bundleBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ bundleBits)
    (shiftHeight assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (R : GeneralTestRandom F Y l n h pivot) :
    Set (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R →
      Fin (2 ^ bundleBits)) :=
  {view | bundledPhysicalGeneralFullAcceptsRep rep basis hh4 hl inputPoint hbits shiftHeight
    assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
    edgeNudge edgeRule₀ edgeRule₁ R view}

/-- A zero polynomial and zero input symbols give a Proximity-accepting local word. -/
theorem bundledPhysicalGeneralProximityAcceptsRep_nonempty (rep : ℕ)
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {Y : Type*} [Fintype Y]
    {f K l n bundleBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ bundleBits) (degreeBound : ℕ)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits) :
    ∃ view : proximityQuerySlotRep rep direction pivot line inputPoint → Fin (2 ^ bundleBits),
      bundledPhysicalGeneralProximityAcceptsRep rep basis hh4 hl inputPoint hbits degreeBound
        direction pivot line view := by
  let view : proximityQuerySlotRep rep direction pivot line inputPoint →
      Fin (2 ^ bundleBits) := fun q =>
    match q with
    | Sum.inl _ => fieldSymbolEncode hcard (fun _ => (0 : F))
    | Sum.inr _ => binarySymbolEncode hbits 0
  refine ⟨view, 0, by simp, ?_, ?_⟩
  · intro t
    refine ⟨fun _ => (0 : F), fieldSymbolDecode_encode hcard _, by simp⟩
  · intro j i t _
    refine ⟨0, ?_, ?_⟩
    · simp [structuredBasisCoordinateValue, binaryFieldValue]
    · simp [view, binarySymbolEncode]

/-- The full accepting code is nonempty: an accepting physical view and an accepting Proximity
view combine on the disjoint carrier. -/
theorem bundledPhysicalGeneralFullAcceptingCodeRep_nonempty (rep : ℕ)
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {Y : Type*} [Fintype Y]
    {f K l n h bundleBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (shiftHeight assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (R : GeneralTestRandom F Y l n h pivot) :
    (bundledPhysicalGeneralFullAcceptingCodeRep rep basis hh4 hl inputPoint hbits shiftHeight
      assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
      edgeNudge edgeRule₀ edgeRule₁ R).Nonempty := by
  obtain ⟨physicalView, hphysical⟩ :=
    bundledPhysicalGeneralBinaryAcceptingCode_nonempty hcard pivot shiftHeight assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1
  obtain ⟨proximityView, hproximity⟩ :=
    bundledPhysicalGeneralProximityAcceptsRep_nonempty rep basis hh4 hl inputPoint hbits
      degreeBound direction pivot R.1.lowLine hcard
  refine ⟨Sum.elim physicalView proximityView, ?_⟩
  exact ⟨hphysical, hproximity⟩

set_option maxHeartbeats 1200000 in
/-- Restricting an accepting full-carrier word to its physical summand gives an accepting physical
word, so the cardinality-weighted full distance dominates the weighted physical distance. -/
theorem bundledPhysicalGeneralFull_distanceToCode_ge_physicalRep (rep : ℕ)
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {Y : Type*} [Fintype Y]
    {f K l n h bundleBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ bundleBits)
    (shiftHeight assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (R : GeneralTestRandom F Y l n h pivot)
    [DecidableEq (bundledPhysicalGeneralQuerySlot F h)]
    [Fintype (proximityQuerySlotRep rep direction pivot R.1.lowLine inputPoint)]
    [DecidableEq (proximityQuerySlotRep rep direction pivot R.1.lowLine inputPoint)]
    (w : bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R →
      Fin (2 ^ bundleBits))
    (hC : (bundledPhysicalGeneralFullAcceptingCodeRep rep basis hh4 hl inputPoint hbits
      shiftHeight assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer
      edgeFlag edgeNudge edgeRule₀ edgeRule₁ R).Nonempty) :
    (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
        distanceToCode
          (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
          (fun q => w (Sum.inl q)) ≤
      (Fintype.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) : ℝ) *
        distanceToCode
          (bundledPhysicalGeneralFullAcceptingCodeRep rep basis hh4 hl inputPoint hbits
            shiftHeight assignmentDegree constraintDegree degreeBound nodes direction pivot
            nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R) w := by
  let : Nonempty (bundledPhysicalGeneralQuerySlot F h) := ⟨Sum.inl 0⟩
  exact distanceToCode_sum_ge_left
    (C := bundledPhysicalGeneralFullAcceptingCodeRep rep basis hh4 hl inputPoint hbits
      shiftHeight assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer
      edgeFlag edgeNudge edgeRule₀ edgeRule₁ R)
    (CA := bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
    (w := w) (hproj := fun _ hc => hc.1) hC

end

end
end PCP.BGHSV04
