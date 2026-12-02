import PCP.BGHSV04.General.FullCarrier.Basic

/-!
# Completeness of the full query carrier at general ambient dimension

This file proves perfect completeness of the symbol verifier on the full query carrier of
§8.2–§8.3 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*. The
carrier (the index set of one local view) consists of the algebraic-test queries addressed to
ambient points of the bundled proof (the "physical" queries), the Proximity line, and `rep`
repeated input queries; the algebraic tests and the Proximity Test read the same bundled proof.

## Main results

* `bundledPhysicalGeneralCanonicalViewRep`: the local view of an honest proof and input.
* `bundledPhysicalGeneralFullQueryVerifier_localView_canonicalRep`: the fixed-arity verifier
  reads the factorial repetition of that view.
* `bundledPhysicalGeneralSymbolQueryVerifier_accepts_canonicalRep`: if the algebraic tests and
  the Proximity Test both accept the honest view for every seed, the symbol verifier accepts the
  binary encoding of the honest proof on every seed.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC

noncomputable section

/-- The canonical local view of a raw bundled proof and input prefix on the full query carrier
at general ambient dimension. -/
def bundledPhysicalGeneralCanonicalViewRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (input : Fin K → Fin (2 ^ bundleBits))
    (R : GeneralTestRandom F Y l n h pivot) :
    bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R →
      Fin (2 ^ bundleBits) := fun q =>
  match q with
  | Sum.inl q =>
      fieldSymbolEncode hcard
        (bundledPhysicalFieldOracle shiftHeight assignment constraint
          (bundledPhysicalGeneralPoint direction pivot nodes R.1 R.2 q))
  | Sum.inr (Sum.inl t) =>
      fieldSymbolEncode hcard
        (bundledPhysicalFieldOracle shiftHeight assignment constraint
          (canonicalLinePoint direction pivot R.1.lowLine t))
  | Sum.inr (Sum.inr i) => input i.2.1

set_option maxHeartbeats 2400000 in
/-- The fixed-arity full verifier reads exactly the factorial repetition of the canonical full
view. -/
theorem bundledPhysicalGeneralFullQueryVerifier_localView_canonicalRep (rep : ℕ)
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
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (input : Fin K → Fin (2 ^ bundleBits))
    (R : GeneralTestRandom F Y l n h pivot)
    (q : Fin (factorialQueryCount (bundledPhysicalGeneralFullQueryCountRep rep F h))) :
    (bundledPhysicalGeneralFullQueryVerifierRep rep
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint).localView
      () (Fin.append input (bundledPhysicalBinaryProof hcard shiftHeight assignment constraint)) R q =
    bundledPhysicalGeneralFullRepeatedViewRep rep direction pivot inputPoint R hinj
      (bundledPhysicalGeneralFullQuerySlot_repeat_specRep rep direction pivot inputPoint R hinj)
      (bundledPhysicalGeneralCanonicalViewRep rep hcard shiftHeight nodes direction pivot assignment
        constraint inputPoint input R) q := by
  classical
  unfold PCP.QueryPCPVerifier.localView
  unfold bundledPhysicalGeneralFullRepeatedViewRep
  simp only [bundledPhysicalGeneralFullQueryVerifierRep,
    bundledPhysicalGeneralFullRepeatedPositionRep]
  let s := (bundledPhysicalGeneralFullQuerySlot_equivFinRep rep direction pivot inputPoint R
      hinj).symm
    ((finProdFinEquiv.symm
      (Fin.cast (bundledPhysicalGeneralFullQuerySlot_repeat_specRep rep direction pivot
        inputPoint R hinj).symm q)).1)
  change (Fin.append input (bundledPhysicalBinaryProof hcard shiftHeight assignment constraint))
      (bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint R s) =
    bundledPhysicalGeneralCanonicalViewRep rep hcard shiftHeight nodes direction pivot assignment
      constraint inputPoint input R s
  cases s with
  | inl q =>
      simp only [bundledPhysicalGeneralCanonicalViewRep,
        bundledPhysicalGeneralFullQueryPositionRep, Fin.append_right]
      exact bundledPhysicalGeneralBinaryProof_query_readback hcard shiftHeight assignment
        constraint direction pivot nodes R.1 R.2 q
  | inr q =>
      cases q with
      | inl t =>
          simp [bundledPhysicalGeneralCanonicalViewRep,
            bundledPhysicalGeneralFullQueryPositionRep, bundledPhysicalBinaryProof,
            bundledProofPosition, Fin.append_right]
      | inr i =>
          simp [bundledPhysicalGeneralCanonicalViewRep,
            bundledPhysicalGeneralFullQueryPositionRep, Fin.append_left]

set_option maxHeartbeats 2400000 in
/-- A canonical bundled proof satisfies the general Proximity predicate when its zero-layer
assignment coordinate is a bounded-degree line polynomial and that polynomial reads the supplied
input word on every input location lying on the line. -/
theorem bundledPhysicalGeneralProximityAccepts_canonicalRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (input : Fin K → Fin (2 ^ bundleBits))
    (R : GeneralTestRandom F Y l n h pivot)
    (p : Polynomial F)
    (hp : p.natDegree ≤ degreeBound)
    (hvalue : ∀ t : F,
      bundledPhysicalFieldOracle shiftHeight assignment constraint
          (canonicalLinePoint direction pivot R.1.lowLine t) (assignmentSlot ⟨0, hl⟩) =
        p.eval t)
    (hinput : ∀ (i : proximityInputSlot direction pivot R.1.lowLine inputPoint) (t : F),
      inputPoint i.1 = canonicalLinePoint direction pivot R.1.lowLine t →
        ∃ b : Fin 2,
          structuredBasisCoordinateValue basis ⟨2, by omega⟩ (p.eval t) =
              binaryFieldValue b ∧
            input i.1 = binarySymbolEncode hbits b) :
    bundledPhysicalGeneralProximityAcceptsRep rep basis hh4 hl inputPoint hbits degreeBound
      direction pivot R.1.lowLine
      (fun q => bundledPhysicalGeneralCanonicalViewRep rep hcard shiftHeight nodes direction pivot
        assignment constraint inputPoint input R (Sum.inr q)) := by
  classical
  refine ⟨p, hp, ?_, ?_⟩
  · intro t
    refine ⟨bundledPhysicalFieldOracle shiftHeight assignment constraint
      (canonicalLinePoint direction pivot R.1.lowLine t), fieldSymbolDecode_encode hcard _, ?_⟩
    exact hvalue t
  · intro j i t hpoint
    exact hinput i t hpoint

set_option maxHeartbeats 2400000 in
/-- Perfect completeness of the general symbol verifier: if the algebraic tests and the
Proximity Test accept the canonical view for every random seed, then the symbol verifier accepts
the binary encoding of the canonical bundled proof together with the input `y` on the seed `R`. -/
theorem bundledPhysicalGeneralSymbolQueryVerifier_accepts_canonicalRep (rep : ℕ)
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
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (y : Fin K → Bool)
    (hphysical : ∀ R : GeneralTestRandom F Y l n h pivot,
      bundledPhysicalGeneralBinaryAccepts pivot shiftHeight assignmentDegree constraintDegree
        nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1
        (fun q => bundledPhysicalGeneralCanonicalViewRep rep hcard shiftHeight nodes direction pivot
          assignment constraint inputPoint (fun i => boolSymbol hbits (y i)) R (Sum.inl q)))
    (hproximity : ∀ R : GeneralTestRandom F Y l n h pivot,
      bundledPhysicalGeneralProximityAcceptsRep rep basis hh4 hl inputPoint hbits degreeBound
        direction pivot R.1.lowLine
        (fun q => bundledPhysicalGeneralCanonicalViewRep rep hcard shiftHeight nodes direction pivot
          assignment constraint inputPoint (fun i => boolSymbol hbits (y i)) R (Sum.inr q)))
    (R : GeneralTestRandom F Y l n h pivot) :
    (bundledPhysicalGeneralSymbolQueryVerifierRep rep
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint).accepts
      () y
      (fun q => symbolBits (bundledPhysicalBinaryProof hcard shiftHeight assignment constraint q))
      R := by
  classical
  rw [bundledPhysicalGeneralSymbolQueryVerifierRep, symbolQueryLift_accepts_iff]
  have hcombine :
      Fin.append (fun i => boolSymbol hbits (y i))
          (fun q => Fin.ofBits
            (symbolBits (bundledPhysicalBinaryProof hcard shiftHeight assignment constraint q))) =
        Fin.append (fun i => boolSymbol hbits (y i))
          (bundledPhysicalBinaryProof hcard shiftHeight assignment constraint) := by
    funext q
    induction q using Fin.addCases with
    | left i => simp [boolSymbol]
    | right j => simp [ofBits_symbolBits]
  rw [hcombine]
  refine ⟨bundledPhysicalGeneralCanonicalViewRep rep hcard shiftHeight nodes direction pivot
    assignment constraint inputPoint (fun i => boolSymbol hbits (y i)) R,
      ⟨hphysical R, hproximity R⟩, ?_⟩
  intro q
  exact bundledPhysicalGeneralFullQueryVerifier_localView_canonicalRep rep basis hh4 hl inputPoint
    hinj hcard hbits shiftHeight nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀
    edgeRule₁ assignment constraint (fun i => boolSymbol hbits (y i)) R q

end

end
end PCP.BGHSV04
