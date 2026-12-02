import PCP.BGHSV04.General.Tiled.Verifier

/-!
# Perfect completeness of the tiled verifier

The fixed-width analogue of `PCP.BGHSV04.General.FullCarrier.Completeness`. All tiled positions
that address the same input coordinate are constrained identically, as the `rep` copies in
`proximityInputSlotRep` are. So the canonical local view reads the input word at the coordinate the
tiling addresses, the zero-layer line polynomial is the same witness, and the completeness proof
for the repeated verifier goes through with only the input part of the canonical view changed.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC

noncomputable section

/-- The canonical local view of the tiled verifier on random string `R`: the encoded field oracle
at the queried points and along the canonical line, and the input word at the coordinate each tiled
input position addresses (`proximityInputTileIndex`). -/
def bundledPhysicalGeneralCanonicalViewTiled (w : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hK : 0 < K)
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (input : Fin K → Fin (2 ^ bundleBits))
    (R : GeneralTestRandom F Y l n h pivot) :
    bundledPhysicalGeneralFullQuerySlotTiled w F h → Fin (2 ^ bundleBits) := fun q =>
  match q with
  | Sum.inl q =>
      fieldSymbolEncode hcard
        (bundledPhysicalFieldOracle shiftHeight assignment constraint
          (bundledPhysicalGeneralPoint direction pivot nodes R.1 R.2 q))
  | Sum.inr (Sum.inl t) =>
      fieldSymbolEncode hcard
        (bundledPhysicalFieldOracle shiftHeight assignment constraint
          (canonicalLinePoint direction pivot R.1.lowLine t))
  | Sum.inr (Sum.inr i) =>
      input (proximityInputTileIndex w hK direction pivot R.1.lowLine inputPoint i)

set_option maxHeartbeats 2400000 in
/-- The fixed-arity tiled verifier's local view of the raw bundled proof and input word is the
factorial repetition of the canonical tiled view. -/
theorem bundledPhysicalGeneralFullQueryVerifier_localView_canonicalTiled (w : ℕ)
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
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (input : Fin K → Fin (2 ^ bundleBits))
    (R : GeneralTestRandom F Y l n h pivot)
    (q : Fin (factorialQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h))) :
    (bundledPhysicalGeneralFullQueryVerifierTiled w
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
      constraint).localView
      () (Fin.append input
        (bundledPhysicalBinaryProof hcard shiftHeight assignment constraint)) R q =
    bundledPhysicalGeneralFullRepeatedViewTiled w
      (bundledPhysicalGeneralFullQuerySlotTiled_repeat_spec w F h)
      (bundledPhysicalGeneralCanonicalViewTiled w hcard hK shiftHeight nodes direction pivot
        assignment constraint inputPoint input R) q := by
  classical
  unfold PCP.QueryPCPVerifier.localView
  unfold bundledPhysicalGeneralFullRepeatedViewTiled
  simp only [bundledPhysicalGeneralFullQueryVerifierTiled,
    bundledPhysicalGeneralFullRepeatedPositionTiled]
  let s := (bundledPhysicalGeneralFullQuerySlotTiled_equivFin w F h).symm
    ((finProdFinEquiv.symm
      (Fin.cast (bundledPhysicalGeneralFullQuerySlotTiled_repeat_spec w F h).symm q)).1)
  change (Fin.append input (bundledPhysicalBinaryProof hcard shiftHeight assignment constraint))
      (bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes inputPoint R s) =
    bundledPhysicalGeneralCanonicalViewTiled w hcard hK shiftHeight nodes direction pivot assignment
      constraint inputPoint input R s
  cases s with
  | inl q =>
      simp only [bundledPhysicalGeneralCanonicalViewTiled,
        bundledPhysicalGeneralFullQueryPositionTiled, Fin.append_right]
      exact bundledPhysicalGeneralBinaryProof_query_readback hcard shiftHeight assignment
        constraint direction pivot nodes R.1 R.2 q
  | inr q =>
      cases q with
      | inl t =>
          simp [bundledPhysicalGeneralCanonicalViewTiled,
            bundledPhysicalGeneralFullQueryPositionTiled, bundledPhysicalBinaryProof,
            bundledProofPosition, Fin.append_right]
      | inr i =>
          simp [bundledPhysicalGeneralCanonicalViewTiled,
            bundledPhysicalGeneralFullQueryPositionTiled, Fin.append_left]

set_option maxHeartbeats 2400000 in
/-- A canonical bundled proof passes the tiled proximity test whenever the input word agrees with
the line polynomial `p` at every input location on the line (the same hypothesis as for the
repeated verifier). A tiled position whose addressed location lies on the line addresses an element
of the line's input slot, so the hypothesis applies to it. -/
theorem bundledPhysicalGeneralProximityAccepts_canonicalTiled (w : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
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
    bundledPhysicalGeneralProximityAcceptsTiled w basis hh4 hl hK inputPoint hbits degreeBound
      direction pivot R.1.lowLine
      (fun q => bundledPhysicalGeneralCanonicalViewTiled w hcard hK shiftHeight nodes direction
        pivot assignment constraint inputPoint input R (Sum.inr q)) := by
  classical
  refine ⟨p, hp, ?_, ?_⟩
  · intro t
    exact ⟨bundledPhysicalFieldOracle shiftHeight assignment constraint
      (canonicalLinePoint direction pivot R.1.lowLine t), fieldSymbolDecode_encode hcard _,
      hvalue t⟩
  · intro i t hpoint
    exact hinput ⟨proximityInputTileIndex w hK direction pivot R.1.lowLine inputPoint i,
      ⟨t, hpoint⟩⟩ t hpoint

set_option maxHeartbeats 2400000 in
/-- **Perfect completeness of the tiled symbol verifier.**  If the canonical view passes the
binary test and the tiled proximity test on every random string, then the verifier accepts the
input `y` together with the canonical binary proof on every random string. -/
theorem bundledPhysicalGeneralSymbolQueryVerifier_accepts_canonicalTiled (w : ℕ)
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
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (y : Fin K → Bool)
    (hphysical : ∀ R : GeneralTestRandom F Y l n h pivot,
      bundledPhysicalGeneralBinaryAccepts pivot shiftHeight assignmentDegree constraintDegree
        nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1
        (fun q => bundledPhysicalGeneralCanonicalViewTiled w hcard hK shiftHeight nodes direction
          pivot assignment constraint inputPoint (fun i => boolSymbol hbits (y i)) R (Sum.inl q)))
    (hproximity : ∀ R : GeneralTestRandom F Y l n h pivot,
      bundledPhysicalGeneralProximityAcceptsTiled w basis hh4 hl hK inputPoint hbits degreeBound
        direction pivot R.1.lowLine
        (fun q => bundledPhysicalGeneralCanonicalViewTiled w hcard hK shiftHeight nodes direction
          pivot assignment constraint inputPoint (fun i => boolSymbol hbits (y i)) R (Sum.inr q)))
    (R : GeneralTestRandom F Y l n h pivot) :
    (bundledPhysicalGeneralSymbolQueryVerifierTiled w
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
      constraint).accepts
      () y
      (fun q => symbolBits (bundledPhysicalBinaryProof hcard shiftHeight assignment constraint q))
      R := by
  classical
  rw [bundledPhysicalGeneralSymbolQueryVerifierTiled, symbolQueryLift_accepts_iff]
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
  refine ⟨bundledPhysicalGeneralCanonicalViewTiled w hcard hK shiftHeight nodes direction pivot
    assignment constraint inputPoint (fun i => boolSymbol hbits (y i)) R,
      ⟨hphysical R, hproximity R⟩, ?_⟩
  intro q
  exact bundledPhysicalGeneralFullQueryVerifier_localView_canonicalTiled w basis hh4 hl hK
    inputPoint hcard hbits shiftHeight nodes direction pivot nextLayer edgeFlag edgeNudge
    edgeRule₀ edgeRule₁ assignment constraint (fun i => boolSymbol hbits (y i)) R q

end

end
end PCP.BGHSV04
