import PCP.BGHSV04.Fanout.InputReadback
import PCP.BGHSV04.Structured.CktSATProximity

/-!
# The honest proof passes the Proximity Test

For `m = 1`, the input locations `twoIndexInputLocation` are the assignment points read by the
Proximity Test of §7.1 of the paper. This file defines the honest answers on a canonical line
(`twoIndexProximityView`: the layer-zero assignment polynomial at every point of the line, and the
input bits at the input slots) and proves that they are accepted
(`twoIndex_structuredProximityAccepts`), combining the degree bound of the layer-zero assignment
interpolant with the coordinate-`2` input readback of `PCP.BGHSV04.Fanout.InputReadback`.
-/

namespace PCP.BGHSV04.TwoIndex
namespace FanoutCircuit

open Classical
open PCP.MRLowDegree
open PCP.BGHSV04
open FanoutPadding
open FanoutRoute

noncomputable section

variable {nNodes nVars : ℕ}
variable (C : Circuit nNodes nVars)

/-- The honest answers of the Proximity Test on a canonical line: a line point `t` is answered by
the encoded value of the layer-zero assignment polynomial at the corresponding point of `F¹`, and
an input slot `i` by the input symbol `input i`. -/
def twoIndexProximityView
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f answerBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hh : RouteDimension C ≤ f)
    (σ : Fin nVars → Bool)
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hNF : OneInputNodePerVar C)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (input : Fin nVars → Fin (2 ^ answerBits))
    (q : proximityQuerySlot direction pivot line
      (twoIndexInputLocation C basis hh hNF)) : Fin (2 ^ answerBits) :=
  match q with
  | Sum.inl t =>
      fieldSymbolEncode hcard
        (MvPolynomial.aeval (canonicalLinePoint direction pivot line t)
          (structuredAssignmentInterpolants basis hh4 hh
            (fullAssignmentTableBlock C σ hN edge) ⟨0, by omega⟩))
  | Sum.inr i => input i.1

set_option maxHeartbeats 600000 in
/-- Completeness of the Proximity Test for the honest proof: for route dimension at least `5`, if
the input symbols encode the bits of `σ` and `degreeBound` is at least `|H|` (the degree bound `1 · 2 ^ RouteDimension C` of the
layer-zero interpolant), then `twoIndexProximityView` satisfies `structuredProximityAccepts`. -/
theorem twoIndex_structuredProximityAccepts
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f answerBits degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hh : RouteDimension C ≤ f)
    (hNF : OneInputNodePerVar C)
    (σ : Fin nVars → Bool)
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hdisj : Function.Injective (fun z :
        ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)),
      (edge a b s).1.1 = s)
    (hzeroSource : ∀ (a : PowerWord C) (b : Bool),
      (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a)
    (hbits : 2 ≤ 2 ^ answerBits)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (input : Fin nVars → Fin (2 ^ answerBits))
    (hinput : ∀ i, input i = binarySymbolEncode hbits (if σ i then 1 else 0))
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (hdegree : 1 * Fintype.card (Fin (RouteDimension C) → ZMod 2) ≤ degreeBound) :
    structuredProximityAccepts basis hh4
      (twoIndexInputLocation C basis hh hNF) hbits degreeBound direction pivot line
      (twoIndexProximityView C basis hh4 hh σ hN edge hcard hNF direction pivot line input) := by
  let assignmentPolynomial : MvPolynomial (Fin 1) F :=
    structuredAssignmentInterpolants basis hh4 hh
      (fullAssignmentTableBlock C σ hN edge) ⟨0, by omega⟩
  let p : Polynomial F :=
    canonicalLineRestriction line.2.1 (direction line.1) assignmentPolynomial
  have hpoly : assignmentPolynomial.totalDegree ≤
      1 * Fintype.card (Fin (RouteDimension C) → ZMod 2) := by
    simpa [assignmentPolynomial, structuredAssignmentInterpolants] using
      (totalDegree_structuredInterpolation_le_card basis hh (fun w =>
        structuredBinaryBlockEmbedding basis hh4 (m := 1)
          ((fullAssignmentTableBlock C σ hN edge) ⟨0, by omega⟩
            (structuredBlockFlatten w)) 0))
  have hpdegree : p.natDegree ≤ degreeBound := by
    exact (canonicalLineRestriction_natDegree_le line.2.1 (direction line.1)
      assignmentPolynomial).trans (hpoly.trans hdegree)
  refine ⟨p, hpdegree, ?_, ?_⟩
  · intro t
    rw [twoIndexProximityView, fieldSymbolDecode_encode]
    have hp : p.eval t = MvPolynomial.aeval
        (canonicalLinePoint direction pivot line t) assignmentPolynomial := by
      dsimp [p]
      exact canonicalLineRestriction_canonicalLinePoint_eval direction pivot line
        assignmentPolynomial t
    rw [hp]
  · intro i t hpoint
    have hi := twoIndexInput_proximityInputAgreement C basis hh4 hh hNF σ hN edge
      hdisj hsource hzeroSource hbits input hinput direction pivot line
      (twoIndexProximityView C basis hh4 hh σ hN edge hcard hNF direction pivot line input)
      (fun j => rfl) i t hpoint
    simpa [p, assignmentPolynomial] using hi

end

end FanoutCircuit
end PCP.BGHSV04.TwoIndex
