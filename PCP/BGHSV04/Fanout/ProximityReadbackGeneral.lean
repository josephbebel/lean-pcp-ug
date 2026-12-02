import PCP.BGHSV04.Fanout.BlockRegrouping
import PCP.BGHSV04.Structured.CktSATProximity

/-!
# Completeness of the proximity test at general ambient dimension

`PCP.BGHSV04.Fanout.ProximityReadback` proves that the honest two-index local view passes the
proximity test at ambient dimension one, where `twoIndexInputLocation` packs the whole
`RouteDimension C`-bit routing word into a single field coordinate and therefore forces
`|F| = Θ(n)`.

This file proves the same at ambient dimension `m = n + 1`, over the input location
`twoIndexInputLocationBlocked` of `PCP.BGHSV04.Fanout.BlockRegrouping`, which spreads the word over
`m` field coordinates and needs only `h = RouteDimension C / m ≤ dim_{𝔽₂} F`
(`twoIndex_structuredProximityAcceptsBlocked`). The proximity test `structuredProximityAccepts` is
already stated for any ambient dimension, so the argument is the same; the general-`m` ingredient
is `twoIndexInputBlocked_proximityInputAgreement`.

The degree bound changes. At `m = 1` the hypothesis is `1 · |𝔽₂^{RouteDimension C}| ≤ degreeBound`,
i.e. `degreeBound ≥ n`. Here it is `m · |𝔽₂^h| = m · |H| ≤ degreeBound`, the paper's `d = m·|H|`,
which is `m · n^{1/m}` rather than `n`.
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

/-- The general-`m` two-index proximity local view: the zero-layer assignment interpolant read along
the canonical line, and the input oracle read at the line's input slots. -/
def twoIndexProximityViewBlocked
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f n h answerBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hmh : (n + 1) * h = RouteDimension C)
    (σ : Fin nVars → Bool)
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hNF : OneInputNodePerVar C)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (input : Fin nVars → Fin (2 ^ answerBits))
    (q : proximityQuerySlot direction pivot line
      (twoIndexInputLocationBlocked C basis hhf hmh hNF)) : Fin (2 ^ answerBits) :=
  match q with
  | Sum.inl t =>
      fieldSymbolEncode hcard
        (MvPolynomial.aeval (canonicalLinePoint direction pivot line t)
          (structuredAssignmentInterpolants basis hh4 hhf
            (fullAssignmentTableBlocked C hmh σ hN edge) ⟨0, by omega⟩))
  | Sum.inr i => input i.1

set_option maxHeartbeats 600000 in
/-- **Completeness of the general-`m` proximity test.** If `(n + 1) · |𝔽₂^h| ≤ degreeBound` and the
input oracle encodes `σ`, then on every canonical line the honest local view
`twoIndexProximityViewBlocked` is accepted by `structuredProximityAccepts` at the `m`-block input
location.

This is the analogue of `twoIndex_structuredProximityAccepts`. The line restriction of the
zero-layer interpolant is a polynomial of degree at most `degreeBound`, and its basis coordinate
`2` reads back `σ i` at every input slot (`twoIndexInputBlocked_proximityInputAgreement`). -/
theorem twoIndex_structuredProximityAcceptsBlocked
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f n h answerBits degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hmh : (n + 1) * h = RouteDimension C)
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
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (hdegree : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ degreeBound) :
    structuredProximityAccepts basis hh4
      (twoIndexInputLocationBlocked C basis hhf hmh hNF) hbits degreeBound direction pivot line
      (twoIndexProximityViewBlocked C basis hh4 hhf hmh σ hN edge hcard hNF direction pivot line
        input) := by
  let assignmentPolynomial : MvPolynomial (Fin (n + 1)) F :=
    structuredAssignmentInterpolants basis hh4 hhf
      (fullAssignmentTableBlocked C hmh σ hN edge) ⟨0, by omega⟩
  let p : Polynomial F :=
    canonicalLineRestriction line.2.1 (direction line.1) assignmentPolynomial
  have hpoly : assignmentPolynomial.totalDegree ≤
      (n + 1) * Fintype.card (Fin h → ZMod 2) := by
    simpa [assignmentPolynomial, structuredAssignmentInterpolants] using
      (totalDegree_structuredInterpolation_le_card basis hhf (fun w =>
        structuredBinaryBlockEmbedding basis hh4 (m := 1)
          ((fullAssignmentTableBlocked C hmh σ hN edge) ⟨0, by omega⟩
            (structuredBlockFlatten w)) 0))
  have hpdegree : p.natDegree ≤ degreeBound := by
    exact (canonicalLineRestriction_natDegree_le line.2.1 (direction line.1)
      assignmentPolynomial).trans (hpoly.trans hdegree)
  refine ⟨p, hpdegree, ?_, ?_⟩
  · intro t
    rw [twoIndexProximityViewBlocked, fieldSymbolDecode_encode]
    have hp : p.eval t = MvPolynomial.aeval
        (canonicalLinePoint direction pivot line t) assignmentPolynomial := by
      dsimp [p]
      exact canonicalLineRestriction_canonicalLinePoint_eval direction pivot line
        assignmentPolynomial t
    rw [hp]
  · intro i t hpoint
    have hi := twoIndexInputBlocked_proximityInputAgreement C basis hh4 hhf hmh hNF σ hN edge
      hdisj hsource hzeroSource hbits input hinput direction pivot line
      (twoIndexProximityViewBlocked C basis hh4 hhf hmh σ hN edge hcard hNF direction pivot line
        input)
      (fun j => rfl) i t hpoint
    simpa [p, assignmentPolynomial] using hi

end

end FanoutCircuit
end PCP.BGHSV04.TwoIndex
