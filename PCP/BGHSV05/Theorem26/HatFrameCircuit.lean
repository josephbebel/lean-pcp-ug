import PCP.BGHSV05.Theorem25.HatTransport
import PCP.BGHSV05.Circuit.ForceInputs
import PCP.BGHSV05.Circuit.SharedPresentation

/-!
# Decision circuits through the hat-frame transport

Part of the proof of Theorem 2.6 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs
Verifiable in Polylogarithmic Time*. `PresentedRobustVerifierSpec` extends `RobustVerifierSpec` by
the field `decisionPresented : CircuitPresentedWithin (decisionBudget cIn) (X × Rand) queryCount
(compositionInnerLang …)`: the verifier's local decision predicate is computed by a circuit of
bounded size. `exists_proximityComposition` composes the hat-frame transport
(`exists_hatWordPCPPVerifier_transport_witness`, which re-encodes the implicit input through the
error-correcting code of the hat frame) with the repeated-input transport
(`repeatedInputPCPPVerifier_of_complete`), and must keep this field through both. This file proves
it for the hat-frame transport; `PCP.BGHSV05.Theorem26.RepeatedInputCircuit` proves it for the
repeated-input transport.

## The decision circuit after the hat-frame transport

The second conjunct of `exists_hatWordPCPPVerifier_transport_witness` determines the transported
verifier's `acceptLocal` exactly:

```
V'.toQueryVerifier.acceptLocal () R answers ↔
  V.toQueryVerifier.acceptLocal () R (fun i => hatTransportAnswer … (V.toQueryVerifier.query () R i)
    (answers i))
```

At a fixed `R`, `hatTransportAnswer … pos` is either the identity on its own coordinate (the
`Sum.inl` case, an unrouted query position) or the constant `eccBoolToFinTwo b` for a `b`
determined by `pos` (the `Sum.inr` case); it never depends on a different coordinate. So the
accepting circuit for `V'` at explicit input `(x, R)` is `V`'s own accepting circuit at `(x, R)`,
precomposed with `Circuit.forceInputs` at the selector `hatForceSelector` below.
`Circuit.forceInputs` performs exactly this "pass the wire through, or force it to a constant"
substitution on the query answers, at the same query count `q`.
-/

namespace PCP.BGHSV05
section

open PCP.Circuit
open Codes.Spielman
open Codes.Spielman.VariableLength

noncomputable section

variable {Rand : Type} [Fintype Rand] {p q t Kh T : ℕ}
  (M : MachineSpecMachine Bool) (msg : List Bool)
  (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t)
  (hKh : 0 < Kh) (hKht : Kh ≤ t)

/-- The forcing selector `Circuit.forceInputs` needs at a fixed random string `R`: an unrouted
query position (`Sum.inl`) is left alone, a routed one (`Sum.inr b`) is forced to `b`. -/
def hatForceSelector (pos : Fin (4 * t + p)) : Option Bool :=
  match hatFullRoute msg T Kh t p hL hKh hKht pos with
  | Sum.inl _ => none
  | Sum.inr b => some b

/-- Pointwise correctness of `hatForceSelector`: the hat-frame transport's answer substitution
equals the `Fin 2`-encoding of `(hatForceSelector … pos).getD` applied to the Boolean decoding of
the raw answer. This relates `hatTransportAnswer`, defined on `Fin 2`, to the `Bool`-level
`substOf` used by `Circuit.forceInputs`. -/
theorem hatTransportAnswer_eq_getD (pos : Fin (4 * t + p)) (a : Fin 2) :
    hatTransportAnswer msg T Kh t p hL hKh hKht pos a =
      (if (hatForceSelector msg hL hKh hKht pos).getD (decide (a = 1)) then
        (1 : Fin 2) else 0) := by
  unfold hatTransportAnswer hatForceSelector
  cases hatFullRoute msg T Kh t p hL hKh hKht pos with
  | inl j =>
      simp only [Option.getD_none]
      fin_cases a <;> simp
  | inr b =>
      simp only [Option.getD_some]
      cases b <;> rfl

/-- `decide` undoes the `Fin 2`-encoding of a `Bool`. -/
theorem decide_ite_one_eq (b : Bool) : decide ((if b then (1 : Fin 2) else 0) = 1) = b := by
  cases b <;> decide

variable {δ s : ℝ} (hδη : 2 * δ < bghsv2EccPaddedDistanceConstant)
  {Lhat : PCP.BGHSV04.PairLanguage Unit (4 * t) 1} {Lcw : PCP.BGHSV04.PairLanguage Unit Kh 1}
  (hLhat : ∀ w : Fin (4 * t) → Fin 2,
    Lhat () w ↔ bghsv2HatMachine M [] (400 * t) (4 * t) (fun i => PCP.BGHSV04.eccFinTwoToBool (w i)))
  (hLcw : ∀ y : Fin Kh → Fin 2,
    Lcw () y ↔ M msg T Kh (fun i => PCP.BGHSV04.eccFinTwoToBool (y i)))

/-- **Decision circuits survive the hat-frame transport.** If `V`'s local decision predicate is
computed by circuits within the size bound `B`, then so is the local decision predicate of the
hat-frame-transported verifier (the verifier chosen in
`exists_hatWordPCPPVerifier_transport_witness`), within the bound `fun K => B K + K + 3`
(`Circuit.forceInputs` adds `K + 3` gates) and with the same query count `q`. Used for the
hat-frame step of `exists_proximityComposition`. -/
theorem hatFrame_circuitPresentedWithin {B : ℕ → ℕ}
    (V : PCP.BGHSV04.PCPPVerifier Unit (4 * t) p 1 q Rand Lhat δ s) (hq : 0 < q)
    (hdec : CircuitPresentedWithin B (Unit × Rand) q (PCP.BGHSV04.compositionInnerLang V)) :
    CircuitPresentedWithin (fun K => B K + K + 3) (Unit × Rand) q
      (PCP.BGHSV04.compositionInnerLang
        (exists_hatWordPCPPVerifier_transport_witness M msg hL hKh hKht hδη hLhat hLcw
          V).choose) := by
  have hspec := (exists_hatWordPCPPVerifier_transport_witness M msg hL hKh hKht hδη hLhat
    hLcw V).choose_spec
  set V' := (exists_hatWordPCPPVerifier_transport_witness M msg hL hKh hKht hδη hLhat hLcw
    V).choose with hV'def
  have haccept : ∀ (R : Rand) (answers : Fin q → Fin 2),
      V'.toQueryVerifier.acceptLocal () R answers ↔
        V.toQueryVerifier.acceptLocal () R (fun i => hatTransportAnswer msg T Kh t p hL hKh hKht
          (V.toQueryVerifier.query () R i) (answers i)) := hspec.2
  obtain ⟨gates, hKg, hgB, ⟨P⟩⟩ := hdec
  set σR : Rand → Fin q → Option Bool := fun R i =>
    hatForceSelector msg hL hKh hKht (V.toQueryVerifier.query () R i) with hσRdef
  refine ⟨gates + q + 3, by omega, by
    show gates + q + 3 ≤ B q + q + 3
    omega, ⟨{
    circuit := fun xR => (P.circuit xR).forceInputs (σR xR.2) hq
    numVars_eq := fun xR => by
      rw [Circuit.forceInputs_numVars, P.numVars_eq xR]; omega
    decides := ?_ }⟩⟩
  rintro ⟨x, R⟩ y
  have hcompV' : PCP.BGHSV04.compositionInnerLang V' (x, R) y = V'.toQueryVerifier.acceptLocal () R y :=
    rfl
  rw [hcompV', haccept R y]
  set y' : Fin q → Fin 2 := fun i =>
    if substOf (σR R) (fun i => decide (y i = 1)) i then (1 : Fin 2) else 0 with hy'def
  have hfun : (fun i => hatTransportAnswer msg T Kh t p hL hKh hKht
      (V.toQueryVerifier.query () R i) (y i)) = y' := by
    funext i
    rw [hatTransportAnswer_eq_getD]
    rfl
  rw [hfun]
  have hcompV : PCP.BGHSV04.compositionInnerLang V (x, R) y' = V.toQueryVerifier.acceptLocal () R y' :=
    rfl
  rw [← hcompV, P.decides (x, R) y']
  have hboolEq : (fun i => decide (y' i = 1)) = substOf (σR R) (fun i => decide (y i = 1)) := by
    funext i
    rw [hy'def]
    exact decide_ite_one_eq _
  rw [hboolEq, ← Circuit.forceInputs_satByInput]

end

end
end PCP.BGHSV05
