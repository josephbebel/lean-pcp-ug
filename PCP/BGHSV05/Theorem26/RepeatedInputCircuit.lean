import PCP.BGHSV05.Theorem26.RepeatedInputSoundness
import PCP.BGHSV05.Circuit.SharedPresentation

/-!
# Decision circuits through the repeated-input transport

Part of the proof of Theorem 2.6 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs
Verifiable in Polylogarithmic Time*. The counterpart of `PCP.BGHSV05.Theorem26.HatFrameCircuit`
for the repeated-input transport used in `exists_proximityComposition`: a circuit computing the
local decision predicate survives the transport.

Unlike the hat-frame transport, this one needs no new circuit.
`repeatedInputPCPPVerifier_of_complete` sets
`Vq.acceptLocal := fun _ R answers => V.toQueryVerifier.acceptLocal () R answers`, which is
`V`'s own predicate on the same answer type `Fin q → Fin 2` at the same query count `q`; only the
oracle *positions* are reindexed by `repeatedInputTransportFullMap`, never the answers the
decision circuit reads. So `PCP.BGHSV04.compositionInnerLang` of the transported verifier is
`compositionInnerLang V` by `rfl`, and any circuit presentation of the latter is one of the
former, within the same size bound.
-/

namespace PCP.BGHSV05
section

open PCP.BGHSV04

noncomputable section

/-- **Decision circuits survive the repeated-input transport.** `PCP.BGHSV04.compositionInnerLang`
is unchanged by `repeatedInputPCPPVerifier_of_complete` (`rfl`), so circuits computing `V`'s local
decision predicate within size bound `B` also compute that of the transported verifier. -/
theorem repeatedInputPCPPVerifier_of_complete_circuitPresentedWithin
    {Rand : Type} [Fintype Rand] {p q : ℕ} {δ s : ℝ}
    (M₀ : NondeterministicMachine Bool) (x : List Bool)
    (T K t : ℕ) (ht : 0 < t) (hK : 0 < K) (hTle : T ≤ t * K)
    {Lsource : PCP.BGHSV04.PairLanguage Unit K 1}
    {Lcomplete : PCP.BGHSV04.PairLanguage Unit (t * K + T) 1}
    (hSource : ∀ y : Fin K → Fin 2,
      Lsource () y ↔ ∃ z : Fin T → Bool,
        M₀ x T K (fun i => eccFinTwoToBool (y i)) z)
    (hComplete : ∀ w : Fin (t * K + T) → Fin 2,
      Lcomplete () w ↔ repeatedInputAccepts M₀ x T K t ht
        (fun i => eccFinTwoToBool (w i)))
    (V : PCP.BGHSV04.PCPPVerifier Unit (t * K + T) p 1 q Rand Lcomplete δ s)
    {B : ℕ → ℕ}
    (hdec : CircuitPresentedWithin B (Unit × Rand) q (PCP.BGHSV04.compositionInnerLang V)) :
    CircuitPresentedWithin B (Unit × Rand) q
      (PCP.BGHSV04.compositionInnerLang
        (repeatedInputPCPPVerifier_of_complete M₀ x T K t ht hK hTle hSource hComplete V)) :=
  hdec

end

end
end PCP.BGHSV05
