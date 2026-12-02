import PCP.BGHSV05.Theorem25.HatTransport
import PCP.BGHSV05.Theorem26.RepeatedInputSoundness
import PCP.BGHSV05.Theorem26.ProximityBudget
import PCP.BGHSV05.Theorem26.HatFrameCircuit
import PCP.BGHSV05.Theorem26.RepeatedInputCircuit

/-!
# Composing the proximity transports

Part of the proof of Theorem 2.6 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs
Verifiable in Polylogarithmic Time*. `PCP.BGHSV05.exists_theorem26_basicVerifierData` asks for a
fixed proximity parameter `δ`, independent of the input length `m`, whereas the common-prefix
construction of `PCP.BGHSV05.Theorem25.CommonPrefix` delivers the shrinking
`prefixHatProximity L m`. Instead of weakening from a value that sometimes exceeds `δ`, the base
verifier is built at the fixed `inputProximity δ := min (δ/8) (bghsv2EccPaddedDistanceConstant/4)`
(module `PCP.BGHSV05.Theorem26.ProximityBudget`), and that fixed value is followed through every
transformation.

This module composes the transformations: base verifier (at `inputProximity δ`) → hat-frame
transport (proximity `×4`) → repeated-input transport (`×2`) → proximity weakening
(`8·inputProximity δ ≤ δ`, by `inputProximity_composed_le`) up to `δ`. Both transports are
available for `PCP.BGHSV04.PCPPVerifier` together with `RobustSoundnessProb` and
`LangInhabited`: `exists_hatWordPCPPVerifier_transport_robustSoundnessProb` and
`exists_hatWordPCPPVerifier_transport_langInhabited` for the hat frame, and
`repeatedInputPCPPVerifier_of_complete_robustSoundnessProb` and
`exists_repeatedInputPCPPVerifier_langInhabited_of_hatWordTransport` for the repeated input. This
module adds the composition itself and the final proximity weakening, which is a real step
because of the `min` in the definition of `inputProximity`.

**The widths are matched by instantiation.** The output width `Kh` of the hat-frame transport is a
free parameter (subject only to `hKh : 0 < Kh` and `hKht : Kh ≤ t`); the input width of the
repeated-input transport is `t' * K + T` for its own `t'`. Here `Kh := trep * K + T`, so the two
transports share one language `Lcw : PCP.BGHSV04.PairLanguage Unit (trep * K + T) 1` by
construction.

**One verifier with both properties.**
`exists_hatWordPCPPVerifier_transport_robustSoundnessProb_witness` and
`exists_hatWordPCPPVerifier_transport_langInhabited_witness` are both stated about the same term
`(exists_hatWordPCPPVerifier_transport_witness ...).choose`, so applying both to identical
arguments gives two facts about one verifier, not about two unrelated existential witnesses.
For the repeated-input transport this is automatic: `repeatedInputPCPPVerifier_of_complete` is a
`def`, so the conclusion of `repeatedInputPCPPVerifier_of_complete_robustSoundnessProb` and the
`LangInhabited` fact proved here (from `repeatedInputPCPPVerifier_of_complete_langInhabitedRel` at
the empty target set) are about the same verifier. `exists_proximityComposition` combines both
into one `∃ V', RobustSoundnessProb ∧ LangInhabited ∧ CircuitPresentedWithin`.

**Decision circuits.** The base verifier of `exists_theorem26_basicVerifierData` is a
`PresentedRobustVerifierSpec`, whose extra field `decisionPresented` asks for a circuit computing
the local decision predicate. `hatFrame_circuitPresentedWithin` supplies it after the hat-frame
transport, with a new circuit (`Circuit.forceInputs`, forcing the routed query answers to fixed
bits), and `repeatedInputPCPPVerifier_of_complete_circuitPresentedWithin` after the repeated-input
transport, at no cost (the local decision predicate is unchanged by `rfl`). The final weakening
is also free (`pcppVerifierWeakenProximity_compositionInnerLang_eq`). So a circuit hypothesis on
the base verifier `V` within size bound `B` gives a `CircuitPresentedWithin` conjunct on `V'`
within `fun K => B K + K + 3`. Absorbing this into the paper's `decisionBudget cIn` (as in
`DecisionPresentedWithin.monoConst`) depends on the bound `B` of the base verifier's own decision
circuit (the circuit for `fieldCSPAcceptLocal`), and is not done here.
-/

namespace PCP.BGHSV05
section

open Codes.Spielman
open Codes.Spielman.VariableLength

noncomputable section

/-! ## Proximity weakening for `PCPPVerifier`

`RobustVerifierSpec.weakenProximity` weakens the proximity parameter of a `RobustVerifierSpec`
(which also has the time bounds of `VerifierSpecification`). The two transports below only give a
`PCP.BGHSV04.PCPPVerifier` together with separate `RobustSoundnessProb` and `LangInhabited` facts,
so the version here works at that level; like `RobustVerifierSpec.weakenProximity`, it keeps the
same `toQueryVerifier`. -/

/-- Raise a `PCPPVerifier`'s proximity parameter from `δ'` to `δ ≥ δ'`, keeping its query verifier.
A `δ`-far implicit input is also `δ'`-far, so soundness at the smaller proximity parameter implies
soundness at the larger one. -/
def pcppVerifierWeakenProximity {X : Type} {K proofLen answerBits queryCount : ℕ}
    {Rand : Type} [Fintype Rand] {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ δ' : ℝ} {s : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ' s) (hδ : δ' ≤ δ) :
    PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ s where
  toQueryVerifier := V.toQueryVerifier
  completeness := V.completeness
  soundness := fun x y hfar π => V.soundness x y (fun y' hy' => hδ.trans (hfar y' hy')) π

/-- `pcppVerifierWeakenProximity` preserves `RobustSoundnessProb ρ ε`. -/
theorem pcppVerifierWeakenProximity_robustSoundnessProb {X : Type}
    {K proofLen answerBits queryCount : ℕ} {Rand : Type} [Fintype Rand]
    {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ δ' : ℝ} {s ρ ε : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ' s) (hδ : δ' ≤ δ)
    (hrobust : V.RobustSoundnessProb ρ ε) :
    (pcppVerifierWeakenProximity V hδ).RobustSoundnessProb ρ ε :=
  fun x y hfar π => hrobust x y (fun y' hy' => hδ.trans (hfar y' hy')) π

/-- `pcppVerifierWeakenProximity` does not change `toQueryVerifier`, hence not the local decision
language `PCP.BGHSV04.compositionInnerLang` either. -/
theorem pcppVerifierWeakenProximity_compositionInnerLang_eq {X : Type}
    {K proofLen answerBits queryCount : ℕ} {Rand : Type} [Fintype Rand]
    {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ δ' : ℝ} {s : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ' s) (hδ : δ' ≤ δ) :
    PCP.BGHSV04.compositionInnerLang (pcppVerifierWeakenProximity V hδ) =
      PCP.BGHSV04.compositionInnerLang V := rfl

/-! ## The composition -/

/-- **Composition of the proximity transports.** Given a base verifier `V` for the hat-frame
language `Lhat` at the fixed proximity `inputProximity δ`, robustly sound with parameters `ρ, ε`,
whose local predicate is satisfiable after the hat-frame answer substitution (`hraw`) and is
computed by circuits within size bound `B`, there is a verifier `V'` for the source language
`Lsource` at proximity `δ`, with proof length `T + p`, the same query count and randomness, that
satisfies `RobustSoundnessProb ρ ε`, `LangInhabited`, and has decision circuits within
`fun K' => B K' + K' + 3`.

The hat-frame transport (`×4`) and the repeated-input transport (`×2`) give proximity
`8 * inputProximity δ`, which `inputProximity_composed_le` bounds by `δ`; the last step is
`pcppVerifierWeakenProximity`. Both `RobustSoundnessProb` and `LangInhabited` are proved of the
same `V'`: after the hat frame both facts are about the term
`(exists_hatWordPCPPVerifier_transport_witness ...).choose` (named `V1` in the proof), after the
repeated input both are about `repeatedInputPCPPVerifier_of_complete ... V1 ...`, and the final
weakening keeps `toQueryVerifier`, so `pcppVerifierWeakenProximity_compositionInnerLang_eq`
transfers `LangInhabited`. -/
theorem exists_proximityComposition
    {Rand : Type} [Fintype Rand] {p q t T K trep : ℕ} {δ s : ℝ}
    (M : MachineSpecMachine Bool) (msg : List Bool)
    (M₀ : NondeterministicMachine Bool) (x : List Bool)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T (trep * K + T)).length ≤ t)
    (hKh : 0 < trep * K + T) (hKht : trep * K + T ≤ t)
    (htrep : 0 < trep) (hK : 0 < K) (hTle : T ≤ trep * K)
    {Lhat : PCP.BGHSV04.PairLanguage Unit (4 * t) 1}
    {Lcw : PCP.BGHSV04.PairLanguage Unit (trep * K + T) 1}
    {Lsource : PCP.BGHSV04.PairLanguage Unit K 1}
    (hLhat : ∀ w : Fin (4 * t) → Fin 2,
      Lhat () w ↔ bghsv2HatMachine M [] (400 * t) (4 * t) (fun i => PCP.BGHSV04.eccFinTwoToBool (w i)))
    (hLcw : ∀ y : Fin (trep * K + T) → Fin 2,
      Lcw () y ↔ M msg T (trep * K + T) (fun i => PCP.BGHSV04.eccFinTwoToBool (y i)))
    (hLcw0 : ∃ y0 : Fin (trep * K + T) → Fin 2, Lcw () y0)
    (hSource : ∀ y : Fin K → Fin 2,
      Lsource () y ↔ ∃ z : Fin T → Bool, M₀ x T K (fun i => PCP.BGHSV04.eccFinTwoToBool (y i)) z)
    (hComplete : ∀ w : Fin (trep * K + T) → Fin 2,
      Lcw () w ↔ repeatedInputAccepts M₀ x T K trep htrep (fun i => PCP.BGHSV04.eccFinTwoToBool (w i)))
    (V : PCP.BGHSV04.PCPPVerifier Unit (4 * t) p 1 q Rand Lhat (inputProximity δ) s)
    {ρ ε : ℝ} (hrobust : V.RobustSoundnessProb ρ ε)
    (hraw : ∀ R : Rand, ∃ w : Fin q → Fin 2,
      V.toQueryVerifier.acceptLocal () R
        (fun i => hatTransportAnswer msg T (trep * K + T) t p hL hKh hKht
          (V.toQueryVerifier.query () R i) (w i)))
    (hq : 0 < q) {B : ℕ → ℕ}
    (hdec : CircuitPresentedWithin B (Unit × Rand) q (PCP.BGHSV04.compositionInnerLang V)) :
    ∃ V' : PCP.BGHSV04.PCPPVerifier Unit K (T + p) 1 q Rand Lsource δ s,
      V'.RobustSoundnessProb ρ ε ∧ LangInhabited (PCP.BGHSV04.compositionInnerLang V') ∧
      CircuitPresentedWithin (fun K' => B K' + K' + 3) (Unit × Rand) q
        (PCP.BGHSV04.compositionInnerLang V') := by
  have hRobHat := exists_hatWordPCPPVerifier_transport_robustSoundnessProb_witness M msg hL hKh
    hKht (inputProximity_hatFrame_le δ) hLhat hLcw hLcw0 V hrobust
  have hLangHat := exists_hatWordPCPPVerifier_transport_langInhabited_witness M msg hL hKh hKht
    (inputProximity_hatFrame_le δ) hLhat hLcw V hraw
  set V1 := (exists_hatWordPCPPVerifier_transport_witness M msg hL hKh hKht
    (inputProximity_hatFrame_le δ) hLhat hLcw V).choose with hV1def
  have hRob2 := repeatedInputPCPPVerifier_of_complete_robustSoundnessProb M₀ x T K trep htrep hK
    hTle hSource hComplete V1 hRobHat
  have hLang2 : LangInhabited (PCP.BGHSV04.compositionInnerLang
      (repeatedInputPCPPVerifier_of_complete M₀ x T K trep htrep hK hTle hSource hComplete V1)) := by
    have hempty : (repeatedInputTransportFullMap (t := trep) (K := K) (T := T) (p := p)) ⁻¹'
        (∅ : Set (Fin (K + (T + p)))) = ∅ := by
      ext i; simp
    have h := repeatedInputPCPPVerifier_of_complete_langInhabitedRel M₀ x T K trep htrep hK hTle
      hSource hComplete V1 (∅ : Set (Fin (K + (T + p)))) (fun _ => 0)
      (by rw [hempty]; exact (langInhabitedRel_empty_iff V1 (fun _ => 0)).2 hLangHat)
    exact (langInhabitedRel_empty_iff _ _).1 h
  have hδ' : 2 * (4 * inputProximity δ) ≤ δ := by
    have := inputProximity_composed_le δ; linarith
  have hdec1 := hatFrame_circuitPresentedWithin M msg hL hKh hKht
    (inputProximity_hatFrame_le δ) hLhat hLcw V hq hdec
  have hdec2 := repeatedInputPCPPVerifier_of_complete_circuitPresentedWithin M₀ x T K trep htrep hK
    hTle hSource hComplete V1 hdec1
  rw [← pcppVerifierWeakenProximity_compositionInnerLang_eq
    (V := repeatedInputPCPPVerifier_of_complete M₀ x T K trep htrep hK hTle hSource hComplete V1)
    (hδ := hδ')] at hdec2
  refine ⟨pcppVerifierWeakenProximity
      (repeatedInputPCPPVerifier_of_complete M₀ x T K trep htrep hK hTle hSource hComplete V1)
      hδ',
    pcppVerifierWeakenProximity_robustSoundnessProb _ hδ' hRob2, ?_, hdec2⟩
  rw [pcppVerifierWeakenProximity_compositionInnerLang_eq]
  exact hLang2

end

end
end PCP.BGHSV05
