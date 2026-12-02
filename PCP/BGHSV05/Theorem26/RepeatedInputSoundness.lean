import PCP.BGHSV05.Spec.Proposition72
import PCP.BGHSV05.Circuit.Presentation

/-!
# `RobustSoundnessProb` survives the repeated-input transport

Part of the proof of Theorem 2.6 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs
Verifiable in Polylogarithmic Time*: the robust soundness of the base verifier of
`exists_theorem26_basicVerifierData`.

`PCP.BGHSV05.repeatedInputPCPPVerifier_of_complete` transfers plain soundness from the
complete-word verifier to the source pair language. The transfer loses nothing in the robustness
parameters: the dilution by the number of coordinates, which matters because
`RobustLTC.relativeDistance` is a ratio, affects only the *proximity* parameter (`δ ↦ 2δ`, already
in the type of `repeatedInputPCPPVerifier_of_complete`), never `ρ` or the error `ε`. The reason is
that `localDistToAccept` depends only on the fixed-length local view (`Fin q → Fin 2`, `q` the
query count) and the `acceptLocal` predicate, and the transport leaves both unchanged:

* `Vq.acceptLocal := fun _ R answers => V.toQueryVerifier.acceptLocal () R answers` is `V`'s own
  predicate, so `{w | Vq.acceptLocal () R w} = {w | V.acceptLocal () R w}` by `rfl`.
* The local views agree pointwise: `repeatedInputTransportOracle_eq` gives
  `combineProof y π (repeatedInputTransportFullMap q) = combineProof w π' q` for every query index
  `q`, where `w := repeatedInputTransportInput yFin z` is the witness built in the soundness proof
  of `repeatedInputPCPPVerifier_of_complete`.

So `localDistToAccept` of the source verifier equals that of `V` at the corresponding word; the
only other ingredient is that a far source word gives a far complete word (`hfarComplete` in the
proof, the same argument as in the soundness proof of `repeatedInputPCPPVerifier_of_complete`).

The file also shows that `LangInhabited` survives the transport
(`repeatedInputPCPPVerifier_of_complete_langInhabited`).
-/

namespace PCP.BGHSV05
section

open PCP.BGHSV04

noncomputable section

/-- **`RobustSoundnessProb` survives `repeatedInputPCPPVerifier_of_complete` with the same
`ρ, ε`.** If `V` satisfies `RobustSoundnessProb ρ ε`, so does the transported verifier; only the
proximity parameter scales (`δ ↦ 2δ`, already in the type of the transported verifier). -/
theorem repeatedInputPCPPVerifier_of_complete_robustSoundnessProb
    {Rand : Type*} [Fintype Rand] {p q : ℕ} {δ s : ℝ}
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
    {ρ ε : ℝ} (hrobust : V.RobustSoundnessProb ρ ε) :
    (repeatedInputPCPPVerifier_of_complete M₀ x T K t ht hK hTle hSource hComplete V)
      |>.RobustSoundnessProb ρ ε := by
  intro _ y hfar π
  let Vsrc := repeatedInputPCPPVerifier_of_complete M₀ x T K t ht hK hTle hSource hComplete V
  let yFin : Fin K → Fin 2 := fun i => Fin.cast (by norm_num) (y i)
  let z : Fin T → Bool := fun i =>
    eccFinTwoToBool (Fin.cast (by norm_num) (π (Fin.castAdd p i)))
  let w := repeatedInputTransportInput (t := t) yFin z
  let π' : Fin p → Fin 2 := fun i =>
    Fin.cast (by norm_num) (π (Fin.natAdd T i))
  -- A far source word gives a far complete word, as in the soundness proof of
  -- `repeatedInputPCPPVerifier_of_complete`.
  have hfarComplete : PCP.BGHSV04.IsFarFromLanguage Lcomplete () w δ := by
    intro w' hw'
    have hrep := (hComplete w').mp hw'
    let w'Fin : Fin (t * K + T) → Fin 2 := fun i => Fin.cast (by norm_num) (w' i)
    let wBool : Fin (t * K + T) → Bool := fun i => eccFinTwoToBool (w' i)
    let y' : Fin K → Bool := repeatedInputBlock t K T ht wBool
    let z' : Fin T → Bool := repeatedInputChoiceBlock t K T wBool
    have hM₀ : M₀ x T K y' z' := by
      simpa [choiceMachineAccepts, wBool, y', z'] using hrep.2
    let y'Fin : Fin K → Fin 2 := fun i => eccBoolToFinTwo (y' i)
    have hsource' : Lsource () y'Fin := by
      apply (hSource y'Fin).mpr
      refine ⟨z', ?_⟩
      simpa [y'Fin] using hM₀
    have hfar' := hfar y'Fin hsource'
    have hYeq : (fun i => Fin.cast (by norm_num) (y i)) = y := by
      funext i
      apply Fin.ext
      rfl
    have hfar'' := hfar'
    rw [← hYeq] at hfar''
    have hdistSource : (2 * δ : ℝ) ≤
        RobustLTC.relativeDistance (fun i => eccFinTwoToBool (yFin i)) y' := by
      rw [eccRelativeDistance_eq]
      simpa [yFin, y'Fin] using hfar''
    by_contra hnot
    have hclose : RobustLTC.relativeDistance w w' < δ := lt_of_not_ge hnot
    have hclose' :
        RobustLTC.relativeDistance
            (repeatedInputWithChoices t K T (fun i => eccFinTwoToBool (yFin i)) z)
            (fun i => eccFinTwoToBool (w'Fin i)) < δ := by
      rw [← repeatedInputTransportDistance_eq (t := t) yFin z w'Fin]
      exact hclose
    have hdecomp := repeatedInput_eq_of_consistent t K T ht wBool hrep.1
    have hclose'' :
        RobustLTC.relativeDistance
            (repeatedInputWithChoices t K T (fun i => eccFinTwoToBool (yFin i)) z)
            (repeatedInputWithChoices t K T y' z') < δ := by
      rw [← hdecomp]
      simpa [wBool, w'Fin] using hclose'
    have hnonneg :
        0 ≤ RobustLTC.relativeDistance
          (repeatedInputWithChoices t K T (fun i => eccFinTwoToBool (yFin i)) z)
          (repeatedInputWithChoices t K T y' z') :=
      PCP.RobustLTC.relativeDistance_nonneg _ _
    have horig := relativeDistance_repeatedInputWithChoices_le ht hK hTle
      (fun i => eccFinTwoToBool (yFin i)) y' z z'
      (RobustLTC.relativeDistance
        (repeatedInputWithChoices t K T (fun i => eccFinTwoToBool (yFin i)) z)
        (repeatedInputWithChoices t K T y' z'))
      le_rfl hnonneg
    linarith
  have hbound := hrobust () w hfarComplete π'
  -- The two combined oracles agree, so the local views agree.
  have houter :
      PCP.BGHSV04.combineProof y π =
        PCP.BGHSV04.combineProof yFin (repeatedInputTransportProof z π') := by
    funext i
    induction i using Fin.addCases with
    | left i => simp [PCP.BGHSV04.combineProof, yFin]
    | right i =>
        induction i using Fin.addCases with
        | left i => simp [PCP.BGHSV04.combineProof, repeatedInputTransportProof, z]
        | right i => simp [PCP.BGHSV04.combineProof, repeatedInputTransportProof, π']
  have hview : ∀ R : Rand,
      (fun i => PCP.BGHSV04.combineProof y π
          (repeatedInputTransportFullMap (t := t) (K := K) (T := T) (p := p)
            (V.toQueryVerifier.query () R i))) =
        (fun i => PCP.BGHSV04.combineProof w π' (V.toQueryVerifier.query () R i)) := by
    intro R
    funext i
    rw [houter]
    exact repeatedInputTransportOracle_eq yFin z π' (V.toQueryVerifier.query () R i)
  have hdist : ∀ R : Rand,
      Vsrc.localDistToAccept () (PCP.BGHSV04.combineProof y π) R =
        V.localDistToAccept () (PCP.BGHSV04.combineProof w π') R := by
    intro R
    show RobustLTC.distanceToCode
        {w' | V.toQueryVerifier.acceptLocal () R w'}
        (fun i => PCP.BGHSV04.combineProof y π
          (repeatedInputTransportFullMap (t := t) (K := K) (T := T) (p := p)
            (V.toQueryVerifier.query () R i))) =
      RobustLTC.distanceToCode
        {w' | V.toQueryVerifier.acceptLocal () R w'}
        (fun i => PCP.BGHSV04.combineProof w π' (V.toQueryVerifier.query () R i))
    rw [hview R]
  have heq : (fun R : Rand =>
      Vsrc.localDistToAccept () (PCP.BGHSV04.combineProof y π) R ≤ ρ) =
      (fun R : Rand => V.localDistToAccept () (PCP.BGHSV04.combineProof w π') R ≤ ρ) := by
    funext R
    rw [hdist R]
  rw [heq]
  exact hbound

/-- **`LangInhabited` survives the repeated-input transport.**

`Vq.acceptLocal := fun _ R answers => V.toQueryVerifier.acceptLocal () R answers` is `V`'s own
predicate on the same answer type `Fin q → Fin 2` (the repeated-input transport reindexes query
*positions*, never the answers), so an accepting view of `V` at `R` is an accepting view of the
transported verifier at `R`. -/
theorem repeatedInputPCPPVerifier_of_complete_langInhabited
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
    (hV : LangInhabited (PCP.BGHSV04.compositionInnerLang V)) :
    LangInhabited (PCP.BGHSV04.compositionInnerLang
      (repeatedInputPCPPVerifier_of_complete M₀ x T K t ht hK hTle hSource hComplete V)) := by
  rw [langInhabited_compositionInnerLang_iff] at hV ⊢
  intro _ R
  obtain ⟨w, hw⟩ := hV () R
  exact ⟨w, hw⟩

end

end
end PCP.BGHSV05
