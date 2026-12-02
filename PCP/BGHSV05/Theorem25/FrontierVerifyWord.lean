import PCP.BGHSV05.Theorem25.FrontierChoice
import PCP.BGHSV05.EccStar.FrontierFraming

/-! A linear Frontier verifier for the normalized source word. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

def frontierChoiceVerifyWord (V : List Bool × List Bool → Bool) (word : List Bool) : Bool :=
  ((bghsv2DecodeFrame word).map V).getD false

theorem frontierChoiceVerifyWord_frame (V : List Bool × List Bool → Bool)
    (input certificate : List Bool) :
    frontierChoiceVerifyWord V (bghsv2Frame input ++ certificate) = V (input, certificate) := by
  have h : bghsv2DecodeFrame (bghsv2Frame input ++ certificate) = some (input, certificate) :=
    bghsv2DecodeFrame_eq_some_iff.mpr rfl
  rw [frontierChoiceVerifyWord, h]
  rfl

theorem computableInO_frontierChoiceVerifyWord {V : List Bool × List Bool → Bool}
    (hV : ComputableInO V (encPair encBits encBits) encBool
      (fun p => (encPair encBits encBits p).length)
      (fun p => (encPair encBits encBits p).length)) :
    ComputableInO (frontierChoiceVerifyWord V) encBits encBool List.length List.length := by
  have hparse := computableInO_bghsv2DecodeFrame
  have hvalid := hparse.optionIsSome
  have hrun := hV.comp_linear (hparse.optionGetD ([], []))
  have h := hvalid.ite hrun (ComputableInO.const false)
  refine (h.of_enc_eq (g := frontierChoiceVerifyWord V) fun word => ?_).mono 4
    (fun word => ?_) (fun word => ?_)
  · cases he : bghsv2DecodeFrame word <;>
      simp [frontierChoiceVerifyWord, he, Function.comp_apply]
  all_goals simp only [encBits_apply, ite_self]; omega

theorem FrontierBinaryPairLanguageInNTIME.exists_wordVerifier_rejects_empty
    (L : FrontierBinaryPairLanguageInNTIME) :
    ∃ (V : List Bool → Bool) (c : ℕ), 0 < c ∧ V [] = false ∧
      ComputableInO V encBits encBool List.length List.length ∧
      ∀ (x : List Bool) (K T : ℕ) (y : PCP.BGHSV04.ImplicitInput K 1),
        c * L.time (x.length + K) + c ≤ T →
        (L.language K x y ↔
          ∃ z : Fin T → Bool,
            V (bghsv2Frame (x ++ List.ofFn (fun i => PCP.BGHSV04.eccFinTwoToBool (y i))) ++
              List.ofFn z) = true) := by
  obtain ⟨V, c, hcPos, hV, hc⟩ := L.exists_choiceVerifier
  refine ⟨frontierChoiceVerifyWord V, c, hcPos, rfl, computableInO_frontierChoiceVerifyWord hV, ?_⟩
  intro x K T y hT
  simpa only [frontierChoiceVerifyWord_frame, frontierCertificateChoice] using hc x K T y hT

theorem FrontierBinaryPairLanguageInNTIME.exists_wordVerifier
    (L : FrontierBinaryPairLanguageInNTIME) :
    ∃ (V : List Bool → Bool) (c : ℕ), 0 < c ∧
      ComputableInO V encBits encBool List.length List.length ∧
      ∀ (x : List Bool) (K T : ℕ) (y : PCP.BGHSV04.ImplicitInput K 1),
        c * L.time (x.length + K) + c ≤ T →
        (L.language K x y ↔
          ∃ z : Fin T → Bool,
            V (bghsv2Frame (x ++ List.ofFn (fun i => PCP.BGHSV04.eccFinTwoToBool (y i))) ++
              List.ofFn z) = true) := by
  obtain ⟨V, c, hc, _, hV, hcorrect⟩ := L.exists_wordVerifier_rejects_empty
  exact ⟨V, c, hc, hV, hcorrect⟩

end PCP.BGHSV05
