import PCP.BGHSV05.Theorem25.FrontierSourceTail
import PCP.BGHSV05.Theorem25.FrontierVerifyWord

/-! # Verify the source relation directly on its repeated input format -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

theorem sourceEmitExplicit_of_repeat (T : ℕ) (xs w z : List Bool)
    (hw : 0 < w.length) (hr : 0 < hatRepeatCount T w.length) (hz : z.length = T) :
    sourceEmitExplicit (bghsv2UnaryNat T ++
      (bghsv2Frame (bghsv2UnaryNat w.length ++ xs) ++
        (sourceRepeatWord (w, hatRepeatCount T w.length) ++ z))) = bghsv2Frame (xs ++ w) ++ z := by
  let r := hatRepeatCount T w.length
  let rep := sourceRepeatWord (w, r)
  have hlen : rep.length = r * w.length := sourceRepeatWord_length w r
  have hfit : r * w.length ≤ (rep ++ z).length := by simp [hlen]
  have hfirst : (rep ++ z).take w.length = w := by
    cases he : r with
    | zero => exact (Nat.ne_of_gt hr he).elim
    | succ n =>
      have hrep : rep = w ++ sourceRepeatWord (w, n) := by
        dsimp only [rep]
        rw [he]
        rfl
      rw [hrep, List.append_assoc, List.take_left]
  have hprefix : (rep ++ z).take (r * w.length) = rep := by
    rw [← hlen, List.take_left]
  have hdrop : (rep ++ z).drop (r * w.length) = z := by
    rw [← hlen, List.drop_left]
  have hcheck : sourceBlocksConsistent r w.length (rep ++ z) := by
    rw [sourceBlocksConsistent_iff_repeat r w.length (rep ++ z) hw hfit, hprefix, hfirst]
  have hcomplete : hatCompleteLength T w.length = (rep ++ z).length := by simp [hlen, hz, r]
  rw [sourceEmitExplicit_of_consistent T w.length xs (rep ++ z) hw hr hcomplete hcheck]
  rw [hfirst, hdrop]

/-- The source verifier can read its unary clock, explicit message, repeated
implicit input, and choice tape directly in the original emission format. -/
theorem FrontierBinaryPairLanguageInNTIME.exists_sourceTailVerifier
    (L : FrontierBinaryPairLanguageInNTIME) :
    ∃ (V : List Bool → Bool) (c : ℕ), 0 < c ∧
      ComputableInO V encBits encBool List.length List.length ∧
      ∀ (x : List Bool) (K T : ℕ) (y : PCP.BGHSV04.ImplicitInput K 1),
        0 < K → 0 < hatRepeatCount T K → c * L.time (x.length + K) + c ≤ T →
        (L.language K x y ↔ ∃ z : Fin T → Bool,
          V (bghsv2UnaryNat T ++ (bghsv2Frame (bghsv2UnaryNat K ++ x) ++
            (sourceRepeatWord (List.ofFn (fun i => PCP.BGHSV04.eccFinTwoToBool (y i)),
              hatRepeatCount T K) ++ List.ofFn z))) = true) := by
  obtain ⟨V, c, hc, hV, hcorrect⟩ := L.exists_wordVerifier
  refine ⟨V ∘ sourceEmitExplicit, c, hc, hV.comp_linear computableInO_sourceEmitExplicit, ?_⟩
  intro x K T y hK hr hT
  rw [hcorrect x K T y hT]
  let w := List.ofFn (fun i => PCP.BGHSV04.eccFinTwoToBool (y i))
  have hw : w.length = K := List.length_ofFn
  apply exists_congr
  intro z
  have h := sourceEmitExplicit_of_repeat T x w (List.ofFn z) (by rwa [hw])
    (by rwa [hw]) List.length_ofFn
  rw [hw] at h
  change V (bghsv2Frame (x ++ w) ++ List.ofFn z) = true ↔ _
  exact (congrArg (fun q => V q = true) h).symm.to_iff

end PCP.BGHSV05
