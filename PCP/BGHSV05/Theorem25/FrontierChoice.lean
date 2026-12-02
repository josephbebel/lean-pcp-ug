import PCP.BGHSV05.FrontierSourceNTIME
import PCP.BGHSV05.Spec.Proposition72

/-! The semantic choice tape of Proposition 7.2 from a Frontier certificate verifier. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

def frontierCertificateChoice (V : List Bool × List Bool → Bool) : NondeterministicMachine Bool :=
  fun x _ _ y z => V (x ++ List.ofFn y, List.ofFn z) = true

theorem frontierCertificateChoice_iff (V : List Bool × List Bool → Bool)
    (x : List Bool) (T K : ℕ) (y : Fin K → Bool) :
    (∃ z : Fin T → Bool, frontierCertificateChoice V x T K y z) ↔
      ∃ w : List Bool, w.length = T ∧ V (x ++ List.ofFn y, w) = true := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨List.ofFn z, by simp, hz⟩
  · rintro ⟨w, hw, hv⟩
    let z : Fin T → Bool := fun i => getElem w i.val (by simpa only [hw] using i.isLt)
    have he : List.ofFn z = w := by
      apply List.ext_getElem (by simpa only [List.length_ofFn] using hw.symm)
      intro i h₁ h₂
      rw [List.getElem_ofFn]
    exact ⟨z, by simpa only [frontierCertificateChoice, he] using hv⟩

/-- Padding the certificate to the linear bound gives the same witness form consumed by
the repeated-input transport. -/
theorem FrontierBinaryPairLanguageInNTIME.exists_choiceVerifier
    (L : FrontierBinaryPairLanguageInNTIME) :
    ∃ (V : List Bool × List Bool → Bool) (c : ℕ), 0 < c ∧
      ComputableInO V (encPair encBits encBits) encBool
        (fun p => (encPair encBits encBits p).length)
        (fun p => (encPair encBits encBits p).length) ∧
      ∀ (x : List Bool) (K T : ℕ) (y : PCP.BGHSV04.ImplicitInput K 1),
        c * L.time (x.length + K) + c ≤ T →
        (L.language K x y ↔
          ∃ z : Fin T → Bool, frontierCertificateChoice V x T K
            (fun i => PCP.BGHSV04.eccFinTwoToBool (y i)) z) := by
  obtain ⟨V, c, hV, hcorrect⟩ := L.exists_verifier
  refine ⟨V, c + 1, by omega, hV, fun x K T y hT => ?_⟩
  have hb : finTwoToBool = PCP.BGHSV04.eccFinTwoToBool := by
    funext b
    fin_cases b <;> rfl
  rw [frontierCertificateChoice_iff]
  have hT' : c * L.time (x.length + K) + c ≤ T := by
    have hmul := Nat.mul_le_mul_right (L.time (x.length + K)) (Nat.le_succ c)
    exact (Nat.add_le_add hmul (Nat.le_succ c)).trans hT
  simpa only [hb] using hcorrect x K y T hT'

end PCP.BGHSV05
