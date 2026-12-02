import PCP.HarshaSudan.Encoded.Uniform.ProofBlockVerifier
import UniqueGames.DKKMS.WirePairReader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

namespace PCP.HarshaSudan.BinaryPolynomial

open UniqueGames.DKKMS

/-- Assemble the sixteen one-bit queries of the encoded seed verifier. -/
noncomputable def frontierSeedPCPVerifier (ruler : List Bool → List Bool)
    (address : Fin 16 → List Bool → ℕ) (verdict : List Bool → List Bool) :
    Cslib.Complexity.PCPVerifier (List Bool) :=
  let locate := fun (slot : Fin 16) (p : List Bool × List Bool) => address slot (wirePair p.1 p.2)
  let position := fun p : (List Bool × List Bool) × ℕ =>
    if h : p.2 < 16 then locate ⟨p.2,h⟩ p.1 else 0
  let test := fun p : (List Bool × List Bool) × List Bool =>
    decide (verdict (wirePair p.1.1 (wirePair p.1.2 p.2)) = [true])
  proofBlockPCPVerifier 16 (fun source => (ruler source).length) (fun _ => 1) position test

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSeedPCPVerifier_polyTime (ruler : List Bool → List Bool)
    (address : Fin 16 → List Bool → ℕ) (verdict : List Bool → List Bool)
    (hruler : ComputableInPolyTime ruler encBits encBits)
    (haddress : ∀ slot, ComputableInPolyTime (address slot) encBits encUnary)
    (hverdict : ComputableInPolyTime verdict encBits encBits) :
    (frontierSeedPCPVerifier ruler address verdict).PolyTime encBits := by
  let locate := fun (slot : Fin 16) (p : List Bool × List Bool) => address slot (wirePair p.1 p.2)
  let test := fun p : (List Bool × List Bool) × List Bool =>
    decide (verdict (wirePair p.1.1 (wirePair p.1.2 p.2)) = [true])
  have ha (slot : Fin 16) : ComputableInPolyTime (locate slot) (encPair encBits encBits) encUnary := by
    apply ((haddress slot).comp wirePair_computableInPolyTime).of_enc_eq
    intro p
    simp only [locate, Function.comp_def]
  have hd : ComputableInPolyTime test (encPair (encPair encBits encBits) encBits) encBool := by
    let st := encPair encBits encBits
    have hst := fst st encBits
    have hpack := wirePair_computableInPolyTime.comp (((fst encBits encBits).comp hst).prod
      (wirePair_computableInPolyTime.comp (((snd encBits encBits).comp hst).prod (snd st encBits))))
    have h := hverdict.comp hpack
    apply (bool_and' (unary_eq' (length_bits.comp h) (const 1))
      (bitsGetDWithInput h (const 0) false)).of_enc_eq
    intro p
    have hflag (w : List Bool) : decide (w = [true]) =
        (decide (w.length = 1) && w.getD 0 false) := by
      cases w with
      | nil => rfl
      | cons b w => cases w <;> cases b <;> rfl
    simp only [test, Function.comp_def, hflag]
  exact proofBlockPCPVerifier_polyTime 16
    (unary_to_binary.comp (length_bits.comp hruler)) (const 1)
    (proofBlockAddress_computableInPolyTime 16 locate ha) hd

end PCP.HarshaSudan.BinaryPolynomial
