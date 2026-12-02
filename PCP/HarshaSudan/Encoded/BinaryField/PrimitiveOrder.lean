import PCP.HarshaSudan.Encoded.BinaryField.FrontierPrimitiveOrder
import PCP.HarshaSudan.Encoded.FrontierField.Eval
import PCP.HarshaSudan.Encoded.BinaryField.FrontierZero
import PCP.HarshaSudan.BinaryField.PrimitiveOrder
import UniqueGames.DKKMS.WirePair

/-! Bounded unary rulers and Boolean word lemmas. -/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open UniqueGames.DKKMS

/-- A zero word of length `2 ^ lower.length`, capped by the supplied word length.
An empty lower word retains the initial singleton. -/
def orderRulerProgram (z : List Bool) : List Bool :=
  let lower := wirePairPrefix z
  List.replicate
    (if lower.isEmpty then 1 else min (wirePairSuffix z).length (2 ^ lower.length)) false

theorem orderRulerProgram_pair (lower cap : List Bool) :
    orderRulerProgram (wirePair lower cap) =
      List.replicate (if lower.isEmpty then 1 else min cap.length (2 ^ lower.length)) false := by
  simp only [orderRulerProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem orderRulerProgram_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {lower cap : α → List Bool} (hl : ComputableInPolyTime lower enc encBits)
    (hc : ComputableInPolyTime cap enc encBits) :
    ComputableInPolyTime (fun a => orderRulerProgram (wirePair (lower a) (cap a))) enc encBits := by
  have he := length_bits.comp hl
  have hpow := binary_pow' (const 2) he
  have h := (bitsReplicate false).comp (ComputableInPolyTime.ite'
    (bitsIsEmpty.comp hl) (const 1) (binary_min_unary' (length_bits.comp hc) hpow))
  apply h.of_enc_eq
  intro a
  simp only [orderRulerProgram_pair, Function.comp_def]

theorem orderRulerProgram_replicate (lower cap : List Bool)
    (hcap : 2 ^ lower.length ≤ cap.length) :
    orderRulerProgram (wirePair lower cap) =
      List.replicate (2 ^ lower.length) false := by
  rw [orderRulerProgram_pair]
  cases lower with
  | nil => rfl
  | cons b lower =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, min_eq_right hcap]

end BinaryPolynomial
end
end PCP.HarshaSudan
