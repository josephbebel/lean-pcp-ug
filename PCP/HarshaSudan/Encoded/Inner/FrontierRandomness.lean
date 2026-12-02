import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max

namespace PCP.HarshaSudan.BinaryPolynomial

/-- Cap the inner tape length at the ceiling logarithm of the source length plus two. -/
def composedSourceInnerRandomnessValue (p : ℕ) (width : List Bool → ℕ) (source : List Bool) : ℕ :=
  let c := Nat.clog 2 (source.length+2)
  min (p*min (2^(width source)) c+5*min (2^(p*width source)) c) c
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem composedSourceInnerRandomnessValue_computableInPolyTime (p : ℕ)
    {width : List Bool → ℕ} (hw : ComputableInPolyTime width encBits encUnary) :
    ComputableInPolyTime (composedSourceInnerRandomnessValue p width) encBits encUnary := by
  have hc := binary_clog_two.comp (unary_to_binary.comp (unary_add' length_bits (const 2)))
  have hfirst := hc.binary_min_unary' (binary_two_pow.comp hw)
  have hsecond := hc.binary_min_unary' (binary_two_pow.comp (unary_mul' (const p) hw))
  have h := unary_min' (unary_add' (unary_mul' (const p) hfirst)
    (unary_mul' (const 5) hsecond)) hc
  apply h.of_enc_eq
  intro source
  simp only [composedSourceInnerRandomnessValue, Function.comp_def, min_comm]
theorem composedSourceInnerRandomnessValue_le (p : ℕ) (width : List Bool → ℕ) (source : List Bool) :
    composedSourceInnerRandomnessValue p width source ≤ Nat.clog 2 (source.length+2) :=
  min_le_right _ _

/-- The random tape of the composed verifier in unary: the outer verifier's tape `ruler source`
followed by `composedSourceInnerRandomnessValue p width source` inner bits. -/
def composedSourceRandomnessProgram (p : ℕ) (width : List Bool → ℕ)
    (ruler : List Bool → List Bool) (source : List Bool) : List Bool :=
  ruler source ++ List.replicate (composedSourceInnerRandomnessValue p width source) false
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem composedSourceRandomnessProgram_computableInPolyTime (p : ℕ)
    {width : List Bool → ℕ} {ruler : List Bool → List Bool}
    (hw : ComputableInPolyTime width encBits encUnary)
    (hr : ComputableInPolyTime ruler encBits encBits) :
    ComputableInPolyTime (composedSourceRandomnessProgram p width ruler) encBits encBits :=
  bitsAppend hr ((bitsReplicate false).comp (composedSourceInnerRandomnessValue_computableInPolyTime p hw))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem composedSourceTapeCount_computableInPolyTime (p : ℕ)
    {width : List Bool → ℕ} {ruler : List Bool → List Bool}
    (hw : ComputableInPolyTime width encBits encUnary)
    (houter : ComputableInPolyTime (fun source => 2^(ruler source).length) encBits encUnary) :
    ComputableInPolyTime (fun source => 2^(composedSourceRandomnessProgram p width ruler source).length)
      encBits encUnary := by
  have hcap := unary_mul' (const 2) (unary_add' length_bits (const 2))
  have hinner := binary_to_unary_bounded
    (binary_two_pow.comp (composedSourceInnerRandomnessValue_computableInPolyTime p hw))
    hcap (fun source =>
      (Nat.pow_le_pow_right (by norm_num) (composedSourceInnerRandomnessValue_le p width source)).trans
        (by
          have hpos : 0 < Nat.clog 2 (source.length + 2) := Nat.clog_pos (by decide) (by omega)
          have hlt := Nat.pow_pred_clog_lt_self 2 (show 1 < source.length + 2 by omega)
          calc
            2 ^ Nat.clog 2 (source.length + 2) = 2 ^ (Nat.clog 2 (source.length + 2)).pred * 2 := by
              conv_lhs => rw [← Nat.succ_pred_eq_of_pos hpos]
              rw [pow_succ]
            _ ≤ 2 * (source.length + 2) := by omega))
  apply (unary_mul' houter hinner).of_enc_eq
  intro source
  simp only [composedSourceRandomnessProgram, List.length_append, List.length_replicate, pow_add,
    Function.comp_def]

end PCP.HarshaSudan.BinaryPolynomial
