import PCP.HarshaSudan.Encoded.APPrimeGrid.Enum
import PCP.HarshaSudan.Encoded.MIP.GridDigit
import PCP.HarshaSudan.Encoded.FrontierField.Eval
import PCP.HarshaSudan.Encoded.BinaryField.PrimitiveOrder
import PCP.HarshaSudan.Encoded.Graph.HomogeneousVector

/-!
# The embedded grid element at a numeric slot

`embeddedGridWordProgram` maps a slot `l < 2^|inner|` to the outer coefficient word of `ι(h_l)`,
where `h_l` is the inner field element whose coefficient word is the binary expansion of `l` and
`ι` is the embedding sending the inner root to `beta`.  The program runs in polynomial time, and
`embeddedGridWordProgram_reflect` computes its value.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan Polynomial
open UniqueGames.DKKMS

/-- The outer coefficient word of `ι(h_l)`, where `h_l` has the binary expansion of `l` as its
coefficient word.  The input is `wirePair inner (wirePair outer (wirePair beta (wirePair cap l)))`, with `l` in
unary and `cap` a list of length at least `2^|inner|`. -/
def embeddedGridWordProgram (z : List Bool) : List Bool :=
  let inner := wirePairPrefix z
  let outer := wirePairPrefix (wirePairSuffix z)
  let beta := wirePairPrefix (wirePairSuffix (wirePairSuffix z))
  let cap := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix z)))
  let l := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix z)))
  let ruler := orderRulerProgram (wirePair inner cap)
  let bits := gridDigitProgram 0 (wirePair inner (wirePair ruler l))
  padCoefficientWord outer.length (frontierEval outer beta bits)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem embeddedGridWordProgram_computableInPolyTime :
    ComputableInPolyTime embeddedGridWordProgram encBits encBits := by
  have head := wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have tail₂ := tail.comp tail
  have tail₃ := tail.comp tail₂
  have pack := wirePair_computableInPolyTime
  have hcap := head.comp tail₃
  have hruler := orderRulerProgram_computableInPolyTime head hcap
  have hbits := (gridDigitProgram_computableInPolyTime 0).comp
    (pack.comp (head.prod (pack.comp (hruler.prod (tail.comp tail₃)))))
  have heval := frontierEvalPadded_computableInPolyTime.comp
    (((head.comp tail).prod (head.comp tail₂)).prod hbits)
  apply heval.of_enc_eq
  intro z
  simp only [embeddedGridWordProgram, Function.comp_def]
  rw [padCoefficientWord_eq_append _ _ (frontierEval_length_le _ _ _)]



theorem embeddedGridWordProgram_length (inner outer beta cap l : List Bool) :
    (embeddedGridWordProgram
      (wirePair inner (wirePair outer (wirePair beta (wirePair cap l))))).length = outer.length := by
  simp only [embeddedGridWordProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    padCoefficientWord_length]

/-- When `2^|inner| ≤ |cap|`, the digit program recovers from the unary slot `l` the coefficient
word of `l` in binary, so the same `l` indexes the grid word and the amplification exponent. -/
theorem gridDigit_rank (inner cap : List Bool)
    (hcap : 2 ^ inner.length ≤ cap.length)
    (l : Fin (2 ^ inner.length)) :
    gridDigitProgram 0 (wirePair inner
      (wirePair (orderRulerProgram (UniqueGames.DKKMS.wirePair inner cap))
        (List.replicate l.val true))) =
      List.ofFn ((boolFunIndex inner.length).symm l) := by
  rw [orderRulerProgram_replicate inner cap hcap]
  erw [gridDigitProgram_reflect inner (List.replicate (2 ^ inner.length) false)
    (List.replicate l.val true) 0 (by simp) (by simp)]
  simp [Nat.mod_eq_of_lt l.isLt]

/-- Evaluating a coefficient word at the decoded `beta` (Horner's rule, `frontierEval`) computes the
embedding `ι` of the inner quotient field into the outer one that sends the root to `beta`. -/
theorem frontierEval_lift (inner outer beta word : List Bool)
    (hroot : Polynomial.aeval
      (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0) :
    AdjoinRoot.mk (modulus outer)
      (decode (frontierEval outer beta word)) =
    (AdjoinRoot.liftAlgHom (modulus inner)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
      (AdjoinRoot.mk (modulus inner) (decode word)) := by
  rw [frontierEval_reflect]
  change Polynomial.aeval
      (AdjoinRoot.mk (modulus outer) (decode beta)) (decode word) =
    AdjoinRoot.liftAlgHom (modulus inner)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot
      (AdjoinRoot.mk (modulus inner) (decode word))
  erw [AdjoinRoot.liftAlgHom_mk]
  rfl

/-- `embeddedGridWordProgram` at slot `l` decodes to `ι(h_l)`. -/
theorem embeddedGridWordProgram_reflect (inner outer beta cap : List Bool)
    (l : Fin (2 ^ inner.length)) (hcap : 2 ^ inner.length ≤ cap.length)
    (hroot : Polynomial.aeval
      (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0) :
    AdjoinRoot.mk (modulus outer)
      (decode (embeddedGridWordProgram
        (wirePair inner (wirePair outer (wirePair beta (wirePair cap
          (List.replicate l.val true))))))) =
    (AdjoinRoot.liftAlgHom (modulus inner)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
      (AdjoinRoot.mk (modulus inner)
        (decode (List.ofFn ((boolFunIndex inner.length).symm l)))) := by
  simp only [embeddedGridWordProgram, wirePairPrefix_wirePair,
    wirePairSuffix_wirePair]
  have hrank := gridDigit_rank inner cap hcap l
  rw [hrank, decode_padCoefficientWord outer.length _ (frontierEval_length_le outer beta _)]
  exact frontierEval_lift inner outer beta _ hroot

end BinaryPolynomial
end
end PCP.HarshaSudan
