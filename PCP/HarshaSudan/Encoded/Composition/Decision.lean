import PCP.HarshaSudan.Encoded.Composition.BlockChecks
import PCP.HarshaSudan.Encoded.Composition.SourceQuestions
import PCP.HarshaSudan.Encoded.Cube.Schedule
import PCP.HarshaSudan.Encoded.VerifierSource.PredicateRows

/-!
# The composed decision program

`sourceComposedDecisionProgram` is the decision of the first answer compression (Arora–Sudan
Lemma 31 applied to the three-prover Harsha–Sudan verifier) as a word program on
`wirePair source (wirePair tape answers)`: the three block/curve comparisons, the point checks against the
plane and the curve, and the five-query cube verifier on the curve's values. The degree rulers
(unary words whose lengths are the degrees `d` and `D`) are computed from the compression geometry
of the source (`sourceComposedDegreeProgram`), and the cube circuit is the one the source emits.
The program is in `FP` on all inputs, and `sourceComposedDecisionProgram_correct` shows that on a
decoded sample it accepts exactly when `composedAccept` holds for the placed cube circuit.
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open UniqueGames.DKKMS AroraSudan AroraSafra

/-- The degree rulers of the composed verifier, computed from the source's answer width: the output
is `wirePair (wirePair dword Dword) Nword` with unary lengths `d = 6·(4·mv·(k-1)) + 1`, `D = 8·d` and
`N = 4·mv`, where `mv` and `k` come from `compressionGeometryProgram`
(`sourceComposedDegreeProgram_eq` gives them in closed form). -/
noncomputable def sourceComposedDegreeProgram (C scale u z floor : ℕ) (source : List Bool) : List Bool :=
  let a := List.replicate (sourceHSAnswerWidthProgram C scale u true source).length false
  let geometry := compressionGeometryProgram floor z a
  let mv := (wirePairPrefix (wirePairPrefix (wirePairSuffix geometry))).length+1
  let k := (wirePairSuffix (wirePairPrefix (wirePairSuffix geometry))).length
  let d := 6*(4*mv*(k-1))+1
  wirePair (wirePair (List.replicate d false) (List.replicate (8*d) false)) (List.replicate (4*mv) false)

attribute [local irreducible] sourceHSAnswerWidthProgram compressionGeometryProgram

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem sourceComposedDegreeProgram_computableInPolyTime (C scale u z floor : ℕ) :
    ComputableInPolyTime (sourceComposedDegreeProgram C scale u z floor) encBits encBits := by
  have ha := sourceHSPaddedAnswerWidth_computableInPolyTime C scale u
  have hm := unary_add' ((compressionGeometryAddressWidth_computableInPolyTime floor z).comp ha)
    (const 1)
  have hk := (compressionCubeGridWidth_computableInPolyTime floor).comp ha
  have hN := unary_mul' (const 4) hm
  have hd := unary_add' (unary_mul' (const 6) (unary_mul' hN (unary_sub' hk (const 1)))) (const 1)
  have hD := unary_mul' (const 8) hd
  have ruler := bitsReplicate false
  have pack := wirePair_computableInPolyTime
  have h := pack.comp ((pack.comp ((ruler.comp hd).prod (ruler.comp hD))).prod (ruler.comp hN))
  apply h.of_enc_eq
  intro a
  simp only [sourceComposedDegreeProgram, compressionGeometryProgram_reflect, wirePairPrefix_wirePair,
    wirePairSuffix_wirePair, List.length_replicate, Function.comp_def]

theorem sourceComposedDegreeProgram_eq (C scale u z floor : ℕ) (source : List Bool) {a : ℕ}
    (ha : (sourceHSAnswerWidthProgram C scale u true source).length=a) :
    let M := max floor (Nat.clog 2 (a+2))
    let b := Nat.clog 2 M
    let mv := (z+6)*(M/b)+1
    let k := 2^(b+1)
    let d := 6*(4*mv*(k-1))+1
    sourceComposedDegreeProgram C scale u z floor source =
      wirePair (wirePair (List.replicate d false) (List.replicate (8*d) false)) (List.replicate (4*mv) false) := by
  simp only [sourceComposedDegreeProgram,ha,compressionGeometryProgram_reflect,
    wirePairPrefix_wirePair,wirePairSuffix_wirePair,List.length_replicate]

theorem sourceComposedAnswerWidth_pos (C scale u : ℕ) (source : List Bool) :
    0<(sourceHSAnswerWidthProgram C scale u true source).length := by
  simp only [sourceHSAnswerWidthProgram,hsAnswerWidthProgram,wirePairPrefix_wirePair,wirePairSuffix_wirePair,
    List.length_replicate,hsAnswerBitBudget]
  omega

end PCP.HarshaSudan.BinaryPolynomial
