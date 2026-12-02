import PCP.HarshaSudan.Encoded.Circuit.StreamBinding
import PCP.HarshaSudan.Encoded.Composition.FrontierCubeContext

/-!
# Cube context from a serialized circuit generator

A source-tape context can be hardwired into an already serialized circuit.
The polynomial-time adapter takes the same width-indexed byte emitter as
the circuit reader, and its gate-count theorem gives the exact overhead.
-/

namespace PCP.HarshaSudan.BinaryPolynomial

open UniqueGames.DKKMS

def frontierHSCircuitCodeProgram (gen : List Bool → List Bool)
    (C scale u : ℕ) (z : List Bool) : List Bool :=
  frontierCircuitWithContext
    (fun a => frontierHSContext C scale u (wirePairPrefix a) (wirePairSuffix a))
    (fun a => 3 * frontierHSPaddedAnswerWidth C scale u (wirePairPrefix a)) gen z

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSCircuitCodeProgram_computableInPolyTime (gen : List Bool → List Bool)
    (C scale u : ℕ) (hgen : ComputableInPolyTime gen encBits encBits) :
    ComputableInPolyTime (frontierHSCircuitCodeProgram gen C scale u) encBits encBits := by
  have hs := wirePairPrefix_computableInPolyTime
  have ht := wirePairSuffix_computableInPolyTime
  have hc := (frontierHSContext_computableInPolyTime C scale u).comp (hs.prod ht)
  have hlive := unary_mul' (const 3) ((frontierHSPaddedAnswerWidth_computableInPolyTime C scale u).comp hs)
  exact (frontierCircuitWithContext_computableInPolyTime hc hlive hgen).of_enc_eq fun _ => rfl

open Cslib.Circuits Cslib.Circuits.Boolean in
/-- Read the number of gates in the emitted answer circuit directly from its unary header. -/
theorem frontierHSCircuitCodeProgram_gateCount
    (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1) (C scale u : ℕ)
    (source tape : List Bool) :
    let fixed := wirePair (frontierHSContext C scale u source tape) []
    let n := fixed.length + 3 * frontierHSPaddedAnswerWidth C scale u source
    ((frontierHSCircuitCodeProgram (frontierCircuitGenerator circuits) C scale u
      (wirePair source tape)).takeWhile id).length = n + ((circuits n).size + 1) := by
  dsimp only [frontierHSCircuitCodeProgram, frontierCircuitWithContext]
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair, frontierCircuitGenerator,
    List.length_replicate, List.drop_succ_cons, List.drop_zero]
  rw [frontierBindPrefix_circuitBits_gateCount, Cslib.Circuits.Circuit.length_code_fst]
  apply congrArg (fun n => (wirePair (frontierHSContext C scale u source tape) []).length +
    3 * frontierHSPaddedAnswerWidth C scale u source + ((circuits n).size + 1))
  simp only [List.length_replicate, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

noncomputable def frontierHSCubeContext (gen : List Bool → List Bool)
    (C scale u z floor c₀ c₁ : ℕ) (ρ : ℝ) : List Bool → List Bool :=
  frontierHSCubeContextWithCode (frontierHSCircuitCodeProgram gen C scale u) C scale u z floor c₀ c₁ ρ

open Turing.MultiTapeTM in
theorem frontierHSCubeContext_computableInPolyTime (gen : List Bool → List Bool)
    (C scale u z floor c₀ c₁ : ℕ) (ρ : ℝ)
    (hgen : ComputableInPolyTime gen encBits encBits) :
    ComputableInPolyTime (frontierHSCubeContext gen C scale u z floor c₀ c₁ ρ) encBits encBits :=
  frontierHSCubeContextWithCode_computableInPolyTime _ C scale u z floor c₀ c₁ ρ
    (frontierHSCircuitCodeProgram_computableInPolyTime gen C scale u hgen)

end PCP.HarshaSudan.BinaryPolynomial
