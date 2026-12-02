import PCP.HarshaSudan.Encoded.FrontierCNFParser
import PCP.HarshaSudan.Encoded.BinaryField.FrontierModulusSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog

/-! Parameters and field selection for the Frontier source search. -/

namespace PCP.HarshaSudan

def frontierSourceMM (c scale n : ℕ) : ℕ :=
  let L := Nat.clog 2 (c * n)
  L / (scale * Nat.clog 2 L)

def frontierSourceE (c scale n : ℕ) : ℕ :=
  let L := Nat.clog 2 (c * n)
  let mm := frontierSourceMM c scale n
  (L + (mm - 1)) / mm

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceMM_computableInPolyTime (c scale : ℕ) :
    ComputableInPolyTime (frontierSourceMM c scale) encUnary encUnary := by
  have hL := binary_clog_two.comp (unary_to_binary.comp (unary_mul' (const c) (id' (encIn := encUnary))))
  have hD := binary_clog_two.comp (unary_to_binary.comp hL)
  exact unary_div' hL (unary_mul' (const scale) hD)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceE_computableInPolyTime (c scale : ℕ) :
    ComputableInPolyTime (frontierSourceE c scale) encUnary encUnary := by
  have hL := binary_clog_two.comp (unary_to_binary.comp (unary_mul' (const c) (id' (encIn := encUnary))))
  have hm := frontierSourceMM_computableInPolyTime c scale
  exact unary_div' (unary_add' hL (unary_sub' hm (const 1))) hm

/-- The unary word of length `2^(scale+1)·(c(2|z|+3))^scale`. -/
def sourceCapProgram (c scale : ℕ) (z : List Bool) : List Bool :=
  List.replicate (2 ^ (scale + 1) * (c * (2 * z.length + 3)) ^ scale) false

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceCapProgram_length_computableInPolyTime (c scale : ℕ) :
    ComputableInPolyTime (fun z => (sourceCapProgram c scale z).length) encBits encUnary := by
  have hq := unary_mul' (const c) (unary_add' (unary_mul' (const 2) length_bits) (const 3))
  have h := unary_mul' (const (2 ^ (scale + 1))) ((unary_pow scale).comp hq)
  exact h.of_enc_eq fun _ => by simp [sourceCapProgram, Function.comp_def]

/-- The all-`false` word whose length is the `u`-th power of the length of
`sourceCapProgram`: the bound on the number of outer candidates tried. -/
def sourceOuterCapProgram (C scale u : ℕ) (z : List Bool) : List Bool :=
  List.replicate ((sourceCapProgram C scale z).length ^ u) false

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceOuterCapProgram_length_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun z => (sourceOuterCapProgram C scale u z).length) encBits encUnary :=
  ((unary_pow u).comp (sourceCapProgram_length_computableInPolyTime C scale)).of_enc_eq
    fun z => by simp [sourceOuterCapProgram, Function.comp_def]

/-- Compute the outer and inner lower coefficient words for the source. -/
def frontierSourceModuli (C scale u : ℕ) (source : List Bool) : List Bool × List Bool :=
  let e := frontierSourceE C scale (frontierTotalSourceSize source)
  (frontierPrimitiveModulusSearch (u * e) (sourceOuterCapProgram C scale u source).length,
    frontierPrimitiveModulusSearch e (sourceCapProgram C scale source).length)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceModuli_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (frontierSourceModuli C scale u) encBits
      (Turing.MultiTapeTM.encPair encBits encBits) := by
  have he := (frontierSourceE_computableInPolyTime C scale).comp frontierTotalSourceSize_computableInPolyTime
  have hi := frontierPrimitiveModulusSearch_computableInPolyTime.comp
    (he.prod (sourceCapProgram_length_computableInPolyTime C scale))
  have ho := frontierPrimitiveModulusSearch_computableInPolyTime.comp
    ((unary_mul' (const u) he).prod (sourceOuterCapProgram_length_computableInPolyTime C scale u))
  exact ho.prod hi

end PCP.HarshaSudan
