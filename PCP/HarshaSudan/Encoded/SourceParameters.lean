import PCP.HarshaSudan.Encoded.FrontierSourceParameters
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Logarithmic parameters of the source, in unary

The parameters of the Lemma 4 construction are built from ceiling binary logarithms of the encoded
input length. `clogRuler z` writes `⌈log₂ |z|⌉` in unary. The file computes, in
unary and in polynomial time, `L = ⌈log₂ (c·n)⌉`, `⌈log₂ L⌉`, the block count
`mm = ⌊L / (scale·⌈log₂ L⌉)⌋` and the exponent `⌈L / mm⌉`.
-/

namespace PCP.HarshaSudan
section

/-- The unary representation of the ceiling binary logarithm of a word length. -/
def clogRuler (z : List Bool) : List Bool :=
  List.replicate (Nat.clog 2 z.length) true

@[simp] theorem length_clogRuler (z : List Bool) :
    (clogRuler z).length = Nat.clog 2 z.length := by
  simp [clogRuler]

/-- `L = ⌈log₂ (c·n)⌉` in unary, for a unary size word of length `n`: the first logarithm in the
parameter schedule of Lemma 4. -/
def sourceClogRuler (c : ℕ) (nWord : List Bool) : List Bool :=
  List.replicate (Nat.clog 2 (c * nWord.length)) true

/-- `⌈log₂ L⌉` in unary, with `L = ⌈log₂ (c·n)⌉`: the second logarithm in the parameter schedule
of Lemma 4. -/
def sourceDoubleClogRuler (c : ℕ) (nWord : List Bool) : List Bool :=
  clogRuler (sourceClogRuler c nWord)

/-- The block count `mm = ⌊L / (scale·⌈log₂ L⌉)⌋` in unary, with `L = ⌈log₂ (c·n)⌉`. -/
def sourceMMProgram (c scale : ℕ) (nWord : List Bool) : List Bool :=
  List.replicate
    (Nat.clog 2 (c * nWord.length) /
      (scale * Nat.clog 2 (Nat.clog 2 (c * nWord.length)))) true

/-- The exponent `⌈L / mm⌉` in unary, computed as `⌊(L + mm - 1) / mm⌋`, with
`L = ⌈log₂ (c·n)⌉` and `mm` as in `sourceMMProgram`. -/
def sourceEProgram (c scale : ℕ) (nWord : List Bool) : List Bool :=
  let L := Nat.clog 2 (c * nWord.length)
  let mm := L / (scale * Nat.clog 2 L)
  List.replicate ((L + (mm - 1)) / mm) true

@[simp] theorem length_sourceClogRuler (c : ℕ) (nWord : List Bool) :
    (sourceClogRuler c nWord).length = Nat.clog 2 (c * nWord.length) := by
  simp [sourceClogRuler]

@[simp] theorem length_sourceDoubleClogRuler (c : ℕ) (nWord : List Bool) :
    (sourceDoubleClogRuler c nWord).length =
      Nat.clog 2 (Nat.clog 2 (c * nWord.length)) := by
  simp [sourceDoubleClogRuler]

theorem sourceMMProgram_length (c scale : ℕ) (nWord : List Bool) :
    (sourceMMProgram c scale nWord).length =
      Nat.clog 2 (c * nWord.length) /
        (scale * Nat.clog 2 (Nat.clog 2 (c * nWord.length))) := by
  simp [sourceMMProgram]

theorem sourceEProgram_length (c scale : ℕ) (nWord : List Bool)
    : (sourceEProgram c scale nWord).length =
      (Nat.clog 2 (c * nWord.length) +
        (Nat.clog 2 (c * nWord.length) /
          (scale * Nat.clog 2 (Nat.clog 2 (c * nWord.length))) - 1)) /
        (Nat.clog 2 (c * nWord.length) /
          (scale * Nat.clog 2 (Nat.clog 2 (c * nWord.length)))) := by
  simp [sourceEProgram]

end
end PCP.HarshaSudan
