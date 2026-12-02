import PCP.HarshaSudan.Encoded.MIP.FrontierGridDigit
import PCP.HarshaSudan.Encoded.BinaryField.FrontierArithmetic
import UniqueGames.DKKMS.WirePair

/-!
# Products over the coefficient-word grid

`gridProductProgram` computes, over the binary field `𝔽₂[X]/(modulus lower)`, the product
`∏_{q < N, q ≠ h} (x + g_q)`, where `g_q` is the grid element of rank `q` given by
`frontierHSNodeDigit` (in characteristic two `x + g_q = x - g_q`, so this is the numerator of a
Lagrange basis polynomial). The loop runs `N` times, `N` being read as a length, so the program is
in `FP`; `gridProductProgram_value` gives its value.
-/

namespace PCP.HarshaSudan
section
namespace HSArbitraryGridProduct

open UniqueGames.DKKMS
open PCP.HarshaSudan
open PCP.HarshaSudan.BinaryPolynomial

/-- The factor `x + g_index` of the product, where `index` is the grid element's rank.
The control word is `wirePair lower (wirePair N (wirePair x excludedRank))`; taking the
excluded rank equal to `N` keeps every factor. -/
def gridFactor (ctrl : List Bool) (index : ℕ) : List Bool :=
  let lower := wirePairPrefix ctrl
  let N := wirePairPrefix (wirePairSuffix ctrl)
  let x := wirePairPrefix (wirePairSuffix (wirePairSuffix ctrl))
  let node := PCP.HarshaSudan.frontierHSNodeDigit lower.length N.length index 0
  Cslib.AffineDisperser.Li.polyAdd x node

attribute [irreducible] gridFactor

/-- The accumulator after `n` steps of the product loop, defined by recursion on `n`. -/
def gridProductWord (ctrl : List Bool) : ℕ → List Bool
  | 0 => [true]
  | n + 1 =>
      let lower := wirePairPrefix ctrl
      let acc := gridProductWord ctrl n
      let factor := gridFactor ctrl n
      let product := frontierGraphModularMul lower acc factor
      if n = (wirePairSuffix (wirePairSuffix (wirePairSuffix ctrl))).length then acc else product

/-- The field value of the accumulator after `n` steps: the product over `q < n`, `q ≠ h`, of the
factors `x + g_q`. -/
noncomputable def gridProductSpec (ctrl : List Bool) (n : ℕ) :
    AdjoinRoot (modulus (wirePairPrefix ctrl)) :=
  let lower := wirePairPrefix ctrl
  let N := wirePairPrefix (wirePairSuffix ctrl)
  let x := wirePairPrefix (wirePairSuffix (wirePairSuffix ctrl))
  let h := wirePairSuffix (wirePairSuffix (wirePairSuffix ctrl))
  ∏ q ∈ Finset.range n,
    if q = h.length then 1 else
      AdjoinRoot.mk (modulus lower)
        (decode (Cslib.AffineDisperser.Li.polyAdd x (PCP.HarshaSudan.frontierHSNodeDigit lower.length N.length q 0)))

theorem gridProductSpec_succ (ctrl : List Bool) (n : ℕ) :
    gridProductSpec ctrl (n + 1) =
      gridProductSpec ctrl n *
        (if n = (wirePairSuffix (wirePairSuffix (wirePairSuffix ctrl))).length then 1 else
          AdjoinRoot.mk (modulus (wirePairPrefix ctrl))
            (decode (Cslib.AffineDisperser.Li.polyAdd (wirePairPrefix (wirePairSuffix (wirePairSuffix ctrl)))
                (PCP.HarshaSudan.frontierHSNodeDigit (wirePairPrefix ctrl).length
                  (wirePairPrefix (wirePairSuffix ctrl)).length n 0)))) := by
  simp [gridProductSpec, Finset.prod_range_succ]

/-- Multiply the first `N` grid factors, skipping the excluded rank. -/
def gridProductProgram (ctrl : List Bool) : List Bool :=
  gridProductWord ctrl (wirePairPrefix (wirePairSuffix ctrl)).length

theorem gridProductProgram_eq (ctrl : List Bool) :
    gridProductProgram ctrl = gridProductWord ctrl (wirePairPrefix (wirePairSuffix ctrl)).length :=
  rfl

theorem gridProductWord_length_le (ctrl : List Bool) (n : ℕ) :
    (gridProductWord ctrl n).length ≤ max 1 (wirePairPrefix ctrl).length := by
  induction n with
  | zero => simp [gridProductWord]
  | succ n ih =>
    simp only [gridProductWord]
    split
    · exact ih
    · exact (frontierGraphModularMul_length_le _ _ _).trans (Nat.le_max_right _ _)

theorem gridProductWord_value (ctrl : List Bool) (n : ℕ)
    [Fact (Irreducible (modulus (wirePairPrefix ctrl)))] :
    AdjoinRoot.mk (modulus (wirePairPrefix ctrl)) (decode (gridProductWord ctrl n)) =
      gridProductSpec ctrl n := by
  induction n with
  | zero => simp [gridProductWord, gridProductSpec, decode, bit]
  | succ n ih =>
    rw [gridProductWord, gridProductSpec_succ]
    by_cases h : n = (wirePairSuffix (wirePairSuffix (wirePairSuffix ctrl))).length
    · simpa only [if_pos h, mul_one] using ih
    · simp only [h, ↓reduceIte, frontierGraphModularMul_reflect, ih, gridFactor]

/-- `gridProductProgram` decodes to `∏_{q < N, q ≠ h} (x + g_q)` in `𝔽₂[X]/(modulus lower)`. -/
theorem gridProductProgram_value (ctrl : List Bool)
    [Fact (Irreducible (modulus (wirePairPrefix ctrl)))] :
    AdjoinRoot.mk (modulus (wirePairPrefix ctrl))
      (decode (gridProductProgram ctrl)) =
      ∏ q ∈ Finset.range (wirePairPrefix (wirePairSuffix ctrl)).length,
        if q = (wirePairSuffix (wirePairSuffix (wirePairSuffix ctrl))).length then 1 else
          AdjoinRoot.mk (modulus (wirePairPrefix ctrl))
            (decode (Cslib.AffineDisperser.Li.polyAdd (wirePairPrefix (wirePairSuffix (wirePairSuffix ctrl)))
                (PCP.HarshaSudan.frontierHSNodeDigit (wirePairPrefix ctrl).length
                  (wirePairPrefix (wirePairSuffix ctrl)).length q 0))) := by
  rw [gridProductProgram_eq, gridProductWord_value]
  rfl

end HSArbitraryGridProduct
end
end PCP.HarshaSudan
