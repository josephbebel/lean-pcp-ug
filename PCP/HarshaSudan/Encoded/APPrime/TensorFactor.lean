import PCP.HarshaSudan.Encoded.APPrime.LagrangeBasis
import PCP.HarshaSudan.Encoded.MIP.TapeSlot
import UniqueGames.DKKMS.WirePair
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Ordered tensor product of Lagrange factors

A word program `tensorFactorProgram` computing, in the outer binary
field, the product `∏_{i < dim} L_{h_i}(x_i)` of Lagrange basis polynomials of the embedded inner
field, taken in the slot order of `gridExtend`. This is the tensor-product factor of the grid
interpolation formula used for the problem `AP'` (Definition 22 of Harsha–Sudan, *Small PCPs with
low query complexity*); `tensorFactorProgram_reflect` states its value.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open Polynomial
open UniqueGames.DKKMS
open scoped BigOperators

/-- Factor number `index` of the tensor product. With
`ctrl = wirePair (wirePair outer (wirePair inner beta)) (wirePair (wirePair innerFlat outerFlat) cap)` and unary
`index = i`, it reads slot `i` of `innerFlat` (an inner-field point `h`) and slot `i` of
`outerFlat` (an outer-field coordinate `x`) and returns the Lagrange basis polynomial of the grid
at `h`, evaluated at `x` (`tensorFactorAt_reflect`). -/
def tensorFactorAt (z : List Bool) : List Bool :=
  let ctrl := wirePairPrefix z
  let index := wirePairSuffix z
  let geometry := wirePairPrefix ctrl
  let outer := wirePairPrefix geometry
  let inner := wirePairPrefix (wirePairSuffix geometry)
  let flats := wirePairPrefix (wirePairSuffix ctrl)
  let innerFlat := wirePairPrefix flats
  let outerFlat := wirePairSuffix flats
  let cap := wirePairSuffix (wirePairSuffix ctrl)
  let h := tapeFieldSlotProgram (wirePair (List.replicate inner.length false)
    (wirePair index innerFlat))
  let x := tapeFieldSlotProgram (wirePair (List.replicate outer.length false)
    (wirePair index outerFlat))
  lagrangeBasisProgram (wirePair geometry (wirePair (wirePair h x) cap))

attribute [local irreducible] tapeFieldSlotProgram lagrangeBasisProgram
  frontierGraphModularMul tensorFactorAt

theorem tensorFactorAt_length_le (ctrl index : List Bool) :
    (tensorFactorAt (wirePair ctrl index)).length ≤
      (wirePairPrefix (wirePairPrefix ctrl)).length := by
  simp only [tensorFactorAt, lagrangeBasisProgram, wirePairPrefix_wirePair,
    wirePairSuffix_wirePair]
  exact frontierRemainder_length_le _ _

/-- The product, modulo the outer modulus, of the factors
`tensorFactorAt (wirePair ctrl (replicate i false))` for `i < n`, multiplied in index order (the slot
order of `Fin (mm+2)` in `gridExtend`). -/
def tensorFactorProduct (ctrl : List Bool) : ℕ → List Bool
  | 0 => [true]
  | n + 1 => frontierGraphModularMul (wirePairPrefix (wirePairPrefix ctrl))
      (tensorFactorProduct ctrl n) (tensorFactorAt (wirePair ctrl (List.replicate n false)))

/-- One step of the loop computing `tensorFactorProduct`: the state
`wirePair (wirePair acc index) ctrl`, with unary `index = i`, becomes
`wirePair (wirePair (acc * factor_i) (index ++ [false])) ctrl`. -/
def tensorFactorStep (z : List Bool) : List Bool :=
  let state := wirePairPrefix z
  let ctrl := wirePairSuffix z
  let acc := wirePairPrefix state
  let index := wirePairSuffix state
  let factor := tensorFactorAt (wirePair ctrl index)
  let next := frontierGraphModularMul (wirePairPrefix (wirePairPrefix ctrl)) acc factor
  wirePair (wirePair next (index ++ [false])) ctrl

/-- The initial loop state: accumulator `1` (the word `[true]`) and index `0`. -/
def tensorFactorInit (ctrl : List Bool) : List Bool :=
  wirePair (wirePair [true] []) ctrl

/-- The tensor product of the first `dim` factors: on input `wirePair ctrl dimWord` it runs
`tensorFactorStep` `dimWord.length` times and returns the accumulator, a residue word modulo the
outer modulus (`tensorFactorProgram_eq`). -/
def tensorFactorProgram (z : List Bool) : List Bool :=
  wirePairPrefix (wirePairPrefix ((tensorFactorStep^[(wirePairSuffix z).length])
    (tensorFactorInit (wirePairPrefix z))))

theorem tensorFactorIter_state (ctrl : List Bool) (n : ℕ) :
    (tensorFactorStep^[n]) (tensorFactorInit ctrl) =
      wirePair (wirePair (tensorFactorProduct ctrl n) (List.replicate n false)) ctrl := by
  induction n with
  | zero => simp [tensorFactorInit, tensorFactorProduct]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [tensorFactorStep, tensorFactorProduct, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
    rw [← List.replicate_one (a := false), List.replicate_append_replicate]

theorem tensorFactorProduct_length_le (ctrl : List Bool) (n : ℕ) :
    (tensorFactorProduct ctrl n).length ≤
      max 1 (wirePairPrefix (wirePairPrefix ctrl)).length := by
  cases n with
  | zero => simp [tensorFactorProduct]
  | succ n =>
    exact (frontierGraphModularMul_length_le _ _ _).trans (Nat.le_max_right _ _)

theorem tensorFactorProgram_eq (ctrl dim : List Bool) :
    tensorFactorProgram (wirePair ctrl dim) = tensorFactorProduct ctrl dim.length := by
  simp only [tensorFactorProgram, tensorFactorIter_state, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

theorem tensorFactorProduct_value (ctrl : List Bool) (n : ℕ) :
    AdjoinRoot.mk (modulus (wirePairPrefix (wirePairPrefix ctrl)))
      (decode (tensorFactorProduct ctrl n)) =
      ∏ i ∈ Finset.range n,
        AdjoinRoot.mk (modulus (wirePairPrefix (wirePairPrefix ctrl)))
          (decode (tensorFactorAt (wirePair ctrl (List.replicate i false)))) := by
  induction n with
  | zero => simp [tensorFactorProduct, decode, bit]
  | succ n ih =>
    rw [tensorFactorProduct, frontierGraphModularMul_reflect, ih,
      Finset.prod_range_succ]

theorem tensorFactorAt_reflect (inner outer beta innerFlat outerFlat cap : List Bool)
    (i : ℕ)
    [Fact (Irreducible (modulus inner))]
    [Fact (Irreducible (modulus outer))]
    [Fintype (AdjoinRoot (modulus inner))]
    [DecidableEq (AdjoinRoot (modulus outer))]
    [CharP (AdjoinRoot (modulus inner)) 2]
    [CharP (AdjoinRoot (modulus outer)) 2]
    (hcard : Fintype.card (AdjoinRoot (modulus inner)) = 2 ^ inner.length)
    (hroot : aeval (AdjoinRoot.mk (modulus outer) (decode beta))
      (modulus inner) = 0)
    (hcap : 2 ^ inner.length ≤ cap.length) :
    let ι := (AdjoinRoot.liftAlgHom (modulus inner)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
    let h := tapeFieldSlotProgram (wirePair (List.replicate inner.length false)
      (wirePair (List.replicate i false) innerFlat))
    let x := tapeFieldSlotProgram (wirePair (List.replicate outer.length false)
      (wirePair (List.replicate i false) outerFlat))
    AdjoinRoot.mk (modulus outer)
      (decode (tensorFactorAt
        (wirePair (wirePair (wirePair outer (wirePair inner beta))
          (wirePair (wirePair innerFlat outerFlat) cap)) (List.replicate i false)))) =
      Polynomial.eval (AdjoinRoot.mk (modulus outer) (decode x))
        (Lagrange.basis (gridOf ι) id
          (ι (AdjoinRoot.mk (modulus inner) (decode h)))) := by
  simp only [tensorFactorAt, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  exact lagrangeBasisProgram_reflect inner outer beta _ _ cap hcard hroot hcap

/-- The value of `tensorFactorProgram` on `wirePair ctrl (replicate dim false)`: in the outer field
it equals `∏_{i : Fin dim} L_{ι h_i}(x_i)`, where `h_i` and `x_i` are slot `i` of `innerFlat` and
`outerFlat`, `L` is the Lagrange basis of the embedded grid `gridOf ι`, and `ι` embeds the inner
field into the outer one by sending its root to `beta`. The arrays `innerFlat` and `outerFlat`
remain arguments; callers supply them. -/
theorem tensorFactorProgram_reflect (inner outer beta innerFlat outerFlat cap : List Bool)
    (dim : ℕ)
    [Fact (Irreducible (modulus inner))]
    [Fact (Irreducible (modulus outer))]
    [Fintype (AdjoinRoot (modulus inner))]
    [DecidableEq (AdjoinRoot (modulus outer))]
    [CharP (AdjoinRoot (modulus inner)) 2]
    [CharP (AdjoinRoot (modulus outer)) 2]
    (hcard : Fintype.card (AdjoinRoot (modulus inner)) = 2 ^ inner.length)
    (hroot : aeval (AdjoinRoot.mk (modulus outer) (decode beta))
      (modulus inner) = 0)
    (hcap : 2 ^ inner.length ≤ cap.length) :
    let ι := (AdjoinRoot.liftAlgHom (modulus inner)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
    let ctrl := wirePair (wirePair outer (wirePair inner beta))
      (wirePair (wirePair innerFlat outerFlat) cap)
    AdjoinRoot.mk (modulus outer)
      (decode (tensorFactorProgram (wirePair ctrl (List.replicate dim false)))) =
      ∏ i : Fin dim,
        Polynomial.eval
          (AdjoinRoot.mk (modulus outer)
            (decode (tapeFieldSlotProgram
              (wirePair (List.replicate outer.length false)
                (wirePair (List.replicate i.val false) outerFlat)))))
          (Lagrange.basis (gridOf ι) id
            (ι (AdjoinRoot.mk (modulus inner)
              (decode (tapeFieldSlotProgram
                (wirePair (List.replicate inner.length false)
                  (wirePair (List.replicate i.val false) innerFlat))))))) := by
  let ι := (AdjoinRoot.liftAlgHom (modulus inner)
    (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
    (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
  let ctrl := wirePair (wirePair outer (wirePair inner beta))
    (wirePair (wirePair innerFlat outerFlat) cap)
  change AdjoinRoot.mk (modulus outer)
    (decode (tensorFactorProgram (wirePair ctrl (List.replicate dim false)))) =
    ∏ i : Fin dim,
      Polynomial.eval
        (AdjoinRoot.mk (modulus outer)
          (decode (tapeFieldSlotProgram
            (wirePair (List.replicate outer.length false)
              (wirePair (List.replicate i.val false) outerFlat)))))
        (Lagrange.basis (gridOf ι) id
          (ι (AdjoinRoot.mk (modulus inner)
            (decode (tapeFieldSlotProgram
              (wirePair (List.replicate inner.length false)
                (wirePair (List.replicate i.val false) innerFlat)))))))
  rw [tensorFactorProgram_eq, List.length_replicate]
  have hv := tensorFactorProduct_value ctrl dim
  have houter : wirePairPrefix (wirePairPrefix ctrl) = outer := by
    simp only [ctrl, wirePairPrefix_wirePair]
  rw [houter] at hv
  rw [hv, Finset.prod_range]
  apply Finset.prod_congr rfl
  intro i hi
  exact tensorFactorAt_reflect inner outer beta innerFlat outerFlat cap i.val
    hcard hroot hcap

end BinaryPolynomial
end
end PCP.HarshaSudan
