import PCP.HarshaSudan.Encoded.APPrimeSource.TH
import PCP.HarshaSudan.Encoded.APPrime.FrontierWeightedScan
import PCP.HarshaSudan.Encoded.APPrime.SelectedTensor
import PCP.HarshaSudan.Encoded.APPrimeGrid.Ruler

/-!
# The tensor interpolation sum over the source-selected grid

`apPrimeWeightedScanProgram` evaluates, at an outer point given by its rank, the interpolation sum
`∑_t T(t) · ∏ᵢ L_{ι tᵢ}(xᵢ)` over all tuples `t` of the `(mm+2)`-dimensional inner grid, where `T`
is the theorem color (`sourceTHWordProgram`) and the product is the tensor Lagrange factor
(`apPrimeSelectedTensorProgram`).  It iterates `apPrimeWeightedScanStep` once per tuple rank, in
increasing rank order, for a number of steps given by `apPrimeGridRulerProgram`.  The file proves
the program is in `FP`, computes its value (`apPrimeWeightedScanProgram_value`), and shows the
number of steps is the grid size `(2^e)^(mm+2)` (`apPrimeWeightedScanProgram_source_fuel`).
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan UniqueGames.DKKMS Polynomial Cslib.AffineDisperser.Li
open scoped BigOperators

/-- One term of the interpolation sum.  On a state `wirePair input (wirePair cursor accumulator)`, it
evaluates the theorem color at the grid tuple of rank `cursor`, multiplies it by the tensor
Lagrange factor of that tuple at the point `pointRank`, adds the product to the accumulator in the
outer quotient field, and increments the unary `cursor`; `input` is kept unchanged. -/
noncomputable def apPrimeWeightedScanStep (C scale u : ℕ)
    (state : List Bool) : List Bool :=
  let input := wirePairPrefix state
  let source := wirePairPrefix input
  let pointRank := wirePairSuffix input
  let cursor := wirePairPrefix (wirePairSuffix state)
  let accumulator := wirePairSuffix (wirePairSuffix state)
  let graph := graphSourceSearchInput C scale u (wirePair source [])
  let geometry := wirePairPrefix (wirePairPrefix graph)
  let outer := wirePairPrefix geometry
  let rest := wirePairSuffix geometry
  let beta := wirePairPrefix rest
  let inner := wirePairPrefix (wirePairSuffix rest)
  let tuple := apPrimeEmbeddedTupleProgram C scale u (wirePair source cursor)
  let color := sourceTHWordProgram C scale u (wirePair source tuple)
  let factor := apPrimeSelectedTensorProgram C scale u
    (UniqueGames.DKKMS.wirePair source (UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.wirePair inner outer) (UniqueGames.DKKMS.wirePair beta (UniqueGames.DKKMS.wirePair cursor pointRank))))
  let product := frontierGraphModularMul outer color factor
  let next := polyAdd accumulator product
  wirePair input (wirePair (cursor ++ [true]) next)

/-- The interpolation sum `∑_t T(t) · ∏ᵢ L_{ι tᵢ}(xᵢ)` at the outer point of rank `pointRank`,
on input `wirePair source pointRank` (rank in unary).  It runs `apPrimeWeightedScanStep` from an empty
cursor and accumulator, for as many steps as the length of `apPrimeGridRulerProgram`, which under
the source's schedule is the number of grid tuples. -/
noncomputable def apPrimeWeightedScanProgram (C scale u : ℕ)
    (z : List Bool) : List Bool :=
  let source := wirePairPrefix z
  let graph := graphSourceSearchInput C scale u (wirePair source [])
  let geometry := wirePairPrefix (wirePairPrefix graph)
  let inner := wirePairPrefix (wirePairSuffix (wirePairSuffix geometry))
  let mm := wirePairSuffix (wirePairSuffix (wirePairSuffix geometry))
  let dimension := mm ++ [false, false]
  let ruler := apPrimeGridRulerProgram C (wirePair source (wirePair inner dimension))
  let final := (apPrimeWeightedScanStep C scale u)^[ruler.length]
    (wirePair z (wirePair [] []))
  wirePairSuffix (wirePairSuffix final)

attribute [local irreducible] graphSourceSearchInput
  apPrimeEmbeddedTupleProgram sourceTHWordProgram
  apPrimeSelectedTensorProgram frontierGraphModularMul

/-- One step adds the theorem color at the current tuple times its tensor factor to the
accumulator, in the outer quotient field. -/
theorem apPrimeWeightedScanStep_value (C scale u : ℕ)
    (input cursor accumulator : List Bool) :
    let source := wirePairPrefix input
    let pointRank := wirePairSuffix input
    let graph := graphSourceSearchInput C scale u (wirePair source [])
    let geometry := wirePairPrefix (wirePairPrefix graph)
    let outer := wirePairPrefix geometry
    let rest := wirePairSuffix geometry
    let beta := wirePairPrefix rest
    let inner := wirePairPrefix (wirePairSuffix rest)
    let tuple := apPrimeEmbeddedTupleProgram C scale u (wirePair source cursor)
    let color := sourceTHWordProgram C scale u (wirePair source tuple)
    let factor := apPrimeSelectedTensorProgram C scale u
      (UniqueGames.DKKMS.wirePair source (UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.wirePair inner outer) (UniqueGames.DKKMS.wirePair beta (UniqueGames.DKKMS.wirePair cursor pointRank))))
    AdjoinRoot.mk (modulus outer)
        (decode (wirePairSuffix (wirePairSuffix
          (apPrimeWeightedScanStep C scale u
            (wirePair input (wirePair cursor accumulator)))))) =
      AdjoinRoot.mk (modulus outer) (decode accumulator) +
        AdjoinRoot.mk (modulus outer) (decode color) *
          AdjoinRoot.mk (modulus outer) (decode factor) := by
  dsimp only
  simp only [apPrimeWeightedScanStep, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  rw [← frontierPolyOfBits_eq_decode, polyOfBits_polyAdd,
    frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode, map_add,
    frontierGraphModularMul_reflect]

/-- If the accumulator fits in one outer coefficient word, it still does after one step. -/
theorem apPrimeWeightedScanStep_length (C scale u : ℕ)
    (input cursor accumulator : List Bool)
    (hacc : accumulator.length ≤
      (wirePairPrefix (wirePairPrefix (wirePairPrefix
        (graphSourceSearchInput C scale u (wirePair (wirePairPrefix input) []))))).length) :
    (wirePairSuffix (wirePairSuffix
      (apPrimeWeightedScanStep C scale u
        (wirePair input (wirePair cursor accumulator))))).length ≤
      (wirePairPrefix (wirePairPrefix (wirePairPrefix
        (graphSourceSearchInput C scale u (wirePair (wirePairPrefix input) []))))).length := by
  simp only [apPrimeWeightedScanStep, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  exact (length_polyAdd_le _ _).trans (max_le hacc (frontierGraphModularMul_length_le _ _ _))

/-- After `n` steps the cursor is the unary rank `n`, and the input is unchanged. -/
theorem apPrimeWeightedScanIter_state (C scale u : ℕ)
    (input : List Bool) (n : ℕ) :
    let state := (apPrimeWeightedScanStep C scale u)^[n]
      (wirePair input (wirePair [] []))
    state = wirePair input
      (wirePair (List.replicate n true) (wirePairSuffix (wirePairSuffix state))) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [apPrimeWeightedScanStep, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
      rw [← List.replicate_one (a := true),
        List.replicate_append_replicate]

/-- Starting from an empty accumulator, after any number `n` of steps the accumulator still fits
in one outer coefficient word. -/
theorem apPrimeWeightedScanIter_length (C scale u : ℕ)
    (input : List Bool) (n : ℕ) :
    (wirePairSuffix (wirePairSuffix ((apPrimeWeightedScanStep C scale u)^[n]
      (wirePair input (wirePair [] []))))).length ≤
      (wirePairPrefix (wirePairPrefix (wirePairPrefix
        (graphSourceSearchInput C scale u
          (wirePair (wirePairPrefix input) []))))).length := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      rw [apPrimeWeightedScanIter_state C scale u input n]
      exact apPrimeWeightedScanStep_length C scale u input
        (List.replicate n true)
        (wirePairSuffix (wirePairSuffix ((apPrimeWeightedScanStep C scale u)^[n]
          (wirePair input (wirePair [] []))))) ih

attribute [local irreducible] apPrimeWeightedScanStep apPrimeGridRulerProgram

set_option maxHeartbeats 800000 in
/-- After `n` steps the accumulator is the prefix sum over tuple ranks `j < n` of the theorem
color at tuple `j` times its tensor factor. -/
theorem apPrimeWeightedScanIter_value (C scale u : ℕ)
    (input : List Bool) (n : ℕ) :
    let source := wirePairPrefix input
    let pointRank := wirePairSuffix input
    let graph := graphSourceSearchInput C scale u (wirePair source [])
    let geometry := wirePairPrefix (wirePairPrefix graph)
    let outer := wirePairPrefix geometry
    let rest := wirePairSuffix geometry
    let beta := wirePairPrefix rest
    let inner := wirePairPrefix (wirePairSuffix rest)
    AdjoinRoot.mk (modulus outer)
        (decode (wirePairSuffix (wirePairSuffix
          ((apPrimeWeightedScanStep C scale u)^[n]
            (wirePair input (wirePair [] [])))))) =
      ∑ j : Fin n,
        AdjoinRoot.mk (modulus outer)
          (decode (sourceTHWordProgram C scale u
            (wirePair source (apPrimeEmbeddedTupleProgram C scale u
              (wirePair source (List.replicate j.val true)))))) *
        AdjoinRoot.mk (modulus outer)
          (decode (apPrimeSelectedTensorProgram C scale u
            (UniqueGames.DKKMS.wirePair source (UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.wirePair inner outer)
              (UniqueGames.DKKMS.wirePair beta (UniqueGames.DKKMS.wirePair (List.replicate j.val true) pointRank)))))) := by
  induction n with
  | zero =>
      dsimp only
      simp only [Function.iterate_zero, id_eq, wirePairSuffix_wirePair]
      change AdjoinRoot.mk _ (0 : Polynomial (ZMod 2)) = 0
      exact map_zero _
  | succ n ih =>
      dsimp only at ih ⊢
      rw [Function.iterate_succ_apply',
        apPrimeWeightedScanIter_state C scale u input n]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hstep := apPrimeWeightedScanStep_value C scale u input
        (List.replicate n true)
        (wirePairSuffix (wirePairSuffix ((apPrimeWeightedScanStep C scale u)^[n]
          (wirePair input (wirePair [] [])))))
      dsimp only at hstep
      rw [hstep, ih]

/-- The output of `apPrimeWeightedScanProgram` is the sum, over all tuple ranks below the length of
`apPrimeGridRulerProgram`, of the theorem color times the tensor factor. -/
theorem apPrimeWeightedScanProgram_value (C scale u : ℕ)
    (input : List Bool) :
    let source := wirePairPrefix input
    let pointRank := wirePairSuffix input
    let graph := graphSourceSearchInput C scale u (wirePair source [])
    let geometry := wirePairPrefix (wirePairPrefix graph)
    let outer := wirePairPrefix geometry
    let rest := wirePairSuffix geometry
    let beta := wirePairPrefix rest
    let inner := wirePairPrefix (wirePairSuffix rest)
    let mm := wirePairSuffix (wirePairSuffix rest)
    let fuel := apPrimeGridRulerProgram C
      (wirePair source (wirePair inner (mm ++ [false, false])))
    AdjoinRoot.mk (modulus outer)
      (decode (apPrimeWeightedScanProgram C scale u input)) =
      ∑ j : Fin fuel.length,
        AdjoinRoot.mk (modulus outer)
          (decode (sourceTHWordProgram C scale u
            (wirePair source (apPrimeEmbeddedTupleProgram C scale u
              (wirePair source (List.replicate j.val true)))))) *
        AdjoinRoot.mk (modulus outer)
          (decode (apPrimeSelectedTensorProgram C scale u
            (UniqueGames.DKKMS.wirePair source (UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.wirePair inner outer)
              (UniqueGames.DKKMS.wirePair beta (UniqueGames.DKKMS.wirePair (List.replicate j.val true) pointRank)))))) := by
  dsimp only
  simp only [apPrimeWeightedScanProgram]
  exact apPrimeWeightedScanIter_value C scale u input _

/-- Under the source's block schedule, the number of steps `apPrimeGridRulerProgram` gives is
`(2^e)^(mm+2)`, one per point of the `(mm+2)`-dimensional inner grid. -/
theorem apPrimeWeightedScanProgram_source_fuel (C scale u : ℕ)
    (source : List Bool) (mm e : ℕ)
    (hmm : mm = Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) /
        (scale * Nat.clog 2 (Nat.clog 2
          (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))))
    (he : e = (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + (mm - 1)) / mm)
    (hepos : 0 < e) (hupos : 0 < u)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale)
    (hQ : 1 < C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))
    (hpad : mm * e < Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm)
    (hmmpos : 0 < mm) :
    let graph := graphSourceSearchInput C scale u (wirePair source [])
    let geometry := wirePairPrefix (wirePairPrefix graph)
    let rest := wirePairSuffix geometry
    let inner := wirePairPrefix (wirePairSuffix rest)
    let mmWord := wirePairSuffix (wirePairSuffix rest)
    (apPrimeGridRulerProgram C
      (wirePair source (wirePair inner (mmWord ++ [false, false])))).length =
      (2 ^ e) ^ (mm + 2) := by
  obtain ⟨inner, outer, _, _, _, _, hgraph⟩ :=
    graphSourceSearchInput_reflect C scale u source [] mm e
      hmm he hepos hupos hroute hQ hpad
  have hmmBound : mm ≤ Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) := by
    rw [hmm]
    exact Nat.div_le_self _ _
  dsimp only
  rw [hgraph]
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  exact apPrimeGridRulerProgram_length C mm e source (List.ofFn inner)
    (List.replicate mm false ++ [false, false])
    (by simp) (by simp) hQ hmmpos hmmBound hpad

end BinaryPolynomial
end
end PCP.HarshaSudan
