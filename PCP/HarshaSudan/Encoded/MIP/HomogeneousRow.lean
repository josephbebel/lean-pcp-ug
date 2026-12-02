import PCP.HarshaSudan.Encoded.MIP.HomogeneousLast
import PCP.HarshaSudan.Encoded.Graph.HomogeneousVector

/-!
# One row of the homogeneous successor

`homogeneousRowWordProgram b` computes one entry of the homogeneous block successor
`homogeneousBlockSucc α x b` of the Galois graph, padded by a zero entry to `m + 2` rows, from the
`m + 1` coefficient words of `x` stored consecutively in a flat word. Its output is
at most `|lower|` bits long, and `homogeneousRowWordProgram_reflect` identifies the entry in
`GF(2)[X]/(lower)`.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open Polynomial UniqueGames.DKKMS

/-- Row `i` of the padded homogeneous successor, on input
`wirePair lower (wirePair alpha (wirePair (unary m) (wirePair (unary i) xbits)))`, where `xbits` holds the
coordinates `x₀, …, x_m` as consecutive words of width `|lower|`: `α x_{i+1}` for `i + 1 < m`, the
exceptional entry `α² x₀ + b · α x_m` for `i + 1 = m`, `α x_m` for `i = m`, and the empty word
(zero) for `i = m + 1`. -/
def homogeneousRowWordProgram (b : Bool) (z : List Bool) : List Bool :=
  let lower := wirePairPrefix z
  let alpha := wirePairPrefix (wirePairSuffix z)
  let m := wirePairPrefix (wirePairSuffix (wirePairSuffix z))
  let index := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix z)))
  let flat := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix z)))
  let slot (j : List Bool) := frontierFieldSlot lower.length flat j.length
  let x0 := slot []
  let xlast := slot m
  let xnext := slot (false :: index)
  let ordinary := frontierGraphModularMul lower alpha xnext
  let exceptional := homogeneousLastWordProgram b
    (wirePair lower
      (wirePair alpha (wirePair x0 xlast)))
  let last := frontierGraphModularMul lower alpha xlast
  if index = false :: m then []
  else if index = m then last
  else if false :: index = m then exceptional
  else ordinary

theorem homogeneousRowWordProgram_length_le (b : Bool)
    (lower alpha m index flat : List Bool) :
    (homogeneousRowWordProgram b
      (wirePair lower (wirePair alpha (wirePair m (wirePair index flat))))).length ≤ lower.length := by
  simp only [homogeneousRowWordProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  split
  · simp
  · split
    · exact frontierGraphModularMul_length_le _ _ _
    · split
      · exact homogeneousLastWordProgram_length_le _ _ _ _ _
      · exact frontierGraphModularMul_length_le _ _ _

/-- In `GF(2)[X]/(lower)`, row `i` is entry `i` of `homogeneousBlockSucc α x b` followed by a zero
entry, where `x` is read from the flat word. -/
theorem homogeneousRowWordProgram_reflect (b : Bool) (lower alpha flat : List Bool)
    (m : ℕ) [NeZero m] (i : Fin (m + 2)) :
    let x : Fin (m + 1) → AdjoinRoot (modulus lower) := fun j =>
      AdjoinRoot.mk (modulus lower) (decode (frontierFieldSlot lower.length flat j.val))
    AdjoinRoot.mk (modulus lower) (decode (homogeneousRowWordProgram b
      (wirePair lower (wirePair alpha
        (wirePair (List.replicate m false) (wirePair (List.replicate i.val false) flat)))))) =
      Fin.snoc (n := m + 1) (α := fun _ => AdjoinRoot (modulus lower)) (homogeneousBlockSucc
        (AdjoinRoot.mk (modulus lower) (decode alpha)) x b) 0 i := by
  let x : Fin (m + 1) → AdjoinRoot (modulus lower) := fun j =>
    AdjoinRoot.mk (modulus lower) (decode (frontierFieldSlot lower.length flat j.val))
  change _ = Fin.snoc (n := m + 1) (α := fun _ => AdjoinRoot (modulus lower)) (homogeneousBlockSucc
    (AdjoinRoot.mk (modulus lower) (decode alpha)) x b) 0 i
  induction i using Fin.lastCases with
  | last =>
    simp [homogeneousRowWordProgram, ← List.replicate_succ, decode]
  | cast i =>
    induction i using Fin.lastCases with
    | last =>
      simp [homogeneousRowWordProgram, ← List.replicate_succ, x,
        homogeneousBlockSucc, frontierGraphModularMul_reflect]
    | cast j =>
      by_cases hj : j.val + 1 = m
      · have hjm : j.val ≠ m := by omega
        have hjpad : j.val ≠ m + 1 := by omega
        simp [homogeneousRowWordProgram, ← List.replicate_succ, hjm, hjpad, x,
          homogeneousBlockSucc, hj, homogeneousLastWordProgram_reflect]
      · have hjm : j.val ≠ m := by omega
        have hjpad : j.val ≠ m + 1 := by omega
        simp [homogeneousRowWordProgram, ← List.replicate_succ, hjm, hjpad, x,
          homogeneousBlockSucc, hj, frontierGraphModularMul_reflect]
        have hlt : j.val + 1 < m := by
          have := j.isLt
          omega
        have hone : ((1 : Fin m) : ℕ) = 1 := by
          rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        have hnext : ((j + 1 : Fin m) : ℕ) = j.val + 1 := by
          rw [Fin.val_add, hone, Nat.mod_eq_of_lt hlt]
        simp [hnext, List.replicate_succ]

end BinaryPolynomial
end
end PCP.HarshaSudan
