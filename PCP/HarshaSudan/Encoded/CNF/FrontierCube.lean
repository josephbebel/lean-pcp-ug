import PCP.HarshaSudan.Encoded.FrontierSourceParameters

/-! Routing dimensions for Frontier source formulas. -/

namespace PCP.HarshaSudan

/-- Compute the dimension from the decoded formula size using the original integer rounding. -/
def frontierCubeDimension (C scale size : ℕ) : ℕ :=
  frontierSourceMM C scale size * frontierSourceE C scale size

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierCubeDimension_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (frontierCubeDimension C scale) encUnary encUnary := by
  exact unary_mul' (frontierSourceMM_computableInPolyTime C scale)
    (frontierSourceE_computableInPolyTime C scale)

/-- Compute the routing dimension of a serialized exact-three CNF. -/
def frontierCNFCubeDimension (C scale : ℕ) (w : List Bool) : Option ℕ :=
  (frontierCNFSourceSize w).map (frontierCubeDimension C scale)

/-- Computing the routing dimension from serialized clauses agrees with computing it from
their source size. -/
theorem frontierCNFCubeDimension_clauseListTokens (C scale : ℕ)
    (clauses : List FrontierCNFClause) (h3 : ∀ c ∈ clauses, c.length = 3) :
    frontierCNFCubeDimension C scale
        ((frontierClauseListTokens clauses).flatMap fun t => [t.1, t.2]) =
      some (frontierCubeDimension C scale (frontierSourceSize (clauses.map (List.map Prod.snd)))) := by
  simp only [frontierCNFCubeDimension, frontierCNFSourceSize, frontierCNFParse_clauseListTokens,
    if_pos h3, Option.map_some]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierCNFCubeDimension_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (frontierCNFCubeDimension C scale) encBits (encOption encUnary) :=
  optionMapWithInput (f := fun _ => frontierCubeDimension C scale)
    frontierCNFSourceSize_computableInPolyTime
    ((frontierCubeDimension_computableInPolyTime C scale).comp (snd encBits encUnary))

/-- Compute the dimension of a source word, including the parser's fallback case. -/
def frontierSourceCubeDimension (C scale : ℕ) (source : List Bool) : ℕ :=
  frontierCubeDimension C scale (frontierTotalSourceSize source)

open Turing.MultiTapeTM in
theorem frontierSourceCubeDimension_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (frontierSourceCubeDimension C scale) encBits encUnary :=
  (frontierCubeDimension_computableInPolyTime C scale).comp frontierTotalSourceSize_computableInPolyTime

/-- With `L = ⌈log₂ Q⌉`, `m = L / (scale · ⌈log₂ L⌉)` and `e = ⌈L / m⌉`, the cube of dimension
`m · e` has at most `4 Q² + 1` points. -/
theorem routeCube_of_parameters (Q scale : ℕ) :
    let L := Nat.clog 2 Q
    let mm := L / (scale * Nat.clog 2 L)
    let e := (L + (mm - 1)) / mm
    2 ^ (mm * e) ≤ 4 * Q ^ 2 + 1 := by
  dsimp only
  let L := Nat.clog 2 Q
  let mm := L / (scale * Nat.clog 2 L)
  change 2 ^ (mm * ((L + (mm - 1)) / mm)) ≤ _
  have hmm : mm ≤ L := Nat.div_le_self _ _
  have hk : mm * ((L + (mm - 1)) / mm) ≤ 2 * L := by
    by_cases hm : mm = 0
    · simp [hm]
    · have h := Nat.div_mul_le_self (L + (mm - 1)) mm
      rw [Nat.mul_comm] at h
      omega
  by_cases hQ : 1 < Q
  · have hL : 0 < L := Nat.clog_pos (by norm_num) hQ
    have hp : 2 ^ (L - 1) < Q := Nat.pow_pred_clog_lt_self 2 (by omega)
    have hpow : 2 ^ L ≤ 2 * Q := by
      have he : L = (L - 1) + 1 := by omega
      rw [he, pow_succ]
      omega
    have h := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) hk
    rw [Nat.mul_comm 2 L, pow_mul 2 L 2] at h
    have hs := Nat.pow_le_pow_left hpow 2
    nlinarith
  · have hsmall : Q ≤ 1 := by omega
    have hL : L = 0 := by
      dsimp only [L]
      interval_cases Q <;> norm_num
    have hmzero : mm = 0 := Nat.eq_zero_of_le_zero (hmm.trans_eq hL)
    simp [hmzero]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceCubeCount_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (fun z => 2 ^ frontierSourceCubeDimension C scale z) encBits encUnary := by
  have hq := unary_mul' (const C) frontierTotalSourceSize_computableInPolyTime
  have hb := unary_add' (unary_mul' (const 4) ((unary_pow 2).comp hq)) (const 1)
  exact binary_to_unary_bounded
    (binary_pow' (const 2) (frontierSourceCubeDimension_computableInPolyTime C scale)) hb
    (fun z => routeCube_of_parameters (C * frontierTotalSourceSize z) scale)

end PCP.HarshaSudan
