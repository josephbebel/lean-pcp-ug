import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Order
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic
import Slice.BKM.Gap.Basic

/-!
# The normalized two-coordinate contraction near the uniform population

Real-valued (normalized) versions of the population weights on ordered colour pairs from Section 5
of the notes *The BKM Balanced Multislice: Exact Extremizers, a Constant Spectral Gap, and Robust
Stability*: the joint weight of two draws without replacement, its two marginals, and the
two-coordinate contraction of a function `G : Fin 3 × Fin 3 → ℝ`.  Degenerate functions `G` are
parameterized by `v : Fin 4 → ℝ` (`realParameterizedG`), and `realContractionDiff p s β v` is the
gap between `β²` times the `Y`-weighted norm of `G` and the `X`-weighted norm of its contraction.

At the uniform off-diagonal population `1/6`, with `β = 2/5`, this gap is at least `11/2700` on
the unit sphere for `0 ≤ s ≤ 1/12` (`realContractionDiff_uniform_margin`).  Continuity on a
compact parameter set then gives a neighbourhood of the uniform population on which it stays
positive on the sphere (`exists_real_neighborhood_positive`) and, by homogeneity, nonnegative for
every `v` (`exists_real_neighborhood_nonneg`).
-/

noncomputable section

namespace Slice.BKM.Gap

open scoped BigOperators
/-- A normalized population on ordered colour pairs: `p a b` is the fraction of coordinates that
move from colour `a` to colour `b`. -/
def RealPop : Type := Fin 3 → Fin 3 → ℝ

/-- The uniform off-diagonal population: weight `1/6` on each pair `a ≠ b`, zero on the
diagonal. -/
noncomputable def realUniformPop : RealPop := fun a b => if a = b then 0 else 1 / 6

/-- The row mass `∑_{b ≠ a} p a b`: the fraction of coordinates leaving colour `a`. -/
def realRowMass (p : RealPop) (a : Fin 3) : ℝ :=
  ∑ b : Fin 3, if a = b then 0 else p a b

/-- The column mass `∑_{a ≠ b} p a b`: the fraction of coordinates arriving at colour `b`. -/
def realColumnMass (p : RealPop) (b : Fin 3) : ℝ :=
  ∑ a : Fin 3, if a = b then 0 else p a b

/-- The normalized joint weight of two distinct coordinates moving `a1 → b1` and `a2 → b2`.  It
vanishes unless both moves change colour; for two draws from the same class `(a, b)` it is
`p a b * (p a b - s)` (drawing without replacement, with `s` the normalized size of one draw), and
otherwise `p a1 b1 * p a2 b2`. -/
noncomputable def realJointWeight (p : RealPop) (s : ℝ)
    (a1 a2 b1 b2 : Fin 3) : ℝ :=
  if a1 ≠ b1 ∧ a2 ≠ b2 then
    if a1 = a2 ∧ b1 = b2 then p a1 b1 * (p a1 b1 - s)
    else p a1 b1 * p a2 b2
  else 0

/-- The `X`-marginal of `realJointWeight`: the weight of the source colour pair `(a1, a2)`. -/
noncomputable def realPairWeightX (p : RealPop) (s : ℝ) (a1 a2 : Fin 3) : ℝ :=
  ∑ b1 : Fin 3, ∑ b2 : Fin 3, realJointWeight p s a1 a2 b1 b2

/-- The `Y`-marginal of `realJointWeight`: the weight of the target colour pair `(b1, b2)`. -/
noncomputable def realPairWeightY (p : RealPop) (s : ℝ) (b1 b2 : Fin 3) : ℝ :=
  ∑ a1 : Fin 3, ∑ a2 : Fin 3, realJointWeight p s a1 a2 b1 b2

/-- The two-coordinate contraction of `G`: at a source pair `x`, the `realJointWeight`-average of
`G` over target pairs, normalized by the `X`-marginal `realPairWeightX`. -/
noncomputable def realTwoCoordContraction (p : RealPop) (s : ℝ)
    (G : Fin 3 × Fin 3 → ℝ) (x : Fin 3 × Fin 3) : ℝ :=
  (∑ b1 : Fin 3, ∑ b2 : Fin 3,
      realJointWeight p s x.1 x.2 b1 b2 * G (b1, b2)) /
    realPairWeightX p s x.1 x.2

/-- The weighted squared norm `∑_{a1, a2} w a1 a2 * F (a1, a2) ^ 2`. -/
def realWeightedNormSq (w : Fin 3 → Fin 3 → ℝ)
    (F : Fin 3 × Fin 3 → ℝ) : ℝ :=
  ∑ a1 : Fin 3, ∑ a2 : Fin 3, w a1 a2 * F (a1, a2) ^ 2

/-- `G` is degenerate for the `Y`-weights: every row sum and every column sum of
`realPairWeightY p s b1 b2 * G (b1, b2)` vanishes, i.e. `G` is orthogonal to functions of one
coordinate. -/
def realDegenerateY (p : RealPop) (s : ℝ) (G : Fin 3 × Fin 3 → ℝ) : Prop :=
  (∀ b1 : Fin 3,
    ∑ b2 : Fin 3, realPairWeightY p s b1 b2 * G (b1, b2) = 0) ∧
  (∀ b2 : Fin 3,
    ∑ b1 : Fin 3, realPairWeightY p s b1 b2 * G (b1, b2) = 0)

/-- A four-parameter family of functions `G`, degenerate whenever the denominators below are
nonzero.  The values at `(0,1)`, `(0,2)`, `(1,0)`,
`(1,2)` are `v 0, …, v 3`; the other five entries are solved from the row and column conditions
of `realDegenerateY`, using that the `Y`-weights are `c b1 * c b2` off the diagonal and
`c b * (c b - s)` on it, where `c = realColumnMass p`. -/
noncomputable def realParameterizedG (p : RealPop) (s : ℝ) (v : Fin 4 → ℝ)
    (x : Fin 3 × Fin 3) : ℝ :=
  if x = (0, 1) then v 0
  else if x = (0, 2) then v 1
  else if x = (1, 0) then v 2
  else if x = (1, 2) then v 3
  else if x = (2, 0) then
    v 1 + realColumnMass p 1 / realColumnMass p 2 * (v 0 - v 2)
  else if x = (2, 1) then
    v 3 + realColumnMass p 0 / realColumnMass p 2 * (v 2 - v 0)
  else if x = (0, 0) then
    -(realColumnMass p 1 * v 0 + realColumnMass p 2 * v 1) /
      (realColumnMass p 0 - s)
  else if x = (1, 1) then
    -(realColumnMass p 0 * v 2 + realColumnMass p 2 * v 3) /
      (realColumnMass p 1 - s)
  else
    -(realColumnMass p 0 *
          (v 1 + realColumnMass p 1 / realColumnMass p 2 * (v 0 - v 2)) +
        realColumnMass p 1 *
          (v 3 + realColumnMass p 0 / realColumnMass p 2 * (v 2 - v 0))) /
      (realColumnMass p 2 - s)

/-- The contraction gap `β² ‖G‖²_Y - ‖K G‖²_X` for the degenerate function
`G = realParameterizedG p s v` and its two-coordinate contraction `K G`. -/
noncomputable def realContractionDiff (p : RealPop) (s β : ℝ) (v : Fin 4 → ℝ) : ℝ :=
  β ^ 2 * realWeightedNormSq (realPairWeightY p s)
      (realParameterizedG p s v) -
    realWeightedNormSq (realPairWeightX p s)
      (realTwoCoordContraction p s (realParameterizedG p s v))

example (a : Fin 3) : realColumnMass realUniformPop a = 1 / 3 := by
  fin_cases a <;> simp [realColumnMass, realUniformPop, Fin.sum_univ_three] <;> norm_num

example (a : Fin 3) : realRowMass realUniformPop a = 1 / 3 := by
  fin_cases a <;> simp [realRowMass, realUniformPop, Fin.sum_univ_three] <;> norm_num

example (s : ℝ) (a1 a2 : Fin 3) :
    realPairWeightX realUniformPop s a1 a2 =
      if a1 = a2 then 1 / 9 - s / 3 else 1 / 9 := by
  fin_cases a1 <;> fin_cases a2 <;>
    simp [realPairWeightX, realJointWeight, realUniformPop, Fin.sum_univ_three] <;>
    ring

/-- An explicit quadratic form in `v = (a, b, c, d)` whose coefficients are polynomials in `t`.
At the uniform population it is the main term of `realContractionDiff`, with
`t = 1 / (1 - 3 s)` (`realContractionDiff_uniform_identity`); it is nonnegative for
`1 ≤ t ≤ 4/3` (`realBalancedQ_nonneg`). -/
noncomputable def realBalancedQ (t : ℝ) (v : Fin 4 → ℝ) : ℝ :=
  let a := v 0
  let b := v 1
  let c := v 2
  let d := v 3
  let A : ℝ := 7 / 48 * t + 7 / 144 * t ^ 2 + 1 / 8 * t ^ 3 - 1 / 8 * t ^ 4
  let B : ℝ := -11 / 144 * t - 1 / 72 * t ^ 2 + 3 / 8 * t ^ 3 - 3 / 16 * t ^ 4
  let C : ℝ := -2 / 9 * t - 1 / 16 * t ^ 2 + 1 / 4 * t ^ 3 - 1 / 16 * t ^ 4
  let D : ℝ := -43 / 144 * t - 1 / 8 * t ^ 2 + 1 / 2 * t ^ 3 - 1 / 8 * t ^ 4
  let E : ℝ := -11 / 72 * t - 1 / 36 * t ^ 2 + 3 / 4 * t ^ 3 - 3 / 8 * t ^ 4
  let F : ℝ := -3 / 8 * t - 5 / 36 * t ^ 2 + 7 / 8 * t ^ 3 - 5 / 16 * t ^ 4
  A * (a ^ 2 + c ^ 2) + E * (b ^ 2 + d ^ 2) +
    2 * B * (a * b + c * d) + 2 * C * a * c +
    2 * D * (a * d + b * c) + 2 * F * b * d

set_option maxHeartbeats 1000000 in
lemma realBalancedQ_nonneg (t : ℝ) (ht1 : 1 ≤ t) (ht4 : 3 * t ≤ 4)
    (v : Fin 4 → ℝ) : 0 ≤ realBalancedQ t v := by
  let a : ℝ := v 0
  let b : ℝ := v 1
  let c : ℝ := v 2
  let d : ℝ := v 3
  let A : ℝ := 7 / 48 * t + 7 / 144 * t ^ 2 + 1 / 8 * t ^ 3 - 1 / 8 * t ^ 4
  let B : ℝ := -11 / 144 * t - 1 / 72 * t ^ 2 + 3 / 8 * t ^ 3 - 3 / 16 * t ^ 4
  let C : ℝ := -2 / 9 * t - 1 / 16 * t ^ 2 + 1 / 4 * t ^ 3 - 1 / 16 * t ^ 4
  let D : ℝ := -43 / 144 * t - 1 / 8 * t ^ 2 + 1 / 2 * t ^ 3 - 1 / 8 * t ^ 4
  let E : ℝ := -11 / 72 * t - 1 / 36 * t ^ 2 + 3 / 4 * t ^ 3 - 3 / 8 * t ^ 4
  let F : ℝ := -3 / 8 * t - 5 / 36 * t ^ 2 + 7 / 8 * t ^ 3 - 5 / 16 * t ^ 4
  let hodd : ℝ := 2 / 9 * t + 1 / 9 * t ^ 2 - 1 / 8 * t ^ 3 - 1 / 16 * t ^ 4
  let Q : ℝ := realBalancedQ t v
  have htpos : 0 < t := by linarith
  have hu0 : 0 ≤ t - 1 := by linarith
  have hu13 : t - 1 ≤ 1 / 3 := by linarith
  have hu_sq : (t - 1) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
    have hprod : 0 ≤ (1 / 3 - (t - 1)) * (1 / 3 + (t - 1)) := by
      positivity
    nlinarith
  have hu_cube : (t - 1) ^ 3 ≤ (1 / 3 : ℝ) ^ 3 := by
    have hprod : 0 ≤ (1 / 3 - (t - 1)) *
        (1 / 9 + (t - 1) / 3 + (t - 1) ^ 2) := by
      positivity
    nlinarith
  have hAC_t : A + C =
      -11 / 144 * t - 1 / 72 * t ^ 2 + 3 / 8 * t ^ 3 - 3 / 16 * t ^ 4 := by
    dsimp [A, C]
    ring
  have hAC_shift :
      -11 / 144 * t - 1 / 72 * t ^ 2 + 3 / 8 * t ^ 3 - 3 / 16 * t ^ 4 =
        t / 144 * (14 + 25 * (t - 1) - 27 * (t - 1) ^ 2 -
          27 * (t - 1) ^ 3) := by
    ring
  have hACpos : 0 < A + C := by
    rw [hAC_t, hAC_shift]
    have hpoly : 0 < 14 + 25 * (t - 1) - 27 * (t - 1) ^ 2 -
        27 * (t - 1) ^ 3 := by
      nlinarith
    positivity
  let H : ℝ :=
    -65 / 648 * t ^ 2 - 109 / 1296 * t ^ 3 + 3289 / 10368 * t ^ 4 +
      173 / 2304 * t ^ 5 - 233 / 1152 * t ^ 6 - 1 / 64 * t ^ 7 +
      1 / 32 * t ^ 8
  have hdet_t :
      (A + C) * (E + F) - (B + D) ^ 2 = H := by
    dsimp [A, B, C, D, E, F, H]
    ring
  have hdet : 0 ≤ (A + C) * (E + F) - (B + D) ^ 2 := by
    by_cases ht_eq : t = 1
    · subst t
      rw [hdet_t]
      norm_num [H]
    · have htminus : 0 < t - 1 := by
        rcases eq_or_lt_of_le hu0 with h | h
        · exact False.elim (ht_eq (by linarith))
        · exact h
      let r : ℝ := (4 - 3 * t) / (2 * (t - 1))
      let P : ℝ :=
        550 * r + 38455 / 18 * r ^ 2 + 188147 / 54 * r ^ 3 +
          2003479 / 648 * r ^ 4 + 1043179 / 648 * r ^ 5 +
          158885 / 324 * r ^ 6 + 161 / 2 * r ^ 7 + 49 / 9 * r ^ 8
      have hr : 0 ≤ r := by
        dsimp [r]
        positivity
      have hidentity : H = (t - 1) ^ 8 * P := by
        dsimp [H, P, r]
        field_simp [ht_eq]
        ring
      rw [hdet_t, hidentity]
      have hP : 0 ≤ P := by
        dsimp [P]
        positivity
      positivity
  have hodd_factor : hodd = t * (4 - 3 * t) *
      (3 * t ^ 2 + 10 * t + 8) / 144 := by
    dsimp [hodd]
    ring
  have hodd_nonneg : 0 ≤ hodd := by
    rw [hodd_factor]
    have hfour : 0 ≤ 4 - 3 * t := by linarith
    have hquad : 0 ≤ 3 * t ^ 2 + 10 * t + 8 := by positivity
    positivity
  have hdecomp :
      Q = (A + C) / 2 * (a + c) ^ 2 + (B + D) * (a + c) * (b + d) +
          (E + F) / 2 * (b + d) ^ 2 +
        hodd / 2 * (a - c + (b - d)) ^ 2 +
      7 / 96 * t * (a - c) ^ 2 := by
    dsimp [Q, realBalancedQ, A, B, C, D, E, F, hodd, a, b, c, d]
    ring
  have heven_id :
      2 * (A + C) *
          ((A + C) / 2 * (a + c) ^ 2 + (B + D) * (a + c) * (b + d) +
            (E + F) / 2 * (b + d) ^ 2) =
        ((A + C) * (a + c) + (B + D) * (b + d)) ^ 2 +
          ((A + C) * (E + F) - (B + D) ^ 2) * (b + d) ^ 2 := by
    ring
  have heven_nonneg :
      0 ≤ (A + C) / 2 * (a + c) ^ 2 + (B + D) * (a + c) * (b + d) +
        (E + F) / 2 * (b + d) ^ 2 := by
    have hmul : 0 ≤ 2 * (A + C) *
          ((A + C) / 2 * (a + c) ^ 2 + (B + D) * (a + c) * (b + d) +
          (E + F) / 2 * (b + d) ^ 2) := by
      rw [heven_id]
      positivity
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp hmul
  change 0 ≤ Q
  rw [hdecomp]
  positivity

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- At the uniform population with `β = 2/5`, the contraction gap equals
`(1/9 - s/3) * realBalancedQ (1 / (1 - 3 s)) v` plus `11/225` times the `Y`-weighted norm of `G`. -/
lemma realContractionDiff_uniform_identity (s : ℝ)
    (hs12 : s ≤ (1 / 12 : ℝ))
    (v : Fin 4 → ℝ) :
    realContractionDiff realUniformPop s (2 / 5 : ℝ) v =
      (1 / 9 - s / 3) * realBalancedQ (1 / (1 - 3 * s)) v +
        11 / 225 * realWeightedNormSq (realPairWeightY realUniformPop s)
          (realParameterizedG realUniformPop s v) := by
  have hsden : (1 / 3 : ℝ) - s ≠ 0 := by linarith
  have hdiag : (1 / 9 : ℝ) - s / 3 ≠ 0 := by linarith
  have h1 : (1 : ℝ) - 3 * s ≠ 0 := by linarith
  have h2 : (2 : ℝ) - 6 * s ≠ 0 := by linarith
  have h4 : (4 : ℝ) - 12 * s ≠ 0 := by linarith
  have hquad : (4 : ℝ) - 24 * s + 36 * s ^ 2 ≠ 0 := by
    have hid : (4 : ℝ) - 24 * s + 36 * s ^ 2 = (2 - 6 * s) ^ 2 := by ring
    rw [hid]
    exact pow_ne_zero 2 h2
  have hquart : (1 : ℝ) - 12 * s + 54 * s ^ 2 - 108 * s ^ 3 +
      81 * s ^ 4 ≠ 0 := by
    have hid : (1 : ℝ) - 12 * s + 54 * s ^ 2 - 108 * s ^ 3 +
        81 * s ^ 4 = (1 - 3 * s) ^ 4 := by ring
    rw [hid]
    exact pow_ne_zero 4 h1
  have h2' : (2 : ℝ) - s * 6 ≠ 0 := by linarith
  have h4' : (4 : ℝ) - s * 12 ≠ 0 := by linarith
  have hquad' : (4 : ℝ) - s * 24 + s ^ 2 * 36 ≠ 0 := by
    have hid : (4 : ℝ) - s * 24 + s ^ 2 * 36 = (2 - s * 6) ^ 2 := by ring
    rw [hid]
    exact pow_ne_zero 2 h2'
  have hquart' : (1 : ℝ) - s * 12 + s ^ 2 * 54 - s ^ 3 * 108 +
      s ^ 4 * 81 ≠ 0 := by
    have hid : (1 : ℝ) - s * 12 + s ^ 2 * 54 - s ^ 3 * 108 +
        s ^ 4 * 81 = (1 - s * 3) ^ 4 := by ring
    rw [hid]
    exact pow_ne_zero 4 (by linarith : (1 : ℝ) - s * 3 ≠ 0)
  have hsum : (1 : ℝ) + 1 - 6 * s ≠ 0 := by linarith
  have hsum2 : (1 : ℝ) - 6 * s + 1 + (1 + (1 - 6 * s)) ≠ 0 := by linarith
  have hsum_eq : (1 : ℝ) + 1 - 6 * s = 2 - 6 * s := by ring
  have hsum2_eq : (1 : ℝ) - 6 * s + 1 + (1 + (1 - 6 * s)) = 4 - 12 * s := by
    ring
  have h1' : (1 : ℝ) - s * 3 ≠ 0 := by linarith
  have hsum4 : (1 : ℝ) - 6 * s + 1 + (1 + (1 - 6 * s)) = 4 - 12 * s := by ring
  simp [realContractionDiff, realBalancedQ, realWeightedNormSq,
    realTwoCoordContraction, realPairWeightX, realPairWeightY, realJointWeight,
    realParameterizedG, realColumnMass, realUniformPop, Fin.sum_univ_three]
  try simp only [hsum_eq, hsum2_eq]
  field_simp [hsden, hdiag, h1, h2, h4, hquad, hquart, h2', h4', hquad', hquart', hsum,
    hsum2, h1']
  ring

lemma realPairWeightY_uniform_formula (s : ℝ) (b1 b2 : Fin 3) :
    realPairWeightY realUniformPop s b1 b2 =
      if b1 = b2 then 1 / 9 - s / 3 else 1 / 9 := by
  fin_cases b1 <;> fin_cases b2 <;>
    simp [realPairWeightY, realJointWeight, realUniformPop, Fin.sum_univ_three] <;>
    ring

set_option maxHeartbeats 1000000 in
lemma realUniform_weightedNormSq_lower (s : ℝ)
    (hs12 : s ≤ (1 / 12 : ℝ))
    (H : Fin 3 × Fin 3 → ℝ) (v : Fin 4 → ℝ)
    (h01 : H (0, 1) = v 0) (h02 : H (0, 2) = v 1)
    (h10 : H (1, 0) = v 2) (h12 : H (1, 2) = v 3) :
    (1 / 12 : ℝ) * ∑ i : Fin 4, v i ^ 2 ≤
      realWeightedNormSq (realPairWeightY realUniformPop s) H := by
  have hdiag : (1 / 12 : ℝ) ≤ 1 / 9 - s / 3 := by linarith
  have hoff : (1 / 12 : ℝ) ≤ 1 / 9 := by norm_num
  simp [realWeightedNormSq, realPairWeightY, realJointWeight, realUniformPop,
    Fin.sum_univ_succ, h01, h02, h10, h12]
  nlinarith [sq_nonneg (H (0, 0)), sq_nonneg (H (1, 1)), sq_nonneg (H (2, 2)),
    sq_nonneg (H (0, 1)), sq_nonneg (H (0, 2)), sq_nonneg (H (1, 0)),
    sq_nonneg (H (1, 2)), sq_nonneg (H (2, 0)), sq_nonneg (H (2, 1))]

set_option maxHeartbeats 1000000 in
/-- At the uniform population with `β = 2/5` and `0 ≤ s ≤ 1/12`, the contraction gap is at least
`11/2700` on the unit sphere `∑ v i ^ 2 = 1`. -/
lemma realContractionDiff_uniform_margin (s : ℝ) (hs0 : 0 ≤ s)
    (hs12 : s ≤ (1 / 12 : ℝ)) (v : Fin 4 → ℝ)
    (hv : ∑ i : Fin 4, v i ^ 2 = 1) :
    11 / 2700 ≤ realContractionDiff realUniformPop s (2 / 5 : ℝ) v := by
  have hdenpos : 0 < (1 : ℝ) - 3 * s := by
    linarith
  have ht1 : (1 : ℝ) ≤ 1 / (1 - 3 * s) := by
    apply (le_div_iff₀ hdenpos).2
    linarith
  have ht4 : 3 * (1 / (1 - 3 * s)) ≤ (4 : ℝ) := by
    calc
      3 * (1 / (1 - 3 * s)) = 3 / (1 - 3 * s) := by ring
      _ ≤ 4 := by
        apply (div_le_iff₀ hdenpos).2
        linarith
  have hQ := realBalancedQ_nonneg (1 / (1 - 3 * s)) ht1 ht4 v
  have hnorm := realUniform_weightedNormSq_lower s hs12
      (realParameterizedG realUniformPop s v) v
      (by simp [realParameterizedG]) (by simp [realParameterizedG])
      (by simp [realParameterizedG]) (by simp [realParameterizedG])
  have hdiag : 0 ≤ (1 / 9 : ℝ) - s / 3 := by
    linarith
  have hterm : 0 ≤ (1 / 9 - s / 3) * realBalancedQ (1 / (1 - 3 * s)) v :=
    mul_nonneg hdiag hQ
  rw [realContractionDiff_uniform_identity s hs12 v]
  nlinarith [hterm, hnorm, hv]

/-- The compact normalized population set used for the continuity step.  Diagonal entries are
fixed to zero because the population is off-diagonal (every coordinate changes colour); all
off-diagonal entries lie in `[1/12, 1/4]`, a closed neighbourhood of `1 / 6`. -/

def realPopBox : Set (Fin 3 → Fin 3 → ℝ) :=
  {p | ∀ a b, p a b ∈
    if a = b then Set.Icc (0 : ℝ) 0 else Set.Icc (1 / 12 : ℝ) (1 / 4)}

/-- The unit sphere `∑ v i ^ 2 = 1` in the parameter space `Fin 4 → ℝ`. -/
def realSphere : Set (Fin 4 → ℝ) :=
  {v | ∑ i : Fin 4, v i ^ 2 = 1}

/-- The compact parameter set: populations in `realPopBox`, `s ∈ [0, 1/12]`, and `v` on the unit
sphere. -/
def realParameterSphere :
    Set (((Fin 3 → Fin 3 → ℝ) × ℝ) × (Fin 4 → ℝ)) :=
  (realPopBox ×ˢ Set.Icc (0 : ℝ) (1 / 12 : ℝ)) ×ˢ realSphere

lemma realPopBox_isCompact : IsCompact realPopBox := by
  unfold realPopBox
  change IsCompact {p : Fin 3 → Fin 3 → ℝ | ∀ a : Fin 3,
    p a ∈ {q : Fin 3 → ℝ | ∀ b : Fin 3,
      q b ∈ if a = b then Set.Icc (0 : ℝ) 0 else
        Set.Icc (1 / 12 : ℝ) (1 / 4)}}
  apply isCompact_pi_infinite
  intro a
  apply isCompact_pi_infinite
  intro b
  by_cases hab : a = b
  · simp [hab]
  · simp [hab]
    exact isCompact_Icc

lemma realSphere_isCompact : IsCompact realSphere := by
  apply IsCompact.of_isClosed_subset
    (show IsCompact {v : Fin 4 → ℝ | ∀ i, v i ∈ Set.Icc (-1 : ℝ) 1} from by
      apply isCompact_pi_infinite
      intro i
      exact isCompact_Icc)
    (show IsClosed realSphere from by
      unfold realSphere
      have hcont : Continuous (fun v : Fin 4 → ℝ => ∑ i : Fin 4, v i ^ 2) := by
        apply continuous_finsetSum Finset.univ
        intro i hi
        exact (continuous_apply i).pow 2
      exact isClosed_singleton.preimage hcont)
    (by
      intro v hv i
      change ∑ j : Fin 4, v j ^ 2 = 1 at hv
      have hsum : v i ^ 2 ≤ ∑ j : Fin 4, v j ^ 2 := by
        simpa using
          (Finset.single_le_sum (s := (Finset.univ : Finset (Fin 4)))
            (fun j hj => sq_nonneg (v j)) (Finset.mem_univ i))
      have hnon : 0 ≤ v i ^ 2 := sq_nonneg _
      rw [Set.mem_Icc]
      constructor <;> nlinarith)

lemma realParameterSphere_isCompact : IsCompact realParameterSphere := by
  simpa [realParameterSphere] using (realPopBox_isCompact.prod isCompact_Icc).prod
    realSphere_isCompact

lemma realUniformPop_mem_realPopBox : realUniformPop ∈ realPopBox := by
  intro a b
  by_cases hab : a = b
  · subst b
    simp [realUniformPop]
  · simp [realUniformPop, hab]
    norm_num

lemma realRowMass_lower_of_mem_realPopBox (p : RealPop) (hp : p ∈ realPopBox) :
    ∀ a : Fin 3, 1 / 6 ≤ realRowMass p a := by
  intro a
  fin_cases a
  · have h01 : p 0 1 ∈ Set.Icc (1 / 12 : ℝ) (1 / 4) := by
      simpa [realPopBox] using hp 0 1
    have h02 : p 0 2 ∈ Set.Icc (1 / 12 : ℝ) (1 / 4) := by
      simpa [realPopBox] using hp 0 2
    simp [realRowMass, Fin.sum_univ_three]
    nlinarith [h01.1, h02.1]
  · have h10 : p 1 0 ∈ Set.Icc (1 / 12 : ℝ) (1 / 4) := by
      simpa [realPopBox] using hp 1 0
    have h12 : p 1 2 ∈ Set.Icc (1 / 12 : ℝ) (1 / 4) := by
      simpa [realPopBox] using hp 1 2
    simp [realRowMass, Fin.sum_univ_three]
    nlinarith [h10.1, h12.1]
  · have h20 : p 2 0 ∈ Set.Icc (1 / 12 : ℝ) (1 / 4) := by
      simpa [realPopBox] using hp 2 0
    have h21 : p 2 1 ∈ Set.Icc (1 / 12 : ℝ) (1 / 4) := by
      simpa [realPopBox] using hp 2 1
    simp [realRowMass, Fin.sum_univ_three]
    nlinarith [h20.1, h21.1]

lemma realColumnMass_lower_of_mem_realPopBox (p : RealPop) (hp : p ∈ realPopBox) :
    ∀ b : Fin 3, 1 / 6 ≤ realColumnMass p b := by
  intro b
  fin_cases b
  · have h10 : p 1 0 ∈ Set.Icc (1 / 12 : ℝ) (1 / 4) := by
      simpa [realPopBox] using hp 1 0
    have h20 : p 2 0 ∈ Set.Icc (1 / 12 : ℝ) (1 / 4) := by
      simpa [realPopBox] using hp 2 0
    simp [realColumnMass, Fin.sum_univ_three]
    nlinarith [h10.1, h20.1]
  · have h01 : p 0 1 ∈ Set.Icc (1 / 12 : ℝ) (1 / 4) := by
      simpa [realPopBox] using hp 0 1
    have h21 : p 2 1 ∈ Set.Icc (1 / 12 : ℝ) (1 / 4) := by
      simpa [realPopBox] using hp 2 1
    simp [realColumnMass, Fin.sum_univ_three]
    nlinarith [h01.1, h21.1]
  · have h02 : p 0 2 ∈ Set.Icc (1 / 12 : ℝ) (1 / 4) := by
      simpa [realPopBox] using hp 0 2
    have h12 : p 1 2 ∈ Set.Icc (1 / 12 : ℝ) (1 / 4) := by
      simpa [realPopBox] using hp 1 2
    simp [realColumnMass, Fin.sum_univ_three]
    nlinarith [h02.1, h12.1]

lemma realRowMass_sub_pos_of_mem_realPopBox (p : RealPop) (s : ℝ)
    (hp : p ∈ realPopBox) (hs : s ∈ Set.Icc (0 : ℝ) (1 / 12)) :
    ∀ a : Fin 3, 0 < realRowMass p a - s := by
  have hr := realRowMass_lower_of_mem_realPopBox p hp
  intro a
  linarith [hr a, hs.2]

lemma realColumnMass_sub_pos_of_mem_realPopBox (p : RealPop) (s : ℝ)
    (hp : p ∈ realPopBox) (hs : s ∈ Set.Icc (0 : ℝ) (1 / 12)) :
    ∀ b : Fin 3, 0 < realColumnMass p b - s := by
  have hc := realColumnMass_lower_of_mem_realPopBox p hp
  intro b
  linarith [hc b, hs.2]

lemma realPairWeightX_formula (p : RealPop) (s : ℝ) (a1 a2 : Fin 3) :
    realPairWeightX p s a1 a2 =
      if a1 = a2 then realRowMass p a1 * (realRowMass p a1 - s)
      else realRowMass p a1 * realRowMass p a2 := by
  fin_cases a1 <;> fin_cases a2 <;>
    simp [realPairWeightX, realJointWeight, realRowMass, Fin.sum_univ_three] <;>
    ring

lemma realPairWeightY_formula (p : RealPop) (s : ℝ) (b1 b2 : Fin 3) :
    realPairWeightY p s b1 b2 =
      if b1 = b2 then realColumnMass p b1 * (realColumnMass p b1 - s)
      else realColumnMass p b1 * realColumnMass p b2 := by
  fin_cases b1 <;> fin_cases b2 <;>
    simp [realPairWeightY, realJointWeight, realColumnMass, Fin.sum_univ_three] <;>
    ring

lemma realPairWeightX_pos_of_mem_realPopBox (p : RealPop) (s : ℝ)
    (hp : p ∈ realPopBox) (hs : s ∈ Set.Icc (0 : ℝ) (1 / 12)) :
    ∀ a1 a2 : Fin 3, 0 < realPairWeightX p s a1 a2 := by
  have hr := realRowMass_lower_of_mem_realPopBox p hp
  have hrs := realRowMass_sub_pos_of_mem_realPopBox p s hp hs
  intro a1 a2
  by_cases h : a1 = a2
  · subst a2
    rw [realPairWeightX_formula]
    simp
    exact mul_pos (by linarith [hr a1]) (hrs a1)
  · rw [realPairWeightX_formula]
    simp [h]
    exact mul_pos (by linarith [hr a1]) (by linarith [hr a2])

lemma realPairWeightY_pos_of_mem_realPopBox (p : RealPop) (s : ℝ)
    (hp : p ∈ realPopBox) (hs : s ∈ Set.Icc (0 : ℝ) (1 / 12)) :
    ∀ b1 b2 : Fin 3, 0 < realPairWeightY p s b1 b2 := by
  have hc := realColumnMass_lower_of_mem_realPopBox p hp
  have hcs := realColumnMass_sub_pos_of_mem_realPopBox p s hp hs
  intro b1 b2
  by_cases h : b1 = b2
  · subst b2
    rw [realPairWeightY_formula]
    simp
    exact mul_pos (by linarith [hc b1]) (hcs b1)
  · rw [realPairWeightY_formula]
    simp [h]
    exact mul_pos (by linarith [hc b1]) (by linarith [hc b2])

lemma realWeightedNormSq_continuousOn
    {α : Type} [TopologicalSpace α] {S : Set α}
    (w : α → Fin 3 → Fin 3 → ℝ) (F : α → Fin 3 × Fin 3 → ℝ)
    (hw : ∀ a1 a2, ContinuousOn (fun z => w z a1 a2) S)
    (hF : ∀ a1 a2, ContinuousOn (fun z => F z (a1, a2)) S) :
    ContinuousOn (fun z => ∑ a1 : Fin 3, ∑ a2 : Fin 3,
      w z a1 a2 * (F z (a1, a2)) ^ 2) S := by
  apply continuousOn_finsetSum Finset.univ
  intro a1 ha1
  apply continuousOn_finsetSum Finset.univ
  intro a2 ha2
  exact (hw a1 a2).mul ((hF a1 a2).pow 2)

lemma realParameterizedG_continuousOn
    {S : Set (((Fin 3 → Fin 3 → ℝ) × ℝ) × (Fin 4 → ℝ))}
    (hCpos : ∀ z ∈ S, ∀ b : Fin 3, 0 < realColumnMass z.1.1 b)
    (hCsubpos : ∀ z ∈ S, ∀ b : Fin 3,
      0 < realColumnMass z.1.1 b - z.1.2) :
    ∀ x : Fin 3 × Fin 3, ContinuousOn
      (fun z => realParameterizedG z.1.1 z.1.2 z.2 x) S := by
  have hC (b : Fin 3) : ContinuousOn
      (fun z : (((Fin 3 → Fin 3 → ℝ) × ℝ) × (Fin 4 → ℝ)) =>
        realColumnMass z.1.1 b) S := by
    fin_cases b <;>
      simp [realColumnMass, Fin.sum_univ_three] <;>
      fun_prop
  have hs : ContinuousOn
      (fun z : (((Fin 3 → Fin 3 → ℝ) × ℝ) × (Fin 4 → ℝ)) => z.1.2) S := by
    fun_prop
  have hV (i : Fin 4) : ContinuousOn
      (fun z : (((Fin 3 → Fin 3 → ℝ) × ℝ) × (Fin 4 → ℝ)) => z.2 i) S := by
    fun_prop
  have hC12 : ContinuousOn
      (fun z => realColumnMass z.1.1 1 / realColumnMass z.1.1 2) S :=
    (hC 1).div (hC 2) (by
      intro z hz
      exact ne_of_gt (hCpos z hz 2))
  have hC02 : ContinuousOn
      (fun z => realColumnMass z.1.1 0 / realColumnMass z.1.1 2) S :=
    (hC 0).div (hC 2) (by
      intro z hz
      exact ne_of_gt (hCpos z hz 2))
  have hD0 : ContinuousOn
      (fun z => realColumnMass z.1.1 0 - z.1.2) S :=
    (hC 0).sub hs
  have hD1 : ContinuousOn
      (fun z => realColumnMass z.1.1 1 - z.1.2) S :=
    (hC 1).sub hs
  have hD2 : ContinuousOn
      (fun z => realColumnMass z.1.1 2 - z.1.2) S :=
    (hC 2).sub hs
  have hG20 : ContinuousOn
      (fun z => z.2 1 +
        realColumnMass z.1.1 1 / realColumnMass z.1.1 2 * (z.2 0 - z.2 2)) S :=
    (hV 1).add (hC12.mul ((hV 0).sub (hV 2)))
  have hG21 : ContinuousOn
      (fun z => z.2 3 +
        realColumnMass z.1.1 0 / realColumnMass z.1.1 2 * (z.2 2 - z.2 0)) S :=
    (hV 3).add (hC02.mul ((hV 2).sub (hV 0)))
  have hG00 : ContinuousOn
      (fun z => -(realColumnMass z.1.1 1 * z.2 0 +
          realColumnMass z.1.1 2 * z.2 1) /
        (realColumnMass z.1.1 0 - z.1.2)) S :=
    (((hC 1).mul (hV 0)).add ((hC 2).mul (hV 1))).neg.div hD0 (by
      intro z hz
      exact ne_of_gt (hCsubpos z hz 0))
  have hG11 : ContinuousOn
      (fun z => -(realColumnMass z.1.1 0 * z.2 2 +
          realColumnMass z.1.1 2 * z.2 3) /
        (realColumnMass z.1.1 1 - z.1.2)) S :=
    (((hC 0).mul (hV 2)).add ((hC 2).mul (hV 3))).neg.div hD1 (by
      intro z hz
      exact ne_of_gt (hCsubpos z hz 1))
  have hG22 : ContinuousOn
      (fun z => -(realColumnMass z.1.1 0 *
          (z.2 1 + realColumnMass z.1.1 1 / realColumnMass z.1.1 2 *
            (z.2 0 - z.2 2)) +
        realColumnMass z.1.1 1 *
          (z.2 3 + realColumnMass z.1.1 0 / realColumnMass z.1.1 2 *
            (z.2 2 - z.2 0))) /
        (realColumnMass z.1.1 2 - z.1.2)) S :=
    (((hC 0).mul hG20).add ((hC 1).mul hG21)).neg.div hD2 (by
      intro z hz
      exact ne_of_gt (hCsubpos z hz 2))
  rintro ⟨x1, x2⟩
  fin_cases x1 <;> fin_cases x2
  · simpa [realParameterizedG] using hG00
  · simpa [realParameterizedG] using hV 0
  · simpa [realParameterizedG] using hV 1
  · simpa [realParameterizedG] using hV 2
  · simpa [realParameterizedG] using hG11
  · simpa [realParameterizedG] using hV 3
  · simpa [realParameterizedG] using hG20
  · simpa [realParameterizedG] using hG21
  · simpa [realParameterizedG] using hG22

lemma realTwoCoordContraction_continuousOn
    {S : Set (((Fin 3 → Fin 3 → ℝ) × ℝ) × (Fin 4 → ℝ))}
    (hCpos : ∀ z ∈ S, ∀ b : Fin 3, 0 < realColumnMass z.1.1 b)
    (hCsubpos : ∀ z ∈ S, ∀ b : Fin 3,
      0 < realColumnMass z.1.1 b - z.1.2)
    (hXpos : ∀ z ∈ S, ∀ a1 a2 : Fin 3,
      0 < realPairWeightX z.1.1 z.1.2 a1 a2) :
    ∀ x : Fin 3 × Fin 3, ContinuousOn
      (fun z => realTwoCoordContraction z.1.1 z.1.2
        (realParameterizedG z.1.1 z.1.2 z.2) x) S := by
  have hG := realParameterizedG_continuousOn hCpos hCsubpos
  have hWX (a1 a2 : Fin 3) : ContinuousOn
      (fun z => realPairWeightX z.1.1 z.1.2 a1 a2) S := by
    fin_cases a1 <;> fin_cases a2 <;>
      simp [realPairWeightX, realJointWeight, Fin.sum_univ_three] <;>
      fun_prop
  have hJ (a1 a2 b1 b2 : Fin 3) : ContinuousOn
      (fun z => realJointWeight z.1.1 z.1.2 a1 a2 b1 b2) S := by
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      simp [realJointWeight] <;> fun_prop
  intro x
  rcases x with ⟨a1, a2⟩
  have hnum : ContinuousOn
      (fun z => ∑ b1 : Fin 3, ∑ b2 : Fin 3,
        realJointWeight z.1.1 z.1.2 a1 a2 b1 b2 *
          realParameterizedG z.1.1 z.1.2 z.2 (b1, b2)) S := by
    apply continuousOn_finsetSum Finset.univ
    intro b1 hb1
    apply continuousOn_finsetSum Finset.univ
    intro b2 hb2
    exact (hJ a1 a2 b1 b2).mul (hG (b1, b2))
  exact hnum.div (hWX a1 a2) (by
    intro z hz
    exact ne_of_gt (hXpos z hz a1 a2))

/-- The `Y`-weighted squared norm of `realParameterizedG`, as a function of the joint parameter
`z = ((p, s), v)`. -/
noncomputable def realYNormSqParam
    (z : ((Fin 3 → Fin 3 → ℝ) × ℝ) × (Fin 4 → ℝ)) : ℝ :=
  realWeightedNormSq
    (fun b1 b2 => realPairWeightY z.1.1 z.1.2 b1 b2)
    (fun b => realParameterizedG z.1.1 z.1.2 z.2 b)

/-- The `X`-weighted squared norm of the contraction of `realParameterizedG`, as a function of the
joint parameter `z = ((p, s), v)`. -/
noncomputable def realXNormSqParam
    (z : ((Fin 3 → Fin 3 → ℝ) × ℝ) × (Fin 4 → ℝ)) : ℝ :=
  realWeightedNormSq
    (fun a1 a2 => realPairWeightX z.1.1 z.1.2 a1 a2)
    (fun a => realTwoCoordContraction z.1.1 z.1.2
      (realParameterizedG z.1.1 z.1.2 z.2) a)

/-- The contraction gap at `β = 2/5`, as a function of the joint parameter `z = ((p, s), v)`. -/
noncomputable def realContractionDiffParam
    (z : ((Fin 3 → Fin 3 → ℝ) × ℝ) × (Fin 4 → ℝ)) : ℝ :=
  realContractionDiff z.1.1 z.1.2 (2 / 5 : ℝ) z.2

lemma realYNormSq_continuousOn
    {S : Set (((Fin 3 → Fin 3 → ℝ) × ℝ) × (Fin 4 → ℝ))}
    (hCpos : ∀ z ∈ S, ∀ b : Fin 3, 0 < realColumnMass z.1.1 b)
    (hCsubpos : ∀ z ∈ S, ∀ b : Fin 3,
      0 < realColumnMass z.1.1 b - z.1.2) :
    ContinuousOn
      (fun z => realWeightedNormSq
        (fun b1 b2 => realPairWeightY z.1.1 z.1.2 b1 b2)
        (fun b => realParameterizedG z.1.1 z.1.2 z.2 b)) S := by
  have hG : ∀ x : Fin 3 × Fin 3, ContinuousOn
      (fun z => realParameterizedG z.1.1 z.1.2 z.2 x) S :=
    realParameterizedG_continuousOn hCpos hCsubpos
  have hWY (b1 b2 : Fin 3) : ContinuousOn
      (fun z => realPairWeightY z.1.1 z.1.2 b1 b2) S := by
    fin_cases b1 <;> fin_cases b2 <;>
      simp [realPairWeightY, realJointWeight, Fin.sum_univ_three] <;>
      fun_prop
  apply realWeightedNormSq_continuousOn
  · exact hWY
  · intro b1 b2
    exact hG (b1, b2)

lemma realXNormSq_continuousOn
    {S : Set (((Fin 3 → Fin 3 → ℝ) × ℝ) × (Fin 4 → ℝ))}
    (hCpos : ∀ z ∈ S, ∀ b : Fin 3, 0 < realColumnMass z.1.1 b)
    (hCsubpos : ∀ z ∈ S, ∀ b : Fin 3,
      0 < realColumnMass z.1.1 b - z.1.2)
    (hXpos : ∀ z ∈ S, ∀ a1 a2 : Fin 3,
      0 < realPairWeightX z.1.1 z.1.2 a1 a2) :
    ContinuousOn
      (fun z => realWeightedNormSq
        (fun a1 a2 => realPairWeightX z.1.1 z.1.2 a1 a2)
        (fun a => realTwoCoordContraction z.1.1 z.1.2
          (realParameterizedG z.1.1 z.1.2 z.2) a)) S := by
  have hK : ∀ x : Fin 3 × Fin 3, ContinuousOn
      (fun z => realTwoCoordContraction z.1.1 z.1.2
        (realParameterizedG z.1.1 z.1.2 z.2) x) S :=
    realTwoCoordContraction_continuousOn hCpos hCsubpos hXpos
  have hWX (a1 a2 : Fin 3) : ContinuousOn
      (fun z => realPairWeightX z.1.1 z.1.2 a1 a2) S := by
    fin_cases a1 <;> fin_cases a2 <;>
      simp [realPairWeightX, realJointWeight, Fin.sum_univ_three] <;>
      fun_prop
  apply realWeightedNormSq_continuousOn
  · exact hWX
  · intro a1 a2
    exact hK (a1, a2)

lemma continuousOn_const_mul_sub
    {α : Type} [TopologicalSpace α] {S : Set α}
    {f g : α → ℝ} {c : ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun z => c * f z - g z) S := by
  exact (continuousOn_const.mul hf).sub hg

lemma realYNormSqParam_continuousOn
    {S : Set (((Fin 3 → Fin 3 → ℝ) × ℝ) × (Fin 4 → ℝ))}
    (hCpos : ∀ z ∈ S, ∀ b : Fin 3, 0 < realColumnMass z.1.1 b)
    (hCsubpos : ∀ z ∈ S, ∀ b : Fin 3,
      0 < realColumnMass z.1.1 b - z.1.2) :
    ContinuousOn realYNormSqParam S := by
  have hEq : realYNormSqParam = (fun z =>
      realWeightedNormSq
        (fun b1 b2 => realPairWeightY z.1.1 z.1.2 b1 b2)
        (fun b => realParameterizedG z.1.1 z.1.2 z.2 b)) := by
    funext z
    rfl
  rw [hEq]
  exact realYNormSq_continuousOn hCpos hCsubpos

lemma realXNormSqParam_continuousOn
    {S : Set (((Fin 3 → Fin 3 → ℝ) × ℝ) × (Fin 4 → ℝ))}
    (hCpos : ∀ z ∈ S, ∀ b : Fin 3, 0 < realColumnMass z.1.1 b)
    (hCsubpos : ∀ z ∈ S, ∀ b : Fin 3,
      0 < realColumnMass z.1.1 b - z.1.2)
    (hXpos : ∀ z ∈ S, ∀ a1 a2 : Fin 3,
      0 < realPairWeightX z.1.1 z.1.2 a1 a2) :
    ContinuousOn realXNormSqParam S := by
  have hEq : realXNormSqParam = (fun z =>
      realWeightedNormSq
        (fun a1 a2 => realPairWeightX z.1.1 z.1.2 a1 a2)
        (fun a => realTwoCoordContraction z.1.1 z.1.2
          (realParameterizedG z.1.1 z.1.2 z.2) a)) := by
    funext z
    rfl
  rw [hEq]
  exact realXNormSq_continuousOn hCpos hCsubpos hXpos

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
lemma realContractionDiff_continuousOn
    {S : Set (((Fin 3 → Fin 3 → ℝ) × ℝ) × (Fin 4 → ℝ))}
    (hCpos : ∀ z ∈ S, ∀ b : Fin 3, 0 < realColumnMass z.1.1 b)
    (hCsubpos : ∀ z ∈ S, ∀ b : Fin 3,
      0 < realColumnMass z.1.1 b - z.1.2)
    (hXpos : ∀ z ∈ S, ∀ a1 a2 : Fin 3,
      0 < realPairWeightX z.1.1 z.1.2 a1 a2) :
    ContinuousOn realContractionDiffParam S := by
  have hNY := realYNormSqParam_continuousOn hCpos hCsubpos
  have hNX := realXNormSqParam_continuousOn hCpos hCsubpos hXpos
  have h := continuousOn_const_mul_sub (c := (2 / 5 : ℝ) ^ 2) hNY hNX
  have hEq : realContractionDiffParam = (fun z =>
      (2 / 5 : ℝ) ^ 2 *
          realWeightedNormSq
            (fun b1 b2 => realPairWeightY z.1.1 z.1.2 b1 b2)
            (fun b => realParameterizedG z.1.1 z.1.2 z.2 b) -
        realWeightedNormSq
          (fun a1 a2 => realPairWeightX z.1.1 z.1.2 a1 a2)
          (fun a => realTwoCoordContraction z.1.1 z.1.2
            (realParameterizedG z.1.1 z.1.2 z.2) a)) := by
    funext z
    rfl
  rw [hEq]
  exact h

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
/-- There is `ε0 > 0` such that for every population `p ∈ realPopBox` whose off-diagonal entries
are within `ε0` of `1/6`, every `s ∈ [0, 1/12]`, and every unit vector `v`, the contraction gap at
`β = 2/5` is positive.  The proof is uniform continuity on the compact `realParameterSphere`
from the uniform margin `realContractionDiff_uniform_margin`. -/
lemma exists_real_neighborhood_positive :
    ∃ ε0 : ℝ, 0 < ε0 ∧
      ∀ (p : Fin 3 → Fin 3 → ℝ) (s : ℝ) (v : Fin 4 → ℝ),
        p ∈ realPopBox → s ∈ Set.Icc (0 : ℝ) (1 / 12 : ℝ) →
        (∑ i : Fin 4, v i ^ 2 = 1) →
        (∀ a b : Fin 3, a ≠ b → |p a b - 1 / 6| ≤ ε0) →
        0 < realContractionDiff p s (2 / 5 : ℝ) v := by
  have hCpos : ∀ z ∈ realParameterSphere, ∀ b : Fin 3,
      0 < realColumnMass z.1.1 b := by
    intro z hz b
    have hz' : z ∈
        (realPopBox ×ˢ Set.Icc (0 : ℝ) (1 / 12 : ℝ)) ×ˢ realSphere := by
      simpa [realParameterSphere] using hz
    rcases hz' with ⟨⟨hp, hs⟩, hv⟩
    have hc := realColumnMass_lower_of_mem_realPopBox z.1.1 hp b
    linarith
  have hCsubpos : ∀ z ∈ realParameterSphere, ∀ b : Fin 3,
      0 < realColumnMass z.1.1 b - z.1.2 := by
    intro z hz b
    have hz' : z ∈
        (realPopBox ×ˢ Set.Icc (0 : ℝ) (1 / 12 : ℝ)) ×ˢ realSphere := by
      simpa [realParameterSphere] using hz
    rcases hz' with ⟨⟨hp, hs⟩, hv⟩
    have hc := realColumnMass_lower_of_mem_realPopBox z.1.1 hp b
    linarith [hs.2]
  have hXpos : ∀ z ∈ realParameterSphere, ∀ a1 a2 : Fin 3,
      0 < realPairWeightX z.1.1 z.1.2 a1 a2 := by
    intro z hz a1 a2
    have hz' : z ∈
        (realPopBox ×ˢ Set.Icc (0 : ℝ) (1 / 12 : ℝ)) ×ˢ realSphere := by
      simpa [realParameterSphere] using hz
    rcases hz' with ⟨⟨hp, hs⟩, hv⟩
    exact realPairWeightX_pos_of_mem_realPopBox z.1.1 z.1.2 hp hs a1 a2
  have hcont := realContractionDiff_continuousOn hCpos hCsubpos hXpos
  have hUC := realParameterSphere_isCompact.uniformContinuousOn_of_continuous hcont
  rcases (Metric.uniformContinuousOn_iff.mp hUC (11 / 5400 : ℝ) (by norm_num)) with
    ⟨δ, hδ, hclose⟩
  let ε0 : ℝ := min (1 / 12 : ℝ) (δ / 2)
  refine ⟨ε0, ?_, ?_⟩
  · dsimp [ε0]
    positivity
  · intro p s v hp hs hv hbal
    let p₀ : Fin 3 → Fin 3 → ℝ := fun a b => if a = b then 0 else 1 / 6
    have hp₀ : p₀ ∈ realPopBox := by
      intro a b
      by_cases hab : a = b
      · subst b
        simp [p₀]
      · simp [p₀, hab]
        norm_num
    have hp₀eq : p₀ = (realUniformPop : Fin 3 → Fin 3 → ℝ) := by
      funext a b
      simp [p₀, realUniformPop]
    have hεδ : ε0 < δ := by
      dsimp [ε0]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hcoord : dist p p₀ < δ := by
      rw [dist_pi_lt_iff hδ]
      intro a
      rw [dist_pi_lt_iff hδ]
      intro b
      by_cases hab : a = b
      · subst b
        have hpa : p a a ∈ Set.Icc (0 : ℝ) 0 := by
          simpa [realPopBox] using (hp a a)
        have hpa0 : p a a = 0 := le_antisymm
          hpa.2 hpa.1
        rw [hpa0]
        simpa [p₀] using hδ
      · rw [Real.dist_eq]
        exact lt_of_le_of_lt (by simpa [p₀, hab] using hbal a b hab) hεδ
    have hdist : dist ((p, s), v) ((p₀, s), v) < δ := by
      simp only [Prod.dist_eq]
      apply max_lt
      · apply max_lt
        · exact hcoord
        · simpa using hδ
      · simpa using hδ
    have hz : ((p, s), v) ∈ realParameterSphere := by
      change (p ∈ realPopBox ∧ s ∈ Set.Icc (0 : ℝ) (1 / 12 : ℝ)) ∧
        v ∈ realSphere
      exact ⟨⟨hp, hs⟩, by simpa [realSphere] using hv⟩
    have hz0 : ((p₀, s), v) ∈ realParameterSphere := by
      change (p₀ ∈ realPopBox ∧ s ∈ Set.Icc (0 : ℝ) (1 / 12 : ℝ)) ∧
        v ∈ realSphere
      exact ⟨⟨hp₀, hs⟩, by simpa [realSphere] using hv⟩
    have hdiff := hclose ((p, s), v) hz ((p₀, s), v) hz0 hdist
    have hdiff' :
        |realContractionDiff p s (2 / 5 : ℝ) v -
            realContractionDiff p₀ s (2 / 5 : ℝ) v| <
          11 / 5400 := by
      simpa only [realContractionDiffParam, Real.dist_eq] using hdiff
    have hmargin : 11 / 2700 ≤ realContractionDiff p₀ s (2 / 5 : ℝ) v := by
      rw [hp₀eq]
      exact realContractionDiff_uniform_margin s hs.1 hs.2 v hv
    have hlow := (abs_lt.mp hdiff').1
    nlinarith

lemma realParameterizedG_smul (p : RealPop) (s c : ℝ) (v : Fin 4 → ℝ) :
    realParameterizedG p s (fun i => c * v i) =
      (fun x => c * realParameterizedG p s v x) := by
  funext x
  rcases x with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [realParameterizedG] <;> ring

lemma realWeightedNormSq_smul (w : Fin 3 → Fin 3 → ℝ)
    (F : Fin 3 × Fin 3 → ℝ) (c : ℝ) :
    realWeightedNormSq w (fun x => c * F x) =
      c ^ 2 * realWeightedNormSq w F := by
  simp [realWeightedNormSq, Fin.sum_univ_three]
  ring

lemma realTwoCoordContraction_smul (p : RealPop) (s c : ℝ)
    (G : Fin 3 × Fin 3 → ℝ) (x : Fin 3 × Fin 3) :
    realTwoCoordContraction p s (fun y => c * G y) x =
      c * realTwoCoordContraction p s G x := by
  simp [realTwoCoordContraction, Fin.sum_univ_three]
  ring

lemma realContractionDiff_smul (p : RealPop) (s β c : ℝ) (v : Fin 4 → ℝ) :
    realContractionDiff p s β (fun i => c * v i) =
      c ^ 2 * realContractionDiff p s β v := by
  rw [realContractionDiff, realParameterizedG_smul]
  rw [realWeightedNormSq_smul]
  have hK :
      realTwoCoordContraction p s (fun x => c * realParameterizedG p s v x) =
        (fun x => c * realTwoCoordContraction p s (realParameterizedG p s v) x) := by
    funext x
    exact realTwoCoordContraction_smul p s c (realParameterizedG p s v) x
  rw [hK]
  rw [realWeightedNormSq_smul]
  simp only [realContractionDiff]
  ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
/-- There is `ε0 > 0` such that for every population `p ∈ realPopBox` whose off-diagonal entries
are within `ε0` of `1/6` and every `s ∈ [0, 1/12]`, the contraction gap at `β = 2/5` is
nonnegative for every `v`.  This follows from `exists_real_neighborhood_positive` by
homogeneity. -/
lemma exists_real_neighborhood_nonneg :
    ∃ ε0 : ℝ, 0 < ε0 ∧
      ∀ (p : Fin 3 → Fin 3 → ℝ) (s : ℝ) (v : Fin 4 → ℝ),
        p ∈ realPopBox → s ∈ Set.Icc (0 : ℝ) (1 / 12 : ℝ) →
        (∀ a b : Fin 3, a ≠ b → |p a b - 1 / 6| ≤ ε0) →
        0 ≤ realContractionDiff p s (2 / 5 : ℝ) v := by
  rcases exists_real_neighborhood_positive with ⟨ε0, hε0, hpos⟩
  refine ⟨ε0, hε0, ?_⟩
  intro p s v hp hs hbal
  let q : ℝ := ∑ i : Fin 4, v i ^ 2
  have hq : 0 ≤ q := by
    dsimp [q]
    exact Finset.sum_nonneg (fun i hi => sq_nonneg (v i))
  by_cases hq0 : q = 0
  · have hv0 : v = 0 := by
      funext i
      have hle : v i ^ 2 ≤ q := by
        dsimp [q]
        simpa using
          (Finset.single_le_sum (s := (Finset.univ : Finset (Fin 4)))
            (fun j hj => sq_nonneg (v j)) (Finset.mem_univ i))
      rw [hq0] at hle
      have hterm : v i ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
      exact sq_eq_zero_iff.mp hterm
    have hzero :
        realContractionDiff p s (2 / 5 : ℝ) (fun _ : Fin 4 => 0) = 0 := by
      have h := realContractionDiff_smul p s (2 / 5 : ℝ) (0 : ℝ) v
      simpa using h
    rw [hv0]
    change 0 ≤ realContractionDiff p s (2 / 5 : ℝ) (fun _ : Fin 4 => 0)
    exact hzero.ge
  · have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    let r : ℝ := Real.sqrt q
    let u : Fin 4 → ℝ := fun i => v i / r
    have hqdef : q = ∑ i : Fin 4, v i ^ 2 := by
      rfl
    have hsumpos : 0 < ∑ i : Fin 4, v i ^ 2 := by
      rw [← hqdef]
      exact hqpos
    have hrpos : 0 < r := by
      dsimp [r]
      exact Real.sqrt_pos.2 hqpos
    have hrne : r ≠ 0 := ne_of_gt hrpos
    have hu : ∑ i : Fin 4, u i ^ 2 = 1 := by
      dsimp [u, r]
      rw [hqdef]
      simp only [div_pow]
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul]
      rw [Real.sq_sqrt (by positivity : 0 ≤ ∑ i : Fin 4, v i ^ 2)]
      field_simp [ne_of_gt hsumpos]
    have hFu : 0 < realContractionDiff p s (2 / 5 : ℝ) u :=
      hpos p s u hp hs hu hbal
    have hscale : (fun i => r * u i) = v := by
      funext i
      dsimp [u]
      exact mul_div_cancel₀ (v i) hrne
    have hFscale := realContractionDiff_smul p s (2 / 5 : ℝ) r u
    rw [hscale] at hFscale
    have hprod :
        0 ≤ r ^ 2 * realContractionDiff p s (2 / 5 : ℝ) u :=
      mul_nonneg (sq_nonneg r) (le_of_lt hFu)
    rw [hFscale]
    exact hprod

end Slice.BKM.Gap
