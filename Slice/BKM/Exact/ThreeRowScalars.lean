import ForMathlib.Combinatorics.YoungDiagramRows
import Slice.BKM.Exact.TranspositionEnergy

/-!
# BKM appendix bounds on three-row Young diagrams

The polynomial estimates apply to the content scalars of any Young diagram
of height at most three. The bounds exclude the one-row and standard shapes
by requiring at least two cells outside the first row.
-/

namespace Slice.BKM.Exact

noncomputable section

/-- The normalized transposition content ratio of a Young diagram. -/
def transpositionContentRatio (μ : YoungDiagram) : ℝ :=
  let N : ℝ := μ.card
  2 * (μ.contentSum : ℝ) / (N * (N - 1))

/-- The content formula for the normalized disjoint-transposition operator. -/
def disjointTranspositionContentScalar (μ : YoungDiagram) : ℝ :=
  let N : ℝ := μ.card
  let C₁ : ℝ := μ.contentSum
  let C₂ : ℝ := μ.contentSquareSum
  1 - 4 * C₁ / (N * (N - 1)) +
    4 * (C₁ ^ 2 - 3 * C₂ + N * (N - 1)) / (N * (N - 1) * (N - 2) * (N - 3))

/-- In the appendix parameterization `(N-k,k-s,s)`, `k` counts cells outside the
first row, `s` is the third row length and `m` is the first-to-second row difference. -/
theorem exists_threeRowContentParameters (μ : YoungDiagram) (hrows : μ.colLen 0 ≤ 3) :
    ∃ k s m : ℕ,
      k = μ.card - μ.rowLen 0 ∧ s = μ.rowLen 2 ∧ 2 * s ≤ k ∧
      (μ.card : ℝ) = 2 * (k : ℝ) - (s : ℝ) + (m : ℝ) ∧
      (μ.contentSum : ℝ) = appendixContentSumOne (μ.card : ℝ) k s ∧
      (μ.contentSquareSum : ℝ) = appendixContentSumTwo (μ.card : ℝ) k s := by
  let k := μ.rowLen 1 + μ.rowLen 2
  let s := μ.rowLen 2
  let m := μ.rowLen 0 - μ.rowLen 1
  have hab := μ.rowLen_anti 0 1 (by decide)
  have hbc := μ.rowLen_anti 1 2 (by decide)
  have hN : μ.card = μ.rowLen 0 + μ.rowLen 1 + μ.rowLen 2 := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] using
      μ.card_eq_sum_rowLen hrows
  have hNreal : (μ.card : ℝ) = (μ.rowLen 0 : ℝ) + (μ.rowLen 1 : ℝ) + (μ.rowLen 2 : ℝ) := by
    exact_mod_cast hN
  refine ⟨k, s, m, by dsimp [k]; omega, rfl, by dsimp [k, s]; omega, ?_, ?_, ?_⟩
  · dsimp [k, s, m]
    rw [Nat.cast_add, Nat.cast_sub hab, hNreal]
    ring
  · rw [μ.contentSum_eq_sum_rows hrows]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp [appendixContentSumOne, k, s]
    rw [hNreal, Nat.cast_add]
    push_cast
    ring
  · rw [μ.contentSquareSum_eq_sum_rows hrows]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp [appendixContentSumTwo, k, s]
    rw [hNreal, Nat.cast_add]
    push_cast
    ring

/-- The disjoint-transposition content formula has the appendix polynomial as numerator. -/
theorem disjointTranspositionContentScalar_eq_fourP {μ : YoungDiagram} (hN : 4 ≤ μ.card)
    {k s : ℝ} (hC₁ : (μ.contentSum : ℝ) = appendixContentSumOne (μ.card : ℝ) k s)
    (hC₂ : (μ.contentSquareSum : ℝ) = appendixContentSumTwo (μ.card : ℝ) k s) :
    disjointTranspositionContentScalar μ =
      4 * appendixP (μ.card : ℝ) k s /
        ((μ.card : ℝ) * ((μ.card : ℝ) - 1) * ((μ.card : ℝ) - 2) * ((μ.card : ℝ) - 3)) := by
  have h4 : (4 : ℝ) ≤ μ.card := by exact_mod_cast hN
  have h0 : (μ.card : ℝ) ≠ 0 := by linarith
  have h1 : (μ.card : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (μ.card : ℝ) - 2 ≠ 0 := by linarith
  have h3 : (μ.card : ℝ) - 3 ≠ 0 := by linarith
  rw [disjointTranspositionContentScalar, hC₁, hC₂]
  unfold appendixP
  field_simp [h0, h1, h2, h3]
  ring

/-- The appendix's uniform nonzero lower bound for three-row content scalars. -/
theorem disjointTranspositionContentScalar_ge_gap {μ : YoungDiagram}
    (hN : 4 ≤ μ.card) (hrows : μ.colLen 0 ≤ 3) (hfirst : 2 ≤ μ.card - μ.rowLen 0) :
    8 / (((μ.card : ℝ) - 1) * ((μ.card : ℝ) - 2)) ≤ disjointTranspositionContentScalar μ := by
  obtain ⟨k, s, m, hk, _, hs, hrepr, hC₁, hC₂⟩ := exists_threeRowContentParameters μ hrows
  let N : ℝ := μ.card
  have h4 : 4 ≤ N := by dsimp [N]; exact_mod_cast hN
  have hP := appendixP_ge_bound k s m (hk.symm ▸ hfirst) hs
  rw [← hrepr] at hP
  change 2 * N * (N - 3) ≤ appendixP N k s at hP
  rw [disjointTranspositionContentScalar_eq_fourP hN hC₁ hC₂]
  change 8 / ((N - 1) * (N - 2)) ≤ 4 * appendixP N k s /
    (N * (N - 1) * (N - 2) * (N - 3))
  have hN0 : 0 < N := by linarith
  have hN1 : 0 < N - 1 := by linarith
  have hN2 : 0 < N - 2 := by linarith
  have hN3 : 0 < N - 3 := by linarith
  have hden : 0 < N * (N - 1) * (N - 2) * (N - 3) := by positivity
  have hleft : 8 / ((N - 1) * (N - 2)) =
      (8 * N * (N - 3)) / (N * (N - 1) * (N - 2) * (N - 3)) := by
    field_simp [hN0.ne', hN1.ne', hN2.ne', hN3.ne']
  rw [hleft, div_le_div_iff_of_pos_right hden]
  linarith

/-- The content scalar bounds a quarter of the squared transposition Dirichlet multiplier. -/
theorem disjointTranspositionContentScalar_ge_dirichlet_sq {μ : YoungDiagram}
    (hN : 4 ≤ μ.card) (hrows : μ.colLen 0 ≤ 3) (hfirst : 2 ≤ μ.card - μ.rowLen 0) :
    (1 / 4 : ℝ) * (1 - transpositionContentRatio μ) ^ 2 ≤ disjointTranspositionContentScalar μ := by
  obtain ⟨k, s, m, hk, _, hs, hrepr, hC₁, hC₂⟩ := exists_threeRowContentParameters μ hrows
  let N : ℝ := μ.card
  have h4 : 4 ≤ N := by dsimp [N]; exact_mod_cast hN
  have hP := appendixP_ge_dirichlet_sq k s m (hk.symm ▸ hfirst) hs
  rw [← hrepr] at hP
  rw [disjointTranspositionContentScalar_eq_fourP hN hC₁ hC₂, transpositionContentRatio, hC₁]
  let A := N * (N - 1)
  let B := (N - 2) * (N - 3)
  let C₁ := appendixContentSumOne N k s
  have hA : 0 < A := by dsimp [A]; exact mul_pos (by linarith) (by linarith)
  have hB : 0 < B := by dsimp [B]; exact mul_pos (by linarith) (by linarith)
  change (A - 2 * C₁) ^ 2 * (N - 2) * (N - 3) ≤
    16 * appendixP N k s * N * (N - 1) at hP
  change (1 / 4 : ℝ) * (1 - 2 * C₁ / A) ^ 2 ≤
    4 * appendixP N k s / (A * (N - 2) * (N - 3))
  rw [mul_assoc A]
  have hleft : (1 / 4 : ℝ) * (1 - 2 * C₁ / A) ^ 2 =
      (A - 2 * C₁) ^ 2 * B / (4 * A ^ 2 * B) := by
    field_simp [hA.ne', hB.ne']
  have hright : 4 * appendixP N k s / (A * B) =
      16 * appendixP N k s * A / (4 * A ^ 2 * B) := by
    field_simp [hA.ne', hB.ne']
    ring
  rw [hleft, hright, div_le_div_iff_of_pos_right (by positivity)]
  simpa only [A, B, mul_assoc] using hP

/-- In the three-row range, the content scalar vanishes exactly on the one-row
diagram and on diagrams with just one cell below the first row. -/
theorem disjointTranspositionContentScalar_eq_zero_iff {μ : YoungDiagram}
    (hN : 4 ≤ μ.card) (hrows : μ.colLen 0 ≤ 3) :
    disjointTranspositionContentScalar μ = 0 ↔ μ.card - μ.rowLen 0 ≤ 1 := by
  constructor
  · intro hzero
    by_contra! hlarge
    have hgap := disjointTranspositionContentScalar_ge_gap hN hrows (show 2 ≤ _ by omega)
    rw [hzero] at hgap
    have h4 : (4 : ℝ) ≤ μ.card := by exact_mod_cast hN
    have hden : 0 < ((μ.card : ℝ) - 1) * ((μ.card : ℝ) - 2) :=
      mul_pos (by linarith) (by linarith)
    exact (not_lt_of_ge hgap) (div_pos (by norm_num) hden)
  · intro hsmall
    obtain ⟨k, s, m, hk, _, hs, _, hC₁, hC₂⟩ := exists_threeRowContentParameters μ hrows
    have hk' : k ≤ 1 := hk ▸ hsmall
    have hs' : s = 0 := by omega
    have hnum : appendixP (μ.card : ℝ) (k : ℝ) 0 = 0 := by
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;>
        norm_num [appendixP, appendixContentSumOne, appendixContentSumTwo] <;> ring
    rw [disjointTranspositionContentScalar_eq_fourP hN hC₁ hC₂, hs', Nat.cast_zero, hnum,
      mul_zero, zero_div]

/-- The diagram with two singleton rows below its first row attains the appendix gap. -/
theorem disjointTranspositionContentScalar_eq_gap_of_two_singleton_rows {μ : YoungDiagram}
    (hN : 4 ≤ μ.card) (hrows : μ.colLen 0 ≤ 3)
    (hsecond : μ.rowLen 1 = 1) (hthird : μ.rowLen 2 = 1) :
    disjointTranspositionContentScalar μ = 8 / (((μ.card : ℝ) - 1) * ((μ.card : ℝ) - 2)) := by
  obtain ⟨k, s, m, hk, hs, _, _, hC₁, hC₂⟩ := exists_threeRowContentParameters μ hrows
  have hsize : μ.card = μ.rowLen 0 + 2 := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hsecond, hthird, Nat.add_assoc]
      using μ.card_eq_sum_rowLen hrows
  have hk₂ : k = 2 := by omega
  have hs₁ : s = 1 := hs.trans hthird
  have hP : appendixP (μ.card : ℝ) 2 1 = 2 * (μ.card : ℝ) * ((μ.card : ℝ) - 3) := by
    unfold appendixP appendixContentSumOne appendixContentSumTwo
    ring
  rw [disjointTranspositionContentScalar_eq_fourP hN hC₁ hC₂, hk₂, hs₁,
    Nat.cast_ofNat, Nat.cast_one, hP]
  have h4 : (4 : ℝ) ≤ μ.card := by exact_mod_cast hN
  have h0 : (μ.card : ℝ) ≠ 0 := by linarith
  have h1 : (μ.card : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (μ.card : ℝ) - 2 ≠ 0 := by linarith
  have h3 : (μ.card : ℝ) - 3 ≠ 0 := by linarith
  field_simp [h0, h1, h2, h3]
  ring

end

end Slice.BKM.Exact
