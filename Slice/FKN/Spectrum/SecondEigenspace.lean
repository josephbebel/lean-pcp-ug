import Slice.FKN.ComplexRectangleSpectrum
import Slice.FKN.Spectrum.TranspositionGap

/-!
# The second multislice transposition eigenspace

The complex eigenspace at `n * (n - 3) / 2` for the sum of unordered
transpositions is exactly the rectangle span. Its dimension is
`(n - 1) * (c - 1)` when all color multiplicities are positive.
-/

noncomputable section

open scoped BigOperators

namespace Slice.FKN

variable {n c : ℕ} {κ : Fin c → ℕ}

/-- Apply a real-linear functional to the complex transposition sum and
divide by the number of unordered pairs to recover the real average. -/
theorem map_complexTranspositionSum (hn : 2 ≤ n) (l : ℂ →ₗ[ℝ] ℝ)
    (f : Multislice n c κ → ℂ) (u : Multislice n c κ) :
    l (complexTranspositionSum κ f u) =
      ((n : ℝ) * ((n : ℝ) - 1) / 2) * transpositionAverage (fun v => l (f v)) u := by
  classical
  let pairs := Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
  have hcard : pairs.card = n * (n - 1) := orderedDistinctPairs_card n
  have hne : pairs.card ≠ 0 := by
    rw [hcard]
    exact Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))
  have hcount : (pairs.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [hcard, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  change l (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
    f (transposeCoords p.1 p.2 u)) = _ * Probability.avgOn pairs _
  rw [map_sum, Probability.avgOn_eq_sum_div hne, ← hcount]
  have h := ordered_transposition_sum_eq_two_unordered κ (fun v => l (f v)) u
  change ∑ p ∈ pairs, l (f (transposeCoords p.1 p.2 u)) = _ at h
  rw [h]
  have hneR : (pairs.card : ℝ) ≠ 0 := by exact_mod_cast hne
  field_simp

theorem transpositionAverage_parts_of_complexSecondEigen (hn : 2 ≤ n)
    (l : ℂ →ₗ[ℝ] ℝ) (f : Multislice n c κ → ℂ)
    (heig : complexTranspositionSum κ f = ((n : ℂ) * ((n : ℂ) - 3) / 2) • f) :
    transpositionAverage (fun u => l (f u)) =
      fun u => ((n : ℝ) - 3) / ((n : ℝ) - 1) * l (f u) := by
  funext u
  have h := map_complexTranspositionSum hn l f u
  have hcast : (((n : ℝ) * ((n : ℝ) - 3) / 2 : ℝ) : ℂ) =
      (n : ℂ) * ((n : ℂ) - 3) / 2 := by push_cast; rfl
  rw [heig, ← hcast] at h
  change l (((n : ℝ) * ((n : ℝ) - 3) / 2) • f u) = _ at h
  rw [map_smul, smul_eq_mul] at h
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : (n : ℝ) ≠ 0 := by linarith
  have hb : (n : ℝ) - 1 ≠ 0 := by linarith
  apply (mul_left_cancel₀ (show (n : ℝ) * ((n : ℝ) - 1) / 2 ≠ 0 by positivity))
  rw [← h]
  field_simp

/-- The full second eigenspace of the unordered transposition sum. -/
theorem rectangleComplexSpan_eq_eigenspace (κ : Fin c → ℕ) (hn : 2 ≤ n) (hc : 1 ≤ c)
    (hsum : ∑ i, κ i = n) (hpos : ∀ i, 0 < κ i) :
    rectangleComplexSpan κ hn hc =
      Module.End.eigenspace (complexTranspositionSum κ) ((n : ℂ) * ((n : ℂ) - 3) / 2) := by
  apply le_antisymm (rectangleComplexSpan_le_eigenspace κ hn hc)
  intro f hf
  have heig := Module.End.mem_eigenspace_iff.1 hf
  rw [mem_rectangleComplexSpan_iff_parts]
  constructor
  · rw [mem_rectangleRealSpan_iff_transpositionAverage κ hn hc hsum hpos]
    have h := transpositionAverage_parts_of_complexSecondEigen hn Complex.reLm f heig
    exact ⟨isDegreeOne_of_transpositionAverage_second hn hsum _ h, h⟩
  · rw [mem_rectangleRealSpan_iff_transpositionAverage κ hn hc hsum hpos]
    have h := transpositionAverage_parts_of_complexSecondEigen hn Complex.imLm f heig
    exact ⟨isDegreeOne_of_transpositionAverage_second hn hsum _ h, h⟩

theorem finrank_eigenspace_complexTranspositionSum (κ : Fin c → ℕ) (hn : 2 ≤ n) (hc : 1 ≤ c)
    (hsum : ∑ i, κ i = n) (hpos : ∀ i, 0 < κ i) :
    Module.finrank ℂ
      (Module.End.eigenspace (complexTranspositionSum (n := n) κ)
        ((n : ℂ) * ((n : ℂ) - 3) / 2)) = (n - 1) * (c - 1) := by
  rw [← rectangleComplexSpan_eq_eigenspace κ hn hc hsum hpos,
    finrank_rectangleComplexSpan κ hn hc hsum hpos]

end Slice.FKN
