import Gaussian.Linear.MultilinearParseval
import Slice.Fourier.ParsevalVariance
import Slice.Harmonic.Extension.Basic
open Finset

/-!
# Parseval identities for the harmonic extension

- Gaussian Parseval for the harmonic extension of a slice function: the Gaussian mean of
  `(harmonicExtension f)²` is the sum of the squared coefficients of its multilinear polynomial.
- A truncated slice Parseval identity when all degree projections above `d` vanish.

They are used in the invariance and norm-comparison arguments.
-/

namespace Slice
open Boolean

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}

/-- Gaussian Parseval for the harmonic extension: there is a multilinear polynomial `p` with
`harmonicExtension f = p.eval` such that the standard Gaussian mean of `(harmonicExtension f)²`
is `∑_S (p.coeff S)²`. -/
lemma gaussianMean_harmonicExtension_mul_eq_sum_coeff_sq {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) :
    ∃ p : MultilinearPoly n,
      (∀ x, harmonicExtension f x = p.eval x) ∧
        Gaussian.gaussianMean n (fun x => harmonicExtension f x * harmonicExtension f x) =
          ∑ S : Finset (Fin n), (p.coeff S) * (p.coeff S) := by
  classical
  obtain ⟨p, _hp_deg, hp_eval⟩ := (harmonicExtension_spec f).degree_le
  refine ⟨p, ?_, ?_⟩
  · intro x
    exact (hp_eval x).symm
  · have hfun :
        (fun x => harmonicExtension f x * harmonicExtension f x) =
          fun x => (p.eval x) * (p.eval x) := by
      funext x
      simp [← hp_eval x]
    simp [hfun, Gaussian.Multilinear.gaussianMean_eval_sq]

/-- Convenience form of `gaussianMean_harmonicExtension_mul_eq_sum_coeff_sq` using `(_)^2`. -/
lemma gaussianMean_harmonicExtension_sq_eq_sum_coeff_sq {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) :
    ∃ p : MultilinearPoly n,
      (∀ x, harmonicExtension f x = p.eval x) ∧
        Gaussian.gaussianMean n (fun x => (harmonicExtension f x) ^ 2) =
          ∑ S : Finset (Fin n), (p.coeff S) * (p.coeff S) := by
  obtain ⟨p, hp, hmean⟩ := gaussianMean_harmonicExtension_mul_eq_sum_coeff_sq (n := n) (r := r) f
  refine ⟨p, hp, ?_⟩
  simpa [pow_two] using hmean

/-- Truncated Parseval on the slice: for `0 < r < n`, if all degree projections above `d` vanish,
then `‖f‖² = ∑_{s ≤ min d (maxDeg n r)} ‖degreeProj s f‖²`. -/
lemma parseval_slice_trunc {n r : ℕ}
    (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ) (d : ℕ)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0) :
    l2NormSq f =
      ∑ s ∈ Finset.range (min (d + 1) (maxDeg n r + 1)), l2NormSq (degreeProj s f) := by
  classical
  by_cases hle : d + 1 ≤ maxDeg n r + 1
  · -- In this case the truncated range is `range (d+1)`, and the tail vanishes by `hdeg`.
    have hsub : Finset.range (d + 1) ⊆ Finset.range (maxDeg n r + 1) := by
      intro s hs
      exact Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hs) hle)
    have hsum :
        (∑ s ∈ Finset.range (d + 1), l2NormSq (degreeProj s f)) =
          ∑ s ∈ Finset.range (maxDeg n r + 1), l2NormSq (degreeProj s f) := by
      refine Finset.sum_subset hsub ?_
      intro s hs_big hs_not
      have hs_ge : d + 1 ≤ s := Nat.le_of_not_lt (by
        simpa [Finset.mem_range] using hs_not)
      have hs_gt : d < s := Nat.lt_of_lt_of_le (Nat.lt_succ_self d) hs_ge
      simp [hdeg s hs_gt, l2NormSq, l2Inner, Probability.avg]
    have h_parseval := parseval_slice (n := n) (r := r) hr hrn f
    simpa [Nat.min_eq_left hle] using (h_parseval.trans hsum.symm)
  · -- If `d ≥ maxDeg`, then `min (d+1) (maxDeg+1) = maxDeg+1` and there is no truncation.
    have hle' : maxDeg n r + 1 ≤ d + 1 := Nat.le_of_lt (Nat.lt_of_not_ge hle)
    simpa [Nat.min_eq_right hle'] using (parseval_slice (n := n) (r := r) hr hrn f)

/-- `parseval_slice_trunc`, stated under another name. -/
lemma parseval_slice_trunc_inst {n r : ℕ}
    (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ) (d : ℕ)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0) :
    l2NormSq f =
      ∑ s ∈ Finset.range (min (d + 1) (maxDeg n r + 1)), l2NormSq (degreeProj s f) := by
  simpa using
    (parseval_slice_trunc (n := n) (r := r) (hr := hr) (hrn := hrn) (f := f) (d := d) hdeg)

end Slice
