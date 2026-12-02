import Slice.Harmonic.Gaussian.Measure
import Slice.Harmonic.Gaussian.Parseval

/-!
# Gaussian norms of pure-degree polynomials

For a multilinear polynomial `p` of pure degree `d`, scaling the input by `c` multiplies the
Gaussian second moment by `c^(2d)`. For harmonic `p` of pure degree `d` and degree at most
`min r (n-r)`, this gives `E_{𝒢_q}[p²] = (q(1-q))^d ∑_S coeff_S²`
(`gaussianMeanP_eval_sq_of_harmonic_pureDegree`).
-/

open Slice.MultilinearPoly
open Finset

namespace Slice
open Boolean

open BigOperators

section GaussianScaling

variable {n d : ℕ} [DecidableEq (Fin n)]

omit [DecidableEq (Fin n)] in
/-- If `p` has pure degree `d`, then the standard Gaussian mean of `p(c·z)²` is
`c^(2d) ∑_S coeff_S²`. -/
lemma gaussianMean_eval_sq_smul_const_of_pureDegree
    (c : ℝ) (p : MultilinearPoly n) (hpure : Slice.MultilinearPoly.hasPureDegree p d) :
    Gaussian.gaussianMean n (fun z => (p.eval (fun i => c * z i)) ^ 2) =
      (c ^ (2 * d)) * ∑ S : Finset (Fin n), (p.coeff S) ^ 2 := by
  classical
  have hscaled :=
    MultilinearPoly.gaussianMean_eval_sq_smul_const (n := n) (c := c) (p := p)
  have hsum :
      (∑ S : Finset (Fin n), (c ^ (2 * S.card)) * (p.coeff S) ^ 2) =
        (c ^ (2 * d)) * ∑ S : Finset (Fin n), (p.coeff S) ^ 2 := by
    classical
    have hsum_univ :
        (Finset.univ.sum fun S : Finset (Fin n) => (c ^ (2 * S.card)) * (p.coeff S) ^ 2) =
          (c ^ (2 * d)) * (Finset.univ.sum fun S : Finset (Fin n) => (p.coeff S) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro S _
      by_cases hSd : S.card = d
      · simp [hSd, mul_comm]
      · have hzero : p.coeff S = 0 := hpure S hSd
        simp [hzero]
    simpa using hsum_univ
  simpa [hsum] using hscaled

omit [DecidableEq (Fin n)] in
/-- If `p` has pure degree `d` and `0 ≤ a`, then the standard Gaussian mean of `p(√a·z)²` is
`a^d ∑_S coeff_S²`. -/
lemma gaussianMean_eval_sq_smul_sqrt_of_pureDegree
    (a : ℝ) (ha : 0 ≤ a) (p : MultilinearPoly n) (hpure : Slice.MultilinearPoly.hasPureDegree p d) :
    Gaussian.gaussianMean n (fun z => (p.eval (fun i => Real.sqrt a * z i)) ^ 2) =
      (a ^ d) * ∑ S : Finset (Fin n), (p.coeff S) ^ 2 := by
  have h :=
    gaussianMean_eval_sq_smul_const_of_pureDegree (n := n) (d := d)
      (c := Real.sqrt a) (p := p) hpure
  have hpow : (Real.sqrt a) ^ (2 * d) = a ^ d :=
    sqrt_pow_two_mul (a := a) ha d
  simpa [hpow] using h

end GaussianScaling

section HarmonicPureDegree

variable {n r d : ℕ} [DecidableEq (Fin n)]

/-- For `r ≤ n`, a harmonic multilinear polynomial `p` of pure degree `d` and degree at most
`min r (n-r)`, and `q(1-q) ≥ 0`: `E_{𝒢_q}[p²] = (q(1-q))^d ∑_S coeff_S²`. The proof identifies `p`
with the harmonic extension of its restriction to `Slice n r` and removes the mean shift. -/
lemma gaussianMeanP_eval_sq_of_harmonic_pureDegree
    (p : MultilinearPoly n) (hrn : r ≤ n)
    (hp_harm : MultilinearPoly.harmonicOp (n := n) p = 0)
    (hp_deg : MultilinearPoly.hasDegreeAtMost (n := n) p (min r (n - r)))
    (hpure : _root_.Slice.MultilinearPoly.hasPureDegree p d)
    (q : ℝ) (hq : 0 ≤ q * (1 - q)) :
    gaussianMeanP n q (fun x => (p.eval x) ^ 2) =
      (q * (1 - q)) ^ d * ∑ S : Finset (Fin n), (p.coeff S) ^ 2 := by
  classical
  let f : Slice n r → ℝ := restrictSlice (n := n) (r := r) p
  have hext :
      harmonicExtension (n := n) (r := r) f = p.eval := by
    simpa [f] using
      (harmonicExtension_restrictSlice_eq_eval (n := n) (r := r) hrn p hp_harm hp_deg)
  have hscale :
      gaussianMeanP n q (fun x => (p.eval x) ^ 2) =
        Gaussian.gaussianMean n (fun z =>
          (p.eval (fun i => Real.sqrt (q * (1 - q)) * z i)) ^ 2) := by
    simpa [hext] using
      (gaussianMeanP_harmonicExtension_sq_eq_gaussianMean_scaled_sq
        (n := n) (r := r) (f := f) (p := q))
  have hgauss :
      Gaussian.gaussianMean n (fun z =>
          (p.eval (fun i => Real.sqrt (q * (1 - q)) * z i)) ^ 2) =
        (q * (1 - q)) ^ d * ∑ S : Finset (Fin n), (p.coeff S) ^ 2 := by
    simpa using
      (gaussianMean_eval_sq_smul_sqrt_of_pureDegree (n := n) (d := d)
        (a := q * (1 - q)) hq (p := p) hpure)
  simpa [hscale] using hgauss

end HarmonicPureDegree

end Slice
