import Gaussian.Anticoncentration.CarberyWright.ConvexBodyDim
import Gaussian.Anticoncentration.CarberyWright.GaussianAllQ

/-!
# Carbery–Wright for Euclidean-norm vector-valued polynomials (including `ℂ`-valued)

A polynomial map `Φ : ℝⁿ → ℝᵏ` of degree at most `d` has `‖Φ - a‖² = ∑ᵢ (Φᵢ - aᵢ)²` a real
polynomial of degree at most `2d`. Applying the scalar theorem to `‖Φ - a‖²` (degree parameter
`2d`, level `α²`, norm parameter `q`) gives the vector-valued statement with the *same* constant:
`‖Φ - a‖^(q/d) = (‖Φ - a‖²)^(q/(2d))` and `(α²)^(1/(2d)) = α^(1/d)`.

This covers `ℂ`-valued polynomials (take `k = 2`, real and imaginary part) and any finite-dimensional
Hilbert-space-valued polynomial. General Banach-space values (paper, Section 5) are *not* covered:
`‖·‖` is then not a polynomial and the univariate Lagrange/Remez arguments would have to be redone
for vector-valued polynomials.
-/

namespace Gaussian
section
namespace CarberyWright

open _root_.MeasureTheory Polynomial ProbabilityTheory

noncomputable section

theorem LinePolyDeg.mono {n : ℕ} {f : (Fin n → ℝ) → ℝ} {d d' : ℕ} (hf : LinePolyDeg f d)
    (h : d ≤ d') : LinePolyDeg f d' :=
  ⟨hf.1, fun a v => by
    obtain ⟨P, hP, hPe⟩ := hf.2 a v
    exact ⟨P, hP.trans h, hPe⟩⟩

theorem LinePolyDeg.add {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {d : ℕ} (hf : LinePolyDeg f d)
    (hg : LinePolyDeg g d) : LinePolyDeg (fun z => f z + g z) d :=
  ⟨hf.1.add hg.1, fun a v => by
    obtain ⟨P, hP, hPe⟩ := hf.2 a v
    obtain ⟨Q, hQ, hQe⟩ := hg.2 a v
    exact ⟨P + Q, (natDegree_add_le _ _).trans (max_le hP hQ), fun t => by simp [hPe, hQe]⟩⟩

theorem linePolyDeg_zero {n : ℕ} (d : ℕ) : LinePolyDeg (fun _ : Fin n → ℝ => (0 : ℝ)) d :=
  ⟨continuous_const, fun a v => ⟨0, by simp, fun t => by simp⟩⟩

theorem LinePolyDeg.sum {n k : ℕ} {F : Fin k → (Fin n → ℝ) → ℝ} {d : ℕ}
    (hF : ∀ i, LinePolyDeg (F i) d) : LinePolyDeg (fun z => ∑ i, F i z) d := by
  induction k with
  | zero => simpa using linePolyDeg_zero d
  | succ k ih =>
    have h1 := ih (F := fun i => F i.castSucc) (fun i => hF _)
    have h2 := h1.add (hF (Fin.last k))
    simpa [Fin.sum_univ_castSucc] using h2

/-- The squared Euclidean distance of a vector of line-polynomials of degree `d` to a point is a
line-polynomial of degree `2 d`. -/
theorem linePolyDeg_sqDist {n k : ℕ} {F : Fin k → (Fin n → ℝ) → ℝ} {d : ℕ}
    (hF : ∀ i, LinePolyDeg (F i) d) (a : Fin k → ℝ) :
    LinePolyDeg (fun z => ∑ i, (F i z - a i) ^ 2) (2 * d) :=
  LinePolyDeg.sum fun i => ((hF i).sub_const (a i)).pow 2

/-- The Euclidean distance `‖Φ(z) - a‖₂` from the value of `Φ = (Φ₁, …, Φ_k)` at `z` to `a`. -/
def euclDist {n k : ℕ} (Φ : Fin k → (Fin n → ℝ) → ℝ) (a : Fin k → ℝ) (z : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i, (Φ i z - a i) ^ 2)

theorem abs_sqDist_sub_zero {n k : ℕ} (Φ : Fin k → (Fin n → ℝ) → ℝ) (a : Fin k → ℝ)
    (z : Fin n → ℝ) : |(∑ i, (Φ i z - a i) ^ 2) - 0| = ∑ i, (Φ i z - a i) ^ 2 := by
  rw [sub_zero, abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]

theorem euclDist_rpow {n k : ℕ} (Φ : Fin k → (Fin n → ℝ) → ℝ) (a : Fin k → ℝ) (z : Fin n → ℝ)
    (d : ℕ) (hd : 0 < d) (q : ℝ) :
    |(∑ i, (Φ i z - a i) ^ 2) - 0| ^ (q / ((2 * d : ℕ) : ℝ)) = euclDist Φ a z ^ (q / d) := by
  rw [abs_sqDist_sub_zero, euclDist, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  congr 1
  have : (d : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem euclDist_le_iff {n k : ℕ} (Φ : Fin k → (Fin n → ℝ) → ℝ) (a : Fin k → ℝ) (z : Fin n → ℝ)
    {α : ℝ} (hα : 0 ≤ α) :
    |(∑ i, (Φ i z - a i) ^ 2) - 0| ≤ α ^ 2 ↔ euclDist Φ a z ≤ α := by
  rw [abs_sqDist_sub_zero, euclDist, Real.sqrt_le_iff]
  exact ⟨fun h => ⟨hα, h⟩, fun h => h.2⟩

theorem euclDist_eps_rpow {d : ℕ} (hd : 0 < d) {α : ℝ} (hα : 0 ≤ α) :
    (α ^ 2) ^ (1 / ((2 * d : ℕ) : ℝ)) = α ^ (1 / (d : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hα]
  congr 1
  have : (d : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem euclDist_sublevel_eq {n k : ℕ} (Φ : Fin k → (Fin n → ℝ) → ℝ) (a : Fin k → ℝ)
    {α : ℝ} (hα : 0 ≤ α) :
    {z : Fin n → ℝ | |(∑ i, (Φ i z - a i) ^ 2) - 0| ≤ α ^ 2} =
      {z | euclDist Φ a z ≤ α} := by
  ext z; exact euclDist_le_iff Φ a z hα

/-- **Carbery–Wright for Euclidean-norm vector-valued polynomials, log-concave probability
measures, every `q > 0`**: `Φ : ℝⁿ → ℝᵏ` with each coordinate of line-degree at most `d`,
`(E ‖Φ - a‖^(q/d))^(1/q) · μ{‖Φ - a‖ ≤ α} ≤ C max(q,1) α^(1/d)`. -/
theorem logconcave_prob_vector_moment_smallBall {n k : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] (F : (Fin n → ℝ) → ℝ) (hF : IsLogConcaveFun F) (hFm : Measurable F)
    (hμ : μ = volume.withDensity fun z => ENNReal.ofReal (F z))
    (Φ : Fin k → (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) (hΦ : ∀ i, LinePolyDeg (Φ i) d)
    (a : Fin k → ℝ) {α : ℝ} (hα : 0 < α) {q : ℝ} (hq : 0 < q) :
    (∫ z, euclDist Φ a z ^ (q / d) ∂μ) ^ (1 / q) * μ.real {z | euclDist Φ a z ≤ α} ≤
      cwNeedleConst * max q 1 * α ^ (1 / (d : ℝ)) := by
  have h := logconcave_prob_moment_smallBall_all μ F hF hFm hμ
    (fun z => ∑ i, (Φ i z - a i) ^ 2) (2 * d) (by omega) (linePolyDeg_sqDist hΦ a) 0 (α ^ 2)
    (by positivity) hq
  simp only [euclDist_rpow Φ a _ d hd q, euclDist_eps_rpow hd hα.le] at h
  rwa [euclDist_sublevel_eq Φ a hα.le] at h

/-- Gaussian Carbery–Wright for vector-valued `Φ` with coordinates of line-degree at most `d`, every
`q > 0`: `(E ‖Φ - a‖^(q/d))^(1/q) · γ{‖Φ - a‖ ≤ α} ≤ C max(q,1) α^(1/d)`. -/
theorem gaussian_vector_moment_smallBall {n k : ℕ} (Φ : Fin k → (Fin n → ℝ) → ℝ) (d : ℕ)
    (hd : 0 < d) (hΦ : ∀ i, LinePolyDeg (Φ i) d) (a : Fin k → ℝ) {α : ℝ} (hα : 0 < α)
    {q : ℝ} (hq : 0 < q) :
    (∫ z, euclDist Φ a z ^ (q / d) ∂(gaussianPi n)) ^ (1 / q) *
        (gaussianPi n).real {z | euclDist Φ a z ≤ α} ≤
      cwNeedleConst * max q 1 * α ^ (1 / (d : ℝ)) :=
  logconcave_prob_vector_moment_smallBall (gaussianPi n) (gaussDens n)
    (isLogConcaveFun_gaussDens n) (measurable_gaussDens n) (gaussianPi_eq_withDensity n) Φ d hd
    hΦ a hα hq

/-- Convex bodies, vector-valued, both regimes: for a bounded convex `K ⊆ ℝⁿ` (`n ≥ 1`),
`(∫_K ‖Φ - a‖^(q/d))^(1/q) · |K ∩ {‖Φ - a‖ ≤ α}| ≤ C min(max(q,1), n) α^(1/d) |K|^(1 + 1/q)`. -/
theorem convexBody_vector_moment_smallBall {n k : ℕ} (hn : 0 < n) (K : Set (Fin n → ℝ))
    (hK : Convex ℝ K) (hKb : Bornology.IsBounded K)
    (Φ : Fin k → (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) (hΦ : ∀ i, LinePolyDeg (Φ i) d)
    (a : Fin k → ℝ) {α : ℝ} (hα : 0 < α) {q : ℝ} (hq : 0 < q) :
    (∫ z in K, euclDist Φ a z ^ (q / d)) ^ (1 / q) *
        volume.real ({z | euclDist Φ a z ≤ α} ∩ K) ≤
      cwNeedleConst * min (max q 1) n * α ^ (1 / (d : ℝ)) * volume.real K ^ (1 + 1 / q) := by
  have h := convexBody_moment_smallBall_min hn K hK hKb
    (fun z => ∑ i, (Φ i z - a i) ^ 2) (2 * d) (by omega) (linePolyDeg_sqDist hΦ a) 0 (α ^ 2)
    (by positivity) hq
  simp only [euclDist_rpow Φ a _ d hd q, euclDist_eps_rpow hd hα.le] at h
  rwa [euclDist_sublevel_eq Φ a hα.le] at h

end

end CarberyWright
end
end Gaussian
