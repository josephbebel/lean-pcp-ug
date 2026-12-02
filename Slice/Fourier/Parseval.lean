import Slice.Fourier
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Slice.Profile.Identity
import Slice.Dictator.Extraction
import Slice.Influence.Sum
import Slice.Johnson.SpectralBounds
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Slice.Johnson.Spectrum
import Slice.Fourier.AnnihilatingPoly
open scoped Slice.Markov
open Slice Slice.Fourier Polynomial BigOperators Finset Probability.Finset

/-!
# Orthogonality and Parseval

For `0 < r < n`: orthogonality of distinct degree projections in `L²`
(`l2Inner_degreeProj_orthog`), the Parseval identity on the Johnson slice
(`parseval_slice`), and the decomposition of the Dirichlet energy by degree
(`energy_decomposition`).
-/

namespace Slice.Fourier
open Probability

/-- For `0 < r < n`, distinct degree projections are orthogonal in `L²`:
`⟨f^{=s}, g^{=t}⟩ = 0` for `s ≠ t ≤ maxDeg n r`. -/
lemma l2Inner_degreeProj_orthog (hr : 0 < r) (hrn : r < n) (s t : ℕ)
    (hst : s ≠ t) (hs : s ≤ maxDeg n r) (ht : t ≤ maxDeg n r)
    (f g : Slice n r → ℝ) :
    l2Inner (degreeProj s f) (degreeProj t g) = 0 := by
  -- ⟨π_s f, π_t g⟩ = ⟨π_s f, π_t π_t g⟩ (idempotent)
  --                = ⟨π_t π_s f, π_t g⟩ (self-adjoint)
  --                = ⟨0, π_t g⟩ = 0 (cross-projection)

  have l2Inner_zero : l2Inner (fun _ => 0) (degreeProj t g) = 0 := by
    unfold l2Inner avg
    simp [Finset.sum_const_zero]

  -- Polynomials in `P` are self-adjoint.
  have poly_adjoint : ∀ (p : Polynomial ℝ) (f g : Slice n r → ℝ),
      l2Inner (Polynomial.aeval (markovOpLinear) p f) g = l2Inner f (Polynomial.aeval (markovOpLinear) p g) := by
    intro p f g

    -- Powers of `P` are self-adjoint.
    have pow_selfAdjoint : ∀ k : ℕ, ∀ f g : Slice n r → ℝ,
        l2Inner (((markovOpLinear)^k) f) g = l2Inner f (((markovOpLinear)^k) g) := by
      intro k
      induction k with
      | zero =>
        intro f g
        rfl
      | succ k ih =>
        intro f g
        have h_pow_apply_left : ((markovOpLinear ^ (k + 1)) f) = markovOpLinear ((markovOpLinear ^ k) f) := by
          rw [pow_succ']
          rfl
        have h_pow_apply_right : ((markovOpLinear ^ (k + 1)) g) = markovOpLinear ((markovOpLinear ^ k) g) := by
          rw [pow_succ']
          rfl
        simp [h_pow_apply_left, h_pow_apply_right]
        calc l2Inner (markovOpLinear ((markovOpLinear ^ k) f)) g
            = l2Inner ((markovOpLinear ^ k) f) (markovOpLinear g) := by
              simp
              simp [markov_selfAdjoint]
          _ = l2Inner f ((markovOpLinear ^ k) (markovOpLinear g)) := ih f (markovOpLinear g)
          _ = l2Inner f (markovOpLinear ((markovOpLinear ^ k) g)) := by
              congr 1

    have l2Inner_smul_left : ∀ (c : ℝ) (f g : Slice n r → ℝ),
        l2Inner (fun S => c * f S) g = c * l2Inner f g := by
      intro c f g
      unfold l2Inner avg
      rw [show (∑ S, (c * f S) * g S) = c * (∑ S, f S * g S) by
        rw [Finset.mul_sum]; congr 1; funext S; ring]
      rw [mul_div_assoc]

    have l2Inner_smul_right_local : ∀ (c : ℝ) (f g : Slice n r → ℝ),
        l2Inner f (fun S => c * g S) = c * l2Inner f g := by
      intro c f g
      unfold l2Inner avg
      rw [show (∑ S, f S * (c * g S)) = c * (∑ S, f S * g S) by
        rw [Finset.mul_sum]; congr 1; funext S; ring]
      rw [mul_div_assoc]

    -- Induction on `p`, as a sum of monomials `c X^m`.
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      unfold l2Inner avg at *
      have h_add_left : ∀ S, (Polynomial.aeval (markovOpLinear) (p + q)) f S =
          (Polynomial.aeval (markovOpLinear) p) f S + (Polynomial.aeval (markovOpLinear) q) f S := by
        intro S
        simp only [map_add, Pi.add_apply, LinearMap.add_apply]
      have h_add_right : ∀ S, (Polynomial.aeval (markovOpLinear) (p + q)) g S =
          (Polynomial.aeval (markovOpLinear) p) g S + (Polynomial.aeval (markovOpLinear) q) g S := by
        intro S
        simp only [map_add, Pi.add_apply, LinearMap.add_apply]
      simp only [h_add_left, h_add_right]
      have expand_left : (∑ x, ((Polynomial.aeval (markovOpLinear) p) f x +
                                (Polynomial.aeval (markovOpLinear) q) f x) * g x) =
          (∑ x, (Polynomial.aeval (markovOpLinear) p) f x * g x) +
          (∑ x, (Polynomial.aeval (markovOpLinear) q) f x * g x) := by
        rw [← Finset.sum_add_distrib]
        congr 1; funext x; ring
      have expand_right : (∑ x, f x * ((Polynomial.aeval (markovOpLinear) p) g x +
                                       (Polynomial.aeval (markovOpLinear) q) g x)) =
          (∑ x, f x * (Polynomial.aeval (markovOpLinear) p) g x) +
          (∑ x, f x * (Polynomial.aeval (markovOpLinear) q) g x) := by
        rw [← Finset.sum_add_distrib]
        congr 1; funext x; ring
      rw [expand_left, expand_right, add_div, add_div]
      congr 1
    | monomial m c =>
      simp only [Polynomial.aeval_monomial]
      have step1 : l2Inner (fun S => c * ((markovOpLinear ^ m) f) S) g =
                   c * l2Inner ((markovOpLinear ^ m) f) g := l2Inner_smul_left c _ g
      have step2 : l2Inner ((markovOpLinear ^ m) f) g = l2Inner f ((markovOpLinear ^ m) g) :=
        pow_selfAdjoint m f g
      have step3 : c * l2Inner f ((markovOpLinear ^ m) g) =
                   l2Inner f (fun S => c * ((markovOpLinear ^ m) g) S) := by
        rw [l2Inner_smul_right_local]
      calc l2Inner (fun S => c * ((markovOpLinear ^ m) f) S) g
          = c * l2Inner ((markovOpLinear ^ m) f) g := step1
        _ = c * l2Inner f ((markovOpLinear ^ m) g) := by rw [step2]
        _ = l2Inner f (fun S => c * ((markovOpLinear ^ m) g) S) := step3

  -- Idempotency of π_t.
  conv_lhs => arg 2; rw [← degreeProj_idempotent hr hrn t ht g]

  -- Self-adjointness of π_t.
  unfold degreeProj
  rw [← poly_adjoint (lagrangeProj n r t)]

  -- π_t π_s = 0.
  have h_orthog := degreeProj_orthog hr hrn t s (Ne.symm hst) ht hs f
  unfold degreeProj at h_orthog
  rw [h_orthog]

  exact l2Inner_zero

set_option maxHeartbeats 400000 in
/-- Parseval identity on the Johnson slice: for `0 < r < n`,
`‖f‖₂² = ∑_{s ≤ maxDeg n r} ‖f^{=s}‖₂²`. -/
lemma parseval_slice (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ) :
    l2NormSq f = ∑ s ∈ Finset.range (maxDeg n r + 1), l2NormSq (degreeProj s f) := by
  -- Expand f = ∑_s f^{=s} using completeness
  -- Then ‖f‖² = ⟨∑_s f^{=s}, ∑_t f^{=t}⟩ = ∑_s ∑_t ⟨f^{=s}, f^{=t}⟩
  -- Cross terms vanish by orthogonality, leaving ∑_s ‖f^{=s}‖²
  have h_complete := degreeProj_complete hr hrn f

  rw [l2NormSq, h_complete, l2Inner_sum_left]

  apply Finset.sum_congr rfl
  intro s hs

  rw [l2Inner_sum_right]

  rw [Finset.sum_eq_single s]

  · -- The term `t = s`.
    simp only [← h_complete, l2NormSq]

  · -- `t ≠ s`: orthogonality.
    intro t ht hts
    have hs_le : s ≤ maxDeg n r := by
      have : s < maxDeg n r + 1 := Finset.mem_range.mp hs
      omega
    have ht_le : t ≤ maxDeg n r := by
      have : t < maxDeg n r + 1 := Finset.mem_range.mp ht
      omega
    exact l2Inner_degreeProj_orthog hr hrn s t hts.symm hs_le ht_le f f

  · -- `s ∉ range` contradicts `hs`.
    intro hs_out
    exfalso
    exact hs_out hs

/-- For `0 < r < n`, the Dirichlet energy decomposes by degree:
`E(f) = ∑_s (1 - λ_s) ‖f^{=s}‖₂²`, where `λ_s = eigenval n r s`. -/
lemma energy_decomposition (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ) :
    energy f = ∑ s ∈ Finset.range (maxDeg n r + 1),
               (1 - eigenval n r s) * l2NormSq (degreeProj s f) := by
  -- Dirichlet identity `E(f) = ⟨f, f - Pf⟩`, then `f = ∑_s f^{=s}` in the first argument.
  rw [dirichlet_identity hr hrn]

  have h_complete : f = fun S => ∑ s ∈ Finset.range (maxDeg n r + 1), degreeProj s f S :=
    degreeProj_complete hr hrn f

  rw [h_complete]

  rw [l2Inner_sum_left]

  apply Finset.sum_congr rfl
  intro deg hs

  have h_dist : l2Inner (degreeProj deg f)
                  (fun S => (fun T => ∑ d ∈ Finset.range (maxDeg n r + 1), degreeProj d f T) S -
                            P (fun T => ∑ d ∈ Finset.range (maxDeg n r + 1), degreeProj d f T) S) =
                l2Inner (degreeProj deg f) (fun S => ∑ d ∈ Finset.range (maxDeg n r + 1), degreeProj d f S) -
                l2Inner (degreeProj deg f) (P (fun S => ∑ d ∈ Finset.range (maxDeg n r + 1), degreeProj d f S)) := by
    unfold l2Inner avg
    rw [show (∑ S, degreeProj deg f S * ((∑ d ∈ Finset.range (maxDeg n r + 1), degreeProj d f S) -
              P (fun T => ∑ d ∈ Finset.range (maxDeg n r + 1), degreeProj d f T) S)) =
            (∑ S, degreeProj deg f S * (∑ d ∈ Finset.range (maxDeg n r + 1), degreeProj d f S)) -
            (∑ S, degreeProj deg f S * P (fun T => ∑ d ∈ Finset.range (maxDeg n r + 1), degreeProj d f T) S) by
      rw [← Finset.sum_sub_distrib]; congr 1; funext S; ring]
    rw [sub_div]

  rw [h_dist]

  rw [l2Inner_sum_right]

  -- By orthogonality only `d = deg` survives.
  have h_orthog_sum : ∑ d ∈ Finset.range (maxDeg n r + 1), l2Inner (degreeProj deg f) (degreeProj d f) =
                      l2NormSq (degreeProj deg f) := by
    rw [Finset.sum_eq_single deg]
    · rfl
    · intro d hd hd_ne_deg
      have hdeg_bound : deg ≤ maxDeg n r := by
        have := Finset.mem_range.mp hs; omega
      have hd_bound : d ≤ maxDeg n r := by
        have := Finset.mem_range.mp hd; omega
      exact l2Inner_degreeProj_orthog hr hrn deg d hd_ne_deg.symm hdeg_bound hd_bound f f
    · intro hdeg_out
      have := Finset.mem_range.mp hs
      exact absurd (Finset.mem_range.mpr (by omega)) hdeg_out

  rw [h_orthog_sum]

  have h_Pf_decomp : P (fun S => ∑ d ∈ Finset.range (maxDeg n r + 1), degreeProj d f S) =
                     fun S => ∑ d ∈ Finset.range (maxDeg n r + 1), P (degreeProj d f) S := by
    ext S
    simp only [markovOp_def]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]

  rw [h_Pf_decomp, l2Inner_sum_right]

  -- Cross terms `⟨f^{=deg}, P f^{=d}⟩` vanish: `P` is self-adjoint and
  -- `P f^{=deg} = λ_deg f^{=deg}`.
  have h_orthog_sum2 : ∑ d ∈ Finset.range (maxDeg n r + 1), l2Inner (degreeProj deg f) (P (degreeProj d f)) =
                       l2Inner (degreeProj deg f) (P (degreeProj deg f)) := by
    rw [Finset.sum_eq_single deg]
    · -- `d ≠ deg`: self-adjointness of `P`, then orthogonality.
      intro d hd hd_ne_deg
      have hdeg_bound : deg ≤ maxDeg n r := by
        have := Finset.mem_range.mp hs; omega
      have hd_bound : d ≤ maxDeg n r := by
        have := Finset.mem_range.mp hd; omega
      calc l2Inner (degreeProj deg f) (P (degreeProj d f))
          = l2Inner (P (degreeProj deg f)) (degreeProj d f) := by
            exact markov_selfAdjoint (degreeProj deg f) (degreeProj d f)
        _ = l2Inner (fun S => eigenval n r deg * degreeProj deg f S) (degreeProj d f) := by
            congr 1
            exact markovOp_degreeProj hr hrn deg hdeg_bound f
        _ = eigenval n r deg * l2Inner (degreeProj deg f) (degreeProj d f) := by
            unfold l2Inner avg
            rw [show (∑ x : Slice n r, (eigenval n r deg * degreeProj deg f x) * degreeProj d f x) =
                    eigenval n r deg * ∑ x : Slice n r, degreeProj deg f x * degreeProj d f x by
              have : ∀ x, (eigenval n r deg * degreeProj deg f x) * degreeProj d f x =
                         eigenval n r deg * (degreeProj deg f x * degreeProj d f x) := by intro x; ring
              simp_rw [this, ← Finset.mul_sum]]
            rw [mul_div_assoc]
        _ = eigenval n r deg * 0 := by
            congr 1
            exact l2Inner_degreeProj_orthog hr hrn deg d hd_ne_deg.symm hdeg_bound hd_bound f f
        _ = 0 := by ring
    · -- `deg ∉ range` contradicts `hs`.
      intro hdeg_out
      have := Finset.mem_range.mp hs
      exact absurd (Finset.mem_range.mpr (by omega)) hdeg_out

  rw [h_orthog_sum2]

  -- `P f^{=deg} = λ_deg f^{=deg}`.
  have h_markov : P (degreeProj deg f) = fun S => eigenval n r deg * (degreeProj deg f S) := by
    have hdeg_bound : deg ≤ maxDeg n r := by
      have := Finset.mem_range.mp hs; omega
    exact markovOp_degreeProj hr hrn deg hdeg_bound f

  rw [h_markov]

  rw [l2Inner_smul_right]
  simp only [← h_complete, l2NormSq]
  ring


end Slice.Fourier
