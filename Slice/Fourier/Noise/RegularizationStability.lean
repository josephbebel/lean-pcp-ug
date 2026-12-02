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
import Slice.Fourier.Parseval
import Slice.Fourier.Noise.HeatRegularization
open Slice Slice.Fourier Polynomial BigOperators Finset Probability.Finset

/-!
# Stability under regularization

For `0 < r < n`, this file proves Cauchy–Schwarz and the triangle inequality for `l2Inner` on
the Johnson slice, the lower bound `λ_s ≥ -1` on the Johnson eigenvalues
(`eigenval_ge_neg_one`), `L²` contractivity of the Markov operator (`l2NormSq_markovOp_le`),
and that the degree-truncated, damped function `regularize ρ d f` (for `0 ≤ ρ ≤ 1`) has no larger
norm than `f` and changes `⟨f, Pf⟩` and the energy by `O(‖f‖₂ · ‖f - regularize ρ d f‖₂)`
(`noiseStability_regularize`, `energy_regularize`).
-/

namespace Slice.Fourier
open Probability

/-- Cauchy–Schwarz for `l2Inner`: `|⟨f, g⟩| ≤ ‖f‖₂ ‖g‖₂`. -/
lemma abs_l2Inner_le (hrn : r ≤ n) (f g : Slice n r → ℝ) :
    |l2Inner f g| ≤ Real.sqrt (l2NormSq f) * Real.sqrt (l2NormSq g) := by
  unfold l2Inner l2NormSq avg
  have card_pos : (0 : ℝ) < Fintype.card (Slice n r) := by
    have h_card_pos := card_slice_pos hrn
    exact Nat.cast_pos.mpr h_card_pos
  -- Cauchy–Schwarz on sums: `(∑ fg)² ≤ (∑ f²)(∑ g²)`.
  have cs_sum := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Slice n r)) f g
  have abs_ineq : |∑ S : Slice n r, f S * g S| ≤
      Real.sqrt (∑ S : Slice n r, f S^2) * Real.sqrt (∑ S : Slice n r, g S^2) := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    rw [← Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    apply Real.sqrt_le_sqrt
    exact cs_sum
  calc |(∑ S : Slice n r, f S * g S) / (Fintype.card (Slice n r) : ℝ)|
      = |∑ S : Slice n r, f S * g S| / |(Fintype.card (Slice n r) : ℝ)| := by
        rw [abs_div]
      _ = |∑ S : Slice n r, f S * g S| / (Fintype.card (Slice n r) : ℝ) := by
        congr 1
        rw [abs_of_pos card_pos]
      _ ≤ (Real.sqrt (∑ S : Slice n r, f S^2) * Real.sqrt (∑ S : Slice n r, g S^2)) /
          (Fintype.card (Slice n r) : ℝ) := by
        apply div_le_div_of_nonneg_right abs_ineq (le_of_lt card_pos)
      _ = Real.sqrt ((∑ S : Slice n r, f S^2) / (Fintype.card (Slice n r) : ℝ)) *
          Real.sqrt ((∑ S : Slice n r, g S^2) / (Fintype.card (Slice n r) : ℝ)) := by
        have sum_f_nonneg : 0 ≤ ∑ S : Slice n r, f S^2 :=
          Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        have sum_g_nonneg : 0 ≤ ∑ S : Slice n r, g S^2 :=
          Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        rw [Real.sqrt_div sum_f_nonneg, Real.sqrt_div sum_g_nonneg]
        rw [div_mul_div_comm]
        congr 1
        rw [mul_comm, ← Real.sqrt_mul (Nat.cast_nonneg _)]
        rw [← sq, Real.sqrt_sq (le_of_lt card_pos)]
      _ = Real.sqrt (avg (fun S => f S * f S)) *
          Real.sqrt (avg (fun S => g S * g S)) := by
        unfold avg
        simp only [sq]

/-- For `0 < r < n` and `s ≤ maxDeg n r = min(r, n-r)`, the Johnson eigenvalue satisfies
`λ_s ≥ -1`.

With `λ_s = 1 - s(n - s + 1)/(r(n-r))`, this is the inequality `s(n - s + 1) ≤ 2r(n-r)`, which
follows from `s ≤ r` and `s ≤ n - r`. -/
lemma eigenval_ge_neg_one (hr : 0 < r) (hrn : r < n) (s : ℕ) (hs : s ≤ maxDeg n r) :
    -1 ≤ eigenval n r s := by
  unfold eigenval lambdaDeg maxDeg at *
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hnr_sub_pos : (0 : ℝ) < n - r := by
    have h : (r : ℝ) < n := Nat.cast_lt.mpr hrn
    linarith
  have denom_pos : (0 : ℝ) < (r : ℝ) * ((n : ℝ) - (r : ℝ)) := mul_pos hr' hnr_sub_pos
  have denom_ne_zero : (r : ℝ) * ((n : ℝ) - (r : ℝ)) ≠ 0 := ne_of_gt denom_pos
  have hs_r : s ≤ r := hs.trans (Nat.min_le_left r (n - r))
  have hs_nr : s ≤ n - r := hs.trans (Nat.min_le_right r (n - r))
  have hs_r' : (s : ℝ) ≤ r := Nat.cast_le.mpr hs_r
  have hs_nr' : (s : ℝ) ≤ (n : ℝ) - (r : ℝ) := by
    have : (s : ℝ) ≤ ((n - r : ℕ) : ℝ) := Nat.cast_le.mpr hs_nr
    simp only [Nat.cast_sub hrn.le] at this
    exact this
  -- `λ_s ≥ -1` amounts to `ns - s(s-1) ≤ 2r(n-r)`.
  have h_bound : (n : ℝ) * s - (s : ℝ) * ((s : ℝ) - 1) ≤ 2 * (r : ℝ) * ((n : ℝ) - (r : ℝ)) := by
    have h1 : (1 : ℝ) ≤ n - r := by
      have : r + 1 ≤ n := Nat.succ_le_of_lt hrn
      have : (r : ℝ) + 1 ≤ n := by exact_mod_cast this
      linarith
    have h2 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [sq_nonneg ((s : ℝ) - (r : ℝ)), sq_nonneg ((s : ℝ) - ((n : ℝ) - (r : ℝ))),
               sq_nonneg (s : ℝ), sq_nonneg (r : ℝ), sq_nonneg ((n : ℝ) - (r : ℝ))]
  rw [← sub_nonneg]
  calc 1 - ((n : ℝ) * s - (s : ℝ) * ((s : ℝ) - 1)) / ((r : ℝ) * ((n : ℝ) - (r : ℝ))) - (-1)
      = 2 - ((n : ℝ) * s - (s : ℝ) * ((s : ℝ) - 1)) / ((r : ℝ) * ((n : ℝ) - (r : ℝ))) := by ring
    _ = (2 * ((r : ℝ) * ((n : ℝ) - (r : ℝ))) - ((n : ℝ) * s - (s : ℝ) * ((s : ℝ) - 1))) /
        ((r : ℝ) * ((n : ℝ) - (r : ℝ))) := by field_simp [denom_ne_zero]
    _ ≥ 0 := by
        apply div_nonneg _ (le_of_lt denom_pos)
        linarith

/-- Contractivity of the Markov operator: for `0 < r < n`, `‖Pf‖₂² ≤ ‖f‖₂²`.

By the spectral decomposition `Pf = ∑_s λ_s f^{=s}` and orthogonality,
`‖Pf‖₂² = ∑_s λ_s² ‖f^{=s}‖₂²`; since `|λ_s| ≤ 1`, this is at most `∑_s ‖f^{=s}‖₂² = ‖f‖₂²`
(Parseval). -/
lemma l2NormSq_markovOp_le (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ) :
    l2NormSq (markovOp f) ≤ l2NormSq f := by
  -- `λ_s² ≤ 1`: `λ_s ≤ 1`, and `λ_s ≥ -1` by `eigenval_ge_neg_one`.
  have eigenval_sq_le_one : ∀ s ∈ Finset.range (maxDeg n r + 1),
      (eigenval n r s)^2 ≤ 1 := by
    intro s hs
    have hs_le : s ≤ maxDeg n r := by
      have : s < maxDeg n r + 1 := Finset.mem_range.mp hs
      omega
    have upper : eigenval n r s ≤ 1 := by
      by_cases h_s_zero : s = 0
      · rw [h_s_zero, eigenval_zero_eq_one]
      · -- `0 < s`: `λ_s < λ_0 = 1`.
        have h_s_pos : 0 < s := Nat.pos_of_ne_zero h_s_zero
        have h_strict : eigenval n r s < 1 := by
          calc eigenval n r s
              < eigenval n r 0 := lambdaDeg_lt_of_lt hr hrn 0 s h_s_pos hs_le
            _ = 1 := eigenval_zero_eq_one
        exact le_of_lt h_strict
    have lower : -1 ≤ eigenval n r s := eigenval_ge_neg_one hr hrn s hs_le
    have h_abs : |eigenval n r s| ≤ 1 := abs_le.mpr ⟨lower, upper⟩
    calc (eigenval n r s)^2
        = |eigenval n r s|^2 := (sq_abs _).symm
      _ ≤ 1^2 := by
        have : |eigenval n r s| * |eigenval n r s| ≤ 1 * 1 := by
          apply mul_le_mul h_abs h_abs (abs_nonneg _) (by linarith)
        convert this using 2 <;> ring
      _ = 1 := one_pow 2

  -- `Pf = ∑_s λ_s f^{=s}`.
  have h_complete : f = fun S => ∑ s ∈ Finset.range (maxDeg n r + 1), degreeProj s f S :=
    degreeProj_complete hr hrn f

  have h_Pf : markovOp f = fun S => ∑ s ∈ Finset.range (maxDeg n r + 1),
                eigenval n r s * degreeProj s f S := by
    ext S
    rw [h_complete]
    simp only [markovOp_def]
    have sum_comm : ∑ ab ∈ (transitions S).attach, ∑ s ∈ Finset.range (maxDeg n r + 1), degreeProj s f (step S ab.1.1 ab.1.2 ab.2) =
                    ∑ s ∈ Finset.range (maxDeg n r + 1), ∑ ab ∈ (transitions S).attach, degreeProj s f (step S ab.1.1 ab.1.2 ab.2) := by
      rw [Finset.sum_comm]
    rw [sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    have hs_le : s ≤ maxDeg n r := by
      have : s < maxDeg n r + 1 := Finset.mem_range.mp hs
      omega
    have h_lhs : ((r : ℝ) * ((n : ℝ) - (r : ℝ)))⁻¹ *
                 ∑ ab ∈ (transitions S).attach, degreeProj s f (step S ab.1.1 ab.1.2 ab.2) =
                 markovOp (degreeProj s f) S := by rfl
    rw [h_lhs]
    have h_markov_proj := markovOp_degreeProj hr hrn s hs_le f
    rw [congr_fun h_markov_proj S]
    congr 1
    rw [← h_complete]

  -- `‖Pf‖₂² = ∑_s λ_s² ‖f^{=s}‖₂²` by orthogonality.
  rw [l2NormSq, h_Pf, l2Inner_sum_left]

  have h_expand : ∑ s ∈ Finset.range (maxDeg n r + 1),
      l2Inner (fun S => eigenval n r s * degreeProj s f S)
              (fun S => ∑ t ∈ Finset.range (maxDeg n r + 1), eigenval n r t * degreeProj t f S) =
      ∑ s ∈ Finset.range (maxDeg n r + 1),
        (eigenval n r s)^2 * l2NormSq (degreeProj s f) := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [l2Inner_smul_left, l2Inner_sum_right]
    rw [Finset.sum_eq_single s]
    · rw [l2Inner_smul_right, l2NormSq]
      ring
    · intro t ht hts
      rw [l2Inner_smul_right, mul_eq_zero]
      right
      have hs_le : s ≤ maxDeg n r := by
        have : s < maxDeg n r + 1 := Finset.mem_range.mp hs
        omega
      have ht_le : t ≤ maxDeg n r := by
        have : t < maxDeg n r + 1 := Finset.mem_range.mp ht
        omega
      exact l2Inner_degreeProj_orthog hr hrn s t hts.symm hs_le ht_le f f
    · intro hs_out
      exfalso
      exact hs_out hs

  rw [h_expand]

  -- `λ_s² ≤ 1` and Parseval.
  calc ∑ s ∈ Finset.range (maxDeg n r + 1), (eigenval n r s)^2 * l2NormSq (degreeProj s f)
      ≤ ∑ s ∈ Finset.range (maxDeg n r + 1), 1 * l2NormSq (degreeProj s f) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_right (eigenval_sq_le_one s hs)
        unfold l2NormSq l2Inner avg
        apply div_nonneg
        · apply Finset.sum_nonneg
          intro S _
          exact mul_self_nonneg _
        · exact Nat.cast_nonneg _
    _ = ∑ s ∈ Finset.range (maxDeg n r + 1), l2NormSq (degreeProj s f) := by
      simp only [one_mul]
    _ = l2NormSq f := (parseval_slice hr hrn f).symm

/-- `⟨f, Pf⟩ - ⟨g, Pg⟩ = ⟨f, P(f - g)⟩ + ⟨f - g, Pg⟩`. -/
lemma l2Inner_diff_expand (f g : Slice n r → ℝ) :
    l2Inner f (markovOp f) - l2Inner g (markovOp g) =
    l2Inner f (markovOp (fun S => f S - g S)) + l2Inner (fun S => f S - g S) (markovOp g) := by
  have P_linear : ∀ (h₁ h₂ : Slice n r → ℝ) (S : Slice n r),
      markovOp (fun T => h₁ T + h₂ T) S = markovOp h₁ S + markovOp h₂ S := by
    intro h₁ h₂ S
    simp only [markovOp_def, mul_add, Finset.sum_add_distrib]
  unfold l2Inner avg
  rw [show (∑ S, f S * markovOp f S) / ↑(Fintype.card (Slice n r)) -
          (∑ S, g S * markovOp g S) / ↑(Fintype.card (Slice n r)) =
          ((∑ S, f S * markovOp f S) - (∑ S, g S * markovOp g S)) / ↑(Fintype.card (Slice n r))
      from (sub_div _ _ _).symm]
  rw [show (∑ S, f S * markovOp (fun S => f S - g S) S) / ↑(Fintype.card (Slice n r)) +
          (∑ S, (fun S => f S - g S) S * markovOp g S) / ↑(Fintype.card (Slice n r)) =
          ((∑ S, f S * markovOp (fun S => f S - g S) S) + (∑ S, (f S - g S) * markovOp g S)) /
            ↑(Fintype.card (Slice n r))
      from (add_div _ _ _).symm]
  congr 1
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  funext S
  -- f·Pf - g·Pg = f·P(f-g+g) - g·P(g)
  --             = f·(P(f-g) + Pg) - g·Pg
  --             = f·P(f-g) + f·Pg - g·Pg
  --             = f·P(f-g) + (f-g)·Pg
  calc f S * markovOp f S - g S * markovOp g S
      = f S * markovOp (fun T => (f T - g T) + g T) S - g S * markovOp g S := by
          have h_eq : markovOp f S = markovOp (fun T => (f T - g T) + g T) S := by
            congr 1
            funext T
            ring
          rw [h_eq]
    _ = f S * (markovOp (fun T => f T - g T) S + markovOp g S) - g S * markovOp g S := by
          rw [P_linear]
    _ = f S * markovOp (fun T => f T - g T) S + (f S - g S) * markovOp g S := by
          ring

/-- For `0 < r < n` and `0 ≤ ρ ≤ 1`, regularization does not increase the `L²` norm:
`‖regularize ρ d f‖₂² ≤ ‖f‖₂²`.

By orthogonality `‖regularize ρ d f‖₂² = ∑_{s ≤ min(d, maxDeg)} ρ^{2s} ‖f^{=s}‖₂²`, which is at
most `∑_s ‖f^{=s}‖₂² = ‖f‖₂²` (Parseval). -/
lemma l2NormSq_regularize_le (hr : 0 < r) (hrn : r < n)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (d : ℕ) (f : Slice n r → ℝ) :
    l2NormSq (regularize ρ d f) ≤ l2NormSq f := by

  unfold regularize
  rw [l2NormSq]

  -- Pythagoras: cross terms vanish by orthogonality.
  have pythagorean : l2Inner
      (fun S => ∑ s ∈ Finset.range (min (d + 1) (maxDeg n r + 1)), ρ^s * degreeProj s f S)
      (fun S => ∑ s ∈ Finset.range (min (d + 1) (maxDeg n r + 1)), ρ^s * degreeProj s f S) =
      ∑ s ∈ Finset.range (min (d + 1) (maxDeg n r + 1)), ρ^(2*s) * l2NormSq (degreeProj s f) := by
    let M := min (d + 1) (maxDeg n r + 1)
    rw [l2Inner_sum_left]
    apply Finset.sum_congr rfl
    intro s hs
    rw [l2Inner_smul_left, l2Inner_sum_right]
    -- Cross terms vanish by orthogonality
    have diag_only : ∑ t ∈ Finset.range M, l2Inner (degreeProj s f) (fun S => ρ^t * degreeProj t f S) =
        l2Inner (degreeProj s f) (fun S => ρ^s * degreeProj s f S) := by
      rw [Finset.sum_eq_single s]
      · intro t ht hts
        rw [l2Inner_smul_right, mul_eq_zero]; right
        have hs_le : s ≤ maxDeg n r := by
          have hs' : s < M := Finset.mem_range.mp hs
          omega
        have ht_le : t ≤ maxDeg n r := by
          have ht' : t < M := Finset.mem_range.mp ht
          omega
        exact l2Inner_degreeProj_orthog hr hrn s t hts.symm hs_le ht_le f f
      · intro hs_not
        exact absurd hs hs_not
    rw [diag_only, l2Inner_smul_right, l2NormSq]
    rw [show ρ ^ s * (ρ ^ s * l2Inner (degreeProj s f) (degreeProj s f)) =
        ρ^(2*s) * l2Inner (degreeProj s f) (degreeProj s f) by
      rw [← mul_assoc, ← pow_add]
      ring_nf]

  rw [pythagorean]

  -- Compare with Parseval for `f`.
  have parseval := parseval_slice hr hrn f
  rw [parseval]

  by_cases hd : maxDeg n r ≤ d
  · -- `maxDeg ≤ d`: the same range, and `ρ^{2s} ≤ 1`.
    have h_min : min (d + 1) (maxDeg n r + 1) = maxDeg n r + 1 := by omega
    rw [h_min]
    apply Finset.sum_le_sum
    intro s hs
    have hnorm_nonneg : 0 ≤ l2NormSq (degreeProj s f) := by
      unfold l2NormSq l2Inner avg
      apply div_nonneg
      · apply Finset.sum_nonneg; intro S _; exact mul_self_nonneg _
      · exact Nat.cast_nonneg _
    calc ρ^(2*s) * l2NormSq (degreeProj s f)
        ≤ 1 * l2NormSq (degreeProj s f) := by
          apply mul_le_mul_of_nonneg_right _ hnorm_nonneg
          by_cases hρ_eq : ρ = 1
          · simp [hρ_eq]
          · have hρ_lt : ρ < 1 := lt_of_le_of_ne hρ1 hρ_eq
            by_cases hs0 : s = 0
            · simp [hs0]
            · have ρ_pow_lt : ρ^s < 1 := pow_lt_one₀ hρ hρ_lt hs0
              have ρ_pow_nonneg : 0 ≤ ρ^s := pow_nonneg hρ s
              have h_eq : ρ^(2*s) = (ρ^s) * (ρ^s) := by
                rw [show 2 * s = s + s by omega, ← pow_add]
              rw [h_eq]
              nlinarith [sq_nonneg (ρ^s)]
      _ = l2NormSq (degreeProj s f) := one_mul _
  · -- `d < maxDeg`: fewer nonnegative terms, each with `ρ^{2s} ≤ 1`.
    push Not at hd
    have h_min : min (d + 1) (maxDeg n r + 1) = d + 1 := by omega
    rw [h_min]
    calc ∑ s ∈ Finset.range (d + 1), ρ^(2*s) * l2NormSq (degreeProj s f)
        ≤ ∑ s ∈ Finset.range (d + 1), l2NormSq (degreeProj s f) := by
          apply Finset.sum_le_sum
          intro s hs
          have hnorm_nonneg : 0 ≤ l2NormSq (degreeProj s f) := by
            unfold l2NormSq l2Inner avg
            apply div_nonneg
            · apply Finset.sum_nonneg; intro S _; exact mul_self_nonneg _
            · exact Nat.cast_nonneg _
          calc ρ^(2*s) * l2NormSq (degreeProj s f)
              ≤ 1 * l2NormSq (degreeProj s f) := by
                apply mul_le_mul_of_nonneg_right _ hnorm_nonneg
                by_cases hρ_eq : ρ = 1
                · simp [hρ_eq]
                · have hρ_lt : ρ < 1 := lt_of_le_of_ne hρ1 hρ_eq
                  by_cases hs0 : s = 0
                  · simp [hs0]
                  · have ρ_pow_lt : ρ^s < 1 := pow_lt_one₀ hρ hρ_lt hs0
                    have ρ_pow_nonneg : 0 ≤ ρ^s := pow_nonneg hρ s
                    have h_eq : ρ^(2*s) = (ρ^s) * (ρ^s) := by
                      rw [show 2 * s = s + s by omega, ← pow_add]
                    rw [h_eq]
                    nlinarith [sq_nonneg (ρ^s)]
            _ = l2NormSq (degreeProj s f) := one_mul _
      _ ≤ ∑ s ∈ Finset.range (maxDeg n r + 1), l2NormSq (degreeProj s f) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro s hs
            have : s < d + 1 := Finset.mem_range.mp hs
            have : s < maxDeg n r + 1 := by omega
            exact Finset.mem_range.mpr this
          · intro s _ _
            unfold l2NormSq l2Inner avg
            apply div_nonneg
            · apply Finset.sum_nonneg; intro S _; exact mul_self_nonneg _
            · exact Nat.cast_nonneg _

/-- For `0 < r < n` and `0 ≤ ρ ≤ 1`, regularization changes the noise stability `⟨f, Pf⟩` by at
most `2 ‖f‖₂ ‖f - g‖₂`, where `g = regularize ρ d f`.

The proof expands `⟨f, Pf⟩ - ⟨g, Pg⟩ = ⟨f, P(f-g)⟩ + ⟨f-g, Pg⟩` and applies Cauchy–Schwarz,
`‖Pu‖₂ ≤ ‖u‖₂` and `‖g‖₂ ≤ ‖f‖₂`. -/
lemma noiseStability_regularize (hr : 0 < r) (hrn : r < n)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (d : ℕ) (f : Slice n r → ℝ) :
    |l2Inner f (markovOp f) - l2Inner (regularize ρ d f) (markovOp (regularize ρ d f))| ≤
      2 * Real.sqrt (l2NormSq f) * Real.sqrt (l2NormSq (fun S => f S - regularize ρ d f S)) := by

  set g := regularize ρ d f
  set h := fun S => f S - g S

  have expand : l2Inner f (markovOp f) - l2Inner g (markovOp g) =
      l2Inner f (markovOp h) + l2Inner h (markovOp g) :=
    l2Inner_diff_expand f g

  calc |l2Inner f (markovOp f) - l2Inner g (markovOp g)|
      = |l2Inner f (markovOp h) + l2Inner h (markovOp g)| := by
        rw [expand]
      _ ≤ |l2Inner f (markovOp h)| + |l2Inner h (markovOp g)| := by
        grind [abs_sub_abs_le_abs_sub]
      _ ≤ Real.sqrt (l2NormSq f) * Real.sqrt (l2NormSq (markovOp h)) +
          Real.sqrt (l2NormSq h) * Real.sqrt (l2NormSq (markovOp g)) := by
        gcongr
        · exact abs_l2Inner_le (le_of_lt hrn) f (markovOp h)
        · exact abs_l2Inner_le (le_of_lt hrn) h (markovOp g)
      _ ≤ Real.sqrt (l2NormSq f) * Real.sqrt (l2NormSq h) +
          Real.sqrt (l2NormSq h) * Real.sqrt (l2NormSq g) := by
        gcongr
        · exact l2NormSq_markovOp_le hr hrn h
        · exact l2NormSq_markovOp_le hr hrn g
      _ = Real.sqrt (l2NormSq h) * (Real.sqrt (l2NormSq f) + Real.sqrt (l2NormSq g)) := by
        ring
      _ ≤ Real.sqrt (l2NormSq h) * (Real.sqrt (l2NormSq f) + Real.sqrt (l2NormSq f)) := by
        gcongr
        exact l2NormSq_regularize_le hr hrn ρ hρ hρ1 d f
      _ = 2 * Real.sqrt (l2NormSq f) * Real.sqrt (l2NormSq h) := by
        ring

/-- Triangle inequality for the `L²` norm: `‖f + g‖₂ ≤ ‖f‖₂ + ‖g‖₂`. -/
lemma l2NormSq_add_le (hrn : r ≤ n) (f g : Slice n r → ℝ) :
    Real.sqrt (l2NormSq (fun S => f S + g S)) ≤
      Real.sqrt (l2NormSq f) + Real.sqrt (l2NormSq g) := by
  -- `‖f + g‖₂² = ‖f‖₂² + 2⟨f, g⟩ + ‖g‖₂² ≤ (‖f‖₂ + ‖g‖₂)²` by Cauchy–Schwarz.

  set a := l2NormSq f
  set b := l2NormSq g
  set c := l2NormSq (fun S => f S + g S)

  -- `c = a + 2⟨f, g⟩ + b`.
  have c_expand : c = a + 2 * l2Inner f g + b := by
    simp only [c, a, b, l2NormSq, l2Inner, avg]
    have sum_expand : (∑ S : Slice n r, (f S + g S) * (f S + g S)) =
                      (∑ S : Slice n r, f S * f S) + 2 * (∑ S : Slice n r, f S * g S) +
                      (∑ S : Slice n r, g S * g S) := by
      conv_lhs =>
        arg 2; ext S
        rw [show (f S + g S) * (f S + g S) = f S * f S + 2 * (f S * g S) + g S * g S by ring]
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    rw [sum_expand]
    field_simp

  have cs : l2Inner f g ≤ Real.sqrt a * Real.sqrt b := by
    have := abs_l2Inner_le hrn f g
    exact le_of_abs_le this

  have c_bound : c ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [c_expand]
    have ha : 0 ≤ a := by
      simp only [a, l2NormSq, l2Inner, avg]
      apply div_nonneg
      · apply Finset.sum_nonneg; intro S _; exact mul_self_nonneg _
      · exact Nat.cast_nonneg _
    have hb : 0 ≤ b := by
      simp only [b, l2NormSq, l2Inner, avg]
      apply div_nonneg
      · apply Finset.sum_nonneg; intro S _; exact mul_self_nonneg _
      · exact Nat.cast_nonneg _
    calc a + 2 * l2Inner f g + b
        ≤ a + 2 * (Real.sqrt a * Real.sqrt b) + b := by linarith [cs]
        _ = (Real.sqrt a + Real.sqrt b) ^ 2 := by
          rw [add_sq]
          simp only [Real.sq_sqrt ha, Real.sq_sqrt hb]
          ring

  have hc : 0 ≤ c := by
    simp only [c, l2NormSq, l2Inner, avg]
    apply div_nonneg
    · apply Finset.sum_nonneg; intro S _; exact mul_self_nonneg _
    · exact Nat.cast_nonneg _
  have hrhs : 0 ≤ Real.sqrt a + Real.sqrt b := by
    apply add_nonneg <;> apply Real.sqrt_nonneg
  simp only [c, a, b]
  calc Real.sqrt (l2NormSq (fun S => f S + g S))
      ≤ Real.sqrt ((Real.sqrt (l2NormSq f) + Real.sqrt (l2NormSq g)) ^ 2) := by
        apply Real.sqrt_le_sqrt
        convert c_bound using 1
      _ = Real.sqrt (l2NormSq f) + Real.sqrt (l2NormSq g) := by
        rw [Real.sqrt_sq]
        apply add_nonneg <;> apply Real.sqrt_nonneg

/-- `‖f‖₂² - ‖g‖₂² = ⟨f + g, f - g⟩`. -/
lemma l2NormSq_diff_eq_l2Inner_sum_diff (f g : Slice n r → ℝ) :
    l2NormSq f - l2NormSq g = l2Inner (fun S => f S + g S) (fun S => f S - g S) := by
  unfold l2NormSq l2Inner avg
  simp only
  rw [div_sub_div_same]
  congr 1
  have lhs_eq : (∑ S : Slice n r, f S * f S) - (∑ S : Slice n r, g S * g S) =
                ∑ S : Slice n r, (f S * f S - g S * g S) := by
    rw [← Finset.sum_sub_distrib]
  have rhs_eq : ∑ S : Slice n r, (f S + g S) * (f S - g S) =
                ∑ S : Slice n r, (f S * f S - g S * g S) := by
    congr 1
    ext S
    ring
  rw [lhs_eq, rhs_eq]

/-- For `0 < r < n` and `0 ≤ ρ ≤ 1`, regularization changes the Dirichlet energy by at most
`4 ‖f‖₂ ‖f - g‖₂`, where `g = regularize ρ d f`.

By the Dirichlet identity, `E(f) - E(g) = (‖f‖₂² - ‖g‖₂²) - (⟨f, Pf⟩ - ⟨g, Pg⟩)`. The second
term is bounded by `noiseStability_regularize`; the first equals `⟨f + g, f - g⟩` and is at most
`2 ‖f‖₂ ‖f - g‖₂`. -/
lemma energy_regularize (hr : 0 < r) (hrn : r < n)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (d : ℕ) (f : Slice n r → ℝ) :
    |energy f - energy (regularize ρ d f)| ≤
      4 * Real.sqrt (l2NormSq f) * Real.sqrt (l2NormSq (fun S => f S - regularize ρ d f S)) := by
  set g := regularize ρ d f
  set h := fun S => f S - g S

  -- Dirichlet identity: `E(u) = ‖u‖₂² - ⟨u, Pu⟩`.
  have energy_f : energy f = l2NormSq f - l2Inner f (markovOp f) := by
    have dir := dirichlet_identity hr hrn f
    rw [dir]
    unfold l2NormSq l2Inner avg
    simp only
    have card_pos : (0 : ℝ) < Fintype.card (Slice n r) := by
      exact Nat.cast_pos.mpr (card_slice_pos (Nat.le_of_lt hrn))
    rw [div_sub_div_same]
    congr 1
    have : (∑ S : Slice n r, f S * (f S - markovOp f S)) =
           (∑ S : Slice n r, f S * f S) - (∑ S : Slice n r, f S * markovOp f S) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    exact this

  have energy_g : energy g = l2NormSq g - l2Inner g (markovOp g) := by
    have dir := dirichlet_identity hr hrn g
    rw [dir]
    unfold l2NormSq l2Inner avg
    simp only
    have card_pos : (0 : ℝ) < Fintype.card (Slice n r) := by
      exact Nat.cast_pos.mpr (card_slice_pos (Nat.le_of_lt hrn))
    rw [div_sub_div_same]
    congr 1
    have : (∑ S : Slice n r, g S * (g S - markovOp g S)) =
           (∑ S : Slice n r, g S * g S) - (∑ S : Slice n r, g S * markovOp g S) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    exact this

  have diff_eq : energy f - energy g =
      (l2NormSq f - l2NormSq g) - (l2Inner f (markovOp f) - l2Inner g (markovOp g)) := by
    rw [energy_f, energy_g]
    ring

  calc |energy f - energy g|
      = |(l2NormSq f - l2NormSq g) - (l2Inner f (markovOp f) - l2Inner g (markovOp g))| := by
        rw [diff_eq]
      _ ≤ |l2NormSq f - l2NormSq g| + |l2Inner f (markovOp f) - l2Inner g (markovOp g)| := by
        apply abs_sub
      _ ≤ |l2NormSq f - l2NormSq g| +
          2 * Real.sqrt (l2NormSq f) * Real.sqrt (l2NormSq h) := by
        gcongr
        exact noiseStability_regularize hr hrn ρ hρ hρ1 d f
      _ ≤ 2 * Real.sqrt (l2NormSq f) * Real.sqrt (l2NormSq h) +
          2 * Real.sqrt (l2NormSq f) * Real.sqrt (l2NormSq h) := by
        gcongr
        -- `‖f‖₂² - ‖g‖₂² = ⟨f + g, f - g⟩`, Cauchy–Schwarz and `‖f + g‖₂ ≤ 2‖f‖₂`.
        rw [l2NormSq_diff_eq_l2Inner_sum_diff]
        calc |l2Inner (fun S => f S + g S) (fun S => f S - g S)|
            ≤ Real.sqrt (l2NormSq (fun S => f S + g S)) * Real.sqrt (l2NormSq h) := by
              exact abs_l2Inner_le (Nat.le_of_lt hrn) _ _
            _ ≤ (Real.sqrt (l2NormSq f) + Real.sqrt (l2NormSq g)) * Real.sqrt (l2NormSq h) := by
              gcongr
              exact l2NormSq_add_le (Nat.le_of_lt hrn) f g
            _ ≤ 2 * Real.sqrt (l2NormSq f) * Real.sqrt (l2NormSq h) := by
              have hg_le_f : Real.sqrt (l2NormSq g) ≤ Real.sqrt (l2NormSq f) := by
                apply Real.sqrt_le_sqrt
                exact l2NormSq_regularize_le hr hrn ρ hρ hρ1 d f
              calc (Real.sqrt (l2NormSq f) + Real.sqrt (l2NormSq g)) * Real.sqrt (l2NormSq h)
                  ≤ (Real.sqrt (l2NormSq f) + Real.sqrt (l2NormSq f)) * Real.sqrt (l2NormSq h) := by
                    gcongr
                  _ = 2 * Real.sqrt (l2NormSq f) * Real.sqrt (l2NormSq h) := by ring
      _ = 4 * Real.sqrt (l2NormSq f) * Real.sqrt (l2NormSq h) := by ring


end Slice.Fourier
