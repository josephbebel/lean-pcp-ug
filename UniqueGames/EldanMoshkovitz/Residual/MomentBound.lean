import UniqueGames.EldanMoshkovitz.Residual.Factorization

open MeasureTheory ProbabilityTheory

/-!
# The scalar §6.3 residual moment bound

In §6.3 of Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games*, squaring
the radial argument estimate produces the `q = 2`, `q = 4` and `q = 6` inverse-radial moments
with coefficients `θ₁⁴`, `2 θ₁²` and `1`. This file proves the dimension arithmetic that turns
the three normalized moments into the paper's `C_k (θ₁⁴ + 1/n²)` bound: first for abstract
nonnegative moments (`scalar_residual_moment_bound`), then for the factorized product integrals,
using the identities `integral_eq24_second_weight_mul_gaussianPi_inverse_sq_mul_eq` and its
fourth- and sixth-power analogues (`factorized_residual_moment_bound`).
-/

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-- For `n ≥ 16` and nonnegative `M2, M4, M6`,
`n (M2 θ⁴/(n - 4) + 2 M4 θ²/((n - 4)(n - 6)) + M6/((n - 4)(n - 6)(n - 8)))
≤ (2 M2 + 4 M4 + 8 M6)(θ⁴ + 1/n²)`. -/
theorem scalar_residual_moment_bound {n θ M2 M4 M6 : ℝ} (hn : 16 ≤ n)
    (hM2 : 0 ≤ M2) (hM4 : 0 ≤ M4) (hM6 : 0 ≤ M6) :
    n * (M2 * θ ^ 4 / (n - 4) +
        2 * M4 * θ ^ 2 / ((n - 4) * (n - 6)) +
        M6 / ((n - 4) * (n - 6) * (n - 8))) ≤
      (2 * M2 + 4 * M4 + 8 * M6) * (θ ^ 4 + 1 / n ^ 2) := by
  have hn0 : 0 < n := by linarith
  have hn4 : 0 < n - 4 := by linarith
  have hn6 : 0 < n - 6 := by linarith
  have hn8 : 0 < n - 8 := by linarith
  have hden4 : 0 < (n - 4) * (n - 6) := mul_pos hn4 hn6
  have hden6 : 0 < (n - 4) * (n - 6) * (n - 8) := mul_pos hden4 hn8
  have hratio2 : n / (n - 4) ≤ 2 := by
    apply (div_le_iff₀ hn4).2
    nlinarith
  have hhalf4 : n / 2 ≤ n - 4 := by linarith
  have hhalf6 : n / 2 ≤ n - 6 := by linarith
  have hprod4 : (n / 2) * (n / 2) ≤ (n - 4) * (n - 6) := by
    exact mul_le_mul hhalf4 hhalf6 (by positivity) (by linarith)
  have hratio4 : n / ((n - 4) * (n - 6)) ≤ 4 / n := by
    apply (div_le_iff₀ hden4).2
    field_simp [ne_of_gt hn0]
    nlinarith [hprod4]
  have hhalf8 : n / 2 ≤ n - 8 := by linarith
  have hprod6 : (n / 2) * (n / 2) * (n / 2) ≤
      (n - 4) * (n - 6) * (n - 8) := by
    exact mul_le_mul hprod4 hhalf8 (by positivity) (by linarith)
  have hratio6 : n / ((n - 4) * (n - 6) * (n - 8)) ≤ 8 / n ^ 2 := by
    apply (div_le_iff₀ hden6).2
    field_simp [ne_of_gt hn0]
    nlinarith [hprod6]
  have hθ4 : 0 ≤ θ ^ 4 := by positivity
  have hA2 : 0 ≤ M2 * θ ^ 4 := mul_nonneg hM2 hθ4
  have hA4 : 0 ≤ 2 * M4 * θ ^ 2 := by positivity
  have hmix : 2 * θ ^ 2 / n ≤ θ ^ 4 + 1 / n ^ 2 := by
    have hsq : 0 ≤ (θ ^ 2 - 1 / n) ^ 2 := sq_nonneg _
    calc
      2 * θ ^ 2 / n = 2 * θ ^ 2 * (1 / n) := by ring
      _ ≤ θ ^ 4 + (1 / n) ^ 2 := by nlinarith
      _ = θ ^ 4 + 1 / n ^ 2 := by
        field_simp [ne_of_gt hn0]
  have hsecond : n * (M2 * θ ^ 4 / (n - 4)) ≤ 2 * M2 * θ ^ 4 := by
    calc
      n * (M2 * θ ^ 4 / (n - 4)) = (M2 * θ ^ 4) * (n / (n - 4)) := by
        field_simp [ne_of_gt hn4]
      _ ≤ (M2 * θ ^ 4) * 2 :=
        mul_le_mul_of_nonneg_left hratio2 hA2
      _ = 2 * M2 * θ ^ 4 := by ring
  have hcross : n * (2 * M4 * θ ^ 2 / ((n - 4) * (n - 6))) ≤
      4 * M4 * (θ ^ 4 + 1 / n ^ 2) := by
    calc
      n * (2 * M4 * θ ^ 2 / ((n - 4) * (n - 6))) =
          (2 * M4 * θ ^ 2) * (n / ((n - 4) * (n - 6))) := by
        field_simp [ne_of_gt hden4]
      _ ≤ (2 * M4 * θ ^ 2) * (4 / n) :=
        mul_le_mul_of_nonneg_left hratio4 hA4
      _ = 4 * M4 * (2 * θ ^ 2 / n) := by ring
      _ ≤ 4 * M4 * (θ ^ 4 + 1 / n ^ 2) :=
        mul_le_mul_of_nonneg_left hmix (by positivity)
  have hthird : n * (M6 / ((n - 4) * (n - 6) * (n - 8))) ≤
      8 * M6 / n ^ 2 := by
    calc
      n * (M6 / ((n - 4) * (n - 6) * (n - 8))) =
          M6 * (n / ((n - 4) * (n - 6) * (n - 8))) := by
        field_simp [ne_of_gt hden6]
      _ ≤ M6 * (8 / n ^ 2) :=
        mul_le_mul_of_nonneg_left hratio6 hM6
      _ = 8 * M6 / n ^ 2 := by ring
  calc
    n * (M2 * θ ^ 4 / (n - 4) +
        2 * M4 * θ ^ 2 / ((n - 4) * (n - 6)) +
        M6 / ((n - 4) * (n - 6) * (n - 8))) ≤
        2 * M2 * θ ^ 4 + 4 * M4 * (θ ^ 4 + 1 / n ^ 2) +
          8 * M6 / n ^ 2 := by
      linarith
    _ ≤ (2 * M2 + 4 * M4 + 8 * M6) * (θ ^ 4 + 1 / n ^ 2) := by
      have hinv : 0 ≤ 1 / n ^ 2 := by positivity
      have hM2inv : 0 ≤ 2 * M2 * (1 / n ^ 2) := by positivity
      have hM6theta : 0 ≤ 8 * M6 * θ ^ 4 := by positivity
      calc
        2 * M2 * θ ^ 4 + 4 * M4 * (θ ^ 4 + 1 / n ^ 2) + 8 * M6 / n ^ 2 ≤
            2 * M2 * θ ^ 4 + 4 * M4 * (θ ^ 4 + 1 / n ^ 2) + 8 * M6 / n ^ 2 +
              (2 * M2 * (1 / n ^ 2) + 8 * M6 * θ ^ 4) := by
          linarith
        _ = (2 * M2 + 4 * M4 + 8 * M6) * (θ ^ 4 + 1 / n ^ 2) := by ring

/-- The residual moment bound in product-integral form: for `N ≥ 14`, `(N + 2)` times
`θ⁴ P₂ + 2 θ² P₄ + P₆` is at most `(2 M₂ + 4 M₄ + 8 M₆)(θ⁴ + 1/(N + 2)²)`, where
`P_m = 𝔼[|Γ₁|^m (2 + |Γ₁|)^(16k) |Γ₃|^(-m)]` over `γ × γᴺ` and
`M_m = 𝔼[|Γ₁|^m (2 + |Γ₁|)^(16k)]`. -/
theorem factorized_residual_moment_bound {N k : ℕ} (hN : 14 ≤ N) (θ : ℝ) :
    ((N : ℝ) + 2) *
        (θ ^ 4 *
            (∫ z : ℝ × (Fin N → ℝ),
              |z.1| ^ (2 : ℕ) * (2 + |z.1|) ^ (16 * k) *
                ‖(WithLp.toLp 2 z.2 : EuclideanSpace ℝ (Fin N))‖ ^ (-(2 : ℝ))
              ∂((gaussianReal 0 1).prod (_root_.gaussianPi N))) +
          2 * θ ^ 2 *
            (∫ z : ℝ × (Fin N → ℝ),
              |z.1| ^ (4 : ℕ) * (2 + |z.1|) ^ (16 * k) *
                ‖(WithLp.toLp 2 z.2 : EuclideanSpace ℝ (Fin N))‖ ^ (-(4 : ℝ))
              ∂((gaussianReal 0 1).prod (_root_.gaussianPi N))) +
          (∫ z : ℝ × (Fin N → ℝ),
            |z.1| ^ (6 : ℕ) * (2 + |z.1|) ^ (16 * k) *
              ‖(WithLp.toLp 2 z.2 : EuclideanSpace ℝ (Fin N))‖ ^ (-(6 : ℝ))
            ∂((gaussianReal 0 1).prod (_root_.gaussianPi N)))) ≤
      (2 * (∫ x : ℝ, |x| ^ (2 : ℕ) * (2 + |x|) ^ (16 * k)
          ∂(gaussianReal 0 1)) +
        4 * (∫ x : ℝ, |x| ^ (4 : ℕ) * (2 + |x|) ^ (16 * k)
          ∂(gaussianReal 0 1)) +
        8 * (∫ x : ℝ, |x| ^ (6 : ℕ) * (2 + |x|) ^ (16 * k)
          ∂(gaussianReal 0 1))) *
        (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) := by
  let M2 : ℝ := ∫ x : ℝ, |x| ^ (2 : ℕ) * (2 + |x|) ^ (16 * k)
    ∂(gaussianReal 0 1)
  let M4 : ℝ := ∫ x : ℝ, |x| ^ (4 : ℕ) * (2 + |x|) ^ (16 * k)
    ∂(gaussianReal 0 1)
  let M6 : ℝ := ∫ x : ℝ, |x| ^ (6 : ℕ) * (2 + |x|) ^ (16 * k)
    ∂(gaussianReal 0 1)
  let P2 : ℝ := ∫ z : ℝ × (Fin N → ℝ),
    |z.1| ^ (2 : ℕ) * (2 + |z.1|) ^ (16 * k) *
      ‖(WithLp.toLp 2 z.2 : EuclideanSpace ℝ (Fin N))‖ ^ (-(2 : ℝ))
    ∂((gaussianReal 0 1).prod (_root_.gaussianPi N))
  let P4 : ℝ := ∫ z : ℝ × (Fin N → ℝ),
    |z.1| ^ (4 : ℕ) * (2 + |z.1|) ^ (16 * k) *
      ‖(WithLp.toLp 2 z.2 : EuclideanSpace ℝ (Fin N))‖ ^ (-(4 : ℝ))
    ∂((gaussianReal 0 1).prod (_root_.gaussianPi N))
  let P6 : ℝ := ∫ z : ℝ × (Fin N → ℝ),
    |z.1| ^ (6 : ℕ) * (2 + |z.1|) ^ (16 * k) *
      ‖(WithLp.toLp 2 z.2 : EuclideanSpace ℝ (Fin N))‖ ^ (-(6 : ℝ))
    ∂((gaussianReal 0 1).prod (_root_.gaussianPi N))
  change ((N : ℝ) + 2) * (θ ^ 4 * P2 + 2 * θ ^ 2 * P4 + P6) ≤
    (2 * M2 + 4 * M4 + 8 * M6) * (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2)
  have hN3 : 3 ≤ N := by omega
  have hN5 : 5 ≤ N := by omega
  have hN7 : 7 ≤ N := by omega
  have hN2pos : 0 < (N : ℝ) - 2 := by
    have hN' : (14 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN4pos : 0 < (N : ℝ) - 4 := by
    have hN' : (14 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN6pos : 0 < (N : ℝ) - 6 := by
    have hN' : (14 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hden4pos : 0 < ((N : ℝ) - 2) * ((N : ℝ) - 4) :=
    mul_pos hN2pos hN4pos
  have hden6pos : 0 < ((N : ℝ) - 2) * ((N : ℝ) - 4) * ((N : ℝ) - 6) :=
    mul_pos hden4pos hN6pos
  have hfac2 : P2 * ((N : ℝ) - 2) = M2 := by
    dsimp [P2, M2]
    exact integral_eq24_second_weight_mul_gaussianPi_inverse_sq_mul_eq hN3
  have hfac4 : P4 * (((N : ℝ) - 2) * ((N : ℝ) - 4)) = M4 := by
    dsimp [P4, M4]
    exact integral_eq24_weight_mul_gaussianPi_inverse_fourth_mul_eq hN5
  have hfac6 : P6 * (((N : ℝ) - 2) * ((N : ℝ) - 4) * ((N : ℝ) - 6)) = M6 := by
    dsimp [P6, M6]
    exact integral_eq24_sixth_weight_mul_gaussianPi_inverse_sixth_mul_eq hN7
  have hP2 : P2 = M2 / ((N : ℝ) - 2) := by
    apply (eq_div_iff (ne_of_gt hN2pos)).2
    exact hfac2
  have hP4 : P4 = M4 / (((N : ℝ) - 2) * ((N : ℝ) - 4)) := by
    apply (eq_div_iff (ne_of_gt hden4pos)).2
    exact hfac4
  have hP6 : P6 = M6 / (((N : ℝ) - 2) * ((N : ℝ) - 4) * ((N : ℝ) - 6)) := by
    apply (eq_div_iff (ne_of_gt hden6pos)).2
    exact hfac6
  have hM2 : 0 ≤ M2 := by
    dsimp [M2]
    exact integral_nonneg (fun x => by positivity)
  have hM4 : 0 ≤ M4 := by
    dsimp [M4]
    exact integral_nonneg (fun x => by positivity)
  have hM6 : 0 ≤ M6 := by
    dsimp [M6]
    exact integral_nonneg (fun x => by positivity)
  have htotal : 16 ≤ (N : ℝ) + 2 := by
    have hN' : (14 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hscalar := scalar_residual_moment_bound
    (n := (N : ℝ) + 2) (θ := θ) (M2 := M2) (M4 := M4) (M6 := M6)
    htotal hM2 hM4 hM6
  calc
    ((N : ℝ) + 2) * (θ ^ 4 * P2 + 2 * θ ^ 2 * P4 + P6) =
        ((N : ℝ) + 2) *
          (M2 * θ ^ 4 / ((N : ℝ) - 2) +
            2 * M4 * θ ^ 2 / (((N : ℝ) - 2) * ((N : ℝ) - 4)) +
            M6 / (((N : ℝ) - 2) * ((N : ℝ) - 4) * ((N : ℝ) - 6))) := by
      rw [hP2, hP4, hP6]
      ring
    _ ≤ (2 * M2 + 4 * M4 + 8 * M6) *
        (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) := by
      convert hscalar using 1; ring

end

end UniqueGames.EldanMoshkovitz
