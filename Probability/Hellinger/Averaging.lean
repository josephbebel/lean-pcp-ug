import Probability.Hellinger.SampledCover
import Probability.Average.Basic

/-!
# Averaging square-root Hellinger deficits

The finite Jensen/Cauchy-Schwarz step that averages per-edge sampled-cover estimates: the
average of `sqrt (1 - H)` is at most `sqrt (1 - 𝔼 H)`, and the Hellinger deficit `𝔼[1 - H]` is
extracted from a consistency-value bound `V ≤ τ + (1 - τ) 𝔼 H`.
-/

open scoped BigOperators

noncomputable section

namespace Probability
namespace Hellinger

variable {Ω C : Type*}

/-- Jensen's inequality for the square root under the uniform average: for nonnegative `x`,
`avg √x ≤ √(avg x)`. The proof is Cauchy-Schwarz on `∑ √(x ω)`. -/
theorem avg_sqrt_le_sqrt_avg [Fintype Ω] [Nonempty Ω]
    (x : Ω → ℝ) (hx : ∀ ω, 0 ≤ x ω) :
    Probability.avg (fun ω : Ω => Real.sqrt (x ω)) ≤ Real.sqrt (Probability.avg x) := by
  classical
  unfold Probability.avg
  set n : ℝ := (Fintype.card Ω : ℝ) with hn
  have hn_pos : 0 < n := by
    simp [n, Nat.cast_pos, Fintype.card_pos]
  have hn_ne : n ≠ 0 := ne_of_gt hn_pos
  set S : ℝ := ∑ ω : Ω, Real.sqrt (x ω) with hS
  set T : ℝ := ∑ ω : Ω, x ω with hT
  have hS_nonneg : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun ω _ => Real.sqrt_nonneg _
  have hT_nonneg : 0 ≤ T := by
    rw [hT]
    exact Finset.sum_nonneg fun ω _ => hx ω
  have hcs :
      S ^ (2 : ℕ) ≤ n * T := by
    rw [hS, hT, hn]
    have hraw := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset Ω)) (f := fun ω : Ω => Real.sqrt (x ω))
    have hsquares :
        ∑ ω : Ω, (Real.sqrt (x ω)) ^ (2 : ℕ) = ∑ ω : Ω, x ω := by
      apply Finset.sum_congr rfl
      intro ω _
      exact Real.sq_sqrt (hx ω)
    simpa [hsquares] using hraw
  have hsq :
      (S / n) ^ (2 : ℕ) ≤ T / n := by
    calc
      (S / n) ^ (2 : ℕ) = S ^ (2 : ℕ) / n ^ (2 : ℕ) := by ring
      _ ≤ (n * T) / n ^ (2 : ℕ) :=
          div_le_div_of_nonneg_right hcs (sq_nonneg n)
      _ = T / n := by
          field_simp [hn_ne]
  have havg_nonneg : 0 ≤ S / n := div_nonneg hS_nonneg hn_pos.le
  calc
    S / n = Real.sqrt ((S / n) ^ (2 : ℕ)) := by
      rw [Real.sqrt_sq havg_nonneg]
    _ ≤ Real.sqrt (T / n) := Real.sqrt_le_sqrt hsq

/-- For `H ≤ 1`, the average of `√(1 - H)` is at most `√(avg (1 - H))`. -/
theorem avg_sqrt_one_sub_le_sqrt_avg_one_sub
    [Fintype Ω] [Nonempty Ω] (H : Ω → ℝ) (hH_le_one : ∀ ω, H ω ≤ 1) :
    Probability.avg (fun ω : Ω => Real.sqrt (1 - H ω)) ≤
      Real.sqrt (Probability.avg fun ω : Ω => 1 - H ω) := by
  exact avg_sqrt_le_sqrt_avg (fun ω : Ω => 1 - H ω) fun ω => by linarith [hH_le_one ω]

/-- For `H ≤ 1`, the average of `√(2 (1 - H))` is at most `√(2 · avg (1 - H))`. -/
theorem avg_sqrt_two_mul_one_sub_le_sqrt_two_mul_avg_one_sub
    [Fintype Ω] [Nonempty Ω] (H : Ω → ℝ) (hH_le_one : ∀ ω, H ω ≤ 1) :
    Probability.avg (fun ω : Ω => Real.sqrt (2 * (1 - H ω))) ≤
      Real.sqrt (2 * Probability.avg fun ω : Ω => 1 - H ω) := by
  classical
  have hpoint :
      (fun ω : Ω => Real.sqrt (2 * (1 - H ω))) =
        fun ω : Ω => Real.sqrt 2 * Real.sqrt (1 - H ω) := by
    funext ω
    have hdef : 0 ≤ 1 - H ω := by linarith [hH_le_one ω]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (1 - H ω)]
  rw [hpoint]
  unfold Probability.avg
  rw [← Finset.mul_sum, mul_div_assoc]
  have hbase := avg_sqrt_one_sub_le_sqrt_avg_one_sub H hH_le_one
  unfold Probability.avg at hbase
  have hsqrt2_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hbase hsqrt2_nonneg
  refine le_trans hmul ?_
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-- Uniform average commutes with taking the complement `1 - H`. -/
theorem avg_one_sub_eq_one_sub_avg [Fintype Ω] [Nonempty Ω] (H : Ω → ℝ) :
    Probability.avg (fun ω : Ω => 1 - H ω) = 1 - Probability.avg H := by
  classical
  unfold Probability.avg
  rw [Finset.sum_sub_distrib, Finset.sum_const]
  simp [nsmul_eq_mul]
  have hcard_ne : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp [hcard_ne]

/--
Extraction of the Hellinger deficit from bounds on a consistency value `V`:
if `1 - ε ≤ V ≤ τ + (1 - τ) 𝔼[H]` with `τ < 1`, then `𝔼[1 - H] ≤ ε / (1 - τ)`.
-/
theorem avg_one_sub_le_eps_div_one_sub_tau_of_value_bounds
    [Fintype Ω] [Nonempty Ω] (H : Ω → ℝ) {V τ ε : ℝ}
    (hτ : τ < 1)
    (hV_lower : 1 - ε ≤ V)
    (hV_upper : V ≤ τ + (1 - τ) * Probability.avg H) :
    Probability.avg (fun ω : Ω => 1 - H ω) ≤ ε / (1 - τ) := by
  have hden : 0 < 1 - τ := by linarith
  rw [avg_one_sub_eq_one_sub_avg]
  rw [le_div_iff₀ hden]
  nlinarith

/-- If `H ≤ 1` and `1 - ε ≤ V ≤ τ + (1 - τ) 𝔼[H]` with `τ < 1`, then the average of
`√(2 (1 - H))` is at most `√(2 ε / (1 - τ))`. -/
theorem avg_sqrt_two_mul_one_sub_le_sqrt_two_mul_eps_div_one_sub_tau
    [Fintype Ω] [Nonempty Ω] (H : Ω → ℝ) {V τ ε : ℝ}
    (hH_le_one : ∀ ω, H ω ≤ 1)
    (hτ : τ < 1)
    (hV_lower : 1 - ε ≤ V)
    (hV_upper : V ≤ τ + (1 - τ) * Probability.avg H) :
    Probability.avg (fun ω : Ω => Real.sqrt (2 * (1 - H ω))) ≤
      Real.sqrt (2 * (ε / (1 - τ))) := by
  have hdef := avg_one_sub_le_eps_div_one_sub_tau_of_value_bounds
    H hτ hV_lower hV_upper
  have hsqrt := avg_sqrt_two_mul_one_sub_le_sqrt_two_mul_avg_one_sub H hH_le_one
  have hinside : 2 * Probability.avg (fun ω : Ω => 1 - H ω) ≤ 2 * (ε / (1 - τ)) := by
    nlinarith
  exact le_trans hsqrt (Real.sqrt_le_sqrt hinside)

variable [Fintype Ω] [Nonempty Ω] [Fintype C] [DecidableEq C]

/--
Averaged sampled-cover bound. For probability masses `μ ω`, `ν ω` on `C` indexed by `ω`, if
`miss ω c ≤ 1` everywhere and `miss ω c ≤ ζ` whenever `s ≤ ν ω c`, then the average over `ω` of
`weightedMissMass (μ ω) (miss ω)` is at most `ζ + |C| s + √(2 · 𝔼_ω[1 - H(μ ω, ν ω)])`,
where `H` is `hellingerOverlap`.
-/
theorem avg_weightedMissMass_le_zeta_add_card_mul_add_sqrt_avg_deficit
    (μ ν miss : Ω → C → ℝ) {s ζ : ℝ}
    (hs : 0 ≤ s)
    (hμ_nonneg : ∀ ω c, 0 ≤ μ ω c)
    (hν_nonneg : ∀ ω c, 0 ≤ ν ω c)
    (hμ_sum : ∀ ω, ∑ c : C, μ ω c = 1)
    (hν_sum : ∀ ω, ∑ c : C, ν ω c = 1)
    (hζ : 0 ≤ ζ)
    (hlarge : ∀ ω c, s ≤ ν ω c → miss ω c ≤ ζ)
    (hmiss_le_one : ∀ ω c, miss ω c ≤ 1) :
    Probability.avg (fun ω : Ω => weightedMissMass (μ ω) (miss ω)) ≤
      ζ + (Fintype.card C : ℝ) * s
        + Real.sqrt (2 * Probability.avg
            (fun ω : Ω => 1 - hellingerOverlap (μ ω) (ν ω))) := by
  classical
  have hpoint : ∀ ω : Ω,
      weightedMissMass (μ ω) (miss ω) ≤
        ζ + (Fintype.card C : ℝ) * s
          + Real.sqrt (2 * (1 - hellingerOverlap (μ ω) (ν ω))) := by
    intro ω
    exact weightedMissMass_le_zeta_add_card_mul_add_sqrt_hellinger_deficit
      (μ ω) (ν ω) (miss ω) hs (hμ_nonneg ω) (hν_nonneg ω)
      (hμ_sum ω) (hν_sum ω) hζ (hlarge ω) (hmiss_le_one ω)
  have havg_point :
      Probability.avg (fun ω : Ω => weightedMissMass (μ ω) (miss ω)) ≤
        Probability.avg (fun ω : Ω =>
          ζ + (Fintype.card C : ℝ) * s
            + Real.sqrt (2 * (1 - hellingerOverlap (μ ω) (ν ω)))) := by
    unfold Probability.avg
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun ω _ => hpoint ω)
      (by positivity)
  have hH_le_one : ∀ ω : Ω, hellingerOverlap (μ ω) (ν ω) ≤ 1 := by
    intro ω
    exact hellingerOverlap_le_one (μ ω) (ν ω) (hμ_nonneg ω) (hν_nonneg ω)
      (le_of_eq (hμ_sum ω)) (le_of_eq (hν_sum ω))
  have hsqrt_avg :=
    avg_sqrt_two_mul_one_sub_le_sqrt_two_mul_avg_one_sub
      (fun ω : Ω => hellingerOverlap (μ ω) (ν ω)) hH_le_one
  have hconst :
      Probability.avg (fun ω : Ω =>
          ζ + (Fintype.card C : ℝ) * s
            + Real.sqrt (2 * (1 - hellingerOverlap (μ ω) (ν ω)))) =
        ζ + (Fintype.card C : ℝ) * s
          + Probability.avg (fun ω : Ω =>
              Real.sqrt (2 * (1 - hellingerOverlap (μ ω) (ν ω)))) := by
    unfold Probability.avg
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp [Finset.sum_const, nsmul_eq_mul]
    have hcard_ne : (Fintype.card Ω : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    field_simp [hcard_ne]
  rw [hconst] at havg_point
  linarith

/--
The averaged sampled-cover bound of
`avg_weightedMissMass_le_zeta_add_card_mul_add_sqrt_avg_deficit` with the Hellinger deficit
bounded through a consistency value: if `1 - ε ≤ V ≤ τ + (1 - τ) 𝔼_ω[H(μ ω, ν ω)]` with
`τ < 1`, the average weighted miss mass is at most `ζ + |C| s + √(2 ε / (1 - τ))`.
-/
theorem avg_weightedMissMass_le_zeta_add_card_mul_add_sqrt_value_deficit
    (μ ν miss : Ω → C → ℝ) {s ζ V τ ε : ℝ}
    (hs : 0 ≤ s)
    (hμ_nonneg : ∀ ω c, 0 ≤ μ ω c)
    (hν_nonneg : ∀ ω c, 0 ≤ ν ω c)
    (hμ_sum : ∀ ω, ∑ c : C, μ ω c = 1)
    (hν_sum : ∀ ω, ∑ c : C, ν ω c = 1)
    (hζ : 0 ≤ ζ)
    (hlarge : ∀ ω c, s ≤ ν ω c → miss ω c ≤ ζ)
    (hmiss_le_one : ∀ ω c, miss ω c ≤ 1)
    (hτ : τ < 1)
    (hV_lower : 1 - ε ≤ V)
    (hV_upper :
      V ≤ τ + (1 - τ) * Probability.avg
        (fun ω : Ω => hellingerOverlap (μ ω) (ν ω))) :
    Probability.avg (fun ω : Ω => weightedMissMass (μ ω) (miss ω)) ≤
      ζ + (Fintype.card C : ℝ) * s
        + Real.sqrt (2 * (ε / (1 - τ))) := by
  have hcover := avg_weightedMissMass_le_zeta_add_card_mul_add_sqrt_avg_deficit
    μ ν miss hs hμ_nonneg hν_nonneg hμ_sum hν_sum hζ hlarge hmiss_le_one
  have hH_le_one : ∀ ω : Ω, hellingerOverlap (μ ω) (ν ω) ≤ 1 := by
    intro ω
    exact hellingerOverlap_le_one (μ ω) (ν ω) (hμ_nonneg ω) (hν_nonneg ω)
      (le_of_eq (hμ_sum ω)) (le_of_eq (hν_sum ω))
  have hsqrt := avg_sqrt_two_mul_one_sub_le_sqrt_two_mul_eps_div_one_sub_tau
    (fun ω : Ω => hellingerOverlap (μ ω) (ν ω)) hH_le_one hτ hV_lower hV_upper
  have hdef_avg :
      Real.sqrt (2 * Probability.avg
          (fun ω : Ω => 1 - hellingerOverlap (μ ω) (ν ω))) ≤
        Real.sqrt (2 * (ε / (1 - τ))) := by
    have hdef := avg_one_sub_le_eps_div_one_sub_tau_of_value_bounds
      (fun ω : Ω => hellingerOverlap (μ ω) (ν ω)) hτ hV_lower hV_upper
    exact Real.sqrt_le_sqrt (by nlinarith)
  linarith

end Hellinger
end Probability

end
