import Grassmann.BilinearForms.Fano.ColumnStructure

/-!
# Coherence of column directions at a Fano point

Three planes of the Fano plane meet at each point `x`. This file first computes the polarization
deficit `E[1 - P²] = 1 - a² - β²` of an affine Walsh profile `P = a + β χ_v` and shows that a
profile bounded by `1` with deficit at most `1/2` has `|a| ≥ 1/2` or `|β| ≥ 1/2`. It then shows that
if the three incident planes carry affine Walsh profiles whose Walsh coefficients all have
magnitude at least `γ > 0`, and the average pairwise squared distance of the profiles is below
`2γ²/3`, the three column directions coincide (`exists_common_fanoColumnDirection_of_pairwise_lt`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section



/-- For `P = a + β χ_v` with `v ≠ 0`, the average of `1 - P²` is `1 - a² - β²`. -/
theorem avg_one_sub_sq_affineWalsh {q : ℕ} (v : NonzeroVector q) (a beta : ℝ) :
    Probability.avg (fun z : Fin q → F2 ↦
      1 - (a + beta * f2Sign (dotProduct v.1 z)) ^ 2) =
      1 - a ^ 2 - beta ^ 2 := by
  calc
    Probability.avg (fun z : Fin q → F2 ↦
        1 - (a + beta * f2Sign (dotProduct v.1 z)) ^ 2) =
        Probability.avg (fun z : Fin q → F2 ↦
          (1 - a ^ 2 - beta ^ 2) -
            (2 * a * beta) * f2Sign (dotProduct v.1 z)) := by
      apply congrArg Probability.avg
      funext z
      nlinarith [f2Sign_sq (dotProduct v.1 z)]
    _ = 1 - a ^ 2 - beta ^ 2 := by
      rw [Probability.avg_sub, Probability.avg_const, Probability.avg_mul_left]
      rw [avg_f2Sign_dotProduct_eq_zero v.1 v.2]
      ring

/-- If `|a + β χ_v| ≤ 1` everywhere, then `2 |a β| ≤ 1 - a² - β²`. -/
theorem two_mul_abs_mul_le_affineWalsh_deficit_of_bounded {q : ℕ}
    (v : NonzeroVector q) (a beta : ℝ)
    (hbounded : ∀ z : Fin q → F2,
      |a + beta * f2Sign (dotProduct v.1 z)| ≤ 1) :
    2 * |a * beta| ≤ 1 - a ^ 2 - beta ^ 2 := by
  let z₀ : DotFiber v.1 0 := Classical.choice (nonempty_dotFiber v 0)
  let z₁ : DotFiber v.1 1 := Classical.choice (nonempty_dotFiber v 1)
  have hz₀ : dotProduct v.1 z₀.1 = 0 := z₀.2
  have hz₁ : dotProduct v.1 z₁.1 = 1 := z₁.2
  have hplus : |a + beta| ≤ 1 := by
    have h := hbounded z₀.1
    simp [hz₀] at h
    exact h
  have hminus : |a - beta| ≤ 1 := by
    have h := hbounded z₁.1
    simpa [hz₁, sub_eq_add_neg] using h
  have hplusSq : (a + beta) ^ 2 ≤ 1 := by
    nlinarith [sq_abs (a + beta), abs_nonneg (a + beta)]
  have hminusSq : (a - beta) ^ 2 ≤ 1 := by
    nlinarith [sq_abs (a - beta), abs_nonneg (a - beta)]
  by_cases hab : 0 ≤ a * beta
  · rw [abs_of_nonneg hab]
    nlinarith
  · rw [abs_of_neg (lt_of_not_ge hab)]
    nlinarith

/-- If `|a + β χ_v| ≤ 1` everywhere and `|β| ≥ 1/2`, then `|a| ≤ 1 - a² - β²`. -/
theorem abs_offset_le_affineWalsh_deficit_of_coefficient_ge_half {q : ℕ}
    (v : NonzeroVector q) (a beta : ℝ)
    (hbounded : ∀ z : Fin q → F2,
      |a + beta * f2Sign (dotProduct v.1 z)| ≤ 1)
    (hbeta : (1 : ℝ) / 2 ≤ |beta|) :
    |a| ≤ 1 - a ^ 2 - beta ^ 2 := by
  have hinteraction :=
    two_mul_abs_mul_le_affineWalsh_deficit_of_bounded v a beta hbounded
  rw [abs_mul] at hinteraction
  nlinarith [abs_nonneg a]

/-- If `|a + β χ_v| ≤ 1` everywhere and `|a| ≥ 1/2`, then `|β| ≤ 1 - a² - β²`. -/
theorem abs_coefficient_le_affineWalsh_deficit_of_offset_ge_half {q : ℕ}
    (v : NonzeroVector q) (a beta : ℝ)
    (hbounded : ∀ z : Fin q → F2,
      |a + beta * f2Sign (dotProduct v.1 z)| ≤ 1)
    (ha : (1 : ℝ) / 2 ≤ |a|) :
    |beta| ≤ 1 - a ^ 2 - beta ^ 2 := by
  have hinteraction :=
    two_mul_abs_mul_le_affineWalsh_deficit_of_bounded v a beta hbounded
  rw [abs_mul] at hinteraction
  nlinarith [abs_nonneg beta]

/-- If the average of `1 - (a + β χ_v)²` is at most `1/2`, then `|a| ≥ 1/2` or `|β| ≥ 1/2`. -/
theorem abs_offset_or_abs_coefficient_ge_half_of_affineWalsh_deficit_le_half
    {q : ℕ} (v : NonzeroVector q) (a beta : ℝ)
    (hdeficit : Probability.avg (fun z : Fin q → F2 ↦
      1 - (a + beta * f2Sign (dotProduct v.1 z)) ^ 2) ≤ 1 / 2) :
    (1 : ℝ) / 2 ≤ |a| ∨ (1 : ℝ) / 2 ≤ |beta| := by
  rw [avg_one_sub_sq_affineWalsh v a beta] at hdeficit
  by_contra hsmall
  rw [not_or] at hsmall
  have ha : |a| < (1 : ℝ) / 2 := lt_of_not_ge hsmall.1
  have hbeta : |beta| < (1 : ℝ) / 2 := lt_of_not_ge hsmall.2
  have haProduct : 0 < ((1 : ℝ) / 2 - |a|) * ((1 : ℝ) / 2 + |a|) := by
    apply mul_pos
    · linarith
    · positivity
  have hbetaProduct :
      0 < ((1 : ℝ) / 2 - |beta|) * ((1 : ℝ) / 2 + |beta|) := by
    apply mul_pos
    · linarith
    · positivity
  nlinarith [sq_abs a, sq_abs beta]

/-- At a point `x`, let each plane `n` through `x` carry the profile
`offset n + coefficient n · χ_{direction n}` with `|coefficient n| ≥ γ ≥ 0`. Some direction `v₀`
satisfies `2γ² · P[direction n ≠ v₀] ≤` the average pairwise squared distance of the profiles,
with `n` and `m` uniform over the planes through `x`. -/
theorem exists_fanoColumnDirection_with_disagreement_bound {q : ℕ}
    (x : NonzeroVector 3) (direction : FanoPlanesThroughPoint x → NonzeroVector q)
    (offset coefficient : FanoPlanesThroughPoint x → ℝ) (gamma : ℝ)
    (hgamma : 0 ≤ gamma)
    (hgap : ∀ n : FanoPlanesThroughPoint x, gamma ≤ |coefficient n|) :
    ∃ v₀ : NonzeroVector q,
      2 * gamma ^ 2 * Probability.avg (fun n : FanoPlanesThroughPoint x ↦
          if direction n = v₀ then 0 else 1) ≤
        Probability.avg (fun n : FanoPlanesThroughPoint x ↦
          Probability.avg (fun m : FanoPlanesThroughPoint x ↦
            realL2DistanceSq
              (fun z : Fin q → F2 ↦ offset m +
                coefficient m * f2Sign (dotProduct (direction m).1 z))
              (fun z : Fin q → F2 ↦ offset n +
                coefficient n * f2Sign (dotProduct (direction n).1 z)))) := by
  let rowError : FanoPlanesThroughPoint x → ℝ := fun n ↦
    Probability.avg (fun m : FanoPlanesThroughPoint x ↦
      realL2DistanceSq
        (fun z : Fin q → F2 ↦ offset m +
          coefficient m * f2Sign (dotProduct (direction m).1 z))
        (fun z : Fin q → F2 ↦ offset n +
          coefficient n * f2Sign (dotProduct (direction n).1 z)))
  obtain ⟨reference, hreference⟩ := exists_le_avg rowError
  refine ⟨direction reference, ?_⟩
  apply le_trans ?_ hreference
  change 2 * gamma ^ 2 * Probability.avg (fun n : FanoPlanesThroughPoint x ↦
      if direction n = direction reference then 0 else 1) ≤ rowError reference
  rw [← Probability.avg_mul_left]
  apply Probability.avg_le_avg
  intro n
  by_cases hdirection : direction n = direction reference
  · simp only [hdirection, ite_true, mul_zero]
    unfold realL2DistanceSq
    apply Probability.avg_nonneg
    intro z
    positivity
  · rw [realL2DistanceSq_affineWalsh_of_ne
      (direction n) (direction reference) hdirection]
    simp only [hdirection, ite_false, mul_one]
    have hnSq : gamma ^ 2 ≤ coefficient n ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (hgap n))
        (add_nonneg (abs_nonneg (coefficient n)) hgamma), sq_abs (coefficient n)]
    have hrefSq : gamma ^ 2 ≤ coefficient reference ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (hgap reference))
        (add_nonneg (abs_nonneg (coefficient reference)) hgamma),
          sq_abs (coefficient reference)]
    nlinarith [sq_nonneg (offset n - offset reference)]

/-- If some plane through `x` has direction different from `v₀`, then the fraction of the three
planes through `x` with direction different from `v₀` is at least `1 / 3`. -/
theorem one_third_le_fanoDirectionDisagreement_of_exists_ne {q : ℕ}
    (x : NonzeroVector 3) (direction : FanoPlanesThroughPoint x → NonzeroVector q)
    (v₀ : NonzeroVector q) (hexists : ∃ n, direction n ≠ v₀) :
    (1 : ℝ) / 3 ≤ Probability.avg (fun n : FanoPlanesThroughPoint x ↦
      if direction n = v₀ then 0 else 1) := by
  obtain ⟨n, hn⟩ := hexists
  unfold Probability.avg
  rw [card_fanoPlanesThroughPoint]
  have hterm : (if direction n = v₀ then (0 : ℝ) else 1) = 1 := ite_eq_right hn
  have hsum : (1 : ℝ) ≤ ∑ m : FanoPlanesThroughPoint x,
      if direction m = v₀ then 0 else 1 := by
    have hsubset : ({n} : Finset (FanoPlanesThroughPoint x)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hsumSubset :
        ∑ m ∈ ({n} : Finset (FanoPlanesThroughPoint x)),
            (if direction m = v₀ then (0 : ℝ) else 1) ≤
          ∑ m ∈ Finset.univ, if direction m = v₀ then 0 else 1 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro m _ _
      by_cases hmv : direction m = v₀
      · simp [hmv]
      · simp [hmv]
    simpa [hterm] using hsumSubset
  exact div_le_div_of_nonneg_right hsum (by norm_num)

/-- At a point `x`, if the three incident planes carry affine Walsh profiles whose coefficients
all have magnitude at least `γ > 0`, and the average pairwise squared distance of the profiles is
below `2γ²/3`, then the three planes have one common direction. -/
theorem exists_common_fanoColumnDirection_of_pairwise_lt {q : ℕ}
    (x : NonzeroVector 3) (direction : FanoPlanesThroughPoint x → NonzeroVector q)
    (offset coefficient : FanoPlanesThroughPoint x → ℝ) (gamma : ℝ)
    (hgamma : 0 < gamma)
    (hgap : ∀ n : FanoPlanesThroughPoint x, gamma ≤ |coefficient n|)
    (hpairwise : Probability.avg (fun n : FanoPlanesThroughPoint x ↦
        Probability.avg (fun m : FanoPlanesThroughPoint x ↦
          realL2DistanceSq
            (fun z : Fin q → F2 ↦ offset m +
              coefficient m * f2Sign (dotProduct (direction m).1 z))
            (fun z : Fin q → F2 ↦ offset n +
              coefficient n * f2Sign (dotProduct (direction n).1 z)))) <
      2 * gamma ^ 2 / 3) :
    ∃ v₀ : NonzeroVector q, ∀ n : FanoPlanesThroughPoint x, direction n = v₀ := by
  obtain ⟨v₀, hv₀⟩ := exists_fanoColumnDirection_with_disagreement_bound
    x direction offset coefficient gamma hgamma.le hgap
  refine ⟨v₀, ?_⟩
  by_contra hnotAll
  push Not at hnotAll
  have hthird := one_third_le_fanoDirectionDisagreement_of_exists_ne
    x direction v₀ hnotAll
  have hgammaSq : 0 < gamma ^ 2 := sq_pos_of_pos hgamma
  nlinarith

end
end Grassmann.BilinearForms
