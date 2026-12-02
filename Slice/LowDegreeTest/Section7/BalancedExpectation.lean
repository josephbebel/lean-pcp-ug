import Slice.LowDegreeTest.Section7.DistanceAlignment

/-!
# Section 7: expected cube distance on the balanced slice

Section 7 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *Low-Degree Testing Over Boolean
Slices* (ECCC TR26-152), for the balanced slice. Combining the small distance case (Lemma 5.2)
with the large distance case, in the form with the corrected equation (21) (`ERRATA.md` E222),
gives a constant `C ≥ 256` such that for `d ≥ 1` and `n ≥ (d + 1)^C`, the average over perfect
matchings `M` of the cube distance of `f ∘ matchingCompletion M` to degree `d` is at least
`section7ExpectedDistanceFactor ((d + 1)^C) d` times the distance of `f` to degree `d`
(`section7_balancedSlice_cubeDistance_avg_ge`). The cube distance is the one rejected by
Algorithm 1.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

universe u

/-- The constant in the Section 7 lower bound on the expected matching-restriction distance:
`(2^(-20d) / 4) · (section7TerminalTailFactor k d / 2)`, where
`section7TerminalTailFactor k d = min (2^(-20d) / 4) (1 / (2k)!)`. The constants follow the
corrected equation (21) (`ERRATA.md` E222). -/
noncomputable def section7ExpectedDistanceFactor (k d : ℕ) : ℝ :=
  ((1 / (2 : ℝ) ^ (20 * d)) / 4) *
    (section7TerminalTailFactor k d / 2)

lemma mixedFunctionDistance_le_one
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G) :
    (mixedFunctionDistance (d := d) f : ℝ) ≤ 1 := by
  rcases mixedFunctionErrorCard_spec (d := d) f with ⟨F, hF, hcard⟩
  have herror :
      (globalErrorSet f F).card ≤
        Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) := by
    exact Finset.card_filter_le _ _
  have hnat :
      mixedFunctionErrorCard (d := d) f ≤
        Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) := by
    rw [← hcard]
    exact herror
  have hrat : mixedFunctionDistance (d := d) f ≤ (1 : ℚ) := by
    unfold mixedFunctionDistance
    have hden : (0 : ℚ) < Fintype.card
        (BooleanCube n₁ × Slice (2 * n₀) n₀) := by
      exact_mod_cast mixedDomain_card_pos (n₁ := n₁) (n₀ := n₀)
    apply (div_le_one hden).2
    exact_mod_cast hnat
  exact_mod_cast hrat

lemma section7ExpectedDistanceFactor_nonneg (k d : ℕ) :
    0 ≤ section7ExpectedDistanceFactor k d := by
  unfold section7ExpectedDistanceFactor
  exact mul_nonneg (by positivity)
    (div_nonneg (section7TerminalTailFactor_nonneg k d) (by norm_num))

lemma section7ExpectedDistanceFactor_le_half (k d : ℕ) :
    section7ExpectedDistanceFactor k d ≤ 1 / 2 := by
  let threshold : ℝ := (1 / (2 : ℝ) ^ (20 * d)) / 4
  have hthreshold0 : 0 ≤ threshold := by
    dsimp [threshold]
    positivity
  have hthreshold1 : threshold ≤ 1 := by
    dsimp [threshold]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (20 * d) := by
      exact one_le_pow₀ (by norm_num)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (20 * d) := by positivity
    have hone : 1 / (2 : ℝ) ^ (20 * d) ≤ 1 := by
      rw [div_le_one hpos]
      exact hpow
    nlinarith
  have htail0 : 0 ≤ section7TerminalTailFactor k d :=
    section7TerminalTailFactor_nonneg k d
  have htail1 : section7TerminalTailFactor k d ≤ 1 :=
    (section7TerminalTailFactor_le_middle k d).trans hthreshold1
  unfold section7ExpectedDistanceFactor
  change threshold * (section7TerminalTailFactor k d / 2) ≤ 1 / 2
  calc
    threshold * (section7TerminalTailFactor k d / 2) ≤
        1 * (section7TerminalTailFactor k d / 2) := by
      exact mul_le_mul_of_nonneg_right hthreshold1
        (div_nonneg htail0 (by norm_num))
    _ ≤ 1 * (1 / 2 : ℝ) := by
      gcongr
    _ = 1 / 2 := by ring

/-- Section 7, balanced slice: there is `C ≥ 256` such that for `d ≥ 1`, `(d + 1)^C ≤ n` and every
`f` on `Slice (2 * n) n`, the average over perfect matchings `M` of the cube distance of
`b ↦ f (matchingCompletion M b)` to degree `d` is at least
`section7ExpectedDistanceFactor ((d + 1)^C) d` times the distance of `f` to degree `d`. -/
theorem section7_balancedSlice_cubeDistance_avg_ge :
    ∃ C : ℕ, 256 ≤ C ∧
      ∀ (n d : ℕ) (G : Type u) [AddCommGroup G],
        1 ≤ d →
        (d + 1) ^ C ≤ n →
        ∀ f : Slice (2 * n) n → G,
          section7ExpectedDistanceFactor ((d + 1) ^ C) d *
              (mixedFunctionDistance (d := d)
                (fun (_ : BooleanCube 0) S => f S) : ℝ) ≤
            Probability.avg (fun M : PerfectMatching n =>
              cubeDegreeDistance (d := d)
                (fun b => f (matchingCompletion M b))) := by
  obtain ⟨Csmall, hCsmall, hsmall⟩ := lemma52_small_distance.{u}
  obtain ⟨Clarge, hClarge, hlarge⟩ :=
    section7_largeDistance_matchingDistance_avg_ge.{u}
  let C := max Csmall Clarge
  refine ⟨C, hCsmall.trans (le_max_left _ _), ?_⟩
  intro n d G instG hd hsize f
  let k : ℕ := (d + 1) ^ C
  let t : ℕ := n - k
  let F : BooleanCube 0 → Slice (2 * n) n → G := fun _ S => f S
  let delta : ℝ := mixedFunctionDistance (d := d) F
  have hk : k ≤ n := by simpa [k] using hsize
  have hkt : k + t = n := by
    dsimp [t]
    exact Nat.add_sub_of_le hk
  have hbase : 1 ≤ d + 1 := by omega
  have hsmallSize : (d + 1) ^ Csmall ≤ n := by
    calc
      (d + 1) ^ Csmall ≤ (d + 1) ^ C :=
        Nat.pow_le_pow_right hbase (le_max_left _ _)
      _ ≤ n := hsize
  have hlargeSize : (d + 1) ^ Clarge ≤ k := by
    dsimp [k]
    exact Nat.pow_le_pow_right hbase (le_max_right _ _)
  have hdelta0 : 0 ≤ delta := by
    dsimp [delta, F]
    unfold mixedFunctionDistance
    positivity
  have hdelta1 : delta ≤ 1 := by
    dsimp [delta, F]
    exact mixedFunctionDistance_le_one _
  have havgEq :
      Probability.avg (fun M : PerfectMatching n =>
          (matchingRestrictionDistance (d := d) M F : ℝ)) =
        Probability.avg (fun M : PerfectMatching n =>
          cubeDegreeDistance (d := d)
            (fun b => f (matchingCompletion M b))) := by
    apply congrArg Probability.avg
    funext M
    simpa [F] using
      matchingRestrictionDistance_eq_cubeDegreeDistance_zero
        (d := d) M f
  have hfactorHalf :
      section7ExpectedDistanceFactor k d ≤ 1 / 2 :=
    section7ExpectedDistanceFactor_le_half k d
  by_cases hdeltaSmall : delta ≤ 1 / (2 : ℝ) ^ (4 * d + 8)
  · have havgSmall : delta / 2 ≤
        Probability.avg (fun M : PerfectMatching n =>
          (matchingRestrictionDistance (d := d) M F : ℝ)) := by
      exact hsmall 0 n d G hd F hdeltaSmall hsmallSize
    rw [havgEq] at havgSmall
    change section7ExpectedDistanceFactor k d * delta ≤ _
    calc
      section7ExpectedDistanceFactor k d * delta ≤
          (1 / 2 : ℝ) * delta :=
        mul_le_mul_of_nonneg_right hfactorHalf hdelta0
      _ = delta / 2 := by ring
      _ ≤ Probability.avg (fun M : PerfectMatching n =>
          cubeDegreeDistance (d := d)
            (fun b => f (matchingCompletion M b))) := havgSmall
  · have hdeltaLarge :
        1 / (2 : ℝ) ^ (4 * d + 8) < delta :=
      lt_of_not_ge hdeltaSmall
    have hlargeAt := hlarge k t 0 d G hd hlargeSize
    rw [hkt] at hlargeAt
    have havgLarge : section7ExpectedDistanceFactor k d ≤
        Probability.avg (fun M : PerfectMatching n =>
          (matchingRestrictionDistance (d := d) M F : ℝ)) := by
      simpa [section7ExpectedDistanceFactor, delta] using
        hlargeAt F hdeltaLarge
    rw [havgEq] at havgLarge
    change section7ExpectedDistanceFactor k d * delta ≤ _
    calc
      section7ExpectedDistanceFactor k d * delta ≤
          section7ExpectedDistanceFactor k d * 1 :=
        mul_le_mul_of_nonneg_left hdelta1
          (section7ExpectedDistanceFactor_nonneg k d)
      _ = section7ExpectedDistanceFactor k d := by ring
      _ ≤ Probability.avg (fun M : PerfectMatching n =>
          cubeDegreeDistance (d := d)
            (fun b => f (matchingCompletion M b))) := havgLarge

end

end Slice.LowDegreeTest
