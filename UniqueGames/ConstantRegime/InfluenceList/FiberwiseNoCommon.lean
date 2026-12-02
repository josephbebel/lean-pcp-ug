import UniqueGames.InfluenceList.FiberwiseProductInvariance
import UniqueGames.ConstantRegime.InfluenceList.NoCommonExistence

/-!
# UniqueGames.ConstantRegime.InfluenceList.FiberwiseNoCommon

No-common-influence consequences of the fiberwise product replacement theorem.

The product-overlap theorem is stronger than the old no-common theorem surface:
if each coordinate is influential on at most one endpoint, then the product of
the two influence profiles is small.  This file proves that finite reduction and
derives the existing `TwoFunctionNoCommonInfluenceInvarianceExistsQary` interface
from the fiberwise linear product replacement interface.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

open scoped BigOperators

noncomputable section

/-- Monotonicity of finite uniform averages. -/
theorem influenceListAvg_le_avg_of_mono_basic
    {α : Type*} [Fintype α] {f g : α → ℝ}
    (hfg : ∀ x, f x ≤ g x) :
    Probability.avg f ≤ Probability.avg g := by
  unfold Probability.avg
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun x _hx => hfg x)
    (Nat.cast_nonneg _)

/-- A pointwise product is small if at least one factor is below `θ`. -/
theorem mul_le_threshold_mul_add_of_min_le
    {x y θ : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hθ : 0 ≤ θ)
    (hmin : min x y ≤ θ) :
    x * y ≤ θ * y + θ * x := by
  by_cases hxle : x ≤ θ
  · have hxy : x * y ≤ θ * y :=
      mul_le_mul_of_nonneg_right hxle hy
    have hextra : 0 ≤ θ * x := mul_nonneg hθ hx
    linarith
  · have hθltx : θ < x := lt_of_not_ge hxle
    have hyle : y ≤ θ := by
      by_contra hynot
      have hθlty : θ < y := lt_of_not_ge hynot
      have hmin_gt : θ < min x y := lt_min hθltx hθlty
      linarith
    have hxy : x * y ≤ x * θ :=
      mul_le_mul_of_nonneg_left hyle hx
    have hextra : 0 ≤ θ * y := mul_nonneg hθ hy
    nlinarith

/--
No common low-degree influence bounds the fiberwise product-overlap by the
threshold times the two total low-degree influence masses.
-/
theorem longCodeFiberInfluenceProductOverlap_le_threshold_mul_sum_of_noCommon
    {q R : ℕ} [NeZero q] (L : ℕ) {θ : ℝ}
    (hθ : 0 ≤ θ) (π : Equiv.Perm (Fin R))
    (f g : LongCodeRealFunc q R)
    (hno :
      ∀ i : Fin R,
        min
          (longCodeLowDegreeInfluence (q := q) (R := R) L f i)
          (longCodeLowDegreeInfluence (q := q) (R := R) L g (π i))
            ≤ θ) :
    longCodeFiberInfluenceProductOverlap (q := q) (R := R) L π f g
      ≤
    θ *
      ((∑ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) L f i) +
        ∑ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) L g (π i)) := by
  unfold longCodeFiberInfluenceProductOverlap
  calc
    ∑ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) L f i *
          longCodeLowDegreeInfluence (q := q) (R := R) L g (π i)
        ≤
      ∑ i : Fin R,
        (θ * longCodeLowDegreeInfluence (q := q) (R := R) L g (π i) +
          θ * longCodeLowDegreeInfluence (q := q) (R := R) L f i) := by
          exact Finset.sum_le_sum fun i _hi =>
            mul_le_threshold_mul_add_of_min_le
              (longCodeLowDegreeInfluence_nonneg (q := q) (R := R) L f i)
              (longCodeLowDegreeInfluence_nonneg (q := q) (R := R) L g (π i))
              hθ (hno i)
    _ =
      θ *
        ((∑ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) L f i) +
          ∑ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) L g (π i)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring

/-- Unit-interval functions have variance at most one. -/
theorem longCodeVariance_le_one_of_unitInterval_basic
    {q R : ℕ} [NeZero q] {h : LongCodeRealFunc q R}
    (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1) :
    longCodeVariance h ≤ 1 := by
  unfold longCodeVariance longCodeMean
  have hsq_le :
      Probability.avg (fun x : LongCodePoint q R => (h x) ^ 2) ≤ 1 := by
    calc
      Probability.avg (fun x : LongCodePoint q R => (h x) ^ 2)
          ≤ Probability.avg (fun x : LongCodePoint q R => h x) := by
            exact influenceListAvg_le_avg_of_mono_basic fun x =>
              sq_le_self_of_unit_interval (hh0 x) (hh1 x)
      _ ≤ Probability.avg (fun _ : LongCodePoint q R => (1 : ℝ)) := by
            exact influenceListAvg_le_avg_of_mono_basic fun x => hh1 x
      _ = 1 := by
            simpa using (avg_const (α := LongCodePoint q R) (c := (1 : ℝ)))
  have hmean_sq_nonneg : 0 ≤ (Probability.avg h) ^ 2 := sq_nonneg _
  linarith

/--
No common low-degree influence bounds the fiberwise product-overlap by
`θ * (L + L)` for bounded endpoints.
-/
theorem longCodeFiberInfluenceProductOverlap_le_threshold_mul_two_degree_of_noCommon
    {q R : ℕ} [NeZero q] (L : ℕ) {θ : ℝ}
    (hθ : 0 ≤ θ) (π : Equiv.Perm (Fin R))
    (f g : LongCodeRealFunc q R)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hno :
      ∀ i : Fin R,
        min
          (longCodeLowDegreeInfluence (q := q) (R := R) L f i)
          (longCodeLowDegreeInfluence (q := q) (R := R) L g (π i))
            ≤ θ) :
    longCodeFiberInfluenceProductOverlap (q := q) (R := R) L π f g
      ≤ θ * ((L : ℝ) + (L : ℝ)) := by
  have hraw :=
    longCodeFiberInfluenceProductOverlap_le_threshold_mul_sum_of_noCommon
      (q := q) (R := R) L hθ π f g hno
  have hf_sum :
      (∑ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) L f i)
        ≤ (L : ℝ) := by
    have hinf := sum_longCodeLowDegreeInfluence_le (q := q) (R := R) L f
    have hvar := longCodeVariance_le_one_of_unitInterval_basic
      (q := q) (R := R) hf0 hf1
    have hmul :
        (L : ℝ) * longCodeVariance f ≤ (L : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg L)
    nlinarith
  have hperm :
      (∑ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) L g (π i))
        =
      ∑ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) L g i := by
    exact Fintype.sum_equiv π
      (fun i : Fin R => longCodeLowDegreeInfluence (q := q) (R := R) L g (π i))
      (fun i : Fin R => longCodeLowDegreeInfluence (q := q) (R := R) L g i)
      (fun _ => rfl)
  have hg_sum :
      (∑ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) L g (π i))
        ≤ (L : ℝ) := by
    rw [hperm]
    have hinf := sum_longCodeLowDegreeInfluence_le (q := q) (R := R) L g
    have hvar := longCodeVariance_le_one_of_unitInterval_basic
      (q := q) (R := R) hg0 hg1
    have hmul :
        (L : ℝ) * longCodeVariance g ≤ (L : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg L)
    nlinarith
  have hsum :
      (∑ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) L f i) +
          ∑ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) L g (π i)
        ≤
      (L : ℝ) + (L : ℝ) := by
    linarith
  exact le_trans hraw (mul_le_mul_of_nonneg_left hsum hθ)

/--
A fiberwise product-replacement theorem gives the per-fiber no-common theorem
whenever the selected no-common threshold makes the product error small.
-/
theorem twoFunctionNoCommon_of_fiberwiseLinearProductReplacementWithMeanError
    {q : ℕ} [NeZero q] {ρ Λ δ epsMean epsReplace epsProduct θ : ℝ} {L : ℕ}
    (hΛ : 0 ≤ Λ) (hθ : 0 ≤ θ)
    (hproduct : Λ * (θ * ((L : ℝ) + (L : ℝ))) ≤ epsProduct / q)
    (H :
      TwoFunctionLinearProductReplacementWithMeanErrorQary q ρ L
        Λ δ epsMean epsReplace) :
    TwoFunctionNoCommonInfluenceInvarianceQary q ρ
      (longCodeBorellFiberBenchmark q ρ (epsMean + epsReplace + epsProduct))
      L θ := by
  intro R _instR π f g hf0 hf1 hg0 hg1 hfmean hgmean hno
  rcases H.replacement π f g hf0 hf1 hg0 hg1 hfmean hgmean with
    ⟨F, G, hFmean, hGmean, hreplace⟩
  have hgauss :
      H.data.cross F G ≤ longCodeBorellFiberBenchmark q ρ epsMean :=
    gaussian_cross_borell_approx_mean_le_fiberBenchmark
      (q := q) H.data F G H.mean_bound hFmean hGmean
  have hoverlap :
      longCodeFiberInfluenceProductOverlap (q := q) (R := R) L π f g
        ≤ θ * ((L : ℝ) + (L : ℝ)) :=
    longCodeFiberInfluenceProductOverlap_le_threshold_mul_two_degree_of_noCommon
      (q := q) (R := R) L hθ π f g hf0 hf1 hg0 hg1 hno
  have hprod :
      Λ * longCodeFiberInfluenceProductOverlap (q := q) (R := R) L π f g
        ≤ epsProduct / q :=
    le_trans (mul_le_mul_of_nonneg_left hoverlap hΛ) hproduct
  unfold longCodeBorellFiberBenchmark at hgauss ⊢
  calc
    longCodeInner (q := q) (R := R) f
        (longCodeNoise (q := q) (R := R) ρ
          (longCodePermuteRealFunc (q := q) (R := R) π g))
        ≤ H.data.cross F G +
            Λ * longCodeFiberInfluenceProductOverlap (q := q) (R := R) L π f g +
              epsReplace / q := hreplace
    _ ≤ (borelGamma ρ (1 / q) + epsMean / q) + epsProduct / q +
          epsReplace / q := by
          linarith
    _ = borelGamma ρ (1 / q) + (epsMean + epsReplace + epsProduct) / q := by
          ring

/--
Existential no-common-influence theorem derived from the stronger fiberwise
linear product replacement theorem.
-/
theorem twoFunctionNoCommonExistence_of_fiberwiseLinearProductReplacementWithMeanErrorExists
    {q : ℕ} [NeZero q] {ρ : ℝ}
    (H : TwoFunctionLinearProductReplacementWithMeanErrorExistsQary q ρ) :
    TwoFunctionNoCommonInfluenceInvarianceExistsQary q ρ := by
  intro eps heps
  let epsPart : ℝ := eps / 3
  have hepsPart : 0 < epsPart := by
    unfold epsPart
    positivity
  rcases H hepsPart hepsPart with ⟨L, Λ, δ, _hδ, ⟨Hfiber⟩, hΛ⟩
  let denom : ℝ := (Λ + 1) * ((L : ℝ) + (L : ℝ) + 1)
  let θ : ℝ := (epsPart / q) / denom
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hΛ_one_pos : 0 < Λ + 1 := by
    linarith
  have hLsum_nonneg : 0 ≤ (L : ℝ) + (L : ℝ) := by
    positivity
  have hLsum_one_pos : 0 < (L : ℝ) + (L : ℝ) + 1 := by
    positivity
  have hdenom_pos : 0 < denom := by
    unfold denom
    exact mul_pos hΛ_one_pos hLsum_one_pos
  have hθ_pos : 0 < θ := by
    unfold θ
    positivity
  have hθ_nonneg : 0 ≤ θ := le_of_lt hθ_pos
  have hΛL_le_denom :
      Λ * ((L : ℝ) + (L : ℝ)) ≤ denom := by
    unfold denom
    nlinarith
  have hθ_denom :
      θ * denom = epsPart / q := by
    unfold θ
    field_simp [ne_of_gt hdenom_pos]
  have hproduct :
      Λ * (θ * ((L : ℝ) + (L : ℝ))) ≤ epsPart / q := by
    have hmul :=
      mul_le_mul_of_nonneg_left hΛL_le_denom hθ_nonneg
    nlinarith
  refine ⟨L, θ, hθ_pos, ?_⟩
  have htotal : epsPart + epsPart + epsPart = eps := by
    unfold epsPart
    ring
  intro R _instR π f g hf0 hf1 hg0 hg1 hfmean hgmean hno
  have hnc :
      TwoFunctionNoCommonInfluenceInvarianceQary q ρ
        (longCodeBorellFiberBenchmark q ρ (epsPart + epsPart + epsPart))
        L θ :=
    twoFunctionNoCommon_of_fiberwiseLinearProductReplacementWithMeanError
      (q := q) (ρ := ρ) (Λ := Λ) (δ := δ)
      (epsMean := epsPart) (epsReplace := epsPart)
      (epsProduct := epsPart) (θ := θ) (L := L)
      hΛ hθ_nonneg hproduct Hfiber
  have hres :=
    hnc (R := R) π f g hf0 hf1 hg0 hg1 hfmean hgmean hno
  rwa [htotal] at hres

end

end UniqueGames.ConstantRegime
