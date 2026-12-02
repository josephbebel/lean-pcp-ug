import UniqueGames.ConstantRegime.InfluenceList.TwoEndpoint.FinitePreprocessing
import UniqueGames.ConstantRegime.InfluenceList.FiberwiseNoCommon

/-!
# UniqueGames.ConstantRegime.InfluenceList.Smoothed.ProductReplacement

Substantive assembly point for the long-code product route.

The analytic Lindeberg theorem should be proved for the smoothed low-degree
objects, not for the original sharp fibers.  This file states that smoothed
replacement theorem and proves the finite reduction from it to the existing
product-modulus local soundness surface.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

open Filter
open scoped BigOperators

noncomputable section

/--
Control needed to compare the Gaussian Borell benchmark at the smoothed
correlation parameter `rhoFrom` with the target parameter `rhoTo`.
-/
def BorellGammaRhoComparisonAtBalancedMean
    (q : ℕ) [NeZero q] (rhoFrom rhoTo eps : ℝ) : Prop :=
  borelGamma rhoFrom (1 / q) ≤ borelGamma rhoTo (1 / q) + eps / q

/--
Arbitrarily accurate comparison of the balanced Borell benchmark at
`rhoFrom` with the benchmark at `rhoTo`.
-/
def BorellGammaRhoComparisonAvailableAtBalancedMean
    (q : ℕ) [NeZero q] (rhoFrom rhoTo : ℝ) : Prop :=
  ∀ {eps : ℝ}, 0 < eps →
    BorellGammaRhoComparisonAtBalancedMean q rhoFrom rhoTo eps

/-- No rho-comparison error is needed when the source and target correlations agree. -/
theorem borellGammaRhoComparisonAtBalancedMean_refl
    (q : ℕ) [NeZero q] (rho : ℝ) {eps : ℝ} (heps : 0 ≤ eps) :
    BorellGammaRhoComparisonAtBalancedMean q rho rho eps := by
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  unfold BorellGammaRhoComparisonAtBalancedMean
  have hdiv_nonneg : 0 ≤ eps / (q : ℝ) := div_nonneg heps (le_of_lt hq_pos)
  linarith

/-- Arbitrarily accurate rho-comparison at equal correlations. -/
theorem borellGammaRhoComparisonAvailableAtBalancedMean_refl
    (q : ℕ) [NeZero q] (rho : ℝ) :
    BorellGammaRhoComparisonAvailableAtBalancedMean q rho rho := by
  intro eps heps
  exact borellGammaRhoComparisonAtBalancedMean_refl q rho (le_of_lt heps)

/-- Choose a degree cutoff making the cross-Fourier tail smaller than `eps / q`. -/
theorem exists_degree_for_crossFourierTail_le_div_q
    (q : ℕ) [NeZero q] {rho eps : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) (heps : 0 < eps) :
    ∃ L : ℕ, rho ^ (L + 1) ≤ eps / q := by
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have heta : 0 < eps / q := div_pos heps hq_pos
  have ht :
      Tendsto (fun n : ℕ => rho ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hrho0 hrho1
  have hsmall : ∀ᶠ n : ℕ in atTop, rho ^ n < eps / q :=
    ht (Iio_mem_nhds heta)
  rcases Filter.eventually_atTop.1 hsmall with ⟨N, hN⟩
  exact ⟨N, le_of_lt (hN (N + 1) (Nat.le_succ N))⟩

/--
Smoothed low-degree two-function linear replacement theorem.

This is the analytic theorem that remains after finite smoothing/truncation:
for each bounded balanced fiber pair, the smoothed low-degree complex
correlation at `rhoPrime` is bounded by a Gaussian cross term plus a linear
product-influence error.
-/
structure TwoFunctionSmoothedLowDegreeLinearReplacementWithMeanErrorQary
    (q : ℕ) [NeZero q] (rhoPrime lam : ℝ) (L : ℕ)
    (Λ δ epsMean epsSmooth : ℝ) where
  GaussianModel : Type
  data : Gaussian.CrossBorellReductionData GaussianModel rhoPrime
  mean_bound : BorellGammaMeanNeighborhoodBound q rhoPrime δ (epsMean / q)
  replacement :
    ∀ {R : ℕ} [NeZero R],
      ∀ (π : Equiv.Perm (Fin R)) (f g : LongCodeRealFunc q R),
        (∀ x, 0 ≤ f x) →
        (∀ x, f x ≤ 1) →
        (∀ x, 0 ≤ g x) →
        (∀ x, g x ≤ 1) →
        longCodeMean f = 1 / q →
        longCodeMean g = 1 / q →
          ∃ F G : GaussianModel,
            |data.mean F - 1 / q| ≤ δ ∧
            |data.mean G - 1 / q| ≤ δ ∧
              (longCodeSmoothedLowDegreeFiberComplexCross
                (q := q) (R := R) rhoPrime lam L f
                (longCodePermuteRealFunc (q := q) (R := R) π g)).re
                ≤
              data.cross F G +
                Λ * longCodeFiberInfluenceProductOverlap
                  (q := q) (R := R) L π f g +
                  epsSmooth / q

/--
The smoothed low-degree replacement theorem implies the product-modulus local
bound for the original transported edge verifier.

This theorem performs the nontrivial finite accounting:
finite truncation tail, summation over answer fibers, product-overlap
aggregation, approximate-mean Gaussian cross-Borell, and comparison of the
smoothed Gaussian benchmark at `rhoPrime` back to the target `rho`.
-/
theorem productModulusLocalBound_of_smoothedLowDegreeLinearReplacementWithMeanError
    {q : ℕ} [NeZero q]
    {rho rhoPrime lam Λ δ epsMean epsSmooth epsTail epsRho : ℝ} {L : ℕ}
    (H :
      TwoFunctionSmoothedLowDegreeLinearReplacementWithMeanErrorQary q
        rhoPrime lam L Λ δ epsMean epsSmooth)
    (hΛ : 0 ≤ Λ)
    (hrho : rho = rhoPrime * lam ^ 2)
    (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (htail : rho ^ (L + 1) ≤ epsTail / q)
    (hrhoCompare :
      BorellGammaRhoComparisonAtBalancedMean q rhoPrime rho epsRho) :
    LongCodeProductInfluenceModulusLocalBound q rho
      (longCodeBorellPartitionBenchmark q rho
        (epsMean + epsSmooth + epsTail + epsRho))
      (fun t : ℝ => Λ * t) L := by
  classical
  intro R _instR π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hpre :=
    longCodeTransportedPartitionCrossAcceptance_le_re_smoothedLowDegreePartitionComplexCross_add_tail
      (q := q) (R := R) (rhoPrime := rhoPrime) (lam := lam)
      (ε := epsTail / q) hrho hrho0 hrho1 htail π
      h0non h0sum h1non h1sum
  have hpre_tail :
      longCodeTransportedPartitionCrossAcceptance
          (q := q) (R := R) π rho h0 h1
        ≤
      (longCodeSmoothedLowDegreePartitionComplexCross
        (q := q) (R := R) rhoPrime lam L h0
        (longCodeTransportPartition (q := q) (R := R) π h1)).re +
        epsTail := by
    have htail_sum : (q : ℝ) * (epsTail / q) = epsTail := by
      field_simp [hq_ne]
    simpa [htail_sum] using hpre
  have hrep :
      ∀ a : LongCodeValue q,
        ∃ F G : H.GaussianModel,
          |H.data.mean F - 1 / q| ≤ δ ∧
          |H.data.mean G - 1 / q| ≤ δ ∧
            (longCodeSmoothedLowDegreeFiberComplexCross
              (q := q) (R := R) rhoPrime lam L (h0 a)
              (longCodePermuteRealFunc (q := q) (R := R) π (h1 a))).re
              ≤
            H.data.cross F G +
              Λ * longCodeFiberInfluenceProductOverlap
                (q := q) (R := R) L π (h0 a) (h1 a) +
                epsSmooth / q := by
    intro a
    exact H.replacement π (h0 a) (h1 a)
      (fun x => h0non a x)
      (fun x => LongCodeInfluencePartition_le_one h0non h0sum a x)
      (fun x => h1non a x)
      (fun x => LongCodeInfluencePartition_le_one h1non h1sum a x)
      (h0bal a) (h1bal a)
  choose F G hFmean hGmean hsmoothed using hrep
  have hsmoothed_sum :
      (longCodeSmoothedLowDegreePartitionComplexCross
        (q := q) (R := R) rhoPrime lam L h0
        (longCodeTransportPartition (q := q) (R := R) π h1)).re
        ≤
      (∑ a : LongCodeValue q, H.data.cross (F a) (G a)) +
        Λ * (∑ a : LongCodeValue q,
          longCodeFiberInfluenceProductOverlap
            (q := q) (R := R) L π (h0 a) (h1 a)) +
          epsSmooth := by
    unfold longCodeSmoothedLowDegreePartitionComplexCross
      longCodeSmoothedLowDegreeFiberComplexCross
      longCodeTransportPartition
    calc
      (∑ a : LongCodeValue q,
          longCodeComplexInner (q := q) (R := R)
            (longCodeSmoothedLowDegreeByScaleC (q := q) (R := R) lam L (h0 a))
            (longCodeNoiseC (q := q) (R := R) rhoPrime
              (longCodeSmoothedLowDegreeByScaleC (q := q) (R := R) lam L
                (longCodePermuteRealFunc (q := q) (R := R) π (h1 a))))).re
          =
        ∑ a : LongCodeValue q,
          (longCodeComplexInner (q := q) (R := R)
            (longCodeSmoothedLowDegreeByScaleC (q := q) (R := R) lam L (h0 a))
            (longCodeNoiseC (q := q) (R := R) rhoPrime
              (longCodeSmoothedLowDegreeByScaleC (q := q) (R := R) lam L
                (longCodePermuteRealFunc (q := q) (R := R) π (h1 a))))).re := by
            simp
      _ ≤
        ∑ a : LongCodeValue q,
          (H.data.cross (F a) (G a) +
            Λ * longCodeFiberInfluenceProductOverlap
              (q := q) (R := R) L π (h0 a) (h1 a) +
              epsSmooth / q) := by
            exact Finset.sum_le_sum fun a _ha => hsmoothed a
      _ =
        (∑ a : LongCodeValue q, H.data.cross (F a) (G a)) +
          Λ * (∑ a : LongCodeValue q,
            longCodeFiberInfluenceProductOverlap
              (q := q) (R := R) L π (h0 a) (h1 a)) +
            epsSmooth := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          rw [← Finset.mul_sum]
          simp [Finset.sum_const, nsmul_eq_mul, LongCodeValue, ZMod.card]
          field_simp [hq_ne]
  have hoverlap :
      (∑ a : LongCodeValue q,
        longCodeFiberInfluenceProductOverlap
          (q := q) (R := R) L π (h0 a) (h1 a))
        ≤
      longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1 :=
    sum_longCodeFiberInfluenceProductOverlap_le_scoreOverlap
      (q := q) (R := R) L π h0 h1
  have hoverlap_mul :
      Λ * (∑ a : LongCodeValue q,
        longCodeFiberInfluenceProductOverlap
          (q := q) (R := R) L π (h0 a) (h1 a))
        ≤
      Λ * longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1 :=
    mul_le_mul_of_nonneg_left hoverlap hΛ
  have hgauss :
      (∑ a : LongCodeValue q, H.data.cross (F a) (G a))
        ≤
      longCodeBorellPartitionBenchmark q rhoPrime epsMean :=
    gaussian_partition_cross_borell_approx_mean_le_partitionBenchmark
      (q := q) H.data F G H.mean_bound hFmean hGmean
  have hgamma_rho :
      (q : ℝ) * borelGamma rhoPrime (1 / q)
        ≤
      (q : ℝ) * borelGamma rho (1 / q) + epsRho := by
    unfold BorellGammaRhoComparisonAtBalancedMean at hrhoCompare
    have hmul :=
      mul_le_mul_of_nonneg_left hrhoCompare (le_of_lt hq_pos)
    have hcancel : (q : ℝ) * (epsRho / q) = epsRho := by
      field_simp [hq_ne]
    linarith
  have hbenchmark_rho :
      longCodeBorellPartitionBenchmark q rhoPrime epsMean
        ≤
      longCodeBorellPartitionBenchmark q rho (epsMean + epsRho) := by
    unfold longCodeBorellPartitionBenchmark
    linarith
  calc
    longCodeTransportedPartitionCrossAcceptance
        (q := q) (R := R) π rho h0 h1
        ≤
      (longCodeSmoothedLowDegreePartitionComplexCross
        (q := q) (R := R) rhoPrime lam L h0
        (longCodeTransportPartition (q := q) (R := R) π h1)).re +
        epsTail := hpre_tail
    _ ≤
      ((∑ a : LongCodeValue q, H.data.cross (F a) (G a)) +
          Λ * (∑ a : LongCodeValue q,
            longCodeFiberInfluenceProductOverlap
              (q := q) (R := R) L π (h0 a) (h1 a)) +
            epsSmooth) +
        epsTail := by
          linarith
    _ ≤
      longCodeBorellPartitionBenchmark q rhoPrime epsMean +
          Λ * longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1 +
            epsSmooth +
            epsTail := by
          linarith
    _ ≤
      longCodeBorellPartitionBenchmark q rho (epsMean + epsRho) +
          Λ * longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1 +
            epsSmooth +
            epsTail := by
          linarith
    _ =
      longCodeBorellPartitionBenchmark q rho
          (epsMean + epsSmooth + epsTail + epsRho) +
        Λ * longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1 := by
          unfold longCodeBorellPartitionBenchmark
          ring

/--
Bundled parameter choice for the smoothed two-function route at a target
correlation `rho` and total local error `epsLocal`.

This records the real paper bookkeeping: choose `rhoPrime`, `lam`, a degree
cutoff, a linear product coefficient, and an error split so that
`rho = rhoPrime * lam^2`, the high-degree tail is small, the Borell benchmark
at `rhoPrime` compares to the target benchmark at `rho`, and the smoothed
low-degree replacement theorem is available.
-/
structure SmoothedProductReplacementParameters
    (q : ℕ) [NeZero q] (rho epsLocal : ℝ) where
  rhoPrime : ℝ
  lam : ℝ
  L : ℕ
  Λ : ℝ
  δ : ℝ
  epsMean : ℝ
  epsSmooth : ℝ
  epsTail : ℝ
  epsRho : ℝ
  total_error : epsMean + epsSmooth + epsTail + epsRho = epsLocal
  Lambda_nonneg : 0 ≤ Λ
  rho_factor : rho = rhoPrime * lam ^ 2
  tail : rho ^ (L + 1) ≤ epsTail / q
  rho_compare : BorellGammaRhoComparisonAtBalancedMean q rhoPrime rho epsRho
  analytic :
    Nonempty
      (TwoFunctionSmoothedLowDegreeLinearReplacementWithMeanErrorQary q
        rhoPrime lam L Λ δ epsMean epsSmooth)

/--
A bundled smoothed parameter choice implies the original product-modulus local
theorem at the requested total local error.
-/
theorem productModulusLocalBound_of_smoothedProductReplacementParameters
    {q : ℕ} [NeZero q] {rho epsLocal : ℝ}
    (P : SmoothedProductReplacementParameters q rho epsLocal)
    (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1) :
    LongCodeProductInfluenceModulusLocalBound q rho
      (longCodeBorellPartitionBenchmark q rho epsLocal)
      (fun t : ℝ => P.Λ * t) P.L := by
  rcases P.analytic with ⟨H⟩
  have hlocal :
      LongCodeProductInfluenceModulusLocalBound q rho
        (longCodeBorellPartitionBenchmark q rho
          (P.epsMean + P.epsSmooth + P.epsTail + P.epsRho))
        (fun t : ℝ => P.Λ * t) P.L :=
    productModulusLocalBound_of_smoothedLowDegreeLinearReplacementWithMeanError
      (q := q) (rho := rho) (rhoPrime := P.rhoPrime) (lam := P.lam)
      (Λ := P.Λ) (δ := P.δ) (epsMean := P.epsMean)
      (epsSmooth := P.epsSmooth) (epsTail := P.epsTail)
      (epsRho := P.epsRho) (L := P.L)
      H P.Lambda_nonneg P.rho_factor hrho0 hrho1 P.tail P.rho_compare
  intro R _instR π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
  have hlocal' :=
    hlocal (R := R) π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
  have hbenchmark :
      longCodeBorellPartitionBenchmark q rho
          (P.epsMean + P.epsSmooth + P.epsTail + P.epsRho)
        =
      longCodeBorellPartitionBenchmark q rho epsLocal :=
    congrArg (longCodeBorellPartitionBenchmark q rho) P.total_error
  calc
    longCodeTransportedPartitionCrossAcceptance (q := q) (R := R) π rho h0 h1
        ≤
      longCodeBorellPartitionBenchmark q rho
          (P.epsMean + P.epsSmooth + P.epsTail + P.epsRho) +
        (fun t : ℝ => P.Λ * t)
          (longCodeInfluenceScoreOverlap (q := q) (R := R) P.L π h0 h1) := hlocal'
    _ =
      longCodeBorellPartitionBenchmark q rho epsLocal +
        (fun t : ℝ => P.Λ * t)
          (longCodeInfluenceScoreOverlap (q := q) (R := R) P.L π h0 h1) := by
        rw [hbenchmark]

/--
Paper-style smoothed product replacement theorem: for every local error, the
analytic/smoothing proof can choose parameters satisfying
`SmoothedProductReplacementParameters`.
-/
def SmoothedProductReplacementExistsQary
    (q : ℕ) [NeZero q] (rho : ℝ) : Prop :=
  ∀ {epsLocal : ℝ}, 0 < epsLocal →
    Nonempty (SmoothedProductReplacementParameters q rho epsLocal)

/--
Analytic availability of the smoothed low-degree replacement theorem after the
smoothing parameter and target degree cutoff have been fixed.

This is the natural Lindeberg/MOO theorem shape for the route: once finite
preprocessing chooses `L`, the analytic proof supplies a linear product
coefficient and a Gaussian mean radius for the requested mean and replacement
errors.
-/
def TwoFunctionSmoothedLowDegreeLinearReplacementAvailableQary
    (q : ℕ) [NeZero q] (rhoPrime lam : ℝ) : Prop :=
  ∀ {L : ℕ} {epsMean epsSmooth : ℝ},
    0 < epsMean → 0 < epsSmooth →
      ∃ Λ : ℝ, ∃ δ : ℝ,
        0 ≤ Λ ∧
          Nonempty
            (TwoFunctionSmoothedLowDegreeLinearReplacementWithMeanErrorQary q
              rhoPrime lam L Λ δ epsMean epsSmooth)

/--
Build the paper-facing smoothed replacement parameter package from the natural
analytic availability theorem.

The proof performs the finite bookkeeping from the paper: split the requested
local error into mean, smoothing/replacement, Fourier-tail, and rho-comparison
allowances; choose the degree cutoff from the tail estimate; then ask the
analytic theorem for the smoothed low-degree replacement at that cutoff.
-/
theorem smoothedProductReplacementExists_of_smoothedLowDegreeAvailable
    {q : ℕ} [NeZero q] {rho rhoPrime lam : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (hrho_factor : rho = rhoPrime * lam ^ 2)
    (hrho_compare :
      BorellGammaRhoComparisonAvailableAtBalancedMean q rhoPrime rho)
    (H :
      TwoFunctionSmoothedLowDegreeLinearReplacementAvailableQary q
        rhoPrime lam) :
    SmoothedProductReplacementExistsQary q rho := by
  intro epsLocal hepsLocal
  let epsPart : ℝ := epsLocal / 4
  have hepsPart : 0 < epsPart := by
    unfold epsPart
    positivity
  rcases exists_degree_for_crossFourierTail_le_div_q
      (q := q) (rho := rho) (eps := epsPart)
      hrho0 hrho1 hepsPart with
    ⟨L, htail⟩
  rcases H (L := L) (epsMean := epsPart) (epsSmooth := epsPart)
      hepsPart hepsPart with
    ⟨Λ, δ, hΛ, Hanalytic⟩
  refine ⟨?_⟩
  exact
    { rhoPrime := rhoPrime
      lam := lam
      L := L
      Λ := Λ
      δ := δ
      epsMean := epsPart
      epsSmooth := epsPart
      epsTail := epsPart
      epsRho := epsPart
      total_error := by
        unfold epsPart
        ring
      Lambda_nonneg := hΛ
      rho_factor := hrho_factor
      tail := htail
      rho_compare := hrho_compare hepsPart
      analytic := Hanalytic }

/--
Specialization of the smoothed parameter construction when the analytic theorem
is available directly at the target correlation.  This removes the separate
rho-comparison input and sets the smoothing scale to `1`.
-/
theorem smoothedProductReplacementExists_of_targetSmoothedLowDegreeAvailable
    {q : ℕ} [NeZero q] {rho : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (H :
      TwoFunctionSmoothedLowDegreeLinearReplacementAvailableQary q rho 1) :
    SmoothedProductReplacementExistsQary q rho := by
  exact smoothedProductReplacementExists_of_smoothedLowDegreeAvailable
    (q := q) (rho := rho) (rhoPrime := rho) (lam := 1)
    hrho0 hrho1
    (by ring)
    (borellGammaRhoComparisonAvailableAtBalancedMean_refl q rho)
    H

/--
The smoothed low-degree product replacement theorem implies the per-fiber
no-common-influence theorem, once the no-common threshold makes the fiberwise
product-overlap error small.

This is the threshold version of the product route from the paper: no common
low-degree influence turns the product-overlap term into a small scalar error.
-/
theorem twoFunctionNoCommon_of_smoothedLowDegreeLinearReplacementWithMeanError
    {q : ℕ} [NeZero q]
    {rho rhoPrime lam Λ δ epsMean epsSmooth epsTail epsRho epsProduct θ : ℝ}
    {L : ℕ}
    (H :
      TwoFunctionSmoothedLowDegreeLinearReplacementWithMeanErrorQary q
        rhoPrime lam L Λ δ epsMean epsSmooth)
    (hΛ : 0 ≤ Λ) (hθ : 0 ≤ θ)
    (hrho : rho = rhoPrime * lam ^ 2)
    (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (htail : rho ^ (L + 1) ≤ epsTail / q)
    (hrhoCompare :
      BorellGammaRhoComparisonAtBalancedMean q rhoPrime rho epsRho)
    (hproduct : Λ * (θ * ((L : ℝ) + (L : ℝ))) ≤ epsProduct / q) :
    TwoFunctionNoCommonInfluenceInvarianceQary q rho
      (longCodeBorellFiberBenchmark q rho
        (epsMean + epsSmooth + epsTail + epsRho + epsProduct))
      L θ := by
  intro R _instR π f g hf0 hf1 hg0 hg1 hfmean hgmean hno
  have hpre :
      longCodeInner (q := q) (R := R) f
          (longCodeNoise (q := q) (R := R) rho
            (longCodePermuteRealFunc (q := q) (R := R) π g))
        ≤
      (longCodeSmoothedLowDegreeFiberComplexCross
          (q := q) (R := R) rhoPrime lam L f
          (longCodePermuteRealFunc (q := q) (R := R) π g)).re +
        epsTail / q :=
    longCodeInner_le_re_complexInner_smoothedLowDegreeByScaleC_noiseC_add_eps
      (q := q) (R := R) (rho := rho) (rhoPrime := rhoPrime)
      (lam := lam) (ε := epsTail / q) hrho hrho0 hrho1 htail
      (f := f) (g := longCodePermuteRealFunc (q := q) (R := R) π g)
      hf0 hf1
      (longCodePermuteRealFunc_nonneg (q := q) (R := R) π g hg0)
      (longCodePermuteRealFunc_le_one (q := q) (R := R) π g hg1)
  rcases H.replacement π f g hf0 hf1 hg0 hg1 hfmean hgmean with
    ⟨F, G, hFmean, hGmean, hreplace⟩
  have hgauss :
      H.data.cross F G ≤ longCodeBorellFiberBenchmark q rhoPrime epsMean :=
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
  have hgamma_rho :
      borelGamma rhoPrime (1 / q) ≤ borelGamma rho (1 / q) + epsRho / q := by
    exact hrhoCompare
  unfold longCodeBorellFiberBenchmark at hgauss ⊢
  calc
    longCodeInner (q := q) (R := R) f
        (longCodeNoise (q := q) (R := R) rho
          (longCodePermuteRealFunc (q := q) (R := R) π g))
        ≤
      (longCodeSmoothedLowDegreeFiberComplexCross
          (q := q) (R := R) rhoPrime lam L f
          (longCodePermuteRealFunc (q := q) (R := R) π g)).re +
        epsTail / q := hpre
    _ ≤
      (H.data.cross F G +
          Λ * longCodeFiberInfluenceProductOverlap (q := q) (R := R) L π f g +
            epsSmooth / q) +
        epsTail / q := by
          linarith
    _ ≤
      (borelGamma rhoPrime (1 / q) + epsMean / q) +
          epsProduct / q + epsSmooth / q + epsTail / q := by
          linarith
    _ ≤
      (borelGamma rho (1 / q) + epsRho / q) +
          epsMean / q + epsProduct / q + epsSmooth / q + epsTail / q := by
          linarith
    _ =
      borelGamma rho (1 / q) +
        (epsMean + epsSmooth + epsTail + epsRho + epsProduct) / q := by
          ring

/--
The bundled smoothed product-replacement theorem supplies the paper-style
existential no-common theorem, under the usual target-correlation range.
-/
theorem twoFunctionNoCommonExistence_of_smoothedProductReplacementExists
    {q : ℕ} [NeZero q] {rho : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (H : SmoothedProductReplacementExistsQary q rho) :
    TwoFunctionNoCommonInfluenceInvarianceExistsQary q rho := by
  intro eps heps
  let epsPart : ℝ := eps / 5
  let epsLocal : ℝ := epsPart + epsPart + epsPart + epsPart
  have hepsPart : 0 < epsPart := by
    unfold epsPart
    positivity
  have hepsLocal : 0 < epsLocal := by
    unfold epsLocal
    positivity
  rcases H hepsLocal with ⟨P⟩
  let denom : ℝ := (P.Λ + 1) * ((P.L : ℝ) + (P.L : ℝ) + 1)
  let θ : ℝ := (epsPart / q) / denom
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hΛ_one_pos : 0 < P.Λ + 1 := by
    linarith [P.Lambda_nonneg]
  have hLsum_one_pos : 0 < (P.L : ℝ) + (P.L : ℝ) + 1 := by
    positivity
  have hdenom_pos : 0 < denom := by
    unfold denom
    exact mul_pos hΛ_one_pos hLsum_one_pos
  have hθ_pos : 0 < θ := by
    unfold θ
    exact div_pos (div_pos hepsPart hq_pos) hdenom_pos
  have hθ_nonneg : 0 ≤ θ := le_of_lt hθ_pos
  have hΛL_le_denom :
      P.Λ * ((P.L : ℝ) + (P.L : ℝ)) ≤ denom := by
    have hLsum_nonneg : 0 ≤ (P.L : ℝ) + (P.L : ℝ) := by
      positivity
    unfold denom
    nlinarith [P.Lambda_nonneg, hLsum_nonneg]
  have hθ_denom : θ * denom = epsPart / q := by
    unfold θ
    field_simp [ne_of_gt hdenom_pos]
  have hproduct :
      P.Λ * (θ * ((P.L : ℝ) + (P.L : ℝ))) ≤ epsPart / q := by
    have hmul := mul_le_mul_of_nonneg_left hΛL_le_denom hθ_nonneg
    nlinarith
  refine ⟨P.L, θ, hθ_pos, ?_⟩
  rcases P.analytic with ⟨Hanalytic⟩
  have hnc :
      TwoFunctionNoCommonInfluenceInvarianceQary q rho
        (longCodeBorellFiberBenchmark q rho
          (P.epsMean + P.epsSmooth + P.epsTail + P.epsRho + epsPart))
        P.L θ :=
    twoFunctionNoCommon_of_smoothedLowDegreeLinearReplacementWithMeanError
      (q := q) (rho := rho) (rhoPrime := P.rhoPrime) (lam := P.lam)
      (Λ := P.Λ) (δ := P.δ) (epsMean := P.epsMean)
      (epsSmooth := P.epsSmooth) (epsTail := P.epsTail)
      (epsRho := P.epsRho) (epsProduct := epsPart)
      (θ := θ) (L := P.L)
      Hanalytic P.Lambda_nonneg hθ_nonneg P.rho_factor hrho0 hrho1
      P.tail P.rho_compare hproduct
  intro R _instR π f g hf0 hf1 hg0 hg1 hfmean hgmean hno
  have hres :=
    hnc (R := R) π f g hf0 hf1 hg0 hg1 hfmean hgmean hno
  have htotal :
      P.epsMean + P.epsSmooth + P.epsTail + P.epsRho + epsPart = eps := by
    calc
      P.epsMean + P.epsSmooth + P.epsTail + P.epsRho + epsPart
          = epsLocal + epsPart := by rw [P.total_error]
      _ = eps := by
          unfold epsLocal epsPart
          ring
  have hbenchmark :
      longCodeBorellFiberBenchmark q rho
          (P.epsMean + P.epsSmooth + P.epsTail + P.epsRho + epsPart)
        =
      longCodeBorellFiberBenchmark q rho eps :=
    congrArg (longCodeBorellFiberBenchmark q rho) htotal
  rwa [hbenchmark] at hres

/--
The natural smoothed low-degree analytic availability theorem supplies the
paper-style existential no-common-influence theorem.
-/
theorem twoFunctionNoCommonExistence_of_smoothedLowDegreeAvailable
    {q : ℕ} [NeZero q] {rho rhoPrime lam : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (hrho_factor : rho = rhoPrime * lam ^ 2)
    (hrho_compare :
      BorellGammaRhoComparisonAvailableAtBalancedMean q rhoPrime rho)
    (H :
      TwoFunctionSmoothedLowDegreeLinearReplacementAvailableQary q
        rhoPrime lam) :
    TwoFunctionNoCommonInfluenceInvarianceExistsQary q rho := by
  exact twoFunctionNoCommonExistence_of_smoothedProductReplacementExists
    (q := q) (rho := rho) hrho0 (le_of_lt hrho1)
    (smoothedProductReplacementExists_of_smoothedLowDegreeAvailable
      (q := q) (rho := rho) (rhoPrime := rhoPrime) (lam := lam)
      hrho0 hrho1 hrho_factor hrho_compare H)

/--
Target-correlation version of the existential no-common theorem obtained from
the smoothed low-degree route.
-/
theorem twoFunctionNoCommonExistence_of_targetSmoothedLowDegreeAvailable
    {q : ℕ} [NeZero q] {rho : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (H :
      TwoFunctionSmoothedLowDegreeLinearReplacementAvailableQary q rho 1) :
    TwoFunctionNoCommonInfluenceInvarianceExistsQary q rho := by
  exact twoFunctionNoCommonExistence_of_smoothedLowDegreeAvailable
    (q := q) (rho := rho) (rhoPrime := rho) (lam := 1)
    hrho0 hrho1 (by ring)
    (borellGammaRhoComparisonAvailableAtBalancedMean_refl q rho) H

section

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/--
Final folded-verifier closure from the smoothed low-degree product replacement
route, with `gamma` chosen as the actual Borell partition margin.
-/
theorem _root_.UniqueGames.PermutationOuter.exists_degree_threshold_gapBounds_of_smoothedProductReplacement_actualBorellMargin
    {q : ℕ} [NeZero q]
    {α epsLocal ν epsOut epsFinal : ℝ}
    (H :
      SmoothedProductReplacementExistsQary q (longCodeRhoOfAlpha α))
    (hq : 2 ≤ q)
    (hα : 0 < α ∧ α < 1)
    (hepsLocal_pos : 0 < epsLocal)
    (hepsLocal_lt_gap :
      epsLocal < 1 - (q : ℝ) *
        borelGamma (longCodeRhoOfAlpha α) (1 / q))
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal)
    (hν_nonneg : 0 ≤ ν)
    (hν :
      ν ≤ longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal / 4) :
    0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal ∧
      ∃ Ldeg : ℕ, ∃ Λ : ℝ, ∃ θ : ℝ,
        0 ≤ Λ ∧
          0 < θ ∧
            ∀ {N : ℕ},
              G.ListSound N ν →
              (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ) →
                (∃ F : G.FoldedProofFamily q,
                    1 - epsFinal ≤
                      G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
                  (∀ F : G.FoldedProofFamily q,
                    G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
                      ≤
                    1 - longCodeBorellPartitionMargin q
                      (longCodeRhoOfAlpha α) epsLocal / 4) := by
  rcases H hepsLocal_pos with ⟨P⟩
  have hα_unit : 0 ≤ α ∧ α ≤ 1 := ⟨le_of_lt hα.1, le_of_lt hα.2⟩
  have hρ_strict := longCodeRhoOfAlpha_pos_lt_one hα
  have hρ0 : 0 ≤ longCodeRhoOfAlpha α := le_of_lt hρ_strict.1
  have hρ1 : longCodeRhoOfAlpha α ≤ 1 := le_of_lt hρ_strict.2
  have hlocal :
      LongCodeProductInfluenceModulusLocalBound q (longCodeRhoOfAlpha α)
        (longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsLocal)
        (fun t : ℝ => P.Λ * t) P.L :=
    productModulusLocalBound_of_smoothedProductReplacementParameters
      (q := q) (rho := longCodeRhoOfAlpha α) P hρ0 hρ1
  have hmargin_pos :
      0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal :=
    longCodeBorellPartitionMargin_rhoOfAlpha_pos q hq hα hepsLocal_lt_gap
  have hBenchNonneg :
      0 ≤ longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsLocal :=
    longCodeBorellPartitionBenchmark_nonneg q
      (le_trans (by norm_num : 1 ≤ 2) hq) hρ_strict
      (le_of_lt hepsLocal_pos)
  refine ⟨hmargin_pos, ?_⟩
  rcases G.exists_threshold_gapBounds_of_productInfluenceModulus_baseMargin
      (q := q) (α := α)
      (σ := longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsLocal)
      (ν := ν) (epsOut := epsOut) (epsFinal := epsFinal)
      (γ := longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal)
      (Phi := fun t : ℝ => P.Λ * t) (Ldeg := P.L)
      hlocal
      (influenceScoreErrorModulusMonotone_linear P.Lambda_nonneg)
      (influenceScoreErrorModulusNonnegative_linear P.Lambda_nonneg)
      (influenceScoreErrorModulusSmallAtZero_linear P.Lambda_nonneg)
      hα_unit hBenchNonneg
      (by
        rw [longCodeBorellPartitionBenchmark_eq_one_sub_margin])
      hmargin_pos hOuterComplete hepsOut hCompleteBudget hν_nonneg hν with
    ⟨θ, hθ, hfinal⟩
  exact ⟨P.L, P.Λ, θ, P.Lambda_nonneg, hθ, hfinal⟩

/--
Final folded-verifier closure from the natural smoothed low-degree analytic
availability theorem.

Compared with
`exists_degree_threshold_gapBounds_of_smoothedProductReplacement_actualBorellMargin`,
this theorem performs the finite parameter construction internally: it splits
the local error, chooses the Fourier-tail cutoff, and packages the smoothed
replacement parameters before applying the product-modulus endpoint.
-/
theorem _root_.UniqueGames.PermutationOuter.exists_degree_threshold_gapBounds_of_smoothedLowDegreeAvailable_actualBorellMargin
    {q : ℕ} [NeZero q]
    {α epsLocal ν epsOut epsFinal rhoPrime lam : ℝ}
    (H :
      TwoFunctionSmoothedLowDegreeLinearReplacementAvailableQary q
        rhoPrime lam)
    (hrho_factor : longCodeRhoOfAlpha α = rhoPrime * lam ^ 2)
    (hrho_compare :
      BorellGammaRhoComparisonAvailableAtBalancedMean q rhoPrime
        (longCodeRhoOfAlpha α))
    (hq : 2 ≤ q)
    (hα : 0 < α ∧ α < 1)
    (hepsLocal_pos : 0 < epsLocal)
    (hepsLocal_lt_gap :
      epsLocal < 1 - (q : ℝ) *
        borelGamma (longCodeRhoOfAlpha α) (1 / q))
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal)
    (hν_nonneg : 0 ≤ ν)
    (hν :
      ν ≤ longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal / 4) :
    0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal ∧
      ∃ Ldeg : ℕ, ∃ Λ : ℝ, ∃ θ : ℝ,
        0 ≤ Λ ∧
          0 < θ ∧
            ∀ {N : ℕ},
              G.ListSound N ν →
              (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ) →
                (∃ F : G.FoldedProofFamily q,
                    1 - epsFinal ≤
                      G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
                  (∀ F : G.FoldedProofFamily q,
                    G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
                      ≤
                    1 - longCodeBorellPartitionMargin q
                      (longCodeRhoOfAlpha α) epsLocal / 4) := by
  have hρ_strict := longCodeRhoOfAlpha_pos_lt_one hα
  have Hparams :
      SmoothedProductReplacementExistsQary q (longCodeRhoOfAlpha α) :=
    smoothedProductReplacementExists_of_smoothedLowDegreeAvailable
      (q := q) (rho := longCodeRhoOfAlpha α)
      (rhoPrime := rhoPrime) (lam := lam)
      (le_of_lt hρ_strict.1) hρ_strict.2 hrho_factor
      hrho_compare H
  exact G.exists_degree_threshold_gapBounds_of_smoothedProductReplacement_actualBorellMargin
    (q := q) (α := α) (epsLocal := epsLocal) (ν := ν)
    (epsOut := epsOut) (epsFinal := epsFinal)
    Hparams hq hα hepsLocal_pos hepsLocal_lt_gap hOuterComplete
    hepsOut hCompleteBudget hν_nonneg hν

/--
Target-correlation version of the final smoothed low-degree endpoint.  This is
the cleanest downstream surface when no correlation change is needed in the
finite smoothing/truncation step.
-/
theorem _root_.UniqueGames.PermutationOuter.exists_degree_threshold_gapBounds_of_targetSmoothedLowDegreeAvailable_actualBorellMargin
    {q : ℕ} [NeZero q]
    {α epsLocal ν epsOut epsFinal : ℝ}
    (H :
      TwoFunctionSmoothedLowDegreeLinearReplacementAvailableQary q
        (longCodeRhoOfAlpha α) 1)
    (hq : 2 ≤ q)
    (hα : 0 < α ∧ α < 1)
    (hepsLocal_pos : 0 < epsLocal)
    (hepsLocal_lt_gap :
      epsLocal < 1 - (q : ℝ) *
        borelGamma (longCodeRhoOfAlpha α) (1 / q))
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal)
    (hν_nonneg : 0 ≤ ν)
    (hν :
      ν ≤ longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal / 4) :
    0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal ∧
      ∃ Ldeg : ℕ, ∃ Λ : ℝ, ∃ θ : ℝ,
        0 ≤ Λ ∧
          0 < θ ∧
            ∀ {N : ℕ},
              G.ListSound N ν →
              (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ) →
                (∃ F : G.FoldedProofFamily q,
                    1 - epsFinal ≤
                      G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
                  (∀ F : G.FoldedProofFamily q,
                    G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
                      ≤
                    1 - longCodeBorellPartitionMargin q
                      (longCodeRhoOfAlpha α) epsLocal / 4) := by
  exact G.exists_degree_threshold_gapBounds_of_smoothedLowDegreeAvailable_actualBorellMargin
    (q := q) (α := α) (epsLocal := epsLocal) (ν := ν)
    (epsOut := epsOut) (epsFinal := epsFinal)
    (rhoPrime := longCodeRhoOfAlpha α) (lam := 1)
    H (by ring)
    (borellGammaRhoComparisonAvailableAtBalancedMean_refl q
      (longCodeRhoOfAlpha α))
    hq hα hepsLocal_pos hepsLocal_lt_gap hOuterComplete
    hepsOut hCompleteBudget hν_nonneg hν

/--
No-common endpoint obtained from target-correlation smoothed low-degree
availability.

This uses the existing no-common composition theorem directly, so the final
list-size assumption is the no-common budget
`Ldeg * (1 - 1 / q) / θ` rather than the product-modulus score budget.
-/
theorem _root_.UniqueGames.PermutationOuter.exists_degree_threshold_gapBounds_of_targetSmoothedLowDegreeAvailable_noCommon_actualBorellMargin
    {q : ℕ} [NeZero q]
    {α epsLocal ν epsOut epsFinal : ℝ}
    (H :
      TwoFunctionSmoothedLowDegreeLinearReplacementAvailableQary q
        (longCodeRhoOfAlpha α) 1)
    (hq : 2 ≤ q)
    (hα : 0 < α ∧ α < 1)
    (hepsLocal_pos : 0 < epsLocal)
    (hepsLocal_lt_gap :
      epsLocal < 1 - (q : ℝ) *
        borelGamma (longCodeRhoOfAlpha α) (1 / q))
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal)
    (hν_nonneg : 0 ≤ ν)
    (hν :
      ν ≤ longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal / 2) :
    0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal ∧
      ∃ Ldeg : ℕ, ∃ θ : ℝ,
        0 < θ ∧
          ∀ {N : ℕ},
            G.ListSound N ν →
            ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ) →
              (∃ F : G.FoldedProofFamily q,
                  1 - epsFinal ≤
                    G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
                (∀ F : G.FoldedProofFamily q,
                  G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
                    ≤
                  1 - longCodeBorellPartitionMargin q
                    (longCodeRhoOfAlpha α) epsLocal / 2) := by
  have hρ_strict := longCodeRhoOfAlpha_pos_lt_one hα
  have Hnc :
      TwoFunctionNoCommonInfluenceInvarianceExistsQary q
        (longCodeRhoOfAlpha α) :=
    twoFunctionNoCommonExistence_of_targetSmoothedLowDegreeAvailable
      (q := q) (rho := longCodeRhoOfAlpha α)
      (le_of_lt hρ_strict.1) hρ_strict.2 H
  exact G.exists_degree_threshold_gapBounds_of_twoFunctionNoCommon_actualMargin
    (q := q) (α := α) (epsLocal := epsLocal) (ν := ν)
    (epsOut := epsOut) (epsFinal := epsFinal)
    Hnc hq hα hepsLocal_pos hepsLocal_lt_gap hOuterComplete
    hepsOut hCompleteBudget hν_nonneg hν

end

end

end UniqueGames.ConstantRegime
