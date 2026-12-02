import UniqueGames.ConstantRegime.InfluenceList.Doob.LindebergTensorization
import UniqueGames.ConstantRegime.InfluenceList.TwoEndpoint.WeightedTailProfilePipeline
import UniqueGames.LongCodeMOO.Smoothed.SmoothingIdentity
import UniqueGames.LongCodeMOO.Zeta.TruncationDeterministic
import UniqueGames.LongCode.PermutationFourier

/-!
# UniqueGames.ConstantRegime.InfluenceList.Doob.BorellPipeline

This file connects the actual Doob/Lindeberg long-code replacement chain to
the finite weighted Borell product pipeline.  The replacement input is the real
coordinate-fiber estimate used by
`longCodeDoob_regularizedBorell_productReplacement_le_sum_fiberErrors`; the
output is a product bound for the noisy long-code inner product with the
concrete tensorized Doob error sum.
-/

namespace UniqueGames.ConstantRegime
open Gaussian Probability

open scoped BigOperators

noncomputable section

/-- Concrete tensorized error produced by the Doob/Lindeberg replacement chain. -/
def longCodeDoobFiberErrorSum
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (C : ℝ) (F G : LongCodeRealFunc q R) : ℝ :=
  (Finset.range R).sum
    (fun k =>
      longCodeDoobFiberAveragedErrorOfNat
        (q := q) (R := R) ρ hρ C F G k)

/--
The concrete one-coordinate fiber replacement hypothesis consumed by the
Doob/Lindeberg tensorization theorem.
-/
def LongCodeDoobFiberReplacementStep
    {q R : ℕ} [NeZero q] (ρ δ C : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (F G : LongCodeRealFunc q R) : Prop :=
  ∀ k : ℕ, ∀ hk : k < R,
    ∀ xy : LongCodePoint q R × LongCodePoint q R,
      (longCodeCoordPairMass (q := q) ρ hρ).avg
          (fun ab : LongCodeValue q × LongCodeValue q =>
            borellJRegularized ρ δ
              (longCodeDoobFiberEndpoint
                (q := q) (R := R) k hk F xy.1 ab.1)
              (longCodeDoobFiberEndpoint
                (q := q) (R := R) k hk G xy.2 ab.2))
        ≤
      borellJRegularized ρ δ
          (longCodeDoobFiberBase (q := q) (R := R) k F xy.1)
          (longCodeDoobFiberBase (q := q) (R := R) k G xy.2) +
        C * longCodeDoobFiberCommonInfluenceError
          (q := q) (R := R) k hk F G xy

/--
Doob/Lindeberg replacement plus finite Borell product domination for the
actual correlated long-code pair.

The theorem removes the old abstract low-degree replacement availability layer
from this part of the pipeline: once the one-coordinate fiber replacement
estimate is available at every reveal step, the final product statistic is
bounded by the Borell endpoint value plus the concrete tensorized Doob error
sum and the regularization/modulus error.
-/
theorem longCodeInner_le_borellJ_means_add_of_doobFiberReplacement
    {q R : ℕ} [NeZero q]
    {ρ δ C ε : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hρmem : 0 < ρ ∧ ρ < 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1 / 2)
    (F G : LongCodeRealFunc q R)
    (hF : ∀ x : LongCodePoint q R, F x ∈ Set.Icc (0 : ℝ) 1)
    (hG : ∀ y : LongCodePoint q R, G y ∈ Set.Icc (0 : ℝ) 1)
    (hfiber : LongCodeDoobFiberReplacementStep ρ δ C hρ F G)
    (hmod :
      ∀ x' y',
        (0 ≤ x' ∧ x' ≤ 1) →
        (0 ≤ y' ∧ y' ≤ 1) →
        |x' - longCodeMean F| ≤ δ →
        |y' - longCodeMean G| ≤ δ →
        |borellJ x' y' ρ - borellJ (longCodeMean F) (longCodeMean G) ρ| ≤ ε) :
    longCodeInner (q := q) (R := R) F
        (longCodeNoise (q := q) (R := R) ρ G)
      ≤
    borellJ (longCodeMean F) (longCodeMean G) ρ +
      longCodeDoobFiberErrorSum (q := q) (R := R) ρ hρ C F G +
        (3 * δ + ε) := by
  let pairMass := longCodeNoisePairMass (q := q) (R := R) ρ hρ
  let Fpair := longCodeNoisePairLeftFunction F
  let Gpair := longCodeNoisePairRightFunction G
  have hleft : pairMass.avg Fpair = longCodeMean F := by
    simpa [pairMass, Fpair, longCodeNoisePairLeftFunction,
      FiniteProbabilityMass.leftAvg]
      using longCodeNoisePairMass_leftAvg_eq_mean
        (q := q) (R := R) hρ F
  have hright : pairMass.avg Gpair = longCodeMean G := by
    simpa [pairMass, Gpair, longCodeNoisePairRightFunction,
      FiniteProbabilityMass.rightAvg]
      using longCodeNoisePairMass_rightAvg_eq_mean
        (q := q) (R := R) hρ G
  have hreplaceMean :
      pairMass.avg
          (fun xy : LongCodePoint q R × LongCodePoint q R =>
            borellJRegularized ρ δ (F xy.1) (G xy.2))
        ≤
      borellJRegularized ρ δ (longCodeMean F) (longCodeMean G) +
        longCodeDoobFiberErrorSum (q := q) (R := R) ρ hρ C F G := by
    simpa [pairMass, longCodeMean, longCodeDoobFiberErrorSum]
      using
        longCodeDoob_regularizedBorell_productReplacement_le_sum_fiberErrors
          (q := q) (R := R) (ρ := ρ) (δ := δ) (C := C)
          hρ F G hfiber
  have hreplace :
      pairMass.avg
          (fun xy : LongCodePoint q R × LongCodePoint q R =>
            borellJRegularized ρ δ (Fpair xy) (Gpair xy))
        ≤
      borellJRegularized ρ δ (pairMass.avg Fpair) (pairMass.avg Gpair) +
        longCodeDoobFiberErrorSum (q := q) (R := R) ρ hρ C F G := by
    simpa [Fpair, Gpair, longCodeNoisePairLeftFunction,
      longCodeNoisePairRightFunction, hleft, hright]
      using hreplaceMean
  have hFpair : ∀ xy : LongCodePoint q R × LongCodePoint q R,
      0 ≤ Fpair xy ∧ Fpair xy ≤ 1 := by
    intro xy
    exact hF xy.1
  have hGpair : ∀ xy : LongCodePoint q R × LongCodePoint q R,
      0 ≤ Gpair xy ∧ Gpair xy ≤ 1 := by
    intro xy
    exact hG xy.2
  have hmodPair :
      ∀ x' y',
        (0 ≤ x' ∧ x' ≤ 1) →
        (0 ≤ y' ∧ y' ≤ 1) →
        |x' - pairMass.avg Fpair| ≤ δ →
        |y' - pairMass.avg Gpair| ≤ δ →
        |borellJ x' y' ρ -
            borellJ (pairMass.avg Fpair) (pairMass.avg Gpair) ρ| ≤ ε := by
    intro x' y' hx hy hxclose hyclose
    have hxclose' : |x' - longCodeMean F| ≤ δ := by
      simpa [hleft] using hxclose
    have hyclose' : |y' - longCodeMean G| ≤ δ := by
      simpa [hright] using hyclose
    simpa [hleft, hright] using hmod x' y' hx hy hxclose' hyclose'
  have hmass :
      pairMass.avg (fun xy : LongCodePoint q R × LongCodePoint q R =>
          Fpair xy * Gpair xy)
        ≤
      borellJ (pairMass.avg Fpair) (pairMass.avg Gpair) ρ +
        longCodeDoobFiberErrorSum (q := q) (R := R) ρ hρ C F G +
          (3 * δ + ε) :=
    FiniteProbabilityMass.avg_mul_le_borellJ_avg_add_of_regularizedReplacement
      (prob := pairMass) (ρ := ρ) (δ := δ) (ε := ε)
      (R := longCodeDoobFiberErrorSum (q := q) (R := R) ρ hρ C F G)
      Fpair Gpair hFpair hGpair hρmem hδ hreplace hmodPair
  have hprod :
      pairMass.avg (fun xy : LongCodePoint q R × LongCodePoint q R =>
          Fpair xy * Gpair xy)
        =
      longCodeInner (q := q) (R := R) F
        (longCodeNoise (q := q) (R := R) ρ G) := by
    simpa [pairMass, Fpair, Gpair, longCodeNoisePairLeftFunction,
      longCodeNoisePairRightFunction]
      using longCodeNoisePairMass_avg_mul_eq_inner_noise
        (q := q) (R := R) hρ F G
  calc
    longCodeInner (q := q) (R := R) F
        (longCodeNoise (q := q) (R := R) ρ G)
        =
      pairMass.avg (fun xy : LongCodePoint q R × LongCodePoint q R =>
          Fpair xy * Gpair xy) := hprod.symm
    _ ≤
      borellJ (pairMass.avg Fpair) (pairMass.avg Gpair) ρ +
        longCodeDoobFiberErrorSum (q := q) (R := R) ρ hρ C F G +
          (3 * δ + ε) := hmass
    _ =
      borellJ (longCodeMean F) (longCodeMean G) ρ +
        longCodeDoobFiberErrorSum (q := q) (R := R) ρ hρ C F G +
          (3 * δ + ε) := by
        rw [hleft, hright]

/--
Smoothed transported long-code product bound from the concrete Doob fiber
replacement step.

This is the integration form used for one verifier edge: the original
correlation `rho` is factored as `rhoPrime * lam^2`, both endpoints are
smoothed by `T_lam`, and the transported right endpoint is
`g ∘ π`.  No Gaussian replacement availability structure appears in the
statement; the only analytic input is the actual one-coordinate Doob fiber
replacement estimate for the smoothed endpoints.
-/
theorem longCodeInner_le_borellJ_means_add_of_smoothedDoobFiberReplacement
    {q R : ℕ} [NeZero q]
    {rho rhoPrime lam δ C ε : ℝ}
    (hrho : rho = rhoPrime * lam ^ (2 : ℕ))
    (hrhoPrime : 0 ≤ rhoPrime ∧ rhoPrime ≤ 1)
    (hrhoPrimeMem : 0 < rhoPrime ∧ rhoPrime < 1)
    (hlam : 0 ≤ lam ∧ lam ≤ 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1 / 2)
    (π : Equiv.Perm (Fin R))
    (f g : LongCodeRealFunc q R)
    (hf0 : ∀ x : LongCodePoint q R, 0 ≤ f x)
    (hf1 : ∀ x : LongCodePoint q R, f x ≤ 1)
    (hg0 : ∀ x : LongCodePoint q R, 0 ≤ g x)
    (hg1 : ∀ x : LongCodePoint q R, g x ≤ 1)
    (hfiber :
      LongCodeDoobFiberReplacementStep rhoPrime δ C hrhoPrime
        (longCodeNoise (q := q) (R := R) lam f)
        (longCodeNoise (q := q) (R := R) lam
          (longCodePermuteRealFunc (q := q) (R := R) π g)))
    (hmod :
      ∀ x' y',
        (0 ≤ x' ∧ x' ≤ 1) →
        (0 ≤ y' ∧ y' ≤ 1) →
        |x' - longCodeMean f| ≤ δ →
        |y' - longCodeMean g| ≤ δ →
        |borellJ x' y' rhoPrime -
            borellJ (longCodeMean f) (longCodeMean g) rhoPrime| ≤ ε) :
    longCodeInner (q := q) (R := R) f
        (longCodeNoise (q := q) (R := R) rho
          (longCodePermuteRealFunc (q := q) (R := R) π g))
      ≤
    borellJ (longCodeMean f) (longCodeMean g) rhoPrime +
      longCodeDoobFiberErrorSum (q := q) (R := R) rhoPrime hrhoPrime C
        (longCodeNoise (q := q) (R := R) lam f)
        (longCodeNoise (q := q) (R := R) lam
          (longCodePermuteRealFunc (q := q) (R := R) π g)) +
        (3 * δ + ε) := by
  let gπ : LongCodeRealFunc q R :=
    longCodePermuteRealFunc (q := q) (R := R) π g
  let F : LongCodeRealFunc q R :=
    longCodeNoise (q := q) (R := R) lam f
  let G : LongCodeRealFunc q R :=
    longCodeNoise (q := q) (R := R) lam gπ
  have hgπ0 : ∀ x : LongCodePoint q R, 0 ≤ gπ x := by
    simpa [gπ] using
      longCodePermuteRealFunc_nonneg (q := q) (R := R) π g hg0
  have hgπ1 : ∀ x : LongCodePoint q R, gπ x ≤ 1 := by
    simpa [gπ] using
      longCodePermuteRealFunc_le_one (q := q) (R := R) π g hg1
  have hF : ∀ x : LongCodePoint q R, F x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    exact longCodeNoise_mem_unitInterval_of_unitInterval
      (q := q) (R := R) hlam.1 hlam.2 hf0 hf1 x
  have hG : ∀ x : LongCodePoint q R, G x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    exact longCodeNoise_mem_unitInterval_of_unitInterval
      (q := q) (R := R) hlam.1 hlam.2 hgπ0 hgπ1 x
  have hmeanF : longCodeMean F = longCodeMean f := by
    simpa [F] using
      longCodeMean_noise_eq_mean
        (q := q) (R := R) (ρ := lam) f
  have hmeanGπ : longCodeMean gπ = longCodeMean g := by
    unfold gπ longCodePermuteRealFunc longCodeMean
    rw [avg_longCodePermute_eq (q := q) (R := R) π g]
  have hmeanG : longCodeMean G = longCodeMean g := by
    calc
      longCodeMean G = longCodeMean gπ := by
        simpa [G] using
          longCodeMean_noise_eq_mean
            (q := q) (R := R) (ρ := lam) gπ
      _ = longCodeMean g := hmeanGπ
  have hmodSmoothed :
      ∀ x' y',
        (0 ≤ x' ∧ x' ≤ 1) →
        (0 ≤ y' ∧ y' ≤ 1) →
        |x' - longCodeMean F| ≤ δ →
        |y' - longCodeMean G| ≤ δ →
        |borellJ x' y' rhoPrime -
            borellJ (longCodeMean F) (longCodeMean G) rhoPrime| ≤ ε := by
    intro x' y' hx hy hxclose hyclose
    have hxclose' : |x' - longCodeMean f| ≤ δ := by
      simpa [hmeanF] using hxclose
    have hyclose' : |y' - longCodeMean g| ≤ δ := by
      simpa [hmeanG] using hyclose
    simpa [hmeanF, hmeanG] using
      hmod x' y' hx hy hxclose' hyclose'
  have hsmoothed :
      longCodeInner (q := q) (R := R) F
          (longCodeNoise (q := q) (R := R) rhoPrime G)
        ≤
      borellJ (longCodeMean F) (longCodeMean G) rhoPrime +
        longCodeDoobFiberErrorSum (q := q) (R := R) rhoPrime hrhoPrime C F G +
          (3 * δ + ε) :=
    longCodeInner_le_borellJ_means_add_of_doobFiberReplacement
      (q := q) (R := R) (ρ := rhoPrime) (δ := δ)
      (C := C) (ε := ε) hrhoPrime hrhoPrimeMem hδ
      F G hF hG (by
        simpa [F, G, gπ] using hfiber) hmodSmoothed
  calc
    longCodeInner (q := q) (R := R) f
        (longCodeNoise (q := q) (R := R) rho
          (longCodePermuteRealFunc (q := q) (R := R) π g))
        =
      longCodeInner (q := q) (R := R) F
        (longCodeNoise (q := q) (R := R) rhoPrime G) := by
        simpa [F, G, gπ] using
          longCodeInner_smoothing_identity
            (q := q) (R := R) (rho := rho)
            (rhoPrime := rhoPrime) (lam := lam) hrho f gπ
    _ ≤
      borellJ (longCodeMean F) (longCodeMean G) rhoPrime +
        longCodeDoobFiberErrorSum (q := q) (R := R) rhoPrime hrhoPrime C F G +
          (3 * δ + ε) := hsmoothed
    _ =
      borellJ (longCodeMean f) (longCodeMean g) rhoPrime +
        longCodeDoobFiberErrorSum (q := q) (R := R) rhoPrime hrhoPrime C
          (longCodeNoise (q := q) (R := R) lam f)
          (longCodeNoise (q := q) (R := R) lam
            (longCodePermuteRealFunc (q := q) (R := R) π g)) +
          (3 * δ + ε) := by
        rw [hmeanF, hmeanG]

end

end UniqueGames.ConstantRegime
