import UniqueGames.ConstantRegime.InfluenceList.Doob.BorellPipeline
import UniqueGames.ConstantRegime.InfluenceList.TailAware.Increment

/-!
# Mixed-third Doob/Lindeberg pipeline

The legacy Doob endpoint records each one-coordinate replacement error as a
`commonInfluenceError`, which forces the proof through full-increment fourth
moment profiles.  Rao's corrected tail-aware route controls the actual mixed
third moment of the Doob increments after splitting into low-degree and
high-degree pieces.  This file factors the Doob telescoping argument through a
generic named fiber error and then specializes it to the mixed-third error.
-/

namespace UniqueGames.ConstantRegime
open Gaussian Probability

open scoped BigOperators

noncomputable section

/-- A named family of one-coordinate Doob fiber errors. -/
def LongCodeDoobFiberErrorFamily
    (q R : ℕ) [NeZero q] : Type :=
  ∀ k : ℕ, k < R →
    LongCodePoint q R × LongCodePoint q R → ℝ

/-- Averaged error at one Doob coordinate for an arbitrary fiber-error family. -/
def longCodeDoobFiberAveragedCustomError
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (fiberErr : LongCodeDoobFiberErrorFamily q R)
    (k : ℕ) (hk : k < R) : ℝ :=
  (longCodeNoisePairMass (q := q) (R := R) ρ hρ).avg
    (fiberErr k hk)

/-- Natural-indexed version of a custom averaged Doob fiber error. -/
def longCodeDoobFiberAveragedCustomErrorOfNat
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (fiberErr : LongCodeDoobFiberErrorFamily q R) (k : ℕ) : ℝ :=
  if hk : k < R then
    longCodeDoobFiberAveragedCustomError (q := q) (R := R) ρ hρ fiberErr k hk
  else 0

/-- Tensorized custom Doob fiber error. -/
def longCodeDoobCustomFiberErrorSum
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (fiberErr : LongCodeDoobFiberErrorFamily q R) : ℝ :=
  (Finset.range R).sum
    (longCodeDoobFiberAveragedCustomErrorOfNat
      (q := q) (R := R) ρ hρ fiberErr)

/--
One-coordinate replacement hypothesis with an arbitrary named fiber error.
This is the common interface for the old common-influence route and the new
mixed-third route.
-/
def LongCodeDoobFiberReplacementStepWithError
    {q R : ℕ} [NeZero q] (ρ δ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (F G : LongCodeRealFunc q R)
    (fiberErr : LongCodeDoobFiberErrorFamily q R) : Prop :=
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
        fiberErr k hk xy

/-- One telescoping step for a custom Doob fiber error. -/
theorem longCodeDoobRegularizedBorellEnergy_step_le_of_customFiber_bound
    {q R : ℕ} [NeZero q] {ρ δ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R)
    (F G : LongCodeRealFunc q R)
    (fiberErr : LongCodeDoobFiberErrorFamily q R)
    (hfiber :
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
          fiberErr k hk xy) :
    longCodeDoobRegularizedBorellEnergy
        (q := q) (R := R) ρ δ hρ (k + 1) F G
      ≤
    longCodeDoobRegularizedBorellEnergy
        (q := q) (R := R) ρ δ hρ k F G +
      longCodeDoobFiberAveragedCustomError
        (q := q) (R := R) ρ hρ fiberErr k hk := by
  let prob := longCodeNoisePairMass (q := q) (R := R) ρ hρ
  have havg := FiniteProbabilityMass.avg_le_of_pointwise prob hfiber
  rw [FiniteProbabilityMass.avg_add] at havg
  rw [longCodeDoobRegularizedBorellEnergy_succ_eq_resample
    (q := q) (R := R) hρ k hk F G]
  simpa [longCodeDoobRegularizedBorellEnergy,
    longCodeDoobFiberAveragedCustomError, longCodeDoobFiberBase] using havg

/-- Tensorized Doob/Lindeberg replacement for a custom fiber-error family. -/
theorem longCodeDoobRegularizedBorellEnergy_le_initial_add_sum_customFiberErrors
    {q R : ℕ} [NeZero q] {ρ δ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (F G : LongCodeRealFunc q R)
    (fiberErr : LongCodeDoobFiberErrorFamily q R)
    (hfiber :
      LongCodeDoobFiberReplacementStepWithError ρ δ hρ F G fiberErr) :
    longCodeDoobRegularizedBorellEnergy
        (q := q) (R := R) ρ δ hρ R F G
      ≤
    longCodeDoobRegularizedBorellEnergy
        (q := q) (R := R) ρ δ hρ 0 F G +
      longCodeDoobCustomFiberErrorSum
        (q := q) (R := R) ρ hρ fiberErr := by
  apply telescoping_le_initial_add_sum_range
    (E := fun k =>
      longCodeDoobRegularizedBorellEnergy
        (q := q) (R := R) ρ δ hρ k F G)
    (err := longCodeDoobFiberAveragedCustomErrorOfNat
      (q := q) (R := R) ρ hρ fiberErr)
    R
  intro k hk
  have hstep :=
    longCodeDoobRegularizedBorellEnergy_step_le_of_customFiber_bound
      (q := q) (R := R) (ρ := ρ) (δ := δ)
      hρ k hk F G fiberErr (hfiber k hk)
  simpa [longCodeDoobFiberAveragedCustomErrorOfNat, hk] using hstep

/--
Regularized-product replacement for a custom Doob fiber-error family.
-/
theorem longCodeDoob_regularizedBorell_productReplacement_le_sum_customFiberErrors
    {q R : ℕ} [NeZero q] {ρ δ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (F G : LongCodeRealFunc q R)
    (fiberErr : LongCodeDoobFiberErrorFamily q R)
    (hfiber :
      LongCodeDoobFiberReplacementStepWithError ρ δ hρ F G fiberErr) :
    (longCodeNoisePairMass (q := q) (R := R) ρ hρ).avg
        (fun xy : LongCodePoint q R × LongCodePoint q R =>
          borellJRegularized ρ δ (F xy.1) (G xy.2))
      ≤
    borellJRegularized ρ δ (Probability.avg F) (Probability.avg G) +
      longCodeDoobCustomFiberErrorSum
        (q := q) (R := R) ρ hρ fiberErr := by
  simpa using
    longCodeDoobRegularizedBorellEnergy_le_initial_add_sum_customFiberErrors
      (q := q) (R := R) (ρ := ρ) (δ := δ)
      hρ F G fiberErr hfiber

/--
Doob/Lindeberg replacement plus finite Borell product domination for a custom
fiber-error family.
-/
theorem longCodeInner_le_borellJ_means_add_of_doobFiberCustomReplacement
    {q R : ℕ} [NeZero q]
    {ρ δ ε : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hρmem : 0 < ρ ∧ ρ < 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1 / 2)
    (F G : LongCodeRealFunc q R)
    (fiberErr : LongCodeDoobFiberErrorFamily q R)
    (hF : ∀ x : LongCodePoint q R, F x ∈ Set.Icc (0 : ℝ) 1)
    (hG : ∀ y : LongCodePoint q R, G y ∈ Set.Icc (0 : ℝ) 1)
    (hfiber :
      LongCodeDoobFiberReplacementStepWithError ρ δ hρ F G fiberErr)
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
      longCodeDoobCustomFiberErrorSum
        (q := q) (R := R) ρ hρ fiberErr +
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
        longCodeDoobCustomFiberErrorSum
          (q := q) (R := R) ρ hρ fiberErr := by
    simpa [pairMass, longCodeMean]
      using
        longCodeDoob_regularizedBorell_productReplacement_le_sum_customFiberErrors
          (q := q) (R := R) (ρ := ρ) (δ := δ)
          hρ F G fiberErr hfiber
  have hreplace :
      pairMass.avg
          (fun xy : LongCodePoint q R × LongCodePoint q R =>
            borellJRegularized ρ δ (Fpair xy) (Gpair xy))
        ≤
      borellJRegularized ρ δ (pairMass.avg Fpair) (pairMass.avg Gpair) +
        longCodeDoobCustomFiberErrorSum
          (q := q) (R := R) ρ hρ fiberErr := by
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
        longCodeDoobCustomFiberErrorSum
          (q := q) (R := R) ρ hρ fiberErr +
          (3 * δ + ε) :=
    FiniteProbabilityMass.avg_mul_le_borellJ_avg_add_of_regularizedReplacement
      (prob := pairMass) (ρ := ρ) (δ := δ) (ε := ε)
      (R := longCodeDoobCustomFiberErrorSum
        (q := q) (R := R) ρ hρ fiberErr)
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
        longCodeDoobCustomFiberErrorSum
          (q := q) (R := R) ρ hρ fiberErr +
          (3 * δ + ε) := hmass
    _ =
      borellJ (longCodeMean F) (longCodeMean G) ρ +
        longCodeDoobCustomFiberErrorSum
          (q := q) (R := R) ρ hρ fiberErr +
          (3 * δ + ε) := by
        rw [hleft, hright]

/--
Smoothed transported long-code product bound from a custom Doob fiber-error
family.  This is the verifier-edge form after factoring the original noise as
`rho = rhoPrime * lam^2`.
-/
theorem longCodeInner_le_borellJ_means_add_of_smoothedDoobFiberCustomReplacement
    {q R : ℕ} [NeZero q]
    {rho rhoPrime lam δ ε : ℝ}
    (hrho : rho = rhoPrime * lam ^ (2 : ℕ))
    (hrhoPrime : 0 ≤ rhoPrime ∧ rhoPrime ≤ 1)
    (hrhoPrimeMem : 0 < rhoPrime ∧ rhoPrime < 1)
    (hlam : 0 ≤ lam ∧ lam ≤ 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1 / 2)
    (π : Equiv.Perm (Fin R))
    (f g : LongCodeRealFunc q R)
    (fiberErr : LongCodeDoobFiberErrorFamily q R)
    (hf0 : ∀ x : LongCodePoint q R, 0 ≤ f x)
    (hf1 : ∀ x : LongCodePoint q R, f x ≤ 1)
    (hg0 : ∀ x : LongCodePoint q R, 0 ≤ g x)
    (hg1 : ∀ x : LongCodePoint q R, g x ≤ 1)
    (hfiber :
      LongCodeDoobFiberReplacementStepWithError rhoPrime δ hrhoPrime
        (longCodeNoise (q := q) (R := R) lam f)
        (longCodeNoise (q := q) (R := R) lam
          (longCodePermuteRealFunc (q := q) (R := R) π g))
        fiberErr)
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
      longCodeDoobCustomFiberErrorSum
        (q := q) (R := R) rhoPrime hrhoPrime fiberErr +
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
        longCodeDoobCustomFiberErrorSum
          (q := q) (R := R) rhoPrime hrhoPrime fiberErr +
          (3 * δ + ε) :=
    longCodeInner_le_borellJ_means_add_of_doobFiberCustomReplacement
      (q := q) (R := R) (ρ := rhoPrime) (δ := δ)
      (ε := ε) hrhoPrime hrhoPrimeMem hδ
      F G fiberErr hF hG (by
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
        longCodeDoobCustomFiberErrorSum
          (q := q) (R := R) rhoPrime hrhoPrime fiberErr +
          (3 * δ + ε) := hsmoothed
    _ =
      borellJ (longCodeMean f) (longCodeMean g) rhoPrime +
        longCodeDoobCustomFiberErrorSum
          (q := q) (R := R) rhoPrime hrhoPrime fiberErr +
          (3 * δ + ε) := by
        rw [hmeanF, hmeanG]

/-- Mixed third moment of the active Doob increments at one fiber. -/
def longCodeDoobFiberMixedThirdMoment
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R)
    (F G : LongCodeRealFunc q R)
    (xy : LongCodePoint q R × LongCodePoint q R) : ℝ :=
  (longCodeCoordPairMass (q := q) ρ hρ).mixedThirdMoment
    (fun ab : LongCodeValue q × LongCodeValue q =>
      longCodeDoobFiberIncrement
        (q := q) (R := R) k hk F xy.1 ab.1)
    (fun ab : LongCodeValue q × LongCodeValue q =>
      longCodeDoobFiberIncrement
        (q := q) (R := R) k hk G xy.2 ab.2)

/-- Mixed-third fiber error family with coefficient `C`. -/
def longCodeDoobFiberMixedThirdErrorFamily
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (C : ℝ) (F G : LongCodeRealFunc q R) :
    LongCodeDoobFiberErrorFamily q R :=
  fun k hk xy =>
    C * longCodeDoobFiberMixedThirdMoment
      (q := q) (R := R) ρ hρ k hk F G xy

/-- Tensorized mixed-third Doob error. -/
def longCodeDoobMixedThirdFiberErrorSum
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (C : ℝ) (F G : LongCodeRealFunc q R) : ℝ :=
  longCodeDoobCustomFiberErrorSum
    (q := q) (R := R) ρ hρ
    (longCodeDoobFiberMixedThirdErrorFamily
      (q := q) (R := R) ρ hρ C F G)

/--
One-coordinate replacement hypothesis whose error is the mixed third moment of
the active Doob increments.
-/
def LongCodeDoobFiberMixedThirdReplacementStep
    {q R : ℕ} [NeZero q] (ρ δ C : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (F G : LongCodeRealFunc q R) : Prop :=
  LongCodeDoobFiberReplacementStepWithError ρ δ hρ F G
    (longCodeDoobFiberMixedThirdErrorFamily
      (q := q) (R := R) ρ hρ C F G)

/--
Doob/Lindeberg replacement plus Borell product domination for the mixed-third
one-coordinate error.
-/
theorem longCodeInner_le_borellJ_means_add_of_doobFiberMixedThirdReplacement
    {q R : ℕ} [NeZero q]
    {ρ δ C ε : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hρmem : 0 < ρ ∧ ρ < 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1 / 2)
    (F G : LongCodeRealFunc q R)
    (hF : ∀ x : LongCodePoint q R, F x ∈ Set.Icc (0 : ℝ) 1)
    (hG : ∀ y : LongCodePoint q R, G y ∈ Set.Icc (0 : ℝ) 1)
    (hfiber : LongCodeDoobFiberMixedThirdReplacementStep ρ δ C hρ F G)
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
      longCodeDoobMixedThirdFiberErrorSum
        (q := q) (R := R) ρ hρ C F G +
        (3 * δ + ε) := by
  exact
    longCodeInner_le_borellJ_means_add_of_doobFiberCustomReplacement
      (q := q) (R := R) (ρ := ρ) (δ := δ) (ε := ε)
      hρ hρmem hδ F G
      (longCodeDoobFiberMixedThirdErrorFamily
        (q := q) (R := R) ρ hρ C F G)
      hF hG hfiber hmod

/--
Smoothed transported product bound with mixed-third one-coordinate Doob error.
-/
theorem longCodeInner_le_borellJ_means_add_of_smoothedDoobFiberMixedThirdReplacement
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
      LongCodeDoobFiberMixedThirdReplacementStep rhoPrime δ C hrhoPrime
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
      longCodeDoobMixedThirdFiberErrorSum
        (q := q) (R := R) rhoPrime hrhoPrime C
        (longCodeNoise (q := q) (R := R) lam f)
        (longCodeNoise (q := q) (R := R) lam
          (longCodePermuteRealFunc (q := q) (R := R) π g)) +
        (3 * δ + ε) := by
  exact
    longCodeInner_le_borellJ_means_add_of_smoothedDoobFiberCustomReplacement
      (q := q) (R := R) (rho := rho) (rhoPrime := rhoPrime)
      (lam := lam) (δ := δ) (ε := ε)
      hrho hrhoPrime hrhoPrimeMem hlam hδ π f g
      (longCodeDoobFiberMixedThirdErrorFamily
        (q := q) (R := R) rhoPrime hrhoPrime C
        (longCodeNoise (q := q) (R := R) lam f)
        (longCodeNoise (q := q) (R := R) lam
          (longCodePermuteRealFunc (q := q) (R := R) π g)))
      hf0 hf1 hg0 hg1 hfiber hmod

end

end UniqueGames.ConstantRegime
