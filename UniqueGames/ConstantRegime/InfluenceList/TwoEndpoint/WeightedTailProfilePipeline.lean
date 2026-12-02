import UniqueGames.ConstantRegime.InfluenceList.NoisePairMassBorell
import UniqueGames.ConstantRegime.InfluenceList.TwoEndpoint.TailProfileTensorization

/-!
# UniqueGames.ConstantRegime.InfluenceList.TwoEndpoint.WeightedTailProfilePipeline

Weighted tensorized product replacement for the smoothed two-endpoint route.

The tail-profile tensorization theorem is stated for an abstract scalar chain
`E k`. This file instantiates the chain in a finite probability space and
specializes the resulting weighted product bound to the long-code correlated
noise pair.
-/

namespace UniqueGames.ConstantRegime
open Probability Gaussian

noncomputable section

section

variable {Ω : Type*} [Fintype Ω]

/--
Weighted finite-expectation form of regularized product domination.

For any finite probability mass, bounded endpoints satisfy
`E[F G] <= E[J_{rho,delta}(F,G)] + 3 delta`.
-/
theorem _root_.Probability.FiniteProbabilityMass.avg_mul_le_avg_borellJRegularized_add_three_delta
    (prob : FiniteProbabilityMass Ω)
    {ρ δ : ℝ} (F G : Ω → ℝ)
    (hF : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1)
    (hG : ∀ ω, 0 ≤ G ω ∧ G ω ≤ 1)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1 / 2) :
    prob.avg (fun ω => F ω * G ω)
      ≤
    prob.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω)) + 3 * δ := by
  have hpoint :
      ∀ ω, F ω * G ω ≤ borellJRegularized ρ δ (F ω) (G ω) + 3 * δ :=
    fun ω =>
      mul_le_borellJRegularized_add_three_delta
        (x := F ω) (y := G ω) (ρ := ρ) (δ := δ)
        (hF ω) (hG ω) hρ hδ
  have havg :
      prob.avg (fun ω => F ω * G ω)
        ≤
      prob.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω) + 3 * δ) :=
    prob.avg_le_of_pointwise hpoint
  have havg_add :
      prob.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω) + 3 * δ)
        =
      prob.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω)) + 3 * δ := by
    calc
      prob.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω) + 3 * δ)
          =
        prob.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω)) +
          prob.avg (fun _ω : Ω => 3 * δ) := by
          rw [prob.avg_add]
      _ = prob.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω)) +
          3 * δ := by
          rw [prob.avg_const]
  linarith

/--
Weighted product-to-regularized-Borell comparison after a replacement
estimate for `J_{rho,delta}`.
-/
theorem _root_.Probability.FiniteProbabilityMass.avg_mul_le_borellJRegularized_avg_add_of_regularizedReplacement
    (prob : FiniteProbabilityMass Ω)
    {ρ δ R : ℝ} (F G : Ω → ℝ)
    (hF : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1)
    (hG : ∀ ω, 0 ≤ G ω ∧ G ω ≤ 1)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1 / 2)
    (hreplace :
      prob.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω))
        ≤ borellJRegularized ρ δ (prob.avg F) (prob.avg G) + R) :
    prob.avg (fun ω => F ω * G ω)
      ≤ borellJRegularized ρ δ (prob.avg F) (prob.avg G) + R + 3 * δ := by
  have hprod :
      prob.avg (fun ω => F ω * G ω)
        ≤ prob.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω)) +
          3 * δ :=
    prob.avg_mul_le_avg_borellJRegularized_add_three_delta F G hF hG hρ hδ
  linarith

/--
Weighted final product-to-Borell comparison after a regularized replacement
estimate.
-/
theorem _root_.Probability.FiniteProbabilityMass.avg_mul_le_borellJ_avg_add_of_regularizedReplacement
    (prob : FiniteProbabilityMass Ω)
    {ρ δ ε R : ℝ} (F G : Ω → ℝ)
    (hF : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1)
    (hG : ∀ ω, 0 ≤ G ω ∧ G ω ≤ 1)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1 / 2)
    (hreplace :
      prob.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω))
        ≤ borellJRegularized ρ δ (prob.avg F) (prob.avg G) + R)
    (hmod :
      ∀ x' y',
        (0 ≤ x' ∧ x' ≤ 1) →
        (0 ≤ y' ∧ y' ≤ 1) →
        |x' - prob.avg F| ≤ δ →
        |y' - prob.avg G| ≤ δ →
        |borellJ x' y' ρ - borellJ (prob.avg F) (prob.avg G) ρ| ≤ ε) :
    prob.avg (fun ω => F ω * G ω)
      ≤ borellJ (prob.avg F) (prob.avg G) ρ + R + (3 * δ + ε) := by
  have hFavg_nonneg : 0 ≤ prob.avg F :=
    prob.avg_nonneg fun ω => (hF ω).1
  have hGavg_nonneg : 0 ≤ prob.avg G :=
    prob.avg_nonneg fun ω => (hG ω).1
  have hFavg_le_one : prob.avg F ≤ 1 := by
    have hle :
        prob.avg F ≤ prob.avg (fun _ω : Ω => (1 : ℝ)) :=
      prob.avg_le_of_pointwise fun ω => (hF ω).2
    rw [prob.avg_const] at hle
    exact hle
  have hGavg_le_one : prob.avg G ≤ 1 := by
    have hle :
        prob.avg G ≤ prob.avg (fun _ω : Ω => (1 : ℝ)) :=
      prob.avg_le_of_pointwise fun ω => (hG ω).2
    rw [prob.avg_const] at hle
    exact hle
  have hendpoint_close :
      |borellJRegularized ρ δ (prob.avg F) (prob.avg G) -
          borellJ (prob.avg F) (prob.avg G) ρ| ≤ ε :=
    borellJRegularized_close_of_coord_modulus
      (x := prob.avg F) (y := prob.avg G) (ρ := ρ) (δ := δ) (ε := ε)
      ⟨hFavg_nonneg, hFavg_le_one⟩ ⟨hGavg_nonneg, hGavg_le_one⟩ hδ hmod
  have hendpoint_upper :
      borellJRegularized ρ δ (prob.avg F) (prob.avg G)
        ≤ borellJ (prob.avg F) (prob.avg G) ρ + ε := by
    have habs := abs_sub_le_iff.mp hendpoint_close
    linarith
  have hprod :
      prob.avg (fun ω => F ω * G ω)
        ≤ prob.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω)) +
          3 * δ :=
    prob.avg_mul_le_avg_borellJRegularized_add_three_delta F G hF hG hρ hδ
  calc
    prob.avg (fun ω => F ω * G ω)
        ≤ prob.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω)) +
          3 * δ := hprod
    _ ≤ (borellJRegularized ρ δ (prob.avg F) (prob.avg G) + R) +
          3 * δ := by linarith
    _ ≤ (borellJ (prob.avg F) (prob.avg G) ρ + ε + R) + 3 * δ := by
          linarith
    _ = borellJ (prob.avg F) (prob.avg G) ρ + R + (3 * δ + ε) := by ring

end

/--
Bundled weighted hypotheses for the tail-profile Borell pipeline.

The replacement chain controls the weighted `J_{rho,delta}` average at the
final reveal time; the product-domination and endpoint-regularization steps
then convert it to the weighted product statistic.
-/
structure WeightedTailProfileBorellPipelineContext
    {Ω : Type*} [Fintype Ω]
    (prob : FiniteProbabilityMass Ω)
    (F G : Ω → ℝ) (E : ℕ → ℝ) (m : ℕ)
    (α β tail : ℕ → ℝ) (ρ δ C τ Rtail ε : ℝ) : Prop where
  F_bounds : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1
  G_bounds : ∀ ω, 0 ≤ G ω ∧ G ω ≤ 1
  rho_mem : 0 < ρ ∧ ρ < 1
  delta_mem : 0 ≤ δ ∧ δ ≤ 1 / 2
  replacement : TailProfileReplacementContext E m α β tail C τ Rtail
  final_bound :
    prob.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω)) ≤ E m
  initial_eq :
    E 0 = borellJRegularized ρ δ (prob.avg F) (prob.avg G)
  modulus :
    ∀ x' y',
      (0 ≤ x' ∧ x' ≤ 1) →
      (0 ≤ y' ∧ y' ≤ 1) →
      |x' - prob.avg F| ≤ δ →
      |y' - prob.avg G| ≤ δ →
      |borellJ x' y' ρ - borellJ (prob.avg F) (prob.avg G) ρ| ≤ ε

/--
Weighted tail-profile form of the two-endpoint Borell pipeline.
-/
theorem mass_avg_mul_le_borellJ_avg_add_of_tailProfileTensorizedReplacement
    {Ω : Type*} [Fintype Ω]
    {ρ δ C τ Rtail ε : ℝ}
    (prob : FiniteProbabilityMass Ω)
    (F G : Ω → ℝ) (E : ℕ → ℝ) (m : ℕ)
    (α β tail : ℕ → ℝ)
    (h : WeightedTailProfileBorellPipelineContext
      prob F G E m α β tail ρ δ C τ Rtail ε) :
    prob.avg (fun ω => F ω * G ω)
      ≤
    borellJ (prob.avg F) (prob.avg G) ρ +
      C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) + (3 * δ + ε) := by
  have htensor :
      E m ≤
        E 0 + C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) :=
    tensorizedReplacement_le_initial_add_tailProfileBudget h.replacement
  have hreplace :
      prob.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω))
        ≤
      borellJRegularized ρ δ (prob.avg F) (prob.avg G) +
        C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) := by
    calc
      prob.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω))
          ≤ E m := h.final_bound
      _ ≤ E 0 + C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) := htensor
      _ = borellJRegularized ρ δ (prob.avg F) (prob.avg G) +
          C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) := by rw [h.initial_eq]
  exact FiniteProbabilityMass.avg_mul_le_borellJ_avg_add_of_regularizedReplacement
    (prob := prob) (ρ := ρ) (δ := δ) (ε := ε)
    (R := C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail))
    F G h.F_bounds h.G_bounds h.rho_mem h.delta_mem hreplace h.modulus

/-- Left endpoint projection on the long-code correlated-pair space. -/
abbrev longCodeNoisePairLeftFunction
    {q R : ℕ} [NeZero q] (F : LongCodeRealFunc q R) :
    LongCodePoint q R × LongCodePoint q R → ℝ :=
  fun xy => F xy.1

/-- Right endpoint projection on the long-code correlated-pair space. -/
abbrev longCodeNoisePairRightFunction
    {q R : ℕ} [NeZero q] (G : LongCodeRealFunc q R) :
    LongCodePoint q R × LongCodePoint q R → ℝ :=
  fun xy => G xy.2

/--
Long-code noise-pair form of the weighted tensorized product replacement.
-/
theorem longCodeInner_le_borellJ_means_add_of_tailProfileTensorizedReplacement
    {q R : ℕ} [NeZero q]
    {kernelRho ρ δ C τ Rtail ε : ℝ}
    {E : ℕ → ℝ} {m : ℕ} {α β tail : ℕ → ℝ}
    (hkernel : 0 ≤ kernelRho ∧ kernelRho ≤ 1)
    (F G : LongCodeRealFunc q R)
    (h :
      WeightedTailProfileBorellPipelineContext
        (longCodeNoisePairMass (q := q) (R := R) kernelRho hkernel)
        (longCodeNoisePairLeftFunction F)
        (longCodeNoisePairRightFunction G)
        E m α β tail ρ δ C τ Rtail ε) :
    longCodeInner (q := q) (R := R) F
        (longCodeNoise (q := q) (R := R) kernelRho G)
      ≤
    borellJ (longCodeMean F) (longCodeMean G) ρ +
      C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) + (3 * δ + ε) := by
  let pairMass := longCodeNoisePairMass (q := q) (R := R) kernelRho hkernel
  have hmass :
      pairMass.avg (fun xy : LongCodePoint q R × LongCodePoint q R =>
          longCodeNoisePairLeftFunction F xy *
            longCodeNoisePairRightFunction G xy)
        ≤
      borellJ
          (pairMass.avg (longCodeNoisePairLeftFunction F))
          (pairMass.avg (longCodeNoisePairRightFunction G)) ρ +
        C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) + (3 * δ + ε) :=
    mass_avg_mul_le_borellJ_avg_add_of_tailProfileTensorizedReplacement
      (prob := pairMass)
      (F := longCodeNoisePairLeftFunction F)
      (G := longCodeNoisePairRightFunction G)
      E m α β tail h
  have hprod :
      pairMass.avg (fun xy : LongCodePoint q R × LongCodePoint q R =>
          longCodeNoisePairLeftFunction F xy *
            longCodeNoisePairRightFunction G xy)
        =
      longCodeInner (q := q) (R := R) F
        (longCodeNoise (q := q) (R := R) kernelRho G) := by
    simpa [pairMass, longCodeNoisePairLeftFunction, longCodeNoisePairRightFunction]
      using longCodeNoisePairMass_avg_mul_eq_inner_noise
        (q := q) (R := R) hkernel F G
  have hleft :
      pairMass.avg (longCodeNoisePairLeftFunction F) = longCodeMean F := by
    simpa [pairMass, longCodeNoisePairLeftFunction, FiniteProbabilityMass.leftAvg]
      using longCodeNoisePairMass_leftAvg_eq_mean
        (q := q) (R := R) hkernel F
  have hright :
      pairMass.avg (longCodeNoisePairRightFunction G) = longCodeMean G := by
    simpa [pairMass, longCodeNoisePairRightFunction, FiniteProbabilityMass.rightAvg]
      using longCodeNoisePairMass_rightAvg_eq_mean
        (q := q) (R := R) hkernel G
  calc
    longCodeInner (q := q) (R := R) F
        (longCodeNoise (q := q) (R := R) kernelRho G)
        =
      pairMass.avg (fun xy : LongCodePoint q R × LongCodePoint q R =>
          longCodeNoisePairLeftFunction F xy *
            longCodeNoisePairRightFunction G xy) := hprod.symm
    _ ≤
      borellJ
          (pairMass.avg (longCodeNoisePairLeftFunction F))
          (pairMass.avg (longCodeNoisePairRightFunction G)) ρ +
        C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) + (3 * δ + ε) := hmass
    _ =
      borellJ (longCodeMean F) (longCodeMean G) ρ +
        C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) + (3 * δ + ε) := by
        rw [hleft, hright]

/--
Smoothed long-code product replacement after tensorizing the real
tail-profile chain.

This is the product-side form used after the exact smoothing identity
`rho = rhoPrime * lam^2`: the original noisy product is controlled by the
regularized/tensorized replacement chain for the smoothed endpoints
`T_lam f` and `T_lam g`.
-/
theorem longCodeInner_le_borellJ_means_add_of_smoothedTailProfileTensorizedReplacement
    {q R : ℕ} [NeZero q]
    {rho rhoPrime lam δ C τ Rtail ε : ℝ}
    {E : ℕ → ℝ} {m : ℕ} {α β tail : ℕ → ℝ}
    (hrho : rho = rhoPrime * lam ^ (2 : ℕ))
    (hrhoPrime : 0 ≤ rhoPrime ∧ rhoPrime ≤ 1)
    (f g : LongCodeRealFunc q R)
    (h :
      WeightedTailProfileBorellPipelineContext
        (longCodeNoisePairMass (q := q) (R := R) rhoPrime hrhoPrime)
        (longCodeNoisePairLeftFunction
          (longCodeNoise (q := q) (R := R) lam f))
        (longCodeNoisePairRightFunction
          (longCodeNoise (q := q) (R := R) lam g))
        E m α β tail rhoPrime δ C τ Rtail ε) :
    longCodeInner (q := q) (R := R) f
        (longCodeNoise (q := q) (R := R) rho g)
      ≤
    borellJ (longCodeMean f) (longCodeMean g) rhoPrime +
      C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) + (3 * δ + ε) := by
  have hsmoothed :=
    longCodeInner_le_borellJ_means_add_of_tailProfileTensorizedReplacement
      (q := q) (R := R) (kernelRho := rhoPrime) (ρ := rhoPrime)
      (δ := δ) (C := C) (τ := τ) (Rtail := Rtail) (ε := ε)
      (E := E) (m := m) (α := α) (β := β) (tail := tail)
      hrhoPrime
      (longCodeNoise (q := q) (R := R) lam f)
      (longCodeNoise (q := q) (R := R) lam g)
      h
  calc
    longCodeInner (q := q) (R := R) f
        (longCodeNoise (q := q) (R := R) rho g)
        =
      longCodeInner (q := q) (R := R)
        (longCodeNoise (q := q) (R := R) lam f)
        (longCodeNoise (q := q) (R := R) rhoPrime
          (longCodeNoise (q := q) (R := R) lam g)) := by
        rw [longCodeInner_smoothing_identity (q := q) (R := R) hrho f g]
    _ ≤
      borellJ
          (longCodeMean (longCodeNoise (q := q) (R := R) lam f))
          (longCodeMean (longCodeNoise (q := q) (R := R) lam g))
          rhoPrime +
        C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) + (3 * δ + ε) :=
      hsmoothed
    _ =
      borellJ (longCodeMean f) (longCodeMean g) rhoPrime +
        C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) + (3 * δ + ε) := by
        rw [longCodeMean_noise_eq_mean, longCodeMean_noise_eq_mean]

end

end UniqueGames.ConstantRegime
