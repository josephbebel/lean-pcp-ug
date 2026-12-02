import UniqueGames.LongCodeMOO.Coordinates.LowDegreeWeightedTail
import UniqueGames.LongCodeMOO.Invariance.Mean
import UniqueGames.ConstantRegime.RealChain.Endgame.Witness
import UniqueGames.ConstantRegime.RealChain.Gaussian.CorrelatedMoments
import UniqueGames.LongCodeMOO.RealChain.Conjugation

/-!
# UniqueGames.ConstantRegime.RealChain.Endpoint.Stability

Endpoint realization facts for the corrected real-basis chain.

The main stability theorem is the correlated endpoint Parseval identity:
`gaussianNoiseStability` of `longCodePaperRealChainEndpointPoly` is the low-degree
Fourier mass with weight `ρ * (1 - γ)^2`.  The same identity is also exposed for the
packaged endpoint witness used by the primitive single-swap theorem, together with the
approximate full-noise estimate used in the direct smoothed-clipping route.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators ComplexConjugate

noncomputable section

/-- Exact endpoint stability target for the corrected real-chain Gaussian endpoint.

This is the correlated endpoint Parseval identity for the unconditional real-chain route. -/
def MooUniformQaryRealChainEndpointExactStability
    (q : ℕ) [NeZero q] (ρ : ℝ) : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ,
    0 ≤ ρ →
    ρ ≤ 1 →
    0 ≤ γ →
    γ ≤ 1 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      gaussianNoiseStability
          (longCodePaperRealGaussianDim q R)
          ρ
          (longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h)
        =
      longCodeLowDegreeWeightedFourierMass
          (q := q) (R := R)
          (ρ * (1 - γ) ^ (2 : ℕ))
          d h

/-- Approximate endpoint stability estimate needed by the direct smoothed-clipping theorem. -/
def MooUniformQaryRealChainEndpointApproxStability
    (q : ℕ) [NeZero q] (ρ : ℝ) : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ,
    0 ≤ ρ →
    ρ < 1 →
    0 ≤ γ →
    γ ≤ 1 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      |longCodeInner (q := q) (R := R) h (longCodeNoise (q := q) (R := R) ρ h) -
          gaussianNoiseStability
            (longCodePaperRealGaussianDim q R)
            ρ
            (longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h)|
        ≤
      ρ ^ (d + 1) + 2 * γ / (1 - ρ)

theorem conj_longCodePaperRealChainEndpointPolyC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    conj (longCodePaperRealChainEndpointPolyC (q := q) (R := R) γ d h y)
      =
    longCodePaperRealChainEndpointPolyC (q := q) (R := R) γ d h y := by
  classical
  unfold longCodePaperRealChainEndpointPolyC
  rw [map_sum]
  refine Finset.sum_bij (fun β _ => -β) ?_ ?_ ?_ ?_
  · intro β hβ
    have hd : longCodeDegree (q := q) β ≤ d := (Finset.mem_filter.mp hβ).2
    refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
    simpa [longCodeDegree_neg] using hd
  · intro β₁ hβ₁ β₂ hβ₂ hEq
    simpa using congrArg Neg.neg hEq
  · intro β hβ
    have hd : longCodeDegree (q := q) β ≤ d := (Finset.mem_filter.mp hβ).2
    refine ⟨-β, ?_, by simp⟩
    refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
    simpa [longCodeDegree_neg] using hd
  · intro β hβ
    simp_rw [map_mul, map_prod, longCodePaperRealGaussianFactor_neg_eq_conj]
    rw [longCodeDegree_neg]
    simp [longCodeFourierCoeffReal_neg_eq_conj]

theorem longCodePaperRealChainEndpointPolyC_im_eq_zero
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    (longCodePaperRealChainEndpointPolyC (q := q) (R := R) γ d h y).im = 0 := by
  have him :=
    congrArg Complex.im
      (conj_longCodePaperRealChainEndpointPolyC (q := q) (R := R) γ d h y)
  have him' :
      -(longCodePaperRealChainEndpointPolyC (q := q) (R := R) γ d h y).im
        =
      (longCodePaperRealChainEndpointPolyC (q := q) (R := R) γ d h y).im := by
    simpa using him
  nlinarith [him']

theorem ofReal_longCodePaperRealChainEndpointPoly_eq_endpointPolyC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    (longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h y : ℂ)
      =
    longCodePaperRealChainEndpointPolyC (q := q) (R := R) γ d h y := by
  apply Complex.ext
  · simp [longCodePaperRealChainEndpointPoly]
  · simp [longCodePaperRealChainEndpointPoly,
      longCodePaperRealChainEndpointPolyC_im_eq_zero (q := q) (R := R) γ d h y]

lemma endpointCoeff_mul_conj_mul_rho_eq
    (ρ γ : ℝ) (m : ℕ) (a : ℂ) :
    (((1 - γ : ℂ) ^ m * a) * conj (((1 - γ : ℂ) ^ m * a)) * (ρ : ℂ) ^ m) =
    (((ρ * (1 - γ) ^ (2 : ℕ)) ^ m * Complex.normSq a : ℝ) : ℂ) := by
  rw [Complex.mul_conj]
  rw [Complex.normSq_mul]
  have hpowC : ((1 - γ : ℂ) ^ m) = (((1 - γ) ^ m : ℝ) : ℂ) := by
    norm_num [Complex.ofReal_pow]
  rw [hpowC]
  rw [Complex.normSq_ofReal]
  rw [← Complex.ofReal_pow]
  rw [← Complex.ofReal_mul]
  congr 1
  rw [show (1 - γ) ^ m * (1 - γ) ^ m = ((1 - γ) ^ 2) ^ m by
    rw [← pow_add]
    rw [show m + m = 2 * m by omega]
    rw [pow_mul]]
  simp [mul_pow, mul_assoc, mul_comm]

theorem gaussianExpectationC_longCodePaperRealChainEndpointPolyC_mul_conj_eq_lowDegreeWeightedFourierMass
    {q R : ℕ} [NeZero q]
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
      (fun x y =>
        longCodePaperRealChainEndpointPolyC (q := q) (R := R) γ d h x *
          conj (longCodePaperRealChainEndpointPolyC (q := q) (R := R) γ d h y)) =
      (longCodeLowDegreeWeightedFourierMass (q := q) (R := R)
        (ρ * (1 - γ) ^ (2 : ℕ)) d h : ℂ) := by
  classical
  let S : Finset (LongCodePoint q R) :=
    Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d)
  let c : LongCodePoint q R → ℂ := fun β =>
    ((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
      longCodeFourierCoeffReal (q := q) (R := R) h β
  have hpoint : ∀ x y,
      longCodePaperRealChainEndpointPolyC (q := q) (R := R) γ d h x *
          conj (longCodePaperRealChainEndpointPolyC (q := q) (R := R) γ d h y)
        =
      Finset.sum S (fun β =>
        Finset.sum S (fun β' =>
          (c β * conj (c β')) *
            ((∏ j : Fin R, longCodePaperRealGaussianFactor (q := q) (R := R) β j x) *
              conj (∏ j : Fin R,
                longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)))) := by
    intro x y
    dsimp [S, c]
    unfold longCodePaperRealChainEndpointPolyC
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro β hβ
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro β' hβ'
    rw [map_mul]
    ring
  have hexpect :
      gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
        (fun x y =>
          longCodePaperRealChainEndpointPolyC (q := q) (R := R) γ d h x *
            conj (longCodePaperRealChainEndpointPolyC (q := q) (R := R) γ d h y))
        =
      ∑ β ∈ S, ∑ β' ∈ S,
        c β * conj (c β') *
          (if β = β' then (ρ : ℂ) ^ longCodeDegree (q := q) β else 0) := by
    rw [gaussianExpectationC_eq_of_pointwise hpoint]
    unfold gaussianExpectationC
    rw [MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl ?_
      intro β hβ
      rw [MeasureTheory.integral_finsetSum]
      · refine Finset.sum_congr rfl ?_
        intro β' hβ'
        have hcorr :=
          gaussianExpectationC_longCodePaperRealGaussianFactor_prod_mul_conj_eq_ite
            (q := q) (R := R) ρ hρ β β'
        have hint :
            (∫ (a : Fin (longCodePaperRealGaussianDim q R) → ℝ × ℝ),
              c β * conj (c β') *
                ((∏ j : Fin R,
                  longCodePaperRealGaussianFactor (q := q) (R := R) β j
                    (fun i => (a i).1)) *
                  conj (∏ j : Fin R,
                    longCodePaperRealGaussianFactor (q := q) (R := R) β' j
                      (fun i => (a i).2))) ∂Measure.pi fun x => bivariateGaussian ρ)
              =
            c β * conj (c β') *
              gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
                (fun x y =>
                  (∏ j : Fin R,
                    longCodePaperRealGaussianFactor (q := q) (R := R) β j x) *
                    conj (∏ j : Fin R,
                      longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) := by
          unfold gaussianExpectationC
          simpa [mul_assoc] using
            (MeasureTheory.integral_const_mul
              (μ := Measure.pi (fun x : Fin (longCodePaperRealGaussianDim q R) =>
                bivariateGaussian ρ))
              (r := c β * conj (c β'))
              (f := fun a : Fin (longCodePaperRealGaussianDim q R) → ℝ × ℝ =>
                (∏ j : Fin R,
                  longCodePaperRealGaussianFactor (q := q) (R := R) β j
                    (fun i => (a i).1)) *
                  conj (∏ j : Fin R,
                    longCodePaperRealGaussianFactor (q := q) (R := R) β' j
                      (fun i => (a i).2))))
        rw [hint, hcorr]
      · intro β' hβ'
        exact
          (integrable_bivariate_longCodePaperRealGaussianFactor_finset_prod_mul_conj
            (q := q) (R := R) ρ hρ Finset.univ β β').const_mul (c β * conj (c β'))
    · intro β hβ
      exact MeasureTheory.integrable_finsetSum S fun β' hβ' =>
        (integrable_bivariate_longCodePaperRealGaussianFactor_finset_prod_mul_conj
          (q := q) (R := R) ρ hρ Finset.univ β β').const_mul (c β * conj (c β'))
  rw [hexpect]
  unfold longCodeLowDegreeWeightedFourierMass
  dsimp [S, c]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl ?_
  intro β hβ
  rw [Finset.sum_eq_single β]
  · rw [ite_eq_left rfl]
    exact endpointCoeff_mul_conj_mul_rho_eq ρ γ (longCodeDegree (q := q) β)
      (longCodeFourierCoeffReal (q := q) (R := R) h β)
  · intro β' hβ' hne
    rw [ite_eq_right (Ne.symm hne)]
    ring
  · intro hnot
    exact (hnot hβ).elim

theorem gaussianNoiseStability_longCodePaperRealChainEndpointPoly_eq
    {q R : ℕ} [NeZero q] [NeZero R]
    (ρ γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    gaussianNoiseStability
        (longCodePaperRealGaussianDim q R)
        ρ
        (longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h)
      =
    longCodeLowDegreeWeightedFourierMass
        (q := q) (R := R)
        (ρ * (1 - γ) ^ (2 : ℕ))
        d h := by
  have hcomplex :=
    gaussianExpectationC_longCodePaperRealChainEndpointPolyC_mul_conj_eq_lowDegreeWeightedFourierMass
      (q := q) (R := R) ρ ⟨hρ0, hρ1⟩ γ d h
  have hstabC :
      (gaussianNoiseStability
        (longCodePaperRealGaussianDim q R)
        ρ
        (longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h) : ℂ)
        =
      gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
        (fun x y =>
          longCodePaperRealChainEndpointPolyC (q := q) (R := R) γ d h x *
            conj (longCodePaperRealChainEndpointPolyC (q := q) (R := R) γ d h y)) := by
    unfold gaussianNoiseStability gaussianExpectationC
    rw [← integral_complex_ofReal]
    congr 1
    funext xy
    rw [Complex.ofReal_mul]
    rw [ofReal_longCodePaperRealChainEndpointPoly_eq_endpointPolyC,
      ofReal_longCodePaperRealChainEndpointPoly_eq_endpointPolyC]
    simp [conj_longCodePaperRealChainEndpointPolyC]
  exact Complex.ofReal_injective (hstabC.trans hcomplex)

/-- Exact stability realization for the packaged real-chain endpoint witness.

This is the witness-level form of the endpoint Parseval identity.  It is intentionally
fixed at weight `ρ * (1 - γ)^2`; it is not the older, false identification of this
endpoint with low-degree mass at weight `1 - γ`. -/
theorem gaussianNoiseStability_longCodePaperRealChainEndpointWitness_eq
    {q R : ℕ} [NeZero q] [NeZero R]
    (ρ γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    gaussianNoiseStability
        (longCodePaperRealChainEndpointWitness (q := q) (R := R) γ d h).n
        ρ
        (longCodePaperRealChainEndpointWitness (q := q) (R := R) γ d h).s
      =
    longCodeLowDegreeWeightedFourierMass
        (q := q) (R := R)
        (ρ * (1 - γ) ^ (2 : ℕ))
        d h := by
  simpa [longCodePaperRealChainEndpointWitness] using
    gaussianNoiseStability_longCodePaperRealChainEndpointPoly_eq
      (q := q) (R := R) ρ γ d h hρ0 hρ1

theorem mooUniformQaryRealChainEndpointExactStability
    (q : ℕ) [NeZero q] (ρ : ℝ) :
    MooUniformQaryRealChainEndpointExactStability q ρ := by
  intro γ d hρ0 hρ1 hγ0 hγ1 R _ h
  have hγ_bounds : 0 ≤ γ ∧ γ ≤ 1 := ⟨hγ0, hγ1⟩
  clear hγ_bounds
  exact gaussianNoiseStability_longCodePaperRealChainEndpointPoly_eq
    (q := q) (R := R) ρ γ d h hρ0 hρ1

lemma one_sub_sq_pow_le_two_mul_nat_mul
    (γ : ℝ) (m : ℕ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    1 - ((1 - γ) ^ (2 : ℕ)) ^ m ≤ 2 * (m : ℝ) * γ := by
  let a : ℝ := (1 - γ) ^ (2 : ℕ)
  have ha0 : 0 ≤ a := by
    dsimp [a]
    positivity
  have ha1 : a ≤ 1 := by
    dsimp [a]
    have hnonneg : 0 ≤ 1 - γ := by linarith
    have hle : 1 - γ ≤ 1 := by linarith
    simpa using (pow_le_one₀ (n := 2) hnonneg hle)
  have hfactor_nonneg : 0 ≤ 1 - a := by linarith
  have hsum_le : (∑ i ∈ Finset.range m, a ^ i) ≤ (m : ℝ) := by
    calc
      (∑ i ∈ Finset.range m, a ^ i) ≤ ∑ _i ∈ Finset.range m, (1 : ℝ) := by
        exact Finset.sum_le_sum (fun i hi => pow_le_one₀ ha0 ha1)
      _ = (m : ℝ) := by simp
  have hfactor_le : 1 - a ≤ 2 * γ := by
    dsimp [a]
    nlinarith [sq_nonneg γ]
  have hgeom := geom_sum_mul_of_le_one ha1 m
  calc
    1 - ((1 - γ) ^ (2 : ℕ)) ^ m = 1 - a ^ m := by simp [a]
    _ = (∑ i ∈ Finset.range m, a ^ i) * (1 - a) := by rw [hgeom]
    _ ≤ (m : ℝ) * (2 * γ) := by
      exact mul_le_mul hsum_le hfactor_le hfactor_nonneg (Nat.cast_nonneg m)
    _ = 2 * (m : ℝ) * γ := by ring

lemma nat_mul_pow_le_inv_one_sub
    (ρ : ℝ) (m : ℕ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (m : ℝ) * ρ ^ m ≤ (1 - ρ)⁻¹ := by
  have hρ1le : ρ ≤ 1 := le_of_lt hρ1
  have hsum_ge : (m : ℝ) * ρ ^ m ≤ ∑ i ∈ Finset.range m, ρ ^ i := by
    calc
      (m : ℝ) * ρ ^ m = ∑ _i ∈ Finset.range m, ρ ^ m := by simp [mul_comm]
      _ ≤ ∑ i ∈ Finset.range m, ρ ^ i := by
        exact Finset.sum_le_sum (fun i hi =>
          pow_le_pow_of_le_one hρ0 hρ1le (Nat.le_of_lt (Finset.mem_range.mp hi)))
  have hsum_le_inv : (∑ i ∈ Finset.range m, ρ ^ i) ≤ (1 - ρ)⁻¹ := by
    have hden_pos : 0 < 1 - ρ := by linarith
    have hprod : (∑ i ∈ Finset.range m, ρ ^ i) * (1 - ρ) ≤ 1 := by
      rw [geom_sum_mul_of_le_one hρ1le m]
      have hp : 0 ≤ ρ ^ m := pow_nonneg hρ0 _
      linarith
    have h' := (le_inv_mul_iff₀'
      (a := ∑ i ∈ Finset.range m, ρ ^ i) (b := 1) (c := 1 - ρ) hden_pos).mpr hprod
    simpa using h'
  exact hsum_ge.trans hsum_le_inv

lemma abs_pow_sub_smoothed_pow_le
    (ρ γ : ℝ) (m : ℕ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    |ρ ^ m - (ρ * (1 - γ) ^ (2 : ℕ)) ^ m| ≤ 2 * γ / (1 - ρ) := by
  let δ : ℝ := (1 - γ) ^ (2 : ℕ)
  have hδ0 : 0 ≤ δ := by
    dsimp [δ]
    positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    have hnonneg : 0 ≤ 1 - γ := by linarith
    have hle : 1 - γ ≤ 1 := by linarith
    simpa using (pow_le_one₀ (n := 2) hnonneg hle)
  have hρpow_nonneg : 0 ≤ ρ ^ m := pow_nonneg hρ0 _
  have hprod_le : (ρ * δ) ^ m ≤ ρ ^ m := by
    rw [mul_pow]
    calc
      ρ ^ m * δ ^ m ≤ ρ ^ m * 1 := by
        exact mul_le_mul_of_nonneg_left (pow_le_one₀ hδ0 hδ1) hρpow_nonneg
      _ = ρ ^ m := by ring
  have hdiff_nonneg : 0 ≤ ρ ^ m - (ρ * δ) ^ m := sub_nonneg.mpr hprod_le
  have hdiff_eq : ρ ^ m - (ρ * δ) ^ m = ρ ^ m * (1 - δ ^ m) := by
    rw [mul_pow]
    ring
  have hsmooth : 1 - δ ^ m ≤ 2 * (m : ℝ) * γ := by
    simpa [δ] using one_sub_sq_pow_le_two_mul_nat_mul γ m hγ0 hγ1
  calc
    |ρ ^ m - (ρ * (1 - γ) ^ (2 : ℕ)) ^ m|
        = ρ ^ m - (ρ * δ) ^ m := by
          rw [abs_of_nonneg hdiff_nonneg]
    _ = ρ ^ m * (1 - δ ^ m) := hdiff_eq
    _ ≤ ρ ^ m * (2 * (m : ℝ) * γ) := by
      exact mul_le_mul_of_nonneg_left hsmooth hρpow_nonneg
    _ = (2 * γ) * ((m : ℝ) * ρ ^ m) := by ring
    _ ≤ (2 * γ) * (1 - ρ)⁻¹ := by
      exact mul_le_mul_of_nonneg_left
        (nat_mul_pow_le_inv_one_sub ρ m hρ0 hρ1) (by nlinarith)
    _ = 2 * γ / (1 - ρ) := by ring

theorem abs_lowDegreeWeightedFourierMass_sub_smoothed_le
    {q R : ℕ} [NeZero q]
    (ρ γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    |longCodeLowDegreeWeightedFourierMass (q := q) (R := R) ρ d h
        -
      longCodeLowDegreeWeightedFourierMass
        (q := q) (R := R) (ρ * (1 - γ) ^ 2) d h|
      ≤
    (2 * γ / (1 - ρ)) * longCodeVariance h := by
  classical
  let S : Finset (LongCodePoint q R) :=
    Finset.univ.filter fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d
  let T : Finset (LongCodePoint q R) :=
    Finset.univ.filter fun α : LongCodePoint q R => α ≠ 0
  let C : ℝ := 2 * γ / (1 - ρ)
  let σ : ℝ := ρ * (1 - γ) ^ (2 : ℕ)
  let w : LongCodePoint q R → ℝ := fun α =>
    Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    exact div_nonneg (by nlinarith) (by linarith)
  have hdiff_sum :
      longCodeLowDegreeWeightedFourierMass (q := q) (R := R) ρ d h -
        longCodeLowDegreeWeightedFourierMass (q := q) (R := R) σ d h
        =
      ∑ α ∈ S, (ρ ^ longCodeDegree (q := q) α - σ ^ longCodeDegree (q := q) α) * w α := by
    unfold longCodeLowDegreeWeightedFourierMass
    dsimp [S, σ, w]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro α hα
    ring
  have hterm : ∀ α ∈ S,
      |(ρ ^ longCodeDegree (q := q) α - σ ^ longCodeDegree (q := q) α) * w α|
        ≤
      if α = 0 then 0 else C * w α := by
    intro α hα
    by_cases hα0 : α = 0
    · subst α
      have hdeg0 : longCodeDegree (q := q) (0 : LongCodePoint q R) = 0 := by
        simp [longCodeDegree, longCodeSupport]
      simp [hdeg0]
    · have hw_nonneg : 0 ≤ w α := by
        dsimp [w]
        exact Complex.normSq_nonneg _
      have hscalar :=
        abs_pow_sub_smoothed_pow_le ρ γ (longCodeDegree (q := q) α) hρ0 hρ1 hγ0 hγ1
      have hbound := mul_le_mul_of_nonneg_right hscalar hw_nonneg
      simpa [hα0, C, σ, abs_of_nonneg hw_nonneg] using hbound
  have hsum_abs_le :
      ∑ α ∈ S,
        |(ρ ^ longCodeDegree (q := q) α - σ ^ longCodeDegree (q := q) α) * w α|
        ≤
      ∑ α ∈ S, if α = 0 then 0 else C * w α := by
    exact Finset.sum_le_sum hterm
  have hif_eq :
      (∑ α ∈ S, if α = 0 then 0 else C * w α)
        =
      ∑ α ∈ S.filter (fun α : LongCodePoint q R => α ≠ 0), C * w α := by
    have hswitch :
        (∑ α ∈ S, if α = 0 then 0 else C * w α)
          =
        ∑ α ∈ S, if α ≠ 0 then C * w α else 0 := by
      refine Finset.sum_congr rfl ?_
      intro α hα
      by_cases hα0 : α = 0
      · simp [hα0]
      · simp [hα0]
    rw [hswitch]
    exact (Finset.sum_filter
      (s := S) (p := fun α : LongCodePoint q R => α ≠ 0)
      (f := fun α => C * w α)).symm
  have hsubset : S.filter (fun α : LongCodePoint q R => α ≠ 0) ⊆ T := by
    intro α hα
    dsimp [T]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.mem_filter.mp hα).2
  have hsubset_sum :
      ∑ α ∈ S.filter (fun α : LongCodePoint q R => α ≠ 0), C * w α
        ≤
      ∑ α ∈ T, C * w α := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (by
        intro α hαT hαnot
        exact mul_nonneg hC_nonneg (by dsimp [w]; exact Complex.normSq_nonneg _))
  have hT_sum :
      (∑ α ∈ T, C * w α) = C * longCodeVariance h := by
    calc
      (∑ α ∈ T, C * w α) = C * ∑ α ∈ T, w α := by rw [Finset.mul_sum]
      _ = C * longCodeVariance h := by
        congr 1
        rw [longCodeVariance_eq_sum_nonzero_fourierMass (q := q) (R := R) h]
  calc
    |longCodeLowDegreeWeightedFourierMass (q := q) (R := R) ρ d h -
        longCodeLowDegreeWeightedFourierMass (q := q) (R := R) (ρ * (1 - γ) ^ 2) d h|
        =
      |∑ α ∈ S, (ρ ^ longCodeDegree (q := q) α - σ ^ longCodeDegree (q := q) α) * w α| := by
        rw [hdiff_sum]
    _ ≤ ∑ α ∈ S,
        |(ρ ^ longCodeDegree (q := q) α - σ ^ longCodeDegree (q := q) α) * w α| := by
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ α ∈ S, if α = 0 then 0 else C * w α := hsum_abs_le
    _ = ∑ α ∈ S.filter (fun α : LongCodePoint q R => α ≠ 0), C * w α := hif_eq
    _ ≤ ∑ α ∈ T, C * w α := hsubset_sum
    _ = C * longCodeVariance h := hT_sum
    _ = (2 * γ / (1 - ρ)) * longCodeVariance h := by rfl

theorem abs_lowDegreeWeightedFourierMass_sub_smoothed_le_unitInterval
    {q R : ℕ} [NeZero q]
    (ρ γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1) :
    |longCodeLowDegreeWeightedFourierMass (q := q) (R := R) ρ d h
        -
      longCodeLowDegreeWeightedFourierMass
        (q := q) (R := R) (ρ * (1 - γ) ^ 2) d h|
      ≤
    2 * γ / (1 - ρ) := by
  let C : ℝ := 2 * γ / (1 - ρ)
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    exact div_nonneg (by nlinarith) (by linarith)
  have hsmooth :=
    abs_lowDegreeWeightedFourierMass_sub_smoothed_le
      (q := q) (R := R) ρ γ d h hρ0 hρ1 hγ0 hγ1
  have hvar := longCodeVariance_le_one_of_unitInterval (q := q) (R := R) hh0 hh1
  calc
    |longCodeLowDegreeWeightedFourierMass (q := q) (R := R) ρ d h -
        longCodeLowDegreeWeightedFourierMass (q := q) (R := R) (ρ * (1 - γ) ^ 2) d h|
        ≤ C * longCodeVariance h := hsmooth
    _ ≤ C * 1 := by
      exact mul_le_mul_of_nonneg_left hvar hC_nonneg
    _ = 2 * γ / (1 - ρ) := by
      dsimp [C]
      ring

theorem abs_longCodeInner_sub_endpointGaussianStability_le
    {q R : ℕ} [NeZero q] [NeZero R]
    (ρ γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1) :
    |longCodeInner (q := q) (R := R) h
        (longCodeNoise (q := q) (R := R) ρ h)
        -
      gaussianNoiseStability
        (longCodePaperRealGaussianDim q R)
        ρ
        (longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h)|
      ≤
    ρ ^ (d + 1) + 2 * γ / (1 - ρ) := by
  let LDρ : ℝ := longCodeLowDegreeWeightedFourierMass (q := q) (R := R) ρ d h
  let LDσ : ℝ :=
    longCodeLowDegreeWeightedFourierMass (q := q) (R := R)
      (ρ * (1 - γ) ^ (2 : ℕ)) d h
  let HD : ℝ := longCodeHighDegreeWeightedFourierMass (q := q) (R := R) ρ d h
  let C : ℝ := 2 * γ / (1 - ρ)
  have hρ1le : ρ ≤ 1 := le_of_lt hρ1
  have hinner :
      longCodeInner (q := q) (R := R) h
          (longCodeNoise (q := q) (R := R) ρ h)
        =
      LDρ + HD := by
    dsimp [LDρ, HD]
    exact longCodeInner_eq_lowDegreeWeightedFourierMass_add_highDegreeWeightedFourierMass_of_nonneg
      (q := q) (R := R) ρ d h
  have hstab :
      gaussianNoiseStability
          (longCodePaperRealGaussianDim q R)
          ρ
          (longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h)
        =
      LDσ := by
    dsimp [LDσ]
    exact gaussianNoiseStability_longCodePaperRealChainEndpointPoly_eq
      (q := q) (R := R) ρ γ d h hρ0 hρ1le
  have hsmooth : |LDρ - LDσ| ≤ C := by
    dsimp [LDρ, LDσ, C]
    exact abs_lowDegreeWeightedFourierMass_sub_smoothed_le_unitInterval
      (q := q) (R := R) ρ γ d h hρ0 hρ1 hγ0 hγ1 hh0 hh1
  have hHD_nonneg : 0 ≤ HD := by
    dsimp [HD]
    unfold longCodeHighDegreeWeightedFourierMass
    exact Finset.sum_nonneg fun α hα =>
      mul_nonneg (pow_nonneg hρ0 _) (Complex.normSq_nonneg _)
  have hHD_le : HD ≤ ρ ^ (d + 1) := by
    have htail :=
      longCodeHighDegreeWeightedFourierMass_le_pow_mul_variance
        (q := q) (R := R) ρ d h hρ0 hρ1le
    have hvar := longCodeVariance_le_one_of_unitInterval (q := q) (R := R) hh0 hh1
    have hpow_nonneg : 0 ≤ ρ ^ (d + 1) := pow_nonneg hρ0 _
    calc
      HD ≤ ρ ^ (d + 1) * longCodeVariance h := by
        dsimp [HD]
        exact htail
      _ ≤ ρ ^ (d + 1) * 1 := by
        exact mul_le_mul_of_nonneg_left hvar hpow_nonneg
      _ = ρ ^ (d + 1) := by ring
  have hHD_abs : |HD| ≤ ρ ^ (d + 1) := by
    rw [abs_of_nonneg hHD_nonneg]
    exact hHD_le
  calc
    |longCodeInner (q := q) (R := R) h
        (longCodeNoise (q := q) (R := R) ρ h)
        -
      gaussianNoiseStability
        (longCodePaperRealGaussianDim q R)
        ρ
        (longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h)|
        =
      |(LDρ - LDσ) + HD| := by
        rw [hinner, hstab]
        ring_nf
    _ ≤ |LDρ - LDσ| + |HD| := abs_add_le _ _
    _ ≤ C + ρ ^ (d + 1) := add_le_add hsmooth hHD_abs
    _ = ρ ^ (d + 1) + 2 * γ / (1 - ρ) := by
      dsimp [C]
      ring

/-- Approximate full-noise stability realization for the packaged real-chain endpoint witness. -/
theorem abs_longCodeInner_sub_endpointWitnessGaussianStability_le
    {q R : ℕ} [NeZero q] [NeZero R]
    (ρ γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1) :
    |longCodeInner (q := q) (R := R) h
        (longCodeNoise (q := q) (R := R) ρ h)
        -
      gaussianNoiseStability
        (longCodePaperRealChainEndpointWitness (q := q) (R := R) γ d h).n
        ρ
        (longCodePaperRealChainEndpointWitness (q := q) (R := R) γ d h).s|
      ≤
    ρ ^ (d + 1) + 2 * γ / (1 - ρ) := by
  simpa [longCodePaperRealChainEndpointWitness] using
    abs_longCodeInner_sub_endpointGaussianStability_le
      (q := q) (R := R) ρ γ d h hρ0 hρ1 hγ0 hγ1 hh0 hh1

theorem mooUniformQaryRealChainEndpointApproxStability
    (q : ℕ) [NeZero q] (ρ : ℝ) :
    MooUniformQaryRealChainEndpointApproxStability q ρ := by
  intro γ d hρ0 hρ1 hγ0 hγ1 R _ h hh0 hh1
  exact abs_longCodeInner_sub_endpointGaussianStability_le
    (q := q) (R := R) ρ γ d h hρ0 hρ1 hγ0 hγ1 hh0 hh1

theorem longCodePaperRealChainTestAverage_id_succ_eq
    {q R : ℕ} [NeZero q] [NeZero R]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : ℕ) (hk : k < R) :
    longCodePaperRealChainTestAverage (q := q) (R := R) γ d h (fun t : ℝ => t) (k + 1)
      =
    longCodePaperRealChainTestAverage (q := q) (R := R) γ d h (fun t : ℝ => t) k := by
  let D : LongCodePoint q R → ℝ := fun x =>
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y =>
        longCodePaperRealChainDiscreteEval
          (q := q) (R := R) γ d ⟨k, hk⟩ h (fun t : ℝ => t) x y)
  let G : LongCodePoint q R → ℝ := fun x =>
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y =>
        longCodePaperRealChainGaussianEval
          (q := q) (R := R) γ d ⟨k, hk⟩ h (fun t : ℝ => t) x y)
  let Δdg : ℝ := Probability.avg (fun x : LongCodePoint q R => D x - G x)
  let Δgd : ℝ := Probability.avg (fun x : LongCodePoint q R => G x - D x)
  have hbound :=
    abs_avg_longCodePaperRealChainCommonApprox_le
      (q := q) (R := R) γ d ⟨k, hk⟩ h (fun t : ℝ => t) 0
      mooUniformThirdDerivBound_id_zero
  have hΔdg_eq :
      Δdg =
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              longCodePaperRealChainDiscreteEval
                (q := q) (R := R) γ d ⟨k, hk⟩ h (fun t : ℝ => t) x y -
              longCodePaperRealChainGaussianEval
                (q := q) (R := R) γ d ⟨k, hk⟩ h (fun t : ℝ => t) x y)) := by
    unfold Δdg D G
    refine avg_congr ?_
    intro x
    exact (gaussianMean_sub
      (integrable_longCodePaperRealChainDiscreteEval_of_thirdDerivBound
        (q := q) (R := R) γ d ⟨k, hk⟩ h (fun t : ℝ => t) 0
        mooUniformThirdDerivBound_id_zero x)
      (integrable_longCodePaperRealChainGaussianEval_of_thirdDerivBound
        (q := q) (R := R) γ d ⟨k, hk⟩ h (fun t : ℝ => t) 0
        mooUniformThirdDerivBound_id_zero x)).symm
  have hΔdg : Δdg = 0 := by
    rw [hΔdg_eq]
    have hbound0 :
        |Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              longCodePaperRealChainDiscreteEval
                (q := q) (R := R) γ d ⟨k, hk⟩ h (fun t : ℝ => t) x y -
              longCodePaperRealChainGaussianEval
                (q := q) (R := R) γ d ⟨k, hk⟩ h (fun t : ℝ => t) x y))| ≤ 0 := by
      simpa using hbound
    exact abs_eq_zero.mp (le_antisymm hbound0 (abs_nonneg _))
  have hswap : Δgd = -Δdg := by
    calc
      Δgd = Probability.avg G - Probability.avg D := by
        simp [Δgd, G, D, Probability.avg_sub]
      _ = -(Probability.avg D - Probability.avg G) := by
        ring
      _ = -Δdg := by
        simp [Δdg, G, D, Probability.avg_sub]
  have hΔgd : Δgd = 0 := by
    rw [hswap, hΔdg]
    ring
  have havg_diff : Probability.avg G - Probability.avg D = 0 := by
    calc
      Probability.avg G - Probability.avg D = Δgd := by
        simp [Δgd, Probability.avg_sub]
      _ = 0 := hΔgd
  have hgauss :
      Probability.avg (fun x : LongCodePoint q R => G x) =
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              (fun t : ℝ => t)
                (longCodePaperRealChainBase (q := q) (R := R) γ d ⟨k, hk⟩ h x y +
                  longCodePaperRealChainGaussianBlock
                    (q := q) (R := R) γ d ⟨k, hk⟩ h x y))) := by
    refine avg_congr ?_
    intro x
    exact gaussianMean_longCodePaperRealChainGaussianEval_eq_pointwise_of_thirdDerivBound
      (q := q) (R := R) γ d ⟨k, hk⟩ h (fun t : ℝ => t) 0
      mooUniformThirdDerivBound_id_zero x
  have hdisc :
      Probability.avg (fun x : LongCodePoint q R => D x) =
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              (fun t : ℝ => t)
                (longCodePaperRealChainBase (q := q) (R := R) γ d ⟨k, hk⟩ h x y +
                  longCodePaperRealChainDiscreteBlock
                    (q := q) (R := R) γ d ⟨k, hk⟩ h x y))) := by
    simpa [D] using
      avg_gaussianMean_longCodePaperRealChainDiscreteEval_eq_pointwise_of_thirdDerivBound
        (q := q) (R := R) γ d ⟨k, hk⟩ h (fun t : ℝ => t) 0
        mooUniformThirdDerivBound_id_zero
  have hinc :=
    longCodePaperRealChainTestAverage_succ_sub
      (q := q) (R := R) γ d h (fun t : ℝ => t) (hk := hk)
  rw [← hgauss, ← hdisc] at hinc
  have hdiff :
      longCodePaperRealChainTestAverage (q := q) (R := R) γ d h (fun t : ℝ => t) (k + 1) -
        longCodePaperRealChainTestAverage (q := q) (R := R) γ d h (fun t : ℝ => t) k = 0 := by
    rw [hinc, havg_diff]
  exact sub_eq_zero.mp hdiff

theorem longCodePaperRealChainTestAverage_id_eq_zero
    {q R : ℕ} [NeZero q] [NeZero R]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    ∀ k : ℕ, k ≤ R →
      longCodePaperRealChainTestAverage (q := q) (R := R) γ d h (fun t : ℝ => t) k
        =
      longCodePaperRealChainTestAverage (q := q) (R := R) γ d h (fun t : ℝ => t) 0
  | 0, _ => rfl
  | k + 1, hk => by
      have hklt : k < R := Nat.lt_of_succ_le hk
      calc
        longCodePaperRealChainTestAverage (q := q) (R := R) γ d h (fun t : ℝ => t) (k + 1)
          =
        longCodePaperRealChainTestAverage (q := q) (R := R) γ d h (fun t : ℝ => t) k :=
            longCodePaperRealChainTestAverage_id_succ_eq (q := q) (R := R) γ d h k hklt
        _ =
        longCodePaperRealChainTestAverage (q := q) (R := R) γ d h (fun t : ℝ => t) 0 :=
            longCodePaperRealChainTestAverage_id_eq_zero (q := q) (R := R) γ d h k
              (Nat.le_of_lt hklt)

theorem gaussianMean_longCodePaperRealChainEndpointPoly_eq_avg_smoothedLowDegreePart
    {q R : ℕ} [NeZero q] [NeZero R]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y => longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h y)
      =
    Probability.avg (fun x : LongCodePoint q R =>
      longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x) := by
  have hend :=
    longCodePaperRealChainTestAverage_all_endpoint
      (q := q) (R := R) γ d h (fun t : ℝ => t)
  have hstart :=
    longCodePaperRealChainTestAverage_zero
      (q := q) (R := R) γ d h (fun t : ℝ => t)
  have hchain :=
    longCodePaperRealChainTestAverage_id_eq_zero
      (q := q) (R := R) γ d h R le_rfl
  rw [hend, hstart] at hchain
  exact hchain

theorem gaussianMean_longCodePaperRealChainEndpointWitness_eq_avg_smoothedLowDegreePart
    {q R : ℕ} [NeZero q] [NeZero R]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    Gaussian.gaussianMean
        (longCodePaperRealChainEndpointWitness (q := q) (R := R) γ d h).n
        (longCodePaperRealChainEndpointWitness (q := q) (R := R) γ d h).s
      =
    Probability.avg (fun x : LongCodePoint q R =>
      longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x) := by
  simpa [longCodePaperRealChainEndpointWitness] using
    gaussianMean_longCodePaperRealChainEndpointPoly_eq_avg_smoothedLowDegreePart
      (q := q) (R := R) γ d h

theorem gaussianMean_longCodePaperRealChainEndpointWitness_eq_longCodeMean
    {q R : ℕ} [NeZero q] [NeZero R]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    Gaussian.gaussianMean
        (longCodePaperRealChainEndpointWitness (q := q) (R := R) γ d h).n
        (longCodePaperRealChainEndpointWitness (q := q) (R := R) γ d h).s
      =
    longCodeMean h := by
  rw [gaussianMean_longCodePaperRealChainEndpointWitness_eq_avg_smoothedLowDegreePart
    (q := q) (R := R) γ d h]
  exact longCodeMean_smoothedLowDegreePart_eq_mean (q := q) (R := R) γ d h

end

end UniqueGames.ConstantRegime
