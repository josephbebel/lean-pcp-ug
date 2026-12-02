import UniqueGames.LongCodeMOO.Soundness.Honest
import UniqueGames.LongCodeMOO.Zeta.Gluing
import UniqueGames.ConstantRegime.RealChain.Endpoint.Stability
import UniqueGames.ConstantRegime.RealChain.Endgame.WeightedWolff

/-!
# UniqueGames.ConstantRegime.RealChain.Endpoint.ZetaWitness

Primitive explicit-zeta witness theorem for the corrected real-chain endpoint.

This file exposes the actual endpoint witness, rather than only the existential witness from the
abstract single-swap package.  The downstream smoothed-clip route needs this exact witness so it can
combine the primitive explicit-zeta comparison with the endpoint stability approximation.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

/-- Exact-endpoint single-swap target for the corrected real-chain Gaussian endpoint. -/
def MooUniformQarySingleSwapAtRealChainEndpointWitness
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ Ψ : ℝ → ℝ, ∀ M : ℝ,
        MooUniformThirdDerivBound Ψ M →
        ∃ G B : ℕ → ℝ,
          G 0 =
            Probability.avg (fun x : LongCodePoint q R =>
              Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) ∧
          G R =
            gaussianMean
              (longCodePaperRealChainEndpointWitness (q := q) (R := R) γ d h).n
              (fun z =>
                Ψ ((longCodePaperRealChainEndpointWitness (q := q) (R := R) γ d h).s z)) ∧
          (∀ k : ℕ, k < R →
            |G (k + 1) - G k| ≤ M * ((1 : ℝ) / 3) * B k) ∧
          (∀ k : ℕ, k < R →
            B k ≤ (8 * Real.sqrt q) ^ d *
              ((if hk : k < R then
                  longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩
                else 0) ^ (3 / 2 : ℝ)))

theorem mooUniformQarySingleSwapAtRealChainEndpointWitness_of_realChainCubicData
    {q : ℕ} [NeZero q]
    (hdisc3 : MooUniformQaryPaperRealChainDiscreteCubicBound q)
    (hgauss3 : MooUniformQaryPaperRealChainGaussianCubicBound q) :
    MooUniformQarySingleSwapAtRealChainEndpointWitness q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ M hC3
  let G : ℕ → ℝ := longCodePaperRealChainTestAverage (q := q) (R := R) γ d h Ψ
  let B : ℕ → ℝ := fun k =>
    if hk : k < R then
      (8 * Real.sqrt q) ^ d *
        (longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ ^ (3 / 2 : ℝ))
    else 0
  refine ⟨G, B, ?_, ?_, ?_, ?_⟩
  · simp [G]
  · simp [G, longCodePaperRealChainEndpointWitness]
  · intro k hk
    have hMnonneg : 0 ≤ M * ((1 : ℝ) / 6) := by
      have hM0 : 0 ≤ M := mooUniformThirdDerivBound_nonneg hC3
      positivity
    rw [show G (k + 1) - G k =
        longCodePaperRealChainTestAverage (q := q) (R := R) γ d h Ψ (k + 1) -
          longCodePaperRealChainTestAverage (q := q) (R := R) γ d h Ψ k by rfl]
    rw [mooUniformQaryPaperRealChainIncrementRealization_theorem
      (q := q) γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3 ⟨k, hk⟩]
    calc
      |Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              longCodePaperRealChainGaussianEval
                (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y -
              longCodePaperRealChainDiscreteEval
                (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y))|
        =
      |Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              longCodePaperRealChainDiscreteEval
                (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y -
              longCodePaperRealChainGaussianEval
                (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y))| := by
            have havgneg :
                Probability.avg (fun x : LongCodePoint q R =>
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                    (fun y =>
                      longCodePaperRealChainGaussianEval
                        (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y -
                      longCodePaperRealChainDiscreteEval
                        (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y)) =
                Probability.avg (fun x : LongCodePoint q R =>
                  -Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                    (fun y =>
                      longCodePaperRealChainDiscreteEval
                        (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y -
                      longCodePaperRealChainGaussianEval
                        (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y)) := by
              refine avg_congr ?_
              intro x
              have hneg :
                  (fun y =>
                    longCodePaperRealChainGaussianEval
                      (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y -
                    longCodePaperRealChainDiscreteEval
                      (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y)
                    =
                  (fun y =>
                    -(longCodePaperRealChainDiscreteEval
                      (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y -
                      longCodePaperRealChainGaussianEval
                        (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y)) := by
                    funext y
                    ring
              rw [hneg, gaussianMean_neg]
            rw [havgneg]
            unfold Probability.avg
            simp only [Finset.sum_neg_distrib]
            let S : ℝ :=
              ∑ x : LongCodePoint q R,
                Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                  (fun y =>
                    longCodePaperRealChainDiscreteEval
                      (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y -
                    longCodePaperRealChainGaussianEval
                      (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y)
            change |(-S) / ↑(Fintype.card (LongCodePoint q R))| =
                |S / ↑(Fintype.card (LongCodePoint q R))|
            have hdiv :
                (-S) / ↑(Fintype.card (LongCodePoint q R)) =
                  -(S / ↑(Fintype.card (LongCodePoint q R))) := by
              ring
            rw [hdiv, abs_neg]
      _ ≤
        M * ((1 : ℝ) / 6) * (
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun y => longCodePaperRealChainDiscreteCubicMajorant
                (q := q) (R := R) γ d ⟨k, hk⟩ h x y)) +
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun y => longCodePaperRealChainGaussianCubicMajorant
                (q := q) (R := R) γ d ⟨k, hk⟩ h x y))) := by
            exact abs_avg_longCodePaperRealChainCommonApprox_le
              (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ M hC3
      _ ≤
        M * ((1 : ℝ) / 6) *
          ((8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ ^ (3 / 2 : ℝ)) +
           (8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ ^ (3 / 2 : ℝ))) := by
            have hdisc :
                Probability.avg (fun x : LongCodePoint q R =>
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                    (fun y => longCodePaperRealChainDiscreteCubicMajorant
                      (q := q) (R := R) γ d ⟨k, hk⟩ h x y))
                  ≤
                (8 * Real.sqrt q) ^ d *
                  (longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ ^ (3 / 2 : ℝ)) :=
              hdisc3 γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf ⟨k, hk⟩
            have hgauss :
                Probability.avg (fun x : LongCodePoint q R =>
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                    (fun y => longCodePaperRealChainGaussianCubicMajorant
                      (q := q) (R := R) γ d ⟨k, hk⟩ h x y))
                  ≤
                (8 * Real.sqrt q) ^ d *
                  (longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ ^ (3 / 2 : ℝ)) :=
              hgauss3 γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf ⟨k, hk⟩
            have hsum :
                Probability.avg (fun x : LongCodePoint q R =>
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                    (fun y => longCodePaperRealChainDiscreteCubicMajorant
                      (q := q) (R := R) γ d ⟨k, hk⟩ h x y)) +
                Probability.avg (fun x : LongCodePoint q R =>
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                    (fun y => longCodePaperRealChainGaussianCubicMajorant
                      (q := q) (R := R) γ d ⟨k, hk⟩ h x y))
                  ≤
                (8 * Real.sqrt q) ^ d *
                    (longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ ^ (3 / 2 : ℝ)) +
                  (8 * Real.sqrt q) ^ d *
                    (longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ ^ (3 / 2 : ℝ)) := by
              linarith
            exact mul_le_mul_of_nonneg_left hsum hMnonneg
      _ = M * ((1 : ℝ) / 3) * B k := by
          simp [B, hk]
          ring
  · intro k hk
    simp [B, hk]

theorem isMooUniformQaryPrimitiveWitness_realChainEndpoint_of_singleSwapAtRealChainEndpointWitness
    {q : ℕ} [NeZero q]
    (hswap : MooUniformQarySingleSwapAtRealChainEndpointWitness q) :
    ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
      0 < γ →
      γ < 1 →
      0 < τ →
      τ < 1 / 2 →
      ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
        (∀ x, 0 ≤ h x) →
        (∀ x, h x ≤ 1) →
        longCodeMean h = 1 / q →
        (∀ i : Fin R,
          longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
        IsMooUniformQaryPrimitiveWitness q γ d τ h
          (longCodePaperRealChainEndpointWitness (q := q) (R := R) γ d h) := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ M hC3
  rcases hswap γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3 with
    ⟨G, B, hG0, hGR, hstep, hblock⟩
  have hsum :
      ∑ i : Fin R, (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)
        ≤ τ ^ (1 / 2 : ℝ) * d := by
    exact sum_longCodeLowDegreeInfluence_rpow_threeHalves_le_d_mul_tauHalf
      (q := q) (R := R) d h τ (le_of_lt hτ0) hh0 hh1 hinf
  have hM0 : 0 ≤ M := mooUniformThirdDerivBound_nonneg hC3
  have hfac : 0 ≤ M * ((1 : ℝ) / 3) := by
    nlinarith
  have hstep' :
      ∀ i : Fin R, |G (i.1 + 1) - G i.1| ≤ M * ((1 : ℝ) / 3) * B i.1 := by
    intro i
    exact hstep i.1 i.2
  have hsum_eq :
      Finset.sum (Finset.range R) (fun k => |G (k + 1) - G k|) =
        ∑ i : Fin R, |G (i.1 + 1) - G i.1| := by
    simpa using (Fin.sum_univ_eq_sum_range (fun k : ℕ => |G (k + 1) - G k|) R).symm
  calc
    |Probability.avg (fun x : LongCodePoint q R =>
        Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) -
        gaussianMean
          (longCodePaperRealChainEndpointWitness (q := q) (R := R) γ d h).n
          (fun z => Ψ ((longCodePaperRealChainEndpointWitness
            (q := q) (R := R) γ d h).s z))|
      = |G R - G 0| := by
          rw [hG0, hGR, abs_sub_comm]
    _ ≤ Finset.sum (Finset.range R) (fun k => |G (k + 1) - G k|) :=
          abs_sub_le_sum_range_succ G R
    _ = ∑ i : Fin R, |G (i.1 + 1) - G i.1| := hsum_eq
    _ ≤ ∑ i : Fin R, M * ((1 : ℝ) / 3) * B i.1 := by
          refine Finset.sum_le_sum ?_
          intro i hi
          exact hstep' i
    _ ≤ ∑ i : Fin R,
          M * ((1 : ℝ) / 3) *
            ((8 * Real.sqrt q) ^ d *
              (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) := by
          refine Finset.sum_le_sum ?_
          intro i hi
          have hi' :
              B i.1 ≤ (8 * Real.sqrt q) ^ d *
                (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ) := by
            simpa [i.2] using hblock i.1 i.2
          exact mul_le_mul_of_nonneg_left hi' hfac
    _ = M * ((1 : ℝ) / 3) * (8 * Real.sqrt q) ^ d *
        ∑ i : Fin R, (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ) := by
          rw [← Finset.mul_sum]
          rw [← Finset.mul_sum]
          ring
    _ ≤ M * ((1 : ℝ) / 3) * (8 * Real.sqrt q) ^ d * (τ ^ (1 / 2 : ℝ) * d) := by
          gcongr
    _ = mooUniformQaryPaperTestError q d τ M := by
          unfold mooUniformQaryPaperTestError mooUniformQaryPaperScalarError
          ring

theorem isMooUniformQaryPrimitiveWitness_realChainEndpoint_wolff
    {q R : ℕ} [NeZero q] [NeZero R]
    (γ : ℝ) (d : ℕ) (τ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2)
    (h : LongCodeRealFunc q R)
    (hh0 : ∀ x, 0 ≤ h x)
    (hh1 : ∀ x, h x ≤ 1)
    (hmean : longCodeMean h = 1 / q)
    (hinf :
      ∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) :
    IsMooUniformQaryPrimitiveWitness q γ d τ h
      (longCodePaperRealChainEndpointWitness (q := q) (R := R) γ d h) := by
  exact
    isMooUniformQaryPrimitiveWitness_realChainEndpoint_of_singleSwapAtRealChainEndpointWitness
      (q := q)
      (mooUniformQarySingleSwapAtRealChainEndpointWitness_of_realChainCubicData
        (q := q)
        (mooUniformQaryPaperRealChainDiscreteCubicBound_wolff (q := q))
        (mooUniformQaryPaperRealChainGaussianCubicBound_wolff (q := q)))
      γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf

theorem isMooUniformQaryPrimitiveWitnessForExplicitZeta_realChainEndpoint_wolff
    {q R : ℕ} [NeZero q] [NeZero R]
    (γ : ℝ) (d : ℕ) (τ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2)
    (h : LongCodeRealFunc q R)
    (hh0 : ∀ x, 0 ≤ h x)
    (hh1 : ∀ x, h x ≤ 1)
    (hmean : longCodeMean h = 1 / q)
    (hinf :
      ∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) :
    IsMooUniformQaryPrimitiveWitnessForExplicitZeta q γ d τ h
      (longCodePaperRealChainEndpointWitness (q := q) (R := R) γ d h) := by
  intro lam hlam M hC3
  exact isMooUniformQaryPrimitiveWitness_realChainEndpoint_wolff
    (q := q) (R := R) γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf
    (mooExplicitZetaWitness lam) M hC3

/-- A scalar budget lemma for choosing the endpoint smoothing parameter. -/
lemma two_mul_gamma_div_one_sub_le_quarter_of_le
    {ρ η γ : ℝ} (hη : 0 ≤ η) (hρ : ρ < 1)
    (hγle : γ ≤ η * (1 - ρ) / 16) :
    2 * γ / (1 - ρ) ≤ η / 4 := by
  have hden : 0 < 1 - ρ := by linarith
  rw [div_le_iff₀ hden]
  nlinarith

theorem smoothedInvarianceClipWitnessQary_of_realChainWolff
    {q : ℕ} [NeZero q]
    (ρ : ℝ)
    (_hq : 2 ≤ q)
    (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) :
    SmoothedInvarianceClipWitnessQary q ρ := by
  rcases
      mooZetaSmoothApproximationC3Family_of_explicitZeta
        (mooExplicitZetaSmoothApproximation_of_c3Bound mooExplicitZetaC3Bound) with
    ⟨B, hB0, hζmeas, hζapprox, hζc3fam⟩
  intro η hη
  let η0 : ℝ := min η 1
  have hη0_pos : 0 < η0 := by
    dsimp [η0]
    exact lt_min hη zero_lt_one
  have hη0_le_η : η0 ≤ η := by
    dsimp [η0]
    exact min_le_left _ _
  let η' : ℝ := min η0 (η0 ^ 2)
  have hη'0 : 0 < η' := by
    dsimp [η']
    apply lt_min hη0_pos
    positivity
  have hη'_le_η0 : η' ≤ η0 := by
    dsimp [η']
    exact min_le_left _ _
  have hη'_le_η0_sq : η' ≤ η0 ^ 2 := by
    dsimp [η']
    exact min_le_right _ _
  have hη'quarter0 : 0 < η' / 4 := by positivity
  have hη'half0 : 0 < η' / 2 := by positivity
  have hden_pos : 0 < 1 - ρ := by linarith
  let γ : ℝ := min (1 / 2 : ℝ) (η' * (1 - ρ) / 16)
  have hγ0 : 0 < γ := by
    dsimp [γ]
    apply lt_min
    · norm_num
    · positivity
  have hγ1 : γ < 1 := by
    calc
      γ ≤ (1 / 2 : ℝ) := by
        dsimp [γ]
        exact min_le_left _ _
      _ < 1 := by norm_num
  have hγ_stab :
      2 * γ / (1 - ρ) ≤ η' / 4 := by
    have hγle : γ ≤ η' * (1 - ρ) / 16 := by
      dsimp [γ]
      exact min_le_right _ _
    exact two_mul_gamma_div_one_sub_le_quarter_of_le
      (η := η') (ρ := ρ) (γ := γ) (le_of_lt hη'0) hρ1 hγle
  rcases exists_degree_for_pow_bound
      (hρ := le_of_lt hρ0) (hρlt := hρ1) (hη := hη'quarter0) with
    ⟨dρ, hdρ⟩
  have hexp_lt : Real.exp (-γ) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  rcases exists_degree_for_pow_bound
      (hρ := by positivity) (hρlt := hexp_lt) (hη := hη'half0) with
    ⟨de, hde⟩
  let d : ℕ := dρ + de
  have hd_tail :
      ρ ^ (d + 1) ≤ η' / 4 := by
    have hρle1 : ρ ≤ 1 := le_of_lt hρ1
    have hdρ_nonneg : 0 ≤ ρ ^ dρ := by
      exact pow_nonneg (le_of_lt hρ0) _
    calc
      ρ ^ (d + 1)
        = ρ ^ dρ * ρ ^ (de + 1) := by
            dsimp [d]
            rw [pow_add]
            ring_nf
      _ ≤ ρ ^ dρ * 1 := by
            exact mul_le_mul_of_nonneg_left
              (by simpa only using (pow_le_one₀ (n := de + 1) (le_of_lt hρ0) hρle1))
              hdρ_nonneg
      _ = ρ ^ dρ := by ring
      _ ≤ η' / 4 := hdρ
  have hd_exp :
      Real.exp (-γ * d) ≤ η' / 2 := by
    calc
      Real.exp (-γ * d)
        = Real.exp ((d : ℝ) * (-γ)) := by
            congr 1
            ring
      _ = (Real.exp (-γ)) ^ d := by
            rw [Real.exp_nat_mul]
      _ = (Real.exp (-γ)) ^ dρ * (Real.exp (-γ)) ^ de := by
            dsimp [d]
            rw [pow_add]
      _ ≤ 1 * (Real.exp (-γ)) ^ de := by
            have hde_nonneg : 0 ≤ (Real.exp (-γ)) ^ de := by positivity
            exact mul_le_mul_of_nonneg_right
              (by simpa only using (pow_le_one₀ (n := dρ) (by positivity) (le_of_lt hexp_lt)))
              hde_nonneg
      _ = (Real.exp (-γ)) ^ de := by ring
      _ ≤ η' / 2 := hde
  let lam : ℝ := Real.sqrt (η' / 16)
  have hlam0 : 0 < lam := by
    dsimp [lam]
    positivity
  have hlam_sq :
      2 * lam ^ 2 + 2 * lam ^ 2 = η' / 4 := by
    dsimp [lam]
    have hnonneg : 0 ≤ η' / 16 := by positivity
    rw [Real.sq_sqrt hnonneg]
    ring
  let Craw : ℝ := (B / lam) * (((1 : ℝ) / 3) * d * (8 * Real.sqrt q) ^ d)
  let Cτ : ℝ := max 1 Craw
  have hCτ0 : 0 < Cτ := by
    dsimp [Cτ]
    positivity
  rcases exists_small_tau_of_rpow (a := (1 / 2 : ℝ)) (C := Cτ) (η := η' / 4)
      (by norm_num) hCτ0 hη'quarter0 with
    ⟨τ, hτ0, hτ1, hτbound⟩
  refine ⟨τ, d, hτ0, ?_⟩
  intro R _ h hh0 hh1 hmean hinf
  let W := longCodePaperRealChainEndpointWitness (q := q) (R := R) γ d h
  let F : (Fin W.n → ℝ) → ℝ := fun z => (Gaussian.distToUnitInterval (W.s z)) ^ 2
  let G : (Fin W.n → ℝ) → ℝ := fun z => mooExplicitZetaWitness lam (W.s z)
  let H : LongCodePoint q R → ℝ := fun x =>
    (Gaussian.distToUnitInterval
      (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) ^ 2
  let D : LongCodePoint q R → ℝ := fun x =>
    mooExplicitZetaWitness lam
      (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)
  have hzeta_inv :
      |Probability.avg D - gaussianMean W.n G| ≤ η' / 4 := by
    have hζW :=
      isMooUniformQaryPrimitiveWitnessForExplicitZeta_realChainEndpoint_wolff
        (q := q) (R := R) γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf
    have hbase := hζW lam hlam0 (B / lam) (hζc3fam lam hlam0)
    calc
      |Probability.avg D - gaussianMean W.n G|
        ≤ mooUniformQaryPaperTestError q d τ (B / lam) := hbase
      _ = Craw * τ ^ (1 / 2 : ℝ) := by
            unfold mooUniformQaryPaperTestError mooUniformQaryPaperScalarError Craw
            ring
      _ ≤ Cτ * τ ^ (1 / 2 : ℝ) := by
            have hCraw : Craw ≤ Cτ := le_max_right _ _
            gcongr
      _ ≤ η' / 4 := hτbound
  have hdisc_approx :
      |Probability.avg H - Probability.avg D| ≤ 2 * lam ^ 2 := by
    refine abs_avg_sub_le_of_pointwise_abs_sub_le H D ?_
    intro x
    simpa [H, D, abs_sub_comm] using
      hζapprox lam hlam0
        (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)
  have hgauss_approx :
      |gaussianMean W.n F - gaussianMean W.n G| ≤ 2 * lam ^ 2 := by
    simpa [F, G] using
      gaussianMean_zetaApprox_abs_sub_le W (by positivity) (hζmeas lam)
        (fun t => hζapprox lam hlam0 t)
  have hdisc_tail :
      Probability.avg H ≤ η' / 2 := by
    calc
      Probability.avg H
        ≤ Real.exp (-γ * d) := by
            simpa [H] using
              avg_distToUnitInterval_sq_smoothedLowDegreePart_le_noteExp
                (q := q) (R := R) γ d (le_of_lt hγ0) (le_of_lt hγ1) hh0 hh1
      _ ≤ η' / 2 := hd_exp
  have hsq_le :
      gaussianMean W.n F ≤ η' := by
    refine le_of_abs_sub_chain_two_errors
      (F := gaussianMean W.n F) (G := gaussianMean W.n G)
      (D := Probability.avg D) (H := Probability.avg H) (η := η') (e := 2 * lam ^ 2)
      hdisc_approx hzeta_inv ?_ hdisc_tail ?_
    · simpa [abs_sub_comm] using hgauss_approx
    · exact le_of_eq hlam_sq
  have hsqrt_le :
      Real.sqrt (gaussianMean W.n (fun x => (Gaussian.distToUnitInterval (W.s x)) ^ 2)) ≤ η0 := by
    have hsq_le' :
        gaussianMean W.n (fun x => (Gaussian.distToUnitInterval (W.s x)) ^ 2) ≤ η0 ^ 2 := by
      have hsq_leF :
          gaussianMean W.n (fun x => (Gaussian.distToUnitInterval (W.s x)) ^ 2) ≤ η' := by
        simpa [F] using hsq_le
      exact le_trans hsq_leF hη'_le_η0_sq
    exact (Real.sqrt_le_iff).2 ⟨le_of_lt hη0_pos, by simpa [pow_two] using hsq_le'⟩
  refine ⟨W.n, W.s, W.measurable, W.integrableClampDiff, W.integrableClampDiffSq, ?_, ?_, ?_, ?_⟩
  · have hstab_budget :
        ρ ^ (d + 1) + 2 * γ / (1 - ρ) ≤ η := by
      calc
        ρ ^ (d + 1) + 2 * γ / (1 - ρ)
          ≤ η' / 4 + η' / 4 := add_le_add hd_tail hγ_stab
        _ = η' / 2 := by ring
        _ ≤ η' := half_le_self (le_of_lt hη'0)
        _ ≤ η0 := hη'_le_η0
        _ ≤ η := hη0_le_η
    have hendpoint :=
      abs_longCodeInner_sub_endpointWitnessGaussianStability_le
        (q := q) (R := R) ρ γ d h (le_of_lt hρ0) hρ1
        (le_of_lt hγ0) (le_of_lt hγ1) hh0 hh1
    exact le_trans hendpoint hstab_budget
  · exact le_trans (gaussianMean_distToUnitInterval_le_sqrt_sq W)
      (le_trans hsqrt_le hη0_le_η)
  · have hsq_leF :
        gaussianMean W.n (fun x => (Gaussian.distToUnitInterval (W.s x)) ^ 2) ≤ η' := by
      simpa [F] using hsq_le
    exact le_trans hsq_leF (le_trans hη'_le_η0 hη0_le_η)
  · have hmean_eq : gaussianMean W.n W.s = 1 / q := by
      dsimp [W]
      change Gaussian.gaussianMean
        (longCodePaperRealChainEndpointWitness (q := q) (R := R) γ d h).n
        (longCodePaperRealChainEndpointWitness (q := q) (R := R) γ d h).s = 1 / q
      rw [gaussianMean_longCodePaperRealChainEndpointWitness_eq_longCodeMean
        (q := q) (R := R) γ d h, hmean]
    rw [hmean_eq]
    have : (0 : ℝ) ≤ η := le_of_lt hη
    simp [this]

end

end UniqueGames.ConstantRegime
