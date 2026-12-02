import UniqueGames.EldanMoshkovitz.Residual.Scaled

/-!
# The coefficient normalization in §6.3

Equation (22) of Eldan–Moshkovitz (ECCC TR20-093) writes the residual polynomial `h` in a
bounded-degree space and uses its Gaussian `L²` bound to make the Lipschitz constant depend only
on the degree. `UniqueGames.EldanMoshkovitz.Polynomial.Lipschitz` supplies the algebraic bound in
terms of `absCoeffSum`; this file proves the finite-dimensional comparison

```text
absCoeffSum h ≤ C_D ‖h‖_{L²(gaussianReal 0 1)}
```

for `natDegree h ≤ D` (`exists_absCoeffSum_le_of_natDegree_le`). The evaluation map from
coefficient vectors to Gaussian `L²` is injective, because a polynomial vanishing a.e. for the
Gaussian is continuous and the Gaussian charges every nonempty open set; an injective linear map
on a finite-dimensional space is antilipschitz, which gives the comparison.
-/

open scoped BigOperators ENNReal NNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Set Function WithLp

namespace UniqueGames.EldanMoshkovitz
open Gaussian

noncomputable section

local notation "μg" => (gaussianReal 0 1)

/-- The standard Gaussian has positive mass on every nonempty open set. -/

local instance : Measure.IsOpenPosMeasure μg :=
  (ProbabilityTheory.gaussianReal_absolutelyContinuous' (μ := 0)
    (v := (1 : ℝ≥0)) (by norm_num)).isOpenPosMeasure

/-- Every univariate polynomial is in Gaussian `L²`. -/

lemma memLp_two_eval_polynomial_gaussianReal (p : Polynomial ℝ) :
    MemLp (fun x : ℝ => p.eval x) 2 μg := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      have heval :
          (fun x : ℝ => (p + q).eval x) =
            (fun x : ℝ => p.eval x + q.eval x) := by
        funext x
        simp
      rw [heval]
      exact hp.add hq
  | monomial n a =>
      have hmeas : AEStronglyMeasurable
          (fun x : ℝ => ((Polynomial.monomial n) a).eval x) μg := by
        exact (Polynomial.continuous ((Polynomial.monomial n) a)).aestronglyMeasurable
      apply (memLp_two_iff_integrable_sq hmeas).2
      have hpow := integrable_even_pow_gaussianReal n
      have hsq :
          (fun x : ℝ => (((Polynomial.monomial n) a).eval x) ^ 2) =
            (fun x : ℝ => (a ^ 2) * x ^ (2 * n)) := by
        funext x
        rw [Polynomial.eval_monomial]
        rw [mul_pow, ← pow_mul]
        simp [Nat.mul_comm]
      rw [hsq]
      exact hpow.const_mul (a ^ 2)

/-- The `L²(gaussianReal 0 1)` class of the evaluation function `x ↦ p.eval x`. -/

noncomputable def polynomialGaussianL2 (p : Polynomial ℝ) : Lp ℝ 2 μg :=
  (memLp_two_eval_polynomial_gaussianReal p).toLp (fun x => p.eval x)

/-- `polynomialGaussianL2` as a linear map from polynomials to Gaussian `L²`. -/
noncomputable def polynomialGaussianL2Linear : Polynomial ℝ →ₗ[ℝ] Lp ℝ 2 μg where
  toFun := polynomialGaussianL2
  map_add' := by
    intro p q
    unfold polynomialGaussianL2
    have h := MemLp.toLp_add
      (memLp_two_eval_polynomial_gaussianReal p)
      (memLp_two_eval_polynomial_gaussianReal q)
    calc
      MemLp.toLp (fun x => (p + q).eval x)
          (memLp_two_eval_polynomial_gaussianReal (p + q)) =
          MemLp.toLp ((fun x => p.eval x) + (fun x => q.eval x))
            ((memLp_two_eval_polynomial_gaussianReal p).add
              (memLp_two_eval_polynomial_gaussianReal q)) := by
        apply (MemLp.toLp_eq_toLp_iff _ _).2
        filter_upwards [] with x
        simp
      _ = _ := h
  map_smul' := by
    intro c p
    unfold polynomialGaussianL2
    have h := MemLp.toLp_const_smul c
      (memLp_two_eval_polynomial_gaussianReal p)
    calc
      MemLp.toLp (fun x => (c • p).eval x)
          (memLp_two_eval_polynomial_gaussianReal (c • p)) =
          MemLp.toLp (c • (fun x => p.eval x))
            ((memLp_two_eval_polynomial_gaussianReal p).const_smul c) := by
        apply (MemLp.toLp_eq_toLp_iff _ _).2
        filter_upwards [] with x
        simp [smul_eq_mul]
      _ = _ := h

/-- The polynomial `∑_{i ≤ D} v i X^i` with coefficient vector `v`, as a linear map. -/

noncomputable def polynomialOfCoefficients (D : ℕ) :
    (Fin (D + 1) → ℝ) →ₗ[ℝ] Polynomial ℝ :=
  (Polynomial.degreeLT ℝ (D + 1)).subtype.comp
    (Polynomial.degreeLTEquiv ℝ (D + 1)).symm.toLinearMap

/-- The Gaussian `L²` class of the polynomial with coefficient vector `v`; it is injective
(`coefficientEvaluationMap_injective`). -/
noncomputable def coefficientEvaluationMap (D : ℕ) :
    (Fin (D + 1) → ℝ) →ₗ[ℝ] Lp ℝ 2 μg :=
  polynomialGaussianL2Linear.comp (polynomialOfCoefficients D)

lemma polynomialOfCoefficients_coeff (D : ℕ) (v : Fin (D + 1) → ℝ) (i : Fin (D + 1)) :
    (polynomialOfCoefficients D v).coeff (i : ℕ) = v i := by
  change
    (↑((Polynomial.degreeLTEquiv ℝ (D + 1)).symm v) : Polynomial ℝ).coeff
      (i : ℕ) = v i
  exact congrFun ((Polynomial.degreeLTEquiv ℝ (D + 1)).apply_symm_apply v) i

lemma polynomialOfCoefficients_natDegree_le (D : ℕ) (v : Fin (D + 1) → ℝ) :
    (polynomialOfCoefficients D v).natDegree ≤ D := by
  by_cases hp : polynomialOfCoefficients D v = 0
  · simp [hp]
  · have hdeg : (polynomialOfCoefficients D v).degree < (D + 1 : WithBot ℕ) :=
      Polynomial.mem_degreeLT.mp
        ((Polynomial.degreeLTEquiv ℝ (D + 1)).symm v).property
    have hlt : (polynomialOfCoefficients D v).natDegree < D + 1 :=
      (Polynomial.natDegree_lt_iff_degree_lt hp).mpr hdeg
    omega

lemma polynomialOfCoefficients_injective (D : ℕ) :
    Function.Injective (polynomialOfCoefficients D) := by
  intro v w h
  apply (Polynomial.degreeLTEquiv ℝ (D + 1)).symm.injective
  apply Subtype.ext
  exact h

lemma absCoeffSum_polynomialOfCoefficients_le (D : ℕ) (v : Fin (D + 1) → ℝ) :
    absCoeffSum (polynomialOfCoefficients D v) ≤ ∑ i : Fin (D + 1), |v i| := by
  rw [absCoeffSum]
  have hdeg := polynomialOfCoefficients_natDegree_le D v
  have hsubset : Finset.range ((polynomialOfCoefficients D v).natDegree + 1) ⊆
      Finset.range (D + 1) := by
    exact (Finset.range_subset_range).2 (by omega)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsubset ?_).trans ?_
  · intro i hi hnot
    exact abs_nonneg _
  · have hsum := Finset.sum_fin_eq_sum_range (fun i : Fin (D + 1) => |v i|)
    rw [hsum]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i hi
    rw [dite_eq_left (Finset.mem_range.1 hi)]
    rw [← polynomialOfCoefficients_coeff D v ⟨i, Finset.mem_range.1 hi⟩]

lemma coefficient_l1_le_card_mul_norm (D : ℕ) (v : Fin (D + 1) → ℝ) :
    (∑ i : Fin (D + 1), |v i|) ≤ (D + 1 : ℝ) * ‖v‖ := by
  calc
    (∑ i : Fin (D + 1), |v i|) ≤ ∑ i : Fin (D + 1), ‖v‖ := by
      apply Finset.sum_le_sum
      intro i hi
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm v i)
    _ = (D + 1 : ℝ) * ‖v‖ := by
      simp [Finset.sum_const, nsmul_eq_mul]

lemma coefficientEvaluationMap_injective (D : ℕ) :
    Function.Injective (coefficientEvaluationMap D) := by
  intro v w h
  have h' :
      polynomialGaussianL2 (polynomialOfCoefficients D v) =
        polynomialGaussianL2 (polynomialOfCoefficients D w) := by
    exact h
  unfold polynomialGaussianL2 at h'
  have hfun :
      (fun x : ℝ => (polynomialOfCoefficients D v).eval x) =
        (fun x : ℝ => (polynomialOfCoefficients D w).eval x) :=
    Measure.eq_of_ae_eq
      ((MemLp.toLp_eq_toLp_iff
        (memLp_two_eval_polynomial_gaussianReal (polynomialOfCoefficients D v))
        (memLp_two_eval_polynomial_gaussianReal (polynomialOfCoefficients D w))).1 h')
      (Polynomial.continuous (polynomialOfCoefficients D v))
      (Polynomial.continuous (polynomialOfCoefficients D w))
  have hp :
      polynomialOfCoefficients D v = polynomialOfCoefficients D w :=
    Polynomial.funext (fun x => congrFun hfun x)
  exact polynomialOfCoefficients_injective D hp

/-- For each degree bound `D` there is `C > 0` with `absCoeffSum p ≤ C ‖p‖_{L²(γ)}` for every
polynomial `p` of degree at most `D`. This is the comparison used in equation (24). -/

theorem exists_absCoeffSum_le_of_natDegree_le (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : Polynomial ℝ), p.natDegree ≤ D →
        absCoeffSum p ≤ C * ‖polynomialGaussianL2 p‖ := by
  obtain ⟨K, hKpos, hK⟩ :=
    LinearMap.exists_antilipschitzWith (coefficientEvaluationMap D)
      ((LinearMap.ker_eq_bot).2 (coefficientEvaluationMap_injective D))
  refine ⟨(D + 1 : ℝ) * (K : ℝ), by positivity, ?_⟩
  intro p hpD
  have hp_mem : p ∈ Polynomial.degreeLT ℝ (D + 1) := by
    rw [Polynomial.mem_degreeLT]
    by_cases hp0 : p = 0
    · simp [hp0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hp0).mp (by omega)
  let v : Fin (D + 1) → ℝ :=
    Polynomial.degreeLTEquiv ℝ (D + 1) ⟨p, hp_mem⟩
  have hp_repr : polynomialOfCoefficients D v = p := by
    change (↑((Polynomial.degreeLTEquiv ℝ (D + 1)).symm v) : Polynomial ℝ) = p
    have hv : (Polynomial.degreeLTEquiv ℝ (D + 1)).symm v = ⟨p, hp_mem⟩ :=
      (Polynomial.degreeLTEquiv ℝ (D + 1)).symm_apply_apply ⟨p, hp_mem⟩
    exact congrArg Subtype.val hv
  have hcoeff : absCoeffSum p ≤ ∑ i : Fin (D + 1), |v i| := by
    rw [← hp_repr]
    exact absCoeffSum_polynomialOfCoefficients_le D v
  have hnorm : ‖v‖ ≤ (K : ℝ) * ‖coefficientEvaluationMap D v‖ :=
    hK.le_mul_norm (by simp) v
  calc
    absCoeffSum p ≤ ∑ i : Fin (D + 1), |v i| := hcoeff
    _ ≤ (D + 1 : ℝ) * ‖v‖ := coefficient_l1_le_card_mul_norm D v
    _ ≤ (D + 1 : ℝ) * ((K : ℝ) * ‖coefficientEvaluationMap D v‖) := by
      gcongr
    _ = ((D + 1 : ℝ) * (K : ℝ)) * ‖polynomialGaussianL2 p‖ := by
      have hmap : coefficientEvaluationMap D v =
          polynomialGaussianL2 (polynomialOfCoefficients D v) := by
        rfl
      rw [hmap, hp_repr]
      ring

/-- The moment `E (1 + |X|)^a` of the standard Gaussian is monotone in `a`. -/

lemma oneAddAbsMoment_mono {a b : ℕ} (hab : a ≤ b) :
    oneAddAbsMoment a ≤ oneAddAbsMoment b := by
  unfold oneAddAbsMoment
  refine integral_mono_of_nonneg ?_ (gaussianReal_integrable_pow_one_add_abs b) ?_
  · filter_upwards [] with x
    positivity
  · filter_upwards [] with x
    have hbase : (1 : ℝ) ≤ 1 + |x| := by
      linarith [abs_nonneg x]
    exact pow_le_pow_right₀ hbase hab

/-- For each degree bound `D`, the explicit constant `residualConst p` of the §6.3 residual
estimate is at most `C ‖p‖²_{L²(γ)}` for every polynomial `p` of degree at most `D`. -/

lemma residualConst_le_of_natDegree_le (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Polynomial ℝ, p.natDegree ≤ D →
      residualConst p ≤ C * ‖polynomialGaussianL2 p‖ ^ 2 := by
  obtain ⟨A, hApos, hA⟩ := exists_absCoeffSum_le_of_natDegree_le D
  let B : ℝ :=
    1 + 2 * (A * (D : ℝ)) ^ 2 * 2 ^ (2 * (D + 3)) *
      (1 + 6 ^ (D + 3) * oneAddAbsMoment (2 * (D + 3)))
  have hMomD : 0 ≤ oneAddAbsMoment (2 * (D + 3)) :=
    oneAddAbsMoment_nonneg _
  have hInnerD : 0 ≤ 1 + 6 ^ (D + 3) * oneAddAbsMoment (2 * (D + 3)) := by
    positivity
  have hRD : 0 ≤ 2 * (A * (D : ℝ)) ^ 2 * 2 ^ (2 * (D + 3)) *
      (1 + 6 ^ (D + 3) * oneAddAbsMoment (2 * (D + 3))) := by
    positivity
  have hBpos : 0 < B := by
    dsimp [B]
    linarith
  refine ⟨B, hBpos, ?_⟩
  intro p hp
  have habs := hA p hp
  have hdeg : (p.natDegree : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast hp
  have hnorm : 0 ≤ ‖polynomialGaussianL2 p‖ := norm_nonneg _
  have hmul :
      absCoeffSum p * (p.natDegree : ℝ) ≤
        (A * (D : ℝ)) * ‖polynomialGaussianL2 p‖ := by
    calc
      absCoeffSum p * (p.natDegree : ℝ) ≤
          (A * ‖polynomialGaussianL2 p‖) * (D : ℝ) :=
        mul_le_mul habs hdeg (Nat.cast_nonneg _) (by positivity)
      _ = (A * (D : ℝ)) * ‖polynomialGaussianL2 p‖ := by ring
  have hsqprod :
      (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 ≤
        ((A * (D : ℝ)) * ‖polynomialGaussianL2 p‖) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (absCoeffSum_nonneg p) (Nat.cast_nonneg _)) hmul 2
  have hdeg3 : p.natDegree + 3 ≤ D + 3 := by omega
  have hpow2 :
      (2 : ℝ) ^ (2 * (p.natDegree + 3)) ≤ 2 ^ (2 * (D + 3)) := by
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow6 :
      (6 : ℝ) ^ (p.natDegree + 3) ≤ 6 ^ (D + 3) := by
    exact pow_le_pow_right₀ (by norm_num) hdeg3
  have hmoment :
      oneAddAbsMoment (2 * (p.natDegree + 3)) ≤
        oneAddAbsMoment (2 * (D + 3)) :=
    oneAddAbsMoment_mono (by omega)
  have hprodMoment :
      6 ^ (p.natDegree + 3) * oneAddAbsMoment (2 * (p.natDegree + 3)) ≤
        6 ^ (D + 3) * oneAddAbsMoment (2 * (D + 3)) :=
    mul_le_mul hpow6 hmoment (oneAddAbsMoment_nonneg _) (by positivity)
  have hInner :
      1 + 6 ^ (p.natDegree + 3) * oneAddAbsMoment (2 * (p.natDegree + 3)) ≤
        1 + 6 ^ (D + 3) * oneAddAbsMoment (2 * (D + 3)) := by
    simpa [add_comm] using (add_le_add_left hprodMoment 1)
  have hMomP : 0 ≤ oneAddAbsMoment (2 * (p.natDegree + 3)) :=
    oneAddAbsMoment_nonneg _
  have hInnerP :
      0 ≤ 1 + 6 ^ (p.natDegree + 3) * oneAddAbsMoment (2 * (p.natDegree + 3)) := by
    positivity
  have hfirst :
      (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
          2 ^ (2 * (p.natDegree + 3)) ≤
        ((A * (D : ℝ)) * ‖polynomialGaussianL2 p‖) ^ 2 *
          2 ^ (2 * (D + 3)) :=
    mul_le_mul hsqprod hpow2 (by positivity) (by positivity)
  have hfirstR :
      0 ≤ ((A * (D : ℝ)) * ‖polynomialGaussianL2 p‖) ^ 2 *
          2 ^ (2 * (D + 3)) := by
    positivity
  have hsecond :
      ((absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
          2 ^ (2 * (p.natDegree + 3))) *
          (1 + 6 ^ (p.natDegree + 3) *
            oneAddAbsMoment (2 * (p.natDegree + 3))) ≤
        (((A * (D : ℝ)) * ‖polynomialGaussianL2 p‖) ^ 2 *
          2 ^ (2 * (D + 3))) *
          (1 + 6 ^ (D + 3) * oneAddAbsMoment (2 * (D + 3))) :=
    mul_le_mul hfirst hInner hInnerP hfirstR
  have hprod :
      2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
          2 ^ (2 * (p.natDegree + 3)) *
          (1 + 6 ^ (p.natDegree + 3) *
            oneAddAbsMoment (2 * (p.natDegree + 3))) ≤
        2 * ((A * (D : ℝ)) * ‖polynomialGaussianL2 p‖) ^ 2 *
          2 ^ (2 * (D + 3)) *
          (1 + 6 ^ (D + 3) * oneAddAbsMoment (2 * (D + 3))) := by
    calc
      2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
            2 ^ (2 * (p.natDegree + 3)) *
            (1 + 6 ^ (p.natDegree + 3) *
              oneAddAbsMoment (2 * (p.natDegree + 3))) =
          2 * (((absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
            2 ^ (2 * (p.natDegree + 3))) *
            (1 + 6 ^ (p.natDegree + 3) *
              oneAddAbsMoment (2 * (p.natDegree + 3)))) := by ring
      _ ≤ 2 * ((((A * (D : ℝ)) * ‖polynomialGaussianL2 p‖) ^ 2 *
            2 ^ (2 * (D + 3))) *
            (1 + 6 ^ (D + 3) * oneAddAbsMoment (2 * (D + 3)))) := by
        exact mul_le_mul_of_nonneg_left hsecond (by norm_num)
      _ = 2 * ((A * (D : ℝ)) * ‖polynomialGaussianL2 p‖) ^ 2 *
            2 ^ (2 * (D + 3)) *
            (1 + 6 ^ (D + 3) * oneAddAbsMoment (2 * (D + 3))) := by ring
  calc
    residualConst p ≤
        2 * ((A * (D : ℝ)) * ‖polynomialGaussianL2 p‖) ^ 2 *
          2 ^ (2 * (D + 3)) *
          (1 + 6 ^ (D + 3) * oneAddAbsMoment (2 * (D + 3))) := by
      rw [residualConst]
      exact hprod
    _ = (B - 1) * ‖polynomialGaussianL2 p‖ ^ 2 := by
      dsimp [B]
      ring
    _ ≤ B * ‖polynomialGaussianL2 p‖ ^ 2 := by
      have hnormsq : 0 ≤ ‖polynomialGaussianL2 p‖ ^ 2 := sq_nonneg _
      exact mul_le_mul_of_nonneg_right (by linarith) hnormsq

/-- The residual estimate with a constant depending only on the degree bound `D`: the mean square
difference between `p` evaluated at the normalized and at the radial argument, under
`residualLaw N`, is at most `C ‖p‖²_{L²(γ)} (θ⁴ + 1 / (N + 2)²)`, for `θ² ≤ 1` and
`N ≥ 4 (deg p + 3) + 1`. -/

theorem exists_integral_sq_eval_radial_argument_sub_le_of_natDegree_le (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : Polynomial ℝ), p.natDegree ≤ D →
        ∀ {N : ℕ}, 4 * (p.natDegree + 3) + 1 ≤ N →
          ∀ {θ : ℝ}, θ ^ 2 ≤ 1 →
            ∫ z : ℝ × (Fin N → ℝ),
                (p.eval (Real.sqrt (1 - θ ^ 2) * z.1 /
                      Real.sqrt ((z.1 ^ 2 + gammaNorm z.2 ^ 2) / ((N : ℝ) + 2))) -
                    p.eval (radialArg z)) ^ 2 ∂(residualLaw N)
              ≤ C * ‖polynomialGaussianL2 p‖ ^ 2 *
                (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) := by
  obtain ⟨C, hCpos, hC⟩ := residualConst_le_of_natDegree_le D
  refine ⟨C, hCpos, ?_⟩
  intro p hp N hN θ hθ
  have hNpos : 0 < N := by omega
  have hfactor : (0 : ℝ) ≤ θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2 := by
    positivity
  have hres := integral_sq_eval_radial_argument_sub_le p hN hθ
  have hconst := hC p hp
  calc
    ∫ z : ℝ × (Fin N → ℝ),
          (p.eval (Real.sqrt (1 - θ ^ 2) * z.1 /
                Real.sqrt ((z.1 ^ 2 + gammaNorm z.2 ^ 2) / ((N : ℝ) + 2))) -
              p.eval (radialArg z)) ^ 2 ∂(residualLaw N)
        ≤ residualConst p * (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) := hres
    _ ≤ (C * ‖polynomialGaussianL2 p‖ ^ 2) *
          (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) :=
      mul_le_mul_of_nonneg_right hconst hfactor
    _ = C * ‖polynomialGaussianL2 p‖ ^ 2 *
          (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) := by ring

end

end UniqueGames.EldanMoshkovitz
