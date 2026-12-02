import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Probability.Independence.Integration
import Boolean.Polynomial.InfluenceBounds
import Gaussian.NoiseStability.BooleanBridge
import Gaussian.Borell.HalfspaceIndicator
import Gaussian.OU.ViaNoiseOp
import Gaussian.Borell.CrossingCore
import ForMathlib.Analysis.ContDiffIndexCompat

/-!
# The Lindeberg single-swap bound for multilinear polynomials

A multilinear polynomial split along coordinate `k` is `A + B · x_k` (`polySplitA`,
`polySplitB`). Replacing `x_k` by another variable `Y`, where both have mean 0 and variance 1
and are independent of `(A, B)`, changes `E ψ(p)` by at most `M/6 · E[|B|³ (|x_k|³ + |Y|³)]`
when `|ψ'''| ≤ M`: the second-order Taylor polynomials have equal integrals and only the
remainders survive (`singleSwap_bound_affine`, `singleSwap_bound_poly`).
-/

open Finset

namespace Boolean

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

namespace Lindeberg

/-- `(a : WithTop ℕ∞) ≤ b` for natural numbers `a ≤ b`. -/
lemma withTopNatInf_le_of_nat_le {a b : ℕ} (hab : a ≤ b) :
    (a : WithTop ℕ∞) ≤ (b : WithTop ℕ∞) := by
  simpa using ForMathlib.Compat.withTopNatInf_le_of_nat_le (a := a) (b := b) hab

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-! ## Splitting a multilinear polynomial along one coordinate -/

/-- The `A` part of a multilinear polynomial split along coordinate `k`: the monomials not
containing `k`. -/
noncomputable def polySplitA {n : ℕ} (p : MultilinearPoly n) (k : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), (if k ∈ S then 0 else p.coeff S) * ∏ i ∈ S, x i

/-- The `B` part of a multilinear polynomial split along coordinate `k`:
monomials containing `k`, with `k` removed from the product. -/
noncomputable def polySplitB {n : ℕ} (p : MultilinearPoly n) (k : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), (if k ∈ S then p.coeff S else 0) * ∏ i ∈ S.erase k, x i

lemma polySplit_eval {n : ℕ} (p : MultilinearPoly n) (k : Fin n) (x : Fin n → ℝ) :
    p.eval x = polySplitA p k x + x k * polySplitB p k x := by
  classical
  unfold MultilinearPoly.eval polySplitA polySplitB
  -- Termwise split on whether `k ∈ S`.
  have :
      (∑ S : Finset (Fin n), p.coeff S * ∏ i ∈ S, x i) =
        (∑ S : Finset (Fin n), (if k ∈ S then 0 else p.coeff S) * ∏ i ∈ S, x i) +
          x k * (∑ S : Finset (Fin n), (if k ∈ S then p.coeff S else 0) * ∏ i ∈ S.erase k, x i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro S _
    by_cases hkS : k ∈ S
    · have hknot : k ∉ S.erase k := Finset.notMem_erase k S
      have hins : insert k (S.erase k) = S := Finset.insert_erase hkS
      have hprod : (∏ i ∈ S, x i) = x k * ∏ i ∈ S.erase k, x i := by
        calc
          (∏ i ∈ S, x i) = ∏ i ∈ insert k (S.erase k), x i := by rw [hins]
          _ = x k * ∏ i ∈ S.erase k, x i := by rw [Finset.prod_insert hknot]
      simp only [hkS, ↓reduceIte, zero_mul, hprod]
      ring
    · have herase : S.erase k = S := Finset.erase_eq_self.mpr hkS
      simp [hkS]
  simp only [this]

lemma polySplitA_congr_of_eq_off {n : ℕ} (p : MultilinearPoly n) (k : Fin n)
    {x y : Fin n → ℝ} (hxy : ∀ i, i ≠ k → x i = y i) :
    polySplitA p k x = polySplitA p k y := by
  classical
  unfold polySplitA
  refine Finset.sum_congr rfl ?_
  intro S _
  by_cases hkS : k ∈ S
  · simp [hkS]
  · have hprod : (∏ i ∈ S, x i) = ∏ i ∈ S, y i := by
      refine Finset.prod_congr rfl ?_
      intro i hi
      have hik : i ≠ k := by
        intro hik; subst hik; exact hkS hi
      simp [hxy i hik]
    simp [hkS, hprod]

lemma polySplitB_congr_of_eq_off {n : ℕ} (p : MultilinearPoly n) (k : Fin n)
    {x y : Fin n → ℝ} (hxy : ∀ i, i ≠ k → x i = y i) :
    polySplitB p k x = polySplitB p k y := by
  classical
  unfold polySplitB
  refine Finset.sum_congr rfl ?_
  intro S _
  by_cases hkS : k ∈ S
  · have hprod : (∏ i ∈ S.erase k, x i) = ∏ i ∈ S.erase k, y i := by
      refine Finset.prod_congr rfl ?_
      intro i hi
      have hik : i ≠ k := fun h => (Finset.notMem_erase k S) (h ▸ hi)
      simp [hxy i hik]
    simp [hkS, hprod]
  · simp [hkS]

/-! ## Taylor remainder (order 2) for the single-swap increment -/

private lemma affine_contDiff (a b : ℝ) : ContDiff ℝ 3 (fun t : ℝ => a + b * t) := by
  -- affine is smooth
  simpa [mul_assoc, add_comm, add_left_comm, add_assoc] using
    (contDiff_const.add (contDiff_const.mul contDiff_id))

/-- Second-order Taylor remainder bound for an affine composition `u ↦ ψ(a + b*u)`, for u ≥ 0. -/
private lemma abs_taylor2_affine_comp_le_of_nonneg
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ x, |iteratedDeriv 3 ψ x| ≤ M)
    (a b u : ℝ) (hu : 0 ≤ u) :
    |ψ (a + b * u) -
        (ψ a + (deriv ψ a) * (b * u) + (iteratedDeriv 2 ψ a) * (b ^ 2 * u ^ 2) / 2)|
      ≤ M * (|b| ^ 3 * |u| ^ 3) / 6 := by
  classical
  by_cases hu0 : u = 0
  · subst hu0
    simp
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    let f : ℝ → ℝ := fun t => ψ (a + b * t)
    have hf : ContDiffOn ℝ 3 f (Set.Icc (0 : ℝ) u) := by
      have : ContDiff ℝ 3 f := by
        change ContDiff ℝ 3 (ψ ∘ fun t : ℝ => a + b * t)
        exact hψ.comp (affine_contDiff (a := a) (b := b))
      exact this.contDiffOn
    have hf_uIcc : ContDiffOn ℝ 3 f (Set.uIcc (0 : ℝ) u) := by
      simpa [Set.uIcc_of_le hu] using hf
    obtain ⟨t, ht, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) (x₀ := (0 : ℝ)) (x := u) (Ne.symm hu0) hf_uIcc
    have hUnique : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) u) := uniqueDiffOn_Icc hu_pos
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) u := ⟨le_rfl, hu⟩
    have hfContDiff : ContDiff ℝ 3 f := hψ.comp (affine_contDiff (a := a) (b := b))
    have h1within :
        iteratedDerivWithin 1 f (Set.Icc (0 : ℝ) u) 0 = iteratedDeriv 1 f 0 := by
      simpa using iteratedDerivWithin_eq_iteratedDeriv (n := 1) (f := f)
        (s := Set.Icc (0 : ℝ) u) hUnique
          ((hfContDiff.of_le (withTopNatInf_le_of_nat_le (a := 1) (b := 3) (by omega))).contDiffAt) h0mem
    have h2within :
        iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) u) 0 = iteratedDeriv 2 f 0 := by
      simpa using iteratedDerivWithin_eq_iteratedDeriv (n := 2) (f := f)
        (s := Set.Icc (0 : ℝ) u) hUnique
          ((hfContDiff.of_le (withTopNatInf_le_of_nat_le (a := 2) (b := 3) (by omega))).contDiffAt) h0mem
    have hTaylor :
        taylorWithinEval f 2 (Set.Icc (0 : ℝ) u) 0 u =
          f 0 + (deriv f 0) * u + (iteratedDeriv 2 f 0) * (u ^ 2) / 2 := by
      simp only [taylorWithinEval_succ, taylor_within_zero_eval, h1within, h2within,
        iteratedDeriv_one, pow_two, smul_eq_mul]
      ring
    have hfac : Nat.factorial 3 = 6 := by decide
    have hrem' :
        f u - (f 0 + (deriv f 0) * u + (iteratedDeriv 2 f 0) * (u ^ 2) / 2) =
          iteratedDeriv 3 f t * (u - 0) ^ 3 / 6 := by
      rw [← hTaylor]
      simpa [Set.uIcc_of_le hu, hfac] using hrem
    -- Bound the third derivative using the `ψ'''` bound.
    have hiter3 :
        |iteratedDeriv 3 f t| ≤ |b| ^ 3 * M := by
      -- Use `iteratedDeriv_comp_const_mul` + shift invariance.
      have hg : ContDiff ℝ 3 (fun x : ℝ => ψ (a + x)) := by
        change ContDiff ℝ 3 (ψ ∘ fun x : ℝ => a + x)
        exact hψ.comp (contDiff_const.add contDiff_id)
      have hcomp :
          iteratedDeriv 3 f = fun s => b ^ 3 * iteratedDeriv 3 (fun x : ℝ => ψ (a + x)) (b * s) := by
        simpa [f, mul_assoc] using iteratedDeriv_comp_const_mul (n := 3)
          (f := fun x : ℝ => ψ (a + x)) (h := hg) b
      have hshift :
          iteratedDeriv 3 (fun x : ℝ => ψ (a + x)) = fun x => iteratedDeriv 3 ψ (a + x) := by
        simpa [add_assoc] using (iteratedDeriv_comp_const_add (n := 3) (f := ψ) a)
      have : |iteratedDeriv 3 f t| = |b ^ 3 * iteratedDeriv 3 ψ (a + b * t)| := by
        simp [hcomp, hshift]
      rw [this, abs_mul]
      have hb3 : |b ^ 3| = |b| ^ 3 := by simp [abs_pow]
      rw [hb3]
      have : |iteratedDeriv 3 ψ (a + b * t)| ≤ M := hM (a + b * t)
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have habs :
        |f u - (f 0 + deriv f 0 * u + iteratedDeriv 2 f 0 * (u ^ 2) / 2)|
          ≤ M * (|b| ^ 3 * |u| ^ 3) / 6 := by
      rw [hrem', abs_div, abs_mul]
      have hu' : |(u - 0) ^ 3| = |u| ^ 3 := by simp
      have hbound : |iteratedDeriv 3 f t| * |(u - 0) ^ 3| / 6 ≤ (|b| ^ 3 * M) * |u| ^ 3 / 6 := by
        have h1 : |iteratedDeriv 3 f t| * |(u - 0) ^ 3| ≤ (|b| ^ 3 * M) * |u| ^ 3 := by
          calc |iteratedDeriv 3 f t| * |(u - 0) ^ 3|
              _ ≤ (|b| ^ 3 * M) * |(u - 0) ^ 3| := by
                  apply mul_le_mul_of_nonneg_right hiter3
                  positivity
              _ = (|b| ^ 3 * M) * |u| ^ 3 := by rw [hu']
        exact div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 6)
      have hrhs : (|b| ^ 3 * M) * |u| ^ 3 / 6 = M * (|b| ^ 3 * |u| ^ 3) / 6 := by ring
      linarith
    -- Compute the first and second derivatives at 0 in closed form.
    have hderiv : deriv f 0 = deriv ψ a * b := by
      -- chain rule: `f(t) = ψ(a + b*t)`
      have h_aff : HasDerivAt (fun t : ℝ => a + b * t) b 0 := by
        simpa using (hasDerivAt_const_mul b (x := (0 : ℝ))).const_add a
      have hψd : HasDerivAt ψ (deriv ψ (a + b * 0)) (a + b * 0) := by
        have : DifferentiableAt ℝ ψ (a + b * 0) :=
          (hψ.differentiable (by decide)).differentiableAt
        exact this.hasDerivAt
      have hf' : HasDerivAt f ((deriv ψ (a + b * 0)) * b) 0 := by
        change HasDerivAt (ψ ∘ fun t : ℝ => a + b * t)
          ((deriv ψ (a + b * 0)) * b) 0
        exact HasDerivAt.comp (h := fun t : ℝ => a + b * t) (h₂ := ψ) 0 hψd h_aff
      simpa using hf'.deriv
    have hiter2 : iteratedDeriv 2 f 0 = iteratedDeriv 2 ψ a * b ^ 2 := by
      -- Use iterated derivative composition formulas.
      have hg : ContDiff ℝ 2 (fun x : ℝ => ψ (a + x)) := by
        have hshift : ContDiff ℝ 2 (fun x : ℝ => a + x) :=
          contDiff_const.add contDiff_id
        have hψ₂ := hψ.of_le (withTopNatInf_le_of_nat_le (a := 2) (b := 3) (by omega))
        exact hψ₂.comp hshift
      have hcomp :
          iteratedDeriv 2 f = fun s => b ^ 2 * iteratedDeriv 2 (fun x : ℝ => ψ (a + x)) (b * s) := by
        simpa [f, mul_assoc] using iteratedDeriv_comp_const_mul (n := 2)
          (f := fun x : ℝ => ψ (a + x)) (h := hg) b
      have hshift :
          iteratedDeriv 2 (fun x : ℝ => ψ (a + x)) = fun x => iteratedDeriv 2 ψ (a + x) := by
        simpa [add_assoc] using (iteratedDeriv_comp_const_add (n := 2) (f := ψ) a)
      simp only [hcomp, hshift, mul_zero, add_zero]
      ring
    simpa [f, hderiv, hiter2, mul_assoc, mul_left_comm, mul_comm, pow_two] using habs

/-- Second-order Taylor remainder bound for an affine composition `u ↦ ψ(a + b*u)`. -/
lemma abs_taylor2_affine_comp_le
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ x, |iteratedDeriv 3 ψ x| ≤ M)
    (a b u : ℝ) :
    |ψ (a + b * u) -
        (ψ a + (deriv ψ a) * (b * u) + (iteratedDeriv 2 ψ a) * (b ^ 2 * u ^ 2) / 2)|
      ≤ M * (|b| ^ 3 * |u| ^ 3) / 6 := by
  by_cases hu : 0 ≤ u
  · exact abs_taylor2_affine_comp_le_of_nonneg hψ M hM a b u hu
  · -- `u < 0`: apply the nonnegative case to `-u` with slope `-b`.
    have hu' : 0 ≤ -u := by linarith
    have := abs_taylor2_affine_comp_le_of_nonneg hψ M hM a (-b) (-u) hu'
    simpa [mul_assoc, mul_left_comm, mul_comm, pow_two] using this

/-! ## Measurability of derivative compositions -/

/-- Continuity of the derivative of a smooth function. -/
lemma continuous_deriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (deriv f) := by
  have h1 : (1 : WithTop ℕ∞) ≤ (2 : WithTop ℕ∞) :=
    withTopNatInf_le_of_nat_le (a := 1) (b := 2) (by omega)
  exact hf.continuous_deriv h1

/-- The derivative of a `C²` function is a.e. strongly measurable for any measure. -/
lemma aestronglyMeasurable_deriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (μ : Measure ℝ) : AEStronglyMeasurable (deriv f) μ :=
  (continuous_deriv_of_contDiff hf).aestronglyMeasurable

/-- `deriv f ∘ g` is a.e. strongly measurable when `f` is `C²` and `g` is a.e. strongly
measurable. -/
lemma aestronglyMeasurable_deriv_comp {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {Ω : Type*} [MeasurableSpace Ω] {g : Ω → ℝ} {μ : Measure Ω}
    (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun ω => deriv f (g ω)) μ :=
  (continuous_deriv_of_contDiff hf).comp_aestronglyMeasurable hg

/-- Continuity of the second iterated derivative of a smooth function. -/
lemma continuous_iteratedDeriv2_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    Continuous (iteratedDeriv 2 f) :=
  hf.continuous_iteratedDeriv 2 (withTopNatInf_le_of_nat_le (a := 2) (b := 3) (by omega))

/-- The second iterated derivative of a `C³` function is a.e. strongly measurable. -/
lemma aestronglyMeasurable_iteratedDeriv2_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (μ : Measure ℝ) : AEStronglyMeasurable (iteratedDeriv 2 f) μ :=
  (continuous_iteratedDeriv2_of_contDiff hf).aestronglyMeasurable

/-- `iteratedDeriv 2 f ∘ g` is a.e. strongly measurable when `f` is `C³`. -/
lemma aestronglyMeasurable_iteratedDeriv2_comp {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    {Ω : Type*} [MeasurableSpace Ω] {g : Ω → ℝ} {μ : Measure Ω}
    (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun ω => iteratedDeriv 2 f (g ω)) μ :=
  (continuous_iteratedDeriv2_of_contDiff hf).comp_aestronglyMeasurable hg

/-! ## Integral factorization under independence -/

/-- If `Y` has mean zero and is independent of `(A, B)`, then `∫ f(A, B) · Y = 0`. -/
lemma integral_mul_indep_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B Y : Ω → ℝ}
    (hY_indep : IndepFun Y (fun ω => (A ω, B ω)) μ)
    (hA_meas : AEStronglyMeasurable A μ)
    (hB_meas : AEStronglyMeasurable B μ)
    (hY_meas : AEStronglyMeasurable Y μ)
    (hY1 : ∫ ω, Y ω ∂μ = 0)
    {f : ℝ × ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (μ.map (fun ω => (A ω, B ω)))) :
    ∫ ω, f (A ω, B ω) * Y ω ∂μ = 0 := by
  have hAB_meas : AEMeasurable (fun ω => (A ω, B ω)) μ :=
    (hA_meas.prodMk hB_meas).aemeasurable
  have key := IndepFun.integral_fun_comp_mul_comp hY_indep.symm hAB_meas hY_meas.aemeasurable
      hf_meas aestronglyMeasurable_id
  simp only [id_eq] at key
  rw [key, hY1, mul_zero]

/-- If `Y` has `∫ Y² = 1` and is independent of `(A, B)`, then
`∫ f(A, B) · Y² = ∫ f(A, B)`. -/
lemma integral_mul_sq_indep_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B Y : Ω → ℝ}
    (hY_indep : IndepFun Y (fun ω => (A ω, B ω)) μ)
    (hA_meas : AEStronglyMeasurable A μ)
    (hB_meas : AEStronglyMeasurable B μ)
    (hY_meas : AEStronglyMeasurable Y μ)
    (hY2 : ∫ ω, (Y ω) ^ 2 ∂μ = 1)
    {f : ℝ × ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (μ.map (fun ω => (A ω, B ω)))) :
    ∫ ω, f (A ω, B ω) * (Y ω) ^ 2 ∂μ = ∫ ω, f (A ω, B ω) ∂μ := by
  have hAB_meas : AEMeasurable (fun ω => (A ω, B ω)) μ :=
    (hA_meas.prodMk hB_meas).aemeasurable
  have hY2_meas : AEStronglyMeasurable (fun ω => (Y ω) ^ 2) μ := hY_meas.pow 2
  have hY2_indep' : ((fun y : ℝ => y ^ 2) ∘ Y) ⟂ᵢ[μ] (id ∘ fun ω => (A ω, B ω)) :=
    hY_indep.comp (by fun_prop : Measurable (fun y : ℝ => y ^ 2)) measurable_id
  have hY2_indep : (fun ω => (Y ω) ^ 2) ⟂ᵢ[μ] (fun ω => (A ω, B ω)) := hY2_indep'
  have key := IndepFun.integral_fun_comp_mul_comp hY2_indep.symm hAB_meas hY2_meas.aemeasurable
      hf_meas aestronglyMeasurable_id
  simp only [id_eq] at key
  rw [key, hY2, mul_one]

/-! ## Measurability of derivative compositions on pairs -/

/-- The function `(a, b) ↦ b * deriv ψ a` is continuous when ψ is C². -/
lemma continuous_snd_mul_deriv_fst {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    Continuous (fun ab : ℝ × ℝ => ab.2 * deriv ψ ab.1) :=
  continuous_snd.mul ((continuous_deriv_of_contDiff hψ).comp continuous_fst)

/-- The function `(a, b) ↦ b * deriv ψ a` is a.e. strongly measurable for any measure. -/
lemma aestronglyMeasurable_snd_mul_deriv_fst {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (μ : Measure (ℝ × ℝ)) :
    AEStronglyMeasurable (fun ab : ℝ × ℝ => ab.2 * deriv ψ ab.1) μ :=
  (continuous_snd_mul_deriv_fst hψ).aestronglyMeasurable

/-- The function `(a, b) ↦ b² * iteratedDeriv 2 ψ a` is continuous when ψ is C³. -/
lemma continuous_snd_sq_mul_iteratedDeriv2_fst {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) :
    Continuous (fun ab : ℝ × ℝ => ab.2 ^ 2 * iteratedDeriv 2 ψ ab.1) :=
  (continuous_snd.pow 2).mul ((continuous_iteratedDeriv2_of_contDiff hψ).comp continuous_fst)

/-- The function `(a, b) ↦ b² * iteratedDeriv 2 ψ a` is a.e. strongly measurable for any
measure. -/
lemma aestronglyMeasurable_snd_sq_mul_iteratedDeriv2_fst {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (μ : Measure (ℝ × ℝ)) :
    AEStronglyMeasurable (fun ab : ℝ × ℝ => ab.2 ^ 2 * iteratedDeriv 2 ψ ab.1) μ :=
  (continuous_snd_sq_mul_iteratedDeriv2_fst hψ).aestronglyMeasurable

/-! ## Taylor polynomial integral factorization for matched moments -/

/-- The linear term `∫ B·ψ'(A)·Y` vanishes when Y has mean zero and is independent of (A,B). -/
lemma integral_linear_term_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    {A B Y : Ω → ℝ}
    (hY_indep : IndepFun Y (fun ω => (A ω, B ω)) μ)
    (hA_meas : AEStronglyMeasurable A μ)
    (hB_meas : AEStronglyMeasurable B μ)
    (hY_meas : AEStronglyMeasurable Y μ)
    (hY1 : ∫ ω, Y ω ∂μ = 0) :
    ∫ ω, (B ω * deriv ψ (A ω)) * Y ω ∂μ = 0 := by
  have hmeasLeft : AEStronglyMeasurable (fun ab : ℝ × ℝ => ab.2 * deriv ψ ab.1)
      (μ.map (fun ω => (A ω, B ω))) := aestronglyMeasurable_snd_mul_deriv_fst hψ _
  exact integral_mul_indep_zero hY_indep hA_meas hB_meas hY_meas hY1 hmeasLeft

/-- The quadratic term `∫ B²·ψ''(A)·Y²` equals `∫ B²·ψ''(A)` when `∫ Y² = 1` and `Y` is
independent of `(A, B)`. -/
lemma integral_quadratic_term_factor
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ)
    {A B Y : Ω → ℝ}
    (hY_indep : IndepFun Y (fun ω => (A ω, B ω)) μ)
    (hA_meas : AEStronglyMeasurable A μ)
    (hB_meas : AEStronglyMeasurable B μ)
    (hY_meas : AEStronglyMeasurable Y μ)
    (hY2 : ∫ ω, (Y ω) ^ 2 ∂μ = 1) :
    ∫ ω, (B ω ^ 2 * iteratedDeriv 2 ψ (A ω)) * (Y ω) ^ 2 ∂μ =
      ∫ ω, (B ω ^ 2 * iteratedDeriv 2 ψ (A ω)) ∂μ := by
  have hmeasLeft : AEStronglyMeasurable (fun ab : ℝ × ℝ => ab.2 ^ 2 * iteratedDeriv 2 ψ ab.1)
      (μ.map (fun ω => (A ω, B ω))) := aestronglyMeasurable_snd_sq_mul_iteratedDeriv2_fst hψ _
  exact integral_mul_sq_indep_one hY_indep hA_meas hB_meas hY_meas hY2 hmeasLeft

/-! ## Triangle inequality for integral differences -/

/-- Triangle inequality for integral difference: `|∫f - ∫g| ≤ ∫|f - g|`. -/
lemma abs_integral_sub_le_integral_abs_sub
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    |∫ ω, f ω ∂μ - ∫ ω, g ω ∂μ| ≤ ∫ ω, |f ω - g ω| ∂μ := by
  rw [← MeasureTheory.integral_sub hf hg]
  have : (fun ω => f ω - g ω) = (f - g) := rfl
  rw [this]
  exact MeasureTheory.norm_integral_le_integral_norm (f - g)

/-- Crude bound: `|∫f - ∫g| ≤ ∫|f| + ∫|g|`. -/
lemma abs_integral_sub_le_integral_abs_add
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    |∫ ω, f ω ∂μ - ∫ ω, g ω ∂μ| ≤ ∫ ω, |f ω| ∂μ + ∫ ω, |g ω| ∂μ := by
  calc |∫ ω, f ω ∂μ - ∫ ω, g ω ∂μ|
      ≤ ∫ ω, |f ω - g ω| ∂μ := abs_integral_sub_le_integral_abs_sub hf hg
    _ ≤ ∫ ω, |f ω| + |g ω| ∂μ := by
        apply MeasureTheory.integral_mono_ae
        · exact hf.sub hg |>.abs
        · exact hf.abs.add hg.abs
        · apply Filter.Eventually.of_forall
          intro ω
          calc |f ω - g ω| = |f ω + (-(g ω))| := by rw [sub_eq_add_neg]
            _ ≤ |f ω| + |-(g ω)| := abs_add_le _ _
            _ = |f ω| + |g ω| := by rw [abs_neg]
    _ = ∫ ω, |f ω| ∂μ + ∫ ω, |g ω| ∂μ := MeasureTheory.integral_add hf.abs hg.abs

/-! ## Pointwise-to-integral bound conversion -/

/-- If `|f| ≤ g` pointwise and both are integrable, then `∫ |f| ≤ ∫ g`. -/
lemma integral_abs_le_of_pointwise_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ}
    (hf_int : Integrable (fun ω => |f ω|) μ)
    (hg_int : Integrable g μ)
    (hbound : ∀ ω, |f ω| ≤ g ω) :
    ∫ ω, |f ω| ∂μ ≤ ∫ ω, g ω ∂μ :=
  MeasureTheory.integral_mono hf_int hg_int (fun ω => hbound ω)

/-! ## Taylor remainder integral bound -/

/-- If `|R| ≤ M/6 · |B|³|Z|³` pointwise, then `∫ |R| ≤ M/6 · ∫ |B|³|Z|³`. -/
lemma taylor_remainder_integral_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R : Ω → ℝ} {B Z : Ω → ℝ} {M : ℝ}
    (hR_bound : ∀ ω, |R ω| ≤ M / 6 * (|B ω| ^ 3 * |Z ω| ^ 3))
    (hR_int : Integrable R μ)
    (hBZ_int : Integrable (fun ω => |B ω| ^ 3 * |Z ω| ^ 3) μ) :
    ∫ ω, |R ω| ∂μ ≤ M / 6 * ∫ ω, |B ω| ^ 3 * |Z ω| ^ 3 ∂μ := by
  have habs_int : Integrable (fun ω => |R ω|) μ := hR_int.abs
  have hbound_int : Integrable (fun ω => M / 6 * (|B ω| ^ 3 * |Z ω| ^ 3)) μ :=
    hBZ_int.const_mul (M / 6)
  calc ∫ ω, |R ω| ∂μ
      ≤ ∫ ω, M / 6 * (|B ω| ^ 3 * |Z ω| ^ 3) ∂μ := by
        apply MeasureTheory.integral_mono habs_int hbound_int
        intro ω
        exact hR_bound ω
    _ = M / 6 * ∫ ω, |B ω| ^ 3 * |Z ω| ^ 3 ∂μ := by
        have hrw : (fun ω => M / 6 * (|B ω| ^ 3 * |Z ω| ^ 3)) =
            (fun ω => (M / 6) • (|B ω| ^ 3 * |Z ω| ^ 3)) := by
          funext ω; simp only [smul_eq_mul]
        rw [hrw, MeasureTheory.integral_smul, smul_eq_mul]

/-- If `|R_X| ≤ M/6 · |B|³|X|³` and `|R_Y| ≤ M/6 · |B|³|Y|³` pointwise, then
`|∫ R_Y - ∫ R_X| ≤ M/6 · ∫ |B|³(|X|³ + |Y|³)`. -/
lemma taylor_remainder_combined_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {RX RY : Ω → ℝ} {B X Y : Ω → ℝ} {M : ℝ}
    (hRX_bound : ∀ ω, |RX ω| ≤ M / 6 * (|B ω| ^ 3 * |X ω| ^ 3))
    (hRY_bound : ∀ ω, |RY ω| ≤ M / 6 * (|B ω| ^ 3 * |Y ω| ^ 3))
    (hRX_int : Integrable RX μ) (hRY_int : Integrable RY μ)
    (hBX_int : Integrable (fun ω => |B ω| ^ 3 * |X ω| ^ 3) μ)
    (hBY_int : Integrable (fun ω => |B ω| ^ 3 * |Y ω| ^ 3) μ) :
    |∫ ω, RY ω ∂μ - ∫ ω, RX ω ∂μ| ≤
      M / 6 * ∫ ω, |B ω| ^ 3 * (|X ω| ^ 3 + |Y ω| ^ 3) ∂μ := by
  -- Triangle inequality: |∫RY - ∫RX| ≤ ∫|RY| + ∫|RX|
  have htri : |∫ ω, RY ω ∂μ - ∫ ω, RX ω ∂μ| ≤
      ∫ ω, |RY ω| ∂μ + ∫ ω, |RX ω| ∂μ :=
    abs_integral_sub_le_integral_abs_add hRY_int hRX_int
  -- Bound each remainder integral
  have hRX : ∫ ω, |RX ω| ∂μ ≤ M / 6 * ∫ ω, |B ω| ^ 3 * |X ω| ^ 3 ∂μ :=
    taylor_remainder_integral_bound hRX_bound hRX_int hBX_int
  have hRY : ∫ ω, |RY ω| ∂μ ≤ M / 6 * ∫ ω, |B ω| ^ 3 * |Y ω| ^ 3 ∂μ :=
    taylor_remainder_integral_bound hRY_bound hRY_int hBY_int
  calc |∫ ω, RY ω ∂μ - ∫ ω, RX ω ∂μ|
      ≤ ∫ ω, |RY ω| ∂μ + ∫ ω, |RX ω| ∂μ := htri
    _ ≤ M / 6 * ∫ ω, |B ω| ^ 3 * |Y ω| ^ 3 ∂μ + M / 6 * ∫ ω, |B ω| ^ 3 * |X ω| ^ 3 ∂μ :=
        add_le_add hRY hRX
    _ = M / 6 * (∫ ω, |B ω| ^ 3 * |Y ω| ^ 3 ∂μ + ∫ ω, |B ω| ^ 3 * |X ω| ^ 3 ∂μ) := by ring
    _ = M / 6 * ∫ ω, (|B ω| ^ 3 * |Y ω| ^ 3 + |B ω| ^ 3 * |X ω| ^ 3) ∂μ := by
        rw [← MeasureTheory.integral_add hBY_int hBX_int]
    _ = M / 6 * ∫ ω, |B ω| ^ 3 * (|X ω| ^ 3 + |Y ω| ^ 3) ∂μ := by
        congr 1; congr 1; funext ω; ring

/-! ## Taylor polynomial integral equality for matched moments -/

/-- The Taylor polynomial `T(u) = ψ(a) + ψ'(a)·(b·u) + ψ''(a)·(b²·u²)/2` evaluated at two
random variables with matched first two moments integrates to the same value, when both
variables are independent of (A, B). -/
lemma taylor_poly_integral_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ)
    {A B X Y : Ω → ℝ}
    (hX_indep : IndepFun X (fun ω => (A ω, B ω)) μ)
    (hY_indep : IndepFun Y (fun ω => (A ω, B ω)) μ)
    (hA_meas : AEStronglyMeasurable A μ)
    (hB_meas : AEStronglyMeasurable B μ)
    (hX_meas : AEStronglyMeasurable X μ)
    (hY_meas : AEStronglyMeasurable Y μ)
    (hX1 : ∫ ω, X ω ∂μ = 0) (hY1 : ∫ ω, Y ω ∂μ = 0)
    (hX2 : ∫ ω, (X ω) ^ 2 ∂μ = 1) (hY2 : ∫ ω, (Y ω) ^ 2 ∂μ = 1)
    (h_int_const : Integrable (fun ω => ψ (A ω)) μ)
    (h_int_linX : Integrable (fun ω => deriv ψ (A ω) * (B ω * X ω)) μ)
    (h_int_linY : Integrable (fun ω => deriv ψ (A ω) * (B ω * Y ω)) μ)
    (h_int_quadX : Integrable (fun ω => iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (X ω) ^ 2) / 2) μ)
    (h_int_quadY : Integrable (fun ω => iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (Y ω) ^ 2) / 2) μ) :
    ∫ ω, (ψ (A ω) + deriv ψ (A ω) * (B ω * Y ω) +
          iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (Y ω) ^ 2) / 2) ∂μ =
    ∫ ω, (ψ (A ω) + deriv ψ (A ω) * (B ω * X ω) +
          iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (X ω) ^ 2) / 2) ∂μ := by
  have hψ2 : ContDiff ℝ 2 ψ :=
    hψ.of_le (withTopNatInf_le_of_nat_le (a := 2) (b := 3) (by omega))
  -- Linear terms are 0
  have hLinY : ∫ ω, deriv ψ (A ω) * (B ω * Y ω) ∂μ = 0 := by
    have hrw : (fun ω => deriv ψ (A ω) * (B ω * Y ω)) = (fun ω => (B ω * deriv ψ (A ω)) * Y ω) := by
      funext ω; ring
    rw [hrw]
    exact integral_linear_term_zero hψ2 hY_indep hA_meas hB_meas hY_meas hY1
  have hLinX : ∫ ω, deriv ψ (A ω) * (B ω * X ω) ∂μ = 0 := by
    have hrw : (fun ω => deriv ψ (A ω) * (B ω * X ω)) = (fun ω => (B ω * deriv ψ (A ω)) * X ω) := by
      funext ω; ring
    rw [hrw]
    exact integral_linear_term_zero hψ2 hX_indep hA_meas hB_meas hX_meas hX1
  -- Quadratic terms factor then are equal
  have hQuadY : ∫ ω, iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (Y ω) ^ 2) / 2 ∂μ =
      ∫ ω, (iteratedDeriv 2 ψ (A ω) * B ω ^ 2 / 2) ∂μ := by
    have hrw_int : ∫ ω, iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (Y ω) ^ 2) / 2 ∂μ =
        ∫ ω, (B ω ^ 2 * iteratedDeriv 2 ψ (A ω) / 2) * (Y ω) ^ 2 ∂μ := by
      congr 1; funext ω; ring
    rw [hrw_int]
    have hcont : Continuous (fun ab : ℝ × ℝ => ab.2 ^ 2 * iteratedDeriv 2 ψ ab.1 / 2) := by
      apply Continuous.div_const
      exact continuous_snd_sq_mul_iteratedDeriv2_fst hψ
    have hfact := integral_mul_sq_indep_one hY_indep hA_meas hB_meas hY_meas hY2
        (hcont.aestronglyMeasurable)
    have hrw_lhs : (fun ω => (B ω ^ 2 * iteratedDeriv 2 ψ (A ω) / 2) * (Y ω) ^ 2) =
        (fun ω => ((fun ab : ℝ × ℝ => ab.2 ^ 2 * iteratedDeriv 2 ψ ab.1 / 2) (A ω, B ω)) * (Y ω) ^ 2) := by
      funext ω; simp
    rw [hrw_lhs, hfact]
    congr 1; funext ω; ring
  have hQuadX : ∫ ω, iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (X ω) ^ 2) / 2 ∂μ =
      ∫ ω, (iteratedDeriv 2 ψ (A ω) * B ω ^ 2 / 2) ∂μ := by
    have hrw_int : ∫ ω, iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (X ω) ^ 2) / 2 ∂μ =
        ∫ ω, (B ω ^ 2 * iteratedDeriv 2 ψ (A ω) / 2) * (X ω) ^ 2 ∂μ := by
      congr 1; funext ω; ring
    rw [hrw_int]
    have hcont : Continuous (fun ab : ℝ × ℝ => ab.2 ^ 2 * iteratedDeriv 2 ψ ab.1 / 2) := by
      apply Continuous.div_const
      exact continuous_snd_sq_mul_iteratedDeriv2_fst hψ
    have hfact := integral_mul_sq_indep_one hX_indep hA_meas hB_meas hX_meas hX2
        (hcont.aestronglyMeasurable)
    have hrw_lhs : (fun ω => (B ω ^ 2 * iteratedDeriv 2 ψ (A ω) / 2) * (X ω) ^ 2) =
        (fun ω => ((fun ab : ℝ × ℝ => ab.2 ^ 2 * iteratedDeriv 2 ψ ab.1 / 2) (A ω, B ω)) * (X ω) ^ 2) := by
      funext ω; simp
    rw [hrw_lhs, hfact]
    congr 1; funext ω; ring
  let fY := fun ω => ψ (A ω) + deriv ψ (A ω) * (B ω * Y ω)
  let gY := fun ω => iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (Y ω) ^ 2) / 2
  let fX := fun ω => ψ (A ω) + deriv ψ (A ω) * (B ω * X ω)
  let gX := fun ω => iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (X ω) ^ 2) / 2
  have hfY_int : Integrable fY μ := h_int_const.add h_int_linY
  have hfX_int : Integrable fX μ := h_int_const.add h_int_linX
  have hLHS_split : ∫ ω, (ψ (A ω) + deriv ψ (A ω) * (B ω * Y ω) +
        iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (Y ω) ^ 2) / 2) ∂μ =
      ∫ ω, fY ω + gY ω ∂μ := by rfl
  have hLHS_add : ∫ ω, fY ω + gY ω ∂μ = ∫ ω, fY ω ∂μ + ∫ ω, gY ω ∂μ :=
    MeasureTheory.integral_add hfY_int h_int_quadY
  have hfY_split : ∫ ω, fY ω ∂μ = ∫ ω, ψ (A ω) ∂μ + ∫ ω, deriv ψ (A ω) * (B ω * Y ω) ∂μ :=
    MeasureTheory.integral_add h_int_const h_int_linY
  have hRHS_split : ∫ ω, (ψ (A ω) + deriv ψ (A ω) * (B ω * X ω) +
        iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (X ω) ^ 2) / 2) ∂μ =
      ∫ ω, fX ω + gX ω ∂μ := by rfl
  have hRHS_add : ∫ ω, fX ω + gX ω ∂μ = ∫ ω, fX ω ∂μ + ∫ ω, gX ω ∂μ :=
    MeasureTheory.integral_add hfX_int h_int_quadX
  have hfX_split : ∫ ω, fX ω ∂μ = ∫ ω, ψ (A ω) ∂μ + ∫ ω, deriv ψ (A ω) * (B ω * X ω) ∂μ :=
    MeasureTheory.integral_add h_int_const h_int_linX
  rw [hLHS_split, hLHS_add, hfY_split, hLinY, hQuadY]
  rw [hRHS_split, hRHS_add, hfX_split, hLinX, hQuadX]

/-! ## Taylor remainder pointwise bound -/

/-- The Taylor remainder `R(u) = ψ(a + b*u) - T(u)` satisfies `|R(u)| ≤ M/6 * |b|³|u|³`. -/
lemma taylor_remainder_pointwise_bound
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ x, |iteratedDeriv 3 ψ x| ≤ M)
    (a b u : ℝ) :
    |ψ (a + b * u) - (ψ a + deriv ψ a * (b * u) + iteratedDeriv 2 ψ a * (b ^ 2 * u ^ 2) / 2)|
      ≤ M / 6 * (|b| ^ 3 * |u| ^ 3) := by
  have := abs_taylor2_affine_comp_le hψ M hM a b u
  calc |ψ (a + b * u) - (ψ a + deriv ψ a * (b * u) + iteratedDeriv 2 ψ a * (b ^ 2 * u ^ 2) / 2)|
      ≤ M * (|b| ^ 3 * |u| ^ 3) / 6 := this
    _ = M / 6 * (|b| ^ 3 * |u| ^ 3) := by ring

/-! ## Integral sum for third moments -/

/-- `∫ |B|³|X|³ + ∫ |B|³|Y|³ = ∫ |B|³(|X|³ + |Y|³)` for integrable summands. -/
lemma integral_third_moments_add
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B X Y : Ω → ℝ}
    (hBX_int : Integrable (fun ω => |B ω| ^ 3 * |X ω| ^ 3) μ)
    (hBY_int : Integrable (fun ω => |B ω| ^ 3 * |Y ω| ^ 3) μ) :
    ∫ ω, |B ω| ^ 3 * |X ω| ^ 3 ∂μ + ∫ ω, |B ω| ^ 3 * |Y ω| ^ 3 ∂μ =
      ∫ ω, |B ω| ^ 3 * (|X ω| ^ 3 + |Y ω| ^ 3) ∂μ := by
  rw [← MeasureTheory.integral_add hBX_int hBY_int]
  congr 1; funext ω; ring

/-! ## Integrability of third-moment terms -/

/-- `|x|³ ≤ |x|³ + |y|³`. -/
lemma abs_pow3_le_add_left (x y : ℝ) : |x| ^ 3 ≤ |x| ^ 3 + |y| ^ 3 :=
  le_add_of_nonneg_right (by positivity)

/-- `|y|³ ≤ |x|³ + |y|³`. -/
lemma abs_pow3_le_add_right (x y : ℝ) : |y| ^ 3 ≤ |x| ^ 3 + |y| ^ 3 :=
  le_add_of_nonneg_left (by positivity)

/-- `|b|³ * |x|³ ≤ |b|³ * (|x|³ + |y|³)`. -/
lemma mul_abs_pow3_le_mul_add (b x y : ℝ) :
    |b| ^ 3 * |x| ^ 3 ≤ |b| ^ 3 * (|x| ^ 3 + |y| ^ 3) := by
  apply mul_le_mul_of_nonneg_left (abs_pow3_le_add_left x y)
  positivity

/-- `|b|³ * |y|³ ≤ |b|³ * (|x|³ + |y|³)`. -/
lemma mul_abs_pow3_le_mul_add' (b x y : ℝ) :
    |b| ^ 3 * |y| ^ 3 ≤ |b| ^ 3 * (|x| ^ 3 + |y| ^ 3) := by
  apply mul_le_mul_of_nonneg_left (abs_pow3_le_add_right x y)
  positivity

/-- `‖|b|³ * |x|³‖ = |b|³ * |x|³`. -/
lemma norm_mul_abs_pow3 (b x : ℝ) : ‖|b| ^ 3 * |x| ^ 3‖ = |b| ^ 3 * |x| ^ 3 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- Extract integrability of `|B|³|X|³` from `|B|³(|X|³+|Y|³)`. -/
lemma integrable_third_moment_left
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B X Y : Ω → ℝ}
    (hf_meas : AEStronglyMeasurable (fun ω => |B ω| ^ 3 * |X ω| ^ 3) μ)
    (h : Integrable (fun ω => |B ω| ^ 3 * (|X ω| ^ 3 + |Y ω| ^ 3)) μ) :
    Integrable (fun ω => |B ω| ^ 3 * |X ω| ^ 3) μ := by
  apply h.mono hf_meas
  filter_upwards with ω
  have h1 : |B ω| ^ 3 * |X ω| ^ 3 ≤ |B ω| ^ 3 * (|X ω| ^ 3 + |Y ω| ^ 3) :=
    mul_abs_pow3_le_mul_add (B ω) (X ω) (Y ω)
  have h2 : (0 : ℝ) ≤ |B ω| ^ 3 * |X ω| ^ 3 := by positivity
  have h3 : (0 : ℝ) ≤ |B ω| ^ 3 * (|X ω| ^ 3 + |Y ω| ^ 3) := by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg h2, abs_of_nonneg h3]
  exact h1

/-- Extract integrability of `|B|³|Y|³` from `|B|³(|X|³+|Y|³)`. -/
lemma integrable_third_moment_right
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B X Y : Ω → ℝ}
    (hf_meas : AEStronglyMeasurable (fun ω => |B ω| ^ 3 * |Y ω| ^ 3) μ)
    (h : Integrable (fun ω => |B ω| ^ 3 * (|X ω| ^ 3 + |Y ω| ^ 3)) μ) :
    Integrable (fun ω => |B ω| ^ 3 * |Y ω| ^ 3) μ := by
  apply h.mono hf_meas
  filter_upwards with ω
  have h1 : |B ω| ^ 3 * |Y ω| ^ 3 ≤ |B ω| ^ 3 * (|X ω| ^ 3 + |Y ω| ^ 3) :=
    mul_abs_pow3_le_mul_add' (B ω) (X ω) (Y ω)
  have h2 : (0 : ℝ) ≤ |B ω| ^ 3 * |Y ω| ^ 3 := by positivity
  have h3 : (0 : ℝ) ≤ |B ω| ^ 3 * (|X ω| ^ 3 + |Y ω| ^ 3) := by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg h2, abs_of_nonneg h3]
  exact h1

/-! ## Decomposition identity: ψ = Taylor + Remainder -/

/-- The identity `ψ(a + b*u) = T(u) + R(u)` where T is the 2nd-order Taylor polynomial. -/
lemma psi_taylor_remainder_decomp (ψ : ℝ → ℝ) (a b u : ℝ) :
    ψ (a + b * u) =
      (ψ a + deriv ψ a * (b * u) + iteratedDeriv 2 ψ a * (b ^ 2 * u ^ 2) / 2) +
      (ψ (a + b * u) - (ψ a + deriv ψ a * (b * u) + iteratedDeriv 2 ψ a * (b ^ 2 * u ^ 2) / 2)) := by
  ring


/-! ## Integral bounds for the remainders -/

/-- The triangle inequality: |∫f - ∫g| ≤ ∫|f| + ∫|g|. -/
lemma abs_integral_diff_le_sum_abs
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    |∫ ω, f ω ∂μ - ∫ ω, g ω ∂μ| ≤ ∫ ω, |f ω| ∂μ + ∫ ω, |g ω| ∂μ :=
  abs_integral_sub_le_integral_abs_add hf hg

/-- `∫ c · f = c · ∫ f`. -/
lemma integral_const_mul
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {c : ℝ} :
    ∫ ω, c * f ω ∂μ = c * ∫ ω, f ω ∂μ := by
  have hrw : (fun ω => c * f ω) = (fun ω => c • f ω) := by
    funext ω; simp only [smul_eq_mul]
  rw [hrw, MeasureTheory.integral_smul, smul_eq_mul]

/-- The second-order Taylor remainder of `u ↦ ψ(a + b·u)` at `0` is at most
`M/6 · |b|³|u|³` when `|ψ'''| ≤ M` (a restatement of `taylor_remainder_pointwise_bound`). -/
lemma remainder_bound_pointwise
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ x, |iteratedDeriv 3 ψ x| ≤ M)
    (a b u : ℝ) :
    |ψ (a + b * u) - (ψ a + deriv ψ a * (b * u) + iteratedDeriv 2 ψ a * (b ^ 2 * u ^ 2) / 2)|
      ≤ M / 6 * (|b| ^ 3 * |u| ^ 3) :=
  taylor_remainder_pointwise_bound hψ M hM a b u

/-- Monotonicity of integral: if `|f ω| ≤ g ω` pointwise, then `∫|f| ≤ ∫g`. -/
lemma integral_abs_le_of_pointwise_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ}
    (hf_int : Integrable f μ)
    (hg_int : Integrable g μ)
    (hbound : ∀ ω, |f ω| ≤ g ω) :
    ∫ ω, |f ω| ∂μ ≤ ∫ ω, g ω ∂μ := by
  apply MeasureTheory.integral_mono hf_int.abs hg_int
  intro ω
  exact hbound ω

/-- If `|R| ≤ M/6 · |B|³|U|³` pointwise, then `∫ |R| ≤ M/6 · ∫ |B|³|U|³`. -/
lemma remainder_integral_bound_single
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R : Ω → ℝ} {B U : Ω → ℝ} {M : ℝ}
    (hR_bound : ∀ ω, |R ω| ≤ M / 6 * (|B ω| ^ 3 * |U ω| ^ 3))
    (hR_int : Integrable R μ)
    (hBU_int : Integrable (fun ω => |B ω| ^ 3 * |U ω| ^ 3) μ) :
    ∫ ω, |R ω| ∂μ ≤ M / 6 * ∫ ω, |B ω| ^ 3 * |U ω| ^ 3 ∂μ := by
  have hbound_int : Integrable (fun ω => M / 6 * (|B ω| ^ 3 * |U ω| ^ 3)) μ :=
    hBU_int.const_mul (M / 6)
  calc ∫ ω, |R ω| ∂μ
      ≤ ∫ ω, M / 6 * (|B ω| ^ 3 * |U ω| ^ 3) ∂μ :=
        integral_abs_le_of_pointwise_le hR_int hbound_int hR_bound
    _ = M / 6 * ∫ ω, |B ω| ^ 3 * |U ω| ^ 3 ∂μ := integral_const_mul

/-- `∫ |B|³|X|³ + ∫ |B|³|Y|³ = ∫ |B|³(|X|³ + |Y|³)` for integrable summands. -/
lemma add_third_moment_integrals_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B X Y : Ω → ℝ}
    (hBX_int : Integrable (fun ω => |B ω| ^ 3 * |X ω| ^ 3) μ)
    (hBY_int : Integrable (fun ω => |B ω| ^ 3 * |Y ω| ^ 3) μ) :
    ∫ ω, |B ω| ^ 3 * |X ω| ^ 3 ∂μ + ∫ ω, |B ω| ^ 3 * |Y ω| ^ 3 ∂μ =
      ∫ ω, |B ω| ^ 3 * (|X ω| ^ 3 + |Y ω| ^ 3) ∂μ := by
  rw [← MeasureTheory.integral_add hBX_int hBY_int]
  congr 1; funext ω; ring

/-- `|B|³|X|³` is a.e. strongly measurable when `B` and `X` are. -/
lemma aestronglyMeasurable_third_moment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B X : Ω → ℝ}
    (hB : AEStronglyMeasurable B μ) (hX : AEStronglyMeasurable X μ) :
    AEStronglyMeasurable (fun ω => |B ω| ^ 3 * |X ω| ^ 3) μ := by
  have hBabs : AEStronglyMeasurable (fun ω => |B ω|) μ := hB.norm
  have hXabs : AEStronglyMeasurable (fun ω => |X ω|) μ := hX.norm
  exact (hBabs.pow 3).mul (hXabs.pow 3)

/-- If `|R_X| ≤ M/6 · |B|³|X|³` and `|R_Y| ≤ M/6 · |B|³|Y|³` pointwise, then
`|∫ R_Y - ∫ R_X| ≤ M/6 · ∫ |B|³(|X|³ + |Y|³)`. -/
lemma remainder_bounds_combined
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {RX RY : Ω → ℝ} {B X Y : Ω → ℝ} {M : ℝ}
    (hRX_bound : ∀ ω, |RX ω| ≤ M / 6 * (|B ω| ^ 3 * |X ω| ^ 3))
    (hRY_bound : ∀ ω, |RY ω| ≤ M / 6 * (|B ω| ^ 3 * |Y ω| ^ 3))
    (hRX_int : Integrable RX μ) (hRY_int : Integrable RY μ)
    (hBX_int : Integrable (fun ω => |B ω| ^ 3 * |X ω| ^ 3) μ)
    (hBY_int : Integrable (fun ω => |B ω| ^ 3 * |Y ω| ^ 3) μ) :
    |∫ ω, RY ω ∂μ - ∫ ω, RX ω ∂μ| ≤
      M / 6 * ∫ ω, |B ω| ^ 3 * (|X ω| ^ 3 + |Y ω| ^ 3) ∂μ := by
  -- Triangle inequality
  have htri : |∫ ω, RY ω ∂μ - ∫ ω, RX ω ∂μ| ≤
      ∫ ω, |RY ω| ∂μ + ∫ ω, |RX ω| ∂μ :=
    abs_integral_diff_le_sum_abs hRY_int hRX_int
  -- Bound each remainder
  have hRX : ∫ ω, |RX ω| ∂μ ≤ M / 6 * ∫ ω, |B ω| ^ 3 * |X ω| ^ 3 ∂μ :=
    remainder_integral_bound_single hRX_bound hRX_int hBX_int
  have hRY : ∫ ω, |RY ω| ∂μ ≤ M / 6 * ∫ ω, |B ω| ^ 3 * |Y ω| ^ 3 ∂μ :=
    remainder_integral_bound_single hRY_bound hRY_int hBY_int
  have hsum : M / 6 * ∫ ω, |B ω| ^ 3 * |Y ω| ^ 3 ∂μ + M / 6 * ∫ ω, |B ω| ^ 3 * |X ω| ^ 3 ∂μ =
      M / 6 * ∫ ω, |B ω| ^ 3 * (|X ω| ^ 3 + |Y ω| ^ 3) ∂μ := by
    have hXY : ∫ ω, |B ω| ^ 3 * |X ω| ^ 3 ∂μ + ∫ ω, |B ω| ^ 3 * |Y ω| ^ 3 ∂μ =
        ∫ ω, |B ω| ^ 3 * (|X ω| ^ 3 + |Y ω| ^ 3) ∂μ :=
      add_third_moment_integrals_eq hBX_int hBY_int
    calc M / 6 * ∫ ω, |B ω| ^ 3 * |Y ω| ^ 3 ∂μ + M / 6 * ∫ ω, |B ω| ^ 3 * |X ω| ^ 3 ∂μ
        = M / 6 * (∫ ω, |B ω| ^ 3 * |Y ω| ^ 3 ∂μ + ∫ ω, |B ω| ^ 3 * |X ω| ^ 3 ∂μ) := by ring
      _ = M / 6 * (∫ ω, |B ω| ^ 3 * |X ω| ^ 3 ∂μ + ∫ ω, |B ω| ^ 3 * |Y ω| ^ 3 ∂μ) := by ring
      _ = M / 6 * ∫ ω, |B ω| ^ 3 * (|X ω| ^ 3 + |Y ω| ^ 3) ∂μ := by rw [hXY]
  calc |∫ ω, RY ω ∂μ - ∫ ω, RX ω ∂μ|
      ≤ ∫ ω, |RY ω| ∂μ + ∫ ω, |RX ω| ∂μ := htri
    _ ≤ M / 6 * ∫ ω, |B ω| ^ 3 * |Y ω| ^ 3 ∂μ + M / 6 * ∫ ω, |B ω| ^ 3 * |X ω| ^ 3 ∂μ :=
        add_le_add hRY hRX
    _ = M / 6 * ∫ ω, |B ω| ^ 3 * (|X ω| ^ 3 + |Y ω| ^ 3) ∂μ := hsum

/-! ## The single-swap bound -/

/-- Single-swap (Lindeberg) inequality, with the Taylor remainders `R_X`, `R_Y` given
explicitly: if `X` and `Y` have mean 0 and variance 1 and are each independent of `(A, B)`, and
`|ψ'''| ≤ M`, then `|E ψ(A + B Y) - E ψ(A + B X)| ≤ M/6 · E[|B|³(|X|³ + |Y|³)]`. Integrability
is assumed for `R_X`, `R_Y`, `ψ(A + B X)`, `ψ(A + B Y)`, `|B|³|X|³`, `|B|³|Y|³` and the Taylor
terms of order 0 and 1. -/
theorem singleSwap_bound_affine_aux
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ x, |iteratedDeriv 3 ψ x| ≤ M)
    (A B X Y : Ω → ℝ)
    -- The remainder functions
    (RX RY : Ω → ℝ)
    (hRX_def : ∀ ω, RX ω = ψ (A ω + B ω * X ω) -
        (ψ (A ω) + deriv ψ (A ω) * (B ω * X ω) +
          iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (X ω) ^ 2) / 2))
    (hRY_def : ∀ ω, RY ω = ψ (A ω + B ω * Y ω) -
        (ψ (A ω) + deriv ψ (A ω) * (B ω * Y ω) +
          iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (Y ω) ^ 2) / 2))
    -- Independence
    (hX_indep : IndepFun X (fun ω => (A ω, B ω)) μ)
    (hY_indep : IndepFun Y (fun ω => (A ω, B ω)) μ)
    -- Measurability
    (hA_meas : AEStronglyMeasurable A μ) (hB_meas : AEStronglyMeasurable B μ)
    (hX_meas : AEStronglyMeasurable X μ) (hY_meas : AEStronglyMeasurable Y μ)
    -- Moment conditions
    (hX1 : ∫ ω, X ω ∂μ = 0) (hY1 : ∫ ω, Y ω ∂μ = 0)
    (hX2 : ∫ ω, (X ω) ^ 2 ∂μ = 1) (hY2 : ∫ ω, (Y ω) ^ 2 ∂μ = 1)
    -- Integrability of remainders
    (hRX_int : Integrable RX μ) (hRY_int : Integrable RY μ)
    -- Integrability of ψ compositions (to derive Taylor polynomial integrability)
    (h_int_ψX : Integrable (fun ω => ψ (A ω + B ω * X ω)) μ)
    (h_int_ψY : Integrable (fun ω => ψ (A ω + B ω * Y ω)) μ)
    -- Integrability of third moment bound
    (hBX_int : Integrable (fun ω => |B ω| ^ 3 * |X ω| ^ 3) μ)
    (hBY_int : Integrable (fun ω => |B ω| ^ 3 * |Y ω| ^ 3) μ)
    -- Integrability of Taylor polynomial components (for splitting integrals)
    (h_int_ψA : Integrable (fun ω => ψ (A ω)) μ)
    (h_int_linX : Integrable (fun ω => deriv ψ (A ω) * (B ω * X ω)) μ)
    (h_int_linY : Integrable (fun ω => deriv ψ (A ω) * (B ω * Y ω)) μ) :
    |∫ ω, ψ (A ω + B ω * Y ω) ∂μ - ∫ ω, ψ (A ω + B ω * X ω) ∂μ|
      ≤ M / 6 * ∫ ω, |B ω| ^ 3 * (|X ω| ^ 3 + |Y ω| ^ 3) ∂μ := by
  -- Remainder pointwise bounds
  have hRX_bound : ∀ ω, |RX ω| ≤ M / 6 * (|B ω| ^ 3 * |X ω| ^ 3) := by
    intro ω
    rw [hRX_def]
    exact remainder_bound_pointwise hψ M hM (A ω) (B ω) (X ω)
  have hRY_bound : ∀ ω, |RY ω| ≤ M / 6 * (|B ω| ^ 3 * |Y ω| ^ 3) := by
    intro ω
    rw [hRY_def]
    exact remainder_bound_pointwise hψ M hM (A ω) (B ω) (Y ω)
  have hψ2 : ContDiff ℝ 2 ψ :=
    hψ.of_le (withTopNatInf_le_of_nat_le (a := 2) (b := 3) (by omega))
  -- Linear terms vanish
  have hLinX : ∫ ω, (B ω * deriv ψ (A ω)) * X ω ∂μ = 0 :=
    integral_linear_term_zero hψ2 hX_indep hA_meas hB_meas hX_meas hX1
  have hLinY : ∫ ω, (B ω * deriv ψ (A ω)) * Y ω ∂μ = 0 :=
    integral_linear_term_zero hψ2 hY_indep hA_meas hB_meas hY_meas hY1
  -- Quadratic terms factor
  have hQuadX : ∫ ω, (B ω ^ 2 * iteratedDeriv 2 ψ (A ω)) * (X ω) ^ 2 ∂μ =
      ∫ ω, (B ω ^ 2 * iteratedDeriv 2 ψ (A ω)) ∂μ :=
    integral_quadratic_term_factor hψ hX_indep hA_meas hB_meas hX_meas hX2
  have hQuadY : ∫ ω, (B ω ^ 2 * iteratedDeriv 2 ψ (A ω)) * (Y ω) ^ 2 ∂μ =
      ∫ ω, (B ω ^ 2 * iteratedDeriv 2 ψ (A ω)) ∂μ :=
    integral_quadratic_term_factor hψ hY_indep hA_meas hB_meas hY_meas hY2
  -- We show `|∫ψ(Y) - ∫ψ(X)| = |∫R(Y) - ∫R(X)|` and bound the right side.
  -- From definitions: ψ(A + B*U) = R(U) + T(U)
  have hψX_eq : ∀ ω, ψ (A ω + B ω * X ω) = RX ω +
      (ψ (A ω) + deriv ψ (A ω) * (B ω * X ω) +
        iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (X ω) ^ 2) / 2) := by
    intro ω; rw [hRX_def]; ring
  have hψY_eq : ∀ ω, ψ (A ω + B ω * Y ω) = RY ω +
      (ψ (A ω) + deriv ψ (A ω) * (B ω * Y ω) +
        iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (Y ω) ^ 2) / 2) := by
    intro ω; rw [hRY_def]; ring
  -- The remainder bound
  have hR_bound : |∫ ω, RY ω ∂μ - ∫ ω, RX ω ∂μ| ≤
      M / 6 * ∫ ω, |B ω| ^ 3 * (|X ω| ^ 3 + |Y ω| ^ 3) ∂μ :=
    remainder_bounds_combined (RX := RX) (RY := RY) (B := B) (X := X) (Y := Y) (M := M)
      hRX_bound hRY_bound hRX_int hRY_int hBX_int hBY_int
  -- `∫ψ(Y) - ∫ψ(X) = ∫RY - ∫RX`
  let TX : Ω → ℝ := fun ω => ψ (A ω) + deriv ψ (A ω) * (B ω * X ω) +
      iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (X ω) ^ 2) / 2
  let TY : Ω → ℝ := fun ω => ψ (A ω) + deriv ψ (A ω) * (B ω * Y ω) +
      iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (Y ω) ^ 2) / 2
  -- Taylor polynomial integrability (from ψ = R + T and both sides integrable)
  have hTX_int : Integrable TX μ := by
    have hrw : TX = fun ω => ψ (A ω + B ω * X ω) - RX ω := by
      funext ω
      simp only [TX]
      rw [hRX_def]
      ring
    rw [hrw]
    exact h_int_ψX.sub hRX_int
  have hTY_int : Integrable TY μ := by
    have hrw : TY = fun ω => ψ (A ω + B ω * Y ω) - RY ω := by
      funext ω
      simp only [TY]
      rw [hRY_def]
      ring
    rw [hrw]
    exact h_int_ψY.sub hRY_int
  -- Show that the integrals split: ∫ψ = ∫R + ∫T
  have hψX_split : ∫ ω, ψ (A ω + B ω * X ω) ∂μ = ∫ ω, RX ω ∂μ + ∫ ω, TX ω ∂μ := by
    have hrw : (fun ω => ψ (A ω + B ω * X ω)) = (fun ω => RX ω + TX ω) := by
      funext ω
      simp only [TX]
      rw [hRX_def]
      ring
    rw [hrw, MeasureTheory.integral_add hRX_int hTX_int]
  have hψY_split : ∫ ω, ψ (A ω + B ω * Y ω) ∂μ = ∫ ω, RY ω ∂μ + ∫ ω, TY ω ∂μ := by
    have hrw : (fun ω => ψ (A ω + B ω * Y ω)) = (fun ω => RY ω + TY ω) := by
      funext ω
      simp only [TY]
      rw [hRY_def]
      ring
    rw [hrw, MeasureTheory.integral_add hRY_int hTY_int]
  have hdiff : ∫ ω, ψ (A ω + B ω * Y ω) ∂μ - ∫ ω, ψ (A ω + B ω * X ω) ∂μ =
      (∫ ω, RY ω ∂μ - ∫ ω, RX ω ∂μ) + (∫ ω, TY ω ∂μ - ∫ ω, TX ω ∂μ) := by
    rw [hψY_split, hψX_split]
    ring
  -- `∫TY = ∫TX`: the linear terms vanish and the quadratic terms are equal.
  -- Integrability of the quadratic terms, from that of `TX` and `TY`
  have h_int_quadX : Integrable (fun ω => iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (X ω) ^ 2) / 2) μ := by
    have hrw : (fun ω => iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (X ω) ^ 2) / 2) =
        (fun ω => TX ω - (ψ (A ω) + deriv ψ (A ω) * (B ω * X ω))) := by
      funext ω
      simp only [TX]
      ring
    rw [hrw]
    exact hTX_int.sub (h_int_ψA.add h_int_linX)
  have h_int_quadY : Integrable (fun ω => iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (Y ω) ^ 2) / 2) μ := by
    have hrw : (fun ω => iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (Y ω) ^ 2) / 2) =
        (fun ω => TY ω - (ψ (A ω) + deriv ψ (A ω) * (B ω * Y ω))) := by
      funext ω
      simp only [TY]
      ring
    rw [hrw]
    exact hTY_int.sub (h_int_ψA.add h_int_linY)
  have hLinX' : ∫ ω, deriv ψ (A ω) * (B ω * X ω) ∂μ = 0 := by
    have hrw : (fun ω => deriv ψ (A ω) * (B ω * X ω)) =
        (fun ω => (B ω * deriv ψ (A ω)) * X ω) := by funext ω; ring
    rw [hrw, hLinX]
  have hLinY' : ∫ ω, deriv ψ (A ω) * (B ω * Y ω) ∂μ = 0 := by
    have hrw : (fun ω => deriv ψ (A ω) * (B ω * Y ω)) =
        (fun ω => (B ω * deriv ψ (A ω)) * Y ω) := by funext ω; ring
    rw [hrw, hLinY]
  have hQuadX' : ∫ ω, iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (X ω) ^ 2) / 2 ∂μ =
      ∫ ω, (B ω ^ 2 * iteratedDeriv 2 ψ (A ω)) / 2 ∂μ := by
    have hint : Integrable (fun ω => (B ω ^ 2 * iteratedDeriv 2 ψ (A ω)) * (X ω) ^ 2 / 2) μ := by
      have hrw : (fun ω => (B ω ^ 2 * iteratedDeriv 2 ψ (A ω)) * (X ω) ^ 2 / 2) =
          (fun ω => iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (X ω) ^ 2) / 2) := by funext ω; ring
      rw [hrw]; exact h_int_quadX
    have heq : ∫ ω, (B ω ^ 2 * iteratedDeriv 2 ψ (A ω)) * (X ω) ^ 2 / 2 ∂μ =
        ∫ ω, (B ω ^ 2 * iteratedDeriv 2 ψ (A ω)) / 2 ∂μ := by
      rw [MeasureTheory.integral_div, MeasureTheory.integral_div, hQuadX]
    have hrw : (fun ω => iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (X ω) ^ 2) / 2) =
        (fun ω => (B ω ^ 2 * iteratedDeriv 2 ψ (A ω)) * (X ω) ^ 2 / 2) := by funext ω; ring
    rw [hrw, heq]
  have hQuadY' : ∫ ω, iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (Y ω) ^ 2) / 2 ∂μ =
      ∫ ω, (B ω ^ 2 * iteratedDeriv 2 ψ (A ω)) / 2 ∂μ := by
    have hint : Integrable (fun ω => (B ω ^ 2 * iteratedDeriv 2 ψ (A ω)) * (Y ω) ^ 2 / 2) μ := by
      have hrw : (fun ω => (B ω ^ 2 * iteratedDeriv 2 ψ (A ω)) * (Y ω) ^ 2 / 2) =
          (fun ω => iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (Y ω) ^ 2) / 2) := by funext ω; ring
      rw [hrw]; exact h_int_quadY
    have heq : ∫ ω, (B ω ^ 2 * iteratedDeriv 2 ψ (A ω)) * (Y ω) ^ 2 / 2 ∂μ =
        ∫ ω, (B ω ^ 2 * iteratedDeriv 2 ψ (A ω)) / 2 ∂μ := by
      rw [MeasureTheory.integral_div, MeasureTheory.integral_div, hQuadY]
    have hrw : (fun ω => iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (Y ω) ^ 2) / 2) =
        (fun ω => (B ω ^ 2 * iteratedDeriv 2 ψ (A ω)) * (Y ω) ^ 2 / 2) := by funext ω; ring
    rw [hrw, heq]
  have hTX_split : ∫ ω, TX ω ∂μ = ∫ ω, ψ (A ω) ∂μ + ∫ ω, deriv ψ (A ω) * (B ω * X ω) ∂μ +
      ∫ ω, iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (X ω) ^ 2) / 2 ∂μ := by
    have heq2 : ∫ ω, TX ω ∂μ =
        ∫ ω, ψ (A ω) + deriv ψ (A ω) * (B ω * X ω) ∂μ +
        ∫ ω, iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (X ω) ^ 2) / 2 ∂μ :=
      MeasureTheory.integral_add (h_int_ψA.add h_int_linX) h_int_quadX
    have heq3 : ∫ ω, ψ (A ω) + deriv ψ (A ω) * (B ω * X ω) ∂μ =
        ∫ ω, ψ (A ω) ∂μ + ∫ ω, deriv ψ (A ω) * (B ω * X ω) ∂μ :=
      MeasureTheory.integral_add h_int_ψA h_int_linX
    rw [heq2, heq3]
  have hTY_split : ∫ ω, TY ω ∂μ = ∫ ω, ψ (A ω) ∂μ + ∫ ω, deriv ψ (A ω) * (B ω * Y ω) ∂μ +
      ∫ ω, iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (Y ω) ^ 2) / 2 ∂μ := by
    have heq2 : ∫ ω, TY ω ∂μ =
        ∫ ω, ψ (A ω) + deriv ψ (A ω) * (B ω * Y ω) ∂μ +
        ∫ ω, iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (Y ω) ^ 2) / 2 ∂μ :=
      MeasureTheory.integral_add (h_int_ψA.add h_int_linY) h_int_quadY
    have heq3 : ∫ ω, ψ (A ω) + deriv ψ (A ω) * (B ω * Y ω) ∂μ =
        ∫ ω, ψ (A ω) ∂μ + ∫ ω, deriv ψ (A ω) * (B ω * Y ω) ∂μ :=
      MeasureTheory.integral_add h_int_ψA h_int_linY
    rw [heq2, heq3]
  have hT_eq : ∫ ω, TY ω ∂μ = ∫ ω, TX ω ∂μ := by
    simp only [hTY_split, hTX_split, hLinX', hLinY', hQuadX', hQuadY']
  have hdiff' : ∫ ω, ψ (A ω + B ω * Y ω) ∂μ - ∫ ω, ψ (A ω + B ω * X ω) ∂μ =
      ∫ ω, RY ω ∂μ - ∫ ω, RX ω ∂μ := by
    rw [hdiff, hT_eq, sub_self, add_zero]
  calc |∫ ω, ψ (A ω + B ω * Y ω) ∂μ - ∫ ω, ψ (A ω + B ω * X ω) ∂μ|
      = |∫ ω, RY ω ∂μ - ∫ ω, RX ω ∂μ| := by rw [hdiff']
    _ ≤ M / 6 * ∫ ω, |B ω| ^ 3 * (|X ω| ^ 3 + |Y ω| ^ 3) ∂μ := hR_bound

/-- **Single-swap (Lindeberg) inequality**: if `X` and `Y` have mean 0 and variance 1 and are
each independent of `(A, B)`, and `|ψ'''| ≤ M`, then
`|E ψ(A + B Y) - E ψ(A + B X)| ≤ M/6 · E[|B|³(|X|³ + |Y|³)]`. The integrability of
`ψ(A + B X)`, `ψ(A + B Y)`, the right-hand side and the Taylor terms of order 0, 1 and 2 is
assumed. -/
theorem singleSwap_bound_affine
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ x, |iteratedDeriv 3 ψ x| ≤ M)
    (A B X Y : Ω → ℝ)
    (hX_indep : IndepFun X (fun ω => (A ω, B ω)) μ)
    (hY_indep : IndepFun Y (fun ω => (A ω, B ω)) μ)
    (hA_meas : AEStronglyMeasurable A μ) (hB_meas : AEStronglyMeasurable B μ)
    (hX_meas : AEStronglyMeasurable X μ) (hY_meas : AEStronglyMeasurable Y μ)
    (hX1 : ∫ ω, X ω ∂μ = 0) (hY1 : ∫ ω, Y ω ∂μ = 0)
    (hX2 : ∫ ω, (X ω) ^ 2 ∂μ = 1) (hY2 : ∫ ω, (Y ω) ^ 2 ∂μ = 1)
    (h_int_ψX : Integrable (fun ω => ψ (A ω + B ω * X ω)) μ)
    (h_int_ψY : Integrable (fun ω => ψ (A ω + B ω * Y ω)) μ)
    (h_int_rhs : Integrable (fun ω => (|B ω| ^ 3) * ((|X ω| ^ 3) + (|Y ω| ^ 3))) μ)
    -- Additional integrability for Taylor polynomial components
    (h_int_ψA : Integrable (fun ω => ψ (A ω)) μ)
    (h_int_linX : Integrable (fun ω => deriv ψ (A ω) * (B ω * X ω)) μ)
    (h_int_linY : Integrable (fun ω => deriv ψ (A ω) * (B ω * Y ω)) μ)
    (h_int_quadX : Integrable (fun ω => iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (X ω) ^ 2) / 2) μ)
    (h_int_quadY : Integrable (fun ω => iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (Y ω) ^ 2) / 2) μ) :
    |∫ ω, ψ (A ω + B ω * Y ω) ∂μ - ∫ ω, ψ (A ω + B ω * X ω) ∂μ|
      ≤ M / 6 * ∫ ω, (|B ω| ^ 3) * ((|X ω| ^ 3) + (|Y ω| ^ 3)) ∂μ := by
  -- Define the remainder functions
  let RX : Ω → ℝ := fun ω => ψ (A ω + B ω * X ω) -
      (ψ (A ω) + deriv ψ (A ω) * (B ω * X ω) +
        iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (X ω) ^ 2) / 2)
  let RY : Ω → ℝ := fun ω => ψ (A ω + B ω * Y ω) -
      (ψ (A ω) + deriv ψ (A ω) * (B ω * Y ω) +
        iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (Y ω) ^ 2) / 2)
  -- Prove remainder integrability from Taylor polynomial integrability
  have hRX_int : Integrable RX μ := by
    have hT_int : Integrable (fun ω => ψ (A ω) + deriv ψ (A ω) * (B ω * X ω) +
        iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (X ω) ^ 2) / 2) μ :=
      (h_int_ψA.add h_int_linX).add h_int_quadX
    exact h_int_ψX.sub hT_int
  have hRY_int : Integrable RY μ := by
    have hT_int : Integrable (fun ω => ψ (A ω) + deriv ψ (A ω) * (B ω * Y ω) +
        iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (Y ω) ^ 2) / 2) μ :=
      (h_int_ψA.add h_int_linY).add h_int_quadY
    exact h_int_ψY.sub hT_int
  -- Third moment integrability
  have hBX_meas : AEStronglyMeasurable (fun ω => |B ω| ^ 3 * |X ω| ^ 3) μ :=
    (hB_meas.norm.pow 3).mul (hX_meas.norm.pow 3)
  have hBY_meas : AEStronglyMeasurable (fun ω => |B ω| ^ 3 * |Y ω| ^ 3) μ :=
    (hB_meas.norm.pow 3).mul (hY_meas.norm.pow 3)
  have hBX_int : Integrable (fun ω => |B ω| ^ 3 * |X ω| ^ 3) μ :=
    integrable_third_moment_left hBX_meas h_int_rhs
  have hBY_int : Integrable (fun ω => |B ω| ^ 3 * |Y ω| ^ 3) μ :=
    integrable_third_moment_right hBY_meas h_int_rhs
  exact singleSwap_bound_affine_aux (μ := μ) hψ M hM A B X Y RX RY
    (fun ω => rfl) (fun ω => rfl)
    hX_indep hY_indep hA_meas hB_meas hX_meas hY_meas
    hX1 hY1 hX2 hY2
    hRX_int hRY_int h_int_ψX h_int_ψY hBX_int hBY_int
    h_int_ψA h_int_linX h_int_linY

/-! ### Specialization: swap one coordinate in a multilinear polynomial -/

/-- **Single-swap bound for a multilinear polynomial**: replacing the coordinate `x k` by `y k`
in `p`, where both have mean 0 and variance 1 and are independent of the split
`(A, B) = (polySplitA p k x, polySplitB p k x)`, changes `E ψ(p)` by at most
`M/6 · E[|B|³(|x k|³ + |y k|³)]` when `|ψ'''| ≤ M`. Integrability of the two sides, the bound and
the Taylor terms is assumed. The hypothesis `_hxy` (that `x` and `y` agree off `k`) is not used:
the swapped vector takes only its `k`-th coordinate from `y`. -/
theorem singleSwap_bound_poly
    {n : ℕ} (p : MultilinearPoly n) (k : Fin n)
    (x y : Fin n → Ω → ℝ)
    (_hxy : ∀ i, i ≠ k → x i = y i)
    (h_indep_x : IndepFun (x k) (fun ω =>
      (polySplitA p k (fun i => x i ω), polySplitB p k (fun i => x i ω))) μ)
    (h_indep_y : IndepFun (y k) (fun ω =>
      (polySplitA p k (fun i => x i ω), polySplitB p k (fun i => x i ω))) μ)
    (hx_meas : ∀ i, AEStronglyMeasurable (x i) μ)
    (hy_meas : AEStronglyMeasurable (y k) μ)
    (hx1 : ∫ ω, x k ω ∂μ = 0) (hy1 : ∫ ω, y k ω ∂μ = 0)
    (hx2 : ∫ ω, (x k ω) ^ 2 ∂μ = 1) (hy2 : ∫ ω, (y k ω) ^ 2 ∂μ = 1)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψ z| ≤ M)
    (h_int_x : Integrable (fun ω => ψ (p.eval (fun i => x i ω))) μ)
    (h_int_y : Integrable (fun ω => ψ (p.eval (fun i => (fun j => if j = k then y j ω else x j ω) i))) μ)
    (h_int_rhs :
      Integrable (fun ω =>
        (|polySplitB p k (fun i => x i ω)| ^ 3) *
          ((|x k ω| ^ 3) + (|y k ω| ^ 3))) μ)
    -- Additional integrability for Taylor polynomial components
    (h_int_ψA : Integrable (fun ω => ψ (polySplitA p k (fun i => x i ω))) μ)
    (h_int_linX : Integrable (fun ω => deriv ψ (polySplitA p k (fun i => x i ω)) *
        (polySplitB p k (fun i => x i ω) * x k ω)) μ)
    (h_int_linY : Integrable (fun ω => deriv ψ (polySplitA p k (fun i => x i ω)) *
        (polySplitB p k (fun i => x i ω) * y k ω)) μ)
    (h_int_quadX : Integrable (fun ω => iteratedDeriv 2 ψ (polySplitA p k (fun i => x i ω)) *
        (polySplitB p k (fun i => x i ω) ^ 2 * (x k ω) ^ 2) / 2) μ)
    (h_int_quadY : Integrable (fun ω => iteratedDeriv 2 ψ (polySplitA p k (fun i => x i ω)) *
        (polySplitB p k (fun i => x i ω) ^ 2 * (y k ω) ^ 2) / 2) μ) :
    |∫ ω, ψ (p.eval (fun i => (fun j => if j = k then y j ω else x j ω) i)) ∂μ
        - ∫ ω, ψ (p.eval (fun i => x i ω)) ∂μ|
      ≤ M / 6 *
          ∫ ω,
            (|polySplitB p k (fun i => x i ω)| ^ 3) *
              ((|x k ω| ^ 3) + (|y k ω| ^ 3)) ∂μ := by
  classical
  let A : Ω → ℝ := fun ω => polySplitA p k (fun i => x i ω)
  let B : Ω → ℝ := fun ω => polySplitB p k (fun i => x i ω)
  let X : Ω → ℝ := fun ω => x k ω
  let Y : Ω → ℝ := fun ω => y k ω
  have hx_eval : ∀ ω, p.eval (fun i => x i ω) = A ω + B ω * X ω := by
    intro ω
    have := polySplit_eval (p := p) (k := k) (x := fun i => x i ω)
    simpa [A, B, X, mul_assoc, mul_left_comm, mul_comm] using this
  have hy_eval : ∀ ω, p.eval (fun i => (fun j => if j = k then y j ω else x j ω) i) =
      A ω + B ω * Y ω := by
    intro ω
    have hoff : ∀ i, i ≠ k → (fun j => if j = k then y j ω else x j ω) i = x i ω := by
      intro i hik; simp [hik]
    have hA :
        polySplitA p k (fun i => (fun j => if j = k then y j ω else x j ω) i) =
          polySplitA p k (fun i => x i ω) := by
      exact polySplitA_congr_of_eq_off (p := p) (k := k) hoff
    have hB :
        polySplitB p k (fun i => (fun j => if j = k then y j ω else x j ω) i) =
          polySplitB p k (fun i => x i ω) := by
      exact polySplitB_congr_of_eq_off (p := p) (k := k) hoff
    have := polySplit_eval (p := p) (k := k) (x := fun i => (fun j => if j = k then y j ω else x j ω) i)
    -- `xk` is `Y` under the `if`.
    simpa [A, B, Y, hA, hB, mul_assoc, mul_left_comm, mul_comm] using this
  -- Reduce to the affine single-swap lemma.
  have hA_meas : AEStronglyMeasurable A μ := by
    -- finite sum of products of measurable functions
    classical
    -- `polySplitA` is a finite sum; use measurability closure
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ ?_
    intro S _
    refine (aestronglyMeasurable_const.mul ?_)
    exact Finset.aestronglyMeasurable_fun_prod S (fun i _ => hx_meas i)
  have hB_meas : AEStronglyMeasurable B μ := by
    classical
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ ?_
    intro S _
    refine (aestronglyMeasurable_const.mul ?_)
    exact Finset.aestronglyMeasurable_fun_prod (S.erase k) (fun i _ => hx_meas i)
  have hX_meas : AEStronglyMeasurable X μ := hx_meas k
  have hY_meas : AEStronglyMeasurable Y μ := hy_meas
  have h_indepX : IndepFun X (fun ω => (A ω, B ω)) μ := by simpa [A, B, X] using h_indep_x
  have h_indepY : IndepFun Y (fun ω => (A ω, B ω)) μ := by simpa [A, B, Y] using h_indep_y
  have h_int_ψX' : Integrable (fun ω => ψ (A ω + B ω * X ω)) μ := by
    simpa [hx_eval] using h_int_x
  have h_int_ψY' : Integrable (fun ω => ψ (A ω + B ω * Y ω)) μ := by
    simpa [hy_eval] using h_int_y
  have h_int_rhs' :
      Integrable (fun ω => (|B ω| ^ 3) * ((|X ω| ^ 3) + (|Y ω| ^ 3))) μ := by
    simpa [A, B, X, Y] using h_int_rhs
  -- Additional integrability hypotheses for singleSwap_bound_affine
  have h_int_ψA' : Integrable (fun ω => ψ (A ω)) μ := by
    simpa [A] using h_int_ψA
  have h_int_linX' : Integrable (fun ω => deriv ψ (A ω) * (B ω * X ω)) μ := by
    simpa [A, B, X] using h_int_linX
  have h_int_linY' : Integrable (fun ω => deriv ψ (A ω) * (B ω * Y ω)) μ := by
    simpa [A, B, Y] using h_int_linY
  have h_int_quadX' : Integrable (fun ω => iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (X ω) ^ 2) / 2) μ := by
    simpa [A, B, X] using h_int_quadX
  have h_int_quadY' : Integrable (fun ω => iteratedDeriv 2 ψ (A ω) * (B ω ^ 2 * (Y ω) ^ 2) / 2) μ := by
    simpa [A, B, Y] using h_int_quadY
  have hcore :=
    singleSwap_bound_affine (μ := μ) (ψ := ψ) hψ M hM A B X Y
      h_indepX h_indepY hA_meas hB_meas hX_meas hY_meas hx1 hy1 hx2 hy2
      h_int_ψX' h_int_ψY' h_int_rhs'
      h_int_ψA' h_int_linX' h_int_linY' h_int_quadX' h_int_quadY'
  -- Rewrite back to `p.eval`.
  simpa [hx_eval, hy_eval] using hcore

end Lindeberg

end Boolean
