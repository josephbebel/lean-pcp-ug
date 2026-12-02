import Boolean.Polynomial.LindebergSwap

/-!
# The Lindeberg single-swap bound for products of two affine forms

A version of the Lindeberg single-swap step for expectations of the form

  E[ ψ(A₁ + B₁ X) * χ(A₂ + B₂ X) ]

under a swap `X ↦ Y` of two variables with mean 0 and variance 1, where `X` and `Y` are each
independent of `(A₁, B₁, A₂, B₂)`. It is used in the applications of the invariance principle
of Filmus–Kindler–Mossel–Wimmer (*Invariance principle on the slice*, CCC 2016).

`singleSwap_bound_affine_prod` bounds the change by `1/6 · E[env · (|X|³ + |Y|³)]`, where `env`
is built from uniform bounds on `ψ, χ` and their first three derivatives and from `|B₁|, |B₂|`
(`abs_iteratedDeriv3_prod_affine_le`). `singleSwap_bound_poly_prod` specializes it to the
split `A + B · x_k` of two multilinear polynomials along one coordinate.
-/

namespace Boolean

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace Lindeberg

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-! ### Third-derivative bound for the product-of-affines composition -/

/-- `(d/du)ⁿ ψ(a + b u) = bⁿ ψ⁽ⁿ⁾(a + b u)` for `n ≤ 3` and `ψ` of class `C³`. -/
lemma iteratedDeriv_affine_comp
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (n : ℕ) (hn : n ≤ 3) (a b t : ℝ) :
    iteratedDeriv n (fun u : ℝ => ψ (a + b * u)) t = b ^ n * iteratedDeriv n ψ (a + b * t) := by
  -- Shift invariance and scaling for `iteratedDeriv`.
  have hψ' : ContDiff ℝ n (fun x : ℝ => ψ (a + x)) := by
    have : ContDiff ℝ 3 (fun x : ℝ => ψ (a + x)) :=
      hψ.comp (contDiff_const.add contDiff_id)
    have hn' : (n : WithTop ℕ∞) ≤ 3 := by
      have hnENat : (n : ℕ∞) ≤ 3 := by
        exact WithTop.coe_le_coe.2 hn
      -- `ContDiff` uses orders in `WithTop ℕ∞`; lift the bound from `ℕ∞`.
      have : ((n : ℕ∞) : WithTop ℕ∞) ≤ ((3 : ℕ∞) : WithTop ℕ∞) :=
        (WithTop.coe_le_coe.2 hnENat)
      simpa using this
    exact this.of_le hn'
  have hcomp :
      iteratedDeriv n (fun u : ℝ => ψ (a + b * u)) =
        fun s => b ^ n * iteratedDeriv n (fun x : ℝ => ψ (a + x)) (b * s) := by
    simpa [mul_assoc] using
      (iteratedDeriv_comp_const_mul (n := n) (f := fun x : ℝ => ψ (a + x)) (h := hψ') b)
  have hshift :
      iteratedDeriv n (fun x : ℝ => ψ (a + x)) = fun x => iteratedDeriv n ψ (a + x) := by
    simpa [add_assoc] using (iteratedDeriv_comp_const_add (n := n) (f := ψ) a)
  simp [hcomp, hshift]

/-- The third derivative of `u ↦ ψ(a₁ + b₁u) · χ(a₂ + b₂u)` is bounded, via the Leibniz rule
and the chain rule, by
`Mψ|b₁|³Aχ0 + 3Aψ2|b₁|²Aχ1|b₂| + 3Aψ1|b₁|Aχ2|b₂|² + Aψ0Mχ|b₂|³`, where `Aψi`, `Aχi` bound the
`i`-th derivatives of `ψ`, `χ` and `Mψ`, `Mχ` their third derivatives. -/
lemma abs_iteratedDeriv3_prod_affine_le
    {ψ χ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (hχ : ContDiff ℝ 3 χ)
    (Aψ0 Aψ1 Aψ2 Mψ : ℝ)
    (hψ0 : ∀ t, |ψ t| ≤ Aψ0)
    (hψ1 : ∀ t, |deriv ψ t| ≤ Aψ1)
    (hψ2 : ∀ t, |iteratedDeriv 2 ψ t| ≤ Aψ2)
    (hψ3 : ∀ t, |iteratedDeriv 3 ψ t| ≤ Mψ)
    (Aχ0 Aχ1 Aχ2 Mχ : ℝ)
    (hχ0 : ∀ t, |χ t| ≤ Aχ0)
    (hχ1 : ∀ t, |deriv χ t| ≤ Aχ1)
    (hχ2 : ∀ t, |iteratedDeriv 2 χ t| ≤ Aχ2)
    (hχ3 : ∀ t, |iteratedDeriv 3 χ t| ≤ Mχ)
    (a1 b1 a2 b2 t : ℝ) :
    |iteratedDeriv 3 (fun u : ℝ => ψ (a1 + b1 * u) * χ (a2 + b2 * u)) t|
      ≤ (Mψ * |b1| ^ (3 : ℕ) * Aχ0) +
        (3 * Aψ2 * |b1| ^ (2 : ℕ) * Aχ1 * |b2|) +
        (3 * Aψ1 * |b1| * Aχ2 * |b2| ^ (2 : ℕ)) +
        (Aψ0 * Mχ * |b2| ^ (3 : ℕ)) := by
  -- This is the Leibniz rule at order 3, plus the chain rule scaling from the affine maps.
  have hAψ0 : 0 ≤ Aψ0 := le_trans (by positivity : (0 : ℝ) ≤ |ψ 0|) (hψ0 0)
  have hAψ1 : 0 ≤ Aψ1 := le_trans (by positivity : (0 : ℝ) ≤ |deriv ψ 0|) (hψ1 0)
  have hAψ2 : 0 ≤ Aψ2 := le_trans (by positivity : (0 : ℝ) ≤ |iteratedDeriv 2 ψ 0|) (hψ2 0)
  have hMψ : 0 ≤ Mψ := le_trans (by positivity : (0 : ℝ) ≤ |iteratedDeriv 3 ψ 0|) (hψ3 0)
  have hAχ0 : 0 ≤ Aχ0 := le_trans (by positivity : (0 : ℝ) ≤ |χ 0|) (hχ0 0)
  have hAχ1 : 0 ≤ Aχ1 := le_trans (by positivity : (0 : ℝ) ≤ |deriv χ 0|) (hχ1 0)
  have hAχ2 : 0 ≤ Aχ2 := le_trans (by positivity : (0 : ℝ) ≤ |iteratedDeriv 2 χ 0|) (hχ2 0)
  have hMχ : 0 ≤ Mχ := le_trans (by positivity : (0 : ℝ) ≤ |iteratedDeriv 3 χ 0|) (hχ3 0)
  set u : ℝ → ℝ := fun s => ψ (a1 + b1 * s)
  set v : ℝ → ℝ := fun s => χ (a2 + b2 * s)
  have hu : ContDiffAt ℝ 3 u t := by
    have haff : ContDiffAt ℝ 3 (fun s : ℝ => a1 + b1 * s) t := by fun_prop
    change ContDiffAt ℝ 3 (ψ ∘ fun s : ℝ => a1 + b1 * s) t
    exact hψ.contDiffAt.comp t haff
  have hv : ContDiffAt ℝ 3 v t := by
    have haff : ContDiffAt ℝ 3 (fun s : ℝ => a2 + b2 * s) t := by fun_prop
    change ContDiffAt ℝ 3 (χ ∘ fun s : ℝ => a2 + b2 * s) t
    exact hχ.contDiffAt.comp t haff
  -- Expand `iteratedDeriv 3 (u*v)` as a binomial sum.
  have hmul :
      iteratedDeriv 3 (u * v) t =
        ∑ i ∈ Finset.range (3 + 1),
          (3 : ℕ).choose i * iteratedDeriv i u t * iteratedDeriv (3 - i) v t :=
    iteratedDeriv_mul (n := 3) (f := u) (g := v) (x := t) hu hv
  -- Pointwise bounds on the relevant derivatives of `u` and `v`.
  have hu0 : |iteratedDeriv 0 u t| ≤ Aψ0 := by
    simpa [iteratedDeriv_zero, u] using hψ0 (a1 + b1 * t)
  have hv0 : |iteratedDeriv 0 v t| ≤ Aχ0 := by
    simpa [iteratedDeriv_zero, v] using hχ0 (a2 + b2 * t)
  have hu1 : |iteratedDeriv 1 u t| ≤ |b1| * Aψ1 := by
    -- `u' = b1 * ψ'(a1+b1*t)`
    have h1 :=
      congrArg (fun F => iteratedDeriv 1 F t)
        (by rfl : (fun s : ℝ => ψ (a1 + b1 * s)) = u)
    clear h1
    have : iteratedDeriv 1 u t = b1 ^ (1 : ℕ) * iteratedDeriv 1 ψ (a1 + b1 * t) := by
      simpa [u] using iteratedDeriv_affine_comp (ψ := ψ) hψ 1 (by decide) a1 b1 t
    -- convert `iteratedDeriv 1` to `deriv` and apply `hψ1`
    have hb : |iteratedDeriv 1 u t| = |b1| * |deriv ψ (a1 + b1 * t)| := by
      -- `b1^1 = b1`
      simp [this, iteratedDeriv_one, abs_mul]
    rw [hb]
    have := hψ1 (a1 + b1 * t)
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hv1 : |iteratedDeriv 1 v t| ≤ |b2| * Aχ1 := by
    have : iteratedDeriv 1 v t = b2 ^ (1 : ℕ) * iteratedDeriv 1 χ (a2 + b2 * t) := by
      simpa [v] using iteratedDeriv_affine_comp (ψ := χ) hχ 1 (by decide) a2 b2 t
    have hb : |iteratedDeriv 1 v t| = |b2| * |deriv χ (a2 + b2 * t)| := by
      simp [this, iteratedDeriv_one, abs_mul]
    rw [hb]
    have := hχ1 (a2 + b2 * t)
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hu2 : |iteratedDeriv 2 u t| ≤ |b1| ^ (2 : ℕ) * Aψ2 := by
    have : iteratedDeriv 2 u t = b1 ^ (2 : ℕ) * iteratedDeriv 2 ψ (a1 + b1 * t) := by
      simpa [u] using iteratedDeriv_affine_comp (ψ := ψ) hψ 2 (by decide) a1 b1 t
    have habs : |iteratedDeriv 2 u t| = |b1| ^ (2 : ℕ) * |iteratedDeriv 2 ψ (a1 + b1 * t)| := by
      simp [this, abs_mul, abs_pow]
    rw [habs]
    have := hψ2 (a1 + b1 * t)
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hv2 : |iteratedDeriv 2 v t| ≤ |b2| ^ (2 : ℕ) * Aχ2 := by
    have : iteratedDeriv 2 v t = b2 ^ (2 : ℕ) * iteratedDeriv 2 χ (a2 + b2 * t) := by
      simpa [v] using iteratedDeriv_affine_comp (ψ := χ) hχ 2 (by decide) a2 b2 t
    have habs : |iteratedDeriv 2 v t| = |b2| ^ (2 : ℕ) * |iteratedDeriv 2 χ (a2 + b2 * t)| := by
      simp [this, abs_mul, abs_pow]
    rw [habs]
    have := hχ2 (a2 + b2 * t)
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hu3 : |iteratedDeriv 3 u t| ≤ |b1| ^ (3 : ℕ) * Mψ := by
    have : iteratedDeriv 3 u t = b1 ^ (3 : ℕ) * iteratedDeriv 3 ψ (a1 + b1 * t) := by
      simpa [u] using iteratedDeriv_affine_comp (ψ := ψ) hψ 3 (by decide) a1 b1 t
    have habs : |iteratedDeriv 3 u t| = |b1| ^ (3 : ℕ) * |iteratedDeriv 3 ψ (a1 + b1 * t)| := by
      simp [this, abs_mul, abs_pow]
    rw [habs]
    have := hψ3 (a1 + b1 * t)
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ |b1| ^ (3 : ℕ))
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  have hv3 : |iteratedDeriv 3 v t| ≤ |b2| ^ (3 : ℕ) * Mχ := by
    have : iteratedDeriv 3 v t = b2 ^ (3 : ℕ) * iteratedDeriv 3 χ (a2 + b2 * t) := by
      simpa [v] using iteratedDeriv_affine_comp (ψ := χ) hχ 3 (by decide) a2 b2 t
    have habs : |iteratedDeriv 3 v t| = |b2| ^ (3 : ℕ) * |iteratedDeriv 3 χ (a2 + b2 * t)| := by
      simp [this, abs_mul, abs_pow]
    rw [habs]
    have := hχ3 (a2 + b2 * t)
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ |b2| ^ (3 : ℕ))
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  -- Bound the binomial sum term by term.
  rw [show (fun u : ℝ => ψ (a1 + b1 * u) * χ (a2 + b2 * u)) = u * v by rfl]
  rw [hmul]
  have habs_sum :
      |∑ i ∈ Finset.range (3 + 1),
          (3 : ℕ).choose i * iteratedDeriv i u t * iteratedDeriv (3 - i) v t|
        ≤
        ∑ i ∈ Finset.range (3 + 1),
          |(3 : ℕ).choose i * iteratedDeriv i u t * iteratedDeriv (3 - i) v t| := by
    simpa using (Finset.abs_sum_le_sum_abs
      (s := Finset.range (3 + 1))
      (f := fun i => (3 : ℕ).choose i * iteratedDeriv i u t * iteratedDeriv (3 - i) v t))
  refine le_trans habs_sum ?_
  have hsum_exp :
      (∑ i ∈ Finset.range (3 + 1),
          |(3 : ℕ).choose i * iteratedDeriv i u t * iteratedDeriv (3 - i) v t|)
        =
        |(3 : ℕ).choose 0 * iteratedDeriv 0 u t * iteratedDeriv 3 v t|
        + |(3 : ℕ).choose 1 * iteratedDeriv 1 u t * iteratedDeriv 2 v t|
        + |(3 : ℕ).choose 2 * iteratedDeriv 2 u t * iteratedDeriv 1 v t|
        + |(3 : ℕ).choose 3 * iteratedDeriv 3 u t * iteratedDeriv 0 v t| := by
    simp [Finset.sum_range_succ, add_assoc, add_comm]
  rw [hsum_exp]
  -- Bound each absolute value using the derivative bounds.
  have h0 :
      |(3 : ℕ).choose 0 * iteratedDeriv 0 u t * iteratedDeriv 3 v t|
        ≤ Aψ0 * (|b2| ^ (3 : ℕ) * Mχ) := by
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, abs_mul]
    calc |iteratedDeriv 0 u t| * |iteratedDeriv 3 v t|
        ≤ Aψ0 * |iteratedDeriv 3 v t| := by
            exact mul_le_mul_of_nonneg_right hu0 (by positivity)
      _ ≤ Aψ0 * (|b2| ^ (3 : ℕ) * Mχ) := by
            exact mul_le_mul_of_nonneg_left hv3 hAψ0
  have h1 :
      |(3 : ℕ).choose 1 * iteratedDeriv 1 u t * iteratedDeriv 2 v t|
        ≤ 3 * (|b1| * Aψ1) * (|b2| ^ (2 : ℕ) * Aχ2) := by
    have hchoose : ((3 : ℕ).choose 1 : ℝ) = 3 := by norm_num
    have hlhs :
        |((3 : ℕ).choose 1 : ℝ) * iteratedDeriv 1 u t * iteratedDeriv 2 v t|
          = 3 * |iteratedDeriv 1 u t| * |iteratedDeriv 2 v t| := by
      simp [abs_mul, mul_assoc]
    rw [hlhs]
    have : 0 ≤ 3 * (|b1| * Aψ1) := by positivity [hAψ1]
    calc 3 * |iteratedDeriv 1 u t| * |iteratedDeriv 2 v t|
        ≤ 3 * (|b1| * Aψ1) * |iteratedDeriv 2 v t| := by
            gcongr
      _ ≤ 3 * (|b1| * Aψ1) * (|b2| ^ (2 : ℕ) * Aχ2) := by
            gcongr
  have h2 :
      |(3 : ℕ).choose 2 * iteratedDeriv 2 u t * iteratedDeriv 1 v t|
        ≤ 3 * (|b1| ^ (2 : ℕ) * Aψ2) * (|b2| * Aχ1) := by
    have hchoose : ((3 : ℕ).choose 2 : ℝ) = 3 := by norm_num
    have hlhs :
        |((3 : ℕ).choose 2 : ℝ) * iteratedDeriv 2 u t * iteratedDeriv 1 v t|
          = 3 * |iteratedDeriv 2 u t| * |iteratedDeriv 1 v t| := by
      simp [abs_mul, mul_assoc]
    rw [hlhs]
    have : 0 ≤ 3 * (|b1| ^ (2 : ℕ) * Aψ2) := by positivity [hAψ2]
    calc 3 * |iteratedDeriv 2 u t| * |iteratedDeriv 1 v t|
        ≤ 3 * (|b1| ^ (2 : ℕ) * Aψ2) * |iteratedDeriv 1 v t| := by
            gcongr
      _ ≤ 3 * (|b1| ^ (2 : ℕ) * Aψ2) * (|b2| * Aχ1) := by
            gcongr
  have h3 :
      |(3 : ℕ).choose 3 * iteratedDeriv 3 u t * iteratedDeriv 0 v t|
        ≤ (|b1| ^ (3 : ℕ) * Mψ) * Aχ0 := by
    simp only [Nat.choose_self, Nat.cast_one, one_mul, abs_mul]
    calc |iteratedDeriv 3 u t| * |iteratedDeriv 0 v t|
        ≤ (|b1| ^ (3 : ℕ) * Mψ) * |iteratedDeriv 0 v t| := by
            exact mul_le_mul_of_nonneg_right hu3 (by positivity)
      _ ≤ (|b1| ^ (3 : ℕ) * Mψ) * Aχ0 := by
            exact mul_le_mul_of_nonneg_left hv0 (by positivity : (0 : ℝ) ≤ |b1| ^ (3 : ℕ) * Mψ)
  have hsum_le :
      |(3 : ℕ).choose 0 * iteratedDeriv 0 u t * iteratedDeriv 3 v t|
        + |(3 : ℕ).choose 1 * iteratedDeriv 1 u t * iteratedDeriv 2 v t|
        + |(3 : ℕ).choose 2 * iteratedDeriv 2 u t * iteratedDeriv 1 v t|
        + |(3 : ℕ).choose 3 * iteratedDeriv 3 u t * iteratedDeriv 0 v t|
      ≤
        (Aψ0 * (|b2| ^ (3 : ℕ) * Mχ))
        + (3 * (|b1| * Aψ1) * (|b2| ^ (2 : ℕ) * Aχ2))
        + (3 * (|b1| ^ (2 : ℕ) * Aψ2) * (|b2| * Aχ1))
        + ((|b1| ^ (3 : ℕ) * Mψ) * Aχ0) := by
    nlinarith [h0, h1, h2, h3]
  refine le_trans hsum_le ?_
  have :
      (Aψ0 * (|b2| ^ (3 : ℕ) * Mχ))
        + (3 * (|b1| * Aψ1) * (|b2| ^ (2 : ℕ) * Aχ2))
        + (3 * (|b1| ^ (2 : ℕ) * Aψ2) * (|b2| * Aχ1))
        + ((|b1| ^ (3 : ℕ) * Mψ) * Aχ0)
        =
      (Aψ0 * Mχ * |b2| ^ (3 : ℕ)) +
        (3 * Aψ1 * |b1| * Aχ2 * |b2| ^ (2 : ℕ)) +
        (3 * Aψ2 * |b1| ^ (2 : ℕ) * Aχ1 * |b2|) +
        (Mψ * |b1| ^ (3 : ℕ) * Aχ0) := by
    ring
  simp [add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm]

/-! ### Order-2 Taylor remainder from a uniform third-derivative bound -/

lemma abs_taylor2_le_of_iteratedDeriv3_bound_of_nonneg
    {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (M : ℝ) (hM : ∀ x, |iteratedDeriv 3 f x| ≤ M)
    (u : ℝ) (hu : 0 ≤ u) :
    |f u - (f 0 + deriv f 0 * u + iteratedDeriv 2 f 0 * (u ^ 2) / 2)|
      ≤ M * |u| ^ (3 : ℕ) / 6 := by
  classical
  by_cases hu0 : u = 0
  · subst hu0
    simp
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    -- Apply the Lagrange remainder theorem on `[0,u]`.
    have hfI : ContDiffOn ℝ 3 f (Set.Icc (0 : ℝ) u) := hf.contDiffOn
    have hf_uIcc : ContDiffOn ℝ 3 f (Set.uIcc (0 : ℝ) u) := by
      simpa [Set.uIcc_of_le hu] using hfI
    obtain ⟨t, ht, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) (x₀ := (0 : ℝ)) (x := u) (Ne.symm hu0) hf_uIcc
    have hUnique : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) u) := uniqueDiffOn_Icc hu_pos
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) u := ⟨le_rfl, hu⟩
    have h1within :
        iteratedDerivWithin 1 f (Set.Icc (0 : ℝ) u) 0 = iteratedDeriv 1 f 0 := by
      simpa using iteratedDerivWithin_eq_iteratedDeriv (n := 1) (f := f)
        (s := Set.Icc (0 : ℝ) u) hUnique ((hf.of_le (by norm_num)).contDiffAt) h0mem
    have h2within :
        iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) u) 0 = iteratedDeriv 2 f 0 := by
      simpa using iteratedDerivWithin_eq_iteratedDeriv (n := 2) (f := f)
        (s := Set.Icc (0 : ℝ) u) hUnique ((hf.of_le (by norm_num)).contDiffAt) h0mem
    have hTaylor :
        taylorWithinEval f 2 (Set.Icc (0 : ℝ) u) 0 u =
          f 0 + (deriv f 0) * u + (iteratedDeriv 2 f 0) * (u ^ 2) / 2 := by
      simp only [taylorWithinEval_succ, taylor_within_zero_eval, h1within, h2within,
        iteratedDeriv_one, pow_two, smul_eq_mul]
      ring
    have hfac : Nat.factorial 3 = 6 := by decide
    have hrem' :
        f u - (f 0 + deriv f 0 * u + iteratedDeriv 2 f 0 * (u ^ 2) / 2) =
          iteratedDeriv 3 f t * (u - 0) ^ 3 / 6 := by
      rw [← hTaylor]
      simpa [Set.uIcc_of_le hu, hfac] using hrem
    -- Bound the remainder term using `hM`.
    have ht3 : |iteratedDeriv 3 f t| ≤ M := hM t
    have hu3 : |(u - 0) ^ 3| = |u| ^ (3 : ℕ) := by simp
    have : |f u - (f 0 + deriv f 0 * u + iteratedDeriv 2 f 0 * (u ^ 2) / 2)|
        ≤ M * |u| ^ (3 : ℕ) / 6 := by
      have habs6 : |(6 : ℝ)| = 6 := by norm_num
      rw [hrem']
      have hnorm :
          |iteratedDeriv 3 f t * (u - 0) ^ 3 / 6| = |iteratedDeriv 3 f t| * |u| ^ (3 : ℕ) / 6 := by
        simp only [sub_zero, abs_div, abs_mul, abs_pow, Nat.abs_ofNat]
      rw [hnorm]
      have hnonneg : (0 : ℝ) ≤ (6 : ℝ) := by norm_num
      have hmul : |iteratedDeriv 3 f t| * |u| ^ (3 : ℕ) ≤ M * |u| ^ (3 : ℕ) := by
        exact mul_le_mul_of_nonneg_right ht3 (by positivity)
      exact div_le_div_of_nonneg_right hmul hnonneg
    simpa [mul_assoc, mul_left_comm, mul_comm] using this

/-- Lagrange form of the order-2 Taylor remainder at `0`: if `|f'''| ≤ M`, then
`|f(u) - (f(0) + f'(0)u + f''(0)u²/2)| ≤ M|u|³/6`. -/
lemma abs_taylor2_le_of_iteratedDeriv3_bound
    {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (M : ℝ) (hM : ∀ x, |iteratedDeriv 3 f x| ≤ M)
    (u : ℝ) :
    |f u - (f 0 + deriv f 0 * u + iteratedDeriv 2 f 0 * (u ^ 2) / 2)|
      ≤ M * |u| ^ (3 : ℕ) / 6 := by
  by_cases hu : 0 ≤ u
  · exact abs_taylor2_le_of_iteratedDeriv3_bound_of_nonneg hf M hM u hu
  · -- Use the nonnegative case on `g(t) = f(-t)` at `-u`.
    have hu' : 0 ≤ -u := by linarith
    let g : ℝ → ℝ := fun t => f (-t)
    have hg : ContDiff ℝ 3 g := hf.comp (by fun_prop)
    have hMg : ∀ x, |iteratedDeriv 3 g x| ≤ M := by
      intro x
      -- `g'''(x) = (-1)^3 * f'''(-x)` so absolute values are equal.
      simp [g, iteratedDeriv_comp_neg, abs_mul, hM (-x)]
    have hnonneg := abs_taylor2_le_of_iteratedDeriv3_bound_of_nonneg (f := g) hg M hMg (-u) hu'
    -- At 0: `g(0)=f(0)`, `g'(0)= -f'(0)`, `g''(0)= f''(0)`.
    have hderiv : deriv g 0 = - deriv f 0 := by
      have : deriv (fun t => f (-t)) 0 = - deriv f (-0) := by
        simpa using deriv_comp_neg (f := f) (x := (0 : ℝ))
      simpa [g] using this
    have hiter2 : iteratedDeriv 2 g 0 = iteratedDeriv 2 f 0 := by
      -- `(-1)^2 = 1`.
      simp [g, iteratedDeriv_comp_neg]
    simpa [g, hderiv, hiter2, abs_neg, pow_two, mul_assoc, mul_left_comm, mul_comm] using hnonneg

/-- The order-2 Taylor remainder at `0` of `u ↦ ψ(a₁ + b₁u) · χ(a₂ + b₂u)` is at most the
third-derivative bound of `abs_iteratedDeriv3_prod_affine_le` times `|u|³/6`. -/
lemma remainder_bound_pointwise_prod_affine
    {ψ χ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (hχ : ContDiff ℝ 3 χ)
    (Aψ0 Aψ1 Aψ2 Mψ : ℝ)
    (hψ0 : ∀ t, |ψ t| ≤ Aψ0)
    (hψ1 : ∀ t, |deriv ψ t| ≤ Aψ1)
    (hψ2 : ∀ t, |iteratedDeriv 2 ψ t| ≤ Aψ2)
    (hψ3 : ∀ t, |iteratedDeriv 3 ψ t| ≤ Mψ)
    (Aχ0 Aχ1 Aχ2 Mχ : ℝ)
    (hχ0 : ∀ t, |χ t| ≤ Aχ0)
    (hχ1 : ∀ t, |deriv χ t| ≤ Aχ1)
    (hχ2 : ∀ t, |iteratedDeriv 2 χ t| ≤ Aχ2)
    (hχ3 : ∀ t, |iteratedDeriv 3 χ t| ≤ Mχ)
    (a1 b1 a2 b2 u : ℝ) :
    |(ψ (a1 + b1 * u) * χ (a2 + b2 * u)) -
        ((ψ a1 * χ a2) +
          (deriv ψ a1 * b1 * χ a2 + ψ a1 * deriv χ a2 * b2) * u +
          ((iteratedDeriv 2 ψ a1 * b1 ^ 2 * χ a2 +
              (2 : ℝ) * (deriv ψ a1 * b1) * (deriv χ a2 * b2) +
              ψ a1 * iteratedDeriv 2 χ a2 * b2 ^ 2) * (u ^ 2) / 2))|
      ≤
        ((Mψ * |b1| ^ (3 : ℕ) * Aχ0) +
          (3 * Aψ2 * |b1| ^ (2 : ℕ) * Aχ1 * |b2|) +
          (3 * Aψ1 * |b1| * Aχ2 * |b2| ^ (2 : ℕ)) +
          (Aψ0 * Mχ * |b2| ^ (3 : ℕ))) * |u| ^ (3 : ℕ) / 6 := by
  -- Apply the order-2 Taylor bound to `f(t) = ψ(a1 + b1 t) χ(a2 + b2 t)`.
  let f : ℝ → ℝ := fun t => ψ (a1 + b1 * t) * χ (a2 + b2 * t)
  have hf : ContDiff ℝ 3 f := by
    have h1 : ContDiff ℝ 3 (fun t => ψ (a1 + b1 * t)) := by
      exact hψ.comp (by fun_prop)
    have h2 : ContDiff ℝ 3 (fun t => χ (a2 + b2 * t)) := by
      exact hχ.comp (by fun_prop)
    simpa [f] using h1.mul h2
  have h3 : ∀ t, |iteratedDeriv 3 f t| ≤
      (Mψ * |b1| ^ (3 : ℕ) * Aχ0) +
        (3 * Aψ2 * |b1| ^ (2 : ℕ) * Aχ1 * |b2|) +
        (3 * Aψ1 * |b1| * Aχ2 * |b2| ^ (2 : ℕ)) +
        (Aψ0 * Mχ * |b2| ^ (3 : ℕ)) := by
    intro t
    simpa [f, mul_assoc, mul_left_comm, mul_comm, add_assoc] using
      abs_iteratedDeriv3_prod_affine_le
        (ψ := ψ) (χ := χ) hψ hχ
        Aψ0 Aψ1 Aψ2 Mψ hψ0 hψ1 hψ2 hψ3
        Aχ0 Aχ1 Aχ2 Mχ hχ0 hχ1 hχ2 hχ3
        a1 b1 a2 b2 t
  have htaylor := abs_taylor2_le_of_iteratedDeriv3_bound (f := f) hf
      ((Mψ * |b1| ^ (3 : ℕ) * Aχ0) +
        (3 * Aψ2 * |b1| ^ (2 : ℕ) * Aχ1 * |b2|) +
        (3 * Aψ1 * |b1| * Aχ2 * |b2| ^ (2 : ℕ)) +
        (Aψ0 * Mχ * |b2| ^ (3 : ℕ))) h3 u
  -- The Taylor coefficients of `f` at `0`, by the product rule and
  -- `iteratedDeriv_affine_comp`.
  have hderiv :
      deriv f 0 = (deriv ψ a1 * b1) * χ a2 + ψ a1 * (deriv χ a2 * b2) := by
    have hdu : deriv (fun t : ℝ => ψ (a1 + b1 * t)) 0 = b1 * deriv ψ a1 := by
      simpa [iteratedDeriv_one, pow_one, mul_assoc, mul_left_comm, mul_comm] using
        (iteratedDeriv_affine_comp (ψ := ψ) hψ 1 (by decide) a1 b1 (0 : ℝ))
    have hdv : deriv (fun t : ℝ => χ (a2 + b2 * t)) 0 = b2 * deriv χ a2 := by
      simpa [iteratedDeriv_one, pow_one, mul_assoc, mul_left_comm, mul_comm] using
        (iteratedDeriv_affine_comp (ψ := χ) hχ 1 (by decide) a2 b2 (0 : ℝ))
    have hmul : deriv f 0 =
        deriv (fun t : ℝ => ψ (a1 + b1 * t)) 0 * χ a2 +
          ψ a1 * deriv (fun t : ℝ => χ (a2 + b2 * t)) 0 := by
      have hduDiff : DifferentiableAt ℝ (fun t : ℝ => ψ (a1 + b1 * t)) 0 := by
        have : ContDiff ℝ 1 (fun t : ℝ => ψ (a1 + b1 * t)) :=
          (hψ.of_le (by norm_num)).comp (by fun_prop)
        exact (this.differentiable (by norm_num)).differentiableAt
      have hdvDiff : DifferentiableAt ℝ (fun t : ℝ => χ (a2 + b2 * t)) 0 := by
        have : ContDiff ℝ 1 (fun t : ℝ => χ (a2 + b2 * t)) :=
          (hχ.of_le (by norm_num)).comp (by fun_prop)
        exact (this.differentiable (by norm_num)).differentiableAt
      change deriv ((fun t : ℝ => ψ (a1 + b1 * t)) * fun t : ℝ => χ (a2 + b2 * t)) 0 =
        deriv (fun t : ℝ => ψ (a1 + b1 * t)) 0 * χ a2 +
          ψ a1 * deriv (fun t : ℝ => χ (a2 + b2 * t)) 0
      simpa [f] using (deriv_mul (c := fun t : ℝ => ψ (a1 + b1 * t))
        (d := fun t : ℝ => χ (a2 + b2 * t)) (x := (0 : ℝ)) hduDiff hdvDiff)
    simp [hmul, hdu, hdv, mul_left_comm, mul_comm]
  have hiter2 :
      iteratedDeriv 2 f 0 =
        (iteratedDeriv 2 ψ a1 * b1 ^ 2) * χ a2 +
          (2 : ℝ) * (deriv ψ a1 * b1) * (deriv χ a2 * b2) +
          ψ a1 * (iteratedDeriv 2 χ a2 * b2 ^ 2) := by
    -- Use `iteratedDeriv_mul` at order 2.
    have hu : ContDiffAt ℝ 2 (fun t : ℝ => ψ (a1 + b1 * t)) 0 :=
      (hψ.of_le (by norm_num)).contDiffAt.comp _ (by fun_prop)
    have hv : ContDiffAt ℝ 2 (fun t : ℝ => χ (a2 + b2 * t)) 0 :=
      (hχ.of_le (by norm_num)).contDiffAt.comp _ (by fun_prop)
    have hmul2 :
        iteratedDeriv 2 f 0 =
          (iteratedDeriv 2 (fun t => ψ (a1 + b1 * t)) 0) * (iteratedDeriv 0 (fun t => χ (a2 + b2 * t)) 0) +
            (2 : ℝ) * (iteratedDeriv 1 (fun t => ψ (a1 + b1 * t)) 0) * (iteratedDeriv 1 (fun t => χ (a2 + b2 * t)) 0) +
            (iteratedDeriv 0 (fun t => ψ (a1 + b1 * t)) 0) * (iteratedDeriv 2 (fun t => χ (a2 + b2 * t)) 0) := by
      change iteratedDeriv 2 ((fun t : ℝ => ψ (a1 + b1 * t)) * fun t : ℝ => χ (a2 + b2 * t)) 0 =
          (iteratedDeriv 2 (fun t => ψ (a1 + b1 * t)) 0) * (iteratedDeriv 0 (fun t => χ (a2 + b2 * t)) 0) +
            (2 : ℝ) * (iteratedDeriv 1 (fun t => ψ (a1 + b1 * t)) 0) * (iteratedDeriv 1 (fun t => χ (a2 + b2 * t)) 0) +
            (iteratedDeriv 0 (fun t => ψ (a1 + b1 * t)) 0) * (iteratedDeriv 2 (fun t => χ (a2 + b2 * t)) 0)
      simpa [f, Finset.sum_range_succ, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
        iteratedDeriv_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm, mul_assoc, mul_left_comm, mul_comm] using
        (iteratedDeriv_mul (n := 2) (f := fun t => ψ (a1 + b1 * t)) (g := fun t => χ (a2 + b2 * t))
          (x := (0 : ℝ)) hu hv)
    have hu0 : iteratedDeriv 0 (fun t => ψ (a1 + b1 * t)) 0 = ψ a1 := by simp
    have hv0 : iteratedDeriv 0 (fun t => χ (a2 + b2 * t)) 0 = χ a2 := by simp
    have hu1 : iteratedDeriv 1 (fun t => ψ (a1 + b1 * t)) 0 = b1 * deriv ψ a1 := by
      simpa [iteratedDeriv_one, pow_one, mul_assoc, mul_left_comm, mul_comm] using
        (iteratedDeriv_affine_comp (ψ := ψ) hψ 1 (by decide) a1 b1 (0 : ℝ))
    have hv1 : iteratedDeriv 1 (fun t => χ (a2 + b2 * t)) 0 = b2 * deriv χ a2 := by
      simpa [iteratedDeriv_one, pow_one, mul_assoc, mul_left_comm, mul_comm] using
        (iteratedDeriv_affine_comp (ψ := χ) hχ 1 (by decide) a2 b2 (0 : ℝ))
    have hu2 : iteratedDeriv 2 (fun t => ψ (a1 + b1 * t)) 0 = b1 ^ (2 : ℕ) * iteratedDeriv 2 ψ a1 := by
      simpa [mul_zero, add_zero, mul_assoc] using
        (iteratedDeriv_affine_comp (ψ := ψ) hψ 2 (by decide) a1 b1 (0 : ℝ))
    have hv2 : iteratedDeriv 2 (fun t => χ (a2 + b2 * t)) 0 = b2 ^ (2 : ℕ) * iteratedDeriv 2 χ a2 := by
      simpa [mul_zero, add_zero, mul_assoc] using
        (iteratedDeriv_affine_comp (ψ := χ) hχ 2 (by decide) a2 b2 (0 : ℝ))
    simp [hmul2, hu0, hv0, hu1, hv1, hu2, hv2, pow_two,
      mul_assoc, mul_left_comm, mul_comm, add_comm]
  have hf0 : f 0 = ψ a1 * χ a2 := by simp [f]
  simpa [f, hf0, hderiv, hiter2, mul_assoc, mul_left_comm, mul_comm, add_assoc] using htaylor

/-! ### Main single-swap lemma (product form) -/

set_option maxHeartbeats 400000 in
/-- **Single-swap bound, product form**: if `X` and `Y` have mean 0 and variance 1 and are each
independent of `(A₁, B₁, A₂, B₂)`, and `ψ, χ` are `C³` with uniformly bounded derivatives of
orders 0 to 3, then
`|E[ψ(A₁ + B₁Y) χ(A₂ + B₂Y)] - E[ψ(A₁ + B₁X) χ(A₂ + B₂X)]| ≤ 1/6 · E[env · (|X|³ + |Y|³)]`,
with `env = Mψ Aχ0 |B₁|³ + 3Aψ2 Aχ1 |B₁|²|B₂| + 3Aψ1 Aχ2 |B₁||B₂|² + Aψ0 Mχ |B₂|³`.
Integrability of the right-hand side and of the first- and second-order Taylor terms is
assumed. -/
theorem singleSwap_bound_affine_prod
    {ψ χ : ℝ → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (hχ : ContDiff ℝ 3 χ)
    (Aψ0 Aψ1 Aψ2 Mψ : ℝ)
    (hψ0 : ∀ t, |ψ t| ≤ Aψ0)
    (hψ1 : ∀ t, |deriv ψ t| ≤ Aψ1)
    (hψ2 : ∀ t, |iteratedDeriv 2 ψ t| ≤ Aψ2)
    (hψ3 : ∀ t, |iteratedDeriv 3 ψ t| ≤ Mψ)
    (Aχ0 Aχ1 Aχ2 Mχ : ℝ)
    (hχ0 : ∀ t, |χ t| ≤ Aχ0)
    (hχ1 : ∀ t, |deriv χ t| ≤ Aχ1)
    (hχ2 : ∀ t, |iteratedDeriv 2 χ t| ≤ Aχ2)
    (hχ3 : ∀ t, |iteratedDeriv 3 χ t| ≤ Mχ)
    (A1 B1 A2 B2 X Y : Ω → ℝ)
    (hX_indep : IndepFun X (fun ω => (A1 ω, B1 ω, A2 ω, B2 ω)) μ)
    (hY_indep : IndepFun Y (fun ω => (A1 ω, B1 ω, A2 ω, B2 ω)) μ)
    (hA1_meas : AEStronglyMeasurable A1 μ)
    (hB1_meas : AEStronglyMeasurable B1 μ)
    (hA2_meas : AEStronglyMeasurable A2 μ)
    (hB2_meas : AEStronglyMeasurable B2 μ)
    (hX_meas : AEStronglyMeasurable X μ)
    (hY_meas : AEStronglyMeasurable Y μ)
    (hx1 : ∫ ω, X ω ∂μ = 0) (hy1 : ∫ ω, Y ω ∂μ = 0)
    (hx2 : ∫ ω, (X ω) ^ 2 ∂μ = 1) (hy2 : ∫ ω, (Y ω) ^ 2 ∂μ = 1)
    (h_int_rhs : Integrable (fun ω =>
      (((Mψ * Aχ0) * (|B1 ω| ^ (3 : ℕ)) +
            (3 * Aψ2 * Aχ1) * (|B1 ω| ^ (2 : ℕ)) * |B2 ω| +
            (3 * Aψ1 * Aχ2) * |B1 ω| * (|B2 ω| ^ (2 : ℕ)) +
            (Aψ0 * Mχ) * (|B2 ω| ^ (3 : ℕ))) *
          ((|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ)))) ) μ)
    (h_int_linX : Integrable (fun ω =>
      ((deriv ψ (A1 ω) * B1 ω) * χ (A2 ω) +
          ψ (A1 ω) * (deriv χ (A2 ω) * B2 ω)) * X ω) μ)
    (h_int_linY : Integrable (fun ω =>
      ((deriv ψ (A1 ω) * B1 ω) * χ (A2 ω) +
          ψ (A1 ω) * (deriv χ (A2 ω) * B2 ω)) * Y ω) μ)
    (h_int_quadX : Integrable (fun ω =>
      ((iteratedDeriv 2 ψ (A1 ω) * (B1 ω) ^ 2) * χ (A2 ω) +
          (2 : ℝ) * (deriv ψ (A1 ω) * B1 ω) * (deriv χ (A2 ω) * B2 ω) +
          ψ (A1 ω) * (iteratedDeriv 2 χ (A2 ω) * (B2 ω) ^ 2)) * (X ω) ^ 2 / 2) μ)
    (h_int_quadY : Integrable (fun ω =>
      ((iteratedDeriv 2 ψ (A1 ω) * (B1 ω) ^ 2) * χ (A2 ω) +
          (2 : ℝ) * (deriv ψ (A1 ω) * B1 ω) * (deriv χ (A2 ω) * B2 ω) +
          ψ (A1 ω) * (iteratedDeriv 2 χ (A2 ω) * (B2 ω) ^ 2)) * (Y ω) ^ 2 / 2) μ) :
    |∫ ω, (ψ (A1 ω + B1 ω * (Y ω)) * χ (A2 ω + B2 ω * (Y ω))) ∂μ
        - ∫ ω, (ψ (A1 ω + B1 ω * (X ω)) * χ (A2 ω + B2 ω * (X ω))) ∂μ|
      ≤
        (1 / 6) *
          ∫ ω,
            ((Mψ * Aχ0) * (|B1 ω| ^ (3 : ℕ)) +
              (3 * Aψ2 * Aχ1) * (|B1 ω| ^ (2 : ℕ)) * |B2 ω| +
              (3 * Aψ1 * Aχ2) * |B1 ω| * (|B2 ω| ^ (2 : ℕ)) +
              (Aψ0 * Mχ) * (|B2 ω| ^ (3 : ℕ))) *
              ((|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ)))
            ∂μ := by
  -- The Taylor coefficients `c0`, `c1`, `c2` of order 0, 1, 2.
  let c0 : Ω → ℝ := fun ω => ψ (A1 ω) * χ (A2 ω)
  let c1 : Ω → ℝ := fun ω =>
    (deriv ψ (A1 ω) * B1 ω) * χ (A2 ω) + ψ (A1 ω) * (deriv χ (A2 ω) * B2 ω)
  let c2 : Ω → ℝ := fun ω =>
    (iteratedDeriv 2 ψ (A1 ω) * (B1 ω) ^ 2) * χ (A2 ω) +
      (2 : ℝ) * (deriv ψ (A1 ω) * B1 ω) * (deriv χ (A2 ω) * B2 ω) +
      ψ (A1 ω) * (iteratedDeriv 2 χ (A2 ω) * (B2 ω) ^ 2)
  let TX : Ω → ℝ := fun ω => c0 ω + c1 ω * X ω + c2 ω * (X ω) ^ 2 / 2
  let TY : Ω → ℝ := fun ω => c0 ω + c1 ω * Y ω + c2 ω * (Y ω) ^ 2 / 2
  let RX : Ω → ℝ := fun ω => ψ (A1 ω + B1 ω * X ω) * χ (A2 ω + B2 ω * X ω) - TX ω
  let RY : Ω → ℝ := fun ω => ψ (A1 ω + B1 ω * Y ω) * χ (A2 ω + B2 ω * Y ω) - TY ω
  have hAψ0 : 0 ≤ Aψ0 := le_trans (by positivity : (0 : ℝ) ≤ |ψ 0|) (hψ0 0)
  have hAψ1 : 0 ≤ Aψ1 := le_trans (by positivity : (0 : ℝ) ≤ |deriv ψ 0|) (hψ1 0)
  have hAψ2 : 0 ≤ Aψ2 := le_trans (by positivity : (0 : ℝ) ≤ |iteratedDeriv 2 ψ 0|) (hψ2 0)
  have hMψ : 0 ≤ Mψ := le_trans (by positivity : (0 : ℝ) ≤ |iteratedDeriv 3 ψ 0|) (hψ3 0)
  have hAχ0 : 0 ≤ Aχ0 := le_trans (by positivity : (0 : ℝ) ≤ |χ 0|) (hχ0 0)
  have hAχ1 : 0 ≤ Aχ1 := le_trans (by positivity : (0 : ℝ) ≤ |deriv χ 0|) (hχ1 0)
  have hAχ2 : 0 ≤ Aχ2 := le_trans (by positivity : (0 : ℝ) ≤ |iteratedDeriv 2 χ 0|) (hχ2 0)
  have hMχ : 0 ≤ Mχ := le_trans (by positivity : (0 : ℝ) ≤ |iteratedDeriv 3 χ 0|) (hχ3 0)
  -- Measurability of coefficients.
  have hψ_cd2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hχ_cd2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  have hderivψ_cont : Continuous (deriv ψ) := continuous_deriv_of_contDiff (f := ψ) hψ_cd2
  have hderivχ_cont : Continuous (deriv χ) := continuous_deriv_of_contDiff (f := χ) hχ_cd2
  have hiter2ψ_cont : Continuous (iteratedDeriv 2 ψ) :=
    hψ.continuous_iteratedDeriv 2 (by norm_num)
  have hiter2χ_cont : Continuous (iteratedDeriv 2 χ) :=
    hχ.continuous_iteratedDeriv 2 (by norm_num)
  have hc0_meas : AEStronglyMeasurable c0 μ := by
    change AEStronglyMeasurable ((fun ω => ψ (A1 ω)) * fun ω => χ (A2 ω)) μ
    exact ((hψ.continuous).comp_aestronglyMeasurable hA1_meas).mul
      ((hχ.continuous).comp_aestronglyMeasurable hA2_meas)
  have hc1_meas : AEStronglyMeasurable c1 μ := by
    have hA1 : AEStronglyMeasurable (fun ω => deriv ψ (A1 ω)) μ :=
      hderivψ_cont.comp_aestronglyMeasurable hA1_meas
    have hA2 : AEStronglyMeasurable (fun ω => deriv χ (A2 ω)) μ :=
      hderivχ_cont.comp_aestronglyMeasurable hA2_meas
    have hψA1 : AEStronglyMeasurable (fun ω => ψ (A1 ω)) μ :=
      (hψ.continuous).comp_aestronglyMeasurable hA1_meas
    have hχA2 : AEStronglyMeasurable (fun ω => χ (A2 ω)) μ :=
      (hχ.continuous).comp_aestronglyMeasurable hA2_meas
    have hleft : AEStronglyMeasurable (fun ω => (deriv ψ (A1 ω) * B1 ω) * χ (A2 ω)) μ :=
      (hA1.mul hB1_meas).mul hχA2
    have hright : AEStronglyMeasurable (fun ω => ψ (A1 ω) * (deriv χ (A2 ω) * B2 ω)) μ :=
      hψA1.mul (hA2.mul hB2_meas)
    convert hleft.add hright using 1
  have hc2_meas : AEStronglyMeasurable c2 μ := by
    have hA1 : AEStronglyMeasurable (fun ω => iteratedDeriv 2 ψ (A1 ω)) μ :=
      hiter2ψ_cont.comp_aestronglyMeasurable hA1_meas
    have hA2 : AEStronglyMeasurable (fun ω => iteratedDeriv 2 χ (A2 ω)) μ :=
      hiter2χ_cont.comp_aestronglyMeasurable hA2_meas
    have hA1d : AEStronglyMeasurable (fun ω => deriv ψ (A1 ω)) μ :=
      hderivψ_cont.comp_aestronglyMeasurable hA1_meas
    have hA2d : AEStronglyMeasurable (fun ω => deriv χ (A2 ω)) μ :=
      hderivχ_cont.comp_aestronglyMeasurable hA2_meas
    have hψA1 : AEStronglyMeasurable (fun ω => ψ (A1 ω)) μ :=
      (hψ.continuous).comp_aestronglyMeasurable hA1_meas
    have hχA2 : AEStronglyMeasurable (fun ω => χ (A2 ω)) μ :=
      (hχ.continuous).comp_aestronglyMeasurable hA2_meas
    have hterm1 : AEStronglyMeasurable (fun ω => (iteratedDeriv 2 ψ (A1 ω) * (B1 ω) ^ 2) * χ (A2 ω)) μ :=
      (hA1.mul (hB1_meas.pow 2)).mul hχA2
    have hterm2 : AEStronglyMeasurable (fun ω =>
        (2 : ℝ) * (deriv ψ (A1 ω) * B1 ω) * (deriv χ (A2 ω) * B2 ω)) μ := by
      have htwo : AEStronglyMeasurable (fun _ : Ω => (2 : ℝ)) μ := aestronglyMeasurable_const
      convert htwo.mul ((hA1d.mul hB1_meas).mul (hA2d.mul hB2_meas)) using 1
      ext ω
      simp [mul_assoc, mul_left_comm, mul_comm]
    have hterm3 : AEStronglyMeasurable (fun ω => ψ (A1 ω) * (iteratedDeriv 2 χ (A2 ω) * (B2 ω) ^ 2)) μ :=
      hψA1.mul (hA2.mul (hB2_meas.pow 2))
    convert hterm1.add (hterm2.add hterm3) using 1
    ext ω
    dsimp [c2]
    ring
  -- The envelope `env` in the bound.
  let env : Ω → ℝ := fun ω =>
    ((Mψ * Aχ0) * (|B1 ω| ^ (3 : ℕ)) +
      (3 * Aψ2 * Aχ1) * (|B1 ω| ^ (2 : ℕ)) * |B2 ω| +
      (3 * Aψ1 * Aχ2) * |B1 ω| * (|B2 ω| ^ (2 : ℕ)) +
      (Aψ0 * Mχ) * (|B2 ω| ^ (3 : ℕ)))
  have henv_nonneg : ∀ ω, 0 ≤ env ω := by
    intro ω
    dsimp [env]
    positivity [hMψ, hAχ0, hAψ2, hAχ1, hAψ1, hAχ2, hAψ0, hMχ]
  have h_int_env3 :
      Integrable (fun ω => env ω * ((|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ)))) μ := by
    simpa [env] using h_int_rhs
  -- Remainder pointwise bounds.
  have hRX_bound : ∀ ω, |RX ω| ≤ env ω * |X ω| ^ (3 : ℕ) / 6 := by
    intro ω
    have := remainder_bound_pointwise_prod_affine
      (ψ := ψ) (χ := χ) hψ hχ
      Aψ0 Aψ1 Aψ2 Mψ hψ0 hψ1 hψ2 hψ3
      Aχ0 Aχ1 Aχ2 Mχ hχ0 hχ1 hχ2 hχ3
      (A1 ω) (B1 ω) (A2 ω) (B2 ω) (X ω)
    simpa [RX, TX, c0, c1, c2, env, pow_two, mul_assoc, mul_left_comm, mul_comm] using this
  have hRY_bound : ∀ ω, |RY ω| ≤ env ω * |Y ω| ^ (3 : ℕ) / 6 := by
    intro ω
    have := remainder_bound_pointwise_prod_affine
      (ψ := ψ) (χ := χ) hψ hχ
      Aψ0 Aψ1 Aψ2 Mψ hψ0 hψ1 hψ2 hψ3
      Aχ0 Aχ1 Aχ2 Mχ hχ0 hχ1 hχ2 hχ3
      (A1 ω) (B1 ω) (A2 ω) (B2 ω) (Y ω)
    simpa [RY, TY, c0, c1, c2, env, pow_two, mul_assoc, mul_left_comm, mul_comm] using this
  -- `∫TY = ∫TX`, by independence and the matched first two moments.
  have h_int_c0 : Integrable c0 μ := by
    refine Integrable.of_bound (μ := μ) hc0_meas (Aψ0 * Aχ0) ?_
    filter_upwards with ω
    have hψA : |ψ (A1 ω)| ≤ Aψ0 := hψ0 (A1 ω)
    have hχA : |χ (A2 ω)| ≤ Aχ0 := hχ0 (A2 ω)
    have : ‖c0 ω‖ ≤ Aψ0 * Aχ0 := by
      simp [c0, Real.norm_eq_abs]
      exact mul_le_mul hψA hχA (by positivity) hAψ0
    simpa using this
  have h_int_c1X : Integrable (fun ω => c1 ω * X ω) μ := by
    simpa [c1] using h_int_linX
  have h_int_c1Y : Integrable (fun ω => c1 ω * Y ω) μ := by
    simpa [c1] using h_int_linY
  have h_int_c2X : Integrable (fun ω => c2 ω * (X ω) ^ 2 / 2) μ := by
    simpa [c2] using h_int_quadX
  have h_int_c2Y : Integrable (fun ω => c2 ω * (Y ω) ^ 2 / 2) μ := by
    simpa [c2] using h_int_quadY
  have hTX_int : Integrable TX μ := by
    exact (h_int_c0.add (h_int_c1X.add h_int_c2X)).congr
      (by filter_upwards with ω; dsimp [TX]; ring)
  have hTY_int : Integrable TY μ := by
    exact (h_int_c0.add (h_int_c1Y.add h_int_c2Y)).congr
      (by filter_upwards with ω; dsimp [TY]; ring)
  -- Remainders are integrable from the pointwise bounds and `h_int_env3`.
  have hRX_int : Integrable RX μ := by
    have hRX_meas : AEStronglyMeasurable RX μ := by
      have : AEStronglyMeasurable (fun ω => ψ (A1 ω + B1 ω * X ω) * χ (A2 ω + B2 ω * X ω)) μ := by
        have hA1BX : AEStronglyMeasurable (fun ω => A1 ω + B1 ω * X ω) μ :=
          hA1_meas.add (hB1_meas.mul hX_meas)
        have hA2BY : AEStronglyMeasurable (fun ω => A2 ω + B2 ω * X ω) μ :=
          hA2_meas.add (hB2_meas.mul hX_meas)
        exact (hψ.continuous.comp_aestronglyMeasurable hA1BX).mul
          (hχ.continuous.comp_aestronglyMeasurable hA2BY)
      exact this.sub hTX_int.aestronglyMeasurable
    have hb : Integrable (fun ω => env ω * ((|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ))) / 6) μ :=
      (h_int_env3.div_const 6)
    refine Integrable.mono' hb hRX_meas ?_
    filter_upwards with ω
    have hx : env ω * |X ω| ^ (3 : ℕ) / 6 ≤ env ω * ((|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ))) / 6 := by
      have hxy : |X ω| ^ (3 : ℕ) ≤ (|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ)) :=
        le_add_of_nonneg_right (by positivity)
      have henv : 0 ≤ env ω := henv_nonneg ω
      have : env ω * |X ω| ^ (3 : ℕ) ≤ env ω * ((|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ))) :=
        mul_le_mul_of_nonneg_left hxy henv
      exact (div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ (6 : ℝ)))
    have : ‖RX ω‖ ≤ env ω * ((|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ))) / 6 := by
      have : |RX ω| ≤ env ω * |X ω| ^ (3 : ℕ) / 6 := hRX_bound ω
      have : |RX ω| ≤ env ω * ((|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ))) / 6 := le_trans this hx
      simpa [Real.norm_eq_abs] using this
    exact this
  have hRY_int : Integrable RY μ := by
    have hRY_meas : AEStronglyMeasurable RY μ := by
      have : AEStronglyMeasurable (fun ω => ψ (A1 ω + B1 ω * Y ω) * χ (A2 ω + B2 ω * Y ω)) μ := by
        have hA1BY : AEStronglyMeasurable (fun ω => A1 ω + B1 ω * Y ω) μ :=
          hA1_meas.add (hB1_meas.mul hY_meas)
        have hA2BY : AEStronglyMeasurable (fun ω => A2 ω + B2 ω * Y ω) μ :=
          hA2_meas.add (hB2_meas.mul hY_meas)
        exact (hψ.continuous.comp_aestronglyMeasurable hA1BY).mul
          (hχ.continuous.comp_aestronglyMeasurable hA2BY)
      exact this.sub hTY_int.aestronglyMeasurable
    have hb : Integrable (fun ω => env ω * ((|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ))) / 6) μ :=
      (h_int_env3.div_const 6)
    refine Integrable.mono' hb hRY_meas ?_
    filter_upwards with ω
    have hy : env ω * |Y ω| ^ (3 : ℕ) / 6 ≤ env ω * ((|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ))) / 6 := by
      have hxy : |Y ω| ^ (3 : ℕ) ≤ (|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ)) :=
        le_add_of_nonneg_left (by positivity)
      have henv : 0 ≤ env ω := henv_nonneg ω
      have : env ω * |Y ω| ^ (3 : ℕ) ≤ env ω * ((|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ))) :=
        mul_le_mul_of_nonneg_left hxy henv
      exact (div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ (6 : ℝ)))
    have : ‖RY ω‖ ≤ env ω * ((|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ))) / 6 := by
      have : |RY ω| ≤ env ω * |Y ω| ^ (3 : ℕ) / 6 := hRY_bound ω
      have : |RY ω| ≤ env ω * ((|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ))) / 6 := le_trans this hy
      simpa [Real.norm_eq_abs] using this
    exact this
  -- Split integrals of `TX` and `TY`.
  have hTX_split :
      ∫ ω, TX ω ∂μ = ∫ ω, c0 ω ∂μ + ∫ ω, c1 ω * X ω ∂μ + ∫ ω, c2 ω * (X ω) ^ 2 / 2 ∂μ := by
    have h12 : Integrable (fun ω => c1 ω * X ω + c2 ω * (X ω) ^ 2 / 2) μ := h_int_c1X.add h_int_c2X
    calc
      ∫ ω, TX ω ∂μ
          = ∫ ω, c0 ω + (c1 ω * X ω + c2 ω * (X ω) ^ 2 / 2) ∂μ := by
              simp [TX, add_assoc]
      _   = ∫ ω, c0 ω ∂μ + ∫ ω, (c1 ω * X ω + c2 ω * (X ω) ^ 2 / 2) ∂μ := by
              simpa using (MeasureTheory.integral_add h_int_c0 h12)
      _   = ∫ ω, c0 ω ∂μ + (∫ ω, c1 ω * X ω ∂μ + ∫ ω, c2 ω * (X ω) ^ 2 / 2 ∂μ) := by
              congr 1
              simpa using (MeasureTheory.integral_add h_int_c1X h_int_c2X)
      _   = ∫ ω, c0 ω ∂μ + ∫ ω, c1 ω * X ω ∂μ + ∫ ω, c2 ω * (X ω) ^ 2 / 2 ∂μ := by
              simp [add_assoc]
  have hTY_split :
      ∫ ω, TY ω ∂μ = ∫ ω, c0 ω ∂μ + ∫ ω, c1 ω * Y ω ∂μ + ∫ ω, c2 ω * (Y ω) ^ 2 / 2 ∂μ := by
    have h12 : Integrable (fun ω => c1 ω * Y ω + c2 ω * (Y ω) ^ 2 / 2) μ := h_int_c1Y.add h_int_c2Y
    calc
      ∫ ω, TY ω ∂μ
          = ∫ ω, c0 ω + (c1 ω * Y ω + c2 ω * (Y ω) ^ 2 / 2) ∂μ := by
              simp [TY, add_assoc]
      _   = ∫ ω, c0 ω ∂μ + ∫ ω, (c1 ω * Y ω + c2 ω * (Y ω) ^ 2 / 2) ∂μ := by
              simpa using (MeasureTheory.integral_add h_int_c0 h12)
      _   = ∫ ω, c0 ω ∂μ + (∫ ω, c1 ω * Y ω ∂μ + ∫ ω, c2 ω * (Y ω) ^ 2 / 2 ∂μ) := by
              congr 1
              simpa using (MeasureTheory.integral_add h_int_c1Y h_int_c2Y)
      _   = ∫ ω, c0 ω ∂μ + ∫ ω, c1 ω * Y ω ∂μ + ∫ ω, c2 ω * (Y ω) ^ 2 / 2 ∂μ := by
              simp [add_assoc]
  -- The tuple `T = (A1, B1, A2, B2)`, independent of `X` and of `Y`.
  let T : Ω → ℝ × ℝ × ℝ × ℝ := fun ω => (A1 ω, B1 ω, A2 ω, B2 ω)
  have hT_X : T ⟂ᵢ[μ] X := by
    simpa [T] using (hX_indep : X ⟂ᵢ[μ] T).symm
  have hT_Y : T ⟂ᵢ[μ] Y := by
    simpa [T] using (hY_indep : Y ⟂ᵢ[μ] T).symm
  -- `c1`, `c2` as functions of `T`.
  let g1 : ℝ × ℝ × ℝ × ℝ → ℝ := fun t =>
    (deriv ψ t.1 * t.2.1) * χ t.2.2.1 + ψ t.1 * (deriv χ t.2.2.1 * t.2.2.2)
  let g2 : ℝ × ℝ × ℝ × ℝ → ℝ := fun t =>
    (iteratedDeriv 2 ψ t.1 * (t.2.1) ^ 2) * χ t.2.2.1 +
      (2 : ℝ) * (deriv ψ t.1 * t.2.1) * (deriv χ t.2.2.1 * t.2.2.2) +
      ψ t.1 * (iteratedDeriv 2 χ t.2.2.1 * (t.2.2.2) ^ 2)
  have hg1 : Measurable g1 := by
    have ma : Measurable (fun t : ℝ × ℝ × ℝ × ℝ => t.1) := measurable_fst
    have mb : Measurable (fun t : ℝ × ℝ × ℝ × ℝ => t.2.1) := measurable_snd.fst
    have mc : Measurable (fun t : ℝ × ℝ × ℝ × ℝ => t.2.2.1) := measurable_snd.snd.fst
    have md : Measurable (fun t : ℝ × ℝ × ℝ × ℝ => t.2.2.2) := measurable_snd.snd.snd
    have mψ : Measurable ψ := hψ.continuous.measurable
    have mχ : Measurable χ := hχ.continuous.measurable
    have mderψ : Measurable (deriv ψ) := hderivψ_cont.measurable
    have mderχ : Measurable (deriv χ) := hderivχ_cont.measurable
    have mψa : Measurable (fun t : ℝ × ℝ × ℝ × ℝ => ψ t.1) := mψ.comp ma
    have mχc : Measurable (fun t : ℝ × ℝ × ℝ × ℝ => χ t.2.2.1) := mχ.comp mc
    have mderψa : Measurable (fun t : ℝ × ℝ × ℝ × ℝ => deriv ψ t.1) := mderψ.comp ma
    have mderχc : Measurable (fun t : ℝ × ℝ × ℝ × ℝ => deriv χ t.2.2.1) := mderχ.comp mc
    have mleft : Measurable (fun t : ℝ × ℝ × ℝ × ℝ => (deriv ψ t.1 * t.2.1) * χ t.2.2.1) :=
      ((mderψa.mul mb).mul mχc)
    have mright : Measurable (fun t : ℝ × ℝ × ℝ × ℝ => ψ t.1 * (deriv χ t.2.2.1 * t.2.2.2)) :=
      (mψa.mul (mderχc.mul md))
    change Measurable
      ((fun t : ℝ × ℝ × ℝ × ℝ =>
          (deriv ψ t.1 * t.2.1) * χ t.2.2.1) +
        fun t => ψ t.1 * (deriv χ t.2.2.1 * t.2.2.2))
    exact mleft.add mright
  have hg2 : Measurable g2 := by
    have ma : Measurable (fun t : ℝ × ℝ × ℝ × ℝ => t.1) := measurable_fst
    have mb : Measurable (fun t : ℝ × ℝ × ℝ × ℝ => t.2.1) := measurable_snd.fst
    have mc : Measurable (fun t : ℝ × ℝ × ℝ × ℝ => t.2.2.1) := measurable_snd.snd.fst
    have md : Measurable (fun t : ℝ × ℝ × ℝ × ℝ => t.2.2.2) := measurable_snd.snd.snd
    have mψa : Measurable (fun t : ℝ × ℝ × ℝ × ℝ => ψ t.1) := (hψ.continuous.measurable).comp ma
    have mχc : Measurable (fun t : ℝ × ℝ × ℝ × ℝ => χ t.2.2.1) := (hχ.continuous.measurable).comp mc
    have mderψa : Measurable (fun t : ℝ × ℝ × ℝ × ℝ => deriv ψ t.1) := hderivψ_cont.measurable.comp ma
    have mderχc : Measurable (fun t : ℝ × ℝ × ℝ × ℝ => deriv χ t.2.2.1) := hderivχ_cont.measurable.comp mc
    -- Stating these `Measurable` facts separately keeps Lean from unfolding `iteratedDeriv`.
    have miterψ : Measurable (iteratedDeriv 2 ψ) := hiter2ψ_cont.measurable
    have miterχ : Measurable (iteratedDeriv 2 χ) := hiter2χ_cont.measurable
    have miterψa :
        Measurable (fun t : ℝ × ℝ × ℝ × ℝ => iteratedDeriv 2 ψ t.1) := miterψ.comp ma
    have miterχc :
        Measurable (fun t : ℝ × ℝ × ℝ × ℝ => iteratedDeriv 2 χ t.2.2.1) := miterχ.comp mc
    have mb2 : Measurable (fun t : ℝ × ℝ × ℝ × ℝ => (t.2.1) ^ (2 : ℕ)) := mb.pow_const 2
    have md2 : Measurable (fun t : ℝ × ℝ × ℝ × ℝ => (t.2.2.2) ^ (2 : ℕ)) := md.pow_const 2
    have mterm1 :
        Measurable (fun t : ℝ × ℝ × ℝ × ℝ =>
          (iteratedDeriv 2 ψ t.1 * (t.2.1) ^ (2 : ℕ)) * χ t.2.2.1) :=
      ((miterψa.mul mb2).mul mχc)
    have mterm2 :
        Measurable (fun t : ℝ × ℝ × ℝ × ℝ =>
          (2 : ℝ) * (deriv ψ t.1 * t.2.1) * (deriv χ t.2.2.1 * t.2.2.2)) := by
      change Measurable
        (((fun _ : ℝ × ℝ × ℝ × ℝ => (2 : ℝ)) *
            fun t => deriv ψ t.1 * t.2.1) *
          fun t => deriv χ t.2.2.1 * t.2.2.2)
      exact (measurable_const.mul (mderψa.mul mb)).mul (mderχc.mul md)
    have mterm3 :
        Measurable (fun t : ℝ × ℝ × ℝ × ℝ =>
          ψ t.1 * (iteratedDeriv 2 χ t.2.2.1 * (t.2.2.2) ^ (2 : ℕ))) :=
      (mψa.mul (miterχc.mul md2))
    have msum : Measurable (fun t : ℝ × ℝ × ℝ × ℝ =>
        ((iteratedDeriv 2 ψ t.1 * (t.2.1) ^ (2 : ℕ)) * χ t.2.2.1) +
          ((2 : ℝ) * (deriv ψ t.1 * t.2.1) * (deriv χ t.2.2.1 * t.2.2.2) +
            (ψ t.1 * (iteratedDeriv 2 χ t.2.2.1 * (t.2.2.2) ^ (2 : ℕ))))) :=
      mterm1.add (mterm2.add mterm3)
    simpa [g2, add_assoc] using msum
  -- Linear terms vanish by independence and mean-zero.
  have hLinX : ∫ ω, c1 ω * X ω ∂μ = 0 := by
    -- `c1 = g1 ∘ T`, and `T ⟂ X`, hence `c1 ⟂ X`.
    have hInd : (c1 ⟂ᵢ[μ] X) := by
      have h' : (fun ω => g1 (T ω)) ⟂ᵢ[μ] (id ∘ X) := hT_X.comp hg1 measurable_id
      simpa [c1, T, g1, Function.comp, id_eq] using h'
    have hfac := IndepFun.integral_mul_eq_mul_integral (μ := μ) (X := c1) (Y := X) hInd hc1_meas hX_meas
    have hfac' :
        ∫ ω, c1 ω * X ω ∂μ = (∫ ω, c1 ω ∂μ) * ∫ ω, X ω ∂μ := by
      simpa [Pi.mul_apply] using hfac
    simp [hfac', hx1]
  have hLinY : ∫ ω, c1 ω * Y ω ∂μ = 0 := by
    have hInd : (c1 ⟂ᵢ[μ] Y) := by
      have h' : (fun ω => g1 (T ω)) ⟂ᵢ[μ] (id ∘ Y) := hT_Y.comp hg1 measurable_id
      simpa [c1, T, g1, Function.comp, id_eq] using h'
    have hfac := IndepFun.integral_mul_eq_mul_integral (μ := μ) (X := c1) (Y := Y) hInd hc1_meas hY_meas
    have hfac' :
        ∫ ω, c1 ω * Y ω ∂μ = (∫ ω, c1 ω ∂μ) * ∫ ω, Y ω ∂μ := by
      simpa [Pi.mul_apply] using hfac
    simp [hfac', hy1]
  -- Quadratic terms factor using variance-one.
  have hQuadX :
      ∫ ω, c2 ω * (X ω) ^ 2 / 2 ∂μ = ∫ ω, c2 ω / 2 ∂μ := by
    have hInd : (c2 ⟂ᵢ[μ] fun ω => (X ω) ^ 2) := by
      -- From `T ⟂ X`, compose `X ↦ X^2`, then compose `T ↦ c2`.
      have hT_X2 : T ⟂ᵢ[μ] (fun ω => (X ω) ^ 2) := by
        have h' : (id ∘ T) ⟂ᵢ[μ] ((fun x : ℝ => x ^ 2) ∘ X) :=
          hT_X.comp measurable_id (by fun_prop : Measurable (fun x : ℝ => x ^ (2 : ℕ)))
        change T ⟂ᵢ[μ] ((fun x : ℝ => x ^ 2) ∘ X)
        exact h'
      have h' : (fun ω => g2 (T ω)) ⟂ᵢ[μ] (id ∘ fun ω => (X ω) ^ 2) :=
        hT_X2.comp hg2 measurable_id
      simpa [c2, T, g2, Function.comp, id_eq] using h'
    have hX2_meas : AEStronglyMeasurable (fun ω => (X ω) ^ 2) μ := hX_meas.pow 2
    have hfac := IndepFun.integral_mul_eq_mul_integral (μ := μ) (X := c2) (Y := fun ω => (X ω) ^ 2)
      hInd hc2_meas hX2_meas
    have hfac' :
        ∫ ω, c2 ω * (X ω) ^ 2 ∂μ = (∫ ω, c2 ω ∂μ) * ∫ ω, (X ω) ^ 2 ∂μ := by
      simpa [Pi.mul_apply] using hfac
    calc
      ∫ ω, c2 ω * (X ω) ^ 2 / 2 ∂μ
          = (∫ ω, c2 ω * (X ω) ^ 2 ∂μ) / 2 := by
              simp [MeasureTheory.integral_div]
      _   = ((∫ ω, c2 ω ∂μ) * ∫ ω, (X ω) ^ 2 ∂μ) / 2 := by
              simp [hfac']
      _   = (∫ ω, c2 ω ∂μ) / 2 := by
              simp [hx2]
      _   = ∫ ω, c2 ω / 2 ∂μ := by
              simp [MeasureTheory.integral_div]
  have hQuadY :
      ∫ ω, c2 ω * (Y ω) ^ 2 / 2 ∂μ = ∫ ω, c2 ω / 2 ∂μ := by
    have hInd : (c2 ⟂ᵢ[μ] fun ω => (Y ω) ^ 2) := by
      have hT_Y2 : T ⟂ᵢ[μ] (fun ω => (Y ω) ^ 2) := by
        have h' : (id ∘ T) ⟂ᵢ[μ] ((fun x : ℝ => x ^ 2) ∘ Y) :=
          hT_Y.comp measurable_id (by fun_prop : Measurable (fun x : ℝ => x ^ (2 : ℕ)))
        change T ⟂ᵢ[μ] ((fun x : ℝ => x ^ 2) ∘ Y)
        exact h'
      have h' : (fun ω => g2 (T ω)) ⟂ᵢ[μ] (id ∘ fun ω => (Y ω) ^ 2) :=
        hT_Y2.comp hg2 measurable_id
      simpa [c2, T, g2, Function.comp, id_eq] using h'
    have hY2_meas : AEStronglyMeasurable (fun ω => (Y ω) ^ 2) μ := hY_meas.pow 2
    have hfac := IndepFun.integral_mul_eq_mul_integral (μ := μ) (X := c2) (Y := fun ω => (Y ω) ^ 2)
      hInd hc2_meas hY2_meas
    have hfac' :
        ∫ ω, c2 ω * (Y ω) ^ 2 ∂μ = (∫ ω, c2 ω ∂μ) * ∫ ω, (Y ω) ^ 2 ∂μ := by
      simpa [Pi.mul_apply] using hfac
    calc
      ∫ ω, c2 ω * (Y ω) ^ 2 / 2 ∂μ
          = (∫ ω, c2 ω * (Y ω) ^ 2 ∂μ) / 2 := by
              simp [MeasureTheory.integral_div]
      _   = ((∫ ω, c2 ω ∂μ) * ∫ ω, (Y ω) ^ 2 ∂μ) / 2 := by
              simp [hfac']
      _   = (∫ ω, c2 ω ∂μ) / 2 := by
              simp [hy2]
      _   = ∫ ω, c2 ω / 2 ∂μ := by
              simp [MeasureTheory.integral_div]
  have hT_eq : ∫ ω, TY ω ∂μ = ∫ ω, TX ω ∂μ := by
    simp [hTY_split, hTX_split, hLinX, hLinY, hQuadX, hQuadY]
  -- Split `ψ*χ` as `R + T` for `X` and `Y`.
  have hψX_split :
      ∫ ω, (ψ (A1 ω + B1 ω * X ω) * χ (A2 ω + B2 ω * X ω)) ∂μ =
        ∫ ω, RX ω ∂μ + ∫ ω, TX ω ∂μ := by
    have hrw : (fun ω => ψ (A1 ω + B1 ω * X ω) * χ (A2 ω + B2 ω * X ω)) = fun ω => RX ω + TX ω := by
      funext ω
      simp [RX, TX]
    rw [hrw, MeasureTheory.integral_add hRX_int hTX_int]
  have hψY_split :
      ∫ ω, (ψ (A1 ω + B1 ω * Y ω) * χ (A2 ω + B2 ω * Y ω)) ∂μ =
        ∫ ω, RY ω ∂μ + ∫ ω, TY ω ∂μ := by
    have hrw : (fun ω => ψ (A1 ω + B1 ω * Y ω) * χ (A2 ω + B2 ω * Y ω)) = fun ω => RY ω + TY ω := by
      funext ω
      simp [RY, TY]
    rw [hrw, MeasureTheory.integral_add hRY_int hTY_int]
  -- Reduce the main difference to the remainder difference.
  have hdiff :
      (∫ ω, (ψ (A1 ω + B1 ω * (Y ω)) * χ (A2 ω + B2 ω * (Y ω))) ∂μ
        - ∫ ω, (ψ (A1 ω + B1 ω * (X ω)) * χ (A2 ω + B2 ω * (X ω))) ∂μ)
        =
        (∫ ω, RY ω ∂μ - ∫ ω, RX ω ∂μ) := by
    rw [hψY_split, hψX_split]
    have hTXTY : ∫ ω, TY ω ∂μ = ∫ ω, TX ω ∂μ := hT_eq
    calc
      (∫ ω, RY ω ∂μ + ∫ ω, TY ω ∂μ) - (∫ ω, RX ω ∂μ + ∫ ω, TX ω ∂μ)
          = (∫ ω, RY ω ∂μ - ∫ ω, RX ω ∂μ) + (∫ ω, TY ω ∂μ - ∫ ω, TX ω ∂μ) := by
              ring
      _   = (∫ ω, RY ω ∂μ - ∫ ω, RX ω ∂μ) := by
              simp [hTXTY]
  -- Bound the remainder difference by integrating the pointwise bounds.
  have hR_bound :
      |∫ ω, RY ω ∂μ - ∫ ω, RX ω ∂μ|
        ≤ (1 / 6) * ∫ ω, env ω * ((|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ))) ∂μ := by
    have htri :
        |∫ ω, RY ω ∂μ - ∫ ω, RX ω ∂μ| ≤ ∫ ω, |RY ω| ∂μ + ∫ ω, |RX ω| ∂μ := by
      have hsub :
          (∫ ω, RY ω ∂μ - ∫ ω, RX ω ∂μ) = ∫ ω, (RY ω - RX ω) ∂μ := by
        symm
        simpa using (MeasureTheory.integral_sub hRY_int hRX_int)
      have habs :
          |∫ ω, (RY ω - RX ω) ∂μ| ≤ ∫ ω, |RY ω - RX ω| ∂μ := by
        simpa using
          (MeasureTheory.abs_integral_le_integral_abs (μ := μ) (f := fun ω => RY ω - RX ω))
      have hgi : Integrable (fun ω => |RY ω| + |RX ω|) μ := hRY_int.abs.add hRX_int.abs
      have hle :
          ∫ ω, |RY ω - RX ω| ∂μ ≤ ∫ ω, (|RY ω| + |RX ω|) ∂μ := by
        refine MeasureTheory.integral_mono_of_nonneg ?_ hgi ?_
        · exact Filter.Eventually.of_forall (fun ω => by positivity)
        · exact Filter.Eventually.of_forall (fun ω => by
            simpa [sub_eq_add_neg] using (abs_add_le (RY ω) (-RX ω)))
      have hadd :
          ∫ ω, (|RY ω| + |RX ω|) ∂μ = ∫ ω, |RY ω| ∂μ + ∫ ω, |RX ω| ∂μ := by
        simpa using (MeasureTheory.integral_add hRY_int.abs hRX_int.abs)
      have : |∫ ω, RY ω ∂μ - ∫ ω, RX ω ∂μ| ≤ ∫ ω, |RY ω| ∂μ + ∫ ω, |RX ω| ∂μ := by
        rw [hsub]
        exact le_trans habs (by simpa [hadd] using hle)
      exact this
    have hintSum : Integrable (fun ω => env ω * ((|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ)))) μ :=
      h_int_env3
    have henv_meas : AEStronglyMeasurable env μ := by
      have hB1abs : AEStronglyMeasurable (fun ω => |B1 ω|) μ :=
        continuous_abs.comp_aestronglyMeasurable hB1_meas
      have hB2abs : AEStronglyMeasurable (fun ω => |B2 ω|) μ :=
        continuous_abs.comp_aestronglyMeasurable hB2_meas
      have ht1 : AEStronglyMeasurable (fun ω => (Mψ * Aχ0) * (|B1 ω| ^ (3 : ℕ))) μ :=
        (hB1abs.pow 3).const_mul (Mψ * Aχ0)
      have ht2 :
          AEStronglyMeasurable (fun ω => (3 * Aψ2 * Aχ1) * (|B1 ω| ^ (2 : ℕ)) * |B2 ω|) μ := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          ((hB1abs.pow 2).mul hB2abs).const_mul (3 * Aψ2 * Aχ1)
      have ht3 :
          AEStronglyMeasurable (fun ω => (3 * Aψ1 * Aχ2) * |B1 ω| * (|B2 ω| ^ (2 : ℕ))) μ := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (hB1abs.mul (hB2abs.pow 2)).const_mul (3 * Aψ1 * Aχ2)
      have ht4 : AEStronglyMeasurable (fun ω => (Aψ0 * Mχ) * (|B2 ω| ^ (3 : ℕ))) μ :=
        (hB2abs.pow 3).const_mul (Aψ0 * Mχ)
      convert ht1.add (ht2.add (ht3.add ht4)) using 1
      ext ω
      dsimp [env]
      ring_nf
    have hXabs : AEStronglyMeasurable (fun ω => |X ω|) μ :=
      continuous_abs.comp_aestronglyMeasurable hX_meas
    have hYabs : AEStronglyMeasurable (fun ω => |Y ω|) μ :=
      continuous_abs.comp_aestronglyMeasurable hY_meas
    have hintX : Integrable (fun ω => env ω * |X ω| ^ (3 : ℕ)) μ := by
      have hmeas : AEStronglyMeasurable (fun ω => env ω * |X ω| ^ (3 : ℕ)) μ :=
        henv_meas.mul (hXabs.pow 3)
      refine Integrable.mono' hintSum hmeas ?_
      filter_upwards with ω
      have henv : 0 ≤ env ω := henv_nonneg ω
      have hxnonneg : 0 ≤ |X ω| ^ (3 : ℕ) := by positivity
      have hle : |X ω| ^ (3 : ℕ) ≤ (|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ)) :=
        le_add_of_nonneg_right (by positivity)
      have hmul :
          env ω * |X ω| ^ (3 : ℕ) ≤ env ω * ((|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ))) :=
        mul_le_mul_of_nonneg_left hle henv
      have hnorm : ‖env ω * |X ω| ^ (3 : ℕ)‖ = env ω * |X ω| ^ (3 : ℕ) :=
        Real.norm_of_nonneg (mul_nonneg henv hxnonneg)
      simpa [hnorm] using hmul
    have hintY : Integrable (fun ω => env ω * |Y ω| ^ (3 : ℕ)) μ := by
      have hmeas : AEStronglyMeasurable (fun ω => env ω * |Y ω| ^ (3 : ℕ)) μ :=
        henv_meas.mul (hYabs.pow 3)
      refine Integrable.mono' hintSum hmeas ?_
      filter_upwards with ω
      have henv : 0 ≤ env ω := henv_nonneg ω
      have hynonneg : 0 ≤ |Y ω| ^ (3 : ℕ) := by positivity
      have hle : |Y ω| ^ (3 : ℕ) ≤ (|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ)) :=
        le_add_of_nonneg_left (by positivity)
      have hmul :
          env ω * |Y ω| ^ (3 : ℕ) ≤ env ω * ((|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ))) :=
        mul_le_mul_of_nonneg_left hle henv
      have hnorm : ‖env ω * |Y ω| ^ (3 : ℕ)‖ = env ω * |Y ω| ^ (3 : ℕ) :=
        Real.norm_of_nonneg (mul_nonneg henv hynonneg)
      simpa [hnorm] using hmul
    have hintXdiv : Integrable (fun ω => env ω * |X ω| ^ (3 : ℕ) / 6) μ := hintX.div_const 6
    have hintYdiv : Integrable (fun ω => env ω * |Y ω| ^ (3 : ℕ) / 6) μ := hintY.div_const 6
    have hRY' : ∫ ω, |RY ω| ∂μ ≤ ∫ ω, env ω * |Y ω| ^ (3 : ℕ) / 6 ∂μ := by
      refine MeasureTheory.integral_mono_of_nonneg ?_ hintYdiv ?_
      · exact Filter.Eventually.of_forall (fun ω => by positivity)
      · exact Filter.Eventually.of_forall (fun ω => hRY_bound ω)
    have hRX' : ∫ ω, |RX ω| ∂μ ≤ ∫ ω, env ω * |X ω| ^ (3 : ℕ) / 6 ∂μ := by
      refine MeasureTheory.integral_mono_of_nonneg ?_ hintXdiv ?_
      · exact Filter.Eventually.of_forall (fun ω => by positivity)
      · exact Filter.Eventually.of_forall (fun ω => hRX_bound ω)
    have hsum :
        ∫ ω, env ω * |Y ω| ^ (3 : ℕ) / 6 ∂μ + ∫ ω, env ω * |X ω| ^ (3 : ℕ) / 6 ∂μ =
          (1 / 6) * ∫ ω, env ω * ((|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ))) ∂μ := by
      calc
        ∫ ω, env ω * |Y ω| ^ (3 : ℕ) / 6 ∂μ + ∫ ω, env ω * |X ω| ^ (3 : ℕ) / 6 ∂μ
            = ∫ ω, (env ω * |Y ω| ^ (3 : ℕ) / 6 + env ω * |X ω| ^ (3 : ℕ) / 6) ∂μ := by
                symm; exact MeasureTheory.integral_add hintYdiv hintXdiv
        _   = ∫ ω, (env ω * ((|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ)))) / 6 ∂μ := by
                have hfun :
                    (fun ω => env ω * |Y ω| ^ (3 : ℕ) / 6 + env ω * |X ω| ^ (3 : ℕ) / 6) =
                      fun ω => (env ω * ((|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ)))) / 6 := by
                  funext ω
                  ring
                simp [hfun]
        _   = (1 / 6) * ∫ ω, env ω * ((|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ))) ∂μ := by
                have hdiv :
                    (∫ ω, (env ω * ((|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ)))) / 6 ∂μ) =
                      (∫ ω, env ω * ((|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ))) ∂μ) / 6 := by
                  simp [MeasureTheory.integral_div]
                rw [hdiv]
                simp [div_eq_mul_inv, mul_comm]
    calc |∫ ω, RY ω ∂μ - ∫ ω, RX ω ∂μ|
        ≤ ∫ ω, |RY ω| ∂μ + ∫ ω, |RX ω| ∂μ := htri
      _ ≤ ∫ ω, env ω * |Y ω| ^ (3 : ℕ) / 6 ∂μ + ∫ ω, env ω * |X ω| ^ (3 : ℕ) / 6 ∂μ :=
          add_le_add hRY' hRX'
      _ = (1 / 6) * ∫ ω, env ω * ((|X ω| ^ (3 : ℕ)) + (|Y ω| ^ (3 : ℕ))) ∂μ := by
          simp [hsum]
  rw [hdiff] at *
  simpa [env, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using hR_bound

/-! ### Specialization: swap one coordinate in two multilinear polynomials (product test) -/

/-- `singleSwap_bound_affine_prod` for two multilinear polynomials `p1`, `p2` split along the
coordinate `k`: replacing `x k` by `y k` in both changes `E[ψ(p1) χ(p2)]` by at most
`1/6 · E[env · (|x k|³ + |y k|³)]`, with `B₁ = polySplitB p1 k x` and `B₂ = polySplitB p2 k x` in
the envelope. The hypothesis `_hxy` is not used. -/
theorem singleSwap_bound_poly_prod
    {n : ℕ} (p1 p2 : MultilinearPoly n) (k : Fin n)
    (x y : Fin n → Ω → ℝ)
    (_hxy : ∀ i, i ≠ k → x i = y i)
    (h_indep_x : IndepFun (x k) (fun ω =>
      (polySplitA p1 k (fun i => x i ω), polySplitB p1 k (fun i => x i ω),
       polySplitA p2 k (fun i => x i ω), polySplitB p2 k (fun i => x i ω))) μ)
    (h_indep_y : IndepFun (y k) (fun ω =>
      (polySplitA p1 k (fun i => x i ω), polySplitB p1 k (fun i => x i ω),
       polySplitA p2 k (fun i => x i ω), polySplitB p2 k (fun i => x i ω))) μ)
    (hx_meas : ∀ i, AEStronglyMeasurable (x i) μ)
    (hy_meas : AEStronglyMeasurable (y k) μ)
    (hx1 : ∫ ω, x k ω ∂μ = 0) (hy1 : ∫ ω, y k ω ∂μ = 0)
    (hx2 : ∫ ω, (x k ω) ^ 2 ∂μ = 1) (hy2 : ∫ ω, (y k ω) ^ 2 ∂μ = 1)
    {ψ χ : ℝ → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (hχ : ContDiff ℝ 3 χ)
    (Aψ0 Aψ1 Aψ2 Mψ : ℝ)
    (hψ0 : ∀ t, |ψ t| ≤ Aψ0)
    (hψ1 : ∀ t, |deriv ψ t| ≤ Aψ1)
    (hψ2 : ∀ t, |iteratedDeriv 2 ψ t| ≤ Aψ2)
    (hψ3 : ∀ t, |iteratedDeriv 3 ψ t| ≤ Mψ)
    (Aχ0 Aχ1 Aχ2 Mχ : ℝ)
    (hχ0 : ∀ t, |χ t| ≤ Aχ0)
    (hχ1 : ∀ t, |deriv χ t| ≤ Aχ1)
    (hχ2 : ∀ t, |iteratedDeriv 2 χ t| ≤ Aχ2)
    (hχ3 : ∀ t, |iteratedDeriv 3 χ t| ≤ Mχ)
    (h_int_rhs : Integrable (fun ω =>
      (((Mψ * Aχ0) * (|polySplitB p1 k (fun i => x i ω)| ^ (3 : ℕ)) +
            (3 * Aψ2 * Aχ1) * (|polySplitB p1 k (fun i => x i ω)| ^ (2 : ℕ)) *
              |polySplitB p2 k (fun i => x i ω)| +
            (3 * Aψ1 * Aχ2) * |polySplitB p1 k (fun i => x i ω)| *
              (|polySplitB p2 k (fun i => x i ω)| ^ (2 : ℕ)) +
            (Aψ0 * Mχ) * (|polySplitB p2 k (fun i => x i ω)| ^ (3 : ℕ))) *
          ((|x k ω| ^ (3 : ℕ)) + (|y k ω| ^ (3 : ℕ)))) ) μ)
    (h_int_linX : Integrable (fun ω =>
      ((deriv ψ (polySplitA p1 k (fun i => x i ω)) * polySplitB p1 k (fun i => x i ω)) *
            χ (polySplitA p2 k (fun i => x i ω)) +
          ψ (polySplitA p1 k (fun i => x i ω)) *
            (deriv χ (polySplitA p2 k (fun i => x i ω)) * polySplitB p2 k (fun i => x i ω))) *
        x k ω) μ)
    (h_int_linY : Integrable (fun ω =>
      ((deriv ψ (polySplitA p1 k (fun i => x i ω)) * polySplitB p1 k (fun i => x i ω)) *
            χ (polySplitA p2 k (fun i => x i ω)) +
          ψ (polySplitA p1 k (fun i => x i ω)) *
            (deriv χ (polySplitA p2 k (fun i => x i ω)) * polySplitB p2 k (fun i => x i ω))) *
        y k ω) μ)
    (h_int_quadX : Integrable (fun ω =>
      ((iteratedDeriv 2 ψ (polySplitA p1 k (fun i => x i ω)) *
              (polySplitB p1 k (fun i => x i ω)) ^ 2) *
            χ (polySplitA p2 k (fun i => x i ω)) +
          (2 : ℝ) *
            (deriv ψ (polySplitA p1 k (fun i => x i ω)) * polySplitB p1 k (fun i => x i ω)) *
              (deriv χ (polySplitA p2 k (fun i => x i ω)) * polySplitB p2 k (fun i => x i ω)) +
          ψ (polySplitA p1 k (fun i => x i ω)) *
            (iteratedDeriv 2 χ (polySplitA p2 k (fun i => x i ω)) *
              (polySplitB p2 k (fun i => x i ω)) ^ 2)) *
        (x k ω) ^ 2 / 2) μ)
    (h_int_quadY : Integrable (fun ω =>
      ((iteratedDeriv 2 ψ (polySplitA p1 k (fun i => x i ω)) *
              (polySplitB p1 k (fun i => x i ω)) ^ 2) *
            χ (polySplitA p2 k (fun i => x i ω)) +
          (2 : ℝ) *
            (deriv ψ (polySplitA p1 k (fun i => x i ω)) * polySplitB p1 k (fun i => x i ω)) *
              (deriv χ (polySplitA p2 k (fun i => x i ω)) * polySplitB p2 k (fun i => x i ω)) +
          ψ (polySplitA p1 k (fun i => x i ω)) *
            (iteratedDeriv 2 χ (polySplitA p2 k (fun i => x i ω)) *
              (polySplitB p2 k (fun i => x i ω)) ^ 2)) *
        (y k ω) ^ 2 / 2) μ) :
    |∫ ω, (ψ (p1.eval (fun i =>
            (fun j => if j = k then y j ω else x j ω) i)) *
          χ (p2.eval (fun i =>
            (fun j => if j = k then y j ω else x j ω) i))) ∂μ
        - ∫ ω, (ψ (p1.eval (fun i => x i ω)) * χ (p2.eval (fun i => x i ω))) ∂μ|
      ≤
        (1 / 6) *
          ∫ ω,
            ((Mψ * Aχ0) * (|polySplitB p1 k (fun i => x i ω)| ^ (3 : ℕ)) +
              (3 * Aψ2 * Aχ1) * (|polySplitB p1 k (fun i => x i ω)| ^ (2 : ℕ)) *
                |polySplitB p2 k (fun i => x i ω)| +
              (3 * Aψ1 * Aχ2) * |polySplitB p1 k (fun i => x i ω)| *
                (|polySplitB p2 k (fun i => x i ω)| ^ (2 : ℕ)) +
              (Aψ0 * Mχ) * (|polySplitB p2 k (fun i => x i ω)| ^ (3 : ℕ))) *
              ((|x k ω| ^ (3 : ℕ)) + (|y k ω| ^ (3 : ℕ)))
            ∂μ := by
  classical
  let A1 : Ω → ℝ := fun ω => polySplitA p1 k (fun i => x i ω)
  let B1 : Ω → ℝ := fun ω => polySplitB p1 k (fun i => x i ω)
  let A2 : Ω → ℝ := fun ω => polySplitA p2 k (fun i => x i ω)
  let B2 : Ω → ℝ := fun ω => polySplitB p2 k (fun i => x i ω)
  let X : Ω → ℝ := fun ω => x k ω
  let Y : Ω → ℝ := fun ω => y k ω

  have hx_eval1 : ∀ ω, p1.eval (fun i => x i ω) = A1 ω + B1 ω * X ω := by
    intro ω
    have := polySplit_eval (p := p1) (k := k) (x := fun i => x i ω)
    simpa [A1, B1, X, mul_assoc, mul_left_comm, mul_comm] using this
  have hx_eval2 : ∀ ω, p2.eval (fun i => x i ω) = A2 ω + B2 ω * X ω := by
    intro ω
    have := polySplit_eval (p := p2) (k := k) (x := fun i => x i ω)
    simpa [A2, B2, X, mul_assoc, mul_left_comm, mul_comm] using this

  have hy_eval1 : ∀ ω, p1.eval (fun i => (fun j => if j = k then y j ω else x j ω) i) =
      A1 ω + B1 ω * Y ω := by
    intro ω
    have hoff : ∀ i, i ≠ k → (fun j => if j = k then y j ω else x j ω) i = x i ω := by
      intro i hik; simp [hik]
    have hA :
        polySplitA p1 k (fun i => (fun j => if j = k then y j ω else x j ω) i) =
          polySplitA p1 k (fun i => x i ω) := by
      exact polySplitA_congr_of_eq_off (p := p1) (k := k) hoff
    have hB :
        polySplitB p1 k (fun i => (fun j => if j = k then y j ω else x j ω) i) =
          polySplitB p1 k (fun i => x i ω) := by
      exact polySplitB_congr_of_eq_off (p := p1) (k := k) hoff
    have := polySplit_eval (p := p1) (k := k) (x := fun i => (fun j => if j = k then y j ω else x j ω) i)
    simpa [A1, B1, Y, hA, hB, mul_assoc, mul_left_comm, mul_comm] using this
  have hy_eval2 : ∀ ω, p2.eval (fun i => (fun j => if j = k then y j ω else x j ω) i) =
      A2 ω + B2 ω * Y ω := by
    intro ω
    have hoff : ∀ i, i ≠ k → (fun j => if j = k then y j ω else x j ω) i = x i ω := by
      intro i hik; simp [hik]
    have hA :
        polySplitA p2 k (fun i => (fun j => if j = k then y j ω else x j ω) i) =
          polySplitA p2 k (fun i => x i ω) := by
      exact polySplitA_congr_of_eq_off (p := p2) (k := k) hoff
    have hB :
        polySplitB p2 k (fun i => (fun j => if j = k then y j ω else x j ω) i) =
          polySplitB p2 k (fun i => x i ω) := by
      exact polySplitB_congr_of_eq_off (p := p2) (k := k) hoff
    have := polySplit_eval (p := p2) (k := k) (x := fun i => (fun j => if j = k then y j ω else x j ω) i)
    simpa [A2, B2, Y, hA, hB, mul_assoc, mul_left_comm, mul_comm] using this

  have hA1_meas : AEStronglyMeasurable A1 μ := by
    classical
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ ?_
    intro S _
    refine (aestronglyMeasurable_const.mul ?_)
    exact Finset.aestronglyMeasurable_fun_prod S (fun i _ => hx_meas i)
  have hB1_meas : AEStronglyMeasurable B1 μ := by
    classical
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ ?_
    intro S _
    refine (aestronglyMeasurable_const.mul ?_)
    exact Finset.aestronglyMeasurable_fun_prod (S.erase k) (fun i _ => hx_meas i)
  have hA2_meas : AEStronglyMeasurable A2 μ := by
    classical
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ ?_
    intro S _
    refine (aestronglyMeasurable_const.mul ?_)
    exact Finset.aestronglyMeasurable_fun_prod S (fun i _ => hx_meas i)
  have hB2_meas : AEStronglyMeasurable B2 μ := by
    classical
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ ?_
    intro S _
    refine (aestronglyMeasurable_const.mul ?_)
    exact Finset.aestronglyMeasurable_fun_prod (S.erase k) (fun i _ => hx_meas i)
  have hX_meas : AEStronglyMeasurable X μ := hx_meas k
  have hY_meas : AEStronglyMeasurable Y μ := hy_meas

  have hX_indep : IndepFun X (fun ω => (A1 ω, B1 ω, A2 ω, B2 ω)) μ := by
    simpa [A1, B1, A2, B2, X] using h_indep_x
  have hY_indep : IndepFun Y (fun ω => (A1 ω, B1 ω, A2 ω, B2 ω)) μ := by
    simpa [A1, B1, A2, B2, Y] using h_indep_y

  have hcore :=
    singleSwap_bound_affine_prod (μ := μ) (ψ := ψ) (χ := χ)
      hψ hχ
      Aψ0 Aψ1 Aψ2 Mψ hψ0 hψ1 hψ2 hψ3
      Aχ0 Aχ1 Aχ2 Mχ hχ0 hχ1 hχ2 hχ3
      A1 B1 A2 B2 X Y
      hX_indep hY_indep
      hA1_meas hB1_meas hA2_meas hB2_meas hX_meas hY_meas
      hx1 hy1 hx2 hy2
      (by
        simpa [A1, B1, A2, B2, X, Y] using h_int_rhs)
      (by simpa [A1, B1, A2, B2, X] using h_int_linX)
      (by simpa [A1, B1, A2, B2, Y] using h_int_linY)
      (by simpa [A1, B1, A2, B2, X] using h_int_quadX)
      (by simpa [A1, B1, A2, B2, Y] using h_int_quadY)

  simpa [hx_eval1, hx_eval2, hy_eval1, hy_eval2, A1, B1, A2, B2, X, Y, abs_sub_comm] using hcore

end Lindeberg

end
