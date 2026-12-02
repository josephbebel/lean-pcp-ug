import UniqueGames.EldanMoshkovitz.Sphere.Moments

/-!
# The defect functional `Q_k(f)` and the final step of §6.3

Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games* (ECCC TR20-093),
§6.1 defines

`Q(f) = Q_k(f) := 𝔼_{θ ∼ σ} ‖P_{θ^⊥}(b_k(f;θ) − b_k(f))‖²_HS`,

and Theorem 6.1 asserts `Q_k(f) = O_k(1/n²)` for `0`-homogeneous `f`. §6.3 proves it by first
establishing the pointwise estimate

`‖P_{θ^⊥}(b_k(f;θ) − b_k(f))‖²_HS ≤ C_k (θ₁⁴ + 1/n²)`

and then concluding with "Since `𝔼 θ₁⁴ = O(1/n²)`, taking expectation over `θ` establishes (17)".

This file formalizes that concluding step:

* `UniqueGames.EldanMoshkovitz.hsNormSqDefect`: the integrand `‖P_{θ^⊥}(b_k(f;θ) − b_k(f))‖²_HS`,
  written entrywise as a sum of squares (so it is nonnegative);
* `UniqueGames.EldanMoshkovitz.Qk`: the functional `Q_k(f)`;
* `UniqueGames.EldanMoshkovitz.Qk_le_of_pointwise`: a pointwise bound `C·(θ_l⁴ + 1/n²)`
  integrates to `Q_k(f) ≤ 4C/n²`, using the fourth moment `∫ θ_l⁴ dσ = 3/(n(n+2)) ≤ 3/n²`
  (`integral_pow_four_sphereLaw`);
* Bernoulli's inequality `1 − (1−t)^α ≤ α t` and its squared forms, used for the heat-semigroup
  factor of §6.3.

The pointwise estimate itself is not proved here; the resulting bound on `Q_k(f)` is proved in
`UniqueGames.EldanMoshkovitz.ConcentrationAnalytic`.

## Integrability

`hsNormSqDefect` is a finite sum of squares, hence nonnegative, so the pointwise bound together
with a.e. strong measurability gives integrability (`Integrable.mono'`). No separate
integrability hypothesis is needed, and `Qk` is the integral of an integrable function rather than
the junk value `0` of a non-integrable one.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian.Hermite

noncomputable section

variable {n : ℕ}

/-- `‖P_{θ^⊥}(b_k(f;θ) − b_k(f))‖²_HS`, the integrand of the paper's `Q_k(f)`, written
entrywise.  By `UniqueGames.EldanMoshkovitz.applyTensor_sub_barycenter` the tensor being measured is
`b_k(f∘P_{θ^⊥} − f_θ)`. -/
def hsNormSqDefect (k : ℕ) (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ) : ℝ :=
  ∑ I : Fin k → Fin n,
    (applyTensor (projPerpMatrix θ) (barycenterHyperplane k θ f) I
      - applyTensor (projPerpMatrix θ) (barycenter k f) I) ^ 2

lemma hsNormSqDefect_nonneg (k : ℕ) (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ) :
    0 ≤ hsNormSqDefect k f θ :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- **The defect is the squared HS norm of a difference of barycenters.** By equation (15) of the
paper and `applyTensor_barycenterHyperplane`, `P_{θ^⊥}(b_k(f;θ) − b_k(f))` is
`b_k(f∘P_{θ^⊥}) − b_k(f_θ)`; this lemma states the corresponding identity for the squared HS
norm. -/
theorem hsNormSqDefect_eq_sum_barycenter_sub {k : ℕ} {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1)
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f)
    (hfP : ∀ α : Fin n → ℕ, Integrable (fun x => restrictPerp θ f x
      * Gaussian.hermiteMulti (n := n) α (projPerpMatrix θ *ᵥ x)) (gaussianPi n))
    (hfRint : ∀ α : Fin n → ℕ,
      Integrable (fun x => restrictPerp θ f x * Gaussian.hermiteMulti (n := n) α x) (gaussianPi n))
    (hfint : ∀ α : Fin n → ℕ, Integrable (fun x => f x * Gaussian.hermiteMulti (n := n) α x) (gaussianPi n))
    (hfPint : ∀ I : Fin k → Fin n,
      Integrable (fun x => f x * (applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I))
        (gaussianPi n))
    (hm : ∀ α : Fin n → ℕ,
      Integrable (fun x => marginal θ f x * Gaussian.hermiteMulti (n := n) α x) (gaussianPi n)) :
    hsNormSqDefect k f θ
      = ∑ I : Fin k → Fin n,
          (barycenter k (restrictPerp θ f) I - barycenter k (marginal θ f) I) ^ 2 := by
  have h := applyTensor_sub_barycenter (k := k) hθ hf hfP hfRint hfint hfPint hm
  rw [hsNormSqDefect]
  exact Finset.sum_congr rfl (fun I _ => by rw [congrFun h I])

/-- **The paper's `Q_k(f) = 𝔼_{θ ∼ σ} ‖P_{θ^⊥}(b_k(f;θ) − b_k(f))‖²_HS`.** -/
def Qk (k : ℕ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ θ, hsNormSqDefect k f θ ∂(sphereLaw n)

lemma Qk_nonneg (k : ℕ) (f : (Fin n → ℝ) → ℝ) : 0 ≤ Qk k f :=
  integral_nonneg (fun θ => hsNormSqDefect_nonneg k f θ)

/-! ## The comparison function `θ ↦ C(θ_l⁴ + 1/n²)` -/

lemma integrable_fourthPlusConst (hn : 0 < n) (l : Fin n) (C : ℝ) :
    Integrable (fun θ : Fin n → ℝ => C * (θ l ^ 4 + 1 / (n : ℝ) ^ 2)) (sphereLaw n) := by
  have h : Integrable (fun θ : Fin n → ℝ => θ l ^ 4 + 1 / (n : ℝ) ^ 2) (sphereLaw n) :=
    (integrable_coord_pow hn l 4).add (integrable_const _)
  exact h.const_mul C

lemma integral_fourthPlusConst (hn : 0 < n) (l : Fin n) (C : ℝ) :
    ∫ θ, C * (θ l ^ 4 + 1 / (n : ℝ) ^ 2) ∂(sphereLaw n)
      = C * (3 / ((n : ℝ) * ((n : ℝ) + 2)) + 1 / (n : ℝ) ^ 2) := by
  have hadd : Integrable (fun θ : Fin n → ℝ => θ l ^ 4 + 1 / (n : ℝ) ^ 2) (sphereLaw n) :=
    (integrable_coord_pow hn l 4).add (integrable_const _)
  rw [integral_const_mul, integral_add (integrable_coord_pow hn l 4) (integrable_const _),
    integral_pow_four_sphereLaw hn l, integral_const]
  simp

/-- **The final step of §6.3.** A pointwise bound `C·(θ_l⁴ + 1/n²)` on the Hilbert–Schmidt defect
integrates to `Q_k(f) ≤ 4C/n²`.

The constant `4` is `3 + 1`: `3` from `∫ θ_l⁴ dσ = 3/(n(n+2)) ≤ 3/n²`
(`integral_pow_four_sphereLaw`) and `1` from the constant term. -/
theorem Qk_le_of_pointwise (hn : 0 < n) {k : ℕ} {f : (Fin n → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (l : Fin n)
    (hmeas : AEStronglyMeasurable (fun θ : Fin n → ℝ => hsNormSqDefect k f θ) (sphereLaw n))
    (hbound : ∀ᵐ θ ∂(sphereLaw n),
      hsNormSqDefect k f θ ≤ C * (θ l ^ 4 + 1 / (n : ℝ) ^ 2)) :
    Qk k f ≤ 4 * C / (n : ℝ) ^ 2 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hgint := integrable_fourthPlusConst hn l C
  have hnorm : ∀ᵐ θ ∂(sphereLaw n),
      ‖hsNormSqDefect k f θ‖ ≤ C * (θ l ^ 4 + 1 / (n : ℝ) ^ 2) := by
    filter_upwards [hbound] with θ hθ
    rwa [Real.norm_eq_abs, abs_of_nonneg (hsNormSqDefect_nonneg k f θ)]
  have hfint : Integrable (fun θ : Fin n → ℝ => hsNormSqDefect k f θ) (sphereLaw n) :=
    Integrable.mono' hgint hmeas hnorm
  have hmono : Qk k f ≤ ∫ θ, C * (θ l ^ 4 + 1 / (n : ℝ) ^ 2) ∂(sphereLaw n) :=
    integral_mono_ae hfint hgint hbound
  rw [integral_fourthPlusConst hn l C] at hmono
  refine hmono.trans ?_
  -- `C·(3/(n(n+2)) + 1/n²) ≤ 4C/n²`
  have h3 : 3 / ((n : ℝ) * ((n : ℝ) + 2)) ≤ 3 / (n : ℝ) ^ 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith [hnpos]
  have hstep : C * (3 / ((n : ℝ) * ((n : ℝ) + 2)) + 1 / (n : ℝ) ^ 2)
      ≤ C * (3 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hC
    linarith
  refine hstep.trans ?_
  have : C * (3 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2) = 4 * C / (n : ℝ) ^ 2 := by
    field_simp
    ring
  exact le_of_eq this

/-! ## The heat-semigroup factor of §6.3

§6.3 writes the difference of the two barycenters as a residual plus
`(1 − (1−θ₁²)^{α(I)/2})` times a fixed number, and bounds

`∑_I (1 − (1−θ₁²)^{α(I)})² (…)² ≤ k² θ₁⁴ (…)`.

The elementary estimate behind that is Bernoulli's inequality: `1 − (1−t)^α ≤ α t` on `[0,1]`. -/

lemma one_sub_pow_nonneg (α : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ 1 - (1 - t) ^ α := by
  have h : (1 - t) ^ α ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  linarith

/-- **Bernoulli's inequality, in the form used by §6.3**: `1 − (1−t)^α ≤ α t` (for `t ≤ 1`; the
nonnegativity of `t` is not needed here, only in the squared form below). -/
lemma one_sub_pow_le_mul (α : ℕ) {t : ℝ} (ht1 : t ≤ 1) :
    1 - (1 - t) ^ α ≤ (α : ℝ) * t := by
  have hb : 1 + (α : ℝ) * (-t) ≤ (1 + (-t)) ^ α :=
    one_add_mul_le_pow (by linarith) α
  have h1 : (1 : ℝ) + (-t) = 1 - t := by ring
  rw [h1] at hb
  nlinarith [hb]

/-- The squared form: `(1 − (1−t)^α)² ≤ α² t²` on `[0,1]`. -/
lemma sq_one_sub_pow_le (α : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - (1 - t) ^ α) ^ 2 ≤ (α : ℝ) ^ 2 * t ^ 2 := by
  have hnn := one_sub_pow_nonneg α ht0 ht1
  have hle := one_sub_pow_le_mul α ht1
  nlinarith [hnn, hle, mul_nonneg (Nat.cast_nonneg (α := ℝ) α) ht0]

/-- The case `t = s²` used in §6.3: `(1 − (1−s²)^α)² ≤ α² s⁴` for `s² ≤ 1`. -/
lemma sq_one_sub_pow_sq_le (α : ℕ) {s : ℝ} (hs : s ^ 2 ≤ 1) :
    (1 - (1 - s ^ 2) ^ α) ^ 2 ≤ (α : ℝ) ^ 2 * s ^ 4 := by
  have h := sq_one_sub_pow_le α (sq_nonneg s) hs
  have hrw : (s ^ 2) ^ 2 = s ^ 4 := by ring
  rwa [hrw] at h

end

end UniqueGames.EldanMoshkovitz
