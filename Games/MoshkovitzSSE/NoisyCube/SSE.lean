import Boolean.Hypercontractivity.Gross
import Mathlib.Analysis.MeanInequalities

/-!
# Small-set expansion of the `(1−δ)`-noisy hypercube

Supporting analysis for `Games.MoshkovitzSSE.CutoffObstruction`, which records why the
take-it-or-leave-it *completeness* derivation of the withdrawn paper Moshkovitz, *Strong Parallel Repetition
for Unique Games on Small Set Expanders* (arXiv:2103.08743), fails (entry E14 of
`Games/MoshkovitzSSE/ERRATA.md`).

This file supplies the analytic input of that argument: a **hypercontractive small-set
expansion bound** for the noise operator `T_ρ` on the Boolean cube,

`Stab_ρ(1_A) = 𝔼[1_A(X)·1_A(Y)] ≤ μ(A)^{e(ρ)}`,  `e(ρ) = (3 + ρ²)/(2 + 2ρ²) > 1`  for `ρ < 1`
(`stab_le_rpow`),

and, at `ρ = 1 − δ`, the corollary `Stab_{1−δ}(1_A) ≤ μ(A)^{1 + δ/4}` (`stab_le_meas_rpow`).

## What is proved here, and where the sharp exponent lives

The textbook (sharp) bound is `Stab_ρ(1_A) ≤ μ(A)^{2/(1+ρ)}`, i.e. `μ(A)^{2/(2−δ)}` at
`ρ = 1 − δ`.  Its proof needs the `(1+ρ, 2)` form of hypercontractivity, `‖T_{√ρ} f‖₂ ≤ ‖f‖_{1+ρ}`,
which is the *dual* of the `(2, q)` form used in this file
(`Boolean.Cube.cubeSemigroup_hypercontractive`).

The bound proved in this file is obtained from the `(2, q)` form by a single Hölder step and is
therefore slightly lossy:

* sharp exponent      `2/(1+ρ) = 1 + (1−ρ)/(1+ρ)`;
* exponent proved here `(3+ρ²)/(2+2ρ²) = 1 + (1−ρ²)/(2+2ρ²)`.

The two agree to first order as `ρ → 1` (both are `1 + δ/2 + O(δ²)` at `ρ = 1 − δ`), and the
proved exponent is never larger than the sharp one (`NoisyCube.sseExp_le_sharp`).  For the
application (showing that a set of measure `2^{−Θ(l)}` cannot have relative boundary `O(δ)`)
only the `Ω(δ)` gain in the exponent matters, so this loss is immaterial.

The sharp exponent is proved separately in `Games.MoshkovitzSSE.NoisyCube.Sharp`
(`NoisyCube.stab_le_sharp`, `NoisyCube.stab_le_meas_rpow_sharp`), from the dual inequality
`Boolean.Cube.bonami_beckner`. The game-level refutation uses the weaker exponent proved here;
the sharp one is recorded because it is the exponent the manuscript's own soundness analysis
invokes.

## The noise operator is the conditional-expectation operator

`Boolean.Cube.Tρ` is *defined* as the composition over all coordinates of the two-point averages
`(T_{ρ,i}f)(x) = ((1+ρ)/2)·f(x) + ((1−ρ)/2)·f(x ⊕ eᵢ)`, i.e. it is
`(T_ρ f)(x) = 𝔼[f(Y) | X = x]` for the `ρ`-correlated pair, with no spectral definition assumed.
The probabilistic reading is made explicit in `Games.MoshkovitzSSE.NoisyCube.Boundary` and
`Games.MoshkovitzSSE.NoisyCube.Kernel`.
-/

namespace Games.MoshkovitzSSE.NoisyCube

open Boolean.Cube
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Indicators, measure, stability -/

/-- The `0/1` indicator of a set of cube points. -/
def ind (A : Finset (Ω ι)) : Ω ι → ℝ := fun x => if x ∈ A then 1 else 0

/-- The uniform measure `μ(A) = |A| / 2^{|ι|}` of a set of cube points. -/
def meas (A : Finset (Ω ι)) : ℝ := avg (ind A)

/-- Noise stability of `A`: `Stab_ρ(A) = 𝔼[1_A(X) · (T_ρ 1_A)(X)]`, which is the probability
that both endpoints of a `ρ`-correlated pair land in `A`. -/
def stab (ρ : ℝ) (A : Finset (Ω ι)) : ℝ := avg (fun x => ind A x * Tρ ρ (ind A) x)

omit [DecidableEq ι] in
@[simp] lemma ind_nonneg (A : Finset (Ω ι)) (x : Ω ι) : 0 ≤ ind A x := by
  unfold ind; split <;> norm_num

omit [DecidableEq ι] in
@[simp] lemma ind_le_one (A : Finset (Ω ι)) (x : Ω ι) : ind A x ≤ 1 := by
  unfold ind; split <;> norm_num

omit [DecidableEq ι] in
lemma ind_sq (A : Finset (Ω ι)) (x : Ω ι) : ind A x * ind A x = ind A x := by
  unfold ind; split <;> norm_num

lemma meas_nonneg (A : Finset (Ω ι)) : 0 ≤ meas (ι := ι) A := by
  unfold meas avg
  have : 0 ≤ ∑ x : Ω ι, ind A x := Finset.sum_nonneg fun x _ => ind_nonneg A x
  positivity

lemma meas_le_one (A : Finset (Ω ι)) : meas (ι := ι) A ≤ 1 := by
  unfold meas
  have h : avg (ind A) ≤ avg (fun _ : Ω ι => (1 : ℝ)) :=
    avg_le_avg (fun x => ind_le_one A x)
  have h1 : avg (fun _ : Ω ι => (1 : ℝ)) = 1 := by
    unfold avg
    have hcard : (0 : ℝ) < (Fintype.card (Ω ι) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp
  rw [h1] at h
  exact h

/-! ## The card of the cube -/

lemma card_pos_real : (0 : ℝ) < (Fintype.card (Ω ι) : ℝ) := by
  exact_mod_cast Fintype.card_pos

/-! ## Hölder against an indicator weight -/

/-- **Hölder against an indicator.**  For a nonnegative `g` and `q ≥ 1`,
`𝔼[1_A · g] ≤ μ(A)^{1 − 1/q} · (𝔼[g^q])^{1/q}`.

This is `Finset.inner_le_weight_mul_Lp_of_nonneg` with weight `1_A`, renormalized from sums to
uniform averages. -/
theorem avg_ind_mul_le (A : Finset (Ω ι)) (g : Ω ι → ℝ) (hg : ∀ x, 0 ≤ g x)
    {q : ℝ} (hq : 1 ≤ q) :
    avg (fun x => ind A x * g x)
      ≤ (meas (ι := ι) A) ^ (1 - q⁻¹) * (avg (fun x => g x ^ q)) ^ q⁻¹ := by
  classical
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have ha : (0 : ℝ) ≤ 1 - q⁻¹ := by
    have : q⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; right; exact hq
    linarith
  have hb : (0 : ℝ) ≤ q⁻¹ := le_of_lt (inv_pos.mpr hqpos)
  -- Hölder at the level of sums
  have h1 :
      ∑ x : Ω ι, ind A x * g x
        ≤ (∑ x : Ω ι, ind A x) ^ (1 - q⁻¹) * (∑ x : Ω ι, ind A x * g x ^ q) ^ q⁻¹ :=
    Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ hq (ind A) g
      (fun x => ind_nonneg A x) hg
  -- drop the indicator inside the `q`-th moment
  have h2 : ∑ x : Ω ι, ind A x * g x ^ q ≤ ∑ x : Ω ι, g x ^ q := by
    refine Finset.sum_le_sum fun x _ => ?_
    have hgq : 0 ≤ g x ^ q := Real.rpow_nonneg (hg x) q
    nlinarith [ind_le_one A x, ind_nonneg A x]
  have hS1 : (0 : ℝ) ≤ ∑ x : Ω ι, ind A x := Finset.sum_nonneg fun x _ => ind_nonneg A x
  have hS2 : (0 : ℝ) ≤ ∑ x : Ω ι, ind A x * g x ^ q :=
    Finset.sum_nonneg fun x _ => mul_nonneg (ind_nonneg A x) (Real.rpow_nonneg (hg x) q)
  have h3 :
      ∑ x : Ω ι, ind A x * g x
        ≤ (∑ x : Ω ι, ind A x) ^ (1 - q⁻¹) * (∑ x : Ω ι, g x ^ q) ^ q⁻¹ := by
    refine le_trans h1 ?_
    gcongr
  -- renormalize
  set N : ℝ := (Fintype.card (Ω ι) : ℝ) with hN
  have hNpos : 0 < N := card_pos_real (ι := ι)
  have hinv : (0 : ℝ) < 1 / N := by positivity
  have hsplit :
      ((1 / N) * ∑ x : Ω ι, ind A x) ^ (1 - q⁻¹)
        * ((1 / N) * ∑ x : Ω ι, g x ^ q) ^ q⁻¹
      = (1 / N) * ((∑ x : Ω ι, ind A x) ^ (1 - q⁻¹) * (∑ x : Ω ι, g x ^ q) ^ q⁻¹) := by
    have hS3 : (0 : ℝ) ≤ ∑ x : Ω ι, g x ^ q :=
      Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hg x) q
    rw [Real.mul_rpow (le_of_lt hinv) hS1, Real.mul_rpow (le_of_lt hinv) hS3]
    have : (1 / N) ^ (1 - q⁻¹) * (1 / N) ^ q⁻¹ = (1 / N) ^ (1 : ℝ) := by
      rw [← Real.rpow_add hinv]
      norm_num
    calc
      (1 / N) ^ (1 - q⁻¹) * (∑ x : Ω ι, ind A x) ^ (1 - q⁻¹)
          * ((1 / N) ^ q⁻¹ * (∑ x : Ω ι, g x ^ q) ^ q⁻¹)
          = ((1 / N) ^ (1 - q⁻¹) * (1 / N) ^ q⁻¹)
            * ((∑ x : Ω ι, ind A x) ^ (1 - q⁻¹) * (∑ x : Ω ι, g x ^ q) ^ q⁻¹) := by ring
      _ = (1 / N) * ((∑ x : Ω ι, ind A x) ^ (1 - q⁻¹) * (∑ x : Ω ι, g x ^ q) ^ q⁻¹) := by
            rw [this, Real.rpow_one]
  show (1 / N) * ∑ x : Ω ι, ind A x * g x
      ≤ ((1 / N) * ∑ x : Ω ι, ind A x) ^ (1 - q⁻¹) * ((1 / N) * ∑ x : Ω ι, g x ^ q) ^ q⁻¹
  rw [hsplit]
  exact mul_le_mul_of_nonneg_left h3 (le_of_lt hinv)

/-! ## Gross hypercontractivity, `ρ`-parameterized -/

/-- The hypercontractive exponent `q(ρ) = 1 + ρ⁻²`.  This is the Hölder conjugate of `1 + ρ²`,
and is the largest `q` for which `‖T_ρ f‖_q ≤ ‖f‖₂`. -/
def hcExp (ρ : ℝ) : ℝ := 1 + (ρ ^ 2)⁻¹

lemma one_le_hcExp {ρ : ℝ} (hρ0 : 0 < ρ) : 1 ≤ hcExp ρ := by
  unfold hcExp
  have : 0 < (ρ ^ 2)⁻¹ := by positivity
  linarith

lemma two_le_hcExp {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) : 2 ≤ hcExp ρ := by
  unfold hcExp
  have h1 : ρ ^ 2 ≤ 1 := by nlinarith
  have h2 : (1 : ℝ) ≤ (ρ ^ 2)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (by positivity)]
    simpa using h1
  linarith

lemma hcExp_pos {ρ : ℝ} (hρ0 : 0 < ρ) : 0 < hcExp ρ :=
  lt_of_lt_of_le zero_lt_one (one_le_hcExp hρ0)

/-- `grossQ (log (1/ρ)) = 1 + ρ⁻²`. -/
lemma grossQ_neg_log {ρ : ℝ} (hρ0 : 0 < ρ) : grossQ (-Real.log ρ) = hcExp ρ := by
  unfold grossQ hcExp
  have h1 : Real.exp (2 * -Real.log ρ) = (Real.exp (Real.log ρ + Real.log ρ))⁻¹ := by
    rw [← Real.exp_neg]
    ring_nf
  rw [h1, Real.exp_add, Real.exp_log hρ0]
  ring_nf

/-- **`(2, q)` hypercontractivity of the noise operator, in the `ρ`-parameterization.**

`‖T_ρ f‖_{q(ρ)} ≤ ‖f‖₂` with `q(ρ) = 1 + ρ⁻²`, for `0 < ρ ≤ 1`.

This is `Boolean.Cube.cubeSemigroup_hypercontractive` (Gross's theorem, proved in
`Boolean.Hypercontractivity.Gross` from the cube log-Sobolev inequality) under the substitution
`t = log(1/ρ)`. -/
theorem Tρ_hypercontractive {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (f : Ω ι → ℝ) :
    (avg (fun x => |Tρ ρ f x| ^ hcExp ρ)) ^ (hcExp ρ)⁻¹
      ≤ (avg (fun x => |f x| ^ (2 : ℝ))) ^ ((1 : ℝ) / 2) := by
  have hlog : Real.log ρ ≤ 0 := Real.log_nonpos (le_of_lt hρ0) hρ1
  have ht : (0 : ℝ) ≤ -Real.log ρ := by linarith
  have hexp : Real.exp (-(-Real.log ρ)) = ρ := by
    rw [neg_neg, Real.exp_log hρ0]
  have hq : grossQ (-Real.log ρ) = hcExp ρ := grossQ_neg_log hρ0
  have h := Boolean.Cube.cubeSemigroup_hypercontractive (ι := ι) (-Real.log ρ) ht f
  rw [cubeSemigroup_eq_Tρ, hexp, hq] at h
  simpa [one_div] using h

/-! ## The small-set expansion bound -/

/-- The exponent obtained from one Hölder step and `(2, q)` hypercontractivity:
`e(ρ) = (3 + ρ²)/(2 + 2ρ²)`. -/
def sseExp (ρ : ℝ) : ℝ := (3 + ρ ^ 2) / (2 + 2 * ρ ^ 2)

lemma sseExp_eq {ρ : ℝ} (hρ0 : 0 < ρ) : sseExp ρ = (1 - (hcExp ρ)⁻¹) + 1 / 2 := by
  unfold sseExp hcExp
  have hρ2 : (0 : ℝ) < ρ ^ 2 := by positivity
  have h : (1 + (ρ ^ 2)⁻¹)⁻¹ = ρ ^ 2 / (1 + ρ ^ 2) := by
    rw [eq_div_iff (by positivity)]
    field_simp
    ring
  rw [h]
  field_simp
  ring

lemma one_lt_sseExp {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : 1 < sseExp ρ := by
  unfold sseExp
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

lemma sseExp_pos {ρ : ℝ} (hρ0 : 0 < ρ) : 0 < sseExp ρ := by
  unfold sseExp
  positivity

/-- `𝔼[(T_ρ 1_A)^{q}]^{1/q} ≤ μ(A)^{1/2}`: hypercontractivity applied to the indicator, using
`|1_A|² = 1_A`. -/
lemma Lq_Tρ_ind_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (A : Finset (Ω ι)) :
    (avg (fun x => (Tρ ρ (ind A) x) ^ hcExp ρ)) ^ (hcExp ρ)⁻¹
      ≤ (meas (ι := ι) A) ^ ((1 : ℝ) / 2) := by
  have habs : |ρ| ≤ 1 := by rw [abs_of_pos hρ0]; exact hρ1
  have hnn : ∀ x, 0 ≤ Tρ ρ (ind A) x := Tρ_nonneg ρ habs (fun x => ind_nonneg A x)
  have h := Tρ_hypercontractive (ι := ι) hρ0 hρ1 (ind A)
  have hL : (fun x => |Tρ ρ (ind A) x| ^ hcExp ρ) = (fun x => (Tρ ρ (ind A) x) ^ hcExp ρ) := by
    funext x; rw [abs_of_nonneg (hnn x)]
  have hR : (fun x => |ind A x| ^ (2 : ℝ)) = ind A := by
    funext x
    rw [abs_of_nonneg (ind_nonneg A x), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    rw [sq]
    exact ind_sq A x
  rw [hL, hR] at h
  exact h

/-- **Small-set expansion / hypercontractive bound for the noisy hypercube.**

For `0 < ρ ≤ 1` and any set `A` of cube points,

`Stab_ρ(A) ≤ μ(A)^{(3+ρ²)/(2+2ρ²)}`.

The exponent is `> 1` for `ρ < 1`, so a *small* set has *much* less noise stability than its
measure: this is the small-set expansion property.

(The sharp exponent is `2/(1+ρ)`, which is at least this one by `NoisyCube.sseExp_le_sharp`, and
is proved in `Games.MoshkovitzSSE.NoisyCube.Sharp`; see the module docstring for why the `(2,q)`
hypercontractivity used here yields the weaker exponent in one Hölder step, and why it suffices
for the application.) -/
theorem stab_le_rpow {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (A : Finset (Ω ι)) :
    stab ρ A ≤ (meas (ι := ι) A) ^ sseExp ρ := by
  have habs : |ρ| ≤ 1 := by rw [abs_of_pos hρ0]; exact hρ1
  have hnn : ∀ x, 0 ≤ Tρ ρ (ind A) x := Tρ_nonneg ρ habs (fun x => ind_nonneg A x)
  have hq : 1 ≤ hcExp ρ := one_le_hcExp hρ0
  -- Hölder
  have h1 : stab ρ A
      ≤ (meas (ι := ι) A) ^ (1 - (hcExp ρ)⁻¹)
        * (avg (fun x => (Tρ ρ (ind A) x) ^ hcExp ρ)) ^ (hcExp ρ)⁻¹ :=
    avg_ind_mul_le A (Tρ ρ (ind A)) hnn hq
  -- hypercontractivity
  have h2 := Lq_Tρ_ind_le (ι := ι) hρ0 hρ1 A
  have hpow : (0 : ℝ) ≤ (meas (ι := ι) A) ^ (1 - (hcExp ρ)⁻¹) :=
    Real.rpow_nonneg (meas_nonneg A) _
  have h3 : stab ρ A
      ≤ (meas (ι := ι) A) ^ (1 - (hcExp ρ)⁻¹) * (meas (ι := ι) A) ^ ((1 : ℝ) / 2) :=
    le_trans h1 (mul_le_mul_of_nonneg_left h2 hpow)
  refine le_trans h3 (le_of_eq ?_)
  rw [← Real.rpow_add' (meas_nonneg A), sseExp_eq hρ0]
  rw [← sseExp_eq hρ0]
  exact ne_of_gt (sseExp_pos hρ0)

/-! ## The `ρ = 1 − δ` form -/

/-- At `ρ = 1 − δ` the exponent produced above is at least `1 + δ/4`.

(The sharp exponent is `2/(2−δ) = 1 + δ/2 + O(δ²)`, proved in
`Games.MoshkovitzSSE.NoisyCube.Sharp`; the constant `1/4` here is the price of the single
Hölder step and is irrelevant to the application.) -/
lemma one_add_quarter_le_sseExp {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    1 + δ / 4 ≤ sseExp (1 - δ) := by
  unfold sseExp
  rw [le_div_iff₀ (by nlinarith)]
  nlinarith [sq_nonneg δ, sq_nonneg (1 - δ), sq_nonneg (δ * (1 - δ))]

/-- **Small-set expansion of the `(1−δ)`-noisy hypercube.**

`Stab_{1−δ}(A) ≤ μ(A)^{1 + δ/4}` for `0 ≤ δ < 1`.

This is the analytic input of `Games.MoshkovitzSSE.CutoffObstruction`, in the (slightly lossy)
form the `(2,q)` hypercontractivity used here yields; the sharp `μ(A)^{2/(2−δ)}` is
`NoisyCube.stab_le_meas_rpow_sharp`. The published (withdrawn) claim would need the *opposite*: a
set of measure `γ` whose two `(1−δ)`-correlated endpoints agree with conditional probability
`1 − O(δ)`, i.e. `Stab_{1−δ}(A) ≥ (1 − O(δ))·γ`. For `γ = 2^{−Θ(l)}` with `l = Θ(log(1/δ)/δ)` the
bound here gives `Stab ≤ γ · γ^{δ/4} = γ · δ^{Θ(1)}`. -/
theorem stab_le_meas_rpow {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (A : Finset (Ω ι)) :
    stab (1 - δ) A ≤ (meas (ι := ι) A) ^ (1 + δ / 4) := by
  have hρ0 : (0 : ℝ) < 1 - δ := by linarith
  have hρ1 : (1 : ℝ) - δ ≤ 1 := by linarith
  have hmain := stab_le_rpow (ι := ι) hρ0 hρ1 A
  have hexp : 1 + δ / 4 ≤ sseExp (1 - δ) := one_add_quarter_le_sseExp h0 (le_of_lt h1)
  rcases eq_or_lt_of_le (meas_nonneg (ι := ι) A) with hμ | hμ
  · -- `μ(A) = 0`: both sides vanish
    have hz : (meas (ι := ι) A) = 0 := hμ.symm
    have hne : (1 : ℝ) + δ / 4 ≠ 0 := by linarith
    have hne' : sseExp (1 - δ) ≠ 0 := ne_of_gt (sseExp_pos hρ0)
    rw [hz, Real.zero_rpow hne]
    rw [hz, Real.zero_rpow hne'] at hmain
    exact hmain
  · refine le_trans hmain ?_
    exact Real.rpow_le_rpow_of_exponent_ge hμ (meas_le_one A) hexp

end

end Games.MoshkovitzSSE.NoisyCube
