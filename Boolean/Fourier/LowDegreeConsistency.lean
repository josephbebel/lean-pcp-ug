import Boolean.Fourier.Basic
import Boolean.Fourier.Basis
import Boolean.Hypercontractivity.BonamiBeckner
import Boolean.Hypercontractivity.Bonami
import Boolean.Fourier.LowDegreeMass
import ForMathlib.Data.Real.MulCancelCompat
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Low-degree consistency on the Boolean cube

If `f, g : {±1}^n → {±1}` disagree with probability `δ`, `0 < δ < 1`, and
`d ≤ 2 ln(2/δ)`, then
  `‖f^{≤d} - g^{≤d}‖₂ ≤ 2(2e · d · ln(2/δ))^{d/2} · δ`
(`low_degree_consistency`, `low_degree_closeness`). The bound is linear in `δ` up to the
logarithmic factor; the trivial bound `‖f - g‖₂ = 2√δ` gives only `√δ`.

This is a Boolean-cube analogue of the low-degree consistency lemma of Eldan and Moshkovitz,
*Reduction from non-unique games to Boolean unique games* (ECCC TR20-093), whose Lemma 4.2 is
the Gaussian version (formalized in `UniqueGames.EldanMoshkovitz.LowDegreeConsistency`); the
constant here has `d` in the numerator.

The proof: write `f - g = 2·1_{A⁺} - 2·1_{A⁻}` with `A⁺ = {f > g}`, `A⁻ = {g > f}`, so that
`‖(f-g)^{≤d}‖₂ ≤ 2(‖1_{A⁺}^{≤d}‖₂ + ‖1_{A⁻}^{≤d}‖₂)` by duality and Cauchy–Schwarz. Each
`‖1_A^{≤d}‖₂` is bounded through the Bonami–Beckner inequality,
`‖1_A^{≤d}‖₂ ≤ ρ^{-d} ‖Tρ 1_A‖₂ ≤ ρ^{-d} μ(A)^{1/(1+ρ²)}`, with `ρ² = d/(2 ln(1/μ(A)))`
(`indicator_trunc_bound`), and concavity handles the split `μ(A⁺) + μ(A⁻) = δ`
(`indicatorTruncNorm_sum_bound`).
-/

namespace Boolean.Cube

open scoped BigOperators
open Classical Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Low-degree truncation -/

/-- Low-degree truncation: `f^{≤d}(x) = ∑_{|S|≤d} f̂(S) χ_S(x)`.
    This projects `f` onto the span of Walsh characters of degree at most `d`. -/
noncomputable def lowDegreeTrunc (d : ℕ) (f : Ω ι → ℝ) : Ω ι → ℝ :=
  fun x => ∑ S ∈ univ.filter (fun S => S.card ≤ d), fhat f S * χ S x

/-- High-degree part: `f^{>d}(x) = ∑_{|S|>d} f̂(S) χ_S(x)`.
    This is the orthogonal complement of the low-degree truncation. -/
noncomputable def highDegreePart (d : ℕ) (f : Ω ι → ℝ) : Ω ι → ℝ :=
  fun x => ∑ S ∈ univ.filter (fun S => d < S.card), fhat f S * χ S x

/-! ### Basic Properties -/

/-- Decomposition: `f = f^{≤d} + f^{>d}`.
    Every function splits into its low-degree and high-degree parts. -/
lemma lowDegreeTrunc_add_highDegreePart (d : ℕ) (f : Ω ι → ℝ) :
    (fun x => lowDegreeTrunc d f x + highDegreePart d f x) = f := by
  funext x
  unfold lowDegreeTrunc highDegreePart
  have heq : univ.filter (fun S : Finset ι => ¬S.card ≤ d) =
             univ.filter (fun S : Finset ι => d < S.card) := by
    ext S; simp only [mem_filter, mem_univ, true_and]; omega
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := univ) (p := fun S => S.card ≤ d)
    (f := fun S => fhat f S * χ S x)
  have h_heq : ∑ S ∈ univ.filter (fun S => ¬S.card ≤ d), fhat f S * χ S x =
               ∑ S ∈ univ.filter (fun S => d < S.card), fhat f S * χ S x := by rw [heq]
  calc ∑ S ∈ univ.filter (fun S => S.card ≤ d), fhat f S * χ S x +
       ∑ S ∈ univ.filter (fun S => d < S.card), fhat f S * χ S x
      = ∑ S ∈ univ.filter (fun S => S.card ≤ d), fhat f S * χ S x +
        ∑ S ∈ univ.filter (fun S => ¬S.card ≤ d), fhat f S * χ S x := by rw [← h_heq]
    _ = ∑ S : Finset ι, fhat f S * χ S x := hsplit
    _ = f x := (congrFun (fourier_expand f) x).symm

/-- Linearity of low-degree truncation under subtraction. -/
lemma lowDegreeTrunc_sub (d : ℕ) (f g : Ω ι → ℝ) :
    lowDegreeTrunc d (fun x => f x - g x) =
    fun x => lowDegreeTrunc d f x - lowDegreeTrunc d g x := by
  funext x
  unfold lowDegreeTrunc
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  have hfhat : fhat (fun x => f x - g x) S = fhat f S - fhat g S := by
    unfold fhat ip avg
    simp only [sub_mul]
    rw [Finset.sum_sub_distrib]
    ring
  rw [hfhat]; ring

/-- Linearity of `ip` in the first argument for finite sums. -/
lemma ip_sum_left {α : Type*} (s : Finset α) (g : α → Ω ι → ℝ) (h : Ω ι → ℝ) :
    ip (fun x => ∑ a ∈ s, g a x) h = ∑ a ∈ s, ip (g a) h := by
  unfold ip avg
  have h1 : ∑ x : Ω ι, (∑ a ∈ s, g a x) * h x = ∑ x : Ω ι, ∑ a ∈ s, g a x * h x := by
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_mul]
  rw [h1, Finset.sum_comm, Finset.mul_sum]

/-- Scaling of `ip` in the first argument. -/
lemma ip_smul_left (c : ℝ) (g h : Ω ι → ℝ) :
    ip (fun x => c * g x) h = c * ip g h := by
  unfold ip avg
  simp only
  have h1 : ∑ x : Ω ι, c * g x * h x = c * ∑ x : Ω ι, g x * h x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _; ring
  rw [h1]; ring

/-- Combined linearity: `ip (∑_a c_a · g_a) h = ∑_a c_a · ip (g_a) h`. -/
lemma ip_finsum_left {α : Type*} (s : Finset α) (c : α → ℝ) (g : α → Ω ι → ℝ) (h : Ω ι → ℝ) :
    ip (fun x => ∑ a ∈ s, c a * g a x) h = ∑ a ∈ s, c a * ip (g a) h := by
  rw [ip_sum_left]
  apply Finset.sum_congr rfl; intro a _
  rw [ip_smul_left]

/-- Fourier coefficient of the low-degree truncation. -/
lemma fhat_lowDegreeTrunc (d : ℕ) (f : Ω ι → ℝ) (S : Finset ι) :
    fhat (lowDegreeTrunc d f) S = if S.card ≤ d then fhat f S else 0 := by
  -- Use orthonormality: ip (χ T) (χ S) = if T = S then 1 else 0
  have hip : ∀ T, ip (χ T) (χ S) = if T = S then 1 else 0 := fun T => chi_orthonormal T S
  -- `fhat (lowDegreeTrunc d f) S = ∑_{|T|≤d} f̂(T) ⟪χ_T, χ_S⟫`
  unfold fhat lowDegreeTrunc
  rw [ip_finsum_left]
  simp_rw [hip]
  by_cases hS : S.card ≤ d
  · simp only [hS, ite_true]
    have hS_mem : S ∈ univ.filter (fun T => T.card ≤ d) := by simp [hS]
    rw [Finset.sum_eq_single S]
    · simp only [ite_true, mul_one]; rfl
    · intro T _ hTS; simp only [hTS, ite_false, mul_zero]
    · intro hS_not; exact absurd hS_mem hS_not
  · simp only [hS, ite_false]
    apply Finset.sum_eq_zero
    intro T hT
    have hTS : T ≠ S := by
      intro heq; subst heq
      simp only [mem_filter, mem_univ, true_and] at hT; exact hS hT
    simp only [hTS, ite_false, mul_zero]

/-- L² norm of low-degree truncation via Parseval. -/
lemma ip_lowDegreeTrunc_self (d : ℕ) (f : Ω ι → ℝ) :
    ip (lowDegreeTrunc d f) (lowDegreeTrunc d f) =
    ∑ S ∈ univ.filter (fun S => S.card ≤ d), (fhat f S)^2 := by
  have parseval := parseval_coeffs (lowDegreeTrunc d f)
  have h_eq : ∑ S : Finset ι, (fhat (lowDegreeTrunc d f) S)^2 =
              ∑ S ∈ univ.filter (fun S => S.card ≤ d), (fhat f S)^2 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (s := univ) (p := fun S => S.card ≤ d)
      (f := fun S => (fhat (lowDegreeTrunc d f) S)^2)
    rw [← hsplit]
    have h_low : ∑ S ∈ univ.filter (fun S => S.card ≤ d), (fhat (lowDegreeTrunc d f) S)^2 =
                 ∑ S ∈ univ.filter (fun S => S.card ≤ d), (fhat f S)^2 := by
      apply Finset.sum_congr rfl
      intro S hS; simp only [mem_filter, mem_univ, true_and] at hS
      rw [fhat_lowDegreeTrunc, ite_eq_left hS]
    have h_high : ∑ S ∈ univ.filter (fun S => ¬S.card ≤ d), (fhat (lowDegreeTrunc d f) S)^2 = 0 := by
      apply Finset.sum_eq_zero
      intro S hS; simp only [mem_filter, mem_univ, true_and] at hS
      rw [fhat_lowDegreeTrunc, ite_eq_right hS, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    rw [h_low, h_high, add_zero]
  rw [← parseval, h_eq]

/-! ### Noise Operator and Low-Degree Truncation -/

/-- Low-degree truncation and noise operator commute. -/
lemma Tρ_lowDegreeTrunc_comm (ρ : ℝ) (d : ℕ) (f : Ω ι → ℝ) :
    Tρ ρ (lowDegreeTrunc d f) = lowDegreeTrunc d (Tρ ρ f) := by
  funext x
  have h_lhs := fourier_expand (Tρ ρ (lowDegreeTrunc d f))
  have h_rhs := fourier_expand (lowDegreeTrunc d (Tρ ρ f))
  -- The two sides have the same Fourier coefficients.
  have coef_eq : ∀ S, fhat (Tρ ρ (lowDegreeTrunc d f)) S = fhat (lowDegreeTrunc d (Tρ ρ f)) S := by
    intro S
    rw [fhat_Tρ, fhat_lowDegreeTrunc, fhat_lowDegreeTrunc, fhat_Tρ]
    by_cases hS : S.card ≤ d <;> simp [hS, mul_comm]
  calc Tρ ρ (lowDegreeTrunc d f) x
      = ∑ S : Finset ι, fhat (Tρ ρ (lowDegreeTrunc d f)) S * χ S x := congrFun h_lhs x
    _ = ∑ S : Finset ι, fhat (lowDegreeTrunc d (Tρ ρ f)) S * χ S x := by
        apply Finset.sum_congr rfl; intro S _; rw [coef_eq S]
    _ = lowDegreeTrunc d (Tρ ρ f) x := (congrFun h_rhs x).symm

/-- `‖(Tρ f)^{≤d}‖₂² ≤ ‖Tρ f‖₂²`. -/
lemma lowDegreeTrunc_Tρ_bound (ρ : ℝ) (d : ℕ) (f : Ω ι → ℝ) :
    ip (lowDegreeTrunc d (Tρ ρ f)) (lowDegreeTrunc d (Tρ ρ f)) ≤
    ip (Tρ ρ f) (Tρ ρ f) := by
  rw [ip_lowDegreeTrunc_self]
  have hp := parseval_coeffs (Tρ ρ f)
  rw [← hp]
  -- Sum over filter ≤ sum over all (non-negative terms)
  apply Finset.sum_le_univ_sum_of_nonneg
  intro S
  exact sq_nonneg _

/-- For `0 < ρ ≤ 1`, `ρ^{2d} ‖f^{≤d}‖₂² ≤ ‖(Tρ f)^{≤d}‖₂²`. -/
lemma ip_lowDegreeTrunc_Tρ_lower (ρ : ℝ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1) (d : ℕ) (f : Ω ι → ℝ) :
    ρ ^ (2 * d) * ip (lowDegreeTrunc d f) (lowDegreeTrunc d f) ≤
    ip (lowDegreeTrunc d (Tρ ρ f)) (lowDegreeTrunc d (Tρ ρ f)) := by
  rw [ip_lowDegreeTrunc_self, ip_lowDegreeTrunc_self]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S hS
  simp only [mem_filter, mem_univ, true_and] at hS
  rw [fhat_Tρ]
  have h1 : (ρ ^ S.card * fhat f S) ^ 2 = ρ ^ (2 * S.card) * (fhat f S) ^ 2 := by ring
  rw [h1]
  have h2 : ρ ^ (2 * d) ≤ ρ ^ (2 * S.card) := by
    apply pow_le_pow_of_le_one (le_of_lt hρ_pos) hρ_le
    omega
  calc ρ ^ (2 * d) * (fhat f S) ^ 2
      ≤ ρ ^ (2 * S.card) * (fhat f S) ^ 2 := by
        apply mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

/-- For `0 < ρ ≤ 1`, `‖f^{≤d}‖₂² ≤ ρ^{-2d} ‖Tρ (f^{≤d})‖₂²`. -/
lemma lowDegreeTrunc_inverse_bound (ρ : ℝ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1) (d : ℕ) (f : Ω ι → ℝ) :
    ip (lowDegreeTrunc d f) (lowDegreeTrunc d f) ≤
    ρ ^ (-(2 * d : ℤ)) * ip (Tρ ρ (lowDegreeTrunc d f)) (Tρ ρ (lowDegreeTrunc d f)) := by
  have h := ip_lowDegreeTrunc_Tρ_lower ρ hρ_pos hρ_le d f
  have hρ_pow_pos : 0 < ρ ^ (2 * d) := pow_pos hρ_pos _
  -- From h: ρ^{2d} * ‖f^{≤d}‖² ≤ ‖(Tρ f)^{≤d}‖²
  -- Divide by ρ^{2d}: ‖f^{≤d}‖² ≤ ρ^{-2d} * ‖(Tρ f)^{≤d}‖²
  have h_div : ip (lowDegreeTrunc d f) (lowDegreeTrunc d f) ≤
               (ρ ^ (2 * d))⁻¹ * ip (lowDegreeTrunc d (Tρ ρ f)) (lowDegreeTrunc d (Tρ ρ f)) := by
    have h_inv := inv_pos.mpr hρ_pow_pos
    calc ip (lowDegreeTrunc d f) (lowDegreeTrunc d f)
        = (ρ ^ (2 * d))⁻¹ * (ρ ^ (2 * d) * ip (lowDegreeTrunc d f) (lowDegreeTrunc d f)) := by
            field_simp
      _ ≤ (ρ ^ (2 * d))⁻¹ * ip (lowDegreeTrunc d (Tρ ρ f)) (lowDegreeTrunc d (Tρ ρ f)) := by
            apply mul_le_mul_of_nonneg_left h (le_of_lt h_inv)
  -- (Tρ f)^{≤d} = Tρ(f^{≤d})
  rw [← Tρ_lowDegreeTrunc_comm] at h_div
  have h_pow_eq : (ρ ^ (2 * d))⁻¹ = ρ ^ (-(2 * d : ℤ)) := by
    rw [zpow_neg]; congr 1
  rw [h_pow_eq] at h_div
  exact h_div

/-! ## Boolean-valued functions -/

/-- A function is `{±1}`-valued. -/
def IsBooleanValued (f : Ω ι → ℝ) : Prop := ∀ x, f x = 1 ∨ f x = -1

omit [Fintype ι] [DecidableEq ι] in
/-- The difference of two Boolean-valued functions takes values in `{0, 2, -2}`. -/
lemma boolean_diff_in_zero_pm2 (f g : Ω ι → ℝ)
    (hf : IsBooleanValued f) (hg : IsBooleanValued g) (x : Ω ι) :
    f x - g x ∈ ({0, 2, -2} : Set ℝ) := by
  rcases hf x with hf_pos | hf_neg <;> rcases hg x with hg_pos | hg_neg
  · simp only [hf_pos, hg_pos, sub_self]; left; rfl
  · simp only [hf_pos, hg_neg]; right; left; norm_num
  · simp only [hf_neg, hg_pos]; right; right; norm_num
  · simp only [hf_neg, hg_neg, sub_self]; left; rfl

omit [Fintype ι] [DecidableEq ι] in
/-- For Boolean-valued functions, the squared difference is 0 or 4. -/
lemma boolean_diff_sq (f g : Ω ι → ℝ)
    (hf : IsBooleanValued f) (hg : IsBooleanValued g) (x : Ω ι) :
    (f x - g x)^2 = if f x = g x then 0 else 4 := by
  rcases hf x with hf_pos | hf_neg <;> rcases hg x with hg_pos | hg_neg
  · simp [hf_pos, hg_pos]
  ·
    have hne : (1 : ℝ) ≠ -1 := by norm_num
    simp [hf_pos, hg_neg, hne]
    norm_num
  ·
    have hne : (-1 : ℝ) ≠ 1 := by norm_num
    simp [hf_neg, hg_pos, hne]
    norm_num
  · simp [hf_neg, hg_neg]

/-- Disagreement probability: the fraction of points where `f ≠ g`. -/
noncomputable def disagreement (f g : Ω ι → ℝ) : ℝ :=
  avg (fun x => if f x ≠ g x then 1 else 0)

/-- For Boolean-valued functions, `⟪f-g, f-g⟫ = 4δ` where `δ = Pr[f ≠ g]`. -/
lemma ip_diff_eq_four_delta (f g : Ω ι → ℝ)
    (hf : IsBooleanValued f) (hg : IsBooleanValued g) :
    ip (fun x => f x - g x) (fun x => f x - g x) = 4 * disagreement f g := by
  unfold ip disagreement avg
  have h_sum : ∑ x : Ω ι, (f x - g x) * (f x - g x) =
               4 * ∑ x : Ω ι, (if f x ≠ g x then 1 else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    have h := boolean_diff_sq f g hf hg x
    by_cases heq : f x = g x
    · simp only [heq, sub_self, mul_zero, ne_eq, not_true_eq_false, ite_false, mul_zero]
    · simp only [heq, ne_eq, not_false_eq_true, ite_true] at h ⊢
      have hsq : (f x - g x) * (f x - g x) = (f x - g x)^2 := (sq (f x - g x)).symm
      rw [hsq, h]; norm_num
  rw [h_sum]; field_simp

/-! ## Indicators and the uniform measure -/

/-- The indicator function `1_A` of a set of points. -/
noncomputable def indicator (A : Finset (Ω ι)) : Ω ι → ℝ :=
  fun x => if x ∈ A then 1 else 0

/-- The uniform measure `|A| / 2^n` of a set of points. -/
noncomputable def measure (A : Finset (Ω ι)) : ℝ :=
  (A.card : ℝ) / (Fintype.card (Ω ι) : ℝ)

/-- Average of indicator equals measure. -/
lemma avg_indicator (A : Finset (Ω ι)) : avg (indicator A) = measure A := by
  unfold avg indicator measure
  have h : ∑ x : Ω ι, (if x ∈ A then (1 : ℝ) else 0) = A.card := by
    have h1 : ∑ x : Ω ι, (if x ∈ A then (1 : ℝ) else 0) =
              ∑ x ∈ Finset.univ.filter (fun x => x ∈ A), (1 : ℝ) := by
      rw [← Finset.sum_filter]
    have h2 : Finset.univ.filter (fun x => x ∈ A) = A := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h1, h2, Finset.sum_const, Nat.smul_one_eq_cast]
  rw [h]; ring

/-! ### The Bonami–Beckner inequality for indicators -/

/-- Bonami–Beckner for indicators: if `0 ≤ ρ ≤ 1` and `A` has measure `α > 0`, then
`‖Tρ 1_A‖₂² ≤ α^{2/(1+ρ²)}`. -/
lemma bonami_beckner_indicator (ρ : ℝ) (hρ_nonneg : 0 ≤ ρ) (hρ_le : ρ ≤ 1)
    (A : Finset (Ω ι)) (α : ℝ) (hα : measure A = α) (_hα_pos : 0 < α) :
    ip (Tρ ρ (indicator A)) (Tρ ρ (indicator A)) ≤ α ^ (2 / (1 + ρ^2)) := by
  have h := bonami_beckner ρ hρ_nonneg hρ_le (indicator A)
  have h_avg : avg (fun x => |indicator A x| ^ (1 + ρ^2)) = α := by
    unfold avg indicator
    have h_exp_pos : 0 < 1 + ρ^2 := by positivity
    have h1 : ∑ x : Ω ι, |if x ∈ A then (1 : ℝ) else 0| ^ (1 + ρ^2) = A.card := by
      trans ∑ x ∈ A, (1 : ℝ)
      · apply Finset.sum_bij_ne_zero (fun x _ _ => x)
        · intro x _ hx
          by_cases hxA : x ∈ A
          · exact hxA
          · exfalso
            simp only [hxA, ite_false, abs_zero] at hx
            exact hx (Real.zero_rpow (ne_of_gt h_exp_pos))
        · intro x₁ _ _ x₂ _ _ h; exact h
        · intro x hxA _
          use x, mem_univ x
          refine ⟨?_, rfl⟩
          simp only [hxA, ite_true, abs_one, Real.one_rpow, ne_eq, one_ne_zero, not_false_eq_true]
        · intro x _ hx
          by_cases hxA : x ∈ A
          · simp only [hxA, ite_true, abs_one, Real.one_rpow]
          · exfalso
            simp only [hxA, ite_false, abs_zero] at hx
            exact hx (Real.zero_rpow (ne_of_gt h_exp_pos))
      · rw [Finset.sum_const, Nat.smul_one_eq_cast]
    rw [h1, ← hα]
    unfold measure; ring
  rw [h_avg] at h
  exact h

/-- For a set `A` of measure `α > 0` and `0 < ρ ≤ 1`,
`‖1_A^{≤d}‖₂² ≤ ρ^{-2d} · α^{2/(1+ρ²)}`. -/
lemma indicator_trunc_from_bonami_beckner (A : Finset (Ω ι)) (d : ℕ)
    (ρ : ℝ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (α : ℝ) (hα : measure A = α) (hα_pos : 0 < α) :
    ip (lowDegreeTrunc d (indicator A)) (lowDegreeTrunc d (indicator A)) ≤
    ρ ^ (-(2 * d : ℤ)) * α ^ (2 / (1 + ρ^2)) := by
  -- Step 1: `‖1_A^{≤d}‖₂² ≤ ρ^{-2d} ‖Tρ(1_A^{≤d})‖₂²` (`lowDegreeTrunc_inverse_bound`)
  have h1 := lowDegreeTrunc_inverse_bound ρ hρ_pos hρ_le d (indicator A)
  -- Step 2: `‖Tρ(1_A^{≤d})‖₂² ≤ ‖Tρ 1_A‖₂²` (truncation does not increase the norm)
  have h2 : ip (Tρ ρ (lowDegreeTrunc d (indicator A))) (Tρ ρ (lowDegreeTrunc d (indicator A))) ≤
            ip (Tρ ρ (indicator A)) (Tρ ρ (indicator A)) := by
    rw [Tρ_lowDegreeTrunc_comm]
    exact lowDegreeTrunc_Tρ_bound ρ d (indicator A)
  -- Step 3: `‖Tρ 1_A‖₂² ≤ α^{2/(1+ρ²)}` (Bonami–Beckner for indicators)
  have h3 := bonami_beckner_indicator ρ (le_of_lt hρ_pos) hρ_le A α hα hα_pos
  have hρ_zpow_nonneg : 0 ≤ ρ ^ (-(2 * d : ℤ)) := by
    have h : ρ ^ (-(2 * d : ℤ)) = (ρ ^ (2 * d))⁻¹ := by
      rw [zpow_neg]; norm_cast
    rw [h]
    exact inv_nonneg.mpr (pow_nonneg (le_of_lt hρ_pos) _)
  calc ip (lowDegreeTrunc d (indicator A)) (lowDegreeTrunc d (indicator A))
      ≤ ρ ^ (-(2 * d : ℤ)) * ip (Tρ ρ (lowDegreeTrunc d (indicator A)))
                               (Tρ ρ (lowDegreeTrunc d (indicator A))) := h1
    _ ≤ ρ ^ (-(2 * d : ℤ)) * ip (Tρ ρ (indicator A)) (Tρ ρ (indicator A)) := by
        apply mul_le_mul_of_nonneg_left h2 hρ_zpow_nonneg
    _ ≤ ρ ^ (-(2 * d : ℤ)) * α ^ (2 / (1 + ρ^2)) := by
        apply mul_le_mul_of_nonneg_left h3 hρ_zpow_nonneg

/-- `p` has degree at most `d`: all its Fourier coefficients above level `d` vanish. -/
def HasDegreeAtMost (d : ℕ) (p : Ω ι → ℝ) : Prop :=
  ∀ S : Finset ι, d < S.card → fhat p S = 0

/-- Low-degree truncation has degree at most `d`. -/
lemma lowDegreeTrunc_hasDegree (d : ℕ) (f : Ω ι → ℝ) :
    HasDegreeAtMost d (lowDegreeTrunc d f) := by
  intro S hS
  rw [fhat_lowDegreeTrunc]
  have : ¬ S.card ≤ d := by omega
  simp [this]

/-! ## Plancherel, duality and Cauchy–Schwarz -/

set_option maxHeartbeats 400000 in
/-- Plancherel: `⟪f, g⟫ = ∑_S f̂(S) ĝ(S)`. -/
lemma ip_eq_sum_fhat_mul (f g : Ω ι → ℝ) :
    ip f g = ∑ S : Finset ι, fhat f S * fhat g S := by
  -- Use orthonormality: avg (fun x => χ S x * χ T x) = if S = T then 1 else 0
  have hip : ∀ S T : Finset ι, avg (fun x => χ S x * χ T x) = if S = T then 1 else 0 := by
    intro S T; simpa [ip] using chi_orthonormal (S := S) (T := T)
  -- Expand f and g using Fourier series: f(x) = ∑_S f̂(S) χ_S(x)
  have hf : ∀ x, f x = ∑ S : Finset ι, fhat f S * χ S x := fun x => congrFun (fourier_expand f) x
  have hg : ∀ x, g x = ∑ T : Finset ι, fhat g T * χ T x := fun x => congrFun (fourier_expand g) x
  unfold ip avg
  have h1 : ∑ x : Ω ι, f x * g x = ∑ x : Ω ι, (∑ S, fhat f S * χ S x) * (∑ T, fhat g T * χ T x) := by
    apply Finset.sum_congr rfl; intro x _; rw [hf x, hg x]
  rw [h1]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h_collapse : ∑ T : Finset ι, ∑ x : Ω ι, ∑ S : Finset ι,
      (1 : ℝ) / Fintype.card (Ω ι) * (fhat f S * χ S x * (fhat g T * χ T x)) =
      ∑ T : Finset ι, fhat f T * fhat g T := by
    apply Finset.sum_congr rfl; intro T _
    rw [Finset.sum_comm]
    have h2 : ∑ S : Finset ι, ∑ x : Ω ι,
        (1 : ℝ) / Fintype.card (Ω ι) * (fhat f S * χ S x * (fhat g T * χ T x)) =
        ∑ S : Finset ι, fhat f S * fhat g T * (if S = T then 1 else 0) := by
      apply Finset.sum_congr rfl; intro S _
      calc ∑ x : Ω ι, (1 : ℝ) / Fintype.card (Ω ι) * (fhat f S * χ S x * (fhat g T * χ T x))
          = ∑ x : Ω ι, fhat f S * fhat g T * ((1 : ℝ) / Fintype.card (Ω ι) * (χ S x * χ T x)) := by
            apply Finset.sum_congr rfl; intro x _; ring
        _ = fhat f S * fhat g T * ∑ x : Ω ι, (1 : ℝ) / Fintype.card (Ω ι) * (χ S x * χ T x) := by
            rw [← Finset.mul_sum]
        _ = fhat f S * fhat g T * ((1 : ℝ) / Fintype.card (Ω ι) * ∑ x : Ω ι, χ S x * χ T x) := by
            congr 1; rw [Finset.mul_sum]
        _ = fhat f S * fhat g T * avg (fun x => χ S x * χ T x) := by rfl
        _ = fhat f S * fhat g T * (if S = T then 1 else 0) := by rw [hip]
    rw [h2]
    rw [Finset.sum_eq_single T]
    · simp only [ite_true, mul_one]
    · intro S _ hST; simp only [ite_eq_right hST, mul_zero]
    · intro h; exact absurd (Finset.mem_univ T) h
  exact h_collapse

/-- `⟪f, p⟫ = ⟪f^{≤d}, p⟫` when `p` has degree at most `d`. -/
lemma ip_eq_ip_lowDegreeTrunc (d : ℕ) (f : Ω ι → ℝ) (p : Ω ι → ℝ)
    (hp_deg : HasDegreeAtMost d p) :
    ip f p = ip (lowDegreeTrunc d f) p := by
  rw [ip_eq_sum_fhat_mul f p, ip_eq_sum_fhat_mul (lowDegreeTrunc d f) p]
  have h_split := Finset.sum_filter_add_sum_filter_not
    (s := univ) (p := fun S => S.card ≤ d)
    (f := fun S => fhat f S * fhat p S)
  have h_high : ∑ S ∈ univ.filter (fun S => ¬S.card ≤ d), fhat f S * fhat p S = 0 := by
    apply Finset.sum_eq_zero
    intro S hS; simp only [mem_filter, mem_univ, true_and] at hS
    have : d < S.card := by omega
    rw [hp_deg S this, mul_zero]
  rw [← h_split, h_high, add_zero]
  have h_split2 := Finset.sum_filter_add_sum_filter_not
    (s := univ) (p := fun S => S.card ≤ d)
    (f := fun S => fhat (lowDegreeTrunc d f) S * fhat p S)
  have h_high2 : ∑ S ∈ univ.filter (fun S => ¬S.card ≤ d),
      fhat (lowDegreeTrunc d f) S * fhat p S = 0 := by
    apply Finset.sum_eq_zero
    intro S hS; simp only [mem_filter, mem_univ, true_and] at hS
    have : d < S.card := by omega
    rw [hp_deg S this, mul_zero]
  rw [← h_split2, h_high2, add_zero]
  apply Finset.sum_congr rfl
  intro S hS; simp only [mem_filter, mem_univ, true_and] at hS
  rw [fhat_lowDegreeTrunc, ite_eq_left hS]

/-- Cauchy-Schwarz for `ip`. -/
lemma ip_cauchy_schwarz (f g : Ω ι → ℝ) :
    ip f g ≤ Real.sqrt (ip f f) * Real.sqrt (ip g g) := by
  unfold ip avg
  have card_pos : (0 : ℝ) < Fintype.card (Ω ι) := by
    exact_mod_cast (Fintype.card_pos (α := Ω ι))
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Ω ι)) f g
  have h_sq_eq_mul : ∀ a : ℝ, a^2 = a * a := fun a => sq a
  have h_abs : |∑ x : Ω ι, f x * g x| ≤
               Real.sqrt (∑ x, f x * f x) * Real.sqrt (∑ x, g x * g x) := by
    have hf : ∑ x : Ω ι, (f x)^2 = ∑ x, f x * f x := by
      apply Finset.sum_congr rfl; intro x _; exact h_sq_eq_mul (f x)
    have hg : ∑ x : Ω ι, (g x)^2 = ∑ x, g x * g x := by
      apply Finset.sum_congr rfl; intro x _; exact h_sq_eq_mul (g x)
    rw [← hf, ← hg]
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    rw [← Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    apply Real.sqrt_le_sqrt cs
  calc (1 : ℝ) / Fintype.card (Ω ι) * ∑ x, f x * g x
      ≤ |∑ x, f x * g x| / Fintype.card (Ω ι) := by
        rw [one_div, ← div_eq_inv_mul]
        apply div_le_div_of_nonneg_right (le_abs_self _) (le_of_lt card_pos)
    _ ≤ (Real.sqrt (∑ x, f x * f x) * Real.sqrt (∑ x, g x * g x)) / Fintype.card (Ω ι) := by
        apply div_le_div_of_nonneg_right h_abs (le_of_lt card_pos)
    _ = Real.sqrt ((∑ x, f x * f x) / Fintype.card (Ω ι)) *
        Real.sqrt ((∑ x, g x * g x) / Fintype.card (Ω ι)) := by
        have sum_f_nonneg : 0 ≤ ∑ x, f x * f x := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
        have sum_g_nonneg : 0 ≤ ∑ x, g x * g x := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
        rw [Real.sqrt_div sum_f_nonneg, Real.sqrt_div sum_g_nonneg, div_mul_div_comm]
        congr 1; rw [mul_comm, ← Real.sqrt_mul (Nat.cast_nonneg _), ← sq, Real.sqrt_sq (le_of_lt card_pos)]
    _ = Real.sqrt ((1 : ℝ) / Fintype.card (Ω ι) * ∑ x, f x * f x) *
        Real.sqrt ((1 : ℝ) / Fintype.card (Ω ι) * ∑ x, g x * g x) := by
        congr 1 <;> rw [one_div, ← div_eq_inv_mul]

/-- Duality: if `p` has degree at most `d` and `‖p‖₂ = 1`, then `⟪f, p⟫ ≤ ‖f^{≤d}‖₂`. -/
lemma l2_norm_lowDegree_duality_le (d : ℕ) (f : Ω ι → ℝ)
    (p : Ω ι → ℝ) (hp_deg : HasDegreeAtMost d p) (hp_norm : ip p p = 1) :
    ip f p ≤ Real.sqrt (ip (lowDegreeTrunc d f) (lowDegreeTrunc d f)) := by
  rw [ip_eq_ip_lowDegreeTrunc d f p hp_deg]
  calc ip (lowDegreeTrunc d f) p
      ≤ Real.sqrt (ip (lowDegreeTrunc d f) (lowDegreeTrunc d f)) *
        Real.sqrt (ip p p) := ip_cauchy_schwarz _ _
    _ = Real.sqrt (ip (lowDegreeTrunc d f) (lowDegreeTrunc d f)) * 1 := by
        rw [hp_norm, Real.sqrt_one]
    _ = Real.sqrt (ip (lowDegreeTrunc d f) (lowDegreeTrunc d f)) := mul_one _

/-! ## Splitting `f - g` into two indicators -/

/-- The "positive disagreement" set: `{x : f(x) > g(x)}`. -/
noncomputable def posDisagree (f g : Ω ι → ℝ) : Finset (Ω ι) :=
  Finset.univ.filter (fun x => f x > g x)

/-- The "negative disagreement" set: `{x : g(x) > f(x)}`. -/
noncomputable def negDisagree (f g : Ω ι → ℝ) : Finset (Ω ι) :=
  Finset.univ.filter (fun x => g x > f x)

/-- For `{±1}`-valued `f, g`, `f - g = 2·1_{f>g} - 2·1_{g>f}`. -/
lemma boolean_diff_cases (f g : Ω ι → ℝ)
    (hf : IsBooleanValued f) (hg : IsBooleanValued g) (x : Ω ι) :
    f x - g x = 2 * indicator (posDisagree f g) x - 2 * indicator (negDisagree f g) x := by
  unfold indicator posDisagree negDisagree
  rcases hf x with hf_pos | hf_neg <;> rcases hg x with hg_pos | hg_neg
  · simp [hf_pos, hg_pos]
  · simp only [hf_pos, hg_neg, mem_filter, mem_univ, true_and]
    simp only [show (1 : ℝ) > -1 by norm_num, ite_true, show ¬((-1 : ℝ) > 1) by norm_num, ite_false]
    norm_num
  · simp only [hf_neg, hg_pos, mem_filter, mem_univ, true_and]
    simp only [show ¬((-1 : ℝ) > 1) by norm_num, ite_false, show (1 : ℝ) > -1 by norm_num, ite_true]
    norm_num
  · simp [hf_neg, hg_neg]

/-- For `{±1}`-valued `f, g`, the measures of `{f > g}` and `{g > f}` add up to the
disagreement probability. -/
lemma measure_pos_add_neg_eq_disagree (f g : Ω ι → ℝ)
    (hf : IsBooleanValued f) (hg : IsBooleanValued g) :
    measure (posDisagree f g) + measure (negDisagree f g) = disagreement f g := by
  unfold measure disagreement avg posDisagree negDisagree
  have card_ne : (Fintype.card (Ω ι) : ℝ) ≠ 0 := by
    simp only [ne_eq, Nat.cast_eq_zero]; exact Fintype.card_ne_zero
  -- The sets {f > g} and {g > f} partition {f ≠ g}
  have h_disj : Disjoint (Finset.univ.filter (fun x => f x > g x))
                         (Finset.univ.filter (fun x => g x > f x)) := by
    rw [Finset.disjoint_left]
    intro x hx_pos hx_neg
    simp only [mem_filter, mem_univ, true_and] at hx_pos hx_neg
    linarith
  have h_union : (Finset.univ.filter (fun x => f x > g x)).card +
                 (Finset.univ.filter (fun x => g x > f x)).card =
                 (Finset.univ.filter (fun x => f x ≠ g x)).card := by
    have h_eq : (Finset.univ.filter (fun x => f x > g x)) ∪
                (Finset.univ.filter (fun x => g x > f x)) =
                (Finset.univ.filter (fun x => f x ≠ g x)) := by
      ext x; simp only [mem_union, mem_filter, mem_univ, true_and]
      constructor
      · intro h; rcases h with h_gt | h_lt
        · intro heq; linarith
        · intro heq; linarith
      · intro h_neq
        rcases hf x with hfx | hfx <;> rcases hg x with hgx | hgx
        · simp [hfx, hgx] at h_neq
        · left; simp [hfx, hgx]
        · right; simp [hfx, hgx]
        · simp [hfx, hgx] at h_neq
    rw [← h_eq, Finset.card_union_of_disjoint h_disj]
  have h_sum : ∑ x : Ω ι, (if f x ≠ g x then (1 : ℝ) else 0) =
               (Finset.univ.filter (fun x => f x ≠ g x)).card := by
    trans ∑ x ∈ Finset.univ.filter (fun x => f x ≠ g x), (1 : ℝ)
    · rw [← Finset.sum_filter]
    · rw [Finset.sum_const, Nat.smul_one_eq_cast]
  field_simp
  rw [h_sum, ← h_union]
  have h_pos_eq : (Finset.univ.filter (fun x => g x < f x)).card =
                  (Finset.univ.filter (fun x => f x > g x)).card := by
    congr 1
  have h_neg_eq : (Finset.univ.filter (fun x => f x < g x)).card =
                  (Finset.univ.filter (fun x => g x > f x)).card := by
    congr 1
  rw [h_pos_eq, h_neg_eq]
  rw [← Nat.cast_add]

/-- For `{±1}`-valued `f, g` and any `p`,
`⟪f - g, p⟫ = 2 𝔼[p · 1_{f>g}] - 2 𝔼[p · 1_{g>f}]`. -/
lemma inner_product_via_indicator (f g : Ω ι → ℝ)
    (hf : IsBooleanValued f) (hg : IsBooleanValued g)
    (p : Ω ι → ℝ) :
    ip (fun x => f x - g x) p =
    2 * avg (fun x => p x * indicator (posDisagree f g) x) -
    2 * avg (fun x => p x * indicator (negDisagree f g) x) := by
  unfold ip avg
  have h_expand : ∀ x, (f x - g x) * p x =
      2 * (p x * indicator (posDisagree f g) x) -
      2 * (p x * indicator (negDisagree f g) x) := by
    intro x; rw [boolean_diff_cases f g hf hg x]; ring
  have h_sum : ∑ x : Ω ι, (f x - g x) * p x =
               ∑ x, (2 * (p x * indicator (posDisagree f g) x) -
                     2 * (p x * indicator (negDisagree f g) x)) := by
    apply Finset.sum_congr rfl; intro x _; exact h_expand x
  rw [h_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-! ## The level-`d` inequality for indicators -/

/-- The norm `‖1_A^{≤d}‖₂` of the low-degree truncation of the indicator of `A`. -/
noncomputable def indicatorTruncNorm (A : Finset (Ω ι)) (d : ℕ) : ℝ :=
  Real.sqrt (ip (lowDegreeTrunc d (indicator A)) (lowDegreeTrunc d (indicator A)))

/-- For d=0, the indicator truncation norm equals the measure. -/
lemma indicatorTruncNorm_zero (A : Finset (Ω ι)) :
    indicatorTruncNorm A 0 = measure A := by
  unfold indicatorTruncNorm
  -- For d = 0, lowDegreeTrunc 0 f only keeps the S = ∅ coefficient
  have h_trunc_0 : ip (lowDegreeTrunc 0 (indicator A)) (lowDegreeTrunc 0 (indicator A)) =
                   (measure A)^2 := by
    rw [ip_lowDegreeTrunc_self]
    have h_only_empty : ∑ S ∈ univ.filter (fun S => S.card ≤ 0), (fhat (indicator A) S)^2 =
                        (fhat (indicator A) ∅)^2 := by
      have h_filter : univ.filter (fun S : Finset ι => S.card ≤ 0) = {∅} := by
        ext S; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro hS; exact Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
        · intro hS; rw [hS]; simp
      rw [h_filter, Finset.sum_singleton]
    rw [h_only_empty]
    -- fhat (indicator A) ∅ = avg(indicator A) = measure A
    have h_fhat_empty : fhat (indicator A) ∅ = measure A := by
      unfold fhat
      have h_chi : χ (∅ : Finset ι) = (fun _ : Ω ι => (1 : ℝ)) := χ_empty
      simp only [h_chi]
      have h_ip_eq : ip (indicator A) (fun _ : Ω ι => (1 : ℝ)) = avg (indicator A) := by
        unfold ip avg
        congr 1
        apply Finset.sum_congr rfl; intro x _; ring
      rw [h_ip_eq, avg_indicator]
    rw [h_fhat_empty]
  have h_meas_nonneg : 0 ≤ measure A := by unfold measure; positivity
  rw [h_trunc_0, Real.sqrt_sq h_meas_nonneg]

/-- `indicatorTruncNorm` is non-negative. -/
lemma indicatorTruncNorm_nonneg (A : Finset (Ω ι)) (d : ℕ) :
    0 ≤ indicatorTruncNorm A d := by
  unfold indicatorTruncNorm
  exact Real.sqrt_nonneg _

/-- When measure is zero, `indicatorTruncNorm` is zero. -/
lemma indicatorTruncNorm_of_measure_zero (A : Finset (Ω ι)) (d : ℕ)
    (h_meas : measure A = 0) :
    indicatorTruncNorm A d = 0 := by
  unfold indicatorTruncNorm
  have h_indicator_zero : indicator A = (fun _ => 0) := by
    funext x
    unfold indicator
    -- measure A = 0 means A.card = 0, so A = ∅
    unfold measure at h_meas
    have h_card : A.card = 0 := by
      have h_pos : (0 : ℝ) < Fintype.card (Ω ι) := Nat.cast_pos.mpr Fintype.card_pos
      have := div_eq_zero_iff.mp h_meas
      cases this with
      | inl h => exact Nat.cast_eq_zero.mp h
      | inr h => exfalso; exact (ne_of_gt h_pos) h
    have h_A_empty : A = ∅ := Finset.card_eq_zero.mp h_card
    rw [h_A_empty]
    simp [Finset.notMem_empty]
  rw [h_indicator_zero]
  have h_trunc_zero : lowDegreeTrunc d (fun _ : Ω ι => (0 : ℝ)) = (fun _ => 0) := by
    funext x
    unfold lowDegreeTrunc
    apply Finset.sum_eq_zero
    intro S _
    have h_fhat_zero : fhat (fun _ : Ω ι => (0 : ℝ)) S = 0 := by
      unfold fhat ip avg
      simp only [zero_mul, Finset.sum_const_zero, mul_zero]
    rw [h_fhat_zero]
    ring
  rw [h_trunc_zero]
  have h_ip_zero : ip (fun _ : Ω ι => (0 : ℝ)) (fun _ => 0) = 0 := by
    unfold ip avg
    simp only [mul_zero, Finset.sum_const_zero]
  rw [h_ip_zero]
  exact Real.sqrt_zero

/-- `indicatorTruncNorm` is bounded by the square root of measure. -/
lemma indicatorTruncNorm_le_sqrt_measure (A : Finset (Ω ι)) (d : ℕ) :
    indicatorTruncNorm A d ≤ Real.sqrt (measure A) := by
  unfold indicatorTruncNorm
  apply Real.sqrt_le_sqrt
  -- ip (lowDegreeTrunc d (indicator A)) (lowDegreeTrunc d (indicator A))
  --   ≤ ip (indicator A) (indicator A) = measure A
  rw [ip_lowDegreeTrunc_self]
  have h_parseval := parseval_coeffs (indicator A)
  have h_ip_indicator : ip (indicator A) (indicator A) = measure A := by
    unfold ip avg indicator measure
    have h_sq : ∀ x, (if x ∈ A then (1 : ℝ) else 0) * (if x ∈ A then 1 else 0) =
                     if x ∈ A then 1 else 0 := by
      intro x; by_cases hx : x ∈ A <;> simp [hx]
    simp_rw [h_sq]
    have h_sum : ∑ x : Ω ι, (if x ∈ A then (1 : ℝ) else 0) = A.card := by
      have : ∑ x ∈ Finset.univ, (if x ∈ A then (1 : ℝ) else 0) = ∑ x ∈ A, 1 := by
        rw [Finset.sum_ite_mem]; simp
      rw [this]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h_sum]; ring
  calc ∑ S ∈ univ.filter (fun S => S.card ≤ d), (fhat (indicator A) S)^2
      ≤ ∑ S : Finset ι, (fhat (indicator A) S)^2 := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro S; exact sq_nonneg _
    _ = ip (indicator A) (indicator A) := by rw [h_parseval]
    _ = measure A := h_ip_indicator

/-! ### Elementary inequalities for the choice of `ρ` -/

/-- `L/(2L+d) < 1/2` for `L > 0` and `d > 0`. -/
lemma L_div_sum_lt_half (L : ℝ) (hL_pos : 0 < L) (d : ℕ) (hd_pos : 0 < d) :
    L / (2 * L + d) < 1 / 2 := by
  have hd_pos_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have h_denom_pos : 0 < 2 * L + d := by linarith
  have h1 : L < (2 * L + d) / 2 := by linarith
  have h2 : (2 * L + d) / 2 / (2 * L + d) = 1 / 2 := by field_simp
  rw [← h2]
  exact div_lt_div_of_pos_right h1 h_denom_pos

/-- `L/(2L+d) - 1/2 < 0` for `L > 0` and `d > 0`. -/
lemma L_div_sum_sub_half_neg (L : ℝ) (hL_pos : 0 < L) (d : ℕ) (hd_pos : 0 < d) :
    L / (2 * L + d) - 1 / 2 < 0 := by
  have h := L_div_sum_lt_half L hL_pos d hd_pos
  linarith

/-- `L/(2L+d) - 1/2 ≤ ln d` for `L > 0` and `d ≥ 1`. -/
lemma L_div_sum_sub_half_le_log (L : ℝ) (hL_pos : 0 < L) (d : ℕ) (hd_pos : 0 < d) :
    L / (2 * L + d) - 1 / 2 ≤ Real.log d := by
  have h_neg := L_div_sum_sub_half_neg L hL_pos d hd_pos
  have h_log_nonneg : 0 ≤ Real.log d := by
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd_pos)
  linarith

/-- The Bonami–Beckner bound at the choice `ρ² = d/(2L)`: for `d ≥ 1`, `L > 0` and
`α = e^{-L}` (stated as `ln(1/α) = L`),
`(2L/d)^{d/2} · α^{2L/(2L+d)} ≤ (2e·d·L)^{d/2} · α`.

Taking logarithms, this reduces to `L/(2L+d) - 1/2 ≤ ln d`, which holds because the left side
is negative and `ln d ≥ 0`. -/
lemma bonami_beckner_optimal_bound
    (d : ℕ) (hd_pos : 0 < d)
    (L : ℝ) (hL_pos : 0 < L)
    (α : ℝ) (hα_pos : 0 < α) (_hα_lt : α < 1)
    (hα_L : Real.log (1/α) = L)
    (_hd_le : (d : ℝ) ≤ 2 * L) :
    (2 * L / d) ^ ((d : ℝ) / 2) * α ^ (2 * L / (2 * L + d)) ≤
    (2 * Real.exp 1 * d * L) ^ ((d : ℝ) / 2) * α := by
  -- α = e^{-L}
  have hα_exp : α = Real.exp (-L) := by
    have h1 : Real.log (1/α) = L := hα_L
    rw [one_div, Real.log_inv] at h1
    have h2 : Real.log α = -L := by linarith
    rw [← Real.exp_log hα_pos, h2]

  have hd_pos_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have h_denom_pos : 0 < 2 * L + d := by linarith
  have h_coeff_pos : 0 < 2 * L / d := by positivity
  have h_rhs_coeff_pos : 0 < 2 * Real.exp 1 * d * L := by positivity

  -- The scalar inequality L/(2L+d) - 1/2 ≤ ln d.
  have h_key := L_div_sum_sub_half_le_log L hL_pos d hd_pos

  rw [hα_exp]

  -- (e^{-L})^{2L/(2L+d)} = e^{-2L²/(2L+d)}
  have h_exp_pow : Real.exp (-L) ^ (2 * L / (2 * L + d)) =
                   Real.exp (-2 * L^2 / (2 * L + d)) := by
    rw [← Real.exp_mul]
    congr 1
    field_simp

  rw [h_exp_pow]


  have h_lhs_pos : 0 < (2 * L / d) ^ ((d : ℝ) / 2) * Real.exp (-2 * L^2 / (2 * L + d)) := by
    apply mul_pos
    · exact Real.rpow_pos_of_pos h_coeff_pos _
    · exact Real.exp_pos _
  have h_rhs_pos : 0 < (2 * Real.exp 1 * d * L) ^ ((d : ℝ) / 2) * Real.exp (-L) := by
    apply mul_pos
    · exact Real.rpow_pos_of_pos h_rhs_coeff_pos _
    · exact Real.exp_pos _

  -- Compare logarithms:
  -- log(LHS) = (d/2)·log(2L/d) - 2L²/(2L+d)
  -- log(RHS) = (d/2)·log(2eLd) - L
  -- The difference simplifies to: d·(L/(2L+d) - 1/2 - ln(d)) ≤ 0
  -- and this is `h_key`.

  rw [← Real.log_le_log_iff h_lhs_pos h_rhs_pos]

  have h_log_lhs : Real.log ((2 * L / d) ^ ((d : ℝ) / 2) * Real.exp (-2 * L^2 / (2 * L + d))) =
                   (d : ℝ) / 2 * Real.log (2 * L / d) + (-2 * L^2 / (2 * L + d)) := by
    rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos h_coeff_pos _)) (ne_of_gt (Real.exp_pos _))]
    rw [Real.log_rpow h_coeff_pos, Real.log_exp]

  have h_log_rhs : Real.log ((2 * Real.exp 1 * d * L) ^ ((d : ℝ) / 2) * Real.exp (-L)) =
                   (d : ℝ) / 2 * Real.log (2 * Real.exp 1 * d * L) + (-L) := by
    rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos h_rhs_coeff_pos _)) (ne_of_gt (Real.exp_pos _))]
    rw [Real.log_rpow h_rhs_coeff_pos, Real.log_exp]

  rw [h_log_lhs, h_log_rhs]

  have h_log_ratio : Real.log (2 * Real.exp 1 * d * L) - Real.log (2 * L / d) =
                     1 + 2 * Real.log d := by
    rw [← Real.log_div (ne_of_gt h_rhs_coeff_pos) (ne_of_gt h_coeff_pos)]
    have h_div_eq : (2 * Real.exp 1 * d * L) / (2 * L / d) = Real.exp 1 * d^2 := by
      field_simp
    rw [h_div_eq, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (by positivity : (0:ℝ) < d^2))]
    rw [Real.log_exp, Real.log_pow]
    ring


  calc ↑d / 2 * Real.log (2 * L / ↑d) + -2 * L ^ 2 / (2 * L + ↑d)
      = ↑d / 2 * Real.log (2 * L / ↑d) - 2 * L ^ 2 / (2 * L + ↑d) := by ring
    _ = ↑d / 2 * (Real.log (2 * Real.exp 1 * ↑d * L) - (1 + 2 * Real.log ↑d)) -
        2 * L ^ 2 / (2 * L + ↑d) := by rw [← h_log_ratio]; ring
    _ = ↑d / 2 * Real.log (2 * Real.exp 1 * ↑d * L) - ↑d / 2 * (1 + 2 * Real.log ↑d) -
        2 * L ^ 2 / (2 * L + ↑d) := by ring
    _ = ↑d / 2 * Real.log (2 * Real.exp 1 * ↑d * L) +
        (-↑d / 2 - ↑d * Real.log ↑d - 2 * L ^ 2 / (2 * L + ↑d)) := by ring
    _ ≤ ↑d / 2 * Real.log (2 * Real.exp 1 * ↑d * L) + (-L) := by
        gcongr
        -- Equivalent to `L/(2L+d) - 1/2 ≤ ln d`.
        have h1 : L - 2 * L^2 / (2 * L + d) = L * d / (2 * L + d) := by field_simp; ring
        have h2 : L * d / (2 * L + d) = d * (L / (2 * L + d)) := by ring
        have h3 : (d : ℝ) / 2 + d * Real.log d = d * (1/2 + Real.log d) := by ring
        have h4 : L / (2 * L + d) ≤ 1/2 + Real.log d := by linarith [h_key]
        have h5 : d * (L / (2 * L + d)) ≤ d * (1/2 + Real.log d) :=
          mul_le_mul_of_nonneg_left h4 (le_of_lt hd_pos_real)
        calc -↑d / 2 - ↑d * Real.log ↑d - 2 * L ^ 2 / (2 * L + ↑d)
            = -(↑d / 2 + ↑d * Real.log ↑d) - 2 * L ^ 2 / (2 * L + ↑d) := by ring
          _ = -(↑d * (1/2 + Real.log ↑d)) - 2 * L ^ 2 / (2 * L + ↑d) := by rw [← h3]
          _ ≤ -(↑d * (L / (2 * L + ↑d))) - 2 * L ^ 2 / (2 * L + ↑d) := by linarith [h5]
          _ = -L * ↑d / (2 * L + ↑d) - 2 * L ^ 2 / (2 * L + ↑d) := by rw [← h2]; ring
          _ = -(L * ↑d / (2 * L + ↑d) + 2 * L ^ 2 / (2 * L + ↑d)) := by ring
          _ = -(L * ↑d + 2 * L ^ 2) / (2 * L + ↑d) := by rw [← add_div]; ring
          _ = -(L * (↑d + 2 * L)) / (2 * L + ↑d) := by ring_nf
          _ = -L * (2 * L + ↑d) / (2 * L + ↑d) := by ring_nf
          _ = -L := by rw [mul_div_assoc, div_self (ne_of_gt h_denom_pos)]; ring

/-- **Level-`d` inequality for indicators.** If `A` has measure `α` with `0 < α < 1` and
`d ≤ 2 ln(1/α)`, then `‖1_A^{≤d}‖₂ ≤ (2e · d · ln(1/α))^{d/2} · α`.

The proof takes `ρ² = d/(2 ln(1/α))` (so `ρ ≤ 1`) in
`indicator_trunc_from_bonami_beckner`, `‖1_A^{≤d}‖₂² ≤ ρ^{-2d} α^{2/(1+ρ²)}`, and simplifies
with `bonami_beckner_optimal_bound`. -/
lemma indicator_trunc_bound (A : Finset (Ω ι)) (d : ℕ)
    (α : ℝ) (hα : measure A = α)
    (hα_pos : 0 < α) (hα_lt : α < 1)
    (hd : (d : ℝ) ≤ 2 * Real.log (1/α)) :
    indicatorTruncNorm A d ≤
    (2 * Real.exp 1 * d * Real.log (1/α))^((d : ℝ)/2) * α := by
  -- d = 0: the truncation is the constant term
  by_cases hd_zero : d = 0
  · simp only [hd_zero, Nat.cast_zero, zero_div, Real.rpow_zero, one_mul]
    unfold indicatorTruncNorm
    -- For d = 0, lowDegreeTrunc 0 (indicator A) = avg(indicator A) = α
    have h_trunc_0 : ip (lowDegreeTrunc 0 (indicator A)) (lowDegreeTrunc 0 (indicator A)) = α^2 := by
      rw [ip_lowDegreeTrunc_self]
      have h_only_empty : ∑ S ∈ univ.filter (fun S => S.card ≤ 0), (fhat (indicator A) S)^2 =
                          (fhat (indicator A) ∅)^2 := by
        have h_filter : univ.filter (fun S : Finset ι => S.card ≤ 0) = {∅} := by
          ext S; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · intro hS; exact Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
          · intro hS; rw [hS]; simp
        rw [h_filter, Finset.sum_singleton]
      rw [h_only_empty]
      -- fhat (indicator A) ∅ = avg(indicator A) = α
      have h_fhat_empty : fhat (indicator A) ∅ = α := by
        unfold fhat
        have h_chi : χ (∅ : Finset ι) = (fun _ : Ω ι => (1 : ℝ)) := χ_empty
        simp only [h_chi]
        have h_ip_eq : ip (indicator A) (fun _ : Ω ι => (1 : ℝ)) = avg (indicator A) := by
          unfold ip avg
          congr 1
          apply Finset.sum_congr rfl; intro x _; ring
        rw [h_ip_eq, avg_indicator, hα]
      rw [h_fhat_empty]
    rw [h_trunc_0, Real.sqrt_sq hα_pos.le]
  -- d > 0: Bonami–Beckner with the optimal ρ
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_zero
  -- Let L = ln(1/α) > 0
  set L := Real.log (1/α) with hL_def
  have hL_pos : 0 < L := by
    rw [hL_def, one_div, Real.log_inv]
    exact neg_pos.mpr (Real.log_neg hα_pos hα_lt)
  -- Choose ρ = sqrt(d / (2L)), ensuring 0 < ρ ≤ 1 when d ≤ 2L
  have h_ratio_pos : 0 < d / (2 * L) := div_pos (Nat.cast_pos.mpr hd_pos) (by linarith)
  have h_ratio_le : d / (2 * L) ≤ 1 := by
    rw [div_le_one (by linarith : 0 < 2 * L)]
    exact hd
  set ρ := Real.sqrt (d / (2 * L)) with hρ_def
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr h_ratio_pos
  have hρ_le : ρ ≤ 1 := by
    rw [hρ_def]
    calc Real.sqrt (d / (2 * L)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h_ratio_le
      _ = 1 := Real.sqrt_one
  have hρ_sq : ρ^2 = d / (2 * L) := by
    rw [hρ_def, Real.sq_sqrt h_ratio_pos.le]
  have h_bb := indicator_trunc_from_bonami_beckner A d ρ hρ_pos hρ_le α hα hα_pos
  -- Take square root: indicatorTruncNorm A d ≤ ρ^{-d} · α^{1/(1+ρ²)}
  unfold indicatorTruncNorm
  have h_sqrt_bound : Real.sqrt (ip (lowDegreeTrunc d (indicator A))
                                    (lowDegreeTrunc d (indicator A))) ≤
                      Real.sqrt (ρ ^ (-(2 * d : ℤ)) * α ^ (2 / (1 + ρ^2))) :=
    Real.sqrt_le_sqrt h_bb
  -- With `ρ² = d/(2L)`: `√(ρ^{-2d}) = (2L/d)^{d/2}` and `1/(1+ρ²) = 2L/(2L+d)`, so the bound
  -- becomes the one in `bonami_beckner_optimal_bound`.

  -- Step 1: Simplify 1/(1+ρ²)
  have h_1_plus_rho_sq : 1 + ρ^2 = (2 * L + d) / (2 * L) := by
    rw [hρ_sq]
    have hL2_pos : 0 < 2 * L := by linarith
    field_simp
  have h_exp_eq : 2 / (1 + ρ^2) = 4 * L / (2 * L + d) := by
    rw [h_1_plus_rho_sq]
    have hL2_pos : 0 < 2 * L := by linarith
    have hLd_pos : 0 < 2 * L + d := by linarith
    field_simp; ring

  -- Step 2: apply `bonami_beckner_optimal_bound`
  calc Real.sqrt (ip (lowDegreeTrunc d (indicator A)) (lowDegreeTrunc d (indicator A)))
      ≤ Real.sqrt (ρ ^ (-(2 * d : ℤ)) * α ^ (2 / (1 + ρ^2))) := h_sqrt_bound
    _ ≤ (2 * Real.exp 1 * d * L) ^ ((d : ℝ) / 2) * α := by
        -- `√(ρ^{-2d} α^{4L/(2L+d)}) ≤ (2eLd)^{d/2} α`, using `ρ^{-2d} = (2L/d)^d`
        rw [h_exp_eq]
        have h_sqrt_prod : Real.sqrt (ρ ^ (-(2 * d : ℤ)) * α ^ (4 * L / (2 * L + d))) =
            Real.sqrt (ρ ^ (-(2 * d : ℤ))) * Real.sqrt (α ^ (4 * L / (2 * L + d))) := by
          apply Real.sqrt_mul
          apply zpow_nonneg (le_of_lt hρ_pos)
        rw [h_sqrt_prod]
        -- √(ρ^{-2d}) = (2L/d)^{d/2}
        have h_rho_zpow : ρ ^ (-(2 * d : ℤ)) = (2 * L / d) ^ d := by
          have hd_cast_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
          have hL2_ne : 2 * L ≠ 0 := by linarith
          have hd_ne : (d : ℝ) ≠ 0 := by linarith
          -- ρ^{-2d} = (ρ^{2d})⁻¹ = ((ρ²)^d)⁻¹ = ((d/(2L))^d)⁻¹ = (2L/d)^d
          rw [zpow_neg]
          have h1 : ρ ^ (2 * d : ℤ) = (d / (2 * L)) ^ d := by
            rw [show (2 * d : ℤ) = (2 * d : ℕ) by simp]
            rw [zpow_natCast]
            calc ρ ^ (2 * d) = (ρ ^ 2) ^ d := by rw [pow_mul]
              _ = (d / (2 * L)) ^ d := by rw [hρ_sq]
          rw [h1]
          rw [← inv_pow]
          congr 1
          rw [inv_div]
        have h_sqrt_rho : Real.sqrt (ρ ^ (-(2 * d : ℤ))) = (2 * L / d) ^ ((d : ℝ) / 2) := by
          rw [h_rho_zpow]
          have h_pos : 0 < 2 * L / d := by positivity
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h_pos.le]
          congr 1
          ring
        -- √(α^{4L/(2L+d)}) = α^{2L/(2L+d)}
        have h_sqrt_alpha : Real.sqrt (α ^ (4 * L / (2 * L + d))) =
            α ^ (2 * L / (2 * L + d)) := by
          have hLd_pos : 0 < 2 * L + d := by linarith
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hα_pos.le]
          congr 1
          field_simp
          ring
        rw [h_sqrt_rho, h_sqrt_alpha]
        exact bonami_beckner_optimal_bound d hd_pos L hL_pos α hα_pos hα_lt (by rw [hL_def]) hd

/-- Symmetry of ip. -/
lemma ip_comm (f g : Ω ι → ℝ) : ip f g = ip g f := by
  unfold ip avg
  congr 1
  apply Finset.sum_congr rfl
  intro x _; ring

/-- Cauchy-Schwarz for `ip` (absolute value version). -/
lemma ip_abs_le_sqrt_mul (f g : Ω ι → ℝ) :
    |ip f g| ≤ Real.sqrt (ip f f) * Real.sqrt (ip g g) := by
  have h_cs := ip_cauchy_schwarz f g
  have h_cs_neg : ip (fun x => -f x) g ≤
      Real.sqrt (ip (fun x => -f x) (fun x => -f x)) * Real.sqrt (ip g g) :=
    ip_cauchy_schwarz _ _
  have h_neg_ip : ip (fun x => -f x) g = -ip f g := by
    unfold ip avg
    have h : ∑ x : Ω ι, -f x * g x = -(∑ x : Ω ι, f x * g x) := by
      trans ∑ x : Ω ι, -(f x * g x)
      · apply Finset.sum_congr rfl; intro x _; ring
      · exact @Finset.sum_neg_distrib (Ω ι) ℝ _ _ (fun x => f x * g x)
    simp only [h]; ring
  have h_neg_norm : ip (fun x => -f x) (fun x => -f x) = ip f f := by
    unfold ip avg
    congr 1; apply Finset.sum_congr rfl; intro x _; ring
  rw [h_neg_ip, h_neg_norm] at h_cs_neg
  have h_upper : ip f g ≤ Real.sqrt (ip f f) * Real.sqrt (ip g g) := h_cs
  have h_lower : -ip f g ≤ Real.sqrt (ip f f) * Real.sqrt (ip g g) := h_cs_neg
  exact abs_le.mpr ⟨by linarith, h_upper⟩

/-- Level-`d` correlation bound: if `p` has degree at most `d` and `‖p‖₂ = 1`, and `A` has
measure `α` with `0 < α < 1` and `d ≤ 2 ln(1/α)`, then
`|𝔼[p · 1_A]| ≤ (2e · d · ln(1/α))^{d/2} · α`.

The proof replaces `1_A` by `1_A^{≤d}`, applies Cauchy–Schwarz, and uses
`indicator_trunc_bound`. -/
lemma level_d_inequality_bound (A : Finset (Ω ι)) (d : ℕ)
    (p : Ω ι → ℝ)
    (hp_deg : HasDegreeAtMost d p)
    (hp_norm : ip p p = 1)
    (α : ℝ) (hα : measure A = α)
    (hα_pos : 0 < α) (hα_lt : α < 1)
    (hd : (d : ℝ) ≤ 2 * Real.log (1/α)) :
    |avg (fun x => p x * indicator A x)| ≤
    (2 * Real.exp 1 * d * Real.log (1/α))^((d : ℝ)/2) * α := by
  -- Step 1: E[p · 1_A] = ⟨p, 1_A⟩ = ⟨1_A^{≤d}, p⟩ since deg(p) ≤ d
  have h_proj : ip (indicator A) p = ip (lowDegreeTrunc d (indicator A)) p :=
    ip_eq_ip_lowDegreeTrunc d (indicator A) p hp_deg
  have h_avg_eq : avg (fun x => p x * indicator A x) = ip p (indicator A) := by
    unfold ip avg
    apply congrArg
    apply Finset.sum_congr rfl; intro x _; ring
  rw [h_avg_eq, ip_comm, h_proj, ip_comm]
  -- Step 2: |⟨p, 1_A^{≤d}⟩| ≤ ‖p‖₂ · ‖1_A^{≤d}‖₂ = ‖1_A^{≤d}‖₂ (Cauchy–Schwarz)
  have hp_norm_sqrt : Real.sqrt (ip p p) = 1 := by rw [hp_norm, Real.sqrt_one]
  have h_abs_le : |ip p (lowDegreeTrunc d (indicator A))| ≤ indicatorTruncNorm A d := by
    calc |ip p (lowDegreeTrunc d (indicator A))|
        ≤ Real.sqrt (ip p p) * Real.sqrt (ip (lowDegreeTrunc d (indicator A))
                                             (lowDegreeTrunc d (indicator A))) :=
            ip_abs_le_sqrt_mul p (lowDegreeTrunc d (indicator A))
      _ = 1 * indicatorTruncNorm A d := by rw [hp_norm_sqrt]; rfl
      _ = indicatorTruncNorm A d := one_mul _
  exact le_trans h_abs_le (indicator_trunc_bound A d α hα hα_pos hα_lt hd)

/-! ## Low-degree consistency -/

/-- For `{±1}`-valued `f, g` with disagreement `δ`, the set `{f > g}` has measure at most `δ`. -/
lemma measure_posDisagree_le (f g : Ω ι → ℝ)
    (hf : IsBooleanValued f) (hg : IsBooleanValued g)
    (δ : ℝ) (hδ : disagreement f g = δ) :
    measure (posDisagree f g) ≤ δ := by
  have h := measure_pos_add_neg_eq_disagree f g hf hg
  have h_nonneg : 0 ≤ measure (negDisagree f g) := by
    unfold measure; positivity
  rw [hδ] at h
  linarith

/-- For `{±1}`-valued `f, g` with disagreement `δ`, the set `{g > f}` has measure at most `δ`. -/
lemma measure_negDisagree_le (f g : Ω ι → ℝ)
    (hf : IsBooleanValued f) (hg : IsBooleanValued g)
    (δ : ℝ) (hδ : disagreement f g = δ) :
    measure (negDisagree f g) ≤ δ := by
  have h := measure_pos_add_neg_eq_disagree f g hf hg
  have h_nonneg : 0 ≤ measure (posDisagree f g) := by
    unfold measure; positivity
  rw [hδ] at h
  linarith

/-- `⟪h, h^{≤d}⟫ = ‖h^{≤d}‖₂²`. -/
lemma ip_self_lowDegreeTrunc (d : ℕ) (h : Ω ι → ℝ) :
    ip h (lowDegreeTrunc d h) = ip (lowDegreeTrunc d h) (lowDegreeTrunc d h) := by
  rw [ip_eq_sum_fhat_mul, ip_eq_sum_fhat_mul]
  have h_split := Finset.sum_filter_add_sum_filter_not
    (s := univ) (p := fun S => S.card ≤ d)
    (f := fun S => fhat h S * fhat (lowDegreeTrunc d h) S)
  have h_high : ∑ S ∈ univ.filter (fun S => ¬S.card ≤ d),
      fhat h S * fhat (lowDegreeTrunc d h) S = 0 := by
    apply Finset.sum_eq_zero
    intro S hS; simp only [mem_filter, mem_univ, true_and] at hS
    rw [fhat_lowDegreeTrunc, ite_eq_right hS, mul_zero]
  rw [← h_split, h_high, add_zero]
  have h_split2 := Finset.sum_filter_add_sum_filter_not
    (s := univ) (p := fun S => S.card ≤ d)
    (f := fun S => fhat (lowDegreeTrunc d h) S * fhat (lowDegreeTrunc d h) S)
  have h_high2 : ∑ S ∈ univ.filter (fun S => ¬S.card ≤ d),
      fhat (lowDegreeTrunc d h) S * fhat (lowDegreeTrunc d h) S = 0 := by
    apply Finset.sum_eq_zero
    intro S hS; simp only [mem_filter, mem_univ, true_and] at hS
    rw [fhat_lowDegreeTrunc, ite_eq_right hS, zero_mul]
  rw [← h_split2, h_high2, add_zero]
  apply Finset.sum_congr rfl
  intro S hS; simp only [mem_filter, mem_univ, true_and] at hS
  simp only [fhat_lowDegreeTrunc, ite_eq_left hS]

/-- `⟪h, h⟫ ≥ 0`. -/
lemma ip_self_nonneg (h : Ω ι → ℝ) : 0 ≤ ip h h := by
  unfold ip avg
  apply mul_nonneg
  · apply div_nonneg; norm_num; simp only [Nat.cast_nonneg]
  · apply Finset.sum_nonneg; intro x _; exact mul_self_nonneg _

/-! ### Bounding the sum of two indicator truncation norms -/

/-- If `0 < δ < 1`, `d ≥ 1` and `2 ln(1/δ) < d ≤ 2 ln(2/δ)`, then
`√δ ≤ (2e·d·ln(2/δ))^{d/2} · δ`. This covers the case of `indicatorTruncNorm_sum_bound` in
which `indicator_trunc_bound` does not apply. -/
lemma sqrt_delta_le_C_mul_delta (d : ℕ) (δ : ℝ)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hd_pos : 0 < d) (hd_constraint : (d : ℝ) ≤ 2 * Real.log (2 / δ))
    (h_not : ¬ (d : ℝ) ≤ 2 * Real.log (1 / δ)) :
    Real.sqrt δ ≤ (2 * Real.exp 1 * d * Real.log (2 / δ)) ^ ((d : ℝ) / 2) * δ := by
  have hδ_nn : 0 ≤ δ := le_of_lt hδ_pos
  have hsqrt_le_one : Real.sqrt δ ≤ 1 := by
    exact (Real.sqrt_le_one).2 (le_of_lt hδ_lt)
  have hd_pos_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  -- From the global constraint, `log(2/δ) ≥ d/2`.
  have hlog_ge : (d : ℝ) / 2 ≤ Real.log (2 / δ) := by
    linarith [hd_constraint]
  -- Show the base is at least `exp 1`.
  set B : ℝ := 2 * Real.exp 1 * d * Real.log (2 / δ)
  have hB_ge_exp1 : Real.exp 1 ≤ B := by
    have hd1 : (1 : ℕ) ≤ d := Nat.succ_le_iff.2 hd_pos
    have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have h1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
      nlinarith [hd1r]
    have h2 : Real.exp 1 ≤ Real.exp 1 * (d : ℝ) ^ 2 := by
      simpa [one_mul] using mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos 1))
    have h3 : (d : ℝ) ^ 2 ≤ 2 * (d : ℝ) * Real.log (2 / δ) := by
      have h := mul_le_mul_of_nonneg_left hd_constraint (le_of_lt hd_pos_real)
      -- `d * d ≤ d * (2 * log(2/δ))`
      simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using h
    have h4 : Real.exp 1 * (d : ℝ) ^ 2 ≤ Real.exp 1 * (2 * (d : ℝ) * Real.log (2 / δ)) := by
      exact mul_le_mul_of_nonneg_left h3 (le_of_lt (Real.exp_pos 1))
    have h5 : Real.exp 1 * (2 * (d : ℝ) * Real.log (2 / δ)) ≤ B := by
      simp [B, mul_assoc, mul_left_comm, mul_comm]
    exact h2.trans (h4.trans h5)
  have hB_nn : 0 ≤ B := by
    have : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
    -- `B = 2 * exp 1 * d * log(2/δ)`; nonneg follows from `log(2/δ) ≥ d/2 ≥ 0`.
    have hlog_nn : 0 ≤ Real.log (2 / δ) := le_trans (by positivity) hlog_ge
    have hd_nn : 0 ≤ (d : ℝ) := le_of_lt hd_pos_real
    have : 0 ≤ 2 * Real.exp 1 * (d : ℝ) := by positivity
    exact mul_nonneg this hlog_nn
  -- Hence `exp(d/2) ≤ B^(d/2)`.
  have hexp_le : Real.exp ((d : ℝ) / 2) ≤ B ^ ((d : ℝ) / 2) := by
    have hpow :
        (Real.exp 1) ^ ((d : ℝ) / 2) ≤ B ^ ((d : ℝ) / 2) := by
      refine Real.rpow_le_rpow (le_of_lt (Real.exp_pos 1)) hB_ge_exp1 ?_
      positivity
    have hexp : Real.exp ((d : ℝ) / 2) = (Real.exp 1) ^ ((d : ℝ) / 2) := by
      calc
        Real.exp ((d : ℝ) / 2) = Real.exp (1 * ((d : ℝ) / 2)) := by simp
        _ = (Real.exp 1) ^ ((d : ℝ) / 2) := by simp only [one_mul, Real.exp_one_rpow]
    calc
      Real.exp ((d : ℝ) / 2) = (Real.exp 1) ^ ((d : ℝ) / 2) := hexp
      _ ≤ B ^ ((d : ℝ) / 2) := hpow
  -- From `¬ d ≤ 2 log(1/δ)`, get `1 ≤ exp(d/2) * δ`.
  have hone_le_exp : (1 : ℝ) ≤ Real.exp ((d : ℝ) / 2) * δ := by
    have hlog_lt : Real.log (1 / δ) < (d : ℝ) / 2 := by
      have : 2 * Real.log (1 / δ) < (d : ℝ) := lt_of_not_ge h_not
      linarith
    have hpos : 0 < (1 / δ) := by positivity
    have hdiv_lt : (1 / δ) < Real.exp ((d : ℝ) / 2) :=
      (Real.log_lt_iff_lt_exp hpos).1 hlog_lt
    have hmul_lt : (1 / δ) * δ < Real.exp ((d : ℝ) / 2) * δ := by
      nlinarith [hdiv_lt, hδ_pos]
    have hone_lt : (1 : ℝ) < Real.exp ((d : ℝ) / 2) * δ := by
      calc
        (1 : ℝ) = (1 / δ) * δ := by
          symm
          exact one_div_mul_cancel (ne_of_gt hδ_pos)
        _ < Real.exp ((d : ℝ) / 2) * δ := hmul_lt
    exact le_of_lt hone_lt
  have hone_le_Cδ : (1 : ℝ) ≤ B ^ ((d : ℝ) / 2) * δ := by
    have hmul : Real.exp ((d : ℝ) / 2) * δ ≤ B ^ ((d : ℝ) / 2) * δ := by
      exact mul_le_mul_of_nonneg_right hexp_le hδ_nn
    exact hone_le_exp.trans hmul
  exact hsqrt_le_one.trans hone_le_Cδ

/-- **Sum bound for indicator truncation norms.** If `μ(A₁) + μ(A₂) = δ`, `0 < δ < 1` and
`d ≤ 2 ln(2/δ)`, then
`‖1_{A₁}^{≤d}‖₂ + ‖1_{A₂}^{≤d}‖₂ ≤ (2e·d·ln(2/δ))^{d/2} · δ`.

If one set is empty, the other has measure `δ` and is bounded by `indicator_trunc_bound`
when `d ≤ 2 ln(1/δ)` and otherwise by `indicatorTruncNorm_le_sqrt_measure` and
`sqrt_delta_le_C_mul_delta`. If both are nonempty, both norms are bounded with the same
`ρ² = d/(2L)`, `L = ln(2/δ)`, by `K · αᵢ^p` with `p = 2L/(2L+d) ≤ 1`; concavity of `x ↦ x^p`
gives `α₁^p + α₂^p ≤ 2(δ/2)^p`, and `bonami_beckner_optimal_bound` at `α = δ/2` finishes. -/
lemma indicatorTruncNorm_sum_bound (A₁ A₂ : Finset (Ω ι)) (d : ℕ)
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hd_constraint : (d : ℝ) ≤ 2 * Real.log (2/δ))
    (h_sum : measure A₁ + measure A₂ = δ) :
    indicatorTruncNorm A₁ d + indicatorTruncNorm A₂ d ≤
    (2 * Real.exp 1 * d * Real.log (2/δ))^((d : ℝ)/2) * δ := by
  -- d = 0
  by_cases hd_zero : d = 0
  · simp only [hd_zero, Nat.cast_zero, zero_div, Real.rpow_zero, one_mul]
    rw [indicatorTruncNorm_zero, indicatorTruncNorm_zero]
    linarith [h_sum]

  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_zero
  set C := (2 * Real.exp 1 * d * Real.log (2/δ))^((d : ℝ)/2) with hC_def
  set α₁ := measure A₁ with hα₁_def
  set α₂ := measure A₂ with hα₂_def

  have h_α₁_nn : 0 ≤ α₁ := by unfold measure at hα₁_def; rw [hα₁_def]; positivity
  have h_α₂_nn : 0 ≤ α₂ := by unfold measure at hα₂_def; rw [hα₂_def]; positivity

  -- α₁ = 0
  by_cases h_α₁_zero : α₁ = 0
  · have h_meas_zero : measure A₁ = 0 := hα₁_def ▸ h_α₁_zero
    rw [indicatorTruncNorm_of_measure_zero A₁ d h_meas_zero, zero_add]
    have h_α₂_eq_δ : α₂ = δ := by linarith [h_sum, h_α₁_zero]
    -- Then `measure A₂ = δ`; if `d ≤ 2 ln(1/δ)` use `indicator_trunc_bound`.
    by_cases h_constraint : (d : ℝ) ≤ 2 * Real.log (1/δ)
    · -- `d ≤ 2 ln(1/δ)`
      have h_bound := indicator_trunc_bound A₂ d δ (hα₂_def ▸ h_α₂_eq_δ) hδ_pos hδ_lt h_constraint
      calc indicatorTruncNorm A₂ d
          ≤ (2 * Real.exp 1 * d * Real.log (1/δ))^((d : ℝ)/2) * δ := h_bound
        _ ≤ C * δ := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hδ_pos)
          -- `(2e·d·ln(1/δ))^{d/2} ≤ (2e·d·ln(2/δ))^{d/2}`, since `ln(1/δ) ≤ ln(2/δ)`
          apply Real.rpow_le_rpow
          · -- Base ≥ 0
            have h_log_pos : 0 < Real.log (1/δ) := by
              apply Real.log_pos; rw [one_div]
              exact (one_lt_inv₀ hδ_pos).mpr hδ_lt
            positivity
          · -- Base₁ ≤ Base₂
            have h_log_ineq : Real.log (1/δ) ≤ Real.log (2/δ) := by
              apply Real.log_le_log
              · rw [one_div]; exact inv_pos.mpr hδ_pos
              · have h1 : (1 : ℝ) ≤ 2 := by norm_num
                exact div_le_div_of_nonneg_right h1 (le_of_lt hδ_pos)
            apply mul_le_mul_of_nonneg_left h_log_ineq; positivity
          · positivity
    · -- If `d > 2 ln(1/δ)`: bound by `√δ` and use `sqrt_delta_le_C_mul_delta`.
      calc indicatorTruncNorm A₂ d
          ≤ Real.sqrt (measure A₂) := indicatorTruncNorm_le_sqrt_measure A₂ d
        _ = Real.sqrt δ := by rw [← hα₂_def, h_α₂_eq_δ]
        _ ≤ C * δ := by
          simpa [C, hC_def] using
            (sqrt_delta_le_C_mul_delta (d := d) (δ := δ) hδ_pos hδ_lt hd_pos hd_constraint
              h_constraint)

  · -- Edge case: α₂ = 0 (symmetric to above)
    by_cases h_α₂_zero : α₂ = 0
    · have h_meas_zero : measure A₂ = 0 := hα₂_def ▸ h_α₂_zero
      rw [indicatorTruncNorm_of_measure_zero A₂ d h_meas_zero, add_zero]
      have h_α₁_eq_δ : α₁ = δ := by linarith [h_sum, h_α₂_zero]
      by_cases h_constraint : (d : ℝ) ≤ 2 * Real.log (1/δ)
      · have h_bound := indicator_trunc_bound A₁ d δ (hα₁_def ▸ h_α₁_eq_δ) hδ_pos hδ_lt h_constraint
        calc indicatorTruncNorm A₁ d
            ≤ (2 * Real.exp 1 * d * Real.log (1/δ))^((d : ℝ)/2) * δ := h_bound
          _ ≤ C * δ := by
            apply mul_le_mul_of_nonneg_right _ (le_of_lt hδ_pos)
            apply Real.rpow_le_rpow
            · have h_log_pos : 0 < Real.log (1/δ) := by
                apply Real.log_pos; rw [one_div]
                exact (one_lt_inv₀ hδ_pos).mpr hδ_lt
              positivity
            · have h_log_ineq : Real.log (1/δ) ≤ Real.log (2/δ) := by
                apply Real.log_le_log
                · rw [one_div]; exact inv_pos.mpr hδ_pos
                · have h1 : (1 : ℝ) ≤ 2 := by norm_num
                  exact div_le_div_of_nonneg_right h1 (le_of_lt hδ_pos)
              apply mul_le_mul_of_nonneg_left h_log_ineq; positivity
            · positivity
      · calc indicatorTruncNorm A₁ d
            ≤ Real.sqrt (measure A₁) := indicatorTruncNorm_le_sqrt_measure A₁ d
          _ = Real.sqrt δ := by rw [← hα₁_def, h_α₁_eq_δ]
          _ ≤ C * δ := by
            simpa [C, hC_def] using
              (sqrt_delta_le_C_mul_delta (d := d) (δ := δ) hδ_pos hδ_lt hd_pos hd_constraint
                h_constraint)

    · -- Main case: both α₁ > 0 and α₂ > 0
      have h_α₁_pos : 0 < α₁ := lt_of_le_of_ne h_α₁_nn (Ne.symm h_α₁_zero)
      have h_α₂_pos : 0 < α₂ := lt_of_le_of_ne h_α₂_nn (Ne.symm h_α₂_zero)
      -- Bound both norms with the same `ρ`, `ρ² = d/(2L)` with `L = ln(2/δ)`, and compare with
      -- the split `α₁ = α₂ = δ/2` by concavity of `x ↦ x^p`.
      have hd_pos_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      have hlog_pos : 0 < Real.log (2 / δ) := by
        apply Real.log_pos
        have hδ_lt2 : δ < 2 := by linarith [hδ_lt]
        exact (one_lt_div hδ_pos).2 hδ_lt2
      set L : ℝ := Real.log (2 / δ)
      have hL_pos : 0 < L := by simpa [L] using hlog_pos
      -- Choose `ρ = sqrt(d / (2L))`.
      have h_ratio_pos : 0 < (d : ℝ) / (2 * L) := div_pos hd_pos_real (by nlinarith [hL_pos])
      have h_ratio_le : (d : ℝ) / (2 * L) ≤ 1 := by
        have hL2_pos : 0 < 2 * L := by nlinarith [hL_pos]
        rw [div_le_one hL2_pos]
        have : (d : ℝ) ≤ 2 * L := by simpa [L] using hd_constraint
        exact this
      set ρ : ℝ := Real.sqrt ((d : ℝ) / (2 * L)) with hρ_def
      have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr h_ratio_pos
      have hρ_le : ρ ≤ 1 := by
        rw [hρ_def]
        calc Real.sqrt ((d : ℝ) / (2 * L)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h_ratio_le
          _ = 1 := Real.sqrt_one
      have hρ_sq : ρ ^ 2 = (d : ℝ) / (2 * L) := by
        rw [hρ_def]
        simpa [pow_two] using (Real.sq_sqrt h_ratio_pos.le)
      -- Common factor and exponent.
      have hL2_pos : 0 < 2 * L := by nlinarith [hL_pos]
      have hK_pos : 0 < 2 * L / d := by positivity
      set K : ℝ := (2 * L / d) ^ ((d : ℝ) / 2) with hK_def
      set p : ℝ := 2 * L / (2 * L + d) with hp_def
      have hp0 : 0 ≤ p := by
        have : 0 ≤ 2 * L := le_of_lt (by nlinarith [hL_pos])
        have : 0 < 2 * L + d := by nlinarith [hL_pos, hd_pos_real]
        exact div_nonneg (by positivity) (le_of_lt this)
      have hp1 : p ≤ 1 := by
        have hden_pos : 0 < 2 * L + d := by nlinarith [hL_pos, hd_pos_real]
        -- `2L / (2L + d) ≤ 1`
        have : 2 * L ≤ 2 * L + d := by linarith [show (0 : ℝ) ≤ d from le_of_lt hd_pos_real]
        exact (div_le_one hden_pos).2 this
      -- Identities used for both `A₁` and `A₂`.
      have h_1_plus_rho_sq : 1 + ρ ^ 2 = (2 * L + d) / (2 * L) := by
        rw [hρ_sq]
        have hL2_ne : (2 * L : ℝ) ≠ 0 := by nlinarith [hL_pos]
        simp only [one_add_div hL2_ne, add_comm]
      have h_exp_eq : 2 / (1 + ρ ^ 2) = 4 * L / (2 * L + d) := by
        rw [h_1_plus_rho_sq]
        have hnum : (2 : ℝ) * (2 * L) = 4 * L := by ring
        rw [div_div_eq_mul_div]
        simp only [hnum]
      have h_rho_zpow : ρ ^ (-(2 * d : ℤ)) = (2 * L / d) ^ d := by
        rw [zpow_neg]
        have h1 : ρ ^ (2 * d : ℤ) = ((d : ℝ) / (2 * L)) ^ d := by
          rw [show (2 * d : ℤ) = (2 * d : ℕ) by simp]
          rw [zpow_natCast]
          calc ρ ^ (2 * d) = (ρ ^ 2) ^ d := by rw [pow_mul]
            _ = ((d : ℝ) / (2 * L)) ^ d := by rw [hρ_sq]
        rw [h1]
        rw [← inv_pow]
        congr 1
        rw [inv_div]
      have h_sqrt_rho : Real.sqrt (ρ ^ (-(2 * d : ℤ))) = (2 * L / d) ^ ((d : ℝ) / 2) := by
        rw [h_rho_zpow]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]
        congr 1
        ring
      -- Bound each truncation norm using the fixed `ρ`.
      have hA1 :
          indicatorTruncNorm A₁ d ≤ K * α₁ ^ p := by
        have h_bb :=
          indicator_trunc_from_bonami_beckner (A := A₁) (d := d) (ρ := ρ)
            hρ_pos hρ_le α₁ (by simp only [α₁]) h_α₁_pos
        unfold indicatorTruncNorm
        have h_sqrt_bound :
            Real.sqrt (ip (lowDegreeTrunc d (indicator A₁)) (lowDegreeTrunc d (indicator A₁))) ≤
              Real.sqrt (ρ ^ (-(2 * d : ℤ)) * α₁ ^ (2 / (1 + ρ ^ 2))) :=
          Real.sqrt_le_sqrt h_bb
        -- Rewrite the exponent and simplify the square roots as in `indicator_trunc_bound`.
        have h_sqrt_prod :
            Real.sqrt (ρ ^ (-(2 * d : ℤ)) * α₁ ^ (4 * L / (2 * L + d))) =
              Real.sqrt (ρ ^ (-(2 * d : ℤ))) * Real.sqrt (α₁ ^ (4 * L / (2 * L + d))) := by
          apply Real.sqrt_mul
          apply zpow_nonneg (le_of_lt hρ_pos)
        have h_sqrt_alpha : Real.sqrt (α₁ ^ (4 * L / (2 * L + d))) = α₁ ^ (2 * L / (2 * L + d)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h_α₁_nn]
          congr 1
          have hmul : (4 * L / (2 * L + d)) * (1 / 2 : ℝ) = 2 * L / (2 * L + d) := by
            calc
              (4 * L / (2 * L + d)) * (1 / 2 : ℝ)
                  = 4 * L * (1 / 2 : ℝ) / (2 * L + d) := by
                      simp only [one_div, div_mul_eq_mul_div]
              _ = 2 * L / (2 * L + d) := by
                      have hInv : (2⁻¹ : ℝ) = (1 / 2 : ℝ) := by norm_num
                      have hnum : (4 : ℝ) * L * (2⁻¹ : ℝ) = 2 * L := by
                        calc
                          (4 : ℝ) * L * (2⁻¹ : ℝ) = (4 : ℝ) * L * (1 / 2 : ℝ) := by
                            rw [hInv]
                          _ = 2 * L := by ring
                      simp only [one_div, hnum]
          simpa using hmul
        have : Real.sqrt (ρ ^ (-(2 * d : ℤ)) * α₁ ^ (2 / (1 + ρ ^ 2))) ≤ K * α₁ ^ p := by
          rw [h_exp_eq, h_sqrt_prod, h_sqrt_rho, h_sqrt_alpha]
        exact le_trans h_sqrt_bound this
      have hA2 :
          indicatorTruncNorm A₂ d ≤ K * α₂ ^ p := by
        have h_bb :=
          indicator_trunc_from_bonami_beckner (A := A₂) (d := d) (ρ := ρ)
            hρ_pos hρ_le α₂ (by simp only [α₂]) h_α₂_pos
        unfold indicatorTruncNorm
        have h_sqrt_bound :
            Real.sqrt (ip (lowDegreeTrunc d (indicator A₂)) (lowDegreeTrunc d (indicator A₂))) ≤
              Real.sqrt (ρ ^ (-(2 * d : ℤ)) * α₂ ^ (2 / (1 + ρ ^ 2))) :=
          Real.sqrt_le_sqrt h_bb
        have h_sqrt_prod :
            Real.sqrt (ρ ^ (-(2 * d : ℤ)) * α₂ ^ (4 * L / (2 * L + d))) =
              Real.sqrt (ρ ^ (-(2 * d : ℤ))) * Real.sqrt (α₂ ^ (4 * L / (2 * L + d))) := by
          apply Real.sqrt_mul
          apply zpow_nonneg (le_of_lt hρ_pos)
        have h_sqrt_alpha : Real.sqrt (α₂ ^ (4 * L / (2 * L + d))) = α₂ ^ (2 * L / (2 * L + d)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h_α₂_nn]
          congr 1
          have hmul : (4 * L / (2 * L + d)) * (1 / 2 : ℝ) = 2 * L / (2 * L + d) := by
            calc
              (4 * L / (2 * L + d)) * (1 / 2 : ℝ)
                  = 4 * L * (1 / 2 : ℝ) / (2 * L + d) := by
                      simp only [one_div, div_mul_eq_mul_div]
              _ = 2 * L / (2 * L + d) := by
                      have hInv : (2⁻¹ : ℝ) = (1 / 2 : ℝ) := by norm_num
                      have hnum : (4 : ℝ) * L * (2⁻¹ : ℝ) = 2 * L := by
                        calc
                          (4 : ℝ) * L * (2⁻¹ : ℝ) = (4 : ℝ) * L * (1 / 2 : ℝ) := by
                            rw [hInv]
                          _ = 2 * L := by ring
                      simp only [one_div, hnum]
          simpa using hmul
        have : Real.sqrt (ρ ^ (-(2 * d : ℤ)) * α₂ ^ (2 / (1 + ρ ^ 2))) ≤ K * α₂ ^ p := by
          rw [h_exp_eq, h_sqrt_prod, h_sqrt_rho, h_sqrt_alpha]
        exact le_trans h_sqrt_bound this
      -- Concavity: `α₁^p + α₂^p ≤ 2 * (δ/2)^p`.
      have hpow_sum :
          α₁ ^ p + α₂ ^ p ≤ 2 * ((δ / 2) ^ p) := by
        have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ p) :=
          Real.concaveOn_rpow hp0 hp1
        have hmid :=
          (hconc.2) (x := α₁) (by exact h_α₁_nn) (y := α₂) (by exact h_α₂_nn)
            (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
        have hmid' : α₁ ^ p + α₂ ^ p ≤ 2 * (((α₁ + α₂) / 2) ^ p) := by
          have := mul_le_mul_of_nonneg_left hmid (by norm_num : (0 : ℝ) ≤ 2)
          simpa [mul_add, add_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
        simpa [h_sum] using hmid'
      have hK_nn : 0 ≤ K := by
        have hbase : 0 ≤ 2 * L / d := le_of_lt hK_pos
        simpa [K] using Real.rpow_nonneg hbase ((d : ℝ) / 2)
      have hsum_trunc :
          indicatorTruncNorm A₁ d + indicatorTruncNorm A₂ d ≤ K * (2 * ((δ / 2) ^ p)) := by
        have hsum0 :
            indicatorTruncNorm A₁ d + indicatorTruncNorm A₂ d ≤ K * (α₁ ^ p) + K * (α₂ ^ p) :=
          add_le_add hA1 hA2
        have hsum1 : K * (α₁ ^ p) + K * (α₂ ^ p) = K * (α₁ ^ p + α₂ ^ p) := by ring
        have hsum2 : K * (α₁ ^ p + α₂ ^ p) ≤ K * (2 * ((δ / 2) ^ p)) := by
          refine mul_le_mul_of_nonneg_left ?_ hK_nn
          simpa [mul_assoc] using hpow_sum
        exact le_trans (le_trans hsum0 (by simp only [hsum1, Std.le_refl])) hsum2
      -- Apply `bonami_beckner_optimal_bound` at `α = δ/2` and multiply by `2`.
      have hα_half_pos : 0 < δ / 2 := by
        have : (0 : ℝ) < (2 : ℝ) := by norm_num
        exact div_pos hδ_pos this
      have hα_half_lt : δ / 2 < 1 := by
        have hhalf : δ / 2 < (1 : ℝ) / 2 := by
          have : (0 : ℝ) < (2 : ℝ) := by norm_num
          exact div_lt_div_of_pos_right hδ_lt this
        exact lt_trans hhalf (by norm_num)
      have hlog_half : Real.log (1 / (δ / 2)) = L := by
        -- `1 / (δ/2) = 2/δ`.
        simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_comm, mul_left_comm, one_mul, L]
      have hopt :
          K * (δ / 2) ^ p ≤ (2 * Real.exp 1 * d * L) ^ ((d : ℝ) / 2) * (δ / 2) := by
        have h := bonami_beckner_optimal_bound d hd_pos L hL_pos (δ / 2) hα_half_pos hα_half_lt
          (by simpa [one_div] using hlog_half) (by simpa [L] using (show (d : ℝ) ≤ 2 * L from
            by simpa [L] using hd_constraint))
        simpa [hK_def, hp_def] using h
      -- `K * (2 * (δ/2)^p) ≤ C * δ`.
      have hfinal :
          K * (2 * ((δ / 2) ^ p)) ≤ C * δ := by
        have hstep : K * (2 * ((δ / 2) ^ p)) = 2 * (K * (δ / 2) ^ p) := by ring
        rw [hstep]
        have hmul2 :
            2 * (K * (δ / 2) ^ p) ≤ 2 * ((2 * Real.exp 1 * d * L) ^ ((d : ℝ) / 2) * (δ / 2)) := by
          exact mul_le_mul_of_nonneg_left (a := (2 : ℝ)) hopt (by norm_num : (0 : ℝ) ≤ 2)
        have hstep2 :
            2 * ((2 * Real.exp 1 * d * L) ^ ((d : ℝ) / 2) * (δ / 2)) = (2 * Real.exp 1 * d * L) ^
              ((d : ℝ) / 2) * δ := by ring
        -- `C = (2*exp1*d*log(2/δ))^(d/2)` and `L = log(2/δ)`.
        have hC : C = (2 * Real.exp 1 * d * L) ^ ((d : ℝ) / 2) := by
          simp [C, hC_def, L]
        have hmul2' :
            2 * (K * (δ / 2) ^ p) ≤ (2 * Real.exp 1 * d * L) ^ ((d : ℝ) / 2) * δ :=
          le_trans hmul2 (le_of_eq hstep2)
        rw [hC]
        exact hmul2'
      exact le_trans hsum_trunc hfinal

/-- **Low-degree consistency.** If `f, g` are `{±1}`-valued with `Pr[f ≠ g] = δ`,
`0 < δ < 1`, and `d ≤ 2 ln(2/δ)`, then
`‖(f-g)^{≤d}‖₂ ≤ 2 · (2e · d · ln(2/δ))^{d/2} · δ`.

The proof bounds `‖(f-g)^{≤d}‖₂² = ⟪f - g, (f-g)^{≤d}⟫` through
`inner_product_via_indicator`, Cauchy–Schwarz against `1_{f>g}^{≤d}` and `1_{g>f}^{≤d}`, and
`indicatorTruncNorm_sum_bound`. -/
theorem low_degree_consistency (f g : Ω ι → ℝ)
    (hf : IsBooleanValued f) (hg : IsBooleanValued g)
    (δ : ℝ) (hδ : disagreement f g = δ)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (d : ℕ) (hd : (d : ℝ) ≤ 2 * Real.log (2/δ)) :
    Real.sqrt (ip (lowDegreeTrunc d (fun x => f x - g x))
                  (lowDegreeTrunc d (fun x => f x - g x))) ≤
    2 * (2 * Real.exp 1 * d * Real.log (2/δ))^((d : ℝ)/2) * δ := by
  set h := fun x => f x - g x with hdef
  set h_trunc := lowDegreeTrunc d h with h_trunc_def
  set norm_trunc := Real.sqrt (ip h_trunc h_trunc) with norm_trunc_def

  -- If the truncation is zero there is nothing to prove.
  by_cases h_zero : ip h_trunc h_trunc = 0
  · simp only [norm_trunc_def, h_zero, Real.sqrt_zero]
    apply mul_nonneg; apply mul_nonneg
    · norm_num
    · apply Real.rpow_nonneg; apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
      · norm_num
      · exact Real.exp_nonneg 1
      · exact Nat.cast_nonneg d
      · apply Real.log_nonneg; rw [le_div_iff₀ hδ_pos]; linarith
    · linarith

  have h_pos : 0 < ip h_trunc h_trunc := lt_of_le_of_ne (ip_self_nonneg _) (Ne.symm h_zero)
  have norm_pos : 0 < norm_trunc := Real.sqrt_pos.mpr h_pos

  -- `‖h^{≤d}‖₂² = ⟪h, h^{≤d}⟫`
  have h_norm_sq : norm_trunc ^ 2 = ip h h_trunc := by
    rw [norm_trunc_def, Real.sq_sqrt (le_of_lt h_pos)]
    exact (ip_self_lowDegreeTrunc d h).symm

  have h_decomp := inner_product_via_indicator f g hf hg h_trunc

  -- The measures sum to δ
  have h_meas_sum := measure_pos_add_neg_eq_disagree f g hf hg
  rw [hδ] at h_meas_sum

  set A_pos := posDisagree f g with A_pos_def
  set A_neg := negDisagree f g with A_neg_def

  have h_trunc_deg : HasDegreeAtMost d h_trunc := lowDegreeTrunc_hasDegree d h

  -- `|𝔼[h^{≤d} · 1_A]| ≤ ‖h^{≤d}‖₂ · ‖1_A^{≤d}‖₂`, by `ip_eq_ip_lowDegreeTrunc` and
  -- Cauchy–Schwarz
  have h_bound_pos : |avg (fun x => h_trunc x * indicator A_pos x)| ≤
      norm_trunc * indicatorTruncNorm A_pos d := by
    have h1 : avg (fun x => h_trunc x * indicator A_pos x) = ip h_trunc (indicator A_pos) := by
      unfold ip avg; apply congrArg; apply Finset.sum_congr rfl; intro x _; ring
    rw [h1]
    have h2 := ip_eq_ip_lowDegreeTrunc d (indicator A_pos) h_trunc h_trunc_deg
    rw [ip_comm, h2, ip_comm]
    calc |ip h_trunc (lowDegreeTrunc d (indicator A_pos))|
        ≤ Real.sqrt (ip h_trunc h_trunc) *
          Real.sqrt (ip (lowDegreeTrunc d (indicator A_pos))
                       (lowDegreeTrunc d (indicator A_pos))) := ip_abs_le_sqrt_mul _ _
      _ = norm_trunc * indicatorTruncNorm A_pos d := by rfl

  have h_bound_neg : |avg (fun x => h_trunc x * indicator A_neg x)| ≤
      norm_trunc * indicatorTruncNorm A_neg d := by
    have h1 : avg (fun x => h_trunc x * indicator A_neg x) = ip h_trunc (indicator A_neg) := by
      unfold ip avg; apply congrArg; apply Finset.sum_congr rfl; intro x _; ring
    rw [h1]
    have h2 := ip_eq_ip_lowDegreeTrunc d (indicator A_neg) h_trunc h_trunc_deg
    rw [ip_comm, h2, ip_comm]
    calc |ip h_trunc (lowDegreeTrunc d (indicator A_neg))|
        ≤ Real.sqrt (ip h_trunc h_trunc) *
          Real.sqrt (ip (lowDegreeTrunc d (indicator A_neg))
                       (lowDegreeTrunc d (indicator A_neg))) := ip_abs_le_sqrt_mul _ _
      _ = norm_trunc * indicatorTruncNorm A_neg d := by rfl

  -- Triangle inequality:
  -- |⟨h, h^{≤d}⟩| ≤ 2 |𝔼[h^{≤d} · 1_{A⁺}]| + 2 |𝔼[h^{≤d} · 1_{A⁻}]|
  have h_triangle : |ip h h_trunc| ≤
      2 * |avg (fun x => h_trunc x * indicator A_pos x)| +
      2 * |avg (fun x => h_trunc x * indicator A_neg x)| := by
    rw [h_decomp]
    set a := 2 * avg (fun x => h_trunc x * indicator A_pos x)
    set b := 2 * avg (fun x => h_trunc x * indicator A_neg x)
    have h_tri : |a - b| ≤ |a| + |b| := by
      have h1 : a - b = a + (-b) := sub_eq_add_neg a b
      rw [h1]
      calc |a + (-b)| ≤ |a| + |-b| := abs_add_le a (-b)
        _ = |a| + |b| := by rw [abs_neg]
    calc |a - b| ≤ |a| + |b| := h_tri
      _ = |2| * |avg (fun x => h_trunc x * indicator A_pos x)| +
          |2| * |avg (fun x => h_trunc x * indicator A_neg x)| := by rw [abs_mul, abs_mul]
      _ = 2 * |avg (fun x => h_trunc x * indicator A_pos x)| +
          2 * |avg (fun x => h_trunc x * indicator A_neg x)| := by norm_num

  -- `‖h^{≤d}‖₂² = ⟪h, h^{≤d}⟫ ≤ 2‖h^{≤d}‖₂ (‖1_{A⁺}^{≤d}‖₂ + ‖1_{A⁻}^{≤d}‖₂)`
  have h_ip_pos : 0 < ip h h_trunc := by
    rw [← h_norm_sq]; exact sq_pos_of_pos norm_pos

  have h_combined : norm_trunc ^ 2 ≤
      2 * norm_trunc * (indicatorTruncNorm A_pos d + indicatorTruncNorm A_neg d) := by
    rw [h_norm_sq]
    have h_abs_eq : |ip h h_trunc| = ip h h_trunc := abs_of_pos h_ip_pos
    calc ip h h_trunc
        = |ip h h_trunc| := h_abs_eq.symm
      _ ≤ 2 * |avg (fun x => h_trunc x * indicator A_pos x)| +
          2 * |avg (fun x => h_trunc x * indicator A_neg x)| := h_triangle
      _ ≤ 2 * (norm_trunc * indicatorTruncNorm A_pos d) +
          2 * (norm_trunc * indicatorTruncNorm A_neg d) := by
            apply add_le_add
            · apply mul_le_mul_of_nonneg_left h_bound_pos; norm_num
            · apply mul_le_mul_of_nonneg_left h_bound_neg; norm_num
      _ = 2 * norm_trunc * (indicatorTruncNorm A_pos d + indicatorTruncNorm A_neg d) := by ring

  -- Divide by `‖h^{≤d}‖₂ > 0`.
  have h_div : norm_trunc ≤ 2 * (indicatorTruncNorm A_pos d + indicatorTruncNorm A_neg d) := by
    have h1 : norm_trunc ^ 2 = norm_trunc * norm_trunc := sq norm_trunc
    rw [h1] at h_combined
    have h2 : norm_trunc * norm_trunc ≤ norm_trunc *
        (2 * (indicatorTruncNorm A_pos d + indicatorTruncNorm A_neg d)) := by linarith
    exact
      ForMathlib.Compat.le_of_mul_le_mul_left_of_pos_real (a := norm_trunc) (b := norm_trunc)
        (c := 2 * (indicatorTruncNorm A_pos d + indicatorTruncNorm A_neg d)) norm_pos h2

  -- `‖1_{A⁺}^{≤d}‖₂ + ‖1_{A⁻}^{≤d}‖₂ ≤ (2e·d·ln(2/δ))^{d/2} · δ`

  have h_sum_bound : indicatorTruncNorm A_pos d + indicatorTruncNorm A_neg d ≤
      (2 * Real.exp 1 * d * Real.log (2/δ))^((d : ℝ)/2) * δ :=
    indicatorTruncNorm_sum_bound A_pos A_neg d δ hδ_pos hδ_lt hd h_meas_sum

  calc norm_trunc
      ≤ 2 * (indicatorTruncNorm A_pos d + indicatorTruncNorm A_neg d) := h_div
    _ ≤ 2 * ((2 * Real.exp 1 * d * Real.log (2/δ))^((d : ℝ)/2) * δ) := by
        apply mul_le_mul_of_nonneg_left h_sum_bound; norm_num
    _ = 2 * (2 * Real.exp 1 * d * Real.log (2/δ))^((d : ℝ)/2) * δ := by ring

/-- **Low-degree closeness.** Under the hypotheses of `low_degree_consistency`,
`‖f^{≤d} - g^{≤d}‖₂ ≤ 2 · (2e · d · ln(2/δ))^{d/2} · δ`. -/
theorem low_degree_closeness (f g : Ω ι → ℝ)
    (hf : IsBooleanValued f) (hg : IsBooleanValued g)
    (δ : ℝ) (hδ : disagreement f g = δ)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (d : ℕ) (hd : (d : ℝ) ≤ 2 * Real.log (2/δ)) :
    Real.sqrt (ip (fun x => lowDegreeTrunc d f x - lowDegreeTrunc d g x)
                  (fun x => lowDegreeTrunc d f x - lowDegreeTrunc d g x)) ≤
    2 * (2 * Real.exp 1 * d * Real.log (2/δ))^((d : ℝ)/2) * δ := by
  have h_linear := lowDegreeTrunc_sub d f g
  have h_eq : (fun x => lowDegreeTrunc d f x - lowDegreeTrunc d g x) =
              lowDegreeTrunc d (fun x => f x - g x) := by
    funext x
    have := congrFun h_linear x
    linarith
  rw [h_eq]
  exact low_degree_consistency f g hf hg δ hδ hδ_pos hδ_lt d hd

end Boolean.Cube
