import Boolean.Fourier.Basic
import Boolean.Fourier.NoiseDiagonalization
import Boolean.Hypercontractivity.Bonami
import Boolean.Hypercontractivity.Gross
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.MeanInequalities

/-!
# The Bonami–Beckner inequality

For the noise operator `T_ρ` on the Boolean cube and `0 ≤ ρ ≤ 1`,
  `‖T_ρ f‖_2 ≤ ‖f‖_{1+ρ²}`
(`bonami_beckner` in squared form, `bonami_beckner_lpNorm` with the norm `lpNorm`). The proof
derives it by duality from Gross's `(2, 1 + ρ⁻²)`-hypercontractivity
`cubeSemigroup_hypercontractive`, using Hölder's inequality on the cube
(`ip_le_lp_mul_lq`) and the self-adjointness of `T_ρ` (`Tρ_self_adjoint`). The file also
records the Fourier facts used: Plancherel (`ip_eq_sum_fhat`), `L²`-contractivity of `T_ρ`, and
its action `ρ^{2t}` on the energy of a homogeneous degree-`t` function.
-/

namespace Boolean.Cube

open scoped BigOperators
open Classical Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## L^p norms on the Boolean cube -/

/-- The L^p norm on the Boolean cube: ‖f‖_p = (avg |f|^p)^{1/p}. -/
noncomputable def lpNorm (p : ℝ) (f : Ω ι → ℝ) : ℝ :=
  (avg (fun x => |f x| ^ p)) ^ (1/p)

lemma avg_abs_rpow_nonneg (p : ℝ) (f : Ω ι → ℝ) : 0 ≤ avg (fun x => |f x| ^ p) := by
  unfold avg
  have hcard_pos : 0 < (Fintype.card (Ω ι) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hc_nonneg : 0 ≤ (1 : ℝ) / (Fintype.card (Ω ι)) :=
    one_div_nonneg.mpr (le_of_lt hcard_pos)
  have hsum_nonneg : 0 ≤ ∑ x : Ω ι, |f x| ^ p := by
    refine Finset.sum_nonneg (fun x _ => ?_)
    have : 0 ≤ |f x| := abs_nonneg _
    simpa using Real.rpow_nonneg this p
  exact mul_nonneg hc_nonneg hsum_nonneg

lemma abs_rpow_two_eq_sq (x : ℝ) : |x| ^ (2 : ℝ) = x ^ (2 : ℕ) := by
  have h : |x| ^ (2 : ℝ) = |x| ^ (2 : ℕ) := by
    simp only [Real.rpow_ofNat, sq_abs]
  calc
    |x| ^ (2 : ℝ) = |x| ^ (2 : ℕ) := h
    _ = |x ^ (2 : ℕ)| := by
          simp only [sq_abs, abs_pow]
    _ = x ^ (2 : ℕ) := by
          have : 0 ≤ x ^ (2 : ℕ) := by
            simpa [pow_two] using mul_self_nonneg x
          simp only [abs_of_nonneg this]

/-- Hölder's inequality for averages on the cube: for Hölder conjugates `p, q`,
`avg (|f| |g|) ≤ ‖f‖_p ‖g‖_q`. -/
lemma avg_abs_mul_le_lp_mul_lq {p q : ℝ} (hpq : p.HolderConjugate q) (f g : Ω ι → ℝ) :
    avg (fun x => |f x| * |g x|)
      ≤ (avg (fun x => |f x| ^ p)) ^ (1 / p) * (avg (fun x => |g x| ^ q)) ^ (1 / q) := by
  classical
  have hsum :=
    Real.inner_le_Lp_mul_Lq_of_nonneg (s := (Finset.univ : Finset (Ω ι)))
      (f := fun x => |f x|) (g := fun x => |g x|) (p := p) (q := q) hpq
      (by intro x _; exact abs_nonneg _) (by intro x _; exact abs_nonneg _)
  have hsum' :
      (∑ x : Ω ι, |f x| * |g x|)
        ≤ (∑ x : Ω ι, |f x| ^ p) ^ (p⁻¹) * (∑ x : Ω ι, |g x| ^ q) ^ (q⁻¹) := by
    simpa [one_div] using hsum
  have hcard_pos : 0 < (Fintype.card (Ω ι) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  let c : ℝ := (1 : ℝ) / (Fintype.card (Ω ι))
  have hc_nonneg : 0 ≤ c := one_div_nonneg.mpr (le_of_lt hcard_pos)
  have hc_pos : 0 < c := one_div_pos.mpr hcard_pos
  have hsumf_nonneg : 0 ≤ ∑ x : Ω ι, |f x| ^ p := by
    refine Finset.sum_nonneg (fun x _ => ?_)
    have : 0 ≤ |f x| := abs_nonneg _
    simpa using Real.rpow_nonneg this p
  have hsumg_nonneg : 0 ≤ ∑ x : Ω ι, |g x| ^ q := by
    refine Finset.sum_nonneg (fun x _ => ?_)
    have : 0 ≤ |g x| := abs_nonneg _
    simpa using Real.rpow_nonneg this q
  have hmul :=
    mul_le_mul_of_nonneg_left hsum' hc_nonneg
  have hscale :
      (c * ∑ x : Ω ι, |f x| ^ p) ^ (p⁻¹) * (c * ∑ x : Ω ι, |g x| ^ q) ^ (q⁻¹)
        = c * ((∑ x : Ω ι, |f x| ^ p) ^ (p⁻¹) * (∑ x : Ω ι, |g x| ^ q) ^ (q⁻¹)) := by
    have hinv : p⁻¹ + q⁻¹ = 1 := by
      simpa using hpq.inv_add_inv_eq_one
    calc
      (c * ∑ x : Ω ι, |f x| ^ p) ^ (p⁻¹) * (c * ∑ x : Ω ι, |g x| ^ q) ^ (q⁻¹)
          = (c ^ (p⁻¹) * (∑ x : Ω ι, |f x| ^ p) ^ (p⁻¹)) *
              (c ^ (q⁻¹) * (∑ x : Ω ι, |g x| ^ q) ^ (q⁻¹)) := by
              simp only [Real.mul_rpow hc_nonneg hsumf_nonneg, Real.mul_rpow hc_nonneg hsumg_nonneg,
                mul_left_comm, mul_assoc]
      _ = (c ^ (p⁻¹) * c ^ (q⁻¹)) *
            ((∑ x : Ω ι, |f x| ^ p) ^ (p⁻¹) * (∑ x : Ω ι, |g x| ^ q) ^ (q⁻¹)) := by
            simp only [mul_left_comm, mul_assoc]
      _ = c ^ (p⁻¹ + q⁻¹) *
            ((∑ x : Ω ι, |f x| ^ p) ^ (p⁻¹) * (∑ x : Ω ι, |g x| ^ q) ^ (q⁻¹)) := by
            -- combine the `c` factors using `rpow_add`
            have hc_mul : c ^ (p⁻¹) * c ^ (q⁻¹) = c ^ (p⁻¹ + q⁻¹) := by
              simpa using (Real.rpow_add hc_pos (p⁻¹) (q⁻¹)).symm
            set D : ℝ :=
              ((∑ x : Ω ι, |f x| ^ p) ^ (p⁻¹) * (∑ x : Ω ι, |g x| ^ q) ^ (q⁻¹))
            have := congrArg (fun z : ℝ => z * D) hc_mul
            simpa [D, mul_assoc] using this
      _ = c * ((∑ x : Ω ι, |f x| ^ p) ^ (p⁻¹) * (∑ x : Ω ι, |g x| ^ q) ^ (q⁻¹)) := by
            have : c ^ (p⁻¹ + q⁻¹) = c := by
              calc
                c ^ (p⁻¹ + q⁻¹) = c ^ (1 : ℝ) := by simp [hinv]
                _ = c := by simp
            simp [this]
  have :
      c * (∑ x : Ω ι, |f x| * |g x|)
        ≤ (c * ∑ x : Ω ι, |f x| ^ p) ^ (p⁻¹) * (c * ∑ x : Ω ι, |g x| ^ q) ^ (q⁻¹) := by
    calc
      c * (∑ x : Ω ι, |f x| * |g x|)
          ≤ c * ((∑ x : Ω ι, |f x| ^ p) ^ (p⁻¹) * (∑ x : Ω ι, |g x| ^ q) ^ (q⁻¹)) := hmul
      _ = (c * ∑ x : Ω ι, |f x| ^ p) ^ (p⁻¹) * (c * ∑ x : Ω ι, |g x| ^ q) ^ (q⁻¹) := by
            symm
            exact hscale
  simpa [avg, c, mul_assoc, mul_left_comm, mul_comm] using this

/-- Hölder's inequality for the inner product: `⟪f, g⟫ ≤ ‖f‖_p ‖g‖_q` for Hölder conjugates
`p, q`. -/
lemma ip_le_lp_mul_lq {p q : ℝ} (hpq : p.HolderConjugate q) (f g : Ω ι → ℝ) :
    ip f g
      ≤ (avg (fun x => |f x| ^ p)) ^ (1 / p) * (avg (fun x => |g x| ^ q)) ^ (1 / q) := by
  have habs : ip f g ≤ avg (fun x => |f x| * |g x|) := by
    -- pointwise: `f*g ≤ |f|*|g|`
    have hpoint : ∀ x, f x * g x ≤ |f x| * |g x| := by
      intro x
      have : f x * g x ≤ |f x * g x| := le_abs_self _
      simpa [abs_mul] using this
    simpa [ip] using (avg_le_avg hpoint)
  exact le_trans habs (avg_abs_mul_le_lp_mul_lq (ι := ι) hpq f g)

/-! ## Noise operator properties -/

/-- T_ρ is contractive on L² (from Fourier diagonalization). -/
lemma Tρ_contractive_L2 (ρ : ℝ) (hρ_nonneg : 0 ≤ ρ) (hρ_le : ρ ≤ 1) (f : Ω ι → ℝ) :
    ip (Tρ ρ f) (Tρ ρ f) ≤ ip f f := by
  rw [← parseval_coeffs (Tρ ρ f), ← parseval_coeffs f]
  apply Finset.sum_le_sum
  intro S _
  have hcoef := fhat_Tρ ρ f S
  rw [hcoef]
  have h1 : (ρ ^ S.card * fhat f S) ^ 2 = ρ ^ (2 * S.card) * (fhat f S) ^ 2 := by ring
  rw [h1]
  have h2 : ρ ^ (2 * S.card) ≤ 1 := by
    apply pow_le_one₀ hρ_nonneg hρ_le
  calc ρ ^ (2 * S.card) * (fhat f S) ^ 2
      ≤ 1 * (fhat f S) ^ 2 := by
        apply mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ = (fhat f S) ^ 2 := one_mul _

/-- T_ρ scales degree-t Fourier coefficients by ρ^t. -/
lemma Tρ_scales_degree (ρ : ℝ) (f : Ω ι → ℝ) (t : ℕ)
    (hf : ∀ S, S.card ≠ t → fhat f S = 0) :
    ip (Tρ ρ f) (Tρ ρ f) = ρ ^ (2 * t) * ip f f := by
  rw [← parseval_coeffs (Tρ ρ f), ← parseval_coeffs f]
  have h1 : ∑ S : Finset ι, (fhat (Tρ ρ f) S) ^ 2 =
            ∑ S ∈ univ.filter (fun S => S.card = t), (fhat (Tρ ρ f) S) ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro S _ hS
    simp only [mem_filter, mem_univ, true_and] at hS
    push Not at hS
    have : fhat f S = 0 := hf S hS
    rw [fhat_Tρ, this, mul_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  have h2 : ∑ S : Finset ι, (fhat f S) ^ 2 =
            ∑ S ∈ univ.filter (fun S => S.card = t), (fhat f S) ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro S _ hS
    simp only [mem_filter, mem_univ, true_and] at hS
    push Not at hS
    have : fhat f S = 0 := hf S hS
    rw [this, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  rw [h1, h2]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  simp only [mem_filter, mem_univ, true_and] at hS
  rw [fhat_Tρ, hS]
  ring

/-! ## Self-adjointness and duality infrastructure -/

/-- Plancherel identity: ⟪f, g⟫ = ∑_S f̂(S) · ĝ(S). -/
lemma ip_eq_sum_fhat (f g : Ω ι → ℝ) :
    ip f g = ∑ S : Finset ι, fhat f S * fhat g S := by
  have hip : ∀ S T : Finset ι, avg (fun x => χ S x * χ T x) = if S = T then 1 else 0 := by
    intro S T; simpa [ip] using chi_orthonormal (S := S) (T := T)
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
    rw [h2, Finset.sum_eq_single T]
    · simp only [ite_true, mul_one]
    · intro S _ hST; simp only [ite_eq_right hST, mul_zero]
    · intro h; exact absurd (Finset.mem_univ T) h
  exact h_collapse

/-- The noise operator T_ρ is self-adjoint: ⟨T_ρ f, g⟩ = ⟨f, T_ρ g⟩.
    This follows from Fourier diagonalization: both sides equal ∑_S ρ^|S| f̂(S) ĝ(S). -/
lemma Tρ_self_adjoint (ρ : ℝ) (f g : Ω ι → ℝ) :
    ip (Tρ ρ f) g = ip f (Tρ ρ g) := by
  rw [ip_eq_sum_fhat (Tρ ρ f) g, ip_eq_sum_fhat f (Tρ ρ g)]
  apply Finset.sum_congr rfl
  intro S _
  rw [fhat_Tρ, fhat_Tρ]
  ring

/-- The inner product of T_ρ f with itself equals ∑_S ρ^{2|S|} (f̂(S))². -/
lemma ip_Tρ_eq_sum (ρ : ℝ) (f : Ω ι → ℝ) :
    ip (Tρ ρ f) (Tρ ρ f) = ∑ S : Finset ι, ρ^(2 * S.card) * (fhat f S)^2 := by
  rw [← parseval_coeffs (Tρ ρ f)]
  apply Finset.sum_congr rfl
  intro S _
  rw [fhat_Tρ]
  ring

/-! ## Bonami-Beckner inequality -/

/-- **Bonami-Beckner inequality** (2, q)-hypercontractivity for q = 1 + ρ².
    This is stated as: ‖T_ρ f‖_2² ≤ ‖f‖_{1+ρ²}².

    For indicator functions 1_A with measure α, this gives:
    ‖T_ρ 1_A‖_2² ≤ ‖1_A‖_{1+ρ²}² = α^{2/(1+ρ²)}

    **Proof**: For `ρ = 0`, `T_0 f = E[f]` and `|E[f]| ≤ E[|f|] = ‖f‖_1`. For `ρ > 0`, write
    `ρ = exp(-t)`; Gross's theorem (`cubeSemigroup_hypercontractive`) gives
    `‖T_ρ g‖_q ≤ ‖g‖_2` with `q = 1 + exp(2t)`, whose conjugate exponent is `1 + ρ²`. Then by
    self-adjointness of `T_ρ` and Hölder,
      `‖T_ρ f‖_2² = ⟨f, T_ρ (T_ρ f)⟩ ≤ ‖f‖_{1+ρ²} · ‖T_ρ (T_ρ f)‖_q ≤ ‖f‖_{1+ρ²} · ‖T_ρ f‖_2`,
    and dividing by `‖T_ρ f‖_2` gives the claim. -/
lemma bonami_beckner (ρ : ℝ) (hρ_nonneg : 0 ≤ ρ) (hρ_le : ρ ≤ 1) (f : Ω ι → ℝ) :
    ip (Tρ ρ f) (Tρ ρ f) ≤ (avg (fun x => |f x| ^ (1 + ρ^2))) ^ (2 / (1 + ρ^2)) := by
  classical
  by_cases hρ0 : ρ = 0
  · subst hρ0
    -- `T₀ f` is the constant function `avg f`.
    have hT0 : Tρ (ι := ι) (0 : ℝ) f = fun _ => avg f := by
      funext x
      have hx := congrFun (fourier_expand (Tρ (ι := ι) (0 : ℝ) f)) x
      simp [fhat_Tρ] at hx
      -- collapse the Fourier sum: only the empty set survives
      have hsum :
          (∑ S : Finset ι, ((0 : ℝ) ^ S.card * fhat f S) * χ S x)
            = ((0 : ℝ) ^ (0 : ℕ) * fhat f (∅ : Finset ι)) * χ (∅ : Finset ι) x := by
        rw [Finset.sum_eq_single (∅ : Finset ι)]
        · simp only [card_empty, pow_zero, fhat_empty, one_mul, chi_empty, mul_one]
        · intro S _ hS
          have hcard : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.2 hS)
          simp only [ne_eq, hcard.ne', not_false_eq_true, zero_pow, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ (∅ : Finset ι)) h
      -- `0^0 = 1`, `χ ∅ = 1`, and `f̂(∅) = avg f`
      simpa [hsum, fhat_empty] using hx
    have habs : |avg f| ≤ avg (fun x => |f x|) := by
      have hcard_pos : 0 < (Fintype.card (Ω ι) : ℝ) := by
        exact_mod_cast Fintype.card_pos
      have hc_nonneg : 0 ≤ (1 : ℝ) / (Fintype.card (Ω ι)) := one_div_nonneg.mpr (le_of_lt hcard_pos)
      have hsum : |∑ x : Ω ι, f x| ≤ ∑ x : Ω ι, |f x| := by
        simpa using (Finset.abs_sum_le_sum_abs (s := (Finset.univ : Finset (Ω ι))) (f := f))
      unfold avg
      have :
          |(1 : ℝ) / (Fintype.card (Ω ι)) * ∑ x : Ω ι, f x|
            ≤ (1 : ℝ) / (Fintype.card (Ω ι)) * ∑ x : Ω ι, |f x| := by
        -- `|c * s| = c * |s|` and `|s| ≤ ∑ |f|`
        calc
          |(1 : ℝ) / (Fintype.card (Ω ι)) * ∑ x : Ω ι, f x|
              = (1 : ℝ) / (Fintype.card (Ω ι)) * |∑ x : Ω ι, f x| := by
                    simp only [Fintype.card_pi, Fintype.card_bool, prod_const, card_univ,
                      Nat.cast_pow, Nat.cast_ofNat, one_div, abs_mul, abs_inv, abs_pow,
                      Nat.abs_ofNat]
          _ ≤ (1 : ℝ) / (Fintype.card (Ω ι)) * ∑ x : Ω ι, |f x| := by
                gcongr
      simpa [abs_mul, abs_of_nonneg hc_nonneg] using this
    -- reduce to `|avg f| ≤ avg |f|` and square
    have hL :
        ip (Tρ (ι := ι) (0 : ℝ) f) (Tρ (ι := ι) (0 : ℝ) f) = (avg f) ^ (2 : ℕ) := by
      simp only [ip, avg, Fintype.card_pi, Fintype.card_bool, prod_const, card_univ, Nat.cast_pow,
        Nat.cast_ofNat, one_div, hT0, mul_left_comm, mul_comm, sum_const, nsmul_eq_mul, ne_eq,
        pow_eq_zero_iff', OfNat.ofNat_ne_zero, false_and, not_false_eq_true, mul_inv_cancel_left₀,
        pow_two]
    -- RHS at `ρ = 0` is `(avg |f|)^2`
    have hR :
        (avg (fun x => |f x| ^ (1 + (0 : ℝ) ^ 2))) ^ (2 / (1 + (0 : ℝ) ^ 2))
          = (avg (fun x => |f x|)) ^ (2 : ℕ) := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.rpow_one,
        div_one, Real.rpow_ofNat]
    rw [hL, hR]
    have habs' : 0 ≤ avg (fun x => |f x|) := by
      simpa [Real.rpow_one] using (avg_abs_rpow_nonneg (ι := ι) (p := (1 : ℝ)) f)
    have : (|avg f|) ^ (2 : ℕ) ≤ (avg (fun x => |f x|)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    simpa [pow_two, abs_mul, abs_of_nonneg habs'] using this
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nonneg (Ne.symm hρ0)
    -- parameterize by time `t = -log ρ`, so that `exp (-t) = ρ`
    set t : ℝ := -Real.log ρ
    have ht : 0 ≤ t := by
      have hlog : Real.log ρ ≤ 0 := by
        have := Real.log_le_log hρ_pos hρ_le
        simpa using this
      dsimp only [t]
      linarith
    have hρ_exp : Real.exp (-t) = ρ := by
      dsimp only [t]
      simp only [neg_neg, Real.exp_log hρ_pos]
    let q : ℝ := grossQ t
    have hq : 1 < q := by
      simpa [q] using grossQ_one_lt t
    let p : ℝ := Real.conjExponent q
    have hpq : p.HolderConjugate q := by
      -- `q` and its conjugate exponent are Hölder conjugates
      simpa [p] using (Real.HolderConjugate.conjExponent (p := q) hq).symm
    have hp_eq : p = 1 + ρ ^ 2 := by
      -- `p = q / (q - 1)` and `q = 1 + exp(2t)`.
      dsimp [p, Real.conjExponent, q, grossQ]
      have hEpos : 0 < Real.exp (2 * t) := Real.exp_pos _
      have hEne : (Real.exp (2 * t)) ≠ 0 := ne_of_gt hEpos
      -- relate `exp (-2t)` to `ρ^2` using `exp (-t) = ρ`
      have hexp : Real.exp (-2 * t) = ρ ^ (2 : ℕ) := by
        have ht2 : (-2 : ℝ) * t = (-t) + (-t) := by ring
        calc
          Real.exp (-2 * t) = Real.exp ((-t) + (-t)) := by simp only [ht2]
          _ = Real.exp (-t) * Real.exp (-t) := by simp only [Real.exp_add]
          _ = ρ * ρ := by simp only [hρ_exp]
          _ = ρ ^ (2 : ℕ) := by simp only [pow_two]
      -- `(1 + E) / E = 1 + E⁻¹ = 1 + exp(-2t) = 1 + ρ^2`
      calc
        (1 + Real.exp (2 * t)) / ((1 + Real.exp (2 * t)) - 1)
            = (1 + Real.exp (2 * t)) / Real.exp (2 * t) := by simp only [add_sub_cancel_left]
        _ = (1 + Real.exp (2 * t)) / Real.exp (2 * t) := rfl
        _ = 1 + (1 / Real.exp (2 * t)) := by
                simp only [add_div, one_div, ne_eq, hEne, not_false_eq_true, div_self, add_comm]
        _ = 1 + Real.exp (-2 * t) := by
              have h1 : (1 / Real.exp (2 * t)) = Real.exp (-(2 * t)) := by
                simpa [one_div] using (Real.exp_neg (2 * t)).symm
              have h2 : Real.exp (-(2 * t)) = Real.exp (-2 * t) := by
                congr 1
                ring
              simp only [h1, h2, neg_mul]
        _ = 1 + ρ ^ (2 : ℕ) := by
              rw [hexp]
    -- hypercontractivity `L² → L^q` for `Tρ` from Gross
    have hHC (g : Ω ι → ℝ) :
        (avg (fun x => |Tρ (ι := ι) ρ g x| ^ q)) ^ (1 / q)
          ≤ (avg (fun x => |g x| ^ (2 : ℝ))) ^ ((1 : ℝ) / 2) := by
      have h := cubeSemigroup_hypercontractive (ι := ι) t ht g
      -- `cubeSemigroup t = T_{exp(-t)}`
      simpa [q, cubeSemigroup_eq_Tρ (ι := ι) t g, hρ_exp] using h
    -- duality: `⟪Tρ f, g⟫ = ⟪f, Tρ g⟫` and Hölder + hypercontractivity
    have hdual (g : Ω ι → ℝ) :
        ip (Tρ (ι := ι) ρ f) g
          ≤ (avg (fun x => |f x| ^ p)) ^ (1 / p) * (avg (fun x => |g x| ^ (2 : ℝ))) ^ ((1 : ℝ) / 2) := by
      have hself : ip (Tρ (ι := ι) ρ f) g = ip f (Tρ (ι := ι) ρ g) := Tρ_self_adjoint (ι := ι) ρ f g
      -- Hölder on `ip f (Tρ g)`, then hypercontractivity on `Tρ g`
      have hH :
          ip f (Tρ (ι := ι) ρ g)
            ≤ (avg (fun x => |f x| ^ p)) ^ (1 / p) * (avg (fun x => |Tρ (ι := ι) ρ g x| ^ q)) ^ (1 / q) :=
        ip_le_lp_mul_lq (ι := ι) (p := p) (q := q) hpq f (Tρ (ι := ι) ρ g)
      have hq_le : (avg (fun x => |Tρ (ι := ι) ρ g x| ^ q)) ^ (1 / q)
          ≤ (avg (fun x => |g x| ^ (2 : ℝ))) ^ ((1 : ℝ) / 2) := hHC g
      calc
        ip (Tρ (ι := ι) ρ f) g
            = ip f (Tρ (ι := ι) ρ g) := hself
        _ ≤ (avg (fun x => |f x| ^ p)) ^ (1 / p) * (avg (fun x => |Tρ (ι := ι) ρ g x| ^ q)) ^ (1 / q) := hH
        _ ≤ (avg (fun x => |f x| ^ p)) ^ (1 / p) * (avg (fun x => |g x| ^ (2 : ℝ))) ^ ((1 : ℝ) / 2) := by
              have hfLp_nonneg : 0 ≤ (avg (fun x => |f x| ^ p)) ^ (1 / p) := by
                have havg_nonneg : 0 ≤ avg (fun x => |f x| ^ p) := by
                  unfold avg
                  have hcard_pos : 0 < (Fintype.card (Ω ι) : ℝ) := by
                    exact_mod_cast Fintype.card_pos
                  have hc_nonneg : 0 ≤ (1 : ℝ) / (Fintype.card (Ω ι)) :=
                    one_div_nonneg.mpr (le_of_lt hcard_pos)
                  have hsum_nonneg : 0 ≤ ∑ x : Ω ι, |f x| ^ p := by
                    refine Finset.sum_nonneg (fun x _ => ?_)
                    have : 0 ≤ |f x| := abs_nonneg _
                    simpa using Real.rpow_nonneg this p
                  exact mul_nonneg hc_nonneg hsum_nonneg
                exact Real.rpow_nonneg havg_nonneg _
              exact mul_le_mul_of_nonneg_left hq_le hfLp_nonneg
    -- apply `hdual` with `g = Tρ f` and close by dividing through by `sqrt`
    have hA :
        ip (Tρ (ι := ι) ρ f) (Tρ (ι := ι) ρ f)
          ≤ (avg (fun x => |f x| ^ p)) ^ (1 / p) *
              (avg (fun x => |Tρ (ι := ι) ρ f x| ^ (2 : ℝ))) ^ ((1 : ℝ) / 2) := by
      simpa using hdual (Tρ (ι := ι) ρ f)
    -- rewrite the `L²` term as `sqrt` of the energy
    set A : ℝ := ip (Tρ (ι := ι) ρ f) (Tρ (ι := ι) ρ f)
    have hA_nonneg : 0 ≤ A := by
      dsimp [A, ip]
      unfold avg
      have hcard_pos : 0 < (Fintype.card (Ω ι) : ℝ) := by
        exact_mod_cast Fintype.card_pos
      have hc_nonneg : 0 ≤ (1 : ℝ) / (Fintype.card (Ω ι)) :=
        one_div_nonneg.mpr (le_of_lt hcard_pos)
      have hsum_nonneg : 0 ≤ ∑ x : Ω ι, Tρ (ι := ι) ρ f x * Tρ (ι := ι) ρ f x := by
        refine Finset.sum_nonneg (fun x _ => ?_)
        exact mul_self_nonneg (Tρ (ι := ι) ρ f x)
      exact mul_nonneg hc_nonneg hsum_nonneg
    have hL2 : (avg (fun x => |Tρ (ι := ι) ρ f x| ^ (2 : ℝ))) = A := by
      dsimp only [A, ip]
      congr 1
      funext x
      calc
        |Tρ (ι := ι) ρ f x| ^ (2 : ℝ) = (Tρ (ι := ι) ρ f x) ^ (2 : ℕ) := abs_rpow_two_eq_sq _
        _ = Tρ (ι := ι) ρ f x * Tρ (ι := ι) ρ f x := by simp [pow_two]
    have hA' : A ≤ (avg (fun x => |f x| ^ p)) ^ (1 / p) * (A ^ ((1 : ℝ) / 2)) := by
      have hA0 :
          A ≤ (avg (fun x => |f x| ^ p)) ^ (1 / p) *
                (avg (fun x => |Tρ (ι := ι) ρ f x| ^ (2 : ℝ))) ^ ((1 : ℝ) / 2) := by
        dsimp only [A]
        exact hA
      have hA0' := hA0
      rw [hL2] at hA0'
      exact hA0'
    -- conclude `A ≤ ‖f‖_p^2`
    by_cases hAz : A = 0
    · -- `A = 0` reduces to nonnegativity of the RHS
      have hR_nonneg : 0 ≤ (avg (fun x => |f x| ^ (1 + ρ ^ 2))) ^ (2 / (1 + ρ ^ 2)) := by
        have havg_nonneg : 0 ≤ avg (fun x => |f x| ^ (1 + ρ ^ 2)) := by
          unfold avg
          have hcard_pos : 0 < (Fintype.card (Ω ι) : ℝ) := by
            exact_mod_cast Fintype.card_pos
          have hc_nonneg : 0 ≤ (1 : ℝ) / (Fintype.card (Ω ι)) :=
            one_div_nonneg.mpr (le_of_lt hcard_pos)
          have hsum_nonneg : 0 ≤ ∑ x : Ω ι, |f x| ^ (1 + ρ ^ 2) := by
            refine Finset.sum_nonneg (fun x _ => ?_)
            have : 0 ≤ |f x| := abs_nonneg _
            simpa using Real.rpow_nonneg this (1 + ρ ^ 2)
          exact mul_nonneg hc_nonneg hsum_nonneg
        exact Real.rpow_nonneg havg_nonneg _
      simpa [hAz] using hR_nonneg
    · have hApos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hAz)
      have hsqrtpos : 0 < Real.sqrt A := Real.sqrt_pos.2 hApos
      -- divide `A ≤ B * √A` by `√A` and square
      have hB : Real.sqrt A ≤ (avg (fun x => |f x| ^ p)) ^ (1 / p) := by
        have hsqrt : A ^ ((1 : ℝ) / 2) = Real.sqrt A := by
          simpa using (Real.sqrt_eq_rpow A).symm
        have hineq' : A ≤ (avg (fun x => |f x| ^ p)) ^ (1 / p) * Real.sqrt A := by
          have h := hA'
          rw [hsqrt] at h
          exact h
        have hdiv : A / Real.sqrt A ≤ (avg (fun x => |f x| ^ p)) ^ (1 / p) :=
          (div_le_iff₀ hsqrtpos).2 (by simpa [mul_assoc, mul_left_comm, mul_comm] using hineq')
        -- `A / √A = √A`
        simpa [Real.div_sqrt, hA_nonneg] using hdiv
      have hsq : A ≤ ((avg (fun x => |f x| ^ p)) ^ (1 / p)) ^ (2 : ℕ) := by
        have : Real.sqrt A ^ (2 : ℕ) ≤ ((avg (fun x => |f x| ^ p)) ^ (1 / p)) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (Real.sqrt_nonneg A) hB 2
        simpa [pow_two, Real.sq_sqrt hA_nonneg] using this
      -- rewrite the RHS as `(avg |f|^p)^(2/p)`
      have havg_nonneg : 0 ≤ avg (fun x => |f x| ^ p) := by
        unfold avg
        have hcard_pos : 0 < (Fintype.card (Ω ι) : ℝ) := by
          exact_mod_cast Fintype.card_pos
        have hc_nonneg : 0 ≤ (1 : ℝ) / (Fintype.card (Ω ι)) :=
          one_div_nonneg.mpr (le_of_lt hcard_pos)
        have hsum_nonneg : 0 ≤ ∑ x : Ω ι, |f x| ^ p := by
          refine Finset.sum_nonneg (fun x _ => ?_)
          have : 0 ≤ |f x| := abs_nonneg _
          simpa using Real.rpow_nonneg this p
        exact mul_nonneg hc_nonneg hsum_nonneg
      have hpow :
          ((avg (fun x => |f x| ^ p)) ^ (1 / p)) ^ (2 : ℕ)
            = (avg (fun x => |f x| ^ p)) ^ (2 / p) := by
        set x : ℝ := avg (fun x => |f x| ^ p)
        have hx : 0 ≤ x := by simpa [x] using havg_nonneg
        calc
          (x ^ (1 / p)) ^ (2 : ℕ) = (x ^ (1 / p)) ^ (2 : ℝ) := by
            symm
            simp only [one_div, Real.rpow_ofNat]
          _ = x ^ ((1 / p) * 2) := by
            simpa using (Real.rpow_mul hx (1 / p) 2).symm
          _ = x ^ (2 / p) := by
            have : (1 / p) * 2 = 2 / p := by ring
            rw [this]
      have hfinal : A ≤ (avg (fun x => |f x| ^ p)) ^ (2 / p) :=
        le_trans hsq (le_of_eq hpow)
      have : A ≤ (avg (fun x => |f x| ^ (1 + ρ ^ 2))) ^ (2 / (1 + ρ ^ 2)) := by
        simpa [hp_eq] using hfinal
      simpa [A] using this

lemma ip_self_eq_avg_abs_rpow_two (f : Ω ι → ℝ) :
    ip f f = avg (fun x => |f x| ^ (2 : ℝ)) := by
  unfold ip
  congr 1
  funext x
  calc
    f x * f x = f x ^ (2 : ℕ) := by simp [pow_two]
    _ = |f x| ^ (2 : ℝ) := by
      symm
      simp only [Real.rpow_ofNat, sq_abs]

/-- Bonami-Beckner inequality in `L^p` norm form: `‖T_ρ f‖_2 ≤ ‖f‖_{1+ρ²}` for `0 ≤ ρ ≤ 1`. -/
theorem bonami_beckner_lpNorm (ρ : ℝ) (hρ_nonneg : 0 ≤ ρ) (hρ_le : ρ ≤ 1) (f : Ω ι → ℝ) :
    lpNorm 2 (Tρ ρ f) ≤ lpNorm (1 + ρ ^ 2) f := by
  classical
  have h :=
    bonami_beckner (ι := ι) (ρ := ρ) hρ_nonneg hρ_le f
  have hL_nonneg : 0 ≤ ip (Tρ (ι := ι) ρ f) (Tρ (ι := ι) ρ f) := by
    -- `⟪g,g⟫ = avg (g^2) ≥ 0`
    dsimp [ip]
    unfold avg
    have hcard_pos : 0 < (Fintype.card (Ω ι) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hc_nonneg : 0 ≤ (1 : ℝ) / (Fintype.card (Ω ι)) :=
      one_div_nonneg.mpr (le_of_lt hcard_pos)
    have hsum_nonneg :
        0 ≤ ∑ x : Ω ι, Tρ (ι := ι) ρ f x * Tρ (ι := ι) ρ f x := by
      refine Finset.sum_nonneg (fun x _ => ?_)
      exact mul_self_nonneg (Tρ (ι := ι) ρ f x)
    exact mul_nonneg hc_nonneg hsum_nonneg
  have h' :=
    Real.rpow_le_rpow hL_nonneg h (by norm_num : 0 ≤ ((1 : ℝ) / 2))
  have hx : 0 ≤ avg (fun x => |f x| ^ (1 + ρ ^ 2)) :=
    avg_abs_rpow_nonneg (ι := ι) (p := (1 + ρ ^ 2)) f
  have hrpow :
      ((avg (fun x => |f x| ^ (1 + ρ ^ 2))) ^ (2 / (1 + ρ ^ 2))) ^ ((1 : ℝ) / 2)
        = (avg (fun x => |f x| ^ (1 + ρ ^ 2))) ^ (1 / (1 + ρ ^ 2)) := by
    -- `(x^(2/p))^(1/2) = x^(1/p)` for `x ≥ 0`.
    have :
        ((avg (fun x => |f x| ^ (1 + ρ ^ 2))) ^ (2 / (1 + ρ ^ 2))) ^ ((1 : ℝ) / 2)
          = (avg (fun x => |f x| ^ (1 + ρ ^ 2))) ^ ((2 / (1 + ρ ^ 2)) * ((1 : ℝ) / 2)) := by
      simpa using
        (Real.rpow_mul hx (2 / (1 + ρ ^ 2)) ((1 : ℝ) / 2)).symm
    have hexp : (2 / (1 + ρ ^ 2)) * (2 : ℝ)⁻¹ = (1 + ρ ^ 2)⁻¹ := by
      simp only [div_eq_mul_inv, mul_comm, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        mul_inv_cancel_right₀]
    refine this.trans ?_
    simp only [one_div, hexp]
  have hip :
      ip (Tρ (ι := ι) ρ f) (Tρ (ι := ι) ρ f)
        = avg (fun x => |Tρ (ι := ι) ρ f x| ^ (2 : ℝ)) :=
    ip_self_eq_avg_abs_rpow_two (ι := ι) (Tρ (ι := ι) ρ f)
  have h'' :
      ip (Tρ (ι := ι) ρ f) (Tρ (ι := ι) ρ f) ^ ((1 : ℝ) / 2)
        ≤ (avg (fun x => |f x| ^ (1 + ρ ^ 2))) ^ (1 / (1 + ρ ^ 2)) := by
    refine le_trans h' ?_
    exact le_of_eq hrpow
  have h''' :
      (avg (fun x => |Tρ (ι := ι) ρ f x| ^ (2 : ℝ))) ^ ((1 : ℝ) / 2)
        ≤ (avg (fun x => |f x| ^ (1 + ρ ^ 2))) ^ (1 / (1 + ρ ^ 2)) := by
    simpa [hip] using h''
  simpa [lpNorm] using h'''

end Boolean.Cube
