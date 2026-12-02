import Gaussian.KindlerODonnell.Invariance.Tools
import Invariance.FKMW.CubeGaussian.Moments.HigherHalf
import Invariance.FKMW.CubeGaussian.Telescoped
import Invariance.FKMW.CubeGaussian.Bridge
import Invariance.FKMW.CubeGaussian.Moments.Integrable

/-!
# Fourth-order Lindeberg invariance at `p = ½`

For a `C⁴` test function `ψ` with bounded derivatives and `|ψ''''| ≤ M`, and a multilinear `q` of
degree `≤ d` with `∑ coeff² ≤ 1` and all influences `≤ τ`,

  `|𝔼_X ψ(q(X)) - 𝔼_x ψ(q(x))| ≤ M · K^{2d} · τ · d`,   `K = replaceOnK ½`.

Because the Rademacher and the Gaussian coordinate have the same first *three* moments
(`0, 1, 0`), the third-order Taylor terms cancel in each Lindeberg swap, leaving the fourth-order
remainder `(M/24) 𝔼[(∂_k q)⁴] (𝔼 x⁴ + 𝔼 g⁴) = (M/6) 𝔼[(∂_k q)⁴]`, and hypercontractivity
(`𝔼 (∂_k q)⁴ ≤ K^{2d} Inf_k²`) bounds the sum by `M K^{2d} τ ∑ Inf_k ≤ M K^{2d} τ d`.

* `abs_taylor3_le`: third-order Taylor with fourth-order Lagrange remainder.
* `singleSwap_fourth`: abstract one-coordinate swap with three matching moments.
* `stage_swap_fourth`: the swap of one coordinate on the hybrid product space of
  `Invariance.FKMW.CubeGaussian` at `p = ½`.
* `smooth_invariance_fourth`: the telescoped bound (the main result).
* `abs_invariance_mollified`, `abs_invariance_trivial`: the absolute-value functional `𝔼|q|`,
  compared through a `C⁴` uniform approximation of `|·|`, and the trivial bound `2`.

These are the invariance estimates behind `invariance_abs` (the absolute-value form of the
invariance principle of Mossel, O'Donnell and Oleszkiewicz) in
`Gaussian.KindlerODonnell.Invariance.Basic`.
-/

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

namespace Gaussian.KindlerODonnell
namespace Cube
namespace InvTools
open Boolean

/-! ### Taylor -/

/-- Third-order Taylor expansion with fourth-order Lagrange remainder. -/
lemma abs_taylor3_le {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 4 ψ) {M : ℝ}
    (hM : ∀ t, |iteratedDeriv 4 ψ t| ≤ M) (a h : ℝ) :
    |ψ (a + h) - (ψ a + deriv ψ a * h + iteratedDeriv 2 ψ a * h ^ 2 / 2 +
        iteratedDeriv 3 ψ a * h ^ 3 / 6)| ≤ M * h ^ 4 / 24 := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hne : a ≠ a + h := by intro e; apply hh; linarith
  have hcd : ContDiffOn ℝ ((3 : ℕ) + 1) ψ (Set.uIcc a (a + h)) := by
    exact_mod_cast hψ.contDiffOn
  obtain ⟨c, -, hc⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hcd
  have hU : UniqueDiffOn ℝ (Set.uIcc a (a + h)) := uniqueDiffOn_uIcc hne
  have hmem : a ∈ Set.uIcc a (a + h) := Set.left_mem_uIcc
  have hw : ∀ j : ℕ, j ≤ 4 →
      iteratedDerivWithin j ψ (Set.uIcc a (a + h)) a = iteratedDeriv j ψ a := fun j hj =>
    iteratedDerivWithin_eq_iteratedDeriv hU
      ((hψ.of_le (by exact_mod_cast hj)).contDiffAt) hmem
  have hT : taylorWithinEval ψ 3 (Set.uIcc a (a + h)) a (a + h) =
      ψ a + deriv ψ a * h + iteratedDeriv 2 ψ a * h ^ 2 / 2 + iteratedDeriv 3 ψ a * h ^ 3 / 6 := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, smul_eq_mul]
    rw [hw 1 (by norm_num), hw 2 (by norm_num), hw 3 (by norm_num), iteratedDeriv_one]
    simp only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one, add_sub_cancel_left]
    ring
  rw [hT] at hc
  rw [hc]
  have h4 : |iteratedDeriv (3 + 1) ψ c| ≤ M := hM c
  have hfac : ((3 + 1).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfac, add_sub_cancel_left, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24),
    show (3 + 1 : ℕ) = 4 from rfl, abs_pow, show |h| ^ 4 = h ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
  have := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ h ^ 4)
  linarith [show M * h ^ 4 / 24 - |iteratedDeriv 4 ψ c| * h ^ 4 / 24 =
    (M * h ^ 4 - |iteratedDeriv 4 ψ c| * h ^ 4) / 24 by ring]

/-! ### Abstract one-coordinate swap -/

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `|f|^j ≤ 1 + f⁴` for `j ≤ 4`, so `f⁴ ∈ L¹` gives `f^j ∈ L¹` on a probability space. -/
lemma integrable_pow_of_pow_four {f : Ω → ℝ} (hf : Measurable f)
    (hf4 : Integrable (fun ω => f ω ^ 4) μ) {j : ℕ} (hj : j ≤ 4) :
    Integrable (fun ω => f ω ^ j) μ := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hf4) (hf.pow_const j).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have h4 : f ω ^ 4 = |f ω| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  rw [h4]
  rcases le_total |f ω| 1 with h | h
  · have := pow_le_one₀ (abs_nonneg (f ω)) h (n := j)
    have : 0 ≤ |f ω| ^ 4 := by positivity
    linarith
  · have := pow_le_pow_right₀ h hj
    linarith

variable {W A B : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
lemma indep_integral_mul (hW : Measurable W) (hA : Measurable A) (hB : Measurable B)
    (hi : IndepFun W (fun ω => (A ω, B ω)) μ) {F : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hF : Measurable F) (hg : Measurable g) :
    ∫ ω, F (A ω, B ω) * g (W ω) ∂μ = (∫ ω, F (A ω, B ω) ∂μ) * ∫ ω, g (W ω) ∂μ := by
  have h := (hi.comp hg hF).integral_fun_mul_eq_mul_integral
    (hg.comp hW).aestronglyMeasurable (hF.comp (hA.prodMk hB)).aestronglyMeasurable
  simp only [Function.comp] at h
  rw [mul_comm, ← h]
  congr 1; funext ω; ring

omit [IsProbabilityMeasure μ] in
lemma indep_integrable_mul (hi : IndepFun W (fun ω => (A ω, B ω)) μ) {F : ℝ × ℝ → ℝ}
    {g : ℝ → ℝ} (hF : Measurable F) (hg : Measurable g)
    (hFi : Integrable (fun ω => F (A ω, B ω)) μ) (hgi : Integrable (fun ω => g (W ω)) μ) :
    Integrable (fun ω => F (A ω, B ω) * g (W ω)) μ := by
  have h := (hi.comp hg hF).symm.integrable_mul hFi hgi
  exact h

/-- One side of the swap: the third-order Taylor expansion of `ψ(A + W B)` integrates to an
expression in the first three moments of `W`, up to a fourth-order remainder. -/
lemma swap_side (hW : Measurable W) (hA : Measurable A) (hB : Measurable B)
    (hi : IndepFun W (fun ω => (A ω, B ω)) μ)
    (hW4 : Integrable (fun ω => W ω ^ 4) μ) (hB4 : Integrable (fun ω => B ω ^ 4) μ)
    (hAi : Integrable A μ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 4 ψ) {A0 L A1 A2 A3 M : ℝ} (hψ0 : ∀ t, |ψ t| ≤ A0 + L * |t|)
    (hψ1 : ∀ t, |deriv ψ t| ≤ A1) (hψ2 : ∀ t, |iteratedDeriv 2 ψ t| ≤ A2)
    (hψ3 : ∀ t, |iteratedDeriv 3 ψ t| ≤ A3) (hψ4 : ∀ t, |iteratedDeriv 4 ψ t| ≤ M) :
    ∃ R : ℝ, |R| ≤ M / 24 * ((∫ ω, B ω ^ 4 ∂μ) * ∫ ω, W ω ^ 4 ∂μ) ∧
      ∫ ω, ψ (A ω + W ω * B ω) ∂μ =
        ∫ ω, ψ (A ω) ∂μ + (∫ ω, deriv ψ (A ω) * B ω ∂μ) * (∫ ω, W ω ∂μ) +
          (∫ ω, iteratedDeriv 2 ψ (A ω) * B ω ^ 2 ∂μ) * (∫ ω, W ω ^ 2 ∂μ) / 2 +
          (∫ ω, iteratedDeriv 3 ψ (A ω) * B ω ^ 3 ∂μ) * (∫ ω, W ω ^ 3 ∂μ) / 6 + R := by
  -- measurability of the derivatives
  have hc : ∀ j : ℕ, j ≤ 4 → Continuous (iteratedDeriv j ψ) := fun j hj =>
    hψ.continuous_iteratedDeriv j (by exact_mod_cast hj)
  have hm : ∀ j : ℕ, j ≤ 4 → Measurable (iteratedDeriv j ψ) := fun j hj => (hc j hj).measurable
  have hm0 : Measurable ψ := hψ.continuous.measurable
  have hm1 : Measurable (deriv ψ) := by simpa [iteratedDeriv_one] using hm 1 (by norm_num)
  -- integrability of the `(A, B)` factors
  have hFi : ∀ (j : ℕ) (D : ℝ → ℝ) (C : ℝ), j ≤ 4 → Measurable D → (∀ t, |D t| ≤ C) →
      Integrable (fun ω => D (A ω) * B ω ^ j) μ := fun j D C hj hD hC =>
    (integrable_pow_of_pow_four hB hB4 hj).bdd_mul (c := C) (hD.comp hA).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC _)
  have hWi : ∀ j : ℕ, j ≤ 4 → Integrable (fun ω => W ω ^ j) μ := fun j hj =>
    integrable_pow_of_pow_four hW hW4 hj
  -- the product terms
  have hT : ∀ (j : ℕ) (D : ℝ → ℝ) (C : ℝ), j ≤ 4 → Measurable D → (∀ t, |D t| ≤ C) →
      Integrable (fun ω => D (A ω) * B ω ^ j * W ω ^ j) μ ∧
      ∫ ω, D (A ω) * B ω ^ j * W ω ^ j ∂μ =
        (∫ ω, D (A ω) * B ω ^ j ∂μ) * ∫ ω, W ω ^ j ∂μ := by
    intro j D C hj hD hC
    have hF : Measurable (fun p : ℝ × ℝ => D p.1 * p.2 ^ j) :=
      (hD.comp measurable_fst).mul (measurable_snd.pow_const j)
    have hg : Measurable (fun w : ℝ => w ^ j) := measurable_id.pow_const j
    exact ⟨indep_integrable_mul hi hF hg (hFi j D C hj hD hC) (hWi j hj),
      indep_integral_mul hW hA hB hi hF hg⟩
  obtain ⟨hI1, hE1⟩ := hT 1 (deriv ψ) A1 (by norm_num) hm1 hψ1
  obtain ⟨hI2, hE2⟩ := hT 2 (iteratedDeriv 2 ψ) A2 (by norm_num) (hm 2 (by norm_num)) hψ2
  obtain ⟨hI3, hE3⟩ := hT 3 (iteratedDeriv 3 ψ) A3 (by norm_num) (hm 3 (by norm_num)) hψ3
  obtain ⟨hI4, hE4⟩ := hT 4 (fun _ => (1 : ℝ)) 1 le_rfl measurable_const (fun _ => by simp)
  simp only [one_mul, pow_one] at hI1 hE1 hI4 hE4
  obtain ⟨hIWB, -⟩ := hT 1 (fun _ => (1 : ℝ)) 1 (by norm_num) measurable_const (fun _ => by simp)
  simp only [one_mul, pow_one] at hIWB
  have hI0 : Integrable (fun ω => ψ (A ω)) μ :=
    Integrable.mono' ((integrable_const A0).add (hAi.abs.const_mul L))
      (hm0.comp hA).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hψ0 _)
  have hIψ : Integrable (fun ω => ψ (A ω + W ω * B ω)) μ := by
    have hsum : Integrable (fun ω => A ω + W ω * B ω) μ :=
      hAi.add (hIWB.congr (Filter.Eventually.of_forall fun ω => by simp only; ring))
    exact Integrable.mono' ((integrable_const A0).add (hsum.abs.const_mul L))
      (hm0.comp (hA.add (hW.mul hB))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hψ0 _)
  set P : Ω → ℝ := fun ω => ψ (A ω) + deriv ψ (A ω) * B ω * W ω +
    iteratedDeriv 2 ψ (A ω) * B ω ^ 2 * W ω ^ 2 / 2 +
    iteratedDeriv 3 ψ (A ω) * B ω ^ 3 * W ω ^ 3 / 6 with hPdef
  have hIP : Integrable P μ :=
    ((hI0.add hI1).add (hI2.div_const 2)).add (hI3.div_const 6)
  have hEP : ∫ ω, P ω ∂μ =
      ∫ ω, ψ (A ω) ∂μ + (∫ ω, deriv ψ (A ω) * B ω ∂μ) * (∫ ω, W ω ∂μ) +
        (∫ ω, iteratedDeriv 2 ψ (A ω) * B ω ^ 2 ∂μ) * (∫ ω, W ω ^ 2 ∂μ) / 2 +
        (∫ ω, iteratedDeriv 3 ψ (A ω) * B ω ^ 3 ∂μ) * (∫ ω, W ω ^ 3 ∂μ) / 6 := by
    have h01 : Integrable (fun ω => ψ (A ω) + deriv ψ (A ω) * B ω * W ω) μ := hI0.add hI1
    have h012 : Integrable (fun ω => ψ (A ω) + deriv ψ (A ω) * B ω * W ω +
        iteratedDeriv 2 ψ (A ω) * B ω ^ 2 * W ω ^ 2 / 2) μ := h01.add (hI2.div_const 2)
    rw [hPdef]
    beta_reduce
    rw [integral_add h012 (hI3.div_const 6), integral_add h01 (hI2.div_const 2),
      integral_add hI0 hI1, integral_div, integral_div, hE1, hE2, hE3]
  refine ⟨∫ ω, (ψ (A ω + W ω * B ω) - P ω) ∂μ, ?_, ?_⟩
  · have hbd : ∀ ω, |ψ (A ω + W ω * B ω) - P ω| ≤ M / 24 * (B ω ^ 4 * W ω ^ 4) := by
      intro ω
      have := abs_taylor3_le hψ hψ4 (A ω) (W ω * B ω)
      rw [hPdef]
      calc _ = |ψ (A ω + W ω * B ω) - (ψ (A ω) + deriv ψ (A ω) * (W ω * B ω) +
            iteratedDeriv 2 ψ (A ω) * (W ω * B ω) ^ 2 / 2 +
            iteratedDeriv 3 ψ (A ω) * (W ω * B ω) ^ 3 / 6)| := by ring_nf
        _ ≤ M * (W ω * B ω) ^ 4 / 24 := this
        _ = _ := by ring
    calc |∫ ω, (ψ (A ω + W ω * B ω) - P ω) ∂μ|
        ≤ ∫ ω, |ψ (A ω + W ω * B ω) - P ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, M / 24 * (B ω ^ 4 * W ω ^ 4) ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (hI4.const_mul _) (Filter.Eventually.of_forall hbd)
      _ = _ := by rw [integral_const_mul, hE4]
  · rw [integral_sub hIψ hIP, hEP]
    ring

/-- **Abstract fourth-order swap.**  If `U` and `V` are each independent of `(A, B)` and have the
same first three moments, then `|𝔼 ψ(A + V B) - 𝔼 ψ(A + U B)| ≤ (M/24) 𝔼 B⁴ (𝔼 U⁴ + 𝔼 V⁴)`. -/
theorem singleSwap_fourth {U V : Ω → ℝ} (hU : Measurable U) (hV : Measurable V)
    (hA : Measurable A) (hB : Measurable B)
    (hiU : IndepFun U (fun ω => (A ω, B ω)) μ) (hiV : IndepFun V (fun ω => (A ω, B ω)) μ)
    (hU4 : Integrable (fun ω => U ω ^ 4) μ) (hV4 : Integrable (fun ω => V ω ^ 4) μ)
    (hB4 : Integrable (fun ω => B ω ^ 4) μ) (hAi : Integrable A μ)
    (m1 : ∫ ω, U ω ∂μ = ∫ ω, V ω ∂μ) (m2 : ∫ ω, U ω ^ 2 ∂μ = ∫ ω, V ω ^ 2 ∂μ)
    (m3 : ∫ ω, U ω ^ 3 ∂μ = ∫ ω, V ω ^ 3 ∂μ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 4 ψ) {A0 L A1 A2 A3 M : ℝ} (hψ0 : ∀ t, |ψ t| ≤ A0 + L * |t|)
    (hψ1 : ∀ t, |deriv ψ t| ≤ A1) (hψ2 : ∀ t, |iteratedDeriv 2 ψ t| ≤ A2)
    (hψ3 : ∀ t, |iteratedDeriv 3 ψ t| ≤ A3) (hψ4 : ∀ t, |iteratedDeriv 4 ψ t| ≤ M) :
    |∫ ω, ψ (A ω + V ω * B ω) ∂μ - ∫ ω, ψ (A ω + U ω * B ω) ∂μ| ≤
      M / 24 * (∫ ω, B ω ^ 4 ∂μ) * (∫ ω, U ω ^ 4 ∂μ + ∫ ω, V ω ^ 4 ∂μ) := by
  obtain ⟨RU, hRU, hEU⟩ := swap_side hU hA hB hiU hU4 hB4 hAi hψ hψ0 hψ1 hψ2 hψ3 hψ4
  obtain ⟨RV, hRV, hEV⟩ := swap_side hV hA hB hiV hV4 hB4 hAi hψ hψ0 hψ1 hψ2 hψ3 hψ4
  rw [hEU, hEV, m1, m2, m3]
  have : ∫ ω, ψ (A ω) ∂μ + (∫ ω, deriv ψ (A ω) * B ω ∂μ) * (∫ ω, V ω ∂μ) +
        (∫ ω, iteratedDeriv 2 ψ (A ω) * B ω ^ 2 ∂μ) * (∫ ω, V ω ^ 2 ∂μ) / 2 +
        (∫ ω, iteratedDeriv 3 ψ (A ω) * B ω ^ 3 ∂μ) * (∫ ω, V ω ^ 3 ∂μ) / 6 + RV -
      (∫ ω, ψ (A ω) ∂μ + (∫ ω, deriv ψ (A ω) * B ω ∂μ) * (∫ ω, V ω ∂μ) +
        (∫ ω, iteratedDeriv 2 ψ (A ω) * B ω ^ 2 ∂μ) * (∫ ω, V ω ^ 2 ∂μ) / 2 +
        (∫ ω, iteratedDeriv 3 ψ (A ω) * B ω ^ 3 ∂μ) * (∫ ω, V ω ^ 3 ∂μ) / 6 + RU) =
      RV - RU := by ring
  rw [this]
  calc |RV - RU| ≤ |RV| + |RU| := abs_sub _ _
    _ ≤ _ := by nlinarith

end Abstract

/-! ### The swap on the hybrid space at `p = ½` -/

section Hybrid

open Invariance.FKMW Invariance.FKMW.CubeGaussian Boolean Slice Invariance.FKMW.CubeGaussian Invariance.FKMW Boolean Slice

/-- The coordinate polynomial `z ↦ z k`. -/
def coordPoly {n : ℕ} (k : Fin n) : MultilinearPoly n :=
  ⟨fun S => if S = {k} then 1 else 0⟩

lemma coordPoly_eval {n : ℕ} (k : Fin n) (z : Fin n → ℝ) : (coordPoly k).eval z = z k := by
  unfold MultilinearPoly.eval coordPoly
  simp

/-- One fourth-order Lindeberg swap on the hybrid space: replacing the Rademacher coordinate `k` by
a Gaussian changes `𝔼 ψ(q)` by at most `(M/6) K^{2d} Inf_k(q)²`. -/
theorem stage_swap_fourth {n d : ℕ} (q : MultilinearPoly n) (hq : q.hasDegreeAtMost d)
    (s : Finset (Fin n)) (k : Fin n) (hk : k ∉ s)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 4 ψ) {A0 L A1 A2 A3 M : ℝ} (hψ0 : ∀ t, |ψ t| ≤ A0 + L * |t|)
    (hψ1 : ∀ t, |deriv ψ t| ≤ A1) (hψ2 : ∀ t, |iteratedDeriv 2 ψ t| ≤ A2)
    (hψ3 : ∀ t, |iteratedDeriv 3 ψ t| ≤ A3) (hψ4 : ∀ t, |iteratedDeriv 4 ψ t| ≤ M) :
    |∫ ω, ψ (q.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n)
          (insert k s) i ω)) ∂(μ (n := n) (1 / 2 : ℝ)) -
        ∫ ω, ψ (q.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n)
          s i ω)) ∂(μ (n := n) (1 / 2 : ℝ))| ≤
      M / 6 * (((replaceOnK (1 / 2 : ℝ)) ^ 2) ^ d * Boolean.KindlerSafra.derivEnergy q k ^ 2) := by
  classical
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have : IsProbabilityMeasure (μ (n := n) (1 / 2 : ℝ)) :=
    μ_isProbabilityMeasure (n := n) (p := (1 / 2 : ℝ)) hp0.le hp1.le
  set r : Finset (Fin n) → Fin n → Ω n → ℝ := fun t i ω =>
    LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) t i ω with hr
  set U : Ω n → ℝ := fun ω => r s k ω with hU
  set V : Ω n → ℝ := fun ω => r (insert k s) k ω with hV
  set A : Ω n → ℝ := fun ω => Lindeberg.polySplitA q k (fun i => r s i ω) with hA
  set B : Ω n → ℝ := fun ω => Lindeberg.polySplitB q k (fun i => r s i ω) with hB
  have hrm : ∀ t i, Measurable (r t i) := fun t i => measurable_replaceOn (n := n) (1 / 2 : ℝ) t i
  have hoff : ∀ ω i, i ≠ k → r (insert k s) i ω = r s i ω := by
    intro ω i hik
    simp only [hr, LindebergTelescope.replaceOn, Finset.mem_insert, hik, false_or]
  have hev_s : ∀ ω, q.eval (fun i => r s i ω) = A ω + U ω * B ω := fun ω =>
    Lindeberg.polySplit_eval q k _
  have hev_i : ∀ ω, q.eval (fun i => r (insert k s) i ω) = A ω + V ω * B ω := by
    intro ω
    rw [Lindeberg.polySplit_eval q k]
    rw [Lindeberg.polySplitA_congr_of_eq_off q k (fun i hik => hoff ω i hik),
      Lindeberg.polySplitB_congr_of_eq_off q k (fun i hik => hoff ω i hik)]
  have hB_eq : ∀ ω, B ω = (discreteDerivativePoly q k).eval (fun i => r s i ω) := fun ω =>
    Lindeberg.polySplitB_eq_discreteDerivativePoly_eval q k _
  -- measurability
  have hUm : Measurable U := hrm s k
  have hVm : Measurable V := hrm (insert k s) k
  have hAm : Measurable A := by
    simp only [hA, Lindeberg.polySplitA]
    exact Finset.measurable_sum _ fun S _ =>
      measurable_const.mul (Finset.measurable_prod _ fun i _ => hrm s i)
  have hBm : Measurable B := by
    simp only [hB, Lindeberg.polySplitB]
    exact Finset.measurable_sum _ fun S _ =>
      measurable_const.mul (Finset.measurable_prod _ fun i _ => hrm s i)
  -- independence
  have hiU : IndepFun U (fun ω => (A ω, B ω)) (μ (n := n) (1 / 2 : ℝ)) :=
    indep_replaceOn_coord_polySplits (n := n) (p0 := (1 / 2 : ℝ)) hp0.le hp1.le q k s hk
  have hVeq : V = fun ω : Ω n => (ω k).2 := by
    funext ω
    simp [hV, hr, LindebergTelescope.replaceOn, Y]
  have hiV : IndepFun V (fun ω => (A ω, B ω)) (μ (n := n) (1 / 2 : ℝ)) := by
    rw [hVeq]
    exact indep_gaussCoord_polySplits (n := n) (p0 := (1 / 2 : ℝ)) hp0.le hp1.le q k s
  -- integrability
  have hcoord4 : ∀ t, Integrable (fun ω => r t k ω ^ 4) (μ (n := n) (1 / 2 : ℝ)) := by
    intro t
    have h := integrable_eval_replaceOn_pow_four (n := n) (1 / 2 : ℝ) hp0 hp1 t (coordPoly k)
    simpa only [coordPoly_eval] using h
  have hB4 : Integrable (fun ω => B ω ^ 4) (μ (n := n) (1 / 2 : ℝ)) := by
    have h := integrable_eval_replaceOn_pow_four (n := n) (1 / 2 : ℝ) hp0 hp1 s
      (discreteDerivativePoly q k)
    refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [hB_eq, hr]
  -- moments
  have m1 : ∫ ω, U ω ∂(μ (n := n) (1 / 2 : ℝ)) = ∫ ω, V ω ∂(μ (n := n) (1 / 2 : ℝ)) := by
    rw [integral_replaceOn_eq_zero_of_not_mem (n := n) (1 / 2 : ℝ) hp0 hp1 s k hk,
      integral_replaceOn_insert_eq_zero (n := n) (1 / 2 : ℝ) hp0 hp1 s k]
  have m2 : ∫ ω, U ω ^ 2 ∂(μ (n := n) (1 / 2 : ℝ)) = ∫ ω, V ω ^ 2 ∂(μ (n := n) (1 / 2 : ℝ)) := by
    rw [integral_replaceOn_sq_eq_one_of_not_mem (n := n) (1 / 2 : ℝ) hp0 hp1 s k hk,
      integral_replaceOn_insert_sq_eq_one (n := n) (1 / 2 : ℝ) hp0 hp1 s k]
  have m3 : ∫ ω, U ω ^ 3 ∂(μ (n := n) (1 / 2 : ℝ)) = ∫ ω, V ω ^ 3 ∂(μ (n := n) (1 / 2 : ℝ)) := by
    rw [integral_replaceOn_pow_three_eq_zero_of_not_mem_half (n := n) s k hk,
      integral_replaceOn_insert_pow_three_eq_zero_half (n := n) s k]
  have m4U : ∫ ω, U ω ^ 4 ∂(μ (n := n) (1 / 2 : ℝ)) = 1 :=
    integral_replaceOn_pow_four_eq_one_of_not_mem_half (n := n) s k hk
  have m4V : ∫ ω, V ω ^ 4 ∂(μ (n := n) (1 / 2 : ℝ)) = 3 :=
    integral_replaceOn_insert_pow_four_eq_three_half (n := n) s k
  have hAi : Integrable A (μ (n := n) (1 / 2 : ℝ)) := by
    have hq1 : Integrable (fun ω => q.eval (fun i => r s i ω)) (μ (n := n) (1 / 2 : ℝ)) := by
      have h4 := integrable_eval_replaceOn_pow_four (n := n) (1 / 2 : ℝ) hp0 hp1 s q
      have hqm : Measurable (fun ω => q.eval (fun i => r s i ω)) :=
        (Boolean.MultilinearPoly.measurable_eval q).comp (measurable_pi_iff.mpr fun i => hrm s i)
      simpa using integrable_pow_of_pow_four hqm h4 (j := 1) (by norm_num)
    have hBU : Integrable (fun ω => B ω * U ω) (μ (n := n) (1 / 2 : ℝ)) :=
      indep_integrable_mul (F := fun p : ℝ × ℝ => p.2) (g := id) hiU measurable_snd
        measurable_id (by simpa using integrable_pow_of_pow_four hBm hB4 (j := 1) (by norm_num))
        (by simpa using integrable_pow_of_pow_four hUm (hcoord4 s) (j := 1) (by norm_num))
    refine (hq1.sub hBU).congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply, hev_s ω]
    ring
  have hswap := singleSwap_fourth (μ := μ (n := n) (1 / 2 : ℝ)) hUm hVm hAm hBm hiU hiV
    (hcoord4 s) (hcoord4 (insert k s)) hB4 hAi m1 m2 m3 hψ hψ0 hψ1 hψ2 hψ3 hψ4
  rw [m4U, m4V] at hswap
  -- hypercontractive fourth moment of `B = ∂_k q`
  have hI4 := integral_eval_replaceOn_abs_pow_four_le_pow_replaceOnK_sq_degree_mul_sq_integral_eval_replaceOn_abs_pow_two
    (1 / 2 : ℝ) hp0 hp1 d (discreteDerivativePoly q k)
    (discreteDerivativePoly_hasDegreeAtMost q d hq k) s
  have hI2 : ∫ ω, |(discreteDerivativePoly q k).eval (fun i => r s i ω)| ^ (2 : ℕ)
      ∂(μ (n := n) (1 / 2 : ℝ)) = Boolean.KindlerSafra.derivEnergy q k := by
    have h := integral_eval_sq_replaceOn_eq_sum_coeff_sq (n := n) (1 / 2 : ℝ) hp0 hp1
      (discreteDerivativePoly q k) s
    simpa [Boolean.KindlerSafra.derivEnergy, abs_pow_two_eq_pow_two, hr] using h
  have hB4le : ∫ ω, B ω ^ 4 ∂(μ (n := n) (1 / 2 : ℝ)) ≤
      ((replaceOnK (1 / 2 : ℝ)) ^ 2) ^ d * Boolean.KindlerSafra.derivEnergy q k ^ 2 := by
    have : ∫ ω, B ω ^ 4 ∂(μ (n := n) (1 / 2 : ℝ)) =
        ∫ ω, |(discreteDerivativePoly q k).eval (fun i => r s i ω)| ^ (4 : ℕ)
          ∂(μ (n := n) (1 / 2 : ℝ)) := by
      congr 1; funext ω
      rw [hB_eq, ← abs_pow, abs_of_nonneg (by positivity)]
    rw [this, ← hI2]
    exact hI4
  have hM : 0 ≤ M := (abs_nonneg _).trans (hψ4 0)
  have hfin : M / 24 * (∫ ω, B ω ^ 4 ∂(μ (n := n) (1 / 2 : ℝ))) * (1 + 3) ≤
      M / 6 * (((replaceOnK (1 / 2 : ℝ)) ^ 2) ^ d * Boolean.KindlerSafra.derivEnergy q k ^ 2) := by
    have := mul_le_mul_of_nonneg_left hB4le hM
    nlinarith
  refine le_trans (le_of_eq ?_) (hswap.trans hfin)
  congr 2
  · congr 1; funext ω; exact congrArg ψ (hev_i ω)
  · congr 1; funext ω; exact congrArg ψ (hev_s ω)

/-- **Fourth-order Lindeberg at `p = ½`.**  For a multilinear `q` of degree `≤ d` with
`∑ coeff² ≤ 1` and all influences `≤ τ`, and a `C⁴` test function with bounded derivatives and
`|ψ''''| ≤ M`: `|𝔼_X ψ(q(X)) - 𝔼_x ψ(q(x))| ≤ M · K^{2d} · τ · d`, `K = replaceOnK ½`. -/
theorem smooth_invariance_fourth {n d : ℕ} (q : MultilinearPoly n) (hq : q.hasDegreeAtMost d)
    (hc : ∑ S, q.coeff S ^ 2 ≤ 1) (τ : ℝ) (hτ0 : 0 ≤ τ)
    (hτ : ∀ i, Boolean.KindlerSafra.derivEnergy q i ≤ τ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 4 ψ) {A0 L A1 A2 A3 M : ℝ} (hψ0 : ∀ t, |ψ t| ≤ A0 + L * |t|)
    (hψ1 : ∀ t, |deriv ψ t| ≤ A1) (hψ2 : ∀ t, |iteratedDeriv 2 ψ t| ≤ A2)
    (hψ3 : ∀ t, |iteratedDeriv 3 ψ t| ≤ A3) (hψ4 : ∀ t, |iteratedDeriv 4 ψ t| ≤ M) :
    |∫ X, ψ (q.eval X) ∂_root_.gaussianPi n -
        Cube.avg (fun x : Cube.Ω (Fin n) => ψ (q.eval (fun i => Cube.sgn (x i))))| ≤
      M * ((replaceOnK (1 / 2 : ℝ) ^ 2) ^ d * (τ * d)) := by
  classical
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have : IsProbabilityMeasure (μ (n := n) (1 / 2 : ℝ)) :=
    μ_isProbabilityMeasure (n := n) (p := (1 / 2 : ℝ)) hp0.le hp1.le
  set K2 := (replaceOnK (1 / 2 : ℝ) ^ 2) ^ d with hK2
  have hK2 : 0 ≤ K2 := by positivity
  have hM : 0 ≤ M := (abs_nonneg _).trans (hψ4 0)
  have htel := LindebergTelescope.abs_integral_replaceOn_univ_sub_replaceOn_empty_le_sum
    (μ := μ (n := n) (1 / 2 : ℝ)) (n := n) (X n (1 / 2 : ℝ)) (Y n)
    (fun z _ => ψ (q.eval z))
    (fun k => M / 6 * (K2 * Boolean.KindlerSafra.derivEnergy q k ^ 2))
    (fun s k hk => stage_swap_fourth q hq s k hk hψ hψ0 hψ1 hψ2 hψ3 hψ4)
  -- endpoints
  have hψm : Measurable ψ := hψ.continuous.measurable
  have huniv : ∫ ω, ψ (q.eval (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n)
      Finset.univ · ω)) ∂(μ (n := n) (1 / 2 : ℝ)) = ∫ X, ψ (q.eval X) ∂_root_.gaussianPi n := by
    have h := integral_comp_projGauss_eq_gaussianMean n (1 / 2 : ℝ) hp0.le hp1.le
      (fun z => ψ (q.eval z)) (hψm.comp (Boolean.MultilinearPoly.measurable_eval q))
    have hfun : (fun ω => ψ (q.eval (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ))
        (Y n) Finset.univ · ω))) = fun ω => ψ (q.eval (projGauss n ω)) := by
      funext ω
      congr 2
      funext i
      simp [LindebergTelescope.replaceOn, Y, projGauss]
    rw [hfun]
    exact h
  have hempty : ∫ ω, ψ (q.eval (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n)
      ∅ · ω)) ∂(μ (n := n) (1 / 2 : ℝ)) =
      Cube.avg (fun x : Cube.Ω (Fin n) => ψ (q.eval (fun i => Cube.sgn (x i)))) := by
    have h := integral_comp_projBool_eq_cubeMeanP (n := n) (1 / 2 : ℝ) hp0.le hp1.le
      (fun x => ψ (q.eval (fun i => stdBool (1 / 2 : ℝ) (x i))))
    rw [cubeMeanP_half_stdBool_eq (fun z => ψ (q.eval z))] at h
    rw [← h]
    rfl
  rw [huniv, hempty] at htel
  refine htel.trans ?_
  -- summing the per-coordinate errors
  have hsum : ∑ k : Fin n, Boolean.KindlerSafra.derivEnergy q k ^ 2 ≤ τ * d := by
    calc ∑ k : Fin n, Boolean.KindlerSafra.derivEnergy q k ^ 2
        ≤ ∑ k : Fin n, τ * Boolean.KindlerSafra.derivEnergy q k :=
          Finset.sum_le_sum fun k _ => by
            have := Boolean.KindlerSafra.derivEnergy_nonneg q k
            nlinarith [hτ k]
      _ = τ * ∑ k : Fin n, Boolean.KindlerSafra.derivEnergy q k := by rw [Finset.mul_sum]
      _ ≤ τ * d := by
          refine mul_le_mul_of_nonneg_left ?_ hτ0
          calc _ ≤ (d : ℝ) * ∑ S : Finset (Fin n), (q.coeff S) ^ 2 :=
                Boolean.KindlerSafra.sum_derivEnergy_le q d hq
            _ ≤ (d : ℝ) * 1 := mul_le_mul_of_nonneg_left hc (by positivity)
            _ = d := mul_one _
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left hsum hK2
  have h2 : 0 ≤ K2 * (τ * d) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hM]

/-! ### The absolute-value functional -/

lemma hybrid_univ_eq {n : ℕ} (q : MultilinearPoly n) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ ω, F (q.eval (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n)
      Finset.univ · ω)) ∂(μ (n := n) (1 / 2 : ℝ)) = ∫ X, F (q.eval X) ∂_root_.gaussianPi n := by
  have h := integral_comp_projGauss_eq_gaussianMean n (1 / 2 : ℝ) (by norm_num) (by norm_num)
    (fun z => F (q.eval z)) (hF.comp (Boolean.MultilinearPoly.measurable_eval q))
  have hfun : (fun ω => F (q.eval (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ))
      (Y n) Finset.univ · ω))) = fun ω => F (q.eval (projGauss n ω)) := by
    funext ω
    congr 2
    funext i
    simp [LindebergTelescope.replaceOn, Y, projGauss]
  rw [hfun]
  exact h

lemma hybrid_empty_eq {n : ℕ} (q : MultilinearPoly n) (F : ℝ → ℝ) :
    ∫ ω, F (q.eval (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n)
      ∅ · ω)) ∂(μ (n := n) (1 / 2 : ℝ)) =
      Cube.avg (fun x : Cube.Ω (Fin n) => F (q.eval (fun i => Cube.sgn (x i)))) := by
  have h := integral_comp_projBool_eq_cubeMeanP (n := n) (1 / 2 : ℝ) (by norm_num) (by norm_num)
    (fun x => F (q.eval (fun i => stdBool (1 / 2 : ℝ) (x i))))
  rw [cubeMeanP_half_stdBool_eq (fun z => F (q.eval z))] at h
  rw [← h]
  rfl

lemma hybrid_integrable_sq {n : ℕ} (q : MultilinearPoly n) (s : Finset (Fin n)) :
    Integrable (fun ω => q.eval (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n)
      s · ω) ^ 2) (μ (n := n) (1 / 2 : ℝ)) := by
  have : IsProbabilityMeasure (μ (n := n) (1 / 2 : ℝ)) :=
    μ_isProbabilityMeasure (n := n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h4 := integrable_eval_replaceOn_pow_four (n := n) (1 / 2 : ℝ) (by norm_num) (by norm_num) s q
  have hqm : Measurable (fun ω => q.eval (LindebergTelescope.replaceOn (n := n)
      (X n (1 / 2 : ℝ)) (Y n) s · ω)) :=
    (Boolean.MultilinearPoly.measurable_eval q).comp
      (measurable_pi_iff.mpr fun i => measurable_replaceOn (n := n) (1 / 2 : ℝ) s i)
  exact integrable_pow_of_pow_four hqm h4 (by norm_num)

lemma hybrid_integrable_abs {n : ℕ} (q : MultilinearPoly n) (s : Finset (Fin n)) :
    Integrable (fun ω => |q.eval (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n)
      s · ω)|) (μ (n := n) (1 / 2 : ℝ)) := by
  have : IsProbabilityMeasure (μ (n := n) (1 / 2 : ℝ)) :=
    μ_isProbabilityMeasure (n := n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hqm : Measurable (fun ω => q.eval (LindebergTelescope.replaceOn (n := n)
      (X n (1 / 2 : ℝ)) (Y n) s · ω)) :=
    (Boolean.MultilinearPoly.measurable_eval q).comp
      (measurable_pi_iff.mpr fun i => measurable_replaceOn (n := n) (1 / 2 : ℝ) s i)
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add (hybrid_integrable_sq q s))
    hqm.abs.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]
  set t := q.eval (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s · ω)
  nlinarith [sq_abs t, sq_nonneg (|t| - 1), abs_nonneg t]

/-- `𝔼 |q| ≤ 1` at every hybrid stage when `∑ coeff² ≤ 1`. -/
lemma hybrid_abs_le_one {n : ℕ} (q : MultilinearPoly n) (hc : ∑ S, q.coeff S ^ 2 ≤ 1)
    (s : Finset (Fin n)) :
    ∫ ω, |q.eval (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s · ω)|
      ∂(μ (n := n) (1 / 2 : ℝ)) ≤ 1 := by
  have : IsProbabilityMeasure (μ (n := n) (1 / 2 : ℝ)) :=
    μ_isProbabilityMeasure (n := n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h2 := integral_eval_sq_replaceOn_eq_sum_coeff_sq (n := n) (1 / 2 : ℝ) (by norm_num)
    (by norm_num) q s
  have hle : ∫ ω, |q.eval (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s · ω)|
      ∂(μ (n := n) (1 / 2 : ℝ)) ≤
      ∫ ω, (1 + q.eval (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s · ω) ^ 2)
        / 2 ∂(μ (n := n) (1 / 2 : ℝ)) := by
    refine integral_mono (hybrid_integrable_abs q s)
      (((integrable_const (1 : ℝ)).add (hybrid_integrable_sq q s)).div_const 2) fun ω => ?_
    set t := q.eval (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s · ω)
    nlinarith [sq_abs t, sq_nonneg (|t| - 1), abs_nonneg t]
  refine hle.trans ?_
  rw [integral_div, integral_add (integrable_const _) (hybrid_integrable_sq q s), h2]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith

/-- Replacing `|·|` by a uniform approximation `ψ` costs at most `l` at every hybrid stage. -/
lemma hybrid_mollify_le {n : ℕ} (q : MultilinearPoly n) (s : Finset (Fin n)) {ψ : ℝ → ℝ}
    (hψm : Measurable ψ) {l : ℝ} (hl : ∀ t, |ψ t - abs t| ≤ l) :
    |∫ ω, ψ (q.eval (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s · ω))
        ∂(μ (n := n) (1 / 2 : ℝ)) -
      ∫ ω, |q.eval (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s · ω)|
        ∂(μ (n := n) (1 / 2 : ℝ))| ≤ l := by
  have : IsProbabilityMeasure (μ (n := n) (1 / 2 : ℝ)) :=
    μ_isProbabilityMeasure (n := n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hqm : Measurable (fun ω => q.eval (LindebergTelescope.replaceOn (n := n)
      (X n (1 / 2 : ℝ)) (Y n) s · ω)) :=
    (Boolean.MultilinearPoly.measurable_eval q).comp
      (measurable_pi_iff.mpr fun i => measurable_replaceOn (n := n) (1 / 2 : ℝ) s i)
  have hA := hybrid_integrable_abs q s
  have hψi : Integrable (fun ω => ψ (q.eval (LindebergTelescope.replaceOn (n := n)
      (X n (1 / 2 : ℝ)) (Y n) s · ω))) (μ (n := n) (1 / 2 : ℝ)) := by
    refine Integrable.mono' ((integrable_const l).add hA) (hψm.comp hqm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    have := hl (q.eval (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s · ω))
    simp only [Pi.add_apply]
    have h2 := abs_sub_abs_le_abs_sub
      (ψ (q.eval (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s · ω)))
      (|q.eval (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s · ω)|)
    rw [abs_abs] at h2
    linarith
  rw [← integral_sub hψi hA]
  calc _ ≤ ∫ ω, |ψ (q.eval (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s · ω)) -
        abs (q.eval (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s · ω))|
        ∂(μ (n := n) (1 / 2 : ℝ)) := abs_integral_le_integral_abs
    _ ≤ ∫ _ω, l ∂(μ (n := n) (1 / 2 : ℝ)) :=
        integral_mono (hψi.sub hA).abs (integrable_const l) fun ω => hl _
    _ = l := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Mollified invariance for `|·|`: for a multilinear `q` of degree `≤ d` with `∑ coeff² ≤ 1` and
all influences `≤ τ` (`τ ≥ 0`), and any `C⁴` `ψ` with `|ψ - |·|| ≤ l`, bounded first three
derivatives and `|ψ''''| ≤ M`, `|𝔼_x |q(x)| - 𝔼_X |q(X)|| ≤ 2 l + M · K^{2d} · τ · d`
(`K = replaceOnK ½`). -/
theorem abs_invariance_mollified {n d : ℕ} (q : MultilinearPoly n) (hq : q.hasDegreeAtMost d)
    (hc : ∑ S, q.coeff S ^ 2 ≤ 1) (τ : ℝ) (hτ0 : 0 ≤ τ)
    (hτ : ∀ i, Boolean.KindlerSafra.derivEnergy q i ≤ τ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 4 ψ) {l A1 A2 A3 M : ℝ} (hl : ∀ t, |ψ t - abs t| ≤ l)
    (hψ1 : ∀ t, |deriv ψ t| ≤ A1) (hψ2 : ∀ t, |iteratedDeriv 2 ψ t| ≤ A2)
    (hψ3 : ∀ t, |iteratedDeriv 3 ψ t| ≤ A3) (hψ4 : ∀ t, |iteratedDeriv 4 ψ t| ≤ M) :
    |Cube.avg (fun x : Cube.Ω (Fin n) => |q.eval (fun i => Cube.sgn (x i))|) -
        ∫ X, |q.eval X| ∂_root_.gaussianPi n| ≤
      2 * l + M * ((replaceOnK (1 / 2 : ℝ) ^ 2) ^ d * (τ * d)) := by
  have hψm : Measurable ψ := hψ.continuous.measurable
  have hψ0 : ∀ t, |ψ t| ≤ l + 1 * |t| := by
    intro t
    have := hl t
    have h2 := abs_sub_abs_le_abs_sub (ψ t) (|t|)
    rw [abs_abs] at h2
    linarith
  have hmain := smooth_invariance_fourth q hq hc τ hτ0 hτ hψ hψ0 hψ1 hψ2 hψ3 hψ4
  have hU := hybrid_mollify_le q Finset.univ hψm hl
  have hE := hybrid_mollify_le q ∅ hψm hl
  rw [hybrid_univ_eq q hψm, hybrid_univ_eq q measurable_abs] at hU
  rw [hybrid_empty_eq q ψ, hybrid_empty_eq q (fun t => |t|)] at hE
  have h1 := abs_le.mp hmain
  have h2 := abs_le.mp hU
  have h3 := abs_le.mp hE
  rw [abs_le]
  constructor <;> linarith

/-- `|𝔼_x |q(x)| - 𝔼_X |q(X)|| ≤ 2` when `∑ coeff² ≤ 1`. -/
theorem abs_invariance_trivial {n : ℕ} (q : MultilinearPoly n) (hc : ∑ S, q.coeff S ^ 2 ≤ 1) :
    |Cube.avg (fun x : Cube.Ω (Fin n) => |q.eval (fun i => Cube.sgn (x i))|) -
        ∫ X, |q.eval X| ∂_root_.gaussianPi n| ≤ 2 := by
  have hU := hybrid_abs_le_one q hc Finset.univ
  have hE := hybrid_abs_le_one q hc ∅
  have hU0 : 0 ≤ ∫ ω, |q.eval (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n)
      Finset.univ · ω)| ∂(μ (n := n) (1 / 2 : ℝ)) := integral_nonneg fun _ => abs_nonneg _
  have hE0 : 0 ≤ ∫ ω, |q.eval (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n)
      ∅ · ω)| ∂(μ (n := n) (1 / 2 : ℝ)) := integral_nonneg fun _ => abs_nonneg _
  rw [hybrid_univ_eq q measurable_abs] at hU hU0
  rw [hybrid_empty_eq q (fun t => |t|)] at hE hE0
  rw [abs_le]
  constructor <;> linarith

end Hybrid

end InvTools
end Cube
end Gaussian.KindlerODonnell
