import Gaussian.OU.Differentiation.Block
import Gaussian.OU.Kernel
import Gaussian.Calculus.Arithmetic

/-!
# Polynomial bounds along the Ornstein–Uhlenbeck path

Norm and growth bounds for the Ornstein–Uhlenbeck path `ρ x + σ z` (in particular
`ouPath s x z = e^{-s} x + √(1 - e^{-2s}) z`): `‖ρ x + σ z‖ ≤ K (1 + ‖z‖)` with
`K = ou_growth_constant ρ σ x`, the bound `1 + ‖ouPath s x z‖^m ≤ (1 + 2^m ‖x‖^m + 2^m)(1 + ‖z‖^m)`
for `s ≥ 0`, and the resulting growth bounds for `g (ouPath s x z)`. The file also contains small
calculus facts (continuity and derivative of affine maps `z ↦ a + c • z`, continuity of the
partial derivatives of a `C²` function) and elementary facts about balls inside `(0, t)`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical



/-- Extract C² from C³ smoothness. -/
lemma contDiff_two_of_three {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 2 f :=
  hf.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)

/-- Coordinate gradients are continuous for C² functions. -/
lemma continuous_gradient'' {n : ℕ} {f : (Fin n → ℝ) → ℝ} (i : Fin n) (hf : ContDiff ℝ 2 f) :
    Continuous (fun y : Fin n → ℝ => gradient' f y i) := by
  have hf_diff := hf.differentiable (by decide)
  have : (fun y => gradient' f y i) = fun y => fderiv ℝ f y (Pi.single i 1) := by
    ext y; rw [gradient_eq_fderiv i (hf_diff y)]
  rw [this]
  exact (hf.continuous_fderiv (by decide)).clm_apply
    (g := fun _ : Fin n → ℝ => Pi.single i 1) continuous_const

/-- Affine functions `z ↦ a + c·z` are continuous. -/
lemma continuous_affine_const_add_smul {n : ℕ} (a : Fin n → ℝ) (c : ℝ) :
    Continuous (fun z : Fin n → ℝ => a + c • z) := by
  change Continuous ((fun _ : Fin n → ℝ => a) + ((fun _ : Fin n → ℝ => c) • id))
  exact continuous_const.add (continuous_const.smul continuous_id)

/-- Derivative of affine map `w ↦ a + c·w` is `c·id`.
For affine transformations of the form `f(w) = a + c·w` where `a` is constant and `c` is a scalar,
the derivative is simply scalar multiplication by `c`. -/
lemma fderiv_affine_const_add_smul {n : ℕ} (a : Fin n → ℝ) (c : ℝ) (z : Fin n → ℝ) :
    fderiv ℝ (fun w : Fin n → ℝ => a + c • w) z = c • ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
  have h_diff_const : DifferentiableAt ℝ (fun _ : Fin n → ℝ => a) z := differentiableAt_const _
  have h_diff_smul : DifferentiableAt ℝ (fun w : Fin n → ℝ => c • w) z :=
    differentiableAt_id.const_smul c
  have h1 : fderiv ℝ (fun _ : Fin n → ℝ => a) z = 0 := fderiv_const_apply a
  have h2 : fderiv ℝ (fun w : Fin n → ℝ => c • w) z = c • ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    have heq : (fun w : Fin n → ℝ => c • w) = c • id := by ext w; simp [Pi.smul_apply]
    rw [heq, fderiv_const_smul differentiableAt_id, fderiv_id]
  calc fderiv ℝ (fun w => a + c • w) z
      = fderiv ℝ (fun _ => a) z + fderiv ℝ (fun w => c • w) z := fderiv_add h_diff_const h_diff_smul
    _ = 0 + c • ContinuousLinearMap.id ℝ (Fin n → ℝ) := by rw [h1, h2]
    _ = c • ContinuousLinearMap.id ℝ (Fin n → ℝ) := zero_add _


/-- The growth constant `K := |ρ| * ‖x‖ + |σ| + 1` for bounds along the Ornstein–Uhlenbeck path
`ρ x + σ z` (see `ou_path_norm_bound`). -/
def ou_growth_constant {n : ℕ} (ρ σ : ℝ) (x : Fin n → ℝ) : ℝ :=
  |ρ| * ‖x‖ + |σ| + 1

lemma ou_growth_constant_pos {n : ℕ} (ρ σ : ℝ) (x : Fin n → ℝ) :
    0 < ou_growth_constant ρ σ x := by
  have h1 : 0 ≤ |ρ| * ‖x‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have h2 : 0 ≤ |σ| := abs_nonneg _
  simp [ou_growth_constant]; linarith

lemma ou_growth_constant_ge_one {n : ℕ} (ρ σ : ℝ) (x : Fin n → ℝ) :
    1 ≤ ou_growth_constant ρ σ x := by
  have h1 : 0 ≤ |ρ| * ‖x‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have h2 : 0 ≤ |σ| := abs_nonneg _
  simp [ou_growth_constant]; linarith

/-- For `Y z = ρx + σz` and `K = |ρ| * ‖x‖ + |σ| + 1`, we have `‖Y z‖ ≤ K * (1 + ‖z‖)`. -/
lemma ou_path_norm_bound {n : ℕ} (ρ σ : ℝ) (x z : Fin n → ℝ) :
    ‖ρ • x + σ • z‖ ≤ ou_growth_constant ρ σ x * (1 + ‖z‖) := by
  set K := ou_growth_constant ρ σ x
  calc ‖ρ • x + σ • z‖ ≤ ‖ρ • x‖ + ‖σ • z‖ := norm_add_le _ _
    _ = |ρ| * ‖x‖ + |σ| * ‖z‖ := by simp [norm_smul, norm_eq_abs]
    _ ≤ (|ρ| * ‖x‖ + |σ| + 1) * (1 + ‖z‖) := by
        have h1 : 0 ≤ |ρ| * ‖x‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
        have h2 : 0 ≤ |σ| := abs_nonneg _
        have hz : 0 ≤ ‖z‖ := norm_nonneg z
        nlinarith
    _ = K * (1 + ‖z‖) := by simp [K, ou_growth_constant]

/-- For `Y z = ρx + σz` and `m ≥ 0`, `1 + ‖Y z‖^m ≤ 2 * (2*K)^m * (1 + ‖z‖^m)`, where
`K = ou_growth_constant ρ σ x`. -/
lemma ou_path_rpow_bound {n : ℕ} (ρ σ : ℝ) (x z : Fin n → ℝ) (m : ℝ) (hm : 0 ≤ m) :
    1 + ‖ρ • x + σ • z‖ ^ m ≤ 2 * (2 * ou_growth_constant ρ σ x) ^ m * (1 + ‖z‖ ^ m) :=
  one_add_rpow_norm_le_of_norm_le_mul_one_add _ z _ m (ou_growth_constant_ge_one ρ σ x) hm
    (ou_path_norm_bound ρ σ x z)

/-- Polynomial growth of `gradient' f` along the Ornstein–Uhlenbeck path: if
`‖gradient' f y j‖ ≤ C * (1 + ‖y‖^m)` for all `j, y`, then for `Y z = ρx + σz`,
`‖gradient' f (Y z) i‖ ≤ (2 * C * (2*K)^m) * (1 + ‖z‖^m)` where `K = ou_growth_constant ρ σ x`. -/
lemma gradient_ou_path_bound {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ρ σ : ℝ) (x z : Fin n → ℝ)
    (C m : ℝ) (hC : 0 < C) (hm : 0 ≤ m) (i : Fin n)
    (h_grad_bound : ∀ j y, ‖gradient' f y j‖ ≤ C * (1 + ‖y‖ ^ m)) :
    ‖gradient' f (ρ • x + σ • z) i‖ ≤ 2 * C * (2 * ou_growth_constant ρ σ x) ^ m * (1 + ‖z‖ ^ m) := by
  set K := ou_growth_constant ρ σ x
  set Y := ρ • x + σ • z
  have hK_pos := ou_growth_constant_pos ρ σ x
  have h2K_pow_pos : 0 < (2 * K) ^ m := Real.rpow_pos_of_pos (by linarith) m
  calc ‖gradient' f Y i‖
      ≤ C * (1 + ‖Y‖ ^ m) := h_grad_bound i Y
    _ ≤ C * (2 * (2 * K) ^ m * (1 + ‖z‖ ^ m)) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hC)
        exact ou_path_rpow_bound ρ σ x z m hm
    _ = 2 * C * (2 * K) ^ m * (1 + ‖z‖ ^ m) := by ring

/-- If `t > 0` and `s ∈ ball(t, t/2)`, then `|s - t| < t/2`, `t - t/2 < s`, `t/2 ≤ s` and
`0 < s`. -/
lemma mem_ball_half_props {t s : ℝ} (ht : 0 < t) (hs : s ∈ Metric.ball t (t/2)) :
    |s - t| < t/2 ∧ t - t/2 < s ∧ t/2 ≤ s ∧ 0 < s := by
  have h_abs : |s - t| < t/2 := by simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hs
  have h_lower : t - t/2 < s := by
    have : -(t/2) < s - t := (abs_lt.mp h_abs).1
    linarith
  have h_ge : t/2 ≤ s := by linarith
  have h_pos : 0 < s := by
    have ht2 : 0 < t / 2 := by linarith
    linarith
  exact ⟨h_abs, h_lower, h_ge, h_pos⟩

/-- `c * (n * v * (K * (1 + z^m))) ≤ (c * (n * K)) * (bound' * (1 + z^(m+1)))` for
`c, n, K ≥ 0` when `v * (1 + z^m) ≤ bound' * (1 + z^(m+1))`. -/
lemma factor_product_bound {c n v K bound' : ℝ} {z m : ℝ}
    (hc : 0 ≤ c) (hn : 0 ≤ n) (hK : 0 ≤ K)
    (hv_bound : v * (1 + z^m) ≤ bound' * (1 + z^(m+1))) :
    c * (n * v * (K * (1 + z ^ m))) ≤ (c * (n * K)) * (bound' * (1 + z ^ (m + 1))) := by
  calc c * (n * v * (K * (1 + z ^ m)))
      = (c * (n * K)) * (v * (1 + z ^ m)) := by ring
    _ ≤ (c * (n * K)) * (bound' * (1 + z ^ (m + 1))) :=
        mul_le_mul_of_nonneg_left hv_bound (by positivity : 0 ≤ c * (n * K))

/-! ## Polynomial bounds along `ouPath` -/

/-- For `s ≥ 0` and `m ≥ 0`, `1 + ‖ouPath s x z‖^m ≤ K * (1 + ‖z‖^m)` where
`K = 1 + 2^m * ‖x‖^m + 2^m`. -/
lemma ouPath_one_add_rpow_bound {n : ℕ} (s : ℝ) (hs : 0 ≤ s) (x z : Fin n → ℝ) (m : ℝ) (hm : 0 ≤ m) :
    1 + ‖ouPath (n := n) s x z‖ ^ m ≤
      (1 + (2 : ℝ) ^ m * ‖x‖ ^ m + (2 : ℝ) ^ m) * (1 + ‖z‖ ^ m) := by
  have hY_norm : ‖ouPath (n := n) s x z‖ ≤ ‖x‖ + ‖z‖ := ouPath_norm_le_of_nonneg (n := n) hs x z
  have := one_add_rpow_norm_le_of_norm_le_const_add (n := n)
    (y := ouPath (n := n) s x z) (z := z) (A := ‖x‖) (m := m)
    (hA := norm_nonneg x) hm (by simpa [add_comm, add_left_comm, add_assoc] using hY_norm)
  simpa [add_comm, add_left_comm, add_assoc] using this

/-- Growth bound for composition with `ouPath`: for `s ≥ 0`, if
`‖g (ouPath s x z)‖ ≤ C * (1 + ‖ouPath s x z‖^m)`, then
`‖g (ouPath s x z)‖ ≤ (C * K) * (1 + ‖z‖^m)` where `K = 1 + 2^m * ‖x‖^m + 2^m`. -/
lemma ouPath_growth_bound {n : ℕ} (s : ℝ) (hs : 0 ≤ s) (x z : Fin n → ℝ)
    {g : (Fin n → ℝ) → ℝ} (C m : ℝ) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hg_bound : ‖g (ouPath (n := n) s x z)‖ ≤ C * (1 + ‖ouPath (n := n) s x z‖ ^ m)) :
    ‖g (ouPath (n := n) s x z)‖ ≤
      (C * (1 + (2 : ℝ) ^ m * ‖x‖ ^ m + (2 : ℝ) ^ m)) * (1 + ‖z‖ ^ m) := by
  have h1 := ouPath_one_add_rpow_bound (n := n) s hs x z m hm
  calc ‖g (ouPath (n := n) s x z)‖
      ≤ C * (1 + ‖ouPath (n := n) s x z‖ ^ m) := hg_bound
    _ ≤ C * ((1 + (2 : ℝ) ^ m * ‖x‖ ^ m + (2 : ℝ) ^ m) * (1 + ‖z‖ ^ m)) := by
        apply mul_le_mul_of_nonneg_left h1 hC
    _ = (C * (1 + (2 : ℝ) ^ m * ‖x‖ ^ m + (2 : ℝ) ^ m)) * (1 + ‖z‖ ^ m) := by ring

/-- The growth constant `C * K` of `ouPath_growth_bound`, with `K = 1 + 2^m * ‖x‖^m + 2^m`, is
positive when `C > 0`. -/
lemma ouPath_growth_const_pos {n : ℕ} (x : Fin n → ℝ) (C m : ℝ) (hC : 0 < C) :
    0 < C * (1 + (2 : ℝ) ^ m * ‖x‖ ^ m + (2 : ℝ) ^ m) := by
  have hK_pos : 0 < 1 + (2 : ℝ) ^ m * ‖x‖ ^ m + (2 : ℝ) ^ m := by
    have h2m : 0 ≤ (2 : ℝ) ^ m := Real.rpow_nonneg (by norm_num) m
    have hx : 0 ≤ ‖x‖ ^ m := Real.rpow_nonneg (norm_nonneg x) m
    linarith [mul_nonneg h2m hx]
  exact mul_pos hC hK_pos

/-! ## Balls inside `(0, t)`

For `s ∈ (0, t)`, the ball of radius `min (s/2) ((t-s)/2)` around `s` lies in `(0, t)`.
-/

/-- For s ∈ (0, t), the radius min(s/2, (t-s)/2) is positive. -/
lemma Ioo_ball_radius_pos {t s : ℝ} (hs : s ∈ Set.Ioo 0 t) :
    0 < min (s / 2) ((t - s) / 2) :=
  lt_min (by linarith [hs.1]) (by linarith [hs.2])

/-- If `s ∈ (0, t)` and `|r - s| < min (s/2) ((t-s)/2)`, then `0 < r`. -/
lemma Ioo_ball_mem_pos {t s r : ℝ} (hs : s ∈ Set.Ioo 0 t)
    (hr : |r - s| < min (s / 2) ((t - s) / 2)) : 0 < r := by
  have h1 : |r - s| < s / 2 := lt_of_lt_of_le hr (min_le_left _ _)
  linarith [(abs_lt.mp h1).1, hs.1]

/-- If `s ∈ (0, t)` and `|r - s| < min (s/2) ((t-s)/2)`, then `r < t`. -/
lemma Ioo_ball_mem_lt {t s r : ℝ} (hs : s ∈ Set.Ioo 0 t)
    (hr : |r - s| < min (s / 2) ((t - s) / 2)) : r < t := by
  have h2 : |r - s| < (t - s) / 2 := lt_of_lt_of_le hr (min_le_right _ _)
  linarith [(abs_lt.mp h2).2, hs.2]

/-- If `s ∈ (0, t)` and `|r - s| < min (s/2) ((t-s)/2)`, then `r ∈ (0, t)`. -/
lemma Ioo_ball_subset {t s r : ℝ} (hs : s ∈ Set.Ioo 0 t)
    (hr : |r - s| < min (s / 2) ((t - s) / 2)) : r ∈ Set.Ioo 0 t :=
  ⟨Ioo_ball_mem_pos hs hr, Ioo_ball_mem_lt hs hr⟩

/-- The ball with radius min(s/2, (t-s)/2) around s is contained in (0, t). -/
lemma Ioo_ball_subset_Ioo {t s : ℝ} (hs : s ∈ Set.Ioo 0 t) :
    Metric.ball s (min (s / 2) ((t - s) / 2)) ⊆ Set.Ioo 0 t := by
  intro r hr
  have hr' : |r - s| < min (s / 2) ((t - s) / 2) := by
    simpa [Metric.mem_ball, Real.dist_eq] using hr
  exact Ioo_ball_subset hs hr'

end Gaussian
