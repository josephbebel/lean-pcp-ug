import Gaussian.BakryLedoux.Growth.Integrability

/-!
# Iterated derivatives under affine maps and change of norm

Norm bounds for iterated derivatives of `f ∘ g` when `g` is a scalar-affine map `y ↦ ρy + c`
(`norm_iteratedFDeriv_comp_affine_le`) and a polynomial-growth bound for `u ↦ f (ρu + σz)` uniform
on a unit ball (`ou_affine_iteratedFDeriv_bound_on_ball`); the same bounds for composition with the
identifications `toLp`/`ofLp` between the coordinate model `Fin n → ℝ` (sup norm) and
`GaussianSpaceEuc n` (`L²` norm); and the conversion of polynomial growth bounds between the two
models (`growth_L2_to_sup_norm`).
-/

open Finset

namespace Gaussian

open OUParameterHelpers

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

set_option maxHeartbeats 1000000

/-! ### Chain rule for iterated derivatives with affine maps

For an affine map `y ↦ ρy + c` where ρ is a scalar, the iterated derivative of `f ∘ affine`
satisfies `D^k(f ∘ affine)(x) = ρ^k * D^k f(ρx + c)`. This follows from the general chain rule
for compositions with linear maps, noting that the derivative of `y ↦ ρy + c` is `ρ * I`. -/

/-- The norm of `ρ • id` as a continuous linear map equals `|ρ|`. -/
lemma norm_smul_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] (ρ : ℝ) :
    ‖ρ • ContinuousLinearMap.id ℝ E‖ = |ρ| := by
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]

/-- The norm of an iterated derivative composed with scalar multiplication.

For `g = ρ • id`, the composition `(D^k f(y)).compContinuousLinearMap (fun _ => g)` has norm
bounded by `|ρ|^k * ‖D^k f(y)‖`. -/
lemma norm_iteratedFDeriv_compContinuousLinearMap_smul {n : ℕ} (hn : 0 < n)
    (k : ℕ) (f : (Fin n → ℝ) → ℝ) (ρ : ℝ) (y : Fin n → ℝ) :
    ‖(iteratedFDeriv ℝ k f y).compContinuousLinearMap
        (fun _ => ρ • ContinuousLinearMap.id ℝ (Fin n → ℝ))‖ ≤
      |ρ| ^ k * ‖iteratedFDeriv ℝ k f y‖ := by
  have : Nonempty (Fin n) := ⟨0, hn⟩
  have : Nontrivial (Fin n → ℝ) := inferInstance
  -- The multilinear map composed with (ρ • id) in each slot scales by |ρ|^k
  calc ‖(iteratedFDeriv ℝ k f y).compContinuousLinearMap
          (fun _ => ρ • ContinuousLinearMap.id ℝ (Fin n → ℝ))‖
      ≤ ‖iteratedFDeriv ℝ k f y‖ *
          ∏ _i : Fin k, ‖ρ • ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ k f y‖ * ∏ _i : Fin k, |ρ| := by
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        exact norm_smul_id ρ
    _ = ‖iteratedFDeriv ℝ k f y‖ * |ρ| ^ k := by rw [Finset.prod_const, Finset.card_fin]
    _ = |ρ| ^ k * ‖iteratedFDeriv ℝ k f y‖ := mul_comm _ _

/-- Chain rule for iterated derivatives with scalar-affine composition.

If `g(y) = ρy + c`, then `D^k(f ∘ g)(x) = (D^k f(ρx + c)) ∘ (ρ • id, ..., ρ • id)`, so
`‖D^k(f ∘ g)(x)‖ ≤ |ρ|^k * ‖D^k f(ρx + c)‖`. The hypothesis `0 < n` makes the domain nontrivial,
as `norm_smul_id` requires. -/
lemma norm_iteratedFDeriv_comp_affine_le {n : ℕ} (hn : 0 < n) {k : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ k f) (ρ : ℝ) (c x : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ k (fun y => f (ρ • y + c)) x‖ ≤ |ρ| ^ k * ‖iteratedFDeriv ℝ k f (ρ • x + c)‖ := by
  have : Nonempty (Fin n) := ⟨0, hn⟩
  have : Nontrivial (Fin n → ℝ) := inferInstance
  -- The affine map y ↦ ρy + c decomposes as (y ↦ y + c) ∘ (y ↦ ρy)
  have h_rewrite : (fun y => f (ρ • y + c)) = (fun y => f (y + c)) ∘ (fun y => ρ • y) := by
    ext y; simp
  rw [h_rewrite]
  have hfc : ContDiff ℝ k (fun y => f (y + c)) := hf.comp (contDiff_id.add contDiff_const)
  -- Chain rule: `D^k((f(·+c)) ∘ (ρ•·))(x) = (D^k(f(·+c))(ρx)) ∘ (ρ•id, ..., ρ•id)`
  have h_chain := ContinuousLinearMap.iteratedFDeriv_comp_right
    (ρ • ContinuousLinearMap.id ℝ (Fin n → ℝ)) hfc x le_rfl
  have h_comp_eq : (fun y => f (y + c)) ∘ (fun y => ρ • y) =
      (fun y => f (y + c)) ∘ (ρ • ContinuousLinearMap.id ℝ (Fin n → ℝ)) := by
    ext y; simp only [Function.comp_apply, FunLike.coe_smul,
      ContinuousLinearMap.coe_id', Pi.smul_apply, id_eq]
  have h_point : (ρ • ContinuousLinearMap.id ℝ (Fin n → ℝ)) x = ρ • x := by
    simp only [FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply, id_eq]
  simp only [h_comp_eq, h_chain, h_point]
  -- Translation does not change derivatives: `D^k(f(· + c))(ρx) = D^k f(ρx + c)`
  have h_translate : iteratedFDeriv ℝ k (fun y => f (y + c)) (ρ • x) =
      iteratedFDeriv ℝ k f (ρ • x + c) := iteratedFDeriv_comp_add_right k c (ρ • x)
  simp only [h_translate]
  exact norm_iteratedFDeriv_compContinuousLinearMap_smul hn k f ρ (ρ • x + c)

/-- Polynomial envelope, uniform on a unit ball, for derivatives of `u ↦ f (ρu + σz)`.

If `‖D^j f u‖ ≤ C_j (1 + ‖u‖^{m_j})` for all `u` (with `C_j > 0`, `m_j ≥ 0`) and `‖y - x‖ < 1`, then
the `j`-th derivative of `u ↦ f (ρu + σz)` at `y` has norm at most
`|ρ|^j C_j · 2 (2K)^{m_j} · (1 + ‖z‖^{m_j})`, where `K = |ρ| (‖x‖ + 1) + |σ| + 1`. -/
lemma ou_affine_iteratedFDeriv_bound_on_ball {n j : ℕ}
    (hn_pos : 0 < n) (f : (Fin n → ℝ) → ℝ) (hf_j : ContDiff ℝ j f)
    (ρ σ : ℝ) (x y z : Fin n → ℝ) (Cj mj : ℝ)
    (hCj_pos : 0 < Cj) (hmj_nn : 0 ≤ mj)
    (hfj_bound : ∀ u, ‖iteratedFDeriv ℝ j f u‖ ≤ Cj * (1 + ‖u‖^mj))
    (hy : y ∈ Metric.ball x 1) :
    ‖iteratedFDeriv ℝ j (fun u => f (fun i => ρ * u i + σ * z i)) y‖ ≤
      (|ρ| ^ j * Cj * (2 * (2 * (|ρ| * (‖x‖ + 1) + |σ| + 1)) ^ mj)) * (1 + ‖z‖ ^ mj) := by
  let K : ℝ := |ρ| * (‖x‖ + 1) + |σ| + 1
  have h_chain :
      ‖iteratedFDeriv ℝ j (fun u => f (ρ • u + σ • z)) y‖ ≤
        |ρ| ^ j * ‖iteratedFDeriv ℝ j f (ρ • y + σ • z)‖ := by
    simpa using norm_iteratedFDeriv_comp_affine_le hn_pos (k := j) f hf_j ρ (σ • z) y
  have hy_norm : ‖y‖ ≤ ‖x‖ + 1 := norm_le_norm_add_one_of_mem_ball (x := x) hy
  have hK_le : ou_growth_constant ρ σ y ≤ K := by
    simpa [K] using ou_growth_constant_le_envelope (n := n) ρ σ x y hy_norm
  have h_path : ‖ρ • y + σ • z‖ ≤ K * (1 + ‖z‖) :=
    ou_path_norm_bound_with_envelope (n := n) ρ σ y z hK_le
  have hK_ge_one : 1 ≤ K := by
    simpa [K] using ou_aux_K_ge_one (n := n) ρ σ x
  have h_poly :
      1 + ‖ρ • y + σ • z‖ ^ mj ≤ 2 * (2 * K) ^ mj * (1 + ‖z‖ ^ mj) :=
    one_add_rpow_norm_le_of_norm_le_mul_one_add (y := ρ • y + σ • z) (z := z) (K := K) (m := mj)
      hK_ge_one hmj_nn h_path
  have hCj_nn : 0 ≤ Cj := le_of_lt hCj_pos
  have h_fbound : ‖iteratedFDeriv ℝ j f (ρ • y + σ • z)‖ ≤ Cj * (1 + ‖ρ • y + σ • z‖ ^ mj) :=
    hfj_bound (ρ • y + σ • z)
  have h1' :
      |ρ| ^ j * ‖iteratedFDeriv ℝ j f (ρ • y + σ • z)‖ ≤
        |ρ| ^ j * (Cj * (1 + ‖ρ • y + σ • z‖ ^ mj)) :=
    abs_pow_mul_le_abs_pow_mul (ρ := ρ) (j := j) h_fbound
  have h2' :
      |ρ| ^ j * (Cj * (1 + ‖ρ • y + σ • z‖ ^ mj)) ≤
        |ρ| ^ j * (Cj * (2 * (2 * K) ^ mj * (1 + ‖z‖ ^ mj))) := by
    have hmul :
        Cj * (1 + ‖ρ • y + σ • z‖ ^ mj) ≤ Cj * (2 * (2 * K) ^ mj * (1 + ‖z‖ ^ mj)) :=
      mul_le_mul_of_nonneg_left h_poly hCj_nn
    exact abs_pow_mul_le_abs_pow_mul (ρ := ρ) (j := j) hmul
  calc
    ‖iteratedFDeriv ℝ j (fun u => f (fun i => ρ * u i + σ * z i)) y‖
        = ‖iteratedFDeriv ℝ j (fun u => f (ρ • u + σ • z)) y‖ := by
            have hfun :
                (fun u => f (fun i => ρ * u i + σ * z i)) = (fun u => f (ρ • u + σ • z)) := by
              ext u
              rfl
            rw [hfun]
    _ ≤ |ρ| ^ j * ‖iteratedFDeriv ℝ j f (ρ • y + σ • z)‖ := h_chain
    _ ≤ |ρ| ^ j * (Cj * (1 + ‖ρ • y + σ • z‖ ^ mj)) := h1'
    _ ≤ |ρ| ^ j * (Cj * (2 * (2 * K) ^ mj * (1 + ‖z‖ ^ mj))) := h2'
    _ = (|ρ| ^ j * Cj * (2 * (2 * (|ρ| * (‖x‖ + 1) + |σ| + 1)) ^ mj)) * (1 + ‖z‖ ^ mj) := by
          simp only [K, mul_assoc, mul_left_comm, mul_comm]

/-! ### Chain rule for composition with toLp

When composing a function `f : GaussianSpaceEuc n → ℝ` with `toLp : (Fin n → ℝ) → GaussianSpaceEuc n`,
the iterated derivatives satisfy a chain rule with norm bound involving `(√n)^k`.

This is because `toLp` has operator norm ≤ √n (L² norm vs sup norm), and the chain rule
for iterated derivatives gives:
  `D^k(f ∘ toLp)(y) = (D^k f(toLp y)).compContinuousLinearMap (fun _ => toLp)`

The norm comparisons used, from `Gaussian.BakryLedoux.NormBounds`:
- `euclidean_norm_le_sqrt_n_mul_pi_norm`: `‖toLp y‖ ≤ √n * ‖y‖`
- `pi_norm_le_euclidean_norm`: `‖y‖ ≤ ‖toLp y‖`
-/

/-- The operator norm of `toLp` as a continuous linear map is at most `√n`.

This maps from `(Fin n → ℝ, ‖·‖_∞)` to `(GaussianSpaceEuc n, ‖·‖_L²)`.
Since `‖toLp y‖_L² ≤ √n * ‖y‖_∞`, the operator norm is bounded by `√n`. -/
lemma norm_toLp_continuousLinearMap_le {n : ℕ} :
    ‖(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap‖ ≤ Real.sqrt n := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg n)
  intro y
  have h_eq : (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap y =
      WithLp.toLp 2 y := rfl
  rw [h_eq]
  exact euclidean_norm_le_sqrt_n_mul_pi_norm y

/-- Chain rule for iterated derivatives of `f ∘ toLp`.

For `f : GaussianSpaceEuc n → ℝ` smooth and `g = f ∘ toLp`, the k-th derivative satisfies:
  `‖D^k g(y)‖ ≤ (√n)^k * ‖D^k f(toLp y)‖`

This follows from:
1. `iteratedFDeriv ℝ k g y = (iteratedFDeriv ℝ k f (toLp y)).compContinuousLinearMap (fun _ => toLp)`
2. `‖M.compContinuousLinearMap L‖ ≤ ‖M‖ * ∏ i, ‖L i‖ ≤ ‖M‖ * ‖toLp‖^k ≤ ‖M‖ * (√n)^k`
-/
lemma norm_iteratedFDeriv_comp_toLp_le {n : ℕ} {k : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ k f) (y : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ k (fun z => f (WithLp.toLp 2 z)) y‖ ≤
      Real.sqrt n ^ k * ‖iteratedFDeriv ℝ k f (WithLp.toLp 2 y)‖ := by
  let L : (Fin n → ℝ) →L[ℝ] GaussianSpaceEuc n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap
  have hL_y_eq : L y = WithLp.toLp 2 y := rfl
  have h_chain := iteratedFDeriv_comp_toLp_eq (k := k) f hf y
  rw [h_chain]
  calc ‖(iteratedFDeriv ℝ k f (L y)).compContinuousLinearMap fun _ => L‖
      ≤ ‖iteratedFDeriv ℝ k f (L y)‖ * ∏ _ : Fin k, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ k f (L y)‖ * ‖L‖ ^ k := by
        rw [Finset.prod_const, Finset.card_fin]
    _ ≤ ‖iteratedFDeriv ℝ k f (L y)‖ * Real.sqrt n ^ k := by
        gcongr
        exact norm_toLp_continuousLinearMap_le
    _ = Real.sqrt n ^ k * ‖iteratedFDeriv ℝ k f (L y)‖ := mul_comm _ _
    _ = Real.sqrt n ^ k * ‖iteratedFDeriv ℝ k f (WithLp.toLp 2 y)‖ := by rw [hL_y_eq]

/-- The operator norm of `ofLp` as a continuous linear map is at most 1.

This maps from `(GaussianSpaceEuc n, ‖·‖_L²)` to `(Fin n → ℝ, ‖·‖_∞)`.
Since `‖ofLp x‖_∞ = sup_i |x_i| ≤ ‖x‖_L²`, the operator norm is bounded by 1. -/
lemma norm_ofLp_continuousLinearMap_le {n : ℕ} :
    ‖(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 1)
  intro x
  simp only [one_mul]
  have h_eq : (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap x =
      x.ofLp := rfl
  rw [h_eq]
  -- sup norm ≤ L² norm
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  exact PiLp.norm_apply_le x i

/-- Chain rule for iterated derivatives of `f ∘ ofLp`.

For `f : (Fin n → ℝ) → ℝ` smooth and `g = f ∘ ofLp`, the k-th derivative satisfies:
  `‖D^k g(x)‖ ≤ ‖D^k f(ofLp x)‖`

This is simpler than the `toLp` case because `‖ofLp‖_op ≤ 1`.
-/
lemma norm_iteratedFDeriv_comp_ofLp_le {n : ℕ} {k : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ k f) (x : GaussianSpaceEuc n) :
    ‖iteratedFDeriv ℝ k (fun z => f z.ofLp) x‖ ≤
      ‖iteratedFDeriv ℝ k f x.ofLp‖ := by
  let L : GaussianSpaceEuc n →L[ℝ] (Fin n → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap
  have hL_x_eq : L x = x.ofLp := rfl
  have h_chain := iteratedFDeriv_comp_ofLp_eq (k := k) f hf x
  rw [h_chain]
  calc ‖(iteratedFDeriv ℝ k f (L x)).compContinuousLinearMap fun _ => L‖
      ≤ ‖iteratedFDeriv ℝ k f (L x)‖ * ∏ _ : Fin k, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ k f (L x)‖ * ‖L‖ ^ k := by
        rw [Finset.prod_const, Finset.card_fin]
    _ ≤ ‖iteratedFDeriv ℝ k f (L x)‖ * 1 ^ k := by
        gcongr
        exact norm_ofLp_continuousLinearMap_le
    _ = ‖iteratedFDeriv ℝ k f (L x)‖ := by ring
    _ = ‖iteratedFDeriv ℝ k f x.ofLp‖ := by rw [hL_x_eq]

/-! ### Growth bound conversion: L² to sup norm

When transferring growth bounds from GaussianSpaceEuc (L² norm) to the coordinate model
(sup norm), we pick up a factor of (√n)^m from the norm inequality ‖toLp y‖ ≤ √n * ‖y‖. -/

/-- Convert an `L²` growth bound to a sup-norm growth bound.

If `‖D^k f(x)‖ ≤ C * (1 + ‖x‖^m)` for all `x` in `GaussianSpaceEuc n` (`L²` norm), then
`‖D^k (f ∘ toLp)(y)‖ ≤ (√n)^(k+m) * C * (1 + ‖y‖^m)` with the sup norm on the right.
The factor `(√n)^k` comes from the chain rule through `toLp`, and `(√n)^m` from
`‖toLp y‖ ≤ √n * ‖y‖`.

The hypothesis `k > 0` is needed: for `k = 0`, `n = 0` and `m > 0` the right side is `0` while
the value of `f` may be positive. For `k > 0` and `n = 0` both sides vanish. -/
lemma growth_L2_to_sup_norm {n : ℕ} {k : ℕ} (hk : 0 < k) {C m : ℝ} (hC : 0 < C) (hm : 0 ≤ m)
    (f : GaussianSpaceEuc n → ℝ) (hf : ContDiff ℝ k f)
    (hf_growth : ∀ x : GaussianSpaceEuc n, ‖iteratedFDeriv ℝ k f x‖ ≤ C * (1 + ‖x‖^m)) :
    ∀ y : Fin n → ℝ, ‖iteratedFDeriv ℝ k (fun z => f (WithLp.toLp 2 z)) y‖ ≤
      Real.sqrt n ^ k * Real.sqrt n ^ m * C * (1 + ‖y‖^m) := by
  intro y
  -- Step 1: Chain rule gives (√n)^k factor
  have h_chain := norm_iteratedFDeriv_comp_toLp_le f hf y
  have h_bound := hf_growth (WithLp.toLp 2 y)
  have h1 : ‖iteratedFDeriv ℝ k (fun z => f (WithLp.toLp 2 z)) y‖ ≤
      Real.sqrt n ^ k * C * (1 + ‖(WithLp.toLp 2 y : GaussianSpaceEuc n)‖^m) := by
    calc ‖iteratedFDeriv ℝ k (fun z => f (WithLp.toLp 2 z)) y‖
        ≤ Real.sqrt n ^ k * ‖iteratedFDeriv ℝ k f (WithLp.toLp 2 y)‖ := h_chain
      _ ≤ Real.sqrt n ^ k * (C * (1 + ‖(WithLp.toLp 2 y : GaussianSpaceEuc n)‖^m)) := by
          gcongr
      _ = Real.sqrt n ^ k * C * (1 + ‖(WithLp.toLp 2 y : GaussianSpaceEuc n)‖^m) := by ring
  -- Step 2: Convert L² norm to sup norm with (√n)^m factor
  -- ‖toLp y‖ ≤ √n * ‖y‖, so (1 + ‖toLp y‖^m) ≤ (1 + (√n)^m * ‖y‖^m) ≤ (√n)^m * (1 + ‖y‖^m)
  have h_norm_le : ‖(WithLp.toLp 2 y : GaussianSpaceEuc n)‖ ≤ Real.sqrt n * ‖y‖ :=
    euclidean_norm_le_sqrt_n_mul_pi_norm y
  by_cases hn : n = 0
  case pos =>
    subst hn
    -- `n = 0`: the space is a point and `(√0)^k = 0` for `k ≥ 1`, so both sides vanish.
    have hy_eq : y = 0 := by ext i; exact i.elim0
    have h_sqrt_0 : Real.sqrt (0 : ℕ) = 0 := by simp
    have h0k : (0 : ℝ) ^ k = 0 := zero_pow (Nat.pos_iff_ne_zero.mp hk)
    simp only [hy_eq, h_sqrt_0, h0k, zero_mul] at h1 ⊢
    exact h1
  case neg =>
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have h_sqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
    have h_sqrt_ge_one : 1 ≤ Real.sqrt n :=
      Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn_pos)
    have h_sqrt_m_ge_one : 1 ≤ Real.sqrt n ^ m := Real.one_le_rpow h_sqrt_ge_one hm
    -- (1 + ‖toLp y‖^m) ≤ (1 + (√n * ‖y‖)^m) = (1 + (√n)^m * ‖y‖^m) ≤ (√n)^m * (1 + ‖y‖^m)
    have h_rpow_le : ‖(WithLp.toLp 2 y : GaussianSpaceEuc n)‖^m ≤ Real.sqrt n ^ m * ‖y‖^m := by
      calc ‖(WithLp.toLp 2 y : GaussianSpaceEuc n)‖^m
          ≤ (Real.sqrt n * ‖y‖)^m := Real.rpow_le_rpow (norm_nonneg _) h_norm_le hm
        _ = Real.sqrt n ^ m * ‖y‖^m := Real.mul_rpow (Real.sqrt_nonneg n) (norm_nonneg y)
    have h_factor : 1 + Real.sqrt n ^ m * ‖y‖^m ≤ Real.sqrt n ^ m * (1 + ‖y‖^m) := by
      calc 1 + Real.sqrt n ^ m * ‖y‖^m
          ≤ Real.sqrt n ^ m + Real.sqrt n ^ m * ‖y‖^m :=
            by
              simpa [add_comm, add_left_comm, add_assoc] using
                add_le_add_right h_sqrt_m_ge_one (Real.sqrt n ^ m * ‖y‖^m)
        _ = Real.sqrt n ^ m * (1 + ‖y‖^m) := by ring
    calc ‖iteratedFDeriv ℝ k (fun z => f (WithLp.toLp 2 z)) y‖
        ≤ Real.sqrt n ^ k * C * (1 + ‖(WithLp.toLp 2 y : GaussianSpaceEuc n)‖^m) := h1
      _ ≤ Real.sqrt n ^ k * C * (1 + Real.sqrt n ^ m * ‖y‖^m) := by gcongr
      _ ≤ Real.sqrt n ^ k * C * (Real.sqrt n ^ m * (1 + ‖y‖^m)) := by gcongr
      _ = Real.sqrt n ^ k * Real.sqrt n ^ m * C * (1 + ‖y‖^m) := by ring


end Gaussian

