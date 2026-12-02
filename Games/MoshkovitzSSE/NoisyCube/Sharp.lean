import Games.MoshkovitzSSE.NoisyCube.SSE
import Boolean.Hypercontractivity.BonamiBeckner

/-!
# The sharp small-set expansion exponent for the noisy hypercube

Supporting analysis for `Games.MoshkovitzSSE.CutoffObstruction`, in the formalization of the
withdrawn paper Moshkovitz, *Strong Parallel Repetition for Unique Games on Small Set Expanders*
(arXiv:2103.08743).

`Games.MoshkovitzSSE.NoisyCube.stab_le_rpow` derives `Stab_ρ(A) ≤ μ(A)^{(3+ρ²)/(2+2ρ²)}` from the
`(2, q)` form of hypercontractivity by one Hölder step; the *sharp* exponent `2/(1+ρ)` needs the
dual `(1+σ², 2)` form `‖T_σ f‖₂ ≤ ‖f‖_{1+σ²}`.

The dual form is `Boolean.Cube.bonami_beckner` (module `Boolean.Hypercontractivity.BonamiBeckner`;
`⟪T_σ f, T_σ f⟫ ≤ (𝔼|f|^{1+σ²})^{2/(1+σ²)}`).  This file uses it, together with the Plancherel
identity `Boolean.Cube.ip_eq_sum_fhat` and the Fourier diagonalization `Boolean.Cube.fhat_Tρ`, to
obtain the **sharp** bound

`Stab_ρ(A) ≤ μ(A)^{2/(1+ρ)}`,  and at `ρ = 1 − δ`,  `Stab_{1−δ}(A) ≤ μ(A)^{2/(2−δ)}`.

The two ingredients fit together because `Stab_{σ²}(A) = ‖T_σ 1_A‖₂²`: both sides are
`∑_S σ^{2|S|} 1̂_A(S)²` (`stab_sq_eq_ip_Tρ`), so the sharp bound is exactly the dual
hypercontractive inequality applied to an indicator, whose `L^{1+σ²}` norm is `μ(A)^{1/(1+σ²)}`.

## Comparison of exponents

`sseExp_le_sharp` gives `(3+ρ²)/(2+2ρ²) ≤ 2/(1+ρ)` by the nonnegativity of
`(1−ρ)³`.  Since `μ(A) ≤ 1`, `stab_le_rpow_of_sharp` recovers the weaker stability bound
from the sharp one.

The refutations in `Games.MoshkovitzSSE.NoisyCube.Boundary` and `Games.MoshkovitzSSE.RandomCutoff`
need only an exponent bounded away from `1` by `Ω(δ)`, which `1 + δ/4` supplies.  The sharp
exponent is recorded because it is the exponent the withdrawn manuscript's own soundness analysis
invokes, which makes the comparison with the manuscript exact.
-/

namespace Games.MoshkovitzSSE.NoisyCube

open Boolean.Cube
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## `Stab_{σ²}(A) = ‖T_σ 1_A‖₂²` -/

/-- Noise stability is the inner product of the indicator against its noised version. -/
lemma stab_eq_ip (ρ : ℝ) (A : Finset (Ω ι)) :
    stab ρ A = ip (ind A) (Tρ ρ (ind A)) := rfl

/-- **The half-noise identity.**  `Stab_{σ²}(A) = ⟪T_σ 1_A, T_σ 1_A⟫ = ‖T_σ 1_A‖₂²`.

Both sides expand to `∑_S σ^{2|S|} · 1̂_A(S)²`: the left by Plancherel
(`Boolean.Cube.ip_eq_sum_fhat`) plus `Boolean.Cube.fhat_Tρ`, the right by
`Boolean.Cube.ip_Tρ_eq_sum`.  This is the step that converts the *dual* hypercontractive
inequality into a statement about noise stability. -/
lemma stab_sq_eq_ip_Tρ (σ : ℝ) (A : Finset (Ω ι)) :
    stab (σ ^ 2) A = ip (Tρ σ (ind A)) (Tρ σ (ind A)) := by
  rw [stab_eq_ip, ip_eq_sum_fhat, ip_Tρ_eq_sum]
  refine Finset.sum_congr rfl ?_
  intro S _
  rw [fhat_Tρ, ← pow_mul]
  ring

/-! ## The `L^p` norm of an indicator -/

/-- `𝔼[|1_A|^p] = μ(A)` for every `p ≠ 0`: an indicator is unchanged by every nonzero real
power (with `0^p = 0`). -/
lemma avg_abs_ind_rpow (A : Finset (Ω ι)) {p : ℝ} (hp : p ≠ 0) :
    avg (fun x => |ind A x| ^ p) = meas (ι := ι) A := by
  unfold meas
  congr 1
  funext x
  unfold ind
  by_cases hx : x ∈ A
  · simp [hx]
  · simp [hx, Real.zero_rpow hp]

/-! ## The sharp bound -/

/-- **Sharp small-set expansion of the noisy hypercube, half-noise parameterization.**

`Stab_{σ²}(A) ≤ μ(A)^{2/(1+σ²)}` for `0 ≤ σ ≤ 1`.

This is `Boolean.Cube.bonami_beckner` — the dual `(1+σ², 2)` hypercontractive inequality
`‖T_σ f‖₂ ≤ ‖f‖_{1+σ²}` — applied to `f = 1_A`, using `stab_sq_eq_ip_Tρ` on the left and
`avg_abs_ind_rpow` on the right. -/
theorem stab_sq_le_sharp {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (A : Finset (Ω ι)) :
    stab (σ ^ 2) A ≤ (meas (ι := ι) A) ^ (2 / (1 + σ ^ 2)) := by
  have hp : (1 : ℝ) + σ ^ 2 ≠ 0 := by positivity
  have hb := bonami_beckner (ι := ι) σ h0 h1 (ind A)
  rw [← stab_sq_eq_ip_Tρ, avg_abs_ind_rpow A hp] at hb
  exact hb

/-- **Sharp small-set expansion of the `ρ`-noisy hypercube.**

`Stab_ρ(A) ≤ μ(A)^{2/(1+ρ)}` for `0 ≤ ρ ≤ 1`, the textbook sharp exponent, obtained from
`stab_sq_le_sharp` at `σ = √ρ`.

This implies `stab_le_rpow` (see `sseExp_le_sharp` and `stab_le_rpow_of_sharp`). -/
theorem stab_le_sharp {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (A : Finset (Ω ι)) :
    stab ρ A ≤ (meas (ι := ι) A) ^ (2 / (1 + ρ)) := by
  have hsq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt h0
  have hle : Real.sqrt ρ ≤ 1 := by
    have := Real.sqrt_le_sqrt h1
    simpa using this
  have h := stab_sq_le_sharp (ι := ι) (Real.sqrt_nonneg ρ) hle A
  rwa [hsq] at h

/-- **Sharp small-set expansion at `ρ = 1 − δ`.**  `Stab_{1−δ}(A) ≤ μ(A)^{2/(2−δ)}` for
`0 ≤ δ ≤ 1`.

This is the exponent that the withdrawn manuscript's own "uniform number of labels" lemma
invokes; `NoisyCube.stab_le_meas_rpow` proves only the weaker `μ(A)^{1+δ/4}`, which is what
the refutation uses. -/
theorem stab_le_meas_rpow_sharp {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (A : Finset (Ω ι)) :
    stab (1 - δ) A ≤ (meas (ι := ι) A) ^ (2 / (2 - δ)) := by
  have h := stab_le_sharp (ι := ι) (ρ := 1 - δ) (by linarith) (by linarith) A
  have hrw : (1 : ℝ) + (1 - δ) = 2 - δ := by ring
  rwa [hrw] at h

/-! ## The Hölder exponent is dominated by the sharp one

This section proves the comparison stated in the module docstring of
`Games.MoshkovitzSSE.NoisyCube.SSE`: nothing proved there exceeds the sharp bound. -/

/-- `(3+ρ²)/(2+2ρ²) ≤ 2/(1+ρ)` for `0 ≤ ρ ≤ 1`; the difference of the cross-products is
`(1−ρ)³ ≥ 0`. -/
lemma sseExp_le_sharp {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : sseExp ρ ≤ 2 / (1 + ρ) := by
  unfold sseExp
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith [pow_nonneg (sub_nonneg.mpr h1) 3, sq_nonneg (1 - ρ), sq_nonneg ρ]

/-- The bound of `NoisyCube.stab_le_rpow` re-derived from the sharp bound, confirming that the
weaker exponent claims nothing the sharp one does not already give. -/
theorem stab_le_rpow_of_sharp {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) (A : Finset (Ω ι)) :
    stab ρ A ≤ (meas (ι := ι) A) ^ sseExp ρ := by
  rcases eq_or_lt_of_le (meas_nonneg (ι := ι) A) with hμ | hμ
  · -- `μ(A) = 0`: both right-hand sides vanish
    have hz : (meas (ι := ι) A) = 0 := hμ.symm
    have hne : sseExp ρ ≠ 0 := ne_of_gt (sseExp_pos h0)
    have hne' : (2 : ℝ) / (1 + ρ) ≠ 0 := by positivity
    have h := stab_le_sharp (ι := ι) (le_of_lt h0) h1 A
    rw [hz, Real.zero_rpow hne'] at h
    rw [hz, Real.zero_rpow hne]
    exact h
  · refine le_trans (stab_le_sharp (ι := ι) (le_of_lt h0) h1 A) ?_
    exact Real.rpow_le_rpow_of_exponent_ge hμ (meas_le_one A)
      (sseExp_le_sharp (le_of_lt h0) h1)

end

end Games.MoshkovitzSSE.NoisyCube
