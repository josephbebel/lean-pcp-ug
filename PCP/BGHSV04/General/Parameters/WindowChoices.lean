import PCP.BGHSV04.General.Parameters.SizeBounds

/-!
# The explicit parameter choices of the general-`m` window verifier

The window verifier `exists_uniformBlockPaddedGeneralWindowBalancedVerifierAlpha` and the threshold
bound `exists_rep_blockWindowMainConstructField_generalWindowWeighted_ge_expectedRobustness_twoPow`
together have about twenty-five numeric side conditions.  Several of them fix a parameter rather
than constrain one; this file makes those choices explicit and discharges the conditions they
determine, one named lemma each:

* the Claim 8.5 sampling parameter `samplingDelta = u/2` with
  `u = generalWindowSamplingParam ε γ δ = min (γδ) (24ε/(7·2^29))`: `hu`, `hsdε`, `hsampling0`,
  `hsampling1`, `hinput_lt`, `hτ`;
* the rescaling factor `generalWindowSamplingScale ε` that turns Theorem 3.1's size hypothesis in
  `(γδ)³` into one in `u³` (the hypothesis `huA` of `blockWindowSize_of_hypothesis`).

The balanced arity width `L = ⌈4/(γδ)⌉` is fixed in `PCP.BGHSV04.General.Window.BalancedArityCycle`
(`balancedThreshold_ge_of_halved`); the field `blockWindowMainConstructField m n ε` and its exponent
are fixed in `PCP.BGHSV04.General.Parameters.EnlargedField`.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-! ### 1. The Claim 8.5 sampling parameter -/

/-- The `ε`-side cap `24ε/(7·2^29)` on the Claim 8.5 sampling parameter `u`: `hsdε` reads
`samplingDelta ≤ 12ε/(7·2^29)`, and the window construction runs at `samplingDelta = u/2`. -/
def generalWindowSamplingCap (ε : ℝ) : ℝ := 24 * ε / (7 * 2 ^ 29)

theorem generalWindowSamplingCap_pos {ε : ℝ} (hε0 : 0 < ε) : 0 < generalWindowSamplingCap ε := by
  unfold generalWindowSamplingCap
  positivity

/-- The Claim 8.5 sampling parameter `u` of the general-`m` window construction: the smaller of
Theorem 3.1's `γ·δ` and the cap `generalWindowSamplingCap ε`. -/
def generalWindowSamplingParam (ε γ δ : ℝ) : ℝ := min (γ * δ) (generalWindowSamplingCap ε)

theorem generalWindowSamplingParam_pos {ε γ δ : ℝ} (hε0 : 0 < ε) (hγ0 : 0 < γ) (hδ0 : 0 < δ) :
    0 < generalWindowSamplingParam ε γ δ :=
  lt_min (by positivity) (generalWindowSamplingCap_pos hε0)

/-- **`hu`:** `u ≤ γ·δ`. -/
theorem generalWindowSamplingParam_le_mul (ε γ δ : ℝ) :
    generalWindowSamplingParam ε γ δ ≤ γ * δ := min_le_left _ _

theorem generalWindowSamplingParam_le_cap (ε γ δ : ℝ) :
    generalWindowSamplingParam ε γ δ ≤ generalWindowSamplingCap ε := min_le_right _ _

/-- **`hsdε` at `samplingDelta = u/2`:** `u/2 ≤ 12ε/(7·2^29)`. -/
theorem generalWindowSamplingParam_hsdeps (ε γ δ : ℝ) :
    generalWindowSamplingParam ε γ δ / 2 ≤ 12 * ε / (7 * 2 ^ 29) := by
  have h := generalWindowSamplingParam_le_cap ε γ δ
  unfold generalWindowSamplingCap at h
  linarith

/-- **`hsampling1` at `samplingDelta = u/2`:** `u/2 ≤ 1` for `0 < γ < 1/2` and `δ < 1/2`. -/
theorem generalWindowSamplingParam_le_one {ε γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hδ1 : δ < 1 / 2) : generalWindowSamplingParam ε γ δ / 2 ≤ 1 := by
  have h := generalWindowSamplingParam_le_mul ε γ δ
  nlinarith

/-- **`hinput_lt` at `samplingDelta = u/2`:** the sampling parameter is below the proximity
parameter, `u/2 < δ`. -/
theorem generalWindowSamplingParam_lt_delta {ε γ δ : ℝ} (hγ1 : γ < 1 / 2)
    (hδ0 : 0 < δ) : generalWindowSamplingParam ε γ δ / 2 < δ := by
  have h := generalWindowSamplingParam_le_mul ε γ δ
  nlinarith

/-- **`hτ`:** the Claim 8.5 deviation leaves the input term nonnegative,
`0 ≤ δ - (u/2)/324`. -/
theorem generalWindowSamplingParam_htau {ε γ δ : ℝ} (hε0 : 0 < ε) (hγ0 : 0 < γ)
    (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) :
    0 ≤ δ - generalWindowSamplingParam ε γ δ / 2 / 324 := by
  have h := generalWindowSamplingParam_lt_delta (ε := ε) hγ1 hδ0
  have h0 : 0 < generalWindowSamplingParam ε γ δ := generalWindowSamplingParam_pos hε0 hγ0 hδ0
  linarith

/-! ### 2. The rescaling factor for the size hypothesis -/

/-- The factor `⌈(1/(4·cap))³⌉ + 1` by which capping the sampling parameter at
`generalWindowSamplingCap ε` weakens Theorem 3.1's size hypothesis.  It depends only on `ε`, so it
is absorbed into the universal constant `c`. -/
def generalWindowSamplingScale (ε : ℝ) : ℕ :=
  ⌈(1 / (4 * generalWindowSamplingCap ε)) ^ 3⌉₊ + 1

theorem generalWindowSamplingScale_pos (ε : ℝ) : 0 < generalWindowSamplingScale ε := by
  unfold generalWindowSamplingScale
  omega

/-- **`huA` of `blockWindowSize_of_hypothesis`.**

`(γδ)³ ≤ generalWindowSamplingScale ε · u³`: either the cap is inactive and the two sides agree, or
`γδ ≤ 1/4` and `u` is the cap, in which case `(γδ)³ ≤ 1/64 ≤ (1/(4·cap))³·cap³`. -/
theorem generalWindowSamplingParam_scale {ε γ δ : ℝ} (hε0 : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (γ * δ) ^ 3 ≤ (generalWindowSamplingScale ε : ℝ) * generalWindowSamplingParam ε γ δ ^ 3 := by
  have hcap := generalWindowSamplingCap_pos hε0
  have hA1 : (1 : ℝ) ≤ (generalWindowSamplingScale ε : ℝ) := by
    have : 1 ≤ generalWindowSamplingScale ε := generalWindowSamplingScale_pos ε
    exact_mod_cast this
  have hgd : (0 : ℝ) < γ * δ := by positivity
  rcases le_total (γ * δ) (generalWindowSamplingCap ε) with h | h
  · have hu : generalWindowSamplingParam ε γ δ = γ * δ := min_eq_left h
    rw [hu]
    nlinarith [pow_pos hgd 3]
  · have hu : generalWindowSamplingParam ε γ δ = generalWindowSamplingCap ε := min_eq_right h
    rw [hu]
    have hquarter : γ * δ ≤ 1 / 4 := by nlinarith
    have hsmall : (γ * δ) ^ 3 ≤ 1 / 64 := by nlinarith [hgd.le, sq_nonneg (γ * δ)]
    have hceil : (1 / (4 * generalWindowSamplingCap ε)) ^ 3 ≤
        (generalWindowSamplingScale ε : ℝ) := by
      have h1 : ((⌈(1 / (4 * generalWindowSamplingCap ε)) ^ 3⌉₊ : ℕ) : ℝ) ≤
          (generalWindowSamplingScale ε : ℝ) := by
        unfold generalWindowSamplingScale
        push_cast
        linarith
      exact le_trans (Nat.le_ceil _) h1
    have hbig : (1 : ℝ) / 64 ≤
        (generalWindowSamplingScale ε : ℝ) * generalWindowSamplingCap ε ^ 3 := by
      have hrw : (1 / (4 * generalWindowSamplingCap ε)) ^ 3 * generalWindowSamplingCap ε ^ 3 =
          1 / 64 := by
        field_simp
        ring
      nlinarith [pow_pos hcap 3, mul_le_mul_of_nonneg_right hceil (pow_pos hcap 3).le]
    linarith

end

end
end PCP.BGHSV04
