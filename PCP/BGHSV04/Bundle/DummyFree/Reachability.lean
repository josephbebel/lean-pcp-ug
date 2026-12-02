import PCP.BGHSV04.Bundle.DummyFree.Uniform

/-!
# The threshold without dummy padding reaches Theorem 3.1's expected robustness

Theorem 3.1 (the Main Construct) of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs
of Proximity, Shorter PCPs and Applications to Coding*, asks for expected robustness
`(1 - γ/3)² · δ` under the assumption `δ ≤ γ/c` for a universal constant `c`.
`bundledPhysicalShortWeightedRobustThresholdValidRep_forces_quadratic_delta` shows that the
dummy-padded §8.3 weighting cannot achieve this: its input mass `A·B` and proof mass `(1-A)(1-B)`
are a product, so `A·B ≥ (1-γ/3)²` forces the proof mass below `4γ²/9`, and `δ ≤ γ/c` is one
factor of `γ` short of covering that for every universal constant `c`.

This file proves the converse for the weighting without dummies
(`PCP.BGHSV04.Binary.DummyFreeShare`, `PCP.BGHSV04.Bundle.DummyFree.Share`). There the two masses
are `rep·K/(C + rep·K)` and `C/(C + rep·K)` with `C = Aalg + |F|`; they are complementary, and
`exists_rep_baseShares` shows that a single `rep` puts the input mass above `1 - γ/6` and the proof
mass above `γ/12` at the same time. `baseInputArm_ge_expectedRobustness` then shows that the
input arm of the Claim-8.5 branch is at least `(1 - γ/3)² · δ` without any assumption relating `δ`
and `γ`, and `baseProofBranch_ge_expectedRobustness_of_delta_le` shows that every proof-side branch
is at least `(1 - γ/3)² · δ` once `δ ≤ γ/c` for a large enough universal constant `c`, a single
factor of `γ` as in the paper's Remark 7.3. The main result is
`exists_rep_bundledPhysicalShortBaseRobustThreshold_ge_expectedRobustness`.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- **One parameter, both shares.** For `0 < K ≤ C` and `0 < γ < 1/2` there is a repetition
count `rep > 0` with `rep·K/(C + rep·K) ≥ 1 - γ/6` and `C/(C + rep·K) ≥ γ/12`. Here `C` counts the
proof-side base positions and `K` the input positions, repeated `rep` times among themselves; the
two shares are complementary, so one choice of `rep` serves both.

Contrast `repWeighting_prod_le_left` and `repWeighting_prod_le_right`: for the dummy-padded
weighting an input mass of `1 - x` forces the proof mass below `x²`. -/
theorem exists_rep_baseShares {C K : ℕ} (hC : 0 < C) (hK : 0 < K) (hKC : K ≤ C)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    ∃ rep : ℕ, 0 < rep ∧
      1 - γ / 6 ≤ ((rep : ℝ) * (K : ℝ)) / ((C : ℝ) + (rep : ℝ) * (K : ℝ)) ∧
      γ / 12 ≤ (C : ℝ) / ((C : ℝ) + (rep : ℝ) * (K : ℝ)) := by
  have hCr : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hKCr : (K : ℝ) ≤ (C : ℝ) := by exact_mod_cast hKC
  set a : ℝ := 6 * (C : ℝ) / (γ * (K : ℝ)) with ha
  have hapos : 0 < a := by rw [ha]; positivity
  refine ⟨⌈a⌉₊, Nat.ceil_pos.mpr hapos, ?_, ?_⟩
  · have hle : a ≤ ((⌈a⌉₊ : ℕ) : ℝ) := Nat.le_ceil a
    have hprod : 6 * (C : ℝ) ≤ ((⌈a⌉₊ : ℕ) : ℝ) * γ * (K : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hle (le_of_lt (mul_pos hγ0 hKr))
      rw [ha] at h
      rw [div_mul_cancel₀] at h
      · nlinarith [h]
      · positivity
    have hden : (0 : ℝ) < (C : ℝ) + ((⌈a⌉₊ : ℕ) : ℝ) * (K : ℝ) := by positivity
    rw [le_div_iff₀ hden]
    nlinarith [hprod, hCr, hγ0]
  · have hlt : ((⌈a⌉₊ : ℕ) : ℝ) < a + 1 := Nat.ceil_lt_add_one hapos.le
    have hprod : ((⌈a⌉₊ : ℕ) : ℝ) * γ * (K : ℝ) ≤ 6 * (C : ℝ) + γ * (K : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hlt.le (le_of_lt (mul_pos hγ0 hKr))
      rw [ha, add_mul, div_mul_cancel₀] at h
      · nlinarith [h]
      · positivity
    have hden : (0 : ℝ) < (C : ℝ) + ((⌈a⌉₊ : ℕ) : ℝ) * (K : ℝ) := by positivity
    rw [le_div_iff₀ hden]
    nlinarith [hprod, hCr, hγ0, hγ1, hKCr]

/-- **The input arm reaches Theorem 3.1's target.** If `0 < γ < 1/2`, `0 < δ ≤ 1`, the input
share is at least `1 - γ/6`, and the Claim-8.5 sampling parameter satisfies
`0 < samplingDelta ≤ γδ/2`, then
`share · (δ - samplingDelta/324) · (1 - samplingDelta/3) ≥ (1 - γ/3)² · δ`.

This is the input arm of the Claim-8.5 branch of `bundledPhysicalShortBaseRobustThreshold`; the
bound needs no assumption `δ ≤ γ/c` and loses no `spielmanRobustFactor`. -/
theorem baseInputArm_ge_expectedRobustness {share δ samplingDelta γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hshare : 1 - γ / 6 ≤ share)
    (hsampling0 : 0 < samplingDelta) (hsampling : samplingDelta ≤ γ * δ / 2) :
    (1 - γ / 3) ^ 2 * δ ≤ share * (δ - samplingDelta / 324) * (1 - samplingDelta / 3) := by
  have hshare0 : 0 < share := by linarith
  have hsd : samplingDelta ≤ γ * δ / 2 := hsampling
  have hlow : (1 - γ / 6) * (δ - γ * δ / 648) * (1 - γ * δ / 6) ≤
      share * (δ - samplingDelta / 324) * (1 - samplingDelta / 3) := by
    have h1 : δ - γ * δ / 648 ≤ δ - samplingDelta / 324 := by linarith
    have h2 : 1 - γ * δ / 6 ≤ 1 - samplingDelta / 3 := by linarith
    have h1pos : 0 < δ - γ * δ / 648 := by nlinarith
    have h2pos : 0 < 1 - γ * δ / 6 := by nlinarith
    have hstep : (1 - γ / 6) * (δ - γ * δ / 648) ≤ share * (δ - samplingDelta / 324) :=
      mul_le_mul hshare h1 h1pos.le hshare0.le
    exact mul_le_mul hstep h2 h2pos.le (by nlinarith)
  refine le_trans ?_ hlow
  nlinarith [sq_nonneg γ, sq_nonneg (γ * δ), mul_pos hγ0 hδ0,
    mul_nonneg (mul_nonneg hγ0.le hγ0.le) hδ0.le,
    mul_nonneg (mul_nonneg (mul_nonneg hγ0.le hγ0.le) hδ0.le) hδ0.le,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hγ0.le hγ0.le) hγ0.le) hδ0.le) hδ0.le]

/-- **The proof-side branches reach Theorem 3.1's target.** If the proof share is at least
`γ/12`, `factor, κ, c > 0`, `c · factor · κ ≥ 12` and `δ ≤ γ/c`, then
`factor · (share · κ) ≥ (1 - γ/3)² · δ`.

Every proof-side branch of `bundledPhysicalShortBaseRobustThreshold` has the shape
`factor · proofShare · κ` for a branch constant `κ > 0` independent of `γ` and `δ`, so it is at
least `factor · κ · γ / 12 ≥ δ`. Only one factor of `γ` is used, which the dummy-padded weighting
cannot afford. -/
theorem baseProofBranch_ge_expectedRobustness_of_delta_le
    {share δ γ factor κ c : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ)
    (hfactor : 0 < factor) (hκ : 0 < κ)
    (hshare : γ / 12 ≤ share)
    (hc0 : 0 < c) (hc : 12 ≤ c * factor * κ) (hδγ : δ ≤ γ / c) :
    (1 - γ / 3) ^ 2 * δ ≤ factor * (share * κ) := by
  have hδ : c * δ ≤ γ := by
    rw [le_div_iff₀ hc0] at hδγ
    linarith
  have h1 : 12 * δ ≤ c * factor * κ * δ := mul_le_mul_of_nonneg_right hc hδ0.le
  have h2 : c * δ * (factor * κ) ≤ γ * (factor * κ) :=
    mul_le_mul_of_nonneg_right hδ (mul_pos hfactor hκ).le
  have hkey : 12 * δ ≤ γ * (factor * κ) := by linarith
  have hγ12 : δ ≤ factor * ((γ / 12) * κ) := by linarith
  have hstep : factor * ((γ / 12) * κ) ≤ factor * (share * κ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hshare hκ.le) hfactor.le
  have hsq : (1 - γ / 3) ^ 2 ≤ 1 := by nlinarith
  have hsqδ : (1 - γ / 3) ^ 2 * δ ≤ δ := by
    have := mul_le_mul_of_nonneg_right hsq hδ0.le
    linarith
  linarith

/-- If the proof-side count `Cd` is at most `7 · Fr`, then for `0 ≤ target ≤ κ` a branch of the
shape `Fr · κ / Nd` is at least `Cd / Nd · (target / 7)`, the proof share times `target/7`. It is
applied with `Fr = |F|` and `Cd = baseProofCardDen h F = 6|F| + h ≤ 7|F|`. -/
theorem baseBranch_ge_proofShare_mul
    {Cd Nd Fr κ target : ℝ} (hNd : 0 < Nd) (hFr : 0 ≤ Fr)
    (hC7 : Cd ≤ 7 * Fr) (hκ : target ≤ κ) (htarget0 : 0 ≤ target) :
    Cd / Nd * (target / 7) ≤ Fr * κ / Nd := by
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hNd]
  nlinarith [mul_le_mul_of_nonneg_right hC7 htarget0, mul_le_mul_of_nonneg_left hκ hFr]

/-- The number of proof-side positions of the bundled base local view is `6|F| + h`, hence at
most `7|F|` whenever the number `h` of interpolation nodes does not exceed the field size. -/
theorem baseProofCardDen_le_seven (h : ℕ) (F : Type) [Field F] [Fintype F]
    (hh : h ≤ Fintype.card F) :
    baseProofCardDen h F ≤ 7 * (Fintype.card F : ℝ) := by
  have hAalg : Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) = 5 * Fintype.card F + h :=
    bundledPhysicalAlgebraicQuerySlot_card F h
  have hnat : Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F ≤
      7 * Fintype.card F := by omega
  have : ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F : ℕ) : ℝ) ≤
      ((7 * Fintype.card F : ℕ) : ℝ) := by exact_mod_cast hnat
  simpa using this

set_option maxHeartbeats 2000000 in
/-- **The threshold reaches Theorem 3.1's expected robustness.** Under the numeric side
conditions below, `bundledPhysicalShortBaseRobustThreshold rep K h bundleBits F ε samplingDelta δ`
is at least `(1 - γ/3)² · δ`. The hypotheses are: `h ≤ |F|`; `0 < γ < 1/2` and `0 < δ ≤ 1`; the
low-degree parameter `0 < ε ≤ 1/100`; the Claim-8.5 sampling parameter
`0 < samplingDelta ≤ γδ/2`; the two complementary shares, input share at least `1 - γ/6` and proof
share at least `γ/12` (both supplied by `exists_rep_baseShares`); and Theorem 3.1's own
`δ ≤ γ/c` for a constant `c > 0` with `c · spielmanRobustFactor bundleBits · (8ε/7) ≥ 12` and
`c · spielmanRobustFactor bundleBits / 28 ≥ 12`.

For the dummy-padded weighting the corresponding statement fails
(`bundledPhysicalShortWeightedRobustThresholdValidRep_forces_quadratic_delta`). -/
theorem bundledPhysicalShortBaseRobustThreshold_ge_expectedRobustness
    (rep K h bundleBits : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε samplingDelta δ γ c : ℝ}
    (hh : h ≤ Fintype.card F)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling : samplingDelta ≤ γ * δ / 2)
    (hinputShare : 1 - γ / 6 ≤
      ((rep * K : ℕ) : ℝ) / baseQueryCardDen rep K h F)
    (hproofShare : γ / 12 ≤ baseProofCardDen h F / baseQueryCardDen rep K h F)
    (hfactor : 0 < spielmanRobustFactor bundleBits)
    (hc0 : 0 < c)
    (hcAlg : 12 ≤ c * spielmanRobustFactor bundleBits * (8 * ε / 7))
    (hcArm : 12 ≤ c * spielmanRobustFactor bundleBits * (1 / 28))
    (hδγ : δ ≤ γ / c) :
    (1 - γ / 3) ^ 2 * δ ≤
      bundledPhysicalShortBaseRobustThreshold rep K h bundleBits F ε samplingDelta δ := by
  have hFr : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hNd : (0 : ℝ) < baseQueryCardDen rep K h F := by
    have hpos : 0 < Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F +
        rep * K := by
      have := Fintype.card_pos (α := F)
      omega
    exact_mod_cast hpos
  have hCd : (0 : ℝ) < baseProofCardDen h F := by
    have hpos : 0 < Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F := by
      have := Fintype.card_pos (α := F)
      omega
    exact_mod_cast hpos
  have hC7 := baseProofCardDen_le_seven h F hh
  set factor : ℝ := spielmanRobustFactor bundleBits with hfactorDef
  set S : ℝ := baseProofCardDen h F / baseQueryCardDen rep K h F with hSdef
  -- Every algebraic branch `factor · |F| · κ / N` with `κ ≥ 8ε` is at least the target.
  have halg : ∀ κ : ℝ, 8 * ε ≤ κ →
      (1 - γ / 3) ^ 2 * δ ≤ factor * ((Fintype.card F : ℝ) * κ / baseQueryCardDen rep K h F) := by
    intro κ hκ
    have hlow := baseBranch_ge_proofShare_mul (Cd := baseProofCardDen h F)
      (Nd := baseQueryCardDen rep K h F) (Fr := (Fintype.card F : ℝ)) (κ := κ)
      (target := 8 * ε) hNd hFr.le hC7 hκ (by positivity)
    have hmain := baseProofBranch_ge_expectedRobustness_of_delta_le
      (share := S) (δ := δ) (γ := γ) (factor := factor) (κ := 8 * ε / 7) (c := c)
      hγ0 hγ1 hδ0 hfactor (by positivity) hproofShare hc0 hcAlg hδγ
    refine hmain.trans ?_
    exact mul_le_mul_of_nonneg_left (by simpa [hSdef] using hlow) hfactor.le
  refine le_min (halg (8 * ε) le_rfl) (le_min (halg _ (by linarith))
    (le_min ?_ (le_min (halg _ (by linarith)) ?_)))
  · -- The zero-propagation branch, after cancelling the query-index cardinality.
    have hZ : (0 : ℝ) < (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) := by
      have : 0 < Fintype.card (zeroPropagationQueryIndex F h) := by
        rw [zeroPropagationQueryIndex_card]
        have := Fintype.card_pos (α := F)
        omega
      exact_mod_cast this
    have hpair : (Fintype.card (Fin 2 × F) : ℝ) = 2 * (Fintype.card F : ℝ) := by
      simp [Fintype.card_prod]
    have hcollapse :
        (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 *
            (((Fintype.card (Fin 2 × F) : ℝ) /
              (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) * ((1 - 19 * ε) / 2)) =
          (Fintype.card F : ℝ) * ((1 - 19 * ε) / 2) := by
      rw [hpair]
      field_simp
    rw [hcollapse]
    exact halg _ (by linarith)
  · -- The input branch: both arms are at least the target.
    have hsdHalf : (1 : ℝ) / 2 ≤ 1 - samplingDelta / 3 := by nlinarith
    have harm2 : (1 - γ / 3) ^ 2 * δ ≤
        ((rep * K : ℕ) : ℝ) / baseQueryCardDen rep K h F * (δ - samplingDelta / 324) *
          (1 - samplingDelta / 3) :=
      baseInputArm_ge_expectedRobustness hγ0 hγ1 hδ0 hδ1 hinputShare hsampling0 hsampling
    have harm1base : (1 - γ / 3) ^ 2 * δ ≤ factor * (S * (1 / 28)) :=
      baseProofBranch_ge_expectedRobustness_of_delta_le
        (share := S) (δ := δ) (γ := γ) (factor := factor) (κ := 1 / 28) (c := c)
        hγ0 hγ1 hδ0 hfactor (by norm_num) hproofShare hc0 hcArm hδγ
    have hcollapse : baseProofCardDen h F / baseQueryCardDen rep K h F *
          ((Fintype.card F : ℝ) / baseProofCardDen h F * (1 / 2 : ℝ)) =
        (Fintype.card F : ℝ) * (1 / 2 : ℝ) / baseQueryCardDen rep K h F := by
      field_simp
    have harm1half : factor * (S * (1 / 14)) ≤
        factor * (baseProofCardDen h F / baseQueryCardDen rep K h F *
          ((Fintype.card F : ℝ) / baseProofCardDen h F * (1 / 2 : ℝ))) := by
      rw [hcollapse]
      refine mul_le_mul_of_nonneg_left ?_ hfactor.le
      have hlow := baseBranch_ge_proofShare_mul (Cd := baseProofCardDen h F)
        (Nd := baseQueryCardDen rep K h F) (Fr := (Fintype.card F : ℝ)) (κ := (1 / 2 : ℝ))
        (target := (1 / 2 : ℝ)) hNd hFr.le hC7 le_rfl (by norm_num)
      rw [show ((1 : ℝ) / 2) / 7 = 1 / 14 by norm_num] at hlow
      simpa [hSdef] using hlow
    have harm1 : (1 - γ / 3) ^ 2 * δ ≤
        factor * (baseProofCardDen h F / baseQueryCardDen rep K h F *
          ((Fintype.card F : ℝ) / baseProofCardDen h F * (1 / 2 : ℝ))) *
          (1 - samplingDelta / 3) := by
      have hnn : 0 ≤ factor * (baseProofCardDen h F / baseQueryCardDen rep K h F *
          ((Fintype.card F : ℝ) / baseProofCardDen h F * (1 / 2 : ℝ))) := by
        rw [hcollapse]
        positivity
      have hhalf : factor * (baseProofCardDen h F / baseQueryCardDen rep K h F *
          ((Fintype.card F : ℝ) / baseProofCardDen h F * (1 / 2 : ℝ))) * (1 / 2 : ℝ) ≤
          factor * (baseProofCardDen h F / baseQueryCardDen rep K h F *
            ((Fintype.card F : ℝ) / baseProofCardDen h F * (1 / 2 : ℝ))) *
            (1 - samplingDelta / 3) :=
        mul_le_mul_of_nonneg_left hsdHalf hnn
      refine le_trans ?_ hhalf
      nlinarith [harm1base, harm1half]
    rcases le_total
        (factor * (baseProofCardDen h F / baseQueryCardDen rep K h F *
          ((Fintype.card F : ℝ) / baseProofCardDen h F * (1 / 2 : ℝ))))
        (((rep * K : ℕ) : ℝ) / baseQueryCardDen rep K h F * (δ - samplingDelta / 324)) with
      hle | hle
    · rw [min_eq_left hle]
      exact harm1
    · rw [min_eq_right hle]
      exact harm2

/-- The total count `baseQueryCardDen rep K h F` written as `C + rep·K` with
`C = Aalg + |F|`, the shape used in `exists_rep_baseShares`. -/
theorem baseQueryCardDen_eq (rep K h : ℕ) (F : Type) [Field F] [Fintype F] :
    baseQueryCardDen rep K h F =
      ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F : ℕ) : ℝ) +
        (rep : ℝ) * (K : ℝ) := by
  show ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F +
    rep * K : ℕ) : ℝ) = _
  push_cast
  ring

set_option maxHeartbeats 2000000 in
/-- **The threshold is reachable.** If `h ≤ |F|`, `0 < K ≤ |F|`, and `γ, δ, ε, samplingDelta, c`
satisfy the side conditions of `bundledPhysicalShortBaseRobustThreshold_ge_expectedRobustness`,
then there is a repetition count `rep > 0` with
`(1 - γ/3)² · δ ≤ bundledPhysicalShortBaseRobustThreshold rep K h bundleBits F ε samplingDelta δ`.
The proof chooses `rep` by `exists_rep_baseShares`.

For the dummy-padded weighting no such `rep` exists in general: there `δ` must be of order `γ²`,
and `exists_admissible_parameters_beyond_repWeighting` gives admissible `γ, δ` with
`δ ≤ γ/c` but `δ > γ²/25`. The conclusion is the `hthreshold` hypothesis of
`exists_uniformBundledPhysicalShort_baseBinaryPCPPVerifier` with `rho = (1 - γ/3)² · δ`. -/
theorem exists_rep_bundledPhysicalShortBaseRobustThreshold_ge_expectedRobustness
    (K h bundleBits : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε samplingDelta δ γ c : ℝ}
    (hh : h ≤ Fintype.card F) (hK : 0 < K) (hKF : K ≤ Fintype.card F)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling : samplingDelta ≤ γ * δ / 2)
    (hfactor : 0 < spielmanRobustFactor bundleBits)
    (hc0 : 0 < c)
    (hcAlg : 12 ≤ c * spielmanRobustFactor bundleBits * (8 * ε / 7))
    (hcArm : 12 ≤ c * spielmanRobustFactor bundleBits * (1 / 28))
    (hδγ : δ ≤ γ / c) :
    ∃ rep : ℕ, 0 < rep ∧
      (1 - γ / 3) ^ 2 * δ ≤
        bundledPhysicalShortBaseRobustThreshold rep K h bundleBits F ε samplingDelta δ := by
  have hC : 0 < Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F := by
    have := Fintype.card_pos (α := F)
    omega
  have hKC : K ≤ Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F := by
    omega
  obtain ⟨rep, hrep, hin, hpf⟩ := exists_rep_baseShares
    (C := Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F) (K := K)
    hC hK hKC hγ0 hγ1
  refine ⟨rep, hrep, ?_⟩
  have hcast : ((rep * K : ℕ) : ℝ) = (rep : ℝ) * (K : ℝ) := by push_cast; ring
  refine bundledPhysicalShortBaseRobustThreshold_ge_expectedRobustness rep K h bundleBits F
    hh hγ0 hγ1 hδ0 hδ1 hε0 hε hsampling0 hsampling ?_ ?_ hfactor hc0 hcAlg hcArm hδγ
  · rw [baseQueryCardDen_eq, hcast]
    exact hin
  · rw [baseQueryCardDen_eq]
    exact hpf

end

end
end PCP.BGHSV04
