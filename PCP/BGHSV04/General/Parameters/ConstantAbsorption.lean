import PCP.BGHSV04.Bundle.DummyFree.Reachability
import PCP.BGHSV04.General.Zero.QueryCarrier

/-!
# Absorbing the general-`m` constant losses

The base robustness threshold of the Main Construct (Theorem 3.1 of Ben-Sasson–Goldreich–Harsha–
Sudan–Vadhan, *Robust PCPs of Proximity*) changes in three places when the ambient dimension is a
general `m` rather than `1`.  This file defines the general-`m` threshold
`bundledPhysicalGeneralBaseRobustThreshold` and shows that the three losses are absorbed into the
universal constant `c`.

**1. The Low-Degree term uses the proved BSVW constant** (Ben-Sasson–Sudan–Vadhan–Wigderson).  At
ambient dimension one a canonical line *is* the whole domain, so
`lowDegreeDimensionOne_avg_distance_ge_of_univariate_farness` converts `8ε`-farness into `8ε`
expected line distance exactly.  At general `m`, the BSVW correction schedule proved in this
library needs `2^32 εLD`-farness to obtain line distance `2εLD`.  Lemma 8.8 supplies `8ε`-farness,
so the compatible choice is `εLD = ε / 2^29`, and the Low-Degree term of the threshold carries
`ε / 2^28`.  `bundledPhysicalGeneralBaseRobustThreshold_ge_expectedRobustness` absorbs this fixed
loss into `c`.

**2. The Claim 8.5 sampling condition no longer uses `λ|F| ≤ 2`.**  At `m = 1` the direction
family is *all* nonzero scalars, whose bias is exactly `1/(|F| - 1)`, so `λ|F| ≤ 2`
(`nonzeroBias_mul_card_le`) and `mainConstruct_cubeBound` can absorb `1 + λ|F|` into the cubic size
bound.  At general `m` the direction family is the AGHP (Alon–Goldreich–Håstad–Peralta) set of
`exists_generalDimension_canonicalLineSampler`, whose bias is `λ ≈ m·log₂|F|/|S_λ|`.  This is of
constant order, not `O(1/|F|)`, because Lemma B.1 keeps `|S_λ| = poly(m, log|F|, 1/λ)` and hence
the randomness at `(1-1/m)·log n + O(m log m)`.  The condition used instead bounds `λ` and `1/|F|`
separately, each by `δ³·μ/10077696`, where `μ = K/|F|^m` is the global input-location density.
`generalSamplingParam_of_bias_le` is that form; it gives the `hparam` hypothesis of
`eventProb_proximityInputSlot_natCard_lt_le_of_smallBias` at general `m`.

**3. The base local view reads one more line.**  `baseProofCardDen` and `baseQueryCardDen`
(`PCP.BGHSV04.Bundle.DummyFree.Threshold`) count the `m = 1` algebraic query slots
`bundledPhysicalAlgebraicQuerySlot F h`, of which there are `5|F| + h`.  The general-`m` verifier
`bundledPhysicalGeneralVerifier` reads `bundledPhysicalGeneralQuerySlot F h`, of size `6|F| + h`
(`bundledPhysicalGeneralQueryCount_eq`): the Zero-Propagation test reads two lines, `L` and
`S^{-1}(L)`, because at `m ≥ 2` the two steps of Equation (7) are evaluated at different points.
Every share in the threshold is therefore taken against the larger denominator
`baseGeneralQueryCardDen`, and the proof-side count bound `≤ 7|F|` becomes `≤ 8|F|`.  With the
`m = 1` denominator the threshold would exceed the robustness the general-`m` verifier has.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The number of proof-side positions in the general-`m` bundled base local view: the
general-`m` algebraic query slots (`6|F| + h`) plus the Proximity Test's line, i.e. `7|F| + h`.
Compare `baseProofCardDen h F = 6|F| + h`. -/
abbrev baseGeneralProofCardDen (h : ℕ) (F : Type) [Field F] [Fintype F] : ℝ :=
  ((bundledPhysicalGeneralQueryCount F h + Fintype.card F : ℕ) : ℝ)

/-- The whole general-`m` bundled base local view: the proof side plus the `rep`-fold repeated
Proximity input slot. -/
abbrev baseGeneralQueryCardDen (rep K h : ℕ) (F : Type) [Field F] [Fintype F] : ℝ :=
  ((bundledPhysicalGeneralQueryCount F h + Fintype.card F + rep * K : ℕ) : ℝ)

/-- The general-`m` proof-side position count is `7|F| + h`, hence at most `8|F|` whenever the
interpolation-node count `h` does not exceed the field size.  The `m = 1` analogue is
`baseProofCardDen_le_seven`. -/
theorem baseGeneralProofCardDen_le_eight (h : ℕ) (F : Type) [Field F] [Fintype F]
    (hh : h ≤ Fintype.card F) :
    baseGeneralProofCardDen h F ≤ 8 * (Fintype.card F : ℝ) := by
  have hcount : bundledPhysicalGeneralQueryCount F h = 6 * Fintype.card F + h :=
    bundledPhysicalGeneralQueryCount_eq F h
  have hnat : bundledPhysicalGeneralQueryCount F h + Fintype.card F ≤ 8 * Fintype.card F := by
    omega
  have hcast : ((bundledPhysicalGeneralQueryCount F h + Fintype.card F : ℕ) : ℝ) ≤
      ((8 * Fintype.card F : ℕ) : ℝ) := by exact_mod_cast hnat
  simpa using hcast

/-- `baseBranch_ge_proofShare_mul` with the proof-side ratio `A` a parameter instead of the
`m = 1` constant `7`.  A term of shape `factor · (|F| · κ) / N` dominates
`proofShare · (target/A)` for any `target ≤ κ`, whenever the proof-side position count is at most
`A · |F|`.  The general-`m` count needs `A = 8`. -/
theorem baseBranch_ge_proofShare_mul_of_card
    {Cd Nd Fr κ target A : ℝ} (hNd : 0 < Nd) (hFr : 0 ≤ Fr) (hA : 0 < A)
    (hC : Cd ≤ A * Fr) (hκ : target ≤ κ) (htarget0 : 0 ≤ target) :
    Cd / Nd * (target / A) ≤ Fr * κ / Nd := by
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hNd]
  have h1 : Cd * target ≤ A * Fr * target := mul_le_mul_of_nonneg_right hC htarget0
  have h2 : Cd * (target / A) ≤ Fr * target := by
    rw [mul_div_assoc', div_le_iff₀ hA]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hκ hFr]

/-- **The general-`m` dummy-free five-way robustness threshold.**

Two differences from `bundledPhysicalShortBaseRobustThreshold`:

* the Low-Degree term uses `ε / 2^28`, obtained by applying the proved Claim 8.1 at
  `εLD = ε / 2^29` to Lemma 8.8's `8ε` farness premise; and
* every share is taken against the general-`m` local view `baseGeneralQueryCardDen`
  (`7|F| + h + rep·K`), not the `m = 1` one (`6|F| + h + rep·K`). -/
def bundledPhysicalGeneralBaseRobustThreshold (rep K h bundleBits : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (ε samplingDelta inputFarDelta : ℝ) : ℝ :=
  min
    (spielmanRobustFactor bundleBits *
      (((Fintype.card F : ℝ) * (ε / 2 ^ 28)) / baseGeneralQueryCardDen rep K h F))
    (min
      (spielmanRobustFactor bundleBits *
        (((Fintype.card F : ℝ) * (1 - 9 * ε)) / baseGeneralQueryCardDen rep K h F))
      (min
        (spielmanRobustFactor bundleBits *
          (((Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 *
            (((Fintype.card (Fin 2 × F) : ℝ) /
              (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
                ((1 - 19 * ε) / 2))) / baseGeneralQueryCardDen rep K h F))
        (min
          (spielmanRobustFactor bundleBits *
            (((Fintype.card F : ℝ) * ((1 - 41 * ε) / 5)) /
              baseGeneralQueryCardDen rep K h F))
          (min
            (spielmanRobustFactor bundleBits *
              (baseGeneralProofCardDen h F / baseGeneralQueryCardDen rep K h F *
                ((Fintype.card F : ℝ) / baseGeneralProofCardDen h F * (1 / 2 : ℝ))))
            (((rep * K : ℕ) : ℝ) / baseGeneralQueryCardDen rep K h F *
              (inputFarDelta - samplingDelta / 324)) *
            (1 - samplingDelta / 3)))))

/-- Replacing the head of a nested `min` by a smaller value is the same as taking the `min` with
that value. -/
theorem min_le_head_min {A B R : ℝ} (h : A ≤ B) : min A (min B R) = min A R := by
  rw [← min_assoc, min_eq_left h]

set_option maxHeartbeats 800000 in
/-- **The general-`m` dummy-free threshold reaches Theorem 3.1's expected robustness:**
`(1 - γ/3)²·δ ≤ bundledPhysicalGeneralBaseRobustThreshold rep K h bundleBits F ε samplingDelta δ`
under the input-share and proof-share hypotheses and the constant conditions.

Both general-`m` losses are absorbed into the universal constant `c`: the Low-Degree term
`ε / 2^28` of the proved BSVW schedule, and the extra Zero-Propagation line (`7|F| → 8|F|` in the
proof-side count).  The algebraic side condition is correspondingly
`12 ≤ c · spielmanRobustFactor · ((ε / 2^28) / 8)`; the other side condition remains
`12 ≤ c · spielmanRobustFactor · (1 / 32)`. -/
theorem bundledPhysicalGeneralBaseRobustThreshold_ge_expectedRobustness
    (rep K h bundleBits : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε samplingDelta δ γ c : ℝ}
    (hh : h ≤ Fintype.card F)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling : samplingDelta ≤ γ * δ / 2)
    (hinputShare : 1 - γ / 6 ≤
      ((rep * K : ℕ) : ℝ) / baseGeneralQueryCardDen rep K h F)
    (hproofShare : γ / 12 ≤ baseGeneralProofCardDen h F / baseGeneralQueryCardDen rep K h F)
    (hfactor : 0 < spielmanRobustFactor bundleBits)
    (hc0 : 0 < c)
    (hcAlg : 12 ≤ c * spielmanRobustFactor bundleBits * ((ε / 2 ^ 28) / 8))
    (hcArm : 12 ≤ c * spielmanRobustFactor bundleBits * (1 / 32))
    (hδγ : δ ≤ γ / c) :
    (1 - γ / 3) ^ 2 * δ ≤
      bundledPhysicalGeneralBaseRobustThreshold rep K h bundleBits F ε samplingDelta δ := by
  have hFr : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hNd : (0 : ℝ) < baseGeneralQueryCardDen rep K h F := by
    have hpos : 0 < bundledPhysicalGeneralQueryCount F h + Fintype.card F + rep * K := by
      have := Fintype.card_pos (α := F)
      omega
    exact_mod_cast hpos
  have hCd : (0 : ℝ) < baseGeneralProofCardDen h F := by
    have hpos : 0 < bundledPhysicalGeneralQueryCount F h + Fintype.card F := by
      have := Fintype.card_pos (α := F)
      omega
    exact_mod_cast hpos
  have hC8 := baseGeneralProofCardDen_le_eight h F hh
  set factor : ℝ := spielmanRobustFactor bundleBits with hfactorDef
  set S : ℝ := baseGeneralProofCardDen h F / baseGeneralQueryCardDen rep K h F with hSdef
  -- The four algebraic terms, and the first part of the input term.
  have halg : ∀ κ : ℝ, ε / 2 ^ 28 ≤ κ →
      (1 - γ / 3) ^ 2 * δ ≤
        factor * ((Fintype.card F : ℝ) * κ / baseGeneralQueryCardDen rep K h F) := by
    intro κ hκ
    have hlow := baseBranch_ge_proofShare_mul_of_card (Cd := baseGeneralProofCardDen h F)
      (Nd := baseGeneralQueryCardDen rep K h F) (Fr := (Fintype.card F : ℝ)) (κ := κ)
      (target := ε / 2 ^ 28) (A := (8 : ℝ)) hNd hFr.le (by norm_num) hC8 hκ
      (by positivity)
    have hmain := baseProofBranch_ge_expectedRobustness_of_delta_le
      (share := S) (δ := δ) (γ := γ) (factor := factor)
      (κ := (ε / 2 ^ 28) / 8) (c := c)
      hγ0 hγ1 hδ0 hfactor (by positivity) hproofShare hc0 hcAlg hδγ
    refine hmain.trans ?_
    exact mul_le_mul_of_nonneg_left (by simpa [hSdef] using hlow) hfactor.le
  refine le_min (halg (ε / 2 ^ 28) le_rfl) (le_min (halg _ (by linarith))
    (le_min ?_ (le_min (halg _ (by linarith)) ?_)))
  · -- the Zero-Propagation term, after cancelling the query-index cardinality
    have hZ : (0 : ℝ) < (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) := by
      have hpos : 0 < Fintype.card (zeroPropagationQueryIndex F h) := by
        rw [zeroPropagationQueryIndex_card]
        have := Fintype.card_pos (α := F)
        omega
      exact_mod_cast hpos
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
  · -- the input term: both parts are at least the target
    have hsdHalf : (1 : ℝ) / 2 ≤ 1 - samplingDelta / 3 := by nlinarith
    have harm2 : (1 - γ / 3) ^ 2 * δ ≤
        ((rep * K : ℕ) : ℝ) / baseGeneralQueryCardDen rep K h F * (δ - samplingDelta / 324) *
          (1 - samplingDelta / 3) :=
      baseInputArm_ge_expectedRobustness hγ0 hγ1 hδ0 hδ1 hinputShare hsampling0 hsampling
    have harm1base : (1 - γ / 3) ^ 2 * δ ≤ factor * (S * (1 / 32)) :=
      baseProofBranch_ge_expectedRobustness_of_delta_le
        (share := S) (δ := δ) (γ := γ) (factor := factor) (κ := 1 / 32) (c := c)
        hγ0 hγ1 hδ0 hfactor (by norm_num) hproofShare hc0 hcArm hδγ
    have hcollapse : baseGeneralProofCardDen h F / baseGeneralQueryCardDen rep K h F *
          ((Fintype.card F : ℝ) / baseGeneralProofCardDen h F * (1 / 2 : ℝ)) =
        (Fintype.card F : ℝ) * (1 / 2 : ℝ) / baseGeneralQueryCardDen rep K h F := by
      field_simp
    have harm1half : factor * (S * (1 / 16)) ≤
        factor * (baseGeneralProofCardDen h F / baseGeneralQueryCardDen rep K h F *
          ((Fintype.card F : ℝ) / baseGeneralProofCardDen h F * (1 / 2 : ℝ))) := by
      rw [hcollapse]
      refine mul_le_mul_of_nonneg_left ?_ hfactor.le
      have hlow := baseBranch_ge_proofShare_mul_of_card (Cd := baseGeneralProofCardDen h F)
        (Nd := baseGeneralQueryCardDen rep K h F) (Fr := (Fintype.card F : ℝ))
        (κ := (1 / 2 : ℝ)) (target := (1 / 2 : ℝ)) (A := (8 : ℝ)) hNd hFr.le (by norm_num)
        hC8 le_rfl (by norm_num)
      rw [show ((1 : ℝ) / 2) / 8 = 1 / 16 by norm_num] at hlow
      simpa [hSdef] using hlow
    have harm1 : (1 - γ / 3) ^ 2 * δ ≤
        factor * (baseGeneralProofCardDen h F / baseGeneralQueryCardDen rep K h F *
          ((Fintype.card F : ℝ) / baseGeneralProofCardDen h F * (1 / 2 : ℝ))) *
          (1 - samplingDelta / 3) := by
      have hnn : 0 ≤ factor * (baseGeneralProofCardDen h F / baseGeneralQueryCardDen rep K h F *
          ((Fintype.card F : ℝ) / baseGeneralProofCardDen h F * (1 / 2 : ℝ))) := by
        rw [hcollapse]
        positivity
      have hhalf : factor * (baseGeneralProofCardDen h F / baseGeneralQueryCardDen rep K h F *
          ((Fintype.card F : ℝ) / baseGeneralProofCardDen h F * (1 / 2 : ℝ))) * (1 / 2 : ℝ) ≤
          factor * (baseGeneralProofCardDen h F / baseGeneralQueryCardDen rep K h F *
            ((Fintype.card F : ℝ) / baseGeneralProofCardDen h F * (1 / 2 : ℝ))) *
            (1 - samplingDelta / 3) :=
        mul_le_mul_of_nonneg_left hsdHalf hnn
      refine le_trans ?_ hhalf
      nlinarith [harm1base, harm1half]
    rcases le_total
        (factor * (baseGeneralProofCardDen h F / baseGeneralQueryCardDen rep K h F *
          ((Fintype.card F : ℝ) / baseGeneralProofCardDen h F * (1 / 2 : ℝ))))
        (((rep * K : ℕ) : ℝ) / baseGeneralQueryCardDen rep K h F *
          (δ - samplingDelta / 324)) with hle | hle
    · rw [min_eq_left hle]
      exact harm1
    · rw [min_eq_right hle]
      exact harm2

/-- **The general-`m` dummy-free threshold is reachable.**

If `0 < K ≤ 7|F| + h` and the constants are admissible, there is a base-slot repetition count
`rep > 0` at which the general-`m` five-way threshold is at least Theorem 3.1's expected robustness
`(1 - γ/3)² · δ`.  The proof picks `rep` by `exists_rep_baseShares`.  The `m = 1` analogue is
`exists_rep_bundledPhysicalShortBaseRobustThreshold_ge_expectedRobustness`. -/
theorem exists_rep_bundledPhysicalGeneralBaseRobustThreshold_ge_expectedRobustness
    (K h bundleBits : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε samplingDelta δ γ c : ℝ}
    (hh : h ≤ Fintype.card F) (hK : 0 < K)
    (hKC : K ≤ bundledPhysicalGeneralQueryCount F h + Fintype.card F)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling : samplingDelta ≤ γ * δ / 2)
    (hfactor : 0 < spielmanRobustFactor bundleBits)
    (hc0 : 0 < c)
    (hcAlg : 12 ≤ c * spielmanRobustFactor bundleBits * ((ε / 2 ^ 28) / 8))
    (hcArm : 12 ≤ c * spielmanRobustFactor bundleBits * (1 / 32))
    (hδγ : δ ≤ γ / c) :
    ∃ rep : ℕ, 0 < rep ∧
      (1 - γ / 3) ^ 2 * δ ≤
        bundledPhysicalGeneralBaseRobustThreshold rep K h bundleBits F ε samplingDelta δ := by
  have hC : 0 < bundledPhysicalGeneralQueryCount F h + Fintype.card F := by
    have := Fintype.card_pos (α := F)
    omega
  obtain ⟨rep, hrep, hinput, hproof⟩ :=
    exists_rep_baseShares (C := bundledPhysicalGeneralQueryCount F h + Fintype.card F)
      (K := K) hC hK hKC hγ0 hγ1
  have hcast : baseGeneralQueryCardDen rep K h F =
      ((bundledPhysicalGeneralQueryCount F h + Fintype.card F : ℕ) : ℝ) +
        (rep : ℝ) * (K : ℝ) := by
    show ((bundledPhysicalGeneralQueryCount F h + Fintype.card F + rep * K : ℕ) : ℝ) = _
    push_cast
    ring
  refine ⟨rep, hrep, bundledPhysicalGeneralBaseRobustThreshold_ge_expectedRobustness rep K h
    bundleBits F hh hγ0 hγ1 hδ0 hδ1 hε0 hε hsampling0 hsampling ?_ ?_ hfactor hc0 hcAlg hcArm
    hδγ⟩
  · rw [hcast]
    have hrw : ((rep * K : ℕ) : ℝ) = (rep : ℝ) * (K : ℝ) := by push_cast; ring
    rw [hrw]
    exact hinput
  · rw [hcast]
    exact hproof

/-- **The general-`m` Claim 8.5 sampling condition.**  If `λ` and `1/|F|` are both at most
`sd³·μ/10077696`, then `419904 · (1/|F| + λ) / (sd² · μ) ≤ sd / 12`; here `μ` is the global
input-location density `K/|F|^m`.

At `m = 1`, `mainConstruct_samplingParam` derives this from a cubic size bound in which the bias
enters only through `1 + λ|F|`, and `mainConstruct_cubeBound` uses `λ|F| ≤ 2`, which holds because
the direction family there is all of `F ∖ {0}`.  At general `m` the AGHP bias is of constant order
and no such bound is available.  The constant is `2 · 419904 · 12 = 10077696`. -/
theorem generalSamplingParam_of_bias_le {Fc lam sd mu : ℝ}
    (hmu : 0 < mu) (hsd : 0 < sd)
    (hbias : lam ≤ sd ^ 3 * mu / 10077696)
    (hfield : 1 / Fc ≤ sd ^ 3 * mu / 10077696) :
    419904 * (1 / Fc + lam) / (sd ^ 2 * mu) ≤ sd / 12 := by
  have hY : (0 : ℝ) < sd ^ 2 * mu := by positivity
  rw [div_le_div_iff₀ hY (by norm_num : (0:ℝ) < 12)]
  have hsum : 1 / Fc + lam ≤ sd ^ 3 * mu / 5038848 := by linarith
  have hstep : 419904 * (1 / Fc + lam) * 12 ≤ 419904 * (sd ^ 3 * mu / 5038848) * 12 := by
    nlinarith
  have hrw : 419904 * (sd ^ 3 * mu / 5038848) * 12 = sd * (sd ^ 2 * mu) := by ring
  linarith [hstep, hrw.le, hrw.ge]

/-- The general-`m` form of the proof-side Claim 8.5 condition `hproof_param`: if `λ` and `1/|F|`
are both at most `sd / 864`, then `(1/|F| + λ) · (1/4) / (1/12)² ≤ sd / 12`.  The `m = 1` proof
bounds `1/|F| + λ ≤ 3/|F|` using the scalar family's `λ = 1/(|F| - 1)`; at general `m` both terms
are bounded separately. -/
theorem generalProofParam_of_bias_le {Fc lam sd : ℝ}
    (hbias : lam ≤ sd / 864) (hfield : 1 / Fc ≤ sd / 864) :
    (1 / Fc + lam) * (1 / 4 : ℝ) / (1 / 12 : ℝ) ^ (2 : ℕ) ≤ sd / 12 := by
  have hrw : (1 / Fc + lam) * (1 / 4 : ℝ) / (1 / 12 : ℝ) ^ (2 : ℕ) = 36 * (1 / Fc + lam) := by
    norm_num
    ring
  rw [hrw]
  linarith

end

end
end PCP.BGHSV04
