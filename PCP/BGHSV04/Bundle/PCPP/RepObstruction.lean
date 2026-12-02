import PCP.BGHSV04.Bundle.PCPP.UniformRep

/-!
# The dummy-padded weighting forces `δ = O(γ²)`; the case `m = 1` of Theorem 3.1

This file proves two obstructions for the Main Construct (Theorem 3.1) of Ben-Sasson, Goldreich,
Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*.

**The dummy-padded weighting.**
`bundledPhysicalShortWeightedRobustThresholdValid_lt_expectedRobustness` shows that the
unrepeated bundled threshold is `O(δ · K / |F|)` and therefore never reaches Theorem 3.1's
expected robustness `(1 - γ/3)² · δ`. Repeating the input slot `rep` times removes
that cap: `exists_rep_bundledPhysicalShortWeightedRobustThresholdValidRep_inputArm_ge` shows that
the second arm of the input branch comes within any `ε` of its ideal value for `rep` large.

The first part of this file proves an obstruction that `rep` does not remove. `exactWeightedQuery`
gives every base query position both an `inputRepeat` block and a `proofRepeat` block, and fills
the block that does not match the position's oracle with unconstrained dummy reads. Writing

* `A := inputRepeat / (inputRepeat + proofRepeat)` for the repeat share, and
* `B := rep·K / (Aalg + |F| + rep·K)` for the base-slot share of the input oracle,

the constrained input mass of the local view is `A · B` and the constrained proof mass is
`(1 - A) · (1 - B)`: a product of two losses, because each oracle's queries are diluted both by
the repeat blocks and by the other oracle's base slots. Theorem 3.1 needs the input share to be
`1 - O(γ)`, which forces `A ≥ 1 - O(γ)` and `B ≥ 1 - O(γ)`, hence a proof share of only `O(γ²)`;
but the proof-side branches must still reach `(1 - γ/3)² · δ`, and Theorem 3.1 only supplies
`δ ≤ γ/c` for a universal constant `c`. One factor of `γ` is missing.

The weighting of the paper's Remark 7.3 repeats only each oracle's own queries, so the local view
has `|I|·inputRepeat + |P|·proofRepeat` positions with no dummies and the two shares sum to `1`.
That weighting is formalized in `PCP.BGHSV04.Binary.DummyFreeShare` and the modules
`PCP.BGHSV04.Bundle.DummyFree.*`; `PCP.BGHSV04.Bundle.DummyFree.Reachability` shows that it
reaches Theorem 3.1's target.

`bundledPhysicalShortWeightedRobustThresholdValidRep_forces_quadratic_delta` is the precise
statement of the obstruction, and `exists_admissible_parameters_beyond_repWeighting` shows that
for every universal constant `c` there are parameters admitted by Theorem 3.1 that violate it.

**The case `m = 1`.** The second part of this file concerns the case `m = 1` of Theorem 3.1, which
`PCP.BGHSV04.exists_mainConstruct` excludes by assuming `m ≥ 2`. The paper's proof of Theorem 3.1
does not cover `m = 1` (its step "`n^{1/m} ≥ m^{cm}/δ³` implies
`n^{1/m} ≥ 8000·(c_F m²)^{m-1}/δ³` for a suitably large `c`" is false at `m = 1` for every `c`),
and the paper's only use of Theorem 3.1 sets `m = (log n)^{1/t} ≥ 2`; see `PCP/BGHSV04/ERRATA.md`
E24. The theorems there show that the Claim-8.5 sampling argument used here cannot cover `m = 1`
by retuning its two numeric constants. The general-form lemmas among them
(`samplingParam_implies_cube_lower_general`, `samplingDelta_le_of_inputLower_general`,
`sizeBound_forced_of_sampling_general`) are not specific to `m = 1`: they are the arithmetic of the
Claim-8.5 sampling hypothesis `hparam` at free constants `(a, b)`, and
`PCP.BGHSV04.MainConstruct.Parameters` uses them for the parameter choice at `m ≥ 2`.
-/

namespace PCP.BGHSV04
section

open PCP

noncomputable section

/-! ### Extracting the two relevant branches of the five-way threshold -/

/-- The five-way `Rep` threshold is at most its low-degree branch. -/
theorem bundledPhysicalShortWeightedRobustThresholdValidRep_le_lowBranch
    (rep : ℕ)
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {K h bundleBits inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta : ℝ} :
    bundledPhysicalShortWeightedRobustThresholdValidRep rep (F := F)
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (K := K) (h := h) (bundleBits := bundleBits)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) ≤
      spielmanRobustFactor bundleBits *
        ((proofRepeat : ℝ) /
              ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F +
                rep * Fintype.card F : ℕ) : ℝ) /
              ((inputRepeat : ℝ) + (proofRepeat : ℝ)) *
            ((Fintype.card F : ℝ) * (8 * ε))) := by
  unfold bundledPhysicalShortWeightedRobustThresholdValidRep
  exact min_le_left _ _

/-- The five-way `Rep` threshold is at most its input branch. -/
theorem bundledPhysicalShortWeightedRobustThresholdValidRep_le_inputBranch
    (rep : ℕ)
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {K h bundleBits inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta : ℝ} :
    bundledPhysicalShortWeightedRobustThresholdValidRep rep (F := F)
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (K := K) (h := h) (bundleBits := bundleBits)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) ≤
      min
        (spielmanRobustFactor bundleBits *
          ((Fintype.card F : ℝ) /
            ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F +
              rep * K : ℕ) : ℝ) /
            ((inputRepeat : ℝ) + (proofRepeat : ℝ)) * ((proofRepeat : ℝ) / 2)))
        ((Fintype.card F : ℝ) /
            ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F +
              rep * K : ℕ) : ℝ) /
            ((inputRepeat : ℝ) + (proofRepeat : ℝ)) *
          ((inputRepeat : ℝ) * (((rep : ℝ) * (K : ℝ)) / (Fintype.card F : ℝ)) *
            (inputFarDelta - samplingDelta / 324))) *
        (1 - samplingDelta / 3) := by
  unfold bundledPhysicalShortWeightedRobustThresholdValidRep
  refine le_trans (min_le_right _ _) ?_
  refine le_trans (min_le_right _ _) ?_
  refine le_trans (min_le_right _ _) ?_
  exact min_le_right _ _

/-! ### The arithmetic of the two multiplicative losses -/

/-- A product of four factors, three of which are bounded by `1` (and one by `δ`), is at most
`A * δ`. -/
theorem repWeighting_prod_le_left
    {A B L S δ : ℝ} (hA0 : 0 ≤ A) (hB1 : B ≤ 1)
    (hL0 : 0 ≤ L) (hLδ : L ≤ δ) (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    A * B * L * S ≤ A * δ := by
  have p1 : 0 ≤ (1 - B) * (L * S) := mul_nonneg (by linarith) (mul_nonneg hL0 hS0)
  have p2 : 0 ≤ L * (1 - S) := mul_nonneg hL0 (by linarith)
  have h1 : B * L * S ≤ δ := by nlinarith [p1, p2]
  calc A * B * L * S = A * (B * L * S) := by ring
    _ ≤ A * δ := mul_le_mul_of_nonneg_left h1 hA0

/-- The same product is at most `B * δ`. -/
theorem repWeighting_prod_le_right
    {A B L S δ : ℝ} (hA1 : A ≤ 1) (hB0 : 0 ≤ B)
    (hL0 : 0 ≤ L) (hLδ : L ≤ δ) (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    A * B * L * S ≤ B * δ := by
  have p1 : 0 ≤ (1 - A) * (L * S) := mul_nonneg (by linarith) (mul_nonneg hL0 hS0)
  have p2 : 0 ≤ L * (1 - S) := mul_nonneg hL0 (by linarith)
  have h1 : A * L * S ≤ δ := by nlinarith [p1, p2]
  calc A * B * L * S = B * (A * L * S) := by ring
    _ ≤ B * δ := mul_le_mul_of_nonneg_left h1 hB0

/-- **The input share bounds the proof-side ratio.** If the input oracle occupies at least a `t`
fraction of the base slots (`t ≤ rK / (D + rK)`, with `D` the proof-side slot count), `D ≥ 6 * Fc`
and `rK ≤ rF`, then the proof-side ratio `Fc / (D + rF)` is at most `(1 - t) / (6 t)`. Making the
input share close to `1` thus makes each proof test a vanishing fraction of the local view. -/
theorem repWeighting_proofRatio_le
    {t Fc D rK rF : ℝ} (hFc : 0 < Fc) (hD : 6 * Fc ≤ D) (hrK : 0 < rK) (hrKF : rK ≤ rF)
    (ht0 : 0 < t) (ht1 : t < 1) (hB : t ≤ rK / (D + rK)) :
    Fc / (D + rF) ≤ (1 - t) / (6 * t) := by
  have hDpos : 0 < D := lt_of_lt_of_le (by linarith) hD
  have hsum : 0 < D + rK := by linarith
  have hmul : t * (D + rK) ≤ rK := by
    rw [le_div_iff₀ hsum] at hB
    linarith
  have hkey : 6 * t * Fc ≤ (1 - t) * rK := by nlinarith
  have hrFpos : 0 < rF := lt_of_lt_of_le hrK hrKF
  have hden : 0 < D + rF := by linarith
  rw [div_le_div_iff₀ hden (by positivity)]
  nlinarith

/-- **The final arithmetic step.** If `t ≤ A ≤ 1`, the proof-side ratio `cq` is at most
`(1 - t)/(6t)`, `fac ≤ 1`, `0 ≤ ε` with `8ε ≤ 1/4`, and the low-degree branch
`fac · ((1 - A) · cq · 8ε)` is at least `t · δ`, then `t · δ ≤ (1 - t)² / (24 t)`: the two
branches cannot both reach `t · δ` unless `δ` is quadratically small in `1 - t`. -/
theorem repWeighting_delta_le_of_branches
    {t δ A cq ε fac : ℝ} (ht0 : 0 < t)
    (hA : t ≤ A) (hA1 : A ≤ 1)
    (hcq : cq ≤ (1 - t) / (6 * t)) (hcq0 : 0 ≤ cq)
    (hfac1 : fac ≤ 1)
    (hε0 : 0 ≤ ε) (hε : 8 * ε ≤ 1 / 4)
    (hlow : t * δ ≤ fac * ((1 - A) * cq * (8 * ε))) :
    t * δ ≤ (1 - t) * (1 - t) / (24 * t) := by
  have hA0 : 0 ≤ 1 - A := by linarith
  have ht1 : 0 ≤ 1 - t := by linarith
  have hAt : 1 - A ≤ 1 - t := by linarith
  have h1 : fac * ((1 - A) * cq * (8 * ε)) ≤ (1 - A) * cq * (8 * ε) := by
    have hpos : 0 ≤ (1 - A) * cq * (8 * ε) := by positivity
    nlinarith [hpos]
  have q1 : 0 ≤ (A - t) * (cq * (8 * ε)) :=
    mul_nonneg (by linarith) (mul_nonneg hcq0 (by linarith))
  have h2a : (1 - A) * cq * (8 * ε) ≤ (1 - t) * cq * (8 * ε) := by nlinarith [q1]
  have q2 : 0 ≤ ((1 - t) * cq) * (1 / 4 - 8 * ε) :=
    mul_nonneg (mul_nonneg ht1 hcq0) (by linarith)
  have h2b : (1 - t) * cq * (8 * ε) ≤ (1 - t) * cq * (1 / 4) := by nlinarith [q2]
  have q3 : 0 ≤ ((1 - t) * (1 / 4)) * ((1 - t) / (6 * t) - cq) :=
    mul_nonneg (mul_nonneg ht1 (by norm_num)) (by linarith)
  have h3 : (1 - t) * cq * (1 / 4) ≤ (1 - t) * ((1 - t) / (6 * t)) * (1 / 4) := by nlinarith [q3]
  have h4 : (1 - t) * ((1 - t) / (6 * t)) * (1 / 4) = (1 - t) * (1 - t) / (24 * t) := by
    field_simp
    ring
  linarith

/-- With `t = (1 - γ/3)^2` and `γ < 1/2`, the bound of `repWeighting_delta_le_of_branches` reads
`δ ≤ γ² / 25`. -/
theorem repWeighting_quadratic_delta_arith
    {δ γ : ℝ} (hδ : 0 < δ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (h : (1 - γ / 3) ^ 2 * δ ≤
      (1 - (1 - γ / 3) ^ 2) * (1 - (1 - γ / 3) ^ 2) / (24 * (1 - γ / 3) ^ 2)) :
    δ ≤ γ ^ 2 / 25 := by
  have ht : (25 : ℝ) / 36 ≤ (1 - γ / 3) ^ 2 := by nlinarith
  have htpos : (0 : ℝ) < (1 - γ / 3) ^ 2 := by nlinarith
  have hgap : 1 - (1 - γ / 3) ^ 2 ≤ 2 * γ / 3 := by nlinarith
  have hgap0 : 0 ≤ 1 - (1 - γ / 3) ^ 2 := by nlinarith
  have hnum : (1 - (1 - γ / 3) ^ 2) * (1 - (1 - γ / 3) ^ 2) ≤ 4 * γ ^ 2 / 9 := by nlinarith
  have hden : (24 : ℝ) * (25 / 36) ≤ 24 * (1 - γ / 3) ^ 2 := by linarith
  have hfrac : (1 - (1 - γ / 3) ^ 2) * (1 - (1 - γ / 3) ^ 2) / (24 * (1 - γ / 3) ^ 2) ≤
      (4 * γ ^ 2 / 9) / (24 * (25 / 36)) := by
    apply div_le_div₀ (by positivity) hnum (by norm_num) hden
  have hbig : (1 - γ / 3) ^ 2 * δ ≤ (4 * γ ^ 2 / 9) / (24 * (25 / 36)) := le_trans h hfrac
  have hval : (4 * γ ^ 2 / 9) / (24 * (25 / 36)) = 2 * γ ^ 2 / 75 := by ring
  rw [hval] at hbig
  nlinarith

/-! ### The obstruction -/

set_option maxHeartbeats 1000000 in
/-- **The dummy-padded threshold reaches Theorem 3.1's expected robustness only when
`δ = O(γ²)`.**

Assume `0 < K ≤ |F|`, positive repeat counts, `0 ≤ ε` with `8ε ≤ 1/4`,
`0 < samplingDelta < inputFarDelta ≤ 1` and `0 < γ < 1/2`. If the five-way threshold
`bundledPhysicalShortWeightedRobustThresholdValidRep` is at least `(1 - γ/3)² · inputFarDelta`
(the value `exists_mainConstructExpectedRobust` would need for the `hthreshold` hypothesis of
`exists_uniformBundledPhysicalShort_weightedBinaryPCPPVerifierRep`), then
`inputFarDelta ≤ γ² / 25`, however `rep`, `inputRepeat`, `proofRepeat`, `ε`, `samplingDelta`,
`bundleBits`, `h` and the field are chosen.

The hypothesis `K ≤ |F|` always holds in the Main Construct: the field must contain the whole
assignment table, so `|F| ≥ 15 K`; and `8ε ≤ 1/4` is the hypothesis `hε` of the verifier
construction. The proof is the `A · B` versus `(1 - A) · (1 - B)` argument of the module docstring:
the input branch forces both the repeat share `A = inputRepeat / (inputRepeat + proofRepeat)` and
the base-slot share `B = rep·K / (Aalg + |F| + rep·K)` to be at least `(1 - γ/3)²`, so the
low-degree branch is at most `(1 - A) · (1 - t)/(6t) · 8ε` with `t = (1 - γ/3)²`, which is
`O(γ²)`. -/
theorem bundledPhysicalShortWeightedRobustThresholdValidRep_forces_quadratic_delta
    (rep : ℕ) (hrep : 0 < rep)
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {K h bundleBits inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta γ : ℝ}
    (hK : 0 < K) (hKF : K ≤ Fintype.card F)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (hε0 : 0 ≤ ε) (hε : 8 * ε ≤ 1 / 4)
    (hsd : 0 < samplingDelta) (hlt : samplingDelta < inputFarDelta)
    (hδ1 : inputFarDelta ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hthr : (1 - γ / 3) ^ 2 * inputFarDelta ≤
      bundledPhysicalShortWeightedRobustThresholdValidRep rep (F := F)
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (K := K) (h := h) (bundleBits := bundleBits)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)) :
    inputFarDelta ≤ γ ^ 2 / 25 := by
  classical
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := F)
  have hδ0 : (0 : ℝ) < inputFarDelta := lt_trans hsd hlt
  have hIn : (0 : ℝ) < (inputRepeat : ℝ) := by exact_mod_cast hInput
  have hPr : (0 : ℝ) < (proofRepeat : ℝ) := by exact_mod_cast hProof
  have hrepR : (0 : ℝ) < (rep : ℝ) := by exact_mod_cast hrep
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hKFR : (K : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hKF
  have hhR : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  have htot : (0 : ℝ) < (inputRepeat : ℝ) + (proofRepeat : ℝ) := by linarith
  -- the two position counts
  have hCA : ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F +
        rep * Fintype.card F : ℕ) : ℝ) =
      (6 * (Fintype.card F : ℝ) + (h : ℝ)) + (rep : ℝ) * (Fintype.card F : ℝ) := by
    rw [bundledPhysicalAlgebraicQuerySlot_card]
    push_cast
    ring
  have hCI : ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F +
        rep * K : ℕ) : ℝ) =
      (6 * (Fintype.card F : ℝ) + (h : ℝ)) + (rep : ℝ) * (K : ℝ) := by
    rw [bundledPhysicalAlgebraicQuerySlot_card]
    push_cast
    ring
  -- the input-branch and low-degree-branch bounds
  have hinput := le_trans hthr
    (bundledPhysicalShortWeightedRobustThresholdValidRep_le_inputBranch rep (F := F)
      (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (K := K) (h := h) (bundleBits := bundleBits)
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat))
  have hlowB := le_trans hthr
    (bundledPhysicalShortWeightedRobustThresholdValidRep_le_lowBranch rep (F := F)
      (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (K := K) (h := h) (bundleBits := bundleBits)
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat))
  rw [hCI] at hinput
  rw [hCA] at hlowB
  set Fc : ℝ := (Fintype.card F : ℝ) with hFcdef
  set D : ℝ := 6 * Fc + (h : ℝ) with hDdef
  set rK : ℝ := (rep : ℝ) * (K : ℝ) with hrKdef
  set rF : ℝ := (rep : ℝ) * Fc with hrFdef
  set t : ℝ := (1 - γ / 3) ^ 2 with htdef
  have ht0 : (0 : ℝ) < t := by rw [htdef]; nlinarith
  have ht1 : t < 1 := by rw [htdef]; nlinarith
  have hDpos : (0 : ℝ) < D := by rw [hDdef]; linarith
  have hrKpos : (0 : ℝ) < rK := by rw [hrKdef]; positivity
  have hrFpos : (0 : ℝ) < rF := by rw [hrFdef]; positivity
  have hCIpos : (0 : ℝ) < D + rK := by linarith
  have hCApos : (0 : ℝ) < D + rF := by linarith
  have harm : t * inputFarDelta ≤
      ((inputRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ))) * (rK / (D + rK)) *
        (inputFarDelta - samplingDelta / 324) * (1 - samplingDelta / 3) := by
    refine le_trans hinput ?_
    have hS0 : (0 : ℝ) ≤ 1 - samplingDelta / 3 := by linarith
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hS0) ?_
    have hid : Fc / (D + rK) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) *
          ((inputRepeat : ℝ) * (rK / Fc) * (inputFarDelta - samplingDelta / 324)) =
        ((inputRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ))) * (rK / (D + rK)) *
          (inputFarDelta - samplingDelta / 324) := by
      field_simp
    exact le_of_eq (by rw [hid])
  -- both shares are forced to be at least `t`
  have hA1 : (inputRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) ≤ 1 := by
    rw [div_le_one htot]; linarith
  have hA0 : (0 : ℝ) ≤ (inputRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) := by
    positivity
  have hB1 : rK / (D + rK) ≤ 1 := by
    rw [div_le_one hCIpos]; linarith
  have hB0 : (0 : ℝ) ≤ rK / (D + rK) := by positivity
  have hL0 : (0 : ℝ) ≤ inputFarDelta - samplingDelta / 324 := by linarith
  have hLδ : inputFarDelta - samplingDelta / 324 ≤ inputFarDelta := by linarith
  have hS0 : (0 : ℝ) ≤ 1 - samplingDelta / 3 := by linarith
  have hS1 : 1 - samplingDelta / 3 ≤ 1 := by linarith
  have hAge : t ≤ (inputRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) := by
    have := repWeighting_prod_le_left (A := (inputRepeat : ℝ) /
      ((inputRepeat : ℝ) + (proofRepeat : ℝ))) (B := rK / (D + rK))
      (L := inputFarDelta - samplingDelta / 324) (S := 1 - samplingDelta / 3)
      (δ := inputFarDelta) hA0 hB1 hL0 hLδ hS0 hS1
    have hprod : t * inputFarDelta ≤
        ((inputRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ))) * inputFarDelta :=
      le_trans harm this
    exact le_of_mul_le_mul_right (by linarith) hδ0
  have hBge : t ≤ rK / (D + rK) := by
    have := repWeighting_prod_le_right (A := (inputRepeat : ℝ) /
      ((inputRepeat : ℝ) + (proofRepeat : ℝ))) (B := rK / (D + rK))
      (L := inputFarDelta - samplingDelta / 324) (S := 1 - samplingDelta / 3)
      (δ := inputFarDelta) hA1 hB0 hL0 hLδ hS0 hS1
    have hprod : t * inputFarDelta ≤ (rK / (D + rK)) * inputFarDelta := le_trans harm this
    exact le_of_mul_le_mul_right (by linarith) hδ0
  -- hence the proof-side ratio is `O(γ)`
  have hcq : Fc / (D + rF) ≤ (1 - t) / (6 * t) :=
    repWeighting_proofRatio_le (Fc := Fc) (D := D) (rK := rK) (rF := rF)
      hFpos (by rw [hDdef]; linarith) hrKpos
      (by rw [hrKdef, hrFdef]; exact mul_le_mul_of_nonneg_left hKFR (le_of_lt hrepR))
      ht0 ht1 hBge
  -- and the low-degree branch is `O(γ²)`
  have hlow : t * inputFarDelta ≤
      spielmanRobustFactor bundleBits *
        ((1 - (inputRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ))) *
          (Fc / (D + rF)) * (8 * ε)) := by
    refine le_trans hlowB (le_of_eq ?_)
    have hid : (proofRepeat : ℝ) / (D + rF) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) *
          (Fc * (8 * ε)) =
        (1 - (inputRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ))) *
          (Fc / (D + rF)) * (8 * ε) := by
      field_simp
      ring
    rw [hid]
  have hend := repWeighting_delta_le_of_branches (t := t) (δ := inputFarDelta)
    (A := (inputRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)))
    (cq := Fc / (D + rF)) (ε := ε) (fac := spielmanRobustFactor bundleBits)
    ht0 hAge hA1 hcq (by positivity) spielmanRobustFactor_le_one hε0 hε hlow
  rw [htdef] at hend
  exact repWeighting_quadratic_delta_arith hδ0 hγ0 hγ1 hend

/-- For every universal constant `c > 0` there are parameters `(γ, δ)` admitted by Theorem 3.1
(`0 < γ < 1/2`, `0 < δ < 1/2`, `δ ≤ γ/c`) with `δ > γ²/25`, so they violate the conclusion of
`bundledPhysicalShortWeightedRobustThresholdValidRep_forces_quadratic_delta`.

The witnesses are `γ = 1/(4c)` and `δ = γ/c = 1/(4c²)`, for which `δ = 100 · (γ²/25)`. Together
with that theorem, this shows the dummy-padded construction cannot supply
`exists_mainConstructExpectedRobust` for any choice of the universal constant `c` and of the
remaining parameters. -/
theorem exists_admissible_parameters_beyond_repWeighting (c : ℕ) (hc : 0 < c) :
    ∃ γ δ : ℝ, 0 < γ ∧ γ < 1 / 2 ∧ 0 < δ ∧ δ < 1 / 2 ∧ δ ≤ γ / (c : ℝ) ∧
      γ ^ 2 / 25 < δ := by
  have hcR : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hcpos : (0 : ℝ) < (c : ℝ) := by linarith
  refine ⟨1 / (4 * (c : ℝ)), 1 / (4 * (c : ℝ) ^ 2), by positivity, ?_, by positivity, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · have hid : (1 : ℝ) / (4 * (c : ℝ)) / (c : ℝ) = 1 / (4 * (c : ℝ) ^ 2) := by
      field_simp
    rw [hid]
  · have hid : (1 / (4 * (c : ℝ))) ^ 2 / 25 = 1 / (400 * (c : ℝ) ^ 2) := by
      field_simp
      norm_num
    rw [hid, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((c : ℝ))]

/-! ### A second obstruction: the case `m = 1` of Theorem 3.1's size hypothesis

Everything from here to the end of the file concerns `m = 1`, which
`PCP.BGHSV04.exists_mainConstruct` excludes: it is stated for `m ≥ 2`, the range the paper's proof
of Theorem 3.1 covers (see the module docstring, `PCP/BGHSV04/ERRATA.md` E24, and the docstring of
`exists_mainConstruct`). The theorems below show that the Claim-8.5 sampling argument cannot cover
`m = 1` for any choice of its two numeric constants with `b ≥ 1`. The `_general` lemmas are also
used, as ordinary `hparam` arithmetic, by the parameter choice at `m ≥ 2` in
`PCP.BGHSV04.MainConstruct.Parameters`.

The obstruction above concerns the dummy-padded §8.3 weighting and does not affect the weighting
without dummies. The following one is independent of the weighting: it is a mismatch between the
constants of the Claim-8.5 sampling hypothesis `hparam` and Theorem 3.1's size hypothesis at
`m = 1`.

With deviation scale `a` and failure-budget denominator `b`, `hparam` reads
`a² · (1/|F| + λ) / (samplingDelta² · p) ≤ samplingDelta / b`, where
`p = Probability.eventProb (inputLocationEvent (commonTwoIndexInputPoint …)) = n / |F|` exactly
(`commonTwoIndex_inputLocationEvent_prob`). Clearing denominators gives
`a²b · (1 + λ|F|) ≤ samplingDelta³ · n`, so `samplingDelta³ · n ≥ a²b` for every admissible choice
of the field and of the direction sampler. The first lemmas below take the constants
`(a, b) = (8, 12)`, where `a²b = 768`; the verifier constructed in this component uses
`(a, b) = (648, 12)` (its `hparam` has numerator `419904 = 648²`).

The input branch of a robustness threshold of this shape is at most
`inputFarDelta - 2 · samplingDelta / a`, so reaching `(1 - γ/3)² · δ` forces
`samplingDelta ≤ aγδ/3`. Together: `(γδ)³ · n ≥ 27b/a`, which is `40.5` at `(a, b) = (8, 12)`.

Theorem 3.1's hypothesis `n^{1/m} ≥ m^{cm} / (γδ)³` gives `(γδ)³ · n ≥ m^{cm}` (using
`n ≥ n^{1/m}`), which is at least `2^{2c}` for `m ≥ 2` but exactly `1` at `m = 1`, since
`1^{c} = 1` for every `c`. `mainConstruct_sizeHypothesis_at_one_insufficient` exhibits admissible
parameters at `m = 1` with `(γδ)³ · n = 1 < 40`.

Two remarks on how this can and cannot be resolved.

* A trivial verifier does not resolve it. At `m = 1` the Main Construct's parameter list
  (randomness `(1 - 1/m)·log n + … = O(log log n + log(1/δ))`, decision complexity
  `n^{1/m}·poly(log n, 1/δ) = n·poly(…)`) might seem to be met by the deterministic verifier that
  reads the entire input oracle and evaluates the circuit. It is not: for an unsatisfiable circuit
  `x`, `IsFarFromLanguage (circuitValueLanguage n) x y δ` holds vacuously for every `y`, while
  `exists_mainConstructExpectedRobust` also demands that every local accepting set be nonempty;
  picking `y` whose (full-input) local view lies in that set gives
  `localDistToAccept = 0 < (1-γ/3)²δ`. The same argument rules out every deterministic verifier
  that queries only input positions. So the formal statement at `m = 1` is not trivially provable
  and would need a real construction.
* The paper's own Theorem 3.1 statement is degenerate at `m = 1`, since `m^{cm} = 1` there for
  every `c`; the paper only uses `m ≥ 2` (the proof of Theorem 3.3 sets `m = (log n)^{1/t} ≥ 2`).
  At `(a, b) = (8, 12)` the composite constant `768 = 8² · 12` would have to be reduced to at most
  `512/27 ≈ 18.96`, which means re-apportioning the `samplingDelta` budget that Claim 8.5 splits
  among its error terms. The section on the `γ → 1/2` regime below shows that no retuning with
  `b ≥ 1` is enough, which is why Theorem 3.1 is stated here for `m ≥ 2`.
-/

/-- The Claim-8.5 sampling hypothesis `hparam` at constants `(a, b) = (8, 12)` and the exact
input-location density `p = n / |F|` implies `768 ≤ samplingDelta³ · n`. -/
theorem samplingParam_implies_cube_lower
    {Fc lam sd nR : ℝ} (hFc : 0 < Fc) (hn : 0 < nR) (hlam : 0 ≤ lam) (hsd : 0 < sd)
    (hparam : 64 * (1 / Fc + lam) / (sd ^ 2 * (nR / Fc)) ≤ sd / 12) :
    768 ≤ sd ^ 3 * nR := by
  have hY : (0 : ℝ) < sd ^ 2 * (nR / Fc) := by positivity
  rw [div_le_div_iff₀ hY (by norm_num : (0:ℝ) < 12)] at hparam
  have key : (768 : ℝ) / Fc + 768 * lam ≤ sd ^ 3 * nR / Fc := by
    calc (768 : ℝ) / Fc + 768 * lam = 64 * (1 / Fc + lam) * 12 := by ring
      _ ≤ sd * (sd ^ 2 * (nR / Fc)) := hparam
      _ = sd ^ 3 * nR / Fc := by ring
  have h768 : (768 : ℝ) / Fc ≤ sd ^ 3 * nR / Fc := by
    have : (0 : ℝ) ≤ 768 * lam := by positivity
    linarith
  have hmul := mul_le_mul_of_nonneg_right h768 hFc.le
  rw [div_mul_cancel₀ _ (ne_of_gt hFc), div_mul_cancel₀ _ (ne_of_gt hFc)] at hmul
  exact hmul

/-- Reaching `(1 - γ/3)² · δ` through an input branch bounded by `δ - samplingDelta/4` forces
`samplingDelta ≤ 8γδ/3`. -/
theorem samplingDelta_le_of_inputLower
    {γ δ sd : ℝ} (hδ : 0 < δ)
    (h : (1 - γ / 3) ^ 2 * δ ≤ δ - sd / 4) :
    sd ≤ 8 * γ * δ / 3 := by
  nlinarith [sq_nonneg γ, mul_nonneg (sq_nonneg γ) hδ.le]

/-- **The two sampling constraints force `(γδ)³ · n ≥ 40`:** if `768 ≤ sd³ · n` and
`sd ≤ 8γδ/3` with `sd > 0`, then `40 ≤ (γδ)³ · n`. -/
theorem sizeBound_forced_of_sampling
    {γ δ sd nR : ℝ} (hsd : 0 < sd)
    (h1 : 768 ≤ sd ^ 3 * nR) (h2 : sd ≤ 8 * γ * δ / 3) :
    40 ≤ (γ * δ) ^ 3 * nR := by
  have hnR : 0 < nR := by nlinarith [pow_pos hsd 3]
  have hcube : sd ^ 3 ≤ (8 * γ * δ / 3) ^ 3 :=
    pow_le_pow_left₀ hsd.le h2 3
  have hexp : (8 * γ * δ / 3) ^ 3 = 512 * (γ * δ) ^ 3 / 27 := by ring
  rw [hexp] at hcube
  nlinarith [mul_le_mul_of_nonneg_right hcube hnR.le]

/-! ### Tradeoff between deviation scale and failure budget

Let `a` be the deviation scale in `ε := δ * eventProb A / a`, and let `b` be the failure-budget
denominator of the Claim-8.5 sampling argument. The parameterized sampling lemmas below give

`27 * b ≤ a * (γδ)³ * n`.

At `(a, b) = (8, 12)` this forces `(γδ)³ * n ≥ 40.5`, hence the bound `40` above. Compatibility
with the lower bound `(γδ)³ · n ≥ 1` that Theorem 3.1 supplies at `m = 1` requires `a ≥ 27*b`. The
factor `27 = 3³` comes from Theorem 3.1's `1 - γ/3` weighting of the input and proof parts, not
from the internal Claim 8.5 estimate.

Changing this ratio requires changing the sampling derivation in
`PCP.BGHSV04.Claim85.RepairDensity` and `PCP.BGHSV04.Claim85.SamplingAssembly`, together with the
completeness and distance arguments that use it. Equality `a = 27*b` leaves no slack in this
necessary condition. The derivation also discards the negative `a*γ²/18` term and replaces
`1 + λ|F|` by `1`, so the condition is necessary but not sufficient for the case `m = 1`. -/

/-- **General form of `samplingParam_implies_cube_lower`,** with the deviation scale `a` (in place
of the literal `8`, so `a ^ 2` in place of `64`) and the failure-budget denominator `b` (in place
of the literal `12`) left free. -/
theorem samplingParam_implies_cube_lower_general
    {Fc lam sd nR a b : ℝ} (hFc : 0 < Fc) (hn : 0 < nR) (hlam : 0 ≤ lam) (hsd : 0 < sd)
    (hb : 0 < b)
    (hparam : a ^ 2 * (1 / Fc + lam) / (sd ^ 2 * (nR / Fc)) ≤ sd / b) :
    a ^ 2 * b ≤ sd ^ 3 * nR := by
  have hY : (0 : ℝ) < sd ^ 2 * (nR / Fc) := by positivity
  rw [div_le_div_iff₀ hY hb] at hparam
  have key : a ^ 2 * b / Fc + a ^ 2 * b * lam ≤ sd ^ 3 * nR / Fc := by
    calc a ^ 2 * b / Fc + a ^ 2 * b * lam = a ^ 2 * (1 / Fc + lam) * b := by ring
      _ ≤ sd * (sd ^ 2 * (nR / Fc)) := hparam
      _ = sd ^ 3 * nR / Fc := by ring
  have hnn : (0 : ℝ) ≤ a ^ 2 * b * lam := by positivity
  have hquot : a ^ 2 * b / Fc ≤ sd ^ 3 * nR / Fc := by linarith
  have hmul := mul_le_mul_of_nonneg_right hquot hFc.le
  rw [div_mul_cancel₀ _ (ne_of_gt hFc), div_mul_cancel₀ _ (ne_of_gt hFc)] at hmul
  exact hmul

/-- **General form of `samplingDelta_le_of_inputLower`,** with the geometric slack coefficient
`2 / a` (in place of the literal `1/4 = 2/8`) left free. -/
theorem samplingDelta_le_of_inputLower_general
    {γ δ sd a : ℝ} (hδ : 0 < δ) (ha : 0 < a)
    (h : (1 - γ / 3) ^ 2 * δ ≤ δ - 2 * sd / a) :
    sd ≤ a * γ * δ / 3 := by
  have hane : a ≠ 0 := ne_of_gt ha
  have h' : a * ((1 - γ / 3) ^ 2 * δ) ≤ a * δ - 2 * sd := by
    have hstep := mul_le_mul_of_nonneg_left h ha.le
    rw [mul_sub, mul_div_cancel₀ _ hane] at hstep
    linarith [hstep]
  nlinarith [sq_nonneg γ, mul_nonneg (mul_nonneg ha.le (sq_nonneg γ)) hδ.le, h']

/-- **General form of `sizeBound_forced_of_sampling`.**  The two sampling constraints, at free
deviation scale `a` and failure-budget denominator `b`, force `(γδ)³ · n ≥ 27 * b / a`. -/
theorem sizeBound_forced_of_sampling_general
    {γ δ sd nR a b : ℝ} (hsd : 0 < sd) (ha : 0 < a) (hb : 0 < b)
    (h1 : a ^ 2 * b ≤ sd ^ 3 * nR) (h2 : sd ≤ a * γ * δ / 3) :
    27 * b ≤ a * (γ * δ) ^ 3 * nR := by
  have hnR : 0 < nR := by
    by_contra hcon
    push Not at hcon
    have hsdnr : sd ^ 3 * nR ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (pow_pos hsd 3).le hcon
    have habpos : (0 : ℝ) < a ^ 2 * b := by positivity
    linarith
  have hcube : sd ^ 3 ≤ (a * γ * δ / 3) ^ 3 := pow_le_pow_left₀ hsd.le h2 3
  have hexp : (a * γ * δ / 3) ^ 3 = a ^ 2 * (a * (γ * δ) ^ 3 / 27) := by ring
  rw [hexp] at hcube
  have hmul : sd ^ 3 * nR ≤ a ^ 2 * (a * (γ * δ) ^ 3 / 27) * nR :=
    mul_le_mul_of_nonneg_right hcube hnR.le
  have hfinal : a ^ 2 * b ≤ a ^ 2 * (a * (γ * δ) ^ 3 / 27 * nR) := by
    calc a ^ 2 * b ≤ sd ^ 3 * nR := h1
      _ ≤ a ^ 2 * (a * (γ * δ) ^ 3 / 27) * nR := hmul
      _ = a ^ 2 * (a * (γ * δ) ^ 3 / 27 * nR) := by ring
  have ha2 : (0 : ℝ) < a ^ 2 := by positivity
  have hle : b ≤ a * (γ * δ) ^ 3 / 27 * nR := le_of_mul_le_mul_left hfinal ha2
  have h27 : (0 : ℝ) < 27 := by norm_num
  calc 27 * b ≤ 27 * (a * (γ * δ) ^ 3 / 27 * nR) := mul_le_mul_of_nonneg_left hle h27.le
    _ = a * (γ * δ) ^ 3 * nR := by ring

/-- **At `m = 1`, Theorem 3.1's size hypothesis is strictly weaker than `(γδ)³ · n ≥ 40`.**

For every universal constant `c` there are `n`, `γ`, `δ` satisfying all of Theorem 3.1's
hypotheses at `m = 1` (`n^{1/1} ≥ 1^{c}/(γδ)³` and `δ ≤ γ/c`) with `(γδ)³ · n = 1 < 40`.  The
witnesses are `γ = 1/4`, `δ = 1/(4c)` and `n = 4096 c³`. -/
theorem mainConstruct_sizeHypothesis_at_one_insufficient (c : ℕ) (hc : 0 < c) :
    ∃ (n : ℕ) (γ δ : ℝ), 0 < n ∧ 0 < γ ∧ γ < 1 / 2 ∧ 0 < δ ∧ δ < 1 / 2 ∧
      Real.rpow (n : ℝ) (1 / ((1 : ℕ) : ℝ)) ≥
        Real.rpow ((1 : ℕ) : ℝ) ((c * 1 : ℕ) : ℝ) / (γ * δ) ^ 3 ∧
      δ ≤ γ / (c : ℝ) ∧ (γ * δ) ^ 3 * (n : ℝ) < 40 := by
  have hcR : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hcpos : (0 : ℝ) < (c : ℝ) := by linarith
  refine ⟨4096 * c ^ 3, 1 / 4, 1 / (4 * (c : ℝ)), by positivity, by norm_num, by norm_num,
    by positivity, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · have hprod : ((1 : ℝ) / 4 * (1 / (4 * (c : ℝ)))) ^ 3 = 1 / (4096 * (c : ℝ) ^ 3) := by
      field_simp
      norm_num
    have hn : ((4096 * c ^ 3 : ℕ) : ℝ) = 4096 * (c : ℝ) ^ 3 := by push_cast; ring
    have h1 : Real.rpow ((1 : ℕ) : ℝ) ((c * 1 : ℕ) : ℝ) = 1 := by simp
    have h2 : Real.rpow ((4096 * c ^ 3 : ℕ) : ℝ) (1 / ((1 : ℕ) : ℝ)) = 4096 * (c : ℝ) ^ 3 := by
      simp [hn]
    rw [ge_iff_le, h1, h2, hprod, one_div_one_div]
  · rw [div_div]
  · have hprod : ((1 : ℝ) / 4 * (1 / (4 * (c : ℝ)))) ^ 3 = 1 / (4096 * (c : ℝ) ^ 3) := by
      field_simp
      norm_num
    have hn : ((4096 * c ^ 3 : ℕ) : ℝ) = 4096 * (c : ℝ) ^ 3 := by push_cast; ring
    rw [hprod, hn, div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
    nlinarith [pow_pos hcpos 3]

/-! ### A further obstruction to retuning `(a, b)`: the regime `γ → 1/2`

`sizeBound_forced_of_sampling_general` shows that `(γδ)³ · n ≥ 27 · (b/a)` is necessary for
Claim 8.5's `hparam`, and it is the binding condition only if `samplingDelta` can be chosen as
large as `a·γ·δ/3`. But every use of Claim 8.5 also requires `samplingDelta < inputFarDelta`
(`hinput_lt`/`hdelta_lt`, e.g. in `commonTwoIndex_claim85_inputRepair` and
`claim85_canonical_line_repair_probability_ge_of_smallBias`), and `inputFarDelta` is Theorem 3.1's
own proximity parameter `δ`. When `a · γ / 3 ≥ 1` (i.e. `γ ≥ 3/a`, which covers most of the range
`0 < γ < 1/2` once `a > 12`), the bound `sd ≤ aγδ/3` exceeds `δ`, so the binding constraint is
`sd < δ` itself. In that regime `sd³ · n < δ³ · n` regardless of `a`.

The theorems below exhibit admissible parameters, with `(γδ)³ · n = 1` and `γ → 1/2`, at which
`δ³ · n` tends to the absolute constant `8` (independent of `a`, `b` and the universal constant
`c`). Covering them would force `a² · b ≤ 8`. Together with `a ≥ 27 · b` this gives `729b³ ≤ 8`,
hence `b ≤ (8/729)^{1/3} = 2/9`; it gives no upper bound on `a` independent of `b`. This rules out
every failure budget with `b ≥ 1`, including the choice `a = 648, b = 12` used by the verifier
constructed here (`mainConstruct_a648_infeasible_at_worstCase`); the two inequalities alone do not
exclude every positive pair `(a, b)`.

This is an infeasibility result for the construction's proof technique at `m = 1`; the paper's
proof of Theorem 3.1 does not cover `m = 1` either (`PCP/BGHSV04/ERRATA.md` E24), and
`PCP.BGHSV04.exists_mainConstruct` is stated for `m ≥ 2`. -/

/-- If `a² · b ≤ sd³ · n` (the consequence of `hparam` after dropping the factor
`1 + λ|F| ≥ 1`) and `0 < sd < inputFarDelta`, then `a² · b ≤ inputFarDelta³ · n`. -/
theorem aSquaredB_le_inputFarDeltaCubeN_of_samplingDelta_lt
    {a b sd inputFarDelta nR : ℝ} (hsd : 0 < sd) (hlt : sd < inputFarDelta) (hn : 0 < nR)
    (hparam : a ^ 2 * b ≤ sd ^ 3 * nR) :
    a ^ 2 * b ≤ inputFarDelta ^ 3 * nR := by
  have hsdpos : 0 ≤ sd := hsd.le
  have hcube : sd ^ 3 < inputFarDelta ^ 3 := by
    have h1 : sd * sd ≤ sd * inputFarDelta := mul_le_mul_of_nonneg_left hlt.le hsdpos
    have h2 : sd * inputFarDelta < inputFarDelta * inputFarDelta :=
      mul_lt_mul_of_pos_right hlt (lt_trans hsd hlt)
    have h3 : sd * sd * sd ≤ sd * sd * inputFarDelta :=
      mul_le_mul_of_nonneg_left hlt.le (mul_nonneg hsdpos hsdpos)
    have h4 : sd * sd * inputFarDelta < inputFarDelta * inputFarDelta * inputFarDelta := by
      have := mul_lt_mul_of_pos_right (lt_of_le_of_lt h1 h2) (lt_trans hsd hlt)
      nlinarith [this]
    nlinarith [h3, h4]
  nlinarith [mul_lt_mul_of_pos_right hcube hn, hparam]

/-- **The `γ → 1/2` witness family.** For `m ≥ 6`, the values `γ = (m-1)/(2m)` and
`δ = 2/(m-1)` satisfy `0 < γ < 1/2` and `0 < δ < 1/2`, and with `n = m³` they give
`(γδ)³ · n = 1` exactly, the boundary that Theorem 3.1's size hypothesis supplies at `m = 1`, while
`δ³ · n = 8 · (m / (m-1))³`, which tends to `8` as `m → ∞`.

Hence no instantiation of Claim 8.5 that needs `a² · b > 8` (in particular `a = 648, b = 12`,
with `a²b = 5038848`) handles every admissible `(γ, δ, n)`: for `m` large this witness makes
`inputFarDelta³ · n = δ³ · n` smaller than any fixed target above `8`. -/
theorem mainConstruct_worstCase_deltaCubeN_witness (m : ℕ) (hm : 6 ≤ m) :
    ∃ γ δ : ℝ, 0 < γ ∧ γ < 1 / 2 ∧ 0 < δ ∧ δ < 1 / 2 ∧
      (γ * δ) ^ 3 * ((m : ℝ) ^ 3) = 1 ∧
      δ ^ 3 * ((m : ℝ) ^ 3) = 8 * ((m : ℝ) / ((m : ℝ) - 1)) ^ 3 := by
  have hmR : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  refine ⟨((m : ℝ) - 1) / (2 * (m : ℝ)), 2 / ((m : ℝ) - 1), by positivity, ?_, by positivity, ?_,
    ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · rw [div_lt_div_iff₀ hm1 (by norm_num)]
    linarith
  · have hcancel : ((m : ℝ) - 1) / (2 * (m : ℝ)) * (2 / ((m : ℝ) - 1)) = 1 / (m : ℝ) := by
      field_simp
    rw [hcancel]
    field_simp
  · field_simp
    ring

/-- **The instantiation `a = 648, b = 12` of Claim 8.5 cannot handle Theorem 3.1's hypotheses at
`m = 1`.** There are `0 < γ < 1/2` and `0 < δ < 1/2` with `(γδ)³ · n = 1` and
`δ³ · n < 5038848 = 648² · 12` at `n = 6000000³`. Since `samplingDelta < δ` gives
`sd³ · n < δ³ · n`, the conclusion `a² · b ≤ sd³ · n` that `hparam` implies at `(a, b) = (648, 12)`
fails there (compare `aSquaredB_le_inputFarDeltaCubeN_of_samplingDelta_lt`). -/
theorem mainConstruct_a648_infeasible_at_worstCase :
    ∃ γ δ : ℝ, 0 < γ ∧ γ < 1 / 2 ∧ 0 < δ ∧ δ < 1 / 2 ∧
      (γ * δ) ^ 3 * ((6000000 : ℝ) ^ 3) = 1 ∧
      δ ^ 3 * ((6000000 : ℝ) ^ 3) < 5038848 := by
  obtain ⟨γ, δ, hγ0, hγ1, hδ0, hδ1, heq, hval⟩ :=
    mainConstruct_worstCase_deltaCubeN_witness 6000000 (by norm_num)
  refine ⟨γ, δ, hγ0, hγ1, hδ0, hδ1, ?_, ?_⟩
  · exact_mod_cast heq
  · rw [show ((6000000 : ℕ) : ℝ) = (6000000 : ℝ) from by norm_num] at hval
    rw [hval]
    norm_num

end

end
end PCP.BGHSV04
