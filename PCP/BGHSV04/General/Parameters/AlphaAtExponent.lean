import PCP.BGHSV04.General.Parameters.Alpha
import PCP.BGHSV04.General.Parameters.SamplingCondition
import PCP.BGHSV04.General.Parameters.EnlargedField

/-!
# Parameters derived from the low-degree constant `α`, at an arbitrary field exponent

`PCP.BGHSV04.General.Parameters.Alpha` verifies Claim 8.1's three hypotheses involving the
low-degree constant `α` (from the Ben-Sasson–Sudan–Vadhan–Wigderson (BSVW) low-degree test
analysis) and Claim 8.5's two sampling margins over the §6.2 field `blockMainConstructField m n` of
Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*. The general-dimensional
window verifier cannot use that field (`blockMainConstructField_generalWindow_rootZero_infeasible`),
so `exists_generalMainConstructExpectedRobust` uses
`blockWindowMainConstructField m n ε = blockExpField m n (blockWindowFieldExponent m ε)` instead.

The proofs of §3–§4 of `PCP.BGHSV04.General.Parameters.Alpha` use the field only through
`|F| = 2^{blockHeight m n + e}`, so this file restates them for an arbitrary extra exponent `e > 0`
(as `PCP.BGHSV04.General.Parameters.SamplingCondition` does for the size constant), together with
the bias bounds and the Alon–Goldreich–Håstad–Peralta (AGHP) direction family over
`blockExpField m n e`. At `e = blockFieldExponent m` the statements are those of
`PCP.BGHSV04.General.Parameters.Alpha`.
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-! ### 1. The field's `𝔽₂`-bit size -/

theorem blockExpField_bitSize_pos {e : ℕ} (he : 0 < e) (m n : ℕ) :
    (0 : ℝ) < ((blockHeight m n + e : ℕ) : ℝ) := by
  have hpos : 0 < blockHeight m n + e := by omega
  exact_mod_cast hpos

/-- `log₂|F| = blockHeight m n + e` exactly. -/
theorem blockExpField_fieldBitSize {e : ℕ} (he : 0 < e) (m n : ℕ) :
    fieldBitSize (blockExpField m n e) = ((blockHeight m n + e : ℕ) : ℝ) := by
  unfold fieldBitSize
  rw [blockExpField_card he]
  push_cast
  rw [Real.logb_pow]
  simp

/-! ### 2. Claim 8.1's ambient-dimension condition -/

/-- Exponent-generic form of `blockMainConstruct_bsvwDimension_of_le`. -/
theorem blockExpBsvw_dimension_of_le {m n e : ℕ} {α : ℝ} (he : 0 < e)
    (h : (m : ℝ) * ((blockHeight m n + e : ℕ) : ℝ) ≤
      α * (Fintype.card (blockExpField m n e) : ℝ)) :
    (m : ℝ) ≤ α * (Fintype.card (blockExpField m n e) : ℝ) /
      fieldBitSize (blockExpField m n e) := by
  rw [blockExpField_fieldBitSize he, le_div_iff₀ (blockExpField_bitSize_pos he m n)]
  linarith

/-- Exponent-generic form of `blockMainConstruct_bsvwDimension_of_height`: Claim 8.1's
ambient-dimension condition follows from the size condition
`blockBsvwHeightThreshold m α ≤ blockHeight m n + e`, which depends on `α`. -/
theorem blockExpBsvw_dimension_of_height {m n e : ℕ} {α : ℝ} (he : 0 < e) (hα : 0 < α)
    (hheight : blockBsvwHeightThreshold m α ≤ blockHeight m n + e) :
    (m : ℝ) ≤ α * (Fintype.card (blockExpField m n e) : ℝ) /
      fieldBitSize (blockExpField m n e) := by
  refine blockExpBsvw_dimension_of_le he ?_
  have hcard : (Fintype.card (blockExpField m n e) : ℝ) =
      ((2 ^ (blockHeight m n + e) : ℕ) : ℝ) := by
    rw [blockExpField_card he]
  rw [hcard]
  exact natMul_le_mul_two_pow hα hheight

/-! ### 3. The Claim 8.5 AGHP bias at an arbitrary exponent -/

/-- Exponent-generic form of `generalSamplingBias`. -/
def blockExpSamplingBias (m e : ℕ) (u : ℝ) : ℝ :=
  u ^ 3 / (8868372480 * (2 * ((2 ^ e : ℕ) : ℝ)) ^ m)

theorem blockExpSamplingBias_eq_generalSamplingBias (m : ℕ) (u : ℝ) :
    blockExpSamplingBias m (blockFieldExponent m) u = generalSamplingBias m u := rfl

theorem blockExpSamplingBias_pos {m e : ℕ} {u : ℝ} (hu : 0 < u) :
    0 < blockExpSamplingBias m e u := by
  unfold blockExpSamplingBias
  have hQ : (0 : ℝ) < ((2 ^ e : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos _
  positivity

/-- Exponent-generic form of `blockMainConstruct_samplingBias_le`. -/
theorem blockExpSamplingBias_le_samplingBudget {m n e : ℕ} (hm : 0 < m) (he : 0 < e) (hn : 0 < n)
    {u : ℝ} (hu : 0 < u) :
    blockExpSamplingBias m e u ≤
      (u / 2) ^ 3 * ((n : ℝ) / (Fintype.card (blockExpField m n e) : ℝ) ^ m) / 10077696 := by
  set Q : ℝ := ((2 ^ e : ℕ) : ℝ) with hQdef
  set H : ℝ := ((2 ^ blockHeight m n : ℕ) : ℝ) with hHdef
  have hQpos : (0 : ℝ) < Q := by rw [hQdef]; exact_mod_cast Nat.two_pow_pos _
  have hHpos : (0 : ℝ) < H := by rw [hHdef]; exact_mod_cast Nat.two_pow_pos _
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcard : (Fintype.card (blockExpField m n e) : ℝ) = Q * H := by
    rw [blockExpField_card he, hQdef, hHdef]
    push_cast
    rw [pow_add]
    ring
  have hblock := pow_blockHeight_pow_lt hm n
  have hblockR : H ^ m ≤ 2 ^ m * (110 * (n : ℝ)) := by
    have hcast : H ^ m ≤ ((2 : ℝ)) ^ m * (5 * (3 * (n : ℝ) + 19)) := by
      have := (Nat.cast_le (α := ℝ)).2 hblock.le
      rw [hHdef]
      push_cast at this ⊢
      linarith
    have hpow2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hstep : (5 : ℝ) * (3 * (n : ℝ) + 19) ≤ 110 * (n : ℝ) := by linarith
    calc H ^ m ≤ 2 ^ m * (5 * (3 * (n : ℝ) + 19)) := hcast
      _ ≤ 2 ^ m * (110 * (n : ℝ)) := mul_le_mul_of_nonneg_left hstep hpow2.le
  rw [hcard]
  exact generalSamplingBias_core (Q := Q) (H := H) (nR := (n : ℝ)) (u := u) (m := m)
    hQpos hHpos hu hblockR

/-- Exponent-generic form of `generalSamplingBias_le_proofParam`. -/
theorem blockExpSamplingBias_le_proofParam {m e : ℕ} {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    blockExpSamplingBias m e u ≤ (u / 2) / 864 := by
  have hQ : (1 : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hpow : (1 : ℝ) ≤ (2 * ((2 ^ e : ℕ) : ℝ)) ^ m := one_le_pow₀ (by linarith)
  have hden : (8868372480 : ℝ) ≤ 8868372480 * (2 * ((2 ^ e : ℕ) : ℝ)) ^ m := by nlinarith
  have hcube : u ^ 3 ≤ u := by nlinarith [mul_pos hu hu, sq_nonneg u]
  have hgoal : (u / 2) / 864 = u / 1728 := by ring
  unfold blockExpSamplingBias
  rw [hgoal, div_le_div_iff₀ (by linarith) (by norm_num : (0:ℝ) < 1728)]
  nlinarith

/-! ### 4. The smaller of the two bias constraints -/

/-- Exponent-generic form of `blockBsvwBias`: the smaller of the Claim 8.5 bias bound
`blockExpSamplingBias m e u` and Claim 8.1's `α/(m·log₂|F|)`. -/
def blockExpBsvwBias (m n e : ℕ) (α u : ℝ) : ℝ :=
  min (blockExpSamplingBias m e u) (α / ((m : ℝ) * ((blockHeight m n + e : ℕ) : ℝ)))

theorem blockExpBsvwBias_pos {m n e : ℕ} {α u : ℝ} (hm : 0 < m) (he : 0 < e) (hα : 0 < α)
    (hu : 0 < u) : 0 < blockExpBsvwBias m n e α u := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hbit := blockExpField_bitSize_pos he m n
  refine lt_min (blockExpSamplingBias_pos hu) ?_
  positivity

theorem blockExpBsvwBias_nonneg {m n e : ℕ} {α u : ℝ} (hm : 0 < m) (he : 0 < e) (hα : 0 < α)
    (hu : 0 < u) : 0 ≤ blockExpBsvwBias m n e α u :=
  (blockExpBsvwBias_pos hm he hα hu).le

theorem blockExpBsvwBias_le_samplingBias (m n e : ℕ) (α u : ℝ) :
    blockExpBsvwBias m n e α u ≤ blockExpSamplingBias m e u := min_le_left _ _

/-- Claim 8.1's bias condition holds at `λ = blockExpBsvwBias`. -/
theorem blockExpBsvwBias_le_claim81 {m n e : ℕ} (he : 0 < e) (α u : ℝ) :
    blockExpBsvwBias m n e α u ≤ α / ((m : ℝ) * fieldBitSize (blockExpField m n e)) := by
  rw [blockExpField_fieldBitSize he]
  exact min_le_right _ _

/-- Claim 8.5's sampling condition on the bias holds at `λ = blockExpBsvwBias`. -/
theorem blockExpBsvwBias_le_samplingBudget {m n e : ℕ} (hm : 0 < m) (he : 0 < e) (hn : 0 < n)
    {α u : ℝ} (hu : 0 < u) :
    blockExpBsvwBias m n e α u ≤
      (u / 2) ^ 3 * ((n : ℝ) / (Fintype.card (blockExpField m n e) : ℝ) ^ m) / 10077696 :=
  le_trans (blockExpBsvwBias_le_samplingBias m n e α u)
    (blockExpSamplingBias_le_samplingBudget hm he hn hu)

/-- Claim 8.5's proof-side bias condition `λ ≤ (u/2)/864` holds at `λ = blockExpBsvwBias`. -/
theorem blockExpBsvwBias_le_proofParam {m n e : ℕ} {α u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    blockExpBsvwBias m n e α u ≤ (u / 2) / 864 :=
  le_trans (blockExpBsvwBias_le_samplingBias m n e α u) (blockExpSamplingBias_le_proofParam hu hu1)

/-! ### 5. The two Claim 8.5 numeric side conditions -/

/-- Exponent-generic form of `blockMainConstruct_samplingParam`: the Sampling Lemma's parameter
condition (`hparam` of the window construction) at `samplingDelta = u/2`, for any bias
`lam ≤ (u/2)³ (n/|F|^m) / 10077696`. -/
theorem blockExpField_samplingParam {m n e : ℕ} (hm : 0 < m) (he : 0 < e) (hn : 0 < n)
    {u lam : ℝ} (hu : 0 < u)
    (hsize : (blockExpSizeConstant m e : ℝ) ≤ u ^ 3 * ((2 ^ blockHeight m n : ℕ) : ℝ))
    (hbias : lam ≤ (u / 2) ^ 3 *
      ((n : ℝ) / (Fintype.card (blockExpField m n e) : ℝ) ^ m) / 10077696) :
    419904 * (1 / (Fintype.card (blockExpField m n e) : ℝ) + lam) /
        ((u / 2) ^ 2 * ((n : ℝ) / (Fintype.card (blockExpField m n e) : ℝ) ^ m)) ≤
      (u / 2) / 12 := by
  have hFpos : (0 : ℝ) < (Fintype.card (blockExpField m n e) : ℝ) := by
    exact_mod_cast blockExpField_card_pos m n e
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmu : (0 : ℝ) < (n : ℝ) / (Fintype.card (blockExpField m n e) : ℝ) ^ m := by positivity
  have hpow := blockExpField_sampling_pow_le hm he hn hsize
  have hfield : 1 / (Fintype.card (blockExpField m n e) : ℝ) ≤
      (u / 2) ^ 3 * ((n : ℝ) / (Fintype.card (blockExpField m n e) : ℝ) ^ m) / 10077696 := by
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    subst hk
    have hk' : k + 1 - 1 = k := by omega
    rw [hk'] at hpow
    exact generalSampling_field_of_pow_le (k := k) hFpos hpow
  exact generalSamplingParam_of_bias_le hmu (by linarith) hbias hfield

/-- Exponent-generic form of `blockMainConstruct_proofParamField`. -/
theorem blockExpField_proofParamField {m n e : ℕ} (hm : 0 < m) (he : 0 < e) {u : ℝ}
    (hu : 0 < u) (hu1 : u ≤ 1)
    (hsize : (blockExpSizeConstant m e : ℝ) ≤ u ^ 3 * ((2 ^ blockHeight m n : ℕ) : ℝ)) :
    1 / (Fintype.card (blockExpField m n e) : ℝ) ≤ (u / 2) / 864 := by
  have hHpos : (0 : ℝ) < ((2 ^ blockHeight m n : ℕ) : ℝ) := by
    exact_mod_cast Nat.two_pow_pos _
  have hbase : (17736744960 : ℝ) ≤ (blockExpSizeConstant m e : ℝ) := by
    have hnat : 17736744960 ≤ blockExpSizeConstant m e := by
      unfold blockExpSizeConstant
      have h2 : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      have h1 : 1 ≤ (2 ^ e) ^ (m - 1) := Nat.one_le_pow _ _ (Nat.two_pow_pos _)
      calc 17736744960 = 8868372480 * 2 * 1 := by norm_num
        _ ≤ 8868372480 * 2 ^ m * (2 ^ e) ^ (m - 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h1
    exact_mod_cast hnat
  have hcube : u ^ 3 ≤ u := by nlinarith [mul_pos hu hu, sq_nonneg u]
  have hH : (17736744960 : ℝ) ≤ u * ((2 ^ blockHeight m n : ℕ) : ℝ) := by
    have h1 : u ^ 3 * ((2 ^ blockHeight m n : ℕ) : ℝ) ≤ u * ((2 ^ blockHeight m n : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hcube hHpos.le
    linarith
  have hcard : (Fintype.card (blockExpField m n e) : ℝ) =
      ((2 ^ e : ℕ) : ℝ) * ((2 ^ blockHeight m n : ℕ) : ℝ) := by
    rw [blockExpField_card he]
    push_cast
    rw [pow_add]
    ring
  have hQ : (1 : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hFbig : (1728 : ℝ) ≤ u * (Fintype.card (blockExpField m n e) : ℝ) := by
    rw [hcard]
    nlinarith
  have hFpos : (0 : ℝ) < (Fintype.card (blockExpField m n e) : ℝ) := by
    exact_mod_cast blockExpField_card_pos m n e
  have hgoal : (u / 2) / 864 = u / 1728 := by ring
  rw [hgoal, div_le_div_iff₀ hFpos (by norm_num : (0:ℝ) < 1728)]
  linarith

/-- The Sampling Lemma's parameter condition (`hparam` of the window construction) at
`λ = blockExpBsvwBias`. -/
theorem blockExpField_samplingParam_atBsvw {m n e : ℕ} (hm : 0 < m) (he : 0 < e) (hn : 0 < n)
    {α u : ℝ} (hu : 0 < u)
    (hsize : (blockExpSizeConstant m e : ℝ) ≤ u ^ 3 * ((2 ^ blockHeight m n : ℕ) : ℝ)) :
    419904 * (1 / (Fintype.card (blockExpField m n e) : ℝ) + blockExpBsvwBias m n e α u) /
        ((u / 2) ^ 2 * ((n : ℝ) / (Fintype.card (blockExpField m n e) : ℝ) ^ m)) ≤
      (u / 2) / 12 :=
  blockExpField_samplingParam hm he hn hu hsize
    (blockExpBsvwBias_le_samplingBudget hm he hn hu)

/-- The proof-side sampling condition (`hproof_param` of the window construction) at
`λ = blockExpBsvwBias`. -/
theorem blockExpField_proofParam_atBsvw {m n e : ℕ} (hm : 0 < m) (he : 0 < e) {α u : ℝ}
    (hu : 0 < u) (hu1 : u ≤ 1)
    (hsize : (blockExpSizeConstant m e : ℝ) ≤ u ^ 3 * ((2 ^ blockHeight m n : ℕ) : ℝ)) :
    (1 / (Fintype.card (blockExpField m n e) : ℝ) + blockExpBsvwBias m n e α u) *
        (1 / 4 : ℝ) / (1 / 12 : ℝ) ^ (2 : ℕ) ≤ (u / 2) / 12 :=
  generalProofParam_of_bias_le (blockExpBsvwBias_le_proofParam (m := m) (n := n) (e := e)
      (α := α) hu hu1)
    (blockExpField_proofParamField hm he hu hu1 hsize)

/-! ### 6. The AGHP direction family over `blockExpField m n e` -/

/-- The `𝔽₂`-bit length of the ambient space `F^m` over `blockExpField m n e`. -/
def blockExpBsvwFieldBits (m n e : ℕ) : ℕ := m * (blockHeight m n + e)

theorem blockExpBsvwFieldBits_cast (m n e : ℕ) :
    ((blockExpBsvwFieldBits m n e : ℕ) : ℝ) =
      (m : ℝ) * ((blockHeight m n + e : ℕ) : ℝ) := by
  unfold blockExpBsvwFieldBits
  push_cast
  ring

theorem blockExpBsvwFieldBits_pos {m e : ℕ} (hm : 0 < m) (he : 0 < e) (n : ℕ) :
    0 < blockExpBsvwFieldBits m n e := Nat.mul_pos hm (by omega)

/-- `|F^m| = 2^{blockExpBsvwFieldBits m n e}`. -/
theorem blockExpField_card_pi {e : ℕ} (he : 0 < e) (m n : ℕ) :
    ((Fintype.card (Fin m → blockExpField m n e) : ℕ) : ℝ) =
      (2 : ℝ) ^ blockExpBsvwFieldBits m n e := by
  unfold blockExpBsvwFieldBits
  rw [Fintype.card_fun, blockExpField_card he, Fintype.card_fin]
  push_cast
  rw [← pow_mul]
  ring_nf

/-- Exponent-generic form of `blockBsvwFieldBits_div_bias_le`. -/
theorem blockExpBsvwFieldBits_div_bias_le {m n e : ℕ} {α u : ℝ} (hm : 0 < m) (he : 0 < e)
    (hα : 0 < α) (hu : 0 < u) :
    ((blockExpBsvwFieldBits m n e : ℕ) : ℝ) / blockExpBsvwBias m n e α u ≤
      ((blockExpBsvwFieldBits m n e : ℕ) : ℝ) / blockExpSamplingBias m e u +
        ((blockExpBsvwFieldBits m n e : ℕ) : ℝ) ^ 2 / α := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hbit := blockExpField_bitSize_pos he m n
  have hNpos : (0 : ℝ) < ((blockExpBsvwFieldBits m n e : ℕ) : ℝ) := by
    rw [blockExpBsvwFieldBits_cast]
    positivity
  have hclaim81 : (0 : ℝ) < α / ((m : ℝ) * ((blockHeight m n + e : ℕ) : ℝ)) := by positivity
  have hstep := div_min_le_add (N := ((blockExpBsvwFieldBits m n e : ℕ) : ℝ))
    (a := blockExpSamplingBias m e u)
    (b := α / ((m : ℝ) * ((blockHeight m n + e : ℕ) : ℝ)))
    hNpos.le (blockExpSamplingBias_pos hu) hclaim81
  have hsecond : ((blockExpBsvwFieldBits m n e : ℕ) : ℝ) /
      (α / ((m : ℝ) * ((blockHeight m n + e : ℕ) : ℝ))) =
      ((blockExpBsvwFieldBits m n e : ℕ) : ℝ) ^ 2 / α := by
    rw [blockExpBsvwFieldBits_cast]
    field_simp
  rw [hsecond] at hstep
  exact hstep

/-- Exponent-generic form of `blockBsvwSeedRate`. -/
def blockExpBsvwSeedRate (m e : ℕ) (α u : ℝ) : ℝ :=
  1 / (1 / blockExpSamplingBias m e u + 1 / α)

theorem blockExpBsvwSeedRate_pos {m e : ℕ} {α u : ℝ} (hα : 0 < α) (hu : 0 < u) :
    0 < blockExpBsvwSeedRate m e α u := by
  have h := blockExpSamplingBias_pos (m := m) (e := e) hu
  unfold blockExpBsvwSeedRate
  positivity

theorem blockExpBsvwFieldBits_div_bias_le_sq {m n e : ℕ} {α u : ℝ} (hm : 0 < m) (he : 0 < e)
    (hα : 0 < α) (hu : 0 < u) (hN : (1 : ℝ) ≤ ((blockExpBsvwFieldBits m n e : ℕ) : ℝ)) :
    ((blockExpBsvwFieldBits m n e : ℕ) : ℝ) / blockExpBsvwBias m n e α u ≤
      ((blockExpBsvwFieldBits m n e : ℕ) : ℝ) ^ 2 / blockExpBsvwSeedRate m e α u := by
  have hg := blockExpSamplingBias_pos (m := m) (e := e) hu
  have hstep := blockExpBsvwFieldBits_div_bias_le (n := n) hm he hα hu
  have hlin : ((blockExpBsvwFieldBits m n e : ℕ) : ℝ) / blockExpSamplingBias m e u ≤
      ((blockExpBsvwFieldBits m n e : ℕ) : ℝ) ^ 2 / blockExpSamplingBias m e u := by
    apply div_le_div_of_nonneg_right ?_ hg.le
    nlinarith
  have hrw : ((blockExpBsvwFieldBits m n e : ℕ) : ℝ) ^ 2 / blockExpBsvwSeedRate m e α u =
      ((blockExpBsvwFieldBits m n e : ℕ) : ℝ) ^ 2 / blockExpSamplingBias m e u +
        ((blockExpBsvwFieldBits m n e : ℕ) : ℝ) ^ 2 / α := by
    unfold blockExpBsvwSeedRate
    field_simp
  rw [hrw]
  linarith

/-- The AGHP seed set fits in `F^m` over `blockExpField m n e`, past a bit-length threshold.
Exponent-generic form of `exists_threshold_blockBsvwSeedFits`. -/
theorem exists_threshold_blockExpBsvwSeedFits {m e : ℕ} {α u : ℝ} (hm : 0 < m) (he : 0 < e)
    (hα : 0 < α) (hu : 0 < u) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ blockExpBsvwFieldBits m n e →
      4 * (((blockExpBsvwFieldBits m n e : ℕ) : ℝ) / blockExpBsvwBias m n e α u + 1) ^ 2 <
        ((Fintype.card (Fin m → blockExpField m n e) : ℕ) : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := exists_threshold_aghpSeedFits (blockExpBsvwSeedRate m e α u)
    (blockExpBsvwSeedRate_pos hα hu)
  refine ⟨N₀, fun n hn => ?_⟩
  have hN1 : (1 : ℝ) ≤ ((blockExpBsvwFieldBits m n e : ℕ) : ℝ) := by
    exact_mod_cast blockExpBsvwFieldBits_pos hm he n
  have hbias := blockExpBsvwFieldBits_div_bias_le_sq (n := n) hm he hα hu hN1
  have hpos : (0 : ℝ) ≤ ((blockExpBsvwFieldBits m n e : ℕ) : ℝ) / blockExpBsvwBias m n e α u := by
    have := blockExpBsvwBias_pos (n := n) hm he hα hu
    positivity
  have hmono : 4 * (((blockExpBsvwFieldBits m n e : ℕ) : ℝ) / blockExpBsvwBias m n e α u + 1) ^ 2 ≤
      4 * (((blockExpBsvwFieldBits m n e : ℕ) : ℝ) ^ 2 / blockExpBsvwSeedRate m e α u + 1) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by linarith) (add_le_add_right hbias 1) 2
    linarith
  have hfits := hN₀ (blockExpBsvwFieldBits m n e) hn
  rw [blockExpField_card_pi he]
  linarith

/-- The AGHP direction family at the smaller bias, over `blockExpField (k + 1) n e`.

Exponent-generic form of `exists_blockBsvw_canonicalLineSampler`: it supplies the direction set `Y`,
the directions with their pivots, their nonvanishing (`hdirY`) and their small bias (`hsmall`),
which the window construction takes as hypotheses. -/
theorem exists_blockExpBsvw_canonicalLineSampler {k n e : ℕ} {α u : ℝ} (he : 0 < e) (hα : 0 < α)
    (hu : 0 < u)
    (hfits :
      4 * (((blockExpBsvwFieldBits (k + 1) n e : ℕ) : ℝ) /
          blockExpBsvwBias (k + 1) n e α u + 1) ^ 2 <
        ((Fintype.card (Fin (k + 1) → blockExpField (k + 1) n e) : ℕ) : ℝ)) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y)
        (direction : Y → (Fin (k + 1) → blockExpField (k + 1) n e))
        (pivot : Y → Fin (k + 1)),
      (∀ y : Y, direction y ≠ 0) ∧
      (∀ y : Y, direction y (pivot y) ≠ 0) ∧
      PCP.BGHSV04.finiteFieldSmallBias (F := blockExpField (k + 1) n e) direction
        (blockExpBsvwBias (k + 1) n e α u) ∧
      ((Fintype.card Y : ℕ) : ℝ) <
        4 * (((blockExpBsvwFieldBits (k + 1) n e : ℕ) : ℝ) /
          blockExpBsvwBias (k + 1) n e α u + 1) ^ 2 := by
  have hfin : (k + 1) * Module.finrank (ZMod 2) (blockExpField (k + 1) n e) =
      blockExpBsvwFieldBits (k + 1) n e := by
    rw [blockExpField_finrank he]
    rfl
  have hN : 0 < (k + 1) * Module.finrank (ZMod 2) (blockExpField (k + 1) n e) := by
    rw [hfin]
    exact blockExpBsvwFieldBits_pos (by omega) he n
  have hlambda : 0 < blockExpBsvwBias (k + 1) n e α u :=
    blockExpBsvwBias_pos (by omega) he hα hu
  have hlarge :
      4 * ((((k + 1) * Module.finrank (ZMod 2) (blockExpField (k + 1) n e) : ℕ) : ℝ) /
        blockExpBsvwBias (k + 1) n e α u + 1) ^ 2 <
        (Fintype.card (Fin (k + 1) → blockExpField (k + 1) n e) : ℕ) := by
    rw [hfin]
    exact hfits
  have hres := exists_generalDimension_canonicalLineSampler
    (F := blockExpField (k + 1) n e) (n := k)
    (lambda := blockExpBsvwBias (k + 1) n e α u) hN hlambda hlarge
  rw [hfin] at hres
  exact hres

/-- The hypothesis `hcardY` of the window construction: if the direction set has fewer than
`4·(N/λ + 1)²` elements and that bound is less than `|F^{k+1}|`, then `|Y| ≤ |F|^{k+1}`. -/
theorem blockExpBsvw_cardY_le {k n e : ℕ} {Y : Type} [Fintype Y] {α u : ℝ}
    (hcard : ((Fintype.card Y : ℕ) : ℝ) <
      4 * (((blockExpBsvwFieldBits (k + 1) n e : ℕ) : ℝ) /
        blockExpBsvwBias (k + 1) n e α u + 1) ^ 2)
    (hfits :
      4 * (((blockExpBsvwFieldBits (k + 1) n e : ℕ) : ℝ) /
          blockExpBsvwBias (k + 1) n e α u + 1) ^ 2 <
        ((Fintype.card (Fin (k + 1) → blockExpField (k + 1) n e) : ℕ) : ℝ)) :
    (Fintype.card Y : ℝ) ≤ (Fintype.card (blockExpField (k + 1) n e) : ℝ) ^ (k + 1) := by
  have hpi : ((Fintype.card (Fin (k + 1) → blockExpField (k + 1) n e) : ℕ) : ℝ) =
      (Fintype.card (blockExpField (k + 1) n e) : ℝ) ^ (k + 1) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  rw [← hpi]
  linarith

end

end
end PCP.BGHSV04
