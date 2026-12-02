import UniqueGames.KMS.BiasedLongCode.PBiasedFriedgutRounding
import Boolean.PBiased.ExtendedJunta
import Mathlib.Tactic

/-!
# KMS: choice of a common bias and of the good vertices

In the soundness analysis of Appendix B of Khot–Minzer–Safra (KMS), *On Independent Sets, 2-to-2
Games and Grassmann Graphs*, every vertex `x` of the game carries a monotone family `F x` of
`p`-biased weight at least `ε/2`. This file proves the selection that precedes the constraint
argument (Claim B.7 and the following averaging and Friedgut steps): there is one bias
`q ∈ (p, p + δ)` and a set `X'` of at least half the vertices on which every `F x` has average
sensitivity at most `2/δ` at bias `q`, together with, for each `x ∈ X'`, a junta `J` of size at
most `k` with a nonempty `3/4`-threshold family and a small extended junta. The bias, the set
`X'` and the juntas are part of the conclusion. The second theorem bounds `k` by
`uniformFriedgutK δ ε`, which does not depend on `q`, when `1/4 ≤ p` and `p + δ ≤ 1 - 1/√2`.
-/

open scoped BigOperators
open BigOperators Finset

namespace UniqueGames.KMS
namespace OuterSelection

open PBiasedFriedgutRounding
open Boolean.PBiasedHypercontractivity
open Boolean.PBiasedLowDegreeInfluence
open FriedgutRounding
open Boolean.RussoMargulis

noncomputable section

/-- The base `C(q)` of the junta-size bound `k ≤ ⌈C(q)^(40/(δε))⌉ + 2` obtained from Friedgut's
theorem at bias `q`. -/
def friedgutBase (q : ℝ) : ℝ :=
  ((max 1 ((8 * q * (1 - q)) ^ (2 : ℕ))) * Real.exp 3) *
    ((pBiasedHypercontractiveEta q 4)⁻¹ ^
      (4 * (8 * q * (1 - q) + 1)))

/-- An upper bound for `friedgutBase q` valid for every `q ∈ [1/4, 1/2]`
(`friedgutBase_le_uniformFriedgutBase`). -/
def uniformFriedgutBase : ℝ :=
  (4 * Real.exp 3) * (16 ^ (12 : ℝ))

/-- The junta-size parameter `⌈uniformFriedgutBase^(40/(δε))⌉ + 2`, which does not depend on the
bias `q`. -/
def uniformFriedgutK (δ ε : ℝ) : ℕ :=
  Nat.ceil (uniformFriedgutBase ^ (40 / (δ * ε))) + 2

/-- The bound `⌈k + 2 · 2^(10k)/δ⌉` on the size of an extended junta, at
`k = uniformFriedgutK δ ε`. -/
def uniformBLCListSize (δ ε : ℝ) : ℕ :=
  Nat.ceil ((uniformFriedgutK δ ε : ℝ) +
    2 * (2 : ℝ) ^ (10 * uniformFriedgutK δ ε) / δ)

lemma uniformBLCListSize_le_two_pow_of_le
    {δ ε : ℝ} {ell : ℕ}
    (hell : uniformBLCListSize δ ε ≤ ell) :
    uniformBLCListSize δ ε ≤ 2 ^ ell := by
  calc
    uniformBLCListSize δ ε ≤ 2 ^ uniformBLCListSize δ ε :=
      (Nat.lt_pow_self (by norm_num)).le
    _ ≤ 2 ^ ell := pow_le_pow_right' (a := 2) (by norm_num) hell

lemma friedgutBase_le_uniformFriedgutBase
    {q : ℝ} (hq0 : (1 : ℝ) / 4 ≤ q)
    (hq1 : q ≤ (1 : ℝ) / 2) :
    friedgutBase q ≤ uniformFriedgutBase := by
  have hq_nonneg : 0 ≤ q := by linarith
  have hq_one : 0 ≤ 1 - q := by linarith
  have hprod_lower : (1 : ℝ) / 8 ≤ q * (1 - q) := by
    have hq_half : (1 : ℝ) / 2 ≤ 1 - q := by linarith
    calc
      (1 : ℝ) / 8 = ((1 : ℝ) / 4) * (1 / 2) := by ring
      _ ≤ q * (1 - q) :=
        mul_le_mul hq0 hq_half (by norm_num) hq_nonneg
  have hprod_upper : q * (1 - q) ≤ (1 : ℝ) / 4 := by
    nlinarith [sq_nonneg (q - (1 : ℝ) / 2)]
  have h8prod_nonneg : 0 ≤ 8 * q * (1 - q) := by positivity
  have h8prod_upper : 8 * q * (1 - q) ≤ (2 : ℝ) := by
    nlinarith [hprod_upper]
  have h8prod_sq : (8 * q * (1 - q)) ^ (2 : ℕ) ≤ (4 : ℝ) := by
    have hfactor : 0 ≤ (8 * q * (1 - q)) * (2 - 8 * q * (1 - q)) :=
      mul_nonneg h8prod_nonneg (sub_nonneg.mpr h8prod_upper)
    nlinarith
  have hmax : max 1 ((8 * q * (1 - q)) ^ (2 : ℕ)) ≤ (4 : ℝ) :=
    max_le (by norm_num) h8prod_sq
  have heta0 : 0 < pBiasedHypercontractiveEta q 4 :=
    pBiasedHypercontractiveEta_four_pos q (by linarith) (by linarith)
  have heta1 : pBiasedHypercontractiveEta q 4 ≤ 1 :=
    pBiasedHypercontractiveEta_four_le_one q (by linarith) (by linarith)
  have hsqrt_prod : (1 : ℝ) / 4 ≤ Real.sqrt (q * (1 - q)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [hprod_lower]
  have hsqrt_three : Real.sqrt (3 : ℝ) ≤ 2 := by
    have hsqrt_three_sq : (Real.sqrt (3 : ℝ)) ^ 2 = 3 :=
      Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg (3 : ℝ)]
  have heta_lower : (1 : ℝ) / 16 ≤ pBiasedHypercontractiveEta q 4 := by
    have hbound :
        (1 : ℝ) / 16 ≤ Real.sqrt (q * (1 - q)) / (2 * Real.sqrt 3) := by
      apply (le_div_iff₀ (by positivity)).2
      nlinarith [hsqrt_prod, hsqrt_three]
    unfold pBiasedHypercontractiveEta
    convert hbound using 1 ; norm_num
  have hinv_upper : (pBiasedHypercontractiveEta q 4)⁻¹ ≤ (16 : ℝ) := by
    apply (inv_le_iff_one_le_mul₀ heta0).2
    nlinarith [heta_lower]
  have hexponent_nonneg : 0 ≤ (4 : ℝ) * (8 * q * (1 - q) + 1) := by
    nlinarith [h8prod_nonneg]
  have hexponent_upper : (4 : ℝ) * (8 * q * (1 - q) + 1) ≤ 12 := by
    nlinarith [h8prod_upper]
  have hpower :
      (pBiasedHypercontractiveEta q 4)⁻¹ ^
          (4 * (8 * q * (1 - q) + 1)) ≤
        (16 : ℝ) ^ (12 : ℝ) := by
    calc
      (pBiasedHypercontractiveEta q 4)⁻¹ ^
          (4 * (8 * q * (1 - q) + 1)) ≤
          (16 : ℝ) ^ (4 * (8 * q * (1 - q) + 1)) := by
        exact Real.rpow_le_rpow (inv_nonneg.mpr heta0.le) hinv_upper
          hexponent_nonneg
      _ ≤ (16 : ℝ) ^ (12 : ℝ) := by
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent_upper
  dsimp [friedgutBase, uniformFriedgutBase]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right hmax (by positivity)) hpower
    (by positivity) (by positivity)

/-- Selection of a common bias and Friedgut juntas for KMS soundness. If every `F x` (for `x` in
the finite vertex set `α`) is monotone of `p`-biased weight at least `ε/2`, there are `k ≥ 2`,
`q ∈ (p, p + δ)` and `X'` with `|X'| ≥ |α|/2` such that each `F x`, `x ∈ X'`, has average
sensitivity at most `2/δ` at bias `q`, `k ≤ ⌈friedgutBase q ^ (40/(δε))⌉ + 2`, and each `x ∈ X'`
has a junta `J` with `|J| ≤ k`, nonempty `3/4`-threshold family and extended junta of size at
most `k + 2 · 2^(10k)/δ`. -/
theorem exists_common_bias_friedgut_data
    {α : Type*} [Fintype α] [Nonempty α]
    {n : ℕ} (p δ ε : ℝ)
    (F : α → Finset (Boolean.BooleanCube n))
    (hmono : ∀ x, monotoneFamily (F x))
    (hp0 : 0 ≤ p) (hpδ : p + δ ≤ 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hmass : ∀ x, ε / 2 ≤ biasedFamilyWeight n p (F x)) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ q ∈ Set.Ioo p (p + δ), ∃ X' : Finset α,
      (X'.card : ℝ) ≥ (Fintype.card α : ℝ) / 2 ∧
      (∀ x ∈ X', averageSensitivity n q (F x) ≤ 2 / δ) ∧
      k ≤ Nat.ceil (friedgutBase q ^ (40 / (δ * ε))) + 2 ∧
      (∀ x ∈ X', ∃ J : Finset (Fin n),
        J.card ≤ k ∧
        (cubeThresholdFamily n J q (F x) (3 / 4 : ℝ)).Nonempty ∧
        ((extendedJunta n q (F x) J ((2 : ℝ) ^ (10 * k))⁻¹).card : ℝ) ≤
          (k : ℝ) + 2 * (2 : ℝ) ^ (10 * k) / δ) := by
  obtain ⟨q, hq, havg⟩ :=
    claim_as (α := α) n p δ F hmono hδ hp0 hpδ
  have hq0 : 0 < q := lt_of_le_of_lt hp0 hq.1
  have hq1 : q < 1 := lt_of_lt_of_le hq.2 hpδ
  obtain ⟨X', hX'card, hlow⟩ :=
    exists_large_lowSensitivity_set (α := α) n q δ F
      hq0.le hq1.le hδ havg
  have hp1 : p ≤ 1 := by
    linarith
  have hmass_q : ∀ x, ε / 2 ≤ biasedFamilyWeight n q (F x) := by
    intro x
    have hweight_mono := monotoneOn_biasedFamilyWeight n (F x) (hmono x)
    exact (hmass x).trans (hweight_mono ⟨hp0, hp1⟩
      ⟨hq0.le, hq1.le⟩ hq.1.le)
  let C : ℝ := friedgutBase q
  have hC : 1 ≤ C := by
    dsimp [C, friedgutBase]
    have hmax : (1 : ℝ) ≤ max 1 ((8 * q * (1 - q)) ^ (2 : ℕ)) :=
      le_max_left _ _
    have hexp : (1 : ℝ) ≤ Real.exp 3 :=
      Real.one_le_exp (by norm_num)
    have hfirst : (1 : ℝ) ≤
        max 1 ((8 * q * (1 - q)) ^ (2 : ℕ)) * Real.exp 3 := by
      calc
        (1 : ℝ) = 1 * 1 := by ring
        _ ≤ max 1 ((8 * q * (1 - q)) ^ (2 : ℕ)) * Real.exp 3 :=
          mul_le_mul hmax hexp (by norm_num) (by positivity)
    have heta0 : 0 < pBiasedHypercontractiveEta q 4 :=
      pBiasedHypercontractiveEta_four_pos q hq0 hq1
    have heta1 : pBiasedHypercontractiveEta q 4 ≤ 1 :=
      pBiasedHypercontractiveEta_four_le_one q hq0 hq1
    have hinv : (1 : ℝ) ≤ (pBiasedHypercontractiveEta q 4)⁻¹ :=
      (one_le_inv₀ heta0).2 heta1
    have hexponent : 0 ≤ (4 : ℝ) * (8 * q * (1 - q) + 1) := by
      positivity
    have hsecond : (1 : ℝ) ≤
        (pBiasedHypercontractiveEta q 4)⁻¹ ^
          (4 * (8 * q * (1 - q) + 1)) :=
      Real.one_le_rpow hinv hexponent
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (max 1 ((8 * q * (1 - q)) ^ (2 : ℕ)) * Real.exp 3) *
          ((pBiasedHypercontractiveEta q 4)⁻¹ ^
            (4 * (8 * q * (1 - q) + 1))) :=
        mul_le_mul hfirst hsecond (by norm_num) (by positivity)
  let k : ℕ := Nat.ceil (C ^ (40 / (δ * ε))) + 2
  have hk : 2 ≤ k := by
    dsimp [k]
    omega
  refine ⟨k, hk, q, hq, X', hX'card, hlow, ?_, ?_⟩
  · dsimp [k, C, friedgutBase]
    exact le_rfl
  · intro x hx
    obtain ⟨J, _, hJcard, hthreshold, _⟩ :=
      exists_pBiasedFriedgutThreeQuarterJunta q ε (F x)
        hq0 hq1 hε (hmass_q x)
    have hexp : 20 * averageSensitivity n q (F x) / ε ≤
        40 / (δ * ε) := by
      calc
        20 * averageSensitivity n q (F x) / ε ≤ 20 * (2 / δ) / ε := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hlow x hx) (by norm_num))
            hε.le
        _ = 40 / (δ * ε) := by
          field_simp [ne_of_gt hδ, ne_of_gt hε]
          norm_num
    have hJreal : (J.card : ℝ) ≤ C ^ (40 / (δ * ε)) := by
      calc
        (J.card : ℝ) ≤ C ^ (20 * averageSensitivity n q (F x) / ε) := by
          simpa [C, friedgutBase] using hJcard
        _ ≤ C ^ (40 / (δ * ε)) :=
          Real.rpow_le_rpow_of_exponent_le hC hexp
    have hJceil₀ : (J.card : ℝ) ≤
        (Nat.ceil (C ^ (40 / (δ * ε))) : ℝ) := by
      calc
        (J.card : ℝ) ≤ C ^ (40 / (δ * ε)) := hJreal
        _ ≤ (Nat.ceil (C ^ (40 / (δ * ε))) : ℝ) := by
          exact_mod_cast Nat.le_ceil _
    have hJceil : (J.card : ℝ) ≤ (k : ℝ) := by
      calc
        (J.card : ℝ) ≤ (Nat.ceil (C ^ (40 / (δ * ε))) : ℝ) := hJceil₀
        _ ≤ (k : ℝ) := by
          dsimp [k]
          norm_num
    have hJnat : J.card ≤ k := by
      exact_mod_cast hJceil
    have hEJ := extendedJunta_card_le_paper n q (F x) J k δ
      hq0.le hq1.le (hlow x hx)
    refine ⟨J, hJnat, hthreshold, ?_⟩
    calc
      ((extendedJunta n q (F x) J ((2 : ℝ) ^ (10 * k))⁻¹).card : ℝ) ≤
          (J.card : ℝ) + 2 * (2 : ℝ) ^ (10 * k) / δ := hEJ
      _ ≤ (k : ℝ) + 2 * (2 : ℝ) ^ (10 * k) / δ := by
        linarith

/-! In KMS the alphabet dimension of the Biased Long Code is chosen after this selection, so it
needs a bound on the junta size that does not depend on `q`. The next theorem gives it, while the
juntas themselves are still those of bias `q`. -/

/-- `exists_common_bias_friedgut_data` with the junta-size bound `k ≤ uniformFriedgutK δ ε`,
which does not depend on the families or on `q`, under `1/4 ≤ p` and `p + δ ≤ 1 - 1/√2`. -/
theorem exists_common_bias_friedgut_data_uniform
    {α : Type*} [Fintype α] [Nonempty α]
    {n : ℕ} (p δ ε : ℝ)
    (F : α → Finset (Boolean.BooleanCube n))
    (hmono : ∀ x, monotoneFamily (F x))
    (hp0 : 0 ≤ p) (hpδ : p + δ ≤ 1)
    (hpquarter : (1 : ℝ) / 4 ≤ p)
    (hpq_upper : p + δ ≤ 1 - 1 / Real.sqrt 2)
    (hδ : 0 < δ) (hε : 0 < ε)
    (hmass : ∀ x, ε / 2 ≤ biasedFamilyWeight n p (F x)) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ uniformFriedgutK δ ε ∧
      ∃ q ∈ Set.Ioo p (p + δ), ∃ X' : Finset α,
        (X'.card : ℝ) ≥ (Fintype.card α : ℝ) / 2 ∧
        (∀ x ∈ X', averageSensitivity n q (F x) ≤ 2 / δ) ∧
        (∀ x ∈ X', ∃ J : Finset (Fin n),
          J.card ≤ k ∧
          (cubeThresholdFamily n J q (F x) (3 / 4 : ℝ)).Nonempty ∧
          ((extendedJunta n q (F x) J ((2 : ℝ) ^ (10 * k))⁻¹).card : ℝ) ≤
            (k : ℝ) + 2 * (2 : ℝ) ^ (10 * k) / δ) := by
  obtain ⟨k, hk, q, hq, X', hX'card, hlow, hkC, htrace⟩ :=
    exists_common_bias_friedgut_data p δ ε F hmono hp0 hpδ hδ hε hmass
  have hq_lower : (1 : ℝ) / 4 ≤ q :=
    le_trans hpquarter hq.1.le
  have hsqrt_two_le_two : Real.sqrt (2 : ℝ) ≤ 2 := by
    have hsqrt_two_sq : (Real.sqrt (2 : ℝ)) ^ 2 = 2 :=
      Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hinv_sqrt_two : (1 : ℝ) / 2 ≤ 1 / Real.sqrt 2 := by
    exact one_div_le_one_div_of_le (by positivity) hsqrt_two_le_two
  have hq_upper_half : q ≤ (1 : ℝ) / 2 := by
    linarith [hq.2.le, hpq_upper, hinv_sqrt_two]
  have hCq : friedgutBase q ≤ uniformFriedgutBase :=
    friedgutBase_le_uniformFriedgutBase hq_lower hq_upper_half
  have hexponent_nonneg : 0 ≤ (40 : ℝ) / (δ * ε) := by positivity
  have hbase_nonneg : 0 ≤ friedgutBase q := by
    dsimp [friedgutBase]
    have heta0 : 0 < pBiasedHypercontractiveEta q 4 :=
      pBiasedHypercontractiveEta_four_pos q (by linarith) (by linarith)
    apply mul_nonneg
    · exact mul_nonneg
        (le_trans (by norm_num) (le_max_left _ _)) (Real.exp_pos _).le
    · exact Real.rpow_nonneg (inv_nonneg.mpr heta0.le) _
  have hpower :
      friedgutBase q ^ (40 / (δ * ε)) ≤
        uniformFriedgutBase ^ (40 / (δ * ε)) :=
    Real.rpow_le_rpow hbase_nonneg hCq hexponent_nonneg
  have hceil :
      Nat.ceil (friedgutBase q ^ (40 / (δ * ε))) ≤
        Nat.ceil (uniformFriedgutBase ^ (40 / (δ * ε))) :=
    Nat.ceil_mono hpower
  have hk_uniform : k ≤ uniformFriedgutK δ ε := by
    calc
      k ≤ Nat.ceil (friedgutBase q ^ (40 / (δ * ε))) + 2 := hkC
      _ ≤ Nat.ceil (uniformFriedgutBase ^ (40 / (δ * ε))) + 2 :=
        Nat.add_le_add_right hceil 2
      _ = uniformFriedgutK δ ε := by
        rfl
  exact ⟨k, hk, hk_uniform, q, hq, X', hX'card, hlow, htrace⟩

end
end OuterSelection
end UniqueGames.KMS
