import PCP.BGHSV05.FieldCSP.Uniform
import PCP.BGHSV04.Transform.SamplerAmplification

/-!
# The Section 5 verifier with constant soundness at Theorem 2.5's parameters

This file belongs to the proof of Theorem 2.5 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan,
*Short PCPs Verifiable in Polylogarithmic Time*.

`PCP.BGHSV05.exists_uniAlgCSP_mixedPCPPVerifier_logRandom` gives the Section 5 mixed verifier on
the random string type `Fin (2 ^ randomExponent)` with
`randomExponent ≤ f + 12 * (log₂ (f+1) + 1)`, i.e. the paper's `log T + O(log log T)` randomness,
but with soundness error `1 - lower`, where the Section 5 aggregate `lower` is a `1/polylog`
quantity and never a constant (`section5Lower_lt_inputRatio_div_normalization`).

`PCP.BGHSV04.exists_amplified_pcppVerifier_const` (Corollary 6 of Ben-Sasson–Sudan, via the
one-shot neighbourhood hitter) reduces the soundness error to an arbitrary constant over the same
random string type, paying only in queries: the query count is multiplied by
`k ≤ hitterDegBase * (1 + 1/(γ * (1 - s))) ^ hitterDegExp`.

This file composes the two, through the binary alphabet transformation
`PCP.BGHSV05.binaryPCPPVerifier_of_mixed`, and bounds `k` by an explicit polylogarithmic
quantity. That requires `lower ≥ 1/polylog`, which is obtained from:

* `section5Lower_ge_div_normalizations`, the lower bound for the aggregate;
* `pow_704_rsRecursionDepth_le`: `704 ^ rsRecursionDepth k ≤ 704 * (k+1)^10`, so the two
  Reed–Solomon recursion normalisations are polylogarithmic in the proof-length scale `2 ^ k`;
* an explicit choice `η := section5Eta` of the Section 5 slack parameter, whose lower bound needs
  a numeric relation between the CSP input length `K` and the field width `f`.

That relation is the hypothesis `hKf : 2 ^ f ≤ c₀ * K * (Nat.log 2 (K + 1) + 1) ^ c₀` of the main
theorem `exists_uniAlgCSP_binaryPCPPVerifier_constantSoundness`. Both `K` and `f` are parameters
of the CSP; where the theorem is applied (`PCP.BGHSV05.Theorem25.CommonPrefix`), `hKf` follows from
the field-width bound `bghsv2CommonFieldWidth_le`.
-/

namespace PCP.BGHSV05
section

noncomputable section

open PCP.BenSassonSudan

/-! ## The Reed–Solomon recursion normalisation is polylogarithmic

`rsRecursionDepth k ≤ Nat.log 2 (k - 6) + 1` (`RSPCPP.rsRecursionDepth_le_log_add_one`), so the
normalisation `704 ^ rsRecursionDepth k` that divides the Section 5 gap is bounded by a fixed power
of `k` — polylogarithmic in the proof-length scale `2 ^ k`. -/

theorem rsRecursionDepth_le_log_succ (k : ℕ) :
    PCP.BenSassonSudan.rsRecursionDepth k ≤ Nat.log 2 (k + 1) + 1 := by
  by_cases hk : 6 < k
  · refine (PCP.BenSassonSudan.rsRecursionDepth_le_log_add_one k hk).trans ?_
    have : Nat.log 2 (k - 6) ≤ Nat.log 2 (k + 1) := Nat.log_mono_right (by omega)
    omega
  · rw [PCP.BenSassonSudan.rsRecursionDepth_of_le_six k (by omega)]
    omega

/-- The Reed–Solomon recursion normalisation is a fixed power of the dimension: `704 < 2 ^ 10`, so
`704 ^ rsRecursionDepth k ≤ 704 * (k + 1) ^ 10`. -/
theorem pow_704_rsRecursionDepth_le (k : ℕ) :
    (704 : ℕ) ^ PCP.BenSassonSudan.rsRecursionDepth k ≤ 704 * (k + 1) ^ 10 := by
  calc
    (704 : ℕ) ^ PCP.BenSassonSudan.rsRecursionDepth k ≤ 704 ^ (Nat.log 2 (k + 1) + 1) :=
      Nat.pow_le_pow_right (by norm_num) (rsRecursionDepth_le_log_succ k)
    _ = 704 * 704 ^ Nat.log 2 (k + 1) := by rw [pow_succ]; ring
    _ ≤ 704 * (2 ^ 10) ^ Nat.log 2 (k + 1) := by
      have : (704 : ℕ) ^ Nat.log 2 (k + 1) ≤ (2 ^ 10) ^ Nat.log 2 (k + 1) :=
        Nat.pow_le_pow_left (by norm_num) _
      omega
    _ = 704 * (2 ^ Nat.log 2 (k + 1)) ^ 10 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 10 (Nat.log 2 (k + 1))]
    _ ≤ 704 * (k + 1) ^ 10 := by
      have : (2 : ℕ) ^ Nat.log 2 (k + 1) ≤ k + 1 := Nat.pow_log_le_self 2 (by omega)
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this 10)

/-- Real-valued form of `pow_704_rsRecursionDepth_le`. -/
theorem pow_704_rsRecursionDepth_le_real (k : ℕ) :
    (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth k ≤ 704 * ((k : ℝ) + 1) ^ 10 := by
  have h := pow_704_rsRecursionDepth_le k
  have hcast : (((704 : ℕ) ^ PCP.BenSassonSudan.rsRecursionDepth k : ℕ) : ℝ) ≤
      ((704 * (k + 1) ^ 10 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at hcast
  exact hcast

/-! ## The Section 5 slack parameter and its lower bound

`exists_section5_positive_lower` chooses `η := min (A/2) (G/38)` with
`A = (K / card fieldCarrier) * δ` and `G = 1 - D / card 𝔽`. The same choice is made here as the
definition `section5Eta`, which a quantitative lower bound can refer to. -/

/-- The Section 5 degree-slack ratio `D / |𝔽|`, with `D = |H| + |𝔽|/8`. -/
def section5Ratio {t d : ℕ} (P : UniAlgCSP t d) : ℝ :=
  ((P.vanishingCarrier.card + P.fieldCarrier.card / 8 : ℕ) : ℝ) / (Fintype.card P.𝔽 : ℝ)

/-- The Section 5 input-sampling mass `A = (K / |P.fieldCarrier|) * δ`. -/
def section5InputMass {t d : ℕ} (P : UniAlgCSP t d) (K : ℕ) (δ : ℝ) : ℝ :=
  ((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ

/-- The Section 5 slack parameter `min (A/2) ((1 - D/|𝔽|)/38)`, the same choice as in
`exists_section5_positive_lower`. -/
def section5Eta {t d : ℕ} (P : UniAlgCSP t d) (K : ℕ) (δ : ℝ) : ℝ :=
  min (section5InputMass P K δ / 2) ((1 - section5Ratio P) / 38)

/-- The Section 5 degree-slack ratio is at most `1/4`: the vanishing set has size `2 ^ h` with
`h + 10 ≤ f` (from `hslack` and `0 < cBits`), and the second summand is `|𝔽|/8`. -/
theorem section5Ratio_le_quarter {t d : ℕ} (P : UniAlgCSP t d) (cBits : ℕ) (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽) (ht : 0 < t) :
    section5Ratio P ≤ 1 / 4 := by
  have hFcard : P.fieldCarrier.card = 2 ^ Module.finrank P.𝔹 P.𝔽 :=
    P.fieldCarrier_card_eq_pow_finrank_of_pos ht
  have hVcard : P.vanishingCarrier.card = 2 ^ P.h :=
    P.vanishingCarrier_card_eq_pow_h_of_pos ht
  have hFintype : Fintype.card P.𝔽 = 2 ^ Module.finrank P.𝔹 P.𝔽 := by
    rw [← P.fieldCarrier_card]
    exact hFcard
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank P.𝔹 P.𝔽 = P.h + 10 + m :=
    ⟨Module.finrank P.𝔹 P.𝔽 - (P.h + 10), by omega⟩
  have hnat : 4 * (2 ^ P.h + 2 ^ (P.h + 10 + m) / 8) ≤ 2 ^ (P.h + 10 + m) := by
    have e1 : (2 : ℕ) ^ (P.h + 10 + m) = 2 ^ (P.h + 7 + m) * 8 := by
      rw [show P.h + 10 + m = (P.h + 7 + m) + 3 by omega, pow_add]
      norm_num
    have e2 : (2 : ℕ) ^ (P.h + 10 + m) / 8 = 2 ^ (P.h + 7 + m) := by
      rw [e1]
      exact Nat.mul_div_cancel _ (by norm_num)
    have e3 : 4 * (2 : ℕ) ^ P.h = 2 ^ (P.h + 2) := by
      rw [pow_add]
      norm_num
      ring
    have e4 : (2 : ℕ) ^ (P.h + 2) ≤ 2 ^ (P.h + 7 + m) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  unfold section5Ratio
  rw [hVcard, hFcard, hFintype, hm]
  have hpos : (0 : ℝ) < ((2 ^ (P.h + 10 + m) : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  have hcast : ((4 * (2 ^ P.h + 2 ^ (P.h + 10 + m) / 8) : ℕ) : ℝ) ≤
      ((2 ^ (P.h + 10 + m) : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hcast ⊢
  linarith

theorem section5InputMass_pos {t d : ℕ} (P : UniAlgCSP t d) {K : ℕ} (hKpos : 0 < K)
    {δ : ℝ} (hδ : 0 < δ) : 0 < section5InputMass P K δ := by
  have hcard : (0 : ℝ) < (Fintype.card P.fieldCarrier : ℝ) := by
    have : 0 < Fintype.card P.fieldCarrier := by
      rw [Fintype.card_coe]
      exact Finset.card_pos.mpr ⟨(0 : P.𝔽), by simp [UniAlgCSP.fieldCarrier]⟩
    exact_mod_cast this
  have hK : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
  unfold section5InputMass
  positivity

theorem section5Eta_pos {t d : ℕ} (P : UniAlgCSP t d) {K : ℕ} (cBits : ℕ) (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽) (ht : 0 < t) (hKpos : 0 < K)
    {δ : ℝ} (hδ : 0 < δ) : 0 < section5Eta P K δ := by
  have hA := section5InputMass_pos P hKpos hδ
  have hR := section5Ratio_le_quarter P cBits hcBits hslack ht
  unfold section5Eta
  exact lt_min (by linarith) (by linarith)

/-- The first slack condition of `section5Lower_ge_div_normalizations`. -/
theorem section5Eta_two_le {t d : ℕ} (P : UniAlgCSP t d) (K : ℕ) (δ : ℝ) :
    2 * section5Eta P K δ ≤ ((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ := by
  have h := min_le_left (section5InputMass P K δ / 2) ((1 - section5Ratio P) / 38)
  unfold section5Eta section5InputMass at *
  linarith

/-- The second slack condition of `section5Lower_ge_div_normalizations`, at `d = 18`. -/
theorem section5Eta_degree_le {t : ℕ} (P : UniAlgCSP t 18) (K : ℕ) {δ : ℝ}
    (cBits : ℕ) (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽) (ht : 0 < t) :
    ((18 + 1 : ℕ) : ℝ) * section5Eta P K δ +
        ((P.vanishingCarrier.card + P.fieldCarrier.card / 8 : ℕ) : ℝ) /
          (Fintype.card P.𝔽 : ℝ) ≤ 1 - section5Eta P K δ := by
  have h := min_le_right (section5InputMass P K δ / 2) ((1 - section5Ratio P) / 38)
  have hR := section5Ratio_le_quarter P cBits hcBits hslack ht
  have hEta : section5Eta P K δ = min (section5InputMass P K δ / 2)
      ((1 - section5Ratio P) / 38) := rfl
  have hratio : ((P.vanishingCarrier.card + P.fieldCarrier.card / 8 : ℕ) : ℝ) /
      (Fintype.card P.𝔽 : ℝ) = section5Ratio P := rfl
  rw [hratio, hEta]
  push_cast
  linarith

/-- Positivity of the Section 5 aggregate at the canonical slack parameter. -/
theorem section5Lower_pos_section5Eta {t : ℕ} (P : UniAlgCSP t 18) {K : ℕ}
    (cBits : ℕ) (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽) (ht : 0 < t) (hKpos : 0 < K)
    {δ : ℝ} (hδ : 0 < δ) : 0 < section5Lower P K δ (section5Eta P K δ) := by
  have hη := section5Eta_pos P cBits hcBits hslack ht hKpos hδ
  have hbound := section5Lower_ge_div_normalizations P K δ (section5Eta P K δ) hη
    (section5Eta_two_le P K δ) (section5Eta_degree_le P K cBits hcBits hslack ht)
  refine lt_of_lt_of_le ?_ hbound
  positivity

/-! ### A polylogarithmic lower bound for the slack parameter

The input-sampling mass `A = (K / 2 ^ f) * δ` is `1/polylog` exactly when the field width `f` is
logarithmic in the CSP input length `K`, which is what `hKf` records. -/

/-- The lower bound `min (δ / (2 c₀ (log₂ (K+1) + 1)^c₀)) (3/152)` for `section5Eta`
(`section5EtaLower_le`). -/
def section5EtaLower (c₀ K : ℕ) (δ : ℝ) : ℝ :=
  min (δ / (2 * (c₀ : ℝ) * ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) ^ c₀)) (3 / 152)

theorem section5EtaLower_pos {c₀ K : ℕ} (hc₀ : 0 < c₀) {δ : ℝ} (hδ : 0 < δ) :
    0 < section5EtaLower c₀ K δ := by
  have hc : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hL : (0 : ℝ) < ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) ^ c₀ := by positivity
  exact lt_min (by positivity) (by norm_num)

/-- The input-sampling ratio `K / |P.fieldCarrier|` is at least `1/(c₀ * (log₂ (K+1) + 1) ^ c₀)`. -/
theorem inputRatio_ge {t d : ℕ} (P : UniAlgCSP t d) {K c₀ : ℕ} (ht : 0 < t) (hKpos : 0 < K)
    (hc₀ : 0 < c₀)
    (hKf : 2 ^ Module.finrank P.𝔹 P.𝔽 ≤ c₀ * K * (Nat.log 2 (K + 1) + 1) ^ c₀) :
    1 / ((c₀ : ℝ) * ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) ^ c₀) ≤
      (K : ℝ) / (Fintype.card P.fieldCarrier : ℝ) := by
  have hcardR : (Fintype.card P.fieldCarrier : ℝ) = (2 : ℝ) ^ Module.finrank P.𝔹 P.𝔽 := by
    have h : Fintype.card P.fieldCarrier = 2 ^ Module.finrank P.𝔹 P.𝔽 := by
      rw [Fintype.card_coe]
      exact P.fieldCarrier_card_eq_pow_finrank_of_pos ht
    rw [h]
    push_cast
    ring
  have hKfR : (2 : ℝ) ^ Module.finrank P.𝔹 P.𝔽 ≤
      (c₀ : ℝ) * (K : ℝ) * ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) ^ c₀ := by
    exact_mod_cast hKf
  have hc : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hK : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
  have hL : (0 : ℝ) < ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) ^ c₀ := by positivity
  rw [hcardR, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    (1 : ℝ) * (2 : ℝ) ^ Module.finrank P.𝔹 P.𝔽 = (2 : ℝ) ^ Module.finrank P.𝔹 P.𝔽 := one_mul _
    _ ≤ (c₀ : ℝ) * (K : ℝ) * ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) ^ c₀ := hKfR
    _ = (K : ℝ) * ((c₀ : ℝ) * ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) ^ c₀) := by ring

theorem section5EtaLower_le {t d : ℕ} (P : UniAlgCSP t d) {K c₀ : ℕ} (cBits : ℕ)
    (hcBits : 0 < cBits) (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽) (ht : 0 < t)
    (hKpos : 0 < K) (hc₀ : 0 < c₀)
    (hKf : 2 ^ Module.finrank P.𝔹 P.𝔽 ≤ c₀ * K * (Nat.log 2 (K + 1) + 1) ^ c₀)
    {δ : ℝ} (hδ : 0 < δ) :
    section5EtaLower c₀ K δ ≤ section5Eta P K δ := by
  have hc : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hL : (0 : ℝ) < ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) ^ c₀ := by positivity
  have hstep := inputRatio_ge P ht hKpos hc₀ hKf
  have hmass : δ / (2 * (c₀ : ℝ) * ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) ^ c₀) ≤
      section5InputMass P K δ / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hstep (le_of_lt (half_pos hδ))
    have hrw : 1 / ((c₀ : ℝ) * ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) ^ c₀) * (δ / 2) =
        δ / (2 * (c₀ : ℝ) * ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) ^ c₀) := by
      field_simp
    unfold section5InputMass
    rw [hrw] at hmul
    linarith
  have hratio := section5Ratio_le_quarter P cBits hcBits hslack ht
  have hG : (3 : ℝ) / 152 ≤ (1 - section5Ratio P) / 38 := by linarith
  exact le_min ((min_le_left _ _).trans hmass) ((min_le_right _ _).trans hG)

/-- Reciprocal of the slack lower bound, in the additive form the query bound uses. -/
theorem one_div_section5EtaLower_le {c₀ K : ℕ} (hc₀ : 0 < c₀) {δ : ℝ} (hδ : 0 < δ) :
    1 / section5EtaLower c₀ K δ ≤
      2 * (c₀ : ℝ) * ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) ^ c₀ / δ + 51 := by
  have hc : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hL : (0 : ℝ) < ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) ^ c₀ := by positivity
  have hx : (0 : ℝ) < δ / (2 * (c₀ : ℝ) * ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) ^ c₀) := by
    positivity
  have hnn : (0 : ℝ) ≤ 2 * (c₀ : ℝ) * ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) ^ c₀ / δ := by
    positivity
  unfold section5EtaLower
  rcases le_total (δ / (2 * (c₀ : ℝ) * ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) ^ c₀))
      ((3 : ℝ) / 152) with hle | hle
  · rw [min_eq_left hle, one_div_div]
    linarith
  · rw [min_eq_right hle]
    have : (1 : ℝ) / (3 / 152) = 152 / 3 := by norm_num
    rw [this]
    linarith

/-! ## The explicit polylogarithmic query bound -/

/-- The Reed–Solomon normalisation product bound: `1408 * 704^{depth(h+3)} * 704^{depth f}` is at
most this explicit polynomial in `h` and `f`. -/
def section5NormalizationBound (h f : ℕ) : ℝ :=
  1408 * (704 * ((h : ℝ) + 4) ^ 10) * (704 * ((f : ℝ) + 1) ^ 10)

theorem section5Normalization_le (h f : ℕ) :
    1408 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (h + 3) *
        (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth f ≤ section5NormalizationBound h f := by
  have hF := pow_704_rsRecursionDepth_le_real f
  have hA : (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (h + 3) ≤ 704 * ((h : ℝ) + 4) ^ 10 := by
    have hcast : ((h + 3 : ℕ) : ℝ) + 1 = (h : ℝ) + 4 := by push_cast; ring
    have := pow_704_rsRecursionDepth_le_real (h + 3)
    rwa [hcast] at this
  unfold section5NormalizationBound
  have h1 : (0 : ℝ) ≤ (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (h + 3) := by positivity
  have h2 : (0 : ℝ) ≤ (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth f := by positivity
  gcongr

/-- The Spielman block length is linear: `eccBlockLength a ≤ expansion · a`. Hence the last factor
`f + eccBlockLength f` of the query bound is at most `(1 + expansion) · f`. -/
theorem eccBlockLength_le (a : ℕ) :
    PCP.BGHSV04.eccBlockLength a ≤ _root_.Codes.Spielman.spielmanECCFamily.expansion * a :=
  _root_.Codes.Spielman.spielmanECCFamily.output_length_le a

/-- The binary proof-length bound `262144 · 2 ^ f · (f + 1)⁴ · (f + eccBlockLength f)` is at most
`2 ^ (f + 12 (log₂ (f + 1) + 1))`, the randomness bound, and hence within Theorem 2.5's
`proofLen ≤ 2 ^ r * q` (as `q ≥ 1`). The hypothesis `hf` holds for all large enough `f`: `(f + 1)⁷`
eventually exceeds the absolute constant `262144 * (1 + spielmanECCFamily.expansion)`. -/
theorem binaryProofLenBound_le_two_pow (f : ℕ)
    (hf : 262144 * (1 + _root_.Codes.Spielman.spielmanECCFamily.expansion) ≤ (f + 1) ^ 7) :
    262144 * 2 ^ f * (f + 1) ^ 4 * (f + PCP.BGHSV04.eccBlockLength f) ≤
      2 ^ (f + 12 * (Nat.log 2 (f + 1) + 1)) := by
  set E := _root_.Codes.Spielman.spielmanECCFamily.expansion with hE
  have hecc : f + PCP.BGHSV04.eccBlockLength f ≤ (1 + E) * (f + 1) := by
    have h := eccBlockLength_le f
    calc
      f + PCP.BGHSV04.eccBlockLength f ≤ f + E * f := Nat.add_le_add_left h f
      _ = (1 + E) * f := by ring
      _ ≤ (1 + E) * (f + 1) := by gcongr; omega
  have hlog : f + 1 ≤ 2 ^ (Nat.log 2 (f + 1) + 1) :=
    le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) (f + 1))
  have hpow : (f + 1) ^ 12 ≤ 2 ^ (12 * (Nat.log 2 (f + 1) + 1)) := by
    calc
      (f + 1) ^ 12 ≤ (2 ^ (Nat.log 2 (f + 1) + 1)) ^ 12 := Nat.pow_le_pow_left hlog 12
      _ = 2 ^ (12 * (Nat.log 2 (f + 1) + 1)) := by rw [← pow_mul, Nat.mul_comm]
  calc
    262144 * 2 ^ f * (f + 1) ^ 4 * (f + PCP.BGHSV04.eccBlockLength f)
        ≤ 262144 * 2 ^ f * (f + 1) ^ 4 * ((1 + E) * (f + 1)) := by gcongr
    _ = 2 ^ f * (262144 * (1 + E) * (f + 1) ^ 5) := by ring
    _ ≤ 2 ^ f * ((f + 1) ^ 7 * (f + 1) ^ 5) := by gcongr
    _ = 2 ^ f * (f + 1) ^ 12 := by ring
    _ ≤ 2 ^ f * 2 ^ (12 * (Nat.log 2 (f + 1) + 1)) := by gcongr
    _ = 2 ^ (f + 12 * (Nat.log 2 (f + 1) + 1)) := (pow_add 2 _ _).symm

theorem section5NormalizationBound_pos (h f : ℕ) : 0 < section5NormalizationBound h f := by
  unfold section5NormalizationBound
  positivity

/-! ### The arithmetic of the amplification factor

`1/(s * lower)` is bounded by `Qb * B / s` as soon as `lower ≥ ηL / Q` with `Q ≤ Qb` and
`1/ηL ≤ B`. -/

theorem amplification_factor_le {Q Qb B ηL lower s : ℝ} (hs0 : 0 < s)
    (hηL : 0 < ηL) (hQ : 0 < Q) (hQb : Q ≤ Qb) (hlow : ηL / Q ≤ lower) (hB : 1 / ηL ≤ B) :
    1 / (s * lower) ≤ Qb * B / s := by
  have hlowpos : 0 < lower := lt_of_lt_of_le (div_pos hηL hQ) hlow
  have h1 : 1 / (s * lower) ≤ 1 / (s * (ηL / Q)) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact mul_le_mul_of_nonneg_left hlow (le_of_lt hs0)
  have h2 : 1 / (s * (ηL / Q)) = (Q / s) * (1 / ηL) := by
    field_simp
  have hQs : Q / s ≤ Qb / s := by gcongr
  have hQbs : (0 : ℝ) ≤ Qb / s := le_trans (by positivity) hQs
  have h3 : (Q / s) * (1 / ηL) ≤ (Qb / s) * B :=
    mul_le_mul hQs hB (by positivity) hQbs
  have h4 : (Qb / s) * B = Qb * B / s := by ring
  linarith

/-- The explicit polylogarithmic bound on the amplified verifier's query complexity.

Every factor is polylogarithmic in the proof-length scale `2 ^ f` and polynomial in `log K`:
`section5NormalizationBound h f` is a fixed power of `f`, `(Nat.log 2 (K+1) + 1) ^ c₀` is a fixed
power of `log K`, and `PCP.BGHSV04.eccBlockLength f ≤ spielmanECCFamily.expansion * f` is linear in
`f` (`Codes.Spielman.BinaryECCFamily.output_length_le`). -/
def constSoundnessQueryBound (c₀ h f K : ℕ) (δ s : ℝ) : ℝ :=
  (PCP.DinurReingold.hitterDegBase : ℝ) *
      (1 + section5NormalizationBound h f *
        (2 * (c₀ : ℝ) * (((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ)) ^ c₀ / δ + 51) / s) ^
        PCP.DinurReingold.hitterDegExp *
    (153 * ((f : ℝ) + (PCP.BGHSV04.eccBlockLength f : ℝ)))

/-- The query count of the amplified binary Section 5 verifier is bounded by the explicit
polylogarithmic `constSoundnessQueryBound`.

The proof chains `section5Lower_ge_div_normalizations` (the aggregate is at least `η` over the
product of the two Reed–Solomon normalisations) with `section5EtaLower_le` (the slack parameter is
at least `1/polylog`, using `hKf`) and `section5Normalization_le` (each normalisation is a fixed
power of the dimension). -/
theorem amplified_queryCount_le_constSoundnessQueryBound
    {t : ℕ} (P : UniAlgCSP t 18) (K c₀ cBits : ℕ) (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽) (ht : 0 < t) (hKpos : 0 < K)
    (hc₀ : 0 < c₀)
    (hKf : 2 ^ Module.finrank P.𝔹 P.𝔽 ≤ c₀ * K * (Nat.log 2 (K + 1) + 1) ^ c₀)
    (δ s : ℝ) (hδ0 : 0 < δ) (hs0 : 0 < s) (k : ℕ)
    (hk : (k : ℝ) ≤ (PCP.DinurReingold.hitterDegBase : ℝ) *
      (1 + 1 / (s * section5Lower P K δ (section5Eta P K δ))) ^ PCP.DinurReingold.hitterDegExp) :
    ((k * PCP.BGHSV04.binaryQueryCount (Module.finrank P.𝔹 P.𝔽) 153 : ℕ) : ℝ) ≤
      constSoundnessQueryBound c₀ P.h (Module.finrank P.𝔹 P.𝔽) K δ s := by
  have hηpos := section5Eta_pos P cBits hcBits hslack ht hKpos hδ0
  have hQpos : (0 : ℝ) < 1408 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3) *
      (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (Module.finrank P.𝔹 P.𝔽) := by positivity
  have hlow := section5Lower_ge_div_normalizations P K δ (section5Eta P K δ) hηpos
    (section5Eta_two_le P K δ) (section5Eta_degree_le P K cBits hcBits hslack ht)
  have hηL := section5EtaLower_le P cBits hcBits hslack ht hKpos hc₀ hKf hδ0
  have hηLpos := section5EtaLower_pos (K := K) hc₀ hδ0
  have hlow' : section5EtaLower c₀ K δ /
      (1408 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3) *
        (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (Module.finrank P.𝔹 P.𝔽)) ≤
      section5Lower P K δ (section5Eta P K δ) := by
    refine le_trans ?_ hlow
    gcongr
  have hfactor := amplification_factor_le
      (Qb := section5NormalizationBound P.h (Module.finrank P.𝔹 P.𝔽))
      (B := 2 * (c₀ : ℝ) * ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) ^ c₀ / δ + 51)
      hs0 hηLpos hQpos (section5Normalization_le P.h (Module.finrank P.𝔹 P.𝔽)) hlow'
      (one_div_section5EtaLower_le hc₀ hδ0)
  have hlpos : 0 < section5Lower P K δ (section5Eta P K δ) :=
    section5Lower_pos_section5Eta P cBits hcBits hslack ht hKpos hδ0
  have hnn : (0 : ℝ) ≤ 1 + 1 / (s * section5Lower P K δ (section5Eta P K δ)) := by positivity
  have hpow : (1 + 1 / (s * section5Lower P K δ (section5Eta P K δ))) ^ PCP.DinurReingold.hitterDegExp ≤
      (1 + section5NormalizationBound P.h (Module.finrank P.𝔹 P.𝔽) *
        (2 * (c₀ : ℝ) * ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) ^ c₀ / δ + 51) / s) ^
        PCP.DinurReingold.hitterDegExp :=
    pow_le_pow_left₀ hnn (by linarith) _
  have hk2 : (k : ℝ) ≤ (PCP.DinurReingold.hitterDegBase : ℝ) *
      (1 + section5NormalizationBound P.h (Module.finrank P.𝔹 P.𝔽) *
        (2 * (c₀ : ℝ) * ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) ^ c₀ / δ + 51) / s) ^
        PCP.DinurReingold.hitterDegExp :=
    hk.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hqc : ((k * PCP.BGHSV04.binaryQueryCount (Module.finrank P.𝔹 P.𝔽) 153 : ℕ) : ℝ) =
      (k : ℝ) * (153 * ((Module.finrank P.𝔹 P.𝔽 : ℝ) +
        (PCP.BGHSV04.eccBlockLength (Module.finrank P.𝔹 P.𝔽) : ℝ))) := by
    unfold PCP.BGHSV04.binaryQueryCount
    push_cast
    ring
  rw [hqc]
  unfold constSoundnessQueryBound
  exact mul_le_mul_of_nonneg_right hk2 (by positivity)

/-! ## The Section 5 verifier at Theorem 2.5's parameters -/

/-- **Section 5 at Theorem 2.5's parameters.**

For a univariate algebraic CSP with `18` neighbourhood queries there is a binary-alphabet PCPP
verifier for the CSP's implicit-input language with

* randomness `f + 12 * (log₂ (f+1) + 1)`, i.e. `log₂ T + O(log log T)` for the proof-length scale
  `T = 2 ^ f` (`exists_uniAlgCSP_mixedPCPPVerifier_logRandom`);
* query complexity bounded by the explicit polylogarithmic `constSoundnessQueryBound`;
* proof length bounded by `262144 * 2 ^ f * (f + 1) ^ 4 * (f + eccBlockLength f)`, i.e. the
  proof-length scale `2 ^ f` times a fixed power of `f` times the ECC block factor. By
  `binaryProofLenBound_le_two_pow` this is below `2 ^ randomExponent` once `f` passes an absolute
  threshold, so Theorem 2.5's `proofLen ≤ 2 ^ r * q` clause holds;
* soundness error exactly the given constant `s ∈ (0,1)`, obtained at no randomness cost from
  Corollary 6 of Ben-Sasson–Sudan (`PCP.BGHSV04.exists_amplified_pcppVerifier_const`).

The hypothesis `hKf` relates the CSP's input length `K` to the field width `f`. -/
theorem exists_uniAlgCSP_binaryPCPPVerifier_constantSoundness
    {t : ℕ} (P : UniAlgCSP t 18) {K : ℕ} (c₀ cBits : ℕ) (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽)
    (ht : 0 < t) (hK : K ≤ 2 ^ t) (hKpos : 0 < K) (hc₀ : 0 < c₀)
    (hKf : 2 ^ Module.finrank P.𝔹 P.𝔽 ≤ c₀ * K * (Nat.log 2 (K + 1) + 1) ^ c₀)
    (δ s : ℝ) (hδ0 : 0 < δ) (hs0 : 0 < s) (hs1 : s < 1)
    (hinput :
      ∀ (A : Polynomial P.𝔽),
        A.natDegree ≤ 2 ^ P.h → P.SatisfiesConstraint A →
          ∃ z, P.inputConsistency K hK z (fun u => Polynomial.eval u A))
    (haff : ∀ i : Fin 18, P.slope i ≠ 0)
    (hdegreeSmall :
      ∀ (A : Polynomial P.𝔽), A.natDegree ≤ 2 ^ P.h →
        (P.constraintPolynomial A).natDegree ≤ 2 ^ (P.h + cBits + 6)) :
    ∃ (q proofLen randomExponent : ℕ),
      randomExponent ≤ Module.finrank P.𝔹 P.𝔽 +
          12 * (Nat.log 2 (Module.finrank P.𝔹 P.𝔽 + 1) + 1) ∧
      (q : ℝ) ≤ constSoundnessQueryBound c₀ P.h (Module.finrank P.𝔹 P.𝔽) K δ s ∧
      proofLen ≤ 262144 * 2 ^ Module.finrank P.𝔹 P.𝔽 *
          (Module.finrank P.𝔹 P.𝔽 + 1) ^ 4 *
          (Module.finrank P.𝔹 P.𝔽 + PCP.BGHSV04.eccBlockLength (Module.finrank P.𝔹 P.𝔽)) ∧
      Nonempty (@PCP.BGHSV04.PCPPVerifier Unit K proofLen 1 q
        (Fin (2 ^ randomExponent)) inferInstance
        (fun _ y => P.Accepts' K hK (fun i => PCP.BGHSV04.eccFinTwoToBool (y i))) δ s) := by
  classical
  obtain ⟨proofLen, randomExponent, V, hrand, hproofLen, -⟩ :=
    exists_uniAlgCSP_mixedPCPPVerifier_logRandom P cBits hcBits hslack ht hK hKpos δ
      (section5Eta P K δ) hinput haff hdegreeSmall
  have hBinary := PCP.BGHSV05.binaryPCPPVerifier_of_mixed V (Module.finrank_pos)
  have : Nonempty (Fin (2 ^ randomExponent)) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  have hlower := section5Lower_pos_section5Eta P cBits hcBits hslack ht hKpos hδ0
  have hs' : (1 : ℝ) - section5Lower P K δ (section5Eta P K δ) < 1 := by linarith
  obtain ⟨k, hkpos, hkbound, hVamp⟩ :=
    PCP.BGHSV04.exists_amplified_pcppVerifier_const hBinary hs' hs0 hs1
  have hk2 : (k : ℝ) ≤ (PCP.DinurReingold.hitterDegBase : ℝ) *
      (1 + 1 / (s * section5Lower P K δ (section5Eta P K δ))) ^ PCP.DinurReingold.hitterDegExp := by
    have heq : (1 : ℝ) - (1 - section5Lower P K δ (section5Eta P K δ)) =
        section5Lower P K δ (section5Eta P K δ) := by ring
    rw [← heq]
    exact hkbound
  refine ⟨k * PCP.BGHSV04.binaryQueryCount (Module.finrank P.𝔹 P.𝔽)
      (FieldCSP.fieldCSPQueryCount 65 66 18),
    PCP.BGHSV04.binaryProofLength (Module.finrank P.𝔹 P.𝔽) proofLen,
    randomExponent, hrand, ?_, ?_, hVamp⟩
  · have hq : FieldCSP.fieldCSPQueryCount 65 66 18 = 153 := by norm_num
    rw [hq]
    exact amplified_queryCount_le_constSoundnessQueryBound P K c₀ cBits hcBits hslack ht
      hKpos hc₀ hKf δ s hδ0 hs0 k hk2
  · exact Nat.mul_le_mul_right _ hproofLen

end

end
/-- The absolute constant of the exported proof-length majorant. -/
noncomputable abbrev prefixProofLenConstant : ℕ :=
  262144 * (1 + _root_.Codes.Spielman.spielmanECCFamily.expansion)

/-- The exported proof-length majorant, plus one, is a power of two with exponent `f + O(log f)`. -/
theorem proofLenBound_succ_le_two_pow (f : ℕ) :
    262144 * 2 ^ f * (f + 1) ^ 4 * (f + PCP.BGHSV04.eccBlockLength f) + 1 ≤
      2 ^ (f + 5 * (Nat.log 2 (f + 1) + 1) +
        (Nat.log 2 (2 * prefixProofLenConstant) + 1)) := by
  set E := _root_.Codes.Spielman.spielmanECCFamily.expansion with hE
  have hecc : f + PCP.BGHSV04.eccBlockLength f ≤ (1 + E) * (f + 1) := by
    have h := eccBlockLength_le f
    calc f + PCP.BGHSV04.eccBlockLength f ≤ f + E * f := Nat.add_le_add_left h f
      _ = (1 + E) * f := by ring
      _ ≤ (1 + E) * (f + 1) := by gcongr; omega
  have hbase : 262144 * 2 ^ f * (f + 1) ^ 4 * (f + PCP.BGHSV04.eccBlockLength f) ≤
      prefixProofLenConstant * (2 ^ f * (f + 1) ^ 5) := by
    calc 262144 * 2 ^ f * (f + 1) ^ 4 * (f + PCP.BGHSV04.eccBlockLength f)
        ≤ 262144 * 2 ^ f * (f + 1) ^ 4 * ((1 + E) * (f + 1)) := by gcongr
      _ = (262144 * (1 + E)) * (2 ^ f * (f + 1) ^ 5) := by ring
  have hpos : 1 ≤ prefixProofLenConstant * (2 ^ f * (f + 1) ^ 5) := by
    have h1 : 0 < prefixProofLenConstant := by positivity
    have h2 : 0 < 2 ^ f * (f + 1) ^ 5 := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hdouble : 262144 * 2 ^ f * (f + 1) ^ 4 * (f + PCP.BGHSV04.eccBlockLength f) + 1 ≤
      (2 * prefixProofLenConstant) * (2 ^ f * (f + 1) ^ 5) := by
    have : (2 * prefixProofLenConstant) * (2 ^ f * (f + 1) ^ 5) =
        prefixProofLenConstant * (2 ^ f * (f + 1) ^ 5) +
          prefixProofLenConstant * (2 ^ f * (f + 1) ^ 5) := by ring
    omega
  have hconst : 2 * prefixProofLenConstant ≤ 2 ^ (Nat.log 2 (2 * prefixProofLenConstant) + 1) :=
    le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hfive : (f + 1) ^ 5 ≤ 2 ^ (5 * (Nat.log 2 (f + 1) + 1)) := by
    have hlog : f + 1 ≤ 2 ^ (Nat.log 2 (f + 1) + 1) :=
      le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) (f + 1))
    calc (f + 1) ^ 5 ≤ (2 ^ (Nat.log 2 (f + 1) + 1)) ^ 5 := Nat.pow_le_pow_left hlog 5
      _ = 2 ^ (5 * (Nat.log 2 (f + 1) + 1)) := by rw [← pow_mul, Nat.mul_comm]
  calc 262144 * 2 ^ f * (f + 1) ^ 4 * (f + PCP.BGHSV04.eccBlockLength f) + 1
      ≤ (2 * prefixProofLenConstant) * (2 ^ f * (f + 1) ^ 5) := hdouble
    _ ≤ 2 ^ (Nat.log 2 (2 * prefixProofLenConstant) + 1) *
          (2 ^ f * 2 ^ (5 * (Nat.log 2 (f + 1) + 1))) := by gcongr
    _ = 2 ^ (f + 5 * (Nat.log 2 (f + 1) + 1) +
          (Nat.log 2 (2 * prefixProofLenConstant) + 1)) := by
        rw [← pow_add, ← pow_add]
        ring_nf

/-- The logarithm of the exported proof length is `f + O(log f)`. -/
theorem log_proofLen_le {proofLen f : ℕ}
    (hp : proofLen ≤ 262144 * 2 ^ f * (f + 1) ^ 4 * (f + PCP.BGHSV04.eccBlockLength f)) :
    Nat.log 2 (proofLen + 1) ≤
      f + 5 * (Nat.log 2 (f + 1) + 1) + (Nat.log 2 (2 * prefixProofLenConstant) + 1) := by
  have h := Nat.log_mono_right (b := 2)
    (le_trans (Nat.add_le_add_right hp 1) (proofLenBound_succ_le_two_pow f))
  rwa [Nat.log_pow (by norm_num)] at h

/-- The absolute constant collected out of the two Reed–Solomon normalisations. -/
private abbrev prefixQueryNormConstant : ℝ := 1408 * 704 * 704 * 4 ^ 10

/-- **Every factor of the query bound is a power of `X`.** -/
theorem constSoundnessQueryBound_le_pow {c₀ h f K : ℕ} {δ s X : ℝ}
    (hc₀ : 0 < c₀) (hs0 : 0 < s) (hδ : 0 < δ) (hX : 1 ≤ X)
    (hh : (h : ℝ) ≤ (f : ℝ)) (hf : (f : ℝ) + 1 ≤ X)
    (hK : ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) ≤ X) (hδX : 1 / δ ≤ X) :
    constSoundnessQueryBound c₀ h f K δ s ≤
      ((PCP.DinurReingold.hitterDegBase : ℝ) * 153 *
          ((1 + _root_.Codes.Spielman.spielmanECCFamily.expansion : ℕ) : ℝ) *
          (1 + prefixQueryNormConstant * (2 * (c₀ : ℝ) + 51) / s) ^ PCP.DinurReingold.hitterDegExp) *
        X ^ ((21 + c₀) * PCP.DinurReingold.hitterDegExp + 1) := by
  have hX0 : (0 : ℝ) < X := lt_of_lt_of_le one_pos hX
  have hpowX : ∀ k : ℕ, (1 : ℝ) ≤ X ^ k := fun k => one_le_pow₀ hX
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  -- the normalisation factor
  have hN : section5NormalizationBound h f ≤ prefixQueryNormConstant * X ^ 20 := by
    unfold section5NormalizationBound
    have h1 : (h : ℝ) + 4 ≤ 4 * X := by linarith
    have h2 : (f : ℝ) + 1 ≤ X := hf
    have hstep : 1408 * (704 * ((h : ℝ) + 4) ^ 10) * (704 * ((f : ℝ) + 1) ^ 10) ≤
        1408 * (704 * (4 * X) ^ 10) * (704 * X ^ 10) := by
      gcongr
    calc 1408 * (704 * ((h : ℝ) + 4) ^ 10) * (704 * ((f : ℝ) + 1) ^ 10)
        ≤ 1408 * (704 * (4 * X) ^ 10) * (704 * X ^ 10) := hstep
      _ = prefixQueryNormConstant * X ^ 20 := by
          show _ = 1408 * 704 * 704 * 4 ^ 10 * X ^ 20
          ring
  have hNpos : 0 ≤ section5NormalizationBound h f := (section5NormalizationBound_pos h f).le
  -- the slack factor
  have hslack : 2 * (c₀ : ℝ) * (((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ)) ^ c₀ / δ + 51 ≤
      (2 * (c₀ : ℝ) + 51) * X ^ (c₀ + 1) := by
    have hLk : (0 : ℝ) ≤ ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) := by positivity
    have hpow : (((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ)) ^ c₀ ≤ X ^ c₀ :=
      pow_le_pow_left₀ hLk hK c₀
    have hdiv : 2 * (c₀ : ℝ) * (((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ)) ^ c₀ / δ ≤
        2 * (c₀ : ℝ) * X ^ c₀ * X := by
      have hrw : 2 * (c₀ : ℝ) * (((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ)) ^ c₀ / δ =
          2 * (c₀ : ℝ) * (((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ)) ^ c₀ * (1 / δ) := by
        field_simp
      rw [hrw]
      gcongr
    have h51 : (51 : ℝ) ≤ 51 * X ^ (c₀ + 1) := by nlinarith [hpowX (c₀ + 1)]
    have hexp : (2 * (c₀ : ℝ) + 51) * X ^ (c₀ + 1) =
        2 * (c₀ : ℝ) * X ^ c₀ * X + 51 * X ^ (c₀ + 1) := by
      rw [pow_succ]
      ring
    linarith
  -- the amplification factor
  have hinner : 1 + section5NormalizationBound h f *
      (2 * (c₀ : ℝ) * (((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ)) ^ c₀ / δ + 51) / s ≤
      (1 + prefixQueryNormConstant * (2 * (c₀ : ℝ) + 51) / s) * X ^ (21 + c₀) := by
    have hprod : section5NormalizationBound h f *
        (2 * (c₀ : ℝ) * (((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ)) ^ c₀ / δ + 51) ≤
        prefixQueryNormConstant * (2 * (c₀ : ℝ) + 51) * X ^ (21 + c₀) := by
      have hnn : (0 : ℝ) ≤ 2 * (c₀ : ℝ) * (((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ)) ^ c₀ / δ + 51 := by
        positivity
      calc section5NormalizationBound h f *
            (2 * (c₀ : ℝ) * (((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ)) ^ c₀ / δ + 51)
          ≤ (prefixQueryNormConstant * X ^ 20) * ((2 * (c₀ : ℝ) + 51) * X ^ (c₀ + 1)) := by
            apply mul_le_mul hN hslack hnn
            positivity
        _ = prefixQueryNormConstant * (2 * (c₀ : ℝ) + 51) * X ^ (21 + c₀) := by
            rw [show (21 + c₀) = 20 + (c₀ + 1) by omega, pow_add]
            ring
    have hone : (1 : ℝ) ≤ X ^ (21 + c₀) := hpowX _
    have hdiv : section5NormalizationBound h f *
        (2 * (c₀ : ℝ) * (((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ)) ^ c₀ / δ + 51) / s ≤
        prefixQueryNormConstant * (2 * (c₀ : ℝ) + 51) * X ^ (21 + c₀) / s := by
      gcongr
    have hexp : (1 + prefixQueryNormConstant * (2 * (c₀ : ℝ) + 51) / s) * X ^ (21 + c₀) =
        X ^ (21 + c₀) + prefixQueryNormConstant * (2 * (c₀ : ℝ) + 51) * X ^ (21 + c₀) / s := by
      field_simp
    linarith
  have hbase : (0 : ℝ) ≤ 1 + section5NormalizationBound h f *
      (2 * (c₀ : ℝ) * (((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ)) ^ c₀ / δ + 51) / s := by
    have hnn : (0 : ℝ) ≤ 2 * (c₀ : ℝ) * (((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ)) ^ c₀ / δ + 51 := by
      positivity
    have : (0 : ℝ) ≤ section5NormalizationBound h f *
        (2 * (c₀ : ℝ) * (((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ)) ^ c₀ / δ + 51) / s := by
      positivity
    linarith
  have hpowamp : (1 + section5NormalizationBound h f *
        (2 * (c₀ : ℝ) * (((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ)) ^ c₀ / δ + 51) / s) ^
        PCP.DinurReingold.hitterDegExp ≤
      (1 + prefixQueryNormConstant * (2 * (c₀ : ℝ) + 51) / s) ^ PCP.DinurReingold.hitterDegExp *
        X ^ ((21 + c₀) * PCP.DinurReingold.hitterDegExp) := by
    calc (1 + section5NormalizationBound h f *
          (2 * (c₀ : ℝ) * (((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ)) ^ c₀ / δ + 51) / s) ^
          PCP.DinurReingold.hitterDegExp
        ≤ ((1 + prefixQueryNormConstant * (2 * (c₀ : ℝ) + 51) / s) * X ^ (21 + c₀)) ^
            PCP.DinurReingold.hitterDegExp := pow_le_pow_left₀ hbase hinner _
      _ = (1 + prefixQueryNormConstant * (2 * (c₀ : ℝ) + 51) / s) ^ PCP.DinurReingold.hitterDegExp *
            X ^ ((21 + c₀) * PCP.DinurReingold.hitterDegExp) := by
          rw [mul_pow, ← pow_mul]
  -- the block-length factor
  have hblock : 153 * ((f : ℝ) + (PCP.BGHSV04.eccBlockLength f : ℝ)) ≤
      153 * ((1 + _root_.Codes.Spielman.spielmanECCFamily.expansion : ℕ) : ℝ) * X := by
    have hecc : (PCP.BGHSV04.eccBlockLength f : ℝ) ≤
        (_root_.Codes.Spielman.spielmanECCFamily.expansion : ℝ) * (f : ℝ) := by
      exact_mod_cast eccBlockLength_le f
    have hcast : ((1 + _root_.Codes.Spielman.spielmanECCFamily.expansion : ℕ) : ℝ) =
        1 + (_root_.Codes.Spielman.spielmanECCFamily.expansion : ℝ) := by push_cast; ring
    have hEnn : (0 : ℝ) ≤ (_root_.Codes.Spielman.spielmanECCFamily.expansion : ℝ) := by positivity
    have hfnn : (0 : ℝ) ≤ (f : ℝ) := by positivity
    rw [hcast]
    nlinarith
  unfold constSoundnessQueryBound
  have hBpos : (0 : ℝ) ≤ (PCP.DinurReingold.hitterDegBase : ℝ) := by positivity
  have hampnn : (0 : ℝ) ≤ (1 + section5NormalizationBound h f *
      (2 * (c₀ : ℝ) * (((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ)) ^ c₀ / δ + 51) / s) ^
      PCP.DinurReingold.hitterDegExp := by positivity
  have hblocknn : (0 : ℝ) ≤ 153 * ((f : ℝ) + (PCP.BGHSV04.eccBlockLength f : ℝ)) := by positivity
  have hRnn : (0 : ℝ) ≤ (1 + prefixQueryNormConstant * (2 * (c₀ : ℝ) + 51) / s) ^
      PCP.DinurReingold.hitterDegExp * X ^ ((21 + c₀) * PCP.DinurReingold.hitterDegExp) := by positivity
  calc (PCP.DinurReingold.hitterDegBase : ℝ) *
        (1 + section5NormalizationBound h f *
          (2 * (c₀ : ℝ) * (((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ)) ^ c₀ / δ + 51) / s) ^
          PCP.DinurReingold.hitterDegExp *
        (153 * ((f : ℝ) + (PCP.BGHSV04.eccBlockLength f : ℝ)))
      ≤ (PCP.DinurReingold.hitterDegBase : ℝ) *
          ((1 + prefixQueryNormConstant * (2 * (c₀ : ℝ) + 51) / s) ^ PCP.DinurReingold.hitterDegExp *
            X ^ ((21 + c₀) * PCP.DinurReingold.hitterDegExp)) *
          (153 * ((1 + _root_.Codes.Spielman.spielmanECCFamily.expansion : ℕ) : ℝ) * X) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hpowamp hBpos) hblock hblocknn
        positivity
    _ = ((PCP.DinurReingold.hitterDegBase : ℝ) * 153 *
          ((1 + _root_.Codes.Spielman.spielmanECCFamily.expansion : ℕ) : ℝ) *
          (1 + prefixQueryNormConstant * (2 * (c₀ : ℝ) + 51) / s) ^ PCP.DinurReingold.hitterDegExp) *
        X ^ ((21 + c₀) * PCP.DinurReingold.hitterDegExp + 1) := by
        rw [pow_succ]
        ring

/-- **The query clause of Theorem 2.5.**  Whenever the field width, the logarithm of the CSP input
length and the reciprocal proximity are all bounded by `a · Λ`, the Section 5 query count is at
most `cq · Λ ^ dq` with `cq` and `dq` depending only on `c₀`, `a` and the caller's soundness `s`. -/
theorem exists_prefixQueryBound (c₀ a : ℕ) (hc₀ : 0 < c₀) (s : ℝ) (hs0 : 0 < s) :
    ∃ cq dq : ℕ, 0 < cq ∧ ∀ (h f K Λ q : ℕ) (δ : ℝ), 0 < δ →
      h ≤ f → f + 1 ≤ a * Λ → Nat.log 2 (K + 1) + 1 ≤ a * Λ →
      1 / δ ≤ ((a * Λ : ℕ) : ℝ) →
      (q : ℝ) ≤ constSoundnessQueryBound c₀ h f K δ s →
        q ≤ cq * Λ ^ dq := by
  classical
  set C : ℝ := (PCP.DinurReingold.hitterDegBase : ℝ) * 153 *
    ((1 + _root_.Codes.Spielman.spielmanECCFamily.expansion : ℕ) : ℝ) *
    (1 + prefixQueryNormConstant * (2 * (c₀ : ℝ) + 51) / s) ^ PCP.DinurReingold.hitterDegExp with hC
  set dq := (21 + c₀) * PCP.DinurReingold.hitterDegExp + 1 with hdq
  have hCnn : (0 : ℝ) ≤ C := by
    rw [hC]
    have h1 : (0 : ℝ) ≤ 1 + prefixQueryNormConstant * (2 * (c₀ : ℝ) + 51) / s := by
      have : (0 : ℝ) ≤ prefixQueryNormConstant * (2 * (c₀ : ℝ) + 51) / s := by positivity
      linarith
    positivity
  refine ⟨⌈C * (a : ℝ) ^ dq⌉₊ + 1, dq, by omega, ?_⟩
  intro h f K Λ q δ hδ hhf hfX hKX hδX hq
  set X : ℝ := ((a * Λ : ℕ) : ℝ) with hX
  have hXcast : X = (a : ℝ) * (Λ : ℝ) := by rw [hX]; push_cast; ring
  have hfX' : (f : ℝ) + 1 ≤ X := by
    rw [hX]
    exact_mod_cast hfX
  have hX1 : 1 ≤ X := by
    have : (0 : ℝ) ≤ (f : ℝ) := by positivity
    linarith
  have hhR : (h : ℝ) ≤ (f : ℝ) := by exact_mod_cast hhf
  have hKR : ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) ≤ X := by
    rw [hX]
    exact_mod_cast hKX
  have hmain := constSoundnessQueryBound_le_pow hc₀ hs0 hδ hX1 hhR hfX' hKR hδX
  have hpow : X ^ dq = (a : ℝ) ^ dq * (Λ : ℝ) ^ dq := by rw [hXcast, mul_pow]
  have hΛnn : (0 : ℝ) ≤ (Λ : ℝ) ^ dq := by positivity
  have hstep : (q : ℝ) ≤ (C * (a : ℝ) ^ dq) * (Λ : ℝ) ^ dq := by
    calc (q : ℝ) ≤ C * X ^ dq := hq.trans hmain
      _ = (C * (a : ℝ) ^ dq) * (Λ : ℝ) ^ dq := by rw [hpow]; ring
  have hceil : C * (a : ℝ) ^ dq ≤ ((⌈C * (a : ℝ) ^ dq⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have h1 : (C * (a : ℝ) ^ dq) * (Λ : ℝ) ^ dq ≤
      ((⌈C * (a : ℝ) ^ dq⌉₊ : ℕ) : ℝ) * (Λ : ℝ) ^ dq :=
    mul_le_mul_of_nonneg_right hceil hΛnn
  have h2 : ((⌈C * (a : ℝ) ^ dq⌉₊ : ℕ) : ℝ) * (Λ : ℝ) ^ dq ≤
      (((⌈C * (a : ℝ) ^ dq⌉₊ + 1 : ℕ)) : ℝ) * (Λ : ℝ) ^ dq := by
    have hle : ((⌈C * (a : ℝ) ^ dq⌉₊ : ℕ) : ℝ) ≤ (((⌈C * (a : ℝ) ^ dq⌉₊ + 1 : ℕ)) : ℝ) := by
      push_cast
      linarith
    exact mul_le_mul_of_nonneg_right hle hΛnn
  have hfinal : (q : ℝ) ≤ (((⌈C * (a : ℝ) ^ dq⌉₊ + 1) * Λ ^ dq : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hfinal

end PCP.BGHSV05
