import Invariance.FKMW.CDF.BothEndpoints
import Invariance.FKMW.CDF.VarianceLowerBound
open Finset

/-!
# Corollary 5.11 (CDF distance) in the paper's form

`cor_cdf_distance` is Corollary 5.11 of Filmus, Kindler, Mossel and Wimmer, *Invariance principle
on the slice* (CCC 2016), in corrected form: for `f` of degree at most `d` on the slice with
variance exactly `1` and influences at most `τ`, the CDFs of `f` under the slice measure `ν_{pn}`
and under `π ∈ {𝒢_p, μ_p}` differ by at most `ε` as soon as `τ ≤ (Y_p d^Y)^{-d} ε^{Yd}` and
`n ≥ (Y_p d^Y)^d / ε^{Yd}`.

**Correction to the paper** (`ERRATA.md` E128). The paper's statement has `(Y_p d)^{-d}`. Its
proof takes `η = c_p (ε/d)^d` in the Lévy-distance corollary, whose hypothesis is
`τ ≤ X_p^{-d} η^X`; that threshold is `(X_p d^X)^{-d} · c ε^{Xd}`, with `X = 240` here. For large
`d` the printed threshold `(Y_p d)^{-d}` is larger than what the proof supplies, so the proved
statement has `d^Y` in place of `d`.
-/

namespace Invariance.FKMW

-- The paper-form comparison uses fixed integral powers of 240.
set_option maxRecDepth 8192

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

/-! ### Auxiliary lemmas -/

/-- `Var = 1` forces `d ≥ 1`: a harmonic function of degree `0` is constant. -/
lemma one_le_degree_of_var_eq_one
    {n r : ℕ} (hn_pos : 0 < n)
    (f : Slice n r → ℝ) (d : ℕ)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 = 1) : 1 ≤ d := by
  classical
  by_contra hd
  have hd0 : d = 0 := by omega
  subst hd0
  have hr_pos : 0 < r := hr_pos_of_hp_pos (n := n) (r := r) (p := p) hn_pos hp hp_pos
  have hr_lt_n : r < n := hr_lt_n_of_hp_lt_one (n := n) (r := r) (p := p) hn_pos hp hp_lt_one
  have : Nonempty (Slice n r) := ⟨⟨baseSet n r, _root_.Slice.Fourier.baseSet_card n r hr_pos hr_lt_n⟩⟩
  have hconst : ∀ S, f S = avg f := by
    intro S
    have hc := congrFun (degreeProj_sum_eq hr_pos hr_lt_n f) S
    rw [← hc, Finset.sum_eq_single 0]
    · simpa using congrFun (SpectralUtils.degreeProj_zero_eq_avg hr_pos hr_lt_n f) S
    · intro s _ hs0
      have := hdeg s (Nat.pos_of_ne_zero hs0)
      simp [this]
    · intro h0
      exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h0
  have hsq : (fun S : Slice n r => f S ^ 2) = fun _ => (avg f) ^ 2 := by
    funext S
    rw [hconst S]
  rw [hsq, Probability.avg_const] at hVar
  norm_num at hVar

lemma eta_facts (c ε : ℝ) (d : ℕ) (hd : 1 ≤ d) (hc : 0 ≤ c) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    0 < (ε / (2 * (c * d + 1))) ^ d / 5 ∧ (ε / (2 * (c * d + 1))) ^ d / 5 < 1 / 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hden : (0 : ℝ) < 2 * (c * d + 1) := by positivity
  set t : ℝ := ε / (2 * (c * d + 1)) with ht
  have ht_pos : 0 < t := div_pos hε hden
  have ht_le : t ≤ ε / 2 := by
    rw [ht, div_le_div_iff₀ hden (by norm_num)]
    nlinarith [mul_nonneg hc hd0.le]
  have htd : t ^ d ≤ t := pow_le_of_le_one ht_pos.le (by linarith) (by omega)
  refine ⟨by positivity, ?_⟩
  linarith

lemma eta_bound (c ε v : ℝ) (d : ℕ) (hd : 1 ≤ d) (hc : 0 ≤ c) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hv : 1 / 2 ≤ v) :
    c * d * ((((5 * ((ε / (2 * (c * d + 1))) ^ d / 5)) / Real.sqrt v) / 2) ^ (1 / (d : ℝ))) +
      5 * ((ε / (2 * (c * d + 1))) ^ d / 5) ≤ ε := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hden : (0 : ℝ) < 2 * (c * d + 1) := by positivity
  set t : ℝ := ε / (2 * (c * d + 1)) with ht
  have ht_pos : 0 < t := div_pos hε hden
  have ht_le : t ≤ ε / 2 := by
    rw [ht, div_le_div_iff₀ hden (by norm_num)]
    nlinarith [mul_nonneg hc hd0.le]
  have ht_lt1 : t ≤ 1 := by linarith
  have h5 : 5 * (t ^ d / 5) = t ^ d := by ring
  rw [h5]
  have hsq : (1 / 2 : ℝ) ≤ Real.sqrt v := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hsqpos : (0 : ℝ) < Real.sqrt v := by linarith
  have hbase : t ^ d / Real.sqrt v / 2 ≤ t ^ d := by
    have : t ^ d / Real.sqrt v ≤ 2 * t ^ d := by
      rw [div_le_iff₀ hsqpos]
      have : 0 ≤ t ^ d := by positivity
      nlinarith
    linarith
  have hbase0 : 0 ≤ t ^ d / Real.sqrt v / 2 := by positivity
  have hpow : (t ^ d / Real.sqrt v / 2) ^ (1 / (d : ℝ)) ≤ t := by
    calc (t ^ d / Real.sqrt v / 2) ^ (1 / (d : ℝ)) ≤ (t ^ d) ^ (1 / (d : ℝ)) :=
          Real.rpow_le_rpow hbase0 hbase (by positivity)
      _ = t := by
          rw [one_div, Real.pow_rpow_inv_natCast ht_pos.le (by omega)]
  have htd : t ^ d ≤ t := pow_le_of_le_one ht_pos.le ht_lt1 (by omega)
  have hmain : c * d * t ≤ ε / 2 := by
    have : c * d * t = c * d * ε / (2 * (c * d + 1)) := by rw [ht]; ring
    rw [this, div_le_div_iff₀ hden (by norm_num)]
    nlinarith [mul_nonneg hc hd0.le, mul_pos hε hd0]
  have : c * d * ((t ^ d / Real.sqrt v / 2) ^ (1 / (d : ℝ))) ≤ c * d * t :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  linarith

lemma key_ineq (c L Yp : ℝ) (d : ℕ) (hd : 1 ≤ d) (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hYp : L * (2 * (c + 1)) ^ 240 * 5 ^ 240 ≤ Yp) :
    L ^ d * 5 ^ 240 * (2 * (c * d + 1)) ^ (240 * d) ≤ (Yp * (d : ℝ) ^ 240) ^ d := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 2 * (c * d + 1) ≤ 2 * (c + 1) * d := by nlinarith
  have hQ : (2 * (c * d + 1)) ^ (240 * d) ≤ (2 * (c + 1) * d) ^ (240 * d) :=
    pow_le_pow_left₀ (by positivity) h1 _
  have h2 : (2 * (c + 1) * (d : ℝ)) ^ (240 * d) =
      (2 * (c + 1)) ^ (240 * d) * (d : ℝ) ^ (240 * d) := mul_pow _ _ _
  have h5 : (5 : ℝ) ^ 240 ≤ 5 ^ (240 * d) :=
    pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have hA : (L * (2 * (c + 1)) ^ 240 * 5 ^ 240 * (d : ℝ) ^ 240) ^ d ≤ (Yp * (d : ℝ) ^ 240) ^ d :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hYp (by positivity)) _
  have hexp : (L * (2 * (c + 1)) ^ 240 * 5 ^ 240 * (d : ℝ) ^ 240) ^ d =
      L ^ d * (2 * (c + 1)) ^ (240 * d) * 5 ^ (240 * d) * (d : ℝ) ^ (240 * d) := by
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  refine le_trans ?_ hA
  rw [hexp]
  calc L ^ d * 5 ^ 240 * (2 * (c * d + 1)) ^ (240 * d)
      ≤ L ^ d * 5 ^ 240 * ((2 * (c + 1)) ^ (240 * d) * (d : ℝ) ^ (240 * d)) := by
        rw [← h2]
        exact mul_le_mul_of_nonneg_left hQ (by positivity)
    _ ≤ L ^ d * 5 ^ (240 * d) * ((2 * (c + 1)) ^ (240 * d) * (d : ℝ) ^ (240 * d)) := by
        have : 0 ≤ L ^ d := by positivity
        have h0 : 0 ≤ (2 * (c + 1)) ^ (240 * d) * (d : ℝ) ^ (240 * d) := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 this) h0
    _ = L ^ d * (2 * (c + 1)) ^ (240 * d) * 5 ^ (240 * d) * (d : ℝ) ^ (240 * d) := by ring

lemma regime_arith (c L Yp ε τ n : ℝ) (d : ℕ) (hd : 1 ≤ d) (hc : 0 ≤ c) (hL : 0 < L) (hε : 0 < ε)
    (hYp : L * (2 * (c + 1)) ^ 240 * 5 ^ 240 ≤ Yp) (η : ℝ)
    (hη : η = (ε / (2 * (c * d + 1))) ^ d / 5)
    (hτ : τ ≤ (Yp * (d : ℝ) ^ (240 : ℝ)) ^ (-(d : ℝ)) * ε ^ ((240 : ℝ) * (d : ℝ)))
    (hn : (Yp * (d : ℝ) ^ (240 : ℝ)) ^ (d : ℝ) / ε ^ ((240 : ℝ) * (d : ℝ)) ≤ n) :
    τ ≤ L ^ (-(d : ℝ)) * η ^ (240 : ℝ) ∧ L ^ (d : ℝ) / η ^ (240 : ℝ) ≤ n := by
  have hK := key_ineq c L Yp d hd hc hL.le hYp
  have hden : (0 : ℝ) < 2 * (c * d + 1) := by positivity
  have hYp_pos : 0 < Yp := lt_of_lt_of_le (by positivity) hYp
  have e1 : (d : ℝ) ^ (240 : ℝ) = (d : ℝ) ^ (240 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  have e2 : (Yp * (d : ℝ) ^ (240 : ℕ)) ^ (d : ℝ) = (Yp * (d : ℝ) ^ (240 : ℕ)) ^ d :=
    Real.rpow_natCast _ d
  have e3 : (Yp * (d : ℝ) ^ (240 : ℕ)) ^ (-(d : ℝ)) = ((Yp * (d : ℝ) ^ (240 : ℕ)) ^ d)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have e4 : ε ^ ((240 : ℝ) * (d : ℝ)) = ε ^ (240 * d) := by
    rw [← Real.rpow_natCast]; norm_num
  have e5 : L ^ (-(d : ℝ)) = (L ^ d)⁻¹ := by
    rw [Real.rpow_neg hL.le, Real.rpow_natCast]
  have e6 : L ^ (d : ℝ) = L ^ d := Real.rpow_natCast _ d
  have e7 : η ^ (240 : ℝ) = ε ^ (240 * d) / ((2 * (c * d + 1)) ^ (240 * d) * 5 ^ 240) := by
    have : η ^ (240 : ℝ) = η ^ (240 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
    rw [this, hη, div_pow, ← pow_mul, div_pow, mul_comm d 240, div_div]
  rw [e1, e3, e4] at hτ
  rw [e1, e2, e4] at hn
  rw [e5, e6, e7]
  have hE : 0 < ε ^ (240 * d) := by positivity
  have hW : 0 < L ^ d * 5 ^ 240 * (2 * (c * d + 1)) ^ (240 * d) := by positivity
  constructor
  · refine le_trans hτ ?_
    have h1 : ((Yp * (d : ℝ) ^ (240 : ℕ)) ^ d)⁻¹ * ε ^ (240 * d) =
        ε ^ (240 * d) / ((Yp * (d : ℝ) ^ (240 : ℕ)) ^ d) := by ring
    rw [h1]
    have h2 : (L ^ d)⁻¹ * (ε ^ (240 * d) / ((2 * (c * d + 1)) ^ (240 * d) * 5 ^ 240)) =
        ε ^ (240 * d) / (L ^ d * 5 ^ 240 * (2 * (c * d + 1)) ^ (240 * d)) := by
      field_simp
    rw [h2]
    exact div_le_div_of_nonneg_left hE.le hW hK
  · refine le_trans ?_ hn
    have h3 : L ^ d / (ε ^ (240 * d) / ((2 * (c * d + 1)) ^ (240 * d) * 5 ^ 240)) =
        L ^ d * 5 ^ 240 * (2 * (c * d + 1)) ^ (240 * d) / ε ^ (240 * d) := by
      field_simp
    rw [h3]
    exact div_le_div_of_nonneg_right hK hE.le

lemma n_large_of_regime (q Yp ε n : ℝ) (d : ℕ) (hd : 1 ≤ d) (hq : 0 < q) (hq1 : q ≤ 1)
    (hYp : 8 / q ≤ Yp) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hn : (Yp * (d : ℝ) ^ (240 : ℝ)) ^ (d : ℝ) / ε ^ ((240 : ℝ) * (d : ℝ)) ≤ n) :
    (n : ℝ) ≥ 8 * (d : ℝ) ^ 2 / q := by
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h8 : (8 : ℝ) ≤ 8 / q := by
    rw [le_div_iff₀ hq]; nlinarith
  have hYp1 : (1 : ℝ) ≤ Yp := by linarith
  have e1 : (d : ℝ) ^ (240 : ℝ) = (d : ℝ) ^ (240 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  have e2 : (Yp * (d : ℝ) ^ (240 : ℕ)) ^ (d : ℝ) = (Yp * (d : ℝ) ^ (240 : ℕ)) ^ d :=
    Real.rpow_natCast _ d
  have e4 : ε ^ ((240 : ℝ) * (d : ℝ)) = ε ^ (240 * d) := by
    rw [← Real.rpow_natCast]; norm_num
  rw [e1, e2, e4] at hn
  have hE : 0 < ε ^ (240 * d) := by positivity
  have hE1 : ε ^ (240 * d) ≤ 1 := pow_le_one₀ hε.le (by linarith)
  have hd240 : (1 : ℝ) ≤ (d : ℝ) ^ 240 := one_le_pow₀ hdr
  have hbase : (1 : ℝ) ≤ Yp * (d : ℝ) ^ 240 := by nlinarith
  have hR : Yp * (d : ℝ) ^ 240 ≤ (Yp * (d : ℝ) ^ 240) ^ d :=
    le_self_pow₀ hbase (by omega)
  have hRE : (Yp * (d : ℝ) ^ 240) ^ d ≤ (Yp * (d : ℝ) ^ 240) ^ d / ε ^ (240 * d) := by
    rw [le_div_iff₀ hE]
    have : 0 ≤ (Yp * (d : ℝ) ^ 240) ^ d := by positivity
    nlinarith
  have hd2 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 240 := pow_le_pow_right₀ hdr (by norm_num)
  have hstep : 8 / q * (d : ℝ) ^ 2 ≤ Yp * (d : ℝ) ^ 240 := by
    have h0 : 0 ≤ 8 / q := by positivity
    calc 8 / q * (d : ℝ) ^ 2 ≤ 8 / q * (d : ℝ) ^ 240 := mul_le_mul_of_nonneg_left hd2 h0
      _ ≤ Yp * (d : ℝ) ^ 240 := mul_le_mul_of_nonneg_right hYp (by positivity)
  have : 8 * (d : ℝ) ^ 2 / q = 8 / q * (d : ℝ) ^ 2 := by ring
  rw [ge_iff_le, this]
  linarith

/-- **Corollary 5.11** (CDF distance), corrected form. For `0 < p < 1` there are constants
`Y_p, Y > 0` such that the following holds. Let `p = r/n`, let `f` on the slice have degree at most
`d`, variance `1` and all influences at most `τ`, and let `0 < ε < 1/2` with
`τ ≤ (Y_p d^Y)^{-d} ε^{Yd}` and `n ≥ (Y_p d^Y)^d / ε^{Yd}`. Then for both endpoints
`π ∈ {𝒢_p, μ_p}` and every `σ`, the CDFs of `f` under the slice measure and under `π` differ at `σ`
by at most `ε`. -/
theorem cor_cdf_distance
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    ∃ Yp Y : ℝ, 0 < Yp ∧ 0 < Y ∧
      ∀ {n r : ℕ}, r ≤ n → 0 < n →
        ∀ (f : Slice n r → ℝ) (d : ℕ), d ≤ harmonicExtensionDegree f →
        (∀ s : ℕ, d < s → degreeProj s f = 0) →
        p = (r : ℝ) / n →
        ∀ (τslice : ℝ),
        avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 = 1 →
        (∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice) →
        ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        τslice ≤ (Yp * (d : ℝ) ^ Y) ^ (-(d : ℝ)) * ε ^ (Y * (d : ℝ)) →
        (Yp * (d : ℝ) ^ Y) ^ (d : ℝ) / ε ^ (Y * (d : ℝ)) ≤ (n : ℝ) →
        ∀ ep : Endpoint, ∀ σ : ℝ,
          |avg (fun S : Slice n r => cdfIndicator σ (f S)) -
              endpointMean (n := n) (r := r) ep p f (cdfIndicator σ)| ≤ ε := by
  classical
  have hc : 0 ≤ Gaussian.CarberyWright.cwConst := Gaussian.CarberyWright.cwConst_nonneg
  have hL : 0 < levyXp p := levyXp_pos p
  have hq : 0 < p * (1 - p) := mul_pos hp_pos (by linarith)
  have hq1 : p * (1 - p) ≤ 1 := by nlinarith
  refine ⟨levyXp p * (2 * (Gaussian.CarberyWright.cwConst + 1)) ^ 240 * 5 ^ 240 +
      8 / (p * (1 - p)), 240, by positivity, by norm_num, ?_⟩
  intro n r hrn hn_pos f d hd hdeg hp τslice hVar h_low_influence ε hε hε2 hτ hn ep σ
  have hd1 : 1 ≤ d :=
    one_le_degree_of_var_eq_one hn_pos f d hdeg p hp hp_pos hp_lt_one hVar
  have hYp1 : levyXp p * (2 * (Gaussian.CarberyWright.cwConst + 1)) ^ 240 * 5 ^ 240 ≤
      levyXp p * (2 * (Gaussian.CarberyWright.cwConst + 1)) ^ 240 * 5 ^ 240 +
        8 / (p * (1 - p)) := le_add_of_nonneg_right (by positivity)
  have hYp2 : 8 / (p * (1 - p)) ≤ levyXp p * (2 * (Gaussian.CarberyWright.cwConst + 1)) ^ 240 *
      5 ^ 240 + 8 / (p * (1 - p)) := le_add_of_nonneg_left (by positivity)
  have hnlarge := n_large_of_regime (p * (1 - p)) _ ε n d hd1 hq hq1 hYp2 hε hε2 hn
  have hvar_ge := gaussianVar_scaledHarmonicPoly_ge_half hn_pos f d hd hdeg p hp hp_pos
    hp_lt_one hnlarge hVar.ge
  obtain ⟨hη_pos, hη_lt⟩ := eta_facts Gaussian.CarberyWright.cwConst ε d hd1 hc hε hε2
  obtain ⟨hτ', hn'⟩ := regime_arith Gaussian.CarberyWright.cwConst (levyXp p) _ ε τslice n d hd1 hc
    hL hε hYp1 _ rfl hτ hn
  have hexp := cor_cdf_distance_explicit_of_carberyWright (n := n) (r := r) hrn hn_pos f d
    (Nat.pos_of_ne_zero (by omega)) hd hdeg p hp hp_pos hp_lt_one τslice hVar.le h_low_influence
    _ hη_pos hη_lt hτ' hn' (lt_of_lt_of_le (by norm_num) hvar_ge) ep σ
  exact le_trans hexp (eta_bound Gaussian.CarberyWright.cwConst ε _ d hd1 hc hε hε2 hvar_ge)

end

end

end

end Invariance.FKMW
