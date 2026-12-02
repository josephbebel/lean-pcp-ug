import Invariance.FKMW.Regime.DeltaBounds
import Invariance.FKMW.Sigma.Powers
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Finset

/-!
# `√sigmaPaper` under the regime hypotheses with `K = 120`

`sqrt_sigmaPaper_le_two_rpow_one_fifth_mul_delta_of_paperRegime_K120`: if `τ ≤ Ip^{-d} δ^{120}`,
`n ≥ Ip^d / δ^{120}`, `Ip ≥ 1`, `2 ρ_p^{1/5} ≤ Ip^{1/60}`, `0 < δ ≤ 1` and `n, d > 0`, then
`√(sigmaPaper p d τ n) ≤ 2^{1/5} δ`. It is used to bound the cutoff tail term
`√(σ³/64) / σ = √σ / 8` in terms of `δ`.

The invariance theorem (Theorem 5.8 of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the
slice*) asserts the existence of some constants `I_p, K`, so `K` may be fixed large; `K = 120` makes
the powers of `δ` integral after taking the `1/12` and `1/24` powers that appear in `sigmaPaper`
(`δ^{120/12} = δ^{10}`, `δ^{120/24} = δ^5`).
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open CubeGaussian

/-- If `τ ≤ Ip^{-d} δ^{120}`, `Ip^d / δ^{120} ≤ n`, `Ip ≥ 1`, `2 ρ_p^{1/5} ≤ Ip^{1/60}`,
`0 < δ ≤ 1`, `τ ≥ 0` and `n, d > 0`, then `√(sigmaPaper p d τ n) ≤ 2^{1/5} δ`. -/
lemma sqrt_sigmaPaper_le_two_rpow_one_fifth_mul_delta_of_paperRegime_K120
    {p τ δ Ip : ℝ} {n d : ℕ}
    (hn_pos : 0 < n) (hd_pos : 0 < d)
    (hτ_nonneg : 0 ≤ τ)
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hIp_big : (2 : ℝ) * (replaceOnK p) ^ ((1 : ℝ) / 5) ≤ Ip ^ ((1 : ℝ) / 60))
    (hτ : τ ≤ Ip ^ (-(d : ℝ)) * δ ^ (120 : ℝ))
    (hn : Ip ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ)) :
    Real.sqrt (Invariance.FKMW.sigmaPaper p d τ n) ≤ (2 : ℝ) ^ ((1 : ℝ) / 5) * δ := by
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
  have hIp_nonneg : 0 ≤ Ip := le_trans (by norm_num : (0 : ℝ) ≤ (1 : ℝ)) hIp_ge_one
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_nonneg : 0 ≤ (n : ℝ) := hn0.le
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.succ_le_iff.2 hd_pos)

  -- `s := τ^(1/12) + n^(-1/24)`.
  set s : ℝ := τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)
  have hs_nonneg : 0 ≤ s := by
    have hτr : 0 ≤ τ ^ ((1 : ℝ) / 12) := Real.rpow_nonneg hτ_nonneg _
    have hnr : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 24) := Real.rpow_nonneg hn_nonneg _
    simpa [s] using add_nonneg hτr hnr

  -- `τ^(1/12) ≤ Ip^(-d/24) * δ^5`.
  have hτ12_le : τ ^ ((1 : ℝ) / 12) ≤ Ip ^ (-(d : ℝ) / 24) * δ ^ (5 : ℝ) := by
    have hexp_nonneg : 0 ≤ ((1 : ℝ) / 12) := by norm_num
    have hτ12 :
        τ ^ ((1 : ℝ) / 12) ≤ (Ip ^ (-(d : ℝ)) * δ ^ (120 : ℝ)) ^ ((1 : ℝ) / 12) :=
      Real.rpow_le_rpow hτ_nonneg hτ hexp_nonneg
    have hsimp :
        (Ip ^ (-(d : ℝ)) * δ ^ (120 : ℝ)) ^ ((1 : ℝ) / 12) =
          Ip ^ (-(d : ℝ) / 12) * δ ^ (10 : ℝ) := by
      have ha : 0 ≤ Ip ^ (-(d : ℝ)) := Real.rpow_nonneg hIp_nonneg _
      have hb : 0 ≤ δ ^ (120 : ℝ) := Real.rpow_nonneg hδ_nonneg _
      calc
        (Ip ^ (-(d : ℝ)) * δ ^ (120 : ℝ)) ^ ((1 : ℝ) / 12)
            = (Ip ^ (-(d : ℝ))) ^ ((1 : ℝ) / 12) * (δ ^ (120 : ℝ)) ^ ((1 : ℝ) / 12) := by
                simpa using
                  (Real.mul_rpow (x := Ip ^ (-(d : ℝ))) (y := δ ^ (120 : ℝ)) (z := ((1 : ℝ) / 12)) ha hb)
        _ = Ip ^ (-(d : ℝ) / 12) * δ ^ (10 : ℝ) := by
              have hIp' : (Ip ^ (-(d : ℝ))) ^ ((1 : ℝ) / 12) = Ip ^ (-(d : ℝ) / 12) := by
                calc
                  (Ip ^ (-(d : ℝ))) ^ ((1 : ℝ) / 12) = Ip ^ ((-(d : ℝ)) * ((1 : ℝ) / 12)) := by
                        simpa using (Real.rpow_mul (x := Ip) hIp_nonneg (-(d : ℝ)) ((1 : ℝ) / 12)).symm
                  _ = Ip ^ (-(d : ℝ) / 12) := by
                        have : (-(d : ℝ)) * ((1 : ℝ) / 12) = (-(d : ℝ) / 12) := by ring_nf
                        simpa using congrArg (fun t => Ip ^ t) this
              have hδ' : (δ ^ (120 : ℝ)) ^ ((1 : ℝ) / 12) = δ ^ (10 : ℝ) := by
                calc
                  (δ ^ (120 : ℝ)) ^ ((1 : ℝ) / 12) = δ ^ ((120 : ℝ) * ((1 : ℝ) / 12)) := by
                        simpa using (Real.rpow_mul (x := δ) hδ_nonneg (120 : ℝ) ((1 : ℝ) / 12)).symm
                  _ = δ ^ (10 : ℝ) := by
                        have : (120 : ℝ) * ((1 : ℝ) / 12) = (10 : ℝ) := by norm_num
                        simpa using congrArg (fun t => δ ^ t) this
              rw [hIp', hδ']
    have hδ10_le_δ5 : δ ^ (10 : ℝ) ≤ δ ^ (5 : ℝ) := by
      have : (5 : ℝ) ≤ (10 : ℝ) := by norm_num
      exact Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le_one this
    have hIp12_le_Ip24 : Ip ^ (-(d : ℝ) / 12) ≤ Ip ^ (-(d : ℝ) / 24) := by
      have hexp_le : (-(d : ℝ) / 12) ≤ (-(d : ℝ) / 24) := by nlinarith
      exact Real.rpow_le_rpow_of_exponent_le hIp_ge_one hexp_le
    calc
      τ ^ ((1 : ℝ) / 12) ≤ (Ip ^ (-(d : ℝ)) * δ ^ (120 : ℝ)) ^ ((1 : ℝ) / 12) := hτ12
      _ = Ip ^ (-(d : ℝ) / 12) * δ ^ (10 : ℝ) := hsimp
      _ ≤ Ip ^ (-(d : ℝ) / 12) * δ ^ (5 : ℝ) := by gcongr
      _ ≤ Ip ^ (-(d : ℝ) / 24) * δ ^ (5 : ℝ) := by gcongr

  -- `n^(-1/24) ≤ Ip^(-d/24) * δ^5`.
  have hn24_le : (n : ℝ) ^ (-(1 : ℝ) / 24) ≤ Ip ^ (-(d : ℝ) / 24) * δ ^ (5 : ℝ) := by
    have hIp_pos : 0 < Ip := lt_of_lt_of_le (by norm_num) hIp_ge_one
    have ha_pos : 0 < (Ip ^ (d : ℝ) / δ ^ (120 : ℝ) : ℝ) :=
      div_pos (Real.rpow_pos_of_pos hIp_pos _) (Real.rpow_pos_of_pos hδ_pos _)
    have hn_ge : (Ip ^ (d : ℝ) / δ ^ (120 : ℝ) : ℝ) ≤ (n : ℝ) := by simpa using hn
    have hinv :
        (n : ℝ)⁻¹ ≤ (δ ^ (120 : ℝ)) / (Ip ^ (d : ℝ)) := by
      have h := one_div_le_one_div_of_le ha_pos hn_ge
      simpa [one_div, inv_div, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h
    have hn_term : (n : ℝ) ^ (-(1 : ℝ) / 24) = (n : ℝ)⁻¹ ^ ((1 : ℝ) / 24) := by
      have : (-(1 : ℝ) / 24) = -((1 : ℝ) / 24) := by ring_nf
      simpa [this] using (Real.rpow_neg_eq_inv_rpow (n : ℝ) ((1 : ℝ) / 24))
    have hmono :=
      Real.rpow_le_rpow (inv_nonneg.2 hn_nonneg) hinv (by norm_num : 0 ≤ ((1 : ℝ) / 24))
    have hR :
        ((δ ^ (120 : ℝ)) / (Ip ^ (d : ℝ))) ^ ((1 : ℝ) / 24) =
          Ip ^ (-(d : ℝ) / 24) * δ ^ (5 : ℝ) := by
      have hδ120_nonneg : 0 ≤ δ ^ (120 : ℝ) := Real.rpow_nonneg hδ_nonneg _
      have hIpd_nonneg : 0 ≤ Ip ^ (d : ℝ) := Real.rpow_nonneg hIp_nonneg _
      calc
        ((δ ^ (120 : ℝ)) / (Ip ^ (d : ℝ))) ^ ((1 : ℝ) / 24)
            = (δ ^ (120 : ℝ)) ^ ((1 : ℝ) / 24) / (Ip ^ (d : ℝ)) ^ ((1 : ℝ) / 24) := by
                simpa using (Real.div_rpow hδ120_nonneg hIpd_nonneg ((1 : ℝ) / 24))
        _ = δ ^ (5 : ℝ) / Ip ^ ((d : ℝ) / 24) := by
              have hδ' : (δ ^ (120 : ℝ)) ^ ((1 : ℝ) / 24) = δ ^ (5 : ℝ) := by
                have : (120 : ℝ) * ((1 : ℝ) / 24) = (5 : ℝ) := by norm_num
                calc
                  (δ ^ (120 : ℝ)) ^ ((1 : ℝ) / 24) = δ ^ ((120 : ℝ) * ((1 : ℝ) / 24)) := by
                    simpa using (Real.rpow_mul (x := δ) hδ_nonneg (120 : ℝ) ((1 : ℝ) / 24)).symm
                  _ = δ ^ (5 : ℝ) := by
                        rw [this]
              have hIp' : (Ip ^ (d : ℝ)) ^ ((1 : ℝ) / 24) = Ip ^ ((d : ℝ) / 24) := by
                calc
                  (Ip ^ (d : ℝ)) ^ ((1 : ℝ) / 24) = Ip ^ ((d : ℝ) * ((1 : ℝ) / 24)) := by
                    simpa using (Real.rpow_mul (x := Ip) hIp_nonneg (d : ℝ) ((1 : ℝ) / 24)).symm
                  _ = Ip ^ ((d : ℝ) / 24) := by ring_nf
              rw [hδ', hIp']
        _ = Ip ^ (-(d : ℝ) / 24) * δ ^ (5 : ℝ) := by
              calc
                δ ^ (5 : ℝ) / Ip ^ ((d : ℝ) / 24) = δ ^ (5 : ℝ) * (Ip ^ ((d : ℝ) / 24))⁻¹ := by
                  simp [div_eq_mul_inv]
                _ = (Ip ^ ((d : ℝ) / 24))⁻¹ * δ ^ (5 : ℝ) := by
                  simp [mul_comm]
                _ = Ip ^ (-(d : ℝ) / 24) * δ ^ (5 : ℝ) := by
                  have hIpInv : (Ip ^ ((d : ℝ) / 24))⁻¹ = Ip ^ (-((d : ℝ) / 24)) := by
                    simpa using (Real.rpow_neg hIp_nonneg ((d : ℝ) / 24)).symm
                  calc
                    (Ip ^ ((d : ℝ) / 24))⁻¹ * δ ^ (5 : ℝ) = Ip ^ (-((d : ℝ) / 24)) * δ ^ (5 : ℝ) := by
                      simp [hIpInv]
                    _ = Ip ^ (-(d : ℝ) / 24) * δ ^ (5 : ℝ) := by
                      have : -((d : ℝ) / 24) = (-(d : ℝ) / 24) := by ring_nf
                      simp [this]
    -- Convert the `n`-term and rewrite the RHS using `hR`.
    have h24 : ((1 : ℝ) / 24) = (24⁻¹ : ℝ) := by norm_num
    have hmono' :
        (n : ℝ) ^ (-(1 : ℝ) / 24) ≤ (δ ^ (120 : ℝ) / Ip ^ d) ^ (24⁻¹ : ℝ) := by
      simpa [hn_term, h24, Real.rpow_natCast] using hmono
    have hRpow24 :
        (δ ^ (120 : ℝ) / Ip ^ d) ^ (24⁻¹ : ℝ) = Ip ^ (-(d : ℝ) / 24) * δ ^ (5 : ℝ) := by
      simpa [h24, Real.rpow_natCast] using hR
    have hmono'' :
        (n : ℝ) ^ (-(1 : ℝ) / 24) ≤ Ip ^ (-(d : ℝ) / 24) * δ ^ (5 : ℝ) := by
      exact le_trans hmono' (le_of_eq hRpow24)
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmono''

  have hs_le :
      s ≤ (2 : ℝ) * (Ip ^ (-(d : ℝ) / 24) * δ ^ (5 : ℝ)) := by
    have := add_le_add hτ12_le hn24_le
    simpa [s, two_mul, add_assoc, add_left_comm, add_comm, mul_assoc] using this

  have hs25_le :
      s ^ ((2 : ℝ) / 5) ≤ (2 : ℝ) ^ ((2 : ℝ) / 5) * Ip ^ (-(d : ℝ) / 60) * δ ^ (2 : ℝ) := by
    have hs_rpow := Real.rpow_le_rpow hs_nonneg hs_le (by norm_num : 0 ≤ ((2 : ℝ) / 5))
    have h2_nonneg : 0 ≤ (2 : ℝ) := by norm_num
    have hrest_nonneg :
        0 ≤ (Ip ^ (-(d : ℝ) / 24) * δ ^ (5 : ℝ)) := by
      exact mul_nonneg (Real.rpow_nonneg hIp_nonneg _) (Real.rpow_nonneg hδ_nonneg _)
    have hsimp :
        ((2 : ℝ) * (Ip ^ (-(d : ℝ) / 24) * δ ^ (5 : ℝ))) ^ ((2 : ℝ) / 5) =
          (2 : ℝ) ^ ((2 : ℝ) / 5) * Ip ^ (-(d : ℝ) / 60) * δ ^ (2 : ℝ) := by
      calc
        ((2 : ℝ) * (Ip ^ (-(d : ℝ) / 24) * δ ^ (5 : ℝ))) ^ ((2 : ℝ) / 5)
            = (2 : ℝ) ^ ((2 : ℝ) / 5) *
                (Ip ^ (-(d : ℝ) / 24) * δ ^ (5 : ℝ)) ^ ((2 : ℝ) / 5) := by
                simpa using
                  (Real.mul_rpow (x := (2 : ℝ)) (y := (Ip ^ (-(d : ℝ) / 24) * δ ^ (5 : ℝ))) (z := ((2 : ℝ) / 5))
                    h2_nonneg hrest_nonneg)
        _ = (2 : ℝ) ^ ((2 : ℝ) / 5) *
              ((Ip ^ (-(d : ℝ) / 24)) ^ ((2 : ℝ) / 5) * (δ ^ (5 : ℝ)) ^ ((2 : ℝ) / 5)) := by
              have hIp24_nonneg : 0 ≤ Ip ^ (-(d : ℝ) / 24) := Real.rpow_nonneg hIp_nonneg _
              have hδ5_nonneg : 0 ≤ δ ^ (5 : ℝ) := Real.rpow_nonneg hδ_nonneg _
              simpa [mul_assoc] using
                (Real.mul_rpow (x := Ip ^ (-(d : ℝ) / 24)) (y := δ ^ (5 : ℝ)) (z := ((2 : ℝ) / 5))
                  hIp24_nonneg hδ5_nonneg)
        _ = (2 : ℝ) ^ ((2 : ℝ) / 5) * Ip ^ (-(d : ℝ) / 60) * δ ^ (2 : ℝ) := by
              have hIpterm :
                  (Ip ^ (-(d : ℝ) / 24)) ^ ((2 : ℝ) / 5) = Ip ^ (-(d : ℝ) / 60) := by
                have hmul : (-(d : ℝ) / 24) * ((2 : ℝ) / 5) = (-(d : ℝ) / 60) := by ring_nf
                calc
                  (Ip ^ (-(d : ℝ) / 24)) ^ ((2 : ℝ) / 5) = Ip ^ ((-(d : ℝ) / 24) * ((2 : ℝ) / 5)) := by
                    simpa using
                      (Real.rpow_mul (x := Ip) hIp_nonneg (-(d : ℝ) / 24) ((2 : ℝ) / 5)).symm
                  _ = Ip ^ (-(d : ℝ) / 60) := by simp [hmul]
              have hδterm : (δ ^ (5 : ℝ)) ^ ((2 : ℝ) / 5) = δ ^ (2 : ℝ) := by
                have hmul : (5 : ℝ) * ((2 : ℝ) / 5) = (2 : ℝ) := by norm_num
                calc
                  (δ ^ (5 : ℝ)) ^ ((2 : ℝ) / 5) = δ ^ ((5 : ℝ) * ((2 : ℝ) / 5)) := by
                    simpa using (Real.rpow_mul (x := δ) hδ_nonneg (5 : ℝ) ((2 : ℝ) / 5)).symm
                  _ = δ ^ (2 : ℝ) := by simp [hmul]
              have hinner :
                  (Ip ^ (-(d : ℝ) / 24)) ^ ((2 : ℝ) / 5) * (δ ^ (5 : ℝ)) ^ ((2 : ℝ) / 5) =
                    Ip ^ (-(d : ℝ) / 60) * δ ^ (2 : ℝ) := by
                calc
                  (Ip ^ (-(d : ℝ) / 24)) ^ ((2 : ℝ) / 5) * (δ ^ (5 : ℝ)) ^ ((2 : ℝ) / 5) =
                      Ip ^ (-(d : ℝ) / 60) * (δ ^ (5 : ℝ)) ^ ((2 : ℝ) / 5) := by
                        rw [hIpterm]
                  _ = Ip ^ (-(d : ℝ) / 60) * δ ^ (2 : ℝ) := by
                        rw [hδterm]
              calc
                (2 : ℝ) ^ ((2 : ℝ) / 5) *
                    ((Ip ^ (-(d : ℝ) / 24)) ^ ((2 : ℝ) / 5) * (δ ^ (5 : ℝ)) ^ ((2 : ℝ) / 5)) =
                    (2 : ℝ) ^ ((2 : ℝ) / 5) * (Ip ^ (-(d : ℝ) / 60) * δ ^ (2 : ℝ)) := by
                      rw [hinner]
                _ = (2 : ℝ) ^ ((2 : ℝ) / 5) * Ip ^ (-(d : ℝ) / 60) * δ ^ (2 : ℝ) := by
                      ring_nf
    exact le_trans hs_rpow (le_of_eq hsimp)

  have hρIp :
      (replaceOnK p) ^ ((d : ℝ) / 5) * Ip ^ (-(d : ℝ) / 60) ≤ (1 : ℝ) / (2 : ℝ) ^ d :=
    replaceOnK_rpow_d_div_five_mul_Ip_rpow_neg_d_div_sixty_le_inv_two_pow
      (p := p) (Ip := Ip) (d := d) hIp_ge_one hIp_big
  have hρIp_le_one : (replaceOnK p) ^ ((d : ℝ) / 5) * Ip ^ (-(d : ℝ) / 60) ≤ 1 := by
    have h2pow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ d := by
      have h : ∀ m : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ m := by
        intro m
        induction m with
        | zero =>
            simp
        | succ m ih =>
            have h12 : (1 : ℝ) ≤ (2 : ℝ) := by norm_num
            -- `1 * 1 ≤ (2^m) * 2`.
            have hmul : (1 : ℝ) * 1 ≤ (2 : ℝ) ^ m * (2 : ℝ) := by
              simpa [mul_assoc, mul_left_comm, mul_comm] using
                (mul_le_mul ih h12 (by positivity : (0 : ℝ) ≤ (1 : ℝ))
                  (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m))
            simpa [pow_succ] using hmul
      simpa using h d
    have : (1 : ℝ) / (2 : ℝ) ^ d ≤ 1 := by
      simpa [one_div] using (inv_le_one_of_one_le₀ h2pow_ge)
    exact le_trans hρIp this

  have hd15_ge_one : (1 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 5) := by
    simpa using Real.one_le_rpow hd_ge_one (by positivity : (0 : ℝ) ≤ (1 / 5 : ℝ))
  have hdiv_le_one : (1 : ℝ) / (d : ℝ) ^ ((1 : ℝ) / 5) ≤ 1 := by
    simpa [one_div] using (inv_le_one_of_one_le₀ hd15_ge_one)

  have hσ_le :
      Invariance.FKMW.sigmaPaper p d τ n ≤ (2 : ℝ) ^ ((2 : ℝ) / 5) * (δ ^ (2 : ℝ)) := by
    dsimp [Invariance.FKMW.sigmaPaper]
    calc
      (replaceOnK p) ^ ((d : ℝ) / 5) * s ^ ((2 : ℝ) / 5) / (d : ℝ) ^ ((1 : ℝ) / 5)
          ≤ (replaceOnK p) ^ ((d : ℝ) / 5) *
              ((2 : ℝ) ^ ((2 : ℝ) / 5) * Ip ^ (-(d : ℝ) / 60) * δ ^ (2 : ℝ)) / (d : ℝ) ^ ((1 : ℝ) / 5) := by
                have hK_nonneg : 0 ≤ replaceOnK p := by
                  dsimp [replaceOnK]
                  exact le_trans (Real.sqrt_nonneg _) (le_max_right _ _)
                have hA_nonneg : 0 ≤ (replaceOnK p) ^ ((d : ℝ) / 5) :=
                  Real.rpow_nonneg hK_nonneg _
                have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) :=
                  le_trans (by norm_num : (0 : ℝ) ≤ (1 : ℝ)) hd_ge_one
                have hD_nonneg : 0 ≤ (d : ℝ) ^ ((1 : ℝ) / 5) :=
                  Real.rpow_nonneg hd_nonneg _
                have hmul :
                    (replaceOnK p) ^ ((d : ℝ) / 5) * s ^ ((2 : ℝ) / 5) ≤
                      (replaceOnK p) ^ ((d : ℝ) / 5) *
                        ((2 : ℝ) ^ ((2 : ℝ) / 5) * Ip ^ (-(d : ℝ) / 60) * δ ^ (2 : ℝ)) := by
                  exact mul_le_mul_of_nonneg_left hs25_le hA_nonneg
                exact div_le_div_of_nonneg_right (c := (d : ℝ) ^ ((1 : ℝ) / 5)) hmul hD_nonneg
      _ = (2 : ℝ) ^ ((2 : ℝ) / 5) * (δ ^ (2 : ℝ)) *
            (((replaceOnK p) ^ ((d : ℝ) / 5) * Ip ^ (-(d : ℝ) / 60)) / (d : ℝ) ^ ((1 : ℝ) / 5)) := by
              ring_nf
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) / 5) * (δ ^ (2 : ℝ)) * 1 := by
              have hA :
                  ((replaceOnK p) ^ ((d : ℝ) / 5) * Ip ^ (-(d : ℝ) / 60)) / (d : ℝ) ^ ((1 : ℝ) / 5) ≤ 1 := by
                have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) :=
                  le_trans (by norm_num : (0 : ℝ) ≤ (1 : ℝ)) hd_ge_one
                have htmp :=
                  div_le_div_of_nonneg_right (c := (d : ℝ) ^ ((1 : ℝ) / 5)) hρIp_le_one
                    (Real.rpow_nonneg hd_nonneg _)
                exact le_trans htmp hdiv_le_one
              exact mul_le_mul_of_nonneg_left hA (by positivity)
      _ = (2 : ℝ) ^ ((2 : ℝ) / 5) * (δ ^ (2 : ℝ)) := by ring

  have hσ_nonneg : 0 ≤ Invariance.FKMW.sigmaPaper p d τ n := by
    have hσ_pos :=
      Invariance.FKMW.sigmaPaper_pos (p := p) (τ := τ) (n := n) (d := d) hn_pos hd_pos hτ_nonneg
    exact le_of_lt hσ_pos
  have hsqrt : Real.sqrt (Invariance.FKMW.sigmaPaper p d τ n) ≤
      Real.sqrt ((2 : ℝ) ^ ((2 : ℝ) / 5) * (δ ^ (2 : ℝ))) :=
    Real.sqrt_le_sqrt hσ_le
  have hR :
      Real.sqrt ((2 : ℝ) ^ ((2 : ℝ) / 5) * (δ ^ (2 : ℝ))) = (2 : ℝ) ^ ((1 : ℝ) / 5) * δ := by
    have h2_nonneg : 0 ≤ (2 : ℝ) := by norm_num
    have hA : 0 ≤ (2 : ℝ) ^ ((2 : ℝ) / 5) := Real.rpow_nonneg h2_nonneg _
    have hB : 0 ≤ δ ^ (2 : ℝ) := Real.rpow_nonneg hδ_nonneg _
    calc
      Real.sqrt ((2 : ℝ) ^ ((2 : ℝ) / 5) * (δ ^ (2 : ℝ))) =
          ((2 : ℝ) ^ ((2 : ℝ) / 5) * (δ ^ (2 : ℝ))) ^ ((1 : ℝ) / 2) := by
            simp [Real.sqrt_eq_rpow]
      _ = ((2 : ℝ) ^ ((2 : ℝ) / 5)) ^ ((1 : ℝ) / 2) * (δ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
            simpa using
              (Real.mul_rpow (x := (2 : ℝ) ^ ((2 : ℝ) / 5)) (y := (δ ^ (2 : ℝ))) (z := ((1 : ℝ) / 2))
                hA hB)
      _ = (2 : ℝ) ^ ((1 : ℝ) / 5) * δ := by
            have h2exp : ((2 : ℝ) / 5) * ((1 : ℝ) / 2) = (1 : ℝ) / 5 := by ring_nf
            have hδexp : (2 : ℝ) * ((1 : ℝ) / 2) = (1 : ℝ) := by norm_num
            have h2r : ((2 : ℝ) ^ ((2 : ℝ) / 5)) ^ ((1 : ℝ) / 2) = (2 : ℝ) ^ ((1 : ℝ) / 5) := by
              calc
                ((2 : ℝ) ^ ((2 : ℝ) / 5)) ^ ((1 : ℝ) / 2) =
                    (2 : ℝ) ^ (((2 : ℝ) / 5) * ((1 : ℝ) / 2)) := by
                      simpa using
                        (Real.rpow_mul (x := (2 : ℝ)) h2_nonneg ((2 : ℝ) / 5) ((1 : ℝ) / 2)).symm
                _ = (2 : ℝ) ^ ((1 : ℝ) / 5) := by
                      rw [h2exp]
            have hδr : (δ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = δ := by
              calc
                (δ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = δ ^ ((2 : ℝ) * ((1 : ℝ) / 2)) := by
                  simpa using (Real.rpow_mul (x := δ) hδ_nonneg (2 : ℝ) ((1 : ℝ) / 2)).symm
                _ = δ ^ (1 : ℝ) := by simp
                _ = δ := by simp
            have hhalf : ((1 : ℝ) / 2) = (2 : ℝ)⁻¹ := by simp [one_div]
            have h2r' : ((2 : ℝ) ^ ((2 : ℝ) / 5)) ^ ((2 : ℝ)⁻¹) = (2 : ℝ) ^ ((1 : ℝ) / 5) := by
              simpa [hhalf] using h2r
            have hδr' : (δ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) = δ := by
              simpa [hhalf] using hδr
            have hδrNat : (δ ^ (2 : ℕ)) ^ ((2 : ℝ)⁻¹) = δ := by
              simpa [Real.rpow_natCast] using hδr'
            simp [hhalf, h2r', hδrNat]
  simpa [hR] using (le_trans hsqrt (le_of_eq hR))

end

end

end

end Invariance.FKMW
