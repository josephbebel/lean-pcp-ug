import Invariance.FKMW.Noise.TailLipschitz
import Invariance.FKMW.Noise.TailNorms
import Invariance.FKMW.Noise.Syntactic
open Finset Invariance.FKMW Slice.Fourier

/-!
# Corollary 5.12 of Filmus–Kindler–Mossel–Wimmer, low-degree version

This file proves Corollary 5.12 of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the
slice*, under an added degree bound (`cor_invariance_noise_lowDegree`). For `f` of degree at most
`D` with `D² ≤ p(1-p) n`, slice variance at most `1` and influences at most `τ`, the noisy
function `U_{1-δ} f = heatOp (1-δ) f` has `|E_ν ψ(U_{1-δ} f) - E_π ψ(U_{1-δ} f)| ≤ Cp C ε` for
`π ∈ {𝒢_p, μ_p}` once `τ ≤ ε^{Zp/δ}` and `n ≥ ε^{-Zp/δ}`.

`heatOp ρ` is the paper's syntactic noise operator `U_ρ` (coefficient scaling): see
`toMultilinearPoly_harmonicExtension_heatOp`.

**Why the extra hypothesis.** The paper's proof bounds the high-degree tail `g^{>d}` under `π` by
its slice norm. That needs `degreeDiagConst ≤ 4` on all degrees up to `min(r, n-r)`, but
`degreeDiagConst n r p s = (p(1-p))^s C(n,r)/C(n-2s,r-s)` is `exp(Θ(s²/n))` for `p ≠ 1/2`
(about `7e15` at `n = 1000`, `r = 100`, `s = 100`). Restricting to `deg f ≤ D`, `D² ≤ p(1-p)n`
keeps it `≤ 4`. Without a degree bound the corollary is false (`not_corInvarianceNoiseTex`,
`ERRATA.md` E129).
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

/-- `(1-δ)^d ≤ ε` once `d ≥ log(1/ε)/δ`. -/
lemma noise_rho_pow_le (δ ε : ℝ) (d : ℕ) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hd : -Real.log ε / δ ≤ d) : (1 - δ) ^ d ≤ ε := by
  have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  have h2 : (d : ℝ) * -δ ≤ Real.log ε := by
    have := (div_le_iff₀ hδ0).1 hd
    nlinarith
  calc (1 - δ) ^ d ≤ (Real.exp (-δ)) ^ d := pow_le_pow_left₀ (by linarith) h1 d
    _ = Real.exp ((d : ℝ) * -δ) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (Real.log ε) := Real.exp_le_exp.2 h2
    _ = ε := Real.exp_log hε

/-- `log 2 ≤ -log ε` for `0 < ε < 1/2`. -/
lemma noise_log_two_le (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2) : Real.log 2 ≤ -Real.log ε := by
  have h := Real.log_lt_log hε hε2
  have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  linarith

/-- The exponent inequality `d log K + 120 L ≤ L Zp / δ`, for `K ≥ 1`, `L ≥ log 2`, `0 < δ < 1/2`,
`Zp ≥ 2 log K + 60` and `d ≤ L/δ + 1`. With `L = log(1/ε)` it gives both conditions of
`noise_regime`. -/
lemma noise_regime_core (K L δ Zp : ℝ) (d : ℕ) (hK : 1 ≤ K) (hL : Real.log 2 ≤ L)
    (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hZ : 2 * Real.log K + 60 ≤ Zp)
    (hd : (d : ℝ) ≤ L / δ + 1) :
    (d : ℝ) * Real.log K + 120 * L ≤ L * Zp / δ := by
  have hL' : 1 / 2 < L := by linarith [Real.log_two_gt_d9]
  have hlK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hLpos : 0 < L := by linarith
  have h1 : (d : ℝ) * Real.log K ≤ (L / δ + 1) * Real.log K :=
    mul_le_mul_of_nonneg_right hd hlK
  have hnum : (L + δ) * Real.log K + 120 * L * δ ≤ L * Zp := by
    have e1 : (L + δ) * Real.log K ≤ 2 * L * Real.log K := by nlinarith
    have e2 : 120 * L * δ ≤ 60 * L := by nlinarith
    have e3 : L * (2 * Real.log K + 60) ≤ L * Zp := mul_le_mul_of_nonneg_left hZ hLpos.le
    nlinarith
  have hkey : L * Zp / δ - (L / δ + 1) * Real.log K - 120 * L =
      (L * Zp - ((L + δ) * Real.log K + 120 * L * δ)) / δ := by
    field_simp
    ring
  have : 0 ≤ L * Zp / δ - (L / δ + 1) * Real.log K - 120 * L := by
    rw [hkey]; exact div_nonneg (by linarith) hδ0.le
  linarith

/-- With `d ≤ log(1/ε)/δ + 1` and `Zp ≥ 2 log K + 60`: `ε^{Zp/δ} ≤ K^{-d} ε^{120}` and
`K^d / ε^{120} ≤ ε^{-Zp/δ}`. These convert the corollary's thresholds on `τ` and `n` into the
hypotheses of `thm_invariance` at degree `d`. -/
lemma noise_regime (K ε δ Zp : ℝ) (d : ℕ) (hK : 1 ≤ K) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hZ : 2 * Real.log K + 60 ≤ Zp)
    (hd : (d : ℝ) ≤ -Real.log ε / δ + 1) :
    ε ^ (Zp / δ) ≤ K ^ (-(d : ℝ)) * ε ^ (120 : ℝ) ∧
      K ^ (d : ℝ) / ε ^ (120 : ℝ) ≤ ε ^ (-(Zp / δ)) := by
  have hKpos : 0 < K := by linarith
  have hcore := noise_regime_core K (-Real.log ε) δ Zp d hK (noise_log_two_le ε hε hε2) hδ0 hδ
    hZ hd
  rw [Real.rpow_def_of_pos hε, Real.rpow_def_of_pos hε, Real.rpow_def_of_pos hKpos,
    Real.rpow_def_of_pos hKpos, Real.rpow_def_of_pos hε]
  refine ⟨?_, ?_⟩
  · rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : -Real.log ε * Zp / δ = -Real.log ε * (Zp / δ) := by ring
    nlinarith [this]
  · rw [← Real.exp_sub]
    refine Real.exp_le_exp.2 ?_
    have : -Real.log ε * Zp / δ = -Real.log ε * (Zp / δ) := by ring
    nlinarith [this]

/-- `n ≥ L Zp/δ + 1` from `ε^(-(Zp/δ)) ≤ n`. -/
lemma noise_n_big (ε δ Zp : ℝ) (n : ℝ) (hε : 0 < ε)
    (hn : ε ^ (-(Zp / δ)) ≤ n) : -Real.log ε * Zp / δ + 1 ≤ n := by
  rw [Real.rpow_def_of_pos hε] at hn
  have h := Real.add_one_le_exp (Real.log ε * -(Zp / δ))
  have : Real.log ε * -(Zp / δ) = -Real.log ε * Zp / δ := by ring
  linarith

/-- `d ≤ q n` from the size of `n`. -/
lemma noise_d_le_qn (L δ Zp q n : ℝ) (d : ℕ) (hq : 0 < q) (hZ : 2 / q ≤ Zp)
    (hL : Real.log 2 ≤ L) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hd : (d : ℝ) ≤ L / δ + 1)
    (hn : L * Zp / δ + 1 ≤ n) : (d : ℝ) ≤ q * n := by
  have hL' : 1 / 2 < L := by linarith [Real.log_two_gt_d9]
  have ht : 1 < L / δ := (one_lt_div hδ0).2 (by linarith)
  have hqZ : 2 ≤ q * Zp := by
    have := (div_le_iff₀ hq).1 hZ
    linarith
  have hLZ : L * Zp / δ = (L / δ) * Zp := by ring
  have h1 : q * (L * Zp / δ) ≥ 2 * (L / δ) := by
    rw [hLZ]
    nlinarith
  nlinarith

/-- `d ≤ min r (n - r)`. -/
lemma noise_d_le_min {n r : ℕ} (hrn : r ≤ n) (hn_pos : 0 < n) (p : ℝ) (hp : p = (r : ℝ) / n)
    (q : ℝ) (hqp : q ≤ p) (hq1 : q ≤ 1 - p) (d : ℕ) (hdn : (d : ℝ) ≤ q * n) :
    d ≤ min r (n - r) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hr : (r : ℝ) = p * n := by rw [hp]; field_simp
  have hq0 : 0 ≤ (n : ℝ) := hnR.le
  refine le_min ?_ ?_
  · have : (d : ℝ) ≤ r := by rw [hr]; nlinarith
    exact_mod_cast this
  · have hcast : ((n - r : ℕ) : ℝ) = (n : ℝ) - r := Nat.cast_sub hrn
    have : (d : ℝ) ≤ ((n - r : ℕ) : ℝ) := by rw [hcast, hr]; nlinarith
    exact_mod_cast this

/-- `0 < r < n` from `0 < p < 1`, `p = r/n`. -/
lemma noise_r_pos_lt {n r : ℕ} (hrn : r ≤ n) (hn_pos : 0 < n) (p : ℝ) (hp : p = (r : ℝ) / n)
    (hp_pos : 0 < p) (hp_lt_one : p < 1) : 0 < r ∧ r < n := by
  refine ⟨?_, ?_⟩
  · by_contra hr0
    have hr0' : r = 0 := Nat.eq_zero_of_not_pos hr0
    have : p = 0 := by simp [hp, hr0']
    exact (ne_of_gt hp_pos) this
  · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn_pos)
    have hr_ne : r ≠ n := by
      intro hEq
      have : p = 1 := by simp [hp, hEq, hn0]
      exact (ne_of_lt hp_lt_one) this
    exact lt_of_le_of_ne hrn hr_ne

/-- `√x ≤ B` from `x ≤ B²`. -/
lemma noise_sqrt_le (x B : ℝ) (hB : 0 ≤ B) (hx : x ≤ B ^ 2) : Real.sqrt x ≤ B :=
  Real.sqrt_le_iff.mpr ⟨hB, hx⟩

/-- **Corollary 5.12 of Filmus–Kindler–Mossel–Wimmer, low-degree version.** For `0 < p < 1`
there are `Zp > 0` and `Cp ≥ 0` such that: if `f` on `Slice n r` (with `p = r/n`) has degree
projections vanishing above `D`, `D² ≤ p(1-p) n`, variance at most `1` and all slice influences at
most `τ`, and `0 < ε < 1/2`, `0 < δ < 1/2`, `τ ≤ ε^{Zp/δ}`, `n ≥ ε^{-Zp/δ}`, then for every
`C`-Lipschitz `ψ` and both endpoints `π ∈ {𝒢_p, μ_p}`,
`|E_π ψ(U_{1-δ} f) - E_ν ψ(U_{1-δ} f)| ≤ Cp C ε`. -/
theorem cor_invariance_noise_lowDegree
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    ∃ Zp Cp : ℝ, 0 < Zp ∧ 0 ≤ Cp ∧
      ∀ {n r : ℕ}, r ≤ n → 0 < n →
        ∀ (f : Slice n r → ℝ) (D : ℕ), (∀ s : ℕ, D < s → degreeProj s f = 0) →
        (D : ℝ) ^ 2 ≤ p * (1 - p) * n →
        p = (r : ℝ) / n →
        ∀ (ψ : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C), LipschitzWith ⟨C, hC⟩ ψ →
        avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 ≤ 1 →
        ∀ (τ : ℝ), (∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τ) →
        ∀ (ε δ : ℝ), 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 2 →
        τ ≤ ε ^ (Zp / δ) → ε ^ (-(Zp / δ)) ≤ (n : ℝ) →
        ∀ ep : Endpoint,
          |endpointMean (n := n) (r := r) ep p (heatOp (1 - δ) f) ψ -
              avg (fun S => ψ (heatOp (1 - δ) f S))| ≤ Cp * C * ε := by
  classical
  obtain ⟨Cpi, hCpi0, hinv⟩ := thm_invariance p hp_pos hp_lt_one
  have hK : 1 ≤ IpPaper p := one_le_IpPaper p
  have hlK : 0 ≤ Real.log (IpPaper p) := Real.log_nonneg hK
  have hq : 0 < min p (1 - p) := lt_min hp_pos (by linarith)
  have h2q : 0 < 2 / min p (1 - p) := by positivity
  refine ⟨60 + 2 * Real.log (IpPaper p) + 2 / min p (1 - p) + 1, Cpi + 3, by linarith,
    by linarith, ?_⟩
  intro n r hrn hn_pos f D hdegD hD hp ψ C hC hψ hVar τ hinf ε δ hε hε2 hδ hδ2 hτ hn ep
  obtain ⟨hr, hrn'⟩ := noise_r_pos_lt hrn hn_pos p hp hp_pos hp_lt_one
  set Zp : ℝ := 60 + 2 * Real.log (IpPaper p) + 2 / min p (1 - p) + 1 with hZpdef
  have hρ0 : 0 < 1 - δ := by linarith
  have hρ1 : 1 - δ < 1 := by linarith
  -- the cutoff degree
  set d : ℕ := ⌈-Real.log ε / δ⌉₊ with hd_def
  have hLnn : 0 ≤ -Real.log ε / δ := by
    have := noise_log_two_le ε hε hε2
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact div_nonneg (by linarith) hδ.le
  have hd_ge : -Real.log ε / δ ≤ d := Nat.le_ceil _
  have hd_lt : (d : ℝ) < -Real.log ε / δ + 1 := Nat.ceil_lt_add_one hLnn
  have hρd : (1 - δ) ^ d ≤ ε := noise_rho_pow_le δ ε d hε hδ (by linarith) hd_ge
  have hρd1 : (1 - δ) ^ (d + 1) ≤ ε := by
    calc (1 - δ) ^ (d + 1) ≤ (1 - δ) ^ d :=
          pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.le_succ d)
      _ ≤ ε := hρd
  -- regime
  have hreg := noise_regime (IpPaper p) ε δ Zp d hK hε hε2 hδ hδ2 (by rw [hZpdef]; linarith)
    hd_lt.le
  have hnbig := noise_n_big ε δ Zp (n : ℝ) hε hn
  have hdq : (d : ℝ) ≤ min p (1 - p) * n :=
    noise_d_le_qn (-Real.log ε) δ Zp (min p (1 - p)) n d hq
      (by rw [hZpdef]; linarith) (noise_log_two_le ε hε hε2) hδ hδ2 hd_lt.le hnbig
  have hd_min : d ≤ harmonicExtensionDegree (regularize (1 - δ) d f) := by
    unfold harmonicExtensionDegree
    exact noise_d_le_min hrn hn_pos p hp _ (min_le_left _ _) (min_le_right _ _) d hdq
  -- properties of the truncation `regularize (1 - δ) d f` (noise, then degree cutoff at `d`)
  set c : ℕ → ℝ := fun s => if s ≤ d then (1 - δ) ^ s else 0 with hc_def
  have hgd : regularize (1 - δ) d f = dampOp c f := (dampOp_regularize (1 - δ) d f).symm
  have hc1 : ∀ s, |c s| ≤ 1 := by
    intro s
    simp only [hc_def]
    split_ifs
    · rw [abs_of_nonneg (pow_nonneg hρ0.le s)]
      exact pow_le_one₀ hρ0.le hρ1.le
    · simp
  have hc0 : c 0 = 1 := by simp [hc_def]
  have hcd : ∀ s, d < s → c s = 0 := by
    intro s hs
    simp [hc_def, not_le.mpr hs]
  have hdegG : ∀ s : ℕ, d < s → degreeProj s (regularize (1 - δ) d f) = 0 := by
    rw [hgd]; exact degreeProj_dampOp_eq_zero hr hrn' c d hcd f
  have hVarG : avg (fun S => (regularize (1 - δ) d f) S ^ 2) -
      (avg (regularize (1 - δ) d f)) ^ 2 ≤ 1 := by
    rw [hgd]; exact (variance_dampOp_le hr hrn' c hc1 hc0 f).trans hVar
  have hinfG : ∀ i : Fin n, sliceInfluence (n := n) (r := r) (regularize (1 - δ) d f) i ≤ τ := by
    intro i; rw [hgd]; exact (sliceInfluence_dampOp_le hr hrn' c hc1 f i).trans (hinf i)
  -- middle term
  have hmid := hinv hrn hn_pos (regularize (1 - δ) d f) d hd_min hdegG hp ψ C hC hψ hVarG τ hinfG
    ε hε (by linarith) (hτ.trans hreg.1) (hreg.2.trans hn) ep
  -- outer terms
  have hXnn : 0 ≤ (1 - δ) ^ (d + 1) := pow_nonneg hρ0.le _
  have h1 := abs_avg_comp_sub_le hr hrn' (heatOp (1 - δ) f) (regularize (1 - δ) d f) ψ C hC hψ
  have ht1 := tail_l2_le hr hrn' (1 - δ) hρ0 hρ1 d f
  have hsq1 : Real.sqrt (l2NormSq (fun S => heatOp (1 - δ) f S - regularize (1 - δ) d f S)) ≤
      (1 - δ) ^ (d + 1) := by
    refine noise_sqrt_le _ _ hXnn (ht1.trans ?_)
    have : (1 - δ) ^ (2 * (d + 1)) = ((1 - δ) ^ (d + 1)) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [this]
    exact mul_le_of_le_one_right (sq_nonneg _) hVar
  have h2 := abs_endpointMean_sub_le hrn' p hp_pos hp_lt_one (heatOp (1 - δ) f)
    (regularize (1 - δ) d f) ψ C hC hψ ep
  have ht2 := tail_gaussian_le hr hrn' p hp hp_pos hp_lt_one f D hdegD hD (1 - δ) hρ0 hρ1 d
  have hsq2 : Real.sqrt (gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r)
      (fun S => heatOp (1 - δ) f S - regularize (1 - δ) d f S) x) ^ 2)) ≤
      2 * (1 - δ) ^ (d + 1) := by
    refine noise_sqrt_le _ _ (by positivity) (ht2.trans ?_)
    have : (1 - δ) ^ (2 * (d + 1)) = ((1 - δ) ^ (d + 1)) ^ 2 := by rw [← pow_mul, mul_comm]
    have h4 : 4 * (1 - δ) ^ (2 * (d + 1)) * (avg (fun S => f S ^ 2) - (avg f) ^ 2) ≤
        4 * ((1 - δ) ^ (d + 1)) ^ 2 := by
      rw [this]
      have hfact : 0 ≤ 4 * ((1 - δ) ^ (d + 1)) ^ 2 := by positivity
      exact mul_le_of_le_one_right hfact hVar
    calc _ ≤ 4 * ((1 - δ) ^ (d + 1)) ^ 2 := h4
      _ = (2 * (1 - δ) ^ (d + 1)) ^ 2 := by ring
  have hX : C * (1 - δ) ^ (d + 1) ≤ C * ε := mul_le_mul_of_nonneg_left hρd1 hC
  have hb1 : |avg (fun S => ψ (heatOp (1 - δ) f S)) -
      avg (fun S => ψ ((regularize (1 - δ) d f) S))| ≤ C * (1 - δ) ^ (d + 1) :=
    h1.trans (mul_le_mul_of_nonneg_left hsq1 hC)
  have hb2 : |endpointMean (n := n) (r := r) ep p (heatOp (1 - δ) f) ψ -
      endpointMean (n := n) (r := r) ep p (regularize (1 - δ) d f) ψ| ≤
      C * (2 * (1 - δ) ^ (d + 1)) :=
    h2.trans (mul_le_mul_of_nonneg_left hsq2 hC)
  have htri : |endpointMean (n := n) (r := r) ep p (heatOp (1 - δ) f) ψ -
        avg (fun S => ψ (heatOp (1 - δ) f S))| ≤
      |endpointMean (n := n) (r := r) ep p (heatOp (1 - δ) f) ψ -
        endpointMean (n := n) (r := r) ep p (regularize (1 - δ) d f) ψ| +
      |endpointMean (n := n) (r := r) ep p (regularize (1 - δ) d f) ψ -
        avg (fun S => ψ ((regularize (1 - δ) d f) S))| +
      |avg (fun S => ψ ((regularize (1 - δ) d f) S)) -
        avg (fun S => ψ (heatOp (1 - δ) f S))| := by
    have e : endpointMean (n := n) (r := r) ep p (heatOp (1 - δ) f) ψ -
        avg (fun S => ψ (heatOp (1 - δ) f S)) =
        (endpointMean (n := n) (r := r) ep p (heatOp (1 - δ) f) ψ -
          endpointMean (n := n) (r := r) ep p (regularize (1 - δ) d f) ψ) +
        (endpointMean (n := n) (r := r) ep p (regularize (1 - δ) d f) ψ -
          avg (fun S => ψ ((regularize (1 - δ) d f) S))) +
        (avg (fun S => ψ ((regularize (1 - δ) d f) S)) -
          avg (fun S => ψ (heatOp (1 - δ) f S))) := by ring
    rw [e]
    exact abs_add_three _ _ _
  rw [abs_sub_comm] at hb1
  have hmid' : |endpointMean (n := n) (r := r) ep p (regularize (1 - δ) d f) ψ -
      avg (fun S => ψ ((regularize (1 - δ) d f) S))| ≤ Cpi * C * ε := hmid
  calc _ ≤ _ := htri
    _ ≤ C * (2 * (1 - δ) ^ (d + 1)) + Cpi * C * ε + C * (1 - δ) ^ (d + 1) := by
        linarith only [hb1, hb2, hmid']
    _ ≤ (Cpi + 3) * C * ε := by nlinarith only [hX]

end

end

end

end Invariance.FKMW
