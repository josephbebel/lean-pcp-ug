import Invariance.FKMW.Noise.Corollary
open _root_.Finset Invariance.FKMW Slice.Fourier

/-!
# Corollary 5.12 of Filmus–Kindler–Mossel–Wimmer, truncated form for arbitrary degree

Corollary 5.12 of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice* (CCC 2016),
compares `E_π ψ(U_{1-δ} f)` with `E_ν ψ(U_{1-δ} f)` for `f` of arbitrary degree. Its proof splits
`U_{1-δ} f` at the cutoff `d = ⌈log(1/ε)/δ⌉`, applies the invariance principle (`thm_invariance`) to
the low part `(U_{1-δ} f)^{≤d} = regularize (1-δ) d f`, and bounds the tail on both sides. The slice
tail bound holds for every `p`; the `π`-side tail bound does not
(`Invariance.FKMW.Noise.ArbitraryDegreeCounterexample`, `ERRATA.md` E129).

`cor_invariance_noise_truncated` is what the proof shows for every `p ∈ (0,1)` and every degree:
the `π`-side evaluated at the truncation `regularize (1-δ) d f` is within `Cp C ε` of the slice
expectation of the untruncated `ψ(U_{1-δ} f)`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Probability Slice

/-- Corollary 5.12 of Filmus–Kindler–Mossel–Wimmer with the `π`-side evaluated at the
degree-`⌈log(1/ε)/δ⌉` truncation of `U_{1-δ} f`: arbitrary degree, every `p ∈ (0,1)`, both
endpoints. -/
theorem cor_invariance_noise_truncated
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    ∃ Zp Cp : ℝ, 0 < Zp ∧ 0 ≤ Cp ∧
      ∀ {n r : ℕ}, r ≤ n → 0 < n → p = (r : ℝ) / n →
        ∀ (f : Slice n r → ℝ), avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 ≤ 1 →
        ∀ (τ : ℝ), (∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τ) →
        ∀ (ψ : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C), LipschitzWith ⟨C, hC⟩ ψ →
        ∀ (ε δ : ℝ), 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 2 →
        τ ≤ ε ^ (Zp / δ) → ε ^ (-(Zp / δ)) ≤ (n : ℝ) →
        ∀ ep : Endpoint,
          |endpointMean (n := n) (r := r) ep p
              (regularize (1 - δ) ⌈-Real.log ε / δ⌉₊ f) ψ -
            avg (fun S => ψ (heatOp (1 - δ) f S))| ≤ Cp * C * ε := by
  classical
  obtain ⟨Cpi, hCpi0, hinv⟩ := thm_invariance p hp_pos hp_lt_one
  have hK : 1 ≤ IpPaper p := one_le_IpPaper p
  have hq : 0 < min p (1 - p) := lt_min hp_pos (by linarith)
  have h2q : 0 < 2 / min p (1 - p) := by positivity
  have hlK : 0 ≤ Real.log (IpPaper p) := Real.log_nonneg hK
  refine ⟨60 + 2 * Real.log (IpPaper p) + 2 / min p (1 - p) + 1, Cpi + 1, by linarith,
    by linarith, ?_⟩
  intro n r hrn hn_pos hp f hVar τ hinf ψ C hC hψ ε δ hε hε2 hδ hδ2 hτ hn ep
  obtain ⟨hr, hrn'⟩ := noise_r_pos_lt hrn hn_pos p hp hp_pos hp_lt_one
  set Zp : ℝ := 60 + 2 * Real.log (IpPaper p) + 2 / min p (1 - p) + 1 with hZpdef
  have hρ0 : 0 < 1 - δ := by linarith
  have hρ1 : 1 - δ < 1 := by linarith
  set d : ℕ := ⌈-Real.log ε / δ⌉₊ with hd_def
  have hLnn : 0 ≤ -Real.log ε / δ := by
    have := noise_log_two_le ε hε hε2
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact div_nonneg (by linarith) hδ.le
  have hd_ge : -Real.log ε / δ ≤ d := Nat.le_ceil _
  have hd_lt : (d : ℝ) < -Real.log ε / δ + 1 := Nat.ceil_lt_add_one hLnn
  have hρd : (1 - δ) ^ d ≤ ε := noise_rho_pow_le δ ε d hε hδ (by linarith) hd_ge
  have hρd1 : (1 - δ) ^ (d + 1) ≤ ε :=
    (pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.le_succ d)).trans hρd
  have hreg := noise_regime (IpPaper p) ε δ Zp d hK hε hε2 hδ hδ2 (by rw [hZpdef]; linarith)
    hd_lt.le
  have hnbig := noise_n_big ε δ Zp (n : ℝ) hε hn
  have hdq : (d : ℝ) ≤ min p (1 - p) * n :=
    noise_d_le_qn (-Real.log ε) δ Zp (min p (1 - p)) n d hq
      (by rw [hZpdef]; linarith) (noise_log_two_le ε hε hε2) hδ hδ2 hd_lt.le hnbig
  have hd_min : d ≤ harmonicExtensionDegree (regularize (1 - δ) d f) := by
    unfold harmonicExtensionDegree
    exact noise_d_le_min hrn hn_pos p hp _ (min_le_left _ _) (min_le_right _ _) d hdq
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
  have hmid := hinv hrn hn_pos (regularize (1 - δ) d f) d hd_min hdegG hp ψ C hC hψ hVarG τ hinfG
    ε hε (by linarith) (hτ.trans hreg.1) (hreg.2.trans hn) ep
  have hXnn : 0 ≤ (1 - δ) ^ (d + 1) := pow_nonneg hρ0.le _
  have h1 := abs_avg_comp_sub_le hr hrn' (heatOp (1 - δ) f) (regularize (1 - δ) d f) ψ C hC hψ
  have ht1 := tail_l2_le hr hrn' (1 - δ) hρ0 hρ1 d f
  have hsq1 : Real.sqrt (l2NormSq (fun S => heatOp (1 - δ) f S - regularize (1 - δ) d f S)) ≤
      (1 - δ) ^ (d + 1) := by
    refine noise_sqrt_le _ _ hXnn (ht1.trans ?_)
    have : (1 - δ) ^ (2 * (d + 1)) = ((1 - δ) ^ (d + 1)) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [this]
    exact mul_le_of_le_one_right (sq_nonneg _) hVar
  have hb1 : |avg (fun S => ψ (heatOp (1 - δ) f S)) -
      avg (fun S => ψ ((regularize (1 - δ) d f) S))| ≤ C * (1 - δ) ^ (d + 1) :=
    h1.trans (mul_le_mul_of_nonneg_left hsq1 hC)
  have hX : C * (1 - δ) ^ (d + 1) ≤ C * ε := mul_le_mul_of_nonneg_left hρd1 hC
  have htri : |endpointMean (n := n) (r := r) ep p (regularize (1 - δ) d f) ψ -
        avg (fun S => ψ (heatOp (1 - δ) f S))| ≤
      |endpointMean (n := n) (r := r) ep p (regularize (1 - δ) d f) ψ -
        avg (fun S => ψ ((regularize (1 - δ) d f) S))| +
      |avg (fun S => ψ (heatOp (1 - δ) f S)) -
        avg (fun S => ψ ((regularize (1 - δ) d f) S))| := by
    rw [abs_sub_comm (avg (fun S => ψ (heatOp (1 - δ) f S)))]
    exact abs_sub_le _ _ _
  have hmid' : |endpointMean (n := n) (r := r) ep p (regularize (1 - δ) d f) ψ -
      avg (fun S => ψ ((regularize (1 - δ) d f) S))| ≤ Cpi * C * ε := hmid
  calc _ ≤ _ := htri
    _ ≤ Cpi * C * ε + C * ε := by linarith
    _ = (Cpi + 1) * C * ε := by ring

end

end

end

end Invariance.FKMW
