import Invariance.FKMW.Noise.Truncated
open _root_.Finset Invariance.FKMW Slice.Fourier

/-!
# Corollary 5.12 of Filmus–Kindler–Mossel–Wimmer at `p = 1/2`, arbitrary degree

Corollary 5.12 of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*, is false
for functions of arbitrary degree in general (`ERRATA.md` E129), but holds at `p = 1/2`.
At `p = 1/2` (`n = 2k`, `r = k`) the Gaussian-to-slice ratio of the degree-`s` norms is
`degreeDiagConst (2k) k (1/2) s = 4^{-s} C(2k,k) / C(2k-2s,k-s) ≤ 1` for every `s ≤ k`, because
`C(2m+2, m+1) ≤ 4 C(2m, m)`. So the paper's proof of Corollary 5.12 goes through
for `f` of arbitrary degree: the `π`-side tail `(U_{1-δ} f)^{>d}` has `π`-norm at most its slice
norm.

* `tail_gaussian_le_of_diagConst_le`: the Gaussian `L²` norm of the damped tail, given a uniform
  bound `K` on `degreeDiagConst` over all degrees.
* `degreeDiagConst_half_le_one`: that bound with `K = 1` at `p = 1/2`.
* `cor_invariance_noise_half`: the printed corollary at `p = 1/2`, arbitrary degree, both
  endpoints.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

/-- If `degreeDiagConst n r p s ≤ K` for every degree `s`, then the damped tail
`U_ρ f - regularize ρ d f` has Gaussian second moment (under `𝒢_p`) at most
`K ρ^{2(d+1)} Var f`. -/
theorem tail_gaussian_le_of_diagConst_le {n r : ℕ} (hr : 0 < r) (hrn : r < n)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) (f : Slice n r → ℝ) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ s : ℕ, s ≤ maxDeg n r → degreeDiagConst n r p s ≤ K)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (d : ℕ) :
    gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r)
        (fun S => heatOp ρ f S - regularize ρ d f S) x) ^ 2) ≤
      K * ρ ^ (2 * (d + 1)) * (avg (fun S => f S ^ 2) - (avg f) ^ 2) := by
  classical
  rw [heatOp_sub_regularize ρ d f,
    gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul_degreeDiagConst
      (n := n) (r := r) hr hrn p hp_pos hp_lt_one]
  have h : ∀ s ∈ Finset.range (maxDeg n r + 1),
      degreeDiagConst n r p s *
          l2NormSq (degreeProj s (dampOp (fun s => if s ≤ d then 0 else ρ ^ s) f)) ≤
        K * (tailCoeff ρ d s ^ 2 * l2NormSq (degreeProj s f)) := by
    intro s hs
    have hsm : s ≤ maxDeg n r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [l2NormSq_degreeProj_dampOp hr hrn _ s hsm f]
    have hnn : 0 ≤ tailCoeff ρ d s ^ 2 * l2NormSq (degreeProj s f) :=
      mul_nonneg (sq_nonneg _) (SpectralUtils.l2NormSq_nonneg _)
    have : degreeDiagConst n r p s * (tailCoeff ρ d s ^ 2 * l2NormSq (degreeProj s f)) ≤
        K * (tailCoeff ρ d s ^ 2 * l2NormSq (degreeProj s f)) :=
      mul_le_mul_of_nonneg_right (hK s hsm) hnn
    simpa [tailCoeff] using this
  calc _ ≤ ∑ s ∈ Finset.range (maxDeg n r + 1),
        K * (tailCoeff ρ d s ^ 2 * l2NormSq (degreeProj s f)) := Finset.sum_le_sum h
    _ = K * ∑ s ∈ Finset.range (maxDeg n r + 1),
        tailCoeff ρ d s ^ 2 * l2NormSq (degreeProj s f) := by rw [Finset.mul_sum]
    _ ≤ K * (ρ ^ (2 * (d + 1)) * (avg (fun S => f S ^ 2) - (avg f) ^ 2)) :=
        mul_le_mul_of_nonneg_left (tail_coeff_sum_le hr hrn ρ hρ0 hρ1 d f) hK0
    _ = _ := by ring

/-- `C(2(m+s), m+s) ≤ 4^s C(2m, m)`. -/
lemma centralBinom_add_le_four_pow_mul (m s : ℕ) :
    Nat.centralBinom (m + s) ≤ 4 ^ s * Nat.centralBinom m := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h := Nat.succ_mul_centralBinom_succ (m + s)
    have h1 : (m + s + 1) * Nat.centralBinom (m + s + 1) ≤
        (m + s + 1) * (4 * Nat.centralBinom (m + s)) := by
      rw [h]
      have : 2 * (2 * (m + s) + 1) ≤ (m + s + 1) * 4 := by omega
      calc 2 * (2 * (m + s) + 1) * Nat.centralBinom (m + s)
          ≤ (m + s + 1) * 4 * Nat.centralBinom (m + s) := Nat.mul_le_mul_right _ this
        _ = _ := by ring
    have h2 : Nat.centralBinom (m + s + 1) ≤ 4 * Nat.centralBinom (m + s) :=
      Nat.le_of_mul_le_mul_left h1 (by omega)
    calc Nat.centralBinom (m + (s + 1)) = Nat.centralBinom (m + s + 1) := by rw [Nat.add_assoc]
      _ ≤ 4 * Nat.centralBinom (m + s) := h2
      _ ≤ 4 * (4 ^ s * Nat.centralBinom m) := Nat.mul_le_mul_left _ ih
      _ = 4 ^ (s + 1) * Nat.centralBinom m := by ring

/-- At `p = 1/2` the degree-`s` Gaussian-to-slice norm ratio is at most `1` on every degree. -/
lemma degreeDiagConst_half_le_one (k s : ℕ) (hs : s ≤ k) :
    degreeDiagConst (2 * k) k (1 / 2) s ≤ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + s := ⟨k - s, by omega⟩
  have h2 : 2 * (m + s) - 2 * s = 2 * m := by omega
  have h3 : m + s - s = m := by omega
  have hc : Nat.choose (2 * (m + s)) (m + s) = Nat.centralBinom (m + s) := rfl
  have hc' : Nat.choose (2 * m) m = Nat.centralBinom m := rfl
  unfold degreeDiagConst
  rw [h2, h3, hc, hc']
  have hpos : (0 : ℝ) < Nat.centralBinom m := by exact_mod_cast Nat.centralBinom_pos m
  have hle : (Nat.centralBinom (m + s) : ℝ) ≤ 4 ^ s * Nat.centralBinom m := by
    exact_mod_cast centralBinom_add_le_four_pow_mul m s
  rw [div_le_one hpos]
  have h4 : ((1 : ℝ) / 2 * (1 - 1 / 2)) ^ s * 4 ^ s = 1 := by
    rw [← mul_pow]; norm_num
  calc ((1 : ℝ) / 2 * (1 - 1 / 2)) ^ s * (Nat.centralBinom (m + s) : ℝ)
      ≤ ((1 : ℝ) / 2 * (1 - 1 / 2)) ^ s * (4 ^ s * Nat.centralBinom m) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = Nat.centralBinom m := by rw [← mul_assoc, h4, one_mul]

/-- `p = r/n = 1/2` forces `n = 2r`. -/
lemma eq_two_mul_of_half_eq_div {n r : ℕ} (hn_pos : 0 < n) (hp : (1 / 2 : ℝ) = (r : ℝ) / n) :
    n = 2 * r := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  have : (n : ℝ) = 2 * r := by
    field_simp at hp
    linarith
  exact_mod_cast this

/-- **Corollary 5.12 of Filmus–Kindler–Mossel–Wimmer at `p = 1/2`**, for `f` of arbitrary degree,
at both endpoints: the printed statement with `p = 1/2`. -/
theorem cor_invariance_noise_half :
    ∃ Zp Cp : ℝ, 0 < Zp ∧ 0 ≤ Cp ∧
      ∀ {n r : ℕ}, r ≤ n → 0 < n → (1 / 2 : ℝ) = (r : ℝ) / n →
        ∀ (f : Slice n r → ℝ), avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 ≤ 1 →
        ∀ (τ : ℝ), (∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τ) →
        ∀ (ψ : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C), LipschitzWith ⟨C, hC⟩ ψ →
        ∀ (ε δ : ℝ), 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 2 →
        τ ≤ ε ^ (Zp / δ) → ε ^ (-(Zp / δ)) ≤ (n : ℝ) →
        ∀ ep : Endpoint,
          |endpointMean (n := n) (r := r) ep (1 / 2) (heatOp (1 - δ) f) ψ -
              avg (fun S => ψ (heatOp (1 - δ) f S))| ≤ Cp * C * ε := by
  classical
  obtain ⟨Zp, Cp, hZp, hCp, htr⟩ :=
    cor_invariance_noise_truncated (1 / 2 : ℝ) (by norm_num) (by norm_num)
  refine ⟨Zp, Cp + 1, hZp, by linarith, ?_⟩
  intro n r hrn hn_pos hp f hVar τ hinf ψ C hC hψ ε δ hε hε2 hδ hδ2 hτ hn ep
  have hmain := htr hrn hn_pos hp f hVar τ hinf ψ C hC hψ ε δ hε hε2 hδ hδ2 hτ hn ep
  obtain ⟨hr, hrn'⟩ := noise_r_pos_lt hrn hn_pos (1 / 2) hp (by norm_num) (by norm_num)
  have hn2 : n = 2 * r := eq_two_mul_of_half_eq_div hn_pos hp
  set d : ℕ := ⌈-Real.log ε / δ⌉₊ with hd_def
  have hρ0 : 0 < 1 - δ := by linarith
  have hρ1 : 1 - δ < 1 := by linarith
  have hLnn : 0 ≤ -Real.log ε / δ := by
    have := noise_log_two_le ε hε hε2
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact div_nonneg (by linarith) hδ.le
  have hd_ge : -Real.log ε / δ ≤ d := Nat.le_ceil _
  have hρd : (1 - δ) ^ d ≤ ε := noise_rho_pow_le δ ε d hε hδ (by linarith) hd_ge
  have hρd1 : (1 - δ) ^ (d + 1) ≤ ε :=
    (pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.le_succ d)).trans hρd
  have hdiag : ∀ s : ℕ, s ≤ maxDeg n r → degreeDiagConst n r (1 / 2) s ≤ 1 := by
    intro s hs
    have hs' : s ≤ r := le_trans hs (by unfold maxDeg; exact Nat.min_le_left _ _)
    rw [hn2]
    exact degreeDiagConst_half_le_one r s hs'
  have ht2 := tail_gaussian_le_of_diagConst_le hr hrn' (1 / 2) (by norm_num) (by norm_num) f 1
    zero_le_one hdiag (1 - δ) hρ0 hρ1 d
  have hXnn : 0 ≤ (1 - δ) ^ (d + 1) := pow_nonneg hρ0.le _
  have hsq2 : Real.sqrt (gaussianMeanP n (1 / 2) (fun x => (harmonicExtension (n := n) (r := r)
      (fun S => heatOp (1 - δ) f S - regularize (1 - δ) d f S) x) ^ 2)) ≤
      (1 - δ) ^ (d + 1) := by
    refine noise_sqrt_le _ _ hXnn (ht2.trans ?_)
    have : (1 - δ) ^ (2 * (d + 1)) = ((1 - δ) ^ (d + 1)) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [this, one_mul]
    exact mul_le_of_le_one_right (sq_nonneg _) hVar
  have h2 := abs_endpointMean_sub_le hrn' (1 / 2) (by norm_num) (by norm_num) (heatOp (1 - δ) f)
    (regularize (1 - δ) d f) ψ C hC hψ ep
  have hb2 : |endpointMean (n := n) (r := r) ep (1 / 2) (heatOp (1 - δ) f) ψ -
      endpointMean (n := n) (r := r) ep (1 / 2) (regularize (1 - δ) d f) ψ| ≤ C * ε :=
    h2.trans ((mul_le_mul_of_nonneg_left hsq2 hC).trans (mul_le_mul_of_nonneg_left hρd1 hC))
  have htri := abs_sub_le (endpointMean (n := n) (r := r) ep (1 / 2) (heatOp (1 - δ) f) ψ)
    (endpointMean (n := n) (r := r) ep (1 / 2) (regularize (1 - δ) d f) ψ)
    (avg (fun S => ψ (heatOp (1 - δ) f S)))
  calc _ ≤ _ := htri
    _ ≤ C * ε + Cp * C * ε := add_le_add hb2 hmain
    _ = (Cp + 1) * C * ε := by ring

end

end

end

end Invariance.FKMW
