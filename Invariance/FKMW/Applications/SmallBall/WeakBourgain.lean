import Invariance.FKMW.Applications.Dichotomy
import Slice.Fourier.Noise.RegularizationStability
import Invariance.FKMW.Applications.FourthMoment.Main
import Invariance.FKMW.Applications.SmallBall.VarDichotomy
import Invariance.FKMW.Applications.SmallBall.IntervalMass
import Invariance.FKMW.Applications.SmallBall.Normalize

/-!
# A variance bound for `±1` slice functions without Bourgain's theorem

The Kindler–Safra argument on the slice (Theorem 8.5 of Filmus, Kindler, Mossel and Wimmer,
*Invariance principle on the slice*) needs a lower bound on the tail `‖g^{>k}‖²` in terms of
`Var g`, which the paper takes from Bourgain's theorem.  This file proves such a bound from
Lemmas 3.3 and 3.4 of Filmus, *A simple proof of the Kindler–Safra theorem* (whose cube version is
formalized in `Boolean.KindlerSafra`):

* **variance dichotomy** (`var_dichotomy`, from the low-degree fourth-moment bound
  `FourthMoment.slice_fourth_moment_uniform`): `Var g ≤ 36 ‖g^{>k}‖²` or `Var g ≥ c₀`;
* **small ball** (`interval_mass_le`, from `cor_cdf_distance_uniform` and Carbery–Wright): in the
  second case, normalising the low-degree part `h = g^{≤k}` to variance 1 and using that `g` equals
  its majority value `t₀` on a set of density `≥ 1/2` forces `‖g^{>k}‖² ≥ γ²/4`.

Results: `slice_boolean_variance_bound` (for low-degree influences `≤ τ₀`, `n ≥ N` and
`‖g^{>k}‖² ≤ A₀`, `Var g ≤ 36 ‖g^{>k}‖²`) and its consequence `bourgain_weak_uniform`, a bound of
the same shape as `bourgain_slice_uniform`.
-/

open Invariance.FKMW Invariance.FKMW

namespace Invariance.FKMW

section

namespace Applications
open Probability Slice

open scoped BigOperators

noncomputable section

section SmallBallMain

variable {n r : ℕ}

lemma ite_one_nonneg (P : Prop) [Decidable P] : 0 ≤ (if P then (1 : ℝ) else 0) := by
  split_ifs <;> norm_num

lemma avg_sq_sub_avg (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ) :
    avg (fun S : Slice n r => (f S - avg f) ^ 2) = sliceVar f := by
  have := nonempty_slice hr hrn
  have e : (fun S : Slice n r => (f S - avg f) ^ 2) =
      fun S => (f S ^ 2 + (-2 * avg f) * f S) + (avg f) ^ 2 := by
    funext S; ring
  rw [e, avg_add, avg_add, avg_const, avg_mul_left]
  unfold sliceVar; ring

/-- Chebyshev's inequality for slice averages: `Pr[|b| > γ] ≤ E[b²]/γ²`. -/
lemma avg_chebyshev (hr : 0 < r) (hrn : r < n) (b : Slice n r → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    avg (fun S : Slice n r => if γ < |b S| then (1 : ℝ) else 0) ≤
      (γ ^ 2)⁻¹ * avg (fun S : Slice n r => b S ^ 2) := by
  have := nonempty_slice hr hrn
  rw [← avg_mul_left]
  refine avg_le_avg fun S => ?_
  by_cases h : γ < |b S|
  · rw [if_pos h]
    have h1 : γ ^ 2 < |b S| ^ 2 := by nlinarith
    rw [sq_abs] at h1
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    linarith
  · rw [if_neg h]; positivity

lemma exists_majority (hr : 0 < r) (hrn : r < n) {g : Slice n r → ℝ} (hg : IsPlusMinusOne g) :
    ∃ t₀ : ℝ, (t₀ = 1 ∨ t₀ = -1) ∧
      1 / 2 ≤ avg (fun S : Slice n r => if g S = t₀ then (1 : ℝ) else 0) := by
  have := nonempty_slice hr hrn
  have hsum : avg (fun S : Slice n r => if g S = 1 then (1 : ℝ) else 0) +
      avg (fun S : Slice n r => if g S = -1 then (1 : ℝ) else 0) = 1 := by
    rw [← avg_add]
    have : (fun S : Slice n r => (if g S = 1 then (1 : ℝ) else 0) +
        (if g S = -1 then (1 : ℝ) else 0)) = fun _ => 1 := by
      funext S
      rcases hg S with h | h <;> simp [h] <;> norm_num
    rw [this, avg_const]
  by_cases h : 1 / 2 ≤ avg (fun S : Slice n r => if g S = 1 then (1 : ℝ) else 0)
  · exact ⟨1, Or.inl rfl, h⟩
  · exact ⟨-1, Or.inr rfl, by push Not at h; linarith⟩

set_option maxHeartbeats 1600000 in
/-- **Variance bound without Bourgain's theorem.**  For `0 < p₀ ≤ 1/2` and `k ≥ 1` there are
`τ₀, A₀ > 0` and `N` such that on every slice of density `r/n ∈ [p₀, 1-p₀]` with `n ≥ N`, every
`±1`-valued `g` whose degree-`≤ k` part has all influences `≤ τ₀` and with `‖g^{>k}‖² ≤ A₀`
satisfies `Var g ≤ 36 ‖g^{>k}‖²`. -/
theorem slice_boolean_variance_bound {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₀2 : p₀ ≤ 1 / 2) {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ τ₀ A₀ N : ℝ, 0 < τ₀ ∧ 0 < A₀ ∧ ∀ {n r : ℕ}, r ≤ n → 0 < n → p₀ ≤ (r : ℝ) / n →
      (r : ℝ) / n ≤ 1 - p₀ → N ≤ (n : ℝ) → ∀ g : Slice n r → ℝ, IsPlusMinusOne g →
      (∀ i : Fin n, sliceInfluence (lowPart k g) i ≤ τ₀) →
      sliceNormSq (highPart k g) ≤ A₀ → sliceVar g ≤ 36 * sliceNormSq (highPart k g) := by
  classical
  obtain ⟨K, hKpos, hFM⟩ := FourthMoment.slice_fourth_moment_uniform p₀ hp₀ hp₀2 k
  obtain ⟨τ₁, N₁, hτ₁, hMass⟩ := interval_mass_le hp₀ hp₀2 hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hK0 : 0 ≤ K := hKpos.le
  set c0 : ℝ := 1 / (12 * (2 * K + 6)) with hc0def
  have hc0 : 0 < c0 := by positivity
  set s0 : ℝ := Real.sqrt (c0 / 4) with hs0def
  have hs0 : 0 < s0 := Real.sqrt_pos.2 (by positivity)
  set cw : ℝ := Gaussian.CarberyWright.cwConst with hcwdef
  have hcw : 0 ≤ cw := Gaussian.CarberyWright.cwConst_nonneg
  set κ : ℝ := 1 / (8 * (cw * k + 1)) with hκdef
  have hκ : 0 < κ := by positivity
  set γ : ℝ := s0 * κ ^ k / 3 with hγdef
  have hγ : 0 < γ := by positivity
  refine ⟨τ₁ * c0 / 4, min (c0 / 4) (γ ^ 2 / 8), N₁, by positivity,
    lt_min (by positivity) (by positivity), ?_⟩
  intro n r hrn hn hlo hhi hN g hg hinf hA
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < r := by
    have : (0 : ℝ) < r := by
      have h1 : p₀ * n ≤ r := by rwa [le_div_iff₀ hnR] at hlo
      nlinarith
    exact_mod_cast this
  have hrn' : r < n := by
    have : (r : ℝ) < n := by
      have h1 : (r : ℝ) ≤ (1 - p₀) * n := by rwa [div_le_iff₀ hnR] at hhi
      nlinarith
    exact_mod_cast this
  have hne := nonempty_slice hr hrn'
  have h4 : ∀ u : Slice n r → ℝ, HasDegreeAtMost k u →
      avg (fun S => u S ^ 4) ≤ K * (avg (fun S => u S ^ 2)) ^ 2 :=
    fun u hu => hFM hrn hn hlo hhi u hu
  rcases var_dichotomy hr hrn' hK0 h4 hg with hdone | hbig
  · exact hdone
  exfalso
  set ε : ℝ := sliceNormSq (highPart k g) with hεdef
  have hε0 : 0 ≤ ε := avg_nonneg (fun S => sq_nonneg _)
  have hεc : ε ≤ c0 / 4 := hA.trans (min_le_left _ _)
  have hεγ : ε ≤ γ ^ 2 / 8 := hA.trans (min_le_right _ _)
  set h : Slice n r → ℝ := lowPart k g with hh
  set β : Slice n r → ℝ := highPart k g with hβ
  set m : ℝ := avg g with hm
  have hβ0 : avg β = 0 := avg_highPart_eq_zero hr hrn' k g
  have hgS : ∀ S, g S = h S + β S := fun S => by simp [hh, hβ, highPart]
  have hum : avg h = m := by
    have : avg g = avg h + avg β := by
      rw [← avg_add]; congr 1; funext S; exact hgS S
    rw [hβ0] at this; linarith
  have hV : avg (fun S => (g S - m) ^ 2) = sliceVar g := avg_sq_sub_avg hr hrn' g
  have hVc : c0 ≤ sliceVar g := hbig
  -- variance of `h`
  set Vh : ℝ := avg (fun S => (h S - m) ^ 2) with hVhdef
  have hVh : sliceVar g / 2 - ε ≤ Vh := by
    have hp : ∀ S, (g S - m) ^ 2 ≤ 2 * (h S - m) ^ 2 + 2 * β S ^ 2 := by
      intro S; rw [hgS S]; nlinarith [sq_nonneg ((h S - m) - β S)]
    have h1 := avg_le_avg hp
    rw [avg_add, avg_mul_left, avg_mul_left, hV] at h1
    have : avg (fun S => β S ^ 2) = ε := rfl
    rw [this] at h1
    linarith
  have hVh4 : c0 / 4 ≤ Vh := by linarith
  have hVhpos : 0 < Vh := lt_of_lt_of_le (by positivity) hVh4
  set σ : ℝ := Real.sqrt Vh with hσdef
  have hσpos : 0 < σ := Real.sqrt_pos.2 hVhpos
  have hσsq : σ ^ 2 = Vh := Real.sq_sqrt hVhpos.le
  have hσs0 : s0 ≤ σ := Real.sqrt_le_sqrt hVh4
  -- normalised function
  set ht : Slice n r → ℝ := normFn h m σ with hht
  have hhdeg : HasDegreeAtMost k h := fun s hs => degreeProj_lowPart_of_gt hr hrn' k g s hs
  have hdeg : ∀ s : ℕ, k < s → degreeProj s ht = 0 := hasDegree_normFn hr hrn' hhdeg m σ
  have hvar : avg (fun S : Slice n r => ht S ^ 2) - (avg ht) ^ 2 = 1 :=
    normFn_var hr hrn' h hum hσpos (by rw [hσsq])
  have hinfl : ∀ i : Fin n, sliceInfluence (n := n) (r := r) ht i ≤ τ₁ := by
    intro i
    rw [hht, sliceInfluence_normFn]
    have h1 : σ⁻¹ ^ 2 = (Vh)⁻¹ := by rw [inv_pow, hσsq]
    rw [h1]
    have h2 : (Vh)⁻¹ ≤ 4 / c0 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) hVh4 |>.trans_eq (by field_simp)
    have h3 := hinf i
    have h4' : 0 ≤ sliceInfluence (n := n) (r := r) h i := sliceInfluence_nonneg' h i
    calc Vh⁻¹ * sliceInfluence h i ≤ (4 / c0) * (τ₁ * c0 / 4) :=
          mul_le_mul h2 h3 h4' (by positivity)
      _ = τ₁ := by field_simp
  -- majority value
  obtain ⟨t₀, ht₀, hmaj⟩ := exists_majority hr hrn' hg
  -- the event `g = t₀` is contained in `|h - t₀| ≤ γ` or `|β| > γ`
  have hpt1 : ∀ S : Slice n r, (if g S = t₀ then (1 : ℝ) else 0) ≤
      (if |h S - t₀| ≤ γ then (1 : ℝ) else 0) + (if γ < |β S| then (1 : ℝ) else 0) := by
    intro S
    by_cases hg1 : g S = t₀
    · by_cases hb : γ < |β S|
      · rw [if_pos hg1, if_pos hb]
        have : 0 ≤ (if |h S - t₀| ≤ γ then (1 : ℝ) else 0) := ite_one_nonneg _
        linarith
      · push Not at hb
        have : |h S - t₀| ≤ γ := by
          have e : h S - t₀ = -β S := by rw [← hg1, hgS S]; ring
          rw [e, abs_neg]; exact hb
        rw [if_pos hg1, if_pos this, if_neg (not_lt.2 hb)]; norm_num
    · rw [if_neg hg1]
      have h1 : 0 ≤ (if |h S - t₀| ≤ γ then (1 : ℝ) else 0) := ite_one_nonneg _
      have h2 : 0 ≤ (if γ < |β S| then (1 : ℝ) else 0) := ite_one_nonneg _
      linarith
  -- containment in a normalised interval
  set w : ℝ := σ⁻¹ with hw
  have hwpos : 0 < w := inv_pos.2 hσpos
  set a : ℝ := w * (t₀ - m) - 2 * (γ * w) with hadef
  set η : ℝ := 3 * (γ * w) with hηdef
  have hηpos : 0 < η := by positivity
  have hpt2 : ∀ S : Slice n r, (if |h S - t₀| ≤ γ then (1 : ℝ) else 0) ≤
      (if a < ht S ∧ ht S ≤ a + η then (1 : ℝ) else 0) := by
    intro S
    by_cases hc : |h S - t₀| ≤ γ
    · have hc' := abs_le.1 hc
      have h1 : w * (h S - t₀) ≤ w * γ := mul_le_mul_of_nonneg_left hc'.2 hwpos.le
      have h2 : -(w * γ) ≤ w * (h S - t₀) := by
        have := mul_le_mul_of_nonneg_left hc'.1 hwpos.le
        linarith
      have hhs : ht S = w * (t₀ - m) + w * (h S - t₀) := by
        simp only [hht, normFn, hw]; ring
      have : a < ht S ∧ ht S ≤ a + η := by
        constructor
        · rw [hhs, hadef]; nlinarith [mul_pos hγ hwpos]
        · rw [hhs, hadef, hηdef]; nlinarith [mul_pos hγ hwpos]
      rw [if_pos hc, if_pos this]
    · rw [if_neg hc]; positivity
  have hmass := hMass hrn hn hlo hhi hN ht hdeg hvar hinfl a η hηpos
  have hcheb := avg_chebyshev hr hrn' β hγ
  have hsum := avg_le_avg hpt1
  rw [avg_add] at hsum
  have hmono2 := avg_le_avg hpt2
  have hβsq : avg (fun S : Slice n r => β S ^ 2) = ε := rfl
  rw [hβsq] at hcheb
  -- bound `η^{1/k} ≤ κ`
  have hηκ : η ≤ κ ^ k := by
    have hws : w ≤ s0⁻¹ := by
      rw [hw]; exact inv_anti₀ hs0 hσs0
    calc η = 3 * γ * w := by rw [hηdef]; ring
      _ ≤ 3 * γ * s0⁻¹ := mul_le_mul_of_nonneg_left hws (by positivity)
      _ = κ ^ k := by rw [hγdef]; field_simp
  have hηpow : η ^ (1 / (k : ℝ)) ≤ κ := by
    calc η ^ (1 / (k : ℝ)) ≤ (κ ^ k) ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow hηpos.le hηκ (by positivity)
      _ = κ := by rw [one_div, Real.pow_rpow_inv_natCast hκ.le (by omega)]
  have hcwk : cw * k * η ^ (1 / (k : ℝ)) ≤ 1 / 8 := by
    calc cw * k * η ^ (1 / (k : ℝ)) ≤ cw * k * κ :=
          mul_le_mul_of_nonneg_left hηpow (by positivity)
      _ ≤ 1 / 8 := by
          rw [hκdef, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [mul_nonneg hcw hk0.le]
  have hfin : (1 : ℝ) / 2 ≤ 1 / 8 + 1 / 8 + (γ ^ 2)⁻¹ * ε := by
    have hA1 : avg (fun S : Slice n r => if |h S - t₀| ≤ γ then (1 : ℝ) else 0) ≤ 1 / 4 := by
      refine hmono2.trans ?_
      linarith
    have hB1 := hcheb
    linarith
  have hε4 : γ ^ 2 / 4 ≤ ε := by
    have h1 : (1 : ℝ) / 4 ≤ (γ ^ 2)⁻¹ * ε := by linarith
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h1
    linarith
  have : 0 < γ ^ 2 := by positivity
  linarith

/-- **Bourgain-type variance bound used by the Kindler–Safra argument.**  For `C ≥ 1` there are
`c, W > 0`, depending on `p₀, k`, such that every `±1`-valued `g` with `Var g > 0` on a slice of
density in `[p₀, 1-p₀]`, whose degree-`≤ k` part has influences `≤ τ ≤ W⁻¹ (Var g)^C`, with
`n ≥ W/(Var g)^C`, satisfies `‖g^{>k}‖² ≥ c Var g/√k`.  This is the shape of
`bourgain_slice_uniform`, so it can replace it in `rounding_core`; it follows from
`slice_boolean_variance_bound` since `Var g ≤ 1`. -/
theorem bourgain_weak_uniform {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₀2 : p₀ ≤ 1 / 2) {k : ℕ} (hk : 1 ≤ k)
    {C : ℝ} (hC : 1 ≤ C) :
    ∃ c W : ℝ, 0 < c ∧ 0 < W ∧ ∀ {n r : ℕ}, r ≤ n → 0 < n → p₀ ≤ (r : ℝ) / n →
      (r : ℝ) / n ≤ 1 - p₀ → ∀ g : Slice n r → ℝ, IsPlusMinusOne g → 0 < sliceVar g →
      ∀ τ : ℝ, (∀ i : Fin n, sliceInfluence (lowPart k g) i ≤ τ) →
      τ ≤ W⁻¹ * sliceVar g ^ C → W / sliceVar g ^ C ≤ (n : ℝ) →
      c * (sliceVar g / Real.sqrt k) ≤ sliceNormSq (highPart k g) := by
  classical
  obtain ⟨τ₀, A₀, N, hτ₀, hA₀, H⟩ := slice_boolean_variance_bound hp₀ hp₀2 hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk : 1 ≤ Real.sqrt k := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
  refine ⟨min (1 / 36) A₀, max (1 / τ₀) (max N 1), by positivity,
    lt_of_lt_of_le one_pos ((le_max_right _ _).trans' (le_max_right _ _)), ?_⟩
  intro n r hrn hn hlo hhi g hg hV τ hinf hτ hn'
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < r := by
    have : (0 : ℝ) < r := by
      have h1 : p₀ * n ≤ r := by rwa [le_div_iff₀ hnR] at hlo
      nlinarith
    exact_mod_cast this
  have hrn' : r < n := by
    have : (r : ℝ) < n := by
      have h1 : (r : ℝ) ≤ (1 - p₀) * n := by rwa [div_le_iff₀ hnR] at hhi
      nlinarith
    exact_mod_cast this
  have hne := nonempty_slice hr hrn'
  set V := sliceVar g with hVdef
  set ε := sliceNormSq (highPart k g) with hε
  have hε0 : 0 ≤ ε := avg_nonneg (fun S => sq_nonneg _)
  have hV1 : V ≤ 1 := by
    have h1 : avg (fun S : Slice n r => g S ^ 2) ≤ 1 := avg_sq_le_one_of_pm hg
    have h2 : 0 ≤ (avg g) ^ 2 := sq_nonneg _
    unfold sliceVar at hVdef; rw [hVdef]; linarith
  set W : ℝ := max (1 / τ₀) (max N 1) with hW
  have hW1 : 1 ≤ W := (le_max_right _ _).trans' (le_max_right _ _)
  have hWpos : 0 < W := lt_of_lt_of_le one_pos hW1
  have hVC : V ^ C ≤ V := by
    have := Real.rpow_le_rpow_of_exponent_ge hV hV1 hC
    rwa [Real.rpow_one] at this
  have hVCpos : 0 < V ^ C := Real.rpow_pos_of_pos hV C
  -- regime of `slice_boolean_variance_bound`
  have hτ0 : τ ≤ τ₀ := by
    refine hτ.trans ?_
    have h1 : W⁻¹ * V ^ C ≤ W⁻¹ * 1 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact hVC.trans hV1
    have h2 : W⁻¹ ≤ τ₀ := by
      rw [inv_eq_one_div, div_le_iff₀ hWpos]
      have : 1 / τ₀ ≤ W := (le_max_left _ _)
      rw [div_le_iff₀ hτ₀] at this
      linarith
    linarith
  have hNn : N ≤ (n : ℝ) := by
    have h1 : W ≤ W / V ^ C := by
      rw [le_div_iff₀ hVCpos]
      have : V ^ C ≤ 1 := hVC.trans hV1
      nlinarith
    have h2 : N ≤ W := le_trans (le_max_left N 1) (le_max_right (1 / τ₀) (max N 1))
    linarith
  by_cases hsmall : ε ≤ A₀
  · have h36 := H hrn hn hlo hhi hNn g hg (fun i => (hinf i).trans hτ0) hsmall
    have hVpos : 0 < V := hV
    calc min (1 / 36) A₀ * (V / Real.sqrt k) ≤ (1 / 36) * (V / Real.sqrt k) := by
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (1 / 36) * V := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact div_le_self hVpos.le hsk
      _ ≤ ε := by linarith
  · push Not at hsmall
    calc min (1 / 36) A₀ * (V / Real.sqrt k) ≤ A₀ * (V / Real.sqrt k) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ A₀ * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hA₀.le
          calc V / Real.sqrt k ≤ V := div_le_self hV.le hsk
            _ ≤ 1 := hV1
      _ ≤ ε := by linarith

end SmallBallMain


end

end Applications

end

end Invariance.FKMW
