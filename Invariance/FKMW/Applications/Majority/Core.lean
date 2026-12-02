import Invariance.FKMW.Applications.Majority.GaussianSide
import Invariance.FKMW.Applications.Majority.HeatPositive
import Invariance.FKMW.Applications.Majority.Weights
import Invariance.FKMW.Noise.Syntactic
import Invariance.FKMW.Noise.TailLipschitz
import Invariance.FKMW.Noise.TailNorms
import Invariance.FKMW.Applications.HarmonicProjection.Levels
import Slice.Fourier.Noise.Stability

/-!
# Majority is Stablest on the slice: the parametrized core

`stab_le_of_params` is the body of the proof of Theorem 6.3 (Majority is Stablest on the slice,
§6) of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*, for explicit parameters:
noise `δ = ε`, a truncation degree `D`, and the invariance accuracy `ε`.  Writing `x = √ρ`,
`y = 1-ε`, `e_s = s(1-(s-1)/n)`, `a_s = ‖f^{=s}‖²`:

* `g = H_{1-ε} f` and `H = H_{√ρ} g` take values in `[0,1]` (`harmonicHeat_mem_Icc`), so
  `E_ν[Sq(H)] = ‖H‖² = ∑ x^{2e_s} y^{2e_s} a_s` and
  `stab^s_ρ[f] - E_ν[Sq(H)] = ∑ (ρ^{e_s} - ρ^{e_s} y^{2e_s}) a_s ≤ 2ε/(1-√ρ)` (the first of the
  four inequalities in the paper's proof);
* `R = ∑_{s ≤ D} y^{e_s} f^{=s}` and `A = U_{√ρ} R = ∑_{s≤D} x^s y^{e_s} f^{=s}` are low-degree
  truncations; `‖H - A‖ ≤ 2ε` (uses `D²·log(1/√ρ)/n ≤ ε` and `x^{D/2} ≤ ε`) and `‖R - g‖ ≤ ε`
  (uses `y^{D/2} ≤ ε`);
* the invariance principle (`thm_invariance`), applied to `A` with `Sq` and to `R` with
  `dist_{[0,1]}` and `id`, moves everything to Gaussian space, where
  `gaussian_sq_noise_le_borelGamma` (clamping + Borell) finishes (the other three inequalities).

This differs from the paper in one respect: the paper applies Corollary 5.12 (invariance under
noise) to the arbitrary-degree `g`, whose proof needs `‖g^{>d}‖_{𝒢_p} ≲ ‖g^{>d}‖_ν`, a step the
paper does not justify (`ERRATA.md` E129).  Here the truncation is done on the slice, before the
invariance principle, so only low-degree invariance is used.
-/

namespace Invariance.FKMW

section

namespace Applications

namespace Majority
open Slice Probability Gaussian Boolean

open Slice.Fourier
open Invariance.FKMW

noncomputable section

variable {n r : ℕ}

/-! ### Damping algebra -/

lemma dampOp_comp_dampOp (hr : 0 < r) (hrn : r < n) (c c' : ℕ → ℝ) (f : Slice n r → ℝ) :
    dampOp c (dampOp c' f) = dampOp (fun s => c s * c' s) f := by
  funext S
  unfold dampOp
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s ≤ maxDeg n r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [show degreeProj s (fun S => ∑ t ∈ Finset.range (maxDeg n r + 1), c' t * degreeProj t f S) =
    degreeProj s (dampOp c' f) from rfl, degreeProj_dampOp_of_le hr hrn c' f s hs']
  ring

lemma harmonicHeat_eq_dampOp (ρ : ℝ) (f : Slice n r → ℝ) :
    harmonicHeat ρ f = dampOp (fun s => ρ ^ heatExp n s) f := rfl

lemma dampOp_sub_dampOp (c c' : ℕ → ℝ) (f : Slice n r → ℝ) :
    (fun S => dampOp c f S - dampOp c' f S) = dampOp (fun s => c s - c' s) f := by
  funext S
  unfold dampOp
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

lemma l2NormSq_nonneg' (f : Slice n r → ℝ) : 0 ≤ l2NormSq (n := n) (m := r) f := by
  rw [l2NormSq_eq_avg_sq]
  unfold avg
  exact div_nonneg (Finset.sum_nonneg fun S _ => sq_nonneg _) (by positivity)

lemma l2NormSq_dampOp_le_mul (hr : 0 < r) (hrn : r < n) (c : ℕ → ℝ) (b : ℝ)
    (hc : ∀ s, s ≤ maxDeg n r → |c s| ≤ b) (f : Slice n r → ℝ) :
    l2NormSq (dampOp c f) ≤ b ^ 2 * l2NormSq f := by
  have := nonempty_slice hr hrn
  rw [l2NormSq_dampOp_eq hr hrn c f, l2NormSq_eq_sum_degreeProj_l2NormSq hr hrn f, Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs => ?_
  have hs' : s ≤ maxDeg n r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have h1 : c s ^ 2 ≤ b ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc s hs') 2
  exact mul_le_mul_of_nonneg_right h1 (l2NormSq_nonneg' _)

lemma avg_dampOp (hr : 0 < r) (hrn : r < n) (c : ℕ → ℝ) (hc0 : c 0 = 1) (f : Slice n r → ℝ) :
    avg (dampOp c f) = avg f := by
  have := nonempty_slice hr hrn
  have h1 := degreeProj_dampOp_of_le hr hrn c f 0 (Nat.zero_le _)
  rw [SpectralUtils.degreeProj_zero_eq_avg hr hrn] at h1
  have h2 := congrFun h1 (Classical.choice ‹Nonempty (Slice n r)›)
  rw [SpectralUtils.degreeProj_zero_eq_avg hr hrn f] at h2
  simpa [hc0] using h2

lemma l2NormSq_le_one_of_mem_Icc (f : Slice n r → ℝ) (hf : ∀ S, 0 ≤ f S ∧ f S ≤ 1) :
    l2NormSq (n := n) (m := r) f ≤ 1 := by
  rw [l2NormSq_eq_avg_sq]
  unfold avg
  rcases isEmpty_or_nonempty (Slice n r) with h | h
  · simp
  · rw [div_le_one (by exact_mod_cast Fintype.card_pos)]
    calc ∑ S, f S ^ 2 ≤ ∑ _S : Slice n r, (1 : ℝ) := Finset.sum_le_sum fun S _ => by
          nlinarith [hf S]
      _ = _ := by simp

lemma sliceNoiseStability_eq_sum (ρ : ℝ) (f : Slice n r → ℝ) :
    sliceNoiseStability (n := n) (m := r) ρ f =
      ∑ s ∈ Finset.range (maxDeg n r + 1),
        ρ ^ heatExp n s * l2NormSq (n := n) (m := r) (degreeProj s f) := rfl

/-! ### The low-degree truncations `R` and `A = U_{√ρ} R` -/

/-- Coefficients of `R = ∑_{s ≤ D'} y^{e_s} f^{=s}`. -/
def coeffR (n D' : ℕ) (y : ℝ) : ℕ → ℝ := fun s => if s ≤ D' then y ^ heatExp n s else 0

/-- Coefficients of `A = ∑_{s ≤ D'} x^s y^{e_s} f^{=s}`. -/
def coeffA (n D' : ℕ) (x y : ℝ) : ℕ → ℝ := fun s => x ^ s * coeffR n D' y s

lemma two_mul_le_of_le_maxDeg {s : ℕ} (hs : s ≤ maxDeg n r) : 2 * s ≤ n := by
  unfold maxDeg at hs
  have h1 : s ≤ r := le_trans hs (Nat.min_le_left _ _)
  have h2 : s ≤ n - r := le_trans hs (Nat.min_le_right _ _)
  omega

lemma abs_coeffR_le (hn : 0 < n) {D' : ℕ} (hD' : D' ≤ maxDeg n r) (y : ℝ) (hy0 : 0 < y)
    (hy1 : y ≤ 1) (s : ℕ) : |coeffR n D' y s| ≤ 1 := by
  unfold coeffR
  split_ifs with h
  · have he := heatExp_nonneg hn (two_mul_le_of_le_maxDeg (r := r) (le_trans h hD'))
    rw [abs_of_nonneg (Real.rpow_nonneg hy0.le _)]
    exact Real.rpow_le_one hy0.le hy1 he
  · simp

lemma abs_coeffA_le (hn : 0 < n) {D' : ℕ} (hD' : D' ≤ maxDeg n r) (x y : ℝ) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1) (s : ℕ) : |coeffA n D' x y s| ≤ 1 := by
  unfold coeffA
  rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 s)]
  have h1 := pow_le_one₀ (n := s) hx0 hx1
  have h2 := abs_coeffR_le (r := r) hn hD' y hy0 hy1 s
  have h3 := abs_nonneg (coeffR n D' y s)
  nlinarith [pow_nonneg hx0 s]

/-- **Slice part of the proof** (the first inequality of the paper's proof, and the truncation):
for `f` with values in `[0,1]`, `stab^s_ρ[f] ≤ E_ν[Sq(A)] + (2/(1-√ρ) + 4) ε` and
`E_ν[dist_{[0,1]}(R)] ≤ ε`. -/
theorem slice_part (hr : 0 < r) (hrn : r < n) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (D : ℕ)
    (hxD : ∀ t : ℝ, (D : ℝ) / 2 ≤ t → Real.sqrt ρ ^ t ≤ ε)
    (hyD : ∀ t : ℝ, (D : ℝ) / 2 ≤ t → (1 - ε) ^ t ≤ ε)
    (hnD : (-Real.log (Real.sqrt ρ)) * (D : ℝ) ^ 2 / n ≤ ε)
    (f : Slice n r → ℝ) (hf : ∀ S, 0 ≤ f S ∧ f S ≤ 1) :
    sliceNoiseStability (n := n) (m := r) ρ f ≤
        avg (fun S => clampedSq (dampOp (coeffA n (min D (maxDeg n r)) (Real.sqrt ρ) (1 - ε)) f S)) +
          (2 / (1 - Real.sqrt ρ) + 4) * ε ∧
      avg (fun S => distToUnitInterval (dampOp (coeffR n (min D (maxDeg n r)) (1 - ε)) f S)) ≤ ε := by
  have hn : 0 < n := hr.trans hrn
  have := nonempty_slice hr hrn
  set x : ℝ := Real.sqrt ρ with hx
  set y : ℝ := 1 - ε with hy
  set D' : ℕ := min D (maxDeg n r) with hD'
  have hx0 : 0 < x := Real.sqrt_pos.mpr hρ0
  have hx1 : x < 1 := by rw [hx, Real.sqrt_lt' one_pos]; simpa using hρ1
  have hy0 : 0 < y := by linarith
  have hy1 : y ≤ 1 := by linarith
  have hκ : 0 ≤ -Real.log x := by linarith [Real.log_nonpos hx0.le hx1.le]
  have hfn : l2NormSq (n := n) (m := r) f ≤ 1 := l2NormSq_le_one_of_mem_Icc f hf
  have hfn0 : 0 ≤ l2NormSq (n := n) (m := r) f := l2NormSq_nonneg' f
  -- degree facts
  have hdeg : ∀ s ∈ Finset.range (maxDeg n r + 1), s ≤ maxDeg n r ∧ 2 * s ≤ n ∧
      (s : ℝ) / 2 ≤ heatExp n s ∧ heatExp n s ≤ s ∧ 0 ≤ heatExp n s := by
    intro s hs
    have hs' : s ≤ maxDeg n r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have h2 := two_mul_le_of_le_maxDeg (r := r) hs'
    exact ⟨hs', h2, half_le_heatExp hn h2, heatExp_le n s, heatExp_nonneg hn h2⟩
  -- the noisy functions
  set g := harmonicHeat y f with hg
  set H := harmonicHeat x g with hH
  have hg01 : ∀ S, 0 ≤ g S ∧ g S ≤ 1 := harmonicHeat_mem_Icc hr hrn y hy0 hy1 f hf
  have hH01 : ∀ S, 0 ≤ H S ∧ H S ≤ 1 := harmonicHeat_mem_Icc hr hrn x hx0 hx1.le g hg01
  have hHd : H = dampOp (fun s => x ^ heatExp n s * y ^ heatExp n s) f := by
    rw [hH, hg, harmonicHeat_eq_dampOp, harmonicHeat_eq_dampOp (ρ := y), dampOp_comp_dampOp hr hrn]
  -- (1): stab ≤ E[Sq H] + 2ε/(1-x)
  have hstep1 : sliceNoiseStability (n := n) (m := r) ρ f ≤
      avg (fun S => clampedSq (H S)) + 2 / (1 - x) * ε := by
    have hSq : avg (fun S => clampedSq (H S)) = l2NormSq (n := n) (m := r) H := by
      rw [l2NormSq_eq_avg_sq]
      congr 1; funext S
      exact clampedSq_eq_sq_of_mem_Icc01 (hH01 S).1 (hH01 S).2
    rw [hSq, hHd, l2NormSq_dampOp_eq hr hrn, sliceNoiseStability_eq_sum]
    have hρx : ∀ e : ℝ, ρ ^ e = (x ^ e) ^ 2 := by
      intro e
      rw [sq, ← Real.mul_rpow hx0.le hx0.le, hx, Real.mul_self_sqrt hρ0.le]
    have hsum : ∑ s ∈ Finset.range (maxDeg n r + 1),
          ρ ^ heatExp n s * l2NormSq (n := n) (m := r) (degreeProj s f) -
        ∑ s ∈ Finset.range (maxDeg n r + 1),
          (x ^ heatExp n s * y ^ heatExp n s) ^ 2 * l2NormSq (n := n) (m := r) (degreeProj s f) ≤
        ∑ s ∈ Finset.range (maxDeg n r + 1),
          2 * (1 - y) / (1 - x) * l2NormSq (n := n) (m := r) (degreeProj s f) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun s hs => ?_
      obtain ⟨-, -, he1, he2, -⟩ := hdeg s hs
      rw [hρx, ← sub_mul]
      exact mul_le_mul_of_nonneg_right
        (regularization_weight_le x y hx0 hx1 hy0 hy1 s _ he1 he2) (l2NormSq_nonneg' _)
    rw [← Finset.mul_sum, ← l2NormSq_eq_sum_degreeProj_l2NormSq hr hrn f] at hsum
    have h1y : 1 - y = ε := by rw [hy]; ring
    rw [h1y] at hsum
    have hc : 0 ≤ 2 * ε / (1 - x) := div_nonneg (by linarith) (by linarith)
    have : 2 * ε / (1 - x) * l2NormSq (n := n) (m := r) f ≤ 2 / (1 - x) * ε := by
      calc 2 * ε / (1 - x) * l2NormSq (n := n) (m := r) f ≤ 2 * ε / (1 - x) * 1 :=
            mul_le_mul_of_nonneg_left hfn hc
        _ = 2 / (1 - x) * ε := by ring
    linarith
  -- (2): E[Sq H] ≤ E[Sq A] + 4ε
  set A := dampOp (coeffA n D' x y) f with hA
  have hstep2 : avg (fun S => clampedSq (H S)) ≤ avg (fun S => clampedSq (A S)) + 4 * ε := by
    have hlip : LipschitzWith ⟨2, by norm_num⟩ clampedSq := by
      have := clampedSq_lipschitz; exact this
    have h := abs_avg_comp_sub_le hr hrn H A clampedSq 2 (by norm_num) hlip
    have hdiff : l2NormSq (n := n) (m := r) (fun S => H S - A S) ≤ (2 * ε) ^ 2 := by
      rw [hHd, hA, dampOp_sub_dampOp]
      refine (l2NormSq_dampOp_le_mul hr hrn _ (2 * ε) ?_ f).trans ?_
      · intro s hs
        have h2 := two_mul_le_of_le_maxDeg (r := r) hs
        have he1 := half_le_heatExp hn h2
        have he2 := heatExp_le n s
        have he0 := heatExp_nonneg hn h2
        unfold coeffA coeffR
        have hye0 : 0 ≤ y ^ heatExp n s := Real.rpow_nonneg hy0.le _
        have hye1 : y ^ heatExp n s ≤ 1 := Real.rpow_le_one hy0.le hy1 he0
        split_ifs with hsD
        · -- low degree: `y^e (x^e - x^s)`
          have hsD' : s ≤ D := le_trans hsD (Nat.min_le_left _ _)
          obtain ⟨hpos, hle⟩ := rpow_sub_rpow_le x hx0 hx1.le (heatExp n s) s he0 he2
          rw [Real.rpow_natCast] at hpos hle
          have hsq : (s : ℝ) - heatExp n s ≤ (D : ℝ) ^ 2 / n := by
            refine (sub_heatExp_le n s).trans ?_
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
            have : (s : ℝ) ≤ D := by exact_mod_cast hsD'
            nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
          have hk : (-Real.log x) * ((s : ℝ) - heatExp n s) ≤ ε := by
            calc (-Real.log x) * ((s : ℝ) - heatExp n s) ≤ (-Real.log x) * ((D : ℝ) ^ 2 / n) :=
                  mul_le_mul_of_nonneg_left hsq hκ
              _ = (-Real.log x) * (D : ℝ) ^ 2 / n := by ring
              _ ≤ ε := hnD
          have e : x ^ heatExp n s * y ^ heatExp n s - x ^ s * y ^ heatExp n s =
              y ^ heatExp n s * (x ^ heatExp n s - x ^ s) := by ring
          rw [e, abs_of_nonneg (mul_nonneg hye0 hpos)]
          calc y ^ heatExp n s * (x ^ heatExp n s - x ^ s) ≤ 1 * (x ^ heatExp n s - x ^ s) :=
                mul_le_mul_of_nonneg_right hye1 hpos
            _ ≤ ε := by linarith
            _ ≤ 2 * ε := by linarith
        · -- high degree: `x^e y^e ≤ x^e ≤ ε`
          have hsD : D < s := by
            by_contra h; push Not at h
            exact hsD (le_min h hs)
          have hDs : (D : ℝ) / 2 ≤ heatExp n s := by
            have : (D : ℝ) ≤ s := by exact_mod_cast hsD.le
            linarith
          have hxe := hxD _ hDs
          have hxe0 : 0 ≤ x ^ heatExp n s := Real.rpow_nonneg hx0.le _
          rw [mul_zero, sub_zero, abs_of_nonneg (mul_nonneg hxe0 hye0)]
          calc x ^ heatExp n s * y ^ heatExp n s ≤ x ^ heatExp n s * 1 :=
                mul_le_mul_of_nonneg_left hye1 hxe0
            _ ≤ 2 * ε := by linarith
      · calc (2 * ε) ^ 2 * l2NormSq (n := n) (m := r) f ≤ (2 * ε) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hfn (sq_nonneg _)
          _ = (2 * ε) ^ 2 := by ring
    have hsqrt : Real.sqrt (l2NormSq (n := n) (m := r) (fun S => H S - A S)) ≤ 2 * ε := by
      calc Real.sqrt _ ≤ Real.sqrt ((2 * ε) ^ 2) := Real.sqrt_le_sqrt hdiff
        _ = 2 * ε := Real.sqrt_sq (by linarith)
    have := (abs_le.mp h).2
    linarith
  -- dist bound for `R`
  set R := dampOp (coeffR n D' y) f with hR
  have hstep3 : avg (fun S => distToUnitInterval (R S)) ≤ ε := by
    have h := abs_avg_comp_sub_le hr hrn R g distToUnitInterval 1 (by norm_num)
      (by have := distToUnitInterval_lipschitz; exact this)
    have hg0 : avg (fun S => distToUnitInterval (g S)) = 0 := by
      have : (fun S => distToUnitInterval (g S)) = fun _ => 0 := by
        funext S
        unfold distToUnitInterval
        have := hg01 S
        split_ifs <;> linarith
      rw [this]; unfold avg; simp
    have hdiff : l2NormSq (n := n) (m := r) (fun S => R S - g S) ≤ ε ^ 2 := by
      rw [hR, hg, harmonicHeat_eq_dampOp, dampOp_sub_dampOp]
      refine (l2NormSq_dampOp_le_mul hr hrn _ ε ?_ f).trans ?_
      · intro s hs
        have h2 := two_mul_le_of_le_maxDeg (r := r) hs
        have he1 := half_le_heatExp hn h2
        unfold coeffR
        split_ifs with hsD
        · simp [hε0.le]
        · have hsD : D < s := by
            by_contra h; push Not at h
            exact hsD (le_min h hs)
          have hDs : (D : ℝ) / 2 ≤ heatExp n s := by
            have : (D : ℝ) ≤ s := by exact_mod_cast hsD.le
            linarith
          rw [zero_sub, abs_neg, abs_of_nonneg (Real.rpow_nonneg hy0.le _)]
          exact hyD _ hDs
      · calc ε ^ 2 * l2NormSq (n := n) (m := r) f ≤ ε ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hfn (sq_nonneg _)
          _ = ε ^ 2 := by ring
    have hsqrt : Real.sqrt (l2NormSq (n := n) (m := r) (fun S => R S - g S)) ≤ ε := by
      calc Real.sqrt _ ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hdiff
        _ = ε := Real.sqrt_sq hε0.le
    rw [hg0, sub_zero] at h
    have := (abs_le.mp h).2
    linarith
  refine ⟨?_, hstep3⟩
  have : 2 / (1 - x) * ε + 4 * ε = (2 / (1 - x) + 4) * ε := by ring
  linarith

/-! ### Gaussian identification of `A` -/

/-- The polynomial `Q(z) = R̃(√(p(1-p)) z + p)` in standard Gaussian coordinates. -/
def stdPolyR (p : ℝ) (D' : ℕ) (y : ℝ) (f : Slice n r → ℝ) : MultilinearPoly n :=
  stdCoeffPoly p (toMultilinearPoly (harmonicExtension (dampOp (coeffR n D' y) f)))

lemma eval_stdPolyR (p : ℝ) (D' : ℕ) (y : ℝ) (f : Slice n r → ℝ) (z : Fin n → ℝ) :
    (stdPolyR p D' y f).eval z =
      harmonicExtension (dampOp (coeffR n D' y) f) (fun i => p + Real.sqrt (p * (1 - p)) * z i) := by
  rw [stdPolyR, eval_stdCoeffPoly, harmonicExtension_eval_toMultilinearPoly]
  congr 1; funext i; ring

/-- `Ã(p + √(p(1-p)) z) = (U_{√ρ} Q)(z)`: the harmonic extension of `A = U_x R` is the syntactic
noise of `R̃`, and harmonic polynomials are invariant under `x ↦ x + c·1`. -/
lemma harmonicExtension_coeffA_eq (hr : 0 < r) (hrn : r < n) (p x y : ℝ) (D' : ℕ)
    (f : Slice n r → ℝ) (z : Fin n → ℝ) :
    harmonicExtension (dampOp (coeffA n D' x y) f) (fun i => p + Real.sqrt (p * (1 - p)) * z i) =
      (_root_.Slice.MultilinearPoly.scaleByCard x (stdPolyR p D' y f)).eval z := by
  have hA : dampOp (coeffA n D' x y) f = heatOp x (dampOp (coeffR n D' y) f) := by
    rw [← dampOp_heatOp, dampOp_comp_dampOp hr hrn]; rfl
  rw [hA, ← harmonicExtension_eval_toMultilinearPoly, toMultilinearPoly_harmonicExtension_heatOp hr hrn,
    _root_.Slice.MultilinearPoly.eval_scaleByCard, harmonicExtension_eval_toMultilinearPoly,
    _root_.Slice.MultilinearPoly.eval_scaleByCard, eval_stdPolyR]
  rw [← _root_.Slice.MultilinearPoly.harmonicExtension_shift_invariant (dampOp (coeffR n D' y) f)
    (fun i => p + Real.sqrt (p * (1 - p)) * (x * z i)) (x * p - p)]
  congr 1; funext i; ring

/-! ### The parametrized core -/

lemma r_pos_lt_of_p {n r : ℕ} (hrn : r ≤ n) (hn : 0 < n) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hp : p = (r : ℝ) / n) : 0 < r ∧ r < n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rcases Nat.eq_zero_or_pos r with h | h
    · subst h; simp at hp; linarith
    · exact h
  · rcases lt_or_eq_of_le hrn with h | h
    · exact h
    · subst h; rw [div_self hn'.ne'] at hp; linarith

/-- **Majority is Stablest, parametrized core, truncation form.**  As `stab_le_of_params`, but
the influence hypothesis is only asked of the degree-`≤ D` dampings `∑_{s ≤ D} c_s f^{=s}`
(`|c_s| ≤ 1`), which are the only functions the invariance principle is applied to.  This is the
form used by `majority_is_stablest_cubeInfluence`. -/
theorem stab_le_of_params_trunc (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ε : ℝ), 0 < ε → ε < 1 → ∀ (D : ℕ),
      (∀ t : ℝ, (D : ℝ) / 2 ≤ t → Real.sqrt ρ ^ t ≤ ε) →
      (∀ t : ℝ, (D : ℝ) / 2 ≤ t → (1 - ε) ^ t ≤ ε) →
      ∀ {n r : ℕ}, r ≤ n → 0 < n → p = (r : ℝ) / n →
      (-Real.log (Real.sqrt ρ)) * (D : ℝ) ^ 2 / n ≤ ε →
      IpPaper p ^ (D : ℝ) / ε ^ (120 : ℝ) ≤ n →
      ∀ (f : Slice n r → ℝ), (∀ S, 0 ≤ f S ∧ f S ≤ 1) →
      ∀ τ : ℝ, (∀ c : ℕ → ℝ, (∀ s, |c s| ≤ 1) → (∀ s, D < s → c s = 0) →
        ∀ i, sliceInfluence (dampOp c f) i ≤ τ) →
      τ ≤ IpPaper p ^ (-(D : ℝ)) * ε ^ (120 : ℝ) →
      sliceNoiseStability (n := n) (m := r) ρ f ≤ borelGamma ρ (avg f) + K * ε := by
  obtain ⟨Cp, hCp, hinv⟩ := thm_invariance p hp0 hp1
  obtain ⟨L, hL, hgauss⟩ := gaussian_sq_noise_le_borelGamma ρ ⟨hρ0, hρ1⟩
  have hx0 : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ0
  have hx1 : Real.sqrt ρ < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hρ1
  have hx1' : 0 < 1 - Real.sqrt ρ := by linarith
  refine ⟨2 / (1 - Real.sqrt ρ) + 4 + 2 * Cp + (2 + L) * (1 + Cp) + L * Cp, by positivity, ?_⟩
  intro ε hε0 hε1 D hxD hyD n r hrn hn hp hnD hnI f hf τ hτ hτI
  obtain ⟨hr, hrn'⟩ := r_pos_lt_of_p hrn hn p hp0 hp1 hp
  set x : ℝ := Real.sqrt ρ with hx
  set y : ℝ := 1 - ε with hy
  have hy0 : 0 < y := by linarith
  have hy1 : y ≤ 1 := by linarith
  set D' : ℕ := min D (maxDeg n r) with hD'
  have hD'max : D' ≤ maxDeg n r := Nat.min_le_right _ _
  obtain ⟨hS1, hS2⟩ := slice_part hr hrn' ρ hρ0 hρ1 ε hε0 hε1 D hxD hyD hnD f hf
  -- the invariance regime at degree `D' ≤ D`
  have hD'le : (D' : ℝ) ≤ D := by exact_mod_cast Nat.min_le_left _ _
  have hIp1 := one_le_IpPaper p
  have hε120 : 0 ≤ ε ^ (120 : ℝ) := Real.rpow_nonneg hε0.le _
  have hτ' : τ ≤ IpPaper p ^ (-(D' : ℝ)) * ε ^ (120 : ℝ) := by
    refine hτI.trans (mul_le_mul_of_nonneg_right ?_ hε120)
    exact Real.rpow_le_rpow_of_exponent_le hIp1 (neg_le_neg hD'le)
  have hn' : IpPaper p ^ (D' : ℝ) / ε ^ (120 : ℝ) ≤ n := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hε120) hnI
    exact Real.rpow_le_rpow_of_exponent_le hIp1 hD'le
  have hd : D' ≤ harmonicExtensionDegree (dampOp (coeffA n D' x y) f) := hD'max
  have hdR : D' ≤ harmonicExtensionDegree (dampOp (coeffR n D' y) f) := hD'max
  have hdegA : ∀ s : ℕ, D' < s → degreeProj s (dampOp (coeffA n D' x y) f) = 0 :=
    degreeProj_dampOp_eq_zero hr hrn' _ D' (fun s hs => by
      simp [coeffA, coeffR, Nat.not_le.mpr hs]) f
  have hdegR : ∀ s : ℕ, D' < s → degreeProj s (dampOp (coeffR n D' y) f) = 0 :=
    degreeProj_dampOp_eq_zero hr hrn' _ D' (fun s hs => by
      simp [coeffR, Nat.not_le.mpr hs]) f
  have hcA := abs_coeffA_le (r := r) hn hD'max x y hx0.le hx1.le hy0 hy1
  have hcR := abs_coeffR_le (r := r) hn hD'max y hy0 hy1
  have hcA0 : coeffA n D' x y 0 = 1 := by simp [coeffA, coeffR, heatExp_zero]
  have hcR0 : coeffR n D' y 0 = 1 := by simp [coeffR, heatExp_zero]
  have hvarf : avg (fun S => f S ^ 2) - (avg f) ^ 2 ≤ 1 := by
    have h1 := l2NormSq_le_one_of_mem_Icc f hf
    rw [l2NormSq_eq_avg_sq] at h1
    exact (sub_le_self _ (sq_nonneg (avg f))).trans h1
  have hvarA := (variance_dampOp_le hr hrn' _ hcA hcA0 f).trans hvarf
  have hvarR := (variance_dampOp_le hr hrn' _ hcR hcR0 f).trans hvarf
  have hinfA : ∀ i, sliceInfluence (dampOp (coeffA n D' x y) f) i ≤ τ :=
    hτ _ hcA (fun s hs => by
      have h' : ¬ s ≤ D' := by rw [hD']; omega
      simp [coeffA, coeffR, h'])
  have hinfR : ∀ i, sliceInfluence (dampOp (coeffR n D' y) f) i ≤ τ :=
    hτ _ hcR (fun s hs => by
      have h' : ¬ s ≤ D' := by rw [hD']; omega
      simp [coeffR, h'])
  -- three applications of the invariance principle
  have hlipSq : LipschitzWith ⟨2, by norm_num⟩ clampedSq := by
    have := clampedSq_lipschitz; exact this
  have hlipD : LipschitzWith ⟨1, by norm_num⟩ distToUnitInterval := by
    have := distToUnitInterval_lipschitz; exact this
  have hlipId : LipschitzWith ⟨1, by norm_num⟩ (fun t : ℝ => t) := by
    have := LipschitzWith.id (α := ℝ); exact this
  have hI1 := hinv hrn hn _ D' hd hdegA hp clampedSq 2 (by norm_num) hlipSq hvarA τ hinfA ε
    hε0 hε1.le hτ' hn' Endpoint.gaussian
  have hI2 := hinv hrn hn _ D' hdR hdegR hp distToUnitInterval 1 (by norm_num) hlipD hvarR τ hinfR ε
    hε0 hε1.le hτ' hn' Endpoint.gaussian
  have hI3 := hinv hrn hn _ D' hdR hdegR hp (fun t => t) 1 (by norm_num) hlipId hvarR τ hinfR ε
    hε0 hε1.le hτ' hn' Endpoint.gaussian
  -- identify the Gaussian sides
  set Q := stdPolyR p D' y f with hQ
  have hE1 : endpointMean (n := n) (r := r) Endpoint.gaussian p (dampOp (coeffA n D' x y) f)
      clampedSq = Gaussian.gaussianMean n (fun z =>
        clampedSq ((_root_.Slice.MultilinearPoly.scaleByCard x Q).eval z)) := by
    simp only [endpointMean, gaussianMeanP]
    congr 1; funext z
    rw [harmonicExtension_coeffA_eq hr hrn' p x y D' f z]
  have hE2 : endpointMean (n := n) (r := r) Endpoint.gaussian p (dampOp (coeffR n D' y) f)
      distToUnitInterval = Gaussian.gaussianMean n (fun z => distToUnitInterval (Q.eval z)) := by
    simp only [endpointMean, gaussianMeanP]
    congr 1; funext z
    rw [hQ, eval_stdPolyR]
  have hE3 : endpointMean (n := n) (r := r) Endpoint.gaussian p (dampOp (coeffR n D' y) f)
      (fun t => t) = Gaussian.gaussianMean n (fun z => Q.eval z) := by
    simp only [endpointMean, gaussianMeanP]
    congr 1; funext z
    rw [hQ, eval_stdPolyR]
  rw [hE1] at hI1
  rw [hE2] at hI2
  rw [hE3, avg_dampOp hr hrn' _ hcR0 f] at hI3
  have hG := hgauss Q (avg f)
  have hη : Gaussian.gaussianMean n (fun z => distToUnitInterval (Q.eval z)) ≤ ε + Cp * ε := by
    have := (abs_le.mp hI2).2; linarith
  have hm : |Gaussian.gaussianMean n (fun z => Q.eval z) - avg f| ≤ Cp * ε := by
    simpa using hI3
  have h1 := (abs_le.mp hI1).1
  have hη' := mul_le_mul_of_nonneg_left hη (by linarith : (0 : ℝ) ≤ 2 + L)
  have hm' := mul_le_mul_of_nonneg_left hm hL
  nlinarith only [hS1, hS2, h1, hG, hη', hm']

/-- **Majority is Stablest, parametrized core** (the proof of Theorem 6.3).  For `0 < p, ρ < 1`
there is `K ≥ 0`, depending only on `p` and `ρ`, such that for noise/accuracy `0 < ε < 1`,
truncation degree `D` satisfying `√ρ^{D/2} ≤ ε`, `(1-ε)^{D/2} ≤ ε`, `D² log(1/√ρ)/n ≤ ε`, and the
invariance regime `n ≥ I_p^D/ε^{120}`, every `[0,1]`-valued `f` on the slice of density `p` whose
influences are at most `τ ≤ I_p^{-D} ε^{120}` satisfies `stab^s_ρ[f] ≤ Γ_ρ(E f) + K ε`. -/
theorem stab_le_of_params (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ε : ℝ), 0 < ε → ε < 1 → ∀ (D : ℕ),
      (∀ t : ℝ, (D : ℝ) / 2 ≤ t → Real.sqrt ρ ^ t ≤ ε) →
      (∀ t : ℝ, (D : ℝ) / 2 ≤ t → (1 - ε) ^ t ≤ ε) →
      ∀ {n r : ℕ}, r ≤ n → 0 < n → p = (r : ℝ) / n →
      (-Real.log (Real.sqrt ρ)) * (D : ℝ) ^ 2 / n ≤ ε →
      IpPaper p ^ (D : ℝ) / ε ^ (120 : ℝ) ≤ n →
      ∀ (f : Slice n r → ℝ), (∀ S, 0 ≤ f S ∧ f S ≤ 1) →
      ∀ τ : ℝ, (∀ i, sliceInfluence f i ≤ τ) → τ ≤ IpPaper p ^ (-(D : ℝ)) * ε ^ (120 : ℝ) →
      sliceNoiseStability (n := n) (m := r) ρ f ≤ borelGamma ρ (avg f) + K * ε := by
  obtain ⟨K, hK, h⟩ := stab_le_of_params_trunc p hp0 hp1 ρ hρ0 hρ1
  refine ⟨K, hK, fun ε hε0 hε1 D hxD hyD n r hrn hn hp hnD hnI f hf τ hτ hτI => ?_⟩
  obtain ⟨hr, hrn'⟩ := r_pos_lt_of_p hrn hn p hp0 hp1 hp
  exact h ε hε0 hε1 D hxD hyD hrn hn hp hnD hnI f hf τ
    (fun c hc _ i => (sliceInfluence_dampOp_le hr hrn' c hc f i).trans (hτ i)) hτI

end

end Majority

end Applications

end

end Invariance.FKMW
