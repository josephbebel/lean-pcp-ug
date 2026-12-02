import Boolean.KindlerSafra.Dichotomy
import Boolean.KindlerSafra.InvarianceCube

/-!
# Kindler–Safra on the p-biased cube: the main theorem

This file proves the theorem of §3 of Yuval Filmus's note *A simple proof of the Kindler–Safra
theorem* (2022), specialised to Boolean `f`, from the dichotomy (`dichotomy_main`) and the
small-ball estimate for low-influence low-degree functions (`smallBall_lowInfluence`).

* **Lemma 3.4 (repaired).** The note applies the invariance principle to the restriction `f_z`,
  which is only *close* to degree `d`. We apply it to the truncation `h = f_z^{≤d}` instead,
  normalised to mean `0` and variance `1`: `Var h = Var f_z - tail(f_z) ≥ c₀/2`, its influences are
  at most those of `f_z`, and by Chebyshev `h` is within `γ'` of a value `v ∈ {0,1}` with
  probability `≥ 1/2 - tail(f_z)/γ'²`. The small-ball estimate makes this impossible once the
  tail and the influences are small (`variance_lt_of_lowInfluence`).
* **Lemma 3.5.** The `J`-junta `g₀ x = E[f_{x ∩ J}]` has `E(f - g₀)² = ∑_z wt(z) Var(f_z)`
  (`expect_sq_sub_juntaAvg`).
* **Theorem 3.6 (Boolean form).** Rounding `g₀` to `{0,1}` at most quadruples the distance.
* `kindler_safra_cube_uniform` and `kindler_safra_cube`: the resulting junta theorem, uniformly
  for `p ∈ [a, b]` and for fixed `p`.
-/

open Finset Gaussian

namespace Boolean.KindlerSafra
section
open Boolean.Friedgut

noncomputable section

variable {n : ℕ} {p : ℝ}

/-! ### Linearity of `expect`, `fhat`, `inf` -/

theorem expect_mono_of_le {A B : Finset (Fin n) → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (h : ∀ x, A x ≤ B x) : Boolean.Friedgut.expect p A ≤ Boolean.Friedgut.expect p B :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (pointMass_pos hp0 hp1 x).le

theorem expect_const_mul' (c : ℝ) (f : Finset (Fin n) → ℝ) :
    Boolean.Friedgut.expect p (fun x => c * f x) = c * Boolean.Friedgut.expect p f := by
  unfold Boolean.Friedgut.expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem expect_sq_sub_const (f : Finset (Fin n) → ℝ) (m : ℝ) :
    Boolean.Friedgut.expect p (fun x => (f x - m) ^ 2) = Boolean.Friedgut.expect p (fun x => f x ^ 2) - 2 * m * Boolean.Friedgut.expect p f + m ^ 2 := by
  have hs := sum_pointMass (n := n) p
  unfold Boolean.Friedgut.expect
  rw [show m ^ 2 = m ^ 2 * ∑ x : Finset (Fin n), pointMass p x by rw [hs, mul_one],
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem expect_sq_sub_mean (f : Finset (Fin n) → ℝ) :
    Boolean.Friedgut.expect p (fun x => (f x - Boolean.Friedgut.expect p f) ^ 2) = variance p f := by
  rw [expect_sq_sub_const, variance]; ring

theorem expect_scale_sub_mean (s : ℝ) (h : Finset (Fin n) → ℝ) :
    Boolean.Friedgut.expect p (fun x => s * (h x - Boolean.Friedgut.expect p h)) = 0 := by
  have hs := sum_pointMass (n := n) p
  rw [expect_const_mul']
  have : Boolean.Friedgut.expect p (fun x => h x - Boolean.Friedgut.expect p h) = Boolean.Friedgut.expect p h - Boolean.Friedgut.expect p h * ∑ x : Finset (Fin n), pointMass p x := by
    unfold Boolean.Friedgut.expect
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [this, hs]; ring

theorem expect_sq_scale_sub_mean (s : ℝ) (h : Finset (Fin n) → ℝ) :
    Boolean.Friedgut.expect p (fun x => (s * (h x - Boolean.Friedgut.expect p h)) ^ 2) = s ^ 2 * variance p h := by
  rw [← expect_sq_sub_mean, ← expect_const_mul']
  congr 1; funext x; ring

theorem fhat_const_mul' (c : ℝ) (f : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    fhat p (fun x => c * f x) S = c * fhat p f S := by
  unfold fhat inner'
  rw [← expect_const_mul']
  congr 1; funext x; ring

theorem fhat_scale_sub (hp0 : 0 < p) (hp1 : p < 1) (s m : ℝ) (h : Finset (Fin n) → ℝ)
    {S : Finset (Fin n)} (hS : S ≠ ∅) :
    fhat p (fun x => s * (h x - m)) S = s * fhat p h S := by
  rw [fhat_const_mul' s (fun x => h x - m), fhat_sub, fhat_const hp0 hp1 m hS, sub_zero]

theorem inf_scale_sub (s m : ℝ) (i : Fin n) (h : Finset (Fin n) → ℝ) :
    inf p i (fun x => s * (h x - m)) = s ^ 2 * inf p i h := by
  unfold inf
  rw [← expect_const_mul']
  congr 1; funext x; unfold deriv'; ring

theorem inf_lowPart_le (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) (i : Fin n)
    (f : Finset (Fin n) → ℝ) : inf p i (lowPart p d f) ≤ inf p i f := by
  rw [inf_eq hp0 hp1, inf_eq hp0 hp1]
  have hpq : 0 ≤ 1 / (p * (1 - p)) := by
    have : 0 < 1 - p := sub_pos.mpr hp1
    positivity
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ => ?_) hpq
  rw [fhat_lowPart hp0 hp1]
  split_ifs
  · exact le_rfl
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; exact sq_nonneg _

/-- A restriction to `J` does not depend on the coordinates in `J`, so its influence at every
`i ∈ J` is `0`. -/
theorem inf_restrictTo_of_mem {J z : Finset (Fin n)} {i : Fin n} (hi : i ∈ J)
    (f : Finset (Fin n) → ℝ) : inf p i (restrictTo J z f) = 0 := by
  have hx : ∀ x : Finset (Fin n), insert i x \ J = x.erase i \ J := by
    intro x; ext j
    simp only [mem_sdiff, mem_insert, mem_erase]
    constructor
    · rintro ⟨rfl | h, hj⟩
      · exact absurd hi hj
      · exact ⟨⟨fun h' => hj (h' ▸ hi), h⟩, hj⟩
    · rintro ⟨⟨_, h⟩, hj⟩; exact ⟨Or.inr h, hj⟩
  unfold inf deriv' restrictTo
  simp only [hx, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  unfold Boolean.Friedgut.expect; simp

theorem variance_lowPart (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) (f : Finset (Fin n) → ℝ) :
    variance p (lowPart p d f) = variance p f - tailWeight p d f := by
  unfold variance
  have h1 := expect_sq_eq_lowPart_add_tail hp0 hp1 d f
  have h2 : Boolean.Friedgut.expect p (lowPart p d f) = Boolean.Friedgut.expect p f := by
    rw [← fhat_empty (lowPart p d f), ← fhat_empty f, fhat_lowPart hp0 hp1]; simp
  rw [h2]; linarith

/-! ### Transfer of the small-ball estimate to the `Finset` cube -/

theorem cubeInfluenceBool_comp_ofBool (hp0 : 0 < p) (hp1 : p < 1) (g : Finset (Fin n) → ℝ)
    (i : Fin n) : MultilinearPoly.cubeInfluenceBool n p (g ∘ ofBool) i = inf p i g := by
  rw [inf_eq hp0 hp1, MultilinearPoly.cubeInfluenceBool, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs
  · rw [fhat_eq p hp0 hp1, mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul]; simp
  · rfl

/-- `smallBall_lowInfluence` in the `Finset (Fin n)` representation. -/
theorem smallBall_finset (t : ℕ) (ht : 1 ≤ t) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ p : ℝ, a ≤ p → p ≤ b → ∀ (n : ℕ) (g : Finset (Fin n) → ℝ),
        (∀ S : Finset (Fin n), t < S.card → fhat p g S = 0) →
        Boolean.Friedgut.expect p g = 0 → Boolean.Friedgut.expect p (fun x => g x ^ 2) = 1 →
        ∀ τ : ℝ, (∀ i, inf p i g ≤ τ) →
        ∀ u γ : ℝ, 0 < γ →
          Boolean.Friedgut.expect p (fun x => if |g x - u| ≤ γ then 1 else 0) ≤ C * (τ ^ c + γ ^ (1 / (t : ℝ))) := by
  obtain ⟨C, c, hC, hc, H⟩ := smallBall_lowInfluence t ht a b ha hab hb
  refine ⟨C, c, hC, hc, fun p hap hpb n g hdeg hmean hl2 τ hτ u γ hγ => ?_⟩
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  have key := H p hap hpb n (g ∘ ofBool) ?_ ?_ ?_ τ ?_ u γ hγ
  · rw [expect_eq]; exact key
  · intro S hS
    have h := fhat_eq p hp0 hp1 g S
    rw [hdeg S hS] at h
    rcases mul_eq_zero.mp h.symm with h | h
    · exact absurd h (pow_ne_zero _ (by norm_num))
    · exact h
  · rw [← expect_eq]; exact hmean
  · rw [← expect_sq_eq]; exact hl2
  · intro i; rw [cubeInfluenceBool_comp_ofBool hp0 hp1]; exact hτ i

/-! ### Mass estimates -/

theorem exists_half_mass {u : Finset (Fin n) → ℝ}
    (hu : IsBoolean u) : ∃ v : ℝ, 1 / 2 ≤ Boolean.Friedgut.expect p (fun x => if u x = v then 1 else 0) := by
  by_contra hcon
  push Not at hcon
  have h0 := hcon 0
  have h1 := hcon 1
  have hsum : Boolean.Friedgut.expect p (fun x => if u x = 0 then 1 else 0) +
      Boolean.Friedgut.expect p (fun x => if u x = 1 then 1 else 0) = 1 := by
    unfold Boolean.Friedgut.expect
    rw [← Finset.sum_add_distrib]
    calc _ = ∑ x : Finset (Fin n), pointMass p x :=
          Finset.sum_congr rfl fun x _ => by rcases hu x with h | h <;> simp [h]
      _ = 1 := sum_pointMass p
  linarith

theorem chebyshev_mass (hp0 : 0 < p) (hp1 : p < 1) (u h : Finset (Fin n) → ℝ) (v γ : ℝ)
    (hγ : 0 < γ) :
    Boolean.Friedgut.expect p (fun x => if u x = v then 1 else 0) - Boolean.Friedgut.expect p (fun x => (u x - h x) ^ 2) / γ ^ 2 ≤
      Boolean.Friedgut.expect p (fun x => if |h x - v| ≤ γ then 1 else 0) := by
  have key := expect_le_lin (A := fun x => if u x = v then (1 : ℝ) else 0)
    (B := fun x => if |h x - v| ≤ γ then (1 : ℝ) else 0) (C := fun x => (u x - h x) ^ 2)
    hp0 hp1 1 (1 / γ ^ 2) ?_
  · have : Boolean.Friedgut.expect p (fun x => (u x - h x) ^ 2) / γ ^ 2 =
        1 / γ ^ 2 * Boolean.Friedgut.expect p (fun x => (u x - h x) ^ 2) := by ring
    linarith
  intro x
  have hB : 0 ≤ (if |h x - v| ≤ γ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hC : 0 ≤ 1 / γ ^ 2 * (u x - h x) ^ 2 := by positivity
  by_cases hux : u x = v
  · by_cases hb : |h x - v| ≤ γ
    · simp only [hux, hb, ite_true]
      have : 0 ≤ 1 / γ ^ 2 * (v - h x) ^ 2 := by positivity
      linarith
    · simp only [hux, hb, ite_true, ite_false]
      push Not at hb
      have h2 : γ ^ 2 < |h x - v| ^ 2 := by gcongr
      rw [sq_abs] at h2
      have h3 : (v - h x) ^ 2 = (h x - v) ^ 2 := by ring
      rw [h3, div_mul_eq_mul_div, one_mul, zero_add, le_div_iff₀ (by positivity)]
      linarith
  · simp only [hux, ite_false]; linarith

/-! ### Lemma 3.4 (repaired): no restriction has large variance -/

/-- The core of the repaired Lemma 3.4, for one Boolean `u`: if a normalised low-degree
low-influence function never puts mass `> 1/4` on a `γ₀`-ball, then a Boolean `u` with small
tail and small influences cannot have variance `≥ c₀`. -/
theorem false_of_large_variance (hp0 : 0 < p) (hp1 : p < 1) (t : ℕ)
    {γ₀ τ c₀ : ℝ} (hγ₀ : 0 < γ₀) (hc₀ : 0 < c₀)
    (SB : ∀ g : Finset (Fin n) → ℝ, (∀ S : Finset (Fin n), t < S.card → fhat p g S = 0) →
      Boolean.Friedgut.expect p g = 0 → Boolean.Friedgut.expect p (fun x => g x ^ 2) = 1 → (∀ i, inf p i g ≤ τ) →
      ∀ w : ℝ, Boolean.Friedgut.expect p (fun x => if |g x - w| ≤ γ₀ then 1 else 0) ≤ 1 / 4)
    {u : Finset (Fin n) → ℝ} (hu : IsBoolean u) (hvar : c₀ ≤ variance p u)
    (htail : tailWeight p t u ≤ c₀ / 2)
    (htail2 : tailWeight p t u / (γ₀ * Real.sqrt (c₀ / 2)) ^ 2 ≤ 1 / 8)
    (hinf : ∀ i, inf p i u ≤ τ * (c₀ / 2)) : False := by
  set h := lowPart p t u with hh
  have hVh : variance p h = variance p u - tailWeight p t u := variance_lowPart hp0 hp1 t u
  have hVpos : c₀ / 2 ≤ variance p h := by linarith
  have hVpos' : 0 < variance p h := by linarith
  set σ := Real.sqrt (variance p h) with hσ
  have hσpos : 0 < σ := Real.sqrt_pos.mpr hVpos'
  have hσsq : σ ^ 2 = variance p h := Real.sq_sqrt hVpos'.le
  have hσge : Real.sqrt (c₀ / 2) ≤ σ := Real.sqrt_le_sqrt hVpos
  set m := Boolean.Friedgut.expect p h with hm
  set γ' := γ₀ * Real.sqrt (c₀ / 2) with hγ'
  have hγ'pos : 0 < γ' := mul_pos hγ₀ (Real.sqrt_pos.mpr (by linarith))
  set g : Finset (Fin n) → ℝ := fun x => σ⁻¹ * (h x - m) with hg
  have hdeg : ∀ S : Finset (Fin n), t < S.card → fhat p g S = 0 := by
    intro S hS
    have hSne : S ≠ ∅ := by
      rintro rfl; simp at hS
    rw [hg, fhat_scale_sub hp0 hp1 _ _ _ hSne, lowPart_degree hp0 hp1 t u S hS, mul_zero]
  have hmean : Boolean.Friedgut.expect p g = 0 := expect_scale_sub_mean _ _
  have hl2 : Boolean.Friedgut.expect p (fun x => g x ^ 2) = 1 := by
    rw [hg, expect_sq_scale_sub_mean, inv_pow, hσsq, inv_mul_cancel₀ hVpos'.ne']
  have hinfg : ∀ i, inf p i g ≤ τ := by
    intro i
    have hτ : 0 ≤ τ := by
      have h0 := hinf i
      have h1 := inf_nonneg hp0 hp1 i u
      by_contra hneg
      push Not at hneg
      nlinarith
    rw [hg, inf_scale_sub, inv_pow, hσsq, inv_mul_le_iff₀ hVpos']
    have h1 := (inf_lowPart_le hp0 hp1 t i u).trans (hinf i)
    have h2 : τ * (c₀ / 2) ≤ τ * variance p h := mul_le_mul_of_nonneg_left hVpos hτ
    linarith
  obtain ⟨v, hv⟩ := exists_half_mass (p := p) hu
  have hcheb := chebyshev_mass hp0 hp1 u h v γ' hγ'pos
  have hhigh : Boolean.Friedgut.expect p (fun x => (u x - h x) ^ 2) = tailWeight p t u :=
    expect_sq_highPart hp0 hp1 t u
  rw [hhigh] at hcheb
  set w := σ⁻¹ * (v - m) with hw
  have hmono : Boolean.Friedgut.expect p (fun x => if |h x - v| ≤ γ' then (1 : ℝ) else 0) ≤
      Boolean.Friedgut.expect p (fun x => if |g x - w| ≤ γ₀ then 1 else 0) := by
    refine expect_mono_of_le hp0 hp1 fun x => ?_
    by_cases hx : |h x - v| ≤ γ'
    · have hgx : g x - w = σ⁻¹ * (h x - v) := by rw [hg, hw]; ring
      have : |g x - w| ≤ γ₀ := by
        rw [hgx, abs_mul, abs_of_pos (inv_pos.mpr hσpos), inv_mul_le_iff₀ hσpos]
        have := mul_le_mul_of_nonneg_left hσge hγ₀.le
        linarith
      simp [hx, this]
    · simp only [hx, ite_false]; split_ifs <;> norm_num
  have hSB := SB g hdeg hmean hl2 hinfg w
  linarith

/-- Arithmetic for the constants of `variance_lt_of_lowInfluence`. -/
theorem smallBall_constants {C c γ₀ τ τ₀ : ℝ} (hC : 0 < C) (hc : 0 < c) (t : ℕ) (ht : 1 ≤ t)
    (hγ₀ : γ₀ = (1 / (8 * C)) ^ t) (hτ₀ : τ₀ = (1 / (8 * C)) ^ c⁻¹) (hτ : 0 ≤ τ)
    (hττ₀ : τ ≤ τ₀) : C * (τ ^ c + γ₀ ^ (1 / (t : ℝ))) ≤ 1 / 4 := by
  have hx : 0 ≤ 1 / (8 * C) := by positivity
  have h1 : γ₀ ^ (1 / (t : ℝ)) = 1 / (8 * C) := by
    rw [hγ₀, one_div (t : ℝ)]
    exact Real.pow_rpow_inv_natCast hx (by omega)
  have h2 : τ ^ c ≤ 1 / (8 * C) := by
    calc τ ^ c ≤ τ₀ ^ c := Real.rpow_le_rpow hτ hττ₀ hc.le
      _ = 1 / (8 * C) := by rw [hτ₀, Real.rpow_inv_rpow hx hc.ne']
  rw [h1]
  have h3 : C * (1 / (8 * C)) = 1 / 8 := by field_simp
  nlinarith

/-- **Lemma 3.4 (repaired), uniform form.** For constants `M, C, c₀ > 0` there is `ε₀ > 0`
such that, uniformly in `p ∈ [a,b]`, a Boolean `u` with `tail_t(u) ≤ M ε`, all influences
`≤ C ε` and `0 ≤ ε < ε₀` has variance `< c₀`. -/
theorem variance_lt_of_lowInfluence {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (t : ℕ) (ht : 1 ≤ t) {M C c₀ : ℝ} (hM : 0 < M) (hC : 0 < C) (hc₀ : 0 < c₀) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ p : ℝ, a ≤ p → p ≤ b → ∀ (n : ℕ) (u : Finset (Fin n) → ℝ),
      IsBoolean u → ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ → tailWeight p t u ≤ M * ε →
        (∀ i, inf p i u ≤ C * ε) → variance p u < c₀ := by
  obtain ⟨Csb, c, hCsb, hc, SB⟩ := smallBall_finset t ht a b ha hab hb
  set γ₀ : ℝ := (1 / (8 * Csb)) ^ t with hγ₀
  set τ₀ : ℝ := (1 / (8 * Csb)) ^ c⁻¹ with hτ₀
  have hγ₀pos : 0 < γ₀ := by positivity
  have hτ₀pos : 0 < τ₀ := by positivity
  set γ' : ℝ := γ₀ * Real.sqrt (c₀ / 2) with hγ'
  have hγ'pos : 0 < γ' := mul_pos hγ₀pos (Real.sqrt_pos.mpr (by linarith))
  refine ⟨min (min (c₀ / (2 * M)) (τ₀ * c₀ / (2 * C))) (γ' ^ 2 / (8 * M)), by positivity, ?_⟩
  intro p hap hpb n u hu ε hε0 hε htail hinf
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  have hε1 : ε < c₀ / (2 * M) := hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε < τ₀ * c₀ / (2 * C) := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : ε < γ' ^ 2 / (8 * M) := hε.trans_le (min_le_right _ _)
  by_contra hvar
  push Not at hvar
  set τ : ℝ := 2 * C * ε / c₀ with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hττ₀ : τ ≤ τ₀ := by
    rw [hτ, div_le_iff₀ hc₀]
    rw [lt_div_iff₀ (by positivity)] at hε2
    linarith
  refine false_of_large_variance hp0 hp1 t hγ₀pos hc₀ (τ := τ) ?_ hu hvar ?_ ?_ ?_
  · intro g hdeg hmean hl2 hinfg w
    exact (SB p hap hpb n g hdeg hmean hl2 τ hinfg w γ₀ hγ₀pos).trans
      (smallBall_constants hCsb hc t ht hγ₀ hτ₀ hτ0 hττ₀)
  · rw [lt_div_iff₀ (by positivity)] at hε1
    linarith
  · rw [div_le_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hε3
    linarith
  · intro i
    have : τ * (c₀ / 2) = C * ε := by rw [hτ]; field_simp
    rw [this]; exact hinf i

/-! ### Lemma 3.5: the conditional-expectation junta -/

/-- `g₀ x = E[f_{x ∩ J}]`: the conditional expectation of `f` given the coordinates in `J`. -/
def juntaAvg (p : ℝ) (J : Finset (Fin n)) (f : Finset (Fin n) → ℝ) (x : Finset (Fin n)) : ℝ :=
  Boolean.Friedgut.expect p (restrictTo J (x ∩ J) f)

theorem restrictTo_inter_eq {J z : Finset (Fin n)} (hz : z ⊆ J) (y : Finset (Fin n)) :
    ((y \ J) ∪ z) ∩ J = z := by
  ext j
  simp only [mem_inter, mem_union, mem_sdiff]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact absurd h2 h1.2
    · exact h1
  · intro h; exact ⟨Or.inr h, hz h⟩

theorem expect_sq_sub_juntaAvg (J : Finset (Fin n))
    (f : Finset (Fin n) → ℝ) :
    Boolean.Friedgut.expect p (fun x => (f x - juntaAvg p J f x) ^ 2) =
      ∑ z ∈ J.powerset, wt p J z * variance p (restrictTo J z f) := by
  rw [expect_restrict J]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [mem_powerset] at hz
  have : restrictTo J z (fun x => (f x - juntaAvg p J f x) ^ 2) =
      fun y => (restrictTo J z f y - Boolean.Friedgut.expect p (restrictTo J z f)) ^ 2 := by
    funext y
    simp only [restrictTo, juntaAvg]
    rw [restrictTo_inter_eq hz]
  rw [this, expect_sq_sub_mean]

theorem dependsOn_juntaAvg (J : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    Boolean.Friedgut.DependsOn J (juntaAvg p J f) := by
  intro x y hxy
  have : x ∩ J = y ∩ J := by
    ext j; simp only [mem_inter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(hxy j h2).mp h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(hxy j h2).mpr h1, h2⟩
  simp only [juntaAvg, this]

/-! ### Theorem 3.6 (Boolean form): rounding -/

/-- Round to the nearest of `0, 1`. -/
def roundHalf (g : Finset (Fin n) → ℝ) (x : Finset (Fin n)) : ℝ := if 1 / 2 ≤ g x then 1 else 0

theorem isBoolean_roundHalf (g : Finset (Fin n) → ℝ) : IsBoolean (roundHalf g) := by
  intro x; unfold roundHalf; split_ifs <;> simp

theorem dependsOn_roundHalf {J : Finset (Fin n)} {g : Finset (Fin n) → ℝ} (hg : Boolean.Friedgut.DependsOn J g) :
    Boolean.Friedgut.DependsOn J (roundHalf g) := by
  intro x y hxy; simp only [roundHalf, hg x y hxy]

theorem sq_sub_roundHalf_le {f : Finset (Fin n) → ℝ} (hf : IsBoolean f) (g : Finset (Fin n) → ℝ)
    (x : Finset (Fin n)) : (f x - roundHalf g x) ^ 2 ≤ 4 * (f x - g x) ^ 2 := by
  unfold roundHalf
  rcases hf x with h | h <;> rw [h] <;> split_ifs with hg <;> nlinarith

/-! ### The main theorem -/

/-- **Kindler–Safra (Theorem 2.9 of Friedgut 2008), p-biased cube, uniform on compact
`p`-ranges.** There are `ε₀ > 0`, `c > 0` and `K` such that for every `p ∈ [a, b]`, a
`{0,1}`-valued `f` with `tail_t(f) ≤ ε < ε₀` is within squared `L²(μ_p)` distance `c ε` of a
`{0,1}`-valued `K`-junta. Restated as `kindler_safra_cube_uniform`. -/
theorem ks_main_uniform {a b : ℝ} (ha : 0 < a) (hb : b < 1) (t : ℕ) (ht : 1 ≤ t) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ,
      ∀ p : ℝ, a ≤ p → p ≤ b →
        ∀ (n : ℕ) (f : Finset (Fin n) → ℝ), IsBoolean f →
          ∀ ε : ℝ, tailWeight p t f ≤ ε → ε < ε₀ →
            ∃ g : Finset (Fin n) → ℝ, IsBoolean g ∧ DependsOnAtMost K g ∧
              Boolean.Friedgut.expect p (fun x => (f x - g x) ^ 2) ≤ c * ε := by
  by_cases hab : a ≤ b
  swap
  · exact ⟨1, one_pos, 1, one_pos, 0, fun p hap hpb => absurd (hap.trans hpb) hab⟩
  obtain ⟨N, C, C', c₀, hC, hC', hc₀, D⟩ := dichotomy_main ha hb t
  have hM : 0 < ((mab a b) ^ N)⁻¹ := by have := mab_pos ha hb; positivity
  obtain ⟨ε₀, hε₀, V⟩ := variance_lt_of_lowInfluence ha hab hb t ht hM hC hc₀
  refine ⟨ε₀, hε₀, 4 * C', by positivity, N, fun p hap hpb n f hf ε hε hεlt => ?_⟩
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  have hε0 : 0 ≤ ε := (tailWeight_nonneg t f).trans hε
  obtain ⟨J, hJ, hJz⟩ := D p hap hpb n f hf ε hε
  have hvar : ∀ z ∈ J.powerset, variance p (restrictTo J z f) ≤ C' * ε := by
    intro z hz
    rw [mem_powerset] at hz
    obtain ⟨hinf, hdich⟩ := hJz z hz
    rcases hdich with h | h
    · exact h
    exfalso
    have hlt := V p hap hpb n (restrictTo J z f) (isBoolean_restrictTo hf J z) ε hε0 hεlt
      ((tailWeight_restrict_le hp0 hp1 t hz f).trans
        (mul_le_mul (inv_min_pow_le ha hb hap hpb hJ) hε (tailWeight_nonneg t f) hM.le))
      (fun i => by
        by_cases hi : i ∈ J
        · rw [inf_restrictTo_of_mem hi]; positivity
        · exact hinf i hi)
    linarith
  refine ⟨roundHalf (juntaAvg p J f), isBoolean_roundHalf _,
    ⟨J, hJ, dependsOn_roundHalf (dependsOn_juntaAvg J f)⟩, ?_⟩
  calc Boolean.Friedgut.expect p (fun x => (f x - roundHalf (juntaAvg p J f) x) ^ 2)
      ≤ Boolean.Friedgut.expect p (fun x => 4 * (f x - juntaAvg p J f x) ^ 2) :=
        expect_mono_of_le hp0 hp1 (sq_sub_roundHalf_le hf _)
    _ = 4 * ∑ z ∈ J.powerset, wt p J z * variance p (restrictTo J z f) := by
        rw [expect_const_mul', expect_sq_sub_juntaAvg]
    _ ≤ 4 * ∑ z ∈ J.powerset, wt p J z * (C' * ε) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z hz => ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_left (hvar z hz) (wt_nonneg hp0 hp1 J z)
    _ = 4 * C' * ε := by rw [← Finset.sum_mul, sum_wt, one_mul]; ring

end

end
end Boolean.KindlerSafra

namespace Boolean.KindlerSafra
open Boolean.Friedgut

/-- **Kindler–Safra (Theorem 2.9 of Friedgut 2008), p-biased cube, uniform on compact
`p`-ranges.** For
`0 < a`, `b < 1` and `t ≥ 1` there are `ε₀ > 0`, `c > 0`, `K` depending only on `a, b, t` such
that for every `p ∈ [a, b]`, every `{0,1}`-valued `f` with `∑_{|S|>t} f̂(S)² ≤ ε < ε₀` (Fourier
coefficients w.r.t. `μ_p`) is within squared `L²(μ_p)` distance `c ε` of a `{0,1}`-valued
`K`-junta.

Proved as `ks_main_uniform`, following Filmus' note §3 for Boolean `f`: `K = N` is the junta
size from `dichotomy_main`, `c = 4 C'` with `C'` the dichotomy's variance constant, and `ε₀` is
chosen in `variance_lt_of_lowInfluence` from the small-ball estimate. All constants depend only on
`a, b, t`. (For `a > b` the statement is vacuous.) -/
theorem kindler_safra_cube_uniform {a b : ℝ} (ha : 0 < a) (hb : b < 1) (t : ℕ) (ht : 1 ≤ t) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ,
      ∀ p : ℝ, a ≤ p → p ≤ b →
        ∀ (n : ℕ) (f : Finset (Fin n) → ℝ), IsBoolean f →
          ∀ ε : ℝ, tailWeight p t f ≤ ε → ε < ε₀ →
            ∃ g : Finset (Fin n) → ℝ, IsBoolean g ∧ DependsOnAtMost K g ∧
              Boolean.Friedgut.expect p (fun x => (f x - g x) ^ 2) ≤ c * ε := by
  exact Boolean.KindlerSafra.ks_main_uniform ha hb t ht

/-- **Kindler–Safra (Theorem 2.9 of Friedgut 2008), p-biased cube.** For `0 < p < 1` and
`t ≥ 1` there are `ε₀ > 0`, `c > 0`, `K` depending only on `p, t` such that every
`{0,1}`-valued `f` with `∑_{|S|>t} f̂(S)² ≤ ε < ε₀` is within squared `L²(μ_p)` distance `c ε`
of a `{0,1}`-valued `K`-junta. The case `a = b = p` of `kindler_safra_cube_uniform`. -/
theorem kindler_safra_cube (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (t : ℕ) (ht : 1 ≤ t) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ,
      ∀ (n : ℕ) (f : Finset (Fin n) → ℝ), IsBoolean f →
        ∀ ε : ℝ, tailWeight p t f ≤ ε → ε < ε₀ →
          ∃ g : Finset (Fin n) → ℝ, IsBoolean g ∧ DependsOnAtMost K g ∧
            Boolean.Friedgut.expect p (fun x => (f x - g x) ^ 2) ≤ c * ε := by
  obtain ⟨ε₀, hε₀, c, hc, K, h⟩ := kindler_safra_cube_uniform hp0 hp1 t ht
  exact ⟨ε₀, hε₀, c, hc, K, h p le_rfl le_rfl⟩

end Boolean.KindlerSafra
