import Boolean.Friedgut.Stability
import Boolean.KindlerSafra.Main
import Mathlib

/-!
# Friedgut, Theorem 1.6 (item 3) with constants uniform in `p`

`stability` gives, for each fixed `p`, a constant `c(p,t)` with no control on its dependence on
`p`. Corollary 1.7 applies the theorem at a bias that moves with `n` and `k`, so it needs one
constant for all `p` in a compact range `[a, b] ⊂ (0, 1/(t+1))`. This file proves that
(`stability_uniform_range`), from

* `kindler_safra_cube_uniform` (Kindler–Safra uniform on compact `p`-ranges, proved in
  `Boolean.KindlerSafra.Main`);
* a uniform Lemma 2.7, `familyTailWeight_le_uniform`, whose spectral gap comes from the explicit
  bound `exists_interpolation_poly_gap`: `F(s) - M ≥ (-M)(1 - t p/(1-p))` above level `t`,
  hence `≥ a^t (1 - t b/(1-b))` on `[a,b]`;
* `stability_of_constants`, the proof of `stability` with every constant taken as a parameter,
  so that the explicit gaps `(p(1-p))^K`, `p^{2K}(1-p)^K`, `p^t(1-p)` may be replaced by the
  lower bounds `(a(1-b))^K`, `a^{2K}(1-b)^K`, `a^t(1-b)`.
## References

* Ehud Friedgut, *On the measure of intersecting families, uniqueness and stability*,
  Combinatorica 28 (2008).
-/

open Finset

namespace Boolean.Friedgut
open Boolean.KindlerSafra

noncomputable section

variable {n : ℕ} {p : ℝ}

/-! ## Lemma 2.7 with a uniform constant -/

/-- Non-strict variant of `tail_alg`, in multiplied-out form. -/
theorem tail_alg_le {P α T ε δ : ℝ} (hP1 : P < 1) (hα0 : 0 ≤ α) (hαP : α ≤ P)
    (hε : P - ε ≤ α)
    (h : α ^ 2 + (-P / (1 - P)) * (α - α ^ 2 - T) + ((-P / (1 - P)) + δ) * T ≤ 0) :
    (1 - P) * δ * T ≤ P * ε := by
  have h1 : α ^ 2 + (-P / (1 - P)) * (α - α ^ 2) + δ * T ≤ 0 := by linarith
  rw [alpha_quad_aux hP1] at h1
  have h2 : (1 - P) * δ * T ≤ α * (P - α) := by
    have h3 : α * (α - P) / (1 - P) * (1 - P) = α * (α - P) := by
      have : 1 - P ≠ 0 := by intro h; linarith
      field_simp
    have hq : 0 < 1 - P := by linarith
    nlinarith
  have h4 : α * (P - α) ≤ P * ε := by nlinarith
  linarith

theorem familyTailWeight_nonneg (t : ℕ) (F : Finset (Finset (Fin n))) :
    0 ≤ familyTailWeight p t F :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- **Lemma 2.7, uniform in `p` on `[a, b] ⊂ (0, 1/(t+1))`.** One constant `C = C(a,b,t)` bounds
the weight above level `t` by `C ε` whenever `μ_p(F) ≥ p^t - ε`, for every `p ∈ [a,b]`. The
spectral gap is the explicit `a^t (1 - t b/(1-b))`. -/
theorem familyTailWeight_le_uniform {t : ℕ} (ht : 1 ≤ t) {a b : ℝ} (ha : 0 < a)
    (hb : b < 1 / (t + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, a ≤ p → p ≤ b →
      ∀ (n : ℕ) (F : Finset (Finset (Fin n))), IsTIntersecting t F →
        ∀ ε : ℝ, p ^ t - ε ≤ muP p F → familyTailWeight p t F ≤ C * ε := by
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have htb : (t : ℝ) * b + b < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hb; linarith
  have hb1 : b < 1 := by nlinarith
  have hqb : 0 < 1 - b := by linarith
  set θ := 1 - t * (b / (1 - b)) with hθ
  have hθ0 : 0 < θ := by
    rw [hθ, sub_pos, mul_div_assoc', div_lt_one hqb]; linarith
  set δu := a ^ t * θ with hδu
  have hδu0 : 0 < δu := by positivity
  refine ⟨2 / δu, by positivity, fun p hap hpb n F hF ε hε => ?_⟩
  have hp0 : 0 < p := ha.trans_le hap
  have hp : p < 1 / (t + 1) := hpb.trans_lt hb
  have hp2 : 2 * p < 1 := by nlinarith
  have hp1 : p < 1 := by linarith
  have hq : 0 < 1 - p := by linarith
  obtain ⟨Q, hQ, h0, hM, hgap⟩ := exists_interpolation_poly_gap t ht p hp0 hp
  simp only at h0 hM hgap
  have hP0 : 0 < p ^ t := pow_pos hp0 t
  have hPp : p ^ t ≤ p := pow_le_of_le_one hp0.le hp1.le (by omega)
  have hPa : a ^ t ≤ p ^ t := pow_le_pow_left₀ ha.le hap t
  have hP1 : p ^ t < 1 := by linarith
  have hMv : p ^ t ≤ -(-p ^ t / (1 - p ^ t)) := by
    rw [neg_div, neg_neg, le_div_iff₀ (by linarith)]; nlinarith
  have hr : p / (1 - p) ≤ b / (1 - b) := by
    rw [div_le_div_iff₀ hq hqb]; nlinarith
  have hrθ : θ ≤ 1 - t * (p / (1 - p)) := by
    rw [hθ]; nlinarith
  have hgap' : ∀ s : ℕ, t < s →
      -p ^ t / (1 - p ^ t) + δu ≤ Q.eval (s : ℝ) * (-p / (1 - p)) ^ s := by
    intro s hs
    refine le_trans ?_ (hgap s hs)
    have : δu ≤ -(-p ^ t / (1 - p ^ t)) * (1 - t * (p / (1 - p))) := by
      rw [hδu]; exact mul_le_mul (hPa.trans hMv) hrθ hθ0.le (by linarith)
    linarith
  have hineq := muP_inequality_tail hp0 hp1 ht hF Q hQ (-p ^ t / (1 - p ^ t))
    (-p ^ t / (1 - p ^ t) + δu) h0 hM hgap'
  have hle := muP_le_pow hp0 ht hp hF
  have hα0 := muP_nonneg hp0 hp1 F
  have key := tail_alg_le hP1 hα0 hle hε hineq
  have hT0 := familyTailWeight_nonneg (p := p) t F
  have hε0 : 0 ≤ ε := by linarith
  have hδT : 0 ≤ δu * familyTailWeight p t F := mul_nonneg hδu0.le hT0
  have h1 : δu * familyTailWeight p t F ≤ 2 * ((1 - p ^ t) * δu * familyTailWeight p t F) := by
    nlinarith
  have h2 : p ^ t * ε ≤ ε := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hδu0]
  linarith


/-! ## Stability with the constants as parameters -/

/-- The proof of `stability` with every constant supplied as a parameter: a Lemma 2.7 constant
`C`, Kindler–Safra constants `ε₀, c, K` valid at `p`, and any `m > 0` below `ε₀` and the three
explicit gaps `(p(1-p))^K`, `p^{2K}(1-p)^K`, `p^t(1-p)`. The resulting stability constant is
`c C + 1 + 2(c+1)(C+1)/m`. -/
theorem stability_of_constants (hp0 : 0 < p) {t : ℕ} (ht : 1 ≤ t) (hp : p < 1 / (t + 1))
    {C : ℝ} (hC : 0 < C)
    (hCtail : ∀ (n : ℕ) (F : Finset (Finset (Fin n))), IsTIntersecting t F →
      ∀ ε : ℝ, p ^ t - ε ≤ muP p F → familyTailWeight p t F ≤ C * ε)
    {ε₀ c : ℝ} (hc : 0 < c) {K : ℕ}
    (hKS : ∀ (n : ℕ) (f : Finset (Fin n) → ℝ), IsBoolean f →
      ∀ ε : ℝ, tailWeight p t f ≤ ε → ε < ε₀ →
        ∃ g : Finset (Fin n) → ℝ, IsBoolean g ∧ DependsOnAtMost K g ∧
          expect p (fun x => (f x - g x) ^ 2) ≤ c * ε)
    {m : ℝ} (hm0 : 0 < m) (hmε₀ : m ≤ ε₀) (hmγ : m ≤ (p * (1 - p)) ^ K)
    (hmη : m ≤ p ^ K * (p ^ K * (1 - p) ^ K)) (hmδ : m ≤ p ^ t * (1 - p)) :
    ∀ (n : ℕ), t ≤ n → ∀ F : Finset (Finset (Fin n)), IsTIntersecting t F →
      ∀ ε : ℝ, p ^ t - ε ≤ muP p F →
        ∃ B : Finset (Finset (Fin n)), IsUmvirate t B ∧
          muP p (symmDiff F B) ≤ (c * C + 1 + 2 * (c + 1) * (C + 1) / m) * ε := by
  have hp1 := lt_one_of_lt_inv_succ hp
  have hq : 0 < 1 - p := by linarith
  set γ := (p * (1 - p)) ^ K with hγ
  set η := p ^ K * (p ^ K * (1 - p) ^ K) with hη
  set δ := p ^ t * (1 - p) with hδ
  set L := 2 * (c + 1) * (C + 1) with hL
  have hL0 : 0 < L := by positivity
  have hδpt : δ ≤ p ^ t := by
    have := pow_pos hp0 t
    rw [hδ]; nlinarith
  intro n htn F hF ε hε
  have hFle := muP_le_pow hp0 ht hp hF
  have hε0 : 0 ≤ ε := by linarith
  have hcf : L / m * ε ≤ (c * C + 1 + L / m) * ε := by
    have : 0 ≤ (c * C + 1) * ε := by positivity
    nlinarith
  by_cases hsmall : L * ε < m
  swap
  · -- large `ε`: any umvirate will do
    obtain ⟨B, hB, -, -⟩ := exists_extremal (p := p) htn
    refine ⟨B, hB, (muP_le_one hp0 hp1 _).trans (le_trans ?_ hcf)⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
    linarith
  -- small `ε`
  have hCε : C * ε < ε₀ := by
    have : C * ε ≤ L * ε := by
      apply mul_le_mul_of_nonneg_right _ hε0
      rw [hL]; nlinarith
    linarith
  have h2 : 2 * C * ε + 2 * (c * (C * ε)) ≤ L * ε := by
    have : 2 * C + 2 * (c * C) ≤ L := by rw [hL]; nlinarith
    nlinarith
  have hcCε : c * (C * ε) + ε ≤ L * ε := by
    have : c * C + 1 ≤ L := by rw [hL]; nlinarith
    nlinarith
  -- (i) pass to the up-set closure
  set Fu := upsetOf F with hFu
  have hFuI := isTIntersecting_upsetOf hF
  have hFuU := isUpset_upsetOf F
  have hFFu := muP_mono hp0 hp1 (subset_upsetOf F) (p := p)
  have hFule := muP_le_pow hp0 ht hp hFuI
  -- (ii) Lemma 2.7
  have htail : familyTailWeight p t Fu ≤ C * ε := hCtail n Fu hFuI ε (by linarith)
  -- (iii) Kindler–Safra
  have hfB : IsBoolean (indicator' Fu) := fun x => by
    unfold indicator'; split_ifs <;> simp
  obtain ⟨g, hgB, ⟨J, hJK, hJ⟩, hdist⟩ := hKS n (indicator' Fu) hfB (C * ε) htail hCε
  set G := univ.filter fun x => g x = 1 with hG
  have hgG := indicator_filter_eq hgB
  rw [← hG] at hgG
  have hdistG : muP p (symmDiff Fu G) ≤ c * (C * ε) := by
    rw [← expect_sq_sub_indicator, ← hgG]; exact hdist
  -- (iv) `g` has no Fourier weight above `t`
  have hdeg : ∀ S : Finset (Fin n), t < S.card → fhat p (indicator' G) S = 0 := by
    intro S hS
    by_contra h0
    rw [← hgG] at h0
    have hge := tailWeight_ge_of_dependsOn hp0 hp1 hgB hJ ⟨S, hS, h0⟩
    have hle := tailWeight_le_of_close hp0 hp1 t (indicator' Fu) g
    have hKJ : (p * (1 - p)) ^ K ≤ (p * (1 - p)) ^ J.card :=
      pow_le_pow_of_le_one (by positivity) (by nlinarith) hJK
    have : tailWeight p t (indicator' Fu) = familyTailWeight p t Fu := rfl
    linarith
  -- (v) `G` is an up-set
  have hGU : IsUpset G := by
    intro x hx y hxy
    by_contra hy
    have hGJ : ∀ x y : Finset (Fin n), (∀ i ∈ J, i ∈ x ↔ i ∈ y) → (x ∈ G ↔ y ∈ G) := by
      intro x y h
      simp [hG, hJ x y h]
    have hge := muP_symmDiff_ge_of_not_upset hp0 hp1 hFuU hGJ hx hxy hy
    have hKJ : η ≤ p ^ J.card * (p ^ J.card * (1 - p) ^ J.card) := by
      rw [hη]
      have e1 : p ^ K ≤ p ^ J.card := pow_le_pow_of_le_one hp0.le hp1.le hJK
      have e3 : (1 - p) ^ K ≤ (1 - p) ^ J.card :=
        pow_le_pow_of_le_one hq.le (by linarith) hJK
      gcongr
    linarith
  -- `G` is nonempty
  have hGne : G.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hG0
    have := muP_le_add_symmDiff hp0 hp1 G Fu
    rw [hG0, symmDiff_comm] at this
    have h0 : muP p (∅ : Finset (Finset (Fin n))) = 0 := by simp [muP]
    rw [hG0] at hdistG
    linarith
  -- `G` is a `t`-umvirate
  have hGum : IsUmvirate t G := by
    by_contra hnot
    have hgap := muP_ge_of_not_isUmvirate hp0 hp1 hGU hdeg hGne hnot
    have := muP_le_add_symmDiff hp0 hp1 Fu G
    linarith
  -- (vi) conclude
  refine ⟨G, hGum, ?_⟩
  have h1 := muP_symmDiff_le_of_subset hp0 hp1 (subset_upsetOf F) G (p := p)
  have h2 := muP_upsetOf_sub (p := p) F
  rw [← hFu] at h1 h2
  have h3 : 0 ≤ L / m * ε := by positivity
  nlinarith

/-! ## Theorem 1.6 (item 3), uniform in `p` -/

/-- **Theorem 1.6 (item 3), stability, uniform in `p` on compact ranges.** For `t ≥ 1`,
`0 < a` and `b < 1/(t+1)` there is one constant `c = c(a,b,t) > 0` such that for every
`p ∈ [a,b]`, every `n ≥ t`, every `t`-intersecting `F ⊆ {0,1}ⁿ` and every `ε` with
`μ_p(F) ≥ p^t - ε`, some `t`-umvirate `B` has `μ_p(F △ B) ≤ c ε`. -/
theorem stability_uniform_range {t : ℕ} (ht : 1 ≤ t) {a b : ℝ} (ha : 0 < a)
    (hb : b < 1 / (t + 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, a ≤ p → p ≤ b → ∀ (n : ℕ), t ≤ n →
      ∀ F : Finset (Finset (Fin n)), IsTIntersecting t F →
        ∀ ε : ℝ, p ^ t - ε ≤ muP p F →
          ∃ B : Finset (Finset (Fin n)), IsUmvirate t B ∧ muP p (symmDiff F B) ≤ c * ε := by
  have hb1 : b < 1 := lt_one_of_lt_inv_succ hb
  have hqb : 0 < 1 - b := by linarith
  obtain ⟨C, hC, hCtail⟩ := familyTailWeight_le_uniform ht ha hb
  obtain ⟨ε₀, hε₀, c, hc, K, hKS⟩ := kindler_safra_cube_uniform ha hb1 t ht
  set m := min (min ε₀ ((a * (1 - b)) ^ K)) (min (a ^ K * (a ^ K * (1 - b) ^ K)) (a ^ t * (1 - b)))
    with hm
  have hm0 : 0 < m := by positivity
  refine ⟨c * C + 1 + 2 * (c + 1) * (C + 1) / m, by positivity, fun p hap hpb => ?_⟩
  have hp0 : 0 < p := ha.trans_le hap
  have hqp : 1 - b ≤ 1 - p := by linarith
  have hab1 : a * (1 - b) ≤ p * (1 - p) := mul_le_mul hap hqp hqb.le hp0.le
  have haK : a ^ K ≤ p ^ K := pow_le_pow_left₀ ha.le hap K
  have hbK : (1 - b) ^ K ≤ (1 - p) ^ K := pow_le_pow_left₀ hqb.le hqp K
  have hat : a ^ t ≤ p ^ t := pow_le_pow_left₀ ha.le hap t
  refine stability_of_constants hp0 ht (hpb.trans_lt hb) hC (hCtail p hap hpb) hc
    (hKS p hap hpb) hm0 ((min_le_left _ _).trans (min_le_left _ _)) ?_ ?_ ?_
  · exact ((min_le_left _ _).trans (min_le_right _ _)).trans
      (pow_le_pow_left₀ (by positivity) hab1 K)
  · refine ((min_le_right _ _).trans (min_le_left _ _)).trans ?_
    gcongr
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans
      (mul_le_mul hat hqp hqb.le (by positivity))

end

end Boolean.Friedgut
