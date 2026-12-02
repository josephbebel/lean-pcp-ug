import Boolean.Friedgut.Basics
import Boolean.Friedgut.Interpolation
import Boolean.Friedgut.PolyRing
import Mathlib

/-!
# Friedgut, Theorem 1.6 (item 1): the bound `μ_p(F) ≤ p^t`

For `t ≥ 1`, `0 < p < 1/(t+1)` and `F` `t`-intersecting, `μ_p(F) ≤ p^t` (`muP_le_pow`, the
paper's eq. (9)). The proof combines the spectral identity `eq_poly` for an interpolating
polynomial `Q` with Parseval. Keeping the Fourier weight above level `t` as a separate term
gives the quantitative version used for stability: the weight above level `t` is `O(ε)` when
`μ_p(F) > p^t - ε` (`tail_weight_le`, Lemma 2.7).
## References

* Ehud Friedgut, *On the measure of intersecting families, uniqueness and stability*,
  Combinatorica 28 (2008).
-/

open Finset Polynomial Filter Topology

namespace Boolean.Friedgut

noncomputable section

variable {n : ℕ} {p : ℝ}

theorem muP_nonneg (hp0 : 0 < p) (hp1 : p < 1) (F : Finset (Finset (Fin n))) : 0 ≤ muP p F :=
  Finset.sum_nonneg fun x _ => (pointMass_pos hp0 hp1 x).le

/-- Weight of the Fourier spectrum strictly above level `t`. -/
def familyTailWeight (p : ℝ) (t : ℕ) (F : Finset (Finset (Fin n))) : ℝ :=
  ∑ U ∈ univ.filter (fun U : Finset (Fin n) => t < U.card), fhat p (indicator' F) U ^ 2

theorem split_levels (w : Finset (Fin n) → ℝ) (t : ℕ) :
    ∑ U, w U = w ∅ + (∑ U, if 0 < U.card ∧ U.card ≤ t then w U else 0)
      + ∑ U ∈ univ.filter (fun U : Finset (Fin n) => t < U.card), w U := by
  have e : ∑ U : Finset (Fin n), (if U = ∅ then w U else 0) = w ∅ := by simp
  rw [Finset.sum_filter, ← e, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U _ => ?_
  by_cases h0 : U = ∅
  · subst h0; simp
  · have : 0 < U.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h0)
    by_cases ht : t < U.card
    · simp [h0, ht, show ¬ (U.card ≤ t) by omega]
    · simp [h0, ht, this, show U.card ≤ t by omega]

/-- The inequality behind eq. (9), with the tail above level `t` kept separate. If `Q` has
degree at most `t - 1`, `Q(s)(-p/q)^s` equals `1` at `s = 0`, equals `M` for `1 ≤ s ≤ t` and is
at least `m'` for `s > t`, then with `T` the Fourier weight of `1_F` above level `t`,
`μ_p(F)² + M(μ_p(F) - μ_p(F)² - T) + m'T ≤ 0`. -/
theorem muP_inequality_tail (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} (ht : 1 ≤ t)
    {F : Finset (Finset (Fin n))} (hF : IsTIntersecting t F)
    (Q : Polynomial ℝ) (hQ : Q.natDegree ≤ t - 1) (M m' : ℝ)
    (h0 : Q.eval ((0 : ℕ) : ℝ) * (-p / (1 - p)) ^ 0 = 1)
    (hM : ∀ s : ℕ, 1 ≤ s → s ≤ t → Q.eval (s : ℝ) * (-p / (1 - p)) ^ s = M)
    (hm' : ∀ s : ℕ, t < s → m' ≤ Q.eval (s : ℝ) * (-p / (1 - p)) ^ s) :
    muP p F ^ 2 + M * (muP p F - muP p F ^ 2 - familyTailWeight p t F) + m' * familyTailWeight p t F ≤ 0 := by
  set w : Finset (Fin n) → ℝ := fun U => fhat p (indicator' F) U ^ 2 with hw
  have hsum : ∑ U, w U = muP p F := parseval_indicator hp0 hp1 F
  have hw0 : w ∅ = muP p F ^ 2 := by simp [hw, fhat_indicator_empty]
  have hwn : ∀ U, 0 ≤ w U := fun U => sq_nonneg _
  have heq := eq_poly hp0 hp1 ht hF Q hQ
  have hsplit := split_levels w t
  set B := ∑ U : Finset (Fin n), (if 0 < U.card ∧ U.card ≤ t then w U else 0) with hB
  have hT : familyTailWeight p t F = ∑ U ∈ univ.filter (fun U : Finset (Fin n) => t < U.card), w U := rfl
  have hBv : B = muP p F - muP p F ^ 2 - familyTailWeight p t F := by
    rw [hT]; linarith
  -- Bound each term of the identity `eq_poly` from below.
  have hlow : ∀ U : Finset (Fin n),
      (if U = ∅ then w U else 0) + M * (if 0 < U.card ∧ U.card ≤ t then w U else 0)
        + (if t < U.card then m' * w U else 0)
      ≤ (-p / (1 - p)) ^ U.card * Q.eval (U.card : ℝ) * w U := by
    intro U
    have e : (-p / (1 - p)) ^ U.card * Q.eval (U.card : ℝ) * w U
        = (Q.eval (U.card : ℝ) * (-p / (1 - p)) ^ U.card) * w U := by ring
    rw [e]
    by_cases hU : U = ∅
    · subst hU
      simp only [ite_true, Finset.card_empty, h0, one_mul, Finset.card_empty]
      simp
    · have hpos : 0 < U.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hU)
      by_cases hU2 : t < U.card
      · have := hm' _ hU2
        simp only [hU, ite_false, hU2, ite_true, show ¬ (U.card ≤ t) by omega, and_false]
        nlinarith [hwn U]
      · have := hM _ hpos (by omega)
        simp only [hU, ite_false, hU2, show 0 < U.card ∧ U.card ≤ t from ⟨hpos, by omega⟩,
          and_self, ite_true]
        rw [this]; nlinarith [hwn U]
  have hsumlow := Finset.sum_le_sum (fun U (_ : U ∈ (univ : Finset (Finset (Fin n)))) => hlow U)
  rw [heq] at hsumlow
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsumlow
  have h1 : ∑ U : Finset (Fin n), (if U = ∅ then w U else 0) = w ∅ := by simp
  have h2 : ∑ U : Finset (Fin n), (if t < U.card then m' * w U else 0)
      = m' * familyTailWeight p t F := by
    rw [hT, Finset.mul_sum, Finset.sum_filter]
  rw [h1, h2, ← hB, hw0, hBv] at hsumlow
  exact hsumlow

/-! ### Algebra -/

theorem alpha_quad_aux {P α : ℝ} (hP1 : P < 1) :
    α ^ 2 + (-P / (1 - P)) * (α - α ^ 2) = α * (α - P) / (1 - P) := by
  have : 1 - P ≠ 0 := by intro h; linarith
  field_simp
  ring

theorem alpha_le_of_quad {P α : ℝ} (hP0 : 0 < P) (hP1 : P < 1)
    (h : α ^ 2 + (-P / (1 - P)) * (α - α ^ 2) ≤ 0) : α ≤ P := by
  rw [alpha_quad_aux hP1] at h
  have hq : 0 < 1 - P := by linarith
  have h2 : α * (α - P) ≤ 0 := by
    have := (div_nonpos_iff.1 h)
    rcases this with ⟨_, h'⟩ | ⟨h', _⟩
    · linarith
    · exact h'
  by_contra hc
  have hc := not_le.1 hc
  nlinarith

theorem tail_alg {P α T ε δ : ℝ} (hP0 : 0 < P) (hP1 : P < 1) (hδ : 0 < δ)
    (hαP : α ≤ P) (hε : P - ε < α)
    (h : α ^ 2 + (-P / (1 - P)) * (α - α ^ 2 - T) + ((-P / (1 - P)) + δ) * T ≤ 0) :
    T ≤ (P / ((1 - P) * δ)) * ε := by
  have hq : 0 < 1 - P := by linarith
  have h1 : α ^ 2 + (-P / (1 - P)) * (α - α ^ 2) + δ * T ≤ 0 := by linarith
  rw [alpha_quad_aux hP1] at h1
  have h2 : (1 - P) * δ * T ≤ α * (P - α) := by
    have : α * (α - P) / (1 - P) + δ * T ≤ 0 := h1
    have h3 : α * (α - P) / (1 - P) * (1 - P) = α * (α - P) := by field_simp
    nlinarith
  have h4 : α * (P - α) ≤ P * ε := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

/-! ### Uniform gap -/

theorem finite_gap {ι : Type*} (S : Finset ι) (g : ι → ℝ) (h : ∀ s ∈ S, 0 < g s) :
    ∃ δ > 0, ∀ s ∈ S, δ ≤ g s := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a S ha ih =>
    obtain ⟨δ, hδ, hs⟩ := ih (fun s hs => h s (Finset.mem_insert_of_mem hs))
    refine ⟨min δ (g a), lt_min hδ (h a (Finset.mem_insert_self _ _)), ?_⟩
    intro s hs'
    rcases Finset.mem_insert.1 hs' with rfl | hs'
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hs s hs')

theorem tendsto_poly_mul_geom (Q : Polynomial ℝ) {r : ℝ} (hr : |r| < 1) :
    Tendsto (fun s : ℕ => Q.eval (s : ℝ) * r ^ s) atTop (𝓝 0) := by
  have h : ∀ s : ℕ, Q.eval (s : ℝ) * r ^ s
      = ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * ((s : ℝ) ^ i * r ^ s) := by
    intro s
    rw [eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [h]
  have : (0 : ℝ) = ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * 0 := by simp
  rw [this]
  refine tendsto_finsetSum _ fun i _ => ?_
  exact (tendsto_pow_const_mul_const_pow_of_abs_lt_one i hr).const_mul _

/-- Uniform gap above level `t`: `F(s) ≥ M + δ` for all `s > t`. -/
theorem exists_gap (hp0 : 0 < p) {t : ℕ} (ht : 1 ≤ t) (hp : p < 1 / (t + 1))
    (Q : Polynomial ℝ) (M : ℝ) (hMneg : M < 0)
    (hgt : ∀ s : ℕ, t < s → M < Q.eval (s : ℝ) * (-p / (1 - p)) ^ s) :
    ∃ δ > 0, ∀ s : ℕ, t < s → M + δ ≤ Q.eval (s : ℝ) * (-p / (1 - p)) ^ s := by
  have hp2 : p < 1 / 2 := by
    refine lt_of_lt_of_le hp ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  have hr : |(-p / (1 - p))| < 1 := by
    rw [abs_div, abs_neg, abs_of_pos hp0, abs_of_pos (by linarith), div_lt_one (by linarith)]
    linarith
  have hlim := tendsto_poly_mul_geom Q hr
  have hev : ∀ᶠ s : ℕ in atTop, M / 2 < Q.eval (s : ℝ) * (-p / (1 - p)) ^ s :=
    hlim.eventually (lt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨δ, hδ, hδs⟩ := finite_gap (Finset.Ioo t N)
    (fun s => Q.eval (s : ℝ) * (-p / (1 - p)) ^ s - M)
    (fun s hs => by have := hgt s (Finset.mem_Ioo.1 hs).1; linarith)
  refine ⟨min δ (-M / 2), lt_min hδ (by linarith), fun s hs => ?_⟩
  by_cases hsN : N ≤ s
  · have := hN s hsN
    have := min_le_right δ (-M / 2)
    linarith
  · have := hδs s (Finset.mem_Ioo.2 ⟨hs, by omega⟩)
    have := min_le_left δ (-M / 2)
    linarith

/-! ### The bound -/

theorem p_pow_lt_one (hp0 : 0 < p) {t : ℕ} (ht : 1 ≤ t) (hp : p < 1 / (t + 1)) : p ^ t < 1 := by
  have : p < 1 := by
    refine lt_of_lt_of_le hp ?_
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ t := t.cast_nonneg
    linarith
  exact pow_lt_one₀ hp0.le this (by omega)

/-- **Theorem 1.6 (item 1)**: `μ_p(F) ≤ p^t` for `t`-intersecting `F`, `0 < p < 1/(t+1)`. -/
theorem muP_le_pow (hp0 : 0 < p) {t : ℕ} (ht : 1 ≤ t) (hp : p < 1 / (t + 1))
    {F : Finset (Finset (Fin n))} (hF : IsTIntersecting t F) : muP p F ≤ p ^ t := by
  have hp1 : p < 1 := by
    refine lt_of_lt_of_le hp ?_
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ t := t.cast_nonneg
    linarith
  obtain ⟨Q, hQ, h0, hM, hgt⟩ := exists_interpolation_poly t ht p hp0 hp
  simp only at h0 hM hgt
  have hineq := muP_inequality_tail hp0 hp1 ht hF Q hQ (-p ^ t / (1 - p ^ t))
    (-p ^ t / (1 - p ^ t)) h0 hM (fun s hs => (hgt s hs).le)
  have hineq' : muP p F ^ 2 + (-p ^ t / (1 - p ^ t)) * (muP p F - muP p F ^ 2) ≤ 0 := by
    linarith
  exact alpha_le_of_quad (pow_pos hp0 t) (p_pow_lt_one hp0 ht hp) hineq'

/-- The spectral input for stability: for `0 < p < 1/(t+1)` there are a polynomial `Q` of
degree at most `t - 1` and `δ > 0` such that, with `M = -p^t/(1-p^t) < 0`, the values
`Q(s)(-p/q)^s` are `1` at `s = 0`, `M` for `1 ≤ s ≤ t` and at least `M + δ` for `s > t`, and
`∑_U (-p/q)^{|U|} Q(|U|) f̂(U)² = 0` for the indicator of every `t`-intersecting family. -/
theorem stability_spectral_input (hp0 : 0 < p) {t : ℕ} (ht : 1 ≤ t) (hp : p < 1 / (t + 1)) :
    ∃ (Q : Polynomial ℝ) (δ : ℝ), Q.natDegree ≤ t - 1 ∧ 0 < δ ∧
      (-p ^ t / (1 - p ^ t) < 0) ∧
      Q.eval ((0 : ℕ) : ℝ) * (-p / (1 - p)) ^ 0 = 1 ∧
      (∀ s : ℕ, 1 ≤ s → s ≤ t →
        Q.eval (s : ℝ) * (-p / (1 - p)) ^ s = -p ^ t / (1 - p ^ t)) ∧
      (∀ s : ℕ, t < s → -p ^ t / (1 - p ^ t) + δ ≤ Q.eval (s : ℝ) * (-p / (1 - p)) ^ s) ∧
      (∀ (n : ℕ) (F : Finset (Finset (Fin n))), IsTIntersecting t F →
        ∑ U : Finset (Fin n), (-p / (1 - p)) ^ U.card * Q.eval (U.card : ℝ) *
          fhat p (indicator' F) U ^ 2 = 0) := by
  have hp1 : p < 1 := by
    refine lt_of_lt_of_le hp ?_
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ t := t.cast_nonneg
    linarith
  obtain ⟨Q, hQ, h0, hM, hgt⟩ := exists_interpolation_poly t ht p hp0 hp
  simp only at h0 hM hgt
  have hPpos : 0 < p ^ t := pow_pos hp0 t
  have hMneg : -p ^ t / (1 - p ^ t) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith [p_pow_lt_one hp0 ht hp])
  obtain ⟨δ, hδ, hgap⟩ := exists_gap hp0 ht hp Q _ hMneg hgt
  exact ⟨Q, δ, hQ, hδ, hMneg, h0, hM, hgap,
    fun n F hF => eq_poly hp0 hp1 ht hF Q hQ⟩

/-- **Lemma 2.7 (spectral tail)**: the weight above level `t` is at most `C ε` whenever
`μ_p(F) > p^t - ε`; `C` depends only on `p, t`. -/
theorem tail_weight_le (hp0 : 0 < p) {t : ℕ} (ht : 1 ≤ t) (hp : p < 1 / (t + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (F : Finset (Finset (Fin n))), IsTIntersecting t F →
      ∀ ε : ℝ, p ^ t - ε < muP p F → familyTailWeight p t F ≤ C * ε := by
  have hp1 : p < 1 := by
    refine lt_of_lt_of_le hp ?_
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ t := t.cast_nonneg
    linarith
  obtain ⟨Q, δ, hQ, hδ, _, h0, hM, hgap, _⟩ := stability_spectral_input hp0 ht hp
  have hP1 := p_pow_lt_one hp0 ht hp
  have hP0 : 0 < p ^ t := pow_pos hp0 t
  refine ⟨p ^ t / ((1 - p ^ t) * δ), by have : 0 < 1 - p ^ t := by linarith
                                        positivity, ?_⟩
  intro n F hF ε hε
  have hle := muP_le_pow hp0 ht hp hF
  have hineq := muP_inequality_tail hp0 hp1 ht hF Q hQ (-p ^ t / (1 - p ^ t))
    (-p ^ t / (1 - p ^ t) + δ) h0 hM hgap
  exact tail_alg hP0 hP1 hδ hle hε hineq

end

end Boolean.Friedgut
