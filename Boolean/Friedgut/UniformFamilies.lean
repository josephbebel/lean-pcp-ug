import Boolean.Friedgut.Stability
import Boolean.Friedgut.StabilityUniform
import ForMathlib.Probability.BinomialChernoff
import Mathlib

/-!
# Friedgut, Corollary 1.7: stability for `k`-uniform `t`-intersecting families

This file proves Corollary 1.7 of Friedgut, *On the measure of intersecting families, uniqueness
and stability* (Combinatorica 2008).

`corollary_1_7_chernoff`: for `t ≥ 1`, `ζ > 0` there are `c, k₀ > 0` (depending on `t, ζ` only)
such that a `t`-intersecting `A ⊆ C([n],k)` with `ζn < k < (1/(t+1) - ζ)n`,
`|A| ≥ (1-ε) C(n-t,k-t)`, `ε > 0` and `k ε² ≥ k₀ log(1/ε)` (the paper's rate) has
`|A \ B| < c ε C(n,k)` for some principal family `B`.

`corollary_1_7` is the same statement under the stronger hypothesis `k ε³ ≥ k₀` (which forces
`ε > 0`); it is derived from `corollary_1_7_chernoff` via `log_hyp_of_cube_hyp`, and
`log_hyp_not_cube_hyp` shows the Chernoff-rate hypothesis is strictly weaker.

## Proof outline (Section 3 of the paper, with corrections)

1. **Density comparison** (`muP_upWithin_ge`, from the double count `card_upLevel_mul`): for a
   family `G` of `k`-subsets of `W`, `μ_p(G↑ inside W) ≥ (1-p)^{n-|W|} |G|/C(|W|,k) ·
   P(Bin(|W|,p) ≥ k)`. This is the paper's (13) summed over levels.
2. **Binomial tail**: Chernoff (`upperTail_ge_chernoff`, from `binom_lowerTail_chernoff` in
   `ForMathlib.Probability.BinomialChernoff`); the Chebyshev bound `upperTail_ge`
   (Bernstein-polynomial variance identity) gives the `k ε³` variants `claim_3_1`, `small_case`.
3. **Claim 3.1** (`claim_3_1_of_tail`): with `p = (1+ε)k/n` and `P(Bin(n,p) ≥ k) ≥ 1 - ε`,
   `μ_p(A↑) ≥ p^t - (t+3)ε`.
4. **Stability** at the moving bias `p`, uniformly (`stability_uniform`, from
   `stability_uniform_range`, proved from the uniform Kindler–Safra theorem
   `kindler_safra_cube_uniform`).
5. **Projection** (`card_le_of_tail`, `small_case_of_tails`): sets of `A` missing `i ∈ T`
   generate, inside the subcube `x_i = 0`, a part of `A↑ \ B`, so there are `O(ε) C(n,k)` of
   them.

The pointwise theorem `stability` is not used: its constant depends on `p` in an uncontrolled
way.
-/

open Finset

namespace Boolean.Friedgut
open ForMathlib

noncomputable section

variable {n : ℕ} {p : ℝ}

/-! ## Binomial tail via Chebyshev -/

/-- The binomial weights `C(w,m) p^m (1-p)^(w-m)`. -/
def binomW (w : ℕ) (p : ℝ) (m : ℕ) : ℝ := (w.choose m : ℝ) * p ^ m * (1 - p) ^ (w - m)

theorem binomW_nonneg (w : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) : 0 ≤ binomW w p m := by
  unfold binomW
  have : 0 ≤ 1 - p := by linarith
  positivity

theorem sum_binomW (w : ℕ) (p : ℝ) : ∑ m ∈ range (w + 1), binomW w p m = 1 := by
  have := (add_pow p (1 - p) w).symm
  simp only [add_sub_cancel, one_pow] at this
  rw [← this]
  refine sum_congr rfl fun m _ => ?_
  unfold binomW; ring

/-- Variance of the binomial distribution. -/
theorem sum_sq_binomW (w : ℕ) (p : ℝ) :
    ∑ m ∈ range (w + 1), ((w : ℝ) * p - m) ^ 2 * binomW w p m = w * p * (1 - p) := by
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.variance ℝ w)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
    Polynomial.eval_one, nsmul_eq_mul, bernsteinPolynomial] at h
  rw [← h]
  refine sum_congr rfl fun m _ => ?_
  unfold binomW
  simp

theorem lowerTerm_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {w k m : ℕ} {D : ℝ} (hD : 0 < D)
    (hwk : (k : ℝ) + D ≤ w * p) (hm : m < k) :
    binomW w p m ≤ ((w : ℝ) * p - m) ^ 2 * binomW w p m / D ^ 2 := by
  have hb := binomW_nonneg w hp0 hp1 m
  have hmk : (m : ℝ) + 1 ≤ k := by exact_mod_cast hm
  have h1 : D ^ 2 ≤ ((w : ℝ) * p - m) ^ 2 := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- **Chebyshev for the binomial distribution**: if `wp ≥ k + D` with `D > 0` then
`P(Bin(w,p) ≥ k) ≥ 1 - wp(1-p)/D²`. -/
theorem upperTail_ge (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {w k : ℕ} {D : ℝ} (hD : 0 < D)
    (hwk : (k : ℝ) + D ≤ w * p) :
    1 - w * p * (1 - p) / D ^ 2 ≤ ∑ m ∈ (range (w + 1)).filter (k ≤ ·), binomW w p m := by
  have hsplit := sum_filter_add_sum_filter_not (range (w + 1)) (k ≤ ·) (binomW w p)
  rw [sum_binomW] at hsplit
  have hlow : ∑ m ∈ (range (w + 1)).filter (fun m => ¬ k ≤ m), binomW w p m ≤
      w * p * (1 - p) / D ^ 2 := by
    calc ∑ m ∈ (range (w + 1)).filter (fun m => ¬ k ≤ m), binomW w p m
        ≤ ∑ m ∈ (range (w + 1)).filter (fun m => ¬ k ≤ m),
            ((w : ℝ) * p - m) ^ 2 * binomW w p m / D ^ 2 :=
          sum_le_sum fun m hm => lowerTerm_le hp0 hp1 hD hwk (by simpa using (mem_filter.mp hm).2)
      _ ≤ ∑ m ∈ range (w + 1), ((w : ℝ) * p - m) ^ 2 * binomW w p m / D ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ => by
            have := binomW_nonneg w hp0 hp1 m; positivity
      _ = w * p * (1 - p) / D ^ 2 := by rw [← sum_div, sum_sq_binomW]
  linarith

/-! ## Binomial tail via Chernoff -/

/-- **Chernoff for the binomial distribution**, in the form used below: if `k ≤ wp` then
`P(Bin(w,p) ≥ k) ≥ 1 - exp(-(wp - k)² / (2wp))` (from `binom_lowerTail_chernoff`). -/
theorem upperTail_ge_chernoff (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {w k : ℕ} (hwk : (k : ℝ) ≤ w * p) :
    1 - Real.exp (-(w * p - k) ^ 2 / (2 * (w * p))) ≤
      ∑ m ∈ (range (w + 1)).filter (k ≤ ·), binomW w p m := by
  have hsplit := sum_filter_add_sum_filter_not (range (w + 1)) (k ≤ ·) (binomW w p)
  rw [sum_binomW] at hsplit
  have hlow : ∑ m ∈ (range (w + 1)).filter (fun m : ℕ => (m : ℝ) < k), binomW w p m ≤
      Real.exp (-(w * p - k) ^ 2 / (2 * (w * p))) :=
    binom_lowerTail_chernoff hp0 hp1 k.cast_nonneg hwk
  have he : (range (w + 1)).filter (fun m => ¬ k ≤ m) =
      (range (w + 1)).filter (fun m : ℕ => (m : ℝ) < k) := by
    ext m; simp [not_le]
  rw [he] at hsplit
  linarith

/-- Chernoff tail estimate for Claim 3.1: for `μ = (1+ε)k` the failure probability
`exp(-(μ - k)²/(2μ))` is at most `ε` once `k ε² ≥ 3 log(1/ε)`. -/
theorem chernoff_main_arith {k : ℕ} {ε μ : ℝ} (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hlog : 3 * Real.log (1 / ε) ≤ k * ε ^ 2) (hμ : μ = (1 + ε) * k) :
    Real.exp (-(μ - k) ^ 2 / (2 * μ)) ≤ ε := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have e : -(μ - k) ^ 2 / (2 * μ) = -(k * ε ^ 2) / (2 * (1 + ε)) := by
    rw [hμ]; field_simp; ring
  have h1 : -(k * ε ^ 2) / (2 * (1 + ε)) ≤ -(k * ε ^ 2) / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 0 ≤ k * ε ^ 2 := by positivity
    nlinarith
  have h2 : -(k * ε ^ 2) / 3 ≤ Real.log ε := by
    have : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
    linarith
  rw [e]
  calc Real.exp _ ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (h1.trans h2)
    _ = ε := Real.exp_log hε0

/-- Chernoff tail estimate for the projection step: for `μ = (1+ε)k - p` (the mean of
`Bin(n-1,p)` when `p = (1+ε)k/n`), `k ≤ μ` and `exp(-(μ - k)²/(2μ)) ≤ 1/2`, once `ε k ≥ 2` and
`k ε² ≥ 16 log 2`. -/
theorem chernoff_proj_arith {k : ℕ} {ε p μ : ℝ} (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hεk : 2 ≤ ε * k) (hlog : 16 * Real.log 2 ≤ k * ε ^ 2)
    (hμ : μ = (1 + ε) * k - p) :
    (k : ℝ) ≤ μ ∧ Real.exp (-(μ - k) ^ 2 / (2 * μ)) ≤ 1 / 2 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hD : ε * k / 2 ≤ μ - k := by rw [hμ]; linarith
  have hμ0 : 0 < μ := by linarith
  have hμ2 : μ ≤ 2 * k := by rw [hμ]; nlinarith
  refine ⟨by linarith, ?_⟩
  have hD2 : (ε * k / 2) ^ 2 ≤ (μ - k) ^ 2 := pow_le_pow_left₀ (by positivity) hD 2
  have hx : Real.log 2 ≤ (μ - k) ^ 2 / (2 * μ) := by
    rw [le_div_iff₀ (by positivity)]
    have : (ε * k / 2) ^ 2 = (k * ε ^ 2) * k / 4 := by ring
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  have e : -(μ - k) ^ 2 / (2 * μ) = -((μ - k) ^ 2 / (2 * μ)) := by ring
  rw [e]
  calc Real.exp _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]

/-! ## Upper shadows: the density comparison (13) -/

/-- The `m`-subsets of `W` containing a member of `G`. -/
def upLevel (W : Finset (Fin n)) (G : Finset (Finset (Fin n))) (m : ℕ) :
    Finset (Finset (Fin n)) :=
  (W.powersetCard m).filter (fun x => ∃ a ∈ G, a ⊆ x)

/-- The subsets of `W` containing a member of `G` (the up-set of `G` inside the subcube of
subsets of `W`). -/
def upWithin (W : Finset (Fin n)) (G : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  univ.filter (fun x => x ⊆ W ∧ ∃ a ∈ G, a ⊆ x)

theorem card_above_ge {W a : Finset (Fin n)} {G : Finset (Finset (Fin n))} {k m : ℕ}
    (ha : a ∈ G) (haW : a ⊆ W) (hak : a.card = k) (hkm : k ≤ m) :
    (W.card - k).choose (m - k) ≤ ((upLevel W G m).filter (fun x => a ⊆ x)).card := by
  have hcard : ((W \ a).powersetCard (m - k)).card = (W.card - k).choose (m - k) := by
    rw [card_powersetCard, card_sdiff_of_subset haW, hak]
  rw [← hcard, ← card_image_of_injOn (f := fun y => a ∪ y)]
  · apply card_le_card
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨hyW, hyc⟩ := mem_powersetCard.mp hy
    have hdisj : Disjoint a y := disjoint_left.mpr fun i hia hiy => (mem_sdiff.mp (hyW hiy)).2 hia
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, a, ha, subset_union_left⟩,
      subset_union_left⟩
    · exact union_subset haW (hyW.trans sdiff_subset)
    · rw [card_union_of_disjoint hdisj, hak, hyc]; omega
  · intro y₁ hy₁ y₂ hy₂ h
    have d₁ : Disjoint a y₁ := disjoint_left.mpr fun i hia hiy =>
      (mem_sdiff.mp ((mem_powersetCard.mp hy₁).1 hiy)).2 hia
    have d₂ : Disjoint a y₂ := disjoint_left.mpr fun i hia hiy =>
      (mem_sdiff.mp ((mem_powersetCard.mp hy₂).1 hiy)).2 hia
    have := congrArg (· \ a) h
    simpa [union_sdiff_cancel_left d₁, union_sdiff_cancel_left d₂] using this

theorem card_below_le {x : Finset (Fin n)} {G : Finset (Finset (Fin n))} {k m : ℕ}
    (hG : ∀ a ∈ G, a.card = k) (hx : x.card = m) :
    (G.filter (fun a => a ⊆ x)).card ≤ m.choose k := by
  rw [← hx, ← card_powersetCard]
  apply card_le_card
  intro a ha
  obtain ⟨haG, hax⟩ := mem_filter.mp ha
  exact mem_powersetCard.mpr ⟨hax, hG a haG⟩

/-- Double counting: `|G| C(w-k, m-k) ≤ |G↑_m| C(m,k)`. -/
theorem card_upLevel_mul {W : Finset (Fin n)} {G : Finset (Finset (Fin n))} {k m : ℕ}
    (hG : ∀ a ∈ G, a ⊆ W ∧ a.card = k) (hkm : k ≤ m) :
    G.card * (W.card - k).choose (m - k) ≤ (upLevel W G m).card * m.choose k := by
  refine card_mul_le_card_mul (fun a x => a ⊆ x) (fun a ha => ?_) (fun x hx => ?_)
  · exact card_above_ge ha (hG a ha).1 (hG a ha).2 hkm
  · exact card_below_le (fun a ha => (hG a ha).2)
      (mem_powersetCard.mp (mem_filter.mp hx).1).2

/-- Real form of (13): `|G↑_m| / C(w,m) ≥ |G| / C(w,k)`. -/
theorem card_upLevel_ge {W : Finset (Fin n)} {G : Finset (Finset (Fin n))} {k m : ℕ}
    (hG : ∀ a ∈ G, a ⊆ W ∧ a.card = k) (hkm : k ≤ m) (hmw : m ≤ W.card) :
    (G.card : ℝ) / W.card.choose k * W.card.choose m ≤ (upLevel W G m).card := by
  have h := card_upLevel_mul hG hkm
  have hc := Nat.choose_mul (n := W.card) hkm
  have h1 : (0 : ℝ) < W.card.choose k := by exact_mod_cast Nat.choose_pos (hkm.trans hmw)
  have h2 : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hkm
  have hR : (G.card : ℝ) * ((W.card.choose m : ℝ) * m.choose k) ≤
      (upLevel W G m).card * m.choose k * W.card.choose k := by
    have hc' : (W.card.choose m : ℝ) * m.choose k =
        W.card.choose k * (W.card - k).choose (m - k) := by exact_mod_cast hc
    have h' : (G.card : ℝ) * (W.card - k).choose (m - k) ≤ (upLevel W G m).card * m.choose k := by
      exact_mod_cast h
    rw [hc']
    nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ h1]
  have e1 : (G.card : ℝ) * ((W.card.choose m : ℝ) * m.choose k) =
      (G.card * W.card.choose m) * m.choose k := by ring
  have e2 : ((upLevel W G m).card : ℝ) * m.choose k * W.card.choose k =
      ((upLevel W G m).card * W.card.choose k) * m.choose k := by ring
  rw [e1, e2] at hR
  exact le_of_mul_le_mul_right hR h2

theorem sum_upLevel (W : Finset (Fin n)) (G : Finset (Finset (Fin n))) (m : ℕ) :
    ∑ x ∈ upLevel W G m, pointMass p x = (upLevel W G m).card * (p ^ m * (1 - p) ^ (n - m)) := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun x hx => ?_
  unfold pointMass
  rw [(mem_powersetCard.mp (mem_filter.mp hx).1).2]

theorem le_muP_upWithin (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (W : Finset (Fin n))
    (G : Finset (Finset (Fin n))) (S : Finset ℕ) :
    ∑ m ∈ S, ∑ x ∈ upLevel W G m, pointMass p x ≤ muP p (upWithin W G) := by
  have hdisj : (S : Set ℕ).PairwiseDisjoint (upLevel W G) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun x hi hj => hij ?_
    rw [← (mem_powersetCard.mp (mem_filter.mp hi).1).2, (mem_powersetCard.mp (mem_filter.mp hj).1).2]
  rw [← sum_biUnion hdisj]
  unfold muP
  refine sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => ?_
  · intro x hx
    obtain ⟨m, -, hx⟩ := mem_biUnion.mp hx
    obtain ⟨hxW, a, ha, hax⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_powersetCard.mp hxW).1, a, ha, hax⟩
  · unfold pointMass
    have : 0 ≤ 1 - p := by linarith
    positivity

theorem binom_term_le {W : Finset (Fin n)} {G : Finset (Finset (Fin n))} {k m : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hG : ∀ a ∈ G, a ⊆ W ∧ a.card = k) (hkm : k ≤ m)
    (hmw : m ≤ W.card) :
    (1 - p) ^ (n - W.card) * ((G.card : ℝ) / W.card.choose k) * binomW W.card p m ≤
      (upLevel W G m).card * (p ^ m * (1 - p) ^ (n - m)) := by
  have hWn : W.card ≤ n := by simpa using card_le_univ W
  have hq : 0 ≤ 1 - p := by linarith
  have hpow : (1 - p) ^ (n - W.card) * (1 - p) ^ (W.card - m) = (1 - p) ^ (n - m) := by
    rw [← pow_add]; congr 1; omega
  have h := card_upLevel_ge hG hkm hmw
  have e : (1 - p) ^ (n - W.card) * ((G.card : ℝ) / W.card.choose k) * binomW W.card p m =
      ((G.card : ℝ) / W.card.choose k * W.card.choose m) * (p ^ m * (1 - p) ^ (n - m)) := by
    unfold binomW; rw [← hpow]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- **Density comparison** (the paper's (13) summed against `μ_p`): for a family `G` of
`k`-subsets of `W`,
`μ_p(G↑ inside W) ≥ (1-p)^(n-|W|) · |G|/C(|W|,k) · P(Bin(|W|,p) ≥ k)`. -/
theorem muP_upWithin_ge {W : Finset (Fin n)} {G : Finset (Finset (Fin n))} {k : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hG : ∀ a ∈ G, a ⊆ W ∧ a.card = k) :
    (1 - p) ^ (n - W.card) * ((G.card : ℝ) / W.card.choose k) *
        ∑ m ∈ (range (W.card + 1)).filter (k ≤ ·), binomW W.card p m ≤
      muP p (upWithin W G) := by
  refine le_trans ?_ (le_muP_upWithin hp0 hp1 W G ((range (W.card + 1)).filter (k ≤ ·)))
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨hm1, hm2⟩ := mem_filter.mp hm
  rw [sum_upLevel]
  exact binom_term_le hp0 hp1 hG hm2 (by simpa [Nat.lt_succ_iff] using hm1)

/-! ## The extremal ratio `C(n-t,k-t)/C(n,k)` -/

theorem descFactorial_ge_real {k t : ℕ} (htk : t ≤ k) :
    ((k : ℝ) - t) ^ t ≤ (t.factorial : ℝ) * k.choose t := by
  have h := Nat.pow_sub_le_descFactorial k t
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  have h' : (((k + 1 - t : ℕ) : ℝ)) ^ t ≤ (t.factorial : ℝ) * k.choose t := by exact_mod_cast h
  have hc : (((k + 1 - t : ℕ) : ℝ)) = k + 1 - t := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hc] at h'
  have h0 : (0 : ℝ) ≤ k - t := by
    have : (t : ℝ) ≤ k := by exact_mod_cast htk
    linarith
  exact le_trans (pow_le_pow_left₀ h0 (by linarith) t) h'

theorem descFactorial_le_real (n t : ℕ) : (t.factorial : ℝ) * n.choose t ≤ (n : ℝ) ^ t := by
  have h := Nat.descFactorial_le_pow n t
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  exact_mod_cast h

/-- `C(n-t,k-t)/C(n,k) = C(k,t)/C(n,t) ≥ (k-t)^t/n^t ≥ (1 - t²/k) (k/n)^t`. (The paper's
`C(n-t,k-t) > (k/n)^t C(n,k)` has the inequality backwards; the loss `t²/k` is absorbed by
the hypotheses on `k` and `ε`, via `t² ≤ k ε`.) -/
theorem choose_ratio_ge {n k t : ℕ} (htk : t ≤ k) (hkn : k ≤ n) (hk : 0 < k) :
    (1 - (t : ℝ) ^ 2 / k) * ((k : ℝ) / n) ^ t ≤ ((n - t).choose (k - t) : ℝ) / n.choose k := by
  have hC : (n.choose k : ℝ) * k.choose t = n.choose t * (n - t).choose (k - t) := by
    exact_mod_cast Nat.choose_mul (n := n) htk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hk hkn)
  have hnk : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hnt : (0 : ℝ) < n.choose t := by exact_mod_cast Nat.choose_pos (htk.trans hkn)
  have hf : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
  have htk' : (t : ℝ) ≤ k := by exact_mod_cast htk
  -- Bernoulli's inequality
  have hB : 1 + (t : ℝ) * (-(t / k)) ≤ (1 + -(t / k)) ^ t := by
    apply one_add_mul_le_pow
    have : (t : ℝ) / k ≤ 1 := (div_le_one hk0).mpr htk'
    linarith
  have hB' : (1 - (t : ℝ) ^ 2 / k) * ((k : ℝ) / n) ^ t ≤ ((k - t) / n) ^ t := by
    have e1 : 1 + (t : ℝ) * (-(t / k)) = 1 - (t : ℝ) ^ 2 / k := by ring
    have e2 : ((k - t) / n : ℝ) ^ t = (1 + -(t / k)) ^ t * ((k : ℝ) / n) ^ t := by
      rw [← mul_pow]; congr 1; field_simp; ring
    rw [e2, ← e1]
    exact mul_le_mul_of_nonneg_right hB (by positivity)
  refine le_trans hB' ?_
  have hratio : ((n - t).choose (k - t) : ℝ) / n.choose k = (k.choose t : ℝ) / n.choose t := by
    rw [div_eq_div_iff hnk.ne' hnt.ne']; linarith
  rw [hratio, div_pow, div_le_div_iff₀ (by positivity) hnt]
  have h1 := descFactorial_ge_real htk
  have h2 := descFactorial_le_real n t
  have h3 : ((k : ℝ) - t) ^ t * (t.factorial * n.choose t) ≤
      (t.factorial * k.choose t) * (n : ℝ) ^ t :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have e : ((k : ℝ) - t) ^ t * (t.factorial * n.choose t) =
      t.factorial * (((k : ℝ) - t) ^ t * n.choose t) := by ring
  have e' : ((t.factorial : ℝ) * k.choose t) * (n : ℝ) ^ t =
      t.factorial * (k.choose t * (n : ℝ) ^ t) := by ring
  rw [e, e'] at h3
  exact le_of_mul_le_mul_left h3 hf

/-! ## Arithmetic for the choice `p = (1+ε) k / n` -/

theorem np_eq {n k : ℕ} {ε p : ℝ} (hn : 0 < (n : ℝ)) (hp : p = (1 + ε) * k / n) :
    (n : ℝ) * p = (1 + ε) * k := by
  rw [hp]; field_simp

/-- Chebyshev tail estimate for Claim 3.1: with `D = εk`, `np(1-p)/D² ≤ ε` once
`k ε³ ≥ 2`. -/
theorem tail_main_arith {n k : ℕ} {ε p : ℝ} (hn : 0 < (n : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hk3 : 2 ≤ k * ε ^ 3) (hp : p = (1 + ε) * k / n) (hp0 : 0 ≤ p) :
    (n : ℝ) * p * (1 - p) / (ε * k) ^ 2 ≤ ε := by
  have hnp := np_eq hn hp
  have hk : (0 : ℝ) < k := by
    by_contra h
    have : (k : ℝ) = 0 := le_antisymm (not_lt.mp h) k.cast_nonneg
    rw [this] at hk3; linarith
  have h1 : (n : ℝ) * p * (1 - p) ≤ (n : ℝ) * p := by
    have : 0 ≤ (n : ℝ) * p := by positivity
    nlinarith
  have h2 : (1 + ε) * (k : ℝ) ≤ 2 * k := by nlinarith
  have h3 : 2 * (k : ℝ) ≤ ε * (ε * k) ^ 2 := by
    have : ε * (ε * k) ^ 2 = (k * ε ^ 3) * k := by ring
    rw [this]; nlinarith
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem eps_cube_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : ε ^ 3 ≤ ε ^ 2 ∧ ε ^ 2 ≤ ε := by
  constructor <;> nlinarith [sq_nonneg ε, mul_nonneg hε0 (sq_nonneg ε)]

/-- Chebyshev tail estimate for the projection step: for `w = n - 1` and `D = εk - 1`,
`D > 0`, `k + D ≤ wp` and `1 - wp(1-p)/D² ≥ 1/2` once `k ε³ ≥ 16`. -/
theorem tail_proj_arith {n k : ℕ} {ε p : ℝ} (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hk3 : 16 ≤ k * ε ^ 3) (hp : p = (1 + ε) * k / n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < ε * k - 1 ∧ (k : ℝ) + (ε * k - 1) ≤ ((n - 1 : ℕ) : ℝ) * p ∧
      1 / 2 ≤ 1 - ((n - 1 : ℕ) : ℝ) * p * (1 - p) / (ε * k - 1) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnp := np_eq hn' hp
  have hcast : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
  have ⟨e3, e2⟩ := eps_cube_le hε0.le (by linarith)
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hεk2 : 16 ≤ k * ε ^ 2 := le_trans hk3 (mul_le_mul_of_nonneg_left e3 hk0)
  have hεk : 16 ≤ ε * k := by nlinarith
  refine ⟨by linarith, ?_, ?_⟩
  · rw [hcast]; nlinarith
  · have hD : ε * k / 2 ≤ ε * k - 1 := by linarith
    have hD2 : (ε * k) ^ 2 / 4 ≤ (ε * k - 1) ^ 2 := by nlinarith
    have hnum : ((n - 1 : ℕ) : ℝ) * p * (1 - p) ≤ 2 * k := by
      rw [hcast]
      have : (0 : ℝ) ≤ (n - 1) * p := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      nlinarith
    have hbig : 4 * (k : ℝ) ≤ (ε * k) ^ 2 / 4 := by
      have : (ε * k) ^ 2 / 4 = (k * ε ^ 2) * k / 4 := by ring
      rw [this]; nlinarith
    have hpos : 0 < (ε * k - 1) ^ 2 := by nlinarith
    have : ((n - 1 : ℕ) : ℝ) * p * (1 - p) / (ε * k - 1) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ hpos]; linarith
    linarith

/-- `(1+ε)^{-t} ≥ 1 - tε`. -/
theorem one_sub_le_inv_pow {ε : ℝ} (hε : 0 ≤ ε) (t : ℕ) : 1 - t * ε ≤ (1 / (1 + ε)) ^ t := by
  have h1 : 1 / (1 + ε) = 1 + -(ε / (1 + ε)) := by field_simp; ring
  have h2 : ε / (1 + ε) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h3 : ε / (1 + ε) ≤ ε := div_le_self hε (by linarith)
  rw [h1]
  refine le_trans ?_ (one_add_mul_le_pow (by linarith) t)
  have : (t : ℝ) * (ε / (1 + ε)) ≤ t * ε := mul_le_mul_of_nonneg_left h3 t.cast_nonneg
  linarith

theorem final_arith {ε P : ℝ} {t : ℕ} (hε0 : 0 ≤ ε) (hsmall : (t + 3) * ε < 1) (hP0 : 0 ≤ P)
    (hP1 : P ≤ 1) : P - (t + 3) * ε ≤ (1 - ε) * ((1 - ε) * ((1 - ε) * ((1 - t * ε) * P))) := by
  have ht : (0 : ℝ) ≤ t := t.cast_nonneg
  have h3 : 1 - 3 * ε ≤ (1 - ε) * ((1 - ε) * (1 - ε)) := by nlinarith [sq_nonneg ε]
  have h4 : 1 - (t + 3) * ε ≤ (1 - 3 * ε) * (1 - t * ε) := by nlinarith [mul_nonneg ht hε0]
  have h5 : 0 ≤ 1 - t * ε := by nlinarith
  have h6 : 1 - (t + 3) * ε ≤ (1 - ε) * ((1 - ε) * (1 - ε)) * (1 - t * ε) :=
    le_trans h4 (mul_le_mul_of_nonneg_right h3 h5)
  have h7 : P - (t + 3) * ε ≤ (1 - (t + 3) * ε) * P := by
    have hX : 0 ≤ (t + 3) * ε := by positivity
    nlinarith [mul_nonneg hX (sub_nonneg.mpr hP1)]
  have h8 := mul_le_mul_of_nonneg_right h6 hP0
  have e : (1 - ε) * ((1 - ε) * ((1 - ε) * ((1 - t * ε) * P))) =
      (1 - ε) * ((1 - ε) * (1 - ε)) * (1 - t * ε) * P := by ring
  rw [e]; linarith

/-! ## Claim 3.1 -/

/-- **Claim 3.1** (with explicit error), given the binomial tail: for `p = (1+ε)k/n` with
`P(Bin(n,p) ≥ k) ≥ 1 - ε`, the up-set of `A` has `μ_p(A↑) ≥ p^t - (t+3) ε`. The tail is
supplied by Chebyshev in `claim_3_1` and by Chernoff in `small_case_chernoff`. -/
theorem claim_3_1_of_tail {n k t : ℕ} {A : Finset (Finset (Fin n))} {ε p : ℝ}
    (htk : t ≤ k) (hkn : k < n) (hk : 0 < k) (hA : ∀ a ∈ A, a.card = k)
    (hcard : (1 - ε) * ((n - t).choose (k - t) : ℝ) ≤ A.card) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (ht2 : (t : ℝ) ^ 2 ≤ k * ε) (hp : p = (1 + ε) * k / n) (hp1 : p < 1)
    (hS : 1 - ε ≤ ∑ m ∈ (range (n + 1)).filter (k ≤ ·), binomW n p m) :
    p ^ t - (t + 3) * ε ≤ muP p (upsetOf A) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hkn)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hp0 : 0 < p := by rw [hp]; positivity
  have hpt1 : p ^ t ≤ 1 := pow_le_one₀ hp0.le hp1.le
  have hmu0 : 0 ≤ muP p (upsetOf A) := muP_nonneg hp0 hp1 _
  by_cases hsmall : (t + 3) * ε < 1
  swap
  · have : 0 ≤ (t : ℝ) := t.cast_nonneg
    linarith
  -- density comparison on the whole cube
  have hG : ∀ a ∈ A, a ⊆ (univ : Finset (Fin n)) ∧ a.card = k := fun a ha => ⟨subset_univ a, hA a ha⟩
  have hdens := muP_upWithin_ge (W := univ) hp0.le hp1.le hG
  simp only [card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, one_mul] at hdens
  have hsub : upWithin (univ : Finset (Fin n)) A ⊆ upsetOf A := fun x hx => by
    obtain ⟨-, -, a, ha, hax⟩ := mem_filter.mp hx
    exact mem_upsetOf.mpr ⟨a, ha, hax⟩
  have hmono := muP_mono hp0 hp1 hsub
  set S := ∑ m ∈ (range (n + 1)).filter (k ≤ ·), binomW n p m
  -- the density `D0 = |A| / C(n,k)`
  set D0 := (A.card : ℝ) / n.choose k with hD0
  have hnk : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn.le
  have hr := choose_ratio_ge htk hkn.le hk
  have hq1 : 1 - ε ≤ 1 - (t : ℝ) ^ 2 / k := by
    have : (t : ℝ) ^ 2 / k ≤ ε := by rw [div_le_iff₀ hk']; linarith
    linarith
  have hkn_pow : (1 - t * ε) * p ^ t ≤ ((k : ℝ) / n) ^ t := by
    have e : ((k : ℝ) / n) ^ t = (1 / (1 + ε)) ^ t * p ^ t := by
      rw [← mul_pow, hp]; congr 1; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (one_sub_le_inv_pow hε0.le t) (by positivity)
  have ht0 : (0 : ℝ) ≤ t := t.cast_nonneg
  have hh5 : 0 ≤ 1 - t * ε := by nlinarith
  have hε1' : 0 ≤ 1 - ε := by linarith
  have hD0a : (1 - ε) * (((n - t).choose (k - t) : ℝ) / n.choose k) ≤ D0 := by
    rw [hD0, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hcard hnk.le
  have hratio : (1 - ε) * ((1 - t * ε) * p ^ t) ≤ ((n - t).choose (k - t) : ℝ) / n.choose k := by
    refine le_trans ?_ hr
    exact mul_le_mul hq1 hkn_pow (by positivity) (by linarith)
  have hD0b : (1 - ε) * ((1 - ε) * ((1 - t * ε) * p ^ t)) ≤ D0 :=
    le_trans (mul_le_mul_of_nonneg_left hratio hε1') hD0a
  have hD0nn : 0 ≤ D0 := by positivity
  have hfin : (1 - ε) * ((1 - ε) * ((1 - ε) * ((1 - t * ε) * p ^ t))) ≤ D0 * S := by
    rw [mul_comm D0 S]
    exact mul_le_mul hS hD0b (by positivity) (by linarith)
  have := final_arith hε0.le hsmall (by positivity) hpt1
  linarith

/-- **Claim 3.1** (with explicit error, Chebyshev tail): for `p = (1+ε)k/n`, the up-set of `A`
has `μ_p(A↑) ≥ p^t - (t+3) ε`, provided `k ε³ ≥ 2`. -/
theorem claim_3_1 {n k t : ℕ} {A : Finset (Finset (Fin n))} {ε p : ℝ}
    (htk : t ≤ k) (hkn : k < n) (hA : ∀ a ∈ A, a.card = k)
    (hcard : (1 - ε) * ((n - t).choose (k - t) : ℝ) ≤ A.card) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (ht2 : (t : ℝ) ^ 2 ≤ k * ε) (hk3 : 2 ≤ k * ε ^ 3) (hp : p = (1 + ε) * k / n)
    (hp1 : p < 1) : p ^ t - (t + 3) * ε ≤ muP p (upsetOf A) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hkn)
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hk3; simp at hk3; linarith
    · exact h
  have hp0 : 0 < p := by rw [hp]; positivity
  have hnp := np_eq hn hp
  have htail := upperTail_ge (w := n) (k := k) (D := ε * k) hp0.le hp1.le (by positivity)
    (by rw [hnp]; linarith)
  have htail' := tail_main_arith hn hε0 hε1 hk3 hp hp0.le
  exact claim_3_1_of_tail htk hkn hk hA hcard hε0 hε1 ht2 hp hp1 (by linarith)

/-! ## Projection back to level `k` -/

/-- A family `G` of `k`-sets avoiding the coordinate `i` has
`|G| ≤ 4 C(n,k) μ_p(G↑ inside the subcube x_i = 0)`, provided `P(Bin(n-1,p) ≥ k) ≥ 1/2` and
`p ≤ 1/2`. -/
theorem card_le_of_tail {n k : ℕ} {G : Finset (Finset (Fin n))} {i : Fin n}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hG : ∀ a ∈ G, i ∉ a ∧ a.card = k) (hkn : k < n)
    (htail : 1 / 2 ≤ ∑ m ∈ (range (n - 1 + 1)).filter (k ≤ ·), binomW (n - 1) p m) :
    (G.card : ℝ) ≤ 4 * n.choose k * muP p (upWithin (univ.erase i) G) := by
  have hW : (univ.erase i).card = n - 1 := by simp [card_erase_of_mem]
  have hG' : ∀ a ∈ G, a ⊆ univ.erase i ∧ a.card = k := fun a ha =>
    ⟨fun j hj => mem_erase.mpr ⟨fun h => (hG a ha).1 (h ▸ hj), mem_univ j⟩, (hG a ha).2⟩
  have h := muP_upWithin_ge (p := p) hp0.le (by linarith) hG'
  rw [hW, show n - (n - 1) = 1 by omega, pow_one] at h
  have hc1 : (0 : ℝ) < (n - 1).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have hcle : ((n - 1).choose k : ℝ) ≤ n.choose k := by
    exact_mod_cast Nat.choose_le_choose k (Nat.sub_le n 1)
  have hGn : 0 ≤ (G.card : ℝ) := G.card.cast_nonneg
  have hd : (G.card : ℝ) / n.choose k ≤ (G.card : ℝ) / (n - 1).choose k :=
    div_le_div_of_nonneg_left hGn hc1 hcle
  have hq : 1 / 2 ≤ 1 - p := by linarith
  have h2 : 1 / 2 * ((G.card : ℝ) / n.choose k) * (1 / 2) ≤
      (1 - p) * ((G.card : ℝ) / (n - 1).choose k) *
        ∑ m ∈ (range (n - 1 + 1)).filter (k ≤ ·), binomW (n - 1) p m := by
    gcongr
  have hnk : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn.le
  have h3 : (G.card : ℝ) / n.choose k ≤ 4 * muP p (upWithin (univ.erase i) G) := by linarith
  rw [div_le_iff₀ hnk] at h3
  linarith

/-! ## Uniform stability -/

/-- **Theorem 1.6 (item 3), uniform in `p` on compact ranges.** For `t ≥ 1` and
`0 < a ≤ p ≤ b < 1/(t+1)`, one constant `c = c(a,b,t)` serves every `p ∈ [a,b]`.

The paper's derivation of Corollary 1.7 uses this silently: it applies Theorem 1.6 at
`p = ℓ/n`, which varies with `n` and `k`, while claiming a constant `c = c(ζ)`. Theorem
`stability` gives a constant for each *fixed* `p` with no control on its dependence on `p`, so
it does not suffice. In the proof of `stability` every constant (the Lemma 2.7 constant of
`tail_weight_le`, the Kindler–Safra constants, and the explicit gaps `(p(1-p))^K`,
`p^{2K}(1-p)^K`, `p^t(1-p)`) can be taken uniform for `p` in a compact subinterval of
`(0, 1/(t+1))`; this is done in `stability_uniform_range`, using the uniform Kindler–Safra
theorem `kindler_safra_cube_uniform` and the uniform Lemma 2.7 `familyTailWeight_le_uniform`. -/
theorem stability_uniform {t : ℕ} (ht : 1 ≤ t) {a b : ℝ} (ha : 0 < a) (hb : b < 1 / (t + 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, a ≤ p → p ≤ b → ∀ (n : ℕ), t ≤ n →
      ∀ F : Finset (Finset (Fin n)), IsTIntersecting t F →
        ∀ ε : ℝ, p ^ t - ε ≤ muP p F →
          ∃ B : Finset (Finset (Fin n)), IsUmvirate t B ∧ muP p (symmDiff F B) ≤ c * ε := by
  exact stability_uniform_range ht ha hb

/-! ## Assembly -/

/-- The sets of `A` missing the point `i ∈ T` lie in `A↑ \ B` after closing up inside the
subcube `x_i = 0`. -/
theorem upWithin_subset_symmDiff {A : Finset (Finset (Fin n))} {T : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ T) :
    upWithin (univ.erase i) (A.filter (fun a => i ∉ a)) ⊆
      symmDiff (upsetOf A) (univ.filter fun x => T ⊆ x) := by
  intro x hx
  obtain ⟨-, hxW, a, ha, hax⟩ := mem_filter.mp hx
  rw [mem_symmDiff]
  left
  refine ⟨mem_upsetOf.mpr ⟨a, (mem_filter.mp ha).1, hax⟩, fun hxB => ?_⟩
  have hix : i ∈ x := (mem_filter.mp hxB).2 hi
  exact (notMem_erase i univ) (hxW hix)

theorem filter_not_subset_subset_biUnion (A : Finset (Finset (Fin n))) (T : Finset (Fin n)) :
    A.filter (fun a => ¬ T ⊆ a) ⊆ T.biUnion (fun i => A.filter (fun a => i ∉ a)) := by
  intro a ha
  obtain ⟨haA, hTa⟩ := mem_filter.mp ha
  obtain ⟨i, hiT, hia⟩ := not_subset.mp hTa
  exact mem_biUnion.mpr ⟨i, hiT, mem_filter.mpr ⟨haA, hia⟩⟩

theorem card_family_le {n k : ℕ} {A : Finset (Finset (Fin n))} (hA : ∀ a ∈ A, a.card = k) :
    A.card ≤ n.choose k := by
  have : A ⊆ (univ : Finset (Fin n)).powersetCard k := fun a ha =>
    mem_powersetCard.mpr ⟨subset_univ a, hA a ha⟩
  simpa using card_le_card this

/-- The small-`ε` case of Corollary 1.7, given the uniform stability constant and the two
binomial tails at `p = (1+ε)k/n` (`P(Bin(n,p) ≥ k) ≥ 1 - ε` for Claim 3.1 and
`P(Bin(n-1,p) ≥ k) ≥ 1/2` for the projection). The tails are supplied by Chebyshev in
`small_case` and by Chernoff in `small_case_chernoff`. -/
theorem small_case_of_tails {t n k : ℕ} {A : Finset (Finset (Fin n))} {ε ζ cs : ℝ}
    (hstab : ∀ p : ℝ, ζ ≤ p → p ≤ 1 / (t + 1) - ζ / 2 → ∀ (n : ℕ), t ≤ n →
      ∀ F : Finset (Finset (Fin n)), IsTIntersecting t F →
        ∀ ε : ℝ, p ^ t - ε ≤ muP p F →
          ∃ B : Finset (Finset (Fin n)), IsUmvirate t B ∧ muP p (symmDiff F B) ≤ cs * ε)
    (ht : 1 ≤ t) (hζn : ζ * n < k) (hkn : (k : ℝ) < (1 / (t + 1) - ζ) * n)
    (hA : ∀ a ∈ A, a.card = k) (hAI : IsTIntersecting t A)
    (hcard : (1 - ε) * ((n - t).choose (k - t) : ℝ) ≤ A.card)
    (ht2 : (t : ℝ) ^ 2 ≤ k * ε) (hε0 : 0 < ε) (hεζ : ε ≤ ζ / 2) (hε1 : ε ≤ 1 / 2)
    (htails : ∀ p : ℝ, p = (1 + ε) * k / n → 0 < p → p ≤ 1 / 2 → k < n →
      1 - ε ≤ ∑ m ∈ (range (n + 1)).filter (k ≤ ·), binomW n p m ∧
      1 / 2 ≤ ∑ m ∈ (range (n - 1 + 1)).filter (k ≤ ·), binomW (n - 1) p m) :
    ∃ T : Finset (Fin n), T.card = t ∧
      ((A.filter fun a => ¬ T ⊆ a).card : ℝ) ≤ t * (4 * n.choose k * (cs * ((t + 3) * ε))) := by
  have ht0 : (0 : ℝ) ≤ t := t.cast_nonneg
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hk0' : (0 : ℝ) ≤ k := k.cast_nonneg
  have htk : t ≤ k := by
    have : (t : ℝ) ≤ k := by nlinarith
    exact_mod_cast this
  have hk : 0 < k := by omega
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hn : (0 : ℝ) < n := by
    by_contra h
    have : (n : ℝ) = 0 := le_antisymm (not_lt.mp h) hn0
    rw [this] at hkn; linarith
  have hr1 : 1 / ((t : ℝ) + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hkn' : k < n := by
    have : (k : ℝ) < n := by nlinarith
    exact_mod_cast this
  set p := (1 + ε) * k / n with hp
  have hkn_div : (k : ℝ) / n < 1 / (t + 1) - ζ := by rw [div_lt_iff₀ hn]; linarith
  have hζp : ζ ≤ p := by
    have : ζ < k / n := by rw [lt_div_iff₀ hn]; linarith
    have : (k : ℝ) / n ≤ p := by
      rw [hp, mul_div_assoc]
      have : 0 ≤ (k : ℝ) / n := by positivity
      nlinarith
    linarith
  have hpb : p ≤ 1 / (t + 1) - ζ / 2 := by
    have e : p = (1 + ε) * ((k : ℝ) / n) := by rw [hp, mul_div_assoc]
    have h1 : (1 + ε) * ((k : ℝ) / n) ≤ (1 + ε) * (1 / (t + 1) - ζ) :=
      mul_le_mul_of_nonneg_left hkn_div.le (by linarith)
    have h2 : ε * (1 / (t + 1) - ζ) ≤ ε := by nlinarith
    rw [e]; nlinarith
  have hp0 : 0 < p := by linarith
  have hp12 : p ≤ 1 / 2 := by linarith
  have hp1 : p < 1 := by linarith
  obtain ⟨hmain, hproj⟩ := htails p hp hp0 hp12 hkn'
  -- Claim 3.1 and stability
  have hclaim := claim_3_1_of_tail htk hkn' hk hA hcard hε0 hε1 ht2 hp hp1 hmain
  obtain ⟨B, ⟨T, hT, rfl⟩, hdist⟩ := hstab p hζp hpb n (by omega) (upsetOf A)
    (isTIntersecting_upsetOf hAI) ((t + 3) * ε) (by linarith)
  refine ⟨T, hT, ?_⟩
  -- projection
  have hbound : ∀ i ∈ T, ((A.filter (fun a => i ∉ a)).card : ℝ) ≤
      4 * n.choose k * (cs * ((t + 3) * ε)) := by
    intro i hi
    have hc := card_le_of_tail (G := A.filter (fun a => i ∉ a)) (i := i) hp0 hp12
      (fun a ha => ⟨(mem_filter.mp ha).2, hA a (mem_filter.mp ha).1⟩) hkn' hproj
    have hmono := muP_mono hp0 hp1 (upWithin_subset_symmDiff (A := A) hi)
    have hnk : (0 : ℝ) ≤ 4 * n.choose k := by positivity
    calc _ ≤ _ := hc
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono.trans hdist) hnk
  calc ((A.filter fun a => ¬ T ⊆ a).card : ℝ)
      ≤ ((T.biUnion (fun i => A.filter (fun a => i ∉ a))).card : ℝ) := by
        exact_mod_cast card_le_card (filter_not_subset_subset_biUnion A T)
    _ ≤ ∑ i ∈ T, ((A.filter (fun a => i ∉ a)).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _i ∈ T, 4 * n.choose k * (cs * ((t + 3) * ε)) := sum_le_sum hbound
    _ = t * (4 * n.choose k * (cs * ((t + 3) * ε))) := by rw [sum_const, hT, nsmul_eq_mul]

/-- The small-`ε` case of Corollary 1.7 with Chebyshev tails (`k ε³ ≥ 16 + t²`). -/
theorem small_case {t n k : ℕ} {A : Finset (Finset (Fin n))} {ε ζ cs : ℝ}
    (hstab : ∀ p : ℝ, ζ ≤ p → p ≤ 1 / (t + 1) - ζ / 2 → ∀ (n : ℕ), t ≤ n →
      ∀ F : Finset (Finset (Fin n)), IsTIntersecting t F →
        ∀ ε : ℝ, p ^ t - ε ≤ muP p F →
          ∃ B : Finset (Finset (Fin n)), IsUmvirate t B ∧ muP p (symmDiff F B) ≤ cs * ε)
    (ht : 1 ≤ t) (hζn : ζ * n < k) (hkn : (k : ℝ) < (1 / (t + 1) - ζ) * n)
    (hA : ∀ a ∈ A, a.card = k) (hAI : IsTIntersecting t A)
    (hcard : (1 - ε) * ((n - t).choose (k - t) : ℝ) ≤ A.card)
    (hk0 : 16 + (t : ℝ) ^ 2 ≤ k * ε ^ 3) (hε0 : 0 < ε) (hεζ : ε ≤ ζ / 2) (hε1 : ε ≤ 1 / 2) :
    ∃ T : Finset (Fin n), T.card = t ∧
      ((A.filter fun a => ¬ T ⊆ a).card : ℝ) ≤ t * (4 * n.choose k * (cs * ((t + 3) * ε))) := by
  have ⟨e3, e2⟩ := eps_cube_le hε0.le (by linarith)
  have hk0' : (0 : ℝ) ≤ k := k.cast_nonneg
  have hkε : k * ε ^ 3 ≤ k * ε := mul_le_mul_of_nonneg_left (e3.trans e2) hk0'
  have hk16 : 16 ≤ (k : ℝ) * ε ^ 3 := by nlinarith [sq_nonneg (t : ℝ)]
  refine small_case_of_tails hstab ht hζn hkn hA hAI hcard (by linarith) hε0 hεζ hε1 ?_
  intro p hp hp0 hp12 hkn'
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hkn')
  have hnp := np_eq hn hp
  have hp1 : p ≤ 1 := by linarith
  have hk3 : 2 ≤ (k : ℝ) * ε ^ 3 := by linarith
  have hkpos : (0 : ℝ) < k := by nlinarith
  refine ⟨?_, ?_⟩
  · have htail := upperTail_ge (w := n) (k := k) (D := ε * k) hp0.le hp1 (by positivity)
      (by rw [hnp]; linarith)
    have htail' := tail_main_arith hn hε0 hε1 hk3 hp hp0.le
    linarith
  · obtain ⟨hD, hkD, hhalf⟩ := tail_proj_arith (n := n) (by omega) hε0 hε1 hk16 hp hp0.le hp1
    have htail := upperTail_ge (w := n - 1) (k := k) hp0.le hp1 hD hkD
    linarith

/-- `log 2 > 1/2`, and hence `log (1/ε) ≥ log 2 > 1/2` for `0 < ε ≤ 1/2`. -/
theorem half_lt_log_inv {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    Real.log 2 ≤ Real.log (1 / ε) ∧ 1 / 2 < Real.log 2 := by
  refine ⟨Real.log_le_log (by norm_num) ?_, ?_⟩
  · rw [le_div_iff₀ hε0]; linarith
  · have := Real.log_two_gt_d9; norm_num at this ⊢; linarith

/-- The small-`ε` case of Corollary 1.7 with Chernoff tails
(`k ε² ≥ (16 + 2t²) log(1/ε)`). -/
theorem small_case_chernoff {t n k : ℕ} {A : Finset (Finset (Fin n))} {ε ζ cs : ℝ}
    (hstab : ∀ p : ℝ, ζ ≤ p → p ≤ 1 / (t + 1) - ζ / 2 → ∀ (n : ℕ), t ≤ n →
      ∀ F : Finset (Finset (Fin n)), IsTIntersecting t F →
        ∀ ε : ℝ, p ^ t - ε ≤ muP p F →
          ∃ B : Finset (Finset (Fin n)), IsUmvirate t B ∧ muP p (symmDiff F B) ≤ cs * ε)
    (ht : 1 ≤ t) (hζn : ζ * n < k) (hkn : (k : ℝ) < (1 / (t + 1) - ζ) * n)
    (hA : ∀ a ∈ A, a.card = k) (hAI : IsTIntersecting t A)
    (hcard : (1 - ε) * ((n - t).choose (k - t) : ℝ) ≤ A.card)
    (hk0 : (16 + 2 * (t : ℝ) ^ 2) * Real.log (1 / ε) ≤ k * ε ^ 2) (hε0 : 0 < ε)
    (hεζ : ε ≤ ζ / 2) (hε1 : ε ≤ 1 / 2) :
    ∃ T : Finset (Fin n), T.card = t ∧
      ((A.filter fun a => ¬ T ⊆ a).card : ℝ) ≤ t * (4 * n.choose k * (cs * ((t + 3) * ε))) := by
  obtain ⟨hl2, hl2'⟩ := half_lt_log_inv hε0 hε1
  have ht0 : (0 : ℝ) ≤ (t : ℝ) ^ 2 := by positivity
  have hk0' : (0 : ℝ) ≤ k := k.cast_nonneg
  have hL : 0 < Real.log (1 / ε) := by linarith
  have hkε : k * ε ^ 2 ≤ k * ε := by
    refine mul_le_mul_of_nonneg_left ?_ hk0'
    nlinarith
  have hA1 : (t : ℝ) ^ 2 ≤ 2 * (t : ℝ) ^ 2 * Real.log (1 / ε) := by nlinarith
  have hA2 : 16 * Real.log (1 / ε) ≤ (16 + 2 * (t : ℝ) ^ 2) * Real.log (1 / ε) := by nlinarith
  have ht2 : (t : ℝ) ^ 2 ≤ k * ε := by nlinarith
  have hlog3 : 3 * Real.log (1 / ε) ≤ k * ε ^ 2 := by linarith
  have hlog2 : 16 * Real.log 2 ≤ k * ε ^ 2 := by linarith
  have hεk : 2 ≤ ε * k := by nlinarith
  refine small_case_of_tails hstab ht hζn hkn hA hAI hcard ht2 hε0 hεζ hε1 ?_
  intro p hp hp0 hp12 hkn'
  have hn1 : 1 ≤ n := by omega
  have hn : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnp := np_eq hn hp
  have hp1 : p ≤ 1 := by linarith
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hεk; simp at hεk; linarith
    · exact h
  refine ⟨?_, ?_⟩
  · have hkμ : (k : ℝ) ≤ n * p := by rw [hnp]; nlinarith
    have htail := upperTail_ge_chernoff hp0.le hp1 hkμ
    have h := chernoff_main_arith hk hε0 hε1 hlog3 hnp
    linarith
  · have hcast : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn1]; simp
    have hμ : ((n - 1 : ℕ) : ℝ) * p = (1 + ε) * k - p := by rw [hcast, sub_mul, hnp]; ring
    obtain ⟨hkμ, h⟩ := chernoff_proj_arith hk hε0 hε1 hp0 hp12 hεk hlog2 hμ
    have htail := upperTail_ge_chernoff (w := n - 1) hp0.le hp1 hkμ
    linarith

/-! ## The Chernoff-rate corollary -/

/-- The Chebyshev-rate hypothesis implies the Chernoff-rate one with the same constant:
`k₀ ≤ k ε³` and `ε > 0` give `k₀ log(1/ε) ≤ k ε²` (as `log(1/ε) ≤ 1/ε`). -/
theorem log_hyp_of_cube_hyp {k₀ k ε : ℝ} (hk₀ : 0 ≤ k₀) (hε : 0 < ε) (h : k₀ ≤ k * ε ^ 3) :
    k₀ * Real.log (1 / ε) ≤ k * ε ^ 2 := by
  have hl : Real.log (1 / ε) ≤ 1 / ε := by
    have := Real.log_le_sub_one_of_pos (one_div_pos.mpr hε); linarith
  have h1 : k₀ * Real.log (1 / ε) ≤ k₀ * (1 / ε) := mul_le_mul_of_nonneg_left hl hk₀
  have h2 : k₀ * (1 / ε) ≤ k * ε ^ 2 := by
    rw [mul_one_div, div_le_iff₀ hε]; nlinarith
  linarith

/-- The Chernoff-rate hypothesis is strictly weaker than the Chebyshev-rate one, for every
pair of constants: given `k₀ > 0` and `k₀' ≥ 0` there are `k` and `0 < ε ≤ 1/2` with
`k₀' log(1/ε) ≤ k ε²` but `k ε³ < k₀`. (Take `ε = 1/N²` and `k = ⌈k₀' log(1/ε)/ε²⌉`.) -/
theorem log_hyp_not_cube_hyp {k₀ k₀' : ℝ} (hk₀ : 0 < k₀) (hk₀' : 0 ≤ k₀') :
    ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧ ε ≤ 1 / 2 ∧ k₀' * Real.log (1 / ε) ≤ k * ε ^ 2 ∧
      (k : ℝ) * ε ^ 3 < k₀ := by
  set N : ℕ := ⌈(2 * k₀' + 1) / k₀⌉₊ + 2 with hN
  set x : ℝ := (N : ℝ) with hx
  have hx2 : 2 ≤ x := by rw [hx, hN]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈(2 * k₀' + 1) / k₀⌉₊]
  have hxk : (2 * k₀' + 1) / k₀ < x := by
    rw [hx, hN]; push_cast; linarith [Nat.le_ceil ((2 * k₀' + 1) / k₀)]
  have hx0 : 0 < x := by linarith
  set ε : ℝ := 1 / x ^ 2 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 2 := by
    rw [hε, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hL : Real.log (1 / ε) ≤ 2 * x := by
    have e : 1 / ε = x ^ 2 := by rw [hε]; field_simp
    rw [e, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hx0
    push_cast; linarith
  have hL0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  set X : ℝ := k₀' * Real.log (1 / ε) / ε ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  refine ⟨⌈X⌉₊, ε, hε0, hε1, ?_, ?_⟩
  · have := Nat.le_ceil X
    rw [hX, div_le_iff₀ (by positivity)] at this
    exact this
  · have hk := Nat.ceil_lt_add_one hX0
    have h1 : (⌈X⌉₊ : ℝ) * ε ^ 3 < (X + 1) * ε ^ 3 :=
      mul_lt_mul_of_pos_right hk (by positivity)
    have e : (X + 1) * ε ^ 3 = k₀' * (ε * Real.log (1 / ε)) + ε ^ 3 := by
      rw [hX]; field_simp
    have h2 : ε * Real.log (1 / ε) ≤ 2 / x := by
      have : ε * Real.log (1 / ε) ≤ ε * (2 * x) := mul_le_mul_of_nonneg_left hL hε0.le
      have e2 : ε * (2 * x) = 2 / x := by rw [hε]; field_simp
      linarith
    have h3 : ε ^ 3 ≤ 1 / x := by
      have hε3 : ε ^ 3 ≤ ε := by
        have := (eps_cube_le hε0.le (by linarith)); linarith [this.1, this.2]
      have : ε ≤ 1 / x := by
        rw [hε, div_le_div_iff₀ (by positivity) hx0]; nlinarith
      linarith
    have h4 : k₀' * (ε * Real.log (1 / ε)) + ε ^ 3 ≤ (2 * k₀' + 1) / x := by
      have := mul_le_mul_of_nonneg_left h2 hk₀'
      have e3 : (2 * k₀' + 1) / x = k₀' * (2 / x) + 1 / x := by ring
      linarith
    have h5 : (2 * k₀' + 1) / x < k₀ := by
      rw [div_lt_iff₀ hx0]; rw [div_lt_iff₀ hk₀] at hxk; linarith
    linarith

/-- **Corollary 1.7** (Friedgut 2008) at the paper's rate: the hypothesis on `k` and `ε` is
`k ε² ≥ k₀ log(1/ε)` (with `ε > 0`), as in the paper's "`k ε² ≫ log(1/ε)`".

Let `t ≥ 1` and `ζ > 0`. There are constants `c > 0` and `k₀ > 0`, depending only on `t` and
`ζ` (explicitly `k₀ = 16 + 2t²` and `c = 8t(t+3)c_s + 2/min(ζ/2,1/2)` with `c_s` the uniform
stability constant), such that for all `n, k` with `ζ n < k < (1/(t+1) - ζ) n`, every
`t`-intersecting family `A` of `k`-subsets of `[n]` and every `ε > 0` with
`|A| ≥ (1 - ε) C(n-t, k-t)` and `k₀ log(1/ε) ≤ k ε²`, some `t`-set `T` is missed by fewer than
`c ε C(n,k)` members of `A`.

The binomial tails are bounded by the Chernoff bound `binom_lowerTail_chernoff`
(`small_case_chernoff`). The hypothesis is implied by the Chebyshev-rate one `k₀ ≤ k ε³`
(`log_hyp_of_cube_hyp`), and is strictly weaker (`log_hyp_not_cube_hyp`); `corollary_1_7` is
derived from this theorem.

Non-vacuity: `corollary_1_7_chernoff_hypotheses_satisfiable`. -/
theorem corollary_1_7_chernoff {t : ℕ} (ht : 1 ≤ t) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ (n k : ℕ) (A : Finset (Finset (Fin n))) (ε : ℝ),
      ζ * n < k → (k : ℝ) < (1 / (t + 1) - ζ) * n → (∀ a ∈ A, a.card = k) →
      IsTIntersecting t A → (1 - ε) * ((n - t).choose (k - t) : ℝ) ≤ A.card →
      0 < ε → k₀ * Real.log (1 / ε) ≤ k * ε ^ 2 →
      ∃ T : Finset (Fin n), T.card = t ∧
        ((A.filter fun a => ¬ T ⊆ a).card : ℝ) < c * ε * n.choose k := by
  have ht0 : (0 : ℝ) ≤ t := t.cast_nonneg
  obtain ⟨cs, hcs, hstab⟩ := stability_uniform (a := ζ) (b := 1 / (t + 1) - ζ / 2) ht hζ
    (by linarith)
  set ε₁ := min (ζ / 2) (1 / 2) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (by linarith) (by norm_num)
  refine ⟨8 * t * (t + 3) * cs + 2 / ε₁, by positivity, 16 + 2 * (t : ℝ) ^ 2, by positivity, ?_⟩
  intro n k A ε hζn hkn hA hAI hcard hε0 hk0
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hkpos : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hζn
  have hkn' : (k : ℝ) < n := by
    have : 1 / ((t : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  have hkn'' : k < n := by exact_mod_cast hkn'
  have hnk : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn''.le
  by_cases hbig : ε₁ ≤ ε
  · -- large `ε`: trivial
    have htn : t < n := by
      have h1 : ((t : ℝ) + 1) * k < n := by
        have := hkn
        rw [sub_mul, one_div, ← div_eq_inv_mul] at this
        rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)] at this
        nlinarith [mul_nonneg hζ.le hn0]
      have hk1 : (1 : ℝ) ≤ k := by
        have : 0 < k := by exact_mod_cast hkpos
        exact_mod_cast this
      have : (t : ℝ) < n := by nlinarith
      exact_mod_cast this
    obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := t)
      (by simpa using htn.le)
    refine ⟨T, hT, ?_⟩
    have h1 : ((A.filter fun a => ¬ T ⊆ a).card : ℝ) ≤ n.choose k := by
      exact_mod_cast (card_filter_le _ _).trans (card_family_le hA)
    have h2 : 2 ≤ (8 * t * (t + 3) * cs + 2 / ε₁) * ε := by
      have : 2 ≤ 2 / ε₁ * ε := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hε₁0]; linarith
      have : 0 ≤ 8 * t * (t + 3) * cs * ε := by positivity
      nlinarith
    nlinarith
  · -- small `ε`
    have hεζ : ε ≤ ζ / 2 := le_trans (not_le.mp hbig).le (min_le_left _ _)
    have hε1 : ε ≤ 1 / 2 := le_trans (not_le.mp hbig).le (min_le_right _ _)
    obtain ⟨T, hT, hbound⟩ := small_case_chernoff hstab ht hζn hkn hA hAI hcard hk0 hε0 hεζ hε1
    refine ⟨T, hT, lt_of_le_of_lt hbound ?_⟩
    have hpos : 0 < 2 / ε₁ * ε * n.choose k := by positivity
    have hX : 0 ≤ t * (4 * n.choose k * (cs * ((t + 3) * ε))) := by positivity
    have e : (8 * t * (t + 3) * cs + 2 / ε₁) * ε * n.choose k =
        2 * (t * (4 * n.choose k * (cs * ((t + 3) * ε)))) + 2 / ε₁ * ε * n.choose k := by ring
    rw [e]; linarith

/-- **Corollary 1.7** (Friedgut 2008), with the relation between `ε` and `k` made explicit.

Let `t ≥ 1` and `ζ > 0`. There are constants `c > 0` and `k₀ > 0`, depending only on `t` and
`ζ`, such that: for all `n, k` with `ζ n < k < (1/(t+1) - ζ) n`, every `t`-intersecting
family `A` of `k`-subsets of `[n]` and every `ε` with
* `|A| ≥ (1 - ε) C(n-t, k-t)` and
* `k ε³ ≥ k₀`,
there is a `t`-set `T` such that the members of `A` not containing `T` number fewer than
`c ε C(n,k)`; i.e. `|A \ B| < c ε C(n,k)` for the principal family `B` defined by `T`.

**On the hypothesis `k ε³ ≥ k₀`.** The paper assumes "`k` sufficiently large, e.g.
`√k ≫ 1/ε`" and argues with `o(1)` as `k → ∞`; the corollary as displayed omits this. Some
such relation is needed by the proof (and we do not prove the statement without it: for
`ε < 1/C(n-t,k-t)` it would include the exact uniqueness case of the Frankl–Wilson `t`-EKR
theorem, which this proof does not use). The `k ε³` form is the Chebyshev rate; this theorem is
derived from `corollary_1_7_chernoff`, which proves the same conclusion at the paper's rate
`k ε² ≥ k₀ log(1/ε)` (with `ε > 0`), using `log_hyp_of_cube_hyp` (same `c`, same `k₀`).
Note `k₀ ≤ k ε³` forces `ε > 0`.

**Corrections to the paper's Section 3.**
* `ℓ = k + √(4 log(ε/k))` is a typo (the logarithm is of a number `< 1`); we take
  `p = (1+ε) k / n`, i.e. `ℓ = k + ε k`.
* `C(n-t,k-t) > (k/n)^t C(n,k)` is backwards; we use `C(n-t,k-t)/C(n,k) ≥ (1 - t²/k)(k/n)^t`
  (`choose_ratio_ge`).
* Theorem 1.6(3) is applied at the moving bias `p = ℓ/n`, so the constant must be uniform in
  `p`; this is `stability_uniform`, proved from `kindler_safra_cube_uniform`. The final step
  "the precise same calculation" is `card_le_of_tail` on the `t` codimension-one subcubes
  `x_i = 0`, `i ∈ T` (instead of the `2^t - 1` subcubes `C_y`).

The hypotheses can be met: see `principal_satisfies_hypotheses` and
`corollary_1_7_hypotheses_satisfiable`. -/
theorem corollary_1_7 {t : ℕ} (ht : 1 ≤ t) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ (n k : ℕ) (A : Finset (Finset (Fin n))) (ε : ℝ),
      ζ * n < k → (k : ℝ) < (1 / (t + 1) - ζ) * n → (∀ a ∈ A, a.card = k) →
      IsTIntersecting t A → (1 - ε) * ((n - t).choose (k - t) : ℝ) ≤ A.card →
      k₀ ≤ k * ε ^ 3 →
      ∃ T : Finset (Fin n), T.card = t ∧
        ((A.filter fun a => ¬ T ⊆ a).card : ℝ) < c * ε * n.choose k := by
  obtain ⟨c, hc, k₀, hk₀, h⟩ := corollary_1_7_chernoff ht hζ
  refine ⟨c, hc, k₀, hk₀, fun n k A ε hζn hkn hA hAI hcard hk0 => ?_⟩
  have hε0 : 0 < ε := by
    by_contra hε
    have h3 : ε ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) (not_lt.mp hε)
    have : (k : ℝ) * ε ^ 3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos k.cast_nonneg h3
    linarith
  exact h n k A ε hζn hkn hA hAI hcard hε0 (log_hyp_of_cube_hyp hk₀.le hε0 hk0)

/-! ## Non-vacuity -/

/-- The principal family of `k`-sets containing `T`. -/
def principal (T : Finset (Fin n)) (k : ℕ) : Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard k).filter (fun a => T ⊆ a)

/-- The principal family meets every hypothesis of `corollary_1_7` (other than the ranges of
`n, k, ε`): it is `k`-uniform, `t`-intersecting, and has at least `C(n-t,k-t)` members. -/
theorem principal_satisfies_hypotheses {k t : ℕ} {T : Finset (Fin n)} (hT : T.card = t)
    (htk : t ≤ k) :
    (∀ a ∈ principal T k, a.card = k) ∧ IsTIntersecting t (principal T k) ∧
      (n - t).choose (k - t) ≤ (principal T k).card := by
  refine ⟨fun a ha => (mem_powersetCard.mp (mem_filter.mp ha).1).2, ?_, ?_⟩
  · intro a ha b hb
    rw [← hT]
    exact card_le_card (subset_inter (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  · have h := card_above_ge (W := univ) (G := {T}) (m := k) (mem_singleton_self T)
      (subset_univ T) hT htk
    simp only [card_univ, Fintype.card_fin] at h
    refine h.trans (card_le_card fun x hx => ?_)
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx1).1, hx2⟩

/-- The hypotheses of `corollary_1_7` are jointly satisfiable, for every `ζ < 1/(2(t+1))`,
every `k₀` and every `ε > 0`, by a (nonempty) principal family. -/
theorem corollary_1_7_hypotheses_satisfiable {t : ℕ} {ζ : ℝ}
    (hζt : ζ < 1 / (2 * (t + 1))) (k₀ ε : ℝ) (hε : 0 < ε) :
    ∃ (n k : ℕ) (A : Finset (Finset (Fin n))), ζ * n < k ∧ (k : ℝ) < (1 / (t + 1) - ζ) * n ∧
      (∀ a ∈ A, a.card = k) ∧ IsTIntersecting t A ∧
      (1 - ε) * ((n - t).choose (k - t) : ℝ) ≤ A.card ∧ k₀ ≤ k * ε ^ 3 ∧ A.Nonempty := by
  set k := ⌈k₀ / ε ^ 3⌉₊ + t + 1 with hk
  set n := 2 * (t + 1) * k with hn
  have htk : t ≤ k := by omega
  have hkn : k ≤ n := by rw [hn]; nlinarith
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := t)
    (by simpa using htk.trans hkn)
  obtain ⟨h1, h2, h3⟩ := principal_satisfies_hypotheses hT htk
  have ht0 : (0 : ℝ) ≤ t := t.cast_nonneg
  have hkr : (0 : ℝ) < k := by rw [hk]; positivity
  have hnr : (n : ℝ) = 2 * (t + 1) * k := by rw [hn]; push_cast; ring
  have hζ2 : ζ * (2 * (t + 1)) < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hζt; linarith
  refine ⟨n, k, principal T k, ?_, ?_, h1, h2, ?_, ?_, ?_⟩
  · rw [hnr]; nlinarith
  · rw [hnr]
    have e : (1 / ((t : ℝ) + 1) - ζ) * (2 * (t + 1) * k) = 2 * k - ζ * (2 * (t + 1)) * k := by
      field_simp
    rw [e]; nlinarith
  · have : (n - t).choose (k - t) ≤ (principal T k).card := h3
    have hc : (((n - t).choose (k - t) : ℕ) : ℝ) ≤ (principal T k).card := by exact_mod_cast this
    have : 0 ≤ ((n - t).choose (k - t) : ℝ) := by positivity
    nlinarith
  · have hceil : k₀ / ε ^ 3 ≤ k := by
      rw [hk]; push_cast
      have := Nat.le_ceil (k₀ / ε ^ 3)
      linarith
    rw [div_le_iff₀ (by positivity)] at hceil
    linarith
  · have : 0 < (principal T k).card := lt_of_lt_of_le (Nat.choose_pos (by omega)) h3
    exact card_pos.mp this

/-- The hypotheses of `corollary_1_7_chernoff` are jointly satisfiable, for every
`ζ < 1/(2(t+1))`, every `k₀ ≥ 0` and every `ε > 0`, by a (nonempty) principal family. -/
theorem corollary_1_7_chernoff_hypotheses_satisfiable {t : ℕ} {ζ : ℝ}
    (hζt : ζ < 1 / (2 * (t + 1))) {k₀ : ℝ} (hk₀ : 0 ≤ k₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n k : ℕ) (A : Finset (Finset (Fin n))), ζ * n < k ∧ (k : ℝ) < (1 / (t + 1) - ζ) * n ∧
      (∀ a ∈ A, a.card = k) ∧ IsTIntersecting t A ∧
      (1 - ε) * ((n - t).choose (k - t) : ℝ) ≤ A.card ∧
      k₀ * Real.log (1 / ε) ≤ k * ε ^ 2 ∧ A.Nonempty := by
  obtain ⟨n, k, A, h1, h2, h3, h4, h5, h6, h7⟩ :=
    corollary_1_7_hypotheses_satisfiable hζt k₀ ε hε
  exact ⟨n, k, A, h1, h2, h3, h4, h5, log_hyp_of_cube_hyp hk₀ hε h6, h7⟩

end

end Boolean.Friedgut
