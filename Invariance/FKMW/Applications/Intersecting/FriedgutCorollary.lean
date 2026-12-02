import Boolean.Friedgut.UniformFamilies
import Invariance.FKMW.Applications.Defs

/-!
# Friedgut's stability corollary in the slice convention

Consequences of Corollary 1.7 of Friedgut, *On the measure of intersecting families, uniqueness
and stability* (`Boolean.Friedgut.corollary_1_7`), stated in the convention of `tEKR_Friedgut`
(Theorem 9.2 of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*).

`tEKR_Friedgut` asks for a bound `|F △ star(S)| / C(n,k) ≤ C ε` for *every* deficit `ε`, which is
beyond `Boolean.Friedgut.corollary_1_7`: that corollary needs `k ε³ ≥ k₀`. Here we transport the
corollary to the slice convention of this component (`IsUniform`, `IsTIntersecting`, `tStar`,
deficit `|F| = C(n-t,k-t) - ε C(n,k)`, symmetric difference instead of `F \ star`):

* `tEKR_Friedgut_additive`: for every `ε`, `|F △ star(S)| / C(n,k) ≤ C (max ε 0 + k^{-1/3})`;
* `tEKR_Friedgut_large`: the conclusion of `tEKR_Friedgut` under the extra hypothesis
  `k₀ ≤ k ε³`.

The Chernoff-rate corollary `Boolean.Friedgut.corollary_1_7_chernoff` (hypothesis
`k₀ log(1/ε) ≤ k ε²` instead of `k₀ ≤ k ε³`, translated by `friedgut_core_chernoff`) gives the
sharper variants

* `tEKR_Friedgut_additive_log`: for every `ε`,
  `|F △ star(S)| / C(n,k) ≤ C (max ε 0 + √((1 + log k)/k))`;
* `tEKR_Friedgut_large_log`: the conclusion of `tEKR_Friedgut` under the extra hypotheses
  `0 < ε`, `k₀ log(1/ε) ≤ k ε²`.

The Chernoff-rate floor is never worse than the `k^{-1/3}` floor: `√((1 + log k)/k) ≤ 2 k^{-1/3}`
(`sqrt_floor_le_rpow`).

All constants depend only on `t, λ, ζ` and are quantified before `n, k, F, ε`.
-/

open Finset

namespace Invariance.FKMW

section

namespace Applications

noncomputable section

section FriedgutCorollary

variable {n : ℕ}

theorem mem_tStar_iff {k : ℕ} {S a : Finset (Fin n)} : a ∈ tStar k S ↔ a.card = k ∧ S ⊆ a := by
  simp [tStar, mem_filter, mem_powersetCard]

/-- `|star_k(S)| ≤ C(n-t,k-t)` for `|S| = t` (via `a ↦ a \ S`). -/
theorem card_tStar_le {k t : ℕ} {S : Finset (Fin n)} (hS : S.card = t) :
    (tStar k S).card ≤ (n - t).choose (k - t) := by
  have h : (tStar k S).card ≤ ((univ \ S).powersetCard (k - t)).card := by
    refine card_le_card_of_injOn (fun a => a \ S) ?_ ?_
    · intro a ha
      rw [mem_coe, mem_tStar_iff] at ha
      simp only [mem_coe, mem_powersetCard]
      refine ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩
      rw [card_sdiff_of_subset ha.2, ha.1, hS]
    · intro a ha b hb hab
      rw [mem_coe, mem_tStar_iff] at ha hb
      have := congrArg (· ∪ S) hab
      simpa [sdiff_union_of_subset ha.2, sdiff_union_of_subset hb.2] using this
  rwa [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    hS] at h

theorem card_le_choose_of_isUniform {k : ℕ} {F : Finset (Finset (Fin n))} (hF : IsUniform k F) :
    F.card ≤ n.choose k := by
  have : F ⊆ (univ : Finset (Fin n)).powersetCard k :=
    fun a ha => mem_powersetCard.mpr ⟨subset_univ _, hF a ha⟩
  simpa using card_le_card this

theorem filter_not_subset_eq_sdiff_tStar {k : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsUniform k F) (T : Finset (Fin n)) :
    F.filter (fun a => ¬ T ⊆ a) = F \ tStar k T := by
  ext a
  simp only [mem_filter, mem_sdiff, mem_tStar_iff]
  constructor
  · rintro ⟨ha, h⟩; exact ⟨ha, fun h' => h h'.2⟩
  · rintro ⟨ha, h⟩; exact ⟨ha, fun h' => h ⟨hF a ha, h'⟩⟩

/-- `|F △ B| = 2|F \ B| + |B| - |F| ≤ 2|F \ B| + C(n-t,k-t) - |F|` for `B = star_k(S)`. -/
theorem card_symmDiff_tStar_le {k t : ℕ} (F : Finset (Finset (Fin n))) {S : Finset (Fin n)}
    (hS : S.card = t) :
    ((symmDiff F (tStar k S)).card : ℝ) ≤
      2 * (F \ tStar k S).card + (n - t).choose (k - t) - F.card := by
  have h1 := card_sdiff_add_card_inter F (tStar k S)
  have h2 := card_sdiff_add_card_inter (tStar k S) F
  have h3 : (symmDiff F (tStar k S)).card ≤ (F \ tStar k S).card + (tStar k S \ F).card := by
    rw [symmDiff_def, sup_eq_union]; exact card_union_le _ _
  have h4 := card_tStar_le (k := k) hS
  rw [inter_comm] at h2
  have h1' : ((F \ tStar k S).card : ℝ) + (F ∩ tStar k S).card = F.card := by exact_mod_cast h1
  have h2' : ((tStar k S \ F).card : ℝ) + (F ∩ tStar k S).card = (tStar k S).card := by
    exact_mod_cast h2
  have h3' : ((symmDiff F (tStar k S)).card : ℝ) ≤
      (F \ tStar k S).card + (tStar k S \ F).card := by exact_mod_cast h3
  have h4' : ((tStar k S).card : ℝ) ≤ (n - t).choose (k - t) := by exact_mod_cast h4
  linarith

theorem card_symmDiff_tStar_le_two {k : ℕ} {F : Finset (Finset (Fin n))} (hF : IsUniform k F)
    (S : Finset (Fin n)) : ((symmDiff F (tStar k S)).card : ℝ) ≤ 2 * n.choose k := by
  have h3 : (symmDiff F (tStar k S)).card ≤ F.card + (tStar k S).card := by
    rw [symmDiff_def, sup_eq_union]
    exact (card_union_le _ _).trans (add_le_add (card_le_card sdiff_subset)
      (card_le_card sdiff_subset))
  have h4 : (tStar k S).card ≤ n.choose k := by
    have := card_le_card (filter_subset (fun A => S ⊆ A) ((univ : Finset (Fin n)).powersetCard k))
    simpa [tStar] using this
  have h5 := card_le_choose_of_isUniform hF
  have : (symmDiff F (tStar k S)).card ≤ 2 * n.choose k := by omega
  exact_mod_cast this

/-- `C(n,k) ≤ (2/λ^t) C(n-t,k-t)` when `2t² ≤ k ≤ n` and `λ n < k`
(from `Boolean.Friedgut.choose_ratio_ge`). -/
theorem choose_le_ratio {n k t : ℕ} {lam : ℝ} (hlam : 0 < lam) (hk : 2 * t ^ 2 ≤ k)
    (ht : 1 ≤ t) (hkn : k ≤ n) (hlk : lam * n < k) :
    (n.choose k : ℝ) ≤ 2 / lam ^ t * ((n - t).choose (k - t) : ℝ) := by
  have htk : t ≤ k := by nlinarith
  have hk0 : 0 < k := by omega
  have h := Boolean.Friedgut.choose_ratio_ge htk hkn hk0
  have hN : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hnR : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hk0 hkn)
  have h1 : (1 : ℝ) / 2 ≤ 1 - (t : ℝ) ^ 2 / k := by
    have : (t : ℝ) ^ 2 / k ≤ 1 / 2 := by
      rw [div_le_iff₀ hkR]
      have : ((2 * t ^ 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
      push_cast at this; linarith
    linarith
  have h2 : lam ^ t ≤ ((k : ℝ) / n) ^ t :=
    pow_le_pow_left₀ hlam.le (by rw [le_div_iff₀ hnR]; linarith) t
  have h3 : 1 / 2 * lam ^ t ≤ ((n - t).choose (k - t) : ℝ) / n.choose k :=
    le_trans (mul_le_mul h1 h2 (by positivity) (by linarith)) h
  rw [le_div_iff₀ hN] at h3
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- `Boolean.Friedgut.corollary_1_7` in the slice convention (`IsUniform`, `IsTIntersecting`,
`tStar`), with the density window `λ n < k`. -/
theorem friedgut_core {t : ℕ} (ht : 1 ≤ t) {lam ζ : ℝ} (hlam : 0 < lam) (hζ : 0 < ζ) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ {n k : ℕ} (F : Finset (Finset (Fin n))) (η : ℝ),
      lam * n < k → (k : ℝ) < (1 / (t + 1) - ζ) * n → IsUniform k F → IsTIntersecting t F →
      (1 - η) * ((n - t).choose (k - t) : ℝ) ≤ F.card → k₀ ≤ k * η ^ 3 →
      ∃ S : Finset (Fin n), S.card = t ∧
        ((F \ tStar k S).card : ℝ) < c * η * n.choose k := by
  obtain ⟨c, hc, k₀, hk₀, h⟩ := Boolean.Friedgut.corollary_1_7 ht (lt_min hlam hζ)
  refine ⟨c, hc, k₀, hk₀, fun {n k} F η h1 h2 hF hI hcard hk => ?_⟩
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hmin1 := min_le_left lam ζ
  have hmin2 := min_le_right lam ζ
  obtain ⟨T, hT, hlt⟩ := h n k F η (by nlinarith) (by nlinarith) hF hI hcard hk
  exact ⟨T, hT, by rwa [← filter_not_subset_eq_sdiff_tStar hF]⟩

private theorem one_le_rpow_mul_rpow_neg {K k : ℝ} (hk : 0 < k) (hkK : k ≤ K) :
    1 ≤ K ^ (1 / 3 : ℝ) * k ^ (-(1 / 3 : ℝ)) := by
  rw [Real.rpow_neg hk.le, ← div_eq_mul_inv, ← Real.div_rpow (hk.le.trans hkK) hk.le]
  exact Real.one_le_rpow (by rw [one_le_div hk]; exact hkK) (by norm_num)

private theorem cube_rpow_third {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private theorem rpow_neg_third_le {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) (h : 1 ≤ k * ε ^ 3) :
    k ^ (-(1 / 3 : ℝ)) ≤ ε := by
  have hx : 0 < k ^ (1 / 3 : ℝ) := by positivity
  have hx3 := cube_rpow_third hk.le
  rw [Real.rpow_neg hk.le, inv_eq_one_div, div_le_iff₀ hx]
  by_contra hlt
  rw [not_le] at hlt
  have := pow_lt_one₀ (by positivity) hlt (n := 3) (by norm_num)
  rw [mul_pow, hx3] at this
  linarith

private theorem arith_small {A δ m r R : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hm : 0 ≤ m) (hr : 0 ≤ r)
    (hR : R ≤ 2) (h1 : 1 ≤ δ * r) : R ≤ (A + 2 * δ) * (m + r) := by
  nlinarith [mul_nonneg hA hm, mul_nonneg hA hr, mul_nonneg hδ hm]

private theorem arith_main {c α β δ m r η ε R : ℝ} (hc : 0 ≤ c) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hδ : 0 ≤ δ) (hm : 0 ≤ m) (hr : 0 ≤ r) (hR : R ≤ 2 * c * η + ε) (hη : η ≤ α * m + β * r)
    (hεm : ε ≤ m) : R ≤ (2 * c * α + 1 + 2 * c * β + δ) * (m + r) := by
  have h := mul_le_mul_of_nonneg_left hη (by positivity : (0 : ℝ) ≤ 2 * c)
  nlinarith [mul_nonneg (mul_nonneg hc hα) hr, mul_nonneg (mul_nonneg hc hβ) hm,
    mul_nonneg hδ hm, mul_nonneg hδ hr]

/-- **Friedgut stability, additive form.** For every deficit `ε` (no smallness hypothesis, and
`ε < 0` allowed): `|F △ star(S)| / C(n,k) ≤ C (max ε 0 + k^{-1/3})`. -/
theorem tEKR_Friedgut_additive :
    ∀ t : ℕ, 1 ≤ t → ∀ lam ζ : ℝ, 0 < lam → 0 < ζ →
      ∃ C : ℝ, 0 < C ∧ ∀ {n k : ℕ}, t ≤ k → lam * n < k → (k : ℝ) < (1 / (t + 1) - ζ) * n →
        ∀ F : Finset (Finset (Fin n)), IsUniform k F → IsTIntersecting t F →
        ∀ ε : ℝ, (F.card : ℝ) = (Nat.choose (n - t) (k - t) : ℝ) - ε * (Nat.choose n k : ℝ) →
        ∃ S : Finset (Fin n), S.card = t ∧
          ((symmDiff F (tStar k S)).card : ℝ) / (Nat.choose n k : ℝ) ≤
            C * (max ε 0 + (k : ℝ) ^ (-(1 / 3 : ℝ))) := by
  intro t ht lam ζ hlam hζ
  obtain ⟨c, hc, k₀, hk₀, hcore⟩ := friedgut_core ht hlam hζ
  have hK0 : (0 : ℝ) ≤ 2 * (t : ℝ) ^ 2 := by positivity
  refine ⟨2 * c * (2 / lam ^ t) + 1 + 2 * c * k₀ ^ (1 / 3 : ℝ) + 2 * (2 * (t : ℝ) ^ 2) ^ (1 / 3 : ℝ),
    by positivity, ?_⟩
  intro n k htk hlk hkn F hF hI ε hε
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have ht0 : (0 : ℝ) ≤ t := t.cast_nonneg
  have hkpos : (0 : ℝ) < k := by nlinarith
  have hkn' : k ≤ n := by
    have h1 : 1 / ((t : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have : (k : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hN : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn'
  have hM : (0 : ℝ) < (n - t).choose (k - t) := by exact_mod_cast Nat.choose_pos (by omega)
  have hm : (0 : ℝ) ≤ max ε 0 := le_max_right _ _
  have hr : (0 : ℝ) ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
  have hA : (0 : ℝ) ≤ 2 * c * (2 / lam ^ t) + 1 + 2 * c * k₀ ^ (1 / 3 : ℝ) := by positivity
  rcases lt_or_ge (k : ℝ) (2 * (t : ℝ) ^ 2) with hsmall | hlarge
  · -- small `k`: the trivial bound `|F △ B| ≤ 2 C(n,k)`
    obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := t)
      (by simpa using htk.trans hkn')
    refine ⟨S, hS, ?_⟩
    have h2 : ((symmDiff F (tStar k S)).card : ℝ) / n.choose k ≤ 2 := by
      rw [div_le_iff₀ hN]; exact card_symmDiff_tStar_le_two hF S
    exact arith_small hA (by positivity) hm hr h2 (one_le_rpow_mul_rpow_neg hkpos hsmall.le)
  · -- main case: apply Corollary 1.7 with `η = max (ε C(n,k)/C(n-t,k-t)) (k₀/k)^{1/3}`
    set N : ℝ := (n.choose k : ℝ) with hNdef
    set M : ℝ := ((n - t).choose (k - t) : ℝ) with hMdef
    set a : ℝ := ε * N / M with ha
    set b : ℝ := (k₀ / k) ^ (1 / 3 : ℝ) with hb
    have hb0 : 0 ≤ b := by positivity
    have hb3 : b ^ 3 = k₀ / k := cube_rpow_third (by positivity)
    have haM : a * M = ε * N := by rw [ha]; field_simp
    have hcard : (1 - max a b) * M ≤ F.card := by
      have : a * M ≤ max a b * M := mul_le_mul_of_nonneg_right (le_max_left _ _) hM.le
      nlinarith
    have hk3 : k₀ ≤ k * max a b ^ 3 := by
      have : b ^ 3 ≤ max a b ^ 3 := pow_le_pow_left₀ hb0 (le_max_right _ _) 3
      have e : (k : ℝ) * (k₀ / k) = k₀ := by field_simp
      nlinarith
    obtain ⟨S, hS, hlt⟩ := hcore F (max a b) hlk hkn hF hI hcard hk3
    refine ⟨S, hS, ?_⟩
    have hsym := card_symmDiff_tStar_le (k := k) F hS
    have hR : ((symmDiff F (tStar k S)).card : ℝ) / N ≤ 2 * c * max a b + ε := by
      rw [div_le_iff₀ hN]; nlinarith
    have hk2 : 2 * t ^ 2 ≤ k := by
      have : ((2 * t ^ 2 : ℕ) : ℝ) ≤ k := by push_cast; exact hlarge
      exact_mod_cast this
    have hratio := choose_le_ratio hlam hk2 ht hkn' hlk
    have haX : a ≤ 2 / lam ^ t * max ε 0 := by
      rw [ha, div_le_iff₀ hM]
      have h1 : ε * N ≤ max ε 0 * N := mul_le_mul_of_nonneg_right (le_max_left _ _) hN.le
      have h2 : max ε 0 * N ≤ max ε 0 * (2 / lam ^ t * M) := mul_le_mul_of_nonneg_left hratio hm
      nlinarith
    have hbY : b = k₀ ^ (1 / 3 : ℝ) * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [hb, Real.rpow_neg hkpos.le, ← div_eq_mul_inv, Real.div_rpow hk₀.le hkpos.le]
    have hη : max a b ≤ 2 / lam ^ t * max ε 0 + k₀ ^ (1 / 3 : ℝ) * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
      have hX : 0 ≤ 2 / lam ^ t * max ε 0 := by positivity
      exact max_le (by linarith) (by rw [← hbY]; linarith)
    exact arith_main hc.le (by positivity) (by positivity) (by positivity) hm hr hR hη
      (le_max_left _ _)

/-- **Friedgut stability, large-`k` form.** `tEKR_Friedgut` under the additional hypothesis
`k₀ ≤ k ε³` (with `k₀` quantified together with `C`, before `n, k`). This is exactly the range
of `Boolean.Friedgut.corollary_1_7`. -/
theorem tEKR_Friedgut_large :
    ∀ t : ℕ, 1 ≤ t → ∀ lam ζ : ℝ, 0 < lam → 0 < ζ →
      ∃ C k₀ : ℝ, 0 < C ∧ 0 < k₀ ∧ ∀ {n k : ℕ}, t ≤ k → lam * n < k →
        (k : ℝ) < (1 / (t + 1) - ζ) * n →
        ∀ F : Finset (Finset (Fin n)), IsUniform k F → IsTIntersecting t F →
        ∀ ε : ℝ, (F.card : ℝ) = (Nat.choose (n - t) (k - t) : ℝ) - ε * (Nat.choose n k : ℝ) →
        k₀ ≤ k * ε ^ 3 →
        ∃ S : Finset (Fin n), S.card = t ∧
          ((symmDiff F (tStar k S)).card : ℝ) / (Nat.choose n k : ℝ) ≤ C * ε := by
  intro t ht lam ζ hlam hζ
  obtain ⟨C, hC, h⟩ := tEKR_Friedgut_additive t ht lam ζ hlam hζ
  refine ⟨2 * C, 1, by positivity, one_pos, fun {n k} htk hlk hkn F hF hI ε hε hk => ?_⟩
  obtain ⟨S, hS, hle⟩ := h htk hlk hkn F hF hI ε hε
  refine ⟨S, hS, hle.trans ?_⟩
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hkpos : (0 : ℝ) < k := by nlinarith
  have hε0 : 0 < ε := by
    by_contra h0
    rw [not_lt] at h0
    have : ε ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) h0
    nlinarith
  have hr := rpow_neg_third_le hkpos hε0 hk
  rw [max_eq_left hε0.le]
  nlinarith

/-! ## Chernoff-rate variants

`Boolean.Friedgut.corollary_1_7_chernoff` replaces `k₀ ≤ k ε³` by the weaker
`k₀ log(1/ε) ≤ k ε²`, which lowers the additive floor from `k^{-1/3}` to `√((1 + log k)/k)`
(`sqrt_floor_le_rpow`: the new floor is at most `2 k^{-1/3}`). -/

/-- The window `λ n < k < (1/(t+1) - ζ) n` lies inside the window
`min λ ζ · n < k < (1/(t+1) - min λ ζ) n` used by `Boolean.Friedgut`. -/
theorem friedgut_window {t n k : ℕ} {lam ζ : ℝ} (h1 : lam * n < k)
    (h2 : (k : ℝ) < (1 / (t + 1) - ζ) * n) :
    min lam ζ * n < k ∧ (k : ℝ) < (1 / (t + 1) - min lam ζ) * n := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hmin1 := min_le_left lam ζ
  have hmin2 := min_le_right lam ζ
  exact ⟨by nlinarith, by nlinarith⟩

/-- `Boolean.Friedgut.corollary_1_7_chernoff` in the slice convention, with the density window
`λ n < k`: the hypothesis `k₀ ≤ k η³` of `friedgut_core` becomes `k₀ log(1/η) ≤ k η²`, `η > 0`. -/
theorem friedgut_core_chernoff {t : ℕ} (ht : 1 ≤ t) {lam ζ : ℝ} (hlam : 0 < lam) (hζ : 0 < ζ) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ {n k : ℕ} (F : Finset (Finset (Fin n))) (η : ℝ),
      lam * n < k → (k : ℝ) < (1 / (t + 1) - ζ) * n → IsUniform k F → IsTIntersecting t F →
      (1 - η) * ((n - t).choose (k - t) : ℝ) ≤ F.card → 0 < η →
      k₀ * Real.log (1 / η) ≤ k * η ^ 2 →
      ∃ S : Finset (Fin n), S.card = t ∧
        ((F \ tStar k S).card : ℝ) < c * η * n.choose k := by
  obtain ⟨c, hc, k₀, hk₀, h⟩ := Boolean.Friedgut.corollary_1_7_chernoff ht (lt_min hlam hζ)
  refine ⟨c, hc, k₀, hk₀, fun {n k} F η h1 h2 hF hI hcard hη hk => ?_⟩
  obtain ⟨w1, w2⟩ := friedgut_window h1 h2
  obtain ⟨T, hT, hlt⟩ := h n k F η w1 w2 hF hI hcard hη hk
  exact ⟨T, hT, by rwa [← filter_not_subset_eq_sdiff_tStar hF]⟩

/-- With `|F| = M - ε N` and `ε N / M ≤ η`: `(1-η) M ≤ |F|`. -/
theorem deficit_card_ge {F : Finset (Finset (Fin n))} {M N ε η : ℝ} (hM : 0 < M)
    (hε : (F.card : ℝ) = M - ε * N) (hη : ε * N / M ≤ η) : (1 - η) * M ≤ F.card := by
  rw [div_le_iff₀ hM] at hη
  nlinarith

/-- From `|F \ star(S)| < c η C(n,k)` and the deficit `|F| = C(n-t,k-t) - ε C(n,k)`:
`|F △ star(S)| / C(n,k) ≤ 2 c η + ε`. -/
theorem symmDiff_div_le_of_sdiff_lt {k t : ℕ} {F : Finset (Finset (Fin n))}
    {S : Finset (Fin n)} (hS : S.card = t) {c η ε : ℝ} (hN : (0 : ℝ) < n.choose k)
    (hε : (F.card : ℝ) = ((n - t).choose (k - t) : ℝ) - ε * n.choose k)
    (hlt : ((F \ tStar k S).card : ℝ) < c * η * n.choose k) :
    ((symmDiff F (tStar k S)).card : ℝ) / n.choose k ≤ 2 * c * η + ε := by
  have hsym := card_symmDiff_tStar_le (k := k) F hS
  rw [div_le_iff₀ hN]
  nlinarith

/-- `ε C(n,k) / C(n-t,k-t) ≤ (2/λ^t) max ε 0` when `2t² ≤ k ≤ n` and `λ n < k`. -/
theorem deficit_ratio_le {k t : ℕ} {lam : ℝ} (ε : ℝ) (hlam : 0 < lam) (hk : 2 * t ^ 2 ≤ k)
    (ht : 1 ≤ t) (hkn : k ≤ n) (hlk : lam * n < k) :
    ε * n.choose k / ((n - t).choose (k - t) : ℝ) ≤ 2 / lam ^ t * max ε 0 := by
  have htk : t ≤ k := by nlinarith
  have hN : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hM : (0 : ℝ) < (n - t).choose (k - t) := by exact_mod_cast Nat.choose_pos (by omega)
  have hm : (0 : ℝ) ≤ max ε 0 := le_max_right _ _
  have hratio := choose_le_ratio hlam hk ht hkn hlk
  rw [div_le_iff₀ hM]
  have h1 : ε * n.choose k ≤ max ε 0 * n.choose k :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hN.le
  have h2 : max ε 0 * (n.choose k : ℝ) ≤ max ε 0 * (2 / lam ^ t * (n - t).choose (k - t)) :=
    mul_le_mul_of_nonneg_left hratio hm
  nlinarith

/-- `1/k ≤ √(L (1 + log k) / k)` for `k ≥ 1`, `L ≥ 1`. -/
theorem one_div_le_sqrt_floor {k L : ℝ} (hk : 1 ≤ k) (hL : 1 ≤ L) :
    1 / k ≤ Real.sqrt (L * (1 + Real.log k) / k) := by
  have hlog : 0 ≤ Real.log k := Real.log_nonneg hk
  have hk0 : 0 < k := by linarith
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hk0]
  have h1 : 1 ≤ L * (1 + Real.log k) := by nlinarith
  have h2 : k ≤ k ^ 2 := by nlinarith
  nlinarith

/-- Any `η ≥ √(L (1 + log k)/k)` with `k ≥ 1`, `L ≥ max k₀ 1` satisfies the Chernoff-rate
hypothesis `k₀ log(1/η) ≤ k η²` (and `η > 0`). -/
theorem log_hyp_of_floor {k k₀ L η : ℝ} (hk : 1 ≤ k) (hk₀ : 0 < k₀) (hL : k₀ ≤ L) (hL1 : 1 ≤ L)
    (hη : Real.sqrt (L * (1 + Real.log k) / k) ≤ η) :
    0 < η ∧ k₀ * Real.log (1 / η) ≤ k * η ^ 2 := by
  have hlog : 0 ≤ Real.log k := Real.log_nonneg hk
  have hk0 : 0 < k := by linarith
  have hb1 := one_div_le_sqrt_floor hk hL1
  have hb0 : 0 < Real.sqrt (L * (1 + Real.log k) / k) := lt_of_lt_of_le (by positivity) hb1
  have hη0 : 0 < η := hb0.trans_le hη
  refine ⟨hη0, ?_⟩
  have hb2 : Real.sqrt (L * (1 + Real.log k) / k) ^ 2 = L * (1 + Real.log k) / k :=
    Real.sq_sqrt (by positivity)
  have hlogη : Real.log (1 / η) ≤ Real.log k := by
    apply Real.log_le_log (by positivity)
    have : 1 / k ≤ η := hb1.trans hη
    rw [div_le_iff₀ hk0] at this
    rw [div_le_iff₀ hη0]
    linarith
  have hkb : k * (L * (1 + Real.log k) / k) = L * (1 + Real.log k) := by field_simp
  have hbη := pow_le_pow_left₀ hb0.le hη 2
  rw [hb2] at hbη
  have h3 := mul_le_mul_of_nonneg_left hbη hk0.le
  have h4 : k₀ * Real.log (1 / η) ≤ k₀ * (1 + Real.log k) :=
    mul_le_mul_of_nonneg_left (by linarith) hk₀.le
  have h5 : k₀ * (1 + Real.log k) ≤ L * (1 + Real.log k) :=
    mul_le_mul_of_nonneg_right hL (by linarith)
  linarith

/-- The Chernoff-rate floor beats the `k^{-1/3}` floor: `√((1 + log k)/k) ≤ 2 k^{-1/3}` for
`k ≥ 1`. -/
theorem sqrt_floor_le_rpow {k : ℝ} (hk : 1 ≤ k) :
    Real.sqrt ((1 + Real.log k) / k) ≤ 2 * k ^ (-(1 / 3 : ℝ)) := by
  have hk0 : 0 < k := by linarith
  have hu0 : 0 < k ^ (1 / 3 : ℝ) := by positivity
  have hu1 : 1 ≤ k ^ (1 / 3 : ℝ) := Real.one_le_rpow hk (by norm_num)
  have hu3 := cube_rpow_third hk0.le
  have hlog : Real.log k ≤ 3 * k ^ (1 / 3 : ℝ) := by
    have := Real.log_le_rpow_div hk0.le (by norm_num : (0 : ℝ) < 1 / 3)
    have e : k ^ (1 / 3 : ℝ) / (1 / 3) = 3 * k ^ (1 / 3 : ℝ) := by ring
    linarith
  rw [Real.rpow_neg hk0.le, Real.sqrt_le_left (by positivity), div_le_iff₀ hk0]
  have e : (2 * (k ^ (1 / 3 : ℝ))⁻¹) ^ 2 * k = 4 * k ^ (1 / 3 : ℝ) := by
    nth_rewrite 2 [← hu3]
    field_simp
    ring
  rw [e]
  linarith

/-- **Friedgut stability, large-`k` form at the Chernoff rate.** `tEKR_Friedgut` under the
additional hypothesis `k₀ log(1/ε) ≤ k ε²`, `ε > 0` (with `k₀` quantified together with `C`,
before `n, k`). This is the range of `Boolean.Friedgut.corollary_1_7_chernoff`, and is strictly
wider than the `k₀ ≤ k ε³` range of `tEKR_Friedgut_large`. -/
theorem tEKR_Friedgut_large_log :
    ∀ t : ℕ, 1 ≤ t → ∀ lam ζ : ℝ, 0 < lam → 0 < ζ →
      ∃ C k₀ : ℝ, 0 < C ∧ 0 < k₀ ∧ ∀ {n k : ℕ}, t ≤ k → lam * n < k →
        (k : ℝ) < (1 / (t + 1) - ζ) * n →
        ∀ F : Finset (Finset (Fin n)), IsUniform k F → IsTIntersecting t F →
        ∀ ε : ℝ, (F.card : ℝ) = (Nat.choose (n - t) (k - t) : ℝ) - ε * (Nat.choose n k : ℝ) →
        0 < ε → k₀ * Real.log (1 / ε) ≤ k * ε ^ 2 →
        ∃ S : Finset (Fin n), S.card = t ∧
          ((symmDiff F (tStar k S)).card : ℝ) / (Nat.choose n k : ℝ) ≤ C * ε := by
  intro t ht lam ζ hlam hζ
  obtain ⟨c, hc, k₀, hk₀, hcore⟩ := friedgut_core_chernoff ht hlam hζ
  refine ⟨2 * c * (2 / lam ^ t + 1) + 1 + 4, k₀ + 2 * (t : ℝ) ^ 2, by positivity, by positivity,
    ?_⟩
  intro n k htk hlk hkn F hF hI ε hε hε0 hlog
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have ht0 : (0 : ℝ) ≤ t := t.cast_nonneg
  have hkpos : (0 : ℝ) < k := by nlinarith
  have hkn' : k ≤ n := by
    have h1 : 1 / ((t : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have : (k : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hN : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn'
  have hM : (0 : ℝ) < (n - t).choose (k - t) := by exact_mod_cast Nat.choose_pos (by omega)
  have hX : 0 ≤ 2 * c * (2 / lam ^ t + 1) := by positivity
  rcases lt_or_ge (k : ℝ) (2 * (t : ℝ) ^ 2) with hsmall | hlarge
  · -- small `k`: the hypothesis forces `ε ≥ 1/2`, and `|F △ B| ≤ 2 C(n,k)`
    have hhalf : 1 / 2 ≤ ε := by
      by_contra h
      rw [not_le] at h
      have hl : 1 - ε ≤ Real.log (1 / ε) := by
        rw [one_div, Real.log_inv]
        linarith [Real.log_le_sub_one_of_pos hε0]
      have h1 : (k₀ + 2 * (t : ℝ) ^ 2) * (1 / 2) ≤ (k₀ + 2 * (t : ℝ) ^ 2) * Real.log (1 / ε) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (k : ℝ) * ε ^ 2 ≤ 2 * (t : ℝ) ^ 2 * (1 / 4) := by
        have : ε ^ 2 ≤ 1 / 4 := by nlinarith
        nlinarith
      nlinarith
    obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := t)
      (by simpa using htk.trans hkn')
    refine ⟨S, hS, ?_⟩
    have h2 : ((symmDiff F (tStar k S)).card : ℝ) / n.choose k ≤ 2 := by
      rw [div_le_iff₀ hN]; exact card_symmDiff_tStar_le_two hF S
    nlinarith
  · -- main case: `η = max (ε C(n,k)/C(n-t,k-t)) ε`
    set a : ℝ := ε * n.choose k / ((n - t).choose (k - t) : ℝ) with ha
    have hη0 : 0 < max a ε := lt_of_lt_of_le hε0 (le_max_right _ _)
    have hηlog : k₀ * Real.log (1 / max a ε) ≤ k * max a ε ^ 2 := by
      have hl : Real.log (1 / max a ε) ≤ Real.log (1 / ε) :=
        Real.log_le_log (by positivity) (one_div_le_one_div_of_le hε0 (le_max_right _ _))
      have hsq : ε ^ 2 ≤ max a ε ^ 2 := pow_le_pow_left₀ hε0.le (le_max_right _ _) 2
      have hsq' := mul_le_mul_of_nonneg_left hsq hkpos.le
      rcases le_or_gt 0 (Real.log (1 / ε)) with h0 | h0
      · have h1 := mul_le_mul_of_nonneg_left hl hk₀.le
        have h2 : k₀ * Real.log (1 / ε) ≤ (k₀ + 2 * (t : ℝ) ^ 2) * Real.log (1 / ε) :=
          mul_le_mul_of_nonneg_right (by nlinarith) h0
        linarith
      · have h1 : k₀ * Real.log (1 / max a ε) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hk₀.le (by linarith)
        have : 0 ≤ (k : ℝ) * max a ε ^ 2 := by positivity
        linarith
    have hcard := deficit_card_ge hM hε (le_max_left a ε)
    obtain ⟨S, hS, hlt⟩ := hcore F (max a ε) hlk hkn hF hI hcard hη0 hηlog
    refine ⟨S, hS, ?_⟩
    have hR := symmDiff_div_le_of_sdiff_lt hS hN hε hlt
    have hk2 : 2 * t ^ 2 ≤ k := by
      have : ((2 * t ^ 2 : ℕ) : ℝ) ≤ k := by push_cast; exact hlarge
      exact_mod_cast this
    have haX := deficit_ratio_le ε hlam hk2 ht hkn' hlk
    rw [← ha, max_eq_left hε0.le] at haX
    have hη : max a ε ≤ (2 / lam ^ t + 1) * ε := by
      have : 0 ≤ 2 / lam ^ t * ε := by positivity
      exact max_le (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left hη (by positivity : (0 : ℝ) ≤ 2 * c)
    nlinarith

/-- **Friedgut stability, additive form at the Chernoff rate.** For every deficit `ε` (no
smallness hypothesis, `ε < 0` allowed):
`|F △ star(S)| / C(n,k) ≤ C (max ε 0 + √((1 + log k)/k))`.
By `sqrt_floor_le_rpow` the floor `√((1 + log k)/k)` is at most `2 k^{-1/3}`, so this
sharpens `tEKR_Friedgut_additive`. (The `1 +` keeps the floor positive at `k = 1`.) -/
theorem tEKR_Friedgut_additive_log :
    ∀ t : ℕ, 1 ≤ t → ∀ lam ζ : ℝ, 0 < lam → 0 < ζ →
      ∃ C : ℝ, 0 < C ∧ ∀ {n k : ℕ}, t ≤ k → lam * n < k → (k : ℝ) < (1 / (t + 1) - ζ) * n →
        ∀ F : Finset (Finset (Fin n)), IsUniform k F → IsTIntersecting t F →
        ∀ ε : ℝ, (F.card : ℝ) = (Nat.choose (n - t) (k - t) : ℝ) - ε * (Nat.choose n k : ℝ) →
        ∃ S : Finset (Fin n), S.card = t ∧
          ((symmDiff F (tStar k S)).card : ℝ) / (Nat.choose n k : ℝ) ≤
            C * (max ε 0 + Real.sqrt ((1 + Real.log k) / k)) := by
  intro t ht lam ζ hlam hζ
  obtain ⟨c, hc, k₀, hk₀, hcore⟩ := friedgut_core_chernoff ht hlam hζ
  refine ⟨2 * c * (2 / lam ^ t) + 1 + 2 * c * Real.sqrt (k₀ + 1) + 2 * (2 * (t : ℝ) ^ 2),
    by positivity, ?_⟩
  intro n k htk hlk hkn F hF hI ε hε
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have ht0 : (0 : ℝ) ≤ t := t.cast_nonneg
  have hkpos : (0 : ℝ) < k := by nlinarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkn' : k ≤ n := by
    have h1 : 1 / ((t : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have : (k : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hN : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn'
  have hM : (0 : ℝ) < (n - t).choose (k - t) := by exact_mod_cast Nat.choose_pos (by omega)
  have hm : (0 : ℝ) ≤ max ε 0 := le_max_right _ _
  have hr : (0 : ℝ) ≤ Real.sqrt ((1 + Real.log k) / k) := Real.sqrt_nonneg _
  have hr1 : 1 / (k : ℝ) ≤ Real.sqrt ((1 + Real.log k) / k) := by
    have := one_div_le_sqrt_floor hk1 le_rfl
    rwa [one_mul] at this
  have hA : (0 : ℝ) ≤ 2 * c * (2 / lam ^ t) + 1 + 2 * c * Real.sqrt (k₀ + 1) := by positivity
  rcases lt_or_ge (k : ℝ) (2 * (t : ℝ) ^ 2) with hsmall | hlarge
  · -- small `k`: the trivial bound `|F △ B| ≤ 2 C(n,k)`
    obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := t)
      (by simpa using htk.trans hkn')
    refine ⟨S, hS, ?_⟩
    have h2 : ((symmDiff F (tStar k S)).card : ℝ) / n.choose k ≤ 2 := by
      rw [div_le_iff₀ hN]; exact card_symmDiff_tStar_le_two hF S
    have h1 : 1 ≤ 2 * (t : ℝ) ^ 2 * Real.sqrt ((1 + Real.log k) / k) := by
      have : 1 ≤ 2 * (t : ℝ) ^ 2 * (1 / k) := by
        rw [mul_one_div, le_div_iff₀ hkpos]; linarith
      exact this.trans (mul_le_mul_of_nonneg_left hr1 (by positivity))
    exact arith_small hA (by positivity) hm hr h2 h1
  · -- main case: `η = max (ε C(n,k)/C(n-t,k-t)) √((k₀+1)(1 + log k)/k)`
    set a : ℝ := ε * n.choose k / ((n - t).choose (k - t) : ℝ) with ha
    set b : ℝ := Real.sqrt ((k₀ + 1) * (1 + Real.log k) / k) with hb
    obtain ⟨hη0, hηlog⟩ := log_hyp_of_floor hk1 hk₀ (by linarith : k₀ ≤ k₀ + 1)
      (by linarith : (1 : ℝ) ≤ k₀ + 1) (le_max_right a b)
    have hcard := deficit_card_ge hM hε (le_max_left a b)
    obtain ⟨S, hS, hlt⟩ := hcore F (max a b) hlk hkn hF hI hcard hη0 hηlog
    refine ⟨S, hS, ?_⟩
    have hR := symmDiff_div_le_of_sdiff_lt hS hN hε hlt
    have hk2 : 2 * t ^ 2 ≤ k := by
      have : ((2 * t ^ 2 : ℕ) : ℝ) ≤ k := by push_cast; exact hlarge
      exact_mod_cast this
    have haX := deficit_ratio_le ε hlam hk2 ht hkn' hlk
    rw [← ha] at haX
    have hbY : b = Real.sqrt (k₀ + 1) * Real.sqrt ((1 + Real.log k) / k) := by
      rw [hb, mul_div_assoc, Real.sqrt_mul (by linarith)]
    have hη : max a b ≤ 2 / lam ^ t * max ε 0 +
        Real.sqrt (k₀ + 1) * Real.sqrt ((1 + Real.log k) / k) := by
      have hX : 0 ≤ 2 / lam ^ t * max ε 0 := by positivity
      have hY : 0 ≤ Real.sqrt (k₀ + 1) * Real.sqrt ((1 + Real.log k) / k) := by positivity
      exact max_le (by linarith) (by rw [← hbY]; linarith)
    exact arith_main hc.le (by positivity) (Real.sqrt_nonneg _) (by positivity) hm hr hR hη
      (le_max_left _ _)
end FriedgutCorollary

end

end Applications

end

end Invariance.FKMW
