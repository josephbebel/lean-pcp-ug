import Boolean.KindlerSafra.AValued.Basic

/-!
# Kindler–Safra for `A`-valued functions: Lemmas 2.1, 3.1, 3.2 and Nisan–Szegedy

Generalisations of `dichotomy_trivalued`, `nisan_szegedy`, `lemma_3_1`, `lemma_3_2` and the
influence half of `dichotomy_uniform` from `{0,1}`-valued to `A`-valued functions, following Yuval
Filmus's note *A simple proof of the Kindler–Safra theorem* (2022). The derivatives `D_i f` of an
`A`-valued `f` are `sepConst A`-separated (`isSepValued_deriv'`), which replaces
`{-1,0,1}`-valuedness, and `E f² ≤ bndConst A` replaces `E f² ≤ 1`.

* `lemma_2_1_A`: a separated degree-`d` `h` has `E h² = 0` or `1 ≤ M K(p,d) E h²`.
* `nisan_szegedy_A`: an `A`-valued degree-`d` function depends on at most
  `d M K(p,d) R / (p(1-p))` coordinates (`M = sepConst A`, `R = bndConst A`).
* `lemma_3_1_A`: a separated `h` with `tail_d(h) ≤ ε` has `E h² ≤ 19 ε` or
  `‖h^{≤d}‖² ≥ 1/(8 M K(p,d))`.
* `lemma_3_2_A`, `influence_stage_A`: a set `J` of `O(1)` coordinates outside of which all
  restricted influences are `O(ε)`, with constants uniform on `p ∈ [a, b]`.

No variance dichotomy (Lemma 3.3) is needed for the `A`-valued main theorem: see
`Boolean.KindlerSafra.AValued.Main`, where the small-ball estimate is applied directly at the
scale `Var f_z`.
-/

open Finset

namespace Boolean.KindlerSafra
section
open Boolean.Friedgut

noncomputable section

variable {n : ℕ} {p : ℝ}

/-! ### Lemma 2.1 and Theorem 2.2 -/

/-- **Lemma 2.1** for separated `h`: either `E h² = 0` or `E h² ≥ 1/(M K(p,d))`. -/
theorem lemma_2_1_A (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) {M : ℝ} (hM : 0 ≤ M)
    {h : Finset (Fin n) → ℝ} (hh : IsSepValued M h)
    (hd : ∀ S : Finset (Fin n), d < S.card → fhat p h S = 0) :
    Boolean.Friedgut.expect p (fun x => h x ^ 2) = 0 ∨ 1 ≤ M * K p d * Boolean.Friedgut.expect p (fun x => h x ^ 2) := by
  have h4 := fourth_moment p hp0 hp1 d h hd
  have hpt : ∀ x, h x ^ 2 ≤ M * h x ^ 4 := by
    intro x
    rcases hh x with e | e
    · rw [e]; norm_num
    · nlinarith [sq_nonneg (h x)]
  have h2 : Boolean.Friedgut.expect p (fun x => h x ^ 2) ≤ M * Boolean.Friedgut.expect p (fun x => h x ^ 4) := by
    rw [← expect_const_mul']
    exact expect_mono_of_le hp0 hp1 hpt
  set e := Boolean.Friedgut.expect p (fun x => h x ^ 2)
  have he : 0 ≤ e := expect_nonneg hp0 hp1 fun x => sq_nonneg _
  rcases he.eq_or_lt with h0 | hpos
  · exact Or.inl h0.symm
  · right
    have h3 : e ≤ M * (K p d * e ^ 2) := h2.trans (mul_le_mul_of_nonneg_left h4 hM)
    have : e * 1 ≤ e * (M * K p d * e) := by nlinarith
    exact le_of_mul_le_mul_left this hpos

/-- **Theorem 2.2 (Nisan–Szegedy)** for `A`-valued functions: an `A`-valued `f` of degree at most
`d` depends only on a set `J` of at most `d · (sepConst A · K(p,d)) · bndConst A / (p(1-p))`
coordinates. -/
theorem nisan_szegedy_A (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) {A : Finset ℝ}
    {f : Finset (Fin n) → ℝ} (hf : ∀ x, f x ∈ A)
    (hd : ∀ S : Finset (Fin n), d < S.card → fhat p f S = 0) :
    ∃ J : Finset (Fin n),
      (J.card : ℝ) ≤ d * (sepConst A * K p d) * bndConst A / (p * (1 - p)) ∧ Boolean.Friedgut.DependsOn J f := by
  have hq : 0 < 1 - p := by linarith
  have hMK : 0 < sepConst A * K p d := mul_pos (sepConst_pos A) (K_pos hp0 hp1 d)
  refine ⟨univ.filter (fun i => inf p i f ≠ 0), ?_, ?_⟩
  · have hlow : ∀ i ∈ univ.filter (fun i => inf p i f ≠ 0),
        (sepConst A * K p d)⁻¹ ≤ inf p i f := by
      intro i hi
      have hne : inf p i f ≠ 0 := (mem_filter.mp hi).2
      rcases lemma_2_1_A hp0 hp1 d (sepConst_pos A).le (isSepValued_deriv' hf i)
        (deriv'_degree_le hp0 hp1 d i f hd) with h0 | h1
      · exact absurd h0 hne
      · rw [inv_le_iff_one_le_mul₀ hMK, mul_comm]; exact h1
    have hc := card_mul_le_sum_inf (fun i => inf_nonneg hp0 hp1 i f) hlow
    have hs := sum_inf_le hp0 hp1 d f hd
    rw [← parseval hp0 hp1] at hs
    have he := expect_sq_le_bndConst hp0 hp1 hf
    have hd0 : (0 : ℝ) ≤ d / (p * (1 - p)) := by positivity
    have h2 : ∑ i, inf p i f ≤ d / (p * (1 - p)) * bndConst A :=
      hs.trans (mul_le_mul_of_nonneg_left he hd0)
    have h3 : (_ : ℝ) * (sepConst A * K p d)⁻¹ ≤ d / (p * (1 - p)) * bndConst A := hc.trans h2
    rw [← div_eq_mul_inv, div_le_iff₀ hMK] at h3
    calc _ ≤ d / (p * (1 - p)) * bndConst A * (sepConst A * K p d) := h3
      _ = _ := by ring
  · refine dependsOn_of_deriv'_eq_zero fun i hi x => ?_
    have : inf p i f = 0 := by
      by_contra hne; exact hi (mem_filter.mpr ⟨mem_univ _, hne⟩)
    exact deriv'_eq_zero_of_inf_eq_zero hp0 hp1 this x

/-! ### Lemma 3.1 -/

/-- **Lemma 3.1** for separated `h` (the `B`-valued functions of Filmus' note): if
`tail_d(h) ≤ ε` then `E h² ≤ 19 ε` or `‖h^{≤d}‖² ≥ 1/(8 M K(p,d))`. -/
theorem lemma_3_1_A (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) {M : ℝ} (hM : 0 < M)
    {h : Finset (Fin n) → ℝ} (hh : IsSepValued M h) {ε : ℝ} (hε : tailWeight p d h ≤ ε) :
    Boolean.Friedgut.expect p (fun x => h x ^ 2) ≤ 19 * ε ∨
      1 / (8 * (M * K p d)) ≤ Boolean.Friedgut.expect p (fun x => lowPart p d h x ^ 2) := by
  set L := lowPart p d h with hL
  have ht0 := tailWeight_nonneg (p := p) d h
  have hK := K_pos hp0 hp1 d
  have h1 : Boolean.Friedgut.expect p (fun x => L x ^ 2) ≤
      4 * M * Boolean.Friedgut.expect p (fun x => L x ^ 4) + 9 * Boolean.Friedgut.expect p (fun x => (h x - L x) ^ 2) := by
    refine expect_le_lin hp0 hp1 (4 * M) 9 fun x => ?_
    have := pointwise_ineq_A hM.le (h x) (h x - L x) (hh x)
    simp only [sub_sub_cancel] at this
    linarith
  rw [hL, expect_sq_highPart hp0 hp1] at h1
  have h2 := fourth_moment p hp0 hp1 d L (lowPart_degree hp0 hp1 d h)
  have hsum := expect_sq_eq_lowPart_add_tail hp0 hp1 d h
  set x := Boolean.Friedgut.expect p (fun y => L y ^ 2)
  have h2' : 4 * M * Boolean.Friedgut.expect p (fun x => L x ^ 4) ≤ 4 * M * (K p d * x ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h3 : x ≤ 4 * (M * K p d) * x ^ 2 + 9 * ε := by nlinarith
  by_cases hx : x ≤ 18 * ε
  · left; rw [hsum]; linarith
  · right; exact real_dichotomy (mul_pos hM hK) (ht0.trans hε) h3 (not_le.mp hx)

/-! ### Lemma 3.2 -/

theorem sum_inf_lowPart_le' (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) (f : Finset (Fin n) → ℝ) :
    ∑ i, Boolean.Friedgut.expect p (fun x => lowPart p d (deriv' i f) x ^ 2) ≤
      (d + 1) / (p * (1 - p)) * Boolean.Friedgut.expect p (fun x => f x ^ 2) := by
  have hq : 0 < 1 - p := by linarith
  have e : ∀ i, Boolean.Friedgut.expect p (fun x => lowPart p d (deriv' i f) x ^ 2) =
      inf p i (lowPart p (d + 1) f) := by
    intro i; rw [lowPart_deriv' hp0 hp1]; rfl
  simp_rw [e]
  have hs := sum_inf_le hp0 hp1 (d + 1) (lowPart p (d + 1) f) (lowPart_degree hp0 hp1 _ f)
  rw [← parseval hp0 hp1] at hs
  have h1 := expect_sq_lowPart_le hp0 hp1 (d + 1) f
  have hc : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) / (p * (1 - p)) := by positivity
  calc _ ≤ _ := hs
    _ ≤ ((d + 1 : ℕ) : ℝ) / (p * (1 - p)) * Boolean.Friedgut.expect p (fun x => f x ^ 2) :=
        mul_le_mul_of_nonneg_left h1 hc
    _ = _ := by push_cast; ring

/-- **Lemma 3.2** for `A`-valued `f` with `tail_d(f) ≤ ε`: there is a set `J` of at most
`8 (sepConst A · K(p,d)) (d+1) bndConst A / (p(1-p))` coordinates such that every coordinate
outside `J` has influence at most `19 ε / (p(1-p))` on `f`, and at most
`min(p, 1-p)^{-|J|} · 19 ε / (p(1-p))` on every restriction of `f` that fixes the coordinates
in `J`. -/
theorem lemma_3_2_A (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) {A : Finset ℝ}
    {f : Finset (Fin n) → ℝ} (hf : ∀ x, f x ∈ A) {ε : ℝ} (hε : tailWeight p d f ≤ ε) :
    ∃ J : Finset (Fin n),
      (J.card : ℝ) ≤ 8 * (sepConst A * K p d) * (d + 1) * bndConst A / (p * (1 - p)) ∧
      (∀ i ∉ J, inf p i f ≤ 19 * (1 / (p * (1 - p)) * ε)) ∧
      ∀ z, z ⊆ J → ∀ i ∉ J,
        inf p i (restrictTo J z f) ≤ ((min p (1 - p)) ^ J.card)⁻¹ * (19 * (1 / (p * (1 - p)) * ε)) := by
  have hq : 0 < 1 - p := by linarith
  have hMK : 0 < sepConst A * K p d := mul_pos (sepConst_pos A) (K_pos hp0 hp1 d)
  set J := univ.filter (fun i => 1 / (8 * (sepConst A * K p d)) ≤
    Boolean.Friedgut.expect p (fun x => lowPart p d (deriv' i f) x ^ 2))
  have hout : ∀ i ∉ J, inf p i f ≤ 19 * (1 / (p * (1 - p)) * ε) := by
    intro i hi
    have htail : tailWeight p d (deriv' i f) ≤ 1 / (p * (1 - p)) * ε :=
      (tail_deriv_le hp0 hp1 d i f).trans (mul_le_mul_of_nonneg_left hε (by positivity))
    rcases lemma_3_1_A hp0 hp1 d (sepConst_pos A) (isSepValued_deriv' hf i) htail with h | h
    · exact h
    · exact absurd (mem_filter.mpr ⟨mem_univ i, h⟩) hi
  refine ⟨J, ?_, hout, ?_⟩
  · have hc := card_mul_le_sum_inf (θ := 1 / (8 * (sepConst A * K p d))) (J := J)
      (fun i => expect_nonneg hp0 hp1 fun x => sq_nonneg (lowPart p d (deriv' i f) x))
      (fun i hi => (mem_filter.mp hi).2)
    have hd1 : (0 : ℝ) ≤ (d + 1) / (p * (1 - p)) := by positivity
    have h2 := (hc.trans (sum_inf_lowPart_le' hp0 hp1 d f)).trans
      (mul_le_mul_of_nonneg_left (expect_sq_le_bndConst hp0 hp1 hf) hd1)
    rw [mul_one_div, div_le_iff₀ (by positivity)] at h2
    calc (J.card : ℝ) ≤ (d + 1) / (p * (1 - p)) * bndConst A * (8 * (sepConst A * K p d)) := h2
      _ = _ := by ring
  · intro z hz i hi
    have hm : 0 < min p (1 - p) := lt_min hp0 hq
    exact (inf_restrictTo_le hp0 hp1 hz hi f).trans
      (mul_le_mul_of_nonneg_left (hout i hi) (by positivity))

/-! ### The influence stage, uniform on `p ∈ [a, b]` -/

/-- The bound on `|J|` in `influence_stage_A`: the bound of `lemma_3_2_A` with `p`-dependent
constants replaced by their uniform versions on `p ∈ [a, b]`. -/
def dichNA (A : Finset ℝ) (a b : ℝ) (d : ℕ) : ℕ :=
  ⌊8 * (sepConst A * Kab a b d) * (d + 1) * bndConst A / pqab a b⌋₊

/-- The influence bound (as a multiple of `ε`) for coordinates outside `J` in
`influence_stage_A`, uniform on `p ∈ [a, b]`. -/
def dichCA (A : Finset ℝ) (a b : ℝ) (d : ℕ) : ℝ :=
  ((mab a b) ^ dichNA A a b d)⁻¹ * 19 / pqab a b

/-- **Lemma 3.2 with constants uniform on `p ∈ [a, b]`.** For `p ∈ [a, b]` and `A`-valued `f`
with `tail_d(f) ≤ ε` there is `J` with `|J| ≤ dichNA A a b d` such that, for every assignment
`z ⊆ J`, the restriction `f_z` has all influences outside `J` at most `dichCA A a b d * ε` and
`tail_d(f_z) ≤ mab^{-dichNA} ε`. -/
theorem influence_stage_A {a b : ℝ} (ha : 0 < a) (hb : b < 1) (d : ℕ) (A : Finset ℝ) :
    ∀ p : ℝ, a ≤ p → p ≤ b → ∀ (n : ℕ) (f : Finset (Fin n) → ℝ), (∀ x, f x ∈ A) →
      ∀ ε : ℝ, tailWeight p d f ≤ ε →
        ∃ J : Finset (Fin n), J.card ≤ dichNA A a b d ∧
          ∀ z, z ⊆ J →
            (∀ i ∉ J, inf p i (restrictTo J z f) ≤ dichCA A a b d * ε) ∧
            tailWeight p d (restrictTo J z f) ≤ ((mab a b) ^ dichNA A a b d)⁻¹ * ε := by
  intro p hap hpb n f hf ε hε
  have hp0 : 0 < p := ha.trans_le hap
  have hp1 : p < 1 := hpb.trans_lt hb
  have hq : 0 < 1 - p := by linarith
  have hP := pqab_pos ha hb (hap.trans hpb)
  have hK := K_pos hp0 hp1 d
  have hKle := K_le_Kab ha hb hap hpb d
  have hM := mab_pos ha hb
  have hS := sepConst_pos A
  have hR := bndConst_nonneg A
  have hε0 : 0 ≤ ε := (tailWeight_nonneg d f).trans hε
  obtain ⟨J, hJ, -, hres⟩ := lemma_3_2_A hp0 hp1 d hf hε
  have hJN : J.card ≤ dichNA A a b d := by
    refine Nat.le_floor (hJ.trans ?_)
    have hKa : 0 ≤ Kab a b d := hK.le.trans hKle
    calc 8 * (sepConst A * K p d) * (d + 1) * bndConst A / (p * (1 - p))
        ≤ 8 * (sepConst A * Kab a b d) * (d + 1) * bndConst A / (p * (1 - p)) := by
          gcongr
      _ ≤ 8 * (sepConst A * Kab a b d) * (d + 1) * bndConst A / pqab a b := by
          gcongr
          exact pqab_le hap hpb
  have hinv := inv_min_pow_le ha hb hap hpb hJN
  refine ⟨J, hJN, fun z hz => ⟨fun i hi => ?_, ?_⟩⟩
  · refine (hres z hz i hi).trans ?_
    have h1 : 19 * (1 / (p * (1 - p)) * ε) ≤ 19 * (1 / pqab a b * ε) := by
      have := pqab_le hap hpb
      gcongr
    calc ((min p (1 - p)) ^ J.card)⁻¹ * (19 * (1 / (p * (1 - p)) * ε))
        ≤ ((mab a b) ^ dichNA A a b d)⁻¹ * (19 * (1 / pqab a b * ε)) :=
          mul_le_mul hinv h1 (by positivity) (by positivity)
      _ = dichCA A a b d * ε := by unfold dichCA; ring
  · exact (tailWeight_restrict_le hp0 hp1 d hz f).trans
      ((mul_le_mul_of_nonneg_left hε (by have := lt_min hp0 hq; positivity)).trans
        (mul_le_mul_of_nonneg_right hinv hε0))

end

end
end Boolean.KindlerSafra
