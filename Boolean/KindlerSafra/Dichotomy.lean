import Boolean.KindlerSafra.Junta
import Boolean.KindlerSafra.Restriction

/-!
# Kindler–Safra on the p-biased cube: the dichotomy lemmas (Filmus §3, Lemmas 3.1–3.3)

Here `K(p,d) = ρ⁻⁴ᵈ` is the fourth-moment constant `K` of `Boolean.KindlerSafra.FourthMoment`.

* `lemma_3_1`: a `{-1,0,1}`-valued `h` with `tail_d(h) ≤ ε` has `E h² ≤ 19 ε` or
  `‖h^{≤d}‖² ≥ 1/(8 K(p,d))`.
* `lemma_3_2`: a `{0,1}`-valued `f` with `tail_d(f) ≤ ε` has a set `J` of at most
  `8 K(p,d) (d+1) / (p(1-p))` coordinates outside of which every restriction `f_z` has all
  influences `≤ (min p (1-p))^{-|J|} · 19 ε / (p(1-p))`.
* `lemma_3_3`: a `{0,1}`-valued `u` with `tail_d(u) ≤ ε` has `Var u ≤ 19 ε` or
  `Var u ≥ 1/(16 K(p,d))`.  No product cube is needed: Lemma 3.1 applied to `u` and to `1 - u`
  gives `E u ≤ 19ε ∨ E u ≥ c` and `1 - E u ≤ 19ε ∨ 1 - E u ≥ c`, and `Var u = E u (1 - E u)`.
* `dichotomy_uniform` / `dichotomy_main`: Lemmas 3.2 and 3.3 combined, with constants uniform
  on `p ∈ [a, b]`.
## References

* Yuval Filmus, *A simple proof of the Kindler–Safra theorem* (note, 2022).
-/

open Finset

namespace Boolean.KindlerSafra
section
open Boolean.Friedgut

noncomputable section

variable {n : ℕ} {p : ℝ}

/-- The `μ_p` variance. -/
def variance (p : ℝ) (f : Finset (Fin n) → ℝ) : ℝ :=
  Boolean.Friedgut.expect p (fun x => f x ^ 2) - (Boolean.Friedgut.expect p f) ^ 2

/-! ### Lemma 3.1 -/

/-- The pointwise inequality of Lemma 3.1 (`M = 1`): `(b-β)² ≤ 4(b-β)⁴ + 9β²` for
`b ∈ {-1,0,1}`. -/
theorem pointwise_ineq (b β : ℝ) (hb : b = -1 ∨ b = 0 ∨ b = 1) :
    (b - β) ^ 2 ≤ 4 * (b - β) ^ 4 + 9 * β ^ 2 := by
  have key : ∀ t : ℝ, (1 - t) ^ 2 ≥ 1 / 4 ∨ t ^ 2 ≤ 4 * t ^ 4 := by
    intro t
    by_cases ht : 1 / 4 ≤ t ^ 2
    · right; nlinarith
    · left
      have : t < 1 / 2 := by nlinarith
      nlinarith
  rcases hb with rfl | rfl | rfl
  · rcases key (-β) with h | h
    · have : (-1 - β) ^ 2 ≤ 9 * (1 - -β) ^ 2 := by nlinarith [sq_nonneg (1 + β)]
      nlinarith [pow_two_nonneg ((-1 - β) ^ 2)]
    · nlinarith [sq_nonneg β, pow_two_nonneg ((-1 - β) ^ 2)]
  · nlinarith [sq_nonneg β, pow_two_nonneg (β ^ 2)]
  · rcases key β with h | h
    · nlinarith [sq_nonneg (1 - β), pow_two_nonneg ((1 - β) ^ 2)]
    · nlinarith [sq_nonneg β, pow_two_nonneg ((1 - β) ^ 2)]

theorem expect_le_lin {A B C : Finset (Fin n) → ℝ} (hp0 : 0 < p) (hp1 : p < 1) (c₁ c₂ : ℝ)
    (h : ∀ x, A x ≤ c₁ * B x + c₂ * C x) :
    Boolean.Friedgut.expect p A ≤ c₁ * Boolean.Friedgut.expect p B + c₂ * Boolean.Friedgut.expect p C := by
  unfold Boolean.Friedgut.expect
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have := mul_le_mul_of_nonneg_left (h x) (pointMass_pos hp0 hp1 x).le
  linarith

theorem real_dichotomy {x e K : ℝ} (hK : 0 < K) (he : 0 ≤ e)
    (h : x ≤ 4 * K * x ^ 2 + 9 * e) (hx : 18 * e < x) : 1 / (8 * K) ≤ x := by
  rw [div_le_iff₀ (by positivity)]
  have hx0 : 0 < x := by linarith
  have : x * 1 ≤ x * (8 * K * x) := by nlinarith
  nlinarith [le_of_mul_le_mul_left this hx0]

theorem tailWeight_nonneg (d : ℕ) (f : Finset (Fin n) → ℝ) : 0 ≤ tailWeight p d f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Lemma 3.1** (`B = {-1,0,1}`): if `h` is `{-1,0,1}`-valued and `tail_d(h) ≤ ε`, then
`E h² ≤ 19 ε` or the low-degree part satisfies `E (h^{≤d})² ≥ 1/(8 K(p,d))`. -/
theorem lemma_3_1 (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) {h : Finset (Fin n) → ℝ}
    (hh : IsTrivalued h) {ε : ℝ} (hε : tailWeight p d h ≤ ε) :
    Boolean.Friedgut.expect p (fun x => h x ^ 2) ≤ 19 * ε ∨
      1 / (8 * K p d) ≤ Boolean.Friedgut.expect p (fun x => lowPart p d h x ^ 2) := by
  set L := lowPart p d h with hL
  have ht0 := tailWeight_nonneg (p := p) d h
  have hK := K_pos hp0 hp1 d
  have h1 : Boolean.Friedgut.expect p (fun x => L x ^ 2) ≤
      4 * Boolean.Friedgut.expect p (fun x => L x ^ 4) + 9 * Boolean.Friedgut.expect p (fun x => (h x - L x) ^ 2) := by
    refine expect_le_lin hp0 hp1 4 9 fun x => ?_
    have := pointwise_ineq (h x) (h x - L x) (hh x)
    simp only [sub_sub_cancel] at this
    exact this
  rw [hL, expect_sq_highPart hp0 hp1] at h1
  have h2 := fourth_moment p hp0 hp1 d L (lowPart_degree hp0 hp1 d h)
  have hsum := expect_sq_eq_lowPart_add_tail hp0 hp1 d h
  set x := Boolean.Friedgut.expect p (fun y => L y ^ 2)
  have h3 : x ≤ 4 * K p d * x ^ 2 + 9 * ε := by nlinarith
  by_cases hx : x ≤ 18 * ε
  · left; rw [hsum]; linarith
  · right; exact real_dichotomy hK (ht0.trans hε) h3 (not_le.mp hx)

/-! ### Lemma 3.2 -/

theorem lowPart_deriv' (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) (i : Fin n)
    (f : Finset (Fin n) → ℝ) :
    lowPart p d (deriv' i f) = deriv' i (lowPart p (d + 1) f) := by
  refine eq_of_fhat_eq hp0 hp1 fun S => ?_
  rw [fhat_lowPart hp0 hp1, fhat_deriv hp0 hp1, fhat_deriv hp0 hp1, fhat_lowPart hp0 hp1]
  by_cases hi : i ∈ S
  · simp [hi]
  · rw [ite_eq_right hi, ite_eq_right hi, Finset.card_insert_of_notMem hi]
    by_cases hS : S.card ≤ d
    · rw [ite_eq_left hS, ite_eq_left (by omega)]
    · rw [ite_eq_right hS, ite_eq_right (by omega)]; simp

theorem sum_inf_lowPart_le (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) {f : Finset (Fin n) → ℝ}
    (hf : IsBoolean f) :
    ∑ i, Boolean.Friedgut.expect p (fun x => lowPart p d (deriv' i f) x ^ 2) ≤ (d + 1) / (p * (1 - p)) := by
  have hq : 0 < 1 - p := by linarith
  have e : ∀ i, Boolean.Friedgut.expect p (fun x => lowPart p d (deriv' i f) x ^ 2) =
      inf p i (lowPart p (d + 1) f) := by
    intro i; rw [lowPart_deriv' hp0 hp1]; rfl
  simp_rw [e]
  have hs := sum_inf_le hp0 hp1 (d + 1) (lowPart p (d + 1) f) (lowPart_degree hp0 hp1 _ f)
  rw [← parseval hp0 hp1] at hs
  have h1 := expect_sq_lowPart_le hp0 hp1 (d + 1) f
  have h2 := expect_sq_le_one_of_isBoolean hp0 hp1 hf
  have hc : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) / (p * (1 - p)) := by positivity
  calc _ ≤ _ := hs
    _ ≤ ((d + 1 : ℕ) : ℝ) / (p * (1 - p)) * 1 :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hc
    _ = _ := by push_cast; ring

theorem deriv'_restrictTo {J z : Finset (Fin n)} (hz : z ⊆ J) {i : Fin n} (hi : i ∉ J)
    (f : Finset (Fin n) → ℝ) :
    deriv' i (restrictTo J z f) = restrictTo J z (deriv' i f) := by
  funext x
  have hiz : i ∉ z := fun h => hi (hz h)
  unfold deriv' restrictTo
  congr 2
  · ext j; simp only [mem_union, mem_sdiff, mem_insert]
    by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [hj]
  · ext j; simp only [mem_union, mem_sdiff, mem_erase]
    by_cases hj : j = i
    · subst hj; simp [hiz]
    · simp [hj]

theorem inf_restrictTo_le (hp0 : 0 < p) (hp1 : p < 1) {J z : Finset (Fin n)} (hz : z ⊆ J)
    {i : Fin n} (hi : i ∉ J) (f : Finset (Fin n) → ℝ) :
    inf p i (restrictTo J z f) ≤ ((min p (1 - p)) ^ J.card)⁻¹ * inf p i f := by
  unfold inf
  rw [deriv'_restrictTo hz hi]
  exact expect_restrict_sq_le hp0 hp1 hz (deriv' i f)

/-- **Lemma 3.2.** If `f` is `{0,1}`-valued with `tail_d(f) ≤ ε`, there is a set `J` with
`|J| ≤ 8 K(p,d) (d+1)/(p(1-p))` such that every coordinate `i ∉ J` has `Inf_i f ≤ 19ε/(p(1-p))`
and, for every `z ⊆ J`, `Inf_i f_z ≤ (min p (1-p))^{-|J|} · 19ε/(p(1-p))`. -/
theorem lemma_3_2 (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) {f : Finset (Fin n) → ℝ}
    (hf : IsBoolean f) {ε : ℝ} (hε : tailWeight p d f ≤ ε) :
    ∃ J : Finset (Fin n), (J.card : ℝ) ≤ 8 * K p d * (d + 1) / (p * (1 - p)) ∧
      (∀ i ∉ J, inf p i f ≤ 19 * (1 / (p * (1 - p)) * ε)) ∧
      ∀ z, z ⊆ J → ∀ i ∉ J,
        inf p i (restrictTo J z f) ≤ ((min p (1 - p)) ^ J.card)⁻¹ * (19 * (1 / (p * (1 - p)) * ε)) := by
  have hq : 0 < 1 - p := by linarith
  have hK := K_pos hp0 hp1 d
  set J := univ.filter (fun i => 1 / (8 * K p d) ≤ Boolean.Friedgut.expect p (fun x => lowPart p d (deriv' i f) x ^ 2))
  have hout : ∀ i ∉ J, inf p i f ≤ 19 * (1 / (p * (1 - p)) * ε) := by
    intro i hi
    have htail : tailWeight p d (deriv' i f) ≤ 1 / (p * (1 - p)) * ε :=
      (tail_deriv_le hp0 hp1 d i f).trans (mul_le_mul_of_nonneg_left hε (by positivity))
    rcases lemma_3_1 hp0 hp1 d (isTrivalued_deriv' hf i) htail with h | h
    · exact h
    · exact absurd (mem_filter.mpr ⟨mem_univ i, h⟩) hi
  refine ⟨J, ?_, hout, ?_⟩
  · have hc := card_mul_le_sum_inf (θ := 1 / (8 * K p d)) (J := J)
      (fun i => expect_nonneg hp0 hp1 fun x => sq_nonneg (lowPart p d (deriv' i f) x))
      (fun i hi => (mem_filter.mp hi).2)
    have h2 := hc.trans (sum_inf_lowPart_le hp0 hp1 d hf)
    rw [mul_one_div, div_le_iff₀ (by positivity)] at h2
    calc (J.card : ℝ) ≤ (d + 1) / (p * (1 - p)) * (8 * K p d) := h2
      _ = _ := by ring
  · intro z hz i hi
    have hm : 0 < min p (1 - p) := lt_min hp0 hq
    exact (inf_restrictTo_le hp0 hp1 hz hi f).trans
      (mul_le_mul_of_nonneg_left (hout i hi) (by positivity))

/-! ### Lemma 3.3 -/

theorem isBoolean_one_sub {u : Finset (Fin n) → ℝ} (hu : IsBoolean u) :
    IsBoolean (fun x => 1 - u x) :=
  fun x => by rcases hu x with h | h <;> simp [h]

theorem tailWeight_one_sub (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) (u : Finset (Fin n) → ℝ) :
    tailWeight p d (fun x => 1 - u x) = tailWeight p d u := by
  unfold tailWeight
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' : S ≠ ∅ := by
    rintro rfl; simp at hS
  rw [fhat_sub (fun _ => (1 : ℝ)) u, fhat_const hp0 hp1 1 hS']
  ring

theorem expect_sq_of_isBoolean {u : Finset (Fin n) → ℝ} (hu : IsBoolean u) :
    Boolean.Friedgut.expect p (fun x => u x ^ 2) = Boolean.Friedgut.expect p u := by
  unfold Boolean.Friedgut.expect
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases hu x with h | h <;> simp [h]

theorem expect_one_sub (u : Finset (Fin n) → ℝ) :
    Boolean.Friedgut.expect p (fun x => 1 - u x) = 1 - Boolean.Friedgut.expect p u := by
  unfold Boolean.Friedgut.expect
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sum_pointMass]

theorem expect_ge_of_lowPart (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) {u : Finset (Fin n) → ℝ}
    (hu : IsBoolean u) {c : ℝ} (h : c ≤ Boolean.Friedgut.expect p (fun x => lowPart p d u x ^ 2)) :
    c ≤ Boolean.Friedgut.expect p u := by
  rw [← expect_sq_of_isBoolean hu]
  exact h.trans (expect_sq_lowPart_le hp0 hp1 d u)

theorem var_arith {μ e c : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (hA : μ ≤ 19 * e ∨ c ≤ μ)
    (hB : 1 - μ ≤ 19 * e ∨ c ≤ 1 - μ) : μ - μ ^ 2 ≤ 19 * e ∨ c / 2 ≤ μ - μ ^ 2 := by
  rcases hA with hA | hA
  · left; nlinarith
  rcases hB with hB | hB
  · left; nlinarith
  right
  by_cases hμ : μ ≤ 1 / 2
  · nlinarith
  · nlinarith

/-- **Lemma 3.3** (variance dichotomy): a `{0,1}`-valued `u` with `tail_d(u) ≤ ε` has
`Var u ≤ 19 ε` or `Var u ≥ 1/(16 K(p,d))`. -/
theorem lemma_3_3 (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) {u : Finset (Fin n) → ℝ}
    (hu : IsBoolean u) {ε : ℝ} (hε : tailWeight p d u ≤ ε) :
    variance p u ≤ 19 * ε ∨ 1 / (16 * K p d) ≤ variance p u := by
  have hK := K_pos hp0 hp1 d
  have hv : variance p u = Boolean.Friedgut.expect p u - Boolean.Friedgut.expect p u ^ 2 := by
    rw [variance, expect_sq_of_isBoolean hu]
  have hA : Boolean.Friedgut.expect p u ≤ 19 * ε ∨ 1 / (8 * K p d) ≤ Boolean.Friedgut.expect p u := by
    rcases lemma_3_1 hp0 hp1 d (IsBoolean.isTrivalued hu) hε with h | h
    · left; rwa [expect_sq_of_isBoolean hu] at h
    · right; exact expect_ge_of_lowPart hp0 hp1 d hu h
  have hu' := isBoolean_one_sub hu
  have hε' : tailWeight p d (fun x => 1 - u x) ≤ ε := by
    rwa [tailWeight_one_sub hp0 hp1]
  have hB : 1 - Boolean.Friedgut.expect p u ≤ 19 * ε ∨ 1 / (8 * K p d) ≤ 1 - Boolean.Friedgut.expect p u := by
    rw [← expect_one_sub]
    rcases lemma_3_1 hp0 hp1 d (IsBoolean.isTrivalued hu') hε' with h | h
    · left; rwa [expect_sq_of_isBoolean hu'] at h
    · right; exact expect_ge_of_lowPart hp0 hp1 d hu' h
  have h0 : 0 ≤ Boolean.Friedgut.expect p u := expect_nonneg hp0 hp1 fun x => by rcases hu x with h | h <;> simp [h]
  have h1 : Boolean.Friedgut.expect p u ≤ 1 := expect_le_one hp0 hp1 fun x => by rcases hu x with h | h <;> simp [h]
  rw [hv]
  have := var_arith h0 h1 hA hB
  have e : 1 / (8 * K p d) / 2 = 1 / (16 * K p d) := by field_simp; ring
  rwa [e] at this

/-! ### The combined dichotomy, uniform on `p ∈ [a, b]` -/

theorem isBoolean_restrictTo {f : Finset (Fin n) → ℝ} (hf : IsBoolean f) (J z : Finset (Fin n)) :
    IsBoolean (restrictTo J z f) :=
  fun _ => hf _

/-- The junta-size bound `⌊8 K_{a,b}(d) (d+1) / pq_{a,b}⌋` of `dichotomy_uniform`. -/
def dichN (a b : ℝ) (d : ℕ) : ℕ := ⌊8 * Kab a b d * (d + 1) / pqab a b⌋₊

/-- Influence constant: restricted influences outside `J` are `≤ dichC a b d * ε`. -/
def dichC (a b : ℝ) (d : ℕ) : ℝ := ((mab a b) ^ dichN a b d)⁻¹ * 19 / pqab a b

/-- Variance constant of the small alternative. -/
def dichC' (a b : ℝ) (d : ℕ) : ℝ := 19 * ((mab a b) ^ dichN a b d)⁻¹

/-- Variance threshold of the large alternative. -/
def dichc₀ (a b : ℝ) (d : ℕ) : ℝ := 1 / (16 * Kab a b d)

theorem inv_min_pow_le {a b p : ℝ} (ha : 0 < a) (hb : b < 1) (hap : a ≤ p) (hpb : p ≤ b)
    {k N : ℕ} (hk : k ≤ N) : ((min p (1 - p)) ^ k)⁻¹ ≤ ((mab a b) ^ N)⁻¹ := by
  have hM := mab_pos ha hb
  have hle := mab_le hap hpb
  have hm1 : min p (1 - p) ≤ 1 := (min_le_left _ _).trans (hpb.trans hb.le)
  have hm0 : 0 < min p (1 - p) := hM.trans_le hle
  apply inv_anti₀ (pow_pos hM _)
  calc (mab a b) ^ N ≤ (min p (1 - p)) ^ N := pow_le_pow_left₀ hM.le hle N
    _ ≤ (min p (1 - p)) ^ k := pow_le_pow_of_le_one hm0.le hm1 hk

/-- **Lemmas 3.2 and 3.3 combined, with explicit uniform constants.** For `p ∈ [a, b]` and
a `{0,1}`-valued `f` with `tail_d(f) ≤ ε` there is `J` with `|J| ≤ dichN a b d` such that for
every assignment `z ⊆ J` of `J`, the restriction `f_z` has all influences outside `J` at most
`dichC a b d * ε`, and `Var f_z ≤ dichC' a b d * ε` or `Var f_z ≥ dichc₀ a b d`. -/
theorem dichotomy_uniform {a b : ℝ} (ha : 0 < a) (hb : b < 1) (d : ℕ) :
    ∀ p : ℝ, a ≤ p → p ≤ b → ∀ (n : ℕ) (f : Finset (Fin n) → ℝ), IsBoolean f →
      ∀ ε : ℝ, tailWeight p d f ≤ ε →
        ∃ J : Finset (Fin n), J.card ≤ dichN a b d ∧
          ∀ z, z ⊆ J →
            (∀ i ∉ J, inf p i (restrictTo J z f) ≤ dichC a b d * ε) ∧
            (variance p (restrictTo J z f) ≤ dichC' a b d * ε ∨
              dichc₀ a b d ≤ variance p (restrictTo J z f)) := by
  intro p hap hpb n f hf ε hε
  have hp0 : 0 < p := ha.trans_le hap
  have hp1 : p < 1 := hpb.trans_lt hb
  have hq : 0 < 1 - p := by linarith
  have hP := pqab_pos ha hb (hap.trans hpb)
  have hPle := pqab_le hap hpb
  have hK := K_pos hp0 hp1 d
  have hKle := K_le_Kab ha hb hap hpb d
  have hM := mab_pos ha hb
  have hε0 : 0 ≤ ε := (tailWeight_nonneg d f).trans hε
  obtain ⟨J, hJ, -, hres⟩ := lemma_3_2 hp0 hp1 d hf hε
  have hJN : J.card ≤ dichN a b d := by
    refine Nat.le_floor (hJ.trans ?_)
    calc 8 * K p d * (d + 1) / (p * (1 - p)) ≤ 8 * Kab a b d * (d + 1) / (p * (1 - p)) := by
          gcongr
      _ ≤ 8 * Kab a b d * (d + 1) / pqab a b := by
          have : 0 ≤ Kab a b d := hK.le.trans hKle
          gcongr
  have hinv := inv_min_pow_le ha hb hap hpb hJN
  refine ⟨J, hJN, fun z hz => ⟨fun i hi => ?_, ?_⟩⟩
  · refine (hres z hz i hi).trans ?_
    have h1 : 19 * (1 / (p * (1 - p)) * ε) ≤ 19 * (1 / pqab a b * ε) := by
      gcongr
    have h2 : 0 ≤ 19 * (1 / pqab a b * ε) := by positivity
    calc ((min p (1 - p)) ^ J.card)⁻¹ * (19 * (1 / (p * (1 - p)) * ε))
        ≤ ((mab a b) ^ dichN a b d)⁻¹ * (19 * (1 / pqab a b * ε)) :=
          mul_le_mul hinv h1 (by positivity) (by positivity)
      _ = dichC a b d * ε := by unfold dichC; ring
  · have htail : tailWeight p d (restrictTo J z f) ≤ ((mab a b) ^ dichN a b d)⁻¹ * ε :=
      (tailWeight_restrict_le hp0 hp1 d hz f).trans
        ((mul_le_mul_of_nonneg_left hε (by have := lt_min hp0 hq; positivity)).trans
          (mul_le_mul_of_nonneg_right hinv hε0))
    rcases lemma_3_3 hp0 hp1 d (isBoolean_restrictTo hf J z) htail with h | h
    · left; unfold dichC'; linarith
    · right
      refine le_trans ?_ h
      unfold dichc₀
      gcongr

/-- **Lemmas 3.2 and 3.3 combined, existential form**: there are `N` and positive `C, C', c₀`,
chosen before `p, n, f, ε`, for which the conclusion of `dichotomy_uniform` holds. This is the
form used in the main theorem. -/
theorem dichotomy_main {a b : ℝ} (ha : 0 < a) (hb : b < 1) (d : ℕ) :
    ∃ N : ℕ, ∃ C C' c₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < c₀ ∧
      ∀ p : ℝ, a ≤ p → p ≤ b → ∀ (n : ℕ) (f : Finset (Fin n) → ℝ), IsBoolean f →
        ∀ ε : ℝ, tailWeight p d f ≤ ε →
          ∃ J : Finset (Fin n), J.card ≤ N ∧
            ∀ z, z ⊆ J →
              (∀ i ∉ J, inf p i (restrictTo J z f) ≤ C * ε) ∧
              (variance p (restrictTo J z f) ≤ C' * ε ∨ c₀ ≤ variance p (restrictTo J z f)) := by
  by_cases hab : a ≤ b
  · have hP := pqab_pos ha hb hab
    have hM := mab_pos ha hb
    have hKa : 0 < Kab a b d := (K_pos ha (hab.trans_lt hb) d).trans_le
      (K_le_Kab ha hb le_rfl hab d)
    refine ⟨dichN a b d, dichC a b d, dichC' a b d, dichc₀ a b d, ?_, ?_, ?_,
      dichotomy_uniform ha hb d⟩
    · unfold dichC; positivity
    · unfold dichC'; positivity
    · unfold dichc₀; positivity
  · refine ⟨0, 1, 1, 1, one_pos, one_pos, one_pos, fun p hap hpb => ?_⟩
    exact absurd (hap.trans hpb) hab

end

end
end Boolean.KindlerSafra
