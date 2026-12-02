import Boolean.KindlerSafra.FourthMoment
import Boolean.KindlerSafra.Derivative

/-!
# Kindler–Safra on the p-biased cube: Nisan–Szegedy (Filmus §2)

* `lowPart p d f` is the projection `f^{≤d}` onto the characters of level at most `d`.
* `dichotomy_trivalued` (Lemma 2.1, `B = {-1,0,1}`): a `{-1,0,1}`-valued function of Fourier
  degree `≤ d` has `E h² = 0` or `E h² ≥ 1 / K p d`.
* `nisan_szegedy` (Theorem 2.2): a `{0,1}`-valued function of Fourier degree `≤ d` depends on at
  most `d K(p,d) / (p(1-p))` coordinates; `nisan_szegedy_uniform` gives a bound `Nab a b d`
  uniform for `p ∈ [a, b]`.
## References

* Yuval Filmus, *A simple proof of the Kindler–Safra theorem* (note, 2022).
-/

open Finset

namespace Boolean.KindlerSafra
section
open Boolean.Friedgut

noncomputable section

variable {n : ℕ} {p : ℝ}

/-! ### Linearity of `fhat` and uniqueness of the expansion -/

theorem fhat_sub (f g : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    fhat p (fun x => f x - g x) S = fhat p f S - fhat p g S := by
  simp only [fhat_def, sub_mul, mul_sub, Finset.sum_sub_distrib]

theorem fhat_const (hp0 : 0 < p) (hp1 : p < 1) (c : ℝ) {S : Finset (Fin n)} (hS : S ≠ ∅) :
    fhat p (fun _ => c) S = 0 := by
  have h := chi_orthonormal (n := n) hp0 hp1 ∅ S
  rw [ite_eq_right (Ne.symm hS)] at h
  unfold inner' Boolean.Friedgut.expect at h
  simp only [chi_empty, one_mul] at h
  rw [fhat_def]
  have : ∑ x : Finset (Fin n), pointMass p x * (c * chi p S x) =
      c * ∑ x : Finset (Fin n), pointMass p x * chi p S x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [this, h, mul_zero]

/-- Functions with the same Fourier coefficients are equal. -/
theorem eq_of_fhat_eq (hp0 : 0 < p) (hp1 : p < 1) {f g : Finset (Fin n) → ℝ}
    (h : ∀ S, fhat p f S = fhat p g S) : f = g := by
  funext x
  rw [expansion hp0 hp1 f x, expansion hp0 hp1 g x]
  simp_rw [h]

theorem expect_le_one {f : Finset (Fin n) → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hf : ∀ x, f x ≤ 1) : Boolean.Friedgut.expect p f ≤ 1 := by
  unfold Boolean.Friedgut.expect
  calc ∑ x, pointMass p x * f x ≤ ∑ x, pointMass p x * 1 :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hf x) (pointMass_pos hp0 hp1 x).le
    _ = 1 := by simp [sum_pointMass]

theorem expect_nonneg {f : Finset (Fin n) → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ Boolean.Friedgut.expect p f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (pointMass_pos hp0 hp1 x).le (hf x)

theorem expect_sq_le_one_of_isBoolean {f : Finset (Fin n) → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hf : IsBoolean f) : Boolean.Friedgut.expect p (fun x => f x ^ 2) ≤ 1 :=
  expect_le_one hp0 hp1 fun x => by rcases hf x with h | h <;> rw [h] <;> norm_num

/-! ### The low-degree part -/

/-- The projection `f^{≤d}` onto the characters of level at most `d`. -/
def lowPart (p : ℝ) (d : ℕ) (f : Finset (Fin n) → ℝ) (x : Finset (Fin n)) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card ≤ d), fhat p f S * chi p S x

theorem fhat_lowPart (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) (f : Finset (Fin n) → ℝ)
    (T : Finset (Fin n)) :
    fhat p (lowPart p d f) T = if T.card ≤ d then fhat p f T else 0 := by
  rw [fhat_def]
  simp_rw [lowPart, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ S, ∑ x, pointMass p x * (fhat p f S * chi p S x * chi p T x) =
      if S = T then fhat p f S else 0 := by
    intro S
    have := chi_orthonormal (n := n) hp0 hp1 S T
    unfold inner' Boolean.Friedgut.expect at this
    have e : ∑ x, pointMass p x * (fhat p f S * chi p S x * chi p T x) =
        fhat p f S * ∑ x, pointMass p x * (chi p S x * chi p T x) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [e, this]; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun S _ => h S, Finset.sum_ite_eq']
  simp

theorem lowPart_degree (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) (f : Finset (Fin n) → ℝ) :
    ∀ S : Finset (Fin n), d < S.card → fhat p (lowPart p d f) S = 0 := by
  intro S hS
  rw [fhat_lowPart hp0 hp1, ite_eq_right (by omega)]

theorem expect_sq_lowPart (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) (f : Finset (Fin n) → ℝ) :
    Boolean.Friedgut.expect p (fun x => lowPart p d f x ^ 2) =
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card ≤ d), fhat p f S ^ 2 := by
  rw [parseval hp0 hp1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fhat_lowPart hp0 hp1]
  split_ifs <;> simp

/-- `E f² = ‖f^{≤d}‖² + tail_d(f)`. -/
theorem expect_sq_eq_lowPart_add_tail (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ)
    (f : Finset (Fin n) → ℝ) :
    Boolean.Friedgut.expect p (fun x => f x ^ 2) =
      Boolean.Friedgut.expect p (fun x => lowPart p d f x ^ 2) + tailWeight p d f := by
  rw [expect_sq_lowPart hp0 hp1, parseval hp0 hp1, tailWeight]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun S : Finset (Fin n) => S.card ≤ d)]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext S; simp

/-- The high part `f - f^{≤d}` has squared norm `tail_d(f)`. -/
theorem expect_sq_highPart (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) (f : Finset (Fin n) → ℝ) :
    Boolean.Friedgut.expect p (fun x => (f x - lowPart p d f x) ^ 2) = tailWeight p d f := by
  rw [parseval hp0 hp1, tailWeight, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fhat_sub, fhat_lowPart hp0 hp1]
  by_cases h : S.card ≤ d
  · rw [ite_eq_left h, ite_eq_right (by omega)]; simp
  · rw [ite_eq_right h, ite_eq_left (by omega)]; simp

theorem expect_sq_lowPart_le (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) (f : Finset (Fin n) → ℝ) :
    Boolean.Friedgut.expect p (fun x => lowPart p d f x ^ 2) ≤ Boolean.Friedgut.expect p (fun x => f x ^ 2) := by
  rw [expect_sq_eq_lowPart_add_tail hp0 hp1 d f]
  have : 0 ≤ tailWeight p d f := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-! ### Lemma 2.1 -/

/-- `h` takes only the values `-1`, `0` and `1`. -/
def IsTrivalued (h : Finset (Fin n) → ℝ) : Prop := ∀ x, h x = -1 ∨ h x = 0 ∨ h x = 1

theorem IsTrivalued.pow_four {h : Finset (Fin n) → ℝ} (hh : IsTrivalued h) (x : Finset (Fin n)) :
    h x ^ 4 = h x ^ 2 := by
  rcases hh x with e | e | e <;> rw [e] <;> norm_num

theorem IsBoolean.isTrivalued {f : Finset (Fin n) → ℝ} (hf : IsBoolean f) : IsTrivalued f :=
  fun x => by rcases hf x with e | e <;> simp [e]

theorem isTrivalued_deriv' {f : Finset (Fin n) → ℝ} (hf : IsBoolean f) (i : Fin n) :
    IsTrivalued (deriv' i f) := by
  intro x
  unfold deriv'
  rcases hf (insert i x) with e1 | e1 <;> rcases hf (x.erase i) with e2 | e2 <;>
    rw [e1, e2] <;> norm_num

theorem K_pos (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) : 0 < K p d := by
  unfold K; have := rho_pos hp0 hp1; positivity

/-- **Lemma 2.1** for `B = {-1, 0, 1}`: either `E h² = 0` or `E h² ≥ 1/K(p,d)`. -/
theorem dichotomy_trivalued (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) {h : Finset (Fin n) → ℝ}
    (hh : IsTrivalued h) (hd : ∀ S : Finset (Fin n), d < S.card → fhat p h S = 0) :
    Boolean.Friedgut.expect p (fun x => h x ^ 2) = 0 ∨ 1 ≤ K p d * Boolean.Friedgut.expect p (fun x => h x ^ 2) := by
  have h4 := fourth_moment p hp0 hp1 d h hd
  simp_rw [hh.pow_four] at h4
  set e := Boolean.Friedgut.expect p (fun x => h x ^ 2)
  have he : 0 ≤ e := expect_nonneg hp0 hp1 fun x => sq_nonneg _
  rcases he.eq_or_lt with h0 | hpos
  · exact Or.inl h0.symm
  · right
    have : e * 1 ≤ e * (K p d * e) := by nlinarith
    exact le_of_mul_le_mul_left this hpos

/-! ### Theorem 2.2 (Nisan–Szegedy) -/

theorem deriv'_eq_zero_of_inf_eq_zero (hp0 : 0 < p) (hp1 : p < 1) {i : Fin n}
    {f : Finset (Fin n) → ℝ} (h : inf p i f = 0) (x : Finset (Fin n)) : deriv' i f x = 0 := by
  unfold inf Boolean.Friedgut.expect at h
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
    mul_nonneg (pointMass_pos hp0 hp1 y).le (sq_nonneg (deriv' i f y)))).mp h x (mem_univ _)
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 (pointMass_pos hp0 hp1 x).ne'
  · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1

theorem inf_nonneg (hp0 : 0 < p) (hp1 : p < 1) (i : Fin n) (f : Finset (Fin n) → ℝ) :
    0 ≤ inf p i f :=
  expect_nonneg hp0 hp1 fun _ => sq_nonneg _

/-- A function all of whose derivatives outside `J` vanish depends only on `J`. -/
theorem dependsOn_of_deriv'_eq_zero {J : Finset (Fin n)} {f : Finset (Fin n) → ℝ}
    (h : ∀ i ∉ J, ∀ x, deriv' i f x = 0) : Boolean.Friedgut.DependsOn J f := by
  have key : ∀ s : Finset (Fin n), ∀ x : Finset (Fin n), x \ J = s → f x = f (x ∩ J) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x hx
      have : x ⊆ J := Finset.sdiff_eq_empty_iff_subset.mp hx
      rw [Finset.inter_eq_left.mpr this]
    | insert a s ha ih =>
      intro x hx
      have haxJ : a ∈ x \ J := hx ▸ mem_insert_self a s
      have hax : a ∈ x := (mem_sdiff.mp haxJ).1
      have haJ : a ∉ J := (mem_sdiff.mp haxJ).2
      have h1 := h a haJ (x.erase a)
      unfold deriv' at h1
      rw [Finset.insert_erase hax, Finset.erase_idem] at h1
      have h2 : x.erase a \ J = s := by
        rw [Finset.erase_sdiff_comm, hx, Finset.erase_insert ha]
      have h3 : x.erase a ∩ J = x ∩ J := by
        ext j; simp only [mem_inter, mem_erase]
        constructor
        · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
        · rintro ⟨h, h'⟩; exact ⟨⟨fun e => haJ (e ▸ h'), h⟩, h'⟩
      rw [sub_eq_zero.mp h1, ih _ h2, h3]
  intro x y hxy
  have : x ∩ J = y ∩ J := by
    ext j; simp only [mem_inter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(hxy j h2).mp h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(hxy j h2).mpr h1, h2⟩
  rw [key _ x rfl, key _ y rfl, this]

theorem deriv'_degree_le (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) (i : Fin n)
    (f : Finset (Fin n) → ℝ) (hd : ∀ S : Finset (Fin n), d < S.card → fhat p f S = 0) :
    ∀ S : Finset (Fin n), d < S.card → fhat p (deriv' i f) S = 0 :=
  fun S hS => deriv'_degree hp0 hp1 d i f hd S (by omega)

/-- Counting coordinates of large weight: if `v ≥ 0` and every `i ∈ J` has `v i ≥ θ`, then
`|J| θ ≤ ∑_i v i` (used with `v i = Inf_i g`). -/
theorem card_mul_le_sum_inf {θ : ℝ} {J : Finset (Fin n)}
    {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (hJ : ∀ i ∈ J, θ ≤ v i) :
    (J.card : ℝ) * θ ≤ ∑ i, v i := by
  calc (J.card : ℝ) * θ = ∑ _i ∈ J, θ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ J, v i := Finset.sum_le_sum hJ
    _ ≤ ∑ i, v i := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hv i

/-- **Theorem 2.2 (Nisan–Szegedy)**, p-biased: a `{0,1}`-valued function of Fourier degree at
most `d` depends on at most `d K(p,d) / (p(1-p))` coordinates. -/
theorem nisan_szegedy (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) {f : Finset (Fin n) → ℝ}
    (hf : IsBoolean f) (hd : ∀ S : Finset (Fin n), d < S.card → fhat p f S = 0) :
    ∃ J : Finset (Fin n), (J.card : ℝ) ≤ d * K p d / (p * (1 - p)) ∧ Boolean.Friedgut.DependsOn J f := by
  have hq : 0 < 1 - p := by linarith
  have hK := K_pos hp0 hp1 d
  refine ⟨univ.filter (fun i => inf p i f ≠ 0), ?_, ?_⟩
  · have hlow : ∀ i ∈ univ.filter (fun i => inf p i f ≠ 0), (K p d)⁻¹ ≤ inf p i f := by
      intro i hi
      have hne : inf p i f ≠ 0 := (mem_filter.mp hi).2
      rcases dichotomy_trivalued hp0 hp1 d (isTrivalued_deriv' hf i)
        (deriv'_degree_le hp0 hp1 d i f hd) with h0 | h1
      · exact absurd h0 hne
      · rw [inv_le_iff_one_le_mul₀ hK, mul_comm]; exact h1
    have hc := card_mul_le_sum_inf (fun i => inf_nonneg hp0 hp1 i f) hlow
    have hs := sum_inf_le hp0 hp1 d f hd
    rw [← parseval hp0 hp1] at hs
    have he := expect_sq_le_one_of_isBoolean hp0 hp1 hf
    have hd0 : (0 : ℝ) ≤ d / (p * (1 - p)) := by positivity
    have h2 : ∑ i, inf p i f ≤ d / (p * (1 - p)) := by
      calc ∑ i, inf p i f ≤ d / (p * (1 - p)) * Boolean.Friedgut.expect p (fun x => f x ^ 2) := hs
        _ ≤ d / (p * (1 - p)) * 1 := mul_le_mul_of_nonneg_left he hd0
        _ = _ := mul_one _
    have h3 : (_ : ℝ) * (K p d)⁻¹ ≤ d / (p * (1 - p)) := hc.trans h2
    rw [← div_eq_mul_inv, div_le_iff₀ hK] at h3
    calc _ ≤ d / (p * (1 - p)) * K p d := h3
      _ = _ := by ring
  · refine dependsOn_of_deriv'_eq_zero fun i hi x => ?_
    have : inf p i f = 0 := by
      by_contra hne; exact hi (mem_filter.mpr ⟨mem_univ _, hne⟩)
    exact deriv'_eq_zero_of_inf_eq_zero hp0 hp1 this x

/-! ### Uniform constants on `p ∈ [a, b]` -/

/-- Lower bound for `p(1-p)` on `[a, b]`. -/
def pqab (a b : ℝ) : ℝ := min (a * (1 - a)) (b * (1 - b))

/-- Lower bound for `min p (1-p)` on `[a, b]`. -/
def mab (a b : ℝ) : ℝ := min a (1 - b)

theorem pqab_pos {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a ≤ b) : 0 < pqab a b :=
  lt_min (mul_pos ha (by linarith)) (mul_pos (ha.trans_le hab) (by linarith))

theorem pqab_le {a b p : ℝ} (hap : a ≤ p) (hpb : p ≤ b) : pqab a b ≤ p * (1 - p) :=
  le_mul_one_sub_min hap hpb

theorem mab_pos {a b : ℝ} (ha : 0 < a) (hb : b < 1) : 0 < mab a b :=
  lt_min ha (by linarith)

theorem mab_le {a b p : ℝ} (hap : a ≤ p) (hpb : p ≤ b) : mab a b ≤ min p (1 - p) :=
  min_le_min hap (by linarith)

/-- The uniform Nisan–Szegedy junta size `⌊d K_{a,b}(d) / pq_{a,b}⌋` on `[a, b]`. -/
def Nab (a b : ℝ) (d : ℕ) : ℕ := ⌊d * Kab a b d / pqab a b⌋₊

/-- **Theorem 2.2 (Nisan–Szegedy), uniform on `p ∈ [a, b]`**: for every `p ∈ [a, b]`, a
`{0,1}`-valued function of Fourier degree at most `d` depends on at most `Nab a b d`
coordinates. -/
theorem nisan_szegedy_uniform {a b : ℝ} (ha : 0 < a) (hb : b < 1) (d : ℕ) :
    ∀ p : ℝ, a ≤ p → p ≤ b → ∀ (n : ℕ) (f : Finset (Fin n) → ℝ), IsBoolean f →
      (∀ S : Finset (Fin n), d < S.card → fhat p f S = 0) → DependsOnAtMost (Nab a b d) f := by
  intro p hap hpb n f hf hd
  have hp0 : 0 < p := ha.trans_le hap
  have hp1 : p < 1 := hpb.trans_lt hb
  have hq : 0 < 1 - p := by linarith
  obtain ⟨J, hJ, hdep⟩ := nisan_szegedy hp0 hp1 d hf hd
  refine ⟨J, Nat.le_floor ?_, hdep⟩
  have hm := pqab_pos ha hb (hap.trans hpb)
  have hK := K_pos hp0 hp1 d
  refine hJ.trans ?_
  calc (d : ℝ) * K p d / (p * (1 - p)) ≤ d * Kab a b d / (p * (1 - p)) := by
        gcongr; exact K_le_Kab ha hb hap hpb d
    _ ≤ d * Kab a b d / pqab a b := by
        gcongr
        · exact mul_nonneg (Nat.cast_nonneg _) (hK.le.trans (K_le_Kab ha hb hap hpb d))
        · exact pqab_le hap hpb

end

end
end Boolean.KindlerSafra
