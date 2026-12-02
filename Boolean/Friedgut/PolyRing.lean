import Boolean.Friedgut.Basics
import Boolean.Friedgut.Interpolation
import Mathlib

/-!
# Friedgut: the polynomial-ring step (Claims 2.3, 2.4 and equation (8))

The `X`-deformed matrix `D(X)_{S,T} = ∏_i d([i ∈ S], [i ∈ T])` (`D`), where, writing `0`/`1` for
false/true, `d(0,0) = (q-p)/q + (p/q) X`, `d(0,1) = p/q - (p/q) X`, `d(1,0) = 1 - X` and
`d(1,1) = X` (rows `S`, columns `T`; at `X = 0` it is `pseudoA`). It is a polynomial matrix
with `X^{|S ∩ T|} ∣ D_{S,T}` (Claim 2.4), the characters are its eigenvectors with eigenvalue
`λ_U(X) = ((-p/q)(1 - X/p))^{|U|}`, and for a `t`-intersecting family the quadratic form is
divisible by `X^t` (Claim 2.3). Extracting coefficients gives equation (8),
`∑_U (-p/q)^{|U|} C(|U|,m) f̂(U)² = 0` for `m < t` (`eq8`), and expanding a polynomial `Q` of
degree `< t` in the binomial basis gives `∑_U (-p/q)^{|U|} Q(|U|) f̂(U)² = 0` (`eq_poly`).
## References

* Ehud Friedgut, *On the measure of intersecting families, uniqueness and stability*,
  Combinatorica 28 (2008).
-/

open Finset Polynomial

namespace Boolean.Friedgut

noncomputable section

variable {n : ℕ} {p : ℝ}

/-- The deformed matrix `D(x)` at a real parameter `x`. -/
def Dr (p x : ℝ) (S T : Finset (Fin n)) : ℝ :=
  ∏ i, (if i ∈ S then (if i ∈ T then x else 1 - x)
    else (if i ∈ T then p / (1 - p) - p / (1 - p) * x else ((1 - p) - p) / (1 - p) + p / (1 - p) * x))

/-- The `X`-deformed matrix with polynomial entries. -/
def D (p : ℝ) (S T : Finset (Fin n)) : Polynomial ℝ :=
  ∏ i, (if i ∈ S then (if i ∈ T then X else 1 - X)
    else (if i ∈ T then C (p / (1 - p)) - C (p / (1 - p)) * X
      else C (((1 - p) - p) / (1 - p)) + C (p / (1 - p)) * X))

theorem eval_D (x : ℝ) (S T : Finset (Fin n)) : (D p S T).eval x = Dr p x S T := by
  unfold D Dr
  rw [eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem D_zero (S T : Finset (Fin n)) : (D p S T).eval 0 = pseudoA p S T := by
  rw [eval_D]; unfold Dr pseudoA
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- Claim 2.4: `X^{|S ∩ T|}` divides `D_{S,T}`, since each coordinate of `S ∩ T` contributes
the factor `X`. -/
theorem X_pow_card_inter_dvd_D (S T : Finset (Fin n)) :
    (X : Polynomial ℝ) ^ (S ∩ T).card ∣ D p S T := by
  have h1 : (X : Polynomial ℝ) ^ (S ∩ T).card
      = ∏ i : Fin n, (if i ∈ S ∩ T then (X : Polynomial ℝ) else 1) := by
    rw [← Finset.prod_filter]
    have : (Finset.univ.filter fun i => i ∈ S ∩ T) = S ∩ T := by ext; simp
    rw [this, Finset.prod_const]
  rw [h1]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]

theorem X_pow_dvd_D {t : ℕ} {S T : Finset (Fin n)} (h : t ≤ (S ∩ T).card) :
    (X : Polynomial ℝ) ^ t ∣ D p S T :=
  (pow_dvd_pow _ h).trans (X_pow_card_inter_dvd_D S T)

/-- The eigenvalue `λ_U(x) = ((-p/q)(1 - x/p))^{|U|}`. -/
def lam (p x : ℝ) (U : Finset (Fin n)) : ℝ := ((-p / (1 - p)) * (1 - x / p)) ^ U.card

/-- The eigenvalue `λ_U(X)` as a polynomial in `X`. -/
def lamPoly (p : ℝ) (U : Finset (Fin n)) : Polynomial ℝ :=
  (C (-p / (1 - p)) * (1 - C (1 / p) * X)) ^ U.card

theorem eval_lamPoly (x : ℝ) (U : Finset (Fin n)) : (lamPoly p U).eval x = lam p x U := by
  simp [lamPoly, lam, eval_pow]
  congr 2; ring

theorem eigen_real (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) (S U : Finset (Fin n)) :
    ∑ T, Dr p x S T * chi p U T = lam p x U * chi p U S := by
  have hq : 0 < 1 - p := by linarith
  have hc := cross_aux hp0 hp1
  obtain ⟨h1, h2, h3⟩ := sqrt_aux hp0 hp1
  have key : ∀ T : Finset (Fin n), Dr p x S T * chi p U T =
      ∏ i, (if i ∈ T then
          (if i ∈ S then x else p / (1 - p) - p / (1 - p) * x) *
            (if i ∈ U then -Real.sqrt ((1 - p) / p) else 1)
        else (if i ∈ S then 1 - x else ((1 - p) - p) / (1 - p) + p / (1 - p) * x) *
            (if i ∈ U then Real.sqrt (p / (1 - p)) else 1)) := by
    intro T
    rw [Dr, chi_eq_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hx : i ∈ T <;> by_cases hS : i ∈ S <;> by_cases hU : i ∈ U <;> simp [hx, hS, hU]
  simp_rw [key]
  rw [sum_cube_prod, lam, ← prod_ite_mem_const U ((-p / (1 - p)) * (1 - x / p)), chi_eq_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  generalize Real.sqrt (p / (1 - p)) = s at hc h1 h2 h3 ⊢
  generalize Real.sqrt ((1 - p) / p) = r at hc h1 h2 h3 ⊢
  have hr : r = (1 - p) / p * s := by
    field_simp; linarith
  subst hr
  by_cases hS : i ∈ S <;> by_cases hU : i ∈ U <;> simp [hS, hU]
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring

theorem quadratic_real (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) (f : Finset (Fin n) → ℝ) :
    ∑ S, ∑ T, pointMass p S * f S * f T * Dr p x S T =
      ∑ U, lam p x U * fhat p f U ^ 2 := by
  have step : ∀ S : Finset (Fin n), ∑ T, pointMass p S * f S * f T * Dr p x S T =
      ∑ U, lam p x U * fhat p f U * (pointMass p S * f S * chi p U S) := by
    intro S
    have h1 : ∀ T, pointMass p S * f S * f T * Dr p x S T =
        ∑ U, (pointMass p S * f S) * (fhat p f U * (Dr p x S T * chi p U T)) := by
      intro T
      conv_lhs => rw [expansion hp0 hp1 f T]
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun U _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, eigen_real hp0 hp1]
    ring
  simp_rw [step]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [← Finset.mul_sum, ← fhat_eq_sum]
  ring

/-- The quadratic form as a polynomial identity in `X`. -/
theorem quadratic_poly (hp0 : 0 < p) (hp1 : p < 1) (f : Finset (Fin n) → ℝ) :
    ∑ S, ∑ T, C (pointMass p S * f S * f T) * D p S T =
      ∑ U, C (fhat p f U ^ 2) * lamPoly p U := by
  apply Polynomial.funext
  intro x
  simp only [eval_finsetSum, eval_mul, eval_C, eval_D, eval_lamPoly]
  rw [quadratic_real hp0 hp1 x f]
  refine Finset.sum_congr rfl fun U _ => ?_
  ring

/-- Claim 2.3: for a `t`-intersecting family, `X^t` divides the quadratic form
`∑_{S,T} μ_p(S) 1_F(S) 1_F(T) D_{S,T}`. -/
theorem X_pow_dvd_quadratic {t : ℕ} {F : Finset (Finset (Fin n))} (hF : IsTIntersecting t F) :
    (X : Polynomial ℝ) ^ t ∣ ∑ S, ∑ T, C (pointMass p S * indicator' F S * indicator' F T) * D p S T := by
  refine Finset.dvd_sum fun S _ => Finset.dvd_sum fun T _ => ?_
  by_cases hS : S ∈ F
  · by_cases hT : T ∈ F
    · exact Dvd.dvd.mul_left (X_pow_dvd_D (hF S hS T hT)) _
    · simp [indicator', hT]
  · simp [indicator', hS]

theorem coeff_lamPoly (U : Finset (Fin n)) (m : ℕ) :
    (lamPoly p U).coeff m = (-p / (1 - p)) ^ U.card * (U.card.choose m : ℝ) * (-1 / p) ^ m := by
  have h : lamPoly p U = C ((-p / (1 - p)) ^ U.card) *
      ((1 + X : Polynomial ℝ) ^ U.card).comp (C (-(1 / p)) * X) := by
    unfold lamPoly
    rw [mul_pow, map_pow, pow_comp]
    congr 2
    simp only [add_comp, one_comp, X_comp, map_neg]
    ring
  rw [h, coeff_C_mul, comp_C_mul_X_coeff, coeff_one_add_X_pow]
  have : (-(1 / p)) = -1 / p := by ring
  rw [this]; ring

/-- Equation (8): for `m < t` and `F` `t`-intersecting,
`∑_U (-p/q)^{|U|} C(|U|, m) f̂(U)² = 0`. -/
theorem eq8 (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsTIntersecting t F) {m : ℕ} (hm : m < t) :
    ∑ U : Finset (Fin n), (-p / (1 - p)) ^ U.card * (U.card.choose m : ℝ) *
      fhat p (indicator' F) U ^ 2 = 0 := by
  have hd := X_pow_dvd_quadratic (p := p) hF
  rw [quadratic_poly hp0 hp1] at hd
  have h0 := (Polynomial.X_pow_dvd_iff.1 hd) m hm
  simp only [finsetSum_coeff, coeff_C_mul, coeff_lamPoly] at h0
  have hne : (-1 / p) ^ m ≠ 0 := pow_ne_zero _ (by have : 0 < p := hp0; positivity)
  have : (-1 / p) ^ m * ∑ U : Finset (Fin n), (-p / (1 - p)) ^ U.card * (U.card.choose m : ℝ) *
      fhat p (indicator' F) U ^ 2 = 0 := by
    rw [Finset.mul_sum, ← h0]
    exact Finset.sum_congr rfl fun U _ => by ring
  exact (mul_eq_zero.1 this).resolve_left hne

/-! ### Newton basis -/

/-- The binomial polynomial `x ↦ C(x, m)`. -/
def choosePoly (m : ℕ) : Polynomial ℝ := C (1 / (m.factorial : ℝ)) * descPochhammer ℝ m

theorem choosePoly_eval (m s : ℕ) : (choosePoly m).eval (s : ℝ) = (s.choose m : ℝ) := by
  unfold choosePoly
  rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem choosePoly_natDegree (m : ℕ) : (choosePoly m).natDegree = m := by
  unfold choosePoly
  rw [natDegree_C_mul (by positivity), descPochhammer_natDegree]

theorem choosePoly_coeff_self (m : ℕ) : (choosePoly m).coeff m = 1 / (m.factorial : ℝ) := by
  unfold choosePoly
  rw [coeff_C_mul]
  have := (monic_descPochhammer ℝ m).coeff_natDegree
  rw [descPochhammer_natDegree] at this
  rw [this, mul_one]

theorem exists_newton : ∀ (k : ℕ) (Q : Polynomial ℝ), Q.degree < k →
    ∃ c : ℕ → ℝ, Q = ∑ m ∈ range k, C (c m) * choosePoly m := by
  intro k
  induction k with
  | zero =>
    intro Q hQ
    refine ⟨fun _ => 0, ?_⟩
    have : Q = 0 := by
      rw [← Polynomial.degree_eq_bot]
      simpa using hQ
    simp [this]
  | succ k ih =>
    intro Q hQ
    set a : ℝ := Q.coeff k * k.factorial with ha
    have hdeg : (Q - C a * choosePoly k).degree < k := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro N hN
      rw [coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le hN with rfl | hN'
      · rw [choosePoly_coeff_self, ha]
        have : (k.factorial : ℝ) ≠ 0 := by positivity
        field_simp
        ring
      · have h1 : Q.coeff N = 0 :=
          (Polynomial.degree_lt_iff_coeff_zero Q (k + 1)).1 hQ N (by exact_mod_cast hN')
        have h2 : (choosePoly k).coeff N = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [choosePoly_natDegree]; exact hN')
        rw [h1, h2]; ring
    obtain ⟨c, hc⟩ := ih _ hdeg
    refine ⟨fun m => if m = k then a else c m, ?_⟩
    rw [sum_range_succ]
    have : ∑ m ∈ range k, C (if m = k then a else c m) * choosePoly m
        = ∑ m ∈ range k, C (c m) * choosePoly m :=
      Finset.sum_congr rfl fun m hm => by
        simp [show m ≠ k by have := Finset.mem_range.1 hm; omega]
    rw [this, ← hc]
    simp

/-- For `Q` of degree at most `t - 1` and `F` `t`-intersecting,
`∑_U (-p/q)^{|U|} Q(|U|) f̂(U)² = 0` with `f = 1_F`; this follows from `eq8` by expanding `Q`
in the binomial basis `choosePoly`. -/
theorem eq_poly (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} (ht : 1 ≤ t)
    {F : Finset (Finset (Fin n))} (hF : IsTIntersecting t F)
    (Q : Polynomial ℝ) (hQ : Q.natDegree ≤ t - 1) :
    ∑ U : Finset (Fin n), (-p / (1 - p)) ^ U.card * Q.eval (U.card : ℝ) *
      fhat p (indicator' F) U ^ 2 = 0 := by
  have hdeg : Q.degree < t := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    exact_mod_cast (by omega : Q.natDegree < t)
  obtain ⟨c, hc⟩ := exists_newton t Q hdeg
  have hev : ∀ s : ℕ, Q.eval (s : ℝ) = ∑ m ∈ range t, c m * (s.choose m : ℝ) := by
    intro s
    rw [hc]
    simp [eval_finsetSum, choosePoly_eval]
  simp_rw [hev, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm => ?_
  have := eq8 hp0 hp1 hF (Finset.mem_range.1 hm)
  rw [← mul_zero (c m), ← this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun U _ => by ring

end

end Boolean.Friedgut
