import Boolean.Friedgut.Defs

/-!
# Friedgut: `μ_p` Fourier analysis and the pseudo-disjointness matrix

The basic Fourier analysis of the `p`-biased cube used in Friedgut, *On the measure of intersecting
families, uniqueness and stability* (Combinatorica 2008): orthonormality of the skewed characters
`χ_S` (`chi_orthonormal`), the Fourier expansion and Parseval's identity (`expansion`, `parseval`).
Then the pseudo-disjointness matrix `A^{(n)}` of Lemma 2.2 (`pseudoA`): it vanishes on intersecting
pairs, has the characters as eigenvectors with eigenvalues `(-p/q)^{|U|}` (`pseudoA_eigen`), and
hence `∑_U (-p/q)^{|U|} f̂(U)² = 0` for the indicator `f` of an intersecting family
(`sum_eigen_fhat_indicator_eq_zero`).
-/

open Finset

namespace Boolean.Friedgut

noncomputable section

variable {n : ℕ}

/-- Product-over-coordinates summation over the cube. -/
theorem sum_cube_prod (a b : Fin n → ℝ) :
    ∑ x : Finset (Fin n), ∏ i, (if i ∈ x then b i else a i) = ∏ i, (a i + b i) := by
  have h := Finset.prod_add b a (Finset.univ : Finset (Fin n))
  rw [Finset.powerset_univ] at h
  have h2 : ∏ i, (a i + b i) = ∏ i, (b i + a i) := by
    refine Finset.prod_congr rfl fun i _ => add_comm _ _
  rw [h2, h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_ite]
  have e1 : (Finset.univ.filter fun i => i ∈ x) = x := by ext; simp
  have e2 : (Finset.univ.filter fun i => ¬ i ∈ x) = Finset.univ \ x := by ext; simp
  rw [e1, e2]

theorem pointMass_eq_prod (p : ℝ) (x : Finset (Fin n)) :
    pointMass p x = ∏ i, (if i ∈ x then p else 1 - p) := by
  rw [Finset.prod_ite]
  have e1 : (Finset.univ.filter fun i => i ∈ x) = x := by ext; simp
  have e2 : (Finset.univ.filter fun i => ¬ i ∈ x) = Finset.univ \ x := by ext; simp
  rw [e1, e2, Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [pointMass]

theorem chi_eq_prod (p : ℝ) (S x : Finset (Fin n)) :
    chi p S x = ∏ i, (if i ∈ S then
      (if i ∈ x then -Real.sqrt ((1 - p) / p) else Real.sqrt (p / (1 - p))) else 1) := by
  rw [chi, ← Finset.prod_filter]
  congr 1
  ext; simp

theorem sum_pointMass (p : ℝ) : ∑ x : Finset (Fin n), pointMass p x = 1 := by
  simp_rw [pointMass_eq_prod]
  rw [sum_cube_prod (fun _ => 1 - p) (fun _ => p)]
  simp


section ortho

variable {p : ℝ}

theorem sqrt_aux (hp0 : 0 < p) (hp1 : p < 1) :
    Real.sqrt (p / (1 - p)) * Real.sqrt ((1 - p) / p) = 1 ∧
    Real.sqrt (p / (1 - p)) * Real.sqrt (p / (1 - p)) = p / (1 - p) ∧
    Real.sqrt ((1 - p) / p) * Real.sqrt ((1 - p) / p) = (1 - p) / p := by
  have hq : 0 < 1 - p := by linarith
  refine ⟨?_, Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)⟩
  rw [← Real.sqrt_mul (by positivity)]
  have : p / (1 - p) * ((1 - p) / p) = 1 := by field_simp
  rw [this, Real.sqrt_one]

theorem cross_aux (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * Real.sqrt (p / (1 - p)) - p * Real.sqrt ((1 - p) / p) = 0 := by
  obtain ⟨h1, h2, h3⟩ := sqrt_aux hp0 hp1
  have hq : 0 < 1 - p := by linarith
  set s := Real.sqrt (p / (1 - p))
  set r := Real.sqrt ((1 - p) / p)
  have : (1 - p) * s = p * r := by
    calc (1 - p) * s = (1 - p) * s * (s * r) := by rw [h1]; ring
      _ = ((1 - p) * (s * s)) * r := by ring
      _ = p * r := by rw [h2]; field_simp
  linarith

/-- The skewed characters are orthonormal for `μ_p` when `0 < p < 1`. -/
theorem chi_orthonormal (hp0 : 0 < p) (hp1 : p < 1) (S T : Finset (Fin n)) :
    inner' p (chi p S) (chi p T) = if S = T then 1 else 0 := by
  obtain ⟨h1, h2, h3⟩ := sqrt_aux hp0 hp1
  have hq : 0 < 1 - p := by linarith
  have key : ∀ x : Finset (Fin n), pointMass p x * (chi p S x * chi p T x) =
      ∏ i, (if i ∈ x then
          p * (if i ∈ S then -Real.sqrt ((1 - p) / p) else 1) *
            (if i ∈ T then -Real.sqrt ((1 - p) / p) else 1)
        else (1 - p) * (if i ∈ S then Real.sqrt (p / (1 - p)) else 1) *
            (if i ∈ T then Real.sqrt (p / (1 - p)) else 1)) := by
    intro x
    rw [pointMass_eq_prod, chi_eq_prod, chi_eq_prod, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hx : i ∈ x <;> by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hx, hS, hT] <;> ring
  unfold inner' expect
  simp_rw [key]
  rw [sum_cube_prod]
  have fac : ∀ i : Fin n, ((1 - p) * (if i ∈ S then Real.sqrt (p / (1 - p)) else 1) *
            (if i ∈ T then Real.sqrt (p / (1 - p)) else 1) +
      p * (if i ∈ S then -Real.sqrt ((1 - p) / p) else 1) *
            (if i ∈ T then -Real.sqrt ((1 - p) / p) else 1)) =
      if i ∈ S then (if i ∈ T then 1 else 0) else (if i ∈ T then 0 else 1) := by
    intro i
    have hc := cross_aux hp0 hp1
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]
    · rw [mul_assoc, mul_assoc, h2, h3]; field_simp; ring
    · linarith
    · linarith
  simp_rw [fac]
  by_cases hST : S = T
  · subst hST
    simp only [ite_true]
    exact Finset.prod_eq_one (fun i _ => by by_cases h : i ∈ S <;> simp [h])
  · rw [ite_eq_right hST]
    obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra hcon
      push Not at hcon
      exact hST (Finset.ext hcon)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT] at hi ⊢

end ortho

section expansion

variable {p : ℝ}

theorem chi_empty (x : Finset (Fin n)) : chi p ∅ x = 1 := by simp [chi]

theorem fhat_empty (f : Finset (Fin n) → ℝ) : fhat p f ∅ = expect p f := by
  simp [fhat, inner', chi_empty]

theorem pointMass_pos (hp0 : 0 < p) (hp1 : p < 1) (x : Finset (Fin n)) : 0 < pointMass p x := by
  have : 0 < 1 - p := by linarith
  unfold pointMass; positivity

/-- Orthonormal columns give orthonormal rows: `∑_S χ_S(y) χ_S(x) = δ / μ_p(x)`, in the form
`μ_p(y) * f y * ∑_S χ_S(y) χ_S(x) = if y = x then f x else 0`. -/
theorem sum_chi_mul (hp0 : 0 < p) (hp1 : p < 1) (f : Finset (Fin n) → ℝ) (x y : Finset (Fin n)) :
    pointMass p y * f y * ∑ S, chi p S y * chi p S x = if y = x then f x else 0 := by
  let M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
    fun x S => Real.sqrt (pointMass p x) * chi p S x
  have hMtM : M.transpose * M = 1 := by
    ext S T
    rw [Matrix.mul_apply, Matrix.one_apply]
    have : ∑ z, M.transpose S z * M z T = inner' p (chi p S) (chi p T) := by
      unfold inner' expect
      refine Finset.sum_congr rfl fun z _ => ?_
      have h0 : 0 ≤ pointMass p z := (pointMass_pos hp0 hp1 z).le
      simp only [M]
      calc Real.sqrt (pointMass p z) * chi p S z * (Real.sqrt (pointMass p z) * chi p T z)
          = (Real.sqrt (pointMass p z) * Real.sqrt (pointMass p z)) * (chi p S z * chi p T z) := by
            ring
        _ = _ := by rw [Real.mul_self_sqrt h0]
    rw [this, chi_orthonormal hp0 hp1]
  have hMMt : M * M.transpose = 1 := mul_eq_one_comm.mp hMtM
  have h := congrFun (congrFun hMMt y) x
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  have hy := pointMass_pos hp0 hp1 y
  have hx := pointMass_pos hp0 hp1 x
  have h2 : (Real.sqrt (pointMass p y) * Real.sqrt (pointMass p x)) *
      ∑ S, chi p S y * chi p S x = if y = x then 1 else 0 :=
    calc _ = ∑ S, M y S * M x S := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun S _ => by simp only [M]; ring
      _ = _ := h
  clear h
  have h := h2
  by_cases hxy : y = x
  · subst hxy
    rw [Real.mul_self_sqrt hy.le] at h
    simp only [ite_true] at h ⊢
    calc pointMass p y * f y * ∑ S, chi p S y * chi p S y
        = f y * (pointMass p y * ∑ S, chi p S y * chi p S y) := by ring
      _ = f y := by rw [h]; ring
  · simp only [hxy, ite_false] at h ⊢
    have : Real.sqrt (pointMass p y) * Real.sqrt (pointMass p x) ≠ 0 := by positivity
    have h' : ∑ S, chi p S y * chi p S x = 0 := by
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h this
      · exact h
    rw [h']; ring

theorem fhat_def (f : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    fhat p f S = ∑ x, pointMass p x * (f x * chi p S x) := rfl

theorem expansion (hp0 : 0 < p) (hp1 : p < 1) (f : Finset (Fin n) → ℝ) (x : Finset (Fin n)) :
    f x = ∑ S, fhat p f S * chi p S x := by
  simp_rw [fhat_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ y, ∑ S, pointMass p y * (f y * chi p S y) * chi p S x =
      pointMass p y * f y * ∑ S, chi p S y * chi p S x := by
    intro y; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  simp_rw [this, sum_chi_mul hp0 hp1]
  simp

/-- Polarised Parseval. -/
theorem inner_eq_sum_fhat (hp0 : 0 < p) (hp1 : p < 1) (f g : Finset (Fin n) → ℝ) :
    inner' p f g = ∑ S, fhat p f S * fhat p g S := by
  unfold inner' expect
  have : ∀ x, pointMass p x * (f x * g x) =
      ∑ S, fhat p g S * (pointMass p x * f x * chi p S x) := by
    intro x
    conv_lhs => rw [expansion hp0 hp1 g x]
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum, fhat_def, mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Parseval: `𝔼_p[f²] = ∑_S f̂(S)²`. -/
theorem parseval (hp0 : 0 < p) (hp1 : p < 1) (f : Finset (Fin n) → ℝ) :
    expect p (fun x => f x ^ 2) = ∑ S, fhat p f S ^ 2 := by
  have := inner_eq_sum_fhat hp0 hp1 f f
  simp only [inner', sq] at this ⊢
  exact this

theorem indicator_sq (F : Finset (Finset (Fin n))) :
    (fun x => indicator' F x ^ 2) = indicator' F := by
  funext x; unfold indicator'; split_ifs <;> simp

theorem expect_indicator (F : Finset (Finset (Fin n))) : expect p (indicator' F) = muP p F := by
  unfold expect muP indicator'
  simp [Finset.sum_ite_mem]

theorem parseval_indicator (hp0 : 0 < p) (hp1 : p < 1) (F : Finset (Finset (Fin n))) :
    ∑ S, fhat p (indicator' F) S ^ 2 = muP p F := by
  rw [← parseval hp0 hp1, indicator_sq, expect_indicator]

theorem fhat_indicator_empty (F : Finset (Finset (Fin n))) :
    fhat p (indicator' F) ∅ = muP p F := by
  rw [fhat_empty, expect_indicator]

end expansion

section pseudo

variable {p : ℝ}

/-- The pseudo-disjointness matrix `A^{(n)}` of Lemma 2.2: the `n`-fold tensor power of the `2 × 2`
table with rows indexed by `[i ∈ S]` and columns by `[i ∈ T]`:
`a(0,0) = (q-p)/q`, `a(0,1) = p/q`, `a(1,0) = 1`, `a(1,1) = 0`  (`q = 1 - p`). -/
def pseudoA (p : ℝ) (S T : Finset (Fin n)) : ℝ :=
  ∏ i, (if i ∈ S then (if i ∈ T then 0 else 1)
    else (if i ∈ T then p / (1 - p) else ((1 - p) - p) / (1 - p)))

theorem pseudoA_eq_zero_of_inter_nonempty {S T : Finset (Fin n)} (h : (S ∩ T).Nonempty) :
    pseudoA p S T = 0 := by
  obtain ⟨i, hi⟩ := h
  rw [Finset.mem_inter] at hi
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi.1, hi.2])

theorem prod_ite_mem_const (U : Finset (Fin n)) (c : ℝ) :
    ∏ i, (if i ∈ U then c else 1) = c ^ U.card := by
  rw [← Finset.prod_filter]
  have : (Finset.univ.filter fun i => i ∈ U) = U := by ext; simp
  rw [this, Finset.prod_const]

/-- `χ_U` is an eigenvector of the pseudo-disjointness matrix with eigenvalue
`(-p/q)^{|U|}`, `q = 1 - p`. -/
theorem pseudoA_eigen (hp0 : 0 < p) (hp1 : p < 1) (S U : Finset (Fin n)) :
    ∑ T, pseudoA p S T * chi p U T = (-p / (1 - p)) ^ U.card * chi p U S := by
  have hq : 0 < 1 - p := by linarith
  have hc := cross_aux hp0 hp1
  have key : ∀ T : Finset (Fin n), pseudoA p S T * chi p U T =
      ∏ i, (if i ∈ T then
          (if i ∈ S then (0 : ℝ) else p / (1 - p)) *
            (if i ∈ U then -Real.sqrt ((1 - p) / p) else 1)
        else (if i ∈ S then (1 : ℝ) else ((1 - p) - p) / (1 - p)) *
            (if i ∈ U then Real.sqrt (p / (1 - p)) else 1)) := by
    intro T
    rw [pseudoA, chi_eq_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hx : i ∈ T <;> by_cases hS : i ∈ S <;> by_cases hU : i ∈ U <;> simp [hx, hS, hU]
  simp_rw [key]
  rw [sum_cube_prod, ← prod_ite_mem_const U (-p / (1 - p)), chi_eq_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hU : i ∈ U <;> simp [hS, hU]
  · field_simp
    linear_combination hc
  · generalize Real.sqrt (p / (1 - p)) = s at hc ⊢
    generalize Real.sqrt ((1 - p) / p) = r at hc ⊢
    field_simp
    linear_combination hc
  · field_simp; ring

theorem fhat_eq_sum (f : Finset (Fin n) → ℝ) (U : Finset (Fin n)) :
    fhat p f U = ∑ S, pointMass p S * f S * chi p U S := by
  rw [fhat_def]
  exact Finset.sum_congr rfl fun S _ => by ring

/-- The quadratic form of the pseudo-disjointness matrix, with the `μ_p` weight on the row index:
`∑_S μ_p(S) f(S) (A f)(S) = ∑_U λ_U f̂(U)²`, `λ_U = (-p/q)^{|U|}`. -/
theorem pseudoA_quadratic (hp0 : 0 < p) (hp1 : p < 1) (f : Finset (Fin n) → ℝ) :
    ∑ S, ∑ T, pointMass p S * f S * f T * pseudoA p S T =
      ∑ U, (-p / (1 - p)) ^ U.card * fhat p f U ^ 2 := by
  have step : ∀ S : Finset (Fin n), ∑ T, pointMass p S * f S * f T * pseudoA p S T =
      ∑ U, (-p / (1 - p)) ^ U.card * fhat p f U * (pointMass p S * f S * chi p U S) := by
    intro S
    have h1 : ∀ T, pointMass p S * f S * f T * pseudoA p S T =
        ∑ U, (pointMass p S * f S) * (fhat p f U * (pseudoA p S T * chi p U T)) := by
      intro T
      conv_lhs => rw [expansion hp0 hp1 f T]
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun U _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, pseudoA_eigen hp0 hp1]
    ring
  simp_rw [step]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [← Finset.mul_sum, ← fhat_eq_sum]
  ring

theorem pseudoA_quadratic_indicator_eq_zero {F : Finset (Finset (Fin n))}
    (hF : IsTIntersecting 1 F) :
    ∑ S, ∑ T, pointMass p S * indicator' F S * indicator' F T * pseudoA p S T = 0 := by
  refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun T _ => ?_
  by_cases hS : S ∈ F
  · by_cases hT : T ∈ F
    · have h := hF S hS T hT
      have : (S ∩ T).Nonempty := Finset.card_pos.mp (by omega)
      rw [pseudoA_eq_zero_of_inter_nonempty this]; ring
    · simp [indicator', hT]
  · simp [indicator', hS]

/-- If `F` is intersecting then `∑_U (-p/q)^{|U|} f̂(U)² = 0` for `f = 1_F`. -/
theorem sum_eigen_fhat_indicator_eq_zero (hp0 : 0 < p) (hp1 : p < 1)
    {F : Finset (Finset (Fin n))} (hF : IsTIntersecting 1 F) :
    ∑ U, (-p / (1 - p)) ^ U.card * fhat p (indicator' F) U ^ 2 = 0 := by
  rw [← pseudoA_quadratic hp0 hp1]
  exact pseudoA_quadratic_indicator_eq_zero hF

end pseudo

end

end Boolean.Friedgut
