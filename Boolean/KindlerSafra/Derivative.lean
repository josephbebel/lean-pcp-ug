import Boolean.Friedgut.Basics
import Boolean.Friedgut.KindlerSafraCube

/-!
# Kindler–Safra on the p-biased cube: the discrete derivative

`deriv' i f x = f (x ∪ {i}) - f (x \ {i})` is the full difference `D_i f`.  For our character
convention (`χ_{i}(x) = √(p/q)` at `x_i = 0`, `-√(q/p)` at `x_i = 1`) one has
`(D_i f)^(S) = -(1/√(pq)) f̂(S ∪ {i})` for `i ∉ S` and `0` for `i ∈ S`.

From this the file derives the Fourier formulas for the influence `Inf_i f = E[(D_i f)²]` and
the total influence, the bound `∑ᵢ Inf_i f ≤ (d/(pq)) ‖f‖²` for degree-`d` functions, tail-weight
bounds for `D_i f`, and the facts that `D_i` lowers the degree and that `D_i f` takes values in
`A - A` when `f` takes values in `A`.
-/

open Finset

namespace Boolean.KindlerSafra
section
open Boolean.Friedgut

noncomputable section

variable {n : ℕ} {p : ℝ}

/-- The full difference `D_i f (x) = f (x ∪ {i}) - f (x \ {i})`. -/
def deriv' (i : Fin n) (f : Finset (Fin n) → ℝ) (x : Finset (Fin n)) : ℝ :=
  f (insert i x) - f (x.erase i)

/-- The influence `Inf_i f = E[(D_i f)²]`. -/
def inf (p : ℝ) (i : Fin n) (f : Finset (Fin n) → ℝ) : ℝ :=
  Boolean.Friedgut.expect p (fun x => (deriv' i f x) ^ 2)

theorem chi_congr {S x y : Finset (Fin n)} (h : ∀ j ∈ S, j ∈ x ↔ j ∈ y) :
    chi p S x = chi p S y :=
  Finset.prod_congr rfl fun j hj => by simp only [h j hj]

theorem chi_insert {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S) (x : Finset (Fin n)) :
    chi p (insert i S) x =
      (if i ∈ x then -Real.sqrt ((1 - p) / p) else Real.sqrt (p / (1 - p))) * chi p S x := by
  unfold chi; rw [Finset.prod_insert hi]

theorem sqrt_sum (hp0 : 0 < p) (hp1 : p < 1) :
    Real.sqrt ((1 - p) / p) + Real.sqrt (p / (1 - p)) = 1 / Real.sqrt (p * (1 - p)) := by
  have hq : 0 < 1 - p := by linarith
  rw [Real.sqrt_div hq.le, Real.sqrt_div hp0.le, Real.sqrt_mul hp0.le]
  have ha : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hb : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr hq
  have h1 := Real.mul_self_sqrt hp0.le
  have h2 := Real.mul_self_sqrt hq.le
  field_simp
  linarith

theorem chi_diff (hp0 : 0 < p) (hp1 : p < 1) (T x : Finset (Fin n)) (i : Fin n) :
    chi p T (insert i x) - chi p T (x.erase i) =
      if i ∈ T then -(1 / Real.sqrt (p * (1 - p))) * chi p (T.erase i) x else 0 := by
  split_ifs with hi
  · have hT' : i ∉ T.erase i := Finset.notMem_erase i T
    have e : ∀ y, chi p T y = chi p (insert i (T.erase i)) y := by
      intro y; rw [Finset.insert_erase hi]
    rw [e, e, chi_insert hT', chi_insert hT']
    have c1 : chi p (T.erase i) (insert i x) = chi p (T.erase i) x :=
      chi_congr fun j hj => by
        have : j ≠ i := fun h => hT' (h ▸ hj)
        simp [this]
    have c2 : chi p (T.erase i) (x.erase i) = chi p (T.erase i) x :=
      chi_congr fun j hj => by
        have : j ≠ i := fun h => hT' (h ▸ hj)
        simp [this]
    rw [c1, c2, ← sqrt_sum hp0 hp1]
    simp only [Finset.mem_insert, true_or, ite_true, Finset.mem_erase, ne_eq, not_true_eq_false,
      false_and, ite_false]
    ring
  · have c1 : chi p T (insert i x) = chi p T x :=
      chi_congr fun j hj => by
        have : j ≠ i := fun h => hi (h ▸ hj)
        simp [this]
    have c2 : chi p T (x.erase i) = chi p T x :=
      chi_congr fun j hj => by
        have : j ≠ i := fun h => hi (h ▸ hj)
        simp [this]
    rw [c1, c2, sub_self]

theorem deriv'_expand (hp0 : 0 < p) (hp1 : p < 1) (i : Fin n) (f : Finset (Fin n) → ℝ)
    (x : Finset (Fin n)) :
    deriv' i f x = ∑ T, fhat p f T * (chi p T (insert i x) - chi p T (x.erase i)) := by
  unfold deriv'
  rw [expansion hp0 hp1 f (insert i x), expansion hp0 hp1 f (x.erase i), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun T _ => by ring

/-- **(a)** Fourier coefficients of the derivative: `(D_i f)^(S) = -(1/√(pq)) f̂(S ∪ {i})` for
`i ∉ S` and `0` for `i ∈ S` (the sign comes from our `χ` convention). -/
theorem fhat_deriv (hp0 : 0 < p) (hp1 : p < 1) (i : Fin n) (f : Finset (Fin n) → ℝ)
    (S : Finset (Fin n)) :
    fhat p (deriv' i f) S =
      if i ∈ S then 0 else -(1 / Real.sqrt (p * (1 - p))) * fhat p f (insert i S) := by
  set k : ℝ := -(1 / Real.sqrt (p * (1 - p))) with hk
  have step : fhat p (deriv' i f) S =
      ∑ T, fhat p f T * (if i ∈ T then k * (if T.erase i = S then 1 else 0) else 0) := by
    rw [fhat_def]
    have h1 : ∀ x, pointMass p x * (deriv' i f x * chi p S x) =
        ∑ T, fhat p f T *
          (if i ∈ T then k * (pointMass p x * (chi p (T.erase i) x * chi p S x)) else 0) := by
      intro x
      rw [deriv'_expand hp0 hp1, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [chi_diff hp0 hp1]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hT : i ∈ T
    · simp only [hT, ite_true]
      have := chi_orthonormal (n := n) hp0 hp1 (T.erase i) S
      unfold inner' Boolean.Friedgut.expect at this
      rw [← Finset.mul_sum, ← Finset.mul_sum, this]
    · simp [hT]
  rw [step]
  by_cases hS : i ∈ S
  · rw [ite_eq_left hS]
    refine Finset.sum_eq_zero fun T _ => ?_
    by_cases hT : i ∈ T
    · have : T.erase i ≠ S := fun h => by
        have := Finset.notMem_erase i T
        rw [h] at this; exact this hS
      simp [hT, this]
    · simp [hT]
  · rw [ite_eq_right hS, Finset.sum_eq_single (insert i S)]
    · simp [Finset.erase_insert hS, hk]
      ring
    · intro T _ hne
      by_cases hT : i ∈ T
      · have : T.erase i ≠ S := fun h => hne (by rw [← h, Finset.insert_erase hT])
        simp [hT, this]
      · simp [hT]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem sq_coeff (hp0 : 0 < p) (hp1 : p < 1) (a : ℝ) :
    (-(1 / Real.sqrt (p * (1 - p))) * a) ^ 2 = (1 / (p * (1 - p))) * a ^ 2 := by
  have hq : 0 < 1 - p := by linarith
  rw [mul_pow, neg_sq, div_pow, Real.sq_sqrt (by positivity)]
  simp

theorem sum_filter_insert (i : Fin n) (g : Finset (Fin n) → ℝ) :
    ∑ S ∈ univ.filter (fun S => i ∉ S), g (insert i S) =
      ∑ T ∈ univ.filter (fun T => i ∈ T), g T := by
  refine Finset.sum_nbij' (insert i) (fun T => T.erase i) ?_ ?_ ?_ ?_ ?_
  · intro S hS; simp
  · intro T hT; simp at hT ⊢
  · intro S hS; simp at hS; simp [hS]
  · intro T hT; simp at hT; simp [hT]
  · intro S _; rfl

theorem sum_fhat_deriv_sq (hp0 : 0 < p) (hp1 : p < 1) (i : Fin n) (f : Finset (Fin n) → ℝ) :
    ∑ S, fhat p (deriv' i f) S ^ 2 =
      (1 / (p * (1 - p))) * ∑ S ∈ univ.filter (fun S => i ∈ S), fhat p f S ^ 2 := by
  have h1 : ∀ S : Finset (Fin n), fhat p (deriv' i f) S ^ 2 =
      if i ∉ S then (1 / (p * (1 - p))) * fhat p f (insert i S) ^ 2 else 0 := by
    intro S
    rw [fhat_deriv hp0 hp1]
    by_cases h : i ∈ S
    · simp [h]
    · rw [ite_eq_right h, ite_eq_left h, sq_coeff hp0 hp1]
  simp_rw [h1]
  rw [← Finset.sum_filter, ← Finset.mul_sum, sum_filter_insert i (fun T => fhat p f T ^ 2)]

/-- **(b)** `Inf_i f = (1/(pq)) ∑_{S ∋ i} f̂(S)²`. -/
theorem inf_eq (hp0 : 0 < p) (hp1 : p < 1) (i : Fin n) (f : Finset (Fin n) → ℝ) :
    inf p i f = (1 / (p * (1 - p))) * ∑ S ∈ univ.filter (fun S => i ∈ S), fhat p f S ^ 2 := by
  unfold inf
  rw [parseval hp0 hp1, sum_fhat_deriv_sq hp0 hp1]

/-- **(c)** `∑_i Inf_i f = (1/(pq)) ∑_S |S| f̂(S)²`. -/
theorem sum_inf_eq (hp0 : 0 < p) (hp1 : p < 1) (f : Finset (Fin n) → ℝ) :
    ∑ i, inf p i f = (1 / (p * (1 - p))) * ∑ S, (S.card : ℝ) * fhat p f S ^ 2 := by
  simp_rw [inf_eq hp0 hp1, Finset.sum_filter]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have : (univ.filter fun i => i ∈ S) = S := by ext; simp
  rw [this]

/-- For `f` of degree at most `d`, the total influence is at most `(d/(pq)) ∑_S f̂(S)²`. -/
theorem sum_inf_le (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) (f : Finset (Fin n) → ℝ)
    (hd : ∀ S : Finset (Fin n), d < S.card → fhat p f S = 0) :
    ∑ i, inf p i f ≤ (d / (p * (1 - p))) * ∑ S, fhat p f S ^ 2 := by
  have hq : 0 < 1 - p := by linarith
  have hpos : 0 < 1 / (p * (1 - p)) := by positivity
  have h1 : ∑ S, (S.card : ℝ) * fhat p f S ^ 2 ≤ d * ∑ S, fhat p f S ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases h : d < S.card
    · rw [hd S h]; simp
    · have : (S.card : ℝ) ≤ d := by exact_mod_cast not_lt.mp h
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  rw [sum_inf_eq hp0 hp1]
  calc 1 / (p * (1 - p)) * ∑ S, (S.card : ℝ) * fhat p f S ^ 2
      ≤ 1 / (p * (1 - p)) * (d * ∑ S, fhat p f S ^ 2) := mul_le_mul_of_nonneg_left h1 hpos.le
    _ = _ := by ring

/-- **(d)** sharp tail bound: `tail_d(D_i f) ≤ (1/(pq)) tail_{d+1}(f)`. -/
theorem tail_deriv_le_succ (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) (i : Fin n)
    (f : Finset (Fin n) → ℝ) :
    tailWeight p d (deriv' i f) ≤ (1 / (p * (1 - p))) * tailWeight p (d + 1) f := by
  have hq : 0 < 1 - p := by linarith
  have hpos : 0 < 1 / (p * (1 - p)) := by positivity
  unfold tailWeight
  have h1 : ∀ S : Finset (Fin n), fhat p (deriv' i f) S ^ 2 =
      if i ∉ S then (1 / (p * (1 - p))) * fhat p f (insert i S) ^ 2 else 0 := by
    intro S
    rw [fhat_deriv hp0 hp1]
    by_cases h : i ∈ S
    · simp [h]
    · rw [ite_eq_right h, ite_eq_left h, sq_coeff hp0 hp1]
  simp_rw [h1]
  rw [← Finset.sum_filter, Finset.filter_filter, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hpos.le
  have hinj : Set.InjOn (insert i) ((univ.filter (fun S : Finset (Fin n) => d < S.card ∧ i ∉ S) : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
    intro S hS T hT h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS hT
    have := congrArg (fun U => U.erase i) h
    simpa [Finset.erase_insert hS.2, Finset.erase_insert hT.2] using this
  rw [← Finset.sum_image (f := fun T => fhat p f T ^ 2) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro T hT
  simp only [mem_image, mem_filter, mem_univ, true_and] at hT ⊢
  obtain ⟨S, ⟨hS1, hS2⟩, rfl⟩ := hT
  rw [Finset.card_insert_of_notMem hS2]; omega

/-- `tail_d(D_i f) ≤ (1/(pq)) tail_d(f)`, a weaker form of `tail_deriv_le_succ`. -/
theorem tail_deriv_le (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) (i : Fin n)
    (f : Finset (Fin n) → ℝ) :
    tailWeight p d (deriv' i f) ≤ (1 / (p * (1 - p))) * tailWeight p d f := by
  have hq : 0 < 1 - p := by linarith
  have hpos : 0 < 1 / (p * (1 - p)) := by positivity
  refine (tail_deriv_le_succ hp0 hp1 d i f).trans (mul_le_mul_of_nonneg_left ?_ hpos.le)
  unfold tailWeight
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro S hS
  simp only [mem_filter, mem_univ, true_and] at hS ⊢
  omega

/-- **(e)** If `f` has degree at most `d`, then `D_i f` has degree at most `d - 1`. -/
theorem deriv'_degree (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) (i : Fin n) (f : Finset (Fin n) → ℝ)
    (hd : ∀ S : Finset (Fin n), d < S.card → fhat p f S = 0) :
    ∀ S : Finset (Fin n), d - 1 < S.card → fhat p (deriv' i f) S = 0 := by
  intro S hS
  rw [fhat_deriv hp0 hp1]
  by_cases h : i ∈ S
  · simp [h]
  · rw [ite_eq_right h, hd (insert i S) (by rw [Finset.card_insert_of_notMem h]; omega)]; simp

/-- **(f)** If `f` takes values in `A`, every value of `D_i f` is a difference `a - a'` of two
elements of `A`. -/
theorem deriv'_mem_sub {A : Set ℝ} (i : Fin n) (f : Finset (Fin n) → ℝ) (hf : ∀ x, f x ∈ A) :
    ∀ x, ∃ a ∈ A, ∃ a' ∈ A, deriv' i f x = a - a' :=
  fun _ => ⟨_, hf _, _, hf _, rfl⟩

end

end
end Boolean.KindlerSafra
