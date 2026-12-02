import UniqueGames.EldanMoshkovitz.Sphere.Law
import UniqueGames.EldanMoshkovitz.HyperplaneBarycenter

/-!
# Second and fourth moments of a uniformly random unit vector

Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games* (ECCC TR20-093), §6.3
closes the proof of Theorem 6.1 with the sentence

> Since `𝔼 θ₁⁴ = O(1/n²)`, taking expectation over `θ` establishes (17).

This file proves the moments exactly, for every dimension `n ≥ 1`:

* `∫ θ_i² dσ = 1/n`  (`integral_sq_sphereLaw`)
* `∫ θ_i⁴ dσ = 3/(n(n+2))`  (`integral_pow_four_sphereLaw`), hence
  `∫ θ_i⁴ dσ ≤ 3/n²`  (`integral_pow_four_sphereLaw_le`)
* `∫ θ_i²θ_j² dσ = 1/(n(n+2))` for `i ≠ j`  (`integral_sq_mul_sq_sphereLaw`)

## Method

Everything follows from rotation invariance (`sphereLaw_map_mulVec`) together with
`σ`-a.e. `⟨θ,θ⟩ = 1` (`ae_dotProduct_self_sphereLaw`); no polar-coordinate factorization or
surface measure computation is used.  The three steps:

1. The law of `⟨θ,u⟩` does not depend on the unit vector `u`, because any unit vector can be
   carried to any other by an orthogonal matrix (`exists_rotation_map`, an explicit Householder
   reflection; `exists_axisRotation` is the case where the target is a basis vector).  Write
   `a := ∫ θ_i⁴`; it is independent of `i`.
2. Odd moments vanish: `∫ θ_i³θ_j = 0` for `i ≠ j`, by the sign flip `θ_j ↦ −θ_j`, which is the
   orthogonal matrix `signFlipMatrix j`.
3. Applying (1) to `u = (e_i + e_j)/√2` and expanding `(x+y)⁴` gives, using (2),
   `a = ¼(2a + 6b)` with `b := ∫ θ_i²θ_j²`; hence `b = a/3`.  Finally
   `1 = ∫ (∑_i θ_i²)² = n·a + (n² − n)·b = a·n(n+2)/3`.

Step 3 is uniform in `n`: at `n = 1` the sum `∑_{j ≠ i}` is empty and the identity
`1 = a·1·3/3` reads `a = 1`, which is correct (`θ₀ = ±1` a.e.).
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix

noncomputable section

variable {n : ℕ}

/-! ## Every unit vector is a rotate of every other unit vector -/

/-- **Any unit vector can be rotated onto any other.**  The rotation is an explicit Householder
reflection in `v − u` (or the identity when `u = v`). -/
theorem exists_rotation_map {u v : Fin n → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, IsCoIsometry Q ∧ Q *ᵥ v = u := by
  classical
  set w : Fin n → ℝ := v - u with hw
  have hww : w ⬝ᵥ w = 2 - 2 * (u ⬝ᵥ v) := by
    rw [hw, dotProduct_sub, sub_dotProduct, sub_dotProduct, hu, hv,
      _root_.dotProduct_comm v u]
    ring
  by_cases hzero : w = 0
  · refine ⟨1, by simp [IsCoIsometry], ?_⟩
    have : v = u := by
      have := hzero
      rw [hw, sub_eq_zero] at this
      exact this
    rw [Matrix.one_mulVec, this]
  · have hwne : w ⬝ᵥ w ≠ 0 := ne_of_gt (dotProduct_self_pos hzero)
    have hwv : w ⬝ᵥ v = 1 - (u ⬝ᵥ v) := by
      rw [hw, sub_dotProduct, hv]
    refine ⟨reflectMatrix w, isCoIsometry_reflectMatrix hwne, ?_⟩
    rw [reflectMatrix_mulVec, hwv, hww]
    have hne : (2 : ℝ) - 2 * (u ⬝ᵥ v) ≠ 0 := by rw [← hww]; exact hwne
    have hne1 : (1 : ℝ) - (u ⬝ᵥ v) ≠ 0 := by
      intro hc; exact hne (by linarith)
    have hcoef : 2 / (2 - 2 * (u ⬝ᵥ v)) * (1 - (u ⬝ᵥ v)) = 1 := by
      field_simp
    rw [hcoef, one_smul, hw]
    abel

/-! ## The sign flip in one coordinate -/

/-- The diagonal orthogonal matrix that negates the `j`-th coordinate. -/
def signFlipMatrix (j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => if i = j then (-1 : ℝ) else 1)

lemma isCoIsometry_signFlipMatrix (j : Fin n) : IsCoIsometry (signFlipMatrix j) := by
  classical
  rw [IsCoIsometry, signFlipMatrix, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  rw [show (fun i : Fin n => (if i = j then (-1 : ℝ) else 1) * (if i = j then (-1 : ℝ) else 1))
      = fun _ : Fin n => (1 : ℝ) by funext i; split_ifs <;> norm_num]
  exact Matrix.diagonal_one

lemma signFlipMatrix_mulVec (j : Fin n) (x : Fin n → ℝ) (i : Fin n) :
    (signFlipMatrix j *ᵥ x) i = (if i = j then -x i else x i) := by
  classical
  rw [signFlipMatrix, Matrix.mulVec_diagonal]
  split_ifs <;> ring

/-! ## Boundedness and integrability

`σ`-a.e. every coordinate of `θ` lies in `[-1,1]`, so every monomial in the coordinates is
bounded, hence integrable against the probability measure `σ`. -/

lemma sq_le_one_of_dotProduct_self_eq_one {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (i : Fin n) :
    θ i * θ i ≤ 1 := by
  have hle : θ i * θ i ≤ ∑ j, θ j * θ j :=
    Finset.single_le_sum (f := fun j => θ j * θ j)
      (fun j _ => mul_self_nonneg (θ j)) (Finset.mem_univ i)
  rwa [← show θ ⬝ᵥ θ = ∑ j, θ j * θ j from rfl, hθ] at hle

lemma abs_le_one_of_dotProduct_self_eq_one {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (i : Fin n) :
    |θ i| ≤ 1 := by
  have h := sq_le_one_of_dotProduct_self_eq_one hθ i
  nlinarith [abs_nonneg (θ i), sq_abs (θ i), abs_mul_abs_self (θ i)]

/-- `σ`-a.e. every coordinate of `θ` lies in `[-1,1]`. -/
theorem ae_abs_le_one_sphereLaw (hn : 0 < n) :
    ∀ᵐ θ ∂(sphereLaw n), ∀ i, |θ i| ≤ 1 := by
  filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ i
  exact abs_le_one_of_dotProduct_self_eq_one hθ i

/-- A bounded measurable function is `σ`-integrable. -/
lemma integrable_of_ae_bound {f : (Fin n → ℝ) → ℝ} (hm : Measurable f) {C : ℝ}
    (hb : ∀ᵐ θ ∂(sphereLaw n), ‖f θ‖ ≤ C) : Integrable f (sphereLaw n) :=
  ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded hb⟩

/-- Any monomial `θ_i^p · θ_j^q` is `σ`-integrable. -/
theorem integrable_coord_monomial (hn : 0 < n) (i j : Fin n) (p q : ℕ) :
    Integrable (fun θ : Fin n → ℝ => θ i ^ p * θ j ^ q) (sphereLaw n) := by
  refine integrable_of_ae_bound (C := 1)
    (((measurable_pi_apply i).pow_const p).mul ((measurable_pi_apply j).pow_const q)) ?_
  filter_upwards [ae_abs_le_one_sphereLaw hn] with θ hθ
  have h1 : |θ i ^ p| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hθ i)
  have h2 : |θ j ^ q| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hθ j)
  calc ‖θ i ^ p * θ j ^ q‖ = |θ i ^ p| * |θ j ^ q| := by
        rw [Real.norm_eq_abs, abs_mul]
    _ ≤ 1 * 1 := by
        exact mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = 1 := by ring

/-! ## Rotation invariance in integral form -/

/-- Rotation invariance of `σ`, in integral form. -/
theorem integral_comp_mulVec_sphereLaw {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsCoIsometry Q)
    {G : (Fin n → ℝ) → ℝ} (hG : Measurable G) :
    ∫ θ, G (Q *ᵥ θ) ∂(sphereLaw n) = ∫ θ, G θ ∂(sphereLaw n) := by
  conv_rhs => rw [← sphereLaw_map_mulVec hQ]
  rw [integral_map (measurable_mulVec Q).aemeasurable hG.aestronglyMeasurable]

lemma measurable_dotProduct_right (u : Fin n → ℝ) :
    Measurable (fun θ : Fin n → ℝ => θ ⬝ᵥ u) := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).mul_const _)

/-- **The law of `⟨θ,u⟩` does not depend on the unit vector `u`.**  This is the only consequence
of rotation invariance used below. -/
theorem integral_comp_dotProduct_sphereLaw {F : ℝ → ℝ} (hF : Measurable F)
    {u v : Fin n → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    ∫ θ, F (θ ⬝ᵥ u) ∂(sphereLaw n) = ∫ θ, F (θ ⬝ᵥ v) ∂(sphereLaw n) := by
  obtain ⟨Q, hQ, hQv⟩ := exists_rotation_map hu hv
  have hmain := integral_comp_mulVec_sphereLaw hQ
    (G := fun θ : Fin n → ℝ => F (θ ⬝ᵥ u)) (hF.comp (measurable_dotProduct_right u))
  rw [← hmain]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun θ => ?_))
  show F ((Q *ᵥ θ) ⬝ᵥ u) = F (θ ⬝ᵥ v)
  rw [← hQv, dotProduct_mulVec_mulVec hQ]

/-! ## Odd moments vanish -/

/-- `∫ θ_i³ θ_j dσ = 0` for `i ≠ j` — the sign flip in coordinate `j`. -/
theorem integral_pow_three_mul_sphereLaw {i j : Fin n} (hij : i ≠ j) :
    ∫ θ, θ i ^ 3 * θ j ∂(sphereLaw n) = 0 := by
  classical
  set G : (Fin n → ℝ) → ℝ := fun θ => θ i ^ 3 * θ j with hG
  have hGmeas : Measurable G :=
    ((measurable_pi_apply i).pow_const 3).mul (measurable_pi_apply j)
  have hflip := integral_comp_mulVec_sphereLaw (isCoIsometry_signFlipMatrix j) hGmeas
  have hpoint : ∀ θ : Fin n → ℝ, G (signFlipMatrix j *ᵥ θ) = -G θ := by
    intro θ
    have hi : (signFlipMatrix j *ᵥ θ) i = θ i := by
      rw [signFlipMatrix_mulVec]; simp [hij]
    have hj : (signFlipMatrix j *ᵥ θ) j = -θ j := by
      rw [signFlipMatrix_mulVec]; simp
    simp only [hG, hi, hj]
    ring
  rw [show (fun θ : Fin n → ℝ => G (signFlipMatrix j *ᵥ θ)) = fun θ => -G θ from
    funext hpoint, integral_neg] at hflip
  linarith [hflip]

/-! ## The fourth moment identity `∫ θ_i²θ_j² = (∫ θ_i⁴)/3` -/

/-- `(e_i + e_j)/√2`, the diagonal unit vector of the coordinate plane spanned by `e_i, e_j`. -/
def pairVec (i j : Fin n) : Fin n → ℝ :=
  (Real.sqrt 2)⁻¹ • (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))

lemma dotProduct_pairVec (i j : Fin n) (θ : Fin n → ℝ) :
    θ ⬝ᵥ pairVec i j = (Real.sqrt 2)⁻¹ * (θ i + θ j) := by
  classical
  rw [pairVec, _root_.dotProduct_smul, smul_eq_mul, dotProduct_add,
    dotProduct_single_one, dotProduct_single_one]

lemma pairVec_apply (i j a : Fin n) :
    pairVec i j a
      = (Real.sqrt 2)⁻¹ * ((if a = i then (1 : ℝ) else 0) + (if a = j then (1 : ℝ) else 0)) := by
  classical
  simp [pairVec, Pi.single_apply]

lemma sqrt_two_inv_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = 1 := by
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  exact (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)).symm

lemma pairVec_apply_left {i j : Fin n} (hij : i ≠ j) : pairVec i j i = (Real.sqrt 2)⁻¹ := by
  rw [pairVec_apply]; simp [hij]

lemma pairVec_apply_right {i j : Fin n} (hij : i ≠ j) : pairVec i j j = (Real.sqrt 2)⁻¹ := by
  rw [pairVec_apply]; simp [Ne.symm hij]

/-- The normalized sum of two distinct basis vectors is a unit vector. -/
lemma dotProduct_self_pairVec {i j : Fin n} (hij : i ≠ j) :
    pairVec i j ⬝ᵥ pairVec i j = 1 := by
  rw [dotProduct_pairVec, pairVec_apply_left hij, pairVec_apply_right hij]
  linear_combination sqrt_two_inv_sq

lemma dotProduct_self_single_unit (i : Fin n) :
    (Pi.single i (1 : ℝ)) ⬝ᵥ (Pi.single i (1 : ℝ)) = 1 := dotProduct_self_single_one i

lemma sqrt_two_inv_pow_four : ((Real.sqrt 2)⁻¹) ^ 4 = 1 / 4 := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by linarith [sqrt_two_inv_sq]
  calc ((Real.sqrt 2)⁻¹) ^ 4 = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) ^ 2 := by ring
    _ = 1 / 4 := by rw [h2]; norm_num

/-- Any single-coordinate power `θ_i^p` is `σ`-integrable. -/
theorem integrable_coord_pow (hn : 0 < n) (i : Fin n) (p : ℕ) :
    Integrable (fun θ : Fin n → ℝ => θ i ^ p) (sphereLaw n) := by
  refine integrable_of_ae_bound (C := 1) ((measurable_pi_apply i).pow_const p) ?_
  filter_upwards [ae_abs_le_one_sphereLaw hn] with θ hθ
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (hθ i)

/-- The distribution of a single coordinate does not depend on the coordinate. -/
theorem integral_comp_coord_sphereLaw {F : ℝ → ℝ} (hF : Measurable F) (i j : Fin n) :
    ∫ θ, F (θ i) ∂(sphereLaw n) = ∫ θ, F (θ j) ∂(sphereLaw n) := by
  have h := integral_comp_dotProduct_sphereLaw hF
      (dotProduct_self_single_unit i) (dotProduct_self_single_unit j)
  simpa [dotProduct_single_one] using h

/-! ## The fourth-moment relation `3·∫ θ_i²θ_j² = ∫ θ_i⁴` -/

/-- **`∫ θ_i²θ_j² dσ = (∫ θ_i⁴ dσ)/3`** for `i ≠ j`.  Proved by evaluating the fourth moment of
`⟨θ, (e_i+e_j)/√2⟩` in two ways: it equals `∫ θ_i⁴` because `(e_i+e_j)/√2` is a unit vector, and
expanding `(x+y)⁴` gives `¼(2·∫θ_i⁴ + 6·∫θ_i²θ_j²)` because the odd terms vanish. -/
theorem integral_sq_mul_sq_eq_third (hn : 0 < n) {i j : Fin n} (hij : i ≠ j) :
    3 * ∫ θ, θ i ^ 2 * θ j ^ 2 ∂(sphereLaw n) = ∫ θ, θ i ^ 4 ∂(sphereLaw n) := by
  classical
  have I40 : Integrable (fun θ : Fin n → ℝ => θ i ^ 4 * θ j ^ 0) (sphereLaw n) :=
    integrable_coord_monomial hn i j 4 0
  have I31 : Integrable (fun θ : Fin n → ℝ => θ i ^ 3 * θ j ^ 1) (sphereLaw n) :=
    integrable_coord_monomial hn i j 3 1
  have I22 : Integrable (fun θ : Fin n → ℝ => θ i ^ 2 * θ j ^ 2) (sphereLaw n) :=
    integrable_coord_monomial hn i j 2 2
  have I13 : Integrable (fun θ : Fin n → ℝ => θ i ^ 1 * θ j ^ 3) (sphereLaw n) :=
    integrable_coord_monomial hn i j 1 3
  have I04 : Integrable (fun θ : Fin n → ℝ => θ i ^ 0 * θ j ^ 4) (sphereLaw n) :=
    integrable_coord_monomial hn i j 0 4
  have J40 := I40.const_mul (1 / 4 : ℝ)
  have J31 := I31.const_mul (1 : ℝ)
  have J22 := I22.const_mul (3 / 2 : ℝ)
  have J13 := I13.const_mul (1 : ℝ)
  have J04 := I04.const_mul (1 / 4 : ℝ)
  -- the fourth moment of `⟨θ, (e_i+e_j)/√2⟩` equals that of `θ_i`
  have hLHS : ∫ θ, (θ ⬝ᵥ pairVec i j) ^ 4 ∂(sphereLaw n) = ∫ θ, θ i ^ 4 ∂(sphereLaw n) := by
    have h := integral_comp_dotProduct_sphereLaw (F := fun t : ℝ => t ^ 4)
      (measurable_id.pow_const 4) (dotProduct_self_pairVec hij) (dotProduct_self_single_unit i)
    simpa [dotProduct_single_one] using h
  -- the pointwise binomial expansion
  have hpt : ∀ θ : Fin n → ℝ, (θ ⬝ᵥ pairVec i j) ^ 4
      = (1 / 4 : ℝ) * (θ i ^ 4 * θ j ^ 0) + (1 : ℝ) * (θ i ^ 3 * θ j ^ 1)
        + (3 / 2 : ℝ) * (θ i ^ 2 * θ j ^ 2) + (1 : ℝ) * (θ i ^ 1 * θ j ^ 3)
        + (1 / 4 : ℝ) * (θ i ^ 0 * θ j ^ 4) := by
    intro θ
    rw [dotProduct_pairVec]
    have hsplit : ((Real.sqrt 2)⁻¹ * (θ i + θ j)) ^ 4
        = ((Real.sqrt 2)⁻¹) ^ 4 * (θ i + θ j) ^ 4 := by ring
    rw [hsplit, sqrt_two_inv_pow_four]
    ring
  -- the partial sums, with their `Integrable` witnesses stated in explicit lambda form so that
  -- `integral_add` matches (`Integrable.add` produces the `Pi.add` form, which does not)
  have K2 : Integrable (fun θ : Fin n → ℝ =>
      (1 / 4 : ℝ) * (θ i ^ 4 * θ j ^ 0) + (1 : ℝ) * (θ i ^ 3 * θ j ^ 1)) (sphereLaw n) :=
    J40.add J31
  have K3 : Integrable (fun θ : Fin n → ℝ =>
      (1 / 4 : ℝ) * (θ i ^ 4 * θ j ^ 0) + (1 : ℝ) * (θ i ^ 3 * θ j ^ 1)
        + (3 / 2 : ℝ) * (θ i ^ 2 * θ j ^ 2)) (sphereLaw n) := K2.add J22
  have K4 : Integrable (fun θ : Fin n → ℝ =>
      (1 / 4 : ℝ) * (θ i ^ 4 * θ j ^ 0) + (1 : ℝ) * (θ i ^ 3 * θ j ^ 1)
        + (3 / 2 : ℝ) * (θ i ^ 2 * θ j ^ 2) + (1 : ℝ) * (θ i ^ 1 * θ j ^ 3)) (sphereLaw n) :=
    K3.add J13
  rw [funext hpt,
    integral_add K4 J04,
    integral_add K3 J13,
    integral_add K2 J22,
    integral_add J40 J31,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul] at hLHS
  -- evaluate the five pieces
  have h40 : ∫ θ, θ i ^ 4 * θ j ^ 0 ∂(sphereLaw n) = ∫ θ, θ i ^ 4 ∂(sphereLaw n) := by
    simp
  have h04 : ∫ θ, θ i ^ 0 * θ j ^ 4 ∂(sphereLaw n) = ∫ θ, θ i ^ 4 ∂(sphereLaw n) := by
    rw [show (fun θ : Fin n → ℝ => θ i ^ 0 * θ j ^ 4) = fun θ : Fin n → ℝ => θ j ^ 4 by
      funext θ; ring]
    exact integral_comp_coord_sphereLaw (F := fun t : ℝ => t ^ 4)
      (measurable_id.pow_const 4) j i
  have h31 : ∫ θ, θ i ^ 3 * θ j ^ 1 ∂(sphereLaw n) = 0 := by
    rw [show (fun θ : Fin n → ℝ => θ i ^ 3 * θ j ^ 1) = fun θ : Fin n → ℝ => θ i ^ 3 * θ j by
      funext θ; ring]
    exact integral_pow_three_mul_sphereLaw hij
  have h13 : ∫ θ, θ i ^ 1 * θ j ^ 3 ∂(sphereLaw n) = 0 := by
    rw [show (fun θ : Fin n → ℝ => θ i ^ 1 * θ j ^ 3) = fun θ : Fin n → ℝ => θ j ^ 3 * θ i by
      funext θ; ring]
    exact integral_pow_three_mul_sphereLaw (Ne.symm hij)
  rw [h40, h04, h31, h13] at hLHS
  linarith [hLHS]

/-! ## Solving for the moments -/

/-- `σ`-a.e. the coordinates of `θ` sum in square to `1`, so `∫ (∑_i θ_i²)^p = 1`. -/
theorem integral_dotProduct_self_pow (hn : 0 < n) (p : ℕ) :
    ∫ θ, (θ ⬝ᵥ θ) ^ p ∂(sphereLaw n) = 1 := by
  have h : ∫ θ, (θ ⬝ᵥ θ) ^ p ∂(sphereLaw n) = ∫ _θ : Fin n → ℝ, (1 : ℝ) ∂(sphereLaw n) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    rw [hθ, one_pow]
  rw [h, integral_const]
  simp

/-- All the joint fourth moments in one formula, relative to a reference coordinate `l`. -/
theorem integral_sq_mul_sq_ite (hn : 0 < n) (l i j : Fin n) :
    ∫ θ, θ i ^ 2 * θ j ^ 2 ∂(sphereLaw n)
      = if i = j then (∫ θ, θ l ^ 4 ∂(sphereLaw n))
        else (∫ θ, θ l ^ 4 ∂(sphereLaw n)) / 3 := by
  classical
  have hil : ∫ θ, θ i ^ 4 ∂(sphereLaw n) = ∫ θ, θ l ^ 4 ∂(sphereLaw n) :=
    integral_comp_coord_sphereLaw (F := fun t : ℝ => t ^ 4) (measurable_id.pow_const 4) i l
  split_ifs with h
  · subst h
    rw [show (fun θ : Fin n → ℝ => θ i ^ 2 * θ i ^ 2) = fun θ : Fin n → ℝ => θ i ^ 4 by
      funext θ; ring]
    exact hil
  · have h3 := integral_sq_mul_sq_eq_third hn h
    rw [hil] at h3
    linarith

/-- The row sums of the fourth-moment matrix. -/
theorem sum_integral_sq_mul_sq_row (hn : 0 < n) (l a : Fin n) :
    ∑ b : Fin n, (∫ θ, θ a ^ 2 * θ b ^ 2 ∂(sphereLaw n))
      = (n : ℝ) * ((∫ θ, θ l ^ 4 ∂(sphereLaw n)) / 3)
        + ((∫ θ, θ l ^ 4 ∂(sphereLaw n)) - (∫ θ, θ l ^ 4 ∂(sphereLaw n)) / 3) := by
  classical
  set A : ℝ := ∫ θ, θ l ^ 4 ∂(sphereLaw n) with hA
  have hterm : ∀ b : Fin n, (∫ θ, θ a ^ 2 * θ b ^ 2 ∂(sphereLaw n))
      = A / 3 + (if a = b then A - A / 3 else 0) := by
    intro b
    rw [integral_sq_mul_sq_ite hn l a b]
    by_cases h : a = b <;> simp [h] <;> rw [hA]
  rw [Finset.sum_congr rfl (fun b _ => hterm b), Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_ite_eq]
  simp

/-- **The defining identity for the fourth moment**: `n(n+2)/3 · ∫ θ_l⁴ = 1`.  It comes from
`∫ (∑_i θ_i²)² = 1` together with `∫ θ_i²θ_j² = (∫ θ_l⁴)/3` for `i ≠ j`.  Note it is correct at
`n = 1` as well, where the off-diagonal terms are absent. -/
theorem sum_integral_sq_mul_sq (hn : 0 < n) (l : Fin n) :
    (n : ℝ) * ((n : ℝ) + 2) / 3 * (∫ θ, θ l ^ 4 ∂(sphereLaw n)) = 1 := by
  classical
  set A : ℝ := ∫ θ, θ l ^ 4 ∂(sphereLaw n) with hA
  have hpt : ∀ θ : Fin n → ℝ, (θ ⬝ᵥ θ) ^ 2 = ∑ a : Fin n, ∑ b : Fin n, θ a ^ 2 * θ b ^ 2 := by
    intro θ
    have h : θ ⬝ᵥ θ = ∑ a : Fin n, θ a ^ 2 := by
      simp [dotProduct, pow_two]
    rw [h, sq, Finset.sum_mul_sum]
  have hinner : ∀ a : Fin n,
      Integrable (fun θ : Fin n → ℝ => ∑ b : Fin n, θ a ^ 2 * θ b ^ 2) (sphereLaw n) :=
    fun a => integrable_finsetSum _ (fun b _ => integrable_coord_monomial hn a b 2 2)
  have hone := integral_dotProduct_self_pow hn 2
  rw [funext hpt, integral_finsetSum _ (fun a _ => hinner a)] at hone
  rw [Finset.sum_congr rfl (fun a _ =>
      integral_finsetSum (f := fun b (θ : Fin n → ℝ) => θ a ^ 2 * θ b ^ 2) _
        (fun b _ => integrable_coord_monomial hn a b 2 2))] at hone
  rw [Finset.sum_congr rfl (fun a _ => sum_integral_sq_mul_sq_row hn l a), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hone
  linear_combination hone

/-! ## The moments themselves -/

/-- **The fourth moment of a coordinate of a uniformly random unit vector**:
`∫ θ_i⁴ dσ = 3/(n(n+2))`. -/
theorem integral_pow_four_sphereLaw (hn : 0 < n) (i : Fin n) :
    ∫ θ, θ i ^ 4 ∂(sphereLaw n) = 3 / ((n : ℝ) * ((n : ℝ) + 2)) := by
  have hkey := sum_integral_sq_mul_sq hn i
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hne : ((n : ℝ) * ((n : ℝ) + 2)) ≠ 0 := by positivity
  field_simp at hkey ⊢
  linarith [hkey]

/-- The form in which §6.3 uses the fourth moment: `𝔼 θ₁⁴ ≤ 3/n²`. -/
theorem integral_pow_four_sphereLaw_le (hn : 0 < n) (i : Fin n) :
    ∫ θ, θ i ^ 4 ∂(sphereLaw n) ≤ 3 / (n : ℝ) ^ 2 := by
  rw [integral_pow_four_sphereLaw hn i]
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  nlinarith [hnpos]

/-- The mixed fourth moment `∫ θ_i²θ_j² dσ = 1/(n(n+2))` for `i ≠ j`. -/
theorem integral_sq_mul_sq_sphereLaw (hn : 0 < n) {i j : Fin n} (hij : i ≠ j) :
    ∫ θ, θ i ^ 2 * θ j ^ 2 ∂(sphereLaw n) = 1 / ((n : ℝ) * ((n : ℝ) + 2)) := by
  have h := integral_sq_mul_sq_eq_third hn hij
  rw [integral_pow_four_sphereLaw hn i] at h
  have h3 : (3 : ℝ) / ((n : ℝ) * ((n : ℝ) + 2)) = 3 * (1 / ((n : ℝ) * ((n : ℝ) + 2))) := by
    ring
  rw [h3] at h
  linarith

/-- **The second moment**: `∫ θ_i² dσ = 1/n`. -/
theorem integral_sq_sphereLaw (hn : 0 < n) (i : Fin n) :
    ∫ θ, θ i ^ 2 ∂(sphereLaw n) = 1 / (n : ℝ) := by
  classical
  have hpt : ∀ θ : Fin n → ℝ, (θ ⬝ᵥ θ) ^ 1 = ∑ a : Fin n, θ a ^ 2 := by
    intro θ
    simp [dotProduct, pow_two]
  have hone := integral_dotProduct_self_pow hn 1
  rw [funext hpt,
    integral_finsetSum _ (fun a _ => integrable_coord_pow hn a 2)] at hone
  rw [Finset.sum_congr rfl (fun a _ =>
      integral_comp_coord_sphereLaw (F := fun t : ℝ => t ^ 2)
        (measurable_id.pow_const 2) a i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hone
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  field_simp at hone ⊢
  linarith [hone]

end

end UniqueGames.EldanMoshkovitz
