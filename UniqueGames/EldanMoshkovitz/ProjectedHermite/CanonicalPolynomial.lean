import UniqueGames.EldanMoshkovitz.ProjectedHermite.EquatorialPolynomial

/-!
# Canonical-coordinate polynomial form for the `h₂` term

The proof of Proposition 6.2.3 of Eldan–Moshkovitz first rotates `x` to a coordinate axis and
`y` into a coordinate plane containing that axis.  This file proves the corresponding
polynomial statement for the equatorial projected-Hermite kernel: with `x = a e_l` and
`y = b e_l + c e_m`, the kernel `𝔼_θ ⟨P_{θ^⊥} H_k(x), P_{θ^⊥} H_k(y)⟩` (with `θ` uniform on the
equator orthogonal to `e_l`) is the evaluation at `(a, b, c)` of an explicit polynomial
`canonicalH2Polynomial` in three variables of total degree at most `2k`.  The projection index
stays summed; only the finite coordinate sums inside the two tensor applications are expanded,
so that their Hermite entries become polynomials in the three coordinates.
-/

namespace UniqueGames.EldanMoshkovitz
open Gaussian

open scoped BigOperators ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian.Hermite

noncomputable section

/-! ## Canonical vectors and three polynomial coordinates -/

/-- The point `(a, b, c) ∈ ℝ³`, as a function `Fin 3 → ℝ`. -/
def canonicalCoordinates (a b c : ℝ) : Fin 3 → ℝ :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun i => Fin.elim0 i)))

@[simp] lemma canonicalCoordinates_zero (a b c : ℝ) :
    canonicalCoordinates a b c 0 = a := by
  rfl

@[simp] lemma canonicalCoordinates_one (a b c : ℝ) :
    canonicalCoordinates a b c 1 = b := by
  rfl

@[simp] lemma canonicalCoordinates_two (a b c : ℝ) :
    canonicalCoordinates a b c 2 = c := by
  rfl

/-- The vector `a e_l` in `ℝ^{N+1}`. -/
def canonicalAxisVector {N : ℕ} (l : Fin (N + 1)) (a : ℝ) : Fin (N + 1) → ℝ :=
  fun i => if i = l then a else 0

/-- The vector `b e_l + c e_m` in `ℝ^{N+1}` (for `l ≠ m`). -/
def canonicalPlaneVector {N : ℕ} (l m : Fin (N + 1)) (b c : ℝ) : Fin (N + 1) → ℝ :=
  fun i => if i = l then b else if i = m then c else 0

/-! ## Hermite polynomials on the canonical axis and plane -/

/-- The polynomial in three variables `(X₀, X₁, X₂)` whose evaluation at `(a, b, c)` is the
multivariate Hermite polynomial `H_α(a e_l)`: the factor at coordinate `l` is `h_{α l}(X₀)`, and
every other factor is the constant `h_{α i}(0)`. -/
def canonicalAxisHermitePolynomial {N : ℕ} (l : Fin (N + 1))
    (α : Fin (N + 1) → ℕ) : MvPolynomial (Fin 3) ℝ :=
  ∏ i : Fin (N + 1),
    if i = l then
      Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) (Polynomial.hermite (α i))
    else
      MvPolynomial.C (Polynomial.aeval (0 : ℝ) (Polynomial.hermite (α i)))

/-- The polynomial in three variables whose evaluation at `(a, b, c)` is `H_α(b e_l + c e_m)`
(for `l ≠ m`): the factors at `l` and `m` are `h_{α l}(X₁)` and `h_{α m}(X₂)`, and every other
factor is the constant `h_{α i}(0)`. -/
def canonicalPlaneHermitePolynomial {N : ℕ} (l m : Fin (N + 1))
    (α : Fin (N + 1) → ℕ) : MvPolynomial (Fin 3) ℝ :=
  ∏ i : Fin (N + 1),
    if i = l then
      Polynomial.aeval (MvPolynomial.X (1 : Fin 3)) (Polynomial.hermite (α i))
    else if i = m then
      Polynomial.aeval (MvPolynomial.X (2 : Fin 3)) (Polynomial.hermite (α i))
    else
      MvPolynomial.C (Polynomial.aeval (0 : ℝ) (Polynomial.hermite (α i)))

lemma eval_canonicalAxisHermitePolynomial {N : ℕ} (l : Fin (N + 1))
    (α : Fin (N + 1) → ℕ) (a b c : ℝ) :
    MvPolynomial.eval (canonicalCoordinates a b c)
        (canonicalAxisHermitePolynomial l α) =
      hermiteMulti α (canonicalAxisVector l a) := by
  simp only [canonicalAxisHermitePolynomial, MvPolynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hil : i = l
  · simp [hil, canonicalCoordinates, canonicalAxisVector, eval_polynomial_aeval_X]
  · simp [hil, canonicalAxisVector]

lemma eval_canonicalPlaneHermitePolynomial {N : ℕ} (l m : Fin (N + 1))
    (h : l ≠ m) (α : Fin (N + 1) → ℕ) (a b c : ℝ) :
    MvPolynomial.eval (canonicalCoordinates a b c)
        (canonicalPlaneHermitePolynomial l m α) =
      hermiteMulti α (canonicalPlaneVector l m b c) := by
  simp only [canonicalPlaneHermitePolynomial, MvPolynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hil : i = l
  · rw [hil]
    simp
    rw [eval_polynomial_aeval_X, canonicalCoordinates_one]
    simp [canonicalPlaneVector]
  · by_cases him : i = m
    · rw [him]
      simp [Ne.symm h]
      rw [eval_polynomial_aeval_X, canonicalCoordinates_two]
      simp [canonicalPlaneVector, Ne.symm h]
    · simp [hil, him, canonicalPlaneVector]

lemma totalDegree_canonicalAxisHermitePolynomial_le {N : ℕ}
    (l : Fin (N + 1)) (α : Fin (N + 1) → ℕ) :
    (canonicalAxisHermitePolynomial l α).totalDegree ≤ ∑ i : Fin (N + 1), α i := by
  calc
    (canonicalAxisHermitePolynomial l α).totalDegree ≤
        ∑ i : Fin (N + 1),
          (if i = l then
            (Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) (Polynomial.hermite (α i)) :
              MvPolynomial (Fin 3) ℝ)
          else
            MvPolynomial.C (Polynomial.aeval (0 : ℝ) (Polynomial.hermite (α i)))).totalDegree :=
      MvPolynomial.totalDegree_finsetProd (Finset.univ : Finset (Fin (N + 1))) _
    _ ≤ ∑ i : Fin (N + 1), α i := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hil : i = l
      · simp only [ite_eq_left hil]
        simpa only [Polynomial.natDegree_hermite] using
          (totalDegree_aeval_X_le (0 : Fin 3) (Polynomial.hermite (α i)))
      · simp only [ite_eq_right hil]
        simp

lemma totalDegree_canonicalPlaneHermitePolynomial_le {N : ℕ}
    (l m : Fin (N + 1)) (α : Fin (N + 1) → ℕ) :
    (canonicalPlaneHermitePolynomial l m α).totalDegree ≤ ∑ i : Fin (N + 1), α i := by
  calc
    (canonicalPlaneHermitePolynomial l m α).totalDegree ≤
        ∑ i : Fin (N + 1),
          (if i = l then
            (Polynomial.aeval (MvPolynomial.X (1 : Fin 3)) (Polynomial.hermite (α i)) :
              MvPolynomial (Fin 3) ℝ)
          else if i = m then
            Polynomial.aeval (MvPolynomial.X (2 : Fin 3)) (Polynomial.hermite (α i))
          else
            MvPolynomial.C (Polynomial.aeval (0 : ℝ) (Polynomial.hermite (α i)))).totalDegree :=
      MvPolynomial.totalDegree_finsetProd (Finset.univ : Finset (Fin (N + 1))) _
    _ ≤ ∑ i : Fin (N + 1), α i := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hil : i = l
      · simp only [ite_eq_left hil]
        simpa only [Polynomial.natDegree_hermite] using
          (totalDegree_aeval_X_le (1 : Fin 3) (Polynomial.hermite (α i)))
      · by_cases him : i = m
        · simp only [ite_eq_right hil, ite_eq_left him]
          simpa only [Polynomial.natDegree_hermite] using
            (totalDegree_aeval_X_le (2 : Fin 3) (Polynomial.hermite (α i)))
        · simp only [ite_eq_right hil, ite_eq_right him]
          simp

/-! ## Integrability of the projection coefficient -/

lemma integrable_equatorialProjectionProduct_mul {N k : ℕ} (hN : 0 < N)
    (l : Fin (N + 1)) (I J K : Fin k → Fin (N + 1)) :
    Integrable (fun θ : Fin (N + 1) → ℝ =>
      (∏ j, projPerpMatrix θ (J j) (I j)) *
        ∏ j, projPerpMatrix θ (K j) (I j)) (equatorialLaw N l) := by
  have hproj (a b : Fin (N + 1)) :
      Measurable (fun θ : Fin (N + 1) → ℝ => projPerpMatrix θ a b) :=
    (measurable_matrix_entry a b).comp measurable_projPerpMatrix
  have hmeas : Measurable (fun θ : Fin (N + 1) → ℝ =>
      (∏ j, projPerpMatrix θ (J j) (I j)) *
        ∏ j, projPerpMatrix θ (K j) (I j)) := by
    exact (Finset.measurable_fun_prod Finset.univ (fun j _ => hproj (J j) (I j))).mul
      (Finset.measurable_fun_prod Finset.univ (fun j _ => hproj (K j) (I j)))
  have hbound : ∀ᵐ θ ∂(equatorialLaw N l),
      ‖(∏ j, projPerpMatrix θ (J j) (I j)) *
        ∏ j, projPerpMatrix θ (K j) (I j)‖ ≤
        (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
    filter_upwards [ae_abs_le_one_equatorialLaw hN l] with θ hθ
    have hentry (a b : Fin (N + 1)) :
        ‖projPerpMatrix θ a b‖ ≤ (2 : ℝ) := by
      rw [projPerpMatrix_apply]
      calc
        ‖(if a = b then (1 : ℝ) else 0) - θ a * θ b‖ ≤
            ‖(if a = b then (1 : ℝ) else 0)‖ + ‖θ a * θ b‖ :=
          norm_sub_le _ _
        _ ≤ 1 + (‖θ a‖ * ‖θ b‖) := by
          gcongr
          · by_cases hab : a = b <;> simp [hab]
          · rw [norm_mul]
        _ ≤ 1 + 1 * 1 := by
          gcongr
          · simpa [Real.norm_eq_abs] using hθ a
          · simpa [Real.norm_eq_abs] using hθ b
        _ = 2 := by norm_num
    have hprod (L : Fin k → Fin (N + 1)) :
        ‖∏ j, projPerpMatrix θ (L j) (I j)‖ ≤ (2 : ℝ) ^ k := by
      rw [norm_prod]
      calc
        ∏ j : Fin k, ‖projPerpMatrix θ (L j) (I j)‖ ≤
            ∏ j : Fin k, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun j hj => norm_nonneg _)
            (fun j hj => hentry (L j) (I j))
        _ = (2 : ℝ) ^ k := by simp
    rw [norm_mul]
    exact mul_le_mul (hprod J) (hprod K) (norm_nonneg _) (by positivity)
  have hmem : MemLp (fun θ : Fin (N + 1) → ℝ =>
      (∏ j, projPerpMatrix θ (J j) (I j)) *
        ∏ j, projPerpMatrix θ (K j) (I j)) (2 : ENNReal) (equatorialLaw N l) :=
    MemLp.of_bound hmeas.aestronglyMeasurable _ hbound
  exact hmem.integrable (by norm_num)

/-! ## The canonical polynomial and its degree -/

/-- The three-variable polynomial representing the equatorial `h₂` kernel in canonical
coordinates: the sum over index tuples `I, J, K` of the equatorial moment
`𝔼_θ ∏ⱼ P_{θ^⊥}(J j, I j) · ∏ⱼ P_{θ^⊥}(K j, I j)` times the axis Hermite polynomial of the
multiplicities of `J` and the plane Hermite polynomial of the multiplicities of `K`. -/
def canonicalH2Polynomial {N k : ℕ} (l m : Fin (N + 1)) :
    MvPolynomial (Fin 3) ℝ :=
  ∑ I : Fin k → Fin (N + 1), ∑ J : Fin k → Fin (N + 1), ∑ K : Fin k → Fin (N + 1),
    MvPolynomial.C
      (∫ θ : Fin (N + 1) → ℝ,
        (∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
          ∏ j : Fin k, projPerpMatrix θ (K j) (I j)
        ∂(equatorialLaw N l)) *
      canonicalAxisHermitePolynomial l (multIdx J) *
      canonicalPlaneHermitePolynomial l m (multIdx K)

lemma totalDegree_canonicalH2Polynomial_le {N k : ℕ}
    (l m : Fin (N + 1)) :
    (canonicalH2Polynomial (k := k) l m).totalDegree ≤ 2 * k := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro I hI
  apply MvPolynomial.totalDegree_finsetSum_le
  intro J hJ
  apply MvPolynomial.totalDegree_finsetSum_le
  intro K hK
  calc
    (MvPolynomial.C _ * canonicalAxisHermitePolynomial l (multIdx J) *
        canonicalPlaneHermitePolynomial l m (multIdx K)).totalDegree ≤
        (MvPolynomial.C _ * canonicalAxisHermitePolynomial l (multIdx J)).totalDegree +
          (canonicalPlaneHermitePolynomial l m (multIdx K)).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ (MvPolynomial.C _).totalDegree +
          (canonicalAxisHermitePolynomial l (multIdx J)).totalDegree +
          (canonicalPlaneHermitePolynomial l m (multIdx K)).totalDegree := by
      gcongr
      exact MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + k + k := by
      gcongr
      · rw [MvPolynomial.totalDegree_C]
      · calc
          (canonicalAxisHermitePolynomial l (multIdx J)).totalDegree ≤
              ∑ i : Fin (N + 1), multIdx J i :=
            totalDegree_canonicalAxisHermitePolynomial_le l (multIdx J)
          _ = k := by simpa [multiDegree] using (multiDegree_multIdx J)
      · calc
          (canonicalPlaneHermitePolynomial l m (multIdx K)).totalDegree ≤
              ∑ i : Fin (N + 1), multIdx K i :=
            totalDegree_canonicalPlaneHermitePolynomial_le l m (multIdx K)
          _ = k := by simpa [multiDegree] using (multiDegree_multIdx K)
    _ = 2 * k := by ring

/-! ## Evaluation: finite tensor expansion followed by the equatorial integral -/

set_option maxHeartbeats 1000000 in
/-- Evaluating `canonicalH2Polynomial` at `(a, b, c)` gives the equatorial kernel
`𝔼_θ ∑_I (P_{θ^⊥} H_k(a e_l))_I · (P_{θ^⊥} H_k(b e_l + c e_m))_I`, `θ` uniform on the equator
orthogonal to `e_l`, for `l ≠ m` and `0 < N`. -/
theorem eval_canonicalH2Polynomial {N k : ℕ} (hN : 0 < N)
    (l m : Fin (N + 1)) (hm : l ≠ m) (a b c : ℝ) :
    MvPolynomial.eval (canonicalCoordinates a b c) (canonicalH2Polynomial (k := k) l m) =
      ∫ θ : Fin (N + 1) → ℝ,
        ∑ I : Fin k → Fin (N + 1),
          applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry (canonicalAxisVector l a)) I *
            applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry (canonicalPlaneVector l m b c)) I
        ∂(equatorialLaw N l) := by
  simp only [canonicalH2Polynomial, MvPolynomial.eval_sum, MvPolynomial.eval_mul,
    MvPolynomial.eval_C, eval_canonicalAxisHermitePolynomial,
    eval_canonicalPlaneHermitePolynomial l m hm]
  have hcoeff (I J K : Fin k → Fin (N + 1)) :
      Integrable (fun θ : Fin (N + 1) → ℝ =>
        (∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
          ∏ j : Fin k, projPerpMatrix θ (K j) (I j)) (equatorialLaw N l) :=
    integrable_equatorialProjectionProduct_mul hN l I J K
  have hinner (I : Fin k → Fin (N + 1)) :
      ∑ J : Fin k → Fin (N + 1), ∑ K : Fin k → Fin (N + 1),
          (∫ θ : Fin (N + 1) → ℝ,
            (∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
              ∏ j : Fin k, projPerpMatrix θ (K j) (I j)
            ∂(equatorialLaw N l)) *
            hermiteMulti (multIdx J) (canonicalAxisVector l a) *
            hermiteMulti (multIdx K) (canonicalPlaneVector l m b c) =
        ∫ θ : Fin (N + 1) → ℝ,
          applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry (canonicalAxisVector l a)) I *
            applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry (canonicalPlaneVector l m b c)) I
          ∂(equatorialLaw N l) := by
    calc
      ∑ J : Fin k → Fin (N + 1), ∑ K : Fin k → Fin (N + 1),
          (∫ θ : Fin (N + 1) → ℝ,
            (∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
              ∏ j : Fin k, projPerpMatrix θ (K j) (I j)
            ∂(equatorialLaw N l)) *
            hermiteMulti (multIdx J) (canonicalAxisVector l a) *
            hermiteMulti (multIdx K) (canonicalPlaneVector l m b c) =
        ∑ J : Fin k → Fin (N + 1), ∑ K : Fin k → Fin (N + 1),
          ∫ θ : Fin (N + 1) → ℝ,
            ((∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
              ∏ j : Fin k, projPerpMatrix θ (K j) (I j)) *
              (hermiteMulti (multIdx J) (canonicalAxisVector l a) *
                hermiteMulti (multIdx K) (canonicalPlaneVector l m b c))
            ∂(equatorialLaw N l) := by
        apply Finset.sum_congr rfl
        intro J hJ
        apply Finset.sum_congr rfl
        intro K hK
        calc
          (∫ θ : Fin (N + 1) → ℝ,
              (∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
                ∏ j : Fin k, projPerpMatrix θ (K j) (I j)
              ∂(equatorialLaw N l)) *
              hermiteMulti (multIdx J) (canonicalAxisVector l a) *
              hermiteMulti (multIdx K) (canonicalPlaneVector l m b c) =
            (∫ θ : Fin (N + 1) → ℝ,
              (∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
                ∏ j : Fin k, projPerpMatrix θ (K j) (I j)
              ∂(equatorialLaw N l)) *
              (hermiteMulti (multIdx J) (canonicalAxisVector l a) *
                hermiteMulti (multIdx K) (canonicalPlaneVector l m b c)) := by
            ring
          _ = ∫ θ : Fin (N + 1) → ℝ,
              ((∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
                ∏ j : Fin k, projPerpMatrix θ (K j) (I j)) *
                (hermiteMulti (multIdx J) (canonicalAxisVector l a) *
                  hermiteMulti (multIdx K) (canonicalPlaneVector l m b c))
              ∂(equatorialLaw N l) := by rw [integral_mul_const]
          _ = ∫ θ : Fin (N + 1) → ℝ,
              (hermiteMulti (multIdx J) (canonicalAxisVector l a) *
                  hermiteMulti (multIdx K) (canonicalPlaneVector l m b c) *
                  ∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
                ∏ j : Fin k, projPerpMatrix θ (K j) (I j)
              ∂(equatorialLaw N l) := by
            apply integral_congr_ae
            filter_upwards [] with θ
            ring
          _ = ∫ θ : Fin (N + 1) → ℝ,
              ((∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
                ∏ j : Fin k, projPerpMatrix θ (K j) (I j)) *
                (hermiteMulti (multIdx J) (canonicalAxisVector l a) *
                  hermiteMulti (multIdx K) (canonicalPlaneVector l m b c))
              ∂(equatorialLaw N l) := by
            apply integral_congr_ae
            filter_upwards [] with θ
            ring
    _ = ∫ θ : Fin (N + 1) → ℝ,
          ∑ J : Fin k → Fin (N + 1), ∑ K : Fin k → Fin (N + 1),
            ((∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
              ∏ j : Fin k, projPerpMatrix θ (K j) (I j)) *
              (hermiteMulti (multIdx J) (canonicalAxisVector l a) *
                hermiteMulti (multIdx K) (canonicalPlaneVector l m b c))
          ∂(equatorialLaw N l) := by
        have hKint (J : Fin k → Fin (N + 1)) :
            Integrable
              (fun θ : Fin (N + 1) → ℝ =>
                ∑ K : Fin k → Fin (N + 1),
                  ((∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
                    ∏ j : Fin k, projPerpMatrix θ (K j) (I j)) *
                    (hermiteMulti (multIdx J) (canonicalAxisVector l a) *
                      hermiteMulti (multIdx K) (canonicalPlaneVector l m b c)))
              (equatorialLaw N l) := by
          exact integrable_finsetSum (Finset.univ : Finset (Fin k → Fin (N + 1)))
            (fun K hK =>
              (hcoeff I J K).mul_const
                (hermiteMulti (multIdx J) (canonicalAxisVector l a) *
                  hermiteMulti (multIdx K) (canonicalPlaneVector l m b c)))
        calc
          ∑ J : Fin k → Fin (N + 1), ∑ K : Fin k → Fin (N + 1),
              ∫ θ : Fin (N + 1) → ℝ,
                ((∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
                  ∏ j : Fin k, projPerpMatrix θ (K j) (I j)) *
                  (hermiteMulti (multIdx J) (canonicalAxisVector l a) *
                    hermiteMulti (multIdx K) (canonicalPlaneVector l m b c))
                ∂(equatorialLaw N l) =
            ∑ J : Fin k → Fin (N + 1),
              ∫ θ : Fin (N + 1) → ℝ,
                ∑ K : Fin k → Fin (N + 1),
                  ((∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
                    ∏ j : Fin k, projPerpMatrix θ (K j) (I j)) *
                    (hermiteMulti (multIdx J) (canonicalAxisVector l a) *
                      hermiteMulti (multIdx K) (canonicalPlaneVector l m b c))
                ∂(equatorialLaw N l) := by
              apply Finset.sum_congr rfl
              intro J hJ
              exact (integral_finsetSum (μ := equatorialLaw N l)
                (Finset.univ : Finset (Fin k → Fin (N + 1)))
                (fun K hK => (hcoeff I J K).mul_const
                  (hermiteMulti (multIdx J) (canonicalAxisVector l a) *
                    hermiteMulti (multIdx K) (canonicalPlaneVector l m b c)))).symm
          _ = ∫ θ : Fin (N + 1) → ℝ,
                ∑ J : Fin k → Fin (N + 1), ∑ K : Fin k → Fin (N + 1),
                  ((∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
                    ∏ j : Fin k, projPerpMatrix θ (K j) (I j)) *
                    (hermiteMulti (multIdx J) (canonicalAxisVector l a) *
                      hermiteMulti (multIdx K) (canonicalPlaneVector l m b c))
                ∂(equatorialLaw N l) := by
              exact (integral_finsetSum (μ := equatorialLaw N l)
                (Finset.univ : Finset (Fin k → Fin (N + 1)))
                (fun J hJ => hKint J)).symm
    _ = ∫ θ : Fin (N + 1) → ℝ,
          (∑ J : Fin k → Fin (N + 1),
            hermiteMulti (multIdx J) (canonicalAxisVector l a) *
              ∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
          (∑ K : Fin k → Fin (N + 1),
            hermiteMulti (multIdx K) (canonicalPlaneVector l m b c) *
              ∏ j : Fin k, projPerpMatrix θ (K j) (I j))
          ∂(equatorialLaw N l) := by
        apply integral_congr_ae
        filter_upwards [] with θ
        rw [Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro J hJ
        apply Finset.sum_congr rfl
        intro K hK
        ring
    _ = ∫ θ : Fin (N + 1) → ℝ,
          applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry (canonicalAxisVector l a)) I *
            applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry (canonicalPlaneVector l m b c)) I
          ∂(equatorialLaw N l) := by
        apply integral_congr_ae
        filter_upwards [] with θ
        simp only [applyTensor, hermiteTensorEntry]
  calc
    ∑ I : Fin k → Fin (N + 1), ∑ J : Fin k → Fin (N + 1), ∑ K : Fin k → Fin (N + 1),
        (∫ θ : Fin (N + 1) → ℝ,
          (∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
            ∏ j : Fin k, projPerpMatrix θ (K j) (I j)
          ∂(equatorialLaw N l)) *
          hermiteMulti (multIdx J) (canonicalAxisVector l a) *
          hermiteMulti (multIdx K) (canonicalPlaneVector l m b c) =
      ∑ I : Fin k → Fin (N + 1),
        ∫ θ : Fin (N + 1) → ℝ,
          applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry (canonicalAxisVector l a)) I *
            applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry (canonicalPlaneVector l m b c)) I
          ∂(equatorialLaw N l) := by
        apply Finset.sum_congr rfl
        intro I hI
        exact hinner I
    _ = ∫ θ : Fin (N + 1) → ℝ,
        ∑ I : Fin k → Fin (N + 1),
          applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry (canonicalAxisVector l a)) I *
            applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry (canonicalPlaneVector l m b c)) I
        ∂(equatorialLaw N l) := by
        have houter (I : Fin k → Fin (N + 1)) :
            Integrable (fun θ : Fin (N + 1) → ℝ =>
              applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry (canonicalAxisVector l a)) I *
                applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry (canonicalPlaneVector l m b c)) I)
              (equatorialLaw N l) := by
          have hsum :
              Integrable (fun θ : Fin (N + 1) → ℝ =>
                ∑ J : Fin k → Fin (N + 1), ∑ K : Fin k → Fin (N + 1),
                  ((∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
                    ∏ j : Fin k, projPerpMatrix θ (K j) (I j)) *
                    (hermiteMulti (multIdx J) (canonicalAxisVector l a) *
                      hermiteMulti (multIdx K) (canonicalPlaneVector l m b c)))
                (equatorialLaw N l) := by
            apply integrable_finsetSum (Finset.univ : Finset (Fin k → Fin (N + 1)))
            intro J hJ
            exact integrable_finsetSum (Finset.univ : Finset (Fin k → Fin (N + 1)))
              (fun K hK =>
                (hcoeff I J K).mul_const
                  (hermiteMulti (multIdx J) (canonicalAxisVector l a) *
                    hermiteMulti (multIdx K) (canonicalPlaneVector l m b c)))
          apply hsum.congr
          filter_upwards [] with θ
          simp only [applyTensor, hermiteTensorEntry]
          rw [Finset.sum_mul_sum]
          apply Finset.sum_congr rfl
          intro J hJ
          apply Finset.sum_congr rfl
          intro K hK
          ring
        exact (integral_finsetSum (μ := equatorialLaw N l)
          (Finset.univ : Finset (Fin k → Fin (N + 1)))
          (fun I hI => houter I)).symm

end
end UniqueGames.EldanMoshkovitz
