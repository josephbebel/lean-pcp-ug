import UniqueGames.EldanMoshkovitz.ProjectedHermite.Polynomial
import UniqueGames.EldanMoshkovitz.Slab.Equator

/-!
# The fixed-axis polynomial section for the `h₂` term

Fix a coordinate normal `e_l` and a point `x`.  The equatorial average
`y ↦ 𝔼_θ ⟨P_{θ^⊥} H_k(x), P_{θ^⊥} H_k(y)⟩` in Proposition 6.2.3 of Eldan–Moshkovitz, with `θ`
uniform on the equator orthogonal to `e_l`, is a polynomial in `y` of total degree at most `k`.
This file constructs the representing multivariate polynomial and proves the evaluation
identity, exchanging the finite tensor sums with the equatorial integral.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix

noncomputable section

/-! ## The equatorial support bound -/

lemma ae_abs_le_one_equatorialLaw {N : ℕ} (hN : 0 < N) (l : Fin (N + 1)) :
    ∀ᵐ θ ∂(equatorialLaw N l), ∀ i, |θ i| ≤ 1 := by
  rw [equatorialLaw, ae_map_iff (measurable_equatorialEmbedding N l).aemeasurable]
  · filter_upwards [ae_abs_le_one_sphereLaw hN] with y hy
    intro i
    refine Fin.succAboveCases l ?_ (fun j => ?_) i
    · simp [equatorialEmbedding]
    · simpa using hy j
  · have hset :
        {θ : Fin (N + 1) → ℝ | ∀ i, |θ i| ≤ 1} =
          ⋂ i : Fin (N + 1), {θ : Fin (N + 1) → ℝ | |θ i| ≤ 1} := by
      ext θ
      simp
    rw [hset]
    exact MeasurableSet.iInter (fun i => measurableSet_le
      (measurable_abs.comp (measurable_pi_apply i)) measurable_const)

/-! ## An equatorial section -/

/-- The polynomial in `y` representing the equatorial average
`𝔼_θ ⟨P_{θ^⊥} H_k(x), P_{θ^⊥} H_k(y)⟩`: the sum over index tuples `I, J` of the equatorial
moment `𝔼_θ (P_{θ^⊥} H_k(x))_I ∏ⱼ P_{θ^⊥}(J j, I j)` times the Hermite polynomial of the
multiplicities of `J`. -/
def equatorialProjectedHermiteSectionPolynomial {N k : ℕ}
    (l : Fin (N + 1)) (x : Fin (N + 1) → ℝ) :
    MvPolynomial (Fin (N + 1)) ℝ :=
  ∑ I : Fin k → Fin (N + 1), ∑ J : Fin k → Fin (N + 1),
    MvPolynomial.C
      (∫ θ : Fin (N + 1) → ℝ,
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
          ∏ j : Fin k, projPerpMatrix θ (J j) (I j)
          ∂(equatorialLaw N l)) *
      hermiteMultiPolynomial (multIdx J)

lemma totalDegree_equatorialProjectedHermiteSectionPolynomial_le
    {N k : ℕ} (l : Fin (N + 1)) (x : Fin (N + 1) → ℝ) :
    (equatorialProjectedHermiteSectionPolynomial (k := k) l x).totalDegree ≤ k := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro I hI
  apply MvPolynomial.totalDegree_finsetSum_le
  intro J hJ
  calc
    (MvPolynomial.C _ * hermiteMultiPolynomial (multIdx J)).totalDegree ≤
        (MvPolynomial.C _).totalDegree +
          (hermiteMultiPolynomial (multIdx J)).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + ∑ i : Fin (N + 1), multIdx J i := by
      exact add_le_add
        (by rw [MvPolynomial.totalDegree_C])
        (totalDegree_hermiteMultiPolynomial_le _)
    _ = k := by
      rw [zero_add]
      exact multiDegree_multIdx J

lemma integrable_equatorialProjectedHermiteSection_coefficient
    {N k : ℕ} (hN : 0 < N) (l : Fin (N + 1))
    (x : Fin (N + 1) → ℝ) (I J : Fin k → Fin (N + 1)) :
    Integrable (fun θ : Fin (N + 1) → ℝ =>
      applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
        ∏ j, projPerpMatrix θ (J j) (I j)) (equatorialLaw N l) := by
  have hproj (a b : Fin (N + 1)) :
      Measurable (fun θ : Fin (N + 1) → ℝ => projPerpMatrix θ a b) :=
    (measurable_matrix_entry a b).comp measurable_projPerpMatrix
  have hmeas : Measurable (fun θ : Fin (N + 1) → ℝ =>
      applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
        ∏ j, projPerpMatrix θ (J j) (I j)) := by
    have hprod (K : Fin k → Fin (N + 1)) :
        Measurable (fun θ => ∏ j, projPerpMatrix θ (K j) (I j)) :=
      Finset.measurable_fun_prod Finset.univ fun j _ => hproj (K j) (I j)
    have hTensor :
        Measurable (fun θ => applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I) := by
      unfold applyTensor
      exact Finset.measurable_fun_sum Finset.univ fun K _ =>
        (measurable_const (a := hermiteTensorEntry x K)).mul (hprod K)
    exact hTensor.mul (hprod J)
  have hbound : ∀ᵐ θ ∂(equatorialLaw N l),
      ‖applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
        ∏ j, projPerpMatrix θ (J j) (I j)‖ ≤
        (∑ J' : Fin k → Fin (N + 1),
          ‖hermiteTensorEntry x J'‖ * (2 : ℝ) ^ k) * (2 : ℝ) ^ k := by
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
    have hprod (J' : Fin k → Fin (N + 1)) :
        ‖∏ j, projPerpMatrix θ (J' j) (I j)‖ ≤ (2 : ℝ) ^ k := by
      rw [norm_prod]
      calc
        ∏ j : Fin k, ‖projPerpMatrix θ (J' j) (I j)‖ ≤
            ∏ j : Fin k, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun j hj => norm_nonneg _)
            (fun j hj => hentry (J' j) (I j))
        _ = (2 : ℝ) ^ k := by simp
    have hsum :
        ‖applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I‖ ≤
          ∑ J' : Fin k → Fin (N + 1),
            ‖hermiteTensorEntry x J'‖ * (2 : ℝ) ^ k := by
      unfold applyTensor
      calc
        ‖∑ J' : Fin k → Fin (N + 1),
            hermiteTensorEntry x J' *
              ∏ j, projPerpMatrix θ (J' j) (I j)‖ ≤
            ∑ J' : Fin k → Fin (N + 1),
              ‖hermiteTensorEntry x J' *
                ∏ j, projPerpMatrix θ (J' j) (I j)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ J' : Fin k → Fin (N + 1),
            ‖hermiteTensorEntry x J'‖ * (2 : ℝ) ^ k := by
          gcongr with J' hJ'
          rw [norm_mul]
          gcongr
          exact hprod J'
    calc
      ‖applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
          ∏ j, projPerpMatrix θ (J j) (I j)‖ =
        ‖applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I‖ *
          ‖∏ j, projPerpMatrix θ (J j) (I j)‖ := by rw [norm_mul]
      _ ≤ (∑ J' : Fin k → Fin (N + 1),
            ‖hermiteTensorEntry x J'‖ * (2 : ℝ) ^ k) * (2 : ℝ) ^ k := by
        gcongr
        exact hprod J
  have hmem : MemLp (fun θ : Fin (N + 1) → ℝ =>
      applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
        ∏ j, projPerpMatrix θ (J j) (I j)) (2 : ENNReal) (equatorialLaw N l) :=
    MemLp.of_bound hmeas.aestronglyMeasurable _ hbound
  exact hmem.integrable (by norm_num)

/-! ## Evaluation of the section -/

lemma equatorialProjectedHermiteSection_inner_exchange {N k : ℕ}
    (l : Fin (N + 1)) (A : (Fin (N + 1) → ℝ) → ℝ)
    (hy : (Fin k → Fin (N + 1)) → ℝ)
    (I : Fin k → Fin (N + 1))
    (hterm : ∀ J,
      Integrable (fun θ =>
        A θ * (hy J * ∏ j, projPerpMatrix θ (J j) (I j)))
        (equatorialLaw N l)) :
    ∑ J,
        ∫ θ, (A θ * ∏ j, projPerpMatrix θ (J j) (I j)) * hy J
          ∂(equatorialLaw N l) =
      ∫ θ, A θ * applyTensor (projPerpMatrix θ) (fun J => hy J) I
          ∂(equatorialLaw N l) := by
  calc
    ∑ J, ∫ θ, (A θ * ∏ j, projPerpMatrix θ (J j) (I j)) * hy J
          ∂(equatorialLaw N l) =
        ∑ J, ∫ θ, A θ * (hy J * ∏ j, projPerpMatrix θ (J j) (I j))
          ∂(equatorialLaw N l) := by
      apply Finset.sum_congr rfl
      intro J hJ
      apply integral_congr_ae
      filter_upwards [] with θ
      ring
    _ = ∫ θ, ∑ J, A θ * (hy J * ∏ j, projPerpMatrix θ (J j) (I j))
          ∂(equatorialLaw N l) := by
      exact (integral_finsetSum (μ := equatorialLaw N l)
        (Finset.univ : Finset (Fin k → Fin (N + 1)))
        (fun J hJ => hterm J)).symm
    _ = ∫ θ, A θ * applyTensor (projPerpMatrix θ) (fun J => hy J) I
          ∂(equatorialLaw N l) := by
      apply integral_congr_ae
      filter_upwards [] with θ
      rw [applyTensor, Finset.mul_sum]

/-- Evaluation identity for `equatorialProjectedHermiteSectionPolynomial`: its value at `y` is
`𝔼_θ ∑_I (P_{θ^⊥} H_k(x))_I (P_{θ^⊥} H_k(y))_I`, `θ` uniform on the equator orthogonal to
`e_l`. -/
theorem eval_equatorialProjectedHermiteSectionPolynomial {N k : ℕ}
    (hN : 0 < N) (l : Fin (N + 1))
    (x y : Fin (N + 1) → ℝ) :
    MvPolynomial.eval y (equatorialProjectedHermiteSectionPolynomial (k := k) l x) =
      ∫ θ : Fin (N + 1) → ℝ,
        ∑ I : Fin k → Fin (N + 1),
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
          ∂(equatorialLaw N l) := by
  simp only [equatorialProjectedHermiteSectionPolynomial, MvPolynomial.eval_sum,
    MvPolynomial.eval_mul, MvPolynomial.eval_C,
    eval_hermiteMultiPolynomial]
  have hcoeff (I J : Fin k → Fin (N + 1)) :
      Integrable (fun θ : Fin (N + 1) → ℝ =>
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
          ∏ j : Fin k, projPerpMatrix θ (J j) (I j))
        (equatorialLaw N l) :=
    integrable_equatorialProjectedHermiteSection_coefficient hN l x I J
  have hinner (I : Fin k → Fin (N + 1)) :
      ∑ J : Fin k → Fin (N + 1),
          (∫ θ : Fin (N + 1) → ℝ,
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
              ∏ j : Fin k, projPerpMatrix θ (J j) (I j)
              ∂(equatorialLaw N l)) * hermiteTensorEntry y J =
        ∫ θ : Fin (N + 1) → ℝ,
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
            ∂(equatorialLaw N l) := by
    calc
      ∑ J : Fin k → Fin (N + 1),
          (∫ θ : Fin (N + 1) → ℝ,
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
              ∏ j : Fin k, projPerpMatrix θ (J j) (I j)
              ∂(equatorialLaw N l)) * hermiteTensorEntry y J =
          ∑ J : Fin k → Fin (N + 1),
            ∫ θ : Fin (N + 1) → ℝ,
              (applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
                ∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
                hermiteTensorEntry y J ∂(equatorialLaw N l) := by
            apply Finset.sum_congr rfl
            intro J hJ
            rw [integral_mul_const]
      _ = ∫ θ : Fin (N + 1) → ℝ,
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
              applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
            ∂(equatorialLaw N l) := by
            apply equatorialProjectedHermiteSection_inner_exchange l
            intro J
            simpa [mul_assoc, mul_left_comm, mul_comm] using
              (hcoeff I J).mul_const (hermiteTensorEntry y J)
  have houter (I : Fin k → Fin (N + 1)) :
      Integrable (fun θ : Fin (N + 1) → ℝ =>
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I)
        (equatorialLaw N l) := by
    have hsum : Integrable (fun θ : Fin (N + 1) → ℝ =>
        ∑ J : Fin k → Fin (N + 1),
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
            (hermiteTensorEntry y J *
              ∏ j : Fin k, projPerpMatrix θ (J j) (I j)))
        (equatorialLaw N l) := by
      apply integrable_finsetSum
      intro J hJ
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (hcoeff I J).mul_const (hermiteTensorEntry y J)
    simpa only [applyTensor, Finset.mul_sum] using hsum
  calc
    ∑ I : Fin k → Fin (N + 1), ∑ J : Fin k → Fin (N + 1),
        (∫ θ : Fin (N + 1) → ℝ,
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
            ∏ j : Fin k, projPerpMatrix θ (J j) (I j)
            ∂(equatorialLaw N l)) * hermiteTensorEntry y J =
      ∑ I : Fin k → Fin (N + 1),
        ∫ θ : Fin (N + 1) → ℝ,
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
          ∂(equatorialLaw N l) := by
        apply Finset.sum_congr rfl
        intro I hI
        exact hinner I
    _ = ∫ θ : Fin (N + 1) → ℝ,
        ∑ I : Fin k → Fin (N + 1),
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
          ∂(equatorialLaw N l) := by
        exact (integral_finsetSum (μ := equatorialLaw N l)
          (Finset.univ : Finset (Fin k → Fin (N + 1)))
          (fun I hI => houter I)).symm

/-- The fixed-axis equatorial average `y ↦ 𝔼_θ ⟨P_{θ^⊥} H_k(x), P_{θ^⊥} H_k(y)⟩` is a polynomial
in `y` of total degree at most `k`.  This is the algebraic step for the `h₂` part of
Proposition 6.2.3. -/
theorem exists_equatorialProjectedHermiteSectionPolynomial {N k : ℕ}
    (hN : 0 < N) (l : Fin (N + 1)) (x : Fin (N + 1) → ℝ) :
    ∃ p : MvPolynomial (Fin (N + 1)) ℝ,
      p.totalDegree ≤ k ∧
        ∀ y : Fin (N + 1) → ℝ,
          MvPolynomial.eval y p =
            ∫ θ : Fin (N + 1) → ℝ,
              ∑ I : Fin k → Fin (N + 1),
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
                  applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
                ∂(equatorialLaw N l) := by
  refine ⟨equatorialProjectedHermiteSectionPolynomial (k := k) l x,
    totalDegree_equatorialProjectedHermiteSectionPolynomial_le l x, ?_⟩
  intro y
  exact eval_equatorialProjectedHermiteSectionPolynomial hN l x y

end
end UniqueGames.EldanMoshkovitz
