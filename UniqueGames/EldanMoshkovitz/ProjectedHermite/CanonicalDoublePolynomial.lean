import UniqueGames.EldanMoshkovitz.ProjectedHermite.CanonicalPolynomial
import UniqueGames.EldanMoshkovitz.Slab.DoubleEquator

/-!
# Canonical codimension-two polynomial form for the `h₁` term

Part of the pointwise slab limits of Proposition 6.2.3 of Eldan–Moshkovitz (ECCC TR20-093). The
codimension-two equatorial kernel
`∫ ∑_I (P_θ H_k(a e_N))_I (P_θ H_k(b e_N + c e_{N+1}))_I dσ(θ)`, where `P_θ = I - θ θᵀ` and `θ`
is uniform on the equator orthogonal to the last two coordinates, is written as the evaluation at
`(a, b, c)` of an explicit polynomial `canonicalH1Polynomial` in three variables, of total degree
at most `2 k` (`eval_canonicalH1Polynomial`, `totalDegree_canonicalH1Polynomial_le`). The last
two coordinates `N` and `N + 1` serve as the normal plane of the equator.
-/

namespace UniqueGames.EldanMoshkovitz
open Gaussian

open scoped BigOperators ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian.Hermite

noncomputable section

/-! ## The canonical normal-plane coordinates -/

/-- The first normal coordinate `N` of `Fin (N + 2)`. -/
def canonicalDoubleAxisIndex (N : ℕ) : Fin (N + 2) :=
  Fin.castSucc (Fin.last N)

/-- The second normal coordinate `N + 1` of `Fin (N + 2)`. -/
def canonicalDoublePlaneIndex (N : ℕ) : Fin (N + 2) :=
  Fin.last (N + 1)

lemma canonicalDoubleAxisIndex_ne_planeIndex (N : ℕ) :
    canonicalDoubleAxisIndex N ≠ canonicalDoublePlaneIndex N := by
  intro h
  have hv := congrArg Fin.val h
  simp [canonicalDoubleAxisIndex, canonicalDoublePlaneIndex] at hv

/-! ## Integrability on the codimension-two equator -/

lemma integrable_equatorialLaw2ProjectionProduct_mul {N k : ℕ} (hN : 0 < N)
    (I J K : Fin k → Fin (N + 2)) :
    Integrable (fun θ : Fin (N + 2) → ℝ =>
      (∏ j, projPerpMatrix θ (J j) (I j)) *
        ∏ j, projPerpMatrix θ (K j) (I j)) (equatorialLaw2 N) := by
  have hproj (a b : Fin (N + 2)) :
      Measurable (fun θ : Fin (N + 2) → ℝ => projPerpMatrix θ a b) :=
    (measurable_matrix_entry a b).comp measurable_projPerpMatrix
  have hmeas : Measurable (fun θ : Fin (N + 2) → ℝ =>
      (∏ j, projPerpMatrix θ (J j) (I j)) *
        ∏ j, projPerpMatrix θ (K j) (I j)) := by
    exact (measurable_projPerpMatrix_prod I J).mul (measurable_projPerpMatrix_prod I K)
  have hbound : ∀ᵐ θ ∂(equatorialLaw2 N),
      ‖(∏ j, projPerpMatrix θ (J j) (I j)) *
        ∏ j, projPerpMatrix θ (K j) (I j)‖ ≤
        (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
    filter_upwards [ae_equatorialLaw2_dotProduct_self N hN] with θ hθ
    have hentry (a b : Fin (N + 2)) :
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
          · simpa [Real.norm_eq_abs] using
              (abs_le_one_of_dotProduct_self_eq_one hθ a)
          · simpa [Real.norm_eq_abs] using
              (abs_le_one_of_dotProduct_self_eq_one hθ b)
        _ = 2 := by norm_num
    have hprod (L : Fin k → Fin (N + 2)) :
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
  have hmem : MemLp (fun θ : Fin (N + 2) → ℝ =>
      (∏ j, projPerpMatrix θ (J j) (I j)) *
        ∏ j, projPerpMatrix θ (K j) (I j)) (2 : ENNReal) (equatorialLaw2 N) :=
    MemLp.of_bound hmeas.aestronglyMeasurable _ hbound
  exact hmem.integrable (by norm_num)

/-! ## The canonical polynomial and its degree -/

/-- The three-variable polynomial `∑_{I,J,K} c_{IJK} H_J(X₀ e_N) H_K(X₁ e_N + X₂ e_{N+1})`, whose
coefficient `c_{IJK} = ∫ ∏_j (P_θ)_{J j, I j} ∏_j (P_θ)_{K j, I j}` is an integral over the
codimension-two equator. -/
def canonicalH1Polynomial {N k : ℕ} : MvPolynomial (Fin 3) ℝ :=
  ∑ I : Fin k → Fin (N + 2), ∑ J : Fin k → Fin (N + 2), ∑ K : Fin k → Fin (N + 2),
    MvPolynomial.C
      (∫ θ : Fin (N + 2) → ℝ,
        (∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
          ∏ j : Fin k, projPerpMatrix θ (K j) (I j)
        ∂(equatorialLaw2 N)) *
      canonicalAxisHermitePolynomial (canonicalDoubleAxisIndex N) (multIdx J) *
      canonicalPlaneHermitePolynomial (canonicalDoubleAxisIndex N)
        (canonicalDoublePlaneIndex N) (multIdx K)

lemma totalDegree_canonicalH1Polynomial_le {N k : ℕ} :
    (canonicalH1Polynomial (N := N) (k := k)).totalDegree ≤ 2 * k := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro I hI
  apply MvPolynomial.totalDegree_finsetSum_le
  intro J hJ
  apply MvPolynomial.totalDegree_finsetSum_le
  intro K hK
  calc
    (MvPolynomial.C _ *
        canonicalAxisHermitePolynomial (canonicalDoubleAxisIndex N) (multIdx J) *
        canonicalPlaneHermitePolynomial (canonicalDoubleAxisIndex N)
          (canonicalDoublePlaneIndex N) (multIdx K)).totalDegree ≤
        (MvPolynomial.C _ *
            canonicalAxisHermitePolynomial (canonicalDoubleAxisIndex N) (multIdx J)).totalDegree +
          (canonicalPlaneHermitePolynomial (canonicalDoubleAxisIndex N)
            (canonicalDoublePlaneIndex N) (multIdx K)).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ (MvPolynomial.C _).totalDegree +
          (canonicalAxisHermitePolynomial (canonicalDoubleAxisIndex N) (multIdx J)).totalDegree +
          (canonicalPlaneHermitePolynomial (canonicalDoubleAxisIndex N)
            (canonicalDoublePlaneIndex N) (multIdx K)).totalDegree := by
      gcongr
      exact MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + k + k := by
      gcongr
      · rw [MvPolynomial.totalDegree_C]
      · calc
          (canonicalAxisHermitePolynomial (canonicalDoubleAxisIndex N) (multIdx J)).totalDegree ≤
              ∑ i : Fin (N + 2), multIdx J i :=
            totalDegree_canonicalAxisHermitePolynomial_le
              (canonicalDoubleAxisIndex N) (multIdx J)
          _ = k := by simpa [multiDegree] using (multiDegree_multIdx J)
      · calc
          (canonicalPlaneHermitePolynomial (canonicalDoubleAxisIndex N)
              (canonicalDoublePlaneIndex N) (multIdx K)).totalDegree ≤
              ∑ i : Fin (N + 2), multIdx K i :=
            totalDegree_canonicalPlaneHermitePolynomial_le
              (canonicalDoubleAxisIndex N) (canonicalDoublePlaneIndex N) (multIdx K)
          _ = k := by simpa [multiDegree] using (multiDegree_multIdx K)
    _ = 2 * k := by ring

/-! ## Evaluation: finite tensor expansion followed by the codimension-two integral -/

set_option maxHeartbeats 1000000 in
/-- Evaluating `canonicalH1Polynomial` at `(a, b, c)` gives the codimension-two equatorial kernel
`∫ ∑_I (P_θ H_k(a e_N))_I (P_θ H_k(b e_N + c e_{N+1}))_I dσ(θ)`. -/
theorem eval_canonicalH1Polynomial {N k : ℕ} (hN : 0 < N) (a b c : ℝ) :
    MvPolynomial.eval (canonicalCoordinates a b c)
        (canonicalH1Polynomial (N := N) (k := k)) =
      ∫ θ : Fin (N + 2) → ℝ,
        ∑ I : Fin k → Fin (N + 2),
          applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry
                (canonicalAxisVector (canonicalDoubleAxisIndex N) a)) I *
            applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry
                (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                  (canonicalDoublePlaneIndex N) b c)) I
        ∂(equatorialLaw2 N) := by
  have hindex := canonicalDoubleAxisIndex_ne_planeIndex N
  simp only [canonicalH1Polynomial, MvPolynomial.eval_sum, MvPolynomial.eval_mul,
    MvPolynomial.eval_C, eval_canonicalAxisHermitePolynomial,
    eval_canonicalPlaneHermitePolynomial (canonicalDoubleAxisIndex N)
      (canonicalDoublePlaneIndex N) hindex]
  have hcoeff (I J K : Fin k → Fin (N + 2)) :
      Integrable (fun θ : Fin (N + 2) → ℝ =>
        (∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
          ∏ j : Fin k, projPerpMatrix θ (K j) (I j)) (equatorialLaw2 N) :=
    integrable_equatorialLaw2ProjectionProduct_mul hN I J K
  have hinner (I : Fin k → Fin (N + 2)) :
      ∑ J : Fin k → Fin (N + 2), ∑ K : Fin k → Fin (N + 2),
          (∫ θ : Fin (N + 2) → ℝ,
            (∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
              ∏ j : Fin k, projPerpMatrix θ (K j) (I j)
            ∂(equatorialLaw2 N)) *
            hermiteMulti (multIdx J)
              (canonicalAxisVector (canonicalDoubleAxisIndex N) a) *
            hermiteMulti (multIdx K)
              (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                (canonicalDoublePlaneIndex N) b c) =
        ∫ θ : Fin (N + 2) → ℝ,
          applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry
                (canonicalAxisVector (canonicalDoubleAxisIndex N) a)) I *
            applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry
                (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                  (canonicalDoublePlaneIndex N) b c)) I
          ∂(equatorialLaw2 N) := by
    calc
      ∑ J : Fin k → Fin (N + 2), ∑ K : Fin k → Fin (N + 2),
          (∫ θ : Fin (N + 2) → ℝ,
            (∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
              ∏ j : Fin k, projPerpMatrix θ (K j) (I j)
            ∂(equatorialLaw2 N)) *
            hermiteMulti (multIdx J)
              (canonicalAxisVector (canonicalDoubleAxisIndex N) a) *
            hermiteMulti (multIdx K)
              (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                (canonicalDoublePlaneIndex N) b c) =
        ∑ J : Fin k → Fin (N + 2), ∑ K : Fin k → Fin (N + 2),
          ∫ θ : Fin (N + 2) → ℝ,
            ((∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
              ∏ j : Fin k, projPerpMatrix θ (K j) (I j)) *
              (hermiteMulti (multIdx J)
                  (canonicalAxisVector (canonicalDoubleAxisIndex N) a) *
                hermiteMulti (multIdx K)
                  (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                    (canonicalDoublePlaneIndex N) b c))
            ∂(equatorialLaw2 N) := by
        apply Finset.sum_congr rfl
        intro J hJ
        apply Finset.sum_congr rfl
        intro K hK
        calc
          (∫ θ : Fin (N + 2) → ℝ,
              (∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
                ∏ j : Fin k, projPerpMatrix θ (K j) (I j)
              ∂(equatorialLaw2 N)) *
              hermiteMulti (multIdx J)
                (canonicalAxisVector (canonicalDoubleAxisIndex N) a) *
              hermiteMulti (multIdx K)
                (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                  (canonicalDoublePlaneIndex N) b c) =
            (∫ θ : Fin (N + 2) → ℝ,
              (∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
                ∏ j : Fin k, projPerpMatrix θ (K j) (I j)
              ∂(equatorialLaw2 N)) *
              (hermiteMulti (multIdx J)
                  (canonicalAxisVector (canonicalDoubleAxisIndex N) a) *
                hermiteMulti (multIdx K)
                  (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                    (canonicalDoublePlaneIndex N) b c)) := by
            ring
          _ = ∫ θ : Fin (N + 2) → ℝ,
              ((∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
                ∏ j : Fin k, projPerpMatrix θ (K j) (I j)) *
                (hermiteMulti (multIdx J)
                    (canonicalAxisVector (canonicalDoubleAxisIndex N) a) *
                  hermiteMulti (multIdx K)
                    (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                      (canonicalDoublePlaneIndex N) b c))
              ∂(equatorialLaw2 N) := by rw [integral_mul_const]
          _ = ∫ θ : Fin (N + 2) → ℝ,
              (hermiteMulti (multIdx J)
                  (canonicalAxisVector (canonicalDoubleAxisIndex N) a) *
                  hermiteMulti (multIdx K)
                    (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                      (canonicalDoublePlaneIndex N) b c) *
                  ∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
                ∏ j : Fin k, projPerpMatrix θ (K j) (I j)
              ∂(equatorialLaw2 N) := by
            apply integral_congr_ae
            filter_upwards [] with θ
            ring
          _ = ∫ θ : Fin (N + 2) → ℝ,
              ((∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
                ∏ j : Fin k, projPerpMatrix θ (K j) (I j)) *
                (hermiteMulti (multIdx J)
                    (canonicalAxisVector (canonicalDoubleAxisIndex N) a) *
                  hermiteMulti (multIdx K)
                    (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                      (canonicalDoublePlaneIndex N) b c))
              ∂(equatorialLaw2 N) := by
            apply integral_congr_ae
            filter_upwards [] with θ
            ring
    _ = ∫ θ : Fin (N + 2) → ℝ,
          ∑ J : Fin k → Fin (N + 2), ∑ K : Fin k → Fin (N + 2),
            ((∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
              ∏ j : Fin k, projPerpMatrix θ (K j) (I j)) *
              (hermiteMulti (multIdx J)
                  (canonicalAxisVector (canonicalDoubleAxisIndex N) a) *
                hermiteMulti (multIdx K)
                  (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                    (canonicalDoublePlaneIndex N) b c))
          ∂(equatorialLaw2 N) := by
        have hKint (J : Fin k → Fin (N + 2)) :
            Integrable
              (fun θ : Fin (N + 2) → ℝ =>
                ∑ K : Fin k → Fin (N + 2),
                  ((∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
                    ∏ j : Fin k, projPerpMatrix θ (K j) (I j)) *
                    (hermiteMulti (multIdx J)
                        (canonicalAxisVector (canonicalDoubleAxisIndex N) a) *
                      hermiteMulti (multIdx K)
                        (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                          (canonicalDoublePlaneIndex N) b c)))
              (equatorialLaw2 N) := by
          exact integrable_finsetSum (Finset.univ : Finset (Fin k → Fin (N + 2)))
            (fun K hK =>
              (hcoeff I J K).mul_const
                (hermiteMulti (multIdx J)
                    (canonicalAxisVector (canonicalDoubleAxisIndex N) a) *
                  hermiteMulti (multIdx K)
                    (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                      (canonicalDoublePlaneIndex N) b c)))
        calc
          ∑ J : Fin k → Fin (N + 2), ∑ K : Fin k → Fin (N + 2),
              ∫ θ : Fin (N + 2) → ℝ,
                ((∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
                  ∏ j : Fin k, projPerpMatrix θ (K j) (I j)) *
                  (hermiteMulti (multIdx J)
                      (canonicalAxisVector (canonicalDoubleAxisIndex N) a) *
                    hermiteMulti (multIdx K)
                      (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                        (canonicalDoublePlaneIndex N) b c))
                ∂(equatorialLaw2 N) =
            ∑ J : Fin k → Fin (N + 2),
              ∫ θ : Fin (N + 2) → ℝ,
                ∑ K : Fin k → Fin (N + 2),
                  ((∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
                    ∏ j : Fin k, projPerpMatrix θ (K j) (I j)) *
                    (hermiteMulti (multIdx J)
                        (canonicalAxisVector (canonicalDoubleAxisIndex N) a) *
                      hermiteMulti (multIdx K)
                        (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                          (canonicalDoublePlaneIndex N) b c))
                ∂(equatorialLaw2 N) := by
              apply Finset.sum_congr rfl
              intro J hJ
              exact (integral_finsetSum (μ := equatorialLaw2 N)
                (Finset.univ : Finset (Fin k → Fin (N + 2)))
                (fun K hK => (hcoeff I J K).mul_const
                  (hermiteMulti (multIdx J)
                      (canonicalAxisVector (canonicalDoubleAxisIndex N) a) *
                    hermiteMulti (multIdx K)
                      (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                        (canonicalDoublePlaneIndex N) b c)))).symm
          _ = ∫ θ : Fin (N + 2) → ℝ,
                ∑ J : Fin k → Fin (N + 2), ∑ K : Fin k → Fin (N + 2),
                  ((∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
                    ∏ j : Fin k, projPerpMatrix θ (K j) (I j)) *
                    (hermiteMulti (multIdx J)
                        (canonicalAxisVector (canonicalDoubleAxisIndex N) a) *
                      hermiteMulti (multIdx K)
                        (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                          (canonicalDoublePlaneIndex N) b c))
                ∂(equatorialLaw2 N) := by
              exact (integral_finsetSum (μ := equatorialLaw2 N)
                (Finset.univ : Finset (Fin k → Fin (N + 2)))
                (fun J hJ => hKint J)).symm
    _ = ∫ θ : Fin (N + 2) → ℝ,
          (∑ J : Fin k → Fin (N + 2),
            hermiteMulti (multIdx J)
                (canonicalAxisVector (canonicalDoubleAxisIndex N) a) *
              ∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
          (∑ K : Fin k → Fin (N + 2),
            hermiteMulti (multIdx K)
                (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                  (canonicalDoublePlaneIndex N) b c) *
              ∏ j : Fin k, projPerpMatrix θ (K j) (I j))
          ∂(equatorialLaw2 N) := by
        apply integral_congr_ae
        filter_upwards [] with θ
        rw [Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro J hJ
        apply Finset.sum_congr rfl
        intro K hK
        ring
    _ = ∫ θ : Fin (N + 2) → ℝ,
          applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry
                (canonicalAxisVector (canonicalDoubleAxisIndex N) a)) I *
            applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry
                (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                  (canonicalDoublePlaneIndex N) b c)) I
          ∂(equatorialLaw2 N) := by
        apply integral_congr_ae
        filter_upwards [] with θ
        simp only [applyTensor, hermiteTensorEntry]
  calc
    ∑ I : Fin k → Fin (N + 2), ∑ J : Fin k → Fin (N + 2), ∑ K : Fin k → Fin (N + 2),
        (∫ θ : Fin (N + 2) → ℝ,
          (∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
            ∏ j : Fin k, projPerpMatrix θ (K j) (I j)
          ∂(equatorialLaw2 N)) *
          hermiteMulti (multIdx J)
              (canonicalAxisVector (canonicalDoubleAxisIndex N) a) *
          hermiteMulti (multIdx K)
              (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                (canonicalDoublePlaneIndex N) b c) =
      ∑ I : Fin k → Fin (N + 2),
        ∫ θ : Fin (N + 2) → ℝ,
          applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry
                (canonicalAxisVector (canonicalDoubleAxisIndex N) a)) I *
            applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry
                (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                  (canonicalDoublePlaneIndex N) b c)) I
          ∂(equatorialLaw2 N) := by
        apply Finset.sum_congr rfl
        intro I hI
        exact hinner I
    _ = ∫ θ : Fin (N + 2) → ℝ,
        ∑ I : Fin k → Fin (N + 2),
          applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry
                (canonicalAxisVector (canonicalDoubleAxisIndex N) a)) I *
            applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry
                (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                  (canonicalDoublePlaneIndex N) b c)) I
        ∂(equatorialLaw2 N) := by
        have houter (I : Fin k → Fin (N + 2)) :
            Integrable (fun θ : Fin (N + 2) → ℝ =>
              applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry
                    (canonicalAxisVector (canonicalDoubleAxisIndex N) a)) I *
                applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry
                    (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                      (canonicalDoublePlaneIndex N) b c)) I)
              (equatorialLaw2 N) := by
          have hsum :
              Integrable (fun θ : Fin (N + 2) → ℝ =>
                ∑ J : Fin k → Fin (N + 2), ∑ K : Fin k → Fin (N + 2),
                  ((∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
                    ∏ j : Fin k, projPerpMatrix θ (K j) (I j)) *
                    (hermiteMulti (multIdx J)
                        (canonicalAxisVector (canonicalDoubleAxisIndex N) a) *
                      hermiteMulti (multIdx K)
                        (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                          (canonicalDoublePlaneIndex N) b c)))
                (equatorialLaw2 N) := by
            apply integrable_finsetSum (Finset.univ : Finset (Fin k → Fin (N + 2)))
            intro J hJ
            exact integrable_finsetSum (Finset.univ : Finset (Fin k → Fin (N + 2)))
              (fun K hK =>
                (hcoeff I J K).mul_const
                  (hermiteMulti (multIdx J)
                      (canonicalAxisVector (canonicalDoubleAxisIndex N) a) *
                    hermiteMulti (multIdx K)
                      (canonicalPlaneVector (canonicalDoubleAxisIndex N)
                        (canonicalDoublePlaneIndex N) b c)))
          apply hsum.congr
          filter_upwards [] with θ
          simp only [applyTensor, hermiteTensorEntry]
          rw [Finset.sum_mul_sum]
          apply Finset.sum_congr rfl
          intro J hJ
          apply Finset.sum_congr rfl
          intro K hK
          ring
        exact (integral_finsetSum (μ := equatorialLaw2 N)
          (Finset.univ : Finset (Fin k → Fin (N + 2)))
          (fun I hI => houter I)).symm

end
end UniqueGames.EldanMoshkovitz
