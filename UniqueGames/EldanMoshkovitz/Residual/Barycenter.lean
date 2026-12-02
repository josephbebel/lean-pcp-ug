import UniqueGames.EldanMoshkovitz.Frame.TopBridge
import UniqueGames.EldanMoshkovitz.Residual.Heat
import UniqueGames.EldanMoshkovitz.PointwiseCombination

/-!
# The deleted-normal frame and the coefficient bound of §6.3

The canonical residual calculation of §6.3 of Eldan–Moshkovitz reads the degree-`k` tensor in an
orthonormal basis whose last vector is the hyperplane normal.  A finite-dimensional identity
turns the full projected tensor norm, at the level of squares, into the sum over the paper's
carrier `[n-1]^k` of tuples avoiding that normal
(`sum_sq_applyTensor_lastColumnProj_eq_sum_sq_rotated_basis`).  Combined with the scalar
assembly of `UniqueGames.EldanMoshkovitz.Residual.Assembly`, this writes the restriction defect
of the radial model as a sum of squares of residual, heat and unperturbed terms (equations (20)
and (21)), proves that the unperturbed source lies in `L²`, and bounds the defect by
`C ‖p‖² (a⁴ + 1/(N+2)²)` uniformly over polynomials of bounded degree
(`exists_hsNormSqDefect_canonicalResidual_le_of_natDegree_le`).
-/

open scoped BigOperators
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-! ## The frame obtained by deleting the last column -/

/-- The `m × (m+1)` matrix whose rows are the first `m` columns of a square matrix `Q`; for
orthogonal `Q` these rows are an orthonormal basis of the complement of the last column. -/
def deleteLastFrame {m : ℕ} (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin m) (Fin (m + 1)) ℝ :=
  Matrix.of fun j i => Q i j.castSucc

lemma deleteLastFrame_isCoIsometry {m : ℕ}
    {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hQ : IsCoIsometry Q) :
    IsCoIsometry (deleteLastFrame Q) := by
  rw [IsCoIsometry]
  have hQTQ : Q.transpose * Q = 1 :=
    transpose_mul_self_of_isCoIsometry_square hQ
  funext j j'
  have h := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ =>
      M j.castSucc j'.castSucc) hQTQ
  simpa [deleteLastFrame, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h

lemma deleteLastFrame_mulVec_last_eq_zero {m : ℕ}
    {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hQ : IsCoIsometry Q) :
    deleteLastFrame Q *ᵥ (Q *ᵥ Pi.single (Fin.last m) (1 : ℝ)) = 0 := by
  have hQTQ : Q.transpose * Q = 1 :=
    transpose_mul_self_of_isCoIsometry_square hQ
  funext j
  have h := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ =>
      M j.castSucc (Fin.last m)) hQTQ
  simpa [deleteLastFrame, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct, Pi.single_apply] using h

lemma deleteLastFrame_last_unit {m : ℕ}
    {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hQ : IsCoIsometry Q) :
    (Q *ᵥ Pi.single (Fin.last m) (1 : ℝ)) ⬝ᵥ
        (Q *ᵥ Pi.single (Fin.last m) (1 : ℝ)) = 1 := by
  rw [dotProduct_mulVec_mulVec hQ]
  simp

/-! ## The rotated tangent frame -/

/-- For a co-isometry `Q` with last column `ν`, the squared Hilbert–Schmidt norm of `P_{ν^⊥} T` is
the sum of the squared coefficients `T(Q e_{J 1}, …, Q e_{J k})` over tuples `J` with entries in
the first `m` columns, i.e. avoiding the normal column. -/
theorem sum_sq_applyTensor_lastColumnProj_eq_sum_sq_rotated_basis
    {m k : ℕ} {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hQ : IsCoIsometry Q) (T : (Fin k → Fin (m + 1)) → ℝ) :
    ∑ I : Fin k → Fin (m + 1),
        (applyTensor
          (projPerpMatrix (Q *ᵥ Pi.single (Fin.last m) (1 : ℝ))) T I) ^ 2 =
      ∑ J : Fin k → Fin m,
        (tensorForm T (fun j =>
          Q *ᵥ Pi.single ((J j).castSucc) (1 : ℝ))) ^ 2 := by
  have hA := deleteLastFrame_isCoIsometry hQ
  have hP := transpose_mul_self_eq_projPerpMatrix hA (by omega)
    (deleteLastFrame_last_unit hQ) (deleteLastFrame_mulVec_last_eq_zero hQ)
  have hnorm := norm_sq_applyRectTensor_eq_norm_sq_applyTensor hA T
  have hnorm' :
      ∑ I : Fin k → Fin (m + 1),
          (applyTensor
            (projPerpMatrix (Q *ᵥ Pi.single (Fin.last m) (1 : ℝ))) T I) ^ 2 =
        ∑ J : Fin k → Fin m, (applyRectTensor (deleteLastFrame Q) T J) ^ 2 := by
    rw [← hP]
    exact hnorm.symm
  rw [hnorm']
  apply Finset.sum_congr rfl
  intro J hJ
  congr 1
  simp [applyRectTensor, tensorForm, deleteLastFrame]

/-! ## The barycenter coefficients in the rotated frame -/

lemma tensorForm_barycenter_difference_eq_integral_rotated
    {n k : ℕ} (θ : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (J : Fin k → Fin n)
    (hplane : ∀ I : Fin k → Fin n,
      Integrable (fun x => f x * hermiteTensorEntry x I) (gaussianHyperplane θ))
    (hfull : ∀ I : Fin k → Fin n,
      Integrable (fun x => f x * hermiteTensorEntry x I) (gaussianPi n)) :
    tensorForm
        (fun I : Fin k → Fin n =>
          barycenterHyperplane k θ f I - barycenter k f I)
        (fun j => Q *ᵥ Pi.single (J j) (1 : ℝ)) =
      (∫ x, f x * hermiteTensorForm x
        (fun j => Q *ᵥ Pi.single (J j) (1 : ℝ)) ∂(gaussianHyperplane θ)) -
      ∫ x, f x * hermiteTensorForm x
        (fun j => Q *ᵥ Pi.single (J j) (1 : ℝ)) ∂(gaussianPi n) := by
  let y : Fin k → (Fin n → ℝ) :=
    fun j => Q *ᵥ Pi.single (J j) (1 : ℝ)
  have hplane_sum :
      ∫ x, ∑ I : Fin k → Fin n,
          (f x * hermiteTensorEntry x I) * ∏ j, y j (I j)
          ∂(gaussianHyperplane θ) =
        ∑ I : Fin k → Fin n,
          (∫ x, f x * hermiteTensorEntry x I ∂(gaussianHyperplane θ)) *
            ∏ j, y j (I j) := by
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro I hI
      rw [integral_mul_const]
    · intro I hI
      exact (hplane I).mul_const _
  have hfull_sum :
      ∫ x, ∑ I : Fin k → Fin n,
          (f x * hermiteTensorEntry x I) * ∏ j, y j (I j)
          ∂(gaussianPi n) =
        ∑ I : Fin k → Fin n,
          (∫ x, f x * hermiteTensorEntry x I ∂(gaussianPi n)) *
            ∏ j, y j (I j) := by
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro I hI
      rw [integral_mul_const]
    · intro I hI
      exact (hfull I).mul_const _
  unfold tensorForm
  simp only [barycenterHyperplane, barycenter, Finset.sum_sub_distrib,
    sub_mul, Finset.sum_sub_distrib]
  rw [← hplane_sum, ← hfull_sum]
  apply congrArg₂ (· - ·) <;> apply integral_congr_ae
  · filter_upwards [] with x
    rw [show (∑ I : Fin k → Fin n,
        (f x * hermiteTensorEntry x I) *
          ∏ j, (Q *ᵥ Pi.single (J j) (1 : ℝ)) (I j)) =
        f x * hermiteTensorForm x
          (fun j => Q *ᵥ Pi.single (J j) (1 : ℝ)) by
      simp only [hermiteTensorForm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro I hI
      ring]
  · filter_upwards [] with x
    rw [show (∑ I : Fin k → Fin n,
        (f x * hermiteTensorEntry x I) *
          ∏ j, (Q *ᵥ Pi.single (J j) (1 : ℝ)) (I j)) =
        f x * hermiteTensorForm x
          (fun j => Q *ᵥ Pi.single (J j) (1 : ℝ)) by
      simp only [hermiteTensorForm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro I hI
      ring]

/-- The Hermite tensor entry with the `l`-th coordinate set to zero is Gaussian integrable: it is a
constant (the Hermite value at `0` in coordinate `l`) times a Hermite polynomial in the other
coordinates.  This gives integrability of the radial source coefficients on the axis
hyperplane. -/

lemma integrable_hermiteTensorEntry_update_axis
    {n k : ℕ} (l : Fin n) (I : Fin k → Fin n) :
    Integrable
      (fun x : Fin n → ℝ => hermiteTensorEntry (Function.update x l 0) I)
      (gaussianPi n) := by
  let α : Fin n → ℕ := multIdx I
  let α' : Fin n → ℕ := Function.update α l 0
  have hmem : MemLp (Gaussian.hermiteMulti α') 2 (gaussianPi n) :=
    Gaussian.Hermite.hermiteMulti_memLp_two_gaussianPi α'
  have hint : Integrable (Gaussian.hermiteMulti α') (gaussianPi n) :=
    hmem.integrable (by norm_num)
  let c : ℝ := Polynomial.aeval (0 : ℝ) (Polynomial.hermite (α l))
  have hprod (x : Fin n → ℝ) :
      Gaussian.hermiteMulti α' x =
        ∏ i ∈ Finset.univ.erase l,
          Polynomial.aeval (x i) (Polynomial.hermite (α i)) := by
    dsimp [α']
    unfold Gaussian.hermiteMulti
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    simp [Function.update]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.mem_erase] at hi
    simp [hi.1]
  have heq : (fun x : Fin n → ℝ =>
      hermiteTensorEntry (Function.update x l 0) I) =
      (fun x => c * Gaussian.hermiteMulti α' x) := by
    funext x
    change Gaussian.hermiteMulti α (Function.update x l 0) = c * Gaussian.hermiteMulti α' x
    rw [hermiteMulti_update_eq l x α 0]
    dsimp [c]
    rw [hprod]
  rw [heq]
  exact hint.const_mul c

lemma integrable_radialPolynomialFunction_mul_hermiteTensorEntry_gaussianHyperplane
    {n k : ℕ} (p : Polynomial ℝ) (l : Fin n) (I : Fin k → Fin n) :
    Integrable
      (fun x : Fin n → ℝ =>
        radialPolynomialFunction p l x * hermiteTensorEntry x I)
      (gaussianHyperplane (Pi.single l (1 : ℝ))) := by
  have hupdate : Measurable
      (fun x : Fin n → ℝ => Function.update x l 0) := by
    refine Measurable.of_eval (fun i => ?_)
    by_cases h : i = l
    · subst i
      simp [Function.update]
    · simpa [Function.update_of_ne h] using (measurable_pi_apply i :
        Measurable (fun x : Fin n → ℝ => x i))
  have hG : Measurable
      (fun x : Fin n → ℝ =>
        radialPolynomialFunction p l x * hermiteTensorEntry x I) :=
    (measurable_radialPolynomialFunction p l).mul (measurable_hermiteTensorEntry I)
  rw [gaussianHyperplane_single l]
  apply (integrable_map_measure hG.aestronglyMeasurable hupdate.aemeasurable).2
  have hentry := integrable_hermiteTensorEntry_update_axis l I
  have hrad : Measurable
      (fun x : Fin n → ℝ =>
        radialPolynomialFunction p l (Function.update x l 0)) :=
    (measurable_radialPolynomialFunction p l).comp hupdate
  have hmul := hentry.bdd_mul hrad.aestronglyMeasurable
    (ae_of_all _ (fun x =>
      norm_radialPolynomialFunction_le p l (Function.update x l 0)))
  simpa [Function.comp_def] using hmul

/-- The radial source times a rotated Hermite form, `x ↦ R(x) H_k(x)[Q e_{I 1}, …, Q e_{I k}]`, is
integrable on the hyperplane orthogonal to `Q e_l`, for a co-isometry `Q`. -/

lemma integrable_radialPolynomialFunction_mul_hermiteTensorForm_rotated_hyperplane
    {n k : ℕ} (p : Polynomial ℝ) (l : Fin n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsCoIsometry Q)
    (I : Fin k → Fin n) :
    Integrable
      (fun x : Fin n → ℝ =>
        radialPolynomialFunction p l x *
          hermiteTensorForm x (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ)))
      (gaussianHyperplane (Q *ᵥ Pi.single l (1 : ℝ))) := by
  have hQt : Q.transpose * Q = 1 :=
    transpose_mul_self_of_isCoIsometry_square hQ
  have hG : Measurable
      (fun x : Fin n → ℝ =>
        radialPolynomialFunction p l x *
          hermiteTensorForm x (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))) :=
    (measurable_radialPolynomialFunction p l).mul
      (by
        have heq : (fun x : Fin n → ℝ =>
            hermiteTensorForm x (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))) =
            (fun x => hermiteTensorEntry (Q.transpose *ᵥ x) I) := by
          funext x
          exact hermiteTensorForm_rotatedBasis hQ x I
        rw [heq]
        exact (measurable_hermiteTensorEntry I).comp (measurable_mulVec Q.transpose))
  have hupdate : Measurable
      (fun x : Fin n → ℝ => Function.update x l 0) := by
    refine Measurable.of_eval (fun i => ?_)
    by_cases h : i = l
    · subst i
      simp [Function.update]
    · simpa [Function.update_of_ne h] using (measurable_pi_apply i :
        Measurable (fun x : Fin n → ℝ => x i))
  have hentry := integrable_hermiteTensorEntry_update_axis l I
  have hrad : Measurable
      (fun x : Fin n → ℝ =>
        radialPolynomialFunction p l (Q *ᵥ Function.update x l 0)) :=
    (measurable_radialPolynomialFunction p l).comp
      ((measurable_mulVec Q).comp hupdate)
  have hmul := hentry.bdd_mul hrad.aestronglyMeasurable
    (ae_of_all _ (fun x =>
      norm_radialPolynomialFunction_le p l (Q *ᵥ Function.update x l 0)))
  rw [gaussianHyperplane_eq_map_of_isCoIsometry hQ rfl]
  apply (integrable_map_measure hG.aestronglyMeasurable
    (measurable_mulVec Q).aemeasurable).2
  rw [gaussianHyperplane_single l]
  have hGQ : Measurable
      (fun x : Fin n → ℝ =>
        radialPolynomialFunction p l (Q *ᵥ x) *
          hermiteTensorForm (Q *ᵥ x)
            (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))) :=
    hG.comp (measurable_mulVec Q)
  apply (integrable_map_measure hGQ.aestronglyMeasurable
    hupdate.aemeasurable).2
  convert hmul using 1
  funext x
  change radialPolynomialFunction p l (Q *ᵥ Function.update x l 0) *
      hermiteTensorForm (Q *ᵥ Function.update x l 0)
        (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ)) =
    radialPolynomialFunction p l (Q *ᵥ Function.update x l 0) *
      hermiteTensorEntry (Function.update x l 0) I
  rw [hermiteTensorForm_rotatedBasis hQ (Q *ᵥ Function.update x l 0) I]
  rw [Matrix.mulVec_mulVec, hQt, Matrix.one_mulVec]

lemma integrable_radialPolynomialFunction_mul_hermiteTensorEntry_rotated_hyperplane
    {n k : ℕ} (p : Polynomial ℝ) (l : Fin n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsCoIsometry Q)
    (I : Fin k → Fin n) :
    Integrable
      (fun x : Fin n → ℝ =>
        radialPolynomialFunction p l x * hermiteTensorEntry x I)
      (gaussianHyperplane (Q *ᵥ Pi.single l (1 : ℝ))) := by
  have hG : Measurable
      (fun x : Fin n → ℝ =>
        radialPolynomialFunction p l x * hermiteTensorEntry x I) :=
    (measurable_radialPolynomialFunction p l).mul (measurable_hermiteTensorEntry I)
  have hupdate : Measurable
      (fun x : Fin n → ℝ => Function.update x l 0) := by
    refine Measurable.of_eval (fun i => ?_)
    by_cases h : i = l
    · subst i
      simp [Function.update]
    · simpa [Function.update_of_ne h] using (measurable_pi_apply i :
        Measurable (fun x : Fin n → ℝ => x i))
  have hrad : Measurable
      (fun x : Fin n → ℝ =>
        radialPolynomialFunction p l (Q *ᵥ Function.update x l 0)) :=
    (measurable_radialPolynomialFunction p l).comp
      ((measurable_mulVec Q).comp hupdate)
  have hentry : ∀ K : Fin k → Fin n,
      Integrable (fun x : Fin n → ℝ =>
        hermiteTensorEntry (Function.update x l 0) K) (gaussianPi n) := by
    intro K
    exact integrable_hermiteTensorEntry_update_axis l K
  have hmul : ∀ K : Fin k → Fin n,
      Integrable (fun x : Fin n → ℝ =>
        radialPolynomialFunction p l (Q *ᵥ Function.update x l 0) *
          hermiteTensorEntry (Function.update x l 0) K) (gaussianPi n) := by
    intro K
    exact (hentry K).bdd_mul hrad.aestronglyMeasurable
      (ae_of_all _ (fun x =>
        norm_radialPolynomialFunction_le p l (Q *ᵥ Function.update x l 0)))
  rw [gaussianHyperplane_eq_map_of_isCoIsometry hQ rfl]
  apply (integrable_map_measure hG.aestronglyMeasurable
    (measurable_mulVec Q).aemeasurable).2
  rw [gaussianHyperplane_single l]
  have hGQ : Measurable
      (fun x : Fin n → ℝ =>
        radialPolynomialFunction p l (Q *ᵥ x) *
          hermiteTensorEntry (Q *ᵥ x) I) :=
    hG.comp (measurable_mulVec Q)
  apply (integrable_map_measure hGQ.aestronglyMeasurable
    hupdate.aemeasurable).2
  change Integrable (fun x : Fin n → ℝ =>
    radialPolynomialFunction p l (Q *ᵥ Function.update x l 0) *
      hermiteTensorEntry (Q *ᵥ Function.update x l 0) I) (gaussianPi n)
  have hsum : Integrable
      (∑ K ∈ (Finset.univ : Finset (Fin k → Fin n)), (fun x : Fin n → ℝ =>
        radialPolynomialFunction p l (Q *ᵥ Function.update x l 0) *
          (hermiteTensorEntry (Function.update x l 0) K *
            ∏ j, Q (I j) (K j)))) (gaussianPi n) := by
    apply integrable_finsetSum'
    intro K hK
    have hK' := (hmul K).mul_const (∏ j, Q (I j) (K j))
    simpa [mul_assoc] using hK'
  have hsum' : Integrable
      (fun x : Fin n → ℝ => ∑ K : Fin k → Fin n,
        radialPolynomialFunction p l (Q *ᵥ Function.update x l 0) *
          (hermiteTensorEntry (Function.update x l 0) K *
            ∏ j, Q (I j) (K j))) (gaussianPi n) := by
    convert hsum using 1
    funext x
    rw [Finset.sum_apply]
  convert hsum' using 1
  funext x
  rw [hermiteTensorEntry_mulVec hQ (Function.update x l 0) I]
  simp only [Finset.mul_sum]

/-- For a co-isometry `Q` with last column `ν`, the restriction defect `hsNormSqDefect k f ν` is
the sum over tuples `J` avoiding the normal column of the squared differences between the
hyperplane and full Gaussian integrals of `f` against the rotated Hermite form
`H_k(x)[Q e_{J 1}, …, Q e_{J k}]`. -/

theorem hsNormSqDefect_lastColumnProj_eq_sum_sq_rotated_difference
    {m k : ℕ} {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hQ : IsCoIsometry Q) (f : (Fin (m + 1) → ℝ) → ℝ)
    (hplane : ∀ I : Fin k → Fin (m + 1),
      Integrable (fun x => f x * hermiteTensorEntry x I)
        (gaussianHyperplane (Q *ᵥ Pi.single (Fin.last m) (1 : ℝ))))
    (hfull : ∀ I : Fin k → Fin (m + 1),
      Integrable (fun x => f x * hermiteTensorEntry x I)
        (gaussianPi (m + 1))) :
    hsNormSqDefect k f (Q *ᵥ Pi.single (Fin.last m) (1 : ℝ)) =
      ∑ J : Fin k → Fin m,
        ((∫ x, f x * hermiteTensorForm x
            (fun j => Q *ᵥ Pi.single ((J j).castSucc) (1 : ℝ))
            ∂(gaussianHyperplane (Q *ᵥ Pi.single (Fin.last m) (1 : ℝ)))) -
          ∫ x, f x * hermiteTensorForm x
            (fun j => Q *ᵥ Pi.single ((J j).castSucc) (1 : ℝ))
            ∂(gaussianPi (m + 1))) ^ 2 := by
  let T : (Fin k → Fin (m + 1)) → ℝ :=
    fun I => barycenterHyperplane k (Q *ᵥ Pi.single (Fin.last m) (1 : ℝ)) f I -
      barycenter k f I
  have hnorm := sum_sq_applyTensor_lastColumnProj_eq_sum_sq_rotated_basis hQ T
  have hsplit : ∀ I : Fin k → Fin (m + 1),
      applyTensor (projPerpMatrix (Q *ᵥ Pi.single (Fin.last m) (1 : ℝ))) T I =
        applyTensor (projPerpMatrix (Q *ᵥ Pi.single (Fin.last m) (1 : ℝ)))
            (barycenterHyperplane k (Q *ᵥ Pi.single (Fin.last m) (1 : ℝ)) f) I -
          applyTensor (projPerpMatrix (Q *ᵥ Pi.single (Fin.last m) (1 : ℝ)))
            (barycenter k f) I := by
    intro I
    simp [T, applyTensor, Finset.sum_sub_distrib, sub_mul]
  rw [hsNormSqDefect]
  calc
    ∑ I : Fin k → Fin (m + 1),
        (applyTensor (projPerpMatrix (Q *ᵥ Pi.single (Fin.last m) (1 : ℝ)))
            (barycenterHyperplane k (Q *ᵥ Pi.single (Fin.last m) (1 : ℝ)) f) I -
          applyTensor (projPerpMatrix (Q *ᵥ Pi.single (Fin.last m) (1 : ℝ)))
            (barycenter k f) I) ^ 2 =
        ∑ I : Fin k → Fin (m + 1),
          (applyTensor (projPerpMatrix (Q *ᵥ Pi.single (Fin.last m) (1 : ℝ))) T I) ^ 2 := by
      apply Finset.sum_congr rfl
      intro I hI
      rw [hsplit]
    _ = ∑ J : Fin k → Fin m,
        (tensorForm T (fun j =>
          Q *ᵥ Pi.single ((J j).castSucc) (1 : ℝ))) ^ 2 := hnorm
    _ = ∑ J : Fin k → Fin m,
        ((∫ x, f x * hermiteTensorForm x
            (fun j => Q *ᵥ Pi.single ((J j).castSucc) (1 : ℝ))
            ∂(gaussianHyperplane (Q *ᵥ Pi.single (Fin.last m) (1 : ℝ)))) -
          ∫ x, f x * hermiteTensorForm x
            (fun j => Q *ᵥ Pi.single ((J j).castSucc) (1 : ℝ))
            ∂(gaussianPi (m + 1))) ^ 2 := by
      apply Finset.sum_congr rfl
      intro J hJ
      rw [tensorForm_barycenter_difference_eq_integral_rotated _ _ _ hplane hfull]

/-! ## The deleted-normal carrier reindex -/

/-- The tangent tuple carrier is exactly the filtered full tuple carrier. -/
lemma sum_univ_castSucc_eq_sum_filter_last {N k : ℕ}
    (F : (Fin k → Fin (N + 1 + 1)) → ℝ) :
    (∑ J : Fin k → Fin (N + 1), F (fun j => (J j).castSucc)) =
      ∑ I ∈ (Finset.univ.filter (fun I : Fin k → Fin (N + 1 + 1) =>
        ∀ j, I j ≠ Fin.last (N + 1))), F I := by
  classical
  let s : Finset (Fin k → Fin (N + 1 + 1)) :=
    Finset.univ.filter (fun I => ∀ j, I j ≠ Fin.last (N + 1))
  have hbij :
      (∑ J : Fin k → Fin (N + 1), F (fun j => (J j).castSucc)) =
        ∑ I ∈ s, F I := by
    refine Finset.sum_bij (fun J _ => fun j => (J j).castSucc) ?_ ?_ ?_ ?_
    · intro J hJ
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j
      exact Fin.castSucc_ne_last _
    · intro J₁ hJ₁ J₂ hJ₂ h
      exact funext (fun j => Fin.castSucc_injective (N + 1) (congrFun h j))
    · intro I hI
      have hIs : ∀ j, I j ≠ Fin.last (N + 1) := by
        simpa [s] using (Finset.mem_filter.1 hI).2
      refine ⟨fun j => (I j).castPred (hIs j), Finset.mem_univ _, ?_⟩
      funext j
      exact Fin.castSucc_castPred (I j) (hIs j)
    · intro J hJ
      rfl
  simpa [s] using hbij

/-- The coefficient of the full perturbed residual in the rotated frame: integrating
`fullPerturbedResidualGaussian p (Q y)` against `hermiteTensorEntry y I` equals integrating
`fullPerturbedResidualGaussian p x` against the rotated Hermite form
`H_k(x)[Q e_{I 1}, …, Q e_{I k}]`.  Used before the filtered Parseval bound. -/
lemma integral_fullPerturbedResidual_rotated_coeff_eq
    {N k : ℕ} (p : Polynomial ℝ) (hN : 4 * (p.natDegree + 3) + 1 ≤ N)
    {Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ}
    (hQ : IsCoIsometry Q) (I : Fin k → Fin (N + 1 + 1)) :
    (∫ y : Fin (N + 1 + 1) → ℝ,
      fullPerturbedResidualGaussian p (Q *ᵥ y) * hermiteTensorEntry y I
        ∂(gaussianPi (N + 1 + 1))) =
      ∫ x : Fin (N + 1 + 1) → ℝ,
        fullPerturbedResidualGaussian p x *
          hermiteTensorForm x
            (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
          ∂(gaussianPi (N + 1 + 1)) := by
  have hmp : MeasurePreserving
      (fun y : Fin (N + 1 + 1) → ℝ => Q *ᵥ y)
      (gaussianPi (N + 1 + 1)) (gaussianPi (N + 1 + 1)) :=
    measurePreserving_mulVec hQ
  have hQt : Q.transpose * Q = 1 :=
    transpose_mul_self_of_isCoIsometry_square hQ
  have hres : MemLp (fullPerturbedResidualGaussian p) 2
      (gaussianPi (N + 1 + 1)) :=
    memLp_two_fullPerturbedResidualGaussian p hN
  have hF : AEStronglyMeasurable
      (fun x : Fin (N + 1 + 1) → ℝ =>
        fullPerturbedResidualGaussian p x *
          hermiteTensorEntry (Q.transpose *ᵥ x) I)
      (gaussianPi (N + 1 + 1)) := by
    exact hres.aestronglyMeasurable.mul
      ((measurable_hermiteTensorEntry I).comp
        (measurable_mulVec Q.transpose)).aestronglyMeasurable
  have hFmap : AEStronglyMeasurable
      (fun x : Fin (N + 1 + 1) → ℝ =>
        fullPerturbedResidualGaussian p x *
          hermiteTensorEntry (Q.transpose *ᵥ x) I)
      (Measure.map (fun y : Fin (N + 1 + 1) → ℝ => Q *ᵥ y)
        (gaussianPi (N + 1 + 1))) := by
    rw [hmp.map_eq]
    exact hF
  have hchange :
      (∫ x : Fin (N + 1 + 1) → ℝ,
        fullPerturbedResidualGaussian p x *
          hermiteTensorEntry (Q.transpose *ᵥ x) I
          ∂(gaussianPi (N + 1 + 1))) =
      ∫ y : Fin (N + 1 + 1) → ℝ,
        fullPerturbedResidualGaussian p (Q *ᵥ y) *
          hermiteTensorEntry y I
          ∂(gaussianPi (N + 1 + 1)) := by
    calc
      (∫ x : Fin (N + 1 + 1) → ℝ,
        fullPerturbedResidualGaussian p x *
          hermiteTensorEntry (Q.transpose *ᵥ x) I
          ∂(gaussianPi (N + 1 + 1))) =
        ∫ x : Fin (N + 1 + 1) → ℝ,
          fullPerturbedResidualGaussian p x *
            hermiteTensorEntry (Q.transpose *ᵥ x) I
            ∂(Measure.map (fun y : Fin (N + 1 + 1) → ℝ => Q *ᵥ y)
              (gaussianPi (N + 1 + 1))) := by
          rw [hmp.map_eq]
      _ = ∫ y : Fin (N + 1 + 1) → ℝ,
          fullPerturbedResidualGaussian p (Q *ᵥ y) *
            hermiteTensorEntry (Q.transpose *ᵥ (Q *ᵥ y)) I
            ∂(gaussianPi (N + 1 + 1)) := by
          exact integral_map hmp.measurable.aemeasurable hFmap
      _ = ∫ y : Fin (N + 1 + 1) → ℝ,
          fullPerturbedResidualGaussian p (Q *ᵥ y) *
            hermiteTensorEntry y I
            ∂(gaussianPi (N + 1 + 1)) := by
          apply integral_congr_ae
          filter_upwards [] with y
          rw [Matrix.mulVec_mulVec, hQt, Matrix.one_mulVec]
  calc
    (∫ y : Fin (N + 1 + 1) → ℝ,
      fullPerturbedResidualGaussian p (Q *ᵥ y) * hermiteTensorEntry y I
        ∂(gaussianPi (N + 1 + 1))) =
      ∫ x : Fin (N + 1 + 1) → ℝ,
        fullPerturbedResidualGaussian p x *
          hermiteTensorEntry (Q.transpose *ᵥ x) I
          ∂(gaussianPi (N + 1 + 1)) := hchange.symm
    _ = ∫ x : Fin (N + 1 + 1) → ℝ,
        fullPerturbedResidualGaussian p x *
          hermiteTensorForm x
            (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
          ∂(gaussianPi (N + 1 + 1)) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hermiteTensorForm_rotatedBasis hQ x I]

/-- The coefficient family of equations (20) and (21): the restriction defect of the radial model
in the canonical residual frame is the sum over tuples `J` avoiding the normal of
`(-c_hyp(J) - c_full(J) + (1 - s^{|α(J)|}) c_B(J))²`, where `c_hyp` and `c_full` are the
hyperplane and full perturbed residual coefficients, `c_B` is the Hermite coefficient of the
unperturbed source and `s = √(1 - a²)`. -/
theorem hsNormSqDefect_canonicalResidual_eq_sum_sq_residual_add_heat
    {N k : ℕ} (p : Polynomial ℝ) (a : ℝ)
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N)
    (ha : a ^ 2 ≤ 1) :
    let l : Fin (N + 1 + 1) := Fin.last (N + 1)
    let Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ :=
      canonicalResidualAffineFrame N a (Real.sqrt (1 - a ^ 2))
    let s : ℝ := Real.sqrt (1 - a ^ 2)
    let B : (Fin (N + 1 + 1) → ℝ) → ℝ := fun y =>
      p.eval
        (y (Fin.castSucc (Fin.last N)) /
          Real.sqrt (gammaNorm (fun i : Fin N =>
            y (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2)))
    hsNormSqDefect k (radialPolynomialFunction p l)
        (Q *ᵥ Pi.single l (1 : ℝ)) =
      ∑ J : Fin k → Fin (N + 1),
        (-(∫ x, radialResidualGaussianInFrame p a Q x *
            hermiteTensorForm x (fun j =>
              Q *ᵥ Pi.single ((J j).castSucc) (1 : ℝ))
            ∂(gaussianHyperplane (Q *ᵥ Pi.single l (1 : ℝ)))) -
          ∫ y, fullPerturbedResidualGaussian p (Q *ᵥ y) *
            hermiteTensorEntry y (fun j => (J j).castSucc)
            ∂(gaussianPi (N + 1 + 1)) +
          (1 - s ^ (Gaussian.multiDegree
              (canonicalResidualIntactAlpha (fun j => (J j).castSucc)))) *
            (∫ y, B y * hermiteTensorEntry y (fun j => (J j).castSucc)
              ∂(gaussianPi (N + 1 + 1)))) ^ 2 := by
  dsimp
  let l : Fin (N + 1 + 1) := Fin.last (N + 1)
  let Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ :=
    canonicalResidualAffineFrame N a (Real.sqrt (1 - a ^ 2))
  let s : ℝ := Real.sqrt (1 - a ^ 2)
  let B : (Fin (N + 1 + 1) → ℝ) → ℝ := fun y =>
    p.eval
      (y (Fin.castSucc (Fin.last N)) /
        Real.sqrt (gammaNorm (fun i : Fin N =>
          y (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2)))
  have hs : a ^ 2 + s ^ 2 = 1 := by
    dsimp [s]
    have hnonneg : 0 ≤ 1 - a ^ 2 := by linarith
    rw [Real.sq_sqrt hnonneg]
    ring
  have hQ : IsCoIsometry Q := by
    dsimp [Q]
    exact canonicalResidualAffineFrame_isCoIsometry N a s hs
  have hplane : ∀ I : Fin k → Fin (N + 1 + 1),
      Integrable (fun x => radialPolynomialFunction p l x * hermiteTensorEntry x I)
        (gaussianHyperplane (Q *ᵥ Pi.single l (1 : ℝ))) := by
    intro I
    exact integrable_radialPolynomialFunction_mul_hermiteTensorEntry_rotated_hyperplane
      p l Q hQ I
  have hfull : ∀ I : Fin k → Fin (N + 1 + 1),
      Integrable (fun x => radialPolynomialFunction p l x * hermiteTensorEntry x I)
        (gaussianPi (N + 1 + 1)) := by
    intro I
    exact integrable_radialPolynomialFunction_mul_hermiteTensorEntry p l I
  rw [hsNormSqDefect_lastColumnProj_eq_sum_sq_rotated_difference hQ
    (radialPolynomialFunction p l) hplane hfull]
  apply Finset.sum_congr rfl
  intro J hJ
  have hI : ∀ j, (J j).castSucc ≠ l := by
    intro j h
    have hv := congrArg Fin.val h
    dsimp [l] at hv
    omega
  have hsource :=
    canonicalResidualAffineFrame_source_difference_eq_residual_add_heat
      p a hN (fun j => (J j).castSucc) hI ha
  have hsource' :
      (∫ x, radialPolynomialFunction p l x *
          hermiteTensorForm x (fun j => Q *ᵥ
            Pi.single ((J j).castSucc) (1 : ℝ))
          ∂(gaussianHyperplane (Q *ᵥ Pi.single l (1 : ℝ)))) -
        ∫ x, radialPolynomialFunction p l x *
          hermiteTensorForm x (fun j => Q *ᵥ
            Pi.single ((J j).castSucc) (1 : ℝ))
          ∂(gaussianPi (N + 1 + 1)) =
      -(∫ x, radialResidualGaussianInFrame p a Q x *
          hermiteTensorForm x (fun j => Q *ᵥ
            Pi.single ((J j).castSucc) (1 : ℝ))
          ∂(gaussianHyperplane (Q *ᵥ Pi.single l (1 : ℝ)))) -
        ∫ y, fullPerturbedResidualGaussian p (Q *ᵥ y) *
          hermiteTensorEntry y (fun j => (J j).castSucc)
          ∂(gaussianPi (N + 1 + 1)) +
        (1 - s ^ (Gaussian.multiDegree
            (canonicalResidualIntactAlpha (fun j => (J j).castSucc)))) *
          (∫ y, B y * hermiteTensorEntry y (fun j => (J j).castSucc)
            ∂(gaussianPi (N + 1 + 1))) := by
    simpa [l, Q, s, B] using hsource
  rw [hsource']

/-! ## The coefficient mass of the unperturbed source -/

/-- The unperturbed source `x ↦ p(x_N / √(|Γ|² / (N+2)))`, with `Γ` the tail coordinates, is in
`L²` of the Gaussian for `N ≥ 4(deg p + 3) + 1`.  The proof works in the product coordinates of
the scalar §6.3 estimate; the polynomial growth bound leaves one even power of the radial
argument, which `integrable_radialArg_pow` covers. -/

theorem memLp_two_canonicalResidualIntact
    (p : Polynomial ℝ) {N : ℕ}
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N) :
    MemLp
      (fun x : Fin (N + 1 + 1) → ℝ =>
        p.eval
          (x (Fin.castSucc (Fin.last N)) /
            Real.sqrt (gammaNorm (fun i : Fin N =>
              x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))))
      2 (_root_.gaussianPi (N + 1 + 1)) := by
  let q : ℕ := p.natDegree
  have hqN : 2 * q + 1 ≤ N := by
    dsimp [q]
    omega
  have hpow :
      Integrable
        (fun z : ℝ × (Fin N → ℝ) => radialArg z ^ (2 * q))
        (residualLaw N) :=
    integrable_radialArg_pow hqN
  have hbase :
      Integrable
        (fun z : ℝ × (Fin N → ℝ) => 1 + radialArg z ^ (2 * q))
        (residualLaw N) :=
    (integrable_const (1 : ℝ)).add hpow
  have hdom :
      Integrable
        (fun z : ℝ × (Fin N → ℝ) =>
          (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * q) *
            (1 + radialArg z ^ (2 * q)))
        (residualLaw N) :=
    hbase.const_mul ((absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * q))
  have hradmeas :
      Measurable (radialArg : (ℝ × (Fin N → ℝ)) → ℝ) := by
    unfold radialArg
    exact measurable_fst.div
      (((measurable_gammaNorm N).comp measurable_snd).pow_const 2 |>.div
        measurable_const |>.sqrt)
  have hBmeas0 :
      Measurable
        (fun z : ℝ × (Fin N → ℝ) => (p.eval (radialArg z)) ^ 2) :=
    (p.continuous.measurable.comp hradmeas).pow_const 2
  have hle : ∀ᵐ z : ℝ × (Fin N → ℝ) ∂(residualLaw N),
      (p.eval (radialArg z)) ^ 2 ≤
        (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * q) *
          (1 + radialArg z ^ (2 * q)) := by
    filter_upwards [] with z
    have hp := polynomial_eval_abs_le_absCoeffSum p (radialArg z)
    have hp2 := pow_le_pow_left₀ (abs_nonneg (p.eval (radialArg z))) hp 2
    rw [sq_abs] at hp2
    have hpow' := one_add_abs_pow_le (radialArg z) q
    calc
      (p.eval (radialArg z)) ^ 2 ≤
          ((absCoeffSum p) * (1 + |radialArg z|) ^ q) ^ 2 := hp2
      _ = (absCoeffSum p) ^ 2 * (1 + |radialArg z|) ^ (2 * q) := by ring
      _ ≤ (absCoeffSum p) ^ 2 *
          ((2 : ℝ) ^ (2 * q) * (1 + radialArg z ^ (2 * q))) :=
        mul_le_mul_of_nonneg_left hpow' (sq_nonneg _)
      _ = (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * q) *
          (1 + radialArg z ^ (2 * q)) := by ring
  have hle' : ∀ᵐ z : ℝ × (Fin N → ℝ) ∂(residualLaw N),
      ‖(p.eval (radialArg z)) ^ 2‖ ≤
        (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * q) *
          (1 + radialArg z ^ (2 * q)) := by
    filter_upwards [hle] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hz
  have hBint0 :
      Integrable
        (fun z : ℝ × (Fin N → ℝ) => (p.eval (radialArg z)) ^ 2)
        (residualLaw N) :=
    hdom.mono' hBmeas0.aestronglyMeasurable hle'
  have hBint :
      Integrable
        (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
          (p.eval (radialArg z.2)) ^ 2)
        (radialResidualLaw N) := by
    simpa [radialResidualLaw] using hBint0.comp_snd (gaussianReal 0 1)
  have hcoord := measurePreserving_radialResidualCoordinateMap N
  have hBmeas :
      Measurable
        (fun x : Fin (N + 1 + 1) → ℝ =>
          p.eval
            (x (Fin.castSucc (Fin.last N)) /
              Real.sqrt (gammaNorm (fun i : Fin N =>
                x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2)))) := by
    have hactive : Measurable
        (fun x : Fin (N + 1 + 1) → ℝ => x (Fin.castSucc (Fin.last N))) :=
      measurable_pi_apply _
    have htail : Measurable
        (fun x : Fin (N + 1 + 1) → ℝ =>
          fun i : Fin N => x (Fin.castSucc (Fin.castSucc i))) := by
      exact Measurable.of_eval (fun i => measurable_pi_apply _)
    have hrad : Measurable
        (fun x : Fin (N + 1 + 1) → ℝ =>
          gammaNorm (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i)))) :=
      (measurable_gammaNorm N).comp htail
    exact p.continuous.measurable.comp
      (hactive.div (((hrad.pow_const 2).div measurable_const).sqrt))
  have hsq :
      AEStronglyMeasurable
        (fun x : Fin (N + 1 + 1) → ℝ =>
          (p.eval
            (x (Fin.castSucc (Fin.last N)) /
              Real.sqrt (gammaNorm (fun i : Fin N =>
                x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2)))) ^ 2)
        (_root_.gaussianPi (N + 1 + 1)) :=
    (hBmeas.pow_const 2).aestronglyMeasurable
  have hfull :
      Integrable
        (fun x : Fin (N + 1 + 1) → ℝ =>
          (p.eval
            (x (Fin.castSucc (Fin.last N)) /
              Real.sqrt (gammaNorm (fun i : Fin N =>
                x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2)))) ^ 2)
        (_root_.gaussianPi (N + 1 + 1)) := by
    apply (hcoord.integrable_comp hsq).mp
    simpa [Function.comp_def, radialResidualCoordinateMap, radialArg,
      Gaussian.splitLast, Slice.HarmonicDecomp.extendLast, Fin.lastCases] using hBint
  exact (memLp_two_iff_integrable_sq hBmeas.aestronglyMeasurable).2 hfull

/-- The squared `L²` norm of the unperturbed source equals the integral of `p(radialArg z)²` over
`residualLaw N`, by transport to the product coordinates.  The spectator coordinate stays
independent, so no dimension-dependent estimate enters. -/

theorem norm_sq_canonicalResidualIntact_eq_integral_radialArg
    (p : Polynomial ℝ) {N : ℕ}
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N) :
    ‖(memLp_two_canonicalResidualIntact p hN).toLp
        (fun x : Fin (N + 1 + 1) → ℝ =>
          p.eval
            (x (Fin.castSucc (Fin.last N)) /
              Real.sqrt (gammaNorm (fun i : Fin N =>
                x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))))‖ ^ 2 =
      ∫ z : ℝ × (Fin N → ℝ), (p.eval (radialArg z)) ^ 2 ∂(residualLaw N) := by
  let B : (Fin (N + 1 + 1) → ℝ) → ℝ := fun x =>
    p.eval
      (x (Fin.castSucc (Fin.last N)) /
        Real.sqrt (gammaNorm (fun i : Fin N =>
          x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2)))
  have hgm : MemLp B 2 (_root_.gaussianPi (N + 1 + 1)) := by
    simpa [B] using memLp_two_canonicalResidualIntact p hN
  have hqN : 2 * p.natDegree + 1 ≤ N := by
    omega
  have hpow :
      Integrable
        (fun z : ℝ × (Fin N → ℝ) => radialArg z ^ (2 * p.natDegree))
        (residualLaw N) :=
    integrable_radialArg_pow hqN
  have hbase :
      Integrable
        (fun z : ℝ × (Fin N → ℝ) => 1 + radialArg z ^ (2 * p.natDegree))
        (residualLaw N) :=
    (integrable_const (1 : ℝ)).add hpow
  have hdom :
      Integrable
        (fun z : ℝ × (Fin N → ℝ) =>
          (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * p.natDegree) *
            (1 + radialArg z ^ (2 * p.natDegree)))
        (residualLaw N) :=
    hbase.const_mul ((absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * p.natDegree))
  have hradmeas :
      Measurable (radialArg : (ℝ × (Fin N → ℝ)) → ℝ) := by
    unfold radialArg
    exact measurable_fst.div
      (((measurable_gammaNorm N).comp measurable_snd).pow_const 2 |>.div
        measurable_const |>.sqrt)
  have hBmeas0 :
      Measurable
        (fun z : ℝ × (Fin N → ℝ) => (p.eval (radialArg z)) ^ 2) :=
    (p.continuous.measurable.comp hradmeas).pow_const 2
  have hle : ∀ᵐ z : ℝ × (Fin N → ℝ) ∂(residualLaw N),
      (p.eval (radialArg z)) ^ 2 ≤
        (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * p.natDegree) *
          (1 + radialArg z ^ (2 * p.natDegree)) := by
    filter_upwards [] with z
    have hp := polynomial_eval_abs_le_absCoeffSum p (radialArg z)
    have hp2 := pow_le_pow_left₀ (abs_nonneg (p.eval (radialArg z))) hp 2
    rw [sq_abs] at hp2
    have hpow' := one_add_abs_pow_le (radialArg z) p.natDegree
    calc
      (p.eval (radialArg z)) ^ 2 ≤
          ((absCoeffSum p) * (1 + |radialArg z|) ^ p.natDegree) ^ 2 := hp2
      _ = (absCoeffSum p) ^ 2 * (1 + |radialArg z|) ^ (2 * p.natDegree) := by ring
      _ ≤ (absCoeffSum p) ^ 2 *
          ((2 : ℝ) ^ (2 * p.natDegree) *
            (1 + radialArg z ^ (2 * p.natDegree))) :=
        mul_le_mul_of_nonneg_left hpow' (sq_nonneg _)
      _ = (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * p.natDegree) *
          (1 + radialArg z ^ (2 * p.natDegree)) := by ring
  have hle' : ∀ᵐ z : ℝ × (Fin N → ℝ) ∂(residualLaw N),
      ‖(p.eval (radialArg z)) ^ 2‖ ≤
        (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * p.natDegree) *
          (1 + radialArg z ^ (2 * p.natDegree)) := by
    filter_upwards [hle] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hz
  have hBint0 :
      Integrable
        (fun z : ℝ × (Fin N → ℝ) => (p.eval (radialArg z)) ^ 2)
        (residualLaw N) :=
    hdom.mono' hBmeas0.aestronglyMeasurable hle'
  have hBint :
      Integrable
        (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
          (p.eval (radialArg z.2)) ^ 2)
        (radialResidualLaw N) := by
    simpa [radialResidualLaw] using hBint0.comp_snd (gaussianReal 0 1)
  have hcoord := measurePreserving_radialResidualCoordinateMap N
  have hBmeas :
      Measurable
        (fun x : Fin (N + 1 + 1) → ℝ =>
          p.eval
            (x (Fin.castSucc (Fin.last N)) /
              Real.sqrt (gammaNorm (fun i : Fin N =>
                x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2)))) := by
    have hactive : Measurable
        (fun x : Fin (N + 1 + 1) → ℝ => x (Fin.castSucc (Fin.last N))) :=
      measurable_pi_apply _
    have htail : Measurable
        (fun x : Fin (N + 1 + 1) → ℝ =>
          fun i : Fin N => x (Fin.castSucc (Fin.castSucc i))) := by
      exact Measurable.of_eval (fun i => measurable_pi_apply _)
    have hrad : Measurable
        (fun x : Fin (N + 1 + 1) → ℝ =>
          gammaNorm (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i)))) :=
      (measurable_gammaNorm N).comp htail
    exact p.continuous.measurable.comp
      (hactive.div (((hrad.pow_const 2).div measurable_const).sqrt))
  have hcompmeas :
      Measurable (B ∘ radialResidualCoordinateMap N) := by
    exact hBmeas.comp hcoord.measurable
  have hcompaes :
      AEStronglyMeasurable (B ∘ radialResidualCoordinateMap N)
        (radialResidualLaw N) :=
    hcompmeas.aestronglyMeasurable
  have hnorm0 :
      ‖hgm.toLp B‖ =
        (eLpNorm B 2 (_root_.gaussianPi (N + 1 + 1))).toReal :=
    Lp.norm_toLp _ _
  have hnormcomp :
      eLpNorm (B ∘ radialResidualCoordinateMap N) 2 (radialResidualLaw N) =
        eLpNorm B 2 (_root_.gaussianPi (N + 1 + 1)) :=
    eLpNorm_comp_measurePreserving (p := (2 : ENNReal))
      hBmeas.aestronglyMeasurable hcoord
  have hpow_norm :
      (((∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          ‖(B ∘ radialResidualCoordinateMap N) z‖ ^ (2 : ℝ)
            ∂(radialResidualLaw N)) ^ (1 / (2 : ℝ))) ^ 2) =
        ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          ‖(B ∘ radialResidualCoordinateMap N) z‖ ^ (2 : ℝ)
            ∂(radialResidualLaw N) := by
    have hnonneg :
      0 ≤ ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          ‖(B ∘ radialResidualCoordinateMap N) z‖ ^ (2 : ℝ)
            ∂(radialResidualLaw N) :=
      integral_nonneg (fun z => Real.rpow_nonneg (norm_nonneg _) _)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
    norm_num
  have hnorm :
      ‖hgm.toLp B‖ ^ 2 =
        ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          ‖(B ∘ radialResidualCoordinateMap N) z‖ ^ (2 : ℝ)
            ∂(radialResidualLaw N) := by
    rw [hnorm0, ← hnormcomp, toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hcompaes]
    norm_num only [ENNReal.toReal_ofNat]
    exact hpow_norm
  calc
    ‖(memLp_two_canonicalResidualIntact p hN).toLp
        (fun x : Fin (N + 1 + 1) → ℝ =>
          p.eval
            (x (Fin.castSucc (Fin.last N)) /
              Real.sqrt (gammaNorm (fun i : Fin N =>
                x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))))‖ ^ 2 =
        ‖hgm.toLp B‖ ^ 2 := by rfl
    _ = ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          ‖(B ∘ radialResidualCoordinateMap N) z‖ ^ (2 : ℝ)
            ∂(radialResidualLaw N) := hnorm
    _ = ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          (p.eval (radialArg z.2)) ^ 2 ∂(radialResidualLaw N) := by
      apply integral_congr_ae
      filter_upwards [] with z
      simp [B, radialResidualCoordinateMap, radialArg,
        Gaussian.splitLast, Slice.HarmonicDecomp.extendLast, Fin.lastCases,
        Real.norm_eq_abs]
    _ = ∫ z : ℝ × (Fin N → ℝ), (p.eval (radialArg z)) ^ 2 ∂(residualLaw N) := by
      rw [radialResidualLaw]
      have hprod :
          (∫ z : ℝ × (ℝ × (Fin N → ℝ)),
              (p.eval (radialArg z.2)) ^ 2
                ∂((gaussianReal 0 1).prod (residualLaw N))) =
            ∫ w : ℝ, ∫ z : ℝ × (Fin N → ℝ),
              (p.eval (radialArg z)) ^ 2 ∂(residualLaw N) ∂(gaussianReal 0 1) :=
        integral_prod _ hBint
      rw [hprod]
      simp

/-- For each degree bound `D` there is `C > 0` such that the squared `L²` norm of the unperturbed
source is at most `C ‖p‖²` for every `p` with `deg p ≤ D` and every `N ≥ 4(deg p + 3) + 1`, where
`‖p‖` is the one-dimensional Gaussian `L²` norm.  `C` depends only on `D`. -/

theorem exists_norm_sq_canonicalResidualIntact_le_of_natDegree_le (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : Polynomial ℝ), p.natDegree ≤ D →
        ∀ {N : ℕ} (hN : 4 * (p.natDegree + 3) + 1 ≤ N),
          ‖(memLp_two_canonicalResidualIntact p hN).toLp
            (fun x : Fin (N + 1 + 1) → ℝ =>
              p.eval
                (x (Fin.castSucc (Fin.last N)) /
                  Real.sqrt (gammaNorm (fun i : Fin N =>
                    x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))))‖ ^ 2
            ≤ C * ‖polynomialGaussianL2 p‖ ^ 2 := by
  obtain ⟨A, hApos, hA⟩ := exists_absCoeffSum_le_of_natDegree_le D
  let C : ℝ :=
    1 + A ^ 2 * (2 : ℝ) ^ (2 * D) *
      (1 + (6 : ℝ) ^ D * oneAddAbsMoment (2 * D))
  have hMomD : 0 ≤ oneAddAbsMoment (2 * D) :=
    oneAddAbsMoment_nonneg _
  have hInnerD :
      0 ≤ 1 + (6 : ℝ) ^ D * oneAddAbsMoment (2 * D) := by
    positivity
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hCpos, ?_⟩
  intro p hp N hN
  rw [norm_sq_canonicalResidualIntact_eq_integral_radialArg p hN]
  let q : ℕ := p.natDegree
  have hpow :
      Integrable
        (fun z : ℝ × (Fin N → ℝ) => radialArg z ^ (2 * q))
        (residualLaw N) :=
    integrable_radialArg_pow (by
      dsimp [q]
      omega)
  have hdom :
      Integrable
        (fun z : ℝ × (Fin N → ℝ) =>
          (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * q) *
            (1 + radialArg z ^ (2 * q)))
        (residualLaw N) :=
    ((integrable_const (1 : ℝ)).add hpow).const_mul
      ((absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * q))
  have hradmeas :
      Measurable (radialArg : (ℝ × (Fin N → ℝ)) → ℝ) := by
    unfold radialArg
    exact measurable_fst.div
      (((measurable_gammaNorm N).comp measurable_snd).pow_const 2 |>.div
        measurable_const |>.sqrt)
  have hle : ∀ᵐ z : ℝ × (Fin N → ℝ) ∂(residualLaw N),
      (p.eval (radialArg z)) ^ 2 ≤
        (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * q) *
          (1 + radialArg z ^ (2 * q)) := by
    filter_upwards [] with z
    have hpabs := polynomial_eval_abs_le_absCoeffSum p (radialArg z)
    have hp2 := pow_le_pow_left₀ (abs_nonneg (p.eval (radialArg z))) hpabs 2
    rw [sq_abs] at hp2
    have hpow' := one_add_abs_pow_le (radialArg z) q
    calc
      (p.eval (radialArg z)) ^ 2 ≤
          ((absCoeffSum p) * (1 + |radialArg z|) ^ q) ^ 2 := hp2
      _ = (absCoeffSum p) ^ 2 * (1 + |radialArg z|) ^ (2 * q) := by ring
      _ ≤ (absCoeffSum p) ^ 2 *
          ((2 : ℝ) ^ (2 * q) * (1 + radialArg z ^ (2 * q))) :=
        mul_le_mul_of_nonneg_left hpow' (sq_nonneg _)
      _ = (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * q) *
          (1 + radialArg z ^ (2 * q)) := by ring
  have hnn :
      (0 : (ℝ × (Fin N → ℝ)) → ℝ) ≤ᵐ[residualLaw N]
        fun z => (p.eval (radialArg z)) ^ 2 :=
    Filter.Eventually.of_forall (fun z => sq_nonneg _)
  have hscalar :
      ∫ z : ℝ × (Fin N → ℝ), (p.eval (radialArg z)) ^ 2 ∂(residualLaw N) ≤
        (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * q) *
          (1 + (6 : ℝ) ^ q * oneAddAbsMoment (2 * q)) := by
    have hmono := integral_mono_of_nonneg hnn hdom hle
    calc
      ∫ z : ℝ × (Fin N → ℝ), (p.eval (radialArg z)) ^ 2 ∂(residualLaw N) ≤
          ∫ z : ℝ × (Fin N → ℝ),
            (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * q) *
              (1 + radialArg z ^ (2 * q)) ∂(residualLaw N) := hmono
      _ = (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * q) *
          (1 + ∫ z : ℝ × (Fin N → ℝ),
            radialArg z ^ (2 * q) ∂(residualLaw N)) := by
        rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hpow]
        simp
      _ ≤ (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * q) *
          (1 + (6 : ℝ) ^ q * oneAddAbsMoment (2 * q)) := by
        have hmom := integral_radialArg_pow_le (N := N) (i := q) (by
          dsimp [q]
          omega)
        have hcoef :
            0 ≤ (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * q) := by
          positivity
        exact mul_le_mul_of_nonneg_left (by linarith) hcoef
  have habs := hA p hp
  have hsq :
      (absCoeffSum p) ^ 2 ≤ A ^ 2 * ‖polynomialGaussianL2 p‖ ^ 2 := by
    calc
      (absCoeffSum p) ^ 2 ≤
          (A * ‖polynomialGaussianL2 p‖) ^ 2 :=
        pow_le_pow_left₀ (absCoeffSum_nonneg p) habs 2
      _ = A ^ 2 * ‖polynomialGaussianL2 p‖ ^ 2 := by ring
  have hqD : q ≤ D := by
    dsimp [q]
    exact hp
  have hpow2 :
      (2 : ℝ) ^ (2 * q) ≤ 2 ^ (2 * D) := by
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow6 :
      (6 : ℝ) ^ q ≤ 6 ^ D :=
    pow_le_pow_right₀ (by norm_num) hqD
  have hmoment :
      oneAddAbsMoment (2 * q) ≤ oneAddAbsMoment (2 * D) :=
    oneAddAbsMoment_mono (by omega)
  have hprodMoment :
      (6 : ℝ) ^ q * oneAddAbsMoment (2 * q) ≤
        6 ^ D * oneAddAbsMoment (2 * D) :=
    mul_le_mul hpow6 hmoment (oneAddAbsMoment_nonneg _) (by positivity)
  have hinner :
      1 + (6 : ℝ) ^ q * oneAddAbsMoment (2 * q) ≤
        1 + 6 ^ D * oneAddAbsMoment (2 * D) := by
    linarith
  have hinnerQ :
      0 ≤ 1 + (6 : ℝ) ^ q * oneAddAbsMoment (2 * q) := by
    have hmomentQ : 0 ≤ oneAddAbsMoment (2 * q) :=
      oneAddAbsMoment_nonneg _
    positivity
  have hfirst :
      (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * q) ≤
        A ^ 2 * ‖polynomialGaussianL2 p‖ ^ 2 * 2 ^ (2 * D) := by
    exact mul_le_mul hsq hpow2 (by positivity)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hfirstR :
      0 ≤ A ^ 2 * ‖polynomialGaussianL2 p‖ ^ 2 * 2 ^ (2 * D) := by
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
  have hsecond :
      ((absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * q)) *
          (1 + (6 : ℝ) ^ q * oneAddAbsMoment (2 * q)) ≤
        (A ^ 2 * ‖polynomialGaussianL2 p‖ ^ 2 * 2 ^ (2 * D)) *
          (1 + 6 ^ D * oneAddAbsMoment (2 * D)) :=
    mul_le_mul hfirst hinner hinnerQ hfirstR
  calc
    ∫ z : ℝ × (Fin N → ℝ), (p.eval (radialArg z)) ^ 2 ∂(residualLaw N) ≤
        (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * q) *
          (1 + (6 : ℝ) ^ q * oneAddAbsMoment (2 * q)) := hscalar
    _ ≤ (A ^ 2 * ‖polynomialGaussianL2 p‖ ^ 2 * 2 ^ (2 * D)) *
          (1 + 6 ^ D * oneAddAbsMoment (2 * D)) := by
      simpa [mul_assoc] using hsecond
    _ ≤ C * ‖polynomialGaussianL2 p‖ ^ 2 := by
      dsimp [C]
      have hnormsq : 0 ≤ ‖polynomialGaussianL2 p‖ ^ 2 := sq_nonneg _
      nlinarith

/-- Bessel's inequality for the unperturbed source on the deleted-normal carrier: the sum over
tuples `J` avoiding the normal of the squared Hermite coefficients is at most `k!` times the
squared `L²` norm of the source. -/

theorem sum_sq_canonicalResidualIntact_coeff_le
    (p : Polynomial ℝ) {N k : ℕ}
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N) :
    ∑ J : Fin k → Fin (N + 1),
        (∫ y, p.eval
            (y (Fin.castSucc (Fin.last N)) /
              Real.sqrt (gammaNorm (fun i : Fin N =>
                y (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))) *
          hermiteTensorEntry y (fun j => (J j).castSucc)
          ∂(gaussianPi (N + 1 + 1))) ^ 2 ≤
      (Nat.factorial k : ℝ) *
        ‖(memLp_two_canonicalResidualIntact p hN).toLp
          (fun x : Fin (N + 1 + 1) → ℝ =>
            p.eval
              (x (Fin.castSucc (Fin.last N)) /
                Real.sqrt (gammaNorm (fun i : Fin N =>
                  x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))))‖ ^ 2 := by
  let B : (Fin (N + 1 + 1) → ℝ) → ℝ := fun x =>
    p.eval
      (x (Fin.castSucc (Fin.last N)) /
        Real.sqrt (gammaNorm (fun i : Fin N =>
          x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2)))
  let Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ := 1
  have hQ : IsCoIsometry Q := by
    dsimp [Q]
    rw [IsCoIsometry]
    simp
  have hBmem : MemLp B 2 (_root_.gaussianPi (N + 1 + 1)) := by
    simpa [B] using memLp_two_canonicalResidualIntact p hN
  have hfull := sum_sq_rotated_hermite_coeff_le (k := k) hQ B hBmem
  let G : (Fin k → Fin (N + 1)) → ℝ := fun J =>
    (∫ y, B y * hermiteTensorEntry y (fun j => (J j).castSucc)
      ∂(_root_.gaussianPi (N + 1 + 1))) ^ 2
  let F : (Fin k → Fin (N + 1 + 1)) → ℝ := fun I =>
    (∫ x, B x * hermiteTensorForm x
      (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
      ∂(_root_.gaussianPi (N + 1 + 1))) ^ 2
  have hsubset :
      (Finset.univ.filter (fun I : Fin k → Fin (N + 1 + 1) =>
        ∀ j, I j ≠ Fin.last (N + 1))) ⊆
      (Finset.univ : Finset (Fin k → Fin (N + 1 + 1))) :=
    Finset.filter_subset _ _
  have hmass :
      ∑ J : Fin k → Fin (N + 1), G J ≤
        (Nat.factorial k : ℝ) * ‖hBmem.toLp B‖ ^ 2 := by
    calc
      ∑ J : Fin k → Fin (N + 1), G J =
          ∑ J : Fin k → Fin (N + 1), F (fun j => (J j).castSucc) := by
        apply Finset.sum_congr rfl
        intro J hJ
        dsimp [F, G]
        congr 1
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp [Q]
        rw [hermiteTensorEntry_eq_hermiteTensorForm_single]
        congr 1
        apply congrArg (hermiteTensorForm x)
        funext j
        exact (Matrix.one_mulVec _).symm
      _ = ∑ I ∈ (Finset.univ.filter (fun I : Fin k → Fin (N + 1 + 1) =>
            ∀ j, I j ≠ Fin.last (N + 1))), F I :=
        sum_univ_castSucc_eq_sum_filter_last F
      _ ≤ ∑ I : Fin k → Fin (N + 1 + 1), F I := by
        exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
          intro I hI hIs
          exact sq_nonneg _)
      _ ≤ (Nat.factorial k : ℝ) * ‖hBmem.toLp B‖ ^ 2 := by
        simpa [F] using hfull
  simpa [B, G] using hmass

/-- The equation (20)/(21) bound on the restriction defect of the radial model in the canonical
residual frame, for `a² ≤ 1` and `N ≥ 4(deg p + 3) + 1`: three times the sum of the hyperplane
residual bound `k! · residualConst p · (a⁴ + 1/(N+2)²)`, the full residual bound, and the heat
bound `k² a⁴ · k! ‖B‖²` with `B` the unperturbed source.  The two residual families and the
unperturbed family are bounded by their Parseval/Bessel estimates. -/
theorem hsNormSqDefect_canonicalResidual_le_of_bounds
    {N k : ℕ} (p : Polynomial ℝ) (a : ℝ)
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N) (ha : a ^ 2 ≤ 1)
    :
    hsNormSqDefect k (radialPolynomialFunction p (Fin.last (N + 1)))
        (canonicalResidualAffineFrame N a (Real.sqrt (1 - a ^ 2)) *ᵥ
          Pi.single (Fin.last (N + 1)) (1 : ℝ)) ≤
      3 * ((Nat.factorial k : ℝ) * residualConst p *
        (a ^ 4 + 1 / ((N : ℝ) + 2) ^ 2)) +
      3 * ((Nat.factorial k : ℝ) *
        (2 * residualConst p + 2 * perturbedResidualConst p) /
          ((N : ℝ) + 2) ^ 2) +
      3 * (k : ℝ) ^ 2 * a ^ 4 *
        ((Nat.factorial k : ℝ) *
          ‖(memLp_two_canonicalResidualIntact p hN).toLp
            (fun x : Fin (N + 1 + 1) → ℝ =>
              p.eval
                (x (Fin.castSucc (Fin.last N)) /
                  Real.sqrt (gammaNorm (fun i : Fin N =>
                    x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))))‖ ^ 2) := by
  let l : Fin (N + 1 + 1) := Fin.last (N + 1)
  let Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ :=
    canonicalResidualAffineFrame N a (Real.sqrt (1 - a ^ 2))
  let s : ℝ := Real.sqrt (1 - a ^ 2)
  let Bfun : (Fin (N + 1 + 1) → ℝ) → ℝ := fun y =>
    p.eval
      (y (Fin.castSucc (Fin.last N)) /
        Real.sqrt (gammaNorm (fun i : Fin N =>
          y (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2)))
  have hs : a ^ 2 + s ^ 2 = 1 := by
    dsimp [s]
    have hnonneg : 0 ≤ 1 - a ^ 2 := by linarith
    rw [Real.sq_sqrt hnonneg]
    ring
  have hQ : IsCoIsometry Q := by
    dsimp [Q]
    exact canonicalResidualAffineFrame_isCoIsometry N a s hs
  let r : (Fin k → Fin (N + 1)) → ℝ := fun J =>
    ∫ x, radialResidualGaussianInFrame p a Q x *
      hermiteTensorForm x (fun j => Q *ᵥ Pi.single ((J j).castSucc) (1 : ℝ))
      ∂(gaussianHyperplane (Q *ᵥ Pi.single l (1 : ℝ)))
  let r' : (Fin k → Fin (N + 1)) → ℝ := fun J =>
    ∫ y, fullPerturbedResidualGaussian p (Q *ᵥ y) *
      hermiteTensorEntry y (fun j => (J j).castSucc)
      ∂(gaussianPi (N + 1 + 1))
  let c : (Fin k → Fin (N + 1)) → ℝ := fun J =>
    ∫ y, Bfun y * hermiteTensorEntry y (fun j => (J j).castSucc)
      ∂(gaussianPi (N + 1 + 1))
  let α : (Fin k → Fin (N + 1)) → ℕ := fun J =>
    Gaussian.multiDegree (canonicalResidualIntactAlpha (fun j => (J j).castSucc))
  have hα : ∀ J : Fin k → Fin (N + 1), α J ≤ k := by
    intro J
    change multIdx (fun j => (J j).castSucc) (Fin.castSucc (Fin.last N)) ≤ k
    exact multIdx_le (fun j => (J j).castSucc) (Fin.castSucc (Fin.last N))
  let FB : (Fin k → Fin (N + 1 + 1)) → ℝ := fun I =>
    (∫ x, radialResidualGaussianInFrame p a Q x *
      hermiteTensorForm x (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
      ∂(gaussianHyperplane (Q *ᵥ Pi.single l (1 : ℝ)))) ^ 2
  let FB' : (Fin k → Fin (N + 1 + 1)) → ℝ := fun I =>
    (∫ x, fullPerturbedResidualGaussian p x *
      hermiteTensorForm x (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
      ∂(gaussianPi (N + 1 + 1))) ^ 2
  have hBcast :
      ∑ J : Fin k → Fin (N + 1), (r J) ^ 2 ≤
        (Nat.factorial k : ℝ) * residualConst p *
          (a ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) := by
    calc
      ∑ J : Fin k → Fin (N + 1), (r J) ^ 2 =
          ∑ J : Fin k → Fin (N + 1), FB (fun j => (J j).castSucc) := by
            apply Finset.sum_congr rfl
            intro J hJ
            rfl
      _ = ∑ I ∈ (Finset.univ.filter (fun I : Fin k → Fin (N + 1 + 1) =>
          ∀ j, I j ≠ Fin.last (N + 1))), FB I :=
        sum_univ_castSucc_eq_sum_filter_last FB
      _ ≤ (Nat.factorial k : ℝ) * residualConst p *
          (a ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) := by
        simpa [FB, Q, l] using
          (sum_sq_rotated_radialResidual_hyperplane_coeff_le p a hN ha hQ)
  have hB'cast :
      ∑ J : Fin k → Fin (N + 1), (r' J) ^ 2 ≤
        (Nat.factorial k : ℝ) *
          (2 * residualConst p + 2 * perturbedResidualConst p) /
            ((N : ℝ) + 2) ^ 2 := by
    calc
      ∑ J : Fin k → Fin (N + 1), (r' J) ^ 2 =
          ∑ J : Fin k → Fin (N + 1), FB' (fun j => (J j).castSucc) := by
            apply Finset.sum_congr rfl
            intro J hJ
            dsimp [r', FB']
            rw [integral_fullPerturbedResidual_rotated_coeff_eq p hN hQ
              (fun j => (J j).castSucc)]
      _ = ∑ I ∈ (Finset.univ.filter (fun I : Fin k → Fin (N + 1 + 1) =>
          ∀ j, I j ≠ Fin.last (N + 1))), FB' I :=
        sum_univ_castSucc_eq_sum_filter_last FB'
      _ ≤ (Nat.factorial k : ℝ) *
          (2 * residualConst p + 2 * perturbedResidualConst p) /
            ((N : ℝ) + 2) ^ 2 := by
        simpa [FB', Q, l] using
          (sum_sq_rotated_fullPerturbedResidual_hyperplane_coeff_le p hN hQ l)
  have hScast :
      ∑ J : Fin k → Fin (N + 1), (c J) ^ 2 ≤
        (Nat.factorial k : ℝ) *
          ‖(memLp_two_canonicalResidualIntact p hN).toLp
            (fun x : Fin (N + 1 + 1) → ℝ =>
              p.eval
                (x (Fin.castSucc (Fin.last N)) /
                  Real.sqrt (gammaNorm (fun i : Fin N =>
                    x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))))‖ ^ 2 := by
    simpa [c, Bfun] using
      (sum_sq_canonicalResidualIntact_coeff_le p (N := N) (k := k) hN)
  have hheat :
      ∑ J : Fin k → Fin (N + 1), ((1 - s ^ (α J)) * c J) ^ 2 ≤
        (k : ℝ) ^ 2 * a ^ 4 *
          ((Nat.factorial k : ℝ) *
            ‖(memLp_two_canonicalResidualIntact p hN).toLp
              (fun x : Fin (N + 1 + 1) → ℝ =>
                p.eval
                  (x (Fin.castSucc (Fin.last N)) /
                    Real.sqrt (gammaNorm (fun i : Fin N =>
                      x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))))‖ ^ 2) := by
    have hmain := sum_sq_sqrtHeatFactor_le
      (Finset.univ : Finset (Fin k → Fin (N + 1))) c α k ha
      (fun J _ => hα J)
    calc
      ∑ J : Fin k → Fin (N + 1), ((1 - s ^ (α J)) * c J) ^ 2 ≤
          (k : ℝ) ^ 2 * a ^ 4 * ∑ J : Fin k → Fin (N + 1), (c J) ^ 2 := by
            simpa [s] using hmain
      _ ≤ (k : ℝ) ^ 2 * a ^ 4 *
          ((Nat.factorial k : ℝ) *
            ‖(memLp_two_canonicalResidualIntact p hN).toLp
              (fun x : Fin (N + 1 + 1) → ℝ =>
                p.eval
                  (x (Fin.castSucc (Fin.last N)) /
                    Real.sqrt (gammaNorm (fun i : Fin N =>
                      x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))))‖ ^ 2) := by
        exact mul_le_mul_of_nonneg_left hScast
          (mul_nonneg (sq_nonneg (k : ℝ)) (by positivity))
  have hthree := sum_sq_sub_add_le_three
    (Finset.univ : Finset (Fin k → Fin (N + 1)))
    (fun J => -r J) r' (fun J => (1 - s ^ (α J)) * c J)
  have hsource :
      hsNormSqDefect k (radialPolynomialFunction p l) (Q *ᵥ Pi.single l (1 : ℝ)) =
        ∑ J : Fin k → Fin (N + 1),
          (-r J - r' J + (1 - s ^ (α J)) * c J) ^ 2 := by
    simpa [r, r', c, α, Bfun, l, Q, s] using
      (hsNormSqDefect_canonicalResidual_eq_sum_sq_residual_add_heat p a hN ha)
  rw [hsource]
  have hthree' :
      ∑ J : Fin k → Fin (N + 1),
          (-r J - r' J + (1 - s ^ (α J)) * c J) ^ 2 ≤
        3 * ((∑ J : Fin k → Fin (N + 1), (r J) ^ 2) +
          (∑ J : Fin k → Fin (N + 1), (r' J) ^ 2) +
          ∑ J : Fin k → Fin (N + 1), ((1 - s ^ (α J)) * c J) ^ 2) := by
    convert hthree using 1; simp [pow_two]
  exact hthree'.trans (by
    nlinarith [hBcast, hB'cast, hheat])

/-- The §6.3 bound on the restriction defect: for each degree bound `D` and tensor degree `k`
there is `C > 0` such that, for every `p` with `deg p ≤ D`, every `N ≥ 4(deg p + 3) + 1` and every
`a² ≤ 1`, the restriction defect of the radial model in the canonical residual frame is at most
`C ‖p‖² (a⁴ + 1/(N+2)²)`. -/

theorem exists_hsNormSqDefect_canonicalResidual_le_of_natDegree_le (D k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : Polynomial ℝ), p.natDegree ≤ D →
      ∀ {N : ℕ}, 4 * (p.natDegree + 3) + 1 ≤ N →
        ∀ {a : ℝ}, a ^ 2 ≤ 1 →
          hsNormSqDefect k
              (radialPolynomialFunction p (Fin.last (N + 1)))
              (canonicalResidualAffineFrame N a (Real.sqrt (1 - a ^ 2)) *ᵥ
                Pi.single (Fin.last (N + 1)) (1 : ℝ)) ≤
            C * ‖polynomialGaussianL2 p‖ ^ 2 *
              (a ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ := residualConst_le_of_natDegree_le D
  obtain ⟨C₂, hC₂pos, hC₂⟩ := perturbedResidualConst_le_of_natDegree_le D
  obtain ⟨C₃, hC₃pos, hC₃⟩ :=
    exists_norm_sq_canonicalResidualIntact_le_of_natDegree_le D
  let fac : ℝ := Nat.factorial k
  let C : ℝ :=
    3 * fac * C₁ +
      3 * fac * (2 * C₁ + 2 * C₂) +
      3 * (k : ℝ) ^ 2 * fac * C₃
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hCpos, ?_⟩
  intro p hp N hN a ha
  let H : ℝ := ‖polynomialGaussianL2 p‖ ^ 2
  let δ : ℝ := 1 / ((N : ℝ) + 2) ^ 2
  let X : ℝ := a ^ 4 + δ
  have hδ : 0 ≤ δ := by
    dsimp [δ]
    positivity
  have ha4 : 0 ≤ a ^ 4 := by positivity
  have hX : 0 ≤ X := add_nonneg ha4 hδ
  have hδX : δ ≤ X := by
    dsimp [X]
    linarith
  have ha4X : a ^ 4 ≤ X := by
    dsimp [X]
    linarith
  have hH : 0 ≤ H := by
    dsimp [H]
    exact sq_nonneg _
  have hfac : 0 ≤ fac := by
    dsimp [fac]
    positivity
  have hR := hC₁ p hp
  have hP := hC₂ p hp
  have hS := hC₃ p hp hN
  have hR' : residualConst p ≤ C₁ * H := by
    simpa [H] using hR
  have hP' : perturbedResidualConst p ≤ C₂ * H := by
    simpa [H] using hP
  have hS' :
      ‖(memLp_two_canonicalResidualIntact p hN).toLp
          (fun x : Fin (N + 1 + 1) → ℝ =>
            p.eval
              (x (Fin.castSucc (Fin.last N)) /
                Real.sqrt (gammaNorm (fun i : Fin N =>
                  x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))))‖ ^ 2 ≤
        C₃ * H := by
    simpa [H] using hS
  have hcomb :=
    hsNormSqDefect_canonicalResidual_le_of_bounds (N := N) (k := k) p a hN ha
  have hresTerm :
      3 * (fac * residualConst p * X) ≤
        3 * (fac * C₁ * H * X) := by
    have hinner : fac * residualConst p ≤ fac * (C₁ * H) :=
      mul_le_mul_of_nonneg_left hR' hfac
    have hinner' :
        fac * residualConst p * X ≤ fac * (C₁ * H) * X :=
      mul_le_mul_of_nonneg_right hinner hX
    calc
      3 * (fac * residualConst p * X) ≤
          3 * (fac * (C₁ * H) * X) :=
        mul_le_mul_of_nonneg_left hinner' (by norm_num)
      _ = 3 * (fac * C₁ * H * X) := by ring
  have hsumConst :
      2 * residualConst p + 2 * perturbedResidualConst p ≤
        (2 * C₁ + 2 * C₂) * H := by
    have hR2 : 2 * residualConst p ≤ 2 * (C₁ * H) :=
      mul_le_mul_of_nonneg_left hR' (by norm_num)
    have hP2 : 2 * perturbedResidualConst p ≤ 2 * (C₂ * H) :=
      mul_le_mul_of_nonneg_left hP' (by norm_num)
    nlinarith
  have hpertTerm :
      3 * (fac * (2 * residualConst p + 2 * perturbedResidualConst p) * δ) ≤
        3 * (fac * (2 * C₁ + 2 * C₂) * H * δ) := by
    have hinner : fac * (2 * residualConst p + 2 * perturbedResidualConst p) ≤
        fac * ((2 * C₁ + 2 * C₂) * H) :=
      mul_le_mul_of_nonneg_left hsumConst hfac
    have hinner' :
        fac * (2 * residualConst p + 2 * perturbedResidualConst p) * δ ≤
          fac * ((2 * C₁ + 2 * C₂) * H) * δ :=
      mul_le_mul_of_nonneg_right hinner hδ
    calc
      3 * (fac * (2 * residualConst p + 2 * perturbedResidualConst p) * δ) ≤
          3 * (fac * ((2 * C₁ + 2 * C₂) * H) * δ) :=
        mul_le_mul_of_nonneg_left hinner' (by norm_num)
      _ = 3 * (fac * (2 * C₁ + 2 * C₂) * H * δ) := by ring
  have hheatTerm :
      3 * (k : ℝ) ^ 2 * a ^ 4 *
          (fac * ‖(memLp_two_canonicalResidualIntact p hN).toLp
            (fun x : Fin (N + 1 + 1) → ℝ =>
              p.eval
                (x (Fin.castSucc (Fin.last N)) /
                  Real.sqrt (gammaNorm (fun i : Fin N =>
                    x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))))‖ ^ 2) ≤
        3 * (k : ℝ) ^ 2 * a ^ 4 * (fac * C₃ * H) := by
    have hinner :
        fac * ‖(memLp_two_canonicalResidualIntact p hN).toLp
            (fun x : Fin (N + 1 + 1) → ℝ =>
              p.eval
                (x (Fin.castSucc (Fin.last N)) /
                  Real.sqrt (gammaNorm (fun i : Fin N =>
                    x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))))‖ ^ 2 ≤
          fac * (C₃ * H) :=
      mul_le_mul_of_nonneg_left hS' hfac
    calc
      3 * (k : ℝ) ^ 2 * a ^ 4 *
            (fac * ‖(memLp_two_canonicalResidualIntact p hN).toLp
              (fun x : Fin (N + 1 + 1) → ℝ =>
                p.eval
                  (x (Fin.castSucc (Fin.last N)) /
                    Real.sqrt (gammaNorm (fun i : Fin N =>
                      x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))))‖ ^ 2) ≤
          3 * (k : ℝ) ^ 2 * a ^ 4 * (fac * (C₃ * H)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = 3 * (k : ℝ) ^ 2 * a ^ 4 * (fac * C₃ * H) := by ring
  have hsum :
      3 * (fac * residualConst p * X) +
          3 * (fac * (2 * residualConst p + 2 * perturbedResidualConst p) * δ) +
          3 * (k : ℝ) ^ 2 * a ^ 4 *
            (fac * ‖(memLp_two_canonicalResidualIntact p hN).toLp
              (fun x : Fin (N + 1 + 1) → ℝ =>
                p.eval
                  (x (Fin.castSucc (Fin.last N)) /
                    Real.sqrt (gammaNorm (fun i : Fin N =>
                      x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))))‖ ^ 2) ≤
        3 * (fac * C₁ * H * X) +
          3 * (fac * (2 * C₁ + 2 * C₂) * H * δ) +
          3 * (k : ℝ) ^ 2 * a ^ 4 * (fac * C₃ * H) :=
    add_le_add (add_le_add hresTerm hpertTerm) hheatTerm
  have hpertFinal :
      3 * (fac * (2 * C₁ + 2 * C₂) * H * δ) ≤
        3 * (fac * (2 * C₁ + 2 * C₂) * H * X) := by
    have hfactor : 0 ≤ 3 * (fac * (2 * C₁ + 2 * C₂) * H) := by
      positivity
    calc
      3 * (fac * (2 * C₁ + 2 * C₂) * H * δ) =
          δ * (3 * (fac * (2 * C₁ + 2 * C₂) * H)) := by ring
      _ ≤ X * (3 * (fac * (2 * C₁ + 2 * C₂) * H)) :=
        mul_le_mul_of_nonneg_right hδX hfactor
      _ = 3 * (fac * (2 * C₁ + 2 * C₂) * H * X) := by ring
  have hheatFinal :
      3 * (k : ℝ) ^ 2 * a ^ 4 * (fac * C₃ * H) ≤
        3 * (k : ℝ) ^ 2 * X * (fac * C₃ * H) := by
    have hfactor : 0 ≤ 3 * (k : ℝ) ^ 2 * (fac * C₃ * H) := by
      positivity
    nlinarith [mul_le_mul_of_nonneg_right ha4X hfactor]
  calc
    hsNormSqDefect k
          (radialPolynomialFunction p (Fin.last (N + 1)))
          (canonicalResidualAffineFrame N a (Real.sqrt (1 - a ^ 2)) *ᵥ
            Pi.single (Fin.last (N + 1)) (1 : ℝ)) ≤
        3 * (fac * residualConst p * X) +
          3 * (fac * (2 * residualConst p + 2 * perturbedResidualConst p) * δ) +
          3 * (k : ℝ) ^ 2 * a ^ 4 *
            (fac * ‖(memLp_two_canonicalResidualIntact p hN).toLp
              (fun x : Fin (N + 1 + 1) → ℝ =>
                p.eval
                  (x (Fin.castSucc (Fin.last N)) /
                    Real.sqrt (gammaNorm (fun i : Fin N =>
                      x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))))‖ ^ 2) := by
      have hcomb' : hsNormSqDefect k
          (radialPolynomialFunction p (Fin.last (N + 1)))
          (canonicalResidualAffineFrame N a (Real.sqrt (1 - a ^ 2)) *ᵥ
            Pi.single (Fin.last (N + 1)) (1 : ℝ)) ≤
          3 * (fac * residualConst p * X) +
            3 * (fac * (2 * residualConst p + 2 * perturbedResidualConst p) * δ) +
            3 * (k : ℝ) ^ 2 * a ^ 4 *
              (fac * ‖(memLp_two_canonicalResidualIntact p hN).toLp
                (fun x : Fin (N + 1 + 1) → ℝ =>
                  p.eval
                    (x (Fin.castSucc (Fin.last N)) /
                      Real.sqrt (gammaNorm (fun i : Fin N =>
                        x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))))‖ ^ 2) := by
        simpa [fac, X, δ, div_eq_mul_inv] using hcomb
      exact hcomb'
    _ ≤ 3 * (fac * C₁ * H * X) +
          3 * (fac * (2 * C₁ + 2 * C₂) * H * X) +
          3 * (k : ℝ) ^ 2 * X * (fac * C₃ * H) := by
      exact hsum.trans
        (add_le_add (add_le_add (le_refl _) hpertFinal) hheatFinal)
    _ = C * H * X := by
      dsimp [C]
      ring
    _ = C * ‖polynomialGaussianL2 p‖ ^ 2 *
          (a ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) := by
      rfl

end

end UniqueGames.EldanMoshkovitz
