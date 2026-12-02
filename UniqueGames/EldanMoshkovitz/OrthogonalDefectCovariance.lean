import UniqueGames.EldanMoshkovitz.Frame.SphereBridge
import UniqueGames.EldanMoshkovitz.HermiteTensor.CoIsometry
import UniqueGames.EldanMoshkovitz.Radial.Argument

/-!
# Orthogonal invariance of the §6.3 restriction defect

Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games* (ECCC TR20-093),
§6.3.  For an orthogonal matrix `R` this file shows how the objects of the restriction defect
change when `f` is replaced by `f ∘ Rᵀ` and the normal `θ` by `R θ`:

* the hyperplane Gaussian `γ_{Rθ}` is the push-forward of `γ_θ` under `R`
  (`gaussianHyperplane_map_mulVec`);
* the full and hyperplane barycenters transform as tensors, `b_k(f ∘ Rᵀ)_I = ∑_J b_k(f)_J ∏_j
  R_{I_j J_j}` (`barycenter_comp_transpose_mulVec`, `barycenterHyperplane_comp_transpose_mulVec`);
* the radial polynomial model `x ↦ p(x_l √n / |x|)` is carried to the one with axis `l'` when
  `R e_l = e_{l'}`;
* consequently the Hilbert–Schmidt defect is invariant,
  `hsNormSqDefect k (f ∘ Rᵀ) (R θ) = hsNormSqDefect k f θ` (`hsNormSqDefect_comp_transpose_mulVec`).

These identities let the §6.3 average over the normal be computed with the source axis of the
radial model held fixed.
-/

open scoped BigOperators InnerProductSpace
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian.Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-! ## Hyperplane measure transport -/

/-- For an orthogonal `R`, the Gaussian on the hyperplane `(Rθ)^⊥` is the push-forward under `R`
of the Gaussian on `θ^⊥`. -/
theorem gaussianHyperplane_map_mulVec {n : ℕ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsCoIsometry R) (θ : Fin n → ℝ) :
    gaussianHyperplane (R *ᵥ θ) =
      (gaussianHyperplane θ).map (fun y : Fin n → ℝ => R *ᵥ y) := by
  have hRT : IsCoIsometry R.transpose := isCoIsometry_transpose hR
  have hmapT : (gaussianPi n).map (fun x : Fin n → ℝ => R.transpose *ᵥ x) =
      gaussianPi n := gaussianPi_map_mulVec hRT
  rw [gaussianHyperplane, gaussianHyperplane]
  have hfun : (fun x : Fin n → ℝ => projPerpMatrix (R *ᵥ θ) *ᵥ x) =
      (fun y : Fin n → ℝ => R *ᵥ y) ∘
        ((fun z : Fin n → ℝ => projPerpMatrix θ *ᵥ z) ∘
          (fun x : Fin n → ℝ => R.transpose *ᵥ x)) := by
    funext x
    change projPerpMatrix (R *ᵥ θ) *ᵥ x =
      R *ᵥ (projPerpMatrix θ *ᵥ (R.transpose *ᵥ x))
    have hRx : R *ᵥ (R.transpose *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
    have hdot : θ ⬝ᵥ (R.transpose *ᵥ x) = (R *ᵥ θ) ⬝ᵥ x := by
      have h := dotProduct_mulVec_mulVec hR θ (R.transpose *ᵥ x)
      rw [hRx] at h
      exact h.symm
    rw [projPerpMatrix_mulVec, projPerpMatrix_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_smul, hRx, hdot]
  rw [hfun, ← Measure.map_map (measurable_mulVec _) ((measurable_mulVec _).comp
      (measurable_mulVec _)), ← Measure.map_map (measurable_mulVec _) (measurable_mulVec _),
    hmapT]

/-! ## Full and hyperplane coefficient transport -/

/-- The barycenter transforms as a tensor under an orthogonal change of variables:
`b_k(f ∘ Rᵀ)_I = ∑_J b_k(f)_J ∏_j R_{I_j J_j}`. -/
theorem barycenter_comp_transpose_mulVec {n k : ℕ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsCoIsometry R)
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f)
    (hfull : ∀ α : Fin n → ℕ,
      Integrable (fun x => f x * Gaussian.hermiteMulti (n := n) α x) (gaussianPi n))
    (I : Fin k → Fin n) :
    barycenter k (fun x => f (R.transpose *ᵥ x)) I =
      ∑ J : Fin k → Fin n, barycenter k f J *
        ∏ j : Fin k, R (I j) (J j) := by
  let G : (Fin n → ℝ) → ℝ := fun x =>
    f (R.transpose *ᵥ x) * hermiteTensorEntry x I
  have hG : Measurable G :=
    (hf.comp (measurable_mulVec R.transpose)).mul
      (measurable_hermiteTensorEntry I)
  have hchange :
      (∫ x, G x ∂(gaussianPi n)) =
        ∫ x, G (R *ᵥ x) ∂(gaussianPi n) := by
    rw [integral_comp_mulVec hR G hG.aestronglyMeasurable]
  have hRTself : R.transpose * R = 1 := mul_eq_one_comm.1 hR
  have hsum : ∀ J : Fin k → Fin n, Integrable
      (fun x : Fin n → ℝ => f x * hermiteTensorEntry x J)
      (gaussianPi n) := by
    intro J
    exact hfull (multIdx J)
  change ∫ x, G x ∂(gaussianPi n) = _
  rw [hchange]
  simp only [G, Matrix.mulVec_mulVec, hRTself, Matrix.one_mulVec]
  have hentry : ∀ x : Fin n → ℝ,
      hermiteTensorEntry (R *ᵥ x) I =
        ∑ J : Fin k → Fin n, hermiteTensorEntry x J *
          ∏ j : Fin k, R (I j) (J j) := by
    intro x
    exact hermiteTensorEntry_mulVec hR x I
  rw [show (fun x : Fin n → ℝ => f x * hermiteTensorEntry (R *ᵥ x) I) =
      (fun x => f x * ∑ J : Fin k → Fin n,
        hermiteTensorEntry x J * ∏ j : Fin k, R (I j) (J j)) by
        funext x
        rw [hentry x]]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum (Finset.univ : Finset (Fin k → Fin n))]
  · refine Finset.sum_congr rfl (fun J _ => ?_)
    let c : ℝ := ∏ j : Fin k, R (I j) (J j)
    calc
      (∫ x, f x * (hermiteTensorEntry x J * c) ∂(gaussianPi n)) =
          ∫ x, (f x * hermiteTensorEntry x J) * c ∂(gaussianPi n) := by
        apply integral_congr_ae
        filter_upwards [] with x
        ring
      _ = (∫ x, f x * hermiteTensorEntry x J ∂(gaussianPi n)) * c := by
        rw [integral_mul_const]
      _ = barycenter k f J * c := by rfl
  · intro J hJ
    let c : ℝ := ∏ j : Fin k, R (I j) (J j)
    simpa [c, mul_assoc] using (hsum J).mul_const c

/-- The hyperplane barycenter transforms as a tensor under an orthogonal change of variables:
`b_k(f ∘ Rᵀ; Rθ)_I = ∑_J b_k(f; θ)_J ∏_j R_{I_j J_j}`. -/
theorem barycenterHyperplane_comp_transpose_mulVec {n k : ℕ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsCoIsometry R) {θ : Fin n → ℝ}
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f)
    (hplane : ∀ J : Fin k → Fin n,
      Integrable (fun x : Fin n → ℝ => f x * hermiteTensorEntry x J)
        (gaussianHyperplane θ))
    (I : Fin k → Fin n) :
    barycenterHyperplane k (R *ᵥ θ) (fun x => f (R.transpose *ᵥ x)) I =
      ∑ J : Fin k → Fin n, barycenterHyperplane k θ f J *
        ∏ j : Fin k, R (I j) (J j) := by
  have hmap : gaussianHyperplane (R *ᵥ θ) =
      (gaussianHyperplane θ).map (fun y : Fin n → ℝ => R *ᵥ y) :=
    gaussianHyperplane_map_mulVec hR θ
  let G : (Fin n → ℝ) → ℝ := fun x =>
    f (R.transpose *ᵥ x) * hermiteTensorEntry x I
  have hG : Measurable G :=
    (hf.comp (measurable_mulVec R.transpose)).mul
      (measurable_hermiteTensorEntry I)
  have hchange :
      (∫ x, G x ∂(gaussianHyperplane (R *ᵥ θ))) =
        ∫ x, G (R *ᵥ x) ∂(gaussianHyperplane θ) := by
    rw [hmap]
    exact integral_map (measurable_mulVec R).aemeasurable
      hG.aestronglyMeasurable
  have hRTself : R.transpose * R = 1 := mul_eq_one_comm.1 hR
  have hsum : ∀ J : Fin k → Fin n, Integrable
      (fun x : Fin n → ℝ => f x * hermiteTensorEntry x J)
      (gaussianHyperplane θ) := by
    intro J
    exact hplane J
  change ∫ x, G x ∂(gaussianHyperplane (R *ᵥ θ)) = _
  rw [hchange]
  simp only [G, Matrix.mulVec_mulVec, hRTself, Matrix.one_mulVec]
  have hentry : ∀ x : Fin n → ℝ,
      hermiteTensorEntry (R *ᵥ x) I =
        ∑ J : Fin k → Fin n, hermiteTensorEntry x J *
          ∏ j : Fin k, R (I j) (J j) := by
    intro x
    exact hermiteTensorEntry_mulVec hR x I
  rw [show (fun x : Fin n → ℝ => f x * hermiteTensorEntry (R *ᵥ x) I) =
      (fun x => f x * ∑ J : Fin k → Fin n,
        hermiteTensorEntry x J * ∏ j : Fin k, R (I j) (J j)) by
        funext x
        rw [hentry x]]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum (Finset.univ : Finset (Fin k → Fin n))]
  · refine Finset.sum_congr rfl (fun J _ => ?_)
    let c : ℝ := ∏ j : Fin k, R (I j) (J j)
    calc
      (∫ x, f x * (hermiteTensorEntry x J * c)
          ∂(gaussianHyperplane θ)) =
          ∫ x, (f x * hermiteTensorEntry x J) * c
            ∂(gaussianHyperplane θ) := by
        apply integral_congr_ae
        filter_upwards [] with x
        ring
      _ = (∫ x, f x * hermiteTensorEntry x J
          ∂(gaussianHyperplane θ)) * c := by
        rw [integral_mul_const]
      _ = barycenterHyperplane k θ f J * c := by rfl
  · intro J hJ
    let c : ℝ := ∏ j : Fin k, R (I j) (J j)
    simpa [c, mul_assoc] using (hsum J).mul_const c

/-! ## The source factor for the radial model -/

/-- If the orthogonal `R` maps `e_l` to `e_{l'}`, composing the radial model of axis `l` with `Rᵀ`
gives the radial model of axis `l'`. -/
lemma radialPolynomialFunction_comp_transpose_mulVec_of_axis_map
    {n : ℕ} (p : Polynomial ℝ) (l l' : Fin n)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsCoIsometry R)
    (hRl : R *ᵥ Pi.single l (1 : ℝ) = Pi.single l' (1 : ℝ))
    (x : Fin n → ℝ) :
    radialPolynomialFunction p l (R.transpose *ᵥ x) =
      radialPolynomialFunction p l' x := by
  have hcoord : (R.transpose *ᵥ x) l = x l' := by
    have h := dotProduct_mulVec_mulVec hR
      (Pi.single l (1 : ℝ)) (R.transpose *ᵥ x)
    rw [hRl, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec] at h
    simpa [single_dotProduct_one] using h.symm
  have hnorm :
      (R.transpose *ᵥ x) ⬝ᵥ (R.transpose *ᵥ x) = x ⬝ᵥ x := by
    exact dotProduct_mulVec_self (isCoIsometry_transpose hR) x
  unfold radialPolynomialFunction
  rw [hcoord, hnorm]

lemma radialPolynomialFunction_comp_transpose_mulVec_of_fixed_axis
    {n : ℕ} (p : Polynomial ℝ) (l : Fin n)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsCoIsometry R)
    (hRl : R *ᵥ Pi.single l (1 : ℝ) = Pi.single l (1 : ℝ))
    (x : Fin n → ℝ) :
    radialPolynomialFunction p l (R.transpose *ᵥ x) =
      radialPolynomialFunction p l x := by
  have hcoord : (R.transpose *ᵥ x) l = x l := by
    have h := dotProduct_mulVec_mulVec hR
      (Pi.single l (1 : ℝ)) (R.transpose *ᵥ x)
    rw [hRl, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec] at h
    simpa [single_dotProduct_one] using h.symm
  have hnorm :
      (R.transpose *ᵥ x) ⬝ᵥ (R.transpose *ᵥ x) = x ⬝ᵥ x := by
    exact dotProduct_mulVec_self (isCoIsometry_transpose hR) x
  unfold radialPolynomialFunction
  rw [hcoord, hnorm]

/-! ## Tensor contraction covariance -/

/-- Composition of slotwise matrix actions on tensors:
`applyTensor M (applyTensor N T) = applyTensor (N * M) T`. -/
lemma applyTensor_comp {n k : ℕ}
    (M N : Matrix (Fin n) (Fin n) ℝ) (T : (Fin k → Fin n) → ℝ) :
    applyTensor M (applyTensor N T) = applyTensor (N * M) T := by
  classical
  funext I
  simp only [applyTensor]
  calc
    ∑ J : Fin k → Fin n,
        (∑ K : Fin k → Fin n, T K * ∏ j, N (K j) (J j)) *
          ∏ j, M (J j) (I j)
        = ∑ J : Fin k → Fin n, ∑ K : Fin k → Fin n,
            (T K * ∏ j, N (K j) (J j)) * ∏ j, M (J j) (I j) := by
              apply Finset.sum_congr rfl
              intro J hJ
              rw [Finset.sum_mul]
    _ = ∑ K : Fin k → Fin n, ∑ J : Fin k → Fin n,
            (T K * ∏ j, N (K j) (J j)) * ∏ j, M (J j) (I j) := by
              rw [Finset.sum_comm]
    _ = ∑ K : Fin k → Fin n,
        T K * ∏ j, (N * M) (K j) (I j) := by
          apply Finset.sum_congr rfl
          intro K hK
          calc
            ∑ J : Fin k → Fin n,
                (T K * ∏ j, N (K j) (J j)) * ∏ j, M (J j) (I j)
                = T K * ∑ J : Fin k → Fin n,
                    (∏ j, N (K j) (J j)) * ∏ j, M (J j) (I j) := by
                      rw [Finset.mul_sum]
                      apply Finset.sum_congr rfl
                      intro J hJ
                      ring
            _ = T K * ∑ J : Fin k → Fin n,
                    ∏ j, N (K j) (J j) * M (J j) (I j) := by
                      apply congrArg (fun x : ℝ => T K * x)
                      apply Finset.sum_congr rfl
                      intro J hJ
                      rw [Finset.prod_mul_distrib]
            _ = T K * ∏ j, ∑ a : Fin n, N (K j) a * M a (I j) := by
                      have hsum := sum_prod_over_pi
                        (ι := Fin k) (κ := Fin n)
                        (fun j a => N (K j) a * M a (I j))
                      rw [hsum]
            _ = T K * ∏ j, (N * M) (K j) (I j) := by
                      congr 1

/-- The Hilbert–Schmidt norm of a tensor is invariant under an orthogonal matrix applied to every
slot. -/
lemma norm_sq_applyTensor_transpose {n k : ℕ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsCoIsometry R)
    (U : (Fin k → Fin n) → ℝ) :
    ∑ I : Fin k → Fin n, (applyTensor R.transpose U I) ^ 2 =
      ∑ I : Fin k → Fin n, (U I) ^ 2 := by
  have hOne : applyTensor (1 : Matrix (Fin n) (Fin n) ℝ) U = U := by
    classical
    funext I
    simp only [applyTensor, Matrix.one_apply]
    rw [Finset.sum_eq_single I]
    · simp
    · intro J hJ hJI
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hJI
      have hprod :
          (∏ i : Fin k, (if J i = I i then (1 : ℝ) else 0)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        exact ite_eq_right hj
      simp [hprod]
    · simp
  have h := norm_sq_applyRectTensor_eq_norm_sq_applyTensor
    (A := R) hR U
  have hRTself : R.transpose * R = 1 := mul_eq_one_comm.1 hR
  rw [hRTself] at h
  rw [hOne] at h
  simpa [applyRectTensor, applyTensor, Matrix.transpose_apply] using h

/-- **Orthogonal invariance of the defect.**  For an orthogonal `R`,
`hsNormSqDefect k (f ∘ Rᵀ) (R θ) = hsNormSqDefect k f θ`. -/
theorem hsNormSqDefect_comp_transpose_mulVec {n k : ℕ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsCoIsometry R)
    {θ : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ} (hf : Measurable f)
    (hfull : ∀ α : Fin n → ℕ,
      Integrable (fun x => f x * Gaussian.hermiteMulti (n := n) α x) (gaussianPi n))
    (hplane : ∀ I : Fin k → Fin n,
      Integrable (fun x => f x * hermiteTensorEntry x I)
        (gaussianHyperplane θ)) :
    hsNormSqDefect k (fun x => f (R.transpose *ᵥ x)) (R *ᵥ θ)
      = hsNormSqDefect k f θ := by
  classical
  have hbh :
      barycenterHyperplane k (R *ᵥ θ) (fun x => f (R.transpose *ᵥ x)) =
        applyTensor R.transpose (barycenterHyperplane k θ f) := by
    funext I
    rw [barycenterHyperplane_comp_transpose_mulVec hR hf hplane I]
    simp [applyTensor, Matrix.transpose_apply]
  have hbc :
      barycenter k (fun x => f (R.transpose *ᵥ x)) =
        applyTensor R.transpose (barycenter k f) := by
    funext I
    rw [barycenter_comp_transpose_mulVec hR hf hfull I]
    simp [applyTensor, Matrix.transpose_apply]
  let T : (Fin k → Fin n) → ℝ :=
    fun I => barycenterHyperplane k θ f I - barycenter k f I
  have hlin (M : Matrix (Fin n) (Fin n) ℝ)
      (U V : (Fin k → Fin n) → ℝ) :
      (fun I => applyTensor M U I - applyTensor M V I) =
        applyTensor M (fun I => U I - V I) := by
    funext I
    simp only [applyTensor]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro J hJ
    ring
  have hT :
      (fun I => barycenterHyperplane k (R *ᵥ θ)
          (fun x => f (R.transpose *ᵥ x)) I -
        barycenter k (fun x => f (R.transpose *ᵥ x)) I) =
        applyTensor R.transpose T := by
    rw [hbh, hbc]
    apply hlin
  have hproj :
      R.transpose * projPerpMatrix (R *ᵥ θ) =
        projPerpMatrix θ * R.transpose := by
    have hconj :
        R * projPerpMatrix θ * R.transpose =
          projPerpMatrix (R *ᵥ θ) := by
      exact transpose_mul_projPerpMatrix_mul (isCoIsometry_transpose hR) θ
    calc
      R.transpose * projPerpMatrix (R *ᵥ θ) =
          R.transpose * (R * projPerpMatrix θ * R.transpose) := by
            rw [hconj]
      _ = (R.transpose * R) * projPerpMatrix θ * R.transpose := by
        simp only [Matrix.mul_assoc]
      _ = projPerpMatrix θ * R.transpose := by
        rw [mul_eq_one_comm.1 hR, Matrix.one_mul]
  have hpoint :
      (fun I =>
          applyTensor (projPerpMatrix (R *ᵥ θ))
              (barycenterHyperplane k (R *ᵥ θ)
                (fun x => f (R.transpose *ᵥ x))) I -
            applyTensor (projPerpMatrix (R *ᵥ θ))
              (barycenter k (fun x => f (R.transpose *ᵥ x))) I) =
        applyTensor (projPerpMatrix (R *ᵥ θ)) (applyTensor R.transpose T) := by
    rw [hlin, hT]
  have hcomp :
      applyTensor (projPerpMatrix (R *ᵥ θ)) (applyTensor R.transpose T) =
        applyTensor (projPerpMatrix θ * R.transpose) T := by
    rw [applyTensor_comp, hproj]
  have hnorm :
      ∑ I : Fin k → Fin n,
          (applyTensor (projPerpMatrix θ * R.transpose) T I) ^ 2 =
        ∑ I : Fin k → Fin n, (applyTensor (projPerpMatrix θ) T I) ^ 2 := by
    have hcomp' :
        applyTensor R.transpose (applyTensor (projPerpMatrix θ) T) =
          applyTensor (projPerpMatrix θ * R.transpose) T :=
      applyTensor_comp R.transpose (projPerpMatrix θ) T
    rw [← hcomp']
    exact norm_sq_applyTensor_transpose hR _
  rw [hsNormSqDefect, hsNormSqDefect]
  calc
    (∑ I : (Fin k → Fin n),
          (applyTensor (projPerpMatrix (R *ᵥ θ))
              (barycenterHyperplane k (R *ᵥ θ)
                (fun x => f (R.transpose *ᵥ x))) I -
            applyTensor (projPerpMatrix (R *ᵥ θ))
              (barycenter k (fun x => f (R.transpose *ᵥ x))) I) ^ 2) =
        ∑ I : (Fin k → Fin n),
          (applyTensor (projPerpMatrix (R *ᵥ θ))
            (applyTensor R.transpose T) I) ^ 2 := by
              apply Finset.sum_congr rfl
              intro I hI
              exact congrArg (fun x : ℝ => x ^ 2) (congrFun hpoint I)
    _ = ∑ I : (Fin k → Fin n),
          (applyTensor (projPerpMatrix θ * R.transpose) T I) ^ 2 := by
              apply Finset.sum_congr rfl
              intro I hI
              exact congrArg (fun x : ℝ => x ^ 2) (congrFun hcomp I)
    _ = ∑ I : (Fin k → Fin n),
          (applyTensor (projPerpMatrix θ) T I) ^ 2 := hnorm
    _ = ∑ I : (Fin k → Fin n),
          (applyTensor (projPerpMatrix θ) (barycenterHyperplane k θ f) I -
            applyTensor (projPerpMatrix θ) (barycenter k f) I) ^ 2 := by
              apply Finset.sum_congr rfl
              intro I hI
              have hi := congrFun (hlin (projPerpMatrix θ)
                (barycenterHyperplane k θ f) (barycenter k f)) I
              simpa [T] using congrArg (fun x : ℝ => x ^ 2) hi.symm

end
end UniqueGames.EldanMoshkovitz
