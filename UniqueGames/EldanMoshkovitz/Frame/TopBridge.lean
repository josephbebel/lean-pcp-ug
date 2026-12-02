import UniqueGames.EldanMoshkovitz.HermiteTensor.TopComponent
import UniqueGames.EldanMoshkovitz.Frame.SphereBridge

/-!
# The top level component of the restriction defect over random frames

For a co-isometry `A` (an orthonormal `m`-frame in `ℝⁿ`), the level-`k` projection of the
restriction defect `levelDefect k f A` has squared norm `(k!)⁻¹` times
`∑_J (b_k(f|_A)_J − (A·b_k(f))_J)²`, a sum over tensor indices of a rectangular frame
contraction. This file identifies that sum with `hsNormSqDefectOfProj k f (Aᵀ A)`, the
integrand of the quantity `Q_k(f)` of Eldan–Moshkovitz (*Reduction From Non-Unique Games To
Boolean Unique Games*), written as a function of the projection `Aᵀ A`
(`top_level_sum_eq_hsNormSqDefectOfProj`). Integrating over a uniformly random frame then gives
the integral of `Q_k`'s integrand over the sphere
(`lintegral_top_levelDefectSq_eq_factorial_inv_mul_sphere`).

The proof keeps the full tensor index sum. The only change of variables is the Gaussian
pushforward through the frame embedding; the rectangular Hermite identity is applied at the
projected point `Aᵀ A *ᵥ x`.
-/

open scoped BigOperators InnerProductSpace
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian.Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-! ## Integrability of the projected barycenter coefficients -/

/-- For a co-isometry `A` with `f|_A ∈ L²`, each product `f · H_I` of `f` with a Hermite tensor
entry is integrable against the Gaussian pushed forward by the projection `Aᵀ A`. -/
lemma integrable_hsNormSqDefectOfProj_coeff
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    (f : (Fin n → ℝ) → ℝ) (hres : MemLp (restrictFun A f) 2 (gaussianPi m))
    (I : Fin k → Fin n) :
    Integrable (fun x => f x * hermiteTensorEntry x I)
      ((gaussianPi n).map (fun y => (A.transpose * A) *ᵥ y)) := by
  let pm : Matrix (Fin n) (Fin n) ℝ := A.transpose * A
  have hpoly : MemLp (fun y : Fin m → ℝ =>
      hermiteTensorEntry (embed A y) I) 2 (gaussianPi m) := by
    have hmem := memLp_mvEval (restrictPoly A (hermiteMv (multIdx I)))
    have hfun : (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) I) =
        mvEval (restrictPoly A (hermiteMv (multIdx I))) := by
      funext y
      rw [mvEval_restrictPoly]
      simpa [hermiteTensorEntry] using
        (congrFun (mvEval_hermiteMv (n := n) (multIdx I)) (embed A y)).symm
    rw [hfun]
    exact hmem
  have hcomp : AEStronglyMeasurable
      (fun y : Fin m → ℝ => restrictFun A f y *
        hermiteTensorEntry (embed A y) I) (gaussianPi m) :=
    hres.aestronglyMeasurable.mul hpoly.aestronglyMeasurable
  have hcont : Continuous (embed A) := by
    unfold embed
    fun_prop
  have hinj : Function.Injective (embed A) := by
    intro y z hyz
    have h := congrArg (fun v : Fin n → ℝ => A *ᵥ v) hyz
    change A *ᵥ embed A y = A *ᵥ embed A z at h
    rw [mulVec_embed hA, mulVec_embed hA] at h
    exact h
  have hembed : MeasurableEmbedding (embed A) := hcont.measurableEmbedding hinj
  have hg : AEStronglyMeasurable
      (fun x : Fin n → ℝ => f x * hermiteTensorEntry x I)
      ((gaussianPi m).map (embed A)) := by
    apply hembed.aestronglyMeasurable_map_iff.2
    simpa [Function.comp_def, restrictFun] using hcomp
  have hgint : Integrable
      (fun x : Fin n → ℝ => f x * hermiteTensorEntry x I)
      ((gaussianPi m).map (embed A)) := by
    rw [integrable_map_measure hg hembed.measurable.aemeasurable]
    have hmul := hres.integrable_mul hpoly
    have heq : ((fun x : Fin n → ℝ => f x * hermiteTensorEntry x I) ∘
        embed A) =
        (fun y : Fin m → ℝ => restrictFun A f y *
          hermiteTensorEntry (embed A y) I) := by
      funext y
      rfl
    rw [heq]
    exact hmul
  have hmap : (gaussianPi n).map (fun y : Fin n → ℝ => pm *ᵥ y) =
      (gaussianPi m).map (embed A) := by
    have hcomp' : (fun x : Fin n → ℝ => pm *ᵥ x) =
        (embed A) ∘ (fun x : Fin n → ℝ => A *ᵥ x) := by
      funext x
      simp [pm, embed, Matrix.mulVec_mulVec]
    rw [hcomp', ← MeasureTheory.Measure.map_map hembed.measurable
      (measurable_mulVec A), gaussianPi_map_mulVec hA]
  rw [show (fun y : Fin n → ℝ => pm *ᵥ y) =
      (fun y : Fin n → ℝ => (A.transpose * A) *ᵥ y) by
        funext y
        rfl, hmap]
  exact hgint

/-! ## The top component as the paper's projected barycenter defect -/

/-- For a co-isometry `A` with `f|_A ∈ L²`, the squared entries of the difference between the
`k`-barycenter of the restriction `f|_A` and the frame contraction of `b_k(f)`, summed over all
indices, equal `hsNormSqDefectOfProj k f (Aᵀ A)`. -/
theorem top_level_sum_eq_hsNormSqDefectOfProj
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    (f : (Fin n → ℝ) → ℝ)
    (hres : MemLp (restrictFun A f) 2 (gaussianPi m)) :
    ∑ J : Fin k → Fin m,
        (barycenter k (restrictFun A f) J -
          applyRectTensor A (barycenter k f) J) ^ 2 =
      hsNormSqDefectOfProj k f (A.transpose * A) := by
  let t : (Fin k → Fin n) → ℝ := fun I =>
    ∫ x, f x * hermiteTensorEntry x I
      ∂((gaussianPi n).map (fun y => (A.transpose * A) *ᵥ y))
  have htint : ∀ I : Fin k → Fin n,
      Integrable (fun x => f x * hermiteTensorEntry x I)
        ((gaussianPi n).map (fun y => (A.transpose * A) *ᵥ y)) := by
    intro I
    exact integrable_hsNormSqDefectOfProj_coeff A hA f hres I
  have hbar : barycenter k (restrictFun A f) = applyRectTensor A t := by
    funext J
    rw [barycenter]
    have hleft_int : Integrable
        (fun y : Fin m → ℝ => restrictFun A f y * hermiteTensorEntry y J)
          (gaussianPi m) := hres.integrable_mul
      (show MemLp (hermiteTensorEntry (k := k) (n := m) · J) 2
          (gaussianPi m) by
        change MemLp (Gaussian.hermiteMulti (n := m) (multIdx J)) 2 (gaussianPi m)
        exact hermiteMulti_memLp_two_gaussianPi (n := m) (multIdx J))
    have hleft := integral_comp_mulVec hA
      (fun y : Fin m → ℝ => restrictFun A f y * hermiteTensorEntry y J)
      hleft_int.aestronglyMeasurable
    rw [← hleft]
    simp only [restrictFun, embed]
    let pm : Matrix (Fin n) (Fin n) ℝ := A.transpose * A
    rw [show (fun x : Fin n → ℝ =>
        f (A.transpose *ᵥ (A *ᵥ x)) * hermiteTensorEntry (A *ᵥ x) J) =
        (fun x : Fin n → ℝ =>
          f (pm *ᵥ x) * hermiteTensorEntry (A *ᵥ x) J) by
          funext x
          simp [pm, Matrix.mulVec_mulVec]]
    have hAP (x : Fin n → ℝ) : A *ᵥ (pm *ᵥ x) = A *ᵥ x := by
      rw [Matrix.mulVec_mulVec, show pm = A.transpose * A by rfl,
        ← Matrix.mul_assoc, hA, Matrix.one_mul]
    rw [show (fun x : Fin n → ℝ =>
        f (pm *ᵥ x) * hermiteTensorEntry (A *ᵥ x) J) =
        (fun x : Fin n → ℝ =>
          f (pm *ᵥ x) * hermiteTensorEntry (A *ᵥ (pm *ᵥ x)) J) by
          funext x
          rw [hAP x]]
    have hherm (x : Fin n → ℝ) : hermiteTensorEntry (A *ᵥ (pm *ᵥ x)) J =
        ∑ I : Fin k → Fin n, hermiteTensorEntry (pm *ᵥ x) I *
          ∏ j : Fin k, A (J j) (I j) := hermiteTensorEntry_mulVec hA (pm *ᵥ x) J
    rw [show (fun x : Fin n → ℝ =>
        f (pm *ᵥ x) * hermiteTensorEntry (A *ᵥ (pm *ᵥ x)) J) =
        (fun x : Fin n → ℝ => f (pm *ᵥ x) *
          (∑ I : Fin k → Fin n, hermiteTensorEntry (pm *ᵥ x) I *
            ∏ j : Fin k, A (J j) (I j))) by
          funext x
          rw [hherm x]]
    rw [show (fun x : Fin n → ℝ => f (pm *ᵥ x) *
        (∑ I : Fin k → Fin n, hermiteTensorEntry (pm *ᵥ x) I *
          ∏ j : Fin k, A (J j) (I j))) =
        (fun x : Fin n → ℝ => ∑ I : Fin k → Fin n,
          f (pm *ᵥ x) * (hermiteTensorEntry (pm *ᵥ x) I *
            ∏ j : Fin k, A (J j) (I j))) by
          funext x
          rw [Finset.mul_sum]]
    have hsumInt : ∀ I ∈ (Finset.univ : Finset (Fin k → Fin n)),
        Integrable (fun x : Fin n → ℝ =>
          f (pm *ᵥ x) * (hermiteTensorEntry (pm *ᵥ x) I *
            ∏ j : Fin k, A (J j) (I j))) (gaussianPi n) := by
      intro I hI
      have hTI : Integrable (fun x : Fin n → ℝ =>
          f x * hermiteTensorEntry x I)
          ((gaussianPi n).map (fun y => pm *ᵥ y)) := by
        simpa [pm] using htint I
      simpa [Function.comp_def, mul_assoc, mul_comm, mul_left_comm] using
        (hTI.comp_measurable (measurable_mulVec pm)).const_mul
          (∏ j : Fin k, A (J j) (I j))
    rw [integral_finsetSum (Finset.univ) hsumInt]
    simp only [applyRectTensor, t]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    have hTI : Integrable (fun x : Fin n → ℝ =>
        f x * hermiteTensorEntry x I)
        ((gaussianPi n).map (fun y => pm *ᵥ y)) := by
      simpa [pm] using htint I
    have hmapI := integral_map (measurable_mulVec pm).aemeasurable
      hTI.aestronglyMeasurable
    calc
      (∫ x : Fin n → ℝ, f (pm *ᵥ x) *
          (hermiteTensorEntry (pm *ᵥ x) I *
            ∏ j : Fin k, A (J j) (I j)) ∂(gaussianPi n)) =
          (∫ x : Fin n → ℝ,
            f (pm *ᵥ x) * hermiteTensorEntry (pm *ᵥ x) I
              ∂(gaussianPi n)) * ∏ j : Fin k, A (J j) (I j) := by
        rw [show (fun x : Fin n → ℝ => f (pm *ᵥ x) *
            (hermiteTensorEntry (pm *ᵥ x) I *
              ∏ j : Fin k, A (J j) (I j))) =
            (fun x : Fin n → ℝ =>
              (f (pm *ᵥ x) * hermiteTensorEntry (pm *ᵥ x) I) *
                ∏ j : Fin k, A (J j) (I j)) by
              funext x
              ring]
        rw [integral_mul_const]
      _ = (∫ x : Fin n → ℝ, f x * hermiteTensorEntry x I
          ∂((gaussianPi n).map (fun y => (A.transpose * A) *ᵥ y))) *
            ∏ j : Fin k, A (J j) (I j) := by
        rw [← hmapI]
  have hnorm := norm_sq_applyRectTensor_eq_norm_sq_applyTensor hA
    (fun I : Fin k → Fin n => t I - barycenter k f I)
  rw [hsNormSqDefectOfProj]
  calc
    ∑ J : Fin k → Fin m,
        (barycenter k (restrictFun A f) J -
          applyRectTensor A (barycenter k f) J) ^ 2 =
        ∑ J : Fin k → Fin m,
          (applyRectTensor A
            (fun I => t I - barycenter k f I) J) ^ 2 := by
      rw [hbar]
      apply Finset.sum_congr rfl
      intro J hJ
      congr 1
      simp [applyRectTensor, Finset.sum_sub_distrib, sub_mul]
    _ = ∑ I : Fin k → Fin n,
        (applyTensor (A.transpose * A)
          (fun I => t I - barycenter k f I) I) ^ 2 := hnorm
    _ = ∑ I : Fin k → Fin n,
        (applyTensor (A.transpose * A) t I -
          applyTensor (A.transpose * A) (barycenter k f) I) ^ 2 := by
      apply Finset.sum_congr rfl
      intro I hI
      congr 1
      simp [applyTensor, Finset.sum_sub_distrib, sub_mul]

/-! ## The frame-integrated top component -/

/-- Integrated over a uniformly random `m`-frame in `ℝⁿ` with `m + 1 = n`, the squared norm of
the level-`k` projection of the restriction defect `levelDefect k f A` equals `(k!)⁻¹` times the
integral of the `Q_k` integrand `hsNormSqDefect k f θ` over the uniform sphere. This is the top
term of the decomposition of `levelDefect`; it says nothing about the lower components created by
restricting the source level. -/
theorem lintegral_top_levelDefectSq_eq_factorial_inv_mul_sphere
    {m n k : ℕ} (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n))
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (gaussianPi m))
    (hmeas : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      ENNReal.ofReal (hsNormSqDefectOfProj k f Pm))) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) k (levelDefect k f A (hres A))‖ ^ 2) ∂ν =
      ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) *
        ∫⁻ θ, ENNReal.ofReal (hsNormSqDefect k f θ) ∂(sphereLaw n) := by
  have hae : ∀ᵐ A ∂ν,
      ENNReal.ofReal
          (‖levelProjL2 (n := m) k (levelDefect k f A (hres A))‖ ^ 2) =
        ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹ *
          hsNormSqDefectOfProj k f (A.transpose * A)) := by
    filter_upwards [hν.coisometry] with A hA
    rw [norm_sq_levelProjL2_levelDefect_eq_factorial_inv_sum A hA f hf (hres A),
      top_level_sum_eq_hsNormSqDefectOfProj A hA f (hres A)]
  have hproj : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ENNReal.ofReal (hsNormSqDefectOfProj k f (A.transpose * A))) :=
    hmeas.comp measurable_transpose_mul_self
  have hfac : 0 ≤ (Nat.factorial k : ℝ)⁻¹ := by positivity
  calc
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) k (levelDefect k f A (hres A))‖ ^ 2) ∂ν =
        ∫⁻ A, ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹ *
          hsNormSqDefectOfProj k f (A.transpose * A)) ∂ν :=
      lintegral_congr_ae hae
    _ = ∫⁻ A, ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) *
          ENNReal.ofReal (hsNormSqDefectOfProj k f (A.transpose * A)) ∂ν := by
      apply lintegral_congr
      intro A
      rw [ENNReal.ofReal_mul hfac]
    _ = ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) *
          ∫⁻ A, ENNReal.ofReal (hsNormSqDefectOfProj k f (A.transpose * A)) ∂ν := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) *
          ∫⁻ θ, ENNReal.ofReal (hsNormSqDefect k f θ) ∂(sphereLaw n) := by
      rw [lintegral_hsNormSqDefectOfProj_frame hmn ν hν k f hmeas]

end
end UniqueGames.EldanMoshkovitz
