import UniqueGames.EldanMoshkovitz.Residual.Barycenter
import UniqueGames.EldanMoshkovitz.OrthogonalDefectCovariance
import Gaussian.Sphere.Transitivity

/-!
# The radial-model barycenter defect in §6.3

For the radial model `f(x) = p(x_l √n / |x|)` of §6.3 of Eldan–Moshkovitz, *Reduction From
Non-Unique Games To Boolean Unique Games*, this file bounds the projected barycenter defect
`hsNormSqDefect k f θ = ‖P_{θ^⊥}(b_k(f; θ) − b_k(f))‖²_HS` and its sphere average `Qk k f`.

* `exists_hsNormSqDefect_radial_le_of_natDegree_le`: for every unit normal `θ`, the defect is at
  most `C ‖p‖²_γ (θ_l⁴ + 1/(N + 2)²)`. The canonical residual estimate
  `exists_hsNormSqDefect_canonicalResidual_le_of_natDegree_le`, stated for the last coordinate
  of a canonical frame, is moved to an arbitrary axis `l` and normal `θ` by an orthogonal change
  of frame.
* `exists_Qk_radial_le_of_natDegree_le`: averaging over `θ` uniform on the sphere,
  `Qk k f ≤ 4 C ‖p‖²_γ / (N + 2)²`.
-/

open scoped BigOperators InnerProductSpace
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian.Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-! ## General-axis pointwise transport -/

/-- Pointwise bound on the barycenter defect of the radial model: there is `C > 0`, depending on
`D` and `k`, such that for every `N`, every `p` of degree at most `D` with
`4 (deg p + 3) + 1 ≤ N`, every axis `l` and every unit vector `θ` in `ℝ^(N+2)`,
`hsNormSqDefect k f θ ≤ C ‖p‖²_γ (θ_l⁴ + 1/(N + 2)²)`. -/
theorem exists_hsNormSqDefect_radial_le_of_natDegree_le (D k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), ∀ (p : Polynomial ℝ), p.natDegree ≤ D →
        ∀ {l : Fin (N + 1 + 1)} {θ : Fin (N + 1 + 1) → ℝ},
          θ ⬝ᵥ θ = 1 → 4 * (p.natDegree + 3) + 1 ≤ N →
            hsNormSqDefect k (radialPolynomialFunction p l) θ ≤
              C * ‖polynomialGaussianL2 p‖ ^ 2 *
                (θ l ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) := by
  obtain ⟨C, hCpos, hC⟩ :=
    exists_hsNormSqDefect_canonicalResidual_le_of_natDegree_le D k
  refine ⟨C, hCpos, ?_⟩
  intro N p hp l θ hθ hN
  have ha : θ l ^ 2 ≤ 1 := by
    have h := Gaussian.sq_dotProduct_le_one_of_unit
      (Gaussian.dotProduct_self_single_one l) hθ
    simpa [single_dotProduct_one] using h
  have hsqrt : (θ l) ^ 2 + (Real.sqrt (1 - (θ l) ^ 2)) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by linarith)]
    ring
  have hframe := canonicalResidualAffineFrame_isCoIsometry N (θ l)
    (Real.sqrt (1 - (θ l) ^ 2)) hsqrt
  let e : Fin (N + 1 + 1) → ℝ := Pi.single (Fin.last (N + 1)) (1 : ℝ)
  let u : Fin (N + 1 + 1) → ℝ :=
    canonicalResidualAffineFrame N (θ l) (Real.sqrt (1 - (θ l) ^ 2)) *ᵥ e
  let v : Fin (N + 1 + 1) → ℝ := Pi.single l (1 : ℝ)
  have hu : u ⬝ᵥ u = 1 := by
    dsimp [u, e]
    rw [Gaussian.dotProduct_mulVec_mulVec hframe]
    exact Gaussian.dotProduct_self_single_one _
  have hv : v ⬝ᵥ v = 1 := by
    dsimp [v]
    exact Gaussian.dotProduct_self_single_one _
  have hvlast :
      (canonicalResidualAffineFrame N (θ l) (Real.sqrt (1 - (θ l) ^ 2)) *ᵥ
          (Pi.single (Fin.last (N + 1)) (1 : ℝ)) : Fin (N + 1 + 1) → ℝ)
          (Fin.last (N + 1)) = θ l := by
    rw [canonicalResidualAffineFrame_mulVec_last]
    simp
  have hdot : v ⬝ᵥ θ = e ⬝ᵥ u := by
    dsimp [v, e, u]
    calc
      (Pi.single l (1 : ℝ) : Fin (N + 1 + 1) → ℝ) ⬝ᵥ θ = θ l :=
        single_dotProduct_one l θ
      _ = (canonicalResidualAffineFrame N (θ l) (Real.sqrt (1 - (θ l) ^ 2)) *ᵥ
          (Pi.single (Fin.last (N + 1)) (1 : ℝ)) :
            Fin (N + 1 + 1) → ℝ) (Fin.last (N + 1)) := hvlast.symm
      _ = (Pi.single (Fin.last (N + 1)) (1 : ℝ) : Fin (N + 1 + 1) → ℝ) ⬝ᵥ
          (canonicalResidualAffineFrame N (θ l) (Real.sqrt (1 - (θ l) ^ 2)) *ᵥ
            (Pi.single (Fin.last (N + 1)) (1 : ℝ))) :=
        (single_dotProduct_one _ _).symm
  obtain ⟨Q, hQraw, hQl, hQθ⟩ :=
    Gaussian.exists_orthogonal_mulVec_pair
      (u₁ := e) (u₂ := u) (v₁ := v) (v₂ := θ)
      (Gaussian.dotProduct_self_single_one _)
      hu hv hθ hdot
  have hQ : IsCoIsometry Q := hQraw
  have hf : Measurable (radialPolynomialFunction p l :
      (Fin (N + 1 + 1) → ℝ) → ℝ) :=
    measurable_radialPolynomialFunction p l
  have hfull : ∀ α : Fin (N + 1 + 1) → ℕ,
      Integrable (fun x => radialPolynomialFunction p l x *
        Gaussian.hermiteMulti (n := N + 1 + 1) α x) (gaussianPi (N + 1 + 1)) := by
    let B : ℝ := absCoeffSum p * (1 + Real.sqrt (N + 1 + 1 : ℝ)) ^ p.natDegree
    have hrad : MemLp (radialPolynomialFunction p l :
        (Fin (N + 1 + 1) → ℝ) → ℝ) 2 (gaussianPi (N + 1 + 1)) :=
      MemLp.of_bound hf.aestronglyMeasurable B
        (ae_of_all _ (fun x => by
          simpa [B] using norm_radialPolynomialFunction_le p l x))
    intro α
    exact hrad.integrable_mul (hermiteMulti_memLp_two_gaussianPi α)
  have hplane : ∀ I : Fin k → Fin (N + 1 + 1),
      Integrable (fun x : Fin (N + 1 + 1) → ℝ =>
        radialPolynomialFunction p l x * hermiteTensorEntry x I)
        (gaussianHyperplane θ) := by
    obtain ⟨Q₀, hQ₀, hQ₀θ⟩ :=
      exists_rotation_map hθ (Gaussian.dotProduct_self_single_one l)
    intro I
    rw [← hQ₀θ]
    exact integrable_radialPolynomialFunction_mul_hermiteTensorEntry_rotated_hyperplane
      p l Q₀ hQ₀ I
  have hcov := hsNormSqDefect_comp_transpose_mulVec hQ hf hfull hplane
  have hsource :
      (fun x : Fin (N + 1 + 1) → ℝ =>
        radialPolynomialFunction p l (Q.transpose *ᵥ x)) =
      radialPolynomialFunction p (Fin.last (N + 1)) := by
    funext x
    exact radialPolynomialFunction_comp_transpose_mulVec_of_axis_map p l
      (Fin.last (N + 1)) hQ hQl x
  have hcanonical := hC p hp hN ha
  calc
    hsNormSqDefect k (radialPolynomialFunction p l) θ =
        hsNormSqDefect k
          (fun x => radialPolynomialFunction p l (Q.transpose *ᵥ x))
          (Q *ᵥ θ) := hcov.symm
    _ = hsNormSqDefect k (radialPolynomialFunction p (Fin.last (N + 1)))
          (Q *ᵥ θ) := by rw [hsource]
    _ = hsNormSqDefect k (radialPolynomialFunction p (Fin.last (N + 1)))
          (canonicalResidualAffineFrame N (θ l) (Real.sqrt (1 - (θ l) ^ 2)) *ᵥ
            (Pi.single (Fin.last (N + 1)) (1 : ℝ))) := by rw [hQθ]
    _ ≤ C * ‖polynomialGaussianL2 p‖ ^ 2 *
          (θ l ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) := hcanonical

/-! ## Measurability of the projection parametrization -/

lemma measurable_hsNormSqDefectOfProj {n k : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Measurable f) :
    Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      hsNormSqDefectOfProj k f Pm) := by
  classical
  have hmul : Measurable
      (fun z : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) =>
        z.1 *ᵥ z.2) := by
    refine Measurable.of_eval (fun i => ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ (fun j _ =>
      ((measurable_matrix_entry i j).comp measurable_fst).mul
        ((measurable_pi_apply j).comp measurable_snd))
  have hcoeff (I : Fin k → Fin n) :
      Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
        ∫ x, f x * hermiteTensorEntry x I ∂
          ((gaussianPi n).map (fun y => Pm *ᵥ y))) := by
    let G : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) → ℝ := fun z =>
      f (z.1 *ᵥ z.2) * hermiteTensorEntry (z.1 *ᵥ z.2) I
    have hG : Measurable G :=
      (hf.comp hmul).mul ((measurable_hermiteTensorEntry I).comp hmul)
    have hInt : StronglyMeasurable
        (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
          ∫ y, G (Pm, y) ∂(gaussianPi n)) :=
      hG.stronglyMeasurable.integral_prod_right'
    have heq : (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
        ∫ x, f x * hermiteTensorEntry x I ∂
          ((gaussianPi n).map (fun y => Pm *ᵥ y))) =
        (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
          ∫ y, G (Pm, y) ∂(gaussianPi n)) := by
      funext Pm
      dsimp [G]
      exact integral_map (measurable_mulVec Pm).aemeasurable
        (hf.mul (measurable_hermiteTensorEntry I)).aestronglyMeasurable
    rw [heq]
    exact hInt.measurable
  have happly (I : Fin k → Fin n) :
      Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
        applyTensor Pm
          (fun I => ∫ x, f x * hermiteTensorEntry x I ∂
            ((gaussianPi n).map (fun y => Pm *ᵥ y))) I) := by
    unfold applyTensor
    exact Finset.measurable_fun_sum Finset.univ fun J _ =>
      (hcoeff J).mul (Finset.measurable_fun_prod Finset.univ
        (fun j _ => measurable_matrix_entry (J j) (I j)))
  have hconstant (I : Fin k → Fin n) :
      Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
        applyTensor Pm (barycenter k f) I) := by
    unfold applyTensor
    exact Finset.measurable_fun_sum Finset.univ fun J _ =>
      (measurable_const (a := barycenter k f J)).mul
        (Finset.measurable_fun_prod Finset.univ (fun j _ => measurable_matrix_entry (J j) (I j)))
  unfold hsNormSqDefectOfProj
  apply Finset.measurable_sum
  intro I hI
  exact ((happly I).sub (hconstant I)).pow_const 2

/-! ## The radial-model sphere aggregate -/

/-- Sphere aggregate for the radial model: there is `C > 0`, depending on `D` and `k`, such that
for every `N`, every `p` of degree at most `D` with `4 (deg p + 3) + 1 ≤ N` and every axis `l`,
`Qk k f ≤ 4 C ‖p‖²_γ / (N + 2)²`. -/
theorem exists_Qk_radial_le_of_natDegree_le (D k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), ∀ (p : Polynomial ℝ), p.natDegree ≤ D →
        ∀ {l : Fin (N + 1 + 1)}, 4 * (p.natDegree + 3) + 1 ≤ N →
          Qk k (radialPolynomialFunction p l) ≤
            4 * (C * ‖polynomialGaussianL2 p‖ ^ 2) /
              ((N : ℝ) + 2) ^ 2 := by
  obtain ⟨C, hCpos, hpointwise⟩ :=
    exists_hsNormSqDefect_radial_le_of_natDegree_le D k
  refine ⟨C, hCpos, ?_⟩
  intro N p hp l hN
  have hn : 0 < N + 1 + 1 := by omega
  have hf : Measurable (radialPolynomialFunction p l :
      (Fin (N + 1 + 1) → ℝ) → ℝ) :=
    measurable_radialPolynomialFunction p l
  have hmeasProj := measurable_hsNormSqDefectOfProj (k := k) hf
  have hmeas : AEStronglyMeasurable
      (fun θ : Fin (N + 1 + 1) → ℝ =>
        hsNormSqDefect k (radialPolynomialFunction p l) θ)
      (sphereLaw (N + 1 + 1)) := by
    have hcomp : Measurable (fun θ : Fin (N + 1 + 1) → ℝ =>
        hsNormSqDefectOfProj k (radialPolynomialFunction p l)
          (projPerpMatrix θ)) :=
      hmeasProj.comp measurable_projPerpMatrix
    simpa only [hsNormSqDefectOfProj_projPerpMatrix] using hcomp.aestronglyMeasurable
  let H : ℝ := C * ‖polynomialGaussianL2 p‖ ^ 2
  have hH : 0 ≤ H := by
    dsimp [H]
    exact mul_nonneg (le_of_lt hCpos) (sq_nonneg _)
  have hbound : ∀ᵐ θ ∂(sphereLaw (N + 1 + 1)),
      hsNormSqDefect k (radialPolynomialFunction p l) θ ≤
        H * (θ l ^ 4 + 1 / ((N + 1 + 1 : ℕ) : ℝ) ^ 2) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    have h := hpointwise N p hp (l := l) (θ := θ) hθ hN
    simpa [H, Nat.cast_add, add_assoc] using h
  have hQ := Qk_le_of_pointwise hn hH l hmeas hbound
  dsimp [H] at hQ ⊢
  convert hQ using 1; norm_num [Nat.cast_add, add_assoc]

end
end UniqueGames.EldanMoshkovitz
