import UniqueGames.EldanMoshkovitz.HermiteTensor.TopComponent
import UniqueGames.EldanMoshkovitz.HyperplaneNormal
import Gaussian.Linear.Integrability

/-!
# The constant Hermite coefficient of a restricted degree-2 level

The level defect `levelDefect k f A` has components at target Hermite levels below `k`, because
the restriction of a source Hermite level of degree `k` to the row space of `A` need not be
homogeneous in the target coordinates.  This file computes the simplest such component: the
constant (level-0) target coefficient of the restricted degree-2 level `(f^{= 2})|_V`.

For any `A`, the Gaussian mean of the restricted Hermite tensor entry `H^{(2)}_I(Aᵀ y)` is
`(AᵀA)_{I₀I₁} − [I₀ = I₁]` (`integral_hermiteTensorEntry_embed_two`), so the constant coefficient
is `½ ∑_I b₂(f)_I ((AᵀA)_{I₀I₁} − [I₀ = I₁])`, with `b₂(f)` the degree-2 barycenter
(`hermiteCoeff_zero_restrictPoly_levelTruncMv_two`).  When `A` has orthonormal rows spanning the
hyperplane `θ^⊥` (`m + 1 = n`), `AᵀA = I − θθᵀ` and the coefficient is
`−½ ⟨b₂(f), θ ⊗ θ⟩` (`hermiteCoeff_zero_restrictPoly_levelTruncMv_two_of_normal`); its square is
the squared norm of the level-0 component
(`norm_sq_levelProjL2_zero_restrictPoly_levelTruncMv_two_of_normal`).
-/

open scoped BigOperators InnerProductSpace
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian.Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-! ## Gaussian second moments of linear forms -/

/-- The second moment of a linear form under the standard Gaussian: `E[⟨a, y⟩²] = ∑ᵢ aᵢ²`. -/
lemma integral_sq_linearFunctional_gaussianPi {m : ℕ} (a : Fin m → ℝ) :
    ∫ y : Fin m → ℝ, (Gaussian.linearFunctional a y) ^ (2 : ℕ) ∂(gaussianPi m) =
      ∑ i : Fin m, (a i) ^ (2 : ℕ) := by
  let s : ℝ := ∑ i : Fin m, (a i) ^ (2 : ℕ)
  have hs0 : 0 ≤ s := by
    exact Finset.sum_nonneg fun i _ => by positivity
  by_cases hs : s = 0
  · have hzero : Gaussian.linearFunctional a = 0 :=
      Gaussian.linearFunctional_eq_zero_of_sq_sum_eq_zero a hs
    rw [hzero]
    simp [s, hs]
  · let σ : ℝ := Real.sqrt s
    let v : Fin m → ℝ := fun i => a i / σ
    have hσpos : 0 < σ := by
      dsimp [σ]
      exact Real.sqrt_pos.2 (lt_of_le_of_ne hs0 (Ne.symm hs))
    have hv : ∑ i : Fin m, (v i) ^ (2 : ℕ) = 1 := by
      have hσ2 : σ ^ (2 : ℕ) = s := by
        dsimp [σ]
        simpa [pow_two] using Real.sq_sqrt hs0
      calc
        ∑ i : Fin m, (v i) ^ (2 : ℕ) = s / σ ^ (2 : ℕ) := by
          rw [Finset.sum_div]
          congr 1
          ext i
          dsimp [v]
          field_simp [hσpos.ne']
        _ = 1 := by rw [hσ2]; field_simp [hs]
    have hscale : ∀ y : Fin m → ℝ,
        Gaussian.linearFunctional a y = σ * Gaussian.linearFunctional v y := by
      intro y
      unfold Gaussian.linearFunctional v
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      field_simp [hσpos.ne']
    have hmap :
        Measure.map (Gaussian.linearFunctional v) (gaussianPi m) = gaussianReal 0 1 := by
      simpa [gaussianPi] using (Gaussian.gaussianPi_map_linearFunctional (n := m) v hv)
    have hmeas : Measurable (fun u : ℝ => u ^ (2 : ℕ)) := by fun_prop
    calc
      ∫ y : Fin m → ℝ, (Gaussian.linearFunctional a y) ^ (2 : ℕ) ∂(gaussianPi m) =
          ∫ y : Fin m → ℝ, σ ^ (2 : ℕ) *
            (Gaussian.linearFunctional v y) ^ (2 : ℕ) ∂(gaussianPi m) := by
              apply integral_congr_ae
              filter_upwards with y
              rw [hscale y]
              ring
      _ = σ ^ (2 : ℕ) *
          ∫ y : Fin m → ℝ, (Gaussian.linearFunctional v y) ^ (2 : ℕ) ∂(gaussianPi m) := by
            rw [integral_const_mul]
      _ = σ ^ (2 : ℕ) *
          ∫ u : ℝ, u ^ (2 : ℕ) ∂(gaussianReal 0 1) := by
            congr 1
            rw [← hmap]
            exact (integral_map (Gaussian.linearFunctional_measurable v).aemeasurable
              hmeas.aestronglyMeasurable).symm
      _ = σ ^ (2 : ℕ) := by rw [Gaussian.gaussian_moments.2]; ring
      _ = s := by
        dsimp [σ]
        simpa [pow_two] using Real.sq_sqrt hs0

/-- The Gaussian covariance of two linear forms: `E[⟨a, y⟩ ⟨b, y⟩] = ∑ᵢ aᵢ bᵢ`. -/
lemma integral_mul_linearFunctional_gaussianPi {m : ℕ} (a b : Fin m → ℝ) :
    ∫ y : Fin m → ℝ, Gaussian.linearFunctional a y * Gaussian.linearFunctional b y
      ∂(gaussianPi m) = ∑ i : Fin m, a i * b i := by
  have hsq : ∀ c : Fin m → ℝ,
      ∫ y : Fin m → ℝ, (Gaussian.linearFunctional c y) ^ (2 : ℕ) ∂(gaussianPi m) =
        ∑ i : Fin m, (c i) ^ (2 : ℕ) :=
    integral_sq_linearFunctional_gaussianPi
  have hinta : Integrable (fun y : Fin m → ℝ => (Gaussian.linearFunctional a y) ^ (2 : ℕ))
      (gaussianPi m) := Gaussian.integrable_sq_linearFunctional a
  have hintb : Integrable (fun y : Fin m → ℝ => (Gaussian.linearFunctional b y) ^ (2 : ℕ))
      (gaussianPi m) := Gaussian.integrable_sq_linearFunctional b
  have hintab : Integrable
      (fun y : Fin m → ℝ => Gaussian.linearFunctional a y * Gaussian.linearFunctional b y)
      (gaussianPi m) := by
    have hmem_a : MemLp (fun y : Fin m → ℝ => Gaussian.linearFunctional a y) 2
        (gaussianPi m) :=
      (memLp_two_iff_integrable_sq (Gaussian.linearFunctional_measurable a).aestronglyMeasurable).2
        hinta
    have hmem_b : MemLp (fun y : Fin m → ℝ => Gaussian.linearFunctional b y) 2
        (gaussianPi m) :=
      (memLp_two_iff_integrable_sq (Gaussian.linearFunctional_measurable b).aestronglyMeasurable).2
        hintb
    exact hmem_a.integrable_mul hmem_b
  have hsum : ∀ c d : Fin m → ℝ,
      (fun y : Fin m → ℝ => Gaussian.linearFunctional (c + d) y) =
        (fun y => Gaussian.linearFunctional c y + Gaussian.linearFunctional d y) := by
    intro c d
    funext y
    change (∑ i : Fin m, (c + d) i * y i) =
      (∑ i : Fin m, c i * y i) + ∑ i : Fin m, d i * y i
    simp only [Pi.add_apply]
    calc
      (∑ i : Fin m, (c i + d i) * y i) =
          ∑ i : Fin m, (c i * y i + d i * y i) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = (∑ i : Fin m, c i * y i) + ∑ i : Fin m, d i * y i :=
        Finset.sum_add_distrib
  have hplus :
      ∫ y : Fin m → ℝ, (Gaussian.linearFunctional (a + b) y) ^ (2 : ℕ) ∂(gaussianPi m) =
        (∫ y : Fin m → ℝ, (Gaussian.linearFunctional a y) ^ (2 : ℕ) ∂(gaussianPi m)) +
          (∫ y : Fin m → ℝ, (Gaussian.linearFunctional b y) ^ (2 : ℕ) ∂(gaussianPi m)) +
            2 * ∫ y : Fin m → ℝ,
              Gaussian.linearFunctional a y * Gaussian.linearFunctional b y ∂(gaussianPi m) := by
    have hsum_point : ∀ y : Fin m → ℝ,
        Gaussian.linearFunctional (a + b) y =
          Gaussian.linearFunctional a y + Gaussian.linearFunctional b y := by
      intro y
      exact congrFun (hsum a b) y
    rw [show (fun y : Fin m → ℝ => (Gaussian.linearFunctional (a + b) y) ^ (2 : ℕ)) =
      (fun y => (Gaussian.linearFunctional a y + Gaussian.linearFunctional b y) ^ (2 : ℕ)) by
        funext y; rw [hsum_point y]]
    rw [show (fun y : Fin m → ℝ =>
      (Gaussian.linearFunctional a y + Gaussian.linearFunctional b y) ^ (2 : ℕ)) =
      (fun y => (Gaussian.linearFunctional a y) ^ (2 : ℕ) +
        (Gaussian.linearFunctional b y) ^ (2 : ℕ) +
          2 * (Gaussian.linearFunctional a y * Gaussian.linearFunctional b y)) by
      funext y; ring]
    calc
      (∫ y : Fin m → ℝ,
          (Gaussian.linearFunctional a y) ^ (2 : ℕ) +
            (Gaussian.linearFunctional b y) ^ (2 : ℕ) +
              2 * (Gaussian.linearFunctional a y * Gaussian.linearFunctional b y)
            ∂(gaussianPi m)) =
          (∫ y : Fin m → ℝ,
            (Gaussian.linearFunctional a y) ^ (2 : ℕ) +
              (Gaussian.linearFunctional b y) ^ (2 : ℕ) ∂(gaussianPi m)) +
            ∫ y : Fin m → ℝ,
              2 * (Gaussian.linearFunctional a y * Gaussian.linearFunctional b y) ∂(gaussianPi m) := by
                rw [show (fun y : Fin m → ℝ =>
                  (Gaussian.linearFunctional a y) ^ (2 : ℕ) +
                    (Gaussian.linearFunctional b y) ^ (2 : ℕ) +
                      2 * (Gaussian.linearFunctional a y * Gaussian.linearFunctional b y)) =
                  (fun y => ((Gaussian.linearFunctional a y) ^ (2 : ℕ) +
                    (Gaussian.linearFunctional b y) ^ (2 : ℕ)) +
                      2 * (Gaussian.linearFunctional a y * Gaussian.linearFunctional b y)) by
                    funext y; ring]
                exact integral_add (hinta.add hintb) (hintab.const_mul 2)
      _ = (∫ y : Fin m → ℝ, (Gaussian.linearFunctional a y) ^ (2 : ℕ) ∂(gaussianPi m)) +
            (∫ y : Fin m → ℝ, (Gaussian.linearFunctional b y) ^ (2 : ℕ) ∂(gaussianPi m)) +
              2 * ∫ y : Fin m → ℝ,
                Gaussian.linearFunctional a y * Gaussian.linearFunctional b y ∂(gaussianPi m) := by
                rw [integral_add hinta hintb, integral_const_mul]
  rw [hsq (a + b), hsq a, hsq b] at hplus
  have hsum_sq :
      (∑ i : Fin m, (a + b) i ^ (2 : ℕ)) =
        ∑ i : Fin m, a i ^ (2 : ℕ) + ∑ i : Fin m, b i ^ (2 : ℕ) +
          2 * ∑ i : Fin m, a i * b i := by
    rw [show (fun i : Fin m => (a + b) i ^ (2 : ℕ)) =
      (fun i => a i ^ (2 : ℕ) + b i ^ (2 : ℕ) + 2 * (a i * b i)) by
        funext i; simp only [Pi.add_apply]; ring]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_sq] at hplus
  linarith

/-! ## The degree-2 restricted Hermite contraction -/

/-- The Gaussian mean of a degree-2 Hermite tensor entry along the embedding `y ↦ Aᵀ y`:
`E_y[H^{(2)}_I(Aᵀ y)] = (AᵀA)_{I₀I₁} − [I₀ = I₁]`. -/
lemma integral_hermiteTensorEntry_embed_two {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin 2 → Fin n) :
    ∫ y : Fin m → ℝ, hermiteTensorEntry (embed A y) I ∂(gaussianPi m) =
      (∑ r : Fin m, A r (I 0) * A r (I 1)) -
        (if I 0 = I 1 then 1 else 0) := by
  have hcoord (i : Fin n) :
      (fun y : Fin m → ℝ => (embed A y) i) =
        (fun y : Fin m → ℝ => Gaussian.linearFunctional (fun r : Fin m => A r i) y) := by
    funext y
    simp [embed, Gaussian.linearFunctional, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
  have hprod :
      ∫ y : Fin m → ℝ, (embed A y) (I 0) * (embed A y) (I 1) ∂(gaussianPi m) =
        ∑ r : Fin m, A r (I 0) * A r (I 1) := by
    rw [show (fun y : Fin m → ℝ => (embed A y) (I 0) * (embed A y) (I 1)) =
      (fun y => Gaussian.linearFunctional (fun r : Fin m => A r (I 0)) y *
        Gaussian.linearFunctional (fun r : Fin m => A r (I 1)) y) by
          funext y
          rw [congrFun (hcoord (I 0)) y, congrFun (hcoord (I 1)) y]]
    exact integral_mul_linearFunctional_gaussianPi _ _
  have hentry : (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) I) =
      (fun y => (embed A y) (I 0) * (embed A y) (I 1) -
        (if I 0 = I 1 then 1 else 0)) := by
    funext y
    exact hermiteTensorEntry_two (embed A y) I
  rw [hentry]
  rw [show (fun y : Fin m → ℝ =>
      (embed A y) (I 0) * (embed A y) (I 1) -
        (if I 0 = I 1 then 1 else 0)) =
      (fun y => (embed A y) (I 0) * (embed A y) (I 1)) -
        (fun _ => (if I 0 = I 1 then 1 else 0)) by
          funext y; rfl]
  change (∫ y : Fin m → ℝ,
      (embed A y) (I 0) * (embed A y) (I 1) -
        (if I 0 = I 1 then 1 else 0) ∂(gaussianPi m)) = _
  rw [integral_sub]
  · rw [hprod, integral_const]
    simp
  · have hmem_a : MemLp
        (fun y : Fin m → ℝ => Gaussian.linearFunctional (fun r : Fin m => A r (I 0)) y) 2
        (gaussianPi m) :=
      (memLp_two_iff_integrable_sq
        (Gaussian.linearFunctional_measurable (fun r => A r (I 0))).aestronglyMeasurable).2
        (Gaussian.integrable_sq_linearFunctional (fun r => A r (I 0)))
    have hmem_b : MemLp
        (fun y : Fin m → ℝ => Gaussian.linearFunctional (fun r : Fin m => A r (I 1)) y) 2
        (gaussianPi m) :=
      (memLp_two_iff_integrable_sq
        (Gaussian.linearFunctional_measurable (fun r => A r (I 1))).aestronglyMeasurable).2
        (Gaussian.integrable_sq_linearFunctional (fun r => A r (I 1)))
    have hprod_int := hmem_a.integrable_mul hmem_b
    rw [show (fun y : Fin m → ℝ => (embed A y) (I 0) * (embed A y) (I 1)) =
      (fun y => Gaussian.linearFunctional (fun r : Fin m => A r (I 0)) y *
        Gaussian.linearFunctional (fun r : Fin m => A r (I 1)) y) by
          funext y
          rw [congrFun (hcoord (I 0)) y, congrFun (hcoord (I 1)) y]]
    exact hprod_int
  · exact integrable_const _

/-- The constant Hermite coefficient of the restricted degree-2 level of `f`:
`½ ∑_I b₂(f)_I ((AᵀA)_{I₀I₁} − [I₀ = I₁])`. -/
lemma hermiteCoeff_zero_restrictPoly_levelTruncMv_two {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ) :
    Gaussian.hermiteCoeff (n := m) (mvEval (restrictPoly A (levelTruncMv (n := n) 2 f)))
        (0 : Fin m → ℕ) =
      (2 : ℝ)⁻¹ *
        ∑ I : Fin 2 → Fin n, barycenter 2 f I *
          ((∑ r : Fin m, A r (I 0) * A r (I 1)) -
            (if I 0 = I 1 then 1 else 0)) := by
  have hentry_int : ∀ I : Fin 2 → Fin n,
      Integrable (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) I)
        (gaussianPi m) := by
    intro I
    have hcoord (i : Fin n) :
        (fun y : Fin m → ℝ => (embed A y) i) =
          (fun y : Fin m → ℝ => Gaussian.linearFunctional (fun r : Fin m => A r i) y) := by
      funext y
      simp [embed, Gaussian.linearFunctional, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply]
    have hmem_a : MemLp
        (fun y : Fin m → ℝ => Gaussian.linearFunctional (fun r : Fin m => A r (I 0)) y) 2
        (gaussianPi m) :=
      (memLp_two_iff_integrable_sq
        (Gaussian.linearFunctional_measurable (fun r => A r (I 0))).aestronglyMeasurable).2
        (Gaussian.integrable_sq_linearFunctional (fun r => A r (I 0)))
    have hmem_b : MemLp
        (fun y : Fin m → ℝ => Gaussian.linearFunctional (fun r : Fin m => A r (I 1)) y) 2
        (gaussianPi m) :=
      (memLp_two_iff_integrable_sq
        (Gaussian.linearFunctional_measurable (fun r => A r (I 1))).aestronglyMeasurable).2
        (Gaussian.integrable_sq_linearFunctional (fun r => A r (I 1)))
    have hprod : Integrable
        (fun y : Fin m → ℝ => (embed A y) (I 0) * (embed A y) (I 1))
        (gaussianPi m) := by
      rw [show (fun y : Fin m → ℝ => (embed A y) (I 0) * (embed A y) (I 1)) =
        (fun y => Gaussian.linearFunctional (fun r : Fin m => A r (I 0)) y *
          Gaussian.linearFunctional (fun r : Fin m => A r (I 1)) y) by
            funext y
            have h0 := congrFun (hcoord (I 0)) y
            have h1 := congrFun (hcoord (I 1)) y
            rw [h0, h1]]
      exact hmem_a.integrable_mul hmem_b
    rw [show (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) I) =
      (fun y => (embed A y) (I 0) * (embed A y) (I 1) -
        (if I 0 = I 1 then 1 else 0)) by
          funext y; exact hermiteTensorEntry_two (embed A y) I]
    exact Integrable.sub
      (f := fun y : Fin m → ℝ => (embed A y) (I 0) * (embed A y) (I 1))
      (g := fun _ => if I 0 = I 1 then (1 : ℝ) else 0) hprod (integrable_const _)
  have hcoeff_zero :
      Gaussian.hermiteCoeff (n := m) (mvEval (restrictPoly A (levelTruncMv (n := n) 2 f)))
          (0 : Fin m → ℕ) =
        ∫ y : Fin m → ℝ, mvEval (restrictPoly A (levelTruncMv (n := n) 2 f)) y
          ∂(gaussianPi m) := by
    simp [Gaussian.hermiteCoeff, Gaussian.hermiteMulti_zero]
  rw [hcoeff_zero, ← tensorPolyOfBarycenter_eq_levelTruncMv f,
    mvEval_restrictPoly]
  change (∫ y : Fin m → ℝ,
      mvEval (tensorPolyOfBarycenter (barycenter 2 f)) (embed A y)
        ∂(gaussianPi m)) = _
  rw [show (fun y : Fin m → ℝ =>
      mvEval (tensorPolyOfBarycenter (barycenter 2 f)) (embed A y)) =
      (fun y => (2 : ℝ)⁻¹ *
        ∑ I : Fin 2 → Fin n, barycenter 2 f I *
          hermiteTensorEntry (embed A y) I) by
        funext y
        exact mvEval_tensorPolyOfBarycenter (barycenter 2 f) (embed A y)]
  rw [integral_const_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_hermiteTensorEntry_embed_two (A := A)]
  · intro I hI
    exact (hentry_int I).const_mul _

/-! ## The co-isometric hyperplane specialization -/

/-- For a hyperplane restriction (`A` with orthonormal rows, `m + 1 = n`, `A θ = 0` for a unit
vector `θ`), the constant Hermite coefficient of the restricted degree-2 level of `f` is
`−½ ∑_I b₂(f)_I θ_{I₀} θ_{I₁}`. -/
lemma hermiteCoeff_zero_restrictPoly_levelTruncMv_two_of_normal
    {m n : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) :
    Gaussian.hermiteCoeff (n := m)
        (mvEval (restrictPoly A (levelTruncMv (n := n) 2 f))) (0 : Fin m → ℕ)
      = -(2 : ℝ)⁻¹ *
        ∑ I : Fin 2 → Fin n, barycenter 2 f I * (θ (I 0) * θ (I 1)) := by
  rw [hermiteCoeff_zero_restrictPoly_levelTruncMv_two]
  have hmat : A.transpose * A = projPerpMatrix θ :=
    transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ
  have hentry : ∀ I : Fin 2 → Fin n,
      (∑ r : Fin m, A r (I 0) * A r (I 1)) -
          (if I 0 = I 1 then 1 else 0) =
        -(θ (I 0) * θ (I 1)) := by
    intro I
    have hmatI := congrFun (congrFun hmat (I 0)) (I 1)
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at hmatI
    rw [hmatI]
    simp only [projPerpMatrix_apply]
    by_cases hI : I 0 = I 1 <;> simp [hI]
  simp_rw [hentry]
  simp_rw [mul_neg]
  rw [Finset.sum_neg_distrib]
  ring

/-- The squared norm of the level-0 component of a polynomial is the square of its constant
Hermite coefficient. -/
lemma norm_sq_levelProjL2_zero_mvL2_eq_hermiteCoeff_zero
    {m : ℕ} (p : MvPolynomial (Fin m) ℝ) :
    ‖levelProjL2 (n := m) 0 (mvL2 p)‖ ^ 2 =
      (Gaussian.hermiteCoeff (n := m) (mvEval p) (0 : Fin m → ℕ)) ^ 2 := by
  rw [norm_sq_levelProjL2]
  have hset : levelMultiIndexFinset m 0 = {0} := by
    ext α
    simp only [levelMultiIndexFinset, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hz⟩
      funext i
      have hsum : ∑ j : Fin m, α j = 0 := by simpa [Gaussian.multiDegree] using hz
      have hi : α i = 0 := by
        exact Nat.eq_zero_of_le_zero (Finset.single_le_sum
          (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i) |>.trans_eq hsum)
      exact hi
    · intro h
      subst α
      have hz : Gaussian.multiDegree (n := m) (0 : Fin m → ℕ) = 0 := by simp [Gaussian.multiDegree]
      exact ⟨mem_lowDegreeMultiIndexFinset_of_multiDegree_le (n := m) (d := 0) hz.le, hz⟩
  rw [hset]
  simp only [Finset.sum_singleton]
  rw [show mvL2 p = (memLp_mvEval p).toLp (mvEval p) from rfl]
  have hcoeff := hermiteCoeff_eq_inner_hermiteL2_toLp (n := m) (mvEval p)
    (memLp_mvEval p) (0 : Fin m → ℕ)
  rw [← hcoeff]

/-- For a hyperplane restriction, the squared norm of the level-0 component of the restricted
degree-2 level of `f` is `(½ ∑_I b₂(f)_I θ_{I₀} θ_{I₁})²`. -/
lemma norm_sq_levelProjL2_zero_restrictPoly_levelTruncMv_two_of_normal
    {m n : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 0
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 2 f)))‖ ^ 2 =
      (-(2 : ℝ)⁻¹ *
        ∑ I : Fin 2 → Fin n, barycenter 2 f I * (θ (I 0) * θ (I 1))) ^ 2 := by
  rw [norm_sq_levelProjL2_zero_mvL2_eq_hermiteCoeff_zero]
  rw [hermiteCoeff_zero_restrictPoly_levelTruncMv_two_of_normal hmn A hA hθ hAθ f]

end

end UniqueGames.EldanMoshkovitz
