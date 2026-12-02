import UniqueGames.EldanMoshkovitz.Marginal
import Gaussian.Sphere.Uniform

/-!
# The law `σ` of a uniformly random unit vector, in coordinates

`Gaussian.Sphere.Uniform` builds the uniform probability measure on the unit sphere of an
abstract inner product space.  Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean
Unique Games*, §6 writes `𝔼_{θ ∼ σ}` for expectation against it, and the objects of this
component that depend on `θ` (`projPerpMatrix θ`, `marginal θ f`, `measurePreserving_projPerpAdd`)
are stated on `Fin n → ℝ` with the dot product.  This file defines the sphere law in that setting.

## Main declarations

* `UniqueGames.EldanMoshkovitz.normalizePi` — `x ↦ (√⟨x,x⟩)⁻¹ x` on `Fin n → ℝ`
* `UniqueGames.EldanMoshkovitz.sphereLaw n` — the law of a uniformly random unit vector of `ℝⁿ`
* `UniqueGames.EldanMoshkovitz.ae_dotProduct_self_sphereLaw` — `σ`-a.e. `θ ⬝ᵥ θ = 1`, so the
  unit-vector hypothesis of the lemmas in `UniqueGames.EldanMoshkovitz.Marginal` holds
  `σ`-almost surely.  This needs `0 < n`: on `ℝ⁰` the sphere is empty and `sphereLaw 0` is `δ₀`.
* `UniqueGames.EldanMoshkovitz.sphereLaw_map_mulVec` — rotation invariance, `σ ∘ Q⁻¹ = σ` for
  orthogonal `Q`; §6.2's reduction to a single coordinate direction rests on it.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix

noncomputable section

variable {n : ℕ}

/-- Radial normalization on `Fin n → ℝ` for the *Euclidean* (dot-product) norm, with junk value
`0` at the origin. -/
def normalizePi (x : Fin n → ℝ) : Fin n → ℝ := (Real.sqrt (x ⬝ᵥ x))⁻¹ • x

lemma dotProduct_self_nonneg (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

lemma dotProduct_self_pos {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  rcases lt_or_eq_of_le (dotProduct_self_nonneg x) with h | h
  · exact h
  · exfalso
    apply hx
    funext i
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin n)), x i * x i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (x i))).1 h.symm
    have := hzero i (Finset.mem_univ i)
    simpa using mul_self_eq_zero.1 this

/-- Away from the origin, `normalizePi` lands on the unit sphere. -/
lemma dotProduct_self_normalizePi {x : Fin n → ℝ} (hx : x ≠ 0) :
    normalizePi x ⬝ᵥ normalizePi x = 1 := by
  have hpos : 0 < x ⬝ᵥ x := dotProduct_self_pos hx
  have hs : Real.sqrt (x ⬝ᵥ x) ≠ 0 := Real.sqrt_ne_zero'.2 hpos
  have hsq : Real.sqrt (x ⬝ᵥ x) * Real.sqrt (x ⬝ᵥ x) = x ⬝ᵥ x :=
    Real.mul_self_sqrt hpos.le
  have hexp : normalizePi x ⬝ᵥ normalizePi x
      = (Real.sqrt (x ⬝ᵥ x))⁻¹ * (Real.sqrt (x ⬝ᵥ x))⁻¹ * (x ⬝ᵥ x) := by
    simp only [normalizePi, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hexp]
  set s := Real.sqrt (x ⬝ᵥ x) with hsdef
  rw [← hsq]
  field_simp

lemma measurable_dotProduct_self :
    Measurable (fun x : Fin n → ℝ => x ⬝ᵥ x) := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).mul (measurable_pi_apply i))

lemma measurable_normalizePi : Measurable (normalizePi : (Fin n → ℝ) → Fin n → ℝ) := by
  have h1 : Measurable (fun x : Fin n → ℝ => (Real.sqrt (x ⬝ᵥ x))⁻¹) :=
    (Real.continuous_sqrt.measurable.comp measurable_dotProduct_self).inv
  exact h1.smul (measurable_id : Measurable (fun x : Fin n → ℝ => x))

/-- The law `σ` of a uniformly random unit vector of `ℝⁿ`: the pushforward of the standard
Gaussian under `normalizePi`. -/
def sphereLaw (n : ℕ) : Measure (Fin n → ℝ) := (gaussianPi n).map normalizePi

instance isProbabilityMeasure_sphereLaw : IsProbabilityMeasure (sphereLaw n) := by
  dsimp [sphereLaw]
  infer_instance

/-! ## Identification with the abstract sphere measure -/

lemma norm_toLp_eq_sqrt_dotProduct (x : Fin n → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ = Real.sqrt (x ⬝ᵥ x) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by simp [pow_two])

lemma toLp_symm_normalizeVec_toLp (x : Fin n → ℝ) :
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
        (Gaussian.normalizeVec ((MeasurableEquiv.toLp 2 (Fin n → ℝ)) x))
      = normalizePi x := by
  simp [Gaussian.normalizeVec, normalizePi, norm_toLp_eq_sqrt_dotProduct]

/-- `sphereLaw n` is `Gaussian.sphereUniform` on `EuclideanSpace ℝ (Fin n)`, transported along
the canonical measurable identification with `Fin n → ℝ`, so the results of
`Gaussian.Sphere.Uniform` apply to it. -/
theorem sphereLaw_eq_map_sphereUniform (n : ℕ) :
    sphereLaw n = (Gaussian.sphereUniform (EuclideanSpace ℝ (Fin n))).map
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm := by
  have htoLp := Invariance.Mossel.measurePreserving_toLp_gaussianPi n
  rw [Gaussian.sphereUniform, ← htoLp.map_eq,
    Measure.map_map Gaussian.measurable_normalizeVec
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable,
    Measure.map_map (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable
      (Gaussian.measurable_normalizeVec.comp
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable),
    sphereLaw]
  congr 1
  funext x
  exact (toLp_symm_normalizeVec_toLp x).symm

/-! ## The origin is null -/

/-- The origin is `γⁿ`-null for `n ≥ 1`. -/
theorem gaussianPi_singleton_zero (hn : 0 < n) : gaussianPi n {(0 : Fin n → ℝ)} = 0 := by
  have hset : ({0} : Set (Fin n → ℝ)) = Set.univ.pi (fun _ : Fin n => ({0} : Set ℝ)) := by
    ext x
    simp [Set.mem_pi, funext_iff]
  have hone : (gaussianReal 0 1) ({0} : Set ℝ) = 0 := by
    refine gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero ?_
    simp
  rw [hset]
  show Measure.pi (fun _ : Fin n => gaussianReal 0 1) _ = 0
  rw [Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) ?_
  exact hone

theorem ae_ne_zero_gaussianPi (hn : 0 < n) : ∀ᵐ x ∂(gaussianPi n), x ≠ 0 := by
  rw [MeasureTheory.ae_iff]
  simpa using gaussianPi_singleton_zero hn

/-- For `0 < n`, `σ`-almost every `θ` is a unit vector.  This is the hypothesis `θ ⬝ᵥ θ = 1`
taken by the lemmas of `UniqueGames.EldanMoshkovitz.Marginal`. -/
theorem ae_dotProduct_self_sphereLaw (hn : 0 < n) :
    ∀ᵐ θ ∂(sphereLaw n), θ ⬝ᵥ θ = 1 := by
  rw [sphereLaw, ae_map_iff measurable_normalizePi.aemeasurable]
  · filter_upwards [ae_ne_zero_gaussianPi hn] with x hx
    exact dotProduct_self_normalizePi hx
  · exact measurableSet_eq_fun (by fun_prop) measurable_const

/-- The degenerate case `n = 0`: the unit sphere of `ℝ⁰` is empty and the law is `δ₀`.  This is
why `ae_dotProduct_self_sphereLaw` assumes `0 < n`. -/
theorem sphereLaw_zero : sphereLaw 0 = Measure.dirac 0 := by
  have h : (normalizePi : (Fin 0 → ℝ) → Fin 0 → ℝ) = fun _ => 0 := by
    funext x
    funext i
    exact absurd i.2 (by omega)
  rw [sphereLaw, h, Measure.map_const]
  simp

/-! ## Rotation invariance -/

/-- A square co-isometry preserves the dot product. -/
lemma dotProduct_mulVec_self {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsCoIsometry Q)
    (x : Fin n → ℝ) : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ x := by
  have hQ' : Q.transpose * Q = 1 := mul_eq_one_comm.1 hQ
  have hvm : (Q *ᵥ x) ᵥ* Q = Q.transpose *ᵥ (Q *ᵥ x) := by
    simpa using Matrix.vecMul_transpose Q.transpose (Q *ᵥ x)
  calc (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)
      = ((Q *ᵥ x) ᵥ* Q) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
    _ = ((Q.transpose * Q) *ᵥ x) ⬝ᵥ x := by rw [hvm, Matrix.mulVec_mulVec]
    _ = x ⬝ᵥ x := by rw [hQ', Matrix.one_mulVec]

lemma normalizePi_mulVec {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsCoIsometry Q) (x : Fin n → ℝ) :
    normalizePi (Q *ᵥ x) = Q *ᵥ normalizePi x := by
  simp only [normalizePi, dotProduct_mulVec_self hQ, Matrix.mulVec_smul]

/-- **Rotation invariance of `σ`.**  For an orthogonal `Q`, `θ ↦ Q θ` preserves the law of a
uniformly random unit vector.  The paper's §6.2 reduction to a function of one coordinate
uses it. -/
theorem sphereLaw_map_mulVec {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsCoIsometry Q) :
    (sphereLaw n).map (fun θ => Q *ᵥ θ) = sphereLaw n := by
  have hQmeas : Measurable (fun θ : Fin n → ℝ => Q *ᵥ θ) := by
    refine Measurable.of_eval (fun i => ?_)
    simpa [Matrix.mulVec, dotProduct] using
      (Finset.measurable_sum (Finset.univ : Finset (Fin n))
        (fun j _ => Measurable.const_mul
          (measurable_pi_apply j : Measurable (fun c : Fin n → ℝ => c j)) (Q i j)))
  have hmp : MeasurePreserving (fun x : Fin n → ℝ => Q *ᵥ x) (gaussianPi n) (gaussianPi n) :=
    measurePreserving_mulVec hQ
  rw [sphereLaw, Measure.map_map hQmeas measurable_normalizePi]
  have hcomp : (fun θ : Fin n → ℝ => Q *ᵥ θ) ∘ (normalizePi : (Fin n → ℝ) → Fin n → ℝ)
      = (normalizePi : (Fin n → ℝ) → Fin n → ℝ) ∘ (fun x : Fin n → ℝ => Q *ᵥ x) := by
    funext x
    exact (normalizePi_mulVec hQ x).symm
  rw [hcomp, ← Measure.map_map measurable_normalizePi hQmeas, hmp.map_eq]

end

end UniqueGames.EldanMoshkovitz
