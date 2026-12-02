import UniqueGames.EldanMoshkovitz.Frame.Law
import UniqueGames.EldanMoshkovitz.Sphere.Moments
import UniqueGames.EldanMoshkovitz.HyperplaneNormal
import UniqueGames.EldanMoshkovitz.BarycenterVariance

/-!
# Random frames and random unit normals: the law of the spanned hyperplane

Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games* (ECCC TR20-093), §6,
integrates over a uniformly random unit normal `θ ∼ σ` (`UniqueGames.EldanMoshkovitz.sphereLaw`).
`UniqueGames.EldanMoshkovitz.ConcentrationFinal` instead presents a random hyperplane by a random
orthonormal frame `A : Matrix (Fin m) (Fin n) ℝ`, `m + 1 = n`, whose law `ν` is only assumed to
satisfy `IsUniformFrameLaw` (a.e. a co-isometry, and invariant under `A ↦ A Q` for orthogonal
`Q`). This file proves the measure-theoretic part of the correspondence between the two; the
geometric part is `transpose_mul_self_eq_projPerpMatrix : Aᵀ A = P_{θ^⊥}` in
`UniqueGames.EldanMoshkovitz.HyperplaneNormal`.

## Why the statement is phrased with `Aᵀ A` and not with `θ`

A frame `A` determines its unit normal only up to sign, and there is no continuous, let alone
equivariant, choice of sign. So "the unit normal of a `ν`-random frame is `σ`-distributed" is not
true for an arbitrary measurable selection of the normal: a selection that is not equivariant can
bias the result. The sign-free statement is true, and is all that §6 uses: the orthogonal
projection onto the hyperplane, `A ↦ Aᵀ A`, has under `ν` exactly the law that `θ ↦ P_{θ^⊥}` has
under `σ` (`map_transpose_mul_self_eq`). Everything §6 integrates depends on `θ` only through
`P_{θ^⊥}` (the measure `γ_θ` is defined as a pushforward along `P_{θ^⊥}`).

## The proof: uniqueness of the invariant measure, by averaging

Neither `ν` nor `σ` is given by a formula, so the two laws are compared by the standard averaging
argument, which needs no uniqueness theorem for Haar measure on a homogeneous space:

* `haarSphereAvg n G θ := ∫⁻ Q ∈ O(n), G (Qᵀ θ) d(Haar)` is constant on the unit sphere
  (`haarSphereAvg_congr`): any two unit vectors differ by an orthogonal `R`, and absorbing `R`
  into `Q` is left translation on `O(n)`, under which Haar measure is invariant;
* `∫⁻ θ, G θ dσ = haarSphereAvg n G θ₀` (`lintegral_sphereLaw_eq_haarSphereAvg`): insert an
  average over `Q`, which is possible because `σ` is rotation invariant and Haar measure is a
  probability measure, then swap the two integrals by Tonelli;
* `∫⁻ A, F (Aᵀ A) dν = haarSphereAvg n (F ∘ projPerpMatrix) θ₀`
  (`lintegral_transpose_mul_self_eq_haarSphereAvg`): the same insertion, now using the right
  invariance of `ν`, followed by `(A Q)ᵀ (A Q) = Qᵀ (Aᵀ A) Q` and `Qᵀ P_{θ^⊥} Q = P_{(Qᵀθ)^⊥}`.

The two right-hand sides are equal, which is the theorem.

## Main declarations

* `UniqueGames.EldanMoshkovitz.transpose_mul_projPerpMatrix_mul`: `Qᵀ P_{θ^⊥} Q = P_{(Qᵀθ)^⊥}`
* `UniqueGames.EldanMoshkovitz.haarSphereAvg`, `UniqueGames.EldanMoshkovitz.haarSphereAvg_congr`
* `UniqueGames.EldanMoshkovitz.lintegral_sphereLaw_eq_haarSphereAvg`
* `UniqueGames.EldanMoshkovitz.lintegral_transpose_mul_self_eq_haarSphereAvg`
* `UniqueGames.EldanMoshkovitz.lintegral_comp_transpose_mul_self`: the correspondence, in `∫⁻` form
* `UniqueGames.EldanMoshkovitz.map_transpose_mul_self_eq`: the correspondence, as an equality of
  measures
* `UniqueGames.EldanMoshkovitz.hsNormSqDefectOfProj`: the integrand of `Q_k` as a function of the
  projection matrix (`hsNormSqDefectOfProj_projPerpMatrix` is `rfl`), and
  `UniqueGames.EldanMoshkovitz.lintegral_hsNormSqDefectOfProj_frame`, which is `Q_k(f)` as an
  integral over frames
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix

noncomputable section

variable {m n : ℕ}

/-! ## Measurability of matrix operations -/

/-- A map into a matrix space is measurable as soon as all its entries are. -/
lemma measurable_matrix {α : Type*} [MeasurableSpace α] {a b : ℕ}
    {f : α → Matrix (Fin a) (Fin b) ℝ} (h : ∀ i j, Measurable fun x => f x i j) :
    Measurable f :=
  Measurable.of_eval fun i => Measurable.of_eval fun j => h i j

/-- Each entry of a matrix is a measurable function of the matrix. -/
lemma measurable_matrix_entry {a b : ℕ} (i : Fin a) (j : Fin b) :
    Measurable fun M : Matrix (Fin a) (Fin b) ℝ => M i j :=
  (measurable_pi_apply i).eval

/-- Matrix multiplication is jointly measurable. -/
lemma measurable_matrix_mul {a b c : ℕ} :
    Measurable fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ => p.1 * p.2 := by
  refine measurable_matrix fun i j => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ =>
    ((measurable_matrix_entry i k).comp measurable_fst).mul
      ((measurable_matrix_entry k j).comp measurable_snd)

/-- `A ↦ Aᵀ A` (for a co-isometry, the orthogonal projection onto the row space) is measurable. -/
lemma measurable_transpose_mul_self :
    Measurable fun A : Matrix (Fin m) (Fin n) ℝ => A.transpose * A := by
  refine measurable_matrix fun i j => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.measurable_sum _ fun k _ =>
    (measurable_matrix_entry k i).mul (measurable_matrix_entry k j)

/-- Right multiplication by a fixed matrix is measurable. -/
lemma measurable_mul_const_right {a b c : ℕ} (R : Matrix (Fin b) (Fin c) ℝ) :
    Measurable fun A : Matrix (Fin a) (Fin b) ℝ => A * R := by
  refine measurable_matrix fun i j => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => (measurable_matrix_entry i k).mul_const _

/-- `θ ↦ P_{θ^⊥}` is measurable. -/
lemma measurable_projPerpMatrix :
    Measurable fun θ : Fin n → ℝ => projPerpMatrix θ := by
  refine measurable_matrix fun i j => ?_
  simp only [projPerpMatrix_apply]
  exact measurable_const.sub ((measurable_pi_apply i).mul (measurable_pi_apply j))

/-- `(M, θ) ↦ Mᵀ θ` is jointly measurable. -/
lemma measurable_transpose_mulVec :
    Measurable fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) => p.1.transpose *ᵥ p.2 := by
  refine Measurable.of_eval fun i => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact Finset.measurable_sum _ fun k _ =>
    ((measurable_matrix_entry k i).comp measurable_fst).mul
      ((measurable_pi_apply k).comp measurable_snd)

/-- The coercion `O(n) → Matrix` is measurable. -/
lemma measurable_orthogonalGroup_coe :
    Measurable fun Q : Matrix.orthogonalGroup (Fin n) ℝ => (Q : Matrix (Fin n) (Fin n) ℝ) :=
  measurable_subtype_coe

/-! ## Orthogonal conjugation of `P_{θ^⊥}` -/

/-- The transpose of a square co-isometry is a co-isometry. -/
lemma isCoIsometry_transpose {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsCoIsometry Q) :
    IsCoIsometry Q.transpose := by
  have h : Q.transpose * Q.transpose.transpose = Q.transpose * Q := by
    rw [Matrix.transpose_transpose]
  rw [IsCoIsometry, h]
  exact mul_eq_one_comm.1 hQ

/-- **`Qᵀ P_{θ^⊥} Q = P_{(Qᵀθ)^⊥}`.** Conjugating the projection onto `θ^⊥` by an orthogonal
matrix gives the projection onto the perpendicular of the rotated normal. The matrix `P_{θ^⊥}`
transforms equivariantly even though the normal of a hyperplane is only defined up to sign. -/
theorem transpose_mul_projPerpMatrix_mul {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsCoIsometry Q)
    (θ : Fin n → ℝ) :
    Q.transpose * projPerpMatrix θ * Q = projPerpMatrix (Q.transpose *ᵥ θ) := by
  have hQ' : Q.transpose * Q = 1 := mul_eq_one_comm.1 hQ
  have hvm : θ ᵥ* Q = Q.transpose *ᵥ θ := by
    simpa using Matrix.vecMul_transpose Q.transpose θ
  have hmulVec : ∀ x : Fin n → ℝ,
      (Q.transpose * projPerpMatrix θ * Q) *ᵥ x = projPerpMatrix (Q.transpose *ᵥ θ) *ᵥ x := by
    intro x
    have hQQ : Q.transpose *ᵥ (Q *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, hQ', Matrix.one_mulVec]
    have hdot : θ ⬝ᵥ (Q *ᵥ x) = (Q.transpose *ᵥ θ) ⬝ᵥ x := by
      rw [Matrix.dotProduct_mulVec, hvm]
    calc (Q.transpose * projPerpMatrix θ * Q) *ᵥ x
        = Q.transpose *ᵥ (projPerpMatrix θ *ᵥ (Q *ᵥ x)) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = Q.transpose *ᵥ ((Q *ᵥ x) - (θ ⬝ᵥ (Q *ᵥ x)) • θ) := by
          rw [projPerpMatrix_mulVec]
      _ = x - ((Q.transpose *ᵥ θ) ⬝ᵥ x) • (Q.transpose *ᵥ θ) := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hQQ, hdot]
      _ = projPerpMatrix (Q.transpose *ᵥ θ) *ᵥ x := (projPerpMatrix_mulVec _ x).symm
  ext i j
  have h := hmulVec (Pi.single j (1 : ℝ))
  rw [mulVec_single_one, mulVec_single_one] at h
  exact congrFun h i

/-! ## The Haar average over the orthogonal group -/

/-- The average of `G` over the `O(n)`-orbit of `θ`, written with the transpose so that
absorbing a rotation of `θ` becomes **left** translation on `O(n)`. -/
def haarSphereAvg (n : ℕ) (G : (Fin n → ℝ) → ℝ≥0∞) (θ : Fin n → ℝ) : ℝ≥0∞ :=
  ∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
    G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ θ) ∂(Matrix.orthogonalHaar n)

lemma measurable_haarSphereAvg_integrand {G : (Fin n → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun p : Matrix.orthogonalGroup (Fin n) ℝ × (Fin n → ℝ) =>
      G ((p.1 : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ p.2) :=
  hG.comp (measurable_transpose_mulVec.comp
    ((measurable_orthogonalGroup_coe.comp measurable_fst).prodMk measurable_snd))

lemma measurable_haarSphereAvg_slice {G : (Fin n → ℝ) → ℝ≥0∞} (hG : Measurable G)
    (θ : Fin n → ℝ) :
    Measurable fun Q : Matrix.orthogonalGroup (Fin n) ℝ =>
      G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ θ) :=
  (measurable_haarSphereAvg_integrand hG).comp (measurable_id.prodMk measurable_const)

/-- **The Haar average is constant on the unit sphere.**  Any two unit vectors differ by an
orthogonal matrix, and absorbing it is left translation on `O(n)`. -/
theorem haarSphereAvg_congr {G : (Fin n → ℝ) → ℝ≥0∞} (hG : Measurable G)
    {θ θ' : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hθ' : θ' ⬝ᵥ θ' = 1) :
    haarSphereAvg n G θ = haarSphereAvg n G θ' := by
  obtain ⟨R, hR, hRθ⟩ := exists_rotation_map hθ hθ'
  have hRT : R.transpose * R.transpose.transpose = 1 := isCoIsometry_transpose hR
  set S : Matrix.orthogonalGroup (Fin n) ℝ :=
    ⟨R.transpose, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).2 hRT⟩ with hS
  have hleft := Matrix.orthogonalHaar_map_mul_left n S
  have hmeas := measurable_haarSphereAvg_slice hG θ'
  have hmul : Measurable fun Q : Matrix.orthogonalGroup (Fin n) ℝ => S * Q :=
    measurable_const_mul S
  symm
  calc haarSphereAvg n G θ'
      = ∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ θ')
            ∂((Matrix.orthogonalHaar n).map fun Q => S * Q) := by rw [hleft]; rfl
    _ = ∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          G (((S * Q : Matrix.orthogonalGroup (Fin n) ℝ) :
              Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ θ') ∂(Matrix.orthogonalHaar n) :=
        lintegral_map hmeas hmul
    _ = haarSphereAvg n G θ := by
        refine lintegral_congr fun Q => ?_
        congr 1
        have hcoe : ((S * Q : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
            = R.transpose * (Q : Matrix (Fin n) (Fin n) ℝ) := by
          rw [Submonoid.coe_mul, hS]
        rw [hcoe, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec, hRθ]

/-! ## The `σ`-side: inserting the average -/

/-- **`∫⁻ G dσ` is the Haar average at any unit vector.**  Rotation invariance of `σ` lets an
average over `O(n)` be inserted; Tonelli swaps the order; the inner average is constant. -/
theorem lintegral_sphereLaw_eq_haarSphereAvg (hn : 0 < n) {G : (Fin n → ℝ) → ℝ≥0∞}
    (hG : Measurable G) {θ₀ : Fin n → ℝ} (hθ₀ : θ₀ ⬝ᵥ θ₀ = 1) :
    ∫⁻ θ, G θ ∂(sphereLaw n) = haarSphereAvg n G θ₀ := by
  have : IsProbabilityMeasure (sphereLaw n) := isProbabilityMeasure_sphereLaw
  -- For each fixed `Q`, rotating by `Qᵀ` does not change the `σ`-integral.
  have hstep1 : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
      ∫⁻ θ, G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ θ) ∂(sphereLaw n)
        = ∫⁻ θ, G θ ∂(sphereLaw n) := by
    intro Q
    have hQ : IsCoIsometry (Q : Matrix (Fin n) (Fin n) ℝ) :=
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 Q.2
    have hQT : IsCoIsometry (Q : Matrix (Fin n) (Fin n) ℝ).transpose := isCoIsometry_transpose hQ
    have hmap := sphereLaw_map_mulVec hQT
    have hmeasQ : Measurable fun θ : Fin n → ℝ =>
        (Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ θ :=
      measurable_transpose_mulVec.comp (measurable_const.prodMk measurable_id)
    conv_rhs => rw [← hmap]
    rw [lintegral_map hG hmeasQ]
  -- Insert the average over `O(n)` and swap the integrals.
  have hprod : ∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
        ∫⁻ θ, G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ θ) ∂(sphereLaw n)
          ∂(Matrix.orthogonalHaar n)
      = ∫⁻ θ, haarSphereAvg n G θ ∂(sphereLaw n) :=
    lintegral_lintegral_swap (measurable_haarSphereAvg_integrand hG).aemeasurable
  have hleft : ∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
        ∫⁻ θ, G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ θ) ∂(sphereLaw n)
          ∂(Matrix.orthogonalHaar n)
      = ∫⁻ θ, G θ ∂(sphereLaw n) := by
    simp only [hstep1]
    simp
  -- The inner average is constant on the unit sphere, which carries `σ`.
  have hconst : ∫⁻ θ, haarSphereAvg n G θ ∂(sphereLaw n) = haarSphereAvg n G θ₀ := by
    have hae : ∀ᵐ θ ∂(sphereLaw n), haarSphereAvg n G θ = haarSphereAvg n G θ₀ := by
      filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
      exact haarSphereAvg_congr hG hθ hθ₀
    rw [lintegral_congr_ae hae]
    simp
  rw [← hleft, hprod, hconst]

/-! ## The `ν`-side: the same insertion, using right invariance -/

/-- **`∫⁻ F (Aᵀ A) dν` is the same Haar average.**  Right invariance of `ν` lets the average over
`O(n)` be inserted; `(A Q)ᵀ (A Q) = Qᵀ (Aᵀ A) Q` and `Aᵀ A = P_{θ^⊥}` turn the inner integral into
`haarSphereAvg` at the normal of `A`, which is constant. -/
theorem lintegral_transpose_mul_self_eq_haarSphereAvg (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞} (hF : Measurable F)
    {θ₀ : Fin n → ℝ} (hθ₀ : θ₀ ⬝ᵥ θ₀ = 1) :
    ∫⁻ A, F (A.transpose * A) ∂ν
      = haarSphereAvg n (fun θ => F (projPerpMatrix θ)) θ₀ := by
  have := hν.isProbabilityMeasure
  set G : (Fin n → ℝ) → ℝ≥0∞ := fun θ => F (projPerpMatrix θ) with hG
  have hGmeas : Measurable G := hF.comp measurable_projPerpMatrix
  have hFA : Measurable fun A : Matrix (Fin m) (Fin n) ℝ => F (A.transpose * A) :=
    hF.comp measurable_transpose_mul_self
  -- For each fixed `Q`, right translation does not change the `ν`-integral.
  have hstep1 : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
      ∫⁻ A, F ((A * (Q : Matrix (Fin n) (Fin n) ℝ)).transpose
          * (A * (Q : Matrix (Fin n) (Fin n) ℝ))) ∂ν
        = ∫⁻ A, F (A.transpose * A) ∂ν := by
    intro Q
    have hQ : (Q : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ).transpose = 1 :=
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 Q.2
    have hmap := hν.rightInvariant (Q : Matrix (Fin n) (Fin n) ℝ) hQ
    conv_rhs => rw [← hmap]
    rw [lintegral_map hFA (measurable_mul_const_right _)]
  -- Insert the average over `O(n)` and swap the integrals.
  have hjoint : Measurable fun p : Matrix (Fin m) (Fin n) ℝ ×
      Matrix.orthogonalGroup (Fin n) ℝ =>
      F ((p.1 * (p.2 : Matrix (Fin n) (Fin n) ℝ)).transpose
        * (p.1 * (p.2 : Matrix (Fin n) (Fin n) ℝ))) := by
    have hmul : Measurable fun p : Matrix (Fin m) (Fin n) ℝ ×
        Matrix.orthogonalGroup (Fin n) ℝ => p.1 * (p.2 : Matrix (Fin n) (Fin n) ℝ) :=
      measurable_matrix_mul.comp
        (measurable_fst.prodMk (measurable_orthogonalGroup_coe.comp measurable_snd))
    exact hF.comp (measurable_transpose_mul_self.comp hmul)
  have hswap : ∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
        ∫⁻ A, F ((A * (Q : Matrix (Fin n) (Fin n) ℝ)).transpose
            * (A * (Q : Matrix (Fin n) (Fin n) ℝ))) ∂ν ∂(Matrix.orthogonalHaar n)
      = ∫⁻ A, ∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          F ((A * (Q : Matrix (Fin n) (Fin n) ℝ)).transpose
            * (A * (Q : Matrix (Fin n) (Fin n) ℝ))) ∂(Matrix.orthogonalHaar n) ∂ν :=
    lintegral_lintegral_swap (μ := Matrix.orthogonalHaar n) (ν := ν)
      (f := fun Q A => F ((A * (Q : Matrix (Fin n) (Fin n) ℝ)).transpose
        * (A * (Q : Matrix (Fin n) (Fin n) ℝ))))
      (hjoint.comp (measurable_snd.prodMk measurable_fst)).aemeasurable
  have hleft : ∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
        ∫⁻ A, F ((A * (Q : Matrix (Fin n) (Fin n) ℝ)).transpose
            * (A * (Q : Matrix (Fin n) (Fin n) ℝ))) ∂ν ∂(Matrix.orthogonalHaar n)
      = ∫⁻ A, F (A.transpose * A) ∂ν := by
    simp only [hstep1]
    simp
  -- For `ν`-a.e. `A` the inner average is `haarSphereAvg` at the normal of `A`.
  have hae : ∀ᵐ A ∂ν, (∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
      F ((A * (Q : Matrix (Fin n) (Fin n) ℝ)).transpose
        * (A * (Q : Matrix (Fin n) (Fin n) ℝ))) ∂(Matrix.orthogonalHaar n))
      = haarSphereAvg n G θ₀ := by
    filter_upwards [hν.coisometry] with A hA
    obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
    have hP : A.transpose * A = projPerpMatrix θ :=
      transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ
    have hinner : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
        F ((A * (Q : Matrix (Fin n) (Fin n) ℝ)).transpose
          * (A * (Q : Matrix (Fin n) (Fin n) ℝ)))
          = G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ θ) := by
      intro Q
      have hQ : IsCoIsometry (Q : Matrix (Fin n) (Fin n) ℝ) :=
        (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 Q.2
      have hexp : (A * (Q : Matrix (Fin n) (Fin n) ℝ)).transpose
            * (A * (Q : Matrix (Fin n) (Fin n) ℝ))
          = (Q : Matrix (Fin n) (Fin n) ℝ).transpose * projPerpMatrix θ
            * (Q : Matrix (Fin n) (Fin n) ℝ) := by
        rw [Matrix.transpose_mul, ← hP]
        simp [Matrix.mul_assoc]
      rw [hexp, transpose_mul_projPerpMatrix_mul hQ]
    simp only [hinner]
    exact haarSphereAvg_congr hGmeas hθ hθ₀
  rw [← hleft, hswap, lintegral_congr_ae hae]
  simp

/-! ## Frames and unit normals have the same projection law -/

/-- **Frames and unit normals give the same projection law.** For a uniformly random orthonormal
`(n−1)`-frame `A` (`m + 1 = n`) and measurable `F ≥ 0`, `∫⁻ F (Aᵀ A) dν = ∫⁻ F (P_{θ^⊥}) dσ`: the
projection `Aᵀ A` onto the hyperplane `A` spans has the law that `P_{θ^⊥}` has for a uniformly
random unit vector `θ`. -/
theorem lintegral_comp_transpose_mul_self (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ A, F (A.transpose * A) ∂ν = ∫⁻ θ, F (projPerpMatrix θ) ∂(sphereLaw n) := by
  have hn : 0 < n := by omega
  set i0 : Fin n := ⟨0, hn⟩ with hi0
  set θ₀ : Fin n → ℝ := Pi.single i0 (1 : ℝ) with hθ₀def
  have hθ₀ : θ₀ ⬝ᵥ θ₀ = 1 := by
    simp [hθ₀def, dotProduct, Pi.single_apply, Finset.sum_ite_eq']
  rw [lintegral_transpose_mul_self_eq_haarSphereAvg hmn ν hν hF hθ₀,
    lintegral_sphereLaw_eq_haarSphereAvg hn (G := fun θ => F (projPerpMatrix θ))
      (hF.comp measurable_projPerpMatrix) hθ₀]

/-- `∫⁻ 1_s ∘ g dμ = μ (g ⁻¹' s)`. -/
lemma lintegral_indicator_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {g : α → β} (hg : Measurable g) {s : Set β} (hs : MeasurableSet s) :
    ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (g x) ∂μ = μ (g ⁻¹' s) := by
  have hrw : (fun x => s.indicator (fun _ => (1 : ℝ≥0∞)) (g x))
      = (g ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext x
    rfl
  rw [hrw, lintegral_indicator (hg hs)]
  simp

/-- `lintegral_comp_transpose_mul_self` as an equality of measures: the law of `A ↦ Aᵀ A` under `ν`
is the law of `θ ↦ P_{θ^⊥}` under `σ`. -/
theorem map_transpose_mul_self_eq (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν) :
    ν.map (fun A => A.transpose * A) = (sphereLaw n).map projPerpMatrix := by
  ext s hs
  rw [Measure.map_apply measurable_transpose_mul_self hs,
    Measure.map_apply measurable_projPerpMatrix hs]
  have h := lintegral_comp_transpose_mul_self hmn ν hν
    (F := s.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hs)
  rwa [lintegral_indicator_comp ν measurable_transpose_mul_self hs,
    lintegral_indicator_comp (sphereLaw n) measurable_projPerpMatrix hs] at h

/-! ## The integrand of `Q_k(f)`, as a function of the projection

`hsNormSqDefect k f θ` (`UniqueGames.EldanMoshkovitz.hsNormSqDefect`) depends on the normal `θ`
only through `projPerpMatrix θ`: it uses `applyTensor (projPerpMatrix θ)` twice, and
`gaussianHyperplane θ`, which is defined as the pushforward of `γⁿ` along `P_{θ^⊥}`. So it is a
function of the projection matrix, and rewriting it as such is definitional. In that form the
correspondence above applies to it. -/

/-- The integrand `‖P_{θ^⊥}(b_k(f;θ) − b_k(f))‖²_HS` of `Q_k`, written as a function of the
projection matrix `Pm` rather than of the normal; `hsNormSqDefectOfProj_projPerpMatrix` shows
that at `Pm = projPerpMatrix θ` it is `hsNormSqDefect k f θ`, by `rfl`. -/
def hsNormSqDefectOfProj (k : ℕ) (f : (Fin n → ℝ) → ℝ) (Pm : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ I : Fin k → Fin n,
    (applyTensor Pm
        (fun I => ∫ x, f x * hermiteTensorEntry x I ∂((gaussianPi n).map (fun y => Pm *ᵥ y))) I
      - applyTensor Pm (barycenter k f) I) ^ 2

@[simp] lemma hsNormSqDefectOfProj_projPerpMatrix (k : ℕ) (f : (Fin n → ℝ) → ℝ)
    (θ : Fin n → ℝ) :
    hsNormSqDefectOfProj k f (projPerpMatrix θ) = hsNormSqDefect k f θ := rfl

/-- **`Q_k(f)` as an integral over frames.** For a uniform frame law `ν` with `m + 1 = n`,
`∫⁻ hsNormSqDefectOfProj k f (Aᵀ A) dν = ∫⁻ hsNormSqDefect k f θ dσ`: the second moment of the
level-`k` barycenter defect may equivalently be taken over a random orthonormal `(n−1)`-frame `A`,
evaluating at the projection `Aᵀ A` onto the hyperplane `A` spans. This is the form used for the
frame-law statement of Theorem 6.1.

The hypothesis `hmeas` is the measurability of the integrand in the projection matrix. -/
theorem lintegral_hsNormSqDefectOfProj_frame (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (k : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hmeas : Measurable fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      ENNReal.ofReal (hsNormSqDefectOfProj k f Pm)) :
    ∫⁻ A, ENNReal.ofReal (hsNormSqDefectOfProj k f (A.transpose * A)) ∂ν
      = ∫⁻ θ, ENNReal.ofReal (hsNormSqDefect k f θ) ∂(sphereLaw n) := by
  simpa using lintegral_comp_transpose_mul_self hmn ν hν hmeas

end

end UniqueGames.EldanMoshkovitz
