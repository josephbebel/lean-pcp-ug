import UniqueGames.EldanMoshkovitz.FixedDegree.Three

/-!
# Lower-level leakage of the degree-two restriction defect

The case of source degree `k = 2` of the lower-leakage estimate in the proof of Theorem 6.1 of
Eldan–Moshkovitz (ECCC TR20-093).  For a hyperplane with unit normal `θ`, the restriction of
`f^{=2}` is an even polynomial, so its level-one coefficient vanishes and the only lower level
is the constant level.  The constant coefficient is `-(1/2) ∑_I b₂(f)_I θ_{I₀} θ_{I₁}`, a
quadratic form in `θ` with the degree-two barycenter as matrix.  Its sphere average is computed
with the fourth moments of the uniform sphere law; for `0`-homogeneous `f` the trace of the
barycenter matrix vanishes, which removes the trace term.

The main result, `lintegral_lower_level_two_frame_le`, bounds the expected lower-level mass of
`levelDefect 2 f A` by `‖f‖² / (n (n + 2))`.
-/

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian.Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-- The index `(i, j) : Fin 2 → Fin n`. -/
def pairIndexTwo {n : ℕ} (i j : Fin n) : Fin 2 → Fin n :=
  Fin.cases i (fun _ : Fin 1 => j)

lemma pairIndexTwo_apply_zero {n : ℕ} (i j : Fin n) : pairIndexTwo i j 0 = i := by
  simp [pairIndexTwo]

lemma pairIndexTwo_apply_one {n : ℕ} (i j : Fin n) : pairIndexTwo i j 1 = j := by
  dsimp [pairIndexTwo]
  rw [show (1 : Fin 2) = (0 : Fin 1).succ by rfl, Fin.cases_succ]

lemma pairIndexTwo_bijective {n : ℕ} :
    Function.Bijective (fun p : Fin n × Fin n => pairIndexTwo p.1 p.2) := by
  constructor
  · intro p q h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [pairIndexTwo_apply_zero, pairIndexTwo_apply_one] at h0 h1
    exact Prod.ext h0 h1
  · intro I
    refine ⟨(I 0, I 1), ?_⟩
    funext r
    fin_cases r
    · simp [pairIndexTwo]
    · dsimp [pairIndexTwo]
      rw [show (1 : Fin 2) = (0 : Fin 1).succ by rfl, Fin.cases_succ]

lemma mvEval_restrictPoly_levelTruncMv_two_even {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ)
    (x : Fin m → ℝ) :
    mvEval (restrictPoly A (levelTruncMv (n := n) 2 f)) (-x) =
      mvEval (restrictPoly A (levelTruncMv (n := n) 2 f)) x := by
  rw [mvEval_restrictPoly]
  change mvEval (levelTruncMv (n := n) 2 f) (embed A (-x)) =
    mvEval (levelTruncMv (n := n) 2 f) (embed A x)
  rw [embed_neg_of_linear]
  rw [mvEval_levelTruncMv]
  change (∑ α ∈ levelMultiIndexFinset n 2,
      Gaussian.hermiteCoeff (n := n) f α *
        Gaussian.hermiteNormalizedMulti (n := n) α (-embed A x)) =
    ∑ α ∈ levelMultiIndexFinset n 2,
      Gaussian.hermiteCoeff (n := n) f α *
        Gaussian.hermiteNormalizedMulti (n := n) α (embed A x)
  refine Finset.sum_congr rfl ?_
  intro α hα
  rw [hermiteNormalizedMulti_neg]
  have hdeg : Gaussian.multiDegree (n := n) α = 2 :=
    mem_levelMultiIndexFinset_iff.1 hα
  rw [hdeg]
  norm_num

lemma hermiteCoeff_zero_of_even_function {n : ℕ}
    (g : (Fin n → ℝ) → ℝ) (hg : MemLp g 2 (gaussianPi n))
    (heven : ∀ x, g (-x) = g x) (α : Fin n → ℕ)
    (hodd : Odd (Gaussian.multiDegree (n := n) α)) :
    Gaussian.hermiteCoeff (n := n) g α = 0 := by
  let I : ℝ := ∫ x, g x * Gaussian.hermiteMulti (n := n) α x ∂(gaussianPi n)
  have hmeas : AEStronglyMeasurable
      (fun x => g x * Gaussian.hermiteMulti (n := n) α x) (gaussianPi n) := by
    exact hg.aestronglyMeasurable.mul
      (hermiteMulti_memLp_two_gaussianPi α).aestronglyMeasurable
  have hchange :
      ∫ x, g (-x) * Gaussian.hermiteMulti (n := n) α (-x) ∂(gaussianPi n) = I := by
    exact integral_neg_comp (n := n)
      (fun x => g x * Gaussian.hermiteMulti (n := n) α x) hmeas
  have hpt : ∀ x : Fin n → ℝ,
      g (-x) * Gaussian.hermiteMulti (n := n) α (-x) =
        -(g x * Gaussian.hermiteMulti (n := n) α x) := by
    intro x
    rw [heven x, hermiteMulti_neg, hodd.neg_one_pow]
    ring
  have hneg :
      ∫ x, g (-x) * Gaussian.hermiteMulti (n := n) α (-x) ∂(gaussianPi n) = -I := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_neg]
  have hzero : I = 0 := by
    have h2 : I = -I := hchange.symm.trans hneg
    linarith
  show (∫ x, g x * Gaussian.hermiteMulti (n := n) α x ∂(gaussianPi n)) / _ = 0
  change I / _ = 0
  rw [hzero, zero_div]

lemma levelProjL2_one_restrictPoly_levelTruncMv_two
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ) :
    levelProjL2 (n := m) 1
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 2 f))) = 0 := by
  rw [levelProjL2_apply]
  apply Finset.sum_eq_zero
  intro α hα
  have hcoeff :
      Gaussian.hermiteCoeff (n := m)
        (mvEval (restrictPoly A (levelTruncMv (n := n) 2 f))) α = 0 := by
    apply hermiteCoeff_zero_of_even_function
      (mvEval (restrictPoly A (levelTruncMv (n := n) 2 f)))
      (memLp_mvEval (restrictPoly A (levelTruncMv (n := n) 2 f)))
    · exact mvEval_restrictPoly_levelTruncMv_two_even A f
    · have hdeg : Gaussian.multiDegree (n := m) α = 1 :=
        mem_levelMultiIndexFinset_iff.1 hα
      rw [hdeg]
      exact ⟨0, by norm_num⟩
  have hinner :
      ⟪Gaussian.hermiteL2 (n := m) α,
        mvL2 (restrictPoly A (levelTruncMv (n := n) 2 f))⟫_ℝ = 0 := by
    calc
      _ = Gaussian.hermiteCoeff (n := m)
          (mvEval (restrictPoly A (levelTruncMv (n := n) 2 f))) α := by
        symm
        exact hermiteCoeff_eq_inner_hermiteL2_toLp
          (mvEval (restrictPoly A (levelTruncMv (n := n) 2 f)))
          (memLp_mvEval (restrictPoly A (levelTruncMv (n := n) 2 f))) α
      _ = 0 := hcoeff
  simp [hinner]

lemma norm_sq_lower_levelProjL2_levelDefect_two_of_normal
    {m n : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ)
    (hres : MemLp (restrictFun A f) 2 (gaussianPi m)) :
    ∑ r ∈ Finset.range 2,
        ‖levelProjL2 (n := m) r (levelDefect 2 f A hres)‖ ^ 2 =
      (-(2 : ℝ)⁻¹ *
        ∑ I : Fin 2 → Fin n, barycenter 2 f I * (θ (I 0) * θ (I 1))) ^ 2 := by
  rw [show (∑ r ∈ Finset.range 2,
        ‖levelProjL2 (n := m) r (levelDefect 2 f A hres)‖ ^ 2) =
      ‖levelProjL2 (n := m) 0 (levelDefect 2 f A hres)‖ ^ 2 +
        ‖levelProjL2 (n := m) 1 (levelDefect 2 f A hres)‖ ^ 2 by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp]
  have hzero :
      ‖levelProjL2 (n := m) 0 (levelDefect 2 f A hres)‖ ^ 2 =
        (-(2 : ℝ)⁻¹ *
          ∑ I : Fin 2 → Fin n, barycenter 2 f I * (θ (I 0) * θ (I 1))) ^ 2 := by
    rw [levelProjL2_levelDefect_of_lt (by omega) f A hres, norm_neg]
    simpa [pow_two] using
      (norm_sq_levelProjL2_zero_restrictPoly_levelTruncMv_two_of_normal
        hmn A hA hθ hAθ f)
  have hone : levelProjL2 (n := m) 1 (levelDefect 2 f A hres) = 0 := by
    rw [levelProjL2_levelDefect_of_lt (by omega) f A hres]
    rw [levelProjL2_one_restrictPoly_levelTruncMv_two]
    simp
  rw [hzero, hone]
  simp

/-- The coefficient tensor `b` of a quadratic form, viewed as the `n × n` matrix
`(i, j) ↦ b (i, j)`. -/
def twoLowerMatrix {n : ℕ} (b : (Fin 2 → Fin n) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => b (pairIndexTwo i j)

lemma twoLowerMatrix_barycenter_isSymm {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) :
    (twoLowerMatrix (barycenter 2 f)).IsSymm := by
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hpair (i j : Fin n) :
      pairIndexTwo j i = pairIndexTwo i j ∘ σ := by
    funext r
    fin_cases r
    · change j = pairIndexTwo i j (σ 0)
      rw [show σ 0 = 1 by simp [σ], pairIndexTwo_apply_one]
    · change pairIndexTwo j i 1 = pairIndexTwo i j (σ 1)
      rw [pairIndexTwo_apply_one, show σ 1 = 0 by simp [σ],
        pairIndexTwo_apply_zero]
  ext i j
  dsimp [twoLowerMatrix]
  rw [hpair i j, barycenter_comp_perm]

lemma sum_sq_twoLowerMatrix_barycenter {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n,
      (twoLowerMatrix (barycenter 2 f) i j) ^ 2) =
      hsNormSqBarycenter 2 f := by
  have h := Fintype.sum_bijective
    (fun p : Fin n × Fin n => pairIndexTwo p.1 p.2)
    (pairIndexTwo_bijective (n := n))
    (fun p : Fin n × Fin n => (barycenter 2 f (pairIndexTwo p.1 p.2)) ^ 2)
    (fun I : Fin 2 → Fin n => (barycenter 2 f I) ^ 2)
    (fun p => rfl)
  rw [Fintype.sum_prod_type] at h
  simpa [twoLowerMatrix, hsNormSqBarycenter] using h

lemma trace_twoLowerMatrix_barycenter_eq_zero {n : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n))
    (hhom : IsZeroHomogeneous f) :
    ∑ i : Fin n, twoLowerMatrix (barycenter 2 f) i i = 0 := by
  have hsumint : ∀ i : Fin n,
      Integrable (fun x : Fin n → ℝ =>
        f x * hermiteTensorEntry x (pairIndexTwo i i)) (gaussianPi n) := by
    intro i
    change Integrable (fun x : Fin n → ℝ =>
      f x * Gaussian.hermiteMulti (multIdx (pairIndexTwo i i)) x) (gaussianPi n)
    exact hf.integrable_mul (hermiteMulti_memLp_two_gaussianPi _)
  calc
    ∑ i : Fin n, twoLowerMatrix (barycenter 2 f) i i =
        ∑ i : Fin n, ∫ x, f x * hermiteTensorEntry x (pairIndexTwo i i)
          ∂(gaussianPi n) := by rfl
    _ = ∫ x, ∑ i : Fin n,
        f x * hermiteTensorEntry x (pairIndexTwo i i) ∂(gaussianPi n) := by
      symm
      exact integral_finsetSum Finset.univ (fun i hi => hsumint i)
    _ = ∫ x, f x * ∑ i : Fin n,
        hermiteTensorEntry x (pairIndexTwo i i) ∂(gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← Finset.mul_sum]
    _ = ∫ x, f x * ((x ⬝ᵥ x) - (n : ℝ)) ∂(gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp_rw [hermiteTensorEntry_two, pairIndexTwo_apply_zero,
        pairIndexTwo_apply_one]
      simp [dotProduct]
    _ = 0 := integral_zeroHomogeneous_normSq_sub_gaussian_eq_zero n hn hf hhom

lemma sum_sq_twoLowerMatrix_barycenter_le {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n)) :
    (∑ i : Fin n, ∑ j : Fin n,
      (twoLowerMatrix (barycenter 2 f) i j) ^ 2) ≤
      2 * ‖hf.toLp f‖ ^ 2 := by
  rw [sum_sq_twoLowerMatrix_barycenter,
    hsNormSqBarycenter_eq_factorial_mul_levelProj 2 f hf]
  have hproj := norm_sq_levelProjL2_le_norm_sq (n := n) (k := 2) (hf.toLp f)
  calc
    (Nat.factorial 2 : ℝ) *
        ‖levelProjL2 (n := n) 2 (hf.toLp f)‖ ^ 2 =
        2 * ‖levelProjL2 (n := n) 2 (hf.toLp f)‖ ^ 2 := by norm_num
    _ ≤ 2 * ‖hf.toLp f‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hproj (by norm_num : (0 : ℝ) ≤ 2)

lemma sum_barycenter_two_quadratic_eq_matrix {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ) :
    ∑ I : Fin 2 → Fin n, barycenter 2 f I * (θ (I 0) * θ (I 1)) =
      ∑ i : Fin n, ∑ j : Fin n,
        twoLowerMatrix (barycenter 2 f) i j * θ i * θ j := by
  have h := Fintype.sum_bijective
    (fun p : Fin n × Fin n => pairIndexTwo p.1 p.2)
    (pairIndexTwo_bijective (n := n))
    (fun p : Fin n × Fin n =>
      barycenter 2 f (pairIndexTwo p.1 p.2) *
        (θ (pairIndexTwo p.1 p.2 0) * θ (pairIndexTwo p.1 p.2 1)))
    (fun I : Fin 2 → Fin n => barycenter 2 f I * (θ (I 0) * θ (I 1)))
    (fun p => rfl)
  rw [Fintype.sum_prod_type] at h
  simpa only [Fintype.sum_prod_type, twoLowerMatrix, pairIndexTwo_apply_zero,
    pairIndexTwo_apply_one, mul_assoc] using h.symm

lemma integral_sq_twoLowerQuadratic_le {n : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫ θ, (∑ I : Fin 2 → Fin n,
      barycenter 2 f I * (θ (I 0) * θ (I 1))) ^ 2 ∂(sphereLaw n) ≤
      4 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
  let M : Matrix (Fin n) (Fin n) ℝ := twoLowerMatrix (barycenter 2 f)
  have hM : M.IsSymm := twoLowerMatrix_barycenter_isSymm f
  have htrace : ∑ i : Fin n, M i i = 0 := by
    exact trace_twoLowerMatrix_barycenter_eq_zero hn f hf hhom
  have hsum : (∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2) ≤
      2 * ‖hf.toLp f‖ ^ 2 := by
    exact sum_sq_twoLowerMatrix_barycenter_le f hf
  rw [show (fun θ : Fin n → ℝ =>
      (∑ I : Fin 2 → Fin n, barycenter 2 f I * (θ (I 0) * θ (I 1))) ^ 2) =
      (fun θ : Fin n → ℝ => (∑ i : Fin n, ∑ j : Fin n,
        M i j * θ i * θ j) ^ 2) by
    funext θ
    dsimp [M]
    rw [sum_barycenter_two_quadratic_eq_matrix]]
  rw [integral_sq_quadraticForm_sphereLaw hn M hM r,
    htrace, integral_pow_four_sphereLaw hn r]
  have hden : 0 < (n : ℝ) * ((n : ℝ) + 2) := by positivity
  have hquad : 2 * (∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2) ≤
      4 * ‖hf.toLp f‖ ^ 2 := by nlinarith
  calc
    (3 / ((n : ℝ) * ((n : ℝ) + 2))) / 3 *
        (2 * ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 + 0 ^ 2) =
        (2 * ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2) /
          ((n : ℝ) * ((n : ℝ) + 2)) := by
            norm_num
            field_simp
    _ ≤ (4 * ‖hf.toLp f‖ ^ 2) /
          ((n : ℝ) * ((n : ℝ) + 2)) :=
      div_le_div_of_nonneg_right hquad (le_of_lt hden)
    _ = 4 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by ring

/-- The squared constant coefficient `((1/2) ∑_I b_I (Pm_{I₀ I₁} - δ_{I₀ I₁}))²` as a function of
a matrix `Pm`.  At `Pm = 1 - θθᵀ` it is `((1/2) ∑_I b_I θ_{I₀} θ_{I₁})²`. -/
def twoLowerProjectionForm {n : ℕ}
    (b : (Fin 2 → Fin n) → ℝ) (Pm : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((2 : ℝ)⁻¹ *
    ∑ I : Fin 2 → Fin n, b I *
      (Pm (I 0) (I 1) - (if I 0 = I 1 then 1 else 0))) ^ 2

lemma measurable_twoLowerProjectionForm {n : ℕ}
    (b : (Fin 2 → Fin n) → ℝ) :
    Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      twoLowerProjectionForm b Pm) := by
  unfold twoLowerProjectionForm
  have hsum : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      ∑ I : Fin 2 → Fin n, b I *
        (Pm (I 0) (I 1) - (if I 0 = I 1 then 1 else 0))) := by
    exact Finset.measurable_fun_sum Finset.univ fun I _ =>
      ((measurable_matrix_entry (I 0) (I 1)).sub
        (measurable_const (a := if I 0 = I 1 then (1 : ℝ) else 0))).const_mul (b I)
  exact (measurable_const : Measurable
    (fun _ : Matrix (Fin n) (Fin n) ℝ => (2 : ℝ)⁻¹)).mul hsum |>.pow_const 2

lemma twoLowerProjectionForm_projPerpMatrix {n : ℕ}
    (b : (Fin 2 → Fin n) → ℝ) (θ : Fin n → ℝ) :
    twoLowerProjectionForm b (projPerpMatrix θ) =
      (-(2 : ℝ)⁻¹ *
        ∑ I : Fin 2 → Fin n, b I * (θ (I 0) * θ (I 1))) ^ 2 := by
  unfold twoLowerProjectionForm
  have hsum :
      (∑ I : Fin 2 → Fin n, b I *
        (projPerpMatrix θ (I 0) (I 1) - (if I 0 = I 1 then 1 else 0))) =
        -(∑ I : Fin 2 → Fin n, b I * (θ (I 0) * θ (I 1))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro I hI
    rw [projPerpMatrix_apply]
    by_cases h : I 0 = I 1 <;> simp [h]
  apply congrArg (fun z : ℝ => z ^ 2)
  rw [hsum]
  ring

/-- The expected lower-level mass of `levelDefect 2 f A` under a uniform hyperplane frame law
equals the sphere integral of `((1/2) ∑_I b₂(f)_I θ_{I₀} θ_{I₁})²`. -/
theorem lintegral_lower_level_two_frame_eq_sphere {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (gaussianPi m)) :
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ Finset.range 2,
          ‖levelProjL2 (n := m) r (levelDefect 2 f A (hres A))‖ ^ 2) ∂ν =
      ∫⁻ θ, ENNReal.ofReal
        ((-(2 : ℝ)⁻¹ *
          ∑ I : Fin 2 → Fin n, barycenter 2 f I * (θ (I 0) * θ (I 1))) ^ 2)
        ∂(sphereLaw n) := by
  have hmeas : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      ENNReal.ofReal (twoLowerProjectionForm (barycenter 2 f) Pm)) :=
    (measurable_twoLowerProjectionForm (barycenter 2 f)).ennreal_ofReal
  have hae : ∀ᵐ A ∂ν,
      ENNReal.ofReal
          (∑ r ∈ Finset.range 2,
            ‖levelProjL2 (n := m) r (levelDefect 2 f A (hres A))‖ ^ 2) =
        ENNReal.ofReal
          (twoLowerProjectionForm (barycenter 2 f) (A.transpose * A)) := by
    filter_upwards [hν.coisometry] with A hA
    obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
    have hfixed := norm_sq_lower_levelProjL2_levelDefect_two_of_normal
      hmn A hA hθ hAθ f (hres A)
    have hmat : A.transpose * A = projPerpMatrix θ :=
      transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ
    rw [hfixed, hmat, twoLowerProjectionForm_projPerpMatrix]
  calc
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ Finset.range 2,
          ‖levelProjL2 (n := m) r (levelDefect 2 f A (hres A))‖ ^ 2) ∂ν =
      ∫⁻ A, ENNReal.ofReal
        (twoLowerProjectionForm (barycenter 2 f) (A.transpose * A)) ∂ν :=
      lintegral_congr_ae hae
    _ = ∫⁻ θ, ENNReal.ofReal
        (twoLowerProjectionForm (barycenter 2 f) (projPerpMatrix θ))
          ∂(sphereLaw n) :=
      lintegral_comp_transpose_mul_self hmn ν hν hmeas
    _ = ∫⁻ θ, ENNReal.ofReal
        ((-(2 : ℝ)⁻¹ *
          ∑ I : Fin 2 → Fin n, barycenter 2 f I * (θ (I 0) * θ (I 1))) ^ 2)
          ∂(sphereLaw n) := by
      apply lintegral_congr
      intro θ
      rw [twoLowerProjectionForm_projPerpMatrix]

lemma integrable_sq_matrix_quadratic {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun θ : Fin n → ℝ =>
      (∑ i : Fin n, ∑ j : Fin n, M i j * θ i * θ j) ^ 2)
      (sphereLaw n) := by
  have hmeas : Measurable (fun θ : Fin n → ℝ =>
      (∑ i : Fin n, ∑ j : Fin n, M i j * θ i * θ j) ^ 2) := by
    fun_prop
  refine integrable_of_ae_bound
    (C := (∑ i : Fin n, ∑ j : Fin n, ‖M i j‖) ^ 2) hmeas ?_
  filter_upwards [ae_abs_le_one_sphereLaw hn] with θ hθ
  have hterm (i j : Fin n) :
      ‖M i j * θ i * θ j‖ ≤ ‖M i j‖ := by
    rw [norm_mul, norm_mul]
    calc
      ‖M i j‖ * ‖θ i‖ * ‖θ j‖ ≤ ‖M i j‖ * 1 * ‖θ j‖ := by
        gcongr
        simpa [Real.norm_eq_abs] using hθ i
      _ ≤ ‖M i j‖ * 1 * 1 := by
        gcongr
        simpa [Real.norm_eq_abs] using hθ j
      _ = ‖M i j‖ := by ring
  have hnorm :
      ‖∑ i : Fin n, ∑ j : Fin n, M i j * θ i * θ j‖ ≤
        ∑ i : Fin n, ∑ j : Fin n, ‖M i j * θ i * θ j‖ := by
    calc
      ‖∑ i : Fin n, ∑ j : Fin n, M i j * θ i * θ j‖ ≤
          ∑ i : Fin n, ‖∑ j : Fin n, M i j * θ i * θ j‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖M i j * θ i * θ j‖ := by
        gcongr with i hi
        exact norm_sum_le _ _
  calc
    ‖(∑ i : Fin n, ∑ j : Fin n, M i j * θ i * θ j) ^ 2‖ =
        ‖∑ i : Fin n, ∑ j : Fin n, M i j * θ i * θ j‖ ^ 2 := by
      rw [norm_pow]
    _ ≤ (∑ i : Fin n, ∑ j : Fin n, ‖M i j * θ i * θ j‖) ^ 2 := by
      gcongr
    _ ≤ (∑ i : Fin n, ∑ j : Fin n, ‖M i j‖) ^ 2 := by
      gcongr with i hi j hj
      exact hterm i j

/-- For `0`-homogeneous `f`, the sphere integral of the squared constant coefficient is at most
`‖f‖² / (n (n + 2))`. -/
theorem lintegral_lower_level_two_sphere_le {n : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n))
    (hhom : IsZeroHomogeneous f) :
    ∫⁻ θ, ENNReal.ofReal
        ((-(2 : ℝ)⁻¹ *
          ∑ I : Fin 2 → Fin n, barycenter 2 f I * (θ (I 0) * θ (I 1))) ^ 2)
      ∂(sphereLaw n) ≤
      ENNReal.ofReal
        (1 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
  let c : ℝ := (-(2 : ℝ)⁻¹) ^ 2
  let M : Matrix (Fin n) (Fin n) ℝ := twoLowerMatrix (barycenter 2 f)
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    (∑ I : Fin 2 → Fin n, barycenter 2 f I * (θ (I 0) * θ (I 1))) ^ 2
  have hg : Integrable g (sphereLaw n) := by
    have hM := integrable_sq_matrix_quadratic hn M
    apply hM.congr
    filter_upwards [] with θ
    dsimp [g, M]
    rw [sum_barycenter_two_quadratic_eq_matrix]
  have hcg : Integrable (fun θ => c * g θ) (sphereLaw n) := hg.const_mul c
  have hcg_nonneg : 0 ≤ᵐ[(sphereLaw n)] fun θ => c * g θ := by
    filter_upwards [] with θ
    dsimp [c, g]
    positivity
  have hagg : c * ∫ θ, g θ ∂(sphereLaw n) ≤
      1 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
    have hquad := integral_sq_twoLowerQuadratic_le hn f hf hhom ⟨0, hn⟩
    calc
      c * ∫ θ, g θ ∂(sphereLaw n) ≤
          c * (4 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_left
        · simpa [g] using hquad
        · dsimp [c]
          positivity
      _ = 1 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
        dsimp [c]
        ring
  calc
    ∫⁻ θ, ENNReal.ofReal
        ((-(2 : ℝ)⁻¹ *
          ∑ I : Fin 2 → Fin n, barycenter 2 f I * (θ (I 0) * θ (I 1))) ^ 2)
        ∂(sphereLaw n) =
      ∫⁻ θ, ENNReal.ofReal (c * g θ) ∂(sphereLaw n) := by
        apply lintegral_congr
        intro θ
        congr 1
        dsimp [c, g]
        ring
    _ = ENNReal.ofReal (∫ θ, c * g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcg hcg_nonneg]
    _ = ENNReal.ofReal (c * ∫ θ, g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.integral_const_mul]
    _ ≤ ENNReal.ofReal
        (1 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
      exact ENNReal.ofReal_le_ofReal hagg

/-- The lower-level part of Theorem 6.1 of TR20-093 at source degree two: for a uniform
hyperplane frame law `ν` and `0`-homogeneous `f ∈ L²(γ_n)`, the expected squared mass of
`levelDefect 2 f A` on the levels `0` and `1` is at most `‖f‖² / (n (n + 2))`. -/
theorem lintegral_lower_level_two_frame_le {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n))
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (gaussianPi m)) :
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ Finset.range 2,
          ‖levelProjL2 (n := m) r (levelDefect 2 f A (hres A))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal
        (1 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
  have hn : 0 < n := by omega
  rw [lintegral_lower_level_two_frame_eq_sphere hmn ν hν f hres]
  exact lintegral_lower_level_two_sphere_le hn f hf hhom

end
end UniqueGames.EldanMoshkovitz
