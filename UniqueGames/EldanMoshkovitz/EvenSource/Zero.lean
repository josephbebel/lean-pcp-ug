import UniqueGames.EldanMoshkovitz.EvenSource.Two
import UniqueGames.EldanMoshkovitz.OddSource.One

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-!
# Even source degree, target level zero

Part of the lower-leakage estimate in §6 of Eldan–Moshkovitz (ECCC TR20-093).  For source degree
`2*s+4` and a co-isometry `A` normal to a unit vector `θ`, the constant Hermite coefficient of
`(f^{=2s+4})|_V` is `(2s+4)!⁻¹ c_{s+2} ∑_I b_{2s+4}(f)(I) ∏_j θ(I j)` with
`c_{s+2} = normalEvenHermiteCoeff (s+2)`, so the level-zero square is the square of this sum
(`norm_sq_levelProjL2_zero_restrictPoly_levelTruncMv_even_of_normal`).  Writing the `θ`-product
through the projection matrix `1 - θθᵀ` turns the frame average of the level-zero defect square
into a sphere average (`lintegral_levelProjL2_zero_even_frame_eq_sphere`), which is then bounded
by the sphere fourth moment and the diagonal trace (`lintegral_levelProjL2_zero_even_frame_le`).
The sum over source tuples is kept whole throughout.
-/

/-- The constant Hermite coefficient of the restriction of `f^{=k}` along any matrix `A`, as the
barycenter-weighted sum of Gaussian integrals of the restricted Hermite tensor entries. -/
lemma hermiteCoeff_zero_restrictPoly_levelTruncMv_general {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ) :
    hermiteCoeff (n := m)
        (mvEval (restrictPoly A (levelTruncMv (n := n) k f)))
        (0 : Fin m → ℕ) =
      (Nat.factorial k : ℝ)⁻¹ *
        ∑ I : Fin k → Fin n, barycenter k f I *
          ∫ y : Fin m → ℝ, hermiteTensorEntry (embed A y) I
            ∂(_root_.gaussianPi m) := by
  have hentry_int : ∀ {t : ℕ} (I : Fin t → Fin n),
      Integrable (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) I)
        (_root_.gaussianPi m) := by
    intro t I
    obtain ⟨C, p, hC, hbound⟩ :=
      hermiteTensorEntry_restrict_polynomial_growth A I
    have hbound' : ∀ y : Fin m → ℝ,
        ‖hermiteTensorEntry (embed A y) I‖ ≤ C * (1 + ‖y‖ ^ (p : ℝ)) := by
      intro y
      simpa [Real.rpow_natCast] using hbound y
    exact Integrable.mono'
      (polynomial_times_gaussian_integrable C (p : ℝ) (by positivity))
      (contDiff_hermiteTensorEntry_restrict A I).continuous.aestronglyMeasurable
      (ae_of_all _ hbound')
  have hcoeff_zero :
      hermiteCoeff (n := m)
          (mvEval (restrictPoly A (levelTruncMv (n := n) k f)))
          (0 : Fin m → ℕ) =
        ∫ y : Fin m → ℝ,
          mvEval (restrictPoly A (levelTruncMv (n := n) k f)) y
            ∂(_root_.gaussianPi m) := by
    simp [hermiteCoeff, hermiteMulti_zero]
  rw [hcoeff_zero, ← tensorPolyOfBarycenter_eq_levelTruncMv f,
    mvEval_restrictPoly]
  change (∫ y : Fin m → ℝ,
      mvEval (tensorPolyOfBarycenter (barycenter k f)) (embed A y)
        ∂(_root_.gaussianPi m)) = _
  have hpoint :
      (fun y : Fin m → ℝ =>
        mvEval (tensorPolyOfBarycenter (barycenter k f)) (embed A y)) =
      (fun y : Fin m → ℝ =>
        (Nat.factorial k : ℝ)⁻¹ *
          ∑ I : Fin k → Fin n, barycenter k f I *
            hermiteTensorEntry (embed A y) I) := by
    funext y
    exact mvEval_tensorPolyOfBarycenter (barycenter k f) (embed A y)
  rw [hpoint, integral_const_mul, integral_finsetSum]
  · simp_rw [integral_const_mul]
  · intro I hI
    exact (hentry_int I).const_mul _

/-- The target-level-zero square of the restricted degree-`2*s+4` part, for a co-isometry `A`
normal to the unit vector `θ`. -/
lemma norm_sq_levelProjL2_zero_restrictPoly_levelTruncMv_even_of_normal
    {m n s : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 0
        (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 4) f)))‖ ^ 2 =
      ((Nat.factorial (2 * s + 4) : ℝ)⁻¹ *
        normalEvenHermiteCoeff (s + 2) *
          ∑ I : Fin (2 * s + 4) → Fin n,
            barycenter (2 * s + 4) f I *
              ∏ j : Fin (2 * s + 4), θ (I j)) ^ 2 := by
  rw [norm_sq_levelProjL2_zero_mvL2_eq_hermiteCoeff_zero,
    hermiteCoeff_zero_restrictPoly_levelTruncMv_general]
  simp_rw [integral_hermiteTensorEntry_even_of_normal hmn A hA hθ hAθ (s + 2)]
  apply congrArg (fun z : ℝ => z ^ 2)
  calc
    (Nat.factorial (2 * s + 4) : ℝ)⁻¹ *
        ∑ x : Fin (2 * s + 4) → Fin n,
          barycenter (2 * s + 4) f x *
            (normalEvenHermiteCoeff (s + 2) * ∏ j, θ (x j)) =
      (Nat.factorial (2 * s + 4) : ℝ)⁻¹ *
        ∑ x : Fin (2 * s + 4) → Fin n,
          (barycenter (2 * s + 4) f x *
            ∏ j, θ (x j)) * normalEvenHermiteCoeff (s + 2) := by
      apply congrArg (fun z : ℝ => (Nat.factorial (2 * s + 4) : ℝ)⁻¹ * z)
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = (Nat.factorial (2 * s + 4) : ℝ)⁻¹ *
        (∑ x : Fin (2 * s + 4) → Fin n,
            barycenter (2 * s + 4) f x * ∏ j, θ (x j)) *
            normalEvenHermiteCoeff (s + 2) := by
      rw [← Finset.sum_mul]
      ring
    _ = (Nat.factorial (2 * s + 4) : ℝ)⁻¹ *
        normalEvenHermiteCoeff (s + 2) *
          ∑ x : Fin (2 * s + 4) → Fin n,
            barycenter (2 * s + 4) f x * ∏ j, θ (x j) := by ring

/-- The residual product `∏_j θ(I j)` rewritten through a matrix `pm` by pairing the two halves
of `I` (`evenPairProductOfProj`); it equals the `θ`-product at `pm = projPerpMatrix θ`. -/
def evenZeroPairProduct {n s : ℕ}
    (pm : Matrix (Fin n) (Fin n) ℝ)
    (I : Fin (2 * s + 4) → Fin n) : ℝ :=
  evenPairProductOfProj pm
    (fun j : Fin ((s + 2) + (s + 2)) =>
      I (Fin.cast (by omega) (Fin.cast (two_mul (s + 2)).symm j)))

lemma prod_eq_evenZeroPairProduct_projPerpMatrix {n s : ℕ}
    (θ : Fin n → ℝ) (I : Fin (2 * s + 4) → Fin n) :
    ∏ j : Fin (2 * s + 4), θ (I j) =
      evenZeroPairProduct (projPerpMatrix θ) I := by
  let hK : 2 * s + 4 = 2 * (s + 2) := by omega
  let I' : Fin (2 * (s + 2)) → Fin n := fun j =>
    I (Fin.cast hK.symm j)
  have hprod := prod_eq_evenPairProductOfProjTwo_projPerpMatrix (s := s + 2) θ I'
  calc
    ∏ j : Fin (2 * s + 4), θ (I j) =
        ∏ j : Fin (2 * (s + 2)), θ (I (Fin.cast (by omega) j)) := by
      let e : Fin (2 * s + 4) ≃ Fin (2 * (s + 2)) :=
        { toFun := fun j => Fin.cast hK j
          invFun := fun j => Fin.cast hK.symm j
          left_inv := by intro j; simp
          right_inv := by intro j; simp }
      apply Fintype.prod_equiv e
      intro j
      rfl
    _ = evenPairProductOfProjTwo (projPerpMatrix θ) I' := hprod
    _ = evenZeroPairProduct (projPerpMatrix θ) I := by
      rfl

/-- The target-level-zero square as a function of the projection matrix `pm` alone:
`((2s+4)!⁻¹ c_{s+2} ∑_I b I · evenZeroPairProduct pm I)²`. -/
def evenZeroProjectionForm {n s : ℕ}
    (b : (Fin (2 * s + 4) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((Nat.factorial (2 * s + 4) : ℝ)⁻¹ *
    normalEvenHermiteCoeff (s + 2) *
      ∑ I : Fin (2 * s + 4) → Fin n, b I * evenZeroPairProduct pm I) ^ 2

lemma evenZeroProjectionForm_projPerpMatrix {n s : ℕ}
    (b : (Fin (2 * s + 4) → Fin n) → ℝ) (θ : Fin n → ℝ) :
    evenZeroProjectionForm b (projPerpMatrix θ) =
      ((Nat.factorial (2 * s + 4) : ℝ)⁻¹ *
        normalEvenHermiteCoeff (s + 2) *
          ∑ I : Fin (2 * s + 4) → Fin n, b I *
            ∏ j : Fin (2 * s + 4), θ (I j)) ^ 2 := by
  unfold evenZeroProjectionForm
  simp_rw [prod_eq_evenZeroPairProduct_projPerpMatrix]

lemma measurable_evenZeroProjectionForm {n s : ℕ}
    (b : (Fin (2 * s + 4) → Fin n) → ℝ) :
    Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ => evenZeroProjectionForm b pm) := by
  unfold evenZeroProjectionForm evenZeroPairProduct evenPairProductOfProj
  fun_prop

/-- Frame to sphere, even source degree, target level zero: the frame average of the squared
level-zero part of `levelDefect (2*s+4) f A` equals the sphere average of
`evenZeroProjectionForm` at `projPerpMatrix θ`. -/
theorem lintegral_levelProjL2_zero_even_frame_eq_sphere {m n s : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 0
          (levelDefect (2 * s + 4) f A (hres A))‖ ^ 2) ∂ν =
      ∫⁻ θ, ENNReal.ofReal
        (evenZeroProjectionForm (barycenter (2 * s + 4) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) := by
  have hmeas : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      ENNReal.ofReal
        (evenZeroProjectionForm (barycenter (2 * s + 4) f) Pm)) :=
    (measurable_evenZeroProjectionForm (barycenter (2 * s + 4) f)).ennreal_ofReal
  have hae : ∀ᵐ A ∂ν,
      ENNReal.ofReal
          (‖levelProjL2 (n := m) 0
            (levelDefect (2 * s + 4) f A (hres A))‖ ^ 2) =
        ENNReal.ofReal
          (evenZeroProjectionForm (barycenter (2 * s + 4) f)
            (A.transpose * A)) := by
    filter_upwards [hν.coisometry] with A hA
    obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
    rw [levelProjL2_levelDefect_of_lt (by omega) f A (hres A), norm_neg]
    rw [norm_sq_levelProjL2_zero_restrictPoly_levelTruncMv_even_of_normal
      (s := s) hmn A hA hθ hAθ f]
    rw [← evenZeroProjectionForm_projPerpMatrix (barycenter (2 * s + 4) f) θ]
    rw [transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ]
  calc
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 0
          (levelDefect (2 * s + 4) f A (hres A))‖ ^ 2) ∂ν =
      ∫⁻ A, ENNReal.ofReal
        (evenZeroProjectionForm (barycenter (2 * s + 4) f)
          (A.transpose * A)) ∂ν := lintegral_congr_ae hae
    _ = ∫⁻ θ, ENNReal.ofReal
        (evenZeroProjectionForm (barycenter (2 * s + 4) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) :=
      lintegral_comp_transpose_mul_self hmn ν hν hmeas

/-- The `(i, j)` slice `b_{2s+4}(f)(i, j, U)` of the barycenter at residual tuple `U`. -/
def evenZeroSphereSliceMatrix {n s : ℕ} (f : (Fin n → ℝ) → ℝ)
    (U : Fin (2 * s + 2) → Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => barycenter (2 * s + 4) f
    (Fin.cons i (Fin.cons j U))

/-- The symmetrization `(S + Sᵀ)/2` of `evenZeroSphereSliceMatrix`. -/
def evenZeroSphereSymSliceMatrix {n s : ℕ} (f : (Fin n → ℝ) → ℝ)
    (U : Fin (2 * s + 2) → Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (evenZeroSphereSliceMatrix f U i j +
      evenZeroSphereSliceMatrix f U j i) / 2

lemma evenZeroSphereSymSliceMatrix_isSymm {n s : ℕ}
    (f : (Fin n → ℝ) → ℝ) (U : Fin (2 * s + 2) → Fin n) :
    (evenZeroSphereSymSliceMatrix f U).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  dsimp [evenZeroSphereSymSliceMatrix]
  ring

lemma evenZeroSphere_sum_prod_sq_theta {n : ℕ} (θ : Fin n → ℝ)
    (hθ : θ ⬝ᵥ θ = 1) (p : ℕ) :
    ∑ U : Fin p → Fin n, (∏ j : Fin p, θ (U j)) ^ 2 = 1 := by
  have hnorm : ∑ a : Fin n, θ a ^ 2 = 1 := by
    simpa [dotProduct, pow_two] using hθ
  have hgen : ∀ q : ℕ, ∑ U : Fin q → Fin n,
      (∏ j : Fin q, θ (U j)) ^ 2 = (∑ a : Fin n, θ a ^ 2) ^ q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        have hsplit :
            (∑ U : Fin (q + 1) → Fin n,
              (∏ j : Fin (q + 1), θ (U j)) ^ 2) =
              ∑ a : Fin n, ∑ V : Fin q → Fin n,
                (∏ j : Fin (q + 1),
                  θ ((Fin.cons a V : Fin (q + 1) → Fin n) j)) ^ 2 :=
          sum_cons_index _
        rw [hsplit]
        have hterm (a : Fin n) (V : Fin q → Fin n) :
            (∏ j : Fin (q + 1),
              θ ((Fin.cons a V : Fin (q + 1) → Fin n) j)) ^ 2 =
              θ a ^ 2 * (∏ j : Fin q, θ (V j)) ^ 2 := by
          rw [Fin.prod_univ_succ]
          simp [mul_pow]
        simp_rw [hterm]
        calc
          ∑ a : Fin n, ∑ V : Fin q → Fin n,
              θ a ^ 2 * (∏ j : Fin q, θ (V j)) ^ 2 =
            ∑ a : Fin n, θ a ^ 2 *
              ∑ V : Fin q → Fin n, (∏ j : Fin q, θ (V j)) ^ 2 := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
          _ = (∑ a : Fin n, θ a ^ 2) *
                ∑ V : Fin q → Fin n, (∏ j : Fin q, θ (V j)) ^ 2 := by
                rw [← Finset.sum_mul]
          _ = (∑ a : Fin n, θ a ^ 2) *
                (∑ a : Fin n, θ a ^ 2) ^ q := by rw [ih]
          _ = (∑ a : Fin n, θ a ^ 2) ^ (q + 1) := by ring
  rw [hgen p, hnorm, one_pow]

lemma evenZeroSphere_sum_quadratic_sym {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, S i j * θ i * θ j) =
      ∑ i : Fin n, ∑ j : Fin n, ((S i j + S j i) / 2) * θ i * θ j := by
  classical
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, S j i * θ i * θ j) =
        ∑ i : Fin n, ∑ j : Fin n, S i j * θ i * θ j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  calc
    (∑ i : Fin n, ∑ j : Fin n, S i j * θ i * θ j) =
        ((∑ i : Fin n, ∑ j : Fin n, S i j * θ i * θ j) +
          (∑ i : Fin n, ∑ j : Fin n, S j i * θ i * θ j)) / 2 := by
      rw [hswap]
      ring
    _ = ∑ i : Fin n, ∑ j : Fin n, ((S i j + S j i) / 2) * θ i * θ j := by
      simp only [div_eq_mul_inv, add_mul, Finset.sum_add_distrib,
        Finset.sum_mul]
      ring_nf

lemma evenZeroSphere_sum_comm₃ {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (G : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, G a b c) =
      ∑ c : γ, ∑ a : α, ∑ b : β, G a b c := by
  calc
    (∑ a : α, ∑ b : β, ∑ c : γ, G a b c) =
        ∑ a : α, ∑ c : γ, ∑ b : β, G a b c := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
    _ = ∑ c : γ, ∑ a : α, ∑ b : β, G a b c := by
      rw [Finset.sum_comm]

lemma evenZeroSphereAggregate_weighted {n s : ℕ}
    (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ) :
    (∑ I : Fin (2 * s + 4) → Fin n,
      barycenter (2 * s + 4) f I * ∏ j : Fin (2 * s + 4), θ (I j)) =
      ∑ U : Fin (2 * s + 2) → Fin n,
        (∏ j : Fin (2 * s + 2), θ (U j)) *
          (∑ i : Fin n, ∑ j : Fin n,
            evenZeroSphereSymSliceMatrix f U i j * θ i * θ j) := by
  let B : (Fin (2 * s + 4) → Fin n) → ℝ := fun I =>
    barycenter (2 * s + 4) f I * ∏ j : Fin (2 * s + 4), θ (I j)
  have h1 :
      (∑ I : Fin (2 * s + 4) → Fin n, B I) =
        ∑ i : Fin n, ∑ I1 : Fin (2 * s + 3) → Fin n, B (Fin.cons i I1) := by
    simpa using (sum_cons_index (k := 2 * s + 3) (n := n) B)
  have h2 (i : Fin n) :
      (∑ I1 : Fin (2 * s + 3) → Fin n, B (Fin.cons i I1)) =
        ∑ j : Fin n, ∑ I2 : Fin (2 * s + 2) → Fin n,
          B (Fin.cons i (Fin.cons j I2)) := by
    simpa using (sum_cons_index (k := 2 * s + 2) (n := n)
      (fun I1 : Fin (2 * s + 3) → Fin n => B (Fin.cons i I1)))
  rw [h1]
  simp_rw [h2]
  simp only [B]
  have hterm (U : Fin (2 * s + 2) → Fin n) (i j : Fin n) :
      barycenter (2 * s + 4) f
          (Fin.cons i (Fin.cons j U) : Fin (2 * s + 4) → Fin n) *
          ∏ q : Fin (2 * s + 4), θ
            ((Fin.cons i (Fin.cons j U) : Fin (2 * s + 4) → Fin n) q) =
        (∏ q : Fin (2 * s + 2), θ (U q)) *
          (evenZeroSphereSliceMatrix f U i j * θ i * θ j) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp [evenZeroSphereSliceMatrix]
    ring_nf
  have hraw :
      (∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * s + 2) → Fin n,
        B (Fin.cons i (Fin.cons j U))) =
        ∑ U : Fin (2 * s + 2) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
          B (Fin.cons i (Fin.cons j U)) := by
    exact evenZeroSphere_sum_comm₃ (fun i j U => B (Fin.cons i (Fin.cons j U)))
  rw [hraw]
  apply Finset.sum_congr rfl
  intro U hU
  calc
    (∑ i : Fin n, ∑ j : Fin n, B (Fin.cons i (Fin.cons j U))) =
        ∑ i : Fin n, ∑ j : Fin n,
          (∏ q : Fin (2 * s + 2), θ (U q)) *
            (evenZeroSphereSliceMatrix f U i j * θ i * θ j) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact hterm U i j
    _ = (∏ q : Fin (2 * s + 2), θ (U q)) *
        (∑ i : Fin n, ∑ j : Fin n,
          evenZeroSphereSliceMatrix f U i j * θ i * θ j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
    _ = (∏ q : Fin (2 * s + 2), θ (U q)) *
        (∑ i : Fin n, ∑ j : Fin n,
          evenZeroSphereSymSliceMatrix f U i j * θ i * θ j) := by
      rw [evenZeroSphere_sum_quadratic_sym]
      rfl

lemma evenZeroSphereAggregate_sq_le {n s : ℕ}
    (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ) (hθ : θ ⬝ᵥ θ = 1) :
    (∑ I : Fin (2 * s + 4) → Fin n,
      barycenter (2 * s + 4) f I * ∏ j : Fin (2 * s + 4), θ (I j)) ^ 2 ≤
      ∑ U : Fin (2 * s + 2) → Fin n,
        (∑ i : Fin n, ∑ j : Fin n,
          evenZeroSphereSymSliceMatrix f U i j * θ i * θ j) ^ 2 := by
  rw [evenZeroSphereAggregate_weighted f θ]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin (2 * s + 2) → Fin n))
    (fun U : Fin (2 * s + 2) → Fin n => ∏ j : Fin (2 * s + 2), θ (U j))
    (fun U : Fin (2 * s + 2) → Fin n =>
      ∑ i : Fin n, ∑ j : Fin n,
        evenZeroSphereSymSliceMatrix f U i j * θ i * θ j)
  rw [evenZeroSphere_sum_prod_sq_theta θ hθ (2 * s + 2), one_mul] at hcs
  exact hcs

lemma evenZeroSphereSlice_mass_eq {n s : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ∑ U : Fin (2 * s + 2) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
      (evenZeroSphereSliceMatrix f U i j) ^ 2 =
      hsNormSqBarycenter (2 * s + 4) f := by
  let B : (Fin (2 * s + 4) → Fin n) → ℝ := fun I =>
    (barycenter (2 * s + 4) f I) ^ 2
  have h1 :
      (∑ I : Fin (2 * s + 4) → Fin n, B I) =
        ∑ i : Fin n, ∑ I1 : Fin (2 * s + 3) → Fin n, B (Fin.cons i I1) := by
    simpa using (sum_cons_index (k := 2 * s + 3) (n := n) B)
  have h2 (i : Fin n) :
      (∑ I1 : Fin (2 * s + 3) → Fin n, B (Fin.cons i I1)) =
        ∑ j : Fin n, ∑ U : Fin (2 * s + 2) → Fin n,
          B (Fin.cons i (Fin.cons j U)) := by
    simpa using (sum_cons_index (k := 2 * s + 2) (n := n)
      (fun I1 : Fin (2 * s + 3) → Fin n => B (Fin.cons i I1)))
  unfold hsNormSqBarycenter
  rw [h1]
  simp_rw [h2]
  simp only [B, evenZeroSphereSliceMatrix]
  simpa using
    (evenZeroSphere_sum_comm₃
      (fun i j U => (barycenter (2 * s + 4) f
        (Fin.cons i (Fin.cons j U) : Fin (2 * s + 4) → Fin n)) ^ 2)).symm

lemma evenZeroSphereSym_mass_le {n s : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ∑ U : Fin (2 * s + 2) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
      (evenZeroSphereSymSliceMatrix f U i j) ^ 2 ≤
      hsNormSqBarycenter (2 * s + 4) f := by
  classical
  rw [← evenZeroSphereSlice_mass_eq f]
  have hpoint (U : Fin (2 * s + 2) → Fin n) (i j : Fin n) :
      (evenZeroSphereSymSliceMatrix f U i j) ^ 2 ≤
        ((evenZeroSphereSliceMatrix f U i j) ^ 2 +
          (evenZeroSphereSliceMatrix f U j i) ^ 2) / 2 := by
    dsimp [evenZeroSphereSymSliceMatrix]
    nlinarith [sq_nonneg (evenZeroSphereSliceMatrix f U i j -
      evenZeroSphereSliceMatrix f U j i)]
  have hhalf (U : Fin (2 * s + 2) → Fin n) :
      (∑ i : Fin n, ∑ j : Fin n,
        ((evenZeroSphereSliceMatrix f U i j) ^ 2 +
          (evenZeroSphereSliceMatrix f U j i) ^ 2) / 2) =
        ∑ i : Fin n, ∑ j : Fin n,
          (evenZeroSphereSliceMatrix f U i j) ^ 2 := by
    have hsw :
        (∑ i : Fin n, ∑ j : Fin n,
          (evenZeroSphereSliceMatrix f U j i) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n,
          (evenZeroSphereSliceMatrix f U i j) ^ 2 := by
      rw [Finset.sum_comm]
    calc
      (∑ i : Fin n, ∑ j : Fin n,
          ((evenZeroSphereSliceMatrix f U i j) ^ 2 +
            (evenZeroSphereSliceMatrix f U j i) ^ 2) / 2) =
          ((∑ i : Fin n, ∑ j : Fin n,
              (evenZeroSphereSliceMatrix f U i j) ^ 2) +
            (∑ i : Fin n, ∑ j : Fin n,
              (evenZeroSphereSliceMatrix f U j i) ^ 2)) / 2 := by
        simp only [div_eq_mul_inv, add_mul, Finset.sum_add_distrib,
          Finset.sum_mul]
      _ = ∑ i : Fin n, ∑ j : Fin n,
          (evenZeroSphereSliceMatrix f U i j) ^ 2 := by
        rw [hsw]
        ring
  calc
    (∑ U : Fin (2 * s + 2) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
        (evenZeroSphereSymSliceMatrix f U i j) ^ 2) ≤
        ∑ U : Fin (2 * s + 2) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
          ((evenZeroSphereSliceMatrix f U i j) ^ 2 +
            (evenZeroSphereSliceMatrix f U j i) ^ 2) / 2 := by
      refine Finset.sum_le_sum fun U _ => ?_
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact hpoint U i j
    _ = ∑ U : Fin (2 * s + 2) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
        (evenZeroSphereSliceMatrix f U i j) ^ 2 := by
      apply Finset.sum_congr rfl
      intro U hU
      exact hhalf U

lemma evenZeroSphereTrace_mass_eq {n s : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) :
    ∑ U : Fin (2 * s + 2) → Fin n,
      (∑ i : Fin n, evenZeroSphereSymSliceMatrix f U i i) ^ 2 =
      (2 * (s : ℝ) + 2) ^ 2 * hsNormSqBarycenter (2 * s + 2) f := by
  have hdiag (U : Fin (2 * s + 2) → Fin n) (i : Fin n) :
      evenZeroSphereSymSliceMatrix f U i i =
        barycenter (2 * s + 4) f
          (Fin.cons i (Fin.cons i U) : Fin (2 * s + 4) → Fin n) := by
    dsimp [evenZeroSphereSymSliceMatrix, evenZeroSphereSliceMatrix]
    ring
  simp_rw [hdiag]
  have htrace (U : Fin (2 * s + 2) → Fin n) :
      ∑ i : Fin n, barycenter (2 * s + 4) f
          (Fin.cons i (Fin.cons i U) : Fin (2 * s + 4) → Fin n) =
        -(2 * (s : ℝ) + 2) * barycenter (2 * s + 2) f U := by
    simpa using (sum_barycenter_cons_diag_eq_neg_mul (k := 2 * s + 2)
      hn hf hhom U)
  simp_rw [htrace]
  unfold hsNormSqBarycenter
  simp only [neg_mul, neg_sq, mul_pow]
  rw [Finset.mul_sum]

lemma evenZeroSphere_integrable_sq_matrix_quadratic_general {n : ℕ} (hn : 0 < n)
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
  have hterm (i j : Fin n) : ‖M i j * θ i * θ j‖ ≤ ‖M i j‖ := by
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

set_option maxHeartbeats 4000000 in
lemma evenZeroSphere_integral_prod_sq_le {n s : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫ θ : Fin n → ℝ,
      (∑ I : Fin (2 * s + 4) → Fin n,
        barycenter (2 * s + 4) f I * ∏ j : Fin (2 * s + 4), θ (I j)) ^ 2
        ∂(sphereLaw n) ≤
      (∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
        (2 * hsNormSqBarycenter (2 * s + 4) f +
          (2 * (s : ℝ) + 2) ^ 2 * hsNormSqBarycenter (2 * s + 2) f) := by
  let c : ℝ := (∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ U : Fin (2 * s + 2) → Fin n,
      (∑ i : Fin n, ∑ j : Fin n,
        evenZeroSphereSymSliceMatrix f U i j * θ i * θ j) ^ 2
  have hquad (U : Fin (2 * s + 2) → Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        (∑ i : Fin n, ∑ j : Fin n,
          evenZeroSphereSymSliceMatrix f U i j * θ i * θ j) ^ 2)
        (sphereLaw n) :=
    evenZeroSphere_integrable_sq_matrix_quadratic_general hn
      (evenZeroSphereSymSliceMatrix f U)
  have hg : Integrable g (sphereLaw n) := by
    dsimp [g]
    apply MeasureTheory.integrable_finsetSum (s := Finset.univ)
    intro U hU
    exact hquad U
  have hPmeas : Measurable (fun θ : Fin n → ℝ =>
      (∑ I : Fin (2 * s + 4) → Fin n,
        barycenter (2 * s + 4) f I * ∏ j : Fin (2 * s + 4), θ (I j)) ^ 2) := by
    fun_prop
  have hpoint :
      (fun θ : Fin n → ℝ =>
        (∑ I : Fin (2 * s + 4) → Fin n,
          barycenter (2 * s + 4) f I * ∏ j : Fin (2 * s + 4), θ (I j)) ^ 2) ≤ᵐ[
            sphereLaw n] fun θ => g θ := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    exact evenZeroSphereAggregate_sq_le f θ hθ
  have hleft : Integrable (fun θ : Fin n → ℝ =>
      (∑ I : Fin (2 * s + 4) → Fin n,
        barycenter (2 * s + 4) f I * ∏ j : Fin (2 * s + 4), θ (I j)) ^ 2)
      (sphereLaw n) := by
    apply hg.mono' hPmeas.aestronglyMeasurable
    filter_upwards [hpoint] with θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hθ
  have hquad_eq (U : Fin (2 * s + 2) → Fin n) :
      ∫ θ : Fin n → ℝ,
          (∑ i : Fin n, ∑ j : Fin n,
            evenZeroSphereSymSliceMatrix f U i j * θ i * θ j) ^ 2
          ∂(sphereLaw n) =
        c * (2 * (∑ i : Fin n, ∑ j : Fin n,
            (evenZeroSphereSymSliceMatrix f U i j) ^ 2) +
          (∑ i : Fin n, evenZeroSphereSymSliceMatrix f U i i) ^ 2) := by
    dsimp [c]
    exact integral_sq_quadraticForm_sphereLaw hn
      (evenZeroSphereSymSliceMatrix f U)
      (evenZeroSphereSymSliceMatrix_isSymm f U) r
  have hswapint :
      ∫ θ : Fin n → ℝ, g θ ∂(sphereLaw n) =
        ∑ U : Fin (2 * s + 2) → Fin n,
          c * (2 * (∑ i : Fin n, ∑ j : Fin n,
              (evenZeroSphereSymSliceMatrix f U i j) ^ 2) +
            (∑ i : Fin n, evenZeroSphereSymSliceMatrix f U i i) ^ 2) := by
    dsimp [g]
    rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
      (hf := fun U _ => hquad U)]
    apply Finset.sum_congr rfl
    intro U hU
    exact hquad_eq U
  have hmass_le :
      (∑ U : Fin (2 * s + 2) → Fin n,
        (2 * (∑ i : Fin n, ∑ j : Fin n,
          (evenZeroSphereSymSliceMatrix f U i j) ^ 2) +
            (∑ i : Fin n, evenZeroSphereSymSliceMatrix f U i i) ^ 2)) ≤
        2 * hsNormSqBarycenter (2 * s + 4) f +
          (2 * (s : ℝ) + 2) ^ 2 * hsNormSqBarycenter (2 * s + 2) f := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (evenZeroSphereSym_mass_le f) (by positivity))
      (le_of_eq (evenZeroSphereTrace_mass_eq hn f hf hhom))
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity
  calc
    ∫ θ : Fin n → ℝ,
        (∑ I : Fin (2 * s + 4) → Fin n,
          barycenter (2 * s + 4) f I * ∏ j : Fin (2 * s + 4), θ (I j)) ^ 2
          ∂(sphereLaw n) ≤ ∫ θ : Fin n → ℝ, g θ ∂(sphereLaw n) :=
      integral_mono_ae hleft hg hpoint
    _ = c * ∑ U : Fin (2 * s + 2) → Fin n,
          (2 * (∑ i : Fin n, ∑ j : Fin n,
              (evenZeroSphereSymSliceMatrix f U i j) ^ 2) +
            (∑ i : Fin n, evenZeroSphereSymSliceMatrix f U i i) ^ 2) := by
      rw [hswapint]
      rw [Finset.mul_sum]
    _ ≤ c * (2 * hsNormSqBarycenter (2 * s + 4) f +
          (2 * (s : ℝ) + 2) ^ 2 * hsNormSqBarycenter (2 * s + 2) f) :=
      mul_le_mul_of_nonneg_left hmass_le hc
    _ = _ := by rfl

lemma evenZeroSphere_integrable_prod_sq {n k : ℕ} (hn : 0 < n)
    (b : (Fin k → Fin n) → ℝ) :
    Integrable (fun θ : Fin n → ℝ =>
      (∑ I : Fin k → Fin n, b I * ∏ j : Fin k, θ (I j)) ^ 2)
      (sphereLaw n) := by
  have hmeas : Measurable (fun θ : Fin n → ℝ =>
      (∑ I : Fin k → Fin n, b I * ∏ j : Fin k, θ (I j)) ^ 2) := by
    fun_prop
  refine integrable_of_ae_bound
    (C := (∑ I : Fin k → Fin n, ‖b I‖) ^ 2) hmeas ?_
  filter_upwards [ae_abs_le_one_sphereLaw hn] with θ hθ
  have hprod (I : Fin k → Fin n) :
      ‖∏ j : Fin k, θ (I j)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, Finset.abs_prod]
    apply Finset.prod_le_one₀
    · intro j hj
      exact abs_nonneg _
    · intro j hj
      exact hθ (I j)
  have hterm (I : Fin k → Fin n) :
      ‖b I * ∏ j : Fin k, θ (I j)‖ ≤ ‖b I‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hprod I)
  calc
    ‖(∑ I : Fin k → Fin n, b I * ∏ j : Fin k, θ (I j)) ^ 2‖ =
        ‖∑ I : Fin k → Fin n, b I * ∏ j : Fin k, θ (I j)‖ ^ 2 := by
      rw [norm_pow]
    _ ≤ (∑ I : Fin k → Fin n,
        ‖b I * ∏ j : Fin k, θ (I j)‖) ^ 2 := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ (∑ I : Fin k → Fin n, ‖b I‖) ^ 2 := by
      gcongr with I hI
      exact hterm I

/-- The constant in the target-level-zero bound at even source degree `2*s+4`:
`((2s+4)!⁻¹ c_{s+2})² (2 (2s+4)! + (2s+2)² (2s+2)!)`, where
`c_{s+2} = normalEvenHermiteCoeff (s+2)`. -/
def evenZeroLowerConst (s : ℕ) : ℝ :=
  ((Nat.factorial (2 * s + 4) : ℝ)⁻¹ * normalEvenHermiteCoeff (s + 2)) ^ 2 *
    (2 * (Nat.factorial (2 * s + 4) : ℝ) +
      (2 * (s : ℝ) + 2) ^ 2 * (Nat.factorial (2 * s + 2) : ℝ))

set_option maxHeartbeats 4000000 in
/-- The sphere bound for `evenZeroProjectionForm`: its sphere average is at most
`evenZeroLowerConst s / (n (n+2)) · ‖f‖₂²` for a `0`-homogeneous `f ∈ L²(γⁿ)`. -/
lemma lintegral_evenZeroProjectionForm_sphere_le {n s : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫⁻ θ, ENNReal.ofReal
        (evenZeroProjectionForm (barycenter (2 * s + 4) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) ≤
      ENNReal.ofReal
        (evenZeroLowerConst s /
          ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
  let a : ℝ := (Nat.factorial (2 * s + 4) : ℝ)⁻¹ *
    normalEvenHermiteCoeff (s + 2)
  let pVal : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ I : Fin (2 * s + 4) → Fin n,
      barycenter (2 * s + 4) f I * ∏ j : Fin (2 * s + 4), θ (I j)
  have hPint := evenZeroSphere_integrable_prod_sq hn
    (fun I : Fin (2 * s + 4) → Fin n => barycenter (2 * s + 4) f I)
  have hscaled : Integrable (fun θ : Fin n → ℝ => a ^ 2 * (pVal θ) ^ 2)
      (sphereLaw n) := by
    simpa [pVal] using hPint.const_mul (a ^ 2)
  have hnonneg : 0 ≤ᵐ[(sphereLaw n)] fun θ : Fin n → ℝ =>
      a ^ 2 * (pVal θ) ^ 2 := by
    filter_upwards [] with θ
    positivity
  have hproj (θ : Fin n → ℝ) :
      evenZeroProjectionForm (barycenter (2 * s + 4) f)
          (projPerpMatrix θ) = a ^ 2 * (pVal θ) ^ 2 := by
    rw [evenZeroProjectionForm_projPerpMatrix]
    dsimp [a, pVal]
    ring
  have hbound := evenZeroSphere_integral_prod_sq_le (s := s) hn f hf hhom r
  have hleft :
      ∫⁻ θ, ENNReal.ofReal
          (evenZeroProjectionForm (barycenter (2 * s + 4) f)
            (projPerpMatrix θ)) ∂(sphereLaw n) =
        ENNReal.ofReal (∫ θ, a ^ 2 * (pVal θ) ^ 2 ∂(sphereLaw n)) := by
    calc
      ∫⁻ θ, ENNReal.ofReal
          (evenZeroProjectionForm (barycenter (2 * s + 4) f)
            (projPerpMatrix θ)) ∂(sphereLaw n) =
          ∫⁻ θ, ENNReal.ofReal (a ^ 2 * (pVal θ) ^ 2) ∂(sphereLaw n) := by
            apply MeasureTheory.lintegral_congr_ae
            filter_upwards [] with θ
            rw [hproj]
      _ = ENNReal.ofReal (∫ θ, a ^ 2 * (pVal θ) ^ 2 ∂(sphereLaw n)) :=
        (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hscaled hnonneg).symm
  rw [hleft, MeasureTheory.integral_const_mul]
  have ha : 0 ≤ a ^ 2 := sq_nonneg _
  calc
    ENNReal.ofReal (a ^ 2 * ∫ θ, (pVal θ) ^ 2 ∂(sphereLaw n)) ≤
        ENNReal.ofReal (a ^ 2 *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
            (2 * hsNormSqBarycenter (2 * s + 4) f +
              (2 * (s : ℝ) + 2) ^ 2 * hsNormSqBarycenter (2 * s + 2) f))) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left hbound ha
    _ ≤ ENNReal.ofReal
        (evenZeroLowerConst s /
          ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
      apply ENNReal.ofReal_le_ofReal
      rw [integral_pow_four_sphereLaw hn r]
      set N : ℝ := ‖hf.toLp f‖ ^ 2 with hN
      set D : ℝ := (n : ℝ) * ((n : ℝ) + 2) with hD
      have hDpos : 0 < D := by
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        rw [hD]
        positivity
      have hA := hsNormSqBarycenter_le_factorial (k := 2 * s + 4) f hf
      have hB := hsNormSqBarycenter_le_factorial (k := 2 * s + 2) f hf
      have hstep :
          2 * hsNormSqBarycenter (2 * s + 4) f +
              (2 * (s : ℝ) + 2) ^ 2 * hsNormSqBarycenter (2 * s + 2) f ≤
            (2 * (Nat.factorial (2 * s + 4) : ℝ) +
              (2 * (s : ℝ) + 2) ^ 2 *
                (Nat.factorial (2 * s + 2) : ℝ)) * N := by
        have hq : (0 : ℝ) ≤ (2 * (s : ℝ) + 2) ^ 2 := sq_nonneg _
        calc
          2 * hsNormSqBarycenter (2 * s + 4) f +
              (2 * (s : ℝ) + 2) ^ 2 * hsNormSqBarycenter (2 * s + 2) f ≤
              2 * ((Nat.factorial (2 * s + 4) : ℝ) * N) +
                (2 * (s : ℝ) + 2) ^ 2 *
                  ((Nat.factorial (2 * s + 2) : ℝ) * N) :=
            add_le_add (by linarith) (mul_le_mul_of_nonneg_left hB hq)
          _ = (2 * (Nat.factorial (2 * s + 4) : ℝ) +
              (2 * (s : ℝ) + 2) ^ 2 *
                (Nat.factorial (2 * s + 2) : ℝ)) * N := by ring
      have hfour : (3 / D) / 3 = D⁻¹ := by
        field_simp
      rw [hfour]
      have hfinal :
          a ^ 2 * (D⁻¹ *
            (2 * hsNormSqBarycenter (2 * s + 4) f +
              (2 * (s : ℝ) + 2) ^ 2 * hsNormSqBarycenter (2 * s + 2) f)) ≤
          a ^ 2 * (D⁻¹ *
            ((2 * (Nat.factorial (2 * s + 4) : ℝ) +
              (2 * (s : ℝ) + 2) ^ 2 *
                (Nat.factorial (2 * s + 2) : ℝ)) * N)) := by
        have hDinv : (0 : ℝ) ≤ D⁻¹ := le_of_lt (inv_pos.2 hDpos)
        refine mul_le_mul_of_nonneg_left ?_ ha
        refine mul_le_mul_of_nonneg_left ?_ hDinv
        exact hstep
      refine hfinal.trans (le_of_eq ?_)
      dsimp [evenZeroLowerConst, a, D, N]
      field_simp [hDpos.ne']

/-- Target level zero at even source degree `2*s+4`: for a uniform frame law and a
`0`-homogeneous `f ∈ L²(γⁿ)`, the frame average of the squared level-zero part of
`levelDefect (2*s+4) f A` is at most `evenZeroLowerConst s / (n (n+2)) · ‖f‖₂²`. -/
theorem lintegral_levelProjL2_zero_even_frame_le {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) (s : ℕ) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 0
          (levelDefect (2 * s + 4) f A (hres A))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal
        (evenZeroLowerConst s /
          ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
  have hn : 0 < n := by omega
  rw [lintegral_levelProjL2_zero_even_frame_eq_sphere hmn ν hν f hres]
  exact lintegral_evenZeroProjectionForm_sphere_le hn f hf hhom ⟨0, hn⟩

end
end UniqueGames.EldanMoshkovitz
