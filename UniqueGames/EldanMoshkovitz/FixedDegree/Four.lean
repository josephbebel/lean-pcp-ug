import Gaussian.Borell.BivariateIBP.Arithmetic
import UniqueGames.EldanMoshkovitz.FixedDegree.Two
import UniqueGames.EldanMoshkovitz.LowerLeakage.General

/-!
# Source degree four: the lower leakage

Part of §6 of Eldan–Moshkovitz (ECCC TR20-093), source degree `k = 4`.  The restriction of the
degree-four Hermite part is an even polynomial, so its odd target levels vanish, and the lower
aggregate `∑_{r<4} ‖(levelDefect 4 f A)^{=r}‖²` consists of the target levels `0` and `2`.
The frame average of the level-zero term is at most `(7/8) / (n (n+2)) · ‖f‖₂²`
(`lintegral_lower_level_four_zero_frame_le`), that of the level-two term at most
`7 / (n (n+2)) · ‖f‖₂²` (`lintegral_lower_level_four_two_frame_le`), and
`lintegral_lower_level_four_frame_le` adds them.
-/

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian.Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

lemma mvEval_levelTruncMv_neg_of_even {n k : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hk : Even k) (x : Fin n → ℝ) :
    mvEval (levelTruncMv (n := n) k f) (-x) =
      mvEval (levelTruncMv (n := n) k f) x := by
  classical
  rw [mvEval_levelTruncMv]
  change (∑ α ∈ levelMultiIndexFinset n k,
      Gaussian.hermiteCoeff (n := n) f α * Gaussian.hermiteNormalizedMulti (n := n) α (-x)) =
    ∑ α ∈ levelMultiIndexFinset n k,
      Gaussian.hermiteCoeff (n := n) f α * Gaussian.hermiteNormalizedMulti (n := n) α x
  refine Finset.sum_congr rfl ?_
  intro α hα
  rw [hermiteNormalizedMulti_neg]
  have hdeg : Gaussian.multiDegree (n := n) α = k :=
    mem_levelMultiIndexFinset_iff.1 hα
  rw [hdeg, hk.neg_one_pow]
  ring

lemma mvEval_restrictPoly_levelTruncMv_even {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ)
    (hk : Even k) (x : Fin m → ℝ) :
    mvEval (restrictPoly A (levelTruncMv (n := n) k f)) (-x) =
      mvEval (restrictPoly A (levelTruncMv (n := n) k f)) x := by
  rw [mvEval_restrictPoly]
  change mvEval (levelTruncMv (n := n) k f) (embed A (-x)) =
    mvEval (levelTruncMv (n := n) k f) (embed A x)
  rw [embed_neg_of_linear]
  exact mvEval_levelTruncMv_neg_of_even f hk (embed A x)

/-! ## The degree-four entry recursion -/

lemma hermiteTensorEntry_four_rec {n : ℕ} (x : Fin n → ℝ) (I : Fin 4 → Fin n) :
    hermiteTensorEntry x I =
      x (I 0) * hermiteTensorEntry x (Fin.tail I)
        - ∑ j : Fin 3,
            (if (Fin.tail I) j = I 0 then 1 else 0) *
              hermiteTensorEntry x (Fin.removeNth j (Fin.tail I)) := by
  let z : Fin 4 → Fin n → ℝ := fun j i => if i = I j then 1 else 0
  have hz : hermiteTensorForm x z = hermiteTensorEntry x I := by
    exact hermiteTensorForm_basis x I
  have hrec := hermiteTensorForm_succ_succ (k := 2) x z
  calc
    hermiteTensorEntry x I = hermiteTensorForm x z := hz.symm
    _ = (x ⬝ᵥ z 0) * hermiteTensorForm x (Fin.tail z)
        - ∑ j : Fin 3, (z 0 ⬝ᵥ z j.succ)
            * hermiteTensorForm x (Fin.removeNth j (Fin.tail z)) := hrec
    _ = _ := by
      have htail : Fin.tail z =
          (fun j : Fin 3 => fun i : Fin n => if i = (Fin.tail I) j then 1 else 0) := by
        funext j i
        rfl
      have hremove (j : Fin 3) : Fin.removeNth j (Fin.tail z) =
          (fun l : Fin 2 => fun i : Fin n =>
            if i = (Fin.removeNth j (Fin.tail I)) l then 1 else 0) := by
        funext l i
        rfl
      simp_rw [hremove]
      rw [htail, hermiteTensorForm_basis]
      simp_rw [hermiteTensorForm_basis]
      simp [z, dotProduct, Fin.sum_univ_three, Fin.tail]
      split_ifs <;> simp_all

/-! ## The constant coefficient of the restricted degree-four source -/

set_option maxHeartbeats 2000000 in
lemma integral_hermiteTensorEntry_four {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin 4 → Fin n) :
    ∫ y : Fin m → ℝ, hermiteTensorEntry (embed A y) I ∂(gaussianPi m) =
      (∑ a : Fin m, A a (I 0) * A a ((Fin.tail I) 0)) *
          ((∑ r : Fin m, A r ((Fin.tail I) 1) * A r ((Fin.tail I) 2)) -
            (if (Fin.tail I) 1 = (Fin.tail I) 2 then 1 else 0)) +
        (∑ a : Fin m, A a (I 0) * A a ((Fin.tail I) 1)) *
          ((∑ r : Fin m, A r ((Fin.tail I) 0) * A r ((Fin.tail I) 2)) -
            (if (Fin.tail I) 0 = (Fin.tail I) 2 then 1 else 0)) +
        (∑ a : Fin m, A a (I 0) * A a ((Fin.tail I) 2)) *
          ((∑ r : Fin m, A r ((Fin.tail I) 0) * A r ((Fin.tail I) 1)) -
            (if (Fin.tail I) 0 = (Fin.tail I) 1 then 1 else 0)) -
        ∑ j : Fin 3, (if (Fin.tail I) j = I 0 then 1 else 0) *
          ((∑ r : Fin m, A r ((Fin.removeNth j (Fin.tail I)) 0) *
              A r ((Fin.removeNth j (Fin.tail I)) 1)) -
            (if (Fin.removeNth j (Fin.tail I)) 0 =
                (Fin.removeNth j (Fin.tail I)) 1 then 1 else 0)) := by
  have hpoly_mem : ∀ (k : ℕ) (J : Fin k → Fin n),
      MemLp (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) 2
        (gaussianPi m) := by
    intro k J
    have hmem := memLp_mvEval (restrictPoly A (hermiteMv (multIdx J)))
    have hfun :
        (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) =
          mvEval (restrictPoly A (hermiteMv (multIdx J))) := by
      funext y
      rw [mvEval_restrictPoly]
      simpa [hermiteTensorEntry] using
        (congrFun (mvEval_hermiteMv (n := n) (multIdx J)) (embed A y)).symm
    rw [hfun]
    exact hmem
  have hembed_mem : ∀ i : Fin n,
      MemLp (fun y : Fin m → ℝ => (embed A y) i) 2 (gaussianPi m) := by
    intro i
    have hfun :
        (fun y : Fin m → ℝ => (embed A y) i) =
          (fun y => Gaussian.linearFunctional (fun r : Fin m => A r i) y) := by
      funext y
      simp [embed, Gaussian.linearFunctional, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply]
    rw [hfun]
    exact (memLp_two_iff_integrable_sq
      (Gaussian.linearFunctional_measurable (fun r : Fin m => A r i)).aestronglyMeasurable).2
      (Gaussian.integrable_sq_linearFunctional (fun r : Fin m => A r i))
  have hy_mem : ∀ a : Fin m,
      MemLp (fun y : Fin m → ℝ => y a) 2 (gaussianPi m) := by
    intro a
    let c : Fin m → ℝ := fun r => if r = a then 1 else 0
    have hmem : MemLp (fun y : Fin m → ℝ => Gaussian.linearFunctional c y) 2
        (gaussianPi m) :=
      (memLp_two_iff_integrable_sq
        (Gaussian.linearFunctional_measurable c).aestronglyMeasurable).2
        (Gaussian.integrable_sq_linearFunctional c)
    have hfun : (fun y : Fin m → ℝ => Gaussian.linearFunctional c y) =
        (fun y => y a) := by
      funext y
      simp [c, Gaussian.linearFunctional]
    rw [← hfun]
    exact hmem
  have hfirst_int : Integrable
      (fun y : Fin m → ℝ => (embed A y) (I 0) *
        hermiteTensorEntry (embed A y) (Fin.tail I)) (gaussianPi m) := by
    exact (hembed_mem (I 0)).integrable_mul (hpoly_mem 3 (Fin.tail I))
  have hsum_int : Integrable
      (fun y : Fin m → ℝ => ∑ j : Fin 3,
        (if (Fin.tail I) j = I 0 then 1 else 0) *
          hermiteTensorEntry (embed A y)
            (Fin.removeNth j (Fin.tail I))) (gaussianPi m) := by
    exact integrable_finsetSum _ (fun j _ =>
      (hpoly_mem 2 (Fin.removeNth j (Fin.tail I))).integrable (by norm_num) |>.const_mul _)
  have hfirst_eval :
      ∫ y : Fin m → ℝ, (embed A y) (I 0) *
          hermiteTensorEntry (embed A y) (Fin.tail I) ∂(gaussianPi m) =
        ∑ a : Fin m, A a (I 0) * (
          A a ((Fin.tail I) 0) *
              ((∑ r : Fin m, A r ((Fin.tail I) 1) * A r ((Fin.tail I) 2)) -
                (if (Fin.tail I) 1 = (Fin.tail I) 2 then 1 else 0)) +
          A a ((Fin.tail I) 1) *
              ((∑ r : Fin m, A r ((Fin.tail I) 0) * A r ((Fin.tail I) 2)) -
                (if (Fin.tail I) 0 = (Fin.tail I) 2 then 1 else 0)) +
          A a ((Fin.tail I) 2) *
              ((∑ r : Fin m, A r ((Fin.tail I) 0) * A r ((Fin.tail I) 1)) -
                (if (Fin.tail I) 0 = (Fin.tail I) 1 then 1 else 0))) := by
    have hpoint :
        (fun y : Fin m → ℝ => (embed A y) (I 0) *
          hermiteTensorEntry (embed A y) (Fin.tail I)) =
          (fun y : Fin m → ℝ => ∑ a : Fin m, A a (I 0) *
            (hermiteTensorEntry (embed A y) (Fin.tail I) * y a)) := by
      funext y
      rw [embed_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    rw [hpoint, integral_finsetSum]
    · simp_rw [integral_const_mul]
      simp_rw [integral_hermiteTensorEntry_three_mul_coord_eq_covariance]
    · intro a ha
      exact (hpoly_mem 3 (Fin.tail I)).integrable_mul (hy_mem a) |>.const_mul _
  have hsum_eval :
      ∫ y : Fin m → ℝ, ∑ j : Fin 3,
        (if (Fin.tail I) j = I 0 then 1 else 0) *
          hermiteTensorEntry (embed A y) (Fin.removeNth j (Fin.tail I))
          ∂(gaussianPi m) =
        ∑ j : Fin 3, (if (Fin.tail I) j = I 0 then 1 else 0) *
          ((∑ r : Fin m, A r ((Fin.removeNth j (Fin.tail I)) 0) *
              A r ((Fin.removeNth j (Fin.tail I)) 1)) -
            (if (Fin.removeNth j (Fin.tail I)) 0 =
                (Fin.removeNth j (Fin.tail I)) 1 then 1 else 0)) := by
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul, integral_hermiteTensorEntry_embed_two]
    · intro j hj
      exact (hpoly_mem 2 (Fin.removeNth j (Fin.tail I))).integrable (by norm_num) |>.const_mul _
  have hrec_point :
      (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) I) =
        (fun y => (embed A y) (I 0) *
          hermiteTensorEntry (embed A y) (Fin.tail I) -
            ∑ j : Fin 3, (if (Fin.tail I) j = I 0 then 1 else 0) *
              hermiteTensorEntry (embed A y)
                (Fin.removeNth j (Fin.tail I))) := by
    funext y
    exact hermiteTensorEntry_four_rec (embed A y) I
  rw [hrec_point, integral_sub hfirst_int hsum_int, hfirst_eval, hsum_eval]
  have hfactor (i j : Fin n) (c : ℝ) :
      (∑ a : Fin m, A a i * (A a j * c)) =
        (∑ a : Fin m, A a i * A a j) * c := by
    calc
      (∑ a : Fin m, A a i * (A a j * c)) =
          ∑ a : Fin m, (A a i * A a j) * c := by
            apply Finset.sum_congr rfl
            intro a ha
            ring
      _ = _ := by rw [Finset.sum_mul]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hfactor, hfactor, hfactor]

lemma hermiteCoeff_zero_restrictPoly_levelTruncMv_four {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ) :
    Gaussian.hermiteCoeff (n := m)
        (mvEval (restrictPoly A (levelTruncMv (n := n) 4 f)))
        (0 : Fin m → ℕ) =
      (Nat.factorial 4 : ℝ)⁻¹ *
        ∑ I : Fin 4 → Fin n, barycenter 4 f I *
          (∫ y : Fin m → ℝ,
            hermiteTensorEntry (embed A y) I ∂(gaussianPi m)) := by
  have hcoeff_zero :
      Gaussian.hermiteCoeff (n := m)
          (mvEval (restrictPoly A (levelTruncMv (n := n) 4 f)))
          (0 : Fin m → ℕ) =
        ∫ y : Fin m → ℝ,
          mvEval (restrictPoly A (levelTruncMv (n := n) 4 f)) y
            ∂(gaussianPi m) := by
    simp [Gaussian.hermiteCoeff, Gaussian.hermiteMulti_zero]
  rw [hcoeff_zero, ← tensorPolyOfBarycenter_eq_levelTruncMv f,
    mvEval_restrictPoly]
  change (∫ y : Fin m → ℝ,
      mvEval (tensorPolyOfBarycenter (barycenter 4 f)) (embed A y)
        ∂(gaussianPi m)) = _
  have hpoint :
      (fun y : Fin m → ℝ =>
        mvEval (tensorPolyOfBarycenter (barycenter 4 f)) (embed A y)) =
      (fun y : Fin m → ℝ =>
        (Nat.factorial 4 : ℝ)⁻¹ *
          ∑ I : Fin 4 → Fin n,
            barycenter 4 f I * hermiteTensorEntry (embed A y) I) := by
    funext y
    exact mvEval_tensorPolyOfBarycenter (barycenter 4 f) (embed A y)
  rw [hpoint, integral_const_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  · intro I hI
    have hmem := memLp_mvEval (restrictPoly A (hermiteMv (multIdx I)))
    have hfun :
        (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) I) =
          mvEval (restrictPoly A (hermiteMv (multIdx I))) := by
      funext y
      rw [mvEval_restrictPoly]
      simpa [hermiteTensorEntry] using
        (congrFun (mvEval_hermiteMv (n := n) (multIdx I)) (embed A y)).symm
    have hpoly_int : Integrable
        (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) I)
        (gaussianPi m) := by
      rw [hfun]
      exact hmem.integrable (by norm_num)
    exact hpoly_int.const_mul _

set_option maxHeartbeats 2000000 in
lemma integral_hermiteTensorEntry_four_of_normal
    {m n : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (I : Fin 4 → Fin n) :
    ∫ y : Fin m → ℝ, hermiteTensorEntry (embed A y) I ∂(gaussianPi m) =
      3 * θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3) := by
  have hmat : A.transpose * A = projPerpMatrix θ :=
    transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ
  have hentry (i j : Fin n) :
      (∑ r : Fin m, A r i * A r j) -
          (if i = j then 1 else 0) = -(θ i * θ j) := by
    have hmatI := congrFun (congrFun hmat i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at hmatI
    rw [hmatI]
    simp only [projPerpMatrix_apply]
    by_cases hij : i = j <;> simp [hij]
  have hentry_rev (i j : Fin n) :
      (∑ r : Fin m, A r i * A r j) -
          (if j = i then 1 else 0) = -(θ i * θ j) := by
    by_cases hij : i = j
    · subst j
      simpa using hentry i i
    · have hji : j ≠ i := by
        intro h
        exact hij h.symm
      simpa [hij, hji] using hentry i j
  have hs0 :
      ∑ r : Fin m, A r (I 0) * A r ((Fin.tail I) 0) =
        (if (Fin.tail I) 0 = I 0 then 1 else 0) -
          θ (I 0) * θ ((Fin.tail I) 0) := by
    have h := hentry_rev (I 0) ((Fin.tail I) 0)
    linarith
  have hs1 :
      ∑ r : Fin m, A r (I 0) * A r ((Fin.tail I) 1) =
        (if (Fin.tail I) 1 = I 0 then 1 else 0) -
          θ (I 0) * θ ((Fin.tail I) 1) := by
    have h := hentry_rev (I 0) ((Fin.tail I) 1)
    linarith
  have hs2 :
      ∑ r : Fin m, A r (I 0) * A r ((Fin.tail I) 2) =
        (if (Fin.tail I) 2 = I 0 then 1 else 0) -
          θ (I 0) * θ ((Fin.tail I) 2) := by
    have h := hentry_rev (I 0) ((Fin.tail I) 2)
    linarith
  rw [integral_hermiteTensorEntry_four, hs0, hs1, hs2]
  have hsucc : Fin.succAbove (2 : Fin 3) (1 : Fin 2) = (1 : Fin 3) := by
    decide
  have hsucc2 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := by
    decide
  simp [Fin.sum_univ_three, Fin.tail, Fin.removeNth, hsucc, hsucc2]
  have ht01_norm :
      ∑ r : Fin m, A r (I 2) * A r (I 3) =
        (if I 2 = I 3 then 1 else 0) - θ (I 2) * θ (I 3) := by
    have h := hentry (I 2) (I 3)
    linarith
  have ht02_norm :
      ∑ r : Fin m, A r (I 1) * A r (I 3) =
        (if I 1 = I 3 then 1 else 0) - θ (I 1) * θ (I 3) := by
    have h := hentry (I 1) (I 3)
    linarith
  have ht01_norm' :
      ∑ r : Fin m, A r (I 1) * A r (I 2) =
        (if I 1 = I 2 then 1 else 0) - θ (I 1) * θ (I 2) := by
    have h := hentry (I 1) (I 2)
    linarith
  rw [ht01_norm, ht02_norm, ht01_norm']
  by_cases h10 : I 1 = I 0 <;>
    by_cases h20 : I 2 = I 0 <;>
      by_cases h30 : I 3 = I 0 <;>
        by_cases h13 : I 1 = I 3 <;>
          simp [h10, h20, h30, h13] <;> ring

/-- The target-level-zero square of `(f^{=4})|_V` for a co-isometry `A` normal to the unit vector
`θ`: `((4!)⁻¹ ∑_I b_4(f)(I) · 3 θ(I 0) θ(I 1) θ(I 2) θ(I 3))²`. -/
lemma norm_sq_levelProjL2_zero_restrictPoly_levelTruncMv_four_of_normal
    {m n : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 0
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 4 f)))‖ ^ 2 =
      ((Nat.factorial 4 : ℝ)⁻¹ *
        ∑ I : Fin 4 → Fin n, barycenter 4 f I *
          (3 * θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))) ^ 2 := by
  rw [norm_sq_levelProjL2_zero_mvL2_eq_hermiteCoeff_zero,
    hermiteCoeff_zero_restrictPoly_levelTruncMv_four]
  simp_rw [integral_hermiteTensorEntry_four_of_normal hmn A hA hθ hAθ]

/-! ## The degree-four constant covariance form -/

/-- The Gaussian integral of the restricted fourth Hermite tensor entry `H^{(4)}(Aᵀ y)_I`, written
as a polynomial in the entries of `Pm = Aᵀ A`
(`integral_hermiteTensorEntry_four_eq_fourZeroLowerCovariance`). -/
def fourZeroLowerCovariance {n : ℕ}
    (Pm : Matrix (Fin n) (Fin n) ℝ) (I : Fin 4 → Fin n) : ℝ :=
  Pm (I 0) ((Fin.tail I) 0) *
      (Pm ((Fin.tail I) 1) ((Fin.tail I) 2) -
        (if (Fin.tail I) 1 = (Fin.tail I) 2 then 1 else 0)) +
    Pm (I 0) ((Fin.tail I) 1) *
      (Pm ((Fin.tail I) 0) ((Fin.tail I) 2) -
        (if (Fin.tail I) 0 = (Fin.tail I) 2 then 1 else 0)) +
    Pm (I 0) ((Fin.tail I) 2) *
      (Pm ((Fin.tail I) 0) ((Fin.tail I) 1) -
        (if (Fin.tail I) 0 = (Fin.tail I) 1 then 1 else 0)) -
    ∑ j : Fin 3, (if (Fin.tail I) j = I 0 then 1 else 0) *
      (Pm (Fin.removeNth j (Fin.tail I) 0)
          (Fin.removeNth j (Fin.tail I) 1) -
        (if (Fin.removeNth j (Fin.tail I) 0) =
            (Fin.removeNth j (Fin.tail I) 1) then 1 else 0)
      )

/-- The constant Hermite coefficient of the restricted degree-four part, as a function of
`Pm = Aᵀ A`: `(4!)⁻¹ ∑_I b I · fourZeroLowerCovariance Pm I`. -/
def fourZeroLowerProjectionCoefficient {n : ℕ}
    (b : (Fin 4 → Fin n) → ℝ) (Pm : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Nat.factorial 4 : ℝ)⁻¹ *
    ∑ I : Fin 4 → Fin n, b I * fourZeroLowerCovariance Pm I

/-- The square of `fourZeroLowerProjectionCoefficient`: the target-level-zero square as a function
of `Pm` alone. -/
def fourZeroLowerProjectionForm {n : ℕ}
    (b : (Fin 4 → Fin n) → ℝ) (Pm : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (fourZeroLowerProjectionCoefficient b Pm) ^ 2

lemma integral_hermiteTensorEntry_four_eq_fourZeroLowerCovariance {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin 4 → Fin n) :
    ∫ y : Fin m → ℝ, hermiteTensorEntry (embed A y) I ∂(gaussianPi m) =
      fourZeroLowerCovariance (A.transpose * A) I := by
  rw [integral_hermiteTensorEntry_four]
  have hmat (i j : Fin n) :
      (A.transpose * A) i j = ∑ r : Fin m, A r i * A r j := by
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  unfold fourZeroLowerCovariance
  simp_rw [hmat]

lemma hermiteCoeff_zero_restrictPoly_levelTruncMv_four_eq_fourZeroLowerProjectionCoefficient
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ) :
    Gaussian.hermiteCoeff (n := m)
        (mvEval (restrictPoly A (levelTruncMv (n := n) 4 f)))
        (0 : Fin m → ℕ) =
      fourZeroLowerProjectionCoefficient (barycenter 4 f) (A.transpose * A) := by
  rw [hermiteCoeff_zero_restrictPoly_levelTruncMv_four]
  unfold fourZeroLowerProjectionCoefficient
  simp_rw [integral_hermiteTensorEntry_four_eq_fourZeroLowerCovariance]

lemma measurable_fourZeroLowerProjectionForm {n : ℕ}
    (b : (Fin 4 → Fin n) → ℝ) :
    Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      fourZeroLowerProjectionForm b Pm) := by
  classical
  unfold fourZeroLowerProjectionForm fourZeroLowerProjectionCoefficient
  have hentry (i j : Fin n) :
      Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
        Pm i j) := measurable_matrix_entry i j
  have hsub (i j : Fin n) :
      Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
        Pm i j - (if i = j then 1 else 0)) := by
    by_cases hij : i = j
    · convert (measurable_matrix_entry i j).sub
        (measurable_const : Measurable
          (fun _ : Matrix (Fin n) (Fin n) ℝ => (1 : ℝ))) using 1
      funext Pm
      simp [hij]
    · simpa [hij] using measurable_matrix_entry i j
  have hsum : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      ∑ I : Fin 4 → Fin n, b I * fourZeroLowerCovariance Pm I) := by
    apply Finset.measurable_sum
    intro I hI
    have hcorr : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
        ∑ j : Fin 3, (if (Fin.tail I) j = I 0 then 1 else 0) *
          (Pm (Fin.removeNth j (Fin.tail I) 0)
              (Fin.removeNth j (Fin.tail I) 1) -
            (if (Fin.removeNth j (Fin.tail I) 0) =
                (Fin.removeNth j (Fin.tail I) 1) then 1 else 0))) := by
      apply Finset.measurable_sum
      intro j hj
      exact measurable_const.mul <|
        hsub (Fin.removeNth j (Fin.tail I) 0)
          (Fin.removeNth j (Fin.tail I) 1)
    have hcov : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
        fourZeroLowerCovariance Pm I) := by
      unfold fourZeroLowerCovariance
      exact
        ((((hentry (I 0) ((Fin.tail I) 0)).mul
            (hsub ((Fin.tail I) 1) ((Fin.tail I) 2))).add
          ((hentry (I 0) ((Fin.tail I) 1)).mul
            (hsub ((Fin.tail I) 0) ((Fin.tail I) 2)))).add
            ((hentry (I 0) ((Fin.tail I) 2)).mul
              (hsub ((Fin.tail I) 0) ((Fin.tail I) 1)))).sub hcorr
    exact measurable_const.mul hcov
  exact (measurable_const.mul hsum).pow_const 2

lemma fourZeroLowerCovariance_projPerpMatrix {n : ℕ}
    (θ : Fin n → ℝ) (I : Fin 4 → Fin n) :
    fourZeroLowerCovariance (projPerpMatrix θ) I =
      3 * θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3) := by
  have hsub (i j : Fin n) :
      projPerpMatrix θ i j - (if i = j then 1 else 0) =
        -(θ i * θ j) := by
    rw [projPerpMatrix_apply]
    ring
  have hs0 : projPerpMatrix θ (I 0) ((Fin.tail I) 0) =
      (if (Fin.tail I) 0 = I 0 then 1 else 0) -
        θ (I 0) * θ ((Fin.tail I) 0) := by
    rw [projPerpMatrix_apply]
    by_cases h : (Fin.tail I) 0 = I 0
    · have h' : I 0 = (Fin.tail I) 0 := h.symm
      rw [ite_eq_left h', ite_eq_left h]
    · have h' : I 0 ≠ (Fin.tail I) 0 := Ne.symm h
      rw [ite_eq_right h', ite_eq_right h]
  have hs1 : projPerpMatrix θ (I 0) ((Fin.tail I) 1) =
      (if (Fin.tail I) 1 = I 0 then 1 else 0) -
        θ (I 0) * θ ((Fin.tail I) 1) := by
    rw [projPerpMatrix_apply]
    by_cases h : (Fin.tail I) 1 = I 0
    · have h' : I 0 = (Fin.tail I) 1 := h.symm
      rw [ite_eq_left h', ite_eq_left h]
    · have h' : I 0 ≠ (Fin.tail I) 1 := Ne.symm h
      rw [ite_eq_right h', ite_eq_right h]
  have hs2 : projPerpMatrix θ (I 0) ((Fin.tail I) 2) =
      (if (Fin.tail I) 2 = I 0 then 1 else 0) -
        θ (I 0) * θ ((Fin.tail I) 2) := by
    rw [projPerpMatrix_apply]
    by_cases h : (Fin.tail I) 2 = I 0
    · have h' : I 0 = (Fin.tail I) 2 := h.symm
      rw [ite_eq_left h', ite_eq_left h]
    · have h' : I 0 ≠ (Fin.tail I) 2 := Ne.symm h
      rw [ite_eq_right h', ite_eq_right h]
  unfold fourZeroLowerCovariance
  rw [hs0, hs1, hs2]
  simp_rw [hsub]
  have hsucc : Fin.succAbove (2 : Fin 3) (1 : Fin 2) = (1 : Fin 3) := by
    decide
  have hsucc2 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := by
    decide
  simp [Fin.sum_univ_three, Fin.tail, Fin.removeNth, hsucc, hsucc2]
  by_cases h10 : I 1 = I 0 <;>
    by_cases h20 : I 2 = I 0 <;>
      by_cases h30 : I 3 = I 0 <;>
        by_cases h13 : I 1 = I 3 <;>
          simp [h10, h20, h30, h13] <;> ring

lemma fourZeroLowerProjectionCoefficient_projPerpMatrix {n : ℕ}
    (b : (Fin 4 → Fin n) → ℝ) (θ : Fin n → ℝ) :
    fourZeroLowerProjectionCoefficient b (projPerpMatrix θ) =
      (Nat.factorial 4 : ℝ)⁻¹ *
        ∑ I : Fin 4 → Fin n, b I *
          (3 * θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3)) := by
  unfold fourZeroLowerProjectionCoefficient
  simp_rw [fourZeroLowerCovariance_projPerpMatrix]

lemma fourZeroLowerProjectionForm_projPerpMatrix {n : ℕ}
    (b : (Fin 4 → Fin n) → ℝ) (θ : Fin n → ℝ) :
    fourZeroLowerProjectionForm b (projPerpMatrix θ) =
      ((Nat.factorial 4 : ℝ)⁻¹ *
        ∑ I : Fin 4 → Fin n, b I *
          (3 * θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))) ^ 2 := by
  unfold fourZeroLowerProjectionForm
  rw [fourZeroLowerProjectionCoefficient_projPerpMatrix]

/-- Frame to sphere at source degree four, target level zero: the frame average of the squared
level-zero part of `levelDefect 4 f A` is the sphere average of
`((4!)⁻¹ ∑_I b_4(f)(I) · 3 θ(I 0) θ(I 1) θ(I 2) θ(I 3))²`. -/
theorem lintegral_lower_level_four_zero_frame_eq_sphere {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (gaussianPi m)) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 0 (levelDefect 4 f A (hres A))‖ ^ 2) ∂ν =
      ∫⁻ θ, ENNReal.ofReal
        (((Nat.factorial 4 : ℝ)⁻¹ *
          ∑ I : Fin 4 → Fin n, barycenter 4 f I *
            (3 * θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))) ^ 2)
        ∂(sphereLaw n) := by
  have hmeas : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      ENNReal.ofReal (fourZeroLowerProjectionForm (barycenter 4 f) Pm)) :=
    (measurable_fourZeroLowerProjectionForm (barycenter 4 f)).ennreal_ofReal
  have hae : ∀ᵐ A ∂ν,
      ENNReal.ofReal
          (‖levelProjL2 (n := m) 0 (levelDefect 4 f A (hres A))‖ ^ 2) =
        ENNReal.ofReal
          (fourZeroLowerProjectionForm (barycenter 4 f) (A.transpose * A)) := by
    filter_upwards [hν.coisometry] with A hA
    obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
    have hfixed := norm_sq_levelProjL2_zero_restrictPoly_levelTruncMv_four_of_normal
      hmn A hA hθ hAθ f
    have hmat : A.transpose * A = projPerpMatrix θ :=
      transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ
    rw [levelProjL2_levelDefect_of_lt (by omega) f A (hres A), norm_neg, hfixed]
    rw [← fourZeroLowerProjectionForm_projPerpMatrix (barycenter 4 f) θ, ← hmat]
  calc
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 0 (levelDefect 4 f A (hres A))‖ ^ 2) ∂ν =
      ∫⁻ A, ENNReal.ofReal
        (fourZeroLowerProjectionForm (barycenter 4 f) (A.transpose * A)) ∂ν :=
      lintegral_congr_ae hae
    _ = ∫⁻ θ, ENNReal.ofReal
        (fourZeroLowerProjectionForm (barycenter 4 f) (projPerpMatrix θ))
          ∂(sphereLaw n) :=
      lintegral_comp_transpose_mul_self hmn ν hν hmeas
    _ = ∫⁻ θ, ENNReal.ofReal
        (((Nat.factorial 4 : ℝ)⁻¹ *
          ∑ I : Fin 4 → Fin n, barycenter 4 f I *
            (3 * θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))) ^ 2)
          ∂(sphereLaw n) := by
      apply lintegral_congr
      intro θ
      rw [fourZeroLowerProjectionForm_projPerpMatrix]

lemma levelProjL2_odd_restrictPoly_levelTruncMv_four {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ)
    (r : ℕ) (hr : Odd r) :
    levelProjL2 (n := m) r
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 4 f))) = 0 := by
  rw [levelProjL2_apply]
  apply Finset.sum_eq_zero
  intro α hα
  have hcoeff :
      Gaussian.hermiteCoeff (n := m)
        (mvEval (restrictPoly A (levelTruncMv (n := n) 4 f))) α = 0 := by
    apply hermiteCoeff_zero_of_even_function
      (mvEval (restrictPoly A (levelTruncMv (n := n) 4 f)))
      (memLp_mvEval (restrictPoly A (levelTruncMv (n := n) 4 f)))
    · exact mvEval_restrictPoly_levelTruncMv_even A f (by decide)
    · have hdeg : Gaussian.multiDegree (n := m) α = r :=
        mem_levelMultiIndexFinset_iff.1 hα
      simpa [hdeg] using hr
  have hinner :
      ⟪Gaussian.hermiteL2 (n := m) α,
        mvL2 (restrictPoly A (levelTruncMv (n := n) 4 f))⟫_ℝ = 0 := by
    calc
      _ = Gaussian.hermiteCoeff (n := m)
          (mvEval (restrictPoly A (levelTruncMv (n := n) 4 f))) α := by
        symm
        exact hermiteCoeff_eq_inner_hermiteL2_toLp
          (mvEval (restrictPoly A (levelTruncMv (n := n) 4 f)))
          (memLp_mvEval (restrictPoly A (levelTruncMv (n := n) 4 f))) α
      _ = 0 := hcoeff
  simp [hinner]

lemma norm_sq_lower_levelProjL2_levelDefect_four_eq_even_source_levels {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ)
    (hres : MemLp (restrictFun A f) 2 (gaussianPi m)) :
    ∑ r ∈ Finset.range 4,
        ‖levelProjL2 (n := m) r (levelDefect 4 f A hres)‖ ^ 2 =
      ‖levelProjL2 (n := m) 0
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 4 f)))‖ ^ 2 +
        ‖levelProjL2 (n := m) 2
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 4 f)))‖ ^ 2 := by
  rw [show (∑ r ∈ Finset.range 4,
        ‖levelProjL2 (n := m) r (levelDefect 4 f A hres)‖ ^ 2) =
      ‖levelProjL2 (n := m) 0 (levelDefect 4 f A hres)‖ ^ 2 +
        (‖levelProjL2 (n := m) 1 (levelDefect 4 f A hres)‖ ^ 2 +
          (‖levelProjL2 (n := m) 2 (levelDefect 4 f A hres)‖ ^ 2 +
            ‖levelProjL2 (n := m) 3 (levelDefect 4 f A hres)‖ ^ 2)) by
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ]
    simp [add_assoc]]
  have h1 : levelProjL2 (n := m) 1 (levelDefect 4 f A hres) = 0 := by
    rw [levelProjL2_levelDefect_of_lt (by omega) f A hres]
    rw [neg_eq_zero]
    exact levelProjL2_odd_restrictPoly_levelTruncMv_four A f 1 ⟨0, by norm_num⟩
  have h3 : levelProjL2 (n := m) 3 (levelDefect 4 f A hres) = 0 := by
    rw [levelProjL2_levelDefect_of_lt (by omega) f A hres]
    rw [neg_eq_zero]
    exact levelProjL2_odd_restrictPoly_levelTruncMv_four A f 3 ⟨1, by norm_num⟩
  rw [h1, h3]
  simp
  rw [levelProjL2_levelDefect_of_lt (by omega) f A hres, norm_neg]
  rw [levelProjL2_levelDefect_of_lt (by omega) f A hres, norm_neg]

/-! ## The degree-four second-order coefficient -/

lemma barycenter_two_restrictPoly_levelTruncMv_four {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ)
    (a b : Fin m) :
    barycenter 2
        (mvEval (restrictPoly A (levelTruncMv (n := n) 4 f)))
        (pairIndexTwo a b) =
      (Nat.factorial 4 : ℝ)⁻¹ *
        ∑ I : Fin 4 → Fin n, barycenter 4 f I *
          (∫ y : Fin m → ℝ,
            hermiteTensorEntry (embed A y) I *
              hermiteTensorEntry y (pairIndexTwo a b)
              ∂(gaussianPi m)) := by
  have hpoly_mem : ∀ (k : ℕ) (J : Fin k → Fin n),
      MemLp (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) 2
        (gaussianPi m) := by
    intro k J
    have hmem := memLp_mvEval (restrictPoly A (hermiteMv (multIdx J)))
    have hfun :
        (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) =
          mvEval (restrictPoly A (hermiteMv (multIdx J))) := by
      funext y
      rw [mvEval_restrictPoly]
      simpa [hermiteTensorEntry] using
        (congrFun (mvEval_hermiteMv (n := n) (multIdx J)) (embed A y)).symm
    rw [hfun]
    exact hmem
  have hpoint :
      (fun y : Fin m → ℝ =>
        mvEval (restrictPoly A (levelTruncMv (n := n) 4 f)) y *
          hermiteTensorEntry y (pairIndexTwo a b)) =
      (fun y : Fin m → ℝ =>
        (Nat.factorial 4 : ℝ)⁻¹ *
          ∑ I : Fin 4 → Fin n, barycenter 4 f I *
            (hermiteTensorEntry (embed A y) I *
              hermiteTensorEntry y (pairIndexTwo a b))) := by
    funext y
    rw [← tensorPolyOfBarycenter_eq_levelTruncMv f, mvEval_restrictPoly]
    change mvEval (tensorPolyOfBarycenter (barycenter 4 f)) (embed A y) *
      hermiteTensorEntry y (pairIndexTwo a b) = _
    rw [mvEval_tensorPolyOfBarycenter, mul_assoc, Finset.sum_mul]
    apply congrArg (fun z : ℝ => (Nat.factorial 4 : ℝ)⁻¹ * z)
    apply Finset.sum_congr rfl
    intro I hI
    ring
  rw [barycenter, hpoint, integral_const_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  · intro I hI
    simpa [hermiteTensorEntry, mul_assoc] using
      (((hpoly_mem 4 I).integrable_mul
        (hermiteMulti_memLp_two_gaussianPi (n := m)
          (multIdx (pairIndexTwo a b)))).const_mul (barycenter 4 f I))

lemma norm_sq_levelProjL2_two_mvL2_eq_half_sum_barycenter {m : ℕ}
    (p : MvPolynomial (Fin m) ℝ) :
    ‖levelProjL2 (n := m) 2 (mvL2 p)‖ ^ 2 =
    (2 : ℝ)⁻¹ *
        ∑ i : Fin m, ∑ j : Fin m,
          (twoLowerMatrix (barycenter 2 (mvEval p)) i j) ^ 2 := by
  change ‖levelProjL2 (n := m) 2
      ((memLp_mvEval p).toLp (mvEval p))‖ ^ 2 = _
  have hparse := hsNormSqBarycenter_eq_factorial_mul_levelProj
    (n := m) 2 (mvEval p) (memLp_mvEval p)
  have hsum := sum_sq_twoLowerMatrix_barycenter (mvEval p)
  calc
    ‖levelProjL2 (n := m) 2
        ((memLp_mvEval p).toLp (mvEval p))‖ ^ 2 =
        (2 : ℝ)⁻¹ * (2 * ‖levelProjL2 (n := m) 2
          ((memLp_mvEval p).toLp (mvEval p))‖ ^ 2) := by
          ring
    _ = (2 : ℝ)⁻¹ * hsNormSqBarycenter 2 (mvEval p) := by
      rw [hparse]
      norm_num
    _ = (2 : ℝ)⁻¹ *
        ∑ i : Fin m, ∑ j : Fin m,
          (twoLowerMatrix (barycenter 2 (mvEval p)) i j) ^ 2 := by
      rw [hsum]

/-! ## The degree-four quadratic slices and the level-two bound -/

/-- The index quadruple `(i, j, k, l)` as a tuple `Fin 4 → Fin n`. -/
def fourIndex {n : ℕ} (i j k l : Fin n) : Fin 4 → Fin n :=
  fun r => if r = 0 then i else if r = 1 then j else if r = 2 then k else l

lemma fourIndex_apply_zero {n : ℕ} (i j k l : Fin n) : fourIndex i j k l 0 = i := by
  simp [fourIndex]

lemma fourIndex_apply_one {n : ℕ} (i j k l : Fin n) : fourIndex i j k l 1 = j := by
  simp [fourIndex]

lemma fourIndex_apply_two {n : ℕ} (i j k l : Fin n) : fourIndex i j k l 2 = k := by
  simp [fourIndex]

lemma fourIndex_apply_three {n : ℕ} (i j k l : Fin n) : fourIndex i j k l 3 = l := by
  simp [fourIndex]

/-- `fourIndex` on quadruples given as nested pairs; a bijection (`fourToIndex_bijective`). -/
def fourToIndex {n : ℕ} : (Fin n × Fin n × Fin n × Fin n) → (Fin 4 → Fin n) :=
  fun t => fourIndex t.1 t.2.1 t.2.2.1 t.2.2.2

lemma fourToIndex_bijective {n : ℕ} : Function.Bijective (@fourToIndex n) := by
  constructor
  · rintro ⟨i, j, k, l⟩ ⟨i', j', k', l'⟩ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp [fourToIndex, fourIndex] at h0 h1 h2 h3
    simp [h0, h1, h2, h3]
  · intro I
    refine ⟨(I 0, I 1, I 2, I 3), ?_⟩
    funext r
    fin_cases r <;> simp [fourToIndex, fourIndex]

/-- The `(k, l)` slice `b(i, j, k, l)` of a four-index tensor at fixed `(i, j)`. -/
def fourLowerSliceMatrix {n : ℕ}
    (b : (Fin 4 → Fin n) → ℝ) (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun k l => b (fourIndex i j k l)

/-- The matrix `(k, l) ↦ ∑_{i,j} b(i, j, k, l) θ_i θ_j`: the four-index tensor contracted twice
with `θ`. -/
def fourSecondLowerMatrix {n : ℕ}
    (b : (Fin 4 → Fin n) → ℝ) (θ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun k l => ∑ i : Fin n, ∑ j : Fin n,
    fourLowerSliceMatrix b i j k l * θ i * θ j

/-- `fourSecondLowerMatrix` with `θ_i θ_j` replaced by `δ_{ij} - Pm i j`; the two agree at
`Pm = projPerpMatrix θ`. -/
def fourSecondLowerProjectionMatrix {n : ℕ}
    (b : (Fin 4 → Fin n) → ℝ) (Pm : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun k l => ∑ i : Fin n, ∑ j : Fin n,
    fourLowerSliceMatrix b i j k l *
      ((if i = j then 1 else 0) - Pm i j)

/-- The target-level-two square at source degree four as a function of `Pm` alone:
`(1/8) ∑_{k,k',l,l'} M k l · M k' l' · Pm k k' · Pm l l'` with
`M = fourSecondLowerProjectionMatrix b Pm`. -/
def fourSecondLowerProjectionForm {n : ℕ}
    (b : (Fin 4 → Fin n) → ℝ) (Pm : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (8 : ℝ)⁻¹ *
    ∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
      fourSecondLowerProjectionMatrix b Pm k l *
          fourSecondLowerProjectionMatrix b Pm k' l' *
        Pm k k' * Pm l l'

lemma fourLowerSliceMatrix_barycenter_isSymm {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (i j : Fin n) :
    (fourLowerSliceMatrix (barycenter 4 f) i j).IsSymm := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hidx (k l : Fin n) :
      fourIndex i j l k = fourIndex i j k l ∘ σ := by
    funext r
    fin_cases r <;> simp [fourIndex, σ, Equiv.swap_apply_def]
  ext k l
  dsimp [fourLowerSliceMatrix]
  rw [hidx, barycenter_comp_perm]

lemma fourSecondLowerMatrix_barycenter_isSymm {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ) :
    (fourSecondLowerMatrix (barycenter 4 f) θ).IsSymm := by
  apply Matrix.IsSymm.ext
  intro k l
  dsimp [fourSecondLowerMatrix]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [(fourLowerSliceMatrix_barycenter_isSymm f i j).apply k l]

lemma fourSecondLowerProjectionMatrix_projPerpMatrix {n : ℕ}
    (b : (Fin 4 → Fin n) → ℝ) (θ : Fin n → ℝ) (k l : Fin n) :
    fourSecondLowerProjectionMatrix b (projPerpMatrix θ) k l =
      fourSecondLowerMatrix b θ k l := by
  unfold fourSecondLowerProjectionMatrix fourSecondLowerMatrix
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [projPerpMatrix_apply]
  by_cases hij : i = j
  · simp [hij]
    ring
  · simp [hij]
    ring

lemma fourSecondLowerProjectionForm_projPerpMatrix {n : ℕ}
    (b : (Fin 4 → Fin n) → ℝ) (θ : Fin n → ℝ) :
    fourSecondLowerProjectionForm b (projPerpMatrix θ) =
      (8 : ℝ)⁻¹ *
        ∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
          fourSecondLowerMatrix b θ k l *
              fourSecondLowerMatrix b θ k' l' *
            projPerpMatrix θ k k' * projPerpMatrix θ l l' := by
  unfold fourSecondLowerProjectionForm
  simp_rw [fourSecondLowerProjectionMatrix_projPerpMatrix]

lemma measurable_fourSecondLowerProjectionForm {n : ℕ}
    (b : (Fin 4 → Fin n) → ℝ) :
    Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      fourSecondLowerProjectionForm b Pm) := by
  classical
  have hentry (i j : Fin n) : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      Pm i j) := measurable_matrix_entry i j
  have hdelta (i j : Fin n) :
      Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
        (if i = j then 1 else 0) - Pm i j) := by
    by_cases hij : i = j
    · subst j
      convert (measurable_const : Measurable
        (fun _ : Matrix (Fin n) (Fin n) ℝ => (1 : ℝ))).sub (hentry i i) using 1
      funext Pm
      simp
    · convert (measurable_const : Measurable
        (fun _ : Matrix (Fin n) (Fin n) ℝ => (0 : ℝ))).sub (hentry i j) using 1
      funext Pm
      simp [hij]
  have hmatrix (k l : Fin n) :
      Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
        fourSecondLowerProjectionMatrix b Pm k l) := by
    unfold fourSecondLowerProjectionMatrix
    apply Finset.measurable_sum
    intro i hi
    apply Finset.measurable_sum
    intro j hj
    exact measurable_const.mul (hdelta i j)
  have hsum : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      ∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
        fourSecondLowerProjectionMatrix b Pm k l *
            fourSecondLowerProjectionMatrix b Pm k' l' *
          Pm k k' * Pm l l') := by
    apply Finset.measurable_sum
    intro k hk
    apply Finset.measurable_sum
    intro k' hk'
    apply Finset.measurable_sum
    intro l hl
    apply Finset.measurable_sum
    intro l' hl'
    exact (((hmatrix k l).mul (hmatrix k' l')).mul (hentry k k')).mul
      (hentry l l')
  exact measurable_const.mul hsum

lemma sum_double_projection_eq_expansion {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    ∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
        M k l * M k' l' * projPerpMatrix θ k k' * projPerpMatrix θ l l' =
      ∑ k : Fin n, ∑ l : Fin n, (M k l) ^ 2 -
        ∑ k : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
          M k l * M k l' * θ l * θ l' -
        ∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n,
          M k l * M k' l * θ k * θ k' +
        (∑ k : Fin n, ∑ l : Fin n,
          M k l * θ k * θ l) ^ 2 := by
  classical
  let δ : Fin n → Fin n → ℝ := fun i j => if i = j then 1 else 0
  have hproj (i j : Fin n) :
      projPerpMatrix θ i j = δ i j - θ i * θ j := by
    simp [δ, projPerpMatrix_apply]
  have h00 :
      (∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
        M k l * M k' l' * δ k k' * δ l l') =
        ∑ k : Fin n, ∑ l : Fin n, (M k l) ^ 2 := by
    simp [δ, Finset.sum_ite_eq, Finset.mem_univ, pow_two]
  have h01 :
      (∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
        M k l * M k' l' * δ k k' * θ l * θ l') =
        ∑ k : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
          M k l * M k l' * θ l * θ l' := by
    simp [δ, Finset.sum_ite_eq, Finset.mem_univ]
  have h10 :
      (∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
        M k l * M k' l' * θ k * θ k' * δ l l') =
        ∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n,
          M k l * M k' l * θ k * θ k' := by
    simp [δ, Finset.sum_ite_eq, Finset.mem_univ]
  have h11 :
      (∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
        M k l * M k' l' * θ k * θ k' * θ l * θ l') =
        (∑ k : Fin n, ∑ l : Fin n,
          M k l * θ k * θ l) ^ 2 := by
    rw [pow_two]
    calc
      (∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
          M k l * M k' l' * θ k * θ k' * θ l * θ l') =
          ∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
            (M k l * θ k * θ l) * (M k' l' * θ k' * θ l') := by
            apply Finset.sum_congr rfl
            intro k hk
            apply Finset.sum_congr rfl
            intro k' hk'
            apply Finset.sum_congr rfl
            intro l hl
            apply Finset.sum_congr rfl
            intro l' hl'
            ring
      _ =
          ∑ k : Fin n, ∑ k' : Fin n,
            (∑ l : Fin n, M k l * θ k * θ l) *
              (∑ l' : Fin n, M k' l' * θ k' * θ l') := by
            apply Finset.sum_congr rfl
            intro k hk
            apply Finset.sum_congr rfl
            intro k' hk'
            rw [Finset.sum_mul_sum]
      _ =
          (∑ k : Fin n, ∑ l : Fin n, M k l * θ k * θ l) *
            (∑ k' : Fin n, ∑ l' : Fin n, M k' l' * θ k' * θ l') := by
              rw [Finset.sum_mul_sum]
  calc
    ∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
        M k l * M k' l' * projPerpMatrix θ k k' * projPerpMatrix θ l l' =
        ∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
          M k l * M k' l' * (δ k k' - θ k * θ k') *
            (δ l l' - θ l * θ l') := by
              simp_rw [hproj]
    _ = ∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
          (M k l * M k' l' * δ k k' * δ l l' -
            M k l * M k' l' * δ k k' * θ l * θ l' -
            M k l * M k' l' * θ k * θ k' * δ l l' +
            M k l * M k' l' * θ k * θ k' * θ l * θ l') := by
              apply Finset.sum_congr rfl
              intro k hk
              apply Finset.sum_congr rfl
              intro k' hk'
              apply Finset.sum_congr rfl
              intro l hl
              apply Finset.sum_congr rfl
              intro l' hl'
              ring
    _ = (∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
          M k l * M k' l' * δ k k' * δ l l') -
        (∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
          M k l * M k' l' * δ k k' * θ l * θ l') -
        (∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
          M k l * M k' l' * θ k * θ k' * δ l l') +
        (∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
          M k l * M k' l' * θ k * θ k' * θ l * θ l') := by
              simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = ∑ k : Fin n, ∑ l : Fin n, (M k l) ^ 2 -
        ∑ k : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
          M k l * M k l' * θ l * θ l' -
        ∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n,
          M k l * M k' l * θ k * θ k' +
        (∑ k : Fin n, ∑ l : Fin n,
          M k l * θ k * θ l) ^ 2 := by
              rw [h00, h01, h10, h11]

lemma sum_double_projection_le_sum_sq {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hθ : θ ⬝ᵥ θ = 1) :
    ∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
        M k l * M k' l' * projPerpMatrix θ k k' * projPerpMatrix θ l l' ≤
      ∑ k : Fin n, ∑ l : Fin n, (M k l) ^ 2 := by
  classical
  have hC1 :
      (∑ k : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
        M k l * M k l' * θ l * θ l') =
        ∑ k : Fin n, (∑ l : Fin n, M k l * θ l) ^ 2 := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [pow_two]
    calc
      ∑ l : Fin n, ∑ l' : Fin n,
          M k l * M k l' * θ l * θ l' =
          ∑ l : Fin n, ∑ l' : Fin n,
            (M k l * θ l) * (M k l' * θ l') := by
              apply Finset.sum_congr rfl
              intro l hl
              apply Finset.sum_congr rfl
              intro l' hl'
              ring
      _ = (∑ l : Fin n, M k l * θ l) *
          (∑ l' : Fin n, M k l' * θ l') := by
            rw [Finset.sum_mul_sum]
  have hC1_nonneg :
      0 ≤ ∑ k : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
        M k l * M k l' * θ l * θ l' := by
    rw [hC1]
    exact Finset.sum_nonneg (fun k hk => sq_nonneg _)
  have hC2 :
      (∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n,
        M k l * M k' l * θ k * θ k') =
        ∑ l : Fin n, (∑ k : Fin n, M k l * θ k) ^ 2 := by
    calc
      ∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n,
          M k l * M k' l * θ k * θ k' =
          ∑ l : Fin n, ∑ k : Fin n, ∑ k' : Fin n,
            M k l * M k' l * θ k * θ k' := by
              calc
                (∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n,
                    M k l * M k' l * θ k * θ k') =
                    ∑ k : Fin n, ∑ l : Fin n, ∑ k' : Fin n,
                      M k l * M k' l * θ k * θ k' := by
                        apply Finset.sum_congr rfl
                        intro k hk
                        rw [Finset.sum_comm]
                _ = ∑ l : Fin n, ∑ k : Fin n, ∑ k' : Fin n,
                    M k l * M k' l * θ k * θ k' := by
                        rw [Finset.sum_comm]
      _ = ∑ l : Fin n, ∑ k : Fin n, ∑ k' : Fin n,
            (M k l * θ k) * (M k' l * θ k') := by
              apply Finset.sum_congr rfl
              intro l hl
              apply Finset.sum_congr rfl
              intro k hk
              apply Finset.sum_congr rfl
              intro k' hk'
              ring
      _ = ∑ l : Fin n, (∑ k : Fin n, M k l * θ k) ^ 2 := by
              apply Finset.sum_congr rfl
              intro l hl
              rw [pow_two, Finset.sum_mul_sum]
  have hq :
      (∑ k : Fin n, ∑ l : Fin n, M k l * θ k * θ l) =
        ∑ l : Fin n, θ l * (∑ k : Fin n, M k l * θ k) := by
    calc
      ∑ k : Fin n, ∑ l : Fin n, M k l * θ k * θ l =
          ∑ l : Fin n, ∑ k : Fin n, M k l * θ k * θ l := by
            rw [Finset.sum_comm]
      _ = ∑ l : Fin n, θ l * (∑ k : Fin n, M k l * θ k) := by
            apply Finset.sum_congr rfl
            intro l hl
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            ring
  have hnorm : ∑ l : Fin n, θ l ^ 2 = 1 := by
    simpa [dotProduct, pow_two] using hθ
  have hq_le :
      (∑ k : Fin n, ∑ l : Fin n, M k l * θ k * θ l) ^ 2 ≤
        ∑ l : Fin n, (∑ k : Fin n, M k l * θ k) ^ 2 := by
    calc
      (∑ k : Fin n, ∑ l : Fin n, M k l * θ k * θ l) ^ 2 =
          (∑ l : Fin n, θ l * (∑ k : Fin n, M k l * θ k)) ^ 2 := by
            rw [hq]
      _ ≤ (∑ l : Fin n, θ l ^ 2) *
          (∑ l : Fin n, (∑ k : Fin n, M k l * θ k) ^ 2) := by
            exact Finset.sum_mul_sq_le_sq_mul_sq
              (Finset.univ : Finset (Fin n))
              (fun l : Fin n => θ l)
              (fun l : Fin n => ∑ k : Fin n, M k l * θ k)
      _ = ∑ l : Fin n, (∑ k : Fin n, M k l * θ k) ^ 2 := by
            rw [hnorm]
            ring
  rw [sum_double_projection_eq_expansion M θ]
  linarith [hC1_nonneg, hq_le]

lemma sum_sq_fourLowerSliceMatrix_barycenter {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (fourLowerSliceMatrix (barycenter 4 f) i j k l) ^ 2) =
      hsNormSqBarycenter 4 f := by
  have h := Fintype.sum_bijective (@fourToIndex n) fourToIndex_bijective
    (fun t : Fin n × Fin n × Fin n × Fin n =>
      (barycenter 4 f (fourToIndex t)) ^ 2)
    (fun I : Fin 4 → Fin n => (barycenter 4 f I) ^ 2)
    (fun t => rfl)
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_prod_type] at h
  simpa [fourToIndex, fourLowerSliceMatrix, hsNormSqBarycenter] using h

set_option maxHeartbeats 2000000 in
lemma hermiteTensorEntry_four_explicit {n : ℕ} (x : Fin n → ℝ)
    (I : Fin 4 → Fin n) :
    hermiteTensorEntry x I =
      x (I 0) * x (I 1) * x (I 2) * x (I 3)
        - (if I 0 = I 1 then x (I 2) * x (I 3) else 0)
        - (if I 0 = I 2 then x (I 1) * x (I 3) else 0)
        - (if I 0 = I 3 then x (I 1) * x (I 2) else 0)
        - (if I 1 = I 2 then x (I 0) * x (I 3) else 0)
        - (if I 1 = I 3 then x (I 0) * x (I 2) else 0)
        - (if I 2 = I 3 then x (I 0) * x (I 1) else 0)
        + (if I 0 = I 1 then (if I 2 = I 3 then 1 else 0) else 0)
        + (if I 0 = I 2 then (if I 1 = I 3 then 1 else 0) else 0)
        + (if I 0 = I 3 then (if I 1 = I 2 then 1 else 0) else 0) := by
  rw [hermiteTensorEntry_four_rec]
  have hsucc : Fin.succAbove (2 : Fin 3) (1 : Fin 2) = (1 : Fin 3) := by
    decide
  have hsucc2 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := by
    decide
  have h01' : (I 1 = I 0) = (I 0 = I 1) := propext eq_comm
  have h02' : (I 2 = I 0) = (I 0 = I 2) := propext eq_comm
  have h03' : (I 3 = I 0) = (I 0 = I 3) := propext eq_comm
  simp [Fin.sum_univ_three, Fin.tail, Fin.removeNth, hermiteTensorEntry_three,
    hermiteTensorEntry_two, hsucc, hsucc2, h01', h02', h03']
  by_cases h01 : I 0 = I 1 <;>
    by_cases h02 : I 0 = I 2 <;>
      by_cases h03 : I 0 = I 3 <;>
        by_cases h12 : I 1 = I 2 <;>
            by_cases h13 : I 1 = I 3 <;>
              by_cases h23 : I 2 = I 3 <;>
              simp_all <;> ring

set_option maxHeartbeats 8000000 in
lemma gradient_hermiteTensorEntry_four {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin 4 → Fin n) (a : Fin m)
    (y : Fin m → ℝ) :
    Gaussian.gradient' (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) y a =
      ∑ p : Fin 4, A a (I p) *
        hermiteTensorEntry (embed A y) (Fin.removeNth p I) := by
  have hcoord (i : Fin n) : DifferentiableAt ℝ
      (fun z : Fin m → ℝ => (embed A z) i) y := by
    have hfun : (fun z : Fin m → ℝ => (embed A z) i) =
        (fun z => Gaussian.linearFunctional (fun r : Fin m => A r i) z) := by
      funext z
      simp [embed, Gaussian.linearFunctional, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply]
    rw [hfun]
    change DifferentiableAt ℝ
      (fun (w : Fin m → ℝ) => ∑ r : Fin m, A r i * w r) y
    fun_prop
  have hgrad (i : Fin n) :
      Gaussian.gradient' (fun z : Fin m → ℝ => (embed A z) i) y a = A a i :=
    gradient_embed_coord A i a y
  have hentry : (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) =
      (fun z =>
        (embed A z) (I 0) * (embed A z) (I 1) *
            (embed A z) (I 2) * (embed A z) (I 3)
          - (if I 0 = I 1 then (embed A z) (I 2) * (embed A z) (I 3) else 0)
          - (if I 0 = I 2 then (embed A z) (I 1) * (embed A z) (I 3) else 0)
          - (if I 0 = I 3 then (embed A z) (I 1) * (embed A z) (I 2) else 0)
          - (if I 1 = I 2 then (embed A z) (I 0) * (embed A z) (I 3) else 0)
          - (if I 1 = I 3 then (embed A z) (I 0) * (embed A z) (I 2) else 0)
          - (if I 2 = I 3 then (embed A z) (I 0) * (embed A z) (I 1) else 0)
          + (if I 0 = I 1 then (if I 2 = I 3 then 1 else 0) else 0)
          + (if I 0 = I 2 then (if I 1 = I 3 then 1 else 0) else 0)
          + (if I 0 = I 3 then (if I 1 = I 2 then 1 else 0) else 0)) := by
    funext z
    exact hermiteTensorEntry_four_explicit (embed A z) I
  rw [hentry]
  have hmul01 : DifferentiableAt ℝ
      (fun z : Fin m → ℝ => (embed A z) (I 0) * (embed A z) (I 1)) y :=
    (hcoord (I 0)).mul (hcoord (I 1))
  have hmul012 : DifferentiableAt ℝ
      (fun z : Fin m → ℝ =>
        (embed A z) (I 0) * (embed A z) (I 1) * (embed A z) (I 2)) y :=
    hmul01.mul (hcoord (I 2))
  have hmul0123 : DifferentiableAt ℝ
      (fun z : Fin m → ℝ =>
        (embed A z) (I 0) * (embed A z) (I 1) *
          (embed A z) (I 2) * (embed A z) (I 3)) y :=
    hmul012.mul (hcoord (I 3))
  have hgrad0123 : Gaussian.gradient'
      (fun z : Fin m → ℝ =>
        (embed A z) (I 0) * (embed A z) (I 1) *
          (embed A z) (I 2) * (embed A z) (I 3)) y a =
      A a (I 0) * (embed A y) (I 1) * (embed A y) (I 2) * (embed A y) (I 3) +
        (embed A y) (I 0) * A a (I 1) * (embed A y) (I 2) * (embed A y) (I 3) +
        (embed A y) (I 0) * (embed A y) (I 1) * A a (I 2) * (embed A y) (I 3) +
        (embed A y) (I 0) * (embed A y) (I 1) * (embed A y) (I 2) * A a (I 3) := by
    change Gaussian.gradient'
      (((fun z : Fin m → ℝ =>
        (embed A z) (I 0) * (embed A z) (I 1) * (embed A z) (I 2)) *
          (fun z : Fin m → ℝ => (embed A z) (I 3)))) y a = _
    have hprod0123 := Gaussian.gradient'_mul
      (fun z : Fin m → ℝ =>
        (embed A z) (I 0) * (embed A z) (I 1) * (embed A z) (I 2))
      (fun z : Fin m → ℝ => (embed A z) (I 3)) y hmul012 (hcoord (I 3)) a
    rw [hprod0123]
    have hprod012' : Gaussian.gradient'
        (fun z : Fin m → ℝ =>
          (embed A z) (I 0) * (embed A z) (I 1) * (embed A z) (I 2)) y a =
        Gaussian.gradient' (fun z : Fin m → ℝ =>
          (embed A z) (I 0) * (embed A z) (I 1)) y a * (embed A y) (I 2) +
          (embed A y) (I 0) * (embed A y) (I 1) *
            Gaussian.gradient' (fun z : Fin m → ℝ => (embed A z) (I 2)) y a := by
      have hfun :
          (fun z : Fin m → ℝ =>
            (embed A z) (I 0) * (embed A z) (I 1) * (embed A z) (I 2)) =
          (fun z : Fin m → ℝ =>
            (embed A z) (I 0) * (embed A z) (I 1)) *
            (fun z : Fin m → ℝ => (embed A z) (I 2)) := by
        funext z
        rfl
      rw [hfun]
      exact Gaussian.gradient'_mul
        (fun z : Fin m → ℝ =>
          (embed A z) (I 0) * (embed A z) (I 1))
        (fun z : Fin m → ℝ => (embed A z) (I 2)) y hmul01 (hcoord (I 2)) a
    rw [hprod012']
    have hprod01' : Gaussian.gradient'
        (fun z : Fin m → ℝ => (embed A z) (I 0) * (embed A z) (I 1)) y a =
        Gaussian.gradient' (fun z : Fin m → ℝ => (embed A z) (I 0)) y a *
            (embed A y) (I 1) +
          (embed A y) (I 0) *
            Gaussian.gradient' (fun z : Fin m → ℝ => (embed A z) (I 1)) y a := by
      have hfun :
          (fun z : Fin m → ℝ => (embed A z) (I 0) * (embed A z) (I 1)) =
          (fun z : Fin m → ℝ => (embed A z) (I 0)) *
            (fun z : Fin m → ℝ => (embed A z) (I 1)) := by
        funext z
        rfl
      rw [hfun]
      exact Gaussian.gradient'_mul
        (fun z : Fin m → ℝ => (embed A z) (I 0))
        (fun z : Fin m → ℝ => (embed A z) (I 1)) y
        (hcoord (I 0)) (hcoord (I 1)) a
    rw [hprod01']
    simp only [hgrad]
    ring
  have hgrad_guard01 : Gaussian.gradient'
      (fun z : Fin m → ℝ =>
        if I 0 = I 1 then (embed A z) (I 2) * (embed A z) (I 3) else 0) y a =
      if I 0 = I 1 then
        A a (I 2) * (embed A y) (I 3) +
          (embed A y) (I 2) * A a (I 3) else 0 := by
    by_cases h : I 0 = I 1
    · simp [h]
      change Gaussian.gradient'
        ((fun z : Fin m → ℝ => (embed A z) (I 2)) *
          (fun z : Fin m → ℝ => (embed A z) (I 3))) y a = _
      have h := Gaussian.gradient'_mul
        (fun z : Fin m → ℝ => (embed A z) (I 2))
        (fun z : Fin m → ℝ => (embed A z) (I 3)) y
        (hcoord (I 2)) (hcoord (I 3)) a
      simpa [Pi.mul_apply, hgrad] using h
    · simp [h]
  have hgrad_guard02 : Gaussian.gradient'
      (fun z : Fin m → ℝ =>
        if I 0 = I 2 then (embed A z) (I 1) * (embed A z) (I 3) else 0) y a =
      if I 0 = I 2 then
        A a (I 1) * (embed A y) (I 3) +
          (embed A y) (I 1) * A a (I 3) else 0 := by
    by_cases h : I 0 = I 2
    · simp [h]
      change Gaussian.gradient'
        ((fun z : Fin m → ℝ => (embed A z) (I 1)) *
          (fun z : Fin m → ℝ => (embed A z) (I 3))) y a = _
      have h := Gaussian.gradient'_mul
        (fun z : Fin m → ℝ => (embed A z) (I 1))
        (fun z : Fin m → ℝ => (embed A z) (I 3)) y
        (hcoord (I 1)) (hcoord (I 3)) a
      simpa [Pi.mul_apply, hgrad] using h
    · simp [h]
  have hgrad_guard03 : Gaussian.gradient'
      (fun z : Fin m → ℝ =>
        if I 0 = I 3 then (embed A z) (I 1) * (embed A z) (I 2) else 0) y a =
      if I 0 = I 3 then
        A a (I 1) * (embed A y) (I 2) +
          (embed A y) (I 1) * A a (I 2) else 0 := by
    by_cases h : I 0 = I 3
    · simp [h]
      change Gaussian.gradient'
        ((fun z : Fin m → ℝ => (embed A z) (I 1)) *
          (fun z : Fin m → ℝ => (embed A z) (I 2))) y a = _
      have h := Gaussian.gradient'_mul
        (fun z : Fin m → ℝ => (embed A z) (I 1))
        (fun z : Fin m → ℝ => (embed A z) (I 2)) y
        (hcoord (I 1)) (hcoord (I 2)) a
      simpa [Pi.mul_apply, hgrad] using h
    · simp [h]
  have hgrad_guard12 : Gaussian.gradient'
      (fun z : Fin m → ℝ =>
        if I 1 = I 2 then (embed A z) (I 0) * (embed A z) (I 3) else 0) y a =
      if I 1 = I 2 then
        A a (I 0) * (embed A y) (I 3) +
          (embed A y) (I 0) * A a (I 3) else 0 := by
    by_cases h : I 1 = I 2
    · simp [h]
      change Gaussian.gradient'
        ((fun z : Fin m → ℝ => (embed A z) (I 0)) *
          (fun z : Fin m → ℝ => (embed A z) (I 3))) y a = _
      have h := Gaussian.gradient'_mul
        (fun z : Fin m → ℝ => (embed A z) (I 0))
        (fun z : Fin m → ℝ => (embed A z) (I 3)) y
        (hcoord (I 0)) (hcoord (I 3)) a
      simpa [Pi.mul_apply, hgrad] using h
    · simp [h]
  have hgrad_guard13 : Gaussian.gradient'
      (fun z : Fin m → ℝ =>
        if I 1 = I 3 then (embed A z) (I 0) * (embed A z) (I 2) else 0) y a =
      if I 1 = I 3 then
        A a (I 0) * (embed A y) (I 2) +
          (embed A y) (I 0) * A a (I 2) else 0 := by
    by_cases h : I 1 = I 3
    · simp [h]
      change Gaussian.gradient'
        ((fun z : Fin m → ℝ => (embed A z) (I 0)) *
          (fun z : Fin m → ℝ => (embed A z) (I 2))) y a = _
      have h := Gaussian.gradient'_mul
        (fun z : Fin m → ℝ => (embed A z) (I 0))
        (fun z : Fin m → ℝ => (embed A z) (I 2)) y
        (hcoord (I 0)) (hcoord (I 2)) a
      simpa [Pi.mul_apply, hgrad] using h
    · simp [h]
  have hgrad_guard23 : Gaussian.gradient'
      (fun z : Fin m → ℝ =>
        if I 2 = I 3 then (embed A z) (I 0) * (embed A z) (I 1) else 0) y a =
      if I 2 = I 3 then
        A a (I 0) * (embed A y) (I 1) +
          (embed A y) (I 0) * A a (I 1) else 0 := by
    by_cases h : I 2 = I 3
    · simp [h]
      change Gaussian.gradient'
        ((fun z : Fin m → ℝ => (embed A z) (I 0)) *
          (fun z : Fin m → ℝ => (embed A z) (I 1))) y a = _
      have h := Gaussian.gradient'_mul
        (fun z : Fin m → ℝ => (embed A z) (I 0))
        (fun z : Fin m → ℝ => (embed A z) (I 1)) y
        (hcoord (I 0)) (hcoord (I 1)) a
      simpa [Pi.mul_apply, hgrad] using h
    · simp [h]
  have hgrad_sub {f g : (Fin m → ℝ) → ℝ}
      (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
      Gaussian.gradient' (fun z => f z - g z) y a =
        Gaussian.gradient' f y a - Gaussian.gradient' g y a := by
    have hfun : (fun z => f z - g z) = f + (-g) := by
      funext z
      simp [sub_eq_add_neg]
    rw [hfun]
    have h := Gaussian.gradient'_add f (-g) y hf hg.neg a
    have hneg : Gaussian.gradient' (-g) y a = -Gaussian.gradient' g y a := by
      have hneg' := Gaussian.gradient'_const_smul (-1 : ℝ) g y hg a
      simpa [Pi.smul_apply, smul_eq_mul] using hneg'
    rw [hneg] at h
    simpa [sub_eq_add_neg] using h
  let f0123 : (Fin m → ℝ) → ℝ := fun z =>
    (embed A z) (I 0) * (embed A z) (I 1) *
      (embed A z) (I 2) * (embed A z) (I 3)
  let f01 : (Fin m → ℝ) → ℝ := fun z =>
    if I 0 = I 1 then (embed A z) (I 2) * (embed A z) (I 3) else 0
  let f02 : (Fin m → ℝ) → ℝ := fun z =>
    if I 0 = I 2 then (embed A z) (I 1) * (embed A z) (I 3) else 0
  let f03 : (Fin m → ℝ) → ℝ := fun z =>
    if I 0 = I 3 then (embed A z) (I 1) * (embed A z) (I 2) else 0
  let f12 : (Fin m → ℝ) → ℝ := fun z =>
    if I 1 = I 2 then (embed A z) (I 0) * (embed A z) (I 3) else 0
  let f13 : (Fin m → ℝ) → ℝ := fun z =>
    if I 1 = I 3 then (embed A z) (I 0) * (embed A z) (I 2) else 0
  let f23 : (Fin m → ℝ) → ℝ := fun z =>
    if I 2 = I 3 then (embed A z) (I 0) * (embed A z) (I 1) else 0
  let c : (Fin m → ℝ) → ℝ := fun _ =>
    (if I 0 = I 1 then (if I 2 = I 3 then 1 else 0) else 0) +
      (if I 0 = I 2 then (if I 1 = I 3 then 1 else 0) else 0) +
      (if I 0 = I 3 then (if I 1 = I 2 then 1 else 0) else 0)
  have hrewrite :
      (fun z : Fin m → ℝ =>
        (embed A z) (I 0) * (embed A z) (I 1) *
            (embed A z) (I 2) * (embed A z) (I 3)
          - (if I 0 = I 1 then (embed A z) (I 2) * (embed A z) (I 3) else 0)
          - (if I 0 = I 2 then (embed A z) (I 1) * (embed A z) (I 3) else 0)
          - (if I 0 = I 3 then (embed A z) (I 1) * (embed A z) (I 2) else 0)
          - (if I 1 = I 2 then (embed A z) (I 0) * (embed A z) (I 3) else 0)
          - (if I 1 = I 3 then (embed A z) (I 0) * (embed A z) (I 2) else 0)
          - (if I 2 = I 3 then (embed A z) (I 0) * (embed A z) (I 1) else 0)
          + (if I 0 = I 1 then (if I 2 = I 3 then 1 else 0) else 0)
          + (if I 0 = I 2 then (if I 1 = I 3 then 1 else 0) else 0)
          + (if I 0 = I 3 then (if I 1 = I 2 then 1 else 0) else 0)) =
      (fun z => f0123 z - f01 z - f02 z - f03 z - f12 z - f13 z - f23 z + c z) := by
    funext z
    dsimp [f0123, f01, f02, f03, f12, f13, f23]
    dsimp [c]
    ring
  rw [hrewrite]
  have hf0123 : DifferentiableAt ℝ f0123 y := by simpa [f0123] using hmul0123
  have hf01 : DifferentiableAt ℝ f01 y := by
    by_cases h : I 0 = I 1
    all_goals simp [f01, h] <;> fun_prop
  have hf02 : DifferentiableAt ℝ f02 y := by
    by_cases h : I 0 = I 2
    all_goals simp [f02, h] <;> fun_prop
  have hf03 : DifferentiableAt ℝ f03 y := by
    by_cases h : I 0 = I 3
    all_goals simp [f03, h] <;> fun_prop
  have hf12 : DifferentiableAt ℝ f12 y := by
    by_cases h : I 1 = I 2
    all_goals simp [f12, h] <;> fun_prop
  have hf13 : DifferentiableAt ℝ f13 y := by
    by_cases h : I 1 = I 3
    all_goals simp [f13, h] <;> fun_prop
  have hf23 : DifferentiableAt ℝ f23 y := by
    by_cases h : I 2 = I 3
    all_goals simp [f23, h] <;> fun_prop
  have hadd : Gaussian.gradient' (fun z =>
      f0123 z - f01 z - f02 z - f03 z - f12 z - f13 z - f23 z + c z) y a =
      Gaussian.gradient' (fun z =>
        f0123 z - f01 z - f02 z - f03 z - f12 z - f13 z - f23 z) y a +
        Gaussian.gradient' c y a := by
    have hfun : (fun z =>
        f0123 z - f01 z - f02 z - f03 z - f12 z - f13 z - f23 z + c z) =
        (fun z => f0123 z - f01 z - f02 z - f03 z - f12 z - f13 z - f23 z) + c := by
      funext z
      rfl
    rw [hfun]
    have h := Gaussian.gradient'_add
      (fun z => f0123 z - f01 z - f02 z - f03 z - f12 z - f13 z - f23 z)
      c y (by fun_prop) (by fun_prop) a
    simpa only [Pi.add_apply] using h
  have hconst : Gaussian.gradient' c y a = 0 := by
    simp [c]
  have hfirst : Gaussian.gradient' (fun z =>
      f0123 z - f01 z - f02 z - f03 z - f12 z - f13 z - f23 z) y a =
      Gaussian.gradient' (fun z => f0123 z - f01 z - f02 z - f03 z - f12 z - f13 z) y a -
        Gaussian.gradient' f23 y a := by
    exact hgrad_sub (by fun_prop) hf23
  have hsecond : Gaussian.gradient' (fun z =>
      f0123 z - f01 z - f02 z - f03 z - f12 z - f13 z) y a =
      Gaussian.gradient' (fun z => f0123 z - f01 z - f02 z - f03 z - f12 z) y a -
        Gaussian.gradient' f13 y a := by
    exact hgrad_sub (by fun_prop) hf13
  have hthird : Gaussian.gradient' (fun z =>
      f0123 z - f01 z - f02 z - f03 z - f12 z) y a =
      Gaussian.gradient' (fun z => f0123 z - f01 z - f02 z - f03 z - f12 z) y a := by
    rfl
  rw [hadd, hconst, hfirst, hsecond]
  have hfourth : Gaussian.gradient' (fun z =>
      f0123 z - f01 z - f02 z - f03 z - f12 z) y a =
      Gaussian.gradient' (fun z => f0123 z - f01 z - f02 z - f03 z) y a -
        Gaussian.gradient' f12 y a := by
    exact hgrad_sub (by fun_prop) hf12
  have hfifth : Gaussian.gradient' (fun z =>
      f0123 z - f01 z - f02 z - f03 z) y a =
      Gaussian.gradient' (fun z => f0123 z - f01 z - f02 z) y a -
        Gaussian.gradient' f03 y a := by
    exact hgrad_sub (by fun_prop) hf03
  have hsixth : Gaussian.gradient' (fun z =>
      f0123 z - f01 z - f02 z) y a =
      Gaussian.gradient' (fun z => f0123 z - f01 z) y a -
        Gaussian.gradient' f02 y a := by
    exact hgrad_sub (by fun_prop) hf02
  have hseventh : Gaussian.gradient' (fun z => f0123 z - f01 z) y a =
      Gaussian.gradient' f0123 y a - Gaussian.gradient' f01 y a := by
    exact hgrad_sub hf0123 hf01
  rw [hfourth, hfifth, hsixth, hseventh, hgrad0123,
    show Gaussian.gradient' f01 y a = _ by simpa [f01] using hgrad_guard01,
    show Gaussian.gradient' f02 y a = _ by simpa [f02] using hgrad_guard02,
    show Gaussian.gradient' f03 y a = _ by simpa [f03] using hgrad_guard03,
    show Gaussian.gradient' f12 y a = _ by simpa [f12] using hgrad_guard12,
    show Gaussian.gradient' f13 y a = _ by simpa [f13] using hgrad_guard13,
    show Gaussian.gradient' f23 y a = _ by simpa [f23] using hgrad_guard23]
  have h01' : (I 1 = I 0) = (I 0 = I 1) := propext eq_comm
  have h02' : (I 2 = I 0) = (I 0 = I 2) := propext eq_comm
  have h03' : (I 3 = I 0) = (I 0 = I 3) := propext eq_comm
  have h12' : (I 2 = I 1) = (I 1 = I 2) := propext eq_comm
  have h13' : (I 3 = I 1) = (I 1 = I 3) := propext eq_comm
  have h23' : (I 3 = I 2) = (I 2 = I 3) := propext eq_comm
  have hs00 : Fin.succAbove (0 : Fin 4) (0 : Fin 3) = (1 : Fin 4) := by
    decide
  have hs01 : Fin.succAbove (0 : Fin 4) (1 : Fin 3) = (2 : Fin 4) := by
    decide
  have hs02 : Fin.succAbove (0 : Fin 4) (2 : Fin 3) = (3 : Fin 4) := by
    decide
  have hs10 : Fin.succAbove (1 : Fin 4) (0 : Fin 3) = (0 : Fin 4) := by
    decide
  have hs11 : Fin.succAbove (1 : Fin 4) (1 : Fin 3) = (2 : Fin 4) := by
    decide
  have hs12 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = (3 : Fin 4) := by
    decide
  have hs20 : Fin.succAbove (2 : Fin 4) (0 : Fin 3) = (0 : Fin 4) := by
    decide
  have hs21 : Fin.succAbove (2 : Fin 4) (1 : Fin 3) = (1 : Fin 4) := by
    decide
  have hs22 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = (3 : Fin 4) := by
    decide
  have hs30 : Fin.succAbove (3 : Fin 4) (0 : Fin 3) = (0 : Fin 4) := by
    decide
  have hs31 : Fin.succAbove (3 : Fin 4) (1 : Fin 3) = (1 : Fin 4) := by
    decide
  have hs32 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = (2 : Fin 4) := by
    decide
  simp [Fin.sum_univ_four, Fin.removeNth, hermiteTensorEntry_three,
    hs00, hs01, hs02, hs10, hs11, hs12,
    hs20, hs21, hs22, hs30, hs31, hs32]
  by_cases h01 : I 0 = I 1 <;>
    by_cases h02 : I 0 = I 2 <;>
      by_cases h03 : I 0 = I 3 <;>
        by_cases h12 : I 1 = I 2 <;>
          by_cases h13 : I 1 = I 3 <;>
            by_cases h23 : I 2 = I 3 <;>
              simp [h01, h02, h03, h12, h13, h23,
                h12', h13', h23'] <;> ring

set_option maxHeartbeats 2000000 in
lemma hermiteTensorEntry_four_polynomial_growth {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin 4 → Fin n) :
    ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ y : Fin m → ℝ,
        ‖hermiteTensorEntry (embed A y) I‖ ≤ C * (1 + ‖y‖ ^ p) := by
  obtain ⟨C0, hC0, h0⟩ := embed_coord_polynomial_growth A (I 0)
  obtain ⟨C1, hC1, h1⟩ := embed_coord_polynomial_growth A (I 1)
  obtain ⟨C2, hC2, h2⟩ := embed_coord_polynomial_growth A (I 2)
  obtain ⟨C3, hC3, h3⟩ := embed_coord_polynomial_growth A (I 3)
  let cprod : ℝ := C0 * C1 * C2 * C3
  let csum : ℝ := C0 * C1 + C0 * C2 + C0 * C3 +
    C1 * C2 + C1 * C3 + C2 * C3
  refine ⟨8 * (cprod + csum + 3), 4, ?_, by norm_num, ?_⟩
  · dsimp [cprod, csum]
    positivity
  intro y
  have hy : 0 ≤ ‖y‖ := norm_nonneg y
  have h0y : ‖(embed A y) (I 0)‖ ≤ C0 * (1 + ‖y‖) := h0 y
  have h1y : ‖(embed A y) (I 1)‖ ≤ C1 * (1 + ‖y‖) := h1 y
  have h2y : ‖(embed A y) (I 2)‖ ≤ C2 * (1 + ‖y‖) := h2 y
  have h3y : ‖(embed A y) (I 3)‖ ≤ C3 * (1 + ‖y‖) := h3 y
  have hguard {j k l q : Fin 4} (Cj Cq : ℝ)
      (hCj : 0 < Cj) (hCq : 0 < Cq)
      (hl : ‖(embed A y) (I l)‖ ≤ Cj * (1 + ‖y‖))
      (hq : ‖(embed A y) (I q)‖ ≤ Cq * (1 + ‖y‖)) :
      ‖if I j = I k then (embed A y) (I l) * (embed A y) (I q) else 0‖ ≤
        Cj * Cq * (1 + ‖y‖) ^ (2 : ℕ) := by
    by_cases h : I j = I k
    · simp [h, norm_mul]
      calc
        ‖(embed A y) (I l)‖ * ‖(embed A y) (I q)‖ ≤
            (Cj * (1 + ‖y‖)) * (Cq * (1 + ‖y‖)) := by
              gcongr
        _ = Cj * Cq * (1 + ‖y‖) ^ (2 : ℕ) := by ring
    · simp [h]
      positivity
  have hp01 := hguard (j := (0 : Fin 4)) (k := (1 : Fin 4))
    (l := (2 : Fin 4)) (q := (3 : Fin 4)) C2 C3 hC2 hC3 h2y h3y
  have hp02 := hguard (j := (0 : Fin 4)) (k := (2 : Fin 4))
    (l := (1 : Fin 4)) (q := (3 : Fin 4)) C1 C3 hC1 hC3 h1y h3y
  have hp03 := hguard (j := (0 : Fin 4)) (k := (3 : Fin 4))
    (l := (1 : Fin 4)) (q := (2 : Fin 4)) C1 C2 hC1 hC2 h1y h2y
  have hp12 := hguard (j := (1 : Fin 4)) (k := (2 : Fin 4))
    (l := (0 : Fin 4)) (q := (3 : Fin 4)) C0 C3 hC0 hC3 h0y h3y
  have hp13 := hguard (j := (1 : Fin 4)) (k := (3 : Fin 4))
    (l := (0 : Fin 4)) (q := (2 : Fin 4)) C0 C2 hC0 hC2 h0y h2y
  have hp23 := hguard (j := (2 : Fin 4)) (k := (3 : Fin 4))
    (l := (0 : Fin 4)) (q := (1 : Fin 4)) C0 C1 hC0 hC1 h0y h1y
  have hc01_23 :
      ‖(if I 0 = I 1 then (if I 2 = I 3 then (1 : ℝ) else 0) else 0)‖ ≤ 1 := by
    by_cases h01 : I 0 = I 1 <;> by_cases h23 : I 2 = I 3 <;> simp [h01, h23]
  have hc02_13 :
      ‖(if I 0 = I 2 then (if I 1 = I 3 then (1 : ℝ) else 0) else 0)‖ ≤ 1 := by
    by_cases h02 : I 0 = I 2 <;> by_cases h13 : I 1 = I 3 <;> simp [h02, h13]
  have hc03_12 :
      ‖(if I 0 = I 3 then (if I 1 = I 2 then (1 : ℝ) else 0) else 0)‖ ≤ 1 := by
    by_cases h03 : I 0 = I 3 <;> by_cases h12 : I 1 = I 2 <;> simp [h03, h12]
  have hpoly (a b c d e f g h i j : ℝ) :
      ‖a - b - c - d - e - f - g + h + i + j‖ ≤
        ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ + ‖h‖ + ‖i‖ + ‖j‖ := by
    have hneg :
        ‖a - b - c - d - e - f - g‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ +
          ‖e‖ + ‖f‖ + ‖g‖ := by
      calc
        ‖a - b - c - d - e - f - g‖ ≤
            ‖a - b - c - d‖ + ‖e‖ + ‖f‖ + ‖g‖ :=
          norm_sub_sub_sub_le (a - b - c - d) e f g
        _ ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) + ‖e‖ + ‖f‖ + ‖g‖ := by
          gcongr
          exact norm_sub_sub_sub_le a b c d
    have hadd : ‖h + i + j‖ ≤ ‖h‖ + ‖i‖ + ‖j‖ := by
      calc
        ‖h + i + j‖ ≤ ‖h + i‖ + ‖j‖ := norm_add_le _ _
        _ ≤ (‖h‖ + ‖i‖) + ‖j‖ := by
          gcongr
          exact norm_add_le h i
    calc
      ‖a - b - c - d - e - f - g + h + i + j‖ =
          ‖(a - b - c - d - e - f - g) + (h + i + j)‖ := by
            congr 1
            ring
      _ ≤ ‖a - b - c - d - e - f - g‖ + ‖h + i + j‖ := norm_add_le _ _
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ + ‖h‖ + ‖i‖ + ‖j‖ := by
        linarith
  have hmain :
      ‖(embed A y) (I 0) * (embed A y) (I 1) * (embed A y) (I 2) *
          (embed A y) (I 3) -
        (if I 0 = I 1 then (embed A y) (I 2) * (embed A y) (I 3) else 0) -
        (if I 0 = I 2 then (embed A y) (I 1) * (embed A y) (I 3) else 0) -
        (if I 0 = I 3 then (embed A y) (I 1) * (embed A y) (I 2) else 0) -
        (if I 1 = I 2 then (embed A y) (I 0) * (embed A y) (I 3) else 0) -
        (if I 1 = I 3 then (embed A y) (I 0) * (embed A y) (I 2) else 0) -
        (if I 2 = I 3 then (embed A y) (I 0) * (embed A y) (I 1) else 0) +
        (if I 0 = I 1 then (if I 2 = I 3 then 1 else 0) else 0) +
        (if I 0 = I 2 then (if I 1 = I 3 then 1 else 0) else 0) +
        (if I 0 = I 3 then (if I 1 = I 2 then 1 else 0) else 0)‖ ≤
      cprod * (1 + ‖y‖) ^ (4 : ℕ) + csum * (1 + ‖y‖) ^ (2 : ℕ) + 3 := by
    have hprod :
        ‖(embed A y) (I 0) * (embed A y) (I 1) * (embed A y) (I 2) *
            (embed A y) (I 3)‖ ≤ cprod * (1 + ‖y‖) ^ (4 : ℕ) := by
      calc
        _ = ‖(embed A y) (I 0)‖ * ‖(embed A y) (I 1)‖ *
            ‖(embed A y) (I 2)‖ * ‖(embed A y) (I 3)‖ := by simp [norm_mul]
        _ ≤ (C0 * (1 + ‖y‖)) * (C1 * (1 + ‖y‖)) *
            (C2 * (1 + ‖y‖)) * (C3 * (1 + ‖y‖)) := by
              gcongr
        _ = cprod * (1 + ‖y‖) ^ (4 : ℕ) := by
              dsimp [cprod]
              ring
    have hsum := hpoly
      ((embed A y) (I 0) * (embed A y) (I 1) * (embed A y) (I 2) *
        (embed A y) (I 3))
      (if I 0 = I 1 then (embed A y) (I 2) * (embed A y) (I 3) else 0)
      (if I 0 = I 2 then (embed A y) (I 1) * (embed A y) (I 3) else 0)
      (if I 0 = I 3 then (embed A y) (I 1) * (embed A y) (I 2) else 0)
      (if I 1 = I 2 then (embed A y) (I 0) * (embed A y) (I 3) else 0)
      (if I 1 = I 3 then (embed A y) (I 0) * (embed A y) (I 2) else 0)
      (if I 2 = I 3 then (embed A y) (I 0) * (embed A y) (I 1) else 0)
      (if I 0 = I 1 then (if I 2 = I 3 then 1 else 0) else 0)
      (if I 0 = I 2 then (if I 1 = I 3 then 1 else 0) else 0)
      (if I 0 = I 3 then (if I 1 = I 2 then 1 else 0) else 0)
    calc
      _ ≤ ‖(embed A y) (I 0) * (embed A y) (I 1) * (embed A y) (I 2) *
            (embed A y) (I 3)‖ +
          ‖if I 0 = I 1 then (embed A y) (I 2) * (embed A y) (I 3) else 0‖ +
          ‖if I 0 = I 2 then (embed A y) (I 1) * (embed A y) (I 3) else 0‖ +
          ‖if I 0 = I 3 then (embed A y) (I 1) * (embed A y) (I 2) else 0‖ +
          ‖if I 1 = I 2 then (embed A y) (I 0) * (embed A y) (I 3) else 0‖ +
          ‖if I 1 = I 3 then (embed A y) (I 0) * (embed A y) (I 2) else 0‖ +
          ‖if I 2 = I 3 then (embed A y) (I 0) * (embed A y) (I 1) else 0‖ +
          ‖if I 0 = I 1 then (if I 2 = I 3 then (1 : ℝ) else 0) else 0‖ +
          ‖if I 0 = I 2 then (if I 1 = I 3 then (1 : ℝ) else 0) else 0‖ +
          ‖if I 0 = I 3 then (if I 1 = I 2 then (1 : ℝ) else 0) else 0‖ := hsum
      _ ≤ cprod * (1 + ‖y‖) ^ (4 : ℕ) +
          (C2 * C3 + C1 * C3 + C1 * C2 + C0 * C3 + C0 * C2 + C0 * C1) *
            (1 + ‖y‖) ^ (2 : ℕ) + 3 := by
        linarith [hprod, hp01, hp02, hp03, hp12, hp13, hp23,
          hc01_23, hc02_13, hc03_12]
      _ = cprod * (1 + ‖y‖) ^ (4 : ℕ) + csum * (1 + ‖y‖) ^ (2 : ℕ) + 3 := by
        dsimp [csum]
        ring
  have hpow4 : (1 + ‖y‖) ^ (4 : ℕ) ≤ 8 * (1 + ‖y‖ ^ (4 : ℕ)) := by
    have hsq : (1 + ‖y‖) ^ (2 : ℕ) ≤ 2 * (1 + ‖y‖ ^ (2 : ℕ)) := by
      nlinarith [sq_nonneg (‖y‖ - 1)]
    have hsq' : ((1 + ‖y‖) ^ (2 : ℕ)) ^ (2 : ℕ) ≤
        (2 * (1 + ‖y‖ ^ (2 : ℕ))) ^ (2 : ℕ) := by
      exact pow_le_pow_left₀ (by positivity) hsq 2
    have hsq2 : (1 + ‖y‖ ^ (2 : ℕ)) ^ (2 : ℕ) ≤
        2 * (1 + ‖y‖ ^ (4 : ℕ)) := by
      nlinarith [sq_nonneg (‖y‖ ^ (2 : ℕ) - 1)]
    calc
      (1 + ‖y‖) ^ (4 : ℕ) = ((1 + ‖y‖) ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
      _ ≤ (2 * (1 + ‖y‖ ^ (2 : ℕ))) ^ (2 : ℕ) := hsq'
      _ = 4 * (1 + ‖y‖ ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
      _ ≤ 8 * (1 + ‖y‖ ^ (4 : ℕ)) := by nlinarith
  have hpow2 : (1 + ‖y‖) ^ (2 : ℕ) ≤ 8 * (1 + ‖y‖ ^ (4 : ℕ)) := by
    have hbase : 1 + ‖y‖ ≤ (1 + ‖y‖) ^ (2 : ℕ) := by
      nlinarith [sq_nonneg ‖y‖]
    have hbase' : (1 + ‖y‖) ^ (2 : ℕ) ≤ (1 + ‖y‖) ^ (4 : ℕ) := by
      calc
        (1 + ‖y‖) ^ (2 : ℕ) ≤ ((1 + ‖y‖) ^ (2 : ℕ)) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (by positivity) hbase 2
        _ = (1 + ‖y‖) ^ (4 : ℕ) := by ring
    exact hbase'.trans hpow4
  have hcprod : 0 ≤ cprod := by dsimp [cprod]; positivity
  have hcsum : 0 ≤ csum := by dsimp [csum]; positivity
  have hentry_bound :
      ‖hermiteTensorEntry (embed A y) I‖ ≤
        8 * (cprod + csum + 3) * (1 + ‖y‖ ^ (4 : ℕ)) := by
    calc
      ‖hermiteTensorEntry (embed A y) I‖ ≤
          cprod * (1 + ‖y‖) ^ (4 : ℕ) + csum * (1 + ‖y‖) ^ (2 : ℕ) + 3 := by
            rw [hermiteTensorEntry_four_explicit]
            exact hmain
      _ ≤ cprod * (8 * (1 + ‖y‖ ^ (4 : ℕ))) +
          csum * (8 * (1 + ‖y‖ ^ (4 : ℕ))) + 3 := by
        gcongr
      _ ≤ 8 * (cprod + csum + 3) * (1 + ‖y‖ ^ (4 : ℕ)) := by
        nlinarith [sq_nonneg ‖y‖, pow_nonneg hy 4]
  simpa [Real.rpow_natCast] using hentry_bound

lemma contDiff_hermiteTensorEntry_four {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin 4 → Fin n) :
    ContDiff ℝ 1
      (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) := by
  have hentry : (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) =
      (fun z =>
        (embed A z) (I 0) * (embed A z) (I 1) *
            (embed A z) (I 2) * (embed A z) (I 3)
          - (if I 0 = I 1 then (embed A z) (I 2) * (embed A z) (I 3) else 0)
          - (if I 0 = I 2 then (embed A z) (I 1) * (embed A z) (I 3) else 0)
          - (if I 0 = I 3 then (embed A z) (I 1) * (embed A z) (I 2) else 0)
          - (if I 1 = I 2 then (embed A z) (I 0) * (embed A z) (I 3) else 0)
          - (if I 1 = I 3 then (embed A z) (I 0) * (embed A z) (I 2) else 0)
          - (if I 2 = I 3 then (embed A z) (I 0) * (embed A z) (I 1) else 0)
          + (if I 0 = I 1 then (if I 2 = I 3 then 1 else 0) else 0)
          + (if I 0 = I 2 then (if I 1 = I 3 then 1 else 0) else 0)
          + (if I 0 = I 3 then (if I 1 = I 2 then 1 else 0) else 0)) := by
    funext z
    exact hermiteTensorEntry_four_explicit (embed A z) I
  rw [hentry]
  have hlin (i : Fin n) (z : Fin m → ℝ) :
      (embed A z) i = ∑ r : Fin m, A r i * z r := by
    simp [embed, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [hlin]
  by_cases h01 : I 0 = I 1 <;>
    by_cases h02 : I 0 = I 2 <;>
      by_cases h03 : I 0 = I 3 <;>
        by_cases h12 : I 1 = I 2 <;>
          by_cases h13 : I 1 = I 3 <;>
            by_cases h23 : I 2 = I 3 <;>
              simp [h01, h02, h03, h12, h13, h23, eq_comm] <;> fun_prop

set_option maxHeartbeats 2000000 in
lemma hermiteTensorEntry_four_fderiv_polynomial_growth {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin 4 → Fin n) :
    ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ y : Fin m → ℝ,
        ‖fderiv ℝ (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) y‖ ≤
          C * (1 + ‖y‖ ^ p) := by
  have hcont := contDiff_hermiteTensorEntry_four A I
  have hthreeGrowth (p : Fin 4) : ∃ C : ℝ, 0 < C ∧
      ∀ y : Fin m → ℝ,
        ‖hermiteTensorEntry (embed A y) (Fin.removeNth p I)‖ ≤
          C * (1 + ‖y‖ ^ (3 : ℕ)) := by
    obtain ⟨C0, hC0, h0⟩ :=
      embed_coord_polynomial_growth A ((Fin.removeNth p I) 0)
    obtain ⟨C1, hC1, h1⟩ :=
      embed_coord_polynomial_growth A ((Fin.removeNth p I) 1)
    obtain ⟨C2, hC2, h2⟩ :=
      embed_coord_polynomial_growth A ((Fin.removeNth p I) 2)
    let cprod : ℝ := C0 * C1 * C2
    let csum : ℝ := C0 + C1 + C2
    refine ⟨8 * (cprod + csum), by positivity, ?_⟩
    intro y
    have hy : 0 ≤ ‖y‖ := norm_nonneg y
    have h0y : ‖(embed A y) ((Fin.removeNth p I) 0)‖ ≤ C0 * (1 + ‖y‖) :=
      h0 y
    have h1y : ‖(embed A y) ((Fin.removeNth p I) 1)‖ ≤ C1 * (1 + ‖y‖) :=
      h1 y
    have h2y : ‖(embed A y) ((Fin.removeNth p I) 2)‖ ≤ C2 * (1 + ‖y‖) :=
      h2 y
    have hd2 :
        ‖if (Fin.removeNth p I) 0 = (Fin.removeNth p I) 1 then
            (embed A y) ((Fin.removeNth p I) 2) else 0‖ ≤ C2 * (1 + ‖y‖) := by
      by_cases h : (Fin.removeNth p I) 0 = (Fin.removeNth p I) 1
      · simpa [h, Real.norm_eq_abs] using h2y
      · simp [h]
        positivity
    have hd3 :
        ‖if (Fin.removeNth p I) 0 = (Fin.removeNth p I) 2 then
            (embed A y) ((Fin.removeNth p I) 1) else 0‖ ≤ C1 * (1 + ‖y‖) := by
      by_cases h : (Fin.removeNth p I) 0 = (Fin.removeNth p I) 2
      · simpa [h, Real.norm_eq_abs] using h1y
      · simp [h]
        positivity
    have hd4 :
        ‖if (Fin.removeNth p I) 1 = (Fin.removeNth p I) 2 then
            (embed A y) ((Fin.removeNth p I) 0) else 0‖ ≤ C0 * (1 + ‖y‖) := by
      by_cases h : (Fin.removeNth p I) 1 = (Fin.removeNth p I) 2
      · simpa [h, Real.norm_eq_abs] using h0y
      · simp [h]
        positivity
    have hprod :
        ‖(embed A y) ((Fin.removeNth p I) 0) *
            (embed A y) ((Fin.removeNth p I) 1) *
            (embed A y) ((Fin.removeNth p I) 2)‖ ≤
          (C0 * (1 + ‖y‖)) * (C1 * (1 + ‖y‖)) *
            (C2 * (1 + ‖y‖)) := by
      calc
        ‖(embed A y) ((Fin.removeNth p I) 0) *
              (embed A y) ((Fin.removeNth p I) 1) *
              (embed A y) ((Fin.removeNth p I) 2)‖ =
            ‖(embed A y) ((Fin.removeNth p I) 0)‖ *
              ‖(embed A y) ((Fin.removeNth p I) 1)‖ *
              ‖(embed A y) ((Fin.removeNth p I) 2)‖ := by
                simp [norm_mul]
        _ ≤ (C0 * (1 + ‖y‖)) * (C1 * (1 + ‖y‖)) *
              (C2 * (1 + ‖y‖)) := by
                gcongr
    rw [hermiteTensorEntry_three]
    have hmain :
        ‖(embed A y) ((Fin.removeNth p I) 0) *
              (embed A y) ((Fin.removeNth p I) 1) *
              (embed A y) ((Fin.removeNth p I) 2) -
            (if (Fin.removeNth p I) 0 = (Fin.removeNth p I) 1 then
              (embed A y) ((Fin.removeNth p I) 2) else 0) -
            (if (Fin.removeNth p I) 0 = (Fin.removeNth p I) 2 then
              (embed A y) ((Fin.removeNth p I) 1) else 0) -
            (if (Fin.removeNth p I) 1 = (Fin.removeNth p I) 2 then
              (embed A y) ((Fin.removeNth p I) 0) else 0)‖ ≤
          cprod * (1 + ‖y‖) ^ (3 : ℕ) + csum * (1 + ‖y‖) := by
      calc
        _ ≤ ‖(embed A y) ((Fin.removeNth p I) 0) *
              (embed A y) ((Fin.removeNth p I) 1) *
              (embed A y) ((Fin.removeNth p I) 2)‖ +
            ‖if (Fin.removeNth p I) 0 = (Fin.removeNth p I) 1 then
              (embed A y) ((Fin.removeNth p I) 2) else 0‖ +
            ‖if (Fin.removeNth p I) 0 = (Fin.removeNth p I) 2 then
              (embed A y) ((Fin.removeNth p I) 1) else 0‖ +
            ‖if (Fin.removeNth p I) 1 = (Fin.removeNth p I) 2 then
              (embed A y) ((Fin.removeNth p I) 0) else 0‖ :=
              norm_sub_sub_sub_le _ _ _ _
        _ ≤ (C0 * (1 + ‖y‖)) * (C1 * (1 + ‖y‖)) *
              (C2 * (1 + ‖y‖)) + C2 * (1 + ‖y‖) +
              C1 * (1 + ‖y‖) + C0 * (1 + ‖y‖) := by
                gcongr
        _ = cprod * (1 + ‖y‖) ^ (3 : ℕ) + csum * (1 + ‖y‖) := by
                dsimp [cprod, csum]
                ring
    have hpow : (1 + ‖y‖) ^ (3 : ℕ) ≤ 8 * (1 + ‖y‖ ^ (3 : ℕ)) :=
      one_add_cube_bound hy
    have hlin : 1 + ‖y‖ ≤ 8 * (1 + ‖y‖ ^ (3 : ℕ)) := by
      have hbase : 1 + ‖y‖ ≤ (1 + ‖y‖) ^ (3 : ℕ) := by
        nlinarith [sq_nonneg ‖y‖, mul_nonneg hy (sq_nonneg ‖y‖)]
      exact hbase.trans hpow
    have hP : 0 ≤ cprod := by
      dsimp [cprod]
      positivity
    have hS : 0 ≤ csum := by
      dsimp [csum]
      positivity
    have hbound :
        ‖(embed A y) ((Fin.removeNth p I) 0) *
              (embed A y) ((Fin.removeNth p I) 1) *
              (embed A y) ((Fin.removeNth p I) 2) -
            (if (Fin.removeNth p I) 0 = (Fin.removeNth p I) 1 then
              (embed A y) ((Fin.removeNth p I) 2) else 0) -
            (if (Fin.removeNth p I) 0 = (Fin.removeNth p I) 2 then
              (embed A y) ((Fin.removeNth p I) 1) else 0) -
            (if (Fin.removeNth p I) 1 = (Fin.removeNth p I) 2 then
              (embed A y) ((Fin.removeNth p I) 0) else 0)‖ ≤
          8 * (cprod + csum) * (1 + ‖y‖ ^ (3 : ℕ)) := by
      calc
        _ ≤ cprod * (1 + ‖y‖) ^ (3 : ℕ) + csum * (1 + ‖y‖) := hmain
        _ ≤ cprod * (8 * (1 + ‖y‖ ^ (3 : ℕ))) +
              csum * (8 * (1 + ‖y‖ ^ (3 : ℕ))) := by
                exact add_le_add
                  (mul_le_mul_of_nonneg_left hpow hP)
                  (mul_le_mul_of_nonneg_left hlin hS)
        _ ≤ 8 * (cprod + csum) * (1 + ‖y‖ ^ (3 : ℕ)) := by
          ring_nf
          exact le_rfl
    simpa [Real.rpow_natCast] using hbound
  choose C hCpos hC using hthreeGrowth
  let D : Fin m → ℝ := fun a =>
    ∑ p : Fin 4, ‖A a (I p)‖ * C p
  let Dsum : ℝ := ∑ a : Fin m, D a
  have hDnonneg (a : Fin m) : 0 ≤ D a := by
    dsimp [D]
    apply Finset.sum_nonneg
    intro p hp
    exact mul_nonneg (norm_nonneg (A a (I p))) (le_of_lt (hCpos p))
  have hDsum_nonneg : 0 ≤ Dsum := by
    dsimp [Dsum]
    exact Finset.sum_nonneg (fun a _ => hDnonneg a)
  refine ⟨8 * (Dsum + 1), 3, by positivity, by norm_num, ?_⟩
  intro y
  have hgrad (y : Fin m → ℝ) (a : Fin m) :
      ‖Gaussian.gradient' (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) y a‖ ≤
        D a * (1 + ‖y‖ ^ (3 : ℕ)) := by
    rw [gradient_hermiteTensorEntry_restrict (k := 3)]
    calc
      ‖∑ p : Fin 4, A a (I p) *
          hermiteTensorEntry (embed A y) (Fin.removeNth p I)‖ ≤
          ∑ p : Fin 4, ‖A a (I p) *
            hermiteTensorEntry (embed A y) (Fin.removeNth p I)‖ := by
              exact norm_sum_le (s := (Finset.univ : Finset (Fin 4)))
                (f := fun p : Fin 4 => A a (I p) *
                  hermiteTensorEntry (embed A y) (Fin.removeNth p I))
      _ ≤ ∑ p : Fin 4, ‖A a (I p)‖ * (C p * (1 + ‖y‖ ^ (3 : ℕ))) := by
            apply Finset.sum_le_sum
            intro p hp
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hC p y) (norm_nonneg _)
      _ = D a * (1 + ‖y‖ ^ (3 : ℕ)) := by
            dsimp [D]
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro p hp
            ring
  have hfd (y : Fin m → ℝ) :
      ‖fderiv ℝ (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) y‖ ≤
        Dsum * (1 + ‖y‖ ^ (3 : ℕ)) := by
    calc
      _ ≤ ∑ a : Fin m,
          ‖Gaussian.gradient' (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) y a‖ :=
        Gaussian.OrnsteinUhlenbeck.norm_fderiv_le_sum_norm_gradient'
          (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) hcont y
      _ ≤ ∑ a : Fin m, D a * (1 + ‖y‖ ^ (3 : ℕ)) :=
        by
          apply Finset.sum_le_sum
          intro a ha
          exact hgrad y a
      _ = Dsum * (1 + ‖y‖ ^ (3 : ℕ)) := by
        simp [Dsum, Finset.sum_mul]
  calc
    ‖fderiv ℝ (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) y‖ ≤
        Dsum * (1 + ‖y‖ ^ (3 : ℕ)) := hfd y
    _ ≤ 8 * (Dsum + 1) * (1 + ‖y‖ ^ (3 : ℕ)) := by
      have hfactor : 0 ≤ 1 + ‖y‖ ^ (3 : ℕ) := by positivity
      nlinarith
    _ ≤ 8 * (Dsum + 1) * (1 + ‖y‖ ^ (3 : ℝ)) := by
      simp

set_option maxHeartbeats 4000000 in
lemma integral_hermiteTensorEntry_four_mul_two_pair_gaussianIBP {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin 4 → Fin n)
    (a b : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y (pairIndexTwo a b)
          ∂(_root_.gaussianPi m) =
      ∫ y : Fin m → ℝ,
        y a * Gaussian.gradient' (fun z : Fin m → ℝ =>
          hermiteTensorEntry (embed A z) I) y b
          ∂(_root_.gaussianPi m) := by
  let F : (Fin m → ℝ) → ℝ := fun z => hermiteTensorEntry (embed A z) I
  let δ : ℝ := if a = b then 1 else 0
  change (∫ y : Fin m → ℝ,
      F y * hermiteTensorEntry y (pairIndexTwo a b) ∂(_root_.gaussianPi m)) =
    ∫ y : Fin m → ℝ, y a * Gaussian.gradient' F y b ∂(_root_.gaussianPi m)
  obtain ⟨C, p, hC, hp, hF⟩ := hermiteTensorEntry_four_polynomial_growth A I
  obtain ⟨C', p', hC', hp', hF'⟩ :=
    hermiteTensorEntry_four_fderiv_polynomial_growth A I
  have hF_point (z : Fin m → ℝ) :
      ‖F z‖ ≤ C * (1 + ‖z‖ ^ p) := by
    simpa [F] using hF z
  have hFderiv_point (z : Fin m → ℝ) :
      ‖fderiv ℝ F z‖ ≤ C' * (1 + ‖z‖ ^ p') := by
    simpa [F] using hF' z
  have hF_cont : ContDiff ℝ 1 F := by
    simpa [F] using contDiff_hermiteTensorEntry_four A I
  have hcoord_cont : ContDiff ℝ 1 (fun z : Fin m → ℝ => z a) := by
    fun_prop
  have hcoord_growth (z : Fin m → ℝ) :
      ‖z a‖ ≤ 1 * (1 + ‖z‖ ^ (1 : ℝ)) := by
    calc
      ‖z a‖ ≤ ‖z‖ := norm_le_pi_norm z a
      _ ≤ 1 * (1 + ‖z‖ ^ (1 : ℝ)) := by
        simp only [Real.rpow_one]
        nlinarith [norm_nonneg z]
  have hprod_growth : ∃ Cg q : ℝ, 0 < Cg ∧ 0 ≤ q ∧
      ∀ z : Fin m → ℝ,
        ‖F z * z a‖ ≤ Cg * (1 + ‖z‖ ^ q) := by
    refine ⟨4 * C, p + 1, by positivity, by linarith, ?_⟩
    intro z
    calc
      ‖F z * z a‖ = ‖F z‖ * ‖z a‖ := norm_mul _ _
      _ ≤ (C * (1 + ‖z‖ ^ p)) *
          (1 * (1 + ‖z‖ ^ (1 : ℝ))) := by
        exact mul_le_mul (hF_point z) (hcoord_growth z)
          (norm_nonneg _) (by positivity)
      _ = C * ((1 + ‖z‖ ^ p) * (1 + ‖z‖ ^ (1 : ℝ))) := by ring
      _ ≤ C * (4 * (1 + ‖z‖ ^ (p + 1))) := by
        exact mul_le_mul_of_nonneg_left
          (Gaussian.polyGrowthProductExponentSumBoundNorm hp (by norm_num) z)
          (le_of_lt hC)
      _ = 4 * C * (1 + ‖z‖ ^ (p + 1)) := by ring
  have hcoord_grad (z : Fin m → ℝ) (i : Fin m) :
      Gaussian.gradient' (fun w : Fin m → ℝ => w a) z i =
        if i = a then 1 else 0 := by
    rw [Gaussian.gradient'_apply_eq_fderiv_pi_single _ _
      (hcoord_cont.differentiable_one.differentiableAt) i]
    rw [(hasFDerivAt_apply a z).fderiv]
    by_cases hia : i = a
    · subst i
      simp
    · have hai : a ≠ i := by
        intro h
        exact hia h.symm
      simp [ContinuousLinearMap.proj_apply, hia, hai]
  have hcoord_fderiv (z : Fin m → ℝ) :
      ‖fderiv ℝ (fun w : Fin m → ℝ => w a) z‖ ≤ 1 := by
    calc
      ‖fderiv ℝ (fun w : Fin m → ℝ => w a) z‖ ≤
          ∑ i : Fin m, ‖Gaussian.gradient' (fun w : Fin m → ℝ => w a) z i‖ :=
        Gaussian.OrnsteinUhlenbeck.norm_fderiv_le_sum_norm_gradient'
          (fun w : Fin m → ℝ => w a) hcoord_cont z
      _ = 1 := by
        simp only [hcoord_grad z, Real.norm_eq_abs, abs_ite, abs_one, abs_zero]
        exact Fintype.sum_ite_eq' (ι := Fin m) (i := a)
          (f := fun _ : Fin m => (1 : ℝ))
  have hprod_rule (z : Fin m → ℝ) :
      fderiv ℝ (fun w : Fin m → ℝ => F w * w a) z =
        F z • fderiv ℝ (fun w : Fin m → ℝ => w a) z +
          (z a) • fderiv ℝ F z := by
    have hfun : (fun w : Fin m → ℝ => F w * w a) =
        F * (fun w : Fin m → ℝ => w a) := by
      rfl
    rw [hfun]
    exact fderiv_mul (hF_cont.differentiable_one.differentiableAt)
      (hcoord_cont.differentiable_one.differentiableAt)
  have hprod_fderiv_growth : ∃ Cg q : ℝ, 0 < Cg ∧ 0 ≤ q ∧
      ∀ z : Fin m → ℝ,
        ‖fderiv ℝ (fun w : Fin m → ℝ => F w * w a) z‖ ≤
          Cg * (1 + ‖z‖ ^ q) := by
    have hq : 0 ≤ p' + 1 := by linarith
    let q : ℝ := max p (p' + 1)
    refine ⟨16 * (C + C'), q, by positivity, ?_, ?_⟩
    · dsimp [q]
      exact le_trans hp (le_max_left _ _)
    intro z
    have hterm1 :
        ‖F z‖ * ‖fderiv ℝ (fun w : Fin m → ℝ => w a) z‖ ≤
          C * (1 + ‖z‖ ^ p) := by
      calc
        ‖F z‖ * ‖fderiv ℝ (fun w : Fin m → ℝ => w a) z‖ ≤
            (C * (1 + ‖z‖ ^ p)) * 1 := by
          exact mul_le_mul (hF_point z) (hcoord_fderiv z)
            (norm_nonneg _) (by positivity)
        _ = C * (1 + ‖z‖ ^ p) := by ring
    have hterm2 :
        ‖z a‖ * ‖fderiv ℝ F z‖ ≤
          4 * C' * (1 + ‖z‖ ^ (p' + 1)) := by
      calc
        ‖z a‖ * ‖fderiv ℝ F z‖ ≤
            (1 * (1 + ‖z‖ ^ (1 : ℝ))) *
              (C' * (1 + ‖z‖ ^ p')) := by
          exact mul_le_mul (hcoord_growth z) (hFderiv_point z)
            (norm_nonneg _) (by positivity)
        _ = C' * ((1 + ‖z‖ ^ (1 : ℝ)) * (1 + ‖z‖ ^ p')) := by ring
        _ ≤ C' * (4 * (1 + ‖z‖ ^ (1 + p'))) := by
          exact mul_le_mul_of_nonneg_left
            (Gaussian.polyGrowthProductExponentSumBoundNorm (by norm_num) hp' z)
            (le_of_lt hC')
        _ = 4 * C' * (1 + ‖z‖ ^ (p' + 1)) := by ring_nf
    have hsum :
        1 + ‖z‖ ^ p + (1 + ‖z‖ ^ (p' + 1)) ≤
          4 * (1 + ‖z‖ ^ q) := by
      dsimp [q]
      exact Gaussian.poly_sum_le_max hp hq (norm_nonneg z)
    calc
      ‖fderiv ℝ (fun w : Fin m → ℝ => F w * w a) z‖ =
          ‖F z • fderiv ℝ (fun w : Fin m → ℝ => w a) z +
            (z a) • fderiv ℝ F z‖ := by rw [hprod_rule z]
      _ ≤ ‖F z • fderiv ℝ (fun w : Fin m → ℝ => w a) z‖ +
            ‖(z a) • fderiv ℝ F z‖ := norm_add_le _ _
      _ = ‖F z‖ * ‖fderiv ℝ (fun w : Fin m → ℝ => w a) z‖ +
            ‖z a‖ * ‖fderiv ℝ F z‖ := by simp only [norm_smul]
      _ ≤ C * (1 + ‖z‖ ^ p) + 4 * C' * (1 + ‖z‖ ^ (p' + 1)) :=
        add_le_add hterm1 hterm2
      _ ≤ 4 * (C + C') *
          ((1 + ‖z‖ ^ p) + (1 + ‖z‖ ^ (p' + 1))) := by
        have hC0 : 0 ≤ C := le_of_lt hC
        have hC'0 : 0 ≤ C' := le_of_lt hC'
        have hX : 0 ≤ 1 + ‖z‖ ^ p := by positivity
        have hY : 0 ≤ 1 + ‖z‖ ^ (p' + 1) := by positivity
        nlinarith [mul_nonneg hC0 hX, mul_nonneg hC0 hY,
          mul_nonneg hC'0 hX, mul_nonneg hC'0 hY]
      _ ≤ 4 * (C + C') * (4 * (1 + ‖z‖ ^ q)) := by
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 16 * (C + C') * (1 + ‖z‖ ^ q) := by ring
  have hIBP := Gaussian.gaussianIBP_poly
    (g := fun z : Fin m → ℝ => F z * z a) (i := b)
    ((hF_cont.mul hcoord_cont).differentiable_one)
    hprod_growth hprod_fderiv_growth
  have hIBP' :
      ∫ y : Fin m → ℝ, y b * (F y * y a) ∂(_root_.gaussianPi m) =
        ∫ y : Fin m → ℝ,
          Gaussian.gradient' (fun z : Fin m → ℝ => F z * z a) y b
            ∂(_root_.gaussianPi m) := by
    simpa only [_root_.gaussianPi] using hIBP
  have hpoly_mem : ∀ (k : ℕ) (J : Fin k → Fin n),
      MemLp (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) 2
        (_root_.gaussianPi m) := by
    intro k J
    have hmem := memLp_mvEval (restrictPoly A (hermiteMv (multIdx J)))
    have hfun :
        (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) =
          mvEval (restrictPoly A (hermiteMv (multIdx J))) := by
      funext y
      rw [mvEval_restrictPoly]
      simpa [hermiteTensorEntry] using
        (congrFun (mvEval_hermiteMv (n := n) (multIdx J)) (embed A y)).symm
    rw [hfun]
    exact hmem
  have hy_mem : ∀ c : Fin m,
      MemLp (fun y : Fin m → ℝ => y c) 2 (_root_.gaussianPi m) := by
    intro c
    let v : Fin m → ℝ := fun r => if r = c then 1 else 0
    have hmem : MemLp (fun y : Fin m → ℝ => Gaussian.linearFunctional v y) 2
        (_root_.gaussianPi m) :=
      (memLp_two_iff_integrable_sq
        (Gaussian.linearFunctional_measurable v).aestronglyMeasurable).2
        (Gaussian.integrable_sq_linearFunctional v)
    have hfun : (fun y : Fin m → ℝ => Gaussian.linearFunctional v y) =
        (fun y => y c) := by
      funext y
      simp [v, Gaussian.linearFunctional]
    rw [← hfun]
    exact hmem
  have hF_h2_int :
      Integrable (fun y : Fin m → ℝ =>
        F y * hermiteTensorEntry y (pairIndexTwo a b))
        (_root_.gaussianPi m) := by
    change Integrable (fun y : Fin m → ℝ =>
      hermiteTensorEntry (embed A y) I *
        Gaussian.hermiteMulti (multIdx (pairIndexTwo a b)) y)
      (_root_.gaussianPi m)
    exact (hpoly_mem 4 I).integrable_mul
      (hermiteMulti_memLp_two_gaussianPi (n := m)
        (multIdx (pairIndexTwo a b)))
  have hF_int : Integrable F (_root_.gaussianPi m) := by
    simpa [F] using (hpoly_mem 4 I).integrable (by norm_num)
  have hpair (y : Fin m → ℝ) :
      hermiteTensorEntry y (pairIndexTwo a b) = y a * y b - δ := by
    dsimp [δ]
    rw [hermiteTensorEntry_two, pairIndexTwo_apply_zero,
      pairIndexTwo_apply_one]
  have hF_const_int :
      Integrable (fun y : Fin m → ℝ => δ * F y)
        (_root_.gaussianPi m) := hF_int.const_mul δ
  have hgradF_mul_int :
      Integrable (fun y : Fin m → ℝ => Gaussian.gradient' F y b * y a)
        (_root_.gaussianPi m) := by
    have hpoint :
        (fun y : Fin m → ℝ => Gaussian.gradient' F y b * y a) =
          (fun y : Fin m → ℝ => ∑ p : Fin 4,
            A b (I p) *
              (hermiteTensorEntry (embed A y) (Fin.removeNth p I) * y a)) := by
      funext y
      change Gaussian.gradient' (fun z : Fin m → ℝ =>
        hermiteTensorEntry (embed A z) I) y b * y a = _
      rw [gradient_hermiteTensorEntry_restrict (k := 3), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    rw [hpoint]
    exact integrable_finsetSum _ (fun p _ =>
      (hpoly_mem 3 (Fin.removeNth p I)).integrable_mul (hy_mem a) |>.const_mul _)
  have hgrad_product (z : Fin m → ℝ) :
      Gaussian.gradient' (fun w : Fin m → ℝ => F w * w a) z b =
        Gaussian.gradient' F z b * z a + δ * F z := by
    have hfun : (fun w : Fin m → ℝ => F w * w a) =
        F * (fun w : Fin m → ℝ => w a) := by
      rfl
    rw [hfun]
    have h := Gaussian.gradient'_mul F (fun w : Fin m → ℝ => w a) z
      (hF_cont.differentiable_one.differentiableAt)
      (hcoord_cont.differentiable_one.differentiableAt) b
    rw [hcoord_grad z b] at h
    by_cases hab : a = b
    · subst b
      simpa [δ] using h
    · have hba : b ≠ a := by
        intro h
        exact hab h.symm
      simpa [δ, hab, hba] using h
  have hF_pair_int :
      Integrable (fun y : Fin m → ℝ => F y * (y a * y b - δ))
        (_root_.gaussianPi m) := by
    apply hF_h2_int.congr
    filter_upwards [] with y
    rw [hpair y]
  have hF_yayb_int :
      Integrable (fun y : Fin m → ℝ => F y * y a * y b)
        (_root_.gaussianPi m) := by
    have hsum := hF_pair_int.add hF_const_int
    apply hsum.congr
    filter_upwards [] with y
    dsimp
    ring
  have hleft :
      (∫ y : Fin m → ℝ, y b * (F y * y a) ∂(_root_.gaussianPi m)) =
        ∫ y : Fin m → ℝ, F y * y a * y b ∂(_root_.gaussianPi m) := by
    apply integral_congr_ae
    filter_upwards [] with y
    ring
  have hright :
      (∫ y : Fin m → ℝ,
          Gaussian.gradient' (fun z : Fin m → ℝ => F z * z a) y b
            ∂(_root_.gaussianPi m)) =
        (∫ y : Fin m → ℝ, Gaussian.gradient' F y b * y a
            ∂(_root_.gaussianPi m)) +
          ∫ y : Fin m → ℝ, δ * F y ∂(_root_.gaussianPi m) := by
    calc
      _ = ∫ y : Fin m → ℝ,
          (Gaussian.gradient' F y b * y a + δ * F y)
            ∂(_root_.gaussianPi m) := by
        apply integral_congr_ae
        filter_upwards [] with y
        exact hgrad_product y
      _ = _ := by
        simpa only [Pi.add_apply] using
          (MeasureTheory.integral_add hgradF_mul_int hF_const_int)
  have hmain :
      (∫ y : Fin m → ℝ, F y * (y a * y b - δ)
        ∂(_root_.gaussianPi m)) =
        ∫ y : Fin m → ℝ, Gaussian.gradient' F y b * y a
          ∂(_root_.gaussianPi m) := by
    calc
      _ = (∫ y : Fin m → ℝ, F y * y a * y b
            ∂(_root_.gaussianPi m)) -
          ∫ y : Fin m → ℝ, δ * F y ∂(_root_.gaussianPi m) := by
        rw [show (fun y : Fin m → ℝ => F y * (y a * y b - δ)) =
          (fun y => F y * y a * y b - δ * F y) by
            funext y
            ring]
        exact integral_sub hF_yayb_int hF_const_int
      _ = (∫ y : Fin m → ℝ, y b * (F y * y a)
            ∂(_root_.gaussianPi m)) -
          ∫ y : Fin m → ℝ, δ * F y ∂(_root_.gaussianPi m) := by
        rw [hleft]
      _ = (∫ y : Fin m → ℝ,
          Gaussian.gradient' (fun z : Fin m → ℝ => F z * z a) y b
            ∂(_root_.gaussianPi m)) -
          ∫ y : Fin m → ℝ, δ * F y ∂(_root_.gaussianPi m) := by
        rw [hIBP']
      _ = ((∫ y : Fin m → ℝ, Gaussian.gradient' F y b * y a
              ∂(_root_.gaussianPi m)) +
            ∫ y : Fin m → ℝ, δ * F y ∂(_root_.gaussianPi m)) -
          ∫ y : Fin m → ℝ, δ * F y ∂(_root_.gaussianPi m) := by
        rw [hright]
      _ = _ := by ring
  calc
    ∫ y : Fin m → ℝ,
        F y * hermiteTensorEntry y (pairIndexTwo a b)
          ∂(_root_.gaussianPi m) =
      ∫ y : Fin m → ℝ, F y * (y a * y b - δ)
        ∂(_root_.gaussianPi m) := by
          apply integral_congr_ae
          filter_upwards [] with y
          rw [hpair y]
    _ = ∫ y : Fin m → ℝ, Gaussian.gradient' F y b * y a
        ∂(_root_.gaussianPi m) := hmain
    _ = ∫ y : Fin m → ℝ, y a * Gaussian.gradient' F y b
        ∂(_root_.gaussianPi m) := by
          apply integral_congr_ae
          filter_upwards [] with y
          ring

set_option maxHeartbeats 4000000 in
lemma integral_hermiteTensorEntry_four_mul_two_pair_gaussianIBP_second
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin 4 → Fin n)
    (a b : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y (pairIndexTwo a b)
          ∂(_root_.gaussianPi m) =
      ∫ y : Fin m → ℝ,
        Gaussian.gradient' (fun z : Fin m → ℝ =>
          Gaussian.gradient' (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I) z b) y a
          ∂(_root_.gaussianPi m) := by
  classical
  let F : (Fin m → ℝ) → ℝ := fun z => hermiteTensorEntry (embed A z) I
  have hF : ContDiff ℝ 2 F := by
    simpa [F] using contDiff_hermiteTensorEntry_restrict A I
  have hF_growth : ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ z : Fin m → ℝ, ‖fderiv ℝ F z‖ ≤ C * (1 + ‖z‖ ^ p) := by
    simpa [F] using hermiteTensorEntry_four_fderiv_polynomial_growth A I
  have hsecond_growth : ∀ j : Fin m, ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ z : Fin m → ℝ,
        ‖fderiv ℝ (fun w : Fin m → ℝ => Gaussian.gradient' F w j) z‖ ≤
          C * (1 + ‖z‖ ^ p) := by
    intro j
    have hG : ContDiff ℝ 1
        (fun z : Fin m → ℝ => Gaussian.gradient' F z j) := by
      have hFderiv_c1 : ContDiff ℝ 1 (fderiv ℝ F) :=
        hF.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      have hEq : (fun z : Fin m → ℝ => Gaussian.gradient' F z j) =
          (fun z : Fin m → ℝ => fderiv ℝ F z (Pi.single j 1)) := by
        funext z
        exact Gaussian.gradient'_apply_eq_fderiv_pi_single' F hF z j
      rw [hEq]
      exact hFderiv_c1.clm_apply contDiff_const
    have htwo : ∀ p : Fin 4, ∀ q : Fin 3, ∃ C : ℝ, 0 < C ∧
        ∀ z : Fin m → ℝ,
          ‖hermiteTensorEntry (embed A z)
            (Fin.removeNth q (Fin.removeNth p I))‖ ≤
            C * (1 + ‖z‖ ^ (2 : ℝ)) := by
      intro p q
      exact hermiteTensorEntry_two_polynomial_growth A _
    choose C hC hCbound using htwo
    let D : Fin m → ℝ := fun i =>
      ∑ p : Fin 4, ∑ q : Fin 3,
        ‖A j (I p)‖ * ‖A i ((Fin.removeNth p I) q)‖ * C p q
    let Dsum : ℝ := ∑ i : Fin m, D i
    have hDnonneg (i : Fin m) : 0 ≤ D i := by
      dsimp [D]
      apply Finset.sum_nonneg
      intro p hp
      apply Finset.sum_nonneg
      intro q hq
      exact mul_nonneg
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (le_of_lt (hC p q))
    have hDsum_nonneg : 0 ≤ Dsum := by
      dsimp [Dsum]
      exact Finset.sum_nonneg (fun i _ => hDnonneg i)
    have hformula (z : Fin m → ℝ) (i : Fin m) :
        Gaussian.gradient' (fun w : Fin m → ℝ => Gaussian.gradient' F w j) z i =
          ∑ p : Fin 4, A j (I p) *
            (∑ q : Fin 3, A i ((Fin.removeNth p I) q) *
              hermiteTensorEntry (embed A z)
                (Fin.removeNth q (Fin.removeNth p I))) := by
      simpa [F] using
        (gradient_gradient_hermiteTensorEntry_restrict
          (A := A) (I := I) (k := 2) (a := j) (b := i) z)
    have hgrad (z : Fin m → ℝ) (i : Fin m) :
        ‖Gaussian.gradient' (fun w : Fin m → ℝ => Gaussian.gradient' F w j) z i‖ ≤
          D i * (1 + ‖z‖ ^ (2 : ℝ)) := by
      rw [hformula z i]
      calc
        ‖∑ p : Fin 4, A j (I p) *
            (∑ q : Fin 3, A i ((Fin.removeNth p I) q) *
              hermiteTensorEntry (embed A z)
                (Fin.removeNth q (Fin.removeNth p I)))‖ ≤
            ∑ p : Fin 4, ‖A j (I p) *
              (∑ q : Fin 3, A i ((Fin.removeNth p I) q) *
                hermiteTensorEntry (embed A z)
                  (Fin.removeNth q (Fin.removeNth p I)))‖ := by
              exact norm_sum_le (s := (Finset.univ : Finset (Fin 4)))
                (f := fun p : Fin 4 => A j (I p) *
                  (∑ q : Fin 3, A i ((Fin.removeNth p I) q) *
                    hermiteTensorEntry (embed A z)
                      (Fin.removeNth q (Fin.removeNth p I))))
        _ ≤ ∑ p : Fin 4, ∑ q : Fin 3,
            ‖A j (I p)‖ * ‖A i ((Fin.removeNth p I) q)‖ *
              (C p q * (1 + ‖z‖ ^ (2 : ℝ))) := by
              apply Finset.sum_le_sum
              intro p hp
              calc
                ‖A j (I p) *
                    (∑ q : Fin 3, A i ((Fin.removeNth p I) q) *
                      hermiteTensorEntry (embed A z)
                        (Fin.removeNth q (Fin.removeNth p I)))‖ =
                    ‖A j (I p)‖ *
                      ‖∑ q : Fin 3, A i ((Fin.removeNth p I) q) *
                        hermiteTensorEntry (embed A z)
                          (Fin.removeNth q (Fin.removeNth p I))‖ := by
                          rw [norm_mul]
                _ ≤ ‖A j (I p)‖ *
                    ∑ q : Fin 3, ‖A i ((Fin.removeNth p I) q) *
                      hermiteTensorEntry (embed A z)
                        (Fin.removeNth q (Fin.removeNth p I))‖ := by
                          exact mul_le_mul_of_nonneg_left
                            (norm_sum_le
                              (s := (Finset.univ : Finset (Fin 3)))
                              (f := fun q : Fin 3 =>
                                A i ((Fin.removeNth p I) q) *
                                  hermiteTensorEntry (embed A z)
                                    (Fin.removeNth q (Fin.removeNth p I))))
                            (norm_nonneg _)
                _ ≤ ‖A j (I p)‖ *
                    ∑ q : Fin 3, ‖A i ((Fin.removeNth p I) q)‖ *
                      (C p q * (1 + ‖z‖ ^ (2 : ℝ))) := by
                          exact mul_le_mul_of_nonneg_left
                            (Finset.sum_le_sum (fun q hq => by
                              rw [norm_mul]
                              exact mul_le_mul_of_nonneg_left
                                (hCbound p q z) (norm_nonneg _)))
                            (norm_nonneg _)
                _ = ∑ q : Fin 3,
                    ‖A j (I p)‖ * ‖A i ((Fin.removeNth p I) q)‖ *
                      (C p q * (1 + ‖z‖ ^ (2 : ℝ))) := by
                          rw [Finset.mul_sum]
                          apply Finset.sum_congr rfl
                          intro q hq
                          ring
        _ = D i * (1 + ‖z‖ ^ (2 : ℝ)) := by
              dsimp [D]
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro p hp
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro q hq
              ring
    refine ⟨Dsum + 1, 2, by positivity, by norm_num, ?_⟩
    intro z
    calc
      ‖fderiv ℝ (fun w : Fin m → ℝ => Gaussian.gradient' F w j) z‖ ≤
          ∑ i : Fin m, ‖Gaussian.gradient' (fun w : Fin m → ℝ => Gaussian.gradient' F w j) z i‖ :=
        Gaussian.OrnsteinUhlenbeck.norm_fderiv_le_sum_norm_gradient'
          (fun w : Fin m → ℝ => Gaussian.gradient' F w j) hG z
      _ ≤ ∑ i : Fin m, D i * (1 + ‖z‖ ^ (2 : ℝ)) := by
        apply Finset.sum_le_sum
        intro i hi
        exact hgrad z i
      _ = Dsum * (1 + ‖z‖ ^ (2 : ℝ)) := by
        simp [Dsum, Finset.sum_mul]
      _ ≤ (Dsum + 1) * (1 + ‖z‖ ^ (2 : ℝ)) := by
        have hfactor : 0 ≤ 1 + ‖z‖ ^ (2 : ℝ) := by positivity
        calc
          Dsum * (1 + ‖z‖ ^ (2 : ℝ)) ≤
              Dsum * (1 + ‖z‖ ^ (2 : ℝ)) +
                (1 + ‖z‖ ^ (2 : ℝ)) := by linarith
          _ = (Dsum + 1) * (1 + ‖z‖ ^ (2 : ℝ)) := by ring
  calc
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y (pairIndexTwo a b)
          ∂(_root_.gaussianPi m) =
      ∫ y : Fin m → ℝ, y a * Gaussian.gradient' F y b
        ∂(_root_.gaussianPi m) := by
          simpa [F] using
            integral_hermiteTensorEntry_four_mul_two_pair_gaussianIBP A I a b
    _ = ∫ y : Fin m → ℝ,
        Gaussian.gradient' (fun z : Fin m → ℝ => Gaussian.gradient' F z b) y a
          ∂(_root_.gaussianPi m) := by
          exact integral_coord_mul_gradient_eq_gradient_gradient F hF hF_growth
            hsecond_growth a b

set_option maxHeartbeats 2000000 in
lemma integral_hermiteTensorEntry_four_mul_two_pair_eq_covariance {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin 4 → Fin n)
    (a b : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y (pairIndexTwo a b)
          ∂(_root_.gaussianPi m) =
      ∑ p : Fin 4, A b (I p) * (
        A a ((Fin.removeNth p I) 0) *
            ((∑ r : Fin m,
                A r ((Fin.removeNth p I) 1) * A r ((Fin.removeNth p I) 2)) -
              (if (Fin.removeNth p I) 1 = (Fin.removeNth p I) 2 then 1 else 0)) +
        A a ((Fin.removeNth p I) 1) *
            ((∑ r : Fin m,
                A r ((Fin.removeNth p I) 0) * A r ((Fin.removeNth p I) 2)) -
              (if (Fin.removeNth p I) 0 = (Fin.removeNth p I) 2 then 1 else 0)) +
        A a ((Fin.removeNth p I) 2) *
            ((∑ r : Fin m,
                A r ((Fin.removeNth p I) 0) * A r ((Fin.removeNth p I) 1)) -
              (if (Fin.removeNth p I) 0 = (Fin.removeNth p I) 1 then 1 else 0))) := by
  classical
  have hpoly_mem : ∀ (k : ℕ) (J : Fin k → Fin n),
      MemLp (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) 2
        (_root_.gaussianPi m) := by
    intro k J
    have hmem := memLp_mvEval (restrictPoly A (hermiteMv (multIdx J)))
    have hfun :
        (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) =
          mvEval (restrictPoly A (hermiteMv (multIdx J))) := by
      funext y
      rw [mvEval_restrictPoly]
      simpa [hermiteTensorEntry] using
        (congrFun (mvEval_hermiteMv (n := n) (multIdx J)) (embed A y)).symm
    rw [hfun]
    exact hmem
  have hy_mem : ∀ c : Fin m,
      MemLp (fun y : Fin m → ℝ => y c) 2 (_root_.gaussianPi m) := by
    intro c
    let v : Fin m → ℝ := fun r => if r = c then 1 else 0
    have hmem : MemLp (fun y : Fin m → ℝ => Gaussian.linearFunctional v y) 2
        (_root_.gaussianPi m) :=
      (memLp_two_iff_integrable_sq
        (Gaussian.linearFunctional_measurable v).aestronglyMeasurable).2
        (Gaussian.integrable_sq_linearFunctional v)
    have hfun : (fun y : Fin m → ℝ => Gaussian.linearFunctional v y) =
        (fun y => y c) := by
      funext y
      simp [v, Gaussian.linearFunctional]
    rw [← hfun]
    exact hmem
  rw [integral_hermiteTensorEntry_four_mul_two_pair_gaussianIBP]
  have hpoint :
      (fun y : Fin m → ℝ =>
        y a * Gaussian.gradient' (fun z : Fin m → ℝ =>
          hermiteTensorEntry (embed A z) I) y b) =
      (fun y : Fin m → ℝ => ∑ p : Fin 4,
        A b (I p) *
          (hermiteTensorEntry (embed A y) (Fin.removeNth p I) * y a)) := by
    funext y
    rw [gradient_hermiteTensorEntry_restrict (k := 3), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    ring
  rw [hpoint, integral_finsetSum]
  · simp_rw [integral_const_mul]
    simp_rw [integral_hermiteTensorEntry_three_mul_coord_eq_covariance]
  · intro p hp
    exact (hpoly_mem 3 (Fin.removeNth p I)).integrable_mul (hy_mem a) |>.const_mul _

set_option maxHeartbeats 1000000 in
lemma integral_hermiteTensorEntry_four_mul_two_pair_eq_normal
    {m n : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (I : Fin 4 → Fin n) (a b : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y (pairIndexTwo a b)
          ∂(_root_.gaussianPi m) =
      -∑ p : Fin 4, A b (I p) * (
        A a ((Fin.removeNth p I) 0) *
            (θ ((Fin.removeNth p I) 1) * θ ((Fin.removeNth p I) 2)) +
        A a ((Fin.removeNth p I) 1) *
            (θ ((Fin.removeNth p I) 0) * θ ((Fin.removeNth p I) 2)) +
        A a ((Fin.removeNth p I) 2) *
            (θ ((Fin.removeNth p I) 0) * θ ((Fin.removeNth p I) 1))) := by
  have hmat : A.transpose * A = projPerpMatrix θ :=
    transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ
  have hentry (i j : Fin n) :
      (∑ r : Fin m, A r i * A r j) - (if i = j then 1 else 0) =
        -(θ i * θ j) := by
    have hmatI := congrFun (congrFun hmat i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at hmatI
    rw [hmatI]
    simp only [projPerpMatrix_apply]
    by_cases hij : i = j <;> simp [hij]
  rw [integral_hermiteTensorEntry_four_mul_two_pair_eq_covariance]
  simp_rw [hentry]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  ring

lemma barycenter_two_restrictPoly_levelTruncMv_four_of_normal {m n : ℕ}
    (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) (a b : Fin m) :
    barycenter 2
        (mvEval (restrictPoly A (levelTruncMv (n := n) 4 f)))
        (pairIndexTwo a b) =
      (Nat.factorial 4 : ℝ)⁻¹ *
        ∑ I : Fin 4 → Fin n, barycenter 4 f I *
          (-∑ p : Fin 4, A b (I p) * (
            A a ((Fin.removeNth p I) 0) *
                (θ ((Fin.removeNth p I) 1) * θ ((Fin.removeNth p I) 2)) +
            A a ((Fin.removeNth p I) 1) *
                (θ ((Fin.removeNth p I) 0) * θ ((Fin.removeNth p I) 2)) +
            A a ((Fin.removeNth p I) 2) *
                (θ ((Fin.removeNth p I) 0) * θ ((Fin.removeNth p I) 1)))) := by
  rw [barycenter_two_restrictPoly_levelTruncMv_four]
  simp_rw [integral_hermiteTensorEntry_four_mul_two_pair_eq_normal hmn A hA hθ hAθ]

lemma norm_sq_levelProjL2_two_restrictPoly_levelTruncMv_four_of_normal {m n : ℕ}
    (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 2
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 4 f)))‖ ^ 2 =
      (2 : ℝ)⁻¹ *
        ∑ a : Fin m, ∑ b : Fin m,
          ((Nat.factorial 4 : ℝ)⁻¹ *
            ∑ I : Fin 4 → Fin n, barycenter 4 f I *
              (-∑ p : Fin 4, A b (I p) * (
                A a ((Fin.removeNth p I) 0) *
                    (θ ((Fin.removeNth p I) 1) * θ ((Fin.removeNth p I) 2)) +
                A a ((Fin.removeNth p I) 1) *
                    (θ ((Fin.removeNth p I) 0) * θ ((Fin.removeNth p I) 2)) +
                A a ((Fin.removeNth p I) 2) *
                    (θ ((Fin.removeNth p I) 0) * θ ((Fin.removeNth p I) 1))))) ^ 2 := by
  rw [norm_sq_levelProjL2_two_mvL2_eq_half_sum_barycenter]
  simp only [twoLowerMatrix]
  simp_rw [barycenter_two_restrictPoly_levelTruncMv_four_of_normal hmn A hA hθ hAθ f]

set_option maxHeartbeats 8000000 in
lemma sum_barycenter_four_normal_contraction_eq_fourSecondLowerMatrix {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ)
    {θ : Fin n → ℝ} (a b : Fin m) :
    ∑ I : Fin 4 → Fin n, barycenter 4 f I *
        (∑ p : Fin 4, A b (I p) * (
          A a ((Fin.removeNth p I) 0) *
              (θ ((Fin.removeNth p I) 1) * θ ((Fin.removeNth p I) 2)) +
          A a ((Fin.removeNth p I) 1) *
              (θ ((Fin.removeNth p I) 0) * θ ((Fin.removeNth p I) 2)) +
          A a ((Fin.removeNth p I) 2) *
              (θ ((Fin.removeNth p I) 0) * θ ((Fin.removeNth p I) 1)))) =
      12 * ∑ k : Fin n, ∑ l : Fin n,
        A a k * A b l * fourSecondLowerMatrix (barycenter 4 f) θ k l := by
  classical
  let T : (Fin 4 → Fin n) → Fin 4 → ℝ := fun I p =>
    barycenter 4 f I * (A b (I p) * (
      A a ((Fin.removeNth p I) 0) *
          (θ ((Fin.removeNth p I) 1) * θ ((Fin.removeNth p I) 2)) +
      A a ((Fin.removeNth p I) 1) *
          (θ ((Fin.removeNth p I) 0) * θ ((Fin.removeNth p I) 2)) +
      A a ((Fin.removeNth p I) 2) *
          (θ ((Fin.removeNth p I) 0) * θ ((Fin.removeNth p I) 1))))
  have hbij (σ : Equiv.Perm (Fin 4)) :
      Function.Bijective (fun I : Fin 4 → Fin n => I ∘ σ) := by
    constructor
    · intro I J hIJ
      funext r
      have h := congrFun hIJ (σ.symm r)
      simpa [Function.comp_apply] using h
    · intro I
      refine ⟨I ∘ σ.symm, ?_⟩
      funext r
      simp [Function.comp_apply]
  have hposition {p : Fin 4} (σ : Equiv.Perm (Fin 4))
      (hp : σ p = 3)
      (hremove : ∀ I : Fin 4 → Fin n,
        Fin.removeNth p (I ∘ σ) = Fin.removeNth 3 I) :
      ∑ I : Fin 4 → Fin n, T I p = ∑ I : Fin 4 → Fin n, T I 3 := by
    have hsum := (hbij σ).sum_comp (fun I : Fin 4 → Fin n => T I p)
    calc
      ∑ I : Fin 4 → Fin n, T I p =
          ∑ I : Fin 4 → Fin n, T (I ∘ σ) p := hsum.symm
      _ = ∑ I : Fin 4 → Fin n, T I 3 := by
        apply Finset.sum_congr rfl
        intro I hI
        dsimp [T]
        rw [barycenter_comp_perm σ f I]
        simp [hp, hremove I]
  let σ0 : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective
      (fun r : Fin 4 =>
        if r = 0 then 3 else if r = 1 then 0 else if r = 2 then 1 else 2)
      (by
        constructor
        · intro x y hxy
          fin_cases x <;> fin_cases y <;> simp_all
        · intro y
          fin_cases y
          · exact ⟨1, by simp⟩
          · exact ⟨2, by simp⟩
          · exact ⟨3, by simp⟩
          · exact ⟨0, by simp⟩)
  let σ1 : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective
      (fun r : Fin 4 =>
        if r = 0 then 0 else if r = 1 then 3 else if r = 2 then 1 else 2)
      (by
        constructor
        · intro x y hxy
          fin_cases x <;> fin_cases y <;> simp_all
        · intro y
          fin_cases y
          · exact ⟨0, by simp⟩
          · exact ⟨2, by simp⟩
          · exact ⟨3, by simp⟩
          · exact ⟨1, by simp⟩)
  let σ2 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hσ0 : σ0 0 = 3 := by
    change (if (0 : Fin 4) = 0 then 3 else
      if (0 : Fin 4) = 1 then 0 else if (0 : Fin 4) = 2 then 1 else 2) = 3
    simp
  have hσ1 : σ1 1 = 3 := by
    change (if (1 : Fin 4) = 0 then 0 else
      if (1 : Fin 4) = 1 then 3 else if (1 : Fin 4) = 2 then 1 else 2) = 3
    simp
  have hσ2 : σ2 2 = 3 := by simp [σ2]
  have hσ0_1 : σ0 1 = 0 := by
    change (if (1 : Fin 4) = 0 then 3 else
      if (1 : Fin 4) = 1 then 0 else if (1 : Fin 4) = 2 then 1 else 2) = 0
    simp
  have hσ0_2 : σ0 2 = 1 := by
    change (if (2 : Fin 4) = 0 then 3 else
      if (2 : Fin 4) = 1 then 0 else if (2 : Fin 4) = 2 then 1 else 2) = 1
    simp
  have hσ0_3 : σ0 3 = 2 := by
    change (if (3 : Fin 4) = 0 then 3 else
      if (3 : Fin 4) = 1 then 0 else if (3 : Fin 4) = 2 then 1 else 2) = 2
    simp
  have hσ1_0 : σ1 0 = 0 := by
    change (if (0 : Fin 4) = 0 then 0 else
      if (0 : Fin 4) = 1 then 3 else if (0 : Fin 4) = 2 then 1 else 2) = 0
    simp
  have hσ1_2 : σ1 2 = 1 := by
    change (if (2 : Fin 4) = 0 then 0 else
      if (2 : Fin 4) = 1 then 3 else if (2 : Fin 4) = 2 then 1 else 2) = 1
    simp
  have hσ1_3 : σ1 3 = 2 := by
    change (if (3 : Fin 4) = 0 then 0 else
      if (3 : Fin 4) = 1 then 3 else if (3 : Fin 4) = 2 then 1 else 2) = 2
    simp
  have hs30 : Fin.succAbove (3 : Fin 4) (0 : Fin 3) = (0 : Fin 4) := by
    decide
  have hs31 : Fin.succAbove (3 : Fin 4) (1 : Fin 3) = (1 : Fin 4) := by
    decide
  have hs32 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = (2 : Fin 4) := by
    decide
  have hs10 : Fin.succAbove (1 : Fin 4) (0 : Fin 3) = (0 : Fin 4) := by
    decide
  have hs11 : Fin.succAbove (1 : Fin 4) (1 : Fin 3) = (2 : Fin 4) := by
    decide
  have hs12 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = (3 : Fin 4) := by
    decide
  have hs20 : Fin.succAbove (2 : Fin 4) (0 : Fin 3) = (0 : Fin 4) := by
    decide
  have hs21 : Fin.succAbove (2 : Fin 4) (1 : Fin 3) = (1 : Fin 4) := by
    decide
  have hremove0 (I : Fin 4 → Fin n) :
      Fin.removeNth 0 (I ∘ σ0) = Fin.removeNth 3 I := by
    funext q
    fin_cases q <;> simp [σ0, hσ0_1, hσ0_2, hσ0_3, Function.comp_apply,
      Fin.removeNth, hs30, hs31, hs32]
  have hremove1 (I : Fin 4 → Fin n) :
      Fin.removeNth 1 (I ∘ σ1) = Fin.removeNth 3 I := by
    funext q
    fin_cases q <;> simp [σ1, hσ1_0, hσ1_2, hσ1_3, Function.comp_apply,
      Fin.removeNth, hs10, hs11, hs12, hs30, hs31, hs32]
  have hs22 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = (3 : Fin 4) := by
    decide
  have hremove2 (I : Fin 4 → Fin n) :
      Fin.removeNth 2 (I ∘ σ2) = Fin.removeNth 3 I := by
    funext q
    fin_cases q <;> simp [σ2, Equiv.swap_apply_def, Function.comp_apply,
      Fin.removeNth, hs20, hs21, hs22, hs30, hs31, hs32]
  have hremove3 (I : Fin 4 → Fin n) :
      Fin.removeNth 3 (I ∘ (Equiv.refl (Fin 4))) = Fin.removeNth 3 I := by
    rfl
  have h0 := hposition σ0 hσ0 hremove0
  have h1 := hposition σ1 hσ1 hremove1
  have h2 := hposition σ2 hσ2 hremove2
  have h3 := hposition (Equiv.refl (Fin 4)) rfl hremove3
  have hcollapse :
      (∑ p : Fin 4, ∑ I : Fin 4 → Fin n, T I p) =
        4 * ∑ I : Fin 4 → Fin n, T I 3 := by
    calc
      (∑ p : Fin 4, ∑ I : Fin 4 → Fin n, T I p) =
          ∑ p : Fin 4, ∑ I : Fin 4 → Fin n, T I 3 := by
            apply Finset.sum_congr rfl
            intro p hp
            fin_cases p
            · exact h0
            · exact h1
            · exact h2
            · exact h3
      _ = 4 * ∑ I : Fin 4 → Fin n, T I 3 := by simp
  let S : ℝ := ∑ k : Fin n, ∑ l : Fin n,
    A a k * A b l * fourSecondLowerMatrix (barycenter 4 f) θ k l
  have hS :
      S = ∑ I : Fin 4 → Fin n,
        barycenter 4 f I *
          (A a (I 2) * A b (I 3) * θ (I 0) * θ (I 1)) := by
    dsimp [S, fourSecondLowerMatrix, fourLowerSliceMatrix]
    have hFubini (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
        (∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          F k l i j) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            F k l i j := by
      calc
        (∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n, F k l i j) =
            ∑ k : Fin n, ∑ i : Fin n, ∑ l : Fin n, ∑ j : Fin n, F k l i j := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [Finset.sum_comm]
        _ = ∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ j : Fin n, F k l i j := by
              rw [Finset.sum_comm]
        _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n, F k l i j := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro k hk
              rw [Finset.sum_comm]
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, F k l i j := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [Finset.sum_comm]
    calc
      (∑ k : Fin n, ∑ l : Fin n,
          A a k * A b l *
            (∑ i : Fin n, ∑ j : Fin n,
              (barycenter 4 f (fourIndex i j k l) * θ i) * θ j)) =
          ∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            A a k * A b l *
              ((barycenter 4 f (fourIndex i j k l) * θ i) * θ j) := by
        apply Finset.sum_congr rfl
        intro k hk
        apply Finset.sum_congr rfl
        intro l hl
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          A a k * A b l *
            ((barycenter 4 f (fourIndex i j k l) * θ i) * θ j) := hFubini _
      _ = ∑ I : Fin 4 → Fin n,
          A a (I 2) * A b (I 3) * barycenter 4 f I * θ (I 0) * θ (I 1) := by
        have h := Fintype.sum_bijective (@fourToIndex n) fourToIndex_bijective
          (fun t : Fin n × Fin n × Fin n × Fin n =>
            A a t.2.2.1 * A b t.2.2.2 * barycenter 4 f (fourToIndex t) *
              θ t.1 * θ t.2.1)
          (fun I : Fin 4 → Fin n =>
            A a (I 2) * A b (I 3) * barycenter 4 f I * θ (I 0) * θ (I 1))
          (fun t => rfl)
        rw [Fintype.sum_prod_type] at h
        simp only [Fintype.sum_prod_type] at h
        simpa [fourToIndex, fourIndex, mul_assoc, mul_comm, mul_left_comm] using h
      _ = ∑ I : Fin 4 → Fin n,
          barycenter 4 f I *
            (A a (I 2) * A b (I 3) * θ (I 0) * θ (I 1)) := by
        apply Finset.sum_congr rfl
        intro I hI
        ring
  let τ02 : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  let τ12 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let G0 : (Fin 4 → Fin n) → ℝ := fun I =>
    barycenter 4 f I *
      (A b (I 3) * (A a (I 0) * (θ (I 1) * θ (I 2))))
  let G1 : (Fin 4 → Fin n) → ℝ := fun I =>
    barycenter 4 f I *
      (A b (I 3) * (A a (I 1) * (θ (I 0) * θ (I 2))))
  let G2 : (Fin 4 → Fin n) → ℝ := fun I =>
    barycenter 4 f I *
      (A b (I 3) * (A a (I 2) * (θ (I 0) * θ (I 1))))
  have hG0 : ∑ I : Fin 4 → Fin n, G0 I = S := by
    calc
      (∑ I : Fin 4 → Fin n, G0 I) =
          ∑ I : Fin 4 → Fin n, G0 (I ∘ τ02) :=
            ((hbij τ02).sum_comp G0).symm
      _ = ∑ I : Fin 4 → Fin n,
          barycenter 4 f I *
            (A a (I 2) * A b (I 3) * θ (I 0) * θ (I 1)) := by
        apply Finset.sum_congr rfl
        intro I hI
        dsimp [G0]
        rw [barycenter_comp_perm τ02 f I]
        have h0 : τ02 0 = 2 := by
          simp [τ02]
        have h1 : τ02 1 = 1 := by
          simp [τ02, Equiv.swap_apply_def]
        have h2 : τ02 2 = 0 := by
          simp [τ02]
        have h3 : τ02 3 = 3 := by
          simp [τ02, Equiv.swap_apply_def]
        rw [h0, h1, h2, h3]
        ring
      _ = S := hS.symm
  have hG1 : ∑ I : Fin 4 → Fin n, G1 I = S := by
    calc
      (∑ I : Fin 4 → Fin n, G1 I) =
          ∑ I : Fin 4 → Fin n, G1 (I ∘ τ12) :=
            ((hbij τ12).sum_comp G1).symm
      _ = ∑ I : Fin 4 → Fin n,
          barycenter 4 f I *
            (A a (I 2) * A b (I 3) * θ (I 0) * θ (I 1)) := by
        apply Finset.sum_congr rfl
        intro I hI
        dsimp [G1]
        rw [barycenter_comp_perm τ12 f I]
        have h0 : τ12 0 = 0 := by
          simp [τ12, Equiv.swap_apply_def]
        have h1 : τ12 1 = 2 := by
          simp [τ12]
        have h2 : τ12 2 = 1 := by
          simp [τ12]
        have h3 : τ12 3 = 3 := by
          simp [τ12, Equiv.swap_apply_def]
        rw [h0, h1, h2, h3]
        ring
      _ = S := hS.symm
  have hG2 : ∑ I : Fin 4 → Fin n, G2 I = S := by
    calc
      (∑ I : Fin 4 → Fin n, G2 I) =
          ∑ I : Fin 4 → Fin n,
            barycenter 4 f I *
              (A a (I 2) * A b (I 3) * θ (I 0) * θ (I 1)) := by
        apply Finset.sum_congr rfl
        intro I hI
        dsimp [G2]
        ring
      _ = S := hS.symm
  have hT3 :
      ∑ I : Fin 4 → Fin n, T I 3 =
        ∑ I : Fin 4 → Fin n, G0 I +
          ∑ I : Fin 4 → Fin n, G1 I +
          ∑ I : Fin 4 → Fin n, G2 I := by
    calc
      (∑ I : Fin 4 → Fin n, T I 3) =
          ∑ I : Fin 4 → Fin n, (G0 I + G1 I + G2 I) := by
        apply Finset.sum_congr rfl
        intro I hI
        dsimp [T, G0, G1, G2]
        simp [Fin.removeNth, hs30, hs31, hs32]
        ring
      _ = ∑ I : Fin 4 → Fin n, G0 I +
          ∑ I : Fin 4 → Fin n, G1 I +
          ∑ I : Fin 4 → Fin n, G2 I := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hcanonical : ∑ I : Fin 4 → Fin n, T I 3 = 3 * S := by
    rw [hT3, hG0, hG1, hG2]
    ring
  calc
    ∑ I : Fin 4 → Fin n, barycenter 4 f I *
        (∑ p : Fin 4, A b (I p) * (
          A a ((Fin.removeNth p I) 0) *
              (θ ((Fin.removeNth p I) 1) * θ ((Fin.removeNth p I) 2)) +
          A a ((Fin.removeNth p I) 1) *
              (θ ((Fin.removeNth p I) 0) * θ ((Fin.removeNth p I) 2)) +
          A a ((Fin.removeNth p I) 2) *
              (θ ((Fin.removeNth p I) 0) * θ ((Fin.removeNth p I) 1)))) =
        ∑ I : Fin 4 → Fin n, ∑ p : Fin 4, T I p := by
          apply Finset.sum_congr rfl
          intro I hI
          simp only [T]
          rw [Finset.mul_sum]
    _ = ∑ p : Fin 4, ∑ I : Fin 4 → Fin n, T I p := by
      rw [Finset.sum_comm]
    _ = 4 * ∑ I : Fin 4 → Fin n, T I 3 := hcollapse
    _ = 4 * (3 * S) := by rw [hcanonical]
    _ = 12 * ∑ k : Fin n, ∑ l : Fin n,
        A a k * A b l * fourSecondLowerMatrix (barycenter 4 f) θ k l := by
          dsimp [S]
          ring

lemma sum_rows_mul_sum_rows_eq_projection {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (u v : Fin n → ℝ) :
    ∑ a : Fin m, (∑ i : Fin n, A a i * u i) *
        (∑ j : Fin n, A a j * v j) =
      ∑ i : Fin n, ∑ j : Fin n,
        u i * v j * (A.transpose * A) i j := by
  classical
  calc
    ∑ a : Fin m, (∑ i : Fin n, A a i * u i) *
        (∑ j : Fin n, A a j * v j) =
        ∑ a : Fin m, ∑ i : Fin n, ∑ j : Fin n,
          (A a i * u i) * (A a j * v j) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_mul_sum]
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin m,
        (A a i * u i) * (A a j * v j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ i : Fin n, ∑ j : Fin n,
        u i * v j * (A.transpose * A) i j := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      calc
        ∑ a : Fin m, (A a i * u i) * (A a j * v j) =
            ∑ a : Fin m, u i * v j * (A a i * A a j) := by
          apply Finset.sum_congr rfl
          intro a ha
          ring
        _ = u i * v j * ∑ a : Fin m, A a i * A a j := by
          rw [Finset.mul_sum]
        _ = u i * v j * (A.transpose * A) i j := by
          congr 2

set_option maxHeartbeats 8000000 in
lemma sum_two_two_row_contraction_sq_eq_double_projection {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (M : Fin n → Fin n → ℝ) :
    ∑ a : Fin m, ∑ b : Fin m,
        (∑ k : Fin n, ∑ l : Fin n,
          A a k * A b l * M k l) ^ 2 =
      ∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
        M k l * M k' l' * (A.transpose * A) k k' *
          (A.transpose * A) l l' := by
  classical
  let V : Fin m → Fin n → ℝ := fun b k =>
    ∑ l : Fin n, A b l * M k l
  have hV (a b : Fin m) :
      ∑ k : Fin n, ∑ l : Fin n,
          A a k * A b l * M k l =
        ∑ k : Fin n, A a k * V b k := by
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [V]
    calc
      (∑ l : Fin n, A a k * A b l * M k l) =
          ∑ l : Fin n, A a k * (A b l * M k l) := by
            apply Finset.sum_congr rfl
            intro l hl
            ring
      _ = A a k * ∑ l : Fin n, A b l * M k l := by
            rw [Finset.mul_sum]
  calc
    ∑ a : Fin m, ∑ b : Fin m,
        (∑ k : Fin n, ∑ l : Fin n,
          A a k * A b l * M k l) ^ 2 =
        ∑ b : Fin m, ∑ a : Fin m,
          (∑ k : Fin n, A a k * V b k) *
            (∑ k' : Fin n, A a k' * V b k') := by
          simp only [pow_two]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro b hb
          apply Finset.sum_congr rfl
          intro a ha
          rw [hV a b]
    _ = ∑ b : Fin m, ∑ k : Fin n, ∑ k' : Fin n,
          V b k * V b k' * (A.transpose * A) k k' := by
          apply Finset.sum_congr rfl
          intro b hb
          simpa using
            (sum_rows_mul_sum_rows_eq_projection A (V b) (V b))
    _ = ∑ k : Fin n, ∑ b : Fin m, ∑ k' : Fin n,
          V b k * V b k' * (A.transpose * A) k k' := by
          rw [Finset.sum_comm]
    _ = ∑ k : Fin n, ∑ k' : Fin n, ∑ b : Fin m,
          V b k * V b k' * (A.transpose * A) k k' := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.sum_comm]
    _ = ∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
          M k l * M k' l' * (A.transpose * A) k k' *
            (A.transpose * A) l l' := by
          apply Finset.sum_congr rfl
          intro k hk
          apply Finset.sum_congr rfl
          intro k' hk'
          have hM := sum_rows_mul_sum_rows_eq_projection A
            (fun l : Fin n => M k l) (fun l : Fin n => M k' l)
          have hM' :
              (∑ b : Fin m, V b k * V b k') =
                ∑ l : Fin n, ∑ l' : Fin n,
                  M k l * M k' l' * (A.transpose * A) l l' := by
            simpa [V] using hM
          calc
            ∑ b : Fin m,
                V b k * V b k' * (A.transpose * A) k k' =
                (∑ b : Fin m, V b k * V b k') *
                  (A.transpose * A) k k' := by
                    rw [Finset.sum_mul]
            _ = (∑ l : Fin n, ∑ l' : Fin n,
                  M k l * M k' l' * (A.transpose * A) l l') *
                (A.transpose * A) k k' := by rw [hM']
            _ = ∑ l : Fin n, ∑ l' : Fin n,
                  M k l * M k' l' * (A.transpose * A) k k' *
                    (A.transpose * A) l l' := by
                    rw [Finset.sum_mul]
                    apply Finset.sum_congr rfl
                    intro l hl
                    rw [Finset.sum_mul]
                    apply Finset.sum_congr rfl
                    intro l' hl'
                    ring

set_option maxHeartbeats 8000000 in
lemma norm_sq_levelProjL2_two_restrictPoly_levelTruncMv_four_of_normal_eq_projection
    {m n : ℕ}
    (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 2
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 4 f)))‖ ^ 2 =
      (8 : ℝ)⁻¹ *
        ∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
          fourSecondLowerMatrix (barycenter 4 f) θ k l *
              fourSecondLowerMatrix (barycenter 4 f) θ k' l' *
            projPerpMatrix θ k k' * projPerpMatrix θ l l' := by
  classical
  let M : Fin n → Fin n → ℝ := fun k l =>
    fourSecondLowerMatrix (barycenter 4 f) θ k l
  let C : Fin m → Fin m → ℝ := fun a b =>
    ∑ k : Fin n, ∑ l : Fin n, A a k * A b l * M k l
  have hcontract (a b : Fin m) :
      ∑ I : Fin 4 → Fin n, barycenter 4 f I *
          (∑ p : Fin 4, A b (I p) * (
            A a ((Fin.removeNth p I) 0) *
                (θ ((Fin.removeNth p I) 1) * θ ((Fin.removeNth p I) 2)) +
            A a ((Fin.removeNth p I) 1) *
                (θ ((Fin.removeNth p I) 0) * θ ((Fin.removeNth p I) 2)) +
            A a ((Fin.removeNth p I) 2) *
                (θ ((Fin.removeNth p I) 0) * θ ((Fin.removeNth p I) 1)))) =
        12 * C a b := by
    dsimp [C, M]
    exact sum_barycenter_four_normal_contraction_eq_fourSecondLowerMatrix
      (A := A) (f := f) (θ := θ) a b
  have hcoeff (a b : Fin m) :
      (Nat.factorial 4 : ℝ)⁻¹ *
          ∑ I : Fin 4 → Fin n, barycenter 4 f I *
            (-∑ p : Fin 4, A b (I p) * (
              A a ((Fin.removeNth p I) 0) *
                  (θ ((Fin.removeNth p I) 1) * θ ((Fin.removeNth p I) 2)) +
              A a ((Fin.removeNth p I) 1) *
                  (θ ((Fin.removeNth p I) 0) * θ ((Fin.removeNth p I) 2)) +
              A a ((Fin.removeNth p I) 2) *
                  (θ ((Fin.removeNth p I) 0) * θ ((Fin.removeNth p I) 1)))) =
        -(2 : ℝ)⁻¹ * C a b := by
    calc
      (Nat.factorial 4 : ℝ)⁻¹ *
          ∑ I : Fin 4 → Fin n, barycenter 4 f I *
            (-∑ p : Fin 4, A b (I p) * (
              A a ((Fin.removeNth p I) 0) *
                  (θ ((Fin.removeNth p I) 1) * θ ((Fin.removeNth p I) 2)) +
              A a ((Fin.removeNth p I) 1) *
                  (θ ((Fin.removeNth p I) 0) * θ ((Fin.removeNth p I) 2)) +
              A a ((Fin.removeNth p I) 2) *
                  (θ ((Fin.removeNth p I) 0) * θ ((Fin.removeNth p I) 1)))) =
          (Nat.factorial 4 : ℝ)⁻¹ *
            (-(∑ I : Fin 4 → Fin n, barycenter 4 f I *
              (∑ p : Fin 4, A b (I p) * (
                A a ((Fin.removeNth p I) 0) *
                    (θ ((Fin.removeNth p I) 1) * θ ((Fin.removeNth p I) 2)) +
                A a ((Fin.removeNth p I) 1) *
                    (θ ((Fin.removeNth p I) 0) * θ ((Fin.removeNth p I) 2)) +
                A a ((Fin.removeNth p I) 2) *
                    (θ ((Fin.removeNth p I) 0) * θ ((Fin.removeNth p I) 1)))))) := by
            apply congrArg (fun x : ℝ => (Nat.factorial 4 : ℝ)⁻¹ * x)
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro I hI
            ring
      _ = -(Nat.factorial 4 : ℝ)⁻¹ *
            (∑ I : Fin 4 → Fin n, barycenter 4 f I *
              (∑ p : Fin 4, A b (I p) * (
                A a ((Fin.removeNth p I) 0) *
                    (θ ((Fin.removeNth p I) 1) * θ ((Fin.removeNth p I) 2)) +
                A a ((Fin.removeNth p I) 1) *
                    (θ ((Fin.removeNth p I) 0) * θ ((Fin.removeNth p I) 2)) +
                A a ((Fin.removeNth p I) 2) *
                    (θ ((Fin.removeNth p I) 0) * θ ((Fin.removeNth p I) 1))))) := by
              ring
      _ = -(Nat.factorial 4 : ℝ)⁻¹ * (12 * C a b) := by
            rw [hcontract]
      _ = -(2 : ℝ)⁻¹ * C a b := by
            norm_num
            ring
  have hfactor (c : ℝ) :
      (∑ a : Fin m, ∑ b : Fin m, c * (C a b) ^ 2) =
        c * ∑ a : Fin m, ∑ b : Fin m, (C a b) ^ 2 := by
    calc
      (∑ a : Fin m, ∑ b : Fin m, c * (C a b) ^ 2) =
          ∑ a : Fin m, c * ∑ b : Fin m, (C a b) ^ 2 := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [Finset.mul_sum]
      _ = c * ∑ a : Fin m, ∑ b : Fin m, (C a b) ^ 2 := by
            rw [Finset.mul_sum]
  have hscale :
      (2 : ℝ)⁻¹ * ∑ a : Fin m, ∑ b : Fin m,
          (-(2 : ℝ)⁻¹ * C a b) ^ 2 =
        (8 : ℝ)⁻¹ * ∑ a : Fin m, ∑ b : Fin m, (C a b) ^ 2 := by
    calc
      (2 : ℝ)⁻¹ * ∑ a : Fin m, ∑ b : Fin m,
          (-(2 : ℝ)⁻¹ * C a b) ^ 2 =
          (2 : ℝ)⁻¹ * ∑ a : Fin m, ∑ b : Fin m,
            ((2 : ℝ)⁻¹) ^ 2 * (C a b) ^ 2 := by
              apply congrArg (fun x : ℝ => (2 : ℝ)⁻¹ * x)
              apply Finset.sum_congr rfl
              intro a ha
              apply Finset.sum_congr rfl
              intro b hb
              ring
      _ = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ 2 *
          ∑ a : Fin m, ∑ b : Fin m, (C a b) ^ 2 := by
            rw [hfactor]
            ring
      _ = (8 : ℝ)⁻¹ * ∑ a : Fin m, ∑ b : Fin m, (C a b) ^ 2 := by
            norm_num
  have hdouble :
      ∑ a : Fin m, ∑ b : Fin m, (C a b) ^ 2 =
        ∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
          M k l * M k' l' * (A.transpose * A) k k' *
            (A.transpose * A) l l' := by
    dsimp [C]
    exact sum_two_two_row_contraction_sq_eq_double_projection A M
  have hmat : A.transpose * A = projPerpMatrix θ :=
    transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ
  rw [norm_sq_levelProjL2_two_restrictPoly_levelTruncMv_four_of_normal
    hmn A hA hθ hAθ f]
  simp_rw [hcoeff]
  calc
    (2 : ℝ)⁻¹ * ∑ a : Fin m, ∑ b : Fin m,
        (-(2 : ℝ)⁻¹ * C a b) ^ 2 =
        (8 : ℝ)⁻¹ * ∑ a : Fin m, ∑ b : Fin m, (C a b) ^ 2 := hscale
    _ = (8 : ℝ)⁻¹ *
        ∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
          M k l * M k' l' * (A.transpose * A) k k' *
            (A.transpose * A) l l' := by rw [hdouble]
    _ = (8 : ℝ)⁻¹ *
        ∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
          M k l * M k' l' * projPerpMatrix θ k k' *
            projPerpMatrix θ l l' := by rw [hmat]
    _ = (8 : ℝ)⁻¹ *
        ∑ k : Fin n, ∑ k' : Fin n, ∑ l : Fin n, ∑ l' : Fin n,
          fourSecondLowerMatrix (barycenter 4 f) θ k l *
              fourSecondLowerMatrix (barycenter 4 f) θ k' l' *
            projPerpMatrix θ k k' * projPerpMatrix θ l l' := by
          rfl

lemma sum_hermiteTensorEntry_four_diagIndex {n : ℕ} (x : Fin n → ℝ)
    (i j : Fin n) :
    (∑ k : Fin n, hermiteTensorEntry x (fourIndex i j k k)) =
      (x i * x j - (if i = j then 1 else 0)) *
          (x ⬝ᵥ x - (n : ℝ) - 2) - 2 * x i * x j := by
  classical
  simp_rw [hermiteTensorEntry_four_explicit]
  simp [fourIndex, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, dotProduct]
  have hfactor (a : ℝ) :
      (∑ k : Fin n, a * x k * x k) = a * (∑ k : Fin n, x k * x k) := by
    calc
      (∑ k : Fin n, a * x k * x k) =
          ∑ k : Fin n, a * (x k * x k) := by
            apply Finset.sum_congr rfl
            intro k hk
            ring
      _ = a * (∑ k : Fin n, x k * x k) := by
            exact (Finset.mul_sum Finset.univ (fun k : Fin n => x k * x k) a).symm
  by_cases hij : i = j
  · subst j
    simp
    rw [hfactor]
    ring
  · have hji : j ≠ i := by
      intro h
      exact hij h.symm
    simp [hij, hji]
    rw [hfactor]
    ring

set_option maxHeartbeats 2000000 in
/-- A radial cancellation for `0`-homogeneous functions: if `f ∈ L²(γⁿ)` is constant along rays,
then `∫ f(x) x_i x_j (|x|² - n - 2) dγⁿ = 0`.  This is the cancellation used in the degree-four
diagonal trace. -/
theorem integral_zeroHomogeneous_coord_mul_coord_normSq_sub_gaussian_eq_zero
    {n : ℕ} (hn : 0 < n) {f : (Fin n → ℝ) → ℝ}
    (hf : MemLp f 2 (_root_.gaussianPi n)) (hhom : IsZeroHomogeneous f)
    (i j : Fin n) :
    ∫ x, f x * x i * x j * ((x ⬝ᵥ x) - (n : ℝ) - 2)
      ∂(_root_.gaussianPi n) = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let p : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.X i * MvPolynomial.X j *
      ((∑ r : Fin n, MvPolynomial.X r * MvPolynomial.X r) -
        MvPolynomial.C ((n : ℝ) + 2))
  have hp : MemLp (mvEval p) 2 (_root_.gaussianPi n) := memLp_mvEval p
  have hpoly : MemLp
      (fun x : Fin n → ℝ => x i * x j * ((x ⬝ᵥ x) - (n : ℝ) - 2)) 2
      (_root_.gaussianPi n) := by
    convert hp using 1
    funext x
    simp [p, mvEval, dotProduct]
    ring_nf
    exact Or.inl True.intro
  let g : (Fin n → ℝ) → ℝ :=
    fun x => f x * x i * x j * ((x ⬝ᵥ x) - (n : ℝ) - 2)
  have hg : Integrable g (_root_.gaussianPi n) := by
    apply (hf.integrable_mul hpoly).congr
    filter_upwards [] with x
    dsimp [g]
    ring
  have hgd := integrable_gaussian_density_of_integrable hg
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ n
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    g y.ofLp * (C * Real.exp (-(‖y‖ ^ 2 / 2)))
  have hG : Integrable G (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    change Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      g y.ofLp * ((Real.sqrt (2 * Real.pi))⁻¹ ^ n *
        Real.exp (-(‖y‖ ^ 2 / 2))))
      (volume : Measure (EuclideanSpace ℝ (Fin n)))
    exact integrable_density_to_euclidean (g := g) hgd
  have hgauss :
      (∫ y : EuclideanSpace ℝ (Fin n), G y) =
        ∫ x, g x * ∏ r : Fin n, gaussianPDFReal 0 1 (x r) := by
    change (∫ y : EuclideanSpace ℝ (Fin n),
      g y.ofLp * ((Real.sqrt (2 * Real.pi))⁻¹ ^ n *
        Real.exp (-(‖y‖ ^ 2 / 2)))) = _
    exact integral_density_to_euclidean (g := g) hgd
  have hpolar :
      (∫ y : EuclideanSpace ℝ (Fin n), G y) =
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ∫ r : Set.Ioi (0 : ℝ), G (r.1 • (u : EuclideanSpace ℝ (Fin n)))
            ∂Measure.volumeIoiPow (n - 1)
            ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    simpa only [finrank_euclideanSpace_fin] using
      (polar_integral_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hG)
  have hradial :
      ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ r : Set.Ioi (0 : ℝ), G (r.1 • (u : EuclideanSpace ℝ (Fin n)))
            ∂Measure.volumeIoiPow (n - 1)) = 0 := by
    intro u
    let a : ℝ := f u.1.ofLp * u.1.ofLp i * u.1.ofLp j
    have hrad (r : Set.Ioi (0 : ℝ)) :
        G (r.1 • (u : EuclideanSpace ℝ (Fin n))) =
          a * (C * ((r.1 ^ (4 : ℕ) - ((n : ℝ) + 2) * r.1 ^ 2) *
            Real.exp (-(r.1 ^ 2 / 2)))) := by
      dsimp [G, g, a]
      rw [hhom r.1 r.2 u.1.ofLp]
      have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 :=
        mem_sphere_zero_iff_norm.mp u.property
      have hdu : u.1.ofLp ⬝ᵥ u.1.ofLp = 1 := by
        calc
          u.1.ofLp ⬝ᵥ u.1.ofLp = ∑ r : Fin n, u.1.ofLp r ^ 2 := by
            simp only [dotProduct]
            apply Finset.sum_congr rfl
            intro r hr
            ring
          _ = ‖(u : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]
          _ = 1 := by rw [hu]; norm_num
      have hdot :
          (r.1 • u.1.ofLp) ⬝ᵥ (r.1 • u.1.ofLp) = r.1 ^ 2 := by
        calc
          (r.1 • u.1.ofLp) ⬝ᵥ (r.1 • u.1.ofLp) =
              r.1 • (u.1.ofLp ⬝ᵥ (r.1 • u.1.ofLp)) := by
                rw [smul_dotProduct]
          _ = r.1 • (r.1 • (u.1.ofLp ⬝ᵥ u.1.ofLp)) := by
                rw [dotProduct_smul]
          _ = r.1 ^ 2 := by
                rw [hdu]
                simp [pow_two]
      rw [hdot, norm_smul, Real.norm_eq_abs, abs_of_pos r.2, hu]
      simp
      ring
    rw [show (fun r : Set.Ioi (0 : ℝ) =>
        G (r.1 • (u : EuclideanSpace ℝ (Fin n)))) =
        (fun r : Set.Ioi (0 : ℝ) =>
          a * (C * ((r.1 ^ (4 : ℕ) - ((n : ℝ) + 2) * r.1 ^ 2) *
            Real.exp (-(r.1 ^ 2 / 2))))) by
      funext r
      exact hrad r]
    rw [show (fun r : Set.Ioi (0 : ℝ) =>
        a * (C * ((r.1 ^ (4 : ℕ) - ((n : ℝ) + 2) * r.1 ^ 2) *
          Real.exp (-(r.1 ^ 2 / 2)))) ) =
        (fun r : Set.Ioi (0 : ℝ) =>
          a * C * (r.1 ^ (4 : ℕ) * Real.exp (-(r.1 ^ 2 / 2)) -
            ((n : ℝ) + 2) * (r.1 ^ 2 * Real.exp (-(r.1 ^ 2 / 2))))) by
      funext r
      ring]
    rw [integral_const_mul]
    have h4 := integrable_gaussian_radial_pow (n := n) (q := 4)
    have h2 := integrable_gaussian_radial_pow (n := n) (q := 2)
    have h2c : Integrable (fun r : Set.Ioi (0 : ℝ) =>
        ((n : ℝ) + 2) * (r.1 ^ 2 * Real.exp (-(r.1 ^ 2 / 2))))
        (Measure.volumeIoiPow (n - 1)) := by
      convert h2.const_mul ((n : ℝ) + 2) using 1
    rw [integral_sub h4 h2c]
    have hmoment :
        ∫ r : Set.Ioi (0 : ℝ), r.1 ^ (4 : ℕ) *
            Real.exp (-(r.1 ^ 2 / 2)) ∂Measure.volumeIoiPow (n - 1) =
          ((n : ℝ) + 2) * ∫ r : Set.Ioi (0 : ℝ), r.1 ^ (2 : ℕ) *
            Real.exp (-(r.1 ^ 2 / 2)) ∂Measure.volumeIoiPow (n - 1) := by
      calc
        _ = ∫ x in Set.Ioi (0 : ℝ),
            x ^ (n - 1) * (x ^ (4 : ℕ) * Real.exp (-(x ^ 2 / 2))) :=
          integral_volumeIoiPow (n - 1)
            (fun x : ℝ => x ^ (4 : ℕ) * Real.exp (-(x ^ 2 / 2)))
        _ = ∫ x in Set.Ioi (0 : ℝ),
            x ^ (n + 3) * Real.exp (-(x ^ 2 / 2)) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro x hx
          have hpow : n - 1 + 4 = n + 3 := by omega
          calc
            x ^ (n - 1) * (x ^ (4 : ℕ) * Real.exp (-(x ^ 2 / 2))) =
                x ^ (n - 1 + 4) * Real.exp (-(x ^ 2 / 2)) := by
                  rw [← mul_assoc, ← pow_add]
            _ = x ^ (n + 3) * Real.exp (-(x ^ 2 / 2)) := by rw [hpow]
        _ = ((n : ℝ) + 2) * ∫ x in Set.Ioi (0 : ℝ),
            x ^ (n + 1) * Real.exp (-(x ^ 2 / 2)) := by
          rw [integral_gaussianRadial (n + 3), integral_gaussianRadial (n + 1)]
          have hrec := gaussianRadial_gamma_step ((n : ℝ) / 2 + 1) (by positivity)
          have hleft : -(((n + 3 : ℕ) : ℝ) + 1) / 2 =
              -((n : ℝ) / 2 + 2) := by norm_num; ring
          have hleftGamma : (((n + 3 : ℕ) : ℝ) + 1) / 2 =
              (n : ℝ) / 2 + 2 := by norm_num; ring
          have hright : -(((n + 1 : ℕ) : ℝ) + 1) / 2 =
              -((n : ℝ) / 2 + 1) := by norm_num; ring
          have hrightGamma : (((n + 1 : ℕ) : ℝ) + 1) / 2 =
              (n : ℝ) / 2 + 1 := by norm_num; ring
          rw [hleft, hleftGamma, hright, hrightGamma]
          convert hrec using 1 <;> ring_nf
        _ = ((n : ℝ) + 2) * ∫ r : Set.Ioi (0 : ℝ),
            r.1 ^ (2 : ℕ) * Real.exp (-(r.1 ^ 2 / 2))
              ∂Measure.volumeIoiPow (n - 1) := by
          congr 1
          calc
            (∫ x in Set.Ioi (0 : ℝ),
                x ^ (n + 1) * Real.exp (-(x ^ 2 / 2))) =
                ∫ x in Set.Ioi (0 : ℝ),
                  x ^ (n - 1) * (x ^ (2 : ℕ) *
                    Real.exp (-(x ^ 2 / 2))) := by
              apply setIntegral_congr_fun measurableSet_Ioi
              intro x hx
              have hpow : n - 1 + 2 = n + 1 := by omega
              calc
                x ^ (n + 1) * Real.exp (-(x ^ 2 / 2)) =
                    x ^ (n - 1 + 2) * Real.exp (-(x ^ 2 / 2)) := by
                      rw [hpow]
                _ = x ^ (n - 1) * (x ^ (2 : ℕ) *
                    Real.exp (-(x ^ 2 / 2))) := by
                      rw [← mul_assoc, ← pow_add]
            _ = ∫ r : Set.Ioi (0 : ℝ), r.1 ^ (2 : ℕ) *
                Real.exp (-(r.1 ^ 2 / 2))
                  ∂Measure.volumeIoiPow (n - 1) :=
              (integral_volumeIoiPow (n - 1)
                (fun x : ℝ => x ^ (2 : ℕ) * Real.exp (-(x ^ 2 / 2)))).symm
    rw [integral_const_mul, hmoment]
    ring
  have hzeroE : (∫ y : EuclideanSpace ℝ (Fin n), G y) = 0 := by
    rw [hpolar]
    rw [integral_congr_ae (Filter.Eventually.of_forall hradial)]
    simp
  change (∫ x, g x ∂(_root_.gaussianPi n)) = 0
  calc
    ∫ x, g x ∂(_root_.gaussianPi n) =
        ∫ x, g x * ∏ r : Fin n, gaussianPDFReal 0 1 (x r) :=
      integral_gaussian_density g
    _ = ∫ y : EuclideanSpace ℝ (Fin n), G y := hgauss.symm
    _ = 0 := hzeroE

lemma sum_barycenter_four_diagIndex_eq_neg_two_barycenter_two {n : ℕ}
    (hn : 0 < n) (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 (_root_.gaussianPi n)) (hhom : IsZeroHomogeneous f)
    (i j : Fin n) :
    ∑ k : Fin n, barycenter 4 f (fourIndex i j k k) =
      -2 * barycenter 2 f (pairIndexTwo i j) := by
  let δ : ℝ := if i = j then 1 else 0
  have hcoord : MemLp (fun x : Fin n → ℝ => x i * x j) 2
      (_root_.gaussianPi n) := by
    let p : MvPolynomial (Fin n) ℝ := MvPolynomial.X i * MvPolynomial.X j
    have hp := memLp_mvEval p
    convert hp using 1
    funext x
    simp [p, mvEval]
  have hcoordInt : Integrable (fun x : Fin n → ℝ => f x * x i * x j)
      (_root_.gaussianPi n) := by
    apply (hf.integrable_mul hcoord).congr
    filter_upwards [] with x
    change f x * (x i * x j) = f x * x i * x j
    ring
  have hshift : MemLp (fun x : Fin n → ℝ =>
      (x ⬝ᵥ x) - (n : ℝ) - 2) 2 (_root_.gaussianPi n) := by
    let p : MvPolynomial (Fin n) ℝ :=
      (∑ r : Fin n, MvPolynomial.X r * MvPolynomial.X r) -
        MvPolynomial.C ((n : ℝ) + 2)
    have hp := memLp_mvEval p
    convert hp using 1
    funext x
    simp [p, mvEval, dotProduct]
    ring
  have hshiftInt : Integrable (fun x : Fin n → ℝ =>
      f x * ((x ⬝ᵥ x) - (n : ℝ) - 2)) (_root_.gaussianPi n) :=
    hf.integrable_mul hshift
  have hcoordRadial : MemLp (fun x : Fin n → ℝ =>
      x i * x j * ((x ⬝ᵥ x) - (n : ℝ) - 2)) 2
      (_root_.gaussianPi n) := by
    let p : MvPolynomial (Fin n) ℝ :=
      MvPolynomial.X i * MvPolynomial.X j *
        ((∑ r : Fin n, MvPolynomial.X r * MvPolynomial.X r) -
          MvPolynomial.C ((n : ℝ) + 2))
    have hp := memLp_mvEval p
    convert hp using 1
    funext x
    simp [p, mvEval, dotProduct]
    ring_nf
    exact Or.inl True.intro
  have hcoordRadialInt : Integrable (fun x : Fin n → ℝ =>
      f x * x i * x j * ((x ⬝ᵥ x) - (n : ℝ) - 2))
      (_root_.gaussianPi n) := by
    apply (hf.integrable_mul hcoordRadial).congr
    filter_upwards [] with x
    change f x * (x i * x j * ((x ⬝ᵥ x) - (n : ℝ) - 2)) =
      f x * x i * x j * ((x ⬝ᵥ x) - (n : ℝ) - 2)
    ring
  have hscalar :
      ∫ x, f x * ((x ⬝ᵥ x) - (n : ℝ) - 2)
        ∂(_root_.gaussianPi n) =
      -2 * ∫ x, f x ∂(_root_.gaussianPi n) := by
    have hfInt : Integrable f (_root_.gaussianPi n) := hf.integrable (by norm_num)
    have hnorm : MemLp (fun x : Fin n → ℝ =>
        (x ⬝ᵥ x) - (n : ℝ)) 2 (_root_.gaussianPi n) := by
      let p : MvPolynomial (Fin n) ℝ :=
        (∑ r : Fin n, MvPolynomial.X r * MvPolynomial.X r) -
          MvPolynomial.C (n : ℝ)
      have hp := memLp_mvEval p
      convert hp using 1
      funext x
      simp [p, mvEval, dotProduct]
    have hnormInt : Integrable (fun x : Fin n → ℝ =>
        f x * ((x ⬝ᵥ x) - (n : ℝ))) (_root_.gaussianPi n) :=
      hf.integrable_mul hnorm
    have hsub :
        (fun x : Fin n → ℝ => f x * ((x ⬝ᵥ x) - (n : ℝ) - 2)) =
          (fun x => f x * ((x ⬝ᵥ x) - (n : ℝ)) - 2 * f x) := by
      funext x
      ring
    rw [hsub, integral_sub hnormInt (hfInt.const_mul 2)]
    rw [integral_zeroHomogeneous_normSq_sub_gaussian_eq_zero n hn hf hhom,
      integral_const_mul]
    ring
  have hfirst : Integrable (fun x : Fin n → ℝ =>
      f x * ((x i * x j - δ) * ((x ⬝ᵥ x) - (n : ℝ) - 2)))
      (_root_.gaussianPi n) := by
    let p : MvPolynomial (Fin n) ℝ :=
      (MvPolynomial.X i * MvPolynomial.X j - MvPolynomial.C δ) *
        ((∑ r : Fin n, MvPolynomial.X r * MvPolynomial.X r) -
          MvPolynomial.C ((n : ℝ) + 2))
    have hp : MemLp (mvEval p) 2 (_root_.gaussianPi n) := memLp_mvEval p
    have hp' : MemLp (fun x : Fin n → ℝ =>
        (x i * x j - δ) * ((x ⬝ᵥ x) - (n : ℝ) - 2)) 2
        (_root_.gaussianPi n) := by
      convert hp using 1
      funext x
      simp [p, mvEval, dotProduct]
      ring_nf
      exact Or.inl True.intro
    exact hf.integrable_mul hp'
  have htraceIntegral :
      ∫ x, f x * ((x i * x j - δ) *
          ((x ⬝ᵥ x) - (n : ℝ) - 2) - 2 * x i * x j)
        ∂(_root_.gaussianPi n) =
        -2 * ∫ x, f x * (x i * x j - δ) ∂(_root_.gaussianPi n) := by
    have hpoint (x : Fin n → ℝ) :
        f x * ((x i * x j - δ) *
            ((x ⬝ᵥ x) - (n : ℝ) - 2) - 2 * x i * x j) =
          (f x * x i * x j * ((x ⬝ᵥ x) - (n : ℝ) - 2) -
            δ * (f x * ((x ⬝ᵥ x) - (n : ℝ) - 2))) -
            2 * (f x * x i * x j) := by
      ring
    have hpoint' (x : Fin n → ℝ) :
        f x * (x i * x j - δ) = f x * x i * x j - δ * f x := by
      ring
    have hAB : Integrable (fun x : Fin n → ℝ =>
        f x * x i * x j * ((x ⬝ᵥ x) - (n : ℝ) - 2) -
          δ * (f x * ((x ⬝ᵥ x) - (n : ℝ) - 2)))
        (_root_.gaussianPi n) :=
      hcoordRadialInt.sub (hshiftInt.const_mul δ)
    have h2coord : Integrable (fun x : Fin n → ℝ =>
        2 * (f x * x i * x j)) (_root_.gaussianPi n) :=
      hcoordInt.const_mul 2
    have hsplit :
        ∫ x, f x * ((x i * x j - δ) *
            ((x ⬝ᵥ x) - (n : ℝ) - 2) - 2 * x i * x j)
          ∂(_root_.gaussianPi n) =
          (∫ x, f x * x i * x j * ((x ⬝ᵥ x) - (n : ℝ) - 2)
              ∂(_root_.gaussianPi n) -
            ∫ x, δ * (f x * ((x ⬝ᵥ x) - (n : ℝ) - 2))
              ∂(_root_.gaussianPi n)) -
            ∫ x, 2 * (f x * x i * x j) ∂(_root_.gaussianPi n) := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hpoint),
        integral_sub hAB h2coord, integral_sub hcoordRadialInt
          (hshiftInt.const_mul δ)]
    have hD :
        ∫ x, f x * (x i * x j - δ) ∂(_root_.gaussianPi n) =
          ∫ x, f x * x i * x j ∂(_root_.gaussianPi n) -
            ∫ x, δ * f x ∂(_root_.gaussianPi n) := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hpoint'),
        integral_sub hcoordInt ((hf.integrable (by norm_num)).const_mul δ)]
    rw [hsplit, integral_zeroHomogeneous_coord_mul_coord_normSq_sub_gaussian_eq_zero
      hn hf hhom i j, integral_const_mul, hscalar, integral_const_mul,
      hD, integral_const_mul]
    ring
  have hsumint : ∀ k : Fin n,
      Integrable (fun x : Fin n → ℝ =>
        f x * hermiteTensorEntry x (fourIndex i j k k))
        (_root_.gaussianPi n) := by
    intro k
    exact hf.integrable_mul (hermiteMulti_memLp_two_gaussianPi _)
  calc
    ∑ k : Fin n, barycenter 4 f (fourIndex i j k k) =
        ∑ k : Fin n, ∫ x, f x * hermiteTensorEntry x (fourIndex i j k k)
          ∂(_root_.gaussianPi n) := by rfl
    _ = ∫ x, ∑ k : Fin n,
        f x * hermiteTensorEntry x (fourIndex i j k k)
          ∂(_root_.gaussianPi n) := by
      symm
      exact integral_finsetSum Finset.univ (fun k hk => hsumint k)
    _ = ∫ x, f x * ∑ k : Fin n,
        hermiteTensorEntry x (fourIndex i j k k)
          ∂(_root_.gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← Finset.mul_sum]
    _ = ∫ x, f x * ((x i * x j - δ) *
          ((x ⬝ᵥ x) - (n : ℝ) - 2) - 2 * x i * x j)
          ∂(_root_.gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [sum_hermiteTensorEntry_four_diagIndex]
    _ = -2 * ∫ x, f x * (x i * x j - δ) ∂(_root_.gaussianPi n) := htraceIntegral
    _ = -2 * barycenter 2 f (pairIndexTwo i j) := by
      unfold barycenter
      simp [pairIndexTwo_apply_zero, pairIndexTwo_apply_one,
        hermiteTensorEntry_two, δ]

lemma sum_fourLowerSliceMatrix_barycenter_first_diag_eq_neg_two {n : ℕ}
    (hn : 0 < n) (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 (_root_.gaussianPi n)) (hhom : IsZeroHomogeneous f)
    (k l : Fin n) :
    ∑ i : Fin n, fourLowerSliceMatrix (barycenter 4 f) i i k l =
      -2 * barycenter 2 f (pairIndexTwo k l) := by
  let σ02 : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  let σ13 : Equiv.Perm (Fin 4) := Equiv.swap 1 3
  have hidx (i : Fin n) :
      fourIndex i i k l = (fourIndex k l i i ∘ σ02) ∘ σ13 := by
    funext r
    fin_cases r <;> simp [fourIndex, σ02, σ13, Equiv.swap_apply_def]
  calc
    ∑ i : Fin n, fourLowerSliceMatrix (barycenter 4 f) i i k l =
        ∑ i : Fin n, barycenter 4 f (fourIndex i i k l) := by rfl
    _ = ∑ i : Fin n,
        barycenter 4 f ((fourIndex k l i i ∘ σ02) ∘ σ13) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hidx]
    _ = ∑ i : Fin n, barycenter 4 f (fourIndex k l i i) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [barycenter_comp_perm, barycenter_comp_perm]
    _ = -2 * barycenter 2 f (pairIndexTwo k l) := by
          exact sum_barycenter_four_diagIndex_eq_neg_two_barycenter_two
            hn f hf hhom k l

lemma integral_sq_fourSecondLowerMatrix {n : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (k l r : Fin n) :
    ∫ θ, (fourSecondLowerMatrix (barycenter 4 f) θ k l) ^ 2
        ∂(sphereLaw n) =
      (∫ θ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
        (2 * (∑ i : Fin n, ∑ j : Fin n,
          (fourLowerSliceMatrix (barycenter 4 f) i j k l) ^ 2) +
          (∑ i : Fin n,
            fourLowerSliceMatrix (barycenter 4 f) i i k l) ^ 2) := by
  let S : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    fourLowerSliceMatrix (barycenter 4 f) i j k l
  have hS : S.IsSymm := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    have hidx (i j : Fin n) :
        fourIndex j i k l = fourIndex i j k l ∘ σ := by
      funext q
      fin_cases q <;> simp [fourIndex, σ, Equiv.swap_apply_def]
    apply Matrix.IsSymm.ext
    intro i j
    dsimp [S, fourLowerSliceMatrix]
    rw [hidx, barycenter_comp_perm]
  have hform :
      (fun θ : Fin n → ℝ => (fourSecondLowerMatrix (barycenter 4 f) θ k l) ^ 2) =
        (fun θ : Fin n → ℝ =>
          (∑ i : Fin n, ∑ j : Fin n, S i j * θ i * θ j) ^ 2) := by
    funext θ
    rfl
  rw [hform, integral_sq_quadraticForm_sphereLaw hn S hS r]

lemma integral_sum_sq_fourSecondLowerMatrix {n : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫ θ, ∑ k : Fin n, ∑ l : Fin n,
        (fourSecondLowerMatrix (barycenter 4 f) θ k l) ^ 2 ∂(sphereLaw n) =
      (∫ θ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
        (2 * hsNormSqBarycenter 4 f + 4 * hsNormSqBarycenter 2 f) := by
  classical
  have hsq (k l : Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        (fourSecondLowerMatrix (barycenter 4 f) θ k l) ^ 2)
        (sphereLaw n) := by
    let S : Matrix (Fin n) (Fin n) ℝ := fun i j =>
      fourLowerSliceMatrix (barycenter 4 f) i j k l
    have hform :
        (fun θ : Fin n → ℝ =>
          (fourSecondLowerMatrix (barycenter 4 f) θ k l) ^ 2) =
          (fun θ : Fin n → ℝ =>
            (∑ i : Fin n, ∑ j : Fin n, S i j * θ i * θ j) ^ 2) := by
      funext θ
      rfl
    rw [hform]
    exact integrable_sq_matrix_quadratic hn S
  have hinner (k : Fin n) :
      Integrable (fun θ : Fin n → ℝ => ∑ l : Fin n,
        (fourSecondLowerMatrix (barycenter 4 f) θ k l) ^ 2)
        (sphereLaw n) := by
    apply integrable_finsetSum Finset.univ
    intro l hl
    exact hsq k l
  have hfactor (c : ℝ) (G : Fin n → Fin n → ℝ) :
      (∑ k : Fin n, ∑ l : Fin n, c * G k l) =
        c * (∑ k : Fin n, ∑ l : Fin n, G k l) := by
    calc
      (∑ k : Fin n, ∑ l : Fin n, c * G k l) =
          ∑ k : Fin n, c * (∑ l : Fin n, G k l) := by
            apply Finset.sum_congr rfl
            intro k hk
            exact (Finset.mul_sum Finset.univ (fun l : Fin n => G k l) c).symm
      _ = c * (∑ k : Fin n, ∑ l : Fin n, G k l) := by
            exact (Finset.mul_sum Finset.univ
              (fun k : Fin n => ∑ l : Fin n, G k l) c).symm
  have htrace (k l : Fin n) :
      ∑ i : Fin n, fourLowerSliceMatrix (barycenter 4 f) i i k l =
        -2 * barycenter 2 f (pairIndexTwo k l) :=
    sum_fourLowerSliceMatrix_barycenter_first_diag_eq_neg_two hn f hf hhom k l
  have htraceSq :
      (∑ k : Fin n, ∑ l : Fin n,
        (∑ i : Fin n,
          fourLowerSliceMatrix (barycenter 4 f) i i k l) ^ 2) =
      4 * hsNormSqBarycenter 2 f := by
    calc
      (∑ k : Fin n, ∑ l : Fin n,
          (∑ i : Fin n,
            fourLowerSliceMatrix (barycenter 4 f) i i k l) ^ 2) =
          ∑ k : Fin n, ∑ l : Fin n,
            (-2 * barycenter 2 f (pairIndexTwo k l)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro k hk
        apply Finset.sum_congr rfl
        intro l hl
        rw [htrace]
      _ = ∑ k : Fin n, ∑ l : Fin n,
          4 * (barycenter 2 f (pairIndexTwo k l)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro k hk
        apply Finset.sum_congr rfl
        intro l hl
        ring
      _ = 4 * (∑ k : Fin n, ∑ l : Fin n,
          (barycenter 2 f (pairIndexTwo k l)) ^ 2) :=
        hfactor 4 (fun k l => (barycenter 2 f (pairIndexTwo k l)) ^ 2)
      _ = 4 * hsNormSqBarycenter 2 f := by
        simpa [twoLowerMatrix] using
          congrArg (fun z : ℝ => 4 * z) (sum_sq_twoLowerMatrix_barycenter f)
  have hfrobenius :
      (∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        (fourLowerSliceMatrix (barycenter 4 f) i j k l) ^ 2) =
      hsNormSqBarycenter 4 f := by
    calc
      (∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (fourLowerSliceMatrix (barycenter 4 f) i j k l) ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (fourLowerSliceMatrix (barycenter 4 f) i j k l) ^ 2 := by
        calc
          (∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              (fourLowerSliceMatrix (barycenter 4 f) i j k l) ^ 2) =
              ∑ k : Fin n, ∑ i : Fin n, ∑ l : Fin n, ∑ j : Fin n,
                (fourLowerSliceMatrix (barycenter 4 f) i j k l) ^ 2 := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.sum_comm]
          _ = ∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ j : Fin n,
              (fourLowerSliceMatrix (barycenter 4 f) i j k l) ^ 2 := by
            rw [Finset.sum_comm]
          _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n,
              (fourLowerSliceMatrix (barycenter 4 f) i j k l) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.sum_comm]
          _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (fourLowerSliceMatrix (barycenter 4 f) i j k l) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.sum_comm]
      _ = hsNormSqBarycenter 4 f := sum_sq_fourLowerSliceMatrix_barycenter f
  have hmass :
      (∑ k : Fin n, ∑ l : Fin n,
        (2 * (∑ i : Fin n, ∑ j : Fin n,
          (fourLowerSliceMatrix (barycenter 4 f) i j k l) ^ 2) +
          (∑ i : Fin n,
            fourLowerSliceMatrix (barycenter 4 f) i i k l) ^ 2)) =
        2 * hsNormSqBarycenter 4 f + 4 * hsNormSqBarycenter 2 f := by
    calc
      (∑ k : Fin n, ∑ l : Fin n,
          (2 * (∑ i : Fin n, ∑ j : Fin n,
            (fourLowerSliceMatrix (barycenter 4 f) i j k l) ^ 2) +
            (∑ i : Fin n,
              fourLowerSliceMatrix (barycenter 4 f) i i k l) ^ 2)) =
          2 * (∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            (fourLowerSliceMatrix (barycenter 4 f) i j k l) ^ 2) +
            ∑ k : Fin n, ∑ l : Fin n,
              (∑ i : Fin n,
                fourLowerSliceMatrix (barycenter 4 f) i i k l) ^ 2 := by
        simp_rw [Finset.sum_add_distrib]
        rw [hfactor 2 (fun k l => ∑ i : Fin n, ∑ j : Fin n,
          (fourLowerSliceMatrix (barycenter 4 f) i j k l) ^ 2)]
      _ = 2 * hsNormSqBarycenter 4 f + 4 * hsNormSqBarycenter 2 f := by
        rw [hfrobenius, htraceSq]
  calc
    ∫ θ, ∑ k : Fin n, ∑ l : Fin n,
        (fourSecondLowerMatrix (barycenter 4 f) θ k l) ^ 2 ∂(sphereLaw n) =
        ∑ k : Fin n, ∫ θ, ∑ l : Fin n,
          (fourSecondLowerMatrix (barycenter 4 f) θ k l) ^ 2
            ∂(sphereLaw n) := by
      rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
        (hf := fun k hk => hinner k)]
    _ = ∑ k : Fin n, ∑ l : Fin n, ∫ θ,
        (fourSecondLowerMatrix (barycenter 4 f) θ k l) ^ 2
          ∂(sphereLaw n) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
        (hf := fun l hl => hsq k l)]
    _ = ∑ k : Fin n, ∑ l : Fin n,
        (∫ θ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
          (2 * (∑ i : Fin n, ∑ j : Fin n,
            (fourLowerSliceMatrix (barycenter 4 f) i j k l) ^ 2) +
            (∑ i : Fin n,
              fourLowerSliceMatrix (barycenter 4 f) i i k l) ^ 2) := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro l hl
      rw [integral_sq_fourSecondLowerMatrix hn f k l r]
    _ = (∫ θ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
        (2 * hsNormSqBarycenter 4 f + 4 * hsNormSqBarycenter 2 f) := by
      rw [hfactor, hmass]

/-- The sphere bound at source degree four, target level two: the sphere average of
`fourSecondLowerProjectionForm (barycenter 4 f) (projPerpMatrix θ)` is at most
`7 / (n (n+2)) · ‖f‖₂²` for a `0`-homogeneous `f ∈ L²(γⁿ)`. -/
theorem lintegral_lower_level_four_two_sphere_le {n : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) :
    ∫⁻ θ, ENNReal.ofReal
        (fourSecondLowerProjectionForm (barycenter 4 f) (projPerpMatrix θ))
      ∂(sphereLaw n) ≤
      ENNReal.ofReal
        (7 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
  classical
  let c : ℝ := (8 : ℝ)⁻¹
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ k : Fin n, ∑ l : Fin n,
      (fourSecondLowerMatrix (barycenter 4 f) θ k l) ^ 2
  have hsq (k l : Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        (fourSecondLowerMatrix (barycenter 4 f) θ k l) ^ 2)
        (sphereLaw n) := by
    let S : Matrix (Fin n) (Fin n) ℝ := fun i j =>
      fourLowerSliceMatrix (barycenter 4 f) i j k l
    have hform :
        (fun θ : Fin n → ℝ =>
          (fourSecondLowerMatrix (barycenter 4 f) θ k l) ^ 2) =
          (fun θ : Fin n → ℝ =>
            (∑ i : Fin n, ∑ j : Fin n, S i j * θ i * θ j) ^ 2) := by
      funext θ
      rfl
    rw [hform]
    exact integrable_sq_matrix_quadratic hn S
  have hg : Integrable g (sphereLaw n) := by
    unfold g
    apply integrable_finsetSum Finset.univ
    intro k hk
    apply integrable_finsetSum Finset.univ
    intro l hl
    exact hsq k l
  have hcg : Integrable (fun θ => c * g θ) (sphereLaw n) := hg.const_mul c
  have hcg_nonneg : 0 ≤ᵐ[(sphereLaw n)] fun θ => c * g θ := by
    filter_upwards [] with θ
    dsimp [c, g]
    positivity
  have hpoint :
      (fun θ => ENNReal.ofReal
        (fourSecondLowerProjectionForm (barycenter 4 f) (projPerpMatrix θ))) ≤ᵐ[
          sphereLaw n]
      (fun θ => ENNReal.ofReal (c * g θ)) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    apply ENNReal.ofReal_le_ofReal
    dsimp [c, g]
    rw [fourSecondLowerProjectionForm_projPerpMatrix]
    exact mul_le_mul_of_nonneg_left
      (sum_double_projection_le_sum_sq
        (fourSecondLowerMatrix (barycenter 4 f) θ) θ hθ)
      (by norm_num)
  have h4 : hsNormSqBarycenter 4 f ≤ 24 * ‖hf.toLp f‖ ^ 2 := by
    rw [hsNormSqBarycenter_eq_factorial_mul_levelProj 4 f hf]
    have hproj := norm_sq_levelProjL2_le_norm_sq (n := n) (k := 4) (hf.toLp f)
    calc
      (Nat.factorial 4 : ℝ) *
          ‖levelProjL2 (n := n) 4 (hf.toLp f)‖ ^ 2 =
          24 * ‖levelProjL2 (n := n) 4 (hf.toLp f)‖ ^ 2 := by norm_num
      _ ≤ 24 * ‖hf.toLp f‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hproj (by norm_num)
  have h2 : hsNormSqBarycenter 2 f ≤ 2 * ‖hf.toLp f‖ ^ 2 := by
    rw [hsNormSqBarycenter_eq_factorial_mul_levelProj 2 f hf]
    have hproj := norm_sq_levelProjL2_le_norm_sq (n := n) (k := 2) (hf.toLp f)
    calc
      (Nat.factorial 2 : ℝ) *
          ‖levelProjL2 (n := n) 2 (hf.toLp f)‖ ^ 2 =
          2 * ‖levelProjL2 (n := n) 2 (hf.toLp f)‖ ^ 2 := by norm_num
      _ ≤ 2 * ‖hf.toLp f‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hproj (by norm_num)
  have hden : 0 < (n : ℝ) * ((n : ℝ) + 2) := by positivity
  have hmass :
      2 * hsNormSqBarycenter 4 f + 4 * hsNormSqBarycenter 2 f ≤
        56 * ‖hf.toLp f‖ ^ 2 := by
    nlinarith
  have hagg : c * ∫ θ, g θ ∂(sphereLaw n) ≤
      7 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
    rw [integral_sum_sq_fourSecondLowerMatrix hn f hf hhom ⟨0, hn⟩,
      integral_pow_four_sphereLaw hn ⟨0, hn⟩]
    calc
      c * ((3 / ((n : ℝ) * ((n : ℝ) + 2))) / 3 *
          (2 * hsNormSqBarycenter 4 f + 4 * hsNormSqBarycenter 2 f)) =
          c * ((2 * hsNormSqBarycenter 4 f + 4 * hsNormSqBarycenter 2 f) /
            ((n : ℝ) * ((n : ℝ) + 2))) := by
              field_simp
      _ ≤ c * ((56 * ‖hf.toLp f‖ ^ 2) /
          ((n : ℝ) * ((n : ℝ) + 2))) := by
            apply mul_le_mul_of_nonneg_left
            · exact div_le_div_of_nonneg_right hmass (le_of_lt hden)
            · dsimp [c]
              positivity
      _ = 7 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
            dsimp [c]
            ring
  calc
    ∫⁻ θ, ENNReal.ofReal
        (fourSecondLowerProjectionForm (barycenter 4 f) (projPerpMatrix θ))
        ∂(sphereLaw n) ≤
      ∫⁻ θ, ENNReal.ofReal (c * g θ) ∂(sphereLaw n) :=
        MeasureTheory.lintegral_mono_ae hpoint
    _ = ENNReal.ofReal (∫ θ, c * g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcg hcg_nonneg]
    _ = ENNReal.ofReal (c * ∫ θ, g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.integral_const_mul]
    _ ≤ ENNReal.ofReal
        (7 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) :=
      ENNReal.ofReal_le_ofReal hagg

/-- Frame to sphere at source degree four, target level two: the frame average of the squared
level-two part of `levelDefect 4 f A` is the sphere average of `fourSecondLowerProjectionForm`. -/
theorem lintegral_lower_level_four_two_frame_eq_sphere {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 2 (levelDefect 4 f A (hres A))‖ ^ 2) ∂ν =
      ∫⁻ θ, ENNReal.ofReal
        (fourSecondLowerProjectionForm (barycenter 4 f) (projPerpMatrix θ))
        ∂(sphereLaw n) := by
  have hmeas : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      ENNReal.ofReal (fourSecondLowerProjectionForm (barycenter 4 f) Pm)) :=
    (measurable_fourSecondLowerProjectionForm (barycenter 4 f)).ennreal_ofReal
  have hae : ∀ᵐ A ∂ν,
      ENNReal.ofReal
          (‖levelProjL2 (n := m) 2 (levelDefect 4 f A (hres A))‖ ^ 2) =
        ENNReal.ofReal
          (fourSecondLowerProjectionForm (barycenter 4 f)
            (A.transpose * A)) := by
    filter_upwards [hν.coisometry] with A hA
    obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
    have hfixed :=
      norm_sq_levelProjL2_two_restrictPoly_levelTruncMv_four_of_normal_eq_projection
        hmn A hA hθ hAθ f
    have hmat : A.transpose * A = projPerpMatrix θ :=
      transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ
    rw [levelProjL2_levelDefect_of_lt (by omega) f A (hres A), norm_neg, hfixed,
      hmat, fourSecondLowerProjectionForm_projPerpMatrix]
  calc
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 2 (levelDefect 4 f A (hres A))‖ ^ 2) ∂ν =
      ∫⁻ A, ENNReal.ofReal
        (fourSecondLowerProjectionForm (barycenter 4 f) (A.transpose * A)) ∂ν :=
      lintegral_congr_ae hae
    _ = ∫⁻ θ, ENNReal.ofReal
        (fourSecondLowerProjectionForm (barycenter 4 f) (projPerpMatrix θ))
          ∂(sphereLaw n) :=
      lintegral_comp_transpose_mul_self hmn ν hν hmeas

/-- Source degree four, target level two: the frame average of the squared level-two part of
`levelDefect 4 f A` is at most `7 / (n (n+2)) · ‖f‖₂²`. -/
theorem lintegral_lower_level_four_two_frame_le {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 2 (levelDefect 4 f A (hres A))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal
        (7 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
  have hn : 0 < n := by omega
  rw [lintegral_lower_level_four_two_frame_eq_sphere hmn ν hν f hres]
  exact lintegral_lower_level_four_two_sphere_le hn f hf hhom

lemma sum_barycenter_four_quadratic_eq_slice {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ) :
    ∑ I : Fin 4 → Fin n, barycenter 4 f I *
        (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3)) =
      ∑ i : Fin n, ∑ j : Fin n, θ i * θ j *
        (∑ k : Fin n, ∑ l : Fin n,
          fourLowerSliceMatrix (barycenter 4 f) i j k l * θ k * θ l) := by
  classical
  have h := Fintype.sum_bijective (@fourToIndex n) fourToIndex_bijective
    (fun t : Fin n × Fin n × Fin n × Fin n =>
      barycenter 4 f (fourToIndex t) *
        (θ ((fourToIndex t) 0) * θ ((fourToIndex t) 1) *
          θ ((fourToIndex t) 2) * θ ((fourToIndex t) 3)))
    (fun I : Fin 4 → Fin n =>
      barycenter 4 f I * (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3)))
    (fun t => rfl)
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_prod_type] at h
  simpa [fourToIndex, fourLowerSliceMatrix, fourIndex, Finset.mul_sum,
    mul_assoc, mul_comm, mul_left_comm] using h.symm

lemma four_quartic_sq_le_sum_sq_fourLowerSlice {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ)
    (hθ : θ ⬝ᵥ θ = 1) :
    (∑ I : Fin 4 → Fin n, barycenter 4 f I *
        (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))) ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n,
        (∑ k : Fin n, ∑ l : Fin n,
          fourLowerSliceMatrix (barycenter 4 f) i j k l * θ k * θ l) ^ 2 := by
  classical
  rw [sum_barycenter_four_quadratic_eq_slice]
  let Q : Fin n → Fin n → ℝ := fun i j =>
    ∑ k : Fin n, ∑ l : Fin n,
      fourLowerSliceMatrix (barycenter 4 f) i j k l * θ k * θ l
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin n × Fin n))
    (fun p : Fin n × Fin n => θ p.1 * θ p.2)
    (fun p : Fin n × Fin n => Q p.1 p.2)
  rw [Fintype.sum_prod_type] at hcs
  simp only [Fintype.sum_prod_type] at hcs
  have hweight :
      (∑ i : Fin n, ∑ j : Fin n, (θ i * θ j) ^ 2) = 1 := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, (θ i * θ j) ^ 2) =
          (∑ i : Fin n, θ i ^ 2) * (∑ j : Fin n, θ j ^ 2) := by
        rw [Finset.sum_mul_sum]
        simp_rw [mul_pow]
      _ = 1 := by
        have hnorm : ∑ i : Fin n, θ i ^ 2 = 1 := by
          simpa [dotProduct, pow_two] using hθ
        rw [hnorm]
        norm_num
  rw [hweight] at hcs
  simpa [Q, mul_assoc] using hcs

lemma integrable_sq_four_quartic {n : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) :
    Integrable (fun θ : Fin n → ℝ =>
      (∑ I : Fin 4 → Fin n, barycenter 4 f I *
        (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))) ^ 2)
      (sphereLaw n) := by
  have hterm4 (I : Fin 4 → Fin n) :
      Integrable (fun θ : Fin n → ℝ => barycenter 4 f I *
        (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))) (sphereLaw n) := by
    apply (integrable_coord_four_sphereLaw hn (I 0) (I 1) (I 2) (I 3)).const_mul
      (barycenter 4 f I) |>.congr
    filter_upwards [] with θ
    change barycenter 4 f I *
        (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3)) = _
    ring
  have hsum4 :
      Integrable (fun θ : Fin n → ℝ => ∑ I : Fin 4 → Fin n,
        barycenter 4 f I * (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3)))
        (sphereLaw n) := by
    apply integrable_finsetSum Finset.univ
    intro I hI
    exact hterm4 I
  have hsum4Meas : Measurable (fun θ : Fin n → ℝ => ∑ I : Fin 4 → Fin n,
      barycenter 4 f I * (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))) := by
    fun_prop
  refine integrable_of_ae_bound
    (C := (∑ I : Fin 4 → Fin n, ‖barycenter 4 f I‖) ^ 2)
    (hsum4Meas.pow_const 2) ?_
  filter_upwards [ae_abs_le_one_sphereLaw hn] with θ hθ
  rw [norm_pow]
  have hsum :
      ‖∑ I : Fin 4 → Fin n, barycenter 4 f I *
        (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))‖ ≤
        ∑ I : Fin 4 → Fin n, ‖barycenter 4 f I *
          (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))‖ :=
    norm_sum_le _ _
  have hterm (I : Fin 4 → Fin n) :
      ‖barycenter 4 f I *
          (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))‖ ≤
        ‖barycenter 4 f I‖ := by
    rw [norm_mul]
    have hprod : ‖θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3)‖ ≤ (1 : ℝ) := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      have h01 : |θ (I 0)| * |θ (I 1)| ≤ (1 : ℝ) := by
        calc
          |θ (I 0)| * |θ (I 1)| ≤ 1 * |θ (I 1)| :=
            mul_le_mul_of_nonneg_right (hθ (I 0)) (abs_nonneg _)
          _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left (hθ (I 1)) (by norm_num)
          _ = 1 := by norm_num
      have h23 : |θ (I 2)| * |θ (I 3)| ≤ (1 : ℝ) := by
        calc
          |θ (I 2)| * |θ (I 3)| ≤ 1 * |θ (I 3)| :=
            mul_le_mul_of_nonneg_right (hθ (I 2)) (abs_nonneg _)
          _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left (hθ (I 3)) (by norm_num)
          _ = 1 := by norm_num
      calc
        |θ (I 0)| * |θ (I 1)| * |θ (I 2)| * |θ (I 3)| =
            (|θ (I 0)| * |θ (I 1)|) * (|θ (I 2)| * |θ (I 3)|) := by ring
        _ ≤ 1 * (|θ (I 2)| * |θ (I 3)|) :=
          mul_le_mul_of_nonneg_right h01 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left h23 (by norm_num)
        _ = 1 := by norm_num
    calc
      ‖barycenter 4 f I‖ *
            ‖θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3)‖ ≤
          ‖barycenter 4 f I‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = ‖barycenter 4 f I‖ := by ring
  calc
    ‖∑ I : Fin 4 → Fin n, barycenter 4 f I *
        (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))‖ ^ 2 ≤
        (∑ I : Fin 4 → Fin n, ‖barycenter 4 f I *
          (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hsum 2
    _ ≤ (∑ I : Fin 4 → Fin n, ‖barycenter 4 f I‖) ^ 2 := by
      have hsumterm :
          (∑ I : Fin 4 → Fin n, ‖barycenter 4 f I *
            (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))‖) ≤
            ∑ I : Fin 4 → Fin n, ‖barycenter 4 f I‖ :=
        Finset.sum_le_sum (fun I hI => hterm I)
      have hnonneg : 0 ≤ (∑ I : Fin 4 → Fin n, ‖barycenter 4 f I *
          (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))‖) :=
        Finset.sum_nonneg (fun I _ => norm_nonneg _)
      simpa only [pow_two] using mul_self_le_mul_self hnonneg hsumterm

lemma integral_sq_four_quartic_le_barycenter {n : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫ θ, (∑ I : Fin 4 → Fin n, barycenter 4 f I *
        (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))) ^ 2 ∂(sphereLaw n) ≤
      (∫ θ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
        (2 * hsNormSqBarycenter 4 f + 4 * hsNormSqBarycenter 2 f) := by
  classical
  have hleft :
      Integrable (fun θ : Fin n → ℝ =>
        (∑ I : Fin 4 → Fin n, barycenter 4 f I *
          (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))) ^ 2)
        (sphereLaw n) := integrable_sq_four_quartic hn f
  have hquad (i j : Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        ∑ k : Fin n, ∑ l : Fin n,
          fourLowerSliceMatrix (barycenter 4 f) i j k l * θ k * θ l)
        (sphereLaw n) := by
    apply integrable_finsetSum Finset.univ
    intro k hk
    apply integrable_finsetSum Finset.univ
    intro l hl
    have hmon : Integrable (fun θ : Fin n → ℝ => θ k * θ l)
        (sphereLaw n) := by
      simpa only [pow_one, one_mul] using integrable_coord_monomial hn k l 1 1
    apply (hmon.const_mul
      (fourLowerSliceMatrix (barycenter 4 f) i j k l)).congr
    filter_upwards [] with θ
    change fourLowerSliceMatrix (barycenter 4 f) i j k l * (θ k * θ l) = _
    ring
  have hquadMeas (i j : Fin n) : Measurable (fun θ : Fin n → ℝ =>
      ∑ k : Fin n, ∑ l : Fin n,
        fourLowerSliceMatrix (barycenter 4 f) i j k l * θ k * θ l) := by
    fun_prop
  have hquadSq (i j : Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        (∑ k : Fin n, ∑ l : Fin n,
          fourLowerSliceMatrix (barycenter 4 f) i j k l * θ k * θ l) ^ 2)
        (sphereLaw n) := by
    refine integrable_of_ae_bound
      (C := (∑ k : Fin n, ∑ l : Fin n,
        ‖fourLowerSliceMatrix (barycenter 4 f) i j k l‖) ^ 2)
      ((hquadMeas i j).pow_const 2) ?_
    filter_upwards [ae_abs_le_one_sphereLaw hn] with θ hθ
    rw [norm_pow]
    have hsum :
        ‖∑ k : Fin n, ∑ l : Fin n,
          fourLowerSliceMatrix (barycenter 4 f) i j k l * θ k * θ l‖ ≤
          ∑ k : Fin n, ∑ l : Fin n,
            ‖fourLowerSliceMatrix (barycenter 4 f) i j k l * θ k * θ l‖ := by
      calc
        ‖∑ k : Fin n, ∑ l : Fin n,
            fourLowerSliceMatrix (barycenter 4 f) i j k l * θ k * θ l‖ ≤
            ∑ k : Fin n, ‖∑ l : Fin n,
              fourLowerSliceMatrix (barycenter 4 f) i j k l * θ k * θ l‖ :=
          norm_sum_le _ _
        _ ≤ ∑ k : Fin n, ∑ l : Fin n,
              ‖fourLowerSliceMatrix (barycenter 4 f) i j k l * θ k * θ l‖ := by
          apply Finset.sum_le_sum
          intro k hk
          exact norm_sum_le _ _
    have hterm (k l : Fin n) :
        ‖fourLowerSliceMatrix (barycenter 4 f) i j k l * θ k * θ l‖ ≤
          ‖fourLowerSliceMatrix (barycenter 4 f) i j k l‖ := by
      rw [norm_mul, norm_mul]
      have hk : ‖θ k‖ ≤ (1 : ℝ) := by
        simpa [Real.norm_eq_abs] using hθ k
      have hl : ‖θ l‖ ≤ (1 : ℝ) := by
        simpa [Real.norm_eq_abs] using hθ l
      calc
        ‖fourLowerSliceMatrix (barycenter 4 f) i j k l‖ * ‖θ k‖ * ‖θ l‖ ≤
            ‖fourLowerSliceMatrix (barycenter 4 f) i j k l‖ * 1 * 1 := by
          gcongr
        _ = ‖fourLowerSliceMatrix (barycenter 4 f) i j k l‖ := by ring
    calc
      ‖∑ k : Fin n, ∑ l : Fin n,
          fourLowerSliceMatrix (barycenter 4 f) i j k l * θ k * θ l‖ ^ 2 ≤
          (∑ k : Fin n, ∑ l : Fin n,
            ‖fourLowerSliceMatrix (barycenter 4 f) i j k l * θ k * θ l‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hsum 2
      _ ≤ (∑ k : Fin n, ∑ l : Fin n,
          ‖fourLowerSliceMatrix (barycenter 4 f) i j k l‖) ^ 2 := by
        apply pow_le_pow_left₀
          (Finset.sum_nonneg (fun k _ => Finset.sum_nonneg
            (fun l _ => norm_nonneg _))) _ 2
        apply Finset.sum_le_sum
        intro k hk
        apply Finset.sum_le_sum
        intro l hl
        exact hterm k l
  have hrightInner (i : Fin n) :
      Integrable (fun θ : Fin n → ℝ => ∑ j : Fin n,
        (∑ k : Fin n, ∑ l : Fin n,
          fourLowerSliceMatrix (barycenter 4 f) i j k l * θ k * θ l) ^ 2)
        (sphereLaw n) := by
    apply integrable_finsetSum Finset.univ
    intro j hj
    exact hquadSq i j
  have hright :
      Integrable (fun θ : Fin n → ℝ => ∑ i : Fin n, ∑ j : Fin n,
        (∑ k : Fin n, ∑ l : Fin n,
          fourLowerSliceMatrix (barycenter 4 f) i j k l * θ k * θ l) ^ 2)
        (sphereLaw n) := by
    apply integrable_finsetSum Finset.univ
    intro i hi
    exact hrightInner i
  have hpoint :
      (fun θ : Fin n → ℝ =>
        (∑ I : Fin 4 → Fin n, barycenter 4 f I *
          (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))) ^ 2) ≤ᵐ[sphereLaw n]
      (fun θ : Fin n → ℝ => ∑ i : Fin n, ∑ j : Fin n,
        (∑ k : Fin n, ∑ l : Fin n,
          fourLowerSliceMatrix (barycenter 4 f) i j k l * θ k * θ l) ^ 2) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    exact four_quartic_sq_le_sum_sq_fourLowerSlice f θ hθ
  have hfactor (c : ℝ) (G : Fin n → Fin n → ℝ) :
      (∑ i : Fin n, ∑ j : Fin n, c * G i j) =
        c * (∑ i : Fin n, ∑ j : Fin n, G i j) := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, c * G i j) =
          ∑ i : Fin n, c * (∑ j : Fin n, G i j) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (Finset.mul_sum Finset.univ (fun j : Fin n => G i j) c).symm
      _ = c * (∑ i : Fin n, ∑ j : Fin n, G i j) := by
        exact (Finset.mul_sum Finset.univ
          (fun i : Fin n => ∑ j : Fin n, G i j) c).symm
  have htrace (i j : Fin n) :
      ∑ k : Fin n, fourLowerSliceMatrix (barycenter 4 f) i j k k =
        -2 * barycenter 2 f (pairIndexTwo i j) := by
    dsimp [fourLowerSliceMatrix]
    exact sum_barycenter_four_diagIndex_eq_neg_two_barycenter_two hn f hf hhom i j
  have htraceSq :
      (∑ i : Fin n, ∑ j : Fin n,
        (∑ k : Fin n, fourLowerSliceMatrix (barycenter 4 f) i j k k) ^ 2) =
      4 * hsNormSqBarycenter 2 f := by
    calc
      (∑ i : Fin n, ∑ j : Fin n,
          (∑ k : Fin n, fourLowerSliceMatrix (barycenter 4 f) i j k k) ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n,
            (-2 * barycenter 2 f (pairIndexTwo i j)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rw [htrace]
      _ = 4 * (∑ i : Fin n, ∑ j : Fin n,
          (barycenter 2 f (pairIndexTwo i j)) ^ 2) := by
        calc
          (∑ i : Fin n, ∑ j : Fin n,
              (-2 * barycenter 2 f (pairIndexTwo i j)) ^ 2) =
              ∑ i : Fin n, ∑ j : Fin n,
                4 * (barycenter 2 f (pairIndexTwo i j)) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            ring
          _ = 4 * (∑ i : Fin n, ∑ j : Fin n,
              (barycenter 2 f (pairIndexTwo i j)) ^ 2) :=
            hfactor 4 (fun i j => (barycenter 2 f (pairIndexTwo i j)) ^ 2)
      _ = 4 * hsNormSqBarycenter 2 f := by
        simpa [twoLowerMatrix] using
          congrArg (fun z : ℝ => 4 * z) (sum_sq_twoLowerMatrix_barycenter f)
  have hfrobenius :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (fourLowerSliceMatrix (barycenter 4 f) i j k l) ^ 2) =
      hsNormSqBarycenter 4 f := sum_sq_fourLowerSliceMatrix_barycenter f
  calc
    ∫ θ, (∑ I : Fin 4 → Fin n, barycenter 4 f I *
        (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))) ^ 2 ∂(sphereLaw n) ≤
        ∫ θ, ∑ i : Fin n, ∑ j : Fin n,
          (∑ k : Fin n, ∑ l : Fin n,
            fourLowerSliceMatrix (barycenter 4 f) i j k l * θ k * θ l) ^ 2
          ∂(sphereLaw n) := integral_mono_ae hleft hright hpoint
    _ = ∑ i : Fin n, ∑ j : Fin n, ∫ θ, (
          ∑ k : Fin n, ∑ l : Fin n,
            fourLowerSliceMatrix (barycenter 4 f) i j k l * θ k * θ l) ^ 2
          ∂(sphereLaw n) := by
      rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
        (hf := fun i hi => hrightInner i)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
        (hf := fun j hj => hquadSq i j)]
    _ = ∑ i : Fin n, ∑ j : Fin n,
        (∫ θ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
          (2 * (∑ k : Fin n, ∑ l : Fin n,
            (fourLowerSliceMatrix (barycenter 4 f) i j k l) ^ 2) +
            (∑ k : Fin n,
              fourLowerSliceMatrix (barycenter 4 f) i j k k) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [integral_sq_quadraticForm_sphereLaw hn
        (fourLowerSliceMatrix (barycenter 4 f) i j)
        (fourLowerSliceMatrix_barycenter_isSymm f i j) r]
    _ = (∫ θ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
        (2 * hsNormSqBarycenter 4 f + 4 * hsNormSqBarycenter 2 f) := by
      let c : ℝ := (∫ θ, θ r ^ 4 ∂(sphereLaw n)) / 3
      calc
        (∑ i : Fin n, ∑ j : Fin n,
            (∫ θ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
              (2 * (∑ k : Fin n, ∑ l : Fin n,
                (fourLowerSliceMatrix (barycenter 4 f) i j k l) ^ 2) +
                (∑ k : Fin n,
                  fourLowerSliceMatrix (barycenter 4 f) i j k k) ^ 2)) =
            c * (∑ i : Fin n, ∑ j : Fin n,
              (fun i j =>
                2 * (∑ k : Fin n, ∑ l : Fin n,
                  (fourLowerSliceMatrix (barycenter 4 f) i j k l) ^ 2) +
                (∑ k : Fin n,
                  fourLowerSliceMatrix (barycenter 4 f) i j k k) ^ 2) i j) := by
          exact hfactor c (fun i j =>
            2 * (∑ k : Fin n, ∑ l : Fin n,
              (fourLowerSliceMatrix (barycenter 4 f) i j k l) ^ 2) +
              (∑ k : Fin n,
                fourLowerSliceMatrix (barycenter 4 f) i j k k) ^ 2)
        _ = c * (2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (fourLowerSliceMatrix (barycenter 4 f) i j k l) ^ 2) +
            ∑ i : Fin n, ∑ j : Fin n,
              (∑ k : Fin n,
                fourLowerSliceMatrix (barycenter 4 f) i j k k) ^ 2) := by
          congr 1
          calc
            (∑ i : Fin n, ∑ j : Fin n,
                (2 * (∑ k : Fin n, ∑ l : Fin n,
                  (fourLowerSliceMatrix (barycenter 4 f) i j k l) ^ 2) +
                  (∑ k : Fin n,
                    fourLowerSliceMatrix (barycenter 4 f) i j k k) ^ 2)) =
                (∑ i : Fin n, ∑ j : Fin n,
                  2 * (∑ k : Fin n, ∑ l : Fin n,
                    (fourLowerSliceMatrix (barycenter 4 f) i j k l) ^ 2)) +
                ∑ i : Fin n, ∑ j : Fin n,
                  (∑ k : Fin n,
                    fourLowerSliceMatrix (barycenter 4 f) i j k k) ^ 2 := by
              simp_rw [Finset.sum_add_distrib]
            _ = 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
                (fourLowerSliceMatrix (barycenter 4 f) i j k l) ^ 2) +
                ∑ i : Fin n, ∑ j : Fin n,
                  (∑ k : Fin n,
                    fourLowerSliceMatrix (barycenter 4 f) i j k k) ^ 2 := by
              rw [hfactor 2 (fun i j =>
                ∑ k : Fin n, ∑ l : Fin n,
                  (fourLowerSliceMatrix (barycenter 4 f) i j k l) ^ 2)]
        _ = c * (2 * hsNormSqBarycenter 4 f + 4 * hsNormSqBarycenter 2 f) := by
          rw [hfrobenius, htraceSq]

lemma integral_sq_four_quartic_le {n : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫ θ, (∑ I : Fin 4 → Fin n, barycenter 4 f I *
        (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))) ^ 2 ∂(sphereLaw n) ≤
      56 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
  have h4 : hsNormSqBarycenter 4 f ≤ 24 * ‖hf.toLp f‖ ^ 2 := by
    rw [hsNormSqBarycenter_eq_factorial_mul_levelProj 4 f hf]
    have hproj := norm_sq_levelProjL2_le_norm_sq (n := n) (k := 4) (hf.toLp f)
    calc
      (Nat.factorial 4 : ℝ) *
          ‖levelProjL2 (n := n) 4 (hf.toLp f)‖ ^ 2 =
          24 * ‖levelProjL2 (n := n) 4 (hf.toLp f)‖ ^ 2 := by norm_num
      _ ≤ 24 * ‖hf.toLp f‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hproj (by norm_num)
  have h2 : hsNormSqBarycenter 2 f ≤ 2 * ‖hf.toLp f‖ ^ 2 := by
    rw [hsNormSqBarycenter_eq_factorial_mul_levelProj 2 f hf]
    have hproj := norm_sq_levelProjL2_le_norm_sq (n := n) (k := 2) (hf.toLp f)
    calc
      (Nat.factorial 2 : ℝ) *
          ‖levelProjL2 (n := n) 2 (hf.toLp f)‖ ^ 2 =
          2 * ‖levelProjL2 (n := n) 2 (hf.toLp f)‖ ^ 2 := by norm_num
      _ ≤ 2 * ‖hf.toLp f‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hproj (by norm_num)
  have hden : 0 < (n : ℝ) * ((n : ℝ) + 2) := by positivity
  calc
    ∫ θ, (∑ I : Fin 4 → Fin n, barycenter 4 f I *
        (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))) ^ 2 ∂(sphereLaw n) ≤
        (∫ θ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
          (2 * hsNormSqBarycenter 4 f + 4 * hsNormSqBarycenter 2 f) :=
      integral_sq_four_quartic_le_barycenter hn f hf hhom r
    _ = (3 / ((n : ℝ) * ((n : ℝ) + 2))) / 3 *
        (2 * hsNormSqBarycenter 4 f + 4 * hsNormSqBarycenter 2 f) := by
      rw [integral_pow_four_sphereLaw hn r]
    _ =
        (2 * hsNormSqBarycenter 4 f + 4 * hsNormSqBarycenter 2 f) /
          ((n : ℝ) * ((n : ℝ) + 2)) := by
      field_simp
    _ ≤ (56 * ‖hf.toLp f‖ ^ 2) /
          ((n : ℝ) * ((n : ℝ) + 2)) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hden)
      nlinarith
    _ = 56 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by ring

/-- The sphere bound at source degree four, target level zero: the sphere average of the
level-zero square is at most `(7/8) / (n (n+2)) · ‖f‖₂²` for a `0`-homogeneous `f ∈ L²(γⁿ)`. -/
theorem lintegral_lower_level_four_zero_sphere_le {n : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) :
    ∫⁻ θ, ENNReal.ofReal
        (((Nat.factorial 4 : ℝ)⁻¹ *
          ∑ I : Fin 4 → Fin n, barycenter 4 f I *
            (3 * θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))) ^ 2)
      ∂(sphereLaw n) ≤
      ENNReal.ofReal
        (((7 : ℝ) / 8) / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
  let c : ℝ := ((Nat.factorial 4 : ℝ)⁻¹ * 3) ^ 2
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    (∑ I : Fin 4 → Fin n, barycenter 4 f I *
      (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))) ^ 2
  have hg : Integrable g (sphereLaw n) := by
    exact (integrable_sq_four_quartic hn f).congr
      (Filter.Eventually.of_forall (fun θ => by rfl))
  have hcg : Integrable (fun θ => c * g θ) (sphereLaw n) := hg.const_mul c
  have hcg_nonneg : 0 ≤ᵐ[(sphereLaw n)] fun θ => c * g θ := by
    filter_upwards [] with θ
    dsimp [c, g]
    positivity
  have hagg : c * ∫ θ, g θ ∂(sphereLaw n) ≤
      ((7 : ℝ) / 8) / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
    have hquad := integral_sq_four_quartic_le hn f hf hhom ⟨0, hn⟩
    calc
      c * ∫ θ, g θ ∂(sphereLaw n) ≤
          c * (56 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_left
        · simpa [g] using hquad
        · dsimp [c]
          positivity
      _ = ((7 : ℝ) / 8) / ((n : ℝ) * ((n : ℝ) + 2)) *
          ‖hf.toLp f‖ ^ 2 := by
        dsimp [c]
        norm_num
        ring
  calc
    ∫⁻ θ, ENNReal.ofReal
        (((Nat.factorial 4 : ℝ)⁻¹ *
          ∑ I : Fin 4 → Fin n, barycenter 4 f I *
            (3 * θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))) ^ 2)
        ∂(sphereLaw n) =
      ∫⁻ θ, ENNReal.ofReal (c * g θ) ∂(sphereLaw n) := by
        apply lintegral_congr
        intro θ
        congr 1
        have hsum3 :
            (∑ I : Fin 4 → Fin n, barycenter 4 f I *
              (3 * θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))) =
            3 * (∑ I : Fin 4 → Fin n, barycenter 4 f I *
              (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))) := by
          calc
            (∑ I : Fin 4 → Fin n, barycenter 4 f I *
                (3 * θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))) =
                ∑ I : Fin 4 → Fin n, 3 * (barycenter 4 f I *
                  (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))) := by
              apply Finset.sum_congr rfl
              intro I hI
              ring
            _ = 3 * (∑ I : Fin 4 → Fin n, barycenter 4 f I *
                (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))) :=
              (Finset.mul_sum Finset.univ
                (fun I : Fin 4 → Fin n => barycenter 4 f I *
                  (θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))) 3).symm
        rw [hsum3]
        dsimp [c, g]
        ring
    _ = ENNReal.ofReal (∫ θ, c * g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcg hcg_nonneg]
    _ = ENNReal.ofReal (c * ∫ θ, g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.integral_const_mul]
    _ ≤ ENNReal.ofReal
        (((7 : ℝ) / 8) / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
      exact ENNReal.ofReal_le_ofReal hagg

/-- Source degree four, target level zero: the frame average of the squared level-zero part of
`levelDefect 4 f A` is at most `(7/8) / (n (n+2)) · ‖f‖₂²`. -/
theorem lintegral_lower_level_four_zero_frame_le {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 0 (levelDefect 4 f A (hres A))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal
        (((7 : ℝ) / 8) / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
  have hn : 0 < n := by omega
  rw [lintegral_lower_level_four_zero_frame_eq_sphere hmn ν hν f hres]
  exact lintegral_lower_level_four_zero_sphere_le hn f hf hhom

/-! ## The fixed degree-four lower aggregate -/

/-- Source degree four (§6 of TR20-093): for a uniform frame law and a `0`-homogeneous
`f ∈ L²(γⁿ)`, the frame average of the lower aggregate `∑_{r<4} ‖(levelDefect 4 f A)^{=r}‖²` is at
most `(63/8) / (n (n+2)) · ‖f‖₂²`.

The odd target levels vanish by parity, so this is the sum of the `r = 0` and `r = 2` bounds.  The
top level of `levelDefect 4` is not included; it is the paper's separate `Q₄` term. -/
theorem lintegral_lower_level_four_frame_le {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ Finset.range 4,
          ‖levelProjL2 (n := m) r (levelDefect 4 f A (hres A))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal
        (((63 : ℝ) / 8) / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
  have hn : 0 < n := by omega
  have hlower (A : Matrix (Fin m) (Fin n) ℝ) :
      ∑ r ∈ Finset.range 4,
          ‖levelProjL2 (n := m) r (levelDefect 4 f A (hres A))‖ ^ 2 =
        ‖levelProjL2 (n := m) 0 (levelDefect 4 f A (hres A))‖ ^ 2 +
          ‖levelProjL2 (n := m) 2 (levelDefect 4 f A (hres A))‖ ^ 2 := by
    rw [show (∑ r ∈ Finset.range 4,
          ‖levelProjL2 (n := m) r (levelDefect 4 f A (hres A))‖ ^ 2) =
        ‖levelProjL2 (n := m) 0 (levelDefect 4 f A (hres A))‖ ^ 2 +
          (‖levelProjL2 (n := m) 1 (levelDefect 4 f A (hres A))‖ ^ 2 +
            (‖levelProjL2 (n := m) 2 (levelDefect 4 f A (hres A))‖ ^ 2 +
              ‖levelProjL2 (n := m) 3 (levelDefect 4 f A (hres A))‖ ^ 2)) by
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ]
      simp [add_assoc]]
    have h1 : levelProjL2 (n := m) 1 (levelDefect 4 f A (hres A)) = 0 := by
      rw [levelProjL2_levelDefect_of_lt (by omega) f A (hres A)]
      rw [neg_eq_zero]
      exact levelProjL2_odd_restrictPoly_levelTruncMv_four A f 1 ⟨0, by norm_num⟩
    have h3 : levelProjL2 (n := m) 3 (levelDefect 4 f A (hres A)) = 0 := by
      rw [levelProjL2_levelDefect_of_lt (by omega) f A (hres A)]
      rw [neg_eq_zero]
      exact levelProjL2_odd_restrictPoly_levelTruncMv_four A f 3 ⟨1, by norm_num⟩
    rw [h1, h3]
    simp
  have hzero : ∀ᵐ A ∂ν,
      ENNReal.ofReal
          (‖levelProjL2 (n := m) 0 (levelDefect 4 f A (hres A))‖ ^ 2) =
        ENNReal.ofReal
          (fourZeroLowerProjectionForm (barycenter 4 f) (A.transpose * A)) := by
    filter_upwards [hν.coisometry] with A hA
    obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
    have hfixed := norm_sq_levelProjL2_zero_restrictPoly_levelTruncMv_four_of_normal
      hmn A hA hθ hAθ f
    have hmat : A.transpose * A = projPerpMatrix θ :=
      transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ
    rw [levelProjL2_levelDefect_of_lt (by omega) f A (hres A), norm_neg, hfixed]
    rw [← fourZeroLowerProjectionForm_projPerpMatrix (barycenter 4 f) θ, ← hmat]
  have htwo : ∀ᵐ A ∂ν,
      ENNReal.ofReal
          (‖levelProjL2 (n := m) 2 (levelDefect 4 f A (hres A))‖ ^ 2) =
        ENNReal.ofReal
          (fourSecondLowerProjectionForm (barycenter 4 f)
            (A.transpose * A)) := by
    filter_upwards [hν.coisometry] with A hA
    obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
    have hfixed :=
      norm_sq_levelProjL2_two_restrictPoly_levelTruncMv_four_of_normal_eq_projection
        hmn A hA hθ hAθ f
    have hmat : A.transpose * A = projPerpMatrix θ :=
      transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ
    rw [levelProjL2_levelDefect_of_lt (by omega) f A (hres A), norm_neg, hfixed,
      hmat, fourSecondLowerProjectionForm_projPerpMatrix]
  have hframe : ∀ᵐ A ∂ν,
      ENNReal.ofReal
          (∑ r ∈ Finset.range 4,
            ‖levelProjL2 (n := m) r (levelDefect 4 f A (hres A))‖ ^ 2) =
        ENNReal.ofReal
          (‖levelProjL2 (n := m) 0 (levelDefect 4 f A (hres A))‖ ^ 2) +
          ENNReal.ofReal
            (‖levelProjL2 (n := m) 2 (levelDefect 4 f A (hres A))‖ ^ 2) := by
    filter_upwards [] with A
    rw [hlower A, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  have hmeas : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      ENNReal.ofReal (fourZeroLowerProjectionForm (barycenter 4 f) Pm) +
        ENNReal.ofReal (fourSecondLowerProjectionForm (barycenter 4 f) Pm)) :=
    (measurable_fourZeroLowerProjectionForm (barycenter 4 f)).ennreal_ofReal.add
      (measurable_fourSecondLowerProjectionForm (barycenter 4 f)).ennreal_ofReal
  have hframe' : ∀ᵐ A ∂ν,
      ENNReal.ofReal
          (∑ r ∈ Finset.range 4,
            ‖levelProjL2 (n := m) r (levelDefect 4 f A (hres A))‖ ^ 2) =
        ENNReal.ofReal
            (fourZeroLowerProjectionForm (barycenter 4 f) (A.transpose * A)) +
          ENNReal.ofReal
            (fourSecondLowerProjectionForm (barycenter 4 f) (A.transpose * A)) := by
    filter_upwards [hframe, hzero, htwo] with A hsum hz ht
    rw [hsum, hz, ht]
  have hzero_sphere :
      ∫⁻ θ, ENNReal.ofReal
          (fourZeroLowerProjectionForm (barycenter 4 f) (projPerpMatrix θ))
        ∂(sphereLaw n) ≤
        ENNReal.ofReal
          (((7 : ℝ) / 8) / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
    calc
      ∫⁻ θ, ENNReal.ofReal
          (fourZeroLowerProjectionForm (barycenter 4 f) (projPerpMatrix θ))
          ∂(sphereLaw n) =
          ∫⁻ θ, ENNReal.ofReal
            (((Nat.factorial 4 : ℝ)⁻¹ *
              ∑ I : Fin 4 → Fin n, barycenter 4 f I *
                (3 * θ (I 0) * θ (I 1) * θ (I 2) * θ (I 3))) ^ 2)
            ∂(sphereLaw n) := by
        apply lintegral_congr
        intro θ
        rw [fourZeroLowerProjectionForm_projPerpMatrix]
      _ ≤ ENNReal.ofReal
          (((7 : ℝ) / 8) / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) :=
        lintegral_lower_level_four_zero_sphere_le hn f hf hhom
  have htwo_sphere := lintegral_lower_level_four_two_sphere_le hn f hf hhom
  have hzero_sphere_meas : Measurable (fun θ : Fin n → ℝ =>
      ENNReal.ofReal
        (fourZeroLowerProjectionForm (barycenter 4 f) (projPerpMatrix θ))) :=
    (measurable_fourZeroLowerProjectionForm (barycenter 4 f)).ennreal_ofReal.comp
      measurable_projPerpMatrix
  calc
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ Finset.range 4,
          ‖levelProjL2 (n := m) r (levelDefect 4 f A (hres A))‖ ^ 2) ∂ν =
      ∫⁻ A, ENNReal.ofReal
          (fourZeroLowerProjectionForm (barycenter 4 f) (A.transpose * A)) +
        ENNReal.ofReal
          (fourSecondLowerProjectionForm (barycenter 4 f) (A.transpose * A)) ∂ν :=
      lintegral_congr_ae hframe'
    _ = ∫⁻ θ, ENNReal.ofReal
          (fourZeroLowerProjectionForm (barycenter 4 f) (projPerpMatrix θ)) +
        ENNReal.ofReal
          (fourSecondLowerProjectionForm (barycenter 4 f) (projPerpMatrix θ))
          ∂(sphereLaw n) :=
      lintegral_comp_transpose_mul_self hmn ν hν hmeas
    _ = (∫⁻ θ, ENNReal.ofReal
          (fourZeroLowerProjectionForm (barycenter 4 f) (projPerpMatrix θ))
          ∂(sphereLaw n)) +
        ∫⁻ θ, ENNReal.ofReal
          (fourSecondLowerProjectionForm (barycenter 4 f) (projPerpMatrix θ))
          ∂(sphereLaw n) := by
      rw [MeasureTheory.lintegral_add_left hzero_sphere_meas]
    _ ≤ ENNReal.ofReal
          (((7 : ℝ) / 8) / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) +
        ENNReal.ofReal
          (7 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) :=
      add_le_add hzero_sphere htwo_sphere
    _ = ENNReal.ofReal
          (((63 : ℝ) / 8) / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end
end UniqueGames.EldanMoshkovitz
