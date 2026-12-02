import Gaussian.Hypercontractivity.OU.EntropySemigroup
import Gaussian.Hypercontractivity.Coordinate.LogSobolev
import Gaussian.Hypercontractivity.OU.RealLineReduction
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Gaussian.Isoperimetry.BasicLemmas
import Gaussian.Isoperimetry.PolynomialNorms

/-!
# Entropy dissipation on the real line

The class `MooGaussianRealSmoothInput` of smooth inputs on `ℝ`, and the entropy dissipation
formula `d/dt Ent(P_t h) = -∫ (P_t h)'² / P_t h dγ₁` along the one-dimensional
Ornstein–Uhlenbeck semigroup for such `h` bounded below by `c > 0`, obtained from the Euclidean
formula `gaussianEntropyEuc_hasDerivAt_ornsteinUhlenbeck_of_smoothInput` in dimension `1`.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

/-- Smooth inputs on the real line: `h` takes values in `[0,1]`, is of class `C³`, and its first
three derivatives are bounded by `C (1 + |x|^m)`. These are the hypotheses under which the
one-dimensional semigroup lemmas apply; `mooGaussianAεSmoothInput_coordOne_of_real` shows that
they give a `MooGaussianAεSmoothInput` in dimension `1`. -/
structure MooGaussianRealSmoothInput
    (h : ℝ → ℝ) : Prop where
  range : ∀ x, 0 ≤ h x ∧ h x ≤ 1
  smooth : ContDiff ℝ 3 h
  deriv_growth :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖deriv h x‖ ≤ C * (1 + ‖x‖ ^ m)
  deriv2_growth :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖deriv (deriv h) x‖ ≤ C * (1 + ‖x‖ ^ m)
  deriv3_growth :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖deriv (deriv (deriv h)) x‖ ≤ C * (1 + ‖x‖ ^ m)

lemma gradient'_coord_one_eq_deriv2
    (h : ℝ → ℝ) (x : Fin 1 → ℝ) :
    gradient' (fun y : Fin 1 → ℝ => deriv h (y 0)) x 0 = deriv (deriv h) (x 0) := by
  have hupdate :
      (fun t : ℝ => Function.update x 0 t) = (fun t : ℝ => fun _ : Fin 1 => t) := by
    funext t
    ext i
    fin_cases i
    simp
  rw [gradient', hupdate, deriv]
  rfl

lemma gradient'_coord_one_eq_deriv3
    (h : ℝ → ℝ) (x : Fin 1 → ℝ) :
    gradient' (fun y : Fin 1 → ℝ => deriv (deriv h) (y 0)) x 0 =
      deriv (deriv (deriv h)) (x 0) := by
  have hupdate :
      (fun t : ℝ => Function.update x 0 t) = (fun t : ℝ => fun _ : Fin 1 => t) := by
    funext t
    ext i
    fin_cases i
    simp
  rw [gradient', hupdate, deriv]
  rfl

/-- A smooth input on `ℝ`, viewed on `Fin 1 → ℝ`, is a smooth input in the sense of
`MooGaussianAεSmoothInput`. -/
lemma mooGaussianAεSmoothInput_coordOne_of_real
    {h : ℝ → ℝ} (hh : MooGaussianRealSmoothInput h) :
    MooGaussianAεSmoothInput 1 (fun x : Fin 1 → ℝ => h (x 0)) := by
  refine
    { range := ?_
      smooth := ?_
      grad_growth := ?_
      hess_growth := ?_
      third_growth := ?_ }
  · intro x
    exact hh.range (x 0)
  · have hproj : ContDiff ℝ 3 (fun x : Fin 1 → ℝ => x 0) := by
      convert ((ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ)).contDiff using 1
      ext x
      rfl
    exact hh.smooth.comp hproj
  · rcases hh.deriv_growth with ⟨C, m, hC, hm, hbound⟩
    refine ⟨C, m, hC, hm, ?_⟩
    intro i x
    fin_cases i
    have hx0 : ‖x 0‖ ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using (Gaussian.BobkovHelpers.abs_coord_le_norm x 0)
    have hpow : ‖x 0‖ ^ m ≤ ‖x‖ ^ m := Real.rpow_le_rpow (norm_nonneg _) hx0 hm
    calc
      ‖gradient' (fun y : Fin 1 → ℝ => h (y 0)) x 0‖
          = ‖deriv h (x 0)‖ := by rw [gradient'_coord_one_eq_deriv]
      _ ≤ C * (1 + ‖x 0‖ ^ m) := hbound (x 0)
      _ ≤ C * (1 + ‖x‖ ^ m) := by gcongr
  · rcases hh.deriv2_growth with ⟨C, m, hC, hm, hbound⟩
    refine ⟨C, m, hC, hm, ?_⟩
    intro i j x
    fin_cases i
    fin_cases j
    have hx0 : ‖x 0‖ ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using (Gaussian.BobkovHelpers.abs_coord_le_norm x 0)
    have hpow : ‖x 0‖ ^ m ≤ ‖x‖ ^ m := Real.rpow_le_rpow (norm_nonneg _) hx0 hm
    have hgrad_eq :
        (fun x : Fin 1 → ℝ => gradient' (fun y : Fin 1 → ℝ => h (y 0)) x 0) =
          fun x : Fin 1 → ℝ => deriv h (x 0) := by
      funext x
      rw [gradient'_coord_one_eq_deriv]
    calc
      ‖gradient' (fun x => gradient' (fun y : Fin 1 → ℝ => h (y 0)) x 0) x 0‖
          = ‖gradient' (fun y : Fin 1 → ℝ => deriv h (y 0)) x 0‖ := by
              simp [hgrad_eq]
      _ = ‖deriv (deriv h) (x 0)‖ := by
            rw [gradient'_coord_one_eq_deriv2]
      _ ≤ C * (1 + ‖x 0‖ ^ m) := hbound (x 0)
      _ ≤ C * (1 + ‖x‖ ^ m) := by gcongr
  · rcases hh.deriv3_growth with ⟨C, m, hC, hm, hbound⟩
    refine ⟨C, m, hC, hm, ?_⟩
    intro i j k x
    fin_cases i
    fin_cases j
    fin_cases k
    have hx0 : ‖x 0‖ ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using (Gaussian.BobkovHelpers.abs_coord_le_norm x 0)
    have hpow : ‖x 0‖ ^ m ≤ ‖x‖ ^ m := Real.rpow_le_rpow (norm_nonneg _) hx0 hm
    have hgrad_eq :
        (fun x : Fin 1 → ℝ => gradient' (fun y : Fin 1 → ℝ => h (y 0)) x 0) =
          fun x : Fin 1 → ℝ => deriv h (x 0) := by
      funext x
      rw [gradient'_coord_one_eq_deriv]
    have hgrad2_eq :
        (fun x : Fin 1 → ℝ => gradient' (fun y : Fin 1 → ℝ => gradient' (fun z : Fin 1 → ℝ => h (z 0)) y 0) x 0) =
          fun x : Fin 1 → ℝ => deriv (deriv h) (x 0) := by
      funext x
      rw [hgrad_eq, gradient'_coord_one_eq_deriv2]
    calc
      ‖gradient' (fun x => gradient' (fun x => gradient' (fun y : Fin 1 → ℝ => h (y 0)) x 0) x 0) x 0‖
          = ‖gradient' (fun y : Fin 1 → ℝ => deriv (deriv h) (y 0)) x 0‖ := by
              simp [hgrad2_eq]
      _ = ‖deriv (deriv (deriv h)) (x 0)‖ := by
            rw [gradient'_coord_one_eq_deriv3]
      _ ≤ C * (1 + ‖x 0‖ ^ m) := hbound (x 0)
      _ ≤ C * (1 + ‖x‖ ^ m) := by gcongr

/-- Entropy dissipation on `ℝ`: for a smooth input `h ≥ c > 0` and `t > 0`, `s ↦ Ent(P_s h)` has
derivative `-∫ (P_t h)'² / P_t h dγ₁` at `t`. Transported from the Euclidean theorem in
dimension `1`. -/
theorem gaussianEntropyReal_hasDerivAt_ornsteinUhlenbeck_of_smoothInput
    {h : ℝ → ℝ} (hh : MooGaussianRealSmoothInput h)
    {c t : ℝ} (hc : 0 < c) (hlower : ∀ x, c ≤ h x) (ht : 0 < t) :
    HasDerivAt
      (fun s =>
        gaussianEntropyReal (fun x => ornsteinUhlenbeck' 1 s (fun y : Fin 1 → ℝ => h (y 0)) (fun _ => x)))
      (-(∫ x, ((deriv (fun z =>
          ornsteinUhlenbeck' 1 t (fun y : Fin 1 → ℝ => h (y 0)) (fun _ => z)) x) ^ (2 : ℕ)) /
          ornsteinUhlenbeck' 1 t (fun y : Fin 1 → ℝ => h (y 0)) (fun _ => x)
        ∂ProbabilityTheory.gaussianReal 0 1))
      t := by
  let h1 : (Fin 1 → ℝ) → ℝ := fun x => h (x 0)
  have hh1 : MooGaussianAεSmoothInput 1 h1 := mooGaussianAεSmoothInput_coordOne_of_real hh
  have hEuc :=
    gaussianEntropyEuc_hasDerivAt_ornsteinUhlenbeck_of_smoothInput
      (n := 1) (f := h1) (c := c) (t := t) hh1 hc
      (by
        intro x
        simpa [h1] using hlower (x 0))
      ht
  have hEqFun :
      (fun s =>
        gaussianEntropyEuc 1
          (Gaussian.ornsteinUhlenbeckEuc 1 s (fun y : Gaussian.GaussianSpaceEuc 1 => h1 y.ofLp))) =
      (fun s =>
        gaussianEntropyReal (fun x =>
          ornsteinUhlenbeck' 1 s h1 (fun _ => x))) := by
    funext s
    change
      gaussianEntropyEuc 1 (fun x : Gaussian.GaussianSpaceEuc 1 => ornsteinUhlenbeck' 1 s h1 x.ofLp) =
        gaussianEntropyReal (fun x => ornsteinUhlenbeck' 1 s h1 (fun _ => x))
    rw [gaussianEntropyEuc_eq_coordinate]
    exact gaussianEntropyCoord_one_eq_real (fun x => ornsteinUhlenbeck' 1 s h1 (fun _ => x))
  have hEqDeriv :
      (-∫ x,
          Gaussian.carreduChampSelfEuc
              (Gaussian.ornsteinUhlenbeckEuc 1 t (fun y : Gaussian.GaussianSpaceEuc 1 => h1 y.ofLp)) x /
            Gaussian.ornsteinUhlenbeckEuc 1 t (fun y : Gaussian.GaussianSpaceEuc 1 => h1 y.ofLp) x
        ∂Gaussian.gaussianMeasureEuc 1) =
      (-(∫ x, ((deriv (fun z => ornsteinUhlenbeck' 1 t h1 (fun _ => z)) x) ^ (2 : ℕ)) /
          ornsteinUhlenbeck' 1 t h1 (fun _ => x) ∂ProbabilityTheory.gaussianReal 0 1)) := by
    let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
    have hμ :
        MeasurePreserving e (Gaussian.coordinateGaussian 1) (ProbabilityTheory.gaussianReal 0 1) := by
      simpa [Gaussian.coordinateGaussian, e] using
        (MeasureTheory.measurePreserving_piUnique
          (fun _ : Fin 1 => ProbabilityTheory.gaussianReal 0 1))
    rw [Gaussian.gaussianMeasureEuc_eq_map]
    calc
      (-∫ x,
          Gaussian.carreduChampSelfEuc
              (Gaussian.ornsteinUhlenbeckEuc 1 t (fun y : Gaussian.GaussianSpaceEuc 1 => h1 y.ofLp)) x /
            Gaussian.ornsteinUhlenbeckEuc 1 t (fun y : Gaussian.GaussianSpaceEuc 1 => h1 y.ofLp) x
        ∂Measure.map (⇑(Gaussian.euclideanToCoord 1)) (Gaussian.coordinateGaussian 1))
          =
        (-(∫ x : Fin 1 → ℝ,
            Gaussian.carreduChampSelfEuc
                (fun y : Gaussian.GaussianSpaceEuc 1 =>
                  ornsteinUhlenbeck' 1 t h1 y.ofLp) (WithLp.toLp 2 x) /
              ornsteinUhlenbeck' 1 t h1 x
          ∂Gaussian.coordinateGaussian 1)) := by
            congr 1
            exact
              (MeasureTheory.integral_map_equiv (Gaussian.euclideanToCoord 1)
                (fun y : Gaussian.GaussianSpaceEuc 1 =>
                  Gaussian.carreduChampSelfEuc
                      (Gaussian.ornsteinUhlenbeckEuc 1 t (fun z : Gaussian.GaussianSpaceEuc 1 => h1 z.ofLp)) y /
                    Gaussian.ornsteinUhlenbeckEuc 1 t (fun z : Gaussian.GaussianSpaceEuc 1 => h1 z.ofLp) y))
      _ =
        (-(∫ x : Fin 1 → ℝ,
            (∑ i : Fin 1,
                (gradient' (fun y : Fin 1 → ℝ => ornsteinUhlenbeck' 1 t h1 y) x i) ^ (2 : ℕ)) /
              ornsteinUhlenbeck' 1 t h1 x
          ∂Gaussian.coordinateGaussian 1)) := by
            congr 1
            refine integral_congr_ae ?_
            refine ae_of_all _ ?_
            intro x
            change
              Gaussian.carreduChampSelfEuc (fun y : Gaussian.GaussianSpaceEuc 1 => ornsteinUhlenbeck' 1 t h1 y.ofLp)
                  (WithLp.toLp 2 x) /
                ornsteinUhlenbeck' 1 t h1 x =
              (∑ i : Fin 1, (gradient' (fun y : Fin 1 → ℝ => ornsteinUhlenbeck' 1 t h1 y) x i) ^ (2 : ℕ)) /
                ornsteinUhlenbeck' 1 t h1 x
            rw [carreduChampSelfEuc_eq_gradient_sq]
      _ = (-(∫ x : Fin 1 → ℝ,
            ((deriv (fun z => ornsteinUhlenbeck' 1 t h1 (fun _ => z)) (x 0)) ^ (2 : ℕ)) /
              ornsteinUhlenbeck' 1 t h1 (fun _ => x 0)
          ∂Gaussian.coordinateGaussian 1)) := by
            congr 1
            refine integral_congr_ae ?_
            refine ae_of_all _ ?_
            intro x
            have hfun :
                (fun y : Fin 1 → ℝ => ornsteinUhlenbeck' 1 t h1 y) =
                  fun y : Fin 1 → ℝ => ornsteinUhlenbeck' 1 t h1 (fun _ : Fin 1 => y 0) := by
              funext y
              congr 1
              funext i
              fin_cases i
              rfl
            have hx : x = (fun _ : Fin 1 => x 0) := by
              funext i
              fin_cases i
              rfl
            dsimp
            rw [Fin.sum_univ_one, hfun]
            have hgrad :
                gradient'
                    (fun y : Fin 1 → ℝ =>
                      ornsteinUhlenbeck' 1 t h1 (fun _ : Fin 1 => y 0)) x 0 =
                  deriv
                    (fun z : ℝ =>
                      ornsteinUhlenbeck' 1 t h1 (fun _ : Fin 1 => z)) (x 0) := by
              exact gradient'_coord_one_eq_deriv
                (h := fun z : ℝ => ornsteinUhlenbeck' 1 t h1 (fun _ : Fin 1 => z))
                (x := x)
            rw [hgrad, hx]
      _ = (-(∫ x : ℝ, ((deriv (fun z => ornsteinUhlenbeck' 1 t h1 (fun _ => z)) x) ^ (2 : ℕ)) /
          ornsteinUhlenbeck' 1 t h1 (fun _ => x) ∂ProbabilityTheory.gaussianReal 0 1)) := by
            congr 1
            simpa [e] using
              (MeasureTheory.MeasurePreserving.integral_comp
                (h₁ := hμ) (h₂ := e.measurableEmbedding)
                (g := fun z : ℝ =>
                  ((deriv (fun z => ornsteinUhlenbeck' 1 t h1 (fun _ => z)) z) ^ (2 : ℕ)) /
                    ornsteinUhlenbeck' 1 t h1 (fun _ => z)))
  rw [hEqFun] at hEuc
  rw [hEqDeriv] at hEuc
  simpa [h1] using hEuc

end

end Gaussian
