import Invariance.Mossel.Borell.SVD.OperatorNormEndpoint
import Invariance.Mossel.Borell.SVD.RectangularJointPadding

/-!
# Rectangular operator-norm form of the SVD Borell extension

This file proves the finite-dimensional rectangular case of Corollary 5.2 of Mossel, *Gaussian
bounds for noise correlation of functions*, by reduction to the square case. A Gaussian joint
law on `(Fin n → ℝ) × (Fin m → ℝ)` with standard marginals and rectangular cross-covariance
operator `C : ℝ^m → ℝ^n` is padded to a square ambient coordinate space `Fin N → ℝ`, where
the square operator-norm form
`mossel_cor_bor_extended_closed_from_centered_coordinate_covariance_values_of_norm_bound`
applies.
-/

namespace Invariance.Mossel
open ForMathlib

open MeasureTheory ProbabilityTheory

noncomputable section

variable {n m N : ℕ}

/-- Initial-coordinate truncation on raw coordinate functions. -/
def initialSegmentTruncate (h : n ≤ N) : (Fin N → ℝ) → (Fin n → ℝ) :=
  fun x i => x (Fin.castLE h i)

lemma measurable_initialSegmentTruncate (h : n ≤ N) :
    Measurable (initialSegmentTruncate h) :=
  Measurable.of_eval fun i => measurable_pi_apply (Fin.castLE h i)

@[simp]
lemma initialSegmentTruncate_initialSegmentReplace
    (h : n ≤ N) (x : Fin n → ℝ) (z : Fin N → ℝ) :
    initialSegmentTruncate h (initialSegmentReplace n N (x, z)) = x := by
  ext i
  simp [initialSegmentTruncate, initialSegmentReplace]

/--
The initial-coordinate truncation of a standard ambient product Gaussian is a
standard product Gaussian on the smaller coordinate space.
-/
theorem gaussianPi_map_initialSegmentTruncate
    (h : n ≤ N) :
    (gaussianPi N).map (initialSegmentTruncate h) = gaussianPi n := by
  have hreplace := gaussianPi_prod_map_initialSegmentReplace (n := n) (N := N) h
  have hmap := congrArg (fun μ : Measure (Fin N → ℝ) =>
      μ.map (initialSegmentTruncate h)) hreplace
  change (((gaussianPi n).prod (gaussianPi N)).map (initialSegmentReplace n N)).map
      (initialSegmentTruncate h) =
    (gaussianPi N).map (initialSegmentTruncate h) at hmap
  rw [Measure.map_map (measurable_initialSegmentTruncate h)
    measurable_initialSegmentReplace] at hmap
  have hcomp :
      initialSegmentTruncate h ∘ initialSegmentReplace n N =
        (Prod.fst : (Fin n → ℝ) × (Fin N → ℝ) → Fin n → ℝ) := by
    ext xz i
    simp [initialSegmentTruncate, initialSegmentReplace]
  rw [hcomp, Measure.map_fst_prod] at hmap
  simp at hmap
  exact hmap.symm

/-- Gaussian means are preserved by lifting a function to ambient initial coordinates. -/
theorem gaussianMean_initialSegmentTruncate
    (h : n ≤ N) {f : (Fin n → ℝ) → ℝ} (hf_meas : Measurable f) :
    gaussianMean N (fun x : Fin N → ℝ => f (initialSegmentTruncate h x)) =
      gaussianMean n f := by
  unfold gaussianMean
  change
    ∫ x : Fin N → ℝ, f (initialSegmentTruncate h x) ∂gaussianPi N =
      ∫ x : Fin n → ℝ, f x ∂gaussianPi n
  have hmap :
      ∫ x : Fin n → ℝ, f x ∂((gaussianPi N).map (initialSegmentTruncate h)) =
        ∫ x : Fin N → ℝ, f (initialSegmentTruncate h x) ∂gaussianPi N :=
    integral_map (measurable_initialSegmentTruncate h).aemeasurable
      hf_meas.aestronglyMeasurable
  rw [gaussianPi_map_initialSegmentTruncate h] at hmap
  exact hmap.symm

/--
The product expectation of lifted functions under the padded square law is the
original rectangular joint expectation.
-/
theorem rectangularJointSquarePad_integral_initialSegmentTruncate_product
    (hn : n ≤ N) (hm : m ≤ N)
    {joint : Measure ((Fin n → ℝ) × (Fin m → ℝ))} [IsGaussian joint]
    (f : (Fin n → ℝ) → ℝ) (g : (Fin m → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g) :
    (∫ xy : (Fin N → ℝ) × (Fin N → ℝ),
        f (initialSegmentTruncate hn xy.1) *
          g (initialSegmentTruncate hm xy.2)
        ∂rectangularJointSquarePad (n := n) (m := m) (N := N) joint) =
      ∫ xy : (Fin n → ℝ) × (Fin m → ℝ), f xy.1 * g xy.2 ∂joint := by
  let Rect := (Fin n → ℝ) × (Fin m → ℝ)
  let Fill := (Fin N → ℝ) × (Fin N → ℝ)
  let filler : Measure Fill := (gaussianPi N).prod (gaussianPi N)
  let H : Rect → ℝ := fun xy => f xy.1 * g xy.2
  have hH_meas : Measurable H := by
    exact (hf_meas.comp measurable_fst).mul (hg_meas.comp measurable_snd)
  unfold rectangularJointSquarePad
  have hmap :
      ∫ xy : (Fin N → ℝ) × (Fin N → ℝ),
          f (initialSegmentTruncate hn xy.1) *
            g (initialSegmentTruncate hm xy.2)
          ∂(joint.prod filler).map (rectangularJointSquarePadMap n m N) =
        ∫ data : Rect × Fill,
          f (initialSegmentTruncate hn (rectangularJointSquarePadMap n m N data).1) *
            g (initialSegmentTruncate hm (rectangularJointSquarePadMap n m N data).2)
          ∂joint.prod filler :=
    integral_map
      (by
        exact measurable_rectangularJointSquarePadMap.aemeasurable)
      (by
        exact ((hf_meas.comp ((measurable_initialSegmentTruncate hn).comp measurable_fst)).mul
          (hg_meas.comp ((measurable_initialSegmentTruncate hm).comp measurable_snd))).aestronglyMeasurable)
  rw [hmap]
  have hpoint :
      (fun data : Rect × Fill =>
          f (initialSegmentTruncate hn (rectangularJointSquarePadMap n m N data).1) *
            g (initialSegmentTruncate hm (rectangularJointSquarePadMap n m N data).2)) =
        fun data : Rect × Fill => H data.1 := by
    ext data
    simp [H, rectangularJointSquarePadMap]
  rw [hpoint]
  have hfstmap : (joint.prod filler).map (Prod.fst : Rect × Fill → Rect) = joint := by
    rw [Measure.map_fst_prod]
    simp [filler]
  have hprod :
      ∫ xy : Rect, H xy ∂((joint.prod filler).map (Prod.fst : Rect × Fill → Rect)) =
        ∫ data : Rect × Fill, H data.1 ∂joint.prod filler :=
    integral_map measurable_fst.aemeasurable hH_meas.aestronglyMeasurable
  rw [hfstmap] at hprod
  exact hprod.symm

/--
Corollary 5.2 of Mossel, *Gaussian bounds for noise correlation of functions*, rectangular
operator-norm form for `0 ≤ ρ ≤ 1`.

This is the paper's finite-dimensional rectangular Gaussian statement: the left and right
Gaussian vectors may have different dimensions `n` and `m`, and the cross-covariance operator
only needs the norm bound `‖C x‖ ≤ ρ ‖x‖`. The ambient dimension `N ≥ n, m` is an auxiliary
parameter of the proof.
-/
theorem mossel_cor_bor_extended_rectangular_closed_from_coordinate_covariance_values_of_norm_bound
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hn : n ≤ N) (hm : m ≤ N)
    {C : EuclideanFin m →ₗ[ℝ] EuclideanFin n}
    (hC : ∀ x : EuclideanFin m, ‖C x‖ ≤ ρ * ‖x‖)
    (joint : Measure ((Fin n → ℝ) × (Fin m → ℝ))) [IsGaussian joint]
    (hfst : joint.map Prod.fst = gaussianPi n)
    (hsnd : joint.map Prod.snd = gaussianPi m)
    (hLR : ∀ u : EuclideanFin n, ∀ v : EuclideanFin m,
      ProbabilityTheory.covarianceBilinDual joint
          (leftProductDual (F := Fin m → ℝ) (euclideanLinearFormDual u))
          (rightProductDual (E := Fin n → ℝ) (euclideanLinearFormDual v)) =
        inner ℝ u (C v))
    (f : (Fin n → ℝ) → ℝ) (g : (Fin m → ℝ) → ℝ) (μ ν : ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_mean : gaussianMean n f = μ)
    (hg_mean : gaussianMean m g = ν) :
    stabThrMin₂ ρ μ ν ≤
        ∫ xy : (Fin n → ℝ) × (Fin m → ℝ), f xy.1 * g xy.2 ∂joint ∧
      (∫ xy : (Fin n → ℝ) × (Fin m → ℝ), f xy.1 * g xy.2 ∂joint)
        ≤ stabThrMax₂ ρ μ ν := by
  let jointPad : Measure ((Fin N → ℝ) × (Fin N → ℝ)) :=
    rectangularJointSquarePad (n := n) (m := m) (N := N) joint
  let Cpad : EuclideanFin N →ₗ[ℝ] EuclideanFin N :=
    rectangularOperatorSquarePad (n := n) (m := m) (N := N) hm C
  let F : (Fin N → ℝ) → ℝ := fun x => f (initialSegmentTruncate hn x)
  let G : (Fin N → ℝ) → ℝ := fun x => g (initialSegmentTruncate hm x)
  have hCpad : ∀ x : EuclideanFin N, ‖Cpad x‖ ≤ ρ * ‖x‖ := by
    exact rectangularOperatorSquarePad_norm_bound hρ.1 hn hm C hC
  have hmean : jointPad[id] = 0 := by
    exact rectangularJointSquarePad_mean_zero hn hm hfst hsnd
  have hLL : ∀ u v : EuclideanFin N,
      ProbabilityTheory.covarianceBilinDual jointPad
          (leftProductDual (F := Fin N → ℝ) (euclideanLinearFormDual u))
          (leftProductDual (F := Fin N → ℝ) (euclideanLinearFormDual v)) =
        inner ℝ u v := by
    intro u v
    exact rectangularJointSquarePad_covariance_left_left_euclideanLinearFormDual
      (n := n) (m := m) (N := N) hn hfst u v
  have hLRpad : ∀ u v : EuclideanFin N,
      ProbabilityTheory.covarianceBilinDual jointPad
          (leftProductDual (F := Fin N → ℝ) (euclideanLinearFormDual u))
          (rightProductDual (E := Fin N → ℝ) (euclideanLinearFormDual v)) =
        inner ℝ u (Cpad v) := by
    intro u v
    exact rectangularJointSquarePad_covariance_left_right_euclideanLinearFormDual
      (n := n) (m := m) (N := N) hn hm C hLR u v
  have hRLpad : ∀ u v : EuclideanFin N,
      ProbabilityTheory.covarianceBilinDual jointPad
          (rightProductDual (E := Fin N → ℝ) (euclideanLinearFormDual u))
          (leftProductDual (F := Fin N → ℝ) (euclideanLinearFormDual v)) =
        inner ℝ v (Cpad u) := by
    intro u v
    exact rectangularJointSquarePad_covariance_right_left_euclideanLinearFormDual
      (n := n) (m := m) (N := N) hn hm C hLR u v
  have hRR : ∀ u v : EuclideanFin N,
      ProbabilityTheory.covarianceBilinDual jointPad
          (rightProductDual (E := Fin N → ℝ) (euclideanLinearFormDual u))
          (rightProductDual (E := Fin N → ℝ) (euclideanLinearFormDual v)) =
        inner ℝ u v := by
    intro u v
    exact rectangularJointSquarePad_covariance_right_right_euclideanLinearFormDual
      (n := n) (m := m) (N := N) hm hsnd u v
  have hF_meas : Measurable F := hf_meas.comp (measurable_initialSegmentTruncate hn)
  have hG_meas : Measurable G := hg_meas.comp (measurable_initialSegmentTruncate hm)
  have hF_range : ∀ x, 0 ≤ F x ∧ F x ≤ 1 := by
    intro x
    exact hf_range _
  have hG_range : ∀ x, 0 ≤ G x ∧ G x ≤ 1 := by
    intro x
    exact hg_range _
  have hF_mean : gaussianMean N F = μ := by
    rw [gaussianMean_initialSegmentTruncate hn hf_meas, hf_mean]
  have hG_mean : gaussianMean N G = ν := by
    rw [gaussianMean_initialSegmentTruncate hm hg_meas, hg_mean]
  have : IsGaussian jointPad := by
    change IsGaussian (rectangularJointSquarePad (n := n) (m := m) (N := N) joint)
    exact isGaussian_rectangularJointSquarePad joint
  have hsquare :=
    mossel_cor_bor_extended_closed_from_centered_coordinate_covariance_values_of_norm_bound
      (n := N) ρ hρ (C := Cpad) hCpad jointPad hmean hLL hLRpad hRLpad hRR
      F G μ ν hF_meas hG_meas hF_range hG_range hF_mean hG_mean
  have hproduct :=
    rectangularJointSquarePad_integral_initialSegmentTruncate_product
      (n := n) (m := m) (N := N) (joint := joint) hn hm f g hf_meas hg_meas
  change
    stabThrMin₂ ρ μ ν ≤
        ∫ xy : (Fin n → ℝ) × (Fin m → ℝ), f xy.1 * g xy.2 ∂joint ∧
      (∫ xy : (Fin n → ℝ) × (Fin m → ℝ), f xy.1 * g xy.2 ∂joint)
        ≤ stabThrMax₂ ρ μ ν
  rw [← hproduct]
  exact hsquare

end

end Invariance.Mossel
