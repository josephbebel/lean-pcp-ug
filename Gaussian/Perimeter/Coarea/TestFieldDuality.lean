import Gaussian.Perimeter.Basic
import Gaussian.Perimeter.DistributionalDerivative
import Gaussian.Perimeter.SuperlevelSets
import Gaussian.Perimeter.SmoothDuality
import Gaussian.Calculus.Gradient.Continuity
import Gaussian.Perimeter.Coarea.SmoothGrowth
import Gaussian.IBP.Basic
import Gaussian.Calculus.Gradient.Basic
import Gaussian.Perimeter.Coarea.Superlevel
import Gaussian.Perimeter.SmoothStep
import Gaussian.Perimeter.Coarea.StrictStep
import Gaussian.BakryLedoux.ChainRule
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Gaussian integration by parts against test fields

This file proves the Gaussian integration-by-parts identity for a `C¹` function `u` and a
Gaussian test field `F`,

`∫ u · div_γ F dγ = -∫ ⟨∇u, F⟩ dγ` (`integral_mul_gaussianDiv_eq_neg_integral_grad_dot`),

and its duality consequences: `|∫ u · div_γ F dγ| ≤ ∫ ‖∇u‖₂ dγ`, with near-equality attained by
some test field (`exists_gaussianTestField_integral_l2Norm_grad_sub_le_integral_dot`). It also
builds test fields from finite weighted sums of test fields, and proves the superlevel-set
identity `∫_{t∈(0,1]} ∫ 1_{u>t} · div_γ F dγ dt = ∫ u · div_γ F dγ` for `u : ℝⁿ → [0,1]`
(`integral_boundaryFunctional_superlevelSet_eq_integral_mul_gaussianDiv`) with the resulting bound
by `∫ ‖∇u‖₂ dγ`, and the stability of boundary functionals under `L¹(γ)` perturbations of
`div_γ F`.
-/

namespace Gaussian

open scoped BigOperators _root_.MeasureTheory
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

/-- The zero vector field as a Gaussian test field. -/
def zeroGaussianTestField : GaussianTestField n :=
  { field := 0
    contDiff := by
      change ContDiff ℝ 1 (fun _ : Rn(n) => (0 : Rn(n)))
      exact contDiff_const
    hasCompactSupport := by
      change HasCompactSupport (fun _ : Rn(n) => (0 : Rn(n)))
      exact HasCompactSupport.zero
    l2Norm_le_one := by
      intro x
      simp [l2Norm] }

lemma contDiff_testField_component (F : GaussianTestField n) (i : Fin n) :
    ContDiff ℝ 1 (fun x : Rn(n) => (F x) i) := by
  exact (contDiff_pi.1 F.contDiff) i

lemma hasCompactSupport_testField_component (F : GaussianTestField n) (i : Fin n) :
    HasCompactSupport (fun x : Rn(n) => (F x) i) := by
  exact F.hasCompactSupport.comp_left (g := fun y : Fin n → ℝ => y i) rfl

lemma gradient_component_testField_eq_fderiv_apply
    (F : GaussianTestField n) (x : Rn(n)) (i : Fin n) :
    gradient' (fun y : Rn(n) => (F y) i) x i =
      (fderiv ℝ (fun y : Rn(n) => (F y) i) x) (Pi.single i 1) := by
  have hdiff : DifferentiableAt ℝ (fun y : Rn(n) => (F y) i) x :=
    ((contDiff_testField_component (n := n) F i).differentiable
      (by simp : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
  exact Gaussian.gradient'_apply_eq_fderiv_pi_single (n := n) (fun y : Rn(n) => (F y) i) x hdiff i

lemma euclideanDiv_eq_sum_gradient_component_of_contDiff
    (F : Rn(n) → Rn(n)) (hF : ContDiff ℝ 1 F) (x : Rn(n)) :
    euclideanDiv (n := n) F x =
      ∑ i : Fin n, gradient' (fun y : Rn(n) => (F y) i) x i := by
  unfold euclideanDiv
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hdiff : DifferentiableAt ℝ (fun y : Rn(n) => (F y) i) x :=
    ((contDiff_pi.1 hF i).differentiable
      (by simp : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
  have hgrad :
      gradient' (fun y : Rn(n) => (F y) i) x i =
        (fderiv ℝ (fun y : Rn(n) => (F y) i) x) (Pi.single i 1) :=
    Gaussian.gradient'_apply_eq_fderiv_pi_single (n := n) (fun y : Rn(n) => (F y) i) x hdiff i
  have hcomp :
      (fderiv ℝ (fun y : Rn(n) => (F y) i) x) (Pi.single i 1) =
        ((fderiv ℝ F x) (Pi.single i 1)) i := by
    have hdiff : ∀ j : Fin n, DifferentiableAt ℝ (fun y : Rn(n) => (F y) j) x := by
      intro j
      exact ((contDiff_pi.1 hF j).differentiable
        (by simp : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
    have hfderiv_pi :
        fderiv ℝ F x =
          ContinuousLinearMap.pi fun j => fderiv ℝ (fun y : Rn(n) => (F y) j) x := by
      simpa using (fderiv_pi (𝕜 := ℝ) (φ := fun j => fun y : Rn(n) => (F y) j) hdiff)
    simp [hfderiv_pi, ContinuousLinearMap.pi_apply]
  simp [hgrad, hcomp]

lemma euclideanDiv_eq_sum_gradient_component
    (F : GaussianTestField n) (x : Rn(n)) :
    euclideanDiv (n := n) (F : Rn(n) → Rn(n)) x =
      ∑ i : Fin n, gradient' (fun y : Rn(n) => (F y) i) x i := by
  simpa using
    euclideanDiv_eq_sum_gradient_component_of_contDiff
      (n := n) (F := (F : Rn(n) → Rn(n))) F.contDiff x

lemma gradient_mul_testField_component
    (u : Rn(n) → ℝ) (hu_smooth : ContDiff ℝ 1 u)
    (F : GaussianTestField n) (x : Rn(n)) (i : Fin n) :
    gradient' (fun y : Rn(n) => u y * (F y) i) x i =
      gradient' u x i * (F x) i + u x * gradient' (fun y : Rn(n) => (F y) i) x i := by
  have hu_diff : DifferentiableAt ℝ u x :=
    (hu_smooth.differentiable (by simp : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
  have hFi_diff : DifferentiableAt ℝ (fun y : Rn(n) => (F y) i) x :=
    ((contDiff_testField_component (n := n) F i).differentiable
      (by simp : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
  have hmul :
      fderiv ℝ (fun y : Rn(n) => u y * (F y) i) x =
        u x • (fderiv ℝ (fun y : Rn(n) => (F y) i) x) +
          (F x i) • (fderiv ℝ u x) := by
    change
      fderiv ℝ (u * fun y : Rn(n) => (F y) i) x =
        u x • (fderiv ℝ (fun y : Rn(n) => (F y) i) x) +
          (F x i) • (fderiv ℝ u x)
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (fderiv_mul hu_diff hFi_diff)
  have happly :=
    congrArg (fun L : Rn(n) →L[ℝ] ℝ => L (Pi.single i 1)) hmul
  have hgrad_u :
      gradient' u x i = (fderiv ℝ u x) (Pi.single i 1) :=
    Gaussian.gradient'_apply_eq_fderiv_pi_single (n := n) u x hu_diff i
  have hgrad_Fi :
      gradient' (fun y : Rn(n) => (F y) i) x i =
        (fderiv ℝ (fun y : Rn(n) => (F y) i) x) (Pi.single i 1) :=
    Gaussian.gradient'_apply_eq_fderiv_pi_single (n := n) (fun y : Rn(n) => (F y) i) x hFi_diff i
  calc
    gradient' (fun y : Rn(n) => u y * (F y) i) x i
        = (fderiv ℝ (fun y : Rn(n) => u y * (F y) i) x) (Pi.single i 1) := by
            exact Gaussian.gradient'_apply_eq_fderiv_pi_single (n := n)
              (fun y : Rn(n) => u y * (F y) i) x (hu_diff.mul hFi_diff) i
    _ = u x * ((fderiv ℝ (fun y : Rn(n) => (F y) i) x) (Pi.single i 1)) +
          (F x i) * ((fderiv ℝ u x) (Pi.single i 1)) := by
            simpa [add_apply, smul_apply, smul_eq_mul]
              using happly
    _ = gradient' u x i * (F x) i + u x * gradient' (fun y : Rn(n) => (F y) i) x i := by
          ring_nf
          simp [hgrad_u, hgrad_Fi]

lemma gaussianIBP_mul_testField_component
    (u : Rn(n) → ℝ) (hu_smooth : ContDiff ℝ 1 u)
    (F : GaussianTestField n) (i : Fin n) :
    ∫ x : Rn(n), x i * (u x * (F x) i) ∂(gaussianPi n) =
      ∫ x : Rn(n), gradient' (fun y : Rn(n) => u y * (F y) i) x i ∂(gaussianPi n) := by
  let g : Rn(n) → ℝ := fun x => u x * (F x) i
  have hFi_c1 : ContDiff ℝ 1 (fun x : Rn(n) => (F x) i) :=
    contDiff_testField_component (n := n) F i
  have hg_c1 : ContDiff ℝ 1 g := hu_smooth.mul hFi_c1
  have hg_diff : Differentiable ℝ g :=
    hg_c1.differentiable (by simp : (1 : WithTop ℕ∞) ≠ 0)
  have hFi_cs : HasCompactSupport (fun x : Rn(n) => (F x) i) :=
    hasCompactSupport_testField_component (n := n) F i
  have hg_cs : HasCompactSupport g := by
    change HasCompactSupport (u * fun x : Rn(n) => (F x) i)
    exact HasCompactSupport.mul_left (f := u) hFi_cs
  have hg_growth :
      ∃ C : ℝ, ∀ z, ‖g z‖ ≤ C * (1 + ‖z‖ ^ 2) :=
    Gaussian.BV.polyGrowth_of_hasCompactSupport_continuous (n := n)
      g hg_cs hg_c1.continuous
  have hg_grad_growth :
      ∃ C : ℝ, ∀ z, ‖fderiv ℝ g z‖ ≤ C * (1 + ‖z‖ ^ 2) :=
    Gaussian.BV.polyGrowth_of_hasCompactSupport_contDiff_fderiv (n := n)
      g hg_cs hg_c1
  change
    ∫ x : Rn(n), x i * g x ∂(MeasureTheory.Measure.pi fun _ : Fin n =>
        ProbabilityTheory.gaussianReal 0 1) =
      ∫ x : Rn(n), gradient' g x i ∂(MeasureTheory.Measure.pi fun _ : Fin n =>
        ProbabilityTheory.gaussianReal 0 1)
  exact gaussianIBP (n := n) (g := g) (i := i) hg_diff hg_growth hg_grad_growth

lemma integrable_u_mul_grad_testField_component
    (u : Rn(n) → ℝ) (hu_smooth : ContDiff ℝ 1 u)
    (F : GaussianTestField n) (i : Fin n) :
    MeasureTheory.Integrable
      (fun x : Rn(n) => u x * gradient' (fun y : Rn(n) => (F y) i) x i)
      (gaussianPi n) := by
  have hFi_c1 : ContDiff ℝ 1 (fun x : Rn(n) => (F x) i) :=
    contDiff_testField_component (n := n) F i
  have hFi_cs : HasCompactSupport (fun x : Rn(n) => (F x) i) :=
    hasCompactSupport_testField_component (n := n) F i
  have hgradFi_cs :
      HasCompactSupport (fun x : Rn(n) => gradient' (fun y : Rn(n) => (F y) i) x i) :=
    hasCompactSupport_gradient_component (n := n) (fun x : Rn(n) => (F x) i) hFi_c1 hFi_cs i
  have hcont :
      Continuous (fun x : Rn(n) => u x * gradient' (fun y : Rn(n) => (F y) i) x i) := by
    exact hu_smooth.continuous.mul
      (continuous_gradient_component_of_contDiff_one (n := n)
        (fun y : Rn(n) => (F y) i) hFi_c1 i)
  have hcs :
      HasCompactSupport (fun x : Rn(n) => u x * gradient' (fun y : Rn(n) => (F y) i) x i) := by
    change HasCompactSupport (u * fun x : Rn(n) =>
      gradient' (fun y : Rn(n) => (F y) i) x i)
    exact HasCompactSupport.mul_left (f := u) hgradFi_cs
  exact hcont.integrable_of_hasCompactSupport (μ := gaussianPi n) hcs

lemma integrable_grad_u_mul_testField_component
    (u : Rn(n) → ℝ) (hu_smooth : ContDiff ℝ 1 u)
    (F : GaussianTestField n) (i : Fin n) :
    MeasureTheory.Integrable
      (fun x : Rn(n) => gradient' u x i * (F x) i)
      (gaussianPi n) := by
  have hFi_cs : HasCompactSupport (fun x : Rn(n) => (F x) i) :=
    hasCompactSupport_testField_component (n := n) F i
  have hcont :
      Continuous (fun x : Rn(n) => gradient' u x i * (F x) i) := by
    exact
      (continuous_gradient_component_of_contDiff_one (n := n) u hu_smooth i).mul
        ((continuous_apply i).comp F.contDiff.continuous)
  have hcs :
      HasCompactSupport (fun x : Rn(n) => gradient' u x i * (F x) i) := by
    change HasCompactSupport ((fun x : Rn(n) => gradient' u x i) *
      fun x : Rn(n) => (F x) i)
    exact HasCompactSupport.mul_left (f := fun x : Rn(n) => gradient' u x i) hFi_cs
  exact hcont.integrable_of_hasCompactSupport (μ := gaussianPi n) hcs

lemma integrable_x_mul_u_mul_testField_component
    (u : Rn(n) → ℝ) (hu_smooth : ContDiff ℝ 1 u)
    (F : GaussianTestField n) (i : Fin n) :
    MeasureTheory.Integrable
      (fun x : Rn(n) => x i * (u x * (F x) i))
      (gaussianPi n) := by
  let g : Rn(n) → ℝ := fun x => u x * (F x) i
  have hFi_c1 : ContDiff ℝ 1 (fun x : Rn(n) => (F x) i) :=
    contDiff_testField_component (n := n) F i
  have hg_cont : Continuous g := (hu_smooth.mul hFi_c1).continuous
  have hFi_cs : HasCompactSupport (fun x : Rn(n) => (F x) i) :=
    hasCompactSupport_testField_component (n := n) F i
  have hg_cs : HasCompactSupport g := by
    change HasCompactSupport (u * fun x : Rn(n) => (F x) i)
    exact HasCompactSupport.mul_left (f := u) hFi_cs
  have hcont : Continuous (fun x : Rn(n) => x i * g x) := (continuous_apply i).mul hg_cont
  have hcs : HasCompactSupport (fun x : Rn(n) => x i * g x) := by
    exact HasCompactSupport.mul_left (f := fun x : Rn(n) => x i) hg_cs
  simpa [g] using hcont.integrable_of_hasCompactSupport (μ := gaussianPi n) hcs

/--
`C¹` regularity of a finite weighted sum of Gaussian test fields.
-/
lemma contDiff_finsetSum_smul_const_testField
    {ι : Type*} [DecidableEq ι]
    (t : Finset ι) (w : ι → ℝ) (F : ι → GaussianTestField n) :
    ContDiff ℝ 1 (fun x : Rn(n) => ∑ i ∈ t, (w i) • (F i x)) := by
  classical
  refine Finset.induction_on t ?_ ?_
  · change ContDiff ℝ 1 (fun _ : Rn(n) => (0 : Rn(n)))
    exact contDiff_const
  · intro i t hi ht
    have hterm : ContDiff ℝ 1 (fun x : Rn(n) => (w i) • (F i x)) := by
      change ContDiff ℝ 1 ((fun _ : Rn(n) => (w i : ℝ)) • (F i).field)
      exact
        ((contDiff_const : ContDiff ℝ 1 (fun _ : Rn(n) => (w i : ℝ))).smul (F i).contDiff)
    simpa [Finset.sum_insert hi, add_comm, add_left_comm, add_assoc] using hterm.add ht

/--
Compact support of a finite weighted sum of Gaussian test fields.
-/
lemma hasCompactSupport_finsetSum_smul_const_testField
    {ι : Type*} [DecidableEq ι]
    (t : Finset ι) (w : ι → ℝ) (F : ι → GaussianTestField n) :
    HasCompactSupport (fun x : Rn(n) => ∑ i ∈ t, (w i) • (F i x)) := by
  classical
  refine Finset.induction_on t ?_ ?_
  · change HasCompactSupport (fun _ : Rn(n) => (0 : Rn(n)))
    exact HasCompactSupport.zero
  · intro i t hi ht
    have hterm : HasCompactSupport (fun x : Rn(n) => (w i) • (F i x)) := by
      change HasCompactSupport ((fun _ : Rn(n) => (w i : ℝ)) • (F i).field)
      exact (F i).hasCompactSupport.smul_left (f := fun _ : Rn(n) => w i)
    convert hterm.add ht using 1
    funext x
    simp [Finset.sum_insert hi, Pi.add_apply]

/--
A finite combination `∑ wᵢ Fᵢ` of Gaussian test fields with constant weights `wᵢ ≥ 0`,
`∑ wᵢ ≤ 1`, is again a Gaussian test field.
-/
lemma exists_gaussianTestField_finsetSum_smul_const_of_nonneg_sum_le_one
    {ι : Type*} [DecidableEq ι]
    (t : Finset ι) (w : ι → ℝ) (F : ι → GaussianTestField n)
    (hw_nonneg : ∀ i ∈ t, 0 ≤ w i)
    (hw_sum_le : ∑ i ∈ t, w i ≤ 1) :
    ∃ G : GaussianTestField n,
      (∀ x : Rn(n), G x = ∑ i ∈ t, (w i) • (F i x)) := by
  classical
  let field : Rn(n) → Rn(n) := fun x => ∑ i ∈ t, (w i) • (F i x)
  have hdiff : ContDiff ℝ 1 field := by
    simpa [field] using contDiff_finsetSum_smul_const_testField (n := n) t w F
  have hcomp : HasCompactSupport field := by
    simpa [field] using hasCompactSupport_finsetSum_smul_const_testField (n := n) t w F
  have hbound : ∀ x : Rn(n), l2Norm (n := n) (field x) ≤ 1 := by
    intro x
    have hsum :
        l2Norm (n := n) (field x) ≤
          ∑ i ∈ t, |w i| * l2Norm (n := n) (F i x) := by
      simpa [field] using
        (Gaussian.BV.l2Norm_finsetSum_smul_le (n := n) t w (fun i => F i x))
    have hterm_le :
        ∀ i ∈ t, |w i| * l2Norm (n := n) (F i x) ≤ w i := by
      intro i hi
      have hwi_nonneg : 0 ≤ w i := hw_nonneg i hi
      have hFi_le : l2Norm (n := n) (F i x) ≤ 1 := (F i).l2Norm_le_one x
      calc
        |w i| * l2Norm (n := n) (F i x)
            = w i * l2Norm (n := n) (F i x) := by simp [abs_of_nonneg hwi_nonneg]
        _ ≤ w i * 1 := by gcongr
        _ = w i := by ring
    have hsum_le :
        (∑ i ∈ t, |w i| * l2Norm (n := n) (F i x)) ≤ ∑ i ∈ t, w i := by
      exact Finset.sum_le_sum (fun i hi => hterm_le i hi)
    exact (le_trans hsum hsum_le).trans hw_sum_le
  refine ⟨⟨field, hdiff, hcomp, hbound⟩, ?_⟩
  intro x
  rfl

/--
`C¹` regularity of a finite weighted sum of Gaussian test fields with `x`-dependent scalar weights.
-/
lemma contDiff_finsetSum_smul_testField
    {ι : Type*} [DecidableEq ι]
    (t : Finset ι) (w : ι → Rn(n) → ℝ) (F : ι → GaussianTestField n)
    (hw_smooth : ∀ i, ContDiff ℝ 1 (w i)) :
    ContDiff ℝ 1 (fun x : Rn(n) => ∑ i ∈ t, (w i x) • (F i x)) := by
  classical
  refine Finset.induction_on t ?_ ?_
  · change ContDiff ℝ 1 (fun _ : Rn(n) => (0 : Rn(n)))
    exact contDiff_const
  · intro i t hi ht
    have hterm : ContDiff ℝ 1 (fun x : Rn(n) => (w i x) • (F i x)) := by
      exact (hw_smooth i).smul (F i).contDiff
    simpa [Finset.sum_insert hi, add_comm, add_left_comm, add_assoc] using hterm.add ht

/--
Compact support of a finite weighted sum of Gaussian test fields with `x`-dependent scalar weights.
-/
lemma hasCompactSupport_finsetSum_smul_testField
    {ι : Type*} [DecidableEq ι]
    (t : Finset ι) (w : ι → Rn(n) → ℝ) (F : ι → GaussianTestField n) :
    HasCompactSupport (fun x : Rn(n) => ∑ i ∈ t, (w i x) • (F i x)) := by
  classical
  refine Finset.induction_on t ?_ ?_
  · change HasCompactSupport (fun _ : Rn(n) => (0 : Rn(n)))
    exact HasCompactSupport.zero
  · intro i t hi ht
    have hterm : HasCompactSupport (fun x : Rn(n) => (w i x) • (F i x)) := by
      change HasCompactSupport ((w i) • (F i).field)
      exact (F i).hasCompactSupport.smul_left (f := w i)
    convert hterm.add ht using 1
    funext x
    simp [Finset.sum_insert hi, Pi.add_apply]

/--
A finite combination `∑ wᵢ(x) Fᵢ(x)` of Gaussian test fields with `C¹` weights satisfying
`∑ |wᵢ(x)| ≤ 1` for every `x` is again a Gaussian test field.
-/
lemma exists_gaussianTestField_finsetSum_smul_of_abs_sum_le_one
    {ι : Type*} [DecidableEq ι]
    (t : Finset ι) (w : ι → Rn(n) → ℝ) (F : ι → GaussianTestField n)
    (hw_smooth : ∀ i, ContDiff ℝ 1 (w i))
    (hw_abs_sum_le_one : ∀ x : Rn(n), (∑ i ∈ t, |w i x|) ≤ 1) :
    ∃ G : GaussianTestField n,
      (∀ x : Rn(n), G x = ∑ i ∈ t, (w i x) • (F i x)) := by
  classical
  let field : Rn(n) → Rn(n) := fun x => ∑ i ∈ t, (w i x) • (F i x)
  have hdiff : ContDiff ℝ 1 field := by
    simpa [field] using
      contDiff_finsetSum_smul_testField (n := n) t w F hw_smooth
  have hcomp : HasCompactSupport field := by
    simpa [field] using
      hasCompactSupport_finsetSum_smul_testField (n := n) t w F
  have hbound : ∀ x : Rn(n), l2Norm (n := n) (field x) ≤ 1 := by
    intro x
    have hsum :
        l2Norm (n := n) (field x) ≤
          ∑ i ∈ t, |w i x| * l2Norm (n := n) (F i x) := by
      simpa [field] using
        (Gaussian.BV.l2Norm_finsetSum_smul_le (n := n) t (fun i => w i x) (fun i => F i x))
    have hterm_le :
        ∀ i ∈ t, |w i x| * l2Norm (n := n) (F i x) ≤ |w i x| := by
      intro i hi
      have hFi_le : l2Norm (n := n) (F i x) ≤ 1 := (F i).l2Norm_le_one x
      calc
        |w i x| * l2Norm (n := n) (F i x)
            ≤ |w i x| * 1 := by gcongr
        _ = |w i x| := by ring
    have hsum_le :
        (∑ i ∈ t, |w i x| * l2Norm (n := n) (F i x)) ≤ ∑ i ∈ t, |w i x| := by
      exact Finset.sum_le_sum (fun i hi => hterm_le i hi)
    exact (le_trans hsum hsum_le).trans (hw_abs_sum_le_one x)
  refine ⟨⟨field, hdiff, hcomp, hbound⟩, ?_⟩
  intro x
  rfl

/--
Product rule for the Gaussian divergence: for `C¹` `w`,
`div_γ (w F)(x) = w(x) div_γ F(x) + ⟨∇w(x), F(x)⟩`.
-/
lemma gaussianDiv_smul_testField
    (w : Rn(n) → ℝ) (hw_smooth : ContDiff ℝ 1 w)
    (F : GaussianTestField n) (x : Rn(n)) :
    gaussianDiv (n := n) (fun y : Rn(n) => (w y) • (F y)) x =
      w x * gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x +
        ∑ i : Fin n, gradient' w x i * (F x) i := by
  have hterm :
      ∀ i : Fin n,
        gradient' (fun y : Rn(n) => ((w y) • (F y)) i) x i =
          gradient' w x i * (F x) i + w x * gradient' (fun y : Rn(n) => (F y) i) x i := by
    intro i
    have hw_diff : DifferentiableAt ℝ w x := hw_smooth.differentiable_one.differentiableAt
    have hFi_c1 : ContDiff ℝ 1 (fun y : Rn(n) => (F y) i) :=
      contDiff_testField_component (n := n) F i
    have hFi_diff : DifferentiableAt ℝ (fun y : Rn(n) => (F y) i) x :=
      hFi_c1.differentiable_one.differentiableAt
    change gradient' (w * fun y : Rn(n) => (F y) i) x i =
      gradient' w x i * (F x) i + w x * gradient' (fun y : Rn(n) => (F y) i) x i
    exact gradient'_mul (f := w) (g := fun y : Rn(n) => (F y) i)
      (x := x) hw_diff hFi_diff i
  have heucl :
      euclideanDiv (n := n) (fun y : Rn(n) => (w y) • (F y)) x =
        w x * euclideanDiv (n := n) (F : Rn(n) → Rn(n)) x +
          ∑ i : Fin n, gradient' w x i * (F x) i := by
    have hsmul_cont : ContDiff ℝ 1 (fun y : Rn(n) => (w y) • (F y)) := by
      exact hw_smooth.smul F.contDiff
    have hsum_smul :
        euclideanDiv (n := n) (fun y : Rn(n) => (w y) • (F y)) x =
          ∑ i : Fin n, gradient' (fun y : Rn(n) => ((w y) • (F y)) i) x i := by
      simpa using
        euclideanDiv_eq_sum_gradient_component_of_contDiff
          (n := n) (F := fun y : Rn(n) => (w y) • (F y)) hsmul_cont x
    have hsum_F :
        euclideanDiv (n := n) (F : Rn(n) → Rn(n)) x =
          ∑ i : Fin n, gradient' (fun y : Rn(n) => (F y) i) x i := by
      simpa using euclideanDiv_eq_sum_gradient_component (n := n) F x
    calc
      euclideanDiv (n := n) (fun y : Rn(n) => (w y) • (F y)) x
          = ∑ i : Fin n, gradient' (fun y : Rn(n) => ((w y) • (F y)) i) x i := hsum_smul
      _ = ∑ i : Fin n,
              (gradient' w x i * (F x) i + w x * gradient' (fun y : Rn(n) => (F y) i) x i) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              exact hterm i
      _ = (∑ i : Fin n, gradient' w x i * (F x) i) +
            ∑ i : Fin n, w x * gradient' (fun y : Rn(n) => (F y) i) x i := by
              simp [Finset.sum_add_distrib]
      _ = (∑ i : Fin n, gradient' w x i * (F x) i) +
            w x * (∑ i : Fin n, gradient' (fun y : Rn(n) => (F y) i) x i) := by
              simp [Finset.mul_sum]
      _ = (∑ i : Fin n, gradient' w x i * (F x) i) +
            w x * euclideanDiv (n := n) (F : Rn(n) → Rn(n)) x := by
              simp [hsum_F]
      _ = w x * euclideanDiv (n := n) (F : Rn(n) → Rn(n)) x +
            ∑ i : Fin n, gradient' w x i * (F x) i := by
              ring
  unfold gaussianDiv
  calc
    euclideanDiv (n := n) (fun y : Rn(n) => (w y) • (F y)) x -
        ∑ i : Fin n, x i * ((w x) • (F x)) i
        = (w x * euclideanDiv (n := n) (F : Rn(n) → Rn(n)) x +
            ∑ i : Fin n, gradient' w x i * (F x) i) -
          ∑ i : Fin n, x i * (w x * (F x) i) := by
            simp [heucl, Pi.smul_apply, smul_eq_mul]
    _ = (w x * euclideanDiv (n := n) (F : Rn(n) → Rn(n)) x +
            ∑ i : Fin n, gradient' w x i * (F x) i) -
          w x * ∑ i : Fin n, x i * (F x) i := by
            simp [Finset.mul_sum, mul_left_comm]
    _ = w x * (euclideanDiv (n := n) (F : Rn(n) → Rn(n)) x - ∑ i : Fin n, x i * (F x) i) +
          ∑ i : Fin n, gradient' w x i * (F x) i := by ring
    _ = w x * gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x +
          ∑ i : Fin n, gradient' w x i * (F x) i := by
            simp [gaussianDiv]

/--
For nonnegative weights, `|∑ wᵢ aᵢ| ≤ (∑ wᵢ) · maxᵢ |aᵢ|`.
-/
lemma abs_finsetSum_mul_le_sup_abs_mul_sum
    {ι : Type*} [DecidableEq ι]
    (t : Finset ι) (ht : t.Nonempty)
    (w a : ι → ℝ)
    (hw_nonneg : ∀ i ∈ t, 0 ≤ w i) :
    |∑ i ∈ t, w i * a i| ≤
      (∑ i ∈ t, w i) * (t.sup' ht (fun i => |a i|)) := by
  have habs :
      |∑ i ∈ t, w i * a i| ≤ ∑ i ∈ t, |w i * a i| := by
    simpa using (Finset.abs_sum_le_sum_abs (s := t) (f := fun i => w i * a i))
  have hrewrite :
      (∑ i ∈ t, |w i * a i|) = ∑ i ∈ t, w i * |a i| := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hwi : 0 ≤ w i := hw_nonneg i hi
    simp [abs_mul, abs_of_nonneg hwi]
  have hterm :
      ∀ i ∈ t, w i * |a i| ≤ w i * (t.sup' ht (fun j => |a j|)) := by
    intro i hi
    have hwi : 0 ≤ w i := hw_nonneg i hi
    have hai : |a i| ≤ t.sup' ht (fun j => |a j|) :=
      Finset.le_sup' (f := fun j => |a j|) hi
    exact mul_le_mul_of_nonneg_left hai hwi
  have hsum :
      (∑ i ∈ t, w i * |a i|) ≤
        ∑ i ∈ t, w i * (t.sup' ht (fun j => |a j|)) := by
    exact Finset.sum_le_sum (fun i hi => hterm i hi)
  have hfactor :
      (∑ i ∈ t, w i * (t.sup' ht (fun j => |a j|))) =
        (∑ i ∈ t, w i) * (t.sup' ht (fun j => |a j|)) := by
    rw [← Finset.sum_mul]
  calc
    |∑ i ∈ t, w i * a i|
        ≤ ∑ i ∈ t, |w i * a i| := habs
    _ = ∑ i ∈ t, w i * |a i| := hrewrite
    _ ≤ ∑ i ∈ t, w i * (t.sup' ht (fun j => |a j|)) := hsum
    _ = (∑ i ∈ t, w i) * (t.sup' ht (fun j => |a j|)) := hfactor

/--
If `A ≤ |∑ wᵢ aᵢ|` with `wᵢ ≥ 0` and `∑ wᵢ ≤ 1`, then `A ≤ |aᵢ|` for some `i`.
-/
lemma exists_mem_abs_ge_of_le_abs_finsetSum_mul_of_nonneg_sum_le_one
    {ι : Type*} [DecidableEq ι]
    (t : Finset ι) (ht : t.Nonempty)
    (w a : ι → ℝ)
    (hw_nonneg : ∀ i ∈ t, 0 ≤ w i)
    (hw_sum_le_one : ∑ i ∈ t, w i ≤ 1)
    {A : ℝ}
    (hA : A ≤ |∑ i ∈ t, w i * a i|) :
    ∃ i ∈ t, A ≤ |a i| := by
  let M : ℝ := t.sup' ht (fun i => |a i|)
  have hM_nonneg : 0 ≤ M := by
    rcases t.exists_mem_eq_sup' ht (fun i => |a i|) with ⟨i, hi, hM⟩
    dsimp [M]
    rw [hM]
    exact abs_nonneg (a i)
  have hsum_nonneg : 0 ≤ ∑ i ∈ t, w i := by
    exact Finset.sum_nonneg (fun i hi => hw_nonneg i hi)
  have hA_le_Msum :
      A ≤ (∑ i ∈ t, w i) * M := by
    have hbound :
        |∑ i ∈ t, w i * a i| ≤ (∑ i ∈ t, w i) * M := by
      simpa [M] using
        abs_finsetSum_mul_le_sup_abs_mul_sum (t := t) ht w a hw_nonneg
    exact le_trans hA hbound
  have hMsum_le_M : (∑ i ∈ t, w i) * M ≤ M := by
    calc
      (∑ i ∈ t, w i) * M ≤ 1 * M := by
        gcongr
      _ = M := by ring
  have hA_le_M : A ≤ M := le_trans hA_le_Msum hMsum_le_M
  rcases t.exists_mem_eq_sup' ht (fun i => |a i|) with ⟨i, hi, hMi⟩
  refine ⟨i, hi, ?_⟩
  simpa [M, hMi] using hA_le_M

/-- Gaussian integration by parts against a test field: for `C¹` `u`,
`∫ u · div_γ F dγ = -∫ ⟨∇u, F⟩ dγ`. -/
lemma integral_mul_gaussianDiv_eq_neg_integral_grad_dot
    (u : Rn(n) → ℝ) (hu_smooth : ContDiff ℝ 1 u)
    (F : GaussianTestField n) :
    (∫ x : Rn(n), u x * gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x ∂(gaussianPi n)) =
      -∫ x : Rn(n), (∑ i : Fin n, gradient' u x i * (F x) i) ∂(gaussianPi n) := by
  have hA :
      ∀ i : Fin n,
        (∫ x : Rn(n), u x * gradient' (fun y : Rn(n) => (F y) i) x i ∂(gaussianPi n)) =
          (∫ x : Rn(n), x i * (u x * (F x) i) ∂(gaussianPi n)) -
            (∫ x : Rn(n), gradient' u x i * (F x) i ∂(gaussianPi n)) := by
    intro i
    have hIBP := gaussianIBP_mul_testField_component (n := n) (u := u) hu_smooth F i
    have hgradmul_ae :
        (fun x : Rn(n) => gradient' (fun y : Rn(n) => u y * (F y) i) x i) =ᵐ[gaussianPi n]
          (fun x : Rn(n) =>
            gradient' u x i * (F x) i + u x * gradient' (fun y : Rn(n) => (F y) i) x i) := by
      filter_upwards with x
      simpa using gradient_mul_testField_component (n := n) (u := u) hu_smooth F x i
    have hgradmul :
        (∫ x : Rn(n), gradient' (fun y : Rn(n) => u y * (F y) i) x i ∂(gaussianPi n)) =
          (∫ x : Rn(n), gradient' u x i * (F x) i + u x * gradient' (fun y : Rn(n) => (F y) i) x i
            ∂(gaussianPi n)) :=
      MeasureTheory.integral_congr_ae hgradmul_ae
    have hIuF : MeasureTheory.Integrable
        (fun x : Rn(n) => u x * gradient' (fun y : Rn(n) => (F y) i) x i)
        (gaussianPi n) :=
      integrable_u_mul_grad_testField_component (n := n) (u := u) hu_smooth F i
    have hIgradF : MeasureTheory.Integrable
        (fun x : Rn(n) => gradient' u x i * (F x) i)
        (gaussianPi n) :=
      integrable_grad_u_mul_testField_component (n := n) (u := u) hu_smooth F i
    have hadd :
        (∫ x : Rn(n), gradient' u x i * (F x) i + u x * gradient' (fun y : Rn(n) => (F y) i) x i
            ∂(gaussianPi n)) =
          (∫ x : Rn(n), gradient' u x i * (F x) i ∂(gaussianPi n)) +
            (∫ x : Rn(n), u x * gradient' (fun y : Rn(n) => (F y) i) x i ∂(gaussianPi n)) := by
      exact MeasureTheory.integral_add (μ := gaussianPi n) hIgradF hIuF
    linarith [hIBP, hgradmul, hadd]
  have hIeucTerm :
      ∀ i : Fin n,
        MeasureTheory.Integrable
          (fun x : Rn(n) => u x * gradient' (fun y : Rn(n) => (F y) i) x i)
          (gaussianPi n) := by
    intro i
    exact integrable_u_mul_grad_testField_component (n := n) (u := u) hu_smooth F i
  have hIxTerm :
      ∀ i : Fin n,
        MeasureTheory.Integrable
          (fun x : Rn(n) => x i * (u x * (F x) i))
          (gaussianPi n) := by
    intro i
    exact integrable_x_mul_u_mul_testField_component (n := n) (u := u) hu_smooth F i
  have hIgradTerm :
      ∀ i : Fin n,
        MeasureTheory.Integrable
          (fun x : Rn(n) => gradient' u x i * (F x) i)
          (gaussianPi n) := by
    intro i
    exact integrable_grad_u_mul_testField_component (n := n) (u := u) hu_smooth F i
  have h_euc :
      (∫ x : Rn(n), u x * euclideanDiv (n := n) (F : Rn(n) → Rn(n)) x ∂(gaussianPi n)) =
        ∑ i : Fin n, ∫ x : Rn(n), u x * gradient' (fun y : Rn(n) => (F y) i) x i ∂(gaussianPi n) := by
    have hpoint :
          (fun x : Rn(n) => u x * euclideanDiv (n := n) (F : Rn(n) → Rn(n)) x) =
          (fun x : Rn(n) => ∑ i : Fin n, u x * gradient' (fun y : Rn(n) => (F y) i) x i) := by
      funext x
      simp [euclideanDiv_eq_sum_gradient_component (n := n) F x, Finset.mul_sum]
    calc
      (∫ x : Rn(n), u x * euclideanDiv (n := n) (F : Rn(n) → Rn(n)) x ∂(gaussianPi n))
          = ∫ x : Rn(n), (∑ i : Fin n, u x * gradient' (fun y : Rn(n) => (F y) i) x i) ∂(gaussianPi n) := by
              simp [hpoint]
      _ = ∑ i : Fin n, ∫ x : Rn(n), u x * gradient' (fun y : Rn(n) => (F y) i) x i ∂(gaussianPi n) := by
            simpa using
              (MeasureTheory.integral_finsetSum (μ := gaussianPi n)
                (s := (Finset.univ : Finset (Fin n)))
                (f := fun i x => u x * gradient' (fun y : Rn(n) => (F y) i) x i)
                (hf := by
                  intro i hi
                  exact hIeucTerm i))
  have h_x :
      (∫ x : Rn(n), u x * (∑ i : Fin n, x i * (F x) i) ∂(gaussianPi n)) =
        ∑ i : Fin n, ∫ x : Rn(n), x i * (u x * (F x) i) ∂(gaussianPi n) := by
    calc
      (∫ x : Rn(n), u x * (∑ i : Fin n, x i * (F x) i) ∂(gaussianPi n))
          = ∫ x : Rn(n), (∑ i : Fin n, x i * (u x * (F x) i)) ∂(gaussianPi n) := by
              refine MeasureTheory.integral_congr_ae ?_
              filter_upwards with x
              simp [Finset.mul_sum, mul_left_comm]
      _ = ∑ i : Fin n, ∫ x : Rn(n), x i * (u x * (F x) i) ∂(gaussianPi n) := by
            simpa using
              (MeasureTheory.integral_finsetSum (μ := gaussianPi n)
                (s := (Finset.univ : Finset (Fin n)))
                (f := fun i x => x i * (u x * (F x) i))
                (hf := by
                  intro i hi
                  exact hIxTerm i))
  have h_grad :
      (∫ x : Rn(n), (∑ i : Fin n, gradient' u x i * (F x) i) ∂(gaussianPi n)) =
        ∑ i : Fin n, ∫ x : Rn(n), gradient' u x i * (F x) i ∂(gaussianPi n) := by
    simpa using
      (MeasureTheory.integral_finsetSum (μ := gaussianPi n)
        (s := (Finset.univ : Finset (Fin n)))
        (f := fun i x => gradient' u x i * (F x) i)
        (hf := by
          intro i hi
          exact hIgradTerm i))
  have hsumAC :
      (∑ i : Fin n, ∫ x : Rn(n), u x * gradient' (fun y : Rn(n) => (F y) i) x i ∂(gaussianPi n)) =
        (∑ i : Fin n, ∫ x : Rn(n), x i * (u x * (F x) i) ∂(gaussianPi n)) -
          (∑ i : Fin n, ∫ x : Rn(n), gradient' u x i * (F x) i ∂(gaussianPi n)) := by
    have hsum :
        (∑ i : Fin n, ∫ x : Rn(n), u x * gradient' (fun y : Rn(n) => (F y) i) x i ∂(gaussianPi n)) =
          ∑ i : Fin n,
            ((∫ x : Rn(n), x i * (u x * (F x) i) ∂(gaussianPi n)) -
              (∫ x : Rn(n), gradient' u x i * (F x) i ∂(gaussianPi n))) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      exact hA i
    simpa [Finset.sum_sub_distrib] using hsum
  have hsub_int :
      (∫ x : Rn(n), u x * gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x ∂(gaussianPi n)) =
        (∫ x : Rn(n), u x * euclideanDiv (n := n) (F : Rn(n) → Rn(n)) x ∂(gaussianPi n)) -
          (∫ x : Rn(n), u x * (∑ i : Fin n, x i * (F x) i) ∂(gaussianPi n)) := by
    have hI_euc :
        MeasureTheory.Integrable
          (fun x : Rn(n) => u x * euclideanDiv (n := n) (F : Rn(n) → Rn(n)) x)
          (gaussianPi n) := by
      have hEq :
          (fun x : Rn(n) => u x * euclideanDiv (n := n) (F : Rn(n) → Rn(n)) x) =
            (fun x : Rn(n) => ∑ i : Fin n, u x * gradient' (fun y : Rn(n) => (F y) i) x i) := by
        funext x
        simp [euclideanDiv_eq_sum_gradient_component (n := n) F x, Finset.mul_sum]
      have hIntSum :
          MeasureTheory.Integrable
            (fun x : Rn(n) => ∑ i : Fin n, u x * gradient' (fun y : Rn(n) => (F y) i) x i)
            (gaussianPi n) := by
        exact
          (MeasureTheory.integrable_finsetSum
            (s := (Finset.univ : Finset (Fin n)))
            (f := fun i x => u x * gradient' (fun y : Rn(n) => (F y) i) x i)
            (by
              intro i hi
              exact hIeucTerm i))
      simpa [hEq] using hIntSum
    have hI_x :
        MeasureTheory.Integrable
          (fun x : Rn(n) => u x * (∑ i : Fin n, x i * (F x) i))
          (gaussianPi n) := by
      have hEq :
          (fun x : Rn(n) => u x * (∑ i : Fin n, x i * (F x) i)) =
            (fun x : Rn(n) => ∑ i : Fin n, x i * (u x * (F x) i)) := by
        funext x
        simp [Finset.mul_sum, mul_left_comm]
      have hIntSum :
          MeasureTheory.Integrable
            (fun x : Rn(n) => ∑ i : Fin n, x i * (u x * (F x) i))
            (gaussianPi n) := by
        exact
          (MeasureTheory.integrable_finsetSum
            (s := (Finset.univ : Finset (Fin n)))
            (f := fun i x => x i * (u x * (F x) i))
            (by
              intro i hi
              exact hIxTerm i))
      simpa [hEq] using hIntSum
    have hpoint :
        (fun x : Rn(n) => u x * gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x) =
          (fun x : Rn(n) => u x * euclideanDiv (n := n) (F : Rn(n) → Rn(n)) x -
            u x * (∑ i : Fin n, x i * (F x) i)) := by
      funext x
      simp [gaussianDiv, sub_eq_add_neg, mul_add]
    calc
      (∫ x : Rn(n), u x * gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x ∂(gaussianPi n))
          = ∫ x : Rn(n), (u x * euclideanDiv (n := n) (F : Rn(n) → Rn(n)) x -
              u x * (∑ i : Fin n, x i * (F x) i)) ∂(gaussianPi n) := by
              simp [hpoint]
      _ = (∫ x : Rn(n), u x * euclideanDiv (n := n) (F : Rn(n) → Rn(n)) x ∂(gaussianPi n)) -
            (∫ x : Rn(n), u x * (∑ i : Fin n, x i * (F x) i) ∂(gaussianPi n)) := by
            exact MeasureTheory.integral_sub hI_euc hI_x
  calc
    (∫ x : Rn(n), u x * gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x ∂(gaussianPi n))
        = (∫ x : Rn(n), u x * euclideanDiv (n := n) (F : Rn(n) → Rn(n)) x ∂(gaussianPi n)) -
            (∫ x : Rn(n), u x * (∑ i : Fin n, x i * (F x) i) ∂(gaussianPi n)) := hsub_int
    _ = (∑ i : Fin n, ∫ x : Rn(n), u x * gradient' (fun y : Rn(n) => (F y) i) x i ∂(gaussianPi n)) -
          (∑ i : Fin n, ∫ x : Rn(n), x i * (u x * (F x) i) ∂(gaussianPi n)) := by
          simp [h_euc, h_x]
    _ = -(∑ i : Fin n, ∫ x : Rn(n), gradient' u x i * (F x) i ∂(gaussianPi n)) := by
          linarith [hsumAC]
    _ = -∫ x : Rn(n), (∑ i : Fin n, gradient' u x i * (F x) i) ∂(gaussianPi n) := by
          simp [h_grad]

/-- `∫ ⟨∇u, F⟩ dγ ≤ |∫ u · div_γ F dγ|` for `C¹` `u` and a test field `F`. -/
lemma integral_grad_dot_le_abs_integral_mul_gaussianDiv
    (u : Rn(n) → ℝ) (hu_smooth : ContDiff ℝ 1 u)
    (F : GaussianTestField n) :
    (∫ x : Rn(n), (∑ i : Fin n, gradient' u x i * (F x) i) ∂(gaussianPi n)) ≤
      |∫ x : Rn(n), u x * gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x ∂(gaussianPi n)| := by
  have hEq :
      (∫ x : Rn(n), u x * gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x ∂(gaussianPi n)) =
        -∫ x : Rn(n), (∑ i : Fin n, gradient' u x i * (F x) i) ∂(gaussianPi n) :=
    integral_mul_gaussianDiv_eq_neg_integral_grad_dot (n := n) (u := u) hu_smooth F
  calc
    (∫ x : Rn(n), (∑ i : Fin n, gradient' u x i * (F x) i) ∂(gaussianPi n))
        = -∫ x : Rn(n), u x * gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x ∂(gaussianPi n) := by
          linarith [hEq]
    _ ≤ |∫ x : Rn(n), u x * gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x ∂(gaussianPi n)| := by
          exact neg_le_abs _

lemma integrable_grad_dot_gaussianTestField
    (u : Rn(n) → ℝ) (hu_smooth : ContDiff ℝ 1 u)
    (F : GaussianTestField n) :
    MeasureTheory.Integrable
      (fun x : Rn(n) => ∑ i : Fin n, gradient' u x i * (F x) i)
      (gaussianPi n) := by
  classical
  exact
    MeasureTheory.integrable_finsetSum
      (s := (Finset.univ : Finset (Fin n)))
      (f := fun i x => gradient' u x i * (F x) i)
      (by
        intro i hi
        exact integrable_grad_u_mul_testField_component (n := n) (u := u) hu_smooth F i)

/-- Duality bound: if `u` is `C¹` with `‖∇u‖₂` integrable, then
`|∫ u · div_γ F dγ| ≤ ∫ ‖∇u‖₂ dγ` for every test field `F`. -/
lemma abs_integral_mul_gaussianDiv_le_integral_l2Norm_grad
    (u : Rn(n) → ℝ) (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Rn(n) => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (F : GaussianTestField n) :
    |∫ x : Rn(n), u x * gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x ∂(gaussianPi n)| ≤
      ∫ x : Rn(n), l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  have hEq :
      (∫ x : Rn(n), u x * gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x ∂(gaussianPi n)) =
        -∫ x : Rn(n), (∑ i : Fin n, gradient' u x i * (F x) i) ∂(gaussianPi n) :=
    integral_mul_gaussianDiv_eq_neg_integral_grad_dot (n := n) (u := u) hu_smooth F
  have hDotInt :
      MeasureTheory.Integrable
        (fun x : Rn(n) => ∑ i : Fin n, gradient' u x i * (F x) i)
        (gaussianPi n) :=
    integrable_grad_dot_gaussianTestField (n := n) (u := u) hu_smooth F
  have hDotAbs :
      |∫ x : Rn(n), (∑ i : Fin n, gradient' u x i * (F x) i) ∂(gaussianPi n)| ≤
        ∫ x : Rn(n), l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) :=
    Gaussian.BV.abs_integral_dot_gaussianTestField_le_integral_l2Norm
      (n := n) (μ := gaussianPi n)
      (ν := fun x i => gradient' u x i) hu_int F hDotInt
  calc
    |∫ x : Rn(n), u x * gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x ∂(gaussianPi n)|
        = |-∫ x : Rn(n), (∑ i : Fin n, gradient' u x i * (F x) i) ∂(gaussianPi n)| := by
            simp [hEq]
    _ = |∫ x : Rn(n), (∑ i : Fin n, gradient' u x i * (F x) i) ∂(gaussianPi n)| := by
          simp
    _ ≤ ∫ x : Rn(n), l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := hDotAbs

/-- Near-optimal test fields: if `u` is `C¹` with `‖∇u‖₂` integrable, then for every `ε > 0` some
test field `F` has `∫ ‖∇u‖₂ dγ - ε ≤ ∫ ⟨∇u, F⟩ dγ`. -/
lemma exists_gaussianTestField_integral_l2Norm_grad_sub_le_integral_dot
    (u : Rn(n) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Rn(n) => l2Norm (n := n) (fun i => gradient' u x i)) (gaussianPi n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : GaussianTestField n,
      (∫ x : Rn(n), l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) - ε ≤
        ∫ x : Rn(n), (∑ i : Fin n, gradient' u x i * (F x) i) ∂(gaussianPi n) := by
  let G : Rn(n) → Rn(n) := fun x i => gradient' u x i
  have hG_meas : Measurable G := by
    classical
    rw [measurable_pi_iff]
    intro i
    simpa [G] using
      (continuous_gradient_component_of_contDiff_one (n := n) u hu_smooth i).measurable
  rcases Gaussian.BV.exists_gaussianTestField_integral_dot_ge_integral_l2Norm_sub_of_integrable
      (n := n) (μ := gaussianPi n) (G := G) hG_meas hu_int (ε := ε) hε with
    ⟨F, hF⟩
  refine ⟨F, ?_⟩
  simpa [G] using hF

lemma superlevelSetGE_eq_empty_of_one_lt
    (u : (Fin n → ℝ) → ℝ) (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1) {t : ℝ} (ht : 1 < t) :
    superlevelSetGE u t = ∅ := by
  ext x
  constructor
  · intro hx
    have hux : u x ≤ 1 := (hu01 x).2
    have hge : t ≤ u x := by simpa [superlevelSetGE] using hx
    have : ¬ t ≤ 1 := not_le_of_gt ht
    exact False.elim (this (le_trans hge hux))
  · intro hx
    simp at hx

lemma superlevelSetGE_eq_univ_of_nonpos
    (u : (Fin n → ℝ) → ℝ) (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1) {t : ℝ} (ht : t ≤ 0) :
    superlevelSetGE u t = Set.univ := by
  ext x
  constructor
  · intro _hx
    simp
  · intro _hx
    have hux0 : 0 ≤ u x := (hu01 x).1
    have : t ≤ u x := le_trans ht hux0
    simpa [superlevelSetGE] using this

lemma gaussianPerimeter_toReal_superlevelSetGE_eq_zero_of_one_lt
    (u : (Fin n → ℝ) → ℝ) (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1) {t : ℝ} (ht : 1 < t) :
    (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal = 0 := by
  have hset : superlevelSetGE u t = ∅ :=
    superlevelSetGE_eq_empty_of_one_lt (n := n) (u := u) hu01 ht
  simp [hset, gaussianPerimeter_empty]

lemma integral_Ioc_eq_integral_of_zero_left_right
    (g : ℝ → ℝ)
    (hg_int : MeasureTheory.Integrable g)
    (hleft : ∀ t : ℝ, t ≤ 0 → g t = 0)
    (hright : ∀ t : ℝ, 1 < t → g t = 0) :
    (∫ t in Set.Ioc (0 : ℝ) 1, g t) = ∫ t, g t := by
  have hcompl_zero :
      (∫ t in (Set.Ioc (0 : ℝ) 1)ᶜ, g t) = 0 := by
    have hzero_ae :
        g =ᵐ[MeasureTheory.volume.restrict ((Set.Ioc (0 : ℝ) 1)ᶜ)] (fun _ => 0) := by
      refine
        (MeasureTheory.ae_restrict_iff' (μ := MeasureTheory.volume)
          (s := ((Set.Ioc (0 : ℝ) 1)ᶜ))
          (measurableSet_Ioc.compl)).2 ?_
      refine Filter.Eventually.of_forall ?_
      intro t htcompl
      have hcases : t ≤ 0 ∨ 1 < t := by
        by_cases hle0 : t ≤ 0
        · exact Or.inl hle0
        · have hgt0 : 0 < t := lt_of_not_ge hle0
          have hnotle1 : ¬ t ≤ 1 := by
            intro ht1
            exact htcompl ⟨hgt0, ht1⟩
          exact Or.inr (lt_of_not_ge hnotle1)
      rcases hcases with hle0 | hgt1
      · simp [hleft t hle0]
      · simp [hright t hgt1]
    simpa using MeasureTheory.integral_eq_zero_of_ae hzero_ae
  have hsplit :=
    MeasureTheory.integral_add_compl (μ := MeasureTheory.volume)
      (s := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc hg_int
  simpa [hcompl_zero, add_comm] using hsplit

lemma integral_Ioc_gaussianPerimeter_superlevel_eq_integral_all
    (u : (Fin n → ℝ) → ℝ)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (huniv : gaussianPerimeter (n := n) (Set.univ : Set (Fin n → ℝ)) = 0)
    (hg_int : MeasureTheory.Integrable (fun t : ℝ =>
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)) :
    (∫ t in Set.Ioc (0 : ℝ) 1, (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      ∫ t : ℝ, (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal := by
  refine integral_Ioc_eq_integral_of_zero_left_right
    (g := fun t : ℝ => (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)
    hg_int ?_ ?_
  · intro t ht
    have hset :
        superlevelSetGE u t = Set.univ :=
      superlevelSetGE_eq_univ_of_nonpos (n := n) (u := u) hu01 ht
    simp [hset, huniv]
  · intro t ht
    simpa using gaussianPerimeter_toReal_superlevelSetGE_eq_zero_of_one_lt
      (n := n) (u := u) hu01 (t := t) ht

/-- Layer-cake for boundary functionals: for measurable `u : ℝⁿ → [0,1]` and a test field `F`,
`∫_{t∈(0,1]} gaussianBoundaryFunctional {u > t} F dt = ∫ u · div_γ F dγ`. -/
lemma integral_boundaryFunctional_superlevelSet_eq_integral_mul_gaussianDiv
    (u : (Fin n → ℝ) → ℝ)
    (F : GaussianTestField n)
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      gaussianBoundaryFunctional (n := n)
        (A := superlevelSet (n := n) u t)
        (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))) =
      ∫ x : Fin n → ℝ, u x * gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x ∂(gaussianPi n) := by
  have hdiv_meas :
      Measurable (fun x : Fin n → ℝ =>
        gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x) :=
    (continuous_gaussianDiv (n := n) F.contDiff).measurable
  have hdiv_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ =>
          gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x)
        (gaussianPi n) := by
    change MeasureTheory.Integrable
      (fun x : Fin n → ℝ => gaussianDiv (n := n)
        (F : (Fin n → ℝ) → (Fin n → ℝ)) x)
      (MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    exact integrable_gaussianDiv_of_contDiff_hasCompactSupport (n := n)
      (hFdiff := F.contDiff) (hF := F.hasCompactSupport)
  have hcoarea :
      (∫ x, u x * gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x ∂gaussianPi n) =
        ∫ t in Set.Ioc (0 : ℝ) 1,
          (∫ x,
            gaussianIndicator (n := n) (superlevelSet (n := n) u t) x *
              gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x ∂gaussianPi n) := by
    exact Gaussian.Coarea.integral_mul_eq_integral_superlevel_indicator_mul
      (n := n) (f := u)
      (h := fun x : Fin n → ℝ =>
        gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x)
      hu_meas hdiv_meas hdiv_int hu01
  have hinner :
      (fun t : ℝ =>
        ∫ x,
          gaussianIndicator (n := n) (superlevelSet (n := n) u t) x *
            gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x ∂gaussianPi n) =
      (fun t : ℝ =>
        gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))) := by
    funext t
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    by_cases hx : x ∈ superlevelSet (n := n) u t
    · simp [gaussianIndicator, setIndicator', hx]
    · simp [gaussianIndicator, setIndicator', hx]
  calc
    (∫ t in Set.Ioc (0 : ℝ) 1,
      gaussianBoundaryFunctional (n := n)
        (A := superlevelSet (n := n) u t)
        (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))) =
        ∫ t in Set.Ioc (0 : ℝ) 1,
          (∫ x,
            gaussianIndicator (n := n) (superlevelSet (n := n) u t) x *
              gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x ∂gaussianPi n) := by
          simp [hinner]
    _ = (∫ x, u x * gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x ∂gaussianPi n) := by
          simpa using hcoarea.symm

/-- Weighted Fubini for superlevel boundary functionals: for `σ` integrable on `(0,1]`,
`∫_{(0,1]} σ(t) · gaussianBoundaryFunctional {u > t} F dt` equals
`∫ (∫_{(0,1]} σ(t) 1_{u>t}(x) div_γ F(x) dt) dγ(x)`. -/
lemma integral_mul_boundaryFunctional_superlevelSet_eq_integral_integral
    (u : (Fin n → ℝ) → ℝ)
    (F : GaussianTestField n)
    (hu_meas : Measurable u)
    (σ : ℝ → ℝ)
    (hσ_int : MeasureTheory.Integrable σ (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ t, σ t *
      gaussianBoundaryFunctional (n := n)
        (A := superlevelSet (n := n) u t)
        (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))
      ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) =
      ∫ x : Fin n → ℝ, (∫ t,
        σ t *
          gaussianIndicator (n := n) (superlevelSet (n := n) u t) x *
            gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x
        ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) ∂(gaussianPi n) := by
  let ν : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)
  let h : (Fin n → ℝ) → ℝ := fun x =>
    gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x
  let B : (Fin n → ℝ) × ℝ → ℝ := fun p => h p.1 * σ p.2
  let s : Set ((Fin n → ℝ) × ℝ) := {p | p.2 < u p.1}
  let G : (Fin n → ℝ) × ℝ → ℝ := s.indicator B
  have hs_meas : MeasurableSet s := by
    have ht : Measurable (fun p : (Fin n → ℝ) × ℝ => p.2) := measurable_snd
    have hu : Measurable (fun p : (Fin n → ℝ) × ℝ => u p.1) := hu_meas.comp measurable_fst
    simpa [s] using (ht.lt hu)
  have hdiv_int :
      MeasureTheory.Integrable h (gaussianPi n) := by
    change MeasureTheory.Integrable
      (fun x : Fin n → ℝ => gaussianDiv (n := n)
        (F : (Fin n → ℝ) → (Fin n → ℝ)) x)
      (MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    exact integrable_gaussianDiv_of_contDiff_hasCompactSupport (n := n)
      (hFdiff := F.contDiff) (hF := F.hasCompactSupport)
  have hB_int : MeasureTheory.Integrable B ((gaussianPi n).prod ν) := by
    simpa [B, ν, mul_comm, mul_left_comm, mul_assoc] using hdiv_int.mul_prod hσ_int
  have hG_int : MeasureTheory.Integrable G ((gaussianPi n).prod ν) := by
    exact hB_int.indicator hs_meas
  have hleft :
      (fun t : ℝ => ∫ x : Fin n → ℝ, G (x, t) ∂(gaussianPi n)) =
        (fun t : ℝ =>
          σ t *
            gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))) := by
    funext t
    have hGt :
        (fun x : Fin n → ℝ => G (x, t)) =
          (fun x : Fin n → ℝ =>
            gaussianIndicator (n := n) (superlevelSet (n := n) u t) x * (σ t * h x)) := by
      funext x
      by_cases hxt : t < u x
      · simp [G, s, B, gaussianIndicator, superlevelSet, setIndicator', hxt, mul_left_comm,
          mul_comm]
      · simp [G, s, B, gaussianIndicator, superlevelSet, setIndicator', hxt, mul_left_comm,
          mul_comm]
    calc
      ∫ x : Fin n → ℝ, G (x, t) ∂(gaussianPi n)
          = ∫ x : Fin n → ℝ,
              gaussianIndicator (n := n) (superlevelSet (n := n) u t) x * (σ t * h x) ∂(gaussianPi n) := by
                simp [hGt]
      _ = ∫ x : Fin n → ℝ,
            (σ t) * (gaussianIndicator (n := n) (superlevelSet (n := n) u t) x * h x) ∂(gaussianPi n) := by
              refine MeasureTheory.integral_congr_ae ?_
              filter_upwards with x
              ring
      _ = σ t * ∫ x : Fin n → ℝ,
            gaussianIndicator (n := n) (superlevelSet (n := n) u t) x * h x ∂(gaussianPi n) := by
              -- Pull out the constant `σ t`.
              simpa using
                (MeasureTheory.integral_const_mul (μ := gaussianPi n) (r := σ t)
                  (f := fun x : Fin n → ℝ =>
                    gaussianIndicator (n := n) (superlevelSet (n := n) u t) x * h x))
      _ = σ t *
            gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) := by
              unfold gaussianBoundaryFunctional
              refine congrArg (fun z => σ t * z) ?_
              refine MeasureTheory.integral_congr_ae ?_
              filter_upwards with x
              by_cases hx : x ∈ superlevelSet (n := n) u t
              · simp [gaussianIndicator, setIndicator', hx, h]
              · simp [gaussianIndicator, setIndicator', hx, h]
  have hswap :
      (∫ t, ∫ x : Fin n → ℝ, G (x, t) ∂(gaussianPi n) ∂ν) =
        ∫ x : Fin n → ℝ, ∫ t, G (x, t) ∂ν ∂(gaussianPi n) := by
    have hG_swap :
        MeasureTheory.Integrable (fun p : ℝ × (Fin n → ℝ) => G (p.2, p.1))
          (ν.prod (gaussianPi n)) := by
      change MeasureTheory.Integrable (G ∘ Prod.swap) (ν.prod (gaussianPi n))
      exact hG_int.swap
    simpa [MeasureTheory.integral_prod] using
      (MeasureTheory.integral_integral_swap (μ := ν) (ν := gaussianPi n)
        (f := fun t x => G (x, t)) hG_swap)
  calc
    (∫ t, σ t *
      gaussianBoundaryFunctional (n := n)
        (A := superlevelSet (n := n) u t)
        (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) ∂ν)
        = (∫ t, (∫ x : Fin n → ℝ, G (x, t) ∂(gaussianPi n)) ∂ν) := by
            simp only [hleft]
    _ = ∫ x : Fin n → ℝ, (∫ t, G (x, t) ∂ν) ∂(gaussianPi n) := hswap
    _ = ∫ x : Fin n → ℝ, (∫ t, σ t *
          gaussianIndicator (n := n) (superlevelSet (n := n) u t) x *
            gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x ∂ν) ∂(gaussianPi n) := by
            refine MeasureTheory.integral_congr_ae ?_
            filter_upwards with x
            refine MeasureTheory.integral_congr_ae ?_
            filter_upwards with t
            simp only [mul_comm, gaussianIndicator, setIndicator', superlevelSet, Set.mem_ofPred_eq, G, s, B, h]
            by_cases hxt : t < u x
            · simp only [Set.mem_ofPred_eq, hxt, Set.indicator_of_mem, ↓reduceIte]; ring
            · simp only [Set.mem_ofPred_eq, hxt, not_false_eq_true, Set.indicator_of_notMem, ↓reduceIte]; ring

/-- For `C¹` `u : ℝⁿ → [0,1]` with `‖∇u‖₂` integrable and a test field `F`,
`|∫_{t∈(0,1]} gaussianBoundaryFunctional {u > t} F dt| ≤ ∫ ‖∇u‖₂ dγ`. -/
lemma abs_integral_boundaryFunctional_superlevelSet_le_integral_l2Norm_grad
    (u : Rn(n) → ℝ) (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Rn(n) => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (F : GaussianTestField n) :
    |∫ t in Set.Ioc (0 : ℝ) 1,
      gaussianBoundaryFunctional (n := n)
        (A := superlevelSet (n := n) u t)
        (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| ≤
      ∫ x : Rn(n), l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  have hrepr :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))) =
        ∫ x : Fin n → ℝ,
          u x * gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x ∂(gaussianPi n) :=
    integral_boundaryFunctional_superlevelSet_eq_integral_mul_gaussianDiv
      (n := n) (u := u) (F := F) hu_meas hu01
  calc
    |∫ t in Set.Ioc (0 : ℝ) 1,
      gaussianBoundaryFunctional (n := n)
        (A := superlevelSet (n := n) u t)
        (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|
        = |∫ x : Fin n → ℝ,
            u x * gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x ∂(gaussianPi n)| := by
            simp [hrepr]
    _ ≤ ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) :=
      abs_integral_mul_gaussianDiv_le_integral_l2Norm_grad
        (n := n) (u := u) hu_smooth hu_int F

/--
For measurable `u` with values in `[0,1]` and a compactly supported `C¹` field `F`, the function
`x ↦ u(x) · div_γ F(x)` is Gaussian-integrable.
-/
lemma integrable_mul_gaussianDiv_of_unit_bounded
    (u : Rn(n) → ℝ)
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (F : (Fin n → ℝ) → (Fin n → ℝ))
    (hFdiff : ContDiff ℝ 1 F)
    (hFcomp : HasCompactSupport F) :
    MeasureTheory.Integrable
      (fun x : Rn(n) => u x * gaussianDiv (n := n) F x) (gaussianPi n) := by
  have hdiv_int :
      MeasureTheory.Integrable (fun x : Rn(n) => gaussianDiv (n := n) F x) (gaussianPi n) :=
    integrable_gaussianDiv_of_contDiff_hasCompactSupport (n := n) (F := F)
      (hFdiff := hFdiff) (hF := hFcomp)
  have hmul_meas :
      MeasureTheory.AEStronglyMeasurable
        (fun x : Rn(n) => u x * gaussianDiv (n := n) F x) (gaussianPi n) := by
    exact hu_meas.aestronglyMeasurable.mul
      ((continuous_gaussianDiv (n := n) hFdiff).measurable.aestronglyMeasurable)
  have hbound :
      ∀ᵐ x ∂(gaussianPi n),
        ‖u x * gaussianDiv (n := n) F x‖ ≤
          |gaussianDiv (n := n) F x| := by
    refine Filter.Eventually.of_forall ?_
    intro x
    have hu_abs_le_one : |u x| ≤ 1 := by
      have hx := hu01 x
      have hu_nonneg : 0 ≤ u x := hx.1
      have hu_le_one : u x ≤ 1 := hx.2
      simpa [abs_of_nonneg hu_nonneg] using hu_le_one
    calc
      ‖u x * gaussianDiv (n := n) F x‖
          = |u x * gaussianDiv (n := n) F x| := by simp
      _ = |u x| * |gaussianDiv (n := n) F x| := by simp [abs_mul]
      _ ≤ 1 * |gaussianDiv (n := n) F x| := by gcongr
      _ = |gaussianDiv (n := n) F x| := by ring
  exact MeasureTheory.Integrable.mono' hdiv_int.abs hmul_meas hbound

/--
For measurable `u : ℝⁿ → [0,1]` and test fields `F`, `G`, the integrated superlevel boundary
functionals `∫_{t∈(0,1]} gaussianBoundaryFunctional {u > t} · dt` of `F` and `G` differ by at
most `∫ |div_γ (F - G)| dγ`.
-/
lemma abs_integral_boundaryFunctional_superlevelSet_sub_le_integral_abs_gaussianDiv_sub
    (u : Rn(n) → ℝ)
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (F G : GaussianTestField n) :
    |(∫ t in Set.Ioc (0 : ℝ) 1,
        gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))) -
      (∫ t in Set.Ioc (0 : ℝ) 1,
        gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := (G : (Fin n → ℝ) → (Fin n → ℝ))))| ≤
      ∫ x : Rn(n),
        |gaussianDiv (n := n)
            ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
              (G : (Fin n → ℝ) → (Fin n → ℝ))) x| ∂(gaussianPi n) := by
  let divDiff : Rn(n) → ℝ :=
    fun x => gaussianDiv (n := n)
      ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
        (G : (Fin n → ℝ) → (Fin n → ℝ))) x
  have hdiff_int :
      MeasureTheory.Integrable (fun x : Rn(n) => divDiff x) (gaussianPi n) := by
    have hdiff : ContDiff ℝ 1
        ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
          (G : (Fin n → ℝ) → (Fin n → ℝ))) := F.contDiff.sub G.contDiff
    have hcomp : HasCompactSupport
        ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
          (G : (Fin n → ℝ) → (Fin n → ℝ))) := F.hasCompactSupport.sub G.hasCompactSupport
    change MeasureTheory.Integrable
      (fun x : Rn(n) => gaussianDiv (n := n)
        ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
          (G : (Fin n → ℝ) → (Fin n → ℝ))) x)
      (MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    exact integrable_gaussianDiv_of_contDiff_hasCompactSupport (n := n)
      (F := ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
        (G : (Fin n → ℝ) → (Fin n → ℝ))))
      (hFdiff := hdiff) (hF := hcomp)
  have hmulF_int :
      MeasureTheory.Integrable
        (fun x : Rn(n) => u x * gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x)
        (gaussianPi n) :=
    integrable_mul_gaussianDiv_of_unit_bounded
      (n := n) (u := u) hu_meas hu01
      (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) F.contDiff F.hasCompactSupport
  have hmulG_int :
      MeasureTheory.Integrable
        (fun x : Rn(n) => u x * gaussianDiv (n := n) (G : (Fin n → ℝ) → (Fin n → ℝ)) x)
        (gaussianPi n) :=
    integrable_mul_gaussianDiv_of_unit_bounded
      (n := n) (u := u) hu_meas hu01
      (F := (G : (Fin n → ℝ) → (Fin n → ℝ))) G.contDiff G.hasCompactSupport
  have hmulDiff_int :
      MeasureTheory.Integrable (fun x : Rn(n) => u x * divDiff x) (gaussianPi n) := by
    have hdiff : ContDiff ℝ 1
        ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
          (G : (Fin n → ℝ) → (Fin n → ℝ))) := F.contDiff.sub G.contDiff
    have hcomp : HasCompactSupport
        ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
          (G : (Fin n → ℝ) → (Fin n → ℝ))) := F.hasCompactSupport.sub G.hasCompactSupport
    simpa [divDiff] using
      integrable_mul_gaussianDiv_of_unit_bounded
        (n := n) (u := u) hu_meas hu01
        (F := ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
          (G : (Fin n → ℝ) → (Fin n → ℝ))))
        hdiff hcomp
  have hreprF :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))) =
      ∫ x : Rn(n), u x * gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x ∂(gaussianPi n) :=
    integral_boundaryFunctional_superlevelSet_eq_integral_mul_gaussianDiv
      (n := n) (u := u) (F := F) hu_meas hu01
  have hreprG :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := (G : (Fin n → ℝ) → (Fin n → ℝ)))) =
      ∫ x : Rn(n), u x * gaussianDiv (n := n) (G : (Fin n → ℝ) → (Fin n → ℝ)) x ∂(gaussianPi n) :=
    integral_boundaryFunctional_superlevelSet_eq_integral_mul_gaussianDiv
      (n := n) (u := u) (F := G) hu_meas hu01
  have hsub_point :
      (fun x : Rn(n) =>
        u x * gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x -
          u x * gaussianDiv (n := n) (G : (Fin n → ℝ) → (Fin n → ℝ)) x) =
      (fun x : Rn(n) => u x * divDiff x) := by
    funext x
    have hFdiffAt : DifferentiableAt ℝ (F : Rn(n) → Rn(n)) x :=
      (F.contDiff.differentiable (by simp : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
    have hGdiffAt : DifferentiableAt ℝ (G : Rn(n) → Rn(n)) x :=
      (G.contDiff.differentiable (by simp : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
    have hdiv_sub :
        gaussianDiv (n := n)
            ((F : Rn(n) → Rn(n)) - (G : Rn(n) → Rn(n))) x =
          gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x -
            gaussianDiv (n := n) (G : Rn(n) → Rn(n)) x := by
      calc
        gaussianDiv (n := n)
            ((F : Rn(n) → Rn(n)) - (G : Rn(n) → Rn(n))) x
            = gaussianDiv (n := n)
                ((F : Rn(n) → Rn(n)) + (-(G : Rn(n) → Rn(n)))) x := by
                  simp [sub_eq_add_neg]
        _ = gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x +
              gaussianDiv (n := n) (-(G : Rn(n) → Rn(n))) x := by
                simpa using gaussianDiv_add
                  (n := n) (F := (F : Rn(n) → Rn(n))) (G := (-(G : Rn(n) → Rn(n)))) x
                  hFdiffAt hGdiffAt.neg
        _ = gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x -
              gaussianDiv (n := n) (G : Rn(n) → Rn(n)) x := by
                simp [gaussianDiv_neg, sub_eq_add_neg]
    calc
      u x * gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x -
          u x * gaussianDiv (n := n) (G : (Fin n → ℝ) → (Fin n → ℝ)) x
          = u x * (gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x -
              gaussianDiv (n := n) (G : (Fin n → ℝ) → (Fin n → ℝ)) x) := by ring
      _ = u x * divDiff x := by simp [divDiff, hdiv_sub]
  have habs_le :
      |∫ x : Rn(n), u x * divDiff x ∂(gaussianPi n)| ≤
        ∫ x : Rn(n), |divDiff x| ∂(gaussianPi n) := by
    have hmul_abs_le :
        |∫ x : Rn(n), u x * divDiff x ∂(gaussianPi n)| ≤
          ∫ x : Rn(n), |u x * divDiff x| ∂(gaussianPi n) := by
      simpa using
        (MeasureTheory.abs_integral_le_integral_abs
          (μ := gaussianPi n) (f := fun x : Rn(n) => u x * divDiff x))
    have hmono :
        ∫ x : Rn(n), |u x * divDiff x| ∂(gaussianPi n) ≤
          ∫ x : Rn(n), |divDiff x| ∂(gaussianPi n) := by
      refine MeasureTheory.integral_mono_ae hmulDiff_int.abs hdiff_int.abs ?_
      refine Filter.Eventually.of_forall ?_
      intro x
      have hu_abs_le_one : |u x| ≤ 1 := by
        have hx := hu01 x
        have hu_nonneg : 0 ≤ u x := hx.1
        have hu_le_one : u x ≤ 1 := hx.2
        simpa [abs_of_nonneg hu_nonneg] using hu_le_one
      calc
        |u x * divDiff x| = |u x| * |divDiff x| := by simp [abs_mul]
        _ ≤ 1 * |divDiff x| := by gcongr
        _ = |divDiff x| := by ring
    exact le_trans hmul_abs_le hmono
  calc
    |(∫ t in Set.Ioc (0 : ℝ) 1,
        gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))) -
      (∫ t in Set.Ioc (0 : ℝ) 1,
        gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := (G : (Fin n → ℝ) → (Fin n → ℝ))))|
        = |∫ x : Rn(n), u x * divDiff x ∂(gaussianPi n)| := by
          rw [hreprF, hreprG]
          rw [← MeasureTheory.integral_sub hmulF_int hmulG_int]
          refine congrArg abs ?_
          refine MeasureTheory.integral_congr_ae ?_
          refine Filter.Eventually.of_forall ?_
          intro x
          exact congrArg (fun h => h x) hsub_point
    _ ≤ ∫ x : Rn(n), |divDiff x| ∂(gaussianPi n) := habs_le
    _ = ∫ x : Rn(n),
          |gaussianDiv (n := n)
              ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
                (G : (Fin n → ℝ) → (Fin n → ℝ))) x| ∂(gaussianPi n) := by
          rfl

/--
For measurable `A` and test fields `F`, `G`,
`|gaussianBoundaryFunctional A F - gaussianBoundaryFunctional A G| ≤ ∫ |div_γ (F - G)| dγ`.

This continuity estimate is what allows the supremum defining the perimeter to be taken over a
countable family of test fields.
-/
lemma abs_gaussianBoundaryFunctional_sub_le_integral_abs_gaussianDiv_sub
    (A : Set (Rn(n))) (hA_meas : MeasurableSet A)
    (F G : GaussianTestField n) :
    |gaussianBoundaryFunctional (n := n) (A := A)
        (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) -
      gaussianBoundaryFunctional (n := n) (A := A)
        (F := (G : (Fin n → ℝ) → (Fin n → ℝ)))| ≤
      ∫ x : Rn(n),
        |gaussianDiv (n := n)
            ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
              (G : (Fin n → ℝ) → (Fin n → ℝ))) x| ∂(gaussianPi n) := by
  have hsub :
      gaussianBoundaryFunctional (n := n) (A := A)
        (F := ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
          (G : (Fin n → ℝ) → (Fin n → ℝ))) ) =
      gaussianBoundaryFunctional (n := n) (A := A)
        (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) -
        gaussianBoundaryFunctional (n := n) (A := A)
          (F := (G : (Fin n → ℝ) → (Fin n → ℝ))) := by
    exact gaussianBoundaryFunctional_sub_of_measurable
      (n := n) (A := A) hA_meas
      (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))
      (G := (G : (Fin n → ℝ) → (Fin n → ℝ)))
      F.contDiff G.contDiff F.hasCompactSupport G.hasCompactSupport
  have hdiff : ContDiff ℝ 1
      ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
        (G : (Fin n → ℝ) → (Fin n → ℝ))) := F.contDiff.sub G.contDiff
  have hcomp : HasCompactSupport
      ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
        (G : (Fin n → ℝ) → (Fin n → ℝ))) := F.hasCompactSupport.sub G.hasCompactSupport
  have hdiv_int :
      MeasureTheory.Integrable
        (fun x : Rn(n) =>
          gaussianDiv (n := n)
            ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
              (G : (Fin n → ℝ) → (Fin n → ℝ))) x)
        (gaussianPi n) :=
    integrable_gaussianDiv_of_contDiff_hasCompactSupport
      (n := n) (F := ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
        (G : (Fin n → ℝ) → (Fin n → ℝ)))) (hFdiff := hdiff) hcomp
  have hind_int :
      MeasureTheory.Integrable
        (A.indicator fun x : Rn(n) =>
          gaussianDiv (n := n)
            ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
              (G : (Fin n → ℝ) → (Fin n → ℝ))) x)
        (gaussianPi n) := hdiv_int.indicator hA_meas
  have hmono :
      (∫ x : Rn(n),
        |A.indicator (fun x : Rn(n) =>
          gaussianDiv (n := n)
            ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
              (G : (Fin n → ℝ) → (Fin n → ℝ))) x) x| ∂(gaussianPi n)) ≤
      (∫ x : Rn(n),
        |gaussianDiv (n := n)
          ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
            (G : (Fin n → ℝ) → (Fin n → ℝ))) x| ∂(gaussianPi n)) := by
    refine MeasureTheory.integral_mono_ae hind_int.abs hdiv_int.abs ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    by_cases hx : x ∈ A
    · simp [Set.indicator_of_mem, hx]
    · simp [Set.indicator_of_notMem, hx]
  calc
    |gaussianBoundaryFunctional (n := n) (A := A)
        (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) -
      gaussianBoundaryFunctional (n := n) (A := A)
        (F := (G : (Fin n → ℝ) → (Fin n → ℝ)))|
        = |gaussianBoundaryFunctional (n := n) (A := A)
            (F := ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
              (G : (Fin n → ℝ) → (Fin n → ℝ))))| := by
            simp [hsub]
    _ = |∫ x : Rn(n),
          (A.indicator (fun _ : Rn(n) => (1 : ℝ)) x) *
            gaussianDiv (n := n)
              ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
                (G : (Fin n → ℝ) → (Fin n → ℝ))) x ∂(gaussianPi n)| := by
            simp [gaussianBoundaryFunctional, Gaussian.gaussianPi, _root_.gaussianPi]
    _ = |∫ x : Rn(n),
          A.indicator (fun x : Rn(n) =>
            gaussianDiv (n := n)
              ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
                (G : (Fin n → ℝ) → (Fin n → ℝ))) x) x ∂(gaussianPi n)| := by
            refine congrArg abs ?_
            refine MeasureTheory.integral_congr_ae ?_
            refine Filter.Eventually.of_forall ?_
            intro x
            by_cases hx : x ∈ A
            · simp [Set.indicator_of_mem, hx]
            · simp [Set.indicator_of_notMem, hx]
    _ ≤ ∫ x : Rn(n),
          |A.indicator (fun x : Rn(n) =>
              gaussianDiv (n := n)
                ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
                  (G : (Fin n → ℝ) → (Fin n → ℝ))) x) x| ∂(gaussianPi n) := by
            simpa using
              (MeasureTheory.abs_integral_le_integral_abs
                (μ := gaussianPi n)
                (f := A.indicator fun x : Rn(n) =>
                  gaussianDiv (n := n)
                    ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
                      (G : (Fin n → ℝ) → (Fin n → ℝ))) x))
    _ ≤ ∫ x : Rn(n),
          |gaussianDiv (n := n)
            ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
              (G : (Fin n → ℝ) → (Fin n → ℝ))) x| ∂(gaussianPi n) := hmono

/--
The case `A = {u > t}` of `abs_gaussianBoundaryFunctional_sub_le_integral_abs_gaussianDiv_sub`.
-/
lemma abs_gaussianBoundaryFunctional_superlevelSet_sub_le_integral_abs_gaussianDiv_sub
    (u : Rn(n) → ℝ) (hu_meas : Measurable u) (t : ℝ)
    (F G : GaussianTestField n) :
    |gaussianBoundaryFunctional (n := n)
        (A := superlevelSet (n := n) u t)
        (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) -
      gaussianBoundaryFunctional (n := n)
        (A := superlevelSet (n := n) u t)
        (F := (G : (Fin n → ℝ) → (Fin n → ℝ)))| ≤
      ∫ x : Rn(n),
        |gaussianDiv (n := n)
            ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
              (G : (Fin n → ℝ) → (Fin n → ℝ))) x| ∂(gaussianPi n) := by
  exact abs_gaussianBoundaryFunctional_sub_le_integral_abs_gaussianDiv_sub
    (n := n) (A := superlevelSet (n := n) u t)
    (measurableSet_superlevelSet (n := n) hu_meas t) F G

/--
The same bound for absolute values:
`||L_{u>t}(F)| - |L_{u>t}(G)|| ≤ ∫ |div_γ (F - G)| dγ`, where `L_A = gaussianBoundaryFunctional A`.
-/
lemma abs_abs_gaussianBoundaryFunctional_superlevelSet_sub_le_integral_abs_gaussianDiv_sub
    (u : Rn(n) → ℝ) (hu_meas : Measurable u) (t : ℝ)
    (F G : GaussianTestField n) :
    abs (|gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| -
      |gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := (G : (Fin n → ℝ) → (Fin n → ℝ)))|) ≤
      ∫ x : Rn(n),
        |gaussianDiv (n := n)
            ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
              (G : (Fin n → ℝ) → (Fin n → ℝ))) x| ∂(gaussianPi n) := by
  have hbase :
      |gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) -
        gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := (G : (Fin n → ℝ) → (Fin n → ℝ)))| ≤
        ∫ x : Rn(n),
          |gaussianDiv (n := n)
              ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
                (G : (Fin n → ℝ) → (Fin n → ℝ))) x| ∂(gaussianPi n) :=
    abs_gaussianBoundaryFunctional_superlevelSet_sub_le_integral_abs_gaussianDiv_sub
      (n := n) (u := u) hu_meas t F G
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans hbase


end
end Gaussian
