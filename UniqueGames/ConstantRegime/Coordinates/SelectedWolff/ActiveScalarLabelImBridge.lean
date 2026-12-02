import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.ActiveScalarGap
import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.ActiveDiscreteImGap
import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.LabelImGap
import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.WeightedScalarGap
import UniqueGames.LongCodeMOO.Gaussian.LinearIntegrable
import Gaussian.Linear.FormLaw
import Gaussian.Bivariate.Moments
import Gaussian.Integrability.Basic

/-!
# UniqueGames.ConstantRegime.Coordinates.SelectedWolff.ActiveScalarLabelImBridge

Exact mixed bridge below the selected Wolff-`γ` active scalar-variance gap.

The scalar variance gap only sees the variance difference

`sLabel - sDisc = Idisc - Ilabel`.

So the exact local inequality must keep the label-imaginary weighted term explicit:

`3 * Δ * Idisc ≤ |scalarGap| + 3 * Δ * Ilabel`.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian Gaussian
open scoped BigOperators

noncomputable section

private lemma gaussianMean_one_eq_integral_real
    (F : (Fin 1 → ℝ) → ℝ) :
    Gaussian.gaussianMean 1 F =
      ∫ x : ℝ, F ![x] ∂(ProbabilityTheory.gaussianReal 0 1) := by
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin 1 => γ)) γ := by
    change
      MeasurePreserving
        (fun f : Fin 1 → ℝ => f 0)
        (Measure.pi (fun _ : Fin 1 => γ)) γ
    exact MeasureTheory.measurePreserving_funUnique (μ := γ) (α := Fin 1)
  have hz :
      (fun z : Fin 1 → ℝ => F z) = fun z => F ![e z] := by
    funext z
    congr 1
    ext i
    fin_cases i
    simp [e]
  unfold Gaussian.gaussianMean _root_.gaussianMean
  rw [hz]
  exact hmp.integral_comp' (g := fun x : ℝ => F ![x])

private lemma gaussianMean_two_eq_integral_prod_real
    (F : (Fin 2 → ℝ) → ℝ) :
    Gaussian.gaussianMean 2 F =
      ∫ p : ℝ × ℝ, F ![p.1, p.2]
        ∂((ProbabilityTheory.gaussianReal 0 1).prod
          (ProbabilityTheory.gaussianReal 0 1)) := by
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin 2 => γ)) (γ.prod γ) := by
    simpa [γ, e] using
      (MeasureTheory.measurePreserving_piFinTwo
        (μ := fun _ : Fin 2 => γ) (α := fun _ : Fin 2 => ℝ))
  have hz :
      (fun z : Fin 2 → ℝ => F z) = fun z => F ![(e z).1, (e z).2] := by
    funext z
    congr 1
    ext i
    fin_cases i <;> simp [e]
  unfold Gaussian.gaussianMean _root_.gaussianMean
  rw [hz]
  exact hmp.integral_comp' (g := fun p : ℝ × ℝ => F ![p.1, p.2])

private lemma integrable_abs_const_add_mul_id
    (a b : ℝ) :
    Integrable (fun x : ℝ => |a + b * x|) (ProbabilityTheory.gaussianReal 0 1) := by
  have hlin :
      Integrable (fun x : ℝ => a + b * x) (ProbabilityTheory.gaussianReal 0 1) := by
    exact (integrable_const (c := a)).add
      (_root_.Gaussian.integrable_id_gaussianReal.const_mul b)
  simpa [Real.norm_eq_abs] using hlin.norm

private lemma integrable_abs_const_add_mul_id_pow_three
    (a b : ℝ) :
    Integrable (fun x : ℝ => |a + b * x| ^ (3 : ℕ))
      (ProbabilityTheory.gaussianReal 0 1) := by
  have hcube :
      Integrable (fun x : ℝ => |x| ^ (3 : ℝ))
        (ProbabilityTheory.gaussianReal 0 1) := by
    exact integrable_abs_rpow_gaussianReal (m := (3 : ℝ)) (by positivity)
  have hconst :
      Integrable (fun _ : ℝ => 4 * |a| ^ (3 : ℕ))
        (ProbabilityTheory.gaussianReal 0 1) := by
    exact integrable_const (c := 4 * |a| ^ (3 : ℕ))
  have hdom :
      Integrable
        (fun x : ℝ =>
          4 * |a| ^ (3 : ℕ) + 4 * (|b| ^ (3 : ℕ)) * |x| ^ (3 : ℝ))
        (ProbabilityTheory.gaussianReal 0 1) := by
    exact hconst.add (hcube.const_mul (4 * (|b| ^ (3 : ℕ))))
  have hmeas :
      AEStronglyMeasurable (fun x : ℝ => |a + b * x| ^ (3 : ℕ))
        (ProbabilityTheory.gaussianReal 0 1) := by
    fun_prop
  refine hdom.mono' hmeas ?_
  filter_upwards with x
  have hbound := Gaussian.abs_add_pow_three_le_four a (b * x)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |a + b * x| ^ (3 : ℕ))]
  calc
    |a + b * x| ^ (3 : ℕ)
      ≤ 4 * (|a| ^ (3 : ℕ) + |b * x| ^ (3 : ℕ)) := hbound
    _ = 4 * |a| ^ (3 : ℕ) + 4 * (|b| ^ (3 : ℕ)) * |x| ^ (3 : ℕ) := by
      rw [abs_mul, mul_pow]
      ring
    _ = 4 * |a| ^ (3 : ℕ) + 4 * (|b| ^ (3 : ℕ)) * |x| ^ (3 : ℝ) := by
      simp

private lemma abs_const_le_gaussianMean_abs_const_add_scalarGaussian
    (a0 s : ℝ) :
    |a0| ≤
      Gaussian.gaussianMean 1 (fun y => |a0 + Real.sqrt s * y 0|) := by
  have hmean_eq :
      Gaussian.gaussianMean 1 (fun y => a0 + Real.sqrt s * y 0) = a0 := by
    rw [gaussianMean_one_eq_integral_real]
    rw [MeasureTheory.integral_add]
    · rw [MeasureTheory.integral_const]
      rw [MeasureTheory.integral_const_mul]
      have hid :
          ∫ a : ℝ, (![a] 0 : ℝ) ∂(ProbabilityTheory.gaussianReal 0 1) = 0 := by
        simp
      rw [hid]
      simp [smul_eq_mul]
    · exact integrable_const (c := a0)
    · exact _root_.Gaussian.integrable_id_gaussianReal.const_mul (Real.sqrt s)
  have habs :
      |Gaussian.gaussianMean 1 (fun y => a0 + Real.sqrt s * y 0)| ≤
        Gaussian.gaussianMean 1 (fun y => |a0 + Real.sqrt s * y 0|) := by
    unfold Gaussian.gaussianMean _root_.gaussianMean
    simpa using
      (MeasureTheory.abs_integral_le_integral_abs
        (μ := Measure.pi (fun _ : Fin 1 => ProbabilityTheory.gaussianReal 0 1))
        (f := fun y : Fin 1 → ℝ => a0 + Real.sqrt s * y 0))
  simpa [hmean_eq] using habs

/-- Scalar cubic Gaussian profile at mean `m` and variance `s`. -/
def longCodePaperScalarGaussianCubeProfile
    (m s : ℝ) : ℝ :=
  Gaussian.gaussianMean 1
    (fun y => |m + Real.sqrt s * y 0| ^ (3 : ℕ))

lemma abs_longCodePaperScalarGaussianCubeProfile_sub_ge_three_mul_abs_mul_abs_sub
    (m s0 s1 : ℝ)
    (hs0 : 0 ≤ s0)
    (hs1 : 0 ≤ s1) :
    3 * |m| * |s1 - s0|
      ≤
    |longCodePaperScalarGaussianCubeProfile m s1 -
      longCodePaperScalarGaussianCubeProfile m s0| := by
  wlog h01 : s0 ≤ s1 generalizing s0 s1 with hswap
  · have hmain :=
        hswap s1 s0 hs1 hs0 (by linarith : s1 ≤ s0)
    calc
      3 * |m| * |s1 - s0|
        = 3 * |m| * |s0 - s1| := by rw [abs_sub_comm]
      _ ≤
        |longCodePaperScalarGaussianCubeProfile m s0 -
          longCodePaperScalarGaussianCubeProfile m s1| := hmain
      _ =
        |longCodePaperScalarGaussianCubeProfile m s1 -
          longCodePaperScalarGaussianCubeProfile m s0| := by rw [abs_sub_comm]
  let u : ℝ := s1 - s0
  have hu : 0 ≤ u := sub_nonneg.mpr h01
  let a : Fin 1 → ℝ := fun _ => Real.sqrt s1
  let b : Fin 2 → ℝ := ![Real.sqrt s0, Real.sqrt u]
  have hsplit :
      longCodePaperScalarGaussianCubeProfile m s1
        =
      Gaussian.gaussianMean 2
        (fun z => |m + Real.sqrt s0 * z 0 + Real.sqrt u * z 1| ^ (3 : ℕ)) := by
    unfold longCodePaperScalarGaussianCubeProfile
    calc
      Gaussian.gaussianMean 1 (fun y => |m + Real.sqrt s1 * y 0| ^ (3 : ℕ))
        =
      Gaussian.gaussianMean 1 (fun y => |m + ∑ i : Fin 1, a i * y i| ^ (3 : ℕ)) := by
          refine Gaussian.gaussianMean_eq_of_pointwise ?_
          intro y
          simp [a]
      _ =
      Gaussian.gaussianMean 2 (fun z => |m + ∑ j : Fin 2, b j * z j| ^ (3 : ℕ)) := by
          exact
            gaussianMean_comp_affine_linearForm_eq_of_sum_sq_eq
              a b m (fun t => |t| ^ (3 : ℕ))
              (by simpa using (measurable_abs.pow_const (3 : ℕ)))
              (by simp [a, b, u, Real.sq_sqrt, hs0, hs1, hu])
      _ =
      Gaussian.gaussianMean 2
        (fun z => |m + Real.sqrt s0 * z 0 + Real.sqrt u * z 1| ^ (3 : ℕ)) := by
          refine Gaussian.gaussianMean_eq_of_pointwise ?_
          intro z
          simp [b]
          ring_nf
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let G : ℝ → ℝ → ℝ :=
    fun x y => |m + Real.sqrt s0 * x + Real.sqrt u * y| ^ (3 : ℕ)
  have hsplit_prod :
      longCodePaperScalarGaussianCubeProfile m s1
        =
      ∫ x : ℝ, ∫ y : ℝ, G x y ∂γ ∂γ := by
    have hcube_int :
        Integrable
          (fun z : Fin 2 → ℝ => |m + Gaussian.linearFunctional b z| ^ (3 : ℕ))
          (Gaussian.gaussianPi 2) := by
      have hlin :
          Integrable
            (fun z : Fin 2 → ℝ => |Gaussian.linearFunctional b z| ^ (3 : ℕ))
            (Gaussian.gaussianPi 2) :=
        Gaussian.integrable_abs_linearFunctional_pow_three b
      have hconst :
          Integrable (fun _ : Fin 2 → ℝ => 4 * |m| ^ (3 : ℕ)) (Gaussian.gaussianPi 2) := by
        exact integrable_const (c := 4 * |m| ^ (3 : ℕ))
      have hdom :
          Integrable
            (fun z : Fin 2 → ℝ =>
              4 * |m| ^ (3 : ℕ) + 4 * |Gaussian.linearFunctional b z| ^ (3 : ℕ))
            (Gaussian.gaussianPi 2) := by
        exact hconst.add (hlin.const_mul 4)
      have hmeas :
          AEStronglyMeasurable (fun z : Fin 2 → ℝ => |m + Gaussian.linearFunctional b z| ^ (3 : ℕ))
            (Gaussian.gaussianPi 2) := by
        fun_prop
      refine hdom.mono' hmeas ?_
      filter_upwards with z
      have hbound := Gaussian.abs_add_pow_three_le_four m (Gaussian.linearFunctional b z)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |m + Gaussian.linearFunctional b z| ^ (3 : ℕ))]
      simpa [mul_add, add_comm, add_left_comm, add_assoc] using hbound
    have hpair_int :
        Integrable (Function.uncurry G) (γ.prod γ) := by
      let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
      have hmp : MeasurePreserving e (Gaussian.gaussianPi 2) (γ.prod γ) := by
        simpa [Gaussian.gaussianPi, γ, e] using
          (MeasureTheory.measurePreserving_piFinTwo
            (μ := fun _ : Fin 2 => γ) (α := fun _ : Fin 2 => ℝ))
      have hEq :
          ((fun z : Fin 2 → ℝ => |m + Gaussian.linearFunctional b z| ^ (3 : ℕ)) ∘ e.symm)
            =
          Function.uncurry G := by
        funext p
        rcases p with ⟨x, y⟩
        rw [Gaussian.linearFunctional]
        simp [Function.comp, G, b, e]
        ring_nf
      simpa [hEq] using hmp.symm.integrable_comp_of_integrable hcube_int
    calc
      longCodePaperScalarGaussianCubeProfile m s1
        =
      Gaussian.gaussianMean 2
        (fun z => |m + Real.sqrt s0 * z 0 + Real.sqrt u * z 1| ^ (3 : ℕ)) := hsplit
      _ = ∫ p : ℝ × ℝ, G p.1 p.2 ∂(γ.prod γ) := by
          rw [gaussianMean_two_eq_integral_prod_real]
          refine integral_congr_ae ?_
          filter_upwards with p
          rcases p with ⟨x, y⟩
          simp [G]
      _ = ∫ x : ℝ, ∫ y : ℝ, G x y ∂γ ∂γ := by
          simpa [G, Function.uncurry] using
            (MeasureTheory.integral_prod (μ := γ) (ν := γ)
              (f := Function.uncurry G) hpair_int)
  have hcube0 :
      Integrable (fun x : ℝ => |m + Real.sqrt s0 * x| ^ (3 : ℕ)) γ := by
    exact integrable_abs_const_add_mul_id_pow_three m (Real.sqrt s0)
  have habs0 :
      Integrable (fun x : ℝ => |m + Real.sqrt s0 * x|) γ := by
    exact integrable_abs_const_add_mul_id m (Real.sqrt s0)
  have houter_int :
      Integrable (fun x : ℝ => ∫ y : ℝ, G x y ∂γ) γ := by
    have hpair_int :
        Integrable (Function.uncurry G) (γ.prod γ) := by
      let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
      let b' : Fin 2 → ℝ := ![Real.sqrt s0, Real.sqrt u]
      have hcube_int :
          Integrable
            (fun z : Fin 2 → ℝ => |m + Gaussian.linearFunctional b' z| ^ (3 : ℕ))
            (Gaussian.gaussianPi 2) := by
        have hlin :
            Integrable
              (fun z : Fin 2 → ℝ => |Gaussian.linearFunctional b' z| ^ (3 : ℕ))
              (Gaussian.gaussianPi 2) :=
          Gaussian.integrable_abs_linearFunctional_pow_three b'
        have hconst :
            Integrable (fun _ : Fin 2 → ℝ => 4 * |m| ^ (3 : ℕ)) (Gaussian.gaussianPi 2) := by
          exact integrable_const (c := 4 * |m| ^ (3 : ℕ))
        have hdom :
            Integrable
              (fun z : Fin 2 → ℝ =>
                4 * |m| ^ (3 : ℕ) + 4 * |Gaussian.linearFunctional b' z| ^ (3 : ℕ))
              (Gaussian.gaussianPi 2) := by
          exact hconst.add (hlin.const_mul 4)
        have hmeas :
            AEStronglyMeasurable (fun z : Fin 2 → ℝ => |m + Gaussian.linearFunctional b' z| ^ (3 : ℕ))
              (Gaussian.gaussianPi 2) := by
          fun_prop
        refine hdom.mono' hmeas ?_
        filter_upwards with z
        have hbound := Gaussian.abs_add_pow_three_le_four m (Gaussian.linearFunctional b' z)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |m + Gaussian.linearFunctional b' z| ^ (3 : ℕ))]
        simpa [mul_add, add_comm, add_left_comm, add_assoc] using hbound
      have hmp : MeasurePreserving e (Gaussian.gaussianPi 2) (γ.prod γ) := by
        simpa [Gaussian.gaussianPi, γ, e] using
          (MeasureTheory.measurePreserving_piFinTwo
            (μ := fun _ : Fin 2 => γ) (α := fun _ : Fin 2 => ℝ))
      have hEq :
          ((fun z : Fin 2 → ℝ => |m + Gaussian.linearFunctional b' z| ^ (3 : ℕ)) ∘ e.symm)
            =
          Function.uncurry G := by
        funext p
        rcases p with ⟨x, y⟩
        rw [Gaussian.linearFunctional]
        simp [Function.comp, G, b', e]
        ring_nf
      simpa [hEq] using hmp.symm.integrable_comp_of_integrable hcube_int
    simpa [Function.uncurry] using hpair_int.integral_prod_left
  have hinner :
      ∀ x : ℝ,
        |m + Real.sqrt s0 * x| ^ (3 : ℕ) + 3 * |m + Real.sqrt s0 * x| * u
          ≤
        ∫ y : ℝ, G x y ∂γ := by
    intro x
    have h :=
      gaussianMean_abs_const_add_scalarGaussian_pow_three_ge_abs_cube_add_three_mul_sq
        (m + Real.sqrt s0 * x) u hu
    rw [gaussianMean_one_eq_integral_real] at h
    simpa [G] using h
  have houter_mono :
      ∫ x : ℝ, (|m + Real.sqrt s0 * x| ^ (3 : ℕ) + 3 * |m + Real.sqrt s0 * x| * u) ∂γ
        ≤
      ∫ x : ℝ, ∫ y : ℝ, G x y ∂γ ∂γ := by
    have hA_int :
        Integrable
          (fun x : ℝ => |m + Real.sqrt s0 * x| ^ (3 : ℕ) + 3 * |m + Real.sqrt s0 * x| * u)
          γ := by
      have hsum :
          Integrable
            (((fun x : ℝ => |m + Real.sqrt s0 * x| ^ (3 : ℕ)) +
              fun x : ℝ => (3 * u) * |m + Real.sqrt s0 * x|))
            γ :=
        hcube0.add (habs0.const_mul (3 * u))
      refine hsum.congr ?_
      filter_upwards with x
      change
        |m + Real.sqrt s0 * x| ^ (3 : ℕ) + (3 * u) * |m + Real.sqrt s0 * x| =
          |m + Real.sqrt s0 * x| ^ (3 : ℕ) + 3 * |m + Real.sqrt s0 * x| * u
      ring
    exact MeasureTheory.integral_mono hA_int houter_int hinner
  have hsplit0 :
      ∫ x : ℝ, (|m + Real.sqrt s0 * x| ^ (3 : ℕ) + 3 * |m + Real.sqrt s0 * x| * u) ∂γ
        =
      longCodePaperScalarGaussianCubeProfile m s0
        + 3 * u * Gaussian.gaussianMean 1 (fun y => |m + Real.sqrt s0 * y 0|) := by
    have hprofile :
        longCodePaperScalarGaussianCubeProfile m s0 =
          ∫ x : ℝ, |m + Real.sqrt s0 * x| ^ (3 : ℕ) ∂γ := by
      simpa [γ, longCodePaperScalarGaussianCubeProfile] using
        (gaussianMean_one_eq_integral_real
          (F := fun y => |m + Real.sqrt s0 * y 0| ^ (3 : ℕ)))
    have hprofile' :
        ∫ x : ℝ, |m + Real.sqrt s0 * x| ^ (3 : ℕ) ∂γ =
          Gaussian.gaussianMean 1 (fun y => |m + Real.sqrt s0 * y 0| ^ (3 : ℕ)) := by
      simpa [γ] using
        (gaussianMean_one_eq_integral_real
          (F := fun y => |m + Real.sqrt s0 * y 0| ^ (3 : ℕ))).symm
    have hmean_abs :
        Gaussian.gaussianMean 1 (fun y => |m + Real.sqrt s0 * y 0|) =
          ∫ x : ℝ, |m + Real.sqrt s0 * x| ∂γ := by
      simpa [γ] using
        (gaussianMean_one_eq_integral_real
          (F := fun y => |m + Real.sqrt s0 * y 0|))
    have hmul :
        ∫ x : ℝ, 3 * |m + Real.sqrt s0 * x| * u ∂γ
          =
        (3 * u) * ∫ x : ℝ, |m + Real.sqrt s0 * x| ∂γ := by
      have hEq :
          (fun x : ℝ => 3 * |m + Real.sqrt s0 * x| * u)
            =
          fun x : ℝ => (3 * u) * |m + Real.sqrt s0 * x| := by
        funext x
        ring
      rw [hEq, MeasureTheory.integral_const_mul]
    calc
      ∫ x : ℝ, (|m + Real.sqrt s0 * x| ^ (3 : ℕ) + 3 * |m + Real.sqrt s0 * x| * u) ∂γ
        =
      (∫ x : ℝ, |m + Real.sqrt s0 * x| ^ (3 : ℕ) ∂γ)
        +
      ∫ x : ℝ, 3 * |m + Real.sqrt s0 * x| * u ∂γ := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using
            (MeasureTheory.integral_add hcube0 (habs0.const_mul (3 * u)))
      _ =
      (Gaussian.gaussianMean 1 (fun y => |m + Real.sqrt s0 * y 0| ^ (3 : ℕ)))
        +
      (3 * u) * ∫ x : ℝ, |m + Real.sqrt s0 * x| ∂γ := by
          rw [hmul, hprofile']
      _ =
      longCodePaperScalarGaussianCubeProfile m s0
        + 3 * u * Gaussian.gaussianMean 1 (fun y => |m + Real.sqrt s0 * y 0|) := by
          rw [← hmean_abs]
          change
            longCodePaperScalarGaussianCubeProfile m s0 +
                3 * u * Gaussian.gaussianMean 1 (fun y => |m + Real.sqrt s0 * y 0|) =
              longCodePaperScalarGaussianCubeProfile m s0 +
                3 * u * Gaussian.gaussianMean 1 (fun y => |m + Real.sqrt s0 * y 0|)
          rfl
  have habs_mean :
      |m| ≤ Gaussian.gaussianMean 1 (fun y => |m + Real.sqrt s0 * y 0|) := by
    exact abs_const_le_gaussianMean_abs_const_add_scalarGaussian m s0
  have hmain :
      3 * |m| * u
        ≤
      longCodePaperScalarGaussianCubeProfile m s1
        - longCodePaperScalarGaussianCubeProfile m s0 := by
    rw [hsplit_prod]
    have h1 :
        3 * |m| * u
          ≤
        (∫ x : ℝ, (|m + Real.sqrt s0 * x| ^ (3 : ℕ) + 3 * |m + Real.sqrt s0 * x| * u) ∂γ)
          - longCodePaperScalarGaussianCubeProfile m s0 := by
      rw [hsplit0]
      nlinarith
    linarith
  have hu_eq : u = s1 - s0 := rfl
  have hdiff_nonneg :
      0 ≤ longCodePaperScalarGaussianCubeProfile m s1 -
        longCodePaperScalarGaussianCubeProfile m s0 := by
    exact le_trans (by positivity) hmain
  simpa [u, abs_of_nonneg hu, abs_of_nonneg hdiff_nonneg] using hmain

lemma longCodePaperCoordinateInactiveActiveScalarVarianceGapIntegrand_abs_ge_three_mul_baseAbsDeviation_mul_abs_varianceDiff
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) :
    3 *
        longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
          (q := q) (R := R) γ d i h x yr *
        |(∑ a : LongCodePaperGaussianLabel q,
            (longCodePaperCoordinateGaussianLabelCoeff
              (q := q) (R := R) γ d i h a x
              (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)) ^
              (2 : ℕ))
          -
          longCodePaperCoordinateInactiveActiveSelectedCorrectedMassScalarVarianceLo
            (q := q) (R := R) γ d i h x yr|
      ≤
    |longCodePaperCoordinateInactiveActiveScalarVarianceGapIntegrand
        (q := q) (R := R) γ d i h x yr| := by
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d i h x z0
  let m : ℝ := B - 1 / (q : ℝ)
  let sLabel :=
    ∑ a : LongCodePaperGaussianLabel q,
      (longCodePaperCoordinateGaussianLabelCoeff
        (q := q) (R := R) γ d i h a x z0) ^ (2 : ℕ)
  let sDisc :=
    longCodePaperCoordinateInactiveActiveSelectedCorrectedMassScalarVarianceLo
      (q := q) (R := R) γ d i h x yr
  have hsLabel_nonneg : 0 ≤ sLabel := by
    dsimp [sLabel]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsDisc_nonneg : 0 ≤ sDisc := by
    dsimp [sDisc, longCodePaperCoordinateInactiveActiveSelectedCorrectedMassScalarVarianceLo]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hscalar :=
    abs_longCodePaperScalarGaussianCubeProfile_sub_ge_three_mul_abs_mul_abs_sub
      m sDisc sLabel hsDisc_nonneg hsLabel_nonneg
  dsimp [longCodePaperScalarGaussianCubeProfile] at hscalar
  change
      3 * |m| * |sLabel - sDisc|
        ≤
      |(Gaussian.gaussianMean 1
            (fun y => |m + Real.sqrt sLabel * y 0| ^ (3 : ℕ))) -
          Gaussian.gaussianMean 1
            (fun y => |m + Real.sqrt sDisc * y 0| ^ (3 : ℕ))|
  simpa using hscalar

lemma longCodePaperCoordinateLabelRealVariance_sub_scalarVarianceLo_eq_discreteIm_sub_labelIm
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) :
    (∑ a : LongCodePaperGaussianLabel q,
      (longCodePaperCoordinateGaussianLabelCoeff
        (q := q) (R := R) γ d i h a x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)) ^ (2 : ℕ))
      -
      longCodePaperCoordinateInactiveActiveSelectedCorrectedMassScalarVarianceLo
        (q := q) (R := R) γ d i h x yr =
    longCodePaperCoordinateActiveDiscreteImSqMass
        (q := q) (R := R) γ d i h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)
      -
      longCodePaperCoordinateActiveLabelImSqMass
        (q := q) (R := R) γ d i h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr) := by
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr
  have hmass :
      (∑ a : LongCodePaperGaussianLabel q,
          (longCodePaperCoordinateGaussianLabelCoeff
            (q := q) (R := R) γ d i h a x z0) ^ (2 : ℕ))
        +
        longCodePaperCoordinateActiveLabelImSqMass
          (q := q) (R := R) γ d i h x z0
        =
      longCodePaperCoordinateActiveLabelNormSqMass
        (q := q) (R := R) γ d i h x z0 := by
    simpa [longCodePaperCoordinateActiveLabelNormSqMass] using
      sum_sq_longCodePaperCoordinateGaussianLabelCoeff_add_imSqMass_eq_sum_normSq
        (q := q) (R := R) γ d i h x z0
  have hdisc :
      longCodePaperCoordinateInactiveActiveSelectedCorrectedMassScalarVarianceLo
          (q := q) (R := R) γ d i h x yr
        +
        longCodePaperCoordinateActiveDiscreteImSqMass
          (q := q) (R := R) γ d i h x z0
        =
      longCodePaperCoordinateActiveLabelNormSqMass
        (q := q) (R := R) γ d i h x z0 := by
    dsimp [z0, longCodePaperCoordinateInactiveActiveSelectedCorrectedMassScalarVarianceLo]
    rw [← avg_sq_longCodePaperCoordinateDiscreteBlock_update_eq_sum_sq_realCoeff
      (q := q) (R := R) γ d i h x z0]
    exact
      avg_sq_longCodePaperCoordinateDiscreteBlock_update_add_activeDiscreteImSqMass_eq_activeLabelNormSqMass
        (q := q) (R := R) γ d i h x z0
  linarith

lemma three_mul_longCodePaperCoordinateInactiveBaseAbsDeviationDiscreteImWeightedIntegrand_le_abs_scalarVarianceGapIntegrand_add_three_mul_labelImWeightedIntegrand
    {q R : ℕ} [NeZero q]
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) :
    3 *
        longCodePaperCoordinateInactiveBaseAbsDeviationDiscreteImWeightedIntegrand
          (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
      ≤
    |longCodePaperCoordinateInactiveActiveScalarVarianceGapIntegrand
        (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr|
      +
      3 *
        longCodePaperCoordinateInactiveBaseAbsDeviationLabelImWeightedIntegrand
          (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr := by
  let γ : ℝ := mooPaperWolffGamma q
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr
  let Δ :=
    longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
      (q := q) (R := R) γ d i h x yr
  let Idisc :=
    longCodePaperCoordinateActiveDiscreteImSqMass
      (q := q) (R := R) γ d i h x z0
  let Ilabel :=
    longCodePaperCoordinateActiveLabelImSqMass
      (q := q) (R := R) γ d i h x z0
  let sLabel :=
    ∑ a : LongCodePaperGaussianLabel q,
      (longCodePaperCoordinateGaussianLabelCoeff
        (q := q) (R := R) γ d i h a x z0) ^ (2 : ℕ)
  let sDisc :=
    longCodePaperCoordinateInactiveActiveSelectedCorrectedMassScalarVarianceLo
      (q := q) (R := R) γ d i h x yr
  have hΔ_nonneg : 0 ≤ Δ := by
    dsimp [Δ]
    exact longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand_nonneg
      (q := q) (R := R) γ d i h x yr
  have hIlabel_nonneg : 0 ≤ Ilabel := by
    dsimp [Ilabel]
    exact longCodePaperCoordinateActiveLabelImSqMass_nonneg
      (q := q) (R := R) γ d i h x z0
  have hIdisc_nonneg : 0 ≤ Idisc := by
    dsimp [Idisc]
    exact longCodePaperCoordinateActiveDiscreteImSqMass_nonneg
      (q := q) (R := R) γ d i h x z0
  have hgap :
      3 * Δ * |sLabel - sDisc|
        ≤
      |longCodePaperCoordinateInactiveActiveScalarVarianceGapIntegrand
          (q := q) (R := R) γ d i h x yr| := by
    simpa [γ, Δ, sLabel, sDisc] using
      longCodePaperCoordinateInactiveActiveScalarVarianceGapIntegrand_abs_ge_three_mul_baseAbsDeviation_mul_abs_varianceDiff
        (q := q) (R := R) γ d i h x yr
  have hdiff :
      sLabel - sDisc = Idisc - Ilabel := by
    simpa [γ, z0, Idisc, Ilabel, sLabel, sDisc] using
      longCodePaperCoordinateLabelRealVariance_sub_scalarVarianceLo_eq_discreteIm_sub_labelIm
        (q := q) (R := R) γ d i h x yr
  have htri :
      Idisc ≤ |sLabel - sDisc| + Ilabel := by
    rw [hdiff]
    have hsub : Idisc - Ilabel ≤ |Idisc - Ilabel| := by
      exact le_abs_self (Idisc - Ilabel)
    linarith
  have hmul :
      3 * Δ * Idisc ≤ 3 * Δ * |sLabel - sDisc| + 3 * Δ * Ilabel := by
    nlinarith
  have hdisc_eq :
      3 *
          longCodePaperCoordinateInactiveBaseAbsDeviationDiscreteImWeightedIntegrand
            (q := q) (R := R) γ d i h x yr
        =
      3 * Δ * Idisc := by
    unfold longCodePaperCoordinateInactiveBaseAbsDeviationDiscreteImWeightedIntegrand
    dsimp [γ, z0, Δ, Idisc]
    ring
  have hlabel_eq :
      3 *
          longCodePaperCoordinateInactiveBaseAbsDeviationLabelImWeightedIntegrand
            (q := q) (R := R) γ d i h x yr
        =
      3 * Δ * Ilabel := by
    unfold longCodePaperCoordinateInactiveBaseAbsDeviationLabelImWeightedIntegrand
    dsimp [γ, z0, Δ, Ilabel]
    ring
  rw [hdisc_eq, hlabel_eq]
  linarith

/-- The exact mixed bridge below the scalar-variance gap: keep the scalar gap in absolute value
and retain the label-imaginary weighted term explicitly. -/
def MooUniformQaryPaperCoordinateInactiveActiveScalarVarianceGapAbsPlusThreeMulLabelImBridgeAtWolffGamma
    (q : ℕ) [NeZero q] : Prop :=
  ∀ d : ℕ, ∀ τ : ℝ,
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ i : Fin R,
        ∀ x : LongCodePoint q R,
          ∀ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
            3 *
                longCodePaperCoordinateInactiveBaseAbsDeviationDiscreteImWeightedIntegrand
                  (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
              ≤
            |longCodePaperCoordinateInactiveActiveScalarVarianceGapIntegrand
                (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr|
              +
              3 *
                longCodePaperCoordinateInactiveBaseAbsDeviationLabelImWeightedIntegrand
                  (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr

theorem
    mooUniformQaryPaperCoordinateInactiveActiveScalarVarianceGapAbsPlusThreeMulLabelImBridgeAtWolffGamma_true
    {q : ℕ} [NeZero q] :
    MooUniformQaryPaperCoordinateInactiveActiveScalarVarianceGapAbsPlusThreeMulLabelImBridgeAtWolffGamma
      q := by
  intro d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf i x yr
  exact
    three_mul_longCodePaperCoordinateInactiveBaseAbsDeviationDiscreteImWeightedIntegrand_le_abs_scalarVarianceGapIntegrand_add_three_mul_labelImWeightedIntegrand
      (q := q) (R := R) d i h x yr

end

end UniqueGames.ConstantRegime
