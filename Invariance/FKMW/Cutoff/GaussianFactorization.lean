import Slice.Harmonic.Gaussian.Measure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
open Finset

/-!
# Gaussian factorization for harmonic extensions

A step of the cutoff argument in the proof of the invariance theorem of
Filmus–Kindler–Mossel–Wimmer. The harmonic extension of a slice function is invariant under
constant shifts, so under the standard Gaussian product measure its value at `c • z` depends only
on the centered vector `z - (∑ j, z j / n)`, which is independent of the standardized sum
`S(z) = (∑ i, z i) / √n`. This yields the identity

`E[ψ(f(c z)) * φ(S(z))] = E[ψ(f(c z))] * E[φ(S(z))]`

(`gaussianMean_mul_prod_eq_mul_gaussianMean_mul_of_harmonic`).
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

namespace GaussianFactorization
open Slice

variable {n r : ℕ}

-- The standard Gaussian product measure on `Fin n → ℝ`.
local notation "γn" => (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

lemma hasGaussianLaw_eval (i : Fin n) : ProbabilityTheory.HasGaussianLaw (fun z : Fin n → ℝ => z i) γn := by
  -- `z i` has law `gaussianReal 0 1` under the product measure.
  have hmap : Measure.map (Function.eval i) γn = ProbabilityTheory.gaussianReal 0 1 := by
    simpa using (MeasureTheory.measurePreserving_eval (μ := fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) i).map_eq
  have : ProbabilityTheory.IsGaussian (Measure.map (Function.eval i) γn) := by
    simpa [hmap] using (by infer_instance : ProbabilityTheory.IsGaussian (ProbabilityTheory.gaussianReal 0 1))
  refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
  exact this

lemma hasGaussianLaw_id : ProbabilityTheory.HasGaussianLaw (id : (Fin n → ℝ) → (Fin n → ℝ)) γn := by
  classical
  -- Coordinates are independent and Gaussian under the product measure, hence the whole vector is Gaussian.
  have hindep :
      ProbabilityTheory.iIndepFun (fun i : Fin n => (fun z : Fin n → ℝ => z i)) γn := by
    simpa using
      (ProbabilityTheory.iIndepFun_pi
        (μ := fun _ : Fin n => (ProbabilityTheory.gaussianReal 0 1))
        (X := fun _ : Fin n => (id : ℝ → ℝ))
        (mX := fun _ => (aemeasurable_id : AEMeasurable (id : ℝ → ℝ) (ProbabilityTheory.gaussianReal 0 1))))
  have hcoords : ∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun z : Fin n → ℝ => z i) γn :=
    fun i => hasGaussianLaw_eval (n := n) i
  exact hindep.hasGaussianLaw hcoords

/-- The coordinate sum `z ↦ ∑ i, z i` as a continuous linear map. -/
def sumCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, (ContinuousLinearMap.proj i)

/-- The coordinate average `z ↦ (∑ i, z i) / n` as a continuous linear map. -/
def avgCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ((1 : ℝ) / (n : ℝ)) • sumCLM n

/-- The map sending `z` to the constant vector with every entry equal to the average of `z`. -/
def diagAvgCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi (fun _ : Fin n => avgCLM n)

/-- The centering map `z ↦ z - avg z`, subtracting the average from every coordinate. -/
def centerCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (ContinuousLinearMap.id ℝ (Fin n → ℝ)) - diagAvgCLM n

lemma centerCLM_apply (z : Fin n → ℝ) :
    centerCLM n z = fun i => z i - (∑ j : Fin n, z j) / (n : ℝ) := by
  classical
  funext i
  simp [centerCLM, diagAvgCLM, avgCLM, sumCLM, sub_eq_add_neg,
    div_eq_mul_inv, mul_comm]

/-- The standardized sum `z ↦ (∑ i, z i) / √n` as a continuous linear map. -/
def sumScaledCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ((1 : ℝ) / Real.sqrt (n : ℝ)) • sumCLM n

lemma sumScaledCLM_apply (z : Fin n → ℝ) :
    sumScaledCLM n z = (∑ i : Fin n, z i) / Real.sqrt (n : ℝ) := by
  classical
  simp [sumScaledCLM, sumCLM, div_eq_mul_inv, mul_comm]

lemma cov_eval_eq_zero_of_ne {i j : Fin n} (hij : i ≠ j) :
    cov[(fun z : Fin n → ℝ => z i), (fun z : Fin n → ℝ => z j); γn] = 0 := by
  classical
  have hindep :
      ProbabilityTheory.iIndepFun (fun i : Fin n => (fun z : Fin n → ℝ => z i)) γn := by
    simpa using
      (ProbabilityTheory.iIndepFun_pi
        (μ := fun _ : Fin n => (ProbabilityTheory.gaussianReal 0 1))
        (X := fun _ : Fin n => (id : ℝ → ℝ))
        (mX := fun _ => (aemeasurable_id : AEMeasurable (id : ℝ → ℝ) (ProbabilityTheory.gaussianReal 0 1))))
  have hIJ :
      ProbabilityTheory.IndepFun (fun z : Fin n → ℝ => z i) (fun z : Fin n → ℝ => z j) γn :=
    hindep.indepFun hij
  exact hIJ.covariance_eq_zero (hasGaussianLaw_eval (n := n) i).memLp_two (hasGaussianLaw_eval (n := n) j).memLp_two

/-- Each coordinate has the standard Gaussian law, so its variance, and hence its covariance with
itself, is one. -/
lemma cov_eval_eq_one (i : Fin n) :
    cov[(fun z : Fin n → ℝ => z i), (fun z : Fin n → ℝ => z i); γn] = 1 := by
  -- Reduce to `Var[z i] = 1` using the 1D Gaussian law of each coordinate.
  have hmap : Measure.map (Function.eval i) γn = ProbabilityTheory.gaussianReal 0 1 := by
    simpa using
      (MeasureTheory.measurePreserving_eval
        (μ := fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) i).map_eq
  have hVar : Var[(fun z : Fin n → ℝ => z i); γn] = 1 := by
    have hmeas : AEMeasurable (fun z : Fin n → ℝ => z i) γn := (measurable_pi_apply i).aemeasurable
    -- `Var[z i; γn] = Var[id; (γn.map eval i)]`.
    have := (variance_id_map (μ := γn) (X := fun z : Fin n → ℝ => z i) hmeas).symm
    have hVarMap : Var[id; Measure.map (fun z : Fin n → ℝ => z i) γn] = (1 : ℝ) := by
      simp [hmap]
    exact this.trans hVarMap
  have hmeas : AEMeasurable (fun z : Fin n → ℝ => z i) γn := (measurable_pi_apply i).aemeasurable
  simp [covariance_self (μ := γn) (X := fun z : Fin n → ℝ => z i) hmeas, hVar]

/-- The linear combination `z ↦ ∑ i, a i * z i` as a continuous linear map. -/
private def linCombCLM (a : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, (a i) • (ContinuousLinearMap.proj i)

private lemma linCombCLM_apply (a : Fin n → ℝ) (z : Fin n → ℝ) :
    linCombCLM (n := n) a z = ∑ i : Fin n, a i * z i := by
  classical
  simp [linCombCLM]

lemma cov_sumScaled_linComb (a : Fin n → ℝ) :
    cov[(fun z : Fin n → ℝ => sumScaledCLM n z), (fun z : Fin n → ℝ => ∑ i : Fin n, a i * z i); γn]
      = (1 / Real.sqrt (n : ℝ)) * (∑ i : Fin n, a i) := by
  classical
  -- Rewrite `sumScaled` as a constant multiple of the raw sum.
  have hscale :
      (fun z : Fin n → ℝ => sumScaledCLM n z)
        = fun z => (1 / Real.sqrt (n : ℝ)) * (∑ i : Fin n, z i) := by
    funext z
    simp [sumScaledCLM_apply (n := n), div_eq_mul_inv, mul_comm]
  rw [hscale,
    covariance_const_mul_left (μ := γn)
      (X := fun z : Fin n → ℝ => ∑ i : Fin n, z i)
      (Y := fun z : Fin n → ℝ => ∑ i : Fin n, a i * z i)
      (1 / Real.sqrt (n : ℝ))]
  -- Compute `cov[∑ z i, ∑ a i*z i]` by expanding to a double sum and using diagonal covariance.
  have hmemX : ∀ i : Fin n, MemLp (fun z : Fin n → ℝ => z i) 2 γn :=
    fun i => (hasGaussianLaw_eval (n := n) i).memLp_two
  have hmemY : ∀ i : Fin n, MemLp (fun z : Fin n → ℝ => a i * z i) 2 γn :=
    fun i => (hmemX i).const_mul (a i)
  have hcov :=
    (covariance_fun_sum_fun_sum
      (μ := γn)
      (X := fun i : Fin n => fun z : Fin n → ℝ => z i)
      (Y := fun i : Fin n => fun z : Fin n → ℝ => a i * z i)
      hmemX hmemY)
  have hsum :
      cov[(fun z : Fin n → ℝ => ∑ i : Fin n, z i), (fun z : Fin n → ℝ => ∑ i : Fin n, a i * z i); γn]
        = ∑ i : Fin n, a i := by
    -- `cov[z j, a i * z i] = a i * cov[z j, z i]`.
    have hcov' :
        cov[(fun z : Fin n → ℝ => ∑ i : Fin n, z i), (fun z : Fin n → ℝ => ∑ i : Fin n, a i * z i); γn]
          = ∑ j : Fin n, ∑ i : Fin n,
            a i * cov[(fun z : Fin n → ℝ => z j), (fun z : Fin n → ℝ => z i); γn] := by
      simpa [covariance_const_mul_right, mul_assoc] using hcov
    rw [hcov']
    -- For each fixed `j`, only the `i = j` summand survives.
    have : (∑ j : Fin n, ∑ i : Fin n,
            a i * cov[(fun z : Fin n → ℝ => z j), (fun z : Fin n → ℝ => z i); γn])
        = ∑ j : Fin n, a j := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      have : (∑ i : Fin n,
              a i * cov[(fun z : Fin n → ℝ => z j), (fun z : Fin n → ℝ => z i); γn]) = a j := by
        classical
        refine (Finset.sum_eq_single j ?_ ?_).trans ?_
        · intro i hi hij
          have : cov[(fun z : Fin n → ℝ => z j), (fun z : Fin n → ℝ => z i); γn] = 0 := by
            exact cov_eval_eq_zero_of_ne (n := n) (i := j) (j := i) (by simpa using hij.symm)
          simp [this]
        · intro hj'
          exact False.elim (hj' (Finset.mem_univ j))
        · simp [cov_eval_eq_one (n := n) j]
      simp [this]
    simp [this]
  simp [hsum]

/-!
The independence proof below uses the Gaussian inner-product criterion after mapping the
centered vector into `PiLp 2`. The coefficient-sum identity expresses orthogonality to the
constant direction and supplies the zero-covariance condition.
-/

lemma sum_center_coeff_eq_zero (y : Fin n → ℝ) :
    (∑ i : Fin n, (y i - (∑ j : Fin n, y j) / (n : ℝ))) = 0 := by
  classical
  by_cases hn : n = 0
  · subst hn
    simp
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    -- `∑ i, (y i - c) = (∑ i, y i) - n * c` and `n * (s/n) = s` for `n ≠ 0`.
    have hs :
        (∑ i : Fin n, (y i - (∑ j : Fin n, y j) / (n : ℝ)))
          = (∑ i : Fin n, y i) - (n : ℝ) * ((∑ j : Fin n, y j) / (n : ℝ)) := by
      calc
        (∑ i : Fin n, (y i - (∑ j : Fin n, y j) / (n : ℝ)))
            = (∑ i : Fin n, y i) - ∑ i : Fin n, (∑ j : Fin n, y j) / (n : ℝ) := by
              simp [Finset.sum_sub_distrib]
        _ = (∑ i : Fin n, y i) - (n : ℝ) * ((∑ j : Fin n, y j) / (n : ℝ)) := by
              simp [Finset.sum_const]
    rw [hs]
    have : (n : ℝ) * ((∑ j : Fin n, y j) / (n : ℝ)) = (n : ℝ) * (∑ j : Fin n, y j) / (n : ℝ) := by
      simp [mul_div_assoc]
    rw [this, mul_div_cancel_left₀ _ hn']
    ring

/-- The standardized sum `sumScaledCLM n`, viewed as a map into `Unit → ℝ` so that the
independence criterion for Gaussian families applies to it. -/
private def sumScaledVecCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Unit → ℝ) :=
  ContinuousLinearMap.pi fun _ : Unit => sumScaledCLM n

private lemma cov_sumScaled_centerCLM_coord (j : Fin n) :
    cov[(fun z : Fin n → ℝ => sumScaledCLM n z), (fun z : Fin n → ℝ => (centerCLM n z) j); γn] = 0 := by
  classical
  -- Write the `j`th centered coordinate as a linear combination with coefficient sum `0`,
  -- then apply `cov_sumScaled_linComb`.
  have hrepr :
      (fun z : Fin n → ℝ => (centerCLM n z) j)
        = fun z => ∑ i : Fin n, ((if i = j then (1 : ℝ) else 0) - (1 : ℝ) / (n : ℝ)) * z i := by
    funext z
    have : (centerCLM n z) j = z j - (∑ i : Fin n, z i) / (n : ℝ) := by
      simp [centerCLM_apply (n := n) z]
    have hsum :
        (∑ i : Fin n, ((if i = j then (1 : ℝ) else 0) - (1 : ℝ) / (n : ℝ)) * z i)
          = z j - (∑ i : Fin n, z i) / (n : ℝ) := by
      calc
        (∑ i : Fin n, ((if i = j then (1 : ℝ) else 0) - (1 : ℝ) / (n : ℝ)) * z i)
            = (∑ i : Fin n, (if i = j then (1 : ℝ) else 0) * z i)
                - ((1 : ℝ) / (n : ℝ)) * (∑ i : Fin n, z i) := by
                  simp [Finset.sum_sub_distrib, sub_mul, Finset.mul_sum]
        _ = z j - (∑ i : Fin n, z i) / (n : ℝ) := by
              simp [div_eq_mul_inv, mul_comm]
    rw [this]
    simpa using hsum.symm
  have hsum0 :
      (∑ i : Fin n, ((if i = j then (1 : ℝ) else 0) - (1 : ℝ) / (n : ℝ))) = 0 := by
    -- This is the generic identity `∑ i, (y i - (∑ j, y j)/n) = 0`, instantiated at the indicator `y = 1_{i=j}`.
    simpa using
      (sum_center_coeff_eq_zero (n := n) (y := fun i : Fin n => if i = j then (1 : ℝ) else 0))
  have haSum : (∑ i : Fin n, ((if i = j then (1 : ℝ) else 0) - (1 : ℝ) / (n : ℝ))) = 0 := hsum0
  have hcov :=
    (cov_sumScaled_linComb (n := n)
      (a := fun i : Fin n => (if i = j then (1 : ℝ) else 0) - (1 : ℝ) / (n : ℝ)))
  rw [hrepr]
  refine hcov.trans ?_
  rw [haSum]
  simp

/-- Under the standard Gaussian measure, the standardized sum `(∑ i, z i) / √n` is independent of
the centered vector `centerCLM n z`. -/
lemma indep_sumScaled_center :
    ProbabilityTheory.IndepFun (fun z : Fin n → ℝ => sumScaledCLM n z) (fun z => centerCLM n z) γn := by
  classical
  -- Use `HasGaussianLaw.indepFun_of_covariance_eval` with a singleton index for the sum direction.
  have hid : ProbabilityTheory.HasGaussianLaw (id : (Fin n → ℝ) → (Fin n → ℝ)) γn :=
    hasGaussianLaw_id (n := n)
  have hXY :
      ProbabilityTheory.HasGaussianLaw
        (fun z : Fin n → ℝ => (sumScaledVecCLM n z, centerCLM n z)) γn := by
    exact hid.map ((sumScaledVecCLM n).prod (centerCLM n))
  have hindVec :
      ProbabilityTheory.IndepFun (fun z : Fin n → ℝ => sumScaledVecCLM n z) (fun z => centerCLM n z) γn := by
    -- Apply the covariance criterion on coordinates (singleton `ι = Unit`).
    have hindFam :
        (fun z : Fin n → ℝ => fun _ : Unit => sumScaledCLM n z) ⟂ᵢ[γn]
          (fun z : Fin n → ℝ => fun j : Fin n => (centerCLM n z) j) := by
      refine ProbabilityTheory.HasGaussianLaw.indepFun_of_covariance_eval
        (X := fun _ : Unit => fun z : Fin n → ℝ => sumScaledCLM n z)
        (Y := fun j : Fin n => fun z : Fin n → ℝ => (centerCLM n z) j) ?_ ?_
      · -- Joint Gaussianity of the pair of families.
        simpa [sumScaledVecCLM] using hXY
      · intro _ j
        exact cov_sumScaled_centerCLM_coord (n := n) j
    simpa [sumScaledVecCLM] using hindFam
  -- Convert from the `Unit → ℝ` representation back to the scalar `sumScaledCLM`.
  have hmeas : Measurable (fun f : Unit → ℝ => f ()) := by
    simpa using (measurable_pi_apply (()))
  have hind' :
      (fun z : Fin n → ℝ => (sumScaledVecCLM n z) ()) ⟂ᵢ[γn] (fun z : Fin n → ℝ => (centerCLM n z)) := by
    -- `φ, ψ` are passed explicitly to avoid typeclass ambiguity.
    simpa [Function.comp_def] using
      (ProbabilityTheory.IndepFun.comp (μ := γn)
        (f := fun z : Fin n → ℝ => sumScaledVecCLM n z)
        (g := fun z : Fin n → ℝ => centerCLM n z)
        (φ := fun f : Unit → ℝ => f ())
        (ψ := fun x : Fin n → ℝ => x)
        hindVec hmeas measurable_id)
  simpa [sumScaledVecCLM] using hind'

/-- The harmonic extension is invariant under constant shifts, so `f̃(c z)` depends only on the
centered vector: `f̃(c z) = f̃(c · centerCLM n z)`. -/
lemma harmonicExtension_eq_harmonicExtension_centerCLM (f : Slice n r → ℝ) (c : ℝ) (z : Fin n → ℝ) :
    harmonicExtension f (fun i => c * z i) =
      harmonicExtension f (fun i => c * (centerCLM n z) i) := by
  classical
  -- Let `x` be the centered/scaled vector; then `c*z = x + const` and harmonicity kills the shift.
  set x : Fin n → ℝ := fun i => c * (centerCLM n z) i
  have hx :
      (fun i => x i + c * (∑ j : Fin n, z j) / (n : ℝ)) = fun i => c * z i := by
    funext i
    have h :
        c * (z i - (∑ j : Fin n, z j) / (n : ℝ)) + c * (∑ j : Fin n, z j) / (n : ℝ) = c * z i := by
      ring
    simpa [x, centerCLM_apply (n := n) z, mul_add, mul_sub, sub_eq_add_neg] using h
  have hshift :=
    MultilinearPoly.harmonicExtension_shift_invariant (f := f) (x := x)
      (c := c * (∑ j : Fin n, z j) / (n : ℝ))
  simpa [hx, x] using hshift

/-- Gaussian factorization: for measurable `ψ` and `φ`, the Gaussian expectation of
`ψ(f̃(c z)) · φ((∑ i, z i) / √n)` is the product of the two expectations, where `f̃` is the
harmonic extension of the slice function `f`. -/
lemma gaussianMean_mul_prod_eq_mul_gaussianMean_mul_of_harmonic
    (f : Slice n r → ℝ) (c : ℝ) {ψ φ : ℝ → ℝ} (hψ : Measurable ψ) (hφ : Measurable φ) :
    Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
        ψ (harmonicExtension (n := n) (r := r) f (fun i => c * z i)) *
          φ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) =
      Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
        ψ (harmonicExtension (n := n) (r := r) f (fun i => c * z i))) *
        Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
          φ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) := by
  classical
  have hsumScaled : (fun z : Fin n → ℝ => φ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) =
      fun z : Fin n → ℝ => φ (sumScaledCLM n z) := by
    funext z
    simp [sumScaledCLM_apply (n := n) z]
  -- Rewrite the harmonic extension to depend only on the centered part.
  have hcenter :
      (fun z : Fin n → ℝ => ψ (harmonicExtension f (fun i => c * z i))) =
        fun z : Fin n → ℝ => ψ (harmonicExtension f (fun i => c * (centerCLM n z) i)) := by
    funext z
    simp [harmonicExtension_eq_harmonicExtension_centerCLM (n := n) (r := r) (f := f) (c := c) z]
  -- Independence: `sumScaledCLM` is independent from `centerCLM`, hence also from any measurable function of `centerCLM`.
  have hind0 := indep_sumScaled_center (n := n)
  have hmeasX0 : Measurable (fun x : Fin n → ℝ => ψ (harmonicExtension f (fun i => c * x i))) := by
    have hcontHE : Continuous (harmonicExtension f) := _root_.Slice.MultilinearPoly.harmonicExtension_continuous f
    have hcontScale : Continuous (fun x : Fin n → ℝ => fun i => c * x i) := by
      refine continuous_pi ?_
      intro i
      exact continuous_const.mul (continuous_apply i)
    have hmeasInner : Measurable (fun x : Fin n → ℝ => harmonicExtension f (fun i => c * x i)) :=
      (hcontHE.comp hcontScale).measurable
    exact hψ.comp hmeasInner
  have hind :
      ProbabilityTheory.IndepFun
        (fun z : Fin n → ℝ => ψ (harmonicExtension f (fun i => c * (centerCLM n z) i)))
        (fun z : Fin n → ℝ => φ (sumScaledCLM n z)) γn := by
    have hind' :
        ProbabilityTheory.IndepFun
          (fun z : Fin n → ℝ => φ (sumScaledCLM n z))
          (fun z : Fin n → ℝ => ψ (harmonicExtension f (fun i => c * (centerCLM n z) i))) γn := by
      simpa [Function.comp_def] using
        (ProbabilityTheory.IndepFun.comp (μ := γn)
          (f := fun z : Fin n → ℝ => sumScaledCLM n z)
          (g := fun z : Fin n → ℝ => centerCLM n z)
          (φ := φ)
          (ψ := fun x : Fin n → ℝ => ψ (harmonicExtension f (fun i => c * x i)))
          hind0 hφ hmeasX0)
    exact hind'.symm
  -- Convert the statement to integrals (`gaussianMean` is an integral over `γn`).
  have hmul :
      (∫ z : Fin n → ℝ,
          (ψ (harmonicExtension f (fun i => c * (centerCLM n z) i))) *
            (φ (sumScaledCLM n z)) ∂γn)
        =
      (∫ z : Fin n → ℝ, (ψ (harmonicExtension f (fun i => c * (centerCLM n z) i))) ∂γn) *
      (∫ z : Fin n → ℝ, (φ (sumScaledCLM n z)) ∂γn) := by
    have hX : AEStronglyMeasurable
        (fun z : Fin n → ℝ => ψ (harmonicExtension f (fun i => c * (centerCLM n z) i))) γn := by
      have hmeasCenter : Measurable (fun z : Fin n → ℝ => centerCLM n z) := (centerCLM n).measurable
      exact (hmeasX0.comp hmeasCenter).aestronglyMeasurable
    have hY : AEStronglyMeasurable (fun z : Fin n → ℝ => φ (sumScaledCLM n z)) γn := by
      exact ((hφ.comp (sumScaledCLM n).measurable)).aestronglyMeasurable
    simpa [mul_assoc] using (ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral (μ := γn) hind hX hY)
  -- Transfer the factorization back to the uncentered integrand using `hcenter`.
  have hmul' :
      (∫ z : Fin n → ℝ,
          (ψ (harmonicExtension f (fun i => c * z i))) *
            (φ (sumScaledCLM n z)) ∂γn)
        =
      (∫ z : Fin n → ℝ, (ψ (harmonicExtension f (fun i => c * z i))) ∂γn) *
        (∫ z : Fin n → ℝ, (φ (sumScaledCLM n z)) ∂γn) := by
    have hcenter_point (z : Fin n → ℝ) :
        ψ (harmonicExtension f (fun i => c * z i)) =
          ψ (harmonicExtension f (fun i => c * (centerCLM n z) i)) := by
      simpa using congrArg (fun g : (Fin n → ℝ) → ℝ => g z) hcenter
    calc
      (∫ z : Fin n → ℝ,
          (ψ (harmonicExtension f (fun i => c * z i))) *
            (φ (sumScaledCLM n z)) ∂γn)
          =
        ∫ z : Fin n → ℝ,
          (ψ (harmonicExtension f (fun i => c * (centerCLM n z) i))) *
            (φ (sumScaledCLM n z)) ∂γn := by
          refine integral_congr_ae ?_
          filter_upwards with z
          simp [hcenter_point z]
      _ =
        (∫ z : Fin n → ℝ, (ψ (harmonicExtension f (fun i => c * (centerCLM n z) i))) ∂γn) *
          (∫ z : Fin n → ℝ, (φ (sumScaledCLM n z)) ∂γn) := by
          simpa using hmul
      _ =
        (∫ z : Fin n → ℝ, (ψ (harmonicExtension f (fun i => c * z i))) ∂γn) *
          (∫ z : Fin n → ℝ, (φ (sumScaledCLM n z)) ∂γn) := by
          congr 1
          · refine integral_congr_ae ?_
            filter_upwards with z
            simp [hcenter_point z]
  simp [Gaussian.gaussianMean, sumScaledCLM_apply (n := n)] at hmul' ⊢
  exact hmul'

/-!
The factorization follows from `indep_sumScaled_center`: the standardized
Gaussian sum is independent of the centered vector. Harmonic shift-invariance makes
`harmonicExtension f (c * z)` a function of that centered vector, yielding
`gaussianMean_mul_prod_eq_mul_gaussianMean_mul_of_harmonic` above for measurable `ψ` and `φ`.
-/

end GaussianFactorization

end

end

end Invariance.FKMW
