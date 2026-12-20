import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Functions with all finite moments

On a finite measure space, functions that belong to every finite `Lᵖ` form an algebra under
pointwise operations. Hölder's inequality proves closure under multiplication.
-/
namespace MeasureTheory

open scoped ENNReal

variable {α 𝕜 : Type*} [MeasurableSpace α] [NormedField 𝕜]

/-- The algebra of functions with all finite moments on a finite measure space. -/
def finiteMomentSubalgebra (μ : Measure α) [IsFiniteMeasure μ] :
    Subalgebra 𝕜 (α → 𝕜) where
  carrier := {f | ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp f p μ}
  zero_mem' := fun _ _ => memLp_const 0
  one_mem' := fun _ _ => memLp_const 1
  add_mem' := fun hf hg p hp => MemLp.add (hf p hp) (hg p hp)
  mul_mem' := by
    intro f g hf hg p hp
    by_cases hzero : p = 0
    · subst p
      refine memLp_zero_iff.mpr ⟨(hf 0 (by simp)).aestronglyMeasurable.mul
          (hg 0 (by simp)).aestronglyMeasurable, ?_⟩
      refine lt_of_le_of_lt (measure_mono ?_) (memLp_zero_iff.mp (hf 0 (by simp))).2
      intro x hx
      simp only [Function.mem_support, Pi.mul_apply, enorm_mul] at hx ⊢
      intro h0
      exact hx (by simp [h0])
    let : ENNReal.HolderTriple (2 * p) (2 * p) p := by
      constructor
      rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr hzero),
        ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    have hfinite : 2 * p ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hp
    exact (hf (2 * p) hfinite).mul (hg (2 * p) hfinite)
  algebraMap_mem' := fun c _ _ => memLp_const c

/-- Evaluating a multivariate polynomial at functions with all finite moments preserves the
finite-moment property. -/
theorem eval_mem_finiteMomentSubalgebra {ι : Type*} {μ : Measure α} [IsFiniteMeasure μ]
    {f : ι → α → 𝕜} (hf : ∀ i, f i ∈ finiteMomentSubalgebra μ) (P : MvPolynomial ι 𝕜) :
    (fun x => P.eval (fun i => f i x)) ∈ finiteMomentSubalgebra μ := by
  let F : ι → finiteMomentSubalgebra (𝕜 := 𝕜) μ := fun i => ⟨f i, hf i⟩
  let P' := MvPolynomial.aeval F P
  have h : (↑P' : α → 𝕜) = fun x => P.eval (fun i => f i x) := by
    ext x
    change ((Pi.evalAlgHom 𝕜 (fun _ : α => 𝕜) x).comp
      (finiteMomentSubalgebra μ).val) (MvPolynomial.aeval F P) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp [F, MvPolynomial.aeval_def]
  rw [← h]
  exact P'.property

end MeasureTheory
