import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.Basic.ENNReal.Holder

/-!
# Integrability from `L²` and `L⁴` bounds

Measure-theory helpers for the hypercontractive `2 → 4` estimates used in the invariance principle
of Filmus–Kindler–Mossel–Wimmer, *Invariance Principle on the Slice* (CCC 2016). On a finite
measure space, for a.e. strongly measurable real functions:
1. if `f²` is integrable then `f` is integrable (`integrable_of_integrable_sq`);
2. if `f²` and `g²` are integrable then `f * g` is integrable, by Hölder's inequality
   (`integrable_mul_of_integrable_sq`);
3. if `f⁴` is integrable then `f²` is integrable (`integrable_pow_two_of_integrable_pow_four`).
-/

open scoped BigOperators

namespace MeasureTheory

open ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

lemma isFiniteMeasure_of_isProbabilityMeasure (μ : Measure α) [IsProbabilityMeasure μ] :
    IsFiniteMeasure μ := by
  classical
  refine ⟨?_⟩
  -- `μ univ = 1`, so it is finite.
  have : (μ Set.univ) < (⊤ : ENNReal) := by
    simp [measure_univ]
  simp

lemma integrable_of_integrable_sq [IsFiniteMeasure μ] {f : α → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hf_sq : Integrable (fun x => f x ^ (2 : ℕ)) μ) :
    Integrable f μ := by
  have hf_memLp : MemLp f (2 : ENNReal) μ :=
    (memLp_two_iff_integrable_sq hf_meas).2 hf_sq
  -- `MemLp` with exponent `2` implies integrable on finite measures.
  exact MemLp.integrable (μ := μ) (q := (2 : ENNReal)) (by norm_num) hf_memLp

lemma integrable_mul_of_integrable_sq [IsFiniteMeasure μ] {f g : α → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf_sq : Integrable (fun x => f x ^ (2 : ℕ)) μ) (hg_sq : Integrable (fun x => g x ^ (2 : ℕ)) μ) :
    Integrable (fun x => f x * g x) μ := by
  have hf_memLp : MemLp f (2 : ENNReal) μ :=
    (memLp_two_iff_integrable_sq hf_meas).2 hf_sq
  have hg_memLp : MemLp g (2 : ENNReal) μ :=
    (memLp_two_iff_integrable_sq hg_meas).2 hg_sq
  have : HolderTriple (2 : ENNReal) (2 : ENNReal) (1 : ENNReal) := by
    infer_instance
  have hfg_memLp : MemLp (fun x => g x * f x) (1 : ENNReal) μ :=
    MemLp.fun_mul (μ := μ) (f := f) (φ := g) (q := (2 : ENNReal)) (p := (2 : ENNReal)) (r := (1 : ENNReal))
      hg_memLp hf_memLp
  have hgf_int : Integrable (fun x => g x * f x) μ :=
    MemLp.integrable (μ := μ) (q := (1 : ENNReal)) (by simp) hfg_memLp
  simpa [mul_comm] using hgf_int

lemma integrable_pow_two_of_integrable_pow_four [IsFiniteMeasure μ] {f : α → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hf4 : Integrable (fun x => f x ^ (4 : ℕ)) μ) :
    Integrable (fun x => f x ^ (2 : ℕ)) μ := by
  -- `|f|^2 ≤ 1 + |f|^4` pointwise, and the RHS is integrable.
  have h1 : Integrable (fun _ : α => (1 : ℝ)) μ := integrable_const 1
  have hsum : Integrable (fun x => (1 : ℝ) + (f x) ^ (4 : ℕ)) μ := h1.add hf4
  have hf2_meas : AEStronglyMeasurable (fun x => (f x) ^ (2 : ℕ)) μ :=
    hf_meas.pow 2
  refine Integrable.mono' hsum hf2_meas ?_
  filter_upwards with x
  -- `0 ≤ f^2` and `f^2 ≤ 1 + f^4`.
  have hnonneg : 0 ≤ (f x) ^ (2 : ℕ) := by positivity
  have hle : (f x) ^ (2 : ℕ) ≤ (1 : ℝ) + (f x) ^ (4 : ℕ) := by
    -- Let `t = (f x)^2`; then `t ≤ 1 + t^2`.
    have ht : (f x) ^ (2 : ℕ) ≤ 1 + ((f x) ^ (2 : ℕ)) ^ (2 : ℕ) := by
      nlinarith
    have hpow : ((f x) ^ (2 : ℕ)) ^ (2 : ℕ) = (f x) ^ (4 : ℕ) := by
      simpa using (pow_mul (f x) 2 2).symm
    simpa [hpow, add_comm, add_left_comm, add_assoc] using ht
  simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hle

end MeasureTheory
