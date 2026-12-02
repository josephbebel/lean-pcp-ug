import Boolean.Polynomial.LindebergSwapProduct
import Invariance.FKMW.CubeGaussian.Swap.IndepComplement
open Finset

/-!
# The single-swap bound for product test functions

This file specializes the Lindeberg single-swap bound for products,
`Lindeberg.singleSwap_bound_poly_prod`, to the hybrid step `s → insert k s` of the cube-to-Gaussian
telescope on the common product space `Ω n`, for test functions
`ψ (poly1.eval ·) * χ (poly2.eval ·)`. As in `Invariance.FKMW.CubeGaussian.Swap.Smooth`, the moment
and integrability conditions are hypotheses here; they are proved in
`Invariance.FKMW.CubeGaussian.Swap.SmoothProdMoments`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian
open Boolean

variable {n : ℕ}

/-- Adding `k` to the replaced coordinates leaves the tuple outside `k` unchanged. -/
lemma replaceOn_insert_complementTuple {Sample : Type*} {Result : Type*}
    (x y : Fin n → Sample → ℝ) (s : Finset (Fin n)) (k : Fin n)
    (H : (↥(Finset.univ.erase k) → ℝ) → Result) :
    (fun ω => H (fun i : ↥(Finset.univ.erase k) =>
      LindebergTelescope.replaceOn x y (insert k s) i ω)) =
    fun ω => H (fun i : ↥(Finset.univ.erase k) =>
      LindebergTelescope.replaceOn x y s i ω) := by
  funext ω
  apply congrArg H
  funext i
  have hik := (Finset.mem_erase.mp i.property).1
  simp only [LindebergTelescope.replaceOn, Finset.mem_insert, hik, false_or]

set_option maxHeartbeats 300000 in
/-- The single-swap bound for products: for `k ∉ s`, `C³` functions `ψ, χ` with
`|ψ^{(j)}| ≤ Aψj` (`j ≤ 2`), `|ψ'''| ≤ Mψ` (likewise for `χ`), mean-zero unit-variance swapped
coordinates and the listed integrability conditions, swapping coordinate `k` of
`Z_s = replaceOn (X n p0) (Y n) s` to Gaussian changes `E[ψ(poly1(Z_s)) χ(poly2(Z_s))]` by at most
`1/6` times the expectation of
`(Mψ Aχ0 |B₁|³ + 3 Aψ2 Aχ1 |B₁|² |B₂| + 3 Aψ1 Aχ2 |B₁| |B₂|² + Aψ0 Mχ |B₂|³) ·
(|Z_s(k)|³ + |Z_{insert k s}(k)|³)`, where `Bᵢ = polySplitB polyᵢ k (Z_s)`. -/
theorem singleSwap_bound_poly_prod_replaceOn
    (p0 : ℝ) (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1)
    (poly1 poly2 : MultilinearPoly n) (k : Fin n) (s : Finset (Fin n)) (hk : k ∉ s)
    {ψ χ : ℝ → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (hχ : ContDiff ℝ 3 χ)
    (Aψ0 Aψ1 Aψ2 Mψ : ℝ)
    (hψ0 : ∀ t, |ψ t| ≤ Aψ0)
    (hψ1 : ∀ t, |deriv ψ t| ≤ Aψ1)
    (hψ2 : ∀ t, |iteratedDeriv 2 ψ t| ≤ Aψ2)
    (hψ3 : ∀ t, |iteratedDeriv 3 ψ t| ≤ Mψ)
    (Aχ0 Aχ1 Aχ2 Mχ : ℝ)
    (hχ0 : ∀ t, |χ t| ≤ Aχ0)
    (hχ1 : ∀ t, |deriv χ t| ≤ Aχ1)
    (hχ2 : ∀ t, |iteratedDeriv 2 χ t| ≤ Aχ2)
    (hχ3 : ∀ t, |iteratedDeriv 3 χ t| ≤ Mχ)
    -- Moment hypotheses for the swapped coordinate:
    (hx1 : ∫ ω, (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ∂(μΩ (n := n) p0) = 0)
    (hy1 : ∫ ω, (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) ∂(μΩ (n := n) p0) = 0)
    (hx2 : ∫ ω, (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ 2 ∂(μΩ (n := n) p0) = 1)
    (hy2 : ∫ ω, (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) ^ 2 ∂(μΩ (n := n) p0) = 1)
    -- Integrability hypotheses required by `singleSwap_bound_poly_prod`:
    (h_int_rhs : Integrable (fun ω =>
      (((Mψ * Aχ0) *
              (|Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) +
            (3 * Aψ2 * Aχ1) *
                (|Lindeberg.polySplitB poly1 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) *
                  |Lindeberg.polySplitB poly2 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| +
            (3 * Aψ1 * Aχ2) *
                |Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| *
                  (|Lindeberg.polySplitB poly2 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) +
            (Aψ0 * Mχ) *
              (|Lindeberg.polySplitB poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))) *
            ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
              (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)))))
        (μΩ (n := n) p0))
    (h_int_linX : Integrable (fun ω =>
      ((deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            Lindeberg.polySplitB poly1 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
          χ (Lindeberg.polySplitA poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) +
        ψ (Lindeberg.polySplitA poly1 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
          (deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            Lindeberg.polySplitB poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))) *
        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) (μΩ (n := n) p0))
    (h_int_linY : Integrable (fun ω =>
      ((deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            Lindeberg.polySplitB poly1 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
          χ (Lindeberg.polySplitA poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) +
        ψ (Lindeberg.polySplitA poly1 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
          (deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            Lindeberg.polySplitB poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))) *
        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) (μΩ (n := n) p0))
    (h_int_quadX : Integrable (fun ω =>
      ((iteratedDeriv 2 ψ (Lindeberg.polySplitA poly1 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            (Lindeberg.polySplitB poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ 2) *
          χ (Lindeberg.polySplitA poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) +
        (2 : ℝ) *
            (deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                Lindeberg.polySplitB poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
              (deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                Lindeberg.polySplitB poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) +
        ψ (Lindeberg.polySplitA poly1 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
          (iteratedDeriv 2 χ (Lindeberg.polySplitA poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            (Lindeberg.polySplitB poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ 2)) *
        (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ 2 / 2) (μΩ (n := n) p0))
    (h_int_quadY : Integrable (fun ω =>
      ((iteratedDeriv 2 ψ (Lindeberg.polySplitA poly1 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            (Lindeberg.polySplitB poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ 2) *
          χ (Lindeberg.polySplitA poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) +
        (2 : ℝ) *
            (deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                Lindeberg.polySplitB poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
              (deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                Lindeberg.polySplitB poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) +
        ψ (Lindeberg.polySplitA poly1 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
          (iteratedDeriv 2 χ (Lindeberg.polySplitA poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            (Lindeberg.polySplitB poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ 2)) *
        (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) ^ 2 / 2) (μΩ (n := n) p0)) :
    |∫ ω, (ψ (poly1.eval (fun i =>
            (fun j => if j = k then
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) j ω
              else
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i)) *
          χ (poly2.eval (fun i =>
            (fun j => if j = k then
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) j ω
              else
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i))) ∂(μΩ (n := n) p0)
        - ∫ ω, (ψ (poly1.eval (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            χ (poly2.eval (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))) ∂(μΩ (n := n) p0)|
      ≤
        (1 / 6) *
          ∫ ω,
            ((Mψ * Aχ0) *
                (|Lindeberg.polySplitB poly1 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) +
              (3 * Aψ2 * Aχ1) *
                  (|Lindeberg.polySplitB poly1 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) *
                    |Lindeberg.polySplitB poly2 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| +
              (3 * Aψ1 * Aχ2) *
                  |Lindeberg.polySplitB poly1 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| *
                    (|Lindeberg.polySplitB poly2 k (fun i =>
                          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) +
              (Aψ0 * Mχ) *
                (|Lindeberg.polySplitB poly2 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))) *
              ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)))
            ∂(μΩ (n := n) p0) := by
  classical
  have : IsProbabilityMeasure (μΩ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) hp0 hp1

  -- Off `k`, the hybrids for `s` and `insert k s` agree.
  have hxy : ∀ i, i ≠ k →
      (fun j ω => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i =
        (fun j ω => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) j ω) i := by
    intro i hik
    funext ω
    have : (i ∈ insert k s) = (i ∈ s) := by
      by_cases hi : i = k
      · cases (hik hi)
      · simp [hi]
    by_cases hi : i ∈ s
    · have hi' : i ∈ insert k s := by simpa [this] using hi
      simp [LindebergTelescope.replaceOn, hi, hi', Y]
    · have hi' : i ∉ insert k s := by simpa [this] using hi
      simp [LindebergTelescope.replaceOn, hi, hi', X]

  -- Measurability of coordinate maps.
  have hx_meas :
      ∀ i : Fin n,
        AEStronglyMeasurable
          (fun ω : Ω n => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)
          (μΩ (n := n) p0) := by
    intro i
    by_cases hi : i ∈ s
    · have hm : Measurable (fun ω : Ω n => (ω i).2) := measurable_snd.comp (measurable_pi_apply i)
      simpa [LindebergTelescope.replaceOn, hi, Y] using hm.aestronglyMeasurable
    · have hstd : Measurable (stdBool p0) := by
        classical
        exact measurable_of_finite (stdBool p0)
      have hm : Measurable (fun ω : Ω n => stdBool p0 (ω i).1) :=
        hstd.comp (measurable_fst.comp (measurable_pi_apply i))
      simpa [LindebergTelescope.replaceOn, hi, X, Y] using hm.aestronglyMeasurable
  have hy_meas :
      AEStronglyMeasurable
        (fun ω : Ω n => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω)
        (μΩ (n := n) p0) := by
    have hk_mem : k ∈ insert k s := by simp
    have hm : Measurable (fun ω : Ω n => (ω k).2) := measurable_snd.comp (measurable_pi_apply k)
    simpa [LindebergTelescope.replaceOn, hk_mem, Y] using hm.aestronglyMeasurable

  -- Independence for `x k` and `y k` against the joint coefficient tuple.
  let T : Finset (Fin n) := Finset.univ.erase k
  let i0 : ({k} : Finset (Fin n)) := ⟨k, Finset.mem_singleton_self k⟩
  let extend0 : (T → ℝ) → (Fin n → ℝ) :=
    fun t i => if hi : i = k then 0 else t ⟨i, by
      have : i ∈ T := by simp [T, Finset.mem_erase, hi]
      exact this⟩
  let H : (T → ℝ) → ℝ × ℝ × ℝ × ℝ :=
    fun t =>
      (Lindeberg.polySplitA poly1 k (extend0 t),
        Lindeberg.polySplitB poly1 k (extend0 t),
        Lindeberg.polySplitA poly2 k (extend0 t),
        Lindeberg.polySplitB poly2 k (extend0 t))

  have hH : Measurable H := by
    classical
    have hcoord : ∀ i : Fin n, Measurable fun t : T → ℝ => extend0 t i := by
      intro i
      by_cases hi : i = k
      · subst hi; simp [extend0]
      · let iT : T := ⟨i, by
          have : i ∈ T := by simp [T, Finset.mem_erase, hi]
          exact this⟩
        have : Measurable (fun t : T → ℝ => t iT) := by
          simpa using (measurable_pi_apply iT)
        simpa [extend0, hi] using this
    have hA (poly : MultilinearPoly n) :
        Measurable (fun t : T → ℝ => Lindeberg.polySplitA poly k (extend0 t)) := by
      classical
      unfold Lindeberg.polySplitA
      simpa using
        (Finset.measurable_fun_sum (s := (Finset.univ : Finset (Finset (Fin n))))
          (f := fun S : Finset (Fin n) =>
            fun t : T → ℝ =>
              (if k ∈ S then 0 else poly.coeff S) * ∏ i ∈ S, (extend0 t) i)
          (by
            intro S hS
            have hprod :
                Measurable (fun t : T → ℝ => ∏ i ∈ S, (extend0 t) i) := by
              refine Finset.measurable_prod S (fun i _hiS => hcoord i)
            have hconst : Measurable (fun _ : T → ℝ => (if k ∈ S then 0 else poly.coeff S)) := measurable_const
            simpa [Pi.mul_def, ite_mul, zero_mul, mul_ite, mul_zero, mul_assoc] using hconst.mul hprod))
    have hB (poly : MultilinearPoly n) :
        Measurable (fun t : T → ℝ => Lindeberg.polySplitB poly k (extend0 t)) := by
      classical
      unfold Lindeberg.polySplitB
      simpa using
        (Finset.measurable_fun_sum (s := (Finset.univ : Finset (Finset (Fin n))))
          (f := fun S : Finset (Fin n) =>
            fun t : T → ℝ =>
              (if k ∈ S then poly.coeff S else 0) * ∏ i ∈ S.erase k, (extend0 t) i)
          (by
            intro S hS
            have hprod :
                Measurable (fun t : T → ℝ => ∏ i ∈ S.erase k, (extend0 t) i) := by
              refine Finset.measurable_prod (S.erase k) (fun i _hiS => hcoord i)
            have hconst : Measurable (fun _ : T → ℝ => (if k ∈ S then poly.coeff S else 0)) := measurable_const
            simpa [Pi.mul_def, ite_mul, zero_mul, mul_ite, mul_zero, mul_assoc] using hconst.mul hprod))
    -- Assemble as a 4-tuple.
    have h1 : Measurable (fun t : T → ℝ => (Lindeberg.polySplitA poly1 k (extend0 t),
        Lindeberg.polySplitB poly1 k (extend0 t))) := (hA poly1).prodMk (hB poly1)
    have h2 : Measurable (fun t : T → ℝ => (Lindeberg.polySplitA poly2 k (extend0 t),
        Lindeberg.polySplitB poly2 k (extend0 t))) := (hA poly2).prodMk (hB poly2)
    -- Convert pair-of-pairs to the right-associated 4-tuple used by `H`.
    have hpair : Measurable (fun t : T → ℝ =>
        ((Lindeberg.polySplitA poly1 k (extend0 t),
            Lindeberg.polySplitB poly1 k (extend0 t)),
          (Lindeberg.polySplitA poly2 k (extend0 t),
            Lindeberg.polySplitB poly2 k (extend0 t)))) := h1.prodMk h2
    have hreshape : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => (q.1.1, q.1.2, q.2.1, q.2.2)) := by
      -- products of continuous projections are measurable
      exact (measurable_fst.fst).prodMk
        ((measurable_fst.snd).prodMk ((measurable_snd.fst).prodMk (measurable_snd.snd)))
    simpa [Function.comp_def, H] using hreshape.comp hpair

  have hcoeff_s :
      (fun ω : Ω n =>
        (Lindeberg.polySplitA poly1 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω),
         Lindeberg.polySplitB poly1 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω),
         Lindeberg.polySplitA poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω),
         Lindeberg.polySplitB poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
        =
      (fun ω : Ω n =>
        H (fun i : T =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) := by
    funext ω
    have hoff :
        ∀ i : Fin n, i ≠ k →
          (fun j : Fin n =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i =
            extend0 (fun j : T =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i := by
      intro i hik
      simp [extend0, hik]
    have hA1 :=
      Lindeberg.polySplitA_congr_of_eq_off (p := poly1) (k := k)
        (x := fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)
        (y := extend0 (fun j : T => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω))
        hoff
    have hB1 :=
      Lindeberg.polySplitB_congr_of_eq_off (p := poly1) (k := k)
        (x := fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)
        (y := extend0 (fun j : T => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω))
        hoff
    have hA2 :=
      Lindeberg.polySplitA_congr_of_eq_off (p := poly2) (k := k)
        (x := fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)
        (y := extend0 (fun j : T => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω))
        hoff
    have hB2 :=
      Lindeberg.polySplitB_congr_of_eq_off (p := poly2) (k := k)
        (x := fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)
        (y := extend0 (fun j : T => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω))
        hoff
    simp [H, hA1, hB1, hA2, hB2]

  have h_indep_x :
      IndepFun
        (fun ω : Ω n => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω)
        (fun ω : Ω n =>
          (Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω),
           Lindeberg.polySplitB poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω),
           Lindeberg.polySplitA poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω),
           Lindeberg.polySplitB poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
        (μΩ (n := n) p0) := by
    have hind :=
      indep_replaceOn_coord_of_measurable_complTuple (n := n) (p0 := p0) hp0 hp1 (s := s) (k := k)
        (H := H) hH
    simpa [hcoeff_s] using hind

  have h_indep_y :
      IndepFun
        (fun ω : Ω n => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω)
        (fun ω : Ω n =>
          (Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω),
           Lindeberg.polySplitB poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω),
           Lindeberg.polySplitA poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω),
           Lindeberg.polySplitB poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
        (μΩ (n := n) p0) := by
    have hind :=
      indep_replaceOn_coord_of_measurable_complTuple (n := n) (p0 := p0) hp0 hp1 (s := insert k s) (k := k)
        (H := H) hH
    have hcompl_eq := replaceOn_insert_complementTuple (X n p0) (Y n) s k H
    -- Rewrite the coefficient tuple using `hcoeff_s`.
    have hcoeff_sω :
        ∀ ω : Ω n,
          (Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω),
            Lindeberg.polySplitB poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω),
            Lindeberg.polySplitA poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω),
            Lindeberg.polySplitB poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))
            =
          H (fun i : T => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) := by
      intro ω
      simpa using congrArg (fun f => f ω) hcoeff_s
    refine ProbabilityTheory.IndepFun.congr (μ := μΩ (n := n) p0) hind
      (hf := Filter.Eventually.of_forall (fun ω => rfl))
      (hg := Filter.Eventually.of_forall (fun ω =>
        (congrFun hcompl_eq ω).trans (hcoeff_sω ω).symm))

  -- Apply the product polynomial single-swap lemma.
  have hswap :=
    (Lindeberg.singleSwap_bound_poly_prod (μ := μΩ (n := n) p0)
      (p1 := poly1) (p2 := poly2) (k := k)
      (x := fun i ω => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)
      (y := fun i ω => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) i ω)
      ( _hxy := by
        intro i hik
        simpa using hxy i hik)
      (h_indep_x := h_indep_x) (h_indep_y := h_indep_y)
      (hx_meas := fun i => hx_meas i) (hy_meas := hy_meas)
      (hx1 := hx1) (hy1 := hy1) (hx2 := hx2) (hy2 := hy2)
      (ψ := ψ) (χ := χ)
      (hψ := hψ) (hχ := hχ)
      (Aψ0 := Aψ0) (Aψ1 := Aψ1) (Aψ2 := Aψ2) (Mψ := Mψ)
      (hψ0 := hψ0) (hψ1 := hψ1) (hψ2 := hψ2) (hψ3 := hψ3)
      (Aχ0 := Aχ0) (Aχ1 := Aχ1) (Aχ2 := Aχ2) (Mχ := Mχ)
      (hχ0 := hχ0) (hχ1 := hχ1) (hχ2 := hχ2) (hχ3 := hχ3)
      (h_int_rhs := h_int_rhs)
      (h_int_linX := h_int_linX) (h_int_linY := h_int_linY)
      (h_int_quadX := h_int_quadX) (h_int_quadY := h_int_quadY))
  simpa using hswap

end CubeGaussian

end

end Invariance.FKMW
