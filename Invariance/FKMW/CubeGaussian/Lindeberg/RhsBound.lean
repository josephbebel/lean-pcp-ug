import Invariance.FKMW.CubeGaussian.Lindeberg.RhsFactor
import Invariance.FKMW.CubeGaussian.Lindeberg.RhsCoordBound
import Invariance.FKMW.CubeGaussian.Lindeberg.Measurability
import Invariance.FKMW.CubeGaussian.Moments.AbsThird
open Finset

/-!
# The coordinate factor in the Lindeberg right-hand side

Bounds on the coordinate moment factor in the right-hand side of the cube-to-Gaussian Lindeberg
estimate. Combining the product-space factorization lemmas of
`Invariance.FKMW.CubeGaussian.Lindeberg.RhsFactor` with the coordinate third-absolute-moment bound
of `Invariance.FKMW.CubeGaussian.Lindeberg.RhsCoordBound` gives

  ∫ |B|^3 * (|X_k|^3 + |Y_k|^3) ≤ (∫ |B|^3) * (E|stdBool|^3 + 3)

for each `k ∉ s`, where `B = polySplitB poly k (replaceOn s ·)`.

The bound on `∫ |B|^3` itself, via hypercontractivity and the degree bound, is proved in the
`Invariance.FKMW.PolySplit` modules.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian
open Boolean

variable {n : ℕ} {p0 : ℝ} {s : Finset (Fin n)} {k : Fin n}

lemma indep_coord_pair_polySplitB (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1)
    (poly : MultilinearPoly n) :
    IndepFun
      (fun ω : Ω n => ω k)
      (fun ω : Ω n =>
        Lindeberg.polySplitB poly k (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))
      (μΩ (n := n) p0) := by
  classical
  have hind_coord := iIndepFun_coord (n := n) (p0 := p0) hp0 hp1
  let T : Finset (Fin n) := Finset.univ.erase k
  have hind_tuples :
      IndepFun
        (fun ω : Ω n => fun i : ({k} : Finset (Fin n)) => ω i)
        (fun ω : Ω n => fun i : T => ω i)
        (μΩ (n := n) p0) := by
    have hdisj : Disjoint ({k} : Finset (Fin n)) T := by
      simp [T]
    have hmeas_coord : ∀ i : Fin n, Measurable (fun ω : Ω n => ω i) := fun i =>
      measurable_pi_apply i
    simpa [T] using
      (ProbabilityTheory.iIndepFun.indepFun_finset
        (S := ({k} : Finset (Fin n))) (T := T) hdisj hind_coord hmeas_coord)
  let i0 : ({k} : Finset (Fin n)) := ⟨k, Finset.mem_singleton_self k⟩
  let proj : (({k} : Finset (Fin n)) → Coord) → Coord := fun t => t i0
  have hproj : Measurable proj := by
    simpa [proj] using (measurable_pi_apply i0)
  let toRealCoord : Fin n → Coord → ℝ := fun i c => if i ∈ s then c.2 else stdBool p0 c.1
  let extend0 : (T → Coord) → (Fin n → ℝ) := fun t i =>
    if hi : i = k then 0 else
      toRealCoord i (t ⟨i, by
        have : i ∈ T := by simp [T, Finset.mem_erase, hi]
        exact this⟩)
  let H : (T → Coord) → ℝ := fun t => Lindeberg.polySplitB poly k (extend0 t)
  have hH : Measurable H := by
    classical
    have hcoord : ∀ i : Fin n, Measurable (fun t : T → Coord => extend0 t i) := by
      intro i
      by_cases hi : i = k
      · subst hi
        simp [extend0]
      · let iT : T := ⟨i, by
          have : i ∈ T := by simp [T, Finset.mem_erase, hi]
          exact this⟩
        have heval : Measurable (fun t : T → Coord => t iT) := measurable_pi_apply iT
        have htoReal : Measurable (toRealCoord i) := by
          by_cases his : i ∈ s
          · simpa [Function.comp_def, toRealCoord, his] using (measurable_snd : Measurable fun c : Coord => c.2)
          · have hstd : Measurable (stdBool p0) := by
              exact measurable_of_finite (stdBool p0)
            simpa [Function.comp_def, toRealCoord, his] using (hstd.comp measurable_fst)
        simpa [Function.comp_def, extend0, hi, iT] using (htoReal.comp heval)
    unfold H
    unfold Lindeberg.polySplitB
    simpa using
      (Finset.measurable_fun_sum (s := (Finset.univ : Finset (Finset (Fin n))))
        (f := fun S : Finset (Fin n) =>
          fun t : T → Coord =>
            (if k ∈ S then poly.coeff S else 0) * ∏ i ∈ S.erase k, (extend0 t) i)
        (by
          intro S hS
          have hprod :
              Measurable (fun t : T → Coord => ∏ i ∈ S.erase k, (extend0 t) i) := by
            refine Finset.measurable_prod (S.erase k) (fun i hiS => hcoord i)
          have hconst : Measurable (fun _ : T → Coord => (if k ∈ S then poly.coeff S else 0)) :=
            measurable_const
          simpa [Pi.mul_def, ite_mul, zero_mul, mul_ite, mul_zero, mul_assoc] using hconst.mul hprod))
  have hB :
      (fun ω : Ω n =>
        Lindeberg.polySplitB poly k (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))
        =
      (fun ω : Ω n => H (fun i : T => ω i)) := by
    funext ω
    have hoff :
        ∀ i : Fin n, i ≠ k →
          (fun j : Fin n => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i =
            extend0 (fun j : T => ω j) i := by
      intro i hik
      simp [extend0, T, hik, LindebergTelescope.replaceOn, toRealCoord, X, Y]
    exact Lindeberg.polySplitB_congr_of_eq_off (p := poly) (k := k)
      (x := fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)
      (y := extend0 (fun j : T => ω j)) hoff
  have hcoord_eq :
      (fun ω : Ω n => ω k) =
        (fun ω : Ω n => proj (fun i : ({k} : Finset (Fin n)) => ω i)) := by
    funext ω
    simp [proj, i0]
  have hcomp := ProbabilityTheory.IndepFun.comp hind_tuples hproj hH
  simpa [Function.comp_def, hcoord_eq, hB] using hcomp

/-! ### Factorization for the Gaussian coordinate -/

lemma indep_gaussCoord_polySplitB (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1)
    (poly : MultilinearPoly n) :
    IndepFun
      (fun ω : Ω n => (ω k).2)
      (fun ω : Ω n =>
        Lindeberg.polySplitB poly k (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))
      (μΩ (n := n) p0) := by
  classical
  have hind_pair :=
    indep_gaussCoord_polySplits (n := n) (p0 := p0) hp0 hp1 (p := poly) (k := k) (s := s)
  have := ProbabilityTheory.IndepFun.comp (μ := μΩ (n := n) p0) hind_pair measurable_id measurable_snd
  simpa [Function.comp_def] using this

lemma integral_abs_polySplitB_pow_three_mul_abs_gaussCoord_pow_three_eq_mul
    (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) (poly : MultilinearPoly n) :
    (∫ ω : Ω n,
        (|Lindeberg.polySplitB poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) *
          (|(ω k).2| ^ (3 : ℕ))
        ∂(μΩ (n := n) p0)) =
      (∫ ω : Ω n,
          (|Lindeberg.polySplitB poly k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))
          ∂(μΩ (n := n) p0)) *
        (∫ ω : Ω n, (|(ω k).2| ^ (3 : ℕ)) ∂(μΩ (n := n) p0)) := by
  classical
  have hind0 := indep_gaussCoord_polySplitB (n := n) (p0 := p0) (s := s) (k := k) hp0 hp1 poly
  -- Upgrade independence to `|·|^3`.
  have hφ := lindeberg_measurable_abs_pow_three
  have hind :
      (fun ω : Ω n => (|(ω k).2| ^ (3 : ℕ))) ⟂ᵢ[μΩ (n := n) p0]
        (fun ω : Ω n =>
          (|Lindeberg.polySplitB poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))) := by
    simpa [Function.comp_def] using (IndepFun.comp (μ := μΩ (n := n) p0) hind0 hφ hφ)
  -- Apply the integral factorization lemma.
  have hmeas_gauss : Measurable (fun ω : Ω n => (ω k).2) :=
    measurable_snd.comp (measurable_pi_apply k)
  have hmeas1 :
      AEStronglyMeasurable
        (fun ω : Ω n =>
          |Lindeberg.polySplitB poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))
        (μΩ (n := n) p0) :=
    lindeberg_aestronglyMeasurable_abs_polySplitB_pow_three_replaceOn
      (n := n) (p0 := p0) (s := s) (k := k) poly
  have hmeas2 :
      AEStronglyMeasurable (fun ω : Ω n => (|(ω k).2| ^ (3 : ℕ))) (μΩ (n := n) p0) :=
    (hφ.comp hmeas_gauss).aestronglyMeasurable
  -- `integral_fun_mul_eq_mul_integral` returns `∫ f*g = (∫ f) * (∫ g)`. Our integrand
  -- is written as `g * f`, so we commute once.
  have hfac :=
    (ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral (μ := μΩ (n := n) p0)
      hind hmeas2 hmeas1)
  -- Rearrange `f*g` vs `g*f` in the integrand.
  simpa [mul_comm, mul_left_comm, mul_assoc] using hfac

/-- For `k ∉ s`, `∫ |B|^3 (|X_k|^3 + |Y_k|^3) ≤ (∫ |B|^3) (E|stdBool|^3 + 3)`, where
`B = polySplitB poly k (replaceOn s ·)` and the two coordinate terms are coordinate `k` of the hybrid
inputs of stages `s` and `insert k s`. It combines the factorizations
`integral_abs_polySplitB_pow_three_mul_abs_coord_pow_three_eq_mul` (Bernoulli coordinate) and
`integral_abs_polySplitB_pow_three_mul_abs_gaussCoord_pow_three_eq_mul` (Gaussian coordinate) with
the coordinate bound `integral_abs_pow_three_replaceOn_coord_add_le`. -/
lemma integral_abs_polySplitB_pow_three_mul_abs_coord_add_le
    (hp0 : 0 < p0) (hp1 : p0 < 1) (poly : MultilinearPoly n) (hk : k ∉ s) :
    (∫ ω : Ω n,
        (|Lindeberg.polySplitB poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) *
          ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ))
            + (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)))
        ∂(μΩ (n := n) p0))
      ≤
      (∫ ω : Ω n,
          (|Lindeberg.polySplitB poly k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))
          ∂(μΩ (n := n) p0)) *
        ((∫ b : Bool, |stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0)) + 3) := by
  have hp0' : 0 ≤ p0 := hp0.le
  have hp1' : p0 ≤ 1 := hp1.le
  have hcoord :
      (∫ ω : Ω n,
          (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ))
            + (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))
          ∂(μΩ (n := n) p0))
        ≤
      (∫ b : Bool, |stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0)) + 3 := by
    simpa [μΩ] using
      integral_abs_pow_three_replaceOn_coord_add_le (n := n) (p0 := p0) hp0 hp1 s k hk
  let B : Ω n → ℝ := fun ω =>
    |Lindeberg.polySplitB poly k (fun i =>
      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)
  let coordMix : Coord → ℝ := fun c => |stdBool p0 c.1| ^ (3 : ℕ) + |c.2| ^ (3 : ℕ)
  have hcoordMix_meas : Measurable coordMix := by
    classical
    unfold coordMix
    fun_prop
  have habs3 : Measurable (fun x : ℝ => |x| ^ (3 : ℕ)) := by fun_prop
  have hind0 := indep_coord_pair_polySplitB (n := n) (p0 := p0) (s := s) (k := k) hp0' hp1' poly
  have hind :
      (fun ω : Ω n => coordMix (ω k)) ⟂ᵢ[μΩ (n := n) p0] B := by
    simpa [B, Function.comp_def] using
      (IndepFun.comp (μ := μΩ (n := n) p0) hind0 hcoordMix_meas habs3)
  have hmeasB :
      AEStronglyMeasurable B (μΩ (n := n) p0) := by
    simpa [B] using
      (lindeberg_aestronglyMeasurable_abs_polySplitB_pow_three_replaceOn
        (n := n) (p0 := p0) (s := s) (k := k) poly)
  have hmeasCoord :
      AEStronglyMeasurable (fun ω : Ω n => coordMix (ω k)) (μΩ (n := n) p0) := by
    simpa [Function.comp_def] using (hcoordMix_meas.comp (measurable_pi_apply k)).aestronglyMeasurable
  have hfacSum :=
    (ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral (μ := μΩ (n := n) p0)
      hind hmeasCoord hmeasB)
  have hcoordMix_eq :
      (∫ ω : Ω n, coordMix (ω k) ∂(μΩ (n := n) p0))
        =
      (∫ ω : Ω n,
          (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ))
            + (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))
          ∂(μΩ (n := n) p0)) := by
    have hk_mem : k ∈ insert k s := by simp
    refine integral_congr_ae ?_
    filter_upwards with ω
    simp [coordMix, LindebergTelescope.replaceOn, hk, hk_mem, X, Y]
  have hB_nonneg :
      0 ≤ ∫ ω : Ω n,
            (|Lindeberg.polySplitB poly k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))
            ∂(μΩ (n := n) p0) := by
    refine integral_nonneg ?_
    intro ω
    exact pow_nonneg (abs_nonneg _) _
  calc
    (∫ ω : Ω n,
        (|Lindeberg.polySplitB poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) *
          ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ))
            + (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)))
        ∂(μΩ (n := n) p0))
      =
    (∫ ω : Ω n, B ω ∂(μΩ (n := n) p0)) *
      (∫ ω : Ω n, coordMix (ω k) ∂(μΩ (n := n) p0)) := by
      have hleft :
          (fun ω : Ω n =>
            (|Lindeberg.polySplitB poly k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) *
              ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ))
                + (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))))
            =
          (fun ω : Ω n => B ω * coordMix (ω k)) := by
        funext ω
        have hk_mem : k ∈ insert k s := by simp
        simp [B, coordMix, LindebergTelescope.replaceOn, hk, hk_mem, X, Y]
      rw [hleft]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hfacSum
    _ ≤
      (∫ ω : Ω n, B ω ∂(μΩ (n := n) p0)) *
        ((∫ b : Bool, |stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0)) + 3) := by
      have hcoordMix_le :
          (∫ ω : Ω n, coordMix (ω k) ∂(μΩ (n := n) p0))
            ≤ (∫ b : Bool, |stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0)) + 3 := by
        rw [hcoordMix_eq]
        exact hcoord
      exact mul_le_mul_of_nonneg_left hcoordMix_le hB_nonneg
    _ =
      (∫ ω : Ω n,
          (|Lindeberg.polySplitB poly k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))
          ∂(μΩ (n := n) p0)) *
        ((∫ b : Bool, |stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0)) + 3) := by
      rfl

/-- `integral_abs_polySplitB_pow_three_mul_abs_coord_add_le` with the Bernoulli moment in closed form,
`E|stdBool|^3 = ((1-p)² + p²)/√(p(1-p))`. -/
lemma integral_abs_polySplitB_pow_three_mul_abs_coord_add_le_closed
    (hp0 : 0 < p0) (hp1 : p0 < 1) (poly : MultilinearPoly n) (hk : k ∉ s) :
    (∫ ω : Ω n,
        (|Lindeberg.polySplitB poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) *
          ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ))
            + (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)))
        ∂(μΩ (n := n) p0))
      ≤
      (∫ ω : Ω n,
          (|Lindeberg.polySplitB poly k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))
          ∂(μΩ (n := n) p0)) *
        ((((1 - p0) ^ (2 : ℕ) + p0 ^ (2 : ℕ)) / Real.sqrt (p0 * (1 - p0))) + 3) := by
  have hmain :=
    integral_abs_polySplitB_pow_three_mul_abs_coord_add_le
      (n := n) (p0 := p0) (s := s) (k := k) hp0 hp1 poly hk
  have hstd :
      (∫ b : Bool, |stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0))
        = ((1 - p0) ^ (2 : ℕ) + p0 ^ (2 : ℕ)) / Real.sqrt (p0 * (1 - p0)) :=
    integral_abs_pow_three_stdBool_eq_closed_form (p0 := p0) hp0 hp1
  simpa [hstd] using hmain

/-- `integral_abs_polySplitB_pow_three_mul_abs_coord_add_le` with the Bernoulli moment bounded by
`E|stdBool|^3 ≤ 1/√(p(1-p))`: the left side is at most `(∫ |B|^3) (1/√(p(1-p)) + 3)`. -/
lemma integral_abs_polySplitB_pow_three_mul_abs_coord_add_le_inv_sqrt
    (hp0 : 0 < p0) (hp1 : p0 < 1) (poly : MultilinearPoly n) (hk : k ∉ s) :
    (∫ ω : Ω n,
        (|Lindeberg.polySplitB poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) *
          ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ))
            + (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)))
        ∂(μΩ (n := n) p0))
      ≤
      (∫ ω : Ω n,
          (|Lindeberg.polySplitB poly k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))
          ∂(μΩ (n := n) p0)) *
        ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
  have hmain :=
    integral_abs_polySplitB_pow_three_mul_abs_coord_add_le
      (n := n) (p0 := p0) (s := s) (k := k) hp0 hp1 poly hk
  have hstd :
      (∫ b : Bool, |stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0))
        ≤ 1 / Real.sqrt (p0 * (1 - p0)) :=
    integral_abs_pow_three_stdBool_le_inv_sqrt (p0 := p0) hp0 hp1
  have hB_nonneg :
      0 ≤ ∫ ω : Ω n,
            (|Lindeberg.polySplitB poly k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))
            ∂(μΩ (n := n) p0) := by
    refine integral_nonneg ?_
    intro ω
    exact pow_nonneg (abs_nonneg _) _
  have hconst :
      (∫ b : Bool, |stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0)) + 3
        ≤ (1 / Real.sqrt (p0 * (1 - p0))) + 3 := by
    linarith
  calc
    (∫ ω : Ω n,
        (|Lindeberg.polySplitB poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) *
          ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ))
            + (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)))
        ∂(μΩ (n := n) p0))
      ≤
      (∫ ω : Ω n,
          (|Lindeberg.polySplitB poly k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))
          ∂(μΩ (n := n) p0)) *
        ((∫ b : Bool, |stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0)) + 3) := hmain
    _ ≤
      (∫ ω : Ω n,
          (|Lindeberg.polySplitB poly k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))
          ∂(μΩ (n := n) p0)) *
        ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
          exact mul_le_mul_of_nonneg_left hconst hB_nonneg

/-- If `∫ |B|^3 ≤ C`, then `∫ |B|^3 (|X_k|^3 + |Y_k|^3) ≤ C (1/√(p(1-p)) + 3)`. -/
lemma integral_abs_polySplitB_pow_three_mul_abs_coord_add_le_of_polySplitB_bound
    (hp0 : 0 < p0) (hp1 : p0 < 1) (poly : MultilinearPoly n) (hk : k ∉ s)
    {C : ℝ}
    (hC :
      (∫ ω : Ω n,
          (|Lindeberg.polySplitB poly k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))
          ∂(μΩ (n := n) p0)) ≤ C) :
    (∫ ω : Ω n,
        (|Lindeberg.polySplitB poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) *
          ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ))
            + (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)))
        ∂(μΩ (n := n) p0))
      ≤ C * ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
  have hmain :=
    integral_abs_polySplitB_pow_three_mul_abs_coord_add_le_inv_sqrt
      (n := n) (p0 := p0) (s := s) (k := k) hp0 hp1 poly hk
  have hconst_nonneg : 0 ≤ (1 / Real.sqrt (p0 * (1 - p0))) + 3 := by
    have hsqrt_pos : 0 < Real.sqrt (p0 * (1 - p0)) := by
      apply Real.sqrt_pos.2
      exact mul_pos hp0 (sub_pos.mpr hp1)
    have hrec_nonneg : 0 ≤ 1 / Real.sqrt (p0 * (1 - p0)) := by
      positivity
    nlinarith [hrec_nonneg]
  calc
    (∫ ω : Ω n,
        (|Lindeberg.polySplitB poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) *
          ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ))
            + (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)))
        ∂(μΩ (n := n) p0))
      ≤
      (∫ ω : Ω n,
          (|Lindeberg.polySplitB poly k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))
          ∂(μΩ (n := n) p0)) *
        ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := hmain
    _ ≤ C * ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
          exact mul_le_mul_of_nonneg_right hC hconst_nonneg


end CubeGaussian

end

end Invariance.FKMW
