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
import Gaussian.Perimeter.Coarea.TestFieldDuality

/-!
# Countable representation of superlevel perimeters and measurable selection

This file supports the Gaussian coarea inequality for the strict superlevel sets
`{u > t} = superlevelSet u t` of a measurable `u : ℝⁿ → [0,1]`. Write
`BF(A, F) = gaussianBoundaryFunctional A F = ∫ 1_A · div_γ F dγ`.

* `gaussianDivToL1` sends a test field to the `L¹(γ)` class of its Gaussian divergence. Since
  `L¹(γ)` is separable, there is a sequence `Fseq` of test fields whose divergences are `L¹`-dense
  among all test-field divergences (`exists_gaussianTestFieldSeq_l1Dense_gaussianDiv`).
* For such a sequence, `Per_γ({u > t}) = sup_k |BF({u > t}, Fseq k)|` for every `t`
  (`exists_countable_superlevel_rep_of_measurable`), so `t ↦ Per_γ({u > t})` is measurable.
* Measurable selection: for every `ε > 0` there is a measurable index map `k : ℝ → ℕ` with
  `Per_γ({u > t}) - ε ≤ |BF({u > t}, Fseq (k t))|` for all `t`, and truncation of `k` at `N`
  reduces integrated bounds to finite sums over `j ≤ N`.
* The lower coarea bound `∫ ‖∇u‖₂ dγ ≤ ∫⁻_{t∈(0,1]} Per_γ({u > t})` for `C¹` `u`
  (`gaussian_coarea_contDiff_Ioc_ge_strict_lintegral`), and conditional forms of the upper bound
  (`strictCoareaIoc_hstrict_of_boundaryFunctional_duality` and variants), used in
  `Gaussian.Perimeter.Coarea.Basic`.
-/

namespace Gaussian

open scoped BigOperators _root_.MeasureTheory
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

/--
The Gaussian divergence `div_γ F` of a test field, as an element of `L¹(gaussianPi n)`.
-/
def gaussianDivToL1 (F : GaussianTestField n) :
    MeasureTheory.Lp (α := Rn(n)) ℝ 1 (gaussianPi n) :=
  (integrable_gaussianDiv_of_contDiff_hasCompactSupport (n := n)
    (hFdiff := F.contDiff) (hF := F.hasCompactSupport)).toL1
    (fun x : Rn(n) =>
      gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x)

/--
The `L¹` distance between the divergence classes of `F` and `G` is `∫ |div_γ F - div_γ G| dγ`.
-/
lemma dist_gaussianDivToL1_eq_integral_abs_sub
    (F G : GaussianTestField n) :
    dist (gaussianDivToL1 (n := n) F) (gaussianDivToL1 (n := n) G) =
      ∫ x : Rn(n),
        |gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x -
          gaussianDiv (n := n) (G : Rn(n) → Rn(n)) x| ∂(gaussianPi n) := by
  have hF_int :
      MeasureTheory.Integrable
        (fun x : Rn(n) => gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x)
        (gaussianPi n) :=
    integrable_gaussianDiv_of_contDiff_hasCompactSupport (n := n)
      (hFdiff := F.contDiff) (hF := F.hasCompactSupport)
  have hG_int :
      MeasureTheory.Integrable
        (fun x : Rn(n) => gaussianDiv (n := n) (G : Rn(n) → Rn(n)) x)
        (gaussianPi n) :=
    integrable_gaussianDiv_of_contDiff_hasCompactSupport (n := n)
      (hFdiff := G.contDiff) (hF := G.hasCompactSupport)
  calc
    dist (gaussianDivToL1 (n := n) F) (gaussianDivToL1 (n := n) G)
        = (∫⁻ x : Rn(n),
            edist ((gaussianDivToL1 (n := n) F) x) ((gaussianDivToL1 (n := n) G) x)
              ∂(gaussianPi n)).toReal := by
            simpa using
              (MeasureTheory.L1.dist_def
                (gaussianDivToL1 (n := n) F) (gaussianDivToL1 (n := n) G))
    _ = (∫⁻ x : Rn(n),
          edist
            (gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x)
            (gaussianDiv (n := n) (G : Rn(n) → Rn(n)) x)
            ∂(gaussianPi n)).toReal := by
          refine congrArg ENNReal.toReal ?_
          refine MeasureTheory.lintegral_congr_ae ?_
          filter_upwards
            [hF_int.coeFn_toL1
              (f := fun x : Rn(n) => gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x),
             hG_int.coeFn_toL1
              (f := fun x : Rn(n) => gaussianDiv (n := n) (G : Rn(n) → Rn(n)) x)] with x hxF hxG
          have hxF' :
              ((gaussianDivToL1 (n := n) F) x) =
                gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x := by
            simpa [gaussianDivToL1] using hxF
          have hxG' :
              ((gaussianDivToL1 (n := n) G) x) =
                gaussianDiv (n := n) (G : Rn(n) → Rn(n)) x := by
            simpa [gaussianDivToL1] using hxG
          rw [hxF', hxG']
    _ = ENNReal.toReal
          (∫⁻ x : Rn(n),
            ENNReal.ofReal
              |gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x -
                gaussianDiv (n := n) (G : Rn(n) → Rn(n)) x| ∂(gaussianPi n)) := by
          refine congrArg ENNReal.toReal ?_
          refine MeasureTheory.lintegral_congr_ae ?_
          refine Filter.Eventually.of_forall ?_
          intro x
          simpa [edist_eq_enorm_sub] using
            (Real.enorm_eq_ofReal_abs
              (gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x -
                gaussianDiv (n := n) (G : Rn(n) → Rn(n)) x))
    _ = ∫ x : Rn(n),
          |gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x -
            gaussianDiv (n := n) (G : Rn(n) → Rn(n)) x| ∂(gaussianPi n) := by
          symm
          exact MeasureTheory.integral_eq_lintegral_of_nonneg_ae
            (Filter.Eventually.of_forall fun x => abs_nonneg _)
            (((hF_int.sub hG_int).abs).aestronglyMeasurable)

/--
There is a sequence `Fseq` of Gaussian test fields whose divergences are `L¹(γ)`-dense among
test-field divergences: for every test field `F` and `ε > 0` some `k` has
`∫ |div_γ (F - Fseq k)| dγ < ε`.
-/
lemma exists_gaussianTestFieldSeq_l1Dense_gaussianDiv :
    ∃ Fseq : ℕ → GaussianTestField n,
      ∀ F : GaussianTestField n, ∀ ε > 0,
        ∃ k : ℕ,
          (∫ x : Rn(n),
            |gaussianDiv (n := n)
                ((F : Rn(n) → Rn(n)) - (Fseq k : Rn(n) → Rn(n))) x| ∂(gaussianPi n)) < ε := by
  classical
  have : Fact ((1 : ENNReal) ≤ (1 : ENNReal)) := ⟨le_rfl⟩
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have : MeasureTheory.IsSeparable (gaussianPi n) := by infer_instance
  have : TopologicalSpace.SeparableSpace
      (MeasureTheory.Lp (α := Rn(n)) ℝ 1 (gaussianPi n)) := by infer_instance
  let divRange : Set (MeasureTheory.Lp (α := Rn(n)) ℝ 1 (gaussianPi n)) :=
    Set.range (gaussianDivToL1 (n := n))
  have hsepRange : TopologicalSpace.IsSeparable divRange :=
    TopologicalSpace.IsSeparable.of_separableSpace divRange
  have : TopologicalSpace.SeparableSpace divRange :=
    TopologicalSpace.IsSeparable.separableSpace hsepRange
  let : Nonempty divRange := ⟨⟨gaussianDivToL1 (n := n) (zeroGaussianTestField (n := n)),
    ⟨zeroGaussianTestField (n := n), rfl⟩⟩⟩
  let seq : ℕ → divRange := TopologicalSpace.denseSeq divRange
  have hseq_dense : DenseRange seq := TopologicalSpace.denseRange_denseSeq divRange
  let Fseq : ℕ → GaussianTestField n :=
    fun k => Classical.choose ((seq k).2)
  have hFseq : ∀ k : ℕ, gaussianDivToL1 (n := n) (Fseq k) = (seq k).1 := by
    intro k
    exact Classical.choose_spec ((seq k).2)
  refine ⟨Fseq, ?_⟩
  intro F ε hε
  let xF : divRange := ⟨gaussianDivToL1 (n := n) F, ⟨F, rfl⟩⟩
  rcases (Metric.denseRange_iff.mp hseq_dense) xF ε hε with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hkDist' :
      dist (gaussianDivToL1 (n := n) F) (gaussianDivToL1 (n := n) (Fseq k)) < ε := by
    have hk' : dist
        (xF : MeasureTheory.Lp (α := Rn(n)) ℝ 1 (gaussianPi n))
        (seq k : MeasureTheory.Lp (α := Rn(n)) ℝ 1 (gaussianPi n)) < ε := hk
    simpa [xF, hFseq k] using hk'
  have hkDist :
      dist (gaussianDivToL1 (n := n) (Fseq k)) (gaussianDivToL1 (n := n) F) < ε := by
    simpa [dist_comm] using hkDist'
  have hDistEqInt :
      dist (gaussianDivToL1 (n := n) (Fseq k)) (gaussianDivToL1 (n := n) F) =
        ∫ x : Rn(n),
          |gaussianDiv (n := n) (Fseq k : Rn(n) → Rn(n)) x -
            gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x| ∂(gaussianPi n) :=
    dist_gaussianDivToL1_eq_integral_abs_sub (n := n) (F := Fseq k) (G := F)
  have hIntEq :
      (∫ x : Rn(n),
        |gaussianDiv (n := n)
            ((F : Rn(n) → Rn(n)) - (Fseq k : Rn(n) → Rn(n))) x| ∂(gaussianPi n)) =
      ∫ x : Rn(n),
        |gaussianDiv (n := n) (Fseq k : Rn(n) → Rn(n)) x -
          gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x| ∂(gaussianPi n) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    have hsub :
        gaussianDiv (n := n)
            ((F : Rn(n) → Rn(n)) - (Fseq k : Rn(n) → Rn(n))) x =
          gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x -
            gaussianDiv (n := n) (Fseq k : Rn(n) → Rn(n)) x := by
      have hFdiffAt : DifferentiableAt ℝ (F : Rn(n) → Rn(n)) x :=
        ((F.contDiff.differentiable (by simp : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt)
      have hGdiffAt : DifferentiableAt ℝ (Fseq k : Rn(n) → Rn(n)) x :=
        ((((Fseq k).contDiff.differentiable (by simp : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt))
      calc
        gaussianDiv (n := n)
            ((F : Rn(n) → Rn(n)) - (Fseq k : Rn(n) → Rn(n))) x
            = gaussianDiv (n := n)
                ((F : Rn(n) → Rn(n)) + (-(Fseq k : Rn(n) → Rn(n)))) x := by
                  simp [sub_eq_add_neg]
        _ = gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x +
              gaussianDiv (n := n) (-(Fseq k : Rn(n) → Rn(n))) x := by
                simpa using gaussianDiv_add
                  (n := n) (F := (F : Rn(n) → Rn(n))) (G := (-(Fseq k : Rn(n) → Rn(n)))) x
                  hFdiffAt hGdiffAt.neg
        _ = gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x -
              gaussianDiv (n := n) (Fseq k : Rn(n) → Rn(n)) x := by
                simp [gaussianDiv_neg, sub_eq_add_neg]
    simp [hsub, abs_sub_comm]
  calc
    (∫ x : Rn(n),
      |gaussianDiv (n := n)
          ((F : Rn(n) → Rn(n)) - (Fseq k : Rn(n) → Rn(n))) x| ∂(gaussianPi n))
        = dist (gaussianDivToL1 (n := n) (Fseq k)) (gaussianDivToL1 (n := n) F) := by
            rw [hIntEq, ← hDistEqInt]
    _ < ε := hkDist

/--
If the divergences of `Fseq` are `L¹(γ)`-dense among test-field divergences, then for every `t`
`Per_γ({u > t}) ≤ sup_k ENNReal.ofReal |BF({u > t}, Fseq k)|`.
-/
lemma gaussianPerimeter_superlevel_le_sSup_abs_boundaryFunctional_of_l1Dense
    (u : Rn(n) → ℝ) (hu_meas : Measurable u)
    (Fseq : ℕ → GaussianTestField n)
    (hdense :
      ∀ F : GaussianTestField n, ∀ ε > 0,
        ∃ k : ℕ,
          (∫ x : Rn(n),
            |gaussianDiv (n := n)
                ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
                  ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ))) x| ∂(gaussianPi n)) < ε)
    (t : ℝ) :
    gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≤
      sSup
        (Set.range fun k : ℕ =>
          ENNReal.ofReal
            |gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) := by
  let pSeq : ENNReal :=
    sSup
      (Set.range fun k : ℕ =>
        ENNReal.ofReal
          |gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|)
  have hF_le : ∀ F : GaussianTestField n,
      ENNReal.ofReal
        (gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))) ≤ pSeq := by
    intro F
    have hA_meas : MeasurableSet (superlevelSet (n := n) u t) :=
      measurableSet_superlevelSet (n := n) hu_meas t
    by_cases hpTop : pSeq = ⊤
    · simp [pSeq, hpTop]
    · have hpFin : pSeq ≠ ⊤ := hpTop
      have hAbs_le : |gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| ≤ pSeq.toReal := by
        refine le_of_forall_pos_le_add ?_
        intro ε hε
        rcases hdense F (ε / 2) (by linarith) with ⟨k, hk⟩
        have hclose :
            abs (|gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| -
                |gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) ≤
              ∫ x : Rn(n),
                |gaussianDiv (n := n)
                    ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
                      ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ))) x| ∂(gaussianPi n) :=
          abs_abs_gaussianBoundaryFunctional_superlevelSet_sub_le_integral_abs_gaussianDiv_sub
            (n := n) (u := u) hu_meas t F (Fseq k)
        have hclose' :
            abs (|gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| -
                |gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) < ε / 2 :=
          lt_of_le_of_lt hclose hk
        have hk_mem :
            ENNReal.ofReal
              |gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))| ∈
              Set.range
                (fun k : ℕ =>
                  ENNReal.ofReal
                    |gaussianBoundaryFunctional (n := n)
                        (A := superlevelSet (n := n) u t)
                        (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) := ⟨k, rfl⟩
        have hk_le_enn :
            ENNReal.ofReal
              |gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))| ≤ pSeq := by
          exact le_sSup hk_mem
        have hk_le :
            |gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))| ≤ pSeq.toReal :=
          (ENNReal.ofReal_le_iff_le_toReal hpFin).1 hk_le_enn
        have hstep :
            |gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| ≤
              |gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))| + ε / 2 := by
          have hlt :
              |gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| -
                |gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))| < ε / 2 := by
            exact (abs_lt.mp hclose').2
          linarith
        linarith
      have hAbs_le_enn :
          ENNReal.ofReal
            |gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| ≤ pSeq :=
        (ENNReal.ofReal_le_iff_le_toReal hpFin).2 hAbs_le
      exact le_trans (ENNReal.ofReal_le_ofReal (le_abs_self _)) hAbs_le_enn
  unfold gaussianPerimeter
  refine sSup_le ?_
  intro I hI
  rcases hI with hI | hI
  · rcases hI with ⟨F, rfl⟩
    exact hF_le F
  · rcases Set.mem_singleton_iff.mp hI with rfl
    exact bot_le

/--
If the divergences of `Fseq` are `L¹(γ)`-dense among test-field divergences, then for every `t`
`Per_γ({u > t}) = sup_k ENNReal.ofReal |BF({u > t}, Fseq k)|`.
-/
lemma gaussianPerimeter_superlevel_eq_sSup_abs_boundaryFunctional_of_l1Dense
    (u : Rn(n) → ℝ) (hu_meas : Measurable u)
    (Fseq : ℕ → GaussianTestField n)
    (hdense :
      ∀ F : GaussianTestField n, ∀ ε > 0,
        ∃ k : ℕ,
          (∫ x : Rn(n),
            |gaussianDiv (n := n)
                ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
                  ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ))) x| ∂(gaussianPi n)) < ε)
    (t : ℝ) :
    gaussianPerimeter (n := n) (superlevelSet (n := n) u t) =
      sSup
        (Set.range fun k : ℕ =>
          ENNReal.ofReal
            |gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) := by
  refine le_antisymm ?_ ?_
  · exact gaussianPerimeter_superlevel_le_sSup_abs_boundaryFunctional_of_l1Dense
      (n := n) (u := u) hu_meas Fseq hdense t
  · refine sSup_le ?_
    intro I hI
    rcases hI with ⟨k, rfl⟩
    exact ofReal_abs_gaussianBoundaryFunctional_le_gaussianPerimeter
      (n := n) (A := superlevelSet (n := n) u t) (F := Fseq k)

/--
For measurable `u` there is one sequence `Fseq` of test fields with
`Per_γ({u > t}) = sup_k ENNReal.ofReal |BF({u > t}, Fseq k)|` for every `t`.
-/
lemma exists_countable_superlevel_rep_of_measurable
    (u : Rn(n) → ℝ) (hu_meas : Measurable u) :
    ∃ Fseq : ℕ → GaussianTestField n,
      ∀ t : ℝ,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) =
          sSup
            (Set.range fun k : ℕ =>
              ENNReal.ofReal
                |gaussianBoundaryFunctional (n := n)
                    (A := superlevelSet (n := n) u t)
                    (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) := by
  rcases exists_gaussianTestFieldSeq_l1Dense_gaussianDiv (n := n) with ⟨Fseq, hdense⟩
  refine ⟨Fseq, ?_⟩
  intro t
  exact gaussianPerimeter_superlevel_eq_sSup_abs_boundaryFunctional_of_l1Dense
    (n := n) (u := u) hu_meas Fseq hdense t

/--
If `A ≤ |∑ᵢ wᵢ ∫_{(0,1]} BF({u > s}, Fᵢ) ds|` with `wᵢ ≥ 0` and `∑ wᵢ ≤ 1`, then
`A ≤ |∫_{(0,1]} BF({u > s}, Fᵢ) ds|` for some single `i`.
-/
lemma exists_mem_abs_integral_boundaryFunctional_superlevelSet_ge_of_convex_combination
    {ι : Type*} [DecidableEq ι]
    (u : Rn(n) → ℝ)
    (t : Finset ι) (ht : t.Nonempty)
    (w : ι → ℝ) (F : ι → GaussianTestField n)
    (hw_nonneg : ∀ i ∈ t, 0 ≤ w i)
    (hw_sum_le_one : ∑ i ∈ t, w i ≤ 1)
    {A : ℝ}
    (hA :
      A ≤
        |Finset.sum t (fun i => w i *
          (∫ s in Set.Ioc (0 : ℝ) 1,
            gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u s)
              (F := ((F i) : (Fin n → ℝ) → (Fin n → ℝ)))))|) :
    ∃ i ∈ t,
      A ≤
        |∫ s in Set.Ioc (0 : ℝ) 1,
          gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u s)
            (F := ((F i) : (Fin n → ℝ) → (Fin n → ℝ)))| := by
  have hA' :
      A ≤
        |∑ i ∈ t, w i *
          (∫ s in Set.Ioc (0 : ℝ) 1,
            gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u s)
              (F := ((F i) : (Fin n → ℝ) → (Fin n → ℝ))))| := by
    simpa using hA
  exact exists_mem_abs_ge_of_le_abs_finsetSum_mul_of_nonneg_sum_le_one
    (t := t) ht
    (w := w)
    (a := fun i =>
      ∫ s in Set.Ioc (0 : ℝ) 1,
        gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u s)
          (F := ((F i) : (Fin n → ℝ) → (Fin n → ℝ))))
    hw_nonneg hw_sum_le_one hA'

/-- Conditional upper coarea bound: let `u : ℝⁿ → [0,1]` be `C¹` and measurable with `‖∇u‖₂`
integrable. If for every `ε > 0` some test field `F` satisfies
`∫_{(0,1]} Per_γ({u > t}).toReal dt - ε ≤ |∫_{(0,1]} BF({u > t}, F) dt|`, then
`∫_{(0,1]} Per_γ({u > t}).toReal dt ≤ ∫ ‖∇u‖₂ dγ`. -/
lemma strictCoareaIoc_hstrict_of_boundaryFunctional_duality
    (u : Rn(n) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Rn(n) => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hdual :
      ∀ ε > 0,
        ∃ F : GaussianTestField n,
          (∫ t in Set.Ioc (0 : ℝ) 1,
            (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
            |∫ t in Set.Ioc (0 : ℝ) 1,
              gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  rcases hdual ε hε with ⟨F, hFdual⟩
  have hFbound :
      |∫ t in Set.Ioc (0 : ℝ) 1,
        gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| ≤
        ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) :=
    abs_integral_boundaryFunctional_superlevelSet_le_integral_l2Norm_grad
      (n := n) (u := u) hu_smooth hu_int hu_meas hu01 F
  have hsub :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) :=
    le_trans hFdual hFbound
  linarith

/-- The same conditional upper coarea bound when the test fields `F` in the hypothesis are taken
from a fixed sequence `Fseq`. -/
lemma strictCoareaIoc_hstrict_of_boundaryFunctional_duality_countable
    (u : Rn(n) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Rn(n) => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (Fseq : ℕ → GaussianTestField n)
    (hdualCount :
      ∀ ε > 0,
        ∃ k : ℕ,
          (∫ t in Set.Ioc (0 : ℝ) 1,
            (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
            |∫ t in Set.Ioc (0 : ℝ) 1,
              gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  refine strictCoareaIoc_hstrict_of_boundaryFunctional_duality
    (n := n) (u := u) hu_smooth hu_int hu_meas hu01 ?_
  intro ε hε
  rcases hdualCount ε hε with ⟨k, hk⟩
  exact ⟨Fseq k, hk⟩

/--
If the divergences of `Fseq` are `L¹(γ)`-dense among test-field divergences, then the hypothesis of
`strictCoareaIoc_hstrict_of_boundaryFunctional_duality` (for every `ε > 0`, some test field `F`
has `∫ Per_γ({u > t}).toReal - ε ≤ |∫ BF({u > t}, F)|`, integrals over `t ∈ (0,1]`) implies the
same statement with `F` replaced by some `Fseq k`.
-/
lemma strictCoareaIoc_hdualCount_of_hdual_and_l1Dense
    (u : Rn(n) → ℝ)
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (Fseq : ℕ → GaussianTestField n)
    (hdense :
      ∀ F : GaussianTestField n, ∀ ε > 0,
        ∃ k : ℕ,
          (∫ x : Rn(n),
            |gaussianDiv (n := n)
                ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
                  ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ))) x| ∂(gaussianPi n)) < ε)
    (hdual :
      ∀ ε > 0,
        ∃ F : GaussianTestField n,
          (∫ t in Set.Ioc (0 : ℝ) 1,
            (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
            |∫ t in Set.Ioc (0 : ℝ) 1,
              gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|) :
    ∀ ε > 0,
      ∃ k : ℕ,
        (∫ t in Set.Ioc (0 : ℝ) 1,
          (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
          |∫ t in Set.Ioc (0 : ℝ) 1,
            gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))| := by
  intro ε hε
  rcases hdual (ε / 2) (by linarith) with ⟨F, hFdual⟩
  rcases hdense F (ε / 2) (by linarith) with ⟨k, hk⟩
  let IF : ℝ :=
    ∫ t in Set.Ioc (0 : ℝ) 1,
      gaussianBoundaryFunctional (n := n)
        (A := superlevelSet (n := n) u t)
        (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))
  let Ik : ℝ :=
    ∫ t in Set.Ioc (0 : ℝ) 1,
      gaussianBoundaryFunctional (n := n)
        (A := superlevelSet (n := n) u t)
        (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))
  have hdiff :
      |IF - Ik| ≤ ε / 2 := by
    have hbase :
        |(∫ t in Set.Ioc (0 : ℝ) 1,
            gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))) -
          (∫ t in Set.Ioc (0 : ℝ) 1,
            gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ))))| ≤
          ∫ x : Rn(n),
            |gaussianDiv (n := n)
                ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
                  ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ))) x| ∂(gaussianPi n) :=
      abs_integral_boundaryFunctional_superlevelSet_sub_le_integral_abs_gaussianDiv_sub
        (n := n) (u := u) hu_meas hu01 F (Fseq k)
    have hstep : |IF - Ik| ≤
        ∫ x : Rn(n),
          |gaussianDiv (n := n)
              ((F : (Fin n → ℝ) → (Fin n → ℝ)) -
                ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ))) x| ∂(gaussianPi n) := by
      simpa [IF, Ik] using hbase
    exact le_trans hstep (le_of_lt hk)
  have habsDiff : abs (|IF| - |Ik|) ≤ ε / 2 :=
    le_trans (abs_abs_sub_abs_le_abs_sub IF Ik) hdiff
  have hIF_le : |IF| ≤ |Ik| + ε / 2 := by
    have hright : |IF| - |Ik| ≤ ε / 2 := (abs_le.mp habsDiff).2
    linarith
  have hFdual' :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε / 2 ≤ |IF| := by
    simpa [IF] using hFdual
  have htarget :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤ |Ik| := by
    linarith
  refine ⟨k, ?_⟩
  simpa [Ik] using htarget

/--
Two-step lower bound: if for every `ε > 0` there is `S` with `∫ Per_γ({u > t}).toReal - ε ≤ S` and
an index `k` with `S - ε ≤ |∫ BF({u > t}, Fseq k)|` (integrals over `t ∈ (0,1]`), then for every
`ε > 0` some `k` has `∫ Per_γ({u > t}).toReal - ε ≤ |∫ BF({u > t}, Fseq k)|`.
-/
lemma strictCoareaIoc_hdualCount_of_selectedProfileGlobalization
    (u : Rn(n) → ℝ)
    (Fseq : ℕ → GaussianTestField n)
    (hglobal :
      ∀ ε > 0,
        ∃ S : ℝ,
          (∫ t in Set.Ioc (0 : ℝ) 1,
            (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤ S ∧
          ∃ k : ℕ,
            S - ε ≤
              |∫ t in Set.Ioc (0 : ℝ) 1,
                gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) :
    ∀ ε > 0,
      ∃ k : ℕ,
        (∫ t in Set.Ioc (0 : ℝ) 1,
          (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
          |∫ t in Set.Ioc (0 : ℝ) 1,
            gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))| := by
  intro ε hε
  rcases hglobal (ε / 2) (by positivity) with ⟨S, hSsub, k, hk⟩
  refine ⟨k, ?_⟩
  linarith

/--
Conditional upper coarea bound from convex combinations: let `u : ℝⁿ → [0,1]` be `C¹` and
measurable with `‖∇u‖₂` integrable. If for every `ε > 0` there are a finite nonempty `t ⊆ ℕ` and
weights `wᵢ ≥ 0`, `∑ wᵢ ≤ 1`, with
`∫ Per_γ({u > s}).toReal - ε ≤ |∑ᵢ wᵢ ∫ BF({u > s}, Fseq i)|` (integrals over `s ∈ (0,1]`), then
`∫_{(0,1]} Per_γ({u > s}).toReal ds ≤ ∫ ‖∇u‖₂ dγ`.
-/
lemma strictCoareaIoc_hstrict_of_boundaryFunctional_duality_convex_countable
    (u : Rn(n) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Rn(n) => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (Fseq : ℕ → GaussianTestField n)
    (hdualConv :
      ∀ ε > 0,
        ∃ t : Finset ℕ, t.Nonempty ∧
          ∃ w : ℕ → ℝ,
            (∀ i ∈ t, 0 ≤ w i) ∧
            (∑ i ∈ t, w i ≤ 1) ∧
            (∫ s in Set.Ioc (0 : ℝ) 1,
              (gaussianPerimeter (n := n) (superlevelSet (n := n) u s)).toReal) - ε ≤
              |Finset.sum t (fun i => w i *
                (∫ s in Set.Ioc (0 : ℝ) 1,
                  gaussianBoundaryFunctional (n := n)
                    (A := superlevelSet (n := n) u s)
                    (F := ((Fseq i) : (Fin n → ℝ) → (Fin n → ℝ)))))|) :
    (∫ s in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u s)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  refine strictCoareaIoc_hstrict_of_boundaryFunctional_duality
    (n := n) (u := u) hu_smooth hu_int hu_meas hu01 ?_
  intro ε hε
  rcases hdualConv ε hε with ⟨t, ht, w, hw_nonneg, hw_sum_le_one, hconv⟩
  rcases exists_mem_abs_integral_boundaryFunctional_superlevelSet_ge_of_convex_combination
      (n := n) (u := u) (t := t) ht (w := w) (F := fun i => Fseq i)
      hw_nonneg hw_sum_le_one hconv with ⟨i, hi, hi_ge⟩
  exact ⟨Fseq i, hi_ge⟩

/--
For measurable `u` and a fixed test field `F`, the profile `t ↦ BF({u > t}, F)` is measurable.
-/
lemma measurable_boundaryFunctional_superlevelSet
    (u : Rn(n) → ℝ)
    (F : GaussianTestField n)
    (hu_meas : Measurable u) :
    Measurable (fun t : ℝ =>
      gaussianBoundaryFunctional (n := n)
        (A := superlevelSet (n := n) u t)
        (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))) := by
  let h : Rn(n) → ℝ := fun x =>
    gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x
  let g : ℝ → Rn(n) → ℝ := fun t x =>
    gaussianIndicator (n := n) (superlevelSet (n := n) u t) x * h x
  have hmeas_uncurry : Measurable (Function.uncurry g) := by
    have ht : Measurable (fun p : ℝ × Rn(n) => p.1) := measurable_fst
    have hu : Measurable (fun p : ℝ × Rn(n) => u p.2) := hu_meas.comp measurable_snd
    have hIndicator : Measurable (fun p : ℝ × Rn(n) =>
        gaussianIndicator (n := n) (superlevelSet (n := n) u p.1) p.2) := by
      have hpred : MeasurableSet {p : ℝ × Rn(n) | p.1 < u p.2} := by
        simpa using (ht.lt hu)
      change Measurable (fun p : ℝ × Rn(n) => if p.1 < u p.2 then (1 : ℝ) else 0)
      exact measurable_const.ite hpred measurable_const
    have hh : Measurable (fun p : ℝ × Rn(n) => h p.2) := by
      change Measurable
        ((fun x : Rn(n) => gaussianDiv (n := n)
          (F : (Fin n → ℝ) → (Fin n → ℝ)) x) ∘ Prod.snd)
      exact (continuous_gaussianDiv (n := n) F.contDiff).measurable.comp measurable_snd
    change Measurable (fun p : ℝ × Rn(n) =>
      gaussianIndicator (n := n) (superlevelSet (n := n) u p.1) p.2 * h p.2)
    exact hIndicator.mul hh
  have hsm_int :
      MeasureTheory.StronglyMeasurable (fun t : ℝ => ∫ x : Rn(n), g t x ∂(gaussianPi n)) := by
    exact hmeas_uncurry.stronglyMeasurable.integral_prod_right
  have hEq :
      (fun t : ℝ =>
        gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))) =
      (fun t : ℝ => ∫ x : Rn(n), g t x ∂(gaussianPi n)) := by
    funext t
    unfold gaussianBoundaryFunctional
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    by_cases hx : x ∈ superlevelSet (n := n) u t
    · simp [g, h, gaussianIndicator, setIndicator', hx]
    · simp [g, h, gaussianIndicator, setIndicator', hx]
  simpa [hEq] using hsm_int.measurable

/-- If each profile `t ↦ BF({u > t}, Fseq k)` is measurable and
`Per_γ({u > t}) = ⨆ k, ENNReal.ofReal |BF({u > t}, Fseq k)|` for all `t`, then
`t ↦ Per_γ({u > t})` is measurable. -/
lemma measurable_gaussianPerimeter_superlevel_of_iSup_countable
    (u : Rn(n) → ℝ)
    (Fseq : ℕ → GaussianTestField n)
    (hmeasBoundary :
      ∀ k : ℕ,
        Measurable (fun t : ℝ =>
          gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))))
    (hrep :
      ∀ t : ℝ,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) =
          ⨆ k : ℕ,
            ENNReal.ofReal
              |gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) :
    Measurable (fun t : ℝ =>
      gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) := by
  have hmeas_iSup :
      Measurable (fun t : ℝ =>
        ⨆ k : ℕ,
          ENNReal.ofReal
            |gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) := by
    exact Measurable.iSup (fun k =>
      (hmeasBoundary k).abs.ennreal_ofReal)
  have hfun :
      (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) =
        (fun t : ℝ =>
          ⨆ k : ℕ,
            ENNReal.ofReal
              |gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) := by
    funext t
    exact hrep t
  simpa [hfun] using hmeas_iSup

/-- The same measurability statement with the representation written as an `sSup` over
`Set.range`. -/
lemma measurable_gaussianPerimeter_superlevel_of_sSup_countable
    (u : Rn(n) → ℝ)
    (Fseq : ℕ → GaussianTestField n)
    (hmeasBoundary :
      ∀ k : ℕ,
        Measurable (fun t : ℝ =>
          gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))))
    (hrep :
      ∀ t : ℝ,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) =
          sSup
            (Set.range fun k : ℕ =>
              ENNReal.ofReal
                |gaussianBoundaryFunctional (n := n)
                    (A := superlevelSet (n := n) u t)
                    (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|)) :
    Measurable (fun t : ℝ =>
      gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) := by
  refine measurable_gaussianPerimeter_superlevel_of_iSup_countable
    (n := n) (u := u) Fseq hmeasBoundary ?_
  intro t
  simpa [sSup_range] using hrep t

/--
For `a : ℕ → ℝ` with `a k ≥ 0` and `ε > 0`, some index `k` has
`(sSup (range (ENNReal.ofReal ∘ a))).toReal - ε ≤ a k`.
-/
lemma exists_index_sub_le_of_sSup_range_ennreal_ofReal
    (a : ℕ → ℝ)
    (ha_nonneg : ∀ k : ℕ, 0 ≤ a k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ,
      (sSup (Set.range fun k : ℕ => ENNReal.ofReal (a k))).toReal - ε ≤ a k := by
  let s : ENNReal := sSup (Set.range fun k : ℕ => ENNReal.ofReal (a k))
  by_cases hnonpos : s.toReal - ε ≤ 0
  · exact ⟨0, le_trans hnonpos (ha_nonneg 0)⟩
  · have hpos : 0 < s.toReal - ε := lt_of_not_ge hnonpos
    have hspos : 0 < s.toReal := by linarith
    have hs_ne_top : s ≠ ⊤ := by
      intro hs_top
      simp [s, hs_top] at hspos
    have hlt_real : s.toReal - ε < s.toReal := by linarith
    have hlt_enn : ENNReal.ofReal (s.toReal - ε) < s := by
      have htmp :
          ENNReal.ofReal (s.toReal - ε) < ENNReal.ofReal s.toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hspos).2 hlt_real
      simpa [s, ENNReal.ofReal_toReal hs_ne_top] using htmp
    rcases (lt_sSup_iff.mp hlt_enn) with ⟨I, hI_mem, hI_lt⟩
    rcases hI_mem with ⟨k, rfl⟩
    have hk : s.toReal - ε < a k := ((ENNReal.ofReal_lt_ofReal_iff').1 hI_lt).1
    exact ⟨k, le_of_lt hk⟩

/--
Measurable selection of a near-maximal profile. Let `a_k : α → ℝ` be measurable and nonnegative and
`p : α → ℝ≥0∞` measurable with `p x = sSup (range (k ↦ ENNReal.ofReal (a_k x)))` for all `x`.
Then for `ε > 0` there is a measurable `g : α → ℝ` such that `(p x).toReal - ε ≤ g x` and
`g x = a_k x` for some `k` (depending on `x`), for every `x`.
-/
lemma exists_measurable_selected_profile_sub_le_of_sSup_range_ennreal_ofReal
    {α : Type*} [MeasurableSpace α]
    (p : α → ENNReal)
    (a : ℕ → α → ℝ)
    (hp_meas : Measurable p)
    (ha_meas : ∀ k : ℕ, Measurable (a k))
    (ha_nonneg : ∀ k : ℕ, ∀ x : α, 0 ≤ a k x)
    (hrep : ∀ x : α, p x = sSup (Set.range fun k : ℕ => ENNReal.ofReal (a k x)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : α → ℝ,
      Measurable g ∧
      (∀ x : α, (p x).toReal - ε ≤ g x) ∧
      (∀ x : α, ∃ k : ℕ, g x = a k x) := by
  classical
  let q : α → ℝ := fun x => (p x).toReal - ε
  let pred : ℕ → α → Prop := fun k x => q x ≤ a k x
  have hpred_ex : ∀ x : α, ∃ k : ℕ, pred k x := by
    intro x
    rcases exists_index_sub_le_of_sSup_range_ennreal_ofReal
        (a := fun k => a k x) (ha_nonneg := fun k => ha_nonneg k x) (hε := hε) with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simpa [pred, q, hrep x] using hk
  have hpred_meas : ∀ k : ℕ, MeasurableSet {x : α | pred k x} := by
    intro k
    have hq_meas : Measurable q := hp_meas.ennreal_toReal.sub measurable_const
    have hak_meas : Measurable (a k) := ha_meas k
    simpa [pred] using (measurableSet_le hq_meas hak_meas)
  let g : α → ℝ := fun x => a (Nat.find (hpred_ex x)) x
  have hg_meas : Measurable g := by
    exact Measurable.find
      (f := a) (p := pred) (hf := ha_meas) (hp := hpred_meas) hpred_ex
  refine ⟨g, hg_meas, ?_, ?_⟩
  · intro x
    exact Nat.find_spec (hpred_ex x)
  · intro x
    exact ⟨Nat.find (hpred_ex x), rfl⟩

/--
Measurable selection of a near-maximal index: under the hypotheses of
`exists_measurable_selected_profile_sub_le_of_sSup_range_ennreal_ofReal`, there is a measurable
`k : α → ℕ` with `(p x).toReal - ε ≤ a (k x) x` for every `x`.
-/
lemma exists_measurable_index_sub_le_of_sSup_range_ennreal_ofReal
    {α : Type*} [MeasurableSpace α]
    (p : α → ENNReal)
    (a : ℕ → α → ℝ)
    (hp_meas : Measurable p)
    (ha_meas : ∀ k : ℕ, Measurable (a k))
    (ha_nonneg : ∀ k : ℕ, ∀ x : α, 0 ≤ a k x)
    (hrep : ∀ x : α, p x = sSup (Set.range fun k : ℕ => ENNReal.ofReal (a k x)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : α → ℕ,
      Measurable k ∧
      (∀ x : α, (p x).toReal - ε ≤ a (k x) x) := by
  classical
  let q : α → ℝ := fun x => (p x).toReal - ε
  let pred : ℕ → α → Prop := fun j x => q x ≤ a j x
  have hpred_ex : ∀ x : α, ∃ j : ℕ, pred j x := by
    intro x
    rcases exists_index_sub_le_of_sSup_range_ennreal_ofReal
        (a := fun j => a j x) (ha_nonneg := fun j => ha_nonneg j x) (hε := hε) with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    simpa [pred, q, hrep x] using hj
  have hpred_meas : ∀ j : ℕ, MeasurableSet {x : α | pred j x} := by
    intro j
    have hq_meas : Measurable q := hp_meas.ennreal_toReal.sub measurable_const
    have haj_meas : Measurable (a j) := ha_meas j
    simpa [pred] using measurableSet_le hq_meas haj_meas
  let k : α → ℕ := fun x => Nat.find (hpred_ex x)
  have hk_meas : Measurable k := measurable_find hpred_ex hpred_meas
  refine ⟨k, hk_meas, ?_⟩
  intro x
  exact Nat.find_spec (hpred_ex x)

/--
If each profile `t ↦ BF({u > t}, Fseq k)` is measurable and
`Per_γ({u > t}) = sup_k ENNReal.ofReal |BF({u > t}, Fseq k)|` for all `t`, then for every `ε > 0`
there is a measurable `g : ℝ → ℝ` with `Per_γ({u > t}).toReal - ε ≤ g t` and
`g t = |BF({u > t}, Fseq k)|` for some `k`, for every `t`.
-/
lemma exists_measurable_selected_boundaryFunctionalProfile_sub_le_of_countable_rep
    (u : (Fin n → ℝ) → ℝ)
    (Fseq : ℕ → GaussianTestField n)
    (hmeasBoundary :
      ∀ k : ℕ,
        Measurable (fun t : ℝ =>
          gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))))
    (hrep :
      ∀ t : ℝ,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) =
          sSup
            (Set.range fun k : ℕ =>
              ENNReal.ofReal
                |gaussianBoundaryFunctional (n := n)
                    (A := superlevelSet (n := n) u t)
                    (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ,
      Measurable g ∧
      (∀ t : ℝ,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal - ε ≤ g t) ∧
      (∀ t : ℝ, ∃ k : ℕ,
        g t =
          |gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) := by
  have hmeasPerim :
      Measurable (fun t : ℝ =>
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) :=
    measurable_gaussianPerimeter_superlevel_of_sSup_countable
      (n := n) (u := u) Fseq hmeasBoundary hrep
  refine exists_measurable_selected_profile_sub_le_of_sSup_range_ennreal_ofReal
    (p := fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (a := fun k t =>
      |gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|)
    hmeasPerim
    (fun k => (hmeasBoundary k).abs)
    (fun k t => abs_nonneg _)
    hrep hε

/--
Under the same hypotheses, for every `ε > 0` there is a measurable `k : ℝ → ℕ` with
`Per_γ({u > t}).toReal - ε ≤ |BF({u > t}, Fseq (k t))|` for every `t`.
-/
lemma exists_measurable_selected_boundaryFunctionalIndex_sub_le_of_countable_rep
    (u : (Fin n → ℝ) → ℝ)
    (Fseq : ℕ → GaussianTestField n)
    (hmeasBoundary :
      ∀ k : ℕ,
        Measurable (fun t : ℝ =>
          gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))))
    (hrep :
      ∀ t : ℝ,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) =
          sSup
            (Set.range fun k : ℕ =>
              ENNReal.ofReal
                |gaussianBoundaryFunctional (n := n)
                    (A := superlevelSet (n := n) u t)
                    (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ → ℕ,
      Measurable k ∧
      (∀ t : ℝ,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal - ε ≤
          |gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := ((Fseq (k t)) : (Fin n → ℝ) → (Fin n → ℝ)))|) := by
  have hmeasPerim :
      Measurable (fun t : ℝ =>
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) :=
    measurable_gaussianPerimeter_superlevel_of_sSup_countable
      (n := n) (u := u) Fseq hmeasBoundary hrep
  exact exists_measurable_index_sub_le_of_sSup_range_ennreal_ofReal
    (p := fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (a := fun k t =>
      |gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|)
    hmeasPerim
    (fun k => (hmeasBoundary k).abs)
    (fun k t => abs_nonneg _)
    hrep hε

/--
Let `k : ℝ → ℕ` be measurable and each profile `t ↦ BF({u > t}, Fseq j)` measurable. If
`Per_γ({u > t})` is finite for a.e. `t ∈ (0,1]` and `t ↦ Per_γ({u > t}).toReal` is integrable on
`(0,1]`, then `t ↦ |BF({u > t}, Fseq (k t))|` is integrable on `(0,1]`.
-/
lemma integrable_abs_boundaryFunctional_selectedIndex_of_finite_inputs
    (u : (Fin n → ℝ) → ℝ)
    (Fseq : ℕ → GaussianTestField n)
    (hmeasBoundary :
      ∀ k : ℕ,
        Measurable (fun t : ℝ =>
          gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))))
    (k : ℝ → ℕ) (hk_meas : Measurable k)
    (hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    MeasureTheory.Integrable (fun t : ℝ =>
      |gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := ((Fseq (k t)) : (Fin n → ℝ) → (Fin n → ℝ)))|)
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  let hraw : ℝ → ℝ := fun t =>
    gaussianBoundaryFunctional (n := n)
      (A := superlevelSet (n := n) u t)
      (F := ((Fseq (k t)) : (Fin n → ℝ) → (Fin n → ℝ)))
  have hraw_meas : Measurable hraw := by
    let H : ℕ × ℝ → ℝ := fun p =>
      gaussianBoundaryFunctional (n := n)
        (A := superlevelSet (n := n) u p.2)
        (F := ((Fseq p.1) : (Fin n → ℝ) → (Fin n → ℝ)))
    have hH_meas : Measurable H := by
      exact measurable_from_prod_countable_right (fun j => hmeasBoundary j)
    have hk_pair : Measurable (fun t : ℝ => (k t, t)) := by
      fun_prop
    change Measurable (H ∘ fun t : ℝ => (k t, t))
    exact hH_meas.comp hk_pair
  have hbound_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        |hraw t| ≤ (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal := by
    filter_upwards [hfin_ae] with t ht
    have hle_enn :
        ENNReal.ofReal
          |gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := ((Fseq (k t)) : (Fin n → ℝ) → (Fin n → ℝ)))| ≤
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t) :=
      ofReal_abs_gaussianBoundaryFunctional_le_gaussianPerimeter
        (n := n) (A := superlevelSet (n := n) u t) (F := Fseq (k t))
    exact (ENNReal.ofReal_le_iff_le_toReal ht).1 hle_enn
  have hnorm_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        ‖|hraw t|‖ ≤ (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal := by
    filter_upwards [hbound_ae] with t ht
    simpa [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg (hraw t))] using ht
  exact MeasureTheory.Integrable.mono' hint
    (by simpa only [Real.norm_eq_abs] using hraw_meas.norm.aestronglyMeasurable) hnorm_ae

/--
Under the hypotheses of `integrable_abs_boundaryFunctional_selectedIndex_of_finite_inputs`, if
`Per_γ({u > t}).toReal - ε ≤ |BF({u > t}, Fseq (k t))|` for every `t`, then
`∫_{(0,1]} Per_γ({u > t}).toReal dt - ε ≤ ∫_{(0,1]} |BF({u > t}, Fseq (k t))| dt`.
-/
lemma integral_sub_le_integral_abs_boundaryFunctional_selectedIndex_of_finite_inputs
    (u : (Fin n → ℝ) → ℝ)
    (Fseq : ℕ → GaussianTestField n)
    (hmeasBoundary :
      ∀ k : ℕ,
        Measurable (fun t : ℝ =>
          gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))))
    (k : ℝ → ℕ) (hk_meas : Measurable k)
    (hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    {ε : ℝ}
    (hsub : ∀ t : ℝ,
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal - ε ≤
        |gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq (k t)) : (Fin n → ℝ) → (Fin n → ℝ)))|) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
      ∫ t in Set.Ioc (0 : ℝ) 1,
        |gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq (k t)) : (Fin n → ℝ) → (Fin n → ℝ)))| := by
  have hsel_int :
      MeasureTheory.Integrable (fun t : ℝ =>
        |gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq (k t)) : (Fin n → ℝ) → (Fin n → ℝ)))|)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    integrable_abs_boundaryFunctional_selectedIndex_of_finite_inputs
      (n := n) (u := u) Fseq hmeasBoundary k hk_meas hfin_ae hint
  have hconst_int :
      MeasureTheory.Integrable (fun _ : ℝ => ε)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    simp
  have hsub_int :
      MeasureTheory.Integrable
        (fun t : ℝ => (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal - ε)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    hint.sub hconst_int
  have hmono :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal - ε) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1,
        |gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq (k t)) : (Fin n → ℝ) → (Fin n → ℝ)))| := by
    exact MeasureTheory.integral_mono_ae hsub_int hsel_int (Filter.Eventually.of_forall hsub)
  have hsplit :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal - ε) =
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε := by
    rw [MeasureTheory.integral_sub hint hconst_int]
    simp
  simpa [hsplit] using hmono

/--
Assume each profile `t ↦ BF({u > t}, Fseq k)` is measurable,
`Per_γ({u > t}) = sup_k ENNReal.ofReal |BF({u > t}, Fseq k)|` for all `t`, `Per_γ({u > t})` is
finite for a.e. `t ∈ (0,1]`, and `t ↦ Per_γ({u > t}).toReal` is integrable on `(0,1]`. Then for
every `ε > 0` there is a measurable `k : ℝ → ℕ` such that `t ↦ |BF({u > t}, Fseq (k t))|` is
integrable on `(0,1]` and
`∫_{(0,1]} Per_γ({u > t}).toReal dt - ε ≤ ∫_{(0,1]} |BF({u > t}, Fseq (k t))| dt`.
-/
lemma exists_measurable_selected_boundaryFunctionalIndex_integral_sub_le_of_countable_rep
    (u : (Fin n → ℝ) → ℝ)
    (Fseq : ℕ → GaussianTestField n)
    (hmeasBoundary :
      ∀ k : ℕ,
        Measurable (fun t : ℝ =>
          gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))))
    (hrep :
      ∀ t : ℝ,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) =
          sSup
            (Set.range fun k : ℕ =>
              ENNReal.ofReal
                |gaussianBoundaryFunctional (n := n)
                    (A := superlevelSet (n := n) u t)
                    (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|))
    (hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ → ℕ,
      Measurable k ∧
      MeasureTheory.Integrable (fun t : ℝ =>
        |gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq (k t)) : (Fin n → ℝ) → (Fin n → ℝ)))|)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
        ∫ t in Set.Ioc (0 : ℝ) 1,
          |gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := ((Fseq (k t)) : (Fin n → ℝ) → (Fin n → ℝ)))| := by
  rcases exists_measurable_selected_boundaryFunctionalIndex_sub_le_of_countable_rep
      (n := n) (u := u) Fseq hmeasBoundary hrep hε with ⟨k, hk_meas, hsub⟩
  have hsel_int :
      MeasureTheory.Integrable (fun t : ℝ =>
        |gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq (k t)) : (Fin n → ℝ) → (Fin n → ℝ)))|)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    integrable_abs_boundaryFunctional_selectedIndex_of_finite_inputs
      (n := n) (u := u) Fseq hmeasBoundary k hk_meas hfin_ae hint
  have hsub_int :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
      ∫ t in Set.Ioc (0 : ℝ) 1,
        |gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq (k t)) : (Fin n → ℝ) → (Fin n → ℝ)))| :=
    integral_sub_le_integral_abs_boundaryFunctional_selectedIndex_of_finite_inputs
      (n := n) (u := u) Fseq hmeasBoundary k hk_meas hfin_ae hint hsub
  exact ⟨k, hk_meas, hsel_int, hsub_int⟩

/--
Truncation of a selected index at `N`: if each `t ↦ |BF({u > t}, Fseq j)|`, `j ≤ N`, is integrable
on `(0,1]`, then the integral over `(0,1]` of `t ↦ |BF({u > t}, Fseq (k t))|` restricted to
`{k t ≤ N}` is at most `∑_{j=0}^N ∫_{(0,1]} |BF({u > t}, Fseq j)| dt`.
-/
lemma integral_truncSelectedIndex_le_sum_integral_abs_boundaryFunctional
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (Fseq : ℕ → GaussianTestField n)
    (k : ℝ → ℕ)
    (hk_meas : Measurable k)
    (N : ℕ)
    (hIntAbs :
      ∀ j ∈ Finset.range (N + 1),
        MeasureTheory.Integrable (fun t : ℝ =>
          |gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))|)
          (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (if k t ≤ N then
        |gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq (k t)) : (Fin n → ℝ) → (Fin n → ℝ)))|
      else 0)) ≤
      Finset.sum (Finset.range (N + 1)) (fun j =>
        ∫ t in Set.Ioc (0 : ℝ) 1,
          |gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))|) := by
  let lhs : ℝ → ℝ := fun t =>
    if k t ≤ N then
      |gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := ((Fseq (k t)) : (Fin n → ℝ) → (Fin n → ℝ)))|
    else 0
  let rhs : ℝ → ℝ := fun t =>
    Finset.sum (Finset.range (N + 1)) (fun j =>
      |gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))|)
  have hRhsInt :
      MeasureTheory.Integrable rhs (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    simpa [rhs] using
      (MeasureTheory.integrable_finsetSum
        (s := Finset.range (N + 1))
        (f := fun j : ℕ => fun t : ℝ =>
          |gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))|)
        (by
          intro j hj
          exact hIntAbs j hj))
  have hPoint : ∀ t : ℝ, lhs t ≤ rhs t := by
    intro t
    by_cases hkN : k t ≤ N
    · have hkMem : k t ∈ Finset.range (N + 1) := by
        exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hkN)
      have hsingle :
          |gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := ((Fseq (k t)) : (Fin n → ℝ) → (Fin n → ℝ)))| ≤ rhs t := by
        simpa [rhs] using
          (Finset.single_le_sum
            (f := fun j : ℕ =>
              |gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))|)
            (fun j hj => abs_nonneg _)
            hkMem)
      simpa [lhs, hkN] using hsingle
    · have hnonneg : 0 ≤ rhs t := by
        refine Finset.sum_nonneg ?_
        intro j hj
        exact abs_nonneg _
      simpa [lhs, hkN] using hnonneg
  have hLhsInt :
      MeasureTheory.Integrable lhs (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    have hMeasLhs : Measurable lhs := by
      have hMeasRaw : Measurable (fun t : ℝ =>
          |gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := ((Fseq (k t)) : (Fin n → ℝ) → (Fin n → ℝ)))|) := by
        let H : ℕ × ℝ → ℝ := fun p =>
          |gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u p.2)
              (F := ((Fseq p.1) : (Fin n → ℝ) → (Fin n → ℝ)))|
        have hH_meas : Measurable H := by
          exact measurable_from_prod_countable_right
            (fun j =>
              (measurable_boundaryFunctional_superlevelSet
                (n := n) (u := u) (F := Fseq j) hu_meas).abs)
        have hk_pair : Measurable (fun t : ℝ => (k t, t)) := hk_meas.prodMk measurable_id
        change Measurable (H ∘ fun t : ℝ => (k t, t))
        exact hH_meas.comp hk_pair
      have hPred : MeasurableSet {t : ℝ | k t ≤ N} := measurableSet_le hk_meas measurable_const
      simpa [lhs] using hMeasRaw.ite hPred measurable_const
    have hNormLe :
        ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)), ‖lhs t‖ ≤ rhs t := by
      filter_upwards with t
      have hle : lhs t ≤ rhs t := hPoint t
      have hLhsNonneg : 0 ≤ lhs t := by
        by_cases hkN : k t ≤ N
        · simp [lhs, hkN]
        · simp [lhs, hkN]
      have hnorm_eq : ‖lhs t‖ = lhs t := Real.norm_of_nonneg hLhsNonneg
      simpa [hnorm_eq] using hle
    exact MeasureTheory.Integrable.mono' hRhsInt hMeasLhs.aestronglyMeasurable hNormLe
  have hIntLe :
      (∫ t in Set.Ioc (0 : ℝ) 1, lhs t) ≤
        ∫ t in Set.Ioc (0 : ℝ) 1, rhs t := by
    exact MeasureTheory.integral_mono_ae hLhsInt hRhsInt (Filter.Eventually.of_forall hPoint)
  calc
    (∫ t in Set.Ioc (0 : ℝ) 1, lhs t) ≤
        ∫ t in Set.Ioc (0 : ℝ) 1, rhs t := hIntLe
    _ = Finset.sum (Finset.range (N + 1)) (fun j =>
        ∫ t in Set.Ioc (0 : ℝ) 1,
          |gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))|) := by
      simpa [rhs] using
        (MeasureTheory.integral_finsetSum
          (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))
          (s := Finset.range (N + 1))
          (f := fun j : ℕ => fun t : ℝ =>
            |gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))|)
          (hf := by
            intro j hj
            exact hIntAbs j hj))

/--
For each `t`, `(if k t ≤ N then g t else 0) → g t` as `N → ∞`.
-/
lemma tendsto_truncByIndex_atTop
    (k : ℝ → ℕ) (g : ℝ → ℝ) (t : ℝ) :
    Filter.Tendsto (fun N : ℕ => if k t ≤ N then g t else 0) Filter.atTop (nhds (g t)) := by
  have hk :
      ∀ᶠ N : ℕ in Filter.atTop, k t ≤ N :=
    Filter.eventually_ge_atTop (k t)
  refine (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => g t) Filter.atTop (nhds (g t))).congr' ?_
  exact hk.mono (fun N hN => by simp [hN])

/--
Dominated convergence for index truncations: for measurable `k` and `g` integrable on `(0,1]`,
`∫_{(0,1]} (if k t ≤ N then g t else 0) dt → ∫_{(0,1]} g` as `N → ∞`.
-/
lemma tendsto_integral_truncByIndex_atTop
    (k : ℝ → ℕ)
    (hk_meas : Measurable k)
    (g : ℝ → ℝ)
    (hg_int :
      MeasureTheory.Integrable g (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    Filter.Tendsto
      (fun N : ℕ =>
        ∫ t in Set.Ioc (0 : ℝ) 1, (if k t ≤ N then g t else 0))
      Filter.atTop
      (nhds (∫ t in Set.Ioc (0 : ℝ) 1, g t)) := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)
  let F : ℕ → ℝ → ℝ := fun N t => if k t ≤ N then g t else 0
  have hF_meas :
      ∀ᶠ N : ℕ in Filter.atTop, MeasureTheory.AEStronglyMeasurable (F N) μ := by
    refine Filter.Eventually.of_forall ?_
    intro N
    have hPred : MeasurableSet {t : ℝ | k t ≤ N} :=
      measurableSet_le hk_meas measurable_const
    have hIntN :
        MeasureTheory.Integrable (fun t : ℝ => if k t ≤ N then g t else 0) μ := by
      have hIntInd :
          MeasureTheory.Integrable ({t : ℝ | k t ≤ N}.indicator g) μ :=
        hg_int.indicator hPred
      have hEq :
          (fun t : ℝ => if k t ≤ N then g t else 0) =
            ({t : ℝ | k t ≤ N}.indicator g) := by
        funext t
        simp [Set.indicator, Set.mem_ofPred_eq]
      simpa [hEq] using hIntInd
    simpa [F] using hIntN.aestronglyMeasurable
  have h_bound :
      ∀ᶠ N : ℕ in Filter.atTop, ∀ᵐ t ∂μ, ‖F N t‖ ≤ |g t| := by
    refine Filter.Eventually.of_forall ?_
    intro N
    refine Filter.Eventually.of_forall ?_
    intro t
    by_cases hkt : k t ≤ N
    · simp [F, hkt, Real.norm_eq_abs]
    · simp [F, hkt]
  have h_lim :
      ∀ᵐ t ∂μ, Filter.Tendsto (fun N : ℕ => F N t) Filter.atTop (nhds (g t)) := by
    refine Filter.Eventually.of_forall ?_
    intro t
    simpa [F] using tendsto_truncByIndex_atTop k g t
  have hdom :
      MeasureTheory.Integrable (fun t : ℝ => |g t|) μ := hg_int.abs
  have hconv :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := μ)
      (bound := fun t : ℝ => |g t|)
      hF_meas
      h_bound
      hdom
      h_lim
  simpa [μ, F] using hconv

/--
For measurable `k`, `g` integrable on `(0,1]` and `ε > 0`, some cutoff `N` has
`∫_{(0,1]} g - ε ≤ ∫_{(0,1]} (if k t ≤ N then g t else 0) dt`.
-/
lemma exists_nat_integral_truncByIndex_sub_le
    (k : ℝ → ℕ)
    (hk_meas : Measurable k)
    (g : ℝ → ℝ)
    (hg_int :
      MeasureTheory.Integrable g (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ,
      (∫ t in Set.Ioc (0 : ℝ) 1, g t) - ε ≤
        ∫ t in Set.Ioc (0 : ℝ) 1, (if k t ≤ N then g t else 0) := by
  have hconv :
      Filter.Tendsto
        (fun N : ℕ =>
          ∫ t in Set.Ioc (0 : ℝ) 1, (if k t ≤ N then g t else 0))
        Filter.atTop
        (nhds (∫ t in Set.Ioc (0 : ℝ) 1, g t)) :=
    tendsto_integral_truncByIndex_atTop k hk_meas g hg_int
  have hEventually :
      ∀ᶠ N : ℕ in Filter.atTop,
        |(∫ t in Set.Ioc (0 : ℝ) 1, (if k t ≤ N then g t else 0)) -
          (∫ t in Set.Ioc (0 : ℝ) 1, g t)| < ε := by
    have hBall :
        ∀ᶠ N : ℕ in Filter.atTop,
          (∫ t in Set.Ioc (0 : ℝ) 1, (if k t ≤ N then g t else 0)) ∈
            Metric.ball (∫ t in Set.Ioc (0 : ℝ) 1, g t) ε :=
      hconv.eventually (Metric.ball_mem_nhds _ hε)
    refine hBall.mono ?_
    intro N hN
    simpa [Metric.mem_ball, Real.dist_eq] using hN
  rcases (Filter.eventually_atTop.1 hEventually) with ⟨N0, hN0⟩
  refine ⟨N0, ?_⟩
  have hlt :
      |(∫ t in Set.Ioc (0 : ℝ) 1, (if k t ≤ N0 then g t else 0)) -
        (∫ t in Set.Ioc (0 : ℝ) 1, g t)| < ε := hN0 N0 (le_rfl)
  have hle :
      -ε <
        (∫ t in Set.Ioc (0 : ℝ) 1, (if k t ≤ N0 then g t else 0)) -
          (∫ t in Set.Ioc (0 : ℝ) 1, g t) := (abs_lt.mp hlt).1
  linarith

/--
Under the hypotheses of
`exists_measurable_selected_boundaryFunctionalIndex_integral_sub_le_of_countable_rep`, for every
`ε > 0` there is a measurable `g`, integrable on `(0,1]`, with `g t = |BF({u > t}, Fseq k)|` for
some `k` at each `t`, and

`∫_{(0,1]} Per_γ({u > t}).toReal dt - ε ≤ ∫_{(0,1]} g`.
-/
lemma exists_measurable_selected_boundaryFunctionalProfile_integral_sub_le_of_countable_rep
    (u : (Fin n → ℝ) → ℝ)
    (Fseq : ℕ → GaussianTestField n)
    (hmeasBoundary :
      ∀ k : ℕ,
        Measurable (fun t : ℝ =>
          gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))))
    (hrep :
      ∀ t : ℝ,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) =
          sSup
            (Set.range fun k : ℕ =>
              ENNReal.ofReal
                |gaussianBoundaryFunctional (n := n)
                    (A := superlevelSet (n := n) u t)
                    (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|))
    (hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ,
      Measurable g ∧
      MeasureTheory.Integrable g (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
      (∀ t : ℝ, ∃ k : ℕ,
        g t =
          |gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) ∧
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
        ∫ t in Set.Ioc (0 : ℝ) 1, g t := by
  rcases exists_measurable_selected_boundaryFunctionalProfile_sub_le_of_countable_rep
      (n := n) (u := u) Fseq hmeasBoundary hrep hε with ⟨g, hg_meas, hsub, hchoice⟩
  have hbound_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        |g t| ≤ (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal := by
    filter_upwards [hfin_ae] with t ht
    rcases hchoice t with ⟨k, hk⟩
    have hle_enn :
        ENNReal.ofReal
          |gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))| ≤
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t) :=
      ofReal_abs_gaussianBoundaryFunctional_le_gaussianPerimeter
        (n := n) (A := superlevelSet (n := n) u t) (F := Fseq k)
    have hle_real :
        |gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))| ≤
          (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal ht).1 hle_enn
    simpa [hk]
      using hle_real
  have hnorm_le_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        ‖g t‖ ≤ (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal := by
    filter_upwards [hbound_ae] with t ht
    simpa [Real.norm_eq_abs, abs_of_nonneg (ENNReal.toReal_nonneg)] using ht
  have hg_int :
      MeasureTheory.Integrable g (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    MeasureTheory.Integrable.mono' hint hg_meas.aestronglyMeasurable hnorm_le_ae
  have hconst_int :
      MeasureTheory.Integrable (fun _ : ℝ => ε)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    simp
  have hsub_int :
      MeasureTheory.Integrable
        (fun t : ℝ => (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal - ε)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    hint.sub hconst_int
  have hmono :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal - ε) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1, g t := by
    exact MeasureTheory.integral_mono_ae hsub_int hg_int (Filter.Eventually.of_forall hsub)
  have hsplit :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal - ε) =
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε := by
    rw [MeasureTheory.integral_sub hint hconst_int]
    simp
  refine ⟨g, hg_meas, hg_int, hchoice, ?_⟩
  simpa [hsplit] using hmono

/--
If `Per_γ(A) < ∞`, then for every `ε > 0` some test field `F` has
`Per_γ(A).toReal - ε ≤ |BF(A, F)|`.
-/
lemma exists_gaussianTestField_sub_le_abs_boundaryFunctional_of_finitePerimeter
    (A : Set (Rn(n)))
    (hA_fin : gaussianPerimeter (n := n) A ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : GaussianTestField n,
      (gaussianPerimeter (n := n) A).toReal - ε ≤
        |gaussianBoundaryFunctional (n := n)
            (A := A) (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| := by
  let pPerim : ENNReal := gaussianPerimeter (n := n) A
  let Tset : Set ENNReal :=
    {I : ENNReal |
        ∃ F : GaussianTestField n,
          I = ENNReal.ofReal
            (gaussianBoundaryFunctional (n := n)
                (A := A) (F := (F : (Fin n → ℝ) → (Fin n → ℝ))))} ∪ {0}
  by_cases hnonpos : pPerim.toReal - ε ≤ 0
  · let F0 : GaussianTestField n :=
      { field := 0
        contDiff := by
          change ContDiff ℝ 1 (fun _ : Fin n → ℝ => (0 : Fin n → ℝ))
          exact contDiff_const
        hasCompactSupport := by
          change HasCompactSupport (fun _ : Fin n → ℝ => (0 : Fin n → ℝ))
          exact HasCompactSupport.zero
        l2Norm_le_one := by
          intro x
          simp [l2Norm] }
    refine ⟨F0, ?_⟩
    have habs_nonneg :
        0 ≤ |gaussianBoundaryFunctional (n := n)
          (A := A) (F := (F0 : (Fin n → ℝ) → (Fin n → ℝ)))| := abs_nonneg _
    exact le_trans hnonpos habs_nonneg
  · have hpos : 0 < pPerim.toReal - ε := lt_of_not_ge hnonpos
    have hqpos : 0 < pPerim.toReal := by linarith
    have hlt_real : pPerim.toReal - ε < pPerim.toReal := by linarith
    have hlt_enn :
        ENNReal.ofReal (pPerim.toReal - ε) < pPerim := by
      have htmp :
          ENNReal.ofReal (pPerim.toReal - ε) < ENNReal.ofReal pPerim.toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hqpos).2 hlt_real
      simpa [pPerim, ENNReal.ofReal_toReal hA_fin] using htmp
    have hlt_sup : ENNReal.ofReal (pPerim.toReal - ε) < sSup Tset := by
      simpa [pPerim, Tset, gaussianPerimeter] using hlt_enn
    rcases (lt_sSup_iff.mp hlt_sup) with ⟨I, hI_mem, hI_lt⟩
    rcases hI_mem with hI_mem | hI_zero
    · rcases hI_mem with ⟨F, rfl⟩
      have hreal_lt :
          pPerim.toReal - ε <
            gaussianBoundaryFunctional (n := n)
              (A := A) (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) := by
        exact ((ENNReal.ofReal_lt_ofReal_iff').1 hI_lt).1
      refine ⟨F, ?_⟩
      exact le_trans (le_of_lt hreal_lt) (le_abs_self _)
    · rcases Set.mem_singleton_iff.mp hI_zero with hI0
      have hcontra : ¬ ENNReal.ofReal (pPerim.toReal - ε) < (0 : ENNReal) := by
        simp only [not_lt_zero, not_false_eq_true]
      exact (hcontra (by simp [hI0] at hI_lt)).elim

/--
The signed version for measurable `A`: if `Per_γ(A) < ∞`, then for every `ε > 0` some test field
`F` has `Per_γ(A).toReal - ε ≤ BF(A, F)` (replace `F` by `-F` if needed).
-/
lemma exists_gaussianTestField_sub_le_boundaryFunctional_of_finitePerimeter
    (A : Set (Rn(n)))
    (hA_meas : MeasurableSet A)
    (hA_fin : gaussianPerimeter (n := n) A ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : GaussianTestField n,
      (gaussianPerimeter (n := n) A).toReal - ε ≤
        gaussianBoundaryFunctional (n := n)
          (A := A) (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) := by
  rcases exists_gaussianTestField_sub_le_abs_boundaryFunctional_of_finitePerimeter
      (n := n) (A := A) hA_fin hε with ⟨F, hFabs⟩
  by_cases hnonneg :
      0 ≤ gaussianBoundaryFunctional (n := n)
        (A := A) (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))
  · refine ⟨F, ?_⟩
    simpa [abs_of_nonneg hnonneg] using hFabs
  · have hlt :
      gaussianBoundaryFunctional (n := n)
          (A := A) (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) < 0 :=
      lt_of_not_ge hnonneg
    have hneg :
        gaussianBoundaryFunctional (n := n)
            (A := A) (F := ((GaussianTestField.neg F) : (Fin n → ℝ) → (Fin n → ℝ))) =
          - gaussianBoundaryFunctional (n := n)
              (A := A) (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) := by
      simpa [GaussianTestField.neg] using
        (gaussianBoundaryFunctional_neg_of_measurable
          (n := n) (A := A) hA_meas
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) F.contDiff F.hasCompactSupport)
    refine ⟨GaussianTestField.neg F, ?_⟩
    have htoNeg :
        (gaussianPerimeter (n := n) A).toReal - ε ≤
          - gaussianBoundaryFunctional (n := n)
              (A := A) (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) := by
      simpa [abs_of_neg hlt] using hFabs
    simpa [hneg] using htoNeg

/--
The case `A = {u > t}` of `exists_gaussianTestField_sub_le_boundaryFunctional_of_finitePerimeter`.
-/
lemma exists_gaussianTestField_sub_le_boundaryFunctional_superlevelSet_of_finitePerimeter
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (t : ℝ)
    (hfin :
      gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : GaussianTestField n,
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal - ε ≤
        gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) := by
  refine exists_gaussianTestField_sub_le_boundaryFunctional_of_finitePerimeter
    (n := n) (A := superlevelSet (n := n) u t) ?_ hfin hε
  exact measurableSet_superlevelSet (n := n) hu_meas t

/--
If `Per_γ({u > t}) < ∞` for a.e. `t ∈ (0,1]`, then for every `ε > 0` and a.e. `t ∈ (0,1]` some
test field `F` has `Per_γ({u > t}).toReal - ε ≤ BF({u > t}, F)`.
-/
lemma ae_exists_gaussianTestField_sub_le_boundaryFunctional_superlevelSet_of_ae_finitePerimeter
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
      ∃ F : GaussianTestField n,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal - ε ≤
          gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) := by
  filter_upwards [hfin_ae] with t hfin
  exact exists_gaussianTestField_sub_le_boundaryFunctional_superlevelSet_of_finitePerimeter
    (n := n) (u := u) hu_meas t hfin hε

/-- `∫⁻_{(0,1]} ENNReal.ofReal |BF({u > t}, F)| dt ≤ ∫⁻_{(0,1]} Per_γ({u > t}) dt`. -/
lemma lintegral_ofReal_abs_boundaryFunctional_superlevelSet_le
    (u : (Fin n → ℝ) → ℝ)
    (F : GaussianTestField n) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
      ENNReal.ofReal
        |gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|) ≤
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) := by
  refine MeasureTheory.lintegral_mono ?_
  intro t
  exact ofReal_abs_gaussianBoundaryFunctional_le_gaussianPerimeter
    (n := n) (A := superlevelSet (n := n) u t) (F := F)

/-- For measurable `u` and a test field `F`, `t ↦ BF({u > t}, F)` is integrable on `(0,1]`. -/
lemma integrable_boundaryFunctional_superlevelSet
    (u : (Fin n → ℝ) → ℝ)
    (F : GaussianTestField n)
    (hu_meas : Measurable u) :
    MeasureTheory.Integrable (fun t : ℝ =>
      gaussianBoundaryFunctional (n := n)
        (A := superlevelSet (n := n) u t)
        (F := (F : (Fin n → ℝ) → (Fin n → ℝ))))
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  let h : (Fin n → ℝ) → ℝ := fun x =>
    gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x
  have hh_meas : Measurable h := by
    simpa [h] using (continuous_gaussianDiv (n := n) F.contDiff).measurable
  have hh_int : MeasureTheory.Integrable h (gaussianPi n) := by
    change MeasureTheory.Integrable
      (fun x : Fin n → ℝ => gaussianDiv (n := n)
        (F : (Fin n → ℝ) → (Fin n → ℝ)) x)
      (MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    exact integrable_gaussianDiv_of_contDiff_hasCompactSupport (n := n)
      (hFdiff := F.contDiff) (hF := F.hasCompactSupport)
  have hprod_int :
      MeasureTheory.Integrable
        (fun p : (Fin n → ℝ) × ℝ =>
          gaussianIndicator (n := n) (superlevelSet (n := n) u p.2) p.1 * h p.1)
        ((gaussianPi n).prod (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
    Gaussian.Coarea.integrable_superlevel_indicator_mul (n := n)
      (f := u) (h := h) hu_meas hh_meas hh_int
  have hinner_int :
      MeasureTheory.Integrable
        (fun t : ℝ =>
          ∫ x : Fin n → ℝ,
            gaussianIndicator (n := n) (superlevelSet (n := n) u t) x * h x ∂(gaussianPi n))
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    simpa using
      (MeasureTheory.Integrable.integral_prod_right
        (μ := gaussianPi n)
        (ν := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))
        (f := fun p : (Fin n → ℝ) × ℝ =>
          gaussianIndicator (n := n) (superlevelSet (n := n) u p.2) p.1 * h p.1)
        hprod_int)
  have hinner :
      (fun t : ℝ =>
        ∫ x : Fin n → ℝ,
          gaussianIndicator (n := n) (superlevelSet (n := n) u t) x * h x ∂(gaussianPi n)) =
      (fun t : ℝ =>
        gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))) := by
    funext t
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    by_cases hx : x ∈ superlevelSet (n := n) u t
    · simp [gaussianIndicator, setIndicator', h, hx]
    · simp [gaussianIndicator, setIndicator', h, hx]
  simpa [hinner] using hinner_int

/-- For measurable `u : ℝⁿ → [0,1]` and a test field `F`,
`ENNReal.ofReal |∫ u · div_γ F dγ| ≤ ∫⁻_{(0,1]} Per_γ({u > t}) dt`. -/
lemma ofReal_abs_integral_mul_gaussianDiv_le_lintegral_gaussianPerimeter_superlevel
    (u : (Fin n → ℝ) → ℝ)
    (F : GaussianTestField n)
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1) :
    ENNReal.ofReal
      |∫ x : Fin n → ℝ, u x * gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x
        ∂(gaussianPi n)| ≤
      ∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) := by
  let g : ℝ → ℝ := fun t =>
    gaussianBoundaryFunctional (n := n)
      (A := superlevelSet (n := n) u t)
      (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))
  have hrepr :
      (∫ t in Set.Ioc (0 : ℝ) 1, g t) =
        ∫ x : Fin n → ℝ, u x * gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x
          ∂(gaussianPi n) := by
    simpa [g] using
      integral_boundaryFunctional_superlevelSet_eq_integral_mul_gaussianDiv
        (n := n) (u := u) (F := F) hu_meas hu01
  have hg_int :
      MeasureTheory.Integrable g (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    simpa [g] using
      integrable_boundaryFunctional_superlevelSet (n := n) (u := u) (F := F) hu_meas
  have hAbsInt_le :
      ENNReal.ofReal |∫ t in Set.Ioc (0 : ℝ) 1, g t| ≤
        ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal |g t| := by
    have hnorm_le :
        ‖∫ t in Set.Ioc (0 : ℝ) 1, g t‖ ≤ ∫ t in Set.Ioc (0 : ℝ) 1, ‖g t‖ := by
      simpa using
        (MeasureTheory.norm_integral_le_integral_norm (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))
          (f := g))
    have h_ofReal :
        ENNReal.ofReal ‖∫ t in Set.Ioc (0 : ℝ) 1, g t‖ ≤
          ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) 1, ‖g t‖) :=
      ENNReal.ofReal_le_ofReal hnorm_le
    have h_eq_lintegral :
        ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) 1, ‖g t‖) =
          ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ‖g t‖ := by
      have h_enorm :
          ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) 1, ‖g t‖) =
            ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖g t‖ₑ := by
        simpa using
          (MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm
            (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) (f := g) hg_int)
      calc
        ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) 1, ‖g t‖)
            = ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖g t‖ₑ := h_enorm
        _ = ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ‖g t‖ := by
              refine MeasureTheory.lintegral_congr_ae ?_
              filter_upwards with t
              simpa [Real.norm_eq_abs] using (Real.enorm_eq_ofReal_abs (g t))
    calc
      ENNReal.ofReal |∫ t in Set.Ioc (0 : ℝ) 1, g t|
          = ENNReal.ofReal ‖∫ t in Set.Ioc (0 : ℝ) 1, g t‖ := by simp [Real.norm_eq_abs]
      _ ≤ ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) 1, ‖g t‖) := h_ofReal
      _ = ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ‖g t‖ := h_eq_lintegral
      _ = ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal |g t| := by
            refine MeasureTheory.lintegral_congr_ae ?_
            filter_upwards with t
            simp [Real.norm_eq_abs]
  have hPer_le :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal |g t|) ≤
        ∫⁻ t in Set.Ioc (0 : ℝ) 1,
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t) := by
    simpa [g] using
      lintegral_ofReal_abs_boundaryFunctional_superlevelSet_le
        (n := n) (u := u) (F := F)
  calc
    ENNReal.ofReal
        |∫ x : Fin n → ℝ, u x * gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x
            ∂(gaussianPi n)| =
      ENNReal.ofReal |∫ t in Set.Ioc (0 : ℝ) 1, g t| := by
        simp [hrepr]
    _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal |g t| := hAbsInt_le
    _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) := hPer_le

/-- Lower Gaussian coarea bound: for `C¹`, measurable `u : ℝⁿ → [0,1]` with `‖∇u‖₂` integrable,
`ENNReal.ofReal (∫ ‖∇u‖₂ dγ) ≤ ∫⁻_{t∈(0,1]} Per_γ({u > t}) dt`. -/
lemma gaussian_coarea_contDiff_Ioc_ge_strict_lintegral
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ =>
        l2Norm (n := n) (fun i => gradient' u x i)) (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1) :
    ENNReal.ofReal
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
      ∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) := by
  let pPerim : ENNReal :=
    ∫⁻ t in Set.Ioc (0 : ℝ) 1,
      gaussianPerimeter (n := n) (superlevelSet (n := n) u t)
  by_cases hpTop : pPerim = (⊤ : ENNReal)
  · simp [pPerim, hpTop]
  · have hpFinite : pPerim ≠ ⊤ := hpTop
    have hGrad_le :
        (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
          pPerim.toReal := by
      refine le_of_forall_pos_le_add ?_
      intro ε hε
      rcases exists_gaussianTestField_integral_l2Norm_grad_sub_le_integral_dot
          (n := n) (u := u) hu_smooth hu_int (ε := ε / 2) (hε := by linarith) with ⟨F, hFdot⟩
      have hPair :
          (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) - ε / 2 ≤
            |∫ x : Fin n → ℝ, u x * gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x ∂(gaussianPi n)| := by
        exact le_trans hFdot
          (integral_grad_dot_le_abs_integral_mul_gaussianDiv (n := n) (u := u) hu_smooth F)
      have hBoundENN :
          ENNReal.ofReal
            |∫ x : Fin n → ℝ, u x * gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x
                ∂(gaussianPi n)| ≤ pPerim := by
        simpa [pPerim] using
          ofReal_abs_integral_mul_gaussianDiv_le_lintegral_gaussianPerimeter_superlevel
            (n := n) (u := u) (F := F) hu_meas hu01
      have hBoundReal :
          |∫ x : Fin n → ℝ, u x * gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x
              ∂(gaussianPi n)| ≤ pPerim.toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hpFinite).1 hBoundENN
      have hstep :
          (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) - ε / 2 ≤
            pPerim.toReal :=
        le_trans hPair hBoundReal
      linarith
    exact (ENNReal.ofReal_le_iff_le_toReal hpFinite).2 hGrad_le

/-- If `t ↦ |BF({u > t}, F)|` is integrable on `(0,1]`, `Per_γ({u > t})` is finite for a.e.
`t ∈ (0,1]` and its `toReal` is integrable there, then
`∫_{(0,1]} |BF({u > t}, F)| dt ≤ ∫_{(0,1]} Per_γ({u > t}).toReal dt`. -/
lemma integral_abs_boundaryFunctional_superlevelSet_le
    (u : (Fin n → ℝ) → ℝ)
    (F : GaussianTestField n)
    (habs_int :
      MeasureTheory.Integrable (fun t : ℝ =>
        |gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      |gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal := by
  refine MeasureTheory.integral_mono_ae habs_int hint ?_
  · filter_upwards [hfin_ae] with t ht
    exact abs_gaussianBoundaryFunctional_le_gaussianPerimeter_toReal
      (n := n) (A := superlevelSet (n := n) u t) (F := F) ht

/-- Under the hypotheses of `integral_abs_boundaryFunctional_superlevelSet_le`, for measurable
`u : ℝⁿ → [0,1]`, `|∫ u · div_γ F dγ| ≤ ∫_{(0,1]} Per_γ({u > t}).toReal dt`. -/
lemma abs_integral_mul_gaussianDiv_le_integral_perimeter_toReal
    (u : (Fin n → ℝ) → ℝ)
    (F : GaussianTestField n)
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (habs_int :
      MeasureTheory.Integrable (fun t : ℝ =>
        |gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    |∫ x : Fin n → ℝ, u x * gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x ∂(gaussianPi n)| ≤
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal := by
  have hrepr :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))) =
        ∫ x : Fin n → ℝ, u x * gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x ∂(gaussianPi n) :=
    integral_boundaryFunctional_superlevelSet_eq_integral_mul_gaussianDiv
      (n := n) (u := u) (F := F) hu_meas hu01
  calc
    |∫ x : Fin n → ℝ, u x * gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x ∂(gaussianPi n)| =
        |∫ t in Set.Ioc (0 : ℝ) 1,
          gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| := by
              simp [hrepr]
    _ ≤ ∫ t in Set.Ioc (0 : ℝ) 1,
          |gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| := by
            simpa using
              (MeasureTheory.abs_integral_le_integral_abs
                (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))
                (f := fun t : ℝ =>
                  gaussianBoundaryFunctional (n := n)
                    (A := superlevelSet (n := n) u t)
                    (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))))
    _ ≤ ∫ t in Set.Ioc (0 : ℝ) 1,
          (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal :=
        integral_abs_boundaryFunctional_superlevelSet_le
          (n := n) (u := u) (F := F) habs_int hfin_ae hint

/-- For measurable `u` and a test field `F`, `t ↦ |BF({u > t}, F)|` is integrable on `(0,1]`. -/
lemma integrable_abs_boundaryFunctional_superlevelSet
    (u : (Fin n → ℝ) → ℝ)
    (F : GaussianTestField n)
    (hu_meas : Measurable u) :
    MeasureTheory.Integrable (fun t : ℝ =>
      |gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|)
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  exact (integrable_boundaryFunctional_superlevelSet
    (n := n) (u := u) (F := F) hu_meas).abs

/--
The truncation bound `integral_truncSelectedIndex_le_sum_integral_abs_boundaryFunctional` for
measurable `u`, with the integrability hypotheses supplied by
`integrable_abs_boundaryFunctional_superlevelSet`.
-/
lemma integral_truncSelectedIndex_le_sum_integral_abs_boundaryFunctional_of_measurable
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (Fseq : ℕ → GaussianTestField n)
    (k : ℝ → ℕ)
    (hk_meas : Measurable k)
    (N : ℕ) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (if k t ≤ N then
        |gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq (k t)) : (Fin n → ℝ) → (Fin n → ℝ)))|
      else 0)) ≤
      Finset.sum (Finset.range (N + 1)) (fun j =>
        ∫ t in Set.Ioc (0 : ℝ) 1,
          |gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))|) := by
  refine integral_truncSelectedIndex_le_sum_integral_abs_boundaryFunctional
    (n := n) (u := u) hu_meas Fseq k hk_meas N ?_
  intro j hj
  exact integrable_abs_boundaryFunctional_superlevelSet
    (n := n) (u := u) (F := Fseq j) hu_meas

/--
Assume each profile `t ↦ BF({u > t}, Fseq k)` is measurable,
`Per_γ({u > t}) = sup_k ENNReal.ofReal |BF({u > t}, Fseq k)|` for all `t`, `Per_γ({u > t})` is
finite for a.e. `t ∈ (0,1]`, and `t ↦ Per_γ({u > t}).toReal` is integrable on `(0,1]`. Then for
every `ε > 0` there are `S : ℝ` and `N : ℕ` with
`∫_{(0,1]} Per_γ({u > t}).toReal dt - ε ≤ S` and
`S - ε ≤ ∑_{j=0}^N ∫_{(0,1]} |BF({u > t}, Fseq j)| dt`.

This bounds the perimeter integral by a finite sum over several test fields, not by a single one.
-/
lemma exists_selectedProfileGlobalizationData_of_countable_rep
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (Fseq : ℕ → GaussianTestField n)
    (hmeasBoundary :
      ∀ k : ℕ,
        Measurable (fun t : ℝ =>
          gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))))
    (hrep :
      ∀ t : ℝ,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) =
          sSup
            (Set.range fun k : ℕ =>
              ENNReal.ofReal
                |gaussianBoundaryFunctional (n := n)
                    (A := superlevelSet (n := n) u t)
                    (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|))
    (hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    ∀ ε > 0,
      ∃ S : ℝ,
        (∫ t in Set.Ioc (0 : ℝ) 1,
          (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤ S ∧
        ∃ N : ℕ,
          S - ε ≤
            Finset.sum (Finset.range (N + 1)) (fun j =>
              ∫ t in Set.Ioc (0 : ℝ) 1,
                |gaussianBoundaryFunctional (n := n)
                    (A := superlevelSet (n := n) u t)
                    (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))|) := by
  intro ε hε
  rcases exists_measurable_selected_boundaryFunctionalIndex_integral_sub_le_of_countable_rep
      (n := n) (u := u) Fseq hmeasBoundary hrep hfin_ae hint (ε := ε / 2) (hε := by positivity)
      with ⟨k, hk_meas, hsel_int, hsub_int⟩
  let g : ℝ → ℝ := fun t =>
    |gaussianBoundaryFunctional (n := n)
        (A := superlevelSet (n := n) u t)
        (F := ((Fseq (k t)) : (Fin n → ℝ) → (Fin n → ℝ)))|
  rcases exists_nat_integral_truncByIndex_sub_le
      (k := k) hk_meas (g := g)
      (by simpa [g] using hsel_int)
      (ε := ε / 2) (hε := by positivity) with ⟨N, hN⟩
  have htrunc_le :
      (∫ t in Set.Ioc (0 : ℝ) 1, (if k t ≤ N then g t else 0)) ≤
        Finset.sum (Finset.range (N + 1)) (fun j =>
          ∫ t in Set.Ioc (0 : ℝ) 1,
            |gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))|) := by
    simpa [g] using
      integral_truncSelectedIndex_le_sum_integral_abs_boundaryFunctional_of_measurable
        (n := n) (u := u) hu_meas Fseq k hk_meas N
  refine ⟨∫ t in Set.Ioc (0 : ℝ) 1, g t, ?_, N, ?_⟩
  · linarith
  · have hS :
        (∫ t in Set.Ioc (0 : ℝ) 1, g t) - ε / 2 ≤
          Finset.sum (Finset.range (N + 1)) (fun j =>
            ∫ t in Set.Ioc (0 : ℝ) 1,
              |gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))|) := by
      exact le_trans hN htrunc_le
    linarith

/--
For measurable `u` whose superlevel perimeters are a.e. finite and integrable on `(0,1]`, assume
`hupgrade`: for every sequence `Fseq`, every `ε > 0`, `S` and `N`, a lower bound
`S - ε ≤ ∑_{j=0}^N ∫_{(0,1]} |BF({u > t}, Fseq j)| dt` implies
`S - ε ≤ |∫_{(0,1]} BF({u > t}, Fseq k) dt|` for some `k`. Then there is a sequence `Fseq` such
that for every `ε > 0` some `k` has
`∫_{(0,1]} Per_γ({u > t}).toReal dt - ε ≤ |∫_{(0,1]} BF({u > t}, Fseq k) dt|`.

`hupgrade` is a strong universal assumption. It fails whenever
`a = ∫_{(0,1]} |BF({u > t}, F)| dt > 0` for some test field `F`: take `Fseq` constantly `F`,
`N = 1` and `S = 2a + ε`.
-/
theorem strictCoareaIoc_hdualCountExists_of_countable_rep_strictFiniteInputs_and_upgrade
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hupgrade :
      ∀ (Fseq : ℕ → GaussianTestField n) (ε : ℝ),
        0 < ε →
        ∀ S : ℝ, ∀ N : ℕ,
          S - ε ≤
            Finset.sum (Finset.range (N + 1)) (fun j =>
              ∫ t in Set.Ioc (0 : ℝ) 1,
                |gaussianBoundaryFunctional (n := n)
                    (A := superlevelSet (n := n) u t)
                    (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))|) →
          ∃ k : ℕ,
            S - ε ≤
              |∫ t in Set.Ioc (0 : ℝ) 1,
                gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) :
    ∃ Fseq : ℕ → GaussianTestField n,
      ∀ ε > 0,
        ∃ k : ℕ,
          (∫ t in Set.Ioc (0 : ℝ) 1,
            (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
            |∫ t in Set.Ioc (0 : ℝ) 1,
              gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))| := by
  rcases exists_countable_superlevel_rep_of_measurable (n := n) (u := u) hu_meas
      with ⟨Fseq, hrep⟩
  have hmeasBoundary :
      ∀ k : ℕ,
        Measurable (fun t : ℝ =>
          gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))) := by
    intro k
    exact measurable_boundaryFunctional_superlevelSet
      (n := n) (u := u) (F := Fseq k) hu_meas
  have hglobal :
      ∀ ε > 0,
        ∃ S : ℝ,
          (∫ t in Set.Ioc (0 : ℝ) 1,
            (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤ S ∧
          ∃ k : ℕ,
            S - ε ≤
              |∫ t in Set.Ioc (0 : ℝ) 1,
                gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))| := by
    intro ε hε
    rcases exists_selectedProfileGlobalizationData_of_countable_rep
        (n := n) (u := u) hu_meas Fseq hmeasBoundary hrep hfin_ae hint (ε := ε / 2)
        (by positivity)
        with ⟨S, hSleft, N, hSsum⟩
    rcases hupgrade Fseq (ε / 2) (by positivity) S N hSsum with ⟨k, hk⟩
    refine ⟨S, ?_, k, ?_⟩
    · linarith
    · linarith
  refine ⟨Fseq, ?_⟩
  intro ε hε
  exact strictCoareaIoc_hdualCount_of_selectedProfileGlobalization
    (n := n) (u := u) Fseq hglobal ε hε


end
end Gaussian
