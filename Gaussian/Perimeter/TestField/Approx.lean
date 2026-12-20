import Gaussian.Perimeter.Basic
import Gaussian.Perimeter.L2
import ForMathlib.Analysis.PiNormCoord
import ForMathlib.MeasureTheory.RegularBumpApprox
import ForMathlib.Topology.MetricSpace.DisjointBumps
import ForMathlib.MeasureTheory.IndicatorDisjointApprox
import Gaussian.Perimeter.TestField.DisjointSumBound
import Gaussian.Perimeter.TestField.DisjointC1cApprox
import ForMathlib.MeasureTheory.BoundedDensityIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Basic
import Mathlib.Topology.Bases

/-!
# Approximation of bounded measurable fields by `GaussianTestField`

Given a regular finite measure `μ` on `ℝⁿ` and an a.e. strongly measurable field `ν : ℝⁿ → ℝⁿ`
with `‖ν‖₂ ≤ 1` `μ`-a.e., there are compactly supported `C¹` fields `F` with `‖F‖₂ ≤ 1` pointwise
that approximate `ν` in `L¹(μ)` (`exists_approx_l1_of_aestronglyMeasurable_l2Norm_le_one`). This
is the approximation step used in `Gaussian.Perimeter.GaussGreenFromCoord` to compare a total
variation with `gaussianPerimeter`.

The proof first treats simple fields (`exists_approx_l1_of_simpleFunc_l2Norm_le_one`): each fiber
indicator is approximated by a continuous compactly supported bump, the bumps having disjoint
supports, and the bumps are then replaced by nearby `C¹` bumps. The general case is reduced to
simple fields by projecting onto the unit ball (`projL2Ball`) and `SimpleFunc.approxOn`.
-/

namespace Gaussian

open scoped BigOperators
open scoped CompactlySupported
open scoped ZeroAtInfty
open _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local instance instSubC0TestFieldApprox : Sub (C₀(Fin n → ℝ, ℝ)) :=
  ZeroAtInftyContinuousMap.instSub
local instance instAddGroupC0TestFieldApprox : AddGroup (C₀(Fin n → ℝ, ℝ)) :=
  ZeroAtInftyContinuousMap.instAddGroup
local instance instNormedAddCommGroupC0TestFieldApprox : NormedAddCommGroup (C₀(Fin n → ℝ, ℝ)) :=
  ZeroAtInftyContinuousMap.instNormedAddCommGroup
local instance instNormedSpaceC0TestFieldApprox : NormedSpace ℝ (C₀(Fin n → ℝ, ℝ)) :=
  ZeroAtInftyContinuousMap.instNormedSpace

namespace GaussianTestField

variable {μ : Measure (Fin n → ℝ)}

section Helpers

open scoped BigOperators

/-- Projection onto the ℓ2 unit ball (identity on the ball, radial projection outside). -/
def projL2Ball (v : Fin n → ℝ) : Fin n → ℝ :=
  ite (l2Norm (n := n) v ≤ 1) v ((l2Norm (n := n) v)⁻¹ • v)

lemma measurable_projL2Ball : Measurable (projL2Ball (n := n)) := by
  classical
  refine Measurable.ite ?_ measurable_id ?_
  · exact measurableSet_le (measurable_l2Norm (n := n)) measurable_const
  · have hInv : Measurable fun v : Fin n → ℝ => (l2Norm (n := n) v)⁻¹ :=
      (measurable_l2Norm (n := n)).inv
    change Measurable fun v : Fin n → ℝ => (l2Norm (n := n) v)⁻¹ • v
    exact hInv.smul measurable_id

lemma projL2Ball_eq_of_l2Norm_le_one {v : Fin n → ℝ} (hv : l2Norm (n := n) v ≤ 1) :
    projL2Ball (n := n) v = v := by
  simp [projL2Ball, hv]

lemma norm_le_l2Norm (v : Fin n → ℝ) : ‖v‖ ≤ l2Norm (n := n) v := by
  classical
  -- `‖v‖` is the sup norm; bound each coordinate's absolute value by `l2Norm v`.
  have hv0 : 0 ≤ l2Norm (n := n) v := by simp [l2Norm]
  simp [Pi.norm_def]
  have hsup :
      (Finset.univ.sup fun i : Fin n => ‖v i‖₊) ≤ ⟨l2Norm (n := n) v, hv0⟩ := by
    refine Finset.sup_le ?_
    intro i hi
    have : ‖v i‖ ≤ l2Norm (n := n) v := by
      simpa [Real.norm_eq_abs] using abs_coord_le_l2Norm (n := n) v i
    exact (NNReal.coe_le_coe.2 this)
  exact_mod_cast hsup

lemma l2Norm_projL2Ball_le_one (v : Fin n → ℝ) :
    l2Norm (n := n) (projL2Ball (n := n) v) ≤ 1 := by
  classical
  by_cases hv : l2Norm (n := n) v ≤ 1
  · simp [projL2Ball, hv]
  · have hvpos : 0 < l2Norm (n := n) v := by
      have : l2Norm (n := n) v ≠ 0 := by
        intro h0
        have : l2Norm (n := n) v ≤ 1 := by simp [h0]
        exact hv this
      exact lt_of_le_of_ne (by simp [l2Norm]) (Ne.symm this)
    have hlt : 1 < l2Norm (n := n) v := lt_of_not_ge hv
    have : l2Norm (n := n) ((l2Norm (n := n) v)⁻¹ • v) = 1 := by
      calc
        l2Norm (n := n) ((l2Norm (n := n) v)⁻¹ • v)
            = |(l2Norm (n := n) v)⁻¹| * l2Norm (n := n) v := by
                simpa using (l2Norm_smul (n := n) (c := (l2Norm (n := n) v)⁻¹) (v := v))
        _ = (l2Norm (n := n) v)⁻¹ * l2Norm (n := n) v := by
              simp [abs_of_pos (inv_pos.2 hvpos)]
        _ = 1 := by
              field_simp [ne_of_gt hvpos]
    have : l2Norm (n := n) (projL2Ball (n := n) v) ≤ 1 := by
      simp [projL2Ball, hv, this.le]
    exact this

lemma l2Norm_sub_projL2Ball_le_of_l2Norm_le_one {u v : Fin n → ℝ}
    (hu : l2Norm (n := n) u ≤ 1) :
    l2Norm (n := n) (v - projL2Ball (n := n) v) ≤ l2Norm (n := n) (v - u) := by
  classical
  by_cases hv : l2Norm (n := n) v ≤ 1
  · -- Inside the ball, the projection is the identity.
    have : projL2Ball (n := n) v = v := by simp [projL2Ball, hv]
    have hnonneg : 0 ≤ l2Norm (n := n) (v - u) := by simp [l2Norm]
    simp [this, l2Norm]
  · -- Outside the ball, `projL2Ball v = v / ‖v‖₂` and `‖v - proj v‖₂ = ‖v‖₂ - 1`.
    have hvlt : 1 < l2Norm (n := n) v := lt_of_not_ge hv
    have hvpos : 0 < l2Norm (n := n) v := lt_trans zero_lt_one hvlt
    have hproj : projL2Ball (n := n) v = (l2Norm (n := n) v)⁻¹ • v := by
      simp [projL2Ball, hv]
    have hdist :
        l2Norm (n := n) (v - projL2Ball (n := n) v) = l2Norm (n := n) v - 1 := by
      have hinv_le : (l2Norm (n := n) v)⁻¹ ≤ 1 := by
        have : (1 : ℝ) ≤ l2Norm (n := n) v := le_of_lt hvlt
        exact inv_le_one_of_one_le₀ this
      have hnonneg : 0 ≤ (1 - (l2Norm (n := n) v)⁻¹) := by linarith
      have habs : |1 - (l2Norm (n := n) v)⁻¹| = 1 - (l2Norm (n := n) v)⁻¹ :=
        abs_of_nonneg hnonneg
      -- `v - inv•v = (1 - inv)•v`.
      have hsub :
          v - (l2Norm (n := n) v)⁻¹ • v = (1 - (l2Norm (n := n) v)⁻¹) • v := by
        funext i
        simp [Pi.sub_apply, Pi.smul_apply, sub_eq_add_neg, add_mul]
      calc
        l2Norm (n := n) (v - projL2Ball (n := n) v)
            = l2Norm (n := n) (v - (l2Norm (n := n) v)⁻¹ • v) := by simp [hproj]
        _ = l2Norm (n := n) ((1 - (l2Norm (n := n) v)⁻¹) • v) := by simp [hsub]
        _ = |1 - (l2Norm (n := n) v)⁻¹| * l2Norm (n := n) v := by
              simpa using (l2Norm_smul (n := n) (c := (1 - (l2Norm (n := n) v)⁻¹)) (v := v))
        _ = (1 - (l2Norm (n := n) v)⁻¹) * l2Norm (n := n) v := by simp [habs]
        _ = l2Norm (n := n) v - 1 := by
              field_simp [ne_of_gt hvpos]
    have hrev :
        l2Norm (n := n) (v - u) ≥ l2Norm (n := n) v - l2Norm (n := n) u :=
      Gaussian.BV.l2Norm_sub_ge_l2Norm_sub_l2Norm (n := n) v u
    have hgap : l2Norm (n := n) v - 1 ≤ l2Norm (n := n) (v - u) := by
      have : l2Norm (n := n) v - 1 ≤ l2Norm (n := n) v - l2Norm (n := n) u := by
        linarith [hu]
      exact le_trans this (by linarith [hrev])
    simpa [hdist] using hgap

end Helpers

section DisjointAssembly

variable {ι : Type*} [DecidableEq ι]

private lemma contDiff_sum_smul_const
    (t : Finset ι) (ψ : ι → C1cScalar n) (c : ι → (Fin n → ℝ)) :
    ContDiff ℝ 1 (fun x : Fin n → ℝ => Finset.sum t fun i => (ψ i x) • c i) := by
  classical
  refine Finset.induction_on t ?_ ?_
  · simpa using (contDiff_const : ContDiff ℝ 1 fun _ : Fin n → ℝ => (0 : Fin n → ℝ))
  · intro i t hi ht
    have hψ : ContDiff ℝ 1 (fun x : Fin n → ℝ => ψ i x) := (ψ i).contDiff
    have hc : ContDiff ℝ 1 (fun _x : Fin n → ℝ => c i) := contDiff_const
    have hterm : ContDiff ℝ 1 (fun x : Fin n → ℝ => (ψ i x) • c i) := by
      change ContDiff ℝ 1 ((fun x : Fin n → ℝ => ψ i x) • fun _x : Fin n → ℝ => c i)
      exact hψ.smul hc
    have hadd : ContDiff ℝ 1
        (fun x : Fin n → ℝ => (ψ i x) • c i + Finset.sum t fun i => (ψ i x) • c i) := by
      change ContDiff ℝ 1
        ((fun x : Fin n → ℝ => (ψ i x) • c i) +
          fun x : Fin n → ℝ => Finset.sum t fun i => (ψ i x) • c i)
      exact hterm.add ht
    simpa [Finset.sum_insert hi] using hadd

private lemma hasCompactSupport_sum_smul_const
    (t : Finset ι) (ψ : ι → C1cScalar n) (c : ι → (Fin n → ℝ)) :
    HasCompactSupport (fun x : Fin n → ℝ => Finset.sum t fun i => (ψ i x) • c i) := by
  classical
  refine Finset.induction_on t ?_ ?_
  · change HasCompactSupport (0 : (Fin n → ℝ) → (Fin n → ℝ))
    exact HasCompactSupport.zero
  · intro i t hi ht
    have hterm : HasCompactSupport (fun x : Fin n → ℝ => (ψ i x) • c i) := by
      -- Scalar has compact support, vector is constant.
      change HasCompactSupport ((ψ i).toFun • fun _x : Fin n → ℝ => c i)
      exact (ψ i).hasCompactSupport.smul_right (f' := fun _x => c i)
    have hadd : HasCompactSupport
        (fun x : Fin n → ℝ => (ψ i x) • c i + Finset.sum t fun i => (ψ i x) • c i) := by
      change HasCompactSupport
        ((fun x : Fin n → ℝ => (ψ i x) • c i) +
          fun x : Fin n → ℝ => Finset.sum t fun i => (ψ i x) • c i)
      exact hterm.add ht
    simpa [Finset.sum_insert hi] using hadd

/-- If the `C¹_c` scalars `ψ i` (`i ∈ t`) satisfy `|ψ i| ≤ 1`, have pairwise disjoint topological
supports, and `‖c i‖₂ ≤ 1`, then `x ↦ ∑ i ∈ t, ψ i x • c i` is a `GaussianTestField`. -/
theorem exists_gaussianTestField_sum_smul_const_of_pairwiseDisjoint
    (t : Finset ι)
    (ψ : ι → C1cScalar n) (c : ι → (Fin n → ℝ))
    (hψabs : ∀ i ∈ t, ∀ x, |ψ i x| ≤ (1 : ℝ))
    (hc : ∀ i ∈ t, l2Norm (n := n) (c i) ≤ (1 : ℝ))
    (hdisj : (t : Set ι).Pairwise (fun i j =>
      Disjoint (tsupport (ψ i : (Fin n → ℝ) → ℝ)) (tsupport (ψ j : (Fin n → ℝ) → ℝ)))) :
    ∃ F : GaussianTestField n,
      (∀ x, F x = Finset.sum t (fun i => (ψ i x) • c i)) := by
  classical
  let field : (Fin n → ℝ) → (Fin n → ℝ) := fun x => Finset.sum t fun i => (ψ i x) • c i
  have hdiff : ContDiff ℝ 1 field := by
    simpa [field] using contDiff_sum_smul_const (n := n) (t := t) (ψ := ψ) (c := c)
  have hcomp : HasCompactSupport field := by
    simpa [field] using hasCompactSupport_sum_smul_const (n := n) (t := t) (ψ := ψ) (c := c)
  have hbound : ∀ x, l2Norm (n := n) (field x) ≤ 1 := by
    intro x
    -- Apply the disjoint-support bound on `C(X, ℝ)` to the continuous maps underlying the `ψ i`.
    let ψC : ι → C(Fin n → ℝ, ℝ) := fun i => ⟨fun x => ψ i x, (ψ i).contDiff.continuous⟩
    have hψabs' : ∀ i ∈ t, ∀ x, |ψC i x| ≤ (1 : ℝ) := by
      intro i hi x
      simpa [ψC] using hψabs i hi x
    have hdisj' : (t : Set ι).Pairwise (fun i j =>
        Disjoint (tsupport (ψC i : (Fin n → ℝ) → ℝ)) (tsupport (ψC j : (Fin n → ℝ) → ℝ))) := by
      intro i hi j hj hij
      simpa [ψC] using hdisj hi hj hij
    have :=
      Gaussian.GaussianTestField.l2Norm_sum_smul_const_le_one_of_pairwiseDisjoint
        (X := (Fin n → ℝ)) (ι := ι) (n := n) (t := t) (φ := ψC) (c := c)
        hψabs' hc hdisj'
    simpa [field, ψC] using this x
  refine ⟨⟨field, hdiff, hcomp, hbound⟩, ?_⟩
  intro x
  rfl

end DisjointAssembly

section Reduction

open scoped BigOperators

section IntegrableHelpers

open _root_.MeasureTheory

variable {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ]

lemma integrable_abs_sub_of_ae_abs_le
    {g h : (Fin n → ℝ) → ℝ} {C : ℝ}
    (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ)
    (hbound : ∀ᵐ x ∂μ, |g x - h x| ≤ C) :
    Integrable (fun x => |g x - h x|) μ := by
  have hsub : Integrable (fun x => g x - h x) μ := by
    refine ForMathlib.MeasureTheory.integrable_of_ae_abs_le_const (μ := μ)
      (g := fun x => g x - h x) (C := C) (hg_meas := hg.sub hh) ?_
    simpa using hbound
  simpa using hsub.abs

omit [IsFiniteMeasure μ] in
lemma ae_abs_indicator_sub_le_two
    (s : Set (Fin n → ℝ))
    (g : (Fin n → ℝ) → ℝ)
    (hgbound : ∀ᵐ x ∂μ, |g x| ≤ (1 : ℝ)) :
    (∀ᵐ x ∂μ,
      |s.indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - g x| ≤ (2 : ℝ)) := by
  filter_upwards [hgbound] with x hxg
  have hind : |s.indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x| ≤ (1 : ℝ) := by
    by_cases hx : x ∈ s <;> simp [Set.indicator, hx]
  have htri :
      |s.indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - g x| ≤
        |s.indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x| + |g x| := by
    -- `|a - b| = |a + (-b)| ≤ |a| + |b|`
    have := norm_add_le (s.indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x) (-g x)
    simpa [Real.norm_eq_abs, sub_eq_add_neg, abs_neg] using this
  nlinarith [htri, hind, hxg]

lemma integrable_abs_indicator_sub_of_ae_abs_le_one
    (s : Set (Fin n → ℝ)) (hs : MeasurableSet s)
    (g : (Fin n → ℝ) → ℝ)
    (hg : AEStronglyMeasurable g μ)
    (hgbound : ∀ᵐ x ∂μ, |g x| ≤ (1 : ℝ)) :
    Integrable (fun x => |s.indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - g x|) μ := by
  have hmeas :
      AEStronglyMeasurable (fun x => s.indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x) μ := by
    simpa using (MeasureTheory.AEStronglyMeasurable.indicator
      (μ := μ) (f := fun _ : (Fin n → ℝ) => (1 : ℝ)) (hfm := aestronglyMeasurable_const) hs)
  have hbound2 :
      ∀ᵐ x ∂μ, |s.indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - g x| ≤ (2 : ℝ) :=
    ae_abs_indicator_sub_le_two (n := n) (μ := μ) s g hgbound
  exact integrable_abs_sub_of_ae_abs_le (n := n) (μ := μ) (g := fun x =>
      s.indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x) (h := g)
    hmeas hg hbound2

end IntegrableHelpers

lemma finset_sum_attach_eq_sum_univ_subtype
    {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (t : Finset α) (f : {x // x ∈ t} → β) :
    (∑ x : {x // x ∈ t}, f x) = Finset.sum t.attach f := by
  rfl

lemma simpleFunc_eq_sum_range_indicator_smul
    (νs : MeasureTheory.SimpleFunc (Fin n → ℝ) (Fin n → ℝ)) :
    ∀ x,
      (∑ y ∈ νs.range,
        ((νs ⁻¹' ({y} : Set (Fin n → ℝ))).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x) • y) =
        νs x := by
  classical
  intro x
  -- Split out the unique `y0 = νs x` in the range.
  let y0 : Fin n → ℝ := νs x
  have hy0 : y0 ∈ νs.range := νs.mem_range_self x
  have hsingle :
      (∑ y ∈ νs.range,
          ((νs ⁻¹' ({y} : Set (Fin n → ℝ))).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x) • y) =
        ((νs ⁻¹' ({y0} : Set (Fin n → ℝ))).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x) • y0 := by
    refine Finset.sum_eq_single y0 ?_ ?_
    · intro y hy hyy0
      have hx : x ∉ (νs ⁻¹' ({y} : Set (Fin n → ℝ))) := by
        intro hx
        have : νs x = y := by simpa using hx
        exact hyy0 (by simpa [y0] using this.symm)
      simp [Set.indicator, hx]
    · intro hnot
      exact (hnot hy0).elim
  -- Evaluate the remaining indicator as `1` at `x`.
  have hx0 : x ∈ (νs ⁻¹' ({y0} : Set (Fin n → ℝ))) := by
    show νs x ∈ ({y0} : Set (Fin n → ℝ))
    simp [y0]
  have : ((νs ⁻¹' ({y0} : Set (Fin n → ℝ))).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x) = 1 := by
    simp [Set.indicator, hx0]
  simp [hsingle, y0]

/-!
### Fibers of simple fields and the error tolerance

These lemmas control the disjoint fibers of a simple field and the tolerance chosen in
`exists_approx_l1_of_simpleFunc_l2Norm_le_one`.
-/

lemma simpleFunc_preimage_singleton_pairwise_disjoint_range
    (νs : MeasureTheory.SimpleFunc (Fin n → ℝ) (Fin n → ℝ)) :
    (νs.range : Set (Fin n → ℝ)).Pairwise (fun y z =>
      Disjoint (νs ⁻¹' ({y} : Set (Fin n → ℝ))) (νs ⁻¹' ({z} : Set (Fin n → ℝ))) ) := by
  intro y hy z hz hyz
  refine Set.disjoint_left.2 ?_
  intro x hxy hxz
  have hy' : νs x = y := by simpa using hxy
  have hz' : νs x = z := by simpa using hxz
  exact hyz (hy'.symm.trans hz')

lemma l2Norm_le_one_of_mem_simpleFunc_range
    (νs : MeasureTheory.SimpleFunc (Fin n → ℝ) (Fin n → ℝ))
    (hνs : ∀ x, l2Norm (n := n) (νs x) ≤ 1)
    {y : Fin n → ℝ} (hy : y ∈ νs.range) :
    l2Norm (n := n) y ≤ 1 := by
  rcases MeasureTheory.SimpleFunc.mem_range.1 hy with ⟨x, rfl⟩
  exact hνs x

/-- The tolerance `ε / (16 · tcard · (M + 1))`. The proof of
`exists_approx_l1_of_simpleFunc_l2Norm_le_one` uses this value with `tcard` the size of the range
of the simple field and `M = μ.real univ`. -/
def bvApprox2EpsBudget (tcard : ℕ) (M : ℝ) (ε : ℝ) : ℝ :=
  ε / (16 * (tcard : ℝ) * (M + 1))

lemma bvApprox2EpsBudget_pos {ε : ℝ} (hε : 0 < ε) {tcard : ℕ} (htcard : 0 < tcard) (M : ℝ)
    (hM0 : 0 ≤ M) :
    0 < bvApprox2EpsBudget (tcard := tcard) (M := M) ε := by
  have htcard' : 0 < (tcard : ℝ) := Nat.cast_pos.2 htcard
  have hM1 : 0 < M + 1 := by linarith
  have hden : 0 < (16 : ℝ) * (tcard : ℝ) * (M + 1) := by nlinarith [htcard', hM1]
  have : bvApprox2EpsBudget (tcard := tcard) (M := M) ε = ε * ((16 : ℝ) * (tcard : ℝ) * (M + 1))⁻¹ := by
    simp [bvApprox2EpsBudget, div_eq_mul_inv, mul_left_comm, mul_comm]
  have hb : 0 < ε * ((16 : ℝ) * (tcard : ℝ) * (M + 1))⁻¹ := by
    exact mul_pos hε (inv_pos.2 hden)
  simpa [this] using hb

lemma bvApprox2_sum_budget
    {tι : Finset α} [DecidableEq α]
    {εt η M ε : ℝ} (hsum : (tι.card : ℝ) * (εt + 2 * η * M) ≤ ε) :
    (Finset.sum tι (fun _i => (εt + 2 * η * M))) ≤ ε := by
  classical
  have : (Finset.sum tι (fun _i => (εt + 2 * η * M))) = (tι.card : ℝ) * (εt + 2 * η * M) := by
    simp [Finset.sum_const]
    ring
  simpa [this] using hsum

lemma integral_abs_sub_le_add_integral_abs_sub_add_integral_abs_sub
    {f g h : (Fin n → ℝ) → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    (∫ x, |f x - h x| ∂μ) ≤ (∫ x, |f x - g x| ∂μ) + (∫ x, |g x - h x| ∂μ) := by
  -- pointwise triangle inequality on `|f-h|`.
  have hpoint : ∀ x, |f x - h x| ≤ |f x - g x| + |g x - h x| := by
    intro x
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      (abs_sub_le (f x) (g x) (h x))
  have hIntL : Integrable (fun x => |f x - h x|) μ := (hf.sub hh).abs
  have hIntR : Integrable (fun x => |f x - g x| + |g x - h x|) μ := by
    exact Integrable.add (hf.sub hg).abs (hg.sub hh).abs
  have hmono : (∫ x, |f x - h x| ∂μ) ≤ ∫ x, (|f x - g x| + |g x - h x|) ∂μ := by
    refine MeasureTheory.integral_mono hIntL hIntR ?_
    intro x
    exact hpoint x
  have hsplit :
      (∫ x, (|f x - g x| + |g x - h x|) ∂μ) =
        (∫ x, |f x - g x| ∂μ) + (∫ x, |g x - h x| ∂μ) := by
    simpa using MeasureTheory.integral_add (μ := μ)
      (f := fun x => |f x - g x|) (g := fun x => |g x - h x|)
      (hf := (hf.sub hg).abs) (hg := (hg.sub hh).abs)
  simpa [hsplit] using hmono

lemma integral_l2Norm_sub_le_finsetSum_integral_abs
    (ι : Type*) [Fintype ι] [DecidableEq ι]
    (ν F : (Fin n → ℝ) → (ι → ℝ))
    (hInt : ∀ i : ι, Integrable (fun x : Fin n → ℝ => |(ν x i) - (F x i)|) μ) :
    (∫ x, (∑ i : ι, |(ν x i) - (F x i)|) ∂μ) =
      ∑ i : ι, ∫ x, |(ν x i) - (F x i)| ∂μ := by
  classical
  simpa using
    (MeasureTheory.integral_finsetSum (μ := μ) (s := (Finset.univ : Finset ι))
      (f := fun i x => |(ν x i) - (F x i)|) (by
        intro i hi
        simpa using hInt i))

/-!
### Integral estimates for the simple-field approximation
-/

lemma bvApprox2_termIntegral_le_of_triangle
    {A : Set (Fin n → ℝ)}
    {φ ψ ψ' : (Fin n → ℝ) → ℝ}
    {εt η M : ℝ}
    (hIntTri :
      (∫ x, |A.indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - ψ' x| ∂μ) ≤
        (∫ x, |A.indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - φ x| ∂μ) +
          (∫ x, |φ x - ψ x| ∂μ) +
          (∫ x, |ψ x - ψ' x| ∂μ))
    (h1 : (∫ x, |A.indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - φ x| ∂μ) ≤ εt)
    (h2 : (∫ x, |φ x - ψ x| ∂μ) ≤ η * M)
    (h3 : (∫ x, |ψ x - ψ' x| ∂μ) ≤ η * M) :
    (∫ x, |A.indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - ψ' x| ∂μ) ≤ εt + 2 * η * M := by
  have hsum' :
      (∫ x, |A.indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - φ x| ∂μ) +
          (∫ x, |φ x - ψ x| ∂μ) +
          (∫ x, |ψ x - ψ' x| ∂μ) ≤ εt + η * M + η * M := by
    linarith [h1, h2, h3]
  have hfinal :
      (∫ x, |A.indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - ψ' x| ∂μ) ≤ εt + 2 * η * M := by
    calc
      (∫ x, |A.indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - ψ' x| ∂μ)
          ≤ (∫ x, |A.indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - φ x| ∂μ) +
              (∫ x, |φ x - ψ x| ∂μ) +
              (∫ x, |ψ x - ψ' x| ∂μ) := hIntTri
      _ ≤ εt + η * M + η * M := hsum'
      _ = εt + 2 * η * M := by ring
  exact hfinal

lemma bvApprox2_integral_triangle3
    {f g h k : (Fin n → ℝ) → ℝ}
    (hf : Integrable (fun x => |f x - k x|) μ)
    (hg : Integrable (fun x => |f x - g x|) μ)
    (hh : Integrable (fun x => |g x - h x|) μ)
    (hk : Integrable (fun x => |h x - k x|) μ) :
    (∫ x, |f x - k x| ∂μ) ≤
      (∫ x, |f x - g x| ∂μ) + (∫ x, |g x - h x| ∂μ) + (∫ x, |h x - k x| ∂μ) := by
  -- pointwise `|f-k| ≤ |f-g| + |g-h| + |h-k|`
  have hpoint : ∀ x, |f x - k x| ≤ |f x - g x| + |g x - h x| + |h x - k x| := by
    intro x
    have h1 : |f x - k x| ≤ |f x - h x| + |h x - k x| := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using (abs_sub_le (f x) (h x) (k x))
    have h2 : |f x - h x| ≤ |f x - g x| + |g x - h x| := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using (abs_sub_le (f x) (g x) (h x))
    linarith
  have hIntR : Integrable (fun x => |f x - g x| + |g x - h x| + |h x - k x|) μ := by
    exact Integrable.add (Integrable.add hg hh) hk
  have hmono : (∫ x, |f x - k x| ∂μ) ≤ ∫ x, (|f x - g x| + |g x - h x| + |h x - k x|) ∂μ := by
    refine MeasureTheory.integral_mono hf hIntR ?_
    intro x
    exact hpoint x
  have hsplit :
      (∫ x, (|f x - g x| + |g x - h x| + |h x - k x|) ∂μ) =
        (∫ x, |f x - g x| ∂μ) + (∫ x, |g x - h x| ∂μ) + (∫ x, |h x - k x| ∂μ) := by
    have hInt01 : Integrable (fun x => |f x - g x| + |g x - h x|) μ :=
      Integrable.add hg hh
    calc
      (∫ x, (|f x - g x| + |g x - h x| + |h x - k x|) ∂μ)
          = ∫ x, (|f x - g x| + |g x - h x|) + |h x - k x| ∂μ := by
              simp [add_assoc]
      _ = (∫ x, (|f x - g x| + |g x - h x|) ∂μ) + (∫ x, |h x - k x| ∂μ) := by
              simpa using (MeasureTheory.integral_add (μ := μ)
                (f := fun x => |f x - g x| + |g x - h x|)
                (g := fun x => |h x - k x|) hInt01 hk)
      _ = (∫ x, |f x - g x| ∂μ) + (∫ x, |g x - h x| ∂μ) + (∫ x, |h x - k x| ∂μ) := by
              have hIntAdd :
                  (∫ x, (|f x - g x| + |g x - h x|) ∂μ) =
                    (∫ x, |f x - g x| ∂μ) + (∫ x, |g x - h x| ∂μ) := by
                  simpa using (MeasureTheory.integral_add (μ := μ)
                    (f := fun x => |f x - g x|) (g := fun x => |g x - h x|) hg hh)
              simp [hIntAdd, add_assoc]
  simpa [hsplit] using hmono

lemma bvApprox2_termIntegral_le_of_triangle3
    {A : Set (Fin n → ℝ)}
    {φ ψ ψ' : (Fin n → ℝ) → ℝ}
    {εt η M : ℝ}
    (hIntL : Integrable (fun x => |A.indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - ψ' x|) μ)
    (hInt0 : Integrable (fun x => |A.indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - φ x|) μ)
    (hInt1 : Integrable (fun x => |φ x - ψ x|) μ)
    (hInt2 : Integrable (fun x => |ψ x - ψ' x|) μ)
    (h1 : (∫ x, |A.indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - φ x| ∂μ) ≤ εt)
    (h2 : (∫ x, |φ x - ψ x| ∂μ) ≤ η * M)
    (h3 : (∫ x, |ψ x - ψ' x| ∂μ) ≤ η * M) :
    (∫ x, |A.indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - ψ' x| ∂μ) ≤ εt + 2 * η * M := by
  have hIntTri :
      (∫ x, |A.indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - ψ' x| ∂μ) ≤
        (∫ x, |A.indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - φ x| ∂μ) +
          (∫ x, |φ x - ψ x| ∂μ) +
          (∫ x, |ψ x - ψ' x| ∂μ) := by
    simpa [add_assoc] using
      (bvApprox2_integral_triangle3 (n := n) (μ := μ)
        (f := fun x => A.indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x)
        (g := φ) (h := ψ) (k := ψ') hIntL hInt0 hInt1 hInt2)
  exact bvApprox2_termIntegral_le_of_triangle (n := n) (μ := μ)
    (A := A) (φ := φ) (ψ := ψ) (ψ' := ψ') (εt := εt) (η := η) (M := M)
    hIntTri h1 h2 h3

lemma bvApprox2_sum_termIntegral_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (tι : Finset ι)
    {A : ι → Set (Fin n → ℝ)}
    {ψ' : ι → (Fin n → ℝ) → ℝ}
    {εt η M ε : ℝ}
    (hterm : ∀ i ∈ tι,
      (∫ x, |(A i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i) x| ∂μ) ≤ εt + 2 * η * M)
    (hsumBudget : (tι.card : ℝ) * (εt + 2 * η * M) ≤ ε) :
    (Finset.sum tι (fun i =>
      (∫ x, |(A i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i) x| ∂μ))) ≤ ε := by
  have hle :
      (Finset.sum tι (fun i =>
        (∫ x, |(A i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i) x| ∂μ))) ≤
        Finset.sum tι (fun _i => (εt + 2 * η * M)) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    exact hterm i hi
  have hbudget :
      (Finset.sum tι (fun _i => (εt + 2 * η * M))) ≤ ε :=
    bvApprox2_sum_budget (tι := tι) (εt := εt) (η := η) (M := M) (ε := ε) hsumBudget
  exact le_trans hle hbudget

lemma bvApprox2_integral_le_sum_integral_of_pointwise_le
    {ι : Type*} [DecidableEq ι]
    (tι : Finset ι)
    {f : (Fin n → ℝ) → ℝ}
    {g : ι → (Fin n → ℝ) → ℝ}
    (hf : Integrable f μ)
    (hg : ∀ i ∈ tι, Integrable (fun x => g i x) μ)
    (hpoint : ∀ x, f x ≤ Finset.sum tι (fun i => g i x)) :
    (∫ x, f x ∂μ) ≤ Finset.sum tι (fun i => ∫ x, g i x ∂μ) := by
  classical
  have hIntSum : Integrable (fun x => Finset.sum tι (fun i => g i x)) μ := by
    refine MeasureTheory.integrable_finsetSum (s := tι) (f := fun i x => g i x) ?_
    intro i hi
    exact hg i hi
  have hmono : (∫ x, f x ∂μ) ≤ ∫ x, (Finset.sum tι (fun i => g i x)) ∂μ := by
    refine MeasureTheory.integral_mono hf hIntSum ?_
    intro x
    exact hpoint x
  -- exchange `∫` and `∑`
  have hsplit :
      (∫ x, (Finset.sum tι (fun i => g i x)) ∂μ) =
        Finset.sum tι (fun i => ∫ x, g i x ∂μ) := by
    simpa using
      (MeasureTheory.integral_finsetSum (μ := μ) (s := tι) (f := fun i x => g i x) (by
        intro i hi
        exact hg i hi))
  exact le_trans hmono (by simp [hsplit])

lemma bvApprox2_close_integral
    {ι : Type*} [DecidableEq ι]
    (tι : Finset ι)
    {f : (Fin n → ℝ) → ℝ}
    {g : ι → (Fin n → ℝ) → ℝ}
    {ε : ℝ}
    (hInt : (∫ x, f x ∂μ) ≤ Finset.sum tι (fun i => ∫ x, g i x ∂μ))
    (hSum : (Finset.sum tι (fun i => ∫ x, g i x ∂μ)) ≤ ε) :
    (∫ x, f x ∂μ) ≤ ε :=
  le_trans hInt hSum

lemma bvApprox2_integral_le_sum_integral_of_pointwise_le'
    {ι : Type*} [DecidableEq ι]
    (tι : Finset ι)
    {f : (Fin n → ℝ) → ℝ}
    {g : ι → (Fin n → ℝ) → ℝ}
    (hf : Integrable f μ)
    (hg : ∀ i ∈ tι, Integrable (fun x => g i x) μ)
    (hpoint : ∀ x, f x ≤ Finset.sum tι (fun i => g i x)) :
    (∫ x, f x ∂μ) ≤ Finset.sum tι (fun i => ∫ x, g i x ∂μ) :=
  bvApprox2_integral_le_sum_integral_of_pointwise_le (n := n) (μ := μ)
    (tι := tι) (f := f) (g := g) hf hg hpoint

lemma bvApprox2_integral_l2Norm_le_sum_integral_abs
    {ι : Type*} [DecidableEq ι]
    (tι : Finset ι)
    {ν F : (Fin n → ℝ) → (Fin n → ℝ)}
    {A : ι → Set (Fin n → ℝ)}
    {ψ' : ι → (Fin n → ℝ) → ℝ}
    (hf : Integrable (fun x => l2Norm (n := n) (ν x - F x)) μ)
    (hψ'int : ∀ i ∈ tι, Integrable (fun x =>
      |(A i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i) x|) μ)
    (hpoint : ∀ x,
      l2Norm (n := n) (ν x - F x) ≤
        Finset.sum tι (fun i =>
          |(A i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i) x|)) :
    (∫ x, l2Norm (n := n) (ν x - F x) ∂μ) ≤
      Finset.sum tι (fun i =>
        ∫ x, |(A i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i) x| ∂μ) := by
  exact bvApprox2_integral_le_sum_integral_of_pointwise_le' (n := n) (μ := μ) (tι := tι)
    (f := fun x => l2Norm (n := n) (ν x - F x))
    (g := fun i x =>
      |(A i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i) x|)
    hf hψ'int hpoint

lemma bvApprox2_integral_error_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (tι : Finset ι)
    {ν F : (Fin n → ℝ) → (Fin n → ℝ)}
    {A : ι → Set (Fin n → ℝ)}
    {ψ' : ι → (Fin n → ℝ) → ℝ}
    {εt η M ε : ℝ}
    (hf : Integrable (fun x => l2Norm (n := n) (ν x - F x)) μ)
    (hψ'int : ∀ i ∈ tι, Integrable (fun x =>
      |(A i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i) x|) μ)
    (hpoint : ∀ x,
      l2Norm (n := n) (ν x - F x) ≤
        Finset.sum tι (fun i =>
          |(A i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i) x|))
    (hterm : ∀ i ∈ tι,
      (∫ x, |(A i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i) x| ∂μ) ≤ εt + 2 * η * M)
    (hsumBudget : (tι.card : ℝ) * (εt + 2 * η * M) ≤ ε) :
    (∫ x, l2Norm (n := n) (ν x - F x) ∂μ) ≤ ε := by
  have hInt :
      (∫ x, l2Norm (n := n) (ν x - F x) ∂μ) ≤
        Finset.sum tι (fun i =>
          ∫ x, |(A i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i) x| ∂μ) :=
    bvApprox2_integral_l2Norm_le_sum_integral_abs (n := n) (μ := μ) (tι := tι)
      (ν := ν) (F := F) (A := A) (ψ' := ψ') hf hψ'int hpoint
  have hSum :
      (Finset.sum tι (fun i =>
        ∫ x, |(A i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i) x| ∂μ)) ≤ ε :=
    bvApprox2_sum_termIntegral_le (n := n) (μ := μ) (tι := tι) (A := A) (ψ' := ψ')
      (εt := εt) (η := η) (M := M) (ε := ε) hterm hsumBudget
  exact bvApprox2_close_integral (n := n) (μ := μ) (tι := tι) (f := fun x => l2Norm (n := n) (ν x - F x))
    (g := fun i x => |(A i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i) x|) hInt hSum

lemma bvApprox2_integral_triangle3_old
    {f g h k : (Fin n → ℝ) → ℝ}
    (hf : Integrable (fun x => |f x - k x|) μ)
    (hg : Integrable (fun x => |f x - g x|) μ)
    (hh : Integrable (fun x => |g x - h x|) μ)
    (hk : Integrable (fun x => |h x - k x|) μ) :
    (∫ x, |f x - k x| ∂μ) ≤
      (∫ x, |f x - g x| ∂μ) + (∫ x, |g x - h x| ∂μ) + (∫ x, |h x - k x| ∂μ) := by
  -- pointwise `|f-k| ≤ |f-g| + |g-h| + |h-k|`
  have hpoint : ∀ x, |f x - k x| ≤ |f x - g x| + |g x - h x| + |h x - k x| := by
    intro x
    have h1 : |f x - k x| ≤ |f x - h x| + |h x - k x| := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using (abs_sub_le (f x) (h x) (k x))
    have h2 : |f x - h x| ≤ |f x - g x| + |g x - h x| := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using (abs_sub_le (f x) (g x) (h x))
    linarith
  have hIntR : Integrable (fun x => |f x - g x| + |g x - h x| + |h x - k x|) μ := by
    exact Integrable.add (Integrable.add hg hh) hk
  have hmono : (∫ x, |f x - k x| ∂μ) ≤ ∫ x, (|f x - g x| + |g x - h x| + |h x - k x|) ∂μ := by
    refine MeasureTheory.integral_mono hf hIntR ?_
    intro x
    exact hpoint x
  have hsplit :
      (∫ x, (|f x - g x| + |g x - h x| + |h x - k x|) ∂μ) =
        (∫ x, |f x - g x| ∂μ) + (∫ x, |g x - h x| ∂μ) + (∫ x, |h x - k x| ∂μ) := by
    have hInt01 : Integrable (fun x => |f x - g x| + |g x - h x|) μ :=
      Integrable.add hg hh
    calc
      (∫ x, (|f x - g x| + |g x - h x| + |h x - k x|) ∂μ)
          = ∫ x, (|f x - g x| + |g x - h x|) + |h x - k x| ∂μ := by
              simp [add_assoc]
      _ = (∫ x, (|f x - g x| + |g x - h x|) ∂μ) + (∫ x, |h x - k x| ∂μ) := by
              simpa using (MeasureTheory.integral_add (μ := μ)
                (f := fun x => |f x - g x| + |g x - h x|)
                (g := fun x => |h x - k x|) hInt01 hk)
      _ = (∫ x, |f x - g x| ∂μ) + (∫ x, |g x - h x| ∂μ) + (∫ x, |h x - k x| ∂μ) := by
              have hIntAdd :
                  (∫ x, (|f x - g x| + |g x - h x|) ∂μ) =
                    (∫ x, |f x - g x| ∂μ) + (∫ x, |g x - h x| ∂μ) := by
                  simpa using (MeasureTheory.integral_add (μ := μ)
                    (f := fun x => |f x - g x|) (g := fun x => |g x - h x|) hg hh)
              simp [hIntAdd, add_assoc]
  simpa [hsplit] using hmono

lemma integral_abs_sub_le_mul_measureReal_univ_of_norm_sub_le
    [IsFiniteMeasure μ]
    (f g : C₀(Fin n → ℝ, ℝ)) {η : ℝ} (hη : 0 ≤ η) (hfg : ‖f - g‖ ≤ η) :
    (∫ x, |f x - g x| ∂μ) ≤ η * (μ.real Set.univ) := by
  -- Pointwise bound from the `C₀` norm.
  have hpoint : ∀ x, |f x - g x| ≤ η := by
    intro x
    have hle : ‖(f - g).toBCF‖ ≤ η := by
      simpa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using hfg
    have := (BoundedContinuousFunction.norm_le (f := (f - g).toBCF) (C := η) hη).1 hle x
    simpa [Real.norm_eq_abs, Pi.sub_apply, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  have hInt : Integrable (fun x => |f x - g x|) μ := by
    refine Integrable.mono' (integrable_const (μ := μ) (c := η)) ?_ ?_
    · exact (f.continuous.sub g.continuous).abs.aestronglyMeasurable
    · filter_upwards [] with x
      have : ‖|f x - g x|‖ ≤ η := by
        simpa [Real.norm_eq_abs, abs_abs] using hpoint x
      simpa using this
  have hmono : (∫ x, |f x - g x| ∂μ) ≤ ∫ _x, η ∂μ := by
    refine MeasureTheory.integral_mono hInt (integrable_const (μ := μ) (c := η)) ?_
    intro x
    exact hpoint x
  simpa [MeasureTheory.integral_const, MeasureTheory.Measure.real, mul_comm, mul_left_comm, mul_assoc] using hmono

lemma aestronglyMeasurable_l2Norm_sub
    (ν F : (Fin n → ℝ) → (Fin n → ℝ))
    (hν : AEStronglyMeasurable ν μ) (hF : AEStronglyMeasurable F μ) :
    AEStronglyMeasurable (fun x : Fin n → ℝ => l2Norm (n := n) (ν x - F x)) μ := by
  -- Expand `l2Norm` as `sqrt (∑ i, (·)^2)` and use closure under measurable operations.
  have hcoord :
      ∀ i : Fin n, AEStronglyMeasurable (fun x : Fin n → ℝ => (ν x i - F x i) ^ 2) μ := by
    intro i
    have hνi : AEStronglyMeasurable (fun x : Fin n → ℝ => ν x i) μ :=
      ForMathlib.aestronglyMeasurable_pi_apply (hv := hν) i
    have hFi : AEStronglyMeasurable (fun x : Fin n → ℝ => F x i) μ :=
      ForMathlib.aestronglyMeasurable_pi_apply (hv := hF) i
    change AEStronglyMeasurable (((fun x : Fin n → ℝ => ν x i) - fun x => F x i) ^ 2) μ
    exact MeasureTheory.AEStronglyMeasurable.pow (hf := hνi.sub hFi) 2
  have hsum :
      AEStronglyMeasurable
        (fun x : Fin n → ℝ => ∑ i : Fin n, (ν x i - F x i) ^ 2) μ := by
    classical
    refine Finset.induction_on (s := (Finset.univ : Finset (Fin n))) ?_ ?_
    · simpa using (MeasureTheory.aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Fin n → ℝ => (0 : ℝ)) μ)
    · intro i s his hs
      have hi_meas : AEStronglyMeasurable (fun x : Fin n → ℝ => (ν x i - F x i) ^ 2) μ :=
        hcoord i
      have hadd : AEStronglyMeasurable
          (fun x : Fin n → ℝ => (ν x i - F x i) ^ 2 +
            ∑ i ∈ s, (ν x i - F x i) ^ 2) μ := by
        change AEStronglyMeasurable
          ((fun x : Fin n → ℝ => (ν x i - F x i) ^ 2) +
            fun x : Fin n → ℝ => ∑ i ∈ s, (ν x i - F x i) ^ 2) μ
        exact hi_meas.add hs
      simpa [Finset.sum_insert his] using hadd
  simpa [l2Norm] using (Real.continuous_sqrt.comp_aestronglyMeasurable hsum)

lemma integral_l2Norm_sub_le_sum_integral_abs_coord
    (ν F : (Fin n → ℝ) → (Fin n → ℝ))
    (hν : AEStronglyMeasurable ν μ) (hF : AEStronglyMeasurable F μ)
    (hInt : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ => |(ν x i) - (F x i)|) μ) :
    (∫ x, l2Norm (n := n) (ν x - F x) ∂μ) ≤
      ∑ i : Fin n, ∫ x, |(ν x i) - (F x i)| ∂μ := by
  classical
  -- Pointwise: `‖·‖₂ ≤ ∑ |coord|`.
  have hpoint :
      (fun x : Fin n → ℝ => l2Norm (n := n) (ν x - F x)) ≤
        fun x : Fin n → ℝ => ∑ i : Fin n, |(ν x i) - (F x i)| := by
    intro x
    change l2Norm (n := n) (fun i : Fin n => ν x i - F x i) ≤
      ∑ i : Fin n, |ν x i - F x i|
    exact Gaussian.BV.l2Norm_le_sum_abs (n := n) (v := fun i : Fin n => (ν x i) - (F x i))
  have hIntSum :
      Integrable (fun x : Fin n → ℝ => ∑ i : Fin n, |(ν x i) - (F x i)|) μ := by
    classical
    refine MeasureTheory.integrable_finsetSum (s := (Finset.univ : Finset (Fin n)))
      (f := fun i x => |(ν x i) - (F x i)|) ?_
    intro i hi
    simpa using hInt i
  have hMeasL :
      AEStronglyMeasurable (fun x : Fin n → ℝ => l2Norm (n := n) (ν x - F x)) μ :=
    aestronglyMeasurable_l2Norm_sub (n := n) (μ := μ) (ν := ν) (F := F) hν hF
  have hIntL :
      Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (ν x - F x)) μ := by
    refine Integrable.mono' (g := fun x : Fin n → ℝ => ∑ i : Fin n, |(ν x i) - (F x i)|)
      hIntSum hMeasL ?_
    filter_upwards [] with x
    have hnonneg : 0 ≤ l2Norm (n := n) (ν x - F x) := by simp [l2Norm]
    simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hpoint x
  have hmono :
      (∫ x, l2Norm (n := n) (ν x - F x) ∂μ) ≤
        ∫ x, (∑ i : Fin n, |(ν x i) - (F x i)|) ∂μ := by
    exact MeasureTheory.integral_mono hIntL hIntSum hpoint
  have hsum :
      (∫ x, (∑ i : Fin n, |(ν x i) - (F x i)|) ∂μ) =
        ∑ i : Fin n, ∫ x, |(ν x i) - (F x i)| ∂μ := by
    simpa using
      (MeasureTheory.integral_finsetSum (s := (Finset.univ : Finset (Fin n)))
        (f := fun i x => |(ν x i) - (F x i)|) (μ := μ)
        (by intro i hi; simpa using hInt i))
  simpa [hsum] using hmono

lemma l1_bound_of_coord_l1_bound
    (ν F : (Fin n → ℝ) → (Fin n → ℝ))
    (hν : AEStronglyMeasurable ν μ) (hF : AEStronglyMeasurable F μ)
    (hInt : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ => |(ν x i) - (F x i)|) μ)
    (h : ∀ i : Fin n, (∫ x, |(ν x i) - (F x i)| ∂μ) ≤ (1 : ℝ)) :
    (∫ x, l2Norm (n := n) (ν x - F x) ∂μ) ≤ (n : ℝ) := by
  have hle :=
    integral_l2Norm_sub_le_sum_integral_abs_coord (n := n) (μ := μ) (ν := ν) (F := F) hν hF hInt
  -- Bound the sum of coordinate integrals by `n`.
  have hsum_le :
      (∑ i : Fin n, ∫ x, |(ν x i) - (F x i)| ∂μ) ≤ ∑ _i : Fin n, (1 : ℝ) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    exact h i
  simpa using (hle.trans (hsum_le.trans_eq (by simp)))

end Reduction

/-- Given disjoint measurable sets `A i` (`i ∈ t`), vectors `c i` with `‖c i‖₂ ≤ 1`, and `ε > 0`,
there are continuous compactly supported `φ i` with values in `[0, 1]`, pairwise disjoint
topological supports and `∫ |1_{A i} - φ i| dμ ≤ ε`, such that `‖∑ i ∈ t, φ i x • c i‖₂ ≤ 1`
for every `x`.

The field `∑ φ i • c i` is only continuous; the proof of
`exists_approx_l1_of_simpleFunc_l2Norm_le_one` replaces the `φ i` by `C¹` bumps using
`C1cScalar.exists_c1c_of_cc_pairwiseDisjoint_tsupport`. -/
theorem exists_cc_sum_smul_const_l2Norm_le_one_of_pairwiseDisjoint
    [IsFiniteMeasure μ] [μ.Regular]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : Finset ι)
    (A : ι → Set (Fin n → ℝ)) (hA : ∀ i ∈ t, MeasurableSet (A i))
    (hdisj : (t : Set ι).Pairwise (fun i j => Disjoint (A i) (A j)))
    (c : ι → (Fin n → ℝ)) (hc : ∀ i ∈ t, l2Norm (n := n) (c i) ≤ (1 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ι → C_c(Fin n → ℝ, ℝ),
      (∀ i ∈ t, (∀ x, (ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x ∈ Set.Icc (0 : ℝ) 1)) ∧
      (∀ i ∈ t, (∫ x, |(A i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x| ∂μ) ≤ ε) ∧
      (t : Set ι).Pairwise (fun i j =>
        Disjoint (tsupport (ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ))) (tsupport (ContinuousMap.ofClass (φ j) : C(Fin n → ℝ, ℝ)))) ∧
      (∀ x, l2Norm (n := n) (Finset.sum t fun i => ((ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x) • (c i)) ≤ 1) := by
  classical
  rcases
      ForMathlib.Measure.exists_cc_Icc_integral_abs_indicator_sub_le_pairwiseDisjoint
        (X := (Fin n → ℝ)) (ι := ι) (μ := μ) (t := t) (A := A) hA hdisj hε with
    ⟨φ, hφIcc, hφε, hφdisj⟩
  refine ⟨φ, hφIcc, hφε, hφdisj, ?_⟩
  intro x
  -- Apply the general disjoint-support `l2Norm` bound.
  have hφabs : ∀ i ∈ t, ∀ x, |(ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x| ≤ (1 : ℝ) := by
    intro i hi x
    have hx := hφIcc i hi x
    rcases hx with ⟨hx0, hx1⟩
    have habs : |(ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x| = (ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x := abs_of_nonneg hx0
    rw [habs]
    exact hx1
  simpa using
    (Gaussian.GaussianTestField.l2Norm_sum_smul_const_le_one_of_pairwiseDisjoint
      (X := (Fin n → ℝ)) (ι := ι) (n := n) (t := t)
      (φ := fun i => (ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ))) (c := c) hφabs hc hφdisj x)

/-- A simple field `νs` with `‖νs x‖₂ ≤ 1` everywhere is approximated in `L¹(μ)` by test fields:
for every `ε > 0` there is a `GaussianTestField` `F` with `∫ ‖νs - F‖₂ dμ ≤ ε`.

The general measurable statement `exists_approx_l1_of_aestronglyMeasurable_l2Norm_le_one` is
reduced to this lemma by `SimpleFunc.approxOn` and the projection `projL2Ball`. -/
theorem exists_approx_l1_of_simpleFunc_l2Norm_le_one
    [IsFiniteMeasure μ] [μ.Regular]
    (νs : MeasureTheory.SimpleFunc (Fin n → ℝ) (Fin n → ℝ))
    (hνs : ∀ x, l2Norm (n := n) (νs x) ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : GaussianTestField n,
      (∫ x, l2Norm (n := n) (νs x - F x) ∂μ) ≤ ε := by
  classical
  /- Decompose into a finite disjoint partition indexed by the range of `νs`. -/
  let t : Finset (Fin n → ℝ) := νs.range
  let A : (Fin n → ℝ) → Set (Fin n → ℝ) := fun y => νs ⁻¹' ({y} : Set (Fin n → ℝ))
  have hA : ∀ y ∈ t, MeasurableSet (A y) := by
    intro y hy
    simpa [A] using (νs.measurableSet_preimage ({y} : Set (Fin n → ℝ)))
  have hdisjA : (t : Set (Fin n → ℝ)).Pairwise (fun y z => Disjoint (A y) (A z)) := by
    intro y hy z hz hyz
    refine Set.disjoint_left.2 ?_
    intro x hxy hxz
    have : y = z := by
      have hy' : νs x = y := hxy
      have hz' : νs x = z := hxz
      exact hy'.symm.trans hz'
    exact hyz this
  have hc : ∀ y ∈ t, l2Norm (n := n) y ≤ 1 := by
    intro y hy
    rcases MeasureTheory.SimpleFunc.mem_range.1 hy with ⟨x, rfl⟩
    exact hνs x

  -- Approximate each indicator `1_{A y}` by a disjoint family of `C_c` bumps. The tolerance `εt`
  -- also accounts for the factor `μ.real univ` when converting `C₀`-norm errors into `L¹(μ)`
  -- errors.
  let M : ℝ := μ.real Set.univ
  let εt : ℝ := ε / (16 * (t.card : ℝ) * (M + 1))
  have hεt : 0 < εt := by
    have htpos : 0 < t.card := by
      refine Finset.card_pos.2 ?_
      refine ⟨νs (0 : Fin n → ℝ), ?_⟩
      exact MeasureTheory.SimpleFunc.mem_range.2 ⟨(0 : Fin n → ℝ), rfl⟩
    have htpos' : 0 < (t.card : ℝ) := Nat.cast_pos.2 htpos
    have hM : 0 < M + 1 := by linarith [show 0 ≤ M by simp [M]]
    have hden : 0 < (16 : ℝ) * (t.card : ℝ) * (M + 1) := by nlinarith [htpos', hM]
    simpa [εt, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using (mul_pos hε (inv_pos.2 hden))
  -- Work over the finite type `ι := {y // y ∈ t}` to avoid needing `Fintype (Fin n → ℝ)`.
  let ι : Type := { y : Fin n → ℝ // y ∈ t }
  have : Fintype ι := Fintype.ofFinset (p := (t : Set (Fin n → ℝ))) t (by intro x; rfl)
  have : DecidableEq ι := Classical.decEq ι
  let tι : Finset ι := t.attach
  let Aι : ι → Set (Fin n → ℝ) := fun i => A i.1
  have hAι : ∀ i ∈ tι, MeasurableSet (Aι i) := by
    intro i hi
    have : (i : Fin n → ℝ) ∈ t := i.2
    simpa [Aι] using hA i.1 this
  have hdisjAι : (tι : Set ι).Pairwise (fun i j => Disjoint (Aι i) (Aι j)) := by
    intro i hi j hj hij
    have hij' : (i : Fin n → ℝ) ≠ (j : Fin n → ℝ) := by
      intro hEq
      apply hij
      exact Subtype.ext (by simpa using hEq)
    have hi' : (i : Fin n → ℝ) ∈ (t : Set (Fin n → ℝ)) := by simp
    have hj' : (j : Fin n → ℝ) ∈ (t : Set (Fin n → ℝ)) := by simp
    have hbase : Disjoint (A (i : Fin n → ℝ)) (A (j : Fin n → ℝ)) := hdisjA hi' hj' hij'
    simpa [Aι] using hbase
  let cι : ι → (Fin n → ℝ) := fun i => i.1
  have hcι : ∀ i ∈ tι, l2Norm (n := n) (cι i) ≤ (1 : ℝ) := by
    intro i hi
    have : (i : Fin n → ℝ) ∈ t := i.2
    simpa [cι] using hc i.1 this

  rcases
      exists_cc_sum_smul_const_l2Norm_le_one_of_pairwiseDisjoint (n := n) (μ := μ)
        (ι := ι) (t := tι) (A := Aι) hAι hdisjAι (c := cι) hcι (ε := εt) hεt with
    ⟨φ, hφIcc, hφε, hφdisj, _hφbound⟩

  -- Upgrade to a disjoint family of `C¹_c` bumps.
  let η : ℝ := εt
  have hη : 0 < η := hεt
  rcases Gaussian.C1cScalar.exists_c1c_of_cc_pairwiseDisjoint_tsupport (n := n) (t := tι) (φ := φ)
      hφdisj hη with ⟨ψ, hψclose, hψdisj⟩

  -- Scale the bumps down so that `|ψ'| ≤ 1` pointwise.
  let a : ℝ := (1 + η)⁻¹
  let ψ' : ι → C1cScalar n := fun i => a • ψ i
  have hψ'abs : ∀ i ∈ tι, ∀ x, |ψ' i x| ≤ (1 : ℝ) := by
    intro i hi x
    have hφ : (ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x ∈ Set.Icc (0 : ℝ) 1 := hφIcc i hi x
    rcases hφ with ⟨hφ0, hφ1⟩
    -- Use `‖φ - ψ‖ < η` to bound `|ψ| ≤ 1 + η`, then scale by `a = 1/(1+η)`.
    have hcl : ‖(ZeroAtInftyContinuousMap.ofClass (φ i) : C₀(Fin n → ℝ, ℝ)) - C1cScalar.toC0 (n := n) (ψ i)‖ < η :=
      hψclose i hi
    have hpoint : |(ψ i) x - (ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x| ≤ η := by
      have hle : ‖((ZeroAtInftyContinuousMap.ofClass (φ i) : C₀(Fin n → ℝ, ℝ)) - C1cScalar.toC0 (n := n) (ψ i)).toBCF‖ ≤ η :=
        le_of_lt hcl
      have := (BoundedContinuousFunction.norm_le (f :=
        ((ZeroAtInftyContinuousMap.ofClass (φ i) : C₀(Fin n → ℝ, ℝ)) - C1cScalar.toC0 (n := n) (ψ i)).toBCF) (C := η)
        (by linarith [hη.le])).1 hle x
      have hφψ : |(ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x - (ψ i) x| ≤ η := by
        simpa [Real.norm_eq_abs, C1cScalar.toC0, sub_eq_add_neg,
          add_comm, add_left_comm, add_assoc] using this
      simpa [abs_sub_comm] using hφψ
    have habsψ : |(ψ i) x| ≤ 1 + η := by
      have htri : |(ψ i) x| ≤ |(ψ i) x - (ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x| + |(ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x| := by
        -- `ψ = (ψ-φ) + φ` and `|a+b| ≤ |a|+|b|`.
        have := norm_add_le ((ψ i) x - (ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x) ((ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x)
        simpa [Real.norm_eq_abs, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
      have habsφ : |(ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x| ≤ 1 := by
        have : |(ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x| = (ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x := abs_of_nonneg hφ0
        rw [this]
        exact hφ1
      have hsum : |(ψ i) x - (ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x| + |(ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x| ≤ η + 1 := by
        exact add_le_add hpoint habsφ
      have : |(ψ i) x| ≤ η + 1 := le_trans htri hsum
      simpa [add_comm, add_left_comm, add_assoc] using this
    have hapos : 0 ≤ a := by
      have : 0 < (1 + η) := by linarith [hη]
      exact inv_nonneg.2 (le_of_lt this)
    calc
      |ψ' i x| = |a| * |(ψ i) x| := by
        simp [ψ', abs_mul]
      _ ≤ a * (1 + η) := by
        have : |a| = a := abs_of_nonneg hapos
        simp [this]
        gcongr
      _ = 1 := by
        have hne : (1 + η) ≠ 0 := by nlinarith [hη]
        simp [a, hne]

  rcases
      exists_gaussianTestField_sum_smul_const_of_pairwiseDisjoint (n := n) (t := tι)
        (ψ := ψ') (c := cι)
        (hψabs := by
          intro i hi x
          simpa [ψ', C1cScalar.smul_apply] using hψ'abs i hi x)
        (hc := hcι)
        (hdisj := by
          intro i hi j hj hij
          have hbase :
              Disjoint (tsupport (ψ i : (Fin n → ℝ) → ℝ)) (tsupport (ψ j : (Fin n → ℝ) → ℝ)) :=
            hψdisj hi hj hij
          -- Scaling shrinks `tsupport`, so disjointness is preserved by monotonicity.
          refine hbase.mono ?_ ?_
          · -- `tsupport (a • ψ i) ⊆ tsupport (ψ i)`
            change tsupport (fun x : Fin n → ℝ => a * (ψ i).toFun x) ⊆
              tsupport (ψ i).toFun
            exact tsupport_smul_subset_right
              (f := fun _x : Fin n → ℝ => a) (g := (ψ i : (Fin n → ℝ) → ℝ))
          · change tsupport (fun x : Fin n → ℝ => a * (ψ j).toFun x) ⊆
              tsupport (ψ j).toFun
            exact tsupport_smul_subset_right
              (f := fun _x : Fin n → ℝ => a) (g := (ψ j : (Fin n → ℝ) → ℝ)) ) with
  ⟨F, hFsum⟩

  refine ⟨F, ?_⟩
  -- Final `L¹` estimate, by `bvApprox2_integral_error_le`.
  have hFsum' : ∀ x, F x = Finset.sum tι (fun i => (ψ' i x) • cι i) := by
    intro x
    simpa using hFsum x

  have hνs_sum : ∀ x,
      (Finset.sum tι (fun i =>
        ((Aι i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x) • cι i)) = νs x := by
    intro x
    have hνs_sum_range : ∀ x,
        Finset.sum t (fun y =>
          ((A y).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x) • y) = νs x := by
      intro x
      simpa [t, A] using (simpleFunc_eq_sum_range_indicator_smul (n := n) (νs := νs) x)
    have hAttach :
        Finset.sum t.attach (fun i =>
            ((A i.1).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x) • i.1) =
          Finset.sum t (fun y =>
            ((A y).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x) • y) := by
      simpa using
        (Finset.sum_attach t (fun y : Fin n → ℝ =>
          ((A y).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x) • y))
    calc
      Finset.sum tι (fun i =>
          ((Aι i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x) • cι i)
          = Finset.sum t.attach (fun i =>
              ((A i.1).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x) • i.1) := by
              rfl
      _ = Finset.sum t (fun y =>
            ((A y).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x) • y) := hAttach
      _ = νs x := hνs_sum_range x

  have hpoint : ∀ x,
      l2Norm (n := n) (νs x - F x) ≤
        Finset.sum tι (fun i =>
          |(Aι i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i x)|) := by
    intro x
    have hdiff :
        νs x - F x =
          Finset.sum tι (fun i =>
            (((Aι i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i x)) • cι i)) := by
      calc
        νs x - F x
            = (Finset.sum tι (fun i =>
                ((Aι i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x) • cι i)) -
              (Finset.sum tι (fun i =>
                (ψ' i x) • cι i)) := by
                  simp [hνs_sum x, hFsum' x]
        _ = Finset.sum tι (fun i =>
              (((Aι i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x) • cι i -
                (ψ' i x) • cι i)) := by
              simp [Finset.sum_sub_distrib]
        _ = Finset.sum tι (fun i =>
              (((Aι i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i x)) • cι i)) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              simp [sub_smul]
    have hFin :
        l2Norm (n := n)
            (Finset.sum tι (fun i =>
              (((Aι i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i x)) • cι i))) ≤
          Finset.sum tι (fun i =>
            |(Aι i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i x)| *
              l2Norm (n := n) (cι i)) := by
      simpa using
        (Gaussian.BV.l2Norm_finsetSum_smul_le (n := n) (t := tι)
          (s := fun i => (Aι i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i x))
          (c := cι))
    have hmul :
        (Finset.sum tι (fun i =>
            |(Aι i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i x)| *
              l2Norm (n := n) (cι i))) ≤
          Finset.sum tι (fun i =>
            |(Aι i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i x)|) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have hci : l2Norm (n := n) (cι i) ≤ 1 := hcι i hi
      have habs : 0 ≤ |(Aι i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i x)| :=
        abs_nonneg _
      nlinarith [hci, habs]
    have := le_trans hFin hmul
    simpa [hdiff] using this

  have hψ'int : ∀ i ∈ tι, Integrable (fun x =>
      |(Aι i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i x)|) μ := by
    intro i hi
    have hmeas : MeasureTheory.AEStronglyMeasurable (fun x => (ψ' i x)) μ :=
      (ψ' i).contDiff.continuous.aestronglyMeasurable
    have hbd : ∀ᵐ x ∂μ, |ψ' i x| ≤ (1 : ℝ) := by
      filter_upwards [] with x
      exact hψ'abs i hi x
    exact integrable_abs_indicator_sub_of_ae_abs_le_one (n := n) (μ := μ) (s := Aι i)
      (hs := hAι i hi) (g := fun x => ψ' i x) hmeas hbd

  have hf : Integrable (fun x => l2Norm (n := n) (νs x - F x)) μ := by
    have hIntSum : Integrable (fun x =>
        Finset.sum tι (fun i =>
          |(Aι i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i x)|)) μ := by
      classical
      refine MeasureTheory.integrable_finsetSum (s := tι)
        (f := fun i x => |(Aι i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i x)|) ?_
      intro i hi
      exact hψ'int i hi
    have hMeas : MeasureTheory.AEStronglyMeasurable (fun x => l2Norm (n := n) (νs x - F x)) μ := by
      have hνsMeas : MeasureTheory.AEStronglyMeasurable (fun x => νs x) μ := νs.aestronglyMeasurable
      have hFMeas : MeasureTheory.AEStronglyMeasurable (fun x => F x) μ :=
        F.contDiff.continuous.aestronglyMeasurable
      simpa using
        aestronglyMeasurable_l2Norm_sub (n := n) (μ := μ)
          (ν := fun x => νs x) (F := fun x => F x) hνsMeas hFMeas
    refine Integrable.mono' hIntSum hMeas ?_
    filter_upwards [] with x
    have hnonneg : 0 ≤ l2Norm (n := n) (νs x - F x) := by simp [l2Norm]
    simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hpoint x

  have habsψ : ∀ i ∈ tι, ∀ x, |(ψ i).toFun x| ≤ 1 + η := by
    intro i hi x
    have hφ : (ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x ∈ Set.Icc (0 : ℝ) 1 := hφIcc i hi x
    rcases hφ with ⟨hφ0, hφ1⟩
    have hcl : ‖(ZeroAtInftyContinuousMap.ofClass (φ i) : C₀(Fin n → ℝ, ℝ)) - C1cScalar.toC0 (n := n) (ψ i)‖ < η :=
      hψclose i hi
    have hle : ‖((ZeroAtInftyContinuousMap.ofClass (φ i) : C₀(Fin n → ℝ, ℝ)) - C1cScalar.toC0 (n := n) (ψ i)).toBCF‖ ≤ η :=
      le_of_lt hcl
    have := (BoundedContinuousFunction.norm_le (f :=
        ((ZeroAtInftyContinuousMap.ofClass (φ i) : C₀(Fin n → ℝ, ℝ)) - C1cScalar.toC0 (n := n) (ψ i)).toBCF) (C := η)
        (by linarith [hη.le])).1 hle x
    have hφψ : |(ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x - (ψ i).toFun x| ≤ η := by
      simpa [Real.norm_eq_abs, C1cScalar.toC0, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
    have htri : |(ψ i).toFun x| ≤ |(ψ i).toFun x - (ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x| +
        |(ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x| := by
      have := norm_add_le ((ψ i).toFun x - (ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x) ((ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x)
      simpa [Real.norm_eq_abs, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
    have habsφ : |(ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x| ≤ 1 := by
      have habs : |φ i x| = φ i x := abs_of_nonneg hφ0
      simpa [habs] using hφ1
    have hsum :
        |(ψ i).toFun x - (ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x| + |(ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x| ≤ η + 1 := by
      have : |(ψ i).toFun x - (ContinuousMap.ofClass (φ i) : C(Fin n → ℝ, ℝ)) x| ≤ η := by
        simpa [abs_sub_comm] using hφψ
      exact add_le_add this habsφ
    have : |(ψ i).toFun x| ≤ η + 1 := le_trans htri hsum
    simpa [add_comm, add_left_comm, add_assoc] using this

  have hpointψ : ∀ i ∈ tι, ∀ x, |(ψ i).toFun x - (ψ' i).toFun x| ≤ η := by
    intro i hi x
    have hpos : 0 < (1 + η) := by linarith [hη]
    have ha_le1 : a ≤ 1 := by
      have : (1 + η)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hη.le])
      simpa [a] using this
    have hnonneg : 0 ≤ 1 - a := by linarith
    have habs : |1 - a| = 1 - a := abs_of_nonneg hnonneg
    have hcalc : 1 - a = η / (1 + η) := by
      have hb : (1 + η) ≠ 0 := hpos.ne'
      apply mul_right_cancel₀ hb
      have hl : (1 - a) * (1 + η) = η := by
        simp [a, sub_eq_add_neg, mul_add, hb, mul_comm]
      have hr : (η / (1 + η)) * (1 + η) = η := by
        simp [div_eq_mul_inv, hb]
      simp [hl, hr]
    have ha : |1 - a| = η / (1 + η) := by
      rw [habs, hcalc]
    have hmul : (ψ i).toFun x - (ψ' i).toFun x = (1 - a) * (ψ i).toFun x := by
      simp [ψ', sub_eq_add_neg]
      ring
    have habs2 : |(ψ i).toFun x - (ψ' i).toFun x| = |1 - a| * |(ψ i).toFun x| := by
      simp [hmul, abs_mul]
    have h' : |1 - a| * |(ψ i).toFun x| ≤ (η / (1 + η)) * (1 + η) := by
      gcongr
      · simp [ha]
      · exact habsψ i hi x
    have heq : (η / (1 + η)) * (1 + η) = η := by
      field_simp [hpos.ne']
    have hcoef : |1 - a| * |(ψ i).toFun x| ≤ η := le_trans h' (by simp [heq])
    simpa [habs2] using hcoef

  have hterm : ∀ i ∈ tι,
      (∫ x, |(Aι i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i x)| ∂μ) ≤
        εt + 2 * η * M := by
    intro i hi
    have h1 : (∫ x, |(Aι i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (φ i x)| ∂μ) ≤ εt :=
      hφε i hi
    have h2 : (∫ x, |(φ i x) - (ψ i x)| ∂μ) ≤ η * M := by
      have hcl : ‖(ZeroAtInftyContinuousMap.ofClass (φ i) : C₀(Fin n → ℝ, ℝ)) - C1cScalar.toC0 (n := n) (ψ i)‖ ≤ η :=
        le_of_lt (hψclose i hi)
      have := integral_abs_sub_le_mul_measureReal_univ_of_norm_sub_le (n := n) (μ := μ)
        (f := (ZeroAtInftyContinuousMap.ofClass (φ i) : C₀(Fin n → ℝ, ℝ))) (g := C1cScalar.toC0 (n := n) (ψ i)) (η := η)
        (hη := hη.le) hcl
      simpa [M, abs_sub_comm, Pi.sub_apply] using this
    have h3 : (∫ x, |(ψ i x) - (ψ' i x)| ∂μ) ≤ η * M := by
      have hmeas : MeasureTheory.AEStronglyMeasurable (fun x => |ψ i x - ψ' i x|) μ :=
        ((ψ i).contDiff.continuous.sub (ψ' i).contDiff.continuous).abs.aestronglyMeasurable
      have hInt : Integrable (fun x => |ψ i x - ψ' i x|) μ := by
        refine ForMathlib.MeasureTheory.integrable_of_ae_abs_le_const (μ := μ)
          (g := fun x => |ψ i x - ψ' i x|) (C := η) hmeas ?_
        filter_upwards [] with x
        simpa [abs_abs] using (hpointψ i hi x)
      have hmono : (∫ x, |ψ i x - ψ' i x| ∂μ) ≤ ∫ _x, η ∂μ := by
        refine MeasureTheory.integral_mono hInt (integrable_const (μ := μ) (c := η)) ?_
        intro x
        exact hpointψ i hi x
      simpa [MeasureTheory.integral_const, MeasureTheory.Measure.real, M, mul_comm, mul_left_comm, mul_assoc] using hmono
    have hIntL : Integrable (fun x =>
        |(Aι i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (ψ' i x)|) μ :=
      hψ'int i hi
    have hInt0 : Integrable (fun x =>
        |(Aι i).indicator (fun _ : (Fin n → ℝ) => (1 : ℝ)) x - (φ i x)|) μ := by
      have hmeasφ : MeasureTheory.AEStronglyMeasurable (fun x => (φ i x)) μ :=
        (φ i).continuous.aestronglyMeasurable
      have hbdφ : ∀ᵐ x ∂μ, |φ i x| ≤ (1 : ℝ) := by
        filter_upwards [] with x
        have hx := hφIcc i hi x
        rcases hx with ⟨hx0, hx1⟩
        have habs : |φ i x| = φ i x := abs_of_nonneg hx0
        simpa [habs] using hx1
      exact integrable_abs_indicator_sub_of_ae_abs_le_one (n := n) (μ := μ) (s := Aι i) (hs := hAι i hi)
        (g := fun x => φ i x) hmeasφ hbdφ
    have hInt1 : Integrable (fun x => |φ i x - ψ i x|) μ := by
      have hmeas : MeasureTheory.AEStronglyMeasurable (fun x => |φ i x - ψ i x|) μ :=
        ((φ i).continuous.sub (ψ i).contDiff.continuous).abs.aestronglyMeasurable
      have hbd : ∀ᵐ x ∂μ, |φ i x - ψ i x| ≤ η := by
        filter_upwards [] with x
        have hcl : ‖(ZeroAtInftyContinuousMap.ofClass (φ i) : C₀(Fin n → ℝ, ℝ)) - C1cScalar.toC0 (n := n) (ψ i)‖ < η :=
          hψclose i hi
        have hle : ‖((ZeroAtInftyContinuousMap.ofClass (φ i) : C₀(Fin n → ℝ, ℝ)) - C1cScalar.toC0 (n := n) (ψ i)).toBCF‖ ≤ η :=
          le_of_lt hcl
        have := (BoundedContinuousFunction.norm_le (f :=
          ((ZeroAtInftyContinuousMap.ofClass (φ i) : C₀(Fin n → ℝ, ℝ)) - C1cScalar.toC0 (n := n) (ψ i)).toBCF) (C := η)
          (by linarith [hη.le])).1 hle x
        simpa [Real.norm_eq_abs, C1cScalar.toC0, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
      refine ForMathlib.MeasureTheory.integrable_of_ae_abs_le_const (μ := μ)
        (g := fun x => |φ i x - ψ i x|) (C := η) hmeas ?_
      filter_upwards [hbd] with x hx
      simpa [abs_abs] using hx
    have hInt2 : Integrable (fun x => |ψ i x - ψ' i x|) μ := by
      have hmeas : MeasureTheory.AEStronglyMeasurable (fun x => |ψ i x - ψ' i x|) μ :=
        ((ψ i).contDiff.continuous.sub (ψ' i).contDiff.continuous).abs.aestronglyMeasurable
      refine ForMathlib.MeasureTheory.integrable_of_ae_abs_le_const (μ := μ)
        (g := fun x => |ψ i x - ψ' i x|) (C := η) hmeas ?_
      filter_upwards [] with x
      simpa [abs_abs] using (hpointψ i hi x)
    exact bvApprox2_termIntegral_le_of_triangle3 (n := n) (μ := μ) (A := Aι i)
      (φ := fun x => φ i x) (ψ := fun x => ψ i x) (ψ' := fun x => ψ' i x)
      (εt := εt) (η := η) (M := M)
      hIntL hInt0 hInt1 hInt2 h1 h2 h3

  have hsumBudget : (tι.card : ℝ) * (εt + 2 * η * M) ≤ ε := by
    have hM0 : 0 ≤ M := by simp [M]
    have htpos : 0 < t.card := by
      refine Finset.card_pos.2 ?_
      refine ⟨νs (0 : Fin n → ℝ), ?_⟩
      exact MeasureTheory.SimpleFunc.mem_range.2 ⟨(0 : Fin n → ℝ), rfl⟩
    have htcard : 0 < (t.card : ℝ) := Nat.cast_pos.2 htpos
    have hcard : tι.card = t.card := by simp [ι, tι]
    have hM1 : 0 < M + 1 := by linarith [hM0]
    have hstep : εt + 2 * η * M ≤ (16 * (M + 1)) * εt := by
      have : η = εt := rfl
      have hcoef : (1 + 2 * M : ℝ) ≤ 16 * (M + 1) := by nlinarith [hM0]
      calc
        εt + 2 * η * M = (1 + 2 * M) * εt := by
          simp [this]
          ring
        _ ≤ (16 * (M + 1)) * εt := by gcongr
    have htcard_ne : (t.card : ℝ) ≠ 0 := ne_of_gt htcard
    have hM1_ne : (M + 1) ≠ 0 := ne_of_gt hM1
    have hεt_def : (t.card : ℝ) * ((16 * (M + 1)) * εt) = ε := by
      simp [εt, htcard_ne, hM1_ne, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv]
    have : (t.card : ℝ) * (εt + 2 * η * M) ≤ (t.card : ℝ) * ((16 * (M + 1)) * εt) := by
      gcongr
    simpa [hcard, hεt_def] using le_trans this (le_of_eq rfl)

  exact bvApprox2_integral_error_le (n := n) (μ := μ) (tι := tι)
    (ν := fun x => νs x) (F := fun x => F x) (A := Aι) (ψ' := fun i x => ψ' i x)
    (εt := εt) (η := η) (M := M) (ε := ε)
    hf hψ'int hpoint hterm hsumBudget

/-- For a regular finite measure `μ`, an a.e. strongly measurable field `ν` with `‖ν‖₂ ≤ 1` a.e.
is approximated in `L¹(μ)` by test fields: for every `ε > 0` there is a `GaussianTestField` `F`
with `∫ ‖ν - F‖₂ dμ ≤ ε`.

This allows taking `F ≈ ν · 1_s` in the supremum defining `gaussianPerimeter`.

The proof chooses a measurable representative, projects it onto the ℓ2 unit ball, approximates
the result by simple functions with `SimpleFunc.approxOn`, and applies
`exists_approx_l1_of_simpleFunc_l2Norm_le_one`. -/
theorem exists_approx_l1_of_aestronglyMeasurable_l2Norm_le_one
    [IsFiniteMeasure μ] [μ.Regular]
    (ν : (Fin n → ℝ) → (Fin n → ℝ))
    (hν_meas : AEStronglyMeasurable ν μ)
    (hν_bound : ∀ᵐ x ∂μ, l2Norm (n := n) (ν x) ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : GaussianTestField n,
      (∫ x, l2Norm (n := n) (ν x - F x) ∂μ) ≤ ε := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨{ field := 0
              contDiff := by
                change ContDiff ℝ 1 (fun _ : Fin 0 → ℝ => (0 : Fin 0 → ℝ))
                exact contDiff_const
              hasCompactSupport := by simpa using (HasCompactSupport.zero : HasCompactSupport (0 :
                (Fin 0 → ℝ) → (Fin 0 → ℝ)))
              l2Norm_le_one := by intro x; simp [l2Norm] }, ?_⟩
    simpa [l2Norm] using (le_of_lt hε)

  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
  have hε1 : 0 < ε / 3 := by linarith
  have hε2 : 0 < ε / (3 * Real.sqrt (n : ℝ)) := by
    have : 0 < 3 * Real.sqrt (n : ℝ) := by nlinarith [hsqrt_pos]
    exact div_pos hε this

  -- Measurable representative.
  let νm : (Fin n → ℝ) → (Fin n → ℝ) := hν_meas.mk ν
  have hν_ae : ν =ᵐ[μ] νm := hν_meas.ae_eq_mk
  have hνm_meas : Measurable νm := hν_meas.measurable_mk

  -- Pointwise projection onto the ℓ2 unit ball.
  let νp : (Fin n → ℝ) → (Fin n → ℝ) := fun x => projL2Ball (n := n) (νm x)
  have hνp_meas : Measurable νp := (measurable_projL2Ball (n := n)).comp hνm_meas
  have hνp_l2 : ∀ x, l2Norm (n := n) (νp x) ≤ 1 := fun x => l2Norm_projL2Ball_le_one (n := n) _

  have hνp_eq : νp =ᵐ[μ] νm := by
    filter_upwards [hν_bound, hν_ae] with x hxBound hxEq
    have : νm x = ν x := hxEq.symm
    -- `νm x = ν x` here, so the a.e. bound applies.
    simp [νp, this, projL2Ball_eq_of_l2Norm_le_one (n := n) hxBound]

  have hνp_int : Integrable νp μ := by
    refine ⟨hνp_meas.aestronglyMeasurable, ?_⟩
    refine MeasureTheory.HasFiniteIntegral.of_bounded (μ := μ) (f := νp) (C := 1) ?_
    refine ae_of_all μ ?_
    intro x
    have : ‖νp x‖ ≤ l2Norm (n := n) (νp x) := norm_le_l2Norm (n := n) (νp x)
    exact le_trans this (hνp_l2 x)

  have hνp_sm : StronglyMeasurable νp := hνp_meas.stronglyMeasurable
  have : TopologicalSpace.SeparableSpace (Set.range νp ∪ {0} : Set (Fin n → ℝ)) :=
    hνp_sm.separableSpace_range_union_singleton (b := (0 : Fin n → ℝ))

  have hT :=
    MeasureTheory.tendsto_integral_norm_approxOn_sub (μ := μ) (f := νp) hνp_meas hνp_int

  have hEvent :
      ∀ᶠ k in Filter.atTop,
        (∫ x, ‖(MeasureTheory.SimpleFunc.approxOn νp hνp_meas (Set.range νp ∪ {0}) 0 (by simp) k x) -
            νp x‖ ∂μ) < ε / (3 * Real.sqrt (n : ℝ)) := by
    have : Set.Iio (ε / (3 * Real.sqrt (n : ℝ))) ∈ nhds (0 : ℝ) := Iio_mem_nhds hε2
    exact hT.eventually this

  rcases (Filter.eventually_atTop.1 hEvent) with ⟨k0, hk0⟩
  let νs : MeasureTheory.SimpleFunc (Fin n → ℝ) (Fin n → ℝ) :=
    MeasureTheory.SimpleFunc.approxOn νp hνp_meas (Set.range νp ∪ {0}) 0 (by simp) k0

  have hνs_l1 :
      (∫ x, ‖(νs x) - νp x‖ ∂μ) ≤ ε / (3 * Real.sqrt (n : ℝ)) := by
    exact le_of_lt (hk0 k0 le_rfl)

  have hνs_bound : ∀ x, l2Norm (n := n) (νs x) ≤ 1 := by
    intro x
    have hx : νs x ∈ (Set.range νp ∪ {0} : Set (Fin n → ℝ)) := by
      simpa [νs] using
        (MeasureTheory.SimpleFunc.approxOn_mem (f := νp) hνp_meas (s := (Set.range νp ∪ {0}))
          (y₀ := (0 : Fin n → ℝ)) (h₀ := by simp) k0 x)
    rcases hx with hx | hx
    · rcases hx with ⟨y, hy⟩
      simpa [hy] using hνp_l2 y
    · -- `νs x = 0`
      have : νs x = 0 := by simpa using hx
      simp [this, l2Norm]

  have hνs_l2 :
      (∫ x, l2Norm (n := n) (νs x - νp x) ∂μ) ≤ ε / 3 := by
    have hle :
        (fun x => l2Norm (n := n) (νs x - νp x)) ≤ᵐ[μ]
          fun x => Real.sqrt (n : ℝ) * ‖(νs x - νp x)‖ := by
      refine ae_of_all μ ?_
      intro x
      simpa [mul_assoc] using
        (l2Norm_le_sqrt_card_mul_norm (n := n) (v := (νs x - νp x)))
    have hgi :
        Integrable (fun x => Real.sqrt (n : ℝ) * ‖(νs x - νp x)‖) μ := by
      -- integrable since it is a constant multiple of an integrable function
      have : Integrable (fun x => ‖(νs x - νp x)‖) μ := by
        -- bounded by `2` in a finite measure space
        refine ⟨(νs.measurable.sub hνp_meas).norm.aestronglyMeasurable, ?_⟩
        refine MeasureTheory.HasFiniteIntegral.of_bounded (μ := μ) (f := fun x => ‖νs x - νp x‖)
          (C := 2) ?_
        refine ae_of_all μ ?_
        intro x
        have hνs1 : ‖νs x‖ ≤ 1 := le_trans (norm_le_l2Norm (n := n) (νs x)) (hνs_bound x)
        have hνp1 : ‖νp x‖ ≤ 1 := le_trans (norm_le_l2Norm (n := n) (νp x)) (hνp_l2 x)
        have : ‖νs x - νp x‖ ≤ 2 := by
          calc
            ‖νs x - νp x‖ ≤ ‖νs x‖ + ‖νp x‖ := norm_sub_le _ _
            _ ≤ 2 := by linarith
        have hn : 0 ≤ ‖νs x - νp x‖ := norm_nonneg _
        simpa [Real.norm_eq_abs, abs_of_nonneg hn] using this
      simpa [mul_assoc] using this.const_mul (Real.sqrt (n : ℝ))
    have hmono := MeasureTheory.integral_mono_of_nonneg (μ := μ)
      (hf := by
        refine ae_of_all μ ?_
        intro x
        simp [l2Norm]) hgi hle
    calc
      (∫ x, l2Norm (n := n) (νs x - νp x) ∂μ)
          ≤ ∫ x, Real.sqrt (n : ℝ) * ‖(νs x - νp x)‖ ∂μ := hmono
      _ = Real.sqrt (n : ℝ) * (∫ x, ‖(νs x - νp x)‖ ∂μ) := by
            simpa [mul_assoc] using (MeasureTheory.integral_const_mul (Real.sqrt (n : ℝ)) fun x =>
              ‖(νs x - νp x)‖)
      _ ≤ Real.sqrt (n : ℝ) * (ε / (3 * Real.sqrt (n : ℝ))) := by gcongr
      _ = ε / 3 := by
            field_simp [ne_of_gt hsqrt_pos]

  -- Approximate the simple function `νs` by a test field.
  rcases exists_approx_l1_of_simpleFunc_l2Norm_le_one (n := n) (μ := μ) νs hνs_bound hε1 with
    ⟨F, hF⟩
  refine ⟨F, ?_⟩

  have hν_int :
      (∫ x, l2Norm (n := n) (ν x - F x) ∂μ) = ∫ x, l2Norm (n := n) (νm x - F x) ∂μ := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hν_ae] with x hx
    simp [hx]

  have hνm_int :
      (∫ x, l2Norm (n := n) (νm x - F x) ∂μ) = ∫ x, l2Norm (n := n) (νp x - F x) ∂μ := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hνp_eq] with x hx
    simp [hx]

  have htri :
      (∫ x, l2Norm (n := n) (νp x - F x) ∂μ) ≤
        (∫ x, l2Norm (n := n) (νs x - νp x) ∂μ) + ∫ x, l2Norm (n := n) (νs x - F x) ∂μ := by
    have hle :
        (fun x => l2Norm (n := n) (νp x - F x)) ≤ᵐ[μ]
          fun x => l2Norm (n := n) (νs x - νp x) + l2Norm (n := n) (νs x - F x) := by
      refine ae_of_all μ ?_
      intro x
      have hadd : νp x - F x = (νp x - νs x) + (νs x - F x) := by abel
      have htri' :=
        Gaussian.BV.l2Norm_add_le (n := n) (v := (νp x - νs x)) (w := (νs x - F x))
      have hsymm : l2Norm (n := n) (νp x - νs x) = l2Norm (n := n) (νs x - νp x) := by
        have : νp x - νs x = -(νs x - νp x) := by abel
        calc
          l2Norm (n := n) (νp x - νs x) = l2Norm (n := n) (-(νs x - νp x)) := by
            simp
          _ = l2Norm (n := n) (νs x - νp x) := by
            simpa using (l2Norm_neg (n := n) (νs x - νp x))
      have hEq : l2Norm (n := n) (νp x - F x) =
          l2Norm (n := n) ((νp x - νs x) + (νs x - F x)) := by
        simp
      have htri'' :
          l2Norm (n := n) (νp x - F x) ≤ l2Norm (n := n) (νp x - νs x) + l2Norm (n := n) (νs x - F x) := by
        calc
          l2Norm (n := n) (νp x - F x) = l2Norm (n := n) ((νp x - νs x) + (νs x - F x)) := hEq
          _ ≤ l2Norm (n := n) (νp x - νs x) + l2Norm (n := n) (νs x - F x) := htri'
      simpa [hsymm] using htri''
    -- Integrate the pointwise triangle inequality.
    have hf_int : Integrable (fun x => l2Norm (n := n) (νp x - F x)) μ := by
      refine ⟨((measurable_l2Norm (n := n)).comp (hνp_meas.sub (F.contDiff.continuous.measurable))).aestronglyMeasurable, ?_⟩
      refine MeasureTheory.HasFiniteIntegral.of_bounded (μ := μ)
        (f := fun x => l2Norm (n := n) (νp x - F x)) (C := 2) ?_
      refine ae_of_all μ ?_
      intro x
      -- `‖νp - F‖₂ ≤ ‖νp‖₂ + ‖F‖₂ ≤ 2`.
      have hsub :=
        (Gaussian.BV.l2Norm_add_le (n := n) (v := νp x) (w := -(F x)))
      have : νp x - F x = νp x + -(F x) := by abel
      have hFn : l2Norm (n := n) (-(F x)) = l2Norm (n := n) (F x) := by simp [l2Norm]
      have : l2Norm (n := n) (νp x - F x) ≤ l2Norm (n := n) (νp x) + l2Norm (n := n) (F x) := by
        simpa [this, hFn] using hsub
      have hsum : l2Norm (n := n) (νp x) + l2Norm (n := n) (F x) ≤ 2 := by
        calc
          l2Norm (n := n) (νp x) + l2Norm (n := n) (F x)
              ≤ 1 + 1 := add_le_add (hνp_l2 x) (F.l2Norm_le_one x)
          _ = 2 := by norm_num
      have hn : 0 ≤ l2Norm (n := n) (νp x - F x) := by simp [l2Norm]
      have : l2Norm (n := n) (νp x - F x) ≤ 2 := le_trans this hsum
      simpa [Real.norm_eq_abs, abs_of_nonneg hn] using this

    have hA_int : Integrable (fun x => l2Norm (n := n) (νs x - νp x)) μ := by
      refine ⟨((measurable_l2Norm (n := n)).comp (νs.measurable.sub hνp_meas)).aestronglyMeasurable, ?_⟩
      refine MeasureTheory.HasFiniteIntegral.of_bounded (μ := μ)
        (f := fun x => l2Norm (n := n) (νs x - νp x)) (C := 2) ?_
      refine ae_of_all μ ?_
      intro x
      have hsub :=
        (Gaussian.BV.l2Norm_add_le (n := n) (v := νs x) (w := -(νp x)))
      have : νs x - νp x = νs x + -(νp x) := by abel
      have hνp' : l2Norm (n := n) (-(νp x)) = l2Norm (n := n) (νp x) := by simp [l2Norm]
      have hle' : l2Norm (n := n) (νs x - νp x) ≤ l2Norm (n := n) (νs x) + l2Norm (n := n) (νp x) := by
        simpa [this, hνp'] using hsub
      have hsum : l2Norm (n := n) (νs x) + l2Norm (n := n) (νp x) ≤ 2 := by
        calc
          l2Norm (n := n) (νs x) + l2Norm (n := n) (νp x) ≤ 1 + 1 :=
            add_le_add (hνs_bound x) (hνp_l2 x)
          _ = 2 := by norm_num
      have hn : 0 ≤ l2Norm (n := n) (νs x - νp x) := by simp [l2Norm]
      have : l2Norm (n := n) (νs x - νp x) ≤ 2 := le_trans hle' hsum
      simpa [Real.norm_eq_abs, abs_of_nonneg hn] using this

    have hB_int : Integrable (fun x => l2Norm (n := n) (νs x - F x)) μ := by
      refine ⟨((measurable_l2Norm (n := n)).comp (νs.measurable.sub (F.contDiff.continuous.measurable))).aestronglyMeasurable, ?_⟩
      refine MeasureTheory.HasFiniteIntegral.of_bounded (μ := μ)
        (f := fun x => l2Norm (n := n) (νs x - F x)) (C := 2) ?_
      refine ae_of_all μ ?_
      intro x
      have hsub :=
        (Gaussian.BV.l2Norm_add_le (n := n) (v := νs x) (w := -(F x)))
      have : νs x - F x = νs x + -(F x) := by abel
      have hFn : l2Norm (n := n) (-(F x)) = l2Norm (n := n) (F x) := by simp [l2Norm]
      have hle' : l2Norm (n := n) (νs x - F x) ≤ l2Norm (n := n) (νs x) + l2Norm (n := n) (F x) := by
        simpa [this, hFn] using hsub
      have hsum : l2Norm (n := n) (νs x) + l2Norm (n := n) (F x) ≤ 2 := by
        calc
          l2Norm (n := n) (νs x) + l2Norm (n := n) (F x) ≤ 1 + 1 :=
            add_le_add (hνs_bound x) (F.l2Norm_le_one x)
          _ = 2 := by norm_num
      have hn : 0 ≤ l2Norm (n := n) (νs x - F x) := by simp [l2Norm]
      have : l2Norm (n := n) (νs x - F x) ≤ 2 := le_trans hle' hsum
      simpa [Real.norm_eq_abs, abs_of_nonneg hn] using this

    have hg_int :
        Integrable (fun x => l2Norm (n := n) (νs x - νp x) + l2Norm (n := n) (νs x - F x)) μ :=
      hA_int.add hB_int

    have hmono := MeasureTheory.integral_mono_ae (μ := μ) hf_int hg_int hle
    have hsum : (∫ x, l2Norm (n := n) (νs x - νp x) + l2Norm (n := n) (νs x - F x) ∂μ) =
        (∫ x, l2Norm (n := n) (νs x - νp x) ∂μ) + ∫ x, l2Norm (n := n) (νs x - F x) ∂μ := by
      simpa using (MeasureTheory.integral_add hA_int hB_int)
    exact le_trans hmono (le_of_eq hsum)

  calc
    (∫ x, l2Norm (n := n) (ν x - F x) ∂μ)
        = ∫ x, l2Norm (n := n) (νm x - F x) ∂μ := hν_int
    _ = ∫ x, l2Norm (n := n) (νp x - F x) ∂μ := hνm_int
    _ ≤ (∫ x, l2Norm (n := n) (νs x - νp x) ∂μ) + ∫ x, l2Norm (n := n) (νs x - F x) ∂μ := htri
    _ ≤ (ε / 3) + (ε / 3) := by gcongr
    _ ≤ ε := by linarith

end GaussianTestField

end

end Gaussian
