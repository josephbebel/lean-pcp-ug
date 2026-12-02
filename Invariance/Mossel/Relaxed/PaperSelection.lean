import Invariance.Mossel.MIST.ProductOverlap
import Invariance.Mossel.Relaxed.InfluenceSelection

/-!
# Relaxed influence selection for products of correlated spaces

This file transfers the high-influence selection step of the proof of Mossel's
Proposition 1.15 (relaxed Majority Is Stablest) from coefficient models to functions on finite
products of correlated spaces, with the no-common hypothesis `MistPaperBlockNoCommon`. It proves
the selection part of the relaxed argument, before the averaging:

* the sets of coordinates with degree-`d` influence above `τ` for `f` and for `g` are disjoint
  when, at degree `e ≥ d`, no coordinate has influence above `τ' ≤ τ` for both;
* their union has at most `2d / τ` elements;
* on that union, after applying the noise operator with parameter `θ` to both coefficient
  models, one side has ordinary influence at most `τ' + θ^(2e)`.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability.FiniteProbabilityMass Probability

noncomputable section

namespace MultilinearCoefficientModel

variable {n m : ℕ}

/--
If `d ≤ e`, `τ' ≤ τ`, at every coordinate the smaller degree-`e` influence is at most `τ'`, and
the left model has degree-`d` influence above `τ` at `i`, then the right model has degree-`e`
influence at most `τ'` at `i`.
-/
theorem lowDegreeInfluence_right_le_of_left_highLowDegree
    (pModel rModel : MultilinearCoefficientModel n m)
    {d e : ℕ} (hde : d ≤ e) {τ τ' : ℝ} (hτ : τ' ≤ τ)
    (hmin : ∀ i : Fin n,
      min (pModel.lowDegreeInfluence e i) (rModel.lowDegreeInfluence e i) ≤ τ')
    {i : Fin n} (hiP : i ∈ pModel.highLowDegreeInfluenceSet d τ) :
    rModel.lowDegreeInfluence e i ≤ τ' := by
  have hP_d : τ < pModel.lowDegreeInfluence d i :=
    (pModel.mem_highLowDegreeInfluenceSet_iff).mp hiP
  have hP_e : τ' < pModel.lowDegreeInfluence e i :=
    hτ.trans_lt (hP_d.trans_le (pModel.lowDegreeInfluence_mono hde i))
  by_contra hR
  have hR_e : τ' < rModel.lowDegreeInfluence e i := lt_of_not_ge hR
  have hmin_lt :
      τ' < min (pModel.lowDegreeInfluence e i) (rModel.lowDegreeInfluence e i) :=
    lt_min hP_e hR_e
  exact not_lt_of_ge (hmin i) hmin_lt

/--
The mirror image of `lowDegreeInfluence_right_le_of_left_highLowDegree`: high degree-`d`
influence of the right model at `i` forces degree-`e` influence at most `τ'` of the left model.
-/
theorem lowDegreeInfluence_left_le_of_right_highLowDegree
    (pModel rModel : MultilinearCoefficientModel n m)
    {d e : ℕ} (hde : d ≤ e) {τ τ' : ℝ} (hτ : τ' ≤ τ)
    (hmin : ∀ i : Fin n,
      min (pModel.lowDegreeInfluence e i) (rModel.lowDegreeInfluence e i) ≤ τ')
    {i : Fin n} (hiR : i ∈ rModel.highLowDegreeInfluenceSet d τ) :
    pModel.lowDegreeInfluence e i ≤ τ' := by
  have hR_d : τ < rModel.lowDegreeInfluence d i :=
    (rModel.mem_highLowDegreeInfluenceSet_iff).mp hiR
  have hR_e : τ' < rModel.lowDegreeInfluence e i :=
    hτ.trans_lt (hR_d.trans_le (rModel.lowDegreeInfluence_mono hde i))
  by_contra hP
  have hP_e : τ' < pModel.lowDegreeInfluence e i := lt_of_not_ge hP
  have hmin_lt :
      τ' < min (pModel.lowDegreeInfluence e i) (rModel.lowDegreeInfluence e i) :=
    lt_min hP_e hR_e
  exact not_lt_of_ge (hmin i) hmin_lt

end MultilinearCoefficientModel

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

/-- Left degree-`L` high-influence coordinates at threshold `τ`. -/
def mistPaperLeftHighBlockInfluenceSet
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (N L : ℕ) (τ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ) :
    Finset (Fin (N + 1)) :=
  (pairLeftSourceModel EX N f).highLowDegreeInfluenceSet L τ

/-- Right degree-`L` high-influence coordinates at threshold `τ`. -/
def mistPaperRightHighBlockInfluenceSet
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N L : ℕ) (τ : ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) :
    Finset (Fin (N + 1)) :=
  (pairRightSourceModel EY N g).highLowDegreeInfluenceSet L τ

/-- Union of the left and right high-influence coordinate sets; these are the coordinates
that are averaged out. -/
def mistPaperHighBlockInfluenceUnion
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N L : ℕ) (τ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) :
    Finset (Fin (N + 1)) :=
  mistPaperLeftHighBlockInfluenceSet PXY EX N L τ f ∪
    mistPaperRightHighBlockInfluenceSet PXY EY N L τ g

theorem mem_mistPaperLeftHighBlockInfluenceSet_iff
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (N L : ℕ) (τ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ) (i : Fin (N + 1)) :
    i ∈ mistPaperLeftHighBlockInfluenceSet PXY EX N L τ f ↔
      τ < mistPaperLeftBlockInfluence PXY EX N L f i := by
  exact (pairLeftSourceModel EX N f).mem_highLowDegreeInfluenceSet_iff

theorem mem_mistPaperRightHighBlockInfluenceSet_iff
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N L : ℕ) (τ : ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) (i : Fin (N + 1)) :
    i ∈ mistPaperRightHighBlockInfluenceSet PXY EY N L τ g ↔
      τ < mistPaperRightBlockInfluence PXY EY N L g i := by
  exact (pairRightSourceModel EY N g).mem_highLowDegreeInfluenceSet_iff

theorem mistPaperLeftHighBlockInfluenceSet_card_le_degree_div
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (N L : ℕ) {τ : ℝ}
    (f : NonemptyTensorPowerType X N → ℝ)
    (hτ : 0 < τ)
    (hf : ∀ x : NonemptyTensorPowerType X N, 0 ≤ f x ∧ f x ≤ 1) :
    ((mistPaperLeftHighBlockInfluenceSet PXY EX N L τ f).card : ℝ)
      ≤ (L : ℝ) / τ := by
  have hvar :
      (pairLeftSourceModel EX N f).variance ≤ 1 := by
    have hquarter :=
      prefixCoefficientModel_variance_le_quarter_of_mem_Icc EX N f hf
    have hquarter' :
        (pairLeftSourceModel EX N f).variance ≤ 1 / 4 := by
      simpa [pairLeftSourceModel] using hquarter
    linarith
  simpa [mistPaperLeftHighBlockInfluenceSet] using
    (pairLeftSourceModel EX N f).highLowDegreeInfluenceSet_card_le_degree_div_of_variance_le_one
      L hτ hvar

theorem mistPaperRightHighBlockInfluenceSet_card_le_degree_div
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N L : ℕ) {τ : ℝ}
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hτ : 0 < τ)
    (hg : ∀ y : NonemptyTensorPowerType Y N, 0 ≤ g y ∧ g y ≤ 1) :
    ((mistPaperRightHighBlockInfluenceSet PXY EY N L τ g).card : ℝ)
      ≤ (L : ℝ) / τ := by
  have hvar :
      (pairRightSourceModel EY N g).variance ≤ 1 := by
    have hquarter :=
      prefixCoefficientModel_variance_le_quarter_of_mem_Icc EY N g hg
    have hquarter' :
        (pairRightSourceModel EY N g).variance ≤ 1 / 4 := by
      simpa [pairRightSourceModel] using hquarter
    linarith
  simpa [mistPaperRightHighBlockInfluenceSet] using
    (pairRightSourceModel EY N g).highLowDegreeInfluenceSet_card_le_degree_div_of_variance_le_one
      L hτ hvar

theorem mistPaperHighBlockInfluenceUnion_card_le_two_mul_degree_div
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N L : ℕ) {τ : ℝ}
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hτ : 0 < τ)
    (hfg : PairFunctionsMemIccLeftRight f g) :
    ((mistPaperHighBlockInfluenceUnion PXY EX EY N L τ f g).card : ℝ)
      ≤ 2 * (L : ℝ) / τ := by
  have hcard_nat :
      (mistPaperHighBlockInfluenceUnion PXY EX EY N L τ f g).card
        ≤
      (mistPaperLeftHighBlockInfluenceSet PXY EX N L τ f).card +
        (mistPaperRightHighBlockInfluenceSet PXY EY N L τ g).card := by
    simpa [mistPaperHighBlockInfluenceUnion] using
      Finset.card_union_le
        (mistPaperLeftHighBlockInfluenceSet PXY EX N L τ f)
        (mistPaperRightHighBlockInfluenceSet PXY EY N L τ g)
  have hcard :
      ((mistPaperHighBlockInfluenceUnion PXY EX EY N L τ f g).card : ℝ)
        ≤
      ((mistPaperLeftHighBlockInfluenceSet PXY EX N L τ f).card : ℝ) +
        ((mistPaperRightHighBlockInfluenceSet PXY EY N L τ g).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hleft :=
    mistPaperLeftHighBlockInfluenceSet_card_le_degree_div
      PXY EX N L f hτ hfg.1
  have hright :=
    mistPaperRightHighBlockInfluenceSet_card_le_degree_div
      PXY EY N L g hτ hfg.2
  calc
    ((mistPaperHighBlockInfluenceUnion PXY EX EY N L τ f g).card : ℝ)
        ≤
      ((mistPaperLeftHighBlockInfluenceSet PXY EX N L τ f).card : ℝ) +
        ((mistPaperRightHighBlockInfluenceSet PXY EY N L τ g).card : ℝ) := hcard
    _ ≤ (L : ℝ) / τ + (L : ℝ) / τ := add_le_add hleft hright
    _ = 2 * (L : ℝ) / τ := by ring

theorem mistPaperHighBlockInfluenceSets_disjoint_of_noCommon_higherDegree
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N : ℕ) {d e : ℕ} (hde : d ≤ e) {τ τ' : ℝ}
    (hτ : τ' ≤ τ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hnoCommon : MistPaperBlockNoCommon PXY EX EY N e f g τ') :
    Disjoint
      (mistPaperLeftHighBlockInfluenceSet PXY EX N d τ f)
      (mistPaperRightHighBlockInfluenceSet PXY EY N d τ g) := by
  let pModel := pairLeftSourceModel EX N f
  let rModel := pairRightSourceModel EY N g
  have hmin : ∀ i : Fin (N + 1),
      min (pModel.lowDegreeInfluence e i) (rModel.lowDegreeInfluence e i) ≤ τ' := by
    simpa [pModel, rModel, MistPaperBlockNoCommon, mistPaperLeftBlockInfluence,
      mistPaperRightBlockInfluence] using hnoCommon
  simpa [pModel, rModel, mistPaperLeftHighBlockInfluenceSet,
    mistPaperRightHighBlockInfluenceSet] using
    pModel.disjoint_highLowDegreeInfluenceSet_of_min_higherDegree_le
      rModel hde hτ hmin

/--
On the union of the high-influence sets, after applying the noise operator with parameter
`0 ≤ θ ≤ 1`, one of the two coefficient models has ordinary influence at most `τ' + θ^(2e)`,
when `f, g` are `[0,1]`-valued, `d ≤ e`, `τ' ≤ τ`, and the degree-`e` no-common condition holds
with threshold `τ'`.
-/
theorem mistPaperHighBlockInfluenceUnion_smoothed_noCommon_of_noCommon_higherDegree
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N : ℕ) {d e : ℕ} (hde : d ≤ e) {τ τ' θ : ℝ}
    (hτ : τ' ≤ τ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hfg : PairFunctionsMemIccLeftRight f g)
    (hnoCommon : MistPaperBlockNoCommon PXY EX EY N e f g τ') :
    ∀ i ∈ mistPaperHighBlockInfluenceUnion PXY EX EY N d τ f g,
      min
          (((pairLeftSourceModel EX N f).noise θ).influence i)
          (((pairRightSourceModel EY N g).noise θ).influence i)
        ≤ τ' + θ ^ (2 * e) := by
  intro i hi
  let pModel := pairLeftSourceModel EX N f
  let rModel := pairRightSourceModel EY N g
  have hmin : ∀ j : Fin (N + 1),
      min (pModel.lowDegreeInfluence e j) (rModel.lowDegreeInfluence e j) ≤ τ' := by
    simpa [pModel, rModel, MistPaperBlockNoCommon, mistPaperLeftBlockInfluence,
      mistPaperRightBlockInfluence] using hnoCommon
  have hPvar : pModel.variance ≤ 1 := by
    have hquarter :=
      prefixCoefficientModel_variance_le_quarter_of_mem_Icc EX N f hfg.1
    have hquarter' : pModel.variance ≤ 1 / 4 := by
      simpa [pModel, pairLeftSourceModel] using hquarter
    linarith
  have hRvar : rModel.variance ≤ 1 := by
    have hquarter :=
      prefixCoefficientModel_variance_le_quarter_of_mem_Icc EY N g hfg.2
    have hquarter' : rModel.variance ≤ 1 / 4 := by
      simpa [rModel, pairRightSourceModel] using hquarter
    linarith
  have hi_union :
      i ∈ mistPaperLeftHighBlockInfluenceSet PXY EX N d τ f ∪
        mistPaperRightHighBlockInfluenceSet PXY EY N d τ g := by
    simpa [mistPaperHighBlockInfluenceUnion] using hi
  rcases Finset.mem_union.mp hi_union with hiP | hiR
  · have hR_low : rModel.lowDegreeInfluence e i ≤ τ' :=
      MultilinearCoefficientModel.lowDegreeInfluence_right_le_of_left_highLowDegree
        pModel rModel hde hτ hmin
        (by simpa [pModel, mistPaperLeftHighBlockInfluenceSet] using hiP)
    have hR_inf :
        (rModel.noise θ).influence i ≤ rModel.lowDegreeInfluence e i + θ ^ (2 * e) :=
      rModel.influence_noise_le_lowDegreeInfluence_add_pow_of_variance_le_one
        hθ0 hθ1 hRvar i
    have hR_bound :
        (rModel.noise θ).influence i ≤ τ' + θ ^ (2 * e) := by
      calc
        (rModel.noise θ).influence i
            ≤ rModel.lowDegreeInfluence e i + θ ^ (2 * e) := hR_inf
        _ ≤ τ' + θ ^ (2 * e) :=
            add_le_add hR_low (le_refl (θ ^ (2 * e)))
    exact le_trans (min_le_right _ _) hR_bound
  · have hP_low : pModel.lowDegreeInfluence e i ≤ τ' :=
      MultilinearCoefficientModel.lowDegreeInfluence_left_le_of_right_highLowDegree
        pModel rModel hde hτ hmin
        (by simpa [rModel, mistPaperRightHighBlockInfluenceSet] using hiR)
    have hP_inf :
        (pModel.noise θ).influence i ≤ pModel.lowDegreeInfluence e i + θ ^ (2 * e) :=
      pModel.influence_noise_le_lowDegreeInfluence_add_pow_of_variance_le_one
        hθ0 hθ1 hPvar i
    have hP_bound :
        (pModel.noise θ).influence i ≤ τ' + θ ^ (2 * e) := by
      calc
        (pModel.noise θ).influence i
            ≤ pModel.lowDegreeInfluence e i + θ ^ (2 * e) := hP_inf
        _ ≤ τ' + θ ^ (2 * e) :=
            add_le_add hP_low (le_refl (θ ^ (2 * e)))
    exact le_trans (min_le_left _ _) hP_bound

/--
The relaxed selection step for products of correlated spaces, under the hypotheses of
`mistPaperHighBlockInfluenceUnion_smoothed_noCommon_of_noCommon_higherDegree` and `τ > 0`: the
left and right high-influence sets are disjoint, their union has at most `2d/τ` elements, and
on that union one side has smoothed ordinary influence at most `τ' + θ^(2e)`.
-/
theorem mistPaperHighBlockInfluenceUnion_card_and_smoothed_noCommon
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N : ℕ) {d e : ℕ} (hde : d ≤ e) {τ τ' θ : ℝ}
    (hτ_pos : 0 < τ) (hτ : τ' ≤ τ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hfg : PairFunctionsMemIccLeftRight f g)
    (hnoCommon : MistPaperBlockNoCommon PXY EX EY N e f g τ') :
    Disjoint
        (mistPaperLeftHighBlockInfluenceSet PXY EX N d τ f)
        (mistPaperRightHighBlockInfluenceSet PXY EY N d τ g) ∧
    ((mistPaperHighBlockInfluenceUnion PXY EX EY N d τ f g).card : ℝ)
      ≤ 2 * (d : ℝ) / τ ∧
    ∀ i ∈ mistPaperHighBlockInfluenceUnion PXY EX EY N d τ f g,
      min
          (((pairLeftSourceModel EX N f).noise θ).influence i)
          (((pairRightSourceModel EY N g).noise θ).influence i)
        ≤ τ' + θ ^ (2 * e) := by
  exact
    ⟨mistPaperHighBlockInfluenceSets_disjoint_of_noCommon_higherDegree
        PXY EX EY N hde hτ f g hnoCommon,
      mistPaperHighBlockInfluenceUnion_card_le_two_mul_degree_div
        PXY EX EY N d f g hτ_pos hfg,
      mistPaperHighBlockInfluenceUnion_smoothed_noCommon_of_noCommon_higherDegree
        PXY EX EY N hde hτ hθ0 hθ1 f g hfg hnoCommon⟩

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
