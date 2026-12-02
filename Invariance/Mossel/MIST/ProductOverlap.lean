import Invariance.Mossel.MIST.Theorem

/-!
# Product overlap and common influences

This file relates two forms of the hypothesis of the upper bound in Theorem 6.3 of Mossel,
*Gaussian bounds for noise correlation of functions* (the "Majority is Stablest" type bound,
MIST), for functions `f, g` on a finite correlated product space. Write `A_i` and `B_i` for the
degree-`L` influences of coordinate `i` on `f` and on `g`. The *no-common* condition says
`min(A_i, B_i) ≤ Θ` for every `i` (`MistPaperBlockNoCommon`); the *product overlap* is
`∑ᵢ A_i B_i` (`mistPaperBlockProductOverlap`).

For `[0,1]`-valued `f` and `g`, Proposition 3.8 (`∑ᵢ Inf_i^{≤L} ≤ L · Var`) and `Var ≤ 1` give
`∑ᵢ A_i ≤ L` and `∑ᵢ B_i ≤ L`, so the no-common condition implies product overlap at most
`2 L Θ`. Consequently an upper bound of the form "small product overlap implies
`E[f g] ≤ StabThrMax₂ ρ (E f) (E g) + ε`" (`MistPaperProductOverlapUpperBound`) implies the same
bound under the no-common condition (`MistPaperNoCommonUpperBound`), with threshold
`Θ = κ / (2 L)`. Both bounds are `Prop`-valued structures; this file proves the implication
between them and neither of them.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

/-- The degree-`L` influence of coordinate `i` on `f`, computed in the left complete bases `EX`. -/
def mistPaperLeftBlockInfluence
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (N L : ℕ)
    (f : NonemptyTensorPowerType X N → ℝ) (i : Fin (N + 1)) : ℝ :=
  (pairLeftSourceModel EX N f).lowDegreeInfluence L i

/-- The degree-`L` influence of coordinate `i` on `g`, computed in the right complete bases `EY`.
-/
def mistPaperRightBlockInfluence
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N L : ℕ)
    (g : NonemptyTensorPowerType Y N → ℝ) (i : Fin (N + 1)) : ℝ :=
  (pairRightSourceModel EY N g).lowDegreeInfluence L i

/--
The product overlap `∑ᵢ A_i B_i` of the degree-`L` influence profiles `A` of `f` and `B` of `g`.
-/
def mistPaperBlockProductOverlap
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N L : ℕ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) : ℝ :=
  ∑ i : Fin (N + 1),
    mistPaperLeftBlockInfluence PXY EX N L f i *
      mistPaperRightBlockInfluence PXY EY N L g i

/-- Coordinatewise nonnegativity of the left low-degree influence profile. -/
theorem mistPaperLeftBlockInfluence_nonneg
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (N L : ℕ)
    (f : NonemptyTensorPowerType X N → ℝ) (i : Fin (N + 1)) :
    0 ≤ mistPaperLeftBlockInfluence PXY EX N L f i := by
  exact (pairLeftSourceModel EX N f).lowDegreeInfluence_nonneg L i

/-- Coordinatewise nonnegativity of the right low-degree influence profile. -/
theorem mistPaperRightBlockInfluence_nonneg
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N L : ℕ)
    (g : NonemptyTensorPowerType Y N → ℝ) (i : Fin (N + 1)) :
    0 ≤ mistPaperRightBlockInfluence PXY EY N L g i := by
  exact (pairRightSourceModel EY N g).lowDegreeInfluence_nonneg L i

/--
For `[0,1]`-valued `f`, the degree-`L` influences of `f` sum to at most `L` (Proposition 3.8 with
`Var f ≤ 1`).
-/
theorem sum_mistPaperLeftBlockInfluence_le_degree
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (N L : ℕ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (hf : ∀ x : NonemptyTensorPowerType X N, 0 ≤ f x ∧ f x ≤ 1) :
    (∑ i : Fin (N + 1), mistPaperLeftBlockInfluence PXY EX N L f i)
      ≤ (L : ℝ) := by
  have hsum :=
    (pairLeftSourceModel EX N f).sum_lowDegreeInfluence_le_degree_mul_variance L
  have hvar_quarter :
      (pairLeftSourceModel EX N f).variance ≤ 1 / 4 :=
    prefixCoefficientModel_variance_le_quarter_of_mem_Icc EX N f hf
  have hvar_one :
      (pairLeftSourceModel EX N f).variance ≤ 1 := by
    linarith
  have hL_nonneg : 0 ≤ (L : ℝ) := by positivity
  calc
    (∑ i : Fin (N + 1), mistPaperLeftBlockInfluence PXY EX N L f i)
        =
      ∑ i : Fin (N + 1),
        (pairLeftSourceModel EX N f).lowDegreeInfluence L i := rfl
    _ ≤ (L : ℝ) * (pairLeftSourceModel EX N f).variance := hsum
    _ ≤ (L : ℝ) * 1 := by
          exact mul_le_mul_of_nonneg_left hvar_one hL_nonneg
    _ = (L : ℝ) := by ring

/--
For `[0,1]`-valued `g`, the degree-`L` influences of `g` sum to at most `L` (Proposition 3.8 with
`Var g ≤ 1`).
-/
theorem sum_mistPaperRightBlockInfluence_le_degree
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N L : ℕ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hg : ∀ y : NonemptyTensorPowerType Y N, 0 ≤ g y ∧ g y ≤ 1) :
    (∑ i : Fin (N + 1), mistPaperRightBlockInfluence PXY EY N L g i)
      ≤ (L : ℝ) := by
  have hsum :=
    (pairRightSourceModel EY N g).sum_lowDegreeInfluence_le_degree_mul_variance L
  have hvar_quarter :
      (pairRightSourceModel EY N g).variance ≤ 1 / 4 :=
    prefixCoefficientModel_variance_le_quarter_of_mem_Icc EY N g hg
  have hvar_one :
      (pairRightSourceModel EY N g).variance ≤ 1 := by
    linarith
  have hL_nonneg : 0 ≤ (L : ℝ) := by positivity
  calc
    (∑ i : Fin (N + 1), mistPaperRightBlockInfluence PXY EY N L g i)
        =
      ∑ i : Fin (N + 1),
        (pairRightSourceModel EY N g).lowDegreeInfluence L i := rfl
    _ ≤ (L : ℝ) * (pairRightSourceModel EY N g).variance := hsum
    _ ≤ (L : ℝ) * 1 := by
          exact mul_le_mul_of_nonneg_left hvar_one hL_nonneg
    _ = (L : ℝ) := by ring

/-- The product overlap `∑ᵢ A_i B_i` of two profiles `A, B : ι → ℝ`. -/
def blockProfileProductOverlap
    {ι : Type*} [Fintype ι] (A B : ι → ℝ) : ℝ :=
  ∑ i : ι, A i * B i

/--
For nonnegative profiles with `min(A_i, B_i) ≤ Θ` for all `i`, the product overlap is at most
`Θ (∑ᵢ A_i + ∑ᵢ B_i)`.
-/
theorem blockProfileProductOverlap_le_threshold_mul_sum_of_noCommon
    {ι : Type*} [Fintype ι]
    {A B : ι → ℝ} {Θ : ℝ}
    (hΘ_nonneg : 0 ≤ Θ)
    (hA_nonneg : ∀ i : ι, 0 ≤ A i)
    (hB_nonneg : ∀ i : ι, 0 ≤ B i)
    (hnoCommon : ∀ i : ι, min (A i) (B i) ≤ Θ) :
    blockProfileProductOverlap A B
      ≤ Θ * ((∑ i : ι, A i) + ∑ i : ι, B i) := by
  classical
  unfold blockProfileProductOverlap
  have hpoint :
      ∀ i : ι, A i * B i ≤ Θ * (A i + B i) := by
    intro i
    by_cases hAΘ : A i ≤ Θ
    · calc
        A i * B i ≤ Θ * B i :=
          mul_le_mul_of_nonneg_right hAΘ (hB_nonneg i)
        _ ≤ Θ * (A i + B i) := by
          exact mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (hA_nonneg i)) hΘ_nonneg
    · have hBΘ : B i ≤ Θ := by
        by_contra hB_not
        have hA_gt : Θ < A i := lt_of_not_ge hAΘ
        have hB_gt : Θ < B i := lt_of_not_ge hB_not
        have hmin_gt : Θ < min (A i) (B i) := lt_min hA_gt hB_gt
        exact not_lt_of_ge (hnoCommon i) hmin_gt
      calc
        A i * B i ≤ A i * Θ :=
          mul_le_mul_of_nonneg_left hBΘ (hA_nonneg i)
        _ = Θ * A i := by ring
        _ ≤ Θ * (A i + B i) := by
          exact mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (hB_nonneg i)) hΘ_nonneg
  calc
    (∑ i : ι, A i * B i)
        ≤ ∑ i : ι, Θ * (A i + B i) := by
          exact Finset.sum_le_sum fun i _hi => hpoint i
    _ = Θ * ((∑ i : ι, A i) + ∑ i : ι, B i) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]

/--
For nonnegative profiles with `∑ᵢ A_i ≤ L`, `∑ᵢ B_i ≤ L` and `min(A_i, B_i) ≤ Θ` for all `i`,
the product overlap is at most `2 L Θ`.
-/
theorem blockProfileProductOverlap_le_two_degree_mul_threshold_of_noCommon
    {ι : Type*} [Fintype ι]
    {A B : ι → ℝ} {L : ℕ} {Θ : ℝ}
    (hΘ_nonneg : 0 ≤ Θ)
    (hA_nonneg : ∀ i : ι, 0 ≤ A i)
    (hB_nonneg : ∀ i : ι, 0 ≤ B i)
    (hA_sum : (∑ i : ι, A i) ≤ (L : ℝ))
    (hB_sum : (∑ i : ι, B i) ≤ (L : ℝ))
    (hnoCommon : ∀ i : ι, min (A i) (B i) ≤ Θ) :
    blockProfileProductOverlap A B ≤ 2 * (L : ℝ) * Θ := by
  have hoverlap :=
    blockProfileProductOverlap_le_threshold_mul_sum_of_noCommon
      hΘ_nonneg hA_nonneg hB_nonneg hnoCommon
  have hsum :
      (∑ i : ι, A i) + ∑ i : ι, B i ≤ (L : ℝ) + (L : ℝ) := by
    exact add_le_add hA_sum hB_sum
  calc
    blockProfileProductOverlap A B
        ≤ Θ * ((∑ i : ι, A i) + ∑ i : ι, B i) := hoverlap
    _ ≤ Θ * ((L : ℝ) + (L : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum hΘ_nonneg
    _ = 2 * (L : ℝ) * Θ := by ring

/-- The no-common condition at threshold `Θ`: in every coordinate `i`, the smaller of the
degree-`L` influences of `f` and of `g` is at most `Θ`. -/
def MistPaperBlockNoCommon
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N L : ℕ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) (Θ : ℝ) : Prop :=
  ∀ i : Fin (N + 1),
    min
      (mistPaperLeftBlockInfluence PXY EX N L f i)
      (mistPaperRightBlockInfluence PXY EY N L g i)
    ≤ Θ

/--
For `[0,1]`-valued `f, g` satisfying the no-common condition at threshold `Θ ≥ 0`, the product
overlap of their degree-`L` influence profiles is at most `2 L Θ`.
-/
theorem mistPaperBlockProductOverlap_le_two_degree_mul_threshold_of_noCommon
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N L : ℕ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hfg : PairFunctionsMemIccLeftRight f g)
    {Θ : ℝ} (hΘ_nonneg : 0 ≤ Θ)
    (hnoCommon : MistPaperBlockNoCommon PXY EX EY N L f g Θ) :
    mistPaperBlockProductOverlap PXY EX EY N L f g
      ≤ 2 * (L : ℝ) * Θ := by
  simpa [mistPaperBlockProductOverlap, blockProfileProductOverlap,
    MistPaperBlockNoCommon] using
    blockProfileProductOverlap_le_two_degree_mul_threshold_of_noCommon
      (ι := Fin (N + 1))
      (A := fun i => mistPaperLeftBlockInfluence PXY EX N L f i)
      (B := fun i => mistPaperRightBlockInfluence PXY EY N L g i)
      (L := L) (Θ := Θ)
      hΘ_nonneg
      (mistPaperLeftBlockInfluence_nonneg PXY EX N L f)
      (mistPaperRightBlockInfluence_nonneg PXY EY N L g)
      (sum_mistPaperLeftBlockInfluence_le_degree PXY EX N L f hfg.1)
      (sum_mistPaperRightBlockInfluence_le_degree PXY EY N L g hfg.2)
      hnoCommon

/--
The product-overlap form of the upper bound of Theorem 6.3 for the correlated product spaces
`PXY`, as a proposition: for every `ε > 0` there are `L` and `κ > 0` such that, for every `N` and
all `[0,1]`-valued `f, g` on the first `N + 1` coordinates whose degree-`L` influence profiles
have product overlap at most `κ`, `E[f g] ≤ StabThrMax₂ ρ (E f) (E g) + ε`. It is taken as a
hypothesis; this file does not prove it.
-/
structure MistPaperProductOverlapUpperBound
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (ρ : ℝ) : Prop where
  bound :
    ∀ {ε : ℝ}, 0 < ε →
      ∃ L : ℕ, ∃ κ : ℝ, 0 < κ ∧
        ∀ (N : ℕ)
          (f : NonemptyTensorPowerType X N → ℝ)
          (g : NonemptyTensorPowerType Y N → ℝ),
          PairFunctionsMemIccLeftRight f g →
          mistPaperBlockProductOverlap PXY EX EY N L f g ≤ κ →
          FiniteProbabilityMass.pairAvg (mistPaperPairSource PXY N) f g
            ≤
          stabThrMax₂ ρ
              ((FiniteProbabilityMass.marginalLeft
                (mistPaperPairSource PXY N)).avg f)
              ((FiniteProbabilityMass.marginalRight
                (mistPaperPairSource PXY N)).avg g) + ε

/--
The no-common form of the upper bound of Theorem 6.3, as a proposition: for every `ε > 0` there
are `L` and `Θ > 0` such that, for every `N` and all `[0,1]`-valued `f, g` satisfying the
no-common condition `MistPaperBlockNoCommon` at threshold `Θ`,
`E[f g] ≤ StabThrMax₂ ρ (E f) (E g) + ε`.
-/
structure MistPaperNoCommonUpperBound
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (ρ : ℝ) : Prop where
  bound :
    ∀ {ε : ℝ}, 0 < ε →
      ∃ L : ℕ, ∃ Θ : ℝ, 0 < Θ ∧
        ∀ (N : ℕ)
          (f : NonemptyTensorPowerType X N → ℝ)
          (g : NonemptyTensorPowerType Y N → ℝ),
          PairFunctionsMemIccLeftRight f g →
          MistPaperBlockNoCommon PXY EX EY N L f g Θ →
          FiniteProbabilityMass.pairAvg (mistPaperPairSource PXY N) f g
            ≤
          stabThrMax₂ ρ
              ((FiniteProbabilityMass.marginalLeft
                (mistPaperPairSource PXY N)).avg f)
              ((FiniteProbabilityMass.marginalRight
                (mistPaperPairSource PXY N)).avg g) + ε

/-- The no-common threshold `κ / (2 L)` used to deduce the no-common bound from the
product-overlap bound (`1` when `L = 0`). -/
def productOverlapNoCommonThreshold (L : ℕ) (κ : ℝ) : ℝ :=
  if L = 0 then 1 else κ / (2 * (L : ℝ))

theorem productOverlapNoCommonThreshold_pos
    {L : ℕ} {κ : ℝ} (hκ : 0 < κ) :
    0 < productOverlapNoCommonThreshold L κ := by
  unfold productOverlapNoCommonThreshold
  by_cases hL : L = 0
  · simp [hL]
  · have hL_pos : 0 < (L : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hL
    have hden_pos : 0 < 2 * (L : ℝ) :=
      mul_pos (by norm_num) hL_pos
    simpa [hL] using div_pos hκ hden_pos

theorem two_degree_mul_productOverlapNoCommonThreshold_le
    {L : ℕ} {κ : ℝ} (hκ : 0 < κ) :
    2 * (L : ℝ) * productOverlapNoCommonThreshold L κ ≤ κ := by
  by_cases hL : L = 0
  · simp [productOverlapNoCommonThreshold, hL, le_of_lt hκ]
  · have hL_pos : 0 < (L : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hL
    have hden_pos : 0 < 2 * (L : ℝ) :=
      mul_pos (by norm_num) hL_pos
    have hden_ne : 2 * (L : ℝ) ≠ 0 := ne_of_gt hden_pos
    calc
      2 * (L : ℝ) * productOverlapNoCommonThreshold L κ
          =
        2 * (L : ℝ) * (κ / (2 * (L : ℝ))) := by
          simp [productOverlapNoCommonThreshold, hL]
      _ = κ := by
          field_simp [hden_ne]
      _ ≤ κ := le_rfl

/--
The product-overlap upper bound implies the no-common upper bound at a given `ε > 0`, with
threshold `Θ = productOverlapNoCommonThreshold L κ`.
-/
theorem exists_noCommonUpperBound_of_productOverlapUpperBound
    {PXY : ℕ → FiniteProbabilityMass (X × Y)}
    {EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m}
    {EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m}
    {ρ ε : ℝ}
    (H : MistPaperProductOverlapUpperBound PXY EX EY ρ)
    (hε : 0 < ε) :
    ∃ L : ℕ, ∃ Θ : ℝ, 0 < Θ ∧
      ∀ (N : ℕ)
        (f : NonemptyTensorPowerType X N → ℝ)
        (g : NonemptyTensorPowerType Y N → ℝ),
        PairFunctionsMemIccLeftRight f g →
        MistPaperBlockNoCommon PXY EX EY N L f g Θ →
        FiniteProbabilityMass.pairAvg (mistPaperPairSource PXY N) f g
          ≤
        stabThrMax₂ ρ
            ((FiniteProbabilityMass.marginalLeft
              (mistPaperPairSource PXY N)).avg f)
            ((FiniteProbabilityMass.marginalRight
              (mistPaperPairSource PXY N)).avg g) + ε := by
  rcases H.bound hε with ⟨L, κ, hκ_pos, Hoverlap⟩
  let Θ : ℝ := productOverlapNoCommonThreshold L κ
  refine ⟨L, Θ, productOverlapNoCommonThreshold_pos hκ_pos, ?_⟩
  intro N f g hfg hnoCommon
  have hΘ_nonneg : 0 ≤ Θ :=
    le_of_lt (productOverlapNoCommonThreshold_pos hκ_pos)
  have hoverlap :
      mistPaperBlockProductOverlap PXY EX EY N L f g ≤ κ := by
    calc
      mistPaperBlockProductOverlap PXY EX EY N L f g
          ≤ 2 * (L : ℝ) * Θ :=
            mistPaperBlockProductOverlap_le_two_degree_mul_threshold_of_noCommon
              PXY EX EY N L f g hfg hΘ_nonneg hnoCommon
      _ ≤ κ := by
            simpa [Θ] using two_degree_mul_productOverlapNoCommonThreshold_le
              (L := L) hκ_pos
  exact Hoverlap N f g hfg hoverlap

/--
`MistPaperProductOverlapUpperBound` implies `MistPaperNoCommonUpperBound` for the same correlated
spaces and bases.
-/
theorem noCommonUpperBound_of_productOverlapUpperBound
    {PXY : ℕ → FiniteProbabilityMass (X × Y)}
    {EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m}
    {EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m}
    {ρ : ℝ}
    (H : MistPaperProductOverlapUpperBound PXY EX EY ρ) :
    MistPaperNoCommonUpperBound PXY EX EY ρ where
  bound hε := exists_noCommonUpperBound_of_productOverlapUpperBound H hε

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
