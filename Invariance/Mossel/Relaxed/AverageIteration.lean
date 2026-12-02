import Invariance.Mossel.Relaxed.AverageStep
import Invariance.Mossel.Averaging.Iteration

/-!
# Iterated selected-coordinate averaging

This file proves the finite induction in the proof of the two-function relaxed Majority Is
Stablest (MIST) bound (Mossel's Proposition 1.15): averaging out a list of selected coordinates
changes `E[f g]` by at most the sum of the one-coordinate losses, and the averaged functions
keep their range `[0,1]` and their means, have no larger influences or low-degree influences,
and have zero low-degree influence at the averaged coordinates.
-/

namespace Invariance.Mossel


open Mossel.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m n : ℕ}

/-- The left function `f` with the coordinates of `coords` averaged out in turn. -/
def mistPaperLeftCoordinateAverageList
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (coords : List (Fin ((n + 1) + 1)))
    (f : NonemptyTensorPowerType X (n + 1) → ℝ) :
    NonemptyTensorPowerType X (n + 1) → ℝ :=
  coords.foldl (fun h i => mistPaperLeftCoordinateAverage PXY i h) f

/-- The right function `g` with the coordinates of `coords` averaged out in turn. -/
def mistPaperRightCoordinateAverageList
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (coords : List (Fin ((n + 1) + 1)))
    (g : NonemptyTensorPowerType Y (n + 1) → ℝ) :
    NonemptyTensorPowerType Y (n + 1) → ℝ :=
  coords.foldl (fun h i => mistPaperRightCoordinateAverage PXY i h) g

/-- Iterated selected-coordinate averaging keeps a `[0,1]`-valued left function `[0,1]`-valued. -/
theorem mistPaperLeftCoordinateAverageList_mem_Icc
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (coords : List (Fin ((n + 1) + 1)))
    (f : NonemptyTensorPowerType X (n + 1) → ℝ)
    (hf : ∀ x : NonemptyTensorPowerType X (n + 1), 0 ≤ f x ∧ f x ≤ 1) :
    ∀ x : NonemptyTensorPowerType X (n + 1),
      0 ≤ mistPaperLeftCoordinateAverageList PXY coords f x ∧
        mistPaperLeftCoordinateAverageList PXY coords f x ≤ 1 := by
  induction coords generalizing f with
  | nil =>
      simpa [mistPaperLeftCoordinateAverageList] using hf
  | cons i rest ih =>
      have hstep :=
        mistPaperLeftCoordinateAverage_mem_Icc (PXY := PXY) i f hf
      simpa [mistPaperLeftCoordinateAverageList] using
        ih (mistPaperLeftCoordinateAverage PXY i f) hstep

/-- Iterated selected-coordinate averaging keeps a `[0,1]`-valued right function `[0,1]`-valued. -/
theorem mistPaperRightCoordinateAverageList_mem_Icc
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (coords : List (Fin ((n + 1) + 1)))
    (g : NonemptyTensorPowerType Y (n + 1) → ℝ)
    (hg : ∀ y : NonemptyTensorPowerType Y (n + 1), 0 ≤ g y ∧ g y ≤ 1) :
    ∀ y : NonemptyTensorPowerType Y (n + 1),
      0 ≤ mistPaperRightCoordinateAverageList PXY coords g y ∧
        mistPaperRightCoordinateAverageList PXY coords g y ≤ 1 := by
  induction coords generalizing g with
  | nil =>
      simpa [mistPaperRightCoordinateAverageList] using hg
  | cons i rest ih =>
      have hstep :=
        mistPaperRightCoordinateAverage_mem_Icc (PXY := PXY) i g hg
      simpa [mistPaperRightCoordinateAverageList] using
        ih (mistPaperRightCoordinateAverage PXY i g) hstep

/-- Iterated selected-coordinate averaging preserves the left mean. -/
theorem mistPaperPairSource_leftAvg_coordinateAverageList
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (coords : List (Fin ((n + 1) + 1)))
    (f : NonemptyTensorPowerType X (n + 1) → ℝ) :
    (mistPaperPairSource PXY (n + 1)).leftAvg
        (mistPaperLeftCoordinateAverageList PXY coords f)
      =
    (mistPaperPairSource PXY (n + 1)).leftAvg f := by
  induction coords generalizing f with
  | nil =>
      simp [mistPaperLeftCoordinateAverageList]
  | cons i rest ih =>
      calc
        (mistPaperPairSource PXY (n + 1)).leftAvg
            (mistPaperLeftCoordinateAverageList PXY (i :: rest) f)
            =
          (mistPaperPairSource PXY (n + 1)).leftAvg
            (mistPaperLeftCoordinateAverage PXY i f) := by
            simpa [mistPaperLeftCoordinateAverageList] using
              ih (mistPaperLeftCoordinateAverage PXY i f)
        _ =
          (mistPaperPairSource PXY (n + 1)).leftAvg f :=
            mistPaperPairSource_leftAvg_coordinateAverage PXY i f

/-- Iterated selected-coordinate averaging preserves the right mean. -/
theorem mistPaperPairSource_rightAvg_coordinateAverageList
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (coords : List (Fin ((n + 1) + 1)))
    (g : NonemptyTensorPowerType Y (n + 1) → ℝ) :
    (mistPaperPairSource PXY (n + 1)).rightAvg
        (mistPaperRightCoordinateAverageList PXY coords g)
      =
    (mistPaperPairSource PXY (n + 1)).rightAvg g := by
  induction coords generalizing g with
  | nil =>
      simp [mistPaperRightCoordinateAverageList]
  | cons i rest ih =>
      calc
        (mistPaperPairSource PXY (n + 1)).rightAvg
            (mistPaperRightCoordinateAverageList PXY (i :: rest) g)
            =
          (mistPaperPairSource PXY (n + 1)).rightAvg
            (mistPaperRightCoordinateAverage PXY i g) := by
            simpa [mistPaperRightCoordinateAverageList] using
              ih (mistPaperRightCoordinateAverage PXY i g)
        _ =
          (mistPaperPairSource PXY (n + 1)).rightAvg g :=
            mistPaperPairSource_rightAvg_coordinateAverage PXY i g

/-- Left low-degree influences cannot increase under iterated coordinate averaging. -/
theorem mistPaperLeftBlockInfluence_coordinateAverageList_le
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (coords : List (Fin ((n + 1) + 1)))
    (EX : ∀ t : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY t) m)
    (L : ℕ) (f : NonemptyTensorPowerType X (n + 1) → ℝ)
    (j : Fin ((n + 1) + 1)) :
    mistPaperLeftBlockInfluence PXY EX (n + 1) L
        (mistPaperLeftCoordinateAverageList PXY coords f) j
      ≤
    mistPaperLeftBlockInfluence PXY EX (n + 1) L f j := by
  induction coords generalizing f with
  | nil =>
      simp [mistPaperLeftCoordinateAverageList]
  | cons i rest ih =>
      exact
        (ih (mistPaperLeftCoordinateAverage PXY i f)).trans
          (mistPaperLeftBlockInfluence_coordinateAverage_le
            PXY i EX L f j)

/-- Right low-degree influences cannot increase under iterated coordinate averaging. -/
theorem mistPaperRightBlockInfluence_coordinateAverageList_le
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (coords : List (Fin ((n + 1) + 1)))
    (EY : ∀ t : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY t) m)
    (L : ℕ) (g : NonemptyTensorPowerType Y (n + 1) → ℝ)
    (j : Fin ((n + 1) + 1)) :
    mistPaperRightBlockInfluence PXY EY (n + 1) L
        (mistPaperRightCoordinateAverageList PXY coords g) j
      ≤
    mistPaperRightBlockInfluence PXY EY (n + 1) L g j := by
  induction coords generalizing g with
  | nil =>
      simp [mistPaperRightCoordinateAverageList]
  | cons i rest ih =>
      exact
        (ih (mistPaperRightCoordinateAverage PXY i g)).trans
          (mistPaperRightBlockInfluence_coordinateAverage_le
            PXY i EY L g j)

/-- Left ordinary influences cannot increase under iterated coordinate averaging. -/
theorem pairLeftSourceModel_coordinateAverageList_influence_le
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (coords : List (Fin ((n + 1) + 1)))
    (EX : ∀ t : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY t) m)
    (f : NonemptyTensorPowerType X (n + 1) → ℝ)
    (j : Fin ((n + 1) + 1)) :
    (pairLeftSourceModel EX (n + 1)
        (mistPaperLeftCoordinateAverageList PXY coords f)).influence j
      ≤
    (pairLeftSourceModel EX (n + 1) f).influence j := by
  induction coords generalizing f with
  | nil =>
      simp [mistPaperLeftCoordinateAverageList]
  | cons i rest ih =>
      exact
        (ih (mistPaperLeftCoordinateAverage PXY i f)).trans
          (pairLeftSourceModel_coordinateAverage_influence_le
            PXY i EX f j)

/-- Right ordinary influences cannot increase under iterated coordinate averaging. -/
theorem pairRightSourceModel_coordinateAverageList_influence_le
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (coords : List (Fin ((n + 1) + 1)))
    (EY : ∀ t : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY t) m)
    (g : NonemptyTensorPowerType Y (n + 1) → ℝ)
    (j : Fin ((n + 1) + 1)) :
    (pairRightSourceModel EY (n + 1)
        (mistPaperRightCoordinateAverageList PXY coords g)).influence j
      ≤
    (pairRightSourceModel EY (n + 1) g).influence j := by
  induction coords generalizing g with
  | nil =>
      simp [mistPaperRightCoordinateAverageList]
  | cons i rest ih =>
      exact
        (ih (mistPaperRightCoordinateAverage PXY i g)).trans
          (pairRightSourceModel_coordinateAverage_influence_le
            PXY i EY g j)

/-- If a coordinate is averaged on the left, its final low-degree influence is zero. -/
theorem mistPaperLeftBlockInfluence_coordinateAverageList_zero_of_mem
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (coords : List (Fin ((n + 1) + 1)))
    (EX : ∀ t : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY t) m)
    (L : ℕ) (f : NonemptyTensorPowerType X (n + 1) → ℝ)
    {j : Fin ((n + 1) + 1)} (hj : j ∈ coords) :
    mistPaperLeftBlockInfluence PXY EX (n + 1) L
        (mistPaperLeftCoordinateAverageList PXY coords f) j
      = 0 := by
  induction coords generalizing f with
  | nil =>
      simp at hj
  | cons i rest ih =>
      let f₁ := mistPaperLeftCoordinateAverage PXY i f
      rcases List.mem_cons.mp hj with hji | hjrest
      · have hle :
            mistPaperLeftBlockInfluence PXY EX (n + 1) L
                (mistPaperLeftCoordinateAverageList PXY rest f₁) j
              ≤ 0 := by
          have hmono :=
            mistPaperLeftBlockInfluence_coordinateAverageList_le
              PXY rest EX L f₁ j
          have hzero :
              mistPaperLeftBlockInfluence PXY EX (n + 1) L f₁ j = 0 := by
            rw [hji]
            exact
              mistPaperLeftBlockInfluence_coordinateAverage_active_zero
                PXY i EX L f
          rw [hzero] at hmono
          exact hmono
        have hnonneg :
            0 ≤
              mistPaperLeftBlockInfluence PXY EX (n + 1) L
                (mistPaperLeftCoordinateAverageList PXY rest f₁) j :=
          mistPaperLeftBlockInfluence_nonneg PXY EX (n + 1) L
            (mistPaperLeftCoordinateAverageList PXY rest f₁) j
        have hfinal :
            mistPaperLeftBlockInfluence PXY EX (n + 1) L
                (mistPaperLeftCoordinateAverageList PXY rest f₁) j
              = 0 :=
          le_antisymm hle hnonneg
        change
          mistPaperLeftBlockInfluence PXY EX (n + 1) L
              (mistPaperLeftCoordinateAverageList PXY rest f₁) j
            = 0
        exact hfinal
      · have htail := ih f₁ hjrest
        change
          mistPaperLeftBlockInfluence PXY EX (n + 1) L
              (mistPaperLeftCoordinateAverageList PXY rest f₁) j
            = 0
        exact htail

/-- If a coordinate is averaged on the right, its final low-degree influence is zero. -/
theorem mistPaperRightBlockInfluence_coordinateAverageList_zero_of_mem
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (coords : List (Fin ((n + 1) + 1)))
    (EY : ∀ t : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY t) m)
    (L : ℕ) (g : NonemptyTensorPowerType Y (n + 1) → ℝ)
    {j : Fin ((n + 1) + 1)} (hj : j ∈ coords) :
    mistPaperRightBlockInfluence PXY EY (n + 1) L
        (mistPaperRightCoordinateAverageList PXY coords g) j
      = 0 := by
  induction coords generalizing g with
  | nil =>
      simp at hj
  | cons i rest ih =>
      let g₁ := mistPaperRightCoordinateAverage PXY i g
      rcases List.mem_cons.mp hj with hji | hjrest
      · have hle :
            mistPaperRightBlockInfluence PXY EY (n + 1) L
                (mistPaperRightCoordinateAverageList PXY rest g₁) j
              ≤ 0 := by
          have hmono :=
            mistPaperRightBlockInfluence_coordinateAverageList_le
              PXY rest EY L g₁ j
          have hzero :
              mistPaperRightBlockInfluence PXY EY (n + 1) L g₁ j = 0 := by
            rw [hji]
            exact
              mistPaperRightBlockInfluence_coordinateAverage_active_zero
                PXY i EY L g
          rw [hzero] at hmono
          exact hmono
        have hnonneg :
            0 ≤
              mistPaperRightBlockInfluence PXY EY (n + 1) L
                (mistPaperRightCoordinateAverageList PXY rest g₁) j :=
          mistPaperRightBlockInfluence_nonneg PXY EY (n + 1) L
            (mistPaperRightCoordinateAverageList PXY rest g₁) j
        have hfinal :
            mistPaperRightBlockInfluence PXY EY (n + 1) L
                (mistPaperRightCoordinateAverageList PXY rest g₁) j
              = 0 :=
          le_antisymm hle hnonneg
        change
          mistPaperRightBlockInfluence PXY EY (n + 1) L
              (mistPaperRightCoordinateAverageList PXY rest g₁) j
            = 0
        exact hfinal
      · have htail := ih g₁ hjrest
        change
          mistPaperRightBlockInfluence PXY EY (n + 1) L
              (mistPaperRightCoordinateAverageList PXY rest g₁) j
            = 0
        exact htail

/--
If both low-degree influences are at most `Θ ≥ 0` at every coordinate outside `coords`, then
after averaging out `coords` they are at most `Θ` at every coordinate.
-/
theorem mistPaperCoordinateAverageList_allLow_of_outside
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (coords : List (Fin ((n + 1) + 1)))
    (EX : ∀ t : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY t) m)
    (EY : ∀ t : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY t) m)
    (L : ℕ)
    (f : NonemptyTensorPowerType X (n + 1) → ℝ)
    (g : NonemptyTensorPowerType Y (n + 1) → ℝ)
    {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (hout :
      ∀ j : Fin ((n + 1) + 1), j ∉ coords →
        max
            (mistPaperLeftBlockInfluence PXY EX (n + 1) L f j)
            (mistPaperRightBlockInfluence PXY EY (n + 1) L g j)
          ≤ Θ) :
    ∀ j : Fin ((n + 1) + 1),
      max
          (mistPaperLeftBlockInfluence PXY EX (n + 1) L
            (mistPaperLeftCoordinateAverageList PXY coords f) j)
          (mistPaperRightBlockInfluence PXY EY (n + 1) L
            (mistPaperRightCoordinateAverageList PXY coords g) j)
        ≤ Θ := by
  intro j
  by_cases hj : j ∈ coords
  · have hleft :=
      mistPaperLeftBlockInfluence_coordinateAverageList_zero_of_mem
        PXY coords EX L f hj
    have hright :=
      mistPaperRightBlockInfluence_coordinateAverageList_zero_of_mem
        PXY coords EY L g hj
    simp [hleft, hright, hΘ]
  · have hleft :
        mistPaperLeftBlockInfluence PXY EX (n + 1) L
            (mistPaperLeftCoordinateAverageList PXY coords f) j
          ≤
        mistPaperLeftBlockInfluence PXY EX (n + 1) L f j :=
      mistPaperLeftBlockInfluence_coordinateAverageList_le PXY coords EX L f j
    have hright :
        mistPaperRightBlockInfluence PXY EY (n + 1) L
            (mistPaperRightCoordinateAverageList PXY coords g) j
          ≤
        mistPaperRightBlockInfluence PXY EY (n + 1) L g j :=
      mistPaperRightBlockInfluence_coordinateAverageList_le PXY coords EY L g j
    exact (max_le_max hleft hright).trans (hout j hj)

/--
Iterated selected-coordinate averaging: if `f, g` are `[0,1]`-valued and at each selected
coordinate the smaller of their two influences is at most `η`, then averaging out `coords`
changes `E[f g]` by at most `|coords| * √η`.
-/
theorem abs_pairAvg_sub_coordinateAverageList_le_length_mul_sqrt
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (coords : List (Fin ((n + 1) + 1)))
    (EX : ∀ t : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY t) m)
    (EY : ∀ t : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY t) m)
    (f : NonemptyTensorPowerType X (n + 1) → ℝ)
    (g : NonemptyTensorPowerType Y (n + 1) → ℝ)
    (hfg : PairFunctionsMemIccLeftRight f g)
    {η : ℝ}
    (hmin :
      ∀ i ∈ coords,
        min
            ((pairLeftSourceModel EX (n + 1) f).influence i)
            ((pairRightSourceModel EY (n + 1) g).influence i)
          ≤ η) :
    |pairAvg (mistPaperPairSource PXY (n + 1)) f g -
      pairAvg (mistPaperPairSource PXY (n + 1))
        (mistPaperLeftCoordinateAverageList PXY coords f)
        (mistPaperRightCoordinateAverageList PXY coords g)|
      ≤ (coords.length : ℝ) * Real.sqrt η := by
  induction coords generalizing f g with
  | nil =>
      simp [mistPaperLeftCoordinateAverageList, mistPaperRightCoordinateAverageList]
  | cons i rest ih =>
      let f₁ := mistPaperLeftCoordinateAverage PXY i f
      let g₁ := mistPaperRightCoordinateAverage PXY i g
      have hfg₁ : PairFunctionsMemIccLeftRight f₁ g₁ := by
        constructor
        · exact mistPaperLeftCoordinateAverage_mem_Icc PXY i f hfg.1
        · exact mistPaperRightCoordinateAverage_mem_Icc PXY i g hfg.2
      have hstep :
          |pairAvg (mistPaperPairSource PXY (n + 1)) f g -
            pairAvg (mistPaperPairSource PXY (n + 1)) f₁ g₁|
            ≤ Real.sqrt η := by
        exact
          abs_pairAvg_sub_coordinateAverage_le_sqrt_of_minInfluence
            PXY i EX EY f g hfg
            (hmin i (by simp))
      have hmin_rest :
          ∀ j ∈ rest,
            min
                ((pairLeftSourceModel EX (n + 1) f₁).influence j)
                ((pairRightSourceModel EY (n + 1) g₁).influence j)
              ≤ η := by
        intro j hj
        have hleft :
            (pairLeftSourceModel EX (n + 1) f₁).influence j
              ≤
            (pairLeftSourceModel EX (n + 1) f).influence j := by
          exact pairLeftSourceModel_coordinateAverage_influence_le PXY i EX f j
        have hright :
            (pairRightSourceModel EY (n + 1) g₁).influence j
              ≤
            (pairRightSourceModel EY (n + 1) g).influence j := by
          exact pairRightSourceModel_coordinateAverage_influence_le PXY i EY g j
        exact (min_le_min hleft hright).trans (hmin j (by simp [hj]))
      have htail :=
        ih f₁ g₁ hfg₁ hmin_rest
      have htri :
          |pairAvg (mistPaperPairSource PXY (n + 1)) f g -
            pairAvg (mistPaperPairSource PXY (n + 1))
              (mistPaperLeftCoordinateAverageList PXY rest f₁)
              (mistPaperRightCoordinateAverageList PXY rest g₁)|
            ≤
          |pairAvg (mistPaperPairSource PXY (n + 1)) f g -
            pairAvg (mistPaperPairSource PXY (n + 1)) f₁ g₁| +
          |pairAvg (mistPaperPairSource PXY (n + 1)) f₁ g₁ -
            pairAvg (mistPaperPairSource PXY (n + 1))
              (mistPaperLeftCoordinateAverageList PXY rest f₁)
              (mistPaperRightCoordinateAverageList PXY rest g₁)| := by
        have hsplit :
            pairAvg (mistPaperPairSource PXY (n + 1)) f g -
              pairAvg (mistPaperPairSource PXY (n + 1))
                (mistPaperLeftCoordinateAverageList PXY rest f₁)
                (mistPaperRightCoordinateAverageList PXY rest g₁)
              =
            (pairAvg (mistPaperPairSource PXY (n + 1)) f g -
              pairAvg (mistPaperPairSource PXY (n + 1)) f₁ g₁) +
            (pairAvg (mistPaperPairSource PXY (n + 1)) f₁ g₁ -
              pairAvg (mistPaperPairSource PXY (n + 1))
                (mistPaperLeftCoordinateAverageList PXY rest f₁)
                (mistPaperRightCoordinateAverageList PXY rest g₁)) := by
          ring
        rw [hsplit]
        exact abs_add_le _ _
      have hsum :
          |pairAvg (mistPaperPairSource PXY (n + 1)) f g -
            pairAvg (mistPaperPairSource PXY (n + 1))
              (mistPaperLeftCoordinateAverageList PXY rest f₁)
              (mistPaperRightCoordinateAverageList PXY rest g₁)|
            ≤ Real.sqrt η + (rest.length : ℝ) * Real.sqrt η := by
        exact htri.trans (add_le_add hstep htail)
      have hlen :
          Real.sqrt η + (rest.length : ℝ) * Real.sqrt η
            =
          ((i :: rest).length : ℝ) * Real.sqrt η := by
        simp [Nat.cast_add]
        ring
      simpa [mistPaperLeftCoordinateAverageList,
        mistPaperRightCoordinateAverageList, f₁, g₁, hlen] using hsum

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
