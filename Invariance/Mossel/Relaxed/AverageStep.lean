import Invariance.Mossel.Relaxed.CanonicalAveraging

/-!
# One-coordinate averaging step for the relaxed Majority Is Stablest bound

This file defines the averaging of an arbitrary selected coordinate used in the proof of the
relaxed Majority Is Stablest (MIST) bound, Mossel's Proposition 1.15, and proves its one-step
properties: the averaged functions stay `[0,1]`-valued and keep their means, `E[f g]` changes by
at most `√η` when one of the two influences at the coordinate is at most `η`, the averaged
coordinate loses all its influence, and no other influence or low-degree influence increases.
-/

namespace Invariance.Mossel


open Mossel.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m n : ℕ}

/-- The left function `f` with coordinate `i` averaged out under the left marginal of the
`i`-th space; implemented by swapping `i` with the head coordinate `0`. -/
def mistPaperLeftCoordinateAverage
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (i : Fin ((n + 1) + 1))
    (f : NonemptyTensorPowerType X (n + 1) → ℝ) :
    NonemptyTensorPowerType X (n + 1) → ℝ :=
  tensorPrefixPermutedHeadAverage (Equiv.swap 0 i)
    (paperLeftMarginalSeq
      (tensorPrefixPermuteProb (X := X × Y) (Equiv.swap 0 i) PXY) 0)
    f

/-- The right function `g` with coordinate `i` averaged out under the right marginal of the
`i`-th space; implemented by swapping `i` with the head coordinate `0`. -/
def mistPaperRightCoordinateAverage
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (i : Fin ((n + 1) + 1))
    (g : NonemptyTensorPowerType Y (n + 1) → ℝ) :
    NonemptyTensorPowerType Y (n + 1) → ℝ :=
  tensorPrefixPermutedHeadAverage (Equiv.swap 0 i)
    (paperRightMarginalSeq
      (tensorPrefixPermuteProb (X := X × Y) (Equiv.swap 0 i) PXY) 0)
    g

/-- Conditional coordinate averaging keeps a `[0,1]`-valued left function `[0,1]`-valued. -/
theorem mistPaperLeftCoordinateAverage_mem_Icc
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (i : Fin ((n + 1) + 1))
    (f : NonemptyTensorPowerType X (n + 1) → ℝ)
    (hf : ∀ x : NonemptyTensorPowerType X (n + 1), 0 ≤ f x ∧ f x ≤ 1) :
    ∀ x : NonemptyTensorPowerType X (n + 1),
      0 ≤ mistPaperLeftCoordinateAverage PXY i f x ∧
        mistPaperLeftCoordinateAverage PXY i f x ≤ 1 := by
  intro x
  unfold mistPaperLeftCoordinateAverage tensorPrefixPermutedHeadAverage
    tensorPrefixHeadAverage
  exact FiniteProbabilityMass.avg_mem_Icc_of_mem_Icc _ fun x0 =>
    hf _

/-- Conditional coordinate averaging keeps a `[0,1]`-valued right function `[0,1]`-valued. -/
theorem mistPaperRightCoordinateAverage_mem_Icc
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (i : Fin ((n + 1) + 1))
    (g : NonemptyTensorPowerType Y (n + 1) → ℝ)
    (hg : ∀ y : NonemptyTensorPowerType Y (n + 1), 0 ≤ g y ∧ g y ≤ 1) :
    ∀ y : NonemptyTensorPowerType Y (n + 1),
      0 ≤ mistPaperRightCoordinateAverage PXY i g y ∧
        mistPaperRightCoordinateAverage PXY i g y ≤ 1 := by
  intro y
  unfold mistPaperRightCoordinateAverage tensorPrefixPermutedHeadAverage
    tensorPrefixHeadAverage
  exact FiniteProbabilityMass.avg_mem_Icc_of_mem_Icc _ fun y0 =>
    hg _

/-- Head-coordinate averaging preserves the tensor-prefix mean. -/
theorem tensorPrefixMass_avg_tensorPrefixHeadAverage
    (Pseq : ℕ → FiniteProbabilityMass X)
    (f : NonemptyTensorPowerType X (n + 1) → ℝ) :
    (tensorPrefixMass Pseq (n + 1)).avg
        (tensorPrefixHeadAverage (Pseq 0) f)
      =
    (tensorPrefixMass Pseq (n + 1)).avg f := by
  let Ptail : ℕ → FiniteProbabilityMass X := fun t : ℕ => Pseq (t + 1)
  let tailMass := tensorPrefixMass Ptail n
  change
    ((Pseq 0).prod tailMass).avg
        (fun z : X × NonemptyTensorPowerType X n =>
          (Pseq 0).avg fun x0 : X => f (x0, z.2))
      =
    ((Pseq 0).prod tailMass).avg
        (fun z : X × NonemptyTensorPowerType X n => f (z.1, z.2))
  change
    ((Pseq 0).prod tailMass).avg
        (fun z : X × NonemptyTensorPowerType X n =>
          (fun _x : X => fun xtail : NonemptyTensorPowerType X n =>
            (Pseq 0).avg fun x0 : X => f (x0, xtail)) z.1 z.2)
      =
    ((Pseq 0).prod tailMass).avg
        (fun z : X × NonemptyTensorPowerType X n =>
          (fun x0 : X => fun xtail : NonemptyTensorPowerType X n =>
            f (x0, xtail)) z.1 z.2)
  rw [FiniteProbabilityMass.prod_avg (Pseq 0) tailMass
    (fun _x : X => fun xtail : NonemptyTensorPowerType X n =>
      (Pseq 0).avg fun x0 : X => f (x0, xtail))]
  rw [FiniteProbabilityMass.prod_avg (Pseq 0) tailMass
    (fun x0 : X => fun xtail : NonemptyTensorPowerType X n =>
      f (x0, xtail))]
  calc
    (Pseq 0).avg
        (fun _x : X =>
          tailMass.avg
            (fun xtail : NonemptyTensorPowerType X n =>
              (Pseq 0).avg fun x0 : X => f (x0, xtail)))
        =
      tailMass.avg
        (fun xtail : NonemptyTensorPowerType X n =>
          (Pseq 0).avg fun x0 : X => f (x0, xtail)) := by
        rw [Probability.FiniteProbabilityMass.avg_const]
    _ =
      (Pseq 0).avg
        (fun x0 : X =>
          tailMass.avg
            (fun xtail : NonemptyTensorPowerType X n => f (x0, xtail))) := by
        calc
          tailMass.avg
              (fun xtail : NonemptyTensorPowerType X n =>
                (Pseq 0).avg fun x0 : X => f (x0, xtail))
              =
            ((Pseq 0).prod tailMass).avg
              (fun z : X × NonemptyTensorPowerType X n => f (z.1, z.2)) := by
              exact
                (FiniteProbabilityMass.prod_avg_swap (Pseq 0) tailMass
                  (fun x0 : X => fun xtail : NonemptyTensorPowerType X n =>
                    f (x0, xtail))).symm
          _ =
            (Pseq 0).avg
              (fun x0 : X =>
                tailMass.avg
                  (fun xtail : NonemptyTensorPowerType X n => f (x0, xtail))) := by
              exact
                FiniteProbabilityMass.prod_avg (Pseq 0) tailMass
                  (fun x0 : X => fun xtail : NonemptyTensorPowerType X n =>
                    f (x0, xtail))

/-- Arbitrary-coordinate conditional averaging preserves the tensor-prefix mean. -/
theorem tensorPrefixMass_avg_tensorPrefixPermutedHeadAverage
    (Pseq : ℕ → FiniteProbabilityMass X)
    (π : Equiv.Perm (Fin ((n + 1) + 1)))
    (f : NonemptyTensorPowerType X (n + 1) → ℝ) :
    (tensorPrefixMass Pseq (n + 1)).avg
        (tensorPrefixPermutedHeadAverage π
          (tensorPrefixPermuteProb (X := X) π Pseq 0) f)
      =
    (tensorPrefixMass Pseq (n + 1)).avg f := by
  let Pseqπ : ℕ → FiniteProbabilityMass X :=
    tensorPrefixPermuteProb (X := X) π Pseq
  let e := tensorPrefixPermEquiv (X := X) (n := n + 1) π
  let fπ : NonemptyTensorPowerType X (n + 1) → ℝ := fun x => f (e x)
  let F : NonemptyTensorPowerType X (n + 1) → ℝ :=
    tensorPrefixHeadAverage (Pseqπ 0) fπ
  have havg :
      (tensorPrefixMass Pseq (n + 1)).avg (fun x => F (e.symm x))
        =
      (tensorPrefixMass Pseqπ (n + 1)).avg F := by
    have hperm :=
      reindex_tensorPrefixMass_perm_avg
        (X := X) (n := n + 1) π Pseq F
    rw [FiniteProbabilityMass.reindexEquiv_avg] at hperm
    simpa [Pseqπ, e] using hperm
  have hraw :
      (tensorPrefixMass Pseq (n + 1)).avg f
        =
      (tensorPrefixMass Pseqπ (n + 1)).avg fπ := by
    have hperm :=
      reindex_tensorPrefixMass_perm_avg
        (X := X) (n := n + 1) π Pseq fπ
    rw [FiniteProbabilityMass.reindexEquiv_avg] at hperm
    simpa [Pseqπ, e, fπ] using hperm
  calc
    (tensorPrefixMass Pseq (n + 1)).avg
        (tensorPrefixPermutedHeadAverage π
          (tensorPrefixPermuteProb (X := X) π Pseq 0) f)
        =
      (tensorPrefixMass Pseq (n + 1)).avg (fun x => F (e.symm x)) := by
        rfl
    _ =
      (tensorPrefixMass Pseqπ (n + 1)).avg F := havg
    _ =
      (tensorPrefixMass Pseqπ (n + 1)).avg fπ := by
        exact tensorPrefixMass_avg_tensorPrefixHeadAverage Pseqπ fπ
    _ =
      (tensorPrefixMass Pseq (n + 1)).avg f := hraw.symm

/-- The left coordinate average preserves the source left mean. -/
theorem mistPaperPairSource_leftAvg_coordinateAverage
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (i : Fin ((n + 1) + 1))
    (f : NonemptyTensorPowerType X (n + 1) → ℝ) :
    (mistPaperPairSource PXY (n + 1)).leftAvg
        (mistPaperLeftCoordinateAverage PXY i f)
      =
    (mistPaperPairSource PXY (n + 1)).leftAvg f := by
  unfold Probability.FiniteProbabilityMass.leftAvg
  rw [← marginalLeft_avg, ← marginalLeft_avg]
  change
    (marginalLeft (pairTensorPrefixMass PXY (n + 1))).avg
        (mistPaperLeftCoordinateAverage PXY i f)
      =
    (marginalLeft (pairTensorPrefixMass PXY (n + 1))).avg f
  rw [pairTensorPrefixMass_marginalLeft_avg_eq_tensorPrefixMass]
  rw [pairTensorPrefixMass_marginalLeft_avg_eq_tensorPrefixMass]
  change
    (tensorPrefixMass (paperLeftMarginalSeq PXY) (n + 1)).avg
        (mistPaperLeftCoordinateAverage PXY i f)
      =
    (tensorPrefixMass (paperLeftMarginalSeq PXY) (n + 1)).avg f
  have hperm0 :
      paperLeftMarginalSeq
          (tensorPrefixPermuteProb (X := X × Y) (Equiv.swap 0 i) PXY) 0
        =
      tensorPrefixPermuteProb (X := X) (Equiv.swap 0 i)
        (paperLeftMarginalSeq PXY) 0 :=
    paperLeftMarginalSeq_tensorPrefixPermuteProb
      (X := X) (Y := Y) (N := n + 1) (Equiv.swap 0 i) PXY 0
  simpa [mistPaperLeftCoordinateAverage, hperm0] using
    tensorPrefixMass_avg_tensorPrefixPermutedHeadAverage
      (X := X) (n := n) (Pseq := paperLeftMarginalSeq PXY)
      (π := Equiv.swap 0 i) f

/-- The right coordinate average preserves the source right mean. -/
theorem mistPaperPairSource_rightAvg_coordinateAverage
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (i : Fin ((n + 1) + 1))
    (g : NonemptyTensorPowerType Y (n + 1) → ℝ) :
    (mistPaperPairSource PXY (n + 1)).rightAvg
        (mistPaperRightCoordinateAverage PXY i g)
      =
    (mistPaperPairSource PXY (n + 1)).rightAvg g := by
  unfold Probability.FiniteProbabilityMass.rightAvg
  rw [← marginalRight_avg, ← marginalRight_avg]
  change
    (marginalRight (pairTensorPrefixMass PXY (n + 1))).avg
        (mistPaperRightCoordinateAverage PXY i g)
      =
    (marginalRight (pairTensorPrefixMass PXY (n + 1))).avg g
  rw [pairTensorPrefixMass_marginalRight_avg_eq_tensorPrefixMass]
  rw [pairTensorPrefixMass_marginalRight_avg_eq_tensorPrefixMass]
  change
    (tensorPrefixMass (paperRightMarginalSeq PXY) (n + 1)).avg
        (mistPaperRightCoordinateAverage PXY i g)
      =
    (tensorPrefixMass (paperRightMarginalSeq PXY) (n + 1)).avg g
  have hperm0 :
      paperRightMarginalSeq
          (tensorPrefixPermuteProb (X := X × Y) (Equiv.swap 0 i) PXY) 0
        =
      tensorPrefixPermuteProb (X := Y) (Equiv.swap 0 i)
        (paperRightMarginalSeq PXY) 0 :=
    paperRightMarginalSeq_tensorPrefixPermuteProb
      (X := X) (Y := Y) (N := n + 1) (Equiv.swap 0 i) PXY 0
  simpa [mistPaperRightCoordinateAverage, hperm0] using
    tensorPrefixMass_avg_tensorPrefixPermutedHeadAverage
      (X := Y) (n := n) (Pseq := paperRightMarginalSeq PXY)
      (π := Equiv.swap 0 i) g

/--
One selected-coordinate step: if `f, g` are `[0,1]`-valued and the smaller of their two
influences at coordinate `i` is at most `η`, then averaging out coordinate `i` in both functions
changes `E[f g]` by at most `√η`.
-/
theorem abs_pairAvg_sub_coordinateAverage_le_sqrt_of_minInfluence
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (i : Fin ((n + 1) + 1))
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
      min
          ((pairLeftSourceModel EX (n + 1) f).influence i)
          ((pairRightSourceModel EY (n + 1) g).influence i)
        ≤ η) :
    |pairAvg (mistPaperPairSource PXY (n + 1)) f g -
      pairAvg (mistPaperPairSource PXY (n + 1))
        (mistPaperLeftCoordinateAverage PXY i f)
        (mistPaperRightCoordinateAverage PXY i g)|
      ≤ Real.sqrt η := by
  have h :=
    abs_pairAvg_mistPaperPairSource_sub_permutedHeadAverage_canonical_le_sqrt
      (PXY := PXY) (π := Equiv.swap 0 i) (EX := EX) (EY := EY)
      f g hfg
      (by
        simpa using hmin)
  simpa [mistPaperLeftCoordinateAverage, mistPaperRightCoordinateAverage] using h

/-- Averaging a selected coordinate kills its left low-degree influence. -/
theorem mistPaperLeftBlockInfluence_coordinateAverage_active_zero
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (i : Fin ((n + 1) + 1))
    (EX : ∀ t : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY t) m)
    (L : ℕ) (f : NonemptyTensorPowerType X (n + 1) → ℝ) :
    mistPaperLeftBlockInfluence PXY EX (n + 1) L
        (mistPaperLeftCoordinateAverage PXY i f) i
      = 0 := by
  have h :=
    mistPaperLeftBlockInfluence_permutedHeadAverage_active_zero
      (PXY := PXY) (π := Equiv.swap 0 i) (EX := EX) L f
  simpa [mistPaperLeftCoordinateAverage] using h

/-- Averaging a selected coordinate kills its right low-degree influence. -/
theorem mistPaperRightBlockInfluence_coordinateAverage_active_zero
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (i : Fin ((n + 1) + 1))
    (EY : ∀ t : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY t) m)
    (L : ℕ) (g : NonemptyTensorPowerType Y (n + 1) → ℝ) :
    mistPaperRightBlockInfluence PXY EY (n + 1) L
        (mistPaperRightCoordinateAverage PXY i g) i
      = 0 := by
  have h :=
    mistPaperRightBlockInfluence_permutedHeadAverage_active_zero
      (PXY := PXY) (π := Equiv.swap 0 i) (EY := EY) L g
  simpa [mistPaperRightCoordinateAverage] using h

/-- Left low-degree influences cannot increase under selected-coordinate averaging. -/
theorem mistPaperLeftBlockInfluence_coordinateAverage_le
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (i : Fin ((n + 1) + 1))
    (EX : ∀ t : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY t) m)
    (L : ℕ) (f : NonemptyTensorPowerType X (n + 1) → ℝ)
    (j : Fin ((n + 1) + 1)) :
    mistPaperLeftBlockInfluence PXY EX (n + 1) L
        (mistPaperLeftCoordinateAverage PXY i f) j
      ≤
    mistPaperLeftBlockInfluence PXY EX (n + 1) L f j := by
  have h :=
    mistPaperLeftBlockInfluence_permutedHeadAverage_le
      (PXY := PXY) (π := Equiv.swap 0 i) (EX := EX) L f j
  simpa [mistPaperLeftCoordinateAverage] using h

/-- Right low-degree influences cannot increase under selected-coordinate averaging. -/
theorem mistPaperRightBlockInfluence_coordinateAverage_le
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (i : Fin ((n + 1) + 1))
    (EY : ∀ t : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY t) m)
    (L : ℕ) (g : NonemptyTensorPowerType Y (n + 1) → ℝ)
    (j : Fin ((n + 1) + 1)) :
    mistPaperRightBlockInfluence PXY EY (n + 1) L
        (mistPaperRightCoordinateAverage PXY i g) j
      ≤
    mistPaperRightBlockInfluence PXY EY (n + 1) L g j := by
  have h :=
    mistPaperRightBlockInfluence_permutedHeadAverage_le
      (PXY := PXY) (π := Equiv.swap 0 i) (EY := EY) L g j
  simpa [mistPaperRightCoordinateAverage] using h

/-- Averaging a selected coordinate kills its left ordinary influence. -/
theorem pairLeftSourceModel_coordinateAverage_influence_active_zero
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (i : Fin ((n + 1) + 1))
    (EX : ∀ t : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY t) m)
    (f : NonemptyTensorPowerType X (n + 1) → ℝ) :
    (pairLeftSourceModel EX (n + 1)
        (mistPaperLeftCoordinateAverage PXY i f)).influence i
      = 0 := by
  have h :=
    pairLeftSourceModel_permutedHeadAverage_influence_active_zero
      (PXY := PXY) (π := Equiv.swap 0 i) (EX := EX) f
  simpa [mistPaperLeftCoordinateAverage] using h

/-- Averaging a selected coordinate kills its right ordinary influence. -/
theorem pairRightSourceModel_coordinateAverage_influence_active_zero
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (i : Fin ((n + 1) + 1))
    (EY : ∀ t : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY t) m)
    (g : NonemptyTensorPowerType Y (n + 1) → ℝ) :
    (pairRightSourceModel EY (n + 1)
        (mistPaperRightCoordinateAverage PXY i g)).influence i
      = 0 := by
  have h :=
    pairRightSourceModel_permutedHeadAverage_influence_active_zero
      (PXY := PXY) (π := Equiv.swap 0 i) (EY := EY) g
  simpa [mistPaperRightCoordinateAverage] using h

/-- Left ordinary influences cannot increase under selected-coordinate averaging. -/
theorem pairLeftSourceModel_coordinateAverage_influence_le
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (i : Fin ((n + 1) + 1))
    (EX : ∀ t : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY t) m)
    (f : NonemptyTensorPowerType X (n + 1) → ℝ)
    (j : Fin ((n + 1) + 1)) :
    (pairLeftSourceModel EX (n + 1)
        (mistPaperLeftCoordinateAverage PXY i f)).influence j
      ≤
    (pairLeftSourceModel EX (n + 1) f).influence j := by
  have h :=
    pairLeftSourceModel_permutedHeadAverage_influence_le
      (PXY := PXY) (π := Equiv.swap 0 i) (EX := EX) f j
  simpa [mistPaperLeftCoordinateAverage] using h

/-- Right ordinary influences cannot increase under selected-coordinate averaging. -/
theorem pairRightSourceModel_coordinateAverage_influence_le
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (i : Fin ((n + 1) + 1))
    (EY : ∀ t : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY t) m)
    (g : NonemptyTensorPowerType Y (n + 1) → ℝ)
    (j : Fin ((n + 1) + 1)) :
    (pairRightSourceModel EY (n + 1)
        (mistPaperRightCoordinateAverage PXY i g)).influence j
      ≤
    (pairRightSourceModel EY (n + 1) g).influence j := by
  have h :=
    pairRightSourceModel_permutedHeadAverage_influence_le
      (PXY := PXY) (π := Equiv.swap 0 i) (EY := EY) g j
  simpa [mistPaperRightCoordinateAverage] using h

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
