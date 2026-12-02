import PCP.MRLowDegree.Section8.Canonical.FiberDistribution

/-!
# Counting for the common-neighbor sampler of Section 8

This file proves the counting step behind the sampler marginal in Lemma 7.1 of Moshkovitz–Raz
(MR), *Sub-constant error low degree test of almost-linear size*. The paper's sampler sends a
uniformly sampled third hyperplane to a fixed-pair Section 8 fiber. To apply the
polynomial-spotting bound it is enough that every pair fiber has at most the expected number of
preimages; `pointMarginalDomination_of_card_fiber_le_expected` turns that counting statement
into `PointMarginalDomination`, and the remaining definitions assemble the distributional
fiber data of `PCP.MRLowDegree.Section8.Canonical.FiberDistribution` from witnesses and counts.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph
open PCP.MRLowDegree.Section8.DistinctNonedge PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {n : ℕ}

omit [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F] [DecidableEq F]
    [Fintype Fˣ] in
/-- The finite preimage of a target point under a sampler map. -/
def finiteFiberPreimageFinset
    {Ω Point : Type*} [Fintype Ω] (sample : Ω → Point) (point : Point) :
    Finset Ω := by
  classical
  exact (Finset.univ : Finset Ω).filter fun ω => sample ω = point

omit [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F] [DecidableEq F]
    [Fintype Fˣ] in
/--
Pushforward domination from fiber counting. If the sample space has at least `|Point| * N`
elements and each target point has at most `N` preimages, then the pushforward of the uniform
distribution under `sample` is dominated by the uniform distribution on `Point`.

For the MR Section 7/8 common-neighbor sampler, the preimage bound for each Section 8 pair fiber
comes from the finite geometry.
-/
theorem pointMarginalDomination_of_card_fiber_le_expected
    {Ω Point : Type*} [Fintype Ω] [Fintype Point]
    (sample : Ω → Point) (N : ℕ)
    (hcard : Fintype.card Point * N ≤ Fintype.card Ω)
    (hfiber :
      ∀ point : Point, (finiteFiberPreimageFinset sample point).card ≤ N) :
    PointMarginalDomination sample := by
  classical
  intro E
  let preimage : Ω → Prop := fun ω => E (sample ω)
  let target : Point → Prop := E
  have hfiber_subtype :
      ∀ point : Point, Fintype.card {ω : Ω // sample ω = point} ≤ N := by
    intro point
    rw [Fintype.card_subtype]
    exact hfiber point
  have hpre_count :
      Fintype.card {ω : Ω // preimage ω} ≤
        Fintype.card {point : Point // target point} * N := by
    calc
      Fintype.card {ω : Ω // preimage ω} =
          ∑ point : {point : Point // target point},
            Fintype.card {ω : Ω // sample ω = point.1} := by
            rw [card_preimageSubtype_eq_sum_fiber_cards
              (φ := sample) (E := target)]
      _ ≤ ∑ _point : {point : Point // target point}, N := by
            apply Finset.sum_le_sum
            intro point _hpoint
            exact hfiber_subtype point.1
      _ = Fintype.card {point : Point // target point} * N := by
            simp [Finset.sum_const]
  have hpre_count_real :
      (Fintype.card {ω : Ω // preimage ω} : ℝ) ≤
        (Fintype.card {point : Point // target point} : ℝ) * (N : ℝ) := by
    exact_mod_cast hpre_count
  have hden_nonneg : 0 ≤ (Fintype.card Ω : ℝ) := Nat.cast_nonneg _
  calc
    eventProb (fun ω : Ω => E (sample ω))
        = (Fintype.card {ω : Ω // preimage ω} : ℝ) / (Fintype.card Ω : ℝ) := by
          rw [eventProb_eq_card_subtype_div preimage]
    _ ≤ ((Fintype.card {point : Point // target point} : ℝ) * (N : ℝ)) /
        (Fintype.card Ω : ℝ) := by
          exact div_le_div_of_nonneg_right hpre_count_real hden_nonneg
    _ ≤ (Fintype.card {point : Point // target point} : ℝ) /
        (Fintype.card Point : ℝ) := by
          -- Notation: `t := |target|`, `p := |Point|`, and we know
          -- `p * N ≤ |Ω|`.  We bound `(t*N)/|Ω| ≤ t/p`.
          set t : ℝ := (Fintype.card {point : Point // target point} : ℝ) with ht
          set p : ℝ := (Fintype.card Point : ℝ) with hp
          have ht_nonneg : 0 ≤ t := Nat.cast_nonneg _
          have hp_nonneg : 0 ≤ p := Nat.cast_nonneg _
          have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
          have htle : t ≤ p := by
            have hnat : Fintype.card {point : Point // target point} ≤
                Fintype.card Point := by
              simpa using Fintype.card_subtype_le (fun point : Point => target point)
            rw [ht, hp]
            exact_mod_cast hnat
          have hcard_real : (Fintype.card Point : ℝ) * (N : ℝ) ≤
              (Fintype.card Ω : ℝ) := by exact_mod_cast hcard
          by_cases hp0 : p = 0
          · -- `p = 0` forces `t = 0`, so both sides are `0`.
            have ht0 : t = 0 := le_antisymm (hp0 ▸ htle) ht_nonneg
            simp [ht0, hp0]
          · have hp_pos : 0 < p := lt_of_le_of_ne hp_nonneg (Ne.symm hp0)
            by_cases hN : (N : ℝ) = 0
            · -- numerator is `0`, RHS `≥ 0`.
              have hnum_zero : t * (N : ℝ) = 0 := by simp [hN]
              rw [hnum_zero, zero_div]
              exact div_nonneg ht_nonneg hp_nonneg
            · have hN_pos : 0 < (N : ℝ) := lt_of_le_of_ne hN_nonneg (Ne.symm hN)
              have hΩ_pos : 0 < (Fintype.card Ω : ℝ) :=
                lt_of_lt_of_le (mul_pos hp_pos hN_pos) hcard_real
              rw [div_le_div_iff₀ hΩ_pos hp_pos]
              calc t * (N : ℝ) * p = t * (p * (N : ℝ)) := by ring
                _ ≤ t * (Fintype.card Ω : ℝ) :=
                    mul_le_mul_of_nonneg_left hcard_real ht_nonneg
    _ = eventProb E := by
          rw [eventProb_eq_card_subtype_div target]

/--
The counting condition for the Section 8 common-neighbor sampler at a fixed distinct nonedge
`(i, j)`: a number `multiplicity` with `|PairFiber| * multiplicity ≤ |Index|` such that every pair
fiber has at most `multiplicity` preimages under `fiber i j`.
-/
structure PlowDimFixedCoreSection8CommonNeighborPairFiberCounting
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F)
    (fiber :
      PlowDimFixedCoreSection8CommonNeighborToPairFiberMap
        (K := K) (F := F) (n := n) localPolynomial)
    (i j : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j) where
  multiplicity : ℕ
  total_card :
    Fintype.card (PlowDimFixedCoreSection8PairFiber K F (n + 1)) * multiplicity ≤
      Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 1))
  fiber_card_le :
    ∀ pairFiber : PlowDimFixedCoreSection8PairFiber K F (n + 1),
      (finiteFiberPreimageFinset (fiber i j hne hnonedge) pairFiber).card ≤ multiplicity

namespace PlowDimFixedCoreSection8CommonNeighborPairFiberCounting

variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F (n + 1) →
    MvPolynomial (Fin (n + 1)) F}
variable {fiber :
  PlowDimFixedCoreSection8CommonNeighborToPairFiberMap
    (K := K) (F := F) (n := n) localPolynomial}
variable {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
variable {hne : i ≠ j}
variable {hnonedge :
  ¬ plowDimFixedCoreSection8OffDiagonalRelation
    (K := K) (F := F) (k := n + 1) localPolynomial i j}

omit [DecidableEq F] [Fintype Fˣ] in
/--
Bounded pair-fiber preimages imply `PointMarginalDomination` for the sampler of a fixed nonedge,
the marginal condition of
`PlowDimFixedCoreSection8CanonicalCommonNeighborFiberDistribution`.
-/
theorem pointMarginalDomination
    (C :
      PlowDimFixedCoreSection8CommonNeighborPairFiberCounting
        (K := K) (F := F) (n := n) localPolynomial fiber i j hne hnonedge) :
    PointMarginalDomination (fiber i j hne hnonedge) := by
  exact
    pointMarginalDomination_of_card_fiber_le_expected
      (sample := fiber i j hne hnonedge)
      (N := C.multiplicity) C.total_card C.fiber_card_le

end PlowDimFixedCoreSection8CommonNeighborPairFiberCounting

/--
A counting condition for every distinct off-diagonal nonedge; it gives the
`fiber_marginal` field of the Section 8 common-neighbor distribution.
-/
abbrev PlowDimFixedCoreSection8CommonNeighborPairFiberCountingFamily
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F)
    (fiber :
      PlowDimFixedCoreSection8CommonNeighborToPairFiberMap
        (K := K) (F := F) (n := n) localPolynomial) :=
  ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
    (hne : i ≠ j) →
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j) →
      PlowDimFixedCoreSection8CommonNeighborPairFiberCounting
        (K := K) (F := F) (n := n) localPolynomial fiber i j hne hnonedge

omit [DecidableEq F] [Fintype Fˣ] in
/--
A counting family gives `PointMarginalDomination` of the fiber map at every distinct nonedge,
as `PlowDimFixedCoreSection8CanonicalCommonNeighborFiberDistribution` requires.
-/
theorem fiber_marginal_of_pairFiberCountingFamily
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F}
    {fiber :
      PlowDimFixedCoreSection8CommonNeighborToPairFiberMap
        (K := K) (F := F) (n := n) localPolynomial}
    (C :
      PlowDimFixedCoreSection8CommonNeighborPairFiberCountingFamily
        (K := K) (F := F) (n := n) localPolynomial fiber) :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial i j) →
        PointMarginalDomination (fiber i j hne hnonedge) := by
  intro i j hne hnonedge
  exact
    (C i j hne hnonedge).pointMarginalDomination
      (K := K) (F := F) (n := n)

/--
Common-neighbor witnesses and pair-fiber preimage counting give the distributional witness data
of the Section 8 common-neighbor argument.

This is the sampler part of MR Lemma 7.1: the witness family takes graph common neighbors to
pair-fiber successes, and the counting family gives the dominated pair-fiber marginal.
-/
def commonNeighborFiberWitnessDistribution_of_pairFiberCountingFamily
    {B : ManifoldAmbient F (n + 2) → F}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F}
    (W :
      PlowDimFixedCoreSection8CommonNeighborFiberWitnessFamily
        (K := K) (F := F) (n := n) B localPolynomial)
    (C :
      PlowDimFixedCoreSection8CommonNeighborPairFiberCountingFamily
        (K := K) (F := F) (n := n) localPolynomial
        (plowDimFixedCoreSection8CommonNeighborToPairFiberMapOfWitnessFamily
          (K := K) (F := F) (n := n) W)) :
    PlowDimFixedCoreSection8CommonNeighborFiberWitnessDistribution
      (K := K) (F := F) (n := n) B localPolynomial where
  witness := W
  fiber_marginal := by
    intro i j hne hnonedge
    exact
      fiber_marginal_of_pairFiberCountingFamily
        (K := K) (F := F) (n := n) C i j hne hnonedge

/--
Distributional common-neighbor fiber data for the spotting geometry `G`, from the two sampler
inputs of the paper: common-neighbor witnesses and pair-fiber preimage counting.
-/
def canonicalCommonNeighborFiberDistribution_of_witnessPairCounting
    {B : ManifoldAmbient F (n + 2) → F}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F}
    (G :
      SpottingGeometry
        (K := K) (F := F) (n := n) B localPolynomial)
    (W :
      PlowDimFixedCoreSection8CommonNeighborFiberWitnessFamily
        (K := K) (F := F) (n := n) B localPolynomial)
    (C :
      PlowDimFixedCoreSection8CommonNeighborPairFiberCountingFamily
        (K := K) (F := F) (n := n) localPolynomial
        (plowDimFixedCoreSection8CommonNeighborToPairFiberMapOfWitnessFamily
          (K := K) (F := F) (n := n) W)) :
    PlowDimFixedCoreSection8CanonicalCommonNeighborFiberDistribution
      (K := K) (F := F) (n := n) B localPolynomial G :=
  (commonNeighborFiberWitnessDistribution_of_pairFiberCountingFamily
    (K := K) (F := F) (n := n) W C).toCanonicalCommonNeighborFiberDistribution
    (K := K) (F := F) (n := n) (G := G)

end

end
end PCP.MRLowDegree
