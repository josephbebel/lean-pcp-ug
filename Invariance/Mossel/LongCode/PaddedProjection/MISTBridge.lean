import Invariance.Mossel.LongCode.Projection.FoldedMIST
import Invariance.Mossel.LongCode.ProjectionBlock.MIST
import Invariance.Mossel.Tensorization.Pi
import Invariance.Mossel.Tensorization.TwoFactor
import Invariance.Mossel.LongCode.Projection.FiberReindex

/-!
# Padding and fiber regrouping for the projection test

Finite facts, independent of any choice of orthonormal bases, used to apply Mossel's
Majority-Is-Stablest (MIST) theorem (Theorem 6.3 of "Gaussian bounds for noise correlation of
functions") to a long-code projection test `π : Fin RL → Fin RR`:

* independent finite padding variables do not change expectations of functions that ignore them;
* padded projection blocks inherit an atom lower bound and the size-`D` maximal-correlation bound
  of the unpadded block, so MIST applies to them
  (`CompleteFiniteOrthonormalEnsemble.projectionBlockSquarePad_mist_uniformBound_uniformPrefix`);
* the projection kernel factors over the fibers `π⁻¹(j)`, so the projection joint law, its pair
  expectations and its marginals are unchanged when the left query is regrouped by fibers;
* when every fiber has size at most `D`, the regrouped law is a product of copies of one fixed
  common padded block space, and the projection inner product is a pair average over that
  product (`longCodeProjectionInnerLR_eq_projectionFiberCommonPaddedProductPairAvg`);
* in `ProjectionBlockInfluence`: if no coordinate `i` has both influences at `i` and `π i` large,
  then no fiber block has both block influences large, given a block-to-individual influence
  comparison.

`Invariance.Mossel.MIST.ProductOverlap` gives the product-overlap form of the finite block MIST
statement, `Invariance.Mossel.LongCode.PaddedProjection.ProductOverlap` builds the common-padded
product source and its block influences, and
`Invariance.Mossel.LongCode.PaddedProjection.NoCommonEndpoint` combines them, assuming
`CommonPaddedBlockInfluenceComparison`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability
open UniqueGames

noncomputable section

namespace FiniteProbabilityMass

variable {Ω Ξ X Y : Type*}
variable [Fintype Ω] [Fintype Ξ] [Fintype X] [Fintype Y]

/-- Uniform finite probability mass on a nonempty finite type. -/
def uniformMass (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    FiniteProbabilityMass Ω where
  weight _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card Ω ≠ 0)
    simp [Finset.sum_const, nsmul_eq_mul, hcard]

@[simp]
theorem uniformMass_weight (ω : Ω) [Nonempty Ω] :
    (uniformMass Ω).weight ω = (Fintype.card Ω : ℝ)⁻¹ := rfl

/-- Every atom of the uniform finite mass is positive. -/
theorem uniformMass_weight_pos [Nonempty Ω] (ω : Ω) :
    0 < (uniformMass Ω).weight ω := by
  have hcard : (0 : ℝ) < Fintype.card Ω := by
    exact_mod_cast Fintype.card_pos
  simp [uniformMass, inv_pos.mpr hcard]

/-- Every atom of the uniform finite mass is nonzero. -/
theorem uniformMass_weight_ne_zero [Nonempty Ω] (ω : Ω) :
    (uniformMass Ω).weight ω ≠ 0 :=
  ne_of_gt (uniformMass_weight_pos (Ω := Ω) ω)

/-- Independent pair law built from two finite endpoint masses. -/
def independentPairMass
    (PX : FiniteProbabilityMass X) (PY : FiniteProbabilityMass Y) :
    FiniteProbabilityMass (X × Y) :=
  PX.prod PY

@[simp]
theorem independentPairMass_weight
    (PX : FiniteProbabilityMass X) (PY : FiniteProbabilityMass Y)
    (x : X) (y : Y) :
    (independentPairMass PX PY).weight (x, y) = PX.weight x * PY.weight y := rfl

theorem marginalLeft_independentPairMass_weight
    (PX : FiniteProbabilityMass X) (PY : FiniteProbabilityMass Y) (x : X) :
    (marginalLeft (independentPairMass PX PY)).weight x = PX.weight x := by
  classical
  unfold independentPairMass marginalLeft
  calc
    (∑ y : Y, PX.weight x * PY.weight y)
        = PX.weight x * ∑ y : Y, PY.weight y := by
          rw [Finset.mul_sum]
    _ = PX.weight x := by
          rw [PY.total]
          ring

theorem marginalRight_independentPairMass_weight
    (PX : FiniteProbabilityMass X) (PY : FiniteProbabilityMass Y) (y : Y) :
    (marginalRight (independentPairMass PX PY)).weight y = PY.weight y := by
  classical
  unfold independentPairMass marginalRight
  calc
    (∑ x : X, PX.weight x * PY.weight y)
        = (∑ x : X, PX.weight x) * PY.weight y := by
          rw [Finset.sum_mul]
    _ = PY.weight y := by
          rw [PX.total]
          ring

/-- The product of endpoint masses is pairwise independent. -/
theorem pairwiseIndependent_independentPairMass
    (PX : FiniteProbabilityMass X) (PY : FiniteProbabilityMass Y) :
    pairwiseIndependent (independentPairMass PX PY) := by
  intro x y
  rw [independentPairMass_weight]
  rw [marginalLeft_independentPairMass_weight,
    marginalRight_independentPairMass_weight]

/-- Independent finite padding has zero maximal correlation in the weighted-pair API. -/
theorem independentPairMass_pairMaximalCorrelationAtMost_zero
    (PX : FiniteProbabilityMass X) (PY : FiniteProbabilityMass Y) :
    (independentPairMass PX PY).PairMaximalCorrelationAtMost 0 := by
  exact pairMaximalCorrelationAtMost_zero_of_pairwiseIndependent
    (pairwiseIndependent_independentPairMass PX PY)

/-- Independent pair laws have full left support when the left endpoint does. -/
theorem leftFullSupport_independentPairMass
    (PX : FiniteProbabilityMass X) (PY : FiniteProbabilityMass Y)
    (hPX : ∀ x : X, PX.weight x ≠ 0) :
    LeftFullSupport (independentPairMass PX PY) := by
  intro x
  rw [marginalLeft_independentPairMass_weight]
  exact hPX x

/--
Left endpoint type for a padded projection block: the `m` true left coordinates, `D - m` left
padding coordinates, and one ignored copy of the right answer coordinate.
-/
abbrev ProjectionPaddedBlockLeft (q m D : ℕ) [NeZero q] :=
  LongCodePoint q m × (LongCodePoint q (D - m) × LongCodeValue q)

/--
Right endpoint type for a padded projection block: the true right answer coordinate, together with
`D` ignored left-coordinate padding variables.
-/
abbrev ProjectionPaddedBlockRight (q D : ℕ) [NeZero q] :=
  LongCodeValue q × LongCodePoint q D

/-- The independent padding pair for a size-`m` block inside a `D`-bounded fiber. -/
def projectionBlockPaddingMass (q m D : ℕ) [NeZero q] :
    FiniteProbabilityMass
      ((LongCodePoint q (D - m) × LongCodeValue q) × LongCodePoint q D) :=
  independentPairMass
    (uniformMass (LongCodePoint q (D - m) × LongCodeValue q))
    (uniformMass (LongCodePoint q D))

/-- Exact atom mass of the independent padding pair. -/
def projectionBlockPaddingAtomLower (q m D : ℕ) [NeZero q] : ℝ :=
  (Fintype.card (LongCodePoint q (D - m) × LongCodeValue q) : ℝ)⁻¹ *
    (Fintype.card (LongCodePoint q D) : ℝ)⁻¹

theorem projectionBlockPaddingAtomLower_pos (q m D : ℕ) [NeZero q] :
    0 < projectionBlockPaddingAtomLower q m D := by
  unfold projectionBlockPaddingAtomLower
  have hleft :
      (0 : ℝ) <
        Fintype.card (LongCodePoint q (D - m) × LongCodeValue q) := by
    exact_mod_cast Fintype.card_pos
  have hright : (0 : ℝ) < Fintype.card (LongCodePoint q D) := by
    exact_mod_cast Fintype.card_pos
  exact mul_pos (inv_pos.mpr hleft) (inv_pos.mpr hright)

/-- The independent padding law has the displayed atom lower bound. -/
theorem projectionBlockPaddingMass_atomMassAtLeast
    (q m D : ℕ) [NeZero q] :
    atomMassAtLeast
      (projectionBlockPaddingMass q m D)
      (projectionBlockPaddingAtomLower q m D) := by
  intro z
  rcases z with ⟨zL, zR⟩
  rfl

/-- Product atom lower bound for tensoring finite correlated pair laws. -/
theorem pairTensorMass_nonzeroAtomMassAtLeast_mul
    {X₁ Y₁ X₂ Y₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
    {p : FiniteProbabilityMass (X₁ × Y₁)}
    {r : FiniteProbabilityMass (X₂ × Y₂)}
    {α β : ℝ}
    (hβ_nonneg : 0 ≤ β)
    (hp : nonzeroAtomMassAtLeast p α)
    (hr : nonzeroAtomMassAtLeast r β) :
    nonzeroAtomMassAtLeast (pairTensorMass p r) (α * β) := by
  intro z hz
  rcases z with ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
  rw [pairTensorMass_weight] at hz ⊢
  have hpnz : p.weight (x₁, y₁) ≠ 0 := left_ne_zero_of_mul hz
  have hrnz : r.weight (x₂, y₂) ≠ 0 := right_ne_zero_of_mul hz
  exact mul_le_mul (hp (x₁, y₁) hpnz) (hr (x₂, y₂) hrnz)
    hβ_nonneg (p.nonneg (x₁, y₁))

/--
Tensoring with an independent pair law and then ignoring the second pair
preserves arbitrary expectations on the first pair.
-/
theorem pairTensorMass_avg_fst_pair
    {X₁ Y₁ X₂ Y₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
    (p : FiniteProbabilityMass (X₁ × Y₁))
    (r : FiniteProbabilityMass (X₂ × Y₂))
    (H : X₁ × Y₁ → ℝ) :
    (pairTensorMass p r).avg
        (fun z : (X₁ × X₂) × (Y₁ × Y₂) => H (z.1.1, z.2.1))
      =
    p.avg H := by
  rw [pairTensorMass_avg]
  calc
    (p.prod r).avg
        (fun z : (X₁ × Y₁) × (X₂ × Y₂) => H z.1)
        =
      p.avg (fun xy : X₁ × Y₁ => r.avg (fun _ : X₂ × Y₂ => H xy)) := by
        exact Probability.FiniteProbabilityMass.prod_avg p r
          (fun xy : X₁ × Y₁ => fun _ : X₂ × Y₂ => H xy)
    _ = p.avg H := by
        refine congrArg p.avg ?_
        funext xy
        rw [Probability.FiniteProbabilityMass.avg_const]

/--
Atom parameter for a padded projection block: the product of the unpadded block's atom bound and the
padding atom mass, capped at `1/2` so that it lies in the range of atom parameters allowed by the
MIST theorem.
-/
def projectionBlockSquarePadMistAtomLower
    (q m D : ℕ) [NeZero q] (ρ : ℝ) : ℝ :=
  min
    (projectionBlockMistAtomLower q D ρ *
      projectionBlockPaddingAtomLower q m D)
    (1 / 2)

/-- The padded projection-block atom parameter is positive for `ρ < 1`. -/
theorem projectionBlockSquarePadMistAtomLower_pos
    {q m D : ℕ} [NeZero q] {ρ : ℝ} (hρ1 : ρ < 1) :
    0 < projectionBlockSquarePadMistAtomLower q m D ρ := by
  unfold projectionBlockSquarePadMistAtomLower
  exact lt_min
    (mul_pos
      (projectionBlockMistAtomLower_pos (q := q) (m := D) hρ1)
      (projectionBlockPaddingAtomLower_pos q m D))
    (by norm_num)

/-- The padded projection-block atom parameter lies in the MIST paper range. -/
theorem projectionBlockSquarePadMistAtomLower_le_half
    (q m D : ℕ) [NeZero q] (ρ : ℝ) :
    projectionBlockSquarePadMistAtomLower q m D ρ ≤ 1 / 2 := by
  unfold projectionBlockSquarePadMistAtomLower
  exact min_le_right _ _

/--
Square-padded projection block law.  It is the product of the true rectangular
projection block `(X,Y)` and independent padding variables, reindexed as a
pair between padded left and padded right endpoints.
-/
def projectionBlockSquarePadJointMass
    (q m D : ℕ) [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    FiniteProbabilityMass
      (ProjectionPaddedBlockLeft q m D × ProjectionPaddedBlockRight q D) :=
  pairTensorMass
    (projectionBlockJointMass q m ρ hρ)
    (projectionBlockPaddingMass q m D)

/-- The left projection from a padded block to its true rectangular coordinates. -/
def projectionPaddedBlockLeftCore
    {q m D : ℕ} [NeZero q] :
    ProjectionPaddedBlockLeft q m D → LongCodePoint q m :=
  fun x => x.1

/-- The right projection from a padded block to its true answer coordinate. -/
def projectionPaddedBlockRightCore
    {q D : ℕ} [NeZero q] :
    ProjectionPaddedBlockRight q D → LongCodeValue q :=
  fun y => y.1

/-- Projection blocks have full left support when the noise parameter is below one. -/
theorem projectionBlockJointMass_leftFullSupport_of_lt_one
    {q m D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hmD : m ≤ D) :
    LeftFullSupport
      (projectionBlockJointMass q m ρ ⟨hρ0, le_of_lt hρ1⟩) := by
  classical
  let p : FiniteProbabilityMass (LongCodePoint q m × LongCodeValue q) :=
    projectionBlockJointMass q m ρ ⟨hρ0, le_of_lt hρ1⟩
  have hα0 : 0 < projectionBlockAtomLower q D ρ :=
    projectionBlockAtomLower_pos (q := q) (m := D) hρ1
  have hatom : atomMassAtLeast p (projectionBlockAtomLower q D ρ) := by
    simpa [p] using
      projectionBlockJointMass_uniform_atomMassAtLeast
        (q := q) (m := m) (D := D) hρ0 (le_of_lt hρ1) hmD
  have hpos :
      ∀ x : LongCodePoint q m, ∀ y : LongCodeValue q,
        0 < p.weight (x, y) := by
    intro x y
    exact lt_of_lt_of_le hα0 (hatom (x, y))
  intro x
  simpa [p] using
    ne_of_gt (marginalLeft_weight_pos_of_joint_atom_pos p hpos x)

/--
The original rectangular projection block has the weighted maximal-correlation
bound used by the MIST block theorem, uniformly over block sizes `m ≤ D`.
-/
theorem projectionBlockJointMass_uniform_mist_pairMaximalCorrelationAtMost
    {q m D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hmD : m ≤ D) :
    (projectionBlockJointMass q m ρ ⟨hρ0, le_of_lt hρ1⟩).PairMaximalCorrelationAtMost
      (projectionBlockMistCorrelationBound q D ρ) := by
  classical
  let p : FiniteProbabilityMass (LongCodePoint q m × LongCodeValue q) :=
    projectionBlockJointMass q m ρ ⟨hρ0, le_of_lt hρ1⟩
  have hα0 : 0 < projectionBlockAtomLower q D ρ :=
    projectionBlockAtomLower_pos (q := q) (m := D) hρ1
  have hatom : atomMassAtLeast p (projectionBlockAtomLower q D ρ) := by
    simpa [p] using
      projectionBlockJointMass_uniform_atomMassAtLeast
        (q := q) (m := m) (D := D) hρ0 (le_of_lt hρ1) hmD
  have hpos :
      ∀ x : LongCodePoint q m, ∀ y : LongCodeValue q,
        0 < p.weight (x, y) := by
    intro x y
    exact lt_of_lt_of_le hα0 (hatom (x, y))
  have hleft : LeftFullSupport p := by
    intro x
    exact ne_of_gt (marginalLeft_weight_pos_of_joint_atom_pos p hpos x)
  have hright : ∀ y : LongCodeValue q, (marginalRight p).weight y ≠ 0 := by
    intro y
    exact ne_of_gt (marginalRight_weight_pos_of_joint_atom_pos p hpos y)
  have hconnected : bipartiteSupportGraphConnected p :=
    bipartiteSupportGraphConnected_of_joint_atom_pos p hpos
  simpa [p, projectionBlockMistCorrelationBound] using
    pairMaximalCorrelationAtMost_of_atomBound_graphConnected
      p hleft hright (le_of_lt hα0) hatom.nonzero hconnected

/-- Independent padding has zero weighted maximal correlation. -/
theorem projectionBlockPaddingMass_pairMaximalCorrelationAtMost_zero
    (q m D : ℕ) [NeZero q] :
    (projectionBlockPaddingMass q m D).PairMaximalCorrelationAtMost 0 := by
  unfold projectionBlockPaddingMass
  exact independentPairMass_pairMaximalCorrelationAtMost_zero
    (uniformMass (LongCodePoint q (D - m) × LongCodeValue q))
    (uniformMass (LongCodePoint q D))

/-- The independent padding law has full support on its left endpoint. -/
theorem projectionBlockPaddingMass_leftFullSupport
    (q m D : ℕ) [NeZero q] :
    LeftFullSupport (projectionBlockPaddingMass q m D) := by
  unfold projectionBlockPaddingMass
  exact leftFullSupport_independentPairMass
    (uniformMass (LongCodePoint q (D - m) × LongCodeValue q))
    (uniformMass (LongCodePoint q D))
    (fun x => uniformMass_weight_ne_zero x)

/--
Padding by independent finite variables does not increase the maximal
correlation of a projection block; in particular the padded block still obeys
the uniform size-`D` projection-block MIST correlation bound.
-/
theorem projectionBlock_rectangularSquarePad_maxCorrelationAtMost
    {q m D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hmD : m ≤ D) :
    maxCorrelationAtMost
      (projectionBlockSquarePadJointMass q m D ρ ⟨hρ0, le_of_lt hρ1⟩)
      (projectionBlockMistCorrelationBound q D ρ) := by
  classical
  let ρstar : ℝ := projectionBlockMistCorrelationBound q D ρ
  have hρstar0 : 0 ≤ ρstar := by
    exact projectionBlockMistCorrelationBound_nonneg
      (q := q) (m := D) hρ0 hρ1
  have hρstar1 : ρstar ≤ 1 := by
    exact le_of_lt (projectionBlockMistCorrelationBound_lt_one
      (q := q) (m := D) hρ1)
  have hpair :
      Probability.FiniteProbabilityMass.PairMaximalCorrelationAtMost
        (projectionBlockSquarePadJointMass q m D ρ ⟨hρ0, le_of_lt hρ1⟩)
        ρstar := by
    unfold projectionBlockSquarePadJointMass
    have htensor :=
      pairTensorMass_pairMaximalCorrelationAtMost_max
        (projectionBlockJointMass q m ρ ⟨hρ0, le_of_lt hρ1⟩)
        (projectionBlockPaddingMass q m D)
        (projectionBlockJointMass_leftFullSupport_of_lt_one
          (q := q) (m := m) (D := D) hρ0 hρ1 hmD)
        (projectionBlockPaddingMass_leftFullSupport q m D)
        hρstar0 hρstar1
        (le_refl 0) (by norm_num)
        (projectionBlockJointMass_uniform_mist_pairMaximalCorrelationAtMost
          (q := q) (m := m) (D := D) hρ0 hρ1 hmD)
        (projectionBlockPaddingMass_pairMaximalCorrelationAtMost_zero q m D)
    simpa [ρstar, max_eq_left hρstar0] using htensor
  exact maxCorrelationAtMost_of_pairMaximalCorrelationAtMost hρstar0 hpair

/--
Every nonzero atom of the padded projection block has mass at least
`projectionBlockSquarePadMistAtomLower q m D ρ`, for `0 ≤ ρ < 1` and every true fiber size `m ≤ D`.
-/
theorem projectionBlock_rectangularSquarePad_atomLower
    {q m D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hmD : m ≤ D) :
    nonzeroAtomMassAtLeast
      (projectionBlockSquarePadJointMass q m D ρ ⟨hρ0, le_of_lt hρ1⟩)
      (projectionBlockSquarePadMistAtomLower q m D ρ) := by
  unfold projectionBlockSquarePadJointMass projectionBlockSquarePadMistAtomLower
  have hβ_nonneg : 0 ≤ projectionBlockPaddingAtomLower q m D :=
    le_of_lt (projectionBlockPaddingAtomLower_pos q m D)
  exact fun z hz =>
    (min_le_left _ _).trans
      (pairTensorMass_nonzeroAtomMassAtLeast_mul
        hβ_nonneg
        (projectionBlockJointMass_uniform_nonzeroAtomMassAtLeast_mistAtomLower
          (q := q) (m := m) (D := D) hρ0 (le_of_lt hρ1) hmD)
        (projectionBlockPaddingMass_atomMassAtLeast q m D).nonzero z hz)

/--
The two padded endpoint types have the same cardinality `q^(D+1)`, so their mean-zero function
spaces have the same dimension. This is why the left endpoint gets exactly `D - m` padding
coordinates and one ignored right answer.
-/
theorem projectionBlock_rectangularSquarePad_completeBasisDim
    (q m D : ℕ) [NeZero q] (hmD : m ≤ D) :
    Fintype.card (ProjectionPaddedBlockLeft q m D) =
      Fintype.card (ProjectionPaddedBlockRight q D) := by
  classical
  have hmd : m + (D - m) = D := Nat.add_sub_of_le hmD
  have hpow : q ^ m * q ^ (D - m) = q ^ D := by
    rw [← Nat.pow_add, hmd]
  simp [ProjectionPaddedBlockLeft, ProjectionPaddedBlockRight, LongCodePoint,
    LongCodeValue, ZMod.card, hpow, mul_comm, mul_left_comm]

/--
Padding preserves the one-block product expectation for functions that ignore
the padding coordinates.
-/
theorem projectionBlock_rectangularSquarePad_expectation_eq
    {q m D : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (f : LongCodePoint q m → ℝ) (g : LongCodeValue q → ℝ) :
    (projectionBlockSquarePadJointMass q m D ρ hρ).pairProductAvg
        (fun xhat => f (projectionPaddedBlockLeftCore xhat))
        (fun yhat => g (projectionPaddedBlockRightCore yhat))
      =
    (projectionBlockJointMass q m ρ hρ).pairProductAvg f g := by
  unfold projectionBlockSquarePadJointMass projectionPaddedBlockLeftCore
    projectionPaddedBlockRightCore
  exact pairTensorMass_pairProductAvg_fst
    (projectionBlockJointMass q m ρ hρ)
    (projectionBlockPaddingMass q m D) f g

/--
Padding preserves arbitrary one-block expectations for observables that ignore
the padding coordinates.
-/
theorem projectionBlock_rectangularSquarePad_avg_core_eq
    {q m D : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (H : LongCodePoint q m × LongCodeValue q → ℝ) :
    (projectionBlockSquarePadJointMass q m D ρ hρ).avg
        (fun zhat =>
          H (projectionPaddedBlockLeftCore zhat.1,
            projectionPaddedBlockRightCore zhat.2))
      =
    (projectionBlockJointMass q m ρ hρ).avg H := by
  unfold projectionBlockSquarePadJointMass projectionPaddedBlockLeftCore
    projectionPaddedBlockRightCore
  exact pairTensorMass_avg_fst_pair
    (projectionBlockJointMass q m ρ hρ)
    (projectionBlockPaddingMass q m D) H

section Reindex

universe u v u' v'

variable {X0 : Type u} {Y0 : Type v} {X1 : Type u'} {Y1 : Type v'}
variable [Fintype X0] [Fintype Y0] [Fintype X1] [Fintype Y1]

/-- Nonzero atom lower bounds are invariant under finite reindexing. -/
theorem nonzeroAtomMassAtLeast_reindexEquiv
    {Ω0 : Type u} {Ω1 : Type v} [Fintype Ω0] [Fintype Ω1]
    (e : Ω0 ≃ Ω1) (p : FiniteProbabilityMass Ω0) {α : ℝ}
    (hp : nonzeroAtomMassAtLeast p α) :
    nonzeroAtomMassAtLeast (reindexEquiv e p) α := by
  intro ω hω
  exact hp (e.symm ω) hω

/-- Mossel's unit-second-moment maximal-correlation bound is invariant under endpoint reindexing. -/
theorem maxCorrelationAtMost_reindexPairEquiv
    (p : FiniteProbabilityMass (X0 × Y0))
    (eX : X0 ≃ X1) (eY : Y0 ≃ Y1) {ρ : ℝ}
    (hp : maxCorrelationAtMost p ρ) :
    maxCorrelationAtMost (reindexEquiv (eX.prodCongr eY) p) ρ := by
  intro A B hA hB hA2 hB2
  have hA' : (marginalLeft p).avg (fun x : X0 => A (eX x)) = 0 := by
    calc
      (marginalLeft p).avg (fun x : X0 => A (eX x))
          = p.leftAvg (fun x : X0 => A (eX x)) := marginalLeft_avg p _
      _ = (reindexEquiv (eX.prodCongr eY) p).leftAvg A :=
          (leftAvg_reindexPairEquiv p eX eY A).symm
      _ = (marginalLeft (reindexEquiv (eX.prodCongr eY) p)).avg A :=
          (marginalLeft_avg (reindexEquiv (eX.prodCongr eY) p) A).symm
      _ = 0 := hA
  have hB' : (marginalRight p).avg (fun y : Y0 => B (eY y)) = 0 := by
    calc
      (marginalRight p).avg (fun y : Y0 => B (eY y))
          = p.rightAvg (fun y : Y0 => B (eY y)) := marginalRight_avg p _
      _ = (reindexEquiv (eX.prodCongr eY) p).rightAvg B :=
          (rightAvg_reindexPairEquiv p eX eY B).symm
      _ = (marginalRight (reindexEquiv (eX.prodCongr eY) p)).avg B :=
          (marginalRight_avg (reindexEquiv (eX.prodCongr eY) p) B).symm
      _ = 0 := hB
  have hA2' :
      (marginalLeft p).secondMoment (fun x : X0 => A (eX x)) ≤ 1 := by
    calc
      (marginalLeft p).secondMoment (fun x : X0 => A (eX x))
          = p.leftSecondMoment (fun x : X0 => A (eX x)) :=
          (leftSecondMoment_eq_marginalLeft_secondMoment p _).symm
      _ = (reindexEquiv (eX.prodCongr eY) p).leftSecondMoment A :=
          (leftSecondMoment_reindexPairEquiv p eX eY A).symm
      _ = (marginalLeft (reindexEquiv (eX.prodCongr eY) p)).secondMoment A :=
          leftSecondMoment_eq_marginalLeft_secondMoment _ A
      _ ≤ 1 := hA2
  have hB2' :
      (marginalRight p).secondMoment (fun y : Y0 => B (eY y)) ≤ 1 := by
    calc
      (marginalRight p).secondMoment (fun y : Y0 => B (eY y))
          = p.rightSecondMoment (fun y : Y0 => B (eY y)) :=
          (rightSecondMoment_eq_marginalRight_secondMoment p _).symm
      _ = (reindexEquiv (eX.prodCongr eY) p).rightSecondMoment B :=
          (rightSecondMoment_reindexPairEquiv p eX eY B).symm
      _ = (marginalRight (reindexEquiv (eX.prodCongr eY) p)).secondMoment B :=
          rightSecondMoment_eq_marginalRight_secondMoment _ B
      _ ≤ 1 := hB2
  have hbase :=
    hp (fun x : X0 => A (eX x)) (fun y : Y0 => B (eY y))
      hA' hB' hA2' hB2'
  calc
    |pairAvg (reindexEquiv (eX.prodCongr eY) p) A B|
        = |pairAvg p (fun x : X0 => A (eX x)) (fun y : Y0 => B (eY y))| := by
          rw [show pairAvg (reindexEquiv (eX.prodCongr eY) p) A B =
              (reindexEquiv (eX.prodCongr eY) p).pairProductAvg A B by rfl]
          rw [pairProductAvg_reindexPairEquiv]
          rfl
    _ ≤ ρ := hbase

end Reindex

section PairTensorPiWeight

universe u₁ v₁

/--
The dependent finite product pair law has the expected coordinatewise product
weight.  This is the dependent-`Fin` analogue of
`tensorPrefixMass_weight_eq_finprod`, specialized to pair laws.
-/
theorem pairTensorPiMass_weight_eq_finprod :
    ∀ (n : ℕ)
      (X : Fin (n + 1) → Type u₁)
      (Y : Fin (n + 1) → Type v₁)
      [_instX : ∀ i, Fintype (X i)] [_instY : ∀ i, Fintype (Y i)]
      (p : ∀ i, FiniteProbabilityMass (X i × Y i))
      (z : ((i : Fin (n + 1)) → X i) × ((i : Fin (n + 1)) → Y i)),
      (pairTensorPiMass n X Y p).weight z =
        ∏ i : Fin (n + 1), (p i).weight (z.1 i, z.2 i)
  | 0, X, Y, _, _, p, z => by
      simp [pairTensorPiMass, reindexEquiv, piFinOneEquiv]
      rfl
  | n + 1, X, Y, _, _, p, z => by
      let Xtail : Fin (n + 1) → Type u₁ := fun i => X i.succ
      let Ytail : Fin (n + 1) → Type v₁ := fun i => Y i.succ
      let Ptail : ∀ i : Fin (n + 1), FiniteProbabilityMass (Xtail i × Ytail i) :=
        fun i => p i.succ
      have htail :=
        pairTensorPiMass_weight_eq_finprod n Xtail Ytail Ptail
          (Fin.tail z.1, Fin.tail z.2)
      change
        (pairTensorMass (p 0) (pairTensorPiMass n Xtail Ytail Ptail)).weight
            ((z.1 0, Fin.tail z.1), (z.2 0, Fin.tail z.2))
          =
        ∏ i : Fin (n + 2), (p i).weight (z.1 i, z.2 i)
      rw [pairTensorMass_weight]
      rw [htail]
      conv_rhs => rw [Fin.prod_univ_succ]
      congr 1

/--
Dependent finite products preserve coordinatewise pushforwards.  The hypothesis
is stated as an expectation identity for each coordinate pair law, and the
conclusion is the corresponding expectation identity for the whole dependent
product pair law.
-/
theorem pairTensorPiMass_avg_map_eq_of_coord_avg_map :
    ∀ (n : ℕ)
      (Xhat : Fin (n + 1) → Type u₁)
      (Yhat : Fin (n + 1) → Type v₁)
      (X : Fin (n + 1) → Type u₁)
      (Y : Fin (n + 1) → Type v₁)
      [_instXhat : ∀ i, Fintype (Xhat i)]
      [_instYhat : ∀ i, Fintype (Yhat i)]
      [_instX : ∀ i, Fintype (X i)]
      [_instY : ∀ i, Fintype (Y i)]
      (Phat : ∀ i, FiniteProbabilityMass (Xhat i × Yhat i))
      (Pnat : ∀ i, FiniteProbabilityMass (X i × Y i))
      (mapX : ∀ i, Xhat i → X i)
      (mapY : ∀ i, Yhat i → Y i),
      (∀ i, ∀ H : X i × Y i → ℝ,
        (Phat i).avg (fun zhat => H (mapX i zhat.1, mapY i zhat.2)) =
          (Pnat i).avg H) →
      ∀ H : (((i : Fin (n + 1)) → X i) × ((i : Fin (n + 1)) → Y i)) → ℝ,
        (pairTensorPiMass n Xhat Yhat Phat).avg
            (fun zhat =>
              H (fun i => mapX i (zhat.1 i), fun i => mapY i (zhat.2 i)))
          =
        (pairTensorPiMass n X Y Pnat).avg H
  | 0, Xhat, Yhat, X, Y, _, _, _, _, Phat, Pnat, mapX, mapY, hcoord, H => by
      unfold pairTensorPiMass
      rw [reindexEquiv_avg, reindexEquiv_avg]
      let H0 : X 0 × Y 0 → ℝ :=
        fun z => H ((piFinOneEquiv X).symm z.1, (piFinOneEquiv Y).symm z.2)
      calc
        (Phat 0).avg
            (fun ω =>
              H
                (fun i => mapX i ((((piFinOneEquiv Xhat).symm.prodCongr
                  (piFinOneEquiv Yhat).symm) ω).1 i),
                fun i => mapY i ((((piFinOneEquiv Xhat).symm.prodCongr
                  (piFinOneEquiv Yhat).symm) ω).2 i)))
            =
          (Phat 0).avg (fun z => H0 (mapX 0 z.1, mapY 0 z.2)) := by
            refine congrArg (FiniteProbabilityMass.avg (Phat 0)) ?_
            funext z
            dsimp [H0, piFinOneEquiv]
            congr
            · funext i
              fin_cases i
              rfl
            · funext i
              fin_cases i
              rfl
        _ = (Pnat 0).avg H0 := hcoord 0 H0
        _ =
          (Pnat 0).avg
            (fun ω => H (Prod.map (piFinOneEquiv X).symm
              (piFinOneEquiv Y).symm ω)) := by
            refine congrArg (FiniteProbabilityMass.avg (Pnat 0)) ?_
            funext z
            rfl
  | n + 1, Xhat, Yhat, X, Y, _, _, _, _, Phat, Pnat, mapX, mapY, hcoord, H => by
      let XhatTail : Fin (n + 1) → Type u₁ := fun i => Xhat i.succ
      let YhatTail : Fin (n + 1) → Type v₁ := fun i => Yhat i.succ
      let XTail : Fin (n + 1) → Type u₁ := fun i => X i.succ
      let YTail : Fin (n + 1) → Type v₁ := fun i => Y i.succ
      let PhatTail : ∀ i : Fin (n + 1),
          FiniteProbabilityMass (XhatTail i × YhatTail i) :=
        fun i => Phat i.succ
      let PTail : ∀ i : Fin (n + 1),
          FiniteProbabilityMass (XTail i × YTail i) :=
        fun i => Pnat i.succ
      let mapXTail : ∀ i : Fin (n + 1), XhatTail i → XTail i :=
        fun i => mapX i.succ
      let mapYTail : ∀ i : Fin (n + 1), YhatTail i → YTail i :=
        fun i => mapY i.succ
      have htail :
          ∀ Htail :
              (((i : Fin (n + 1)) → XTail i) ×
                ((i : Fin (n + 1)) → YTail i)) → ℝ,
            (pairTensorPiMass n XhatTail YhatTail PhatTail).avg
                (fun zhat =>
                  Htail
                    (fun i => mapXTail i (zhat.1 i),
                      fun i => mapYTail i (zhat.2 i)))
              =
            (pairTensorPiMass n XTail YTail PTail).avg Htail := by
        intro Htail
        exact pairTensorPiMass_avg_map_eq_of_coord_avg_map
          n XhatTail YhatTail XTail YTail PhatTail PTail mapXTail mapYTail
          (fun i H => hcoord i.succ H) Htail
      let TailHatMass := pairTensorPiMass n XhatTail YhatTail PhatTail
      let TailMass := pairTensorPiMass n XTail YTail PTail
      let mappedTail
          (tailHat : ((i : Fin (n + 1)) → XhatTail i) ×
              ((i : Fin (n + 1)) → YhatTail i)) :
          ((i : Fin (n + 1)) → XTail i) × ((i : Fin (n + 1)) → YTail i) :=
        (fun i => mapXTail i (tailHat.1 i), fun i => mapYTail i (tailHat.2 i))
      let headNativeAvg : X 0 × Y 0 → ℝ :=
        fun head =>
          TailMass.avg (fun tail =>
            H (Fin.cons head.1 tail.1, Fin.cons head.2 tail.2))
      have hleft :
          (pairTensorPiMass (n + 1) Xhat Yhat Phat).avg
              (fun zhat =>
                H (fun i => mapX i (zhat.1 i), fun i => mapY i (zhat.2 i)))
            =
          (Phat 0).avg
            (fun headHat =>
              TailMass.avg (fun tail =>
                H (Fin.cons (mapX 0 headHat.1) tail.1,
                  Fin.cons (mapY 0 headHat.2) tail.2))) := by
        unfold pairTensorPiMass
        rw [reindexEquiv_avg]
        rw [pairTensorMass_avg]
        simp [piFinSuccEquiv]
        calc
          ((Phat 0).prod TailHatMass).avg
              (fun z =>
                H (fun i => mapX i (Fin.cons z.1.1 z.2.1 i),
                  fun i => mapY i (Fin.cons z.1.2 z.2.2 i)))
              =
            ((Phat 0).prod TailHatMass).avg
              (fun z =>
                H (Fin.cons (mapX 0 z.1.1)
                    (fun i : Fin (n + 1) => mapXTail i (z.2.1 i)),
                  Fin.cons (mapY 0 z.1.2)
                    (fun i : Fin (n + 1) => mapYTail i (z.2.2 i)))) := by
              refine congrArg (FiniteProbabilityMass.avg ((Phat 0).prod TailHatMass)) ?_
              funext z
              congr
              · funext i
                cases i using Fin.cases <;> rfl
              · funext i
                cases i using Fin.cases <;> rfl
          _ =
            (Phat 0).avg
              (fun headHat =>
                TailHatMass.avg
                  (fun tailHat =>
                    H (Fin.cons (mapX 0 headHat.1)
                        (fun i : Fin (n + 1) => mapXTail i (tailHat.1 i)),
                      Fin.cons (mapY 0 headHat.2)
                        (fun i : Fin (n + 1) => mapYTail i (tailHat.2 i))))) := by
              exact Probability.FiniteProbabilityMass.prod_avg
                (Phat 0) TailHatMass
                (fun headHat tailHat =>
                  H (Fin.cons (mapX 0 headHat.1)
                      (fun i : Fin (n + 1) => mapXTail i (tailHat.1 i)),
                    Fin.cons (mapY 0 headHat.2)
                      (fun i : Fin (n + 1) => mapYTail i (tailHat.2 i))))
          _ =
            (Phat 0).avg
              (fun headHat =>
                TailMass.avg (fun tail =>
                  H (Fin.cons (mapX 0 headHat.1) tail.1,
                    Fin.cons (mapY 0 headHat.2) tail.2))) := by
              refine congrArg (FiniteProbabilityMass.avg (Phat 0)) ?_
              funext headHat
              exact htail
                (fun tail =>
                  H (Fin.cons (mapX 0 headHat.1) tail.1,
                    Fin.cons (mapY 0 headHat.2) tail.2))
      have hhead :
          (Phat 0).avg
            (fun headHat =>
              TailMass.avg (fun tail =>
                H (Fin.cons (mapX 0 headHat.1) tail.1,
                  Fin.cons (mapY 0 headHat.2) tail.2)))
            =
          (Pnat 0).avg headNativeAvg := by
        simpa [headNativeAvg] using hcoord 0 headNativeAvg
      have hright :
          (pairTensorPiMass (n + 1) X Y Pnat).avg H =
          (Pnat 0).avg headNativeAvg := by
        unfold pairTensorPiMass
        rw [reindexEquiv_avg]
        rw [pairTensorMass_avg]
        simp [piFinSuccEquiv, TailMass, XTail, YTail, headNativeAvg]
        exact Probability.FiniteProbabilityMass.prod_avg
          (Pnat 0) TailMass
          (fun head tail =>
            H (Fin.cons head.1 tail.1, Fin.cons head.2 tail.2))
      calc
        (pairTensorPiMass (n + 1) Xhat Yhat Phat).avg
            (fun zhat =>
              H (fun i => mapX i (zhat.1 i), fun i => mapY i (zhat.2 i)))
            =
          (Phat 0).avg
            (fun headHat =>
              TailMass.avg (fun tail =>
                H (Fin.cons (mapX 0 headHat.1) tail.1,
                  Fin.cons (mapY 0 headHat.2) tail.2))) := hleft
        _ = (Pnat 0).avg headNativeAvg := hhead
        _ = (pairTensorPiMass (n + 1) X Y Pnat).avg H := hright.symm

end PairTensorPiWeight

/-- Fixed common left endpoint for all padded projection blocks of size at most `D`. -/
abbrev ProjectionCommonPaddedBlockLeft (q D : ℕ) [NeZero q] :=
  LongCodePoint q D × LongCodeValue q

/-- Fixed common right endpoint for all padded projection blocks of size at most `D`. -/
abbrev ProjectionCommonPaddedBlockRight (q D : ℕ) [NeZero q] :=
  ProjectionPaddedBlockRight q D

/--
Join the true `m` left coordinates and the `D-m` padding coordinates into one
fixed `Fin D` long-code block.
-/
def projectionPaddedBlockLeftAppendEquiv
    {q m D : ℕ} [NeZero q] (hmD : m ≤ D) :
    LongCodePoint q m × LongCodePoint q (D - m) ≃ LongCodePoint q D :=
  (Equiv.sumArrowEquivProdArrow (Fin m) (Fin (D - m)) (LongCodeValue q)).symm.trans
    (Equiv.arrowCongr
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmD)))
      (Equiv.refl (LongCodeValue q)))

/--
The left side of the rectangular square-padded block is equivalent to the
fixed common `D`-coordinate left endpoint.
-/
def projectionPaddedBlockLeftCommonEquiv
    {q m D : ℕ} [NeZero q] (hmD : m ≤ D) :
    ProjectionPaddedBlockLeft q m D ≃ ProjectionCommonPaddedBlockLeft q D :=
  (Equiv.prodAssoc
      (LongCodePoint q m) (LongCodePoint q (D - m)) (LongCodeValue q)).symm.trans
    ((projectionPaddedBlockLeftAppendEquiv (q := q) hmD).prodCongr
      (Equiv.refl (LongCodeValue q)))

/-- Recover the true rectangular left block from the fixed common padded endpoint. -/
def projectionCommonPaddedBlockLeftCore
    {q m D : ℕ} [NeZero q] (hmD : m ≤ D) :
    ProjectionCommonPaddedBlockLeft q D → LongCodePoint q m :=
  fun x => projectionPaddedBlockLeftCore
    ((projectionPaddedBlockLeftCommonEquiv (q := q) hmD).symm x)

/--
Projection-block law transported to the fixed common padded endpoint type.
This is the one-coordinate law used when different projection fibers have
different sizes but all have size at most `D`.
-/
def projectionBlockCommonSquarePadJointMass
    (q m D : ℕ) [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hmD : m ≤ D) :
    FiniteProbabilityMass
      (ProjectionCommonPaddedBlockLeft q D × ProjectionCommonPaddedBlockRight q D) :=
  reindexEquiv
    ((projectionPaddedBlockLeftCommonEquiv (q := q) hmD).prodCongr (Equiv.refl _))
    (projectionBlockSquarePadJointMass q m D ρ hρ)

/--
Transporting the rectangular padded block to the common fixed endpoint type
preserves expectations of observables that ignore the padding.
-/
theorem projectionBlock_commonSquarePad_expectation_eq
    {q m D : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hmD : m ≤ D) (f : LongCodePoint q m → ℝ) (g : LongCodeValue q → ℝ) :
    (projectionBlockCommonSquarePadJointMass q m D ρ hρ hmD).pairProductAvg
        (fun xhat => f (projectionCommonPaddedBlockLeftCore hmD xhat))
        (fun yhat => g (projectionPaddedBlockRightCore yhat))
      =
    (projectionBlockJointMass q m ρ hρ).pairProductAvg f g := by
  unfold projectionBlockCommonSquarePadJointMass
  rw [pairProductAvg_reindexPairEquiv]
  simp [projectionCommonPaddedBlockLeftCore]
  exact projectionBlock_rectangularSquarePad_expectation_eq
    (q := q) (m := m) (D := D) hρ f g

/--
The fixed common padded block preserves arbitrary one-block expectations for
observables that ignore padding.
-/
theorem projectionBlock_commonSquarePad_avg_core_eq
    {q m D : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hmD : m ≤ D) (H : LongCodePoint q m × LongCodeValue q → ℝ) :
    (projectionBlockCommonSquarePadJointMass q m D ρ hρ hmD).avg
        (fun zhat =>
          H (projectionCommonPaddedBlockLeftCore hmD zhat.1,
            projectionPaddedBlockRightCore zhat.2))
      =
    (projectionBlockJointMass q m ρ hρ).avg H := by
  unfold projectionBlockCommonSquarePadJointMass
  rw [reindexEquiv_avg]
  simp [projectionCommonPaddedBlockLeftCore]
  exact projectionBlock_rectangularSquarePad_avg_core_eq
    (q := q) (m := m) (D := D) hρ H

/-- The common-endpoint padded block inherits the rectangular padded atom lower bound. -/
theorem projectionBlock_commonSquarePad_atomLower
    {q m D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hmD : m ≤ D) :
    nonzeroAtomMassAtLeast
      (projectionBlockCommonSquarePadJointMass
        q m D ρ ⟨hρ0, le_of_lt hρ1⟩ hmD)
      (projectionBlockSquarePadMistAtomLower q m D ρ) := by
  exact nonzeroAtomMassAtLeast_reindexEquiv
    ((projectionPaddedBlockLeftCommonEquiv (q := q) hmD).prodCongr (Equiv.refl _))
    (projectionBlockSquarePadJointMass q m D ρ ⟨hρ0, le_of_lt hρ1⟩)
    (projectionBlock_rectangularSquarePad_atomLower
      (q := q) (m := m) (D := D) hρ0 hρ1 hmD)

/--
The common-endpoint padded block inherits the uniform size-`D`
maximal-correlation bound.
-/
theorem projectionBlock_commonSquarePad_maxCorrelationAtMost
    {q m D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hmD : m ≤ D) :
    maxCorrelationAtMost
      (projectionBlockCommonSquarePadJointMass
        q m D ρ ⟨hρ0, le_of_lt hρ1⟩ hmD)
      (projectionBlockMistCorrelationBound q D ρ) := by
  exact maxCorrelationAtMost_reindexPairEquiv
    (projectionBlockSquarePadJointMass q m D ρ ⟨hρ0, le_of_lt hρ1⟩)
    (projectionPaddedBlockLeftCommonEquiv (q := q) hmD) (Equiv.refl _)
    (projectionBlock_rectangularSquarePad_maxCorrelationAtMost
      (q := q) (m := m) (D := D) hρ0 hρ1 hmD)

/--
The benchmark used by the projection block MIST theorem is unchanged by the
padding convention; the padded variables are independent and ignored by the
embedded one-block observables.
-/
theorem projectionBlock_rectangularSquarePad_benchmark_eq
    (q D : ℕ) [NeZero q] (ρ : ℝ) :
    projectionBlockMistPartitionBenchmark q D ρ =
      (q : ℝ) *
        stabThrMax₂ (projectionBlockMistCorrelationBound q D ρ)
          (1 / q) (1 / q) := by
  rfl

end FiniteProbabilityMass

namespace CompleteFiniteOrthonormalEnsemble

/--
Mossel's Theorem 6.3 (MIST) for products of a padded projection block: for `0 ≤ ρ < 1`, `m ≤ D`,
`ε > 0` and any complete orthonormal bases `EX`, `EY` of the block marginals, there is
`0 < τ < 1/2` such that the uniform two-function MIST conclusion holds with atom parameter
`projectionBlockSquarePadMistAtomLower q m D ρ` and correlation bound
`projectionBlockMistCorrelationBound q D ρ`, the same correlation bound as for the unpadded block.
-/
theorem projectionBlockSquarePad_mist_uniformBound_uniformPrefix
    {q m D basisDim : ℕ} [NeZero q]
    {ρ ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hmD : m ≤ D) (hε : 0 < ε)
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq
          (fun _ : ℕ =>
            FiniteProbabilityMass.projectionBlockSquarePadJointMass
              q m D ρ ⟨hρ0, le_of_lt hρ1⟩) i)
        basisDim)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq
          (fun _ : ℕ =>
            FiniteProbabilityMass.projectionBlockSquarePadJointMass
              q m D ρ ⟨hρ0, le_of_lt hρ1⟩) i)
        basisDim) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      MistPaperUniformTwoFunctionConclusion
        (fun _ : ℕ =>
          FiniteProbabilityMass.projectionBlockSquarePadJointMass
            q m D ρ ⟨hρ0, le_of_lt hρ1⟩)
        EX EY
        (FiniteProbabilityMass.projectionBlockSquarePadMistAtomLower q m D ρ)
        (FiniteProbabilityMass.projectionBlockMistCorrelationBound q D ρ)
        ε τ := by
  let PXY : ℕ →
      FiniteProbabilityMass
        (FiniteProbabilityMass.ProjectionPaddedBlockLeft q m D ×
          FiniteProbabilityMass.ProjectionPaddedBlockRight q D) :=
    fun _ : ℕ =>
      FiniteProbabilityMass.projectionBlockSquarePadJointMass
        q m D ρ ⟨hρ0, le_of_lt hρ1⟩
  have hα0 :
      0 < FiniteProbabilityMass.projectionBlockSquarePadMistAtomLower
        q m D ρ :=
    FiniteProbabilityMass.projectionBlockSquarePadMistAtomLower_pos
      (q := q) (m := m) (D := D) hρ1
  have hαhalf :
      FiniteProbabilityMass.projectionBlockSquarePadMistAtomLower q m D ρ
        ≤ 1 / 2 :=
    FiniteProbabilityMass.projectionBlockSquarePadMistAtomLower_le_half q m D ρ
  have hρstar0 :
      0 ≤ FiniteProbabilityMass.projectionBlockMistCorrelationBound q D ρ :=
    FiniteProbabilityMass.projectionBlockMistCorrelationBound_nonneg
      (q := q) (m := D) hρ0 hρ1
  have hρstar1 :
      FiniteProbabilityMass.projectionBlockMistCorrelationBound q D ρ < 1 :=
    FiniteProbabilityMass.projectionBlockMistCorrelationBound_lt_one
      (q := q) (m := D) hρ1
  have hatom : ∀ i : ℕ,
      FiniteProbabilityMass.nonzeroAtomMassAtLeast
        (PXY i)
        (FiniteProbabilityMass.projectionBlockSquarePadMistAtomLower q m D ρ) := by
    intro i
    exact
      FiniteProbabilityMass.projectionBlock_rectangularSquarePad_atomLower
        (q := q) (m := m) (D := D) hρ0 hρ1 hmD
  have hmax : ∀ i : ℕ,
      FiniteProbabilityMass.maxCorrelationAtMost
        (PXY i)
        (FiniteProbabilityMass.projectionBlockMistCorrelationBound q D ρ) := by
    intro i
    exact
      FiniteProbabilityMass.projectionBlock_rectangularSquarePad_maxCorrelationAtMost
        (q := q) (m := m) (D := D) hρ0 hρ1 hmD
  simpa [PXY] using
    mossel_thm_MIST_paper_orderedHybrid_finiteAtom_nonneg_uniformPrefix
      (PXY := PXY) EX EY hα0 hαhalf hρstar0 hρstar1 hε hatom hmax

end CompleteFiniteOrthonormalEnsemble

/-- The sigma type of projection fibers is canonically the left coordinate set. -/
def projectionFiberSigmaEquiv {RL RR : ℕ} (π : Fin RL → Fin RR) :
    (Σ j : Fin RR, ProjectionFiber π j) ≃ Fin RL where
  toFun s := s.2.1
  invFun i := ⟨π i, ⟨i, rfl⟩⟩
  left_inv s := by
    rcases s with ⟨j, i, hij⟩
    cases hij
    rfl
  right_inv i := rfl

@[simp]
theorem projectionFiberSigmaEquiv_apply
    {RL RR : ℕ} (π : Fin RL → Fin RR)
    (s : Σ j : Fin RR, ProjectionFiber π j) :
    projectionFiberSigmaEquiv π s = s.2.1 :=
  rfl

@[simp]
theorem projectionFiberSigmaEquiv_symm_apply
    {RL RR : ℕ} (π : Fin RL → Fin RR) (i : Fin RL) :
    (projectionFiberSigmaEquiv π).symm i = ⟨π i, ⟨i, rfl⟩⟩ :=
  rfl

/--
The bipartite projection kernel factors as the product of rectangular fiber
kernels indexed by right coordinates.
-/
theorem longCodeProjectionKernelLR_eq_prod_fiberCoordKernel
    {q RL RR : ℕ} [NeZero q] (ρ : ℝ) (π : Fin RL → Fin RR)
    (x : LongCodePoint q RL) (y : LongCodePoint q RR) :
    longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y =
      ∏ j : Fin RR,
        ∏ i : ProjectionFiber π j,
          longCodeCoordKernel (q := q) ρ (y j) (x i.1) := by
  classical
  unfold longCodeProjectionKernelLR longCodeKernel longCodeProjectionCenterLR
  calc
    (∏ i : Fin RL, longCodeCoordKernel (q := q) ρ (y (π i)) (x i))
        =
      ∏ s : Σ j : Fin RR, ProjectionFiber π j,
        longCodeCoordKernel (q := q) ρ (y s.1) (x s.2.1) := by
        exact
          (Fintype.prod_equiv
            (projectionFiberSigmaEquiv π)
            (fun s : Σ j : Fin RR, ProjectionFiber π j =>
              longCodeCoordKernel (q := q) ρ (y s.1) (x s.2.1))
            (fun i : Fin RL =>
              longCodeCoordKernel (q := q) ρ (y (π i)) (x i))
            (by
              intro s
              rcases s with ⟨j, i, hij⟩
              cases hij
              rfl)).symm
    _ =
      ∏ j : Fin RR,
        ∏ i : ProjectionFiber π j,
          longCodeCoordKernel (q := q) ρ (y j) (x i.1) := by
        exact Fintype.prod_sigma'
          (fun j : Fin RR =>
            fun i : ProjectionFiber π j =>
              longCodeCoordKernel (q := q) ρ (y j) (x i.1))

/--
The projection joint law is the uniform right-query mass times the product of
the rectangular fiber kernels.
-/
theorem projectionLRJointMass_weight_eq_fiberProduct
    {q RL RR : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin RR) (x : LongCodePoint q RL) (y : LongCodePoint q RR) :
    (FiniteProbabilityMass.projectionLRJointMass q RL RR ρ hρ π).weight (x, y) =
      (Fintype.card (LongCodePoint q RR) : ℝ)⁻¹ *
        ∏ j : Fin RR,
          ∏ i : ProjectionFiber π j,
            longCodeCoordKernel (q := q) ρ (y j) (x i.1) := by
  change
    (Fintype.card (LongCodePoint q RR) : ℝ)⁻¹ *
        longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y =
      (Fintype.card (LongCodePoint q RR) : ℝ)⁻¹ *
        ∏ j : Fin RR,
          ∏ i : ProjectionFiber π j,
            longCodeCoordKernel (q := q) ρ (y j) (x i.1)
  rw [longCodeProjectionKernelLR_eq_prod_fiberCoordKernel
    (q := q) (RL := RL) (RR := RR) ρ π x y]

namespace FiniteProbabilityMass

/-- Scalar uniform mass of a right long-code query, expressed coordinatewise. -/
theorem inv_card_longCodePoint_eq_prod_inv_q
    (q R : ℕ) [NeZero q] :
    (Fintype.card (LongCodePoint q R) : ℝ)⁻¹ =
      ∏ _j : Fin R, ((1 : ℝ) / q) := by
  classical
  simp [LongCodePoint, ZMod.card, Finset.prod_const, div_eq_mul_inv]

/-- One projection fiber's rectangular block weight, in the fiber's native subtype coordinates. -/
def projectionFiberBlockWeight
    {q RL RR : ℕ} [NeZero q] (ρ : ℝ) (π : Fin RL → Fin RR)
    (j : Fin RR) (xj : ProjectionFiber π j → LongCodeValue q)
    (yj : LongCodeValue q) : ℝ :=
  ((1 : ℝ) / q) *
    ∏ i : ProjectionFiber π j,
      longCodeCoordKernel (q := q) ρ yj (xj i)

/--
Reindex a native projection fiber block by `Fin (card fiber)`.  This is the
finite-dimensional coordinate choice used to feed an arbitrary fiber into the
rectangular projection-block law.
-/
def projectionFiberBlockPointFinEquiv
    {q RL RR : ℕ} [NeZero q] (π : Fin RL → Fin RR) (j : Fin RR) :
    (ProjectionFiber π j → LongCodeValue q) ≃
      LongCodePoint q (Fintype.card (ProjectionFiber π j)) :=
  Equiv.arrowCongr (Fintype.equivFin (ProjectionFiber π j))
    (Equiv.refl (LongCodeValue q))

/--
The one-fiber rectangular projection law in the fiber's native subtype
coordinates.
-/
def projectionFiberNativeBlockJointMass
    (q RL RR : ℕ) [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin RR) (j : Fin RR) :
    FiniteProbabilityMass
      ((ProjectionFiber π j → LongCodeValue q) × LongCodeValue q) :=
  reindexEquiv
    (((projectionFiberBlockPointFinEquiv (q := q) π j).symm).prodCongr
      (Equiv.refl _))
    (projectionBlockJointMass q (Fintype.card (ProjectionFiber π j)) ρ hρ)

/-- The native fiber law has exactly the expected rectangular block weight. -/
theorem projectionFiberNativeBlockJointMass_weight_eq
    {q RL RR : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin RR) (j : Fin RR)
    (xj : ProjectionFiber π j → LongCodeValue q) (yj : LongCodeValue q) :
    (projectionFiberNativeBlockJointMass q RL RR ρ hρ π j).weight (xj, yj) =
      projectionFiberBlockWeight ρ π j xj yj := by
  classical
  let e := projectionFiberBlockPointFinEquiv (q := q) π j
  let ef := Fintype.equivFin (ProjectionFiber π j)
  unfold projectionFiberNativeBlockJointMass projectionFiberBlockWeight
  change
    (projectionBlockJointMass q (Fintype.card (ProjectionFiber π j)) ρ hρ).weight
        (e xj, yj)
      =
    ((1 : ℝ) / q) *
      ∏ i : ProjectionFiber π j,
        longCodeCoordKernel (q := q) ρ yj (xj i)
  unfold projectionBlockJointMass longCodeKernel longCodeConstPoint
  change
    ((1 : ℝ) / q) *
        (∏ r : Fin (Fintype.card (ProjectionFiber π j)),
          longCodeCoordKernel (q := q) ρ yj (e xj r))
      =
    ((1 : ℝ) / q) *
      ∏ i : ProjectionFiber π j,
        longCodeCoordKernel (q := q) ρ yj (xj i)
  have hprod :
    (∏ r : Fin (Fintype.card (ProjectionFiber π j)),
        longCodeCoordKernel (q := q) ρ yj (e xj r))
        =
      ∏ i : ProjectionFiber π j,
        longCodeCoordKernel (q := q) ρ yj (e xj (ef i)) := by
    simpa [ef] using
      (Equiv.prod_comp (Fintype.equivFin (ProjectionFiber π j))
        (fun r : Fin (Fintype.card (ProjectionFiber π j)) =>
          longCodeCoordKernel (q := q) ρ yj (e xj r))).symm
  rw [hprod]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro i _hi
  simp [e, ef, projectionFiberBlockPointFinEquiv]

/-- Recover the native projection-fiber block from a fixed common padded endpoint. -/
def projectionFiberCommonPaddedBlockLeftCore
    {q RL RR D : ℕ} [NeZero q] (π : Fin RL → Fin RR) (j : Fin RR)
    (hmD : Fintype.card (ProjectionFiber π j) ≤ D) :
    ProjectionCommonPaddedBlockLeft q D → ProjectionFiber π j → LongCodeValue q :=
  fun xhat =>
    (projectionFiberBlockPointFinEquiv (q := q) π j).symm
      (projectionCommonPaddedBlockLeftCore hmD xhat)

/--
The fixed common padded block preserves one-fiber expectations in native fiber
coordinates.
-/
theorem projectionFiber_commonSquarePad_expectation_eq
    {q RL RR D : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin RR) (j : Fin RR)
    (hmD : Fintype.card (ProjectionFiber π j) ≤ D)
    (f : (ProjectionFiber π j → LongCodeValue q) → ℝ)
    (g : LongCodeValue q → ℝ) :
    (projectionBlockCommonSquarePadJointMass
        q (Fintype.card (ProjectionFiber π j)) D ρ hρ hmD).pairProductAvg
        (fun xhat => f (projectionFiberCommonPaddedBlockLeftCore π j hmD xhat))
        (fun yhat => g (projectionPaddedBlockRightCore yhat))
      =
    (projectionFiberNativeBlockJointMass q RL RR ρ hρ π j).pairProductAvg f g := by
  let e := projectionFiberBlockPointFinEquiv (q := q) π j
  calc
    (projectionBlockCommonSquarePadJointMass
        q (Fintype.card (ProjectionFiber π j)) D ρ hρ hmD).pairProductAvg
        (fun xhat => f (projectionFiberCommonPaddedBlockLeftCore π j hmD xhat))
        (fun yhat => g (projectionPaddedBlockRightCore yhat))
        =
      (projectionBlockJointMass q (Fintype.card (ProjectionFiber π j)) ρ hρ).pairProductAvg
        (fun x => f (e.symm x)) g := by
        exact projectionBlock_commonSquarePad_expectation_eq
          (q := q) (m := Fintype.card (ProjectionFiber π j)) (D := D)
          hρ hmD (fun x => f (e.symm x)) g
    _ =
      (projectionFiberNativeBlockJointMass q RL RR ρ hρ π j).pairProductAvg f g := by
        unfold projectionFiberNativeBlockJointMass
        rw [pairProductAvg_reindexPairEquiv]
        simp [e]

/--
The fixed common padded block preserves arbitrary one-fiber expectations in
native fiber coordinates.
-/
theorem projectionFiber_commonSquarePad_avg_core_eq
    {q RL RR D : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin RR) (j : Fin RR)
    (hmD : Fintype.card (ProjectionFiber π j) ≤ D)
    (H : ((ProjectionFiber π j → LongCodeValue q) × LongCodeValue q) → ℝ) :
    (projectionBlockCommonSquarePadJointMass
        q (Fintype.card (ProjectionFiber π j)) D ρ hρ hmD).avg
        (fun zhat =>
          H (projectionFiberCommonPaddedBlockLeftCore π j hmD zhat.1,
            projectionPaddedBlockRightCore zhat.2))
      =
    (projectionFiberNativeBlockJointMass q RL RR ρ hρ π j).avg H := by
  let e := projectionFiberBlockPointFinEquiv (q := q) π j
  calc
    (projectionBlockCommonSquarePadJointMass
        q (Fintype.card (ProjectionFiber π j)) D ρ hρ hmD).avg
        (fun zhat =>
          H (projectionFiberCommonPaddedBlockLeftCore π j hmD zhat.1,
            projectionPaddedBlockRightCore zhat.2))
        =
      (projectionBlockJointMass q (Fintype.card (ProjectionFiber π j)) ρ hρ).avg
        (fun z => H (e.symm z.1, z.2)) := by
        exact projectionBlock_commonSquarePad_avg_core_eq
          (q := q) (m := Fintype.card (ProjectionFiber π j)) (D := D)
          hρ hmD (fun z => H (e.symm z.1, z.2))
    _ =
      (projectionFiberNativeBlockJointMass q RL RR ρ hρ π j).avg H := by
        unfold projectionFiberNativeBlockJointMass
        rw [reindexEquiv_avg]
        rfl

/--
Product of the native rectangular fiber-block laws over a nonempty right
coordinate prefix.
-/
def projectionFiberNativeProductJointMass
    (q RL N : ℕ) [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin (N + 1)) :
    FiniteProbabilityMass
      (ProjectionFiberBlockPoint q RL (N + 1) π × LongCodePoint q (N + 1)) :=
  pairTensorPiMass N
    (fun j : Fin (N + 1) => ProjectionFiber π j → LongCodeValue q)
    (fun _j : Fin (N + 1) => LongCodeValue q)
    (fun j : Fin (N + 1) =>
      projectionFiberNativeBlockJointMass q RL (N + 1) ρ hρ π j)

/--
The native product of one-fiber laws has the expected product of fiber-block
weights.
-/
theorem projectionFiberNativeProductJointMass_weight_eq_product_blocks
    {q RL N : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin (N + 1))
    (xb : ProjectionFiberBlockPoint q RL (N + 1) π)
    (y : LongCodePoint q (N + 1)) :
    (projectionFiberNativeProductJointMass q RL N ρ hρ π).weight (xb, y) =
      ∏ j : Fin (N + 1),
        projectionFiberBlockWeight ρ π j (xb j) (y j) := by
  classical
  unfold projectionFiberNativeProductJointMass
  rw [pairTensorPiMass_weight_eq_finprod]
  refine Finset.prod_congr rfl ?_
  intro j _hj
  rw [projectionFiberNativeBlockJointMass_weight_eq]

/--
Embed the common padded left product endpoint back into the native projection
fiber block product by dropping all padding coordinates.
-/
def projectionFiberCommonPaddedProductLeftCore
    {q RL N D : ℕ} [NeZero q] (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D) :
    ((j : Fin (N + 1)) → ProjectionCommonPaddedBlockLeft q D) →
      ProjectionFiberBlockPoint q RL (N + 1) π :=
  fun xhat j =>
    projectionFiberCommonPaddedBlockLeftCore π j (hmult j) (xhat j)

/-- Drop the padding from the common padded right product endpoint. -/
def projectionFiberCommonPaddedProductRightCore
    {q N D : ℕ} [NeZero q] :
    ((j : Fin (N + 1)) → ProjectionCommonPaddedBlockRight q D) →
      LongCodePoint q (N + 1) :=
  fun yhat j => projectionPaddedBlockRightCore (yhat j)

/--
Product of the fixed common padded block laws over the right-coordinate
fibers of a projection edge.
-/
def projectionFiberCommonPaddedProductJointMass
    (q RL N D : ℕ) [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D) :
    FiniteProbabilityMass
      (((j : Fin (N + 1)) → ProjectionCommonPaddedBlockLeft q D) ×
        ((j : Fin (N + 1)) → ProjectionCommonPaddedBlockRight q D)) :=
  pairTensorPiMass N
    (fun _j : Fin (N + 1) => ProjectionCommonPaddedBlockLeft q D)
    (fun _j : Fin (N + 1) => ProjectionCommonPaddedBlockRight q D)
    (fun j : Fin (N + 1) =>
      projectionBlockCommonSquarePadJointMass
        q (Fintype.card (ProjectionFiber π j)) D ρ hρ (hmult j))

/-- The common padded product source has coordinatewise product weights. -/
theorem projectionFiberCommonPaddedProductJointMass_weight_eq_finprod
    {q RL N D : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (xhat : (j : Fin (N + 1)) → ProjectionCommonPaddedBlockLeft q D)
    (yhat : (j : Fin (N + 1)) → ProjectionCommonPaddedBlockRight q D) :
    (projectionFiberCommonPaddedProductJointMass
        q RL N D ρ hρ π hmult).weight (xhat, yhat) =
      ∏ j : Fin (N + 1),
        (projectionBlockCommonSquarePadJointMass
          q (Fintype.card (ProjectionFiber π j)) D ρ hρ (hmult j)).weight
          (xhat j, yhat j) := by
  unfold projectionFiberCommonPaddedProductJointMass
  rw [pairTensorPiMass_weight_eq_finprod]

/--
Product-level pushforward from the fixed common padded fiber product to the
native projection-fiber product.  This is the expectation form of
`p_#(⊗ μhat_j) = ⊗ μ_j`.
-/
theorem projectionFiberCommonPaddedProductJointMass_avg_core_eq_nativeProduct
    {q RL N D : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (H : (ProjectionFiberBlockPoint q RL (N + 1) π ×
        LongCodePoint q (N + 1)) → ℝ) :
    (projectionFiberCommonPaddedProductJointMass
        q RL N D ρ hρ π hmult).avg
        (fun zhat =>
          H (projectionFiberCommonPaddedProductLeftCore π hmult zhat.1,
            projectionFiberCommonPaddedProductRightCore zhat.2))
      =
    (projectionFiberNativeProductJointMass q RL N ρ hρ π).avg H := by
  exact pairTensorPiMass_avg_map_eq_of_coord_avg_map
    N
    (fun _j : Fin (N + 1) => ProjectionCommonPaddedBlockLeft q D)
    (fun _j : Fin (N + 1) => ProjectionCommonPaddedBlockRight q D)
    (fun j : Fin (N + 1) => ProjectionFiber π j → LongCodeValue q)
    (fun _j : Fin (N + 1) => LongCodeValue q)
    (fun j : Fin (N + 1) =>
      projectionBlockCommonSquarePadJointMass
        q (Fintype.card (ProjectionFiber π j)) D ρ hρ (hmult j))
    (fun j : Fin (N + 1) =>
      projectionFiberNativeBlockJointMass q RL (N + 1) ρ hρ π j)
    (fun j => projectionFiberCommonPaddedBlockLeftCore π j (hmult j))
    (fun _j => projectionPaddedBlockRightCore)
    (fun j Hblock =>
      projectionFiber_commonSquarePad_avg_core_eq
        (q := q) (RL := RL) (RR := N + 1) (D := D)
        hρ π j (hmult j) Hblock)
    H

/--
The projection sampler transported to right-indexed left fibers.  This is the
same law as `projectionLRJointMass`, but with the left query regrouped as
`∀ j, π^{-1}(j) → ZMod q`.
-/
def projectionFiberProductJointMass
    (q RL RR : ℕ) [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin RR) :
    FiniteProbabilityMass
      (ProjectionFiberBlockPoint q RL RR π × LongCodePoint q RR) :=
  reindexEquiv
    ((projectionFiberPointEquiv (q := q) π).prodCongr (Equiv.refl _))
    (projectionLRJointMass q RL RR ρ hρ π)

/--
In grouped coordinates, the full projection sampler is the product of the
rectangular one-fiber block weights.
-/
theorem projectionFiberProductJointMass_weight_eq_product_blocks
    {q RL RR : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin RR)
    (xb : ProjectionFiberBlockPoint q RL RR π) (y : LongCodePoint q RR) :
    (projectionFiberProductJointMass q RL RR ρ hρ π).weight (xb, y) =
      ∏ j : Fin RR,
        projectionFiberBlockWeight ρ π j (xb j) (y j) := by
  classical
  let x : LongCodePoint q RL := (projectionFiberPointEquiv (q := q) π).symm xb
  have hx : projectionFiberPointEquiv (q := q) π x = xb := by
    dsimp [x]
    simp
  unfold projectionFiberProductJointMass reindexEquiv
  change
    (projectionLRJointMass q RL RR ρ hρ π).weight (x, y) =
      ∏ j : Fin RR,
        projectionFiberBlockWeight ρ π j (xb j) (y j)
  rw [projectionLRJointMass_weight_eq_fiberProduct
    (q := q) (RL := RL) (RR := RR) hρ π x y]
  unfold projectionFiberBlockWeight
  calc
    (Fintype.card (LongCodePoint q RR) : ℝ)⁻¹ *
        ∏ j : Fin RR,
          ∏ i : ProjectionFiber π j,
            longCodeCoordKernel (q := q) ρ (y j) (x i.1)
        =
      (∏ _j : Fin RR, ((1 : ℝ) / q)) *
        ∏ j : Fin RR,
          ∏ i : ProjectionFiber π j,
            longCodeCoordKernel (q := q) ρ (y j) (x i.1) := by
        rw [inv_card_longCodePoint_eq_prod_inv_q]
    _ =
      ∏ j : Fin RR,
        ((1 : ℝ) / q) *
          ∏ i : ProjectionFiber π j,
            longCodeCoordKernel (q := q) ρ (y j) (x i.1) := by
        rw [Finset.prod_mul_distrib]
    _ =
      ∏ j : Fin RR,
        ((1 : ℝ) / q) *
          ∏ i : ProjectionFiber π j,
            longCodeCoordKernel (q := q) ρ (y j) (xb j i) := by
        refine Finset.prod_congr rfl ?_
        intro j _hj
        congr 1
        refine Finset.prod_congr rfl ?_
        intro i _hi
        rw [show x i.1 = xb j i by
          simpa [x] using congrFun (congrFun hx j) i]

/--
The product of native one-fiber laws is exactly the regrouped projection
sampler.
-/
theorem projectionFiberNativeProductJointMass_weight_eq_projectionFiberProduct
    {q RL N : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin (N + 1))
    (xb : ProjectionFiberBlockPoint q RL (N + 1) π)
    (y : LongCodePoint q (N + 1)) :
    (projectionFiberNativeProductJointMass q RL N ρ hρ π).weight (xb, y) =
      (projectionFiberProductJointMass q RL (N + 1) ρ hρ π).weight (xb, y) := by
  rw [projectionFiberNativeProductJointMass_weight_eq_product_blocks
    (q := q) (RL := RL) (N := N) hρ π xb y]
  rw [projectionFiberProductJointMass_weight_eq_product_blocks
    (q := q) (RL := RL) (RR := N + 1) hρ π xb y]

/-- Pair averages are the same under the native product law and the regrouped projection law. -/
theorem projectionFiberNativeProductJointMass_pairProductAvg_eq_projectionFiberProduct
    {q RL N : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin (N + 1))
    (F : ProjectionFiberBlockPoint q RL (N + 1) π → ℝ)
    (G : LongCodePoint q (N + 1) → ℝ) :
    (projectionFiberNativeProductJointMass q RL N ρ hρ π).pairProductAvg F G =
      (projectionFiberProductJointMass q RL (N + 1) ρ hρ π).pairProductAvg F G := by
  unfold Probability.FiniteProbabilityMass.pairProductAvg
    Probability.FiniteProbabilityMass.avg
  refine Finset.sum_congr rfl ?_
  intro z _hz
  rcases z with ⟨xb, y⟩
  rw [projectionFiberNativeProductJointMass_weight_eq_projectionFiberProduct
    (q := q) (RL := RL) (N := N) hρ π xb y]

/-- Pair averages are unchanged by regrouping the left query into projection fibers. -/
theorem projectionFiberProductJointMass_pairProductAvg_eq_projectionLRPairAvg
    {q RL RR : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin RR)
    (f : LongCodeRealFunc q RL) (g : LongCodeRealFunc q RR) :
    (projectionFiberProductJointMass q RL RR ρ hρ π).pairProductAvg
        (fun xb => f ((projectionFiberPointEquiv (q := q) π).symm xb))
        g
      =
    projectionLRPairAvg (q := q) (RL := RL) (RR := RR) ρ hρ π f g := by
  unfold projectionFiberProductJointMass projectionLRPairAvg
  simpa [pairAvg, Probability.FiniteProbabilityMass.pairProductAvg] using
    pairProductAvg_reindexPairEquiv
      (projectionLRJointMass q RL RR ρ hρ π)
      (projectionFiberPointEquiv (q := q) π)
      (Equiv.refl (LongCodePoint q RR))
      (fun xb => f ((projectionFiberPointEquiv (q := q) π).symm xb))
      g

/-- Left marginal averages are unchanged by regrouping the left query into fibers. -/
theorem projectionFiberProductJointMass_leftAvg_eq_projectionLRLeftAvg
    {q RL RR : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin RR) (f : LongCodeRealFunc q RL) :
    (projectionFiberProductJointMass q RL RR ρ hρ π).leftAvg
        (fun xb => f ((projectionFiberPointEquiv (q := q) π).symm xb))
      =
    (projectionLRJointMass q RL RR ρ hρ π).leftAvg f := by
  unfold projectionFiberProductJointMass
  simpa using
    leftAvg_reindexPairEquiv
      (projectionLRJointMass q RL RR ρ hρ π)
      (projectionFiberPointEquiv (q := q) π)
      (Equiv.refl (LongCodePoint q RR))
      (fun xb => f ((projectionFiberPointEquiv (q := q) π).symm xb))

/-- Right marginal averages are unchanged by regrouping the left query into fibers. -/
theorem projectionFiberProductJointMass_rightAvg_eq_projectionLRRightAvg
    {q RL RR : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin RR) (g : LongCodeRealFunc q RR) :
    (projectionFiberProductJointMass q RL RR ρ hρ π).rightAvg g
      =
    (projectionLRJointMass q RL RR ρ hρ π).rightAvg g := by
  unfold projectionFiberProductJointMass
  simpa using
    rightAvg_reindexPairEquiv
      (projectionLRJointMass q RL RR ρ hρ π)
      (projectionFiberPointEquiv (q := q) π)
      (Equiv.refl (LongCodePoint q RR))
      g

/--
The verifier's projection inner product equals the grouped-fiber pair average.
This is the product-regrouping expectation identity before adding padding.
-/
theorem longCodeProjectionInnerLR_eq_projectionFiberProductPairAvg
    {q RL RR : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin RR)
    (f : LongCodeRealFunc q RL) (g : LongCodeRealFunc q RR) :
    longCodeProjectionInnerLR
        (q := q) (RL := RL) (RR := RR) ρ π f g
      =
    (projectionFiberProductJointMass q RL RR ρ hρ π).pairProductAvg
        (fun xb => f ((projectionFiberPointEquiv (q := q) π).symm xb))
        g := by
  unfold longCodeProjectionInnerLR
  rw [← projectionLRPairAvg_eq_projectionNoiseAvg
    (q := q) (RL := RL) (RR := RR) hρ π f g]
  exact
    (projectionFiberProductJointMass_pairProductAvg_eq_projectionLRPairAvg
      (q := q) (RL := RL) (RR := RR) hρ π f g).symm

/--
For a nonempty right-coordinate prefix, the verifier's projection inner product
is the pair average under the product of native one-fiber block laws.
-/
theorem longCodeProjectionInnerLR_eq_projectionFiberNativeProductPairAvg
    {q RL N : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin (N + 1))
    (f : LongCodeRealFunc q RL) (g : LongCodeRealFunc q (N + 1)) :
    longCodeProjectionInnerLR
        (q := q) (RL := RL) (RR := N + 1) ρ π f g
      =
    (projectionFiberNativeProductJointMass q RL N ρ hρ π).pairProductAvg
        (fun xb => f ((projectionFiberPointEquiv (q := q) π).symm xb))
        g := by
  rw [longCodeProjectionInnerLR_eq_projectionFiberProductPairAvg
    (q := q) (RL := RL) (RR := N + 1) hρ π f g]
  exact
    (projectionFiberNativeProductJointMass_pairProductAvg_eq_projectionFiberProduct
      (q := q) (RL := RL) (N := N) hρ π
      (fun xb => f ((projectionFiberPointEquiv (q := q) π).symm xb)) g).symm

/--
The verifier's projection inner product is the pair average over the fixed
common padded product source, for embedded functions that ignore padding.
-/
theorem longCodeProjectionInnerLR_eq_projectionFiberCommonPaddedProductPairAvg
    {q RL N D : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (f : LongCodeRealFunc q RL) (g : LongCodeRealFunc q (N + 1)) :
    longCodeProjectionInnerLR
        (q := q) (RL := RL) (RR := N + 1) ρ π f g
      =
    (projectionFiberCommonPaddedProductJointMass q RL N D ρ hρ π hmult).pairProductAvg
        (fun xhat =>
          f ((projectionFiberPointEquiv (q := q) π).symm
            (projectionFiberCommonPaddedProductLeftCore π hmult xhat)))
        (fun yhat => g (projectionFiberCommonPaddedProductRightCore yhat)) := by
  rw [longCodeProjectionInnerLR_eq_projectionFiberNativeProductPairAvg
    (q := q) (RL := RL) (N := N) hρ π f g]
  unfold Probability.FiniteProbabilityMass.pairProductAvg
  exact
    (projectionFiberCommonPaddedProductJointMass_avg_core_eq_nativeProduct
      (q := q) (RL := RL) (N := N) (D := D) hρ π hmult
      (fun z =>
        f ((projectionFiberPointEquiv (q := q) π).symm z.1) * g z.2)).symm

end FiniteProbabilityMass

namespace ProjectionBlockInfluence

/--
Individual low-degree influence mass in a projection fiber.  This is the
right-coordinate block mass that appears after regrouping the left labels by a
projection map.
-/
def leftFiberInfluenceSum
    (q : ℕ) [NeZero q] {RL RR : ℕ} (L : ℕ)
    (π : Fin RL → Fin RR) (f : LongCodeRealFunc q RL) (j : Fin RR) : ℝ :=
  ∑ i ∈ (Finset.univ.filter fun i : Fin RL => π i = j),
    longCodeLowDegreeInfluence (q := q) (R := RL) L f i

/-- Right individual influence viewed as a one-coordinate block profile. -/
def rightInfluence
    (q : ℕ) [NeZero q] {RR : ℕ} (L : ℕ)
    (g : LongCodeRealFunc q RR) (j : Fin RR) : ℝ :=
  longCodeLowDegreeInfluence (q := q) (R := RR) L g j

/--
The block profile `A` is controlled by `C` times the individual influences: for every right
coordinate `j`, `A j ≤ C · ∑_{i ∈ π⁻¹(j)} I_i^{≤L}(f)`.
-/
def LeftBlockInfluenceControlled
    (q : ℕ) [NeZero q] {RL RR : ℕ} (L : ℕ)
    (π : Fin RL → Fin RR) (f : LongCodeRealFunc q RL)
    (A : Fin RR → ℝ) (C : ℝ) : Prop :=
  ∀ j : Fin RR,
    A j ≤ C * leftFiberInfluenceSum q L π f j

/-- Block no-common condition: `min(A j, B j) ≤ Θ` for every block `j`. -/
def BlockNoCommon
    {RR : ℕ} (A B : Fin RR → ℝ) (Θ : ℝ) : Prop :=
  ∀ j : Fin RR, min (A j) (B j) ≤ Θ

/--
Individual threshold `min(Θ, Θ / (C D))` obtained from a block threshold `Θ` and a
block-to-fiber-sum comparison constant `C`. The minimum with `Θ` makes `B_j > Θ` imply that the
corresponding individual right influence exceeds the individual threshold.
-/
def individualThresholdForBlockNoCommon (C : ℝ) (D : ℕ) (Θ : ℝ) : ℝ :=
  min Θ (Θ / (C * (D : ℝ)))

/--
Individual threshold `min(Θ / CRight, Θ / (CLeft D))` for the two-sided block comparison, where the
left block influence is at most `CLeft` times the fiber sum and the right block influence is at most
`CRight` times the right individual influence.
-/
def individualThresholdForBlockNoCommonTwoConstants
    (CLeft CRight : ℝ) (D : ℕ) (Θ : ℝ) : ℝ :=
  min (Θ / CRight) (Θ / (CLeft * (D : ℝ)))

theorem individualThresholdForBlockNoCommon_pos
    {C Θ : ℝ} {D : ℕ}
    (hC : 0 < C) (hD : 0 < D) (hΘ : 0 < Θ) :
    0 < individualThresholdForBlockNoCommon C D Θ := by
  unfold individualThresholdForBlockNoCommon
  exact lt_min hΘ (div_pos hΘ (mul_pos hC (by exact_mod_cast hD)))

theorem individualThresholdForBlockNoCommon_le_block
    (C : ℝ) (D : ℕ) (Θ : ℝ) :
    individualThresholdForBlockNoCommon C D Θ ≤ Θ := by
  unfold individualThresholdForBlockNoCommon
  exact min_le_left _ _

theorem individualThresholdForBlockNoCommonTwoConstants_pos
    {CLeft CRight Θ : ℝ} {D : ℕ}
    (hCLeft : 0 < CLeft) (hCRight : 0 < CRight)
    (hD : 0 < D) (hΘ : 0 < Θ) :
    0 < individualThresholdForBlockNoCommonTwoConstants CLeft CRight D Θ := by
  unfold individualThresholdForBlockNoCommonTwoConstants
  exact lt_min
    (div_pos hΘ hCRight)
    (div_pos hΘ (mul_pos hCLeft (by exact_mod_cast hD)))

theorem individualThresholdForBlockNoCommonTwoConstants_right_budget
    {CRight Θ : ℝ} {CLeft : ℝ} {D : ℕ}
    (hCRight : 0 < CRight) :
    CRight * individualThresholdForBlockNoCommonTwoConstants CLeft CRight D Θ
      ≤ Θ := by
  unfold individualThresholdForBlockNoCommonTwoConstants
  have hCRight_nonneg : 0 ≤ CRight := le_of_lt hCRight
  calc
    CRight * min (Θ / CRight) (Θ / (CLeft * (D : ℝ)))
        ≤ CRight * (Θ / CRight) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hCRight_nonneg
    _ = Θ := by
          field_simp [ne_of_gt hCRight]

theorem individualThresholdForBlockNoCommonTwoConstants_left_budget
    {CLeft CRight Θ : ℝ} {D : ℕ}
    (hCLeft : 0 < CLeft) (hD : 0 < D) :
    CLeft * ((D : ℝ) *
        individualThresholdForBlockNoCommonTwoConstants CLeft CRight D Θ)
      ≤ Θ := by
  unfold individualThresholdForBlockNoCommonTwoConstants
  have hscale_nonneg : 0 ≤ CLeft * (D : ℝ) :=
    mul_nonneg (le_of_lt hCLeft) (by positivity)
  calc
    CLeft * ((D : ℝ) * min (Θ / CRight) (Θ / (CLeft * (D : ℝ))))
        = (CLeft * (D : ℝ)) *
            min (Θ / CRight) (Θ / (CLeft * (D : ℝ))) := by ring
    _ ≤ (CLeft * (D : ℝ)) * (Θ / (CLeft * (D : ℝ))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hscale_nonneg
    _ = Θ := by
        have hD_ne : (D : ℝ) ≠ 0 := by
          exact_mod_cast (ne_of_gt hD)
        field_simp [mul_ne_zero (ne_of_gt hCLeft) hD_ne]

theorem blockComparison_budget_le_of_individualThresholdForBlockNoCommon
    {C Θ : ℝ} {D : ℕ}
    (hC_pos : 0 < C) (hD_pos : 0 < D) :
    C * ((D : ℝ) * individualThresholdForBlockNoCommon C D Θ) ≤ Θ := by
  unfold individualThresholdForBlockNoCommon
  have hC_nonneg : 0 ≤ C := le_of_lt hC_pos
  have hD_nonneg : 0 ≤ (D : ℝ) := by positivity
  have hscale_nonneg : 0 ≤ C * (D : ℝ) :=
    mul_nonneg hC_nonneg hD_nonneg
  calc
    C * ((D : ℝ) * min Θ (Θ / (C * (D : ℝ))))
        = (C * (D : ℝ)) * min Θ (Θ / (C * (D : ℝ))) := by ring
    _ ≤ (C * (D : ℝ)) * (Θ / (C * (D : ℝ))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hscale_nonneg
    _ = Θ := by
        have hscale_ne : C * (D : ℝ) ≠ 0 := by
          have hD_ne : (D : ℝ) ≠ 0 := by
            exact_mod_cast (ne_of_gt hD_pos)
          exact mul_ne_zero (ne_of_gt hC_pos) hD_ne
        field_simp [hscale_ne]

theorem leftFiberInfluenceSum_le_card_mul_of_fiber_forall_le
    {q : ℕ} [NeZero q] {RL RR : ℕ} {L : ℕ}
    {π : Fin RL → Fin RR} {f : LongCodeRealFunc q RL}
    {j : Fin RR} {θ : ℝ}
    (hsmall :
      ∀ i : Fin RL, π i = j →
        longCodeLowDegreeInfluence (q := q) (R := RL) L f i ≤ θ) :
    leftFiberInfluenceSum q L π f j
      ≤ ((Finset.univ.filter fun i : Fin RL => π i = j).card : ℝ) * θ := by
  classical
  unfold leftFiberInfluenceSum
  calc
    (∑ i ∈ (Finset.univ.filter fun i : Fin RL => π i = j),
        longCodeLowDegreeInfluence (q := q) (R := RL) L f i)
        ≤ ∑ _i ∈ (Finset.univ.filter fun i : Fin RL => π i = j), θ := by
          refine Finset.sum_le_sum ?_
          intro i hi
          exact hsmall i (by simpa using (Finset.mem_filter.mp hi).2)
    _ = ((Finset.univ.filter fun i : Fin RL => π i = j).card : ℝ) * θ := by
          simp [nsmul_eq_mul]

/--
If `min(I_i(f), I_{π i}(g)) ≤ θ` for every `i`, then `min(A j, B j) ≤ Θ` for every block `j`,
provided fibers have size at most `D`, `A j ≤ C ∑_{i ∈ π⁻¹(j)} I_i(f)`, `B j ≤ I_j(g)`,
`C D θ ≤ Θ` and `θ ≤ Θ`.
-/
theorem individualNoCommon_implies_projectionBlockNoCommon
    {q : ℕ} [NeZero q] {RL RR D L : ℕ}
    {π : Fin RL → Fin RR}
    {f : LongCodeRealFunc q RL} {g : LongCodeRealFunc q RR}
    {A B : Fin RR → ℝ} {C θ Θ : ℝ}
    (hC_nonneg : 0 ≤ C)
    (hθ_nonneg : 0 ≤ θ)
    (hmult :
      ∀ j : Fin RR,
        (Finset.univ.filter fun i : Fin RL => π i = j).card ≤ D)
    (hA : LeftBlockInfluenceControlled q L π f A C)
    (hB : ∀ j : Fin RR, B j ≤ rightInfluence q L g j)
    (hthreshold : C * ((D : ℝ) * θ) ≤ Θ)
    (hΘθ : θ ≤ Θ)
    (hnoCommon :
      ∀ i : Fin RL,
        min
          (longCodeLowDegreeInfluence (q := q) (R := RL) L f i)
          (longCodeLowDegreeInfluence (q := q) (R := RR) L g (π i))
          ≤ θ) :
    BlockNoCommon A B Θ := by
  classical
  intro j
  by_cases hBΘ : B j ≤ Θ
  · exact le_trans (min_le_right (A j) (B j)) hBΘ
  · have hright_gt_Θ : Θ < B j := lt_of_not_ge hBΘ
    have hright_gt_θ : θ < rightInfluence q L g j := by
      exact lt_of_le_of_lt hΘθ (lt_of_lt_of_le hright_gt_Θ (hB j))
    have hleft_small :
        ∀ i : Fin RL, π i = j →
          longCodeLowDegreeInfluence (q := q) (R := RL) L f i ≤ θ := by
      intro i hij
      have hmin := hnoCommon i
      by_cases hleft :
          longCodeLowDegreeInfluence (q := q) (R := RL) L f i ≤ θ
      · exact hleft
      · have hright_le :
            longCodeLowDegreeInfluence (q := q) (R := RR) L g (π i) ≤ θ := by
          have hleft_gt :
              θ <
                longCodeLowDegreeInfluence (q := q) (R := RL) L f i :=
            lt_of_not_ge hleft
          by_contra hright_not
          have hright_gt :
              θ <
                longCodeLowDegreeInfluence (q := q) (R := RR) L g (π i) :=
            lt_of_not_ge hright_not
          have hmin_gt :
              θ <
                min
                  (longCodeLowDegreeInfluence (q := q) (R := RL) L f i)
                  (longCodeLowDegreeInfluence (q := q) (R := RR) L g (π i)) :=
            lt_min hleft_gt hright_gt
          linarith
        have hright_same :
            rightInfluence q L g j ≤ θ := by
          simpa [rightInfluence, hij] using hright_le
        exact False.elim (not_lt_of_ge hright_same hright_gt_θ)
    have hsum :
        leftFiberInfluenceSum q L π f j ≤
          ((Finset.univ.filter fun i : Fin RL => π i = j).card : ℝ) * θ :=
      leftFiberInfluenceSum_le_card_mul_of_fiber_forall_le
        (q := q) (L := L) (π := π) (f := f) (j := j)
        hleft_small
    have hcard :
        ((Finset.univ.filter fun i : Fin RL => π i = j).card : ℝ) * θ
          ≤ (D : ℝ) * θ := by
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast hmult j) hθ_nonneg
    have hAΘ : A j ≤ Θ := by
      calc
        A j ≤ C * leftFiberInfluenceSum q L π f j := hA j
        _ ≤ C * (((Finset.univ.filter fun i : Fin RL => π i = j).card : ℝ) * θ) :=
          mul_le_mul_of_nonneg_left hsum hC_nonneg
        _ ≤ C * ((D : ℝ) * θ) :=
          mul_le_mul_of_nonneg_left hcard hC_nonneg
        _ ≤ Θ := hthreshold
    exact le_trans (min_le_left (A j) (B j)) hAΘ

/--
Two-constant version of `individualNoCommon_implies_projectionBlockNoCommon`: with
`A j ≤ CLeft ∑_{i ∈ π⁻¹(j)} I_i(f)`, `B j ≤ CRight I_j(g)`, `CLeft D θ ≤ Θ` and `CRight θ ≤ Θ`,
individual no-common at threshold `θ` implies block no-common at threshold `Θ`.
-/
theorem individualNoCommon_implies_projectionBlockNoCommon_twoConstants
    {q : ℕ} [NeZero q] {RL RR D L : ℕ}
    {π : Fin RL → Fin RR}
    {f : LongCodeRealFunc q RL} {g : LongCodeRealFunc q RR}
    {A B : Fin RR → ℝ} {CLeft CRight θ Θ : ℝ}
    (hCLeft_nonneg : 0 ≤ CLeft)
    (hCRight_pos : 0 < CRight)
    (hθ_nonneg : 0 ≤ θ)
    (hmult :
      ∀ j : Fin RR,
        (Finset.univ.filter fun i : Fin RL => π i = j).card ≤ D)
    (hA : LeftBlockInfluenceControlled q L π f A CLeft)
    (hB : ∀ j : Fin RR, B j ≤ CRight * rightInfluence q L g j)
    (hleftThreshold : CLeft * ((D : ℝ) * θ) ≤ Θ)
    (hrightThreshold : CRight * θ ≤ Θ)
    (hnoCommon :
      ∀ i : Fin RL,
        min
          (longCodeLowDegreeInfluence (q := q) (R := RL) L f i)
          (longCodeLowDegreeInfluence (q := q) (R := RR) L g (π i))
          ≤ θ) :
    BlockNoCommon A B Θ := by
  classical
  intro j
  by_cases hBΘ : B j ≤ Θ
  · exact le_trans (min_le_right (A j) (B j)) hBΘ
  · have hright_gt_Θ : Θ < B j := lt_of_not_ge hBΘ
    have hright_gt_θ : θ < rightInfluence q L g j := by
      have hΘ_lt_scaled : Θ < CRight * rightInfluence q L g j :=
        lt_of_lt_of_le hright_gt_Θ (hB j)
      have hθ_lt_scaled : CRight * θ < CRight * rightInfluence q L g j :=
        lt_of_le_of_lt hrightThreshold hΘ_lt_scaled
      nlinarith
    have hleft_small :
        ∀ i : Fin RL, π i = j →
          longCodeLowDegreeInfluence (q := q) (R := RL) L f i ≤ θ := by
      intro i hij
      have hmin := hnoCommon i
      by_cases hleft :
          longCodeLowDegreeInfluence (q := q) (R := RL) L f i ≤ θ
      · exact hleft
      · have hright_le :
            longCodeLowDegreeInfluence (q := q) (R := RR) L g (π i) ≤ θ := by
          have hleft_gt :
              θ <
                longCodeLowDegreeInfluence (q := q) (R := RL) L f i :=
            lt_of_not_ge hleft
          by_contra hright_not
          have hright_gt :
              θ <
                longCodeLowDegreeInfluence (q := q) (R := RR) L g (π i) :=
            lt_of_not_ge hright_not
          have hmin_gt :
              θ <
                min
                  (longCodeLowDegreeInfluence (q := q) (R := RL) L f i)
                  (longCodeLowDegreeInfluence (q := q) (R := RR) L g (π i)) :=
            lt_min hleft_gt hright_gt
          linarith
        have hright_same :
            rightInfluence q L g j ≤ θ := by
          simpa [rightInfluence, hij] using hright_le
        exact False.elim (not_lt_of_ge hright_same hright_gt_θ)
    have hsum :
        leftFiberInfluenceSum q L π f j ≤
          ((Finset.univ.filter fun i : Fin RL => π i = j).card : ℝ) * θ :=
      leftFiberInfluenceSum_le_card_mul_of_fiber_forall_le
        (q := q) (L := L) (π := π) (f := f) (j := j)
        hleft_small
    have hcard :
        ((Finset.univ.filter fun i : Fin RL => π i = j).card : ℝ) * θ
          ≤ (D : ℝ) * θ := by
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast hmult j) hθ_nonneg
    have hAΘ : A j ≤ Θ := by
      calc
        A j ≤ CLeft * leftFiberInfluenceSum q L π f j := hA j
        _ ≤ CLeft * (((Finset.univ.filter fun i : Fin RL => π i = j).card : ℝ) * θ) :=
          mul_le_mul_of_nonneg_left hsum hCLeft_nonneg
        _ ≤ CLeft * ((D : ℝ) * θ) :=
          mul_le_mul_of_nonneg_left hcard hCLeft_nonneg
        _ ≤ Θ := hleftThreshold
    exact le_trans (min_le_left (A j) (B j)) hAΘ

/--
`individualNoCommon_implies_projectionBlockNoCommon` at the threshold
`θ = individualThresholdForBlockNoCommon C D Θ`: if the left block influence is at most `C` times
the fiber sum, the right block influence is at most the right individual influence, and every fiber
has at most `D` left coordinates, then individual no-common at `θ` implies block no-common at `Θ`.
-/
theorem individualNoCommon_implies_projectionBlockNoCommon_with_threshold
    {q : ℕ} [NeZero q] {RL RR D L : ℕ}
    {π : Fin RL → Fin RR}
    {f : LongCodeRealFunc q RL} {g : LongCodeRealFunc q RR}
    {A B : Fin RR → ℝ} {C Θ : ℝ}
    (hC_pos : 0 < C)
    (hD_pos : 0 < D)
    (hΘ_pos : 0 < Θ)
    (hmult :
      ∀ j : Fin RR,
        (Finset.univ.filter fun i : Fin RL => π i = j).card ≤ D)
    (hA : LeftBlockInfluenceControlled q L π f A C)
    (hB : ∀ j : Fin RR, B j ≤ rightInfluence q L g j)
    (hnoCommon :
      ∀ i : Fin RL,
        min
          (longCodeLowDegreeInfluence (q := q) (R := RL) L f i)
          (longCodeLowDegreeInfluence (q := q) (R := RR) L g (π i))
          ≤ individualThresholdForBlockNoCommon C D Θ) :
    BlockNoCommon A B Θ := by
  exact individualNoCommon_implies_projectionBlockNoCommon
    (q := q) (RL := RL) (RR := RR) (D := D) (L := L)
    (π := π) (f := f) (g := g) (A := A) (B := B)
    (C := C) (θ := individualThresholdForBlockNoCommon C D Θ) (Θ := Θ)
    (le_of_lt hC_pos)
    (le_of_lt (individualThresholdForBlockNoCommon_pos hC_pos hD_pos hΘ_pos))
    hmult hA hB
    (blockComparison_budget_le_of_individualThresholdForBlockNoCommon
      hC_pos hD_pos)
    (individualThresholdForBlockNoCommon_le_block C D Θ)
    hnoCommon

/--
`individualNoCommon_implies_projectionBlockNoCommon_twoConstants` at the threshold
`individualThresholdForBlockNoCommonTwoConstants CLeft CRight D Θ`.
-/
theorem individualNoCommon_implies_projectionBlockNoCommon_with_twoConstant_threshold
    {q : ℕ} [NeZero q] {RL RR D L : ℕ}
    {π : Fin RL → Fin RR}
    {f : LongCodeRealFunc q RL} {g : LongCodeRealFunc q RR}
    {A B : Fin RR → ℝ} {CLeft CRight Θ : ℝ}
    (hCLeft_pos : 0 < CLeft)
    (hCRight_pos : 0 < CRight)
    (hD_pos : 0 < D)
    (hΘ_pos : 0 < Θ)
    (hmult :
      ∀ j : Fin RR,
        (Finset.univ.filter fun i : Fin RL => π i = j).card ≤ D)
    (hA : LeftBlockInfluenceControlled q L π f A CLeft)
    (hB : ∀ j : Fin RR, B j ≤ CRight * rightInfluence q L g j)
    (hnoCommon :
      ∀ i : Fin RL,
        min
          (longCodeLowDegreeInfluence (q := q) (R := RL) L f i)
          (longCodeLowDegreeInfluence (q := q) (R := RR) L g (π i))
          ≤ individualThresholdForBlockNoCommonTwoConstants CLeft CRight D Θ) :
    BlockNoCommon A B Θ := by
  exact individualNoCommon_implies_projectionBlockNoCommon_twoConstants
    (q := q) (RL := RL) (RR := RR) (D := D) (L := L)
    (π := π) (f := f) (g := g) (A := A) (B := B)
    (CLeft := CLeft) (CRight := CRight)
    (θ := individualThresholdForBlockNoCommonTwoConstants CLeft CRight D Θ)
    (Θ := Θ)
    (le_of_lt hCLeft_pos)
    hCRight_pos
    (le_of_lt
      (individualThresholdForBlockNoCommonTwoConstants_pos
        hCLeft_pos hCRight_pos hD_pos hΘ_pos))
    hmult hA hB
    (individualThresholdForBlockNoCommonTwoConstants_left_budget
      hCLeft_pos hD_pos)
    (individualThresholdForBlockNoCommonTwoConstants_right_budget
      hCRight_pos)
    hnoCommon

end ProjectionBlockInfluence

end

end Invariance.Mossel
