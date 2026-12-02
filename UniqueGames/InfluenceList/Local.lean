import UniqueGames.InfluenceList.Basic
import UniqueGames.LongCode.Averaging
import Gaussian.Borell.CrossReduction

/-!
# Local statements for one edge of the composed long-code test

This file defines the two-endpoint objects of influence-list soundness (score lists,
compatibility along a permutation edge, and the local theorem statements) independently of any
particular verifier.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- Transport every fiber in a partition by a coordinate permutation. -/
def longCodeTransportPartition
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R))
    (h : LongCodeInfluencePartition q R) : LongCodeInfluencePartition q R :=
  fun a => longCodePermuteRealFunc (q := q) (R := R) π (h a)

/-- Transport preserves pointwise nonnegativity. -/
theorem longCodeTransportPartition_nonneg
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R))
    {h : LongCodeInfluencePartition q R}
    (hnonneg : LongCodeInfluencePartitionNonneg h) :
    LongCodeInfluencePartitionNonneg
      (longCodeTransportPartition (q := q) (R := R) π h) := by
  intro a x
  exact hnonneg a (longCodePermutePoint (q := q) (R := R) π x)

/-- Transport preserves the pointwise partition-of-one property. -/
theorem longCodeTransportPartition_sumsToOne
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R))
    {h : LongCodeInfluencePartition q R}
    (hsum : LongCodeInfluencePartitionSumsToOne h) :
    LongCodeInfluencePartitionSumsToOne
      (longCodeTransportPartition (q := q) (R := R) π h) := by
  intro x
  exact hsum (longCodePermutePoint (q := q) (R := R) π x)

/-- Transport preserves balanced fiber means. -/
theorem longCodeTransportPartition_balanced
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R))
    {h : LongCodeInfluencePartition q R}
    (hbalanced : LongCodeInfluencePartitionBalanced h) :
    LongCodeInfluencePartitionBalanced
      (longCodeTransportPartition (q := q) (R := R) π h) := by
  intro a
  unfold longCodeTransportPartition longCodePermuteRealFunc longCodeMean
  rw [avg_longCodePermute_eq (q := q) (R := R) π (h a)]
  exact hbalanced a

/-- Cross acceptance of two q-ary partition families. -/
def longCodePartitionCrossAcceptance
    {q R : ℕ} [NeZero q] (ρ : ℝ)
    (h0 h1 : LongCodeInfluencePartition q R) : ℝ :=
  ∑ a : LongCodeValue q,
    longCodeInner (q := q) (R := R) (h0 a)
      (longCodeNoise (q := q) (R := R) ρ (h1 a))

/-- Cross acceptance after transporting the right endpoint by an edge permutation. -/
def longCodeTransportedPartitionCrossAcceptance
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R)) (ρ : ℝ)
    (h0 h1 : LongCodeInfluencePartition q R) : ℝ :=
  longCodePartitionCrossAcceptance (q := q) (R := R) ρ h0
    (longCodeTransportPartition (q := q) (R := R) π h1)

/-- Cross acceptance is nonnegative for partition families and `rho ∈ [0,1]`. -/
theorem longCodePartitionCrossAcceptance_nonneg
    {q R : ℕ} [NeZero q] {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    {h0 h1 : LongCodeInfluencePartition q R}
    (h0non : LongCodeInfluencePartitionNonneg h0)
    (h1non : LongCodeInfluencePartitionNonneg h1) :
    0 ≤ longCodePartitionCrossAcceptance (q := q) (R := R) ρ h0 h1 := by
  unfold longCodePartitionCrossAcceptance longCodeInner longCodeNoise
  exact Finset.sum_nonneg fun a _ha =>
    Probability.avg_nonneg fun x =>
      mul_nonneg (h0non a x) <|
        Finset.sum_nonneg fun y _hy =>
          mul_nonneg (longCodeKernel_nonneg_of_unitInterval hρ x y) (h1non a y)

/-- Cross acceptance is at most one for partition families and `rho ∈ [0,1]`. -/
theorem longCodePartitionCrossAcceptance_le_one
    {q R : ℕ} [NeZero q] {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    {h0 h1 : LongCodeInfluencePartition q R}
    (h0non : LongCodeInfluencePartitionNonneg h0)
    (h1non : LongCodeInfluencePartitionNonneg h1)
    (h0sum : LongCodeInfluencePartitionSumsToOne h0)
    (h1sum : LongCodeInfluencePartitionSumsToOne h1) :
    longCodePartitionCrossAcceptance (q := q) (R := R) ρ h0 h1 ≤ 1 := by
  unfold longCodePartitionCrossAcceptance longCodeInner longCodeNoise
  calc
    ∑ a : LongCodeValue q,
        Probability.avg (fun x : LongCodePoint q R =>
          h0 a x *
            ∑ y : LongCodePoint q R,
              longCodeKernel (q := q) (R := R) ρ x y * h1 a y)
        =
      Probability.avg (fun x : LongCodePoint q R =>
        ∑ a : LongCodeValue q,
          h0 a x *
            ∑ y : LongCodePoint q R,
              longCodeKernel (q := q) (R := R) ρ x y * h1 a y) := by
        simpa using
          (sum_avg_eq_avg_sum
            (f := fun a (x : LongCodePoint q R) =>
              h0 a x *
                ∑ y : LongCodePoint q R,
                  longCodeKernel (q := q) (R := R) ρ x y * h1 a y))
    _ =
      Probability.avg (fun x : LongCodePoint q R =>
        ∑ y : LongCodePoint q R,
          longCodeKernel (q := q) (R := R) ρ x y *
            ∑ a : LongCodeValue q, h0 a x * h1 a y) := by
        apply avg_congr
        intro x
        calc
          ∑ a : LongCodeValue q,
              h0 a x *
                ∑ y : LongCodePoint q R,
                  longCodeKernel (q := q) (R := R) ρ x y * h1 a y
            =
          ∑ a : LongCodeValue q,
              ∑ y : LongCodePoint q R,
                h0 a x * (longCodeKernel (q := q) (R := R) ρ x y * h1 a y) := by
            refine Finset.sum_congr rfl ?_
            intro a _ha
            rw [Finset.mul_sum]
          _ =
          ∑ a : LongCodeValue q,
              ∑ y : LongCodePoint q R,
                longCodeKernel (q := q) (R := R) ρ x y * (h0 a x * h1 a y) := by
            refine Finset.sum_congr rfl ?_
            intro a _ha
            refine Finset.sum_congr rfl ?_
            intro y _hy
            ring
          _ =
          ∑ y : LongCodePoint q R,
              ∑ a : LongCodeValue q,
                longCodeKernel (q := q) (R := R) ρ x y * (h0 a x * h1 a y) := by
            rw [Finset.sum_comm]
          _ =
          ∑ y : LongCodePoint q R,
            longCodeKernel (q := q) (R := R) ρ x y *
              ∑ a : LongCodeValue q, h0 a x * h1 a y := by
            refine Finset.sum_congr rfl ?_
            intro y _hy
            rw [← Finset.mul_sum]
    _ ≤ Probability.avg (fun x : LongCodePoint q R =>
        ∑ y : LongCodePoint q R,
          longCodeKernel (q := q) (R := R) ρ x y * 1) := by
        unfold Probability.avg
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        refine Finset.sum_le_sum ?_
        intro x _hx
        refine Finset.sum_le_sum ?_
        intro y _hy
        exact mul_le_mul_of_nonneg_left
          (sum_LongCodeInfluencePartition_mul_le_one h0non h0sum h1non h1sum x y)
          (longCodeKernel_nonneg_of_unitInterval hρ x y)
    _ = 1 := by
        calc
          Probability.avg (fun x : LongCodePoint q R =>
              ∑ y : LongCodePoint q R,
                longCodeKernel (q := q) (R := R) ρ x y * 1)
              =
            Probability.avg (fun _ : LongCodePoint q R => (1 : ℝ)) := by
              apply avg_congr
              intro x
              simp [sum_longCodeKernel_eq_one]
          _ = 1 := by
              simpa using (avg_const (α := LongCodePoint q R) (c := (1 : ℝ)))

/-- Transported cross acceptance is nonnegative for `rho ∈ [0,1]`. -/
theorem longCodeTransportedPartitionCrossAcceptance_nonneg
    {q R : ℕ} [NeZero q] {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Equiv.Perm (Fin R))
    {h0 h1 : LongCodeInfluencePartition q R}
    (h0non : LongCodeInfluencePartitionNonneg h0)
    (h1non : LongCodeInfluencePartitionNonneg h1) :
    0 ≤ longCodeTransportedPartitionCrossAcceptance
      (q := q) (R := R) π ρ h0 h1 := by
  exact longCodePartitionCrossAcceptance_nonneg
    (q := q) (R := R) hρ h0non
    (longCodeTransportPartition_nonneg (q := q) (R := R) π h1non)

/-- Transported cross acceptance is at most one for `rho ∈ [0,1]`. -/
theorem longCodeTransportedPartitionCrossAcceptance_le_one
    {q R : ℕ} [NeZero q] {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Equiv.Perm (Fin R))
    {h0 h1 : LongCodeInfluencePartition q R}
    (h0non : LongCodeInfluencePartitionNonneg h0)
    (h1non : LongCodeInfluencePartitionNonneg h1)
    (h0sum : LongCodeInfluencePartitionSumsToOne h0)
    (h1sum : LongCodeInfluencePartitionSumsToOne h1) :
    longCodeTransportedPartitionCrossAcceptance
      (q := q) (R := R) π ρ h0 h1 ≤ 1 := by
  exact longCodePartitionCrossAcceptance_le_one
    (q := q) (R := R) hρ h0non
    (longCodeTransportPartition_nonneg (q := q) (R := R) π h1non)
    h0sum
    (longCodeTransportPartition_sumsToOne (q := q) (R := R) π h1sum)

/-- Product/overlap of endpoint scores along a permutation edge. -/
def longCodeInfluenceScoreOverlap
    {q R : ℕ} [NeZero q] (L : ℕ) (π : Equiv.Perm (Fin R))
    (h0 h1 : LongCodeInfluencePartition q R) : ℝ :=
  ∑ i : Fin R,
    longCodeInfluenceScore (q := q) (R := R) L h0 i *
      longCodeInfluenceScore (q := q) (R := R) L h1 (π i)

/-- Score-overlap nonnegativity. -/
theorem longCodeInfluenceScoreOverlap_nonneg
    {q R : ℕ} [NeZero q] (L : ℕ) (π : Equiv.Perm (Fin R))
    (h0 h1 : LongCodeInfluencePartition q R) :
    0 ≤ longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1 := by
  unfold longCodeInfluenceScoreOverlap
  exact Finset.sum_nonneg fun i _hi =>
    mul_nonneg
      (longCodeInfluenceScore_nonneg (q := q) (R := R) L h0 i)
      (longCodeInfluenceScore_nonneg (q := q) (R := R) L h1 (π i))

/-- Compatibility of two threshold score lists along a permutation edge. -/
def longCodeScoreListsCompatible
    {q R : ℕ} [NeZero q] (L : ℕ) (θ : ℝ) (π : Equiv.Perm (Fin R))
    (h0 h1 : LongCodeInfluencePartition q R) : Prop :=
  ∃ i : Fin R,
    i ∈ longCodeInfluenceScoreList (q := q) (R := R) L θ h0 ∧
      π i ∈ longCodeInfluenceScoreList (q := q) (R := R) L θ h1

/--
No-common-influence predicate for a transported pair of endpoints.

For every original left coordinate and answer fiber, at least one endpoint has
small low-degree influence along the compatible transported coordinate.
-/
def LongCodeNoCommonInfluence
    {q R : ℕ} [NeZero q] (L : ℕ) (θ : ℝ) (π : Equiv.Perm (Fin R))
    (h0 h1 : LongCodeInfluencePartition q R) : Prop :=
  ∀ i : Fin R, ∀ a : LongCodeValue q,
    min
      (longCodeLowDegreeInfluence (q := q) (R := R) L (h0 a) i)
      (longCodeLowDegreeInfluence (q := q) (R := R) L (h1 a) (π i))
        ≤ θ

/-- Decidable compatibility for finite score lists. -/
instance instDecidable_longCodeScoreListsCompatible
    {q R : ℕ} [NeZero q] (L : ℕ) (θ : ℝ) (π : Equiv.Perm (Fin R))
    (h0 h1 : LongCodeInfluencePartition q R) :
    Decidable (longCodeScoreListsCompatible (q := q) (R := R) L θ π h0 h1) := by
  classical
  unfold longCodeScoreListsCompatible
  infer_instance

/-- No compatible score-list pair forces a score-level disjunction at every coordinate. -/
theorem score_disjoint_or_of_not_compatible
    {q R : ℕ} [NeZero q] (L : ℕ) {θ : ℝ}
    (π : Equiv.Perm (Fin R))
    (h0 h1 : LongCodeInfluencePartition q R)
    (hno :
      ¬ longCodeScoreListsCompatible (q := q) (R := R) L θ π h0 h1)
    (i : Fin R) :
    longCodeInfluenceScore (q := q) (R := R) L h0 i < θ ∨
      longCodeInfluenceScore (q := q) (R := R) L h1 (π i) < θ := by
  classical
  by_cases h0big : θ ≤ longCodeInfluenceScore (q := q) (R := R) L h0 i
  · right
    by_contra h1not
    have h1big : θ ≤ longCodeInfluenceScore (q := q) (R := R) L h1 (π i) :=
      not_lt.mp h1not
    apply hno
    refine ⟨i, ?_, ?_⟩
    · simp [longCodeInfluenceScoreList, h0big]
    · simp [longCodeInfluenceScoreList, h1big]
  · left
    exact not_le.mp h0big

/-- No compatible score-list pair implies the no-common-influence condition. -/
theorem noCommonInfluence_of_not_compatible
    {q R : ℕ} [NeZero q] (L : ℕ) {θ : ℝ}
    (π : Equiv.Perm (Fin R))
    (h0 h1 : LongCodeInfluencePartition q R)
    (hno :
      ¬ longCodeScoreListsCompatible (q := q) (R := R) L θ π h0 h1) :
    LongCodeNoCommonInfluence (q := q) (R := R) L θ π h0 h1 := by
  intro i a
  rcases score_disjoint_or_of_not_compatible
      (q := q) (R := R) L π h0 h1 hno i with hsmall0 | hsmall1
  · calc
      min
          (longCodeLowDegreeInfluence (q := q) (R := R) L (h0 a) i)
          (longCodeLowDegreeInfluence (q := q) (R := R) L (h1 a) (π i))
          ≤ longCodeLowDegreeInfluence (q := q) (R := R) L (h0 a) i := by
            exact min_le_left _ _
      _ ≤ longCodeInfluenceScore (q := q) (R := R) L h0 i :=
            longCodeLowDegreeInfluence_le_score (q := q) (R := R) L h0 a i
      _ ≤ θ := by
            exact le_of_lt hsmall0
  · calc
      min
          (longCodeLowDegreeInfluence (q := q) (R := R) L (h0 a) i)
          (longCodeLowDegreeInfluence (q := q) (R := R) L (h1 a) (π i))
          ≤ longCodeLowDegreeInfluence (q := q) (R := R) L (h1 a) (π i) := by
            exact min_le_right _ _
      _ ≤ longCodeInfluenceScore (q := q) (R := R) L h1 (π i) :=
            longCodeLowDegreeInfluence_le_score (q := q) (R := R) L h1 a (π i)
      _ ≤ θ := by
            exact le_of_lt hsmall1

/--
No compatible score-list pair makes the raw product score overlap small.

This is the finite algebraic thresholding step for the score-sum version.
-/
theorem longCodeInfluenceScoreOverlap_le_two_mul_mass_mul_threshold_of_no_compatible
    {q R : ℕ} [NeZero q] (L : ℕ) {θ B0 B1 : ℝ}
    (hθ : 0 < θ) (π : Equiv.Perm (Fin R))
    (h0 h1 : LongCodeInfluencePartition q R)
    (hmass0 :
      (∑ i : Fin R, longCodeInfluenceScore (q := q) (R := R) L h0 i) ≤ B0)
    (hmass1 :
      (∑ i : Fin R, longCodeInfluenceScore (q := q) (R := R) L h1 i) ≤ B1)
    (hno :
      ¬ longCodeScoreListsCompatible (q := q) (R := R) L θ π h0 h1) :
    longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1
      ≤ θ * B0 + θ * B1 := by
  classical
  let score0 : Fin R → ℝ :=
    fun i => longCodeInfluenceScore (q := q) (R := R) L h0 i
  let score1 : Fin R → ℝ :=
    fun i => longCodeInfluenceScore (q := q) (R := R) L h1 i
  have hpoint : ∀ i : Fin R,
      score0 i * score1 (π i) ≤ θ * score1 (π i) + θ * score0 i := by
    intro i
    have hs0 : 0 ≤ score0 i :=
      longCodeInfluenceScore_nonneg (q := q) (R := R) L h0 i
    have hs1 : 0 ≤ score1 (π i) :=
      longCodeInfluenceScore_nonneg (q := q) (R := R) L h1 (π i)
    by_cases h0big : θ ≤ score0 i
    · have h1not : ¬ θ ≤ score1 (π i) := by
        intro h1big
        apply hno
        refine ⟨i, ?_, ?_⟩
        · simp [longCodeInfluenceScoreList, score0, h0big]
        · simp [longCodeInfluenceScoreList, score1, h1big]
      have hs1le : score1 (π i) ≤ θ := le_of_not_ge h1not
      have hprod_le : score0 i * score1 (π i) ≤ score0 i * θ :=
        mul_le_mul_of_nonneg_left hs1le hs0
      have hextra : 0 ≤ θ * score1 (π i) := mul_nonneg (le_of_lt hθ) hs1
      nlinarith
    · have hs0le : score0 i ≤ θ := le_of_not_ge h0big
      have hprod_le : score0 i * score1 (π i) ≤ θ * score1 (π i) :=
        mul_le_mul_of_nonneg_right hs0le hs1
      have hextra : 0 ≤ θ * score0 i := mul_nonneg (le_of_lt hθ) hs0
      nlinarith
  have hsum_point :
      (∑ i : Fin R, score0 i * score1 (π i))
        ≤
      ∑ i : Fin R, (θ * score1 (π i) + θ * score0 i) := by
    exact Finset.sum_le_sum fun i _hi => hpoint i
  have hsum_rewrite :
      (∑ i : Fin R, (θ * score1 (π i) + θ * score0 i))
        =
      θ * (∑ i : Fin R, score1 (π i)) +
        θ * (∑ i : Fin R, score0 i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hperm :
      (∑ i : Fin R, score1 (π i)) = ∑ i : Fin R, score1 i := by
    simpa using (Equiv.sum_comp π (fun i : Fin R => score1 i))
  have hmass0' : (∑ i : Fin R, score0 i) ≤ B0 := by
    simpa [score0] using hmass0
  have hmass1' : (∑ i : Fin R, score1 i) ≤ B1 := by
    simpa [score1] using hmass1
  unfold longCodeInfluenceScoreOverlap
  change (∑ i : Fin R, score0 i * score1 (π i)) ≤ θ * B0 + θ * B1
  calc
    (∑ i : Fin R, score0 i * score1 (π i))
        ≤ ∑ i : Fin R, (θ * score1 (π i) + θ * score0 i) := hsum_point
    _ = θ * (∑ i : Fin R, score1 (π i)) +
          θ * (∑ i : Fin R, score0 i) := hsum_rewrite
    _ = θ * (∑ i : Fin R, score1 i) +
          θ * (∑ i : Fin R, score0 i) := by rw [hperm]
    _ ≤ θ * B0 + θ * B1 := by
          nlinarith [hmass0', hmass1', le_of_lt hθ]

/--
Product-influence local bound: for all balanced nonnegative q-ary partitions `h0, h1` summing to
one and every permutation `π`, the transported cross acceptance is at most
`σ + Λ * longCodeInfluenceScoreOverlap L π h0 h1`.

This is the local analytic statement: cross acceptance is controlled by a Borell (Gaussian)
benchmark `σ` plus the transported product-score overlap.
-/
def LongCodeProductInfluenceLocalBound
    (q : ℕ) [NeZero q] (ρ σ Λ : ℝ) (L : ℕ) : Prop :=
  ∀ {R : ℕ} [NeZero R],
    ∀ (π : Equiv.Perm (Fin R))
      (h0 h1 : LongCodeInfluencePartition q R),
      LongCodeInfluencePartitionNonneg h0 →
      LongCodeInfluencePartitionNonneg h1 →
      LongCodeInfluencePartitionSumsToOne h0 →
      LongCodeInfluencePartitionSumsToOne h1 →
      LongCodeInfluencePartitionBalanced h0 →
      LongCodeInfluencePartitionBalanced h1 →
        longCodeTransportedPartitionCrossAcceptance (q := q) (R := R) π ρ h0 h1
          ≤
        σ + Λ * longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1

/--
Thresholded local list soundness: for all balanced nonnegative q-ary partitions summing to one,
the transported cross acceptance is at most `τ` when the threshold-`θ` score lists are not
compatible along `π`, and at most `τ + (1 - τ) = 1` when they are.

This is the pointwise edge inequality that is averaged against outer list soundness.
-/
def LongCodeInfluenceListLocalSoundness
    (q : ℕ) [NeZero q] (ρ τ : ℝ) (L : ℕ) (θ : ℝ) : Prop :=
  ∀ {R : ℕ} [NeZero R],
    ∀ (π : Equiv.Perm (Fin R))
      (h0 h1 : LongCodeInfluencePartition q R),
      LongCodeInfluencePartitionNonneg h0 →
      LongCodeInfluencePartitionNonneg h1 →
      LongCodeInfluencePartitionSumsToOne h0 →
      LongCodeInfluencePartitionSumsToOne h1 →
      LongCodeInfluencePartitionBalanced h0 →
      LongCodeInfluencePartitionBalanced h1 →
        longCodeTransportedPartitionCrossAcceptance (q := q) (R := R) π ρ h0 h1
          ≤
        τ + (1 - τ) *
          (if longCodeScoreListsCompatible (q := q) (R := R) L θ π h0 h1
           then 1 else 0)

/--
A product-overlap theorem implies thresholded local list soundness once the score
mass and parameter budget are supplied.
-/
theorem influenceListLocalSoundness_of_productInfluence
    {q : ℕ} [NeZero q] {ρ σ Λ θ τ : ℝ} {L : ℕ}
    (hprod : LongCodeProductInfluenceLocalBound q ρ σ Λ L)
    (hlocal_le_one :
      ∀ {R : ℕ} [NeZero R],
        ∀ (π : Equiv.Perm (Fin R))
          (h0 h1 : LongCodeInfluencePartition q R),
          LongCodeInfluencePartitionNonneg h0 →
          LongCodeInfluencePartitionNonneg h1 →
          LongCodeInfluencePartitionSumsToOne h0 →
          LongCodeInfluencePartitionSumsToOne h1 →
          LongCodeInfluencePartitionBalanced h0 →
          LongCodeInfluencePartitionBalanced h1 →
            longCodeTransportedPartitionCrossAcceptance (q := q) (R := R) π ρ h0 h1 ≤ 1)
    (hθ : 0 < θ)
    (hΛ_nonneg : 0 ≤ Λ)
    (hτ : σ + Λ * (θ * ((L : ℝ) * (1 - 1 / q)) +
        θ * ((L : ℝ) * (1 - 1 / q))) ≤ τ) :
    LongCodeInfluenceListLocalSoundness q ρ τ L θ := by
  classical
  intro R _instR π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
  by_cases hcompat :
      longCodeScoreListsCompatible (q := q) (R := R) L θ π h0 h1
  · rw [ite_eq_left hcompat]
    have hle_one :=
      hlocal_le_one π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
    nlinarith
  · rw [ite_eq_right hcompat]
    have hprod_bound :=
      hprod π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
    have hmass0 :=
      sum_longCodeInfluenceScore_le_of_partition
        (q := q) (R := R) L h0non h0sum h0bal
    have hmass1 :=
      sum_longCodeInfluenceScore_le_of_partition
        (q := q) (R := R) L h1non h1sum h1bal
    have hoverlap :=
      longCodeInfluenceScoreOverlap_le_two_mul_mass_mul_threshold_of_no_compatible
        (q := q) (R := R) L hθ π h0 h1 hmass0 hmass1 hcompat
    have hmul :
        Λ * longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1
          ≤
        Λ * (θ * ((L : ℝ) * (1 - 1 / q)) +
          θ * ((L : ℝ) * (1 - 1 / q))) := by
      exact mul_le_mul_of_nonneg_left hoverlap hΛ_nonneg
    nlinarith

/--
Product-influence local soundness implies thresholded list soundness with the
standard partition range bound supplying the compatible-case `≤ 1` proof.
-/
theorem influenceListLocalSoundness_of_productInfluence_unitInterval
    {q : ℕ} [NeZero q] {ρ σ Λ θ τ : ℝ} {L : ℕ}
    (hprod : LongCodeProductInfluenceLocalBound q ρ σ Λ L)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hθ : 0 < θ)
    (hΛ_nonneg : 0 ≤ Λ)
    (hτ : σ + Λ * (θ * ((L : ℝ) * (1 - 1 / q)) +
        θ * ((L : ℝ) * (1 - 1 / q))) ≤ τ) :
    LongCodeInfluenceListLocalSoundness q ρ τ L θ := by
  exact influenceListLocalSoundness_of_productInfluence
    (q := q) (ρ := ρ) (σ := σ) (Λ := Λ) (θ := θ) (τ := τ) (L := L)
    hprod
    (hlocal_le_one := by
      intro R _instR π h0 h1 h0non h1non h0sum h1sum _h0bal _h1bal
      exact longCodeTransportedPartitionCrossAcceptance_le_one
        (q := q) (R := R) hρ π h0non h1non h0sum h1sum)
    hθ hΛ_nonneg hτ

end

end
end UniqueGames
