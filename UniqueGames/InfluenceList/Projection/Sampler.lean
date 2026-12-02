import UniqueGames.InfluenceList.Projection.Outer
import UniqueGames.InfluenceList.Verifier

/-!
# The q-ary long-code test on a projection edge

This file defines the long-code test on an edge of a `BoundedMultiplicityProjectionOuter`
instance, which extends the long-code test from permutation constraints to projection
constraints. For an edge projection `π : Fin R → Fin R`, the right query `y` is uniform and each
left coordinate `xᵢ` is a `ρ`-correlated copy of `y (π i)`; the test accepts when the two tables
agree. The file proves that the edge acceptance of q-ary partitions lies in `[0, 1]` for
`ρ ∈ [0, 1]`, that for fibre partitions of tables it is the test's acceptance probability, and
completeness: dictators of a labelling are accepted on each satisfied edge with probability
`ρ + (1 - ρ) / q` (`dictator_foldedProjectionInnerValue_ge`).
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The left point `i ↦ y (π i)` obtained from the right query `y` by pulling back along `π`. -/
def longCodeProjectionCenter
    {q R : ℕ} [NeZero q] (π : Fin R → Fin R)
    (y : LongCodePoint q R) : LongCodePoint q R :=
  fun i => y (π i)

/--
The probability of the left query `x` given the right query `y`: each coordinate `xᵢ` is a
`ρ`-correlated copy of `y (π i)`, independently over `i`.
-/
def longCodeProjectionKernel
    {q R : ℕ} [NeZero q] (ρ : ℝ) (π : Fin R → Fin R)
    (x y : LongCodePoint q R) : ℝ :=
  longCodeKernel (q := q) (R := R) ρ
    (longCodeProjectionCenter (q := q) (R := R) π y) x

/-- The projection kernel is stochastic in the sampled left query. -/
theorem sum_longCodeProjectionKernel_eq_one
    {q R : ℕ} [NeZero q] (ρ : ℝ) (π : Fin R → Fin R)
    (y : LongCodePoint q R) :
    ∑ x : LongCodePoint q R,
      longCodeProjectionKernel (q := q) (R := R) ρ π x y = 1 := by
  simpa [longCodeProjectionKernel] using
    sum_longCodeKernel_eq_one (q := q) (R := R) ρ
      (longCodeProjectionCenter (q := q) (R := R) π y)

/-- Projection kernels are nonnegative for `ρ ∈ [0,1]`. -/
theorem longCodeProjectionKernel_nonneg_of_unitInterval
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin R → Fin R) (x y : LongCodePoint q R) :
    0 ≤ longCodeProjectionKernel (q := q) (R := R) ρ π x y := by
  exact longCodeKernel_nonneg_of_unitInterval (q := q) (R := R) hρ
    (longCodeProjectionCenter (q := q) (R := R) π y) x

/-- One-coordinate marginal of the projection kernel. -/
theorem sum_longCodeProjectionKernel_mul_singleFiber
    {q R : ℕ} [NeZero q] (ρ : ℝ) (π : Fin R → Fin R)
    (y : LongCodePoint q R) (i : Fin R) (a : LongCodeValue q) :
    ∑ x : LongCodePoint q R,
      longCodeProjectionKernel (q := q) (R := R) ρ π x y *
        (if x i = a then 1 else 0 : ℝ)
      =
    longCodeCoordKernel (q := q) ρ (y (π i)) a := by
  simpa [longCodeProjectionKernel, longCodeProjectionCenter] using
    sum_longCodeKernel_mul_singleFiber (q := q) (R := R) ρ
      (longCodeProjectionCenter (q := q) (R := R) π y) i a

/-- The noise operator of the edge, taking a left function `h` to the right function
`y ↦ 𝔼[h(x) | y]` under `longCodeProjectionKernel`. -/
def longCodeProjectionNoise
    {q R : ℕ} [NeZero q] (ρ : ℝ) (π : Fin R → Fin R)
    (h : LongCodeRealFunc q R) : LongCodeRealFunc q R :=
  fun y => ∑ x : LongCodePoint q R,
    longCodeProjectionKernel (q := q) (R := R) ρ π x y * h x

/-- The edge acceptance of two q-ary partitions: `∑ₐ 𝔼_y [(T h0 a)(y) · h1 a y]`, with
`T = longCodeProjectionNoise ρ π`. -/
def longCodeProjectionPartitionCrossAcceptance
    {q R : ℕ} [NeZero q] (ρ : ℝ) (π : Fin R → Fin R)
    (h0 h1 : LongCodeInfluencePartition q R) : ℝ :=
  ∑ a : LongCodeValue q,
    Probability.avg (fun y : LongCodePoint q R =>
      longCodeProjectionNoise (q := q) (R := R) ρ π (h0 a) y * h1 a y)

/-- The acceptance probability of the edge test on tables `F0`, `F1`: the probability that
`F0 x = F1 y` for a uniform `y` and `x` drawn from `longCodeProjectionKernel ρ π · y`. -/
def longCodeProjectionAcceptance
    {q R : ℕ} [NeZero q] (ρ : ℝ) (π : Fin R → Fin R)
    (F0 F1 : LongCodeFunc q R) : ℝ :=
  Probability.avg fun y : LongCodePoint q R =>
    ∑ x : LongCodePoint q R,
      longCodeProjectionKernel (q := q) (R := R) ρ π x y *
        if F0 x = F1 y then 1 else 0

/-- Projection-noise preserves nonnegativity for `ρ ∈ [0,1]`. -/
theorem longCodeProjectionNoise_nonneg
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin R → Fin R) {h : LongCodeRealFunc q R}
    (hh : ∀ x, 0 ≤ h x) (y : LongCodePoint q R) :
    0 ≤ longCodeProjectionNoise (q := q) (R := R) ρ π h y := by
  unfold longCodeProjectionNoise
  exact Finset.sum_nonneg fun x _hx =>
    mul_nonneg
      (longCodeProjectionKernel_nonneg_of_unitInterval
        (q := q) (R := R) hρ π x y)
      (hh x)

/-- Projection partition cross acceptance is nonnegative for partition families. -/
theorem longCodeProjectionPartitionCrossAcceptance_nonneg
    {q R : ℕ} [NeZero q] {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (π : Fin R → Fin R)
    {h0 h1 : LongCodeInfluencePartition q R}
    (h0non : LongCodeInfluencePartitionNonneg h0)
    (h1non : LongCodeInfluencePartitionNonneg h1) :
    0 ≤ longCodeProjectionPartitionCrossAcceptance
      (q := q) (R := R) ρ π h0 h1 := by
  unfold longCodeProjectionPartitionCrossAcceptance
  exact Finset.sum_nonneg fun a _ha =>
    Probability.avg_nonneg fun y =>
      mul_nonneg
        (longCodeProjectionNoise_nonneg
          (q := q) (R := R) hρ π (fun x => h0non a x) y)
        (h1non a y)

/-- Projection partition cross acceptance is at most one for partition families. -/
theorem longCodeProjectionPartitionCrossAcceptance_le_one
    {q R : ℕ} [NeZero q] {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (π : Fin R → Fin R)
    {h0 h1 : LongCodeInfluencePartition q R}
    (h0non : LongCodeInfluencePartitionNonneg h0)
    (h1non : LongCodeInfluencePartitionNonneg h1)
    (h0sum : LongCodeInfluencePartitionSumsToOne h0)
    (h1sum : LongCodeInfluencePartitionSumsToOne h1) :
    longCodeProjectionPartitionCrossAcceptance
      (q := q) (R := R) ρ π h0 h1 ≤ 1 := by
  unfold longCodeProjectionPartitionCrossAcceptance longCodeProjectionNoise
  calc
    ∑ a : LongCodeValue q,
        Probability.avg (fun y : LongCodePoint q R =>
          (∑ x : LongCodePoint q R,
            longCodeProjectionKernel (q := q) (R := R) ρ π x y * h0 a x) * h1 a y)
        =
      Probability.avg (fun y : LongCodePoint q R =>
        ∑ a : LongCodeValue q,
          (∑ x : LongCodePoint q R,
            longCodeProjectionKernel (q := q) (R := R) ρ π x y * h0 a x) * h1 a y) := by
        simpa using
          (sum_avg_eq_avg_sum
            (f := fun a (y : LongCodePoint q R) =>
              (∑ x : LongCodePoint q R,
                longCodeProjectionKernel (q := q) (R := R) ρ π x y * h0 a x) *
                  h1 a y))
    _ =
      Probability.avg (fun y : LongCodePoint q R =>
        ∑ x : LongCodePoint q R,
          longCodeProjectionKernel (q := q) (R := R) ρ π x y *
            ∑ a : LongCodeValue q, h0 a x * h1 a y) := by
        apply avg_congr
        intro y
        calc
          ∑ a : LongCodeValue q,
              (∑ x : LongCodePoint q R,
                longCodeProjectionKernel (q := q) (R := R) ρ π x y * h0 a x) * h1 a y
            =
          ∑ a : LongCodeValue q,
              ∑ x : LongCodePoint q R,
                longCodeProjectionKernel (q := q) (R := R) ρ π x y *
                  (h0 a x * h1 a y) := by
            refine Finset.sum_congr rfl ?_
            intro a _ha
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl ?_
            intro x _hx
            ring
          _ =
          ∑ x : LongCodePoint q R,
              ∑ a : LongCodeValue q,
                longCodeProjectionKernel (q := q) (R := R) ρ π x y *
                  (h0 a x * h1 a y) := by
            rw [Finset.sum_comm]
          _ =
          ∑ x : LongCodePoint q R,
            longCodeProjectionKernel (q := q) (R := R) ρ π x y *
              ∑ a : LongCodeValue q, h0 a x * h1 a y := by
            refine Finset.sum_congr rfl ?_
            intro x _hx
            rw [← Finset.mul_sum]
    _ ≤ Probability.avg (fun y : LongCodePoint q R =>
        ∑ x : LongCodePoint q R,
          longCodeProjectionKernel (q := q) (R := R) ρ π x y * 1) := by
        unfold Probability.avg
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        refine Finset.sum_le_sum ?_
        intro y _hy
        refine Finset.sum_le_sum ?_
        intro x _hx
        exact mul_le_mul_of_nonneg_left
          (sum_LongCodeInfluencePartition_mul_le_one h0non h0sum h1non h1sum x y)
          (longCodeProjectionKernel_nonneg_of_unitInterval
            (q := q) (R := R) hρ π x y)
    _ = 1 := by
        calc
          Probability.avg (fun y : LongCodePoint q R =>
              ∑ x : LongCodePoint q R,
                longCodeProjectionKernel (q := q) (R := R) ρ π x y * 1)
              =
            Probability.avg (fun _ : LongCodePoint q R => (1 : ℝ)) := by
              apply avg_congr
              intro y
              simp [sum_longCodeProjectionKernel_eq_one]
          _ = 1 := by
              simpa using (avg_const (α := LongCodePoint q R) (c := (1 : ℝ)))

/--
For fiber partitions, the partition-level projection acceptance is the direct
function-level equality test.
-/
theorem longCodeProjectionPartitionCrossAcceptance_fiberPartition_eq_acceptance
    {q R : ℕ} [NeZero q] (ρ : ℝ) (π : Fin R → Fin R)
    (F0 F1 : LongCodeFunc q R) :
    longCodeProjectionPartitionCrossAcceptance (q := q) (R := R) ρ π
        (longCodeFiberPartition (q := q) (R := R) F0)
        (longCodeFiberPartition (q := q) (R := R) F1)
      =
    longCodeProjectionAcceptance (q := q) (R := R) ρ π F0 F1 := by
  unfold longCodeProjectionPartitionCrossAcceptance longCodeProjectionNoise
    longCodeProjectionAcceptance longCodeFiberPartition longCodeFiber
  calc
    ∑ a : LongCodeValue q,
        Probability.avg (fun y : LongCodePoint q R =>
          (∑ x : LongCodePoint q R,
            longCodeProjectionKernel (q := q) (R := R) ρ π x y *
              (if F0 x = a then 1 else 0 : ℝ)) *
            (if F1 y = a then 1 else 0 : ℝ))
        =
      Probability.avg (fun y : LongCodePoint q R =>
        ∑ a : LongCodeValue q,
          (∑ x : LongCodePoint q R,
            longCodeProjectionKernel (q := q) (R := R) ρ π x y *
              (if F0 x = a then 1 else 0 : ℝ)) *
            (if F1 y = a then 1 else 0 : ℝ)) := by
        simpa using
          (sum_avg_eq_avg_sum
            (f := fun a (y : LongCodePoint q R) =>
              (∑ x : LongCodePoint q R,
                longCodeProjectionKernel (q := q) (R := R) ρ π x y *
                  (if F0 x = a then 1 else 0 : ℝ)) *
                (if F1 y = a then 1 else 0 : ℝ)))
    _ =
      Probability.avg (fun y : LongCodePoint q R =>
        ∑ x : LongCodePoint q R,
          longCodeProjectionKernel (q := q) (R := R) ρ π x y *
            if F0 x = F1 y then 1 else 0) := by
        apply avg_congr
        intro y
        calc
          ∑ a : LongCodeValue q,
              (∑ x : LongCodePoint q R,
                longCodeProjectionKernel (q := q) (R := R) ρ π x y *
                  (if F0 x = a then 1 else 0 : ℝ)) *
              (if F1 y = a then 1 else 0 : ℝ)
            =
          ∑ a : LongCodeValue q,
              ∑ x : LongCodePoint q R,
                longCodeProjectionKernel (q := q) (R := R) ρ π x y *
                  ((if F0 x = a then 1 else 0 : ℝ) *
                    (if F1 y = a then 1 else 0 : ℝ)) := by
            refine Finset.sum_congr rfl ?_
            intro a _ha
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl ?_
            intro x _hx
            ring
          _ =
          ∑ x : LongCodePoint q R,
              ∑ a : LongCodeValue q,
                longCodeProjectionKernel (q := q) (R := R) ρ π x y *
                  ((if F0 x = a then 1 else 0 : ℝ) *
                    (if F1 y = a then 1 else 0 : ℝ)) := by
            rw [Finset.sum_comm]
          _ =
          ∑ x : LongCodePoint q R,
            longCodeProjectionKernel (q := q) (R := R) ρ π x y *
              if F0 x = F1 y then 1 else 0 := by
            refine Finset.sum_congr rfl ?_
            intro x _hx
            rw [← Finset.mul_sum]
            simp

/-- The dictators of the labels `i` and `π i` pass the edge test with probability
`ρ + (1 - ρ) / q`. -/
theorem longCodeProjectionAcceptance_dictator_eq
    {q R : ℕ} [NeZero q] (ρ : ℝ) (π : Fin R → Fin R) (i : Fin R) :
    longCodeProjectionAcceptance (q := q) (R := R) ρ π
        (longCodeDictator (q := q) (R := R) i)
        (longCodeDictator (q := q) (R := R) (π i))
      =
    ρ + (1 - ρ) / q := by
  classical
  unfold longCodeProjectionAcceptance Probability.avg
  calc
    (∑ y : LongCodePoint q R,
      ∑ x : LongCodePoint q R,
        longCodeProjectionKernel (q := q) (R := R) ρ π x y *
          if longCodeDictator (q := q) (R := R) i x =
              longCodeDictator (q := q) (R := R) (π i) y then 1 else 0) /
        (Fintype.card (LongCodePoint q R) : ℝ)
        =
      (∑ y : LongCodePoint q R,
        ∑ x : LongCodePoint q R,
          longCodeProjectionKernel (q := q) (R := R) ρ π x y *
            (if x i = y (π i) then 1 else 0 : ℝ)) /
        (Fintype.card (LongCodePoint q R) : ℝ) := by
          congr 1
    _ =
      (∑ y : LongCodePoint q R,
        longCodeCoordKernel (q := q) ρ (y (π i)) (y (π i))) /
        (Fintype.card (LongCodePoint q R) : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl ?_
          intro y _hy
          simpa using
            sum_longCodeProjectionKernel_mul_singleFiber
              (q := q) (R := R) ρ π y i (y (π i))
    _ = ρ + (1 - ρ) / q := by
          have hsum :
              (∑ y : LongCodePoint q R,
                longCodeCoordKernel (q := q) ρ (y (π i)) (y (π i)))
                =
              ∑ _y : LongCodePoint q R, (ρ + (1 - ρ) / q) := by
                refine Finset.sum_congr rfl ?_
                intro y _hy
                simp [longCodeCoordKernel]
          rw [hsum]
          have hq_pos : (0 : ℝ) < q := by
            exact_mod_cast Nat.pos_of_neZero q
          have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
          have hpow_ne : ((q : ℝ) ^ R) ≠ 0 := pow_ne_zero R hq_ne
          simp [LongCodePoint, ZMod.card]
          field_simp [hpow_ne, hq_ne]

/-- The fibre partitions of the dictators of `i` and `π i` have edge acceptance
`ρ + (1 - ρ) / q`. -/
theorem longCodeProjectionPartitionCrossAcceptance_dictator_eq
    {q R : ℕ} [NeZero q] (ρ : ℝ) (π : Fin R → Fin R) (i : Fin R) :
    longCodeProjectionPartitionCrossAcceptance (q := q) (R := R) ρ π
        (longCodeFiberPartition (q := q) (R := R)
          (longCodeDictator (q := q) (R := R) i))
        (longCodeFiberPartition (q := q) (R := R)
          (longCodeDictator (q := q) (R := R) (π i)))
      =
    ρ + (1 - ρ) / q := by
  rw [longCodeProjectionPartitionCrossAcceptance_fiberPartition_eq_acceptance]
  exact longCodeProjectionAcceptance_dictator_eq (q := q) (R := R) ρ π i

namespace BoundedMultiplicityProjectionOuter

variable {R D : ℕ} [NeZero R] (G : BoundedMultiplicityProjectionOuter R D)

/-- The acceptance of a partition family: the average over edges of the edge acceptance of the
partitions at its two endpoints. -/
def projectionInnerValue
    {q : ℕ} [NeZero q] (ρ : ℝ) (P : G.VertexPartitionFamily q) : ℝ := by
  classical
  exact Probability.avg fun e : G.E =>
    longCodeProjectionPartitionCrossAcceptance (q := q) (R := R) ρ
      (G.proj e) (P.table (G.source e)) (P.table (G.target e))

/-- A folded q-ary long-code proof table at every projection-outer vertex. -/
structure FoldedProofFamily (q : ℕ) [NeZero q] where
  table : G.V → LongCodeFunc q R
  folded : ∀ v, LongCodeFolded (table v)

/-- The partition family given by the fibre partitions `a ↦ [F = a]` of the tables of a folded
proof. -/
def FoldedProofFamily.toVertexPartitionFamily
    {q : ℕ} [NeZero q] (F : G.FoldedProofFamily q) :
    G.VertexPartitionFamily q where
  table := fun v => longCodeFiberPartition (q := q) (R := R) (F.table v)
  nonneg := fun v => longCodeFiberPartition_nonneg (q := q) (R := R) (F.table v)
  sumsToOne := fun v => longCodeFiberPartition_sumsToOne (q := q) (R := R) (F.table v)
  balanced := fun v => longCodeFiberPartition_balanced (q := q) (R := R) (F.folded v)

/-- The acceptance probability of the composed test on a folded proof. -/
def foldedProjectionInnerValue
    {q : ℕ} [NeZero q] (ρ : ℝ) (F : G.FoldedProofFamily q) : ℝ :=
  G.projectionInnerValue (q := q) ρ F.toVertexPartitionFamily

/-- The labelling `lab` satisfies the edge `e`: `proj e (lab (source e)) = lab (target e)`. -/
def edgeSatisfied (lab : G.V → Fin R) (e : G.E) : Prop :=
  G.proj e (lab (G.source e)) = lab (G.target e)

/-- The fraction of edges satisfied by the labelling `lab`. -/
def value (lab : G.V → Fin R) : ℝ := by
  classical
  exact Probability.avg fun e : G.E => if G.edgeSatisfied lab e then 1 else 0

/-- The folded proof that encodes the labelling `lab` by dictator tables. -/
def dictatorProofFamily
    {q : ℕ} [NeZero q] (lab : G.V → Fin R) : G.FoldedProofFamily q where
  table := fun v => longCodeDictator (q := q) (R := R) (lab v)
  folded := fun v => longCodeDictator_folded (q := q) (R := R) (lab v)

/-- On an edge satisfied by `lab`, the dictator proof of `lab` has edge acceptance
`ρ + (1 - ρ) / q`. -/
theorem dictator_edge_projectionCrossAcceptance_eq_of_satisfied
    {q : ℕ} [NeZero q] (ρ : ℝ) (lab : G.V → Fin R) {e : G.E}
    (hsat : G.edgeSatisfied lab e) :
    longCodeProjectionPartitionCrossAcceptance (q := q) (R := R) ρ
        (G.proj e)
        ((G.dictatorProofFamily (q := q) lab).toVertexPartitionFamily.table (G.source e))
        ((G.dictatorProofFamily (q := q) lab).toVertexPartitionFamily.table (G.target e))
      =
    ρ + (1 - ρ) / q := by
  unfold edgeSatisfied at hsat
  simp [FoldedProofFamily.toVertexPartitionFamily, dictatorProofFamily, ← hsat,
    longCodeProjectionPartitionCrossAcceptance_dictator_eq]

/--
Completeness: for `ρ ∈ [0, 1]`, the dictator proof of a labelling `lab` is accepted with
probability at least `(ρ + (1 - ρ) / q) · value lab`.
-/
theorem dictator_foldedProjectionInnerValue_ge
    {q : ℕ} [NeZero q] {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (lab : G.V → Fin R) :
    (ρ + (1 - ρ) / q) * G.value lab
      ≤
    G.foldedProjectionInnerValue (q := q) ρ (G.dictatorProofFamily (q := q) lab) := by
  classical
  let c : ℝ := ρ + (1 - ρ) / q
  let I : G.E → ℝ := fun e => if G.edgeSatisfied lab e then 1 else 0
  have hpoint : ∀ e : G.E,
      c * I e ≤
        longCodeProjectionPartitionCrossAcceptance (q := q) (R := R) ρ (G.proj e)
          ((G.dictatorProofFamily (q := q) lab).toVertexPartitionFamily.table (G.source e))
          ((G.dictatorProofFamily (q := q) lab).toVertexPartitionFamily.table (G.target e)) := by
    intro e
    by_cases hsat : G.edgeSatisfied lab e
    · rw [show I e = 1 by simp [I, hsat]]
      simp [c, G.dictator_edge_projectionCrossAcceptance_eq_of_satisfied
        (q := q) ρ lab hsat]
    · have hnonneg :
          0 ≤ longCodeProjectionPartitionCrossAcceptance (q := q) (R := R) ρ (G.proj e)
            ((G.dictatorProofFamily (q := q) lab).toVertexPartitionFamily.table (G.source e))
            ((G.dictatorProofFamily (q := q) lab).toVertexPartitionFamily.table (G.target e)) := by
        exact longCodeProjectionPartitionCrossAcceptance_nonneg
          (q := q) (R := R) hρ (G.proj e)
          (longCodeFiberPartition_nonneg (q := q) (R := R)
            (longCodeDictator (q := q) (R := R) (lab (G.source e))))
          (longCodeFiberPartition_nonneg (q := q) (R := R)
            (longCodeDictator (q := q) (R := R) (lab (G.target e))))
      rw [show I e = 0 by simp [I, hsat]]
      simpa using hnonneg
  have havg :
      Probability.avg (fun e : G.E => c * I e)
        ≤
      G.foldedProjectionInnerValue (q := q) ρ (G.dictatorProofFamily (q := q) lab) := by
    unfold foldedProjectionInnerValue projectionInnerValue
    exact influenceListAvg_le_avg_of_mono hpoint
  have hlin :
      Probability.avg (fun e : G.E => c * I e) = c * G.value lab := by
    unfold value
    simpa [I] using influenceListAvg_const_add_mul (α := G.E) (0 : ℝ) c I
  simpa [c, mul_comm] using hlin ▸ havg

end BoundedMultiplicityProjectionOuter

end

end
end UniqueGames
