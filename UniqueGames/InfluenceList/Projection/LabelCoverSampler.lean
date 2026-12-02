import UniqueGames.InfluenceList.Projection.LabelCover

/-!
# The q-ary long-code test on a bipartite projection edge

This file defines the long-code test on an edge of a bipartite projection Label Cover instance
(`ProjectionOuter`) with projection `π : Fin RL → Fin RR`: draw a uniform right query
`y ∈ [q]^RR`, then draw each left coordinate `xᵢ` as a `ρ`-correlated copy of `y (π i)`, and accept
when the left and right tables agree. It is the version of the projection test of
`UniqueGames.InfluenceList.Projection.Sampler` with different left and right label sets.

The file proves that the edge acceptance of q-ary partitions lies in `[0, 1]` for `ρ ∈ [0, 1]`,
that for the fibre partitions of tables it equals the test's acceptance probability, and that
dictators of labels `i` and `π i` are accepted with probability `ρ + (1 - ρ) / q`.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The left point `i ↦ y (π i)` obtained from the right query `y` by pulling back along `π`. -/
def longCodeProjectionCenterLR
    {q RL RR : ℕ} [NeZero q] (π : Fin RL → Fin RR)
    (y : LongCodePoint q RR) : LongCodePoint q RL :=
  fun i => y (π i)

/-- The probability of the left query `x` given the right query `y`: each `xᵢ` is a `ρ`-correlated
copy of `y (π i)`, independently over `i`. -/
def longCodeProjectionKernelLR
    {q RL RR : ℕ} [NeZero q] (ρ : ℝ) (π : Fin RL → Fin RR)
    (x : LongCodePoint q RL) (y : LongCodePoint q RR) : ℝ :=
  longCodeKernel (q := q) (R := RL) ρ
    (longCodeProjectionCenterLR (q := q) (RL := RL) (RR := RR) π y) x

/-- The bipartite projection kernel is stochastic in the sampled left query. -/
theorem sum_longCodeProjectionKernelLR_eq_one
    {q RL RR : ℕ} [NeZero q] (ρ : ℝ) (π : Fin RL → Fin RR)
    (y : LongCodePoint q RR) :
    ∑ x : LongCodePoint q RL,
      longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y = 1 := by
  simpa [longCodeProjectionKernelLR] using
    sum_longCodeKernel_eq_one (q := q) (R := RL) ρ
      (longCodeProjectionCenterLR (q := q) (RL := RL) (RR := RR) π y)

/-- Bipartite projection kernels are nonnegative for `ρ ∈ [0,1]`. -/
theorem longCodeProjectionKernelLR_nonneg_of_unitInterval
    {q RL RR : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin RR) (x : LongCodePoint q RL) (y : LongCodePoint q RR) :
    0 ≤ longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y := by
  exact longCodeKernel_nonneg_of_unitInterval (q := q) (R := RL) hρ
    (longCodeProjectionCenterLR (q := q) (RL := RL) (RR := RR) π y) x

/-- One-coordinate marginal of the bipartite projection kernel. -/
theorem sum_longCodeProjectionKernelLR_mul_singleFiber
    {q RL RR : ℕ} [NeZero q] (ρ : ℝ) (π : Fin RL → Fin RR)
    (y : LongCodePoint q RR) (i : Fin RL) (a : LongCodeValue q) :
    ∑ x : LongCodePoint q RL,
      longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y *
        (if x i = a then 1 else 0 : ℝ)
      =
    longCodeCoordKernel (q := q) ρ (y (π i)) a := by
  simpa [longCodeProjectionKernelLR, longCodeProjectionCenterLR] using
    sum_longCodeKernel_mul_singleFiber (q := q) (R := RL) ρ
      (longCodeProjectionCenterLR (q := q) (RL := RL) (RR := RR) π y) i a

/-- The noise operator of the edge, taking a left function `h` to the right function
`y ↦ 𝔼[h(x) | y]` under `longCodeProjectionKernelLR`. -/
def longCodeProjectionNoiseLR
    {q RL RR : ℕ} [NeZero q] (ρ : ℝ) (π : Fin RL → Fin RR)
    (h : LongCodeRealFunc q RL) : LongCodeRealFunc q RR :=
  fun y => ∑ x : LongCodePoint q RL,
    longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y * h x

/-- The edge acceptance of a left partition `hL` and right partition `hR`:
`∑ₐ 𝔼_y [(T hL a)(y) · hR a y]`, with `T = longCodeProjectionNoiseLR ρ π`. -/
def longCodeProjectionPartitionCrossAcceptanceLR
    {q RL RR : ℕ} [NeZero q] (ρ : ℝ) (π : Fin RL → Fin RR)
    (hL : LongCodeInfluencePartition q RL)
    (hR : LongCodeInfluencePartition q RR) : ℝ :=
  ∑ a : LongCodeValue q,
    Probability.avg (fun y : LongCodePoint q RR =>
      longCodeProjectionNoiseLR (q := q) (RL := RL) (RR := RR) ρ π (hL a) y *
        hR a y)

/-- The acceptance probability of the edge test on tables `FL`, `FR`: the probability that
`FL x = FR y` for a uniform right query `y` and a left query `x` drawn from
`longCodeProjectionKernelLR ρ π · y`. -/
def longCodeProjectionAcceptanceLR
    {q RL RR : ℕ} [NeZero q] (ρ : ℝ) (π : Fin RL → Fin RR)
    (FL : LongCodeFunc q RL) (FR : LongCodeFunc q RR) : ℝ :=
  Probability.avg fun y : LongCodePoint q RR =>
    ∑ x : LongCodePoint q RL,
      longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y *
        if FL x = FR y then 1 else 0

/-- Bipartite projection-noise preserves nonnegativity for `ρ ∈ [0,1]`. -/
theorem longCodeProjectionNoiseLR_nonneg
    {q RL RR : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin RR) {h : LongCodeRealFunc q RL}
    (hh : ∀ x, 0 ≤ h x) (y : LongCodePoint q RR) :
    0 ≤ longCodeProjectionNoiseLR (q := q) (RL := RL) (RR := RR) ρ π h y := by
  unfold longCodeProjectionNoiseLR
  exact Finset.sum_nonneg fun x _hx =>
    mul_nonneg
      (longCodeProjectionKernelLR_nonneg_of_unitInterval
        (q := q) (RL := RL) (RR := RR) hρ π x y)
      (hh x)

/-- Bipartite projection partition cross acceptance is nonnegative. -/
theorem longCodeProjectionPartitionCrossAcceptanceLR_nonneg
    {q RL RR : ℕ} [NeZero q] {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (π : Fin RL → Fin RR)
    {hL : LongCodeInfluencePartition q RL}
    {hR : LongCodeInfluencePartition q RR}
    (hLnon : LongCodeInfluencePartitionNonneg hL)
    (hRnon : LongCodeInfluencePartitionNonneg hR) :
    0 ≤ longCodeProjectionPartitionCrossAcceptanceLR
      (q := q) (RL := RL) (RR := RR) ρ π hL hR := by
  unfold longCodeProjectionPartitionCrossAcceptanceLR
  exact Finset.sum_nonneg fun a _ha =>
    Probability.avg_nonneg fun y =>
      mul_nonneg
        (longCodeProjectionNoiseLR_nonneg
          (q := q) (RL := RL) (RR := RR) hρ π (fun x => hLnon a x) y)
        (hRnon a y)

/-- Cross-fiber overlap of left/right partitions is bounded by one pointwise. -/
theorem sum_LongCodeInfluencePartition_mul_le_one_lr
    {q RL RR : ℕ} [NeZero q]
    {hL : LongCodeInfluencePartition q RL}
    {hR : LongCodeInfluencePartition q RR}
    (hLnon : LongCodeInfluencePartitionNonneg hL)
    (hLsum : LongCodeInfluencePartitionSumsToOne hL)
    (hRnon : LongCodeInfluencePartitionNonneg hR)
    (hRsum : LongCodeInfluencePartitionSumsToOne hR)
    (x : LongCodePoint q RL) (y : LongCodePoint q RR) :
    ∑ a : LongCodeValue q, hL a x * hR a y ≤ 1 := by
  calc
    ∑ a : LongCodeValue q, hL a x * hR a y
        ≤ ∑ a : LongCodeValue q, hL a x * 1 := by
          refine Finset.sum_le_sum ?_
          intro a _ha
          exact mul_le_mul_of_nonneg_left
            (LongCodeInfluencePartition_le_one hRnon hRsum a y)
            (hLnon a x)
    _ = 1 := by
          simp [hLsum x]

/-- Bipartite projection partition cross acceptance is at most one. -/
theorem longCodeProjectionPartitionCrossAcceptanceLR_le_one
    {q RL RR : ℕ} [NeZero q] {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (π : Fin RL → Fin RR)
    {hL : LongCodeInfluencePartition q RL}
    {hR : LongCodeInfluencePartition q RR}
    (hLnon : LongCodeInfluencePartitionNonneg hL)
    (hRnon : LongCodeInfluencePartitionNonneg hR)
    (hLsum : LongCodeInfluencePartitionSumsToOne hL)
    (hRsum : LongCodeInfluencePartitionSumsToOne hR) :
    longCodeProjectionPartitionCrossAcceptanceLR
      (q := q) (RL := RL) (RR := RR) ρ π hL hR ≤ 1 := by
  unfold longCodeProjectionPartitionCrossAcceptanceLR longCodeProjectionNoiseLR
  calc
    ∑ a : LongCodeValue q,
        Probability.avg (fun y : LongCodePoint q RR =>
          (∑ x : LongCodePoint q RL,
            longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y * hL a x) *
            hR a y)
        =
      Probability.avg (fun y : LongCodePoint q RR =>
        ∑ a : LongCodeValue q,
          (∑ x : LongCodePoint q RL,
            longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y * hL a x) *
            hR a y) := by
        simpa using
          (sum_avg_eq_avg_sum
            (f := fun a (y : LongCodePoint q RR) =>
              (∑ x : LongCodePoint q RL,
                longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y *
                  hL a x) * hR a y))
    _ =
      Probability.avg (fun y : LongCodePoint q RR =>
        ∑ x : LongCodePoint q RL,
          longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y *
            ∑ a : LongCodeValue q, hL a x * hR a y) := by
        apply avg_congr
        intro y
        calc
          ∑ a : LongCodeValue q,
              (∑ x : LongCodePoint q RL,
                longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y *
                  hL a x) * hR a y
            =
          ∑ a : LongCodeValue q,
              ∑ x : LongCodePoint q RL,
                longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y *
                  (hL a x * hR a y) := by
            refine Finset.sum_congr rfl ?_
            intro a _ha
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl ?_
            intro x _hx
            ring
          _ =
          ∑ x : LongCodePoint q RL,
              ∑ a : LongCodeValue q,
                longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y *
                  (hL a x * hR a y) := by
            rw [Finset.sum_comm]
          _ =
          ∑ x : LongCodePoint q RL,
            longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y *
              ∑ a : LongCodeValue q, hL a x * hR a y := by
            refine Finset.sum_congr rfl ?_
            intro x _hx
            rw [← Finset.mul_sum]
    _ ≤ Probability.avg (fun y : LongCodePoint q RR =>
        ∑ x : LongCodePoint q RL,
          longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y * 1) := by
        unfold Probability.avg
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        refine Finset.sum_le_sum ?_
        intro y _hy
        refine Finset.sum_le_sum ?_
        intro x _hx
        exact mul_le_mul_of_nonneg_left
          (sum_LongCodeInfluencePartition_mul_le_one_lr hLnon hLsum hRnon hRsum x y)
          (longCodeProjectionKernelLR_nonneg_of_unitInterval
            (q := q) (RL := RL) (RR := RR) hρ π x y)
    _ = 1 := by
        calc
          Probability.avg (fun y : LongCodePoint q RR =>
              ∑ x : LongCodePoint q RL,
                longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y * 1)
              =
            Probability.avg (fun _ : LongCodePoint q RR => (1 : ℝ)) := by
              apply avg_congr
              intro y
              simp [sum_longCodeProjectionKernelLR_eq_one]
          _ = 1 := by
              simpa using (avg_const (α := LongCodePoint q RR) (c := (1 : ℝ)))

/-- For the fibre partitions `a ↦ [F = a]` of two tables, the partition edge acceptance equals the
test's acceptance probability `longCodeProjectionAcceptanceLR`. -/
theorem longCodeProjectionPartitionCrossAcceptanceLR_fiberPartition_eq_acceptance
    {q RL RR : ℕ} [NeZero q] (ρ : ℝ) (π : Fin RL → Fin RR)
    (FL : LongCodeFunc q RL) (FR : LongCodeFunc q RR) :
    longCodeProjectionPartitionCrossAcceptanceLR
        (q := q) (RL := RL) (RR := RR) ρ π
        (longCodeFiberPartition (q := q) (R := RL) FL)
        (longCodeFiberPartition (q := q) (R := RR) FR)
      =
    longCodeProjectionAcceptanceLR (q := q) (RL := RL) (RR := RR) ρ π FL FR := by
  unfold longCodeProjectionPartitionCrossAcceptanceLR longCodeProjectionNoiseLR
    longCodeProjectionAcceptanceLR longCodeFiberPartition longCodeFiber
  calc
    ∑ a : LongCodeValue q,
        Probability.avg (fun y : LongCodePoint q RR =>
          (∑ x : LongCodePoint q RL,
            longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y *
              (if FL x = a then 1 else 0 : ℝ)) *
            (if FR y = a then 1 else 0 : ℝ))
        =
      Probability.avg (fun y : LongCodePoint q RR =>
        ∑ a : LongCodeValue q,
          (∑ x : LongCodePoint q RL,
            longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y *
              (if FL x = a then 1 else 0 : ℝ)) *
            (if FR y = a then 1 else 0 : ℝ)) := by
        simpa using
          (sum_avg_eq_avg_sum
            (f := fun a (y : LongCodePoint q RR) =>
              (∑ x : LongCodePoint q RL,
                longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y *
                  (if FL x = a then 1 else 0 : ℝ)) *
                (if FR y = a then 1 else 0 : ℝ)))
    _ =
      Probability.avg (fun y : LongCodePoint q RR =>
        ∑ x : LongCodePoint q RL,
          longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y *
            if FL x = FR y then 1 else 0) := by
        apply avg_congr
        intro y
        calc
          ∑ a : LongCodeValue q,
              (∑ x : LongCodePoint q RL,
                longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y *
                  (if FL x = a then 1 else 0 : ℝ)) *
              (if FR y = a then 1 else 0 : ℝ)
            =
          ∑ a : LongCodeValue q,
              ∑ x : LongCodePoint q RL,
                longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y *
                  ((if FL x = a then 1 else 0 : ℝ) *
                    (if FR y = a then 1 else 0 : ℝ)) := by
            refine Finset.sum_congr rfl ?_
            intro a _ha
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl ?_
            intro x _hx
            ring
          _ =
          ∑ x : LongCodePoint q RL,
              ∑ a : LongCodeValue q,
                longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y *
                  ((if FL x = a then 1 else 0 : ℝ) *
                    (if FR y = a then 1 else 0 : ℝ)) := by
            rw [Finset.sum_comm]
          _ =
          ∑ x : LongCodePoint q RL,
            longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y *
              if FL x = FR y then 1 else 0 := by
            refine Finset.sum_congr rfl ?_
            intro x _hx
            rw [← Finset.mul_sum]
            simp

/-- The dictators of the labels `i` and `π i` pass the edge test with probability
`ρ + (1 - ρ) / q`. -/
theorem longCodeProjectionAcceptanceLR_dictator_eq
    {q RL RR : ℕ} [NeZero q] (ρ : ℝ) (π : Fin RL → Fin RR) (i : Fin RL) :
    longCodeProjectionAcceptanceLR (q := q) (RL := RL) (RR := RR) ρ π
        (longCodeDictator (q := q) (R := RL) i)
        (longCodeDictator (q := q) (R := RR) (π i))
      =
    ρ + (1 - ρ) / q := by
  classical
  unfold longCodeProjectionAcceptanceLR Probability.avg
  calc
    (∑ y : LongCodePoint q RR,
      ∑ x : LongCodePoint q RL,
        longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y *
          if longCodeDictator (q := q) (R := RL) i x =
              longCodeDictator (q := q) (R := RR) (π i) y then 1 else 0) /
        (Fintype.card (LongCodePoint q RR) : ℝ)
        =
      (∑ y : LongCodePoint q RR,
        ∑ x : LongCodePoint q RL,
          longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y *
            (if x i = y (π i) then 1 else 0 : ℝ)) /
        (Fintype.card (LongCodePoint q RR) : ℝ) := by
          congr 1
    _ =
      (∑ y : LongCodePoint q RR,
        longCodeCoordKernel (q := q) ρ (y (π i)) (y (π i))) /
        (Fintype.card (LongCodePoint q RR) : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl ?_
          intro y _hy
          simpa using
            sum_longCodeProjectionKernelLR_mul_singleFiber
              (q := q) (RL := RL) (RR := RR) ρ π y i (y (π i))
    _ = ρ + (1 - ρ) / q := by
          have hsum :
              (∑ y : LongCodePoint q RR,
                longCodeCoordKernel (q := q) ρ (y (π i)) (y (π i)))
                =
              ∑ _y : LongCodePoint q RR, (ρ + (1 - ρ) / q) := by
                refine Finset.sum_congr rfl ?_
                intro y _hy
                simp [longCodeCoordKernel]
          rw [hsum]
          have hq_pos : (0 : ℝ) < q := by
            exact_mod_cast Nat.pos_of_neZero q
          have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
          have hpow_ne : ((q : ℝ) ^ RR) ≠ 0 := pow_ne_zero RR hq_ne
          simp [LongCodePoint, ZMod.card]
          field_simp [hpow_ne, hq_ne]

namespace ProjectionOuter

variable {RL RR D : ℕ} (G : ProjectionOuter RL RR D)

/-- The acceptance of a partition family: the average over edges of the edge acceptance of the
partitions at its two endpoints. -/
def projectionInnerValue
    {q : ℕ} [NeZero q] (ρ : ℝ) (P : G.VertexPartitionFamily q) : ℝ := by
  classical
  exact Probability.avg fun e : G.E =>
    longCodeProjectionPartitionCrossAcceptanceLR
      (q := q) (RL := RL) (RR := RR) ρ (G.proj e)
      (P.leftTable (G.source e)) (P.rightTable (G.target e))

/-- A folded q-ary long-code table at every left and every right vertex of the instance. -/
structure FoldedProofFamily (q : ℕ) [NeZero q] where
  leftTable : G.U → LongCodeFunc q RL
  rightTable : G.V → LongCodeFunc q RR
  leftFolded : ∀ u, LongCodeFolded (leftTable u)
  rightFolded : ∀ v, LongCodeFolded (rightTable v)

/-- The partition family given by the fibre partitions `a ↦ [F = a]` of the tables of a folded
proof. -/
def FoldedProofFamily.toVertexPartitionFamily
    {q : ℕ} [NeZero q] (F : G.FoldedProofFamily q) :
    G.VertexPartitionFamily q where
  leftTable := fun u => longCodeFiberPartition (q := q) (R := RL) (F.leftTable u)
  rightTable := fun v => longCodeFiberPartition (q := q) (R := RR) (F.rightTable v)
  leftNonneg := fun u => longCodeFiberPartition_nonneg (q := q) (R := RL) (F.leftTable u)
  rightNonneg := fun v => longCodeFiberPartition_nonneg (q := q) (R := RR) (F.rightTable v)
  leftSumsToOne := fun u => longCodeFiberPartition_sumsToOne (q := q) (R := RL) (F.leftTable u)
  rightSumsToOne := fun v => longCodeFiberPartition_sumsToOne (q := q) (R := RR) (F.rightTable v)
  leftBalanced := fun u =>
    longCodeFiberPartition_balanced (q := q) (R := RL) (F.leftFolded u)
  rightBalanced := fun v =>
    longCodeFiberPartition_balanced (q := q) (R := RR) (F.rightFolded v)

/-- The acceptance probability of the composed test on a folded proof. -/
def foldedProjectionInnerValue
    {q : ℕ} [NeZero q] (ρ : ℝ) (F : G.FoldedProofFamily q) : ℝ :=
  G.projectionInnerValue (q := q) ρ F.toVertexPartitionFamily

/-- The labelling `(labU, labV)` satisfies the edge `e`:
`proj e (labU (source e)) = labV (target e)`. -/
def edgeSatisfied (labU : G.U → Fin RL) (labV : G.V → Fin RR) (e : G.E) : Prop :=
  G.proj e (labU (G.source e)) = labV (G.target e)

/-- The fraction of edges satisfied by the labelling `(labU, labV)`. -/
def value (labU : G.U → Fin RL) (labV : G.V → Fin RR) : ℝ := by
  classical
  exact Probability.avg fun e : G.E => if G.edgeSatisfied labU labV e then 1 else 0

/-- The folded proof that encodes the labelling `(labU, labV)` by dictator tables. -/
def dictatorProofFamily
    {q : ℕ} [NeZero q] (labU : G.U → Fin RL) (labV : G.V → Fin RR) :
    G.FoldedProofFamily q where
  leftTable := fun u => longCodeDictator (q := q) (R := RL) (labU u)
  rightTable := fun v => longCodeDictator (q := q) (R := RR) (labV v)
  leftFolded := fun u => longCodeDictator_folded (q := q) (R := RL) (labU u)
  rightFolded := fun v => longCodeDictator_folded (q := q) (R := RR) (labV v)

/-- On an edge satisfied by `(labU, labV)`, the dictator proof of the labelling has edge acceptance
`ρ + (1 - ρ) / q`. -/
theorem dictator_edge_projectionCrossAcceptance_eq_of_satisfied
    {q : ℕ} [NeZero q] (ρ : ℝ) (labU : G.U → Fin RL) (labV : G.V → Fin RR) {e : G.E}
    (hsat : G.edgeSatisfied labU labV e) :
    longCodeProjectionPartitionCrossAcceptanceLR (q := q) (RL := RL) (RR := RR) ρ
        (G.proj e)
        ((G.dictatorProofFamily (q := q) labU labV).toVertexPartitionFamily.leftTable
          (G.source e))
        ((G.dictatorProofFamily (q := q) labU labV).toVertexPartitionFamily.rightTable
          (G.target e))
      =
    ρ + (1 - ρ) / q := by
  unfold edgeSatisfied at hsat
  simp [FoldedProofFamily.toVertexPartitionFamily, dictatorProofFamily, ← hsat,
    longCodeProjectionPartitionCrossAcceptanceLR_fiberPartition_eq_acceptance,
    longCodeProjectionAcceptanceLR_dictator_eq]

end ProjectionOuter

end

end
end UniqueGames
