import PCP.Dinur.SelfLoop.Amplification
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Replicate

/-!
# The finite self-looped powered constraint graph

The powering step of I. Dinur, *The PCP theorem by gap amplification*, uses the distribution
of walks with self-loops.  `PCP.Dinur.SelfLoop.PowerUnsat` and
`PCP.Dinur.SelfLoop.Amplification` prove the amplification bound for the corresponding
real-weighted UNSAT value `selfLoopUNSAT`.  This file builds an ordinary `ConstraintGraph`
with the same UNSAT value: the rational walk weights are cleared by the common denominator
`|V| · d^(2t)`, and each walk becomes an edge repeated with the resulting integer
multiplicity (`selfLoopPower`).

The file proves that `selfLoopPower` has `|V| · d^(2t)` edges, that its UNSAT equals
`selfLoopUNSAT` (`UNSAT_selfLoopPower_eq_selfLoopUNSAT`), the finite-graph forms of the
amplification theorems, and completeness.  These are the size, soundness and completeness
facts asked of the powering step by the structure `PowerContract` of `PCP.Dinur.GapReduction`.
-/

namespace PCP.Dinur
section

open ConstraintGraph
open scoped BigOperators

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-- The integer multiplicity used to realize a self-looped walk as a uniform
multiset edge.  For a pattern with `k` moves, clearing the common
denominator `|V| * d^(2t)` gives multiplicity `(d - 1)^k * d^(t-k)`. -/
def selfLoopMultiplicity (P : PoweringData V S) (t : ℕ)
    (w : SelfLoopWalkIndex P t) : ℕ :=
  (P.d - 1) ^ patMoveCount w.pat * P.d ^ (t - patMoveCount w.pat)

/-- The labelled powered edge associated to one self-looped walk index. -/
noncomputable def selfLoopPowerEdge (P : PoweringData V S) (t : ℕ)
    (w : SelfLoopWalkIndex P t) : ConstraintEdge V (P.BallAlphabet t) :=
  { fst := w.u, snd := w.v, rel := P.walkEdgeRel t w.u w.v }

/-- The multiset of edges of the finite self-looped power: one labelled edge for
each self-looped walk index, repeated by `selfLoopMultiplicity`. -/
noncomputable def selfLoopPowerEdges (P : PoweringData V S) (t : ℕ) :
    Multiset (ConstraintEdge V (P.BallAlphabet t)) :=
  (P.selfLoopWalkSpace t).val.bind fun w =>
    Multiset.replicate (P.selfLoopMultiplicity t w) (P.selfLoopPowerEdge t w)

/-- The finite `ConstraintGraph` realization of the self-looped power. -/
noncomputable def selfLoopPower (P : PoweringData V S) (t : ℕ) :
    ConstraintGraph V (P.BallAlphabet t) :=
  { edges := P.selfLoopPowerEdges t }

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- Filtering a replicated multiset either keeps all copies or no copies. -/
theorem card_filter_replicate {α : Type*} (n : ℕ) (a : α)
    (p : α → Prop) [DecidablePred p] :
    Multiset.card ((Multiset.replicate n a).filter p) =
      if p a then n else 0 := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      by_cases h : p a
      · simp [Multiset.replicate_succ, h, ih]
      · simp [Multiset.replicate_succ, h, ih]

/-- The edge count of the finite self-looped power is the sum of the walk
multiplicities. -/
theorem numEdges_selfLoopPower (P : PoweringData V S) (t : ℕ) :
    (P.selfLoopPower t).numEdges =
      ∑ w ∈ P.selfLoopWalkSpace t, P.selfLoopMultiplicity t w := by
  classical
  unfold ConstraintGraph.numEdges selfLoopPower selfLoopPowerEdges
  rw [Multiset.card_bind]
  simp

/-- The number of edges rejected by an assignment in the finite self-looped power
is exactly the rejecting walk-multiplicity sum. -/
theorem unsatCount_selfLoopPower (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V (P.BallAlphabet t)) :
    (P.selfLoopPower t).unsatCount σ =
      ∑ w ∈ P.selfLoopWalkSpace t,
        if (σ w.u, σ w.v) ∉ P.walkEdgeRel t w.u w.v
        then P.selfLoopMultiplicity t w
        else 0 := by
  classical
  unfold ConstraintGraph.unsatCount ConstraintGraph.unsatEdges selfLoopPower selfLoopPowerEdges
  rw [Multiset.filter_bind, Multiset.card_bind]
  simp only [Function.comp]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [card_filter_replicate]
  by_cases h : (σ w.u, σ w.v) ∈ P.walkEdgeRel t w.u w.v <;>
    simp [SatisfiesEdge, selfLoopPowerEdge, h]

omit [Fintype S] [DecidableEq S] in
/-- The total self-looped mass is `1`: the walk weights form a probability distribution. -/
theorem selfLoopMassTotal_eq_one (P : PoweringData V S) (t : ℕ) (hd : 0 < P.d)
    [Nonempty V] :
    P.selfLoopMassTotal t = 1 := by
  unfold selfLoopMassTotal
  exact P.sum_lazyWalkWeight_eq_one t hd

/-- The weighted UNSAT of an assignment on the self-looped power is the total weight of the
rejecting walks, since the walk weights sum to `1`. -/
theorem selfLoopWeightedUnsatFracOn_eq_rejectMass (P : PoweringData V S) (t : ℕ)
    (hd : 0 < P.d) [Nonempty V] (σ : Assignment V (P.BallAlphabet t)) :
    P.selfLoopWeightedUnsatFracOn t σ =
      ∑ w ∈ P.selfLoopWalkSpace t,
        if (σ w.u, σ w.v) ∉ P.walkEdgeRel t w.u w.v
        then P.lazyWalkWeight t w
        else 0 := by
  unfold selfLoopWeightedUnsatFracOn
  rw [P.selfLoopMassTotal_eq_one t hd]
  ring

/-- The common denominator used to clear all lazy self-looped walk weights. -/
def selfLoopMultiplicityDenom (P : PoweringData V S) (t : ℕ) : ℕ :=
  Fintype.card V * P.d ^ (2 * t)

omit [Fintype S] [DecidableEq S] in
/-- Each lazy self-looped walk weight is exactly its finite multiset multiplicity
divided by the common denominator `|V| * d^(2t)`. -/
theorem lazyWalkWeight_eq_selfLoopMultiplicity_div (P : PoweringData V S) (t : ℕ)
    (hd : 0 < P.d) [Nonempty V] (w : SelfLoopWalkIndex P t) :
    P.lazyWalkWeight t w =
      (P.selfLoopMultiplicity t w : ℝ) / (P.selfLoopMultiplicityDenom t : ℝ) := by
  classical
  let k := patMoveCount w.pat
  have hk : k ≤ t := PCP.Dinur.Binomial.patMoveCount_le t w.pat
  have hdR : (P.d : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hd)
  have hcardR : (Fintype.card V : ℝ) ≠ 0 := by
    have hcard : 0 < Fintype.card V := Fintype.card_pos
    exact_mod_cast (ne_of_gt hcard)
  have hcast_sub : ((P.d - 1 : ℕ) : ℝ) = (P.d : ℝ) - 1 := by
    have h1 : 1 ≤ P.d := Nat.succ_le_of_lt hd
    rw [Nat.cast_sub h1]
    ring
  unfold lazyWalkWeight selfLoopMultiplicity selfLoopMultiplicityDenom lazyMoveProb
  change (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
      (1 - 1 / (P.d : ℝ)) ^ k =
    (((P.d - 1) ^ k * P.d ^ (t - k) : ℕ) : ℝ) /
      ((Fintype.card V * P.d ^ (2 * t) : ℕ) : ℝ)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, hcast_sub]
  have hpow_split : (P.d : ℝ) ^ (2 * t) =
      (P.d : ℝ) ^ k * ((P.d : ℝ) ^ t * (P.d : ℝ) ^ (t - k)) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [hpow_split]
  field_simp [hdR, hcardR, pow_ne_zero _ hdR]
  let dR : ℝ := (P.d : ℝ)
  have hdR' : dR ≠ 0 := by
    dsimp [dR]
    exact hdR
  have htpart : (1 / dR) ^ t * dR ^ t = 1 := by
    rw [one_div, ← mul_pow, inv_mul_cancel₀ hdR', one_pow]
  have hkpart : ((dR - 1) / dR) ^ k * dR ^ k = (dR - 1) ^ k := by
    rw [← mul_pow]
    congr 1
    field_simp [hdR']
  change (1 / dR) ^ t * ((dR - 1) / dR) ^ k * dR ^ k * dR ^ t =
    (dR - 1) ^ k
  rw [show (1 / dR) ^ t * ((dR - 1) / dR) ^ k * dR ^ k * dR ^ t =
      ((1 / dR) ^ t * dR ^ t) * (((dR - 1) / dR) ^ k * dR ^ k) by ring]
  rw [htpart, hkpart]
  ring

omit [Fintype S] [DecidableEq S] in
/-- The total finite multiplicity is exactly the common denominator used to
clear the lazy walk weights. -/
theorem sum_selfLoopMultiplicity_eq_denom (P : PoweringData V S) (t : ℕ)
    (hd : 0 < P.d) [Nonempty V] :
    ∑ w ∈ P.selfLoopWalkSpace t, P.selfLoopMultiplicity t w =
      P.selfLoopMultiplicityDenom t := by
  classical
  have hden_pos : 0 < P.selfLoopMultiplicityDenom t := by
    unfold selfLoopMultiplicityDenom
    exact Nat.mul_pos Fintype.card_pos (pow_pos hd _)
  have hdenR : (P.selfLoopMultiplicityDenom t : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hden_pos)
  have hsum := P.sum_lazyWalkWeight_eq_one t hd
  simp_rw [P.lazyWalkWeight_eq_selfLoopMultiplicity_div t hd] at hsum
  rw [← Finset.sum_div] at hsum
  rw [← Nat.cast_sum] at hsum
  have hcast :
      ((∑ w ∈ P.selfLoopWalkSpace t, P.selfLoopMultiplicity t w : ℕ) : ℝ) =
        (P.selfLoopMultiplicityDenom t : ℝ) := by
    field_simp [hdenR] at hsum
    exact hsum
  exact_mod_cast hcast

/-- The finite self-looped power has exactly the common-denominator number of
edges. -/
theorem numEdges_selfLoopPower_eq_denom (P : PoweringData V S) (t : ℕ)
    (hd : 0 < P.d) [Nonempty V] :
    (P.selfLoopPower t).numEdges = P.selfLoopMultiplicityDenom t := by
  rw [P.numEdges_selfLoopPower t, P.sum_selfLoopMultiplicity_eq_denom t hd]

/-- Exact size of the finite self-looped power.  The edge count is
`|V| * d^(2t)`, so the whole constraint graph has size
`|V| + |V| * d^(2t)`. -/
theorem size_selfLoopPower_eq (P : PoweringData V S) (t : ℕ)
    (hd : 0 < P.d) [Nonempty V] :
    (P.selfLoopPower t).size =
      Fintype.card V + Fintype.card V * P.d ^ (2 * t) := by
  unfold ConstraintGraph.size
  change Fintype.card V + (P.selfLoopPower t).numEdges =
    Fintype.card V + Fintype.card V * P.d ^ (2 * t)
  rw [P.numEdges_selfLoopPower_eq_denom t hd]
  rfl

/-- The finite self-looped power has size at most `(1 + d^(2t)) · G.size` for any constraint
graph `G` on the same vertex set.  This is the size bound required by `PowerContract`. -/
theorem size_selfLoopPower_le_const_mul_size
    (P : PoweringData V S) (t : ℕ) (hd : 0 < P.d) [Nonempty V]
    (G : ConstraintGraph V S) :
    ((P.selfLoopPower t).size : ℝ) ≤
      ((1 + P.d ^ (2 * t) : ℕ) : ℝ) * (G.size : ℝ) := by
  have hsize :
      (P.selfLoopPower t).size = (1 + P.d ^ (2 * t)) * Fintype.card V := by
    rw [P.size_selfLoopPower_eq t hd]
    ring
  have hcard_le_size : (Fintype.card V : ℝ) ≤ (G.size : ℝ) := by
    have hcard_le_size_nat : Fintype.card V ≤ G.size := by
      unfold ConstraintGraph.size
      omega
    exact_mod_cast hcard_le_size_nat
  rw [hsize]
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hcard_le_size (Nat.cast_nonneg _)

/-- Assignment-level UNSAT of the finite self-looped power agrees with the
real-weighted self-looped UNSAT fraction. -/
theorem unsatFracOn_selfLoopPower_eq_selfLoopWeightedUnsatFracOn
    (P : PoweringData V S) (t : ℕ) (hd : 0 < P.d) [Nonempty V]
    (σ : Assignment V (P.BallAlphabet t)) :
    (P.selfLoopPower t).unsatFracOn σ =
      P.selfLoopWeightedUnsatFracOn t σ := by
  classical
  unfold ConstraintGraph.unsatFracOn
  rw [P.unsatCount_selfLoopPower t σ, P.numEdges_selfLoopPower t,
    P.sum_selfLoopMultiplicity_eq_denom t hd,
    P.selfLoopWeightedUnsatFracOn_eq_rejectMass t hd σ]
  rw [show ((∑ w ∈ P.selfLoopWalkSpace t,
        if (σ w.u, σ w.v) ∉ P.walkEdgeRel t w.u w.v
        then P.selfLoopMultiplicity t w else 0 : ℕ) : ℝ) /
        (P.selfLoopMultiplicityDenom t : ℝ) =
      (∑ w ∈ P.selfLoopWalkSpace t,
        ((if (σ w.u, σ w.v) ∉ P.walkEdgeRel t w.u w.v
          then P.selfLoopMultiplicity t w else 0 : ℕ) : ℝ)) /
        (P.selfLoopMultiplicityDenom t : ℝ) by
          push_cast
          rfl]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun w hw => ?_
  by_cases hrej : (σ w.u, σ w.v) ∉ P.walkEdgeRel t w.u w.v
  · simp [hrej, P.lazyWalkWeight_eq_selfLoopMultiplicity_div t hd w]
  · simp [hrej]

/-- The finite self-looped power realizes the weighted self-looped `UNSAT`
minimum exactly. -/
theorem UNSAT_selfLoopPower_eq_selfLoopUNSAT [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (hd : 0 < P.d) [Nonempty V] :
    (P.selfLoopPower t).UNSAT = P.selfLoopUNSAT t := by
  classical
  unfold ConstraintGraph.UNSAT selfLoopUNSAT
  apply le_antisymm
  · exact Finset.le_inf' _ _ fun σ _ => by
      rw [← P.unsatFracOn_selfLoopPower_eq_selfLoopWeightedUnsatFracOn t hd σ]
      exact Finset.inf'_le _ (Finset.mem_univ σ)
  · exact Finset.le_inf' _ _ fun σ _ => by
      rw [P.unsatFracOn_selfLoopPower_eq_selfLoopWeightedUnsatFracOn t hd σ]
      exact Finset.inf'_le _ (Finset.mem_univ σ)

/-- Finite-graph form of the self-looped amplification theorem, the soundness bound required
by `PowerContract`: the bound `lazy_UNSAT_selfLoopPower_ge_amplified` on `selfLoopUNSAT`
holds for `UNSAT` of the finite graph `selfLoopPower`, by
`UNSAT_selfLoopPower_eq_selfLoopUNSAT`. -/
theorem UNSAT_selfLoopPower_ge_amplified [Nonempty S] [Nonempty V]
    (P : PoweringData V S) (hd : 0 < P.d) (hd2 : 2 ≤ P.d)
    (t : ℕ) (base : ConstraintGraph V S)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (c1 c2 rho : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hmin_le_rho : min base.UNSAT (1 / t) ≤ rho)
    (hENpos : 0 < P.lazy_expectN t sigmaTilde)
    (hEN : c1 * Real.sqrt t * rho ≤
      P.lazy_expectN t sigmaTilde / P.selfLoopMassTotal t)
    (hEN2 : P.lazy_expectNcountSq t sigmaTilde / P.selfLoopMassTotal t
      ≤ c2 * Real.sqrt t * rho)
    (hmin : P.selfLoopWeightedUnsatFracOn t sigmaTilde = P.selfLoopUNSAT t)
    (hZtot : 0 < P.selfLoopMassTotal t)
    (hpopAnchor : ∀ m : V, P.popularOpinion t sigmaTilde m
      = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m)
    (hpopP : ∀ i ∈ middleWindow t, ∀ m : V,
      P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m
        = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (i - 1) m)
    (hpopS : ∀ i ∈ middleWindow t, ∀ m' : V,
      P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m'
        = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (t - i) m') :
    (P.lazyMoveProb ^ 2 * c1 ^ 2 / (2 * c2)) *
        Real.sqrt t * min base.UNSAT (1 / t) ≤
      (P.selfLoopPower t).UNSAT := by
  rw [P.UNSAT_selfLoopPower_eq_selfLoopUNSAT t hd]
  exact P.lazy_UNSAT_selfLoopPower_ge_amplified hd hd2 t base sigmaTilde
    c1 c2 rho hc1 hc2 hmin_le_rho hENpos hEN hEN2 hmin hZtot
    hpopAnchor hpopP hpopS

/-- **Finite-graph form of the self-looped amplification theorem for a decoder `σ`.**  The
analogue of `UNSAT_selfLoopPower_ge_amplified`: `lazy_UNSAT_selfLoopPower_ge_amplifiedOn`
holds for the finite graph `selfLoopPower`, by `UNSAT_selfLoopPower_eq_selfLoopUNSAT`.  It
needs no `hpopAnchor`/`hpopP`/`hpopS` hypotheses. -/
theorem UNSAT_selfLoopPower_ge_amplifiedOn [Nonempty S] [Nonempty V]
    (P : PoweringData V S) (hd : 0 < P.d) (hd2 : 2 ≤ P.d)
    (t : ℕ) (base : ConstraintGraph V S)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (c1 c2 rho : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hmin_le_rho : min base.UNSAT (1 / t) ≤ rho)
    (hENpos : 0 < P.lazy_expectNOn t sigmaTilde σ)
    (hEN : c1 * Real.sqrt t * rho ≤
      P.lazy_expectNOn t sigmaTilde σ / P.selfLoopMassTotal t)
    (hEN2 : P.lazy_expectNcountSqOn t σ / P.selfLoopMassTotal t
      ≤ c2 * Real.sqrt t * rho)
    (hmin : P.selfLoopWeightedUnsatFracOn t sigmaTilde = P.selfLoopUNSAT t)
    (hZtot : 0 < P.selfLoopMassTotal t) :
    (P.lazyMoveProb ^ 2 * c1 ^ 2 / (2 * c2)) *
        Real.sqrt t * min base.UNSAT (1 / t) ≤
      (P.selfLoopPower t).UNSAT := by
  rw [P.UNSAT_selfLoopPower_eq_selfLoopUNSAT t hd]
  exact P.lazy_UNSAT_selfLoopPower_ge_amplifiedOn hd hd2 t base sigmaTilde σ
    c1 c2 rho hc1 hc2 hmin_le_rho hENpos hEN hEN2 hmin hZtot

/-- **Finite-graph form of the amplification theorem with a scaled hit count** (used in the
dense case).  `lazy_UNSAT_selfLoopPower_ge_amplified_scaledOn` holds for the finite graph
`selfLoopPower`, by `UNSAT_selfLoopPower_eq_selfLoopUNSAT`.  The statement is that of
`UNSAT_selfLoopPower_ge_amplifiedOn` with the moment hypotheses scaled by `ww`. -/
theorem UNSAT_selfLoopPower_ge_amplified_scaledOn [Nonempty S] [Nonempty V]
    (P : PoweringData V S) (hd : 0 < P.d) (hd2 : 2 ≤ P.d)
    (t : ℕ) (base : ConstraintGraph V S)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (c1 c2 rho ww : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2) (hww0 : 0 < ww)
    (hmin_le_rho : min base.UNSAT (1 / t) ≤ rho)
    (hENpos : 0 < P.lazy_expectNOn t sigmaTilde σ)
    (hEN : c1 * Real.sqrt t * rho ≤
      ww * (P.lazy_expectNOn t sigmaTilde σ / P.selfLoopMassTotal t))
    (hEN2 : ww ^ 2 * (P.lazy_expectNcountSqOn t σ / P.selfLoopMassTotal t)
      ≤ c2 * Real.sqrt t * rho)
    (hmin : P.selfLoopWeightedUnsatFracOn t sigmaTilde = P.selfLoopUNSAT t)
    (hZtot : 0 < P.selfLoopMassTotal t) :
    (P.lazyMoveProb ^ 2 * c1 ^ 2 / (2 * c2)) *
        Real.sqrt t * min base.UNSAT (1 / t) ≤
      (P.selfLoopPower t).UNSAT := by
  rw [P.UNSAT_selfLoopPower_eq_selfLoopUNSAT t hd]
  exact P.lazy_UNSAT_selfLoopPower_ge_amplified_scaledOn hd hd2 t base sigmaTilde σ
    c1 c2 rho ww hc1 hc2 hww0 hmin_le_rho hENpos hEN hEN2 hmin hZtot

/-- Completeness of the finite self-looped power: a satisfying assignment for
the base `rel`-constraints lifts to a satisfying assignment for every replicated
self-looped powered edge. -/
theorem selfLoopPower_satisfies_liftAssignment (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V S)
    (hσ : ∀ x y : V, P.toGraph.Adj x y → (σ x, σ y) ∈ P.rel x y) :
    (P.selfLoopPower t).Satisfies (P.liftAssignment t σ) := by
  classical
  intro e he
  unfold selfLoopPower selfLoopPowerEdges at he
  rw [Multiset.mem_bind] at he
  obtain ⟨w, _hw, hew⟩ := he
  rw [Multiset.mem_replicate] at hew
  obtain ⟨_hmult, rfl⟩ := hew
  rw [ConstraintGraph.SatisfiesEdge, selfLoopPowerEdge, mem_walkEdgeRel]
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro i
    rfl
  · intro i
    rfl
  · intro x _ y _ hadj
    exact hσ x y hadj

/-- Satisfiability of the base `rel`-constraints implies satisfiability of the
finite self-looped power. -/
theorem selfLoopPower_satisfiable (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V S)
    (hσ : ∀ x y : V, P.toGraph.Adj x y → (σ x, σ y) ∈ P.rel x y) :
    (P.selfLoopPower t).Satisfiable :=
  ⟨P.liftAssignment t σ, P.selfLoopPower_satisfies_liftAssignment t σ hσ⟩

/-- Completeness in `UNSAT = 0` form for the finite self-looped power. -/
theorem UNSAT_selfLoopPower_eq_zero_of_unsat_eq_zero [Nonempty S]
    (P : PoweringData V S) (t : ℕ) (σ : Assignment V S)
    (hσ : ∀ x y : V, P.toGraph.Adj x y → (σ x, σ y) ∈ P.rel x y) :
    (P.selfLoopPower t).UNSAT = 0 :=
  (ConstraintGraph.UNSAT_eq_zero_iff_satisfiable (P.selfLoopPower t)).mpr
    (P.selfLoopPower_satisfiable t σ hσ)

end PoweringData

end
end PCP.Dinur
