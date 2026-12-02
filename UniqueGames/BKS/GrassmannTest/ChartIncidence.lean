import UniqueGames.AffinePatch.ProjectionCore
import Grassmann.Graph.NeighborChart
import Probability.Average.Fubini

/-!
# The finite projected-tuple count for the BKS random chart

For a fixed independent `(ell+1)`-family in the ambient Grassmann space, a
random coordinate projection sends its members to a uniform tuple in
`F₂^ell`.  Both adjacent `ell`-spaces have full projection when the first
`ell` projected vectors span and the final projected vector avoids the
hyperplane spanned by their common first `ell-1` members.

This file proves that projected-tuple event has probability at least `1/8`
(`projectedPairFull_avg_ge_eighth`).  It is the counting core of the estimate `0.288/4 > 0.07`
in the section “Shortcode Test vs Grassmann Test” of Barak–Kothari–Steurer (BKS), *Small-set
expansion in shortcode graph and the 2-to-2 conjecture*.  The passage from random projections to
these uniform images is proved in `UniqueGames.BKS.GrassmannTest.ProjectionIncidence`.
-/

noncomputable section

namespace UniqueGames.BKS

open Boolean Grassmann Boolean Grassmann

/-- The span of the first `k` vectors in a `(k+1)`-tuple. -/
def projectedPrefixSpan {U : Type*} [AddCommGroup U] [Module F2 U]
    {k : ℕ} (v : Fin (k + 1) → U) : Submodule F2 U :=
  Submodule.span F2 (Set.range (fun i : Fin k => v i.castSucc))

/-- For a pair `(v, w)` of a `(k+1)`-tuple and a vector: the tuple `v` spans, and `w` avoids the
hyperplane spanned by the first `k` members of `v`. -/
def ProjectedPairFull {U : Type*} [AddCommGroup U] [Module F2 U]
    {k : ℕ} (p : (Fin (k + 1) → U) × U) : Prop :=
  Submodule.span F2 (Set.range p.1) = ⊤ ∧ p.2 ∉ projectedPrefixSpan p.1

/-- A spanning `(k+1)`-tuple in a `(k+1)`-space has a `k`-dimensional prefix. -/
theorem projectedPrefixSpan_finrank {U : Type*} [AddCommGroup U] [Module F2 U]
    [Finite U] {k : ℕ} (hrank : Module.finrank F2 U = k + 1)
    (v : Fin (k + 1) → U) (hspan : Submodule.span F2 (Set.range v) = ⊤) :
    Module.finrank F2 (projectedPrefixSpan v) = k := by
  have hvLI : LinearIndependent F2 v := by
    rw [linearIndependent_iff_card_le_finrank_span]
    rw [show Set.finrank F2 (Set.range v) =
      Module.finrank F2 (Submodule.span F2 (Set.range v)) from rfl]
    rw [hspan, finrank_top, hrank]
    simp
  have hpLI : LinearIndependent F2 (fun i : Fin k => v i.castSucc) := by
    exact hvLI.comp Fin.castSucc (Fin.castSucc_injective k)
  unfold projectedPrefixSpan
  have h := finrank_span_eq_card hpLI
  rw [Fintype.card_fin] at h
  exact h

/-- Exactly half the vectors avoid the prefix hyperplane of a spanning tuple. -/
theorem avg_notMem_projectedPrefixSpan_eq_half
    {U : Type*} [AddCommGroup U] [Module F2 U] [Fintype U] [DecidableEq U]
    {k : ℕ} (hrank : Module.finrank F2 U = k + 1)
    (v : Fin (k + 1) → U) (hspan : Submodule.span F2 (Set.range v) = ⊤) :
    Probability.avg (fun y : U => if y ∉ projectedPrefixSpan v then (1 : ℝ) else 0) = 1 / 2 := by
  classical
  rw [Probability.avg_dite_indicator]
  have hcount := card_filter_mem_notMem
    (⊤ : Submodule F2 U) (projectedPrefixSpan v)
  simp only [Submodule.mem_top, true_and] at hcount
  rw [inf_eq_right.mpr le_top, finrank_top, hrank,
    projectedPrefixSpan_finrank hrank v hspan] at hcount
  have hsub : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by
    rw [pow_succ]
    omega
  rw [hsub] at hcount
  rw [hcount]
  have hcard : Fintype.card U = 2 ^ (k + 1) := by
    rw [Module.card_eq_pow_finrank (K := F2), hrank]
    simp
  rw [hcard, pow_succ]
  push_cast
  field_simp

/-- The average spanning indicator is the spanning fraction used by the
binary tuple-count theorem. -/
theorem avg_spanningIndicator_eq_spanFraction
    {U : Type*} [AddCommGroup U] [Module F2 U] [Fintype U] [DecidableEq U]
    (k : ℕ) :
    Probability.avg (fun v : Fin k → U =>
      if Submodule.span F2 (Set.range v) = ⊤ then (1 : ℝ) else 0) =
      UniqueGames.ProjectionCore.spanFraction U k := by
  classical
  unfold Probability.avg UniqueGames.ProjectionCore.spanFraction
  simp

/-- **BKS finite projected-tuple incidence estimate.**  The event making both
projected endpoints full has probability at least `1/8`, stronger than the
paper's required `0.288/4 > 0.07`. -/
theorem projectedPairFull_avg_ge_eighth
    {U : Type*} [AddCommGroup U] [Module F2 U] [Fintype U] [DecidableEq U]
    {k : ℕ} (hrank : Module.finrank F2 U = k + 1) :
    1 / 8 ≤ Probability.avg (fun p : (Fin (k + 1) → U) × U =>
      if ProjectedPairFull p then (1 : ℝ) else 0) := by
  classical
  rw [Probability.avg_prod_eq_avg_avg
    (f := fun v : Fin (k + 1) → U => fun y : U =>
      if ProjectedPairFull (v, y) then (1 : ℝ) else 0)]
  have hinner : (fun v : Fin (k + 1) → U =>
      Probability.avg (fun y : U => if ProjectedPairFull (v, y) then (1 : ℝ) else 0)) =
      fun v => if Submodule.span F2 (Set.range v) = ⊤ then (1 / 2 : ℝ) else 0 := by
    funext v
    by_cases hspan : Submodule.span F2 (Set.range v) = ⊤
    · simp only [ProjectedPairFull, hspan, true_and]
      exact avg_notMem_projectedPrefixSpan_eq_half hrank v hspan
    · simp [ProjectedPairFull, hspan, Probability.avg]
  rw [hinner]
  have hfactor : Probability.avg (fun v : Fin (k + 1) → U =>
      if Submodule.span F2 (Set.range v) = ⊤ then (1 / 2 : ℝ) else 0) =
      (1 / 2 : ℝ) * Probability.avg (fun v : Fin (k + 1) → U =>
        if Submodule.span F2 (Set.range v) = ⊤ then (1 : ℝ) else 0) := by
    rw [← Probability.avg_mul_left]
    apply Probability.avg_eq_of_const
    intro v
    by_cases hspan : Submodule.span F2 (Set.range v) = ⊤ <;> simp [hspan]
  rw [hfactor, avg_spanningIndicator_eq_spanFraction]
  have hquarter : (1 : ℝ) / 4 ≤
      UniqueGames.ProjectionCore.spanFraction U (k + 1) :=
    UniqueGames.ProjectionCore.spanFraction_ge_quarter U (by rw [hrank])
  nlinarith

end UniqueGames.BKS
