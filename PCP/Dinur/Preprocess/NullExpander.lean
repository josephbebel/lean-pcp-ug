import PCP.Dinur.Preprocess.Basic
import PCP.Dinur.Spectral.GraphSum
import PCP.Dinur.Spectral.PerronAllOnes
import PCP.Repetition.ExpanderWalkHitter

/-!
# Null expanders: constant-degree expanders with always-satisfied constraints

This file builds a null expander on `Fin n` for Dinur's preprocessing: the self-looped spectral
expander obtained from the Reingold–Vadhan–Wigderson (RVW) zig-zag construction, with every edge
relabelled to carry the full (always satisfied) constraint `Finset.univ : Finset (S × S)`. The
result comes with a `SignedSpectralGapWitness`, its regularity, its self-loops, and the fact that
every assignment satisfies all of its edges (`unsatCount = 0` for all `σ`).

These are the expander edges of Dinur's `prep₂` (Corollary 2.4 and Definition 4.2 of I. Dinur,
*The PCP theorem by gap amplification*): adding them to a constraint graph dilutes its
violations without adding any, and supplies the spectral gap.

## The relabelling `nullifyTo`

The self-loops that `addSelfLoopsCount` adds to the RVW graph (`ConstraintGraph.loopEdge`) carry
the relation `∅`, and an edge with `rel = ∅` is never satisfied. So the graph is relabelled by
`nullifyTo S G : ConstraintGraph V S`, which keeps every edge's endpoints and replaces its
constraint by the full relation `Finset.univ`.

* `underlyingMultiset`, `adjCount`, `adjCountMatrix` and `IsRegularWithLoops` depend only on the
  endpoints, so they are unchanged by `nullifyTo`.
* Hence the `SignedSpectralGapWitness` transfers (`signedWitness_nullifyTo`), rebuilt through the
  criterion `signedWitness_of_quadGap` from the matrix equality `adjCountMatrix_nullifyTo`.
* Every edge of `nullifyTo S G` is always satisfied, so `unsatCount (nullifyTo S G) σ = 0` for
  every `σ`.

## The degree does not depend on `n`

The degree `nullExpanderDegree = RVWSpectralResidual.specDeg nullExpanderSeedDegree` and the
spectral bound `nullExpanderLam` depend only on the fixed field `ZMod 2503`, not on the number of
vertices `n`: this is a constant-degree expander family, as `prep₂` requires
(`exists_nullExpanderWithLoops_fixedParameters`).
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators RealInnerProductSpace

variable {V : Type*} {S₀ : Type*}

/-- The **null relabelling** of `G : ConstraintGraph V S₀` to the alphabet `S`: every edge keeps
its endpoints, and its constraint becomes the full relation `Finset.univ : Finset (S × S)`, which
every pair of values satisfies. -/
def nullifyTo (S : Type*) [Fintype S] (G : ConstraintGraph V S₀) : ConstraintGraph V S :=
  ⟨G.edges.map (fun e => ⟨e.fst, e.snd, (Finset.univ : Finset (S × S))⟩)⟩

section Transfer

variable {S : Type*} [Fintype S]

/-- `nullifyTo` leaves the underlying endpoint-pair multiset unchanged (only the
edge constraints are reset). -/
theorem underlyingMultiset_nullifyTo (G : ConstraintGraph V S₀) :
    (nullifyTo S G).underlyingMultiset = G.underlyingMultiset := by
  unfold underlyingMultiset nullifyTo
  rw [Multiset.map_map]
  rfl

variable [DecidableEq V]

/-- `adjCount` (an endpoint-only count) is unchanged by `nullifyTo`. -/
theorem adjCount_nullifyTo (G : ConstraintGraph V S₀) (i j : V) :
    (nullifyTo S G).adjCount i j = G.adjCount i j := by
  unfold adjCount
  rw [underlyingMultiset_nullifyTo]

/-- **The matrix equality.**  The adjacency matrix depends only on the underlying
endpoint multiset, so `nullifyTo` leaves it untouched:
`A(nullifyTo S G) = A(G)`. -/
theorem adjCountMatrix_nullifyTo (G : ConstraintGraph V S₀) :
    (nullifyTo S G).adjCountMatrix = G.adjCountMatrix := by
  ext i j
  simp only [adjCountMatrix, Matrix.of_apply]
  rw [adjCount_nullifyTo]

variable [Fintype V]

/-- Regularity transfers across `nullifyTo` (it is stated in terms of the
endpoint-only `adjCount` row-sum). -/
theorem isRegularWithLoops_nullifyTo {G : ConstraintGraph V S₀} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) : (nullifyTo S G).IsRegularWithLoops d := by
  intro i
  simp_rw [adjCount_nullifyTo]
  exact hreg i

omit [DecidableEq V] [Fintype V] in
/-- `nullifyTo` preserves `HasSelfLoops`: it only changes edge relations, so a loop in `G` is
still a loop. -/
theorem hasSelfLoops_nullifyTo {G : ConstraintGraph V S₀}
    (hloops : G.HasSelfLoops) : (nullifyTo S G).HasSelfLoops := by
  intro v
  obtain ⟨e, he, hfst, hsnd⟩ := hloops v
  refine ⟨⟨e.fst, e.snd, (Finset.univ : Finset (S × S))⟩, ?_, hfst, hsnd⟩
  unfold nullifyTo
  exact Multiset.mem_map.mpr ⟨e, he, rfl⟩

end Transfer

section Nullness

variable {S : Type*} [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
/-- Every edge of `nullifyTo S G` carries the full relation `Finset.univ`, so every assignment
satisfies it. -/
theorem satisfiesEdge_nullifyTo (G : ConstraintGraph V S₀) (σ : Assignment V S)
    (e : ConstraintEdge V S) (he : e ∈ (nullifyTo S G).edges) : SatisfiesEdge σ e := by
  obtain ⟨e0, _, rfl⟩ := Multiset.mem_map.mp he
  exact Finset.mem_univ _

/-- `unsatCount (nullifyTo S G) σ = 0` for every assignment `σ`, since every edge is always
satisfied. -/
theorem unsatCount_nullifyTo (G : ConstraintGraph V S₀) (σ : Assignment V S) :
    (nullifyTo S G).unsatCount σ = 0 := by
  unfold unsatCount unsatEdges
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro e he
  exact not_not.mpr (satisfiesEdge_nullifyTo G σ e he)

end Nullness

section Witness

variable {S : Type*} [Fintype S] [DecidableEq V] [Fintype V] [Nonempty V]

/-- **The spectral-gap witness transfers across `nullifyTo`.** Since
`A(nullifyTo S G) = A(G)` (`adjCountMatrix_nullifyTo`), the all-ones eigenvector and the gap
bound on the orthogonal complement carry over, and `signedWitness_of_quadGap` gives a witness for
the relabelled graph. -/
theorem signedWitness_nullifyTo {G : ConstraintGraph V S₀} {D : ℕ} {lam : ℝ}
    (W : SignedSpectralGapWitness G D lam) (hreg : G.IsRegularWithLoops D) :
    Nonempty (SignedSpectralGapWitness (nullifyTo S G) D lam) := by
  have hmat : (nullifyTo S G).adjCountMatrix = G.adjCountMatrix :=
    adjCountMatrix_nullifyTo G
  refine signedWitness_of_quadGap (nullifyTo S G) D lam W.lam_nonneg W.gap_lt ?_ ?_
  · rw [hmat]
    exact toEuclideanLin_adjCountMatrix_indicatorVec_univ_eq hreg
  · intro x hx
    rw [hmat]
    exact abs_quadForm_le_of_perp_allOnes W x hx

end Witness

/-! ## The null expander on `Fin n` -/

section ConcreteLoops

variable {S : Type*}

/-- Adding `c > 0` self-loops at every vertex gives `HasSelfLoops`. -/
theorem hasSelfLoops_addSelfLoopsCount (G : ConstraintGraph V S) [Fintype V] [DecidableEq V]
    {c : ℕ} (hc : 0 < c) : (addSelfLoopsCount G c).HasSelfLoops := by
  intro v
  refine ⟨loopEdge (S := S) v, ?_, rfl, rfl⟩
  unfold addSelfLoopsCount selfLoopEdges
  rw [Multiset.mem_add]
  refine Or.inr ?_
  rw [Multiset.mem_bind]
  refine ⟨v, Finset.mem_val.mpr (Finset.mem_univ v), ?_⟩
  exact Multiset.mem_replicate.mpr ⟨Nat.ne_of_gt hc, rfl⟩

end ConcreteLoops

/-- The degree of the RVW seed graph used for the null expander,
`Expanders.ZigZag.Dvalc` at `|ZMod 2503|`. -/
def nullExpanderSeedDegree : ℕ :=
  Expanders.ZigZag.Dvalc (Fintype.card (ZMod 2503))

/-- The RVW seed degree is at least two. -/
theorem two_le_nullExpanderSeedDegree : 2 ≤ nullExpanderSeedDegree := by
  unfold nullExpanderSeedDegree Expanders.ZigZag.Dvalc
  rw [ZMod.card 2503]
  norm_num

/-- The degree of the self-looped null expander, `RVWSpectralResidual.specDeg` of the seed degree.
It depends only on the field `ZMod 2503`, not on the vertex count or the alphabet. -/
def nullExpanderDegree : ℕ :=
  Expanders.ZigZag.RVWSpectralResidual.specDeg nullExpanderSeedDegree

/-- The spectral bound of the self-looped null expander, `RVWSpectralResidual.specLam` of the seed
degree, used with `nullExpanderDegree`. Like the degree, it depends only on `ZMod 2503`. -/
noncomputable def nullExpanderLam : ℝ :=
  Expanders.ZigZag.RVWSpectralResidual.specLam nullExpanderSeedDegree

/-- The null-expander degree is at least two. -/
theorem two_le_nullExpanderDegree : 2 ≤ nullExpanderDegree := by
  unfold nullExpanderDegree Expanders.ZigZag.RVWSpectralResidual.specDeg
  have hudeg : 0 < Expanders.ZigZag.uniformDeg nullExpanderSeedDegree :=
    Expanders.ZigZag.uniformDeg_pos two_le_nullExpanderSeedDegree
  omega

/-- The null-expander spectral bound is below the degree: `nullExpanderLam < nullExpanderDegree`. -/
theorem nullExpanderLam_lt_degree : nullExpanderLam < (nullExpanderDegree : ℝ) := by
  simpa only [nullExpanderLam, nullExpanderDegree] using
    Expanders.ZigZag.RVWSpectralResidual.specLam_lt two_le_nullExpanderSeedDegree

/-- **Null expanders with fixed parameters.** For every alphabet `S` and `n ≥ 2` there is a
constraint graph `X` on `Fin n` that is `IsRegularWithLoops` of degree `nullExpanderDegree ≥ 2`,
has self-loops, has every edge always satisfied (`∀ σ, X.unsatCount σ = 0`), and carries a
`SignedSpectralGapWitness X nullExpanderDegree nullExpanderLam`. The degree and the spectral bound
do not depend on `n` or `S`. -/
theorem exists_nullExpanderWithLoops_fixedParameters (S : Type*) [Fintype S] [DecidableEq S]
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ X : ConstraintGraph (Fin n) S,
      X.IsRegularWithLoops nullExpanderDegree ∧ 2 ≤ nullExpanderDegree ∧
        X.HasSelfLoops ∧ (∀ σ, X.unsatCount σ = 0) ∧
        Nonempty (SignedSpectralGapWitness X nullExpanderDegree nullExpanderLam) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcard2500 : 2500 ≤ Fintype.card (ZMod 2503) := by
    rw [ZMod.card 2503]
    norm_num
  have hD2 : 2 ≤ Expanders.ZigZag.Dvalc (Fintype.card (ZMod 2503)) := by
    simpa [nullExpanderSeedDegree] using two_le_nullExpanderSeedDegree
  set Dc := Expanders.ZigZag.Dvalc (Fintype.card (ZMod 2503)) with hDcdef
  set R := Expanders.ZigZag.rvwSpectralResidual_of_field (ZMod 2503) hcard2500 with hRdef
  set G0 := Expanders.ZigZag.supplyGraph hD2 R.Hgraph n with hG0def
  set c := Expanders.ZigZag.spectralLoopCount Dc with hcdef
  set G := addSelfLoopsCount G0 c with hGdef
  have hdegree : Expanders.ZigZag.RVWSpectralResidual.specDeg Dc = nullExpanderDegree := by
    unfold nullExpanderDegree nullExpanderSeedDegree
    rw [hDcdef]
  have hlam : Expanders.ZigZag.RVWSpectralResidual.specLam Dc = nullExpanderLam := by
    unfold nullExpanderLam nullExpanderSeedDegree
    rw [hDcdef]
  have hreg0 : G0.IsRegularWithLoops (Expanders.ZigZag.uniformDeg Dc) := by
    rw [hG0def]
    exact Expanders.ZigZag.supplyGraph_regular hD2 R.Hgraph n
  have hreg : G.IsRegularWithLoops nullExpanderDegree := by
    have h1 := isRegularWithLoops_addSelfLoopsCount hreg0 c
    have h2 : Expanders.ZigZag.uniformDeg Dc + 2 * c = nullExpanderDegree := by
      rw [← hdegree, hcdef]
      unfold Expanders.ZigZag.RVWSpectralResidual.specDeg
      rw [Expanders.ZigZag.two_mul_spectralLoopCount]
      ring
    rw [hGdef]
    simpa [h2] using h1
  have hcpos : 0 < c := by
    have htwoc : 2 * c = Expanders.ZigZag.uniformDeg Dc := by
      rw [hcdef, Expanders.ZigZag.two_mul_spectralLoopCount]
    have hudeg : 0 < Expanders.ZigZag.uniformDeg Dc := Expanders.ZigZag.uniformDeg_pos hD2
    omega
  have hloops : G.HasSelfLoops := by
    rw [hGdef]
    exact hasSelfLoops_addSelfLoopsCount G0 hcpos
  let X : ConstraintGraph (Fin n) S := nullifyTo S G
  have hW : Nonempty (SignedSpectralGapWitness X nullExpanderDegree nullExpanderLam) := by
    have hW0 :
        Nonempty (SignedSpectralGapWitness X (Expanders.ZigZag.RVWSpectralResidual.specDeg Dc)
          (Expanders.ZigZag.RVWSpectralResidual.specLam Dc)) :=
      signedWitness_nullifyTo (R.signedWitnessAt hD2 n hn) (by
        have hregD : G.IsRegularWithLoops (Expanders.ZigZag.RVWSpectralResidual.specDeg Dc) := by
          simpa [hdegree] using hreg
        exact hregD)
    simpa [hdegree, hlam] using hW0
  exact ⟨X, isRegularWithLoops_nullifyTo hreg, two_le_nullExpanderDegree,
    hasSelfLoops_nullifyTo hloops, fun σ => unsatCount_nullifyTo G σ, hW⟩

/-- `exists_nullExpanderWithLoops_fixedParameters` with the spectral bound `lam` existentially
quantified and the degree fixed to `nullExpanderDegree`. -/
theorem exists_nullExpanderWithLoops_fixedDegree (S : Type*) [Fintype S] [DecidableEq S]
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ (X : ConstraintGraph (Fin n) S) (lam : ℝ),
      X.IsRegularWithLoops nullExpanderDegree ∧ 2 ≤ nullExpanderDegree ∧
        X.HasSelfLoops ∧ (∀ σ, X.unsatCount σ = 0) ∧
        Nonempty (SignedSpectralGapWitness X nullExpanderDegree lam) := by
  obtain ⟨X, hreg, hD, hloops, hnull, hW⟩ :=
    exists_nullExpanderWithLoops_fixedParameters S n hn
  exact ⟨X, nullExpanderLam, hreg, hD, hloops, hnull, hW⟩

/-- **Null expanders with self-loops.** For every alphabet `S` and `n ≥ 2` there are a constraint
graph `X` on `Fin n`, a degree `D ≥ 2` and a bound `lam` such that `X` is `IsRegularWithLoops`
of degree `D`, has self-loops, has every edge always satisfied, and carries a
`SignedSpectralGapWitness X D lam`. The self-loops are needed for the powering theorem of
`PCP.Dinur.Powering.MultisetAmplification`. -/
theorem exists_nullExpanderWithLoops (S : Type*) [Fintype S] [DecidableEq S]
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ (X : ConstraintGraph (Fin n) S) (D : ℕ) (lam : ℝ),
      X.IsRegularWithLoops D ∧ 2 ≤ D ∧ X.HasSelfLoops ∧ (∀ σ, X.unsatCount σ = 0) ∧
        Nonempty (SignedSpectralGapWitness X D lam) := by
  obtain ⟨X, lam, hreg, hD, hloops, hnull, hW⟩ :=
    exists_nullExpanderWithLoops_fixedDegree S n hn
  exact ⟨X, nullExpanderDegree, lam, hreg, hD, hloops, hnull, hW⟩

/-- **Null expanders.** For every alphabet `S` and `n ≥ 2`, there is a constraint graph
`X : ConstraintGraph (Fin n) S` that is `IsRegularWithLoops` of some degree `D`, has every edge
always satisfied (`∀ σ, X.unsatCount σ = 0`, the completeness ingredient of `prep₂`), and carries
a `SignedSpectralGapWitness X D lam`.

`X` is the RVW zig-zag spectral expander from
`Expanders.ZigZag.rvwSpectralResidual_of_field (ZMod 2503)` with self-loops added, relabelled
by `nullifyTo`. The degree `D` produced by the proof is `nullExpanderDegree`, which does not depend
on `n` (`exists_nullExpanderWithLoops_fixedParameters`). -/
theorem exists_nullExpander (S : Type*) [Fintype S] [DecidableEq S] (n : ℕ) (hn : 2 ≤ n) :
    ∃ (X : ConstraintGraph (Fin n) S) (D : ℕ) (lam : ℝ),
      X.IsRegularWithLoops D ∧ (∀ σ, X.unsatCount σ = 0) ∧
        Nonempty (SignedSpectralGapWitness X D lam) := by
  obtain ⟨X, D, lam, hreg, _hD, _hloops, hnull, hW⟩ := exists_nullExpanderWithLoops S n hn
  exact ⟨X, D, lam, hreg, hnull, hW⟩

end ConstraintGraph
end
end PCP.Dinur
