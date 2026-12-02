import ForMathlib.LinearAlgebra.HermitianMinMax
import PCP.Dinur.Powering.Basic
import PCP.Dinur.Spectral.CountedSelfLoop
import PCP.Dinur.Spectral.PerronAllOnes
import PCP.Dinur.Cheeger.SweepEigen
import PCP.Dinur.Amplification.BaseGraphBridge
import PCP.Dinur.Spectral.GraphSum
import Expanders.ZigZag.Dinur.Spectral

/-!
# The expander side for the powering step-3/4 adapters

The step-3/4 adapters of Dinur's gap-amplification chain consume a
`SignedSpectralGapWitness PX.baseGraph (2 * PX.d) lamX` — the *dart-graph* signed
spectral-gap witness of a `PoweringData PX` whose underlying graph `PX.toGraph` is
a **simple** graph.  Recall the dart/orientation-doubling convention
(`PoweringData.adjCountMatrix_baseGraph_eq`):

  `adjCountMatrix PX.baseGraph = 2 • (PX.toGraph.adjMatrix ℝ)`.

So a witness for `PX.baseGraph` at degree `2·d` and eigenvalue bound `2·lam` is
exactly a *simple-graph spectral expander* `PX.toGraph` (degree `d`, adjacency
second eigenvalue `≤ lam`), doubled through the dart form.

## Contents

* **`rvwPoweringData`** — build a `PoweringData V S` from a simple `d`-regular graph
  `G` and a per-pair relation `rel`.
* **`rvwPoweringData_signedWitness`** — THE KEYSTONE BRIDGE (`sorry`-free): from a
  two-sided adjacency quadratic-form gap bound `≤ lam` on `𝟙⊥` for the *simple*
  graph `G` (with `lam < d`), produce
  `SignedSpectralGapWitness (rvwPoweringData G d hreg rel).baseGraph (2·d) (2·lam)`.
  This routes through the sign-free keystone `signedWitness_of_quadGap`
  (`Spectral/GraphSum.lean`); the doubling factor `2` of the dart form is absorbed
  into `D := 2·d`, `lam' := 2·lam`.
* **`completeGraphPoweringData` / `completeGraphPoweringData_signedWitness`** — a
  fully `sorry`-free *concrete* inhabitant of deliverable C, on a controllable-size
  vertex type `Fin n` (`n ≥ 3`): the complete graph `⊤` is a genuine simple
  spectral expander (adjacency `J − I`, so `|⟪x, A x⟫| = ‖x‖²` on `𝟙⊥`), giving
  `SignedSpectralGapWitness _ (2·(n−1)) (2·1)`.  Its degree `n−1` is **not**
  constant, so it demonstrates inhabitability of the witness shape but is not the
  constant-degree expander the gap-amplification blow-up needs.
* **`abs_quadForm_le_of_addSelfLoopsCount_bound`** — a general, `sorry`-free
  self-loop-shift reversal (see below).

## Retired: the RVW-sourced simple-graph route

An earlier version of this file carried a `sorry`'d theorem
`exists_rvwSimpleExpander_quadGap` claiming, for every `n ≥ 2`, a *simple*
constant-degree spectral expander on `Fin n` extracted from the RVW/zig-zag
residual, plus a wrapper `exists_rvwPoweringData_signedWitness` threading it
through the keystone bridge above. Both have been **removed**, not merely left
`sorry`, because the underlying claim is **false**, not merely unproven:

* At `n = 2`, any simple graph witnessing the statement is forced to be `K₂`
  (the only regular simple graph on two vertices with `0 ≤ lam < d`), and taking
  `x = (1, -1)` (orthogonal to the all-ones vector) gives `|⟪x, Ax⟫| = ‖x‖²`,
  forcing `lam ≥ 1 = d`, contradicting `lam < d`. No construction can prove the
  declaration as stated.
* Independently of falsity, the statement's quantifier order (`d`, `lam` chosen
  *after* `n`) does not even express a constant-degree family, so proving it
  would not have supplied what the gap-amplification uniform constants need.
* The RVW residual's own packaging
  (`Expanders.ZigZag.RVWSpectralResidual.signedWitnessAt`, `Expanders/ZigZag/Dinur/Spectral.lean`)
  certifies a spectral gap only for the **multigraph**
  `addSelfLoopsCount (supplyGraph hD H n) (spectralLoopCount D)`, whose
  `adjCountMatrix` has a nonzero diagonal and off-diagonal entries that can
  exceed `1` (`supplyGraph`'s `mapVertices` collapses edges along the
  non-injective `balancedSurj` quotient) — it is a genuine multigraph by
  construction, not a `SimpleGraph` in disguise, so it can never instantiate the
  removed theorem's existential witness.

The active, already-proved fixed-parameter Dinur route does **not** need a
simple-graph extraction at all: it consumes the RVW multigraph directly via
`exists_nullExpanderWithLoops_fixedParameters` (`PCP/Dinur/Preprocess/NullExpander.lean`)
and the occurrence-native powering step
(`PCP/Dinur/MainStep/Occurrence.lean`, `UNSAT_power_add_expander_ge_amplified_uniform_constants`;
`PCP/Dinur/MainStep/RoutedOccurrence.lean`,
`exists_routedPrep1_occurrence_longCode_fixedDegree_constant_step`), which works
with occurrence multisets throughout (parallel edges and self-loops are
first-class, `signedSpectralGapWitness_add` needs no edge-disjointness) and so
never required a `SimpleGraph` witness in the first place. Removing the false
theorem therefore opens no new gap in the Dinur proof; it deletes a dead,
inaccurate alternate route to a deliverable the occurrence-native construction
already supplies.

## The edge-disjointness seam (not built; flagged)

The honest Dinur step-3 sum `G + X` places the expander edges `X` on the *same*
vertex set as the instance graph `G`.  Requiring `Disjoint G.toGraph X.toGraph`
(as simple graphs) is generally FALSE — the expander and the instance will share
edges — and forcing disjointness would require either subdividing/complementing
the expander or generalising the `+`-sum to non-disjoint multiset unions.  The
graph-sum witness producer used downstream (`signedSpectralGapWitness_add`,
`Spectral/GraphSum.lean`) already works with the multiset `+`-sum and needs NO
disjointness, so no disjointifier is built here.  This is recorded as an open seam,
not an obstruction to the present deliverable.
-/

namespace PCP
namespace Dinur
namespace ConstraintGraph

open scoped BigOperators RealInnerProductSpace
open Matrix Finset

variable {V S : Type*} [Fintype V] [DecidableEq V]

/-! ## The `PoweringData` from a simple regular graph -/

/-- Build a `PoweringData V S` from a simple `d`-regular graph `G` and a per-pair
constraint relation `rel`.  The decidability of adjacency is taken from the
ambient `DecidableRel G.Adj` instance (so `toGraph.adjMatrix = G.adjMatrix`
definitionally, matching the ambient instance). -/
noncomputable def rvwPoweringData (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hreg : G.IsRegularOfDegree d) (rel : V → V → Finset (S × S)) :
    PoweringData V S where
  toGraph := G
  decAdj := inferInstance
  d := d
  regular := hreg
  rel := rel

/-! ## The keystone bridge: simple-graph spectral gap → dart-graph signed witness -/

/-- **THE KEYSTONE BRIDGE.**  Given a simple `d`-regular graph `G` whose adjacency
quadratic form obeys the two-sided gap bound `|⟪x, A_G x⟫| ≤ lam‖x‖²` on the
orthogonal complement of the all-ones vector (with `lam < d`), the dart graph
`(rvwPoweringData G d hreg rel).baseGraph` admits a
`SignedSpectralGapWitness` at degree `2·d` and eigenvalue bound `2·lam`.

The doubling is exactly the dart/orientation convention
`adjCountMatrix baseGraph = 2 • adjMatrix G`: the quadratic form of the base graph
is `2·` that of `G`, its regularity is `2·d`, and the top eigenvalue is `2·d`.
The witness is assembled by the sign-free keystone `signedWitness_of_quadGap` — no
irreducibility / Perron-uniqueness input. -/
theorem rvwPoweringData_signedWitness [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (hreg : G.IsRegularOfDegree d)
    (rel : V → V → Finset (S × S)) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlt : lam < (d : ℝ))
    (hquad : ∀ x : EuclideanSpace ℝ V,
        ⟪indicatorVec (Finset.univ : Finset V), x⟫ = 0 →
          |⟪x, Matrix.toEuclideanLin (G.adjMatrix ℝ) x⟫| ≤ lam * ‖x‖ ^ 2) :
    Nonempty (SignedSpectralGapWitness
        (rvwPoweringData G d hreg rel).baseGraph (2 * d) (2 * lam)) := by
  set P : PoweringData V S := rvwPoweringData G d hreg rel with hP
  have hreg2 : P.baseGraph.IsRegularWithLoops (2 * d) :=
    P.isRegularWithLoops_baseGraph_two_mul
  have hone : Matrix.toEuclideanLin P.baseGraph.adjCountMatrix
        (indicatorVec (Finset.univ : Finset V))
      = ((2 * d : ℕ) : ℝ) • indicatorVec (Finset.univ : Finset V) :=
    toEuclideanLin_adjCountMatrix_indicatorVec_univ_eq hreg2
  have hltD : (2 * lam) < ((2 * d : ℕ) : ℝ) := by push_cast; linarith
  have hquad' : ∀ x : EuclideanSpace ℝ V,
      ⟪indicatorVec (Finset.univ : Finset V), x⟫ = 0 →
        |⟪x, Matrix.toEuclideanLin P.baseGraph.adjCountMatrix x⟫| ≤ (2 * lam) * ‖x‖ ^ 2 := by
    intro x hx
    have hval : ⟪x, Matrix.toEuclideanLin P.baseGraph.adjCountMatrix x⟫
        = 2 * ⟪x, Matrix.toEuclideanLin (G.adjMatrix ℝ) x⟫ := by
      rw [P.adjCountMatrix_baseGraph_eq, map_smul, LinearMap.smul_apply,
        real_inner_smul_right]
      rfl
    rw [hval, abs_mul, show |(2 : ℝ)| = 2 from by norm_num]
    have hb := hquad x hx
    nlinarith [hb, abs_nonneg (⟪x, Matrix.toEuclideanLin (G.adjMatrix ℝ) x⟫)]
  exact signedWitness_of_quadGap P.baseGraph (2 * d) (2 * lam) (by positivity) hltD hone hquad'

/-! ## The complete graph: a concrete `sorry`-free inhabitant of deliverable C -/

/-- The all-ones-minus-diagonal double sum for the complete graph:
`⟪x, A_⊤ x⟫ = (∑ i, x i)² − ∑ i, x i²`, since `A_⊤ = J − I`. -/
theorem quadForm_adjMatrix_top (x : EuclideanSpace ℝ V) :
    ⟪x, Matrix.toEuclideanLin ((⊤ : SimpleGraph V).adjMatrix ℝ) x⟫
      = (∑ i, x i) ^ 2 - ∑ i, x i ^ 2 := by
  rw [quadForm_eq_double_sum]
  have hsummand : ∀ i j : V,
      ((⊤ : SimpleGraph V).adjMatrix ℝ) i j * x i * x j
        = x i * x j - (if i = j then x i * x j else 0) := by
    intro i j
    rw [SimpleGraph.adjMatrix_top, Matrix.of_apply]
    by_cases h : i = j <;> simp [h]
  have h1 : (∑ i, ∑ j : V, x i * x j) = (∑ i, x i) ^ 2 := by
    rw [← Finset.sum_mul_sum, sq]
  have h2 : (∑ i, ∑ j : V, (if i = j then x i * x j else 0)) = ∑ i, x i ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_ite_eq univ i (fun j => x i * x j)]
    simp [sq]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hsummand i j))]
  simp_rw [Finset.sum_sub_distrib]
  rw [h1, h2]

omit [DecidableEq V] in
/-- `∑ i, x i ² = ‖x‖²` in `EuclideanSpace ℝ V`. -/
theorem sum_sq_eq_normSq (x : EuclideanSpace ℝ V) :
    (∑ i, x i ^ 2) = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.star_apply, star_trivial]
  rw [sq]

/-- **The complete-graph adjacency spectral gap on `𝟙⊥`.**  On the orthogonal
complement of the all-ones vector, `A_⊤ = J − I` acts as `−I` (since `J` kills
`𝟙⊥`), so `|⟪x, A_⊤ x⟫| = ‖x‖² ≤ 1·‖x‖²`. -/
theorem quadForm_top_perp_le (x : EuclideanSpace ℝ V)
    (hx : ⟪indicatorVec (Finset.univ : Finset V), x⟫ = 0) :
    |⟪x, Matrix.toEuclideanLin ((⊤ : SimpleGraph V).adjMatrix ℝ) x⟫| ≤ 1 * ‖x‖ ^ 2 := by
  have hsum : (∑ i, x i) = 0 := by
    rw [← inner_indicatorVec_univ_eq_sum]; exact hx
  have hval : ⟪x, Matrix.toEuclideanLin ((⊤ : SimpleGraph V).adjMatrix ℝ) x⟫
      = -‖x‖ ^ 2 := by
    rw [quadForm_adjMatrix_top, hsum, sum_sq_eq_normSq]; ring
  rw [hval, abs_neg, abs_of_nonneg (sq_nonneg _), one_mul]

/-- `(⊤ : SimpleGraph (Fin n))` is `(n − 1)`-regular. -/
theorem top_isRegular_fin (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 1) := by
  simpa [Fintype.card_fin] using
    (SimpleGraph.IsRegularOfDegree.top (V := Fin n))

/-- **A concrete `PoweringData` on `Fin n` from the complete graph** (degree
`n − 1`), for any per-pair relation `rel`. -/
noncomputable def completeGraphPoweringData (n : ℕ)
    (rel : Fin n → Fin n → Finset (S × S)) : PoweringData (Fin n) S :=
  rvwPoweringData (⊤ : SimpleGraph (Fin n)) (n - 1) (top_isRegular_fin n) rel

/-- **Deliverable C, concrete and `sorry`-free.**  For every `n ≥ 3` and every
per-pair relation `rel`, the complete-graph dart graph admits a
`SignedSpectralGapWitness` at degree `2·(n − 1)` and eigenvalue bound `2·1 = 2`.
(Not a constant-degree expander — the degree is `n − 1` — but a genuine
`sorry`-free inhabitant of the witness shape on a controllable-size `Fin n`.) -/
theorem completeGraphPoweringData_signedWitness (n : ℕ) (hn : 3 ≤ n)
    (rel : Fin n → Fin n → Finset (S × S)) :
    Nonempty (SignedSpectralGapWitness
        (completeGraphPoweringData n rel).baseGraph (2 * (n - 1)) (2 * 1)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hlt : (1 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 1 < n - 1 := by omega
    exact_mod_cast this
  exact rvwPoweringData_signedWitness (⊤ : SimpleGraph (Fin n)) (n - 1)
    (top_isRegular_fin n) rel 1 (by norm_num) hlt
    (fun x hx => quadForm_top_perp_le x hx)

/-! ## The self-loop-shift reversal (the "easy half" of the RVW-sourcing obstruction)

Adding `c` self-loops to a constraint graph shifts its adjacency quadratic form by
exactly `2c·‖x‖²` pointwise (`adjCountMatrix_addSelfLoopsCount` supplies the matrix
identity `A(G + c loops) = A(G) + (2c)·I`; `ForMathlib.Spectral.quadForm_add_smul_one`
supplies the induced quadratic-form shift).  Consequently a two-sided
quadratic-gap bound on the SELF-LOOPED graph transports DIRECTLY to a two-sided
bound on the un-looped graph, at the shifted eigenvalue `lam + 2c`. This is a
clean, general, `sorry`-free fact (`abs_quadForm_le_of_addSelfLoopsCount_bound`
below), proved once and for all regardless of the source of the self-looped
bound.

**Why this does NOT, by itself, resolve the RVW-sourcing obstruction.**  Applying
it to the RVW residual's own self-loop count (`c = spectralLoopCount D`, chosen so
`2c = uniformDeg D` — exactly the un-looped `supplyGraph`'s own degree `d`) gives a
shifted bound `lam' = lam + 2c ≥ 2c = d`, which VIOLATES the strict-gap
requirement `lam' < d` that a genuine spectral-expander witness needs.  This is
not a proof-engineering gap but a mathematical fact: reversing the self-loop step
can only recover a two-sided bound of size `lam + 2c`, and the entire *purpose*
of adding `d` self-loops was to convert a one-sided (edge-expansion / Cheeger)
control of `supplyGraph` into a two-sided control of the shifted graph, precisely
because `supplyGraph` itself is NOT known to satisfy any two-sided spectral gap
(its most negative eigenvalue is uncontrolled). No amount of diagonal-shift
algebra can manufacture a two-sided gap that was never established for the
un-shifted graph. -/

/-- **Self-loop-shift reversal.**  A two-sided quadratic-form gap bound `lam` on
the self-looped graph `addSelfLoopsCount G c` (restricted to `𝟙⊥`) transports to a
two-sided bound `lam + 2c` on the un-looped `G` itself. Sharp/general, but (per the
module-level note above) the resulting bound `lam + 2c` is generally NOT small
enough relative to `G`'s own degree to serve as a spectral-expander witness for
`G` — reversing a self-loop padding cannot manufacture a two-sided gap that was
never available for the un-padded graph. -/
theorem abs_quadForm_le_of_addSelfLoopsCount_bound
    (G : ConstraintGraph V S) (c : ℕ) (lam : ℝ)
    (hb : ∀ x : EuclideanSpace ℝ V,
        ⟪indicatorVec (Finset.univ : Finset V), x⟫ = 0 →
          |⟪x, Matrix.toEuclideanLin (addSelfLoopsCount G c).adjCountMatrix x⟫|
            ≤ lam * ‖x‖ ^ 2) :
    ∀ x : EuclideanSpace ℝ V,
        ⟪indicatorVec (Finset.univ : Finset V), x⟫ = 0 →
          |⟪x, Matrix.toEuclideanLin G.adjCountMatrix x⟫| ≤ (lam + 2 * c) * ‖x‖ ^ 2 := by
  intro x hx
  have hshift : ⟪x, Matrix.toEuclideanLin (addSelfLoopsCount G c).adjCountMatrix x⟫
      = ⟪x, Matrix.toEuclideanLin G.adjCountMatrix x⟫ + (2 * c : ℝ) * ‖x‖ ^ 2 := by
    rw [adjCountMatrix_addSelfLoopsCount]
    have h := ForMathlib.Spectral.quadForm_add_smul_one G.adjCountMatrix ((2 * c : ℕ) : ℝ) x
    push_cast at h ⊢
    rw [h]
  have key := hb x hx
  rw [hshift, abs_le] at key
  rw [abs_le]
  have hc0 : (0 : ℝ) ≤ (2 * c : ℝ) := by positivity
  exact ⟨by nlinarith [key.1, key.2], by nlinarith [key.1, key.2]⟩

end ConstraintGraph
end Dinur
end PCP
