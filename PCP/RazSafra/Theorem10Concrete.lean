import PCP.RazSafra.Lemma2Bridge
import PCP.RazSafra.Lemma4.Existence
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Theorem 10 of Raz–Safra for `d = 3` on concrete planes

Raz–Safra ("A sub-constant error-probability low-degree test", STOC 1997; RS97 below), Theorem 10:
a pairwise-consistent plane table is globally consistent. The theorem
`rs97_theorem10_of_graphPartition_and_interpolation` (in `PCP.RazSafra.Lemma2Bridge`) derives
Theorem 10 from the Lemma 2 graph-deletion argument, taking three inputs as hypotheses:

* `interp`: the Lemma 4 **interpolation** step: a large, internally consistent clique `Y` of
  planes admits a single global polynomial restricting to the table on every plane of `Y`;
* `default`: every plane carries *some* matching global polynomial;
* `hβoff`: the off-diagonal non-transitivity bound `β` of the consistency graph (the content of
  RS97 **Claim 3**).

This file specialises that theorem to the concrete geometry of the paper: planes are
`AffPlane F 3`, the global-polynomial type is the finite type of total-degree-`≤ 3·r`
polynomials in `MvPolynomial (Fin 3) F`, and the abstract `restrictsTo` is
`restrictsToPlane`. The hypothesis `interp` is derived from the Lemma 4 existence theorem
`rs97_lemma4_existence` (`PCP.RazSafra.Lemma4.Existence`).

## Implementation notes

`rs97_theorem10_of_graphPartition_and_interpolation` requires `[Fintype GlobalPoly]` (its
conclusion `IsGloballyConsistentAtLeast` counts label-equal plane pairs). The full
`MvPolynomial (Fin 3) F` is infinite, so the global-polynomial type is the submodule
`MvPolynomial.restrictTotalDegree (Fin 3) F (3·r)` of total-degree-`≤ 3·r` polynomials, a finite
type because it is a finite module over the finite field `F` (`Module.finite_of_finite`). The
degree bound `3·r` is the output of `rs97_lemma4_existence` (the per-variable versus
total-degree gap `d·r` with `d = 3`).

How the three inputs are supplied:

* `interp`: derived. Given a clique `Y` all of whose pairs are `consistencyGraph`-edges, the
  caller supplies (i) the conversion of a consistency-graph edge into the relation
  `planesAgreeOnInter` (`hAgreeInter`), and (ii) the line-low-degree property
  `LowDegreeOnLines (coverValue Y T) r` for the clique (`hLDL`). Then `rs97_lemma4_existence`
  produces a global polynomial of total degree `≤ 3·r`. The total-degree-`≤ r` form of Lemma 4
  is stated over `RS97Encoding F 3 r` in `PCP.RazSafra.LowDegreeTest` and
  `PCP.RazSafra.Lemma4.DirectionDensity`.
* `default`: derived from the existence step applied to the singleton clique `{p}`.
* `hβoff`: an explicit hypothesis. The concrete `F³` incidence count of RS97 Claim 3 is
  `rs97_claim3_fiberModel` / `rs97_claim3_betaBound` (`PCP.RazSafra.Claim3`); this file does
  not connect it to the `consistencyGraph` of an arbitrary `IncidenceStructure`.

So `rs97_theorem10_of_concrete_inputs` replaces `interp` by the geometric hypotheses
`hAgreeInter` and `hLDL`, with the global-polynomial degree tracked as `3·r`.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open Probability (eventProb)

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ### Finiteness of the concrete plane type

`AffPlane F d` is three copies of `Fin d → F`, hence finite, with decidable equality, and
nonempty whenever `F` is. We give the equivalence to the product and derive the three instances
that Theorem 10 needs at the concrete plane type. -/

/-- `AffPlane F d` is equivalent to the triple of its three vector fields. -/
def AffPlane.equivProd (F : Type*) (d : ℕ) :
    AffPlane F d ≃ ((Fin d → F) × (Fin d → F) × (Fin d → F)) where
  toFun p := (p.base, p.dir1, p.dir2)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv := by intro p; cases p; rfl
  right_inv := by intro t; rfl

instance instFintypeAffPlane {F : Type*} [Fintype F] (d : ℕ) :
    Fintype (AffPlane F d) :=
  Fintype.ofEquiv _ (AffPlane.equivProd F d).symm

instance instDecidableEqAffPlane {F : Type*} [DecidableEq F] (d : ℕ) :
    DecidableEq (AffPlane F d) :=
  fun _ _ => decidable_of_iff _ (AffPlane.equivProd F d).injective.eq_iff

instance instNonemptyAffPlane {F : Type*} [Nonempty F] (d : ℕ) :
    Nonempty (AffPlane F d) :=
  ⟨⟨fun _ => Classical.arbitrary F, fun _ => Classical.arbitrary F,
    fun _ => Classical.arbitrary F⟩⟩

/-! ### The finite global-polynomial type

The total-degree-`≤ N` polynomials in `MvPolynomial (Fin 3) F`, packaged as a
finite type (finite module over the finite field `F`). -/

/-- The submodule (as a type) of total-degree-`≤ N` polynomials in three
variables over `F`: a finite global-polynomial type. -/
abbrev BoundedPoly (F : Type*) [Field F] (N : ℕ) : Type _ :=
  ↥(MvPolynomial.restrictTotalDegree (Fin 3) F N)

instance instFiniteBoundedPoly {F : Type*} [Field F] [Fintype F] (N : ℕ) :
    Finite (BoundedPoly F N) :=
  Module.finite_of_finite F

noncomputable instance instFintypeBoundedPoly
    {F : Type*} [Field F] [Fintype F] (N : ℕ) :
    Fintype (BoundedPoly F N) :=
  Fintype.ofFinite _

noncomputable instance instDecidableEqBoundedPoly
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (N : ℕ) :
    DecidableEq (BoundedPoly F N) := by
  classical
  infer_instance

/-- A total-degree-`≤ N` polynomial, as an element of the bounded subtype. -/
def BoundedPoly.mk {F : Type*} [Field F] {N : ℕ}
    (g : MvPolynomial (Fin 3) F) (hg : g.totalDegree ≤ N) : BoundedPoly F N :=
  ⟨g, (MvPolynomial.mem_restrictTotalDegree (Fin 3) N g).mpr hg⟩

/-! ### The concrete restriction predicate and the interpolation step -/

/--
**Concrete restriction predicate.**  For a fixed table assignment
`T : AffPlane F 3 → MvPolynomial (Fin 2) F` and degree budget `N = 3·r`, a bounded
global polynomial `g` "restricts to" a plane `p` exactly when its underlying
polynomial is `restrictsToPlane (↑g) p (T p)`.  This is the
concrete instance of the abstract `restrictsTo : Plane → GlobalPoly → Prop`
hypothesis of `rs97_theorem10_of_graphPartition_and_interpolation`.
-/
def concreteRestrictsTo
    (T : AffPlane F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (p : AffPlane F 3) (g : BoundedPoly F (3 * r)) : Prop :=
  restrictsToPlane (g : MvPolynomial (Fin 3) F) p (T p)

/--
**The Lemma 4 interpolation step over concrete planes.**

For a clique `Y` of planes all of whose pairs are consistency-graph edges, suppose
that (i) each such edge converts to the relation `planesAgreeOnInter`
(`hAgreeInter`) and (ii) the clique's cover value is degree-`≤r` on every
axis-parallel line (`hLDL`).  Then there is a single bounded global polynomial
restricting to `T` on every plane of `Y` (in the `concreteRestrictsTo` sense).

This is the shape of the `interp` hypothesis of
`rs97_theorem10_of_graphPartition_and_interpolation`.  It is
proved by `rs97_lemma4_existence`; the degree bound `3*r` is the output of the
axis-line reconstruction.
-/
theorem concrete_interp_of_lowDegreeOnLines
    {Line : Type*}
    (S : IncidenceStructure Line (AffPlane F 3))
    (agreeLine : AgreeOnLine Line (MvPolynomial (Fin 2) F))
    (Ttab : ConsistencyTable (AffPlane F 3) (MvPolynomial (Fin 2) F))
    (T : AffPlane F 3 → MvPolynomial (Fin 2) F)
    (r : ℕ)
    (hAgreeInter : ∀ p q : AffPlane F 3,
      consistencyGraph S agreeLine Ttab p q → planesAgreeOnInter (T p) (T q) p q)
    (Y : Finset (AffPlane F 3))
    (hclique : ∀ p₁ ∈ Y, ∀ p₂ ∈ Y, consistencyGraph S agreeLine Ttab p₁ p₂)
    (hLDL : LowDegreeOnLines (coverValue Y T) r) :
    ∃ g : BoundedPoly F (3 * r), ∀ p ∈ Y, concreteRestrictsTo T r p g := by
  -- Convert the all-pairs consistency-graph edges into pairwise `planesAgreeOnInter`.
  have hpw : ∀ p ∈ Y, ∀ q ∈ Y, planesAgreeOnInter (T p) (T q) p q := by
    intro p hp q hq
    exact hAgreeInter p q (hclique p hp q hq)
  -- Lemma 4 existence: a degree-`≤ 3·r` global encoding restricting to `T` on `Y`.
  obtain ⟨g, hg, hm⟩ := rs97_lemma4_existence Y T r hpw hLDL
  exact ⟨BoundedPoly.mk g hg, hm⟩

/--
**RS97 Theorem 10 (d = 3) for concrete planes.**

Take the consistency graph of the plane-vs-plane low-degree test over the concrete geometry
`AffPlane F 3`, with the finite global-polynomial type `BoundedPoly F (3·r)`
(total-degree-`≤ 3·r` trivariate polynomials) and `restrictsToPlane`. The hypotheses are:

* `hpw`: `Ttab` is `γ`-pairwise-consistent (consistency-graph edge probability `≥ γ`);
* `hβoff`: the off-diagonal non-transitivity bound `β` of the consistency graph (RS97 Claim 3;
  an explicit hypothesis, see the module docstring);
* `hAgreeInter`: a consistency-graph edge yields the relation `planesAgreeOnInter` between the
  tables (relating the abstract `agreeLine` edge to the concrete plane geometry);
* `hLDL`: for every internally consistent clique `Y`, the clique's cover value is degree-`≤ r`
  on every axis-parallel line.

The interpolation step `interp` of `rs97_theorem10_of_graphPartition_and_interpolation` is
derived from `rs97_lemma4_existence` via `concrete_interp_of_lowDegreeOnLines`, and `default`
from the singleton-clique instance. Conclusion: `Ttab` is `(γ − 6·√β)`-globally-consistent for
the concrete `restrictsToPlane`.

The degree bound here is `3·r`, matching the axis-line reconstruction; the total-degree-`≤ r`
statements use `RS97Encoding F 3 r` (`PCP.RazSafra.Theorem10Strong`).
-/
theorem rs97_theorem10_of_concrete_inputs
    {Line : Type*}
    (S : IncidenceStructure Line (AffPlane F 3))
    (agreeLine : AgreeOnLine Line (MvPolynomial (Fin 2) F))
    (hAgreeSymm : ∀ ℓ q₁ q₂, agreeLine ℓ q₁ q₂ → agreeLine ℓ q₂ q₁)
    (Ttab : ConsistencyTable (AffPlane F 3) (MvPolynomial (Fin 2) F))
    (T : AffPlane F 3 → MvPolynomial (Fin 2) F)
    (r : ℕ) {γ β : ℝ}
    (hβ_nonneg : 0 ≤ β)
    (hpw : IsPairwiseConsistentAtLeast S agreeLine Ttab γ)
    (hβoff : BetaBoundLe
      (fun u v => u ≠ v ∧ consistencyGraph S agreeLine Ttab u v) β)
    (hAgreeInter : ∀ p q : AffPlane F 3,
      consistencyGraph S agreeLine Ttab p q → planesAgreeOnInter (T p) (T q) p q)
    (hLDL : ∀ Y : Finset (AffPlane F 3),
      (∀ p₁ ∈ Y, ∀ p₂ ∈ Y, consistencyGraph S agreeLine Ttab p₁ p₂) →
      LowDegreeOnLines (coverValue Y T) r) :
    IsGloballyConsistentAtLeast Ttab (BoundedPoly F (3 * r))
      (concreteRestrictsTo T r) (γ - 6 * Real.sqrt β) := by
  classical
  -- The Lemma 4 interpolation step, from `rs97_lemma4_existence`.
  have interp : ∀ (Y : Finset (AffPlane F 3)),
      (Real.sqrt β : ℝ) < (Y.card : ℝ) / (Fintype.card (AffPlane F 3) : ℝ) →
      (∀ p₁ ∈ Y, ∀ p₂ ∈ Y, consistencyGraph S agreeLine Ttab p₁ p₂) →
      ∃ g : BoundedPoly F (3 * r), ∀ p ∈ Y, concreteRestrictsTo T r p g := by
    intro Y _hcard hclique
    exact concrete_interp_of_lowDegreeOnLines S agreeLine Ttab T r hAgreeInter Y
      hclique (hLDL Y hclique)
  -- Every plane carries some matching global polynomial: apply the interpolation
  -- step to the singleton clique `{p}` (reflexive consistency-graph edge).
  have hdefault : ∀ p : AffPlane F 3,
      ∃ g : BoundedPoly F (3 * r), concreteRestrictsTo T r p g := by
    intro p
    have hclique : ∀ p₁ ∈ ({p} : Finset (AffPlane F 3)),
        ∀ p₂ ∈ ({p} : Finset (AffPlane F 3)),
        consistencyGraph S agreeLine Ttab p₁ p₂ := by
      intro p₁ hp₁ p₂ hp₂
      rw [Finset.mem_singleton] at hp₁ hp₂
      rw [hp₁, hp₂]
      exact Pairwise.refl S agreeLine Ttab p
    obtain ⟨g, hg⟩ := concrete_interp_of_lowDegreeOnLines S agreeLine Ttab T r
      hAgreeInter ({p} : Finset (AffPlane F 3)) hclique
      (hLDL ({p} : Finset (AffPlane F 3)) hclique)
    exact ⟨g, hg p (Finset.mem_singleton_self p)⟩
  exact rs97_theorem10_of_graphPartition_and_interpolation S agreeLine hAgreeSymm Ttab
    (BoundedPoly F (3 * r)) (concreteRestrictsTo T r) hβ_nonneg hpw hβoff interp
    hdefault

/--
RS97 Theorem 10 (d = 3) for concrete planes, with the graph hypothesis stated as almost
transitivity (`PCP.Graph.AlmostTransitive`, parameter `β`) of the off-diagonal consistency
graph, the form used by the graph-deletion argument. The other hypotheses and the conclusion are
those of `rs97_theorem10_of_concrete_inputs`. This is the form supplied by Claim 3 after
diagonal loops are removed.
-/
theorem rs97_theorem10_of_concrete_almostTransitive_inputs
    {Line : Type*}
    (S : IncidenceStructure Line (AffPlane F 3))
    (agreeLine : AgreeOnLine Line (MvPolynomial (Fin 2) F))
    (hAgreeSymm : ∀ ℓ q₁ q₂, agreeLine ℓ q₁ q₂ → agreeLine ℓ q₂ q₁)
    (Ttab : ConsistencyTable (AffPlane F 3) (MvPolynomial (Fin 2) F))
    (T : AffPlane F 3 → MvPolynomial (Fin 2) F)
    (r : ℕ) {γ β : ℝ}
    (hβ_nonneg : 0 ≤ β)
    (hpw : IsPairwiseConsistentAtLeast S agreeLine Ttab γ)
    (hAToff : PCP.Graph.AlmostTransitive
      (fun u v => u ≠ v ∧ consistencyGraph S agreeLine Ttab u v) β)
    (hAgreeInter : ∀ p q : AffPlane F 3,
      consistencyGraph S agreeLine Ttab p q → planesAgreeOnInter (T p) (T q) p q)
    (hLDL : ∀ Y : Finset (AffPlane F 3),
      (∀ p₁ ∈ Y, ∀ p₂ ∈ Y, consistencyGraph S agreeLine Ttab p₁ p₂) →
      LowDegreeOnLines (coverValue Y T) r) :
    IsGloballyConsistentAtLeast Ttab (BoundedPoly F (3 * r))
      (concreteRestrictsTo T r) (γ - 6 * Real.sqrt β) := by
  classical
  have interp : ∀ (Y : Finset (AffPlane F 3)),
      (Real.sqrt β : ℝ) < (Y.card : ℝ) / (Fintype.card (AffPlane F 3) : ℝ) →
      (∀ p₁ ∈ Y, ∀ p₂ ∈ Y, consistencyGraph S agreeLine Ttab p₁ p₂) →
      ∃ g : BoundedPoly F (3 * r), ∀ p ∈ Y, concreteRestrictsTo T r p g := by
    intro Y _hcard hclique
    exact concrete_interp_of_lowDegreeOnLines S agreeLine Ttab T r hAgreeInter Y
      hclique (hLDL Y hclique)
  have hdefault : ∀ p : AffPlane F 3,
      ∃ g : BoundedPoly F (3 * r), concreteRestrictsTo T r p g := by
    intro p
    have hclique : ∀ p₁ ∈ ({p} : Finset (AffPlane F 3)),
        ∀ p₂ ∈ ({p} : Finset (AffPlane F 3)),
        consistencyGraph S agreeLine Ttab p₁ p₂ := by
      intro p₁ hp₁ p₂ hp₂
      rw [Finset.mem_singleton] at hp₁ hp₂
      rw [hp₁, hp₂]
      exact Pairwise.refl S agreeLine Ttab p
    obtain ⟨g, hg⟩ := concrete_interp_of_lowDegreeOnLines S agreeLine Ttab T r
      hAgreeInter ({p} : Finset (AffPlane F 3)) hclique
      (hLDL ({p} : Finset (AffPlane F 3)) hclique)
    exact ⟨g, hg p (Finset.mem_singleton_self p)⟩
  exact rs97_theorem10_of_almostTransitive_and_interpolation S agreeLine hAgreeSymm Ttab
    (BoundedPoly F (3 * r)) (concreteRestrictsTo T r) hβ_nonneg hpw hAToff interp
    hdefault

/--
Concrete Theorem 10 from a beta bound `BetaBoundLe` on the consistency graph itself, with its
diagonal loops: under the hypotheses of `rs97_theorem10_of_concrete_inputs`, `Ttab` is
`(γ − 6·√β)`-globally-consistent. This is the form supplied by Claim 3, before the graph is made
loopless for the deletion process.
-/
theorem rs97_theorem10_of_concrete_betaBound_inputs
    {Line : Type*}
    (S : IncidenceStructure Line (AffPlane F 3))
    (agreeLine : AgreeOnLine Line (MvPolynomial (Fin 2) F))
    (hAgreeSymm : ∀ ℓ q₁ q₂, agreeLine ℓ q₁ q₂ → agreeLine ℓ q₂ q₁)
    (Ttab : ConsistencyTable (AffPlane F 3) (MvPolynomial (Fin 2) F))
    (T : AffPlane F 3 → MvPolynomial (Fin 2) F)
    (r : ℕ) {γ β : ℝ}
    (hβ_nonneg : 0 ≤ β)
    (hpw : IsPairwiseConsistentAtLeast S agreeLine Ttab γ)
    (hβ : BetaBoundLe (consistencyGraph S agreeLine Ttab) β)
    (hAgreeInter : ∀ p q : AffPlane F 3,
      consistencyGraph S agreeLine Ttab p q → planesAgreeOnInter (T p) (T q) p q)
    (hLDL : ∀ Y : Finset (AffPlane F 3),
      (∀ p₁ ∈ Y, ∀ p₂ ∈ Y, consistencyGraph S agreeLine Ttab p₁ p₂) →
      LowDegreeOnLines (coverValue Y T) r) :
    IsGloballyConsistentAtLeast Ttab (BoundedPoly F (3 * r))
      (concreteRestrictsTo T r) (γ - 6 * Real.sqrt β) :=
  rs97_theorem10_of_concrete_almostTransitive_inputs S agreeLine hAgreeSymm Ttab T r
    hβ_nonneg hpw (almostTransitive_offDiag_of_betaBoundLe hβ) hAgreeInter hLDL

end

end
end PCP.RazSafra
