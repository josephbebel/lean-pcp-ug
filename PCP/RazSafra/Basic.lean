import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Raz–Safra plane-vs-plane low-degree test: foundations

This module formalizes the combinatorial setup of

  > Ran Raz, Shmuel Safra.  *A Sub-Constant Error-Probability
  > Low-Degree Test, and a Sub-Constant Error-Probability PCP
  > Characterization of NP.*  STOC 1997.

(cited below as RS97), specifically the **plane-vs-plane** low-degree test of §4–5:  given a
table `T` assigning to every 2D affine subspace of `F^d` a low-degree
bivariate polynomial, the test picks two random planes that intersect
in a line and checks that the two polynomials agree on the
intersection.

This file defines:

* an abstract **incidence structure** (plane / line types with the
  intersection relation),
* an abstract **consistency table** `T : Plane → Poly`,
* the **consistency graph** `G_T` of RS97 §5,
* the **non-transitivity parameter** `β(G)`.

It also proves `rs97_theorem10_assembly_skeleton`, the `d = 3` case of Theorem 10 derived from
the conclusions of Lemma 2 and of the Lemma 4 interpolation step and a default label for
every plane, all taken as hypotheses.
Other modules of `PCP.RazSafra` prove transitive-subgraph extraction (Lemma 2), the geometric
β-bound (Claim 3), clique interpolation (Lemma 4), and the concrete `d = 3` theorem.
-/

namespace PCP.RazSafra
section

open scoped BigOperators

noncomputable section

/-! ### Abstract incidence structure -/

/--
**Plane/line incidence structure** abstracting the geometry of `F^d`
relevant to the plane-vs-plane test.

* `LineInPlane ℓ p` — line `ℓ` is contained in plane `p`.
* `Intersect p₁ p₂ ℓ` — distinct planes `p₁`, `p₂` intersect exactly
  in the line `ℓ`.
* `Parallel p₁ p₂` — distinct planes that share no line.

In `F^d` we have `Line` = 1D affine subspaces and `Plane` = 2D affine
subspaces with their usual geometric meanings.  We keep the structure
abstract so the combinatorial parts of RS97 (Lemmas 2, 3) do not
depend on a specific polynomial-geometry instantiation.
-/
structure IncidenceStructure (Line Plane : Type*) where
  /-- Line `ℓ` lies in plane `p`. -/
  LineInPlane : Line → Plane → Prop
  /-- Distinct planes `p₁`, `p₂` intersect exactly in line `ℓ`. -/
  Intersect : Plane → Plane → Line → Prop
  /-- Distinct planes `p₁`, `p₂` share no common line. -/
  Parallel : Plane → Plane → Prop
  /-- Parallel relation is symmetric. -/
  parallel_symm : ∀ p₁ p₂, Parallel p₁ p₂ → Parallel p₂ p₁
  /-- Intersection-in-line is symmetric in the two planes. -/
  intersect_symm : ∀ p₁ p₂ ℓ, Intersect p₁ p₂ ℓ → Intersect p₂ p₁ ℓ
  /-- A line lying in both of two distinct planes witnesses their
      intersection. -/
  intersect_of_common : ∀ ℓ p₁ p₂, p₁ ≠ p₂ →
    LineInPlane ℓ p₁ → LineInPlane ℓ p₂ → Intersect p₁ p₂ ℓ
  /-- Two distinct planes either intersect in a (unique) line or are
      parallel. -/
  intersect_or_parallel : ∀ p₁ p₂, p₁ ≠ p₂ →
    (∃ ℓ, Intersect p₁ p₂ ℓ) ∨ Parallel p₁ p₂

/-! ### Consistency tables and pairwise consistency -/

variable {Line Plane : Type*}

/--
**Restriction agreement on a line.**  Abstract predicate saying two
polynomial values agree on a given line.  Specific instantiations
(e.g. bivariate polynomials of total degree `≤ r` evaluated on the
parametric line) appear in `PCP.RazSafra.Claim3`.
-/
abbrev AgreeOnLine (Line Poly : Type*) := Line → Poly → Poly → Prop

/--
**Consistency table** (RS97 §4): a function assigning a polynomial
value to every plane.  Two planes that intersect in a line are
*pairwise-consistent* iff their assigned polynomials agree on the line.
-/
abbrev ConsistencyTable (Plane Poly : Type*) := Plane → Poly

variable {Poly : Type*}

/--
**T-pairwise-consistent** (RS97 §4).  Two planes are pairwise-
consistent for table `T` if either:

  (a) they are the same plane, or
  (b) they are parallel, or
  (c) they intersect in some line and `T` agrees on that line.

The first two cases are vacuous (no test applies); the third is the
consistency requirement.
-/
def Pairwise (S : IncidenceStructure Line Plane)
    (agreeLine : AgreeOnLine Line Poly)
    (T : ConsistencyTable Plane Poly) (p₁ p₂ : Plane) : Prop :=
  p₁ = p₂ ∨
  S.Parallel p₁ p₂ ∨
  ∃ ℓ : Line, S.Intersect p₁ p₂ ℓ ∧ agreeLine ℓ (T p₁) (T p₂)

/-- Pairwise-consistency is reflexive. -/
lemma Pairwise.refl (S : IncidenceStructure Line Plane)
    (agreeLine : AgreeOnLine Line Poly)
    (T : ConsistencyTable Plane Poly) (p : Plane) :
    Pairwise S agreeLine T p p :=
  Or.inl rfl

/--
Pairwise-consistency is symmetric, provided the agreement-on-line
predicate is symmetric.
-/
lemma Pairwise.symm (S : IncidenceStructure Line Plane)
    (agreeLine : AgreeOnLine Line Poly)
    (hsymm : ∀ ℓ q₁ q₂, agreeLine ℓ q₁ q₂ → agreeLine ℓ q₂ q₁)
    (T : ConsistencyTable Plane Poly) {p₁ p₂ : Plane} :
    Pairwise S agreeLine T p₁ p₂ → Pairwise S agreeLine T p₂ p₁ := by
  rintro (heq | hpar | ⟨ℓ, hint, hagr⟩)
  · exact Or.inl heq.symm
  · exact Or.inr (Or.inl (S.parallel_symm _ _ hpar))
  · exact Or.inr (Or.inr ⟨ℓ, S.intersect_symm _ _ _ hint, hsymm _ _ _ hagr⟩)

/-! ### The consistency graph G_T -/

/--
**The consistency graph** `G_T` of RS97 §5.

Vertex set is the set of planes.  We expose the edge relation directly
as a `Plane → Plane → Prop` (Mathlib-style) so abstract graph results
(e.g. the almost-transitivity results of `PCP.LDT.Graph.AlmostTransitive`) apply directly.
-/
abbrev consistencyGraph
    (S : IncidenceStructure Line Plane)
    (agreeLine : AgreeOnLine Line Poly)
    (T : ConsistencyTable Plane Poly) :
    Plane → Plane → Prop :=
  Pairwise S agreeLine T

/-! ### Edge probability ψ

We go classical so the filter predicates are decidable without explicit
`DecidableRel` instances on every call site. -/

open Classical in
/--
**Edge probability** ψ(G) of a relation `E : V → V → Prop` over a
finite vertex type — the fraction of ordered pairs `(u, v)` in `E`.

This is RS97's `ψ(E)` from §5; it counts ordered pairs (including
loops if `E` is reflexive).
-/
def edgeProb {V : Type*} [Fintype V] (E : V → V → Prop) : ℝ :=
  ((Finset.univ.filter (fun p : V × V => E p.1 p.2)).card : ℝ) /
    ((Fintype.card V : ℝ) ^ 2)

/-! ### Non-transitivity parameter β(G) -/

open Classical in
/--
**Non-transitivity parameter** β(G) of RS97 §5.

For a non-edge `(u, v)`, `commonNeighborProb E u v` is the probability
over a random third vertex `w` that both `(u, w)` and `(w, v)` are
edges of `E` — i.e. that the triplet `u, v, w` is non-transitive due
to the non-edge `(u, v)`.

`β(G) = max_{(u, v) ∉ E} commonNeighborProb E u v`.
-/
def commonNeighborProb {V : Type*} [Fintype V]
    (E : V → V → Prop) (u v : V) : ℝ :=
  ((Finset.univ.filter (fun w : V => E u w ∧ E w v)).card : ℝ) /
    (Fintype.card V : ℝ)

/--
**β bound** for the consistency graph `G_T`: the supremum of
`commonNeighborProb` over non-edges of `E`.

We state it as a `Prop` "`β(G) ≤ b`" rather than a Sup-valued
quantity to avoid clutter; concrete bounds (Claim 3, in `PCP.RazSafra.Claim3`) state
`BetaBoundLe E b` directly.
-/
def BetaBoundLe {V : Type*} [Fintype V] (E : V → V → Prop) (b : ℝ) : Prop :=
  ∀ u v : V, ¬ E u v → commonNeighborProb E u v ≤ b

/-! ### γ-pairwise-consistency and the main theorem -/

/--
**T is γ-pairwise-consistent** (RS97 §4.1, Def 1).

The edge probability of the consistency graph is at least γ.
-/
def IsPairwiseConsistentAtLeast
    [Fintype Plane]
    (S : IncidenceStructure Line Plane)
    (agreeLine : AgreeOnLine Line Poly)
    (T : ConsistencyTable Plane Poly) (γ : ℝ) : Prop :=
  γ ≤ edgeProb (consistencyGraph S agreeLine T)

open Classical in
/--
**T is γ-globally-consistent** (RS97 §4.1, Def 2).

There exists a `[T, e]`-extension `A : Plane → e` labelling every plane
with a *globally consistent* low-degree polynomial whose restriction to
the plane equals `T(p)`, and at least γ fraction of ordered pairs of
intersecting planes receive the same label.

The codomain `e` (the set of low-degree polynomials) is abstracted as
the type parameter `GlobalPoly`.  The relation `restrictsTo plane gp =
T plane` is the abstract version of "`A(p)|_p = T(p)`".
-/
def IsGloballyConsistentAtLeast
    [Fintype Plane]
    (_T : ConsistencyTable Plane Poly)
    (GlobalPoly : Type*) [DecidableEq GlobalPoly]
    (restrictsTo : Plane → GlobalPoly → Prop) (γ : ℝ) : Prop :=
  ∃ A : Plane → GlobalPoly,
    (∀ p, restrictsTo p (A p)) ∧
    γ ≤ ((Finset.univ.filter
            (fun pq : Plane × Plane => A pq.1 = A pq.2)).card : ℝ) /
          ((Fintype.card Plane : ℝ) ^ 2)

/-!
### RS97 Theorem 10 — main statement

**Theorem 10** (RS97 §4.1).  *There exists a global constant `c ≥ 2`
so that for any `γ`, if `T` is γ-pairwise-consistent then `T` is
`(γ - c·d)`-globally-consistent, where `d = c·α^{1/c}` and
`α = r / |F|`.*

This is proved below as `theorem rs97_theorem10_assembly_skeleton` for the d = 3
case (with the `O(√β)` loss `6·√β`); the general-d theorem follows by
induction, which the paper's extended abstract omits and which is not formalized here.

The proof takes the conclusion of Lemma 2 as a partition hypothesis (the proof of Lemma 2,
in `PCP.RazSafra.Lemma2`, imports this file) together with the Lemma 4 interpolation
hypothesis.
-/

variable [Fintype Plane] [DecidableEq Plane]

/-!
The paper's Lemma 2 has loss `3·√β`. The form of Lemma 2 proved in
`PCP.RazSafra.Lemma2Bridge` loses `5·√β` (any `O(√β)` suffices for the PCP application);
the sub-threshold classes cost another `√β`, so Theorem 10 is assembled with loss `6·√β`.

Besides the Lemma 4 interpolation hypothesis `_interp`, the assembly takes:

* `hLem2` — the **transitive-subrelation** output of Lemma 2, presented as a
  partition `part : Plane → Class` of the planes whose *same-class* relation is
  (off the diagonal) a subrelation of the consistency graph and whose edge loss
  `ψ(G_T ∖ sameClass)` is `≤ 5·√β`.  This is
  `rs97_lemma2_componentPartition` re-expressed through the component-label
  function (a same-class relation is automatically reflexive, symmetric and
  transitive, and its classes are cliques of `G_T`).  The proof of Lemma 2 in
  `PCP.RazSafra.Lemma2` imports this file, so Lemma 2 enters here as a hypothesis;
  `PCP.RazSafra.Lemma2Bridge` discharges it from `rs97_lemma2_componentPartition`.

* `_default` — every plane admits *some* matching global polynomial.  This is the
  fallback label for planes lying in small (sub-threshold) classes, where
  the interpolation lemma gives no clique polynomial; geometrically it holds
  because the table value `T p` itself restricts to `T p`.
-/

omit [DecidableEq Plane] in
open Classical in
/--
**Credited-pairs fraction lower-bounds the equal-label fraction.**

If a labelling `A` assigns equal labels to every "credited" same-class pair
(those `(p, q)` with `part p = part q` and `pred (part p)` holding), then the
number of equal-label ordered pairs is at least the number of credited pairs.
With `pred` the "large class" predicate, this is the bookkeeping step turning
"`A` constant on large `E'`-classes" into a lower bound on the
globally-consistent fraction.
-/
lemma creditedSameClass_le_equalLabel_card
    {Class : Type*} (part : Plane → Class) (pred : Class → Prop)
    {GlobalPoly : Type*} [DecidableEq GlobalPoly] (A : Plane → GlobalPoly)
    (hA : ∀ p q : Plane, pred (part p) → part p = part q → A p = A q) :
    (Finset.univ.filter
        (fun pq : Plane × Plane => part pq.1 = part pq.2 ∧ pred (part pq.1))).card ≤
      (Finset.univ.filter
        (fun pq : Plane × Plane => A pq.1 = A pq.2)).card := by
  apply Finset.card_le_card
  intro pq hpq
  rw [Finset.mem_filter] at hpq ⊢
  exact ⟨hpq.1, hA pq.1 pq.2 hpq.2.2 hpq.2.1⟩

open Classical in
/--
**Edge-probability splitting bound.**

If every `R`-edge is either an `R₁`-edge or an `R₂`-edge, then
`ψ(R₁) ≥ ψ(R) − ψ(R₂)`.  Used twice in the Theorem 10 assembly: once with
`R = G_T`, `R₁ = same-class`, `R₂ = G_T ∖ same-class` (the Lemma 2 loss), and
once with `R = same-class`, `R₁ = same-class-in-large-class`,
`R₂ = same-class-in-small-class`.
-/
lemma edgeProb_split_ge {V : Type*} [Fintype V]
    (R R₁ R₂ : V → V → Prop)
    (hsplit : ∀ p q : V, R p q → R₁ p q ∨ R₂ p q) :
    edgeProb R - edgeProb R₂ ≤ edgeProb R₁ := by
  classical
  -- Card inequality: |{R}| ≤ |{R₁}| + |{R₂}|.
  have hcard : (Finset.univ.filter (fun pq : V × V => R pq.1 pq.2)).card ≤
      (Finset.univ.filter (fun pq : V × V => R₁ pq.1 pq.2)).card +
      (Finset.univ.filter (fun pq : V × V => R₂ pq.1 pq.2)).card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro pq hpq
    rw [Finset.mem_filter] at hpq
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hsplit pq.1 pq.2 hpq.2 with h | h
    · exact Or.inl ⟨hpq.1, h⟩
    · exact Or.inr ⟨hpq.1, h⟩
  -- Pass to reals and divide by |V|².
  have hcardR : ((Finset.univ.filter (fun pq : V × V => R pq.1 pq.2)).card : ℝ) ≤
      ((Finset.univ.filter (fun pq : V × V => R₁ pq.1 pq.2)).card : ℝ) +
      ((Finset.univ.filter (fun pq : V × V => R₂ pq.1 pq.2)).card : ℝ) := by
    exact_mod_cast hcard
  unfold edgeProb
  rcases eq_or_lt_of_le (by positivity : (0:ℝ) ≤ ((Fintype.card V : ℝ) ^ 2)) with hzero | hpos
  · simp [← hzero]
  · rw [sub_le_iff_le_add, ← add_div, div_le_div_iff_of_pos_right hpos]
    linarith

open Classical in
/-- The number of ordered pairs in a relation equals the sum over the first
coordinate of its out-neighbour counts. -/
lemma card_pairs_eq_sum_rows {V : Type*} [Fintype V] (R : V → V → Prop) :
    (Finset.univ.filter (fun pq : V × V => R pq.1 pq.2)).card =
      ∑ p : V, (Finset.univ.filter (fun q : V => R p q)).card := by
  classical
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]

open Classical in
/-- **Bounded out-degree ⇒ edge-density bound.**  If every vertex has at most
`rowBound` out-neighbours (as a real number), then the edge probability of the
relation is at most `rowBound / |V|`. -/
lemma edgeProb_le_of_row_card_le {V : Type*} [Fintype V]
    (R : V → V → Prop) {rowBound : ℝ}
    (hrow : ∀ p : V, ((Finset.univ.filter (fun q : V => R p q)).card : ℝ) ≤ rowBound) :
    edgeProb R ≤ rowBound / (Fintype.card V : ℝ) := by
  classical
  unfold edgeProb
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hz | hpos
  · have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hz
    rw [hz]; simp
  · have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hpos
    rw [card_pairs_eq_sum_rows, Nat.cast_sum]
    have hsum : (∑ p : V, ((Finset.univ.filter (fun q : V => R p q)).card : ℝ))
        ≤ (Fintype.card V : ℝ) * rowBound := by
      calc (∑ p : V, ((Finset.univ.filter (fun q : V => R p q)).card : ℝ))
          ≤ ∑ _p : V, rowBound := Finset.sum_le_sum (fun p _ => hrow p)
        _ = (Fintype.card V : ℝ) * rowBound := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [div_le_div_iff₀ (by positivity) hVpos]
    calc (∑ p : V, ((Finset.univ.filter (fun q : V => R p q)).card : ℝ)) * (Fintype.card V : ℝ)
        ≤ ((Fintype.card V : ℝ) * rowBound) * (Fintype.card V : ℝ) := by
          apply mul_le_mul_of_nonneg_right hsum (le_of_lt hVpos)
      _ = rowBound * (Fintype.card V : ℝ) ^ 2 := by ring

/--
**RS97 Theorem 10, d = 3 case, from Lemmas 2 and 4.**

γ-pairwise-consistency implies global consistency up to a `6·√β` loss.

The hypotheses are:

* `_hpw` — `γ ≤ ψ(G_T)` (γ-pairwise-consistency);
* `hLem2` — the conclusion of Lemma 2 as a partition `part` whose same-class relation
  is (off-diagonal) a subrelation of `G_T` and whose edge loss is `≤ 5·√β`;
* `_interp` — the Lemma 4 interpolation: a large clique determines a global
  polynomial matching `T` on its planes;
* `_default` — every plane admits some matching global polynomial (the
  fallback for sub-threshold classes).

Proof: the labelling `A` is the clique polynomial of `p`'s class when that
class is large (`> √β` fraction), and the per-plane default otherwise.  Then
every plane is correctly labelled, same-large-class pairs receive equal labels,
and the equal-label fraction is at least
`ψ(same-class) − √β ≥ (ψ(G_T) − 5√β) − √β ≥ γ − 6√β`, where the `√β` accounts
for the (uncounted) small-class pairs via the bounded-class-size row bound.
-/
theorem rs97_theorem10_assembly_skeleton
    (S : IncidenceStructure Line Plane)
    (agreeLine : AgreeOnLine Line Poly)
    (T : ConsistencyTable Plane Poly)
    (GlobalPoly : Type*) [Fintype GlobalPoly] [DecidableEq GlobalPoly]
    (restrictsTo : Plane → GlobalPoly → Prop)
    {γ β : ℝ}
    (_hpw : IsPairwiseConsistentAtLeast S agreeLine T γ)
    /- Conclusion of Lemma 2 (component partition): a same-class equivalence relation,
       a subrelation of `G_T` off the diagonal, with edge loss `≤ 5√β`. -/
    (hLem2 :
      ∃ (Class : Type _) (part : Plane → Class),
        (∀ p q : Plane, p ≠ q → part p = part q → consistencyGraph S agreeLine T p q) ∧
        edgeProb (fun p q => consistencyGraph S agreeLine T p q ∧ ¬ part p = part q)
          ≤ 5 * Real.sqrt β)
    /- Lemma 4 interpolation: large cliques in `G_T` give global polynomials
       matching `T` on their planes. -/
    (_interp :
      ∀ (Y : Finset Plane), (Real.sqrt β : ℝ) < (Y.card : ℝ) / (Fintype.card Plane : ℝ) →
        (∀ p₁ ∈ Y, ∀ p₂ ∈ Y, consistencyGraph S agreeLine T p₁ p₂) →
        ∃ g : GlobalPoly, ∀ p ∈ Y, restrictsTo p g)
    /- Every plane admits some matching global polynomial (fallback label). -/
    (_default : ∀ p : Plane, ∃ g : GlobalPoly, restrictsTo p g) :
    IsGloballyConsistentAtLeast T GlobalPoly restrictsTo
      (γ - 6 * Real.sqrt β) := by
  classical
  obtain ⟨Class, part, hsub, hloss⟩ := hLem2
  -- The class finset of a class label `c`.
  set Yc : Class → Finset Plane := fun c => Finset.univ.filter (fun q => part q = c) with hYc
  -- "Large class" predicate.
  set isLarge : Class → Prop :=
    fun c => Real.sqrt β < ((Yc c).card : ℝ) / (Fintype.card Plane : ℝ) with hLarge
  -- Each class is a clique of `G_T`.
  have hclique : ∀ c : Class, ∀ p₁ ∈ Yc c, ∀ p₂ ∈ Yc c,
      consistencyGraph S agreeLine T p₁ p₂ := by
    intro c p₁ hp₁ p₂ hp₂
    rw [hYc] at hp₁ hp₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    by_cases hpe : p₁ = p₂
    · subst hpe; exact Pairwise.refl S agreeLine T p₁
    · exact hsub p₁ p₂ hpe (by rw [hp₁, hp₂])
  -- The labelling: clique polynomial of `p`'s class when large, else the
  -- per-plane default.  Using a *dependent* `if` keyed on `isLarge (part p)`
  -- makes `A` automatically constant on large classes (the chosen interpolant
  -- depends only on `part p`).
  have hp0 : ∀ p : Plane, ∃ g : GlobalPoly, restrictsTo p g := _default
  set A : Plane → GlobalPoly := fun p =>
    if hL : isLarge (part p) then
      Classical.choose (_interp (Yc (part p)) hL (hclique (part p)))
    else Classical.choose (hp0 p) with hA
  refine ⟨A, ?_, ?_⟩
  · -- Every plane is correctly labelled.
    intro p
    rw [hA]
    by_cases hL : isLarge (part p)
    · simp only [hL, dite_eq_left]
      have hmem : p ∈ Yc (part p) := by
        rw [hYc]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Classical.choose_spec (_interp (Yc (part p)) hL (hclique (part p))) p hmem
    · simp only [hL, dite_eq_right, not_false_iff]
      exact Classical.choose_spec (hp0 p)
  · -- Fraction lower bound.
    -- `A` assigns equal labels to same-large-class pairs.
    have hAeq : ∀ p q : Plane, isLarge (part p) → part p = part q → A p = A q := by
      intro p q hLp hpq
      have hLq : isLarge (part q) := hpq ▸ hLp
      simp only [hA]
      clear_value A
      -- Both chosen interpolants depend only on the (equal) class label.
      rw [dite_eq_left hLp, dite_eq_left hLq]
      simp only [hpq]
    -- Credited-pairs card ≤ equal-label card.
    have hcredit := creditedSameClass_le_equalLabel_card part isLarge A hAeq
    -- Translate to edge probabilities.
    have hcreditProb :
        edgeProb (fun p q => part p = part q ∧ isLarge (part p)) ≤
        ((Finset.univ.filter (fun pq : Plane × Plane => A pq.1 = A pq.2)).card : ℝ) /
          ((Fintype.card Plane : ℝ) ^ 2) := by
      unfold edgeProb
      apply div_le_div_of_nonneg_right ?_ (by positivity)
      have : ((Finset.univ.filter
            (fun pq : Plane × Plane => part pq.1 = part pq.2 ∧ isLarge (part pq.1))).card : ℝ) ≤
          ((Finset.univ.filter (fun pq : Plane × Plane => A pq.1 = A pq.2)).card : ℝ) := by
        exact_mod_cast hcredit
      simpa using this
    -- Same-class splits into large + small; large ≥ same-class − small.
    have hsplit : edgeProb (fun p q => part p = part q) -
        edgeProb (fun p q => part p = part q ∧ ¬ isLarge (part p)) ≤
        edgeProb (fun p q => part p = part q ∧ isLarge (part p)) := by
      apply edgeProb_split_ge
      intro p q hpq
      by_cases hL : isLarge (part p)
      · exact Or.inl ⟨hpq, hL⟩
      · exact Or.inr ⟨hpq, hL⟩
    -- The small-class relation has bounded out-degree `√β·|V|`.
    have hrowbd : ∀ p : Plane,
        ((Finset.univ.filter
            (fun q : Plane => part p = part q ∧ ¬ isLarge (part p))).card : ℝ) ≤
          Real.sqrt β * (Fintype.card Plane : ℝ) := by
      intro p
      rcases Nat.eq_zero_or_pos (Fintype.card Plane) with hz | hposV
      · have hle : (Finset.univ.filter
            (fun q : Plane => part p = part q ∧ ¬ isLarge (part p))).card ≤
            Fintype.card Plane := Finset.card_filter_le _ _
        have hc0 : (Finset.univ.filter
            (fun q : Plane => part p = part q ∧ ¬ isLarge (part p))).card = 0 := by omega
        rw [hc0, Nat.cast_zero]; positivity
      · have hVpos : (0 : ℝ) < (Fintype.card Plane : ℝ) := by exact_mod_cast hposV
        by_cases hL : isLarge (part p)
        · have hempty : (Finset.univ.filter
              (fun q : Plane => part p = part q ∧ ¬ isLarge (part p))) = ∅ := by
            apply Finset.filter_eq_empty_iff.mpr
            intro q _ h; exact h.2 hL
          rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
        · -- small: the row equals `Yc (part p)`, of size ≤ √β·|V|.
          have hrow_eq : (Finset.univ.filter
              (fun q : Plane => part p = part q ∧ ¬ isLarge (part p))) = Yc (part p) := by
            simp only [hYc]; ext q
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.1.symm, fun he => ⟨he.symm, hL⟩⟩
          rw [hrow_eq]
          have hLnot : ((Yc (part p)).card : ℝ) / (Fintype.card Plane : ℝ) ≤ Real.sqrt β := by
            rw [← not_lt]; simpa [hLarge] using hL
          rw [div_le_iff₀ hVpos] at hLnot
          exact hLnot
    have hsmall : edgeProb (fun p q => part p = part q ∧ ¬ isLarge (part p)) ≤
        Real.sqrt β := by
      rcases Nat.eq_zero_or_pos (Fintype.card Plane) with hz | hposV
      · unfold edgeProb; rw [hz]; simp
      · have hVpos : (0 : ℝ) < (Fintype.card Plane : ℝ) := by exact_mod_cast hposV
        have hle := edgeProb_le_of_row_card_le
          (fun p q => part p = part q ∧ ¬ isLarge (part p))
          (rowBound := Real.sqrt β * (Fintype.card Plane : ℝ))
          (by
            intro p
            convert hrowbd p using 1
            apply congrArg Nat.cast
            apply congrArg Finset.card
            ext q
            simp)
        refine le_trans hle ?_
        rw [mul_div_assoc, div_self (ne_of_gt hVpos), mul_one]
    -- Lemma 2 loss: same-class ≥ G_T − 5√β.
    have hsameClass : edgeProb (consistencyGraph S agreeLine T) - 5 * Real.sqrt β ≤
        edgeProb (fun p q => part p = part q) := by
      refine le_trans ?_ (edgeProb_split_ge (consistencyGraph S agreeLine T)
        (fun p q => part p = part q)
        (fun p q => consistencyGraph S agreeLine T p q ∧ ¬ part p = part q) ?_)
      · have := hloss; linarith
      · intro p q hpq
        by_cases h : part p = part q
        · exact Or.inl h
        · exact Or.inr ⟨hpq, h⟩
    have hγ : γ ≤ edgeProb (consistencyGraph S agreeLine T) := _hpw
    refine le_trans ?_ hcreditProb
    have : edgeProb (fun p q => part p = part q ∧ isLarge (part p)) ≥
        γ - 6 * Real.sqrt β := by
      have h1 : edgeProb (fun p q => part p = part q) ≥ γ - 5 * Real.sqrt β := by
        linarith
      linarith [hsplit, hsmall, h1]
    linarith [this]

end

end
end PCP.RazSafra
