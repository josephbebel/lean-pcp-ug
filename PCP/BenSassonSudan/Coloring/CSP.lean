import PCP.BenSassonSudan.Coloring.Concrete
import PCP.BenSassonSudan.Coloring.TailDegree

/-!
# The wrapped de Bruijn coloring instance as a univariate algebraic CSP

`PCP.BenSassonSudan.Coloring.Concrete` arithmetizes a coloring problem on the wrapped de Bruijn
graph, following the full version of the paper: an eleven-variable constraint polynomial, ten
affine query maps, and an equivalence between legal colorings and vanishing assignment
polynomials. This file assembles that data into a `UnivariateAlgebraicCSP 10` in the sense of
Definition 3 of Ben-Sasson–Sudan, *Simple PCPs with Poly-log Rate and Query Complexity*, and
proves that its `Accepts` predicate is exactly the existence of a legal Boolean coloring
(`deBruijnColoringCSP_accepts_iff`).

This is the second of the two steps in the proof sketch of Theorem 9 ("embed the de Bruijn graph
in a field of characteristic two and arithmetize"). The first step, embedding a CNF into the de
Bruijn graph by vertex-disjoint routing, is in `PCP.BenSassonSudan.Theorem9.CnfEmbedding` and is
not used here: the local rule `allowed` is an arbitrary predicate supplied by the caller.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

open scoped BigOperators

/-! ## Finiteness of the quotient field -/

/-- The quotient of `GF(2)[X]` by a nonzero polynomial is finite: the power
basis makes it a finite-dimensional `GF(2)`-vector space. -/
theorem adjoinRoot_finite {q : Polynomial (ZMod 2)} (hq : q ≠ 0) :
    Finite (AdjoinRoot q) := by
  have : Module.Finite (ZMod 2) (AdjoinRoot q) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hq).basis
  exact Module.finite_of_finite (ZMod 2)

/-- A `Fintype` structure on the quotient field, needed because Definition 3 asks for a finite
field. -/
@[reducible] def adjoinRootFintype {q : Polynomial (ZMod 2)} (hq : q ≠ 0) :
    Fintype (AdjoinRoot q) :=
  letI := adjoinRoot_finite hq
  Fintype.ofFinite _

/-! ## The ten queries of the instance -/

section Instance

variable {s k : ℕ} {S q : Polynomial (ZMod 2)}
  [NeZero k] [NeZero (2 ^ s - 1)] [Fact (Irreducible q)]
  [Fintype (AdjoinRoot q)]

/-- The field element by which the construction of the full version of the paper translates the
embedded vertices, so that vertices and their translates are disjoint. -/
abbrev coloringTranslate (q : Polynomial (ZMod 2)) [Fact (Irreducible q)]
    {s k : ℕ} : AdjoinRoot q :=
  deBruijnColoringTranslate (s := s) (k := k) q

/-- The vertex embedding of the wrapped de Bruijn graph into the field. -/
abbrev coloringEmbed (S q : Polynomial (ZMod 2)) [Fact (Irreducible q)]
    {s k : ℕ} : DeBruijnColoringVertex s k → AdjoinRoot q :=
  fun v => deBruijnColoringEmbedding S q v

omit [NeZero k] [NeZero (2 ^ s - 1)] [Fintype (AdjoinRoot q)] in
/-- The ten affine query maps of Definition 3 reproduce the generic
`vertexColoringQuery` local view: the index itself, the identity query, the
reflected query, and the eight de Bruijn neighbor maps. -/
theorem deBruijnColoringQuery_eq_vertexColoringQuery
    (A : Polynomial (AdjoinRoot q)) (x : AdjoinRoot q) :
    deBruijnColoringQuery (s := s) (k := k) S q
        (coloringTranslate (s := s) (k := k) q) A x =
      vertexColoringQuery (coloringTranslate (s := s) (k := k) q)
        (deBruijnAffineMaps (s := s) (k := k) S q) A x := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [deBruijnColoringQuery_zero, vertexColoringQuery_zero]
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (deBruijnColoringQuery_central (s := s) (k := k) S q _ A x).trans
      (vertexColoringQuery_central _ _ A x).symm
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (deBruijnColoringQuery_reflected (s := s) (k := k) S q _ A x).trans
      (vertexColoringQuery_reflected _ _ A x).symm
  · have hidx : (Fin.succ (Fin.succ (Fin.succ j)) : Fin 11) = affineQueryIndex j := by
      apply Fin.ext
      simp [affineQueryIndex]
      omega
    rw [hidx, deBruijnColoringQuery_affine, vertexColoringQuery_affine]

/-! ## The Definition 3 instance -/

/-- The Boolean color alphabet `{0, 1}` of the field. -/
abbrev booleanColorSet (q : Polynomial (ZMod 2)) [Fact (Irreducible q)] :
    Finset (AdjoinRoot q) := ({0, 1} : Finset (AdjoinRoot q))

/-- The univariate algebraic CSP (Definition 3 of Ben-Sasson–Sudan) attached to a wrapped de
Bruijn coloring problem with local rule `allowed`.

Its index set `H` is `coloringCarrier`, the embedded vertices together with their disjoint
translate; its ten affine maps are the identity, the reflection through the translate, and the
eight de Bruijn neighbor maps; and its constraint is `deBruijnColoringConstraintOfAllowed`, the
arithmetization of `PCP.BenSassonSudan.Coloring.Arithmetization`. -/
def deBruijnColoringCSP (S q : Polynomial (ZMod 2))
    [Fact (Irreducible q)] [Fintype (AdjoinRoot q)]
    (allowed : DeBruijnColoringVertex s k → (Fin 3 → AdjoinRoot q) → Prop) :
    UnivariateAlgebraicCSP 10 where
  F := AdjoinRoot q
  H := coloringCarrier (coloringEmbed (s := s) (k := k) S q)
    (coloringTranslate (s := s) (k := k) q)
  affine := deBruijnColoringAffineFamily (s := s) (k := k) S q
    (coloringTranslate (s := s) (k := k) q)
  C := deBruijnColoringConstraintOfAllowed S q
    (coloringTranslate (s := s) (k := k) q) allowed (booleanColorSet q)
  firstDegree := by
    have h := bundledColoringConstraint_degreeOf_zero_le
      (coloringEmbed (s := s) (k := k) S q)
      (coloringTranslate (s := s) (k := k) q)
      (deBruijnColoringSelectorZero S) (deBruijnColoringSelectorOne S)
      (localConstraintPolynomial (booleanColorSet q) allowed)
      (booleanColorSet q)
    exact_mod_cast h.trans (Nat.sub_le _ _)
  remainingTotalDegree := by
    exact bundledColoringConstraintOfAllowed_tailDegreeLE
      (coloringEmbed (s := s) (k := k) S q)
      (coloringTranslate (s := s) (k := k) q)
      (deBruijnColoringSelectorZero S) (deBruijnColoringSelectorOne S) allowed

omit [NeZero (2 ^ s - 1)] in
@[simp] theorem deBruijnColoringCSP_H
    (allowed : DeBruijnColoringVertex s k → (Fin 3 → AdjoinRoot q) → Prop) :
    (deBruijnColoringCSP (s := s) (k := k) S q allowed).H =
      coloringCarrier (coloringEmbed (s := s) (k := k) S q)
        (coloringTranslate (s := s) (k := k) q) := rfl

omit [NeZero (2 ^ s - 1)] in
/-- The Definition 3 local view at `x` is the generic coloring query. -/
theorem deBruijnColoringCSP_evalArgs
    (allowed : DeBruijnColoringVertex s k → (Fin 3 → AdjoinRoot q) → Prop)
    (A : Polynomial (AdjoinRoot q)) (x : AdjoinRoot q) :
    (deBruijnColoringCSP (s := s) (k := k) S q allowed).evalArgs A x =
      vertexColoringQuery (coloringTranslate (s := s) (k := k) q)
        (deBruijnAffineMaps (s := s) (k := k) S q) A x :=
  deBruijnColoringQuery_eq_vertexColoringQuery A x

/-! ## Structural facts about the field embedding -/

variable (hprimitive : PrimitivePolynomial s S) (hs : 1 < s)
  (hq : q.Monic) (hqdeg : s + k + 1 < q.natDegree)

omit [NeZero k] [NeZero (2 ^ s - 1)] [Fintype (AdjoinRoot q)] in
include hprimitive hs hq hqdeg in
theorem coloringEmbed_injective :
    Function.Injective (coloringEmbed (s := s) (k := k) S q) := by
  change Function.Injective (fun v : DeBruijnColoringVertex s k =>
    deBruijnFieldEmbedding (s := s) S q v.1 v.2.val)
  exact deBruijnFieldEmbedding_injective hprimitive hs hq (by omega)

omit [Fintype (AdjoinRoot q)] in
include hprimitive hs in
theorem coloringEmbed_affine_zero (v : DeBruijnColoringVertex s k) :
    (deBruijnAffineMaps (s := s) (k := k) S q
        (deBruijnColoringSelectorZero S v)).eval
        (coloringEmbed (s := s) (k := k) S q v) =
      coloringEmbed (s := s) (k := k) S q (wrappedDeBruijnNeighbor false v) := by
  have hcov := deBruijnAffine_neighbor_covariance
    (s := s) (k := k) (S := S) (q := q)
    hprimitive.1 hprimitive.2.1 hs hprimitive.2.2.2.1 v false
  simpa [deBruijnColoringEmbedding, deBruijnColoringSelectorZero,
    deBruijnAffineNeighborMap] using hcov

omit [Fintype (AdjoinRoot q)] in
include hprimitive hs in
theorem coloringEmbed_affine_one (v : DeBruijnColoringVertex s k) :
    (deBruijnAffineMaps (s := s) (k := k) S q
        (deBruijnColoringSelectorOne S v)).eval
        (coloringEmbed (s := s) (k := k) S q v) =
      coloringEmbed (s := s) (k := k) S q (wrappedDeBruijnNeighbor true v) := by
  have hcov := deBruijnAffine_neighbor_covariance
    (s := s) (k := k) (S := S) (q := q)
    hprimitive.1 hprimitive.2.1 hs hprimitive.2.2.2.1 v true
  simpa [deBruijnColoringEmbedding, deBruijnColoringSelectorOne,
    deBruijnAffineNeighborMap] using hcov

/-! ## Satisfiability of the instance is legality of the coloring -/

include hprimitive hs hq hqdeg in
/-- The arithmetization step of Theorem 9: the Definition 3 instance built from a wrapped de
Bruijn coloring problem is satisfiable exactly when the coloring problem has a coloring with
values in `{0, 1}` that satisfies `allowed` at every vertex.

The statement holds for every local rule `allowed`, so it applies in particular to the rule
produced by the CNF-to-de-Bruijn routing step in `PCP.BenSassonSudan.Theorem9`. -/
theorem deBruijnColoringCSP_accepts_iff
    (allowed : DeBruijnColoringVertex s k → (Fin 3 → AdjoinRoot q) → Prop) :
    (deBruijnColoringCSP (s := s) (k := k) S q allowed).Accepts ↔
      ∃ color : DeBruijnColoringVertex s k → AdjoinRoot q,
        (∀ v, allowed v (vertexColoringArgs color
            (wrappedDeBruijnNeighbor false) (wrappedDeBruijnNeighbor true) v)) ∧
        (∀ v i, vertexColoringArgs color
            (wrappedDeBruijnNeighbor false) (wrappedDeBruijnNeighbor true) v i ∈
          booleanColorSet q) := by
  let : CharP (AdjoinRoot q) 2 :=
    charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := q)) 2
  have hEmbed := coloringEmbed_injective hprimitive hs hq hqdeg
  have hDisjoint : ∀ u v : DeBruijnColoringVertex s k,
      coloringEmbed (s := s) (k := k) S q u ≠
        coloringTranslate (s := s) (k := k) q +
          coloringEmbed (s := s) (k := k) S q v := fun u v =>
    deBruijnColoring_translate_disjoint hprimitive hs hq hqdeg u v
  have hAffineZero := coloringEmbed_affine_zero (s := s) (k := k) (q := q)
    hprimitive hs
  have hAffineOne := coloringEmbed_affine_one (s := s) (k := k) (q := q)
    hprimitive hs
  constructor
  · rintro ⟨A, -, hvanish⟩
    refine exists_coloring_of_vertexColoringPolynomial
      (coloringEmbed (s := s) (k := k) S q)
      (coloringTranslate (s := s) (k := k) q)
      (deBruijnColoringSelectorZero S) (deBruijnColoringSelectorOne S)
      (deBruijnAffineMaps (s := s) (k := k) S q)
      (wrappedDeBruijnNeighbor false) (wrappedDeBruijnNeighbor true)
      allowed (booleanColorSet q) hEmbed hDisjoint hAffineZero hAffineOne A ?_
    intro x hx
    have hx' := hvanish x hx
    rw [show (deBruijnColoringCSP (s := s) (k := k) S q allowed).evalArgs A x =
        vertexColoringQuery (coloringTranslate (s := s) (k := k) q)
          (deBruijnAffineMaps (s := s) (k := k) S q) A x from
      deBruijnColoringQuery_eq_vertexColoringQuery A x] at hx'
    exact hx'
  · rintro ⟨color, hAllowed, hColor⟩
    obtain ⟨A, hdeg, hvanish⟩ := exists_deBruijnColoringPolynomial
      hprimitive hs hq hqdeg allowed (booleanColorSet q) color hAllowed hColor
    refine ⟨A, hdeg.trans (Nat.sub_le _ _), fun x hx => ?_⟩
    rw [show (deBruijnColoringCSP (s := s) (k := k) S q allowed).evalArgs A x =
        vertexColoringQuery (coloringTranslate (s := s) (k := k) q)
          (deBruijnAffineMaps (s := s) (k := k) S q) A x from
      deBruijnColoringQuery_eq_vertexColoringQuery A x]
    exact hvanish x hx

end Instance

end

end
end PCP.BenSassonSudan
