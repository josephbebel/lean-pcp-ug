import PCP.BSVW03.Structured.LocalDAG
import PCP.BSVW03.ThreeProver.ClauseSampling
import PCP.HarshaSudan.Varieties

/-!
# The grouped structured-constraint surface

This file constructs the ruled surface `Q_x(u,v) = B_x(u) + v D(u)` used by the local-constraint
test of Section 6.1 of Ben-Sasson–Sudan–Vadhan–Wigderson (BSVW03). The queries of one structured
constraint are grouped onto few lines: all reads of the combined node polynomial lie on one line,
each affine-neighbor read uses one constant line, and all interpolation-node reads for a fixed
zero-propagation equation lie on one coordinate-update line. The line count is therefore
`1 + l + 2*l*m`, independent of the number of interpolation nodes in one block. The surface
interpolates these lines in its first coordinate `u`.

The main results are `structuredConstraintSurfacePoint_at_query` (the surface contains every
query), `structuredConstraintSurface_eventProb_sub_uniform_abs_le` (a uniform point on a uniform
surface is close to uniform in the ambient space), and the degree bound
`structuredConstraintSurfaceRestriction_totalDegree_le` for the restriction of an ambient
polynomial to the surface.
-/

namespace PCP.BSVW03
section

open scoped BigOperators
open PCP.MRLowDegree
open PCP.BGHSV04
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

/-- The grouped affine lines needed by one complete structured constraint. -/
abbrev StructuredConstraintSurfaceLine (l m : ℕ) :=
  Unit ⊕ (Fin l ⊕ ((Fin l × Fin m) × Fin 2))

/-- The number of grouped lines, `1 + l + 2*l*m`. -/
def structuredConstraintSurfaceLineCount (l m : ℕ) : ℕ :=
  1 + l + 2 * l * m

theorem card_structuredConstraintSurfaceLine (l m : ℕ) :
    Fintype.card (StructuredConstraintSurfaceLine l m) =
      structuredConstraintSurfaceLineCount l m := by
  simp [StructuredConstraintSurfaceLine, structuredConstraintSurfaceLineCount]
  ring

/-- The grouped line containing a structured-constraint query. -/
def structuredConstraintQueryLine {h l m : ℕ} :
    StructuredConstraintQuery h m l → StructuredConstraintSurfaceLine l m
  | Sum.inl _ => Sum.inl ()
  | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl i)
  | Sum.inr (Sum.inr (ijb, _)) => Sum.inr (Sum.inr ijb)

/-- The parameter of a structured-constraint query on its grouped line. -/
def structuredConstraintQueryParam
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F) (hhf : h ≤ f)
    (fs : StructuredConstraintNode l m → F) : StructuredConstraintQuery h m l → F
  | Sum.inl node => fs node
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (_, k)) => structuredHNodes basis hhf k

/-- The affine origin of one grouped line at constraint point `x`. -/
def structuredConstraintSurfaceLineBase
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (fs : StructuredConstraintNode l m → F) (x : Fin m → F) :
    StructuredConstraintSurfaceLine l m → (Fin (m + 1) → F)
  | Sum.inl _ => Fin.cons 0 x
  | Sum.inr (Sum.inl i) =>
      Fin.cons (fs (structuredAssignmentNode (wrappedDeBruijnLayerSuccessor hl i)))
        (structuredNeighborOneAt basis hhf hm hhh i.1 x)
  | Sum.inr (Sum.inr ((i, j), b)) =>
      Fin.cons (fs (structuredPropagationNode i j.castSucc b))
        (Function.update x j 0)

/-- The affine direction of one grouped line. -/
def structuredConstraintSurfaceLineDirection
    {F : Type*} [Field F] {l m : ℕ} :
    StructuredConstraintSurfaceLine l m → (Fin (m + 1) → F)
  | Sum.inl _ => Fin.cons 1 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr ((_, j), _)) =>
      Fin.cons 0 (fun k => if k = j then 1 else 0)

/-- Every structured query is exactly the stated point on its grouped affine line. -/
theorem structuredConstraintQueryPoint_eq_line
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (fs : StructuredConstraintNode l m → F) (x : Fin m → F)
    (q : StructuredConstraintQuery h m l) :
    structuredConstraintQueryPoint basis hhf hm hhh hl fs x q =
      structuredConstraintSurfaceLineBase basis hhf hm hhh hl fs x
          (structuredConstraintQueryLine q) +
        structuredConstraintQueryParam basis hhf fs q •
          structuredConstraintSurfaceLineDirection (F := F)
            (structuredConstraintQueryLine q) := by
  rcases q with node | q
  · funext z
    refine Fin.cases ?_ (fun k => ?_) z <;>
      simp [structuredConstraintQueryPoint, structuredConstraintQueryLine,
        structuredConstraintQueryParam, structuredConstraintSurfaceLineBase,
        structuredConstraintSurfaceLineDirection]
  · rcases q with i | q
    · simp [structuredConstraintQueryPoint, structuredConstraintQueryLine,
        structuredConstraintQueryParam, structuredConstraintSurfaceLineBase,
        structuredConstraintSurfaceLineDirection]
    · rcases q with ⟨⟨⟨i, j⟩, b⟩, k⟩
      funext z
      refine Fin.cases ?_ (fun r => ?_) z
      · simp only [structuredConstraintQueryPoint, structuredConstraintQueryLine,
          structuredConstraintQueryParam, structuredConstraintSurfaceLineBase,
          structuredConstraintSurfaceLineDirection, Pi.add_apply, Pi.smul_apply,
          Fin.cons_zero, smul_zero, add_zero]
      · by_cases hr : r = j
        · subst r
          simp [structuredConstraintQueryPoint, structuredConstraintQueryLine,
            structuredConstraintQueryParam, structuredConstraintSurfaceLineBase,
            structuredConstraintSurfaceLineDirection]
        · simp [structuredConstraintQueryPoint, structuredConstraintQueryLine,
            structuredConstraintQueryParam, structuredConstraintSurfaceLineBase,
            structuredConstraintSurfaceLineDirection, hr]

/-- Lagrange interpolation, in the first surface coordinate, of the grouped line origins. -/
def structuredConstraintSurfaceBasePolynomial
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F) (x : Fin m → F)
    (i : Fin (m + 1)) : Polynomial F :=
  Lagrange.interpolate Finset.univ lineTag
    (fun line => structuredConstraintSurfaceLineBase
      basis hhf hm hhh hl fs x line i)

/-- Lagrange interpolation, in the first surface coordinate, of the grouped directions. -/
def structuredConstraintSurfaceDirectionPolynomial
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l m : ℕ} (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (i : Fin (m + 1)) : Polynomial F :=
  Lagrange.interpolate Finset.univ lineTag
    (fun line => structuredConstraintSurfaceLineDirection (F := F) line i)

/-- The grouped ruled surface `Q_x(u,v) = B_x(u) + v D(u)`. -/
def structuredConstraintSurfacePoint
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F) (x : Fin m → F)
    (u v : F) : Fin (m + 1) → F := fun i =>
  Polynomial.eval u
      (structuredConstraintSurfaceBasePolynomial
        basis hhf hm hhh hl lineTag fs x i) +
    v * Polynomial.eval u
      (structuredConstraintSurfaceDirectionPolynomial lineTag i)

/-- The grouped surface contains every query used by its structured constraint. -/
theorem structuredConstraintSurfacePoint_at_query
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F) (x : Fin m → F)
    (q : StructuredConstraintQuery h m l) :
    structuredConstraintSurfacePoint basis hhf hm hhh hl lineTag fs x
        (lineTag (structuredConstraintQueryLine q))
        (structuredConstraintQueryParam basis hhf fs q) =
      structuredConstraintQueryPoint basis hhf hm hhh hl fs x q := by
  rw [structuredConstraintQueryPoint_eq_line basis hhf hm hhh hl fs x q]
  funext i
  have hbase := PCP.MRLowDegree.lagrangeInterpolate_eval_of_mem
    Finset.univ lineTag
    (fun line => structuredConstraintSurfaceLineBase
      basis hhf hm hhh hl fs x line i)
    lineTag.injective.injOn (Finset.mem_univ (structuredConstraintQueryLine q))
  have hdirection := PCP.MRLowDegree.lagrangeInterpolate_eval_of_mem
    Finset.univ lineTag
    (fun line => structuredConstraintSurfaceLineDirection (F := F) line i)
    lineTag.injective.injOn (Finset.mem_univ (structuredConstraintQueryLine q))
  simp only [structuredConstraintSurfacePoint,
    structuredConstraintSurfaceBasePolynomial,
    structuredConstraintSurfaceDirectionPolynomial,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hbase, hdirection]

/-- At the tag of the node-polynomial line, the grouped surface is `(v, x) ↦ Fin.cons v x`. -/
theorem structuredConstraintSurfacePoint_bundled
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F) (x : Fin m → F) (v : F) :
    structuredConstraintSurfacePoint basis hhf hm hhh hl lineTag fs x
        (lineTag (Sum.inl ())) v = Fin.cons v x := by
  funext i
  have hbase := PCP.MRLowDegree.lagrangeInterpolate_eval_of_mem
    Finset.univ lineTag
    (fun line => structuredConstraintSurfaceLineBase
      basis hhf hm hhh hl fs x line i)
    lineTag.injective.injOn (Finset.mem_univ (Sum.inl ()))
  have hdirection := PCP.MRLowDegree.lagrangeInterpolate_eval_of_mem
    Finset.univ lineTag
    (fun line => structuredConstraintSurfaceLineDirection (F := F) line i)
    lineTag.injective.injOn (Finset.mem_univ (Sum.inl ()))
  rw [structuredConstraintSurfacePoint,
    structuredConstraintSurfaceBasePolynomial,
    structuredConstraintSurfaceDirectionPolynomial, hbase, hdirection]
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [structuredConstraintSurfaceLineBase,
      structuredConstraintSurfaceLineDirection]

/-- Every grouped line origin depends affinely on the constraint point `x`. -/
theorem structuredConstraintSurfaceLineBase_affine
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (fs : StructuredConstraintNode l m → F) (x : Fin m → F)
    (line : StructuredConstraintSurfaceLine l m) (i : Fin (m + 1)) :
    structuredConstraintSurfaceLineBase basis hhf hm hhh hl fs x line i =
      structuredConstraintSurfaceLineBase basis hhf hm hhh hl fs 0 line i +
        ∑ j, x j *
          (structuredConstraintSurfaceLineBase basis hhf hm hhh hl fs
              (Pi.single j 1) line i -
            structuredConstraintSurfaceLineBase basis hhf hm hhh hl fs 0 line i) := by
  rcases line with u | line
  · refine Fin.cases ?_ (fun k => ?_) i <;>
      simp [structuredConstraintSurfaceLineBase, Pi.single_apply]
  · rcases line with layer | line
    · refine Fin.cases ?_ (fun k => ?_) i
      · simp [structuredConstraintSurfaceLineBase]
      · let t : Fin m := ⟨(layer.1 / h) % m, Nat.mod_lt _ hm⟩
        by_cases hk : k = t
        · subst k
          simp [structuredConstraintSurfaceLineBase, structuredNeighborOneAt,
            structuredNeighborOne, t, Pi.single_apply, add_comm]
        · simp [structuredConstraintSurfaceLineBase, structuredNeighborOneAt,
            structuredNeighborOne, t, Pi.single_apply, hk]
    · rcases line with ⟨⟨layer, j⟩, b⟩
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [structuredConstraintSurfaceLineBase]
      · by_cases hk : k = j
        · subst k
          simp [structuredConstraintSurfaceLineBase]
        · simp [structuredConstraintSurfaceLineBase, Pi.single_apply, hk]

/-- Lagrange interpolation preserves the affine dependence of grouped line origins on `x`. -/
theorem structuredConstraintSurfaceBasePolynomial_affine
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F) (x : Fin m → F)
    (i : Fin (m + 1)) :
    structuredConstraintSurfaceBasePolynomial basis hhf hm hhh hl lineTag fs x i =
      structuredConstraintSurfaceBasePolynomial basis hhf hm hhh hl lineTag fs 0 i +
        ∑ j, x j •
          (structuredConstraintSurfaceBasePolynomial basis hhf hm hhh hl lineTag fs
              (Pi.single j 1) i -
            structuredConstraintSurfaceBasePolynomial basis hhf hm hhh hl lineTag fs 0 i) := by
  let interpolation : (StructuredConstraintSurfaceLine l m → F) →ₗ[F] Polynomial F :=
    Lagrange.interpolate Finset.univ lineTag
  change interpolation
      (fun line => structuredConstraintSurfaceLineBase
        basis hhf hm hhh hl fs x line i) =
    interpolation
        (fun line => structuredConstraintSurfaceLineBase
          basis hhf hm hhh hl fs 0 line i) +
      ∑ j, x j •
        (interpolation
            (fun line => structuredConstraintSurfaceLineBase
              basis hhf hm hhh hl fs (Pi.single j 1) line i) -
          interpolation
            (fun line => structuredConstraintSurfaceLineBase
              basis hhf hm hhh hl fs 0 line i))
  have hvalues :
      (fun line => structuredConstraintSurfaceLineBase
        basis hhf hm hhh hl fs x line i) =
        (fun line => structuredConstraintSurfaceLineBase
          basis hhf hm hhh hl fs 0 line i) +
          ∑ j, x j •
            ((fun line => structuredConstraintSurfaceLineBase
                basis hhf hm hhh hl fs (Pi.single j 1) line i) -
              fun line => structuredConstraintSurfaceLineBase
                basis hhf hm hhh hl fs 0 line i) := by
    funext line
    simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul] using
        structuredConstraintSurfaceLineBase_affine
          basis hhf hm hhh hl fs x line i
  rw [hvalues, map_add, map_sum]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul, map_sub]

/-- The polynomial matrix of the linear part of `(v,x) ↦ Q_x(u,v)`. -/
def structuredConstraintSurfaceLinearMatrix
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial F) := fun i =>
  Fin.cases (structuredConstraintSurfaceDirectionPolynomial lineTag i) (fun j =>
    structuredConstraintSurfaceBasePolynomial basis hhf hm hhh hl lineTag fs
        (Pi.single j 1) i -
      structuredConstraintSurfaceBasePolynomial basis hhf hm hhh hl lineTag fs 0 i)

/-- The grouped surface map is a translation followed by its polynomial linear part. -/
theorem structuredConstraintSurfacePoint_eq_translation_add_mulVec
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F) (x : Fin m → F) (u v : F) :
    structuredConstraintSurfacePoint basis hhf hm hhh hl lineTag fs x u v =
      (fun i => Polynomial.eval u
        (structuredConstraintSurfaceBasePolynomial
          basis hhf hm hhh hl lineTag fs 0 i)) +
        ((structuredConstraintSurfaceLinearMatrix
            basis hhf hm hhh hl lineTag fs).map
          (Polynomial.evalRingHom u)).mulVec (Fin.cons v x) := by
  funext i
  have hbase := congrArg (Polynomial.evalRingHom u)
    (structuredConstraintSurfaceBasePolynomial_affine
      basis hhf hm hhh hl lineTag fs x i)
  simp only [map_add, map_sum, Polynomial.coe_evalRingHom] at hbase
  simp_rw [Polynomial.eval_smul, Polynomial.eval_sub] at hbase
  simp only [smul_eq_mul] at hbase
  have hsum :
      (∑ j, x j *
        (Polynomial.eval u
            (structuredConstraintSurfaceBasePolynomial
              basis hhf hm hhh hl lineTag fs (Pi.single j 1) i) -
          Polynomial.eval u
            (structuredConstraintSurfaceBasePolynomial
              basis hhf hm hhh hl lineTag fs 0 i))) =
        ∑ j,
          (Polynomial.eval u
              (structuredConstraintSurfaceBasePolynomial
                basis hhf hm hhh hl lineTag fs (Pi.single j 1) i) -
            Polynomial.eval u
              (structuredConstraintSurfaceBasePolynomial
                basis hhf hm hhh hl lineTag fs 0 i)) * x j := by
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hsum] at hbase
  rw [structuredConstraintSurfacePoint, Pi.add_apply, hbase]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.map_apply,
    structuredConstraintSurfaceLinearMatrix, Fin.cases_zero, Fin.cons_zero,
    Fin.cases_succ, Fin.cons_succ, Polynomial.coe_evalRingHom,
    Polynomial.eval_sub]
  ring

/-- At the tag of the node-polynomial line, the evaluated linear-part matrix is the
identity. -/
theorem structuredConstraintSurfaceLinearMatrix_eval_bundled
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F) :
    (structuredConstraintSurfaceLinearMatrix
      basis hhf hm hhh hl lineTag fs).map
        (Polynomial.evalRingHom (lineTag (Sum.inl ()))) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun k => ?_) j
  · have hdirection := PCP.MRLowDegree.lagrangeInterpolate_eval_of_mem
      Finset.univ lineTag
      (fun line => structuredConstraintSurfaceLineDirection (F := F) line i)
      lineTag.injective.injOn (Finset.mem_univ (Sum.inl ()))
    simp only [Matrix.map_apply, structuredConstraintSurfaceLinearMatrix,
      Fin.cases_zero, Polynomial.coe_evalRingHom, Matrix.one_apply]
    rw [structuredConstraintSurfaceDirectionPolynomial, hdirection]
    refine Fin.cases ?_ (fun r => ?_) i <;>
      simp [structuredConstraintSurfaceLineDirection]
  · have hbaseOne := PCP.MRLowDegree.lagrangeInterpolate_eval_of_mem
      Finset.univ lineTag
      (fun line => structuredConstraintSurfaceLineBase
        basis hhf hm hhh hl fs (Pi.single k 1) line i)
      lineTag.injective.injOn (Finset.mem_univ (Sum.inl ()))
    have hbaseZero := PCP.MRLowDegree.lagrangeInterpolate_eval_of_mem
      Finset.univ lineTag
      (fun line => structuredConstraintSurfaceLineBase
        basis hhf hm hhh hl fs 0 line i)
      lineTag.injective.injOn (Finset.mem_univ (Sum.inl ()))
    simp only [Matrix.map_apply, structuredConstraintSurfaceLinearMatrix,
      Fin.cases_succ, Polynomial.coe_evalRingHom, Matrix.one_apply]
    rw [structuredConstraintSurfaceBasePolynomial,
      structuredConstraintSurfaceBasePolynomial, Polynomial.eval_sub,
      hbaseOne, hbaseZero]
    refine Fin.cases ?_ (fun r => ?_) i
    · simp [structuredConstraintSurfaceLineBase]
      exact (Fin.succ_ne_zero k).symm
    · simp [structuredConstraintSurfaceLineBase, Pi.single_apply]

/-- Every interpolated line-origin coordinate has degree below the grouped line count. -/
theorem structuredConstraintSurfaceBasePolynomial_natDegree_lt
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F) (x : Fin m → F)
    (i : Fin (m + 1)) :
    (structuredConstraintSurfaceBasePolynomial
      basis hhf hm hhh hl lineTag fs x i).natDegree <
      structuredConstraintSurfaceLineCount l m := by
  let p := structuredConstraintSurfaceBasePolynomial
    basis hhf hm hhh hl lineTag fs x i
  change p.natDegree < structuredConstraintSurfaceLineCount l m
  by_cases hp : p = 0
  · simp [hp, structuredConstraintSurfaceLineCount]
  · have hdegree := PCP.MRLowDegree.lagrangeInterpolate_natDegree_lt_card
      Finset.univ lineTag
      (fun line => structuredConstraintSurfaceLineBase
        basis hhf hm hhh hl fs x line i)
      lineTag.injective.injOn hp
    rw [Finset.card_univ, card_structuredConstraintSurfaceLine] at hdegree
    simpa only [p, structuredConstraintSurfaceBasePolynomial] using hdegree

/-- Every interpolated line-direction coordinate has degree below the grouped line count. -/
theorem structuredConstraintSurfaceDirectionPolynomial_natDegree_lt
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l m : ℕ} (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (i : Fin (m + 1)) :
    (structuredConstraintSurfaceDirectionPolynomial lineTag i).natDegree <
      structuredConstraintSurfaceLineCount l m := by
  let p := structuredConstraintSurfaceDirectionPolynomial lineTag i
  change p.natDegree < structuredConstraintSurfaceLineCount l m
  by_cases hp : p = 0
  · simp [hp, structuredConstraintSurfaceLineCount]
  · have hdegree := PCP.MRLowDegree.lagrangeInterpolate_natDegree_lt_card
      Finset.univ lineTag
      (fun line => structuredConstraintSurfaceLineDirection (F := F) line i)
      lineTag.injective.injOn hp
    rw [Finset.card_univ, card_structuredConstraintSurfaceLine] at hdegree
    simpa only [p, structuredConstraintSurfaceDirectionPolynomial] using hdegree

/-- Every entry of the grouped surface's polynomial linear part has degree at most `L-1`. -/
theorem structuredConstraintSurfaceLinearMatrix_entry_natDegree_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F) (i j : Fin (m + 1)) :
    (structuredConstraintSurfaceLinearMatrix
      basis hhf hm hhh hl lineTag fs i j).natDegree ≤
        structuredConstraintSurfaceLineCount l m - 1 := by
  refine Fin.cases ?_ (fun k => ?_) j
  · exact Nat.le_sub_one_of_lt
      (structuredConstraintSurfaceDirectionPolynomial_natDegree_lt lineTag i)
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact Nat.le_sub_one_of_lt
        (structuredConstraintSurfaceBasePolynomial_natDegree_lt
          basis hhf hm hhh hl lineTag fs (Pi.single k 1) i)
    · exact Nat.le_sub_one_of_lt
        (structuredConstraintSurfaceBasePolynomial_natDegree_lt
          basis hhf hm hhh hl lineTag fs 0 i)

/-- The grouped surface determinant has degree at most `(m+1)(L-1)`. -/
theorem structuredConstraintSurfaceLinearMatrix_det_natDegree_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F) :
    (structuredConstraintSurfaceLinearMatrix
      basis hhf hm hhh hl lineTag fs).det.natDegree ≤
        (m + 1) * (structuredConstraintSurfaceLineCount l m - 1) := by
  simpa using polynomialMatrix_det_natDegree_le
    (structuredConstraintSurfaceLinearMatrix
      basis hhf hm hhh hl lineTag fs)
    (structuredConstraintSurfaceLineCount l m - 1)
    (structuredConstraintSurfaceLinearMatrix_entry_natDegree_le
      basis hhf hm hhh hl lineTag fs)

/-- The determinant evaluates to one at the tag of the node-polynomial line. -/
theorem structuredConstraintSurfaceLinearMatrix_det_eval_bundled
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F) :
    Polynomial.eval (lineTag (Sum.inl ()))
        (structuredConstraintSurfaceLinearMatrix
          basis hhf hm hhh hl lineTag fs).det = 1 := by
  change (Polynomial.evalRingHom (lineTag (Sum.inl ())))
    (structuredConstraintSurfaceLinearMatrix
      basis hhf hm hhh hl lineTag fs).det = 1
  rw [RingHom.map_det]
  change ((structuredConstraintSurfaceLinearMatrix
    basis hhf hm hhh hl lineTag fs).map
      (Polynomial.evalRingHom (lineTag (Sum.inl ())))).det = 1
  rw [structuredConstraintSurfaceLinearMatrix_eval_bundled]
  exact Matrix.det_one

/-- The determinant polynomial of the grouped surface is nonzero. -/
theorem structuredConstraintSurfaceLinearMatrix_det_ne_zero
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F) :
    (structuredConstraintSurfaceLinearMatrix
      basis hhf hm hhh hl lineTag fs).det ≠ 0 := by
  intro hzero
  have h := structuredConstraintSurfaceLinearMatrix_det_eval_bundled
    basis hhf hm hhh hl lineTag fs
  rw [hzero, Polynomial.eval_zero] at h
  exact zero_ne_one h

/-- A nonsingular first surface coordinate makes `(v,x) ↦ Q_x(u,v)` an affine bijection. -/
theorem structuredConstraintSurfaceChart_bijective_of_det_ne_zero
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F) (u : F)
    (hdet : Polynomial.eval u
      (structuredConstraintSurfaceLinearMatrix
        basis hhf hm hhh hl lineTag fs).det ≠ 0) :
    Function.Bijective (fun vx : F × (Fin m → F) =>
      structuredConstraintSurfacePoint
        basis hhf hm hhh hl lineTag fs vx.2 u vx.1) := by
  let M := (structuredConstraintSurfaceLinearMatrix
    basis hhf hm hhh hl lineTag fs).map (Polynomial.evalRingHom u)
  have hdetM : M.det ≠ 0 := by
    intro hzero
    apply hdet
    change (Polynomial.evalRingHom u)
      (structuredConstraintSurfaceLinearMatrix
        basis hhf hm hhh hl lineTag fs).det = 0
    rw [RingHom.map_det]
    change M.det = 0
    exact hzero
  have hMunit : IsUnit M :=
    (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdetM)
  have hMbij : Function.Bijective M.mulVec :=
    ((Matrix.mulVec_injective_iff_isUnit).mpr hMunit).bijective_of_finite
  let translation : Fin (m + 1) → F := fun i => Polynomial.eval u
    (structuredConstraintSurfaceBasePolynomial
      basis hhf hm hhh hl lineTag fs 0 i)
  have hadd := AddGroup.addLeft_bijective translation
  have hcons : Function.Bijective
      (fun vx : F × (Fin m → F) =>
        @Fin.cons m (fun _ : Fin (m + 1) => F) vx.1 vx.2) :=
    (Fin.consEquiv (fun _ : Fin (m + 1) => F)).bijective
  have hfun :
      (fun vx : F × (Fin m → F) =>
        structuredConstraintSurfacePoint
          basis hhf hm hhh hl lineTag fs vx.2 u vx.1) =
      fun vx => translation + M.mulVec (Fin.cons vx.1 vx.2) := by
    funext vx
    exact structuredConstraintSurfacePoint_eq_translation_add_mulVec
      basis hhf hm hhh hl lineTag fs vx.2 u vx.1
  rw [hfun]
  exact hadd.comp (hMbij.comp hcons)

/-- The exceptional first coordinates at which the grouped surface chart is singular. -/
def structuredConstraintSurfaceBadCharts
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F) : Finset F :=
  Finset.univ.filter fun u => Polynomial.eval u
    (structuredConstraintSurfaceLinearMatrix
      basis hhf hm hhh hl lineTag fs).det = 0

/-- At most `(m+1)(L-1)` first-coordinate charts are singular. -/
theorem structuredConstraintSurfaceBadCharts_card_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F) :
    (structuredConstraintSurfaceBadCharts
      basis hhf hm hhh hl lineTag fs).card ≤
        (m + 1) * (structuredConstraintSurfaceLineCount l m - 1) := by
  exact (PCP.polynomial_rootSet_card_le_natDegree
    (structuredConstraintSurfaceLinearMatrix
      basis hhf hm hhh hl lineTag fs).det
    (structuredConstraintSurfaceLinearMatrix_det_ne_zero
      basis hhf hm hhh hl lineTag fs)).trans
    (structuredConstraintSurfaceLinearMatrix_det_natDegree_le
      basis hhf hm hhh hl lineTag fs)

/-- On a nonsingular chart, averaging over `(v,x)` is exactly the ambient uniform distribution. -/
theorem structuredConstraintSurface_goodChart_eventProb_eq
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F)
    (A : (Fin (m + 1) → F) → Prop) (u : F)
    (hdet : Polynomial.eval u
      (structuredConstraintSurfaceLinearMatrix
        basis hhf hm hhh hl lineTag fs).det ≠ 0) :
    Probability.eventProb (fun vx : F × (Fin m → F) =>
      A (structuredConstraintSurfacePoint
        basis hhf hm hhh hl lineTag fs vx.2 u vx.1)) =
      Probability.eventProb A := by
  let e : (F × (Fin m → F)) ≃ (Fin (m + 1) → F) :=
    Equiv.ofBijective
      (fun vx => structuredConstraintSurfacePoint
        basis hhf hm hhh hl lineTag fs vx.2 u vx.1)
      (structuredConstraintSurfaceChart_bijective_of_det_ne_zero
        basis hhf hm hhh hl lineTag fs u hdet)
  exact Probability.eventProb_equiv e
    (fun vx => A (structuredConstraintSurfacePoint
      basis hhf hm hhh hl lineTag fs vx.2 u vx.1))
    A (fun vx => Iff.rfl)

/-- **Grouped-surface sampler (BSVW03 Section 6.1).** For every event `A`, the probability that
a uniform point `(v, x)` on the surface at a uniform `u` lies in `A` differs from the ambient
probability of `A` by at most the singular-chart fraction `(m+1)(L-1)/|F|`, with `L` the line
count. -/
theorem structuredConstraintSurface_eventProb_sub_uniform_abs_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F)
    (A : (Fin (m + 1) → F) → Prop) :
    |Probability.eventProb (fun sample : F × (F × (Fin m → F)) =>
        A (structuredConstraintSurfacePoint basis hhf hm hhh hl lineTag fs
          sample.2.2 sample.1 sample.2.1)) - Probability.eventProb A| ≤
      (((m + 1) * (structuredConstraintSurfaceLineCount l m - 1) : ℕ) : ℝ) /
        (Fintype.card F : ℝ) := by
  let bad := structuredConstraintSurfaceBadCharts
    basis hhf hm hhh hl lineTag fs
  let fiber : F → ℝ := fun u =>
    Probability.eventProb (fun vx : F × (Fin m → F) =>
      A (structuredConstraintSurfacePoint
        basis hhf hm hhh hl lineTag fs vx.2 u vx.1))
  have hpoint : ∀ u : F,
      |fiber u - Probability.eventProb A| ≤ Probability.propIndicator (u ∈ bad) := by
    intro u
    by_cases hu : u ∈ bad
    · have hFiberNonneg := Probability.eventProb_nonneg
        (fun vx : F × (Fin m → F) =>
          A (structuredConstraintSurfacePoint
            basis hhf hm hhh hl lineTag fs vx.2 u vx.1))
      have hFiberLe := Probability.eventProb_le_one
        (fun vx : F × (Fin m → F) =>
          A (structuredConstraintSurfacePoint
            basis hhf hm hhh hl lineTag fs vx.2 u vx.1))
      have hANonneg := Probability.eventProb_nonneg A
      have hALe := Probability.eventProb_le_one A
      simp [Probability.propIndicator, hu]
      rw [abs_le]
      constructor <;> dsimp only [fiber] <;> linarith
    · have hdet : Polynomial.eval u
          (structuredConstraintSurfaceLinearMatrix
            basis hhf hm hhh hl lineTag fs).det ≠ 0 := by
        simpa only [bad, structuredConstraintSurfaceBadCharts, Finset.mem_filter,
          Finset.mem_univ, true_and] using hu
      have heq := structuredConstraintSurface_goodChart_eventProb_eq
        basis hhf hm hhh hl lineTag fs A u hdet
      simp only [fiber, heq, sub_self, abs_zero, Probability.propIndicator]
      simp [hu]
  rw [Probability.eventProb_prod_eq_avg_right]
  have havgSub :
      Probability.avg fiber - Probability.eventProb A =
        Probability.avg (fun u : F => fiber u - Probability.eventProb A) := by
    rw [Probability.avg_sub, Probability.avg_const]
  rw [havgSub]
  calc
    |Probability.avg (fun u : F => fiber u - Probability.eventProb A)| ≤
        Probability.avg (fun u : F => |fiber u - Probability.eventProb A|) :=
      Probability.abs_avg_le_avg_abs _
    _ ≤ Probability.avg (fun u : F => Probability.propIndicator (u ∈ bad)) :=
      Probability.avg_le_avg hpoint
    _ = Probability.eventProb (fun u : F => u ∈ bad) := rfl
    _ = (bad.card : ℝ) / (Fintype.card F : ℝ) := by
      rw [Probability.eventProb_mem_finset]
    _ ≤ (((m + 1) * (structuredConstraintSurfaceLineCount l m - 1) : ℕ) : ℝ) /
        (Fintype.card F : ℝ) := by
      exact div_le_div_of_nonneg_right
        (by
          exact_mod_cast (structuredConstraintSurfaceBadCharts_card_le
            basis hhf hm hhh hl lineTag fs))
        (Nat.cast_nonneg _)

/-- The bivariate polynomial variety whose evaluation is the grouped ruled surface. -/
def structuredConstraintSurfaceVariety
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F) (x : Fin m → F) :
    PCP.HarshaSudan.Variety F 2 (m + 1) := fun i =>
  Polynomial.toMvPolynomial 0
      (structuredConstraintSurfaceBasePolynomial
        basis hhf hm hhh hl lineTag fs x i) +
    MvPolynomial.X 1 * Polynomial.toMvPolynomial 0
      (structuredConstraintSurfaceDirectionPolynomial lineTag i)

/-- Evaluating the polynomial variety gives the grouped ruled-surface point. -/
theorem structuredConstraintSurfaceVariety_evalAt
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F) (x : Fin m → F) (u v : F) :
    (structuredConstraintSurfaceVariety basis hhf hm hhh hl lineTag fs x).evalAt
        (Fin.cons u (fun _ : Fin 1 => v)) =
      structuredConstraintSurfacePoint basis hhf hm hhh hl lineTag fs x u v := by
  funext i
  simp [structuredConstraintSurfaceVariety, PCP.HarshaSudan.Variety.evalAt,
    structuredConstraintSurfacePoint]

/-- Every coordinate of the grouped surface has total degree at most its line count. -/
theorem structuredConstraintSurfaceVariety_degreeLE
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F) (x : Fin m → F) :
    (structuredConstraintSurfaceVariety basis hhf hm hhh hl lineTag fs x).DegreeLE
      (structuredConstraintSurfaceLineCount l m) := by
  intro i
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (Grassmann.Affine.FiniteDifference.totalDegree_toMvPolynomial_le_natDegree _ _).trans
      (Nat.le_of_lt (structuredConstraintSurfaceBasePolynomial_natDegree_lt
        basis hhf hm hhh hl lineTag fs x i))
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hx : (MvPolynomial.X (1 : Fin 2) :
        MvPolynomial (Fin 2) F).totalDegree ≤ 1 := by simp
    have hd :
        (Polynomial.toMvPolynomial (0 : Fin 2)
          (structuredConstraintSurfaceDirectionPolynomial lineTag i)).totalDegree <
            structuredConstraintSurfaceLineCount l m :=
      (Grassmann.Affine.FiniteDifference.totalDegree_toMvPolynomial_le_natDegree _ _).trans_lt
        (structuredConstraintSurfaceDirectionPolynomial_natDegree_lt lineTag i)
    have hcount : 0 < structuredConstraintSurfaceLineCount l m := by
      simp [structuredConstraintSurfaceLineCount]
    have hd' :
        (Polynomial.toMvPolynomial (0 : Fin 2)
          (structuredConstraintSurfaceDirectionPolynomial lineTag i)).totalDegree ≤
            structuredConstraintSurfaceLineCount l m - 1 :=
      Nat.le_sub_one_of_lt hd
    exact (Nat.add_le_add hx hd').trans (by omega)

/-- The honest surface answer: the restriction of the ambient polynomial to the grouped
surface. -/
def structuredConstraintSurfaceRestriction
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F)
    (P : MvPolynomial (Fin (m + 1)) F) (x : Fin m → F) :
    MvPolynomial (Fin 2) F :=
  (structuredConstraintSurfaceVariety basis hhf hm hhh hl lineTag fs x).restrict P

/-- Honest restriction evaluation agrees with ambient evaluation on the grouped surface. -/
theorem structuredConstraintSurfaceRestriction_eval
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F)
    (P : MvPolynomial (Fin (m + 1)) F) (x : Fin m → F) (u v : F) :
    MvPolynomial.eval (Fin.cons u (fun _ : Fin 1 => v))
        (structuredConstraintSurfaceRestriction
          basis hhf hm hhh hl lineTag fs P x) =
      MvPolynomial.eval
        (structuredConstraintSurfacePoint basis hhf hm hhh hl lineTag fs x u v) P := by
  rw [structuredConstraintSurfaceRestriction, PCP.HarshaSudan.Variety.eval_restrict,
    structuredConstraintSurfaceVariety_evalAt]

/-- The restriction of a degree-`d` ambient polynomial to the surface has total degree at most
`d*L`, with `L` the line count. -/
theorem structuredConstraintSurfaceRestriction_totalDegree_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m d : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F)
    (P : MvPolynomial (Fin (m + 1)) F) (hP : P.totalDegree ≤ d)
    (x : Fin m → F) :
    (structuredConstraintSurfaceRestriction
      basis hhf hm hhh hl lineTag fs P x).totalDegree ≤
        d * structuredConstraintSurfaceLineCount l m := by
  exact (PCP.HarshaSudan.Variety.totalDegree_restrict_le
    (structuredConstraintSurfaceVariety_degreeLE
      basis hhf hm hhh hl lineTag fs x) P).trans
    (Nat.mul_le_mul_right (structuredConstraintSurfaceLineCount l m) hP)

end

end
end PCP.BSVW03
