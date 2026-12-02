import PCP.BenSassonSudan.Coloring.Arithmetization
import PCP.BenSassonSudan.DeBruijn.Embedding
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.CharP.Algebra

/-!
# Concrete de Bruijn-coloring arithmetization

This file instantiates the nodal arithmetization of `PCP.BenSassonSudan.Coloring.Arithmetization`
for the wrapped de Bruijn graph with period `2^s - 1`, embedded in `𝔽₂[X]/(q)` by
`deBruijnFieldEmbedding`, as in the full version of Ben-Sasson--Sudan.  The conference version's
optimized nine-map, multilinear-degree variant is not formalized here; the local coloring rule
remains the paper's per-vertex predicate on three colors.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

/-! ## The explicit translate outside the low-degree image -/

/-- Vertices of the wrapped de Bruijn graph on `k`-bit words with period `2^s - 1`. -/
abbrev DeBruijnColoringVertex (s k : ℕ) :=
  WrappedDeBruijnVertex k (2 ^ s - 1)

/-- The field embedding `deBruijnFieldEmbedding` of a de Bruijn vertex into `𝔽₂[X]/(q)`. -/
def deBruijnColoringEmbedding {s k : ℕ} (S q : Polynomial (ZMod 2))
    (v : DeBruijnColoringVertex s k) : AdjoinRoot q :=
  deBruijnFieldEmbedding (s := s) S q v.1 v.2.val

/-- The translate `ζ = X^(s+k+1)` (mod `q`), which moves the vertex carrier to a disjoint copy
(`deBruijnColoring_translate_disjoint`). -/
def deBruijnColoringTranslate {s k : ℕ} (q : Polynomial (ZMod 2)) :
    AdjoinRoot q :=
  AdjoinRoot.mk q (Polynomial.X ^ (s + k + 1))

/-- No embedded vertex equals `ζ` plus another embedded vertex: the vertex carrier and its
translate by `X^(s+k+1)` are disjoint when `deg q > s + k + 1`. -/
theorem deBruijnColoring_translate_disjoint
    {s k : ℕ} {S q : Polynomial (ZMod 2)}
    [NeZero k] [NeZero (2 ^ s - 1)] [Fact (Irreducible q)]
    (hprimitive : PrimitivePolynomial s S) (hs : 1 < s)
    (hq : q.Monic) (hqdeg : s + k + 1 < q.natDegree)
    (u v : DeBruijnColoringVertex s k) :
    deBruijnColoringEmbedding S q u ≠
      deBruijnColoringTranslate (s := s) (k := k) q +
        deBruijnColoringEmbedding S q v := by
  intro heq
  have hrep_le (w : Fin k → Bool) (i : ℕ) :
      (quotientRepresentative (s := s) S w i).natDegree ≤ s + k := by
    rw [quotientRepresentative]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · exact wordPolynomial_natDegree_le w
    · have hrem := wordRemainder_natDegree_lt hprimitive.1
        hprimitive.2.1 (Nat.zero_lt_of_lt hs) i
      omega
  have hrep_u_lt :
      (quotientRepresentative (s := s) S u.1 u.2.val).natDegree <
        s + k + 1 := by
    exact (hrep_le u.1 u.2.val).trans_lt (by omega)
  have hrep_v_lt :
      (quotientRepresentative (s := s) S v.1 v.2.val).natDegree <
        s + k + 1 := by
    exact (hrep_le v.1 v.2.val).trans_lt (by omega)
  have hrep_u_q :
      (quotientRepresentative (s := s) S u.1 u.2.val).natDegree < q.natDegree := by
    exact hrep_u_lt.trans hqdeg
  have hrep_v_q :
      (quotientRepresentative (s := s) S v.1 v.2.val).natDegree < q.natDegree := by
    exact hrep_v_lt.trans hqdeg
  have htranslate_q :
      (Polynomial.X ^ (s + k + 1) +
        quotientRepresentative (s := s) S v.1 v.2.val).natDegree < q.natDegree := by
    apply (Polynomial.natDegree_add_le _ _).trans_lt
    apply max_lt
    · simpa using hqdeg
    · exact hrep_v_q
  have hpoly :
      quotientRepresentative (s := s) S u.1 u.2.val =
        Polynomial.X ^ (s + k + 1) +
          quotientRepresentative (s := s) S v.1 v.2.val := by
    apply adjoinRoot_mk_injective_of_natDegree_lt hq hrep_u_q htranslate_q
    change AdjoinRoot.mk q
        (quotientRepresentative (s := s) S u.1 u.2.val) =
      AdjoinRoot.mk q (Polynomial.X ^ (s + k + 1)) +
        AdjoinRoot.mk q
          (quotientRepresentative (s := s) S v.1 v.2.val)
    exact heq
  have hcoeff := congrArg
    (fun p : Polynomial (ZMod 2) => p.coeff (s + k + 1)) hpoly
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hrep_u_lt,
    Polynomial.coeff_add,
    Polynomial.coeff_X_pow_self,
    Polynomial.coeff_eq_zero_of_natDegree_lt hrep_v_lt] at hcoeff
  exact one_ne_zero hcoeff.symm

/-! ## The ten affine queries of the full-version construction -/

/-- The ten affine maps queried by the constraint: the identity, the reflection `x ↦ ζ - x`, and
the eight de Bruijn neighbor maps `deBruijnAffineMaps`. -/
def deBruijnColoringAffineFamily {s k : ℕ} (S q : Polynomial (ZMod 2))
    (ζ : AdjoinRoot q) : Fin 10 → AffineMap (AdjoinRoot q) :=
  Fin.cases
    { slope := 1, offset := 0 }
    (fun i =>
      Fin.cases
        { slope := -1, offset := ζ }
        (fun j => deBruijnAffineMaps (s := s) (k := k) S q j) i)

@[simp] theorem deBruijnColoringAffineFamily_zero
    {s k : ℕ} (S q : Polynomial (ZMod 2)) (ζ : AdjoinRoot q) :
    deBruijnColoringAffineFamily (s := s) (k := k) S q ζ 0 =
      ({ slope := 1, offset := 0 } : AffineMap (AdjoinRoot q)) := by
  rfl

@[simp] theorem deBruijnColoringAffineFamily_one
    {s k : ℕ} (S q : Polynomial (ZMod 2)) (ζ : AdjoinRoot q) :
    deBruijnColoringAffineFamily (s := s) (k := k) S q ζ 1 =
      ({ slope := -1, offset := ζ } : AffineMap (AdjoinRoot q)) := by
  rfl

@[simp] theorem deBruijnColoringAffineFamily_affine
    {s k : ℕ} (S q : Polynomial (ZMod 2)) (ζ : AdjoinRoot q)
    (j : Fin 8) :
    deBruijnColoringAffineFamily (s := s) (k := k) S q ζ
        (Fin.succ (Fin.succ j)) =
      deBruijnAffineMaps (s := s) (k := k) S q j := by
  rfl

theorem adjoinRoot_root_ne_zero_of_monic_of_one_lt_natDegree
    {q : Polynomial (ZMod 2)} (hq : q.Monic) (hqdeg : 1 < q.natDegree) :
    AdjoinRoot.root q ≠ 0 := by
  rw [AdjoinRoot.root]
  apply AdjoinRoot.mk_ne_zero_of_natDegree_lt hq
  · exact Polynomial.X_ne_zero
  · simp only [Polynomial.natDegree_X]
    omega

theorem deBruijnColoringAffineFamily_slope_ne_zero
    {s k : ℕ} (S q : Polynomial (ZMod 2)) (ζ : AdjoinRoot q)
    (hq : q.Monic) (hqdeg : 1 < q.natDegree) (i : Fin 10) :
    (deBruijnColoringAffineFamily (s := s) (k := k) S q ζ i).slope ≠ 0 := by
  have hone : (1 : AdjoinRoot q) ≠ 0 := by
    have hmk :
        AdjoinRoot.mk q (Polynomial.C (1 : ZMod 2)) ≠ 0 := by
      apply AdjoinRoot.mk_ne_zero_of_natDegree_lt hq
      · exact Polynomial.C_ne_zero.mpr (by decide)
      · simp only [Polynomial.natDegree_C]
        omega
    simpa only [AdjoinRoot.mk_C, map_one] using hmk
  obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i
  · exact hone
  obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i
  · exact neg_ne_zero.mpr hone
  have hroot := adjoinRoot_root_ne_zero_of_monic_of_one_lt_natDegree hq hqdeg
  rw [deBruijnColoringAffineFamily_affine]
  fin_cases i <;> simp [deBruijnAffineMaps, deBruijnAffineMap, hroot]

/-- The index of the affine map sending `v` to its `false`-neighbor. -/
def deBruijnColoringSelectorZero {s k : ℕ}
    (S : Polynomial (ZMod 2)) [NeZero k]
    (v : DeBruijnColoringVertex s k) : Fin 8 :=
  deBruijnAffineNeighborIndex S v false

/-- The index of the affine map sending `v` to its `true`-neighbor. -/
def deBruijnColoringSelectorOne {s k : ℕ}
    (S : Polynomial (ZMod 2)) [NeZero k]
    (v : DeBruijnColoringVertex s k) : Fin 8 :=
  deBruijnAffineNeighborIndex S v true

theorem deBruijnColoringSelectorZero_ne_selectorOne
    {s k : ℕ} (S : Polynomial (ZMod 2)) [NeZero k]
    (v : DeBruijnColoringVertex s k) :
    deBruijnColoringSelectorZero S v ≠ deBruijnColoringSelectorOne S v := by
  intro h
  have hval := congrArg Fin.val h
  cases hcarry : remainderCarryBit S v.2.val <;>
    cases hlast : v.1 (lastBit : Fin k) <;>
    simp [deBruijnColoringSelectorZero, deBruijnColoringSelectorOne,
      deBruijnAffineNeighborIndex, deBruijnAffineIndex,
      deBruijnAffineSecondBit, hcarry, hlast] at hval

/-- The bundled coloring constraint for the de Bruijn graph, with local color predicate
`allowed` and color set `colorSet`. -/
def deBruijnColoringConstraintOfAllowed
    {s k : ℕ} (S q : Polynomial (ZMod 2))
    [NeZero k] [Fact (Irreducible q)]
    (ζ : AdjoinRoot q)
    (allowed : DeBruijnColoringVertex s k →
      (Fin 3 → AdjoinRoot q) → Prop) (colorSet : Finset (AdjoinRoot q)) :
    MvPolynomial (Fin 11) (AdjoinRoot q) :=
  bundledColoringConstraintOfAllowed
    (fun v => deBruijnColoringEmbedding S q v) ζ
    (deBruijnColoringSelectorZero S) (deBruijnColoringSelectorOne S)
    allowed colorSet

theorem deBruijnColoringConstraintOfAllowed_degreeOf_succ_le
    {s k : ℕ} (S q : Polynomial (ZMod 2))
    [NeZero k] [Fact (Irreducible q)]
    (ζ : AdjoinRoot q)
    (allowed : DeBruijnColoringVertex s k →
      (Fin 3 → AdjoinRoot q) → Prop)
    (colorSet : Finset (AdjoinRoot q)) (i : Fin 10) :
    MvPolynomial.degreeOf i.succ
        (deBruijnColoringConstraintOfAllowed S q ζ allowed colorSet) ≤
      colorSet.card := by
  simpa [deBruijnColoringConstraintOfAllowed] using
    (bundledColoringConstraintOfAllowed_degreeOf_succ_le
      (embed := fun v : DeBruijnColoringVertex s k =>
        deBruijnColoringEmbedding S q v)
      (ζ := ζ)
      (selectorZero := deBruijnColoringSelectorZero S)
      (selectorOne := deBruijnColoringSelectorOne S)
      (hselector := fun v =>
        deBruijnColoringSelectorZero_ne_selectorOne S v)
      (allowed := allowed) (colorSet := colorSet) i)

/-- The eleven arguments of the constraint at `x`: `x` itself and `A` at the ten affine images of
`x`. -/
def deBruijnColoringQuery
    {s k : ℕ} (S q : Polynomial (ZMod 2)) (ζ : AdjoinRoot q)
    [Fact (Irreducible q)]
    (A : Polynomial (AdjoinRoot q)) (x : AdjoinRoot q) : Fin 11 → AdjoinRoot q :=
  Fin.cons x (fun i =>
    A.eval ((deBruijnColoringAffineFamily (s := s) (k := k) S q ζ i).eval x))

theorem deBruijnColoringQuery_zero
    {s k : ℕ} (S q : Polynomial (ZMod 2)) (ζ : AdjoinRoot q)
    [Fact (Irreducible q)]
    (A : Polynomial (AdjoinRoot q)) (x : AdjoinRoot q) :
    deBruijnColoringQuery (s := s) (k := k) S q ζ A x 0 = x := by
  rfl

theorem deBruijnColoringQuery_central
    {s k : ℕ} (S q : Polynomial (ZMod 2)) (ζ : AdjoinRoot q)
    [Fact (Irreducible q)]
    (A : Polynomial (AdjoinRoot q)) (x : AdjoinRoot q) :
    deBruijnColoringQuery (s := s) (k := k) S q ζ A x centralQuery = A.eval x := by
  change A.eval
      ((deBruijnColoringAffineFamily (s := s) (k := k) S q ζ 0).eval x) = _
  rw [deBruijnColoringAffineFamily_zero]
  simp [AffineMap.eval]

theorem deBruijnColoringQuery_reflected
    {s k : ℕ} (S q : Polynomial (ZMod 2)) (ζ : AdjoinRoot q)
    [Fact (Irreducible q)]
    (A : Polynomial (AdjoinRoot q)) (x : AdjoinRoot q) :
    deBruijnColoringQuery (s := s) (k := k) S q ζ A x reflectedQuery =
      A.eval (ζ - x) := by
  change A.eval
      ((deBruijnColoringAffineFamily (s := s) (k := k) S q ζ 1).eval x) = _
  rw [deBruijnColoringAffineFamily_one]
  simp only [AffineMap.eval]
  congr 1
  ring

theorem deBruijnColoringQuery_affine
    {s k : ℕ} (S q : Polynomial (ZMod 2)) (ζ : AdjoinRoot q)
    [Fact (Irreducible q)]
    (A : Polynomial (AdjoinRoot q)) (x : AdjoinRoot q) (j : Fin 8) :
    deBruijnColoringQuery (s := s) (k := k) S q ζ A x (affineQueryIndex j) =
      A.eval ((deBruijnAffineMaps (s := s) (k := k) S q j).eval x) := by
  have hidx : affineQueryIndex j =
      Fin.succ (Fin.succ (Fin.succ j)) := by
    apply Fin.ext
    simp [affineQueryIndex]
    omega
  rw [hidx]
  simp [deBruijnColoringQuery, deBruijnColoringAffineFamily]

/-- The colors that the assignment `A` gives to `v` and to its two neighbors, read at their field
embeddings. -/
def deBruijnColoringAssignmentArgs
    {s k : ℕ} (S q : Polynomial (ZMod 2))
    [NeZero k] [NeZero (2 ^ s - 1)]
    (A : Polynomial (AdjoinRoot q)) (v : DeBruijnColoringVertex s k) :
    Fin 3 → AdjoinRoot q :=
  Fin.cases (A.eval (deBruijnColoringEmbedding S q v)) (fun i =>
    Fin.cases
      (A.eval (deBruijnColoringEmbedding S q
        (wrappedDeBruijnNeighbor false v)))
      (fun _ => A.eval (deBruijnColoringEmbedding S q
        (wrappedDeBruijnNeighbor true v))) i)

theorem deBruijnColoring_localAssignmentArgs_eq
    {s k : ℕ} {S q : Polynomial (ZMod 2)}
    [NeZero k] [NeZero (2 ^ s - 1)] [Fact (Irreducible q)]
    (hprimitive : PrimitivePolynomial s S) (hs : 1 < s)
    (A : Polynomial (AdjoinRoot q)) (v : DeBruijnColoringVertex s k) :
    localAssignmentArgs
        (fun v => deBruijnColoringEmbedding S q v)
        (deBruijnAffineMaps (s := s) (k := k) S q)
        (deBruijnColoringSelectorZero S)
        (deBruijnColoringSelectorOne S) A v =
      deBruijnColoringAssignmentArgs S q A v := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun _ => ?_) j
    · have hcov := deBruijnAffine_neighbor_covariance
        (s := s) (k := k) (S := S) (q := q)
        hprimitive.1 hprimitive.2.1 hs
        hprimitive.2.2.2.1 v false
      change A.eval
          ((deBruijnAffineMaps (s := s) (k := k) S q
            (deBruijnColoringSelectorZero S v)).eval
            (deBruijnColoringEmbedding S q v)) =
        A.eval (deBruijnColoringEmbedding S q
          (wrappedDeBruijnNeighbor false v))
      simpa [deBruijnColoringEmbedding, deBruijnColoringSelectorZero,
        deBruijnAffineNeighborMap] using congrArg A.eval hcov
    · have hcov := deBruijnAffine_neighbor_covariance
        (s := s) (k := k) (S := S) (q := q)
        hprimitive.1 hprimitive.2.1 hs
        hprimitive.2.2.2.1 v true
      change A.eval
          ((deBruijnAffineMaps (s := s) (k := k) S q
            (deBruijnColoringSelectorOne S v)).eval
            (deBruijnColoringEmbedding S q v)) =
        A.eval (deBruijnColoringEmbedding S q
          (wrappedDeBruijnNeighbor true v))
      simpa [deBruijnColoringEmbedding, deBruijnColoringSelectorOne,
        deBruijnAffineNeighborMap] using congrArg A.eval hcov

theorem deBruijnColoringConstraint_eval_at_vertex
    {s k : ℕ} {S q : Polynomial (ZMod 2)}
    [NeZero k] [NeZero (2 ^ s - 1)] [Fact (Irreducible q)]
    (hprimitive : PrimitivePolynomial s S) (hs : 1 < s)
    (hq : q.Monic) (hqdeg : s + k + 1 < q.natDegree)
    (allowed : DeBruijnColoringVertex s k →
      (Fin 3 → AdjoinRoot q) → Prop) (colorSet : Finset (AdjoinRoot q))
    (A : Polynomial (AdjoinRoot q)) (w : DeBruijnColoringVertex s k) :
    MvPolynomial.eval (deBruijnColoringQuery (s := s) (k := k) S q
        (deBruijnColoringTranslate (s := s) (k := k) q) A
        (deBruijnColoringEmbedding S q w))
      (deBruijnColoringConstraintOfAllowed S q
        (deBruijnColoringTranslate (s := s) (k := k) q) allowed colorSet) =
      MvPolynomial.eval
        (localAssignmentArgs
          (fun v => deBruijnColoringEmbedding S q v)
          (deBruijnAffineMaps (s := s) (k := k) S q)
          (deBruijnColoringSelectorZero S)
          (deBruijnColoringSelectorOne S) A w)
        (localConstraintPolynomial colorSet allowed w) := by
  unfold deBruijnColoringConstraintOfAllowed
  apply bundledColoringConstraint_eval_at_vertex
    (fun v => deBruijnColoringEmbedding S q v)
    (deBruijnColoringTranslate (s := s) (k := k) q)
    (deBruijnColoringSelectorZero S)
    (deBruijnColoringSelectorOne S)
    (deBruijnAffineMaps (s := s) (k := k) S q)
    (localConstraintPolynomial colorSet allowed) colorSet
    (by
      change Function.Injective (fun v : DeBruijnColoringVertex s k =>
        deBruijnFieldEmbedding (s := s) S q v.1 v.2.val)
      exact deBruijnFieldEmbedding_injective hprimitive hs hq
        (by omega))
    (by
      intro u v
      exact deBruijnColoring_translate_disjoint hprimitive hs hq hqdeg u v)
    w A
    (deBruijnColoringQuery (s := s) (k := k) S q
      (deBruijnColoringTranslate (s := s) (k := k) q) A
      (deBruijnColoringEmbedding S q w))
    (deBruijnColoringQuery_zero (s := s) (k := k) S q
      (deBruijnColoringTranslate (s := s) (k := k) q) A
      (deBruijnColoringEmbedding S q w))
    (deBruijnColoringQuery_central (s := s) (k := k) S q
      (deBruijnColoringTranslate (s := s) (k := k) q) A
      (deBruijnColoringEmbedding S q w))
    (fun j => deBruijnColoringQuery_affine (s := s) (k := k) S q
      (deBruijnColoringTranslate (s := s) (k := k) q) A
      (deBruijnColoringEmbedding S q w) j)

/-- If every local color of `A` lies in `colorSet`, the de Bruijn coloring constraint vanishes on
the whole carrier iff at every vertex `v` the local triple is allowed and `A` at the embedding
of `v` lies in `colorSet`. -/
theorem deBruijnColoringConstraintOfAllowed_vanishes_on_carrier_iff
    {s k : ℕ} {S q : Polynomial (ZMod 2)}
    [NeZero k] [NeZero (2 ^ s - 1)] [Fact (Irreducible q)]
    (hprimitive : PrimitivePolynomial s S) (hs : 1 < s)
    (hq : q.Monic) (hqdeg : s + k + 1 < q.natDegree)
    (allowed : DeBruijnColoringVertex s k →
      (Fin 3 → AdjoinRoot q) → Prop) (colorSet : Finset (AdjoinRoot q))
    (A : Polynomial (AdjoinRoot q))
    (hColor : ∀ v : DeBruijnColoringVertex s k, ∀ i : Fin 3,
      deBruijnColoringAssignmentArgs S q A v i ∈ colorSet) :
    (∀ x : AdjoinRoot q,
      x ∈ coloringCarrier
        (fun v : DeBruijnColoringVertex s k => deBruijnColoringEmbedding S q v)
        (deBruijnColoringTranslate (s := s) (k := k) q) →
        MvPolynomial.eval
            (deBruijnColoringQuery (s := s) (k := k) S q
              (deBruijnColoringTranslate (s := s) (k := k) q) A x)
            (deBruijnColoringConstraintOfAllowed S q
              (deBruijnColoringTranslate (s := s) (k := k) q) allowed colorSet) = 0) ↔
      (∀ v : DeBruijnColoringVertex s k,
        allowed v (deBruijnColoringAssignmentArgs S q A v) ∧
          A.eval (deBruijnColoringEmbedding S q v) ∈ colorSet) := by
  unfold deBruijnColoringConstraintOfAllowed
  have hEmbed : Function.Injective
      (fun v : DeBruijnColoringVertex s k =>
        deBruijnColoringEmbedding S q v) := by
    change Function.Injective (fun v : DeBruijnColoringVertex s k =>
      deBruijnFieldEmbedding (s := s) S q v.1 v.2.val)
    exact deBruijnFieldEmbedding_injective hprimitive hs hq (by omega)
  have hDisjoint : ∀ u v : DeBruijnColoringVertex s k,
      deBruijnColoringEmbedding S q u ≠
        deBruijnColoringTranslate (s := s) (k := k) q +
          deBruijnColoringEmbedding S q v := by
    intro u v
    exact deBruijnColoring_translate_disjoint hprimitive hs hq hqdeg u v
  have hlocalColor : ∀ v : DeBruijnColoringVertex s k, ∀ i : Fin 3,
      localAssignmentArgs
          (fun v => deBruijnColoringEmbedding S q v)
          (deBruijnAffineMaps (s := s) (k := k) S q)
          (deBruijnColoringSelectorZero S)
          (deBruijnColoringSelectorOne S) A v i ∈ colorSet := by
    intro v i
    rw [deBruijnColoring_localAssignmentArgs_eq hprimitive hs A v]
    exact hColor v i
  let : CharP (AdjoinRoot q) 2 :=
    charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := q)) 2
  have hgeneric := bundledColoringConstraintOfAllowed_vanishes_on_carrier_iff
    (fun v => deBruijnColoringEmbedding S q v)
    (deBruijnColoringTranslate (s := s) (k := k) q)
    (deBruijnColoringSelectorZero S)
    (deBruijnColoringSelectorOne S)
    (deBruijnAffineMaps (s := s) (k := k) S q) allowed colorSet
    hEmbed hDisjoint A
    (deBruijnColoringQuery (s := s) (k := k) S q
      (deBruijnColoringTranslate (s := s) (k := k) q) A)
    (fun x => deBruijnColoringQuery_zero (s := s) (k := k) S q
      (deBruijnColoringTranslate (s := s) (k := k) q) A x)
    (fun x => deBruijnColoringQuery_central (s := s) (k := k) S q
      (deBruijnColoringTranslate (s := s) (k := k) q) A x)
    (fun x => deBruijnColoringQuery_reflected (s := s) (k := k) S q
      (deBruijnColoringTranslate (s := s) (k := k) q) A x)
    (fun x j => deBruijnColoringQuery_affine (s := s) (k := k) S q
      (deBruijnColoringTranslate (s := s) (k := k) q) A x j)
    hlocalColor
  constructor
  · intro h v
    have hv := (hgeneric.mp h) v
    refine ⟨?_, hv.2⟩
    rw [← deBruijnColoring_localAssignmentArgs_eq hprimitive hs A v]
    exact hv.1
  · intro h
    apply hgeneric.mpr
    intro v
    have hv := h v
    refine ⟨?_, hv.2⟩
    rw [deBruijnColoring_localAssignmentArgs_eq hprimitive hs A v]
    exact hv.1

/-! ## Completeness from a coloring of the wrapped de Bruijn graph -/

/-- Completeness for the de Bruijn coloring constraint: a legal coloring of the wrapped de Bruijn
graph (every local triple allowed and in `colorSet`) yields an assignment polynomial of degree at
most `|carrier| - 1` on which the constraint vanishes at every carrier point. -/
theorem exists_deBruijnColoringPolynomial
    {s k : ℕ} {S q : Polynomial (ZMod 2)}
    [NeZero k] [NeZero (2 ^ s - 1)] [Fact (Irreducible q)]
    (hprimitive : PrimitivePolynomial s S) (hs : 1 < s)
    (hq : q.Monic) (hqdeg : s + k + 1 < q.natDegree)
    (allowed : DeBruijnColoringVertex s k →
      (Fin 3 → AdjoinRoot q) → Prop) (colorSet : Finset (AdjoinRoot q))
    (color : DeBruijnColoringVertex s k → AdjoinRoot q)
    (hAllowed : ∀ v,
      allowed v (vertexColoringArgs color
        (wrappedDeBruijnNeighbor false) (wrappedDeBruijnNeighbor true) v))
    (hColor : ∀ v, ∀ i : Fin 3,
      vertexColoringArgs color
        (wrappedDeBruijnNeighbor false) (wrappedDeBruijnNeighbor true) v i ∈
        colorSet) :
    ∃ A : Polynomial (AdjoinRoot q),
      A.natDegree ≤ (coloringCarrier
        (fun v : DeBruijnColoringVertex s k => deBruijnColoringEmbedding S q v)
        (deBruijnColoringTranslate (s := s) (k := k) q)).card - 1 ∧
      (∀ x : AdjoinRoot q,
        x ∈ coloringCarrier
          (fun v : DeBruijnColoringVertex s k =>
            deBruijnColoringEmbedding S q v)
          (deBruijnColoringTranslate (s := s) (k := k) q) →
        MvPolynomial.eval
            (vertexColoringQuery
              (deBruijnColoringTranslate (s := s) (k := k) q)
              (deBruijnAffineMaps (s := s) (k := k) S q) A x)
            (deBruijnColoringConstraintOfAllowed S q
              (deBruijnColoringTranslate (s := s) (k := k) q)
              allowed colorSet) = 0) := by
  let : CharP (AdjoinRoot q) 2 :=
    charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := q)) 2
  have hEmbed : Function.Injective
      (fun v : DeBruijnColoringVertex s k =>
        deBruijnColoringEmbedding S q v) := by
    change Function.Injective (fun v : DeBruijnColoringVertex s k =>
      deBruijnFieldEmbedding (s := s) S q v.1 v.2.val)
    exact deBruijnFieldEmbedding_injective hprimitive hs hq (by omega)
  have hDisjoint : ∀ u v : DeBruijnColoringVertex s k,
      deBruijnColoringEmbedding S q u ≠
        deBruijnColoringTranslate (s := s) (k := k) q +
          deBruijnColoringEmbedding S q v := by
    intro u v
    exact deBruijnColoring_translate_disjoint hprimitive hs hq hqdeg u v
  have hAffineZero : ∀ v : DeBruijnColoringVertex s k,
      (deBruijnAffineMaps (s := s) (k := k) S q
        (deBruijnColoringSelectorZero S v)).eval
          (deBruijnColoringEmbedding S q v) =
        deBruijnColoringEmbedding S q (wrappedDeBruijnNeighbor false v) := by
    intro v
    have hcov := deBruijnAffine_neighbor_covariance
      (s := s) (k := k) (S := S) (q := q)
      hprimitive.1 hprimitive.2.1 hs
      hprimitive.2.2.2.1 v false
    simpa [deBruijnColoringEmbedding, deBruijnColoringSelectorZero,
      deBruijnAffineNeighborMap] using hcov
  have hAffineOne : ∀ v : DeBruijnColoringVertex s k,
      (deBruijnAffineMaps (s := s) (k := k) S q
        (deBruijnColoringSelectorOne S v)).eval
          (deBruijnColoringEmbedding S q v) =
        deBruijnColoringEmbedding S q (wrappedDeBruijnNeighbor true v) := by
    intro v
    have hcov := deBruijnAffine_neighbor_covariance
      (s := s) (k := k) (S := S) (q := q)
      hprimitive.1 hprimitive.2.1 hs
      hprimitive.2.2.2.1 v true
    simpa [deBruijnColoringEmbedding, deBruijnColoringSelectorOne,
      deBruijnAffineNeighborMap] using hcov
  obtain ⟨A, hdegree, hvanish⟩ := exists_vertexColoringPolynomial
    (embed := fun v : DeBruijnColoringVertex s k =>
      deBruijnColoringEmbedding S q v)
    (ζ := deBruijnColoringTranslate (s := s) (k := k) q)
    (selectorZero := deBruijnColoringSelectorZero S)
    (selectorOne := deBruijnColoringSelectorOne S)
    (affine := deBruijnAffineMaps (s := s) (k := k) S q)
    (neighborZero := wrappedDeBruijnNeighbor false)
    (neighborOne := wrappedDeBruijnNeighbor true)
    allowed colorSet color hEmbed hDisjoint hAffineZero hAffineOne
    hAllowed hColor
  refine ⟨A, hdegree, ?_⟩
  simpa [deBruijnColoringConstraintOfAllowed] using hvanish

end
end
end PCP.BenSassonSudan
