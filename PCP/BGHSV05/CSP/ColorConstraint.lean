import PCP.BGHSV05.ConstraintCircuit.PolynomialCompiler
import PCP.BenSassonSudan.Coloring.Arithmetization

namespace PCP.BGHSV05
section

noncomputable section

open PCP.BenSassonSudan
open scoped BigOperators

/-! # The univariate §6.1 coloring polynomial

The sixteen graph maps used by the wrapped de Bruijn embedding do not include the reflected map
needed to test the color alphabet on a disjoint translate.  This file therefore uses eighteen
neighborhood maps: the identity, the sixteen graph maps, and the reflection `x ↦ ζ - x` (equal
to `x ↦ ζ + x` in characteristic two).  The resulting polynomial `bundledConstraint` has nineteen
input wires: wire `0` carries the point `x`, wire `1` the value `A(x)`, wires `2`–`17` the values
of `A` at the sixteen graph neighbors, and wire `18` the value `A(ζ - x)`. Its degree in the first
coordinate comes from the interpolation over `H` (`bundledConstraint_degreeOf_zero_le`), and its
degree in each other coordinate is bounded by the size of the color alphabet
(`bundledConstraintOfAllowed_degreeOf_succ_le`). When the local assignment values are colors, it
vanishes on `H` exactly when every vertex satisfies its local coloring rule and receives a color
from the alphabet
(`bundledConstraintOfAllowed_vanishes_on_H_iff`).
-/

namespace UniColorConstraint

variable {F : Type*} [Field F] [DecidableEq F]

/-- The input wire carrying the value `A(x)` at the queried point. -/
def centralQuery : Fin 19 := ⟨1, by decide⟩

/-- The input wire carrying the reflected value `A(ζ - x)`. -/
def reflectedQuery : Fin 19 := ⟨18, by decide⟩

/-- The input wire carrying `A` at the `j`-th of the sixteen graph neighbors. -/
def graphQueryIndex (j : Fin 16) : Fin 19 := ⟨j.val + 2, by omega⟩

/-- The three wires read by the local rule at vertex `v`: the central value and the values at the
two graph neighbors selected by `selectorZero v` and `selectorOne v`. -/
def localQueryMap {V : Type*} (selectorZero selectorOne : V → Fin 16) (v : V) :
    Fin 3 → Fin 19 :=
  Fin.cases centralQuery (fun i =>
    Fin.cases (graphQueryIndex (selectorZero v))
      (fun _ => graphQueryIndex (selectorOne v)) i)

/-- The three field values the local rule at vertex `v` sees: `A` at the embedded vertex and at
its two selected affine neighbors. -/
def localAssignmentArgs {V : Type*}
    (embed : V → F) (affine : Fin 16 → AffineMap F)
    (selectorZero selectorOne : V → Fin 16) (A : Polynomial F) (v : V) :
    Fin 3 → F :=
  Fin.cases (A.eval (embed v)) (fun i =>
    Fin.cases
      (A.eval ((affine (selectorZero v)).eval (embed v)))
      (fun _ => A.eval ((affine (selectorOne v)).eval (embed v))) i)

theorem localQueryMap_zero {V : Type*}
    (selectorZero selectorOne : V → Fin 16) (v : V) :
    localQueryMap selectorZero selectorOne v 0 = centralQuery := by
  rfl

theorem localQueryMap_one {V : Type*}
    (selectorZero selectorOne : V → Fin 16) (v : V) :
    localQueryMap selectorZero selectorOne v 1 = graphQueryIndex (selectorZero v) := by
  rfl

theorem localQueryMap_two {V : Type*}
    (selectorZero selectorOne : V → Fin 16) (v : V) :
    localQueryMap selectorZero selectorOne v 2 = graphQueryIndex (selectorOne v) := by
  rfl

omit [DecidableEq F] in
theorem localAssignmentArgs_zero {V : Type*}
    (embed : V → F) (affine : Fin 16 → AffineMap F)
    (selectorZero selectorOne : V → Fin 16) (A : Polynomial F) (v : V) :
    localAssignmentArgs embed affine selectorZero selectorOne A v 0 =
      A.eval (embed v) := by
  rfl

omit [DecidableEq F] in
theorem localAssignmentArgs_one {V : Type*}
    (embed : V → F) (affine : Fin 16 → AffineMap F)
    (selectorZero selectorOne : V → Fin 16) (A : Polynomial F) (v : V) :
    localAssignmentArgs embed affine selectorZero selectorOne A v 1 =
      A.eval ((affine (selectorZero v)).eval (embed v)) := by
  rfl

omit [DecidableEq F] in
theorem localAssignmentArgs_two {V : Type*}
    (embed : V → F) (affine : Fin 16 → AffineMap F)
    (selectorZero selectorOne : V → Fin 16) (A : Polynomial F) (v : V) :
    localAssignmentArgs embed affine selectorZero selectorOne A v 2 =
      A.eval ((affine (selectorOne v)).eval (embed v)) := by
  rfl

omit [DecidableEq F] in
theorem eval_rename_local {V : Type*}
    (selectorZero selectorOne : V → Fin 16) (v : V)
    (Q : MvPolynomial (Fin 3) F) (z : Fin 19 → F) :
    MvPolynomial.eval z
        (MvPolynomial.rename (localQueryMap selectorZero selectorOne v) Q) =
      MvPolynomial.eval
        (fun i => z (localQueryMap selectorZero selectorOne v i)) Q := by
  rw [MvPolynomial.eval_rename]
  rfl

theorem localQueryMap_ne_zero {V : Type*}
    (selectorZero selectorOne : V → Fin 16) (v : V) (i : Fin 3) :
    localQueryMap selectorZero selectorOne v i ≠ 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change centralQuery ≠ 0
    decide
  · refine Fin.cases ?_ (fun j => ?_) j
    · change graphQueryIndex (selectorZero v) ≠ 0
      intro h
      have hv := congrArg Fin.val h
      simp [graphQueryIndex] at hv
    · change graphQueryIndex (selectorOne v) ≠ 0
      intro h
      have hv := congrArg Fin.val h
      simp [graphQueryIndex] at hv

set_option maxHeartbeats 10000 in
theorem localQueryMap_injective {V : Type*}
    (selectorZero selectorOne : V → Fin 16) (v : V)
    (hselector : selectorZero v ≠ selectorOne v) :
    Function.Injective (localQueryMap selectorZero selectorOne v) := by
  have hcentral_graph (j : Fin 16) : centralQuery ≠ graphQueryIndex j := by
    intro h
    have hv := congrArg Fin.val h
    simp [centralQuery, graphQueryIndex] at hv
  have hgraph : Function.Injective graphQueryIndex := by
    intro a b hab
    apply Fin.ext
    have hv := congrArg Fin.val hab
    simp [graphQueryIndex] at hv
    omega
  intro i j hij
  obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i
  · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
    · rfl
    · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
      · exfalso
        apply hcentral_graph (selectorZero v)
        change centralQuery = graphQueryIndex (selectorZero v) at hij
        exact hij
      · have hj : j = 0 := Fin.eq_zero j
        subst j
        exfalso
        apply hcentral_graph (selectorOne v)
        change centralQuery = graphQueryIndex (selectorOne v) at hij
        exact hij
  · obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i
    · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
      · exfalso
        apply (hcentral_graph (selectorZero v)).symm
        change graphQueryIndex (selectorZero v) = centralQuery at hij
        exact hij
      · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
        · rfl
        · exfalso
          apply hselector
          have hj : j = 0 := Fin.eq_zero j
          subst j
          apply hgraph
          change graphQueryIndex (selectorZero v) =
            graphQueryIndex (selectorOne v) at hij
          exact hij
    · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
      · exfalso
        apply (hcentral_graph (selectorOne v)).symm
        have hi : i = 0 := Fin.eq_zero i
        subst i
        change graphQueryIndex (selectorOne v) = centralQuery at hij
        exact hij
      · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
        · exfalso
          apply hselector.symm
          have hi : i = 0 := Fin.eq_zero i
          subst i
          change graphQueryIndex (selectorOne v) =
            graphQueryIndex (selectorZero v) at hij
          exact hgraph hij
        · have hi : i = 0 := Fin.eq_zero i
          have hj : j = 0 := Fin.eq_zero j
          subst i
          subst j
          rfl

/-- The 19-variable constraint polynomial: the sum over vertices `v` of the Lagrange basis
polynomial `nodalPolynomial` of `embed v` on `H` (in the first variable) times the local rule of
`v` renamed to its wires, plus the sum over `v` of the nodal polynomial of `ζ + embed v` times the
vanishing polynomial of the color alphabet on the reflected wire. -/
def bundledConstraint {V : Type*} [Fintype V] [DecidableEq V]
    (Hset : Finset F) (embed : V → F) (ζ : F)
    (selectorZero selectorOne : V → Fin 16)
    (localRule : V → MvPolynomial (Fin 3) F) (colorSet : Finset F) :
    MvPolynomial (Fin 19) F :=
  (∑ v : V,
      liftPolynomial 0 (nodalPolynomial Hset (embed v)) *
        MvPolynomial.rename (localQueryMap selectorZero selectorOne v) (localRule v)) +
    (∑ v : V,
      liftPolynomial 0 (nodalPolynomial Hset (ζ + embed v)) *
        liftPolynomial reflectedQuery (vanishingPolynomial colorSet))

theorem bundledConstraint_degreeOf_zero_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (Hset : Finset F) (embed : V → F) (ζ : F)
    (selectorZero selectorOne : V → Fin 16)
    (localRule : V → MvPolynomial (Fin 3) F) (colorSet : Finset F)
    (hEmbedMem : ∀ v, embed v ∈ Hset)
    (hTranslateMem : ∀ v, ζ + embed v ∈ Hset) :
    MvPolynomial.degreeOf (0 : Fin 19)
        (bundledConstraint Hset embed ζ selectorZero selectorOne localRule colorSet) ≤
      Hset.card - 1 := by
  rw [bundledConstraint]
  have hlocal :
      MvPolynomial.degreeOf (0 : Fin 19)
          (∑ v : V,
            liftPolynomial 0 (nodalPolynomial Hset (embed v)) *
              MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
                (localRule v)) ≤ Hset.card - 1 := by
    apply (MvPolynomial.degreeOf_sum_le (0 : Fin 19) Finset.univ (fun v =>
      liftPolynomial 0 (nodalPolynomial Hset (embed v)) *
        MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
          (localRule v))).trans
    apply Finset.sup_le
    intro v hv
    have hmul := MvPolynomial.degreeOf_mul_le (0 : Fin 19)
      (liftPolynomial 0 (nodalPolynomial Hset (embed v)))
      (MvPolynomial.rename (localQueryMap selectorZero selectorOne v) (localRule v))
    have hleft := liftPolynomial_degreeOf_le (0 : Fin 19) (0 : Fin 19)
      (nodalPolynomial Hset (embed v))
    have hright := degreeOf_rename_le_zero_of_ne
      (localQueryMap selectorZero selectorOne v) (localRule v)
      (localQueryMap_ne_zero selectorZero selectorOne v)
    calc
      MvPolynomial.degreeOf (0 : Fin 19)
          (liftPolynomial 0 (nodalPolynomial Hset (embed v)) *
            MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
              (localRule v)) ≤
          MvPolynomial.degreeOf (0 : Fin 19)
              (liftPolynomial 0 (nodalPolynomial Hset (embed v))) +
            MvPolynomial.degreeOf (0 : Fin 19)
              (MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
                (localRule v)) := hmul
      _ ≤ (nodalPolynomial Hset (embed v)).natDegree + 0 :=
        Nat.add_le_add (by simpa using hleft) hright
      _ ≤ Hset.card - 1 := by
        exact nodalPolynomial_natDegree_le_of_mem Hset (hEmbedMem v)
  have hcolor :
      MvPolynomial.degreeOf (0 : Fin 19)
          (∑ v : V,
            liftPolynomial 0 (nodalPolynomial Hset (ζ + embed v)) *
              liftPolynomial reflectedQuery (vanishingPolynomial colorSet)) ≤
        Hset.card - 1 := by
    apply (MvPolynomial.degreeOf_sum_le (0 : Fin 19) Finset.univ (fun v =>
      liftPolynomial 0 (nodalPolynomial Hset (ζ + embed v)) *
        liftPolynomial reflectedQuery (vanishingPolynomial colorSet))).trans
    apply Finset.sup_le
    intro v hv
    have hmul := MvPolynomial.degreeOf_mul_le (0 : Fin 19)
      (liftPolynomial 0 (nodalPolynomial Hset (ζ + embed v)))
      (liftPolynomial reflectedQuery (vanishingPolynomial colorSet))
    have hleft := liftPolynomial_degreeOf_le (0 : Fin 19) (0 : Fin 19)
      (nodalPolynomial Hset (ζ + embed v))
    have hright := liftPolynomial_degreeOf_le (0 : Fin 19) reflectedQuery
      (vanishingPolynomial colorSet)
    have hne : (0 : Fin 19) ≠ reflectedQuery := by decide
    calc
      MvPolynomial.degreeOf (0 : Fin 19)
          (liftPolynomial 0 (nodalPolynomial Hset (ζ + embed v)) *
            liftPolynomial reflectedQuery (vanishingPolynomial colorSet)) ≤
          MvPolynomial.degreeOf (0 : Fin 19)
              (liftPolynomial 0 (nodalPolynomial Hset (ζ + embed v))) +
            MvPolynomial.degreeOf (0 : Fin 19)
              (liftPolynomial reflectedQuery (vanishingPolynomial colorSet)) := hmul
      _ ≤ (nodalPolynomial Hset (ζ + embed v)).natDegree + 0 :=
        Nat.add_le_add (by simpa using hleft) (by simpa [hne] using hright)
      _ ≤ Hset.card - 1 := by
        exact nodalPolynomial_natDegree_le_of_mem Hset (hTranslateMem v)
  exact (MvPolynomial.degreeOf_add_le (0 : Fin 19) _ _).trans
    (max_le hlocal hcolor)

/-- At the point `embed w`, with wires carrying `A` and its neighbors, `bundledConstraint`
evaluates to the local rule of `w` at its three assignment values. -/
theorem bundledConstraint_eval_at_vertex
    {V : Type*} [Fintype V] [DecidableEq V]
    (Hset : Finset F) (embed : V → F) (ζ : F)
    (selectorZero selectorOne : V → Fin 16)
    (affine : Fin 16 → AffineMap F)
    (localRule : V → MvPolynomial (Fin 3) F) (colorSet : Finset F)
    (hEmbed : Function.Injective embed)
    (hEmbedMem : ∀ v, embed v ∈ Hset)
    (hTranslateMem : ∀ v, ζ + embed v ∈ Hset)
    (hDisjoint : ∀ u v : V, embed u ≠ ζ + embed v)
    (w : V) (A : Polynomial F)
    (z : Fin 19 → F) (hz0 : z 0 = embed w)
    (hzcentral : z centralQuery = A.eval (embed w))
    (hzaff : ∀ j : Fin 16,
      z (graphQueryIndex j) = A.eval ((affine j).eval (embed w))) :
    MvPolynomial.eval z
        (bundledConstraint Hset embed ζ selectorZero selectorOne localRule colorSet) =
      MvPolynomial.eval
        (localAssignmentArgs embed affine selectorZero selectorOne A w)
        (localRule w) := by
  classical
  rw [bundledConstraint, MvPolynomial.eval_add,
    MvPolynomial.eval_sum, MvPolynomial.eval_sum]
  have hlocal_term (u : V) :
      MvPolynomial.eval z
          (liftPolynomial 0 (nodalPolynomial Hset (embed u)) *
            MvPolynomial.rename (localQueryMap selectorZero selectorOne u)
              (localRule u)) =
        if u = w then
          MvPolynomial.eval
            (localAssignmentArgs embed affine selectorZero selectorOne A w)
            (localRule w)
        else 0 := by
    by_cases huw : u = w
    · subst u
      have hargs :
          (fun i : Fin 3 => z (localQueryMap selectorZero selectorOne w i)) =
            localAssignmentArgs embed affine selectorZero selectorOne A w := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [localQueryMap_zero, hzcentral, localAssignmentArgs_zero]
        · refine Fin.cases ?_ (fun j => ?_) j
          · change z (graphQueryIndex (selectorZero w)) =
              A.eval ((affine (selectorZero w)).eval (embed w))
            exact hzaff (selectorZero w)
          · change z (graphQueryIndex (selectorOne w)) =
              A.eval ((affine (selectorOne w)).eval (embed w))
            exact hzaff (selectorOne w)
      rw [MvPolynomial.eval_mul, liftPolynomial_eval, hz0,
        nodalPolynomial_eval_of_mem Hset (hEmbedMem w) (hEmbedMem w)]
      simp
      rw [eval_rename_local, hargs]
    · have hne : embed u ≠ embed w := by
        intro heq
        apply huw
        exact hEmbed heq
      rw [MvPolynomial.eval_mul, liftPolynomial_eval, hz0,
        nodalPolynomial_eval_of_mem Hset (hEmbedMem u) (hEmbedMem w)]
      simp [hne, huw]
  have hlocal_sum :
      (∑ u : V, MvPolynomial.eval z
          (liftPolynomial 0 (nodalPolynomial Hset (embed u)) *
            MvPolynomial.rename (localQueryMap selectorZero selectorOne u)
              (localRule u))) =
        MvPolynomial.eval
          (localAssignmentArgs embed affine selectorZero selectorOne A w)
            (localRule w) := by
    rw [Finset.sum_eq_single w]
    · rw [hlocal_term w]
      simp
    · intro u hu huw
      rw [hlocal_term u]
      simp [huw]
    · simp
  have hcolor_term (u : V) :
      MvPolynomial.eval z
          (liftPolynomial 0 (nodalPolynomial Hset (ζ + embed u)) *
            liftPolynomial reflectedQuery (vanishingPolynomial colorSet)) = 0 := by
    have hne : ζ + embed u ≠ embed w := by
      intro heq
      exact hDisjoint w u heq.symm
    rw [MvPolynomial.eval_mul, liftPolynomial_eval, hz0,
      nodalPolynomial_eval_of_mem Hset (hTranslateMem u) (hEmbedMem w)]
    simp [hne]
  have hcolor_sum :
      (∑ u : V, MvPolynomial.eval z
          (liftPolynomial 0 (nodalPolynomial Hset (ζ + embed u)) *
            liftPolynomial reflectedQuery (vanishingPolynomial colorSet))) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    exact hcolor_term u
  rw [hlocal_sum, hcolor_sum, add_zero]

/-- At the translate `ζ + embed w`, `bundledConstraint` evaluates to the vanishing polynomial of
the color alphabet at the reflected wire. -/
theorem bundledConstraint_eval_at_translate
    {V : Type*} [Fintype V] [DecidableEq V]
    (Hset : Finset F) (embed : V → F) (ζ : F)
    (selectorZero selectorOne : V → Fin 16)
    (localRule : V → MvPolynomial (Fin 3) F) (colorSet : Finset F)
    (hEmbed : Function.Injective embed)
    (hEmbedMem : ∀ v, embed v ∈ Hset)
    (hTranslateMem : ∀ v, ζ + embed v ∈ Hset)
    (hDisjoint : ∀ u v : V, embed u ≠ ζ + embed v)
    (w : V) (z : Fin 19 → F) (hz0 : z 0 = ζ + embed w) :
    MvPolynomial.eval z
        (bundledConstraint Hset embed ζ selectorZero selectorOne localRule colorSet) =
      (vanishingPolynomial colorSet).eval (z reflectedQuery) := by
  classical
  rw [bundledConstraint, MvPolynomial.eval_add,
    MvPolynomial.eval_sum, MvPolynomial.eval_sum]
  have hlocal_term (u : V) :
      MvPolynomial.eval z
          (liftPolynomial 0 (nodalPolynomial Hset (embed u)) *
            MvPolynomial.rename (localQueryMap selectorZero selectorOne u)
              (localRule u)) = 0 := by
    have hne : embed u ≠ ζ + embed w := hDisjoint u w
    rw [MvPolynomial.eval_mul, liftPolynomial_eval, hz0,
      nodalPolynomial_eval_of_mem Hset (hEmbedMem u) (hTranslateMem w)]
    simp [hne]
  have hlocal_sum :
      (∑ u : V, MvPolynomial.eval z
          (liftPolynomial 0 (nodalPolynomial Hset (embed u)) *
            MvPolynomial.rename (localQueryMap selectorZero selectorOne u)
              (localRule u))) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    exact hlocal_term u
  have hcolor_term (u : V) :
      MvPolynomial.eval z
          (liftPolynomial 0 (nodalPolynomial Hset (ζ + embed u)) *
            liftPolynomial reflectedQuery (vanishingPolynomial colorSet)) =
        if u = w then (vanishingPolynomial colorSet).eval (z reflectedQuery)
        else 0 := by
    by_cases huw : u = w
    · subst u
      rw [MvPolynomial.eval_mul, liftPolynomial_eval, hz0,
        nodalPolynomial_eval_of_mem Hset (hTranslateMem w) (hTranslateMem w)]
      simp only [ite_true, one_mul]
      rw [liftPolynomial_eval]
    · have hne : ζ + embed u ≠ ζ + embed w := by
        intro heq
        apply huw
        apply hEmbed
        exact add_left_cancel heq
      rw [MvPolynomial.eval_mul, liftPolynomial_eval, hz0,
        nodalPolynomial_eval_of_mem Hset (hTranslateMem u) (hTranslateMem w)]
      simp [hne, huw]
  have hcolor_sum :
      (∑ u : V, MvPolynomial.eval z
          (liftPolynomial 0 (nodalPolynomial Hset (ζ + embed u)) *
            liftPolynomial reflectedQuery (vanishingPolynomial colorSet))) =
        (vanishingPolynomial colorSet).eval (z reflectedQuery) := by
    rw [Finset.sum_eq_single w]
    · rw [hcolor_term w]
      simp
    · intro u hu huw
      rw [hcolor_term u]
      simp [huw]
    · simp
  rw [hlocal_sum, hcolor_sum, zero_add]

/-- `bundledConstraint` with each local rule replaced by the polynomial
`localConstraintPolynomial colorSet allowed` encoding the predicate `allowed v`. -/
def bundledConstraintOfAllowed {V : Type*} [Fintype V] [DecidableEq V]
    (Hset : Finset F) (embed : V → F) (ζ : F)
    (selectorZero selectorOne : V → Fin 16)
    (allowed : V → (Fin 3 → F) → Prop) (colorSet : Finset F) :
    MvPolynomial (Fin 19) F :=
  bundledConstraint Hset embed ζ selectorZero selectorOne
    (localConstraintPolynomial colorSet allowed) colorSet

theorem bundledConstraintOfAllowed_degreeOf_succ_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (Hset : Finset F) (embed : V → F) (ζ : F)
    (selectorZero selectorOne : V → Fin 16)
    (hselector : ∀ v, selectorZero v ≠ selectorOne v)
    (allowed : V → (Fin 3 → F) → Prop) (colorSet : Finset F)
    (i : Fin 18) :
    MvPolynomial.degreeOf i.succ
        (bundledConstraintOfAllowed Hset embed ζ selectorZero selectorOne
          allowed colorSet) ≤ colorSet.card := by
  classical
  change MvPolynomial.degreeOf i.succ
      (bundledConstraint Hset embed ζ selectorZero selectorOne
        (localConstraintPolynomial colorSet allowed) colorSet) ≤ colorSet.card
  rw [bundledConstraint]
  have hlocalTerm (v : V) :
      MvPolynomial.degreeOf i.succ
          (liftPolynomial 0 (nodalPolynomial Hset (embed v)) *
            MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
              (localConstraintPolynomial colorSet allowed v)) ≤
        colorSet.card - 1 := by
    have hmul := MvPolynomial.degreeOf_mul_le i.succ
      (liftPolynomial 0 (nodalPolynomial Hset (embed v)))
      (MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
        (localConstraintPolynomial colorSet allowed v))
    have hleft := liftPolynomial_degreeOf_le i.succ (0 : Fin 19)
      (nodalPolynomial Hset (embed v))
    have hleft' : MvPolynomial.degreeOf i.succ
        (liftPolynomial 0 (nodalPolynomial Hset (embed v))) ≤ 0 := by
      simpa [Fin.succ_ne_zero] using hleft
    have hright : MvPolynomial.degreeOf i.succ
        (MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
          (localConstraintPolynomial colorSet allowed v)) ≤
        colorSet.card - 1 := by
      by_cases hq : ∃ j : Fin 3,
          localQueryMap selectorZero selectorOne v j = i.succ
      · obtain ⟨j, hj⟩ := hq
        rw [← hj]
        rw [MvPolynomial.degreeOf_rename_of_injective
          (localQueryMap_injective selectorZero selectorOne v (hselector v)) j]
        change MvPolynomial.degreeOf j
            (localInterpolant colorSet (fun a => if allowed v a then 0 else 1)) ≤
          colorSet.card - 1
        exact localInterpolant_degreeOf_le colorSet
          (fun a => if allowed v a then 0 else 1) j
      · have hzero : MvPolynomial.degreeOf i.succ
            (MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
              (localConstraintPolynomial colorSet allowed v)) ≤ 0 :=
          degreeOf_rename_le_zero_of_not_mem
            (localQueryMap selectorZero selectorOne v)
            (localConstraintPolynomial colorSet allowed v) i.succ
            (by
              intro j hj
              exact hq ⟨j, hj⟩)
        exact hzero.trans (Nat.zero_le _)
    calc
      MvPolynomial.degreeOf i.succ
          (liftPolynomial 0 (nodalPolynomial Hset (embed v)) *
            MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
              (localConstraintPolynomial colorSet allowed v)) ≤
          MvPolynomial.degreeOf i.succ
              (liftPolynomial 0 (nodalPolynomial Hset (embed v))) +
            MvPolynomial.degreeOf i.succ
              (MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
                (localConstraintPolynomial colorSet allowed v)) := hmul
      _ ≤ 0 + (colorSet.card - 1) := Nat.add_le_add hleft' hright
      _ ≤ colorSet.card - 1 := by simp
  have hlocal :
      MvPolynomial.degreeOf i.succ
          (∑ v : V,
            liftPolynomial 0 (nodalPolynomial Hset (embed v)) *
              MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
                (localConstraintPolynomial colorSet allowed v)) ≤
        colorSet.card := by
    apply (MvPolynomial.degreeOf_sum_le i.succ Finset.univ (fun v =>
      liftPolynomial 0 (nodalPolynomial Hset (embed v)) *
        MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
          (localConstraintPolynomial colorSet allowed v))).trans
    apply Finset.sup_le
    intro v hv
    exact (hlocalTerm v).trans (by omega)
  have hcolorTerm (v : V) :
      MvPolynomial.degreeOf i.succ
          (liftPolynomial 0 (nodalPolynomial Hset (ζ + embed v)) *
            liftPolynomial reflectedQuery (vanishingPolynomial colorSet)) ≤
        colorSet.card := by
    have hmul := MvPolynomial.degreeOf_mul_le i.succ
      (liftPolynomial 0 (nodalPolynomial Hset (ζ + embed v)))
      (liftPolynomial reflectedQuery (vanishingPolynomial colorSet))
    have hleft := liftPolynomial_degreeOf_le i.succ (0 : Fin 19)
      (nodalPolynomial Hset (ζ + embed v))
    have hleft' : MvPolynomial.degreeOf i.succ
        (liftPolynomial 0 (nodalPolynomial Hset (ζ + embed v))) ≤ 0 := by
      simpa [Fin.succ_ne_zero] using hleft
    have hright := liftPolynomial_degreeOf_le i.succ reflectedQuery
      (vanishingPolynomial colorSet)
    have hright' : MvPolynomial.degreeOf i.succ
        (liftPolynomial reflectedQuery (vanishingPolynomial colorSet)) ≤
        colorSet.card := by
      by_cases hq : i.succ = reflectedQuery
      · simpa [hq, vanishingPolynomial_natDegree] using hright
      · have hzero : MvPolynomial.degreeOf i.succ
            (liftPolynomial reflectedQuery (vanishingPolynomial colorSet)) ≤ 0 := by
          simpa [hq] using hright
        exact hzero.trans (Nat.zero_le _)
    calc
      MvPolynomial.degreeOf i.succ
          (liftPolynomial 0 (nodalPolynomial Hset (ζ + embed v)) *
            liftPolynomial reflectedQuery (vanishingPolynomial colorSet)) ≤
          MvPolynomial.degreeOf i.succ
              (liftPolynomial 0 (nodalPolynomial Hset (ζ + embed v))) +
            MvPolynomial.degreeOf i.succ
              (liftPolynomial reflectedQuery (vanishingPolynomial colorSet)) := hmul
      _ ≤ 0 + colorSet.card := Nat.add_le_add hleft' hright'
      _ ≤ colorSet.card := by omega
  have hcolor :
      MvPolynomial.degreeOf i.succ
          (∑ v : V,
            liftPolynomial 0 (nodalPolynomial Hset (ζ + embed v)) *
              liftPolynomial reflectedQuery (vanishingPolynomial colorSet)) ≤
        colorSet.card := by
    apply (MvPolynomial.degreeOf_sum_le i.succ Finset.univ (fun v =>
      liftPolynomial 0 (nodalPolynomial Hset (ζ + embed v)) *
        liftPolynomial reflectedQuery (vanishingPolynomial colorSet))).trans
    apply Finset.sup_le
    intro v hv
    exact hcolorTerm v
  exact (MvPolynomial.degreeOf_add_le i.succ _ _).trans
    (max_le hlocal hcolor)

/-- `bundledConstraint` vanishes at every point of `H`, with the queried wires filled from `A`,
iff every vertex's local rule vanishes on its assignment values and `A(embed v)` lies in the
color alphabet. -/
theorem bundledConstraint_vanishes_on_H_iff
    {V : Type*} [Fintype V] [DecidableEq V]
    (Hset : Finset F) (embed : V → F) (ζ : F)
    (selectorZero selectorOne : V → Fin 16)
    (affine : Fin 16 → AffineMap F)
    (localRule : V → MvPolynomial (Fin 3) F) (colorSet : Finset F)
    (hEmbed : Function.Injective embed)
    (hEmbedMem : ∀ v, embed v ∈ Hset)
    (hTranslateMem : ∀ v, ζ + embed v ∈ Hset)
    (hDisjoint : ∀ u v : V, embed u ≠ ζ + embed v)
    (hReflect : ∀ v : V, ζ - (ζ + embed v) = embed v)
    (A : Polynomial F) (query : F → Fin 19 → F)
    (hquery0 : ∀ x : F, query x 0 = x)
    (hqueryCentral : ∀ x : F, query x centralQuery = A.eval x)
    (hqueryReflect : ∀ x : F,
      query x reflectedQuery = A.eval (ζ - x))
    (hqueryGraph : ∀ x : F, ∀ j : Fin 16,
      query x (graphQueryIndex j) = A.eval ((affine j).eval x)) :
    (∀ x : F, x ∈ Hset →
      MvPolynomial.eval (query x)
        (bundledConstraint Hset embed ζ selectorZero selectorOne localRule colorSet) = 0) ↔
      (∀ v : V,
        MvPolynomial.eval
            (localAssignmentArgs embed affine selectorZero selectorOne A v)
            (localRule v) = 0 ∧
          (vanishingPolynomial colorSet).eval (A.eval (embed v)) = 0) := by
  constructor
  · intro h v
    have hvertex := h (embed v) (hEmbedMem v)
    have heval := bundledConstraint_eval_at_vertex
      Hset embed ζ selectorZero selectorOne affine localRule colorSet
      hEmbed hEmbedMem hTranslateMem hDisjoint v A (query (embed v))
      (hquery0 (embed v)) (hqueryCentral (embed v)) (hqueryGraph (embed v))
    rw [heval] at hvertex
    have htranslate := h (ζ + embed v) (hTranslateMem v)
    have hteval := bundledConstraint_eval_at_translate
      Hset embed ζ selectorZero selectorOne localRule colorSet
      hEmbed hEmbedMem hTranslateMem hDisjoint v (query (ζ + embed v))
      (hquery0 (ζ + embed v))
    rw [hteval, hqueryReflect, hReflect v] at htranslate
    exact ⟨hvertex, htranslate⟩
  · intro h x hx
    by_cases hvertex : ∃ v, embed v = x
    · rcases hvertex with ⟨v, rfl⟩
      rw [bundledConstraint_eval_at_vertex
        Hset embed ζ selectorZero selectorOne affine localRule colorSet
        hEmbed hEmbedMem hTranslateMem hDisjoint v A (query (embed v))
        (hquery0 (embed v)) (hqueryCentral (embed v))
        (hqueryGraph (embed v))]
      exact h v |>.1
    · by_cases htranslate : ∃ v, ζ + embed v = x
      · rcases htranslate with ⟨v, rfl⟩
        rw [bundledConstraint_eval_at_translate
          Hset embed ζ selectorZero selectorOne localRule colorSet
          hEmbed hEmbedMem hTranslateMem hDisjoint v
          (query (ζ + embed v)) (hquery0 (ζ + embed v))]
        rw [hqueryReflect, hReflect v]
        exact h v |>.2
      · rw [bundledConstraint, MvPolynomial.eval_add,
          MvPolynomial.eval_sum, MvPolynomial.eval_sum]
        have hlocal_term (u : V) :
            MvPolynomial.eval (query x)
                (liftPolynomial 0 (nodalPolynomial Hset (embed u)) *
                  MvPolynomial.rename (localQueryMap selectorZero selectorOne u)
                    (localRule u)) = 0 := by
          have hne : embed u ≠ x := by
            intro heq
            exact hvertex ⟨u, heq⟩
          rw [MvPolynomial.eval_mul, liftPolynomial_eval,
            hquery0 x, nodalPolynomial_eval_of_mem Hset
              (hEmbedMem u) hx]
          simp [hne]
        have hcolor_term (u : V) :
            MvPolynomial.eval (query x)
                (liftPolynomial 0 (nodalPolynomial Hset (ζ + embed u)) *
                  liftPolynomial reflectedQuery (vanishingPolynomial colorSet)) = 0 := by
          have hne : ζ + embed u ≠ x := by
            intro heq
            exact htranslate ⟨u, heq⟩
          rw [MvPolynomial.eval_mul, liftPolynomial_eval,
            hquery0 x, nodalPolynomial_eval_of_mem Hset
              (hTranslateMem u) hx]
          simp [hne]
        rw [Finset.sum_eq_zero (fun u hu => hlocal_term u),
          Finset.sum_eq_zero (fun u hu => hcolor_term u), zero_add]

/-- The coloring test of §6.1 in characteristic two: when all local assignment values are colors,
`bundledConstraintOfAllowed` vanishes on `H` iff every vertex `v` satisfies `allowed v` on its
assignment values and `A(embed v)` is a color. -/
theorem bundledConstraintOfAllowed_vanishes_on_H_iff
    {V : Type*} [Fintype V] [DecidableEq V] [CharP F 2]
    (Hset : Finset F) (embed : V → F) (ζ : F)
    (selectorZero selectorOne : V → Fin 16)
    (affine : Fin 16 → AffineMap F)
    (allowed : V → (Fin 3 → F) → Prop) (colorSet : Finset F)
    (hEmbed : Function.Injective embed)
    (hEmbedMem : ∀ v, embed v ∈ Hset)
    (hTranslateMem : ∀ v, ζ + embed v ∈ Hset)
    (hDisjoint : ∀ u v : V, embed u ≠ ζ + embed v)
    (A : Polynomial F) (query : F → Fin 19 → F)
    (hquery0 : ∀ x : F, query x 0 = x)
    (hqueryCentral : ∀ x : F, query x centralQuery = A.eval x)
    (hqueryReflect : ∀ x : F,
      query x reflectedQuery = A.eval (ζ - x))
    (hqueryGraph : ∀ x : F, ∀ j : Fin 16,
      query x (graphQueryIndex j) = A.eval ((affine j).eval x))
    (hColor : ∀ v : V, ∀ i : Fin 3,
      localAssignmentArgs embed affine selectorZero selectorOne A v i ∈ colorSet) :
    (∀ x : F, x ∈ Hset →
      MvPolynomial.eval (query x)
        (bundledConstraintOfAllowed Hset embed ζ selectorZero selectorOne
          allowed colorSet) = 0) ↔
      (∀ v : V,
        allowed v (localAssignmentArgs embed affine selectorZero selectorOne A v) ∧
          A.eval (embed v) ∈ colorSet) := by
  unfold bundledConstraintOfAllowed
  rw [bundledConstraint_vanishes_on_H_iff
    Hset embed ζ selectorZero selectorOne affine
    (localConstraintPolynomial colorSet allowed) colorSet
    hEmbed hEmbedMem hTranslateMem hDisjoint
    (fun v => charTwo_reflection ζ (embed v)) A query
    hquery0 hqueryCentral hqueryReflect hqueryGraph]
  constructor
  · intro h v
    have hlocal := (localConstraintPolynomial_eval_iff colorSet allowed v
      (localAssignmentArgs embed affine selectorZero selectorOne A v)
      (hColor v)).mp (h v).1
    have hcolor := (vanishingPolynomial_eval_eq_zero_iff_mem colorSet).mp (h v).2
    exact ⟨hlocal, hcolor⟩
  · intro h v
    have hlocal := (localConstraintPolynomial_eval_iff colorSet allowed v
      (localAssignmentArgs embed affine selectorZero selectorOne A v)
      (hColor v)).mpr (h v).1
    have hcolor := (vanishingPolynomial_eval_eq_zero_iff_mem colorSet).mpr (h v).2
    exact ⟨hlocal, hcolor⟩

end UniColorConstraint

end
end
end PCP.BGHSV05
