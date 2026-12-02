import Grassmann.BilinearForms.Fano.Affine.GlobalRowDecoder
import Probability.Average.Pointwise

/-!
# Shared-point conflicts of semantic affine Fano row patterns

Each of the seven Fano planes has a set of semantic active points
(`fanoAffineJointSemanticActivePoints`). This file measures their inconsistency at shared
Fano points, on the space of a point together with an ordered pair of planes through it
(`fanoAffineJointSemanticActiveConflictRate`), and proves a finite synchronization inequality
for the Fano-plane localization argument for three row coordinates (`p = 3`).

## Main results

* `exists_dotProduct_eq_of_sum_fanoPlanePoint_eq_zero`: a point labeling with even parity on
  every Fano line is a linear functional (the binary simplex code).
* `semanticActiveConflictRate_eq_four_mul_card_conflictPoints_div_sixtyThree`: the conflict
  rate is `4 / 63` times the number of inconsistent Fano points.
* `exists_ambientRowPattern_of_semanticActiveConflictRate_eq_zero`: with zero conflict, the
  semantic active points are given by one linear functional `a : Fin 3 → F2`.
* `decodedActivePatternDisagreementRate_le_sixtyThree_fourths_mul_conflictRate`: the decoded
  row normal disagrees with the semantic active points at rate at most `63 / 4` times the
  conflict rate.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

attribute [local instance] Classical.propDecidable

/-- On a three-element fiber, the number of ordered pairs on which a binary
predicate disagrees is either zero or four. -/
theorem card_orderedPredicateConflicts_eq_zero_or_four
    {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 3) (p : α → Prop) :
    (((Finset.univ : Finset α) ×ˢ Finset.univ).filter
        (fun pair ↦ p pair.1 ≠ p pair.2)).card = 0 ∨
      (((Finset.univ : Finset α) ×ˢ Finset.univ).filter
        (fun pair ↦ p pair.1 ≠ p pair.2)).card = 4 := by
  let active := (Finset.univ : Finset α).filter p
  let inactive := (Finset.univ : Finset α).filter (fun x ↦ ¬p x)
  have hconflict :
      ((Finset.univ ×ˢ Finset.univ).filter
          (fun pair : α × α ↦ p pair.1 ≠ p pair.2)) =
        (active ×ˢ inactive) ∪ (inactive ×ˢ active) := by
    ext pair
    by_cases hleft : p pair.1 <;> by_cases hright : p pair.2 <;>
      simp [active, inactive, hleft, hright]
  have hdisjoint : Disjoint (active ×ˢ inactive) (inactive ×ˢ active) := by
    rw [Finset.disjoint_left]
    intro pair hfirst hsecond
    simp only [Finset.mem_product] at hfirst hsecond
    exact ((Finset.mem_filter.mp hsecond.1).2
      (Finset.mem_filter.mp hfirst.1).2).elim
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset α)) (p := p)
  have hinactive :
      (Finset.univ.filter (fun x : α ↦ ¬p x)).card = inactive.card := rfl
  change active.card +
      (Finset.univ.filter (fun x : α ↦ ¬p x)).card =
        (Finset.univ : Finset α).card at hpartition
  rw [hinactive, Finset.card_univ, hcard] at hpartition
  rw [hconflict, Finset.card_union_of_disjoint hdisjoint,
    Finset.card_product, Finset.card_product]
  have hactiveLe : active.card ≤ 3 := by omega
  interval_cases hactive : active.card <;> omega

/-- A nonconstant predicate on a three-element type has a minority element:
the other two elements have the opposite predicate value. -/
theorem exists_minority_of_card_three_of_not_constant
    {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 3) (p : α → Prop)
    (hnotConstant : ¬∀ a b, p a ↔ p b) :
    ∃ e : α, ∀ a, a ≠ e → (p a ↔ ¬p e) := by
  let active := (Finset.univ : Finset α).filter p
  let inactive := (Finset.univ : Finset α).filter (fun x ↦ ¬p x)
  have hmemActive : ∀ a, a ∈ active ↔ p a := by
    intro a
    simp [active]
  have hmemInactive : ∀ a, a ∈ inactive ↔ ¬p a := by
    intro a
    simp [inactive]
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset α)) (p := p)
  have hinactive :
      (Finset.univ.filter (fun x : α ↦ ¬p x)).card = inactive.card := rfl
  change active.card +
      (Finset.univ.filter (fun x : α ↦ ¬p x)).card =
        (Finset.univ : Finset α).card at hpartition
  rw [hinactive, Finset.card_univ, hcard] at hpartition
  have hactiveLe : active.card ≤ 3 := by omega
  interval_cases hactive : active.card
  · have hallFalse : ∀ a, ¬p a := by
      intro a ha
      have haMem := (hmemActive a).mpr ha
      rw [Finset.card_eq_zero.mp hactive] at haMem
      simp at haMem
    exact False.elim (hnotConstant (fun a b ↦ by simp [hallFalse a, hallFalse b]))
  · obtain ⟨e, he⟩ := Finset.card_eq_one.mp hactive
    have heActive : p e := by
      apply (hmemActive e).mp
      rw [he]
      simp
    refine ⟨e, ?_⟩
    intro a hae
    have haInactive : ¬p a := by
      intro ha
      have haMem := (hmemActive a).mpr ha
      rw [he] at haMem
      simp at haMem
      exact hae haMem
    simp [heActive, haInactive]
  · have hinactiveCard : inactive.card = 1 := by omega
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hinactiveCard
    have heInactive : ¬p e := by
      apply (hmemInactive e).mp
      rw [he]
      simp
    refine ⟨e, ?_⟩
    intro a hae
    have haActive : p a := by
      by_contra ha
      have haMem := (hmemInactive a).mpr ha
      rw [he] at haMem
      simp at haMem
      exact hae haMem
    simp [heInactive, haActive]
  · have hactiveEq : active = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      rw [Finset.card_univ, hcard, hactive]
    have hallTrue : ∀ a, p a := by
      intro a
      apply (hmemActive a).mp
      rw [hactiveEq]
      simp
    exact False.elim (hnotConstant (fun a b ↦ by simp [hallTrue a, hallTrue b]))

/-- The third nonzero point on the binary line generated by two distinct Fano
points. -/
def fanoPointSum (x y : NonzeroVector 3) (hxy : x ≠ y) : NonzeroVector 3 :=
  ⟨x.1 + y.1, by
    intro hzero
    apply hxy
    apply Subtype.ext
    funext i
    have hi := congrFun hzero i
    change x.1 i + y.1 i = 0 at hi
    exact (f2_add_eq_zero_iff_eq _ _).mp hi⟩

/-- The three nonzero points on a Fano line are exactly `x`, `y`, and
`x + y`. -/
theorem univ_fanoPlanePoint_commonPoint_eq_insert
    (x y : NonzeroVector 3) (hxy : x ≠ y) :
    (Finset.univ : Finset (FanoPlanePoint (fanoPlaneCommonPoint x y hxy))) =
      {⟨x, by
          change dotProduct (fanoPlaneCommonPoint x y hxy).1 x.1 = 0
          rw [dotProduct_comm]
          exact fanoPlaneCommonPoint_mem_left x y hxy⟩,
        ⟨y, by
          change dotProduct (fanoPlaneCommonPoint x y hxy).1 y.1 = 0
          rw [dotProduct_comm]
          exact fanoPlaneCommonPoint_mem_right x y hxy⟩,
        ⟨fanoPointSum x y hxy, by
          change dotProduct (fanoPlaneCommonPoint x y hxy).1 (x.1 + y.1) = 0
          rw [dotProduct_add]
          have hx := fanoPlaneCommonPoint_mem_left x y hxy
          have hy := fanoPlaneCommonPoint_mem_right x y hxy
          change dotProduct x.1 (fanoPlaneCommonPoint x y hxy).1 = 0 at hx
          change dotProduct y.1 (fanoPlaneCommonPoint x y hxy).1 = 0 at hy
          rw [dotProduct_comm (fanoPlaneCommonPoint x y hxy).1 x.1,
            dotProduct_comm (fanoPlaneCommonPoint x y hxy).1 y.1,
            hx, hy, add_zero]⟩} := by
  let left : FanoPlanePoint (fanoPlaneCommonPoint x y hxy) :=
    ⟨x, by
      change dotProduct (fanoPlaneCommonPoint x y hxy).1 x.1 = 0
      rw [dotProduct_comm]
      exact fanoPlaneCommonPoint_mem_left x y hxy⟩
  let right : FanoPlanePoint (fanoPlaneCommonPoint x y hxy) :=
    ⟨y, by
      change dotProduct (fanoPlaneCommonPoint x y hxy).1 y.1 = 0
      rw [dotProduct_comm]
      exact fanoPlaneCommonPoint_mem_right x y hxy⟩
  let third : FanoPlanePoint (fanoPlaneCommonPoint x y hxy) :=
    ⟨fanoPointSum x y hxy, by
      change dotProduct (fanoPlaneCommonPoint x y hxy).1 (x.1 + y.1) = 0
      rw [dotProduct_add]
      have hx := fanoPlaneCommonPoint_mem_left x y hxy
      have hy := fanoPlaneCommonPoint_mem_right x y hxy
      change dotProduct x.1 (fanoPlaneCommonPoint x y hxy).1 = 0 at hx
      change dotProduct y.1 (fanoPlaneCommonPoint x y hxy).1 = 0 at hy
      rw [dotProduct_comm (fanoPlaneCommonPoint x y hxy).1 x.1,
        dotProduct_comm (fanoPlaneCommonPoint x y hxy).1 y.1,
        hx, hy, add_zero]⟩
  have hleftRight : left ≠ right := by
    intro heq
    apply hxy
    exact congrArg Subtype.val heq
  have hthirdLeft : third ≠ left := by
    intro heq
    apply y.2
    have hval : x.1 + y.1 = x.1 := congrArg (fun z ↦ z.1.1) heq
    apply add_left_cancel (a := x.1)
    simpa [add_comm] using hval.symm
  have hthirdRight : third ≠ right := by
    intro heq
    apply x.2
    have hval : x.1 + y.1 = y.1 := congrArg (fun z ↦ z.1.1) heq
    apply add_right_cancel (b := y.1)
    simpa using hval
  have hcard : ({left, right, third} : Finset
      (FanoPlanePoint (fanoPlaneCommonPoint x y hxy))).card = 3 := by
    simp [hleftRight, Ne.symm hthirdLeft, Ne.symm hthirdRight]
  have heq : ({left, right, third} : Finset
      (FanoPlanePoint (fanoPlaneCommonPoint x y hxy))) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, card_fanoPlanePoint, hcard]
  exact heq.symm

/-- Even parity on every Fano line makes a point labeling additive on sums of
distinct nonzero points. -/
theorem label_fanoPointSum_eq_add_of_sum_fanoPlanePoint_eq_zero
    (label : NonzeroVector 3 → F2)
    (hparity : ∀ n : NonzeroVector 3,
      ∑ z : FanoPlanePoint n, label z.1 = 0)
    (x y : NonzeroVector 3) (hxy : x ≠ y) :
    label (fanoPointSum x y hxy) = label x + label y := by
  have hline := hparity (fanoPlaneCommonPoint x y hxy)
  let left : FanoPlanePoint (fanoPlaneCommonPoint x y hxy) :=
    ⟨x, by
      change dotProduct (fanoPlaneCommonPoint x y hxy).1 x.1 = 0
      rw [dotProduct_comm]
      exact fanoPlaneCommonPoint_mem_left x y hxy⟩
  let right : FanoPlanePoint (fanoPlaneCommonPoint x y hxy) :=
    ⟨y, by
      change dotProduct (fanoPlaneCommonPoint x y hxy).1 y.1 = 0
      rw [dotProduct_comm]
      exact fanoPlaneCommonPoint_mem_right x y hxy⟩
  let third : FanoPlanePoint (fanoPlaneCommonPoint x y hxy) :=
    ⟨fanoPointSum x y hxy, by
      change dotProduct (fanoPlaneCommonPoint x y hxy).1 (x.1 + y.1) = 0
      rw [dotProduct_add]
      have hx := fanoPlaneCommonPoint_mem_left x y hxy
      have hy := fanoPlaneCommonPoint_mem_right x y hxy
      change dotProduct x.1 (fanoPlaneCommonPoint x y hxy).1 = 0 at hx
      change dotProduct y.1 (fanoPlaneCommonPoint x y hxy).1 = 0 at hy
      rw [dotProduct_comm (fanoPlaneCommonPoint x y hxy).1 x.1,
        dotProduct_comm (fanoPlaneCommonPoint x y hxy).1 y.1,
        hx, hy, add_zero]⟩
  have huniv :
      (Finset.univ : Finset (FanoPlanePoint (fanoPlaneCommonPoint x y hxy))) =
        {left, right, third} := by
    simpa [left, right, third] using
      univ_fanoPlanePoint_commonPoint_eq_insert x y hxy
  have hleftRight : left ≠ right := by
    intro heq
    apply hxy
    exact congrArg Subtype.val heq
  have hthirdLeft : third ≠ left := by
    intro heq
    apply y.2
    have hval : x.1 + y.1 = x.1 := congrArg (fun z ↦ z.1.1) heq
    apply add_left_cancel (a := x.1)
    simpa [add_comm] using hval.symm
  have hthirdRight : third ≠ right := by
    intro heq
    apply x.2
    have hval : x.1 + y.1 = y.1 := congrArg (fun z ↦ z.1.1) heq
    apply add_right_cancel (b := y.1)
    simpa using hval
  rw [huniv] at hline
  simp [hleftRight, Ne.symm hthirdLeft, Ne.symm hthirdRight] at hline
  have hsum : label x + label y + label (fanoPointSum x y hxy) = 0 := by
    simpa [left, right, third, add_comm, add_left_comm, add_assoc] using hline
  have hreverse : label x + label y = label (fanoPointSum x y hxy) := by
    calc
      label x + label y = label x + label y + 0 := by simp
      _ = label x + label y +
          (label (fanoPointSum x y hxy) + label (fanoPointSum x y hxy)) := by
        rw [f2_add_self]
      _ = (label x + label y + label (fanoPointSum x y hxy)) +
          label (fanoPointSum x y hxy) := by ac_rfl
      _ = 0 + label (fanoPointSum x y hxy) := by rw [hsum]
      _ = label (fanoPointSum x y hxy) := by simp
  exact hreverse.symm

/-- Extend a Fano point label to the zero vector by assigning zero. -/
def extendFanoPointLabel (label : NonzeroVector 3 → F2) :
    (Fin 3 → F2) → F2 := fun x ↦ if hx : x = 0 then 0 else label ⟨x, hx⟩

@[simp] theorem extendFanoPointLabel_zero (label : NonzeroVector 3 → F2) :
    extendFanoPointLabel label 0 = 0 := by
  simp [extendFanoPointLabel]

@[simp] theorem extendFanoPointLabel_nonzero
    (label : NonzeroVector 3 → F2) (x : NonzeroVector 3) :
    extendFanoPointLabel label x.1 = label x := by
  simp [extendFanoPointLabel, x.2]

/-- Even Fano-line parity makes the zero-extended point label additive on the
whole binary three-space. -/
theorem extendFanoPointLabel_add
    (label : NonzeroVector 3 → F2)
    (hparity : ∀ n : NonzeroVector 3,
      ∑ z : FanoPlanePoint n, label z.1 = 0)
    (x y : Fin 3 → F2) :
    extendFanoPointLabel label (x + y) =
      extendFanoPointLabel label x + extendFanoPointLabel label y := by
  by_cases hx : x = 0
  · subst x
    simp
  by_cases hy : y = 0
  · subst y
    simp
  by_cases hxy : x = y
  · subst y
    have hself : x + x = 0 := by
      funext i
      exact f2_add_self (x i)
    simp [hself, extendFanoPointLabel, hx, f2_add_self]
  · have hsum : x + y ≠ 0 := by
      intro hzero
      apply hxy
      funext i
      have hi := congrFun hzero i
      change x i + y i = 0 at hi
      exact (f2_add_eq_zero_iff_eq _ _).mp hi
    let x' : NonzeroVector 3 := ⟨x, hx⟩
    let y' : NonzeroVector 3 := ⟨y, hy⟩
    have hx'y' : x' ≠ y' := by
      intro heq
      apply hxy
      exact congrArg Subtype.val heq
    have hline := label_fanoPointSum_eq_add_of_sum_fanoPlanePoint_eq_zero
      label hparity x' y' hx'y'
    unfold extendFanoPointLabel
    rw [dite_eq_right hsum, dite_eq_right hx, dite_eq_right hy]
    change label ⟨x + y, hsum⟩ = label x' + label y'
    exact hline

/-- The binary simplex-code classification on the Fano plane: a point
labeling with even parity on every Fano line is evaluation by one ambient
linear functional. -/
theorem exists_dotProduct_eq_of_sum_fanoPlanePoint_eq_zero
    (label : NonzeroVector 3 → F2)
    (hparity : ∀ n : NonzeroVector 3,
      ∑ x : FanoPlanePoint n, label x.1 = 0) :
    ∃ a : Fin 3 → F2, ∀ x : NonzeroVector 3,
      label x = dotProduct a x.1 := by
  let ell : (Fin 3 → F2) →ₗ[F2] F2 :=
    { toFun := extendFanoPointLabel label
      map_add' := extendFanoPointLabel_add label hparity
      map_smul' := by
        intro c x
        rcases f2_eq_zero_or_one c with rfl | rfl
        · simp
        · simp }
  obtain ⟨a, ha⟩ := dotFunctional_surjective ell
  refine ⟨a, ?_⟩
  intro x
  have hx := LinearMap.congr_fun ha x.1
  change dotProduct a x.1 = extendFanoPointLabel label x.1 at hx
  rw [extendFanoPointLabel_nonzero] at hx
  exact hx.symm

/-- At a shared Fano point, two incident planes conflict when their semantic
active predicates disagree. -/
def FanoAffineJointSemanticActiveConflict
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x) : Prop :=
  (⟨x, n.2⟩ ∈ fanoAffineJointSemanticActivePoints g localCross n.1) ≠
    (⟨x, m.2⟩ ∈ fanoAffineJointSemanticActivePoints g localCross m.1)

/-- Ordered-pair semantic activity-conflict density at one Fano point. -/
def fanoPointSemanticActiveConflictRate
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) : ℝ :=
  Probability.avg (fun n : FanoPlanesThroughPoint x ↦
    Probability.avg (fun m : FanoPlanesThroughPoint x ↦
      if FanoAffineJointSemanticActiveConflict g localCross x n m
      then 1 else 0))

/-- Choose one of the three planes through a Fano point. -/
def fanoSemanticReferencePlane (x : NonzeroVector 3) :
    FanoPlanesThroughPoint x :=
  Classical.choice
    (Fintype.card_pos_iff.mp (by rw [card_fanoPlanesThroughPoint]; norm_num))

/-- The point label read from the reference incident plane. -/
def fanoAffineJointSemanticPointLabel
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) : F2 :=
  if ⟨x, (fanoSemanticReferencePlane x).2⟩ ∈
      fanoAffineJointSemanticActivePoints g localCross
        (fanoSemanticReferencePlane x).1
  then 1 else 0

/-- Density of ordered incident-plane pairs with conflicting semantic active
status at their shared Fano point. -/
def fanoAffineJointSemanticActiveConflictRate
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) : ℝ :=
  Probability.avg (fun x : NonzeroVector 3 ↦
    fanoPointSemanticActiveConflictRate g localCross x)

/-- At each Fano point, semantic activity is either consistent on all three
incident planes or produces exactly four conflicting ordered pairs. -/
theorem card_fanoAffineJointSemanticActiveConflicts_eq_zero_or_four
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) :
    (((Finset.univ : Finset (FanoPlanesThroughPoint x)) ×ˢ Finset.univ).filter
        (fun pair ↦ FanoAffineJointSemanticActiveConflict
          g localCross x pair.1 pair.2)).card = 0 ∨
      (((Finset.univ : Finset (FanoPlanesThroughPoint x)) ×ˢ Finset.univ).filter
        (fun pair ↦ FanoAffineJointSemanticActiveConflict
          g localCross x pair.1 pair.2)).card = 4 := by
  unfold FanoAffineJointSemanticActiveConflict
  simpa using
    (card_orderedPredicateConflicts_eq_zero_or_four
      (card_fanoPlanesThroughPoint x)
      (fun n ↦
        ⟨x, n.2⟩ ∈ fanoAffineJointSemanticActivePoints g localCross n.1))

/-- A pointwise semantic conflict density is exactly zero or `4 / 9`. -/
theorem fanoPointSemanticActiveConflictRate_eq_zero_or_four_ninths
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) :
    fanoPointSemanticActiveConflictRate g localCross x = 0 ∨
      fanoPointSemanticActiveConflictRate g localCross x = (4 : ℝ) / 9 := by
  unfold fanoPointSemanticActiveConflictRate
  rw [← Probability.avg_prod_eq_avg_avg]
  rw [Probability.avg_indicator_eq_card_filter_div_card]
  rw [Fintype.card_prod, card_fanoPlanesThroughPoint]
  rcases card_fanoAffineJointSemanticActiveConflicts_eq_zero_or_four
      g localCross x with hzero | hfour
  · left
    have hzero' :
        ((Finset.univ : Finset
          (FanoPlanesThroughPoint x × FanoPlanesThroughPoint x)).filter
            (fun pair ↦ FanoAffineJointSemanticActiveConflict
              g localCross x pair.1 pair.2)).card = 0 := by
      simpa using hzero
    rw [hzero']
    norm_num
  · right
    have hfour' :
        ((Finset.univ : Finset
          (FanoPlanesThroughPoint x × FanoPlanesThroughPoint x)).filter
            (fun pair ↦ FanoAffineJointSemanticActiveConflict
              g localCross x pair.1 pair.2)).card = 4 := by
      simpa using hfour
    rw [hfour']
    norm_num

/-- Fano points at which the three incident semantic active predicates are
not all equal. -/
def fanoSemanticActiveConflictPoints
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    Finset (NonzeroVector 3) :=
  Finset.univ.filter (fun x ↦
    fanoPointSemanticActiveConflictRate g localCross x ≠ 0)

/-- Membership in the conflict-point set is equivalent to contributing the
unique nonzero pointwise conflict atom `4 / 9`. -/
theorem mem_fanoSemanticActiveConflictPoints_iff
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) :
    x ∈ fanoSemanticActiveConflictPoints g localCross ↔
      fanoPointSemanticActiveConflictRate g localCross x = (4 : ℝ) / 9 := by
  simp only [fanoSemanticActiveConflictPoints, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rcases fanoPointSemanticActiveConflictRate_eq_zero_or_four_ninths
      g localCross x with hzero | hfour
  · rw [hzero]
    norm_num
  · rw [hfour]
    norm_num

/-- At every inconsistent Fano point, one incident plane is a minority: both
other incident planes have the opposite semantic activity status. -/
theorem exists_semanticMinorityPlane_of_mem_conflictPoints
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3)
    (hx : x ∈ fanoSemanticActiveConflictPoints g localCross) :
    ∃ e : FanoPlanesThroughPoint x, ∀ n, n ≠ e →
      (⟨x, n.2⟩ ∈ fanoAffineJointSemanticActivePoints g localCross n.1 ↔
        ¬⟨x, e.2⟩ ∈ fanoAffineJointSemanticActivePoints g localCross e.1) := by
  apply exists_minority_of_card_three_of_not_constant
    (card_fanoPlanesThroughPoint x)
  intro hconstant
  have hxne : fanoPointSemanticActiveConflictRate g localCross x ≠ 0 :=
    (Finset.mem_filter.mp hx).2
  apply hxne
  unfold fanoPointSemanticActiveConflictRate
  calc
    Probability.avg (fun n : FanoPlanesThroughPoint x ↦
        Probability.avg (fun m : FanoPlanesThroughPoint x ↦
          if FanoAffineJointSemanticActiveConflict g localCross x n m
          then 1 else 0)) =
        Probability.avg (fun _n : FanoPlanesThroughPoint x ↦ (0 : ℝ)) := by
      apply Probability.avg_eq_of_const
      intro n
      calc
        Probability.avg (fun m : FanoPlanesThroughPoint x ↦
            if FanoAffineJointSemanticActiveConflict g localCross x n m
            then 1 else 0) =
            Probability.avg (fun _m : FanoPlanesThroughPoint x ↦ (0 : ℝ)) := by
          apply Probability.avg_eq_of_const
          intro m
          have heq :
              (⟨x, n.2⟩ ∈ fanoAffineJointSemanticActivePoints
                g localCross n.1) =
                (⟨x, m.2⟩ ∈ fanoAffineJointSemanticActivePoints
                  g localCross m.1) :=
            propext (hconstant n m)
          unfold FanoAffineJointSemanticActiveConflict
          rw [heq]
          simp
        _ = 0 := Probability.avg_const 0
    _ = 0 := Probability.avg_const 0

/-- Choose the minority incident plane at each inconsistent Fano point. -/
def fanoSemanticMinorityPlane
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : {x // x ∈ fanoSemanticActiveConflictPoints g localCross}) :
    FanoPlanesThroughPoint x.1 :=
  Classical.choose
    (exists_semanticMinorityPlane_of_mem_conflictPoints
      g localCross x.1 x.2)

/-- Every non-minority incident plane has activity opposite to the selected
minority plane. -/
theorem fanoSemanticMinorityPlane_spec
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : {x // x ∈ fanoSemanticActiveConflictPoints g localCross})
    (n : FanoPlanesThroughPoint x.1)
    (hne : n ≠ fanoSemanticMinorityPlane g localCross x) :
    (⟨x.1, n.2⟩ ∈ fanoAffineJointSemanticActivePoints g localCross n.1 ↔
      ¬⟨x.1, (fanoSemanticMinorityPlane g localCross x).2⟩ ∈
        fanoAffineJointSemanticActivePoints g localCross
          (fanoSemanticMinorityPlane g localCross x).1) :=
  (Classical.choose_spec
    (exists_semanticMinorityPlane_of_mem_conflictPoints
      g localCross x.1 x.2)) n hne

/-- Plane normals selected as minorities at at least one inconsistent point. -/
def fanoSemanticMinorityPlanes
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    Finset (NonzeroVector 3) :=
  (fanoSemanticActiveConflictPoints g localCross).attach.image
    (fun x ↦ (fanoSemanticMinorityPlane g localCross x).1)

/-- At most one minority plane is charged to each inconsistent Fano point. -/
theorem card_fanoSemanticMinorityPlanes_le_conflictPoints
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    (fanoSemanticMinorityPlanes g localCross).card ≤
      (fanoSemanticActiveConflictPoints g localCross).card := by
  unfold fanoSemanticMinorityPlanes
  calc
    ((fanoSemanticActiveConflictPoints g localCross).attach.image
        (fun x ↦ (fanoSemanticMinorityPlane g localCross x).1)).card ≤
        (fanoSemanticActiveConflictPoints g localCross).attach.card :=
      Finset.card_image_le
    _ = (fanoSemanticActiveConflictPoints g localCross).card :=
      Finset.card_attach

/-- A witnessed semantic conflict makes the corresponding pointwise conflict
rate nonzero. -/
theorem fanoPointSemanticActiveConflictRate_ne_zero_of_conflict
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x)
    (hconflict :
      FanoAffineJointSemanticActiveConflict g localCross x n m) :
    fanoPointSemanticActiveConflictRate g localCross x ≠ 0 := by
  intro hzero
  unfold fanoPointSemanticActiveConflictRate at hzero
  rw [← Probability.avg_prod_eq_avg_avg] at hzero
  have hnonneg : ∀ pair :
      FanoPlanesThroughPoint x × FanoPlanesThroughPoint x,
      0 ≤ (if FanoAffineJointSemanticActiveConflict
        g localCross x pair.1 pair.2 then 1 else 0 : ℝ) := by
    intro pair
    split <;> norm_num
  have hvalue := Probability.value_le_card_mul_avg_of_nonneg
    (fun pair : FanoPlanesThroughPoint x × FanoPlanesThroughPoint x ↦
      if FanoAffineJointSemanticActiveConflict
        g localCross x pair.1 pair.2 then 1 else 0)
    hnonneg (n, m)
  rw [hzero] at hvalue
  simp [hconflict] at hvalue
  norm_num at hvalue

/-- The selected minority planes form a vertex cover of every semantic
activity-conflict edge between incident planes. -/
theorem semanticActiveConflict_left_or_right_mem_minorityPlanes
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x)
    (hconflict :
      FanoAffineJointSemanticActiveConflict g localCross x n m) :
    n.1 ∈ fanoSemanticMinorityPlanes g localCross ∨
      m.1 ∈ fanoSemanticMinorityPlanes g localCross := by
  have hx : x ∈ fanoSemanticActiveConflictPoints g localCross := by
    simp only [fanoSemanticActiveConflictPoints, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact fanoPointSemanticActiveConflictRate_ne_zero_of_conflict
      g localCross x n m hconflict
  let conflictPoint :
      {y // y ∈ fanoSemanticActiveConflictPoints g localCross} := ⟨x, hx⟩
  let e := fanoSemanticMinorityPlane g localCross conflictPoint
  by_cases hn : n = e
  · left
    unfold fanoSemanticMinorityPlanes
    apply Finset.mem_image.mpr
    refine ⟨conflictPoint, by simp, ?_⟩
    exact (congrArg Subtype.val hn).symm
  by_cases hm : m = e
  · right
    unfold fanoSemanticMinorityPlanes
    apply Finset.mem_image.mpr
    refine ⟨conflictPoint, by simp, ?_⟩
    exact (congrArg Subtype.val hm).symm
  · have hnStatus := fanoSemanticMinorityPlane_spec
      g localCross conflictPoint n hn
    have hmStatus := fanoSemanticMinorityPlane_spec
      g localCross conflictPoint m hm
    apply False.elim
    apply hconflict
    exact propext (hnStatus.trans hmStatus.symm)

/-- After deleting the selected minority planes, every two planes incident to
the same Fano point have compatible semantic activity status. -/
theorem semanticActiveStatus_iff_of_not_mem_minorityPlanes
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x)
    (hn : n.1 ∉ fanoSemanticMinorityPlanes g localCross)
    (hm : m.1 ∉ fanoSemanticMinorityPlanes g localCross) :
    (⟨x, n.2⟩ ∈ fanoAffineJointSemanticActivePoints g localCross n.1 ↔
      ⟨x, m.2⟩ ∈ fanoAffineJointSemanticActivePoints g localCross m.1) := by
  by_cases hconflict :
      FanoAffineJointSemanticActiveConflict g localCross x n m
  · rcases semanticActiveConflict_left_or_right_mem_minorityPlanes
      g localCross x n m hconflict with hnMem | hmMem
    · exact False.elim (hn hnMem)
    · exact False.elim (hm hmMem)
  · unfold FanoAffineJointSemanticActiveConflict at hconflict
    exact (not_ne_iff.mp hconflict).to_iff

/-- The global semantic conflict rate is exactly `4 / 63` times the number
of inconsistent Fano points. -/
theorem semanticActiveConflictRate_eq_four_mul_card_conflictPoints_div_sixtyThree
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineJointSemanticActiveConflictRate g localCross =
      4 * ((fanoSemanticActiveConflictPoints g localCross).card : ℝ) / 63 := by
  unfold fanoAffineJointSemanticActiveConflictRate
  calc
    Probability.avg (fun x : NonzeroVector 3 ↦
        fanoPointSemanticActiveConflictRate g localCross x) =
        Probability.avg (fun x : NonzeroVector 3 ↦
          (4 / 9 : ℝ) *
            if x ∈ fanoSemanticActiveConflictPoints g localCross
            then 1 else 0) := by
      apply Probability.avg_eq_of_const
      intro x
      by_cases hx : x ∈ fanoSemanticActiveConflictPoints g localCross
      · rw [(mem_fanoSemanticActiveConflictPoints_iff
          g localCross x).mp hx]
        simp [hx]
      · have hzero :
            fanoPointSemanticActiveConflictRate g localCross x = 0 := by
          rcases fanoPointSemanticActiveConflictRate_eq_zero_or_four_ninths
              g localCross x with hpointZero | hpointFour
          · exact hpointZero
          · exact False.elim (hx ((mem_fanoSemanticActiveConflictPoints_iff
              g localCross x).mpr hpointFour))
        simp [hx, hzero]
    _ = (4 / 9 : ℝ) * Probability.avg (fun x : NonzeroVector 3 ↦
          if x ∈ fanoSemanticActiveConflictPoints g localCross
          then 1 else 0) := by
      rw [Probability.avg_mul_left]
    _ = (4 / 9 : ℝ) *
        (((fanoSemanticActiveConflictPoints g localCross).card : ℝ) / 7) := by
      rw [Probability.avg_indicator_finset, card_nonzeroVector_three]
      norm_num
    _ = 4 * ((fanoSemanticActiveConflictPoints g localCross).card : ℝ) / 63 := by
      ring

/-- A zero global conflict rate makes every incident plane agree with the
reference plane on the shared point label. -/
theorem mem_semanticActivePoints_iff_referenceLabel_eq_one_of_conflictRate_eq_zero
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (hconflict : fanoAffineJointSemanticActiveConflictRate g localCross = 0)
    (x : NonzeroVector 3) (n : FanoPlanesThroughPoint x) :
    ⟨x, n.2⟩ ∈ fanoAffineJointSemanticActivePoints g localCross n.1 ↔
      fanoAffineJointSemanticPointLabel g localCross x = 1 := by
  have hpointNonneg : ∀ y : NonzeroVector 3,
      0 ≤ fanoPointSemanticActiveConflictRate g localCross y := by
    intro y
    rcases fanoPointSemanticActiveConflictRate_eq_zero_or_four_ninths
        g localCross y with hzero | hfour
    · rw [hzero]
    · rw [hfour]
      norm_num
  have hpointZero : ∀ y : NonzeroVector 3,
      fanoPointSemanticActiveConflictRate g localCross y = 0 :=
    (Probability.avg_eq_zero_iff_of_nonneg
      (fun y : NonzeroVector 3 ↦
        fanoPointSemanticActiveConflictRate g localCross y)
      hpointNonneg).mp hconflict
  have hnNonneg : ∀ plane : FanoPlanesThroughPoint x,
      0 ≤ Probability.avg (fun other : FanoPlanesThroughPoint x ↦
        if FanoAffineJointSemanticActiveConflict g localCross x plane other
        then 1 else 0) := by
    intro plane
    apply Probability.avg_nonneg
    intro other
    split <;> norm_num
  have hnZero : ∀ plane : FanoPlanesThroughPoint x,
      Probability.avg (fun other : FanoPlanesThroughPoint x ↦
        if FanoAffineJointSemanticActiveConflict g localCross x plane other
        then 1 else 0) = 0 := by
    apply (Probability.avg_eq_zero_iff_of_nonneg _ hnNonneg).mp
    exact hpointZero x
  have hmNonneg : ∀ other : FanoPlanesThroughPoint x,
      0 ≤ (if FanoAffineJointSemanticActiveConflict g localCross x n other
        then 1 else 0 : ℝ) := by
    intro other
    split <;> norm_num
  have hmZero : ∀ other : FanoPlanesThroughPoint x,
      (if FanoAffineJointSemanticActiveConflict g localCross x n other
        then 1 else 0 : ℝ) = 0 :=
    (Probability.avg_eq_zero_iff_of_nonneg _ hmNonneg).mp (hnZero n)
  have hnotConflict :
      ¬FanoAffineJointSemanticActiveConflict g localCross x n
        (fanoSemanticReferencePlane x) := by
    intro hfar
    have hzero := hmZero (fanoSemanticReferencePlane x)
    simp [hfar] at hzero
  unfold FanoAffineJointSemanticActiveConflict at hnotConflict
  unfold fanoAffineJointSemanticPointLabel
  by_cases hnActive :
      ⟨x, n.2⟩ ∈ fanoAffineJointSemanticActivePoints g localCross n.1
  · have href :
        ⟨x, (fanoSemanticReferencePlane x).2⟩ ∈
          fanoAffineJointSemanticActivePoints g localCross
            (fanoSemanticReferencePlane x).1 := by
      by_contra href
      exact hnotConflict (by exact fun heq ↦ href (heq ▸ hnActive))
    simp [hnActive, href]
  · have href :
        ¬⟨x, (fanoSemanticReferencePlane x).2⟩ ∈
          fanoAffineJointSemanticActivePoints g localCross
            (fanoSemanticReferencePlane x).1 := by
      intro href
      apply hnotConflict
      intro heq
      exact hnActive (heq ▸ href)
    simp [hnActive, href]

/-- With zero semantic conflict, the common point label has even parity on
every Fano plane. -/
theorem sum_semanticPointLabel_fanoPlane_eq_zero_of_conflictRate_eq_zero
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (hconflict : fanoAffineJointSemanticActiveConflictRate g localCross = 0)
    (n : NonzeroVector 3) :
    ∑ x : FanoPlanePoint n,
      fanoAffineJointSemanticPointLabel g localCross x.1 = 0 := by
  have hlabel : ∀ x : FanoPlanePoint n,
      fanoAffineJointSemanticPointLabel g localCross x.1 =
        if x ∈ fanoAffineJointSemanticActivePoints g localCross n
        then 1 else 0 := by
    intro x
    have hiff :=
      mem_semanticActivePoints_iff_referenceLabel_eq_one_of_conflictRate_eq_zero
        g localCross hconflict x.1 ⟨n, x.2⟩
    by_cases hactive : x ∈ fanoAffineJointSemanticActivePoints g localCross n
    · have hone := hiff.mp hactive
      simp [hactive, hone]
    · have hne : fanoAffineJointSemanticPointLabel g localCross x.1 ≠ 1 := by
        exact fun hone ↦ hactive (hiff.mpr hone)
      rcases f2_eq_zero_or_one
          (fanoAffineJointSemanticPointLabel g localCross x.1) with hzero | hone
      · simp [hactive, hzero]
      · exact False.elim (hne hone)
  simp_rw [hlabel]
  rw [Finset.sum_boole]
  rcases card_fanoAffineJointSemanticActivePoints_eq_zero_or_two
      g localCross n with hzero | htwo
  · simp [hzero]
  · simp [htwo]
    exact show (2 : F2) = 0 by decide

/-- With zero semantic conflict rate, there is `a : Fin 3 → F2` such that on every plane `n`,
a point `x` is semantically active exactly when `a ⬝ x = 1`. -/
theorem exists_ambientRowPattern_of_semanticActiveConflictRate_eq_zero
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (hconflict : fanoAffineJointSemanticActiveConflictRate g localCross = 0) :
    ∃ a : Fin 3 → F2, ∀ n : NonzeroVector 3, ∀ x : FanoPlanePoint n,
      (x ∈ fanoAffineJointSemanticActivePoints g localCross n) ↔
        dotProduct a x.1.1 = 1 := by
  obtain ⟨a, ha⟩ := exists_dotProduct_eq_of_sum_fanoPlanePoint_eq_zero
    (fanoAffineJointSemanticPointLabel g localCross)
    (sum_semanticPointLabel_fanoPlane_eq_zero_of_conflictRate_eq_zero
      g localCross hconflict)
  refine ⟨a, ?_⟩
  intro n x
  have hmem :=
    mem_semanticActivePoints_iff_referenceLabel_eq_one_of_conflictRate_eq_zero
      g localCross hconflict x.1 ⟨n, x.2⟩
  constructor
  · intro hx
    have hone := hmem.mp hx
    rw [ha x.1] at hone
    exact hone
  · intro hone
    apply hmem.mpr
    rw [ha x.1]
    exact hone

/-- With zero semantic conflict rate, some ambient Fano codeword `a` has zero active-pattern
disagreement rate. -/
theorem exists_activePatternDisagreementRate_eq_zero_of_semanticConflictRate_eq_zero
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (hconflict : fanoAffineJointSemanticActiveConflictRate g localCross = 0) :
    ∃ a : Fin 3 → F2,
      fanoAffineJointActivePatternDisagreementRate g localCross a = 0 := by
  obtain ⟨a, ha⟩ :=
    exists_ambientRowPattern_of_semanticActiveConflictRate_eq_zero
      g localCross hconflict
  refine ⟨a, ?_⟩
  unfold fanoAffineJointActivePatternDisagreementRate
  calc
    Probability.avg (fun n : NonzeroVector 3 ↦
        Probability.avg (fun x : FanoPlanePoint n ↦
          if (x ∈ fanoAffineJointSemanticActivePoints g localCross n) ≠
              (dotProduct a x.1.1 = 1)
          then 1 else 0)) =
        Probability.avg (fun _n : NonzeroVector 3 ↦ (0 : ℝ)) := by
      apply Probability.avg_eq_of_const
      intro n
      calc
        Probability.avg (fun x : FanoPlanePoint n ↦
            if (x ∈ fanoAffineJointSemanticActivePoints g localCross n) ≠
                (dotProduct a x.1.1 = 1)
            then 1 else 0) =
            Probability.avg (fun _x : FanoPlanePoint n ↦ (0 : ℝ)) := by
          apply Probability.avg_eq_of_const
          intro x
          simp [ha n x]
        _ = 0 := Probability.avg_const 0
    _ = 0 := Probability.avg_const 0

/-- Every active-pattern disagreement density is nonnegative. -/
theorem fanoAffineJointActivePatternDisagreementRate_nonneg
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (a : Fin 3 → F2) :
    0 ≤ fanoAffineJointActivePatternDisagreementRate g localCross a := by
  unfold fanoAffineJointActivePatternDisagreementRate
  apply Probability.avg_nonneg
  intro n
  apply Probability.avg_nonneg
  intro x
  split <;> norm_num

/-- Every active-pattern disagreement density is at most one. -/
theorem fanoAffineJointActivePatternDisagreementRate_le_one
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (a : Fin 3 → F2) :
    fanoAffineJointActivePatternDisagreementRate g localCross a ≤ 1 := by
  unfold fanoAffineJointActivePatternDisagreementRate
  calc
    Probability.avg (fun n : NonzeroVector 3 ↦
        Probability.avg (fun x : FanoPlanePoint n ↦
          if (x ∈ fanoAffineJointSemanticActivePoints g localCross n) ≠
              (dotProduct a x.1.1 = 1)
          then 1 else 0)) ≤
        Probability.avg (fun _n : NonzeroVector 3 ↦ (1 : ℝ)) := by
      apply Probability.avg_le_avg
      intro n
      calc
        Probability.avg (fun x : FanoPlanePoint n ↦
            if (x ∈ fanoAffineJointSemanticActivePoints g localCross n) ≠
                (dotProduct a x.1.1 = 1)
            then 1 else 0) ≤
            Probability.avg (fun _x : FanoPlanePoint n ↦ (1 : ℝ)) := by
          apply Probability.avg_le_avg
          intro x
          split <;> norm_num
        _ = 1 := Probability.avg_const 1
    _ = 1 := Probability.avg_const 1

/-- A nonzero semantic conflict rate is at least `4 / 63`: some one of the seven Fano points
contributes its pointwise rate `4 / 9`. -/
theorem four_sixtyThirds_le_semanticActiveConflictRate_of_ne_zero
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (hconflict : fanoAffineJointSemanticActiveConflictRate g localCross ≠ 0) :
    (4 : ℝ) / 63 ≤
      fanoAffineJointSemanticActiveConflictRate g localCross := by
  have hexists : ∃ x : NonzeroVector 3,
      fanoPointSemanticActiveConflictRate g localCross x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hconflict
    unfold fanoAffineJointSemanticActiveConflictRate
    exact (Probability.avg_eq_of_const hall).trans (Probability.avg_const 0)
  obtain ⟨x, hx⟩ := hexists
  have hxvalue :
      fanoPointSemanticActiveConflictRate g localCross x = (4 : ℝ) / 9 := by
    rcases fanoPointSemanticActiveConflictRate_eq_zero_or_four_ninths
        g localCross x with hzero | hfour
    · exact False.elim (hx hzero)
    · exact hfour
  have hpointNonneg : ∀ y : NonzeroVector 3,
      0 ≤ fanoPointSemanticActiveConflictRate g localCross y := by
    intro y
    rcases fanoPointSemanticActiveConflictRate_eq_zero_or_four_ninths
        g localCross y with hzero | hfour
    · rw [hzero]
    · rw [hfour]
      norm_num
  have hpoint := Probability.value_le_card_mul_avg_of_nonneg
    (fun y : NonzeroVector 3 ↦
      fanoPointSemanticActiveConflictRate g localCross y)
    hpointNonneg x
  rw [card_nonzeroVector_three, hxvalue] at hpoint
  change (4 : ℝ) / 9 ≤
    7 * fanoAffineJointSemanticActiveConflictRate g localCross at hpoint
  linarith

/-- Finite semantic synchronization inequality: the decoded row normal has active-pattern
disagreement rate at most `63 / 4` times the semantic conflict rate. At zero conflict this is the
exact classification `exists_activePatternDisagreementRate_eq_zero_of_semanticConflictRate_eq_zero`;
otherwise the rate is at least `4 / 63` and the disagreement rate is at most `1`. -/
theorem decodedActivePatternDisagreementRate_le_sixtyThree_fourths_mul_conflictRate
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineJointActivePatternDisagreementRate g localCross
        (fanoAffineJointDecodedRowNormal g localCross) ≤
      (63 : ℝ) / 4 *
        fanoAffineJointSemanticActiveConflictRate g localCross := by
  by_cases hconflict :
      fanoAffineJointSemanticActiveConflictRate g localCross = 0
  · obtain ⟨a, ha⟩ :=
      exists_activePatternDisagreementRate_eq_zero_of_semanticConflictRate_eq_zero
        g localCross hconflict
    have hmin := fanoAffineJointDecodedRowNormal_minimizes g localCross a
    have hnonneg := fanoAffineJointActivePatternDisagreementRate_nonneg
      g localCross (fanoAffineJointDecodedRowNormal g localCross)
    rw [ha] at hmin
    rw [hconflict]
    norm_num
    linarith
  · have hgap :=
      four_sixtyThirds_le_semanticActiveConflictRate_of_ne_zero
        g localCross hconflict
    have herror := fanoAffineJointActivePatternDisagreementRate_le_one
      g localCross (fanoAffineJointDecodedRowNormal g localCross)
    nlinarith

/-- The semantic conflict relation is symmetric in its two incident planes. -/
theorem fanoAffineJointSemanticActiveConflict_comm
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x) :
    FanoAffineJointSemanticActiveConflict g localCross x n m ↔
      FanoAffineJointSemanticActiveConflict g localCross x m n := by
  unfold FanoAffineJointSemanticActiveConflict
  exact ne_comm

/-- A plane never conflicts with itself at a shared point. -/
theorem not_fanoAffineJointSemanticActiveConflict_self
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (n : FanoPlanesThroughPoint x) :
    ¬FanoAffineJointSemanticActiveConflict g localCross x n n := by
  unfold FanoAffineJointSemanticActiveConflict
  exact not_ne_iff.mpr rfl

/-- The semantic active-conflict rate is nonnegative. -/
theorem fanoAffineJointSemanticActiveConflictRate_nonneg
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    0 ≤ fanoAffineJointSemanticActiveConflictRate g localCross := by
  unfold fanoAffineJointSemanticActiveConflictRate
  apply Probability.avg_nonneg
  intro x
  apply Probability.avg_nonneg
  intro n
  apply Probability.avg_nonneg
  intro m
  split <;> norm_num

end
end Grassmann.BilinearForms
