import Invariance.Mossel.CorrelatedSpaces.Cheeger
import Invariance.Mossel.Averaging.CoordinateMarginal

/-!
# Connected finite relations and their split correlations

This file formalizes the Cheeger step in the proof of Theorem 1.7 of Mossel, "Gaussian bounds for
noise correlation of functions" (low-influence sets in a connected relation). A relation that is
connected under changes of one coordinate gives, at every split of the coordinates into two blocks,
a connected positive bipartite support graph, and hence a split correlation strictly below one
(`relationSplit_maxCorrelationAtMost_of_coordinateConnected`).
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {X Y I Omega : Type*}

/-- Points of a finite relation. -/
def RelationPoint (R : X -> Prop) := {x : X // R x}

noncomputable instance relationPointFintype [Fintype X] (R : X -> Prop) :
    Fintype (RelationPoint R) := by
  unfold RelationPoint
  exact Fintype.ofFinite _

/-- The uniform probability mass on the points of a nonempty relation. -/
def relationPointMass [Fintype X] (R : X -> Prop) [DecidablePred R]
    [Nonempty (RelationPoint R)] : FiniteProbabilityMass (RelationPoint R) where
  weight _ := (Fintype.card (RelationPoint R) : Real)⁻¹
  nonneg _ := by positivity
  total := by
    have hcard : (Fintype.card (RelationPoint R) : Real) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (RelationPoint R) ≠ 0)
    simp [Finset.sum_const, nsmul_eq_mul, hcard]

@[simp]
theorem relationPointMass_weight [Fintype X] (R : X -> Prop) [DecidablePred R]
    [Nonempty (RelationPoint R)] (x : RelationPoint R) :
    (relationPointMass R).weight x =
      (Fintype.card (RelationPoint R) : Real)⁻¹ := rfl

/-- Restriction of a tuple to a finite coordinate block. -/
def relationLeftRestriction [Fintype I] [DecidableEq I]
    (S : Finset I) (x : I -> Omega) : {i : I // i ∈ S} -> Omega :=
  fun i => x i.1

/-- Restriction of a tuple to the complement of a finite coordinate block. -/
def relationRightRestriction [Fintype I] [DecidableEq I]
    (S : Finset I) (x : I -> Omega) : {i : I // i ∉ S} -> Omega :=
  fun i => x i.1

/-- Left block values that are realized by a point of the relation. -/
def RelationLeftProjection [Fintype I] [DecidableEq I]
    (R : (I -> Omega) -> Prop) (S : Finset I) :=
  {u : {i : I // i ∈ S} -> Omega //
    exists x : RelationPoint R, relationLeftRestriction S x.1 = u}

/-- Right block values that are realized by a point of the relation. -/
def RelationRightProjection [Fintype I] [DecidableEq I]
    (R : (I -> Omega) -> Prop) (S : Finset I) :=
  {u : {i : I // i ∉ S} -> Omega //
    exists x : RelationPoint R, relationRightRestriction S x.1 = u}

noncomputable instance relationLeftProjectionFintype
    [Fintype I] [DecidableEq I] [Fintype Omega]
    (R : (I -> Omega) -> Prop) (S : Finset I) :
    Fintype (RelationLeftProjection R S) := by
  unfold RelationLeftProjection
  exact Fintype.ofFinite _

noncomputable instance relationRightProjectionFintype
    [Fintype I] [DecidableEq I] [Fintype Omega]
    (R : (I -> Omega) -> Prop) (S : Finset I) :
    Fintype (RelationRightProjection R S) := by
  unfold RelationRightProjection
  exact Fintype.ofFinite _

/-- The two realized projections of one relation point. -/
def relationSplitMap [Fintype I] [DecidableEq I]
    (R : (I -> Omega) -> Prop) (S : Finset I) (x : RelationPoint R) :
    RelationLeftProjection R S × RelationRightProjection R S :=
  (⟨relationLeftRestriction S x.1, x, rfl⟩,
    ⟨relationRightRestriction S x.1, x, rfl⟩)

/-- The joint law of the two realized coordinate blocks of a uniform relation point. -/
def relationSplitMass [Fintype I] [DecidableEq I] [Fintype Omega]
    (R : (I -> Omega) -> Prop) [DecidablePred R] [Nonempty (RelationPoint R)]
    (S : Finset I) :
    FiniteProbabilityMass
      (RelationLeftProjection R S × RelationRightProjection R S) :=
  by
    classical
    exact pushForward (relationPointMass R) (relationSplitMap R S)

/-- An atom contributes its full mass to the weight of its pushforward image. -/
theorem weight_le_pushForward_weight_image
    [Fintype X] [Fintype Y] [DecidableEq Y]
    (P : FiniteProbabilityMass X) (phi : X -> Y) (x : X) :
    P.weight x <= (pushForward P phi).weight (phi x) := by
  classical
  change P.weight x <=
    ∑ y : X, if phi y = phi x then P.weight y else 0
  have hsingle := Finset.single_le_sum
    (s := (Finset.univ : Finset X))
    (f := fun y : X => if phi y = phi x then P.weight y else 0)
    (fun y _hy => by
      by_cases h : phi y = phi x
      · simp [h, P.nonneg y]
      · simp [h])
    (Finset.mem_univ x)
  simpa using hsingle

/-- Every relation point gives a positive edge in its split joint law. -/
theorem relationSplitMass_map_weight_pos
    [Fintype I] [DecidableEq I] [Fintype Omega]
    (R : (I -> Omega) -> Prop) [DecidablePred R] [Nonempty (RelationPoint R)]
    (S : Finset I) (x : RelationPoint R) :
    0 < (relationSplitMass R S).weight (relationSplitMap R S x) := by
  classical
  have hcard : (0 : Real) < Fintype.card (RelationPoint R) := by
    exact_mod_cast Fintype.card_pos
  exact lt_of_lt_of_le (by simpa using inv_pos.mpr hcard)
    (weight_le_pushForward_weight_image
      (relationPointMass R) (relationSplitMap R S) x)

/-- Every realized left projection has positive marginal mass. -/
theorem relationSplitMass_leftMarginal_weight_pos
    [Fintype I] [DecidableEq I] [Fintype Omega]
    (R : (I -> Omega) -> Prop) [DecidablePred R] [Nonempty (RelationPoint R)]
    (S : Finset I) (u : RelationLeftProjection R S) :
    0 < (marginalLeft (relationSplitMass R S)).weight u := by
  classical
  rcases u.property with ⟨x, hx⟩
  let v : RelationRightProjection R S :=
    ⟨relationRightRestriction S x.1, x, rfl⟩
  have hmap : relationSplitMap R S x = (u, v) := by
    apply Prod.ext
    · apply Subtype.ext
      exact hx
    · rfl
  have hpos : 0 < (relationSplitMass R S).weight (u, v) := by
    rw [← hmap]
    exact relationSplitMass_map_weight_pos R S x
  have hle :
      (relationSplitMass R S).weight (u, v) <=
        ∑ w : RelationRightProjection R S,
          (relationSplitMass R S).weight (u, w) :=
    Finset.single_le_sum
      (fun w _hw => (relationSplitMass R S).nonneg (u, w))
      (Finset.mem_univ v)
  simpa [marginalLeft] using hpos.trans_le hle

/-- Every realized right projection has positive marginal mass. -/
theorem relationSplitMass_rightMarginal_weight_pos
    [Fintype I] [DecidableEq I] [Fintype Omega]
    (R : (I -> Omega) -> Prop) [DecidablePred R] [Nonempty (RelationPoint R)]
    (S : Finset I) (v : RelationRightProjection R S) :
    0 < (marginalRight (relationSplitMass R S)).weight v := by
  classical
  rcases v.property with ⟨x, hx⟩
  let u : RelationLeftProjection R S :=
    ⟨relationLeftRestriction S x.1, x, rfl⟩
  have hmap : relationSplitMap R S x = (u, v) := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact hx
  have hpos : 0 < (relationSplitMass R S).weight (u, v) := by
    rw [← hmap]
    exact relationSplitMass_map_weight_pos R S x
  have hle :
      (relationSplitMass R S).weight (u, v) <=
        ∑ w : RelationLeftProjection R S,
          (relationSplitMass R S).weight (w, v) :=
    Finset.single_le_sum
      (fun w _hw => (relationSplitMass R S).nonneg (w, v))
      (Finset.mem_univ u)
  simpa [marginalRight] using hpos.trans_le hle

/-- Two relation points differ in at most one coordinate. -/
def relationCoordinateAdjacent [Fintype I]
    (R : (I -> Omega) -> Prop) (x y : RelationPoint R) : Prop :=
  exists i : I, forall j : I, j ≠ i -> x.1 j = y.1 j

/-- Mossel's connectedness condition for a finite relation: any two points of the relation are
joined by a path of relation points in which consecutive points differ in at most one
coordinate. -/
def relationCoordinateConnected [Fintype I]
    (R : (I -> Omega) -> Prop) : Prop :=
  forall x y : RelationPoint R,
    Relation.ReflTransGen (relationCoordinateAdjacent R) x y

/-- A one-coordinate relation step fixes one side of every coordinate split. -/
theorem relationCoordinateAdjacent_split
    [Fintype I] [DecidableEq I]
    (R : (I -> Omega) -> Prop) (S : Finset I)
    {x y : RelationPoint R} (hxy : relationCoordinateAdjacent R x y) :
    relationLeftRestriction S x.1 = relationLeftRestriction S y.1 ∨
      relationRightRestriction S x.1 = relationRightRestriction S y.1 := by
  rcases hxy with ⟨i, hi⟩
  by_cases hiS : i ∈ S
  · right
    funext j
    apply hi j.1
    intro hji
    subst i
    exact j.property hiS
  · left
    funext j
    apply hi j.1
    intro hji
    subst i
    exact hiS j.property

/-- The two projections of a relation point form a positive support edge. -/
theorem relationSplitMap_supportEdge
    [Fintype I] [DecidableEq I] [Fintype Omega]
    (R : (I -> Omega) -> Prop) [DecidablePred R] [Nonempty (RelationPoint R)]
    (S : Finset I) (x : RelationPoint R) :
    bipartiteSupportEdge (relationSplitMass R S)
      (Sum.inl (relationSplitMap R S x).1)
      (Sum.inr (relationSplitMap R S x).2) :=
  relationSplitMass_map_weight_pos R S x

/-- The reverse orientation of the support edge supplied by a relation point. -/
theorem relationSplitMap_supportEdge_reverse
    [Fintype I] [DecidableEq I] [Fintype Omega]
    (R : (I -> Omega) -> Prop) [DecidablePred R] [Nonempty (RelationPoint R)]
    (S : Finset I) (x : RelationPoint R) :
    bipartiteSupportEdge (relationSplitMass R S)
      (Sum.inr (relationSplitMap R S x).2)
      (Sum.inl (relationSplitMap R S x).1) :=
  relationSplitMass_map_weight_pos R S x

/-- One relation step induces a path between its two left split vertices. -/
theorem relationCoordinateAdjacent_leftSupportPath
    [Fintype I] [DecidableEq I] [Fintype Omega]
    (R : (I -> Omega) -> Prop) [DecidablePred R] [Nonempty (RelationPoint R)]
    (S : Finset I) {x y : RelationPoint R}
    (hxy : relationCoordinateAdjacent R x y) :
    Relation.ReflTransGen (bipartiteSupportEdge (relationSplitMass R S))
      (Sum.inl (relationSplitMap R S x).1)
      (Sum.inl (relationSplitMap R S y).1) := by
  rcases relationCoordinateAdjacent_split R S hxy with hleft | hright
  · have hmapLeft :
        (relationSplitMap R S x).1 = (relationSplitMap R S y).1 := by
      apply Subtype.ext
      exact hleft
    rw [hmapLeft]
  · have hmapRight :
        (relationSplitMap R S x).2 = (relationSplitMap R S y).2 := by
      apply Subtype.ext
      exact hright
    exact
      (Relation.ReflTransGen.single
        (relationSplitMap_supportEdge R S x)).tail
        (by
          rw [hmapRight]
          exact relationSplitMap_supportEdge_reverse R S y)

/-- A coordinate path induces a path between the corresponding left vertices. -/
theorem relationCoordinatePath_leftSupportPath
    [Fintype I] [DecidableEq I] [Fintype Omega]
    (R : (I -> Omega) -> Prop) [DecidablePred R] [Nonempty (RelationPoint R)]
    (S : Finset I) {x y : RelationPoint R}
    (hxy : Relation.ReflTransGen (relationCoordinateAdjacent R) x y) :
    Relation.ReflTransGen (bipartiteSupportEdge (relationSplitMass R S))
      (Sum.inl (relationSplitMap R S x).1)
      (Sum.inl (relationSplitMap R S y).1) := by
  exact hxy.lift'
    (fun z : RelationPoint R => Sum.inl (relationSplitMap R S z).1)
    (fun _ _ h => relationCoordinateAdjacent_leftSupportPath R S h)

/-- Coordinate connectedness of a relation makes every split support graph connected. -/
theorem relationSplit_bipartiteSupportGraphConnected_of_coordinateConnected
    [Fintype I] [DecidableEq I] [Fintype Omega]
    (R : (I -> Omega) -> Prop) [DecidablePred R] [Nonempty (RelationPoint R)]
    (S : Finset I) (hconnected : relationCoordinateConnected R) :
    bipartiteSupportGraphConnected (relationSplitMass R S) := by
  intro u v
  cases u with
  | inl u =>
      rcases u.property with ⟨x, hx⟩
      have hxLeft : (relationSplitMap R S x).1 = u := by
        apply Subtype.ext
        exact hx
      cases v with
      | inl v =>
          rcases v.property with ⟨y, hy⟩
          have hyLeft : (relationSplitMap R S y).1 = v := by
            apply Subtype.ext
            exact hy
          rw [← hxLeft, ← hyLeft]
          exact relationCoordinatePath_leftSupportPath R S (hconnected x y)
      | inr v =>
          rcases v.property with ⟨y, hy⟩
          have hyRight : (relationSplitMap R S y).2 = v := by
            apply Subtype.ext
            exact hy
          rw [← hxLeft, ← hyRight]
          exact
            (relationCoordinatePath_leftSupportPath R S (hconnected x y)).tail
              (relationSplitMap_supportEdge R S y)
  | inr u =>
      rcases u.property with ⟨x, hx⟩
      have hxRight : (relationSplitMap R S x).2 = u := by
        apply Subtype.ext
        exact hx
      cases v with
      | inl v =>
          rcases v.property with ⟨y, hy⟩
          have hyLeft : (relationSplitMap R S y).1 = v := by
            apply Subtype.ext
            exact hy
          rw [← hxRight, ← hyLeft]
          exact
            (Relation.ReflTransGen.single
              (relationSplitMap_supportEdge_reverse R S x)).trans
              (relationCoordinatePath_leftSupportPath R S (hconnected x y))
      | inr v =>
          rcases v.property with ⟨y, hy⟩
          have hyRight : (relationSplitMap R S y).2 = v := by
            apply Subtype.ext
            exact hy
          rw [← hxRight, ← hyRight]
          exact
            ((Relation.ReflTransGen.single
              (relationSplitMap_supportEdge_reverse R S x)).trans
              (relationCoordinatePath_leftSupportPath R S (hconnected x y))).tail
              (relationSplitMap_supportEdge R S y)

/-- Every nonzero split atom has at least the mass of one uniform relation point. -/
theorem relationSplitMass_nonzeroAtomMassAtLeast
    [Fintype I] [DecidableEq I] [Fintype Omega]
    (R : (I -> Omega) -> Prop) [DecidablePred R] [Nonempty (RelationPoint R)]
    (S : Finset I) :
    nonzeroAtomMassAtLeast (relationSplitMass R S)
      (Fintype.card (RelationPoint R) : Real)⁻¹ := by
  classical
  intro z hz
  let alpha : Real := (Fintype.card (RelationPoint R) : Real)⁻¹
  have halpha : 0 <= alpha := by
    dsimp [alpha]
    positivity
  have hweight :
      (relationSplitMass R S).weight z =
        ∑ x : RelationPoint R,
          if relationSplitMap R S x = z then alpha else 0 := by
    rfl
  have hterm : forall x : RelationPoint R,
      0 <= if relationSplitMap R S x = z then alpha else 0 := by
    intro x
    split_ifs <;> positivity
  have hpos : 0 <
      ∑ x : RelationPoint R,
        if relationSplitMap R S x = z then alpha else 0 := by
    rw [← hweight]
    exact lt_of_le_of_ne ((relationSplitMass R S).nonneg z) (Ne.symm hz)
  rcases (Finset.sum_pos_iff_of_nonneg
      (fun x _hx => hterm x)).mp hpos with ⟨x, _hx, hxpos⟩
  have hxmap : relationSplitMap R S x = z := by
    by_contra hne
    simp [hne] at hxpos
  have hsingle :
      (if relationSplitMap R S x = z then alpha else 0) <=
        ∑ y : RelationPoint R,
          if relationSplitMap R S y = z then alpha else 0 :=
    Finset.single_le_sum
      (fun y _hy => hterm y)
      (Finset.mem_univ x)
  rw [hweight]
  simpa [hxmap, alpha] using hsingle

/-- The explicit relation-cardinality correlation parameter lies in `[0, 1)`. -/
theorem relationSplitCorrelationParameter_nonneg_lt_one
    [Fintype I] [DecidableEq I] [Fintype Omega]
    (R : (I -> Omega) -> Prop) [DecidablePred R] [Nonempty (RelationPoint R)]
    (S : Finset I) :
    0 <= 1 - (Fintype.card (RelationPoint R) : Real)⁻¹ ^ (2 : Nat) / 2 ∧
      1 - (Fintype.card (RelationPoint R) : Real)⁻¹ ^ (2 : Nat) / 2 < 1 := by
  let alpha : Real := (Fintype.card (RelationPoint R) : Real)⁻¹
  have hcard : (0 : Real) < Fintype.card (RelationPoint R) := by
    exact_mod_cast Fintype.card_pos
  have halpha : 0 < alpha := inv_pos.mpr hcard
  constructor
  · simpa [alpha] using
      one_sub_atomSqDivTwo_nonneg_of_nonzeroAtomMassAtLeast
        halpha.le (relationSplitMass_nonzeroAtomMassAtLeast R S)
  · have hsquare : 0 < alpha ^ (2 : Nat) := pow_pos halpha _
    dsimp [alpha] at hsquare ⊢
    nlinarith

/--
The Cheeger step in the proof of Mossel's Theorem 1.7: for a nonempty coordinate-connected finite
relation `R` and every split `S` of the coordinates, the uniform law on `R` has maximal
correlation between the two blocks at most `1 - |R|^(-2) / 2`.
-/
theorem relationSplit_maxCorrelationAtMost_of_coordinateConnected
    [Fintype I] [DecidableEq I] [Fintype Omega]
    (R : (I -> Omega) -> Prop) [DecidablePred R] [Nonempty (RelationPoint R)]
    (S : Finset I) (hconnected : relationCoordinateConnected R) :
    maxCorrelationAtMost (relationSplitMass R S)
      (1 - (Fintype.card (RelationPoint R) : Real)⁻¹ ^ (2 : Nat) / 2) := by
  classical
  let alpha : Real := (Fintype.card (RelationPoint R) : Real)⁻¹
  have hcard : (0 : Real) < Fintype.card (RelationPoint R) := by
    exact_mod_cast Fintype.card_pos
  have halpha : 0 < alpha := by
    exact inv_pos.mpr hcard
  apply maxCorrelationAtMost_of_atomBound_graphConnected
    (relationSplitMass R S)
    (fun u => ne_of_gt (relationSplitMass_leftMarginal_weight_pos R S u))
    (fun v => ne_of_gt (relationSplitMass_rightMarginal_weight_pos R S v))
    halpha.le
    (by simpa [alpha] using relationSplitMass_nonzeroAtomMassAtLeast R S)
  simpa using
    relationSplit_bipartiteSupportGraphConnected_of_coordinateConnected
      R S hconnected

/-- The ambient alphabet bound on the uniform mass of one relation point. -/
theorem relationAmbientAtomLower_le_relationPointMass
    [Fintype I] [DecidableEq I] [Fintype Omega]
    (R : (I -> Omega) -> Prop) [DecidablePred R] [Nonempty (RelationPoint R)] :
    ((Fintype.card Omega : Real) ^ Fintype.card I)⁻¹ <=
      (Fintype.card (RelationPoint R) : Real)⁻¹ := by
  have hcardNat :
      Fintype.card (RelationPoint R) <= Fintype.card (I -> Omega) := by
    exact Fintype.card_le_of_injective
      (fun x : RelationPoint R => x.1) Subtype.val_injective
  have hcardReal :
      (Fintype.card (RelationPoint R) : Real) <=
        (Fintype.card Omega : Real) ^ Fintype.card I := by
    exact_mod_cast (by simpa using hcardNat)
  have hrelation : (0 : Real) < Fintype.card (RelationPoint R) := by
    exact_mod_cast Fintype.card_pos
  have hambient : (0 : Real) <
      (Fintype.card Omega : Real) ^ Fintype.card I :=
    hrelation.trans_le hcardReal
  exact (inv_le_inv₀ hambient hrelation).2 hcardReal

/--
Alphabet-cardinality form of the connected-relation Cheeger step, as used in the quantitative
statement of Mossel's Theorem 1.7: every split has maximal correlation at most
`rho = 1 - (|Omega|^|I|)^(-2) / 2`, and `0 ≤ rho < 1`.
-/
theorem relationSplit_uniformMaxCorrelation_of_coordinateConnected
    [Fintype I] [DecidableEq I] [Fintype Omega]
    (R : (I -> Omega) -> Prop) [DecidablePred R] [Nonempty (RelationPoint R)]
    (S : Finset I) (hconnected : relationCoordinateConnected R) :
    let rho :=
      1 - ((Fintype.card Omega : Real) ^ Fintype.card I)⁻¹ ^ (2 : Nat) / 2
    maxCorrelationAtMost (relationSplitMass R S) rho ∧ 0 <= rho ∧ rho < 1 := by
  let alphaRelation : Real :=
    (Fintype.card (RelationPoint R) : Real)⁻¹
  let alphaAmbient : Real :=
    ((Fintype.card Omega : Real) ^ Fintype.card I)⁻¹
  have hrelation : 0 < alphaRelation := by
    dsimp [alphaRelation]
    have hcard : (0 : Real) < Fintype.card (RelationPoint R) := by
      exact_mod_cast Fintype.card_pos
    exact inv_pos.mpr hcard
  have halpha : alphaAmbient <= alphaRelation := by
    simpa [alphaAmbient, alphaRelation] using
      relationAmbientAtomLower_le_relationPointMass R
  have hambientDen : 0 < (Fintype.card Omega : Real) ^ Fintype.card I := by
    let x : RelationPoint R := Classical.choice inferInstance
    have hcard : 0 < Fintype.card (I -> Omega) :=
      Fintype.card_pos_iff.mpr ⟨x.1⟩
    exact_mod_cast (by simpa using hcard)
  have hambient : 0 < alphaAmbient := by
    exact inv_pos.mpr hambientDen
  have hsquare : alphaAmbient ^ (2 : Nat) <= alphaRelation ^ (2 : Nat) :=
    pow_le_pow_left₀ hambient.le halpha 2
  have hrho :
      1 - alphaRelation ^ (2 : Nat) / 2 <=
        1 - alphaAmbient ^ (2 : Nat) / 2 := by
    linarith
  have hmax :=
    maxCorrelationAtMost_mono
      (relationSplit_maxCorrelationAtMost_of_coordinateConnected R S hconnected)
      hrho
  have hrhoNonneg : 0 <= 1 - alphaAmbient ^ (2 : Nat) / 2 :=
    le_trans
      (relationSplitCorrelationParameter_nonneg_lt_one R S).1 hrho
  have hrhoLt : 1 - alphaAmbient ^ (2 : Nat) / 2 < 1 := by
    have hsquarePos : 0 < alphaAmbient ^ (2 : Nat) := pow_pos hambient _
    linarith
  change
    maxCorrelationAtMost (relationSplitMass R S)
        (1 - alphaAmbient ^ (2 : Nat) / 2) ∧
      0 <= 1 - alphaAmbient ^ (2 : Nat) / 2 ∧
      1 - alphaAmbient ^ (2 : Nat) / 2 < 1
  exact ⟨hmax, hrhoNonneg, hrhoLt⟩

end FiniteProbabilityMass

end

end Invariance.Mossel
