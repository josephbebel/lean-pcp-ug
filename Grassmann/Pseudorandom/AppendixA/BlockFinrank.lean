import Grassmann.Pseudorandom.AppendixA.SpanFinrank
import Grassmann.Pseudorandom.AppendixA.A1
import Grassmann.Pseudorandom.AppendixA.A2.SevenBlockFamilyA1Only
import Grassmann.Pseudorandom.FinePartition.Blocks

/-!
# Dimensions of the Appendix A block families

The normal forms of Lemmas A.1–A.3 (Appendix A) of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006), are bases of a subspace built from
independent blocks of vectors. This file computes the finrank of the span of each such family,
and of its coordinate projections, as the sum of the block sizes: the graph and three-block
families of Lemma A.1 (in `A × B`, with `B` the vertical axis), the seven-block family
`A₁ ∪ … ∪ A₇` of Lemma A.2 and its `A`, `Y`, `Z` projections, and the Lemma A.3 blocks of shape
`p_i + σ(q)` and `q_j + σ(p)` (written `(p, qNoise)` and `(pNoise, q)`, the `σ` term being the
*noise*) and their combinations with pure blocks `(p, 0)`, `(0, q)`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v w x y₁ y₂ y₃ y₄ y₅ y₆ y₇

namespace AppendixA1

variable {R : Type u} {A : Type v} {B : Type w} {ι : Type x} {κ : Type y₁}
variable [Ring R] [StrongRankCondition R]
variable [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]

/-- The first-projection graph-case Lemma A.1 family has dimension equal to its index size. -/
theorem finrank_span_fstGraph
    (C : Submodule R (A × B)) (hdis : Disjoint C (LinearMap.range (LinearMap.inr R A B)))
    [Fintype ι] (u : Basis ι R (productFstRange C)) :
    Module.finrank R
        (Submodule.span R (Set.range (fun i => productFstRangeGraphLift C hdis (u i)))) =
      Fintype.card ι := by
  rw [finrank_span_of_linearIndependent
    (fun i => productFstRangeGraphLift C hdis (u i))
    (fstGraph_linearIndependent C hdis u)]

/-- The second-projection graph-case Lemma A.1 family has dimension equal to its index size. -/
theorem finrank_span_sndGraph
    (C : Submodule R (A × B)) (hdis : Disjoint C (LinearMap.range (LinearMap.inl R A B)))
    [Fintype ι] (u : Basis ι R (productSndRange C)) :
    Module.finrank R
        (Submodule.span R
          (Set.range (fun i => productSndRangeReverseGraphLift C hdis (u i)))) =
      Fintype.card ι := by
  rw [finrank_span_of_linearIndependent
    (fun i => productSndRangeReverseGraphLift C hdis (u i))
    (sndGraph_linearIndependent C hdis u)]

/-- The vertical-plus-graph Lemma A.1 family has dimension equal to the two block sizes. -/
theorem finrank_span_verticalGraph
    [Fintype ι] [Fintype κ] (L : A →ₗ[R] B) (V : Submodule R B)
    (v : Basis κ R V) (u : Basis ι R A) :
    Module.finrank R
        (Submodule.span R (Set.range (verticalGraphFamily L V v u))) =
      Fintype.card κ + Fintype.card ι := by
  rw [finrank_span_of_linearIndependent
    (verticalGraphFamily L V v u)
    (verticalGraph_linearIndependent L V v u)]
  simp

/-- The full three-block Lemma A.1 family has dimension equal to its three block sizes. -/
theorem finrank_span_threeBlock
    {J : Type y₂} [Fintype ι] [Fintype κ] [Fintype J]
    (L : A →ₗ[R] B) (V : Submodule R B)
    (v : Basis κ R V) (a : J → A) (u : ι → A)
    (ha : ∀ j, L (a j) = 0)
    (hau : LinearIndependent R (Sum.elim a u)) :
    Module.finrank R
        (Submodule.span R (Set.range (threeBlockFamily L V v a u))) =
      Fintype.card κ + Fintype.card J + Fintype.card ι := by
  rw [finrank_span_of_linearIndependent
    (threeBlockFamily L V v a u)
    (threeBlock_linearIndependent L V v a u ha hau)]
  simp [Nat.add_assoc]

/-- The horizontal-plus-reverse-graph Lemma A.1 family has dimension equal to its two block
sizes. -/
theorem finrank_span_horizontalReverseGraph
    [Fintype ι] [Fintype κ] (L : B →ₗ[R] A) (U : Submodule R A)
    (u : Basis ι R U) (v : Basis κ R B) :
    Module.finrank R
        (Submodule.span R
          (Set.range (horizontalReverseGraphFamily L U u v))) =
      Fintype.card ι + Fintype.card κ := by
  rw [finrank_span_of_linearIndependent
    (horizontalReverseGraphFamily L U u v)
    (horizontalReverseGraph_linearIndependent L U u v)]
  simp

/-- The dual full three-block Lemma A.1 family has dimension equal to its three block sizes. -/
theorem finrank_span_reverseThreeBlock
    {J : Type y₂} [Fintype ι] [Fintype κ] [Fintype J]
    (L : B →ₗ[R] A) (U : Submodule R A)
    (u : Basis ι R U) (b : J → B) (v : κ → B)
    (hb : ∀ j, L (b j) = 0)
    (hbv : LinearIndependent R (Sum.elim b v)) :
    Module.finrank R
        (Submodule.span R (Set.range (reverseThreeBlockFamily L U u b v))) =
      Fintype.card ι + Fintype.card J + Fintype.card κ := by
  rw [finrank_span_of_linearIndependent
    (reverseThreeBlockFamily L U u b v)
    (reverseThreeBlock_linearIndependent L U u b v hb hbv)]
  simp [Nat.add_assoc]

end AppendixA1

section AppendixA2

variable {R : Type u} {A : Type v} {Y : Type w} {Z : Type x}
variable [Ring R] [StrongRankCondition R]
variable [AddCommGroup A] [AddCommGroup Y] [AddCommGroup Z]
variable [Module R A] [Module R Y] [Module R Z]

/-- The `A₁` through `A₄` block span has dimension equal to its four block sizes. -/
theorem finrank_span_AppendixA2.leftFamily
    {ι₁ : Type y₁} {ι₂ : Type y₂} {ι₃ : Type y₃} {ι₄ : Type y₄}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y)
    (hA : LinearIndependent R (AppendixA2.aFamily a₁ a₂ a₃ a₄)) :
    Module.finrank R
        (Submodule.span R
          (Set.range (AppendixA2.leftFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄))) =
      Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃ + Fintype.card ι₄ := by
  rw [finrank_span_of_linearIndependent
    (AppendixA2.leftFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄)
    (AppendixA2.leftFamily_linearIndependent a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ hA)]
  simp [Nat.add_assoc]

/-- The `A₅` through `A₇` tail span has dimension equal to its three block sizes. -/
theorem finrank_span_AppendixA2.tailFamily
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    [Fintype ι₅] [Fintype ι₆] [Fintype ι₇]
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    (hY : LinearIndependent R (Sum.elim y₅ y₆))
    (hZ : LinearIndependent R z₇) :
    Module.finrank R
        (Submodule.span R
          (Set.range (AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇))) =
      Fintype.card ι₅ + Fintype.card ι₆ + Fintype.card ι₇ := by
  rw [finrank_span_of_linearIndependent
    (AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇)
    (AppendixA2.tailFamily_linearIndependent (A := A) y₅ z₅ y₆ z₇ hY hZ)]
  simp [Nat.add_assoc]

/-- The full Lemma A.2 seven-block span has dimension equal to the total block size. -/
theorem finrank_span_AppendixA2.sevenBlockFamily_of_components
    {ι₁ : Type y₁} {ι₂ : Type y₂} {ι₃ : Type y₃} {ι₄ : Type y₄}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    [Fintype ι₅] [Fintype ι₆] [Fintype ι₇]
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y)
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    (hA : LinearIndependent R (AppendixA2.aFamily a₁ a₂ a₃ a₄))
    (hYall : LinearIndependent R (AppendixA2.yFamily y₁ y₂ y₅ y₆))
    (hZall : LinearIndependent R (AppendixA2.zFamily z₁ z₃ z₅ z₇)) :
    Module.finrank R
        (Submodule.span R
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇))) =
      Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃ + Fintype.card ι₄ +
        Fintype.card ι₅ + Fintype.card ι₆ + Fintype.card ι₇ := by
  rw [finrank_span_of_linearIndependent
    (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇)
    (AppendixA2.sevenBlockFamily_linearIndependent_of_components
      a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ hA hYall hZall)]
  simp [Nat.add_assoc]

/-- The `A` projection of the full Lemma A.2 seven-block span has the `A` block dimension. -/
theorem finrank_map_span_AppendixA2.sevenBlockFamily_threeWayA
    {ι₁ : Type y₁} {ι₂ : Type y₂} {ι₃ : Type y₃} {ι₄ : Type y₄}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y)
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    (hA : LinearIndependent R (AppendixA2.aFamily a₁ a₂ a₃ a₄)) :
    Module.finrank R
        ((Submodule.span R
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇))).map
          (threeWayA (R := R) (A := A) (Y := Y) (Z := Z))) =
      Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃ + Fintype.card ι₄ := by
  rw [map_span_AppendixA2.sevenBlockFamily_threeWayA]
  rw [finrank_span_of_linearIndependent (AppendixA2.aFamily a₁ a₂ a₃ a₄) hA]
  simp [Nat.add_assoc]

/--
If every `σ₄ i` lies in the span of the `y₁` and `y₅` blocks (the hypothesis on `σ₄` in
Lemma A.2) and `y₁/y₂/y₅/y₆` is linearly independent, the `Y` projection of the seven-block
span has finrank `|ι₁| + |ι₂| + |ι₅| + |ι₆|`.
-/
theorem finrank_map_span_AppendixA2.sevenBlockFamily_threeWayY_of_sigma_mem
    {ι₁ : Type y₁} {ι₂ : Type y₂} {ι₃ : Type y₃} {ι₄ : Type y₄}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₅] [Fintype ι₆]
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y)
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    (hσ : ∀ i,
      σ₄ i ∈ Submodule.span R (Set.range (Sum.elim y₁ y₅)))
    (hY : LinearIndependent R (AppendixA2.yFamily y₁ y₂ y₅ y₆)) :
    Module.finrank R
        ((Submodule.span R
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇))).map
          (threeWayY (R := R) (A := A) (Y := Y) (Z := Z))) =
      Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₅ + Fintype.card ι₆ := by
  rw [map_span_AppendixA2.sevenBlockFamily_threeWayY_of_sigma_mem
    a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ hσ]
  rw [finrank_span_of_linearIndependent (AppendixA2.yFamily y₁ y₂ y₅ y₆) hY]
  simp [Nat.add_assoc]

/-- The `Z` projection of the full Lemma A.2 seven-block span has the `Z` block dimension. -/
theorem finrank_map_span_AppendixA2.sevenBlockFamily_threeWayZ
    {ι₁ : Type y₁} {ι₂ : Type y₂} {ι₃ : Type y₃} {ι₄ : Type y₄}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    [Fintype ι₁] [Fintype ι₃] [Fintype ι₅] [Fintype ι₇]
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y)
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    (hZ : LinearIndependent R (AppendixA2.zFamily z₁ z₃ z₅ z₇)) :
    Module.finrank R
        ((Submodule.span R
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇))).map
          (threeWayZ (R := R) (A := A) (Y := Y) (Z := Z))) =
      Fintype.card ι₁ + Fintype.card ι₃ + Fintype.card ι₅ + Fintype.card ι₇ := by
  rw [map_span_AppendixA2.sevenBlockFamily_threeWayZ]
  rw [finrank_span_of_linearIndependent (AppendixA2.zFamily z₁ z₃ z₅ z₇) hZ]
  simp [Nat.add_assoc]

end AppendixA2

namespace FinePartition

variable {R : Type u} {P : Type v} {Q : Type w}
variable [Ring R] [StrongRankCondition R]
variable [AddCommGroup P] [AddCommGroup Q]
variable [Module R P] [Module R Q]

/-- The span of the block `(p i, qNoise i)` has finrank `|ι|` when `p` is linearly independent. -/
theorem finrank_span_leftNoiseFamily
    {ι : Type x} [Fintype ι] (p : ι → P) (qNoise : ι → Q)
    (hp : LinearIndependent R p) :
    Module.finrank R
        (Submodule.span R (Set.range (leftNoiseFamily p qNoise))) =
      Fintype.card ι := by
  rw [finrank_span_of_linearIndependent
    (leftNoiseFamily p qNoise)
    (leftNoiseFamily_linearIndependent p qNoise hp)]

/-- The first projection of the span of `(p i, qNoise i)` has finrank `|ι|` when `p` is linearly
independent. -/
theorem finrank_map_span_leftNoiseFamily_fst
    {ι : Type x} [Fintype ι] (p : ι → P) (qNoise : ι → Q)
    (hp : LinearIndependent R p) :
    Module.finrank R
        ((Submodule.span R (Set.range (leftNoiseFamily p qNoise))).map
          (LinearMap.fst R P Q)) =
      Fintype.card ι := by
  rw [map_span_leftNoiseFamily_fst]
  rw [finrank_span_of_linearIndependent p hp]

/-- The span of the block `(pNoise k, q k)` has finrank `|κ|` when `q` is linearly independent. -/
theorem finrank_span_rightNoiseFamily
    {κ : Type y₁} [Fintype κ] (pNoise : κ → P) (q : κ → Q)
    (hq : LinearIndependent R q) :
    Module.finrank R
        (Submodule.span R (Set.range (rightNoiseFamily pNoise q))) =
      Fintype.card κ := by
  rw [finrank_span_of_linearIndependent
    (rightNoiseFamily pNoise q)
    (rightNoiseFamily_linearIndependent pNoise q hq)]

/-- The second projection of the span of `(pNoise k, q k)` has finrank `|κ|` when `q` is linearly
independent. -/
theorem finrank_map_span_rightNoiseFamily_snd
    {κ : Type y₁} [Fintype κ] (pNoise : κ → P) (q : κ → Q)
    (hq : LinearIndependent R q) :
    Module.finrank R
        ((Submodule.span R (Set.range (rightNoiseFamily pNoise q))).map
          (LinearMap.snd R P Q)) =
      Fintype.card κ := by
  rw [map_span_rightNoiseFamily_snd]
  rw [finrank_span_of_linearIndependent q hq]

/-- The span of the blocks `(p i, qNoise i)` and `(0, q k)` has finrank `|ι| + |κ|` when `p` and `q`
are linearly independent. -/
theorem finrank_span_leftNoiseRightPureFamily
    {ι : Type x} {κ : Type y₁} [Fintype ι] [Fintype κ]
    (p : ι → P) (qNoise : ι → Q) (q : κ → Q)
    (hp : LinearIndependent R p) (hq : LinearIndependent R q) :
    Module.finrank R
        (Submodule.span R (Set.range (leftNoiseRightPureFamily p qNoise q))) =
      Fintype.card ι + Fintype.card κ := by
  rw [finrank_span_of_linearIndependent
    (leftNoiseRightPureFamily p qNoise q)
    (leftNoiseRightPureFamily_linearIndependent p qNoise q hp hq)]
  simp

/--
The first projection of the span of `(p i, qNoise i)` and `(0, q k)` has finrank `|ι|` when `p` is
linearly independent.
-/
theorem finrank_map_span_leftNoiseRightPureFamily_fst
    {ι : Type x} {κ : Type y₁} [Fintype ι]
    (p : ι → P) (qNoise : ι → Q) (q : κ → Q)
    (hp : LinearIndependent R p) :
    Module.finrank R
        ((Submodule.span R
          (Set.range (leftNoiseRightPureFamily p qNoise q))).map
          (LinearMap.fst R P Q)) =
      Fintype.card ι := by
  rw [map_span_leftNoiseRightPureFamily_fst]
  rw [finrank_span_of_linearIndependent p hp]

/--
The second projection of the span of `(p i, qNoise i)` and `(0, q k)` has finrank `|ι| + |κ|`
when `qNoise/q` is linearly independent.
-/
theorem finrank_map_span_leftNoiseRightPureFamily_snd
    {ι : Type x} {κ : Type y₁} [Fintype ι] [Fintype κ]
    (p : ι → P) (qNoise : ι → Q) (q : κ → Q)
    (hQ : LinearIndependent R (Sum.elim qNoise q)) :
    Module.finrank R
        ((Submodule.span R
          (Set.range (leftNoiseRightPureFamily p qNoise q))).map
          (LinearMap.snd R P Q)) =
      Fintype.card ι + Fintype.card κ := by
  rw [map_span_leftNoiseRightPureFamily_snd]
  rw [finrank_span_of_linearIndependent (Sum.elim qNoise q) hQ]
  simp

/-- The span of the blocks `(p i, 0)` and `(pNoise k, q k)` has finrank `|ι| + |κ|` when `p` and `q`
are linearly independent. -/
theorem finrank_span_leftPureRightNoiseFamily
    {ι : Type x} {κ : Type y₁} [Fintype ι] [Fintype κ]
    (p : ι → P) (pNoise : κ → P) (q : κ → Q)
    (hp : LinearIndependent R p) (hq : LinearIndependent R q) :
    Module.finrank R
        (Submodule.span R (Set.range (leftPureRightNoiseFamily p pNoise q))) =
      Fintype.card ι + Fintype.card κ := by
  rw [finrank_span_of_linearIndependent
    (leftPureRightNoiseFamily p pNoise q)
    (leftPureRightNoiseFamily_linearIndependent p pNoise q hp hq)]
  simp

/--
The first projection of the span of `(p i, 0)` and `(pNoise k, q k)` has finrank `|ι| + |κ|` when
`p/pNoise` is linearly independent.
-/
theorem finrank_map_span_leftPureRightNoiseFamily_fst
    {ι : Type x} {κ : Type y₁} [Fintype ι] [Fintype κ]
    (p : ι → P) (pNoise : κ → P) (q : κ → Q)
    (hP : LinearIndependent R (Sum.elim p pNoise)) :
    Module.finrank R
        ((Submodule.span R
          (Set.range (leftPureRightNoiseFamily p pNoise q))).map
          (LinearMap.fst R P Q)) =
      Fintype.card ι + Fintype.card κ := by
  rw [map_span_leftPureRightNoiseFamily_fst]
  rw [finrank_span_of_linearIndependent (Sum.elim p pNoise) hP]
  simp

/--
The second projection of the span of `(p i, 0)` and `(pNoise k, q k)` has finrank `|κ|` when `q` is
linearly independent.
-/
theorem finrank_map_span_leftPureRightNoiseFamily_snd
    {ι : Type x} {κ : Type y₁} [Fintype κ]
    (p : ι → P) (pNoise : κ → P) (q : κ → Q)
    (hq : LinearIndependent R q) :
    Module.finrank R
        ((Submodule.span R
          (Set.range (leftPureRightNoiseFamily p pNoise q))).map
          (LinearMap.snd R P Q)) =
      Fintype.card κ := by
  rw [map_span_leftPureRightNoiseFamily_snd]
  rw [finrank_span_of_linearIndependent q hq]

end FinePartition

end Grassmann.Pseudorandom
