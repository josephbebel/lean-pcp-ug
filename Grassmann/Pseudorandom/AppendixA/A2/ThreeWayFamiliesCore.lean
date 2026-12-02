import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Grassmann.Pseudorandom.AppendixA.SpanFinrank
import Grassmann.Pseudorandom.AppendixA.ProductDimension

/-!
# Appendix A.2: three-way products and the seven-block family

Definitions and first lemmas for Appendix A.2 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006): span congruences for two-block
`Sum.elim` families, the three-way product `A × Y × Z` with its coordinate projections, the
block families `A₁, …, A₇` of the lemma (vectors `(a, y, z)`, `(a, y, 0)`, `(a, 0, z)`,
`(a, σ, 0)`, `(0, y, z)`, `(0, y, 0)`, `(0, 0, z)`), the seven-block family they form, and the
spans of its projections to `A` and to `Y × Z`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

universe u v w x y₁ y₂ y₃ y₄ y₅ y₆ y₇

variable {R : Type u} {A : Type v} {Y : Type w} {Z : Type x}
variable [Ring R] [AddCommGroup A] [AddCommGroup Y] [AddCommGroup Z]
variable [Module R A] [Module R Y] [Module R Z]

theorem sup_span_range_eq_of_forall_sub_mem
    {K : Type u} {E : Type v} {ι : Type w}
    [Ring K] [AddCommGroup E] [Module K E]
    (T : Submodule K E) (f g : ι → E)
    (h : ∀ i, f i - g i ∈ T) :
    T ⊔ Submodule.span K (Set.range f) =
      T ⊔ Submodule.span K (Set.range g) := by
  apply le_antisymm
  · apply sup_le
    · exact le_sup_left
    · rw [Submodule.span_le]
      rintro x ⟨i, rfl⟩
      have hx : f i = (f i - g i) + g i := by
        simp
      rw [hx]
      exact add_mem
        ((show T ≤ T ⊔ Submodule.span K (Set.range g) from le_sup_left) (h i))
        ((show Submodule.span K (Set.range g) ≤
            T ⊔ Submodule.span K (Set.range g) from le_sup_right)
          (Submodule.subset_span ⟨i, rfl⟩))
  · apply sup_le
    · exact le_sup_left
    · rw [Submodule.span_le]
      rintro x ⟨i, rfl⟩
      have hx : g i = -(f i - g i) + f i := by
        simp
      rw [hx]
      exact add_mem
        ((show T ≤ T ⊔ Submodule.span K (Set.range f) from le_sup_left) (T.neg_mem (h i)))
        ((show Submodule.span K (Set.range f) ≤
            T ⊔ Submodule.span K (Set.range f) from le_sup_right)
          (Submodule.subset_span ⟨i, rfl⟩))

/--
If the second block of a `Sum.elim` family is changed by vectors lying in the
span of the first block, the total span is unchanged.
-/
theorem span_sum_elim_tail_left_eq_of_forall_sub_mem
    {K : Type u} {E : Type v} {ι : Type w} {κ : Type x}
    [Ring K] [AddCommGroup E] [Module K E]
    (tail : κ → E) (f g : ι → E)
    (h : ∀ i, f i - g i ∈ Submodule.span K (Set.range tail)) :
    Submodule.span K (Set.range (Sum.elim tail f)) =
      Submodule.span K (Set.range (Sum.elim tail g)) := by
  calc
    Submodule.span K (Set.range (Sum.elim tail f)) =
        Submodule.span K (Set.range tail) ⊔ Submodule.span K (Set.range f) := by
          rw [Set.Sum.elim_range, Submodule.span_union]
    _ = Submodule.span K (Set.range tail) ⊔ Submodule.span K (Set.range g) :=
        sup_span_range_eq_of_forall_sub_mem
          (Submodule.span K (Set.range tail)) f g h
    _ = Submodule.span K (Set.range (Sum.elim tail g)) := by
          rw [Set.Sum.elim_range, Submodule.span_union]

/--
If the first block of a `Sum.elim` family is changed by vectors lying in the
span of the second block, the total span is unchanged.
-/
theorem span_sum_elim_tail_right_eq_of_forall_sub_mem
    {K : Type u} {E : Type v} {ι : Type w} {κ : Type x}
    [Ring K] [AddCommGroup E] [Module K E]
    (f g : ι → E) (tail : κ → E)
    (h : ∀ i, f i - g i ∈ Submodule.span K (Set.range tail)) :
    Submodule.span K (Set.range (Sum.elim f tail)) =
      Submodule.span K (Set.range (Sum.elim g tail)) := by
  calc
    Submodule.span K (Set.range (Sum.elim f tail)) =
        Submodule.span K (Set.range f) ⊔ Submodule.span K (Set.range tail) := by
          rw [Set.Sum.elim_range, Submodule.span_union]
    _ =
        Submodule.span K (Set.range tail) ⊔ Submodule.span K (Set.range f) := by
          rw [sup_comm]
    _ = Submodule.span K (Set.range tail) ⊔ Submodule.span K (Set.range g) :=
        sup_span_range_eq_of_forall_sub_mem
          (Submodule.span K (Set.range tail)) f g h
    _ = Submodule.span K (Set.range g) ⊔ Submodule.span K (Set.range tail) := by
          rw [sup_comm]
    _ = Submodule.span K (Set.range (Sum.elim g tail)) := by
          rw [Set.Sum.elim_range, Submodule.span_union]

/--
Combined replacement/order-change form: a left block can be replaced by a
congruent right block modulo the tail span, and the tail block may be moved
from the right side of `Sum.elim` to the left.
-/
theorem span_sum_elim_left_tail_eq_tail_right_of_forall_sub_mem
    {K : Type u} {E : Type v} {ι : Type w} {κ : Type x}
    [Ring K] [AddCommGroup E] [Module K E]
    (f g : ι → E) (tail : κ → E)
    (h : ∀ i, f i - g i ∈ Submodule.span K (Set.range tail)) :
    Submodule.span K (Set.range (Sum.elim f tail)) =
      Submodule.span K (Set.range (Sum.elim tail g)) := by
  calc
    Submodule.span K (Set.range (Sum.elim f tail)) =
        Submodule.span K (Set.range (Sum.elim g tail)) :=
          span_sum_elim_tail_right_eq_of_forall_sub_mem f g tail h
    _ = Submodule.span K (Set.range g) ⊔ Submodule.span K (Set.range tail) := by
          rw [Set.Sum.elim_range, Submodule.span_union]
    _ = Submodule.span K (Set.range tail) ⊔ Submodule.span K (Set.range g) := by
          rw [sup_comm]
    _ = Submodule.span K (Set.range (Sum.elim tail g)) := by
          rw [Set.Sum.elim_range, Submodule.span_union]

/-- The span of a two-block sum family is the supremum of the two block spans. -/
theorem span_sum_elim_eq_sup
    {K : Type u} {E : Type v} {ι : Type w} {κ : Type x}
    [Ring K] [AddCommGroup E] [Module K E]
    (left : ι → E) (right : κ → E) :
    Submodule.span K (Set.range (Sum.elim left right)) =
      Submodule.span K (Set.range left) ⊔ Submodule.span K (Set.range right) := by
  rw [Set.Sum.elim_range, Submodule.span_union]

/--
If the right block spans a chosen submodule and adjoining the left block gives
`W`, then the two-block family itself spans `W`.
-/
theorem span_sum_elim_eq_of_right_span_eq_of_sup_eq
    {K : Type u} {E : Type v} {ι : Type w} {κ : Type x}
    [Ring K] [AddCommGroup E] [Module K E]
    (left : ι → E) (right : κ → E) {C W : Submodule K E}
    (hright : Submodule.span K (Set.range right) = C)
    (hsup : Submodule.span K (Set.range left) ⊔ C = W) :
    Submodule.span K (Set.range (Sum.elim left right)) = W := by
  rw [span_sum_elim_eq_sup, hright, hsup]

/--
The span of four blocks is unchanged by moving the last block to the front. This converts the
order `A₄/(A₁/A₂/A₃)` in which the proof builds the blocks to the paper's order `A₁/A₂/A₃/A₄`.
-/
theorem span_fourBlockFamily_eq_rotated
    {K : Type u} {E : Type v}
    {ι₁ : Type y₁} {ι₂ : Type y₂} {ι₃ : Type y₃} {ι₄ : Type y₄}
    [Ring K] [AddCommGroup E] [Module K E]
    (f₁ : ι₁ → E) (f₂ : ι₂ → E) (f₃ : ι₃ → E) (f₄ : ι₄ → E) :
    Submodule.span K (Set.range (Sum.elim (Sum.elim (Sum.elim f₁ f₂) f₃) f₄)) =
      Submodule.span K
        (Set.range (Sum.elim f₄ (Sum.elim (Sum.elim f₁ f₂) f₃))) := by
  let paper : (((ι₁ ⊕ ι₂) ⊕ ι₃) ⊕ ι₄) → E :=
    Sum.elim (Sum.elim (Sum.elim f₁ f₂) f₃) f₄
  let rotated : ι₄ ⊕ ((ι₁ ⊕ ι₂) ⊕ ι₃) → E :=
    Sum.elim f₄ (Sum.elim (Sum.elim f₁ f₂) f₃)
  let e : (((ι₁ ⊕ ι₂) ⊕ ι₃) ⊕ ι₄) ≃
      (ι₄ ⊕ ((ι₁ ⊕ ι₂) ⊕ ι₃)) :=
    Equiv.sumComm (((ι₁ ⊕ ι₂) ⊕ ι₃)) ι₄
  have hfun : rotated ∘ e = paper := by
    funext s
    cases s with
    | inl s =>
        cases s with
        | inl s =>
            cases s <;> rfl
        | inr i =>
            rfl
    | inr i =>
        rfl
  have hrange : Set.range paper = Set.range rotated := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨e s, congrFun hfun s⟩
    · rintro ⟨s, rfl⟩
      have hs : rotated (e (e.symm s)) = paper (e.symm s) := by
        simpa [Function.comp_apply] using congrFun hfun (e.symm s)
      rw [e.apply_symm_apply] at hs
      exact ⟨e.symm s, hs.symm⟩
  rw [← hrange]

/--
If `tail` is linearly independent and the images of `g` in `E ⧸ span tail` are linearly
independent, then the combined family `Sum.elim tail g` is linearly independent.
-/
theorem linearIndependent_sum_elim_of_quotient_span
    {K : Type u} {E : Type v} {ι : Type w} {κ : Type x}
    [Ring K] [AddCommGroup E] [Module K E]
    (tail : κ → E) (g : ι → E)
    (htail : LinearIndependent K tail)
    (hg :
      LinearIndependent K
        ((Submodule.span K (Set.range tail)).mkQ ∘ g)) :
    LinearIndependent K (Sum.elim tail g) := by
  let T : Submodule K E := Submodule.span K (Set.range tail)
  let tailT : κ → T := fun i => ⟨tail i, Submodule.subset_span ⟨i, rfl⟩⟩
  have htailT : LinearIndependent K tailT := by
    apply LinearIndependent.of_comp T.subtype
    simpa [tailT, T, Function.comp_def] using htail
  have h :=
    LinearIndependent.sumElim_of_quotient
      (M' := T) htailT g (by simpa [T, Function.comp_def] using hg)
  simpa [tailT, T, Function.comp_def] using h

/--
Right-tail version of `linearIndependent_sum_elim_of_quotient_span`.
-/
theorem linearIndependent_sum_elim_of_quotient_span_right
    {K : Type u} {E : Type v} {ι : Type w} {κ : Type x}
    [Ring K] [AddCommGroup E] [Module K E]
    (tail : κ → E) (g : ι → E)
    (htail : LinearIndependent K tail)
    (hg :
      LinearIndependent K
        ((Submodule.span K (Set.range tail)).mkQ ∘ g)) :
    LinearIndependent K (Sum.elim g tail) := by
  have hleft : LinearIndependent K (Sum.elim tail g) :=
    linearIndependent_sum_elim_of_quotient_span tail g htail hg
  have hcomp :=
    hleft.comp (Equiv.sumComm ι κ) (Equiv.sumComm ι κ).injective
  have hfun :
      (Sum.elim tail g) ∘ (Equiv.sumComm ι κ) = Sum.elim g tail := by
    funext s
    cases s <;> rfl
  rw [hfun] at hcomp
  exact hcomp

/--
Membership in the span of a two-block `Sum.elim` family decomposes into a
left-span part plus a right-span remainder.
-/
theorem exists_left_sub_mem_span_right_of_mem_span_sum_elim
    {K : Type u} {E : Type v} {ι : Type w} {κ : Type x}
    [Ring K] [AddCommGroup E] [Module K E]
    (left : ι → E) (right : κ → E) {x : E}
    (hx : x ∈ Submodule.span K (Set.range (Sum.elim left right))) :
    ∃ y : E,
      y ∈ Submodule.span K (Set.range left) ∧
        x - y ∈ Submodule.span K (Set.range right) := by
  have hxSup :
      x ∈ Submodule.span K (Set.range left) ⊔
          Submodule.span K (Set.range right) := by
    rw [Set.Sum.elim_range, Submodule.span_union] at hx
    exact hx
  rcases Submodule.mem_sup.mp hxSup with ⟨y, hy, z, hz, hsum⟩
  refine ⟨y, hy, ?_⟩
  have hxzy : x - y = z := by
    rw [← hsum]
    abel
  rw [hxzy]
  exact hz

/-- The ambient three-way product used for Appendix Lemma A.2. -/
abbrev ThreeWayProduct (A Y Z : Type*) :=
  (A × Y) × Z

/-- Projection to the `A` coordinate in the three-way product. -/
def threeWayA :
    ThreeWayProduct A Y Z →ₗ[R] A :=
  (LinearMap.fst R A Y).comp (LinearMap.fst R (A × Y) Z)

/-- Projection to the `Y` coordinate in the three-way product. -/
def threeWayY :
    ThreeWayProduct A Y Z →ₗ[R] Y :=
  (LinearMap.snd R A Y).comp (LinearMap.fst R (A × Y) Z)

/-- Projection to the `Z` coordinate in the three-way product. -/
def threeWayZ :
    ThreeWayProduct A Y Z →ₗ[R] Z :=
  LinearMap.snd R (A × Y) Z

/-- Projection to the `Y,Z` tail coordinates in the three-way product. -/
def threeWayYZ :
    ThreeWayProduct A Y Z →ₗ[R] Y × Z :=
  (threeWayY (R := R) (A := A) (Y := Y) (Z := Z)).prod
    (threeWayZ (R := R) (A := A) (Y := Y) (Z := Z))

/-- The `Y,Z` projection image of a three-way submodule. -/
def threeWayYZImage (W : Submodule R (ThreeWayProduct A Y Z)) : Submodule R (Y × Z) :=
  W.map (threeWayYZ (R := R) (A := A) (Y := Y) (Z := Z))

/-- The `A` projection image of a three-way submodule. -/
def threeWayAImage (W : Submodule R (ThreeWayProduct A Y Z)) : Submodule R A :=
  W.map (threeWayA (R := R) (A := A) (Y := Y) (Z := Z))

/-- The zero-`A` part of a three-way submodule. -/
def threeWayAKernelPart (W : Submodule R (ThreeWayProduct A Y Z)) :
    Submodule R (ThreeWayProduct A Y Z) :=
  W ⊓ LinearMap.ker (threeWayA (R := R) (A := A) (Y := Y) (Z := Z))

/-- The `A` projection of a three-way submodule, with codomain restricted to its image. -/
def threeWayAToImage (W : Submodule R (ThreeWayProduct A Y Z)) :
    W →ₗ[R] threeWayAImage (R := R) (A := A) (Y := Y) (Z := Z) W :=
  ((threeWayA (R := R) (A := A) (Y := Y) (Z := Z)).comp W.subtype).codRestrict
    (threeWayAImage (R := R) (A := A) (Y := Y) (Z := Z) W)
    fun x => ⟨x, x.2, rfl⟩

@[simp] theorem threeWayAToImage_apply
    (W : Submodule R (ThreeWayProduct A Y Z)) (x : W) :
    ((threeWayAToImage (R := R) (A := A) (Y := Y) (Z := Z) W x :
        threeWayAImage (R := R) (A := A) (Y := Y) (Z := Z) W) : A) =
      threeWayA (R := R) (A := A) (Y := Y) (Z := Z) x :=
  rfl

/-- The blocks `A₁` to `A₄` of the Appendix A.2 family: the vectors `(a₁, y₁, z₁)`, `(a₂, y₂, 0)`,
`(a₃, 0, z₃)` and `(a₄, σ₄, 0)`. -/
def AppendixA2.leftFamily
    {ι₁ : Type y₁} {ι₂ : Type y₂} {ι₃ : Type y₃} {ι₄ : Type y₄}
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y) :
    (((ι₁ ⊕ ι₂) ⊕ ι₃) ⊕ ι₄) → ThreeWayProduct A Y Z :=
  Sum.elim
    (Sum.elim
      (Sum.elim
        (fun i => ((a₁ i, y₁ i), z₁ i))
        (fun i => ((a₂ i, y₂ i), 0)))
      (fun i => ((a₃ i, 0), z₃ i)))
    (fun i => ((a₄ i, σ₄ i), 0))

/-- The `A` coordinates `a₁, a₂, a₃, a₄` of the blocks `A₁` to `A₄`, as one family. -/
def AppendixA2.aFamily
    {ι₁ : Type y₁} {ι₂ : Type y₂} {ι₃ : Type y₃} {ι₄ : Type y₄}
    (a₁ : ι₁ → A) (a₂ : ι₂ → A) (a₃ : ι₃ → A) (a₄ : ι₄ → A) :
    (((ι₁ ⊕ ι₂) ⊕ ι₃) ⊕ ι₄) → A :=
  Sum.elim (Sum.elim (Sum.elim a₁ a₂) a₃) a₄

/--
The `A`-coordinate family `a₁/a₂/a₃/a₄` in the paper's order is linearly independent if it is
linearly independent in the order `a₄/(a₁/a₂/a₃)` in which the proof builds it.
-/
theorem AppendixA2.aFamily_linearIndependent_of_rotated
    {ι₁ : Type y₁} {ι₂ : Type y₂} {ι₃ : Type y₃} {ι₄ : Type y₄}
    (a₁ : ι₁ → A) (a₂ : ι₂ → A) (a₃ : ι₃ → A) (a₄ : ι₄ → A)
    (h :
      LinearIndependent R
        (Sum.elim a₄ (Sum.elim (Sum.elim a₁ a₂) a₃))) :
    LinearIndependent R (AppendixA2.aFamily a₁ a₂ a₃ a₄) := by
  let e : (((ι₁ ⊕ ι₂) ⊕ ι₃) ⊕ ι₄) ≃
      (ι₄ ⊕ ((ι₁ ⊕ ι₂) ⊕ ι₃)) :=
    Equiv.sumComm (((ι₁ ⊕ ι₂) ⊕ ι₃)) ι₄
  have hcomp := h.comp e e.injective
  have hfun :
      (Sum.elim a₄ (Sum.elim (Sum.elim a₁ a₂) a₃)) ∘ e =
        AppendixA2.aFamily a₁ a₂ a₃ a₄ := by
    funext s
    cases s with
    | inl s =>
        cases s with
        | inl s =>
            cases s <;> rfl
        | inr i =>
            rfl
    | inr i =>
        rfl
  rw [hfun] at hcomp
  exact hcomp

/-- The `Y`-coordinate family `y₁/y₂/y₅/y₆` of Appendix Lemma A.2. -/
def AppendixA2.yFamily
    {ι₁ : Type y₁} {ι₂ : Type y₂} {ι₅ : Type y₅} {ι₆ : Type y₆}
    (y₁ : ι₁ → Y) (y₂ : ι₂ → Y) (y₅ : ι₅ → Y) (y₆ : ι₆ → Y) :
    (((ι₁ ⊕ ι₂) ⊕ ι₅) ⊕ ι₆) → Y :=
  Sum.elim (Sum.elim (Sum.elim y₁ y₂) y₅) y₆

/-- The `Z`-coordinate family `z₁/z₃/z₅/z₇` of Appendix Lemma A.2. -/
def AppendixA2.zFamily
    {ι₁ : Type y₁} {ι₃ : Type y₃} {ι₅ : Type y₅} {ι₇ : Type y₇}
    (z₁ : ι₁ → Z) (z₃ : ι₃ → Z) (z₅ : ι₅ → Z) (z₇ : ι₇ → Z) :
    (((ι₁ ⊕ ι₃) ⊕ ι₅) ⊕ ι₇) → Z :=
  Sum.elim (Sum.elim (Sum.elim z₁ z₃) z₅) z₇

/-- The blocks `A₅` to `A₇` in `Y × Z` coordinates only: `(y₅, z₅)`, `(y₆, 0)` and `(0, z₇)`. -/
def AppendixA2.tailYZFamily
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z) :
    ((ι₅ ⊕ ι₆) ⊕ ι₇) → Y × Z :=
  Sum.elim
    (Sum.elim (fun i => (y₅ i, z₅ i)) (fun i => (y₆ i, 0)))
    (fun i => (0, z₇ i))

/-- The blocks `A₅` to `A₇` in `A × Y × Z`: `(0, y₅, z₅)`, `(0, y₆, 0)` and `(0, 0, z₇)`. -/
def AppendixA2.tailFamily
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z) :
    ((ι₅ ⊕ ι₆) ⊕ ι₇) → ThreeWayProduct A Y Z :=
  Sum.elim
    (Sum.elim (fun i => ((0, y₅ i), z₅ i)) (fun i => ((0, y₆ i), 0)))
    (fun i => ((0, 0), z₇ i))

/-- The seven-block index type used in Appendix Lemma A.2. -/
abbrev AppendixA2.SevenBlockIndex
    (ι₁ : Type y₁) (ι₂ : Type y₂) (ι₃ : Type y₃) (ι₄ : Type y₄)
    (ι₅ : Type y₅) (ι₆ : Type y₆) (ι₇ : Type y₇) :=
  ((((ι₁ ⊕ ι₂) ⊕ ι₃) ⊕ ι₄) ⊕ ((ι₅ ⊕ ι₆) ⊕ ι₇))

/-- The displayed seven-block index has cardinality equal to the sum of its blocks. -/
theorem AppendixA2.sevenBlockIndex_card
    (n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ) :
    Fintype.card
        (AppendixA2.SevenBlockIndex (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄)
          (Fin n₅) (Fin n₆) (Fin n₇)) =
      n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]
  simp
  omega

/-- The full seven-block family of Appendix Lemma A.2: `AppendixA2.leftFamily` (blocks `A₁` to
`A₄`) followed by `AppendixA2.tailFamily` (blocks `A₅` to `A₇`). -/
def AppendixA2.sevenBlockFamily
    {ι₁ : Type y₁} {ι₂ : Type y₂} {ι₃ : Type y₃} {ι₄ : Type y₄}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y)
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z) :
    ((((ι₁ ⊕ ι₂) ⊕ ι₃) ⊕ ι₄) ⊕ ((ι₅ ⊕ ι₆) ⊕ ι₇)) →
      ThreeWayProduct A Y Z :=
  Sum.elim
    (AppendixA2.leftFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄)
    (AppendixA2.tailFamily y₅ z₅ y₆ z₇)

/-- The `A` projection of the `A₁` through `A₄` span is exactly the `A` span. -/
theorem map_span_AppendixA2.leftFamily_threeWayA
    {ι₁ : Type y₁} {ι₂ : Type y₂} {ι₃ : Type y₃} {ι₄ : Type y₄}
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y) :
    (Submodule.span R
        (Set.range (AppendixA2.leftFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄))).map
        (threeWayA (R := R) (A := A) (Y := Y) (Z := Z)) =
      Submodule.span R (Set.range (AppendixA2.aFamily a₁ a₂ a₃ a₄)) := by
  rw [Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨v, ⟨s, rfl⟩, rfl⟩
    refine Submodule.subset_span ?_
    refine ⟨s, ?_⟩
    cases s with
    | inl s =>
        cases s with
        | inl s =>
            cases s <;> rfl
        | inr _ =>
            rfl
    | inr _ =>
        rfl
  · rw [Submodule.span_le]
    rintro x ⟨s, rfl⟩
    refine Submodule.subset_span ?_
    refine ⟨AppendixA2.leftFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ s, ⟨s, rfl⟩, ?_⟩
    cases s with
    | inl s =>
        cases s with
        | inl s =>
            cases s <;> rfl
        | inr _ =>
            rfl
    | inr _ =>
        rfl

/-- The `Y,Z` projection of the tail span is exactly the tail `Y × Z` span. -/
theorem map_span_AppendixA2.tailFamily_threeWayYZ
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z) :
    (Submodule.span R
        (Set.range (AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇))).map
        (threeWayYZ (R := R) (A := A) (Y := Y) (Z := Z)) =
      Submodule.span R (Set.range (AppendixA2.tailYZFamily y₅ z₅ y₆ z₇)) := by
  rw [Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨v, ⟨s, rfl⟩, rfl⟩
    refine Submodule.subset_span ?_
    refine ⟨s, ?_⟩
    cases s with
    | inl s =>
        cases s <;> rfl
    | inr _ =>
        rfl
  · rw [Submodule.span_le]
    rintro x ⟨s, rfl⟩
    refine Submodule.subset_span ?_
    refine ⟨AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇ s, ⟨s, rfl⟩, ?_⟩
    cases s with
    | inl s =>
        cases s <;> rfl
    | inr _ =>
        rfl


end Grassmann.Pseudorandom
