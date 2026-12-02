import PCP.DHK.SubspaceAgreement.LocalAffineDistance

/-!
# Agreement of local affine answers on intersecting subspaces

This file proves the algebraic part of the local agreement step in the Moshkovitz–Raz
subspace-agreement argument: if two affine local answers on two sampled affine subspaces agree on
more than a `1 / |K|` fraction of the intersection of the subspaces, then they agree at every
point of the intersection. The reason is that two distinct affine functionals on an affine
subspace over `K` agree on at most a `1 / |K|` fraction of it.
-/

namespace PCP.DHK

noncomputable section

namespace HadLintest

variable {K V View : Type*}

section LocalIntersection

variable [Field K] [Fintype K] [DecidableEq K]
variable [AddCommGroup V] [Module K V] [Fintype V] [Nonempty V]

variable (S : AffineSubspaceSampler K V View)

/-- A common point of two sampled affine subspaces, witnessing that their intersection is
nonempty. -/
structure AffineIntersectionWitness (view₁ view₂ : View) where
  point : V
  mem_left : point - S.base view₁ ∈ S.direction view₁
  mem_right : point - S.base view₂ ∈ S.direction view₂

namespace AffineIntersectionWitness
open Probability

variable {S}
variable {view₁ view₂ : View}
variable (I : AffineIntersectionWitness S view₁ view₂)

/-- Direction of the affine intersection: the intersection of the two directions. -/
def intersectionDirection (S : AffineSubspaceSampler K V View) (view₁ view₂ : View) :
    Submodule K V :=
  S.direction view₁ ⊓ S.direction view₂

/-- The affine intersection as an explicit coset. -/
abbrev Fiber : Type _ :=
  AffineCoset (K := K) I.point (intersectionDirection S view₁ view₂)

omit [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] in
/-- A point of the explicit intersection fiber belongs to the left sampled coset. -/
theorem fiber_mem_left (x : Fiber I) :
    x.1 - S.base view₁ ∈ S.direction view₁ := by
  have hxdir : x.1 - I.point ∈ intersectionDirection S view₁ view₂ := x.2
  have hxleft : x.1 - I.point ∈ S.direction view₁ := by
    exact (Submodule.mem_inf.mp hxdir).1
  have hdecomp :
      x.1 - S.base view₁ = (x.1 - I.point) + (I.point - S.base view₁) := by
    abel
  rw [hdecomp]
  exact Submodule.add_mem _ hxleft I.mem_left

omit [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] in
/-- A point of the explicit intersection fiber belongs to the right sampled coset. -/
theorem fiber_mem_right (x : Fiber I) :
    x.1 - S.base view₂ ∈ S.direction view₂ := by
  have hxdir : x.1 - I.point ∈ intersectionDirection S view₁ view₂ := x.2
  have hxright : x.1 - I.point ∈ S.direction view₂ := by
    exact (Submodule.mem_inf.mp hxdir).2
  have hdecomp :
      x.1 - S.base view₂ = (x.1 - I.point) + (I.point - S.base view₂) := by
    abel
  rw [hdecomp]
  exact Submodule.add_mem _ hxright I.mem_right

omit [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] in
/-- Any ambient point lying in both sampled cosets lies in the explicit intersection fiber. -/
def fiberOfMemBoth (x : V)
    (hx₁ : x - S.base view₁ ∈ S.direction view₁)
    (hx₂ : x - S.base view₂ ∈ S.direction view₂) : Fiber I where
  val := x
  property := by
    have hleft : x - I.point ∈ S.direction view₁ := by
      have hdecomp :
          x - I.point = (x - S.base view₁) - (I.point - S.base view₁) := by
        abel
      rw [hdecomp]
      exact Submodule.sub_mem _ hx₁ I.mem_left
    have hright : x - I.point ∈ S.direction view₂ := by
      have hdecomp :
          x - I.point = (x - S.base view₂) - (I.point - S.base view₂) := by
        abel
      rw [hdecomp]
      exact Submodule.sub_mem _ hx₂ I.mem_right
    exact Submodule.mem_inf.mpr ⟨hleft, hright⟩

variable (A : LocalAffineAnswers S)

/-- The value of the left local answer at the base point `I.point` of the intersection. -/
def leftConst : K :=
  A.const view₁ + A.linear view₁ ⟨I.point - S.base view₁, I.mem_left⟩

/-- The value of the right local answer at the base point `I.point` of the intersection. -/
def rightConst : K :=
  A.const view₂ + A.linear view₂ ⟨I.point - S.base view₂, I.mem_right⟩

/-- Inclusion of the intersection direction into the left sampled direction. -/
def leftDirectionInclusion :
    intersectionDirection S view₁ view₂ →ₗ[K] S.direction view₁ :=
  Submodule.inclusion (by
    intro x hx
    exact (Submodule.mem_inf.mp hx).1)

/-- Inclusion of the intersection direction into the right sampled direction. -/
def rightDirectionInclusion :
    intersectionDirection S view₁ view₂ →ₗ[K] S.direction view₂ :=
  Submodule.inclusion (by
    intro x hx
    exact (Submodule.mem_inf.mp hx).2)

/-- Linear part of the left local answer on the intersection direction. -/
def leftLinear : intersectionDirection S view₁ view₂ →ₗ[K] K :=
  (A.linear view₁).comp (leftDirectionInclusion (S := S) (view₁ := view₁) (view₂ := view₂))

/-- Linear part of the right local answer on the intersection direction. -/
def rightLinear : intersectionDirection S view₁ view₂ →ₗ[K] K :=
  (A.linear view₂).comp (rightDirectionInclusion (S := S) (view₁ := view₁) (view₂ := view₂))

omit [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] in
/--
On the intersection, the left local affine answer is the affine functional with base point
`I.point`, direction `intersectionDirection S view₁ view₂`, constant `leftConst I A` and linear
part `leftLinear A`.
-/
theorem left_value_eq_affineOnIntersection (x : Fiber I) :
    A.valueAtAmbient S view₁ x.1 (fiber_mem_left I x) =
      affineFunctionalOnCoset
        (K := K) (V := V) I.point (intersectionDirection S view₁ view₂)
        (leftConst I A) (leftLinear (S := S) (view₁ := view₁) (view₂ := view₂) A) x := by
  unfold LocalAffineAnswers.valueAtAmbient LocalAffineAnswers.value
  unfold affineFunctionalOnCoset leftConst leftLinear
  have hsub :
      (⟨x.1 - S.base view₁, fiber_mem_left I x⟩ : S.direction view₁) =
        ⟨I.point - S.base view₁, I.mem_left⟩ +
          leftDirectionInclusion
            (S := S) (view₁ := view₁) (view₂ := view₂)
            ⟨x.1 - I.point, x.2⟩ := by
    ext
    simp [leftDirectionInclusion]
  rw [hsub]
  simp [map_add, add_assoc]

omit [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] in
/--
On the intersection, the right local affine answer is the affine functional with base point
`I.point`, direction `intersectionDirection S view₁ view₂`, constant `rightConst I A` and linear
part `rightLinear A`.
-/
theorem right_value_eq_affineOnIntersection (x : Fiber I) :
    A.valueAtAmbient S view₂ x.1 (fiber_mem_right I x) =
      affineFunctionalOnCoset
        (K := K) (V := V) I.point (intersectionDirection S view₁ view₂)
        (rightConst I A) (rightLinear (S := S) (view₁ := view₁) (view₂ := view₂) A) x := by
  unfold LocalAffineAnswers.valueAtAmbient LocalAffineAnswers.value
  unfold affineFunctionalOnCoset rightConst rightLinear
  have hsub :
      (⟨x.1 - S.base view₂, fiber_mem_right I x⟩ : S.direction view₂) =
        ⟨I.point - S.base view₂, I.mem_right⟩ +
          rightDirectionInclusion
            (S := S) (view₁ := view₁) (view₂ := view₂)
            ⟨x.1 - I.point, x.2⟩ := by
    ext
    simp [rightDirectionInclusion]
  rw [hsub]
  simp [map_add, add_assoc]

/-- The two local answers agree at one sampled point of the explicit intersection. -/
def answersAgreeAt (x : Fiber I) : Prop :=
  A.valueAtAmbient S view₁ x.1 (fiber_mem_left I x) =
    A.valueAtAmbient S view₂ x.1 (fiber_mem_right I x)

/-- The two local answers agree identically on the explicit intersection. -/
def answersAgreeOnFiber : Prop :=
  ∀ x : Fiber I, answersAgreeAt I A x

/-- Agreement mass of the two local answers on their explicit intersection. -/
def pairAgreementMass : ℝ :=
  eventProb fun x : Fiber I => answersAgreeAt I A x

omit [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] in
/--
If the two restricted affine functionals have the same constant and linear
part, then the two local answers agree everywhere on the intersection.
-/
theorem answersAgreeOnFiber_of_const_and_linear_eq
    (hconst : leftConst I A = rightConst I A)
    (hlinear :
      leftLinear (S := S) (view₁ := view₁) (view₂ := view₂) A =
        rightLinear (S := S) (view₁ := view₁) (view₂ := view₂) A) :
    answersAgreeOnFiber I A := by
  intro x
  unfold answersAgreeAt
  rw [left_value_eq_affineOnIntersection I A x]
  rw [right_value_eq_affineOnIntersection I A x]
  rw [hconst, hlinear]

omit [Fintype K] [Fintype V] [Nonempty V] in
/-- Non-identical local answers have different constant or linear part on the intersection. -/
theorem const_or_linear_ne_of_not_answersAgreeOnFiber
    (hnot : ¬ answersAgreeOnFiber I A) :
    leftConst I A ≠ rightConst I A ∨
      leftLinear (S := S) (view₁ := view₁) (view₂ := view₂) A ≠
        rightLinear (S := S) (view₁ := view₁) (view₂ := view₂) A := by
  by_cases hconst : leftConst I A = rightConst I A
  · by_cases hlinear :
      leftLinear (S := S) (view₁ := view₁) (view₂ := view₂) A =
        rightLinear (S := S) (view₁ := view₁) (view₂ := view₂) A
    · exact False.elim (hnot (answersAgreeOnFiber_of_const_and_linear_eq I A hconst hlinear))
    · exact Or.inr hlinear
  · exact Or.inl hconst

omit [Nonempty V] in
/--
If two local affine answers do not agree identically on an intersection, their
agreement probability on that intersection is at most `1 / |K|`.
-/
theorem pairAgreementMass_le_one_div_card_of_not_answersAgreeOnFiber
    (hnot : ¬ answersAgreeOnFiber I A) :
    pairAgreementMass I A ≤ 1 / (Fintype.card K : ℝ) := by
  classical
  have hdiff := const_or_linear_ne_of_not_answersAgreeOnFiber I A hnot
  have hevent :
      (fun x : Fiber I => answersAgreeAt I A x) =
        (fun x : Fiber I =>
          affineFunctionalOnCoset
              (K := K) (V := V) I.point (intersectionDirection S view₁ view₂)
              (leftConst I A)
              (leftLinear (S := S) (view₁ := view₁) (view₂ := view₂) A) x =
            affineFunctionalOnCoset
              (K := K) (V := V) I.point (intersectionDirection S view₁ view₂)
              (rightConst I A)
              (rightLinear (S := S) (view₁ := view₁) (view₂ := view₂) A) x) := by
    funext x
    apply propext
    unfold answersAgreeAt
    rw [left_value_eq_affineOnIntersection I A x]
    rw [right_value_eq_affineOnIntersection I A x]
  rw [pairAgreementMass, hevent]
  exact affineFunctionalOnCoset_agreement_eventProb_le
    (K := K) (V := V) I.point (intersectionDirection S view₁ view₂) hdiff

omit [Nonempty V] in
/--
If the two local answers agree on more than a `1 / |K|` fraction of the intersection, they agree
on all of it.
-/
theorem answersAgreeOnFiber_of_one_div_card_lt_pairAgreementMass
    (hgt : 1 / (Fintype.card K : ℝ) < pairAgreementMass I A) :
    answersAgreeOnFiber I A := by
  by_contra hnot
  have hle := pairAgreementMass_le_one_div_card_of_not_answersAgreeOnFiber I A hnot
  exact not_lt_of_ge hle hgt

omit [Nonempty V] in
/--
The local pairwise step of the Moshkovitz–Raz agreement argument: if the two local answers agree
on more than a `1 / |K|` fraction of the intersection, then they agree at every ambient point
lying in both views (`localAnswersAgreeOnIntersection`).
-/
theorem localAnswersAgreeOnIntersection_of_one_div_card_lt_pairAgreementMass
    (hgt : 1 / (Fintype.card K : ℝ) < pairAgreementMass I A) :
    localAnswersAgreeOnIntersection S A view₁ view₂ := by
  intro x hx₁ hx₂
  let y := fiberOfMemBoth I x hx₁ hx₂
  have hagree := answersAgreeOnFiber_of_one_div_card_lt_pairAgreementMass I A hgt y
  unfold answersAgreeAt at hagree
  have hleft :
      A.valueAtAmbient S view₁ y.1 (fiber_mem_left I y) =
        A.valueAtAmbient S view₁ x hx₁ := by
    simp [LocalAffineAnswers.valueAtAmbient, fiberOfMemBoth, y]
  have hright :
      A.valueAtAmbient S view₂ y.1 (fiber_mem_right I y) =
        A.valueAtAmbient S view₂ x hx₂ := by
    simp [LocalAffineAnswers.valueAtAmbient, fiberOfMemBoth, y]
  unfold localAnswersAgreeAtAmbient
  exact hleft.symm.trans (hagree.trans hright)

end AffineIntersectionWitness

end LocalIntersection

end HadLintest

end

end PCP.DHK
