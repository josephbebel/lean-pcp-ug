import Grassmann.HGraph.BasisInvariant

/-!
# Dual frequencies for sum-coordinate inclusions

This file computes the dual frequency (`dualFrequencyAction`) of the two coordinate inclusions
`F₂^α → F₂^(α ⊕ β)` and `F₂^β → F₂^(α ⊕ β)`, also after the ambient index type is identified
with `α ⊕ β` by an equivalence: a frequency living on one coordinate block extends by zero to the
complementary block. These are the block-level facts used for the basis (26) in the proof of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u v w

/-- Include left-block coefficients into a sum-indexed ambient coordinate space. -/
def sumInlCoordinateMap (α : Type u) (β : Type v) :
    (α → F2) →ₗ[F2] (α ⊕ β → F2) where
  toFun c := Sum.elim c (fun _ => 0)
  map_add' c d := by
    ext x
    cases x <;> simp
  map_smul' a c := by
    ext x
    cases x <;> simp

@[simp] theorem sumInlCoordinateMap_apply_inl {α : Type u} {β : Type v}
    (c : α → F2) (a : α) :
    sumInlCoordinateMap α β c (Sum.inl a) = c a := rfl

@[simp] theorem sumInlCoordinateMap_apply_inr {α : Type u} {β : Type v}
    (c : α → F2) (b : β) :
    sumInlCoordinateMap α β c (Sum.inr b) = 0 := rfl

/-- Include right-block coefficients into a sum-indexed ambient coordinate space. -/
def sumInrCoordinateMap (α : Type u) (β : Type v) :
    (β → F2) →ₗ[F2] (α ⊕ β → F2) where
  toFun c := Sum.elim (fun _ => 0) c
  map_add' c d := by
    ext x
    cases x <;> simp
  map_smul' a c := by
    ext x
    cases x <;> simp

@[simp] theorem sumInrCoordinateMap_apply_inl {α : Type u} {β : Type v}
    (c : β → F2) (a : α) :
    sumInrCoordinateMap α β c (Sum.inl a) = 0 := rfl

@[simp] theorem sumInrCoordinateMap_apply_inr {α : Type u} {β : Type v}
    (c : β → F2) (b : β) :
    sumInrCoordinateMap α β c (Sum.inr b) = c b := rfl

/--
Include left-block coefficients into `γ → F₂`, where the index type `γ` is identified with
`α ⊕ β` by `e`.
-/
def sumInlCoordinateMapThroughEquiv {γ : Type w} {α : Type u} {β : Type v}
    (e : γ ≃ α ⊕ β) :
    (α → F2) →ₗ[F2] (γ → F2) where
  toFun c := fun x => sumInlCoordinateMap α β c (e x)
  map_add' c d := by
    ext x
    simp
  map_smul' a c := by
    ext x
    simp

@[simp] theorem sumInlCoordinateMapThroughEquiv_apply_left
    {γ : Type w} {α : Type u} {β : Type v}
    (e : γ ≃ α ⊕ β) (c : α → F2) (a : α) :
    sumInlCoordinateMapThroughEquiv e c (e.symm (Sum.inl a)) = c a := by
  simp [sumInlCoordinateMapThroughEquiv]

@[simp] theorem sumInlCoordinateMapThroughEquiv_apply_right
    {γ : Type w} {α : Type u} {β : Type v}
    (e : γ ≃ α ⊕ β) (c : α → F2) (b : β) :
    sumInlCoordinateMapThroughEquiv e c (e.symm (Sum.inr b)) = 0 := by
  simp [sumInlCoordinateMapThroughEquiv]

/--
Include right-block coefficients into `γ → F₂`, where the index type `γ` is identified with
`α ⊕ β` by `e`.
-/
def sumInrCoordinateMapThroughEquiv {γ : Type w} {α : Type u} {β : Type v}
    (e : γ ≃ α ⊕ β) :
    (β → F2) →ₗ[F2] (γ → F2) where
  toFun c := fun x => sumInrCoordinateMap α β c (e x)
  map_add' c d := by
    ext x
    simp
  map_smul' a c := by
    ext x
    simp

@[simp] theorem sumInrCoordinateMapThroughEquiv_apply_left
    {γ : Type w} {α : Type u} {β : Type v}
    (e : γ ≃ α ⊕ β) (c : β → F2) (a : α) :
    sumInrCoordinateMapThroughEquiv e c (e.symm (Sum.inl a)) = 0 := by
  simp [sumInrCoordinateMapThroughEquiv]

@[simp] theorem sumInrCoordinateMapThroughEquiv_apply_right
    {γ : Type w} {α : Type u} {β : Type v}
    (e : γ ≃ α ⊕ β) (c : β → F2) (b : β) :
    sumInrCoordinateMapThroughEquiv e c (e.symm (Sum.inr b)) = c b := by
  simp [sumInrCoordinateMapThroughEquiv]

/--
The dual frequency of a left-coordinate inclusion is the original source
frequency on the left block and zero on the right block.
-/
@[simp] theorem dualFrequencyAction_sumInlCoordinateMap
    {α : Type u} {β : Type v} {V : Type w}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [AddCommMonoid V] [Module F2 V] (T : α → V) :
    dualFrequencyAction (sumInlCoordinateMap α β) T =
      Sum.elim T (fun _ : β => 0) := by
  classical
  ext x
  cases x with
  | inl a =>
      unfold dualFrequencyAction
      rw [Finset.sum_eq_single a]
      · simp
      · intro j _ hja
        rw [sumInlCoordinateMap_apply_inl, Pi.single_eq_of_ne (Ne.symm hja)]
        simp
      · intro ha
        simp at ha
  | inr b =>
      unfold dualFrequencyAction
      simp

/--
When the ambient index type is identified with a sum of two blocks, the
dual frequency of the left-block inclusion is still the original source
frequency on that block and zero on the complementary block.
-/
@[simp] theorem dualFrequencyAction_sumInlCoordinateMapThroughEquiv
    {γ : Type w} {α : Type u} {β : Type v} {V : Type*}
    [Fintype α] [DecidableEq α] [AddCommMonoid V] [Module F2 V]
    (e : γ ≃ α ⊕ β) (T : α → V) :
    dualFrequencyAction (sumInlCoordinateMapThroughEquiv e) T =
      fun x : γ => Sum.elim T (fun _ : β => 0) (e x) := by
  classical
  ext x
  rcases h : e x with a | b
  · have hx : x = e.symm (Sum.inl a) := by
      simpa [h] using (e.symm_apply_apply x).symm
    subst x
    unfold dualFrequencyAction
    rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hja
      rw [sumInlCoordinateMapThroughEquiv_apply_left,
        Pi.single_eq_of_ne (Ne.symm hja)]
      simp
    · intro ha
      simp at ha
  · have hx : x = e.symm (Sum.inr b) := by
      simpa [h] using (e.symm_apply_apply x).symm
    subst x
    unfold dualFrequencyAction
    simp

/--
The dual frequency of a right-coordinate inclusion is zero on the left block
and the original source frequency on the right block.
-/
@[simp] theorem dualFrequencyAction_sumInrCoordinateMap
    {α : Type u} {β : Type v} {V : Type w}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [AddCommMonoid V] [Module F2 V] (T : β → V) :
    dualFrequencyAction (sumInrCoordinateMap α β) T =
      Sum.elim (fun _ : α => 0) T := by
  classical
  ext x
  cases x with
  | inl a =>
      unfold dualFrequencyAction
      simp
  | inr b =>
      unfold dualFrequencyAction
      rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb
        rw [sumInrCoordinateMap_apply_inr, Pi.single_eq_of_ne (Ne.symm hjb)]
        simp
      · intro hb
        simp at hb

/--
When the ambient index type is identified with a sum of two blocks, the
dual frequency of the right-block inclusion is zero on the complementary block
and the original source frequency on that right block.
-/
@[simp] theorem dualFrequencyAction_sumInrCoordinateMapThroughEquiv
    {γ : Type w} {α : Type u} {β : Type v} {V : Type*}
    [Fintype β] [DecidableEq β] [AddCommMonoid V] [Module F2 V]
    (e : γ ≃ α ⊕ β) (T : β → V) :
    dualFrequencyAction (sumInrCoordinateMapThroughEquiv e) T =
      fun x : γ => Sum.elim (fun _ : α => 0) T (e x) := by
  classical
  ext x
  rcases h : e x with a | b
  · have hx : x = e.symm (Sum.inl a) := by
      simpa [h] using (e.symm_apply_apply x).symm
    subst x
    unfold dualFrequencyAction
    simp
  · have hx : x = e.symm (Sum.inr b) := by
      simpa [h] using (e.symm_apply_apply x).symm
    subst x
    unfold dualFrequencyAction
    rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb
      rw [sumInrCoordinateMapThroughEquiv_apply_right,
        Pi.single_eq_of_ne (Ne.symm hjb)]
      simp
    · intro hb
      simp at hb

end Grassmann.Pseudorandom
