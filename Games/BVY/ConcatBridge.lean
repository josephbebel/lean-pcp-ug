import Games.BVY.Concat
import Games.Fortification.Concatenation

/-!
# Neighbourhood concatenation as a `ConcatData`

`Games.BVY.Concat` introduces `ConcatData` (an inner edge, two independent index laws, an outer
question and an answer read-out on each side) and proves the collapse identity for it.  This file
shows that the concatenation of Bhangale–Saptharishi–Varma–Venkat, `Games.Fortification.concatGame
G H₁ H₂` (each player labels a whole neighbourhood in a bi-regular incidence structure), is the
game of a `ConcatData`, namely `concatDataOfIncidence H₁ H₂`.

The two games differ only in the presentation of the index law: `concatGame` draws the pair of
reverse indices from `FDist.uniform (I₁ × I₂)`, while a `ConcatData` draws them independently from
`FDist.uniform I₁` and `FDist.uniform I₂`.  These are the same distribution (`uniform_prod_eq`), so
the two hidden-edge games are related by the identity relabelling (`simConcatGame`), and the
concatenated game has the value of the inner game (`value_concatDataOfIncidence`).
-/

namespace Games.BVY

open Games Games.Fortification
open scoped BigOperators
open Probability

noncomputable section

variable {W X Y Z A B Sl₁ Sl₂ I₁ I₂ : Type*}
variable [Fintype W] [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B]
variable [Fintype Sl₁] [Fintype Sl₂] [Fintype I₁] [Fintype I₂]
variable [Nonempty I₁] [Nonempty I₂] [DecidableEq Sl₁] [DecidableEq Sl₂]

/-- The uniform law on a product is the product of the uniform laws. -/
theorem uniform_prod_eq :
    (FDist.uniform I₁).prod (FDist.uniform I₂) = FDist.uniform (I₁ × I₂) := by
  classical
  refine FDist.ext ?_
  intro r
  rw [FDist.prod_apply, FDist.uniform_apply, FDist.uniform_apply, FDist.uniform_apply,
    Fintype.card_prod]
  push_cast
  rw [mul_inv]

/-- **Neighbourhood concatenation as `ConcatData`.**  Alice's index is a way of writing her inner
question `x` as a neighbour; her outer question is the corresponding vertex, and the inner answer
is the label that her neighbourhood-labelling puts on `x`'s slot. -/
def concatDataOfIncidence (H₁ : Incidence W X Sl₁ I₁) (H₂ : Incidence Z Y Sl₂ I₂) :
    ConcatData X Y A B I₁ I₂ W Z (Sl₁ → A) (Sl₂ → B) where
  ρ₁ := FDist.uniform I₁
  ρ₂ := FDist.uniform I₂
  leftQ := fun x r => (H₁.rev x r).1
  rightQ := fun y r => (H₂.rev y r).1
  readA := fun x r a => a (H₁.rev x r).2
  readB := fun y r b => b (H₂.rev y r).2

/-- The concatenated game of `concatDataOfIncidence` and `Games.Fortification.concatGame` are
related by the identity relabelling of hidden edges, questions and answers. -/
def simConcatGame (G : Game X Y A B) (H₁ : Incidence W X Sl₁ I₁) (H₂ : Incidence Z Y Sl₂ I₂) :
    ESim ((concatDataOfIncidence (A := A) (B := B) H₁ H₂).game G) (concatGame G H₁ H₂) where
  e := Equiv.refl _
  hq := by
    intro ω
    show (((G.q.prod (FDist.uniform (I₁ × I₂))).p ω : NNReal) : ℝ) =
      (((G.q.prod ((FDist.uniform I₁).prod (FDist.uniform I₂))).p ω : NNReal) : ℝ)
    rw [uniform_prod_eq]
  hl := fun _ => rfl
  hr := fun _ => rfl
  hacc := fun _ _ _ => Iff.rfl

/-- The concatenated game of `concatDataOfIncidence H₁ H₂` has the same value as the inner game
`G`. -/
theorem value_concatDataOfIncidence [Nonempty A] [Nonempty B] [Nonempty Sl₁] [Nonempty Sl₂]
    (G : Game X Y A B) (H₁ : Incidence W X Sl₁ I₁) (H₂ : Incidence Z Y Sl₂ I₂) :
    ((concatDataOfIncidence (A := A) (B := B) H₁ H₂).game G).value = G.value := by
  rw [(simConcatGame G H₁ H₂).value_eq]
  exact value_concatGame G H₁ H₂

end

end Games.BVY
