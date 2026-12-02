import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Pushing a product weight forward along a coordinatewise map

Supporting combinatorics for `Games.MoshkovitzSSE.GameCubeBridge`.

If each coordinate of an `n`-tuple carries the same weight `w : α → ℝ` and the tuple is observed
through a coordinatewise map `f : α → β`, the induced weight on `β`-tuples is again a product,
with per-coordinate weight the fibre sum of `w`:

`∑_{ω : Fin n → α} (∏ᵢ w (ω i)) · H (f ∘ ω) = ∑_{u : Fin n → β} (∏ᵢ fibreSum w f (u i)) · H u`.

This is the elementary "the image of an i.i.d. law under a coordinatewise map is i.i.d." fact,
stated as an identity of finite sums so that no distribution-level API is needed.  Nothing here
is specific to the withdrawn paper (Moshkovitz, arXiv:2103.08743) that this component formalizes.
-/

namespace Games.MoshkovitzSSE

open scoped BigOperators

noncomputable section

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The total weight of the `f`-fibre over `b`. -/
def fibreSum (w : α → ℝ) (f : α → β) (b : β) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a => f a = b), w a

omit [DecidableEq α] [Fintype β] in
/-- The fibre of the coordinatewise map over a `β`-tuple is a `piFinset` of fibres. -/
lemma filter_comp_eq_piFinset (f : α → β) {n : ℕ} (u : Fin n → β) :
    (Finset.univ.filter (fun ω : Fin n → α => (fun i => f (ω i)) = u))
      = Fintype.piFinset (fun i => Finset.univ.filter (fun a => f a = u i)) := by
  classical
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · intro h i
    exact congrFun h i
  · intro h
    funext i
    exact h i

omit [DecidableEq α] [Fintype β] in
/-- The product weight of a fibre factorizes into per-coordinate fibre sums. -/
lemma sum_prod_over_fibre (w : α → ℝ) (f : α → β) {n : ℕ} (u : Fin n → β) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → α => (fun i => f (ω i)) = u), ∏ i, w (ω i)
      = ∏ i, fibreSum w f (u i) := by
  classical
  rw [filter_comp_eq_piFinset f u]
  unfold fibreSum
  rw [Finset.prod_univ_sum (fun i => Finset.univ.filter (fun a => f a = u i))
    (fun _ a => w a)]

omit [DecidableEq α] in
/-- **Coordinatewise pushforward of a product weight:**
`∑_ω (∏ᵢ w (ω i)) · H (f ∘ ω) = ∑_u (∏ᵢ fibreSum w f (u i)) · H u`. -/
theorem sum_prod_comp (w : α → ℝ) (f : α → β) {n : ℕ} (H : (Fin n → β) → ℝ) :
    ∑ ω : Fin n → α, (∏ i, w (ω i)) * H (fun i => f (ω i))
      = ∑ u : Fin n → β, (∏ i, fibreSum w f (u i)) * H u := by
  classical
  have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Fin n → α))
    (fun ω : Fin n → α => (fun i => f (ω i)))
    (fun ω : Fin n → α => (∏ i, w (ω i)) * H (fun i => f (ω i)))
  rw [← hfib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hinner : ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → α => (fun i => f (ω i)) = u),
        (∏ i, w (ω i)) * H (fun i => f (ω i))
      = (∑ ω ∈ Finset.univ.filter (fun ω : Fin n → α => (fun i => f (ω i)) = u),
          ∏ i, w (ω i)) * H u := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω hω => ?_
    have hu : (fun i => f (ω i)) = u := (Finset.mem_filter.mp hω).2
    rw [hu]
  rw [hinner, sum_prod_over_fibre w f u]

end

end Games.MoshkovitzSSE
