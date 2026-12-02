import Games.Fortification.EdgeGame
import Probability.FDist.Partition
import Probability.FDist.Uniform

/-!
# Concatenation, and that it preserves value

Reference: Bhangale, Saptharishi, Varma, Venkat (BSVV), *On Fortification of Projection Games*,
arXiv:1504.05556, Definition 2.1 (concatenation) and Lemma 2.2 (concatenation preserves value,
after Moshkovitz).

Concatenating a game `G` on `((X, Y), E)` with bipartite graphs `H₁ = ((W, X), E₁)` and
`H₂ = ((Z, Y), E₂)` produces a game on `(W, Z)` in which each prover is asked about a whole
*neighbourhood*: a label for `w` is a label for every `X`-neighbour of `w`, so
`Σ_W = Σ_X^{D₁}`.  The verifier picks an edge `(x, y)` of `G`, a random `W`-neighbour of `x` and
a random `Z`-neighbour of `y`, reads off the labels of `x` and `y`, and checks `G`'s constraint.

This is a *hidden-edge* game: the same question pair `(w, z)` can arise from several underlying
`(x, y)`, so the constraint is not a function of the question pair.  Hence `EGame`.

Lemma 2.2 says concatenation with bi-regular graphs preserves the value.  Both directions are
proved:

* `≥`: a `G`-strategy lifts by labelling each neighbourhood coordinatewise;
* `≤`: a concatenated strategy descends to a *randomized* `G`-strategy (Alice samples a random
  incident `(w, slot)` of her question), and shared randomness does not help.
-/

namespace Games.Fortification

open Games
open scoped BigOperators
open Probability

noncomputable section

/-- **A bi-regular bipartite incidence structure.**

`nbr w s` is the `s`-th neighbour of `w`; `rev x i` is the `i`-th incident pair `(w, s)` of `x`,
i.e. the `i`-th way of writing `x` as a neighbour.  `spec` says the two are coherent.

Left-regularity is `Sl` being a fixed slot type; right-regularity is `I` being a fixed
reverse-index type. -/
structure Incidence (W X Sl I : Type*) [Fintype W] [Fintype X] [Fintype Sl] [Fintype I] where
  /-- The `s`-th neighbour of `w`. -/
  nbr : W → Sl → X
  /-- The `i`-th incident (vertex, slot) pair of `x`. -/
  rev : X → I → W × Sl
  /-- Coherence: the `i`-th incident pair of `x` really does have `x` in that slot. -/
  spec : ∀ x i, nbr (rev x i).1 (rev x i).2 = x

variable {W X Y Z A B Sl₁ Sl₂ I₁ I₂ : Type*}
variable [Fintype W] [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B]
variable [Fintype Sl₁] [Fintype Sl₂] [Fintype I₁] [Fintype I₂]
variable [DecidableEq Sl₁] [DecidableEq Sl₂] [Nonempty I₁] [Nonempty I₂]

/-- **The concatenated game** `H₁ ∘ G ∘ H₂` (BSVV Definition 2.1).

Questions are `W` and `Z`; answers are labellings of whole neighbourhoods.  The hidden edge
records the underlying `G`-edge together with the two reverse indices. -/
def concatGame (G : Game X Y A B)
    (H₁ : Incidence W X Sl₁ I₁) (H₂ : Incidence Z Y Sl₂ I₂) :
    EGame ((X × Y) × (I₁ × I₂)) W Z (Sl₁ → A) (Sl₂ → B) where
  q := G.q.prod (FDist.uniform (I₁ × I₂))
  left := fun ω => (H₁.rev ω.1.1 ω.2.1).1
  right := fun ω => (H₂.rev ω.1.2 ω.2.2).1
  accept := fun ω aw bz =>
    G.accept ω.1.1 ω.1.2 (aw (H₁.rev ω.1.1 ω.2.1).2) (bz (H₂.rev ω.1.2 ω.2.2).2)

variable (G : Game X Y A B) (H₁ : Incidence W X Sl₁ I₁) (H₂ : Incidence Z Y Sl₂ I₂)

/-! ## Lifting a `G`-strategy -/

/-- The lift of a `G`-strategy: label each neighbourhood coordinatewise. -/
def liftStrategy (σ : Strategy X Y A B) : Strategy W Z (Sl₁ → A) (Sl₂ → B) :=
  (fun w s => σ.1 (H₁.nbr w s), fun z s => σ.2 (H₂.nbr z s))

/-- **The lift wins exactly when the original does.**  This is where `Incidence.spec` is used:
the label the verifier reads off the neighbourhood really is the label of `x`. -/
theorem winProb_liftStrategy [Nonempty A] [Nonempty B] (σ : Strategy X Y A B) :
    (concatGame G H₁ H₂).winProb (liftStrategy H₁ H₂ σ) = G.winProb σ := by
  classical
  have hrewrite :
      (concatGame G H₁ H₂).winProb (liftStrategy H₁ H₂ σ) =
        (G.q.prod (FDist.uniform (I₁ × I₂))).prob
          (fun ω => G.accept ω.1.1 ω.1.2 (σ.1 ω.1.1) (σ.2 ω.1.2)) := by
    refine FDist.prob_congr _ ?_
    intro ω
    show G.accept ω.1.1 ω.1.2
        (σ.1 (H₁.nbr (H₁.rev ω.1.1 ω.2.1).1 (H₁.rev ω.1.1 ω.2.1).2))
        (σ.2 (H₂.nbr (H₂.rev ω.1.2 ω.2.2).1 (H₂.rev ω.1.2 ω.2.2).2)) ↔ _
    rw [H₁.spec ω.1.1 ω.2.1, H₂.spec ω.1.2 ω.2.2]
  rw [hrewrite]
  have hmarg : (G.q.prod (FDist.uniform (I₁ × I₂))).prob
      (fun ω => G.accept ω.1.1 ω.1.2 (σ.1 ω.1.1) (σ.2 ω.1.2)) =
      G.q.prob (fun z => G.accept z.1 z.2 (σ.1 z.1) (σ.2 z.2)) := by
    convert FDist.prob_prod_fst_event G.q (FDist.uniform (I₁ × I₂))
      (fun z : X × Y => G.accept z.1 z.2 (σ.1 z.1) (σ.2 z.2)) using 2
  rw [hmarg]
  exact FDist.prob_congr G.q (fun _ => Iff.rfl)

/-! ## Descending a concatenated strategy -/

/-- The `G`-strategy obtained by fixing the reverse indices `r = (r₁, r₂)`: Alice reads her own
label out of the neighbourhood of her `r₁`-st incident vertex. -/
def descendLeft (τ : Strategy W Z (Sl₁ → A) (Sl₂ → B)) (r₁ : I₁) : X → A :=
  fun x => τ.1 (H₁.rev x r₁).1 (H₁.rev x r₁).2

/-- Bob's half of the descended strategy. -/
def descendRight (τ : Strategy W Z (Sl₁ → A) (Sl₂ → B)) (r₂ : I₂) : Y → B :=
  fun y => τ.2 (H₂.rev y r₂).1 (H₂.rev y r₂).2

/-- **The concatenated value is an average of `G`-values.**

Disintegrating over the reverse indices turns a concatenated strategy into a randomized
`G`-strategy whose randomness — a uniform pair of reverse indices — is independent of the
questions. -/
theorem winProb_eq_average [Nonempty A] [Nonempty B]
    (τ : Strategy W Z (Sl₁ → A) (Sl₂ → B)) :
    (concatGame G H₁ H₂).winProb τ =
      ∑ r : I₁ × I₂, ((FDist.uniform (I₁ × I₂)).p r : ℝ) *
        G.winProb (descendLeft H₁ τ r.1, descendRight H₂ τ r.2) := by
  classical
  have hrewrite :
      (concatGame G H₁ H₂).winProb τ =
        (G.q.prod (FDist.uniform (I₁ × I₂))).prob
          (fun ω => G.accept ω.1.1 ω.1.2
            (descendLeft H₁ τ ω.2.1 ω.1.1) (descendRight H₂ τ ω.2.2 ω.1.2)) :=
    FDist.prob_congr _ (fun _ => Iff.rfl)
  rw [hrewrite, FDist.prob_prod_fiberwise_snd]
  refine Finset.sum_congr rfl ?_
  intro r _hr
  have hinner :
      G.q.prob (fun z => G.accept z.1 z.2
          (descendLeft H₁ τ r.1 z.1) (descendRight H₂ τ r.2 z.2)) =
        G.winProb (descendLeft H₁ τ r.1, descendRight H₂ τ r.2) :=
    FDist.prob_congr G.q (fun _ => Iff.rfl)
  rw [hinner]

/-! ## BSVV Lemma 2.2 -/

/-- **BSVV Lemma 2.2.**  Concatenation with bi-regular incidence structures preserves the value:
`val(H₁ ∘ G ∘ H₂) = val(G)`. -/
theorem value_concatGame [Nonempty A] [Nonempty B] [Nonempty Sl₁] [Nonempty Sl₂] :
    (concatGame G H₁ H₂).value = G.value := by
  classical
  refine le_antisymm ?_ ?_
  · -- Every concatenated strategy descends to a randomized `G`-strategy.
    refine EGame.value_le_of_forall_strategy _ ?_
    intro τ
    rw [winProb_eq_average G H₁ H₂ τ]
    exact G.randomized_strategies_do_not_help (FDist.uniform (I₁ × I₂))
      (fun r => descendLeft H₁ τ r.1) (fun r => descendRight H₂ τ r.2)
  · -- Every `G`-strategy lifts.
    refine Game.value_le_of_forall_strategy _ ?_
    intro σ
    rw [← winProb_liftStrategy G H₁ H₂ σ]
    exact EGame.strategyValue_le_value _ _

end

end Games.Fortification
