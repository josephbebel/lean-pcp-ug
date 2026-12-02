import Games.General.Tensor

/-!
# Projection games, and closure of the projection property under tensoring

A game is a *projection game* when one prover's answer is determined by the other's: the
constraint on `(x, y)` is `a = proj x y b`.  `Games.ProjectionGame` bundles that
into a structure; here it is recorded as a **property** of a general `Game`, which is the form
needed when one wants to tensor and stay inside the class.

The point of this file is `isProjectionWith_tensor`: a tensor product of projection games is
again a projection game, so every tensor power `G^{⊗k}` of a projection game is one.

That closure is what makes the *matched-partition* arguments work.  Conditioning a repeated game
on the earlier coordinates cuts the fresh coordinate's question space into rectangles indexed by
pairs of already-committed answers; for a general game those pairs range over `A × B`, but for a
**projection** game an accepting pair is determined by one of its components, so the rectangles
form a pair of partitions indexed by a *single* label set.  That is exactly the hypothesis of
`Games.MoshkovitzSSE.prob_matched_and_wins_le`, whose error term is consequently independent of the
alphabet size.
-/

namespace Games

open scoped BigOperators

noncomputable section

namespace Game

variable {X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁]
variable [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂]

/-- **`G` is a projection game with projection `proj`**: the constraint on `(x, y)` says that
Alice's answer is `proj x y` applied to Bob's. -/
def IsProjectionWith (G : Game X₁ Y₁ A₁ B₁) (proj : X₁ → Y₁ → B₁ → A₁) : Prop :=
  ∀ x y a b, G.accept x y a b ↔ a = proj x y b

theorem IsProjectionWith.wins_iff {G : Game X₁ Y₁ A₁ B₁} {proj : X₁ → Y₁ → B₁ → A₁}
    (h : IsProjectionWith G proj) (x : X₁) (y : Y₁) (a : A₁) (b : B₁) :
    G.wins x y a b ↔ a = proj x y b := h x y a b

/-- **Tensoring preserves the projection property.**  The projection of a product is the product
of the projections. -/
theorem isProjectionWith_tensor {G₁ : Game X₁ Y₁ A₁ B₁} {G₂ : Game X₂ Y₂ A₂ B₂}
    {p₁ : X₁ → Y₁ → B₁ → A₁} {p₂ : X₂ → Y₂ → B₂ → A₂}
    (h₁ : IsProjectionWith G₁ p₁) (h₂ : IsProjectionWith G₂ p₂) :
    IsProjectionWith (G₁.tensor G₂) (fun x y b => (p₁ x.1 y.1 b.1, p₂ x.2 y.2 b.2)) := by
  intro x y a b
  constructor
  · rintro ⟨ha₁, ha₂⟩
    have e₁ : a.1 = p₁ x.1 y.1 b.1 := (h₁ x.1 y.1 a.1 b.1).mp ha₁
    have e₂ : a.2 = p₂ x.2 y.2 b.2 := (h₂ x.2 y.2 a.2 b.2).mp ha₂
    exact Prod.ext e₁ e₂
  · intro ha
    refine ⟨(h₁ x.1 y.1 a.1 b.1).mpr ?_, (h₂ x.2 y.2 a.2 b.2).mpr ?_⟩
    · exact congrArg Prod.fst ha
    · exact congrArg Prod.snd ha

end Game

end

end Games
