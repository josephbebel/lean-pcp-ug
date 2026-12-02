import UniqueGames.KMS.SharedReduction

/-!
# KMS: the transitive game with `Fin`-indexed vertices

The construction in `UniqueGames.KMS.SharedReduction` produces a finite transitive game whose
vertex type depends on the source instance. This file transports such a game along the
equivalence `Fintype.equivFin` to a game on `Fin N`, bundled with its sizes as a `BundledGame`,
and shows that `(j,δ)` colorings correspond under this transport (`jDeltaColoring_bundle_iff`).
The game and its constraints are unchanged up to relabelling the vertices.
-/

noncomputable section

namespace UniqueGames.KMS
namespace TransitiveGame

open Classical

universe u

/-! ## Transporting a transitive game along a finite equivalence -/

/-- Transport the vertex type of a transitive game along an equivalence. -/
def transportGame {α : Type u} {N n t : ℕ} (e : α ≃ Fin N)
    (G : Game α n t) : Game (Fin N) n t where
  edge u v := G.edge (e.symm u) (e.symm v)
  valid_edge := by
    intro u v c h
    exact G.valid_edge h
  diagonal := by
    intro u
    exact G.diagonal (e.symm u)
  symmetric := by
    intro u v c h
    obtain ⟨c', hEdge, hKind, hIff⟩ := G.symmetric h
    exact ⟨c', hEdge, hKind, hIff⟩
  transitive := by
    intro u v w σ c hσ hc
    obtain ⟨c', hEdge, hKind, hImp⟩ := G.transitive hσ hc
    exact ⟨c', hEdge, hKind, hImp⟩

-- The fields above are definitionally the pulled-back edge relation; these simp lemmas state the
-- edge relation explicitly for the coloring transport below.

@[simp] theorem transportGame_edge {α : Type u} {N n t : ℕ}
    (e : α ≃ Fin N) (G : Game α n t) (u v : Fin N) :
    (transportGame e G).edge u v = G.edge (e.symm u) (e.symm v) :=
  rfl

@[simp] theorem transportGame_symm_edge {α : Type u} {N n t : ℕ}
    (e : α ≃ Fin N) (G : Game α n t) (x y : α) :
    (transportGame e G).edge (e x) (e y) = G.edge x y := by
  simp [transportGame]

/-! ## A finite target bundle -/

/-- A transitive game on vertex set `Fin vertexCard` with alphabet `Fin alphabetCard` and 2-to-2
projection range `Fin quotientCard`, bundled with these three sizes. -/
structure BundledGame where
  vertexCard : ℕ
  alphabetCard : ℕ
  quotientCard : ℕ
  game : Game (Fin vertexCard) alphabetCard quotientCard

/-- A finite transitive game as a `BundledGame`, relabelling its vertices by
`Fintype.equivFin`. -/
abbrev bundleGame {α : Type u} [Fintype α] (G : Game α n t) : BundledGame where
  vertexCard := Fintype.card α
  alphabetCard := n
  quotientCard := t
  game := transportGame (Fintype.equivFin α) G

/-- The one-vertex game over a one-letter alphabet whose only edge is the identity loop. The
KMS map `kmsMap_of_copyCount` outputs it, as `trivialBundledGame`, on source instances that are
not regular and nonempty. -/
def trivialGame : Game (Fin 1) 1 1 where
  edge _ _ := some (.oneToOne (1 : Equiv.Perm (Fin 1)))
  valid_edge := by
    intro u v c h
    have hc : .oneToOne (1 : Equiv.Perm (Fin 1)) = c := by
      simpa using Option.some.inj h
    subst c
    trivial
  diagonal := by
    intro u
    rfl
  symmetric := by
    intro u v c h
    have hc : .oneToOne (1 : Equiv.Perm (Fin 1)) = c := by
      simpa using Option.some.inj h
    subst c
    refine ⟨.oneToOne 1, rfl, trivial, ?_⟩
    intro a b
    change a = b ↔ b = a
    constructor <;> intro hab <;> exact hab.symm
  transitive := by
    intro u v w σ c hσ hc
    have hσ' : (1 : Equiv.Perm (Fin 1)) = σ := by
      simpa using Option.some.inj hσ
    have hc' : .oneToOne (1 : Equiv.Perm (Fin 1)) = c := by
      simpa using Option.some.inj hc
    subst σ
    subst c
    refine ⟨.oneToOne 1, rfl, trivial, ?_⟩
    intro a b d _ _
    change a = d
    exact Subsingleton.elim _ _

/-- The fallback target in bundled form. -/
def trivialBundledGame : BundledGame where
  vertexCard := 1
  alphabetCard := 1
  quotientCard := 1
  game := trivialGame

end TransitiveGame

namespace OuterPoints

open GlobalColoring
open TransitiveGame

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι]
  [DecidableEq E] [Fintype E]

/-! ## Bundled coloring predicates -/

/-- The paper's `(j,δ)` coloring predicate `JDeltaColoring` for a bundled game, with support
`X` and lists `A`. -/
def BundledJDeltaColoring (G : BundledGame)
    (X : Finset (Fin G.vertexCard))
    (A : Fin G.vertexCard → Finset (Fin G.alphabetCard))
    (j : ℕ) (δ : ℝ) : Prop :=
  JDeltaColoring G.game X A j δ

/-- A bundled game has a `(j,δ)` coloring. -/
def BundledHasJDeltaColoring (G : BundledGame) (j : ℕ) (δ : ℝ) : Prop :=
  ∃ X : Finset (Fin G.vertexCard),
    ∃ A : Fin G.vertexCard → Finset (Fin G.alphabetCard),
      BundledJDeltaColoring G X A j δ

/-- A bundled game has no `(j,δ)` coloring. -/
def BundledHasNoJDeltaColoring (G : BundledGame) (j : ℕ) (δ : ℝ) : Prop :=
  ¬ BundledHasJDeltaColoring G j δ

/-! ## Explicit transport of support and lists -/

/-- The image of a vertex set under the relabelling `e`. -/
def pushSupport {α : Type u} {N : ℕ} (e : α ≃ Fin N) (X : Finset α) : Finset (Fin N) :=
  X.map e.toEmbedding

/-- The preimage of a vertex set of `Fin N` under the relabelling `e`. -/
def pullSupport {α : Type u} {N : ℕ} (e : α ≃ Fin N)
    (X : Finset (Fin N)) : Finset α :=
  X.map e.symm.toEmbedding

/-- Lists on `α` transported to `Fin N`: vertex `u` receives the list of `e.symm u`. -/
def pushLists {α : Type u} {N n : ℕ} (e : α ≃ Fin N)
    (A : α → Finset (Fin n)) : Fin N → Finset (Fin n) :=
  fun u => A (e.symm u)

/-- Lists on `Fin N` pulled back to `α`: vertex `x` receives the list of `e x`. -/
def pullLists {α : Type u} {N n : ℕ} (e : α ≃ Fin N)
    (A : Fin N → Finset (Fin n)) : α → Finset (Fin n) :=
  fun x => A (e x)

@[simp] theorem pushSupport_pullSupport
    {α : Type u} {N : ℕ} (e : α ≃ Fin N) (X : Finset (Fin N)) :
    pushSupport e (pullSupport e X) = X := by
  ext u
  constructor
  · intro hu
    rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp hx with ⟨u', hu', rfl⟩
    simpa using hu'
  · intro hu
    exact Finset.mem_map.mpr ⟨e.symm u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, by simp⟩

@[simp] theorem pullSupport_pushSupport
    {α : Type u} {N : ℕ} (e : α ≃ Fin N) (X : Finset α) :
    pullSupport e (pushSupport e X) = X := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hu with ⟨x', hx', rfl⟩
    simpa using hx'
  · intro hx
    exact Finset.mem_map.mpr ⟨e x, Finset.mem_map.mpr ⟨x, hx, rfl⟩, by simp⟩

@[simp] theorem pushLists_pullLists
    {α : Type u} {N n : ℕ} (e : α ≃ Fin N)
    (A : Fin N → Finset (Fin n)) :
    pushLists e (pullLists e A) = A := by
  funext u
  simp [pushLists, pullLists]

@[simp] theorem pullLists_pushLists
    {α : Type u} {N n : ℕ} (e : α ≃ Fin N)
    (A : α → Finset (Fin n)) :
    pullLists e (pushLists e A) = A := by
  funext x
  simp [pushLists, pullLists]

/-- A `(j,δ)` coloring of `G` transports along `e` to a `(j,δ)` coloring of `transportGame e G`. -/
theorem jDeltaColoring_push
    {α : Type u} [Fintype α] [DecidableEq α]
    {N n t j : ℕ} {δ : ℝ}
    (e : α ≃ Fin N) (G : Game α n t)
    (X : Finset α) (A : α → Finset (Fin n))
    (h : JDeltaColoring G X A j δ) :
    JDeltaColoring (transportGame e G)
      (pushSupport e X) (pushLists e A) j δ := by
  classical
  rcases h with ⟨hdensity, hcard, htwo, hone⟩
  have hcardα : Fintype.card α = N := by
    simpa using Fintype.card_congr e
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [pushSupport, Fintype.card_fin, hcardα] using hdensity
  · intro u hu
    obtain ⟨x, hx, hxu⟩ := Finset.mem_map.mp hu
    subst u
    simpa [pushLists] using hcard x hx
  · intro u hu v hv π₁ π₂ hedge
    obtain ⟨x, hx, hxu⟩ := Finset.mem_map.mp hu
    obtain ⟨y, hy, hyv⟩ := Finset.mem_map.mp hv
    subst u
    subst v
    have hedge' : G.edge x y = some (.twoToTwo π₁ π₂) := by
      simpa using hedge
    obtain ⟨a, ha, b, hb, hab⟩ := htwo x hx y hy π₁ π₂ hedge'
    exact ⟨a, by simpa [pushLists] using ha, b, by simpa [pushLists] using hb, hab⟩
  · intro u hu v hv σ hedge a
    obtain ⟨x, hx, hxu⟩ := Finset.mem_map.mp hu
    obtain ⟨y, hy, hyv⟩ := Finset.mem_map.mp hv
    subst u
    subst v
    have hedge' : G.edge x y = some (.oneToOne σ) := by
      simpa using hedge
    have ha := hone x hx y hy σ hedge' a
    simpa [pushLists] using ha

/-- A `(j,δ)` coloring of `transportGame e G` pulls back along `e` to a `(j,δ)` coloring of `G`. -/
theorem jDeltaColoring_pull
    {α : Type u} [Fintype α] [DecidableEq α]
    {N n t j : ℕ} {δ : ℝ}
    (e : α ≃ Fin N) (G : Game α n t)
    (X : Finset (Fin N)) (A : Fin N → Finset (Fin n))
    (h : JDeltaColoring (transportGame e G) X A j δ) :
    JDeltaColoring G (pullSupport e X) (pullLists e A) j δ := by
  classical
  rcases h with ⟨hdensity, hcard, htwo, hone⟩
  have hcardα : Fintype.card α = N := by
    simpa using Fintype.card_congr e
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [pullSupport, Fintype.card_fin, hcardα] using hdensity
  · intro x hx
    obtain ⟨u, hu, hux⟩ := Finset.mem_map.mp hx
    subst x
    simpa [pullLists] using hcard u hu
  · intro x hx y hy π₁ π₂ hedge
    obtain ⟨u, hu, hux⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, hvy⟩ := Finset.mem_map.mp hy
    subst x
    subst y
    have hedge' : (transportGame e G).edge u v = some (.twoToTwo π₁ π₂) := by
      simpa using hedge
    obtain ⟨a, ha, b, hb, hab⟩ := htwo u hu v hv π₁ π₂ hedge'
    exact ⟨a, by simpa [pullLists] using ha, b, by simpa [pullLists] using hb, hab⟩
  · intro x hx y hy σ hedge a
    obtain ⟨u, hu, hux⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, hvy⟩ := Finset.mem_map.mp hy
    subst x
    subst y
    have hedge' : (transportGame e G).edge u v = some (.oneToOne σ) := by
      simpa using hedge
    have ha := hone u hu v hv σ hedge' a
    simpa [pullLists] using ha

/-- A pair `(X, A)` is a `(j,δ)` coloring of `bundleGame G` exactly when its pullback along
`Fintype.equivFin` is a `(j,δ)` coloring of `G`. -/
theorem jDeltaColoring_bundle_iff
    {α : Type u} [Fintype α] [DecidableEq α]
    {n t j : ℕ} {δ : ℝ}
    (G : Game α n t) (X : Finset (Fin (Fintype.card α)))
    (A : Fin (Fintype.card α) → Finset (Fin n)) :
    BundledJDeltaColoring (bundleGame G) X A j δ ↔
      JDeltaColoring G
        (pullSupport (Fintype.equivFin α) X)
        (pullLists (Fintype.equivFin α) A) j δ := by
  change JDeltaColoring (transportGame (Fintype.equivFin α) G) X A j δ ↔ _
  constructor
  · exact jDeltaColoring_pull (Fintype.equivFin α) G X A
  · intro h
    have h' := jDeltaColoring_push (Fintype.equivFin α) G
      (pullSupport (Fintype.equivFin α) X)
      (pullLists (Fintype.equivFin α) A) h
    simpa using h'

end OuterPoints
end UniqueGames.KMS
