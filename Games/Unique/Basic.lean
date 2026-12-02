import Mathlib.Data.Fintype.BigOperators
import Games.Projection.Edge.Basic
import Games.Projection.Basic

/-!
# Unique games as projection games

A unique game is a projection game whose constraint on each question pair is a permutation of
the label set: Bob's label `b` is accepted together with Alice's label `perm x y b`.  Repetition is
coordinatewise, and conversion to projection games commutes with repetition by `rfl`.

`EdgeUniqueGame` is the variant in which the verifier samples an edge `e` from a distribution on
an edge type `E`, sends `left e` and `right e`, and checks the permutation `perm e`.  Different
edges may share both endpoints and carry different permutations, which the question-pair model
cannot express.  The file also counts questions, labels and edges of the repeated games.
-/

namespace Games
open Probability

noncomputable section

/-- A finite unique game: a distribution `q` on question pairs and, for each pair `(x, y)`, a
permutation `perm x y` of the label set `S`; Bob's label `b` is accepted with Alice's label
`perm x y b`. -/
structure UniqueGame
    (X Y S : Type*) [Fintype X] [Fintype Y] [Fintype S] where
  q : FDist (X × Y)
  perm : X → Y → Equiv.Perm S

namespace UniqueGame

variable {X Y S : Type*}
variable [Fintype X] [Fintype Y] [Fintype S]

/-- Forget a unique game to its underlying projection game. -/
def toProjectionGame (G : UniqueGame X Y S) : ProjectionGame X Y S S :=
  { q := G.q
    proj := fun x y b => G.perm x y b }

/-- The value of a unique game, defined as the value of `toProjectionGame`. -/
def value (G : UniqueGame X Y S) [Nonempty S] : ℝ :=
  G.toProjectionGame.value

/-- The product permutation `b ↦ (i ↦ perm (xs i) (ys i) (b i))` of `Fin n → S`, the constraint
of the repeated game on the question tuple `(xs, ys)`. -/
def parallelRepeatPerm (G : UniqueGame X Y S) {n : ℕ}
    (xs : Fin n → X) (ys : Fin n → Y) : Equiv.Perm (Fin n → S) :=
  { toFun := fun b i => G.perm (xs i) (ys i) (b i)
    invFun := fun a i => (G.perm (xs i) (ys i)).symm (a i)
    left_inv := by
      intro b
      funext i
      simp
    right_inv := by
      intro a
      funext i
      simp }

/-- The `n`-fold parallel repetition of a unique game: `n` independent question pairs and the
coordinatewise product permutation. -/
def parallelRepeat (G : UniqueGame X Y S) (n : ℕ) :
    UniqueGame (Fin n → X) (Fin n → Y) (Fin n → S) :=
  { q := (FDist.iid G.q n).map fun q =>
      (ProjectionGame.qx q, ProjectionGame.qy q)
    perm := fun xs ys => G.parallelRepeatPerm xs ys }

@[simp]
theorem parallelRepeat_toProjectionGame (G : UniqueGame X Y S) (n : ℕ) :
    (G.parallelRepeat n).toProjectionGame = G.toProjectionGame.parallelRepeat n := by
  rfl

end UniqueGame

/-- A finite unique game with an edge sample: a distribution `q` on edges `E`, endpoint maps
`left : E → X` and `right : E → Y`, and a permutation `perm e` of the labels for each edge. -/
structure EdgeUniqueGame
    (X Y S E : Type*) [Fintype X] [Fintype Y] [Fintype S] [Fintype E] where
  q : FDist E
  left : E → X
  right : E → Y
  perm : E → Equiv.Perm S

namespace EdgeUniqueGame

variable {X Y S E : Type*}
variable [Fintype X] [Fintype Y] [Fintype S] [Fintype E]

/-- Forget an edge-unique game to its underlying edge-sampled projection game. -/
def toEdgeProjectionGame (G : EdgeUniqueGame X Y S E) :
    EdgeProjectionGame X Y S S E where
  q := G.q
  left := G.left
  right := G.right
  proj := fun e b => G.perm e b

/-- The value of an edge-sampled unique game, defined as the value of `toEdgeProjectionGame`. -/
def value (G : EdgeUniqueGame X Y S E) [Nonempty S] : ℝ :=
  G.toEdgeProjectionGame.value

/-- The product permutation `b ↦ (i ↦ perm (es i) (b i))` of `Fin n → S` for an edge tuple `es`. -/
def parallelRepeatPerm (G : EdgeUniqueGame X Y S E) {n : ℕ}
    (es : Fin n → E) : Equiv.Perm (Fin n → S) :=
  { toFun := fun b i => G.perm (es i) (b i)
    invFun := fun a i => (G.perm (es i)).symm (a i)
    left_inv := by
      intro b
      funext i
      simp
    right_inv := by
      intro a
      funext i
      simp }

/-- The `n`-fold parallel repetition of an edge-sampled unique game: `n` independent edges and the
coordinatewise product permutation. -/
def parallelRepeat (G : EdgeUniqueGame X Y S E) (n : ℕ) :
    EdgeUniqueGame (Fin n → X) (Fin n → Y) (Fin n → S) (Fin n → E) where
  q := FDist.iid G.q n
  left := fun es i => G.left (es i)
  right := fun es i => G.right (es i)
  perm := fun es => G.parallelRepeatPerm es

@[simp]
theorem parallelRepeat_toEdgeProjectionGame
    (G : EdgeUniqueGame X Y S E) (n : ℕ) :
    (G.parallelRepeat n).toEdgeProjectionGame =
      G.toEdgeProjectionGame.parallelRepeat n := by
  rfl

/-- Number of left questions after `n` repetitions. -/
theorem card_parallel_questions_left
    (n : ℕ) :
    Fintype.card (Fin n → X) = Fintype.card X ^ n :=
  Fintype.card_pi_const X n

/-- Number of right questions after `n` repetitions. -/
theorem card_parallel_questions_right
    (n : ℕ) :
    Fintype.card (Fin n → Y) = Fintype.card Y ^ n :=
  Fintype.card_pi_const Y n

/-- Number of labels after `n` repetitions. -/
theorem card_parallel_alphabet
    (n : ℕ) :
    Fintype.card (Fin n → S) = Fintype.card S ^ n :=
  Fintype.card_pi_const S n

/-- Number of edges after `n` repetitions. -/
theorem card_parallel_edges
    (n : ℕ) :
    Fintype.card (Fin n → E) = Fintype.card E ^ n :=
  Fintype.card_pi_const E n

/-- The crude size bound `B^n + n + 1` for a table with `B^n` entries; the cardinality lemmas
below show each repeated question, label and edge set fits in it. -/
def repeatedSize (n B : ℕ) : ℕ :=
  B ^ n + n + 1

theorem left_card_le_repeatedSize_left
    (n : ℕ) :
    Fintype.card (Fin n → X) ≤ repeatedSize n (Fintype.card X) := by
  rw [card_parallel_questions_left, repeatedSize]
  omega

theorem right_card_le_repeatedSize_right
    (n : ℕ) :
    Fintype.card (Fin n → Y) ≤ repeatedSize n (Fintype.card Y) := by
  rw [card_parallel_questions_right, repeatedSize]
  omega

theorem alphabet_card_le_repeatedSize_alphabet
    (n : ℕ) :
    Fintype.card (Fin n → S) ≤ repeatedSize n (Fintype.card S) := by
  rw [card_parallel_alphabet, repeatedSize]
  omega

theorem edge_card_le_repeatedSize_edge
    (n : ℕ) :
    Fintype.card (Fin n → E) ≤ repeatedSize n (Fintype.card E) := by
  rw [card_parallel_edges, repeatedSize]
  omega

end EdgeUniqueGame

end

end Games
