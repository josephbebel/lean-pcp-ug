import Games.Rao.Edge.SmallSupport

/-!
# The variable `(A, R_{-i})` with and without the target mask bit

Claim 30 of Rao, *Parallel Repetition in Projection Games and a Concentration Bound*, is stated for
the variable `(A, R_{-i})`, in which the mask bit `V_i` of the target coordinate is erased
(`edgeRaoPaperARMinusVar`). Some intermediate statements use the "branch" variable
`edgeRaoBranchPaperARMinusVar`, which is `(A, R_{-i})` paired with `V_i`. This file proves that the
two variables have the same conditional-fiber TV distance, for Alice's and for Bob's endpoint.
-/

namespace Games.Rao

noncomputable section

section
open Games.EdgeProjectionGame Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The Alice conditional-fiber TV distance of `(A, R_{-i})` is at most that of the branch
variable `((A, R_{-i}), V_i)`, since `(A, R_{-i})` is its first component (data processing). -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeftPaperARMinusCondFiberTv_le_branchPaperARMinusTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    G.edgeRaoLeftPaperARMinusCondFiberTv n σ S hS i ≤
      G.edgeRaoLeftBranchPaperARMinusCondFiberTv n σ S hS i := by
  classical
  let : Nonempty (((Fin n → Option A) × EdgeRaoR G n) × Bool) :=
    ⟨((fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none }), false)⟩
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Fine : ((Fin n → E) × (Fin n → Bool)) → E :=
    edgeRaoTargetEdge (E := E) i
  let Branch :
      ((Fin n → E) × (Fin n → Bool)) →
        ((Fin n → Option A) × EdgeRaoR G n) × Bool :=
    G.edgeRaoBranchPaperARMinusVar n σ S i
  let erase :
      ((Fin n → Option A) × EdgeRaoR G n) × Bool →
        (Fin n → Option A) × EdgeRaoR G n :=
    Prod.fst
  have h := FDist.condFiberTv_map_le μ Fine G.left Branch erase
  simpa [edgeRaoLeftPaperARMinusCondFiberTv, edgeRaoLeftBranchPaperARMinusCondFiberTv,
    edgeRaoBranchPaperARMinusVar, μ, Fine, Branch, erase] using h

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The Bob conditional-fiber TV distance of `(A, R_{-i})` is at most that of the branch
variable `((A, R_{-i}), V_i)`, since `(A, R_{-i})` is its first component (data processing). -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRightPaperARMinusCondFiberTv_le_branchPaperARMinusTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    G.edgeRaoRightPaperARMinusCondFiberTv n σ S hS i ≤
      G.edgeRaoRightBranchPaperARMinusCondFiberTv n σ S hS i := by
  classical
  let : Nonempty (((Fin n → Option A) × EdgeRaoR G n) × Bool) :=
    ⟨((fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none }), false)⟩
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Fine : ((Fin n → E) × (Fin n → Bool)) → E :=
    edgeRaoTargetEdge (E := E) i
  let Branch :
      ((Fin n → E) × (Fin n → Bool)) →
        ((Fin n → Option A) × EdgeRaoR G n) × Bool :=
    G.edgeRaoBranchPaperARMinusVar n σ S i
  let erase :
      ((Fin n → Option A) × EdgeRaoR G n) × Bool →
        (Fin n → Option A) × EdgeRaoR G n :=
    Prod.fst
  have h := FDist.condFiberTv_map_le μ Fine G.right Branch erase
  simpa [edgeRaoRightPaperARMinusCondFiberTv, edgeRaoRightBranchPaperARMinusCondFiberTv,
    edgeRaoBranchPaperARMinusVar, μ, Fine, Branch, erase] using h

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The branch variable `((A, R_{-i}), V_i)` and the variable `(A, R_{-i})` have the same Alice
conditional-fiber TV distance. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeftBranchPaperARMinusCondFiberTv_eq_paperARMinusTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    G.edgeRaoLeftBranchPaperARMinusCondFiberTv n σ S hS i =
      G.edgeRaoLeftPaperARMinusCondFiberTv n σ S hS i :=
  le_antisymm
    (G.edgeRaoLeftBranchPaperARMinusCondFiberTv_le_paperARMinusTv n σ S hS i)
    (G.edgeRaoLeftPaperARMinusCondFiberTv_le_branchPaperARMinusTv n σ S hS i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The branch variable `((A, R_{-i}), V_i)` and the variable `(A, R_{-i})` have the same Bob
conditional-fiber TV distance. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRightBranchPaperARMinusCondFiberTv_eq_paperARMinusTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    G.edgeRaoRightBranchPaperARMinusCondFiberTv n σ S hS i =
      G.edgeRaoRightPaperARMinusCondFiberTv n σ S hS i :=
  le_antisymm
    (G.edgeRaoRightBranchPaperARMinusCondFiberTv_le_paperARMinusTv n σ S hS i)
    (G.edgeRaoRightPaperARMinusCondFiberTv_le_branchPaperARMinusTv n σ S hS i)

end

end

end Games.Rao
