import UniqueGames.DKKMS.Reduction.Folding
import UniqueGames.DKKMS.AgreementTest.TwoToTwo

/-!
# The unfolded constraint graph (Section 4.2 of DKKMS)

In Section 4.2 of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a Proof of the 2-to-1 Games
Conjecture?*, the unfolded instance is a bipartite constraint graph
`G_unfolded = (A, B, E, Π, Σ_A, Σ_B)`:

```
A = { (U, L) | U ∈ 𝒰, L ∈ Gr(X_U, ℓ), L ∩ H_U = {0} }
B = { (V, L') | V ∈ 𝒱, L' ∈ Gr(X_V, ℓ-1) }
```

with `Σ_A` the linear functions on `L`, `Σ_B` the linear functions on `L'`, and the constraint on
an edge accepting `(σ, σ')` exactly when `σ|_{L'} = σ'`.

`A` is `ThreeLin.AVertex`.  This file adds the coordinate subspaces `X_V` (`coordSpace`), the
`B` side (`BVertex`) and the edge constraint, and proves the paper's structural claim about it:
the constraint is `2`-to-`1` (`Edge.card_accepts`).  Every assignment to the `B` side is accepted
against exactly two assignments to the `A` side, because `L'` has codimension one in `L`.

The count is `card_fiber_resLE`, which proves the linear algebra (restriction along a
codimension-one inclusion is surjective with a one-dimensional kernel).
-/

noncomputable section

namespace UniqueGames.DKKMS

open Boolean Boolean

namespace ThreeLin
open Grassmann

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]
variable {inst : ThreeLin ι E}

/-! ## Coordinate subspaces -/

/-- `X_V`, the vectors supported on a set `V` of variables.  `X_U` is the special case
`varSpace U = coordSpace (U.biUnion vars)`. -/
def coordSpace (V : Finset ι) : Submodule F2 (Space ι) where
  carrier := {v | ∀ i, i ∉ V → v i = 0}
  add_mem' {v v'} hv hv' := by
    intro i hi
    simp [hv i hi, hv' i hi]
  zero_mem' := by
    intro i _
    rfl
  smul_mem' c v hv := by
    intro i hi
    simp [hv i hi]

omit [DecidableEq ι] [Fintype ι] [DecidableEq E] in
theorem mem_coordSpace {V : Finset ι} {v : Space ι} :
    v ∈ coordSpace (ι := ι) V ↔ ∀ i, i ∉ V → v i = 0 :=
  Iff.rfl

/-- `e_j`, the `{0,1}`-indicator of a single variable: the standard basis vector of `F₂ⁿ` at
`j`.  The paper writes `e_a` in the proof of the auxiliary lemma of Section 5.2.

It is used in Section 5.1 (`UniqueGames.DKKMS.Completeness.ClassAssignment`, as the vector that
flips one variable of a failed equation) and in Section 5.2
(`UniqueGames.DKKMS.Soundness.LemAux`, as the basis vector a hyperplane must miss). -/
def unitVec (j : ι) : Space ι := fun i => if i = j then 1 else 0

omit [Fintype ι] [DecidableEq E] in
@[simp] theorem unitVec_apply (j i : ι) : unitVec j i = if i = j then (1 : F2) else 0 := rfl

omit [Fintype ι] [DecidableEq E] in
/-- `X_U` is the coordinate subspace of the variables occurring in `U`. -/
theorem varSpace_eq_coordSpace (inst : ThreeLin ι E) (U : Finset E) :
    inst.varSpace U = coordSpace (U.biUnion inst.vars) := by
  ext v
  rw [inst.mem_varSpace, mem_coordSpace]

/-! ## The `B` side -/

/-- A right vertex `(V, L') ∈ B`: a set of variables together with an `(ℓ-1)`-dimensional
subspace of `X_V`. -/
structure BVertex (ι : Type*) [DecidableEq ι] (ell : ℕ) where
  /-- The set of variables. -/
  V : Finset ι
  /-- The subspace. -/
  L : Submodule F2 (Space ι)
  /-- It has dimension `ℓ - 1`. -/
  finrank_L : Module.finrank F2 L = ell - 1
  /-- It is supported on `V`. -/
  L_le : L ≤ coordSpace V

/-! ## Edges and their constraint -/

variable {k ell : ℕ}

/-- An edge of the unfolded graph: a pair of vertices whose subspaces are nested.  The paper
samples `L' ∈ Gr(X_V, ℓ-1)` and then `L ∈ Gr(X_U, ℓ)` containing it, which is exactly this
containment. -/
structure Edge (inst : ThreeLin ι E) (k ell : ℕ) where
  /-- The left endpoint. -/
  left : AVertex inst k ell
  /-- The right endpoint. -/
  right : BVertex ι ell
  /-- The right subspace lies inside the left one. -/
  nested : right.L ≤ left.L

/-- The constraint on an edge: the assignment to `L` restricts to the assignment to `L'`. -/
def Edge.Accepts (edge : Edge inst k ell) (σ : LocalFun edge.left.L)
    (σ' : LocalFun edge.right.L) : Prop :=
  resLE edge.nested σ = σ'

omit [Fintype ι] [DecidableEq E] in
/-- Along an edge the two dimensions differ by one, provided `ℓ ≥ 1`. -/
theorem Edge.finrank_succ (edge : Edge inst k ell) (hell : 1 ≤ ell) :
    Module.finrank F2 edge.left.L = Module.finrank F2 edge.right.L + 1 := by
  rw [edge.left.finrank_L, edge.right.finrank_L]
  omega

variable [Finite (Space ι)]

omit [Fintype ι] [DecidableEq E] in
/-- **The constraints of `G_unfolded` are `2`-to-`1`.**  Every assignment to the `B` endpoint is
accepted against exactly two assignments to the `A` endpoint. -/
theorem Edge.card_accepts (edge : Edge inst k ell) (hell : 1 ≤ ell)
    (σ' : LocalFun edge.right.L) :
    Nat.card {σ : LocalFun edge.left.L // edge.Accepts σ σ'} = 2 :=
  card_fiber_resLE edge.nested (edge.finrank_succ hell) σ'

omit [Fintype ι] [DecidableEq E] [Finite (Space ι)] in
/-- In particular the constraint is satisfiable: some assignment to `L` restricts to any given
assignment to `L'`. -/
theorem Edge.exists_accepts (edge : Edge inst k ell) (σ' : LocalFun edge.right.L) :
    ∃ σ : LocalFun edge.left.L, edge.Accepts σ σ' :=
  resMap_surjective edge.nested σ'

end ThreeLin

end UniqueGames.DKKMS
