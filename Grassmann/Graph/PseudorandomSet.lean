import Grassmann.Graph.StarSet

/-!
# Definition 2.3 of Khot–Minzer–Safra: pseudorandom sets in the Grassmann graph

Khot, Minzer and Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), Definition 2.3.  For subspaces `A ⊆ B` of `F₂^k` the paper writes
`Gr_{k,ℓ}[A,B]` for the set of `ℓ`-dimensional subspaces `L` with `A ⊆ L ⊆ B` (`grSlice`), and
calls `S` `(r,ε)`-pseudorandom (`GrPseudorandom`) when every such slice with
`dim A + codim B ≤ r` has density at most `ε`.

This is the Grassmann-graph counterpart of `HPseudorandom` (Definition 2.5, for the tuple graph
`H`); Lemma 2.8 transfers pseudorandomness from one to the other.
-/

noncomputable section

namespace Grassmann

open Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

section Slice

variable [Finite V]

open Boolean
open Classical in
/-- The Grassmann slice `Gr_{k,ℓ}[A,B]`: the `ell`-dimensional subspaces between `A`
and `B`. -/
def grSlice (ell : ℕ) (A B : Submodule F2 V) : Finset (GrVertex ell V) :=
  Finset.univ.filter fun L => A ≤ (L : Submodule F2 V) ∧ (L : Submodule F2 V) ≤ B

open Boolean
open Classical in
theorem mem_grSlice {A B : Submodule F2 V} {L : GrVertex ell V} :
    L ∈ grSlice ell A B ↔ A ≤ (L : Submodule F2 V) ∧ (L : Submodule F2 V) ≤ B := by
  rw [grSlice, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

open Boolean
open Classical in
/-- TR18-006 Definition 2.3: the local density `μ_{in(A),out(B)}(S)`. -/
def grLocalDensity (S : Finset (GrVertex ell V)) (A B : Submodule F2 V) : ℝ :=
  ((S ∩ grSlice ell A B).card : ℝ) / ((grSlice ell A B).card : ℝ)

theorem grLocalDensity_nonneg (S : Finset (GrVertex ell V)) (A B : Submodule F2 V) :
    0 ≤ grLocalDensity S A B := by
  classical
  rw [grLocalDensity]
  positivity

/-- TR18-006 Definition 2.3: `S` is `(r,ε)`-pseudorandom when every slice `Gr_{k,ℓ}[A,B]`
with `A ≤ B` and `dim A + codim B ≤ r` has local density at most `ε`. -/
def GrPseudorandom (S : Finset (GrVertex ell V)) (r : ℕ) (eps : ℝ) : Prop :=
  ∀ A B : Submodule F2 V, A ≤ B →
    Module.finrank F2 A + submoduleCodim B ≤ r → grLocalDensity S A B ≤ eps

theorem GrPseudorandom.mono_rank {S : Finset (GrVertex ell V)} {r₁ r₂ : ℕ} {eps : ℝ}
    (hS : GrPseudorandom S r₂ eps) (hr : r₁ ≤ r₂) : GrPseudorandom S r₁ eps :=
  fun A B hAB hbudget => hS A B hAB (hbudget.trans hr)

theorem GrPseudorandom.mono_eps {S : Finset (GrVertex ell V)} {r : ℕ} {eps₁ eps₂ : ℝ}
    (hS : GrPseudorandom S r eps₁) (heps : eps₁ ≤ eps₂) : GrPseudorandom S r eps₂ :=
  fun A B hAB hbudget => (hS A B hAB hbudget).trans heps

/-- The whole Grassmann graph is the slice between `⊥` and `⊤`; applied to `GrPseudorandom`,
this bounds the global density of `S`. -/
theorem grSlice_bot_top : grSlice ell (⊥ : Submodule F2 V) (⊤ : Submodule F2 V) =
    (Finset.univ : Finset (GrVertex ell V)) := by
  classical
  ext L
  simp [mem_grSlice]

end Slice

end Grassmann
