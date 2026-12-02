import UniqueGames.DKKMS.Reduction.Singled

/-!
# DKKMS Section 4.2: the folded instance `G_folded`

By the folding lemma of DKKMS §4.2 (proved in `UniqueGames.DKKMS.Reduction.Singled`), the folding
relation is an equivalence relation and the folded left vertex set

```
Ã = { 𝒞(U,L) | (U,L) ∈ A }
```

is a quotient.  This file forms it, fixes a representative subspace `R` for each class,
and defines the unfolding of an assignment to a class.

The paper fixes `R` "as guaranteed by" the folding lemma: "there may be more than one `R` per a
given class and we fix one arbitrarily for each `𝒞`".  Here the arbitrary choice is
`Quotient.out` followed by `reducedVertex`, which is a reduced representative of the class.

Unfolding is available at every member of the class, not just at the chosen representative,
because of `repSpace_inf`: the representative meets each member's equation space trivially, by a
dimension count against that member's own `L ∩ H_U = {0}`.
-/

noncomputable section

namespace UniqueGames.DKKMS

open Boolean Boolean

namespace ThreeLin

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]
variable {inst : ThreeLin ι E} {k ell : ℕ}

/-! ## The quotient -/

/-- The folding relation is an equivalence relation on `A`, by the folding lemma of DKKMS §4.2.
-/
def foldSetoid (hthin : inst.PairwiseThin) (k ell : ℕ) : Setoid (AVertex inst k ell) where
  r := FoldRel
  iseqv := ⟨FoldRel.refl, FoldRel.symm, fun hab hbc => foldRel_trans_of_regular hthin hab hbc⟩

/-- `Ã`, the folded left vertex set. -/
def FoldedVertex (hthin : inst.PairwiseThin) (k ell : ℕ) : Type _ :=
  Quotient (foldSetoid hthin k ell)

namespace FoldedVertex
open Grassmann

variable {hthin : inst.PairwiseThin}

/-- The class of a vertex. -/
def mk (a : AVertex inst k ell) : FoldedVertex hthin k ell :=
  Quotient.mk (foldSetoid hthin k ell) a

theorem mk_eq_mk_iff {a b : AVertex inst k ell} :
    (mk a : FoldedVertex hthin k ell) = mk b ↔ FoldRel a b :=
  Quotient.eq (r := foldSetoid hthin k ell)

/-- An arbitrarily chosen member of the class. -/
def rep (c : FoldedVertex hthin k ell) : AVertex inst k ell :=
  Quotient.out c

theorem mk_rep (c : FoldedVertex hthin k ell) : (mk c.rep : FoldedVertex hthin k ell) = c :=
  Quotient.out_eq c

/-- The representative subspace `R` of a class: the reduced representative of the chosen member.
Assignments to the folded vertex are the linear functions on this subspace. -/
def repSpace (c : FoldedVertex hthin k ell) : Submodule F2 (Space ι) :=
  (reducedVertex c.rep).L

theorem finrank_repSpace (c : FoldedVertex hthin k ell) :
    Module.finrank F2 c.repSpace = ell :=
  (reducedVertex c.rep).finrank_L

/-- Membership in the class, expressed through the representative subspace.  This is the folding
lemma's characterization transported to the quotient. -/
theorem sup_eq_of_mk_eq {c : FoldedVertex hthin k ell} {a : AVertex inst k ell}
    (h : (mk a : FoldedVertex hthin k ell) = c) :
    a.L ⊔ a.H = c.repSpace ⊔ a.H := by
  have hrel : FoldRel c.rep a := mk_eq_mk_iff.1 (by rw [mk_rep, h])
  exact sup_eq_of_foldRel hthin hrel

/-- **The representative is usable at every member of the class.**  It meets each member's
equation space trivially, so the `(H_U, h_U)`-extension of an assignment is available there. -/
theorem repSpace_inf {c : FoldedVertex hthin k ell} {a : AVertex inst k ell}
    (h : (mk a : FoldedVertex hthin k ell) = c) :
    c.repSpace ⊓ a.H = ⊥ :=
  inf_eq_bot_of_sup_eq (sup_eq_of_mk_eq h)
    (by rw [finrank_repSpace, a.finrank_L]) a.L_inf

/-- Each member of the class sits inside the representative plus that member's equation space,
which is what the unfolded assignment is restricted along. -/
theorem le_sup_repSpace {c : FoldedVertex hthin k ell} {a : AVertex inst k ell}
    (h : (mk a : FoldedVertex hthin k ell) = c) :
    a.L ≤ c.repSpace ⊔ a.H := by
  rw [← sup_eq_of_mk_eq h]
  exact le_sup_left

/-! ## Unfolding a folded assignment -/

/-- **Definition (Unfolding), folded form.**  An assignment `σ` to the class `c` is a linear
function on `c.repSpace`; its unfolding at a member `(U, L)` of the class is the restriction to
`L` of the `(H_U, h_U)`-extension of `σ`. -/
def unfold {c : FoldedVertex hthin k ell} (σ : LocalFun c.repSpace) {a : AVertex inst k ell}
    (h : (mk a : FoldedVertex hthin k ell) = c) : LocalFun a.L :=
  unfoldAt (repSpace_inf h) σ (le_sup_repSpace h)

/-- **The unfolding claim of DKKMS §4.2, for the folded instance.**  Two members of the same
class unfold the same assignment consistently on any common subspace.

The hypothesis `c.repSpace ⊓ (a.H ⊔ b.H) = ⊥` is the paper's parenthetical "`g` exists since
`R ∩ H = {0}`" for `H = H_{U₁} + H_{U₂}`.  It does not follow from the `AVertex` data, which only
records `L ∩ H_U = {0}` for a single tuple, so it is a hypothesis here.

`ThreeLin.generalPosition` proves `GeneralPosition c`, which is this hypothesis for every pair of
members of every class, from `mem_classEqSpace_of_reduced` and the singled-out coordinates claim of
§4.3.  The class-coherence argument of `UniqueGames.DKKMS.Machine.Class.Coherence` discharges the
hypothesis with `generalPosition c a b ha hb`. -/
theorem unfold_agree {c : FoldedVertex hthin k ell} (σ : LocalFun c.repSpace)
    {a b : AVertex inst k ell} (ha : (mk a : FoldedVertex hthin k ell) = c)
    (hb : (mk b : FoldedVertex hthin k ell) = c)
    (hRH : c.repSpace ⊓ (a.H ⊔ b.H) = ⊥)
    {D : Submodule F2 (Space ι)} (hDa : D ≤ a.L) (hDb : D ≤ b.L) :
    resLE hDa (unfold σ ha) = resLE hDb (unfold σ hb) :=
  unfoldAt_agree_of_regular hthin a.legit b.legit a.legitB b.legitB
    (repSpace_inf ha) (repSpace_inf hb) hRH σ (le_sup_repSpace ha) (le_sup_repSpace hb) hDa hDb

end FoldedVertex

end ThreeLin

end UniqueGames.DKKMS
