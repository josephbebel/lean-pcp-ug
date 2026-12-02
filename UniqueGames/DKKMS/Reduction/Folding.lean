import UniqueGames.DKKMS.Reduction.Unfolding
import UniqueGames.DKKMS.Reduction.Regularity
import Grassmann.Graph.ZoomWindow

/-!
# The folding relation (Sections 4.2–4.3 of DKKMS)

In Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a Proof of the 2-to-1 Games Conjecture?*,
the unfolded constraint graph has left vertices

```
A = { (U, L) | U ∈ 𝒰, L ∈ Gr(X_U, ℓ), L ∩ H_U = {0} } ,
```

and the folded instance is obtained by collapsing `A` along

```
𝒞(U₀, L₀) = { (U, L) ∈ A | L + H_U + H_{U₀} = L₀ + H_U + H_{U₀} } .
```

This file introduces the vertex type `ThreeLin.AVertex` and that relation `ThreeLin.FoldRel`,
and proves what is elementary about it: it is reflexive and symmetric, and any two vertices
sharing a common representative `R` in the sense `L + H_U = R + H_U` are related.  The latter is
the `⊇` direction of the folding lemma of Section 4.2 (each class is
`{(U', L') ∈ A | L' + H_{U'} = R + H_{U'}}` for some `R`, and two classes are equal or disjoint).
It also defines the singled-out coordinates `I_U(L)` of Section 4.3 (`ThreeLin.singledSet`) and
the space `H_𝒞` (`ThreeLin.classEqSpace`).

The `⊆` direction and transitivity are `ThreeLin.exists_class_representative_of_regular` and
`ThreeLin.foldRel_trans_of_regular` in `UniqueGames.DKKMS.Reduction.Singled`; they need the
reduced-space construction of `UniqueGames.DKKMS.Reduction.Reduced` and the regularity
hypothesis `ThreeLin.PairwiseThin`.
-/

noncomputable section

namespace UniqueGames.DKKMS

open Boolean Boolean

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]

namespace ThreeLin

variable {inst : ThreeLin ι E} {k ell : ℕ}

/-! ## Vertices of the unfolded graph -/

/-- A left vertex `(U, L) ∈ A` of the unfolded constraint graph: a legitimate `k`-tuple of
equations together with an `ℓ`-dimensional subspace of `X_U` meeting `H_U` trivially.  The
condition `L ∩ H_U = {0}` is what makes the `(H_U, h_U)`-extension (used by the unfolding of
assignments) available.

The three conditions on `U` (`card_U`, `legit`, `legitB`) are exactly membership in
`𝒰 = legitTuples inst k` (`ThreeLin.mem_legitTuples`); they are stated separately so that
`AVertex` does not need `[Fintype E]`.  `card_U` is what makes `AVertex` the paper's `A`: without
it the type would contain legitimate tuples of every size, which no edge of `goodEdges` touches,
and the folded quotient would not have polynomial size.  With `card_U`, a single legitimate
`k`-tuple already gives `2^(k - ℓ)` classes (`FoldedVertexCount.two_pow_le_card_foldedVertex`);
dropping it would let the same argument run on legitimate tuples of any size.  The polynomial
bound is `FoldedVertexCount.card_foldedVertex_le_of_small_representatives`. -/
structure AVertex (inst : ThreeLin ι E) (k ell : ℕ) where
  /-- The tuple of equations. -/
  U : Finset E
  /-- It is a `k`-tuple: the paper's `U ∈ 𝒰`. -/
  card_U : U.card = k
  /-- Its equations are pairwise variable-disjoint: the paper's legitimacy condition (a). -/
  legit : inst.Legit U
  /-- No two variables from different equations of `U` co-occur in an equation of the instance:
  the paper's legitimacy condition (b). -/
  legitB : inst.LegitB U
  /-- The `ℓ`-dimensional subspace. -/
  L : Submodule F2 (Space ι)
  /-- It has dimension `ℓ`. -/
  finrank_L : Module.finrank F2 L = ell
  /-- It is supported on the variables of `U`. -/
  L_le : L ≤ inst.varSpace U
  /-- It meets the equation space trivially. -/
  L_inf : L ⊓ inst.eqSpace U = ⊥

omit [Fintype ι] [DecidableEq E] in
/-- An `A`-vertex is determined by its tuple and its subspace; the remaining fields are
propositions. -/
theorem AVertex.ext' {a b : AVertex inst k ell} (hU : a.U = b.U) (hL : a.L = b.L) : a = b := by
  cases a
  cases b
  cases hU
  cases hL
  rfl

namespace AVertex

/-- Abbreviation for the equation space of a vertex. -/
abbrev H (a : AVertex inst k ell) : Submodule F2 (Space ι) := inst.eqSpace a.U

/-- The unfolded span `L + H_U` of a vertex; it determines the vertex's class. -/
abbrev span (a : AVertex inst k ell) : Submodule F2 (Space ι) := a.L ⊔ a.H

end AVertex

/-! ## The folding relation -/

/-- The relation collapsed by folding: `(U, L)` and `(U', L')` agree once both equation spaces
are added, `L + H_U + H_{U'} = L' + H_U + H_{U'}`.

The two vertices may have different tuple sizes: nothing in the relation mentions `k`, and the
analysis in `UniqueGames.DKKMS.Reduction.Singled` (the singled-out claim of Section 4.3, the `⊆`
direction and transitivity) does not need the two sizes to agree.  The quotient `FoldedVertex`
is taken at a single `k`; the folding of `G_unfolded` only relates vertices of `𝒰`. -/
def FoldRel {k k' : ℕ} (a : AVertex inst k ell) (b : AVertex inst k' ell) : Prop :=
  a.L ⊔ a.H ⊔ b.H = b.L ⊔ a.H ⊔ b.H

namespace FoldRel

omit [Fintype ι] [DecidableEq E] in
theorem refl (a : AVertex inst k ell) : FoldRel a a := rfl

omit [Fintype ι] [DecidableEq E] in
theorem symm {k k' : ℕ} {a : AVertex inst k ell} {b : AVertex inst k' ell} (h : FoldRel a b) :
    FoldRel b a := by
  unfold FoldRel at h ⊢
  have hrw : ∀ {m m' : ℕ} (c : AVertex inst m ell) (d : AVertex inst m' ell),
      c.L ⊔ c.H ⊔ d.H = c.L ⊔ d.H ⊔ c.H := by
    intro m m' c d
    rw [sup_assoc, sup_assoc, sup_comm c.H d.H]
  rw [hrw b a, ← hrw a b]
  exact h.symm

end FoldRel

/-! ## The easy direction of the folding lemma -/

omit [Fintype ι] [DecidableEq E] in
/-- **Folding lemma (Section 4.2), the `⊇` direction.**  Two vertices sharing a representative
`R`, in the sense `L + H_U = R + H_U`, lie in the same class.  This is the direction the paper
calls "clear". -/
theorem foldRel_of_span_eq {k k' : ℕ} {a : AVertex inst k ell} {b : AVertex inst k' ell}
    {R : Submodule F2 (Space ι)}
    (ha : a.L ⊔ a.H = R ⊔ a.H) (hb : b.L ⊔ b.H = R ⊔ b.H) :
    FoldRel a b := by
  unfold FoldRel
  have hA : a.L ⊔ a.H ⊔ b.H = R ⊔ a.H ⊔ b.H := by rw [ha]
  have hB : b.L ⊔ a.H ⊔ b.H = R ⊔ a.H ⊔ b.H := by
    calc b.L ⊔ a.H ⊔ b.H = b.L ⊔ b.H ⊔ a.H := by
          rw [sup_assoc, sup_assoc, sup_comm a.H b.H]
      _ = R ⊔ b.H ⊔ a.H := by rw [hb]
      _ = R ⊔ a.H ⊔ b.H := by rw [sup_assoc, sup_assoc, sup_comm b.H a.H]
  rw [hA, hB]

omit [Fintype ι] [DecidableEq E] in
/-- A vertex is related to any vertex built on the same tuple whose subspace has the same
unfolded span. -/
theorem foldRel_of_sup_eq {k k' : ℕ} {a : AVertex inst k ell} {b : AVertex inst k' ell}
    (hU : a.U = b.U)
    (hL : a.L ⊔ a.H = b.L ⊔ b.H) : FoldRel a b := by
  have hH : a.H = b.H := by
    show inst.eqSpace a.U = inst.eqSpace b.U
    rw [hU]
  refine foldRel_of_span_eq (R := b.L ⊔ b.H) ?_ ?_
  · rw [hL, hH, sup_assoc, sup_idem]
  · rw [sup_assoc, sup_idem]

/-! ## Singled-out coordinates -/

/-- A coordinate `i` is *singled out* by `x` with respect to `U` when the equation of `U`
containing `i` has its other two variables agreeing with each other and disagreeing with `x i`.
Over `F₂` the "agreeing with each other" clause is automatic, so the condition reduces to the
other two coordinates differing from `x i`. -/
def SingledAt (inst : ThreeLin ι E) (U : Finset E) (x : Space ι) (i : ι) : Prop :=
  ∃ e ∈ U, i ∈ inst.vars e ∧ ∀ j ∈ inst.vars e, j ≠ i → x j ≠ x i

/-- `I_U(L)`, the coordinates singled out by some vector of `L` (the definition of singled-out
coordinates in Section 4.3). -/
def singledSet (inst : ThreeLin ι E) (U : Finset E) (L : Submodule F2 (Space ι)) : Set ι :=
  {i | ∃ x ∈ L, SingledAt inst U x i}

/-! The singled-out claim of Section 4.3, that members of a class single out the same
coordinates, is `ThreeLin.singledSet_eq_of_foldRel_of_regular` in
`UniqueGames.DKKMS.Reduction.Singled`.  It needs the regularity hypothesis `PairwiseThin` and the
reduced vectors of `UniqueGames.DKKMS.Reduction.Reduced`; no hypothesis-free form of it holds. -/

/-! ## The hard direction of the folding lemma -/

/-- The subspace spanned by the equations lying entirely inside the singled-out set: the paper's
`H_𝒞`. -/
def classEqSpace (inst : ThreeLin ι E) (U : Finset E) (L : Submodule F2 (Space ι)) :
    Submodule F2 (Space ι) :=
  Submodule.span F2 (inst.eqVec '' {e | (inst.vars e : Set ι) ⊆ singledSet inst U L})

/-! The `⊆` direction of the folding lemma, that every class has a representative `R` with
membership given by `L' + H_{U'} = R + H_{U'}`, is `ThreeLin.exists_class_representative_of_regular`
in `UniqueGames.DKKMS.Reduction.Singled`.  It needs the reduced representatives of
`UniqueGames.DKKMS.Reduction.Reduced` and the regularity hypothesis; no hypothesis-free form
holds. -/

/-! Transitivity, the "furthermore" clause of the folding lemma (two classes are equal or
disjoint), is `ThreeLin.foldRel_trans_of_regular` in `UniqueGames.DKKMS.Reduction.Singled`.  Like
the `⊆` direction it needs the reduced representatives and the regularity hypothesis. -/

end ThreeLin

end UniqueGames.DKKMS
