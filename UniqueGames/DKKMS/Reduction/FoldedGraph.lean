import UniqueGames.DKKMS.Reduction.Folded
import UniqueGames.DKKMS.Reduction.Graph

/-!
# DKKMS Section 4.2: edges and constraints of `G_folded`

> The constraints in `G_folded` are defined to be the aggregate of the constraints in
> `G_unfolded`: a constraint between `𝒞` and `(V,L')` accepts a pair of assignments `(σ, σ')` if
> the unfolding of `σ` satisfies *all* of the constraints between members of `𝒞` and the
> assignment `σ'` for `(V,L')`.
>
> It is clear that the constraints are *at most* `2:1` but it might seem that some or many of the
> constraints are completely unsatisfiable.  The following claim implies that this is not the
> case.

The claim in question is the unfolding claim of §4.2 (`FoldedVertex.unfold_agree`). It implies
that the aggregate constraint, which quantifies over every member of the class adjacent to
`(V,L')`, collapses to the single constraint at any one of them (`FoldedEdge.accepts_iff`).  The
folded constraint therefore inherits the `2`-to-`1` count of the unfolded constraint.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Boolean

/-! ## Two generic facts about local functions -/

universe u

section LocalFunFacts

variable {V : Type u} [AddCommGroup V] [Module F2 V]

/-- A local function is determined by its restrictions to two subspaces that span it. -/
theorem eq_of_resLE_eq_of_sup_le {S P Q : Submodule F2 V} (hP : P ≤ S) (hQ : Q ≤ S)
    (hspan : S ≤ P ⊔ Q) {F G : LocalFun S}
    (hFP : resLE hP F = resLE hP G) (hFQ : resLE hQ F = resLE hQ G) : F = G := by
  ext z
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 (hspan z.2)
  have hzeq : z = (⟨x, hP hx⟩ : S) + ⟨y, hQ hy⟩ := Subtype.ext (by simpa using hxy.symm)
  have hFx : F ⟨x, hP hx⟩ = G ⟨x, hP hx⟩ := congrFun (congrArg DFunLike.coe hFP) ⟨x, hx⟩
  have hFy : F ⟨y, hQ hy⟩ = G ⟨y, hQ hy⟩ := congrFun (congrArg DFunLike.coe hFQ) ⟨y, hy⟩
  rw [hzeq, map_add, map_add, hFx, hFy]

/-- The alphabet on an `m`-dimensional subspace has `2^m` elements. -/
theorem card_localFun [Finite V] (L : Submodule F2 V) :
    Nat.card (LocalFun L) = 2 ^ Module.finrank F2 L := by
  classical
  have : Fintype (LocalFun L) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F2) (V := LocalFun L),
    Subspace.dual_finrank_eq]
  congr 1

end LocalFunFacts

namespace ThreeLin

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]
variable {inst : ThreeLin ι E} {k ell : ℕ} {hthin : inst.PairwiseThin}

/-! ## General position of a class

The unfolding claim of §4.2 needs the class representative to meet the joint equation space of two
members trivially.  This is the paper's parenthetical "`g` exists since `R ∩ H = {0}`".

It is not a hypothesis of the construction: `generalPosition` below proves it for every class,
from §4.3 (the singled-out coordinates claim, plus `mem_classEqSpace_of_reduced`).  The predicate
is kept as a definition because it names the property the paper appeals to.
-/

/-- The class representative meets the joint equation space of any two members trivially. -/
def GeneralPosition (c : FoldedVertex hthin k ell) : Prop :=
  ∀ a b : AVertex inst k ell, (FoldedVertex.mk a : FoldedVertex hthin k ell) = c →
    (FoldedVertex.mk b : FoldedVertex hthin k ell) = c → c.repSpace ⊓ (a.H ⊔ b.H) = ⊥

omit [DecidableEq E] in
/-- A vertex's own reduced representative meets its equation space trivially.  Same dimension
count as `Folded.repSpace_inf`, applied to `reducedVertex` rather than to the class
representative. -/
theorem reducedVertex_inf (a : AVertex inst k ell) : (reducedVertex a).L ⊓ a.H = ⊥ :=
  inf_eq_bot_of_sup_eq (reducedVertex_span a)
    (by rw [(reducedVertex a).finrank_L, a.finrank_L]) a.L_inf

/-! ### Unfolding along a vertex's own reduced representative

`unfoldAt` needs three facts about the space it extends from: transversality, that the target sits
inside the extension, and that the extension is no larger than the target's span.  For the class
representative these are `FoldedVertex.repSpace_inf`, `le_sup_repSpace` and `sup_eq_of_mk_eq`.
The same three facts hold for `a`'s own reduced representative `R_a = (reducedVertex a).L`, at `a`
itself and at any `b` related to `a` — including a `b` whose tuple has a *different* size, which
the class-based forms cannot express because the quotient is taken at a single `k`.  Together with
`unfoldAt_bijective` and `reducedVertex_inf_sup` this is a class-free presentation of the folded
alphabet transport. -/

omit [DecidableEq E] in
theorem reducedVertex_le_sup (a : AVertex inst k ell) : a.L ≤ (reducedVertex a).L ⊔ a.H :=
  le_sup_left.trans (le_of_eq (reducedVertex_span a))

omit [DecidableEq E] in
theorem reducedVertex_sup_le (a : AVertex inst k ell) :
    (reducedVertex a).L ⊔ a.H ≤ a.L ⊔ a.H :=
  le_of_eq (reducedVertex_span a).symm

omit [DecidableEq E] in
theorem reducedVertex_finrank_eq (a : AVertex inst k ell) :
    Module.finrank F2 (reducedVertex a).L = Module.finrank F2 a.L := by
  rw [(reducedVertex a).finrank_L, a.finrank_L]

theorem reducedVertex_inf_of_foldRel (hthin : inst.PairwiseThin) {k k' : ℕ}
    (a : AVertex inst k ell) (b : AVertex inst k' ell) (hrel : FoldRel a b) :
    (reducedVertex a).L ⊓ b.H = ⊥ :=
  inf_eq_bot_of_sup_eq (sup_eq_of_foldRel hthin hrel)
    (by rw [(reducedVertex a).finrank_L, b.finrank_L]) b.L_inf

theorem reducedVertex_le_sup_of_foldRel (hthin : inst.PairwiseThin) {k k' : ℕ}
    (a : AVertex inst k ell) (b : AVertex inst k' ell) (hrel : FoldRel a b) :
    b.L ≤ (reducedVertex a).L ⊔ b.H :=
  le_sup_left.trans (le_of_eq (sup_eq_of_foldRel hthin hrel))

theorem reducedVertex_sup_le_of_foldRel (hthin : inst.PairwiseThin) {k k' : ℕ}
    (a : AVertex inst k ell) (b : AVertex inst k' ell) (hrel : FoldRel a b) :
    (reducedVertex a).L ⊔ b.H ≤ b.L ⊔ b.H :=
  le_of_eq (sup_eq_of_foldRel hthin hrel).symm

omit [DecidableEq E] in
theorem reducedVertex_finrank_eq_of_foldRel {k k' : ℕ}
    (a : AVertex inst k ell) (b : AVertex inst k' ell) :
    Module.finrank F2 (reducedVertex a).L = Module.finrank F2 b.L := by
  rw [(reducedVertex a).finrank_L, b.finrank_L]

/-- **`GeneralPosition` holds for every class.**  The paper's parenthetical "`g` exists since
`R ∩ H = {0}`" is not an extra assumption on how `𝒰` is drawn: it follows from §4.3.

The argument.  Let `u ∈ R ∩ (H_a + H_b)`.  Since `R + H_a = L_a + H_a = R_a + H_a` (where `R_a` is
`a`'s own reduced representative — `sup_eq_of_mk_eq` and `reducedVertex_span`), write
`u = u' + h` with `u' ∈ R_a` and `h ∈ H_a`.  Then `u' = u + h` still lies in `H_a + H_b`, so
`mem_classEqSpace_of_reduced` — applied to the reduced pair `(u', 0)`, which is legitimate because
the singled-out coordinates claim of §4.3 identifies the two singled-out sets — puts `u'` in `H_𝒞`,
hence in `H_a` by `classEqSpace_le_eqSpace`.  But `R_a ∩ H_a = 0`, so `u' = 0` and `u = h ∈ H_a`;
and `R ∩ H_a = 0` by `repSpace_inf`, so `u = 0`.

Note the asymmetry: `b` enters only through `FoldRel a b`, which is what makes the singled-out
sets agree.  That is the content §4.3 supplies and the paper leaves implicit. -/
theorem generalPosition (c : FoldedVertex hthin k ell) : GeneralPosition c := by
  classical
  intro a b ha hb
  refine le_antisymm ?_ bot_le
  intro u hu
  obtain ⟨huR, huH⟩ := Submodule.mem_inf.1 hu
  -- `R + H_a = R_a + H_a`, so `u` decomposes along `a`'s own reduced representative
  have hsup : c.repSpace ⊔ a.H = (reducedVertex a).L ⊔ a.H :=
    (FoldedVertex.sup_eq_of_mk_eq ha).symm.trans (reducedVertex_span a)
  obtain ⟨u', hu', h, hh, rfl⟩ :=
    Submodule.mem_sup.1 (hsup ▸ Submodule.mem_sup_left huR)
  -- the reduced part still lies in the joint equation space
  have hu'mem : u' ∈ a.H ⊔ b.H := by
    have hcancel : u' = (u' + h) + h := by
      rw [add_assoc, add_self_eq_zero, add_zero]
    rw [hcancel]
    exact Submodule.add_mem _ huH (Submodule.mem_sup_left hh)
  -- singled-out coordinates claim (§4.3): the two class members have the same singled-out set
  have hrel : FoldRel a b := FoldedVertex.mk_eq_mk_iff.1 (ha.trans hb.symm)
  have hI : singledSet inst a.U (reducedVertex a).L
      = singledSet inst b.U (reducedVertex b).L :=
    singledSet_eq_of_foldRel_of_regular hthin (reducedVertex a).legitB
      (reducedVertex b).legitB (foldRel_reducedVertex hrel)
  -- so the reduced part lands in `H_𝒞ᵃ ≤ H_a`
  have hcls := mem_classEqSpace_of_reduced hthin a.legit b.legit a.legitB b.legitB hI
    hu' (Submodule.zero_mem (reducedVertex b).L)
    (reducedVertex_reduced a u' hu') (Reduced.zero _ _)
    (reducedVertex_le a hu') (Submodule.zero_mem _) (by rwa [add_zero])
  have hu'H : u' ∈ a.H :=
    classEqSpace_le_eqSpace hthin a.legitB (by rwa [add_zero] at hcls)
  -- but `R_a ∩ H_a = 0`
  have hu'0 : u' = 0 := by
    have hmem : u' ∈ (reducedVertex a).L ⊓ a.H := Submodule.mem_inf.2 ⟨hu', hu'H⟩
    rw [reducedVertex_inf a] at hmem
    simpa using hmem
  -- and `R ∩ H_a = 0`
  subst hu'0
  have hh0 : h = 0 := by
    have hmem : h ∈ c.repSpace ⊓ a.H := by
      refine Submodule.mem_inf.2 ⟨?_, hh⟩
      rwa [zero_add] at huR
    rw [FoldedVertex.repSpace_inf ha] at hmem
    simpa using hmem
  simp [hh0]

omit [DecidableEq E] in
/-- **General position against a reduced representative, without the quotient.**  If `a` and `b`
are related then `a`'s own reduced representative meets the joint equation space trivially.

This is `generalPosition` with `c.repSpace` replaced by `(reducedVertex a).L` — the same argument,
one step shorter because the decomposition of `u` along `R_a + H_a` is trivial.  Unlike the
class-based form it is available for vertices of *different* tuple sizes, the quotient living at a
single `k`. -/
theorem reducedVertex_inf_sup (hthin : inst.PairwiseThin) {k k' : ℕ}
    (a : AVertex inst k ell) (b : AVertex inst k' ell) (hrel : FoldRel a b) :
    (reducedVertex a).L ⊓ (a.H ⊔ b.H) = ⊥ := by
  classical
  refine le_antisymm ?_ bot_le
  intro u hu
  obtain ⟨huR, huH⟩ := Submodule.mem_inf.1 hu
  -- singled-out coordinates claim (§4.3): the two reduced representatives single out the same
  -- coordinates
  have hI : singledSet inst a.U (reducedVertex a).L
      = singledSet inst b.U (reducedVertex b).L :=
    singledSet_eq_of_foldRel_of_regular hthin (reducedVertex a).legitB
      (reducedVertex b).legitB (foldRel_reducedVertex hrel)
  have hcls := mem_classEqSpace_of_reduced hthin a.legit b.legit a.legitB b.legitB hI
    huR (Submodule.zero_mem (reducedVertex b).L)
    (reducedVertex_reduced a u huR) (Reduced.zero _ _)
    (reducedVertex_le a huR) (Submodule.zero_mem _) (by rwa [add_zero])
  have huH' : u ∈ a.H :=
    classEqSpace_le_eqSpace hthin a.legitB (by rwa [add_zero] at hcls)
  have hmem : u ∈ (reducedVertex a).L ⊓ a.H := Submodule.mem_inf.2 ⟨huR, huH'⟩
  rw [reducedVertex_inf a] at hmem
  simpa using hmem

/-! ## Edges of the folded graph -/

/-- An edge of `G_folded`: a class, a right vertex, and a witness that some member of the class
is adjacent to it.  The paper notes that such a witness always exists, since the folded edges are
images of unfolded ones. -/
structure FoldedEdge (hthin : inst.PairwiseThin) (k ell : ℕ) where
  /-- The folded left endpoint. -/
  left : FoldedVertex hthin k ell
  /-- The right endpoint. -/
  right : BVertex ι ell
  /-- A member of the class adjacent to the right endpoint. -/
  witness : AVertex inst k ell
  /-- The witness does lie in the class. -/
  witness_mem : (FoldedVertex.mk witness : FoldedVertex hthin k ell) = left
  /-- The witness is adjacent to the right endpoint. -/
  nested : right.L ≤ witness.L

namespace FoldedEdge

variable (edge : FoldedEdge hthin k ell)

/-- **The aggregate constraint.**  Every member of the class adjacent to the right endpoint must
have its unfolding restrict to `σ'`. -/
def Accepts (σ : LocalFun edge.left.repSpace) (σ' : LocalFun edge.right.L) : Prop :=
  ∀ (a : AVertex inst k ell) (ha : (FoldedVertex.mk a : FoldedVertex hthin k ell) = edge.left),
    ∀ hnest : edge.right.L ≤ a.L, resLE hnest (FoldedVertex.unfold σ ha) = σ'

/-- The total projection represented by the aggregate folded constraint. -/
def projection (σ : LocalFun edge.left.repSpace) : LocalFun edge.right.L :=
  resLE edge.nested (FoldedVertex.unfold σ edge.witness_mem)

/-- **Consequence of the unfolding claim.**  The aggregate constraint collapses to the
constraint at the witness: quantifying over all adjacent members of the class costs nothing,
because they all unfold consistently on the right endpoint's subspace. -/
theorem accepts_iff (σ : LocalFun edge.left.repSpace)
    (σ' : LocalFun edge.right.L) :
    edge.Accepts σ σ' ↔ resLE edge.nested (FoldedVertex.unfold σ edge.witness_mem) = σ' := by
  constructor
  · intro h
    exact h edge.witness edge.witness_mem edge.nested
  · intro h a ha hnest
    rw [← h]
    exact FoldedVertex.unfold_agree σ ha edge.witness_mem
      (generalPosition edge.left a edge.witness ha edge.witness_mem) hnest edge.nested

/-! ## The folded constraints are `2`-to-`1`

The paper says the folded constraints are "at most `2:1`" and then argues (via the unfolding claim)
that they are not over-constrained.  Both halves hold: `accepts_iff` collapses the
aggregate to the witness, and unfolding is a bijection `LocalFun R ≃ LocalFun L_witness`, so the
count is inherited from `Edge.card_accepts`. -/

omit [DecidableEq E] in
/-- **Unfolding an assignment on a representative subspace is injective.**  Two assignments with
the same unfolding at `L` have extensions that agree on `L` (by hypothesis) and on `H_U` (both
restrict to `h_U` there), hence on `L + H_U = R + H_U`, which is the whole domain.

Stated for a bare representative subspace `R`, with no reference to a folded class: `hsup` is the
only thing the class supplies (`FoldedVertex.sup_eq_of_mk_eq`), so the same statement is available
for an `R` produced by `reducedVertex` rather than by `repSpace`. -/
theorem unfoldAt_injective {R L : Submodule F2 (Space ι)} {U : Finset E}
    (hR : R ⊓ inst.eqSpace U = ⊥) (hL : L ≤ R ⊔ inst.eqSpace U)
    (hsup : R ⊔ inst.eqSpace U ≤ L ⊔ inst.eqSpace U) :
    Function.Injective (fun σ : LocalFun R => unfoldAt hR σ hL) := by
  intro σ₁ σ₂ heq
  have hLres : resLE hL (unfoldFull hR σ₁) = resLE hL (unfoldFull hR σ₂) := heq
  have hH : resLE (le_sup_right : inst.eqSpace U ≤ R ⊔ inst.eqSpace U) (unfoldFull hR σ₁)
      = resLE (le_sup_right : inst.eqSpace U ≤ R ⊔ inst.eqSpace U) (unfoldFull hR σ₂) := by
    rw [unfoldFull, unfoldFull, extend_restrict_right, extend_restrict_right]
  have hfull := eq_of_resLE_eq_of_sup_le hL
    (le_sup_right : inst.eqSpace U ≤ R ⊔ inst.eqSpace U) hsup hLres hH
  have hRres := congrArg (resLE (le_sup_left : R ≤ R ⊔ inst.eqSpace U)) hfull
  rwa [unfoldFull, unfoldFull, extend_restrict_left, extend_restrict_left] at hRres

/-- **Unfolding a class assignment at a member is injective.** -/
theorem unfold_injective {c : FoldedVertex hthin k ell} {a : AVertex inst k ell}
    (h : (FoldedVertex.mk a : FoldedVertex hthin k ell) = c) :
    Function.Injective (fun σ : LocalFun c.repSpace => FoldedVertex.unfold σ h) :=
  unfoldAt_injective (FoldedVertex.repSpace_inf h) (FoldedVertex.le_sup_repSpace h)
    (le_of_eq (FoldedVertex.sup_eq_of_mk_eq h).symm)

variable [Finite (Space ι)]

omit [DecidableEq E] in
/-- Unfolding is a *bijection* onto the member's assignments: injective by `unfoldAt_injective`,
and both alphabets have `2^ℓ` elements. -/
theorem unfoldAt_bijective {R L : Submodule F2 (Space ι)} {U : Finset E}
    (hR : R ⊓ inst.eqSpace U = ⊥) (hL : L ≤ R ⊔ inst.eqSpace U)
    (hsup : R ⊔ inst.eqSpace U ≤ L ⊔ inst.eqSpace U)
    (hrank : Module.finrank F2 R = Module.finrank F2 L) :
    Function.Bijective (fun σ : LocalFun R => unfoldAt hR σ hL) := by
  classical
  have : Fintype (LocalFun R) := Fintype.ofFinite _
  have : Fintype (LocalFun L) := Fintype.ofFinite _
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨unfoldAt_injective hR hL hsup, ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_localFun, card_localFun, hrank]

/-- Unfolding a class assignment at a member is a bijection. -/
theorem unfold_bijective {c : FoldedVertex hthin k ell} {a : AVertex inst k ell}
    (h : (FoldedVertex.mk a : FoldedVertex hthin k ell) = c) :
    Function.Bijective (fun σ : LocalFun c.repSpace => FoldedVertex.unfold σ h) :=
  unfoldAt_bijective (FoldedVertex.repSpace_inf h) (FoldedVertex.le_sup_repSpace h)
    (le_of_eq (FoldedVertex.sup_eq_of_mk_eq h).symm)
    (by rw [FoldedVertex.finrank_repSpace, a.finrank_L])

/-- **The constraints of `G_folded` are `2`-to-`1`.**  `accepts_iff` reduces the aggregate to the
witness, `unfold_bijective` reindexes the class labels by the witness's labels, and
`card_fiber_resLE` counts. -/
theorem card_accepts (hell : 1 ≤ ell) (σ' : LocalFun edge.right.L) :
    Nat.card {σ : LocalFun edge.left.repSpace // edge.Accepts σ σ'} = 2 := by
  classical
  have hdim : Module.finrank F2 edge.witness.L = Module.finrank F2 edge.right.L + 1 := by
    rw [edge.witness.finrank_L, edge.right.finrank_L]
    omega
  have hcongr : Nat.card {σ : LocalFun edge.left.repSpace // edge.Accepts σ σ'}
      = Nat.card {f : LocalFun edge.witness.L // resLE edge.nested f = σ'} :=
    Nat.card_congr (Equiv.subtypeEquiv
      (Equiv.ofBijective _ (unfold_bijective edge.witness_mem))
      fun σ => edge.accepts_iff σ σ')
  rw [hcongr]
  exact card_fiber_resLE edge.nested hdim σ'

/-- Every fibre of the folded constraint's actual projection contains exactly two labels. -/
theorem card_projection (hell : 1 ≤ ell) (σ' : LocalFun edge.right.L) :
    Nat.card {σ : LocalFun edge.left.repSpace // edge.projection σ = σ'} = 2 := by
  have hdim : Module.finrank F2 edge.witness.L = Module.finrank F2 edge.right.L + 1 := by
    rw [edge.witness.finrank_L, edge.right.finrank_L]
    omega
  have hcongr : Nat.card {σ : LocalFun edge.left.repSpace // edge.projection σ = σ'}
      = Nat.card {f : LocalFun edge.witness.L // resLE edge.nested f = σ'} :=
    Nat.card_congr (Equiv.subtypeEquiv
      (Equiv.ofBijective _ (unfold_bijective edge.witness_mem)) fun _ => Iff.rfl)
  exact hcongr.trans (card_fiber_resLE edge.nested hdim σ')

omit [Finite (Space ι)] in
/-- In particular the aggregate constraint is satisfiable: some assignment to the class is
accepted against any given assignment to the right endpoint. -/
theorem exists_accepts (σ' : LocalFun edge.right.L) :
    ∃ σ : LocalFun edge.left.repSpace, edge.Accepts σ σ' := by
  classical
  have hRH : edge.left.repSpace ⊓ edge.witness.H = ⊥ :=
    FoldedVertex.repSpace_inf edge.witness_mem
  -- the right endpoint also meets the equation space trivially, being inside `L`
  have hbH : edge.right.L ⊓ edge.witness.H = ⊥ := by
    refine le_antisymm ?_ bot_le
    rw [← edge.witness.L_inf]
    exact inf_le_inf_right _ edge.nested
  -- prescribe the value on `L'` and on `H_U` simultaneously — the two meet trivially — and then
  -- extend to all of `R + H_U`
  have hle : edge.right.L ⊔ edge.witness.H ≤ edge.left.repSpace ⊔ edge.witness.H :=
    sup_le (edge.nested.trans (FoldedVertex.le_sup_repSpace edge.witness_mem)) le_sup_right
  obtain ⟨f, hf⟩ := resMap_surjective hle (extend hbH σ' (inst.eqFun edge.witness.U))
  refine ⟨resLE (le_sup_left : edge.left.repSpace ≤ _) f, ?_⟩
  rw [edge.accepts_iff]
  -- `f` is the `(H_U, h_U)`-extension of its own restriction to `R`
  have hfH : resLE (le_sup_right : edge.witness.H ≤ edge.left.repSpace ⊔ edge.witness.H) f
      = inst.eqFun edge.witness.U := by
    have h1 : resLE (le_sup_right : edge.witness.H ≤ edge.right.L ⊔ edge.witness.H)
        (resLE hle f) = inst.eqFun edge.witness.U := by
      rw [show resMap hle f = resLE hle f from rfl] at hf
      rw [hf]
      exact extend_restrict_right hbH σ' (inst.eqFun edge.witness.U)
    rw [resLE_trans] at h1
    exact h1
  have hfeq : f = extend hRH (resLE (le_sup_left : edge.left.repSpace ≤ _) f)
      (inst.eqFun edge.witness.U) := eq_extend hRH _ _ f rfl hfH
  -- both sides are the same restriction of `f`
  have hbL : resLE (le_sup_left : edge.right.L ≤ edge.right.L ⊔ edge.witness.H)
      (resLE hle f) = σ' := by
    rw [show resMap hle f = resLE hle f from rfl] at hf
    rw [hf]
    exact extend_restrict_left hbH σ' (inst.eqFun edge.witness.U)
  rw [resLE_trans] at hbL
  rw [FoldedVertex.unfold, unfoldAt, unfoldFull, ← hfeq, resLE_trans]
  exact hbL

end FoldedEdge

end ThreeLin

end UniqueGames.DKKMS
