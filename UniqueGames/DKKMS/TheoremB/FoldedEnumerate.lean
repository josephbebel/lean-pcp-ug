import UniqueGames.DKKMS.Reduction.Folded
import UniqueGames.DKKMS.Reduction.EqSpaceDim

/-!
# An explicit enumeration of the folded left vertices

The folded left vertex set `Ã = FoldedVertex hthin k ell` of the reduction of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS), "Towards a proof of the 2-to-1 Games Conjecture?", is a
`Quotient` of `AVertex inst k ell` (`UniqueGames.DKKMS.Reduction.Folded`).  An `AVertex` carries a
`Submodule F2 (Space ι)`, a bundled set, so this representation gives no executable equality test,
and `ThreeLin.foldedVertexEquivFin` numbers `Ã` by classical choice.

This file enumerates the folded vertices through a finite presented model.  A presented left vertex
replaces the subspace by a spanning tuple:

```
PVertex inst k ell = { (U, B) | U ∈ 𝒰, B : Fin ℓ → F₂ⁿ, … }
```

that is, the same data with `L` replaced by an `ℓ`-tuple of vectors spanning it.  Then:

* `PVertex` is a subtype of `Finset E × (Fin ℓ → Space ι)` cut out by a decidable predicate (§2),
  hence a `Fintype` with `DecidableEq`;
* the folding relation on `PVertex` is decidable (§3), because both sides of
  `L + H_U + H_{U'} = L' + H_U + H_{U'}` are spans of explicit finite lists of vectors, and
  membership in such a span is a finite search over coefficient vectors (§1);
* `toAVertex : PVertex → AVertex` is surjective (§4), since every `ℓ`-dimensional subspace has a
  basis, so the induced map `PClass = Quotient pSetoid → FoldedVertex` is a bijection (§5).

In this decidable model, §6 constructs a canonical representative (`canon`, with `canon_rel` and
`canon_eq_of_rel`), §7 the duplicate-free list of representatives `repList` and the class list
`foldedVertexList`, with

```
foldedVertexList_length :
  (foldedVertexList hthin k ell).length = Nat.card (FoldedVertex hthin k ell)
```

and §8 the numbering `foldedVertexEquivFin'` and the listing `FoldedVertexListing`, in which the
`q`-th class is named by a presented vertex.  §9 bounds the length of the list polynomially and
shows on an example that it is long.

## Decidable predicates

Two facts about the definitions of `UniqueGames.DKKMS.Reduction.ThreeLin`:

* `eqSpace U = span (eqVec '' U)` is a span of an explicit finite set, so `H_U` is presented
  directly, without computing a basis;
* `varSpace U = coordSpace (U.biUnion vars)` has membership `∀ i ∉ V, v i = 0`, a decidable
  coordinate test.

Since `Legit` and `LegitB` are bounded quantifications, every field of `AVertex` becomes a finite
search once `L` is replaced by a spanning tuple.
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators
open Boolean

namespace ThreeLin

namespace FoldedEnumerate

/-! ## §1  Membership in the span of a finite set of vectors is decidable

Over the finite field `F₂`, `x ∈ span S` for a `Finset` `S` is the existence of a coefficient
function `S → F₂`, a search over a finite type. -/

section Span

variable {ι : Type*} [Fintype ι]

/-- The `F₂`-span of a `Finset` of vectors, the presented form of a subspace of `F₂ⁿ`. -/
def spanF (S : Finset (Space ι)) : Submodule F2 (Space ι) :=
  Submodule.span F2 (S : Set (Space ι))

omit [Fintype ι] in
theorem mem_spanF {S : Finset (Space ι)} {x : Space ι} :
    x ∈ spanF S ↔
      ∃ c : ↥(S : Set (Space ι)) → F2, ∑ v : ↥(S : Set (Space ι)), c v • (v : Space ι) = x := by
  have h := Submodule.mem_span_range_iff_exists_fun (R := F2)
    (v := ((↑) : ↥(S : Set (Space ι)) → Space ι)) (x := x)
  rwa [Subtype.range_coe, ← spanF] at h

instance decidableMemSpanF (S : Finset (Space ι)) : DecidablePred (· ∈ spanF S) := fun _ =>
  decidable_of_iff _ mem_spanF.symm

omit [Fintype ι] in
theorem subset_spanF (S : Finset (Space ι)) {v : Space ι} (hv : v ∈ S) : v ∈ spanF S :=
  Submodule.subset_span hv

omit [Fintype ι] in
theorem spanF_le_iff {S T : Finset (Space ι)} : spanF S ≤ spanF T ↔ ∀ v ∈ S, v ∈ spanF T := by
  rw [spanF, Submodule.span_le]
  exact ⟨fun h v hv => h hv, fun h v hv => h v hv⟩

omit [Fintype ι] in
theorem spanF_eq_iff {S T : Finset (Space ι)} :
    spanF S = spanF T ↔ (∀ v ∈ S, v ∈ spanF T) ∧ (∀ v ∈ T, v ∈ spanF S) := by
  rw [le_antisymm_iff, spanF_le_iff, spanF_le_iff]

instance decidableSpanFEq (S T : Finset (Space ι)) : Decidable (spanF S = spanF T) :=
  decidable_of_iff _ spanF_eq_iff.symm

theorem spanF_union (S T : Finset (Space ι)) : spanF (S ∪ T) = spanF S ⊔ spanF T := by
  rw [spanF, spanF, spanF, Finset.coe_union, Submodule.span_union]

/-- The span of the image of a finite family is the span of its range. -/
theorem spanF_image_univ {n : Type*} [Fintype n] [DecidableEq n] (v : n → Space ι) :
    spanF (Finset.univ.image v) = Submodule.span F2 (Set.range v) := by
  rw [spanF, Finset.coe_image, Finset.coe_univ, Set.image_univ]

end Span

/-! ## §2  Presented vertices

`AVertex` with the subspace `L` replaced by an `ℓ`-tuple of vectors spanning it.  The conditions
are written as bounded quantifications over `Fin ℓ`, over `U`, and over coefficient vectors, so
that the whole predicate is decidable. -/

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]

/-- The conditions on `(U, B)`, in order: `|U| = k`; legitimacy conditions (a) and (b) on `U`; `B`
is linearly independent (so `span B` has dimension `ℓ`); each `B i` is supported on the variables
of `U`; and `span B ∩ H_U = {0}`, written as "a vector that is both a combination of `B` and a
combination of the equation indicators of `U` is zero". -/
def IsPVertex (inst : ThreeLin ι E) (k ell : ℕ) (p : Finset E × (Fin ell → Space ι)) : Prop :=
  p.1.card = k ∧ inst.Legit p.1 ∧ inst.LegitB p.1 ∧
    (∀ c : Fin ell → F2, ∑ i, c i • p.2 i = 0 → ∀ i, c i = 0) ∧
    (∀ i : Fin ell, ∀ j : ι, j ∉ p.1.biUnion inst.vars → p.2 i j = 0) ∧
    (∀ c : Fin ell → F2, ∀ d : {e // e ∈ p.1} → F2,
      ∑ i, c i • p.2 i = ∑ e : {e // e ∈ p.1}, d e • inst.eqVec (e : E) →
        ∑ i, c i • p.2 i = 0)

instance decidableLegit (inst : ThreeLin ι E) (U : Finset E) : Decidable (inst.Legit U) := by
  unfold ThreeLin.Legit; infer_instance

instance decidableLegitB (inst : ThreeLin ι E) (U : Finset E) : Decidable (inst.LegitB U) := by
  unfold ThreeLin.LegitB; infer_instance

instance decidableIsPVertex (inst : ThreeLin ι E) (k ell : ℕ) :
    DecidablePred (IsPVertex inst k ell) := by
  intro p; unfold IsPVertex; infer_instance

/-- A presented left vertex: the paper's `(U, L) ∈ A` with `L` given by a spanning tuple. -/
def PVertex (inst : ThreeLin ι E) (k ell : ℕ) : Type _ :=
  {p : Finset E × (Fin ell → Space ι) // IsPVertex inst k ell p}

namespace PVertex

variable {inst : ThreeLin ι E} {k ell : ℕ}

instance : DecidableEq (PVertex inst k ell) := Subtype.instDecidableEq

instance : Fintype (PVertex inst k ell) := Subtype.fintype _

/-- The tuple of equations. -/
def U (p : PVertex inst k ell) : Finset E := p.1.1

/-- The spanning tuple. -/
def basis (p : PVertex inst k ell) : Fin ell → Space ι := p.1.2

/-- The subspace spanned by the tuple. -/
def L (p : PVertex inst k ell) : Submodule F2 (Space ι) :=
  Submodule.span F2 (Set.range p.basis)

omit [Fintype ι] [DecidableEq E] [Fintype E] in
theorem prop (p : PVertex inst k ell) : IsPVertex inst k ell (p.U, p.basis) := p.2

omit [Fintype ι] [DecidableEq E] [Fintype E] in
theorem card_U (p : PVertex inst k ell) : p.U.card = k := p.prop.1

omit [Fintype ι] [DecidableEq E] [Fintype E] in
theorem legit (p : PVertex inst k ell) : inst.Legit p.U := p.prop.2.1

omit [Fintype ι] [DecidableEq E] [Fintype E] in
theorem legitB (p : PVertex inst k ell) : inst.LegitB p.U := p.prop.2.2.1

omit [Fintype ι] [DecidableEq E] [Fintype E] in
theorem linearIndependent (p : PVertex inst k ell) : LinearIndependent F2 p.basis :=
  Fintype.linearIndependent_iff.2 p.prop.2.2.2.1

omit [Fintype ι] [DecidableEq E] [Fintype E] in
theorem finrank_L (p : PVertex inst k ell) : Module.finrank F2 p.L = ell := by
  rw [L, finrank_span_eq_card p.linearIndependent, Fintype.card_fin]

omit [Fintype ι] [DecidableEq E] [Fintype E] in
theorem L_le (p : PVertex inst k ell) : p.L ≤ inst.varSpace p.U := by
  rw [L, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact inst.mem_varSpace.2 (p.prop.2.2.2.2.1 i)

omit [Fintype ι] [DecidableEq E] [Fintype E] in
theorem L_inf (p : PVertex inst k ell) : p.L ⊓ inst.eqSpace p.U = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hxL, hxH⟩
  rw [Submodule.mem_bot]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 hxL
  rw [inst.eqSpace_eq_span_range p.U] at hxH
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 hxH
  have key := p.prop.2.2.2.2.2 c d (by rw [hc, hd])
  rw [← hc]
  exact key

/-- The left vertex `(U, span B)` presented by `(U, B)`. -/
def toAVertex (p : PVertex inst k ell) : AVertex inst k ell where
  U := p.U
  card_U := p.card_U
  legit := p.legit
  legitB := p.legitB
  L := p.L
  finrank_L := p.finrank_L
  L_le := p.L_le
  L_inf := p.L_inf

omit [Fintype ι] [DecidableEq E] [Fintype E] in
@[simp] theorem toAVertex_U (p : PVertex inst k ell) : p.toAVertex.U = p.U := rfl

omit [Fintype ι] [DecidableEq E] [Fintype E] in
@[simp] theorem toAVertex_L (p : PVertex inst k ell) : p.toAVertex.L = p.L := rfl

end PVertex

/-! ## §3  The folding relation on presented vertices is decidable -/

variable {inst : ThreeLin ι E} {k ell : ℕ}

omit [Fintype E] [DecidableEq E] in
/-- `H_U` is the span of the `Finset` of equation indicators of `U`. -/
theorem eqSpace_eq_spanF (inst : ThreeLin ι E) (U : Finset E) :
    inst.eqSpace U = spanF (U.image inst.eqVec) := by
  rw [spanF, Finset.coe_image, eqSpace]

omit [DecidableEq E] [Fintype E] in
/-- `L` is the span of the `Finset` of its spanning vectors. -/
theorem PVertex.L_eq_spanF (p : PVertex inst k ell) :
    p.L = spanF (Finset.univ.image p.basis) := by
  rw [L, spanF_image_univ]

/-- A finite generating set of `L_p + H_{U_p} + H_{U_q}`. -/
def foldGens (p q : PVertex inst k ell) : Finset (Space ι) :=
  Finset.univ.image p.basis ∪ (p.U.image inst.eqVec ∪ q.U.image inst.eqVec)

omit [DecidableEq E] [Fintype E] in
theorem spanF_foldGens (p q : PVertex inst k ell) :
    spanF (foldGens p q) = p.toAVertex.L ⊔ p.toAVertex.H ⊔ q.toAVertex.H := by
  rw [foldGens, spanF_union, spanF_union, ← PVertex.L_eq_spanF, ← eqSpace_eq_spanF,
    ← eqSpace_eq_spanF, sup_assoc]
  rfl

/-- The folding relation on presented vertices: `L_p + H_{U_p} + H_{U_q} = L_q + H_{U_q} + H_{U_p}`,
stated as an equality of spans of explicit finite sets, hence decidable. -/
def PFoldRel (p q : PVertex inst k ell) : Prop :=
  spanF (foldGens p q) = spanF (foldGens q p)

omit [DecidableEq E] [Fintype E] in
theorem pFoldRel_iff {p q : PVertex inst k ell} :
    PFoldRel p q ↔ FoldRel p.toAVertex q.toAVertex := by
  rw [PFoldRel, spanF_foldGens, spanF_foldGens, FoldRel]
  constructor
  · intro h
    rw [h, sup_assoc, sup_assoc, sup_comm q.toAVertex.H p.toAVertex.H]
  · intro h
    rw [h, sup_assoc, sup_assoc, sup_comm p.toAVertex.H q.toAVertex.H]

instance decidablePFoldRel : DecidableRel (PFoldRel (inst := inst) (k := k) (ell := ell)) :=
  fun _ _ => decidableSpanFEq _ _

/-! ## §4  Every vertex is presented -/

omit [DecidableEq E] [Fintype E] in
/-- `toAVertex` is surjective: an `ℓ`-dimensional subspace has an `ℓ`-element basis, and that basis,
read as a tuple of vectors of `F₂ⁿ`, presents the vertex. -/
theorem toAVertex_surjective (inst : ThreeLin ι E) (k ell : ℕ) :
    Function.Surjective (PVertex.toAVertex : PVertex inst k ell → AVertex inst k ell) := by
  intro a
  classical
  let b : Module.Basis (Fin ell) F2 a.L := Module.finBasisOfFinrankEq F2 a.L a.finrank_L
  set B : Fin ell → Space ι := fun i => ((b i : a.L) : Space ι) with hB
  have hspan : Submodule.span F2 (Set.range B) = a.L := by
    have h1 := Submodule.map_span (a.L.subtype) (Set.range (b : Fin ell → a.L))
    rw [b.span_eq, Submodule.map_subtype_top, ← Set.range_comp] at h1
    exact h1.symm
  have hindep : LinearIndependent F2 B := b.linearIndependent.map' a.L.subtype (by simp)
  refine ⟨⟨(a.U, B), a.card_U, a.legit, a.legitB, ?_, ?_, ?_⟩, ?_⟩
  · exact Fintype.linearIndependent_iff.1 hindep
  · intro i j hj
    have hmem : B i ∈ inst.varSpace a.U := a.L_le (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)
    exact inst.mem_varSpace.1 hmem j hj
  · intro c d hcd
    have hmem : (∑ i, c i • B i) ∈ a.L ⊓ inst.eqSpace a.U := by
      refine ⟨?_, ?_⟩
      · rw [← hspan]
        exact (Submodule.mem_span_range_iff_exists_fun F2).2 ⟨c, rfl⟩
      · rw [hcd, inst.eqSpace_eq_span_range a.U]
        exact (Submodule.mem_span_range_iff_exists_fun F2).2 ⟨d, rfl⟩
    rw [a.L_inf, Submodule.mem_bot] at hmem
    exact hmem
  · exact AVertex.ext' rfl hspan

/-! ## §5  The decidable model of the quotient -/

variable {hthin : inst.PairwiseThin}

/-- The folding setoid pulled back to presented vertices. -/
def pSetoid (hthin : inst.PairwiseThin) (k ell : ℕ) : Setoid (PVertex inst k ell) :=
  Setoid.comap PVertex.toAVertex (foldSetoid hthin k ell)

omit [Fintype E] in
theorem pSetoid_rel {p q : PVertex inst k ell} :
    (pSetoid hthin k ell).r p q ↔ PFoldRel p q := pFoldRel_iff.symm

instance decidablePSetoid : DecidableRel (pSetoid hthin k ell).r := fun _ _ =>
  decidable_of_iff _ (pSetoid_rel (hthin := hthin)).symm

/-- The classes of presented vertices under the folding relation, a decidable model of `Ã`. -/
def PClass (hthin : inst.PairwiseThin) (k ell : ℕ) : Type _ :=
  Quotient (pSetoid hthin k ell)

namespace PClass

instance : DecidableEq (PClass hthin k ell) := fun a b =>
  Quotient.recOnSubsingleton₂ (motive := fun a b => Decidable (a = b)) a b fun _ _ =>
    decidable_of_iff _ Quotient.eq.symm

instance : Fintype (PClass hthin k ell) := Quotient.fintype _

/-- The class of a presented vertex. -/
def mk (p : PVertex inst k ell) : PClass hthin k ell := Quotient.mk (pSetoid hthin k ell) p

omit [Fintype E] in
theorem mk_eq_mk_iff {p q : PVertex inst k ell} :
    (mk p : PClass hthin k ell) = mk q ↔ PFoldRel p q :=
  Quotient.eq.trans (pSetoid_rel (hthin := hthin))

omit [Fintype E] in
theorem mk_surjective : Function.Surjective (mk : PVertex inst k ell → PClass hthin k ell) :=
  Quotient.mk_surjective

end PClass

/-- The map from classes of presented vertices to folded vertices induced by `toAVertex`. -/
def toFolded : PClass hthin k ell → FoldedVertex hthin k ell :=
  Quotient.map PVertex.toAVertex (fun _ _ h => h)

omit [Fintype E] in
@[simp] theorem toFolded_mk (p : PVertex inst k ell) :
    (toFolded (PClass.mk p) : FoldedVertex hthin k ell) = FoldedVertex.mk p.toAVertex := rfl

omit [Fintype E] in
theorem toFolded_injective :
    Function.Injective (toFolded (hthin := hthin) (k := k) (ell := ell)) := by
  refine Quotient.ind fun p => Quotient.ind fun q => ?_
  intro h
  exact PClass.mk_eq_mk_iff.2 (pFoldRel_iff.2 (FoldedVertex.mk_eq_mk_iff.1 h))

omit [Fintype E] in
theorem toFolded_surjective :
    Function.Surjective (toFolded (hthin := hthin) (k := k) (ell := ell)) := by
  refine Quotient.ind fun a => ?_
  obtain ⟨p, rfl⟩ := toAVertex_surjective inst k ell a
  exact ⟨PClass.mk p, rfl⟩

omit [Fintype E] in
theorem toFolded_bijective :
    Function.Bijective (toFolded (hthin := hthin) (k := k) (ell := ell)) :=
  ⟨toFolded_injective, toFolded_surjective⟩

/-- Classes of presented vertices correspond bijectively to folded vertices. -/
def foldedEquiv : PClass hthin k ell ≃ FoldedVertex hthin k ell :=
  Equiv.ofBijective _ toFolded_bijective

omit [Fintype E] in
@[simp] theorem foldedEquiv_apply (c : PClass hthin k ell) :
    (foldedEquiv c : FoldedVertex hthin k ell) = toFolded c := rfl

/-- `Nat.card Ã` is the number of classes of presented vertices. -/
theorem card_foldedVertex_eq_card_pClass :
    Nat.card (FoldedVertex hthin k ell) = Fintype.card (PClass hthin k ell) := by
  rw [Nat.card_congr (foldedEquiv (hthin := hthin) (k := k) (ell := ell)).symm,
    Nat.card_eq_fintype_card]

/-! ## §6  A canonical representative

`PFoldRel` is an equivalence relation (it is the pullback of `FoldRel`, and `foldSetoid` is a
setoid), so taking the first occurrence along a fixed enumeration of `PVertex` gives a canonical
form: `canon p` is the first presented vertex of `p`'s class in `repList`, the first-occurrence
sublist of `allPVertices`. -/

omit [DecidableEq E] [Fintype E] in
theorem pFoldRel_refl (p : PVertex inst k ell) : PFoldRel p p :=
  pFoldRel_iff.2 (FoldRel.refl _)

omit [DecidableEq E] [Fintype E] in
theorem PFoldRel.symm {p q : PVertex inst k ell} (h : PFoldRel p q) : PFoldRel q p :=
  pFoldRel_iff.2 (FoldRel.symm (pFoldRel_iff.1 h))

omit [Fintype E] in
theorem PFoldRel.trans (hthin : inst.PairwiseThin) {p q r : PVertex inst k ell}
    (h : PFoldRel p q) (h' : PFoldRel q r) : PFoldRel p r :=
  pFoldRel_iff.2 (foldRel_trans_of_regular hthin (pFoldRel_iff.1 h) (pFoldRel_iff.1 h'))

/-- The enumeration of all presented vertices along which the canonical form is chosen. -/
def allPVertices (inst : ThreeLin ι E) (k ell : ℕ) : List (PVertex inst k ell) :=
  (Finset.univ : Finset (PVertex inst k ell)).toList

theorem mem_allPVertices (p : PVertex inst k ell) : p ∈ allPVertices inst k ell := by
  rw [allPVertices, Finset.mem_toList]
  exact Finset.mem_univ p

/-- One presented vertex per class: the first-occurrence sublist of `allPVertices`, keeping a vertex
only if it is not related to an earlier kept one. -/
def repList (_hthin : inst.PairwiseThin) (k ell : ℕ) : List (PVertex inst k ell) :=
  (allPVertices inst k ell).pwFilter fun p q => ¬ PFoldRel p q

theorem repList_pairwise :
    (repList hthin k ell).Pairwise fun p q => ¬ PFoldRel p q :=
  List.pairwise_pwFilter _

theorem repList_subset {p : PVertex inst k ell} (hp : p ∈ repList hthin k ell) :
    p ∈ allPVertices inst k ell :=
  List.pwFilter_subset _ hp

/-- Every class has a member in `repList`. -/
theorem exists_mem_repList (hthin : inst.PairwiseThin) (p : PVertex inst k ell) :
    ∃ q ∈ repList hthin k ell, PFoldRel q p := by
  have hneg : ∀ {x y z : PVertex inst k ell},
      (¬ PFoldRel x z) → (¬ PFoldRel x y) ∨ ¬ PFoldRel y z := by
    intro x y z hxz
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hxz (hcon.1.trans hthin hcon.2)
  have h := List.forall_mem_pwFilter (R := fun p q : PVertex inst k ell => ¬ PFoldRel p q)
    hneg p (allPVertices inst k ell)
  by_contra hcon
  push Not at hcon
  have hall : ∀ b ∈ (allPVertices inst k ell).pwFilter fun p q => ¬ PFoldRel p q,
      ¬ PFoldRel p b := fun b hb hr => hcon b hb hr.symm
  exact h.1 hall p (mem_allPVertices p) (pFoldRel_refl p)

/-- The canonical form: the first member of `repList` in `p`'s class. -/
def canon (hthin : inst.PairwiseThin) (p : PVertex inst k ell) : PVertex inst k ell :=
  ((repList hthin k ell).find? fun q => decide (PFoldRel q p)).getD p

theorem find?_isSome (hthin : inst.PairwiseThin) (p : PVertex inst k ell) :
    ((repList hthin k ell).find? fun q => decide (PFoldRel q p)).isSome := by
  obtain ⟨q, hq, hrel⟩ := exists_mem_repList hthin p
  rcases hfind : (repList hthin k ell).find? (fun q => decide (PFoldRel q p)) with _ | r
  · rw [List.find?_eq_none] at hfind
    exact absurd (by simpa using hrel) (by simpa using hfind q hq)
  · rfl

theorem find?_eq_some_canon (hthin : inst.PairwiseThin) (p : PVertex inst k ell) :
    (repList hthin k ell).find? (fun q => decide (PFoldRel q p)) = some (canon hthin p) := by
  have h := find?_isSome hthin p
  rcases hfind : (repList hthin k ell).find? (fun q => decide (PFoldRel q p)) with _ | r
  · rw [hfind] at h; exact absurd h (by simp)
  · rw [canon, hfind]; rfl

/-- `canon p` is in `p`'s class. -/
theorem canon_rel (hthin : inst.PairwiseThin) (p : PVertex inst k ell) :
    PFoldRel (canon hthin p) p := by
  have h := List.find?_some (find?_eq_some_canon hthin p)
  simpa using h

theorem canon_mem_repList (hthin : inst.PairwiseThin) (p : PVertex inst k ell) :
    canon hthin p ∈ repList hthin k ell :=
  List.mem_of_find?_eq_some (find?_eq_some_canon hthin p)

/-- Related vertices have the same canonical form. -/
theorem canon_eq_of_rel (hthin : inst.PairwiseThin) {p q : PVertex inst k ell}
    (h : PFoldRel p q) : canon hthin p = canon hthin q := by
  have hcongr : ((repList hthin k ell).find? fun r => decide (PFoldRel r p))
      = (repList hthin k ell).find? fun r => decide (PFoldRel r q) := by
    refine List.find?_congr rfl ?_
    intro r _
    have : PFoldRel r p ↔ PFoldRel r q :=
      ⟨fun hr => hr.trans hthin h, fun hr => hr.trans hthin h.symm⟩
    simp [this]
  rw [canon, canon, hcongr, find?_eq_some_canon hthin q]
  rfl

/-- Two presented vertices have the same canonical form iff they are related. -/
theorem canon_eq_iff (hthin : inst.PairwiseThin) {p q : PVertex inst k ell} :
    canon hthin p = canon hthin q ↔ PFoldRel p q := by
  refine ⟨fun h => ?_, canon_eq_of_rel hthin⟩
  have hp := canon_rel hthin p
  have hq := canon_rel hthin q
  rw [h] at hp
  exact hp.symm.trans hthin hq

theorem canon_idem (hthin : inst.PairwiseThin) (p : PVertex inst k ell) :
    canon hthin (canon hthin p) = canon hthin p :=
  canon_eq_of_rel hthin (canon_rel hthin p)

/-- `repList` contains at most one vertex per class.  With `exists_mem_repList`, it contains exactly
one, so the class list is duplicate-free. -/
theorem repList_unique (hthin : inst.PairwiseThin) {p q : PVertex inst k ell}
    (hp : p ∈ repList hthin k ell) (hq : q ∈ repList hthin k ell) (h : PFoldRel p q) : p = q := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hp
  obtain ⟨j, hj⟩ := List.mem_iff_get.1 hq
  have hpw := List.pairwise_iff_get.1 (repList_pairwise (hthin := hthin) (k := k) (ell := ell))
  rw [← hi, ← hj] at h ⊢
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (hpw i j hlt)
  · rw [heq]
  · exact absurd h.symm (hpw j i hgt)

/-- A member of `repList` in `p`'s class is `canon p`. -/
theorem eq_canon_of_mem_repList (hthin : inst.PairwiseThin) {p q : PVertex inst k ell}
    (hq : q ∈ repList hthin k ell) (h : PFoldRel q p) : q = canon hthin p :=
  repList_unique hthin hq (canon_mem_repList hthin p)
    (h.trans hthin (canon_rel hthin p).symm)

/-! ## §7  The explicit list of classes -/

/-- The list of folded left vertices, one entry per class, each given by a presented
representative. -/
def foldedVertexList (hthin : inst.PairwiseThin) (k ell : ℕ) :
    List (FoldedVertex hthin k ell) :=
  (repList hthin k ell).map fun p => FoldedVertex.mk p.toAVertex

theorem foldedVertexList_nodup : (foldedVertexList hthin k ell).Nodup := by
  refine List.Pairwise.map _ ?_ repList_pairwise
  intro p q hpq h
  exact hpq (pFoldRel_iff.2 (FoldedVertex.mk_eq_mk_iff.1 h))

theorem mem_foldedVertexList (hthin : inst.PairwiseThin) (c : FoldedVertex hthin k ell) :
    c ∈ foldedVertexList hthin k ell := by
  induction c using Quotient.ind with
  | _ a =>
    obtain ⟨p, rfl⟩ := toAVertex_surjective inst k ell a
    obtain ⟨q, hq, hrel⟩ := exists_mem_repList hthin p
    refine List.mem_map.2 ⟨q, hq, ?_⟩
    exact FoldedVertex.mk_eq_mk_iff.2 (pFoldRel_iff.1 hrel)

/-- The `q`-th class is the class of the `q`-th representative; this is a bijection from the
positions of `foldedVertexList` to `Ã`. -/
def listEquiv (hthin : inst.PairwiseThin) (k ell : ℕ) :
    Fin (foldedVertexList hthin k ell).length ≃ FoldedVertex hthin k ell :=
  Equiv.ofBijective (fun i => (foldedVertexList hthin k ell).get i)
    ⟨List.nodup_iff_injective_get.1 foldedVertexList_nodup, by
      intro c
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 (mem_foldedVertexList hthin c)
      exact ⟨i, hi⟩⟩

/-- The length of the duplicate-free list `foldedVertexList` is `Nat.card Ã`. -/
theorem foldedVertexList_length (hthin : inst.PairwiseThin) (k ell : ℕ) :
    (foldedVertexList hthin k ell).length = Nat.card (FoldedVertex hthin k ell) := by
  rw [← Nat.card_congr (listEquiv hthin k ell), Nat.card_fin]

/-- The length of `repList` is `Nat.card Ã`. -/
theorem repList_length (hthin : inst.PairwiseThin) (k ell : ℕ) :
    (repList hthin k ell).length = Nat.card (FoldedVertex hthin k ell) := by
  rw [← foldedVertexList_length hthin k ell, foldedVertexList, List.length_map]

/-! ## §8  The explicit numbering

`ThreeLin.foldedVertexEquivFin` is `Fintype.equivFinOfCardEq` applied to `Fintype.ofFinite`, a
choice.  `foldedVertexEquivFin'` below has the same type and is built from `foldedVertexList`, so
the class with index `q` is named: `foldedVertexRep q` is a presented vertex in it. -/

/-- A numbering of `Ã` by `Fin (Nat.card Ã)` built from `foldedVertexList`. -/
def foldedVertexEquivFin' (hthin : inst.PairwiseThin) (k ell : ℕ) :
    FoldedVertex hthin k ell ≃ Fin (Nat.card (FoldedVertex hthin k ell)) :=
  (listEquiv hthin k ell).symm.trans (finCongr (foldedVertexList_length hthin k ell))

/-- The presented representative carrying index `q`. -/
def foldedVertexRep (hthin : inst.PairwiseThin) {k ell : ℕ}
    (q : Fin (Nat.card (FoldedVertex hthin k ell))) : PVertex inst k ell :=
  (repList hthin k ell).get (Fin.cast (repList_length hthin k ell).symm q)

theorem foldedVertexRep_mem_repList (hthin : inst.PairwiseThin) {k ell : ℕ}
    (q : Fin (Nat.card (FoldedVertex hthin k ell))) :
    foldedVertexRep hthin q ∈ repList hthin k ell :=
  List.get_mem _ _

/-- The class with index `q` is the class of the `q`-th presented representative. -/
theorem foldedVertexEquivFin'_symm_apply (hthin : inst.PairwiseThin) (k ell : ℕ)
    (q : Fin (Nat.card (FoldedVertex hthin k ell))) :
    (foldedVertexEquivFin' hthin k ell).symm q
      = FoldedVertex.mk (foldedVertexRep hthin q).toAVertex := by
  rw [foldedVertexEquivFin', Equiv.symm_trans_apply, Equiv.symm_symm, finCongr_symm,
    finCongr_apply]
  show (foldedVertexList hthin k ell).get _ = _
  rw [List.get_eq_getElem]
  unfold foldedVertexList
  rw [List.getElem_map]
  rfl

/-- Numbering the class of `p` by `foldedVertexEquivFin'` and then taking the representative with
that index gives `canon p`, which is related to `p` by `canon_rel`. -/
theorem foldedVertexRep_equivFin' (hthin : inst.PairwiseThin) (k ell : ℕ)
    (p : PVertex inst k ell) :
    foldedVertexRep hthin
        (foldedVertexEquivFin' hthin k ell (FoldedVertex.mk p.toAVertex))
      = canon hthin p := by
  set q := foldedVertexEquivFin' hthin k ell (FoldedVertex.mk p.toAVertex) with hq
  have hsymm : (FoldedVertex.mk p.toAVertex : FoldedVertex hthin k ell)
      = FoldedVertex.mk (foldedVertexRep hthin q).toAVertex := by
    rw [← foldedVertexEquivFin'_symm_apply hthin k ell q, hq, Equiv.symm_apply_apply]
  refine eq_canon_of_mem_repList hthin (foldedVertexRep_mem_repList hthin q) ?_
  exact pFoldRel_iff.2 (FoldedVertex.mk_eq_mk_iff.1 hsymm.symm)

/-- A listing of the folded left vertices: a count `M`, and for each `q : Fin M` a presented vertex
`rep q` naming the `q`-th class, such that distinct indices name distinct classes and every class
is named. -/
structure FoldedVertexListing (hthin : inst.PairwiseThin) (k ell : ℕ) where
  /-- The number of classes. -/
  M : ℕ
  /-- A presented representative of each class. -/
  rep : Fin M → PVertex inst k ell
  /-- The count is the cardinality of `Ã`. -/
  card : M = Nat.card (FoldedVertex hthin k ell)
  /-- Distinct indices name distinct classes. -/
  inj : ∀ q q' : Fin M, PFoldRel (rep q) (rep q') → q = q'
  /-- Every class is named. -/
  surj : ∀ c : FoldedVertex hthin k ell, ∃ q, FoldedVertex.mk (rep q).toAVertex = c

/-- The listing given by `repList`. -/
def foldedVertexListing (hthin : inst.PairwiseThin) (k ell : ℕ) :
    FoldedVertexListing hthin k ell where
  M := (repList hthin k ell).length
  rep q := (repList hthin k ell).get q
  card := repList_length hthin k ell
  inj := by
    intro q q' hrel
    by_contra hne
    have hpw := List.pairwise_iff_get.1 (repList_pairwise (hthin := hthin) (k := k) (ell := ell))
    rcases lt_trichotomy q q' with h | h | h
    · exact hpw q q' h hrel
    · exact hne h
    · exact hpw q' q h hrel.symm
  surj := by
    intro c
    induction c using Quotient.ind with
    | _ a =>
      obtain ⟨p, rfl⟩ := toAVertex_surjective inst k ell a
      obtain ⟨q, hq, hrel⟩ := exists_mem_repList hthin p
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 hq
      exact ⟨i, by rw [hi]; exact FoldedVertex.mk_eq_mk_iff.2 (pFoldRel_iff.1 hrel)⟩

end FoldedEnumerate

end ThreeLin

end UniqueGames.DKKMS
