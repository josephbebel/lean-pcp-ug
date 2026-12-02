import Hardness.FourToOne.Inner.Game3

/-!
# `aliceSpace ⊓ bobSpace` can be strictly larger than `L + ⊕𝒰`

In Game 3 (Definition 6.29 of TR26-179, Fei, Minzer and Wang, "On the Hardness of 4-to-1 Games with
Perfect Completeness") Alice's question determines `L + 𝒩(ℰ,𝒰)` and nothing finer, so the verifier
cannot read Definition 6.29's comparison space `L + ⊕𝒰` off Alice's question.  Since
`Games.Game.accept` sees both questions, a natural substitute is `aliceSpace y ⊓ bobSpace x`, which
is computable from the questions.  It would agree with Definition 6.29 if

    (L + 𝒩(ℰ,𝒰)) ⊓ (L' + ⊕𝒰')  =  L + ⊕𝒰.                                       (†)

**This file shows that (†) fails.**  The mechanism is `N₂`.  Definition 6.1(2) spans `𝒩₂(E)` by
the *symmetrised* tensors `x ⊗ y + y ⊗ x` of vectors of the whole coordinate space `𝔽₂^E`, not
merely of `U_j`.  So for any `a, b` in Bob's enlarged `U'_j ⊆ 𝔽₂^{E_j}`:

* `symTensor a b ∈ 𝒩₂(E_j) ≤ 𝒩(E_j)`, hence `block j (symTensor a b) ∈ aliceSpace y`;
* `symTensor a b = a ⊗ b + b ⊗ a ∈ U'_j ⊗ U'_j`, hence `block j (symTensor a b) ∈ bobSpace x`;

so the left-hand side of (†) always contains every `block j (symTensor a b)` with `a, b ∈ U'_j`
(`block_symTensor_mem_inf`).  The right-hand side contains, in block `j`, only `U_j ⊗ U_j`
together with whatever `L` supplies, and `symTensor a b` need not lie in `U_j ⊗ U_j`
(`exists_symTensor_notMem_tensorSquare`, with a separating functional, at a nonempty tripled set
so that the per-edge noise space is nonzero).

Taking `a ∈ U_j` and `b` the vector Definition 6.8 adjoins to form `U'_c = U_c + ⟨b⟩`, this
produces `dim U_c = ℓ₂` independent elements outside `U_c ⊗ U_c`, while `dim L = ℓ₁`; under
Condition 3.9 `ℓ₂ ≥ C q₂² ≥ C³ ℓ₁⁴`, so `L` cannot absorb them.  The failure of (†) is therefore
not marginal.

## Consequences for the comparison space

Comparing on the larger space `aliceSpace ⊓ bobSpace` strengthens the acceptance condition.
With the question distribution and strategy spaces fixed, the modified game's value can only
decrease; strict subspace inclusion alone does not imply a strict decrease in value. Thus
`value ≤ δ` for the modified game does not by itself give `value(Definition 6.29) ≤ δ`:
that transfer would need a separate argument in the opposite direction.

The comparison space `Hardness.FourToOne.Inner.checkSpace` is instead computed with the help of
**Bob's** question.  Refining Alice's question breaks the folded-extension theorem, whereas
refining Bob's only makes the provers better informed, which can only raise the value, so a
soundness bound proved for the Bob-informed game implies the one for Definition 6.29.  The last
section of this file records the modular-law identity behind `checkSpace`.
-/

namespace Hardness.FourToOne.Inner

open scoped BigOperators Classical

open Games FourToOne.Outer FourToOne.Middle

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [Fintype V] [LinearOrder V]

/-! ## The mechanism: symmetrised tensors of `U'` are noise for Alice and tensors for Bob -/

omit [Fintype ι] in
/-- A symmetrised tensor of two vectors of `𝔽₂^E` lies in `𝒩₂(E)` (Definition 6.1(2)). -/
theorem symTensor_mem_N₂ {E : Tripled ι} {a b : F2Vec ι}
    (ha : a ∈ coordSubspace E.carrier) (hb : b ∈ coordSubspace E.carrier) :
    symTensor a b ∈ N₂ E :=
  Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

/-- A symmetrised tensor of two vectors of `U` lies in `U ⊗ U` (Definition 6.4). -/
theorem symTensor_mem_tensorSquare {U : Submodule (ZMod 2) (F2Vec ι)} {a b : F2Vec ι}
    (ha : a ∈ U) (hb : b ∈ U) : symTensor a b ∈ tensorSquare U :=
  Submodule.add_mem _ (tensorOf_mem_tensorSquare ha hb) (tensorOf_mem_tensorSquare hb ha)

/-- **The left-hand side of (†) always contains the symmetrised tensors of Bob's `U'_j`.**

Both memberships hold for the *same* element and need nothing beyond Definition 6.5's
`U'_j ⊆ 𝔽₂^{E_j}` — which is what the support of `game3Questions` supplies. -/
theorem block_symTensor_mem_inf {H : Hypergraph3 V} {k t : ℕ}
    (y : AliceQ3 H k t) (x : BobQ3 V k t) (j : Fin t) {a b : F2Vec (VertexIndex V k)}
    (ha : a ∈ x.2.1 j) (hb : b ∈ x.2.1 j)
    (hcoord : x.2.1 j ≤ coordSubspace (tripledOf (y.1 j)).carrier) :
    block j (symTensor a b) ∈ aliceSpace y ⊓ bobSpace x := by
  constructor
  · -- Alice: it is noise, `𝒩₂(E_j) ≤ 𝒩(E_j)`
    refine Submodule.mem_sup_right ?_
    exact TripledPacket.block_N_mem_packetN (P := packetOf y.1 y.2.1) j
      (Submodule.mem_sup_right (symTensor_mem_N₂ (hcoord ha) (hcoord hb)))
  · -- Bob: it is a tensor of `U'_j`
    refine Submodule.mem_sup_right ?_
    exact le_iSup (fun j => Submodule.map (block j) (tensorSquare (x.2.1 j))) j
      ⟨symTensor a b, symTensor_mem_tensorSquare ha hb, rfl⟩

/-! ## The escape: those tensors need not lie in `U_j ⊗ U_j`

The witness is at `ι = Fin 3` with the single triple `(0,1,2)`, so the tripled set is nonempty
and `𝒩(E)` is nonzero; the degenerate case `𝒩₀ = 0`, in which (†) holds trivially, is
excluded. -/

/-- The single tripled set `{0,1,2} ⊆ Fin 3`. -/
def triple3 : Tripled (Fin 3) where
  numTriples := 1
  vert := fun _ i => i
  vert_injective := by
    rintro ⟨i, hi⟩ ⟨i', hi'⟩ h
    have h2 : i = i' := Subsingleton.elim _ _
    simp only [Prod.mk.injEq]
    exact ⟨h2, h⟩

theorem carrier_triple3 : triple3.carrier = (Finset.univ : Finset (Fin 3)) := by
  decide

/-- Evaluation at the coordinate `(0,1)` of `𝔽₂^{Fin 3} ⊗ 𝔽₂^{Fin 3}`, the functional that
separates `e₀ ⊗ e₁ + e₁ ⊗ e₀` from `⟨e₀⟩ ⊗ ⟨e₀⟩`. -/
def coord01 : F2Vec (Fin 3 × Fin 3) →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 3 × Fin 3 => ZMod 2) (0, 1)

/-- **A symmetrised tensor of `U'` can fail to lie in `U ⊗ U`.**

Concretely `U = ⟨e₀⟩`, `U' = U + ⟨e₁⟩` (the shape Definition 6.8 produces at the critical index)
inside the coordinate space of a nonempty tripled set, so that the noise space `𝒩(E)` is
nonzero.  The escaping element is `symTensor e₀ e₁`, which by `block_symTensor_mem_inf` lies in
`aliceSpace ⊓ bobSpace` for every question pair carrying this block, while block `j` of
`L + ⊕𝒰` offers only `U ⊗ U` beyond `L`. -/
theorem exists_symTensor_notMem_tensorSquare :
    ∃ (E : Tripled (Fin 3)) (U U' : Submodule (ZMod 2) (F2Vec (Fin 3)))
      (a b : F2Vec (Fin 3)),
      -- `U` is nontrivial, `U'` adjoins one vector to it, and both live in `𝔽₂^E`
      U ≠ ⊥ ∧ U ≤ U' ∧ U ≠ U' ∧ U' ≤ coordSubspace E.carrier ∧
      -- the per-edge noise space is nonzero
      N E ≠ ⊥ ∧
      -- `a, b ∈ U'`, so `block j (symTensor a b) ∈ aliceSpace ⊓ bobSpace`
      a ∈ U' ∧ b ∈ U' ∧ symTensor a b ∈ N E ∧ symTensor a b ∈ tensorSquare U' ∧
      -- but it escapes `U ⊗ U`, which is all that block `j` of `⊕𝒰` contains
      symTensor a b ∉ tensorSquare U := by
  classical
  set e0 : F2Vec (Fin 3) := Pi.single 0 1 with he0
  set e1 : F2Vec (Fin 3) := Pi.single 1 1 with he1
  have hcoord : ∀ z : F2Vec (Fin 3), z ∈ coordSubspace triple3.carrier := by
    intro z
    rw [mem_coordSubspace_iff]
    intro i hi
    rw [carrier_triple3] at hi
    exact absurd (Finset.mem_univ i) hi
  -- the separating functional kills every generator of `⟨e₀⟩ ⊗ ⟨e₀⟩`
  have hsep : ∀ z ∈ tensorSquare (ZMod 2 ∙ e0), coord01 z = 0 := by
    intro z hz
    refine Submodule.span_induction ?_ (map_zero _) (fun u v _ _ hu hv => by
      rw [map_add, hu, hv, add_zero]) (fun c u _ hu => by
      rw [map_smul, hu, smul_zero]) hz
    rintro w ⟨p, hp, q, hq, rfl⟩
    obtain ⟨cp, rfl⟩ := Submodule.mem_span_singleton.1 hp
    obtain ⟨cq, rfl⟩ := Submodule.mem_span_singleton.1 hq
    show (cp • e0) 0 * (cq • e0) 1 = 0
    have : e0 1 = 0 := by rw [he0]; simp
    simp [this]
  have hsym : symTensor e0 e1 ∈ N triple3 :=
    Submodule.mem_sup_right (symTensor_mem_N₂ (hcoord e0) (hcoord e1))
  have hne01 : coord01 (symTensor e0 e1) = 1 := by
    show e0 0 * e1 1 + e1 0 * e0 1 = 1
    rw [he0, he1]
    simp
  refine ⟨triple3, ZMod 2 ∙ e0, ZMod 2 ∙ e0 ⊔ ZMod 2 ∙ e1, e0, e1, ?_, le_sup_left, ?_,
    fun z _ => hcoord z, ?_, Submodule.mem_sup_left (Submodule.mem_span_singleton_self _),
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _), hsym,
    symTensor_mem_tensorSquare (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)), ?_⟩
  · -- `U ≠ ⊥`
    intro hbot
    have hmem : e0 ∈ (ZMod 2 ∙ e0 : Submodule (ZMod 2) (F2Vec (Fin 3))) :=
      Submodule.mem_span_singleton_self _
    rw [hbot, Submodule.mem_bot] at hmem
    have := congrFun hmem (0 : Fin 3)
    rw [he0] at this
    simp at this
  · -- `U ≠ U'`
    intro hEq
    have hmem : e1 ∈ (ZMod 2 ∙ e0 : Submodule (ZMod 2) (F2Vec (Fin 3))) := by
      rw [hEq]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
    have h1 := congrFun hc (1 : Fin 3)
    rw [he0, he1] at h1
    simp at h1
  · -- `𝒩(E) ≠ ⊥`
    intro hbot
    rw [hbot, Submodule.mem_bot] at hsym
    rw [hsym] at hne01
    simp [coord01] at hne01
  · -- the escape
    intro hmem
    rw [hsep _ hmem] at hne01
    exact absurd hne01 (by decide)

/-! ## The modular law behind `checkSpace`

The folded Alice question together with Bob's `L'` still determines a comparison space, because
`L ≤ L'` makes the modular law available:

    (L + 𝒩(ℰ,𝒰)) ⊓ L'  =  L + (𝒩(ℰ,𝒰) ⊓ L').

So `⊕𝒰 + (aliceSpace y ⊓ x.2.2)`, computable from `(ℰ, 𝒰, L + 𝒩)` and `L'` alone without
refining Alice's question, equals `L + ⊕𝒰` exactly when `𝒩(ℰ,𝒰) ⊓ L' ≤ L + ⊕𝒰`.  Call this
condition (‡).  Unlike (†) it is a statement about the advice span meeting the noise, which is
where a general-position argument can apply. -/

/-- **The modular law.**  Alice's folded space meets Bob's `L'` in `L` together with whatever of
`𝒩(ℰ,𝒰)` lies in `L'`, and nothing else.  So `⊕𝒰 + (aliceSpace ⊓ L')` and `L + ⊕𝒰` can differ
only through `𝒩(ℰ,𝒰) ⊓ L'`. -/
theorem aliceSpace_inf_eq {H : Hypergraph3 V} {k t : ℕ}
    (y : AliceQ3 H k t) (x : BobQ3 V k t) (hL : y.2.2 ≤ x.2.2) :
    aliceSpace y ⊓ x.2.2 = y.2.2 ⊔ ((packetOf y.1 y.2.1).packetN ⊓ x.2.2) :=
  sup_inf_assoc_of_le _ hL

/-- Consequently, if the noise meets `L'` inside `L + ⊕𝒰` (condition (‡)), the comparison space
`checkSpace x y` equals Definition 6.29's `trueCheckSpace L y = L + ⊕𝒰`.

This is the case `L = y.2.2` of `checkSpace_eq_trueCheckSpace`, which is stated for a general
`L`. -/
theorem oplusU_sup_aliceSpace_inf_eq_checkSpace {H : Hypergraph3 V} {k t : ℕ}
    (y : AliceQ3 H k t) (x : BobQ3 V k t) (hL : y.2.2 ≤ x.2.2)
    (hnoise : (packetOf y.1 y.2.1).packetN ⊓ x.2.2 ≤ trueCheckSpace y.2.2 y) :
    checkSpace x y = trueCheckSpace y.2.2 y :=
  checkSpace_eq_trueCheckSpace x y rfl hL hnoise

end

end Hardness.FourToOne.Inner
