import Hardness.FourToOne.Inner.Game3

/-!
# A supported counterexample to the unfolded Definition 6.29 comparison

TR26-179 (Fei, Minzer and Wang, *On the Hardness of 4-to-1 Games with Perfect Completeness*)
asserts right after Definition 6.29 that `Game3` is "at most 4-to-1" (`ERRATA.md` E84): for every
question pair and every answer of Alice, at most four answers of Bob are accepted. By
`Hardness.FourToOne.Inner.card_bobFunctionals_eq` the number of accepted Bob answers is *exactly*
`2^{dim(L' + ⊕𝒰') - dim(L + ⊕𝒰)}`, so the claim is the dimension bound `dim B ≤ dim S + 2`, and
`Hardness.FourToOne.Inner.finrank_tensorSquare_gap` refutes the linear-algebra step of the
paper's justification of that bound.

For the literal comparison on `trueCheckSpace = L + ⊕𝒰`, this file exhibits an explicit question
pair in the support of `game3UnfoldedQuestions`, together with a legal (SNR-satisfying) Alice
answer, whose fibre of accepted Bob functionals has exactly `16` elements. This refutes
`IsAtMostFourToOne` at these parameters, which lie in the range Definition 6.29 allows.

The folded verifier `game3` draws its questions from `game3Questions` and compares on
`checkSpace x y`, which can be larger than the corresponding `trueCheckSpace`; the count here says
nothing about the acceptance fibres of `game3`.

## The configuration

* `H` is the single hyperedge `{0,1,2}` on `V = Fin 3`, and `k = ℓ₁ = ℓ₂ = s = 1`, `t = 2`.
* Writing `e₁, e₂, e₃` for the coordinate basis of `𝔽₂^{𝒱(H,1)}` and `E_ab^{(j)}` for
  `e_a ⊗ e_b` placed in block `j`, the critical index is `c = 1` (`0 : Fin 2` in Lean), every
  thinning and ghost-thinning outcome keeps the whole triple, `U₁ = U₂ = ⟨e₁⟩`, the extra sampled
  vector is `e₂` (so `U'₁ = ⟨e₁,e₂⟩`, `U'₂ = U₂`), all critical-block advice vectors are zero, and
  the two noncritical matrix-advice vectors are `E₂₂^{(2)}` and `E₃₃^{(2)}`.
* Hence `L = ⟨E₂₂^{(2)}⟩`, `L' = ⟨E₂₂^{(2)}, E₃₃^{(2)}⟩`,
  `S = L + ⊕𝒰 = ⟨E₁₁^{(1)}, E₁₁^{(2)}, E₂₂^{(2)}⟩` has dimension `3`, and
  `B = L' + ⊕𝒰' = ⟨E₁₁^{(1)}, E₁₂^{(1)}, E₂₁^{(1)}, E₂₂^{(1)}, E₁₁^{(2)}, E₂₂^{(2)}, E₃₃^{(2)}⟩`
  has dimension `7`. The fibre therefore has `2^{7-3} = 16` elements.

## Why the question pair is in the support

Two facts give positive probability, each proved as a separate lemma:

* Definition 6.29 draws `𝒜` from the **unsaturated** collection `𝒜_c(ℰ', 2ℓ₁, s)` of
  Definition 6.13 (`adviceFinset`), not from the saturated `𝒜*_c` (`satAdviceFinset`), so all-zero
  critical advice is legal (`uniformAdvice_p_ne_zero`).
* Every thinning outcome that retains a whole triple has positive probability as soon as `β < 1`
  (`thin_p_carrier_ne_zero`), and the same is true of the ghost thinnings.

These combine into `game3Questions_p_ne_zero`, a general positivity statement for
`game3UnfoldedQuestions` at any "nothing was thinned" outcome, which is then instantiated at the
configuration above.

## Computing the dimensions

Every subspace occurring in the configuration is spanned by standard basis vectors of the ambient
coordinate space, so all four dimension computations reduce to counting a `Finset` of coordinates.
The dictionary is `coordSubspace_eq_span_stdBasis`, `tensorSquare_coordSubspace`,
`map_block_coordSubspace` and `coordSubspace_sup`; `finrank_coordSubspace` then reads off the
dimension.
-/

-- The question types of Definition 6.29 are nested `Fin t → …` function spaces over submodules;
-- the default instance-search size limit is not enough to build their `Fintype` instances.
set_option synthInstance.maxSize 4000

namespace Hardness.FourToOne.Inner

open scoped BigOperators

open Probability Hardness.FourToOne.Outer Probability Hardness.FourToOne.Middle Probability

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Coordinate subspaces spanned by standard basis vectors

The four lemmas of this section are the whole computational vocabulary of the counterexample: each
of `L`, `L'`, `⊕𝒰`, `⊕𝒰'`, `S` and `B` is a coordinate subspace of the ambient
`F2Vec (Fin t × ι × ι)`, and `finrank_coordSubspace` turns its dimension into a `Finset` count. -/

-- `coordSubspace_eq_span_stdBasis` is proved in `Hardness.FourToOne.Inner.Game3`.

/-- The sum of two coordinate subspaces is the coordinate subspace of the union. -/
theorem coordSubspace_sup {κ : Type*} [Fintype κ] [DecidableEq κ] (S T : Finset κ) :
    coordSubspace S ⊔ coordSubspace T = coordSubspace (S ∪ T) := by
  rw [coordSubspace_eq_span_stdBasis, coordSubspace_eq_span_stdBasis,
    coordSubspace_eq_span_stdBasis, ← Submodule.span_union, ← Set.image_union]
  congr 2
  simp

/-- A coordinate subspace on a singleton is the span of one standard basis vector. -/
theorem coordSubspace_singleton {κ : Type*} [Fintype κ] [DecidableEq κ] (i : κ) :
    coordSubspace ({i} : Finset κ) = Submodule.span (ZMod 2) {(stdBasis i : F2Vec κ)} := by
  rw [coordSubspace_eq_span_stdBasis]
  congr 1
  simp

/-- A coordinate subspace on a pair is the span of two standard basis vectors. -/
theorem coordSubspace_pair {κ : Type*} [Fintype κ] [DecidableEq κ] (i i' : κ) :
    coordSubspace ({i, i'} : Finset κ)
      = Submodule.span (ZMod 2) {(stdBasis i : F2Vec κ), stdBasis i'} := by
  rw [coordSubspace_eq_span_stdBasis]
  congr 1
  simp [Set.image_insert_eq]

/-- The standard basis vector of a coordinate `(u,v)` of the tensor space is the pure tensor
`e_u ⊗ e_v`. -/
theorem stdBasis_prod_eq_tensorOf (p : ι × ι) :
    (stdBasis p : F2Vec (ι × ι)) = tensorOf (stdBasis p.1) (stdBasis p.2) := by
  rw [tensorOf_stdBasis]
  rfl

/-- **Definition 6.4 on a coordinate subspace**: the tensor square of `𝔽₂^S` is `𝔽₂^{S × S}`. -/
theorem tensorSquare_coordSubspace (S : Finset ι) :
    tensorSquare (coordSubspace S) = coordSubspace (S ×ˢ S) := by
  refine le_antisymm ?_ ?_
  · rw [tensorSquare, Submodule.span_le]
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact tensorOf_mem_coordSubspace hx hy
  · rw [coordSubspace_eq_span_stdBasis, Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩
    rw [Finset.mem_coe, Finset.mem_product] at hp
    have hbeta : (fun i => (stdBasis i : F2Vec (ι × ι))) p
        = tensorOf (stdBasis p.1) (stdBasis p.2) := stdBasis_prod_eq_tensorOf p
    rw [hbeta]
    exact tensorOf_mem_tensorSquare (stdBasis_mem_coordSubspace hp.1)
      (stdBasis_mem_coordSubspace hp.2)

/-- The block embedding sends standard basis vectors to standard basis vectors. -/
theorem block_stdBasis {t : ℕ} (j : Fin t) (p : ι × ι) :
    block j (stdBasis p) = stdBasis (j, p) := by
  funext q
  rw [block_apply, stdBasis_apply, stdBasis_apply]
  by_cases h : q.1 = j
  · simp [h, Prod.ext_iff]
  · simp [h, Prod.ext_iff]

/-- `E_uv^{(j)}`, the pure tensor `e_u ⊗ e_v` in block `j`, is a standard basis vector of the
ambient space of `𝒱(ℰ')`. -/
theorem block_tensorOf_stdBasis {t : ℕ} (j : Fin t) (u v : ι) :
    block j (tensorOf (stdBasis u) (stdBasis v)) = stdBasis (j, u, v) := by
  rw [tensorOf_stdBasis]
  exact block_stdBasis j (u, v)

/-- The `j`-th block of a coordinate subspace of the tensor space is a coordinate subspace of
`𝒱(ℰ')`. -/
theorem map_block_coordSubspace {t : ℕ} (j : Fin t) (P : Finset (ι × ι)) :
    Submodule.map (block j) (coordSubspace P) = coordSubspace (({j} : Finset (Fin t)) ×ˢ P) := by
  rw [coordSubspace_eq_span_stdBasis, Submodule.map_span, coordSubspace_eq_span_stdBasis]
  congr 1
  ext z
  simp only [Set.mem_image, Finset.coe_product, Set.mem_prod, Finset.coe_singleton,
    Set.mem_singleton_iff, Finset.mem_coe]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨(j, p), ⟨rfl, hp⟩, (block_stdBasis j p).symm ▸ rfl⟩
  · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
    refine ⟨stdBasis q.2, ⟨q.2, hq2, rfl⟩, ?_⟩
    rw [block_stdBasis, ← hq1]

/-- `⨆ j : Fin 2, f j = f 0 ⊔ f 1`, the only form of `⊕𝒰` (Definition 6.4) needed below. -/
theorem iSup_fin_two {M : Type*} [CompleteLattice M] (f : Fin 2 → M) :
    (⨆ j, f j) = f 0 ⊔ f 1 :=
  le_antisymm (iSup_le fun j => by fin_cases j <;> simp)
    (sup_le (le_iSup f 0) (le_iSup f 1))

omit [Fintype ι] [DecidableEq ι] in
/-- Definition 6.4 at `t = 2`, in beta-reduced form. -/
theorem oplusU_two (Us : Fin 2 → Submodule (ZMod 2) (F2Vec ι)) :
    oplusU Us = Submodule.map (block 0) (tensorSquare (Us 0))
      ⊔ Submodule.map (block 1) (tensorSquare (Us 1)) :=
  iSup_fin_two _

/-! ## Positivity of point masses

`game3UnfoldedQuestions` is a three-fold `bind`/`map`, so "this question pair is in the support" is
proved by exhibiting one witness at each stage. These are the elementary positivity lemmas for
`bind`, `map` and the uniform distributions involved. -/

section Positivity

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The mass of an event is nonzero as soon as one point of the event has nonzero mass. -/
theorem probNNReal_ne_zero {μ : FDist α} {E : α → Prop} [DecidablePred E] {a : α}
    (hE : E a) (ha : μ.p a ≠ 0) : μ.probNNReal E ≠ 0 := by
  intro h
  unfold FDist.probNNReal at h
  have hzero := Finset.sum_eq_zero_iff.1 h a (Finset.mem_univ a)
  exact ha (by simpa [hE] using hzero)

/-- Positivity for `bind`: one witness at each of the two stages suffices. -/
theorem bind_p_ne_zero {μ : FDist α} {κ : α → FDist β} {b : β} (a : α)
    (ha : μ.p a ≠ 0) (hb : (κ a).p b ≠ 0) : (μ.bind κ).p b ≠ 0 := by
  rw [FDist.bind_apply]
  intro h
  exact mul_ne_zero ha hb (Finset.sum_eq_zero_iff.1 h a (Finset.mem_univ a))

/-- Positivity for `map`: a preimage of positive mass suffices. -/
theorem map_p_ne_zero {μ : FDist α} {f : α → β} {a : α} {b : β} (hab : f a = b)
    (ha : μ.p a ≠ 0) : (μ.map f).p b ≠ 0 := by
  classical
  rw [FDist.map_apply]
  exact probNNReal_ne_zero hab ha

/-- Every point of a nonempty finite type has positive uniform mass. -/
theorem uniform_p_ne_zero (α : Type*) [Fintype α] [Nonempty α] (a : α) :
    (FDist.uniform α).p a ≠ 0 := by
  rw [FDist.uniform_apply]
  exact inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero (α := α))

/-- Every point of a nonempty `Finset` has positive mass under the uniform distribution on it. -/
theorem uniformOnFinset_p_ne_zero {X : Type*} [Fintype X] [DecidableEq X] {s : Finset X}
    (hs : s.Nonempty) {x : X} (hx : x ∈ s) : (uniformOnFinset s hs).p x ≠ 0 := by
  have hcard : ((s.card : NNReal))⁻¹ ≠ 0 :=
    inv_ne_zero (by exact_mod_cast (Finset.card_pos.2 hs).ne')
  show (if x ∈ s then (s.card : NNReal)⁻¹ else 0) ≠ 0
  simpa [hx] using hcard

end Positivity

/-! ### Positivity of the samples of Definitions 4.4, 5.1 and 6.8 -/

/-- Remark 4.6: every vector of `𝔽₂^S` has positive mass under the uniform law on `𝔽₂^S`. -/
theorem uniformCoord_p_ne_zero {S : Finset ι} {x : F2Vec ι} (hx : x ∈ coordSubspace S) :
    (uniformCoord S).p x ≠ 0 :=
  map_p_ne_zero (coordProj_eq_self_iff.2 hx) (uniform_p_ne_zero _ x)

omit [Fintype ι] in
/-- The thinning outcome "keep every triple whole" of Definition 4.4. -/
theorem thinSet_const_none (E : Tripled ι) : thinSet E (fun _ => none) = E.carrier := by
  ext v
  simp only [thinSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Tripled.carrier,
    Finset.mem_image, Tripled.mem_triple_iff]
  constructor
  · rintro ⟨i, j, rfl⟩
    exact ⟨(i, j), rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p.1, p.2, rfl⟩

/-- **Every thinning outcome that retains the whole tripled set has positive probability, as soon
as `β < 1`.**  This is one of the two facts that make the counterexample below *supported*: the
`β`-thinning of Definition 4.4 keeps each triple whole with probability `1-β` independently, so the
all-whole outcome has probability `(1-β)^{#triples} > 0`. -/
theorem thin_p_carrier_ne_zero {β : NNReal} (hβ : β ≤ 1) (hβ1 : β < 1) (E : Tripled ι) :
    (thin β hβ E).p E.carrier ≠ 0 := by
  rw [thin]
  refine map_p_ne_zero (thinSet_const_none E) ?_
  rw [thinChoices, FDist.iid_apply_pointwise]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  rw [thinChoice_none]
  exact fun h => absurd (tsub_eq_zero_iff_le.1 h) (not_le.2 hβ1)

/-- Positivity for Definition 5.1 at `q₁ = q₂ = 0`, at an outcome in which nothing was thinned:
`𝒥_mid(E,0,0,β,ℓ)` gives positive mass to `(E, ∅, ∅, span(A))` for every `ℓ`-tuple `A` of vectors
of `𝔽₂^E`. -/
theorem midJoint_zero_p_ne_zero {β : NNReal} (hβ : β ≤ 1) (hβ1 : β < 1) (E : Tripled ι) (ℓ : ℕ)
    (A : Fin ℓ → F2Vec ι) (hA : ∀ m, A m ∈ coordSubspace E.carrier)
    (e₁ e₂ : Fin 0 → F2Vec ι) :
    (midJoint E 0 0 β hβ ℓ).p (E.carrier, e₁, e₂, spanOf A) ≠ 0 := by
  rw [midJoint]
  refine bind_p_ne_zero (E.carrier, e₁, e₂) ?_ ?_
  · rw [outerJoint]
    refine bind_p_ne_zero E.carrier (thin_p_carrier_ne_zero hβ hβ1 E) ?_
    refine map_p_ne_zero (a := (e₁, e₂)) rfl ?_
    rw [FDist.prod_apply, FDist.iid_apply_pointwise, FDist.iid_apply_pointwise]
    simp
  · rw [Nat.sub_zero]
    refine map_p_ne_zero (a := A) (by simp) ?_
    rw [FDist.iid_apply_pointwise]
    exact Finset.prod_ne_zero_iff.2 fun m _ => uniformCoord_p_ne_zero (hA m)

/-- **Positivity for Definition 6.8 at an unthinned outcome.**  `𝒥_in(ℰ,β,ℓ)` gives positive mass
to the outcome in which the critical index is `c`, no triple of any block was thinned (so
`ℰ' = ℰ` and the ghost thinnings are all trivial), each `U_j` is the span of a prescribed
`ℓ`-tuple `A_j` of vectors of `𝔽₂^{E_j}`, and the extra sampled vector is a prescribed
`x ∈ 𝔽₂^{E_c}`. -/
theorem innerJoint_p_ne_zero {t : ℕ} [NeZero t] (Es : Fin t → Tripled ι) {β : NNReal}
    (hβ : β ≤ 1) (hβ1 : β < 1) (ℓ : ℕ) (c : Fin t) (A : Fin t → Fin ℓ → F2Vec ι)
    (hA : ∀ j m, A j m ∈ coordSubspace (Es j).carrier)
    {x : F2Vec ι} (hx : x ∈ coordSubspace (Es c).carrier) :
    (innerJoint Es β hβ ℓ).p
        (c, (fun j => spanOf (A j)), (fun j => (Es j).carrier),
          Function.update (fun j => spanOf (A j)) c
            (spanOf (A c) ⊔ Submodule.span (ZMod 2) {x})) ≠ 0 := by
  rw [innerJoint]
  refine bind_p_ne_zero
    (c, fun j => ((Es j).carrier, (fun i => i.elim0), (fun i => i.elim0), spanOf (A j))) ?_ ?_
  · rw [FDist.prod_apply]
    refine mul_ne_zero (uniform_p_ne_zero _ c) ?_
    rw [FDist.pi_apply]
    exact Finset.prod_ne_zero_iff.2 fun j _ =>
      midJoint_zero_p_ne_zero hβ hβ1 (Es j) ℓ (A j) (hA j) _ _
  · exact map_p_ne_zero (a := x) (by simp) (uniformCoord_p_ne_zero hx)

/-- **Definition 6.29 draws its advice from the unsaturated collection.**  This is the second fact
that makes the counterexample supported: `game3UnfoldedQuestions` samples `𝒜` uniformly from
`𝒜_c(ℰ',2ℓ₁,s)` (`adviceFinset`, Definition 6.13) and *not* from the saturated sub-collection
`𝒜*_c(ℰ',2ℓ₁,s)` (`satAdviceFinset`), so an advice sequence whose critical component is entirely
zero — which is never saturated — has positive probability. -/
theorem uniformAdvice_p_ne_zero {t ℓ q : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι)
    {A : MixedAdvice ι t ℓ q} (hA : IsAdvice J Es A) : (uniformAdvice J Es).p A ≠ 0 :=
  uniformOnFinset_p_ne_zero _ (mem_adviceFinset.2 hA)

/-! ### Supportedness of `game3UnfoldedQuestions` -/

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- **Every "nothing was thinned" question pair of Definition 6.29 is in the support**, for any
`β < 1`.

Concretely: fix a sequence `ℰ` of tripled sets, a critical index `c`, an `ℓ₂`-tuple `A_j` of
vectors of `𝔽₂^{E_j}` for each block, a vector `x ∈ 𝔽₂^{E_c}` and an advice sequence
`𝒜 ∈ 𝒜_c(ℰ,2ℓ₁,s)`.  Then the question pair in which `ℰ' = ℰ` (no thinning, and every ghost
thinning trivial), `U_j = span(A_j)`, `U'_c = U_c + span(x)`, `L = σ(𝒜_{[ℓ₁]})` and
`L' = σ(𝒜_{[ℓ₁+1]})` has positive probability.

The two inputs are `thin_p_carrier_ne_zero` (an unthinned outcome has probability `(1-β)^k > 0`)
and `uniformAdvice_p_ne_zero` (Definition 6.29 samples from the *unsaturated* `𝒜_c`). -/
theorem game3Questions_p_ne_zero {H : Hypergraph3 V} {k ℓ₁ ℓ₂ t s : ℕ} (hℓ₁ : 1 ≤ ℓ₁)
    {β : NNReal} (hβ : β ≤ 1) (hβ1 : β < 1) [NeZero t] [Nonempty (EdgeChoice H k)]
    (Es : EdgeSeq H k t) (c : Fin t) (A : Fin t → Fin ℓ₂ → F2Vec (VertexIndex V k))
    (hA : ∀ j m, A j m ∈ coordSubspace (tripledOf (Es j)).carrier)
    {x : F2Vec (VertexIndex V k)} (hx : x ∈ coordSubspace (tripledOf (Es c)).carrier)
    (adv : MixedAdvice (VertexIndex V k) t (2 * ℓ₁) (advLength (2 * ℓ₁) s))
    (hadv : IsAdvice (critOne c) (fun j => (tripledOf (Es j)).carrier) adv) :
    (game3UnfoldedQuestions H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).p
        (((fun j => (tripledOf (Es j)).carrier),
          Function.update (fun j => spanOf (A j)) c
            (spanOf (A c) ⊔ Submodule.span (ZMod 2) {x}),
          sigmaSub c ℓ₁ s (ℓ₁ + 1) (by omega) adv),
         (Es, (fun j => spanOf (A j)), sigmaSub c ℓ₁ s ℓ₁ (by omega) adv)) ≠ 0 := by
  rw [game3UnfoldedQuestions]
  refine bind_p_ne_zero Es ?_ ?_
  · rw [FDist.pi_apply]
    exact Finset.prod_ne_zero_iff.2 fun j _ => uniform_p_ne_zero _ _
  · refine bind_p_ne_zero
      (c, (fun j => spanOf (A j)), (fun j => (tripledOf (Es j)).carrier),
        Function.update (fun j => spanOf (A j)) c (spanOf (A c) ⊔ Submodule.span (ZMod 2) {x}))
      (innerJoint_p_ne_zero _ hβ hβ1 ℓ₂ c A hA hx) ?_
    exact map_p_ne_zero (a := adv) rfl (uniformAdvice_p_ne_zero _ _ hadv)

/-! ## Computing `σ(𝒜)` for a two-block advice with zero critical component -/

omit [Fintype ι] [DecidableEq ι] in
/-- Equation (6.1) at an all-zero critical advice component: `Lvec` vanishes. -/
theorem Lvec_of_zero {ℓ s q : ℕ} (u : F2Vec (Fin ℓ)) :
    Lvec ℓ s (fun _ : Fin q => (0 : F2Vec ι)) u = 0 := by
  unfold Lvec
  refine Finset.sum_eq_zero fun i _ => ?_
  have hb : lvecBlock s (fun _ : Fin q => (0 : F2Vec ι)) i = 0 := by
    unfold lvecBlock
    refine Finset.sum_eq_zero fun m _ => ?_
    have h0 : ∀ n : ℕ, advEntry (fun _ : Fin q => (0 : F2Vec ι)) n = 0 := by
      intro n
      unfold advEntry
      split <;> rfl
    rw [h0, h0]
    funext p
    simp [tensorOf]
  rw [hb, smul_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- Notation 6.15 for two blocks with critical index `0` and zero critical advice: `ρ(𝒜)_b` is the
`b`-th tensor-advice vector of the noncritical block, placed in that block. -/
theorem rhoAdv_two_block {ℓ q : ℕ} (s : ℕ) (A : MixedAdvice ι 2 ℓ q)
    (hvec : ∀ m, A.vec 0 m = 0) (b : Fin ℓ) :
    rhoAdv ({0} : Finset (Fin 2)) s A b = block 1 (A.tensor 1 b) := by
  have hv : A.vec 0 = fun _ => 0 := funext hvec
  have hcompl : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  rw [rhoAdv, Mvec, Finset.sum_singleton, hv, Lvec_of_zero, map_zero, zero_add, hcompl,
    Finset.sum_singleton]
  congr 1
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    simp [hb']
  · intro h
    exact absurd (Finset.mem_univ b) h

/-- Notation 6.15 for two blocks with critical index `0` and zero critical advice:
`σ(𝒜)` is spanned by the noncritical tensor-advice vectors. -/
theorem sigmaAdv_two_block {ℓ q : ℕ} (s : ℕ) (A : MixedAdvice ι 2 ℓ q)
    (hvec : ∀ m, A.vec 0 m = 0) :
    sigmaAdv ({0} : Finset (Fin 2)) s A
      = Submodule.span (ZMod 2) (Set.range fun b => block 1 (A.tensor 1 b)) := by
  rw [sigmaAdv_eq_span_rho]
  exact congrArg _ (congrArg Set.range (funext (rhoAdv_two_block s A hvec)))

/-- The range of a family indexed by `Fin 1`. -/
theorem range_fin_one {γ : Type*} (f : Fin 1 → γ) : Set.range f = {f 0} := by
  ext z
  simp only [Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b, rfl⟩
    rw [Subsingleton.elim b 0]
  · rintro rfl
    exact ⟨0, rfl⟩

/-- The range of a family indexed by `Fin 2`. -/
theorem range_fin_two {γ : Type*} (f : Fin 2 → γ) : Set.range f = {f 0, f 1} := by
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b, rfl⟩
    fin_cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

/-- The full coordinate subspace is everything. -/
theorem coordSubspace_univ {κ : Type*} [Fintype κ] [DecidableEq κ] :
    coordSubspace (Finset.univ : Finset κ) = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_coordSubspace_iff.2 fun i hi => absurd (Finset.mem_univ i) hi

/-! ## The configuration

`H` is a single hyperedge on `V = Fin 3`, and `k = ℓ₁ = ℓ₂ = s = 1`, `t = 2`. -/

/-- The hypergraph of the counterexample: one hyperedge `{0,1,2}` on `V = Fin 3`. -/
def ceGraph : Hypergraph3 (Fin 3) where
  edges := {Finset.univ}
  card_eq_three := by decide

/-- The unique element of `𝓔(H,1)` (Definition 4.2): the single edge, taken in the single copy. -/
def ceEdge : EdgeChoice ceGraph 1 := fun _ => ⟨Finset.univ, by decide⟩

instance : Nonempty (EdgeChoice ceGraph 1) := ⟨ceEdge⟩

/-- Definition 6.26 at `t = 2`: the constant sequence `ℰ = (E, E)`. -/
def ceEdges : EdgeSeq ceGraph 1 2 := fun _ => ceEdge

/-- The paper's `e_a`, a coordinate of `𝒱(H,1) = [1] × V`.  `ceVertex 0`, `ceVertex 1`,
`ceVertex 2` are the `e₁`, `e₂`, `e₃` of the discussion. -/
def ceVertex (a : Fin 3) : VertexIndex (Fin 3) 1 := (0, a)

/-- The tripled set of Definition 4.2 attached to `ceEdge` is all of `𝒱(H,1)`: it has
`3 * 1 = 3` elements and `𝒱(H,1)` has `1 * 3 = 3`. -/
theorem ceCarrier (j : Fin 2) : (tripledOf (ceEdges j)).carrier = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [Tripled.card_carrier, tripledOf_numTriples]
  simp

/-- `E_ab^{(j)}`: the coordinate of `𝒱(ℰ)` carrying `e_a ⊗ e_b` in block `j`. -/
def ceCoord (j : Fin 2) (a b : Fin 3) :
    Fin 2 × VertexIndex (Fin 3) 1 × VertexIndex (Fin 3) 1 :=
  (j, ceVertex a, ceVertex b)

/-- The `ℓ₂ = 1` vector sampled in each block by `𝒥_mid`, so that `U₁ = U₂ = ⟨e₁⟩`. -/
def ceSpanVec : Fin 2 → Fin 1 → F2Vec (VertexIndex (Fin 3) 1) :=
  fun _ _ => stdBasis (ceVertex 0)

/-- The extra vector sampled by `𝒥_in` at the critical index, so that `U'₁ = ⟨e₁,e₂⟩`. -/
def ceExtra : F2Vec (VertexIndex (Fin 3) 1) := stdBasis (ceVertex 1)

/-- The advice sequence of Definition 6.13 used by the counterexample: all critical-block vectors
are zero, and the two noncritical matrix-advice vectors are `E₂₂^{(2)}` and `E₃₃^{(2)}`.

All-zero critical advice is legal because Definition 6.29 draws from the *unsaturated* collection
`𝒜_c(ℰ',2ℓ₁,s)`; see `uniformAdvice_p_ne_zero`. -/
def ceAdvice : MixedAdvice (VertexIndex (Fin 3) 1) 2 (2 * 1) (advLength (2 * 1) 1) where
  tensor j b :=
    if j = 1 then
      (if b = 0 then tensorOf (stdBasis (ceVertex 1)) (stdBasis (ceVertex 1))
        else tensorOf (stdBasis (ceVertex 2)) (stdBasis (ceVertex 2)))
    else 0
  vec _ _ := 0

@[simp] theorem ceAdvice_vec (j : Fin 2) (m : Fin (advLength (2 * 1) 1)) :
    ceAdvice.vec j m = 0 := rfl

@[simp] theorem ceAdvice_tensor_zero (b : Fin (2 * 1)) : ceAdvice.tensor 0 b = 0 := rfl

theorem ceAdvice_tensor_one_zero :
    ceAdvice.tensor 1 0 = tensorOf (stdBasis (ceVertex 1)) (stdBasis (ceVertex 1)) := rfl

theorem ceAdvice_tensor_one_one :
    ceAdvice.tensor 1 1 = tensorOf (stdBasis (ceVertex 2)) (stdBasis (ceVertex 2)) := rfl

/-- Definition 6.13: the advice sequence of the counterexample really is an element of
`𝒜_c(ℰ', 2ℓ₁, s)` for `c = 0`. -/
theorem ceAdvice_isAdvice :
    IsAdvice (critOne (0 : Fin 2)) (fun j => (tripledOf (ceEdges j)).carrier) ceAdvice := by
  constructor
  · intro j hj
    refine ⟨fun b => ?_, fun m => rfl⟩
    show ceAdvice.tensor j b
      ∈ coordSubspace ((tripledOf (ceEdges j)).carrier ×ˢ (tripledOf (ceEdges j)).carrier)
    rw [ceCarrier, show (Finset.univ : Finset (VertexIndex (Fin 3) 1)) ×ˢ Finset.univ
      = Finset.univ from rfl, coordSubspace_univ]
    exact Submodule.mem_top
  · intro c hc
    have hc0 : c = 0 := by simpa using hc
    subst hc0
    exact ⟨fun m => by rw [ceAdvice_vec]; exact Submodule.zero_mem _, fun b => rfl⟩

/-! ## The question pair, and the four subspaces of Definition 6.29 -/

/-- Alice's question `(ℰ, 𝒰, L)` of the counterexample, written exactly as `game3UnfoldedQuestions`
produces it. -/
def ceAlice : AliceQ3 ceGraph 1 2 :=
  (ceEdges, (fun j => spanOf (ceSpanVec j)), sigmaSub (0 : Fin 2) 1 1 1 (by omega) ceAdvice)

/-- Bob's question `(ℰ', 𝒰', L')` of the counterexample, written exactly as `game3UnfoldedQuestions`
produces it. -/
def ceBob : BobQ3 (Fin 3) 1 2 :=
  ((fun j => (tripledOf (ceEdges j)).carrier),
    Function.update (fun j => spanOf (ceSpanVec j)) 0
      (spanOf (ceSpanVec 0) ⊔ Submodule.span (ZMod 2) {ceExtra}),
    sigmaSub (0 : Fin 2) 1 1 (1 + 1) (by omega) ceAdvice)

/-- `U₁ = U₂ = ⟨e₁⟩`. -/
theorem ceSpan_eq (j : Fin 2) :
    spanOf (ceSpanVec j) = coordSubspace ({ceVertex 0} : Finset (VertexIndex (Fin 3) 1)) := by
  rw [coordSubspace_singleton, spanOf, range_fin_one]
  rfl

/-- `U'₁ = ⟨e₁, e₂⟩`: the critical subspace gains the extra sampled vector `e₂`. -/
theorem ceBob_sub_zero :
    ceBob.2.1 0 = coordSubspace ({ceVertex 0, ceVertex 1} : Finset (VertexIndex (Fin 3) 1)) := by
  show Function.update (fun j => spanOf (ceSpanVec j)) 0
      (spanOf (ceSpanVec 0) ⊔ Submodule.span (ZMod 2) {ceExtra}) 0 = _
  rw [Function.update_self, ceSpan_eq, coordSubspace_singleton, coordSubspace_pair, ceExtra,
    ← Submodule.span_union]
  congr 1

/-- `U'₂ = U₂ = ⟨e₁⟩`: the noncritical subspace is untouched. -/
theorem ceBob_sub_one :
    ceBob.2.1 1 = coordSubspace ({ceVertex 0} : Finset (VertexIndex (Fin 3) 1)) := by
  show Function.update (fun j => spanOf (ceSpanVec j)) 0
      (spanOf (ceSpanVec 0) ⊔ Submodule.span (ZMod 2) {ceExtra}) 1 = _
  rw [Function.update_of_ne (by decide), ceSpan_eq]

/-- Notation 6.15 at the counterexample's advice: `σ(𝒜_{[q₀]})` is spanned by the first `q₀`
noncritical tensor-advice vectors, placed in the noncritical block. -/
theorem ceSigmaSub (q₀ : ℕ) (h : q₀ ≤ 2 * 1) :
    sigmaSub (0 : Fin 2) 1 1 q₀ h ceAdvice
      = Submodule.span (ZMod 2) (Set.range fun b : Fin q₀ =>
          block (1 : Fin 2) (ceAdvice.tensor 1 (Fin.castLE h b))) := by
  rw [sigmaSub, sigmaAdv_two_block _ _ (fun m => rfl)]
  rfl

/-- `L = ⟨E₂₂^{(2)}⟩`. -/
theorem ceL_eq : ceAlice.2.2 = coordSubspace ({ceCoord 1 1 1} : Finset _) := by
  have hb : block (1 : Fin 2) (ceAdvice.tensor 1 (Fin.castLE (by omega) (0 : Fin 1)))
      = stdBasis (ceCoord 1 1 1) := block_tensorOf_stdBasis 1 (ceVertex 1) (ceVertex 1)
  show sigmaSub (0 : Fin 2) 1 1 1 (by omega) ceAdvice = _
  rw [ceSigmaSub, range_fin_one, hb, coordSubspace_singleton]

/-- `L' = ⟨E₂₂^{(2)}, E₃₃^{(2)}⟩`. -/
theorem ceL'_eq : ceBob.2.2 = coordSubspace ({ceCoord 1 1 1, ceCoord 1 2 2} : Finset _) := by
  have hb0 : block (1 : Fin 2) (ceAdvice.tensor 1 (Fin.castLE (by omega) (0 : Fin (1 + 1))))
      = stdBasis (ceCoord 1 1 1) := block_tensorOf_stdBasis 1 (ceVertex 1) (ceVertex 1)
  have hb1 : block (1 : Fin 2) (ceAdvice.tensor 1 (Fin.castLE (by omega) (1 : Fin (1 + 1))))
      = stdBasis (ceCoord 1 2 2) := block_tensorOf_stdBasis 1 (ceVertex 2) (ceVertex 2)
  show sigmaSub (0 : Fin 2) 1 1 (1 + 1) (by omega) ceAdvice = _
  rw [ceSigmaSub, range_fin_two, hb0, hb1, coordSubspace_pair]

/-! ### `⊕𝒰`, `⊕𝒰'`, `S` and `B` -/

/-- Definition 6.4 at two blocks whose tensor squares are coordinate subspaces. -/
theorem oplusU_two_eq {Us : Fin 2 → Submodule (ZMod 2) (F2Vec ι)} {P₀ P₁ : Finset (ι × ι)}
    (h0 : tensorSquare (Us 0) = coordSubspace P₀)
    (h1 : tensorSquare (Us 1) = coordSubspace P₁) :
    oplusU Us
      = coordSubspace (({0} : Finset (Fin 2)) ×ˢ P₀ ∪ ({1} : Finset (Fin 2)) ×ˢ P₁) := by
  rw [oplusU_two, h0, h1, map_block_coordSubspace, map_block_coordSubspace, coordSubspace_sup]

/-- `⊕𝒰 = ⟨E₁₁^{(1)}, E₁₁^{(2)}⟩`. -/
theorem ceOplusU_alice :
    oplusU ceAlice.2.1 = coordSubspace ({ceCoord 0 0 0, ceCoord 1 0 0} : Finset _) := by
  have h0 : tensorSquare (ceAlice.2.1 0)
      = coordSubspace (({ceVertex 0} : Finset (VertexIndex (Fin 3) 1)) ×ˢ {ceVertex 0}) := by
    rw [show ceAlice.2.1 0 = coordSubspace ({ceVertex 0} : Finset (VertexIndex (Fin 3) 1)) from
      ceSpan_eq 0, tensorSquare_coordSubspace]
  have h1 : tensorSquare (ceAlice.2.1 1)
      = coordSubspace (({ceVertex 0} : Finset (VertexIndex (Fin 3) 1)) ×ˢ {ceVertex 0}) := by
    rw [show ceAlice.2.1 1 = coordSubspace ({ceVertex 0} : Finset (VertexIndex (Fin 3) 1)) from
      ceSpan_eq 1, tensorSquare_coordSubspace]
  rw [oplusU_two_eq h0 h1]
  exact congrArg coordSubspace (by decide)

/-- `⊕𝒰' = ⟨E₁₁^{(1)}, E₁₂^{(1)}, E₂₁^{(1)}, E₂₂^{(1)}, E₁₁^{(2)}⟩`: the critical block contributes
the *whole* tensor square of the two-dimensional `U'₁`, which is where the paper's dimension count
breaks down. -/
theorem ceOplusU_bob :
    oplusU ceBob.2.1 = coordSubspace ({ceCoord 0 0 0, ceCoord 0 0 1, ceCoord 0 1 0,
      ceCoord 0 1 1, ceCoord 1 0 0} : Finset _) := by
  have h0 : tensorSquare (ceBob.2.1 0)
      = coordSubspace (({ceVertex 0, ceVertex 1} : Finset (VertexIndex (Fin 3) 1))
          ×ˢ {ceVertex 0, ceVertex 1}) := by
    rw [ceBob_sub_zero, tensorSquare_coordSubspace]
  have h1 : tensorSquare (ceBob.2.1 1)
      = coordSubspace (({ceVertex 0} : Finset (VertexIndex (Fin 3) 1)) ×ˢ {ceVertex 0}) := by
    rw [ceBob_sub_one, tensorSquare_coordSubspace]
  rw [oplusU_two_eq h0 h1]
  exact congrArg coordSubspace (by decide)

/-- The coordinates of the verifier's comparison space `S = L + ⊕𝒰`. -/
def ceCheckCoords : Finset (Fin 2 × VertexIndex (Fin 3) 1 × VertexIndex (Fin 3) 1) :=
  {ceCoord 0 0 0, ceCoord 1 0 0, ceCoord 1 1 1}

/-- The coordinates of Bob's space `B = L' + ⊕𝒰'`. -/
def ceBobCoords : Finset (Fin 2 × VertexIndex (Fin 3) 1 × VertexIndex (Fin 3) 1) :=
  {ceCoord 0 0 0, ceCoord 0 0 1, ceCoord 0 1 0, ceCoord 0 1 1,
    ceCoord 1 0 0, ceCoord 1 1 1, ceCoord 1 2 2}

/-- `S = L + ⊕𝒰 = ⟨E₁₁^{(1)}, E₁₁^{(2)}, E₂₂^{(2)}⟩`. -/
theorem ceCheckSpace_eq : trueCheckSpace ceAlice.2.2 ceAlice = coordSubspace ceCheckCoords := by
  rw [trueCheckSpace, ceL_eq, ceOplusU_alice, coordSubspace_sup]
  exact congrArg coordSubspace (by decide)

/-- `B = L' + ⊕𝒰' = ⟨E₁₁^{(1)}, E₁₂^{(1)}, E₂₁^{(1)}, E₂₂^{(1)}, E₁₁^{(2)}, E₂₂^{(2)},
E₃₃^{(2)}⟩`. -/
theorem ceBobSpace_eq : bobSpace ceBob = coordSubspace ceBobCoords := by
  rw [bobSpace, ceL'_eq, ceOplusU_bob, coordSubspace_sup]
  exact congrArg coordSubspace (by decide)

/-- `dim S = 3`. -/
theorem ceCheckSpace_finrank : Module.finrank (ZMod 2) (trueCheckSpace ceAlice.2.2 ceAlice) = 3 := by
  rw [ceCheckSpace_eq, finrank_coordSubspace]
  decide

/-- `dim B = 7`. -/
theorem ceBobSpace_finrank : Module.finrank (ZMod 2) (bobSpace ceBob) = 7 := by
  rw [ceBobSpace_eq, finrank_coordSubspace]
  decide

/-- Definition 6.29's `L + ⊕𝒰 ⊆ L' + ⊕𝒰'` at the counterexample. -/
theorem ceCheckSpace_le_bobSpace : trueCheckSpace ceAlice.2.2 ceAlice ≤ bobSpace ceBob := by
  rw [ceCheckSpace_eq, ceBobSpace_eq]
  exact coordSubspace_mono (by decide)

/-! ## Alice's answer

Alice plays the honest prover of Lemma 6.30 for the proper 2-colouring `h(e₁) = 1`,
`h(e₂) = h(e₃) = 0`, i.e. the blockwise quadratic encoding `f(x ⊗ y) = h(x)h(y)`.  Legality is
`snrSatisfying_colorPacket`, so nothing has to be rebuilt here. -/

/-- The proper 2-colouring `h(e₁) = 1`, `h(e₂) = h(e₃) = 0` of the single hyperedge. -/
def ceColoring : Fin 3 → Bool := fun v => v = 0

/-- The colouring is proper: the single hyperedge is not monochromatic. -/
theorem ceColoring_isColoring : IsColoring ceGraph ceColoring := by
  intro e he
  have heq : e = Finset.univ := by simpa [ceGraph] using he
  subst heq
  intro hmono
  exact absurd (hmono 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)) (by decide)

/-- **Alice's answer is legal.**  The blockwise quadratic encoding of `ceColoring` is
SNR-satisfying (Definition 6.6) for the tripled packet of Alice's question, which is exactly the
first clause of Definition 6.29's acceptance predicate. -/
theorem ceAlice_answer_snrSatisfying :
    SNRSatisfying (packetOf ceAlice.1 ceAlice.2.1)
      ((funOfCoeff (colorPacket 1 2 ceColoring)).domRestrict
        (packetOf ceAlice.1 ceAlice.2.1).packetN) :=
  snrSatisfying_colorPacket ceColoring_isColoring ceAlice.1 ceAlice.2.1

/-! ## Supportedness -/

/-- **The question pair is in the support of `game3UnfoldedQuestions`**, for every `β < 1`.

This is `game3Questions_p_ne_zero` instantiated at the configuration: `ℰ' = ℰ` (nothing thinned,
every ghost thinning trivial), `U_j = ⟨e₁⟩`, extra vector `e₂`, and the all-zero-critical advice
`ceAdvice ∈ 𝒜_0(ℰ, 2, 1)`. -/
theorem ceQuestions_p_ne_zero {β : NNReal} (hβ : β ≤ 1) (hβ1 : β < 1) :
    (game3UnfoldedQuestions ceGraph 1 1 1 2 1 le_rfl β hβ).p (ceBob, ceAlice) ≠ 0 := by
  have hmem : ∀ (j : Fin 2) (x : F2Vec (VertexIndex (Fin 3) 1)),
      x ∈ coordSubspace (tripledOf (ceEdges j)).carrier := by
    intro j x
    rw [ceCarrier, coordSubspace_univ]
    exact Submodule.mem_top
  exact game3Questions_p_ne_zero le_rfl hβ hβ1 ceEdges 0 ceSpanVec
    (fun j m => hmem j _) (hmem 0 ceExtra) ceAdvice ceAdvice_isAdvice

/-! ## The unfolded comparison fibre has exactly 16 elements -/

/-- **The literal Definition 6.29 comparison on `trueCheckSpace` has a 16-element fibre.**

By `card_bobFunctionals_eq` the fibre has `2^{dim B - dim S}` elements, and `dim S = 3`,
`dim B = 7`.  Concretely the accepted `g` are exactly the functionals whose restriction to
`U'₁ ⊗ U'₁` is the matrix `[[1,a],[b,c]]` and whose value on `E₃₃^{(2)}` is a free bit `z`: four
free bits, `16` answers.  The paper claims at most `4`. -/
theorem ce_card_bobFunctionals_eq_sixteen :
    Nat.card {g : ↥(bobSpace ceBob) →ₗ[ZMod 2] ZMod 2 //
        g.comp (Submodule.inclusion ceCheckSpace_le_bobSpace)
          = (funOfCoeff (colorPacket 1 2 ceColoring)).domRestrict (trueCheckSpace ceAlice.2.2 ceAlice)}
      = 16 := by
  rw [card_bobFunctionals_eq ceBob ceCheckSpace_le_bobSpace, ceBobSpace_finrank,
    ceCheckSpace_finrank]
  norm_num

/-- The dimension bound `dim B ≤ dim S + 2`, which `card_bobFunctionals_le_four` takes as a
hypothesis and TR26-179 asserts without proof after Definition 6.29, fails at this question pair:
Bob's space has *four* more dimensions than the comparison space, not two. -/
theorem ce_not_finrank_bobSpace_le :
    ¬ Module.finrank (ZMod 2) (bobSpace ceBob)
        ≤ Module.finrank (ZMod 2) (trueCheckSpace ceAlice.2.2 ceAlice) + 2 := by
  rw [ceBobSpace_finrank, ceCheckSpace_finrank]
  omega

/-! ## The conclusion -/

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- **The "at most 4-to-1" property that TR26-179 attaches to Definition 6.29**, read on the
paper's Bob alphabet (the linear functionals on `B = L' + ⊕𝒰'`) exactly as in
`card_bobFunctionals_le_four`: for every question pair of positive probability under
`game3UnfoldedQuestions` with `S ≤ B`, and every *legal* (SNR-satisfying) Alice answer, at most
four Bob functionals agree with Alice on `S = L + ⊕𝒰`. -/
def IsAtMostFourToOne (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s : ℕ) (hℓ₁ : 1 ≤ ℓ₁) (β : NNReal)
    (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] : Prop :=
  ∀ (x : BobQ3 V k t) (y : AliceQ3 H k t),
    (game3UnfoldedQuestions H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).p (x, y) ≠ 0 →
      ∀ (hS : trueCheckSpace y.2.2 y ≤ bobSpace x) (b : PacketVec V k t),
        SNRSatisfying (packetOf y.1 y.2.1)
            ((funOfCoeff b).domRestrict (packetOf y.1 y.2.1).packetN) →
        Nat.card {g : ↥(bobSpace x) →ₗ[ZMod 2] ZMod 2 //
          g.comp (Submodule.inclusion hS) = (funOfCoeff b).domRestrict (trueCheckSpace y.2.2 y)} ≤ 4

/-- **A counterexample to `IsAtMostFourToOne` for the unfolded comparison.**

For the single-hyperedge hypergraph on three vertices, at `k = ℓ₁ = ℓ₂ = s = 1`, `t = 2` and any
`β < 1`, there is a question pair in the support of `game3UnfoldedQuestions` and a legal Alice
answer with `16` Bob functionals agreeing on `trueCheckSpace`, so `IsAtMostFourToOne` fails at
these parameters. The linear-algebra step of the paper's argument is refuted separately by
`finrank_tensorSquare_gap`. The statement concerns `game3UnfoldedQuestions` and
`trueCheckSpace`, not the folded verifier `game3` (questions from `game3Questions`, comparison on
`checkSpace x y`). -/
theorem not_isAtMostFourToOne_game3 {β : NNReal} (hβ : β ≤ 1) (hβ1 : β < 1) :
    ¬ IsAtMostFourToOne ceGraph 1 1 1 2 1 le_rfl β hβ := by
  intro h
  have h16 := h ceBob ceAlice (ceQuestions_p_ne_zero hβ hβ1) ceCheckSpace_le_bobSpace
    (colorPacket 1 2 ceColoring) ceAlice_answer_snrSatisfying
  rw [ce_card_bobFunctionals_eq_sixteen] at h16
  omega

/-- **The counterexample, as an existential.**  There are parameters, a question pair of positive
probability under `game3UnfoldedQuestions` and a legal (SNR-satisfying) Alice answer whose fibre of
accepted Bob answers has exactly `16` elements — four times the paper's claimed bound. -/
theorem exists_supported_question_with_sixteen_bob_answers {β : NNReal} (hβ : β ≤ 1)
    (hβ1 : β < 1) :
    ∃ (x : BobQ3 (Fin 3) 1 2) (y : AliceQ3 ceGraph 1 2) (b : PacketVec (Fin 3) 1 2)
      (hS : trueCheckSpace y.2.2 y ≤ bobSpace x),
      (game3UnfoldedQuestions ceGraph 1 1 1 2 1 le_rfl β hβ).p (x, y) ≠ 0 ∧
        SNRSatisfying (packetOf y.1 y.2.1)
          ((funOfCoeff b).domRestrict (packetOf y.1 y.2.1).packetN) ∧
        Nat.card {g : ↥(bobSpace x) →ₗ[ZMod 2] ZMod 2 //
          g.comp (Submodule.inclusion hS)
            = (funOfCoeff b).domRestrict (trueCheckSpace y.2.2 y)} = 16 :=
  ⟨ceBob, ceAlice, colorPacket 1 2 ceColoring, ceCheckSpace_le_bobSpace,
    ceQuestions_p_ne_zero hβ hβ1, ceAlice_answer_snrSatisfying,
    ce_card_bobFunctionals_eq_sixteen⟩

end

end Hardness.FourToOne.Inner
