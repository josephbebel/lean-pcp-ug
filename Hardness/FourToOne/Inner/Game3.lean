import Hardness.FourToOne.Inner.LowRankGrassmann
import Hardness.FourToOne.Middle.Game2b

/-!
# The third 4-to-1 inner game

The sampling law, game operators, completeness, and proved soundness components for the third inner game.
-/

-- The question types are nested `Fin t → …` function spaces over submodules and mixed advice;
-- the default instance-search size limit is not enough to build their `Fintype` instances.
set_option synthInstance.maxSize 4000

namespace Hardness.FourToOne.Inner

open scoped BigOperators Classical

open Probability Hardness.FourToOne.Outer Probability Hardness.FourToOne.Middle Probability
open Games

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [Fintype V] [LinearOrder V]

/-! ## Definition 6.26: sequences of tripled sets -/

/-- **Definition 6.26 of TR26-179**: `𝓔(H,k,t)`, the collection of sequences
`ℰ = (E_1, …, E_t)` with `E_j ∈ 𝓔(H,k)` for every `j ∈ [t]`.  As everywhere in this development a
tripled set is presented by its choice data `EdgeChoice H k` (Definition 4.2). -/
abbrev EdgeSeq (H : Hypergraph3 V) (k t : ℕ) : Type _ := Fin t → EdgeChoice H k

/-- The ambient space in which `𝒱(ℰ)` of Definition 6.3 lives: `t` blocks of
`𝔽₂^{𝒱(H,k)} ⊗ 𝔽₂^{𝒱(H,k)}`, in the tensor encoding of `Hardness.FourToOne.Inner.TripledPacket`. -/
abbrev PacketVec (V : Type*) [Fintype V] [LinearOrder V] (k t : ℕ) : Type _ :=
  F2Vec (Fin t × VertexIndex V k × VertexIndex V k)

/-- The tripled packet `(ℰ,𝒰)` of Definition 6.5 attached to a pair of question components.

The subspaces are intersected with `𝔽₂^{E_j}` so that Definition 6.5's requirement
`U_j ⊆ 𝔽₂^{E_j}` holds for *every* value of the question type; on the support of the question
distributions of Definitions 6.27 and 6.29 the intersection is inert (`packetOf_sub_of_le`).

Marked `@[reducible]` so that `(packetOf Es Us).size` unfolds to `t`: `SNRSatisfying` quantifies
over `Fin P.size`, and `rw` refuses to see through a semireducible projection there. -/
@[reducible] def packetOf {H : Hypergraph3 V} {k t : ℕ} (Es : EdgeSeq H k t)
    (Us : Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k))) :
    TripledPacket (VertexIndex V k) where
  size := t
  tripled := fun j => tripledOf (Es j)
  sub := fun j => Us j ⊓ coordSubspace (tripledOf (Es j)).carrier
  sub_le := fun _ => inf_le_right

@[simp] theorem packetOf_size {H : Hypergraph3 V} {k t : ℕ} (Es : EdgeSeq H k t)
    (Us : Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k))) :
    (packetOf Es Us).size = t := rfl

@[simp] theorem packetOf_tripled {H : Hypergraph3 V} {k t : ℕ} (Es : EdgeSeq H k t)
    (Us : Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k))) (j : Fin t) :
    (packetOf Es Us).tripled j = tripledOf (Es j) := rfl

@[simp] theorem packetOf_sub {H : Hypergraph3 V} {k t : ℕ} (Es : EdgeSeq H k t)
    (Us : Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k))) (j : Fin t) :
    (packetOf Es Us).sub j = Us j ⊓ coordSubspace (tripledOf (Es j)).carrier := rfl

/-- On the support of the question distributions the meet in `packetOf` is inert, so `packetOf` is
literally the tripled packet `(ℰ,𝒰)` of Definition 6.5. -/
theorem packetOf_sub_of_le {H : Hypergraph3 V} {k t : ℕ} (Es : EdgeSeq H k t)
    (Us : Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k)))
    (h : ∀ j, Us j ≤ coordSubspace (tripledOf (Es j)).carrier) (j : Fin t) :
    (packetOf Es Us).sub j = Us j :=
  inf_eq_left.2 (h j)

/-! ## The ambient functional of an answer -/

/-- Evaluating the ambient functional of an answer on the `j`-th block of `𝒱(ℰ)` reads only the
`j`-th block of the coefficient vector. -/
theorem funOfCoeff_block {k t : ℕ} (F : PacketVec V k t) (j : Fin t)
    (X : F2Vec (VertexIndex V k × VertexIndex V k)) :
    funOfCoeff F (block j X) = funOfCoeff (fun p => F (j, p)) X := by
  rw [funOfCoeff_apply, funOfCoeff_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · exact Finset.sum_congr rfl fun p _ => by simp
  · intro j' _ hj'
    exact Finset.sum_eq_zero fun p _ => by simp [hj']
  · intro h
    exact absurd (Finset.mem_univ j) h

/-! ## Advice collections are nonempty

Definitions 6.27 and 6.29 sample uniformly from `𝒜_c(ℰ',ℓ,s)`; the zero advice sequence always
belongs to it, so the uniform distribution is available without any side condition. -/

/-- The zero mixed-type advice sequence belongs to `𝒜_J(ℰ',ℓ,s)` for every `J` and `ℰ'`, so the
collection of Definition 6.13 is never empty. -/
theorem adviceFinset_nonempty {t ℓ q : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) :
    (adviceFinset (ι := ι) (t := t) (ℓ := ℓ) (q := q) J Es).Nonempty := by
  refine ⟨⟨fun _ _ => 0, fun _ _ => 0⟩, mem_adviceFinset.2 ⟨fun j _ => ⟨fun _ => ?_, fun _ => rfl⟩,
    fun c _ => ⟨fun _ => ?_, fun _ => rfl⟩⟩⟩
  · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

/-- The uniform distribution on `𝒜_J(ℰ',ℓ,s)` (Definition 6.13), the advice sample of
Definitions 6.27 and 6.29. -/
def uniformAdvice {t ℓ q : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) :
    FDist (MixedAdvice ι t ℓ q) :=
  uniformOnFinset (adviceFinset J Es) (adviceFinset_nonempty J Es)

/-! ## The answer dictionary between bilinear forms and functionals on `𝒱(ℰ)`

Definition 6.27's Alice answers with one linear functional on `𝒱(ℰ) = ⊕_j (𝔽₂^{E_j} ⊗ 𝔽₂^{E_j})`,
while Definition 5.20's Alice answers with one bilinear form `f_j` per block.  The two are the same
datum, and this section is the dictionary; it is the mathematical content of Proposition 6.28. -/

/-- The answer dictionary of Proposition 6.28: a `t`-tuple of coefficient matrices — the answer
type of `Game2b` (Definition 5.20) — read as a coefficient vector on `𝒱(ℰ)`, the answer type of
`Game2c` (Definition 6.27). -/
def packetVecOfMats {k t : ℕ} (M : Answer2b V k t) : PacketVec V k t := fun p => M p.1 p.2.1 p.2.2

/-- The inverse dictionary: the `j`-th block of a coefficient vector on `𝒱(ℰ)` is a coefficient
matrix. -/
def matsOfPacketVec {k t : ℕ} (F : PacketVec V k t) : Answer2b V k t := fun j u v => F (j, u, v)

@[simp] theorem matsOfPacketVec_packetVecOfMats {k t : ℕ} (M : Answer2b V k t) :
    matsOfPacketVec (packetVecOfMats M) = M := rfl

@[simp] theorem packetVecOfMats_matsOfPacketVec {k t : ℕ} (F : PacketVec V k t) :
    packetVecOfMats (matsOfPacketVec F) = F := rfl

/-- The two answer types of Proposition 6.28 are in bijection. -/
def answerEquiv (V : Type*) [Fintype V] [LinearOrder V] (k t : ℕ) :
    Answer2b V k t ≃ PacketVec V k t where
  toFun := packetVecOfMats
  invFun := matsOfPacketVec
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reading a functional on `𝒱(ℰ)` on the `j`-th block gives the bilinear form of the `j`-th
coefficient matrix, through the dictionary `tensorFun`. -/
theorem funOfCoeff_packetVecOfMats_block {k t : ℕ} (M : Answer2b V k t) (j : Fin t)
    (X : F2Vec (VertexIndex V k × VertexIndex V k)) :
    funOfCoeff (packetVecOfMats M) (block j X) = tensorFun (bilinOfMat (M j)) X := by
  have hcoeff : (fun p => packetVecOfMats M (j, p))
      = tensorEquivBilin.symm (bilinOfMat (M j)) := by
    funext p
    rw [tensorEquivBilin_symm_apply, coeffMat_bilinOfMat]
    rfl
  rw [funOfCoeff_block, tensorFun, hcoeff]

/-- The `U_j ⊗ U_j` half of the dictionary: the bilinear form `f|_{U_j ⊗ U_j}` of Definition 6.6
attached to the coefficient vector of a tuple of matrices is the restriction of the `j`-th form. -/
theorem restrictSub_packetVecOfMats {H : Hypergraph3 V} {k t : ℕ} (Es : EdgeSeq H k t)
    (Us : Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k))) (M : Answer2b V k t) (j : Fin t) :
    (packetOf Es Us).restrictSub
        ((funOfCoeff (packetVecOfMats M)).domRestrict (packetOf Es Us).packetN) j
      = (bilinOfMat (M j)).restrict ((packetOf Es Us).sub j) := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  show funOfCoeff (packetVecOfMats M) (block j (tensorOf (x : F2Vec (VertexIndex V k))
      (y : F2Vec (VertexIndex V k)))) = _
  rw [funOfCoeff_packetVecOfMats_block, tensorFun_tensorOf]
  rfl

/-- **The answer dictionary of Proposition 6.28.**  If each block `f_j` of a `Game2b` answer is
symmetric, NAE-satisfying for `E_j` (Definition 4.11) and of rank at most one on `U_j ⊗ U_j`, then
the single functional on `𝒱(ℰ)` it encodes restricts to an SNR-satisfying functional on
`𝒩(ℰ,𝒰)` (Definition 6.6).

This is the "compare Definitions 5.20 and 6.27" step of Proposition 6.28, in the direction that
turns a `Game2b` answer into a `Game2c` answer. -/
theorem snrSatisfying_packetVecOfMats {H : Hypergraph3 V} {k t : ℕ} (Es : EdgeSeq H k t)
    (Us : Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k))) (M : Answer2b V k t)
    (hsymm : ∀ j, IsSymm (bilinOfMat (M j)))
    (hnae : ∀ j, NAESatisfyingBilin (tripledOf (Es j)) (bilinOfMat (M j)))
    (hrank : ∀ j, bilinRankOn (Us j) (bilinOfMat (M j)) ≤ 1) :
    SNRSatisfying (packetOf Es Us)
      ((funOfCoeff (packetVecOfMats M)).domRestrict (packetOf Es Us).packetN) := by
  constructor
  · intro j
    constructor
    · intro i
      show funOfCoeff (packetVecOfMats M) (block j (naeTensor (tripledOf (Es j)) i)) = 1
      rw [funOfCoeff_packetVecOfMats_block, tensorFun_naeTensor]
      exact hnae j i
    · intro x y _ _
      show funOfCoeff (packetVecOfMats M) (block j (symTensor x y)) = 0
      rw [funOfCoeff_packetVecOfMats_block, tensorFun_symTensor, hsymm j x y,
        CharTwo.add_self_eq_zero]
  · intro j
    rw [subBilinRank, restrictSub_packetVecOfMats]
    exact le_trans (bilinRankOn_mono (by simpa using inf_le_left) (bilinOfMat (M j))) (hrank j)

/-! ## Definition 6.27: the game `Game2c` -/

/-- Alice's question in Definition 6.27 of TR26-179: `(ℰ, 𝒜, 𝒰)`.

The advice is carried as the pair `(c, 𝒜)`: Definition 6.13's mixed-type sequence determines the
critical index `c` (its critical component is a tuple of vectors, the others tuples of tensors),
while the structure `MixedAdvice` does not.  See the module docstring. -/
abbrev AliceQ2c (H : Hypergraph3 V) (k t ℓ q : ℕ) : Type _ :=
  EdgeSeq H k t × (Fin t × MixedAdvice (VertexIndex V k) t ℓ q) ×
    (Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k)))

/-- Bob's question in Definition 6.27 of TR26-179: `(ℰ', 𝒜, 𝒰')`. -/
abbrev BobQ2c (V : Type*) [Fintype V] [LinearOrder V] (k t ℓ q : ℕ) : Type _ :=
  (Fin t → Finset (VertexIndex V k)) × (Fin t × MixedAdvice (VertexIndex V k) t ℓ q) ×
    (Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k)))

/-- Steps 1-4 of Definition 6.27 of TR26-179: the joint question distribution of
`Game2c[H, k, ℓ₂, t, s₁, q₀, β]`.  A uniform `ℰ ∈ 𝓔(H,k,t)` (Definition 6.26), then
`(c,𝒰,ℰ',𝒰') ∼ 𝒥_in(ℰ,β,ℓ₂)` (Definition 6.8), then a uniform mixed-type advice sequence
`𝒜 ∈ 𝒜_c(ℰ',q₀,s₁)` (Definition 6.13). -/
def game2cQuestions (H : Hypergraph3 V) (k ℓ₂ t s₁ q₀ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [NeZero t] [Nonempty (EdgeChoice H k)] :
    FDist (BobQ2c V k t q₀ (advLength q₀ s₁) × AliceQ2c H k t q₀ (advLength q₀ s₁)) :=
  (FDist.pi fun _ : Fin t => FDist.uniform (EdgeChoice H k)).bind fun Es =>
    (innerJoint (fun j => tripledOf (Es j)) β hβ ℓ₂).bind fun w =>
      (uniformAdvice (ℓ := q₀) (q := advLength q₀ s₁) (critOne w.1) w.2.2.1).map fun A =>
        ((w.2.2.1, (w.1, A), w.2.2.2), (Es, (w.1, A), w.2.1))

/-- **Definition 6.27 of TR26-179**: the two-prover one-round game
`Game2c[H, k, ℓ₂, t, s₁, q₀, β]`.

As everywhere in this development Bob is the `X`/`A` prover and Alice the `Y`/`B` prover.  Alice's
answer is a linear map `f : 𝒱(ℰ) → 𝔽₂` whose restriction to `𝒩(ℰ,𝒰)` is SNR-satisfying
(Definition 6.6), Bob's is a linear map `g : 𝒱(ℰ') → 𝔽₂`, and the verifier accepts iff
`f|_{𝒱(ℰ')} = g`; both are carried by ambient coefficient vectors (module docstring). -/
def game2c (H : Hypergraph3 V) (k ℓ₂ t s₁ q₀ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [NeZero t] [Nonempty (EdgeChoice H k)] :
    Game (BobQ2c V k t q₀ (advLength q₀ s₁)) (AliceQ2c H k t q₀ (advLength q₀ s₁))
      (PacketVec V k t) (PacketVec V k t) where
  q := game2cQuestions H k ℓ₂ t s₁ q₀ β hβ
  accept x y a b :=
    SNRSatisfying (packetOf y.1 y.2.2)
        ((funOfCoeff b).domRestrict (packetOf y.1 y.2.2).packetN) ∧
      ∀ z ∈ packetSpace x.1, funOfCoeff a z = funOfCoeff b z

@[simp] theorem game2c_accept (H : Hypergraph3 V) (k ℓ₂ t s₁ q₀ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [NeZero t] [Nonempty (EdgeChoice H k)] (x : BobQ2c V k t q₀ (advLength q₀ s₁))
    (y : AliceQ2c H k t q₀ (advLength q₀ s₁)) (a b : PacketVec V k t) :
    (game2c H k ℓ₂ t s₁ q₀ β hβ).accept x y a b ↔
      SNRSatisfying (packetOf y.1 y.2.2)
          ((funOfCoeff b).domRestrict (packetOf y.1 y.2.2).packetN) ∧
        ∀ z ∈ packetSpace x.1, funOfCoeff a z = funOfCoeff b z :=
  Iff.rfl

/-! ## Proposition 6.28

### The question translation

Definition 5.20's advice sequence is a `Fin t`-indexed sequence of `Middle.Advice2b` — a `Sum`,
`Sum.inl` at the critical index and `Sum.inr` elsewhere — while Definition 6.13's is a
`MixedAdvice`, which stores both halves at every index and pads the unused one with zeros, plus an
explicitly transmitted critical index.  The translation below is total in both directions of data
(`mixedOfAdvice2b` pads, `critOfAdvice2b` reads the position of the unique `Sum.inl`), and it is a
bijection *onto the support*, which is all Proposition 6.28 needs. -/

/-- The Definition 6.13 advice (a `MixedAdvice`) built from a Definition 5.20 advice sequence: a
`Sum.inr` block becomes the tensor half at that index with the vector half zero, a `Sum.inl` block
the vector half with the tensor half zero.  On the support of `game2bQuestions` (exactly one
`Sum.inl`, at the critical index `c`) the result lies in `adviceFinset {c} ℰ'`, which is the sample
space of `game2cQuestions`. -/
def mixedOfAdvice2b {k t q₀ q₁ : ℕ} (A : Fin t → Advice2b V k q₀ q₁) :
    MixedAdvice (VertexIndex V k) t q₀ q₁ where
  tensor j := Sum.elim (fun _ => 0) id (A j)
  vec j := Sum.elim id (fun _ => 0) (A j)

/-- The critical index read off a Definition 5.20 advice sequence: the index carrying the `Sum.inl`
block.  Because the sequence is mixed-type (the critical component is a tuple of vectors, the others
tuples of tensors) it determines `c`, which is what makes `Game2c`'s explicitly transmitted `c` not
extra information.  Off the support the value is arbitrary. -/
def critOfAdvice2b {k t q₀ q₁ : ℕ} [NeZero t] (A : Fin t → Advice2b V k q₀ q₁) : Fin t := by
  classical
  exact if h : ∃ j, (A j).isLeft = true then h.choose else 0

/-- The question translation on Bob's side: `(ℰ', 𝒜, 𝒰') ↦ (ℰ', (c, 𝒜̂), 𝒰')`. -/
def toBobQ2c {k t q₀ q₁ : ℕ} [NeZero t] (x : BobQ2b V k t q₀ q₁) : BobQ2c V k t q₀ q₁ :=
  (x.1, (critOfAdvice2b x.2.1, mixedOfAdvice2b x.2.1), x.2.2)

/-- The question translation on Alice's side: `(ℰ, 𝒜, 𝒰) ↦ (ℰ, (c, 𝒜̂), 𝒰)`. -/
def toAliceQ2c {H : Hypergraph3 V} {k t q₀ q₁ : ℕ} [NeZero t] (y : AliceQ2b H k t q₀ q₁) :
    AliceQ2c H k t q₀ q₁ :=
  (y.1, (critOfAdvice2b y.2.1, mixedOfAdvice2b y.2.1), y.2.2)

/-! ### Generic facts about finite distributions

Facts about `FDist` used below to reconcile the two sampling orders. -/

section QuestionLawPlumbing

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Two independent samples may be drawn in either order. -/
theorem bind_comm (μ : FDist α) (ν : FDist β) (κ : α → β → FDist γ) :
    (μ.bind fun a => ν.bind fun b => κ a b) = ν.bind fun b => μ.bind fun a => κ a b := by
  refine FDist.ext fun z => ?_
  simp only [FDist.bind_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun a _ => by ring

/-- A sample that is never looked at may be dropped. -/
theorem bind_const (μ : FDist α) (ν : FDist β) : (μ.bind fun _ => ν) = ν := by
  refine FDist.ext fun b => ?_
  rw [FDist.bind_apply, ← Finset.sum_mul, μ.mass_one, one_mul]

/-- Reading a fixed coordinate function through an update. -/
theorem update_comp_update {σ : Type*} [DecidableEq σ] {A X : Type*} (f : σ → A) (c : σ) (v : A)
    (g : A → X) :
    (fun j => g (Function.update f c v j)) = Function.update (fun j => g (f j)) c (g v) := by
  funext j
  by_cases hj : j = c
  · subst hj; simp
  · simp [Function.update_of_ne hj]

/-- Three independent samples: the first may be moved past the other two. -/
theorem bind_comm₃ {δ : Type*} [Fintype δ] (μ : FDist α) (ν : FDist β) (ρ : FDist γ)
    (κ : α → β → γ → FDist δ) :
    (μ.bind fun a => ν.bind fun b => ρ.bind fun g => κ a b g)
      = ν.bind fun b => ρ.bind fun g => μ.bind fun a => κ a b g := by
  rw [bind_comm μ ν fun a b => ρ.bind fun g => κ a b g]
  exact congrArg _ (funext fun b => bind_comm μ ρ fun a g => κ a b g)

/-- Pushing an independent pair forward does not depend on the order of the two coordinates. -/
theorem map_prod_swap (μ : FDist α) (ν : FDist β) (f : α × β → γ) :
    (μ.prod ν).map f = (ν.prod μ).map fun z => f (z.2, z.1) := by
  rw [prod_map_eq_bind, prod_map_eq_bind]
  rw [show (fun a => ν.map fun b => f (a, b)) = (fun a => ν.bind fun b => FDist.pure (f (a, b))) from
    funext fun a => (FDist.bind_pure_comp _ _).symm]
  rw [show (fun b => μ.map fun a => f (a, b)) = (fun b => μ.bind fun a => FDist.pure (f (a, b))) from
    funext fun b => (FDist.bind_pure_comp _ _).symm]
  exact bind_comm μ ν fun a b => FDist.pure (f (a, b))

/-- A distribution that is constant on a finite set and zero off it *is* the uniform distribution
on that set.  This is how the advice law of Definition 6.13 is identified below: the product law
of the coordinate uniforms is visibly constant on `adviceFinset`, and there is then no need to
compute `adviceFinset.card`. -/
theorem eq_uniformOnFinset_of_const {X : Type*} [Fintype X] [DecidableEq X] (μ : FDist X)
    (s : Finset X) (hs : s.Nonempty) (v : NNReal) (h : ∀ x, μ.p x = if x ∈ s then v else 0) :
    μ = uniformOnFinset s hs := by
  have hsum : (s.card : NNReal) * v = 1 := by
    have hm := μ.mass_one
    rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul] at hm
    exact hm
  have hcard : (s.card : NNReal) ≠ 0 := by
    have : 0 < s.card := Finset.card_pos.2 hs
    exact_mod_cast Nat.pos_iff_ne_zero.1 this
  have hv : v = (s.card : NNReal)⁻¹ := by
    have h1 := congrArg (fun z : NNReal => ((s.card : NNReal))⁻¹ * z) hsum
    simp only [← mul_assoc, inv_mul_cancel₀ hcard, one_mul, mul_one] at h1
    exact h1
  refine FDist.ext fun x => ?_
  rw [h x, hv]
  rfl

/-- An empty i.i.d. sample is no sample at all. -/
theorem iid_zero_bind (μ : FDist α) (κ : (Fin 0 → α) → FDist γ) :
    (FDist.iid μ 0).bind κ = κ (fun i => Fin.elim0 i) := by
  classical
  exact FDist.pure_bind _ _

/-- Being supported in the empty set means being zero. -/
theorem supportedIn_empty_iff {κ : Type*} [Fintype κ] [DecidableEq κ] {x : F2Vec κ} :
    SupportedIn (∅ : Finset κ) x ↔ x = 0 := by
  constructor
  · intro h
    funext i
    exact h i (Finset.notMem_empty i)
  · rintro rfl i _
    rfl

end QuestionLawPlumbing

/-! ### One coordinate of a product distribution

The four sampling-order differences of Proposition 6.28 all live at the *critical* coordinate of a
`FDist.pi` over `[t]`.  These are generic facts about one distinguished coordinate of a finite
product distribution, stated over a general index type and a general family. -/

section PiPlumbing

variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {Ω : σ → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
variable {γ : Type*} [Fintype γ]

/-- A finite distribution lives on a nonempty type. -/
theorem nonempty_of_fdist {X : Type*} [Fintype X] (μ : FDist X) : Nonempty X := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hm := μ.mass_one
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hm
  exact zero_ne_one hm

/-- Erasing one coordinate of a product distribution forgets that coordinate's law. -/
theorem pi_map_update_congr (D D' : ∀ i, FDist (Ω i)) (c : σ) (a₀ : Ω c)
    (h : ∀ j, j ≠ c → D j = D' j) :
    (FDist.pi D).map (fun xs => Function.update xs c a₀)
      = (FDist.pi D').map (fun xs => Function.update xs c a₀) := by
  classical
  refine FDist.ext fun y => ?_
  rw [FDist.map_apply, FDist.map_apply]
  by_cases hy : y c = a₀
  · rw [FDist.pi_probNNReal_update_eq D c a₀ y hy, FDist.pi_probNNReal_update_eq D' c a₀ y hy]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = c
    · subst hj; simp
    · rw [h j hj]
  · have hz : ∀ E : ∀ i, FDist (Ω i),
        (FDist.pi E).probNNReal (fun xs => Function.update xs c a₀ = y) = 0 := by
      intro E
      simp only [FDist.probNNReal]
      refine Finset.sum_eq_zero fun xs _ => ?_
      have hne : Function.update xs c a₀ ≠ y := fun hxy => hy (by rw [← hxy]; simp)
      simp [hne]
    rw [hz D, hz D']

/-- A sample whose distinguished coordinate is immediately overwritten does not see that
coordinate's law. -/
theorem pi_bind_update_const_congr (D D' : ∀ i, FDist (Ω i)) (c : σ) (a₀ : Ω c)
    (h : ∀ j, j ≠ c → D j = D' j) (Φ : (∀ i, Ω i) → FDist γ) :
    ((FDist.pi D).bind fun f => Φ (Function.update f c a₀))
      = (FDist.pi D').bind fun f => Φ (Function.update f c a₀) := by
  calc ((FDist.pi D).bind fun f => Φ (Function.update f c a₀))
      = ((FDist.pi D).map fun xs => Function.update xs c a₀).bind Φ :=
        (FDist.bind_map_eq_bind_comp _ _ _).symm
    _ = ((FDist.pi D').map fun xs => Function.update xs c a₀).bind Φ := by
        rw [pi_map_update_congr D D' c a₀ h]
    _ = (FDist.pi D').bind fun f => Φ (Function.update f c a₀) :=
        FDist.bind_map_eq_bind_comp _ _ _

/-- **The resampling identity.**  Drawing a product sample and then *replanting* its distinguished
coordinate by an independent draw is the same as drawing the product with that coordinate's law
replaced.  With `D = D'` this says that updating one coordinate of an i.i.d. sequence by an
independent copy is law-preserving, which is point (a) of Proposition 6.28's question law; with
`D` and `D'` differing at `c` it also absorbs the degenerate critical-coordinate laws of
point (d). -/
theorem pi_bind_update_eq (D D' : ∀ i, FDist (Ω i)) (c : σ)
    (h : ∀ j, j ≠ c → D j = D' j) (Φ : (∀ i, Ω i) → FDist γ) :
    ((FDist.pi D).bind fun w => (D' c).bind fun v => Φ (Function.update w c v))
      = (FDist.pi D').bind Φ := by
  classical
  obtain ⟨a₀⟩ := nonempty_of_fdist (D c)
  have key : ∀ E : ∀ i, FDist (Ω i),
      ((FDist.pi E).map (fun xs => Function.update xs c a₀)).bind
          (fun w => (E c).bind fun v => Φ (Function.update w c v))
        = (FDist.pi E).bind Φ := by
    intro E
    rw [← prod_bind_eq_bind_bind ((FDist.pi E).map (fun xs => Function.update xs c a₀)) (E c)
      (fun z => Φ (Function.update z.1 c z.2)), ← FDist.pi_map_update_prod E c a₀,
      FDist.bind_map_eq_bind_comp]
    refine congrArg _ (funext fun xs => ?_)
    rw [Function.update_idem, Function.update_eq_self]
  calc ((FDist.pi D).bind fun w => (D' c).bind fun v => Φ (Function.update w c v))
      = ((FDist.pi D).map (fun xs => Function.update xs c a₀)).bind
          (fun w => (D' c).bind fun v => Φ (Function.update w c v)) := by
        rw [FDist.bind_map_eq_bind_comp]
        refine congrArg _ (funext fun xs => congrArg _ (funext fun v => ?_))
        rw [Function.update_idem]
    _ = ((FDist.pi D').map (fun xs => Function.update xs c a₀)).bind
          (fun w => (D' c).bind fun v => Φ (Function.update w c v)) := by
        rw [pi_map_update_congr D D' c a₀ h]
    _ = (FDist.pi D').bind Φ := key D'

/-- A product distribution all of whose coordinates but one are point masses. -/
theorem pi_eq_map_single (D : ∀ i, FDist (Ω i)) (c : σ) (z : ∀ i, Ω i)
    (h : ∀ j, j ≠ c → D j = FDist.pure (z j)) :
    FDist.pi D = (D c).map fun a => Function.update z c a := by
  classical
  refine FDist.ext fun y => ?_
  rw [FDist.pi_apply, FDist.map_apply]
  by_cases hy : ∀ j, j ≠ c → y j = z j
  · have hev : (D c).probNNReal (fun a => Function.update z c a = y)
        = (D c).probNNReal (fun a => a = y c) := by
      refine FDist.probNNReal_congr _ fun a => ⟨fun hupd => ?_, fun ha => ?_⟩
      · rw [← hupd]; simp
      · subst ha
        funext j
        by_cases hj : j = c
        · subst hj; simp
        · rw [Function.update_of_ne hj, hy j hj]
    rw [hev, FDist.probNNReal_eq_self,
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ c)
        (f := fun j => (D j).p (y j))]
    have hone : (∏ j ∈ Finset.univ \ {c}, (D j).p (y j)) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hjc : j ≠ c := by simpa using (Finset.mem_sdiff.1 hj).2
      rw [h j hjc, hy j hjc]
      simp
    rw [hone, mul_one]
  · push_neg at hy
    obtain ⟨j, hjc, hjz⟩ := hy
    have hzero : (D j).p (y j) = 0 := by
      rw [h j hjc]
      exact FDist.pure_apply_ne (fun hh => hjz hh)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hzero]
    refine (Finset.sum_eq_zero fun a _ => ?_).symm
    have hne : Function.update z c a ≠ y := by
      intro hupd
      exact hjz (by rw [← hupd, Function.update_of_ne hjc])
    simp [hne]

/-- Merging two layers of a product sample: drawing a product and then, coordinatewise, a second
sample from a kernel depending only on that coordinate, is one product sample of the joint
per-coordinate law. -/
theorem pi_bind_pi_pair {A B : σ → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
    (κ : ∀ i, FDist (A i)) (ν : ∀ i, A i → FDist (B i)) (Φ : (∀ i, A i × B i) → FDist γ) :
    ((FDist.pi κ).bind fun f => (FDist.pi fun i => ν i (f i)).bind fun g => Φ fun i => (f i, g i))
      = (FDist.pi fun i => (κ i).bind fun a => (ν i a).map fun b => (a, b)).bind Φ := by
  classical
  rw [← FDist.pi_bind_pi κ (fun i a => (ν i a).map fun b => (a, b)), FDist.bind_bind]
  refine congrArg _ (funext fun f => ?_)
  rw [← FDist.pi_map_pi (fun i => ν i (f i)) (fun i b => (f i, b)), FDist.bind_map_eq_bind_comp]

end PiPlumbing

section DegenerateSamples

/-- The uniform law on `𝔽₂^∅` is the point mass at zero. -/
theorem uniformCoord_empty : uniformCoord (∅ : Finset ι) = FDist.pure (0 : F2Vec ι) := by
  classical
  refine FDist.ext fun x => ?_
  rw [uniformCoord_apply]
  by_cases hx : x = 0
  · subst hx
    rw [if_pos (supportedIn_empty_iff.2 rfl), FDist.pure_apply_self]
    simp
  · rw [if_neg fun h => hx (supportedIn_empty_iff.1 h), FDist.pure_apply_ne hx]

/-- An i.i.d. sequence of point masses is a point mass. -/
theorem iid_pure {X : Type*} [Fintype X] [DecidableEq X] (a : X) (n : ℕ) :
    FDist.iid (FDist.pure a) n = FDist.pure (fun _ : Fin n => a) := by
  classical
  refine FDist.ext fun xs => ?_
  rw [FDist.iid_apply_pointwise]
  by_cases h : xs = fun _ => a
  · subst h
    rw [FDist.pure_apply_self]
    exact Finset.prod_eq_one fun i _ => FDist.pure_apply_self a
  · rw [FDist.pure_apply_ne h]
    obtain ⟨i, hi⟩ : ∃ i, xs i ≠ a := by
      by_contra hc
      push_neg at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (FDist.pure_apply_ne hi)

end DegenerateSamples

/-! ### The advice translation on a planted advice sequence

`Game2b`'s advice sequence is always of the shape `update (fun j => Sum.inr (B j)) c (Sum.inl a)`
(Definition 5.20 plants the critical block), and on such a sequence both halves of the translation
are computed outright — no support hypothesis is needed, because the `Sum.inl` block sits at `c`
by construction. -/

section AdviceTranslation

variable {k t q₀ q₁ : ℕ}

/-- The critical index read off a planted advice sequence is the planting index. -/
theorem critOfAdvice2b_update [NeZero t] (c : Fin t)
    (B : Fin t → Fin q₀ → F2Vec (VertexIndex V k × VertexIndex V k))
    (a : Fin q₁ → F2Vec (VertexIndex V k)) :
    critOfAdvice2b (Function.update (fun j => (Sum.inr (B j) : Advice2b V k q₀ q₁)) c
      (Sum.inl a)) = c := by
  classical
  set A : Fin t → Advice2b V k q₀ q₁ :=
    Function.update (fun j => (Sum.inr (B j) : Advice2b V k q₀ q₁)) c (Sum.inl a) with hA
  have hiff : ∀ j, (A j).isLeft = true ↔ j = c := by
    intro j
    by_cases hj : j = c
    · subst hj; simp [hA]
    · simp [hA, hj]
  have hex : ∃ j, (A j).isLeft = true := ⟨c, (hiff c).2 rfl⟩
  simp only [critOfAdvice2b, dif_pos hex]
  exact (hiff _).1 hex.choose_spec

/-- `mixedOfAdvice2b` of a sequence of tensor blocks with a vector block planted at `c`: the
tensor half is the tensor blocks with `0` at `c`, and the vector half is the planted block at `c`
and `0` elsewhere. -/
theorem mixedOfAdvice2b_update (c : Fin t)
    (B : Fin t → Fin q₀ → F2Vec (VertexIndex V k × VertexIndex V k))
    (a : Fin q₁ → F2Vec (VertexIndex V k)) :
    mixedOfAdvice2b (Function.update (fun j => (Sum.inr (B j) : Advice2b V k q₀ q₁)) c
        (Sum.inl a))
      = ⟨Function.update B c 0, Function.update (fun _ : Fin t => (0 : Fin q₁ → F2Vec _)) c a⟩ := by
  classical
  refine MixedAdvice.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    by_cases hj : j = c
  · subst hj; simp [mixedOfAdvice2b]
  · simp [mixedOfAdvice2b, Function.update_of_ne hj]
  · subst hj; simp [mixedOfAdvice2b]
  · simp [mixedOfAdvice2b, Function.update_of_ne hj]

end AdviceTranslation


/-! ### The advice law of Definition 6.13 is a product law

Point (d) of the list of sampling-order differences after the `CommonForm` section:
`uniformAdvice {c} ℰ'` is uniform on a `Finset` of structures, but `IsAdvice {c} ℰ'` constrains
the two halves of a `MixedAdvice` independently and coordinatewise, with the *unused* half
constrained to zero, which is the same as being supported in `∅`.  So `adviceFinset {c} ℰ'` is a
product set and the uniform law on it is the product of the coordinate uniforms `uniformCoord`. -/

section AdviceLaw

variable {t ℓ q : ℕ}

/-- The tensor half's coordinate support pattern: nothing at the critical index,
`𝔽₂^{E'_j}⊗𝔽₂^{E'_j}` elsewhere. -/
def adviceTensorSupp (c : Fin t) (Es : Fin t → Finset ι) (j : Fin t) : Finset (ι × ι) :=
  if j = c then ∅ else Es j ×ˢ Es j

/-- The vector half's coordinate support pattern: `𝔽₂^{E'_c}` at the critical index, nothing
elsewhere. -/
def adviceVecSupp (c : Fin t) (Es : Fin t → Finset ι) (j : Fin t) : Finset ι :=
  if j = c then Es c else ∅

/-- Definition 6.13's membership predicate at `J = {c}`, written coordinatewise. -/
theorem isAdvice_critOne_iff (c : Fin t) (Es : Fin t → Finset ι) (A : MixedAdvice ι t ℓ q) :
    IsAdvice (critOne c) Es A ↔
      (∀ j b, SupportedIn (adviceTensorSupp c Es j) (A.tensor j b)) ∧
        ∀ j m, SupportedIn (adviceVecSupp c Es j) (A.vec j m) := by
  classical
  unfold IsAdvice adviceTensorSupp adviceVecSupp critOne
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j b => ?_, fun j m => ?_⟩
    · by_cases hj : j = c
      · subst hj
        rw [if_pos rfl]
        exact supportedIn_empty_iff.2 ((h2 j (Finset.mem_singleton_self j)).2 b)
      · rw [if_neg hj]
        exact supportedIn_iff.2 ((h1 j (by simpa using hj)).1 b)
    · by_cases hj : j = c
      · subst hj
        rw [if_pos rfl]
        exact supportedIn_iff.2 ((h2 j (Finset.mem_singleton_self j)).1 m)
      · rw [if_neg hj]
        exact supportedIn_empty_iff.2 ((h1 j (by simpa using hj)).2 m)
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj => ⟨fun b => ?_, fun m => ?_⟩, fun j hj => ⟨fun m => ?_, fun b => ?_⟩⟩
    · have hjc : j ≠ c := by simpa using hj
      have := h1 j b
      rw [if_neg hjc] at this
      exact supportedIn_iff.1 this
    · have hjc : j ≠ c := by simpa using hj
      have := h2 j m
      rw [if_neg hjc] at this
      exact supportedIn_empty_iff.1 this
    · have hjc : j = c := Finset.mem_singleton.1 hj
      subst hjc
      have := h2 j m
      rw [if_pos rfl] at this
      exact supportedIn_iff.1 this
    · have hjc : j = c := Finset.mem_singleton.1 hj
      subst hjc
      have := h1 j b
      rw [if_pos rfl] at this
      exact supportedIn_empty_iff.1 this

/-- The coordinatewise product law of advice sequences: the tensor half is an independent
`𝔽₂^{E'_j}⊗𝔽₂^{E'_j}`-uniform at each non-critical index (and zero at the critical one), the vector
half an independent `𝔽₂^{E'_c}`-uniform at the critical index (and zero elsewhere). -/
def piAdvice (c : Fin t) (Es : Fin t → Finset ι) : FDist (MixedAdvice ι t ℓ q) :=
  ((FDist.pi fun j : Fin t => FDist.iid (uniformCoord (adviceTensorSupp c Es j)) ℓ).prod
      (FDist.pi fun j : Fin t => FDist.iid (uniformCoord (adviceVecSupp c Es j)) q)).map
    fun z => (⟨z.1, z.2⟩ : MixedAdvice ι t ℓ q)

/-- The point mass of `piAdvice`: constant on `𝒜_{c}(ℰ',ℓ,s)` and zero off it. -/
theorem piAdvice_apply (c : Fin t) (Es : Fin t → Finset ι) (A : MixedAdvice ι t ℓ q) :
    (piAdvice (q := q) c Es).p A
      = if A ∈ adviceFinset (critOne c) Es then
          (∏ j : Fin t, (((2 : NNReal) ^ (adviceTensorSupp c Es j).card)⁻¹) ^ ℓ) *
            ∏ j : Fin t, (((2 : NNReal) ^ (adviceVecSupp c Es j).card)⁻¹) ^ q
        else 0 := by
  classical
  have hsplit : (piAdvice (q := q) c Es).p A
      = (∏ j : Fin t, ∏ b : Fin ℓ, (uniformCoord (adviceTensorSupp c Es j)).p (A.tensor j b)) *
        ∏ j : Fin t, ∏ m : Fin q, (uniformCoord (adviceVecSupp c Es j)).p (A.vec j m) := by
    rw [piAdvice, FDist.map_apply,
      FDist.probNNReal_congr _ (F := fun z => z.1 = A.tensor ∧ z.2 = A.vec) (fun z => by
        constructor
        · intro h
          exact ⟨congrArg MixedAdvice.tensor h, congrArg MixedAdvice.vec h⟩
        · rintro ⟨h1, h2⟩
          cases A
          simp_all),
      FDist.probNNReal_prod_event _ _ (fun x => x = A.tensor) (fun x => x = A.vec),
      FDist.probNNReal_eq_self, FDist.probNNReal_eq_self, FDist.pi_apply, FDist.pi_apply]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => ?_)
      (Finset.prod_congr rfl fun j _ => ?_) <;> exact FDist.iid_apply_pointwise _ _
  rw [hsplit]
  by_cases hA : A ∈ adviceFinset (critOne c) Es
  · obtain ⟨h1, h2⟩ := (isAdvice_critOne_iff c Es A).1 (mem_adviceFinset.1 hA)
    rw [if_pos hA]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => ?_)
      (Finset.prod_congr rfl fun j _ => ?_)
    · rw [Finset.prod_congr rfl fun b _ => by
        rw [uniformCoord_apply, if_pos (h1 j b)], Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    · rw [Finset.prod_congr rfl fun m _ => by
        rw [uniformCoord_apply, if_pos (h2 j m)], Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
  · rw [if_neg hA]
    have hnot : ¬((∀ j b, SupportedIn (adviceTensorSupp c Es j) (A.tensor j b)) ∧
        ∀ j m, SupportedIn (adviceVecSupp c Es j) (A.vec j m)) :=
      fun h => hA (mem_adviceFinset.2 ((isAdvice_critOne_iff c Es A).2 h))
    rw [not_and_or] at hnot
    rcases hnot with h | h
    · push_neg at h
      obtain ⟨j, b, hjb⟩ := h
      have hz : (∏ b' : Fin ℓ, (uniformCoord (adviceTensorSupp c Es j)).p (A.tensor j b')) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ b) (by rw [uniformCoord_apply, if_neg hjb])
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, zero_mul]
    · push_neg at h
      obtain ⟨j, m, hjm⟩ := h
      have hz : (∏ m' : Fin q, (uniformCoord (adviceVecSupp c Es j)).p (A.vec j m')) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ m) (by rw [uniformCoord_apply, if_neg hjm])
      have hz2 : (∏ j' : Fin t, ∏ m' : Fin q,
          (uniformCoord (adviceVecSupp c Es j')).p (A.vec j' m')) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) hz
      rw [hz2, mul_zero]

/-- **Point (d) of Proposition 6.28's question law**: the uniform law on Definition 6.13's advice
collection `𝒜_{c}(ℰ',ℓ,s)` is the coordinatewise product law `piAdvice`. -/
theorem uniformAdvice_critOne_eq_piAdvice (c : Fin t) (Es : Fin t → Finset ι) :
    uniformAdvice (ι := ι) (t := t) (ℓ := ℓ) (q := q) (critOne c) Es = piAdvice c Es :=
  (eq_uniformOnFinset_of_const _ _ (adviceFinset_nonempty _ _) _
    (piAdvice_apply c Es)).symm

/-- **Definition 6.13's advice law, as used in Proposition 6.28.**  Sampling
`𝒜 ∈ 𝒜_{c}(ℰ',ℓ,s)` and feeding it to a kernel is the same as sampling, independently, a full
`ℓ`-tuple of tensors at *every* index (the critical one is overwritten by zero, so its law is
irrelevant and may be taken over any `S` agreeing with `ℰ'` off `c`) and a `q`-tuple of vectors of
`𝔽₂^{E'_c}` planted at the critical index. -/
theorem uniformAdvice_critOne_bind (c : Fin t) (Es S : Fin t → Finset ι)
    (hS : ∀ j, j ≠ c → S j = Es j) {X : Type*} [Fintype X] (G : MixedAdvice ι t ℓ q → FDist X) :
    (uniformAdvice (critOne c) Es).bind G
      = (FDist.pi fun j : Fin t => FDist.iid (uniformCoord (S j ×ˢ S j)) ℓ).bind fun tn =>
          (FDist.iid (uniformCoord (Es c)) q).bind fun a =>
            G ⟨Function.update tn c 0,
              Function.update (fun _ : Fin t => (0 : Fin q → F2Vec ι)) c a⟩ := by
  classical
  have hzeroVec : ∀ j, j ≠ c →
      FDist.iid (uniformCoord (adviceVecSupp c Es j)) q = FDist.pure (0 : Fin q → F2Vec ι) := by
    intro j hj
    rw [adviceVecSupp, if_neg hj, uniformCoord_empty, iid_pure]
    rfl
  have hVc : adviceVecSupp c Es c = Es c := by rw [adviceVecSupp, if_pos rfl]
  have hTc : adviceTensorSupp c Es c = (∅ : Finset (ι × ι)) := by
    rw [adviceTensorSupp, if_pos rfl]
  have hTj : ∀ j, j ≠ c → adviceTensorSupp c Es j = S j ×ˢ S j := by
    intro j hj
    rw [adviceTensorSupp, if_neg hj, hS j hj]
  set Ψ : (Fin t → Fin ℓ → F2Vec (ι × ι)) → FDist X := fun tn =>
    (FDist.iid (uniformCoord (Es c)) q).bind fun a =>
      G ⟨tn, Function.update (fun _ : Fin t => (0 : Fin q → F2Vec ι)) c a⟩ with hΨ
  -- Step 1: expand the advice law and collapse the vector half to its critical coordinate.
  have hexp : (uniformAdvice (critOne c) Es).bind G
      = (FDist.pi fun j : Fin t => FDist.iid (uniformCoord (adviceTensorSupp c Es j)) ℓ).bind Ψ := by
    rw [uniformAdvice_critOne_eq_piAdvice, piAdvice, FDist.bind_map_eq_bind_comp,
      prod_bind_eq_bind_bind]
    refine congrArg _ (funext fun tn => ?_)
    rw [pi_eq_map_single (fun j : Fin t => FDist.iid (uniformCoord (adviceVecSupp c Es j)) q) c
        (fun _ : Fin t => (0 : Fin q → F2Vec ι)) hzeroVec,
      FDist.bind_map_eq_bind_comp, hΨ, hVc]
  -- Step 2: the critical tensor coordinate is overwritten, so its law does not matter.
  have hupd : (FDist.pi fun j : Fin t => FDist.iid (uniformCoord (adviceTensorSupp c Es j)) ℓ).bind Ψ
      = (FDist.pi fun j : Fin t => FDist.iid (uniformCoord (adviceTensorSupp c Es j)) ℓ).bind
          fun tn => Ψ (Function.update tn c 0) := by
    refine (Eq.trans ?_ (pi_bind_update_eq
      (fun j : Fin t => FDist.iid (uniformCoord (adviceTensorSupp c Es j)) ℓ)
      (fun j : Fin t => FDist.iid (uniformCoord (adviceTensorSupp c Es j)) ℓ) c
      (fun _ _ => rfl) Ψ)).symm
    refine congrArg _ (funext fun tn => ?_)
    rw [hTc, uniformCoord_empty, iid_pure, FDist.pure_bind]
    rfl
  rw [hexp, hupd,
    pi_bind_update_const_congr
      (fun j : Fin t => FDist.iid (uniformCoord (adviceTensorSupp c Es j)) ℓ)
      (fun j : Fin t => FDist.iid (uniformCoord (S j ×ˢ S j)) ℓ) c 0
      (fun j hj => by rw [hTj j hj]) Ψ]

end AdviceLaw

/-! ### The inner advice of `𝒥_mid` is conditionally uniform given `E'`

Point (b) of the list of sampling-order differences after the `CommonForm` section.
`𝒥_mid(E,q₁,0,β,ℓ)` samples `E'`, then `q₁` uniform vectors of `𝔽₂^{E'}` (the inner advice
`A_in`), then `ℓ` further uniform vectors of `𝔽₂^{E'}` whose span is `U`.  The last two groups
are independent given `E'`, so `A_in` may equally be drawn *after* `U`, which is the sampling
order of `Game2c` (where `U` comes from `𝒥_in` and the advice from `uniformAdvice`). -/

theorem midJoint_zero_bind_iid (E : Tripled ι) (q₁ ℓ : ℕ) (β : NNReal) (hβ : β ≤ 1) :
    midJoint E q₁ 0 β hβ ℓ
      = (midJoint E 0 0 β hβ ℓ).bind fun z =>
          (FDist.iid (uniformCoord z.1) q₁).map fun a => (z.1, a, z.2.2.1, z.2.2.2) := by
  classical
  simp only [midJoint, outerJoint, FDist.bind_bind,
    prod_bind_eq_bind_bind, iid_zero_bind, ← FDist.bind_pure_comp, FDist.pure_bind]
  refine congrArg _ (funext fun S => ?_)
  exact bind_comm _ _ _

/-! ### The common form of the two question laws

Both Definition 5.20 and Definition 6.27 sample, for each block `j ∈ [t]`, a uniform tripled set
`E_j`, a `q₀`-tuple of tensors of `𝔽₂^{E_j}⊗𝔽₂^{E_j}` and a `𝒥_mid(E_j,0,0,β,ℓ₂)` sample (whose
thinned set is a ghost off the critical index and is `E'_c` on it); then, from the critical block
alone, the `q₁` critical advice vectors and the extra vector `x` that enlarges `U_c`.  The two
differ only in that Definition 5.20 *replants* the critical block by an independent copy. -/

section CommonForm

variable {H : Hypergraph3 V} {k ℓ₂ q₀ q₁ t : ℕ} {β : NNReal}

/-- One block of the common sampling of Definitions 5.20 and 6.27. -/
abbrev BlockSample (H : Hypergraph3 V) (k q₀ : ℕ) : Type _ :=
  EdgeChoice H k ×
    (MidTuple (VertexIndex V k) × (Fin q₀ → F2Vec (VertexIndex V k × VertexIndex V k)))

/-- The law of one block: a uniform tripled set `E_j`, then a `𝒥_mid(E_j,0,0,β,ℓ₂)` sample and
`q₀` independent uniform tensors of `𝔽₂^{E_j}⊗𝔽₂^{E_j}`. -/
def blockLaw (H : Hypergraph3 V) (k ℓ₂ q₀ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [Nonempty (EdgeChoice H k)] : FDist (BlockSample H k q₀) :=
  (FDist.uniform (EdgeChoice H k)).bind fun e =>
    ((midJoint (tripledOf e) 0 0 β hβ ℓ₂).bind fun u =>
        (FDist.iid (uniformCoord ((tripledOf e).carrier ×ˢ (tripledOf e).carrier)) q₀).map
          fun tn => (u, tn)).map fun p => (e, p)

/-- The common question pair of Definitions 5.20 and 6.27, as a function of the critical index, the
block samples, the critical advice vectors and the extra critical vector. -/
def questionOut (c : Fin t) (w : Fin t → BlockSample H k q₀)
    (a : Fin q₁ → F2Vec (VertexIndex V k)) (x : F2Vec (VertexIndex V k)) :
    BobQ2c V k t q₀ q₁ × AliceQ2c H k t q₀ q₁ :=
  ((Function.update (fun j => (tripledOf (w j).1).carrier) c ((w c).2.1.1),
      (c, ⟨Function.update (fun j => (w j).2.2) c 0,
        Function.update (fun _ : Fin t => (0 : Fin q₁ → F2Vec (VertexIndex V k))) c a⟩),
      Function.update (fun j => (w j).2.1.2.2.2) c
        ((w c).2.1.2.2.2 ⊔ Submodule.span (ZMod 2) {x})),
    ((fun j => (w j).1),
      (c, ⟨Function.update (fun j => (w j).2.2) c 0,
        Function.update (fun _ : Fin t => (0 : Fin q₁ → F2Vec (VertexIndex V k))) c a⟩),
      fun j => (w j).2.1.2.2.2))

/-- The critical-block continuation shared by the two laws: the `q₁` critical advice vectors and
the extra vector `x`, both uniform on `𝔽₂^{E'_c}`. -/
def questionKer (c : Fin t) (w : Fin t → BlockSample H k q₀) :
    FDist (BobQ2c V k t q₀ q₁ × AliceQ2c H k t q₀ q₁) :=
  (FDist.iid (uniformCoord ((w c).2.1.1)) q₁).bind fun a =>
    (uniformCoord ((w c).2.1.1)).map fun x => questionOut c w a x

/-- `uniformAdvice_critOne_bind` in the exact shape in which Definition 6.27 produces it: the
thinned sequence `ℰ'` of `𝒥_in` is `ℰ` updated at the critical index. -/
theorem map_uniformAdvice_update (Es : Fin t → EdgeChoice H k) (c : Fin t)
    (mm : Fin t → MidTuple (VertexIndex V k)) {X : Type*} [Fintype X]
    (G : MixedAdvice (VertexIndex V k) t q₀ q₁ → FDist X) :
    (uniformAdvice (critOne c)
        (Function.update (fun j => (tripledOf (Es j)).carrier) c ((mm c).1))).bind G
      = (FDist.pi fun j : Fin t =>
            FDist.iid
              (uniformCoord ((tripledOf (Es j)).carrier ×ˢ (tripledOf (Es j)).carrier)) q₀).bind
          fun tn => (FDist.iid (uniformCoord ((mm c).1)) q₁).bind fun a =>
            G ⟨Function.update tn c 0,
              Function.update (fun _ : Fin t => (0 : Fin q₁ → F2Vec (VertexIndex V k))) c a⟩ := by
  rw [uniformAdvice_critOne_bind c _ (fun j => (tripledOf (Es j)).carrier)
      (fun j hj => (Function.update_of_ne hj ((mm c).1)
        (fun j => (tripledOf (Es j)).carrier)).symm) G, Function.update_self]

/-- The block law of `blockLaw` without its tripled set, as it occurs inside the product. -/
def blockInner (e : EdgeChoice H k) (ℓ₂ q₀ : ℕ) (β : NNReal) (hβ : β ≤ 1) :
    FDist (MidTuple (VertexIndex V k) ×
      (Fin q₀ → F2Vec (VertexIndex V k × VertexIndex V k))) :=
  (midJoint (tripledOf e) 0 0 β hβ ℓ₂).bind fun u =>
    (FDist.iid (uniformCoord ((tripledOf e).carrier ×ˢ (tripledOf e).carrier)) q₀).map
      fun tn => (u, tn)

theorem blockLaw_eq_bind_blockInner (H : Hypergraph3 V) (k ℓ₂ q₀ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [Nonempty (EdgeChoice H k)] :
    blockLaw H k ℓ₂ q₀ β hβ =
      (FDist.uniform (EdgeChoice H k)).bind fun e =>
        (blockInner (k := k) e ℓ₂ q₀ β hβ).map fun p => (e, p) := rfl

/-- Step 3 of Definition 5.20 is the common block law with the ghost thinning discarded and the
two components exchanged. -/
theorem noncritBlock_eq_map_blockInner (e : EdgeChoice H k) (ℓ₂ q₀ : ℕ) (β : NNReal)
    (hβ : β ≤ 1) :
    noncritBlock (V := V) (k := k) q₀ ℓ₂ β hβ e
      = (blockInner (k := k) e ℓ₂ q₀ β hβ).map fun p => (p.2, p.1.2.2.2) := by
  classical
  rw [noncritBlock, blockInner, FDist.prod, FDist.map_bind]
  simp only [← FDist.bind_pure_comp, FDist.bind_bind, FDist.pure_bind]
  exact bind_comm _ _ _

/-- The common question pair with the critical block supplied separately: this is `questionOut` at
a replanted block sequence, written out (`questionKer_update`).  It is the shape in which
Definition 5.20 produces its questions. -/
def questionBody (c : Fin t) (w : Fin t → BlockSample H k q₀) (E : EdgeChoice H k)
    (u : MidTuple (VertexIndex V k)) (a : Fin q₁ → F2Vec (VertexIndex V k))
    (x : F2Vec (VertexIndex V k)) : BobQ2c V k t q₀ q₁ × AliceQ2c H k t q₀ q₁ :=
  ((Function.update (fun j => (tripledOf (w j).1).carrier) c u.1,
      (c, ⟨Function.update (fun j => (w j).2.2) c 0,
        Function.update (fun _ : Fin t => (0 : Fin q₁ → F2Vec (VertexIndex V k))) c a⟩),
      Function.update (fun j => (w j).2.1.2.2.2) c
        (u.2.2.2 ⊔ Submodule.span (ZMod 2) {x})),
    (Function.update (fun j => (w j).1) c E,
      (c, ⟨Function.update (fun j => (w j).2.2) c 0,
        Function.update (fun _ : Fin t => (0 : Fin q₁ → F2Vec (VertexIndex V k))) c a⟩),
      Function.update (fun j => (w j).2.1.2.2.2) c u.2.2.2))

/-- `questionKer` at a replanted block sequence, written out.  Note that the replanted block's
*tensor advice* does not occur on the right: it is overwritten by zero. -/
theorem questionKer_update (c : Fin t) (w : Fin t → BlockSample H k q₀)
    (v : BlockSample H k q₀) :
    questionKer (q₁ := q₁) c (Function.update w c v)
      = (FDist.iid (uniformCoord (v.2.1.1)) q₁).bind fun a =>
          (uniformCoord (v.2.1.1)).map fun x => questionBody c w v.1 v.2.1 a x := by
  classical
  simp only [questionKer, questionOut, questionBody, Function.update_self,
    update_comp_update w c v (fun z => (tripledOf z.1).carrier),
    update_comp_update w c v (fun z => z.2.2),
    update_comp_update w c v (fun z => z.2.1.2.2.2),
    update_comp_update w c v (fun z => z.1),
    Function.update_idem]

/-- The critical-block continuation of Definition 5.20: the critical tripled set is a fresh
independent uniform sample. -/
def questionCrit (H : Hypergraph3 V) (k ℓ₂ q₀ q₁ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [Nonempty (EdgeChoice H k)] (c : Fin t) (w : Fin t → BlockSample H k q₀) :
    FDist (BobQ2c V k t q₀ q₁ × AliceQ2c H k t q₀ q₁) :=
  (FDist.uniform (EdgeChoice H k)).bind fun E =>
    (midJoint (tripledOf E) 0 0 β hβ ℓ₂).bind fun u =>
      (FDist.iid (uniformCoord u.1) q₁).bind fun a =>
        (uniformCoord u.1).map fun x => questionBody c w E u a x

/-- Replanting the critical block and running the common continuation is Definition 5.20's own
critical step: the replanted block's tensor advice is discarded, so its law drops out. -/
theorem blockLaw_bind_questionKer_update (H : Hypergraph3 V) (k ℓ₂ q₀ q₁ : ℕ) (β : NNReal)
    (hβ : β ≤ 1) [Nonempty (EdgeChoice H k)] (c : Fin t) (w : Fin t → BlockSample H k q₀) :
    ((blockLaw H k ℓ₂ q₀ β hβ).bind fun v =>
        questionKer (q₁ := q₁) c (Function.update w c v))
      = questionCrit H k ℓ₂ q₀ q₁ β hβ c w := by
  classical
  rw [blockLaw, FDist.bind_bind, questionCrit]
  refine congrArg _ (funext fun e => ?_)
  rw [FDist.bind_map_eq_bind_comp, FDist.bind_bind]
  refine congrArg _ (funext fun u => ?_)
  rw [FDist.bind_map_eq_bind_comp]
  have h1 : ∀ tn : Fin q₀ → F2Vec (VertexIndex V k × VertexIndex V k),
      questionKer (q₁ := q₁) c (Function.update w c (e, (u, tn)))
        = (FDist.iid (uniformCoord u.1) q₁).bind fun a =>
            (uniformCoord u.1).map fun x => questionBody c w e u a x :=
    fun tn => questionKer_update c w (e, (u, tn))
  simp only [h1]
  exact bind_const _ _

-- TODO(4to1-game3-I): `game2cQuestions` in the common form.  See `CommonForm`'s docstring.
/-- **Definition 6.27 in the common form.** -/
theorem game2cQuestions_eq_common (H : Hypergraph3 V) (k ℓ₂ t s₁ q₀ : ℕ) (β : NNReal)
    (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] :
    game2cQuestions H k ℓ₂ t s₁ q₀ β hβ
      = (FDist.uniform (Fin t)).bind fun c =>
          (FDist.pi fun _ : Fin t => blockLaw H k ℓ₂ q₀ β hβ).bind fun w =>
            questionKer (q₁ := advLength q₀ s₁) c w := by
  classical
  have hE' : ∀ (Es : Fin t → EdgeChoice H k) (c : Fin t)
      (mm : Fin t → MidTuple (VertexIndex V k)),
      (fun j => if j = c then (mm j).1 else (tripledOf (Es j)).carrier)
        = Function.update (fun j => (tripledOf (Es j)).carrier) c ((mm c).1) := by
    intro Es c mm
    funext j
    by_cases hj : j = c
    · subst hj; simp
    · simp [hj]
  simp only [game2cQuestions, innerJoint, FDist.bind_bind, prod_bind_eq_bind_bind,
    FDist.bind_map_eq_bind_comp, hE']
  rw [bind_comm (FDist.pi fun _ : Fin t => FDist.uniform (EdgeChoice H k))
    (FDist.uniform (Fin t))]
  refine congrArg _ (funext fun c => ?_)
  conv_lhs =>
    arg 2; ext Es; arg 2; ext mm; arg 2; ext x
    rw [← FDist.bind_pure_comp, map_uniformAdvice_update]
  conv_lhs =>
    arg 2; ext Es; arg 2; ext mm
    rw [bind_comm₃]
  conv_lhs =>
    arg 2; ext Es; arg 2; ext mm; arg 2; ext tn; arg 2; ext a
    rw [FDist.bind_pure_comp]
  have hinner : ∀ Es : Fin t → EdgeChoice H k,
      ((FDist.pi fun j : Fin t => midJoint (tripledOf (Es j)) 0 0 β hβ ℓ₂).bind fun mm =>
          (FDist.pi fun j : Fin t =>
              FDist.iid
                (uniformCoord ((tripledOf (Es j)).carrier ×ˢ (tripledOf (Es j)).carrier)) q₀).bind
            fun tn => questionKer (q₁ := advLength q₀ s₁) c fun j => (Es j, (mm j, tn j)))
        = (FDist.pi fun j : Fin t =>
              (midJoint (tripledOf (Es j)) 0 0 β hβ ℓ₂).bind fun u =>
                (FDist.iid
                    (uniformCoord ((tripledOf (Es j)).carrier ×ˢ (tripledOf (Es j)).carrier))
                    q₀).map fun tn => (u, tn)).bind fun p =>
            questionKer (q₁ := advLength q₀ s₁) c fun j => (Es j, p j) := fun Es =>
    pi_bind_pi_pair (fun j : Fin t => midJoint (tripledOf (Es j)) 0 0 β hβ ℓ₂)
      (fun (j : Fin t) (_ : MidTuple (VertexIndex V k)) =>
        FDist.iid (uniformCoord ((tripledOf (Es j)).carrier ×ˢ (tripledOf (Es j)).carrier)) q₀)
      (fun p => questionKer (q₁ := advLength q₀ s₁) c fun j => (Es j, p j))
  refine Eq.trans (congrArg
    (FDist.bind (FDist.pi fun _ : Fin t => FDist.uniform (EdgeChoice H k))) (funext hinner)) ?_
  exact pi_bind_pi_pair (fun _ : Fin t => FDist.uniform (EdgeChoice H k))
    (fun (_ : Fin t) (e : EdgeChoice H k) =>
      (midJoint (tripledOf e) 0 0 β hβ ℓ₂).bind fun u =>
        (FDist.iid (uniformCoord ((tripledOf e).carrier ×ˢ (tripledOf e).carrier)) q₀).map
          fun tn => (u, tn))
    (questionKer (q₁ := advLength q₀ s₁) c)

-- TODO(4to1-game3-II): `game2bQuestions`, translated, in the common form.
/-- **Definition 5.20, translated, in the common form**: the same sampling with the critical block
replanted by an independent copy. -/
theorem game2bQuestions_map_eq_common (H : Hypergraph3 V) (k ℓ₂ t q₀ q₁ : ℕ) (β : NNReal)
    (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] :
    (game2bQuestions H k ℓ₂ t q₀ q₁ β hβ).map (fun z => (toBobQ2c z.1, toAliceQ2c z.2))
      = (FDist.uniform (Fin t)).bind fun c =>
          (FDist.pi fun _ : Fin t => blockLaw H k ℓ₂ q₀ β hβ).bind fun w =>
            (blockLaw H k ℓ₂ q₀ β hβ).bind fun v =>
              questionKer (q₁ := q₁) c (Function.update w c v) := by
  classical
  simp only [game2bQuestions, FDist.map_bind, FDist.map_map, plantBob, plantAlice,
    toBobQ2c, toAliceQ2c, critOfAdvice2b_update, mixedOfAdvice2b_update]
  conv_lhs =>
    arg 2; ext c; arg 2; ext Es; arg 2; ext m; arg 2; ext E
    rw [midJoint_zero_bind_iid (tripledOf E) q₁ ℓ₂ β hβ, FDist.bind_bind]
    arg 2; ext z
    rw [FDist.bind_map_eq_bind_comp]
  simp only [noncritBlock_eq_map_blockInner, ← FDist.pi_map_pi, FDist.bind_map_eq_bind_comp,
    blockLaw_bind_questionKer_update]
  refine congrArg _ (funext fun c => ?_)
  exact pi_bind_pi_pair (fun _ : Fin t => FDist.uniform (EdgeChoice H k))
    (fun (_ : Fin t) (e : EdgeChoice H k) => blockInner (k := k) e ℓ₂ q₀ β hβ)
    (questionCrit H k ℓ₂ q₀ q₁ β hβ c)

end CommonForm

-- The four sampling-order differences between Definitions 5.20 and 6.27, reconciled
-- by `game2cQuestions_eq_common` and `game2bQuestions_map_eq_common`, which put both laws in one
-- normal form:
-- (a) `game2bQuestions` draws the critical block's own tripled set as a fresh independent
--     `E ∼ uniform (EdgeChoice H k)` and plants it with `Function.update Es c E`, while
--     `game2cQuestions` reads it off the single i.i.d. sequence `Es`.  Handled by the resampling
--     identity `pi_bind_update_eq`.
-- (b) `game2bQuestions` draws the critical block from `midJoint (tripledOf E) q₁ 0 β hβ ℓ₂`,
--     whose output carries `(E', A_c, U_c)` jointly, while `game2cQuestions` draws `(E', U_c)`
--     from `midJoint (tripledOf (Es c)) 0 0 β hβ ℓ₂` inside `innerJoint` and *then* draws `A_c`
--     from `uniformAdvice`.  Handled by `midJoint_zero_bind_iid`: `A_in` and the `ℓ₂` generators of
--     `U` are two independent i.i.d. groups given `E'`, so they may be drawn in either order.
-- (c) the *non-critical* advice: `noncritBlock` draws `q₀` vectors from
--     `uniformCoord (E_j ×ˢ E_j)` for the **unthinned** `E_j`, and `uniformAdvice` draws them
--     uniformly from `coordSubspace (ℰ'_j ×ˢ ℰ'_j)`.  These agree because `innerJoint` reverts
--     `ℰ'_j = (E_j).carrier` off the critical index — the non-critical thinnings are the paper's
--     "ghosts"; see `map_uniformAdvice_update`.
-- (d) `uniformAdvice` is uniform on `adviceFinset {c} ℰ'`, a *`Finset` of a structure*, where
--     `game2bQuestions` uses a product of `FDist.iid`s.  The link is
--     `uniformAdvice_critOne_eq_piAdvice`: `IsAdvice {c} ℰ'` constrains the two halves
--     independently and coordinatewise, so `adviceFinset` is a product set and the uniform law on
--     it is the product of the coordinate uniforms.
/-- **Proposition 6.28, the question-law half**: the `Game2c` question distribution is the
pushforward of the `Game2b` question distribution along the translation `(toBobQ2c, toAliceQ2c)`.

Both laws are put in the common normal form of the `CommonForm` section (a product over the `t`
blocks of (uniform tripled set, `q₀` tensors, `𝒥_mid(·,0,0,β,ℓ₂)` sample), followed by the critical
block's `q₁` advice vectors and the extra vector `x`), and the only difference that survives is that
Definition 5.20 *replants* the critical block by an independent copy, which is law-preserving
(`pi_bind_update_eq`).  The four sampling-order differences are itemised in the comment above.
Nothing about the *answers* enters this statement.

`value_game2b_eq_value_game2c` below proves Proposition 6.28 from it, the answer transport in both
directions being `accept_game2c_of_accept_game2b` / `accept_game2b_of_accept_game2c`. -/
theorem game2cQuestions_eq_map_game2bQuestions (H : Hypergraph3 V) (k ℓ₂ t s₁ q₀ : ℕ) (β : NNReal)
    (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] :
    game2cQuestions H k ℓ₂ t s₁ q₀ β hβ
      = (game2bQuestions H k ℓ₂ t q₀ (advLength q₀ s₁) β hβ).map
          fun z => (toBobQ2c z.1, toAliceQ2c z.2) := by
  classical
  rw [game2cQuestions_eq_common, game2bQuestions_map_eq_common]
  refine congrArg _ (funext fun c => ?_)
  exact (pi_bind_update_eq (fun _ : Fin t => blockLaw H k ℓ₂ q₀ β hβ)
    (fun _ : Fin t => blockLaw H k ℓ₂ q₀ β hβ) c (fun _ _ => rfl)
    (questionKer (q₁ := advLength q₀ s₁) c)).symm


/-! ### Support of the `Game2b` question law

Definition 5.20's question *type* records neither Definition 6.5's constraint `U_j ⊆ 𝔽₂^{E_j}` nor
Definition 4.4's `E'_j ⊆ E_j`; both hold only on the support of `game2bQuestions`.  They are the
analogue, for Definition 5.20's law, of `packetOf_sub_of_le`, and the `Game2c ⟶ Game2b` direction
of Proposition 6.28 needs both: `game2b` tests the rank of Alice's form against the *raw* `U_j`
while `packetOf` forms the meet `U_j ⊓ 𝔽₂^{E_j}`, and it pins Bob's matrix on `E'_j ×ˢ E'_j`. -/

section Support

variable {α γ : Type*} [Fintype α] [Fintype γ]

/-- A point of positive mass under a pushforward has a preimage of positive mass. -/
theorem exists_of_map_p_ne_zero [DecidableEq γ] {μ : FDist α} {f : α → γ} {b : γ}
    (h : (μ.map f).p b ≠ 0) : ∃ a, μ.p a ≠ 0 ∧ f a = b := by
  classical
  rw [FDist.map_apply] at h
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases hfa : f a = b
  · exact ⟨a, by simpa [hfa] using ha, hfa⟩
  · simp [hfa] at ha

/-- A point of positive mass under a mixture has a mixing point of positive mass. -/
theorem exists_of_bind_p_ne_zero {μ : FDist α} {κ : α → FDist γ} {b : γ}
    (h : (μ.bind κ).p b ≠ 0) : ∃ a, μ.p a ≠ 0 ∧ (κ a).p b ≠ 0 := by
  rw [FDist.bind_apply] at h
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨a, (mul_ne_zero_iff.1 ha).1, (mul_ne_zero_iff.1 ha).2⟩

/-- Every coordinate of a point of positive mass under a product law has positive mass. -/
theorem ne_zero_of_pi_p_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ] {δ : κ → Type*}
    [∀ i, Fintype (δ i)] {ν : ∀ i, FDist (δ i)} {m : ∀ i, δ i}
    (h : (FDist.pi ν).p m ≠ 0) (i : κ) : (ν i).p (m i) ≠ 0 := by
  rw [FDist.pi_apply] at h
  exact fun hz => h (Finset.prod_eq_zero (Finset.mem_univ i) hz)

end Support

/-- Definition 4.5 of TR26-179: every `A_mid` vector of `𝒥_out(E,q₁,q₂,β)` lies in `𝔽₂^{E'}`. -/
theorem mem_coordSubspace_of_outerJoint {q₁ q₂ : ℕ} (E : Tripled ι) {β : NNReal} (hβ : β ≤ 1)
    {w : Finset ι × (Fin q₁ → F2Vec ι) × (Fin q₂ → F2Vec ι)}
    (hw : (outerJoint E q₁ q₂ β hβ).p w ≠ 0) (i : Fin q₂) : w.2.2 i ∈ coordSubspace w.1 := by
  classical
  rw [outerJoint] at hw
  obtain ⟨S, -, hS⟩ := exists_of_bind_p_ne_zero hw
  obtain ⟨A, hA, hAeq⟩ := exists_of_map_p_ne_zero hS
  rw [FDist.prod_apply] at hA
  have h2 := (mul_ne_zero_iff.1 hA).2
  rw [FDist.iid_apply_pointwise] at h2
  have hpos := Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ i)
  have hw1 : w.1 = S := by rw [← hAeq]
  have hw2 : w.2.2 = A.2 := by rw [← hAeq]
  rw [hw1, hw2]
  exact mem_coordSubspace_of_uniformCoord_pos hpos

/-- **Definition 5.1 of TR26-179 on its support**: a sample of `𝒥_mid(E,q₁,q₂,β,ℓ)` has
`E' ⊆ E` (Definition 4.4) and `U ⊆ 𝔽₂^{E'} ⊆ 𝔽₂^E` (Remark 5.2).

This is the fact the question type of Definition 5.20 cannot carry; it is the input to
`support_game2bQuestions` below. -/
theorem sub_le_coordSubspace_of_midJoint {q₁ q₂ ℓ : ℕ} (E : Tripled ι) {β : NNReal} (hβ : β ≤ 1)
    {w : Finset ι × (Fin q₁ → F2Vec ι) × (Fin q₂ → F2Vec ι) × Submodule (ZMod 2) (F2Vec ι)}
    (hw : (midJoint E q₁ q₂ β hβ ℓ).p w ≠ 0) :
    w.1 ⊆ E.carrier ∧ w.2.2.2 ≤ coordSubspace E.carrier := by
  classical
  rw [midJoint] at hw
  obtain ⟨T, hT, hT2⟩ := exists_of_bind_p_ne_zero hw
  obtain ⟨A', hA', hA'eq⟩ := exists_of_map_p_ne_zero hT2
  have hT1 : T.1 ⊆ E.carrier := fst_subset_carrier_of_outerJoint E hβ hT
  have hw1 : w.1 = T.1 := by rw [← hA'eq]
  have hwU : w.2.2.2 = spanOf T.2.2 ⊔ spanOf A' := by rw [← hA'eq]
  refine ⟨hw1 ▸ hT1, ?_⟩
  rw [hwU]
  rw [FDist.iid_apply_pointwise] at hA'
  refine sup_le ?_ ?_
  · rw [spanOf, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact coordSubspace_mono hT1 (mem_coordSubspace_of_outerJoint E hβ hT i)
  · rw [spanOf, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact coordSubspace_mono hT1
      (mem_coordSubspace_of_uniformCoord_pos (Finset.prod_ne_zero_iff.1 hA' i (Finset.mem_univ i)))

/-- Step 3 of Definition 5.20 on its support: the non-critical subspace `U_j` lies in
`𝔽₂^{E_j}`. -/
theorem sub_le_coordSubspace_of_noncritBlock {H : Hypergraph3 V} {k q₀ ℓ₂ : ℕ} {β : NNReal}
    {hβ : β ≤ 1} (E : EdgeChoice H k) {n : NoncritBlock V k q₀}
    (hn : (noncritBlock q₀ ℓ₂ β hβ E).p n ≠ 0) :
    n.2 ≤ coordSubspace (tripledOf E).carrier := by
  classical
  rw [noncritBlock, FDist.prod_apply] at hn
  obtain ⟨w, hw, hweq⟩ := exists_of_map_p_ne_zero (mul_ne_zero_iff.1 hn).2
  rw [← hweq]
  exact (sub_le_coordSubspace_of_midJoint (tripledOf E) hβ hw).2

/-- **The support lemma of Proposition 6.28.**  On the support of Definition 5.20's question law,
Bob's set `E'_j` is a subset of Alice's `E_j` and Alice's subspace `U_j` lies in `𝔽₂^{E_j}`.

The second clause is the analogue of `packetOf_sub_of_le` for `game2bQuestions`: it is exactly what
identifies the rank test of Definition 5.20 (against the raw `U_j`) with the rank test of
Definition 6.6 (against `packetOf`'s meet `U_j ⊓ 𝔽₂^{E_j}`), and the first clause is what makes
Definition 5.20's consistency constraint transportable to Definition 6.27's. -/
theorem support_game2bQuestions {H : Hypergraph3 V} {k ℓ₂ t q₀ q₁ : ℕ} {β : NNReal} {hβ : β ≤ 1}
    [NeZero t] [Nonempty (EdgeChoice H k)]
    {z : BobQ2b V k t q₀ q₁ × AliceQ2b H k t q₀ q₁}
    (hz : (game2bQuestions H k ℓ₂ t q₀ q₁ β hβ).p z ≠ 0) (j : Fin t) :
    z.1.1 j ⊆ (tripledOf (z.2.1 j)).carrier ∧
      z.2.2.2 j ≤ coordSubspace (tripledOf (z.2.1 j)).carrier := by
  classical
  rw [game2bQuestions] at hz
  obtain ⟨c, -, hz⟩ := exists_of_bind_p_ne_zero hz
  obtain ⟨Es, -, hz⟩ := exists_of_bind_p_ne_zero hz
  obtain ⟨m, hm, hz⟩ := exists_of_bind_p_ne_zero hz
  obtain ⟨E, -, hz⟩ := exists_of_bind_p_ne_zero hz
  obtain ⟨w, hw, hz⟩ := exists_of_bind_p_ne_zero hz
  obtain ⟨x, -, hxeq⟩ := exists_of_map_p_ne_zero hz
  subst hxeq
  by_cases hj : j = c
  · subst hj
    have hmid := sub_le_coordSubspace_of_midJoint (tripledOf E) hβ hw
    simpa [plantBob, plantAlice] using hmid
  · have hnc := sub_le_coordSubspace_of_noncritBlock (hβ := hβ) (ℓ₂ := ℓ₂) (Es j)
      (ne_zero_of_pi_p_ne_zero hm j)
    simpa [plantBob, plantAlice, Function.update_of_ne hj] using hnc

/-! ### The answer transport of Proposition 6.28

The two acceptance predicates are **not** literally equivalent under `answerEquiv`.  Direction
`Game2b ⟶ Game2c` needs no repair (`accept_game2c_of_accept_game2b`); direction
`Game2c ⟶ Game2b` composes each prover's strategy with `matProj` of that prover's *own* question
(`repairBob`, `repairAlice`), the repair-map pattern of `naeFixVec` (Definition 4.16) and
`matProjTable` (Definition 4.22).  The comment before `value_game2b_eq_value_game2c` lists the
three places where the predicates differ. -/

/-- Two coefficient vectors that agree on `S` induce the same functional on `𝔽₂^S`. -/
theorem funOfCoeff_eq_of_eq_on {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Finset κ}
    {F G : F2Vec κ} (h : ∀ p ∈ S, F p = G p) {z : F2Vec κ} (hz : z ∈ coordSubspace S) :
    funOfCoeff F z = funOfCoeff G z := by
  rw [funOfCoeff_apply, funOfCoeff_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p ∈ S
  · rw [h p hp]
  · rw [mem_coordSubspace_iff.1 hz p hp, mul_zero, mul_zero]

/-- Conversely: two coefficient vectors inducing the same functional on `𝔽₂^S` agree on `S`. -/
theorem eq_on_of_funOfCoeff_eq {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Finset κ}
    {F G : F2Vec κ} (h : ∀ z ∈ coordSubspace S, funOfCoeff F z = funOfCoeff G z)
    {p : κ} (hp : p ∈ S) : F p = G p := by
  have hz := h (stdBasis p) (stdBasis_mem_coordSubspace hp)
  rwa [funOfCoeff_apply_stdBasis, funOfCoeff_apply_stdBasis] at hz

/-- Definition 5.20's consistency clause implies Definition 6.27's: if Bob's matrices are the
restrictions of Alice's to `E'_j ×ˢ E'_j`, the two ambient functionals agree on `𝒱(ℰ')`. -/
theorem funOfCoeff_packetVecOfMats_eq {k t : ℕ} {Es' : Fin t → Finset (VertexIndex V k)}
    {a b : Answer2b V k t} (h : ∀ j, a j = matProj (Es' j) (b j))
    {z : PacketVec V k t} (hz : z ∈ packetSpace Es') :
    funOfCoeff (packetVecOfMats a) z = funOfCoeff (packetVecOfMats b) z := by
  refine funOfCoeff_eq_of_eq_on (S := packetIndex Es') (fun p hp => ?_) hz
  obtain ⟨h1, h2⟩ := mem_packetIndex.1 hp
  show a p.1 p.2.1 p.2.2 = b p.1 p.2.1 p.2.2
  rw [h p.1, matProj]
  simp [h1, h2]

/-- **Proposition 6.28, the answer transport, direction `Game2b ⟶ Game2c`.**  No repair is needed:
the SNR-condition is `snrSatisfying_packetVecOfMats` and the consistency condition is
`funOfCoeff_packetVecOfMats_eq`. -/
theorem accept_game2c_of_accept_game2b (H : Hypergraph3 V) (k ℓ₂ t s₁ q₀ : ℕ) (β : NNReal)
    (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)]
    (x : BobQ2b V k t q₀ (advLength q₀ s₁)) (y : AliceQ2b H k t q₀ (advLength q₀ s₁))
    (a b : Answer2b V k t)
    (h : (game2b H k ℓ₂ t q₀ (advLength q₀ s₁) β hβ).accept x y a b) :
    (game2c H k ℓ₂ t s₁ q₀ β hβ).accept (toBobQ2c x) (toAliceQ2c y)
      (packetVecOfMats a) (packetVecOfMats b) :=
  ⟨snrSatisfying_packetVecOfMats y.1 y.2.2 b (fun j => (h j).1) (fun j => (h j).2.1)
      (fun j => (h j).2.2.1),
    fun _ hz => funOfCoeff_packetVecOfMats_eq (fun j => (h j).2.2.2) hz⟩

/-- The converse of `snrSatisfying_packetVecOfMats`: an SNR-satisfying functional on `𝒩(ℰ,𝒰)`
has blocks that are symmetric *on `𝔽₂^{E_j}`* (Definition 6.1(4) constrains no more than that),
NAE-satisfying for `E_j`, and of rank at most one on `(U_j ⊓ 𝔽₂^{E_j}) ⊗ (U_j ⊓ 𝔽₂^{E_j})`. -/
theorem blocks_of_snrSatisfying {H : Hypergraph3 V} {k t : ℕ} (Es : EdgeSeq H k t)
    (Us : Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k))) (M : Answer2b V k t)
    (h : SNRSatisfying (packetOf Es Us)
      ((funOfCoeff (packetVecOfMats M)).domRestrict (packetOf Es Us).packetN)) (j : Fin t) :
    (∀ u ∈ coordSubspace (tripledOf (Es j)).carrier,
        ∀ v ∈ coordSubspace (tripledOf (Es j)).carrier,
        bilinOfMat (M j) u v + bilinOfMat (M j) v u = 0) ∧
      NAESatisfyingBilin (tripledOf (Es j)) (bilinOfMat (M j)) ∧
      bilinRankOn ((packetOf Es Us).sub j) (bilinOfMat (M j)) ≤ 1 := by
  refine ⟨fun u hu v hv => ?_, fun i => ?_, ?_⟩
  · have hz : funOfCoeff (packetVecOfMats M) (block j (symTensor u v)) = 0 :=
      (h.symNAE j).symZero u v hu hv
    rw [funOfCoeff_packetVecOfMats_block, tensorFun_symTensor] at hz
    exact hz
  · have hz : funOfCoeff (packetVecOfMats M) (block j (naeTensor (tripledOf (Es j)) i)) = 1 :=
      (h.symNAE j).nae i
    rw [funOfCoeff_packetVecOfMats_block, tensorFun_naeTensor] at hz
    exact hz
  · have hr := h.rank_le_one j
    rw [subBilinRank, restrictSub_packetVecOfMats] at hr
    exact hr

/-- Restriction to `𝔽₂^S` turns "symmetric on `𝔽₂^S`" into global symmetry.  This is why Alice's
repair map is needed: Definition 6.1(4)'s `symZero` clause only constrains `x, y ∈ 𝔽₂^{E_j}`, while
Definition 5.20 asks for a globally symmetric form. -/
theorem isSymm_bilinOfMat_matProj {S : Finset ι} {X : ι → ι → ZMod 2}
    (h : ∀ u ∈ coordSubspace S, ∀ v ∈ coordSubspace S,
      bilinOfMat X u v + bilinOfMat X v u = 0) :
    IsSymm (bilinOfMat (matProj S X)) := by
  intro u v
  rw [bilinOfMat_matProj, restrictBilin_apply, restrictBilin_apply]
  have huv := h _ (coordProj_mem S u) _ (coordProj_mem S v)
  revert huv
  generalize bilinOfMat X (coordProj S u) (coordProj S v) = p
  generalize bilinOfMat X (coordProj S v) (coordProj S u) = q
  revert p q
  decide

omit [Fintype ι] in
/-- Definition 4.11's combination reads only the coordinates of the triple, so restricting the
coefficient matrix to a set containing the triple leaves it unchanged. -/
theorem naeMat_matProj {S : Finset ι} (X : ι → ι → ZMod 2) {u v w : ι}
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) :
    naeMat (matProj S X) u v w = naeMat X u v w := by
  simp [naeMat, matProj, hu, hv, hw]

/-- Definition 4.11 reads only vertices of `E`, so Alice's repair map leaves it untouched. -/
theorem naeSatisfyingBilin_matProj {E : Tripled ι} {X : ι → ι → ZMod 2}
    (h : NAESatisfyingBilin E (bilinOfMat X)) :
    NAESatisfyingBilin E (bilinOfMat (matProj E.carrier X)) := by
  intro i
  have hv : ∀ j : Fin 3, E.vert i j ∈ E.carrier := fun j => Tripled.mem_carrier i j
  have hi := h i
  rw [coeffMat_bilinOfMat] at hi ⊢
  rw [naeMat_matProj X (hv 0) (hv 1) (hv 2)]
  exact hi

/-- On a subspace of `𝔽₂^S` a form and its restriction to `𝔽₂^S` are the same bilinear form, so
Alice's repair map does not change the rank tested by Definition 5.20. -/
theorem restrict_bilinOfMat_matProj {S : Finset ι} {U : Submodule (ZMod 2) (F2Vec ι)}
    (hU : U ≤ coordSubspace S) (X : ι → ι → ZMod 2) :
    (bilinOfMat (matProj S X)).restrict U = (bilinOfMat X).restrict U := by
  refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
  show bilinOfMat (matProj S X) (u : F2Vec ι) (v : F2Vec ι) = bilinOfMat X u v
  rw [bilinOfMat_matProj, restrictBilin_apply, coordProj_eq_self_iff.2 (hU u.2),
    coordProj_eq_self_iff.2 (hU v.2)]

/-- **Bob's repair map for Proposition 6.28.**  Definition 5.20 pins Bob's matrix to vanish off
`E'_j ×ˢ E'_j`, a constraint Definition 6.27 does not impose; restricting his `Game2c` answer to
his own `E'_j` restores it.  The map reads only Bob's own question, so composing a strategy with it
is legal. -/
def repairBob {k t : ℕ} (Es' : Fin t → Finset (VertexIndex V k)) (F : PacketVec V k t) :
    Answer2b V k t := fun j => matProj (Es' j) (matsOfPacketVec F j)

/-- **Alice's repair map for Proposition 6.28.**  Definition 5.20 asks Alice for a *globally*
symmetric form while Definition 6.1(4) constrains only `x, y ∈ 𝔽₂^{E_j}`; restricting her `Game2c`
answer to her own `E_j` turns the second into the first.  It leaves Definition 4.11's condition
untouched (that reads only vertices of `E_j`) and, on the support, leaves the rank on `U_j` alone
(there `U_j ⊆ 𝔽₂^{E_j}`, by `support_game2bQuestions`). -/
def repairAlice {H : Hypergraph3 V} {k t : ℕ} (Es : EdgeSeq H k t) (F : PacketVec V k t) :
    Answer2b V k t := fun j => matProj (tripledOf (Es j)).carrier (matsOfPacketVec F j)

/-- **Proposition 6.28, the answer transport, direction `Game2c ⟶ Game2b`.**  Each prover's answer
is repaired by `matProj` of that prover's own question; the two support hypotheses are supplied by
`support_game2bQuestions` and are exactly what the two encodings do not carry in their types
(`E'_j ⊆ E_j` and `U_j ⊆ 𝔽₂^{E_j}`). -/
theorem accept_game2b_of_accept_game2c (H : Hypergraph3 V) (k ℓ₂ t s₁ q₀ : ℕ) (β : NNReal)
    (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)]
    {x : BobQ2b V k t q₀ (advLength q₀ s₁)} {y : AliceQ2b H k t q₀ (advLength q₀ s₁)}
    (hsub : ∀ j, x.1 j ⊆ (tripledOf (y.1 j)).carrier)
    (hU : ∀ j, y.2.2 j ≤ coordSubspace (tripledOf (y.1 j)).carrier)
    {A B : PacketVec V k t}
    (h : (game2c H k ℓ₂ t s₁ q₀ β hβ).accept (toBobQ2c x) (toAliceQ2c y) A B) :
    (game2b H k ℓ₂ t q₀ (advLength q₀ s₁) β hβ).accept x y
      (repairBob x.1 A) (repairAlice y.1 B) := by
  obtain ⟨hsnr, hagree⟩ := h
  intro j
  obtain ⟨hs, hn, hr⟩ := blocks_of_snrSatisfying y.1 y.2.2 (matsOfPacketVec B) hsnr j
  have hsubj : (packetOf y.1 y.2.2).sub j = y.2.2 j := packetOf_sub_of_le y.1 y.2.2 hU j
  rw [hsubj] at hr
  refine ⟨isSymm_bilinOfMat_matProj hs, naeSatisfyingBilin_matProj hn, ?_, ?_⟩
  · show Module.finrank (ZMod 2)
        (LinearMap.range ((bilinOfMat (matProj (tripledOf (y.1 j)).carrier
          (matsOfPacketVec B j))).restrict (y.2.2 j))) ≤ 1
    rw [restrict_bilinOfMat_matProj (hU j)]
    exact hr
  · show matProj (x.1 j) (matsOfPacketVec A j)
      = matProj (x.1 j) (matProj (tripledOf (y.1 j)).carrier (matsOfPacketVec B j))
    rw [matProj_matProj_of_subset (hsub j)]
    funext u v
    unfold matProj
    split_ifs with hu hv
    · exact eq_on_of_funOfCoeff_eq (S := packetIndex x.1) (F := A) (G := B) hagree
        (p := (j, u, v)) (mem_packetIndex.2 ⟨hu, hv⟩)
    · rfl
    · rfl


/-! ### Inverting the question translation on the support

`toBobQ2c`/`toAliceQ2c` are not bijections — `MixedAdvice` stores both halves at every index and
`mixedOfAdvice2b` pads the unused one with zeros — but they have a *total* left inverse on the
support of `game2bQuestions`, which is what a `Game2c` strategy needs in order to be pulled back to
a `Game2b` strategy.  The support fact is that Definition 5.20's advice sequence carries its
`Sum.inl` block at exactly one index, the critical one. -/

/-- The inverse of `mixedOfAdvice2b` at a prescribed critical index: read the vector half at `c`
and the tensor half at every other index. -/
def advice2bOfMixed {k t q₀ q₁ : ℕ} (c : Fin t) (A : MixedAdvice (VertexIndex V k) t q₀ q₁) :
    Fin t → Advice2b V k q₀ q₁ :=
  fun j => if j = c then Sum.inl (A.vec j) else Sum.inr (A.tensor j)

/-- The question translation of Proposition 6.28, backwards on Bob's side. -/
def fromBobQ2c {k t q₀ q₁ : ℕ} (x : BobQ2c V k t q₀ q₁) : BobQ2b V k t q₀ q₁ :=
  (x.1, advice2bOfMixed x.2.1.1 x.2.1.2, x.2.2)

/-- The question translation of Proposition 6.28, backwards on Alice's side. -/
def fromAliceQ2c {H : Hypergraph3 V} {k t q₀ q₁ : ℕ} (y : AliceQ2c H k t q₀ q₁) :
    AliceQ2b H k t q₀ q₁ :=
  (y.1, advice2bOfMixed y.2.1.1 y.2.1.2, y.2.2)

/-- `mixedOfAdvice2b` is inverted by `advice2bOfMixed` whenever the advice sequence carries its
`Sum.inl` block at exactly one index. -/
theorem advice2bOfMixed_mixedOfAdvice2b {k t q₀ q₁ : ℕ} [NeZero t]
    {A : Fin t → Advice2b V k q₀ q₁} {c : Fin t}
    (h : ∀ j, (A j).isLeft = true ↔ j = c) :
    advice2bOfMixed (critOfAdvice2b A) (mixedOfAdvice2b A) = A := by
  classical
  have hex : ∃ j, (A j).isLeft = true := ⟨c, (h c).2 rfl⟩
  have hcrit : critOfAdvice2b A = c := by
    have hch : critOfAdvice2b A = hex.choose := by
      unfold critOfAdvice2b
      rw [dif_pos hex]
    rw [hch]
    exact (h _).1 hex.choose_spec
  rw [hcrit]
  funext j
  cases hA : A j with
  | inl v =>
      have hj : j = c := (h j).1 (by rw [hA]; rfl)
      subst hj
      simp [advice2bOfMixed, mixedOfAdvice2b, hA]
  | inr w =>
      have hj : j ≠ c := fun hjc => by
        have hL := (h j).2 hjc
        rw [hA] at hL
        exact Bool.noConfusion hL
      simp [advice2bOfMixed, mixedOfAdvice2b, hj, hA]

/-- **The shape of Definition 5.20's advice sequence on its support**: both provers receive the
*same* sequence, and its `Sum.inl` block sits at exactly one index — the critical one.  This is
what makes `Game2c`'s explicitly transmitted critical index not extra information, and it is what
lets `fromBobQ2c`/`fromAliceQ2c` invert the translation. -/
theorem advice_shape_game2bQuestions {H : Hypergraph3 V} {k ℓ₂ t q₀ q₁ : ℕ} {β : NNReal}
    {hβ : β ≤ 1} [NeZero t] [Nonempty (EdgeChoice H k)]
    {z : BobQ2b V k t q₀ q₁ × AliceQ2b H k t q₀ q₁}
    (hz : (game2bQuestions H k ℓ₂ t q₀ q₁ β hβ).p z ≠ 0) :
    z.1.2.1 = z.2.2.1 ∧ ∃ c : Fin t, ∀ j, (z.2.2.1 j).isLeft = true ↔ j = c := by
  classical
  rw [game2bQuestions] at hz
  obtain ⟨c, -, hz⟩ := exists_of_bind_p_ne_zero hz
  obtain ⟨Es, -, hz⟩ := exists_of_bind_p_ne_zero hz
  obtain ⟨m, -, hz⟩ := exists_of_bind_p_ne_zero hz
  obtain ⟨E, -, hz⟩ := exists_of_bind_p_ne_zero hz
  obtain ⟨w, -, hz⟩ := exists_of_bind_p_ne_zero hz
  obtain ⟨x, -, hxeq⟩ := exists_of_map_p_ne_zero hz
  subst hxeq
  refine ⟨rfl, c, fun j => ?_⟩
  by_cases hj : j = c
  · subst hj
    simp [plantAlice]
  · simp [plantAlice, hj]

/-- On the support, `fromBobQ2c` inverts `toBobQ2c`. -/
theorem fromBobQ2c_toBobQ2c {k t q₀ q₁ : ℕ} [NeZero t] {x : BobQ2b V k t q₀ q₁} {c : Fin t}
    (h : ∀ j, (x.2.1 j).isLeft = true ↔ j = c) : fromBobQ2c (toBobQ2c x) = x := by
  show (x.1, advice2bOfMixed (critOfAdvice2b x.2.1) (mixedOfAdvice2b x.2.1), x.2.2) = x
  rw [advice2bOfMixed_mixedOfAdvice2b h]

/-- On the support, `fromAliceQ2c` inverts `toAliceQ2c`. -/
theorem fromAliceQ2c_toAliceQ2c {H : Hypergraph3 V} {k t q₀ q₁ : ℕ} [NeZero t]
    {y : AliceQ2b H k t q₀ q₁} {c : Fin t}
    (h : ∀ j, (y.2.1 j).isLeft = true ↔ j = c) : fromAliceQ2c (toAliceQ2c y) = y := by
  show (y.1, advice2bOfMixed (critOfAdvice2b y.2.1) (mixedOfAdvice2b y.2.1), y.2.2) = y
  rw [advice2bOfMixed_mixedOfAdvice2b h]


-- TODO(4to1-game3): Proposition 6.28's answer transport.  The two
-- acceptance predicates are not literally equivalent under `answerEquiv`; they differ in three
-- places, and the repair is:
--
--    * Bob.  `game2b` pins `a j = matProj (x.1 j) (b j)`, so his matrix must *vanish* off
--      `E'_j ×ˢ E'_j`, while `game2c` only asks `funOfCoeff a = funOfCoeff b` on `packetSpace ℰ'`
--      — strictly weaker.  Direction `game2c ⟶ game2b` composes his strategy with `repairBob`
--      (`matProj (x.1 j)`), legal because the repair reads only his own question.
--    * Alice.  `game2b` asks for a *globally* symmetric `bilinOfMat (b j)`, while
--      `SymNAESatisfying.symZero` only constrains `x, y ∈ coordSubspace (E_j).carrier`.  Direction
--      `game2c ⟶ game2b` composes her strategy with `repairAlice`
--      (`matProj (tripledOf (y.1 j))`), which turns "symmetric on `𝔽₂^{E_j}`" into globally
--      symmetric and leaves `NAESatisfyingBilin` untouched (it reads only vertices of `E_j`).
--    * The rank clause compares `bilinRankOn (y.2.2 j)` (raw `U_j`, `game2b`) with
--      `bilinRankOn (U_j ⊓ 𝔽₂^{E_j})` (the meet in `packetOf`, `game2c`); the two agree on the
--      support, by `support_game2bQuestions` (the analogue of `packetOf_sub_of_le` for
--      Definition 5.20's law, whose second clause is `U_j ≤ coordSubspace (E_j).carrier` and whose
--      first is `E'_j ⊆ E_j`, needed by Bob's clause).
--    Direction `game2b ⟶ game2c` needs no repair: `accept_game2c_of_accept_game2b` is
--    `snrSatisfying_packetVecOfMats` plus `funOfCoeff_packetVecOfMats_eq`.
/-- **Proposition 6.28 of TR26-179**:
`val(Game2b[H,k,ℓ₂,t,q₀,q₁,β]) = val(Game2c[H,k,ℓ₂,t,s₁,q₀,β])` for `q₁` the length of the critical
component of an advice sequence of `𝒜_c(ℰ',q₀,s₁)`.

**Erratum** (`Hardness/FourToOne/ERRATA.md` E87).  The paper states this with `q₁ = 2^{q₀}s₁`.
That cannot be right: by Definitions 6.11 and 6.13 the critical component of a sequence of
`𝒜_c(ℰ',q₀,s₁)` consists of `advLength q₀ s₁ = 2s₁(2^{q₀}-1)` vectors (two vectors per tensor
pair), and `2s₁(2^{q₀}-1) = 2^{q₀}s₁` only for `q₀ = 1`.  The statement below uses the corrected
parameter; everything else is verbatim.  At the parameters of §6.3 the sub-advice multiplicity is
`s₁ = 2^{2ℓ₁-q₀}s` (Definition 6.16, `sigmaSub` below), and then
`advLength q₀ s₁ = 2s(2^{2ℓ₁} - 2^{2ℓ₁-q₀})` — that identity is `advLength_sub_eq`.

The two games are re-encodings of one another: Alice's `t` bilinear forms `f_j` of Definition 5.20
are the blocks of one functional on `𝒱(ℰ) = ⊕_j(𝔽₂^{E_j} ⊗ 𝔽₂^{E_j})`
(`snrSatisfying_packetVecOfMats`), and Definition 5.20's three conditions on `f_j` are exactly
Definition 6.6's two.  The two encoding choices that make this a comparison of like with like
(the critical index travelling with the advice, and the meet in `packetOf`) are described in the
module docstring.

The proof is the two strategy transports.  `Game2b ⟶ Game2c`: re-encode the answers with
`packetVecOfMats` (`accept_game2c_of_accept_game2b`, no repair needed) and pull the question back
with `fromBobQ2c`/`fromAliceQ2c`, which invert the translation on the support
(`advice_shape_game2bQuestions`).  `Game2c ⟶ Game2b`: push the question forward with
`toBobQ2c`/`toAliceQ2c` and repair each prover's answer with `matProj` of that prover's own
question (`repairBob`/`repairAlice`, `accept_game2b_of_accept_game2c`), the two support facts
being `support_game2bQuestions`.  Both directions then compare the *same* question law through
`game2cQuestions_eq_map_game2bQuestions`. -/
theorem value_game2b_eq_value_game2c (H : Hypergraph3 V) (k ℓ₂ t s₁ q₀ : ℕ) (β : NNReal)
    (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] :
    (game2b H k ℓ₂ t q₀ (advLength q₀ s₁) β hβ).value
      = (game2c H k ℓ₂ t s₁ q₀ β hβ).value := by
  classical
  refine le_antisymm ?_ ?_
  · -- `val(Game2b) ≤ val(Game2c)`: pull a `Game2b` strategy forward along the (support-)inverse
    -- question translation and re-encode its answers with `packetVecOfMats`.
    refine Games.Game.value_le_of_forall_strategy _ fun τ => ?_
    refine le_trans ?_ (Game.strategyValue_le_value (game2c H k ℓ₂ t s₁ q₀ β hβ)
      (fun x' => packetVecOfMats (τ.1 (fromBobQ2c x')),
        fun y' => packetVecOfMats (τ.2 (fromAliceQ2c y'))))
    unfold Games.Game.winProb
    show (game2bQuestions H k ℓ₂ t q₀ (advLength q₀ s₁) β hβ).prob _
      ≤ (game2cQuestions H k ℓ₂ t s₁ q₀ β hβ).prob _
    rw [game2cQuestions_eq_map_game2bQuestions, FDist.prob_map_preimage]
    refine FDist.prob_mono_of_support _ fun z hz hacc => ?_
    obtain ⟨hBA, c, hc⟩ := advice_shape_game2bQuestions hz
    show (game2c H k ℓ₂ t s₁ q₀ β hβ).accept (toBobQ2c z.1) (toAliceQ2c z.2)
      (packetVecOfMats (τ.1 (fromBobQ2c (toBobQ2c z.1))))
      (packetVecOfMats (τ.2 (fromAliceQ2c (toAliceQ2c z.2))))
    rw [fromBobQ2c_toBobQ2c (c := c) (by rw [hBA]; exact hc),
      fromAliceQ2c_toAliceQ2c (c := c) hc]
    exact accept_game2c_of_accept_game2b H k ℓ₂ t s₁ q₀ β hβ z.1 z.2 _ _ hacc
  · -- `val(Game2c) ≤ val(Game2b)`: push a `Game2c` strategy back along the question translation and
    -- repair each prover's answer with `matProj` of that prover's own question.
    refine Games.Game.value_le_of_forall_strategy _ fun σ => ?_
    refine le_trans ?_ (Game.strategyValue_le_value
      (game2b H k ℓ₂ t q₀ (advLength q₀ s₁) β hβ)
      (fun x => repairBob x.1 (σ.1 (toBobQ2c x)),
        fun y => repairAlice y.1 (σ.2 (toAliceQ2c y))))
    unfold Games.Game.winProb
    show (game2cQuestions H k ℓ₂ t s₁ q₀ β hβ).prob _
      ≤ (game2bQuestions H k ℓ₂ t q₀ (advLength q₀ s₁) β hβ).prob _
    rw [game2cQuestions_eq_map_game2bQuestions, FDist.prob_map_preimage]
    refine FDist.prob_mono_of_support _ fun z hz hacc => ?_
    exact accept_game2b_of_accept_game2c H k ℓ₂ t s₁ q₀ β hβ
      (fun j => (support_game2bQuestions hz j).1) (fun j => (support_game2bQuestions hz j).2) hacc

/-! ## The subspaces `L` and `L'` of Definition 6.29 -/

/-- The subspaces `𝔽₂^{q₀} ⊆ 𝔽₂^{q₀'} ⊆ 𝔽₂^ℓ` of Definition 6.16 are nested. -/
theorem lowSpace_mono {q₀ q₀' ℓ : ℕ} (h : q₀ ≤ q₀') (h₀ : q₀ ≤ ℓ) (h₀' : q₀' ≤ ℓ) :
    lowSpace h₀ ≤ lowSpace h₀' := by
  intro u hu
  rw [mem_lowSpace] at hu ⊢
  exact fun b hb => hu b (le_trans h hb)

/-- Proposition 6.17 of TR26-179, monotone form: the spans of nested sub-advices are nested,
`σ(𝒜_{[q₀]}) ⊆ σ(𝒜_{[q₀']})` for `q₀ ≤ q₀'`.  This is what makes `L ⊆ L'` in Definition 6.29. -/
theorem sigmaAdv_subAdvice_mono {t ℓ q q₀ q₀' q₁ q₁' : ℕ} (J : Finset (Fin t)) (s : ℕ)
    (hle : q₀ ≤ q₀') (h₀ : q₀ ≤ ℓ) (h₀' : q₀' ≤ ℓ) (hq : q₁ ≤ q) (hq' : q₁' ≤ q)
    (hq₁ : advLength q₀ (2 ^ (ℓ - q₀) * s) ≤ q₁)
    (hq₁' : advLength q₀' (2 ^ (ℓ - q₀') * s) ≤ q₁') (A : MixedAdvice ι t ℓ q) :
    sigmaAdv J (2 ^ (ℓ - q₀) * s) (subAdvice h₀ hq A)
      ≤ sigmaAdv J (2 ^ (ℓ - q₀') * s) (subAdvice h₀' hq' A) := by
  rw [← Mspan_lowSpace J s h₀ hq hq₁, ← Mspan_lowSpace J s h₀' hq' hq₁']
  exact Submodule.map_mono (lowSpace_mono hle h₀ h₀')

/-- The subspace `σ(𝒜_{[q₀]}) ⊆ 𝒱(ℰ')` of Definition 6.29, at that definition's parameters: the
advice is drawn from `𝒜_c(ℰ', 2ℓ₁, s)`, so the full tensor part has length `2ℓ₁` and the sub-advice
`𝒜_{[q₀]}` has parameters `(q₀, 2^{2ℓ₁-q₀}s)` (Definition 6.16). -/
def sigmaSub {t : ℕ} (c : Fin t) (ℓ₁ s q₀ : ℕ) (h : q₀ ≤ 2 * ℓ₁)
    (A : MixedAdvice ι t (2 * ℓ₁) (advLength (2 * ℓ₁) s)) :
    Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) :=
  sigmaAdv (critOne c) (2 ^ (2 * ℓ₁ - q₀) * s) (subAdvice h (advLength_sub_le h) A)

/-- Definition 6.29: `L = σ(𝒜_{[ℓ₁]})` is contained in `L' = σ(𝒜_{[ℓ₁+1]})`. -/
theorem sigmaSub_mono {t : ℕ} (c : Fin t) (ℓ₁ s q₀ q₀' : ℕ) (hle : q₀ ≤ q₀')
    (h : q₀ ≤ 2 * ℓ₁) (h' : q₀' ≤ 2 * ℓ₁)
    (A : MixedAdvice ι t (2 * ℓ₁) (advLength (2 * ℓ₁) s)) :
    sigmaSub c ℓ₁ s q₀ h A ≤ sigmaSub c ℓ₁ s q₀' h' A :=
  sigmaAdv_subAdvice_mono (critOne c) s hle h h' (advLength_sub_le h) (advLength_sub_le h')
    (le_refl _) (le_refl _) A

/-! ## Definition 6.29: the game `Game3` -/

/-- Alice's question in Definition 6.29 of TR26-179: `(ℰ, 𝒰, L + 𝒩(ℰ,𝒰))`.

The third component is Alice's **space**, not `L`.  This is Definition 6.29 verbatim, and it is
needed: sending `L` itself refines the index of Alice's table past what the folded-extension
theorem (`Hardness.FourToOne.Prelim.FoldedExtension`) tolerates.  The verifier therefore cannot
read `L + ⊕𝒰` off Alice's question; it compares on `checkSpace x y` instead, which is computed
from the *pair*. -/
abbrev AliceQ3 (H : Hypergraph3 V) (k t : ℕ) : Type _ :=
  EdgeSeq H k t × (Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k))) ×
    Submodule (ZMod 2) (PacketVec V k t)

/-- Bob's question in Definition 6.29 of TR26-179: `(ℰ', 𝒰', L')`, the *unfolded-Bob-question* of
Notation 6.34. -/
abbrev BobQ3 (V : Type*) [Fintype V] [LinearOrder V] (k t : ℕ) : Type _ :=
  (Fin t → Finset (VertexIndex V k)) × (Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k))) ×
    Submodule (ZMod 2) (PacketVec V k t)

/-- Alice's space in Definition 6.29: `L + 𝒩(ℰ,𝒰)`.

On the support of `game3Questions` the third component of Alice's question *is* `L + 𝒩(ℰ,𝒰)`, so
the join with `𝒩(ℰ,𝒰)` is inert and this is the identity on it.  It is written as a join so that
the definition is also correct for the unfolded reading of `AliceQ3` (Notation 6.34), which
`Hardness.FourToOne.Inner.Game3Counterexample` uses. -/
def aliceSpace {H : Hypergraph3 V} {k t : ℕ} (y : AliceQ3 H k t) :
    Submodule (ZMod 2) (PacketVec V k t) :=
  y.2.2 ⊔ (packetOf y.1 y.2.1).packetN

/-- Bob's space in Definition 6.29: `L' + ⊕𝒰'`. -/
def bobSpace {k t : ℕ} (x : BobQ3 V k t) : Submodule (ZMod 2) (PacketVec V k t) :=
  x.2.2 ⊔ oplusU x.2.1

/-- The space on which the verifier compares the two answers:

    ⊕𝒰 + ((L + 𝒩(ℰ,𝒰)) ⊓ L').

Definition 6.29 compares on `L + ⊕𝒰`, but `L` is not recoverable from Alice's folded question,
so the verifier of a `Games.Game` cannot name that space.  This one it can: `𝒰` is in Alice's
question and `L'` in Bob's.  The modular law (`aliceSpace_inf_eq`) gives

    (L + 𝒩(ℰ,𝒰)) ⊓ L'  =  L + (𝒩(ℰ,𝒰) ⊓ L'),

so this space always **contains** `L + ⊕𝒰` (`trueCheckSpace_le_checkSpace`) and equals it exactly
when `𝒩(ℰ,𝒰) ⊓ L' ≤ L + ⊕𝒰`, condition (‡), which fails at some supported pairs
(`Hardness.FourToOne.Inner.NoiseAdviceGap`).  Off an exceptional set of small probability
(`noiseEscapeProb_le`) the two agree, and on it this space is the larger, so acceptance here is
harder: that is the direction Lemma 6.31 needs.  See `value_game3Unfolded_le_value_game3_add`. -/
def checkSpace {H : Hypergraph3 V} {k t : ℕ} (x : BobQ3 V k t) (y : AliceQ3 H k t) :
    Submodule (ZMod 2) (PacketVec V k t) :=
  oplusU y.2.1 ⊔ (aliceSpace y ⊓ x.2.2)

/-- Definition 6.29's own comparison space `L + ⊕𝒰`, which the verifier cannot name once Alice's
question is folded.  The soundness argument of §6.5 reasons about it, and the unfolded game
`game3Unfolded` compares on it. -/
def trueCheckSpace {H : Hypergraph3 V} {k t : ℕ}
    (L : Submodule (ZMod 2) (PacketVec V k t)) (y : AliceQ3 H k t) :
    Submodule (ZMod 2) (PacketVec V k t) :=
  L ⊔ oplusU y.2.1

/-- `⊕𝒰 ⊆ 𝒩(ℰ,𝒰)` (Definition 6.4 inside Definition 6.1(2)).  The hypothesis is Definition 6.5's
`U_j ⊆ 𝔽₂^{E_j}`, which holds on the support of `game3Questions`. -/
theorem oplusU_le_packetN {H : Hypergraph3 V} {k t : ℕ} (y : AliceQ3 H k t)
    (hU : ∀ j, y.2.1 j ≤ coordSubspace (tripledOf (y.1 j)).carrier) :
    oplusU y.2.1 ≤ (packetOf y.1 y.2.1).packetN := by
  refine iSup_le fun j => ?_
  refine le_trans (Submodule.map_mono ?_) (le_iSup
    (fun j => Submodule.map (block j)
      (N ((packetOf y.1 y.2.1).tripled j) ⊔ tensorSquare ((packetOf y.1 y.2.1).sub j))) j)
  refine le_trans ?_ le_sup_right
  refine Submodule.span_mono ?_
  rintro z ⟨x, hx, w, hw, rfl⟩
  exact ⟨x, ⟨hx, hU j hx⟩, w, ⟨hw, hU j hw⟩, rfl⟩

/-- `L + ⊕𝒰 ⊆ L + 𝒩(ℰ,𝒰)`: Definition 6.29's own comparison space sits inside Alice's, in the
unfolded reading where `y.2.2 = L`. -/
theorem trueCheckSpace_le_aliceSpace {H : Hypergraph3 V} {k t : ℕ} (y : AliceQ3 H k t)
    (hU : ∀ j, y.2.1 j ≤ coordSubspace (tripledOf (y.1 j)).carrier) :
    trueCheckSpace y.2.2 y ≤ aliceSpace y :=
  sup_le le_sup_left (le_trans (oplusU_le_packetN y hU) le_sup_right)

/-- The verifier's comparison space is a subspace of Alice's space, as Definition 6.29 asserts. -/
theorem checkSpace_le_aliceSpace {H : Hypergraph3 V} {k t : ℕ} (x : BobQ3 V k t)
    (y : AliceQ3 H k t) (hU : ∀ j, y.2.1 j ≤ coordSubspace (tripledOf (y.1 j)).carrier) :
    checkSpace x y ≤ aliceSpace y :=
  sup_le (le_trans (oplusU_le_packetN y hU) le_sup_right) inf_le_left

/-- The verifier's comparison space is a subspace of Bob's space, as Definition 6.29 asserts.
Unlike the unfolded reading this needs no `L ⊆ L'` hypothesis: the `aliceSpace ⊓ L'` half lands in
`L'` by construction.  The remaining hypothesis is `U_j ⊆ U'_j` (Definition 6.8: `U'_j = U_j` off
the critical index and `U'_c = U_c + span(x)`). -/
theorem checkSpace_le_bobSpace {H : Hypergraph3 V} {k t : ℕ} (x : BobQ3 V k t)
    (y : AliceQ3 H k t) (hU : ∀ j, y.2.1 j ≤ x.2.1 j) :
    checkSpace x y ≤ bobSpace x := by
  refine sup_le (le_trans ?_ le_sup_right) (le_trans inf_le_right le_sup_left)
  refine iSup_le fun j => ?_
  refine le_trans (Submodule.map_mono (Submodule.span_mono ?_))
    (le_iSup (fun j => Submodule.map (block j) (tensorSquare (x.2.1 j))) j)
  rintro z ⟨u, hu, w, hw, rfl⟩
  exact ⟨u, hU j hu, w, hU j hw, rfl⟩

/-- `L + ⊕𝒰 ⊆ L' + ⊕𝒰'`: Definition 6.29's own comparison space sits inside Bob's space. -/
theorem trueCheckSpace_le_bobSpace {H : Hypergraph3 V} {k t : ℕ} (x : BobQ3 V k t)
    (y : AliceQ3 H k t) {L : Submodule (ZMod 2) (PacketVec V k t)} (hL : L ≤ x.2.2)
    (hU : ∀ j, y.2.1 j ≤ x.2.1 j) :
    trueCheckSpace L y ≤ bobSpace x := by
  refine sup_le (le_trans hL le_sup_left) (le_trans ?_ le_sup_right)
  refine iSup_le fun j => ?_
  refine le_trans (Submodule.map_mono (Submodule.span_mono ?_))
    (le_iSup (fun j => Submodule.map (block j) (tensorSquare (x.2.1 j))) j)
  rintro z ⟨u, hu, w, hw, rfl⟩
  exact ⟨u, hU j hu, w, hU j hw, rfl⟩

/-- **The folded comparison space always contains Definition 6.29's.**  This is the direction
that makes the folded verifier sound: agreeing on `checkSpace x y` implies agreeing on `L + ⊕𝒰`,
so the folded verifier is at least as strict as Definition 6.29's. -/
theorem trueCheckSpace_le_checkSpace {H : Hypergraph3 V} {k t : ℕ} (x : BobQ3 V k t)
    (y : AliceQ3 H k t) {L : Submodule (ZMod 2) (PacketVec V k t)}
    (hLA : L ≤ aliceSpace y) (hL : L ≤ x.2.2) :
    trueCheckSpace L y ≤ checkSpace x y :=
  sup_le (le_sup_of_le_right (le_inf hLA hL)) le_sup_left

/-- **And it equals Definition 6.29's exactly when (‡) holds.**  `hfold` is the shape of Alice's
question on the support of `game3Questions`, and `hnoise` is (‡) at this question pair.
`Hardness.FourToOne.Inner.NoiseAdviceGap` shows `hnoise` can fail; `noiseEscapeProb_le` bounds how
often. -/
theorem checkSpace_eq_trueCheckSpace {H : Hypergraph3 V} {k t : ℕ} (x : BobQ3 V k t)
    (y : AliceQ3 H k t) {L : Submodule (ZMod 2) (PacketVec V k t)}
    (hfold : aliceSpace y = L ⊔ (packetOf y.1 y.2.1).packetN) (hL : L ≤ x.2.2)
    (hnoise : (packetOf y.1 y.2.1).packetN ⊓ x.2.2 ≤ L ⊔ oplusU y.2.1) :
    checkSpace x y = trueCheckSpace L y := by
  have hmod : aliceSpace y ⊓ x.2.2 = L ⊔ ((packetOf y.1 y.2.1).packetN ⊓ x.2.2) := by
    rw [hfold]; exact sup_inf_assoc_of_le _ hL
  rw [checkSpace, trueCheckSpace, hmod]
  refine le_antisymm (sup_le le_sup_right (sup_le le_sup_left hnoise)) ?_
  exact sup_le (le_trans le_sup_left le_sup_right) le_sup_left

/-- Steps 1-4 of Definition 6.29 of TR26-179, in the **unfolded** form of Notation 6.34: Alice's
third component is `L = σ(𝒜_{[ℓ₁]})` itself rather than `L + 𝒩(ℰ,𝒰)`.  A uniform `ℰ ∈ 𝓔(H,k,t)`,
then `(c,𝒰,ℰ',𝒰') ∼ 𝒥_in(ℰ,β,ℓ₂)`, then a uniform `𝒜 ∈ 𝒜_c(ℰ',2ℓ₁,s)`, from which
`L = σ(𝒜_{[ℓ₁]})` goes to Alice and `L' = σ(𝒜_{[ℓ₁+1]})` to Bob.

This is the law the soundness argument samples from; `game3Questions` is its image under the
folding map (`game3Questions_eq_map_fold`). -/
def game3UnfoldedQuestions (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s : ℕ) (hℓ₁ : 1 ≤ ℓ₁) (β : NNReal)
    (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] :
    FDist (BobQ3 V k t × AliceQ3 H k t) :=
  (FDist.pi fun _ : Fin t => FDist.uniform (EdgeChoice H k)).bind fun Es =>
    (innerJoint (fun j => tripledOf (Es j)) β hβ ℓ₂).bind fun w =>
      (uniformAdvice (ℓ := 2 * ℓ₁) (q := advLength (2 * ℓ₁) s) (critOne w.1) w.2.2.1).map fun A =>
        ((w.2.2.1, w.2.2.2, sigmaSub w.1 ℓ₁ s (ℓ₁ + 1) (by omega) A),
          (Es, w.2.1, sigmaSub w.1 ℓ₁ s ℓ₁ (by omega) A))

/-- **The folding map of Definition 6.29**: replace Alice's `L` by her space `L + 𝒩(ℰ,𝒰)`,
which is all of the question Alice may see (see `AliceQ3`). -/
def foldAlice {H : Hypergraph3 V} {k t : ℕ} (y : AliceQ3 H k t) : AliceQ3 H k t :=
  (y.1, y.2.1, aliceSpace y)

@[simp] theorem foldAlice_fst {H : Hypergraph3 V} {k t : ℕ} (y : AliceQ3 H k t) :
    (foldAlice y).1 = y.1 := rfl

@[simp] theorem foldAlice_snd_fst {H : Hypergraph3 V} {k t : ℕ} (y : AliceQ3 H k t) :
    (foldAlice y).2.1 = y.2.1 := rfl

@[simp] theorem foldAlice_snd_snd {H : Hypergraph3 V} {k t : ℕ} (y : AliceQ3 H k t) :
    (foldAlice y).2.2 = aliceSpace y := rfl

/-- Folding is idempotent on Alice's space: `(L + 𝒩) + 𝒩 = L + 𝒩`. -/
@[simp] theorem aliceSpace_foldAlice {H : Hypergraph3 V} {k t : ℕ} (y : AliceQ3 H k t) :
    aliceSpace (foldAlice y) = aliceSpace y := by
  rw [aliceSpace, foldAlice_snd_snd, foldAlice_snd_fst, foldAlice_fst, aliceSpace, sup_assoc,
    sup_idem]

/-- Steps 1-4 of Definition 6.29 of TR26-179: the joint question distribution of
`Game3[H, k, ℓ₁, ℓ₂, t, s, β]`, with Alice's question folded to `(ℰ, 𝒰, L + 𝒩(ℰ,𝒰))`. -/
def game3Questions (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s : ℕ) (hℓ₁ : 1 ≤ ℓ₁) (β : NNReal)
    (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] :
    FDist (BobQ3 V k t × AliceQ3 H k t) :=
  (game3UnfoldedQuestions H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).map fun p => (p.1, foldAlice p.2)

theorem game3Questions_eq_map_fold (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s : ℕ) (hℓ₁ : 1 ≤ ℓ₁)
    (β : NNReal) (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] :
    game3Questions H k ℓ₁ ℓ₂ t s hℓ₁ β hβ
      = (game3UnfoldedQuestions H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).map fun p => (p.1, foldAlice p.2) := rfl

/-- **The folded game with the question-computable comparison space `checkSpace`.**

Bob is the `X`/`A` prover and Alice the `Y`/`B` prover. The question law is
`game3Questions`, with Alice's advice folded to `L + 𝒩(ℰ,𝒰)` and Bob's `L'` retained.
Answers are ambient coefficient vectors, interpreted as linear functionals. Acceptance
requires Alice's restriction to the noise space to be SNR-satisfying and both answers
to agree on `checkSpace x y = ⊕𝒰 + (aliceSpace y ⊓ L')`.

This predicate reads both questions and differs from Definition 6.29's literal comparison
on `trueCheckSpace L y = L + ⊕𝒰`. The latter is used by `game3Unfolded`; equality of
the comparison spaces requires the additional noise-intersection condition. Fibre counts
for the literal predicate do not automatically apply to this folded verifier. -/
def game3 (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s : ℕ) (hℓ₁ : 1 ≤ ℓ₁) (β : NNReal) (hβ : β ≤ 1)
    [NeZero t] [Nonempty (EdgeChoice H k)] :
    Game (BobQ3 V k t) (AliceQ3 H k t) (PacketVec V k t) (PacketVec V k t) where
  q := game3Questions H k ℓ₁ ℓ₂ t s hℓ₁ β hβ
  accept x y a b :=
    SNRSatisfying (packetOf y.1 y.2.1)
        ((funOfCoeff b).domRestrict (packetOf y.1 y.2.1).packetN) ∧
      ∀ z ∈ checkSpace x y, funOfCoeff a z = funOfCoeff b z

@[simp] theorem game3_accept (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s : ℕ) (hℓ₁ : 1 ≤ ℓ₁) (β : NNReal)
    (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] (x : BobQ3 V k t) (y : AliceQ3 H k t)
    (a b : PacketVec V k t) :
    (game3 H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).accept x y a b ↔
      SNRSatisfying (packetOf y.1 y.2.1)
          ((funOfCoeff b).domRestrict (packetOf y.1 y.2.1).packetN) ∧
        ∀ z ∈ checkSpace x y, funOfCoeff a z = funOfCoeff b z :=
  Iff.rfl

/-- **Definition 6.29 with its own verifier**, on the unfolded question law of Notation 6.34:
Alice sees `L` and the verifier compares on `L + ⊕𝒰`.  This is *not* the game the soundness
argument may use (the extra information in Alice's question breaks the folded-extension theorem,
see `AliceQ3`), but it is the object Definition 6.29 literally describes, and the reference point
for `value_game3Unfolded_le_value_game3_add`. -/
def game3Unfolded (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s : ℕ) (hℓ₁ : 1 ≤ ℓ₁) (β : NNReal) (hβ : β ≤ 1)
    [NeZero t] [Nonempty (EdgeChoice H k)] :
    Game (BobQ3 V k t) (AliceQ3 H k t) (PacketVec V k t) (PacketVec V k t) where
  q := game3UnfoldedQuestions H k ℓ₁ ℓ₂ t s hℓ₁ β hβ
  accept x y a b :=
    SNRSatisfying (packetOf y.1 y.2.1)
        ((funOfCoeff b).domRestrict (packetOf y.1 y.2.1).packetN) ∧
      ∀ z ∈ trueCheckSpace y.2.2 y, funOfCoeff a z = funOfCoeff b z

@[simp] theorem game3Unfolded_accept (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s : ℕ) (hℓ₁ : 1 ≤ ℓ₁)
    (β : NNReal) (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] (x : BobQ3 V k t)
    (y : AliceQ3 H k t) (a b : PacketVec V k t) :
    (game3Unfolded H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).accept x y a b ↔
      SNRSatisfying (packetOf y.1 y.2.1)
          ((funOfCoeff b).domRestrict (packetOf y.1 y.2.1).packetN) ∧
        ∀ z ∈ trueCheckSpace y.2.2 y, funOfCoeff a z = funOfCoeff b z :=
  Iff.rfl

/-! ## What the folded verifier costs

The folded comparison space is never smaller than Definition 6.29's
(`trueCheckSpace_le_checkSpace`), and equals it whenever condition (‡) holds at the question pair
(`checkSpace_eq_trueCheckSpace`).  `Hardness.FourToOne.Inner.NoiseAdviceGap` shows (‡) fails at
some supported pairs; `noiseEscapeProb_le` bounds how often. -/

/-- The event that condition (‡) fails at an unfolded sample: the folded comparison space is
strictly larger than Definition 6.29's, i.e. the noise meets Bob's `L'` outside `L + ⊕𝒰`.
Exactly at these pairs the folded verifier is strictly stricter than Definition 6.29's.

Phrased as `¬ (checkSpace ≤ trueCheckSpace)` rather than as
`¬ (𝒩(ℰ,𝒰) ⊓ L' ≤ L + ⊕𝒰)`: the two agree whenever `L ≤ L'` (the modular law,
`sup_inf_assoc_of_le`), which holds on the support of `game3UnfoldedQuestions`
(`sigmaSub_mono`), and in this form `accept_game3_of_accept_game3Unfolded` needs no side
condition. -/
def noiseEscapes {H : Hypergraph3 V} {k t : ℕ} (p : BobQ3 V k t × AliceQ3 H k t) : Prop :=
  ¬ (checkSpace p.1 p.2 ≤ trueCheckSpace p.2.2.2 p.2)

/-- The probability that condition (‡) fails, under the unfolded question law. -/
def noiseEscapeProb (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s : ℕ) (hℓ₁ : 1 ≤ ℓ₁) (β : NNReal)
    (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] : ℝ := by
  classical
  exact (game3UnfoldedQuestions H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).prob noiseEscapes

/-! ### Ingredients of the exceptional-set bound

The steps of the argument described in the comment before `noiseEscapeProb_le`.  Nothing here
uses §6.2.3: the only input from the question law is that the advice tensors at a *non-critical*
index are independent and uniform on `𝔽₂^{E'_j} ⊗ 𝔽₂^{E'_j}` (`uniformAdvice_critOne_bind`), and
the only input from the noise is a dimension count. -/

section NoiseEscapeBound

/-- A coordinate subspace `𝔽₂^T` is spanned by the standard basis vectors it contains.  `𝒩₂(E)`
is presented below by its basis-vector generators. -/
theorem coordSubspace_eq_span_stdBasis {κ : Type*} [Fintype κ] [DecidableEq κ] (T : Finset κ) :
    coordSubspace T
      = Submodule.span (ZMod 2) ((fun i => (stdBasis i : F2Vec κ)) '' (T : Set κ)) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · intro x hx
    rw [mem_coordSubspace_iff] at hx
    have hxsum : x = ∑ i ∈ T, x i • stdBasis i := by
      funext j
      rw [Finset.sum_apply]
      by_cases hj : j ∈ T
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi
          simp [Ne.symm hi]
        · intro h; exact absurd hj h
      · rw [hx j hj]
        refine (Finset.sum_eq_zero fun i hi => ?_).symm
        have hji : j ≠ i := fun h => hj (h ▸ hi)
        simp [hji]
    rw [hxsum]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rintro _ ⟨i, hi, rfl⟩
    exact stdBasis_mem_coordSubspace hi

/-- The `j`-th block projection of the ambient packet space, for an arbitrary coordinate type: the
exceptional-set bound reads a single block of `𝒩(ℰ,𝒰)`. -/
def blockProj {t : ℕ} (j : Fin t) : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι) where
  toFun w := fun p => w (j, p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem blockProj_apply {t : ℕ} (j : Fin t) (w : F2Vec (Fin t × ι × ι)) (p : ι × ι) :
    blockProj j w p = w (j, p) := rfl

theorem blockProj_block {t : ℕ} (j j' : Fin t) (X : F2Vec (ι × ι)) :
    blockProj j' (block j X) = if j' = j then X else 0 := by
  funext p
  by_cases h : j' = j <;> simp [h]

/-- The `j`-th block of `𝒩(ℰ,𝒰)` is `𝒩(E_j) + U_j ⊗ U_j`: the noise is a direct sum over blocks,
so reading one block of a member of it lands in that block's summand. -/
theorem blockProj_mem_of_mem_packetN {P : TripledPacket ι} {j : Fin P.size}
    {z : F2Vec (Fin P.size × ι × ι)} (hz : z ∈ P.packetN) :
    blockProj j z ∈ N (P.tripled j) ⊔ tensorSquare (P.sub j) := by
  refine (iSup_le (fun j' => ?_) : P.packetN ≤ Submodule.comap (blockProj j)
    (N (P.tripled j) ⊔ tensorSquare (P.sub j))) hz
  rintro _ ⟨X, hX, rfl⟩
  rw [Submodule.mem_comap, blockProj_block]
  by_cases h : j = j'
  · subst h; rwa [if_pos rfl]
  · rw [if_neg h]; exact Submodule.zero_mem _

/-- The `j`-block of `Mvec_J(𝒜,u)` at a non-critical index is the combination
`∑_b u_b · a^{(j,b)}`. -/
theorem blockProj_Mvec {t ℓ q : ℕ} (J : Finset (Fin t)) (s : ℕ) (A : MixedAdvice ι t ℓ q)
    (u : F2Vec (Fin ℓ)) {j : Fin t} (hj : j ∉ J) :
    blockProj j (Mvec J s A u) = ∑ b : Fin ℓ, u b • A.tensor j b := by
  rw [Mvec, map_add, map_sum, map_sum]
  rw [Finset.sum_eq_zero (fun c hc => ?_), zero_add,
    Finset.sum_eq_single j (fun j' _ hj' => ?_) (fun h => absurd (Finset.mem_compl.2 hj) h)]
  · rw [blockProj_block, if_pos rfl]
  · rw [blockProj_block, if_neg (Ne.symm hj')]
  · rw [blockProj_block, if_neg (fun h : j = c => hj (by rw [h]; exact hc))]

/-! #### A support bound for `bind` -/

/-- `FDist.prob` under a `bind`, bounded using only the support of the outer law. -/
theorem prob_bind_le_of_support {α γ : Type*} [Fintype α] [Fintype γ] (μ : FDist α)
    (κ : α → FDist γ) (E : γ → Prop) [DecidablePred E] {c : ℝ}
    (h : ∀ a, μ.p a ≠ 0 → (κ a).prob E ≤ c) : (μ.bind κ).prob E ≤ c := by
  classical
  rw [FDist.prob_bind]
  calc ∑ a, (μ.p a : ℝ) * (κ a).prob E ≤ ∑ a, (μ.p a : ℝ) * c := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases ha : μ.p a = 0
        · rw [ha]; simp
        · exact mul_le_mul_of_nonneg_left (h a ha) (by positivity)
    _ = c := by rw [← Finset.sum_mul, FDist.sum_real_p_eq_one, one_mul]

/-! #### Step 1: a nonzero `𝔽₂`-combination of independent uniforms is exactly uniform -/

/-- The shear `a ↦ (a with its `b₀`-th entry replaced by `∑_b u_b a_b`)`.  When `u b₀ = 1` it is an
involution, and it is the change of variable that makes `∑_b u_b a_b` a *coordinate*. -/
def combShear {ℓ : ℕ} (u : F2Vec (Fin ℓ)) (b₀ : Fin ℓ) (a : Fin ℓ → F2Vec ι) : Fin ℓ → F2Vec ι :=
  Function.update a b₀ (∑ b : Fin ℓ, u b • a b)

theorem combShear_apply_self {ℓ : ℕ} (u : F2Vec (Fin ℓ)) (b₀ : Fin ℓ) (a : Fin ℓ → F2Vec ι) :
    combShear u b₀ a b₀ = ∑ b : Fin ℓ, u b • a b := by
  simp [combShear]

theorem combShear_involutive {ℓ : ℕ} (u : F2Vec (Fin ℓ)) {b₀ : Fin ℓ} (hb : u b₀ = 1) :
    Function.Involutive (combShear (ι := ι) u b₀) := by
  classical
  have htwo : ∀ x : F2Vec ι, x + x = 0 := by
    intro x; funext i; revert i
    intro i
    have : ∀ z : ZMod 2, z + z = 0 := by decide
    simpa using this (x i)
  intro a
  have hsplit : ∀ v : Fin ℓ → F2Vec ι, ∑ b : Fin ℓ, u b • v b
      = u b₀ • v b₀ + ∑ b ∈ Finset.univ.erase b₀, u b • v b :=
    fun v => (Finset.add_sum_erase _ _ (Finset.mem_univ b₀)).symm
  have herase : ∑ b ∈ Finset.univ.erase b₀,
        u b • (Function.update a b₀ (∑ b : Fin ℓ, u b • a b)) b
      = ∑ b ∈ Finset.univ.erase b₀, u b • a b :=
    Finset.sum_congr rfl fun b hb' => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hb')]
  have hval : ∑ b : Fin ℓ, u b • (Function.update a b₀ (∑ b : Fin ℓ, u b • a b)) b = a b₀ := by
    rw [hsplit (Function.update a b₀ (∑ b : Fin ℓ, u b • a b)), herase,
      Function.update_self, hsplit a, hb, one_smul, one_smul, add_assoc, htwo, add_zero]
  simp only [combShear]
  rw [hval, Function.update_idem, Function.update_eq_self]

/-- **A nonzero `𝔽₂`-combination of `ℓ` independent uniform vectors is uniform.**  The shear above
turns the combination into a coordinate, and a uniform law is invariant under a bijection. -/
theorem map_iid_uniform_sum_smul {ℓ : ℕ} {u : F2Vec (Fin ℓ)} (hu : u ≠ 0) :
    (FDist.iid (FDist.uniform (F2Vec ι)) ℓ).map (fun a => ∑ b : Fin ℓ, u b • a b)
      = FDist.uniform (F2Vec ι) := by
  classical
  obtain ⟨b₀, hb₀⟩ : ∃ b, u b ≠ 0 := by
    by_contra h
    push_neg at h
    exact hu (funext fun b => by simpa using h b)
  have hb : u b₀ = 1 := by
    revert hb₀
    generalize u b₀ = z
    revert z
    decide
  have hinv := combShear_involutive (ι := ι) u hb
  have hperm : (FDist.uniform (Fin ℓ → F2Vec ι)).map (combShear (ι := ι) u b₀)
      = FDist.uniform (Fin ℓ → F2Vec ι) := by
    have := FDist.uniform_map_equiv (α := Fin ℓ → F2Vec ι) (β := Fin ℓ → F2Vec ι) (hinv.toPerm _)
    rwa [show ((hinv.toPerm (combShear (ι := ι) u b₀) : (Fin ℓ → F2Vec ι) ≃ (Fin ℓ → F2Vec ι)) :
      (Fin ℓ → F2Vec ι) → (Fin ℓ → F2Vec ι)) = combShear u b₀ from rfl] at this
  have key : (FDist.iid (FDist.uniform (F2Vec ι)) ℓ).map (fun a => ∑ b : Fin ℓ, u b • a b)
      = ((FDist.uniform (Fin ℓ → F2Vec ι)).map (combShear u b₀)).map (fun a => a b₀) := by
    rw [FDist.map_map, FDist.iid_eq_pi, FDist.pi_uniform]
    refine congrArg (fun f => FDist.map f (FDist.uniform (Fin ℓ → F2Vec ι))) (funext fun a => ?_)
    rw [combShear_apply_self]
  rw [key, hperm, ← FDist.pi_uniform, FDist.pi_map_coord]

/-- The same, on the coordinate uniform `𝔽₂^S` of Remark 4.6. -/
theorem map_iid_uniformCoord_sum_smul {ℓ : ℕ} (S : Finset ι) {u : F2Vec (Fin ℓ)} (hu : u ≠ 0) :
    (FDist.iid (uniformCoord S) ℓ).map (fun a => ∑ b : Fin ℓ, u b • a b) = uniformCoord S := by
  classical
  have key : (FDist.iid (uniformCoord S) ℓ).map (fun a => ∑ b : Fin ℓ, u b • a b)
      = ((FDist.iid (FDist.uniform (F2Vec ι)) ℓ).map (fun a => ∑ b : Fin ℓ, u b • a b)).map
          (fun z => coordProj S z) := by
    rw [uniformCoord, FDist.iid_map, FDist.map_map, FDist.map_map]
    refine congrArg (fun f => FDist.map f (FDist.iid (FDist.uniform (F2Vec ι)) ℓ))
      (funext fun a => ?_)
    simp only [Function.comp_apply, map_sum, map_smul]
  rw [key, map_iid_uniform_sum_smul hu, uniformCoord]

/-- **Step 1, in the form the advice law supplies it.**  Under `𝒜 ∼ 𝒜_c(ℰ',ℓ,s)` the combination
`∑_b u_b · a^{(j,b)}` at a non-critical index `j` is *exactly* uniform on `𝔽₂^{E'_j}⊗𝔽₂^{E'_j}`,
for every `u ≠ 0`.  No pseudorandomness estimate is involved. -/
theorem uniformAdvice_prob_comb_mem {t ℓ q : ℕ} (c : Fin t) (Es : Fin t → Finset ι) {j : Fin t}
    (hj : j ≠ c) {u : F2Vec (Fin ℓ)} (hu : u ≠ 0) (W : Submodule (ZMod 2) (F2Vec (ι × ι))) :
    (uniformAdvice (ι := ι) (t := t) (ℓ := ℓ) (q := q) (critOne c) Es).prob
        (fun A => (∑ b : Fin ℓ, u b • A.tensor j b) ∈ W)
      = (uniformCoord (Es j ×ˢ Es j)).prob (fun z => z ∈ W) := by
  classical
  have hlaw : (uniformAdvice (ι := ι) (t := t) (ℓ := ℓ) (q := q) (critOne c) Es).map
      (fun A => ∑ b : Fin ℓ, u b • A.tensor j b) = uniformCoord (Es j ×ˢ Es j) := by
    rw [← FDist.bind_pure_comp, uniformAdvice_critOne_bind c Es Es (fun _ _ => rfl)]
    have hinner : ∀ tn : Fin t → Fin ℓ → F2Vec (ι × ι),
        ((FDist.iid (uniformCoord (Es c)) q).bind fun a =>
            FDist.pure (∑ b : Fin ℓ, u b • (Function.update tn c 0) j b))
          = FDist.pure (∑ b : Fin ℓ, u b • tn j b) := by
      intro tn
      rw [bind_const, Function.update_of_ne hj]
    rw [funext hinner, FDist.bind_pure_comp]
    calc (FDist.pi fun j : Fin t => FDist.iid (uniformCoord (Es j ×ˢ Es j)) ℓ).map
          (fun tn => ∑ b : Fin ℓ, u b • tn j b)
        = ((FDist.pi fun j : Fin t => FDist.iid (uniformCoord (Es j ×ˢ Es j)) ℓ).map
            (fun tn => tn j)).map (fun a : Fin ℓ → F2Vec (ι × ι) => ∑ b : Fin ℓ, u b • a b) := by
          rw [FDist.map_map]
      _ = uniformCoord (Es j ×ˢ Es j) := by
          rw [FDist.pi_map_coord, map_iid_uniformCoord_sum_smul _ hu]
  rw [← hlaw, FDist.prob_map_preimage]

/-! #### Step 2: the noise block is thin -/

/-- The symmetrised tensor of Definition 6.1(2), as a bilinear map. -/
def symTensorMap : F2Vec ι →ₗ[ZMod 2] F2Vec ι →ₗ[ZMod 2] F2Vec (ι × ι) :=
  tensorMap + tensorMap.flip

@[simp] theorem symTensorMap_apply (x y : F2Vec ι) : symTensorMap x y = symTensor x y := rfl

/-- `𝒩₂(E)` is spanned by the symmetrised tensors of *distinct* basis vectors of `𝔽₂^E`: over
`𝔽₂` the diagonal ones vanish.  Hence its dimension is at most `|E|² - |E|`. -/
theorem finrank_N₂_le (E : Tripled ι) :
    Module.finrank (ZMod 2) (N₂ E) ≤ E.carrier.card * E.carrier.card - E.carrier.card := by
  classical
  set S := E.carrier with hS
  set G : Finset (F2Vec (ι × ι)) :=
    S.offDiag.image (fun pq => symTensor (stdBasis pq.1) (stdBasis pq.2)) with hG
  have hle : N₂ E ≤ Submodule.span (ZMod 2) (G : Set (F2Vec (ι × ι))) := by
    have hmap : N₂ E = Submodule.map₂ symTensorMap (coordSubspace S) (coordSubspace S) := by
      rw [N₂, Submodule.map₂_eq_span_image2]
      congr 1
      ext z
      simp only [symGens, Set.mem_setOf_eq, Set.mem_image2, SetLike.mem_coe]
      exact ⟨fun ⟨x, hx, y, hy, hz⟩ => ⟨x, hx, y, hy, hz.symm⟩,
        fun ⟨x, hx, y, hy, hz⟩ => ⟨x, hx, y, hy, hz.symm⟩⟩
    rw [hmap, coordSubspace_eq_span_stdBasis, Submodule.map₂_span_span, Submodule.span_le]
    rintro _ ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
    by_cases hpq : p = q
    · subst hpq
      have hzero : symTensor (stdBasis p : F2Vec ι) (stdBasis p) = 0 := by
        have hz : ∀ z : ZMod 2, z + z = 0 := by decide
        funext i
        simpa [symTensor] using hz (tensorOf (stdBasis p) (stdBasis p) i)
      simp only [symTensorMap_apply, hzero, SetLike.mem_coe]
      exact Submodule.zero_mem _
    · refine Submodule.subset_span ?_
      rw [hG, Finset.coe_image]
      exact ⟨(p, q), by simpa [Finset.mem_offDiag] using ⟨hp, hq, hpq⟩, rfl⟩
  refine le_trans (Submodule.finrank_mono hle) (le_trans (finrank_span_finset_le_card G) ?_)
  refine le_trans (Finset.card_image_le) ?_
  rw [Finset.offDiag_card]

/-- The tensor square of a span of `ℓ` vectors has dimension at most `ℓ²`. -/
theorem finrank_tensorSquare_spanOf_le {ℓ : ℕ} (A : Fin ℓ → F2Vec ι) :
    Module.finrank (ZMod 2) (tensorSquare (FourToOne.Middle.spanOf A)) ≤ ℓ * ℓ := by
  classical
  have hmap : tensorSquare (FourToOne.Middle.spanOf A)
      = Submodule.span (ZMod 2)
          (Set.range (fun p : Fin ℓ × Fin ℓ => tensorOf (A p.1) (A p.2))) := by
    have h₁ : tensorSquare (FourToOne.Middle.spanOf A)
        = Submodule.map₂ tensorMap (FourToOne.Middle.spanOf A) (FourToOne.Middle.spanOf A) := by
      rw [tensorSquare, Submodule.map₂_eq_span_image2]
      congr 1
      ext z
      simp only [tensorGens, Set.mem_setOf_eq, Set.mem_image2, SetLike.mem_coe]
      exact ⟨fun ⟨x, hx, y, hy, hz⟩ => ⟨x, hx, y, hy, hz.symm⟩,
        fun ⟨x, hx, y, hy, hz⟩ => ⟨x, hx, y, hy, hz.symm⟩⟩
    rw [h₁, FourToOne.Middle.spanOf, Submodule.map₂_span_span]
    congr 1
    ext z
    simp only [Set.mem_image2, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨(i, j), rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨A p.1, ⟨p.1, rfl⟩, A p.2, ⟨p.2, rfl⟩, rfl⟩
  rw [hmap]
  have := finrank_range_le_card (R := ZMod 2)
    (fun p : Fin ℓ × Fin ℓ => tensorOf (A p.1) (A p.2))
  simpa [Set.finrank] using this

/-- **Step 2.**  The `j`-block `𝒩(E_j) + U_j ⊗ U_j` of the noise occupies at most
`(|E_j|² - |E_j|) + numTriples + ℓ²` of the `|E_j|²` dimensions of the block, when `U_j` is
contained in the span of `ℓ` vectors. -/
theorem finrank_noiseBlock_le {ℓ : ℕ} (E : Tripled ι) {U : Submodule (ZMod 2) (F2Vec ι)}
    {A : Fin ℓ → F2Vec ι} (hU : U ≤ FourToOne.Middle.spanOf A) :
    Module.finrank (ZMod 2) ((N E ⊔ tensorSquare U : Submodule (ZMod 2) (F2Vec (ι × ι))))
      ≤ (E.carrier.card * E.carrier.card - E.carrier.card) + E.numTriples + ℓ * ℓ := by
  classical
  have hN₁ : Module.finrank (ZMod 2) (N₁ E) ≤ E.numTriples := by
    have hsub : N₁ E ≤ Submodule.span (ZMod 2)
        ((Finset.univ.image (naeTensor E) : Finset (F2Vec (ι × ι))) : Set (F2Vec (ι × ι))) := by
      rw [N₁, naeGens]
      refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      simp
    refine le_trans (Submodule.finrank_mono hsub)
      (le_trans (finrank_span_finset_le_card _) ?_)
    exact le_trans Finset.card_image_le (by simp)
  have hmonoT : tensorSquare U ≤ tensorSquare (FourToOne.Middle.spanOf A) := by
    rw [tensorSquare, tensorSquare, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact Submodule.subset_span ⟨x, hU hx, y, hU hy, rfl⟩
  have hT : Module.finrank (ZMod 2) (tensorSquare U) ≤ ℓ * ℓ :=
    le_trans (Submodule.finrank_mono hmonoT) (finrank_tensorSquare_spanOf_le A)
  have hsup : ∀ (X Y : Submodule (ZMod 2) (F2Vec (ι × ι))),
      Module.finrank (ZMod 2) (X ⊔ Y : Submodule (ZMod 2) (F2Vec (ι × ι)))
        ≤ Module.finrank (ZMod 2) X + Module.finrank (ZMod 2) Y := by
    intro X Y
    have h := Submodule.finrank_sup_add_finrank_inf_eq X Y
    omega
  calc Module.finrank (ZMod 2) ((N E ⊔ tensorSquare U : Submodule (ZMod 2) (F2Vec (ι × ι))))
      ≤ Module.finrank (ZMod 2) (N E) + Module.finrank (ZMod 2) (tensorSquare U) := hsup _ _
    _ ≤ (Module.finrank (ZMod 2) (N₁ E) + Module.finrank (ZMod 2) (N₂ E))
          + Module.finrank (ZMod 2) (tensorSquare U) := by
        exact Nat.add_le_add_right (hsup _ _) _
    _ ≤ (E.numTriples + (E.carrier.card * E.carrier.card - E.carrier.card)) + ℓ * ℓ := by
        exact Nat.add_le_add (Nat.add_le_add hN₁ (finrank_N₂_le E)) hT
    _ = (E.carrier.card * E.carrier.card - E.carrier.card) + E.numTriples + ℓ * ℓ := by
        omega

/-- The arithmetic of the union bound: `2^N · 2^d / 2^M ≤ 2^{-s}` when `N + d + s ≤ M`. -/
theorem two_pow_mul_div_le {N d M s : ℕ} (h : N + d + s ≤ M) :
    (2 : ℝ) ^ N * ((2 : ℝ) ^ d / (2 : ℝ) ^ M) ≤ (1 / 2 : ℝ) ^ s := by
  have hM : (0 : ℝ) < 2 ^ M := by positivity
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  rw [mul_div_assoc', div_le_iff₀ hM, one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ hs,
    ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

/-! #### Step 4: an escape produces a nonzero `u` whose `Mvec` lands in the noise -/

/-- **Step 4.**  At an escape the noise meets `L'` outside `L + ⊕𝒰`; every element of `L'` is
`Mvec(𝒜,u)` for some `u` (Proposition 6.17), and `u = 0` would put it in `L`. -/
theorem exists_ne_zero_Mvec_mem_packetN {H : Hypergraph3 V} {k t ℓ₁ s : ℕ} (hℓ₁ : 1 ≤ ℓ₁)
    (Es : EdgeSeq H k t) (Us : Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k)))
    (Es' : Fin t → Finset (VertexIndex V k))
    (Us' : Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k))) (c : Fin t)
    (A : MixedAdvice (VertexIndex V k) t (2 * ℓ₁) (advLength (2 * ℓ₁) s))
    (hesc : noiseEscapes
      ((Es', Us', sigmaSub c ℓ₁ s (ℓ₁ + 1) (by omega) A),
        (Es, Us, sigmaSub c ℓ₁ s ℓ₁ (by omega) A))) :
    ∃ u : F2Vec (Fin (2 * ℓ₁)), u ≠ 0 ∧
      Mvec (critOne c) s A u ∈ (packetOf Es Us).packetN := by
  classical
  set L := sigmaSub c ℓ₁ s ℓ₁ (by omega : ℓ₁ ≤ 2 * ℓ₁) A with hL
  set L' := sigmaSub c ℓ₁ s (ℓ₁ + 1) (by omega : ℓ₁ + 1 ≤ 2 * ℓ₁) A with hL'
  have hmono : L ≤ L' := sigmaSub_mono c ℓ₁ s ℓ₁ (ℓ₁ + 1) (by omega) _ _ A
  -- unpack the escape
  have hnot : ¬ ((packetOf Es Us).packetN ⊓ L' ≤ L ⊔ oplusU Us) := by
    intro hle
    refine hesc ?_
    have hmod : aliceSpace (Es, Us, L) ⊓ L' = L ⊔ ((packetOf Es Us).packetN ⊓ L') := by
      rw [aliceSpace]
      exact sup_inf_assoc_of_le _ hmono
    rw [checkSpace, trueCheckSpace, hmod]
    exact sup_le le_sup_right (sup_le le_sup_left (le_trans hle le_rfl))
  obtain ⟨v, hv, hvnot⟩ := SetLike.not_le_iff_exists.1 hnot
  rw [Submodule.mem_inf] at hv
  obtain ⟨hvN, hvL'⟩ := hv
  have hMspan : L' = Mspan (critOne c) s A (lowSpace (by omega : ℓ₁ + 1 ≤ 2 * ℓ₁)) :=
    (Mspan_lowSpace (critOne c) s _ _ le_rfl A).symm
  rw [hMspan, mem_Mspan] at hvL'
  obtain ⟨u, -, rfl⟩ := hvL'
  refine ⟨u, ?_, hvN⟩
  rintro rfl
  refine hvnot ?_
  have : Mvec (critOne c) s A 0 = 0 := by
    simpa using (mvecLin (critOne c) s A).map_zero
  rw [this]
  exact Submodule.zero_mem _

/-! #### The support facts the bound needs from the question law -/

/-- On the support of `𝒥_in(ℰ,β,ℓ)` the non-critical sets are untouched and every `U_j` is the
span of `ℓ` vectors.  Both are read off Definition 6.8 and Definition 5.1. -/
theorem support_innerJoint {t : ℕ} [NeZero t] (Es : Fin t → Tripled ι) {β : NNReal} (hβ : β ≤ 1)
    (ℓ : ℕ) {w : Fin t × (Fin t → Submodule (ZMod 2) (F2Vec ι)) × (Fin t → Finset ι) ×
      (Fin t → Submodule (ZMod 2) (F2Vec ι))}
    (hw : (innerJoint Es β hβ ℓ).p w ≠ 0) :
    (∀ j, j ≠ w.1 → w.2.2.1 j = (Es j).carrier) ∧
      ∀ j, ∃ A : Fin ℓ → F2Vec ι, w.2.1 j ≤ FourToOne.Middle.spanOf A := by
  classical
  rw [innerJoint] at hw
  obtain ⟨cm, hcm, hx⟩ := exists_of_bind_p_ne_zero hw
  obtain ⟨x, -, hxeq⟩ := exists_of_map_p_ne_zero hx
  rw [FDist.prod_apply] at hcm
  have hm := (mul_ne_zero_iff.1 hcm).2
  constructor
  · intro j hj
    have h1 : w.1 = cm.1 := by rw [← hxeq]
    have h2 : w.2.2.1 = fun j => if j = cm.1 then (cm.2 j).1 else (Es j).carrier := by rw [← hxeq]
    rw [h2]
    exact if_neg (by rw [← h1]; exact hj)
  · intro j
    have h3 : w.2.1 = fun j => (cm.2 j).2.2.2 := by rw [← hxeq]
    have hmj : (midJoint (Es j) 0 0 β hβ ℓ).p (cm.2 j) ≠ 0 := ne_zero_of_pi_p_ne_zero hm j
    rw [midJoint] at hmj
    obtain ⟨T, -, hT⟩ := exists_of_bind_p_ne_zero hmj
    obtain ⟨A', -, hA'eq⟩ := exists_of_map_p_ne_zero hT
    refine ⟨fun m => A' (Fin.cast (by omega) m), ?_⟩
    have hU : (cm.2 j).2.2.2 = FourToOne.Middle.spanOf T.2.2 ⊔ FourToOne.Middle.spanOf A' := by
      rw [← hA'eq]
    rw [h3]
    show (cm.2 j).2.2.2 ≤ _
    rw [hU]
    refine sup_le ?_ ?_
    · rw [FourToOne.Middle.spanOf, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact absurd i.2 (by omega)
    · rw [FourToOne.Middle.spanOf, FourToOne.Middle.spanOf, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨Fin.cast (by omega) i, by simp⟩

end NoiseEscapeBound

-- TODO(section67-R2): the exceptional-set bound for condition (‡), by exact counting.
--
-- `uniformAdvice` is uniform on `adviceFinset`, and `IsAdvice` is a conjunction of per-coordinate
-- constraints: `A.tensor j b` is constrained only to `𝔽₂^{E'_j} ⊗ 𝔽₂^{E'_j}`, independently in
-- `(j,b)` (`uniformAdvice_critOne_eq_piAdvice`, `uniformAdvice_critOne_bind`).  The argument:
--   1. For `u ≠ 0` and non-critical `j`, the `j`-block `∑_b u_b • A.tensor j b` of
--      `Mvec (critOne c) s A u` is exactly uniform on `coordSubspace (E'_j ×ˢ E'_j)`
--      (`uniformAdvice_prob_comb_mem`).  No pseudorandomness estimate is involved.
--   2. The `j`-block of `𝒩(ℰ,𝒰)` is the subspace `N (E_j) ⊔ tensorSquare (U_j ⊓ 𝔽₂^{E_j})`, so
--      the block lands in it with probability `2^{-codim}`.  Over `𝔽₂` the symmetrised tensor of
--      a basis vector with itself vanishes, so `dim 𝒩₂(E_j) ≤ |E_j|² - |E_j|`, and the
--      codimension is at least `|E_j| - k - ℓ₂² = 2k - ℓ₂²` (`finrank_noiseBlock_le`).
--   3. Off the critical index Definition 6.8 does not thin, so `|E'_j| = |E_j| = 3k`
--      (`Tripled.card_carrier`).
--   4. Union-bound over all `2^{2ℓ₁}` vectors `u`: every element of `L'` is `Mvec(𝒜,u)` for some
--      `u`, so an escape forces `Mvec(𝒜,u) ∈ 𝒩(ℰ,𝒰)` for some `u ≠ 0`
--      (`exists_ne_zero_Mvec_mem_packetN`).
--
-- The union bound is over the `u`'s, not over a basis of functionals cutting out `𝒩`: the event
-- `Mvec ∈ 𝒩` is a conjunction of linear conditions, which a union bound cannot make small, while
-- exact uniformity gives the whole conjunction at once.
--
-- `(1/2)^s` is far weaker than the `2^{-Ω(k²)}` this yields, and is what Lemma 6.31 uses:
-- `s = 3ℓ₁` and `ℓ₁ ≥ C q₀^C` put it far below `δ ≥ 2^{-q₀/C}`.  The two hypotheses are what
-- Table 1 supplies (`noiseEscapeProb_le_of_cond39`).
/-- **The exceptional set of condition (‡) is small**: if `t ≥ 2` and
`2ℓ₁ + s + ℓ₂² ≤ 2k`, then `noiseEscapeProb ≤ (1/2)^s`.  `Hardness.FourToOne.Inner.NoiseAdviceGap`
shows the set is nonempty, so this cannot be improved to `0`.  The proof gives the rate
`2^{-(2k - ℓ₂²) + 2ℓ₁}`; `(1/2)^s` is the weaker form Lemma 6.31 uses.

Both hypotheses follow from Table 1 (`noiseEscapeProb_le_of_cond39`).  `t ≥ 2` is needed because
the estimate reads a *non-critical* block, and there is one only when `t ≥ 2`. -/
theorem noiseEscapeProb_le (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s : ℕ) (hℓ₁ : 1 ≤ ℓ₁) (β : NNReal)
    (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] (ht : 2 ≤ t)
    (hpar : 2 * ℓ₁ + s + ℓ₂ * ℓ₂ ≤ 2 * k) :
    noiseEscapeProb H k ℓ₁ ℓ₂ t s hℓ₁ β hβ ≤ (1 / 2 : ℝ) ^ s := by
  classical
  rw [noiseEscapeProb, game3UnfoldedQuestions]
  refine prob_bind_le_of_support _ _ _ (fun Es _ => ?_)
  refine prob_bind_le_of_support _ _ _ (fun w hw => ?_)
  rw [FDist.prob_map_preimage]
  -- a non-critical index exists because `t ≥ 2`
  obtain ⟨j, hj⟩ : ∃ j : Fin t, j ≠ w.1 := by
    obtain ⟨a, b, hab⟩ : ∃ a b : Fin t, a ≠ b := by
      refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
      simp [Fin.ext_iff]
    by_cases hA : a = w.1
    · exact ⟨b, fun h => hab (hA.trans h.symm)⟩
    · exact ⟨a, hA⟩
  obtain ⟨hE', hU⟩ := support_innerJoint (fun j => tripledOf (Es j)) hβ ℓ₂ hw
  obtain ⟨A₀, hA₀⟩ := hU j
  set E : Tripled (VertexIndex V k) := tripledOf (Es j) with hE
  set W : Submodule (ZMod 2) (F2Vec (VertexIndex V k × VertexIndex V k)) :=
    N E ⊔ tensorSquare ((packetOf Es w.2.1).sub j) with hW
  set n : ℕ := E.carrier.card with hn
  set d : ℕ := (n * n - n) + E.numTriples + ℓ₂ * ℓ₂ with hd
  -- the dimension of the noise block
  have hWd : Module.finrank (ZMod 2) W ≤ d := by
    refine finrank_noiseBlock_le E (A := A₀) ?_
    exact le_trans inf_le_left hA₀
  -- the per-`u` estimate
  have hper : ∀ u : F2Vec (Fin (2 * ℓ₁)),
      (uniformAdvice (ι := VertexIndex V k) (t := t) (ℓ := 2 * ℓ₁)
          (q := advLength (2 * ℓ₁) s) (critOne w.1) w.2.2.1).prob
        (fun A => u ≠ 0 ∧ (∑ b : Fin (2 * ℓ₁), u b • A.tensor j b) ∈ W)
        ≤ (2 : ℝ) ^ d / (2 : ℝ) ^ (n * n) := by
    intro u
    by_cases hu : u = 0
    · have hzero : (uniformAdvice (ι := VertexIndex V k) (t := t) (ℓ := 2 * ℓ₁)
          (q := advLength (2 * ℓ₁) s) (critOne w.1) w.2.2.1).prob
          (fun A => u ≠ 0 ∧ (∑ b : Fin (2 * ℓ₁), u b • A.tensor j b) ∈ W) = 0 :=
        FourToOne.Middle.prob_eq_zero' _ _ _ (fun _ h => h.1 hu)
      rw [hzero]
      positivity
    · have heq := uniformAdvice_prob_comb_mem (ι := VertexIndex V k) (q := advLength (2 * ℓ₁) s)
        w.1 w.2.2.1 hj hu W
      have hcongr : (uniformAdvice (ι := VertexIndex V k) (t := t) (ℓ := 2 * ℓ₁)
          (q := advLength (2 * ℓ₁) s) (critOne w.1) w.2.2.1).prob
          (fun A => u ≠ 0 ∧ (∑ b : Fin (2 * ℓ₁), u b • A.tensor j b) ∈ W)
          = (uniformAdvice (ι := VertexIndex V k) (t := t) (ℓ := 2 * ℓ₁)
          (q := advLength (2 * ℓ₁) s) (critOne w.1) w.2.2.1).prob
          (fun A => (∑ b : Fin (2 * ℓ₁), u b • A.tensor j b) ∈ W) :=
        FourToOne.Middle.prob_congr' _ _ _ _ _ (fun A => ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩)
      rw [hcongr, heq, hE' j hj]
      have hcard : ((tripledOf (Es j)).carrier ×ˢ (tripledOf (Es j)).carrier).card = n * n := by
        rw [Finset.card_product]
      rw [← hcard]
      exact FourToOne.Middle.uniformCoord_prob_mem_le _ W d hWd
  -- the union bound over the `u`'s
  have hunion : (uniformAdvice (ι := VertexIndex V k) (t := t) (ℓ := 2 * ℓ₁)
      (q := advLength (2 * ℓ₁) s) (critOne w.1) w.2.2.1).prob
      (fun A => noiseEscapes
        ((w.2.2.1, w.2.2.2, sigmaSub w.1 ℓ₁ s (ℓ₁ + 1) (by omega) A),
          (Es, w.2.1, sigmaSub w.1 ℓ₁ s ℓ₁ (by omega) A)))
      ≤ ∑ _u : F2Vec (Fin (2 * ℓ₁)), (2 : ℝ) ^ d / (2 : ℝ) ^ (n * n) := by
    refine le_trans (FDist.prob_mono _ (F := fun A => ∃ u : F2Vec (Fin (2 * ℓ₁)),
        u ≠ 0 ∧ (∑ b : Fin (2 * ℓ₁), u b • A.tensor j b) ∈ W) (fun A hA => ?_)) ?_
    · obtain ⟨u, hu, hmem⟩ := exists_ne_zero_Mvec_mem_packetN hℓ₁ Es w.2.1 w.2.2.1 w.2.2.2 w.1 A hA
      refine ⟨u, hu, ?_⟩
      have := blockProj_mem_of_mem_packetN (P := packetOf Es w.2.1) (j := j) hmem
      rwa [blockProj_Mvec (critOne w.1) s A u (by simpa using hj)] at this
    · exact le_trans (FDist.prob_exists_le_sum _ _) (Finset.sum_le_sum fun u _ => hper u)
  refine le_trans hunion ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcardu : (Fintype.card (F2Vec (Fin (2 * ℓ₁))) : ℝ) = (2 : ℝ) ^ (2 * ℓ₁) := by
    rw [Fintype.card_fun]
    simp
  rw [hcardu]
  refine two_pow_mul_div_le ?_
  have hn3 : n = 3 * k := by
    rw [hn, hE, Tripled.card_carrier, tripledOf_numTriples]
  have hk1 : 1 ≤ k := by
    have h1 : 2 * ℓ₁ ≤ 2 * k :=
      le_trans (le_trans (Nat.le_add_right (2 * ℓ₁) s) (Nat.le_add_right _ (ℓ₂ * ℓ₂))) hpar
    omega
  have hnn : n ≤ n * n := Nat.le_mul_of_pos_left n (by omega)
  have hdval : d = (n * n - n) + k + ℓ₂ * ℓ₂ := by rw [hd]; rfl
  rw [hdval]
  generalize n * n = X at hnn ⊢
  generalize ℓ₂ * ℓ₂ = Y at hpar ⊢
  omega

/-- **Table 1 discharges both hypotheses of `noiseEscapeProb_le`**, so under Condition 3.9 the
exceptional set has probability at most `(1/2)^s`: `t ≥ exp(Ck⁴)` gives `t ≥ 2`, and
`k ≥ exp(exp ℓ₂)` dwarfs `ℓ₂² + 5ℓ₁ ≤ 8ℓ₂² < exp(ℓ₂)` because `ℓ₁ ≤ q₂ ≤ ℓ₂` and `s = 3ℓ₁`. -/
theorem noiseEscapeProb_le_of_cond39 {C : ℝ} (P : Condition39 C) (H : Hypergraph3 V) [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)] :
    noiseEscapeProb H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos (betaNN P) (betaNN_le_one P)
      ≤ (1 / 2 : ℝ) ^ P.s := by
  refine noiseEscapeProb_le H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos (betaNN P) (betaNN_le_one P)
    ?_ ?_
  · -- `t ≥ exp(C k⁴) ≥ C k⁴ + 1 ≥ 2`
    have hk : (1 : ℝ) ≤ (P.k : ℝ) := P.one_le_k
    have hk4 : (1 : ℝ) ≤ (P.k : ℝ) ^ 4 := one_le_pow₀ hk
    have hx : (1 : ℝ) ≤ C * (P.k : ℝ) ^ 4 := by nlinarith [P.hC]
    have h2 : (2 : ℝ) ≤ Real.exp (C * (P.k : ℝ) ^ 4) :=
      le_trans (by linarith) (Real.add_one_le_exp (C * (P.k : ℝ) ^ 4))
    have : (2 : ℝ) ≤ (P.t : ℝ) := le_trans h2 P.t_ge
    exact_mod_cast this
  · -- `2ℓ₁ + s + ℓ₂² = 5ℓ₁ + ℓ₂² ≤ 8ℓ₂² < exp(ℓ₂) ≤ exp(exp ℓ₂) ≤ k ≤ 2k`
    have hl : (P.ell₁ : ℝ) ≤ (P.ell₂ : ℝ) := le_trans P.ell₁_le_q₂ P.q₂_le_ell₂
    have hthou : (1000 : ℝ) ≤ (P.ell₂ : ℝ) := Condition39.thousand_le_ell₂ P
    have hexp : 8 * (P.ell₂ : ℝ) ^ 2 < Real.exp (P.ell₂ : ℝ) := eight_sq_lt_exp hthou
    have hmono : Real.exp (P.ell₂ : ℝ) ≤ Real.exp (Real.exp (P.ell₂ : ℝ)) :=
      Real.exp_le_exp.2 (by linarith [Real.add_one_le_exp (P.ell₂ : ℝ)])
    have hk : Real.exp (Real.exp (P.ell₂ : ℝ)) ≤ (P.k : ℝ) := Condition39.exp_exp_le_k P
    have hs : (P.s : ℝ) = 3 * (P.ell₁ : ℝ) := by
      rw [P.s_eq]; push_cast; ring
    have hreal : (2 * (P.ell₁ : ℝ) + (P.s : ℝ) + (P.ell₂ : ℝ) * (P.ell₂ : ℝ))
        ≤ 2 * (P.k : ℝ) := by
      rw [hs]
      nlinarith
    exact_mod_cast hreal

/-! ### The value transfer between the folded and unfolded games -/

/-- `FDist.prob_or_le_add'` with the `Decidable` instances explicit.  The instance-implicit form
is unusable on the acceptance predicates below: synthesising `DecidablePred` for a membership in a
`Submodule.span` sends `whnf` past its heartbeat limit (the same trap as
`Hardness.FourToOne.Middle.prob_congr'`). -/
theorem prob_or_le_add'' {α : Type*} [Fintype α] (μ : FDist α) (P Q : α → Prop)
    (iP : DecidablePred P) (iQ : DecidablePred Q) (iPQ : DecidablePred fun a => P a ∨ Q a) :
    @FDist.prob α _ μ (fun a => P a ∨ Q a) iPQ
      ≤ @FDist.prob α _ μ P iP + @FDist.prob α _ μ Q iQ :=
  @FDist.prob_or_le_add' α _ μ P Q iP iQ iPQ

/-- The union bound in the shape the value transfer uses it: an event implied by the disjunction
of two others.  Stated with abstract `α` and explicit instances so that the application below
never has to unify two `Fintype (BobQ3 × AliceQ3)` instance terms. -/
theorem prob_le_add_of_imp {α : Type*} [Fintype α] (μ : FDist α) (E F G : α → Prop)
    (iE : DecidablePred E) (iF : DecidablePred F) (iG : DecidablePred G)
    (h : ∀ a, E a → F a ∨ G a) :
    @FDist.prob α _ μ E iE ≤ @FDist.prob α _ μ F iF + @FDist.prob α _ μ G iG :=
  le_trans
    (FourToOne.Middle.prob_mono' μ E (fun a => F a ∨ G a) iE (Classical.decPred _) h)
    (prob_or_le_add'' μ F G iF iG (Classical.decPred _))

/-- Folding Alice's question does not move the verifier's comparison space: `checkSpace` reads
Alice's *space*, which is idempotent under the fold. -/
@[simp] theorem checkSpace_foldAlice {H : Hypergraph3 V} {k t : ℕ} (x : BobQ3 V k t)
    (y : AliceQ3 H k t) : checkSpace x (foldAlice y) = checkSpace x y := by
  rw [checkSpace, checkSpace, foldAlice_snd_fst, aliceSpace_foldAlice]

/-- **Off the exceptional set the folded verifier accepts whatever Definition 6.29's does**, at
the same pair of answers.  On it the folded comparison space is strictly larger, which is exactly
`noiseEscapes`. -/
theorem accept_game3_of_accept_game3Unfolded (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s : ℕ) (hℓ₁ : 1 ≤ ℓ₁)
    (β : NNReal) (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] (x : BobQ3 V k t)
    (y : AliceQ3 H k t) (a b : PacketVec V k t)
    (h : (game3Unfolded H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).accept x y a b)
    (hesc : ¬ noiseEscapes (x, y)) :
    (game3 H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).accept x (foldAlice y) a b := by
  refine ⟨h.1, fun z hz => h.2 z ?_⟩
  rw [checkSpace_foldAlice] at hz
  exact not_not.1 hesc hz

/-- **The folded verifier is at least as strict as Definition 6.29's**, at the same pair of
answers, on the support of the unfolded question law (where `L ≤ L'`). -/
theorem accept_game3Unfolded_of_accept_game3 (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s : ℕ) (hℓ₁ : 1 ≤ ℓ₁)
    (β : NNReal) (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] (x : BobQ3 V k t)
    (y : AliceQ3 H k t) (a b : PacketVec V k t) (hL : y.2.2 ≤ x.2.2)
    (h : (game3 H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).accept x (foldAlice y) a b) :
    (game3Unfolded H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).accept x y a b := by
  refine ⟨h.1, fun z hz => h.2 z ?_⟩
  rw [checkSpace_foldAlice]
  exact trueCheckSpace_le_checkSpace x y le_sup_left hL hz

/-- On the support of the unfolded question law Alice's `L = σ(𝒜_{[ℓ₁]})` sits inside Bob's
`L' = σ(𝒜_{[ℓ₁+1]})` (Proposition 6.17, `sigmaSub_mono`). -/
theorem le_of_support_game3UnfoldedQuestions (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s : ℕ) (hℓ₁ : 1 ≤ ℓ₁)
    (β : NNReal) (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)]
    {p : BobQ3 V k t × AliceQ3 H k t}
    (hp : (game3UnfoldedQuestions H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).p p ≠ 0) : p.2.2.2 ≤ p.1.2.2 := by
  classical
  rw [game3UnfoldedQuestions] at hp
  obtain ⟨Es, -, hp⟩ := exists_of_bind_p_ne_zero hp
  obtain ⟨w, -, hp⟩ := exists_of_bind_p_ne_zero hp
  obtain ⟨A, -, hA⟩ := exists_of_map_p_ne_zero hp
  have h1 : p.2.2.2 = sigmaSub w.1 ℓ₁ s ℓ₁ (by omega) A := by rw [← hA]
  have h2 : p.1.2.2 = sigmaSub w.1 ℓ₁ s (ℓ₁ + 1) (by omega) A := by rw [← hA]
  rw [h1, h2]
  exact sigmaSub_mono w.1 ℓ₁ s ℓ₁ (ℓ₁ + 1) (by omega) _ _ A

/-- **The per-strategy soundness transfer.**  For a strategy whose Alice half factors through the
fold (which is what Definition 6.29's own Alice question supplies), the unfolded winning
probability is the folded one up to the exceptional set. -/
theorem winProb_game3Unfolded_le_winProb_game3_add (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s : ℕ)
    (hℓ₁ : 1 ≤ ℓ₁) (β : NNReal) (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)]
    (σ : Strategy (BobQ3 V k t) (AliceQ3 H k t) (PacketVec V k t) (PacketVec V k t)) :
    (game3Unfolded H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).winProb (σ.1, fun y => σ.2 (foldAlice y))
      ≤ (game3 H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).winProb σ
        + noiseEscapeProb H k ℓ₁ ℓ₂ t s hℓ₁ β hβ := by
  classical
  have hfolded : (game3 H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).winProb σ
      = (game3UnfoldedQuestions H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).prob (fun p =>
          (game3 H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).accept p.1 (foldAlice p.2) (σ.1 p.1)
            (σ.2 (foldAlice p.2))) := by
    rw [Games.Game.winProb, game3, game3Questions, FDist.prob_map_preimage]
    rfl
  rw [Games.Game.winProb, hfolded, noiseEscapeProb]
  refine prob_le_add_of_imp _ _ _ _ _ _ _ (fun p hp => ?_)
  by_cases hesc : noiseEscapes p
  · exact Or.inr hesc
  · exact Or.inl (accept_game3_of_accept_game3Unfolded H k ℓ₁ ℓ₂ t s hℓ₁ β hβ _ _ _ _ hp hesc)

/-- **The cost of the folded verifier, under Condition 3.9.**  A strategy played against the
folded verifier loses at most `(1/2)^s = 2^{-3ℓ₁}` of its unfolded winning probability, and the
true rate is `2^{-(2k-ℓ₂²)+2ℓ₁}`, far below `δ ≥ 2^{-q₀/C}`. -/
theorem winProb_game3Unfolded_le_winProb_game3_add_of_cond39 {C : ℝ} (P : Condition39 C)
    (H : Hypergraph3 V) [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (σ : Strategy (BobQ3 V P.k P.t) (AliceQ3 H P.k P.t) (PacketVec V P.k P.t)
      (PacketVec V P.k P.t)) :
    (game3Unfolded H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos (betaNN P) (betaNN_le_one P)).winProb
        (σ.1, fun y => σ.2 (foldAlice y))
      ≤ (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos (betaNN P) (betaNN_le_one P)).winProb σ
        + (1 / 2 : ℝ) ^ P.s := by
  refine le_trans (winProb_game3Unfolded_le_winProb_game3_add H P.k P.ell₁ P.ell₂ P.t P.s
    P.ell₁_pos (betaNN P) (betaNN_le_one P) σ) ?_
  have := noiseEscapeProb_le_of_cond39 P H
  linarith

/-- **The folded game's value never exceeds Definition 6.29's**, unconditionally: the folded
verifier is the stricter one and the folded Alice is the less informed one, so both effects point
the same way.  This is the direction that *does* follow from `trueCheckSpace_le_checkSpace`; the
converse is `value_game3Unfolded_le_value_game3_add`, whose TODO explains what is missing. -/
theorem value_game3_le_value_game3Unfolded (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s : ℕ) (hℓ₁ : 1 ≤ ℓ₁)
    (β : NNReal) (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] :
    (game3 H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).value ≤ (game3Unfolded H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).value := by
  classical
  refine Games.Game.value_le_of_forall_strategy _ (fun σ => ?_)
  refine le_trans ?_
    (Game.strategyValue_le_value _ ((σ.1, fun y => σ.2 (foldAlice y)) :
      Strategy (BobQ3 V k t) (AliceQ3 H k t) (PacketVec V k t) (PacketVec V k t)))
  have hfolded : (game3 H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).winProb σ
      = (game3UnfoldedQuestions H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).prob (fun p =>
          (game3 H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).accept p.1 (foldAlice p.2) (σ.1 p.1)
            (σ.2 (foldAlice p.2))) := by
    rw [Games.Game.winProb, game3, game3Questions, FDist.prob_map_preimage]
    rfl
  rw [hfolded, Games.Game.winProb]
  refine FDist.prob_mono_of_support _ (fun p hp hacc => ?_)
  exact accept_game3Unfolded_of_accept_game3 H k ℓ₁ ℓ₂ t s hℓ₁ β hβ _ _ _ _
    (le_of_support_game3UnfoldedQuestions H k ℓ₁ ℓ₂ t s hℓ₁ β hβ hp) hacc

-- TODO(section67-R2): the value transfer from the folded game `game3` to `game3Unfolded`.
--
-- The per-strategy half is proved above (`winProb_game3Unfolded_le_winProb_game3_add`): off
-- `noiseEscapes` the two acceptance predicates agree at the same pair of answers
-- (`accept_game3_of_accept_game3Unfolded`), and the exceptional set is `noiseEscapeProb_le`.  So
-- for every strategy whose Alice half factors through `foldAlice` the transfer holds with the
-- exceptional term.
--
-- The step from there to the values is missing, and the exceptional-set bound cannot supply it.
-- `foldAlice` is not injective on the support: moving one non-critical advice tensor by an element
-- of `𝒩(E_j)` changes `L = σ(𝒜_{[ℓ₁]})` but not `L + 𝒩(ℰ,𝒰)` (the mechanism of
-- `sigmaSub_symTensor_gap` in `Hardness.FourToOne.Inner.NoiseAdviceGap`), while it does change
-- Bob's `L' = σ(𝒜_{[ℓ₁+1]})`.  An unfolded Alice may therefore answer differently at two unfolded
-- questions with the same folded question and different Bob questions, and no single folded
-- answer reproduces both.  That is an information gap, not a verifier error, and
-- `noiseEscapeProb` bounds only the latter.  What would close it is a proof that the unfolded
-- value is attained at a strategy factoring through `foldAlice`; that is a statement about the
-- conditional law of Bob's question given the folded question, not about `𝒩`.
--
-- The hardness argument does not use this lemma: completeness
-- (`value_game3_eq_one_of_twoColorable`), the 4-to-1 count
-- (`Hardness.FourToOne.Inner.CorrectedGame`) and Lemma 6.31
-- (`Hardness.FourToOne.Inner.Strategy.Soundness`) are stated for the folded question law of
-- `game3`, which is Definition 6.29 as printed (Alice's question is `(ℰ, 𝒰, L + 𝒩(ℰ,𝒰))`), while
-- `game3Unfolded` is Notation 6.34's unfolded reading.  `value_game3_le_value_game3Unfolded` above
-- is the converse inequality.
section Counting

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W]

/-- The functionals on `B` that vanish on a subspace `S ≤ B` form a space of dimension
`dim B - dim S`: restriction along the inclusion `S ↪ B` is surjective, so rank-nullity applies. -/
theorem finrank_ker_dualMap_inclusion {S B : Submodule (ZMod 2) W} (hSB : S ≤ B) :
    Module.finrank (ZMod 2) (LinearMap.ker (Submodule.inclusion hSB).dualMap)
      = Module.finrank (ZMod 2) B - Module.finrank (ZMod 2) S := by
  have hinj : Function.Injective (Submodule.inclusion hSB) := Submodule.inclusion_injective hSB
  have h1 := LinearMap.finrank_range_add_finrank_ker (Submodule.inclusion hSB).dualMap
  have h2 : LinearMap.range (Submodule.inclusion hSB).dualMap = ⊤ :=
    LinearMap.range_eq_top.2 (LinearMap.dualMap_surjective_of_injective hinj)
  rw [h2, finrank_top, Subspace.dual_finrank_eq, Subspace.dual_finrank_eq] at h1
  have hle : Module.finrank (ZMod 2) S ≤ Module.finrank (ZMod 2) B := Submodule.finrank_mono hSB
  omega

/-- A finite-dimensional `𝔽₂`-space has `2^{dim}` elements. -/
theorem natCard_eq_two_pow_finrank {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [Module.Finite (ZMod 2) M] : Nat.card M = 2 ^ Module.finrank (ZMod 2) M := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := M)]
  congr 1
  rw [Nat.card_eq_fintype_card, ZMod.card]

/-- Every linear functional on a subspace `S ≤ B` extends to `B`. -/
theorem exists_comp_inclusion_eq {S B : Submodule (ZMod 2) W} (hSB : S ≤ B)
    (h : ↥S →ₗ[ZMod 2] ZMod 2) :
    ∃ g : ↥B →ₗ[ZMod 2] ZMod 2, g.comp (Submodule.inclusion hSB) = h :=
  LinearMap.dualMap_surjective_of_injective (Submodule.inclusion_injective hSB) h

/-- **The extension count.**  For `S ≤ B` and a linear functional `h` on `S`, the linear
functionals on `B` restricting to `h` form a coset of `{g : B* | g|_S = 0}`, so there are exactly
`2^{dim B - dim S}` of them.

The count is *exact*, which is what makes the discussion of the "at most 4-to-1" property of
Definition 6.29 a genuine obstruction rather than a lost inequality. -/
theorem card_extensions_eq {S B : Submodule (ZMod 2) W} (hSB : S ≤ B)
    (h : ↥S →ₗ[ZMod 2] ZMod 2) :
    Nat.card {g : ↥B →ₗ[ZMod 2] ZMod 2 // g.comp (Submodule.inclusion hSB) = h}
      = 2 ^ (Module.finrank (ZMod 2) B - Module.finrank (ZMod 2) S) := by
  classical
  obtain ⟨g₀, hg₀⟩ := exists_comp_inclusion_eq hSB h
  have e : {g : ↥B →ₗ[ZMod 2] ZMod 2 // g.comp (Submodule.inclusion hSB) = h}
      ≃ ↥(LinearMap.ker (Submodule.inclusion hSB).dualMap) := by
    refine
      { toFun := fun g => ⟨g.1 - g₀, ?_⟩
        invFun := fun k => ⟨k.1 + g₀, ?_⟩
        left_inv := fun g => ?_
        right_inv := fun k => ?_ }
    · rw [LinearMap.mem_ker]
      show (g.1 - g₀).comp (Submodule.inclusion hSB) = 0
      rw [LinearMap.sub_comp, g.2, hg₀, sub_self]
    · show (k.1 + g₀).comp (Submodule.inclusion hSB) = h
      have hk : k.1.comp (Submodule.inclusion hSB) = 0 := LinearMap.mem_ker.1 k.2
      rw [LinearMap.add_comp, hk, hg₀, zero_add]
    · exact Subtype.ext (by simp)
    · exact Subtype.ext (by simp)
  rw [Nat.card_congr e, natCard_eq_two_pow_finrank, finrank_ker_dualMap_inclusion hSB]

theorem card_extensions_le {S B : Submodule (ZMod 2) W} (hSB : S ≤ B)
    (h : ↥S →ₗ[ZMod 2] ZMod 2) :
    Nat.card {g : ↥B →ₗ[ZMod 2] ZMod 2 // g.comp (Submodule.inclusion hSB) = h}
      ≤ 2 ^ (Module.finrank (ZMod 2) B - Module.finrank (ZMod 2) S) :=
  le_of_eq (card_extensions_eq hSB h)

end Counting

/-- **The exact count of Bob answers in Definition 6.29.**  Fix Bob's question `x`, a comparison
space `S ≤ L' + ⊕𝒰'` and an Alice answer `b`.  The Bob answers of Definition 6.29 (linear
functionals `g` on `L' + ⊕𝒰'`) that agree with `f = funOfCoeff b` on `S` are exactly
`2^{dim(L'+⊕𝒰') - dim S}` in number.  In Definition 6.29, `S = L + ⊕𝒰`.

This is the exact form of the paper's "at most 4-to-1" claim; see the section docstring for why
the exponent is not `2`.  Because the count is exact, `dim B ≤ dim S + 2` is not merely sufficient
for the claim, it is necessary. -/
theorem card_bobFunctionals_eq {k t : ℕ} (x : BobQ3 V k t)
    {S : Submodule (ZMod 2) (PacketVec V k t)} (hS : S ≤ bobSpace x) (b : PacketVec V k t) :
    Nat.card {g : ↥(bobSpace x) →ₗ[ZMod 2] ZMod 2 //
        g.comp (Submodule.inclusion hS) = (funOfCoeff b).domRestrict (S)}
      = 2 ^ (Module.finrank (ZMod 2) (bobSpace x)
          - Module.finrank (ZMod 2) (S)) :=
  card_extensions_eq hS _

/-- `card_bobFunctionals_eq` as an upper bound. -/
theorem card_bobFunctionals_le {k t : ℕ} (x : BobQ3 V k t)
    {S : Submodule (ZMod 2) (PacketVec V k t)} (hS : S ≤ bobSpace x) (b : PacketVec V k t) :
    Nat.card {g : ↥(bobSpace x) →ₗ[ZMod 2] ZMod 2 //
        g.comp (Submodule.inclusion hS) = (funOfCoeff b).domRestrict (S)}
      ≤ 2 ^ (Module.finrank (ZMod 2) (bobSpace x)
          - Module.finrank (ZMod 2) (S)) :=
  card_extensions_le hS _

/-- The verifier's acceptance condition, read on Bob's alphabet: a functional `g` on Bob's space
agrees with Alice's answer on `L + ⊕𝒰` exactly when it lies in the fibre counted by
`card_bobFunctionals_le`. -/
theorem comp_inclusion_eq_iff {k t : ℕ} {x : BobQ3 V k t}
    {S : Submodule (ZMod 2) (PacketVec V k t)} (hS : S ≤ bobSpace x) (b : PacketVec V k t)
    (g : ↥(bobSpace x) →ₗ[ZMod 2] ZMod 2) :
    g.comp (Submodule.inclusion hS) = (funOfCoeff b).domRestrict (S)
      ↔ ∀ z (hz : z ∈ S), g ⟨z, hS hz⟩ = funOfCoeff b z := by
  constructor
  · intro h z hz
    exact congrArg (fun φ => φ ⟨z, hz⟩) h
  · intro h
    exact LinearMap.ext fun z => h (z : PacketVec V k t) z.2

/-- **"At most 4-to-1", under the dimension hypothesis the paper's argument would need.**  If
Bob's space `L' + ⊕𝒰'` has at most two more dimensions than the comparison space `L + ⊕𝒰`, then at
most `4` Bob answers are consistent with any Alice answer.

The hypothesis `hdim` is exactly what TR26-179 asserts after Definition 6.29 and does *not* prove:
see the section docstring and `finrank_tensorSquare_gap`. -/
theorem card_bobFunctionals_le_four {k t : ℕ} (x : BobQ3 V k t)
    {S : Submodule (ZMod 2) (PacketVec V k t)} (hS : S ≤ bobSpace x) (b : PacketVec V k t)
    (hdim : Module.finrank (ZMod 2) (bobSpace x)
      ≤ Module.finrank (ZMod 2) (S) + 2) :
    Nat.card {g : ↥(bobSpace x) →ₗ[ZMod 2] ZMod 2 //
        g.comp (Submodule.inclusion hS) = (funOfCoeff b).domRestrict (S)} ≤ 4 := by
  refine le_trans (card_bobFunctionals_le x hS b) ?_
  have hexp : Module.finrank (ZMod 2) (bobSpace x)
      - Module.finrank (ZMod 2) (S) ≤ 2 := by omega
  calc (2 : ℕ) ^ (Module.finrank (ZMod 2) (bobSpace x)
        - Module.finrank (ZMod 2) (S))
      ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hexp
    _ = 4 := by norm_num

/-- Every accepted Bob answer of `game3` restricts, on Bob's space, to a member of the fibre
counted by `card_bobFunctionals_le`.  Together with that lemma this says: at most
`2^{dim(L'+⊕𝒰') - dim(L+⊕𝒰)}` *distinct Bob answers in the sense of Definition 6.29* are accepted,
however many ambient coefficient vectors represent them. -/
theorem comp_inclusion_domRestrict_of_accept {H : Hypergraph3 V} {k ℓ₁ ℓ₂ t s : ℕ}
    {hℓ₁ : 1 ≤ ℓ₁} {β : NNReal} {hβ : β ≤ 1} [NeZero t] [Nonempty (EdgeChoice H k)]
    {x : BobQ3 V k t} {y : AliceQ3 H k t} (hS : checkSpace x y ≤ bobSpace x)
    {a b : PacketVec V k t} (h : (game3 H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).accept x y a b) :
    ((funOfCoeff a).domRestrict (bobSpace x)).comp (Submodule.inclusion hS)
      = (funOfCoeff b).domRestrict (checkSpace x y) :=
  (comp_inclusion_eq_iff hS b _).2 fun z hz => h.2 z hz

/-! ### The dimension step of the paper's argument is false

The following is a counterexample to "`U ⊆ U'` of codimension one implies `U ⊗ U ⊆ U' ⊗ U'` of
codimension one", the step the "at most 4-to-1" claim rests on. -/

/-- The coordinate vectors span the ambient space `𝔽₂^κ`. -/
theorem top_le_span_range_stdBasis {κ : Type*} [Fintype κ] [DecidableEq κ] :
    (⊤ : Submodule (ZMod 2) (F2Vec κ))
      ≤ Submodule.span (ZMod 2) (Set.range (stdBasis : κ → F2Vec κ)) := by
  intro x _
  have hx : x = ∑ b : κ, x b • stdBasis b := by
    funext b
    rw [Finset.sum_apply, Finset.sum_eq_single b]
    · simp [stdBasis]
    · intro c _ hc; simp [stdBasis, Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [hx]
  exact Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)

/-- The tensor square of the whole space is the whole tensor space. -/
theorem tensorSquare_top {κ : Type*} [Fintype κ] [DecidableEq κ] :
    tensorSquare (⊤ : Submodule (ZMod 2) (F2Vec κ)) = ⊤ := by
  refine le_antisymm le_top (le_trans top_le_span_range_stdBasis (Submodule.span_le.2 ?_))
  rintro _ ⟨p, rfl⟩
  obtain ⟨u, v⟩ := p
  show (stdBasis (u, v) : F2Vec (κ × κ)) ∈ tensorSquare (⊤ : Submodule (ZMod 2) (F2Vec κ))
  rw [stdBasis, ← tensorOf_stdBasis u v]
  exact tensorOf_mem_tensorSquare Submodule.mem_top Submodule.mem_top

/-- **The linear-algebra step of the "at most 4-to-1" argument of TR26-179 is false.**  Adding one
dimension to `U` adds `2 dim U + 1` dimensions to the tensor square `U ⊗ U` of Definition 6.4, not
one.  Concretely, for `U = 𝔽₂·e₀ ⊆ 𝔽₂²` and `U' = 𝔽₂²` we have `dim U' = dim U + 1`, while
`dim(U ⊗ U) = 1` and `dim(U' ⊗ U') = 4`.

This is what makes the count of `card_bobFunctionals_le` — and not `4` — the true number of Bob
answers consistent with an Alice answer in Definition 6.29: there `U'_c = U_c + span(x)` with
`dim U_c = ℓ₂`, so `⊕𝒰'` exceeds `⊕𝒰` by `2ℓ₂ + 1` dimensions. -/
theorem finrank_tensorSquare_gap :
    ∃ U U' : Submodule (ZMod 2) (F2Vec (Fin 2)),
      U ≤ U' ∧ Module.finrank (ZMod 2) U' = Module.finrank (ZMod 2) U + 1 ∧
        Module.finrank (ZMod 2) (tensorSquare U) + 2
          < Module.finrank (ZMod 2) (tensorSquare U') := by
  classical
  refine ⟨coordSubspace ({0} : Finset (Fin 2)), ⊤, le_top, ?_, ?_⟩
  · rw [finrank_top, finrank_coordSubspace, Module.finrank_fintype_fun_eq_card]
    simp
  · have hU : Module.finrank (ZMod 2) (tensorSquare (coordSubspace ({0} : Finset (Fin 2)))) ≤ 1 := by
      have hle : tensorSquare (coordSubspace ({0} : Finset (Fin 2)))
          ≤ coordSubspace (({0} : Finset (Fin 2)) ×ˢ ({0} : Finset (Fin 2))) := by
        rw [tensorSquare, Submodule.span_le]
        rintro z ⟨a, ha, b, hb, rfl⟩
        exact tensorOf_mem_coordSubspace ha hb
      calc Module.finrank (ZMod 2) (tensorSquare (coordSubspace ({0} : Finset (Fin 2))))
          ≤ Module.finrank (ZMod 2)
              (coordSubspace (({0} : Finset (Fin 2)) ×ˢ ({0} : Finset (Fin 2)))) :=
            Submodule.finrank_mono hle
        _ = 1 := by rw [finrank_coordSubspace]; simp
    have hU' : Module.finrank (ZMod 2)
        (tensorSquare (⊤ : Submodule (ZMod 2) (F2Vec (Fin 2)))) = 4 := by
      rw [tensorSquare_top, finrank_top, Module.finrank_fintype_fun_eq_card]
      simp
    omega

/-! The paper's further claim that the game can be converted into an exactly 4-to-1 game with the
same value is refuted in `Hardness.FourToOne.Inner.Game3ConversionAudit`. -/

/-! ## Lemma 6.30: completeness of `Game3` -/

/-- The honest prover of Lemma 6.30 of TR26-179: the linear map
`f(z_1,…,z_t) = g̃(z_1) + ⋯ + g̃(z_t)` on `𝒱(ℰ)`, where `g̃(x ⊗ y) = g(x)g(y)` is the rank-one
symmetric NAE-satisfying form induced by a proper 2-colouring (Corollary 4.15, `colorMat`).  It is
carried, like every answer here, by its ambient coefficient vector. -/
def colorPacket (k t : ℕ) (χ : V → Bool) : PacketVec V k t :=
  packetVecOfMats fun _ : Fin t => colorMat k χ

/-- Lemma 6.30 of TR26-179: the honest prover's functional is SNR-satisfying (Definition 6.6) for
*every* tripled packet, which is why the same answer works at every question. -/
theorem snrSatisfying_colorPacket {H : Hypergraph3 V} {k t : ℕ} {χ : V → Bool}
    (hχ : IsColoring H χ) (Es : EdgeSeq H k t)
    (Us : Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k))) :
    SNRSatisfying (packetOf Es Us)
      ((funOfCoeff (colorPacket k t χ)).domRestrict (packetOf Es Us).packetN) := by
  refine snrSatisfying_packetVecOfMats Es Us _ (fun j => ?_) (fun j => ?_) (fun j => ?_)
  · rw [bilinOfMat_colorMat]
    exact isSymm_rankOneForm _
  · exact naeSatisfyingBilin_colorMat hχ (Es j)
  · exact bilinRankOn_colorMat_le_one k χ (Us j)

/-- **Lemma 6.30 (Game3 completeness) of TR26-179**: for a 2-colourable 3-uniform hypergraph `H`,
`val(Game3[H, k, ℓ₁, ℓ₂, t, s, β]) = 1`.

The paper's honest strategy: lift a proper 2-colouring `h` of `H` to `𝒱(H,k)`, let `g` be the
induced linear functional and `g̃(x ⊗ y) = g(x)g(y)` the induced rank-one symmetric NAE-satisfying
bilinear form (Corollary 4.15), and let `f(z_1,…,z_t) = g(z_1)+⋯+g(z_t)`; Alice answers with
`f|_{L+𝒩(ℰ,𝒰)}` and Bob with `f|_{L'+⊕𝒰'}`.  Both provers answer with (the restriction of) one and
the same global functional, so the verifier's comparison always succeeds, and the SNR condition
holds by `snrSatisfying_colorPacket`. -/
theorem value_game3_eq_one_of_twoColorable {H : Hypergraph3 V} {k ℓ₁ ℓ₂ t s : ℕ} (hℓ₁ : 1 ≤ ℓ₁)
    {β : NNReal} (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] (h2 : IsTwoColorable H) :
    (game3 H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).value = 1 := by
  classical
  obtain ⟨χ, hχ⟩ := h2
  refine le_antisymm (Games.Game.value_le_one _) ?_
  set σ : Strategy (BobQ3 V k t) (AliceQ3 H k t) (PacketVec V k t) (PacketVec V k t) :=
    (fun _ => colorPacket k t χ, fun _ => colorPacket k t χ) with hσ
  have hall : ∀ z : BobQ3 V k t × AliceQ3 H k t,
      (game3 H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).wins z.1 z.2 (σ.1 z.1) (σ.2 z.2) := by
    intro z
    exact ⟨snrSatisfying_colorPacket hχ z.2.1 z.2.2.1, fun _ _ => rfl⟩
  have hwin : (game3 H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).winProb σ = 1 := by
    unfold Games.Game.winProb
    rw [FDist.prob_congr _ (fun z => iff_of_true (hall z) trivial)]
    exact FDist.prob_true _
  rw [← hwin]
  exact Game.strategyValue_le_value _ σ

/-! ### Non-vacuity of the acceptance predicate

`value = 1` would be worthless if the verifier accepted everything.  It does not: the SNR condition
of Definition 6.6 pins the value of Alice's functional to `1` on each generator of `𝒩₁(E_j)`, so
the zero answer is always rejected (as soon as there is at least one block and one triple, i.e.
`t, k ≥ 1`). -/

/-- **Sanity check (non-vacuity), the core.**  The zero functional is never SNR-satisfying, because
the first clause of Definition 6.6 forces the value `1` on the generators of `𝒩₁(E_j)`. -/
theorem not_snrSatisfying_zero {H : Hypergraph3 V} {k t : ℕ} (hk : 0 < k) (ht : 0 < t)
    (Es : EdgeSeq H k t) (Us : Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k))) :
    ¬ SNRSatisfying (packetOf Es Us)
        ((funOfCoeff (0 : PacketVec V k t)).domRestrict (packetOf Es Us).packetN) := by
  intro hsnr
  have h := (hsnr.symNAE ⟨0, ht⟩).nae ⟨0, by simpa using hk⟩
  have hfz : funOfCoeff (0 : PacketVec V k t) = 0 := LinearMap.ext fun z => by simp
  have hzero : ∀ z : ↥((packetOf Es Us).packetN),
      (funOfCoeff (0 : PacketVec V k t)).domRestrict (packetOf Es Us).packetN z = 0 := by
    intro z
    rw [LinearMap.domRestrict_apply, hfz, LinearMap.zero_apply]
  rw [LinearMap.comp_apply, hzero] at h
  exact absurd h (by decide)

/-- **Sanity check (non-vacuity).**  `Game3`'s verifier rejects every answer pair in which Alice
answers zero, so its acceptance predicate is not `True`. -/
theorem not_accept_zero {H : Hypergraph3 V} {k ℓ₁ ℓ₂ t s : ℕ} (hℓ₁ : 1 ≤ ℓ₁) {β : NNReal}
    (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] (hk : 0 < k) (ht : 0 < t)
    (x : BobQ3 V k t) (y : AliceQ3 H k t) (a : PacketVec V k t) :
    ¬ (game3 H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).accept x y a 0 := fun h =>
  not_snrSatisfying_zero hk ht y.1 y.2.1 h.1

/-- **Sanity check (non-vacuity).**  The verifier's comparison clause bites: any pair of answers
disagreeing at a single point of `checkSpace x y` is rejected. -/
theorem not_accept_of_ne {H : Hypergraph3 V} {k ℓ₁ ℓ₂ t s : ℕ} (hℓ₁ : 1 ≤ ℓ₁) {β : NNReal}
    (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] (x : BobQ3 V k t) (y : AliceQ3 H k t)
    (a b : PacketVec V k t) {z : PacketVec V k t} (hz : z ∈ checkSpace x y)
    (hne : funOfCoeff a z ≠ funOfCoeff b z) :
    ¬ (game3 H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).accept x y a b := fun h => hne (h.2 z hz)

/-- **Sanity check (non-vacuity).**  The honest answer of Lemma 6.30 is not the zero vector — if it
were, `value_game3_eq_one_of_twoColorable` and `not_accept_zero` would contradict each other. -/
theorem colorPacket_ne_zero {H : Hypergraph3 V} {k t : ℕ} [Nonempty (EdgeChoice H k)]
    {χ : V → Bool} (hχ : IsColoring H χ) (hk : 0 < k) (ht : 0 < t) :
    colorPacket k t χ ≠ (0 : PacketVec V k t) := by
  intro h
  refine not_snrSatisfying_zero hk ht (fun _ => Classical.arbitrary (EdgeChoice H k))
    (fun _ => ⊥) ?_
  have hsnr := snrSatisfying_colorPacket (t := t) hχ
    (fun _ => Classical.arbitrary (EdgeChoice H k)) (fun _ => ⊥)
  rwa [h] at hsnr

/-! Lemma 6.31 is stated and proved by parameter cases in
`Hardness.FourToOne.Inner.Strategy.Soundness`, after the inner analysis. -/

end

end Hardness.FourToOne.Inner
