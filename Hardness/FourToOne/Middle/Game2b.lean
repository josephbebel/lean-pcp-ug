import Hardness.FourToOne.Middle.Game2a
import Hardness.FourToOne.Middle.Soundness
import Hardness.FourToOne.Middle.SmallCutoff

/-!
# Lazy parallel repetition: `Game2b` (TR26-179, Section 5.4)

This file formalizes Definition 5.20 and Lemmas 5.21 and 5.22 of TR26-179, "On the Hardness of
4-to-1 Games with Perfect Completeness".

`Game2b[H, k, ℓ₂, t, q₀, q₁, β]` is the *lazy* parallel repetition of
`Game2a[H, k, ℓ₂, q₁, 0, β]`: the players receive `t` blocks of challenges, exactly one of which
(at a uniformly random *critical index* `c`) is a `Game2a` challenge, while on every other
block both of them receive the same sampled Alice-challenge together with a uniformly random
advice list `A_j ∈ (𝔽₂^{E_j} ⊗ 𝔽₂^{E_j})^{q₀}`.

## Encoding decisions

* **The advice sequence `𝒜` is mixed-type** (`Advice2b` below is a `Sum`): at the
  critical index it is a `q₁`-tuple of vectors of `𝔽₂^{E'_c}` (coming from `𝒥_mid`), and at every
  other index a `q₀`-tuple of vectors of `𝔽₂^{E_j} ⊗ 𝔽₂^{E_j}`.  This is exactly the shape of the
  mixed-type advice `𝒜_J(ℰ', ℓ, s)` of Definition 6.13, which `Game2c` (Definition 6.27) uses,
  and is what makes Proposition 6.28 a comparison of like with like.  (The informal sentence "Alice
  does not know which one of the `t` blocks the real challenge lies on" is explicitly made under
  "ignoring the lists `A_j` for a moment"; with the lists present the type of `𝒜_c` does reveal
  `c`.  Nothing in Lemmas 5.21/5.22 depends on the anonymity.)
* **Tensors are matrices.**  `𝔽₂^{E_j} ⊗ 𝔽₂^{E_j}` is `F2Vec (ι × ι)` supported on
  `E_j ×ˢ E_j`, the realisation fixed in `Hardness.FourToOne.Inner.TripledPacket`; a uniform
  element of it is `uniformCoord (E_j ×ˢ E_j)`.
* **Sampling order.**  Definition 5.20 samples `E_j` for every `j ∈ [t]` and then uses `E_c` for
  the critical block.  Here the critical block's tripled set is drawn as its own independent
  uniform sample `E` (so that the critical block is literally a `Game2a` question) and the
  non-critical data is drawn at *every* index, the one at `c` being discarded.  Both moves only
  add or relabel independent samples, so the joint law of `(ℰ, 𝒜, 𝒰, ℰ', 𝒰')` is unchanged; the
  gain is that `game2bQuestions` is by construction a *planting* of `game2aQuestions`
  (`game2bQuestions_eq_bind_plant`), which is precisely the structure Lemma 5.22 exploits.
* **Critical/ghost-block vocabulary** matches `Hardness.FourToOne.Inner.innerJoint`
  (Definition 6.8): a uniform critical index `c`, `U'_j = U_j` off `c`, `E'_j = E_j` off `c`, and
  `U'_c = U_c + span(x)`.  There `Function.update` at the critical index is used for `𝒰'`;
  the same idiom is used here for all five sequences (`plantAlice`, `plantBob`).

## Contents

* `noncritBlock`, `plantAlice`, `plantBob`, `game2bQuestions`, `game2b` — Definition 5.20.
* `value_game2b_eq_one_of_twoColorable` — Lemma 5.21.
* `value_game2b_le_value_game2a` — the substantive half of Lemma 5.22, proved from
  `Games.Game.randomized_strategies_do_not_help`.
* `value_game2b_le_pow` — Lemma 5.22 as stated in the paper; it chains the above with Lemma 5.19
  (`value_game2a_le_pow`) and Remark 5.8.
* `value_game2b_le_sixteenth` — the variant with bound `2^{-q₂/16}` for `q₂ ≥ 840`.
-/

-- The question types of Definition 5.20 are five nested `Fin t → …` function spaces over a
-- `Sum`; the default instance-search size limit is not enough to build their `Fintype` instances.
set_option synthInstance.maxSize 4000

namespace Hardness.FourToOne.Middle

open scoped BigOperators Classical
open Probability Hardness.FourToOne.Outer Probability
open Games

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]

/-! ## Definition 5.20: questions -/

/-- The non-critical data of one block of Definition 5.20 of TR26-179: the advice list
`A_j ∈ (𝔽₂^{E_j} ⊗ 𝔽₂^{E_j})^{q₀}` and the subspace `U_j` (which is also `U'_j`). -/
abbrev NoncritBlock (V : Type*) [Fintype V] [LinearOrder V] (k q₀ : ℕ) : Type _ :=
  (Fin q₀ → F2Vec (VertexIndex V k × VertexIndex V k)) ×
    Submodule (ZMod 2) (F2Vec (VertexIndex V k))

/-- Step 3 of Definition 5.20 of TR26-179: for a non-critical index `j`, a uniformly random advice
list `A_j ∈ (𝔽₂^{E_j} ⊗ 𝔽₂^{E_j})^{q₀}` together with the ghost sample
`(E_j^ghost, empty, empty, U_j) ∼ 𝒥_mid(E_j, 0, 0, β, ℓ₂)`, of which only `U_j` is kept. -/
def noncritBlock {H : Hypergraph3 V} {k : ℕ} (q₀ ℓ₂ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    (E : EdgeChoice H k) : FDist (NoncritBlock V k q₀) :=
  (FDist.iid (uniformCoord ((tripledOf E).carrier ×ˢ (tripledOf E).carrier)) q₀).prod
    ((midJoint (tripledOf E) 0 0 β hβ ℓ₂).map fun z => z.2.2.2)

/-- The mixed-type advice component of Definition 5.20 of TR26-179 (compare Definition 6.13): at
the critical index a `q₁`-tuple of vectors of `𝔽₂^{E'_c}`, at every other index a `q₀`-tuple of
vectors of `𝔽₂^{E_j} ⊗ 𝔽₂^{E_j}`. -/
abbrev Advice2b (V : Type*) [Fintype V] [LinearOrder V] (k q₀ q₁ : ℕ) : Type _ :=
  (Fin q₁ → F2Vec (VertexIndex V k)) ⊕ (Fin q₀ → F2Vec (VertexIndex V k × VertexIndex V k))

/-- Alice's question in Definition 5.20 of TR26-179: `(ℰ, 𝒜, 𝒰)`. -/
abbrev AliceQ2b (H : Hypergraph3 V) (k t q₀ q₁ : ℕ) : Type _ :=
  (Fin t → EdgeChoice H k) × (Fin t → Advice2b V k q₀ q₁) ×
    (Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k)))

/-- Bob's question in Definition 5.20 of TR26-179: `(ℰ', 𝒜, 𝒰')`. -/
abbrev BobQ2b (V : Type*) [Fintype V] [LinearOrder V] (k t q₀ q₁ : ℕ) : Type _ :=
  (Fin t → Finset (VertexIndex V k)) × (Fin t → Advice2b V k q₀ q₁) ×
    (Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k)))

/-- The answer type of Definition 5.20 of TR26-179: one coefficient matrix per block. -/
abbrev Answer2b (V : Type*) [Fintype V] [LinearOrder V] (k t : ℕ) : Type _ :=
  Fin t → MatAnswer V k

/-- The non-critical ("shared") data of Definition 5.20 of TR26-179: the critical index `c`, the
tripled sets `E_j` and the blocks `(A_j, U_j)`.  In Lemma 5.22 this is exactly the public
randomness the two provers agree on. -/
abbrev Shared2b (H : Hypergraph3 V) (k t q₀ : ℕ) : Type _ :=
  Fin t × (Fin t → EdgeChoice H k) × (Fin t → NoncritBlock V k q₀)

/-- Step 4 of Definition 5.20 of TR26-179 for Alice: plant her `Game2a` question `(E, A, U)` at the
critical index of the shared data. -/
def plantAlice {H : Hypergraph3 V} {k t q₀ q₁ : ℕ} (r : Shared2b H k t q₀)
    (y : AliceQ2a H k q₁) : AliceQ2b H k t q₀ q₁ :=
  (Function.update r.2.1 r.1 y.1,
    Function.update (fun j => Sum.inr (r.2.2 j).1) r.1 (Sum.inl y.2.1),
    Function.update (fun j => (r.2.2 j).2) r.1 y.2.2)

/-- Step 4 of Definition 5.20 of TR26-179 for Bob: plant his `Game2a` question `(E', A, U')` at the
critical index of the shared data; off the critical index `E'_j = E_j` and `U'_j = U_j`. -/
def plantBob {H : Hypergraph3 V} {k t q₀ q₁ : ℕ} (r : Shared2b H k t q₀)
    (x : BobQ2a V k q₁) : BobQ2b V k t q₀ q₁ :=
  (Function.update (fun j => (tripledOf (r.2.1 j)).carrier) r.1 x.1,
    Function.update (fun j => Sum.inr (r.2.2 j).1) r.1 (Sum.inl x.2.1),
    Function.update (fun j => (r.2.2 j).2) r.1 x.2.2)

/-- Steps 1-5 of Definition 5.20 of TR26-179: the joint question distribution of
`Game2b[H, k, ℓ₂, t, q₀, q₁, β]`.  See the module docstring for the (law-preserving) sampling
order used here. -/
def game2bQuestions (H : Hypergraph3 V) (k ℓ₂ t q₀ q₁ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [NeZero t] [Nonempty (EdgeChoice H k)] :
    FDist (BobQ2b V k t q₀ q₁ × AliceQ2b H k t q₀ q₁) :=
  (FDist.uniform (Fin t)).bind fun c =>
    (FDist.pi fun _ : Fin t => FDist.uniform (EdgeChoice H k)).bind fun Es =>
      (FDist.pi fun j : Fin t => noncritBlock q₀ ℓ₂ β hβ (Es j)).bind fun m =>
        (FDist.uniform (EdgeChoice H k)).bind fun E =>
          (midJoint (tripledOf E) q₁ 0 β hβ ℓ₂).bind fun z =>
            (uniformCoord z.1).map fun x =>
              (plantBob (c, Es, m) (z.1, z.2.1, z.2.2.2 ⊔ Submodule.span (ZMod 2) {x}),
                plantAlice (c, Es, m) (E, z.2.1, z.2.2.2))

/-- **Definition 5.20 of TR26-179**: the two-prover one-round game
`Game2b[H, k, ℓ₂, t, q₀, q₁, β]`.

As in `Game2a`, Bob is the `X`/`A` prover and Alice the `Y`/`B` prover.  The verifier accepts iff,
for every block `j ∈ [t]`, Alice's form `f_j` is symmetric, NAE-satisfying for `E_j` and of rank at
most one on `U_j ⊗ U_j`, and Bob's `g_j` is its restriction to `𝔽₂^{E'_j} ⊗ 𝔽₂^{E'_j}`. -/
def game2b (H : Hypergraph3 V) (k ℓ₂ t q₀ q₁ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [NeZero t] [Nonempty (EdgeChoice H k)] :
    Game (BobQ2b V k t q₀ q₁) (AliceQ2b H k t q₀ q₁) (Answer2b V k t) (Answer2b V k t) where
  q := game2bQuestions H k ℓ₂ t q₀ q₁ β hβ
  accept x y a b := ∀ j : Fin t,
    IsSymm (bilinOfMat (b j)) ∧ NAESatisfyingBilin (tripledOf (y.1 j)) (bilinOfMat (b j)) ∧
      bilinRankOn (y.2.2 j) (bilinOfMat (b j)) ≤ 1 ∧ a j = matProj (x.1 j) (b j)

@[simp] theorem game2b_accept (H : Hypergraph3 V) (k ℓ₂ t q₀ q₁ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [NeZero t] [Nonempty (EdgeChoice H k)] (x : BobQ2b V k t q₀ q₁) (y : AliceQ2b H k t q₀ q₁)
    (a b : Answer2b V k t) :
    (game2b H k ℓ₂ t q₀ q₁ β hβ).accept x y a b ↔ ∀ j : Fin t,
      IsSymm (bilinOfMat (b j)) ∧ NAESatisfyingBilin (tripledOf (y.1 j)) (bilinOfMat (b j)) ∧
        bilinRankOn (y.2.2 j) (bilinOfMat (b j)) ≤ 1 ∧ a j = matProj (x.1 j) (b j) :=
  Iff.rfl

/-! ## Lemma 5.21: completeness -/

/-- **Lemma 5.21 (Game2b completeness) of TR26-179**: for a 2-colourable 3-uniform hypergraph `H`,
`val(Game2b[H, k, ℓ₂, t, q₀, q₁, β]) = 1`.

As in the paper: Alice ignores the advice lists and answers every block with her `Game2a` strategy
of Lemma 5.10 (the rank-one form of the 2-colouring, Corollary 4.15), and Bob answers each block
with its restriction to `𝔽₂^{E'_j}` — which off the critical index is Alice's own answer, since
there `E'_j = E_j`.

(The paper's statement of Lemma 5.21 drops `q₀` from the parameter list, writing
`Game2b[H,k,ℓ₂,t,q₁,β]`; this is a typo — the full list is used everywhere else.) -/
theorem value_game2b_eq_one_of_twoColorable {H : Hypergraph3 V} {k ℓ₂ t q₀ q₁ : ℕ} {β : NNReal}
    (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] (h2 : IsTwoColorable H) :
    (game2b H k ℓ₂ t q₀ q₁ β hβ).value = 1 := by
  classical
  obtain ⟨χ, hχ⟩ := h2
  refine le_antisymm (Games.Game.value_le_one _) ?_
  set σ : Strategy (BobQ2b V k t q₀ q₁) (AliceQ2b H k t q₀ q₁) (Answer2b V k t)
      (Answer2b V k t) :=
    (fun x j => matProj (x.1 j) (colorMat k χ), fun _ _ => colorMat k χ) with hσ
  have hall : ∀ z : BobQ2b V k t q₀ q₁ × AliceQ2b H k t q₀ q₁,
      (game2b H k ℓ₂ t q₀ q₁ β hβ).wins z.1 z.2 (σ.1 z.1) (σ.2 z.2) := by
    intro z j
    refine ⟨?_, ?_, ?_, rfl⟩
    · show IsSymm (bilinOfMat (colorMat k χ))
      rw [bilinOfMat_colorMat]
      exact isSymm_rankOneForm _
    · exact naeSatisfyingBilin_colorMat hχ (z.2.1 j)
    · exact bilinRankOn_colorMat_le_one k χ (z.2.2.2 j)
  have hwin : (game2b H k ℓ₂ t q₀ q₁ β hβ).winProb σ = 1 := by
    unfold Games.Game.winProb
    rw [FDist.prob_congr _ (fun z => iff_of_true (hall z) trivial)]
    exact FDist.prob_true _
  rw [← hwin]
  exact Game.strategyValue_le_value _ σ

/-! ## Lemma 5.22: lazy repetition does not help

The paper's argument: in `Game2a` the two provers use public randomness to agree on a critical
index `c` and on the non-critical data `(E_j, A_j, U_j)`, plant their real question at `c`, and run
their `Game2b` strategy.  The public-randomness step is
`Games.Game.randomized_strategies_do_not_help`, and the planting step is the identity
`game2bQuestions_eq_bind_plant`.

(A transcription slip: the paper's description of the shared data says "let `U_j` be the
span of `q₀` uniformly random vectors in `𝔽₂^{E_j}`".  It has to be the `U`-marginal of
`𝒥_mid(E_j, 0, 0, β, ℓ₂)` — `ℓ₂`, not `q₀`, vectors, and drawn from the *ghost* thinning
`𝔽₂^{E_j^ghost}`, not from `𝔽₂^{E_j}` — since that is what Definition 5.20 samples.  This is
`noncritBlock`.) -/

/-- The public randomness of the proof of Lemma 5.22 of TR26-179: the critical index `c`, the
non-critical tripled sets `E_j`, and the non-critical blocks `(A_j, U_j)`. -/
def sharedRand (H : Hypergraph3 V) (k ℓ₂ t q₀ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [NeZero t] [Nonempty (EdgeChoice H k)] : FDist (Shared2b H k t q₀) :=
  (FDist.uniform (Fin t)).bind fun c =>
    (FDist.pi fun _ : Fin t => FDist.uniform (EdgeChoice H k)).bind fun Es =>
      (FDist.pi fun j : Fin t => noncritBlock q₀ ℓ₂ β hβ (Es j)).map fun m => (c, Es, m)

/-- **The planting identity of Lemma 5.22 of TR26-179**: the question distribution of `Game2b` is
the mixture, over the public randomness, of the `Game2a` question distribution pushed forward along
the planting maps. -/
theorem game2bQuestions_eq_bind_plant (H : Hypergraph3 V) (k ℓ₂ t q₀ q₁ : ℕ) (β : NNReal)
    (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] :
    game2bQuestions H k ℓ₂ t q₀ q₁ β hβ =
      (sharedRand H k ℓ₂ t q₀ β hβ).bind fun r =>
        (game2aQuestions H k ℓ₂ q₁ 0 β hβ).map fun z => (plantBob r z.1, plantAlice r z.2) := by
  classical
  rw [game2bQuestions, sharedRand]
  simp only [FDist.bind_bind, FDist.bind_map_eq_bind_comp, game2aQuestions, game2aKernel,
    FDist.map_bind, FDist.map_map]

/-- The `Game2a` strategy derived from a `Game2b` strategy and a value of the public randomness
(the proof of Lemma 5.22 of TR26-179): plant the question at the critical index and read off the
critical block of the answer. -/
def plantedStrategy {H : Hypergraph3 V} {k t q₀ q₁ : ℕ}
    (τ : Strategy (BobQ2b V k t q₀ q₁) (AliceQ2b H k t q₀ q₁) (Answer2b V k t) (Answer2b V k t))
    (r : Shared2b H k t q₀) :
    Strategy (BobQ2a V k q₁) (AliceQ2a H k q₁) (MatAnswer V k) (MatAnswer V k) :=
  (fun x => τ.1 (plantBob r x) r.1, fun y => τ.2 (plantAlice r y) r.1)

/-- The consistency transfer of Lemma 5.22 of TR26-179: whenever the `Game2b` verifier accepts a
planted pair of questions, the `Game2a` verifier accepts the critical block of the answers. -/
theorem accept_game2a_of_accept_game2b {H : Hypergraph3 V} {k ℓ₂ t q₀ q₁ : ℕ} {β : NNReal}
    {hβ : β ≤ 1} [NeZero t] [Nonempty (EdgeChoice H k)]
    (r : Shared2b H k t q₀) (x : BobQ2a V k q₁) (y : AliceQ2a H k q₁)
    (a b : Answer2b V k t)
    (h : (game2b H k ℓ₂ t q₀ q₁ β hβ).accept (plantBob r x) (plantAlice r y) a b) :
    (game2a H k ℓ₂ q₁ 0 β hβ).accept x y (a r.1) (b r.1) := by
  obtain ⟨hs, hn, hr, hres⟩ := h r.1
  refine ⟨hs, ?_, ?_, ?_⟩
  · simpa [plantAlice] using hn
  · simpa [plantAlice] using hr
  · simpa [plantBob] using hres

/-- The averaged form of Lemma 5.22 of TR26-179: a `Game2b` strategy wins no more often than the
public-randomness average of its planted `Game2a` strategies. -/
theorem winProb_game2b_le_sum {H : Hypergraph3 V} {k ℓ₂ t q₀ q₁ : ℕ} {β : NNReal} {hβ : β ≤ 1}
    [NeZero t] [Nonempty (EdgeChoice H k)]
    (τ : Strategy (BobQ2b V k t q₀ q₁) (AliceQ2b H k t q₀ q₁) (Answer2b V k t)
      (Answer2b V k t)) :
    (game2b H k ℓ₂ t q₀ q₁ β hβ).winProb τ ≤
      ∑ r : Shared2b H k t q₀, ((sharedRand H k ℓ₂ t q₀ β hβ).p r : ℝ) *
        (game2a H k ℓ₂ q₁ 0 β hβ).winProb (plantedStrategy τ r) := by
  classical
  unfold Games.Game.winProb
  show (game2bQuestions H k ℓ₂ t q₀ q₁ β hβ).prob _ ≤ _
  rw [game2bQuestions_eq_bind_plant, FDist.prob_bind]
  refine Finset.sum_le_sum fun r _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
  rw [FDist.prob_map_preimage]
  exact FDist.prob_mono _ fun z hz =>
    accept_game2a_of_accept_game2b (hβ := hβ) (ℓ₂ := ℓ₂) r z.1 z.2 _ _ hz

/-- **Lemma 5.22 of TR26-179, the substantive half**:
`val(Game2b[H, k, ℓ₂, t, q₀, q₁, β]) ≤ val(Game2a[H, k, ℓ₂, q₁, 0, β])`.

This is the "lazy repetition does not help" planting argument.  The provers agree, using public
randomness, on a critical index `c` and on the non-critical data `(E_j, A_j, U_j)`; they plant
their real `Game2a` question at `c` and answer with the critical block of their `Game2b` answer.
Since `Games.Game.value` is a maximum over *deterministic* strategies, the
public-randomness step is `Game.randomized_strategies_do_not_help`. -/
theorem value_game2b_le_value_game2a (H : Hypergraph3 V) (k ℓ₂ t q₀ q₁ : ℕ) (β : NNReal)
    (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] :
    (game2b H k ℓ₂ t q₀ q₁ β hβ).value ≤ (game2a H k ℓ₂ q₁ 0 β hβ).value := by
  classical
  refine Games.Game.value_le_of_forall_strategy _ fun τ => ?_
  refine le_trans (winProb_game2b_le_sum (hβ := hβ) (ℓ₂ := ℓ₂) τ) ?_
  exact Game.randomized_strategies_do_not_help (game2a H k ℓ₂ q₁ 0 β hβ)
    (sharedRand H k ℓ₂ t q₀ β hβ)
    (fun r => (plantedStrategy τ r).1) (fun r => (plantedStrategy τ r).2)

/-! ### Chaining with Lemma 5.19 -/


/-- Condition 3.9's `ℓ₂ ≥ C q₂²` gives `q₂ ≤ ℓ₂` as natural numbers. -/
theorem q₂_le_ell₂_nat {C : ℝ} (P : Condition39 C) : P.q₂ ≤ P.ell₂ := by
  exact_mod_cast P.q₂_le_ell₂

/-- **Lemma 5.22 (Game2b soundness) of TR26-179**: under Condition 3.9, if in every
`4^r`-colouring of `H` at least an `ε` fraction of the edges are monochromatic, then
`val(Game2b[H, k, ℓ₂, t, q₀, q₁, β]) ≤ 2^{-q₂/4}`.

The paper's proof in two steps: the planting argument `value_game2b_le_value_game2a`, and then
Lemma 5.19 (`value_game2a_le_pow`) combined with
Remark 5.3 — here Remark 5.8 (`value_game2a_indep_q₂`), which is the form of Remark 5.3 that
`Game2a` needs.

`C₃`, `h₃₃` and `hell₂` are Lemma 5.16's hypotheses, passed on to Lemma 5.19; see
`Hardness.FourToOne.Middle.prob_goodForms_nonempty_cond_ge`. -/
theorem value_game2b_le_pow.{u} {C C₃ : ℝ} {V : Type u} [Fintype V] [LinearOrder V]
    (P : Condition39 C) {q₁ : ℕ}
    (hq₁ : q₁ ≤ 6 * P.ell₁ * 4 ^ P.ell₁) {H : Hypergraph3 V} (q₀ : ℕ)
    (hC₃ : 0 < C₃) (h₃₃ : Theorem33At.{u, u} C₃)
    (hell₂ : (P.q₂ : ℝ) + 8 + 2 * C₃ * (P.q₂ : ℝ) ^ 2 < (P.ell₂ : ℝ))
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (hHne : H.edges.Nonempty)
    (hH : NoCasePow H 4 P.r P.ε) :
    (game2b H P.k P.ell₂ P.t q₀ q₁ (betaNN P) (betaNN_le_one P)).value
      ≤ (2 : ℝ) ^ (-(P.q₂ : ℝ) / 4) := by
  refine le_trans (value_game2b_le_value_game2a H P.k P.ell₂ P.t q₀ q₁ (betaNN P)
    (betaNN_le_one P)) ?_
  rw [value_game2a_indep_q₂ H P.k P.ell₂ q₁ 0 P.q₂ (betaNN P) (betaNN_le_one P)
    (Nat.zero_le _) (q₂_le_ell₂_nat P)]
  exact value_game2a_le_pow P hq₁ hC₃ h₃₃ hell₂ hHne hH

/-- Lemma 5.22 with the alphabet cutoff `q₂/6 + 7` of `value_game2a_le_sixteenth`: for `q₂ ≥ 840`,
without the Theorem 3.3 hypotheses, `val(Game2b[H, k, ℓ₂, t, q₀, q₁, β]) ≤ 2^{-q₂/16}`. -/
theorem value_game2b_le_sixteenth.{u} {C : ℝ} {V : Type u} [Fintype V] [LinearOrder V]
    (P : Condition39 C) {q₁ : ℕ} (hq₁ : q₁ ≤ 6*P.ell₁*4^P.ell₁)
    {H : Hypergraph3 V} (q₀ : ℕ) (hq₂ : 840 ≤ P.q₂)
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (hHne : H.edges.Nonempty)
    (hH : NoCasePow H 4 P.r P.ε) :
    (game2b H P.k P.ell₂ P.t q₀ q₁ (betaNN P) (betaNN_le_one P)).value ≤
      (2 : ℝ)^(-(P.q₂ : ℝ)/16) := by
  refine le_trans (value_game2b_le_value_game2a H P.k P.ell₂ P.t q₀ q₁
    (betaNN P) (betaNN_le_one P)) ?_
  rw [value_game2a_indep_q₂ H P.k P.ell₂ q₁ 0 P.q₂ (betaNN P) (betaNN_le_one P)
    (Nat.zero_le _) (q₂_le_ell₂_nat P)]
  exact value_game2a_le_sixteenth P hq₁ hq₂ hHne hH

end

end Hardness.FourToOne.Middle
