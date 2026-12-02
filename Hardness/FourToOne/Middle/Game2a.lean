import Hardness.FourToOne.Middle.Distributions
import Hardness.FourToOne.Outer.Game1b

/-!
# The local tensor check game `Game2a` (TR26-179, Sections 5.2 and 5.3)

This file formalizes Definition 5.7, Remarks 5.8 and 5.9, Lemma 5.10 and Notations 5.11-5.14 of
TR26-179, "On the Hardness of 4-to-1 Games with Perfect Completeness".

`Game2a[H, k, ℓ₂, q₁, q₂, β]` is `Game1b` with the *global* rank check on Alice replaced by a
*local* one: Alice additionally receives an (almost) uniformly random `ℓ₂`-dimensional subspace
`U ⊆ 𝔽₂^{E'}` (sampled through `𝒥_mid`, Definition 5.1) and must return a symmetric
NAE-satisfying bilinear form `f` with `rank(f|_{U⊗U}) ≤ 1`; Bob receives `U' = U + span(x)` for one
further uniform `x ∈ 𝔽₂^{E'}`.

## Encoding decisions

The encoding follows that of `Game1b` (`Hardness.FourToOne.Outer.game1b`):

* **Answers are coefficient matrices.**  `LinearMap.BilinForm (ZMod 2) (F2Vec ι)` has no `Fintype`
  instance, which `Games.Game` requires, so Alice and Bob answer with
  `MatAnswer V k = 𝒱(H,k) → 𝒱(H,k) → 𝔽₂` and the dictionary is `bilinOfMat` / `coeffMat`
  (Definition 4.11).  Restriction to `𝔽₂^{E'} ⊗ 𝔽₂^{E'}` is `matProj E'`
  (`bilinOfMat_matProj`).
* **Orientation.**  As in `Game1a`/`Game1b`, Bob is the `X`/`A` prover and Alice the `Y`/`B`
  prover.
* **Subspaces are ambient.**  By Remark 5.2 (and Remark 4.6) `U` and `U'` are submodules of the
  ambient `F2Vec (VertexIndex V k)`, so the question types are non-dependent; the `Fintype`
  instance is `Hardness.FourToOne.Middle.instFintypeAmbientSubmodule`.
* **`rank(f|_{U⊗U})` is `bilinRankOn U f`** (`Hardness.FourToOne.bilinRankOn`), not
  `bilinRank (restrictBilin _ f)`: `U` is an arbitrary subspace, not a coordinate subspace.

## Contents

* `game2aQuestions`, `game2a` — Definition 5.7.
* `game2aQuestions_indep_q₂`, `game2a_indep_q₂`, `value_game2a_indep_q₂` — Remark 5.8, proved from
  `midJoint_map_dropMid` (Remark 5.3).
* `midJoint_bind_adjoin`, `dMid_map_adjoin` — Remark 5.9.
* `value_game2a_eq_one_of_twoColorable` — Lemma 5.10.
* `dMid`, `aliceQ`, `bobQ`, `AliceTable`, `BobTable`, `Vrf`, `vrfProb`, `vrfCondProb` —
  Notations 5.11-5.14, the vocabulary in which Section 5.3 is written, together with
  `value_game2a_le_of_forall_tables` that turns a bound on `Vrf` into a bound on the value.
-/

namespace Hardness.FourToOne.Middle

open scoped BigOperators Classical
open Probability Hardness.FourToOne.Outer Probability
open Games

noncomputable section

/-! ## Remark 5.9: adjoining one more uniform vector to `U`

The linear-algebra and distributional halves of Remark 5.9: appending one uniform vector of
`𝔽₂^{E'}` to the `ℓ - q₂` vectors of Definition 5.1 is the same as having drawn `ℓ - q₂ + 1` of
them, and on spans it is `span(A) ↦ span(A) + span(x)`. -/

section Adjoin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An `(n+1)`-fold independent sample, pushed forward, is an `n`-fold sample followed by one more
independent sample appended at the end. -/
theorem iid_succ_map {α γ : Type*} [Fintype α] [DecidableEq α] [Fintype γ] (μ : FDist α) (n : ℕ)
    (G : (Fin (n + 1) → α) → γ) :
    (FDist.iid μ (n + 1)).map G =
      (FDist.iid μ n).bind fun A => μ.map fun x => G (FDist.finSnoc A x) := by
  rw [show FDist.iid μ (n + 1)
      = ((FDist.iid μ n).prod μ).map (fun z => FDist.finSnoc z.1 z.2) from rfl,
    FDist.map_map, prod_map_eq_bind]

/-- **Remark 5.9 of TR26-179.**  If `(E', A_in, A_mid, U) ∼ 𝒥_mid(E, q₁, q₂, β, ℓ)` and
`x ∈ 𝔽₂^{E'}` is uniform, then `(E', A_in, A_mid, U + span(x))` is distributed as
`𝒥_mid(E, q₁, q₂, β, ℓ+1)`.

Indeed `U = span(A_mid) + span(A')` for `ℓ - q₂` uniform vectors `A'`, and adjoining `span(x)` is
the same as having drawn `ℓ - q₂ + 1` of them (`iid_succ_map` and `spanOf_finSnoc`). -/
theorem midJoint_bind_adjoin (E : Tripled ι) (q₁ q₂ ℓ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    (hq : q₂ ≤ ℓ) :
    ((midJoint E q₁ q₂ β hβ ℓ).bind fun z =>
        (uniformCoord z.1).map fun x =>
          (z.1, z.2.1, z.2.2.1, z.2.2.2 ⊔ Submodule.span (ZMod 2) {x}))
      = midJoint E q₁ q₂ β hβ (ℓ + 1) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = q₂ + m := ⟨ℓ - q₂, by omega⟩
  simp only [midJoint]
  rw [FDist.bind_bind]
  refine congrArg _ (funext fun T => ?_)
  rw [FDist.bind_map_eq_bind_comp,
    show q₂ + m - q₂ = m from by omega, show q₂ + m + 1 - q₂ = m + 1 from by omega,
    iid_succ_map]
  refine congrArg _ (funext fun A => ?_)
  simp only [spanOf_finSnoc, sup_assoc]

end Adjoin

/-! ## Definition 5.7: the game `Game2a[H, k, ℓ₂, q₁, q₂, β]` -/

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Alice's question in Definition 5.7 of TR26-179: the tripled set `E` (presented by its choice
data, Definition 4.2), the advice `A_in`, and the subspace `U`. -/
abbrev AliceQ2a (H : Hypergraph3 V) (k q₁ : ℕ) : Type _ :=
  EdgeChoice H k × (Fin q₁ → F2Vec (VertexIndex V k)) ×
    Submodule (ZMod 2) (F2Vec (VertexIndex V k))

/-- Bob's question in Definition 5.7 of TR26-179: the thinned set `E'`, the advice `A_in`, and the
subspace `U' = U + span(x)`. -/
abbrev BobQ2a (V : Type*) [Fintype V] [LinearOrder V] (k q₁ : ℕ) : Type _ :=
  Finset (VertexIndex V k) × (Fin q₁ → F2Vec (VertexIndex V k)) ×
    Submodule (ZMod 2) (F2Vec (VertexIndex V k))

/-- Step 2 of Definition 5.7 of TR26-179, as a kernel: given the tripled set `E` and a sample
`(E', A_in, U)`, draw `x ∈ 𝔽₂^{E'}` uniformly and send `(E', A_in, U + span(x))` to Bob and
`(E, A_in, U)` to Alice. -/
def game2aKernel {H : Hypergraph3 V} {k q₁ : ℕ} (E : EdgeChoice H k)
    (w : Finset (VertexIndex V k) × (Fin q₁ → F2Vec (VertexIndex V k)) ×
      Submodule (ZMod 2) (F2Vec (VertexIndex V k))) :
    FDist (BobQ2a V k q₁ × AliceQ2a H k q₁) :=
  (uniformCoord w.1).map fun x =>
    ((w.1, w.2.1, w.2.2 ⊔ Submodule.span (ZMod 2) {x}), (E, w.2.1, w.2.2))

/-- Steps 1-3 of Definition 5.7 of TR26-179: the joint question distribution of
`Game2a[H, k, ℓ₂, q₁, q₂, β]`. -/
def game2aQuestions (H : Hypergraph3 V) (k ℓ₂ q₁ q₂ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [Nonempty (EdgeChoice H k)] :
    FDist (BobQ2a V k q₁ × AliceQ2a H k q₁) :=
  (FDist.uniform (EdgeChoice H k)).bind fun E =>
    (midJoint (tripledOf E) q₁ q₂ β hβ ℓ₂).bind fun z =>
      game2aKernel E (z.1, z.2.1, z.2.2.2)

/-- **Definition 5.7 of TR26-179**: the two-prover one-round game
`Game2a[H, k, ℓ₂, q₁, q₂, β]`.

Bob is the `X`/`A` prover and Alice the `Y`/`B` prover.  The verifier accepts iff Alice's form is
symmetric, NAE-satisfying for her tripled set `E` (Definition 4.11) and of rank at most one *on
`U ⊗ U`*, and Bob's form is the restriction `f|_{𝔽₂^{E'} ⊗ 𝔽₂^{E'}}` of Alice's. -/
def game2a (H : Hypergraph3 V) (k ℓ₂ q₁ q₂ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [Nonempty (EdgeChoice H k)] :
    Game (BobQ2a V k q₁) (AliceQ2a H k q₁) (MatAnswer V k) (MatAnswer V k) where
  q := game2aQuestions H k ℓ₂ q₁ q₂ β hβ
  accept x y a b :=
    IsSymm (bilinOfMat b) ∧ NAESatisfyingBilin (tripledOf y.1) (bilinOfMat b) ∧
      bilinRankOn y.2.2 (bilinOfMat b) ≤ 1 ∧ a = matProj x.1 b

@[simp] theorem game2a_accept (H : Hypergraph3 V) (k ℓ₂ q₁ q₂ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [Nonempty (EdgeChoice H k)] (x : BobQ2a V k q₁) (y : AliceQ2a H k q₁)
    (a b : MatAnswer V k) :
    (game2a H k ℓ₂ q₁ q₂ β hβ).accept x y a b ↔
      IsSymm (bilinOfMat b) ∧ NAESatisfyingBilin (tripledOf y.1) (bilinOfMat b) ∧
        bilinRankOn y.2.2 (bilinOfMat b) ≤ 1 ∧ a = matProj x.1 b :=
  Iff.rfl

/-! ## Remark 5.8: the game does not depend on `q₂`

The verifier of Definition 5.7 never reads `A_mid` after generating it, so the question
distribution factors through the marginal law of `(E', A_in, U)` — which is `midMarginal`,
independent of `q₂`, by Remark 5.3 (`midJoint_map_dropMid`). -/

/-- The `q₂`-free form of the question distribution of Definition 5.7 (Remark 5.8 of TR26-179):
for `q₂ ≤ ℓ₂` it is obtained from `midMarginal`, in which `q₂` does not occur. -/
theorem game2aQuestions_eq_bind_midMarginal (H : Hypergraph3 V) (k ℓ₂ q₁ q₂ : ℕ) (β : NNReal)
    (hβ : β ≤ 1) [Nonempty (EdgeChoice H k)] (hq : q₂ ≤ ℓ₂) :
    game2aQuestions H k ℓ₂ q₁ q₂ β hβ =
      (FDist.uniform (EdgeChoice H k)).bind fun E =>
        (midMarginal (tripledOf E) q₁ β hβ ℓ₂).bind (game2aKernel E) := by
  classical
  rw [game2aQuestions]
  refine congrArg _ (funext fun E => ?_)
  rw [← midJoint_map_dropMid (tripledOf E) q₁ q₂ ℓ₂ β hβ hq, FDist.bind_map_eq_bind_comp]

/-- **Remark 5.8 of TR26-179**: the question distribution of `Game2a[H, k, ℓ₂, q₁, q₂, β]` does not
depend on `q₂`. -/
theorem game2aQuestions_indep_q₂ (H : Hypergraph3 V) (k ℓ₂ q₁ q₂ q₂' : ℕ) (β : NNReal)
    (hβ : β ≤ 1) [Nonempty (EdgeChoice H k)] (hq : q₂ ≤ ℓ₂) (hq' : q₂' ≤ ℓ₂) :
    game2aQuestions H k ℓ₂ q₁ q₂ β hβ = game2aQuestions H k ℓ₂ q₁ q₂' β hβ := by
  rw [game2aQuestions_eq_bind_midMarginal H k ℓ₂ q₁ q₂ β hβ hq,
    game2aQuestions_eq_bind_midMarginal H k ℓ₂ q₁ q₂' β hβ hq']

/-- **Remark 5.8 of TR26-179**: `Game2a[H, k, ℓ₂, q₁, q₂, β]` does not depend on `q₂` at all — not
only its value, but the game itself (the acceptance predicate never mentions `q₂`). -/
theorem game2a_indep_q₂ (H : Hypergraph3 V) (k ℓ₂ q₁ q₂ q₂' : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [Nonempty (EdgeChoice H k)] (hq : q₂ ≤ ℓ₂) (hq' : q₂' ≤ ℓ₂) :
    game2a H k ℓ₂ q₁ q₂ β hβ = game2a H k ℓ₂ q₁ q₂' β hβ := by
  unfold game2a
  rw [game2aQuestions_indep_q₂ H k ℓ₂ q₁ q₂ q₂' β hβ hq hq']

/-- **Remark 5.8 of TR26-179**, at the level of values: `val(Game2a[H, k, ℓ₂, q₁, q₂, β])` does not
depend on `q₂`.  This is what lets Lemma 5.22 compare `Game2b` with `Game2a[H, k, ℓ₂, q₁, 0, β]`
while Lemma 5.19 is proved for a general `q₂`. -/
theorem value_game2a_indep_q₂ (H : Hypergraph3 V) (k ℓ₂ q₁ q₂ q₂' : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [Nonempty (EdgeChoice H k)] (hq : q₂ ≤ ℓ₂) (hq' : q₂' ≤ ℓ₂) :
    (game2a H k ℓ₂ q₁ q₂ β hβ).value = (game2a H k ℓ₂ q₁ q₂' β hβ).value := by
  rw [game2a_indep_q₂ H k ℓ₂ q₁ q₂ q₂' β hβ hq hq']

/-! ## Lemma 5.10: completeness -/

/-- Corollary 4.15's rank-one form has rank at most one on *every* subspace, which is the only
extra ingredient Lemma 5.10 of TR26-179 needs over Lemma 4.23. -/
theorem bilinRankOn_colorMat_le_one (k : ℕ) (χ : V → Bool)
    (U : Submodule (ZMod 2) (F2Vec (VertexIndex V k))) :
    bilinRankOn U (bilinOfMat (colorMat k χ)) ≤ 1 := by
  refine le_trans (bilinRankOn_le_bilinRank U _) ?_
  rw [bilinOfMat_colorMat]
  exact bilinRank_rankOneForm_le_one _

/-- **Lemma 5.10 (Game2a completeness) of TR26-179**: for a 2-colourable 3-uniform hypergraph `H`,
`val(Game2a[H, k, ℓ₂, q₁, q₂, β]) = 1`.

As in the paper the provers ignore `U` and `U'` and play their `Game1b[H, k, q₁, 0, 1, β]`
strategy of Lemma 4.23: Alice answers with the rank-one form `u ⊗ u` of the linear functional
encoding the 2-colouring, which is symmetric, NAE-satisfying (Corollary 4.15) and of rank one,
hence of rank at most one on every `U` (`bilinRankOn_colorMat_le_one`); Bob answers with its
restriction. -/
theorem value_game2a_eq_one_of_twoColorable {H : Hypergraph3 V} {k ℓ₂ q₁ q₂ : ℕ} {β : NNReal}
    (hβ : β ≤ 1) [Nonempty (EdgeChoice H k)] (h2 : IsTwoColorable H) :
    (game2a H k ℓ₂ q₁ q₂ β hβ).value = 1 := by
  classical
  obtain ⟨χ, hχ⟩ := h2
  refine le_antisymm (Games.Game.value_le_one _) ?_
  set σ : Strategy (BobQ2a V k q₁) (AliceQ2a H k q₁) (MatAnswer V k) (MatAnswer V k) :=
    (fun x => matProj x.1 (colorMat k χ), fun _ => colorMat k χ) with hσ
  have hall : ∀ z : BobQ2a V k q₁ × AliceQ2a H k q₁,
      (game2a H k ℓ₂ q₁ q₂ β hβ).wins z.1 z.2 (σ.1 z.1) (σ.2 z.2) := by
    intro z
    refine ⟨?_, ?_, ?_, rfl⟩
    · show IsSymm (bilinOfMat (colorMat k χ))
      rw [bilinOfMat_colorMat]
      exact isSymm_rankOneForm _
    · exact naeSatisfyingBilin_colorMat hχ z.2.1
    · exact bilinRankOn_colorMat_le_one k χ z.2.2.2
  have hwin : (game2a H k ℓ₂ q₁ q₂ β hβ).winProb σ = 1 := by
    unfold Games.Game.winProb
    rw [FDist.prob_congr _ (fun z => iff_of_true (hall z) trivial)]
    exact FDist.prob_true _
  rw [← hwin]
  exact Game.strategyValue_le_value _ σ

/-! ## Notation 5.11: the joint distribution `𝒟_mid` -/

/-- The sample space of Notation 5.11 of TR26-179: a tuple `(E, A_in, A_mid, U, E', U')`. -/
abbrev MidSample (H : Hypergraph3 V) (k q₁ q₂ : ℕ) : Type _ :=
  EdgeChoice H k × (Fin q₁ → F2Vec (VertexIndex V k)) × (Fin q₂ → F2Vec (VertexIndex V k)) ×
    Submodule (ZMod 2) (F2Vec (VertexIndex V k)) × Finset (VertexIndex V k) ×
    Submodule (ZMod 2) (F2Vec (VertexIndex V k))

/-- **Notation 5.11 of TR26-179**: `𝒟_mid`, the joint distribution of
`(E, A_in, A_mid, U, E', U')` in the game `Game2a[H, k, ℓ₂, q₁, q₂, β]` of Definition 5.7.

The paper's marginalisation symbol `*` is here the corresponding `FDist.map` (see `aliceQ` and
`bobQ` below for the two marginals that name the provers' questions), and the paper's conditional
distributions `ℙ[· | …]` are `FDist.cond`. -/
def dMid (H : Hypergraph3 V) (k ℓ₂ q₁ q₂ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [Nonempty (EdgeChoice H k)] : FDist (MidSample H k q₁ q₂) :=
  (FDist.uniform (EdgeChoice H k)).bind fun E =>
    (midJoint (tripledOf E) q₁ q₂ β hβ ℓ₂).bind fun z =>
      (uniformCoord z.1).map fun x =>
        (E, z.2.1, z.2.2.1, z.2.2.2, z.1, z.2.2.2 ⊔ Submodule.span (ZMod 2) {x})

/-- Alice's question `(E, A_in, U)` read off a `𝒟_mid`-sample (Notation 5.11 of TR26-179). -/
def aliceQ {H : Hypergraph3 V} {k q₁ q₂ : ℕ} (w : MidSample H k q₁ q₂) : AliceQ2a H k q₁ :=
  (w.1, w.2.1, w.2.2.2.1)

/-- Bob's question `(E', A_in, U')` read off a `𝒟_mid`-sample (Notation 5.11 of TR26-179). -/
def bobQ {H : Hypergraph3 V} {k q₁ q₂ : ℕ} (w : MidSample H k q₁ q₂) : BobQ2a V k q₁ :=
  (w.2.2.2.2.1, w.2.1, w.2.2.2.2.2)

/-- `𝒟_mid` really is the joint law of the game of Definition 5.7: the pair of questions of
`Game2a` is the `(bobQ, aliceQ)` marginal of `𝒟_mid` (Notation 5.11 of TR26-179). -/
theorem game2aQuestions_eq_map_dMid (H : Hypergraph3 V) (k ℓ₂ q₁ q₂ : ℕ) (β : NNReal)
    (hβ : β ≤ 1) [Nonempty (EdgeChoice H k)] :
    game2aQuestions H k ℓ₂ q₁ q₂ β hβ =
      (dMid H k ℓ₂ q₁ q₂ β hβ).map fun w => (bobQ w, aliceQ w) := by
  classical
  rw [game2aQuestions, dMid, FDist.map_bind]
  refine congrArg (FDist.uniform (EdgeChoice H k)).bind (funext fun E => ?_)
  rw [FDist.map_bind]
  refine congrArg (midJoint (tripledOf E) q₁ q₂ β hβ ℓ₂).bind (funext fun z => ?_)
  rw [FDist.map_map]
  rfl

/-- **Remark 5.9 of TR26-179**, at the level of `𝒟_mid`: the law of `(E, E', A_in, A_mid, U')` is
the law of `(E, E', A_in, A_mid, U)` under `𝒥_mid(E, q₁, q₂, β, ℓ₂+1)`. -/
theorem dMid_map_adjoin (H : Hypergraph3 V) (k ℓ₂ q₁ q₂ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [Nonempty (EdgeChoice H k)] (hq : q₂ ≤ ℓ₂) :
    (dMid H k ℓ₂ q₁ q₂ β hβ).map (fun w => (w.1, w.2.2.2.2.1, w.2.1, w.2.2.1, w.2.2.2.2.2)) =
      (FDist.uniform (EdgeChoice H k)).bind fun E =>
        (midJoint (tripledOf E) q₁ q₂ β hβ (ℓ₂ + 1)).map fun z =>
          (E, z.1, z.2.1, z.2.2.1, z.2.2.2) := by
  classical
  rw [dMid, FDist.map_bind]
  refine congrArg _ (funext fun E => ?_)
  rw [← midJoint_bind_adjoin (tripledOf E) q₁ q₂ ℓ₂ β hβ hq, FDist.map_bind, FDist.map_bind]
  refine congrArg _ (funext fun z => ?_)
  rw [FDist.map_map, FDist.map_map]

/-! ## Notations 5.13 and 5.14: tables and the verifier indicator -/

/-- **Notation 5.13 of TR26-179**: the constraint on a non-`nil` entry of an Alice-table, i.e. the
constraint Definition 5.7 puts on Alice's answer. -/
def IsAliceEntry {H : Hypergraph3 V} {k q₁ : ℕ} (y : AliceQ2a H k q₁) (f : MatAnswer V k) :
    Prop :=
  IsSymm (bilinOfMat f) ∧ NAESatisfyingBilin (tripledOf y.1) (bilinOfMat f) ∧
    bilinRankOn y.2.2 (bilinOfMat f) ≤ 1

/-- **Notation 5.13 of TR26-179**: the constraint on a non-`nil` entry of a Bob-table, namely that
the form really is a form on `𝔽₂^{E'} ⊗ 𝔽₂^{E'}` (Remark 4.6: in the ambient encoding this is
`matProj E' g = g`). -/
def IsBobEntry {k q₁ : ℕ} (x : BobQ2a V k q₁) (g : MatAnswer V k) : Prop :=
  matProj x.1 g = g

/-- `matProj S` is idempotent: a form on `𝔽₂^S ⊗ 𝔽₂^S` restricts to itself. -/
theorem matProj_matProj {ι : Type*} [DecidableEq ι] (S : Finset ι) (X : ι → ι → ZMod 2) :
    matProj S (matProj S X) = matProj S X := by
  funext u v
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [matProj, hu, hv]

/-- **Notation 5.13 of TR26-179**: an *Alice-table* assigns to every Alice-question either `nil`
(here `none`) or an NAE-satisfying symmetric bilinear form of rank at most one on `U ⊗ U`. -/
structure AliceTable (H : Hypergraph3 V) (k q₁ : ℕ) where
  /-- The table entries; `none` is the paper's `nil`. -/
  entry : AliceQ2a H k q₁ → Option (MatAnswer V k)
  /-- Every non-`nil` entry satisfies the constraint of Definition 5.7 on Alice's answer. -/
  entry_spec : ∀ y f, entry y = some f → IsAliceEntry y f

/-- **Notation 5.13 of TR26-179**: a *Bob-table* assigns to every Bob-question either `nil` (here
`none`) or a bilinear form on `𝔽₂^{E'} ⊗ 𝔽₂^{E'}`. -/
structure BobTable (V : Type*) [Fintype V] [LinearOrder V] (k q₁ : ℕ) where
  /-- The table entries; `none` is the paper's `nil`. -/
  entry : BobQ2a V k q₁ → Option (MatAnswer V k)
  /-- Every non-`nil` entry really is a form on `𝔽₂^{E'} ⊗ 𝔽₂^{E'}`. -/
  entry_spec : ∀ x g, entry x = some g → IsBobEntry x g

/-- **Notation 5.14 of TR26-179**: `Vrf_{F,G}(E, A_in, U, E', U') = 1` iff both tables answer and
`F[E, A_in, U]|_{𝔽₂^{E'} ⊗ 𝔽₂^{E'}} = G[E', A_in, U']`.  A `nil` entry never verifies. -/
def Vrf {H : Hypergraph3 V} {k q₁ q₂ : ℕ} (F : AliceTable H k q₁) (G : BobTable V k q₁)
    (w : MidSample H k q₁ q₂) : Prop :=
  ∃ f g, F.entry (aliceQ w) = some f ∧ G.entry (bobQ w) = some g ∧
    matProj w.2.2.2.2.1 f = g

/-- **Notation 5.14 of TR26-179**: `Vrf_{F,G} = Vrf_{F,G}(*,*,*,*,*)`, the unconditional
expectation of the verifier indicator under `𝒟_mid`. -/
def vrfProb {H : Hypergraph3 V} {k ℓ₂ q₁ q₂ : ℕ} {β : NNReal} {hβ : β ≤ 1}
    [Nonempty (EdgeChoice H k)] (F : AliceTable H k q₁) (G : BobTable V k q₁) : ℝ :=
  (dMid H k ℓ₂ q₁ q₂ β hβ).prob (Vrf F G)

/-- **Notation 5.14 of TR26-179**, conditional form: the conditional expectation of the verifier
indicator given an arbitrary event of the components of `𝒟_mid` (the paper writes this by putting
`*` in the marginalised slots, e.g. `Vrf_{F,G}(E,*,*,*,U')`). -/
def vrfCondProb {H : Hypergraph3 V} {k ℓ₂ q₁ q₂ : ℕ} {β : NNReal} {hβ : β ≤ 1}
    [Nonempty (EdgeChoice H k)] (F : AliceTable H k q₁) (G : BobTable V k q₁)
    (Ev : MidSample H k q₁ q₂ → Prop)
    (hpos : (dMid H k ℓ₂ q₁ q₂ β hβ).probNNReal Ev ≠ 0) : ℝ :=
  ((dMid H k ℓ₂ q₁ q₂ β hβ).cond Ev hpos).prob (Vrf F G)

/-! ### From strategies to tables

The reduction Section 5.3 uses: a deterministic pair of strategies for `Game2a` gives a pair of
tables whose `Vrf` is at least the winning probability, so a bound on `Vrf` over all tables bounds
`val(Game2a)`. -/

/-- The Alice-table of a `Game2a` strategy: keep the answer when it satisfies Definition 5.7's
constraint, and answer `nil` otherwise (Notation 5.13 of TR26-179). -/
def aliceTableOf {H : Hypergraph3 V} {k q₁ : ℕ} (s : AliceQ2a H k q₁ → MatAnswer V k) :
    AliceTable H k q₁ where
  entry y := if IsAliceEntry y (s y) then some (s y) else none
  entry_spec := by
    intro y f hf
    by_cases h : IsAliceEntry y (s y)
    · simp only [h, ite_true] at hf
      rw [← Option.some_injective _ hf]
      exact h
    · simp only [h, ite_false] at hf
      exact absurd hf (by simp)

/-- The Bob-table of a `Game2a` strategy (Notation 5.13 of TR26-179). -/
def bobTableOf {k q₁ : ℕ} (s : BobQ2a V k q₁ → MatAnswer V k) : BobTable V k q₁ where
  entry x := if IsBobEntry x (s x) then some (s x) else none
  entry_spec := by
    intro x g hg
    by_cases h : IsBobEntry x (s x)
    · simp only [h, ite_true] at hg
      rw [← Option.some_injective _ hg]
      exact h
    · simp only [h, ite_false] at hg
      exact absurd hg (by simp)

/-- A `Game2a` strategy wins no more often than its pair of tables verifies. -/
theorem winProb_game2a_le_vrfProb {H : Hypergraph3 V} {k ℓ₂ q₁ q₂ : ℕ} {β : NNReal}
    {hβ : β ≤ 1} [Nonempty (EdgeChoice H k)]
    (σ : Strategy (BobQ2a V k q₁) (AliceQ2a H k q₁) (MatAnswer V k) (MatAnswer V k)) :
    (game2a H k ℓ₂ q₁ q₂ β hβ).winProb σ ≤
      vrfProb (ℓ₂ := ℓ₂) (q₂ := q₂) (hβ := hβ) (aliceTableOf σ.2) (bobTableOf σ.1) := by
  classical
  unfold Games.Game.winProb vrfProb
  show (game2aQuestions H k ℓ₂ q₁ q₂ β hβ).prob _ ≤ _
  rw [game2aQuestions_eq_map_dMid, FDist.prob_map_preimage]
  refine FDist.prob_mono _ fun w hw => ?_
  obtain ⟨hsymm, hnae, hrank, hres⟩ := hw
  refine ⟨σ.2 (aliceQ w), σ.1 (bobQ w), ?_, ?_, ?_⟩
  · show (if IsAliceEntry (aliceQ w) (σ.2 (aliceQ w)) then _ else _) = _
    have h : IsAliceEntry (aliceQ w) (σ.2 (aliceQ w)) := ⟨hsymm, hnae, hrank⟩
    simp only [h, ite_true]
  · show (if IsBobEntry (bobQ w) (σ.1 (bobQ w)) then _ else _) = _
    have h : IsBobEntry (bobQ w) (σ.1 (bobQ w)) := by
      show matProj (bobQ w).1 (σ.1 (bobQ w)) = σ.1 (bobQ w)
      rw [hres, matProj_matProj]
    simp only [h, ite_true]
  · exact hres.symm

/-- **From Notation 5.14 to `val(Game2a)`**: a bound on `Vrf_{F,G}` valid for every
Alice-table `F` and Bob-table `G` bounds `val(Game2a[H, k, ℓ₂, q₁, q₂, β])`.  This is the shape in
which Section 5.3 of TR26-179 proves Lemma 5.19. -/
theorem value_game2a_le_of_forall_tables {H : Hypergraph3 V} {k ℓ₂ q₁ q₂ : ℕ} {β : NNReal}
    {hβ : β ≤ 1} [Nonempty (EdgeChoice H k)] {c : ℝ}
    (h : ∀ (F : AliceTable H k q₁) (G : BobTable V k q₁),
      vrfProb (ℓ₂ := ℓ₂) (q₂ := q₂) (hβ := hβ) F G ≤ c) :
    (game2a H k ℓ₂ q₁ q₂ β hβ).value ≤ c :=
  Games.Game.value_le_of_forall_strategy _ fun σ =>
    le_trans (winProb_game2a_le_vrfProb σ) (h _ _)

end

end Hardness.FourToOne.Middle
