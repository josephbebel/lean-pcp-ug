import Hardness.FourToOne.Outer.NAE
import Hardness.FourToOne.Outer.Covering
import Hardness.FourToOne.Outer.Product
import Games.General.Relabel
import Games.General.SubBlock
import Hardness.FourToOne.Prelim.Parameters
import Games.General.Basic
import Games.Projection.Basic
import Probability.FDist.TotalVariation.Basic
import Probability.FDist.Iid
import Games.Rao.Theorem4

/-!
# The equation vs. variable game `Game1a` (TR26-179, Section 4.3)

This file formalizes Definition 4.16, Remark 4.17 and Lemmas 4.18-4.21 of TR26-179, "On the
Hardness of 4-to-1 Games with Perfect Completeness": the game `game1a`, its presentation as a
projection game, the factorization of `Game1a[H,k,…]` as a `k`-fold repetition, completeness for
2-colourable `H` (Lemma 4.18), and the soundness bounds of Lemmas 4.19-4.21, the last via Rao's
parallel repetition theorem.

## Encoding decisions

* **Answers are coefficient vectors, not `LinearMap`s.**  Definition 4.16 has Alice return `r`
  linear functionals on `𝔽₂^E` and Bob return `r` linear functionals on `𝔽₂^{E'}`.  Following
  Definition 4.10 (and `coeffVec` / `funOfCoeff` of `Hardness.FourToOne.Outer.NAE`) a
  functional on `𝔽₂^ι` *is* its coefficient vector, so the answer type is `Fin r → F2Vec ι`.  This
  matters because `Games.Game` needs `Fintype` answer types, and `F2Vec ι` is a `Fintype`
  while `F2Vec ι →ₗ[ZMod 2] ZMod 2` has no such instance.  Under this encoding,
  restriction to `𝔽₂^{E'}` is `coordProj E'` applied to the coefficient vector, and two
  functionals on `𝔽₂^{E'}` agree iff their coefficient vectors agree after `coordProj E'`.

* **Alice's NAE constraint lives in the accept predicate, not in the answer type.**  Definition
  4.16 requires Alice's tuple to be jointly NAE-satisfying *for her own question's tripled set*
  `E`.  Since `Game.A`/`Game.B` are fixed types that cannot depend on the question, a subtype is
  not available; so `game1a`'s `accept` rejects every Alice answer that is not jointly
  NAE-satisfying.  A constraint on the prover's answer and a constraint in the verifier's
  predicate define the same game.

* **Orientation.**  `Games.ProjectionGame.wins x y a b` is `a = proj x y b`, i.e. the
  `X`/`A` prover's answer is a function of the `Y`/`B` prover's answer.  In `Game1a` it is *Bob's*
  answer that is determined by Alice's (it is her restriction), so **Bob is the `X`/`A` prover and
  Alice is the `Y`/`B` prover** throughout this file.

* **`𝓔(H,k)` is presented by its choice data.**  A uniformly random `E ∈ 𝓔(H,k)` is sampled as a
  uniformly random `EdgeChoice H k` (Definition 4.2); the map `EdgeChoice H k → 𝓔(H,k)` is a
  bijection, and Remark 4.3's ordering of the triples is exactly the extra data an `EdgeChoice`
  has beyond its underlying set.

## Colouring vocabulary

The hypothesis "`H` is 2-colourable" of Lemma 4.18 and "in every `2^r`-colouring of `H` at least an
`ε` fraction of the edges is monochromatic" of Lemmas 4.19-4.21 are
`Hardness.FourToOne.IsTwoColorable` and `Hardness.FourToOne.NoCasePow H 2 r ε` from
`Hardness.FourToOne.AppendixA.HypergraphColoring` (Theorem 3.1), on the single
`Hardness.FourToOne.Hypergraph3` type shared with `Hardness.FourToOne.Outer.TripledSet`.
-/

-- The question types of Remark 4.17 are five nested function spaces (`Fin k → Finset … × … × …`),
-- which exceed the default instance-search size limit.
set_option synthInstance.maxSize 8000

namespace Hardness.FourToOne.Outer

open scoped BigOperators
open Probability
open Games

noncomputable section

/-! ## Jointly NAE-satisfying tuples, in coefficient-vector form -/

section NAEVec

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

/-- Definition 4.10 of TR26-179 in the coefficient-vector encoding used by the games of Sections
4.3-4.4: the `r` functionals with coefficient vectors `a⁽¹⁾, …, a⁽ʳ⁾` are *jointly
NAE-satisfying* for `E` when `∑ᵢ NAE₃(a⁽ⁱ⁾_{v₁}, a⁽ⁱ⁾_{v₂}, a⁽ⁱ⁾_{v₃}) = 1` on every triple. -/
def JointlyNAEVec (E : Tripled ι) (a : Fin r → F2Vec ι) : Prop :=
  ∀ i : Fin E.numTriples,
    ∑ t : Fin r, nae3 (a t (E.vert i 0)) (a t (E.vert i 1)) (a t (E.vert i 2)) = 1

/-- The tuple of linear functionals with coefficient vectors `a`, as the `List` that
`JointlyNAESatisfying` (Definition 4.10) and `IsTensorDecomposition` (Definition 4.12) expect. -/
def funsOfCoeffTuple (a : Fin r → F2Vec ι) : List (F2Vec ι →ₗ[ZMod 2] ZMod 2) :=
  (List.ofFn a).map funOfCoeff

@[simp] theorem length_funsOfCoeffTuple (a : Fin r → F2Vec ι) :
    (funsOfCoeffTuple a).length = r := by
  simp [funsOfCoeffTuple]

/-- `JointlyNAEVec` is Definition 4.10 of TR26-179 transported along `funOfCoeff`. -/
theorem jointlyNAEVec_iff (E : Tripled ι) (a : Fin r → F2Vec ι) :
    JointlyNAEVec E a ↔ JointlyNAESatisfying E (funsOfCoeffTuple a) := by
  unfold JointlyNAEVec JointlyNAESatisfying funsOfCoeffTuple
  constructor <;> intro h i <;> have := h i <;>
    simpa [List.map_ofFn, Function.comp, List.sum_ofFn] using this

/-- Reading a `JointlyNAESatisfying` list back as a `JointlyNAEVec` tuple, via `List.get`.  This
is the direction used when a tensor decomposition (Lemma B.4) is turned into a `Game1a` answer. -/
theorem jointlyNAEVec_of_jointlyNAESatisfying {E : Tripled ι}
    {L : List (F2Vec ι →ₗ[ZMod 2] ZMod 2)} (hL : JointlyNAESatisfying E L) :
    JointlyNAEVec (r := L.length) E (fun t => coeffVec (L.get t)) := by
  intro i
  have h := hL i
  rw [← h]
  rw [← List.sum_ofFn (f := fun t : Fin L.length =>
    nae3 (coeffVec (L.get t) (E.vert i 0)) (coeffVec (L.get t) (E.vert i 1))
      (coeffVec (L.get t) (E.vert i 2)))]
  congr 1
  rw [show (fun t : Fin L.length =>
        nae3 (coeffVec (L.get t) (E.vert i 0)) (coeffVec (L.get t) (E.vert i 1))
          (coeffVec (L.get t) (E.vert i 2)))
      = (fun g => nae3 (coeffVec g (E.vert i 0)) (coeffVec g (E.vert i 1))
          (coeffVec g (E.vert i 2))) ∘ L.get from rfl, ← List.map_ofFn, List.ofFn_get]

end NAEVec

variable {V : Type*} [Fintype V] [LinearOrder V]

/-! ## Definition 4.16: the game `Game1a[H,k,q₁,q₂,r,β]` -/

/-- Bob's question in Definition 4.16 of TR26-179: the thinned set `E'` together with the advice
`(A_in, A_mid)`. -/
abbrev BobQuestion (V : Type*) (k q₁ q₂ : ℕ) : Type _ :=
  Finset (VertexIndex V k) × (Fin q₁ → F2Vec (VertexIndex V k)) ×
    (Fin q₂ → F2Vec (VertexIndex V k))

/-- Alice's question in Definition 4.16 of TR26-179: the tripled set `E` (presented by its choice
data, Definition 4.2) together with the advice `(A_in, A_mid)`. -/
abbrev AliceQuestion (H : Hypergraph3 V) (k q₁ q₂ : ℕ) : Type _ :=
  EdgeChoice H k × (Fin q₁ → F2Vec (VertexIndex V k)) × (Fin q₂ → F2Vec (VertexIndex V k))

/-- The answer type of Definition 4.16 of TR26-179: `r` linear functionals, each presented by its
coefficient vector (Definition 4.10). -/
abbrev AnswerTuple (V : Type*) (k r : ℕ) : Type _ := Fin r → F2Vec (VertexIndex V k)

/-- The tripled set `E ∈ 𝓔(H,k)` named by Alice's question (Definitions 4.2 and 4.16). -/
abbrev questionTripled {H : Hypergraph3 V} {k q₁ q₂ : ℕ} (y : AliceQuestion H k q₁ q₂) :
    Tripled (VertexIndex V k) := tripledOf y.1

/-- Steps 1 and 2 of Definition 4.16 of TR26-179: the joint question distribution.  A tripled set
`E ∈ 𝓔(H,k)` is drawn uniformly, then `(E', A_in, A_mid) ~ 𝒥_out(E, q₁, q₂, β)`; Bob receives
`(E', A_in, A_mid)` and Alice receives `(E, A_in, A_mid)`. -/
def game1aQuestions (H : Hypergraph3 V) (k q₁ q₂ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [Nonempty (EdgeChoice H k)] :
    FDist (BobQuestion V k q₁ q₂ × AliceQuestion H k q₁ q₂) :=
  (FDist.uniform (EdgeChoice H k)).bind fun E =>
    (outerJoint (tripledOf E) q₁ q₂ β hβ).map fun z => ((z.1, z.2.1, z.2.2), (E, z.2.1, z.2.2))

/-- **Definition 4.16 of TR26-179**: the two-prover one-round game
`Game1a[H, k, q₁, q₂, r, β]`.

Bob is the `X`/`A` prover and Alice the `Y`/`B` prover (see the module docstring).  The verifier
accepts iff Alice's `r` coefficient vectors are jointly NAE-satisfying for her tripled set `E`
(Definition 4.10) and Bob's `i`-th answer is the restriction `f⁽ⁱ⁾|_{𝔽₂^{E'}}` of Alice's. -/
def game1a (H : Hypergraph3 V) (k q₁ q₂ r : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [Nonempty (EdgeChoice H k)] :
    Game (BobQuestion V k q₁ q₂) (AliceQuestion H k q₁ q₂)
      (AnswerTuple V k r) (AnswerTuple V k r) where
  q := game1aQuestions H k q₁ q₂ β hβ
  accept x y a b :=
    JointlyNAEVec (questionTripled y) b ∧ ∀ i : Fin r, a i = coordProj x.1 (b i)

@[simp] theorem game1a_accept (H : Hypergraph3 V) (k q₁ q₂ r : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [Nonempty (EdgeChoice H k)] (x : BobQuestion V k q₁ q₂) (y : AliceQuestion H k q₁ q₂)
    (a b : AnswerTuple V k r) :
    (game1a H k q₁ q₂ r β hβ).accept x y a b ↔
      JointlyNAEVec (questionTripled y) b ∧ ∀ i : Fin r, a i = coordProj x.1 (b i) :=
  Iff.rfl

/-! ### `Game1a` as a projection game

Definition 4.16 is a projection game: Bob's answer is a function of Alice's.  The one obstruction
to writing it as a `Games.ProjectionGame` verbatim is that a `ProjectionGame` has no
accept predicate in which to *reject* Alice, so the NAE constraint has to be moved into the
projection map.  `naeFixVec` does that: it repairs a non-NAE answer to a canonical NAE one, which
is a function of Alice's question alone, so the repaired game has the same value (this is
`value_game1aProj_eq`, and it is what Lemma 4.21 needs in order to apply [Rao11]). -/

/-- The canonical jointly NAE-satisfying tuple of a tripled set: Corollary 4.15's functional in
the first coordinate, zero elsewhere. -/
def canonicalNAEVec {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℕ) (E : Tripled ι) :
    Fin r → F2Vec ι :=
  fun t => if (t : ℕ) = 0 then firstVertexIndicator E else 0

/-- Corollary 4.15 of TR26-179, in coefficient-vector form: `canonicalNAEVec` is jointly
NAE-satisfying whenever there is at least one functional to put it in. -/
theorem jointlyNAEVec_canonicalNAEVec {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (hr : 0 < r) (E : Tripled ι) : JointlyNAEVec E (canonicalNAEVec r E) := by
  classical
  intro i
  have hzero : ∀ t : Fin r, (t : ℕ) ≠ 0 →
      nae3 (canonicalNAEVec r E t (E.vert i 0)) (canonicalNAEVec r E t (E.vert i 1))
        (canonicalNAEVec r E t (E.vert i 2)) = 0 := by
    intro t ht
    simp [canonicalNAEVec, ht, nae3]
  have hone : nae3 (canonicalNAEVec r E ⟨0, hr⟩ (E.vert i 0))
      (canonicalNAEVec r E ⟨0, hr⟩ (E.vert i 1))
      (canonicalNAEVec r E ⟨0, hr⟩ (E.vert i 2)) = 1 := by
    have h1 : firstVertexIndicator E (E.vert i 1) = 0 :=
      firstVertexIndicator_vert_ne_zero E i (by decide)
    have h2 : firstVertexIndicator E (E.vert i 2) = 0 :=
      firstVertexIndicator_vert_ne_zero E i (by decide)
    simp [canonicalNAEVec, h1, h2]
  rw [Finset.sum_eq_single (⟨0, hr⟩ : Fin r) (fun t _ ht => hzero t (by
    intro h0; exact ht (Fin.ext h0))) (fun h => absurd (Finset.mem_univ _) h)]
  exact hone

/-- The repair map of the projection-game presentation of Definition 4.16: leave a jointly
NAE-satisfying tuple alone, and replace any other tuple by the canonical one of Corollary 4.15. -/
def naeFixVec {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (E : Tripled ι)
    (a : Fin r → F2Vec ι) : Fin r → F2Vec ι := by
  classical
  exact if JointlyNAEVec E a then a else canonicalNAEVec r E

theorem naeFixVec_of_jointlyNAEVec {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    {E : Tripled ι} {a : Fin r → F2Vec ι} (h : JointlyNAEVec E a) : naeFixVec E a = a := by
  classical
  simp [naeFixVec, h]

theorem jointlyNAEVec_naeFixVec {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (hr : 0 < r)
    (E : Tripled ι) (a : Fin r → F2Vec ι) : JointlyNAEVec E (naeFixVec E a) := by
  classical
  by_cases h : JointlyNAEVec E a
  · simpa [naeFixVec, h] using h
  · simpa [naeFixVec, h] using jointlyNAEVec_canonicalNAEVec hr E

/-- **Definition 4.16 of TR26-179, as a projection game.**  Same question distribution and same
answer types as `game1a`; the projection sends Alice's tuple to its restriction to `𝔽₂^{E'}`,
after repairing a non-NAE tuple to the canonical NAE one of Corollary 4.15.  `value_game1aProj_eq`
says this has the same value as `game1a`. -/
def game1aProj (H : Hypergraph3 V) (k q₁ q₂ r : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [Nonempty (EdgeChoice H k)] :
    ProjectionGame (BobQuestion V k q₁ q₂) (AliceQuestion H k q₁ q₂)
      (AnswerTuple V k r) (AnswerTuple V k r) where
  q := game1aQuestions H k q₁ q₂ β hβ
  proj x y b := fun i => coordProj x.1 (naeFixVec (questionTripled y) b i)

/-- `Game1a` really is a projection game (the fact Lemma 4.21 needs in order to invoke [Rao11]):
the projection-game presentation `game1aProj` of Definition 4.16 has the same value as the
literal presentation `game1a`. -/
theorem value_game1aProj_eq (H : Hypergraph3 V) (k q₁ q₂ r : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [Nonempty (EdgeChoice H k)] (hr : 0 < r) :
    (game1aProj H k q₁ q₂ r β hβ).value = (game1a H k q₁ q₂ r β hβ).value := by
  classical
  refine le_antisymm ?_ ?_
  · refine ProjectionGame.value_le_of_forall_strategy _ (fun σ => ?_)
    refine le_trans (le_of_eq ?_)
      (Game.strategyValue_le_value (game1a H k q₁ q₂ r β hβ)
        (σ.1, fun y => naeFixVec (questionTripled y) (σ.2 y)))
    unfold ProjectionGame.winProb Game.winProb
    refine FDist.prob_congr _ (fun z => ?_)
    constructor
    · intro h
      exact ⟨jointlyNAEVec_naeFixVec hr _ _, fun i => congrFun h i⟩
    · intro h
      exact funext fun i => h.2 i
  · refine Games.Game.value_le_of_forall_strategy _ (fun σ => ?_)
    refine le_trans ?_ (ProjectionGame.strategyValue_le_value (game1aProj H k q₁ q₂ r β hβ) σ)
    unfold ProjectionGame.winProb Game.winProb
    refine FDist.prob_mono _ (fun z h => ?_)
    have hfix : naeFixVec (questionTripled z.2) (σ.2 z.2) = σ.2 z.2 :=
      naeFixVec_of_jointlyNAEVec h.1
    show σ.1 z.1 = (game1aProj H k q₁ q₂ r β hβ).proj z.1 z.2 (σ.2 z.2)
    funext i
    simp only [game1aProj, hfix]
    exact h.2 i

/-! ## Remark 4.17: `Game1a[H,k,…]` is the `k`-fold repetition of `Game1a[H,1,…]` -/

/-! ### The block dictionary on the question and answer spaces

The `k`-copy question and answer spaces of Definition 4.16 are `k`-fold products of the one-copy
ones.  These are the equivalences passed to `Games.Game.relabel`. -/

/-- Bob's question space at `k` copies is the `k`-fold product of his question space at one
copy. -/
def bobBlockEquiv (V : Type*) [Fintype V] [DecidableEq V] (k q₁ q₂ : ℕ) :
    BobQuestion V k q₁ q₂ ≃ (Fin k → BobQuestion V 1 q₁ q₂) where
  toFun x := fun c => (blockSetEquiv V k x.1 c, blockAdviceEquiv V k q₁ x.2.1 c,
    blockAdviceEquiv V k q₂ x.2.2 c)
  invFun f := ((blockSetEquiv V k).symm (fun c => (f c).1),
    (blockAdviceEquiv V k q₁).symm (fun c => (f c).2.1),
    (blockAdviceEquiv V k q₂).symm (fun c => (f c).2.2))
  left_inv x := by
    have h1 := (blockSetEquiv V k).symm_apply_apply x.1
    have h2 := (blockAdviceEquiv V k q₁).symm_apply_apply x.2.1
    have h3 := (blockAdviceEquiv V k q₂).symm_apply_apply x.2.2
    show ((blockSetEquiv V k).symm (blockSetEquiv V k x.1),
      (blockAdviceEquiv V k q₁).symm (blockAdviceEquiv V k q₁ x.2.1),
      (blockAdviceEquiv V k q₂).symm (blockAdviceEquiv V k q₂ x.2.2)) = x
    rw [h1, h2, h3]
  right_inv f := by
    funext c
    have h1 := (blockSetEquiv V k).apply_symm_apply (fun c => (f c).1)
    have h2 := (blockAdviceEquiv V k q₁).apply_symm_apply (fun c => (f c).2.1)
    have h3 := (blockAdviceEquiv V k q₂).apply_symm_apply (fun c => (f c).2.2)
    show (blockSetEquiv V k ((blockSetEquiv V k).symm (fun c => (f c).1)) c,
      blockAdviceEquiv V k q₁ ((blockAdviceEquiv V k q₁).symm (fun c => (f c).2.1)) c,
      blockAdviceEquiv V k q₂ ((blockAdviceEquiv V k q₂).symm (fun c => (f c).2.2)) c) = f c
    rw [h1, h2, h3]

@[simp] theorem bobBlockEquiv_apply (k q₁ q₂ : ℕ) (x : BobQuestion V k q₁ q₂) (c : Fin k) :
    bobBlockEquiv V k q₁ q₂ x c
      = (blockFinset x.1 c, blockAdviceEquiv V k q₁ x.2.1 c,
          blockAdviceEquiv V k q₂ x.2.2 c) := rfl

/-- Alice's question space at `k` copies is the `k`-fold product of her question space at one
copy. -/
def aliceBlockEquiv (H : Hypergraph3 V) (k q₁ q₂ : ℕ) :
    AliceQuestion H k q₁ q₂ ≃ (Fin k → AliceQuestion H 1 q₁ q₂) where
  toFun y := fun c => (blockEdgeEquiv H k y.1 c, blockAdviceEquiv V k q₁ y.2.1 c,
    blockAdviceEquiv V k q₂ y.2.2 c)
  invFun f := ((blockEdgeEquiv H k).symm (fun c => (f c).1),
    (blockAdviceEquiv V k q₁).symm (fun c => (f c).2.1),
    (blockAdviceEquiv V k q₂).symm (fun c => (f c).2.2))
  left_inv y := by
    have h1 := (blockEdgeEquiv H k).symm_apply_apply y.1
    have h2 := (blockAdviceEquiv V k q₁).symm_apply_apply y.2.1
    have h3 := (blockAdviceEquiv V k q₂).symm_apply_apply y.2.2
    show ((blockEdgeEquiv H k).symm (blockEdgeEquiv H k y.1),
      (blockAdviceEquiv V k q₁).symm (blockAdviceEquiv V k q₁ y.2.1),
      (blockAdviceEquiv V k q₂).symm (blockAdviceEquiv V k q₂ y.2.2)) = y
    rw [h1, h2, h3]
  right_inv f := by
    funext c
    have h1 := (blockEdgeEquiv H k).apply_symm_apply (fun c => (f c).1)
    have h2 := (blockAdviceEquiv V k q₁).apply_symm_apply (fun c => (f c).2.1)
    have h3 := (blockAdviceEquiv V k q₂).apply_symm_apply (fun c => (f c).2.2)
    show (blockEdgeEquiv H k ((blockEdgeEquiv H k).symm (fun c => (f c).1)) c,
      blockAdviceEquiv V k q₁ ((blockAdviceEquiv V k q₁).symm (fun c => (f c).2.1)) c,
      blockAdviceEquiv V k q₂ ((blockAdviceEquiv V k q₂).symm (fun c => (f c).2.2)) c) = f c
    rw [h1, h2, h3]

@[simp] theorem aliceBlockEquiv_apply (H : Hypergraph3 V) (k q₁ q₂ : ℕ)
    (y : AliceQuestion H k q₁ q₂) (c : Fin k) :
    aliceBlockEquiv H k q₁ q₂ y c
      = (blockEdgeEquiv H k y.1 c, blockAdviceEquiv V k q₁ y.2.1 c,
          blockAdviceEquiv V k q₂ y.2.2 c) := rfl

/-! ### The question distribution factorizes

The joint question law of Definition 4.16 at `k` copies is the `k`-fold product of the one-copy
law, transported along the block dictionary.  The proof peels the three layers of Definition 4.5
(uniform `E ∈ 𝓔(H,k)`, then `Thin_β`, then the advice) using `FDist.pi_bind_pi`, and applies the
corresponding block factorization from `Hardness.FourToOne.Outer.Product` at each. -/

/-- The assembly map of Remark 4.17: a `k`-tuple of one-copy question pairs, read as one `k`-copy
question pair. -/
def blockQuestionAssemble (H : Hypergraph3 V) (k q₁ q₂ : ℕ) :
    (Fin k → BobQuestion V 1 q₁ q₂ × AliceQuestion H 1 q₁ q₂)
      → BobQuestion V k q₁ q₂ × AliceQuestion H k q₁ q₂ :=
  fun z => ((bobBlockEquiv V k q₁ q₂).symm (fun c => (z c).1),
    (aliceBlockEquiv H k q₁ q₂).symm (fun c => (z c).2))

/-- Innermost layer of Remark 4.17: the advice tuples, for a fixed tripled set and thinning. -/
theorem advice_block_eq (H : Hypergraph3 V) (k q₁ q₂ : ℕ) (E : EdgeChoice H k)
    (S : Finset (VertexIndex V k)) :
    (FDist.pi (fun c : Fin k =>
        ((FDist.iid (uniformCoord (blockFinset S c)) q₁).prod
          (FDist.iid (uniformCoord (blockFinset S c)) q₂)).map
          (fun A => ((blockFinset S c, A.1, A.2),
            (blockEdgeEquiv H k E c, A.1, A.2))))).map
        (blockQuestionAssemble H k q₁ q₂)
      = ((FDist.iid (uniformCoord S) q₁).prod (FDist.iid (uniformCoord S) q₂)).map
        (fun A => ((S, A.1, A.2), (E, A.1, A.2))) := by
  classical
  rw [← FDist.pi_map_pi
      (fun c : Fin k => (FDist.iid (uniformCoord (blockFinset S c)) q₁).prod
        (FDist.iid (uniformCoord (blockFinset S c)) q₂))
      (fun c (A : (Fin q₁ → F2Vec (VertexIndex V 1)) × (Fin q₂ → F2Vec (VertexIndex V 1))) =>
        ((blockFinset S c, A.1, A.2), (blockEdgeEquiv H k E c, A.1, A.2))),
    FDist.pi_prod_pi, pi_iid_uniformCoord_eq, pi_iid_uniformCoord_eq,
    ← FDist.prod_map_pair, FDist.map_map, FDist.map_map, FDist.map_map]
  congr 1
  funext A
  have hb : (bobBlockEquiv V k q₁ q₂).symm
      (fun c => (blockFinset S c, blockAdviceEquiv V k q₁ A.1 c,
        blockAdviceEquiv V k q₂ A.2 c)) = (S, A.1, A.2) := by
    rw [Equiv.symm_apply_eq]
    funext c
    rfl
  have ha : (aliceBlockEquiv H k q₁ q₂).symm
      (fun c => (blockEdgeEquiv H k E c, blockAdviceEquiv V k q₁ A.1 c,
        blockAdviceEquiv V k q₂ A.2 c)) = (E, A.1, A.2) := by
    rw [Equiv.symm_apply_eq]
    funext c
    rfl
  exact Prod.ext hb ha

/-- Middle layer of Remark 4.17: the thinning `Thin_β`, for a fixed tripled set. -/
theorem outer_block_eq (H : Hypergraph3 V) (k q₁ q₂ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    (E : EdgeChoice H k) :
    (FDist.pi (fun c : Fin k =>
        (outerJoint (tripledOf (blockEdgeEquiv H k E c)) q₁ q₂ β hβ).map
          (fun z => ((z.1, z.2.1, z.2.2), (blockEdgeEquiv H k E c, z.2.1, z.2.2))))).map
        (blockQuestionAssemble H k q₁ q₂)
      = (outerJoint (tripledOf E) q₁ q₂ β hβ).map
          (fun z => ((z.1, z.2.1, z.2.2), (E, z.2.1, z.2.2))) := by
  classical
  have hb : ∀ c : Fin k,
      (outerJoint (tripledOf (blockEdgeEquiv H k E c)) q₁ q₂ β hβ).map
          (fun z => ((z.1, z.2.1, z.2.2), (blockEdgeEquiv H k E c, z.2.1, z.2.2)))
        = (thin β hβ (tripledOf (blockEdgeEquiv H k E c))).bind (fun S₁ =>
            ((FDist.iid (uniformCoord S₁) q₁).prod (FDist.iid (uniformCoord S₁) q₂)).map
              (fun A => ((S₁, A.1, A.2), (blockEdgeEquiv H k E c, A.1, A.2)))) := by
    intro c
    rw [outerJoint, FDist.map_bind]
    exact congrArg (FDist.bind _) (funext fun S₁ => FDist.map_map _ _ _)
  have hk : (outerJoint (tripledOf E) q₁ q₂ β hβ).map
        (fun z => ((z.1, z.2.1, z.2.2), (E, z.2.1, z.2.2)))
      = (thin β hβ (tripledOf E)).bind (fun S =>
          ((FDist.iid (uniformCoord S) q₁).prod (FDist.iid (uniformCoord S) q₂)).map
            (fun A => ((S, A.1, A.2), (E, A.1, A.2)))) := by
    rw [outerJoint, FDist.map_bind]
    exact congrArg (FDist.bind _) (funext fun S => FDist.map_map _ _ _)
  rw [hk, congrArg FDist.pi (funext hb), ← FDist.pi_bind_pi, pi_thin_eq,
    FDist.bind_map_eq_bind_comp, FDist.map_bind]
  refine congrArg (FDist.bind _) (funext fun S => ?_)
  simp only [blockSetEquiv_apply]
  exact advice_block_eq H k q₁ q₂ E S

/-- **Remark 4.17, question layer.**  The joint question distribution of `Game1a[H,k,…]` is the
`k`-fold product of that of `Game1a[H,1,…]`, transported along the block dictionary. -/
theorem game1aQuestions_eq_pi (H : Hypergraph3 V) (k q₁ q₂ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [Nonempty (EdgeChoice H k)] [Nonempty (EdgeChoice H 1)] :
    (FDist.pi (fun _ : Fin k => game1aQuestions H 1 q₁ q₂ β hβ)).map
        (blockQuestionAssemble H k q₁ q₂)
      = game1aQuestions H k q₁ q₂ β hβ := by
  classical
  have huni : FDist.uniform (Fin k → EdgeChoice H 1)
      = (FDist.uniform (EdgeChoice H k)).map (blockEdgeEquiv H k) :=
    (FDist.uniform_map_equiv (blockEdgeEquiv H k)).symm
  unfold game1aQuestions
  rw [← FDist.pi_bind_pi
      (fun _ : Fin k => FDist.uniform (EdgeChoice H 1))
      (fun _ (E₁ : EdgeChoice H 1) =>
        (outerJoint (tripledOf E₁) q₁ q₂ β hβ).map
          fun z => ((z.1, z.2.1, z.2.2), (E₁, z.2.1, z.2.2))),
    FDist.pi_uniform, huni, FDist.bind_map_eq_bind_comp, FDist.map_bind]
  exact congrArg (FDist.bind _) (funext fun E => outer_block_eq H k q₁ q₂ β hβ E)

/-! ### The acceptance predicate decomposes coordinatewise -/

/-- Being jointly NAE-satisfying (Definition 4.10) for `E ∈ 𝓔(H,k)` is the conjunction over the
`k` copies of being jointly NAE-satisfying for the single triple of that copy. -/
theorem jointlyNAEVec_block (H : Hypergraph3 V) (k r : ℕ) (E : EdgeChoice H k)
    (b : AnswerTuple V k r) :
    JointlyNAEVec (tripledOf E) b
      ↔ ∀ c : Fin k, JointlyNAEVec (tripledOf (blockEdgeEquiv H k E c))
          (blockAdviceEquiv V k r b c) := by
  constructor
  · intro h c _
    exact h c
  · intro h c
    exact h c ⟨0, Nat.zero_lt_one⟩

/-- Bob's projection constraint of Definition 4.16 decomposes coordinatewise. -/
theorem coordProj_block_iff (k r : ℕ) (S : Finset (VertexIndex V k))
    (a b : AnswerTuple V k r) :
    (∀ i : Fin r, a i = coordProj S (b i))
      ↔ ∀ c : Fin k, ∀ i : Fin r, blockAdviceEquiv V k r a c i
          = coordProj (blockFinset S c) (blockAdviceEquiv V k r b c i) := by
  constructor
  · intro h c i
    rw [blockAdviceEquiv_apply, blockAdviceEquiv_apply, ← blockVecEquiv_coordProj, h i]
  · intro h i
    refine (blockVecEquiv V k).injective ?_
    funext c
    have hci := h c i
    rw [blockAdviceEquiv_apply, blockAdviceEquiv_apply] at hci
    rw [blockVecEquiv_coordProj]
    exact hci

/-- **Remark 4.17 of TR26-179, as an identity of games.**  `Game1a[H,k,q₁,q₂,r,β]` *is* the
`k`-fold parallel repetition of `Game1a[H,1,q₁,q₂,r,β]`, relabelled along the block dictionary. -/
theorem game1a_eq_relabel (H : Hypergraph3 V) (k q₁ q₂ r : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [Nonempty (EdgeChoice H k)] [Nonempty (EdgeChoice H 1)] :
    game1a H k q₁ q₂ r β hβ
      = ((game1a H 1 q₁ q₂ r β hβ).parallelRepeat k).relabel
          (bobBlockEquiv V k q₁ q₂) (aliceBlockEquiv H k q₁ q₂)
          (blockAdviceEquiv V k r).symm (blockAdviceEquiv V k r).symm := by
  classical
  refine Games.Game.ext_fields ?_ ?_
  · have h1 : ((game1a H 1 q₁ q₂ r β hβ).parallelRepeat k).q
        = (FDist.iid (game1aQuestions H 1 q₁ q₂ β hβ) k).map
            (fun q => (Game.qx q, Game.qy q)) := rfl
    show game1aQuestions H k q₁ q₂ β hβ
      = (((game1a H 1 q₁ q₂ r β hβ).parallelRepeat k).q).map
          (fun z => ((bobBlockEquiv V k q₁ q₂).symm z.1, (aliceBlockEquiv H k q₁ q₂).symm z.2))
    rw [h1, FDist.map_map, FDist.iid_eq_pi]
    exact (game1aQuestions_eq_pi H k q₁ q₂ β hβ).symm
  · funext x y a b
    have hsplit : (∀ c : Fin k, (game1a H 1 q₁ q₂ r β hβ).accept
          (bobBlockEquiv V k q₁ q₂ x c) (aliceBlockEquiv H k q₁ q₂ y c)
          (blockAdviceEquiv V k r a c) (blockAdviceEquiv V k r b c))
        ↔ (JointlyNAEVec (questionTripled y) b ∧ ∀ i : Fin r, a i = coordProj x.1 (b i)) := by
      simp only [game1a_accept]
      rw [forall_and]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(jointlyNAEVec_block H k r y.1 b).2 h1,
          (coordProj_block_iff k r x.1 a b).2 h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(jointlyNAEVec_block H k r y.1 b).1 h1,
          (coordProj_block_iff k r x.1 a b).1 h2⟩
    exact propext hsplit.symm

/-- **Remark 4.17 of TR26-179**: `Game1a[H, k, q₁, q₂, r, β]` is the `k`-fold parallel repetition
of `Game1a[H, 1, q₁, q₂, r, β]`.  Stated at the level of values, which is all the proofs of
Lemmas 4.20 and 4.21 use. -/
theorem value_game1a_eq_value_parallelRepeat (H : Hypergraph3 V) (k q₁ q₂ r : ℕ) (β : NNReal)
    (hβ : β ≤ 1) [Nonempty (EdgeChoice H k)] [Nonempty (EdgeChoice H 1)] :
    (game1a H k q₁ q₂ r β hβ).value
      = ((game1a H 1 q₁ q₂ r β hβ).parallelRepeat k).value := by
  classical
  rw [game1a_eq_relabel H k q₁ q₂ r β hβ, Game.value_relabel]

/-! ## Lemma 4.18: completeness -/

/-- The `𝔽₂`-coefficient vector of a `Bool`-colouring of `𝒱(H)`, lifted to `𝒱(H,k) = [k] × 𝒱(H)`
(Definition 4.2).  This is the linear functional used by both provers in Lemma 4.18. -/
def colorVec (k : ℕ) (χ : V → Bool) : F2Vec (VertexIndex V k) :=
  fun p => if χ p.2 then 1 else 0

theorem colorVec_injective_on (k : ℕ) (χ : V → Bool) {p q : VertexIndex V k}
    (h : colorVec k χ p = colorVec k χ q) : χ p.2 = χ q.2 := by
  by_contra hne
  unfold colorVec at h
  rcases Bool.eq_false_or_eq_true (χ p.2) with hp | hp <;>
    rcases Bool.eq_false_or_eq_true (χ q.2) with hq | hq <;>
    simp [hp, hq] at h hne

/-- Every vertex of an edge of `H` is one of the three enumerated vertices of that edge
(Remark 4.3 of TR26-179). -/
theorem exists_tripleEnum_eq {e : Finset V} (he : e.card = 3) {x : V} (hx : x ∈ e) :
    ∃ j : Fin 3, tripleEnum e he j = x := by
  have := (image_tripleEnum e he) ▸ hx
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 this
  exact ⟨j, hj⟩

/-- The main step of Lemma 4.18 of TR26-179: a proper 2-colouring makes the NAE predicate of
Definition 4.9 evaluate to `1` on every triple of every `E ∈ 𝓔(H,k)`. -/
theorem nae3_colorVec_eq_one {H : Hypergraph3 V} {k : ℕ} {χ : V → Bool}
    (hχ : IsColoring H χ)
    (E : EdgeChoice H k) (i : Fin (tripledOf E).numTriples) :
    nae3 (colorVec k χ ((tripledOf E).vert i 0)) (colorVec k χ ((tripledOf E).vert i 1))
      (colorVec k χ ((tripledOf E).vert i 2)) = 1 := by
  classical
  set e : Finset V := (E i).1 with he'
  have hmem : e ∈ H.edges := (E i).2
  have hcard : e.card = 3 := H.card_eq_three e hmem
  rw [nae3_eq_one_iff]
  rintro ⟨h01, h12⟩
  refine hχ e hmem ?_
  intro x hx y hy
  obtain ⟨jx, rfl⟩ := exists_tripleEnum_eq hcard hx
  obtain ⟨jy, rfl⟩ := exists_tripleEnum_eq hcard hy
  have hval : ∀ j : Fin 3, χ (tripleEnum e hcard j) = χ (tripleEnum e hcard 0) := by
    have h01' : χ (tripleEnum e hcard 0) = χ (tripleEnum e hcard 1) :=
      colorVec_injective_on k χ h01
    have h12' : χ (tripleEnum e hcard 1) = χ (tripleEnum e hcard 2) :=
      colorVec_injective_on k χ h12
    intro j
    fin_cases j
    · rfl
    · exact h01'.symm
    · exact (h01'.trans h12').symm
  rw [hval jx, hval jy]

/-- Alice's strategy in Lemma 4.18 of TR26-179: ignore the advice and answer with the linear
functional encoding the 2-colouring. -/
def completenessAlice (H : Hypergraph3 V) (k q₁ q₂ r : ℕ) (χ : V → Bool) :
    AliceQuestion H k q₁ q₂ → AnswerTuple V k r :=
  fun _ _ => colorVec k χ

/-- Bob's strategy in Lemma 4.18 of TR26-179: the same functional, restricted to `𝔽₂^{E'}`. -/
def completenessBob (V : Type*) [Fintype V] [LinearOrder V] (k q₁ q₂ r : ℕ) (χ : V → Bool) :
    BobQuestion V k q₁ q₂ → AnswerTuple V k r :=
  fun x _ => coordProj x.1 (colorVec k χ)

/-- **Lemma 4.18 (Game1a completeness) of TR26-179**: for a 2-colourable 3-uniform hypergraph `H`,
`val(Game1a[H, k, q₁, q₂, 1, β]) = 1`. -/
theorem value_game1a_eq_one_of_twoColorable {H : Hypergraph3 V} {k q₁ q₂ : ℕ} {β : NNReal}
    (hβ : β ≤ 1) [Nonempty (EdgeChoice H k)]
    (h2 : IsTwoColorable H) :
    (game1a H k q₁ q₂ 1 β hβ).value = 1 := by
  classical
  obtain ⟨χ, hχ⟩ := h2
  refine le_antisymm (Games.Game.value_le_one _) ?_
  set σ : Strategy (BobQuestion V k q₁ q₂) (AliceQuestion H k q₁ q₂)
      (AnswerTuple V k 1) (AnswerTuple V k 1) :=
    (completenessBob V k q₁ q₂ 1 χ, completenessAlice H k q₁ q₂ 1 χ) with hσ
  have hall : ∀ z : BobQuestion V k q₁ q₂ × AliceQuestion H k q₁ q₂,
      (game1a H k q₁ q₂ 1 β hβ).wins z.1 z.2 (σ.1 z.1) (σ.2 z.2) := by
    intro z
    refine ⟨?_, ?_⟩
    · intro i
      have h := nae3_colorVec_eq_one hχ z.2.1 i
      simpa [hσ, completenessAlice] using h
    · intro i
      rfl
  have hwin : (game1a H k q₁ q₂ 1 β hβ).winProb σ = 1 := by
    unfold Game.winProb
    rw [FDist.prob_congr _ (fun z => iff_of_true (hall z) trivial)]
    exact FDist.prob_true _
  rw [← hwin]
  exact Game.strategyValue_le_value _ σ

/-! ## Lemma 4.19: the base game `Game1a[H,1,0,0,r,1]` -/

-- Lemma 4.19, proved below as `value_game1a_base_le`, is the counting argument of the paper, in
-- three ingredients:
--   (a) with `q₁ = q₂ = 0` and `β = 1`, `game1aQuestions H 1 0 0 1` is the pushforward of
--       `uniform (EdgeChoice H 1) × uniform (Fin 3)` (the thinning keeps exactly one uniformly
--       random vertex of the single triple, and there is no advice);
--   (b) Bob's strategy `σ.1` is read as the `2^r`-colouring `v ↦ (σ.1 ({v},∅,∅) t v)ₜ` of `𝒱(H)`,
--       and `NoCasePow H 2 r ε` makes an `ε` fraction of the edges monochromatic;
--   (c) on a monochromatic edge, Alice's tuple being jointly NAE-satisfying forces a disagreement
--       at one of the three vertices (`JointlyNAEVec` evaluates to `1`, while three equal Bob
--       answers would make every `nae3` term `0`), and that vertex is Bob's question with
--       probability `1/3`.
-- Step (c) is `exists_vert_ne_of_jointlyNAEVec` below; (a) and (b) are the next two subsections.
/-- Step (c) of Lemma 4.19 of TR26-179: if Alice's tuple is jointly NAE-satisfying for `E`
and Bob's answers agree at all three vertices of a triple with a *single* vector `c` (the
monochromatic case), then Alice and Bob must disagree at one of the three vertices. -/
theorem exists_vert_ne_of_jointlyNAEVec {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    {E : Tripled ι} {b : Fin r → F2Vec ι} (hb : JointlyNAEVec E b) (i : Fin E.numTriples)
    (c : Fin r → ZMod 2) :
    ∃ j : Fin 3, ∃ t : Fin r, b t (E.vert i j) ≠ c t := by
  classical
  by_contra hcon
  push_neg at hcon
  have h0 : ∀ t : Fin r, b t (E.vert i 0) = c t := fun t => hcon 0 t
  have h1 : ∀ t : Fin r, b t (E.vert i 1) = c t := fun t => hcon 1 t
  have h2 : ∀ t : Fin r, b t (E.vert i 2) = c t := fun t => hcon 2 t
  have hsum := hb i
  have : ∑ t : Fin r, nae3 (b t (E.vert i 0)) (b t (E.vert i 1)) (b t (E.vert i 2))
      = (0 : ZMod 2) := by
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [h0 t, h1 t, h2 t]
    have hz : ∀ z : ZMod 2, nae3 z z z = 0 := by decide
    exact hz (c t)
  rw [this] at hsum
  exact absurd hsum (by decide)

/-! ### Ingredient (a): the `q₁ = q₂ = 0`, `β = 1` collapse of `𝒥_out` -/

/-- The unique empty advice tuple (`q₁ = 0` or `q₂ = 0` in Definition 4.5 of TR26-179). -/
def emptyAdvice (ι : Type*) : Fin 0 → F2Vec ι := fun i => Fin.elim0 i

theorem eq_emptyAdvice {ι : Type*} (A : Fin 0 → F2Vec ι) : A = emptyAdvice ι :=
  funext fun i => Fin.elim0 i

/-- With no advice, `𝒥_out(E, 0, 0, β)` is just the thinning `Thin_β(E)` (Definition 4.5 of
TR26-179). -/
theorem outerJoint_zero_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Tripled ι) (β : NNReal) (hβ : β ≤ 1) :
    outerJoint E 0 0 β hβ
      = (thin β hβ E).map (fun S => (S, emptyAdvice ι, emptyAdvice ι)) := by
  classical
  have hk : (fun S : Finset ι =>
      ((FDist.iid (uniformCoord S) 0).prod (FDist.iid (uniformCoord S) 0)).map
        (fun A => (S, A.1, A.2)))
      = fun S : Finset ι => FDist.pure (S, emptyAdvice ι, emptyAdvice ι) := by
    funext S
    have hconst : (fun A : (Fin 0 → F2Vec ι) × (Fin 0 → F2Vec ι) => (S, A.1, A.2))
        = fun _ => (S, emptyAdvice ι, emptyAdvice ι) := by
      funext A
      rw [eq_emptyAdvice A.1, eq_emptyAdvice A.2]
    rw [hconst, FDist.map_const]
  rw [outerJoint, hk, FDist.bind_pure_comp]

/-- `𝓔(H,1)` has a single triple, so every index into it is the same. -/
theorem eq_of_edgeChoice_one {H : Hypergraph3 V} {Ec : EdgeChoice H 1}
    (i i' : Fin (tripledOf Ec).numTriples) : i = i' := by
  have h1 : (i : ℕ) < 1 := i.isLt
  have h2 : (i' : ℕ) < 1 := i'.isLt
  exact Fin.ext (by omega)

/-- Definition 4.4 of TR26-179 at `β = 1` on a single triple: the thinning keeps exactly one
uniformly random vertex of that triple, so every singleton `{v_{i,j}}` has probability `≥ 1/3`. -/
theorem thin_one_singleton_ge {H : Hypergraph3 V} (Ec : EdgeChoice H 1)
    (i : Fin (tripledOf Ec).numTriples) (j : Fin 3) :
    (3 : NNReal)⁻¹ ≤ (thin 1 le_rfl (tripledOf Ec)).p {(tripledOf Ec).vert i j} := by
  classical
  set c₀ : Fin (tripledOf Ec).numTriples → Option (Fin 3) := fun _ => some j with hc₀
  have hset : thinSet (tripledOf Ec) c₀ = {(tripledOf Ec).vert i j} := by
    ext v
    simp only [thinSet, Finset.mem_biUnion, Finset.mem_univ, true_and, hc₀]
    constructor
    · rintro ⟨i', hi'⟩
      have : i' = i := eq_of_edgeChoice_one _ _
      subst this
      simpa using hi'
    · intro hv
      exact ⟨i, by simpa using hv⟩
  have hmass : (thinChoices 1 le_rfl (tripledOf Ec).numTriples).p c₀ = (3 : NNReal)⁻¹ := by
    rw [thinChoices, FDist.iid_apply_pointwise]
    have hterm : ∀ i' : Fin (tripledOf Ec).numTriples,
        (thinChoice 1 le_rfl).p (c₀ i') = (3 : NNReal)⁻¹ := by
      intro i'
      rw [hc₀, thinChoice_some, one_div]
    rw [Finset.prod_congr rfl (fun i' _ => hterm i'), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    show ((3 : NNReal)⁻¹) ^ (1 : ℕ) = (3 : NNReal)⁻¹
    rw [pow_one]
  rw [thin, FDist.map_apply, FDist.probNNReal, ← hset, ← hmass]
  refine le_trans (le_of_eq (by simp : (thinChoices 1 le_rfl (tripledOf Ec).numTriples).p c₀
    = (if thinSet (tripledOf Ec) c₀ = thinSet (tripledOf Ec) c₀ then
        (thinChoices 1 le_rfl (tripledOf Ec).numTriples).p c₀ else 0))) ?_
  exact Finset.single_le_sum (f := fun c => if thinSet (tripledOf Ec) c = thinSet (tripledOf Ec) c₀
    then (thinChoices 1 le_rfl (tripledOf Ec).numTriples).p c else 0)
    (fun c _ => by positivity) (Finset.mem_univ c₀)

/-- A point mass is a lower bound for the probability of any event it satisfies. -/
theorem p_le_prob {α : Type*} [Fintype α] (μ : FDist α) (Q : α → Prop) [DecidablePred Q]
    (a : α) (ha : Q a) : (μ.p a : ℝ) ≤ μ.prob Q := by
  classical
  rw [FDist.prob, FDist.probNNReal]
  refine (NNReal.coe_le_coe).2 ?_
  refine le_trans (le_of_eq (by simp [ha] : μ.p a = (if Q a then μ.p a else 0))) ?_
  exact Finset.single_le_sum (f := fun x => if Q x then μ.p x else 0)
    (fun x _ => by positivity) (Finset.mem_univ a)

/-! ### Ingredient (b): Bob's strategy as a `2^r`-colouring -/

/-- The `2^r`-colouring of `𝒱(H)` read off a `Game1a[H,1,0,0,r,1]` strategy for Bob
(ingredient (b) of Lemma 4.19 of TR26-179): the colour of `v` is Bob's answer tuple at the
question `({(0,v)}, ∅, ∅)`, evaluated at `(0,v)`. -/
def bobColoring {r : ℕ}
    (bobStrat : BobQuestion V 1 0 0 → AnswerTuple V 1 r) : V → (Fin r → ZMod 2) :=
  fun v t => bobStrat ({((0 : Fin 1), v)}, emptyAdvice _, emptyAdvice _) t ((0 : Fin 1), v)

open Probability Games.Rao
open scoped Classical in
/-- `𝓔(H,1)` is in bijection with the edges of `H` (Definition 4.2 of TR26-179 at `k = 1`), so
the uniform measure on `EdgeChoice H 1` computes `monochromaticFraction`. -/
theorem prob_uniform_edgeChoice_one {H : Hypergraph3 V} [Nonempty (EdgeChoice H 1)]
    {C : Type*} (χ : V → C) :
    (FDist.uniform (EdgeChoice H 1)).prob
        (fun Ec : EdgeChoice H 1 => IsMonochromatic χ (Ec 0).1)
      = monochromaticFraction H χ := by
  classical
  rw [FDist.uniform_prob_eq_average_indicator, monochromaticFraction]
  have hcardE : Fintype.card (EdgeChoice H 1) = H.edges.card := by
    have hE : Fintype.card (EdgeChoice H 1)
        = Fintype.card (Fin 1 → {e : Finset V // e ∈ H.edges}) := rfl
    rw [hE, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, pow_one]
  have hnum : (∑ Ec : EdgeChoice H 1, if IsMonochromatic χ (Ec 0).1 then (1 : ℝ) else 0)
      = ((H.edges.filter (IsMonochromatic χ)).card : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.card_bij (fun Ec _ => (Ec 0).1) ?_ ?_ ?_
    · intro Ec hEc
      exact Finset.mem_filter.2 ⟨(Ec 0).2, (Finset.mem_filter.1 hEc).2⟩
    · intro Ec _ Ec' _ h
      funext i
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
      subst hi
      exact Subtype.ext h
    · intro e he
      obtain ⟨he1, he2⟩ := Finset.mem_filter.1 he
      exact ⟨fun _ => ⟨e, he1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, he2⟩, rfl⟩
  rw [hnum, hcardE]

/-- **Lemma 4.19 of TR26-179**: if in every `2^r`-colouring of `H` at least an `ε` fraction of the
edges are monochromatic, then `val(Game1a[H, 1, 0, 0, r, 1]) ≤ 1 - ε/3`.

The proof is the paper's counting argument: read Bob's strategy as the `2^r`-colouring
`bobColoring`, take an edge that the colouring makes monochromatic, and observe that Alice's tuple
being jointly NAE-satisfying (`exists_vert_ne_of_jointlyNAEVec`) forces a disagreement at one of
the three vertices — which is Bob's question with probability `1/3`
(`thin_one_singleton_ge`). -/
theorem value_game1a_base_le {H : Hypergraph3 V} {r : ℕ} {ε : ℝ} [Nonempty (EdgeChoice H 1)]
    (hr : 0 < r) (hε : 0 < ε)
    (hH : NoCasePow H 2 r ε) :
    (game1a H 1 0 0 r (1 : NNReal) le_rfl).value ≤ 1 - ε / 3 := by
  classical
  refine Games.Game.value_le_of_forall_strategy _ (fun σ => ?_)
  set χ : V → (Fin r → ZMod 2) := bobColoring σ.1 with hχ
  have hmono : ε ≤ (FDist.uniform (EdgeChoice H 1)).prob
      (fun Ec : EdgeChoice H 1 => IsMonochromatic χ (Ec 0).1) := by
    rw [prob_uniform_edgeChoice_one χ]
    exact hH χ
  set μ := game1aQuestions H 1 0 0 (1 : NNReal) le_rfl with hμ
  set Wn : BobQuestion V 1 0 0 × AliceQuestion H 1 0 0 → Prop := fun z =>
    (game1a H 1 0 0 r (1 : NNReal) le_rfl).wins z.1 z.2 (σ.1 z.1) (σ.2 z.2) with hWn
  -- the per-edge rejection bound
  have hper : ∀ Ec : EdgeChoice H 1, IsMonochromatic χ (Ec 0).1 →
      (1 : ℝ) / 3 ≤ (thin 1 le_rfl (tripledOf Ec)).prob (fun S => ¬ Wn
        ((S, emptyAdvice (VertexIndex V 1), emptyAdvice (VertexIndex V 1)),
          (Ec, emptyAdvice (VertexIndex V 1), emptyAdvice (VertexIndex V 1)))) := by
    intro Ec hEc
    set b : AnswerTuple V 1 r :=
      σ.2 (Ec, emptyAdvice (VertexIndex V 1), emptyAdvice (VertexIndex V 1)) with hb
    by_cases hnae : JointlyNAEVec (tripledOf Ec) b
    · -- Alice is NAE-satisfying: some vertex of the triple disagrees with the colour
      have hipos : 0 < (tripledOf Ec).numTriples := by norm_num
      set i : Fin (tripledOf Ec).numTriples := ⟨0, hipos⟩ with hi
      set c : Fin r → ZMod 2 := χ ((tripledOf Ec).vert i 0).2 with hc
      have hvert : ∀ j : Fin 3, χ ((tripledOf Ec).vert i j).2 = c := by
        intro j
        rw [hc]
        have hidx : (Ec : Fin 1 → {e : Finset V // e ∈ H.edges}) i = Ec 0 := by
          congr 1
        have hmem : ∀ j' : Fin 3, ((tripledOf Ec).vert i j').2 ∈ (Ec 0).1 := by
          intro j'
          show tripleEnum (Ec i).1 (H.card_eq_three _ (Ec i).2) j' ∈ (Ec 0).1
          rw [← hidx]
          exact tripleEnum_mem _ _ _
        exact hEc _ (hmem j) _ (hmem 0)
      obtain ⟨j, t, hjt⟩ := exists_vert_ne_of_jointlyNAEVec hnae i c
      set v : VertexIndex V 1 := (tripledOf Ec).vert i j with hv
      have hlose : ¬ Wn ((({v} : Finset (VertexIndex V 1)), emptyAdvice (VertexIndex V 1),
          emptyAdvice (VertexIndex V 1)),
          (Ec, emptyAdvice (VertexIndex V 1), emptyAdvice (VertexIndex V 1))) := by
        rintro ⟨-, hproj⟩
        have hval : σ.1 (({v} : Finset (VertexIndex V 1)), emptyAdvice (VertexIndex V 1),
              emptyAdvice (VertexIndex V 1)) t v
            = coordProj ({v} : Finset (VertexIndex V 1)) (b t) v := congrFun (hproj t) v
        have hvS : v ∈ ({v} : Finset (VertexIndex V 1)) := Finset.mem_singleton_self v
        have hrhs : coordProj ({v} : Finset (VertexIndex V 1)) (b t) v = b t v := by
          simp [hvS]
        have hv0 : v = ((0 : Fin 1), v.2) := by
          rw [hv]
          exact Prod.ext (Subsingleton.elim _ _) rfl
        have hlhs : σ.1 (({v} : Finset (VertexIndex V 1)), emptyAdvice (VertexIndex V 1),
            emptyAdvice (VertexIndex V 1)) t v = c t := by
          have hcv : χ v.2 = c := by rw [hv]; exact hvert j
          have hbc : bobColoring σ.1 v.2 t
              = σ.1 (({((0 : Fin 1), v.2)} : Finset (VertexIndex V 1)),
                  emptyAdvice (VertexIndex V 1), emptyAdvice (VertexIndex V 1)) t
                ((0 : Fin 1), v.2) := rfl
          rw [← hcv, hχ, hbc, ← hv0]
        rw [hrhs, hlhs] at hval
        exact hjt hval.symm
      refine le_trans ?_ (p_le_prob _ _ ({v} : Finset (VertexIndex V 1)) hlose)
      have h3 := thin_one_singleton_ge Ec i j
      have h3' : ((3 : NNReal)⁻¹ : ℝ)
          ≤ ((thin 1 le_rfl (tripledOf Ec)).p ({v} : Finset (VertexIndex V 1)) : ℝ) := by
        rw [hv]
        exact_mod_cast h3
      refine le_trans (le_of_eq ?_) h3'
      push_cast
      norm_num
    · -- Alice is not NAE-satisfying: the verifier rejects always
      have hall : ∀ S : Finset (VertexIndex V 1), ¬ Wn
          ((S, emptyAdvice (VertexIndex V 1), emptyAdvice (VertexIndex V 1)),
            (Ec, emptyAdvice (VertexIndex V 1), emptyAdvice (VertexIndex V 1))) := by
        intro S hS
        exact hnae hS.1
      have : (thin 1 le_rfl (tripledOf Ec)).prob (fun S => ¬ Wn
          ((S, emptyAdvice (VertexIndex V 1), emptyAdvice (VertexIndex V 1)),
            (Ec, emptyAdvice (VertexIndex V 1), emptyAdvice (VertexIndex V 1)))) = 1 := by
        rw [FDist.prob_congr _ (fun S => iff_of_true (hall S) trivial)]
        exact FDist.prob_true _
      rw [this]
      norm_num
  -- integrate over the edge
  have hbig : (1 : ℝ) / 3 * (FDist.uniform (EdgeChoice H 1)).prob
      (fun Ec : EdgeChoice H 1 => IsMonochromatic χ (Ec 0).1) ≤ μ.prob (fun z => ¬ Wn z) := by
    rw [hμ, game1aQuestions, FDist.prob_bind]
    have hrewrite : ∀ Ec : EdgeChoice H 1,
        ((outerJoint (tripledOf Ec) 0 0 (1 : NNReal) le_rfl).map
            (fun z => ((z.1, z.2.1, z.2.2), (Ec, z.2.1, z.2.2)))).prob (fun z => ¬ Wn z)
          = (thin 1 le_rfl (tripledOf Ec)).prob (fun S => ¬ Wn
              ((S, emptyAdvice (VertexIndex V 1), emptyAdvice (VertexIndex V 1)),
                (Ec, emptyAdvice (VertexIndex V 1), emptyAdvice (VertexIndex V 1)))) := by
      intro Ec
      rw [FDist.prob_map_preimage, outerJoint_zero_zero, FDist.prob_map_preimage]
    have hleft : (1 : ℝ) / 3 * (FDist.uniform (EdgeChoice H 1)).prob
        (fun Ec : EdgeChoice H 1 => IsMonochromatic χ (Ec 0).1)
        = ∑ Ec : EdgeChoice H 1, ((FDist.uniform (EdgeChoice H 1)).p Ec : ℝ) *
            (if IsMonochromatic χ (Ec 0).1 then (1 : ℝ) / 3 else 0) := by
      rw [FDist.prob, FDist.probNNReal, NNReal.coe_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Ec _ => ?_
      by_cases h : IsMonochromatic χ (Ec 0).1 <;> simp [h, mul_comm]
    rw [hleft]
    refine Finset.sum_le_sum fun Ec _ => ?_
    rw [hrewrite Ec]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases h : IsMonochromatic χ (Ec 0).1
    · rw [if_pos h]
      exact hper Ec h
    · rw [if_neg h]
      exact FDist.prob_nonneg _ _
  have hnot : μ.prob (fun z => ¬ Wn z) = 1 - μ.prob Wn := FDist.prob_not_eq_one_sub_prob _ _
  have hwin : (game1a H 1 0 0 r (1 : NNReal) le_rfl).winProb σ = μ.prob Wn := rfl
  rw [hwin]
  rw [hnot] at hbig
  linarith

/-! ## Lemma 4.20: the advice and constantly many repetitions -/

/-- **The corrected arithmetic of the proof of Lemma 4.20 of TR26-179.**  If `x ∈ [0,1]` and
`k·x ≥ 1`, then `(1-x)^k ≤ e^{-kx} ≤ e^{-1} < 1/2`.

The paper displays this as `1 - (1 - 2^{-q}β)^k ≥ 1 - 2^{-k·2^{q}β^{-1}}`, with the exponent
inverted; the correct estimate has exponent `k·2^{-q}β`, and it is exactly the stated hypothesis
`k ≥ 2^{q}β^{-1}` — i.e. `k·2^{-q}β ≥ 1` — that yields the `1/2`.  See
`one_sub_pow_gt_half_of_le` for the form the proof of Lemma 4.20 uses. -/
theorem pow_one_sub_lt_half {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) (hk : 1 ≤ (k : ℝ) * x) :
    (1 - x) ^ k < 1 / 2 := by
  have hexp : (1 : ℝ) - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have h1 : (1 - x) ^ k ≤ Real.exp (-x) ^ k := pow_le_pow_left₀ (by linarith) hexp k
  have h2 : Real.exp (-x) ^ k = Real.exp (-((k : ℝ) * x)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h3 : Real.exp (-((k : ℝ) * x)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  have h4 : Real.exp (-1) < 1 / 2 := by
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [Real.exp_neg, inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith
  linarith [h1, h2 ▸ h1, h3]

/-- **Lemma 4.20 of TR26-179, the "some triple is critical" estimate.**  A triple is critical with
probability `x = 2^{-q}β` independently across the `k` triples, so the probability that at least
one is critical is `1 - (1-x)^k > 1/2` as soon as `k·2^{-q}·β ≥ 1`, i.e. `k ≥ 2^{q}β^{-1}`. -/
theorem one_sub_pow_gt_half_of_le {q k : ℕ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hk : (2 : ℝ) ^ q * β⁻¹ ≤ k) :
    1 / 2 < 1 - (1 - (2 : ℝ) ^ (-(q : ℝ)) * β) ^ k := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have h2 : (2 : ℝ) ^ (-(q : ℝ)) = ((2 : ℝ) ^ q)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have hx1 : (2 : ℝ) ^ (-(q : ℝ)) * β ≤ 1 := by
    rw [h2]
    calc ((2 : ℝ) ^ q)⁻¹ * β ≤ ((2 : ℝ) ^ q)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hβ1 (by positivity)
      _ ≤ 1 := by
          rw [mul_one]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hk' : 1 ≤ (k : ℝ) * ((2 : ℝ) ^ (-(q : ℝ)) * β) := by
    rw [h2]
    have h := mul_le_mul_of_nonneg_right hk (mul_pos (inv_pos.2 hp) hβ0).le
    have hlhs : (2 : ℝ) ^ q * β⁻¹ * (((2 : ℝ) ^ q)⁻¹ * β) = 1 := by
      field_simp
    rw [hlhs] at h
    exact h
  linarith [pow_one_sub_lt_half hx1 k hk']

/-! ### Point masses of the outer question law -/

/-- The point mass of `𝒥_out` (Definition 4.5 of TR26-179): the thinning and the two advice
tuples are independent given the thinning. -/
theorem outerJoint_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Tripled ι) (q₁ q₂ : ℕ)
    {β : NNReal} (hβ : β ≤ 1) (S : Finset ι) (A₁ : Fin q₁ → F2Vec ι) (A₂ : Fin q₂ → F2Vec ι) :
    (outerJoint E q₁ q₂ β hβ).p (S, A₁, A₂)
      = (thin β hβ E).p S * ((FDist.iid (uniformCoord S) q₁).p A₁
          * (FDist.iid (uniformCoord S) q₂).p A₂) := by
  classical
  rw [← outerJoint_probNNReal_adviceEvent_and_fst E q₁ q₂ hβ A₁ A₂ S,
    ← FDist.probNNReal_singleton (outerJoint E q₁ q₂ β hβ) (S, A₁, A₂)]
  refine FDist.probNNReal_congr _ (fun x => ?_)
  constructor
  · rintro rfl
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact Prod.ext h3 (Prod.ext h1 h2)

/-- The point mass of the joint question law of Definition 4.16: the two provers see the *same*
advice, so a question pair whose two advice tuples disagree has probability zero. -/
theorem game1aQuestions_apply (H : Hypergraph3 V) (k q₁ q₂ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [Nonempty (EdgeChoice H k)] (S : Finset (VertexIndex V k)) (E : EdgeChoice H k)
    (a₁ b₁ : Fin q₁ → F2Vec (VertexIndex V k))
    (a₂ b₂ : Fin q₂ → F2Vec (VertexIndex V k)) :
    (game1aQuestions H k q₁ q₂ β hβ).p ((S, a₁, a₂), (E, b₁, b₂))
      = if a₁ = b₁ ∧ a₂ = b₂ then
          (FDist.uniform (EdgeChoice H k)).p E
            * (outerJoint (tripledOf E) q₁ q₂ β hβ).p (S, a₁, a₂)
        else 0 := by
  classical
  rw [game1aQuestions, FDist.bind_apply]
  have hterm : ∀ E' : EdgeChoice H k,
      (FDist.uniform (EdgeChoice H k)).p E'
          * (((outerJoint (tripledOf E') q₁ q₂ β hβ).map
              fun z => ((z.1, z.2.1, z.2.2), (E', z.2.1, z.2.2))).p ((S, a₁, a₂), (E, b₁, b₂)))
        = if E' = E then
            (if a₁ = b₁ ∧ a₂ = b₂ then
              (FDist.uniform (EdgeChoice H k)).p E
                * (outerJoint (tripledOf E) q₁ q₂ β hβ).p (S, a₁, a₂) else 0)
          else 0 := by
    intro E'
    by_cases hE : E' = E
    · subst hE
      rw [if_pos rfl, FDist.map_apply]
      by_cases ha : a₁ = b₁ ∧ a₂ = b₂
      · obtain ⟨rfl, rfl⟩ := ha
        rw [if_pos ⟨rfl, rfl⟩]
        congr 1
        rw [← FDist.probNNReal_singleton (outerJoint (tripledOf E') q₁ q₂ β hβ) (S, a₁, a₂)]
        refine FDist.probNNReal_congr _ (fun w => ?_)
        constructor
        · intro h
          have h1 : w.1 = S := congrArg (fun u => u.1.1) h
          have h2 : w.2.1 = a₁ := congrArg (fun u => u.1.2.1) h
          have h3 : w.2.2 = a₂ := congrArg (fun u => u.1.2.2) h
          exact Prod.ext h1 (Prod.ext h2 h3)
        · rintro rfl
          rfl
      · rw [if_neg ha, mul_eq_zero]
        refine Or.inr ?_
        unfold FDist.probNNReal
        refine Finset.sum_eq_zero (fun w _ => ?_)
        refine if_neg (fun h => ha ?_)
        have h2 : w.2.1 = a₁ := congrArg (fun u => u.1.2.1) h
        have h3 : w.2.2 = a₂ := congrArg (fun u => u.1.2.2) h
        have h4 : w.2.1 = b₁ := congrArg (fun u => u.2.2.1) h
        have h5 : w.2.2 = b₂ := congrArg (fun u => u.2.2.2) h
        exact ⟨h2 ▸ h4, h3 ▸ h5⟩
    · rw [if_neg hE, FDist.map_apply, mul_eq_zero]
      refine Or.inr ?_
      unfold FDist.probNNReal
      refine Finset.sum_eq_zero (fun w _ => ?_)
      exact if_neg (fun h => hE (congrArg (fun u => u.2.1) h))
  rw [Finset.sum_congr rfl (fun E' _ => hterm E'), Finset.sum_ite_eq' Finset.univ E]
  simp

/-! ### Point masses of `Thin_β` on a single triple -/

/-- On a one-triple set the constant choice `some j` keeps exactly the `j`-th vertex. -/
theorem thinSet_const_some {H : Hypergraph3 V} (Ec : EdgeChoice H 1)
    (i : Fin (tripledOf Ec).numTriples) (j : Fin 3) :
    thinSet (tripledOf Ec) (fun _ => some j) = {(tripledOf Ec).vert i j} := by
  classical
  ext v
  simp only [thinSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i', hi'⟩
    have : i' = i := eq_of_edgeChoice_one _ _
    subst this
    simpa using hi'
  · intro hv
    exact ⟨i, by simpa using hv⟩

/-- Definition 4.4 of TR26-179 on a single triple: each of the three singletons has probability
exactly `β/3`. -/
theorem thin_apply_singleton {H : Hypergraph3 V} (Ec : EdgeChoice H 1)
    (i : Fin (tripledOf Ec).numTriples) (j : Fin 3) {β : NNReal} (hβ : β ≤ 1) :
    (thin β hβ (tripledOf Ec)).p {(tripledOf Ec).vert i j} = β / 3 := by
  classical
  rw [← thinSet_const_some Ec i j, thin_apply_thinSet]
  have hcard : Fintype.card (Fin (tripledOf Ec).numTriples) = 1 := Fintype.card_fin _
  rw [Finset.prod_const, Finset.card_univ, hcard, pow_one, thinChoice_some]

/-- At `β = 1` the thinning of a single triple is supported on the three singletons. -/
theorem exists_vert_of_thin_one_ne_zero {H : Hypergraph3 V} (Ec : EdgeChoice H 1)
    {S : Finset (VertexIndex V 1)}
    (hS : (thin (1 : NNReal) le_rfl (tripledOf Ec)).p S ≠ 0) :
    ∃ (i : Fin (tripledOf Ec).numTriples) (j : Fin 3), S = {(tripledOf Ec).vert i j} := by
  classical
  have hone : (0 : ℕ) < (tripledOf Ec).numTriples := Nat.zero_lt_one
  obtain ⟨c, hc⟩ : ∃ c, thinSet (tripledOf Ec) c = S := by
    by_contra hcon
    push_neg at hcon
    exact hS (thin_apply_eq_zero (tripledOf Ec) le_rfl hcon)
  subst hc
  rw [thin_apply_thinSet] at hS
  have hnone : ∀ i, c i ≠ none := by
    intro i hi
    refine hS (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    rw [hi, thinChoice_none]
    simp
  set i₀ : Fin (tripledOf Ec).numTriples := ⟨0, hone⟩ with hi₀
  obtain ⟨j, hj⟩ : ∃ j, c i₀ = some j := by
    cases h : c i₀ with
    | none => exact absurd h (hnone i₀)
    | some j => exact ⟨j, rfl⟩
  have hceq : c = fun _ => some j := by
    funext i
    rw [show i = i₀ from eq_of_edgeChoice_one _ _, hj]
  rw [hceq]
  exact ⟨i₀, j, thinSet_const_some Ec i₀ j⟩

/-- The all-zero advice tuple is always supported on the thinned set, so it has the maximal
likelihood `2^{-q|S|}`. -/
theorem iid_uniformCoord_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (q : ℕ) :
    (FDist.iid (uniformCoord S) q).p (0 : Fin q → F2Vec ι)
      = (((2 : NNReal) ^ S.card)⁻¹) ^ q := by
  classical
  rw [iid_uniformCoord_apply, if_pos]
  intro t i _
  rfl

/-! ### The critical-triple mixture (proof of Lemma 4.20 of TR26-179)

A question of `Game1a[H,1,q₁,q₂,r,β]` is *critical* when the thinning keeps a single vertex of the
triple and all `q₁+q₂` advice vectors vanish on it.  Conditioned on that event the game *is*
`Game1a[H,1,0,0,r,1]` (the advice is identically zero and `E'` is a uniformly random single vertex
of the triple), and the event has probability `β·2^{-(q₁+q₂)}`.

Rather than conditioning, we record this as a **mixture**: the question law of
`Game1a[H,1,q₁,q₂,r,β]` is `p₀` times the zero-advice law plus `1-p₀` times a remainder.  A
mixture is what `FDist.pi_bind_pi` turns into a product over the `k` coordinates, which is exactly
the form the coordinate argument needs. -/

/-- A `Game1a[H,1,0,0,·,·]` question pair, padded with zero advice into a
`Game1a[H,1,q₁,q₂,·,·]` question pair. -/
def padZeroAdvice (H : Hypergraph3 V) (q₁ q₂ : ℕ) :
    (BobQuestion V 1 0 0 × AliceQuestion H 1 0 0)
      → (BobQuestion V 1 q₁ q₂ × AliceQuestion H 1 q₁ q₂) :=
  fun w => ((w.1.1, 0, 0), (w.2.1, 0, 0))

/-- The point mass of the zero-advice embedding: only question pairs whose advice is identically
zero are in its image, and there it reads off the `q₁ = q₂ = 0` law. -/
theorem padZeroAdvice_apply (H : Hypergraph3 V) (q₁ q₂ : ℕ)
    (μ₀ : FDist (BobQuestion V 1 0 0 × AliceQuestion H 1 0 0))
    (S : Finset (VertexIndex V 1)) (E : EdgeChoice H 1)
    (a₁ b₁ : Fin q₁ → F2Vec (VertexIndex V 1))
    (a₂ b₂ : Fin q₂ → F2Vec (VertexIndex V 1)) :
    (μ₀.map (padZeroAdvice H q₁ q₂)).p ((S, a₁, a₂), (E, b₁, b₂))
      = if a₁ = 0 ∧ a₂ = 0 ∧ b₁ = 0 ∧ b₂ = 0 then
          μ₀.p ((S, emptyAdvice (VertexIndex V 1), emptyAdvice (VertexIndex V 1)),
            (E, emptyAdvice (VertexIndex V 1), emptyAdvice (VertexIndex V 1)))
        else 0 := by
  classical
  rw [FDist.map_apply]
  by_cases h : a₁ = 0 ∧ a₂ = 0 ∧ b₁ = 0 ∧ b₂ = 0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl, rfl, rfl⟩,
      ← FDist.probNNReal_singleton μ₀
        ((S, emptyAdvice (VertexIndex V 1), emptyAdvice (VertexIndex V 1)),
          (E, emptyAdvice (VertexIndex V 1), emptyAdvice (VertexIndex V 1)))]
    refine FDist.probNNReal_congr _ (fun w => ?_)
    constructor
    · intro hw
      have h1 : w.1.1 = S := congrArg (fun u => u.1.1) hw
      have h2 : w.2.1 = E := congrArg (fun u => u.2.1) hw
      refine Prod.ext ?_ ?_
      · exact Prod.ext h1 (Prod.ext (eq_emptyAdvice _) (eq_emptyAdvice _))
      · exact Prod.ext h2 (Prod.ext (eq_emptyAdvice _) (eq_emptyAdvice _))
    · rintro rfl
      rfl
  · rw [if_neg h]
    unfold FDist.probNNReal
    refine Finset.sum_eq_zero (fun w _ => ?_)
    refine if_neg (fun hw => h ⟨?_, ?_, ?_, ?_⟩)
    · exact (congrArg (fun u => u.1.2.1) hw).symm
    · exact (congrArg (fun u => u.1.2.2) hw).symm
    · exact (congrArg (fun u => u.2.2.1) hw).symm
    · exact (congrArg (fun u => u.2.2.2) hw).symm

/-- **The critical-triple mixture of Lemma 4.20 of TR26-179.**  The question law of
`Game1a[H,1,q₁,q₂,r,β]` contains, with weight exactly `β·2^{-(q₁+q₂)}`, a copy of the question
law of `Game1a[H,1,0,0,r,1]` with the advice set to zero.

That copy is the *critical* event of the proof of Lemma 4.20: the thinning keeps a single vertex
of the triple (probability `β`, `thin_apply_singleton`), and each of the `q₁+q₂` advice vectors,
being uniform on the two-element space `𝔽₂^{E'}`, vanishes there (probability `2^{-(q₁+q₂)}`,
`iid_uniformCoord_zero`).  On that event the thinned set is a uniformly random single vertex, which
is exactly `Thin₁`. -/
theorem exists_crit_mixture (H : Hypergraph3 V) (q₁ q₂ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [Nonempty (EdgeChoice H 1)] :
    ∃ p₀ : NNReal, ∃ ν : FDist (BobQuestion V 1 q₁ q₂ × AliceQuestion H 1 q₁ q₂),
      β / 2 ^ (q₁ + q₂) ≤ p₀ ∧ p₀ ≤ 1 ∧
      ∀ z, (game1aQuestions H 1 q₁ q₂ β hβ).p z
        = p₀ * ((game1aQuestions H 1 0 0 1 le_rfl).map (padZeroAdvice H q₁ q₂)).p z
          + (1 - p₀) * ν.p z := by
  classical
  set μ : FDist (BobQuestion V 1 q₁ q₂ × AliceQuestion H 1 q₁ q₂) :=
    game1aQuestions H 1 q₁ q₂ β hβ with hμ
  set ν₁ : FDist (BobQuestion V 1 q₁ q₂ × AliceQuestion H 1 q₁ q₂) :=
    (game1aQuestions H 1 0 0 1 le_rfl).map (padZeroAdvice H q₁ q₂) with hν₁
  set p₀ : NNReal := β / 2 ^ (q₁ + q₂) with hp₀
  have h2pos : (0 : NNReal) < 2 ^ (q₁ + q₂) := pow_pos (by norm_num) _
  have hp₀le : p₀ ≤ 1 := by
    rw [hp₀, div_le_one h2pos]
    exact le_trans hβ (one_le_pow₀ (by norm_num))
  -- the point-mass identity on the critical event
  have hkey : ∀ z, ν₁.p z ≠ 0 → p₀ * ν₁.p z = μ.p z := by
    rintro ⟨⟨S, a₁, a₂⟩, ⟨E, b₁, b₂⟩⟩ hz
    rw [hν₁, padZeroAdvice_apply] at hz ⊢
    by_cases hadv : a₁ = 0 ∧ a₂ = 0 ∧ b₁ = 0 ∧ b₂ = 0
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hadv
      rw [if_pos ⟨rfl, rfl, rfl, rfl⟩] at hz ⊢
      have hzero : ∀ (T : Finset (VertexIndex V 1)),
          (FDist.iid (uniformCoord T) 0).p (emptyAdvice (VertexIndex V 1)) = 1 := by
        intro T
        rw [iid_uniformCoord_apply, if_pos (fun t => Fin.elim0 t), pow_zero]
      have hν : (game1aQuestions H 1 0 0 1 le_rfl).p
            ((S, emptyAdvice (VertexIndex V 1), emptyAdvice (VertexIndex V 1)),
              (E, emptyAdvice (VertexIndex V 1), emptyAdvice (VertexIndex V 1)))
          = (FDist.uniform (EdgeChoice H 1)).p E
              * (thin (1 : NNReal) le_rfl (tripledOf E)).p S := by
        rw [game1aQuestions_apply, if_pos ⟨rfl, rfl⟩, outerJoint_apply, hzero, mul_one, mul_one]
      have hμz : μ.p ((S, (0 : Fin q₁ → F2Vec (VertexIndex V 1)), 0),
            (E, (0 : Fin q₁ → F2Vec (VertexIndex V 1)), 0))
          = (FDist.uniform (EdgeChoice H 1)).p E
              * ((thin β hβ (tripledOf E)).p S
                * ((((2 : NNReal) ^ S.card)⁻¹) ^ q₁ * ((((2 : NNReal) ^ S.card)⁻¹) ^ q₂))) := by
        rw [hμ, game1aQuestions_apply, if_pos ⟨rfl, rfl⟩, outerJoint_apply,
          iid_uniformCoord_zero, iid_uniformCoord_zero]
      rw [hν] at hz ⊢
      rw [hμz]
      -- the thinned set must be a singleton
      have hS : (thin (1 : NNReal) le_rfl (tripledOf E)).p S ≠ 0 := fun h => hz (by rw [h, mul_zero])
      obtain ⟨i, j, rfl⟩ := exists_vert_of_thin_one_ne_zero E hS
      rw [thin_apply_singleton E i j le_rfl, thin_apply_singleton E i j hβ,
        Finset.card_singleton, pow_one, hp₀]
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← pow_add, inv_pow]
      ring
    · rw [if_neg hadv] at hz
      exact absurd rfl hz
  -- the critical event has mass exactly `p₀`
  have hmassCrit : μ.probNNReal (fun z => ν₁.p z ≠ 0) = p₀ := by
    unfold FDist.probNNReal
    have hstep : ∀ z, (if ν₁.p z ≠ 0 then μ.p z else 0) = p₀ * ν₁.p z := by
      intro z
      by_cases hz : ν₁.p z = 0
      · rw [if_neg (by simpa using hz), hz, mul_zero]
      · rw [if_pos hz, hkey z hz]
    rw [Finset.sum_congr rfl (fun z _ => hstep z), ← Finset.mul_sum, ν₁.mass_one, mul_one]
  have hsum : μ.probNNReal (fun z => ν₁.p z ≠ 0) + μ.probNNReal (fun z => ν₁.p z = 0) = 1 := by
    unfold FDist.probNNReal
    rw [← Finset.sum_add_distrib, ← μ.mass_one]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    by_cases hz : ν₁.p z = 0
    · rw [if_neg (by simpa using hz), if_pos hz, zero_add]
    · rw [if_pos hz, if_neg hz, add_zero]
  have hmassRest : μ.probNNReal (fun z => ν₁.p z = 0) = 1 - p₀ := by
    rw [hmassCrit] at hsum
    exact (tsub_eq_of_eq_add_rev hsum.symm).symm
  by_cases hrest : μ.probNNReal (fun z => ν₁.p z = 0) = 0
  · -- `p₀ = 1`: the law is entirely critical
    refine ⟨p₀, μ, le_of_eq hp₀.symm, hp₀le, fun z => ?_⟩
    have hp1 : p₀ = 1 := by
      have h0 : (1 : NNReal) - p₀ = 0 := by rw [← hmassRest, hrest]
      exact le_antisymm hp₀le (tsub_eq_zero_iff_le.1 h0)
    rw [hp1, one_mul, tsub_self, zero_mul, add_zero]
    by_cases hz : ν₁.p z = 0
    · have hzero : μ.p z = 0 := by
        have hle : μ.probNNReal (fun z' => ν₁.p z' = 0) = 0 := hrest
        unfold FDist.probNNReal at hle
        have := Finset.sum_eq_zero_iff.1 hle z (Finset.mem_univ z)
        rwa [if_pos hz] at this
      rw [hz, hzero]
    · have hk := hkey z hz
      rw [hp1, one_mul] at hk
      exact hk.symm
  · refine ⟨p₀, μ.cond (fun z => ν₁.p z = 0) hrest, le_of_eq hp₀.symm, hp₀le, fun z => ?_⟩
    by_cases hz : ν₁.p z = 0
    · rw [hz, mul_zero, zero_add,
        FDist.cond_apply_of_mem μ (fun z' => ν₁.p z' = 0) hrest hz, hmassRest,
        mul_div_cancel₀ _ (by rw [← hmassRest]; exact hrest)]
    · rw [FDist.cond_apply_of_not_mem μ (fun z' => ν₁.p z' = 0) hrest hz, mul_zero, add_zero,
        hkey z hz]

/-- The two-point law "is this coordinate critical?". -/
def critCoin (p₀ : NNReal) (h : p₀ ≤ 1) : FDist Bool where
  p b := if b then p₀ else 1 - p₀
  mass_one := by
    rw [Fintype.sum_bool]
    simpa using add_tsub_cancel_of_le h

@[simp] theorem critCoin_true (p₀ : NNReal) (h : p₀ ≤ 1) : (critCoin p₀ h).p true = p₀ := rfl

@[simp] theorem critCoin_false (p₀ : NNReal) (h : p₀ ≤ 1) :
    (critCoin p₀ h).p false = 1 - p₀ := rfl

/-- A pointwise two-term mixture identity is a `bind` over the two-point law. -/
theorem eq_critCoin_bind {α : Type*} [Fintype α] (μ ν₁ ν₀ : FDist α) (p₀ : NNReal)
    (h : p₀ ≤ 1) (hmix : ∀ a, μ.p a = p₀ * ν₁.p a + (1 - p₀) * ν₀.p a) :
    μ = (critCoin p₀ h).bind (fun b => if b then ν₁ else ν₀) := by
  refine FDist.ext (fun a => ?_)
  rw [FDist.bind_apply, Fintype.sum_bool]
  simpa [add_comm] using hmix a

/-- The value of the critical base game: conditioned on the critical event, `Game1a[H,1,q₁,q₂,r,β]`
is `Game1a[H,1,0,0,r,1]` with zero advice, so Lemma 4.19 applies to it. -/
theorem value_critGame_le {H : Hypergraph3 V} {q₁ q₂ r : ℕ} {ε : ℝ} {β : NNReal} {hβ : β ≤ 1}
    [Nonempty (EdgeChoice H 1)] (hr : 0 < r) (hε : 0 < ε) (hH : NoCasePow H 2 r ε) :
    (Games.Game.mk ((game1aQuestions H 1 0 0 1 le_rfl).map (padZeroAdvice H q₁ q₂))
        (game1a H 1 q₁ q₂ r β hβ).accept).value ≤ 1 - ε / 3 := by
  classical
  refine Games.Game.value_le_of_forall_strategy _ (fun τ => ?_)
  set τ' : Strategy (BobQuestion V 1 0 0) (AliceQuestion H 1 0 0)
      (AnswerTuple V 1 r) (AnswerTuple V 1 r) :=
    (fun x₀ => τ.1 (x₀.1, 0, 0), fun y₀ => τ.2 (y₀.1, 0, 0)) with hτ'
  have hstep : (Games.Game.mk ((game1aQuestions H 1 0 0 1 le_rfl).map (padZeroAdvice H q₁ q₂))
      (game1a H 1 q₁ q₂ r β hβ).accept).winProb τ
      = (game1a H 1 0 0 r (1 : NNReal) le_rfl).winProb τ' := by
    unfold Game.winProb
    rw [FDist.prob_map_preimage]
    exact FDist.prob_congr _ (fun w => Iff.rfl)
  rw [hstep]
  exact le_trans (Game.strategyValue_le_value _ τ') (value_game1a_base_le hr hε hH)

/-- **Lemma 4.20 of TR26-179**: with advice and `k ≥ 2^{q₁+q₂} β⁻¹` repetitions,
`val(Game1a[H, k, q₁, q₂, r, β]) ≤ 1 - ε/6`.

Proof.  By Remark 4.17 the game is the `k`-fold repetition of `Game1a[H,1,q₁,q₂,r,β]`, whose
question law is the `p₀`-mixture of the zero-advice law of `Game1a[H,1,0,0,r,1]` with a remainder
(`exists_crit_mixture`), `p₀ ≥ β·2^{-(q₁+q₂)}`.  A product of mixtures is a mixture of products
(`FDist.pi_bind_pi`), so the `k`-fold law is a mixture over the *patterns* `s : Fin k → Bool` of
which coordinates are critical.  On a pattern with at least one critical coordinate `c`, the
single-coordinate bound `Game.coordinateWinProb_pi_le_value` at `c` gives `1 - ε/3` by Lemma 4.19;
on the all-non-critical pattern, whose weight is `(1-p₀)^k < 1/2` by `pow_one_sub_lt_half`, we use
the trivial bound `1`. -/
theorem value_game1a_le_one_sub {H : Hypergraph3 V} {k q₁ q₂ r : ℕ} {β : NNReal} {ε : ℝ}
    (hβ : β ≤ 1) (hβ0 : 0 < β) [Nonempty (EdgeChoice H k)] [Nonempty (EdgeChoice H 1)]
    (hr : 0 < r) (hε : 0 < ε) (hε1 : ε < 1)
    (hk : (2 : ℝ) ^ (q₁ + q₂) * (β : ℝ)⁻¹ ≤ k)
    (hH : NoCasePow H 2 r ε) :
    (game1a H k q₁ q₂ r β hβ).value ≤ 1 - ε / 6 := by
  classical
  rw [value_game1a_eq_value_parallelRepeat H k q₁ q₂ r β hβ]
  obtain ⟨p₀, ν₀, hp₀ge, hp₀le, hmix⟩ := exists_crit_mixture H q₁ q₂ β hβ
  set B := game1a H 1 q₁ q₂ r β hβ with hB
  set ν₁ := (game1aQuestions H 1 0 0 1 le_rfl).map (padZeroAdvice H q₁ q₂) with hν₁
  set κ : Bool → FDist (BobQuestion V 1 q₁ q₂ × AliceQuestion H 1 q₁ q₂) :=
    fun b => if b then ν₁ else ν₀ with hκ
  have hBq : B.q = (critCoin p₀ hp₀le).bind κ :=
    eq_critCoin_bind _ ν₁ ν₀ p₀ hp₀le hmix
  have hcrit : (Games.Game.mk ν₁ B.accept).value ≤ 1 - ε / 3 :=
    value_critGame_le (q₁ := q₁) (q₂ := q₂) (β := β) (hβ := hβ) hr hε hH
  -- the all-non-critical pattern has weight `(1-p₀)^k < 1/2`
  have hp₀R : (0 : ℝ) < (p₀ : ℝ) := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (q₁ + q₂) := by positivity
    have hβR : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ0
    have := (NNReal.coe_le_coe).2 hp₀ge
    rw [NNReal.coe_div] at this
    push_cast at this
    have hpos : (0 : ℝ) < (β : ℝ) / (2 : ℝ) ^ (q₁ + q₂) := by positivity
    linarith
  have hp₀one : (p₀ : ℝ) ≤ 1 := by exact_mod_cast hp₀le
  have hkp : (1 : ℝ) ≤ (k : ℝ) * (p₀ : ℝ) := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (q₁ + q₂) := by positivity
    have hβR : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ0
    have hlow : (β : ℝ) / (2 : ℝ) ^ (q₁ + q₂) ≤ (p₀ : ℝ) := by
      have := (NNReal.coe_le_coe).2 hp₀ge
      rw [NNReal.coe_div] at this
      push_cast at this
      exact this
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hmul : (k : ℝ) * ((β : ℝ) / (2 : ℝ) ^ (q₁ + q₂)) ≤ (k : ℝ) * (p₀ : ℝ) :=
      mul_le_mul_of_nonneg_left hlow hk0
    have hge : (1 : ℝ) ≤ (k : ℝ) * ((β : ℝ) / (2 : ℝ) ^ (q₁ + q₂)) := by
      have hk' : (2 : ℝ) ^ (q₁ + q₂) * (β : ℝ)⁻¹ ≤ (k : ℝ) := hk
      have hpos : (0 : ℝ) < (β : ℝ) / (2 : ℝ) ^ (q₁ + q₂) := by positivity
      have := mul_le_mul_of_nonneg_right hk' hpos.le
      calc (1 : ℝ) = (2 : ℝ) ^ (q₁ + q₂) * (β : ℝ)⁻¹ * ((β : ℝ) / (2 : ℝ) ^ (q₁ + q₂)) := by
            field_simp
        _ ≤ (k : ℝ) * ((β : ℝ) / (2 : ℝ) ^ (q₁ + q₂)) := this
    linarith
  have hhalf : ((1 : ℝ) - (p₀ : ℝ)) ^ k < 1 / 2 := pow_one_sub_lt_half hp₀one k hkp
  -- the win probability of any repeated strategy
  refine Games.Game.value_le_of_forall_strategy _ (fun σ => ?_)
  set pcoin : (Fin k → Bool) → NNReal :=
    fun s => (FDist.pi (fun _ : Fin k => critCoin p₀ hp₀le)).p s with hpcoin
  set w : (Fin k → Bool) → ℝ :=
    fun s => (FDist.pi (fun c => κ (s c))).prob (fun q => B.rawRepeatWins k σ q) with hw
  have hwin : (B.parallelRepeat k).winProb σ = ∑ s : Fin k → Bool, (pcoin s : ℝ) * w s := by
    rw [B.parallelRepeat_winProb_eq_rawRepeatWinProb k σ]
    show (FDist.iid B.q k).prob (fun q => B.rawRepeatWins k σ q)
      = ∑ s : Fin k → Bool, (pcoin s : ℝ) * w s
    rw [FDist.iid_eq_pi, congrArg FDist.pi (funext fun _ : Fin k => hBq),
      ← FDist.pi_bind_pi (fun _ : Fin k => critCoin p₀ hp₀le) (fun _ b => κ b),
      FDist.prob_bind]
  have hterm : ∀ s : Fin k → Bool,
      w s ≤ (1 - ε / 3) + (if s = (fun _ => false) then ε / 3 else 0) := by
    intro s
    by_cases hs : s = (fun _ => false)
    · rw [if_pos hs]
      have h1 := FDist.prob_le_one (FDist.pi (fun c => κ (s c)))
        (fun q => B.rawRepeatWins k σ q)
      rw [hw]
      linarith
    · rw [if_neg hs]
      obtain ⟨c, hc⟩ : ∃ c, s c = true := by
        by_contra hcon
        push_neg at hcon
        exact hs (funext fun c => by simpa using hcon c)
      have hstep : w s ≤ (Games.Game.mk (κ (s c)) B.accept).value := by
        rw [hw]
        refine le_trans (FDist.prob_mono _ (fun q hq => ?_))
          (Game.coordinateWinProb_pi_le_value B.accept (fun c' => κ (s c')) σ c)
        exact (B.rawRepeatWins_iff k σ q).mp hq c
      rw [hc] at hstep
      exact le_trans hstep (by simpa [hκ] using hcrit)
  have hmass : ∑ s : Fin k → Bool, (pcoin s : ℝ) = 1 := by
    have := (FDist.pi (fun _ : Fin k => critCoin p₀ hp₀le)).mass_one
    rw [hpcoin]
    exact_mod_cast this
  have hfalse : (pcoin (fun _ => false) : ℝ) = ((1 : ℝ) - (p₀ : ℝ)) ^ k := by
    have hp : pcoin (fun _ => false)
        = (FDist.pi (fun _ : Fin k => critCoin p₀ hp₀le)).p (fun _ => false) := rfl
    rw [hp, FDist.pi_apply]
    have : ∀ _c : Fin k, (critCoin p₀ hp₀le).p false = 1 - p₀ := fun _ => rfl
    rw [Finset.prod_congr rfl (fun c _ => this c), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    push_cast
    rw [NNReal.coe_sub hp₀le]
    norm_num
  have hpoint : ∀ s : Fin k → Bool, (pcoin s : ℝ) * w s
      ≤ (pcoin s : ℝ) * (1 - ε / 3)
        + (if s = (fun _ => false) then (pcoin s : ℝ) * (ε / 3) else 0) := by
    intro s
    have h := mul_le_mul_of_nonneg_left (hterm s) (NNReal.coe_nonneg (pcoin s))
    by_cases hs : s = (fun _ => false)
    · rw [if_pos hs]
      rw [if_pos hs] at h
      linarith
    · rw [if_neg hs]
      rw [if_neg hs] at h
      linarith
  have hsum : (∑ s : Fin k → Bool, ((pcoin s : ℝ) * (1 - ε / 3)
        + (if s = (fun _ => false) then (pcoin s : ℝ) * (ε / 3) else 0)))
      = (∑ s : Fin k → Bool, (pcoin s : ℝ)) * (1 - ε / 3)
        + (pcoin (fun _ => false) : ℝ) * (ε / 3) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_ite_eq' Finset.univ ((fun _ => false) : Fin k → Bool)
        (fun s => (pcoin s : ℝ) * (ε / 3))]
    simp
  calc (B.parallelRepeat k).winProb σ = ∑ s : Fin k → Bool, (pcoin s : ℝ) * w s := hwin
    _ ≤ ∑ s : Fin k → Bool, ((pcoin s : ℝ) * (1 - ε / 3)
          + (if s = (fun _ => false) then (pcoin s : ℝ) * (ε / 3) else 0)) :=
        Finset.sum_le_sum (fun s _ => hpoint s)
    _ = (∑ s : Fin k → Bool, (pcoin s : ℝ)) * (1 - ε / 3)
          + (pcoin (fun _ => false) : ℝ) * (ε / 3) := hsum
    _ ≤ 1 - ε / 6 := by
        rw [hmass, hfalse]
        nlinarith [hhalf, hε.le]

/-! ## Lemma 4.21: soundness, via Rao's parallel repetition theorem -/

/-- `𝓔(H,k)` is nonempty as soon as `H` has an edge. -/
theorem nonempty_edgeChoice (H : Hypergraph3 V) (h : H.edges.Nonempty) (k : ℕ) :
    Nonempty (EdgeChoice H k) := by
  obtain ⟨e, he⟩ := h
  exact ⟨fun _ => ⟨e, he⟩⟩

/-- `2^{2r} = 4^r`: Lemma 4.21's "`4^r`-colouring" hypothesis is exactly the "`2^{2r}`-colouring"
hypothesis that Lemma 4.20 needs for `Game1a[…, 2r, …]`. -/
theorem noCasePow_two_two_mul_iff (H : Hypergraph3 V) (r : ℕ) (ε : ℝ) :
    NoCasePow H 2 (2 * r) ε ↔ NoCasePow H 4 r ε := by
  rw [noCasePow_iff_noCase H 2 (2 * r) ε, noCasePow_iff_noCase H 4 r ε,
    show (2 : ℕ) ^ (2 * r) = 4 ^ r by rw [pow_mul]; norm_num]

/-- Condition 3.9's thinning parameter `β ∈ (0,1)`, as the `NNReal` that `Thin_β` (Definition 4.4)
and hence `Game1a` expect. -/
def betaNN {C : ℝ} (P : Condition39 C) : NNReal := ⟨P.β, P.β_pos.le⟩

@[simp] theorem coe_betaNN {C : ℝ} (P : Condition39 C) : ((betaNN P : NNReal) : ℝ) = P.β := rfl

theorem betaNN_pos {C : ℝ} (P : Condition39 C) : 0 < betaNN P := by
  rw [← NNReal.coe_lt_coe, coe_betaNN, NNReal.coe_zero]
  exact P.β_pos

theorem betaNN_le_one {C : ℝ} (P : Condition39 C) : betaNN P ≤ 1 := by
  rw [← NNReal.coe_le_coe, coe_betaNN, NNReal.coe_one]
  exact P.β_le_one

/-- Condition 3.9 forces `k > 1`: `k ≥ ε^{-C} exp(exp ℓ₂)` with `ε < 1` and `C > 0`. -/
theorem one_lt_k {C : ℝ} (P : Condition39 C) : (1 : ℝ) < (P.k : ℝ) := by
  have h1 : (1 : ℝ) < P.ε ^ (-C) :=
    (Real.one_lt_rpow_iff_of_pos P.ε_pos).2 (Or.inr ⟨P.ε_lt_one, by linarith [P.C_pos]⟩)
  have h2 : (1 : ℝ) ≤ Real.exp (Real.exp (P.ell₂ : ℝ)) :=
    Real.one_le_exp (Real.exp_pos _).le
  calc (1 : ℝ) < P.ε ^ (-C) := h1
    _ ≤ P.ε ^ (-C) * Real.exp (Real.exp (P.ell₂ : ℝ)) :=
        le_mul_of_one_le_right (by positivity) h2
    _ ≤ (P.k : ℝ) := P.k_ge

/-- Table 1's `β ∈ (0,1)`: the strict upper bound, which the `Condition39` structure records only
implicitly (through `β = k^{-3/4}` and the lower bound on `k`). -/
theorem beta_lt_one {C : ℝ} (P : Condition39 C) : P.β < 1 := by
  rw [P.β_eq]
  exact Real.rpow_lt_one_of_one_lt_of_neg (one_lt_k P) (by norm_num)

theorem betaNN_lt_one {C : ℝ} (P : Condition39 C) : betaNN P < 1 := by
  rw [← NNReal.coe_lt_coe, coe_betaNN, NNReal.coe_one]
  exact beta_lt_one P

/-! ### Elementary estimates for the numerical parts of Lemmas 4.21 and 4.25 -/

/-- `x ≤ exp x`. -/
theorem self_le_exp (x : ℝ) : x ≤ Real.exp x := by
  linarith [Real.add_one_le_exp x]

/-- `x² ≤ 4 exp x` for `x ≥ 0`: from `exp(x/2) ≥ 1 + x/2`. -/
theorem sq_le_four_mul_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ 4 * Real.exp x := by
  have h := Real.add_one_le_exp (x / 2)
  have hpos : (0 : ℝ) ≤ x / 2 + 1 := by linarith
  have hsq : (x / 2 + 1) ^ 2 ≤ Real.exp (x / 2) ^ 2 := by
    refine pow_le_pow_left₀ hpos ?_ 2
    linarith
  have he : Real.exp (x / 2) ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [he] at hsq
  nlinarith [hsq]

/-- `log 4 ≤ 7/5`. -/
theorem log_four_le : Real.log 4 ≤ (7 : ℝ) / 5 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    ring
  rw [h]
  linarith [Real.log_two_lt_d9]

/-- `4^n ≤ exp(7n/5)`. -/
theorem four_pow_le_exp (n : ℕ) : (4 : ℝ) ^ n ≤ Real.exp ((7 : ℝ) / 5 * n) := by
  have h : (4 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 4) := by
    rw [Real.exp_nat_mul, Real.exp_log]
    norm_num
  rw [h]
  refine Real.exp_le_exp.2 ?_
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith [log_four_le]

/-- `2^n ≤ exp(7n/10)`. -/
theorem two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp ((7 : ℝ) / 10 * n) := by
  have h : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log]
    norm_num
  rw [h]
  refine Real.exp_le_exp.2 ?_
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith [Real.log_two_lt_d9]

/-- `2 ≤ exp 1`. -/
theorem two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

/-- `4.32·10⁸ ≤ exp 21`.  (The numeric constant of Lemma 4.21: `3·72·2·10⁶`.) -/
theorem const_le_exp_twentyone : (432000000 : ℝ) ≤ Real.exp 21 := by
  have h1 : (27 : ℝ) / 10 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : ((27 : ℝ) / 10) ^ (21 : ℕ) ≤ (Real.exp 1) ^ (21 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) h1 21
  have h3 : (Real.exp 1) ^ (21 : ℕ) = Real.exp 21 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h3] at h2
  refine le_trans ?_ h2
  norm_num

/-! ### Numeric consequences of Condition 3.9 -/

/-- Condition 3.9 forces `k ≥ exp(exp ℓ₂)`: the factor `ε^{-C}` is at least one. -/
theorem exp_exp_ell₂_le_k {C : ℝ} (P : Condition39 C) :
    Real.exp (Real.exp (P.ell₂ : ℝ)) ≤ (P.k : ℝ) := by
  have h1 : (1 : ℝ) ≤ P.ε ^ (-C) :=
    le_of_lt ((Real.one_lt_rpow_iff_of_pos P.ε_pos).2
      (Or.inr ⟨P.ε_lt_one, by linarith [P.C_pos]⟩))
  calc Real.exp (Real.exp (P.ell₂ : ℝ))
      = 1 * Real.exp (Real.exp (P.ell₂ : ℝ)) := (one_mul _).symm
    _ ≤ P.ε ^ (-C) * Real.exp (Real.exp (P.ell₂ : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ (P.k : ℝ) := P.k_ge

/-- Condition 3.9 forces `log k ≥ exp ℓ₂`. -/
theorem exp_ell₂_le_log_k {C : ℝ} (P : Condition39 C) :
    Real.exp (P.ell₂ : ℝ) ≤ Real.log (P.k : ℝ) := by
  calc Real.exp (P.ell₂ : ℝ) = Real.log (Real.exp (Real.exp (P.ell₂ : ℝ))) :=
        (Real.log_exp _).symm
    _ ≤ Real.log (P.k : ℝ) := Real.log_le_log (Real.exp_pos _) (exp_exp_ell₂_le_k P)

/-- Condition 3.9 forces `k^t ≥ exp(t · exp ℓ₂)` for every `t ≥ 0`. -/
theorem exp_mul_exp_ell₂_le_rpow_k {C : ℝ} (P : Condition39 C) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (t * Real.exp (P.ell₂ : ℝ)) ≤ (P.k : ℝ) ^ t := by
  have hk : (0 : ℝ) < (P.k : ℝ) := by exact_mod_cast P.k_pos
  rw [Real.rpow_def_of_pos hk]
  refine Real.exp_le_exp.2 ?_
  nlinarith [exp_ell₂_le_log_k P]

/-- Table 1 with `C ≥ 40`: `q₂ ≥ 40 ℓ₁²`. -/
theorem forty_mul_ell₁_sq_le_q₂ {C : ℝ} (P : Condition39 C) :
    40 * (P.ell₁ : ℝ) ^ 2 ≤ (P.q₂ : ℝ) := by
  nlinarith [P.q₂_ge, P.hC, sq_nonneg ((P.ell₁ : ℝ))]

/-- Table 1 with `C ≥ 40`: `ℓ₂ ≥ 40 q₂²`. -/
theorem forty_mul_q₂_sq_le_ell₂ {C : ℝ} (P : Condition39 C) :
    40 * (P.q₂ : ℝ) ^ 2 ≤ (P.ell₂ : ℝ) := by
  nlinarith [P.ell₂_ge, P.hC, sq_nonneg ((P.q₂ : ℝ))]

/-- Table 1: `q₁ = 2^{2ℓ₁-q₀}·3ℓ₁ ≤ 3ℓ₁·4^{ℓ₁}`. -/
theorem q₁_le_three_mul_ell₁_mul_four_pow {C : ℝ} (P : Condition39 C) :
    (P.q₁ : ℝ) ≤ 3 * (P.ell₁ : ℝ) * (4 : ℝ) ^ P.ell₁ := by
  have hnat : P.q₁ ≤ 4 ^ P.ell₁ * (3 * P.ell₁) := by
    rw [P.q₁_eq, P.s_eq]
    have h1 : 2 ^ (2 * P.ell₁ - P.q₀) ≤ 2 ^ (2 * P.ell₁) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (2 : ℕ) ^ (2 * P.ell₁) = 4 ^ P.ell₁ := by
      rw [pow_mul]; norm_num
    calc 2 ^ (2 * P.ell₁ - P.q₀) * (3 * P.ell₁)
        ≤ 2 ^ (2 * P.ell₁) * (3 * P.ell₁) := Nat.mul_le_mul_right _ h1
      _ = 4 ^ P.ell₁ * (3 * P.ell₁) := by rw [h2]
  have := (Nat.cast_le (α := ℝ)).2 hnat
  push_cast at this
  linarith

/-- The estimate underlying the numerical parts of Lemmas 4.21 and 4.25: under Condition 3.9,
`exp ℓ₂ ≥ 14(q₁+q₂) + 500` for every `q₁ ≤ 6ℓ₁·4^{ℓ₁}`.

The range `q₁ ≤ 6ℓ₁·4^{ℓ₁}` includes both Table 1's `P.q₁` and the critical advice length of the
game `Game2c` (Definition 6.27). Table 1 gives `ℓ₂ ≥ Cq₂²` and `q₂ ≥ Cℓ₁²`, hence
`ℓ₂ ≥ C³ℓ₁⁴`, while `14q₁ ≤ exp(85.4 ℓ₁)`, and `ℓ₂ ≥ 40 q₂ ≥ 1600 ℓ₁` dominates that exponent. -/
theorem bound_le_exp_ell₂ {C : ℝ} (P : Condition39 C) {q₁ : ℕ}
    (hq₁ : q₁ ≤ 6 * P.ell₁ * 4 ^ P.ell₁) :
    14 * (q₁ : ℝ) + 14 * (P.q₂ : ℝ) + 500 ≤ Real.exp (P.ell₂ : ℝ) := by
  have hℓ₁ : (1 : ℝ) ≤ (P.ell₁ : ℝ) := by exact_mod_cast P.ell₁_pos
  have hq₂40 : (40 : ℝ) ≤ (P.q₂ : ℝ) := by
    have h := forty_mul_ell₁_sq_le_q₂ P
    nlinarith
  have h1 : 40 * (P.ell₁ : ℝ) ≤ (P.q₂ : ℝ) := by
    have h := forty_mul_ell₁_sq_le_q₂ P
    nlinarith
  have h2 : 40 * (P.q₂ : ℝ) ≤ (P.ell₂ : ℝ) := by
    have h := forty_mul_q₂_sq_le_ell₂ P
    nlinarith
  have h14q₁ : 14 * (q₁ : ℝ) ≤ Real.exp ((427 : ℝ) / 5 * (P.ell₁ : ℝ)) := by
    have hb : (q₁ : ℝ) ≤ 6 * (P.ell₁ : ℝ) * (4 : ℝ) ^ P.ell₁ := by
      exact_mod_cast hq₁
    have hA : (84 : ℝ) * (P.ell₁ : ℝ) ≤ Real.exp ((84 : ℝ) * (P.ell₁ : ℝ)) := self_le_exp _
    have hB : (4 : ℝ) ^ P.ell₁ ≤ Real.exp ((7 : ℝ) / 5 * (P.ell₁ : ℝ)) := four_pow_le_exp _
    calc 14 * (q₁ : ℝ) ≤ (84 * (P.ell₁ : ℝ)) * (4 : ℝ) ^ P.ell₁ := by nlinarith [hb]
      _ ≤ Real.exp ((84 : ℝ) * (P.ell₁ : ℝ)) * Real.exp ((7 : ℝ) / 5 * (P.ell₁ : ℝ)) :=
          mul_le_mul hA hB (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((427 : ℝ) / 5 * (P.ell₁ : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
  set M : ℝ := (427 : ℝ) / 5 * (P.ell₁ : ℝ) + 14 * (P.q₂ : ℝ) + 500 with hM
  have hA : 14 * (q₁ : ℝ) ≤ Real.exp M :=
    le_trans h14q₁ (Real.exp_le_exp.2 (by rw [hM]; linarith))
  have hB : 14 * (P.q₂ : ℝ) + 500 ≤ Real.exp M :=
    le_trans (self_le_exp _) (Real.exp_le_exp.2 (by rw [hM]; linarith))
  calc 14 * (q₁ : ℝ) + 14 * (P.q₂ : ℝ) + 500 ≤ 2 * Real.exp M := by linarith
    _ ≤ Real.exp 1 * Real.exp M :=
        mul_le_mul_of_nonneg_right two_le_exp_one (Real.exp_pos _).le
    _ = Real.exp (1 + M) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (P.ell₂ : ℝ) := Real.exp_le_exp.2 (by rw [hM]; linarith)

/-- Condition 3.9 in the form Lemma 4.21 needs: `ε² k^{1/20} ≥ exp(exp(ℓ₂)/20)`.  The factor
`ε^{-C}` in `k ≥ ε^{-C}exp(exp ℓ₂)` is exactly what pays for the `ε⁻²` that Rao's bound costs;
`C ≥ 40` is what makes `ε^{-C/20} ≥ ε^{-2}`. -/
theorem exp_le_eps_sq_mul_rpow_k {C : ℝ} (P : Condition39 C) :
    Real.exp ((1 / 20 : ℝ) * Real.exp (P.ell₂ : ℝ)) ≤ P.ε ^ 2 * (P.k : ℝ) ^ ((1 : ℝ) / 20) := by
  have hεpos := P.ε_pos
  have hE : (0 : ℝ) < Real.exp (Real.exp (P.ell₂ : ℝ)) := Real.exp_pos _
  have hepow : (0 : ℝ) < P.ε ^ (-C) := Real.rpow_pos_of_pos hεpos _
  -- `k^{1/20} ≥ (ε^{-C})^{1/20} · exp(exp ℓ₂)^{1/20}`
  have hstep : (P.ε ^ (-C) * Real.exp (Real.exp (P.ell₂ : ℝ))) ^ ((1 : ℝ) / 20)
      ≤ (P.k : ℝ) ^ ((1 : ℝ) / 20) :=
    Real.rpow_le_rpow (by positivity) P.k_ge (by norm_num)
  have hsplit : (P.ε ^ (-C) * Real.exp (Real.exp (P.ell₂ : ℝ))) ^ ((1 : ℝ) / 20)
      = P.ε ^ (-C / 20) * Real.exp ((1 / 20 : ℝ) * Real.exp (P.ell₂ : ℝ)) := by
    rw [Real.mul_rpow hepow.le hE.le, ← Real.rpow_mul hεpos.le,
      Real.rpow_def_of_pos hE, Real.log_exp]
    congr 2
    · ring
    · ring
  have hmono : P.ε ^ (-(2 : ℝ)) ≤ P.ε ^ (-C / 20) :=
    Real.rpow_le_rpow_of_exponent_ge hεpos P.ε_lt_one.le (by linarith [P.hC])
  have hcancel : P.ε ^ 2 * P.ε ^ (-(2 : ℝ)) = 1 := by
    rw [show (P.ε ^ 2 : ℝ) = P.ε ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast],
      ← Real.rpow_add hεpos]
    norm_num
  have hexppos : (0 : ℝ) < Real.exp ((1 / 20 : ℝ) * Real.exp (P.ell₂ : ℝ)) := Real.exp_pos _
  calc Real.exp ((1 / 20 : ℝ) * Real.exp (P.ell₂ : ℝ))
      = P.ε ^ 2 * P.ε ^ (-(2 : ℝ)) * Real.exp ((1 / 20 : ℝ) * Real.exp (P.ell₂ : ℝ)) := by
        rw [hcancel, one_mul]
    _ ≤ P.ε ^ 2 * P.ε ^ (-C / 20) * Real.exp ((1 / 20 : ℝ) * Real.exp (P.ell₂ : ℝ)) := by
        have h2 : (0 : ℝ) ≤ P.ε ^ 2 := by positivity
        have := mul_le_mul_of_nonneg_left hmono h2
        exact mul_le_mul_of_nonneg_right this hexppos.le
    _ = P.ε ^ 2 * (P.ε ^ (-C / 20) * Real.exp ((1 / 20 : ℝ) * Real.exp (P.ell₂ : ℝ))) := by
        ring
    _ ≤ P.ε ^ 2 * (P.k : ℝ) ^ ((1 : ℝ) / 20) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← hsplit]
        exact hstep

/-- The numeric target of Lemma 4.21 of TR26-179: `4.32·10⁸ · 2^{q₁+q₂} ≤ ε² k^{1/20}`. -/
theorem rao_target_le {C : ℝ} (P : Condition39 C) {q₁ : ℕ}
    (hq₁ : q₁ ≤ 6 * P.ell₁ * 4 ^ P.ell₁) :
    (432000000 : ℝ) * (2 : ℝ) ^ (q₁ + P.q₂) ≤ P.ε ^ 2 * (P.k : ℝ) ^ ((1 : ℝ) / 20) := by
  have hcast : ((q₁ + P.q₂ : ℕ) : ℝ) = (q₁ : ℝ) + (P.q₂ : ℝ) := by push_cast; ring
  have h2 : (2 : ℝ) ^ (q₁ + P.q₂) ≤ Real.exp ((7 : ℝ) / 10 * ((q₁ : ℝ) + (P.q₂ : ℝ))) := by
    have := two_pow_le_exp (q₁ + P.q₂)
    rwa [hcast] at this
  have hb := bound_le_exp_ell₂ P hq₁
  calc (432000000 : ℝ) * (2 : ℝ) ^ (q₁ + P.q₂)
      ≤ Real.exp 21 * Real.exp ((7 : ℝ) / 10 * ((q₁ : ℝ) + (P.q₂ : ℝ))) :=
        mul_le_mul const_le_exp_twentyone h2 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (21 + (7 : ℝ) / 10 * ((q₁ : ℝ) + (P.q₂ : ℝ))) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((1 / 20 : ℝ) * Real.exp (P.ell₂ : ℝ)) := Real.exp_le_exp.2 (by linarith)
    _ ≤ P.ε ^ 2 * (P.k : ℝ) ^ ((1 : ℝ) / 20) := exp_le_eps_sq_mul_rpow_k P

/-- `k₀ = ⌈2^{q₁+q₂} β⁻¹⌉`, the block length at which Lemma 4.20 is applied inside the proof of
Lemma 4.21 of TR26-179. -/
def raoBlockSize (q₁ q₂ : ℕ) (β : ℝ) : ℕ := ⌈(2 : ℝ) ^ (q₁ + q₂) * β⁻¹⌉₊

theorem le_raoBlockSize (q₁ q₂ : ℕ) (β : ℝ) :
    (2 : ℝ) ^ (q₁ + q₂) * β⁻¹ ≤ raoBlockSize q₁ q₂ β :=
  Nat.le_ceil _

/-- The literal presentation of `Game1a` is no easier than the projection presentation, at the
level of the `m`-fold repetition: coordinate by coordinate, the `Game1a` win event forces the
`game1aProj` one, because on it the repair map `naeFixVec` is the identity. -/
theorem value_game1a_parallelRepeat_le_proj (H : Hypergraph3 V) (k q₁ q₂ r : ℕ) (β : NNReal)
    (hβ : β ≤ 1) [Nonempty (EdgeChoice H k)] (m : ℕ) :
    ((game1a H k q₁ q₂ r β hβ).parallelRepeat m).value
      ≤ ((game1aProj H k q₁ q₂ r β hβ).parallelRepeat m).value := by
  classical
  refine Games.Game.value_le_of_forall_strategy _ (fun σ => ?_)
  refine le_trans ?_ (ProjectionGame.strategyValue_le_value
    ((game1aProj H k q₁ q₂ r β hβ).parallelRepeat m) σ)
  unfold Game.winProb ProjectionGame.winProb
  refine FDist.prob_mono _ (fun z hz => ?_)
  have hgoal : σ.1 z.1
      = fun i => (game1aProj H k q₁ q₂ r β hβ).proj (z.1 i) (z.2 i) (σ.2 z.2 i) := by
    funext i
    have hi := hz i
    have hfix : naeFixVec (questionTripled (z.2 i)) (σ.2 z.2 i) = σ.2 z.2 i :=
      naeFixVec_of_jointlyNAEVec hi.1
    show σ.1 z.1 i
      = fun t => coordProj (z.1 i).1 (naeFixVec (questionTripled (z.2 i)) (σ.2 z.2 i) t)
    rw [hfix]
    funext t
    exact hi.2 t
  exact hgoal

/-- Remark 4.17 of TR26-179 in the form used by Lemma 4.21: `Game1a[H,k,…]` is at least as hard as
the `⌊k/k₀⌋`-fold parallel repetition of the (projection-game presentation of) `Game1a[H,k₀,…]`.

The chain is Remark 4.17 (`value_game1a_eq_value_parallelRepeat`), then dropping the
`k mod k₀` left-over coordinates (`Game.value_parallelRepeat_add_le`), then regrouping the
remaining `⌊k/k₀⌋·k₀` coordinates into blocks (`Game.parallelRepeat_mul_value_le`), then Remark
4.17 again at block size `k₀` (through `Game.value_parallelRepeat_relabel`), and finally the
passage to the projection presentation. -/
theorem value_game1a_le_value_parallelRepeat_block (H : Hypergraph3 V) (k k₀ q₁ q₂ r : ℕ)
    (β : NNReal) (hβ : β ≤ 1) [Nonempty (EdgeChoice H k)] [Nonempty (EdgeChoice H k₀)]
    [Nonempty (EdgeChoice H 1)] :
    (game1a H k q₁ q₂ r β hβ).value
      ≤ ((game1aProj H k₀ q₁ q₂ r β hβ).parallelRepeat (k / k₀)).value := by
  classical
  obtain ⟨l, hl⟩ : ∃ l, (k / k₀) * k₀ + l = k :=
    ⟨k - (k / k₀) * k₀, by have := Nat.div_mul_le_self k k₀; omega⟩
  calc (game1a H k q₁ q₂ r β hβ).value
      = ((game1a H 1 q₁ q₂ r β hβ).parallelRepeat k).value :=
        value_game1a_eq_value_parallelRepeat H k q₁ q₂ r β hβ
    _ ≤ ((game1a H 1 q₁ q₂ r β hβ).parallelRepeat ((k / k₀) * k₀)).value := by
        have h := Game.value_parallelRepeat_add_le (game1a H 1 q₁ q₂ r β hβ)
          ((k / k₀) * k₀) l
        rwa [hl] at h
    _ ≤ (((game1a H 1 q₁ q₂ r β hβ).parallelRepeat k₀).parallelRepeat (k / k₀)).value :=
        Game.parallelRepeat_mul_value_le (game1a H 1 q₁ q₂ r β hβ) (k / k₀) k₀
    _ = ((game1a H k₀ q₁ q₂ r β hβ).parallelRepeat (k / k₀)).value := by
        rw [game1a_eq_relabel H k₀ q₁ q₂ r β hβ, Game.value_parallelRepeat_relabel]
    _ ≤ ((game1aProj H k₀ q₁ q₂ r β hβ).parallelRepeat (k / k₀)).value :=
        value_game1a_parallelRepeat_le_proj H k₀ q₁ q₂ r β hβ (k / k₀)

-- Note on Condition 3.9.  The paper's proof invokes "[Rao11] with some absolute constant
-- `c ∈ (0,1)`" and then appeals to Condition 3.9 for `k/k₀ ≫ c⁻¹ ε⁻² k^{1/5}`.  Condition 3.9
-- records only `40 ≤ C`; it says nothing about Rao's constant, so a version of Lemma 4.21
-- quantified over an abstract `c` would not follow from Table 1
-- (`Hardness/FourToOne/ERRATA.md` E89).  It follows
-- here because the parallel repetition theorem used comes with an *explicit* constant,
-- `Games.Rao.raoTheorem4Alpha = 10⁻⁶`, which is why this lemma is stated against
-- `Games.ProjectionGame.parallel_repetition_theorem4_explicit` rather than against the existential
-- `Games.Rao.raoTheorem4_projection_floorExponent`.
/-- The numeric estimate of Lemma 4.21 of TR26-179: Rao's bound at block size
`k₀ = ⌈2^{q₁+q₂}β⁻¹⌉` and `⌊k/k₀⌋` repetitions is at most `exp(-k^{1/5})`.

The chain is `(1-ε/12)^n ≤ exp(-n·ε/12)` with `n = ⌊10⁻⁶(ε/6)⌊k/k₀⌋⌋ ≥ 10⁻⁶(ε/6)⌊k/k₀⌋ - 1`,
`⌊k/k₀⌋ ≥ k^{1/4}/2^{q₁+q₂+1} - 1` (because `β⁻¹ = k^{3/4}`), and finally
`ε² k^{1/20} ≥ 4.32·10⁸·2^{q₁+q₂}` — which is `rao_target_le`, i.e. exactly the largeness that
`k ≥ ε^{-C}exp(exp ℓ₂)` with `C ≥ 40` supplies. -/
theorem raoBound_le_exp {C : ℝ} (P : Condition39 C) {q₁ : ℕ}
    (hq₁ : q₁ ≤ 6 * P.ell₁ * 4 ^ P.ell₁) :
    (1 - P.ε / 6 / 2) ^
        Nat.floor (raoTheorem4Alpha * (P.ε / 6) *
          ((P.k / raoBlockSize q₁ P.q₂ P.β : ℕ) : ℝ))
      ≤ Real.exp (-((P.k : ℝ) ^ ((1 : ℝ) / 5))) := by
  have hk1 : (1 : ℝ) ≤ (P.k : ℝ) := P.one_le_k
  have hk0 : (0 : ℝ) < (P.k : ℝ) := by linarith
  have hε0 := P.ε_pos
  have hε1 := P.ε_lt_one
  set k₀ : ℕ := raoBlockSize q₁ P.q₂ P.β with hk₀def
  set A : ℝ := (2 : ℝ) ^ (q₁ + P.q₂) with hA
  set K3 : ℝ := (P.k : ℝ) ^ ((3 : ℝ) / 4) with hK3
  set K5 : ℝ := (P.k : ℝ) ^ ((1 : ℝ) / 5) with hK5
  set K20 : ℝ := (P.k : ℝ) ^ ((1 : ℝ) / 20) with hK20
  set Kq : ℝ := (P.k : ℝ) ^ ((1 : ℝ) / 4) with hKq
  have hA1 : (1 : ℝ) ≤ A := by
    rw [hA]; exact one_le_pow₀ (by norm_num)
  have hA0 : (0 : ℝ) < A := by linarith
  have hone_le : ∀ t : ℝ, 0 ≤ t → (1 : ℝ) ≤ (P.k : ℝ) ^ t := by
    intro t ht
    have := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hk1 ht
    simpa using this
  have hK3ge : (1 : ℝ) ≤ K3 := by rw [hK3]; exact hone_le _ (by norm_num)
  have hK5ge : (1 : ℝ) ≤ K5 := by rw [hK5]; exact hone_le _ (by norm_num)
  have hK20ge : (1 : ℝ) ≤ K20 := by rw [hK20]; exact hone_le _ (by norm_num)
  have hKqge : (1 : ℝ) ≤ Kq := by rw [hKq]; exact hone_le _ (by norm_num)
  have hK3pos : (0 : ℝ) < K3 := by linarith
  -- `k = k^{1/4} · k^{3/4}` and `k^{1/4} = k^{1/20} · k^{1/5}`
  have hkfac : (P.k : ℝ) = Kq * K3 := by
    rw [hKq, hK3, ← Real.rpow_add hk0]
    norm_num
  have hqfac : Kq = K20 * K5 := by
    rw [hKq, hK20, hK5, ← Real.rpow_add hk0]
    norm_num
  -- `k₀ ≤ 2 A K3`
  have hβinv : P.β⁻¹ = K3 := by
    rw [hK3, P.β_eq, show (-(3 : ℝ) / 4) = -((3 : ℝ) / 4) by ring, Real.rpow_neg hk0.le, inv_inv]
  have hβinv0 : (0 : ℝ) < (2 : ℝ) ^ (q₁ + P.q₂) * P.β⁻¹ := by
    have := P.β_pos
    positivity
  have hk₀pos : 0 < k₀ := by
    rw [hk₀def, raoBlockSize]
    exact Nat.ceil_pos.2 hβinv0
  have hk₀R : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast hk₀pos
  have hk₀le : (k₀ : ℝ) ≤ 2 * (A * K3) := by
    have hc : (k₀ : ℝ) < (2 : ℝ) ^ (q₁ + P.q₂) * P.β⁻¹ + 1 := by
      rw [hk₀def, raoBlockSize]
      exact Nat.ceil_lt_add_one hβinv0.le
    rw [hβinv] at hc
    nlinarith [hA1, hK3ge]
  -- `Kq ≤ 2 A (m + 1)` where `m = ⌊k/k₀⌋`
  have hlt : P.k < k₀ * (P.k / k₀ + 1) := by
    have h1 := Nat.div_add_mod P.k k₀
    have h2 : P.k % k₀ < k₀ := Nat.mod_lt _ hk₀pos
    have h3 := Nat.add_lt_add_left h2 (k₀ * (P.k / k₀))
    rw [h1] at h3
    rw [Nat.mul_succ]
    exact h3
  have hltR : (P.k : ℝ) < (k₀ : ℝ) * (((P.k / k₀ : ℕ) : ℝ) + 1) := by
    have := (Nat.cast_lt (α := ℝ)).2 hlt
    push_cast at this
    linarith
  have hKqle : Kq ≤ 2 * A * (((P.k / k₀ : ℕ) : ℝ) + 1) := by
    have hm0 : (0 : ℝ) ≤ ((P.k / k₀ : ℕ) : ℝ) := Nat.cast_nonneg _
    have hchain : Kq * K3 ≤ (2 * A * (((P.k / k₀ : ℕ) : ℝ) + 1)) * K3 := by
      nlinarith [hltR, hk₀le, hkfac, hm0, hK3pos]
    exact le_of_mul_le_mul_right hchain hK3pos
  -- the target largeness
  have htarget := rao_target_le P hq₁
  rw [← hA, ← hK20] at htarget
  -- the floor estimate
  set y : ℝ := raoTheorem4Alpha * (P.ε / 6) * ((P.k / k₀ : ℕ) : ℝ) with hy
  have hyfloor : y - 1 ≤ (Nat.floor y : ℝ) := by
    have := Nat.lt_floor_add_one y
    linarith
  -- the main numeric inequality
  have hfinal : K5 ≤ (Nat.floor y : ℝ) * (P.ε / 12) := by
    have hx0 : (0 : ℝ) ≤ P.ε / 12 := by linarith
    have hstep : (y - 1) * (P.ε / 12) ≤ (Nat.floor y : ℝ) * (P.ε / 12) :=
      mul_le_mul_of_nonneg_right hyfloor hx0
    refine le_trans ?_ hstep
    rw [hy, raoTheorem4Alpha]
    have hbig : (432000000 : ℝ) * A * K5 ≤ P.ε ^ 2 * Kq := by
      rw [hqfac]
      nlinarith [htarget, hK5ge]
    set M : ℝ := ((P.k / k₀ : ℕ) : ℝ) with hMdef
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have hM2A : Kq - 2 * A ≤ 2 * A * M := by linarith [hKqle]
    have h1 : P.ε ^ 2 * (Kq - 2 * A) ≤ P.ε ^ 2 * (2 * A * M) :=
      mul_le_mul_of_nonneg_left hM2A (sq_nonneg _)
    have hε2 : P.ε ^ 2 ≤ K5 := by nlinarith
    have e1 : A * P.ε ^ 2 ≤ A * K5 := mul_le_mul_of_nonneg_left hε2 hA0.le
    have e2 : A * P.ε ≤ A * K5 := mul_le_mul_of_nonneg_left (by linarith) hA0.le
    have hA2 : (0 : ℝ) < 2 * A := by linarith
    have hAK5 : (0 : ℝ) ≤ A * K5 := mul_nonneg hA0.le (by linarith)
    have hmul : 2 * A * (72000000 * K5 + 6000000 * P.ε) ≤ 2 * A * (P.ε ^ 2 * M) := by
      linarith [hbig, h1, e1, e2, hAK5]
    have hgoal' : 72000000 * K5 + 6000000 * P.ε ≤ P.ε ^ 2 * M :=
      le_of_mul_le_mul_left hmul hA2
    linarith [hgoal']
  have hxle : (0 : ℝ) ≤ 1 - P.ε / 12 := by linarith
  have h1 : (1 : ℝ) - P.ε / 12 ≤ Real.exp (-(P.ε / 12)) := by
    linarith [Real.add_one_le_exp (-(P.ε / 12))]
  calc (1 - P.ε / 6 / 2) ^ Nat.floor y
      = (1 - P.ε / 12) ^ Nat.floor y := by congr 1; ring
    _ ≤ (Real.exp (-(P.ε / 12))) ^ Nat.floor y := pow_le_pow_left₀ hxle h1 _
    _ = Real.exp (-((Nat.floor y : ℝ) * (P.ε / 12))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-K5) := Real.exp_le_exp.2 (by linarith)

-- Erratum: the last display in the proof of Lemma 4.21 prints `exp(-k^{-1/5})`; the
-- statement of the lemma (and the use made of it in Lemma 4.25) has `exp(-k^{1/5})`, which is
-- what is meant.
/-- **Lemma 4.21 (Game1a soundness) of TR26-179**: under Condition 3.9, if in every `4^r`-colouring
of `H` at least an `ε` fraction of the edges are monochromatic, then
`val(Game1a[H, k, q₁, q₂, 2r, β]) ≤ exp(-k^{1/5})`.

The proof is the paper's: Lemma 4.20 at block size `k₀ = ⌈2^{q₁+q₂}β⁻¹⌉`, then [Rao11, Theorem
1.4] (`Games.ProjectionGame.parallel_repetition_theorem4_explicit`) applied to the
projection-game presentation `game1aProj`, then the numeric estimate `raoBound_le_exp`. The
advice length ranges over `q₁ ≤ 6ℓ₁·4^{ℓ₁}`, which includes the critical advice length of the
game `Game2c`. -/
theorem value_game1a_le_exp {C : ℝ} (P : Condition39 C) {q₁ : ℕ}
    (hq₁ : q₁ ≤ 6 * P.ell₁ * 4 ^ P.ell₁) {H : Hypergraph3 V}
    [Nonempty (EdgeChoice H P.k)] (hHne : H.edges.Nonempty)
    (hH : NoCasePow H 4 P.r P.ε) :
    (game1a H P.k q₁ P.q₂ (2 * P.r) (betaNN P) (betaNN_le_one P)).value
      ≤ Real.exp (-((P.k : ℝ) ^ ((1 : ℝ) / 5))) := by
  classical
  set k₀ : ℕ := raoBlockSize q₁ P.q₂ P.β with hk₀
  haveI : Nonempty (EdgeChoice H k₀) := nonempty_edgeChoice H hHne k₀
  haveI : Nonempty (EdgeChoice H 1) := nonempty_edgeChoice H hHne 1
  have hrpos : 0 < 2 * P.r := by have := P.r_pos; omega
  -- Lemma 4.20 at block size `k₀`
  have h20 : (game1a H k₀ q₁ P.q₂ (2 * P.r) (betaNN P) (betaNN_le_one P)).value
      ≤ 1 - P.ε / 6 :=
    value_game1a_le_one_sub (betaNN_le_one P) (betaNN_pos P) hrpos P.ε_pos P.ε_lt_one
      (by rw [hk₀, coe_betaNN]; exact le_raoBlockSize q₁ P.q₂ P.β)
      ((noCasePow_two_two_mul_iff H P.r P.ε).2 hH)
  have h20' : (game1aProj H k₀ q₁ P.q₂ (2 * P.r) (betaNN P) (betaNN_le_one P)).value
      ≤ 1 - P.ε / 6 := by
    rw [value_game1aProj_eq H k₀ q₁ P.q₂ (2 * P.r) (betaNN P) (betaNN_le_one P) hrpos]
    exact h20
  -- [Rao11, Theorem 1.4], as proved in `Games.Rao.Theorem4`
  have hrao :=
    ProjectionGame.parallel_repetition_theorem4_explicit
      (game1aProj H k₀ q₁ P.q₂ (2 * P.r) (betaNN P) (betaNN_le_one P))
      (P.k / k₀) (by linarith [P.ε_pos]) h20'
  calc (game1a H P.k q₁ P.q₂ (2 * P.r) (betaNN P) (betaNN_le_one P)).value
      ≤ ((game1aProj H k₀ q₁ P.q₂ (2 * P.r) (betaNN P) (betaNN_le_one P)).parallelRepeat
          (P.k / k₀)).value :=
        value_game1a_le_value_parallelRepeat_block H P.k k₀ q₁ P.q₂ (2 * P.r) (betaNN P)
          (betaNN_le_one P)
    _ ≤ (1 - P.ε / 6 / 2) ^
          Nat.floor (raoTheorem4Alpha * (P.ε / 6) * ((P.k / k₀ : ℕ) : ℝ)) := hrao
    _ ≤ Real.exp (-((P.k : ℝ) ^ ((1 : ℝ) / 5))) := raoBound_le_exp P hq₁

end

end Hardness.FourToOne.Outer
