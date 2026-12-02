import PCP.DinurHarsha.Preliminaries

/-!
# Formal definitions for Dinur–Harsha

This file formalises the key definitions from Dinur–Harsha,
*Composition of low-error 2-query PCPs using decodable PCPs*:

* **Section 2.2:** Label-Cover instances (Definition 2.2),
  Robust PCP verifiers (Definition 2.3), proof degree (Definition 2.6).
* **Section 3:** PCP decoders (Definition 3.1) and decodable PCPs
  (Definition 3.2), including the robust variant.

The definitions deliberately mirror the paper's notation:
local views are sequences `Fin q → α`, agreement is `agrSet`,
and "robust" soundness averages local-view agreement with the
set of accepting local views.

We use lower-case `α`-style names because `Σ` is reserved in Lean 4
for `Sigma` types.
-/

namespace PCP.DinurHarsha
section

open scoped BigOperators

noncomputable section

/-! ## Section 2.2 — Label-Cover -/

/--
**Definition 2.2.** A Label-Cover instance is specified by a quadruple
`(G = (U, V, E), α₁, α₂, F)` where `G` is a bipartite graph, `α₁, α₂`
are alphabets, and `F` is a family of projections, one per edge.
-/
structure LabelCover (U V α₁ α₂ : Type*) where
  /-- The edge set of the bipartite graph. -/
  edges : Finset (U × V)
  /-- The projection constraint for each pair (only meaningful on edges). -/
  proj : U × V → α₁ → α₂
  /-- Predicate selecting the "valid" left labelings — the labelings over
  which `ValueAtMost` quantifies (`value` maximizes over all labelings). For LCs not
  derived from a robust PCP, this is typically `fun _ => True` (no restriction). For
  `V.toLabelCover x`, it is the "accepting view" condition `∀ R, V.predicate x R (L₁ R)`,
  matching the paper's restriction (in Lemma 2.5) of LC labelings to those whose left
  labels are accepting views. -/
  validLeftLabel : (U → α₁) → Prop := fun _ => True

/--
A labeling assigns a left-alphabet symbol to each `U`-vertex and a
right-alphabet symbol to each `V`-vertex.
-/
abbrev Labeling (U V α₁ α₂ : Type*) := (U → α₁) × (V → α₂)

namespace LabelCover

variable {U V α₁ α₂ : Type*}

/--
A labeling `L = (L₁, L₂)` satisfies edge `e = (u, v)` iff the projection
sends the left label to the right label: `f_e(L₁(u)) = L₂(v)`.
-/
@[reducible] def SatisfiesEdge (I : LabelCover U V α₁ α₂) (L : Labeling U V α₁ α₂)
    (e : U × V) : Prop :=
  I.proj e (L.1 e.1) = L.2 e.2

/-- `SatisfiesEdge` is decidable when the right alphabet has decidable equality. -/
instance satisfiesEdge_decidable [DecidableEq α₂]
    (I : LabelCover U V α₁ α₂) (L : Labeling U V α₁ α₂) (e : U × V) :
    Decidable (I.SatisfiesEdge L e) := by
  unfold LabelCover.SatisfiesEdge
  exact inferInstance

/--
Fraction of edges satisfied by a labeling. Returns `0` when the edge set
is empty (vacuous case).
-/
def satFrac [DecidableEq α₂]
    (I : LabelCover U V α₁ α₂) (L : Labeling U V α₁ α₂) : ℝ :=
  if I.edges.card = 0 then 0
  else ((I.edges.filter (I.SatisfiesEdge L)).card : ℝ) / I.edges.card

/--
**Value of a Label-Cover instance:** the maximum fraction of edges
satisfied over all labelings (ignoring `validLeftLabel`). The maximum is taken over the
set of values with `0` inserted, so it is `0` when there are no labelings.
-/
def value [Fintype U] [Fintype V] [Fintype α₁] [Fintype α₂] [DecidableEq α₂]
    (I : LabelCover U V α₁ α₂) : ℝ := by
  classical
  exact
    (insert (0 : ℝ)
        ((Finset.univ : Finset (Labeling U V α₁ α₂)).image I.satFrac)).max'
      (Finset.insert_nonempty _ _)

/--
**`HasValueOne`:** some labeling satisfies every edge.
-/
def HasValueOne (I : LabelCover U V α₁ α₂) : Prop :=
  ∃ L : Labeling U V α₁ α₂, ∀ e ∈ I.edges, I.SatisfiesEdge L e

/-- Every labeling with a *valid* left-label component satisfies at most a
`δ` fraction of edges. The validity is controlled by `I.validLeftLabel`.

For LCs with `validLeftLabel = fun _ => True` (the default), this recovers
the standard "every labeling has satFrac ≤ δ" notion. For verifier-derived
LCs where `validLeftLabel L₁ := ∀ R, V.predicate x R (L₁ R)`, the bound
holds only over accepting-view labelings — matching the paper's
Lemma 2.5 semantics. For such instances `ValueAtMost I δ` is weaker than `I.value ≤ δ`,
since `value` maximizes over all labelings. -/
def ValueAtMost [DecidableEq α₂] (I : LabelCover U V α₁ α₂) (δ : ℝ) : Prop :=
  ∀ L : Labeling U V α₁ α₂, I.validLeftLabel L.1 → satFrac I L ≤ δ

end LabelCover

/-! ## Section 2.2 — Robust PCP verifier -/

/--
**Definition 2.3 (Robust PCP verifier).**

A robust PCP verifier with query complexity `q`, proof length `m`, and
proof alphabet `α`. On input `x : Stmt` and random string `R : Rand`,
it computes a local window of `q` proof positions and a local predicate
on the resulting `α^q`-view.

The structure also records the language: `validProof x π` asserts that
`π` is a globally valid proof for `x`.
-/
structure RobustPCPVerifier
    (Stmt : Type*) (α : Type*) (m q : ℕ) (Rand : Type*) [Fintype Rand] where
  /-- Local window: `q` positions in `Fin m` chosen from `(x, R)`. -/
  window : Stmt → Rand → Fin q → Fin m
  /-- Local predicate on the `q`-symbol view, dependent on `(x, R)`. -/
  predicate : Stmt → Rand → (Fin q → α) → Prop
  /-- Globally valid proofs. -/
  validProof : Stmt → (Fin m → α) → Prop

namespace RobustPCPVerifier

variable {Stmt α Rand : Type*} {m q : ℕ} [Fintype Rand]
variable (V : RobustPCPVerifier Stmt α m q Rand)

/-- The local view of `π` at randomness `R`. -/
def localView (x : Stmt) (π : Fin m → α) (R : Rand) : Fin q → α :=
  fun j => π (V.window x R j)

/-- The statement `x` has a valid proof. -/
def HasValidProof (x : Stmt) : Prop := ∃ π : Fin m → α, V.validProof x π

/--
**Completeness.** For every `x` with a valid proof, some proof always
makes the local predicate hold.
-/
def Completeness : Prop :=
  ∀ x : Stmt, V.HasValidProof x →
    ∃ π : Fin m → α, ∀ R : Rand, V.predicate x R (V.localView x π R)

/--
**Robust soundness (Definition 2.3).**

For every `x` without a valid proof and every proof `π`, the average
agreement of the local view with the *accepting* local views is at most `δ`.
-/
def RobustSoundness [Fintype α] [DecidableEq α] (δ : ℝ) : Prop := by
  classical
  exact
    ∀ x : Stmt, ¬ V.HasValidProof x → ∀ π : Fin m → α,
      Probability.avg (fun R : Rand =>
        agrSet (V.localView x π R)
          ((Finset.univ : Finset (Fin q → α)).filter (V.predicate x R))) ≤ δ

/-- The set of random strings whose local window touches a given proof index. -/
def participatingRands (x : Stmt) (i : Fin m) : Finset Rand := by
  classical
  exact (Finset.univ : Finset Rand).filter
    (fun R => ∃ j : Fin q, V.window x R j = i)

/--
**Definition 2.6 (Proof degree).** The maximum number of local windows
that involve any single proof position.  The convention is `0` when
the proof length `m` is zero.
-/
def proofDegree (x : Stmt) : ℕ := by
  classical
  exact
    if hm : 0 < m then
      ((Finset.univ : Finset (Fin m)).image
            (fun i => (V.participatingRands x i).card)).max'
          ⟨(V.participatingRands x ⟨0, hm⟩).card,
            Finset.mem_image.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩⟩
    else 0

/-- A robust PCP verifier is **regular** when every proof index participates
in the same number of windows. -/
def IsRegular (x : Stmt) (d : ℕ) : Prop :=
  ∀ i : Fin m, (V.participatingRands x i).card = d

end RobustPCPVerifier

/-! ## Section 3 — PCP decoders and decodable PCPs -/

/--
**Definition 3.1 (PCP decoder).**

A PCP decoder for `CircuitSat_α` with input alphabet `α` and proof
alphabet `β`. On input a statement (paper: a circuit) and a witness
index, it computes a local window into a dPCP and a decoding function
returning either a witness symbol or `⊥` (`none`).
-/
structure PCPDecoder
    (Stmt : Type*) (α : Type*) (k : ℕ) (β : Type*) (m q : ℕ) (Rand : Type*)
    [Fintype Rand] where
  /-- Local window of `q` proof positions, dependent on `(x, j, R)`. -/
  window : Stmt → Fin k → Rand → Fin q → Fin m
  /-- Local decoding function returning `some` symbol or `none = ⊥`. -/
  decode : Stmt → Fin k → Rand → (Fin q → β) → Option α
  /-- Globally valid witnesses. -/
  validWitness : Stmt → (Fin k → α) → Prop

namespace PCPDecoder

variable {Stmt α β Rand : Type*} {k m q : ℕ} [Fintype Rand]
variable (D : PCPDecoder Stmt α k β m q Rand)

/-- The local view of a dPCP `π` at index `j` and randomness `R`. -/
def localView (x : Stmt) (π : Fin m → β) (j : Fin k) (R : Rand) : Fin q → β :=
  fun s => π (D.window x j R s)

/--
**Completeness (Definition 3.2).** For every statement and valid witness, some
dPCP causes the decoder to output the correct symbol for every index.
-/
def Completeness : Prop :=
  ∀ (x : Stmt) (y : Fin k → α),
    D.validWitness x y →
      ∃ π : Fin m → β,
        ∀ (j : Fin k) (R : Rand),
          D.decode x j R (D.localView x π j R) = some (y j)

/--
**List-decoding soundness with list size `L` (Definition 3.2).**

For every dPCP, there is a list of at most `L` valid witnesses such that
the probability (over uniformly random `j` and `R`) that the decoder
output is neither `⊥` nor consistent with one of the list members is
at most `δ`.
-/
def Soundness (L : ℕ) (δ : ℝ) : Prop :=
  ∀ (x : Stmt) (π : Fin m → β),
    ∃ (ℓ : ℕ) (_ : ℓ ≤ L) (witnesses : Fin ℓ → (Fin k → α)),
      (∀ i, D.validWitness x (witnesses i)) ∧
        Probability.eventProb
          (fun p : Fin k × Rand =>
            let j := p.1
            let R := p.2
            let decoded := D.decode x j R (D.localView x π j R)
            decoded ≠ none ∧
              ∀ i : Fin ℓ, decoded ≠ some (witnesses i j)) ≤ δ

/--
**Robust Soundness (Definition 3.2).**

Like `Soundness`, but with the average-agreement form: the average over
`(j, R)` of the agreement between the local view and the *bad* local
views (those that decode to something other than `⊥` and inconsistent
with every list member) is at most `δ`.
-/
def RobustSoundness [Fintype β] [DecidableEq β] (L : ℕ) (δ : ℝ) : Prop := by
  classical
  exact
    ∀ (x : Stmt) (π : Fin m → β),
      ∃ (ℓ : ℕ) (_ : ℓ ≤ L) (witnesses : Fin ℓ → (Fin k → α)),
        (∀ i, D.validWitness x (witnesses i)) ∧
          Probability.avg (fun p : Fin k × Rand =>
            let j := p.1
            let R := p.2
            agrSet (D.localView x π j R)
              ((Finset.univ : Finset (Fin q → β)).filter (fun w =>
                D.decode x j R w ≠ none ∧
                  ∀ i : Fin ℓ, D.decode x j R w ≠ some (witnesses i j)))) ≤ δ

end PCPDecoder

end

end
end PCP.DinurHarsha
