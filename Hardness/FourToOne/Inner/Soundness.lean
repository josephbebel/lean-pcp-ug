import ForMathlib.LinearAlgebra.DomainAutomorphisms
import Hardness.FourToOne.Inner.CorrectedGame
import Hardness.FourToOne.Inner.IndexedSunflower
import Hardness.FourToOne.Inner.PacketGeometry
import Hardness.FourToOne.Inner.PacketCounts
import Hardness.FourToOne.Inner.FramePairs
import Hardness.FourToOne.Inner.Decoder
import Hardness.FourToOne.Inner.IndependentPairs
import Hardness.FourToOne.Inner.Pruning
import Hardness.FourToOne.Inner.Shadow
import Hardness.FourToOne.Inner.Reparam
import Hardness.FourToOne.Inner.LowRankExtension
import Hardness.FourToOne.Middle.LinearDecoding
import Hardness.FourToOne.Prelim.ListDecoding
import Hardness.FourToOne.Prelim.FoldedExtension
import Grassmann.Counting.Hyperplanes

/-!
# Soundness estimates for the inner 4-to-1 game

This module develops packet and window estimates from Sections 6 and 7 of the 4-to-1 hardness paper. The proved estimates include the pre-answerability bound for `q₀ ≥ 2` and reusable lemmas for the decoding and pruning arguments.
-/

set_option synthInstance.maxSize 4000

namespace Hardness.FourToOne.Inner

export ForMathlib (exists_domainEquiv_of_range_eq card_image_eq_of_range_eq
  exists_prefixPreserving_extension)

open scoped BigOperators Classical

open Games FourToOne.Outer FourToOne.Middle Grassmann.Pseudorandom
open Probability Grassmann Boolean
open UniqueGames.DKKMS

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]

/-! ## Notation 6.32: the seven-component law `D_in^+`

`game3UnfoldedQuestions` samples `(ℰ, 𝒰, ℰ', 𝒰', 𝒜)` and forgets `𝒜`, keeping `L = σ(𝒜_{[ℓ₁]})` and
`L' = σ(𝒜_{[ℓ₁+1]})`. `D_in^+` additionally keeps `Q = σ(𝒜_{[q₀]})` and the critical index. It is
defined by the same sampler with an extra projection, so `dInPlus_map_eq_game3UnfoldedQuestions`
holds by `simp`, without a coupling argument.

The sample keeps Alice's unfolded subspace `L` (not `L + 𝒩(ℰ,𝒰)`), because the window
comparisons of §6.4 use a law on `ℓ₁`-dimensional subspaces. Reads of the folded strategy go
through `foldAlice z.1` and `foldedAliceSubRow`; the predicates of §6.4 read the unfolded
table. -/

/-- A sample of `D_in^+`: Alice's unfolded question, the prefix span `Q` together with Bob's
unfolded question, and the critical index (used by the conditional laws of §6.4.3). Forgetting
`critical` and `Q` gives the verifier's question pair. -/
structure DinSample (H : Hypergraph3 V) (k t : ℕ) where
  alice : AliceQ3 H k t
  rest : Submodule (ZMod 2) (PacketVec V k t) × BobQ3 V k t
  critical : Fin t
  deriving Fintype

/-- **Notation 6.32 of TR26-179**: `D_in^+`, the joint law of `(ℰ, 𝒰, L, Q, ℰ', 𝒰', L')` where
`(ℰ, 𝒰, ℰ', 𝒰', 𝒜)` is the sample of Definition 6.29's verifier and
`Q = σ(𝒜_{[q₀]})`, `L = σ(𝒜_{[ℓ₁]})`, `L' = σ(𝒜_{[ℓ₁+1]})`. -/
def dInPlus (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s q₀ : ℕ) (hq₀ : q₀ ≤ 2 * ℓ₁) (hℓ₁ : 1 ≤ ℓ₁)
    (β : NNReal) (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] :
    FDist (DinSample H k t) :=
  (FDist.pi fun _ : Fin t => FDist.uniform (EdgeChoice H k)).bind fun Es =>
    (innerJoint (fun j => tripledOf (Es j)) β hβ ℓ₂).bind fun w =>
      (uniformAdvice (ℓ := 2 * ℓ₁) (q := advLength (2 * ℓ₁) s) (critOne w.1) w.2.2.1).map fun A =>
        ⟨(Es, w.2.1, sigmaSub w.1 ℓ₁ s ℓ₁ (by omega) A),
          (sigmaSub w.1 ℓ₁ s q₀ hq₀ A,
            (w.2.2.1, w.2.2.2, sigmaSub w.1 ℓ₁ s (ℓ₁ + 1) (by omega) A)), w.1⟩

/-- `D_in^+` refines the unfolded question law: forgetting `Q` and the critical index sends
`dInPlus` to `game3UnfoldedQuestions`. This identifies the law that the statements of §6.4 are
about with the verifier's.

The statement concerns the unfolded question law `game3UnfoldedQuestions`, not `Game3`'s folded
law `game3Questions`; the two are related through `foldAlice`. -/
theorem dInPlus_map_eq_game3UnfoldedQuestions (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s q₀ : ℕ)
    (hq₀ : q₀ ≤ 2 * ℓ₁) (hℓ₁ : 1 ≤ ℓ₁) (β : NNReal) (hβ : β ≤ 1) [NeZero t]
    [Nonempty (EdgeChoice H k)] :
    (dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ).map (fun z => (z.2.2, z.1))
      = game3UnfoldedQuestions H k ℓ₁ ℓ₂ t s hℓ₁ β hβ := by
  simp only [dInPlus, game3UnfoldedQuestions, FDist.map_bind, FDist.map_map]

/-- `Q ⊆ L ⊆ L'` on the support of `D_in^+`, by `sigmaSub_mono` applied twice.

The hypothesis `hq₀ℓ : q₀ ≤ ℓ₁` is not implied by Condition 3.9's `q₀_le : q₀ ≤ 2ℓ₁`, and without
it the inclusion `Q ⊆ L` fails; the paper uses it implicitly in §6.4 (Definition 6.47 has
`Q ⊆ L ⊆ W` with `dim L = ℓ₁`). It follows from Table 1 (`ℓ₁ ≥ C log₂(1/τ₀)` and `τ₀` is a tower
in `q₀`); that derivation is `q₀_le_ell₁`. Here it is a hypothesis because the statement is over
raw `ℕ` parameters rather than a `Condition39 C`. -/
theorem le_of_mem_support_dInPlus (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s q₀ : ℕ)
    (hq₀ : q₀ ≤ 2 * ℓ₁) (hq₀ℓ : q₀ ≤ ℓ₁) (hℓ₁ : 1 ≤ ℓ₁) (β : NNReal) (hβ : β ≤ 1) [NeZero t]
    [Nonempty (EdgeChoice H k)] (z : DinSample H k t)
    (hz : (dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ).p z ≠ 0) :
    z.2.1 ≤ z.1.2.2 ∧ z.1.2.2 ≤ z.2.2.2.2 := by
  classical
  rw [dInPlus] at hz
  obtain ⟨Es, -, hz⟩ := exists_of_bind_p_ne_zero hz
  obtain ⟨w, -, hz⟩ := exists_of_bind_p_ne_zero hz
  obtain ⟨A, -, hzeq⟩ := exists_of_map_p_ne_zero hz
  subst hzeq
  exact ⟨sigmaSub_mono w.1 ℓ₁ s q₀ ℓ₁ hq₀ℓ hq₀ (by omega) A,
    sigmaSub_mono w.1 ℓ₁ s ℓ₁ (ℓ₁ + 1) (by omega) (by omega) (by omega) A⟩

/-! ## Notation 6.34: packets -/

/-- **Notation 6.34**: an *Alice-packet* `(ℰ, 𝒰)`. -/
abbrev AlicePacket3 (H : Hypergraph3 V) (k t : ℕ) : Type _ :=
  EdgeSeq H k t × (Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k)))

/-- **Notation 6.34**: a *Bob-packet* `(ℰ', 𝒰')`. -/
abbrev BobPacket3 (V : Type*) [Fintype V] [LinearOrder V] (k t : ℕ) : Type _ :=
  (Fin t → Finset (VertexIndex V k)) × (Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k)))

/-- The Alice-packet `(ℰ, 𝒰)` of an unfolded Alice question `(ℰ, 𝒰, L)`. -/
abbrev alicePacket3 {H : Hypergraph3 V} {k t : ℕ} (y : AliceQ3 H k t) : AlicePacket3 H k t :=
  (y.1, y.2.1)

/-- The Bob-packet `(ℰ', 𝒰')` of an unfolded Bob question `(ℰ', 𝒰', L')`. -/
abbrev bobPacket3 {k t : ℕ} (x : BobQ3 V k t) : BobPacket3 V k t := (x.1, x.2.1)

/-- `𝒱(ℰ)` for an Alice-packet. -/
abbrev alicePacketSpace {H : Hypergraph3 V} {k t : ℕ} (p : AlicePacket3 H k t) :
    Submodule (ZMod 2) (PacketVec V k t) :=
  packetSpace fun j => (tripledOf (p.1 j)).carrier

/-- `𝒱(ℰ')` for a Bob-packet. -/
abbrev bobPacketSpace {k t : ℕ} (p : BobPacket3 V k t) :
    Submodule (ZMod 2) (PacketVec V k t) :=
  packetSpace p.1

/-! ## Notation 6.35: Alice- and Bob-tables

The entries are `nil` (`none`) or a linear functional on the question's subspace.  The index is
the *unfolded* question of Notation 6.34, which is exactly `AliceQ3`/`BobQ3`. -/

/-- **Notation 6.35**: an Alice-table `F[ℰ,𝒰,L] ∈ L^* ∪ {nil}`. -/
def AliceTable3 (H : Hypergraph3 V) (k t : ℕ) : Type _ :=
  (y : AliceQ3 H k t) → Option (y.2.2 →ₗ[ZMod 2] ZMod 2)

/-- **Notation 6.35**: a Bob-table `G[ℰ',𝒰',L'] ∈ (L')^* ∪ {nil}`. -/
def BobTable3 (V : Type*) [Fintype V] [LinearOrder V] (k t : ℕ) : Type _ :=
  (x : BobQ3 V k t) → Option (x.2.2 →ₗ[ZMod 2] ZMod 2)

/-- **Definition 6.29's folded Alice question** at a packet `(ℰ,𝒰)` and an advice span `L`:
`(ℰ, 𝒰, L + 𝒩(ℰ,𝒰))`. These are the Alice questions that `game3Questions` produces (see
`foldAlice` in `Hardness.FourToOne.Inner.Game3`), so a strategy's Alice table is read only at
questions of this shape. -/
def foldedAliceQ {H : Hypergraph3 V} {k t : ℕ} (p : AlicePacket3 H k t)
    (L : Submodule (ZMod 2) (PacketVec V k t)) : AliceQ3 H k t :=
  (p.1, p.2, L ⊔ (packetOf p.1 p.2).packetN)

@[simp] theorem foldedAliceQ_fst {H : Hypergraph3 V} {k t : ℕ} (p : AlicePacket3 H k t)
    (L : Submodule (ZMod 2) (PacketVec V k t)) : (foldedAliceQ p L).1 = p.1 := rfl

@[simp] theorem foldedAliceQ_snd_fst {H : Hypergraph3 V} {k t : ℕ} (p : AlicePacket3 H k t)
    (L : Submodule (ZMod 2) (PacketVec V k t)) : (foldedAliceQ p L).2.1 = p.2 := rfl

@[simp] theorem foldedAliceQ_snd_snd {H : Hypergraph3 V} {k t : ℕ} (p : AlicePacket3 H k t)
    (L : Submodule (ZMod 2) (PacketVec V k t)) :
    (foldedAliceQ p L).2.2 = L ⊔ (packetOf p.1 p.2).packetN := rfl

/-- `L ⊆ L + 𝒩(ℰ,𝒰)`: the advice span sits inside the folded question's subspace. -/
theorem le_foldedAliceQ {H : Hypergraph3 V} {k t : ℕ} (p : AlicePacket3 H k t)
    (L : Submodule (ZMod 2) (PacketVec V k t)) : L ≤ (foldedAliceQ p L).2.2 := le_sup_left

/-- The restriction of a folded strategy to the unfolded subspace `L`:
`L ↦ F[ℰ, 𝒰, L + 𝒩(ℰ,𝒰)]|_L`. It is the initial table of Section 6.5 before pruning, and keeps
the folded index that Claim 6.58 needs. -/
def foldedAliceSubRow {H : Hypergraph3 V} {k t : ℕ} (F : AliceTable3 H k t)
    (p : AlicePacket3 H k t) : SubTable (Fin t × VertexIndex V k × VertexIndex V k) :=
  fun L => (F (foldedAliceQ p L)).map (resLE (le_foldedAliceQ p L))

/-- `foldedAliceSubRow` on the Grassmann vertices `Gr(PacketVec V k t, ell)`, as a partial
assignment; used for list extraction from masked rows. -/
def foldedAliceRow {H : Hypergraph3 V} {k t : ℕ} (ell : ℕ) (F : AliceTable3 H k t)
    (p : AlicePacket3 H k t) : PartialAssignment (PacketVec V k t) ell :=
  fun L => foldedAliceSubRow F p (L : Submodule F2 (PacketVec V k t))

/-- The row `L ↦ F[ℰ, 𝒰, L]` of an Alice table at a fixed packet (Notation 6.35). The
answerability and verification events of Section 6.4 read this entry; compare
`foldedAliceSubRow`, which reads a folded strategy. -/
def aliceSubRow {H : Hypergraph3 V} {k t : ℕ} (F : AliceTable3 H k t)
    (p : AlicePacket3 H k t) : SubTable (Fin t × VertexIndex V k × VertexIndex V k) :=
  fun L => F (p.1, p.2, L)

/-- `aliceSubRow` on the Grassmann vertices `Gr(PacketVec V k t, ell)`, as a partial
assignment; used by Definition 6.47 and Theorem 3.2. -/
def aliceRow {H : Hypergraph3 V} {k t : ℕ} (ell : ℕ) (F : AliceTable3 H k t)
    (p : AlicePacket3 H k t) : PartialAssignment (PacketVec V k t) ell :=
  fun L => aliceSubRow F p (L : Submodule F2 (PacketVec V k t))

/-- The unfolded table `F*[ℰ,𝒰,L] = F[ℰ, 𝒰, L + 𝒩(ℰ,𝒰)]|_L` obtained by restricting a folded
strategy `F`: the initial table of Section 6.5, before pruning. Transferability is proved for
the pruned table. -/
def rowTable {H : Hypergraph3 V} {k t : ℕ} (F : AliceTable3 H k t) : AliceTable3 H k t :=
  fun y => foldedAliceSubRow F (alicePacket3 y) y.2.2

@[simp] theorem rowTable_apply {H : Hypergraph3 V} {k t : ℕ} (F : AliceTable3 H k t)
    (y : AliceQ3 H k t) : rowTable F y = foldedAliceSubRow F (alicePacket3 y) y.2.2 := rfl

/-- The event `F[ℰ,𝒰,L] = f|_L` for an *ambient* functional `f`, with the §3.2.2 convention that
it fails when the entry is `nil`. -/
def AliceAgrees {H : Hypergraph3 V} {k t ell : ℕ} (F : AliceTable3 H k t)
    (p : AlicePacket3 H k t) (f : PacketVec V k t →ₗ[ZMod 2] ZMod 2)
    (L : Gr (PacketVec V k t) ell) : Prop :=
  ∃ g, aliceRow ell F p L = some g ∧
    ∀ v : (L : Submodule F2 (PacketVec V k t)), g v = f (v : PacketVec V k t)

/-- The event `G[ℰ',𝒰',L'] = f|_{L'}` for an ambient functional `f`, over an ambient subspace
`L'` (Bob's spaces range over `MGr`, not over a `Gr` vertex type). -/
def BobAgrees {k t : ℕ} (G : BobTable3 V k t) (p : BobPacket3 V k t)
    (f : PacketVec V k t →ₗ[ZMod 2] ZMod 2) (L' : Submodule (ZMod 2) (PacketVec V k t)) : Prop :=
  ∃ g, G (p.1, p.2, L') = some g ∧ ∀ v : L', g v = f (v : PacketVec V k t)

/-- The event `G[ℰ',𝒰',L']|_L = f|_L` at an unfolded-Bob-question `x`, read only on a subspace
`L` of `x`'s own subspace.  This is the form Definition 6.49 uses (the restriction to Alice's `L`,
not to all of `L'`). -/
def BobRestrAgrees {k t : ℕ} (G : BobTable3 V k t) (x : BobQ3 V k t)
    (L : Submodule (ZMod 2) (PacketVec V k t))
    (f : PacketVec V k t →ₗ[ZMod 2] ZMod 2) : Prop :=
  ∃ g, G x = some g ∧
    ∀ (v : PacketVec V k t) (hv : v ∈ x.2.2), v ∈ L → g ⟨v, hv⟩ = f v

/-! ## Notation 6.36: `Vrf`, and the probability wrappers

Every probability in this file is written with `dinProb` or `dinCond`. Their event argument is
a variable, so every `Decidable` instance that appears is `Classical.propDecidable` of the same
proposition. -/

/-- The probability `P_μ[E]` of an event `E` under a finite distribution `μ`. -/
def dinProb {Ω : Type*} [Fintype Ω] (μ : FDist Ω) (E : Ω → Prop) : ℝ := μ.prob E

/-- The conditional probability `P_μ[E | C] = P_μ[C ∧ E] / P_μ[C]`, as a total ratio: it is `0`
when `C` is null. A lower bound on it therefore needs `0 < dinProb μ C` as a hypothesis. -/
def dinCond {Ω : Type*} [Fintype Ω] (μ : FDist Ω) (C E : Ω → Prop) : ℝ :=
  dinProb μ (fun z => C z ∧ E z) / dinProb μ C

theorem dinProb_nonneg {Ω : Type*} [Fintype Ω] (μ : FDist Ω) (E : Ω → Prop) :
    0 ≤ dinProb μ E := FDist.prob_nonneg _ _

theorem dinProb_le_one {Ω : Type*} [Fintype Ω] (μ : FDist Ω) (E : Ω → Prop) :
    dinProb μ E ≤ 1 := FDist.prob_le_one _ _

theorem dinCond_nonneg {Ω : Type*} [Fintype Ω] (μ : FDist Ω) (C E : Ω → Prop) :
    0 ≤ dinCond μ C E := by
  unfold dinCond
  exact div_nonneg (dinProb_nonneg _ _) (dinProb_nonneg _ _)

/-! ### The conditional-probability vocabulary of §6.4

Everything in §§6.4-6.7 is a conditional probability under `D_in^+`. The facts needed about
`dinProb`/`dinCond` are: invariance under equivalence of events, decomposition along a finite
statistic, and restriction of that decomposition to a sub-collection of fibres. They are stated
for the wrappers rather than for `FDist.prob`, for the reason given in the previous section.
`dinProb_bind_firstStage` below is the change of measure used in §6.4.3. -/

section DinCond

variable {Ω : Type*} [Fintype Ω]

theorem dinProb_congr (μ : FDist Ω) {E F : Ω → Prop} (h : ∀ z, E z ↔ F z) :
    dinProb μ E = dinProb μ F := by
  classical
  unfold dinProb FDist.prob
  rw [FDist.probNNReal_congr μ h]

theorem dinCond_congr (μ : FDist Ω) {C E F : Ω → Prop} (h : ∀ z, E z ↔ F z) :
    dinCond μ C E = dinCond μ C F := by
  unfold dinCond
  rw [dinProb_congr μ (fun z => and_congr_right fun _ => h z)]

/-- `dinCond` is invariant under equivalence of the conditioning event. It is used where the
same conditioning appears with different bracketings, such as `(p ∧ Q) ∧ L ⊆ W` and
`(p ∧ L ⊆ W) ∧ Q`. -/
theorem dinCond_congr_cond (μ : FDist Ω) {C D E : Ω → Prop} (h : ∀ z, C z ↔ D z) :
    dinCond μ C E = dinCond μ D E := by
  unfold dinCond
  rw [dinProb_congr μ (fun z => and_congr_left' (h z)), dinProb_congr μ h]

/-- `dinCond` depends on the event only on the conditioning: events that are equivalent
wherever `C` holds have the same conditional probability. This lets Definition 6.47's agreement
event be written at `alicePacket3 z.1` in place of `p` under a conditioning that fixes
`alicePacket3 z.1 = p`. -/
theorem dinCond_congr_of_cond (μ : FDist Ω) {C E F : Ω → Prop} (h : ∀ z, C z → (E z ↔ F z)) :
    dinCond μ C E = dinCond μ C F := by
  unfold dinCond
  rw [dinProb_congr μ (fun z => and_congr_right (h z))]

/-- `dinProb` as an explicit sum, with the wrapper's own `Decidable` instance. The computations
below use this rather than `FDist.prob_eq_sum_filter`, so that the instances agree. -/
theorem dinProb_eq_sum (μ : FDist Ω) (E : Ω → Prop) :
    dinProb μ E = ∑ a, if E a then (μ.p a : ℝ) else 0 := by
  classical
  unfold dinProb
  rw [FDist.prob_eq_sum_filter, Finset.sum_filter]

theorem dinProb_mono (μ : FDist Ω) {E F : Ω → Prop} (h : ∀ z, E z → F z) :
    dinProb μ E ≤ dinProb μ F := by
  classical
  rw [dinProb_eq_sum, dinProb_eq_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hE : E a
  · rw [if_pos hE, if_pos (h a hE)]
  · rw [if_neg hE]
    split
    · exact_mod_cast (μ.p a).coe_nonneg
    · exact le_rfl

theorem dinCond_mono (μ : FDist Ω) (C : Ω → Prop) {E F : Ω → Prop} (h : ∀ z, E z → F z) :
    dinCond μ C E ≤ dinCond μ C F := by
  unfold dinCond
  exact div_le_div_of_nonneg_right
    (dinProb_mono μ fun z hz => ⟨hz.1, h z hz.2⟩) (dinProb_nonneg _ _)

theorem dinCond_le_one (μ : FDist Ω) (C E : Ω → Prop) : dinCond μ C E ≤ 1 := by
  classical
  unfold dinCond
  rcases eq_or_lt_of_le (dinProb_nonneg μ C) with h | h
  · rw [← h, div_zero]
    norm_num
  · rw [div_le_one h]
    exact dinProb_mono μ fun z hz => hz.1

/-- **The chain rule.**  `P[D ∧ E | C] = P[D | C] · P[E | C ∧ D]`.

This identity needs no non-nullity hypothesis: on a null `C ∧ D` both sides are `0` (the left
because its numerator is at most `P[C ∧ D]`). It is used in §6.4.3, where Definition 6.49
conditions on the window event `L ⊆ W` in addition to the packet, so its threshold is a
conditional probability with the window mass divided out. -/
theorem dinCond_chain (μ : FDist Ω) (C D E : Ω → Prop) :
    dinCond μ C (fun z => D z ∧ E z)
      = dinCond μ C D * dinCond μ (fun z => C z ∧ D z) E := by
  classical
  unfold dinCond
  rcases eq_or_lt_of_le (dinProb_nonneg μ fun z => C z ∧ D z) with h | h
  · have hnum : dinProb μ (fun z => C z ∧ D z ∧ E z) = 0 :=
      le_antisymm (le_trans (dinProb_mono μ fun z hz => ⟨hz.1, hz.2.1⟩) h.ge)
        (dinProb_nonneg _ _)
    have hnum' : dinProb μ (fun z => (fun z => C z ∧ D z) z ∧ E z) = 0 :=
      le_antisymm (le_trans (dinProb_mono μ fun z hz => hz.1) h.ge) (dinProb_nonneg _ _)
    rw [hnum, hnum', ← h]
    simp
  · rw [div_mul_div_comm, mul_comm (dinProb μ fun z => C z ∧ D z)]
    rw [mul_div_mul_right _ _ (ne_of_gt h)]
    exact congrArg (· / dinProb μ C) (dinProb_congr μ fun z => by tauto)

/-- **Law of total probability along a finite statistic.** -/
theorem dinProb_fiberwise {β : Type*} [Fintype β] (μ : FDist Ω) (C : Ω → Prop) (f : Ω → β) :
    ∑ b, dinProb μ (fun z => C z ∧ f z = b) = dinProb μ C := by
  classical
  simp only [dinProb_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hC : C a <;> simp [hC]

/-- The fibre decomposition restricted to the fibres over a sub-collection. -/
theorem dinProb_fiberwise_filter {β : Type*} [Fintype β] (μ : FDist Ω) (C : Ω → Prop)
    (f : Ω → β) (P : β → Prop) :
    ∑ b ∈ Finset.univ.filter P, dinProb μ (fun z => C z ∧ f z = b)
      = dinProb μ (fun z => C z ∧ P (f z)) := by
  classical
  have hfull := dinProb_fiberwise μ (fun z => C z ∧ P (f z)) f
  rw [← hfull, ← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have hin : ∀ b ∈ Finset.univ.filter P,
      dinProb μ (fun z => C z ∧ f z = b)
        = dinProb μ (fun z => (C z ∧ P (f z)) ∧ f z = b) := by
    intro b hb
    have hPb : P b := (Finset.mem_filter.1 hb).2
    refine dinProb_congr μ fun z => ?_
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hPb⟩, h2⟩
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  have hout : ∀ b ∈ Finset.univ.filter (fun b => ¬ P b),
      dinProb μ (fun z => (C z ∧ P (f z)) ∧ f z = b) = 0 := by
    intro b hb
    have hPb : ¬ P b := (Finset.mem_filter.1 hb).2
    rw [dinProb_congr μ (F := fun _ => False) fun z => ?_]
    · rw [dinProb_eq_sum]
      simp
    · exact ⟨fun h => hPb (h.2 ▸ h.1.2), fun h => h.elim⟩
  rw [Finset.sum_congr rfl hout, Finset.sum_const_zero, add_zero,
    Finset.sum_congr rfl hin]

/-- A null event contains no atom of positive mass. -/
theorem p_eq_zero_of_dinProb_eq_zero (μ : FDist Ω) {E : Ω → Prop} (h : dinProb μ E = 0) {z : Ω}
    (hz : E z) : (μ.p z : ℝ) = 0 := by
  classical
  rw [dinProb_eq_sum] at h
  have hnn : ∀ a ∈ Finset.univ, 0 ≤ if E a then (μ.p a : ℝ) else 0 := by
    intro a _
    split
    · exact_mod_cast (μ.p a).coe_nonneg
    · exact le_rfl
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h z (Finset.mem_univ z)
  simpa [hz] using this

/-- **Definition 6.49's positivity clause holds on the support.**  Adding to an event the
condition "the fibre of `z` under the statistic `g` has positive mass" does not change its
`dinProb`: the samples it removes are atoms of mass `0`.

This discharges the first conjunct of `PreAnswerableBob`, `0 < P[ℰ,𝒰 ∧ Q ∧ ℰ',𝒰']`. It is stated
for a general statistic because the same step occurs at each fibre decomposition of §6.4.3. -/
theorem dinProb_and_fiber_pos {β : Type*} [Fintype β] (μ : FDist Ω) (D : Ω → Prop) (g : Ω → β)
    (E : Ω → Prop) (hED : ∀ z, E z → D z) :
    dinProb μ (fun z => E z ∧ 0 < dinProb μ (fun z' => D z' ∧ g z' = g z)) = dinProb μ E := by
  classical
  rw [dinProb_eq_sum, dinProb_eq_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hE : E z
  · by_cases hpos : 0 < dinProb μ fun z' => D z' ∧ g z' = g z
    · rw [if_pos ⟨hE, hpos⟩, if_pos hE]
    · have hzero : dinProb μ (fun z' => D z' ∧ g z' = g z) = 0 :=
        le_antisymm (not_lt.1 hpos) (dinProb_nonneg _ _)
      have : (μ.p z : ℝ) = 0 :=
        p_eq_zero_of_dinProb_eq_zero μ hzero ⟨hED z hE, rfl⟩
      rw [if_neg fun h => hpos h.2, if_pos hE, this]
  · rw [if_neg fun h => hE h.1, if_neg hE]

/-- `dinProb_and_fiber_pos` under a conditioning: the positivity conjunct of Definition 6.49 is
free as soon as the conditioning already implies the fibre's own event. -/
theorem dinCond_and_fiber_pos {β : Type*} [Fintype β] (μ : FDist Ω) (C D : Ω → Prop) (g : Ω → β)
    (E : Ω → Prop) (hCD : ∀ z, C z → D z) :
    dinCond μ C (fun z => E z ∧ 0 < dinProb μ (fun z' => D z' ∧ g z' = g z))
      = dinCond μ C E := by
  unfold dinCond
  congr 1
  rw [← dinProb_and_fiber_pos μ D g (fun z => C z ∧ E z) fun z hz => hCD z hz.1]
  exact dinProb_congr μ fun z => by tauto

/-- The conditional law of a finite statistic is a probability density. -/
theorem sum_dinCond_fiberwise {β : Type*} [Fintype β] (μ : FDist Ω) (C : Ω → Prop) (f : Ω → β)
    (hC : 0 < dinProb μ C) : ∑ b, dinCond μ C (fun z => f z = b) = 1 := by
  unfold dinCond
  rw [← Finset.sum_div, dinProb_fiberwise]
  exact div_self (ne_of_gt hC)

/-- Summing the conditional law of a statistic over a sub-collection of its values gives the
conditional probability of landing there. -/
theorem sum_dinCond_fiberwise_filter {β : Type*} [Fintype β] (μ : FDist Ω) (C : Ω → Prop)
    (f : Ω → β) (P : β → Prop) :
    ∑ b ∈ Finset.univ.filter P, dinCond μ C (fun z => f z = b)
      = dinCond μ C (fun z => P (f z)) := by
  unfold dinCond
  rw [← Finset.sum_div, dinProb_fiberwise_filter]

/-! ### Conditioning a `bind` on a first-stage event

`D_in^+` is a three-fold `FDist.bind`, and every conditioning in §§6.4-6.7 is on an event
determined by an early stage: the Alice-packet `(ℰ,𝒰)` is fixed before the advice is drawn.
`FDist.prob_bind` gives the unconditioned decomposition; the lemmas below keep a first-stage
event, so that at a fixed `(ℰ,𝒰)` the advice law can be identified with the critical mixture of
`Hardness.FourToOne.Prelim.MixtureBounds`. -/

/-- `dinProb` through a `bind`. -/
theorem dinProb_bind {α : Type*} [Fintype α] (μ : FDist α) (κ : α → FDist Ω) (E : Ω → Prop) :
    dinProb (μ.bind κ) E = ∑ a, (μ.p a : ℝ) * dinProb (κ a) E := by
  classical
  unfold dinProb
  exact FDist.prob_bind μ κ E

/-- Events that agree on the support are equiprobable. The hypothesis is weaker than that of
`dinProb_congr`: the events need only agree at atoms of positive mass. -/
theorem dinProb_congr_support (μ : FDist Ω) {E F : Ω → Prop}
    (h : ∀ z, μ.p z ≠ 0 → (E z ↔ F z)) : dinProb μ E = dinProb μ F := by
  classical
  rw [dinProb_eq_sum, dinProb_eq_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : μ.p z = 0
  · simp [hz]
  · by_cases hE : E z
    · rw [if_pos hE, if_pos ((h z hz).1 hE)]
    · rw [if_neg hE, if_neg fun hF => hE ((h z hz).2 hF)]

/-- **The first-stage conditioning rule.**  If a statistic `g` of the final sample is determined by
the first stage (`g = h a` throughout the support of the kernel `κ a`), then conditioning the
bind on `g = y` restricts the outer sum to the fibre `h⁻¹(y)`:

  `P_{μ.bind κ}[g = y ∧ E] = ∑_{a : h a = y} μ(a) · P_{κ a}[E]`.

This complements `FDist.prob_bind`. It is used for `dInPlus`'s conditioning on the Alice-packet:
`(ℰ,𝒰)` is a function of the first two stages, so the advice law at a fixed packet is a kernel to
which `sum_densMass_mul_halfL1_criticalMixture_le` applies. -/
theorem dinProb_bind_firstStage {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq γ]
    (μ : FDist α) (κ : α → FDist Ω) (g : Ω → γ) (h : α → γ)
    (hdet : ∀ a z, (κ a).p z ≠ 0 → g z = h a) (y : γ) (E : Ω → Prop) :
    dinProb (μ.bind κ) (fun z => g z = y ∧ E z)
      = ∑ a ∈ Finset.univ.filter (fun a => h a = y), (μ.p a : ℝ) * dinProb (κ a) E := by
  classical
  rw [dinProb_bind, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => h a = y)]
  have hin : ∀ a ∈ Finset.univ.filter (fun a => h a = y),
      (μ.p a : ℝ) * dinProb (κ a) (fun z => g z = y ∧ E z)
        = (μ.p a : ℝ) * dinProb (κ a) E := by
    intro a ha
    have hy : h a = y := (Finset.mem_filter.1 ha).2
    congr 1
    refine dinProb_congr_support (κ a) fun z hz => ?_
    exact ⟨fun hh => hh.2, fun hh => ⟨by rw [hdet a z hz, hy], hh⟩⟩
  have hout : ∀ a ∈ Finset.univ.filter (fun a => ¬ h a = y),
      (μ.p a : ℝ) * dinProb (κ a) (fun z => g z = y ∧ E z) = 0 := by
    intro a ha
    have hy : ¬ h a = y := (Finset.mem_filter.1 ha).2
    have hzero : dinProb (κ a) (fun z => g z = y ∧ E z) = 0 := by
      rw [dinProb_eq_sum]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : (κ a).p z = 0
      · simp [hz]
      · rw [if_neg]
        rintro ⟨hgz, -⟩
        exact hy (by rw [← hdet a z hz, hgz])
    rw [hzero, mul_zero]
  rw [Finset.sum_congr rfl hin, Finset.sum_congr rfl hout, Finset.sum_const_zero, add_zero]

/-- `dinProb` through a pushforward. -/
theorem dinProb_map {α ω : Type*} [Fintype α] [Fintype ω] [DecidableEq ω] (μ : FDist α)
    (f : α → ω) (E : ω → Prop) : dinProb (μ.map f) E = dinProb μ (fun a => E (f a)) := by
  classical
  unfold dinProb
  exact FDist.prob_map_preimage μ f E

/-- **The two-stage first-stage conditioning rule.**  `dinProb_bind_firstStage` for a law of the
shape `μ.bind fun a => (ν a).bind fun b => κ a b`, which is `dInPlus`'s shape with `a = ℰ` and
`b = (c, 𝒰, ℰ', 𝒰')`. The Alice-packet `(ℰ,𝒰)` depends on both of the first two stages, so the
single-stage rule does not apply directly. -/
theorem dinProb_bind₂_firstStage {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq γ] (μ : FDist α) (ν : α → FDist β) (κ : α → β → FDist Ω)
    (g : Ω → γ) (h : α → β → γ)
    (hdet : ∀ a b z, (κ a b).p z ≠ 0 → g z = h a b) (y : γ) (E : Ω → Prop) :
    dinProb (μ.bind fun a => (ν a).bind fun b => κ a b) (fun z => g z = y ∧ E z)
      = ∑ a, (μ.p a : ℝ) * ∑ b ∈ Finset.univ.filter (fun b => h a b = y),
          ((ν a).p b : ℝ) * dinProb (κ a b) E := by
  classical
  rw [dinProb_bind]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dinProb_bind_firstStage (ν a) (κ a) g (h a) (fun b z hz => hdet a b z hz) y E]

end DinCond

/-! ### Truncating the advice law

`D_in^+` draws an advice of length `2ℓ₁`, while Lemma 6.25 is stated for one of length `ℓ₁+1`.
Passing between them needs a statement about pushforward of laws, beyond the pointwise
preservation given by `isSatAdvice_subAdvice` and `code_prefix`. Only the raw advice family needs
it: `IsAdvice` is coordinatewise, `uniformAdvice_critOne_eq_piAdvice` exhibits the law as a
product of i.i.d. uniforms, and `subAdvice` is the coordinate truncation. The saturated family is
handled by the raw-versus-saturated comparison of Proposition 6.23 instead; its fibres need not be
equinumerous, so a saturated pushforward need not be uniform. -/

/-- **Truncating an i.i.d. tuple to a prefix gives the i.i.d. tuple.** -/
theorem iid_map_castAdd {α : Type*} [Fintype α] [DecidableEq α] (μ : FDist α) (m d : ℕ) :
    (FDist.iid μ (m + d)).map (fun T b => T (Fin.castAdd d b)) = FDist.iid μ m := by
  classical
  rw [FDist.iid_add μ m d, FDist.map_map]
  refine Eq.trans ?_ (FDist.prod_map_fst (FDist.iid μ m) (FDist.iid μ d))
  congr 1
  funext z b
  simp

/-- `iid_map_castAdd` in the `Fin.castLE` form that `subAdvice` produces. -/
theorem iid_map_castLE {α : Type*} [Fintype α] [DecidableEq α] (μ : FDist α) (m d : ℕ)
    (h : m ≤ m + d) :
    (FDist.iid μ (m + d)).map (fun T b => T (Fin.castLE h b)) = FDist.iid μ m := by
  have hfun : (fun (T : Fin (m + d) → α) (b : Fin m) => T (Fin.castLE h b))
      = fun (T : Fin (m + d) → α) (b : Fin m) => T (Fin.castAdd d b) := rfl
  rw [hfun]
  exact iid_map_castAdd μ m d

/-- **The raw advice law truncates.**  Pushing the uniform law on `𝒜_c(ℰ',ℓ,·)` forward
along `subAdvice` gives the uniform law on `𝒜_c(ℰ',ℓ',·)`.

`uniformAdvice_critOne_eq_piAdvice` exhibits the left-hand side as
`((pi fun j => iid (uniformCoord (adviceTensorSupp c Es j)) ℓ).prod
  (pi fun j => iid (uniformCoord (adviceVecSupp c Es j)) q)).map (fun z => ⟨z.1, z.2⟩)`,
and `subAdvice` is coordinatewise, so `FDist.pi_map_pi` reduces the claim to one `iid` truncation
per index, which is `iid_map_castAdd`. The statement is for the raw advice law only; see the
section docstring. -/
theorem map_subAdvice_uniformAdvice {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℕ} (c : Fin t) (Es : Fin t → Finset ι)
    {ℓ ℓ' q q' : ℕ} (hℓ : ℓ' ≤ ℓ) (hq : q' ≤ q) :
    (uniformAdvice (ι := ι) (t := t) (ℓ := ℓ) (q := q) (critOne c) Es).map (subAdvice hℓ hq)
      = uniformAdvice (ι := ι) (t := t) (ℓ := ℓ') (q := q') (critOne c) Es := by
  classical
  -- Replace `ℓ` by `ℓ' + d` and `q` by `q' + e` before any rewriting, so that `Fin.castLE`
  -- is definitionally `Fin.castAdd` and no cast along an `ℕ` equation ever appears.
  obtain ⟨d, rfl⟩ : ∃ d, ℓ = ℓ' + d := ⟨ℓ - ℓ', by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, q = q' + e := ⟨q - q', by omega⟩
  rw [uniformAdvice_critOne_eq_piAdvice, uniformAdvice_critOne_eq_piAdvice, piAdvice, piAdvice,
    FDist.map_map]
  have htensor :
      (FDist.pi fun j : Fin t =>
          FDist.iid (uniformCoord (adviceTensorSupp c Es j)) (ℓ' + d)).map
          (fun T j b => T j (Fin.castAdd d b))
        = FDist.pi fun j : Fin t => FDist.iid (uniformCoord (adviceTensorSupp c Es j)) ℓ' := by
    rw [FDist.pi_map_pi
      (fun j : Fin t => FDist.iid (uniformCoord (adviceTensorSupp c Es j)) (ℓ' + d))
      (fun _ (T : Fin (ℓ' + d) → F2Vec (ι × ι)) b => T (Fin.castAdd d b))]
    exact congrArg FDist.pi (funext fun _ => iid_map_castAdd _ _ _)
  have hvec :
      (FDist.pi fun j : Fin t =>
          FDist.iid (uniformCoord (adviceVecSupp c Es j)) (q' + e)).map
          (fun U j m => U j (Fin.castAdd e m))
        = FDist.pi fun j : Fin t => FDist.iid (uniformCoord (adviceVecSupp c Es j)) q' := by
    rw [FDist.pi_map_pi
      (fun j : Fin t => FDist.iid (uniformCoord (adviceVecSupp c Es j)) (q' + e))
      (fun _ (U : Fin (q' + e) → F2Vec ι) m => U (Fin.castAdd e m))]
    exact congrArg FDist.pi (funext fun _ => iid_map_castAdd _ _ _)
  have hpair :
      ((FDist.pi fun j : Fin t =>
            FDist.iid (uniformCoord (adviceTensorSupp c Es j)) (ℓ' + d)).prod
          (FDist.pi fun j : Fin t =>
            FDist.iid (uniformCoord (adviceVecSupp c Es j)) (q' + e))).map
          (fun z => ((fun j b => z.1 j (Fin.castAdd d b) : Fin t → Fin ℓ' → F2Vec (ι × ι)),
            (fun j m => z.2 j (Fin.castAdd e m) : Fin t → Fin q' → F2Vec ι)))
        = (FDist.pi fun j : Fin t => FDist.iid (uniformCoord (adviceTensorSupp c Es j)) ℓ').prod
            (FDist.pi fun j : Fin t => FDist.iid (uniformCoord (adviceVecSupp c Es j)) q') := by
    refine Eq.trans (FDist.prod_map_pair _ _
      (fun (T : Fin t → Fin (ℓ' + d) → F2Vec (ι × ι)) j b => T j (Fin.castAdd d b))
      (fun (U : Fin t → Fin (q' + e) → F2Vec ι) j m => U j (Fin.castAdd e m))) ?_
    exact congrArg₂ FDist.prod htensor hvec
  -- `Fin.castLE hℓ` and `Fin.castAdd d` are the same function (`Fin.castAdd` *is* `Fin.castLE`
  -- at `Nat.le_add_right`, and proofs are irrelevant), so the two pushforward maps are equal.
  rw [← hpair, FDist.map_map]
  rfl

/-- **Truncation at the parameters of §6.4.3.**  `D_in^+` draws at top level `2ℓ₁`, and its
truncation to level `ℓ₁+1` is the uniform advice law with multiplier
`2^{2ℓ₁-(ℓ₁+1)}·s = 2^{ℓ₁-1}·s`, the multiplier given by `advLength_sub_le` and used in
`AnswerableBobUsing`. Lemma 6.25 is therefore applied with `s₆₂₅ = 2^{ℓ₁-1}·s`; with `s₆₂₅ = s`
its three levels `q₀`, `ℓ₁`, `ℓ₁+1` would denote subspaces different from those of
`sigmaSub`. -/
theorem map_subAdvice_uniformAdvice_dInPlus {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℕ} (c : Fin t) (Es : Fin t → Finset ι)
    {ℓ₁ s : ℕ} (hℓ₁ : ℓ₁ + 1 ≤ 2 * ℓ₁) :
    (uniformAdvice (ι := ι) (t := t) (ℓ := 2 * ℓ₁) (q := advLength (2 * ℓ₁) s)
        (critOne c) Es).map (subAdvice hℓ₁ (advLength_sub_le (ℓ := 2 * ℓ₁) (s := s) hℓ₁))
      = uniformAdvice (ι := ι) (t := t) (ℓ := ℓ₁ + 1)
          (q := advLength (ℓ₁ + 1) (2 ^ (2 * ℓ₁ - (ℓ₁ + 1)) * s)) (critOne c) Es :=
  map_subAdvice_uniformAdvice c Es _ _

/-- Truncating to the same level with the same tensor bound but with propositionally equal vector
bounds and propositionally equal multipliers gives the same span. The multipliers and vector
lengths of `subAdvice` occur in a type index, so §6.4's `2^{2ℓ₁-p}·s` and Lemma 6.25's
`2^{ℓ+1-p}·s₆₂₅` cannot be rewritten into one another directly; this lemma transports between
them. -/
theorem sigmaAdv_subAdvice_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t ℓ q q₀ q₁ q₁' m m' : ℕ} (J : Finset (Fin t))
    (hℓ : q₀ ≤ ℓ) (hq : q₁ ≤ q) (hq' : q₁' ≤ q) (hqq : q₁ = q₁') (hm : m = m')
    (A : MixedAdvice ι t ℓ q) :
    sigmaAdv J m (subAdvice hℓ hq A) = sigmaAdv J m' (subAdvice hℓ hq' A) := by
  subst hqq
  subst hm
  rfl

/-- **The multiplier dictionary.**  §6.4 normalises a zoom-in as `sigmaSub`, with top level `2ℓ₁`
and multiplier `2^{2ℓ₁-p}·s`; Lemma 6.25 (`exists_extension_of_agreement`) normalises the same
object with top level `ℓ+1` and multiplier `s₆₂₅`. The two agree at every level `p ≤ ℓ₁+1` when
`ℓ := ℓ₁` and `s₆₂₅ := 2^{2ℓ₁-(ℓ₁+1)}·s = 2^{ℓ₁-1}·s`, the multiplier of
`map_subAdvice_uniformAdvice_dInPlus` and `AnswerableBobUsing`.

With `s₆₂₅ := s` instead, Lemma 6.25's levels `q₀`, `ℓ₁`, `ℓ₁+1` denote subspaces different from
those of `sigmaSub`, although every type matches. The identity behind this lemma is
`(ℓ₁+1-p) + (2ℓ₁-(ℓ₁+1)) = 2ℓ₁-p`, which needs `p ≤ ℓ₁+1` and `1 ≤ ℓ₁` (truncated
subtraction). -/
theorem sigmaAdv_subAdvice_subAdvice_eq_sigmaSub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℕ} (c : Fin t) {ℓ₁ s p : ℕ} (hp : p ≤ ℓ₁ + 1) (h1ℓ : ℓ₁ + 1 ≤ 2 * ℓ₁)
    (A : MixedAdvice ι t (2 * ℓ₁) (advLength (2 * ℓ₁) s)) :
    sigmaAdv (critOne c) (2 ^ (ℓ₁ + 1 - p) * (2 ^ (2 * ℓ₁ - (ℓ₁ + 1)) * s))
        (subAdvice hp (advLength_sub_le hp)
          (subAdvice h1ℓ (advLength_sub_le (ℓ := 2 * ℓ₁) (s := s) h1ℓ) A))
      = sigmaSub c ℓ₁ s p (hp.trans h1ℓ) A := by
  have hmul : 2 ^ (ℓ₁ + 1 - p) * (2 ^ (2 * ℓ₁ - (ℓ₁ + 1)) * s) = 2 ^ (2 * ℓ₁ - p) * s := by
    rw [← mul_assoc, ← pow_add]
    congr 2
    omega
  rw [subAdvice_subAdvice, sigmaSub]
  exact sigmaAdv_subAdvice_congr (critOne c) (hp.trans h1ℓ) _
    (advLength_sub_le (hp.trans h1ℓ)) (by rw [hmul]) hmul A

/-! ### `D_in^+`'s advice law at a fixed Alice-packet

`dInPlus` samples `ℰ`, then `(c,𝒰,ℰ',𝒰')`, then the advice `𝒜`. The Alice-packet `(ℰ,𝒰)` is a
function of the first two stages, so `dinProb_bind₂_firstStage` applies. Conditioning on the
packet restricts the outer two sums to a fibre and leaves the advice law unchanged. Since
`Q = σ(𝒜_{[q₀]})` is not determined by the first stages, conditioning on it stays inside that last
factor, as a probability over `adviceFinset`: the left-hand side of Proposition 6.23
(`tv_condProb_sigmaAdv_le`).

This change of measure is used by Lemma 6.51, Proposition 6.53(i) and §6.5. -/

/-- The `D_in^+`-probability of an event jointly with the Alice-packet being `p`: a sum over the
first two stages with packet `p`, of their weights times the probability of the event under the
advice law `uniformAdvice` at that stage. -/
theorem dinProb_dInPlus_alicePacket (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s q₀ : ℕ)
    (hq₀ : q₀ ≤ 2 * ℓ₁) (hℓ₁ : 1 ≤ ℓ₁) (β : NNReal) (hβ : β ≤ 1) [NeZero t]
    [Nonempty (EdgeChoice H k)] (p : AlicePacket3 H k t) (E : DinSample H k t → Prop) :
    dinProb (dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ)
        (fun z => alicePacket3 z.1 = p ∧ E z)
      = ∑ Es, ((FDist.pi fun _ : Fin t => FDist.uniform (EdgeChoice H k)).p Es : ℝ) *
          ∑ w ∈ Finset.univ.filter
              (fun w => ((Es, w.2.1) : AlicePacket3 H k t) = p),
            ((innerJoint (fun j => tripledOf (Es j)) β hβ ℓ₂).p w : ℝ) *
              dinProb (uniformAdvice (ℓ := 2 * ℓ₁) (q := advLength (2 * ℓ₁) s)
                  (critOne w.1) w.2.2.1)
                (fun A => E ⟨(Es, w.2.1, sigmaSub w.1 ℓ₁ s ℓ₁ (by omega) A),
                  (sigmaSub w.1 ℓ₁ s q₀ hq₀ A,
                    (w.2.2.1, w.2.2.2, sigmaSub w.1 ℓ₁ s (ℓ₁ + 1) (by omega) A)), w.1⟩) := by
  classical
  rw [dInPlus,
    dinProb_bind₂_firstStage _ _ _ (fun z => alicePacket3 z.1)
      (fun Es w => ((Es, w.2.1) : AlicePacket3 H k t))
      (fun Es w z hz => by
        obtain ⟨A, -, hA⟩ := exists_of_map_p_ne_zero hz
        rw [← hA]) p E]
  exact Finset.sum_congr rfl fun Es _ => congrArg _
    (Finset.sum_congr rfl fun w _ => congrArg _ (dinProb_map _ _ E))

/-- At a fixed Alice-packet `p`, Bob-packet `pb` and critical index `c`, the `D_in^+`-probability of
an event factors as the probability of `(p, c, pb)` times the probability of the event under the
advice law `uniformAdvice` at `(c, pb)`. The prefix `Q` and any window conditions are part of
the event. -/
theorem dinProb_dInPlus_packets_index (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s q₀ : ℕ)
    (hq₀ : q₀ ≤ 2 * ℓ₁) (hℓ₁ : 1 ≤ ℓ₁) (β : NNReal) (hβ : β ≤ 1) [NeZero t]
    [Nonempty (EdgeChoice H k)] (p : AlicePacket3 H k t) (pb : BobPacket3 V k t)
    (c : Fin t) (E : DinSample H k t → Prop) :
    dinProb (dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ)
        (fun z => alicePacket3 z.1 = p ∧ (z.critical, bobPacket3 z.2.2) = (c, pb) ∧ E z)
      = dinProb (dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ)
          (fun z => alicePacket3 z.1 = p ∧ (z.critical, bobPacket3 z.2.2) = (c, pb)) *
        dinProb (uniformAdvice (ℓ := 2 * ℓ₁) (q := advLength (2 * ℓ₁) s) (critOne c) pb.1)
          (fun A => E ⟨(p.1, p.2, sigmaSub c ℓ₁ s ℓ₁ (by omega) A),
            (sigmaSub c ℓ₁ s q₀ hq₀ A,
              (pb.1, pb.2, sigmaSub c ℓ₁ s (ℓ₁ + 1) (by omega) A)), c⟩) := by
  classical
  rw [dinProb_dInPlus_alicePacket, dinProb_dInPlus_alicePacket, Finset.sum_mul]
  refine Finset.sum_congr rfl fun Es _ => ?_
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [mul_assoc]
  congr 1
  have hp := (Finset.mem_filter.mp hw).2
  obtain ⟨hEs, hUs⟩ := Prod.mk.inj hp
  by_cases hpacket : (w.1, (w.2.2.1, w.2.2.2)) = (c, pb)
  · obtain ⟨hc, hpb⟩ := Prod.mk.inj hpacket
    obtain ⟨hEs', hUs'⟩ := Prod.mk.inj hpb
    simp only [hEs, hUs, hc, hEs', hUs', bobPacket3, true_and]
    have ht : dinProb (uniformAdvice (ℓ := 2 * ℓ₁) (q := advLength (2 * ℓ₁) s)
        (critOne c) pb.1) (fun _ => True) = 1 := by
      rw [dinProb_eq_sum]
      simp only [ite_true]
      exact_mod_cast (uniformAdvice (ℓ := 2 * ℓ₁) (q := advLength (2 * ℓ₁) s)
        (critOne c) pb.1).mass_one
    rw [ht, one_mul]
  · simp only [bobPacket3, hpacket, false_and]
    simp only [dinProb_eq_sum, ite_false, Finset.sum_const_zero, zero_mul]

/-- Conditioning `D_in^+` on a fixed Alice-packet, Bob-packet and critical index of positive mass
(and a further event `C`) gives the conditional probability under the raw advice law
`uniformAdvice` at `(c, pb)`. -/
theorem dinCond_dInPlus_packets_index (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s q₀ : ℕ)
    (hq₀ : q₀ ≤ 2 * ℓ₁) (hℓ₁ : 1 ≤ ℓ₁) (β : NNReal) (hβ : β ≤ 1) [NeZero t]
    [Nonempty (EdgeChoice H k)] (p : AlicePacket3 H k t) (pb : BobPacket3 V k t)
    (c : Fin t) (C E : DinSample H k t → Prop)
    (hp : 0 < dinProb (dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ)
      (fun z => alicePacket3 z.1 = p ∧ (z.critical, bobPacket3 z.2.2) = (c, pb))) :
    dinCond (dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ)
        (fun z => alicePacket3 z.1 = p ∧ (z.critical, bobPacket3 z.2.2) = (c, pb) ∧ C z) E
      = dinCond (uniformAdvice (ℓ := 2 * ℓ₁) (q := advLength (2 * ℓ₁) s) (critOne c) pb.1)
          (fun A => C ⟨(p.1, p.2, sigmaSub c ℓ₁ s ℓ₁ (by omega) A),
            (sigmaSub c ℓ₁ s q₀ hq₀ A,
              (pb.1, pb.2, sigmaSub c ℓ₁ s (ℓ₁ + 1) (by omega) A)), c⟩)
          (fun A => E ⟨(p.1, p.2, sigmaSub c ℓ₁ s ℓ₁ (by omega) A),
            (sigmaSub c ℓ₁ s q₀ hq₀ A,
              (pb.1, pb.2, sigmaSub c ℓ₁ s (ℓ₁ + 1) (by omega) A)), c⟩) := by
  classical
  unfold dinCond
  rw [dinProb_congr _ (fun z => show
    ((alicePacket3 z.1 = p ∧ (z.critical, bobPacket3 z.2.2) = (c, pb) ∧ C z) ∧ E z) ↔
      (alicePacket3 z.1 = p ∧ (z.critical, bobPacket3 z.2.2) = (c, pb) ∧ (C z ∧ E z))
    from by tauto)]
  rw [dinProb_dInPlus_packets_index, dinProb_dInPlus_packets_index]
  exact mul_div_mul_left _ _ (ne_of_gt hp)

/-! ### Auxiliary facts about the wrappers

These are the facts about `dinProb`/`dinCond` used by the proofs below, in the namespace
`ProbAux`: the explicit sum, monotonicity and congruence, the split of an event along a second
event, additivity on disjoint events, the fibre decomposition along a finite statistic, and the
two directions of "conditional bound ⟺ numerator bound". Some overlap with the `DinCond` section
above (`ProbAux.prob_mono` is `dinProb_mono`). -/

namespace ProbAux

variable {Ω : Type*} [Fintype Ω]

/-- `dinProb` as an explicit sum, carrying the wrapper's own `Decidable` instance. -/
theorem prob_eq_sum (μ : FDist Ω) (E : Ω → Prop) :
    dinProb μ E = ∑ a, if E a then (μ.p a : ℝ) else 0 := by
  classical
  unfold dinProb
  rw [FDist.prob_eq_sum_filter, Finset.sum_filter]

theorem prob_congr (μ : FDist Ω) {E F : Ω → Prop} (h : ∀ z, E z ↔ F z) :
    dinProb μ E = dinProb μ F := by
  classical
  simp only [prob_eq_sum]
  exact Finset.sum_congr rfl fun a _ => if_congr (h a) rfl rfl

theorem prob_mono (μ : FDist Ω) {E F : Ω → Prop} (h : ∀ z, E z → F z) :
    dinProb μ E ≤ dinProb μ F := by
  classical
  simp only [prob_eq_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hE : E a
  · simp [hE, h a hE]
  · by_cases hF : F a <;> simp [hE, hF]

/-- Splitting an event `C` along a second event `E`. -/
theorem prob_split_and (μ : FDist Ω) (C E : Ω → Prop) :
    dinProb μ C = dinProb μ (fun z => C z ∧ E z) + dinProb μ (fun z => C z ∧ ¬ E z) := by
  classical
  simp only [prob_eq_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hC : C a <;> by_cases hE : E a <;> simp [hC, hE]

/-- Additivity on a disjoint pair of events. -/
theorem prob_or_add (μ : FDist Ω) (E F : Ω → Prop) (hdisj : ∀ z, E z → ¬ F z) :
    dinProb μ (fun z => E z ∨ F z) = dinProb μ E + dinProb μ F := by
  classical
  simp only [prob_eq_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hE : E a
  · simp [hE, hdisj a hE]
  · by_cases hF : F a <;> simp [hE, hF]

/-- **Law of total probability along a finite statistic.** -/
theorem prob_fiberwise {β : Type*} [Fintype β] (μ : FDist Ω) (C : Ω → Prop) (f : Ω → β) :
    ∑ b, dinProb μ (fun z => f z = b ∧ C z) = dinProb μ C := by
  classical
  simp only [prob_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hC : C a <;> simp [hC]

/-- The defining identity of `dinCond`, in the form that never divides.  It holds on a null
conditioning too: both sides are then `0`. -/
theorem cond_mul_eq (μ : FDist Ω) (C E : Ω → Prop) :
    dinCond μ C E * dinProb μ C = dinProb μ (fun z => C z ∧ E z) := by
  unfold dinCond
  rcases eq_or_lt_of_le (dinProb_nonneg μ C) with h | h
  · rw [← h, div_zero, zero_mul]
    have hle := prob_mono μ (E := fun z => C z ∧ E z) (F := C) fun _ hz => hz.1
    have hge := dinProb_nonneg μ fun z => C z ∧ E z
    linarith
  · field_simp

/-- A lower bound on a conditional probability, cleared of its denominator. -/
theorem mul_prob_le_of_le_cond (μ : FDist Ω) {C E : Ω → Prop} {c : ℝ}
    (h : c ≤ dinCond μ C E) : c * dinProb μ C ≤ dinProb μ (fun z => C z ∧ E z) := by
  rw [← cond_mul_eq μ C E]
  exact mul_le_mul_of_nonneg_right h (dinProb_nonneg _ _)

/-- The converse direction, which needs the conditioning to be non-null (see the module
docstring: on a null conditioning `dinCond` is `0` and no positive lower bound holds). -/
theorem le_cond_of_mul_prob_le (μ : FDist Ω) {C E : Ω → Prop} {c : ℝ}
    (hC : 0 < dinProb μ C) (h : c * dinProb μ C ≤ dinProb μ (fun z => C z ∧ E z)) :
    c ≤ dinCond μ C E := by
  unfold dinCond
  rw [le_div_iff₀ hC]
  exact h

end ProbAux

/-! ### Table 1 arithmetic used by §6.4

Numeric consequences of Condition 3.9 (Table 1), in the namespace `Params67`. For example,
`t_rpow_le_half_four_rpow` says that Corollary 6.44's error term `t^{-1/8}` is at most half of
Lemma 6.48's `4^{-ℓ₁²}`, which lets the two bounds be multiplied in Lemma 6.54. -/

namespace Params67

variable {C : ℝ} (P : Condition39 C)

/-- `ℓ₂ ≥ 40 ℓ₁²`: Table 1 has `ℓ₂ ≥ C q₂²` and `q₂ ≥ C ℓ₁² ≥ ℓ₁`, with `C ≥ 40`. -/
theorem forty_ell₁_sq_le_ell₂ : 40 * (P.ell₁ : ℝ) ^ 2 ≤ (P.ell₂ : ℝ) := by
  have h1 : (P.ell₁ : ℝ) ≤ (P.q₂ : ℝ) := P.ell₁_le_q₂
  have h0 : (0 : ℝ) ≤ (P.ell₁ : ℝ) := Nat.cast_nonneg _
  have hsq : (P.ell₁ : ℝ) ^ 2 ≤ (P.q₂ : ℝ) ^ 2 := by nlinarith
  have hq : (0 : ℝ) ≤ (P.q₂ : ℝ) ^ 2 := by positivity
  have h2 := P.ell₂_ge
  nlinarith [P.hC]

/-- `k ≥ ℓ₂`: Table 1 has `k ≥ ε^{-C} exp(exp ℓ₂)`, and `ε^{-C} ≥ 1` while
`exp(exp x) ≥ exp x + 1 ≥ x + 2`. -/
theorem ell₂_le_k : (P.ell₂ : ℝ) ≤ (P.k : ℝ) := by
  have hε1 : (1 : ℝ) ≤ P.ε ^ (-C) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos P.ε_pos P.ε_lt_one.le
      (by linarith [P.C_pos])
  have hpos : (0 : ℝ) < Real.exp (Real.exp (P.ell₂ : ℝ)) := Real.exp_pos _
  have h1 : (P.ell₂ : ℝ) + 1 ≤ Real.exp (P.ell₂ : ℝ) := Real.add_one_le_exp _
  have h2 : Real.exp (P.ell₂ : ℝ) + 1 ≤ Real.exp (Real.exp (P.ell₂ : ℝ)) :=
    Real.add_one_le_exp _
  have h3 : 1 * Real.exp (Real.exp (P.ell₂ : ℝ)) ≤ P.ε ^ (-C) * Real.exp (Real.exp (P.ell₂ : ℝ)) :=
    mul_le_mul_of_nonneg_right hε1 hpos.le
  have h4 := P.k_ge
  linarith

/-- `k ≥ 40 ℓ₁²`. -/
theorem forty_ell₁_sq_le_k : 40 * (P.ell₁ : ℝ) ^ 2 ≤ (P.k : ℝ) :=
  le_trans (forty_ell₁_sq_le_ell₂ P) (ell₂_le_k P)

/-- **The error term of Lemma 6.54.**  Corollary 6.44's `t^{-1/8}` is at most half of
Lemma 6.48's `4^{-ℓ₁²}`.

Proof: `log t ≥ C k⁴ ≥ 40 k ≥ 1600 ℓ₁²`, so `log t / 8 ≥ 200 ℓ₁²`, while the right-hand side
needs only `log 4 · ℓ₁² + log 2 ≤ 2.1 ℓ₁²`. -/
theorem t_rpow_le_half_four_rpow :
    (P.t : ℝ) ^ (-(1 : ℝ) / 8) ≤ (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) / 2 := by
  have hℓ1 : (1 : ℝ) ≤ (P.ell₁ : ℝ) := by exact_mod_cast P.ell₁_pos
  have hℓsq : (1 : ℝ) ≤ (P.ell₁ : ℝ) ^ 2 := by nlinarith
  have hk40 : 40 * (P.ell₁ : ℝ) ^ 2 ≤ (P.k : ℝ) := forty_ell₁_sq_le_k P
  have hk1 : (1 : ℝ) ≤ (P.k : ℝ) := P.one_le_k
  have hk4 : (P.k : ℝ) ≤ (P.k : ℝ) ^ 4 := by
    simpa using pow_le_pow_right₀ hk1 (by norm_num : 1 ≤ 4)
  have hk4pos : (0 : ℝ) ≤ (P.k : ℝ) ^ 4 := by positivity
  have ht : Real.exp (C * (P.k : ℝ) ^ 4) ≤ (P.t : ℝ) := P.t_ge
  have htpos : (0 : ℝ) < (P.t : ℝ) := lt_of_lt_of_le (Real.exp_pos _) ht
  have hlogt : C * (P.k : ℝ) ^ 4 ≤ Real.log (P.t : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) ht
    rwa [Real.log_exp] at h
  have hCk : 1600 * (P.ell₁ : ℝ) ^ 2 ≤ C * (P.k : ℝ) ^ 4 := by nlinarith [P.hC]
  have hlog2 : Real.log 2 ≤ 0.6931471808 := Real.log_two_lt_d9.le
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have hkey : Real.log 4 * (-((P.ell₁ : ℝ) ^ 2)) - Real.log 2
      ≥ Real.log (P.t : ℝ) * (-(1 : ℝ) / 8) := by
    rw [hlog4]
    nlinarith
  rw [Real.rpow_def_of_pos htpos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hrw : Real.exp (Real.log 4 * (-((P.ell₁ : ℝ) ^ 2))) / 2
      = Real.exp (Real.log 4 * (-((P.ell₁ : ℝ) ^ 2)) - Real.log 2) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hrw]
  exact Real.exp_le_exp.2 hkey

/-- **The numeric target of Lemma 6.54.**  `exp(-6ℓ₁²) ≤ (4^{-ℓ₁²})² / 2`: the product of
Lemma 6.48's `4^{-ℓ₁²}` and Lemma 6.51's `4^{-ℓ₁²}`, halved for the smoothness error
(`t_rpow_le_half_four_rpow`), is at least `exp(-6ℓ₁²)`, since
`2 log 4 · ℓ₁² + log 2 ≤ 2.78 ℓ₁² + 0.70 ≤ 6 ℓ₁²` for `ℓ₁ ≥ 1`. -/
theorem exp_six_le_half_sq :
    Real.exp (-6 * (P.ell₁ : ℝ) ^ 2) ≤ ((4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2))) ^ 2 / 2 := by
  have hℓ1 : (1 : ℝ) ≤ (P.ell₁ : ℝ) := by exact_mod_cast P.ell₁_pos
  have hℓsq : (1 : ℝ) ≤ (P.ell₁ : ℝ) ^ 2 := by nlinarith
  have hlog2 : Real.log 2 ≤ 0.6931471808 := Real.log_two_lt_d9.le
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hsq : (Real.exp (Real.log 4 * (-((P.ell₁ : ℝ) ^ 2)))) ^ 2
      = Real.exp (Real.log 4 * (-((P.ell₁ : ℝ) ^ 2)) + Real.log 4 * (-((P.ell₁ : ℝ) ^ 2))) := by
    rw [Real.exp_add]
    ring
  rw [hsq, show Real.exp (Real.log 4 * (-((P.ell₁ : ℝ) ^ 2))
        + Real.log 4 * (-((P.ell₁ : ℝ) ^ 2))) / 2
      = Real.exp (Real.log 4 * (-((P.ell₁ : ℝ) ^ 2))
        + Real.log 4 * (-((P.ell₁ : ℝ) ^ 2)) - Real.log 2) by
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]]
  refine Real.exp_le_exp.2 ?_
  rw [hlog4]
  nlinarith

/-- **The numeric target of Lemma 6.54 with the saturation error.**
`exp(-6ℓ₁²) + exp(-7ℓ₁²) ≤ (4^{-ℓ₁²})² / 2`: the product of Lemmas 6.48 and 6.51 still bounds
`exp(-6ℓ₁²)` after adding `exp(-7ℓ₁²)` for the saturation failure. Proof:
`exp(-6ℓ₁²) + exp(-7ℓ₁²) ≤ 2exp(-6ℓ₁²)`, and `2 log 4 · ℓ₁² + 2 log 2 ≤ 6 ℓ₁²` for `ℓ₁ ≥ 1`. -/
theorem exp_six_add_seven_le_half_sq :
    Real.exp (-6 * (P.ell₁ : ℝ) ^ 2) + Real.exp (-7 * (P.ell₁ : ℝ) ^ 2)
      ≤ ((4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2))) ^ 2 / 2 := by
  have hℓ1 : (1 : ℝ) ≤ (P.ell₁ : ℝ) := by exact_mod_cast P.ell₁_pos
  have hℓsq : (1 : ℝ) ≤ (P.ell₁ : ℝ) ^ 2 := by nlinarith
  have hlog2 : Real.log 2 ≤ 0.6931471808 := Real.log_two_lt_d9.le
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have hmono : Real.exp (-7 * (P.ell₁ : ℝ) ^ 2) ≤ Real.exp (-6 * (P.ell₁ : ℝ) ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hdouble : (2 : ℝ) * Real.exp (-6 * (P.ell₁ : ℝ) ^ 2)
      ≤ ((4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2))) ^ 2 / 2 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hsq : (Real.exp (Real.log 4 * (-((P.ell₁ : ℝ) ^ 2)))) ^ 2
        = Real.exp (Real.log 4 * (-((P.ell₁ : ℝ) ^ 2)) + Real.log 4 * (-((P.ell₁ : ℝ) ^ 2))) := by
      rw [Real.exp_add]
      ring
    rw [hsq, show Real.exp (Real.log 4 * (-((P.ell₁ : ℝ) ^ 2))
          + Real.log 4 * (-((P.ell₁ : ℝ) ^ 2))) / 2
        = Real.exp (Real.log 4 * (-((P.ell₁ : ℝ) ^ 2))
          + Real.log 4 * (-((P.ell₁ : ℝ) ^ 2)) - Real.log 2) by
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]]
    have hrw : (2 : ℝ) * Real.exp (-6 * (P.ell₁ : ℝ) ^ 2)
        = Real.exp (-6 * (P.ell₁ : ℝ) ^ 2 + Real.log 2) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [hrw]
    refine Real.exp_le_exp.2 ?_
    rw [hlog4]
    nlinarith
  linarith

/-- **`ℓ₁ ≥ q₀⁷`.**  Table 1 has `τ₀ ≤ τ_{2q₀} ≤ exp(-q₀^C)` and `ℓ₁ ≥ C log₂(1/τ₀)`, so
`ℓ₁ ≥ C q₀^C / log 2 ≥ q₀^C ≥ q₀⁷` for `C ≥ 40`.

This turns the Bonferroni bound `m η − m² 2^{-(ℓ₁-q₀)}/2 ≤ 1` into Lemma E.4's `m ≤ 2/η` at
`η = exp(-100q₀⁷)`. Only monotonicity of `τ⃗` (`Condition39.τ_zero_le`) is used to pass from the
top threshold to `τ₀`, not the recursion. -/
theorem q₀_pow_seven_le_ell₁ : (P.q₀ : ℝ) ^ 7 ≤ (P.ell₁ : ℝ) := by
  have hq0 : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast P.q₀_pos
  have hτpos : 0 < P.τ 0 := P.τ_pos 0 (by omega)
  have hτ0 : P.τ 0 ≤ Real.exp (-((P.q₀ : ℝ) ^ C)) :=
    le_trans (P.τ_zero_le (le_refl (2 * P.q₀))) P.τ_top_le
  -- `log (1/τ₀) ≥ q₀^C`
  have hlog : ((P.q₀ : ℝ) ^ C) ≤ Real.log (1 / P.τ 0) := by
    have h := Real.log_le_log hτpos hτ0
    rw [Real.log_exp] at h
    rw [Real.log_div one_ne_zero (ne_of_gt hτpos), Real.log_one]
    linarith
  -- `logb 2 = log / log 2` and `log 2 ≤ 1`
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpowpos : (0 : ℝ) < (P.q₀ : ℝ) ^ C := Real.rpow_pos_of_pos (by linarith) _
  have hlogb : ((P.q₀ : ℝ) ^ C) ≤ Real.logb 2 (1 / P.τ 0) := by
    rw [Real.logb, le_div_iff₀ hlog2pos]
    nlinarith
  -- `C ≥ 40 ≥ 1`
  have hmain : ((P.q₀ : ℝ) ^ C) ≤ (P.ell₁ : ℝ) := by
    have h := P.ell₁_ge
    nlinarith [P.hC]
  refine le_trans ?_ hmain
  have h7 : ((P.q₀ : ℝ) ^ (7 : ℕ)) = (P.q₀ : ℝ) ^ ((7 : ℕ) : ℝ) := (Real.rpow_natCast _ 7).symm
  rw [h7]
  exact Real.rpow_le_rpow_of_exponent_le hq0 (by push_cast; linarith [P.hC])

/-- **`ℓ₁ ≥ 1600 q₀⁷`**, the form of `q₀_pow_seven_le_ell₁` with a constant.

Claim 6.62(1) uses about `300 q₀⁷` of `ℓ₁` in its Bonferroni step, so `ℓ₁ ≥ q₀⁷` is not enough,
and monotonicity of `τ⃗` alone does not give more: at `q₀ = 1`, `C = 40` the estimate
`ℓ₁ ≥ C log₂(1/τ₀) ≥ C q₀^C / log 2` is only about `58`. One step of Table 1's recursion supplies
the missing factor `C`:

  `τ₀ ≤ τ_{2q₀-1} ≤ C⁻¹ τ_{2q₀}^C ≤ C⁻¹ exp(-C q₀^C)`,

whence `ℓ₁ ≥ C log₂(1/τ₀) ≥ C² q₀^C ≥ 1600 q₀⁷`. -/
theorem mul_q₀_pow_seven_le_ell₁ : (1600 : ℝ) * (P.q₀ : ℝ) ^ 7 ≤ (P.ell₁ : ℝ) := by
  have hq0 : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast P.q₀_pos
  have hCpos : (0 : ℝ) < C := P.C_pos
  have hpowpos : (0 : ℝ) < (P.q₀ : ℝ) ^ C := Real.rpow_pos_of_pos (by linarith) _
  have hτpos : 0 < P.τ 0 := P.τ_pos 0 (by omega)
  have hτtoppos : 0 < P.τ (2 * P.q₀) := P.τ_pos _ (le_refl _)
  -- one step of Table 1's recursion, transported down by monotonicity
  have hstep : P.τ (2 * P.q₀ - 1) ≤ C⁻¹ * P.τ (2 * P.q₀) ^ C :=
    P.τ_rec (2 * P.q₀) (by have := P.q₀_pos; omega) (le_refl _)
  have hmono : P.τ 0 ≤ P.τ (2 * P.q₀ - 1) := P.τ_zero_le (by omega)
  have hpow : P.τ (2 * P.q₀) ^ C ≤ Real.exp (-((P.q₀ : ℝ) ^ C)) ^ C :=
    Real.rpow_le_rpow hτtoppos.le P.τ_top_le hCpos.le
  have hexp : Real.exp (-((P.q₀ : ℝ) ^ C)) ^ C = Real.exp (-((P.q₀ : ℝ) ^ C) * C) :=
    (Real.exp_mul _ _).symm
  have hCinv : C⁻¹ ≤ 1 := by
    have hmul : C⁻¹ * C = 1 := inv_mul_cancel₀ (ne_of_gt hCpos)
    have hinvpos : 0 < C⁻¹ := inv_pos.2 hCpos
    nlinarith [P.one_le_C]
  have hτ0 : P.τ 0 ≤ Real.exp (-((P.q₀ : ℝ) ^ C) * C) := by
    have hexppos : (0 : ℝ) < Real.exp (-((P.q₀ : ℝ) ^ C)) ^ C :=
      Real.rpow_pos_of_pos (Real.exp_pos _) _
    calc P.τ 0 ≤ C⁻¹ * P.τ (2 * P.q₀) ^ C := le_trans hmono hstep
      _ ≤ 1 * Real.exp (-((P.q₀ : ℝ) ^ C)) ^ C := by
          have h1 : C⁻¹ * P.τ (2 * P.q₀) ^ C ≤ C⁻¹ * Real.exp (-((P.q₀ : ℝ) ^ C)) ^ C :=
            mul_le_mul_of_nonneg_left hpow (le_of_lt (inv_pos.2 hCpos))
          nlinarith
      _ = Real.exp (-((P.q₀ : ℝ) ^ C) * C) := by rw [one_mul, hexp]
  -- `log (1/τ₀) ≥ C q₀^C`
  have hlog : C * ((P.q₀ : ℝ) ^ C) ≤ Real.log (1 / P.τ 0) := by
    have h := Real.log_le_log hτpos hτ0
    rw [Real.log_exp] at h
    rw [Real.log_div one_ne_zero (ne_of_gt hτpos), Real.log_one]
    nlinarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnn : (0 : ℝ) ≤ C * ((P.q₀ : ℝ) ^ C) := by positivity
  have hlogb : C * ((P.q₀ : ℝ) ^ C) ≤ Real.logb 2 (1 / P.τ 0) := by
    rw [Real.logb, le_div_iff₀ hlog2pos]
    have hshrink : C * ((P.q₀ : ℝ) ^ C) * Real.log 2 ≤ C * ((P.q₀ : ℝ) ^ C) * 1 :=
      mul_le_mul_of_nonneg_left hlog2 hnn
    linarith
  have hmain : 1600 * ((P.q₀ : ℝ) ^ C) ≤ (P.ell₁ : ℝ) := by
    have h := P.ell₁_ge
    have hgrow : C * (C * ((P.q₀ : ℝ) ^ C)) ≤ C * Real.logb 2 (1 / P.τ 0) :=
      mul_le_mul_of_nonneg_left hlogb hCpos.le
    have hsq : 1600 * ((P.q₀ : ℝ) ^ C) ≤ C * (C * ((P.q₀ : ℝ) ^ C)) := by
      nlinarith [P.hC, hpowpos]
    linarith
  refine le_trans ?_ hmain
  have h7 : ((P.q₀ : ℝ) ^ (7 : ℕ)) = (P.q₀ : ℝ) ^ ((7 : ℕ) : ℝ) := (Real.rpow_natCast _ 7).symm
  have hle : ((P.q₀ : ℝ) ^ (7 : ℕ)) ≤ (P.q₀ : ℝ) ^ C := by
    rw [h7]
    exact Real.rpow_le_rpow_of_exponent_le hq0 (by push_cast; linarith [P.hC])
  linarith

/-- **The inequality of Step 2 of Lemma 6.51 at §6.4.3's parameters:**
`3·t^{-1/8} ≤ 2^{-ℓ₁²}·exp(-q₀³)`. `half_zoomProb_le_dinCond_window` asks for
`3·t^{-1/8} ≤ frac·z`, where `frac` is the window fraction (at least `2^{-ℓ₁²}`, by the Grassmann
count `two_rpow_neg_sq_le_zoomProb_le_window`) and `z` is Definition 6.47's agreement fraction
(at least `exp(-q₀³)`).

Proof: `t^{-1/8} ≤ 4^{-ℓ₁²}/2` (`t_rpow_le_half_four_rpow`), so it suffices that
`3/2 ≤ exp(log 2 · ℓ₁² − q₀³)`; by `ℓ₁ ≥ 1600 q₀⁷` (`mul_q₀_pow_seven_le_ell₁`) the exponent is at
least `1/2`, since `q₀³ ≤ q₀⁷ ≤ ℓ₁/1600` and `ℓ₁² ≥ 1600 ℓ₁`. -/
theorem three_t_rpow_le_two_rpow_mul_exp :
    3 * (P.t : ℝ) ^ (-(1 : ℝ) / 8)
      ≤ (2 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) * Real.exp (-((P.q₀ : ℝ) ^ 3)) := by
  have hq0 : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast P.q₀_pos
  have hq37 : (P.q₀ : ℝ) ^ 3 ≤ (P.q₀ : ℝ) ^ 7 := pow_le_pow_right₀ hq0 (by norm_num)
  have hl : (1600 : ℝ) * (P.q₀ : ℝ) ^ 7 ≤ (P.ell₁ : ℝ) := mul_q₀_pow_seven_le_ell₁ P
  have hq7 : (1 : ℝ) ≤ (P.q₀ : ℝ) ^ 7 := one_le_pow₀ hq0
  have hl1 : (1600 : ℝ) ≤ (P.ell₁ : ℝ) := by nlinarith
  have hlsq : 1600 * (P.ell₁ : ℝ) ≤ (P.ell₁ : ℝ) ^ 2 := by nlinarith
  have hlog2 : (0.6931471803 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le
  have hkey : (1 / 2 : ℝ) ≤ Real.log 2 * (P.ell₁ : ℝ) ^ 2 - (P.q₀ : ℝ) ^ 3 := by nlinarith
  have hexp : (3 / 2 : ℝ) ≤ Real.exp (Real.log 2 * (P.ell₁ : ℝ) ^ 2 - (P.q₀ : ℝ) ^ 3) := by
    have := Real.add_one_le_exp (Real.log 2 * (P.ell₁ : ℝ) ^ 2 - (P.q₀ : ℝ) ^ 3)
    linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have h4 : (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2))
      = Real.exp (-(2 * Real.log 2 * (P.ell₁ : ℝ) ^ 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), hlog4]
    ring_nf
  have h2 : (2 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2))
      = Real.exp (-(Real.log 2 * (P.ell₁ : ℝ) ^ 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have h1 := t_rpow_le_half_four_rpow P
  calc 3 * (P.t : ℝ) ^ (-(1 : ℝ) / 8)
      ≤ 3 * ((4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) / 2) := by linarith
    _ = 3 / 2 * Real.exp (-(2 * Real.log 2 * (P.ell₁ : ℝ) ^ 2)) := by rw [h4]; ring
    _ ≤ Real.exp (Real.log 2 * (P.ell₁ : ℝ) ^ 2 - (P.q₀ : ℝ) ^ 3)
          * Real.exp (-(2 * Real.log 2 * (P.ell₁ : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    _ = (2 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) * Real.exp (-((P.q₀ : ℝ) ^ 3)) := by
        rw [h2, ← Real.exp_add, ← Real.exp_add]
        ring_nf

/-- `4^{-ℓ₁²} ≤ 2^{-ℓ₁²}·exp(-3q₀³)/4`: the window and good-packet masses in (6.17) give at
least `4^{-ℓ₁²}`. -/
theorem four_rpow_le_window_goodPacket_mass :
    (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) ≤
      (2 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) * Real.exp (-3 * (P.q₀ : ℝ) ^ 3) / 4 := by
  have hq0 : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast P.q₀_pos
  have hq37 : (P.q₀ : ℝ) ^ 3 ≤ (P.q₀ : ℝ) ^ 7 := pow_le_pow_right₀ hq0 (by norm_num)
  have hl := mul_q₀_pow_seven_le_ell₁ P
  have hq7 : (1 : ℝ) ≤ (P.q₀ : ℝ) ^ 7 := one_le_pow₀ hq0
  have hl1 : (1600 : ℝ) ≤ (P.ell₁ : ℝ) := by nlinarith
  have hlsq : 1600 * (P.ell₁ : ℝ) ≤ (P.ell₁ : ℝ) ^ 2 := by nlinarith
  have hlog2 : (0.6931471803 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le
  have hkey : (3 : ℝ) ≤ Real.log 2 * (P.ell₁ : ℝ) ^ 2 - 3 * (P.q₀ : ℝ) ^ 3 := by
    nlinarith
  have hexp : (4 : ℝ) ≤ Real.exp (Real.log 2 * (P.ell₁ : ℝ) ^ 2 - 3 * (P.q₀ : ℝ) ^ 3) := by
    linarith [Real.add_one_le_exp (Real.log 2 * (P.ell₁ : ℝ) ^ 2 - 3 * (P.q₀ : ℝ) ^ 3)]
  have h4 : (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) =
      Real.exp (-(2 * Real.log 2 * (P.ell₁ : ℝ) ^ 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
      show Real.log 4 = 2 * Real.log 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num]
    ring_nf
  have h2 : (2 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) =
      Real.exp (-(Real.log 2 * (P.ell₁ : ℝ) ^ 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2
  calc
    (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) * 4 =
        4 * Real.exp (-(2 * Real.log 2 * (P.ell₁ : ℝ) ^ 2)) := by rw [h4]; ring
    _ ≤ Real.exp (Real.log 2 * (P.ell₁ : ℝ) ^ 2 - 3 * (P.q₀ : ℝ) ^ 3) *
        Real.exp (-(2 * Real.log 2 * (P.ell₁ : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    _ = (2 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) * Real.exp (-3 * (P.q₀ : ℝ) ^ 3) := by
      rw [h2, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

end Params67

/-- **Notation 6.36**: the verifier's comparison event `G[ℰ',𝒰',L']|_L = F[ℰ,𝒰,L]`, with the
§3.2.2 convention that it fails when `F[ℰ,𝒰,L]` is `nil`. -/
def Vrf3Event {H : Hypergraph3 V} {k t : ℕ} (F : AliceTable3 H k t) (G : BobTable3 V k t)
    (z : DinSample H k t) : Prop :=
  ∃ h : z.1.2.2 ≤ z.2.2.2.2,
    (G z.2.2).map (fun g => g.comp (Submodule.inclusion h)) = F z.1 ∧ F z.1 ≠ none

/-- `Vrf_{F,G}(*,*,*,*,*,*)`: the probability under `μ` that the verifier accepts. -/
abbrev vrf3 {H : Hypergraph3 V} {k t : ℕ} (μ : FDist (DinSample H k t)) (F : AliceTable3 H k t)
    (G : BobTable3 V k t) : ℝ :=
  dinProb μ (Vrf3Event F G)

/-- `Vrf_{F,G}(ℰ,𝒰,L,*,*,*)`: the acceptance probability conditioned on the unfolded Alice
question `y`. -/
abbrev vrf3AliceQ {H : Hypergraph3 V} {k t : ℕ} (μ : FDist (DinSample H k t))
    (F : AliceTable3 H k t) (G : BobTable3 V k t) (y : AliceQ3 H k t) : ℝ :=
  dinCond μ (fun z => z.1 = y) (Vrf3Event F G)

/-- `Vrf_{F,G}(*,*,*,ℰ',𝒰',L')`: the acceptance probability conditioned on the unfolded Bob
question `x`. -/
abbrev vrf3BobQ {H : Hypergraph3 V} {k t : ℕ} (μ : FDist (DinSample H k t))
    (F : AliceTable3 H k t) (G : BobTable3 V k t) (x : BobQ3 V k t) : ℝ :=
  dinCond μ (fun z => z.2.2 = x) (Vrf3Event F G)

/-- `Vrf_{F,G}(ℰ,𝒰,*,*,*,*)`: the acceptance probability conditioned on the Alice-packet `p`. -/
abbrev vrf3AlicePacket {H : Hypergraph3 V} {k t : ℕ} (μ : FDist (DinSample H k t))
    (F : AliceTable3 H k t) (G : BobTable3 V k t) (p : AlicePacket3 H k t) : ℝ :=
  dinCond μ (fun z => alicePacket3 z.1 = p) (Vrf3Event F G)

/-! ## Definition 6.50: transferable tables -/

/-- **Definition 6.50**: `F` and `G` are `η`-transferable when every non-`nil` entry of either
table has conditional verification probability at least `η`.

The pair of all-`nil` tables is `η`-transferable for every `η` (`transferable3_nil`);
Definition 6.55's pruning produces nontrivial instances. -/
def Transferable3 {H : Hypergraph3 V} {k t : ℕ} (μ : FDist (DinSample H k t))
    (F : AliceTable3 H k t) (G : BobTable3 V k t) (η : ℝ) : Prop :=
  (∀ y, F y ≠ none → η ≤ vrf3AliceQ μ F G y) ∧
    (∀ x, G x ≠ none → η ≤ vrf3BobQ μ F G x)

/-- The pair of all-`nil` tables is `η`-transferable for every `η`. -/
theorem transferable3_nil {H : Hypergraph3 V} {k t : ℕ} (μ : FDist (DinSample H k t)) (η : ℝ) :
    Transferable3 μ (fun _ => none) (fun _ => none) η :=
  ⟨fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩

/-! ## §6.4.2: Alice's existence of decoding (Definition 6.47, Lemmas 6.46 and 6.48) -/

/-- **Definition 6.47**: `(ℰ, 𝒰, Q)` is *answerable with respect to `F`* when `dim Q = q₀` and
some zoom-out `W` of codimension `q₀` inside `𝒱(ℰ)` carries a functional agreeing with `F` on an
`exp(-q₀³)` fraction of the window `Q ⊆ L ⊆ W`. -/
def AnswerableAlice {H : Hypergraph3 V} {k t : ℕ} (ell₁ q₀ : ℕ) (F : AliceTable3 H k t)
    (p : AlicePacket3 H k t) (Q : Submodule (ZMod 2) (PacketVec V k t)) : Prop :=
  Module.finrank (ZMod 2) Q = q₀ ∧
    ∃ W : Submodule (ZMod 2) (PacketVec V k t), W ≤ alicePacketSpace p ∧ Q ≤ W ∧
      relCodim (alicePacketSpace p) W = q₀ ∧
      ∃ f : PacketVec V k t →ₗ[ZMod 2] ZMod 2,
        Real.exp (-((q₀ : ℝ) ^ 3)) ≤ zoomProb ell₁ Q W (AliceAgrees F p f)

-- Lemma 6.46 of TR26-179 is `prob_subEdgeAgrees_ge_vrf_sq_sub`, in
-- `Hardness.FourToOne.Inner.EdgeAgreement`. The statement is
--   `P_{(L₁,L₂) ∼ 𝒢(𝒱(ℰ),ℓ₁)}[F[ℰ,𝒰,L₁]|_{L₁∩L₂} = F[ℰ,𝒰,L₂]|_{L₁∩L₂}]
--        ≥ Vrf_{F,G}(ℰ,𝒰,*,*,*,*)² − 2^{-ℓ₁}`.
-- The pair law `grEdgeOf` and its fibre counts are in `Hardness.FourToOne.Middle.LinearDecoding`.
-- The proof uses the raw lower-span law, Jensen's inequality, covering at observation length
-- ℓ₁+1, and absorption of the diagonal and total-variation errors. `prob_subEdgeAgrees_ge_of_vrf`
-- derives from it the edge hypothesis `h646` of Lemma 6.48 used below.

/-- The arithmetic of Lemma 6.48: `4^{-e²} ≤ 2^{-q-e²} - T` when `1 ≤ e`, `q + 1 ≤ e` and
`T ≤ 4^{-e²}/2`. At `e = ℓ₁`, `q = q₀` and `T` Proposition 6.45's `t^{-1/4}`, this says `4^{-ℓ₁²}`
survives subtracting `t^{-1/4}` from Theorem 3.2's `2^{-q₀-ℓ₁²}`: since `q₀ + 1 ≤ ℓ₁ ≤ ℓ₁²`,
`4^{-ℓ₁²} = 2^{-2ℓ₁²}` is at most half of `2^{-q₀-ℓ₁²}`. The condition `q₀ + 1 ≤ ℓ₁` is also a
hypothesis of Theorem 3.2. -/
theorem four_rpow_le_two_rpow_sub (q e T : ℝ) (he : 1 ≤ e) (hqe : q + 1 ≤ e)
    (hT : T ≤ (4 : ℝ) ^ (-(e ^ 2)) / 2) :
    (4 : ℝ) ^ (-(e ^ 2)) ≤ (2 : ℝ) ^ (-q - e ^ 2) - T := by
  have h4 : (4 : ℝ) ^ (-(e ^ 2)) = (2 : ℝ) ^ (-2 * e ^ 2) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hqe2 : q + 1 ≤ e ^ 2 := by nlinarith
  have hX : (0 : ℝ) < (2 : ℝ) ^ (-2 * e ^ 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hmono : 2 * (2 : ℝ) ^ (-2 * e ^ 2) ≤ (2 : ℝ) ^ (-q - e ^ 2) := by
    have h := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num)
      (show -2 * e ^ 2 + 1 ≤ -q - e ^ 2 by linarith)
    rwa [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm] at h
  rw [h4] at hT ⊢
  linarith

/-- **The uniform half of Lemma 6.48: Theorem 3.2 applied to a packet's row.**  There is an
absolute constant `C₃₂ > 0` such that, if `q + ℓ ≤ dim 𝒱(ℰ)`, `q + 1 ≤ ℓ`,
`exp(-q³) ≤ 2^{-C₃₂q²}` and the row `L ↦ F[ℰ,𝒰,L]` passes the edge test with probability at least
`2^{5-q}`, then a uniformly random `Q ∈ Gr(𝒱(ℰ), q)` is answerable (Definition 6.47) with
probability at least `2^{-q-ℓ²}`.

This is Theorem 3.2 (`Hardness.FourToOne.theorem_3_2_answerable`, in
`Hardness.FourToOne.Middle.LinearDecoding`) at `V₀ = 𝒱(ℰ)`, whose conclusion is definitionally
`AnswerableAlice`, threshold `exp(-q³)` included; `Hardness.FourToOne.Middle.LinearDecodingCheck`
records this.

The constant `C₃₂` of Theorem 3.2 is unrelated to Condition 3.9's `C`. The hypothesis
`exp(-q³) ≤ 2^{-C₃₂q²}` is left to the caller, which is why Theorem 3.2 takes the threshold as a
parameter. The remaining inputs of Lemma 6.48 are two facts about `D_in^+`: the edge hypothesis
(Lemma 6.46) and the passage from the uniform measure on `Gr(𝒱(ℰ),q₀)` to `dinCond`
(Proposition 6.45). -/
theorem exists_prob_answerableAlice_unif_ge.{u} :
    ∃ C₃₂ : ℝ, 0 < C₃₂ ∧ ∀ {V : Type u} [Fintype V] [LinearOrder V] {H : Hypergraph3 V}
      {k t : ℕ} (ell q : ℕ) (F : AliceTable3 H k t) (p : AlicePacket3 H k t),
      q + ell ≤ Module.finrank (ZMod 2) (alicePacketSpace p) → q + 1 ≤ ell →
      Real.exp (-((q : ℝ) ^ 3)) ≤ (2 : ℝ) ^ (-C₃₂ * (q : ℝ) ^ 2) →
      (2 : ℝ) ^ ((5 : ℝ) - (q : ℝ))
        ≤ finsetProb (grEdgeOf (alicePacketSpace p) ell)
            (SubEdgeAgrees (aliceSubRow F p)) →
      (2 : ℝ) ^ (-(q : ℝ) - (ell : ℝ) ^ 2)
        ≤ finsetProb (grOf (alicePacketSpace p) q) (AnswerableAlice ell q F p) := by
  obtain ⟨C₃₂, hC, h⟩ := theorem_3_2_answerable.{u}
  refine ⟨C₃₂, hC, ?_⟩
  intro V _ _ H k t ell q F p hn hq hη hagr
  exact h (alicePacketSpace p) ell q (Real.exp (-((q : ℝ) ^ 3)))
    (aliceSubRow F p) hn hq hη hagr

/-- **Lemma 6.48 of TR26-179**, with its two inputs about `D_in^+` as hypotheses.  There is an
absolute constant `C₃₂ > 0` such that, for parameters satisfying Condition 3.9 with
`exp(-q₀³) ≤ 2^{-C₃₂q₀²}`, `q₀ + 1 ≤ ℓ₁` and `q₀ + ℓ₁ ≤ dim 𝒱(ℰ)`, the edge bound `h646` and the
comparison `h645` imply `4^{-ℓ₁²} ≤ P_μ[(ℰ, 𝒰, Q) answerable | ℰ, 𝒰]`.

The proof applies `exists_prob_answerableAlice_unif_ge` on the uniform measure on
`Gr(𝒱(ℰ), q₀)`, transfers the bound to `dinCond` by `h645`, and absorbs the cost with
`four_rpow_le_two_rpow_sub` and `Params67.t_rpow_le_half_four_rpow`.

* `h645` is the eventwise form of Proposition 6.45 at `ℓ = q₀` (within its range because
  `q₀ ≤ 2ℓ₁`): the law of the zoom-in is `t^{-1/4}`-close to uniform on `Gr(𝒱(ℰ), q₀)`.
  Proposition 6.45 is `tvdWindow_top_le` in `Hardness.FourToOne.Inner.Covering`, which imports
  this module; as with Corollary 6.44 (see `WindowMass`), the hypothesis is discharged where both
  are available, in the proof of Lemma 6.31.
* `h646` is the edge threshold obtained from Lemma 6.46 by `prob_subEdgeAgrees_ge_of_vrf` (in
  `Hardness.FourToOne.Inner.EdgeAgreement`, which also imports this module), from the packet's
  verification probability. The `2^{-ℓ₁}` of Lemma 6.46 is a diagonal correction: conditioned on
  `L₁ ≠ L₂` the hyperplane-pair law is the uniform edge law, and the two differ only on
  `L₁ = L₂`, of mass `1/(2^{ℓ₁+1} − 1)`.

The existential form reflects the quantifier order: Theorem 3.2's constant is absolute and fixed
before Condition 3.9 chooses `q₀`, so `exp(-q₀³) ≤ 2^{-C₃₂q₀²}` (which holds once
`q₀ ≥ C₃₂ log 2`) is an extra numeric condition on `q₀`. `prob_answerableAlice_din_ge_513` is the
form with `C₃₂ = 513`. The conclusion names `p` rather than `alicePacket3 z.1`; under the
conditioning the two coincide. -/
theorem exists_prob_answerableAlice_din_ge.{u} :
    ∃ C₃₂ : ℝ, 0 < C₃₂ ∧ ∀ {V : Type u} [Fintype V] [LinearOrder V] {C : ℝ} (P : Condition39 C)
      {H : Hypergraph3 V} (F : AliceTable3 H P.k P.t) (p : AlicePacket3 H P.k P.t)
      (μ : FDist (DinSample H P.k P.t)),
      Real.exp (-((P.q₀ : ℝ) ^ 3)) ≤ (2 : ℝ) ^ (-C₃₂ * (P.q₀ : ℝ) ^ 2) →
      P.q₀ + 1 ≤ P.ell₁ →
      P.q₀ + P.ell₁ ≤ Module.finrank (ZMod 2) (alicePacketSpace p) →
      (2 : ℝ) ^ ((5 : ℝ) - (P.q₀ : ℝ))
        ≤ finsetProb (grEdgeOf (alicePacketSpace p) P.ell₁)
            (SubEdgeAgrees (aliceSubRow F p)) →
      (∀ E : Submodule (ZMod 2) (PacketVec V P.k P.t) → Prop,
        finsetProb (grOf (alicePacketSpace p) P.q₀) E - (P.t : ℝ) ^ (-(1 : ℝ) / 4)
          ≤ dinCond μ (fun z => alicePacket3 z.1 = p) (fun z => E z.2.1)) →
      (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2))
        ≤ dinCond μ (fun z => alicePacket3 z.1 = p)
            (fun z => AnswerableAlice P.ell₁ P.q₀ F p z.2.1) := by
  obtain ⟨C₃₂, hC, h32⟩ := exists_prob_answerableAlice_unif_ge.{u}
  refine ⟨C₃₂, hC, ?_⟩
  intro V _ _ C P H F p μ hη hqell hdim h646 h645
  have hunif := h32 P.ell₁ P.q₀ F p hdim hqell hη h646
  refine le_trans ?_ (h645 (fun Q => AnswerableAlice P.ell₁ P.q₀ F p Q))
  have ht1 : (1 : ℝ) ≤ (P.t : ℝ) := by exact_mod_cast P.t_pos
  have htq : (P.t : ℝ) ^ (-(1 : ℝ) / 4) ≤ (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) / 2 := by
    refine le_trans ?_ (Params67.t_rpow_le_half_four_rpow P)
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  have hell : (1 : ℝ) ≤ (P.ell₁ : ℝ) := by exact_mod_cast P.ell₁_pos
  have hqe : (P.q₀ : ℝ) + 1 ≤ (P.ell₁ : ℝ) := by exact_mod_cast hqell
  have harith := four_rpow_le_two_rpow_sub (P.q₀ : ℝ) (P.ell₁ : ℝ)
    ((P.t : ℝ) ^ (-(1 : ℝ) / 4)) hell hqe htq
  linarith

/-- **The uniform half of Lemma 6.48 with `C₃₂ = 513`.**  Theorem 3.2 with the constant `513`,
whose side condition `exp(-q₀³) ≤ 2^{-513 q₀²}` follows from `q₀ ≥ 356`
(`exp_neg_cube_le_two_rpow_513`). The side condition thus becomes a numeric condition on `q₀`
that can be checked against Condition 3.9. `prob_answerableAlice_ge_513` in
`Hardness.FourToOne.Middle.LinearDecodingCheck` states the same bound. -/
theorem prob_answerableAlice_unif_ge_513 {H : Hypergraph3 V} {k t : ℕ} (ell q : ℕ)
    (F : AliceTable3 H k t) (p : AlicePacket3 H k t)
    (hn : q + ell ≤ Module.finrank (ZMod 2) (alicePacketSpace p)) (hq : q + 1 ≤ ell)
    (hq356 : 356 ≤ q)
    (hagr : (2 : ℝ) ^ ((5 : ℝ) - (q : ℝ))
        ≤ finsetProb (grEdgeOf (alicePacketSpace p) ell) (SubEdgeAgrees (aliceSubRow F p))) :
    (2 : ℝ) ^ (-(q : ℝ) - (ell : ℝ) ^ 2)
      ≤ finsetProb (grOf (alicePacketSpace p) q) (AnswerableAlice ell q F p) :=
  theorem_3_2_answerable_at (alicePacketSpace p) ell q (Real.exp (-((q : ℝ) ^ 3)))
    (aliceSubRow F p) hn hq (exp_neg_cube_le_two_rpow_513 hq356) hagr

/-- **Lemma 6.48 of TR26-179 with `C₃₂ = 513`.**  `exists_prob_answerableAlice_din_ge` with the
constant fixed: the side condition is `q₀ ≥ 356`. Its two inputs about `D_in^+`, `h646`
(Lemma 6.46) and `h645` (Proposition 6.45), are hypotheses, as in the existential form. -/
theorem prob_answerableAlice_din_ge_513 {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    (F : AliceTable3 H P.k P.t) (p : AlicePacket3 H P.k P.t)
    (μ : FDist (DinSample H P.k P.t))
    (hq356 : 356 ≤ P.q₀) (hqell : P.q₀ + 1 ≤ P.ell₁)
    (hdim : P.q₀ + P.ell₁ ≤ Module.finrank (ZMod 2) (alicePacketSpace p))
    (h646 : (2 : ℝ) ^ ((5 : ℝ) - (P.q₀ : ℝ))
      ≤ finsetProb (grEdgeOf (alicePacketSpace p) P.ell₁)
          (SubEdgeAgrees (aliceSubRow F p)))
    (h645 : ∀ E : Submodule (ZMod 2) (PacketVec V P.k P.t) → Prop,
      finsetProb (grOf (alicePacketSpace p) P.q₀) E - (P.t : ℝ) ^ (-(1 : ℝ) / 4)
        ≤ dinCond μ (fun z => alicePacket3 z.1 = p) (fun z => E z.2.1)) :
    (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2))
      ≤ dinCond μ (fun z => alicePacket3 z.1 = p)
          (fun z => AnswerableAlice P.ell₁ P.q₀ F p z.2.1) := by
  have hunif := prob_answerableAlice_unif_ge_513 P.ell₁ P.q₀ F p hdim hqell hq356 h646
  refine le_trans ?_ (h645 (fun Q => AnswerableAlice P.ell₁ P.q₀ F p Q))
  have ht1 : (1 : ℝ) ≤ (P.t : ℝ) := by exact_mod_cast P.t_pos
  have htq : (P.t : ℝ) ^ (-(1 : ℝ) / 4) ≤ (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) / 2 := by
    refine le_trans ?_ (Params67.t_rpow_le_half_four_rpow P)
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  have hell : (1 : ℝ) ≤ (P.ell₁ : ℝ) := by exact_mod_cast P.ell₁_pos
  have hqe : (P.q₀ : ℝ) + 1 ≤ (P.ell₁ : ℝ) := by exact_mod_cast hqell
  have harith := four_rpow_le_two_rpow_sub (P.q₀ : ℝ) (P.ell₁ : ℝ)
    ((P.t : ℝ) ^ (-(1 : ℝ) / 4)) hell hqe htq
  linarith

/-! ## §6.4.3: Bob's existence of decoding (Definitions 6.49, 6.52; Lemmas 6.51, 6.54) -/

/-- **Definition 6.49**: `(ℰ', 𝒰', Q)` is *pre-answerable with respect to `G`* at the Alice-packet
`(ℰ,𝒰)` and critical index `c` when the event `(ℰ,𝒰), Q, c, (ℰ',𝒰')` has positive probability under
`μ` and some zoom-out `W` of codimension at most `q₀` in `𝒱(ℰ')` carries a functional `f` with
`P[G[ℰ',𝒰',L']|_L = f|_L | ℰ, 𝒰, Q, c, ℰ', 𝒰', L ⊆ W] ≥ exp(-q₀⁴)`.

The conditioning is under `D_in^+` itself; Definition 6.52 is the corresponding statement about
the uniform law on `MGr`, and Proposition 6.53 relates the two.

The Alice-packet `p` is fixed as in Step 2 of Lemma 6.51, and the critical index `c` is also
conditioned on. Averaging the transfer estimate over `(c, pb)` gives the same good-packet mass
bound, and `dinCond_dInPlus_packets_index` identifies this conditional law with the raw uniform
advice law, with `Q` and the window event inside the conditioning. Fixing `p` and `pb` without
`c` would leave a mixture of different advice laws. -/
def PreAnswerableBob {H : Hypergraph3 V} {k t : ℕ} (q₀ : ℕ) (μ : FDist (DinSample H k t))
    (G : BobTable3 V k t) (p : AlicePacket3 H k t) (pb : BobPacket3 V k t)
    (c : Fin t) (Q : Submodule (ZMod 2) (PacketVec V k t)) : Prop :=
  0 < dinProb μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q ∧
    (z.critical, bobPacket3 z.2.2) = (c, pb)) ∧
    ∃ W : Submodule (ZMod 2) (PacketVec V k t), W ≤ bobPacketSpace pb ∧
      relCodim (bobPacketSpace pb) W ≤ q₀ ∧
      ∃ f : PacketVec V k t →ₗ[ZMod 2] ZMod 2,
        Real.exp (-((q₀ : ℝ) ^ 4))
          ≤ dinCond μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q
                ∧ (z.critical, bobPacket3 z.2.2) = (c, pb) ∧ z.1.2.2 ≤ W)
              (fun z => BobRestrAgrees G z.2.2 z.1.2.2 f)

/-- **Definition 6.52**: `(ℰ', 𝒰', Q)` is *answerable with respect to `G` using `(f, W)`* when
`Q ∈ MGr_c(ℰ', q₀, 2^{2ℓ₁-q₀}s)`, every block of `ℰ'` other than `c` has size `3k`, `W` is a
zoom-out of codimension at most `q₀` in `𝒱(ℰ')`, and

  `P_{L' ∈ MGr(ℰ', ℓ₁+1, 2^{ℓ₁-1}s)}[G[ℰ',𝒰',L'] = f|_{L'} | Q ⊆ L' ⊆ W] ≥ exp(-q₀⁵)`.

The block-size clause is the paper's phrase "Bob-packet with critical index `c`"; it fixes the
critical index at which `MGr` is read. In Proposition 6.53 it follows from positive
pre-answerability. Unlike Definition 6.49, this is a statement about the uniform law on `MGr`. -/
def AnswerableBobUsing {k t : ℕ} (ell₁ s q₀ : ℕ) (c : Fin t) (G : BobTable3 V k t)
    (pb : BobPacket3 V k t) (Q : Submodule (ZMod 2) (PacketVec V k t))
    (f : PacketVec V k t →ₗ[ZMod 2] ZMod 2)
    (W : Submodule (ZMod 2) (PacketVec V k t)) : Prop :=
  MGr (critOne c) pb.1 q₀ (2 ^ (2 * ell₁ - q₀) * s) Q ∧
    (∀ j, j ≠ c → (pb.1 j).card = 3 * k) ∧
    W ≤ bobPacketSpace pb ∧ relCodim (bobPacketSpace pb) W ≤ q₀ ∧
    Real.exp (-((q₀ : ℝ) ^ 5))
      ≤ condProb (mgrFinset (critOne c) pb.1 (ell₁ + 1) (2 ^ (ell₁ - 1) * s))
          (fun L' => Q ≤ L' ∧ L' ≤ W) (BobAgrees G pb f)

/-- **Definition 6.52**, existential form: `(ℰ', 𝒰', Q)` is answerable with respect to `G` using
some `(f, W)`. -/
def AnswerableBob {k t : ℕ} (ell₁ s q₀ : ℕ) (c : Fin t) (G : BobTable3 V k t)
    (pb : BobPacket3 V k t) (Q : Submodule (ZMod 2) (PacketVec V k t)) : Prop :=
  ∃ f W, AnswerableBobUsing ell₁ s q₀ c G pb Q f W

/-- **The saturation condition of Definition 6.22, as an event of `D_in^+`**: the sampled zoom-in
`Q = σ(𝒜_{[q₀]})` is a vertex of `MGr_c(ℰ', q₀, 2^{2ℓ₁-q₀}s)` at the sampled critical index.

This does not hold everywhere on the support of `D_in^+`. `MGr` is defined through
`satAdviceFinset` (`IsSatAdvice = IsAdvice ∧ ∀ c ∈ J, IsSaturated ℓ s (A.vec c)`), while `Game3`
draws its advice from `uniformAdvice`, the uniform law on `adviceFinset`, i.e. on `IsAdvice`
alone. So `Q` is the span of an advice that may fail to be saturated, and then Definition 6.52
does not apply to it.

`prob_satZoomIn_ge` (in `Hardness.FourToOne.Inner.Covering`) bounds the conditional probability
that this event fails by `exp(-7ℓ₁²)`, using Theorem 4.1's failure estimate for raw advice and the
packet sizes; `prob_answerableBob_ge` subtracts that bound. -/
def SatZoomIn {H : Hypergraph3 V} {k t : ℕ} (ell₁ s q₀ : ℕ) (z : DinSample H k t) : Prop :=
  MGr (critOne z.critical) (bobPacket3 z.2.2).1 q₀ (2 ^ (2 * ell₁ - q₀) * s) z.2.1

/-- Unfolding `SatZoomIn`: `Q` is a vertex of `MGr` at the sampled critical index. -/
theorem SatZoomIn.elim {H : Hypergraph3 V} {k t : ℕ} {ell₁ s q₀ : ℕ} {z : DinSample H k t}
    (h : SatZoomIn ell₁ s q₀ z) :
    MGr (critOne z.critical) (bobPacket3 z.2.2).1 q₀ (2 ^ (2 * ell₁ - q₀) * s) z.2.1 := h

/-! ### The window mass as a Grassmann count

Definition 6.47's zoom-out `W` has relative codimension at most `q₀` in `𝒱(ℰ)`, and the fraction
of the `Q`-zoom of `𝒱(ℰ)` that lies inside `W` is a ratio of Gaussian binomial coefficients. The
two lemmas below bound this fraction below by `2^{-ℓ₁²}`, the window mass of §6.4.3, so
`WindowMass` does not need to include it. -/

/-- **The window fraction as a Gaussian-binomial ratio.**  Passing from `W'` to a subspace `W` of
codimension `w` costs at most a factor `2^{w(ℓ-q+1)}` of the zoom window, by
`Grassmann.grCard_le_pow_mul_grCard_sub`. -/
theorem two_pow_inv_le_zoomProb_le_window {X : Type*} [AddCommGroup X] [Module F2 X] [Finite X]
    [Module.Finite F2 X] {ell q w : ℕ} {Q W W' : Submodule F2 X}
    (hQW : Q ≤ W) (hWW' : W ≤ W') (hQ : Module.finrank F2 Q = q) (hq : q ≤ ell)
    (hell : ell ≤ Module.finrank F2 W)
    (hcodim : Module.finrank F2 W + w = Module.finrank F2 W') :
    ((2 : ℝ) ^ (w * (ell - q + 1)))⁻¹
      ≤ zoomProb ell Q W' (fun L => (L : Submodule F2 X) ≤ W) := by
  classical
  have hmem : ∀ L : Gr X ell,
      L ∈ zoom ell Q W ↔ L ∈ zoom ell Q W' ∧ (L : Submodule F2 X) ≤ W := by
    intro L
    rw [mem_zoom, mem_zoom]
    exact ⟨fun h => ⟨⟨h.1, le_trans h.2 hWW'⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [zoomProb_eq_card_div ell Q W' _ (zoom ell Q W) hmem]
  have hqW : q ≤ Module.finrank F2 W := le_trans hq hell
  rw [card_zoom_eq_grCard hQW hQ hq, card_zoom_eq_grCard (le_trans hQW hWW') hQ hq]
  have hApos : 0 < Grassmann.grCard (Module.finrank F2 W - q) (ell - q) :=
    Grassmann.grCard_pos (by omega)
  have hBpos : 0 < Grassmann.grCard (Module.finrank F2 W' - q) (ell - q) :=
    Grassmann.grCard_pos (by omega)
  have hkey : Grassmann.grCard (Module.finrank F2 W' - q) (ell - q)
      ≤ 2 ^ (w * (ell - q + 1)) * Grassmann.grCard (Module.finrank F2 W - q) (ell - q) := by
    have h := Grassmann.grCard_le_pow_mul_grCard_sub (ell - q) w (Module.finrank F2 W' - q)
      (by omega)
    rwa [show Module.finrank F2 W' - q - w = Module.finrank F2 W - q from by omega] at h
  have hAR : (0 : ℝ) < (Grassmann.grCard (Module.finrank F2 W - q) (ell - q) : ℝ) := by
    exact_mod_cast hApos
  have hBR : (0 : ℝ) < (Grassmann.grCard (Module.finrank F2 W' - q) (ell - q) : ℝ) := by
    exact_mod_cast hBpos
  have hkeyR : (Grassmann.grCard (Module.finrank F2 W' - q) (ell - q) : ℝ)
      ≤ 2 ^ (w * (ell - q + 1)) * (Grassmann.grCard (Module.finrank F2 W - q) (ell - q) : ℝ) := by
    exact_mod_cast hkey
  rw [le_div_iff₀ hBR]
  have hpow : (0 : ℝ) < 2 ^ (w * (ell - q + 1)) := by positivity
  rw [inv_mul_le_iff₀ hpow]
  linarith

/-- **The window fraction at §6.4.3's parameters**: `2^{-ℓ₁²}`, when `w ≤ q₀` and `q₀ + 1 ≤ ℓ₁`.
These give `w(ℓ₁-q+1) ≤ (ℓ₁-1)(ℓ₁+1) = ℓ₁² - 1`. -/
theorem two_rpow_neg_sq_le_zoomProb_le_window {X : Type*} [AddCommGroup X] [Module F2 X]
    [Finite X] [Module.Finite F2 X] {ell q₀ q w : ℕ} {Q W W' : Submodule F2 X}
    (hQW : Q ≤ W) (hWW' : W ≤ W') (hQ : Module.finrank F2 Q = q) (hq : q ≤ ell)
    (hell : ell ≤ Module.finrank F2 W)
    (hcodim : Module.finrank F2 W + w = Module.finrank F2 W')
    (hw : w ≤ q₀) (hqell : q₀ + 1 ≤ ell) :
    (2 : ℝ) ^ (-((ell : ℝ) ^ 2))
      ≤ zoomProb ell Q W' (fun L => (L : Submodule F2 X) ≤ W) := by
  refine le_trans ?_ (two_pow_inv_le_zoomProb_le_window hQW hWW' hQ hq hell hcodim)
  have hnat : w * (ell - q + 1) ≤ ell * ell := by
    have h1 : w ≤ ell - 1 := by omega
    have h2 : ell - q + 1 ≤ ell + 1 := by omega
    calc w * (ell - q + 1) ≤ (ell - 1) * (ell + 1) := Nat.mul_le_mul h1 h2
      _ ≤ ell * ell := by cases ell with
        | zero => simp
        | succ n => simp only [Nat.succ_sub_one]; nlinarith [Nat.zero_le n]
  have hcast : ((2 : ℝ) ^ (w * (ell - q + 1)))⁻¹
      = (2 : ℝ) ^ (-((w * (ell - q + 1) : ℕ) : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [hcast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have : ((w * (ell - q + 1) : ℕ) : ℝ) ≤ (ell : ℝ) * (ell : ℝ) := by exact_mod_cast hnat
  nlinarith

/-- **The zoom window factorises.**  Conditioning the uniform law on the `Q`-zoom of `W'` further
on `L ⊆ W` gives the uniform law on the `Q`-zoom of `W`. Step 2 of Lemma 6.51 uses this to write
`zoomProb ℓ₁ Q 𝒱(ℰ) (· ≤ W ∧ E)` as `frac · zoomProb ℓ₁ Q W E`. -/
theorem zoomProb_window_mul {X : Type*} [AddCommGroup X] [Module F2 X] [Finite X]
    [Module.Finite F2 X] {ell q : ℕ} {Q W W' : Submodule F2 X}
    (hQW : Q ≤ W) (hWW' : W ≤ W') (hQ : Module.finrank F2 Q = q) (hq : q ≤ ell)
    (hell : ell ≤ Module.finrank F2 W) (E : Gr X ell → Prop) :
    zoomProb ell Q W' (fun L => (L : Submodule F2 X) ≤ W ∧ E L)
      = zoomProb ell Q W' (fun L => (L : Submodule F2 X) ≤ W) * zoomProb ell Q W E := by
  classical
  have hmemW : ∀ L : Gr X ell,
      L ∈ zoom ell Q W ↔ L ∈ zoom ell Q W' ∧ (L : Submodule F2 X) ≤ W := by
    intro L
    rw [mem_zoom, mem_zoom]
    exact ⟨fun h => ⟨⟨h.1, le_trans h.2 hWW'⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have hmemBoth : ∀ L : Gr X ell,
      L ∈ (zoom ell Q W).filter E ↔ L ∈ zoom ell Q W' ∧ ((L : Submodule F2 X) ≤ W ∧ E L) := by
    intro L
    rw [Finset.mem_filter, hmemW]
    tauto
  have hmemE : ∀ L : Gr X ell,
      L ∈ (zoom ell Q W).filter E ↔ L ∈ zoom ell Q W ∧ E L := by
    intro L
    rw [Finset.mem_filter]
  rw [zoomProb_eq_card_div ell Q W' _ ((zoom ell Q W).filter E) hmemBoth,
    zoomProb_eq_card_div ell Q W' _ (zoom ell Q W) hmemW,
    zoomProb_eq_card_div ell Q W _ ((zoom ell Q W).filter E) hmemE]
  have hWpos : 0 < (zoom ell Q W).card := by
    rw [card_zoom_eq_grCard hQW hQ hq]
    exact Grassmann.grCard_pos (by omega)
  have hWR : ((zoom ell Q W).card : ℝ) ≠ 0 := by
    have : (0 : ℝ) < ((zoom ell Q W).card : ℝ) := by exact_mod_cast hWpos
    exact ne_of_gt this
  field_simp

/-- **The arithmetic of Step 2 of Lemma 6.51.**  If a numerator and a denominator are within an
additive error `ε` of `f·z` (from below) and of `f` (from above), where `0 ≤ z ≤ 1`, then their
ratio is at least `z/2`, provided `3ε ≤ f·z`. The constant `3` splits as `2ε` for the numerator's
error and `zε ≤ ε` for the denominator's. -/
theorem half_le_div_of_two_sided {f z ε num den : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hε : 0 ≤ ε)
    (hkey : 3 * ε ≤ f * z) (hnum : f * z - ε ≤ num) (hden : den ≤ f + ε) (hdenpos : 0 < den) :
    z / 2 ≤ num / den := by
  rw [le_div_iff₀ hdenpos]
  nlinarith

/-- **Definition 6.43, stated eventwise: the input that Lemma 6.51 takes from Corollary 6.44.**
For every event `E` on subspaces, the `D_in^+`-probability of `E(L)` given the Alice-packet `p`
and `Q` is within `t^{-1/8}` of the uniform probability of `E` on the `Q`-zoom of `𝒱(ℰ)`. There is
no `W` and no constant here: this is the total-variation bound of `IsSmooth` (in
`Hardness.FourToOne.Inner.Covering`),
`halfL1 (sigmaLaw μ (p ∧ Q)) (unifWindowLaw ℓ₁ Q 𝒱(ℰ)) ≤ t^{-1/8}`, written as a bound on each
event, which is valid because both sides are densities (`sum_sigmaLaw`, and the window is
nonempty).

The error is additive. A mass bound `2^{-ℓ₁²} ≤ P[L ⊆ W | ℰ,𝒰,Q]` alone would not suffice for
Step 2, since it says nothing about the law inside the window; and a multiplicative comparison
(`2^{-ℓ₁²}` times the uniform probability of each event) does not follow from `IsSmooth`, because
absorbing an additive error multiplicatively needs `(frac − 2^{-ℓ₁²})·zoomProb ℓ₁ Q W E ≥ t^{-1/8}`,
which fails when `zoomProb` is small, in particular when it is `0`.

The window fraction `zoomProb ℓ₁ Q 𝒱(ℰ) (· ≤ W) ≥ 2^{-ℓ₁²}` is proved separately by counting
(`two_rpow_neg_sq_le_zoomProb_le_window`). Step 2 combines the two through `dinCond_chain`: the
conditional agreement given `L ⊆ W` is `(frac·z ± ε)/(frac ± ε)` with `ε = t^{-1/8} ≤ ½·4^{-ℓ₁²}`
and `frac ≥ 2^{-ℓ₁²}`, so `ε/frac ≤ ½·2^{-ℓ₁²}`, small compared with `z ≥ exp(-q₀³)` because
`ℓ₁² ≫ q₀³`.

Corollary 6.44 (`prob_isSmooth_ge`) gives
`1 - t^{-1/8} ≤ dinCond μ (alicePacket3 · = p) (fun z => IsSmooth ℓ₁ μ p z.2.1)`, and
`IsSmooth.windowMass` turns `IsSmooth` into `WindowMass`; `prob_answerableBob_ge` combines them.
`WindowMass` is defined here, rather than beside `IsSmooth`, because
`Hardness.FourToOne.Inner.Covering` imports this module.

On a null conditioning the `dinCond` is `0`, and `WindowMass` then says that every uniform window
probability is at most `t^{-1/8}`, which is false for `E = ⊤` once `t > 1`. So `WindowMass` cannot
hold for a degenerate `(p, Q)`. -/
def WindowMass {H : Hypergraph3 V} {k t : ℕ} (ell₁ : ℕ) (μ : FDist (DinSample H k t))
    (p : AlicePacket3 H k t) (Q : Submodule (ZMod 2) (PacketVec V k t)) : Prop :=
  ∀ E : Submodule (ZMod 2) (PacketVec V k t) → Prop,
    |dinCond μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q) (fun z => E z.1.2.2)
        - zoomProb ell₁ Q (alicePacketSpace p)
            (fun L => E (L : Submodule F2 (PacketVec V k t)))|
      ≤ (t : ℝ) ^ (-(1 : ℝ) / 8)

/-- The lower half of `WindowMass`: the `D_in^+` conditional dominates the uniform window
probability up to `t^{-1/8}`.  This is the direction Step 2 uses for its numerator. -/
theorem WindowMass.le_dinCond {H : Hypergraph3 V} {k t : ℕ} {ell₁ : ℕ}
    {μ : FDist (DinSample H k t)} {p : AlicePacket3 H k t}
    {Q : Submodule (ZMod 2) (PacketVec V k t)} (h : WindowMass ell₁ μ p Q)
    (E : Submodule (ZMod 2) (PacketVec V k t) → Prop) :
    zoomProb ell₁ Q (alicePacketSpace p) (fun L => E (L : Submodule F2 (PacketVec V k t)))
        - (t : ℝ) ^ (-(1 : ℝ) / 8)
      ≤ dinCond μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q) (fun z => E z.1.2.2) := by
  have := abs_le.1 (h E)
  linarith [this.1, this.2]

/-- The upper half of `WindowMass`.  Step 2 uses it for its denominator, where the window mass has
to be bounded *above* so that dividing by it does not destroy the bound. -/
theorem WindowMass.dinCond_le {H : Hypergraph3 V} {k t : ℕ} {ell₁ : ℕ}
    {μ : FDist (DinSample H k t)} {p : AlicePacket3 H k t}
    {Q : Submodule (ZMod 2) (PacketVec V k t)} (h : WindowMass ell₁ μ p Q)
    (E : Submodule (ZMod 2) (PacketVec V k t) → Prop) :
    dinCond μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q) (fun z => E z.1.2.2)
      ≤ zoomProb ell₁ Q (alicePacketSpace p) (fun L => E (L : Submodule F2 (PacketVec V k t)))
        + (t : ℝ) ^ (-(1 : ℝ) / 8) := by
  have := abs_le.1 (h E)
  linarith [this.1, this.2]

/-- **Step 2 of Lemma 6.51, the smoothness half.**  Under `WindowMass`, the uniform window
probability `z = zoomProb ℓ₁ Q W E` is at most twice the `D_in^+` conditional probability of `E`
given `(ℰ, 𝒰, Q)` and the window event `L ⊆ W`, provided `hbudget : 3·t^{-1/8} ≤ frac·z`, where
`frac` is the window fraction.

The passage divides, via `dinCond_chain`, and `frac` appears in the denominator, so a
multiplicative comparison does not suffice. `frac` is bounded below by counting
(`two_rpow_neg_sq_le_zoomProb_le_window`, `2^{-ℓ₁²}`) while the smoothness error is
`t^{-1/8} ≤ ½·4^{-ℓ₁²}`, so `hbudget` holds at §6.4.3's parameters as soon as `z ≥ exp(-q₀³)`,
because `ℓ₁² ≫ q₀³`.

`hdenpos` (positive conditional window mass) also follows from `hbudget` and `WindowMass`, since
the denominator is at least `frac − t^{-1/8} > 0`; it is stated as a separate hypothesis. -/
theorem half_zoomProb_le_dinCond_window {H : Hypergraph3 V} {k t : ℕ} {ell₁ q : ℕ}
    {μ : FDist (DinSample H k t)} {p : AlicePacket3 H k t}
    {Q W : Submodule (ZMod 2) (PacketVec V k t)} (hsm : WindowMass ell₁ μ p Q)
    (hQW : Q ≤ W) (hWW' : W ≤ alicePacketSpace p)
    (hQ : Module.finrank F2 Q = q) (hq : q ≤ ell₁)
    (hell : ell₁ ≤ Module.finrank F2 W)
    (E : Submodule (ZMod 2) (PacketVec V k t) → Prop)
    (hbudget : 3 * (t : ℝ) ^ (-(1 : ℝ) / 8)
      ≤ zoomProb ell₁ Q (alicePacketSpace p)
            (fun L => (L : Submodule F2 (PacketVec V k t)) ≤ W)
          * zoomProb ell₁ Q W (fun L => E (L : Submodule F2 (PacketVec V k t))))
    (hdenpos : 0 < dinCond μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q)
        (fun z => z.1.2.2 ≤ W)) :
    zoomProb ell₁ Q W (fun L => E (L : Submodule F2 (PacketVec V k t))) / 2
      ≤ dinCond μ (fun z => (alicePacket3 z.1 = p ∧ z.2.1 = Q) ∧ z.1.2.2 ≤ W)
          (fun z => E z.1.2.2) := by
  classical
  set C : DinSample H k t → Prop := fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q with hC
  set f : ℝ := zoomProb ell₁ Q (alicePacketSpace p)
    (fun L => (L : Submodule F2 (PacketVec V k t)) ≤ W) with hf
  set z : ℝ := zoomProb ell₁ Q W (fun L => E (L : Submodule F2 (PacketVec V k t))) with hz
  set ε : ℝ := (t : ℝ) ^ (-(1 : ℝ) / 8) with hεdef
  set den : ℝ := dinCond μ C (fun z => z.1.2.2 ≤ W) with hden
  set num : ℝ := dinCond μ C (fun z => z.1.2.2 ≤ W ∧ E z.1.2.2) with hnum
  -- the chain rule turns the target into `num / den`
  have hchain : num = den * dinCond μ (fun z => C z ∧ z.1.2.2 ≤ W) (fun z => E z.1.2.2) :=
    dinCond_chain μ C (fun z => z.1.2.2 ≤ W) (fun z => E z.1.2.2)
  have htarget : dinCond μ (fun z => C z ∧ z.1.2.2 ≤ W) (fun z => E z.1.2.2) = num / den :=
    eq_div_of_mul_eq (ne_of_gt hdenpos) (by rw [hchain]; ring)
  rw [htarget]
  -- the two smoothness bounds, with the window factorisation on the numerator
  have hprod : zoomProb ell₁ Q (alicePacketSpace p)
      (fun L => (L : Submodule F2 (PacketVec V k t)) ≤ W
        ∧ E (L : Submodule F2 (PacketVec V k t))) = f * z :=
    zoomProb_window_mul hQW hWW' hQ hq hell _
  have hnumlow : f * z - ε ≤ num := by
    have h := hsm.le_dinCond (fun L => L ≤ W ∧ E L)
    rw [hprod] at h
    exact h
  have hdenhigh : den ≤ f + ε := hsm.dinCond_le (fun L => L ≤ W)
  refine half_le_div_of_two_sided (zoomProb_nonneg _ _ _ _) (zoomProb_le_one _ _ _ _) ?_
    hbudget hnumlow hdenhigh hdenpos
  rw [hεdef]
  positivity

/-- A positive window probability exhibits a window member. This derives the hypothesis
`hell : ell ≤ finrank W` of `half_zoomProb_le_dinCond_window` from Definition 6.47:
`AnswerableAlice` asserts `exp(-q₀³) ≤ zoomProb ℓ₁ Q W (…)`, and `zoomProb` is `0` on an empty
window. -/
theorem nonempty_grZoom_of_zoomProb_pos {X : Type*} [AddCommGroup X] [Module F2 X] [Finite X]
    [Module.Finite F2 X] {ell : ℕ} {Q W : Submodule F2 X} {E : Gr X ell → Prop}
    (h : 0 < zoomProb ell Q W E) : Nonempty (GrZoom X ell Q W) := by
  classical
  by_contra hne
  rw [zoomProb, unifProb, dif_neg hne] at h
  exact lt_irrefl 0 h

/-- `ell ≤ dim W` whenever the window has positive probability: the dimension hypothesis of
`half_zoomProb_le_dinCond_window`, read off Definition 6.47's conclusion. -/
theorem le_finrank_of_zoomProb_pos {X : Type*} [AddCommGroup X] [Module F2 X] [Finite X]
    [Module.Finite F2 X] {ell : ℕ} {Q W : Submodule F2 X} {E : Gr X ell → Prop}
    (h : 0 < zoomProb ell Q W E) : ell ≤ Module.finrank F2 W := by
  obtain ⟨L⟩ := nonempty_grZoom_of_zoomProb_pos h
  have hLW : (L.1 : Submodule F2 X) ≤ W := (mem_grZoom L).2
  have hrank : Module.finrank F2 (L.1 : Submodule F2 X) = ell := L.1.2
  rw [← hrank]
  exact Submodule.finrank_mono hLW

/-- **Definition 6.47's agreement event at a bare submodule**: `F[ℰ,𝒰,L] = f|_L` for a
submodule `L`, failing when the entry is `nil`. `AliceAgrees` is stated at a `Gr` vertex, while
`half_zoomProb_le_dinCond_window` is applied to `z.1.2.2`, the `L` of Notation 6.32, which carries
no `finrank` proof. The two are the same predicate, because `aliceRow` is `aliceSubRow` at the
underlying submodule (`aliceAgrees_iff_aliceSubAgrees`, proved by `Iff.rfl`). -/
def AliceSubAgrees {H : Hypergraph3 V} {k t : ℕ} (F : AliceTable3 H k t)
    (p : AlicePacket3 H k t) (f : PacketVec V k t →ₗ[ZMod 2] ZMod 2)
    (L : Submodule (ZMod 2) (PacketVec V k t)) : Prop :=
  ∃ g, aliceSubRow F p L = some g ∧ ∀ v : L, g v = f (v : PacketVec V k t)

theorem aliceAgrees_iff_aliceSubAgrees {H : Hypergraph3 V} {k t ell : ℕ}
    (F : AliceTable3 H k t) (p : AlicePacket3 H k t)
    (f : PacketVec V k t →ₗ[ZMod 2] ZMod 2) (L : Gr (PacketVec V k t) ell) :
    AliceAgrees F p f L ↔ AliceSubAgrees F p f (L : Submodule F2 (PacketVec V k t)) := Iff.rfl

/-- **Step 2 of Lemma 6.51 at §6.4.3's parameters, the Alice half.**  If `(ℰ, 𝒰, Q)` is
answerable (Definition 6.47), `WindowMass` holds and `q₀ + 1 ≤ ℓ₁`, then there are a zoom-out `W`
of codimension `q₀` in `𝒱(ℰ)` containing `Q` and a functional `f` such that the conditional window
mass `P[L ⊆ W | ℰ, 𝒰, Q]` is at least `2^{-ℓ₁²}/2` and
`P[F[ℰ,𝒰,L] = f|_L | ℰ, 𝒰, Q, L ⊆ W] ≥ exp(-q₀³)/2`.

The hypotheses of `half_zoomProb_le_dinCond_window` are derived from Definition 6.47:

* `hell : ℓ₁ ≤ dim W` is `le_finrank_of_zoomProb_pos`: the window of `AnswerableAlice` has
  positive probability, hence a member, hence dimension at least `ℓ₁`.
* `hbudget : 3·t^{-1/8} ≤ frac·z` is `Params67.three_t_rpow_le_two_rpow_mul_exp` combined with the
  lower bounds `frac ≥ 2^{-ℓ₁²}` (`two_rpow_neg_sq_le_zoomProb_le_window`) and `z ≥ exp(-q₀³)`
  (Definition 6.47).
* `hdenpos` follows from the window-mass bound, which comes from `WindowMass` and the counting
  bound. -/
theorem exp_neg_q₀_cubed_half_le_dinCond_aliceSubAgrees {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} {F : AliceTable3 H P.k P.t} {μ : FDist (DinSample H P.k P.t)}
    {p : AlicePacket3 H P.k P.t} {Q : Submodule (ZMod 2) (PacketVec V P.k P.t)}
    (hsm : WindowMass P.ell₁ μ p Q) (hans : AnswerableAlice P.ell₁ P.q₀ F p Q)
    (hqell : P.q₀ + 1 ≤ P.ell₁) :
    ∃ (W : Submodule (ZMod 2) (PacketVec V P.k P.t))
      (f : PacketVec V P.k P.t →ₗ[ZMod 2] ZMod 2),
      W ≤ alicePacketSpace p ∧ Q ≤ W ∧ relCodim (alicePacketSpace p) W = P.q₀ ∧
        (2 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) / 2
          ≤ dinCond μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q) (fun z => z.1.2.2 ≤ W) ∧
        Real.exp (-((P.q₀ : ℝ) ^ 3)) / 2
            ≤ dinCond μ (fun z => (alicePacket3 z.1 = p ∧ z.2.1 = Q) ∧ z.1.2.2 ≤ W)
                (fun z => AliceSubAgrees F p f z.1.2.2) := by
  classical
  obtain ⟨hQdim, W, hWle, hQW, hcodim, f, hagree⟩ := hans
  -- the window has a member, so `ℓ₁ ≤ dim W`
  have hexppos : (0 : ℝ) < Real.exp (-((P.q₀ : ℝ) ^ 3)) := Real.exp_pos _
  have hzpos : 0 < zoomProb P.ell₁ Q W (AliceAgrees F p f) := lt_of_lt_of_le hexppos hagree
  have hell : P.ell₁ ≤ Module.finrank F2 W := le_finrank_of_zoomProb_pos hzpos
  -- the codimension of `W` inside `𝒱(ℰ)`, as an equation between ranks
  have hmono : Module.finrank F2 W ≤ Module.finrank F2 (alicePacketSpace p) :=
    Submodule.finrank_mono hWle
  have hcodim' : Module.finrank F2 W + P.q₀ = Module.finrank F2 (alicePacketSpace p) := by
    have h : relCodim (alicePacketSpace p) W
        = Module.finrank F2 (alicePacketSpace p) - Module.finrank F2 W := rfl
    omega
  have hQdim' : Module.finrank F2 Q = P.q₀ := hQdim
  -- the window fraction is at least `2^{-ℓ₁²}`
  have hfrac : (2 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2))
      ≤ zoomProb P.ell₁ Q (alicePacketSpace p)
          (fun L => (L : Submodule F2 (PacketVec V P.k P.t)) ≤ W) :=
    two_rpow_neg_sq_le_zoomProb_le_window (q₀ := P.q₀) hQW hWle hQdim' (by omega) hell hcodim'
      (le_refl _) hqell
  have hx0 : 0 < (2 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hx1 : (2 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (sq_nonneg _))
  have h4 : (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) =
      ((2 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2))) ^ 2 := by
    conv_rhs => rw [pow_two]
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) * 2 = 4 by norm_num]
  have hdenlow : (2 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) / 2
      ≤ dinCond μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q) (fun z => z.1.2.2 ≤ W) := by
    have herr := Params67.t_rpow_le_half_four_rpow P
    have hden := hsm.le_dinCond (fun L => L ≤ W)
    nlinarith
  have hdenpos : 0 < dinCond μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q)
      (fun z => z.1.2.2 ≤ W) := lt_of_lt_of_le (by positivity) hdenlow
  refine ⟨W, f, hWle, hQW, hcodim, hdenlow, ?_⟩
  -- and the agreement fraction inside it is at least `exp(-q₀³)`
  have hz : Real.exp (-((P.q₀ : ℝ) ^ 3))
      ≤ zoomProb P.ell₁ Q W
          (fun L => AliceSubAgrees F p f (L : Submodule F2 (PacketVec V P.k P.t))) := hagree
  have hbudget : 3 * (P.t : ℝ) ^ (-(1 : ℝ) / 8)
      ≤ zoomProb P.ell₁ Q (alicePacketSpace p)
            (fun L => (L : Submodule F2 (PacketVec V P.k P.t)) ≤ W)
          * zoomProb P.ell₁ Q W
            (fun L => AliceSubAgrees F p f (L : Submodule F2 (PacketVec V P.k P.t))) := by
    refine le_trans (Params67.three_t_rpow_le_two_rpow_mul_exp P) ?_
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) := Real.rpow_nonneg (by norm_num) _
    exact mul_le_mul hfrac hz hexppos.le (zoomProb_nonneg _ _ _ _)
  have hmain := half_zoomProb_le_dinCond_window (ell₁ := P.ell₁) (q := P.q₀) hsm hQW hWle
    hQdim' (by omega) hell (fun L => AliceSubAgrees F p f L) hbudget hdenpos
  exact le_trans (by linarith [hz]) hmain

/-! ### Lemma 6.51, step by step

The printed proof is three steps: transference (Definition 6.50) carries Alice's agreement to
Bob's table, the window-mass bound turns the uniform zoom probability of Definition 6.47 into a
`D_in^+` conditional, and Lemma 6.25 extends the agreement from `L` to a zoom-out.  They are
stated separately here and combined below. -/

/-- **Step 1 of Lemma 6.51, pointwise.**  On a sample where the verifier's event `Vrf_{F,G}`
holds and Alice's entry `F[ℰ,𝒰,L]` agrees with `f` on `L`, Bob's answer `G[ℰ',𝒰',L']` is non-`nil`
and agrees with `f` on `L` (`BobRestrAgrees`): the check says that Bob's answer restricted to `L`
is Alice's answer.

There is no loss in this step.  The factor `2^{-q₀}` of Definition 6.50 enters in the averaging,
`dinProb_vrf3_and_aliceQ_ge`. -/
theorem bobRestrAgrees_of_vrf3Event {H : Hypergraph3 V} {k t : ℕ}
    {F : AliceTable3 H k t} {G : BobTable3 V k t} {z : DinSample H k t}
    {f : PacketVec V k t →ₗ[ZMod 2] ZMod 2}
    (hv : Vrf3Event F G z)
    (hA : ∃ g, F z.1 = some g ∧ ∀ v : z.1.2.2, g v = f (v : PacketVec V k t)) :
    BobRestrAgrees G z.2.2 z.1.2.2 f := by
  obtain ⟨hLL', hmap, -⟩ := hv
  obtain ⟨g, hFg, hgf⟩ := hA
  rw [hFg] at hmap
  obtain ⟨g', hGg', hg'⟩ : ∃ g', G z.2.2 = some g' ∧ g'.comp (Submodule.inclusion hLL') = g := by
    cases hG : G z.2.2 with
    | none => rw [hG] at hmap; exact absurd hmap (by simp)
    | some g' =>
        refine ⟨g', rfl, ?_⟩
        rw [hG] at hmap
        simpa using hmap
  refine ⟨g', hGg', fun v hvL' hvL => ?_⟩
  have h1 := congrArg (fun φ : ↥z.1.2.2 →ₗ[ZMod 2] ZMod 2 => φ ⟨v, hvL⟩) hg'
  have h2 : g' ⟨v, hvL'⟩ = g ⟨v, hvL⟩ := h1
  rw [h2]
  exact hgf ⟨v, hvL⟩

/-- `AliceQAgrees F f y`: Alice's table has a non-`nil` entry at the unfolded Alice question
`y = (ℰ,𝒰,L)`, and that entry is `f|_L`.  This is the index that `Vrf3Event` compares, and so the
index of Definition 6.50.

`AliceAgrees` and `AliceSubAgrees` read the same unfolded entry through a fixed Alice packet,
indexed by a Grassmann point and by a subspace respectively. -/
def AliceQAgrees {H : Hypergraph3 V} {k t : ℕ} (F : AliceTable3 H k t)
    (f : PacketVec V k t →ₗ[ZMod 2] ZMod 2) (y : AliceQ3 H k t) : Prop :=
  ∃ g, F y = some g ∧ ∀ v : y.2.2, g v = f (v : PacketVec V k t)

theorem AliceQAgrees.ne_none {H : Hypergraph3 V} {k t : ℕ} {F : AliceTable3 H k t}
    {f : PacketVec V k t →ₗ[ZMod 2] ZMod 2} {y : AliceQ3 H k t} (h : AliceQAgrees F f y) :
    F y ≠ none := by
  obtain ⟨g, hg, -⟩ := h
  rw [hg]
  simp

/-- **Step 1 of Lemma 6.51, the averaging.**  If `F` and `G` are `η`-transferable
(Definition 6.50) and `A` is an event on Alice questions on which `F` is non-`nil`, then

  `η · P[A(y)] ≤ P[A(y) ∧ Vrf]`.

The proof decomposes `dinProb` along `z ↦ z.1` and applies `η ≤ vrf3AliceQ` on each fibre that
`A` keeps.

The event must be a function of the Alice question `y`.  The Alice-packet event
`alicePacket3 z.1 = p` and the window event `z.1.2.2 ≤ W` are; the zoom-in event `z.2.1 = Q` is
not, since `Q = σ(𝒜_{[q₀]})` depends on the advice and not only on Alice's question.  Conditioning
on `Q` is handled by the hidden-prefix factorization below (`Hardness/FourToOne/ERRATA.md` E95). -/
theorem dinProb_vrf3_and_aliceQ_ge {H : Hypergraph3 V} {k t : ℕ} (μ : FDist (DinSample H k t))
    (F : AliceTable3 H k t) (G : BobTable3 V k t) {η : ℝ} (htr : Transferable3 μ F G η)
    (A : AliceQ3 H k t → Prop) (hA : ∀ y, A y → F y ≠ none) :
    η * dinProb μ (fun z => A z.1) ≤ dinProb μ (fun z => A z.1 ∧ Vrf3Event F G z) := by
  classical
  have h1 := dinProb_fiberwise_filter μ (fun _ : DinSample H k t => True) (fun z => z.1) A
  have h2 := dinProb_fiberwise_filter μ (Vrf3Event F G) (fun z => z.1) A
  have hL : dinProb μ (fun z => A z.1)
      = ∑ y ∈ Finset.univ.filter A, dinProb μ (fun z => z.1 = y) := by
    rw [dinProb_congr μ (E := fun z => A z.1) (F := fun z => True ∧ A z.1) (fun z => by tauto),
      ← h1]
    exact Finset.sum_congr rfl fun y _ => dinProb_congr μ fun z => by tauto
  have hR : dinProb μ (fun z => A z.1 ∧ Vrf3Event F G z)
      = ∑ y ∈ Finset.univ.filter A, dinProb μ (fun z => z.1 = y ∧ Vrf3Event F G z) := by
    rw [dinProb_congr μ (E := fun z => A z.1 ∧ Vrf3Event F G z)
        (F := fun z => Vrf3Event F G z ∧ A z.1) (fun z => by tauto), ← h2]
    exact Finset.sum_congr rfl fun y _ => dinProb_congr μ fun z => by tauto
  rw [hL, hR, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  have hyA : A y := (Finset.mem_filter.1 hy).2
  exact ProbAux.mul_prob_le_of_le_cond μ (htr.1 y (hA y hyA))

/-- **Step 1 of Lemma 6.51, in probability form.**  If `F` and `G` are `η`-transferable and `F`
agrees with `f` on `L` at every Alice question in `A`, then
`η · P[A] ≤ P[A ∧ G[ℰ',𝒰',L'] agrees with f on L]`.  This combines `dinProb_vrf3_and_aliceQ_ge`
with `bobRestrAgrees_of_vrf3Event`; Bob's agreement is with the same functional `f`. -/
theorem dinProb_bobRestrAgrees_ge {H : Hypergraph3 V} {k t : ℕ} (μ : FDist (DinSample H k t))
    (F : AliceTable3 H k t) (G : BobTable3 V k t) {η : ℝ} (htr : Transferable3 μ F G η)
    (f : PacketVec V k t →ₗ[ZMod 2] ZMod 2) (A : AliceQ3 H k t → Prop)
    (hA : ∀ y, A y → AliceQAgrees F f y) :
    η * dinProb μ (fun z => A z.1)
      ≤ dinProb μ (fun z => A z.1 ∧ BobRestrAgrees G z.2.2 z.1.2.2 f) := by
  refine le_trans (dinProb_vrf3_and_aliceQ_ge μ F G htr A fun y hy => (hA y hy).ne_none) ?_
  exact ProbAux.prob_mono μ fun z hz =>
    ⟨hz.1, bobRestrAgrees_of_vrf3Event hz.2 (hA z.1 hz.1)⟩

/-- **Step 1 of Lemma 6.51, in conditional form.**  For events `C` and `A` on Alice questions
such that `F` agrees with `f` on `L` wherever both hold,
`η · P[A | C] ≤ P[G[ℰ',𝒰',L'] agrees with f on L | C]`.  The conditioning `C` must be a function of
the Alice question: Definition 6.49's `ℰ, 𝒰` and `L ⊆ W` are, its `Q` is not. -/
theorem dinCond_bobRestrAgrees_ge {H : Hypergraph3 V} {k t : ℕ} (μ : FDist (DinSample H k t))
    (F : AliceTable3 H k t) (G : BobTable3 V k t) {η : ℝ} (htr : Transferable3 μ F G η)
    (f : PacketVec V k t →ₗ[ZMod 2] ZMod 2) (C A : AliceQ3 H k t → Prop)
    (hA : ∀ y, C y → A y → AliceQAgrees F f y) :
    η * dinCond μ (fun z => C z.1) (fun z => A z.1)
      ≤ dinCond μ (fun z => C z.1) (fun z => BobRestrAgrees G z.2.2 z.1.2.2 f) := by
  classical
  have hstep := dinProb_bobRestrAgrees_ge μ F G htr f (fun y => C y ∧ A y)
    (fun y hy => hA y hy.1 hy.2)
  have hmono : dinProb μ (fun z => (C z.1 ∧ A z.1) ∧ BobRestrAgrees G z.2.2 z.1.2.2 f)
      ≤ dinProb μ (fun z => C z.1 ∧ BobRestrAgrees G z.2.2 z.1.2.2 f) :=
    ProbAux.prob_mono μ fun z hz => ⟨hz.1.1, hz.2⟩
  have hnum : η * dinProb μ (fun z => C z.1 ∧ A z.1)
      ≤ dinProb μ (fun z => C z.1 ∧ BobRestrAgrees G z.2.2 z.1.2.2 f) := le_trans hstep hmono
  unfold dinCond
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right hnum (dinProb_nonneg _ _)

/-- `dinCond_bobRestrAgrees_ge` with `A` the agreement event of the unfolded table: for every
event `C` on Alice questions, `η · P[F agrees with f on L | C] ≤ P[G agrees with f on L | C]`. -/
theorem dinCond_bobRestrAgrees_ge_row {H : Hypergraph3 V} {k t : ℕ} (μ : FDist (DinSample H k t))
    (F : AliceTable3 H k t) (G : BobTable3 V k t) {η : ℝ}
    (htr : Transferable3 μ F G η)
    (f : PacketVec V k t →ₗ[ZMod 2] ZMod 2) (C : AliceQ3 H k t → Prop) :
    η * dinCond μ (fun z => C z.1) (fun z => AliceSubAgrees F (alicePacket3 z.1) f z.1.2.2)
      ≤ dinCond μ (fun z => C z.1) (fun z => BobRestrAgrees G z.2.2 z.1.2.2 f) :=
  dinCond_bobRestrAgrees_ge μ F G htr f C
    (fun y => AliceSubAgrees F (alicePacket3 y) f y.2.2) (fun _ _ h => h)

/-! ### Transference through a hidden-variable kernel

The printed Step 1 of Lemma 6.51 applies Definition 6.50 under a conditioning that contains
`{Q = Q_*}`, which Definition 6.50 alone does not justify (`Hardness/FourToOne/ERRATA.md` E95).
The step holds because of a property of the sampler: conditionally on Alice's question `Y`, the
hidden zoom-in `Q` is independent of Bob's question `X`.  Then conditioning on `{Q = Q_*}` does not
change the verification probability inside a `Y`-fibre, and the averaging of
`dinProb_vrf3_and_aliceQ_ge` goes through.

This section states the factorization (`HiddenKernelFactors`) and the resulting inequality
(`mul_dinProb_le_of_hiddenKernel`) for an arbitrary finite joint law.  The inequality is stated
without division: `dinCond` is a total ratio, equal to `0` on a null conditioning, so a conditional
inequality would hold trivially there.

The statistic `W` is the pair `(Y, X)`, `yOf` forgets `X`, and `Qv` is the hidden variable.  The
verifier's event `Vr` must be a function of `W` (it reads both questions and nothing else), and the
averaged event must be a function of `Y` (Alice's table entry, her packet and her window). -/

section HiddenKernel

variable {Ω : Type*} [Fintype Ω] {β : Type*} [Fintype β] {Y : Type*} [Fintype Y] {κ : Type*}

/-- **Conditional independence of a hidden variable, abstractly.**  The joint law of `(W, Qv)`
factors as `ν(w) · K(yOf w, q)`: the hidden variable `Qv` has a conditional law depending on `W`
only through `yOf W`.  `K` is required nonnegative; it is a probability kernel in the applications,
but nothing below needs it to sum to `1`. -/
def HiddenKernelFactors (μ : FDist Ω) (W : Ω → β) (Qv : Ω → κ) (yOf : β → Y)
    (K : Y → κ → ℝ) : Prop :=
  (∀ y q, 0 ≤ K y q) ∧
    ∀ (w : β) (q : κ),
      dinProb μ (fun z => W z = w ∧ Qv z = q)
        = dinProb μ (fun z => W z = w) * K (yOf w) q

/-- If every point of the event `P` on `W` lies over the same `y`, then
`P[P(W) ∧ Qv = q] = K(y,q) · P[P(W)]`: the factorization extends from single `W`-fibres to unions
of fibres over one `y`.  The event `P` may also constrain Bob's question; this is the form used in
`mul_dinProb_le_of_hiddenKernel`. -/
theorem dinProb_and_eq_of_hiddenKernel {μ : FDist Ω} {W : Ω → β} {Qv : Ω → κ} {yOf : β → Y}
    {K : Y → κ → ℝ} (h : HiddenKernelFactors μ W Qv yOf K) (P : β → Prop) (y : Y)
    (hP : ∀ w, P w → yOf w = y) (q : κ) :
    dinProb μ (fun z => P (W z) ∧ Qv z = q) = K y q * dinProb μ (fun z => P (W z)) := by
  classical
  have hsplit := dinProb_fiberwise_filter μ (fun z => Qv z = q) W P
  have hmarg := dinProb_fiberwise_filter μ (fun _ : Ω => True) W P
  have hterm : ∀ w ∈ Finset.univ.filter P,
      dinProb μ (fun z => (fun z => Qv z = q) z ∧ W z = w)
        = K y q * dinProb μ (fun z => (fun _ : Ω => True) z ∧ W z = w) := by
    intro w hw
    have hPw : P w := (Finset.mem_filter.1 hw).2
    have h1 : dinProb μ (fun z => Qv z = q ∧ W z = w)
        = dinProb μ (fun z => W z = w ∧ Qv z = q) := dinProb_congr μ fun z => by tauto
    have h2 : dinProb μ (fun z => True ∧ W z = w) = dinProb μ (fun z => W z = w) :=
      dinProb_congr μ fun z => by tauto
    rw [h1, h2, h.2 w q, hP w hPw]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hmarg] at hsplit
  have hL : dinProb μ (fun z => P (W z) ∧ Qv z = q)
      = dinProb μ (fun z => (fun z => Qv z = q) z ∧ P (W z)) :=
    dinProb_congr μ fun z => by tauto
  have hR : dinProb μ (fun z => (fun _ : Ω => True) z ∧ P (W z))
      = dinProb μ (fun z => P (W z)) := dinProb_congr μ fun z => by tauto
  rw [hL, ← hsplit, hR]

/-- **The division-free transfer inequality.**  Suppose the joint law factors through a kernel
depending only on `y` (`HiddenKernelFactors`), the event `Vr` is a function of `W`, and
`η · P[yOf W = y] ≤ P[yOf W = y ∧ Vr]` for every `y` satisfying `A`.  Then for every value `q` of
the hidden variable

  `η · P[A ∧ Qv = q] ≤ P[A ∧ Qv = q ∧ Vr]`.

This does not follow from the fibrewise bound alone (`Hardness/FourToOne/ERRATA.md` E95); the
factorization `h` is the hypothesis added to the printed step.  `Qv` need not be a function of
`W`, and in the application it is not: the zoom-in `Q` is not a function of the questions. -/
theorem mul_dinProb_le_of_hiddenKernel {μ : FDist Ω} {W : Ω → β} {Qv : Ω → κ} {yOf : β → Y}
    {K : Y → κ → ℝ} (h : HiddenKernelFactors μ W Qv yOf K) {Vr : Ω → Prop}
    (hVr : ∀ z z', W z = W z' → (Vr z ↔ Vr z')) (A : Y → Prop) {η : ℝ} (q : κ)
    (htr : ∀ y, A y → η * dinProb μ (fun z => yOf (W z) = y)
        ≤ dinProb μ (fun z => yOf (W z) = y ∧ Vr z)) :
    η * dinProb μ (fun z => A (yOf (W z)) ∧ Qv z = q)
      ≤ dinProb μ (fun z => A (yOf (W z)) ∧ Qv z = q ∧ Vr z) := by
  classical
  -- `Vr` read as an event of `W`
  set Vw : β → Prop := fun w => ∃ z, W z = w ∧ Vr z with hVwdef
  have hVw : ∀ z, Vr z ↔ Vw (W z) := by
    intro z
    refine ⟨fun hz => ⟨z, rfl, hz⟩, ?_⟩
    rintro ⟨z', hz', hVr'⟩
    exact (hVr z' z hz').1 hVr'
  -- fibre decompositions of the two sides along `y`
  have hL := dinProb_fiberwise_filter μ (fun z => Qv z = q) (fun z => yOf (W z)) A
  have hR := dinProb_fiberwise_filter μ (fun z => Qv z = q ∧ Vr z) (fun z => yOf (W z)) A
  have hLeq : dinProb μ (fun z => A (yOf (W z)) ∧ Qv z = q)
      = ∑ y ∈ Finset.univ.filter A,
          dinProb μ (fun z => (fun z => Qv z = q) z ∧ yOf (W z) = y) := by
    rw [hL]
    exact dinProb_congr μ fun z => by tauto
  have hReq : dinProb μ (fun z => A (yOf (W z)) ∧ Qv z = q ∧ Vr z)
      = ∑ y ∈ Finset.univ.filter A,
          dinProb μ (fun z => (fun z => Qv z = q ∧ Vr z) z ∧ yOf (W z) = y) := by
    rw [hR]
    exact dinProb_congr μ fun z => by tauto
  rw [hLeq, hReq, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  have hAy : A y := (Finset.mem_filter.1 hy).2
  -- the two kernel identities at this fibre
  have hnum : dinProb μ (fun z => (fun z => Qv z = q) z ∧ yOf (W z) = y)
      = K y q * dinProb μ (fun z => yOf (W z) = y) := by
    have h1 : dinProb μ (fun z => (fun z => Qv z = q) z ∧ yOf (W z) = y)
        = dinProb μ (fun z => (fun w => yOf w = y) (W z) ∧ Qv z = q) :=
      dinProb_congr μ fun z => by tauto
    rw [h1, dinProb_and_eq_of_hiddenKernel h (fun w => yOf w = y) y (fun _ hw => hw) q]
  have hden : dinProb μ (fun z => (fun z => Qv z = q ∧ Vr z) z ∧ yOf (W z) = y)
      = K y q * dinProb μ (fun z => yOf (W z) = y ∧ Vr z) := by
    have h1 : dinProb μ (fun z => (fun z => Qv z = q ∧ Vr z) z ∧ yOf (W z) = y)
        = dinProb μ (fun z => (fun w => yOf w = y ∧ Vw w) (W z) ∧ Qv z = q) :=
      dinProb_congr μ fun z => by
        constructor
        · rintro ⟨⟨hq, hv⟩, hyy⟩; exact ⟨⟨hyy, (hVw z).1 hv⟩, hq⟩
        · rintro ⟨⟨hyy, hv⟩, hq⟩; exact ⟨⟨hq, (hVw z).2 hv⟩, hyy⟩
    have h2 : dinProb μ (fun z => (fun w => yOf w = y ∧ Vw w) (W z))
        = dinProb μ (fun z => yOf (W z) = y ∧ Vr z) :=
      dinProb_congr μ fun z => by
        constructor
        · rintro ⟨hyy, hv⟩; exact ⟨hyy, (hVw z).2 hv⟩
        · rintro ⟨hyy, hv⟩; exact ⟨hyy, (hVw z).1 hv⟩
    rw [h1, dinProb_and_eq_of_hiddenKernel h (fun w => yOf w = y ∧ Vw w) y
      (fun _ hw => hw.1) q, h2]
  rw [hnum, hden, ← mul_assoc, mul_comm η (K y q), mul_assoc]
  exact mul_le_mul_of_nonneg_left (htr y hAy) (h.1 y q)

end HiddenKernel

/-! ### The hidden-prefix conditional independence of `D_in^+` -/

/-- **Hidden-prefix independence**: under `μ`, the zoom-in `Q = z.2.1` is conditionally
independent of Bob's question `X = (ℰ',𝒰',L')` given the unfolded Alice question `Y = (ℰ,𝒰,L)`,
in the form

  `P[Y = y ∧ X = x ∧ Q = Q_*] = P[Y = y ∧ X = x] · P[Q = Q_* | Y = y]`.

The conditional law of `Q` given `Y` is written as a `dinCond`; on a null fibre `P[Y = y] = 0` the
factor `P[Y = y ∧ X = x]` vanishes as well.  Summing over `x` gives `P[Y = y ∧ Q = Q_*]` on both
sides.

The law `D_in^+` satisfies this when `q₀ ≤ ℓ₁` (`dInPlus_hiddenPrefix_factorization`).  The
condition is needed: at `q₀ = ℓ₁ + 1` the zoom-in is `Q = L'`, a component of Bob's question, and
the independence fails; the change-of-basis group `GL(U_{ℓ₁})` used in the proof randomizes
`U_{q₀}` only when `U_{q₀} ⊆ U_{ℓ₁}`. -/
def HiddenPrefixIndep {H : Hypergraph3 V} {k t : ℕ} (μ : FDist (DinSample H k t)) : Prop :=
  ∀ (y : AliceQ3 H k t) (x : BobQ3 V k t) (Qst : Submodule (ZMod 2) (PacketVec V k t)),
    dinProb μ (fun z => (z.1, z.2.2) = (y, x) ∧ z.2.1 = Qst)
      = dinProb μ (fun z => (z.1, z.2.2) = (y, x))
          * dinCond μ (fun z => z.1 = y) (fun z => z.2.1 = Qst)

/-- `HiddenPrefixIndep` is `HiddenKernelFactors` for the statistic `(Y, X)`, with kernel
`K(y, Q_*) = P[Q = Q_* | Y = y]` read off the law itself; its nonnegativity is `dinCond_nonneg`. -/
theorem hiddenKernelFactors_of_hiddenPrefixIndep {H : Hypergraph3 V} {k t : ℕ}
    {μ : FDist (DinSample H k t)} (h : HiddenPrefixIndep μ) :
    HiddenKernelFactors μ (fun z => (z.1, z.2.2)) (fun z => z.2.1) Prod.fst
      (fun y Qst => dinCond μ (fun z => z.1 = y) (fun z => z.2.1 = Qst)) := by
  refine ⟨fun y Qst => dinCond_nonneg _ _ _, fun w Qst => ?_⟩
  exact h w.1 w.2 Qst

/-- **The hidden zoom-in does not move the verifier's event.**  `Vrf_{F,G}` is a function of the
question pair `(y, x)` — Notation 6.36 defines it on the six-tuple, with `Q` not an argument — so
it is `W`-measurable in the sense `mul_dinProb_le_of_hiddenKernel` requires. -/
theorem vrf3Event_congr_questions {H : Hypergraph3 V} {k t : ℕ} (F : AliceTable3 H k t)
    (G : BobTable3 V k t) {z z' : DinSample H k t} (h : (z.1, z.2.2) = (z'.1, z'.2.2)) :
    Vrf3Event F G z ↔ Vrf3Event F G z' := by
  rw [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  unfold Vrf3Event
  rw [h1, h2]

/-- Any law whose zoom-in is almost surely equal to a fixed `Q₀` satisfies `HiddenPrefixIndep`,
so the hypothesis of `dinCond_bobRestrAgrees_ge_of_hiddenPrefix` is satisfiable.  The law
`D_in^+`, whose zoom-in is far from constant, satisfies it by
`dInPlus_hiddenPrefix_factorization`. -/
theorem hiddenPrefixIndep_of_ae_const {H : Hypergraph3 V} {k t : ℕ}
    (μ : FDist (DinSample H k t)) (Q₀ : Submodule (ZMod 2) (PacketVec V k t))
    (hQ : ∀ z, μ.p z ≠ 0 → z.2.1 = Q₀) : HiddenPrefixIndep μ := by
  classical
  intro y x Qst
  by_cases hQst : Qst = Q₀
  · subst hQst
    have e1 : dinProb μ (fun z => (z.1, z.2.2) = (y, x) ∧ z.2.1 = Qst)
        = dinProb μ (fun z => (z.1, z.2.2) = (y, x)) :=
      dinProb_congr_support μ fun z hz => ⟨fun h => h.1, fun h => ⟨h, hQ z hz⟩⟩
    have e3 : dinProb μ (fun z => z.1 = y ∧ z.2.1 = Qst) = dinProb μ (fun z => z.1 = y) :=
      dinProb_congr_support μ fun z hz => ⟨fun h => h.1, fun h => ⟨h, hQ z hz⟩⟩
    have hle : dinProb μ (fun z => (z.1, z.2.2) = (y, x)) ≤ dinProb μ (fun z => z.1 = y) := by
      refine dinProb_mono μ fun z hz => ?_
      rw [Prod.mk.injEq] at hz
      exact hz.1
    rcases eq_or_lt_of_le (dinProb_nonneg μ fun z => z.1 = y) with h0 | h0
    · have hz : dinProb μ (fun z => (z.1, z.2.2) = (y, x)) = 0 :=
        le_antisymm (by rw [← h0] at hle; exact hle) (dinProb_nonneg _ _)
      rw [e1, hz, zero_mul]
    · have hone : dinCond μ (fun z => z.1 = y) (fun z => z.2.1 = Qst) = 1 := by
        unfold dinCond
        rw [e3]
        exact div_self (ne_of_gt h0)
      rw [e1, hone, mul_one]
  · have z1 : dinProb μ (fun z => (z.1, z.2.2) = (y, x) ∧ z.2.1 = Qst) = 0 := by
      rw [dinProb_eq_sum]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : μ.p z = 0
      · simp [hz]
      · rw [if_neg]
        rintro ⟨-, h2⟩
        exact hQst (h2 ▸ hQ z hz)
    have z2 : dinCond μ (fun z => z.1 = y) (fun z => z.2.1 = Qst) = 0 := by
      unfold dinCond
      have : dinProb μ (fun z => z.1 = y ∧ z.2.1 = Qst) = 0 := by
        rw [dinProb_eq_sum]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hz : μ.p z = 0
        · simp [hz]
        · rw [if_neg]
          rintro ⟨-, h2⟩
          exact hQst (h2 ▸ hQ z hz)
      rw [this, zero_div]
    rw [z1, z2, mul_zero]

/-- Double counting over legal advice and automorphisms of `U`, for parameter subspaces
`S ≤ U ≤ V`: the number of legal advice sequences `A` with `Mspan A U = L`, `Mspan A V = K` and
`Mspan A S = Q`, times `|GL(U)|`, equals the number with `Mspan A U = L` and `Mspan A V = K`, times
the number of `h ∈ GL(U)` with `t₀(h(S)) = Q`, where `t₀` is any linear map on `U` with range `L`.

So, given `Mspan A U = L` and `Mspan A V = K`, the count of advice with `Mspan A S = Q` depends only
on `L`.  This includes advice whose span `L` has deficient rank. -/
theorem card_advice_prefix_joint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t d s : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι)
    (S U V : Submodule (ZMod 2) (F2Vec (Fin d))) (hSU : S ≤ U) (hUV : U ≤ V)
    (L K Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (t0 : U →ₗ[ZMod 2] F2Vec (Fin t × ι × ι)) (ht0 : LinearMap.range t0 = L)
    [Fintype (U ≃ₗ[ZMod 2] U)] :
    ((adviceFinset (ℓ := d) (q := advLength d s) J Es).filter fun A =>
      Mspan J s A U = L ∧ Mspan J s A V = K ∧ Mspan J s A S = Q).card
        * Fintype.card (U ≃ₗ[ZMod 2] U)
      = ((adviceFinset (ℓ := d) (q := advLength d s) J Es).filter fun A =>
          Mspan J s A U = L ∧ Mspan J s A V = K).card
        * (Finset.univ.filter fun h : U ≃ₗ[ZMod 2] U =>
          (S.comap U.subtype).map (t0.comp h.toLinearMap) = Q).card := by
  classical
  let G (h : U ≃ₗ[ZMod 2] U) :=
    (exists_prefixPreserving_extension U h).choose
  have heval (h : U ≃ₗ[ZMod 2] U) (u : U) : G h u = (h u : F2Vec (Fin d)) :=
    (exists_prefixPreserving_extension U h).choose_spec.1 u
  have hpres (h : U ≃ₗ[ZMod 2] U) (W : Submodule (ZMod 2) (F2Vec (Fin d)))
      (hUW : U ≤ W) : W.map (G h).toLinearMap = W :=
    (exists_prefixPreserving_extension U h).choose_spec.2 W hUW
  have hfixU (A : MixedAdvice ι t d (advLength d s)) (h : U ≃ₗ[ZMod 2] U) :
      Mspan J s (reparamAdvice s (G h) A) U = Mspan J s A U := by
    rw [Mspan_reparamAdvice, hpres h U le_rfl]
  have hfixV (A : MixedAdvice ι t d (advLength d s)) (h : U ≃ₗ[ZMod 2] U) :
      Mspan J s (reparamAdvice s (G h) A) V = Mspan J s A V := by
    rw [Mspan_reparamAdvice, hpres h V hUV]
  have himage (A : MixedAdvice ι t d (advLength d s)) (h : U ≃ₗ[ZMod 2] U) :
      Mspan J s (reparamAdvice s (G h) A) S =
        (S.comap U.subtype).map ((mvecLin J s A).domRestrict U |>.comp h.toLinearMap) := by
    rw [Mspan_reparamAdvice, Mspan]
    have hsmap : (S.comap U.subtype).map U.subtype = S := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr hSU]
    conv_lhs => rw [← hsmap, ← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    intro u
    exact congrArg (mvecLin J s A) (heval h u)
  have hcount (A : MixedAdvice ι t d (advLength d s)) (hAL : Mspan J s A U = L) :
      (Finset.univ.filter fun h : U ≃ₗ[ZMod 2] U =>
        Mspan J s (reparamAdvice s (G h) A) S = Q).card
        = (Finset.univ.filter fun h : U ≃ₗ[ZMod 2] U =>
          (S.comap U.subtype).map (t0.comp h.toLinearMap) = Q).card := by
    simp_rw [himage]
    apply card_image_eq_of_range_eq
    rw [LinearMap.range_domRestrict, ht0]
    exact hAL
  have hinv (h : U ≃ₗ[ZMod 2] U) :
      ((adviceFinset (ℓ := d) (q := advLength d s) J Es).filter fun A =>
        Mspan J s A U = L ∧ Mspan J s A V = K ∧
          Mspan J s (reparamAdvice s (G h) A) S = Q).card
        = ((adviceFinset (ℓ := d) (q := advLength d s) J Es).filter fun A =>
          Mspan J s A U = L ∧ Mspan J s A V = K ∧ Mspan J s A S = Q).card := by
    have hi := card_filter_adviceFinset_reparam (s := s) J Es (G h)
      (fun A => Mspan J s A U = L ∧ Mspan J s A V = K ∧ Mspan J s A S = Q)
    simp_rw [hfixU, hfixV] at hi
    convert hi using 1 <;> congr 1 <;> ext A <;> simp only [Finset.mem_filter]
  calc
    _ = ∑ h : U ≃ₗ[ZMod 2] U,
        ((adviceFinset (ℓ := d) (q := advLength d s) J Es).filter fun A =>
          Mspan J s A U = L ∧ Mspan J s A V = K ∧ Mspan J s A S = Q).card := by
      simp [mul_comm]
    _ = ∑ h : U ≃ₗ[ZMod 2] U,
        ((adviceFinset (ℓ := d) (q := advLength d s) J Es).filter fun A =>
          Mspan J s A U = L ∧ Mspan J s A V = K ∧
            Mspan J s (reparamAdvice s (G h) A) S = Q).card := by
      exact Finset.sum_congr rfl fun h _ => (hinv h).symm
    _ = ∑ A ∈ adviceFinset (ℓ := d) (q := advLength d s) J Es,
        if Mspan J s A U = L ∧ Mspan J s A V = K then
          (Finset.univ.filter fun h : U ≃ₗ[ZMod 2] U =>
            Mspan J s (reparamAdvice s (G h) A) S = Q).card else 0 := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      by_cases hA : Mspan J s A U = L ∧ Mspan J s A V = K
      · simp [hA.1, hA.2]
      · simp only [if_neg hA]
        refine Finset.sum_eq_zero fun h _ => ?_
        simp only [ite_eq_right_iff]
        exact fun h => (hA ⟨h.1, h.2.1⟩).elim
    _ = ∑ A ∈ adviceFinset (ℓ := d) (q := advLength d s) J Es,
        if Mspan J s A U = L ∧ Mspan J s A V = K then
          (Finset.univ.filter fun h : U ≃ₗ[ZMod 2] U =>
            (S.comap U.subtype).map (t0.comp h.toLinearMap) = Q).card else 0 := by
      refine Finset.sum_congr rfl fun A _ => ?_
      split_ifs with hA
      · exact hcount A hA.1
      · rfl
    _ = _ := by
      simp only [Finset.card_filter]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ => ?_
      by_cases hA : Mspan J s A U = L ∧ Mspan J s A V = K <;> simp [hA]



/-- **Hidden-prefix independence of `D_in^+`.**  For `q₀ ≤ ℓ₁` the law `D_in^+` satisfies
`HiddenPrefixIndep`: the zoom-in `Q` is conditionally independent of Bob's question given the
unfolded Alice question.  The proof mixes the double count `card_advice_prefix_joint` over the
outer sampling stages and sums over Bob's questions to identify the conditional law of `Q`.  The
count covers advice of deficient rank, so no exceptional event is discarded. -/
theorem dInPlus_hiddenPrefix_factorization (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s q₀ : ℕ)
    (hq₀ : q₀ ≤ 2 * ℓ₁) (hq₀ℓ : q₀ ≤ ℓ₁) (hℓ₁ : 1 ≤ ℓ₁) (β : NNReal) (hβ : β ≤ 1) [NeZero t]
    [Nonempty (EdgeChoice H k)] :
    HiddenPrefixIndep (dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ) := by
  classical
  let U := lowSpace (by omega : ℓ₁ ≤ 2 * ℓ₁)
  let S := lowSpace hq₀
  let Vp := lowSpace (by omega : ℓ₁ + 1 ≤ 2 * ℓ₁)
  have hSU : S ≤ U := lowSpace_mono hq₀ℓ _ _
  have hUV : U ≤ Vp := lowSpace_mono (by omega) _ _
  letI : Fintype U := Fintype.ofFinite U
  haveI : Finite (U ≃ₗ[ZMod 2] U) :=
    Finite.of_injective LinearEquiv.toEquiv LinearEquiv.toEquiv_injective
  letI : Fintype (U ≃ₗ[ZMod 2] U) := Fintype.ofFinite _
  have hraw (c : Fin t) (Es : Fin t → Finset (VertexIndex V k))
      (L K Q : Submodule (ZMod 2) (PacketVec V k t))
      (t0 : U →ₗ[ZMod 2] PacketVec V k t) (ht0 : LinearMap.range t0 = L) :
      finsetProb (adviceFinset (ℓ := 2 * ℓ₁) (q := advLength (2 * ℓ₁) s) (critOne c) Es)
        (fun A => Mspan (critOne c) s A U = L ∧
          Mspan (critOne c) s A Vp = K ∧ Mspan (critOne c) s A S = Q)
        = finsetProb (adviceFinset (ℓ := 2 * ℓ₁) (q := advLength (2 * ℓ₁) s) (critOne c) Es)
            (fun A => Mspan (critOne c) s A U = L ∧ Mspan (critOne c) s A Vp = K)
          * finsetProb Finset.univ (fun h : U ≃ₗ[ZMod 2] U =>
            (S.comap U.subtype).map (t0.comp h.toLinearMap) = Q) := by
    have hc := card_advice_prefix_joint (s := s) (critOne c) Es S U Vp hSU hUV L K Q t0 ht0
    have hcR := congrArg (fun n : ℕ => (n : ℝ)) hc
    simp only [Nat.cast_mul] at hcR
    have ha : ((adviceFinset (ι := VertexIndex V k) (ℓ := 2 * ℓ₁)
        (q := advLength (2 * ℓ₁) s) (critOne c) Es).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr (adviceFinset_nonempty _ _))
    have hg : (Fintype.card (U ≃ₗ[ZMod 2] U) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (U ≃ₗ[ZMod 2] U) ≠ 0)
    simp only [finsetProb_eq_card_div, Finset.card_univ]
    field_simp
    exact hcR
  intro y x Qst
  let kernel : ℝ := if hr : ∃ f : U →ₗ[ZMod 2] PacketVec V k t,
      LinearMap.range f = y.2.2 then
    finsetProb Finset.univ (fun h : U ≃ₗ[ZMod 2] U =>
      (S.comap U.subtype).map (hr.choose.comp h.toLinearMap) = Qst) else 0
  have hrawAll (c : Fin t) (Es : Fin t → Finset (VertexIndex V k))
      (K : Submodule (ZMod 2) (PacketVec V k t)) :
      finsetProb (adviceFinset (ℓ := 2 * ℓ₁) (q := advLength (2 * ℓ₁) s) (critOne c) Es)
        (fun A => Mspan (critOne c) s A U = y.2.2 ∧
          Mspan (critOne c) s A Vp = K ∧ Mspan (critOne c) s A S = Qst)
        = finsetProb (adviceFinset (ℓ := 2 * ℓ₁) (q := advLength (2 * ℓ₁) s) (critOne c) Es)
            (fun A => Mspan (critOne c) s A U = y.2.2 ∧ Mspan (critOne c) s A Vp = K)
          * kernel := by
    by_cases hr : ∃ f : U →ₗ[ZMod 2] PacketVec V k t, LinearMap.range f = y.2.2
    · simp only [kernel, dif_pos hr]
      exact hraw c Es y.2.2 K Qst hr.choose hr.choose_spec
    · have hmiss (A : MixedAdvice (VertexIndex V k) t (2 * ℓ₁) (advLength (2 * ℓ₁) s)) :
          Mspan (critOne c) s A U ≠ y.2.2 := by
        intro hA
        apply hr
        refine ⟨(mvecLin (critOne c) s A).domRestrict U, ?_⟩
        rw [LinearMap.range_domRestrict]
        exact hA
      simp [finsetProb_eq_card_div, hmiss, kernel, hr]
  have hsigma (c : Fin t) (p : ℕ) (hp : p ≤ 2 * ℓ₁)
      (A : MixedAdvice (VertexIndex V k) t (2 * ℓ₁) (advLength (2 * ℓ₁) s)) :
      sigmaSub c ℓ₁ s p hp A = Mspan (critOne c) s A (lowSpace hp) := by
    rw [sigmaSub, Mspan_lowSpace (critOne c) s hp (advLength_sub_le hp) le_rfl]
  have hpair (x' : BobQ3 V k t) :
      dinProb (dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ)
          (fun z => (z.1, z.2.2) = (y, x') ∧ z.2.1 = Qst)
        = dinProb (dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ)
          (fun z => (z.1, z.2.2) = (y, x')) * kernel := by
    simp only [dInPlus, dinProb_bind, dinProb_map]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun Es _ => ?_
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_assoc]
    congr 1
    simp only [dinProb, uniformAdvice, prob_uniformOnFinset, Prod.ext_iff, hsigma]
    by_cases houter : Es = y.1 ∧ w.2.1 = y.2.1 ∧
        w.2.2.1 = x'.1 ∧ w.2.2.2 = x'.2.1
    · have h1 := houter.1
      have h2 := houter.2.1
      have h3 := houter.2.2.1
      have h4 := houter.2.2.2
      simp only [h1, h2, h3, h4, true_and, and_true]
      convert hrawAll w.1 w.2.2.1 x'.2.2 using 1 <;>
        simp [h3, FourToOne.finsetProb, finsetProb, U, S, Vp,
          and_assoc, and_left_comm, and_comm]
      left
      congr 1
      congr 1
      congr 1
      ext A
      simp only [Finset.mem_filter]
    · have hfalse (A : MixedAdvice (VertexIndex V k) t (2 * ℓ₁) (advLength (2 * ℓ₁) s)) :
          ¬ ((Es = y.1 ∧ w.2.1 = y.2.1 ∧
              Mspan (critOne w.1) s A U = y.2.2) ∧
            w.2.2.1 = x'.1 ∧ w.2.2.2 = x'.2.1 ∧
              Mspan (critOne w.1) s A Vp = x'.2.2) := by
        tauto
      simp [FourToOne.finsetProb, hfalse, U, Vp] at *
  let μ := dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ
  have hYQ : dinProb μ (fun z => z.1 = y ∧ z.2.1 = Qst)
      = dinProb μ (fun z => z.1 = y) * kernel := by
    calc
      _ = ∑ b : BobQ3 V k t,
          dinProb μ (fun z => (z.1, z.2.2) = (y, b) ∧ z.2.1 = Qst) := by
        rw [← dinProb_fiberwise μ (fun z => z.1 = y ∧ z.2.1 = Qst) (fun z => z.2.2)]
        refine Finset.sum_congr rfl fun b _ => ?_
        apply dinProb_congr
        intro z
        simp only [Prod.ext_iff]
        tauto
      _ = ∑ b : BobQ3 V k t,
          dinProb μ (fun z => (z.1, z.2.2) = (y, b)) * kernel := by
        exact Finset.sum_congr rfl fun b _ => hpair b
      _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        rw [← dinProb_fiberwise μ (fun z => z.1 = y) (fun z => z.2.2)]
        refine Finset.sum_congr rfl fun b _ => ?_
        apply dinProb_congr
        intro z
        simp only [Prod.ext_iff]
  rw [hpair x]
  by_cases hy : dinProb μ (fun z => z.1 = y) = 0
  · have hp : dinProb μ (fun z => (z.1, z.2.2) = (y, x)) = 0 := by
      apply le_antisymm
      · rw [← hy]
        refine dinProb_mono μ fun z hz => ?_
        exact (Prod.mk.inj hz).1
      · exact dinProb_nonneg _ _
    change dinProb μ (fun z => (z.1, z.2.2) = (y, x)) * kernel = _
    rw [hp]
    simp
  · have hk : dinCond μ (fun z => z.1 = y) (fun z => z.2.1 = Qst) = kernel := by
      unfold dinCond
      rw [hYQ, mul_div_cancel_left₀ _ hy]
    change dinProb μ (fun z => (z.1, z.2.2) = (y, x)) * kernel =
      dinProb μ (fun z => (z.1, z.2.2) = (y, x)) *
        dinCond μ (fun z => z.1 = y) (fun z => z.2.1 = Qst)
    rw [hk]

/-! ### Step 1 of Lemma 6.51, under the hidden-prefix factorization -/

/-- **Step 1 of Lemma 6.51 with the zoom-in in the conditioning.**  For every event `C` on
Alice questions, functional `f` and subspace `Q_*`,

  `η · P[F agrees with f on L | C, Q = Q_*] ≤ P[G agrees with f on L | C, Q = Q_*]`.

The printed proof takes this step from Definition 6.50 alone, which does not justify it
(`Hardness/FourToOne/ERRATA.md` E95).  Here it follows from Definition 6.50 at the unfolded Alice
question (`htr`, the same hypothesis as in `dinCond_bobRestrAgrees_ge_row`) together with the
hidden-prefix independence of the sampler (`hfact`).  No transferability conditioned on `(y, Q)`
is assumed.

Since `C` and `f` are arbitrary, a caller may choose the window `W` (inside `C`) and `f`
depending on `Q_*`, as Definition 6.47 does.  The proof applies the division-free inequality
`mul_dinProb_le_of_hiddenKernel` and then divides; on a null conditioning both sides are `0`. -/
theorem dinCond_bobRestrAgrees_ge_of_hiddenPrefix {H : Hypergraph3 V} {k t : ℕ}
    (μ : FDist (DinSample H k t)) (F : AliceTable3 H k t) (G : BobTable3 V k t) {η : ℝ}
    (hfact : HiddenPrefixIndep μ) (htr : Transferable3 μ F G η)
    (f : PacketVec V k t →ₗ[ZMod 2] ZMod 2) (C : AliceQ3 H k t → Prop)
    (Qst : Submodule (ZMod 2) (PacketVec V k t)) :
    η * dinCond μ (fun z => C z.1 ∧ z.2.1 = Qst)
        (fun z => AliceSubAgrees F (alicePacket3 z.1) f z.1.2.2)
      ≤ dinCond μ (fun z => C z.1 ∧ z.2.1 = Qst)
          (fun z => BobRestrAgrees G z.2.2 z.1.2.2 f) := by
  classical
  -- every `y` that the agreement event keeps has a non-`nil` row entry, so Definition 6.50
  -- applies at it
  have htrA : ∀ y : AliceQ3 H k t,
      (C y ∧ AliceSubAgrees F (alicePacket3 y) f y.2.2) →
      η * dinProb μ (fun z => z.1 = y)
        ≤ dinProb μ (fun z => z.1 = y ∧ Vrf3Event F G z) := by
    intro y hy
    have hne : F y ≠ none := AliceQAgrees.ne_none (F := F) hy.2
    exact ProbAux.mul_prob_le_of_le_cond μ (htr.1 y hne)
  -- the division-free transfer inequality at `D_in^+`
  have hstep := mul_dinProb_le_of_hiddenKernel
    (hiddenKernelFactors_of_hiddenPrefixIndep hfact)
    (fun z z' hzz => vrf3Event_congr_questions F G hzz)
    (fun y => C y ∧ AliceSubAgrees F (alicePacket3 y) f y.2.2) (η := η) Qst htrA
  have hnum : η * dinProb μ (fun z => (C z.1 ∧ z.2.1 = Qst)
        ∧ AliceSubAgrees F (alicePacket3 z.1) f z.1.2.2)
      ≤ dinProb μ (fun z => (C z.1 ∧ z.2.1 = Qst) ∧ BobRestrAgrees G z.2.2 z.1.2.2 f) := by
    have e1 : dinProb μ (fun z => (C z.1 ∧ z.2.1 = Qst)
          ∧ AliceSubAgrees F (alicePacket3 z.1) f z.1.2.2)
        = dinProb μ (fun z => (C z.1 ∧ AliceSubAgrees F (alicePacket3 z.1) f z.1.2.2)
            ∧ z.2.1 = Qst) := dinProb_congr μ fun z => by tauto
    rw [e1]
    refine le_trans hstep (dinProb_mono μ ?_)
    rintro z ⟨⟨hC, hag⟩, hQ, hv⟩
    exact ⟨⟨hC, hQ⟩, bobRestrAgrees_of_vrf3Event (F := F) hv hag⟩
  unfold dinCond
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right hnum (dinProb_nonneg _ _)

/-- `exp(-3q³) ≤ 2^{-q}·exp(-q³)/2` for `q ≥ 1`.  This turns the bound `2^{-q₀}·exp(-q₀³)/2`
obtained from Steps 1 and 2 of Lemma 6.51 (Step 2 is
`exp_neg_q₀_cubed_half_le_dinCond_aliceSubAgrees`) into the paper's `exp(-3q₀³)`.  Equivalently
`2^{q+1} ≤ e^{2q³}`, which holds since `2^{q+1} ≤ 2^{2q} ≤ e^{2q} ≤ e^{2q³}`. -/
theorem exp_neg_three_cube_le_two_rpow_mul (q : ℝ) (hq : 1 ≤ q) :
    Real.exp (-3 * q ^ 3) ≤ (2 : ℝ) ^ (-q) * (Real.exp (-(q ^ 3)) / 2) := by
  have hlog : Real.log 2 ≤ 0.6931471808 := Real.log_two_lt_d9.le
  have hqnn : (0 : ℝ) ≤ q := by linarith
  have hcube : q ≤ q ^ 3 := by nlinarith [sq_nonneg (q - 1), sq_nonneg (q + 1)]
  have hqL : q * Real.log 2 ≤ q * 0.6931471808 := mul_le_mul_of_nonneg_left hlog hqnn
  have h2q : (2 : ℝ) ^ (-q) = Real.exp (-q * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have hhalf : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hkey : -3 * q ^ 3 ≤ -q * Real.log 2 + -(q ^ 3) + -Real.log 2 := by nlinarith
  calc Real.exp (-3 * q ^ 3)
      ≤ Real.exp (-q * Real.log 2 + -(q ^ 3) + -Real.log 2) := Real.exp_le_exp.2 hkey
    _ = (2 : ℝ) ^ (-q) * (Real.exp (-(q ^ 3)) / 2) := by
        rw [Real.exp_add, Real.exp_add, hhalf, h2q]
        ring

/-- Conditional fibre averaging: if `a ≤ P[E | C]` and `θ ≥ 0`, then with `C`-conditional
probability at least `a - θ` a sample lies in a fibre of `b` on which `P[E | C, b = b(z)] ≥ θ`. -/
theorem sub_le_dinCond_fiber_threshold {Ω B : Type*} [Fintype Ω] [Fintype B]
    (μ : FDist Ω) (C E : Ω → Prop) (b : Ω → B) {a θ : ℝ}
    (hθ : 0 ≤ θ) (hC : 0 < dinProb μ C) (h : a ≤ dinCond μ C E) :
    a-θ ≤ dinCond μ C (fun z =>
      θ ≤ dinCond μ (fun w => C w ∧ b w = b z) E) := by
  classical
  let good : B → Prop := fun x => θ ≤ dinCond μ (fun w => C w ∧ b w = x) E
  have hpoint (x : B) :
      dinProb μ (fun z => (C z ∧ E z) ∧ b z = x) ≤
        (if good x then dinProb μ (fun z => C z ∧ b z = x) else 0) +
          θ * dinProb μ (fun z => C z ∧ b z = x) := by
    have hid : dinProb μ (fun z => (C z ∧ E z) ∧ b z = x) =
        dinCond μ (fun z => C z ∧ b z = x) E *
          dinProb μ (fun z => C z ∧ b z = x) := by
      rw [ProbAux.cond_mul_eq]
      exact dinProb_congr μ fun z => by tauto
    rw [hid]
    have hmass := dinProb_nonneg μ (fun z => C z ∧ b z = x)
    by_cases hg : good x
    · rw [ite_eq_left hg]
      have hle := mul_le_mul_of_nonneg_right (dinCond_le_one μ
        (fun z => C z ∧ b z = x) E) hmass
      nlinarith
    · rw [ite_eq_right hg, zero_add]
      exact mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hg)) hmass
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hpoint x)
  rw [dinProb_fiberwise, Finset.sum_add_distrib, ← Finset.sum_filter,
    dinProb_fiberwise_filter, ← Finset.mul_sum, dinProb_fiberwise] at hsum
  apply ProbAux.le_cond_of_mul_prob_le μ hC
  have hnum := ProbAux.mul_prob_le_of_le_cond μ h
  change (a-θ) * dinProb μ C ≤ dinProb μ (fun z => C z ∧ good (b z))
  nlinarith

/-- Conditional averaging for (6.16): if `0 ≤ a ≤ P[E | C]`, then with `C`-conditional
probability at least `a/2` a sample lies in a fibre of `b` on which `P[E | C, b = b(z)] ≥ a/2`.
This is `sub_le_dinCond_fiber_threshold` at `θ = a/2`. -/
theorem half_le_dinCond_fiber_threshold {Ω B : Type*} [Fintype Ω] [Fintype B]
    (μ : FDist Ω) (C E : Ω → Prop) (b : Ω → B) {a : ℝ}
    (ha : 0 ≤ a) (hC : 0 < dinProb μ C) (h : a ≤ dinCond μ C E) :
    a / 2 ≤ dinCond μ C (fun z =>
      a / 2 ≤ dinCond μ (fun w => C w ∧ b w = b z) E) := by
  simpa only [sub_half] using sub_le_dinCond_fiber_threshold μ C E b
    (θ := a/2) (div_nonneg ha (by norm_num)) hC h

/-- **Steps 1 and 2 of Lemma 6.51, with the zoom-in in the conditioning, at the paper's
constants.**  Assume hidden-prefix independence (`hfact`), `2^{-q₀}`-transferability (`htr`), the
window-mass comparison `WindowMass` for `(p, Q)`, Definition 6.47 for `(p, Q)`, and `q₀ + 1 ≤ ℓ₁`.
Then there are a window `W` with `Q ≤ W ≤ alicePacketSpace p` of relative codimension `q₀` and a
functional `f` such that, conditioned on Alice's packet `p` and `Q`:

* `L ⊆ W` has probability at least `2^{-ℓ₁²}/2`;
* given also `L ⊆ W`, Bob's answer agrees with `f` on `L` with probability at least `exp(-3q₀³)`;
* with probability at least `4^{-ℓ₁²}`, the sample's (critical index, Bob packet) fibre has
  conditional Bob agreement, given `L ⊆ W` and `Q`, at least `2^{-q₀}·exp(-q₀³)/4`.

The second item is the bound the printed Step 1 asserts with `{σ(𝒜_{[q₀]}) = Q}` in the
conditioning (`Hardness/FourToOne/ERRATA.md` E95).  It combines Step 2
(`exp_neg_q₀_cubed_half_le_dinCond_aliceSubAgrees`), transferability at the unfolded Alice
question without conditioning on `Q`, and the hidden-prefix independence through
`dinCond_bobRestrAgrees_ge_of_hiddenPrefix`.  The third item follows by
`half_le_dinCond_fiber_threshold` and `Params67.four_rpow_le_window_goodPacket_mass`.  `W` and `f`
come from Definition 6.47 and may depend on `Q`. -/
theorem exp_neg_three_q₀_cubed_le_dinCond_bobRestrAgrees {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} {F : AliceTable3 H P.k P.t} {G : BobTable3 V P.k P.t}
    {μ : FDist (DinSample H P.k P.t)} {p : AlicePacket3 H P.k P.t}
    {Q : Submodule (ZMod 2) (PacketVec V P.k P.t)}
    (hfact : HiddenPrefixIndep μ)
    (htr : Transferable3 μ F G ((2 : ℝ) ^ (-(P.q₀ : ℝ))))
    (hsm : WindowMass P.ell₁ μ p Q) (hans : AnswerableAlice P.ell₁ P.q₀ F p Q)
    (hqell : P.q₀ + 1 ≤ P.ell₁) :
    ∃ (W : Submodule (ZMod 2) (PacketVec V P.k P.t))
      (f : PacketVec V P.k P.t →ₗ[ZMod 2] ZMod 2),
      W ≤ alicePacketSpace p ∧ Q ≤ W ∧ relCodim (alicePacketSpace p) W = P.q₀ ∧
        (2 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) / 2
          ≤ dinCond μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q) (fun z => z.1.2.2 ≤ W) ∧
        Real.exp (-3 * (P.q₀ : ℝ) ^ 3)
            ≤ dinCond μ (fun z => (alicePacket3 z.1 = p ∧ z.1.2.2 ≤ W) ∧ z.2.1 = Q)
                (fun z => BobRestrAgrees G z.2.2 z.1.2.2 f) ∧
        (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2))
          ≤ dinCond μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q)
              (fun z => ((2 : ℝ) ^ (-(P.q₀ : ℝ)) * Real.exp (-((P.q₀ : ℝ) ^ 3)) / 2) / 2 ≤
                dinCond μ (fun w => ((alicePacket3 w.1 = p ∧ w.1.2.2 ≤ W) ∧ w.2.1 = Q) ∧
                    (w.critical, bobPacket3 w.2.2) = (z.critical, bobPacket3 z.2.2))
                  (fun w => BobRestrAgrees G w.2.2 w.1.2.2 f)) := by
  classical
  obtain ⟨W, f, hWle, hQW, hcodim, hdenlow, hbound⟩ :=
    exp_neg_q₀_cubed_half_le_dinCond_aliceSubAgrees P hsm hans hqell
  refine ⟨W, f, hWle, hQW, hcodim, hdenlow, ?_⟩
  have hstep := dinCond_bobRestrAgrees_ge_of_hiddenPrefix μ F G hfact htr f
    (fun y => alicePacket3 y = p ∧ y.2.2 ≤ W) Q
  -- Step 2 states the agreement at the packet `p`, Step 1 at `alicePacket3 z.1`;
  -- the two agree on the conditioning.
  have hevent : dinCond μ (fun z => (alicePacket3 z.1 = p ∧ z.2.1 = Q) ∧ z.1.2.2 ≤ W)
        (fun z => AliceSubAgrees F p f z.1.2.2)
      = dinCond μ (fun z => (alicePacket3 z.1 = p ∧ z.2.1 = Q) ∧ z.1.2.2 ≤ W)
          (fun z => AliceSubAgrees F (alicePacket3 z.1) f z.1.2.2) :=
    dinCond_congr_of_cond μ fun z hz => by rw [hz.1.1]
  have hcond : dinCond μ (fun z => (alicePacket3 z.1 = p ∧ z.2.1 = Q) ∧ z.1.2.2 ≤ W)
        (fun z => AliceSubAgrees F (alicePacket3 z.1) f z.1.2.2)
      = dinCond μ (fun z => (alicePacket3 z.1 = p ∧ z.1.2.2 ≤ W) ∧ z.2.1 = Q)
          (fun z => AliceSubAgrees F (alicePacket3 z.1) f z.1.2.2) :=
    dinCond_congr_cond μ fun _ =>
      ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  have halice' := le_trans hbound (le_of_eq (hevent.trans hcond))
  have hq1 : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast P.q₀_pos
  have harith := exp_neg_three_cube_le_two_rpow_mul (P.q₀ : ℝ) hq1
  have hmul := mul_le_mul_of_nonneg_left halice'
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(P.q₀ : ℝ)))
  have hsharp : (2 : ℝ) ^ (-(P.q₀ : ℝ)) * Real.exp (-((P.q₀ : ℝ) ^ 3)) / 2
      ≤ dinCond μ (fun z => (alicePacket3 z.1 = p ∧ z.1.2.2 ≤ W) ∧ z.2.1 = Q)
          (fun z => BobRestrAgrees G z.2.2 z.1.2.2 f) := by
    linarith [hmul, hstep]
  have hBob : Real.exp (-3 * (P.q₀ : ℝ) ^ 3)
      ≤ dinCond μ (fun z => (alicePacket3 z.1 = p ∧ z.1.2.2 ≤ W) ∧ z.2.1 = Q)
          (fun z => BobRestrAgrees G z.2.2 z.1.2.2 f) := by
    linarith [harith, hmul, hstep]
  refine ⟨hBob, ?_⟩
  have hpos : 0 < dinProb μ (fun z => (alicePacket3 z.1 = p ∧ z.1.2.2 ≤ W) ∧ z.2.1 = Q) := by
    by_contra hnot
    have hzero := le_antisymm (not_lt.mp hnot) (dinProb_nonneg μ _)
    have hcondzero : dinCond μ (fun z => (alicePacket3 z.1 = p ∧ z.1.2.2 ≤ W) ∧ z.2.1 = Q)
        (fun z => BobRestrAgrees G z.2.2 z.1.2.2 f) = 0 := by
      rw [dinCond, hzero, div_zero]
    rw [hcondzero] at hBob
    exact (not_le.mpr (Real.exp_pos _)) hBob
  let good : DinSample H P.k P.t → Prop := fun z =>
    ((2 : ℝ) ^ (-(P.q₀ : ℝ)) * Real.exp (-((P.q₀ : ℝ) ^ 3)) / 2) / 2 ≤
      dinCond μ (fun w => ((alicePacket3 w.1 = p ∧ w.1.2.2 ≤ W) ∧ w.2.1 = Q) ∧
          (w.critical, bobPacket3 w.2.2) = (z.critical, bobPacket3 z.2.2))
        (fun w => BobRestrAgrees G w.2.2 w.1.2.2 f)
  have hgoodSharp : ((2 : ℝ) ^ (-(P.q₀ : ℝ)) * Real.exp (-((P.q₀ : ℝ) ^ 3)) / 2) / 2 ≤
      dinCond μ (fun z => (alicePacket3 z.1 = p ∧ z.1.2.2 ≤ W) ∧ z.2.1 = Q) good :=
    half_le_dinCond_fiber_threshold μ
      (fun z => (alicePacket3 z.1 = p ∧ z.1.2.2 ≤ W) ∧ z.2.1 = Q)
      (fun z => BobRestrAgrees G z.2.2 z.1.2.2 f) (fun z => (z.critical, bobPacket3 z.2.2))
      (by positivity) hpos hsharp
  have hgood : Real.exp (-3 * (P.q₀ : ℝ) ^ 3) / 2 ≤
      dinCond μ (fun z => (alicePacket3 z.1 = p ∧ z.1.2.2 ≤ W) ∧ z.2.1 = Q) good := by
    linarith [harith, hgoodSharp]
  have hgood' : Real.exp (-3 * (P.q₀ : ℝ) ^ 3) / 2 ≤
      dinCond μ (fun z => (alicePacket3 z.1 = p ∧ z.2.1 = Q) ∧ z.1.2.2 ≤ W) good := by
    rw [dinCond_congr_cond μ (fun z => show
      ((alicePacket3 z.1 = p ∧ z.2.1 = Q) ∧ z.1.2.2 ≤ W) ↔
        ((alicePacket3 z.1 = p ∧ z.1.2.2 ≤ W) ∧ z.2.1 = Q) from by tauto)]
    exact hgood
  calc
    (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) ≤
        (2 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) * Real.exp (-3 * (P.q₀ : ℝ) ^ 3) / 4 :=
      Params67.four_rpow_le_window_goodPacket_mass P
    _ = ((2 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) / 2) *
        (Real.exp (-3 * (P.q₀ : ℝ) ^ 3) / 2) := by ring
    _ ≤ dinCond μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q) (fun z => z.1.2.2 ≤ W) *
        dinCond μ (fun z => (alicePacket3 z.1 = p ∧ z.2.1 = Q) ∧ z.1.2.2 ≤ W) good :=
      mul_le_mul hdenlow hgood' (by positivity) (dinCond_nonneg _ _ _)
    _ = dinCond μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q)
        (fun z => z.1.2.2 ≤ W ∧ good z) := (dinCond_chain _ _ _ _).symm
    _ ≤ dinCond μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q) good :=
      dinCond_mono μ _ (fun z hz => hz.2)

/-- A `Q`-free variant of Definition 6.47, not used in the proof of Lemma 6.51: there are a
window `W ≤ alicePacketSpace p` of relative codimension at most `q₀` and a functional `f` such
that, conditioned on Alice's packet being `p` and `L ⊆ W`, `F` agrees with `f` on `L` with
probability at least `exp(-2q₀³)`.  This conditioning is a function of Alice's question alone, so
Definition 6.50 applies to it directly (`dinCond_bobRestrAgrees_ge_of_noZoom`).

Definition 6.47 (`AnswerableAlice`) instead fixes the zoom-in `Q` and lets `W` and `f` depend on
it, and Lemma 6.48 provides it only for a `4^{-ℓ₁²}` fraction of `Q`.  Merging the per-`Q`
witnesses into one `(W, f)` would lose this factor, and `four_rpow_neg_sq_lt_exp_neg_q₀_pow_four`
shows `4^{-ℓ₁²} < exp(-q₀⁴)`.  The proof of Lemma 6.51 therefore keeps `Q` in the conditioning and
uses `HiddenPrefixIndep` (`exp_neg_three_q₀_cubed_le_dinCond_bobRestrAgrees`). -/
def AnswerableAliceNoZoom {H : Hypergraph3 V} {k t : ℕ} (q₀ : ℕ) (μ : FDist (DinSample H k t))
    (F : AliceTable3 H k t) (p : AlicePacket3 H k t) : Prop :=
  ∃ W : Submodule (ZMod 2) (PacketVec V k t), W ≤ alicePacketSpace p ∧
    relCodim (alicePacketSpace p) W ≤ q₀ ∧
    ∃ f : PacketVec V k t →ₗ[ZMod 2] ZMod 2,
      Real.exp (-2 * (q₀ : ℝ) ^ 3)
        ≤ dinCond μ (fun z => alicePacket3 z.1 = p ∧ z.1.2.2 ≤ W)
            (fun z => AliceSubAgrees F (alicePacket3 z.1) f z.1.2.2)

/-- Given `AnswerableAliceNoZoom q₀ μ F p` and `η`-transferability with `η ≥ 0`, there are a
window `W ≤ alicePacketSpace p` of relative codimension at most `q₀` and a functional `f` such
that, conditioned on Alice's packet `p` and `L ⊆ W`, Bob's answer agrees with `f` on `L` with
probability at least `η · exp(-2q₀³)`.  This is Step 1 of Lemma 6.51 with `Q` absent from the
conditioning; it is not used in the proof of Lemma 6.51 (see `AnswerableAliceNoZoom`). -/
theorem dinCond_bobRestrAgrees_ge_of_noZoom {H : Hypergraph3 V} {k t : ℕ} {q₀ : ℕ}
    (μ : FDist (DinSample H k t)) (F : AliceTable3 H k t) (G : BobTable3 V k t) {η : ℝ}
    (hη : 0 ≤ η) (htr : Transferable3 μ F G η) (p : AlicePacket3 H k t)
    (h : AnswerableAliceNoZoom q₀ μ F p) :
    ∃ (W : Submodule (ZMod 2) (PacketVec V k t))
      (f : PacketVec V k t →ₗ[ZMod 2] ZMod 2),
      W ≤ alicePacketSpace p ∧ relCodim (alicePacketSpace p) W ≤ q₀ ∧
        η * Real.exp (-2 * (q₀ : ℝ) ^ 3)
          ≤ dinCond μ (fun z => alicePacket3 z.1 = p ∧ z.1.2.2 ≤ W)
              (fun z => BobRestrAgrees G z.2.2 z.1.2.2 f) := by
  obtain ⟨W, hWle, hcodim, f, hagree⟩ := h
  refine ⟨W, f, hWle, hcodim, le_trans (mul_le_mul_of_nonneg_left hagree hη) ?_⟩
  exact dinCond_bobRestrAgrees_ge_row μ F G htr f
    (fun y => alicePacket3 y = p ∧ y.2.2 ≤ W)

/-- A fibrewise lower bound does not average over an event that is not a function of the fibre:
there are a finite law `μ`, a statistic `g`, events `V, A` and `η > 0` with `η ≤ P[V | g = b]` for
every `b` but `P[A ∧ V] < η · P[A]`.  (Take the uniform law on `Bool × Bool`, `g` the first
coordinate, `V` and `A` complementary inside each fibre, and `η = 1/2`.)

So `dinProb_vrf3_and_aliceQ_ge` needs Definition 6.50 at a statistic that determines the averaged
event.  The folded Alice question `foldAlice z.1`, for instance, does not determine `L`, while the
window event `L ⊆ W` and the agreement event depend on `L`.  The verifier's event is not constant
on fibres of `foldAlice` either: the check space `checkSpace x y` depends on Bob's question `x`,
whose component `L' = σ(𝒜_{[ℓ₁+1]})` is correlated with `L = σ(𝒜_{[ℓ₁]})`.  This example is an
arbitrary law; that an actual transferable pair `(F, G)` realises it is not proved. -/
theorem exists_coarse_conditioning_counterexample :
    ∃ (μ : FDist (Bool × Bool)) (g : Bool × Bool → Bool) (V A : Bool × Bool → Prop) (η : ℝ),
      0 < η ∧ (∀ b : Bool, η ≤ dinCond μ (fun z => g z = b) V) ∧
        dinProb μ (fun z => A z ∧ V z) < η * dinProb μ A := by
  classical
  refine ⟨FDist.uniform (Bool × Bool), Prod.fst, fun z => z.2 = false, fun z => z.2 = true,
    1 / 2, by norm_num, ?_, ?_⟩
  · intro b
    have hnum : dinProb (FDist.uniform (Bool × Bool))
        (fun z => (fun z => Prod.fst z = b) z ∧ (fun z => z.2 = false) z) = 1 / 4 := by
      rw [dinProb_eq_sum]
      cases b <;>
        simp [Fintype.sum_prod_type, FDist.uniform_apply, Fintype.card_prod]
    have hden : dinProb (FDist.uniform (Bool × Bool)) (fun z => Prod.fst z = b) = 1 / 2 := by
      rw [dinProb_eq_sum]
      cases b <;>
        simp [Fintype.sum_prod_type, FDist.uniform_apply, Fintype.card_prod] <;>
        norm_num
    unfold dinCond
    rw [hnum, hden]
    norm_num
  · have hAV : dinProb (FDist.uniform (Bool × Bool))
        (fun z => (fun z => z.2 = true) z ∧ (fun z => z.2 = false) z) = 0 := by
      rw [dinProb_eq_sum]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [if_neg]
      rintro ⟨h1, h2⟩
      rw [h1] at h2
      exact Bool.noConfusion h2
    have hA : dinProb (FDist.uniform (Bool × Bool)) (fun z => z.2 = true) = 1 / 2 := by
      rw [dinProb_eq_sum]
      simp [Fintype.sum_prod_type, FDist.uniform_apply, Fintype.card_prod]
      norm_num
    rw [hAV, hA]
    norm_num

/-- A single bad slice of a fibre does not bound the fibre: there are a finite law `μ`, a fibre
`fib`, a statistic `Qst`, an event `V`, `η > 0` and a value `q` with `P[V | fib ∧ Qst = q] < η`
but `η · P[fib] < P[fib ∧ V]`.  (Take the uniform law on `Bool × Bool` and `η = 1/4`.)

This is why Definition 6.50 cannot be refined to condition on `(y, Q)`
(`Hardness/FourToOne/ERRATA.md` E95).  The pruning of §6.5 erases table entries, which are
indexed by `y` alone, so a refined trigger "some `(y, Q)`-conditional is below `η`" would need the
analogue of `prob_lt_of_vrf3AliceQ_lt`,

  `(∃ Q, P[V | y = y₀ ∧ Q] < η)  →  P[y = y₀ ∧ V] ≤ η · P[y = y₀]`,

which this example refutes: an erasure could cost the whole fibre mass instead of `η` times it,
and the loss in Equation (6.21) would degrade by a factor `1/η = 2^{q₀}`.  Erasing single cells
`(y₀, Q₀)` is not available either: `Q = σ(𝒜_{[q₀]})` is a function of the advice, Alice's question
in Definition 6.29 is `(ℰ,𝒰,L+𝒩)`, and a table indexed by `(y, Q)` would let her answer depend on
randomness she does not see.  The example is an arbitrary law; that an actual pair `(F, G)`
realises it is not proved. -/
theorem exists_perQ_pruning_counterexample :
    ∃ (μ : FDist (Bool × Bool)) (fib : Bool × Bool → Prop) (Qst : Bool × Bool → Bool)
      (V : Bool × Bool → Prop) (η : ℝ) (q : Bool),
      0 < η ∧ dinCond μ (fun z => fib z ∧ Qst z = q) V < η ∧
        η * dinProb μ fib < dinProb μ (fun z => fib z ∧ V z) := by
  classical
  refine ⟨FDist.uniform (Bool × Bool), fun z => z.1 = true, Prod.snd, fun z => z.2 = true,
    1 / 4, false, by norm_num, ?_, ?_⟩
  · -- the `Q = false` slice of the fibre never accepts, so its conditional is `0`
    have hnum : dinProb (FDist.uniform (Bool × Bool))
        (fun z => ((fun z => z.1 = true) z ∧ (Prod.snd z = false)) ∧ (fun z => z.2 = true) z)
        = 0 := by
      rw [dinProb_eq_sum]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [if_neg]
      rintro ⟨⟨-, h1⟩, h2⟩
      rw [h1] at h2
      exact Bool.noConfusion h2
    unfold dinCond
    rw [hnum]
    norm_num
  · -- but half of the fibre accepts: `P[fib ∧ V] = 1/4 > η · P[fib] = 1/8`
    have hfib : dinProb (FDist.uniform (Bool × Bool)) (fun z => z.1 = true) = 1 / 2 := by
      rw [dinProb_eq_sum]
      simp [Fintype.sum_prod_type, FDist.uniform_apply, Fintype.card_prod]
      norm_num
    have hboth : dinProb (FDist.uniform (Bool × Bool))
        (fun z => (fun z => z.1 = true) z ∧ (fun z => z.2 = true) z) = 1 / 4 := by
      rw [dinProb_eq_sum]
      simp [Fintype.sum_prod_type, FDist.uniform_apply, Fintype.card_prod]
    rw [hfib, hboth]
    norm_num

/-- **Step 1 of the printed proof of Lemma 6.51 does not follow from Definition 6.50 alone**
(`Hardness/FourToOne/ERRATA.md` E95).  There are a finite law `μ`, events `y, Qev, V` and `η > 0`
with `η ≤ P[V | y]` but `P[V | y ∧ Qev] < η`.  (Take the uniform law on `Bool × Bool` and
`η = 1/4`.)

Step 1 asserts

  `P[F[ℰ,𝒰,L] = f|_L ∧ Vrf = 1 | ℰ,𝒰,Q, {L ⊆ W}] ≥ 2^{-q₀}·P[F[ℰ,𝒰,L] = f|_L | ℰ,𝒰,Q, {L ⊆ W}]`,

citing Definition 6.50.  But Definition 6.50(1) bounds `Vrf_{F,G}(ℰ,𝒰,L,*,*,*)`, which Notation
6.36 defines as a conditional expectation given the Alice question alone.  The conditioning above
contains `{σ(𝒜_{[q₀]}) = Q}`, which is not a function of `(ℰ,𝒰,L)`: `Q = σ(𝒜_{[q₀]})` and
`L = σ(𝒜_{[ℓ₁]})` are spans of prefixes of the same advice, and `L` does not determine `Q`.  A lower
bound on an average gives no lower bound on a slice; this example is the case where the agreement
event is everything, with `Qev` the slice.

The example is an arbitrary law, not `D_in^+`.  The formalization repairs the step with the
hidden-prefix independence of `D_in^+` (`dInPlus_hiddenPrefix_factorization`,
`dinCond_bobRestrAgrees_ge_of_hiddenPrefix`). -/
theorem exists_vrf_perQ_conditioning_counterexample :
    ∃ (μ : FDist (Bool × Bool)) (y Qev V : Bool × Bool → Prop) (η : ℝ),
      0 < η ∧ η ≤ dinCond μ y V ∧ dinCond μ (fun z => y z ∧ Qev z) V < η := by
  classical
  refine ⟨FDist.uniform (Bool × Bool), fun z => z.1 = true, fun z => z.2 = false,
    fun z => z.2 = true, 1 / 4, by norm_num, ?_, ?_⟩
  · -- Definition 6.50 holds at this fibre: half of it accepts, and `1/2 ≥ 1/4`
    have hfib : dinProb (FDist.uniform (Bool × Bool)) (fun z => z.1 = true) = 1 / 2 := by
      rw [dinProb_eq_sum]
      simp [Fintype.sum_prod_type, FDist.uniform_apply, Fintype.card_prod]
      norm_num
    have hboth : dinProb (FDist.uniform (Bool × Bool))
        (fun z => (fun z => z.1 = true) z ∧ (fun z => z.2 = true) z) = 1 / 4 := by
      rw [dinProb_eq_sum]
      simp [Fintype.sum_prod_type, FDist.uniform_apply, Fintype.card_prod]
    unfold dinCond
    rw [hfib, hboth]
    norm_num
  · -- yet the `Q`-slice of that same fibre never accepts
    have hnum : dinProb (FDist.uniform (Bool × Bool))
        (fun z => ((fun z => z.1 = true) z ∧ (fun z => z.2 = false) z)
          ∧ (fun z => z.2 = true) z) = 0 := by
      rw [dinProb_eq_sum]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [if_neg]
      rintro ⟨⟨-, h1⟩, h2⟩
      rw [h1] at h2
      exact Bool.noConfusion h2
    unfold dinCond
    rw [hnum]
    norm_num

/-- On the support of `D_in^+`, Bob's packet differs from Alice's only by thinning at the critical
index: each block of Bob's packet is contained in the corresponding block of Alice's, with
equality at every noncritical index (`CriticalPacketSets`). -/
theorem criticalPacketSets_of_mem_support_dInPlus (H : Hypergraph3 V)
    (k ℓ₁ ℓ₂ t s q₀ : ℕ) (hq₀ : q₀ ≤ 2*ℓ₁) (hℓ₁ : 1 ≤ ℓ₁)
    (β : NNReal) (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)]
    (z : DinSample H k t)
    (hz : (dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ).p z ≠ 0) :
    CriticalPacketSets z.critical
      (fun j => (tripledOf ((alicePacket3 z.1).1 j)).carrier)
      (bobPacket3 z.2.2).1 := by
  classical
  rw [dInPlus] at hz
  obtain ⟨Es,-,hz⟩ := exists_of_bind_p_ne_zero hz
  obtain ⟨w,hw,hz⟩ := exists_of_bind_p_ne_zero hz
  obtain ⟨A,-,hzeq⟩ := exists_of_map_p_ne_zero hz
  rw [innerJoint] at hw
  obtain ⟨cm,hcm,hw⟩ := exists_of_bind_p_ne_zero hw
  obtain ⟨x,-,hweq⟩ := exists_of_map_p_ne_zero hw
  rw [FDist.prod_apply] at hcm
  have hm := (mul_ne_zero_iff.mp hcm).2
  rw [← hzeq,← hweq]
  constructor
  · intro j
    change (if j = cm.1 then (cm.2 j).1 else (tripledOf (Es j)).carrier) ⊆ _
    split_ifs with hj
    · exact (sub_le_coordSubspace_of_midJoint (tripledOf (Es j)) hβ
        (ne_zero_of_pi_p_ne_zero hm j)).1
    · exact Finset.Subset.refl _
  · intro j hj
    change j ≠ cm.1 at hj
    change (if j = cm.1 then (cm.2 j).1 else (tripledOf (Es j)).carrier) = _
    rw [ite_eq_right hj]

/-- On the support of `D_in^+`, Bob's packet space is contained in Alice's packet space, and
Alice's subspace `L` lies in Bob's packet space.  These are the window restrictions of
Definition 6.49. -/
theorem packetSpaces_of_mem_support_dInPlus {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (z : DinSample H P.k P.t)
    (hz : (dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ P.q₀_le
      P.ell₁_pos (betaNN P) (betaNN_le_one P)).p z ≠ 0) :
    bobPacketSpace (bobPacket3 z.2.2) ≤ alicePacketSpace (alicePacket3 z.1) ∧
      z.1.2.2 ≤ bobPacketSpace (bobPacket3 z.2.2) := by
  classical
  rw [dInPlus] at hz
  obtain ⟨Es, -, hz⟩ := exists_of_bind_p_ne_zero hz
  obtain ⟨w, hw, hz⟩ := exists_of_bind_p_ne_zero hz
  obtain ⟨A, hA, hzeq⟩ := exists_of_map_p_ne_zero hz
  subst hzeq
  have hsets : ∀ j, w.2.2.1 j ⊆ (tripledOf (Es j)).carrier := by
    rw [innerJoint] at hw
    obtain ⟨cm, hcm, hw⟩ := exists_of_bind_p_ne_zero hw
    obtain ⟨x, -, hweq⟩ := exists_of_map_p_ne_zero hw
    rw [FDist.prod_apply] at hcm
    have hm := (mul_ne_zero_iff.1 hcm).2
    intro j
    rw [← hweq]
    change (if j = cm.1 then (cm.2 j).1 else (tripledOf (Es j)).carrier) ⊆ _
    split_ifs with hj
    · exact (sub_le_coordSubspace_of_midJoint (tripledOf (Es j))
        (betaNN_le_one P) (ne_zero_of_pi_p_ne_zero hm j)).1
    · exact Finset.Subset.refl _
  constructor
  · change coordSubspace (packetIndex w.2.2.1) ≤
      coordSubspace (packetIndex (fun j => (tripledOf (Es j)).carrier))
    apply coordSubspace_mono
    intro p hp
    have hp' := mem_packetIndex.mp hp
    exact mem_packetIndex.mpr ⟨hsets p.1 hp'.1, hsets p.1 hp'.2⟩
  · have hadv : IsAdvice (critOne w.1) w.2.2.1 A := by
      by_contra hn
      apply hA
      change (if A ∈ adviceFinset (critOne w.1) w.2.2.1 then _ else 0) = 0
      exact ite_eq_right (fun hm => hn (mem_adviceFinset.mp hm))
    exact sigmaAdv_le_packetSpace (isAdvice_subAdvice _ _ hadv)

/-- Definition 6.49 from a window in Alice's packet.  Let `W ≤ alicePacketSpace p` have relative
codimension at most `q₀`, let the event `(p, Q, c, pb)` have positive probability under `D_in^+`,
and suppose that, conditioned on it and on `L ⊆ W`, Bob's answer agrees with `f` on `L` with
probability at least `exp(-q₀⁴)`.  Then `(pb, c, Q)` is pre-answerable for `p`, with window
`W ⊓ bobPacketSpace pb` and the same `f`.  On the support `L ⊆ bobPacketSpace pb`, so the
conditioning is unchanged, and intersecting with Bob's packet space does not increase the relative
codimension. -/
theorem preAnswerableBob_of_restriction {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ P.q₀_le
      P.ell₁_pos (betaNN P) (betaNN_le_one P))
    (G : BobTable3 V P.k P.t) (p : AlicePacket3 H P.k P.t)
    (pb : BobPacket3 V P.k P.t) (c : Fin P.t)
    (Q W : Submodule (ZMod 2) (PacketVec V P.k P.t))
    (hW : W ≤ alicePacketSpace p) (hcodim : relCodim (alicePacketSpace p) W ≤ P.q₀)
    (hpos : 0 < dinProb μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q ∧
      (z.critical, bobPacket3 z.2.2) = (c, pb)))
    (f : PacketVec V P.k P.t →ₗ[ZMod 2] ZMod 2)
    (hgood : Real.exp (-((P.q₀ : ℝ) ^ 4)) ≤
      dinCond μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q ∧
          (z.critical, bobPacket3 z.2.2) = (c, pb) ∧ z.1.2.2 ≤ W)
        (fun z => BobRestrAgrees G z.2.2 z.1.2.2 f)) :
    PreAnswerableBob P.q₀ μ G p pb c Q := by
  classical
  have hex : ∃ z : DinSample H P.k P.t, μ.p z ≠ 0 ∧
      (alicePacket3 z.1 = p ∧ z.2.1 = Q ∧ (z.critical, bobPacket3 z.2.2) = (c, pb)) := by
    by_contra hn
    have hz : dinProb μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q ∧
        (z.critical, bobPacket3 z.2.2) = (c, pb)) = 0 := by
      rw [dinProb_eq_sum]
      apply Finset.sum_eq_zero
      intro z _
      by_cases hc : alicePacket3 z.1 = p ∧ z.2.1 = Q ∧ (z.critical, bobPacket3 z.2.2) = (c, pb)
      · have hp : μ.p z = 0 := by
          by_contra hp
          exact hn ⟨z, hp, hc⟩
        simp [hc, hp]
      · simp only [if_neg hc]
    exact (not_lt.mpr hz.le) hpos
  obtain ⟨z, hz, hzp, -, hzpb⟩ := hex
  have hspace := (packetSpaces_of_mem_support_dInPlus P z (by rw [← hμ]; exact hz)).1
  have hzpb := (Prod.mk.inj hzpb).2
  rw [hzpb, hzp] at hspace
  refine ⟨hpos, W ⊓ bobPacketSpace pb, inf_le_right, ?_, f, ?_⟩
  · have hdim := Submodule.finrank_sup_add_finrank_inf_eq W (bobPacketSpace pb)
    have hsup := Submodule.finrank_mono (sup_le hW hspace)
    have hWr := Submodule.finrank_mono hW
    have hBr := Submodule.finrank_mono hspace
    have hIr := Submodule.finrank_mono
      (show W ⊓ bobPacketSpace pb ≤ bobPacketSpace pb from inf_le_right)
    change Module.finrank (ZMod 2) (alicePacketSpace p) -
      Module.finrank (ZMod 2) W ≤ P.q₀ at hcodim
    change Module.finrank (ZMod 2) (bobPacketSpace pb) -
      Module.finrank (ZMod 2) ↥(W ⊓ bobPacketSpace pb) ≤ P.q₀
    omega
  · let C₀ : DinSample H P.k P.t → Prop := fun z =>
      alicePacket3 z.1 = p ∧ z.2.1 = Q ∧ (z.critical, bobPacket3 z.2.2) = (c, pb) ∧ z.1.2.2 ≤ W
    let C₁ : DinSample H P.k P.t → Prop := fun z =>
      alicePacket3 z.1 = p ∧ z.2.1 = Q ∧ (z.critical, bobPacket3 z.2.2) = (c, pb) ∧
        z.1.2.2 ≤ W ⊓ bobPacketSpace pb
    have hiff (z : DinSample H P.k P.t) (hz : μ.p z ≠ 0) : C₀ z ↔ C₁ z := by
      constructor
      · intro hc
        have hL := (packetSpaces_of_mem_support_dInPlus P z (by rw [← hμ]; exact hz)).2
        rw [(Prod.mk.inj hc.2.2.1).2] at hL
        exact ⟨hc.1, hc.2.1, hc.2.2.1, le_inf hc.2.2.2 hL⟩
      · intro hc
        exact ⟨hc.1, hc.2.1, hc.2.2.1, le_trans hc.2.2.2 inf_le_left⟩
    have hprob (E : DinSample H P.k P.t → Prop) :
        dinProb μ (fun z => C₀ z ∧ E z) = dinProb μ (fun z => C₁ z ∧ E z) := by
      rw [dinProb_eq_sum, dinProb_eq_sum]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : μ.p z = 0
      · simp [hz]
      · rw [hiff z hz]
    have hden : dinProb μ C₀ = dinProb μ C₁ := by
      simpa only [and_true] using hprob (fun _ => True)
    change Real.exp (-((P.q₀ : ℝ) ^ 4)) ≤
      dinCond μ C₁ (fun z => BobRestrAgrees G z.2.2 z.1.2.2 f)
    change Real.exp (-((P.q₀ : ℝ) ^ 4)) ≤
      dinCond μ C₀ (fun z => BobRestrAgrees G z.2.2 z.1.2.2 f) at hgood
    unfold dinCond at hgood ⊢
    rw [← hprob _, ← hden]
    exact hgood

/-- `exp(-q⁴) ≤ 2^{-q}·exp(-q³)/4` for `q ≥ 2`: the bound on a good Bob fibre in
`exp_neg_three_q₀_cubed_le_dinCond_bobRestrAgrees` is at least Definition 6.49's threshold
`exp(-q₀⁴)` once `q₀ ≥ 2`.  The inequality fails at `q = 1`. -/
theorem exp_neg_fourth_le_transfer_threshold {q : ℝ} (hq : 2 ≤ q) :
    Real.exp (-(q ^ 4)) ≤ ((2 : ℝ) ^ (-q) * Real.exp (-(q ^ 3)) / 2) / 2 := by
  have hq0 : 0 ≤ q := by linarith
  have hcube : 4 * q ≤ q ^ 3 := by
    nlinarith [mul_nonneg hq0 (show 0 ≤ q ^ 2 - 4 by nlinarith)]
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hqlog : q * Real.log 2 ≤ q := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog2 hq0
  have hkey : (3 : ℝ) ≤ q ^ 4 - q ^ 3 - q * Real.log 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ q ^ 3 by positivity)]
  have hexp : (4 : ℝ) ≤ Real.exp (q ^ 4 - q ^ 3 - q * Real.log 2) := by
    linarith [Real.add_one_le_exp (q ^ 4 - q ^ 3 - q * Real.log 2)]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc
    Real.exp (-(q ^ 4)) * 2 * 2 = 4 * Real.exp (-(q ^ 4)) := by ring
    _ ≤ Real.exp (q ^ 4 - q ^ 3 - q * Real.log 2) * Real.exp (-(q ^ 4)) :=
      mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    _ = (2 : ℝ) ^ (-q) * Real.exp (-(q ^ 3)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

/-- **Lemma 6.51 of TR26-179 for `q₀ ≥ 2`.**  Assume Condition 3.9, `μ = D_in^+`, and that `F`
and `G` are `2^{-q₀}`-transferable.  Let `(p, Q)` be an Alice packet and zoom-in such that `Q` is
answerable (Definition 6.47) and the window-mass comparison `WindowMass` holds.  Then, conditioned
on Alice's packet `p` and `Q`, the Bob packet and critical index are pre-answerable
(Definition 6.49) with probability at least `4^{-ℓ₁²}`.

The hypothesis `hsmooth : WindowMass P.ell₁ μ p Q` compares, for every predicate on Alice's
unfolded subspace, its probability conditioned on the Alice packet and `Q` with its `zoomProb`
probability, up to `t^{-1/8}`.  A lower bound on the window mass does not supply it;
`IsSmooth.windowMass` derives it from the smoothness of Definition 6.43.  The hidden-prefix
independence used in the proof is `dInPlus_hiddenPrefix_factorization`. -/
theorem prob_preAnswerableBob_ge_of_two_le_q₀ {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2 * P.ell₁)
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos (betaNN P) (betaNN_le_one P))
    (htr : Transferable3 μ F G ((2 : ℝ) ^ (-(P.q₀ : ℝ))))
    (p : AlicePacket3 H P.k P.t) (Q : Submodule (ZMod 2) (PacketVec V P.k P.t))
    (hans : AnswerableAlice P.ell₁ P.q₀ F p Q)
    (hsmooth : WindowMass P.ell₁ μ p Q) (hq2 : 2 ≤ P.q₀) :
    (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2))
      ≤ dinCond μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q)
          (fun z => PreAnswerableBob P.q₀ μ G p (bobPacket3 z.2.2) z.critical Q) := by
  classical
  have hqell : P.q₀ + 1 ≤ P.ell₁ := by
    have hq1 : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast P.q₀_pos
    have hpow : (P.q₀ : ℝ) ≤ (P.q₀ : ℝ) ^ 7 := le_self_pow₀ hq1 (by norm_num)
    have hl := Params67.mul_q₀_pow_seven_le_ell₁ P
    have hreal : (P.q₀ : ℝ) + 1 ≤ (P.ell₁ : ℝ) := by linarith
    exact_mod_cast hreal
  have hfact : HiddenPrefixIndep μ := by
    rw [hμ]
    exact dInPlus_hiddenPrefix_factorization H P.k P.ell₁ P.ell₂ P.t P.s P.q₀
      hq₀ (by omega) P.ell₁_pos (betaNN P) (betaNN_le_one P)
  obtain ⟨W, f, hWle, hQW, hcodim, hwindow, hstep, hgood⟩ :=
    exp_neg_three_q₀_cubed_le_dinCond_bobRestrAgrees P hfact htr hsmooth hans hqell
  let good : DinSample H P.k P.t → Prop := fun z =>
    ((2 : ℝ) ^ (-(P.q₀ : ℝ)) * Real.exp (-((P.q₀ : ℝ) ^ 3)) / 2) / 2 ≤
      dinCond μ (fun w => ((alicePacket3 w.1 = p ∧ w.1.2.2 ≤ W) ∧ w.2.1 = Q) ∧
          (w.critical, bobPacket3 w.2.2) = (z.critical, bobPacket3 z.2.2))
        (fun w => BobRestrAgrees G w.2.2 w.1.2.2 f)
  have hmass : (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) ≤
      dinCond μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q) good := hgood
  rw [← dinCond_and_fiber_pos μ
    (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q)
    (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q)
    (fun z => (z.critical, bobPacket3 z.2.2)) good (fun _ hz => hz)] at hmass
  refine hmass.trans (dinCond_mono μ _ (fun z hz => ?_))
  obtain ⟨hg, hpos⟩ := hz
  refine preAnswerableBob_of_restriction P μ hμ G p (bobPacket3 z.2.2) z.critical Q W hWle
    hcodim.le ?_ f ?_
  · simpa only [and_assoc] using hpos
  · rw [dinCond_congr_cond μ (fun w => show
      (alicePacket3 w.1 = p ∧ w.2.1 = Q ∧
        (w.critical, bobPacket3 w.2.2) = (z.critical, bobPacket3 z.2.2) ∧ w.1.2.2 ≤ W) ↔
        (((alicePacket3 w.1 = p ∧ w.1.2.2 ≤ W) ∧ w.2.1 = Q) ∧
          (w.critical, bobPacket3 w.2.2) = (z.critical, bobPacket3 z.2.2)) from by tauto)]
    exact (exp_neg_fourth_le_transfer_threshold (by exact_mod_cast hq2)).trans hg

/-- The window of a pre-answerability witness contains `Q`: if `(pb, c, Q)` is pre-answerable
(Definition 6.49) under `D_in^+`, its witness `(W, f)` also satisfies `Q ≤ W`.  On the support
`Q ≤ L`, so if `Q ≰ W` the conditioning event `L ⊆ W` is null and the agreement bound
`exp(-q₀⁴) ≤ 0` fails. -/
theorem PreAnswerableBob.exists_window_containing {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ P.q₀_le
      P.ell₁_pos (betaNN P) (betaNN_le_one P))
    (G : BobTable3 V P.k P.t) (p : AlicePacket3 H P.k P.t)
    (pb : BobPacket3 V P.k P.t) (c : Fin P.t)
    (Q : Submodule (ZMod 2) (PacketVec V P.k P.t))
    (h : PreAnswerableBob P.q₀ μ G p pb c Q) :
    ∃ (W : Submodule (ZMod 2) (PacketVec V P.k P.t))
      (f : PacketVec V P.k P.t →ₗ[ZMod 2] ZMod 2),
      W ≤ bobPacketSpace pb ∧ Q ≤ W ∧ relCodim (bobPacketSpace pb) W ≤ P.q₀ ∧
      Real.exp (-((P.q₀ : ℝ) ^ 4)) ≤
        dinCond μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q ∧
            (z.critical, bobPacket3 z.2.2) = (c, pb) ∧ z.1.2.2 ≤ W)
          (fun z => BobRestrAgrees G z.2.2 z.1.2.2 f) := by
  obtain ⟨-, W, hW, hcodim, f, hagree⟩ := h
  refine ⟨W, f, hW, ?_, hcodim, hagree⟩
  have hqell : P.q₀ ≤ P.ell₁ := by
    have hq1 : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast P.q₀_pos
    have hpow : (P.q₀ : ℝ) ≤ (P.q₀ : ℝ) ^ 7 := le_self_pow₀ hq1 (by norm_num)
    have hl := Params67.mul_q₀_pow_seven_le_ell₁ P
    exact_mod_cast (show (P.q₀ : ℝ) ≤ (P.ell₁ : ℝ) from by linarith)
  by_contra hnot
  have hzero : dinProb μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q ∧
      (z.critical, bobPacket3 z.2.2) = (c, pb) ∧ z.1.2.2 ≤ W) = 0 := by
    rw [dinProb_eq_sum]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hc : alicePacket3 z.1 = p ∧ z.2.1 = Q ∧
        (z.critical, bobPacket3 z.2.2) = (c, pb) ∧ z.1.2.2 ≤ W
    · have hz : μ.p z = 0 := by
        by_contra hz
        have hQL := (le_of_mem_support_dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀
          P.q₀_le hqell P.ell₁_pos (betaNN P) (betaNN_le_one P) z
          (by rw [← hμ]; exact hz)).1
        rw [hc.2.1] at hQL
        exact hnot (hQL.trans hc.2.2.2)
      simp [hc, hz]
    · simp only [if_neg hc]
  have hcondzero : dinCond μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q ∧
        (z.critical, bobPacket3 z.2.2) = (c, pb) ∧ z.1.2.2 ≤ W)
      (fun z => BobRestrAgrees G z.2.2 z.1.2.2 f) = 0 := by
    rw [dinCond, hzero, div_zero]
  rw [hcondzero] at hagree
  exact (not_le.mpr (Real.exp_pos _)) hagree

/-- `3n ≤ 2^{2n}`, the `ℕ` step in `two_pow_mul_s_le_k`. -/
theorem three_mul_le_two_pow_two_mul (n : ℕ) : 3 * n ≤ 2 ^ (2 * n) := by
  induction n with
  | zero => simp
  | succ m ih =>
      have hpos : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
      have hstep : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]; ring
      rw [hstep]
      omega

/-- **Table 1 supplies the size hypothesis of Proposition 6.23**: `2^{2ℓ₁+2}·s ≤ k`.

Together with `numTriples_le_card_thinSet` (every thinned block keeps at least `k` vertices) this
gives the hypothesis `hsize` of `tv_condProb_sigmaAdv_le` at every point of the support of the
thinning, not only with high probability.

The chain is `2^{2ℓ₁+2}·s = 2^{2ℓ₁+2}·3ℓ₁ ≤ 2^{4ℓ₁+2}`, `ℓ₂ ≥ C q₂² ≥ 40 ℓ₁²` (as `ℓ₁ ≤ q₂`), and
`2^{4ℓ₁+2} ≤ exp(4ℓ₁+2) ≤ exp(40ℓ₁²) ≤ exp(exp ℓ₂) ≤ ε^{-C} exp(exp ℓ₂) ≤ k`
(as `ε ≤ 1` and `C > 0`). -/
theorem two_pow_mul_s_le_k {C : ℝ} (P : Condition39 C) : 2 ^ (2 * P.ell₁ + 2) * P.s ≤ P.k := by
  have hℓpos : 1 ≤ P.ell₁ := P.ell₁_pos
  have hℓ : (1 : ℝ) ≤ (P.ell₁ : ℝ) := by exact_mod_cast hℓpos
  -- ℕ side: `2^{2ℓ₁+2}·s ≤ 2^{4ℓ₁+2}`
  have hs : P.s = 3 * P.ell₁ := P.s_eq
  have hnat : 2 ^ (2 * P.ell₁ + 2) * P.s ≤ 2 ^ (4 * P.ell₁ + 2) := by
    rw [hs]
    calc 2 ^ (2 * P.ell₁ + 2) * (3 * P.ell₁)
        ≤ 2 ^ (2 * P.ell₁ + 2) * 2 ^ (2 * P.ell₁) :=
          Nat.mul_le_mul_left _ (three_mul_le_two_pow_two_mul P.ell₁)
      _ = 2 ^ (4 * P.ell₁ + 2) := by rw [← pow_add]; congr 1; ring
  -- ℝ side: `2^{4ℓ₁+2} ≤ k`
  have hq₂ : (0 : ℝ) ≤ (P.q₂ : ℝ) := Nat.cast_nonneg _
  have hℓq : (P.ell₁ : ℝ) ≤ (P.q₂ : ℝ) := P.ell₁_le_q₂
  have hℓ₂ : (40 : ℝ) * (P.ell₁ : ℝ) ^ 2 ≤ (P.ell₂ : ℝ) := by
    have h := P.ell₂_ge
    nlinarith [P.hC, sq_nonneg ((P.q₂ : ℝ) - (P.ell₁ : ℝ))]
  have hexpℓ₂ : (40 : ℝ) * (P.ell₁ : ℝ) ^ 2 ≤ Real.exp (P.ell₂ : ℝ) :=
    le_trans hℓ₂ (le_trans (by linarith [Real.add_one_le_exp (P.ell₂ : ℝ)]) le_rfl)
  have hlin : (4 : ℝ) * (P.ell₁ : ℝ) + 2 ≤ (40 : ℝ) * (P.ell₁ : ℝ) ^ 2 := by nlinarith
  have h2exp : (2 : ℝ) ^ ((4 : ℝ) * (P.ell₁ : ℝ) + 2)
      ≤ Real.exp ((4 : ℝ) * (P.ell₁ : ℝ) + 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
    nlinarith [Real.log_two_lt_d9, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hkR : (2 : ℝ) ^ ((4 : ℝ) * (P.ell₁ : ℝ) + 2) ≤ (P.k : ℝ) := by
    have hone : (1 : ℝ) ≤ P.ε ^ (-C) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos P.ε_pos P.ε_lt_one.le
        (by linarith [P.C_pos])
    have hkge := P.k_ge
    have hchain : Real.exp ((4 : ℝ) * (P.ell₁ : ℝ) + 2)
        ≤ Real.exp (Real.exp (P.ell₂ : ℝ)) := by
      rw [Real.exp_le_exp]; linarith
    nlinarith [Real.exp_pos (Real.exp (P.ell₂ : ℝ))]
  have hcast : ((2 : ℕ) ^ (4 * P.ell₁ + 2) : ℝ) = (2 : ℝ) ^ ((4 : ℝ) * (P.ell₁ : ℝ) + 2) := by
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) (4 * P.ell₁ + 2)]
    congr 1
    push_cast
    ring
  have hfin : (2 : ℕ) ^ (4 * P.ell₁ + 2) ≤ P.k := by
    have : ((2 : ℕ) ^ (4 * P.ell₁ + 2) : ℝ) ≤ (P.k : ℝ) := by rw [hcast]; exact hkR
    exact_mod_cast this
  exact le_trans hnat hfin

/-- On the support of `D_in^+`, every block of Bob's packet has at least `k` elements: thinning
keeps at least one vertex of each of the `k` triples. -/
theorem card_packet_ge_of_mem_support_dInPlus (H : Hypergraph3 V)
    (k ℓ₁ ℓ₂ t s q₀ : ℕ) (hq₀ : q₀ ≤ 2 * ℓ₁) (hℓ₁ : 1 ≤ ℓ₁)
    (β : NNReal) (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)]
    (z : DinSample H k t)
    (hz : (dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ).p z ≠ 0) :
    ∀ j, k ≤ ((bobPacket3 z.2.2).1 j).card := by
  classical
  rw [dInPlus] at hz
  obtain ⟨Es, -, hz⟩ := exists_of_bind_p_ne_zero hz
  obtain ⟨w, hw, hz⟩ := exists_of_bind_p_ne_zero hz
  obtain ⟨A, -, hzeq⟩ := exists_of_map_p_ne_zero hz
  rw [innerJoint] at hw
  obtain ⟨cm, hcm, hw⟩ := exists_of_bind_p_ne_zero hw
  obtain ⟨x, -, hweq⟩ := exists_of_map_p_ne_zero hw
  rw [FDist.prod_apply] at hcm
  have hm := (mul_ne_zero_iff.mp hcm).2
  intro j
  rw [← hzeq, ← hweq]
  change k ≤ (if j = cm.1 then (cm.2 j).1 else (tripledOf (Es j)).carrier).card
  split_ifs with hj
  · have hmid := ne_zero_of_pi_p_ne_zero hm j
    rw [midJoint] at hmid
    obtain ⟨T, hT, hmid⟩ := exists_of_bind_p_ne_zero hmid
    obtain ⟨B, -, hTeq⟩ := exists_of_map_p_ne_zero hmid
    have hset : (cm.2 j).1 = T.1 := (congrArg Prod.fst hTeq).symm
    rw [hset]
    rw [outerJoint] at hT
    obtain ⟨S, hS, hT⟩ := exists_of_bind_p_ne_zero hT
    obtain ⟨D, -, hSeq⟩ := exists_of_map_p_ne_zero hT
    have hset : T.1 = S := (congrArg Prod.fst hSeq).symm
    rw [hset]
    rw [thin] at hS
    obtain ⟨choices, -, hchoices⟩ := exists_of_map_p_ne_zero hS
    rw [← hchoices]
    simpa only [tripledOf_numTriples] using numTriples_le_card_thinSet (tripledOf (Es j)) choices
  · rw [Tripled.card_carrier, tripledOf_numTriples]
    omega

/-- On the support of `D_in^+`, every block of Bob's packet at a noncritical index has `3k`
elements: it is not thinned. -/
theorem card_packet_eq_of_ne_critical (H : Hypergraph3 V)
    (k ℓ₁ ℓ₂ t s q₀ : ℕ) (hq₀ : q₀ ≤ 2 * ℓ₁) (hℓ₁ : 1 ≤ ℓ₁)
    (β : NNReal) (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)]
    (z : DinSample H k t)
    (hz : (dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ).p z ≠ 0)
    (j : Fin t) (hj : j ≠ z.critical) :
    ((bobPacket3 z.2.2).1 j).card = 3 * k := by
  classical
  rw [dInPlus] at hz
  obtain ⟨Es, -, hz⟩ := exists_of_bind_p_ne_zero hz
  obtain ⟨w, hw, hz⟩ := exists_of_bind_p_ne_zero hz
  obtain ⟨A, -, hzeq⟩ := exists_of_map_p_ne_zero hz
  rw [innerJoint] at hw
  obtain ⟨cm, -, hw⟩ := exists_of_bind_p_ne_zero hw
  obtain ⟨x, -, hweq⟩ := exists_of_map_p_ne_zero hw
  rw [← hzeq, ← hweq] at hj ⊢
  change j ≠ cm.1 at hj
  change (if j = cm.1 then (cm.2 j).1 else (tripledOf (Es j)).carrier).card = 3 * k
  rw [ite_eq_right hj, Tripled.card_carrier, tripledOf_numTriples]

/-- On the support of `D_in^+`, a block of Bob's packet with cardinality other than `3k` sits at
the critical index. -/
theorem critical_eq_of_short_packet (H : Hypergraph3 V)
    (k ℓ₁ ℓ₂ t s q₀ : ℕ) (hq₀ : q₀ ≤ 2 * ℓ₁) (hℓ₁ : 1 ≤ ℓ₁)
    (β : NNReal) (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)]
    (z : DinSample H k t)
    (hz : (dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ).p z ≠ 0)
    (c : Fin t) (hc : ((bobPacket3 z.2.2).1 c).card ≠ 3 * k) :
    z.critical = c := by
  by_contra h
  exact hc (card_packet_eq_of_ne_critical H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ z hz c
    (Ne.symm h))

/-- If block `c` of the Bob packet `pb` has cardinality other than `3k`, then under `D_in^+`, for
every event `E` on the three spans `(L, Q, L')`,
`P[p ∧ pb ∧ E(L, Q, L')] = P[p ∧ pb] · P_A[E(σ_{[ℓ₁]}(A), σ_{[q₀]}(A), σ_{[ℓ₁+1]}(A))]`,
where `A` is uniform legal advice for `pb` at critical index `c`.  All three spans come from the
same advice.  The short block identifies the critical index (`critical_eq_of_short_packet`), and
the proof then applies `dinProb_dInPlus_packets_index`. -/
theorem dinProb_dInPlus_packets_of_short (H : Hypergraph3 V)
    (k ℓ₁ ℓ₂ t s q₀ : ℕ) (hq₀ : q₀ ≤ 2 * ℓ₁) (hℓ₁ : 1 ≤ ℓ₁)
    (β : NNReal) (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)]
    (p : AlicePacket3 H k t) (pb : BobPacket3 V k t) (c : Fin t)
    (hc : (pb.1 c).card ≠ 3 * k)
    (E : Submodule (ZMod 2) (PacketVec V k t) →
      Submodule (ZMod 2) (PacketVec V k t) →
      Submodule (ZMod 2) (PacketVec V k t) → Prop) :
    dinProb (dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ)
        (fun z => alicePacket3 z.1 = p ∧ bobPacket3 z.2.2 = pb ∧ E z.1.2.2 z.2.1 z.2.2.2.2)
      = dinProb (dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ)
          (fun z => alicePacket3 z.1 = p ∧ bobPacket3 z.2.2 = pb) *
        dinProb (uniformAdvice (ℓ := 2 * ℓ₁) (q := advLength (2 * ℓ₁) s) (critOne c) pb.1)
          (fun A => E (sigmaSub c ℓ₁ s ℓ₁ (by omega) A) (sigmaSub c ℓ₁ s q₀ hq₀ A)
            (sigmaSub c ℓ₁ s (ℓ₁ + 1) (by omega) A)) := by
  classical
  let μ := dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ
  have hcrit (z : DinSample H k t) (hz : μ.p z ≠ 0)
      (hpb : bobPacket3 z.2.2 = pb) : z.critical = c := by
    apply critical_eq_of_short_packet H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ z hz c
    rw [hpb]
    exact hc
  have hbase : dinProb μ (fun z => alicePacket3 z.1 = p ∧ bobPacket3 z.2.2 = pb) =
      dinProb μ (fun z => alicePacket3 z.1 = p ∧
        (z.critical, bobPacket3 z.2.2) = (c, pb)) :=
    dinProb_congr_support μ fun z hz => by
      constructor
      · rintro ⟨hp, hb⟩
        exact ⟨hp, Prod.ext (hcrit z hz hb) hb⟩
      · rintro ⟨hp, hb⟩
        exact ⟨hp, (Prod.mk.inj hb).2⟩
  calc
    _ = dinProb μ (fun z => alicePacket3 z.1 = p ∧
        (z.critical, bobPacket3 z.2.2) = (c, pb) ∧ E z.1.2.2 z.2.1 z.2.2.2.2) :=
      dinProb_congr_support μ fun z hz => by
        constructor
        · rintro ⟨hp, hb, hE⟩
          exact ⟨hp, Prod.ext (hcrit z hz hb) hb, hE⟩
        · rintro ⟨hp, hb, hE⟩
          exact ⟨hp, (Prod.mk.inj hb).2, hE⟩
    _ = _ := by
      change dinProb (dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ) _ = _
      rw [dinProb_dInPlus_packets_index, ← hbase]

/-- If block `c` of the Bob packet `pb` has cardinality other than `3k` and the event
`{Bob packet = pb} ∧ E(L, Q, L')` has positive probability under `D_in^+`, then conditioning on it
gives Alice's packet the same law as conditioning on `{Bob packet = pb}` alone.  This is the
marginal identity used before (6.24). -/
theorem dinCond_dInPlus_alicePacket_of_short (H : Hypergraph3 V)
    (k ℓ₁ ℓ₂ t s q₀ : ℕ) (hq₀ : q₀ ≤ 2 * ℓ₁) (hℓ₁ : 1 ≤ ℓ₁)
    (β : NNReal) (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)]
    (p : AlicePacket3 H k t) (pb : BobPacket3 V k t) (c : Fin t)
    (hc : (pb.1 c).card ≠ 3 * k)
    (E : Submodule (ZMod 2) (PacketVec V k t) →
      Submodule (ZMod 2) (PacketVec V k t) →
      Submodule (ZMod 2) (PacketVec V k t) → Prop)
    (hpos : 0 < dinProb (dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ)
      (fun z => bobPacket3 z.2.2 = pb ∧ E z.1.2.2 z.2.1 z.2.2.2.2)) :
    dinCond (dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ)
        (fun z => bobPacket3 z.2.2 = pb ∧ E z.1.2.2 z.2.1 z.2.2.2.2)
        (fun z => alicePacket3 z.1 = p)
      = dinCond (dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ)
          (fun z => bobPacket3 z.2.2 = pb) (fun z => alicePacket3 z.1 = p) := by
  classical
  let μ := dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ
  let a := dinProb
    (uniformAdvice (ℓ := 2 * ℓ₁) (q := advLength (2 * ℓ₁) s) (critOne c) pb.1)
    (fun A => E (sigmaSub c ℓ₁ s ℓ₁ (by omega) A) (sigmaSub c ℓ₁ s q₀ hq₀ A)
      (sigmaSub c ℓ₁ s (ℓ₁ + 1) (by omega) A))
  have hfact (pa : AlicePacket3 H k t) :
      dinProb μ (fun z => alicePacket3 z.1 = pa ∧ bobPacket3 z.2.2 = pb ∧
        E z.1.2.2 z.2.1 z.2.2.2.2) =
      dinProb μ (fun z => alicePacket3 z.1 = pa ∧ bobPacket3 z.2.2 = pb) * a :=
    dinProb_dInPlus_packets_of_short H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ pa pb c hc E
  have hden : dinProb μ (fun z => bobPacket3 z.2.2 = pb ∧ E z.1.2.2 z.2.1 z.2.2.2.2) =
      dinProb μ (fun z => bobPacket3 z.2.2 = pb) * a := by
    calc
      _ = ∑ pa, dinProb μ (fun z => (bobPacket3 z.2.2 = pb ∧
          E z.1.2.2 z.2.1 z.2.2.2.2) ∧ alicePacket3 z.1 = pa) :=
        (dinProb_fiberwise μ _ (fun z => alicePacket3 z.1)).symm
      _ = (∑ pa, dinProb μ (fun z => bobPacket3 z.2.2 = pb ∧
          alicePacket3 z.1 = pa)) * a := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun pa _ => ?_
        rw [dinProb_congr μ (fun z => show
          ((bobPacket3 z.2.2 = pb ∧ E z.1.2.2 z.2.1 z.2.2.2.2) ∧ alicePacket3 z.1 = pa) ↔
          (alicePacket3 z.1 = pa ∧ bobPacket3 z.2.2 = pb ∧ E z.1.2.2 z.2.1 z.2.2.2.2)
          from by tauto), hfact]
        congr 1
        exact dinProb_congr μ fun z => and_comm
      _ = _ := by rw [dinProb_fiberwise]
  have ha : a ≠ 0 := by
    intro ha
    change 0 < dinProb μ _ at hpos
    rw [hden, ha, mul_zero] at hpos
    exact (lt_irrefl 0) hpos
  have hnum : dinProb μ (fun z => (bobPacket3 z.2.2 = pb ∧
      E z.1.2.2 z.2.1 z.2.2.2.2) ∧ alicePacket3 z.1 = p) =
      dinProb μ (fun z => bobPacket3 z.2.2 = pb ∧ alicePacket3 z.1 = p) * a := by
    rw [dinProb_congr μ (fun z => show
      ((bobPacket3 z.2.2 = pb ∧ E z.1.2.2 z.2.1 z.2.2.2.2) ∧ alicePacket3 z.1 = p) ↔
      (alicePacket3 z.1 = p ∧ bobPacket3 z.2.2 = pb ∧ E z.1.2.2 z.2.1 z.2.2.2.2)
      from by tauto), hfact]
    congr 1
    exact dinProb_congr μ fun z => and_comm
  change dinProb μ _ / dinProb μ _ = dinProb μ _ / dinProb μ _
  rw [hnum, hden, mul_div_mul_right _ _ ha]

/-- The thinning `thin β E` keeps all `3·numTriples` vertices of `E` with probability exactly
`(1 - β)^{numTriples}`. -/
theorem prob_thin_full_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Tripled ι) (β : NNReal) (hβ : β ≤ 1) :
    dinProb (thin β hβ E) (fun S => S.card = 3 * E.numTriples) =
      (1 - (β : ℝ)) ^ E.numTriples := by
  classical
  have hevent : dinProb (thin β hβ E) (fun S => S.card = 3 * E.numTriples) =
      dinProb (thin β hβ E) (fun S => S = E.carrier) := by
    apply dinProb_congr_support
    intro S hS
    rw [thin] at hS
    obtain ⟨choices, -, hchoices⟩ := exists_of_map_p_ne_zero hS
    rw [← hchoices]
    constructor
    · intro h
      exact Finset.eq_of_subset_of_card_le (thinSet_subset_carrier E choices)
        (by rw [Tripled.card_carrier, h])
    · intro h
      rw [h, Tripled.card_carrier]
  rw [hevent, dinProb_eq_sum, Finset.sum_eq_single E.carrier]
  · simp only [ite_true]
    rw [← thinSet_const_none E, thin_apply_thinSet]
    simp only [thinChoice_none, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      NNReal.coe_pow, NNReal.coe_sub hβ, NNReal.coe_one]
  · intro S _ hS
    exact ite_eq_right hS
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Under `innerJoint`, the critical block of Bob's thinned packet keeps all `3k` vertices with
probability exactly `(1-β)^k`. -/
theorem prob_innerJoint_full_card (H : Hypergraph3 V) (k t ℓ₂ : ℕ)
    [NeZero t] (Es : EdgeSeq H k t) (β : NNReal) (hβ : β ≤ 1) :
    dinProb (innerJoint (fun j => tripledOf (Es j)) β hβ ℓ₂)
      (fun w => (w.2.2.1 w.1).card = 3 * k) = (1 - (β : ℝ)) ^ k := by
  classical
  let κ := fun j : Fin t => midJoint (tripledOf (Es j)) 0 0 β hβ ℓ₂
  have hmid (j : Fin t) :
      (κ j).map Prod.fst = thin β hβ (tripledOf (Es j)) := by
    rw [show κ j = midJoint (tripledOf (Es j)) 0 0 β hβ ℓ₂ from rfl,
      midJoint, FDist.map_bind]
    simp only [FDist.map_map, FDist.map_const]
    rw [FDist.bind_pure_comp, outerJoint, FDist.map_bind]
    simp only [FDist.map_map, FDist.map_const]
    exact FDist.bind_pure _
  have hmap :
      (innerJoint (fun j => tripledOf (Es j)) β hβ ℓ₂).map
        (fun w => w.2.2.1 w.1) =
      ((FDist.uniform (Fin t)).prod (FDist.pi κ)).map
        (fun cm => (cm.2 cm.1).1) := by
    rw [innerJoint, FDist.map_bind]
    simp only [FDist.map_map, ite_true]
    simp only [FDist.map_const]
    exact FDist.bind_pure_comp _ _
  rw [← dinProb_map (innerJoint (fun j => tripledOf (Es j)) β hβ ℓ₂)
    (fun w => w.2.2.1 w.1) (fun S => S.card = 3 * k), hmap, dinProb_map]
  have hcoord (j : Fin t) :
      dinProb (FDist.pi κ) (fun m => (m j).1.card = 3 * k) = (1 - (β : ℝ)) ^ k := by
    rw [← dinProb_map (FDist.pi κ) (fun m => m j) (fun T => T.1.card = 3 * k),
      FDist.pi_map_coord]
    rw [← dinProb_map (κ j) Prod.fst (fun S => S.card = 3 * k), hmid]
    exact prob_thin_full_card (tripledOf (Es j)) β hβ
  calc
    _ = ∑ j, ((FDist.uniform (Fin t)).p j : ℝ) *
        dinProb (FDist.pi κ) (fun m => (m j).1.card = 3 * k) := by
      rw [dinProb_eq_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dinProb_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases h : (m j).1.card = 3 * k
      · simp only [h, ite_true, FDist.prod_apply, NNReal.coe_mul]
      · simp only [h, ite_false, mul_zero]
    _ = _ := by
      simp_rw [hcoord]
      rw [← Finset.sum_mul, ← NNReal.coe_sum, (FDist.uniform (Fin t)).mass_one,
        NNReal.coe_one, one_mul]

/-- Under `D_in^+`, the probability that every block of Bob's packet has full size `3k` (so that
no block identifies the critical index by its size) is exactly `(1-β)^k`. -/
theorem dinProb_dInPlus_no_short (H : Hypergraph3 V)
    (k ℓ₁ ℓ₂ t s q₀ : ℕ) (hq₀ : q₀ ≤ 2 * ℓ₁) (hℓ₁ : 1 ≤ ℓ₁)
    (β : NNReal) (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] :
    dinProb (dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ)
      (fun z => ∀ j, ((bobPacket3 z.2.2).1 j).card = 3 * k) =
      (1 - (β : ℝ)) ^ k := by
  classical
  let μ := dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ
  have hmap : μ.map (fun z => (bobPacket3 z.2.2).1 z.critical) =
      (FDist.pi fun _ : Fin t => FDist.uniform (EdgeChoice H k)).bind fun Es =>
        (innerJoint (fun j => tripledOf (Es j)) β hβ ℓ₂).map
          (fun w => w.2.2.1 w.1) := by
    rw [show μ = dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ from rfl, dInPlus, FDist.map_bind]
    congr 1
    funext Es
    rw [FDist.map_bind]
    simp only [FDist.map_map, FDist.map_const]
    exact FDist.bind_pure_comp _ _
  calc
    _ = dinProb μ (fun z => ((bobPacket3 z.2.2).1 z.critical).card = 3 * k) := by
      apply dinProb_congr_support
      intro z hz
      constructor
      · exact fun h => h z.critical
      · intro h j
        by_cases hj : j = z.critical
        · rwa [hj]
        · exact card_packet_eq_of_ne_critical H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ z hz j hj
    _ = _ := by
      rw [← dinProb_map μ (fun z => (bobPacket3 z.2.2).1 z.critical)
        (fun S => S.card = 3 * k), hmap, dinProb_bind]
      simp_rw [dinProb_map, prob_innerJoint_full_card]
      rw [← Finset.sum_mul, ← NNReal.coe_sum,
        (FDist.pi fun _ : Fin t => FDist.uniform (EdgeChoice H k)).mass_one,
        NNReal.coe_one, one_mul]

/-- Under Condition 3.9, where `β = k^{-3/4}`, the event that every block of Bob's packet has full
size `3k` has `D_in^+`-mass at most `exp(-k^{1/4})`. -/
theorem dinProb_dInPlus_no_short_le {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} [NeZero P.t] [Nonempty (EdgeChoice H P.k)] :
    dinProb (dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ P.q₀_le P.ell₁_pos
      (betaNN P) (betaNN_le_one P))
      (fun z => ∀ j, ((bobPacket3 z.2.2).1 j).card = 3 * P.k) ≤
      Real.exp (-((P.k : ℝ) ^ ((1 : ℝ) / 4))) := by
  rw [dinProb_dInPlus_no_short]
  change (1 - P.β) ^ P.k ≤ _
  have hβ : 0 ≤ 1 - P.β := sub_nonneg.mpr P.β_le_one
  have hk : 0 < (P.k : ℝ) := Nat.cast_pos.mpr P.k_pos
  have hprod : (P.k : ℝ) * P.β = (P.k : ℝ) ^ ((1 : ℝ) / 4) := by
    calc
      _ = (P.k : ℝ) ^ (1 : ℝ) * (P.k : ℝ) ^ (-(3 : ℝ) / 4) := by
        rw [Real.rpow_one, P.β_eq]
      _ = _ := by rw [← Real.rpow_add hk]; norm_num
  calc
    _ ≤ Real.exp (-P.β) ^ P.k :=
      pow_le_pow_left₀ hβ (Real.one_sub_le_exp_neg P.β) _
    _ = _ := by rw [← Real.exp_nat_mul, mul_neg, hprod]

/-- If `PreAnswerableBob` holds at `(p, pb, c, Q)`, every block of Bob's packet `pb` has at least
`k` vertices: the event has positive `D_in^+`-mass, and `card_packet_ge_of_mem_support_dInPlus`
bounds the blocks on the support. -/
theorem PreAnswerableBob.card_packet_ge {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ P.q₀_le
      P.ell₁_pos (betaNN P) (betaNN_le_one P))
    (G : BobTable3 V P.k P.t) (p : AlicePacket3 H P.k P.t)
    (pb : BobPacket3 V P.k P.t) (c : Fin P.t)
    (Q : Submodule (ZMod 2) (PacketVec V P.k P.t))
    (h : PreAnswerableBob P.q₀ μ G p pb c Q) : ∀ j, P.k ≤ (pb.1 j).card := by
  classical
  intro j
  by_contra hbad
  have hzero : dinProb μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q ∧
      (z.critical, bobPacket3 z.2.2) = (c, pb)) = 0 := by
    rw [dinProb_eq_sum]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hc : alicePacket3 z.1 = p ∧ z.2.1 = Q ∧
        (z.critical, bobPacket3 z.2.2) = (c, pb)
    · have hz : μ.p z = 0 := by
        by_contra hz
        have hk := card_packet_ge_of_mem_support_dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀
          P.q₀_le P.ell₁_pos (betaNN P) (betaNN_le_one P) z (by rw [← hμ]; exact hz) j
        rw [(Prod.mk.inj hc.2.2).2] at hk
        exact hbad hk
      simp only [ite_eq_left hc, hz, NNReal.coe_zero]
    · simp only [ite_eq_right hc]
  exact (ne_of_gt h.1) hzero



/-- If `PreAnswerableBob` holds at `(p, pb, c, Q)`, every block of `pb` other than the critical
index `c` has full size `3k`. -/
theorem PreAnswerableBob.noncritical_card {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ P.q₀_le
      P.ell₁_pos (betaNN P) (betaNN_le_one P))
    (G : BobTable3 V P.k P.t) (p : AlicePacket3 H P.k P.t)
    (pb : BobPacket3 V P.k P.t) (c : Fin P.t)
    (Q : Submodule (ZMod 2) (PacketVec V P.k P.t))
    (h : PreAnswerableBob P.q₀ μ G p pb c Q) :
    ∀ j, j ≠ c → (pb.1 j).card = 3 * P.k := by
  classical
  have hp := h.1
  rw [dinProb_eq_sum] at hp
  rw [Finset.sum_pos_iff_of_nonneg] at hp
  · obtain ⟨z, -, hz⟩ := hp
    split_ifs at hz with hevent
    · have hz0 : μ.p z ≠ 0 := by exact_mod_cast (ne_of_gt hz)
      obtain ⟨hc,hpb⟩ := Prod.mk.inj hevent.2.2
      intro j hj
      have heq := card_packet_eq_of_ne_critical H P.k P.ell₁ P.ell₂ P.t P.s P.q₀
        P.q₀_le P.ell₁_pos (betaNN P) (betaNN_le_one P) z
        (by rw [← hμ]; exact hz0) j (by rwa [hc])
      rw [hpb] at heq
      exact heq
    · exact (lt_irrefl 0 hz).elim
  · intro z _
    split_ifs <;> positivity

/-- Raw versus saturated advice, conditioned on both the prefix span (`Mspan … (lowSpace p) = Q`)
and the window (`Mspan … (lowSpace e) ≤ W`): for every event `Ev` the two conditional
probabilities differ by at most `4·2^{w(d-p)}·deltaSat`, where `w` is the codimension of `W` in
`packetSpace Es`. The proof bounds the window probability below by `2^{-w(d-p)}/4`, using the
full-span containment event `σ(𝒜) ≤ W`, and divides the saturation-failure bound by it. -/
theorem abs_condProb_advice_prefix_window_sub_sat_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {t p e d s w : ℕ}
    {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJne : J.Nonempty) (hJ : J ≠ Finset.univ) (hEs : ∀ j, (Es j).Nonempty)
    (hpd : p < d) (hed : e ≤ d)
    (hs : d + w ≤ s)
    (hn : ∀ c ∈ J, ((2 ^ d - 1) * s) ≤ (Es c).card)
    {Q W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hQ : MGr J Es p (2 ^ (d - p) * s) Q) (hW : W ≤ packetSpace Es) (hQW : Q ≤ W)
    (hcodim : Module.finrank (ZMod 2) W + w = Module.finrank (ZMod 2) (packetSpace Es))
    (Ev : MixedAdvice ι t d (advLength d (s)) → Prop) :
    |condProb (adviceFinset (q := advLength d (s)) J Es)
        (fun A => Mspan J (s) A (lowSpace hpd.le) = Q ∧
          Mspan J (s) A (lowSpace hed) ≤ W) Ev -
      condProb (satAdviceFinset (q := advLength d (s)) d (s) J Es)
        (fun A => Mspan J (s) A (lowSpace hpd.le) = Q ∧
          Mspan J (s) A (lowSpace hed) ≤ W) Ev|
      ≤ 4 * (2 : ℝ) ^ (w * (d - p)) * deltaSat J Es (((2 ^ d - 1) * s)) := by
  classical
  obtain ⟨R, hdvd, hsd⟩ : ∃ R : ℕ, 2 ^ d ∣ R ∧ satMult R d = s :=
    ⟨2 ^ d * s, ⟨s, rfl⟩, satMult_of_eq rfl⟩
  subst hsd
  change ∀ c ∈ J, satMass R d ≤ (Es c).card at hn
  have hQcode : CodeAt J Es R p Q := by
    change MGr J Es p (satMult R p) Q
    rw [satMult_of_le hpd.le hdvd]
    exact hQ
  let S := adviceFinset (ι := ι) (ℓ := d) (q := advLength d (satMult R d)) J Es
  let C := fun A : MixedAdvice ι t d (advLength d (satMult R d)) =>
    Mspan J (satMult R d) A (lowSpace hpd.le) = Q
  let D := fun A : MixedAdvice ι t d (advLength d (satMult R d)) =>
    Mspan J (satMult R d) A (lowSpace hed) ≤ W
  let F := fun A : MixedAdvice ι t d (advLength d (satMult R d)) =>
    ¬ IsSatAdvice d (satMult R d) J Es A
  have hraw := condProb_prefixSpan_of_raw hpd hdvd hQcode
    (fun A => sigmaAdv J (satMult R d) A ≤ W)
    (fun A' hA'sat hA'Q => prob_raw_sigmaAdv_le_bounds hJne hJ hEs hpd hdvd
      (by omega) hW hcodim A' hA'sat (hA'Q ▸ hQW))
  have hfail := (condProb_prefixSpan_of_raw hpd hdvd hQcode F
    (lo := 0) (hi := deltaSat J Es (satMass R d))
    (fun A' hA'sat _ => ⟨condProb_nonneg _ _ _, prob_not_satAdvice_le hpd hdvd hn A' hA'sat⟩)).2
  have hwin : (1 / 2 : ℝ) ^ (w * (d - p)) / 4 ≤ condProb S C D := by
    have herr := one_add_pow_sub_one_le (ℓ := d) (q₀ := p) hs
    have hmono : condProb S C (fun A => sigmaAdv J (satMult R d) A ≤ W) ≤ condProb S C D := by
      apply condProb_mono
      intro A _ _ hAW
      apply le_trans (show Mspan J (satMult R d) A (lowSpace hed) ≤ sigmaAdv J (satMult R d) A from ?_) hAW
      rw [sigmaAdv_eq_Mspan_top]
      exact Submodule.map_mono le_top
    have hpw : 0 < (1 / 2 : ℝ) ^ (w * (d - p)) := by positivity
    dsimp only [S, C] at hmono ⊢
    nlinarith [hraw.1, hmono, hpw]
  have hchain : condProb S (fun A => C A ∧ D A) F * condProb S C D =
      condProb S C (fun A => D A ∧ F A) := by
    have hh := condProb_mul_finsetProb (S.filter C) D F
    simpa only [condProb_eq_finsetProb, Finset.filter_filter] using hh
  have hmono : condProb S C (fun A => D A ∧ F A) ≤ condProb S C F := by
    exact condProb_mono S C (fun _ _ _ h => h.2)
  have hbound : condProb S (fun A => C A ∧ D A) F ≤
      4 * (2 : ℝ) ^ (w * (d - p)) * deltaSat J Es (satMass R d) := by
    have hnonneg := condProb_nonneg S (fun A => C A ∧ D A) F
    have hprod := mul_le_mul_of_nonneg_left hwin hnonneg
    have hden : 0 < (1 / 2 : ℝ) ^ (w * (d - p)) / 4 := by positivity
    have hnum : condProb S (fun A => C A ∧ D A) F *
        ((1 / 2 : ℝ) ^ (w * (d - p)) / 4) ≤ deltaSat J Es (satMass R d) := by
      linarith [hchain, hmono, hfail]
    have hquot := (le_div_iff₀ hden).2 hnum
    calc
      _ ≤ deltaSat J Es (satMass R d) / ((1 / 2 : ℝ) ^ (w * (d - p)) / 4) := hquot
      _ = _ := by simp [div_eq_mul_inv, inv_pow]; ring
  exact (abs_condProb_advice_sub_satAdvice_le J Es (fun A => C A ∧ D A) Ev).trans hbound


/-- Under Condition 3.9, `C·q₀ ≤ ℓ₁`. Table 1 gives `ℓ₁ ≥ C log₂(1/τ₀)`, and
`τ₀ ≤ τ_{2q₀} ≤ exp(-q₀^C)` gives `log₂(1/τ₀) ≥ q₀^C ≥ q₀`. -/
theorem C_mul_q₀_le_ell₁ {C : ℝ} (P : Condition39 C) : C * (P.q₀ : ℝ) ≤ (P.ell₁ : ℝ) := by
  have hCpos : 0 < C := P.C_pos
  have hq₀1 : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast P.q₀_pos
  have hτ0pos : 0 < P.τ 0 := P.τ_pos 0 (by omega)
  have hτ0 : P.τ 0 ≤ Real.exp (-((P.q₀ : ℝ) ^ C)) :=
    le_trans (P.τ_zero_le (le_refl (2 * P.q₀))) P.τ_top_le
  have hpow : (P.q₀ : ℝ) ≤ (P.q₀ : ℝ) ^ C := by
    have := Real.rpow_le_rpow_of_exponent_le hq₀1 P.one_le_C
    simpa using this
  have hpownn : (0 : ℝ) ≤ (P.q₀ : ℝ) ^ C := Real.rpow_nonneg (by linarith) C
  have hlog : (P.q₀ : ℝ) ^ C ≤ Real.log (1 / P.τ 0) := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log hτ0pos hτ0
    rw [Real.log_exp] at this
    linarith
  have hlogb : (P.q₀ : ℝ) ^ C ≤ Real.logb 2 (1 / P.τ 0) := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
    nlinarith [Real.log_two_lt_d9]
  calc C * (P.q₀ : ℝ) ≤ C * (P.q₀ : ℝ) ^ C := by nlinarith
    _ ≤ C * Real.logb 2 (1 / P.τ 0) := by nlinarith
    _ ≤ (P.ell₁ : ℝ) := P.ell₁_ge

/-- `q₀ ≤ ℓ₁`, a consequence of `C_mul_q₀_le_ell₁` and `C ≥ 1`. -/
theorem q₀_le_ell₁ {C : ℝ} (P : Condition39 C) : P.q₀ ≤ P.ell₁ := by
  have h := C_mul_q₀_le_ell₁ P
  have hq₀ : (0 : ℝ) ≤ (P.q₀ : ℝ) := Nat.cast_nonneg _
  have hle : (P.q₀ : ℝ) ≤ (P.ell₁ : ℝ) := by nlinarith [P.one_le_C]
  exact_mod_cast hle


/-- Under Condition 3.9 (`s = 3ℓ₁`), `6ℓ₁² + 2ℓ₁ + 6 ≤ 2^{2ℓ₁+2}·s`: the arithmetic step of
`two_pow_window_mul_two_rpow_neg_card_le`. -/
theorem six_mul_sq_add_le {C : ℝ} (P : Condition39 C) :
    6 * P.ell₁ ^ 2 + 2 * P.ell₁ + 6 ≤ 2 ^ (2 * P.ell₁ + 2) * P.s := by
  have hℓ : 1 ≤ P.ell₁ := P.ell₁_pos
  have hpow : 2 * P.ell₁ < 2 ^ (2 * P.ell₁) := Nat.lt_two_pow_self
  have hs : P.s = 3 * P.ell₁ := P.s_eq
  have hexp : 2 ^ (2 * P.ell₁ + 2) = 4 * 2 ^ (2 * P.ell₁) := by
    rw [pow_add]; ring
  rw [hexp, hs]
  nlinarith [hpow, hℓ]

/-- **The saturation error at the conditioning of Lemma 6.25.** Under Condition 3.9, if
`2^{2ℓ₁+2}·s ≤ m` and `w ≤ q₀ ≤ ℓ₁`, then `4·2^{w(ℓ₁+1-q₀)}·2^{-m/2} ≤ 4^{-ℓ₁²}/2`.

In `PreAnswerableBob.exists_sat_window`, `m` is the size of the critical block, `2^{-m/2}` bounds
`deltaSat` (`deltaSat_le_sum_rpow`), and `4·2^{w(ℓ₁+1-q₀)}` is the factor that
`abs_condProb_advice_prefix_window_sub_sat_le` loses by dividing by the window mass
`P_raw[σ(𝒜_{[ℓ₁]}) ⊆ W | σ(𝒜_{[q₀]}) = Q] ≥ 2^{-w(ℓ₁+1-q₀)}/4`. The bound shows this extra
conditioning needs no new row of Table 1. The exponent arithmetic uses
`w(ℓ₁+1-q₀) ≤ ℓ₁² + ℓ₁` and `m ≥ 6ℓ₁² + 2ℓ₁ + 6` (`six_mul_sq_add_le`), which give exactly
`-2ℓ₁² - 1`. -/
theorem two_pow_window_mul_two_rpow_neg_card_le {C : ℝ} (P : Condition39 C) {m w : ℕ}
    (hm : 2 ^ (2 * P.ell₁ + 2) * P.s ≤ m) (hw : w ≤ P.q₀) (hq : P.q₀ ≤ P.ell₁) :
    4 * (2 : ℝ) ^ (w * (P.ell₁ + 1 - P.q₀)) * (2 : ℝ) ^ (-(m : ℝ) / 2)
      ≤ (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) / 2 := by
  have hnat : 6 * P.ell₁ ^ 2 + 2 * P.ell₁ + 6 ≤ m := le_trans (six_mul_sq_add_le P) hm
  have hmcast : 6 * (P.ell₁ : ℝ) ^ 2 + 2 * (P.ell₁ : ℝ) + 6 ≤ (m : ℝ) := by exact_mod_cast hnat
  have hEnat : w * (P.ell₁ + 1 - P.q₀) ≤ P.ell₁ ^ 2 + P.ell₁ := by
    calc w * (P.ell₁ + 1 - P.q₀) ≤ P.q₀ * (P.ell₁ + 1) := Nat.mul_le_mul hw (by omega)
      _ ≤ P.ell₁ * (P.ell₁ + 1) := Nat.mul_le_mul hq (le_refl _)
      _ = P.ell₁ ^ 2 + P.ell₁ := by ring
  have hEcast : ((w * (P.ell₁ + 1 - P.q₀) : ℕ) : ℝ) ≤ (P.ell₁ : ℝ) ^ 2 + (P.ell₁ : ℝ) := by
    exact_mod_cast hEnat
  have hpowE : (2 : ℝ) ^ (w * (P.ell₁ + 1 - P.q₀))
      = (2 : ℝ) ^ ((w * (P.ell₁ + 1 - P.q₀) : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
  have hRHS : (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) / 2 = (2 : ℝ) ^ (-2 * (P.ell₁ : ℝ) ^ 2 - 1) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_one]
    congr 2
    push_cast
    ring
  rw [hpowE, hRHS, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num,
    ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  linarith

/-- From `PreAnswerableBob` at `(p, pb, c, Q)` with `Q ∈ MGr_c(ℰ', q₀, 2^{2ℓ₁-q₀}s)`: there are a
zoom-out `W ⊇ Q` of `bobPacketSpace pb` of relative codimension at most `q₀` and a functional `f`
such that, under the uniform law on saturated advice for `MGr(ℰ', ℓ₁+1, m)` with
`m = 2^{ℓ₁-1}s`, conditioned on the prefix span being `Q` and the `ℓ₁`-dimensional lower span lying
in `W`, Bob's answer at the top span restricted to the lower span agrees with `f` with probability
at least `exp(-q₀⁴)/2`.

The proof identifies the `D_in^+` conditional law with the raw advice law
(`dinCond_dInPlus_packets_index`), passes to saturated advice with
`abs_condProb_advice_prefix_window_sub_sat_le`, and absorbs the error with
`two_pow_window_mul_two_rpow_neg_card_le`. -/
theorem PreAnswerableBob.exists_sat_window {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2 * P.ell₁)
    (G : BobTable3 V P.k P.t) (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos (betaNN P) (betaNN_le_one P))
    (p : AlicePacket3 H P.k P.t)
    (pb : BobPacket3 V P.k P.t) (Q : Submodule (ZMod 2) (PacketVec V P.k P.t))
    (c : Fin P.t)
    (hMGr : MGr (critOne c) pb.1 P.q₀ (2 ^ (2 * P.ell₁ - P.q₀) * P.s) Q)
    (h : PreAnswerableBob P.q₀ μ G p pb c Q) :
    let m := 2 ^ (2 * P.ell₁ - (P.ell₁ + 1)) * P.s
    ∃ (W : Submodule (ZMod 2) (PacketVec V P.k P.t))
      (f : PacketVec V P.k P.t →ₗ[ZMod 2] ZMod 2),
      W ≤ bobPacketSpace pb ∧ Q ≤ W ∧ relCodim (bobPacketSpace pb) W ≤ P.q₀ ∧
      Real.exp (-((P.q₀ : ℝ) ^ 4)) / 2 ≤
        condProb (satAdviceFinset (q := advLength (P.ell₁ + 1) m) (P.ell₁ + 1) m (critOne c) pb.1)
          (fun A => sigmaAdv (critOne c) (2 ^ (P.ell₁ + 1 - P.q₀) * m)
              (subAdvice ((q₀_le_ell₁ P).trans (Nat.le_succ P.ell₁))
                (advLength_sub_le ((q₀_le_ell₁ P).trans (Nat.le_succ P.ell₁))) A) = Q ∧
            sigmaAdv (critOne c) (2 ^ (P.ell₁ + 1 - P.ell₁) * m)
              (subAdvice (Nat.le_succ P.ell₁) (advLength_sub_le (Nat.le_succ P.ell₁)) A) ≤ W)
          (fun A => BobRestrAgrees G (pb.1, pb.2, sigmaAdv (critOne c) m A)
            (sigmaAdv (critOne c) (2 ^ (P.ell₁ + 1 - P.ell₁) * m)
              (subAdvice (Nat.le_succ P.ell₁) (advLength_sub_le (Nat.le_succ P.ell₁)) A)) f) := by
  obtain ⟨W, f, hW, hQW, hcodim, hagree⟩ :=
    h.exists_window_containing P μ hμ G p pb c Q
  have hcard := h.card_packet_ge P μ hμ G p pb c Q
  have hEs : ∀ j, (pb.1 j).Nonempty := fun j =>
    Finset.card_pos.mp (lt_of_lt_of_le P.k_pos (hcard j))
  have hsize : ∀ j, 2 ^ (2 * P.ell₁ + 2) * P.s ≤ (pb.1 j).card :=
    fun j => (two_pow_mul_s_le_k P).trans (hcard j)
  have hpacket : 0 < dinProb μ
      (fun z => alicePacket3 z.1 = p ∧ (z.critical, bobPacket3 z.2.2) = (c, pb)) :=
    lt_of_lt_of_le h.1 (dinProb_mono μ fun z hz => ⟨hz.1, hz.2.2⟩)
  rw [dinCond_congr_cond μ (fun z => show
    (alicePacket3 z.1 = p ∧ z.2.1 = Q ∧
        (z.critical, bobPacket3 z.2.2) = (c, pb) ∧ z.1.2.2 ≤ W) ↔
      (alicePacket3 z.1 = p ∧ (z.critical, bobPacket3 z.2.2) = (c, pb) ∧
        (z.2.1 = Q ∧ z.1.2.2 ≤ W)) from by tauto)] at hagree
  rw [hμ] at hpacket hagree
  rw [dinCond_dInPlus_packets_index H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀
    P.ell₁_pos (betaNN P) (betaNN_le_one P) p pb c _ _ hpacket] at hagree
  have h₁ : P.ell₁ + 1 ≤ 2 * P.ell₁ := by have := P.ell₁_pos; omega
  have hqell : P.q₀ + 1 ≤ P.ell₁ := by
    have hq1 : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast P.q₀_pos
    have hpow : (P.q₀ : ℝ) ≤ (P.q₀ : ℝ) ^ 7 := le_self_pow₀ hq1 (by norm_num)
    have hl := Params67.mul_q₀_pow_seven_le_ell₁ P
    exact_mod_cast (show (P.q₀ : ℝ) + 1 ≤ (P.ell₁ : ℝ) from by linarith)
  have hqsmall : P.q₀ ≤ P.ell₁ + 1 := by omega
  let m := 2 ^ (2 * P.ell₁ - (P.ell₁ + 1)) * P.s
  have hsmall : Real.exp (-((P.q₀ : ℝ) ^ 4)) ≤ dinCond
      (uniformAdvice (ℓ := P.ell₁ + 1) (q := advLength (P.ell₁ + 1) m) (critOne c) pb.1)
      (fun A => sigmaAdv (critOne c) (2 ^ (P.ell₁ + 1 - P.q₀) * m)
          (subAdvice hqsmall (advLength_sub_le hqsmall) A) = Q ∧
        sigmaAdv (critOne c) (2 ^ (P.ell₁ + 1 - P.ell₁) * m)
          (subAdvice (by omega : P.ell₁ ≤ P.ell₁ + 1)
            (advLength_sub_le (by omega : P.ell₁ ≤ P.ell₁ + 1)) A) ≤ W)
      (fun A => BobRestrAgrees G (pb.1, pb.2, sigmaAdv (critOne c) m A)
        (sigmaAdv (critOne c) (2 ^ (P.ell₁ + 1 - P.ell₁) * m)
          (subAdvice (by omega : P.ell₁ ≤ P.ell₁ + 1)
            (advLength_sub_le (by omega : P.ell₁ ≤ P.ell₁ + 1)) A)) f) := by
    dsimp only [m]
    rw [← map_subAdvice_uniformAdvice_dInPlus c pb.1 h₁]
    unfold dinCond
    rw [dinProb_map, dinProb_map]
    simp only [sigmaAdv_subAdvice_subAdvice_eq_sigmaSub]
    exact hagree
  let w := relCodim (bobPacketSpace pb) W
  have hw : w ≤ P.q₀ := hcodim
  have hs : P.ell₁ + 1 + w ≤ m := by
    have hs₁ : P.s ≤ m := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have hs₃ := P.s_eq
    have hell := P.ell₁_pos
    omega
  have hQshort : MGr (critOne c) pb.1 P.q₀ (2 ^ (P.ell₁ + 1 - P.q₀) * m) Q := by
    convert hMGr using 1
    dsimp only [m]
    rw [← mul_assoc, ← pow_add]
    congr 2
    omega
  have hmass : (2 ^ (P.ell₁ + 1) - 1) * m ≤ 2 ^ (2 * P.ell₁ + 2) * P.s := by
    calc
      (2 ^ (P.ell₁ + 1) - 1) * m ≤ 2 ^ (P.ell₁ + 1) * m :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = 2 ^ (2 * P.ell₁) * P.s := by
        dsimp only [m]
        rw [← mul_assoc, ← pow_add]
        congr 2
        omega
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hn : ∀ j ∈ critOne c, ((2 ^ (P.ell₁ + 1) - 1) * m) ≤ (pb.1 j).card :=
    fun j _ => hmass.trans (hsize j)
  have hcw : Module.finrank (ZMod 2) W + w = Module.finrank (ZMod 2) (bobPacketSpace pb) :=
    Nat.add_sub_of_le (Submodule.finrank_mono hW)
  have hJuniv : critOne c ≠ Finset.univ := by
    intro hj
    have ht := congrArg Finset.card hj
    simp only [critOne, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at ht
    have htR : 1 < (P.t : ℝ) := by
      have hk : (0 : ℝ) < (P.k : ℝ) := by exact_mod_cast P.k_pos
      exact (Real.one_lt_exp_iff.mpr (mul_pos P.C_pos (pow_pos hk 4))).trans_le P.t_ge
    exact (ne_of_lt htR) (by exact_mod_cast ht)
  let Cadv := fun A : MixedAdvice (VertexIndex V P.k) P.t (P.ell₁ + 1)
      (advLength (P.ell₁ + 1) m) =>
    Mspan (critOne c) m A (lowSpace hqsmall) = Q ∧
      Mspan (critOne c) m A (lowSpace (Nat.le_succ P.ell₁)) ≤ W
  let Evadv := fun A : MixedAdvice (VertexIndex V P.k) P.t (P.ell₁ + 1)
      (advLength (P.ell₁ + 1) m) =>
    BobRestrAgrees G (pb.1, pb.2, sigmaAdv (critOne c) m A)
      (Mspan (critOne c) m A (lowSpace (Nat.le_succ P.ell₁))) f
  have hcmp : |condProb (adviceFinset (q := advLength (P.ell₁ + 1) m) (critOne c) pb.1) Cadv Evadv -
      condProb (satAdviceFinset (P.ell₁ + 1) m (critOne c) pb.1) Cadv Evadv| ≤
      4 * (2 : ℝ) ^ (w * (P.ell₁ + 1 - P.q₀)) * deltaSat (critOne c) pb.1 (((2 ^ (P.ell₁ + 1) - 1) * m)) := by
    exact abs_condProb_advice_prefix_window_sub_sat_le
      (e := P.ell₁) ⟨c, Finset.mem_singleton_self c⟩ hJuniv hEs
      (by omega : P.q₀ < P.ell₁ + 1) (Nat.le_succ P.ell₁) hs hn hQshort hW hQW hcw Evadv

  have hQspan (A : MixedAdvice (VertexIndex V P.k) P.t (P.ell₁ + 1)
      (advLength (P.ell₁ + 1) m)) :=
    Mspan_lowSpace (critOne c) m hqsmall (advLength_sub_le hqsmall) le_rfl A
  have hLspan (A : MixedAdvice (VertexIndex V P.k) P.t (P.ell₁ + 1)
      (advLength (P.ell₁ + 1) m)) :=
    Mspan_lowSpace (critOne c) m (Nat.le_succ P.ell₁) (advLength_sub_le (Nat.le_succ P.ell₁)) le_rfl A
  have hraw : Real.exp (-((P.q₀ : ℝ) ^ 4)) ≤
      condProb (adviceFinset (q := advLength (P.ell₁ + 1) m) (critOne c) pb.1) Cadv Evadv := by
    have hh : Real.exp (-((P.q₀ : ℝ) ^ 4)) ≤
        dinCond (uniformAdvice (ℓ := P.ell₁ + 1) (q := advLength (P.ell₁ + 1) m) (critOne c) pb.1) Cadv Evadv := by
      simpa only [Cadv, Evadv, hQspan, hLspan] using hsmall
    unfold dinCond at hh
    simp only [dinProb, uniformAdvice, prob_uniformOnFinset] at hh
    change Real.exp (-((P.q₀ : ℝ) ^ 4)) ≤
      finsetProb (adviceFinset (q := advLength (P.ell₁ + 1) m) (critOne c) pb.1)
          (fun A => Cadv A ∧ Evadv A) /
        finsetProb (adviceFinset (q := advLength (P.ell₁ + 1) m) (critOne c) pb.1) Cadv at hh
    have hCne : finsetProb (adviceFinset (q := advLength (P.ell₁ + 1) m) (critOne c) pb.1) Cadv ≠ 0 := by
      intro hz
      rw [hz, div_zero] at hh
      exact (not_le.mpr (Real.exp_pos _)) hh
    rwa [(div_eq_iff hCne).mpr (condProb_mul_finsetProb _ Cadv Evadv).symm] at hh
  have hsat : Real.exp (-((P.q₀ : ℝ) ^ 4)) -
      4 * (2 : ℝ) ^ (w * (P.ell₁ + 1 - P.q₀)) *
        deltaSat (critOne c) pb.1 ((2 ^ (P.ell₁ + 1) - 1) * m) ≤
      condProb (satAdviceFinset (P.ell₁ + 1) m (critOne c) pb.1) Cadv Evadv := by
    linarith [(abs_le.mp hcmp).2]

  have hfactor : 2 ^ (P.ell₁ + 1 + 2) * m = 2 ^ (2 * P.ell₁ + 2) * P.s := by
    dsimp only [m]
    rw [← mul_assoc, ← pow_add]
    congr 2
    omega
  have hmdim : ∀ j ∈ critOne c, 2 * ((2 ^ (P.ell₁ + 1) - 1) * m) + 2 ≤ (pb.1 j).card := by
    intro j _
    have hxm : 1 ≤ 2 ^ (P.ell₁ + 1) * m := by
      exact Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    have hmassle := Nat.mul_le_mul_right m (Nat.sub_le (2 ^ (P.ell₁ + 1)) 1)
    calc
      2 * ((2 ^ (P.ell₁ + 1) - 1) * m) + 2 ≤ 4 * (2 ^ (P.ell₁ + 1) * m) := by omega
      _ = 2 ^ (P.ell₁ + 1 + 2) * m := by rw [pow_add]; norm_num; ring
      _ ≤ (pb.1 j).card := by rw [hfactor]; exact hsize j
  have hdelta : deltaSat (critOne c) pb.1 ((2 ^ (P.ell₁ + 1) - 1) * m) ≤
      (2 : ℝ) ^ (-((pb.1 c).card : ℝ) / 2) := by
    simpa only [critOne, Finset.sum_singleton] using deltaSat_le_sum_rpow (critOne c) pb.1 hmdim
  have hsatError : Real.exp (-((P.q₀ : ℝ) ^ 4)) -
      4 * (2 : ℝ) ^ (w * (P.ell₁ + 1 - P.q₀)) * (2 : ℝ) ^ (-((pb.1 c).card : ℝ) / 2) ≤
      condProb (satAdviceFinset (P.ell₁ + 1) m (critOne c) pb.1) Cadv Evadv := by
    have hh := mul_le_mul_of_nonneg_left hdelta
      (by positivity : 0 ≤ 4 * (2 : ℝ) ^ (w * (P.ell₁ + 1 - P.q₀)))
    linarith

  have hfour : (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) ≤ Real.exp (-((P.q₀ : ℝ) ^ 4)) := by
    have hq1 : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast P.q₀_pos
    have hpow : (P.q₀ : ℝ) ^ 2 ≤ (P.q₀ : ℝ) ^ 7 :=
      pow_le_pow_right₀ hq1 (by norm_num)
    have hlarge := Params67.mul_q₀_pow_seven_le_ell₁ P
    have hq2 : (P.q₀ : ℝ) ^ 2 ≤ (P.ell₁ : ℝ) := by linarith
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (P.q₀ : ℝ) ^ 2) hq2 2
    have hlog : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_gt_d9]
    rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hlog) (sq_nonneg (P.ell₁ : ℝ))]
  have hsatHalf : Real.exp (-((P.q₀ : ℝ) ^ 4)) / 2 ≤
      condProb (satAdviceFinset (P.ell₁ + 1) m (critOne c) pb.1) Cadv Evadv := by
    have hbudget := two_pow_window_mul_two_rpow_neg_card_le P (hsize c) hw (by omega)
    linarith
  refine ⟨W, f, hW, hQW, hcodim, ?_⟩
  simpa only [Cadv, Evadv, hQspan, hLspan] using hsatHalf


/-- Under Condition 3.9, `2q₀ + 2w < ℓ₁` for every `w ≤ q₀`. This is the dimension hypothesis
`2q₀ + 2w < ℓ` of Lemma 6.25 at `ℓ = ℓ₁` for a zoom-out of codimension `w ≤ q₀`. It follows from
`C·q₀ ≤ ℓ₁` (`C_mul_q₀_le_ell₁`) and `C ≥ 40`, so it needs no new row of Table 1. -/
theorem two_mul_q₀_add_two_mul_lt_ell₁ {C : ℝ} (P : Condition39 C) {w : ℕ} (hw : w ≤ P.q₀) :
    2 * P.q₀ + 2 * w < P.ell₁ := by
  have h := C_mul_q₀_le_ell₁ P
  have hq₀1 : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast P.q₀_pos
  have hkey : (4 : ℝ) * (P.q₀ : ℝ) < (P.ell₁ : ℝ) := by nlinarith [P.hC]
  have hw' : (w : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast hw
  have : (2 * P.q₀ + 2 * w : ℝ) < (P.ell₁ : ℝ) := by linarith
  exact_mod_cast this

/-- Proposition 6.53 in the case `q₀ ≥ 2`: pre-answerability of `(p, pb, c, Q)` under `D_in^+`,
together with `Q ∈ MGr_c(ℰ', q₀, 2^{2ℓ₁-q₀}s)`, implies `AnswerableBob` with the threshold
`exp(-q₀⁵)` of Definition 6.52.

`PreAnswerableBob.exists_sat_window` gives restricted agreement at least `exp(-q₀⁴)/2` under
saturated advice. Lemma 6.25 (`exists_extension_of_agreement`) extends it to full agreement on a
zoom-out `W' ⊇ W` with probability at least `exp(-q₀⁴)/8`, and
`condProb_satAdvice_prefixSpan_eq` identifies the span law of saturated advice, conditioned on
its prefix span, with the uniform law on the `MGr` vertices containing `Q`. The last step,
`exp(-q₀⁵) ≤ exp(-q₀⁴)/8`, needs `q₀ ≥ 2`. -/
theorem answerableBob_of_preAnswerableBob_of_two_le_q₀ {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2 * P.ell₁)
    (G : BobTable3 V P.k P.t) (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos (betaNN P) (betaNN_le_one P))
    (p : AlicePacket3 H P.k P.t)
    (pb : BobPacket3 V P.k P.t) (Q : Submodule (ZMod 2) (PacketVec V P.k P.t))
    (c : Fin P.t)
    (hMGr : MGr (critOne c) pb.1 P.q₀ (2 ^ (2 * P.ell₁ - P.q₀) * P.s) Q)
    (h : PreAnswerableBob P.q₀ μ G p pb c Q) (hq2 : 2 ≤ P.q₀) :
    AnswerableBob P.ell₁ P.s P.q₀ c G pb Q := by
  classical
  obtain ⟨W, f, hW, hQW, hcodim, hsat⟩ :=
    h.exists_sat_window P hq₀ G μ hμ p pb Q c hMGr
  let m := 2 ^ (2 * P.ell₁ - (P.ell₁ + 1)) * P.s
  let w := relCodim (bobPacketSpace pb) W
  have hw : w ≤ P.q₀ := hcodim
  have hqsmall : P.q₀ ≤ P.ell₁ + 1 := (q₀_le_ell₁ P).trans (Nat.le_succ P.ell₁)
  have hsize := h.card_packet_ge P μ hμ G p pb c Q
  have hEs : ∀ j, (pb.1 j).Nonempty := fun j => Finset.card_pos.mp (P.k_pos.trans_le (hsize j))
  have hs25 : 2 * P.ell₁ ≤ m := by
    have hs₁ : P.s ≤ m := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have hs₃ := P.s_eq
    omega
  have hdim25 : 2 * P.q₀ + 2 * w < P.ell₁ := two_mul_q₀_add_two_mul_lt_ell₁ P hw
  have hQshort : MGr (critOne c) pb.1 P.q₀ (2 ^ (P.ell₁ + 1 - P.q₀) * m) Q := by
    convert hMGr using 1
    dsimp only [m]
    rw [← mul_assoc, ← pow_add]
    congr 2
    omega
  have hcw : Module.finrank (ZMod 2) W + w = Module.finrank (ZMod 2) (bobPacketSpace pb) :=
    Nat.add_sub_of_le (Submodule.finrank_mono hW)
  let T : PacketTable P.t (VertexIndex V P.k) := fun K => G (pb.1, pb.2, K)
  let lower := fun A : MixedAdvice (VertexIndex V P.k) P.t (P.ell₁ + 1)
      (advLength (P.ell₁ + 1) m) =>
    sigmaAdv (critOne c) (2 ^ (P.ell₁ + 1 - P.ell₁) * m)
      (subAdvice (Nat.le_succ P.ell₁) (advLength_sub_le (Nat.le_succ P.ell₁)) A)
  have hlow (A : MixedAdvice (VertexIndex V P.k) P.t (P.ell₁ + 1)
      (advLength (P.ell₁ + 1) m)) : lower A ≤ sigmaAdv (critOne c) m A := by
    dsimp only [lower]
    rw [← Mspan_lowSpace (critOne c) m (Nat.le_succ P.ell₁) (advLength_sub_le (Nat.le_succ P.ell₁)) le_rfl]
    exact Mspan_lowSpace_le _ _ _ _
  have hsatMap : Real.exp (-((P.q₀ : ℝ) ^ 4)) / 2 ≤
      condProb (satAdviceFinset (q := advLength (P.ell₁ + 1) m) (P.ell₁ + 1) m (critOne c) pb.1)
        (fun A => sigmaAdv (critOne c) (2 ^ (P.ell₁ + 1 - P.q₀) * m)
          (subAdvice hqsmall (advLength_sub_le hqsmall) A) = Q ∧ lower A ≤ W)
        (fun A => ∃ h₁ : lower A ≤ sigmaAdv (critOne c) m A, ∃ h₂ : lower A ≤ W,
          (T (sigmaAdv (critOne c) m A)).map (restrictFunctional h₁) =
            some (restrictFunctional h₂ (f.domRestrict W))) := by
    apply hsat.trans
    apply condProb_mono
    intro A _ hC hAgree
    obtain ⟨g, hg, hgf⟩ := hAgree
    refine ⟨hlow A, hC.2, ?_⟩
    change (G (pb.1, pb.2, sigmaAdv (critOne c) m A)).map _ = _
    rw [hg, Option.map_some, Option.some.injEq]
    ext v
    exact hgf v (hlow A v.property) v.property
  have hδ₀ : (0 : ℝ) < Real.exp (-((P.q₀ : ℝ) ^ 4)) / 2 := by positivity
  have hδ₁ : Real.exp (-((P.q₀ : ℝ) ^ 4)) / 2 < 1 := by
    have hh : Real.exp (-((P.q₀ : ℝ) ^ 4)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    linarith
  obtain ⟨W', hWW', g, hW', hfull⟩ :=
    exists_extension_of_agreement hs25 hdim25 hδ₀ hδ₁ c pb.1 hEs W hW hcw Q hQW hQshort
      T (f.domRestrict W) hsatMap
  have hflaw (mult : ℕ) (hmult : 0 < mult)
      (hn : ∀ j ∈ critOne c, (2 ^ (P.ell₁ + 1) - 1) * mult ≤ (pb.1 j).card)
      (hQmult : MGr (critOne c) pb.1 P.q₀ (2 ^ (P.ell₁ + 1 - P.q₀) * mult) Q)
      (S' : Submodule (ZMod 2) (PacketVec V P.k P.t) → Prop) :
      condProb (satAdviceFinset (q := advLength (P.ell₁ + 1) mult) (P.ell₁ + 1) mult (critOne c) pb.1)
        (fun A => Mspan (critOne c) mult A (lowSpace hqsmall) = Q)
        (fun A => S' (sigmaAdv (critOne c) mult A)) =
      finsetProb ((mgrFinset (critOne c) pb.1 (P.ell₁ + 1) mult).filter (fun K => Q ≤ K)) S' := by
    obtain ⟨R, hdvd, hmultEq⟩ : ∃ R : ℕ, 2 ^ (P.ell₁ + 1) ∣ R ∧ satMult R (P.ell₁ + 1) = mult :=
      ⟨2 ^ (P.ell₁ + 1) * mult, ⟨mult, rfl⟩, satMult_of_eq rfl⟩
    subst hmultEq
    have hQcode : CodeAt (critOne c) pb.1 R P.q₀ Q := by
      change MGr (critOne c) pb.1 P.q₀ (satMult R P.q₀) Q
      rw [satMult_of_le hqsmall hdvd]
      exact hQmult
    exact condProb_satAdvice_prefixSpan_eq ⟨c, Finset.mem_singleton_self c⟩ hqsmall
      (by omega : 0 < P.ell₁ + 1) hmult hdvd hn hQcode S'
  have hn : ∀ j ∈ critOne c, (2 ^ (P.ell₁ + 1) - 1) * m ≤ (pb.1 j).card := by
    intro j _
    calc
      (2 ^ (P.ell₁ + 1) - 1) * m ≤ 2 ^ (P.ell₁ + 1) * m :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = 2 ^ (2 * P.ell₁) * P.s := by
        dsimp only [m]
        rw [← mul_assoc, ← pow_add]
        congr 2
        omega
      _ ≤ 2 ^ (2 * P.ell₁ + 2) * P.s :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ ≤ (pb.1 j).card := (two_pow_mul_s_le_k P).trans (hsize j)
  let Ext := (mgrFinset (critOne c) pb.1 (P.ell₁ + 1) m).filter (fun K => Q ≤ K)
  have hflawM := hflaw m (by have := P.ell₁_pos; omega) hn hQshort
  have hfull' : (Real.exp (-((P.q₀ : ℝ) ^ 4)) / 2) / 4 ≤
      condProb (satAdviceFinset (q := advLength (P.ell₁ + 1) m) (P.ell₁ + 1) m (critOne c) pb.1)
        (fun A => Mspan (critOne c) m A (lowSpace hqsmall) = Q ∧ sigmaAdv (critOne c) m A ≤ W')
        (fun A => spaceAgree W' T g (sigmaAdv (critOne c) m A)) := by
    have hQspan (A : MixedAdvice (VertexIndex V P.k) P.t (P.ell₁ + 1)
        (advLength (P.ell₁ + 1) m)) :=
      Mspan_lowSpace (critOne c) m hqsmall (advLength_sub_le hqsmall) le_rfl A
    simpa only [hQspan, spaceAgree] using hfull
  have hwin : finsetProb Ext (fun K => K ≤ W') ≠ 0 := by
    obtain ⟨A, hA, hCA, hEA⟩ := exists_mem_of_condProb_pos (lt_of_lt_of_le (by positivity) hfull')
    rw [← hflawM (fun K => K ≤ W')]
    exact ne_of_gt (condProb_pos _ _ _ hA hCA.1 hCA.2)
  have htrans := condProb_and_of_finsetProb
    (satAdviceFinset (q := advLength (P.ell₁ + 1) m) (P.ell₁ + 1) m (critOne c) pb.1)
    (fun A => Mspan (critOne c) m A (lowSpace hqsmall) = Q)
    (sigmaAdv (critOne c) m) Ext (fun K => K ≤ W') (spaceAgree W' T g) hflawM hwin
  have hfullUnif : Real.exp (-((P.q₀ : ℝ) ^ 4)) / 8 ≤
      condProb (mgrFinset (critOne c) pb.1 (P.ell₁ + 1) m)
        (fun K => Q ≤ K ∧ K ≤ W') (spaceAgree W' T g) := by
    have hh : Real.exp (-((P.q₀ : ℝ) ^ 4)) / 8 ≤ condProb Ext (fun K => K ≤ W') (spaceAgree W' T g) := by
      rw [← htrans]
      linarith [hfull']
    simpa only [Ext, condProb_eq_finsetProb, Finset.filter_filter] using hh

  have hnum : Real.exp (-((P.q₀ : ℝ) ^ 5)) ≤ Real.exp (-((P.q₀ : ℝ) ^ 4)) / 8 := by
    have hqR : (2 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast hq2
    have hq4 : (16 : ℝ) ≤ (P.q₀ : ℝ) ^ 4 := by
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hqR 4]
    have hprod := mul_le_mul hq4 (show (1 : ℝ) ≤ (P.q₀ : ℝ) - 1 by linarith)
      (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ (P.q₀ : ℝ) ^ 4)
    have hdiff : (7 : ℝ) ≤ (P.q₀ : ℝ) ^ 5 - (P.q₀ : ℝ) ^ 4 := by nlinarith
    have he : (8 : ℝ) ≤ Real.exp ((P.q₀ : ℝ) ^ 5 - (P.q₀ : ℝ) ^ 4) := by
      linarith [Real.add_one_le_exp ((P.q₀ : ℝ) ^ 5 - (P.q₀ : ℝ) ^ 4)]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    calc
      Real.exp (-((P.q₀ : ℝ) ^ 5)) * 8 ≤ Real.exp (-((P.q₀ : ℝ) ^ 5)) *
          Real.exp ((P.q₀ : ℝ) ^ 5 - (P.q₀ : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
      _ = Real.exp (-((P.q₀ : ℝ) ^ 4)) := by
        rw [← Real.exp_add]
        congr 1
        ring
  obtain ⟨gAmbient, hgAmbient⟩ := LinearMap.exists_extend g
  refine ⟨gAmbient, W', hMGr, h.noncritical_card P μ hμ G p pb c Q, hW', ?_, ?_⟩
  · have hf : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) W' :=
      Submodule.finrank_mono hWW'
    change Module.finrank (ZMod 2) (bobPacketSpace pb) - Module.finrank (ZMod 2) W' ≤ P.q₀
    change Module.finrank (ZMod 2) (bobPacketSpace pb) - Module.finrank (ZMod 2) W ≤ P.q₀ at hcodim
    exact (Nat.sub_le_sub_left hf _).trans hcodim
  · have hm : m = 2 ^ (P.ell₁ - 1) * P.s := by
      dsimp only [m]
      congr 2
      have := P.ell₁_pos
      omega
    rw [← hm]
    refine hnum.trans (hfullUnif.trans (condProb_mono _ _ ?_))
    rintro K _ _ ⟨hKW, hrow⟩
    refine ⟨restrictFunctional hKW g, hrow, ?_⟩
    intro v
    exact (LinearMap.congr_fun hgAmbient ⟨v, hKW v.property⟩).symm


/-- Erase one entry of an Alice-table. -/
def pruneAlice {H : Hypergraph3 V} {k t : ℕ} (F : AliceTable3 H k t) (y₀ : AliceQ3 H k t) :
    AliceTable3 H k t :=
  fun y => if y = y₀ then none else F y

/-- Erase one entry of a Bob-table. -/
def pruneBob {k t : ℕ} (G : BobTable3 V k t) (x₀ : BobQ3 V k t) : BobTable3 V k t :=
  fun x => if x = x₀ then none else G x

@[simp] theorem pruneAlice_apply_self {H : Hypergraph3 V} {k t : ℕ} (F : AliceTable3 H k t)
    (y₀ : AliceQ3 H k t) : pruneAlice F y₀ y₀ = none := by simp [pruneAlice]

theorem pruneAlice_apply_of_ne {H : Hypergraph3 V} {k t : ℕ} (F : AliceTable3 H k t)
    {y₀ y : AliceQ3 H k t} (h : y ≠ y₀) : pruneAlice F y₀ y = F y := by simp [pruneAlice, h]

@[simp] theorem pruneBob_apply_self {k t : ℕ} (G : BobTable3 V k t) (x₀ : BobQ3 V k t) :
    pruneBob G x₀ x₀ = none := by simp [pruneBob]

theorem pruneBob_apply_of_ne {k t : ℕ} (G : BobTable3 V k t) {x₀ x : BobQ3 V k t} (h : x ≠ x₀) :
    pruneBob G x₀ x = G x := by simp [pruneBob, h]

/-- The descent measure of Definition 6.55: the number of entries the two tables answer. -/
def liveCount {H : Hypergraph3 V} {k t : ℕ} (F : AliceTable3 H k t) (G : BobTable3 V k t) : ℕ :=
  (Finset.univ.filter fun y => F y ≠ none).card + (Finset.univ.filter fun x => G x ≠ none).card

theorem liveCount_pruneAlice_lt {H : Hypergraph3 V} {k t : ℕ} (F : AliceTable3 H k t)
    (G : BobTable3 V k t) {y₀ : AliceQ3 H k t} (hy₀ : F y₀ ≠ none) :
    liveCount (pruneAlice F y₀) G < liveCount F G := by
  classical
  have hsub : (Finset.univ.filter fun y => pruneAlice F y₀ y ≠ none)
      ⊆ Finset.univ.filter fun y => F y ≠ none := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    by_cases h : y = y₀
    · exact absurd (by rw [h]; exact pruneAlice_apply_self F y₀) hy
    · rwa [pruneAlice_apply_of_ne F h] at hy
  have hlt : (Finset.univ.filter fun y => pruneAlice F y₀ y ≠ none).card
      < (Finset.univ.filter fun y => F y ≠ none).card := by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨y₀, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hy₀
    · simp
  unfold liveCount
  omega

theorem liveCount_pruneBob_lt {H : Hypergraph3 V} {k t : ℕ} (F : AliceTable3 H k t)
    (G : BobTable3 V k t) {x₀ : BobQ3 V k t} (hx₀ : G x₀ ≠ none) :
    liveCount F (pruneBob G x₀) < liveCount F G := by
  classical
  have hsub : (Finset.univ.filter fun x => pruneBob G x₀ x ≠ none)
      ⊆ Finset.univ.filter fun x => G x ≠ none := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    by_cases h : x = x₀
    · exact absurd (by rw [h]; exact pruneBob_apply_self G x₀) hx
    · rwa [pruneBob_apply_of_ne G h] at hx
  have hlt : (Finset.univ.filter fun x => pruneBob G x₀ x ≠ none).card
      < (Finset.univ.filter fun x => G x ≠ none).card := by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨x₀, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hx₀
    · simp
  unfold liveCount
  omega

/-- Erasing one Alice entry costs the verification probability exactly the mass that entry
carried. -/
theorem vrf3_le_pruneAlice {H : Hypergraph3 V} {k t : ℕ} (μ : FDist (DinSample H k t))
    (F : AliceTable3 H k t) (G : BobTable3 V k t) (y₀ : AliceQ3 H k t) :
    vrf3 μ F G ≤ vrf3 μ (pruneAlice F y₀) G
      + dinProb μ (fun z => z.1 = y₀ ∧ Vrf3Event F G z) := by
  classical
  have hsplit := ProbAux.prob_split_and μ (Vrf3Event F G) (fun z => z.1 = y₀)
  have hcong : dinProb μ (fun z => Vrf3Event F G z ∧ z.1 = y₀)
      = dinProb μ (fun z => z.1 = y₀ ∧ Vrf3Event F G z) :=
    ProbAux.prob_congr μ fun z => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have hmono : dinProb μ (fun z => Vrf3Event F G z ∧ ¬ z.1 = y₀)
      ≤ vrf3 μ (pruneAlice F y₀) G := by
    refine ProbAux.prob_mono μ ?_
    rintro z ⟨⟨h, hg, hne⟩, hy⟩
    exact ⟨h, by rw [pruneAlice_apply_of_ne F hy]; exact hg,
      by rw [pruneAlice_apply_of_ne F hy]; exact hne⟩
  have : vrf3 μ F G = dinProb μ (Vrf3Event F G) := rfl
  rw [this, hsplit, hcong]
  linarith

/-- Erasing one Bob entry costs the verification probability exactly the mass that entry
carried. -/
theorem vrf3_le_pruneBob {H : Hypergraph3 V} {k t : ℕ} (μ : FDist (DinSample H k t))
    (F : AliceTable3 H k t) (G : BobTable3 V k t) (x₀ : BobQ3 V k t) :
    vrf3 μ F G ≤ vrf3 μ F (pruneBob G x₀)
      + dinProb μ (fun z => z.2.2 = x₀ ∧ Vrf3Event F G z) := by
  classical
  have hsplit := ProbAux.prob_split_and μ (Vrf3Event F G) (fun z => z.2.2 = x₀)
  have hcong : dinProb μ (fun z => Vrf3Event F G z ∧ z.2.2 = x₀)
      = dinProb μ (fun z => z.2.2 = x₀ ∧ Vrf3Event F G z) :=
    ProbAux.prob_congr μ fun z => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have hmono : dinProb μ (fun z => Vrf3Event F G z ∧ ¬ z.2.2 = x₀)
      ≤ vrf3 μ F (pruneBob G x₀) := by
    refine ProbAux.prob_mono μ ?_
    rintro z ⟨⟨h, hg, hne⟩, hx⟩
    exact ⟨h, by rw [pruneBob_apply_of_ne G hx]; exact hg, hne⟩
  have : vrf3 μ F G = dinProb μ (Vrf3Event F G) := rfl
  rw [this, hsplit, hcong]
  linarith

/-- An entry below the transference threshold carries at most `η` times its question's mass. -/
theorem prob_lt_of_vrf3AliceQ_lt {H : Hypergraph3 V} {k t : ℕ} (μ : FDist (DinSample H k t))
    (F : AliceTable3 H k t) (G : BobTable3 V k t) (y₀ : AliceQ3 H k t) {η : ℝ}
    (hbad : vrf3AliceQ μ F G y₀ < η) :
    dinProb μ (fun z => z.1 = y₀ ∧ Vrf3Event F G z) ≤ η * dinProb μ (fun z => z.1 = y₀) := by
  have hkey := ProbAux.cond_mul_eq μ (fun z => z.1 = y₀) (Vrf3Event F G)
  rcases eq_or_lt_of_le (dinProb_nonneg μ fun z => z.1 = y₀) with h | h
  · have hle : dinProb μ (fun z => z.1 = y₀ ∧ Vrf3Event F G z)
        ≤ dinProb μ (fun z => z.1 = y₀) := ProbAux.prob_mono μ fun z hz => hz.1
    have hge := dinProb_nonneg μ fun z => z.1 = y₀ ∧ Vrf3Event F G z
    rw [← h] at hle ⊢
    linarith
  · nlinarith [hkey]

/-- If Bob's question `x₀` passes with conditional probability below `η`, the joint mass of `x₀`
and the verification event is at most `η` times the mass of `x₀`. This is the Bob-side analogue
of `prob_lt_of_vrf3AliceQ_lt`. -/
theorem prob_lt_of_vrf3BobQ_lt {H : Hypergraph3 V} {k t : ℕ} (μ : FDist (DinSample H k t))
    (F : AliceTable3 H k t) (G : BobTable3 V k t) (x₀ : BobQ3 V k t) {η : ℝ}
    (hbad : vrf3BobQ μ F G x₀ < η) :
    dinProb μ (fun z => z.2.2 = x₀ ∧ Vrf3Event F G z) ≤ η * dinProb μ (fun z => z.2.2 = x₀) := by
  have hkey := ProbAux.cond_mul_eq μ (fun z => z.2.2 = x₀) (Vrf3Event F G)
  rcases eq_or_lt_of_le (dinProb_nonneg μ fun z => z.2.2 = x₀) with h | h
  · have hle : dinProb μ (fun z => z.2.2 = x₀ ∧ Vrf3Event F G z)
        ≤ dinProb μ (fun z => z.2.2 = x₀) := ProbAux.prob_mono μ fun z hz => hz.1
    have hge := dinProb_nonneg μ fun z => z.2.2 = x₀ ∧ Vrf3Event F G z
    rw [← h] at hle ⊢
    linarith
  · nlinarith [hkey]

/-- **Definition 6.55 and Equation (6.21), as a descent.** From any pair of tables `F, G` one
reaches a transferable pair `F', G'` of sub-tables (every non-`nil` entry of `F'`, `G'` is the
corresponding entry of `F`, `G`) with

  `vrf3 F G ≤ vrf3 F' G' + η·(P[F answers, F' does not] + P[G answers, G' does not])`.

The loss is stated through the endpoint tables, so each erased question is charged once and the
total loss is at most `2η`, not `η` per step. The induction is on an upper bound `n` for
`liveCount F G`. -/
theorem exists_pruned_aux {H : Hypergraph3 V} {k t : ℕ} (μ : FDist (DinSample H k t)) {η : ℝ}
    (hη : 0 ≤ η) :
    ∀ (n : ℕ) (F : AliceTable3 H k t) (G : BobTable3 V k t), liveCount F G ≤ n →
      ∃ F' G', Transferable3 μ F' G' η ∧
        (∀ y, F' y ≠ none → F' y = F y) ∧ (∀ x, G' x ≠ none → G' x = G x) ∧
        vrf3 μ F G ≤ vrf3 μ F' G'
          + η * (dinProb μ (fun z => F z.1 ≠ none ∧ F' z.1 = none)
              + dinProb μ (fun z => G z.2.2 ≠ none ∧ G' z.2.2 = none)) := by
  classical
  intro n
  induction n with
  | zero =>
      intro F G hn
      have hF : ∀ y, F y = none := by
        intro y
        by_contra hy
        have : y ∈ Finset.univ.filter fun y => F y ≠ none := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hy
        have := Finset.card_pos.2 ⟨y, this⟩
        unfold liveCount at hn
        omega
      have hG : ∀ x, G x = none := by
        intro x
        by_contra hx
        have : x ∈ Finset.univ.filter fun x => G x ≠ none := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hx
        have := Finset.card_pos.2 ⟨x, this⟩
        unfold liveCount at hn
        omega
      refine ⟨F, G, ⟨fun y hy => absurd (hF y) hy, fun x hx => absurd (hG x) hx⟩,
        fun _ _ => rfl, fun _ _ => rfl, ?_⟩
      have h1 : dinProb μ (fun z => F z.1 ≠ none ∧ F z.1 = none) = 0 := by
        rw [ProbAux.prob_congr μ (F := fun _ => False) fun z => ⟨fun h => h.1 h.2, False.elim⟩,
          ProbAux.prob_eq_sum]
        simp
      have h2 : dinProb μ (fun z => G z.2.2 ≠ none ∧ G z.2.2 = none) = 0 := by
        rw [ProbAux.prob_congr μ (F := fun _ => False) fun z => ⟨fun h => h.1 h.2, False.elim⟩,
          ProbAux.prob_eq_sum]
        simp
      rw [h1, h2]
      linarith
  | succ n ih =>
      intro F G hn
      by_cases htr : Transferable3 μ F G η
      · refine ⟨F, G, htr, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
        have h1 : dinProb μ (fun z => F z.1 ≠ none ∧ F z.1 = none) = 0 := by
          rw [ProbAux.prob_congr μ (F := fun _ => False) fun z => ⟨fun h => h.1 h.2, False.elim⟩,
            ProbAux.prob_eq_sum]
          simp
        have h2 : dinProb μ (fun z => G z.2.2 ≠ none ∧ G z.2.2 = none) = 0 := by
          rw [ProbAux.prob_congr μ (F := fun _ => False) fun z => ⟨fun h => h.1 h.2, False.elim⟩,
            ProbAux.prob_eq_sum]
          simp
        rw [h1, h2]
        linarith
      · -- some entry is below the threshold; erase it and recurse
        rw [Transferable3, not_and_or] at htr
        rcases htr with hA | hB
        · push Not at hA
          obtain ⟨y₀, hy₀, hbad⟩ := hA
          obtain ⟨F', G', htr', hsubF, hsubG, hloss⟩ :=
            ih (pruneAlice F y₀) G (by
              have := liveCount_pruneAlice_lt F G hy₀
              omega)
          refine ⟨F', G', htr', fun y hy => ?_, hsubG, ?_⟩
          · have h1 := hsubF y hy
            by_cases hy0 : y = y₀
            · rw [h1, hy0] at hy
              exact absurd (pruneAlice_apply_self F y₀) hy
            · rw [h1, pruneAlice_apply_of_ne F hy0]
          · -- the erased question's mass is charged once, to a disjoint piece of the loss
            have hstep := vrf3_le_pruneAlice μ F G y₀
            have hbad' := prob_lt_of_vrf3AliceQ_lt μ F G y₀ hbad
            have hF'y₀ : F' y₀ = none := by
              by_contra hne
              rw [hsubF y₀ hne] at hne
              exact hne (pruneAlice_apply_self F y₀)
            have hdisj : dinProb μ (fun z => z.1 = y₀)
                  + dinProb μ (fun z => pruneAlice F y₀ z.1 ≠ none ∧ F' z.1 = none)
                ≤ dinProb μ (fun z => F z.1 ≠ none ∧ F' z.1 = none) := by
              have hadd : dinProb μ (fun z => (z.1 = y₀)
                    ∨ (pruneAlice F y₀ z.1 ≠ none ∧ F' z.1 = none))
                  = dinProb μ (fun z => z.1 = y₀)
                    + dinProb μ (fun z => pruneAlice F y₀ z.1 ≠ none ∧ F' z.1 = none) := by
                refine ProbAux.prob_or_add μ _ _ ?_
                intro z hz hz2
                rw [hz] at hz2
                exact hz2.1 (pruneAlice_apply_self F y₀)
              rw [← hadd]
              refine ProbAux.prob_mono μ ?_
              rintro z (hz | ⟨hz1, hz2⟩)
              · exact ⟨by rw [hz]; exact hy₀, by rw [hz]; exact hF'y₀⟩
              · by_cases hzy : z.1 = y₀
                · exfalso
                  rw [hzy] at hz1
                  exact hz1 (pruneAlice_apply_self F y₀)
                · rw [pruneAlice_apply_of_ne F hzy] at hz1
                  exact ⟨hz1, hz2⟩
            have hmul : η * dinProb μ (fun z => z.1 = y₀)
                + η * (dinProb μ (fun z => pruneAlice F y₀ z.1 ≠ none ∧ F' z.1 = none)
                    + dinProb μ (fun z => G z.2.2 ≠ none ∧ G' z.2.2 = none))
                ≤ η * (dinProb μ (fun z => F z.1 ≠ none ∧ F' z.1 = none)
                    + dinProb μ (fun z => G z.2.2 ≠ none ∧ G' z.2.2 = none)) := by
              have := mul_le_mul_of_nonneg_left hdisj hη
              nlinarith [dinProb_nonneg μ fun z => G z.2.2 ≠ none ∧ G' z.2.2 = none]
            calc vrf3 μ F G
                ≤ vrf3 μ (pruneAlice F y₀) G
                    + dinProb μ (fun z => z.1 = y₀ ∧ Vrf3Event F G z) := hstep
              _ ≤ vrf3 μ (pruneAlice F y₀) G + η * dinProb μ (fun z => z.1 = y₀) := by linarith
              _ ≤ (vrf3 μ F' G'
                    + η * (dinProb μ (fun z => pruneAlice F y₀ z.1 ≠ none ∧ F' z.1 = none)
                        + dinProb μ (fun z => G z.2.2 ≠ none ∧ G' z.2.2 = none)))
                  + η * dinProb μ (fun z => z.1 = y₀) := by linarith
              _ ≤ vrf3 μ F' G'
                    + η * (dinProb μ (fun z => F z.1 ≠ none ∧ F' z.1 = none)
                        + dinProb μ (fun z => G z.2.2 ≠ none ∧ G' z.2.2 = none)) := by linarith
        · push Not at hB
          obtain ⟨x₀, hx₀, hbad⟩ := hB
          obtain ⟨F', G', htr', hsubF, hsubG, hloss⟩ :=
            ih F (pruneBob G x₀) (by
              have := liveCount_pruneBob_lt F G hx₀
              omega)
          refine ⟨F', G', htr', hsubF, fun x hx => ?_, ?_⟩
          · have h1 := hsubG x hx
            by_cases hx0 : x = x₀
            · rw [h1, hx0] at hx
              exact absurd (pruneBob_apply_self G x₀) hx
            · rw [h1, pruneBob_apply_of_ne G hx0]
          · have hstep := vrf3_le_pruneBob μ F G x₀
            have hbad' := prob_lt_of_vrf3BobQ_lt μ F G x₀ hbad
            have hG'x₀ : G' x₀ = none := by
              by_contra hne
              rw [hsubG x₀ hne] at hne
              exact hne (pruneBob_apply_self G x₀)
            have hdisj : dinProb μ (fun z => z.2.2 = x₀)
                  + dinProb μ (fun z => pruneBob G x₀ z.2.2 ≠ none ∧ G' z.2.2 = none)
                ≤ dinProb μ (fun z => G z.2.2 ≠ none ∧ G' z.2.2 = none) := by
              have hadd : dinProb μ (fun z => (z.2.2 = x₀)
                    ∨ (pruneBob G x₀ z.2.2 ≠ none ∧ G' z.2.2 = none))
                  = dinProb μ (fun z => z.2.2 = x₀)
                    + dinProb μ (fun z => pruneBob G x₀ z.2.2 ≠ none ∧ G' z.2.2 = none) := by
                refine ProbAux.prob_or_add μ _ _ ?_
                intro z hz hz2
                rw [hz] at hz2
                exact hz2.1 (pruneBob_apply_self G x₀)
              rw [← hadd]
              refine ProbAux.prob_mono μ ?_
              rintro z (hz | ⟨hz1, hz2⟩)
              · exact ⟨by rw [hz]; exact hx₀, by rw [hz]; exact hG'x₀⟩
              · by_cases hzx : z.2.2 = x₀
                · exfalso
                  rw [hzx] at hz1
                  exact hz1 (pruneBob_apply_self G x₀)
                · rw [pruneBob_apply_of_ne G hzx] at hz1
                  exact ⟨hz1, hz2⟩
            have hmul : η * dinProb μ (fun z => z.2.2 = x₀)
                + η * (dinProb μ (fun z => F z.1 ≠ none ∧ F' z.1 = none)
                    + dinProb μ (fun z => pruneBob G x₀ z.2.2 ≠ none ∧ G' z.2.2 = none))
                ≤ η * (dinProb μ (fun z => F z.1 ≠ none ∧ F' z.1 = none)
                    + dinProb μ (fun z => G z.2.2 ≠ none ∧ G' z.2.2 = none)) := by
              have := mul_le_mul_of_nonneg_left hdisj hη
              nlinarith [dinProb_nonneg μ fun z => F z.1 ≠ none ∧ F' z.1 = none]
            calc vrf3 μ F G
                ≤ vrf3 μ F (pruneBob G x₀)
                    + dinProb μ (fun z => z.2.2 = x₀ ∧ Vrf3Event F G z) := hstep
              _ ≤ vrf3 μ F (pruneBob G x₀) + η * dinProb μ (fun z => z.2.2 = x₀) := by linarith
              _ ≤ (vrf3 μ F' G'
                    + η * (dinProb μ (fun z => F z.1 ≠ none ∧ F' z.1 = none)
                        + dinProb μ (fun z => pruneBob G x₀ z.2.2 ≠ none ∧ G' z.2.2 = none)))
                  + η * dinProb μ (fun z => z.2.2 = x₀) := by linarith
              _ ≤ vrf3 μ F' G'
                    + η * (dinProb μ (fun z => F z.1 ≠ none ∧ F' z.1 = none)
                        + dinProb μ (fun z => G z.2.2 ≠ none ∧ G' z.2.2 = none)) := by linarith

/-- The initial unfolded Alice table of §6.5. At an unfolded question `y` of positive
`D_in^+`-marginal mass whose folded answer `σ.2 (foldAlice y)` satisfies `SNRSatisfying` on the
packet's `packetN`, it is that answer restricted to `L`; elsewhere it is `nil`. -/
def initialAliceTable3 {H : Hypergraph3 V} {k t : ℕ}
    (μ : FDist (DinSample H k t))
    (σ : Strategy (BobQ3 V k t) (AliceQ3 H k t) (PacketVec V k t) (PacketVec V k t)) :
    AliceTable3 H k t :=
  fun y => if (μ.map DinSample.alice).p y ≠ 0 ∧
      SNRSatisfying (packetOf y.1 y.2.1)
        ((funOfCoeff (σ.2 (foldAlice y))).domRestrict (packetOf y.1 y.2.1).packetN)
    then some ((funOfCoeff (σ.2 (foldAlice y))).domRestrict y.2.2) else none

/-- The initial unfolded Bob table of §6.5. At a question of positive `D_in^+`-marginal mass it is
Bob's answer restricted to `L'`; elsewhere it is `nil`. -/
def initialBobTable3 {H : Hypergraph3 V} {k t : ℕ}
    (μ : FDist (DinSample H k t))
    (σ : Strategy (BobQ3 V k t) (AliceQ3 H k t) (PacketVec V k t) (PacketVec V k t)) :
    BobTable3 V k t :=
  fun x => if (μ.map (fun z => z.2.2)).p x ≠ 0
    then some ((funOfCoeff (σ.1 x)).domRestrict x.2.2) else none

/-- The winning probability of a folded `Game3` strategy `σ` is at most the verification
probability `vrf3` of its initial tables under `D_in^+`. -/
theorem winProb_le_vrf3_initialTables (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s q₀ : ℕ)
    (hq₀ : q₀ ≤ 2 * ℓ₁) (hℓ₁ : 1 ≤ ℓ₁) (β : NNReal) (hβ : β ≤ 1)
    [NeZero t] [Nonempty (EdgeChoice H k)]
    (σ : Strategy (BobQ3 V k t) (AliceQ3 H k t) (PacketVec V k t) (PacketVec V k t)) :
    let μ := dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ
    (game3 H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).winProb σ ≤
      vrf3 μ (initialAliceTable3 μ σ) (initialBobTable3 μ σ) := by
  classical
  let μ := dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ
  have hwin : (game3 H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).winProb σ =
      dinProb μ (fun z => (game3 H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).accept
        z.2.2 (foldAlice z.1) (σ.1 z.2.2) (σ.2 (foldAlice z.1))) := by
    unfold Games.Game.winProb
    change (game3Questions H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).prob _ = _
    rw [game3Questions_eq_map_fold, FDist.prob_map_preimage,
      ← dInPlus_map_eq_game3UnfoldedQuestions H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ,
      FDist.prob_map_preimage]
    rfl
  rw [hwin]
  apply FDist.prob_mono_of_support μ
  intro z hz hacc
  have hA := FDist.map_point_ne_zero_of_point_ne_zero μ DinSample.alice hz
  have hB := FDist.map_point_ne_zero_of_point_ne_zero μ (fun z => z.2.2) hz
  have hpair := FDist.map_point_ne_zero_of_point_ne_zero μ (fun z => (z.2.2, z.1)) hz
  rw [dInPlus_map_eq_game3UnfoldedQuestions] at hpair
  have hL := le_of_support_game3UnfoldedQuestions H k ℓ₁ ℓ₂ t s hℓ₁ β hβ hpair
  have hlegal : SNRSatisfying (packetOf z.1.1 z.1.2.1)
      ((funOfCoeff (σ.2 (foldAlice z.1))).domRestrict
        (packetOf z.1.1 z.1.2.1).packetN) := hacc.1
  have hinitA : initialAliceTable3 μ σ z.1 =
      some ((funOfCoeff (σ.2 (foldAlice z.1))).domRestrict z.1.2.2) :=
    ite_eq_left ⟨hA, hlegal⟩
  have hinitB : initialBobTable3 μ σ z.2.2 =
      some ((funOfCoeff (σ.1 z.2.2)).domRestrict z.2.2.2.2) :=
    ite_eq_left hB
  change Vrf3Event (initialAliceTable3 μ σ) (initialBobTable3 μ σ) z
  refine ⟨hL, ?_, ?_⟩
  · rw [hinitA, hinitB]
    simp only [Option.map_some, Option.some.injEq]
    ext v
    have hLC : z.1.2.2 ≤ checkSpace z.2.2 (foldAlice z.1) :=
      le_trans le_sup_left (trueCheckSpace_le_checkSpace z.2.2 (foldAlice z.1)
        (by rw [aliceSpace_foldAlice]; exact le_sup_left) hL)
    exact hacc.2 v (hLC v.property)
  · rw [hinitA]
    exact Option.some_ne_none _

/-- **Definition 6.55 and Equation (6.21)** for a folded `Game3` strategy `σ`. There are tables
`F, G`, transferable at threshold `2^{-q₀}`, whose non-`nil` entries are the answers of `σ`
(restricted to the unfolded question) at questions of positive `D_in^+`-mass, Alice's entries also
satisfying `SNRSatisfying`, with `winProb σ ≤ vrf3 F G + 2·2^{-q₀}·(1 - vrf3 F G)`. -/
theorem exists_pruned_tables_retained_loss {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (σ : Strategy (BobQ3 V P.k P.t) (AliceQ3 H P.k P.t)
      (PacketVec V P.k P.t) (PacketVec V P.k P.t)) :
    let μ := dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀
      P.q₀_le P.ell₁_pos (betaNN P) (betaNN_le_one P)
    ∃ (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t),
      Transferable3 μ F G ((2 : ℝ) ^ (-(P.q₀ : ℝ))) ∧
      (∀ y, F y ≠ none →
        (μ.map DinSample.alice).p y ≠ 0 ∧
        SNRSatisfying (packetOf y.1 y.2.1)
          ((funOfCoeff (σ.2 (foldAlice y))).domRestrict (packetOf y.1 y.2.1).packetN) ∧
        F y = some ((funOfCoeff (σ.2 (foldAlice y))).domRestrict y.2.2)) ∧
      (∀ x, G x ≠ none →
        (μ.map (fun z => z.2.2)).p x ≠ 0 ∧
        G x = some ((funOfCoeff (σ.1 x)).domRestrict x.2.2)) ∧
      (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
        (betaNN P) (betaNN_le_one P)).winProb σ ≤
        vrf3 μ F G+2*(2 : ℝ)^(-(P.q₀ : ℝ))*(1-vrf3 μ F G) := by
  classical
  let μ := dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀
    P.q₀_le P.ell₁_pos (betaNN P) (betaNN_le_one P)
  let F₀ := initialAliceTable3 μ σ
  let G₀ := initialBobTable3 μ σ
  have hη : (0 : ℝ) ≤ (2 : ℝ) ^ (-(P.q₀ : ℝ)) :=
    (Real.rpow_pos_of_pos (by norm_num) _).le
  obtain ⟨F, G, htr, hsubF, hsubG, hloss⟩ :=
    exists_pruned_aux μ hη (liveCount F₀ G₀) F₀ G₀ le_rfl
  refine ⟨F, G, htr, ?_, ?_, ?_⟩
  · intro y hy
    have heq := hsubF y hy
    have hcond : (μ.map DinSample.alice).p y ≠ 0 ∧
        SNRSatisfying (packetOf y.1 y.2.1)
          ((funOfCoeff (σ.2 (foldAlice y))).domRestrict (packetOf y.1 y.2.1).packetN) := by
      by_contra hbad
      have hin : F₀ y = none := ite_eq_right hbad
      exact hy (heq.trans hin)
    exact ⟨hcond.1, hcond.2, heq.trans (ite_eq_left hcond)⟩
  · intro x hx
    have heq := hsubG x hx
    have hcond : (μ.map (fun z => z.2.2)).p x ≠ 0 := by
      by_contra hbad
      have hin : G₀ x = none := ite_eq_right (fun h => h hbad)
      exact hx (heq.trans hin)
    exact ⟨hcond, heq.trans (ite_eq_left hcond)⟩
  · have hwin := winProb_le_vrf3_initialTables H P.k P.ell₁ P.ell₂ P.t P.s P.q₀
      P.q₀_le P.ell₁_pos (betaNN P) (betaNN_le_one P) σ
    have hnot : dinProb μ (fun z => ¬ Vrf3Event F G z) = 1-vrf3 μ F G := by
      calc
        _ = μ.prob (fun z => ¬ Vrf3Event F G z) := by
          unfold dinProb
          exact @FDist.prob_congr _ _ μ (fun z => ¬ Vrf3Event F G z)
            (fun z => ¬ Vrf3Event F G z) (fun z => Classical.propDecidable _)
            (fun z => instDecidableNot) (fun _ => Iff.rfl)
        _ = _ := FDist.prob_not_eq_one_sub_prob μ (Vrf3Event F G)
    have h1 : dinProb μ (fun z => F₀ z.1 ≠ none ∧ F z.1 = none) ≤ 1-vrf3 μ F G := by
      calc
        _ ≤ dinProb μ (fun z => ¬ Vrf3Event F G z) := dinProb_mono μ (fun z hz ha => by
          obtain ⟨h, he, hF⟩ := ha
          exact hF hz.2)
        _ = _ := hnot
    have h2 : dinProb μ (fun z => G₀ z.2.2 ≠ none ∧ G z.2.2 = none) ≤ 1-vrf3 μ F G := by
      calc
        _ ≤ dinProb μ (fun z => ¬ Vrf3Event F G z) := dinProb_mono μ (fun z hz ha => by
          obtain ⟨h, he, hF⟩ := ha
          rw [hz.2, Option.map_none] at he
          exact hF he.symm)
        _ = _ := hnot
    have hscaled := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hη

    change (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).winProb σ ≤ vrf3 μ F₀ G₀ at hwin

    nlinarith only [hwin, hloss, hscaled]

/-- The pruning bound in the form of Equation (6.21): the tables of
`exists_pruned_tables_retained_loss` satisfy `winProb σ - 2·2^{-q₀} ≤ vrf3 F G`. -/
theorem exists_pruned_tables {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (σ : Strategy (BobQ3 V P.k P.t) (AliceQ3 H P.k P.t)
      (PacketVec V P.k P.t) (PacketVec V P.k P.t)) :
    let μ := dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀
      P.q₀_le P.ell₁_pos (betaNN P) (betaNN_le_one P)
    ∃ (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t),
      Transferable3 μ F G ((2 : ℝ) ^ (-(P.q₀ : ℝ))) ∧
      (∀ y, F y ≠ none →
        (μ.map DinSample.alice).p y ≠ 0 ∧
        SNRSatisfying (packetOf y.1 y.2.1)
          ((funOfCoeff (σ.2 (foldAlice y))).domRestrict (packetOf y.1 y.2.1).packetN) ∧
        F y = some ((funOfCoeff (σ.2 (foldAlice y))).domRestrict y.2.2)) ∧
      (∀ x, G x ≠ none →
        (μ.map (fun z => z.2.2)).p x ≠ 0 ∧
        G x = some ((funOfCoeff (σ.1 x)).domRestrict x.2.2)) ∧
      (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
        (betaNN P) (betaNN_le_one P)).winProb σ -
        2 * (2 : ℝ) ^ (-(P.q₀ : ℝ)) ≤ vrf3 μ F G := by
  classical
  let μ := dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀
    P.q₀_le P.ell₁_pos (betaNN P) (betaNN_le_one P)
  obtain ⟨F,G,htr,hF,hG,hret⟩ := exists_pruned_tables_retained_loss P σ
  refine ⟨F,G,htr,hF,hG,?_⟩
  change _ ≤ vrf3 μ F G+2*(2 : ℝ)^(-(P.q₀ : ℝ))*(1-vrf3 μ F G) at hret
  change _ ≤ vrf3 μ F G
  have hη : 0 ≤ (2 : ℝ)^(-(P.q₀ : ℝ)) := by positivity
  have hp := dinProb_nonneg μ (Vrf3Event F G)
  nlinarith only [hret, mul_nonneg hη hp]

/-- A choice of decoding pair `(f, W)`, or `nil`, for each Bob packet and zoom-in `Q`: the type of
the partial list `𝒢[ℰ',𝒰',Q]` of §6.5. -/
def BobChoice (V : Type*) [Fintype V] [LinearOrder V] (k t : ℕ) : Type _ :=
  BobPacket3 V k t → Submodule (ZMod 2) (PacketVec V k t) →
    Option ((PacketVec V k t →ₗ[ZMod 2] ZMod 2) × Submodule (ZMod 2) (PacketVec V k t))

/-- The choice convention after Equation (6.23). At `(pb, Q)`, keep the proposed pair if it
witnesses `AnswerableBobUsing` for some critical index; otherwise choose any witness; return `nil`
if `(pb, Q)` is not answerable. The result depends only on Bob's packet and `Q`, not on a critical
index. -/
def completeBobChoice {V : Type*} [Fintype V] [LinearOrder V] {k t : ℕ}
    (ell s q : ℕ) (G : BobTable3 V k t) (proposed : BobChoice V k t) : BobChoice V k t :=
  fun pb Q =>
    if ∃ c f W, proposed pb Q = some (f,W) ∧ AnswerableBobUsing ell s q c G pb Q f W
    then proposed pb Q
    else if h : ∃ p : (PacketVec V k t →ₗ[ZMod 2] ZMod 2) ×
        Submodule (ZMod 2) (PacketVec V k t),
        ∃ c, AnswerableBobUsing ell s q c G pb Q p.1 p.2 then some h.choose
    else none

/-- If `(pb, Q)` is answerable for some critical index, `completeBobChoice` returns a pair `(f, W)`
witnessing `AnswerableBobUsing` for some critical index `c`. -/
theorem completeBobChoice_spec {V : Type*} [Fintype V] [LinearOrder V] {k t : ℕ}
    (ell s q : ℕ) (G : BobTable3 V k t) (proposed : BobChoice V k t)
    (pb : BobPacket3 V k t) (Q : Submodule (ZMod 2) (PacketVec V k t))
    (h : ∃ c, AnswerableBob ell s q c G pb Q) :
    ∃ c f W, completeBobChoice ell s q G proposed pb Q = some (f,W) ∧
      AnswerableBobUsing ell s q c G pb Q f W := by
  classical
  unfold completeBobChoice
  split_ifs with hp hw
  · exact hp
  · obtain ⟨c,hc⟩ := hw.choose_spec
    exact ⟨c, hw.choose.1, hw.choose.2, rfl, hc⟩
  · obtain ⟨c,f,W,hc⟩ := h
    exact (hw ⟨(f,W),c,hc⟩).elim

/-- If block `c` of `pb` does not have size `3k` and `(pb, Q)` is answerable, the pair chosen by
`completeBobChoice` witnesses answerability at the critical index `c`: Definition 6.52 requires
every other block to have size `3k`, so `c` is read off the packet. -/
theorem completeBobChoice_spec_of_short {V : Type*} [Fintype V] [LinearOrder V] {k t : ℕ}
    (ell s q : ℕ) (G : BobTable3 V k t) (proposed : BobChoice V k t)
    (pb : BobPacket3 V k t) (Q : Submodule (ZMod 2) (PacketVec V k t))
    (c : Fin t) (hc : (pb.1 c).card ≠ 3 * k)
    (h : ∃ c', AnswerableBob ell s q c' G pb Q) :
    ∃ f W, completeBobChoice ell s q G proposed pb Q = some (f,W) ∧
      AnswerableBobUsing ell s q c G pb Q f W := by
  obtain ⟨c', f, W, hentry, hvalid⟩ := completeBobChoice_spec ell s q G proposed pb Q h
  have hcc : c = c' := by
    by_contra hne
    exact hc (hvalid.2.1 c hne)
  subst c'
  exact ⟨f, W, hentry, hvalid⟩

/-- If the proposed pair at `(pb, Q)` already witnesses answerability, `completeBobChoice` keeps
it. -/
theorem completeBobChoice_eq_of_valid_entry {V : Type*} [Fintype V] [LinearOrder V] {k t : ℕ}
    (ell s q : ℕ) (G : BobTable3 V k t) (proposed : BobChoice V k t)
    (pb : BobPacket3 V k t) (Q : Submodule (ZMod 2) (PacketVec V k t))
    {c : Fin t} {f : PacketVec V k t →ₗ[ZMod 2] ZMod 2}
    {W : Submodule (ZMod 2) (PacketVec V k t)}
    (hentry : proposed pb Q = some (f,W)) (hvalid : AnswerableBobUsing ell s q c G pb Q f W) :
    completeBobChoice ell s q G proposed pb Q = proposed pb Q := by
  simp only [completeBobChoice, ite_eq_left (show ∃ c f W,
    proposed pb Q = some (f,W) ∧ AnswerableBobUsing ell s q c G pb Q f W from ⟨c,f,W,hentry,hvalid⟩)]

/-- `completeBobChoice` returns `nil` at `(pb, Q)` exactly when `(pb, Q)` is not answerable for
any critical index. -/
theorem completeBobChoice_eq_none_iff {V : Type*} [Fintype V] [LinearOrder V] {k t : ℕ}
    (ell s q : ℕ) (G : BobTable3 V k t) (proposed : BobChoice V k t)
    (pb : BobPacket3 V k t) (Q : Submodule (ZMod 2) (PacketVec V k t)) :
    completeBobChoice ell s q G proposed pb Q = none ↔
      ¬ ∃ c, AnswerableBob ell s q c G pb Q := by
  constructor
  · intro hn ha
    obtain ⟨c,f,W,hc,-⟩ := completeBobChoice_spec ell s q G proposed pb Q ha
    rw [hn] at hc
    cases hc
  · intro hn
    unfold completeBobChoice
    split_ifs with hp hw
    · obtain ⟨c,f,W,-,hv⟩ := hp
      exact (hn ⟨c,f,W,hv⟩).elim
    · obtain ⟨c,hc⟩ := hw.choose_spec
      exact (hn ⟨c,hw.choose.1,hw.choose.2,hc⟩).elim
    · rfl


/-- **Alice's row at a fixed packet, indexed by ambient submodules** (a `PacketTable`); it is
`aliceSubRow`. `aliceRow` presents the same row as a `PartialAssignment` over a Grassmannian, the
form used by the list-decoding bound of `Hardness.FourToOne.Prelim.ListDecoding`; the shadow
measure of §6.5 indexes by ambient submodules. -/
def alicePacketRow {H : Hypergraph3 V} {k t : ℕ} (F : AliceTable3 H k t)
    (pa : AlicePacket3 H k t) : PacketTable t (VertexIndex V k) :=
  aliceSubRow F pa

/-- **§6.5, good tuples, in the shadow measure.** `(ℰ,𝒰,Q,ℰ',𝒰')` is *good* at the critical index
`c` when `𝒢` records a pair `(f,W) = 𝒢[ℰ',𝒰',Q]` witnessing that `(ℰ',𝒰',Q)` is answerable, Bob's
packet is obtained from Alice's by thinning block `c` (`CriticalPacketSets`), every block of Bob's
packet has at least `k` vertices, and `shadowGood` holds: for some `Q* ⊆ Q` of relative
codimension `b ≤ 1`,

  `P_{L ∈ Sh_c(ℓ₁; Q, Q*), L ⊆ W}[ F[ℰ,𝒰,L] = f|_L ] ≥ exp(-q₀⁶)`.

The paper measures this agreement under `P_{L ∈ MGr(ℰ',ℓ₁,·)}[· | Q* ⊆ L ⊆ W]`. That law is not
`2^{-cℓ₁}`-close to the one Claim 6.56 needs (`tv_ge_quarter_of_col_regime` in
`Hardness.FourToOne.Inner.ColumnSpace`; `Hardness/FourToOne/ERRATA.md` E90). The shadow sampler of
`Hardness.FourToOne.Inner.Shadow` conditions on `L ⊓ Q = Q*` instead of `Q* ⊆ L`, and also
requires the upper span `L ⊔ Q` to be a vertex of `MGr` at level `ℓ₁+b`. The game, the questions
and both alphabets are as in the paper.

In `shadowGood` the pair `(Q*, b)` is existentially quantified, while `shadowSampler_S2` takes it
as parameters, so a family of good tuples is first pigeonholed to a common `(Q*, b)` (step 1 of
Lemma 6.60, `exists_pinned_shadow_subfamily`); `shadowGood_of_pinned` passes back from the
pinned form.

The relation `CriticalPacketSets` gives Lemma 6.60's packet-space sum identity
(`IsGood3.zoomOut_sup_codim`); the minimum block size is the Bob-packet domain of Notation 6.34
and leaves room for the upper-code extensions. -/
def IsGood3 {H : Hypergraph3 V} {k t : ℕ} (ell₁ s q₀ : ℕ) (c : Fin t) (F : AliceTable3 H k t)
    (G : BobTable3 V k t) (𝒢 : BobChoice V k t) (pa : AlicePacket3 H k t)
    (pb : BobPacket3 V k t) (Q : Submodule (ZMod 2) (PacketVec V k t)) : Prop :=
  ∃ f W, 𝒢 pb Q = some (f, W) ∧ AnswerableBobUsing ell₁ s q₀ c G pb Q f W ∧
    CriticalPacketSets c (fun j => (tripledOf (pa.1 j)).carrier) pb.1 ∧
    (∀ j, k ≤ (pb.1 j).card) ∧
    shadowGood c pb.1 ell₁ s Q W (alicePacketRow F pa) (f.domRestrict W)
      (Real.exp (-((q₀ : ℝ) ^ 6)))

/-- The pairwise zoom-out bound (9.1) in Lemma 6.60. For good tuples at distinct critical indices
`c ≠ d` with recorded zoom-outs `W` and `Z`, `W ⊔ Z` lies in Alice's packet space with relative
codimension at most `2q₀`. The two Bob packets are thinned from Alice's at different blocks, so
their packet spaces sum to Alice's (`CriticalPacketSets.packetSpace_sup`). -/
theorem IsGood3.zoomOut_sup_codim {H : Hypergraph3 V} {k t ell₁ s q₀ : ℕ}
    {c d : Fin t} {F : AliceTable3 H k t} {G : BobTable3 V k t}
    {𝒢 : BobChoice V k t} {pa : AlicePacket3 H k t}
    {pb pb' : BobPacket3 V k t} {Q : Submodule (ZMod 2) (PacketVec V k t)}
    (hgood : IsGood3 ell₁ s q₀ c F G 𝒢 pa pb Q)
    (hgood' : IsGood3 ell₁ s q₀ d F G 𝒢 pa pb' Q) (hcd : c ≠ d)
    {f g : PacketVec V k t →ₗ[ZMod 2] ZMod 2}
    {W Z : Submodule (ZMod 2) (PacketVec V k t)}
    (hchoice : 𝒢 pb Q = some (f,W)) (hchoice' : 𝒢 pb' Q = some (g,Z)) :
    W ⊔ Z ≤ alicePacketSpace pa ∧ relCodim (alicePacketSpace pa) (W ⊔ Z) ≤ 2*q₀ := by
  obtain ⟨f₀,W₀,h₀,ha,hpacket,-⟩ := hgood
  obtain ⟨g₀,Z₀,h₀',hb,hpacket',-⟩ := hgood'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (h₀.symm.trans hchoice))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (h₀'.symm.trans hchoice'))
  have hsup := hpacket.packetSpace_sup hpacket' hcd
  change bobPacketSpace pb ⊔ bobPacketSpace pb' = alicePacketSpace pa at hsup
  constructor
  · exact sup_le (ha.2.2.1.trans hpacket.packetSpace_le)
      (hb.2.2.1.trans hpacket'.packetSpace_le)
  · calc
      _ ≤ relCodim (bobPacketSpace pb) W₀ + relCodim (bobPacketSpace pb') Z₀ :=
        relCodim_sup_le_of_sup_eq ha.2.2.1 hb.2.2.1 hsup
      _ ≤ q₀+q₀ := Nat.add_le_add ha.2.2.2.1 hb.2.2.2.1
      _ = _ := by omega

/-- Alice's row at a fixed packet as a partial assignment on the `ell`-dimensional subspaces of her
packet space, the form taken by the list decoder `LIST`. -/
def aliceIntrinsicRow {H : Hypergraph3 V} {k t : ℕ} (ell : ℕ)
    (F : AliceTable3 H k t) (pa : AlicePacket3 H k t) :
    PartialAssignment (alicePacketSpace pa) ell :=
  fun L => (alicePacketRow F pa (liftSub (alicePacketSpace pa)
    (L : Submodule F2 (alicePacketSpace pa)))).map (fun f =>
      f.comp (Submodule.equivSubtypeMap (alicePacketSpace pa)
        (L : Submodule F2 (alicePacketSpace pa))).toLinearMap)

/-- **§6.5, excellent tuples.** The pair `(f, W)` recorded by `𝒢` at `(pb, Q)` extends to an
element of the list: for some `Q' ≤ Q` of relative codimension at most 1, contained in Alice's
packet space, some pair `(W'', g)` of `LIST ℓ₁ (2q₀) τ` for Alice's row zoomed in at `Q'` has
`W ≤ W''` and `g = f` on `W`. The list is computed inside Alice's packet space, and codimensions
are relative to it. -/
def IsExcellent3 {H : Hypergraph3 V} {k t : ℕ} (ell₁ q₀ : ℕ) (τ : ℕ → ℝ) (F : AliceTable3 H k t)
    (𝒢 : BobChoice V k t) (pa : AlicePacket3 H k t) (pb : BobPacket3 V k t)
    (Q : Submodule (ZMod 2) (PacketVec V k t)) : Prop :=
  ∃ f W, 𝒢 pb Q = some (f, W) ∧
    ∃ Q' : Submodule (ZMod 2) (PacketVec V k t), Q' ≤ Q ∧ relCodim Q Q' ≤ 1 ∧
      Q' ≤ alicePacketSpace pa ∧
      ∃ p' ∈ LIST ell₁ (2 * q₀) τ (Submodule.comap (alicePacketSpace pa).subtype Q')
        (aliceIntrinsicRow ell₁ F pa),
        W ≤ liftSub (alicePacketSpace pa) p'.W ∧
          ∀ x : p'.W, ((x : alicePacketSpace pa) : PacketVec V k t) ∈ W →
            p'.g x = f ((x : alicePacketSpace pa) : PacketVec V k t)

/-- Transference in Claim 6.56. If the tables are transferable at threshold `η` and Bob's answer at
`(pb, K)` is `f|_K`, then, conditioned on Bob's question being `(pb, K)`, Alice's answer agrees
with `f` with probability at least `η`. -/
theorem dinCond_aliceQAgrees_ge_of_bobAgrees {H : Hypergraph3 V} {k t : ℕ}
    (μ : FDist (DinSample H k t)) (F : AliceTable3 H k t) (G : BobTable3 V k t)
    {η : ℝ} (htr : Transferable3 μ F G η) (pb : BobPacket3 V k t)
    (f : PacketVec V k t →ₗ[ZMod 2] ZMod 2)
    (K : Submodule (ZMod 2) (PacketVec V k t)) (hG : BobAgrees G pb f K) :
    η ≤ dinCond μ (fun z => z.2.2 = (pb.1,pb.2,K)) (fun z => AliceQAgrees F f z.1) := by
  obtain ⟨g,hg,hgf⟩ := hG
  have hne : G (pb.1,pb.2,K) ≠ none := by rw [hg]; simp
  refine (htr.2 (pb.1,pb.2,K) hne).trans ?_
  unfold vrf3BobQ dinCond
  apply div_le_div_of_nonneg_right _ (dinProb_nonneg _ _)
  apply dinProb_mono
  rintro ⟨y, ⟨Q,xb⟩, c⟩ ⟨hx,hv⟩
  change xb = (pb.1,pb.2,K) at hx
  subst xb
  obtain ⟨hLK, hcomp, -⟩ := hv
  change (G (pb.1,pb.2,K)).map (fun g => g.comp (Submodule.inclusion hLK)) = F y at hcomp
  rw [hg, Option.map_some] at hcomp
  refine ⟨rfl, g.comp (Submodule.inclusion hLK), hcomp.symm, ?_⟩
  intro v
  exact hgf ⟨v,hLK v.property⟩

/-- The two-stage agreement bound before (6.24). If `(pb, Q)` is answerable using `(f, W)` and the
tables are transferable at threshold `η`, then the average over `K ∈ MGr(ℰ', ℓ+1, 2^{ℓ-1}s)` with
`Q ≤ K ≤ W` of the conditional probability, given Bob's question `(pb, K)`, that Alice's answer
agrees with `f` is at least `η·exp(-q⁵)`. -/
theorem AnswerableBobUsing.twoStage_agreement_ge {H : Hypergraph3 V} {k t : ℕ}
    (ell s q : ℕ) (c : Fin t) (μ : FDist (DinSample H k t))
    (F : AliceTable3 H k t) (G : BobTable3 V k t) {η : ℝ}
    (hη : 0 ≤ η) (htr : Transferable3 μ F G η) (pb : BobPacket3 V k t)
    (Q : Submodule (ZMod 2) (PacketVec V k t))
    (f : PacketVec V k t →ₗ[ZMod 2] ZMod 2)
    (W : Submodule (ZMod 2) (PacketVec V k t))
    (h : AnswerableBobUsing ell s q c G pb Q f W) :
    η * Real.exp (-((q : ℝ)^5)) ≤
      (∑ K ∈ (mgrFinset (critOne c) pb.1 (ell+1) (2^(ell-1)*s)).filter
          (fun K => Q ≤ K ∧ K ≤ W),
        dinCond μ (fun z => z.2.2 = (pb.1,pb.2,K)) (fun z => AliceQAgrees F f z.1)) /
      (((mgrFinset (critOne c) pb.1 (ell+1) (2^(ell-1)*s)).filter
          (fun K => Q ≤ K ∧ K ≤ W)).card : ℝ) := by
  classical
  let S := (mgrFinset (critOne c) pb.1 (ell+1) (2^(ell-1)*s)).filter
    (fun K => Q ≤ K ∧ K ≤ W)
  let a := fun K => dinCond μ (fun z => z.2.2 = (pb.1,pb.2,K))
    (fun z => AliceQAgrees F f z.1)
  have hsum : η * ((S.filter (BobAgrees G pb f)).card : ℝ) ≤ ∑ K ∈ S, a K := by
    calc
      _ = ∑ _K ∈ S.filter (BobAgrees G pb f), η := by simp [mul_comm]
      _ ≤ ∑ K ∈ S.filter (BobAgrees G pb f), a K := by
        refine Finset.sum_le_sum fun K hK => ?_
        exact dinCond_aliceQAgrees_ge_of_bobAgrees μ F G htr pb f K
          (Finset.mem_filter.mp hK).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun K _ _ => dinCond_nonneg _ _ _)
  have hagr : Real.exp (-((q : ℝ)^5)) ≤
      ((S.filter (BobAgrees G pb f)).card : ℝ) / (S.card : ℝ) := by
    have hh := h.2.2.2.2
    rw [condProb_eq_finsetProb, finsetProb_eq_card_div] at hh
    exact hh
  calc
    _ ≤ η * (((S.filter (BobAgrees G pb f)).card : ℝ) / (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hagr hη
    _ = (η * ((S.filter (BobAgrees G pb f)).card : ℝ)) / (S.card : ℝ) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)

/-! ### Claims 6.56, 6.57, 6.58 -/

-- The rest of the proof of Claim 6.56 (the conditional flag law and the mass of good tuples) is
-- in `Hardness.FourToOne.Inner.GoodTuples`.


/-- **Step 1 of Lemma 6.60 (§6.7), averaging.** For a labelling `lab` of a finite set `s` by a
nonempty finite type `β`, some label has a fibre of size at least `|s|/|β|`.

Lemma 6.60 uses it to fix `Q'` and the codimension `w` simultaneously on a large subfamily of the
`m` Bob packets; the paper's fraction `2^{-2q₀²}` also needs a bound on the number of labels,
`card_le_submodule_le_two_pow_sq` below. The bound is stated over `ℝ`, without rounding. -/
theorem exists_fiber_card_ge_average {ι β : Type*} [DecidableEq β] [Fintype β] [Nonempty β]
    (s : Finset ι) (lab : ι → β) :
    ∃ b : β, (s.card : ℝ) / (Fintype.card β : ℝ) ≤ ((s.filter fun i => lab i = b).card : ℝ) := by
  classical
  have hsum : ∑ b : β, ((s.filter fun i => lab i = b).card : ℝ) = (s.card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    exact (Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_univ (lab i))).symm
  have hconst : ∑ _b : β, (s.card : ℝ) / (Fintype.card β : ℝ) = (s.card : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (0 : ℝ) < (Fintype.card β : ℝ) := by exact_mod_cast Fintype.card_pos
    field_simp
  obtain ⟨b, -, hb⟩ :=
    Finset.exists_le_of_sum_le (s := (Finset.univ : Finset β))
      (f := fun _ : β => (s.card : ℝ) / (Fintype.card β : ℝ))
      (g := fun b : β => ((s.filter fun i => lab i = b).card : ℝ))
      Finset.univ_nonempty (le_of_eq (by rw [hconst, hsum]))
  exact ⟨b, hb⟩

/-- `exists_fiber_card_ge_average` with an upper bound `N ≥ |β|` on the number of labels: some
fibre has size at least `|s|/N`. -/
theorem exists_fiber_card_ge_of_card_le {ι β : Type*} [DecidableEq β] [Fintype β] [Nonempty β]
    (s : Finset ι) (lab : ι → β) (N : ℕ) (hN : Fintype.card β ≤ N) :
    ∃ b : β, (s.card : ℝ) / (N : ℝ) ≤ ((s.filter fun i => lab i = b).card : ℝ) := by
  obtain ⟨b, hb⟩ := exists_fiber_card_ge_average s lab
  refine ⟨b, le_trans ?_ hb⟩
  have hpos : (0 : ℝ) < (Fintype.card β : ℝ) := by exact_mod_cast Fintype.card_pos
  have hNR : (Fintype.card β : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  gcongr

/-- If `dim X ≤ n`, then `X` has at most `|X|^n` subspaces: every subspace is the span of some
`n`-tuple of vectors (a basis padded with zeros). -/
theorem card_submodule_le_pow {X : Type*} [AddCommGroup X] [Module F2 X] [Module.Finite F2 X]
    (n : ℕ) (hn : Module.finrank F2 X ≤ n) :
    Nat.card (Submodule F2 X) ≤ Nat.card X ^ n := by
  classical
  have hfinX : Finite X := Module.finite_of_finite F2
  have hsurj : Function.Surjective
      (fun v : Fin n → X => Submodule.span F2 (Set.range v)) := by
    intro L
    have hm : Module.finrank F2 L ≤ n := (Submodule.finrank_le L).trans hn
    set b := Module.finBasis F2 L with hb
    set v : Fin n → X :=
      fun i => if h : (i : ℕ) < Module.finrank F2 L then (b ⟨i, h⟩ : X) else 0 with hv
    refine ⟨v, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      rintro x ⟨i, rfl⟩
      simp only [hv]
      split
      · exact (b _).2
      · exact L.zero_mem
    · have hL : L = Submodule.span F2 (L.subtype '' Set.range b) := by
        rw [← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
      have hsub : (L.subtype '' Set.range b) ⊆ Set.range v := by
        rintro y ⟨-, ⟨j, rfl⟩, rfl⟩
        exact ⟨⟨(j : ℕ), lt_of_lt_of_le j.2 hm⟩, by simp [hv, j.2]⟩
      exact hL.le.trans (Submodule.span_mono hsub)
  calc Nat.card (Submodule F2 X)
      ≤ Nat.card (Fin n → X) := Nat.card_le_card_of_surjective _ hsurj
    _ = Nat.card X ^ n := by rw [Nat.card_pi]; simp

/-- **A space of dimension `≤ n` over `𝔽₂` has at most `2^{n²}` subspaces.** -/
theorem card_submodule_le_two_pow_sq {X : Type*} [AddCommGroup X] [Module F2 X]
    [Module.Finite F2 X] (n : ℕ) (hn : Module.finrank F2 X ≤ n) :
    Nat.card (Submodule F2 X) ≤ 2 ^ (n * n) := by
  have hcard : Nat.card X = 2 ^ Module.finrank F2 X := by
    have : Finite X := Module.finite_of_finite F2
    have := Fintype.ofFinite X
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F2) (V := X)]
    simp [F2]
  calc Nat.card (Submodule F2 X) ≤ Nat.card X ^ n := card_submodule_le_pow n hn
    _ = 2 ^ (Module.finrank F2 X * n) := by rw [hcard, ← pow_mul]
    _ ≤ 2 ^ (n * n) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right n hn)

/-- The subspaces of the ambient space contained in a fixed `Q` with `dim Q ≤ n` number at most
`2^{n²}`. This is the form of Lemma 6.60's label set, since the `Q*` of `shadowGood` is an ambient
submodule with `Q* ≤ Q`. -/
theorem card_le_submodule_le_two_pow_sq {X : Type*} [AddCommGroup X] [Module F2 X]
    [Module.Finite F2 X] (Q : Submodule F2 X) (n : ℕ) (hn : Module.finrank F2 Q ≤ n) :
    Nat.card {Q' : Submodule F2 X // Q' ≤ Q} ≤ 2 ^ (n * n) := by
  have hcongr : Nat.card {Q' : Submodule F2 X // Q' ≤ Q} = Nat.card (Submodule F2 Q) :=
    (Nat.card_congr (Submodule.mapIic Q).toEquiv).symm
  rw [hcongr]
  exact card_submodule_le_two_pow_sq n hn

/-- **Step 1 of Lemma 6.60 (§6.7), pigeonholing.** If `dim Q ≤ q₀` and each of `m` indices
carries a label `(Q*, j)` with `Q* ≤ Q` and `j ≤ B`, some label `(Q', b)` is shared by at least
`m/(2^{q₀²}(B+1))` of them.

Lemma 6.60 pins the pair `(Q*, b)` of `shadowGood` this way because `shadowSampler_S2` (in
`Hardness.FourToOne.Inner.Shadow`) takes `Q'` and `b` as parameters, while `shadowGood` quantifies
them existentially. `exists_pinned_shadow_subfamily` pins the shadow pair together with the
zoom-out codimension.

The label type is nonempty (`(⊥, 0)`) for all `m`, `B` and `Q`, and at `m = 0` the conclusion
reads `0 ≤ 0`. -/
theorem exists_pinned_label {X : Type*} [AddCommGroup X] [Module F2 X]
    [Module.Finite F2 X] {m : ℕ} (Q : Submodule F2 X) (q₀ B : ℕ)
    (hQ : Module.finrank F2 Q ≤ q₀) (lab : Fin m → Submodule F2 X × ℕ)
    (hlab : ∀ i, (lab i).1 ≤ Q ∧ (lab i).2 ≤ B) :
    ∃ (Q' : Submodule F2 X) (b : ℕ), Q' ≤ Q ∧ b ≤ B ∧
      (m : ℝ) / (2 ^ (q₀ * q₀) * (B + 1))
        ≤ ((Finset.univ.filter fun i : Fin m => lab i = (Q', b)).card : ℝ) := by
  classical
  have hfinX : Finite X := Module.finite_of_finite F2
  have : Fintype {Q' : Submodule F2 X // Q' ≤ Q} := Fintype.ofFinite _
  have : Fintype ({Q' : Submodule F2 X // Q' ≤ Q} × Fin (B + 1)) := Fintype.ofFinite _
  have : Nonempty ({Q' : Submodule F2 X // Q' ≤ Q} × Fin (B + 1)) := ⟨⟨⟨⊥, bot_le⟩, 0⟩⟩
  have hcardβ : Fintype.card ({Q' : Submodule F2 X // Q' ≤ Q} × Fin (B + 1))
      ≤ 2 ^ (q₀ * q₀) * (B + 1) := by
    have h₁ : Nat.card {Q' : Submodule F2 X // Q' ≤ Q} ≤ 2 ^ (q₀ * q₀) :=
      card_le_submodule_le_two_pow_sq Q q₀ hQ
    have h₂ : Nat.card ({Q' : Submodule F2 X // Q' ≤ Q} × Fin (B + 1))
        = Nat.card {Q' : Submodule F2 X // Q' ≤ Q} * (B + 1) := by
      rw [Nat.card_prod]; simp
    have h₃ : Nat.card ({Q' : Submodule F2 X // Q' ≤ Q} × Fin (B + 1))
        ≤ 2 ^ (q₀ * q₀) * (B + 1) := by
      rw [h₂]
      exact Nat.mul_le_mul_right (B + 1) h₁
    rwa [Nat.card_eq_fintype_card] at h₃
  obtain ⟨⟨⟨Q', hQ'⟩, b⟩, hb⟩ :=
    exists_fiber_card_ge_of_card_le (Finset.univ : Finset (Fin m))
      (fun i => (⟨(lab i).1, (hlab i).1⟩, ⟨(lab i).2, by have := (hlab i).2; omega⟩)) _ hcardβ
  have hfilter : (Finset.univ.filter fun i : Fin m =>
        ((⟨(lab i).1, (hlab i).1⟩, ⟨(lab i).2, by have := (hlab i).2; omega⟩) :
          {Q' : Submodule F2 X // Q' ≤ Q} × Fin (B + 1)) = (⟨Q', hQ'⟩, b))
      = (Finset.univ.filter fun i : Fin m => lab i = (Q', (b : ℕ))) := by
    refine Finset.filter_congr fun i _ => ?_
    simp [Prod.ext_iff, Subtype.ext_iff, Fin.ext_iff]
  rw [hfilter] at hb
  refine ⟨Q', (b : ℕ), hQ', Nat.lt_succ_iff.1 b.isLt, le_trans (le_of_eq ?_) (by simpa using hb)⟩
  ring

/-- The case `B = 1` of `exists_pinned_label`: a common pair `(Q*, b)` with `b ≤ 1` on at least a
`2^{-(q₀²+1)}` fraction of the indices. Since `2^{q₀²+1} ≤ 2^{2q₀²}` for `q₀ ≥ 1`, this is at
least the paper's fraction `2^{-2q₀²}`. -/
theorem exists_pinned_shadow_label {X : Type*} [AddCommGroup X] [Module F2 X]
    [Module.Finite F2 X] {m : ℕ} (Q : Submodule F2 X) (q₀ : ℕ)
    (hQ : Module.finrank F2 Q ≤ q₀) (lab : Fin m → Submodule F2 X × ℕ)
    (hlab : ∀ i, (lab i).1 ≤ Q ∧ (lab i).2 ≤ 1) :
    ∃ (Q' : Submodule F2 X) (b : ℕ), Q' ≤ Q ∧ b ≤ 1 ∧
      (m : ℝ) / 2 ^ (q₀ * q₀ + 1)
        ≤ ((Finset.univ.filter fun i : Fin m => lab i = (Q', b)).card : ℝ) := by
  obtain ⟨Q', b, hQ', hb1, hb⟩ := exists_pinned_label Q q₀ 1 hQ lab hlab
  refine ⟨Q', b, hQ', hb1, le_trans (le_of_eq ?_) hb⟩
  rw [pow_succ]
  norm_num

/-- **Step 1 of Lemma 6.60 for a family of shadow-good tuples.** Let `dim Q ≤ q₀`, and let each of
`m > 0` tuples `i` have a zoom-out `Ws i` of relative codimension at most `q₀` in its packet space
and satisfy `shadowGood` at threshold `η`. Then there are `Q' ≤ Q` with
`dim Q = dim Q' + b`, `b ≤ 1`, a codimension `w ≤ q₀`, and a subfamily `S` with
`|S| ≥ m/(2^{q₀²}·2(q₀+1))` on which every `Ws i` has codimension exactly `w` and the shadow
agreement at the pinned `(Q', b)` is at least `η`. -/
theorem exists_pinned_shadow_subfamily {ι : Type*} [Fintype ι] [DecidableEq ι] {t m : ℕ}
    (ℓ s q₀ : ℕ) (hm : 0 < m)
    (cs : Fin m → Fin t) (Es : Fin m → Fin t → Finset ι)
    (Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (Ws : Fin m → Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (F : PacketTable t ι) (fs : (i : Fin m) → (Ws i →ₗ[ZMod 2] ZMod 2)) (η : ℝ)
    (hQ : Module.finrank Boolean.F2 Q ≤ q₀)
    (hw : ∀ i, relCodim (packetSpace (Es i)) (Ws i) ≤ q₀)
    (hgood : ∀ i, shadowGood (cs i) (Es i) ℓ s Q (Ws i) F (fs i) η) :
    ∃ (S : Finset (Fin m)) (Q' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
      (b w : ℕ),
      b ≤ 1 ∧ Q' ≤ Q ∧ Module.finrank (ZMod 2) Q = Module.finrank (ZMod 2) Q' + b ∧
      w ≤ q₀ ∧ (m : ℝ)/(2^(q₀*q₀)*(2*(q₀+1))) ≤ (S.card : ℝ) ∧
      ∀ i ∈ S, relCodim (packetSpace (Es i)) (Ws i) = w ∧
        η ≤ finsetProb (shadowFinset (cs i) (Es i) ℓ s ℓ b Q Q' (Ws i))
          (TableAgrees F (fs i)) := by
  classical
  unfold shadowGood at hgood
  choose Qs bs hb hQs hrank hagree using hgood
  let B := {Q' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) // Q' ≤ Q} ×
    Fin 2 × Fin (q₀+1)
  let : Fintype B := Fintype.ofFinite _
  let : Nonempty B := ⟨(⟨⊥,bot_le⟩,0,0)⟩
  let lab : Fin m → B := fun i =>
    (⟨Qs i,hQs i⟩,⟨bs i,by have := hb i; omega⟩,
      ⟨relCodim (packetSpace (Es i)) (Ws i),Nat.lt_succ_of_le (hw i)⟩)
  let N := 2^(q₀*q₀)*(2*(q₀+1))
  have hN : Fintype.card B ≤ N := by
    have hsub := card_le_submodule_le_two_pow_sq Q q₀ hQ
    rw [← Nat.card_eq_fintype_card]
    dsimp [B,N]
    rw [Nat.card_prod,Nat.card_prod,Nat.card_fin,Nat.card_fin]
    exact Nat.mul_le_mul_right (2*(q₀+1)) hsub
  obtain ⟨label,hcount⟩ := exists_fiber_card_ge_of_card_le
    (Finset.univ : Finset (Fin m)) lab N hN
  let S := Finset.univ.filter fun i => lab i = label
  have hScount : (m : ℝ)/(N : ℝ) ≤ (S.card : ℝ) := by
    simpa only [Finset.card_univ,Fintype.card_fin] using hcount
  have hSpos : 0 < S.card := by
    have hpos : (0 : ℝ) < (m : ℝ)/(N : ℝ) :=
      div_pos (Nat.cast_pos.mpr hm) (by dsimp [N]; positivity)
    exact_mod_cast lt_of_lt_of_le hpos hScount
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hSpos
  have hlab (j : Fin m) (hj : j ∈ S) : lab j = label := (Finset.mem_filter.mp hj).2
  have hQi (j : Fin m) (hj : j ∈ S) : Qs j = label.1.1 :=
    congrArg (fun z : B => z.1.1) (hlab j hj)
  have hbi (j : Fin m) (hj : j ∈ S) : bs j = label.2.1.val :=
    congrArg (fun z : B => z.2.1.val) (hlab j hj)
  have hwi (j : Fin m) (hj : j ∈ S) :
      relCodim (packetSpace (Es j)) (Ws j) = label.2.2.val :=
    congrArg (fun z : B => z.2.2.val) (hlab j hj)
  refine ⟨S,label.1.1,label.2.1.val,label.2.2.val,
    by have := label.2.1.isLt; omega,label.1.2,?_,
    Nat.le_of_lt_succ label.2.2.isLt,?_,?_⟩
  · rw [← hQi i hi,← hbi i hi]
    exact hrank i
  · simpa only [N,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] using hScount
  · intro j hj
    refine ⟨hwi j hj,?_⟩
    rw [← hQi j hj,← hbi j hj]
    exact hagree j

/-! ### The second-moment engine of Lemma 6.60 (steps 3-5) -/

/-- **Cauchy–Schwarz on the support.** `(∑_{i∈s} f i)² ≤ |{i ∈ s : f i ≠ 0}| · ∑_{i∈s} f i²`.

Bounding by the support rather than by `|s|` is what lets the second-moment method of §6.7 bound
the support from below. No sign hypothesis on `f` is needed. -/
theorem sq_sum_le_card_support_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ ((s.filter fun i => f i ≠ 0).card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  classical
  have hsum : ∑ i ∈ s, f i = ∑ i ∈ s.filter (fun i => f i ≠ 0), f i :=
    (Finset.sum_filter_ne_zero s).symm
  have hsq : ∑ i ∈ s.filter (fun i => f i ≠ 0), f i ^ 2 ≤ ∑ i ∈ s, f i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => sq_nonneg _)
  calc (∑ i ∈ s, f i) ^ 2 = (∑ i ∈ s.filter (fun i => f i ≠ 0), f i) ^ 2 := by rw [hsum]
    _ ≤ ((s.filter fun i => f i ≠ 0).card : ℝ)
          * ∑ i ∈ s.filter (fun i => f i ≠ 0), f i ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ ((s.filter fun i => f i ≠ 0).card : ℝ) * ∑ i ∈ s, f i ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)

/-- **The second-moment method.** If `f` has mean at least `α ≥ 0` and mean square at most `β > 0`
over a nonempty finite set `s`, then `f ≠ 0` on at least an `α²/β` fraction of `s`.

This is the Paley–Zygmund inequality at threshold zero. In Lemma 6.60 it turns the first moment
(step 3, `P[𝒵ⱼ | 𝒳ⱼ ∧ 𝒴ⱼ] ≥ exp(-q₀⁷)`) and the second moment ((6.40)/(6.41), step 4) into the
agreement bound used with Lemma 6.61.

The hypothesis `s.Nonempty` is needed: for `s = ∅` both moment hypotheses hold and the right-hand
side is `0/0 = 0`. -/
theorem frac_ne_zero_ge_of_moments {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 < β)
    (h1 : α * s.card ≤ ∑ i ∈ s, f i)
    (h2 : ∑ i ∈ s, f i ^ 2 ≤ β * s.card) :
    α ^ 2 / β ≤ ((s.filter fun i => f i ≠ 0).card : ℝ) / (s.card : ℝ) := by
  classical
  have hN : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hs
  set K : ℝ := ((s.filter fun i => f i ≠ 0).card : ℝ) with hK
  have hKnn : 0 ≤ K := Nat.cast_nonneg _
  have hfirst : (α * s.card) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have hchain : (α * s.card) ^ 2 ≤ K * (β * s.card) :=
    hfirst.trans ((sq_sum_le_card_support_mul_sum_sq s f).trans
      (mul_le_mul_of_nonneg_left h2 hKnn))
  have hkey : α ^ 2 * (s.card : ℝ) ≤ K * β := by nlinarith
  rw [div_le_div_iff₀ hβ hN]
  nlinarith

/-- **The second-moment method for `unifProb`.** If `X` on a nonempty finite type has mean at least
`exp(-x)` and mean square at most `exp(4x)`, and `X a ≠ 0` implies `E a`, then `E` has probability
at least `exp(-6x) = exp(-x)²/exp(4x)`. `[Nonempty ι]` is needed for the same reason as in
`frac_ne_zero_ge_of_moments`. -/
theorem unifProb_ge_of_moments {ι : Type*} [Fintype ι] [Nonempty ι] (E : ι → Prop)
    (X : ι → ℝ) (hX : ∀ a, X a ≠ 0 → E a) (x : ℝ)
    (h1 : Real.exp (-x) * (Fintype.card ι : ℝ) ≤ ∑ a, X a)
    (h2 : ∑ a, X a ^ 2 ≤ Real.exp (4 * x) * (Fintype.card ι : ℝ)) :
    Real.exp (-6 * x) ≤ unifProb ι E := by
  classical
  have hcard : ((Finset.univ : Finset ι).card : ℝ) = (Fintype.card ι : ℝ) := by
    rw [Finset.card_univ]
  have hmom := frac_ne_zero_ge_of_moments (Finset.univ : Finset ι) Finset.univ_nonempty X
      (Real.exp (-x)) (Real.exp (4 * x)) (Real.exp_pos _).le (Real.exp_pos _)
      (by rw [hcard]; exact h1) (by rw [hcard]; exact h2)
  have hconst : Real.exp (-x) ^ 2 / Real.exp (4 * x) = Real.exp (-6 * x) := by
    have hsq : Real.exp (-x) ^ 2 = Real.exp (-2 * x) := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [hsq, ← Real.exp_sub]
    congr 1
    ring
  rw [hconst] at hmom
  have hsub : (Finset.univ.filter fun a => X a ≠ 0) ⊆ Finset.univ.filter E := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact hX a ha
  have hNpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [unifProb_eq_card_div]
  refine hmom.trans ?_
  rw [hcard]
  gcongr

/-- If Alice's row at `pa` agrees with the same functional `f` on `L₁` and on `L₂`, the pair passes
the meet test `AgreeOnMeet`: the two answers coincide on `L₁ ⊓ L₂`, and the answer at `L₁` is not
`nil`. Hence every pair where `petalAgreeCount` is nonzero passes the test
(`agreeWindow_ge_of_moments`). -/
theorem agreeOnMeet_of_aliceAgrees {H : Hypergraph3 V} {k t ell : ℕ} (F : AliceTable3 H k t)
    (pa : AlicePacket3 H k t) (f : PacketVec V k t →ₗ[ZMod 2] ZMod 2)
    {L₁ L₂ : Gr (PacketVec V k t) ell}
    (h₁ : AliceAgrees F pa f L₁) (h₂ : AliceAgrees F pa f L₂) :
    AgreeOnMeet (aliceRow ell F pa) L₁ L₂ := by
  obtain ⟨g₁, hg₁, hv₁⟩ := h₁
  obtain ⟨g₂, hg₂, hv₂⟩ := h₂
  refine ⟨?_, by rw [hg₁]; exact Option.some_ne_none _⟩
  rw [hg₁, hg₂]
  simp only [Option.map_some, Option.some.injEq]
  ext x
  simp only [resLE_apply]
  rw [hv₁, hv₂]

/-- The index set of the test `agree(ℰ,𝒰,W,Q')` of §6.7: ordered pairs `(L₁, L₂)` of
`ℓ₁`-dimensional subspaces with `Q' ⊆ L₁, L₂ ⊆ W` and `dim(L₁ ∩ L₂) = ⌊ℓ₁/10⌋`.

The intersection dimension is the paper's `d = ⌊ℓ₁/10⌋` (with `D = 2ℓ₁ − d`), not `q₀`;
`Hardness.FourToOne.Inner.Shadow` records the same correction for the second span of
Equation (9.2). It is an `abbrev` so that its `Fintype` instance is found. -/
abbrev AgreePairs {k t : ℕ} (ell₁ : ℕ) (Q' W : Submodule (ZMod 2) (PacketVec V k t)) : Type _ :=
    {e : Gr (PacketVec V k t) ell₁ × Gr (PacketVec V k t) ell₁ //
      Q' ≤ (e.1 : Submodule F2 (PacketVec V k t)) ∧
        (e.1 : Submodule F2 (PacketVec V k t)) ≤ W ∧
        Q' ≤ (e.2 : Submodule F2 (PacketVec V k t)) ∧
        (e.2 : Submodule F2 (PacketVec V k t)) ≤ W ∧
        Module.finrank F2 ↥((e.1 : Submodule F2 (PacketVec V k t)) ⊓
          (e.2 : Submodule F2 (PacketVec V k t))) = ell₁ / 10}

/-- `agree(ℰ,𝒰,W,Q')` of §6.7: the probability, over a uniform pair in `AgreePairs ℓ₁ Q' W`, that
Alice's row at `pa` passes the meet test `AgreeOnMeet`. This is the passing probability of the
Grassmann linearity test with small intersection `⌊ℓ₁/10⌋`. -/
def agreeWindow {H : Hypergraph3 V} {k t : ℕ} (ell₁ : ℕ) (F : AliceTable3 H k t)
    (pa : AlicePacket3 H k t) (Q' W : Submodule (ZMod 2) (PacketVec V k t)) : ℝ :=
  unifProb (AgreePairs ell₁ Q' W) fun e => AgreeOnMeet (aliceRow ell₁ F pa) e.1.1 e.1.2

/-- **The counting function of §6.7's moment computation.** On a pair `(L₁, L₂)`, the number of
indices `j < m` such that Alice's row at `pa` agrees with `fs j` on both `L₁` and `L₂`.

Its first moment is step 3 of Lemma 6.60 and its second moment step 4. A pair where it is nonzero
passes the test (`agreeOnMeet_of_aliceAgrees`), so the second-moment method bounds
`agreeWindow` (`agreeWindow_ge_of_moments`). -/
def petalAgreeCount {H : Hypergraph3 V} {k t : ℕ} (ell₁ m : ℕ) (F : AliceTable3 H k t)
    (pa : AlicePacket3 H k t) (fs : Fin m → PacketVec V k t →ₗ[ZMod 2] ZMod 2)
    (e : Gr (PacketVec V k t) ell₁ × Gr (PacketVec V k t) ell₁) : ℝ :=
  ((Finset.univ.filter fun j : Fin m =>
      AliceAgrees F pa (fs j) e.1 ∧ AliceAgrees F pa (fs j) e.2).card : ℝ)

/-- **Steps 3 and 4 of Lemma 6.60, combined.** If `petalAgreeCount` has mean at least `exp(-x)` and
mean square at most `exp(4x)` over `AgreePairs ℓ₁ Q' W`, then `agree(ℰ,𝒰,W,Q') ≥ exp(-6x)`. At
`x = q₀⁷` this is the threshold `exp(-6q₀⁷)` used with Lemma 6.61. The proof is
`unifProb_ge_of_moments` together with `agreeOnMeet_of_aliceAgrees`; the two moment bounds are the
hypotheses `h1` and `h2`.

The instance `Nonempty (AgreePairs ℓ₁ Q' W)` is needed (see `frac_ne_zero_ge_of_moments`). It
holds under the dimension hypotheses of Lemma 6.61, `dim Q' ≤ ⌊ℓ₁/10⌋` and `2ℓ₁ ≤ dim W`. -/
theorem agreeWindow_ge_of_moments {H : Hypergraph3 V} {k t : ℕ} (ell₁ m : ℕ)
    (F : AliceTable3 H k t) (pa : AlicePacket3 H k t)
    (Q' W : Submodule (ZMod 2) (PacketVec V k t))
    (fs : Fin m → PacketVec V k t →ₗ[ZMod 2] ZMod 2)
    [hne : Nonempty (AgreePairs ell₁ Q' W)] (x : ℝ)
    (h1 : Real.exp (-x) * (Fintype.card (AgreePairs ell₁ Q' W) : ℝ)
      ≤ ∑ e : AgreePairs ell₁ Q' W, petalAgreeCount ell₁ m F pa fs e.1)
    (h2 : ∑ e : AgreePairs ell₁ Q' W, petalAgreeCount ell₁ m F pa fs e.1 ^ 2
      ≤ Real.exp (4 * x) * (Fintype.card (AgreePairs ell₁ Q' W) : ℝ)) :
    Real.exp (-6 * x) ≤ agreeWindow ell₁ F pa Q' W := by
  classical
  unfold agreeWindow
  refine unifProb_ge_of_moments
    (fun e : AgreePairs ell₁ Q' W => AgreeOnMeet (aliceRow ell₁ F pa) e.1.1 e.1.2)
    (fun e => petalAgreeCount ell₁ m F pa fs e.1) ?_ x h1 h2
  intro e he
  simp only [petalAgreeCount, ne_eq, Nat.cast_eq_zero] at he
  obtain ⟨j, hj⟩ := Finset.card_ne_zero.1 he
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact agreeOnMeet_of_aliceAgrees F pa (fs j) hj.1 hj.2

/-- `exp(-100x) ≤ exp(-6x)³/1000` for `x ≥ 1`: the constant of step 5 of Lemma 6.60, applied at
`x = q₀⁷`.  Lemma 6.61 cubes the agreement and pays a `1/1000`, and `exp(-6q₀⁷)` cubed is
`exp(-18q₀⁷)`; the lemma's target is `exp(-100q₀⁷)`, so the `1/1000` is absorbed by the gap
between `18` and `100`.  The requirement is only `82q₀⁷ ≥ log 1000`, and `q₀ ≥ 1` gives
`82 ≥ 10 ≥ log 1000`. -/
theorem exp_neg_hundred_le_cube_exp_neg_six {x : ℝ} (hx : 1 ≤ x) :
    Real.exp (-100 * x) ≤ Real.exp (-6 * x) ^ 3 / 1000 := by
  have hcube : Real.exp (-6 * x) ^ 3 = Real.exp (-18 * x) := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [hcube, le_div_iff₀ (by norm_num : (0:ℝ) < 1000)]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have h1000 : (1000 : ℝ) ≤ Real.exp 10 := by
    have hp : (2 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) h2 10
    have he : Real.exp 1 ^ 10 = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he] at hp; linarith
  have hstep : Real.exp (-100 * x) * 1000
      ≤ Real.exp (-100 * x) * Real.exp (10 + 72 * x) := by
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact h1000.trans (Real.exp_le_exp.2 (by nlinarith))
  refine hstep.trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- `agreeWindow ℓ F pa Q W` is the probability, over a uniform pair in
`exactPairFinset ℓ (ℓ/10) Q W` (ordered pairs of `ℓ`-dimensional subspaces between `Q` and `W`
meeting in dimension `ℓ/10`), that Alice's row passes `TableAgreeOnMeet`.  This rewrites the test
over subtypes of `Gr` as a probability over ambient subspaces. -/
theorem agreeWindow_eq_exactPairProb {H : Hypergraph3 V} {k t : ℕ}
    (ℓ : ℕ) (F : AliceTable3 H k t) (pa : AlicePacket3 H k t)
    (Q W : Submodule (ZMod 2) (PacketVec V k t)) :
    agreeWindow ℓ F pa Q W =
      finsetProb (exactPairFinset ℓ (ℓ/10) Q W)
        (fun p => TableAgreeOnMeet (alicePacketRow F pa) p.1 p.2) := by
  classical
  rw [agreeWindow, unifProb_eq_finsetProb]
  refine finsetProb_bij _ _
    (fun e : AgreePairs ℓ Q W =>
      ((e.1.1 : Submodule (ZMod 2) (PacketVec V k t)),
        (e.1.2 : Submodule (ZMod 2) (PacketVec V k t))))
    _ _ ?_ ?_ ?_ ?_
  · intro e _
    rcases e.2 with ⟨hQ1,h1W,hQ2,h2W,hmeet⟩
    simp only [exactPairFinset, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨mem_midFinset.mpr ⟨hQ1,h1W,e.1.1.2⟩,
      mem_midFinset.mpr ⟨hQ2,h2W,e.1.2.2⟩⟩,hmeet⟩
  · intro e₁ _ e₂ _ heq
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (congrArg Prod.fst heq))
      (Subtype.ext (congrArg Prod.snd heq))
  · intro p hp
    simp only [exactPairFinset, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hp1,hp2⟩,hmeet⟩ := hp
    obtain ⟨hQ1,h1W,hdim1⟩ := mem_midFinset.mp hp1
    obtain ⟨hQ2,h2W,hdim2⟩ := mem_midFinset.mp hp2
    exact ⟨⟨(⟨p.1,hdim1⟩,⟨p.2,hdim2⟩),hQ1,h1W,hQ2,h2W,hmeet⟩,
      Finset.mem_univ _,rfl⟩
  · intro e _
    rfl

/-- The row-law comparison after Equation (6.44).  For the pinned row sampler
`rowSampleFinset (shadowD ℓ) q' pre W`, whose first `q'` rows are a basis of `Q`, the probability
that Alice's row passes `TableAgreeOnMeet` on the sampled pair, minus the probability bound
`(1/2)^(dim W - shadowD ℓ)` that the rows are dependent, is at most `agreeWindow ℓ F pa Q W`.
This is the lower half of `abs_exactPair_sub_rowProb_le`. -/
theorem agreeWindow_ge_rowProb_sub_frame {H : Hypergraph3 V} {k t : ℕ}
    (ℓ q' : ℕ) (hℓ : 0 < ℓ) (hq' : q' ≤ ℓ/10)
    (F : AliceTable3 H k t) (pa : AlicePacket3 H k t)
    (Q W : Submodule (ZMod 2) (PacketVec V k t))
    (pre : ℕ → PacketVec V k t)
    (hpreQ : Submodule.span (ZMod 2) (pre '' {j : ℕ | j < q'}) = Q)
    (hpreLI : LinearIndependent (ZMod 2) fun j : Fin q' => pre (j : ℕ))
    (hQW : Q ≤ W) :
    finsetProb (rowSampleFinset (shadowD ℓ) q' pre W)
        (fun r => TableAgreeOnMeet (alicePacketRow F pa)
          (pairFst ℓ r) (pairSnd (ℓ/10) ℓ r)) -
      (1/2 : ℝ) ^ (Module.finrank (ZMod 2) W - shadowD ℓ) ≤
        agreeWindow ℓ F pa Q W := by
  rw [agreeWindow_eq_exactPairProb]
  have hlaw := abs_exactPair_sub_rowProb_le ℓ (ℓ/10) q' (shadowD ℓ) hq'
    (by omega) (by unfold shadowD shadowH0; omega) pre Q W hpreQ hpreLI hQW
    (TableAgreeOnMeet (alicePacketRow F pa))
  have hlo := (abs_le.mp hlaw).1
  linarith

section PacketUpperCode
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under Condition 3.9 the extension error `ε_{p,d,w}` of Equation (4.1) (`epsExt`) at the mass
`2^{2ℓ₁}s` is below `1/10`, for at most two critical blocks, `d ≤ 2ℓ₁` and `w ≤ 2q₀+1`, when every
block has at least `k` elements.  These are the ranges of `d` and `w` used in Lemma 6.60. -/
theorem epsExt_packet_lt_tenth {C : ℝ} (P : Condition39 C)
    (Es : Fin P.t → Finset ι) (J : Finset (Fin P.t)) (hJ : J.card ≤ 2) {p d w : ℕ}
    (hd : d ≤ 2*P.ell₁) (hw : w ≤ 2*P.q₀+1)
    (hcard : ∀ j, P.k ≤ (Es j).card) :
    epsExt J Es (2^(2*P.ell₁)*P.s) p d w < 1/10 := by
  have hlargeR : 40*(P.q₀ : ℝ) ≤ (P.ell₁ : ℝ) := by
    have hh := C_mul_q₀_le_ell₁ P
    nlinarith [P.hC,show 0 ≤ (P.q₀ : ℝ) by positivity]
  have hlarge : 40*P.q₀ ≤ P.ell₁ := by exact_mod_cast hlargeR
  have hsmin : 2*P.q₀+1+2*P.ell₁+5 ≤ P.s := by
    rw [P.s_eq]
    have := P.q₀_pos
    omega
  let R := 2^(2*P.ell₁)*P.s
  have hfour : 4*R ≤ P.k := by
    have hh := two_pow_mul_s_le_k P
    rw [pow_add] at hh
    norm_num at hh
    simpa only [R,mul_assoc,mul_comm,mul_left_comm] using hh
  have hs : 7 ≤ P.s := by rw [P.s_eq]; have := P.q₀_pos; omega
  have hnum : (2*P.q₀+1)*(2*P.ell₁)+7 ≤ R := by
    have hq : 2*P.q₀+1 ≤ P.ell₁ := by have := P.q₀_pos; omega
    have hb := Nat.two_mul_sq_add_one_le_two_pow_two_mul P.ell₁
    have hh := Nat.mul_le_mul hb hs
    dsimp [R]
    nlinarith [Nat.mul_le_mul_right (2*P.ell₁) hq]
  apply epsExt_lt_tenth (smin := 2*P.q₀+1+2*P.ell₁+5) (nmin := P.k)
    (Amax := 2*P.ell₁) (wmax := 2*P.q₀+1)
  · exact hJ
  · exact fun j _ => hcard j
  · omega
  · exact hw
  · rw [satMult_of_le hd (dvd_mul_right _ _),satMult_of_eq rfl]
    exact hsmin.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  · have hA : ((2*P.ell₁ : ℕ) : ℝ) ≤ (2 : ℝ)^(2*P.ell₁) := by
      exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n := 2*P.ell₁)))
    have hden : (2 : ℝ)^(2*P.q₀+1+2*P.ell₁+5) =
        (2 : ℝ)^(2*P.q₀+1) * (2 : ℝ)^(2*P.ell₁) * 32 := by
      rw [pow_add,pow_add]
      norm_num
    rw [hden]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    calc ((2*P.ell₁ : ℕ) : ℝ) * (2 : ℝ)^(2*P.q₀+1)
        ≤ (2 : ℝ)^(2*P.ell₁) * (2 : ℝ)^(2*P.q₀+1) :=
          mul_le_mul_of_nonneg_right hA (by positivity)
      _ = _ := by ring
  · change R+(2*P.q₀+1)*(2*P.ell₁)+7 ≤ P.k
    omega

/-- An upper code inside a packet window, from Theorem 4.1 (`codeExt_inter_nonempty`).  Let `Q`
be a level-`q₀` member of the mixed-type Grassmannian `MGr` for the single critical block `c`
(`hQ`), and let `Q ≤ Z ≤ packetSpace Es` with `Z` of relative codimension at most `q₀`.  Then for
every `q₀ < d ≤ 2ℓ₁` there is a level-`d` code `K` (`CodeAt` at mass `2^{2ℓ₁}s`) with
`Q ≤ K ≤ Z`.  The size and error conditions of Theorem 4.1 follow from Condition 3.9 and the
block sizes `k ≤ |Es j|` (via `epsExt_packet_lt_tenth`). -/
theorem exists_packet_upper_code {C : ℝ} (P : Condition39 C)
    (Es : Fin P.t → Finset ι) (c : Fin P.t)
    (Q Z : Submodule (ZMod 2) (F2Vec (Fin P.t × ι × ι)))
    (hcard : ∀ j, P.k ≤ (Es j).card)
    (hQ : MGr (critOne c) Es P.q₀ (2^(2*P.ell₁-P.q₀)*P.s) Q)
    (hZ : Z ≤ packetSpace Es) (hQZ : Q ≤ Z)
    (hw : relCodim (packetSpace Es) Z ≤ P.q₀)
    {d : ℕ} (hqd : P.q₀ < d) (hd : d ≤ 2*P.ell₁) :
    ∃ K, CodeAt (critOne c) Es (2^(2*P.ell₁)*P.s) d K ∧ Q ≤ K ∧ K ≤ Z := by
  classical
  let R := 2^(2*P.ell₁)*P.s
  let w := relCodim (packetSpace Es) Z
  have hmass : 2^(2*P.ell₁) ∣ R := dvd_mul_right _ _
  have hdvd : 2^d ∣ R := (pow_dvd_pow 2 hd).trans hmass
  have hmult : P.s ≤ satMult R d := by
    rw [satMult_of_le hd hmass,satMult_of_eq rfl]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have hJ : critOne c ≠ Finset.univ := by
    intro heq
    have ht := congrArg Finset.card heq
    simp only [critOne,Finset.card_singleton,Finset.card_univ,Fintype.card_fin] at ht
    have htR : 1 < (P.t : ℝ) := by
      have hk : (0 : ℝ) < (P.k : ℝ) := by exact_mod_cast P.k_pos
      exact (Real.one_lt_exp_iff.mpr (mul_pos P.C_pos (pow_pos hk 4))).trans_le P.t_ge
    exact (ne_of_lt htR) (by exact_mod_cast ht)
  have hEs (j : Fin P.t) : (Es j).Nonempty := Finset.card_pos.mp (P.k_pos.trans_le (hcard j))
  have hws : w ≤ satMult R d := hw.trans ((q₀_le_ell₁ P).trans
    ((by rw [P.s_eq]; omega : P.ell₁ ≤ P.s).trans hmult))
  have hRk : R ≤ P.k := by
    calc R ≤ 2^(2*P.ell₁+2)*P.s :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
         _ ≤ P.k := two_pow_mul_s_le_k P
  have hn : ∀ j ∈ critOne c, satMass R d ≤ (Es j).card :=
    fun j _ => (satMass_le _ _).trans (hRk.trans (hcard j))
  have hQcode : CodeAt (critOne c) Es R P.q₀ Q := by
    change MGr (critOne c) Es P.q₀ (satMult R P.q₀) Q
    rw [satMult_of_le P.q₀_le hmass,satMult_of_eq rfl]
    exact hQ
  have hcodim : Module.finrank (ZMod 2) Z + w =
      Module.finrank (ZMod 2) (packetSpace Es) :=
    Nat.add_sub_of_le (Submodule.finrank_mono hZ)
  exact codeExt_inter_nonempty (Finset.singleton_nonempty c) hJ hEs hqd hdvd
    (P.s_pos.trans_le hmult) hws hn
    ((epsExt_packet_lt_tenth P Es (critOne c) (by simp [critOne]) hd (by omega) hcard).trans
      (by norm_num))
    hQcode hZ hQZ hcodim

/-- Near-independence of two shadow events, the pair bound in the second-moment argument of
Lemma 6.60.  For packets at distinct critical indices `ci ≠ cj` whose zoom-outs `Zi`, `Zj` have
codimension `s` in `W` and intersection of codimension `2s` (a sunflower in `W`), the probability
under the pinned row sampler that the sampled pair span lies in both shadow families is at most
twice the product of the two individual probabilities.  The sunflower condition is what makes the
volume factors of `Zi` and `Zj` multiply. -/
theorem prob_shadow_packet_pair_le {C : ℝ} (P : Condition39 C)
    {A Ei Ej : Fin P.t → Finset ι} {ci cj : Fin P.t}
    (hi : CriticalPacketSets ci A Ei) (hj : CriticalPacketSets cj A Ej) (hc : ci ≠ cj)
    (hcardi : ∀ l, P.k ≤ (Ei l).card) (hcardj : ∀ l, P.k ≤ (Ej l).card)
    {Q Q' Zi Zj W : Submodule (ZMod 2) (F2Vec (Fin P.t × ι × ι))}
    {D b q' w s : ℕ} (hb : b ≤ 1) (hQ'Q : Q' ≤ Q)
    (hQrank : Module.finrank (ZMod 2) Q = q'+b)
    (hQ'rank : Module.finrank (ZMod 2) Q' = q')
    (hQi : CodeAt (critOne ci) Ei (2^(2*P.ell₁)*P.s) P.q₀ Q)
    (hQj : CodeAt (critOne cj) Ej (2^(2*P.ell₁)*P.s) P.q₀ Q)
    (hZi : Zi ≤ packetSpace Ei) (hZj : Zj ≤ packetSpace Ej)
    (hQZi : Q ≤ Zi) (hQZj : Q ≤ Zj) (hw : w ≤ P.q₀)
    (hwi : relCodim (packetSpace Ei) Zi = w) (hwj : relCodim (packetSpace Ej) Zj = w)
    (hWA : W ≤ packetSpace A) (hZiW : Zi ≤ W) (hZjW : Zj ≤ W)
    (hsi : relCodim W Zi = s) (hsj : relCodim W Zj = s)
    (hsij : relCodim W (Zi ⊓ Zj) = 2*s)
    (hlevel : P.q₀ < D+b) (hupper : D+b ≤ 2*P.ell₁)
    (pre : ℕ → F2Vec (Fin P.t × ι × ι)) (hpre : ∀ j < q', pre j ∈ Q')
    (hpreLI : LinearIndependent (ZMod 2) fun j : Fin q' => pre j) :
    finsetProb (rowSampleFinset D q' pre W) (fun r =>
      pairSpan (shadowH0 P.ell₁) P.ell₁ r ∈ shadowFinset ci Ei P.ell₁ P.s D b Q Q' Zi ∧
      pairSpan (shadowH0 P.ell₁) P.ell₁ r ∈ shadowFinset cj Ej P.ell₁ P.s D b Q Q' Zj) ≤
      2 * finsetProb (rowSampleFinset D q' pre W) (fun r =>
        pairSpan (shadowH0 P.ell₁) P.ell₁ r ∈ shadowFinset ci Ei P.ell₁ P.s D b Q Q' Zi) *
        finsetProb (rowSampleFinset D q' pre W) (fun r =>
          pairSpan (shadowH0 P.ell₁) P.ell₁ r ∈ shadowFinset cj Ej P.ell₁ P.s D b Q Q' Zj) := by
  classical
  let R := 2^(2*P.ell₁)*P.s
  have hmult (n : ℕ) (hn : n ≤ 2*P.ell₁) : P.s ≤ satMult R n := by
    rw [satMult_of_le hn (dvd_mul_right _ _),satMult_of_eq rfl]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have hqdim := CodeAt.finrank_eq (Finset.singleton_nonempty ci)
    (P.s_pos.trans_le (hmult P.q₀ P.q₀_le)) P.q₀_pos hQi
  have hqp : q'+b = P.q₀ := by omega
  have hqD : q' ≤ D := by omega
  have hdb : 0 < D+b := by have := P.q₀_pos; omega
  have hsat : 0 < satMult R (D+b) := P.s_pos.trans_le (hmult _ hupper)
  have hdvd : 2^(D+b) ∣ R := (pow_dvd_pow 2 hupper).trans (dvd_mul_right _ _)
  have hRk : R ≤ P.k := (Nat.mul_le_mul_right P.s
    (Nat.pow_le_pow_right (by norm_num) (by omega : 2*P.ell₁ ≤ 2*P.ell₁+2))).trans
      (two_pow_mul_s_le_k P)
  have hlarge : 40*P.q₀ ≤ P.ell₁ := by
    have hh := C_mul_q₀_le_ell₁ P
    have hR : 40*(P.q₀ : ℝ) ≤ (P.ell₁ : ℝ) := by
      nlinarith [P.hC,show 0 ≤ (P.q₀ : ℝ) by positivity]
    exact_mod_cast hR
  have hroom : 2*P.q₀+1 ≤ P.s := by rw [P.s_eq]; have := P.q₀_pos; omega
  have ht2 : 2 < P.t := by
    have hk : (1 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast P.k_pos
    have h40 : (40 : ℝ) ≤ C*(P.k : ℝ)^4 := by
      simpa only [mul_one] using mul_le_mul P.hC (one_le_pow₀ hk) (by norm_num) P.C_pos.le
    have h41 : (41 : ℝ) ≤ (P.t : ℝ) := by
      have he := Real.add_one_le_exp (C*(P.k : ℝ)^4)
      linarith [P.t_ge]
    exact_mod_cast (show (2 : ℝ) < (P.t : ℝ) by linarith)
  have hwin (F : Fin P.t → Finset ι) (J : Finset (Fin P.t))
      (hJcard : J.card ≤ 2) (hJne : J.Nonempty) (hcard : ∀ l, P.k ≤ (F l).card)
      (hQ : CodeAt J F R P.q₀ Q)
      (Z : Submodule (ZMod 2) (F2Vec (Fin P.t × ι × ι)))
      (hZ : Z ≤ packetSpace F) (hQZ : Q ≤ Z)
      (hv : relCodim (packetSpace F) Z ≤ 2*P.q₀+1) :
      (9/10 : ℝ)*((1/2 : ℝ)^(relCodim (packetSpace F) Z*(D-q')) *
        ((codeExt J F R (D+b) Q).card : ℝ)) ≤
          (((codeExt J F R (D+b) Q).filter fun K => K ≤ Z).card : ℝ) ∧
      (((codeExt J F R (D+b) Q).filter fun K => K ≤ Z).card : ℝ) ≤
        (11/10 : ℝ)*((1/2 : ℝ)^(relCodim (packetSpace F) Z*(D-q')) *
          ((codeExt J F R (D+b) Q).card : ℝ)) := by
    have hJ : J ≠ Finset.univ := by
      intro h
      have hcardJ := hJcard
      rw [h,Finset.card_univ,Fintype.card_fin] at hcardJ
      omega
    have hn : ∀ l ∈ J, satMass R (D+b) ≤ (F l).card :=
      fun l _ => (satMass_le _ _).trans (hRk.trans (hcard l))
    have heps := epsExt_packet_lt_tenth P F J hJcard (p := P.q₀) hupper hv hcard
    have hbound := prob_code_le_bounds hJne hJ
      (fun l => Finset.card_pos.mp (P.k_pos.trans_le (hcard l))) hlevel hdvd hsat
      (hv.trans (hroom.trans (hmult _ hupper))) hn (heps.trans (by norm_num)) hQ hZ hQZ
      (Nat.add_sub_of_le (Submodule.finrank_mono hZ))
    have hN : (0 : ℝ) < ((codeExt J F R (D+b) Q).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (codeExt_nonempty hJne hlevel.le hdvd hn hQ)
    have hfamily : (codeFinset J F R (D+b)).filter (fun K => Q ≤ K) =
        codeExt J F R (D+b) Q := by ext K; simp only [Finset.mem_filter,mem_codeFinset,mem_codeExt]
    rw [condProb_eq_finsetProb,finsetProb_eq_card_div,hfamily,
      show D+b-P.q₀ = D-q' by omega] at hbound
    have hfac : 0 ≤ (1/2 : ℝ)^(relCodim (packetSpace F) Z*(D-q')) *
        ((codeExt J F R (D+b) Q).card : ℝ) := by positivity
    constructor
    · have he := mul_le_mul_of_nonneg_right (show (9/10 : ℝ) ≤ 1-epsExt J F R P.q₀ (D+b)
          (relCodim (packetSpace F) Z) by linarith) hfac
      exact he.trans (by simpa only [mul_assoc] using (le_div_iff₀ hN).mp hbound.1)
    · have he := mul_le_mul_of_nonneg_right (show 1+epsExt J F R P.q₀ (D+b)
          (relCodim (packetSpace F) Z) ≤ (11/10 : ℝ) by linarith) hfac
      have hh := (div_le_iff₀ hN).mp hbound.2
      rw [mul_assoc] at hh
      exact hh.trans he
  let E : Fin P.t → Finset ι := fun l => Ei l ∩ Ej l
  have hci : Ei ci = E ci := by dsimp [E]; rw [hj.2 ci hc,Finset.inter_eq_left.mpr (hi.1 ci)]
  have hcj : Ej cj = E cj := by dsimp [E]; rw [hi.2 cj hc.symm,Finset.inter_eq_right.mpr (hj.1 cj)]
  have hEi : packetSpace E ≤ packetSpace Ei := by
    apply coordSubspace_mono
    intro z hz
    have h := mem_packetIndex.mp hz
    exact mem_packetIndex.mpr ⟨(Finset.mem_inter.mp h.1).1,(Finset.mem_inter.mp h.2).1⟩
  have hEj : packetSpace E ≤ packetSpace Ej := by
    apply coordSubspace_mono
    intro z hz
    have h := mem_packetIndex.mp hz
    exact mem_packetIndex.mpr ⟨(Finset.mem_inter.mp h.1).2,(Finset.mem_inter.mp h.2).2⟩
  have hcap : packetSpace E = packetSpace Ei ⊓ packetSpace Ej := by
    apply le_antisymm (le_inf hEi hEj)
    intro x hx
    rw [packetSpace,mem_coordSubspace_iff]
    intro z hz
    by_cases hzi : z ∈ packetIndex Ei
    · have hzj : z ∉ packetIndex Ej := by
        intro hzj
        apply hz
        exact mem_packetIndex.mpr
          ⟨Finset.mem_inter.mpr ⟨(mem_packetIndex.mp hzi).1,(mem_packetIndex.mp hzj).1⟩,
            Finset.mem_inter.mpr ⟨(mem_packetIndex.mp hzi).2,(mem_packetIndex.mp hzj).2⟩⟩
      exact mem_coordSubspace_iff.mp hx.2 z hzj
    · exact mem_coordSubspace_iff.mp hx.1 z hzi
  have hQcap : Q ≤ packetSpace E := by rw [hcap]; exact le_inf (hQZi.trans hZi) (hQZj.trans hZj)
  have hZcap : Zi ⊓ Zj ≤ packetSpace E := by rw [hcap]; exact inf_le_inf hZi hZj
  have hQpair : CodeAt ({ci,cj} : Finset (Fin P.t)) E R P.q₀ Q :=
    CodeAt_pair (P.s_pos.trans_le (hmult _ P.q₀_le)) P.q₀_pos
      (codeAt_of_critical_eq P.q₀_pos (P.s_pos.trans_le (hmult _ P.q₀_le)) hci hQi hQcap)
      (codeAt_of_critical_eq P.q₀_pos (P.s_pos.trans_le (hmult _ P.q₀_le)) hcj hQj hQcap)
  have hcardE (l : Fin P.t) : P.k ≤ (E l).card := by
    by_cases hl : l = ci
    · subst l; rw [← hci]; exact hcardi ci
    · dsimp [E]; rw [hi.2 l hl,Finset.inter_eq_right.mpr (hj.1 l)]; exact hcardj l
  let u := relCodim (packetSpace E) (Zi ⊓ Zj)
  have hdimI : Module.finrank (ZMod 2) (Zi ⊓ Zj : Submodule (ZMod 2) (F2Vec (Fin P.t × ι × ι))) + u = Module.finrank (ZMod 2) (packetSpace E) :=
    Nat.add_sub_of_le (Submodule.finrank_mono hZcap)
  have hdimZi : Module.finrank (ZMod 2) Zi+w = Module.finrank (ZMod 2) (packetSpace Ei) := by
    rw [← hwi]; exact Nat.add_sub_of_le (Submodule.finrank_mono hZi)
  have hdimZj : Module.finrank (ZMod 2) Zj+w = Module.finrank (ZMod 2) (packetSpace Ej) := by
    rw [← hwj]; exact Nat.add_sub_of_le (Submodule.finrank_mono hZj)
  have hdimWi : Module.finrank (ZMod 2) Zi+s = Module.finrank (ZMod 2) W := by
    rw [← hsi]; exact Nat.add_sub_of_le (Submodule.finrank_mono hZiW)
  have hdimWj : Module.finrank (ZMod 2) Zj+s = Module.finrank (ZMod 2) W := by
    rw [← hsj]; exact Nat.add_sub_of_le (Submodule.finrank_mono hZjW)
  have hdimWij : Module.finrank (ZMod 2) (Zi ⊓ Zj : Submodule (ZMod 2) (F2Vec (Fin P.t × ι × ι)))+2*s = Module.finrank (ZMod 2) W := by
    rw [← hsij]; exact Nat.add_sub_of_le (Submodule.finrank_mono (inf_le_left.trans hZiW))
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (packetSpace Ei) (packetSpace Ej)
  rw [hi.packetSpace_sup hj hc,← hcap] at hmod
  have huA : u+Module.finrank (ZMod 2) (packetSpace A) = Module.finrank (ZMod 2) W+2*w := by omega
  have hu : u ≤ 2*P.q₀+1 := by have hW := Submodule.finrank_mono hWA; omega
  have hbi := (hwin Ei (critOne ci) (by simp [critOne]) (Finset.singleton_nonempty ci)
    hcardi hQi Zi hZi hQZi (by omega)).1
  have hbj := (hwin Ej (critOne cj) (by simp [critOne]) (Finset.singleton_nonempty cj)
    hcardj hQj Zj hZj hQZj (by omega)).1
  rw [hwi] at hbi
  rw [hwj] at hbj
  have hbij := (hwin E {ci,cj} (by simp [hc]) (Finset.insert_nonempty _ _)
    hcardE hQpair (Zi ⊓ Zj) hZcap (le_inf hQZi hQZj) hu).2
  have hpow := shadow_codim_pow_eq (a := D-q') huA
  have hprod := card_codeExt_packet_pair_mul hi hj hc hdb hsat (by omega) hQrank
    (hQZi.trans (hZi.trans hi.packetSpace_le))
  rw [show D+b-(q'+b) = D-q' by omega,rowFibreCard_add] at hprod
  have hprodR : ((codeExt {ci,cj} E R (D+b) Q).card : ℝ) *
      ((2 : ℝ)^Module.finrank (ZMod 2) (packetSpace A))^(D-q') =
      (2 : ℝ)^(b*(D-q')) * ((codeExt (critOne ci) Ei R (D+b) Q).card : ℝ) *
        ((codeExt (critOne cj) Ej R (D+b) Q).card : ℝ) * (rowFibreCard D q' : ℝ) := by
    have hh := congrArg (fun n : ℕ => (n : ℝ)) hprod
    push_cast at hh
    simpa only [E,mul_assoc,mul_comm,mul_left_comm] using hh
  have hpairClear : (((codeExt {ci,cj} E R (D+b) Q).filter fun K => K ≤ Zi ⊓ Zj).card : ℝ) *
      ((2 : ℝ)^Module.finrank (ZMod 2) W)^(D-q') ≤
      6/5*((1/2 : ℝ)^(w*(D-q')) * (1/2 : ℝ)^(w*(D-q')) *
        ((codeExt {ci,cj} E R (D+b) Q).card : ℝ) *
          ((2 : ℝ)^Module.finrank (ZMod 2) (packetSpace A))^(D-q')) := by
    have hh := mul_le_mul_of_nonneg_right hbij
      (show 0 ≤ ((2 : ℝ)^Module.finrank (ZMod 2) W)^(D-q') by positivity)
    have he : (11/10 : ℝ)*((1/2 : ℝ)^(u*(D-q')) * ((codeExt {ci,cj} E R (D+b) Q).card : ℝ)) *
        ((2 : ℝ)^Module.finrank (ZMod 2) W)^(D-q') =
        (11/10 : ℝ)*((1/2 : ℝ)^(w*(D-q')) * (1/2 : ℝ)^(w*(D-q')) *
          ((codeExt {ci,cj} E R (D+b) Q).card : ℝ) *
            ((2 : ℝ)^Module.finrank (ZMod 2) (packetSpace A))^(D-q')) := by
      calc _ = (11/10 : ℝ)*((codeExt {ci,cj} E R (D+b) Q).card : ℝ) *
          ((1/2 : ℝ)^(u*(D-q')) * ((2 : ℝ)^Module.finrank (ZMod 2) W)^(D-q')) := by ring
           _ = _ := by rw [hpow]; ring
    rw [he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by norm_num : (11/10 : ℝ) ≤ 6/5) (by positivity))
  have hclear := shadow_pair_arith (by positivity : (0 : ℝ) < (1/2 : ℝ)^(w*(D-q')))
    (by positivity : (0 : ℝ) < (2 : ℝ)^(b*(D-q')))
    (by positivity : (0 : ℝ) ≤ (rowFibreCard D q' : ℝ))
    (by positivity) (by positivity) hbi hbj hpairClear hprodR
  have hsingle (F : Fin P.t → Finset ι) (c : Fin P.t)
      (Z : Submodule (ZMod 2) (F2Vec (Fin P.t × ι × ι)))
      (hZ : Z ≤ packetSpace F) (hQZ : Q ≤ Z) (hZW : Z ≤ W) :
      finsetProb (rowSampleFinset D q' pre W) (fun r =>
        pairSpan (shadowH0 P.ell₁) P.ell₁ r ∈ shadowFinset c F P.ell₁ P.s D b Q Q' Z) =
        (2 : ℝ)^(b*(D-q')) * (((codeExt (critOne c) F R (D+b) Q).filter fun K => K ≤ Z).card : ℝ) *
          (rowFibreCard D q' : ℝ) / (((2^Module.finrank (ZMod 2) W)^(D-q') : ℕ) : ℝ) := by
    have hcount := card_shadowFinset_eq (c := c) hb hupper hdb hqD hsat hQ'Q hQrank hQ'rank hQZ hZ
    have hprob := finsetProb_pairSpan_mem_eq P.ell₁ D q' hqD pre
      (fun j hj => hZW (hQZ (hQ'Q (hpre j hj)))) hpreLI
      (shadowFinset c F P.ell₁ P.s D b Q Q' Z)
      (fun L hL => (mem_shadowFinset.mp hL).2.1.trans hZW)
      (fun L hL => (mem_shadowFinset.mp hL).2.2.1)
      (by intro L hL j hj; have hm := hpre j hj
          rw [← (mem_shadowFinset.mp hL).2.2.2.1] at hm; exact hm.1)
    rw [hcount] at hprob
    push_cast at hprob ⊢
    exact hprob
  rw [prob_shadow_pair_eq hupper hdb hqD hb hsat
    (by rw [hj.2 ci hc]; exact hi.1 ci) (by rw [hi.2 cj hc.symm]; exact hj.1 cj)
    hZi hZj hQ'Q hQrank hQ'rank (le_inf hQZi hQZj) (inf_le_left.trans hZiW) pre hpre hpreLI,
    hsingle Ei ci Zi hZi hQZi hZiW,hsingle Ej cj Zj hZj hQZj hZjW]
  push_cast
  let den : ℝ := ((2 : ℝ)^Module.finrank (ZMod 2) W)^(D-q')
  have hden : 0 < den := by positivity
  have hf : 0 ≤ (rowFibreCard D q' : ℝ) := by positivity
  change _ / den ≤ 2*(_ / den)*(_ / den)
  rw [show 2*(((2 : ℝ)^(b*(D-q')) *
      (((codeExt (critOne ci) Ei R (D+b) Q).filter fun K => K ≤ Zi).card : ℝ) *
        (rowFibreCard D q' : ℝ)) / den)*(((2 : ℝ)^(b*(D-q')) *
      (((codeExt (critOne cj) Ej R (D+b) Q).filter fun K => K ≤ Zj).card : ℝ) *
        (rowFibreCard D q' : ℝ)) / den) =
      (2*((2 : ℝ)^(b*(D-q'))*((codeExt (critOne ci) Ei R (D+b) Q).filter fun K => K ≤ Zi).card)*
        ((2 : ℝ)^(b*(D-q'))*((codeExt (critOne cj) Ej R (D+b) Q).filter fun K => K ≤ Zj).card)*
          (rowFibreCard D q' : ℝ))*(rowFibreCard D q' : ℝ)/(den*den) from by ring]
  apply (div_le_div_iff₀ hden (mul_pos hden hden)).mpr
  have hh := mul_le_mul_of_nonneg_right hclear (mul_nonneg hf hden.le)
  nlinarith only [hh]


/-- `(1/2)^n ≤ exp(-n/2)`, used to turn the frame and intersection errors into exponentials. -/
theorem half_pow_le_exp_neg_half (n : ℕ) :
    (1/2 : ℝ)^n ≤ Real.exp (-(n : ℝ)/2) := by
  rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  have hlog : Real.log (1/2 : ℝ) = -Real.log 2 := by
    rw [one_div,Real.log_inv]
  rw [hlog]
  apply Real.exp_le_exp.mpr
  have hlog2 : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [show 0 ≤ (n : ℝ) by positivity]

/-- Under Condition 3.9, for `q' ≤ q₀`, `(1/2)^(ℓ₁/10 - q') ≤ exp(-q₀⁶)²/4`: the
generic-intersection error of one packet is small against the squared shadow threshold.  This
holds for every `q₀ ≥ 1`. -/
theorem shadow_generic_error_condition39 {C : ℝ} (P : Condition39 C) {q' : ℕ}
    (hq' : q' ≤ P.q₀) :
    (1/2 : ℝ)^(shadowH0 P.ell₁-q') ≤ Real.exp (-((P.q₀ : ℝ)^6))^2/4 := by
  have hq1 : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast P.q₀_pos
  have hq7 : (1 : ℝ) ≤ (P.q₀ : ℝ)^7 := one_le_pow₀ hq1
  have hq : (P.q₀ : ℝ) ≤ (P.q₀ : ℝ)^7 := le_self_pow₀ hq1 (by norm_num)
  have hq6 : (P.q₀ : ℝ)^6 ≤ (P.q₀ : ℝ)^7 := pow_le_pow_right₀ hq1 (by norm_num)
  have hqr : (q' : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast hq'
  have hell := Params67.mul_q₀_pow_seven_le_ell₁ P
  have hh : (P.ell₁ : ℝ) ≤ 10*((P.ell₁/10 : ℕ) : ℝ)+9 := by
    exact_mod_cast (show P.ell₁ ≤ 10*(P.ell₁/10)+9 by omega)
  have hprefix : q' ≤ shadowH0 P.ell₁ := by
    unfold shadowH0
    exact_mod_cast (show (q' : ℝ) ≤ ((P.ell₁/10 : ℕ) : ℝ) by linarith)
  have hN : ((shadowH0 P.ell₁-q' : ℕ) : ℝ)+(q' : ℝ) = ((P.ell₁/10 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hprefix
  have hx : 2*(P.q₀ : ℝ)^6+2 ≤ ((shadowH0 P.ell₁-q' : ℕ) : ℝ)/2 := by linarith
  have hpow := half_pow_le_exp_neg_half (shadowH0 P.ell₁-q')
  have hexp : (4 : ℝ) ≤ Real.exp 2 := by
    have hh : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (4 : ℝ) ≤ Real.exp 1^2 := by nlinarith
         _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have heq : Real.exp (-((P.q₀ : ℝ)^6))^2 = Real.exp (-2*(P.q₀ : ℝ)^6) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [heq]
  apply hpow.trans
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc _ ≤ Real.exp (-((shadowH0 P.ell₁-q' : ℕ) : ℝ)/2)*Real.exp 2 :=
         mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
       _ = Real.exp (-((shadowH0 P.ell₁-q' : ℕ) : ℝ)/2+2) := (Real.exp_add _ _).symm
       _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- The two shadow moments of one packet in a window `W ⊇ Z`.  If the shadow agreement of the
table with `f` at level `ℓ₁` is at least `exp(-q₀⁶)` (`hgood`), then, conditioned on the sampled
pair span lying in the shadow family:
* both endpoints of the pair agree with `f` with probability at least `exp(-q₀⁶)²/4`;
* for every nonzero `u` on `Z` and each endpoint, `u` vanishes on that endpoint with probability
  at most `32·(1/2)^(ℓ₁-q')`. -/
theorem packet_shadow_label_and_collision {C : ℝ} (P : Condition39 C)
    (Es : Fin P.t → Finset ι) (c : Fin P.t)
    {Q Q' Z W : Submodule (ZMod 2) (F2Vec (Fin P.t × ι × ι))} {b q' : ℕ}
    (hb : b ≤ 1) (hQ'Q : Q' ≤ Q)
    (hQrank : Module.finrank (ZMod 2) Q = q'+b)
    (hQ'rank : Module.finrank (ZMod 2) Q' = q')
    (hQ : CodeAt (critOne c) Es (2^(2*P.ell₁)*P.s) P.q₀ Q)
    (hZ : Z ≤ packetSpace Es) (hQZ : Q ≤ Z) (hZW : Z ≤ W)
    (hw : relCodim (packetSpace Es) Z ≤ P.q₀) (hcard : ∀ l, P.k ≤ (Es l).card)
    (pre : ℕ → F2Vec (Fin P.t × ι × ι)) (hpre : ∀ j < q', pre j ∈ Q')
    (hpreLI : LinearIndependent (ZMod 2) fun j : Fin q' => pre j)
    (F : PacketTable P.t ι) (f : Z →ₗ[ZMod 2] ZMod 2)
    (hgood : Real.exp (-((P.q₀ : ℝ)^6)) ≤
      finsetProb (shadowFinset c Es P.ell₁ P.s P.ell₁ b Q Q' Z) (TableAgrees F f)) :
    Real.exp (-((P.q₀ : ℝ)^6))^2/4 ≤
      condProb (rowSampleFinset (shadowD P.ell₁) q' pre W)
        (fun r => pairSpan (shadowH0 P.ell₁) P.ell₁ r ∈
          shadowFinset c Es P.ell₁ P.s (shadowD P.ell₁) b Q Q' Z)
        (fun r => TableAgrees F f (pairFst P.ell₁ r) ∧
          TableAgrees F f (pairSnd (shadowH0 P.ell₁) P.ell₁ r)) ∧
    ∀ u : Z →ₗ[ZMod 2] ZMod 2, u ≠ 0 → ∀ jj : Fin 2,
      condProb (rowSampleFinset (shadowD P.ell₁) q' pre W)
        (fun r => pairSpan (shadowH0 P.ell₁) P.ell₁ r ∈
          shadowFinset c Es P.ell₁ P.s (shadowD P.ell₁) b Q Q' Z)
        (fun r => VanishesOn u (pairEndpoint (shadowH0 P.ell₁) P.ell₁ r jj)) ≤
        32*(1/2 : ℝ)^(P.ell₁-q') := by
  classical
  let R := 2^(2*P.ell₁)*P.s
  let w := relCodim (packetSpace Es) Z
  have hmult (n : ℕ) (hn : n ≤ 2*P.ell₁) : P.s ≤ satMult R n := by
    rw [satMult_of_le hn (dvd_mul_right _ _),satMult_of_eq rfl]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have hdim := CodeAt.finrank_eq (Finset.singleton_nonempty c)
    (P.s_pos.trans_le (hmult P.q₀ P.q₀_le)) P.q₀_pos hQ
  have hqp : q'+b = P.q₀ := by omega
  have hq' : q' ≤ P.q₀ := by omega
  have hlarge : 40*P.q₀ ≤ P.ell₁ := by
    have hh := C_mul_q₀_le_ell₁ P
    have hr : 40*(P.q₀ : ℝ) ≤ (P.ell₁ : ℝ) := by
      nlinarith [P.hC,show 0 ≤ (P.q₀ : ℝ) by positivity]
    exact_mod_cast hr
  have hup : shadowD P.ell₁+b ≤ 2*P.ell₁ := by
    unfold shadowD shadowH0; have := P.q₀_pos; omega
  have hprefix : q' < shadowD P.ell₁ := by
    unfold shadowD shadowH0; have := P.q₀_pos; omega
  have hroom : 2*w+1 ≤ P.s := by rw [P.s_eq]; have := P.q₀_pos; omega
  have hRk : R ≤ P.k := (Nat.mul_le_mul_right P.s
    (Nat.pow_le_pow_right (by norm_num) (by omega : 2*P.ell₁ ≤ 2*P.ell₁+2))).trans
      (two_pow_mul_s_le_k P)
  have hpool : critPool (fun _ : ℕ => c) 1 ≠ Finset.univ := by
    intro heq
    have ht := congrArg Finset.card heq
    simp [critPool] at ht
    have htR : 1 < (P.t : ℝ) := by
      have hk : (0 : ℝ) < (P.k : ℝ) := by exact_mod_cast P.k_pos
      exact (Real.one_lt_exp_iff.mpr (mul_pos P.C_pos (pow_pos hk 4))).trans_le P.t_ge
    exact (ne_of_lt htR) (by exact_mod_cast ht)
  have hspan : Submodule.span (ZMod 2) (pre '' {j : ℕ | j < q'}) = Q' := by
    have himg : pre '' {j : ℕ | j < q'} = Set.range (fun j : Fin q' => pre j) := by
      ext x
      exact ⟨fun ⟨j,hj,hx⟩ => ⟨⟨j,hj⟩,hx⟩,fun ⟨j,hx⟩ => ⟨j,j.2,hx⟩⟩
    rw [himg]
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨j,rfl⟩; exact hpre j j.2
    · rw [finrank_span_eq_card hpreLI,Fintype.card_fin,hQ'rank]
  have hpar : ShadowSamplerParams (fun _ => c) Es P.ell₁ P.s b q' (shadowD P.ell₁) w 1
      Q Q' Z (fun _ => Z) pre :=
    { dim_eq := rfl
      b_le_one := hb
      upper_le := hup
      prefix_lt := hprefix
      finrank_Q' := hQ'rank
      finrank_Q := hQrank
      Q'_le_Q := hQ'Q
      pre_span := hspan
      pre_mem_W := fun j hj => hQZ (hQ'Q (hpre j hj))
      pre_indep := hpreLI
      Es_nonempty := fun l => Finset.card_pos.mp (P.k_pos.trans_le (hcard l))
      Es_card_eq := fun _ _ _ _ => rfl
      pool_ne_univ := hpool
      cs_inj := by intro i hi j hj hij; simp only [Finset.mem_range] at hi hj; omega
      codeAt_crit := fun _ _ => hqp.symm ▸ hQ
      mass_dvd := (pow_dvd_pow 2 hup).trans (dvd_mul_right _ _)
      codim_le_mult := hroom.trans (hmult _ hup)
      mass_le_card := fun l => (satMass_le _ _).trans (hRk.trans (hcard l))
      eps_small := by
        intro i hi e v he heD hv
        exact (epsExt_packet_lt_tenth P Es (critOne c) (by simp [critOne])
          (heD.trans hup) (by omega) hcard).le
      Ws_le_W := fun _ _ => le_rfl
      Ws_le_packet := fun _ _ => hZ
      Q_le_Ws := fun _ _ => hQZ
      Ws_codim := fun _ _ => Nat.add_sub_of_le (Submodule.finrank_mono hZ)
      Ws_inter_codim := by intro i hi j hj hij; simp only [Finset.mem_range] at hi hj; omega
      W_le_packet := hZ }
  have hS2 := shadowSampler_S2 (fun _ => c) Es P.ell₁ P.s b q' (shadowD P.ell₁) w 1 pre
    Q Q' Z (fun _ => Z) F (fun _ => f) (Real.exp (-((P.q₀ : ℝ)^6))) hpar (Real.exp_pos _)
    (shadow_generic_error_condition39 P hq') (fun _ _ => hgood) 0 (by simp)
  have hS3 := shadowSampler_S3 (fun _ => c) Es P.ell₁ P.s b q' (shadowD P.ell₁) w 1 pre
    Q Q' Z (fun _ => Z) hpar 0 (by simp)
  rw [shadowUpperEvent_eq] at hS2
  simp only [shadowUpperEvent_eq] at hS3
  have htransport (Ev : (Fin (shadowD P.ell₁) → F2Vec (Fin P.t × ι × ι)) → Prop) :
      condProb (rowSampleFinset (shadowD P.ell₁) q' pre W)
          (fun r => pairSpan (shadowH0 P.ell₁) P.ell₁ r ∈
            shadowFinset c Es P.ell₁ P.s (shadowD P.ell₁) b Q Q' Z) Ev =
      condProb (rowSampleFinset (shadowD P.ell₁) q' pre Z)
          (fun r => pairSpan (shadowH0 P.ell₁) P.ell₁ r ∈
            shadowFinset c Es P.ell₁ P.s (shadowD P.ell₁) b Q Q' Z) Ev := by
    have hpreH : ∀ L ∈ shadowFinset c Es P.ell₁ P.s (shadowD P.ell₁) b Q Q' Z,
        ∀ j < q', pre j ∈ L := by
      intro L hL j hj
      have hm := hpre j hj
      rw [← (mem_shadowFinset.mp hL).2.2.2.1] at hm
      exact hm.1
    have hmixW := condProb_pairSpan_mem_eq_finsetExpect P.ell₁ (shadowD P.ell₁) q' hprefix.le
      pre hpreLI (shadowFinset c Es P.ell₁ P.s (shadowD P.ell₁) b Q Q' Z)
      (fun L hL => (mem_shadowFinset.mp hL).2.1.trans hZW)
      (fun L hL => (mem_shadowFinset.mp hL).2.2.1) hpreH Ev
    have hmixZ := condProb_pairSpan_mem_eq_finsetExpect P.ell₁ (shadowD P.ell₁) q' hprefix.le
      pre hpreLI (shadowFinset c Es P.ell₁ P.s (shadowD P.ell₁) b Q Q' Z)
      (fun L hL => (mem_shadowFinset.mp hL).2.1)
      (fun L hL => (mem_shadowFinset.mp hL).2.2.1) hpreH Ev
    exact hmixW.trans hmixZ.symm
  constructor
  · rw [htransport]; exact hS2
  · intro u hu jj
    rw [htransport]
    exact hS3 u hu jj


/-- A second-moment bound with varying petal probabilities.  Let events `A i` (`i ∈ T`) have
total probability at least `1` and pairwise `P(A i ∧ A j) ≤ 2 P(A i) P(A j)`, and let `E i ⊆ A i`
with `P(E i | A i) ≥ κ ≥ 0`.  Then `P(∃ i ∈ T, E i) ≥ κ²/3`.  The proof applies
`prob_pos_ge_of_moments` to the number of `i` with `E i`. -/
theorem prob_exists_of_variable_pair_bound {α β : Type*} (S : Finset α) (T : Finset β)
    (A E : β → α → Prop) (κ : ℝ) (hκ : 0 ≤ κ)
    (hmass : 1 ≤ ∑ i ∈ T, finsetProb S (A i))
    (hsub : ∀ i ∈ T, ∀ x ∈ S, E i x → A i x)
    (hpair : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      finsetProb S (fun x => A i x ∧ A j x) ≤ 2*finsetProb S (A i)*finsetProb S (A j))
    (hE : ∀ i ∈ T, κ ≤ condProb S (A i) (E i)) :
    κ^2/3 ≤ finsetProb S (fun x => ∃ i ∈ T, E i x) := by
  classical
  let a (i : β) := finsetProb S (A i)
  let mass := ∑ i ∈ T, a i
  let Z := indicatorCount T E
  have hm1 : 1 ≤ mass := hmass
  have hm0 : 0 < mass := by linarith
  have ha (i : β) : 0 ≤ a i := finsetProb_nonneg _ _
  have hprob (i : β) (hi : i ∈ T) : κ*a i ≤ finsetProb S (E i) := by
    have heq : finsetProb S (E i) = finsetProb S (fun x => A i x ∧ E i x) :=
      finsetProb_congr S fun x hx => ⟨fun h => ⟨hsub i hi x hx h,h⟩,fun h => h.2⟩
    rw [heq,finsetProb_and]
    simpa only [a,mul_comm] using mul_le_mul_of_nonneg_left (hE i hi) (ha i)
  have hfirst : κ*mass ≤ finsetExpect S Z := by
    rw [show Z = indicatorCount T E from rfl,finsetExpect_indicatorCount]
    have hh := Finset.sum_le_sum hprob
    rwa [← Finset.mul_sum] at hh
  have hinner (i : β) (hi : i ∈ T) :
      ∑ j ∈ T, finsetProb S (fun x => E i x ∧ E j x) ≤ a i+2*a i*mass := by
    have hdiag : finsetProb S (fun x => E i x ∧ E i x) ≤ a i :=
      finsetProb_mono S fun x hx h => hsub i hi x hx h.1
    have hoff : ∑ j ∈ T.erase i, finsetProb S (fun x => E i x ∧ E j x) ≤
        2*a i*∑ j ∈ T.erase i, a j := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      exact (finsetProb_mono S fun x hx h =>
        ⟨hsub i hi x hx h.1,hsub j (Finset.mem_of_mem_erase hj) x hx h.2⟩).trans
        (hpair i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm)
    have hrest : ∑ j ∈ T.erase i, a j ≤ mass :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i T) (fun j _ _ => ha j)
    have hle := mul_le_mul_of_nonneg_left hrest (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (ha i))
    rw [← Finset.sum_erase_add _ _ hi]
    linarith
  have hsecond : finsetExpect S (fun x => (Z x)^2) ≤ 3*mass^2 := by
    rw [show Z = indicatorCount T E from rfl,finsetExpect_indicatorCount_sq]
    have hh := Finset.sum_le_sum hinner
    have heq : (∑ i ∈ T, (a i+2*a i*mass)) = mass+2*mass^2 := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
      dsimp only [mass]
      ring
    rw [heq] at hh
    nlinarith
  have hpz := prob_pos_ge_of_moments S Z (κ*mass) (3*mass^2)
    (fun x _ => indicatorCount_nonneg _ _ x) (mul_nonneg hκ hm0.le) (by positivity)
    hfirst hsecond
  have heq : (κ*mass)^2/(3*mass^2) = κ^2/3 := by field_simp
  have hev : finsetProb S (fun x => 0 < Z x) = finsetProb S (fun x => ∃ i ∈ T, E i x) :=
    finsetProb_congr S fun x _ => indicatorCount_pos_iff T E x
  rwa [heq,hev] at hpz


/-- Under Condition 3.9, for `n ≥ 2ℓ₁`,
`exp(-9q₀⁷) ≤ (exp(-q₀⁶)²/4)²/3 - (1/2)^(n - shadowD ℓ₁)`: the second-moment bound at
`κ = exp(-q₀⁶)²/4`, minus the frame error, is at least `exp(-9q₀⁷)`, for every `q₀ ≥ 1`. -/
theorem shadow_variable_moment_budget {C : ℝ} (P : Condition39 C) {n : ℕ}
    (hn : 2*P.ell₁ ≤ n) :
    Real.exp (-9*(P.q₀ : ℝ)^7) ≤
      (Real.exp (-((P.q₀ : ℝ)^6))^2/4)^2/3 - (1/2 : ℝ)^(n-shadowD P.ell₁) := by
  have hq1 : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast P.q₀_pos
  have hq7 : (1 : ℝ) ≤ (P.q₀ : ℝ)^7 := one_le_pow₀ hq1
  have hq6 : (P.q₀ : ℝ)^6 ≤ (P.q₀ : ℝ)^7 := pow_le_pow_right₀ hq1 (by norm_num)
  have hell := Params67.mul_q₀_pow_seven_le_ell₁ P
  have hdiv : (P.ell₁ : ℝ) ≤ 10*((P.ell₁/10 : ℕ) : ℝ)+9 := by
    exact_mod_cast (show P.ell₁ ≤ 10*(P.ell₁/10)+9 by omega)
  have hframeN : P.ell₁/10 ≤ n-shadowD P.ell₁ := by unfold shadowD shadowH0; omega
  have hframeR : ((P.ell₁/10 : ℕ) : ℝ) ≤ ((n-shadowD P.ell₁ : ℕ) : ℝ) := by
    exact_mod_cast hframeN
  have hexp : (96 : ℝ) ≤ Real.exp 5 := by
    have he : (5/2 : ℝ) ≤ Real.exp 1 := by
      have hh := Real.quadratic_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num)
      norm_num at hh ⊢
      exact hh
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5/2) he 5
    rw [← Real.exp_nat_mul] at hh
    norm_num at hh
    linarith
  have hsmall {x y : ℝ} (hxy : y+5 ≤ x) : Real.exp (-x) ≤ Real.exp (-y)/96 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 96)]
    calc _ ≤ Real.exp (-x)*Real.exp 5 := mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
         _ = Real.exp (-x+5) := (Real.exp_add _ _).symm
         _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hframe : (1/2 : ℝ)^(n-shadowD P.ell₁) ≤ Real.exp (-4*(P.q₀ : ℝ)^6)/96 := by
    apply (half_pow_le_exp_neg_half _).trans
    have hx : 4*(P.q₀ : ℝ)^6+5 ≤ ((n-shadowD P.ell₁ : ℕ) : ℝ)/2 := by linarith
    simpa only [neg_div,neg_mul] using hsmall hx
  have htarget : Real.exp (-9*(P.q₀ : ℝ)^7) ≤ Real.exp (-4*(P.q₀ : ℝ)^6)/96 := by
    have hx : 4*(P.q₀ : ℝ)^6+5 ≤ 9*(P.q₀ : ℝ)^7 := by linarith
    simpa only [neg_mul] using hsmall hx
  have heq : (Real.exp (-((P.q₀ : ℝ)^6))^2/4)^2/3 =
      Real.exp (-4*(P.q₀ : ℝ)^6)/48 := by
    calc _ = Real.exp (-((P.q₀ : ℝ)^6))^4/48 := by ring
         _ = _ := by congr 1; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [heq]
  linarith


/-- Under Condition 3.9, for `q* ≤ q₀`, `2·(1/2)^(ℓ₁-q*) ≤ exp(-100q₀⁷)²`: the probability that
two distinct pinned functionals collide is small against the square of the list threshold. -/
theorem shadow_list_collision_budget {C : ℝ} (P : Condition39 C) {qstar : ℕ} (hqstar : qstar ≤ P.q₀) :
    2 * (1/2 : ℝ)^(P.ell₁-qstar) ≤ (Real.exp (-100*(P.q₀ : ℝ)^7))^2 := by
  have hq1 : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast P.q₀_pos
  have hq7 : (1 : ℝ) ≤ (P.q₀ : ℝ)^7 := one_le_pow₀ hq1
  have hq : (P.q₀ : ℝ) ≤ (P.q₀ : ℝ)^7 := le_self_pow₀ hq1 (by norm_num)
  have hstar : (qstar : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast hqstar
  have hell := Params67.mul_q₀_pow_seven_le_ell₁ P
  have hsub : (P.ell₁ : ℝ)-(qstar : ℝ) ≤ ((P.ell₁-qstar : ℕ) : ℝ) := by
    have hh : (P.ell₁ : ℝ) ≤ ((P.ell₁-qstar : ℕ) : ℝ)+(qstar : ℝ) := by
      exact_mod_cast (show P.ell₁ ≤ (P.ell₁-qstar)+qstar by omega)
    linarith
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    have hh := Real.add_one_le_exp (1 : ℝ)
    norm_num at hh ⊢
    exact hh
  calc 2 * (1/2 : ℝ)^(P.ell₁-qstar)
      ≤ Real.exp 1 * Real.exp (-((P.ell₁-qstar : ℕ) : ℝ)/2) :=
        mul_le_mul htwo (half_pow_le_exp_neg_half _) (by positivity) (Real.exp_pos _).le
    _ = Real.exp (1-((P.ell₁-qstar : ℕ) : ℝ)/2) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-200*(P.q₀ : ℝ)^7) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (-100*(P.q₀ : ℝ)^7))^2 := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Two inequalities under Condition 3.9, for `q* ≤ q₀` and `n ≥ 2ℓ₁`:
`(1/2)^(ℓ₁/80) ≤ exp(-10q₀⁷)`, and the residual bound `exp(-10q₀⁷)`, the collision term
`(8/exp(-100q₀⁷))·32·(1/2)^(ℓ₁-q*)` and the frame error `(1/2)^(n - shadowD ℓ₁)` together stay
strictly below the second-moment bound `(exp(-q₀⁶)²/4)²/3`. -/
theorem shadow_pruning_numeric_budget {C : ℝ} (P : Condition39 C) {qstar n : ℕ}
    (hqstar : qstar ≤ P.q₀) (hn : 2*P.ell₁ ≤ n) :
    (1/2 : ℝ)^(shadowH0 P.ell₁/8) ≤ Real.exp (-10*(P.q₀ : ℝ)^7) ∧
    Real.exp (-10*(P.q₀ : ℝ)^7) +
        (8/Real.exp (-100*(P.q₀ : ℝ)^7)) * (32*(1/2 : ℝ)^(P.ell₁-qstar)) +
        (1/2 : ℝ)^(n-shadowD P.ell₁) < (Real.exp (-((P.q₀ : ℝ)^6))^2/4)^2/3 := by
  have hq1 : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast P.q₀_pos
  have hq7 : (1 : ℝ) ≤ (P.q₀ : ℝ)^7 := one_le_pow₀ hq1
  have hq : (P.q₀ : ℝ) ≤ (P.q₀ : ℝ)^7 := le_self_pow₀ hq1 (by norm_num)
  have hell := Params67.mul_q₀_pow_seven_le_ell₁ P
  have hellN : 1600*P.q₀^7 ≤ P.ell₁ := by exact_mod_cast hell
  have hH : 20*P.q₀^7 ≤ shadowH0 P.ell₁/8 := by unfold shadowH0; omega
  have hHR : 20*(P.q₀ : ℝ)^7 ≤ ((shadowH0 P.ell₁/8 : ℕ) : ℝ) := by exact_mod_cast hH
  refine ⟨(half_pow_le_exp_neg_half _).trans (Real.exp_le_exp.mpr (by linarith)), ?_⟩
  have hstar : (qstar : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast hqstar
  have hsub : (P.ell₁ : ℝ)-(qstar : ℝ) ≤ ((P.ell₁-qstar : ℕ) : ℝ) := by
    have hh : (P.ell₁ : ℝ) ≤ ((P.ell₁-qstar : ℕ) : ℝ)+(qstar : ℝ) := by
      exact_mod_cast (show P.ell₁ ≤ (P.ell₁-qstar)+qstar by omega)
    linarith
  have htwo : (2 : ℝ) < Real.exp 1 := by
    have hh := Real.quadratic_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num)
    norm_num at hh
    linarith
  have h256 : (256 : ℝ) ≤ Real.exp 8 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo.le 8
    rw [← Real.exp_nat_mul] at hh
    norm_num at hh
    exact hh
  have hinv : (Real.exp (-100*(P.q₀ : ℝ)^7))⁻¹ = Real.exp (100*(P.q₀ : ℝ)^7) := by
    rw [← Real.exp_neg]
    congr 1
    ring
  have hcoll : (8/Real.exp (-100*(P.q₀ : ℝ)^7)) * (32*(1/2 : ℝ)^(P.ell₁-qstar)) ≤
      Real.exp (-10*(P.q₀ : ℝ)^7) := by
    calc _ = 256 * Real.exp (100*(P.q₀ : ℝ)^7) * (1/2 : ℝ)^(P.ell₁-qstar) := by
           rw [div_eq_mul_inv, hinv]; ring
         _ ≤ Real.exp 8 * Real.exp (100*(P.q₀ : ℝ)^7) *
              Real.exp (-((P.ell₁-qstar : ℕ) : ℝ)/2) :=
           mul_le_mul (mul_le_mul_of_nonneg_right h256 (Real.exp_pos _).le)
             (half_pow_le_exp_neg_half _) (by positivity) (by positivity)
         _ = Real.exp (8+100*(P.q₀ : ℝ)^7-((P.ell₁-qstar : ℕ) : ℝ)/2) := by
           rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
         _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hsmall : 2*Real.exp (-10*(P.q₀ : ℝ)^7) < Real.exp (-9*(P.q₀ : ℝ)^7) := by
    calc _ < Real.exp 1 * Real.exp (-10*(P.q₀ : ℝ)^7) :=
           mul_lt_mul_of_pos_right htwo (Real.exp_pos _)
         _ = Real.exp (1-10*(P.q₀ : ℝ)^7) := by rw [← Real.exp_add]; congr 1; ring
         _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hframe := shadow_variable_moment_budget P hn
  linarith

end PacketUpperCode

/-- If `f|_W = g`, the probability over the window `Q ⊆ L ⊆ W` that Alice's table agrees with
`f` equals the probability over `midFinset ell Q W` that her row agrees with `g`. -/
theorem zoomProb_aliceAgrees_eq_mid {H : Hypergraph3 V} {k t ell : ℕ}
    (F : AliceTable3 H k t) (pa : AlicePacket3 H k t)
    (Q W : Submodule F2 (PacketVec V k t))
    (f : PacketVec V k t →ₗ[F2] F2) (g : W →ₗ[F2] F2) (hf : f.comp W.subtype = g) :
    zoomProb ell Q W (AliceAgrees F pa f) =
      finsetProb (midFinset ell Q W) (TableAgrees (alicePacketRow F pa) g) := by
  classical
  change zoomProb ell Q W (fun L => AliceSubAgrees F pa f (L : Submodule F2 (PacketVec V k t))) = _
  rw [zoomProb_eq_finsetProb_zoomAmbient]
  have hwin : zoomAmbient ell Q W = midFinset ell Q W := by
    ext L
    rw [mem_zoomAmbient,mem_midFinset]
  change finsetProb (zoomAmbient ell Q W) (AliceSubAgrees F pa f) = _
  rw [hwin]
  apply finsetProb_congr
  intro L hL
  have hLW := (mem_midFinset.mp hL).2.1
  constructor
  · rintro ⟨a,hentry,hval⟩
    refine ⟨hLW,?_⟩
    have he : a = restrictFunctional hLW g := by
      ext x
      exact (hval x).trans (congrArg (fun f => f ⟨(x : PacketVec V k t),hLW x.2⟩) hf)
    exact hentry.trans (congrArg some he)
  · rintro ⟨h,hentry⟩
    refine ⟨restrictFunctional h g,hentry,?_⟩
    intro x
    exact (congrArg (fun f => f ⟨(x : PacketVec V k t),h x.2⟩) hf).symm

/-- Pulling Alice's row back to her packet space `A = alicePacketSpace pa` preserves agreement
probabilities: for `Q, W ≤ A`, the probability that `aliceIntrinsicRow` agrees with the pair
`(W ∩ A, f|_W)` on the pulled-back window equals `zoomProb ell Q W (AliceAgrees F pa f)`. -/
theorem aliceIntrinsicRow_agrees_prob {H : Hypergraph3 V} {k t ell : ℕ}
    (F : AliceTable3 H k t) (pa : AlicePacket3 H k t)
    (Q W : Submodule F2 (PacketVec V k t))
    (hQA : Q ≤ alicePacketSpace pa) (hWA : W ≤ alicePacketSpace pa)
    (f : PacketVec V k t →ₗ[F2] F2) :
    let A := alicePacketSpace pa
    let QA := Submodule.comap A.subtype Q
    let WA := Submodule.comap A.subtype W
    let p : Pair A := ⟨WA,globalRes (f.comp A.subtype) WA⟩
    zoomProb ell QA WA (AgreesWithPair (aliceIntrinsicRow ell F pa) p) =
      zoomProb ell Q W (AliceAgrees F pa f) := by
  classical
  dsimp only
  let A := alicePacketSpace pa
  let QA := Submodule.comap A.subtype Q
  let WA := Submodule.comap A.subtype W
  let p : Pair A := ⟨WA,globalRes (f.comp A.subtype) WA⟩
  let push (L : GrZoom A ell QA WA) := liftSub A (L.1 : Submodule F2 A)
  have himage := midFinset_comap_image ell A Q W hQA hWA
  have hmap (L : GrZoom A ell QA WA) : push L ∈ midFinset ell Q W := by
    rw [← himage]
    exact Finset.mem_image.mpr ⟨(L.1 : Submodule F2 A),
      mem_midFinset.mpr ⟨(mem_grZoom L).1,(mem_grZoom L).2,L.1.2⟩,rfl⟩
  have hinj : Function.Injective push := by
    intro L M he
    have hh := congrArg (Submodule.comap A.subtype) he
    simp only [push,liftSub,Submodule.comap_map_eq_of_injective A.injective_subtype] at hh
    exact Subtype.ext (Subtype.ext hh)
  have hsurj : ∀ N ∈ midFinset ell Q W,
      ∃ L ∈ (Finset.univ : Finset (GrZoom A ell QA WA)), push L = N := by
    intro N hN
    rw [← himage] at hN
    obtain ⟨M,hM,hMN⟩ := Finset.mem_image.mp hN
    obtain ⟨hQM,hMW,hMd⟩ := mem_midFinset.mp hM
    exact ⟨⟨⟨M,hMd⟩,mem_zoom.mpr ⟨hQM,hMW⟩⟩,Finset.mem_univ _,hMN⟩
  rw [zoomProb,Hardness.FourToOne.unifProb_eq_finsetProb,
    zoomProb_aliceAgrees_eq_mid F pa Q W f (f.domRestrict W) rfl]
  change finsetProb (Finset.univ : Finset (GrZoom A ell QA WA))
    (fun L => AgreesWithPair (aliceIntrinsicRow ell F pa) p L.1) = _
  rw [finsetProb_eq_of_bij (midFinset ell Q W) Finset.univ push
    (fun L _ => hmap L) (fun L _ M _ he => hinj he) hsurj]
  apply finsetProb_congr
  intro L hL
  have hLW := (mem_midFinset.mp (hmap L)).2.1
  constructor
  · rintro ⟨hN,hentry⟩
    cases hF : alicePacketRow F pa (liftSub (alicePacketSpace pa) (L.1 : Submodule F2 A)) with
    | none => simp [aliceIntrinsicRow,hF] at hentry
    | some a =>
      have hh : a.comp (Submodule.equivSubtypeMap A (L.1 : Submodule F2 A)).toLinearMap =
          resLE hN p.g := by
        simpa only [aliceIntrinsicRow,hF,Option.map_some,Option.some.injEq] using hentry
      refine ⟨hLW,hF.trans (congrArg some ?_)⟩
      ext x
      obtain ⟨y,rfl⟩ := (Submodule.equivSubtypeMap A (L.1 : Submodule F2 A)).surjective x
      exact congrArg (fun g => g y) hh
  · rintro ⟨h,hentry⟩
    refine ⟨(mem_grZoom L).2,?_⟩
    unfold aliceIntrinsicRow
    rw [show alicePacketRow F pa (liftSub (alicePacketSpace pa) (L.1 : Submodule F2 A)) =
      some (restrictFunctional h (f.domRestrict W)) from hentry,Option.map_some]
    congr 1


theorem shadow_petal_mass_scale {C : ℝ} (P : Condition39 C) {w : ℕ}
    (hw : w ≤ P.q₀) (qstar : ℕ) :
    Real.exp (-((P.k : ℝ)^3)) ≤
      (1/2 : ℝ)^((9*P.k^2+w)*(shadowD P.ell₁-qstar)) := by
  have h40 : 40*P.ell₁^2 ≤ P.k := by
    exact_mod_cast Params67.forty_ell₁_sq_le_k P
  have h40ell : 40*P.ell₁ ≤ P.k :=
    (Nat.mul_le_mul_left 40 (Nat.le_self_pow (by decide : 2 ≠ 0) P.ell₁)).trans h40
  have hellk : P.ell₁ ≤ P.k := by omega
  have hwk : w ≤ P.k := hw.trans ((q₀_le_ell₁ P).trans hellk)
  have hfactor : 9*P.k^2+w ≤ 10*P.k^2 := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) P.k
    omega
  have hgap : shadowD P.ell₁-qstar ≤ 2*P.ell₁ :=
    (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have hEnat : (9*P.k^2+w)*(shadowD P.ell₁-qstar) ≤ P.k^3 := by
    calc _ ≤ (10*P.k^2)*(2*P.ell₁) := Nat.mul_le_mul hfactor hgap
         _ = (20*P.ell₁)*P.k^2 := by ring
         _ ≤ P.k*P.k^2 := Nat.mul_le_mul_right _ (by omega)
         _ = P.k^3 := by ring
  have hER : (((9*P.k^2+w)*(shadowD P.ell₁-qstar) : ℕ) : ℝ) ≤ (P.k : ℝ)^3 := by
    exact_mod_cast hEnat
  have hbase : Real.exp (-1) ≤ (1/2 : ℝ) := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1])
  calc Real.exp (-((P.k : ℝ)^3)) ≤
        Real.exp (-(((9*P.k^2+w)*(shadowD P.ell₁-qstar) : ℕ) : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
       _ = Real.exp (-1)^((9*P.k^2+w)*(shadowD P.ell₁-qstar)) := by
         rw [← Real.exp_nat_mul]
         congr 1
         ring
       _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase _

theorem exists_bounded_codim_sunflower {A : Type*} [AddCommGroup A] [Module F2 A]
    [Finite A] [Module.Finite F2 A] {I : Type*} [DecidableEq I]
    (U : Submodule F2 A) (S : Finset I) (Ws : I → Submodule F2 A)
    (M r q : ℕ) (hM : 2 ≤ M) (hN : M*(M*2^r)^(q+1) ≤ S.card)
    (hsubspace : ∀ i ∈ S, Ws i ≤ U)
    (hcodim : ∀ i ∈ S, relCodim U (Ws i) = r)
    (hpair : ∀ i j, i ≠ j → relCodim U (Ws i ⊔ Ws j) ≤ q) :
    ∃ T ⊆ S, T.card = M ∧ ∃ (W : Submodule F2 A) (s : ℕ),
      W ≤ U ∧ relCodim U W ≤ q ∧ s ≤ r ∧ relCodim U W = r-s ∧
      (∀ i ∈ T, Ws i ≤ W ∧ relCodim W (Ws i) = s) ∧
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → relCodim W (Ws i ⊓ Ws j) = 2*s) := by
  obtain ⟨T,hTS,hTcard,W,s,hWU,hsr,hWr,hinc,hinter⟩ :=
    exists_indexed_sunflower_in U S Ws M r q hM hsubspace hcodim
      (fun i _ j _ hij => hpair i j hij) hN
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp
    (show 1 < T.card by rw [hTcard]; omega)
  have hsub : Ws i ⊔ Ws j ≤ W := sup_le (hinc i hi).1 (hinc j hj).1
  have hmono : relCodim U W ≤ relCodim U (Ws i ⊔ Ws j) :=
    Nat.sub_le_sub_left (Submodule.finrank_mono hsub) _
  exact ⟨T,hTS,hTcard,W,s,hWU,hmono.trans (hpair i j hij),hsr,hWr,hinc,hinter⟩

theorem shadow_sunflower_card_bounds {C : ℝ} (P : Condition39 C) :
    let B := ⌈Real.exp ((P.k : ℝ)^3)⌉₊
    2 ≤ B ∧ (B : ℝ) ≤ Real.exp (2*(P.k : ℝ)^3) := by
  let B := ⌈Real.exp ((P.k : ℝ)^3)⌉₊
  have hexp2 : (2 : ℝ) ≤ Real.exp ((P.k : ℝ)^3) := by
    have hk1 : (1 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast P.k_pos
    have hcub : (1 : ℝ) ≤ (P.k : ℝ)^3 := one_le_pow₀ hk1
    exact (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]).trans
      (Real.exp_le_exp.mpr hcub)
  have hB2 : 2 ≤ B := by
    have hh : (2 : ℝ) ≤ (B : ℝ) := hexp2.trans (Nat.le_ceil _)
    exact_mod_cast hh
  have hBsmall : (B : ℝ) ≤ Real.exp (2*(P.k : ℝ)^3) := by
    have hceil : (B : ℝ) < Real.exp ((P.k : ℝ)^3)+1 := Nat.ceil_lt_add_one (by positivity)
    calc (B : ℝ) ≤ Real.exp ((P.k : ℝ)^3)+1 := hceil.le
         _ ≤ Real.exp ((P.k : ℝ)^3)*Real.exp ((P.k : ℝ)^3) := by nlinarith
         _ = _ := by rw [← Real.exp_add]; congr 1; ring
  exact ⟨hB2, hBsmall⟩

theorem shadow_pruning_gap {C : ℝ} (P : Condition39 C) {qstar dim count : ℕ}
    (hqsmall : qstar ≤ P.q₀) (hWdim : 2 * P.ell₁ ≤ dim) {alpha : ℝ}
    (halphaOld : Real.exp (-100*(P.q₀ : ℝ)^7) ≤ alpha)
    (hlistCard : (count : ℝ) ≤ 2 / alpha) :
    Real.exp (-10*(P.q₀ : ℝ)^7) +
      (1/2 : ℝ)^(dim-shadowD P.ell₁) +
      4*(count : ℝ)*(32*(1/2 : ℝ)^(P.ell₁-qstar)) <
      (Real.exp (-((P.q₀ : ℝ)^6))^2/4)^2/3 := by
  have hcard : 4*(count : ℝ)*(32*(1/2 : ℝ)^(P.ell₁-qstar)) ≤
      (8/alpha)*(32*(1/2 : ℝ)^(P.ell₁-qstar)) := by
    calc _ ≤ 4*(2/alpha)*(32*(1/2 : ℝ)^(P.ell₁-qstar)) :=
           mul_le_mul_of_nonneg_right
             (mul_le_mul_of_nonneg_left hlistCard (by norm_num)) (by positivity)
         _ = _ := by ring
  have hratio : 8/alpha ≤ 8/Real.exp (-100*(P.q₀ : ℝ)^7) :=
    div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) halphaOld
  have hcardOld := hcard.trans (mul_le_mul_of_nonneg_right hratio
    (by positivity : 0 ≤ 32*(1/2 : ℝ)^(P.ell₁-qstar)))
  have hbudget := (shadow_pruning_numeric_budget P hqsmall hWdim).2
  linarith

theorem shadow_sunflower_parameters {C : ℝ} (P : Condition39 C) :
    40 * P.q₀ ≤ P.ell₁ ∧ P.s ≤ P.k ∧ 10 ≤ P.k ∧ 10 * P.q₀ ≤ P.k := by
  have hCq := C_mul_q₀_le_ell₁ P
  have hqR : (0 : ℝ) ≤ (P.q₀ : ℝ) := Nat.cast_nonneg _
  have h40R : 40 * (P.q₀ : ℝ) ≤ (P.ell₁ : ℝ) := by
    nlinarith only [hCq, P.hC, hqR]
  have h40 : 40 * P.q₀ ≤ P.ell₁ := by exact_mod_cast h40R
  have hsk : P.s ≤ P.k := (Nat.le_mul_of_pos_left P.s (Nat.two_pow_pos _)).trans
    (two_pow_mul_s_le_k P)
  have hells : P.ell₁ ≤ P.s := by rw [P.s_eq]; omega
  have hqpos := P.q₀_pos
  exact ⟨h40, hsk, by omega, by omega⟩

theorem partialComplementTable_agreement_lt {X : Type*} [AddCommGroup X] [Module F2 X]
    [Finite X] {Q' Uc W₀ : Submodule F2 X} (hUc : IsCompl Q' Uc) (hQ'W₀ : Q' ≤ W₀)
    (ell : ℕ) (residual : (L : Submodule F2 X) → Option (L →ₗ[F2] F2))
    (lamhat : X →ₗ[F2] F2) (lam : Q' →ₗ[F2] F2) {alpha : ℝ}
    (hresidualComplementGlobal : ∀ g : W₀ →ₗ[F2] F2,
      finsetProb (midFinset ell (⊥ : Submodule F2 Uc) (traceSub Uc W₀))
        (fun N => TableAgrees residual g (Q' ⊔ liftSub Uc N)) < alpha)
    (g : traceSub Uc W₀ →ₗ[F2] F2) :
    finsetProb (midFinset ell (⊥ : Submodule F2 Uc) (traceSub Uc W₀))
      (TableAgrees (partialComplementTable Q' Uc residual lamhat lam) g) < alpha := by
  classical
  let complementPartial := partialComplementTable Q' Uc residual lamhat lam
  obtain ⟨gU,hgU⟩ := LinearMap.exists_extend g
  obtain ⟨gX,hgX⟩ := LinearMap.exists_extend
    (extend hUc.inf_eq_bot lam (gU + globalRes lamhat Uc))
  have hgQ : globalRes gX Q' = lam := by
    calc _ = resLE (le_sup_left : Q' ≤ Q' ⊔ Uc) (gX.comp (Q' ⊔ Uc).subtype) := rfl
         _ = lam := by rw [hgX]; exact extend_restrict_left hUc.inf_eq_bot lam _
  have hshift : (gX-lamhat).comp Uc.subtype = gU := by
    have hh : globalRes gX Uc = gU + globalRes lamhat Uc := by
      calc _ = resLE (le_sup_right : Uc ≤ Q' ⊔ Uc) (gX.comp (Q' ⊔ Uc).subtype) := rfl
           _ = _ := by rw [hgX]; exact extend_restrict_right hUc.inf_eq_bot lam _
    ext x
    exact sub_eq_iff_eq_add.mpr (congrArg (fun f => f x) hh)
  have hmono :
      finsetProb (midFinset ell (⊥ : Submodule F2 Uc) (traceSub Uc W₀))
        (TableAgrees complementPartial g) ≤
      finsetProb (midFinset ell (⊥ : Submodule F2 Uc) (traceSub Uc W₀))
        (fun N => TableAgrees residual (globalRes gX W₀) (Q' ⊔ liftSub Uc N)) := by
    apply finsetProb_mono
    intro N hN hmatch
    obtain ⟨hNg,hmatch⟩ := hmatch
    have htarget : globalRes ((gX-lamhat).comp Uc.subtype) N = restrictFunctional hNg g := by
      rw [hshift]
      ext x
      exact congrArg (fun f => f ⟨(x : Uc),hNg x.2⟩) hgU
    have he := (partialComplementTable_agrees_iff hUc.inf_eq_bot residual
      lamhat gX lam hgQ N).mp (hmatch.trans (congrArg some htarget.symm))
    have hNW := (mem_midFinset.mp hN).2.1
    have hLW : Q' ⊔ liftSub Uc N ≤ W₀ := by
      apply sup_le hQ'W₀
      exact ((Submodule.map_mono hNW).trans (le_of_eq liftSub_traceSub)).trans inf_le_left
    exact ⟨hLW,he⟩
  exact hmono.trans_lt (hresidualComplementGlobal (globalRes gX W₀))

theorem shadow_residual_test_small {C : ℝ} (P : Condition39 C)
    {X : Type*} [AddCommGroup X] [Module F2 X] [Finite X] [Module.Finite F2 X]
    {qstar : ℕ} (hqsmall : qstar ≤ P.q₀) (completed : Assignment (P.ell₁-qstar) X)
    (hdim : 2*(P.ell₁-qstar) ≤ Module.finrank F2 X)
    {mass : ℝ} (hcompletedTestMass :
      (1/2 : ℝ)^(qstar+1) * mass ≤ agrT completed (shadowH0 P.ell₁-qstar))
    (hcompletedGlobalSmall : ∀ g, globalAgreement completed g <
      2 * Real.exp (-43*(P.q₀ : ℝ)^7)) :
    mass < Real.exp (-10*(P.q₀ : ℝ)^7) := by
  have hlarge := (shadow_sunflower_parameters P).1
  obtain ⟨hb0,h4b,hdecoderCal,hdecoderGap,hdecoderMargin,hdecoderValue⟩ :=
    complement_decoder_calibration_strong P.ell₁ P.q₀ qstar P.q₀_pos hqsmall
      (Params67.mul_q₀_pow_seven_le_ell₁ P)
  by_contra hn
  have hlow := le_of_not_gt hn
  have htestLow : 1/(2 : ℝ)^(P.ell₁/10-qstar)+Real.exp (-12*(P.q₀ : ℝ)^7) ≤
      agrT completed (P.ell₁/10-qstar) := by
    exact hdecoderValue.trans
      ((mul_le_mul_of_nonneg_left hlow (by positivity)).trans hcompletedTestMass)
  obtain ⟨A,hA⟩ := exists_ellVsTAssignment_value_ge_agrT completed
    (show P.ell₁/10-qstar ≤ P.ell₁-qstar by omega) (by omega)
  obtain ⟨g,hg⟩ := UniqueGames.KMS.exists_global_agreement_of_excess
    hb0 (show 3*(P.ell₁/10-qstar) ≤ P.ell₁-qstar by omega) (by omega)
    completed A (Real.exp_pos _) hdecoderCal hdecoderGap (htestLow.trans hA)
  have hmargin : 2 * Real.exp (-43*(P.q₀ : ℝ)^7) ≤ Real.exp (-12*(P.q₀ : ℝ)^7)^3/200 := by
    linarith only [hdecoderMargin]
  exact (not_lt_of_ge (hmargin.trans hg)) (hcompletedGlobalSmall g)

/-- Completing the partial table on the complement bounds the original row-pair mass. -/
theorem shadow_residual_mass_lt {C : ℝ} (P : Condition39 C)
    {X : Type*} [AddCommGroup X] [Module F2 X] [Finite X] [Module.Finite F2 X]
    {Uc W₀ : Submodule F2 X} {qstar : ℕ} (hqsmall : qstar ≤ P.q₀)
    (hquotientWindowDim : 2*(P.ell₁-qstar) ≤ Module.finrank F2 (traceSub Uc W₀))
    (complementPartial : (N : Submodule F2 Uc) → Option (N →ₗ[F2] F2))
    (hpartialComplementGlobal : ∀ g : traceSub Uc W₀ →ₗ[F2] F2,
      finsetProb (midFinset (P.ell₁-qstar) (⊥ : Submodule F2 Uc) (traceSub Uc W₀))
        (TableAgrees complementPartial g) < Real.exp (-43*(P.q₀ : ℝ)^7))
    {mass : ℝ} (hpartialPairMass : (1/2 : ℝ)^qstar * mass ≤
      finsetProb (exactPairFinset (P.ell₁-qstar) (shadowH0 P.ell₁-qstar)
        (⊥ : Submodule F2 Uc) (traceSub Uc W₀))
        (fun p => TableAgreeOnMeet complementPartial p.1 p.2)) :
    mass < Real.exp (-10*(P.q₀ : ℝ)^7) := by
  classical
  let alpha : ℝ := Real.exp (-43*(P.q₀ : ℝ)^7)
  have halphaOld : Real.exp (-100*(P.q₀ : ℝ)^7) ≤ alpha := by
    apply Real.exp_le_exp.mpr
    nlinarith only [show 0 ≤ (P.q₀ : ℝ)^7 by positivity]
  have hlarge := (shadow_sunflower_parameters P).1
  let windowPartial (N : GrVertex (P.ell₁-qstar) (traceSub Uc W₀)) :=
    (complementPartial (liftSub (traceSub Uc W₀) (N : Submodule F2 (traceSub Uc W₀)))).map
      (fun f => f.comp
        (Submodule.equivSubtypeMap (traceSub Uc W₀) (N : Submodule F2 (traceSub Uc W₀))).toLinearMap)
  have hnilOld := nil_completion_calibration P.ell₁ P.q₀ qstar P.q₀_pos hqsmall
    (Params67.mul_q₀_pow_seven_le_ell₁ P)
  have hnil : 2 ≤ P.ell₁-qstar ∧
      12 ≤ (2 : ℝ)^(P.ell₁-qstar)*alpha :=
    ⟨hnilOld.1,hnilOld.2.trans
      (mul_le_mul_of_nonneg_left halphaOld (by positivity))⟩
  obtain ⟨completed,hcompletedDefined,hcompletedGlobal⟩ := exists_partial_completion
    hnil.1 hquotientWindowDim windowPartial (show 0 < alpha from Real.exp_pos _) hnil.2
  have hcompletedGlobalSmall (g : traceSub Uc W₀ →ₗ[F2] F2) :
      globalAgreement completed g < 2*alpha := by
    have heq := avg_partial_window_eq_finsetProb (P.ell₁-qstar) (traceSub Uc W₀)
      complementPartial g
    have hh := hcompletedGlobal g
    dsimp only [windowPartial] at hh
    rw [heq] at hh
    linarith [hpartialComplementGlobal g]
  have hmeetPos : 1 ≤ shadowH0 P.ell₁-qstar := by
    dsimp only [shadowH0]
    have := P.q₀_pos
    omega
  have hpartialIndependentMass : (1/2 : ℝ)^(qstar+1) *
      mass ≤
      Probability.avgOn (midFinset (shadowH0 P.ell₁-qstar) (⊥ : Submodule F2 Uc)
        (traceSub Uc W₀)) (fun B =>
          finsetProb (midFinset (P.ell₁-qstar) B (traceSub Uc W₀) ×ˢ
            midFinset (P.ell₁-qstar) B (traceSub Uc W₀))
            (fun p => TableAgreeOnMeet complementPartial p.1 p.2)) := by
    have hh := exactPair_prob_le_two_mul_independent hmeetPos
      (show shadowH0 P.ell₁-qstar ≤ P.ell₁-qstar from
        Nat.sub_le_sub_right (Nat.div_le_self P.ell₁ 10) qstar)
      hquotientWindowDim (fun p => TableAgreeOnMeet complementPartial p.1 p.2)
    rw [pow_succ]
    nlinarith only [hh,hpartialPairMass]
  have hcompletedTestMass : (1/2 : ℝ)^(qstar+1) *
      mass ≤
      agrT completed (shadowH0 P.ell₁-qstar) := by
    exact hpartialIndependentMass.trans
      (independent_partial_pairs_le_agrT (traceSub Uc W₀) complementPartial completed
        hcompletedDefined)
  exact shadow_residual_test_small P hqsmall completed
    hquotientWindowDim hcompletedTestMass hcompletedGlobalSmall

/-- A table with small agreement on a window also has small agreement on the exact-pair test
after restricting to a common pin. -/
theorem shadow_residual_exactPair_lt {C : ℝ} (P : Condition39 C)
    {t : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q' W₀ : Submodule F2 (F2Vec (Fin t × ι × ι))} (hQ'W₀ : Q' ≤ W₀)
    {qstar : ℕ} (hqrank : Module.finrank F2 Q' = qstar) (hqsmall : qstar ≤ P.q₀)
    (hWdim : 2 * P.ell₁ ≤ Module.finrank F2 W₀)
    (residual : PacketTable t ι)
    (hresidualGlobal : ∀ g : W₀ →ₗ[F2] F2,
      finsetProb (midFinset P.ell₁ Q' W₀) (TableAgrees residual g) <
        Real.exp (-43*(P.q₀ : ℝ)^7)) :
    finsetProb (exactPairFinset P.ell₁ (shadowH0 P.ell₁) Q' W₀)
      (fun p => TableAgreeOnMeet residual p.1 p.2) < Real.exp (-10*(P.q₀ : ℝ)^7) := by
  classical
  let alpha : ℝ := Real.exp (-43*(P.q₀ : ℝ)^7)
  have hlarge := (shadow_sunflower_parameters P).1
  have hqstarH : qstar ≤ P.ell₁/10 := by omega
  obtain ⟨Uc,hUc⟩ := Submodule.exists_isCompl Q'
  have hquotientWindowDim : 2*(P.ell₁-qstar) ≤
      Module.finrank F2 (UniqueGames.DKKMS.traceSub Uc W₀) := by
    have hh := UniqueGames.DKKMS.finrank_traceSub hUc.sup_eq_top hUc.inf_eq_bot
      hqrank hQ'W₀
    change 2*(P.ell₁-qstar) ≤ Module.finrank (ZMod 2) (UniqueGames.DKKMS.traceSub Uc W₀)
    change 2 * P.ell₁ ≤ Module.finrank (ZMod 2) W₀ at hWdim
    have hr : Module.finrank (ZMod 2) (UniqueGames.DKKMS.traceSub Uc W₀)+qstar =
        Module.finrank (ZMod 2) W₀ := hh
    omega
  have hresidualComplementGlobal (g : W₀ →ₗ[ZMod 2] ZMod 2) :
      finsetProb (midFinset (P.ell₁-qstar) (⊥ : Submodule F2 Uc)
        (UniqueGames.DKKMS.traceSub Uc W₀))
        (fun N => TableAgrees residual g (Q' ⊔ UniqueGames.DKKMS.liftSub Uc N)) < alpha := by
    have hinj : Function.Injective (fun N : Submodule F2 Uc =>
        Q' ⊔ UniqueGames.DKKMS.liftSub Uc N) := by
      intro N M he
      simpa only [UniqueGames.DKKMS.traceSub_sup_liftSub hUc.inf_eq_bot] using
        congrArg (UniqueGames.DKKMS.traceSub Uc) he
    have heq := finsetProb_image_of_injective hinj
      (midFinset (P.ell₁-qstar) (⊥ : Submodule F2 Uc) (UniqueGames.DKKMS.traceSub Uc W₀))
      (TableAgrees residual g)
    rw [complement_midFinset_image (by omega : qstar ≤ P.ell₁)
      hUc.sup_eq_top hUc.inf_eq_bot hqrank W₀ hQ'W₀] at heq
    rw [← heq]
    exact hresidualGlobal g
  obtain ⟨lam,hquotientClassMass⟩ := exists_exactPair_restriction_class
    P.ell₁ (shadowH0 P.ell₁) Q' W₀ residual
  have hquotientClassLaw := finsetProb_complement_exactPair
    (ell := P.ell₁) (h := shadowH0 P.ell₁) (q := qstar) (by omega)
    (by simpa only [shadowH0] using hqstarH) hUc.sup_eq_top hUc.inf_eq_bot
    hqrank W₀ hQ'W₀
    (fun p => TableAgreeOnMeet residual p.1 p.2 ∧
      ∃ hQ : Q' ≤ p.1, (residual p.1).map (restrictFunctional hQ) = some lam)
  rw [hqrank, hquotientClassLaw] at hquotientClassMass
  obtain ⟨lamhat,hlamhat⟩ := LinearMap.exists_extend lam
  let complementPartial := partialComplementTable Q' Uc residual lamhat lam
  have hpartialPairMass : (1/2 : ℝ)^qstar *
      finsetProb (exactPairFinset P.ell₁ (shadowH0 P.ell₁) Q' W₀)
        (fun p => TableAgreeOnMeet residual p.1 p.2) ≤
      finsetProb (exactPairFinset (P.ell₁-qstar) (shadowH0 P.ell₁-qstar)
        (⊥ : Submodule F2 Uc) (UniqueGames.DKKMS.traceSub Uc W₀))
        (fun p => TableAgreeOnMeet complementPartial p.1 p.2) := by
    apply hquotientClassMass.trans
    apply finsetProb_mono
    intro p hp h
    exact partialComplementTable_pair_of_class Q' Uc residual lamhat lam p.1 p.2 h.1 h.2
  have hpartialComplementGlobal := partialComplementTable_agreement_lt hUc hQ'W₀
    (P.ell₁-qstar) residual lamhat lam hresidualComplementGlobal
  exact shadow_residual_mass_lt P hqsmall hquotientWindowDim complementPartial
    hpartialComplementGlobal hpartialPairMass

/-- **Lemma 6.60 of TR26-179** (§6.7), in a strengthened form.  Let `m ≥ exp(10k⁴)` Bob
packets `pb i`, at pairwise distinct critical indices `c i`, all be good (`IsGood3`) for the same
`(ℰ,𝒰,Q)`, with equal critical-block sizes.  Then there are a zoom-out `W ≤ 𝒱(ℰ)` of relative
codimension at most `2q₀` (at most `1` when `q₀ = 1`), a `Q' ≤ Q` of relative codimension at most
`1`, and an ambient functional `f` with

  `P_{L ∈ Gr(𝒱(ℰ),ℓ₁)}[F[ℰ,𝒰,L] = f|_L | Q' ⊆ L ⊆ W] ≥ exp(-43 q₀⁷)`,

such that for some `i` the pair `(fᵢ, Wᵢ)` that `𝒢` records at `(pb i, Q)` has `Wᵢ ≤ W` and
`f = fᵢ` on `Wᵢ`.

The paper assumes `m ≥ exp(1000k⁴)` and obtains agreement `exp(-100q₀⁷)`.  The smaller cutoff
suffices because Condition 3.9 gives `40q₀ ≤ ℓ₁ ≤ k`, so the pinning and sunflower steps cost at
most `exp(10k⁴)`.  The codimension bound `1` and the agreement `exp(-43)` at `q₀ = 1` are what
the list thresholds `τ₀, τ₁` need (`list_threshold_le_decoder_one`).  The hypothesis
`ht : exp(10k⁴) ≤ t` follows from `hm` and the injectivity `hc`; it is stated explicitly.

Outline of the proof.  The good tuples are pigeonholed to a common pin `(Q', b)`
(`exists_pinned_shadow_subfamily`), and a sunflower of their zoom-outs is taken inside a common
window `W` (`exists_indexed_sunflower_in`).  The second-moment bound
`prob_exists_of_variable_pair_bound`, with the shadow moments `packet_shadow_label_and_collision`
and `prob_shadow_packet_pair_le`, shows that Alice's row agrees with some petal on the pinned row
sampler; with `agreeWindow_ge_rowProb_sub_frame` and `shadow_variable_moment_budget` this gives
`agreeWindow ≥ exp(-9q₀⁷)`.  The functionals on `W` with agreement at least `exp(-43q₀⁷)`
(`shadowGlobalList`) are then removed from the table.  On a complement of `Q'`, after nil
completion (`exists_partial_completion`) and comparison with the independent-pair test
(`independent_partial_pairs_le_agrT`), the Khot–Minzer–Safra agreement theorem
(`UniqueGames.KMS.exists_global_agreement_of_excess`) bounds the remaining test below
`exp(-10q₀⁷)`.  With the collision bounds (`shadow_list_collision_budget`,
`shadow_pruning_numeric_budget`) this forces some listed functional to extend an original label
`fᵢ`.  Lemma 6.61 (`exists_decoding_of_agree`) is not used. -/
theorem exists_consistent_decoding {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)] (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (𝒢 : BobChoice V P.k P.t) (pa : AlicePacket3 H P.k P.t)
    (Q : Submodule (ZMod 2) (PacketVec V P.k P.t))
    (m : ℕ) (hm : Real.exp (10 * (P.k : ℝ) ^ 4) ≤ m)
    (ht : Real.exp (10 * (P.k : ℝ) ^ 4) ≤ P.t)
    (c : Fin m → Fin P.t) (hc : Function.Injective c)
    (pb : Fin m → BobPacket3 V P.k P.t)
    (hgood : ∀ i, IsGood3 P.ell₁ P.s P.q₀ (c i) F G 𝒢 pa (pb i) Q)
    (hsize : ∀ i j : Fin m, ((pb i).1 (c i)).card = ((pb j).1 (c j)).card) :
    ∃ (W Q' : Submodule (ZMod 2) (PacketVec V P.k P.t))
      (f : PacketVec V P.k P.t →ₗ[ZMod 2] ZMod 2),
      W ≤ alicePacketSpace pa ∧ relCodim (alicePacketSpace pa) W ≤ 2 * P.q₀ ∧
      (P.q₀ = 1 → relCodim (alicePacketSpace pa) W ≤ 1) ∧ Q' ≤ Q ∧
      relCodim Q Q' ≤ 1 ∧
      Real.exp (-43 * (P.q₀ : ℝ) ^ 7) ≤ zoomProb P.ell₁ Q' W (AliceAgrees F pa f) ∧
      ∃ i : Fin m, ∃ fi Wi, 𝒢 (pb i) Q = some (fi, Wi) ∧ Wi ≤ W ∧
        ∀ v ∈ Wi, f v = fi v := by
  classical
  have hdata := hgood
  unfold IsGood3 at hdata
  choose fs Ws hchoice husing hpacket hpacketSize hshadow using hdata
  have hroom (i : Fin m) (j : Fin P.t) :
      2 ^ (2 * P.ell₁ + 2) * P.s ≤ ((pb i).1 j).card :=
    (two_pow_mul_s_le_k P).trans (hpacketSize i j)
  have hmpos : 0 < m := by
    have hmR : (0 : ℝ) < (m : ℝ) := (Real.exp_pos _).trans_le hm
    exact_mod_cast hmR
  let i₀ : Fin m := ⟨0,hmpos⟩
  have hQdim : Module.finrank F2 Q ≤ P.q₀ := by
    have hdim := MGr.finrank_eq (Finset.singleton_nonempty (c i₀))
      (Nat.mul_pos (Nat.two_pow_pos _) P.s_pos) P.q₀_pos (husing i₀).1
    exact hdim.le
  obtain ⟨S,Q',b,w,hb,hQ'Q,hQrank,hw,hcard,hpin⟩ :=
    exists_pinned_shadow_subfamily P.ell₁ P.s P.q₀ hmpos c (fun i => (pb i).1) Q Ws
      (alicePacketRow F pa) (fun i => (fs i).domRestrict (Ws i))
      (Real.exp (-((P.q₀ : ℝ)^6))) hQdim (fun i => (husing i).2.2.2.1) hshadow
  have hQpin : relCodim Q Q' ≤ 1 := by
    unfold relCodim
    change Module.finrank (ZMod 2) Q - Module.finrank (ZMod 2) Q' ≤ 1
    rw [hQrank]
    omega
  let n := ((pb i₀).1 (c i₀)).card
  obtain ⟨hlarge, hsk, hk10, hq10⟩ := shadow_sunflower_parameters P
  have hlevel : P.q₀ < shadowD P.ell₁+b ∧ shadowD P.ell₁+b ≤ 2*P.ell₁ := by
    unfold shadowD shadowH0
    have := P.q₀_pos
    omega
  have hupper (i : Fin m) :
      ∃ K, CodeAt (critOne (c i)) (pb i).1 (2^(2*P.ell₁)*P.s)
        (shadowD P.ell₁+b) K ∧ Q ≤ K ∧ K ≤ Ws i := by
    have hQWs : Q ≤ Ws i := by
      obtain ⟨K,_,hK,_⟩ := exists_mem_of_condProb_pos
        ((Real.exp_pos _).trans_le (husing i).2.2.2.2)
      exact hK.1.trans hK.2
    exact exists_packet_upper_code P (pb i).1 (c i) Q (Ws i) (hpacketSize i)
      (husing i).1 (husing i).2.2.1 hQWs (husing i).2.2.2.1 hlevel.1 hlevel.2
  let r := (3*P.k)^2-n^2+w
  have hcodim (i : Fin m) (hi : i ∈ S) : relCodim (alicePacketSpace pa) (Ws i) = r := by
    have hdim := (hpacket i).relCodim_window (3*P.k)
      (fun j => by rw [Tripled.card_carrier,tripledOf_numTriples]) (husing i).2.2.1
    change relCodim (alicePacketSpace pa) (Ws i) =
      ((3*P.k)^2-((pb i).1 (c i)).card^2) + relCodim (bobPacketSpace (pb i)) (Ws i) at hdim
    rw [hdim,(hpin i hi).1,hsize i i₀]
  have hpair (i j : Fin m) (hij : i ≠ j) :
      Ws i ⊔ Ws j ≤ alicePacketSpace pa ∧
        relCodim (alicePacketSpace pa) (Ws i ⊔ Ws j) ≤ 2*P.q₀ :=
    IsGood3.zoomOut_sup_codim (hgood i) (hgood j) (fun h => hij (hc h))
      (hchoice i) (hchoice j)
  let qstar := Module.finrank (ZMod 2) Q'
  obtain ⟨v,hvli,hvQ',-⟩ := exists_fin_extend (W := Q') (m := 0) (n := qstar)
    (Nat.zero_le _) (le_rfl) Fin.elim0 linearIndependent_empty_type (fun j => j.elim0)
  let pre : ℕ → PacketVec V P.k P.t := fun j => if hj : j < qstar then v ⟨j,hj⟩ else 0
  have hpre (j : Fin qstar) : pre j = v j := by simp only [pre,dite_eq_left j.2]
  have hpreQ' (j : ℕ) (hj : j < qstar) : pre j ∈ Q' := by
    change pre (⟨j,hj⟩ : Fin qstar) ∈ Q'
    rw [hpre]
    exact hvQ' _
  have hpreLI : LinearIndependent (ZMod 2) fun j : Fin qstar => pre j := by
    rw [funext hpre]
    exact hvli
  have hqsmall : qstar ≤ P.q₀ := (Submodule.finrank_mono hQ'Q).trans hQdim
  have hqstar : qstar ≤ shadowD P.ell₁ := by
    unfold shadowD shadowH0
    omega
  have hsat : 0 < satMult (2^(2*P.ell₁)*P.s) (shadowD P.ell₁+b) := by
    rw [satMult_of_le hlevel.2 (dvd_mul_right _ _),satMult_of_eq rfl]
    exact Nat.mul_pos (Nat.two_pow_pos _) P.s_pos
  have hnmax : n ≤ 3*P.k := by
    have hh := Finset.card_le_card ((hpacket i₀).1 (c i₀))
    rw [Tripled.card_carrier,tripledOf_numTriples] at hh
    exact hh
  have hn2 : n^2 ≤ 9*P.k^2 := by
    calc n^2 ≤ (3*P.k)^2 := Nat.pow_le_pow_left hnmax 2
         _ = _ := by ring
  have hrn : r+n^2 = 9*P.k^2+w := by
    dsimp [r]
    have he : (3*P.k)^2 = 9*P.k^2 := by ring
    rw [he]
    omega
  have hscale := shadow_petal_mass_scale P hw qstar

  have hpetalMass (i : Fin m) (hi : i ∈ S)
      (W : Submodule (ZMod 2) (PacketVec V P.k P.t))
      (hWiW : Ws i ≤ W) (hWA : W ≤ alicePacketSpace pa) :
      Real.exp (-((P.k : ℝ)^3)) ≤
        finsetProb (rowSampleFinset (shadowD P.ell₁) qstar pre W)
          (fun r => pairSpan (shadowH0 P.ell₁) P.ell₁ r ∈
            shadowFinset (c i) (pb i).1 P.ell₁ P.s (shadowD P.ell₁) b Q Q' (Ws i)) := by
    as_aux_lemma =>
      obtain ⟨K,hK,hQK,hKWi⟩ := hupper i
      have hlow := prob_shadow_single_ge hb hlevel.2
        (P.q₀_pos.trans hlevel.1) hqstar hsat hQ'Q hQrank rfl
        (husing i).2.2.1 hWiW hK hQK hKWi pre hpreQ' hpreLI
      have hcost : relCodim W (Ws i) + ((pb i).1 (c i)).card^2 ≤ 9*P.k^2+w := by
        have hmono := Nat.sub_le_sub_right (Submodule.finrank_mono hWA)
          (Module.finrank (ZMod 2) (Ws i))
        change relCodim W (Ws i) ≤ relCodim (alicePacketSpace pa) (Ws i) at hmono
        rw [hcodim i hi] at hmono
        rw [hsize i i₀]
        change relCodim W (Ws i)+n^2 ≤ 9*P.k^2+w
        omega
      refine le_trans hscale (le_trans ?_ hlow)
      rw [one_div_pow,one_div_pow]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num)
          (Nat.mul_le_mul_right (shadowD P.ell₁-qstar) hcost))
  let B := ⌈Real.exp ((P.k : ℝ)^3)⌉₊
  obtain ⟨hB2, hBsmall⟩ := shadow_sunflower_card_bounds P
  have hqk : P.q₀ ≤ P.k := (Nat.le_mul_of_pos_left P.q₀ (by decide)).trans hq10
  have hrk : r ≤ 10*P.k^2 := by
    have hwr : w ≤ P.k^2 := (hw.trans hqk).trans (Nat.le_self_pow (by decide : 2 ≠ 0) P.k)
    omega
  have hbudget := sunflower_budget_bound_sharp hk10 hq10 hrk hBsmall
  have hN : B*(B*2^r)^(2*P.q₀+1) ≤ S.card := by
    have hdenpos : (0 : ℝ) < (2 : ℝ)^(P.q₀*P.q₀)*(2*((P.q₀ : ℝ)+1)) := by positivity
    have hbcount : ((B*(B*2^r)^(2*P.q₀+1) : ℕ) : ℝ) ≤
        (m : ℝ) / ((2 : ℝ)^(P.q₀*P.q₀)*(2*((P.q₀ : ℝ)+1))) := by
      apply (le_div_iff₀ hdenpos).mpr
      simpa only [mul_comm] using hbudget.trans hm
    exact_mod_cast hbcount.trans hcard
  obtain ⟨T,hTS,hTcard,W₀,s₀,hW₀A,hW₀codim,hs₀r,hW₀r,hinc,hinter⟩ :=
    exists_bounded_codim_sunflower (alicePacketSpace pa) S Ws B r (2*P.q₀) hB2 hN
      (fun i _ => (husing i).2.2.1.trans (hpacket i).packetSpace_le)
      hcodim (fun i j hij => (hpair i j hij).2)
  have hW₀one (hq1 : P.q₀ = 1) : relCodim (alicePacketSpace pa) W₀ ≤ 1 := by
    as_aux_lemma =>
      have hcube : (1000 : ℝ) ≤ (P.k : ℝ)^3 := by
        have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10)
          (show (10 : ℝ) ≤ (P.k : ℝ) by exact_mod_cast hk10) 3
        norm_num at hh
        exact hh
      have hB3R : (3 : ℝ) ≤ (B : ℝ) :=
        (by linarith only [hcube,Real.add_one_le_exp ((P.k : ℝ)^3)] :
          (3 : ℝ) ≤ Real.exp ((P.k : ℝ)^3)).trans (Nat.le_ceil _)
      have hT3 : 2 < T.card := by
        have hB3 : 3 ≤ B := by exact_mod_cast hB3R
        omega
      obtain ⟨i,j,l,hi,hj,hl,hij,hil,hjl⟩ := Finset.two_lt_card_iff.mp hT3
      have hci : c i ≠ c j := fun h => hij (hc h)
      have hcl : c i ≠ c l := fun h => hil (hc h)
      have hcjl : c j ≠ c l := fun h => hjl (hc h)
      have hsub (a : Fin m) : Ws a ≤ packetSpace (pb a).1 := (husing a).2.2.1
      have hlocal (a : Fin m) : relCodim (packetSpace (pb a).1) (Ws a) ≤ 1 := by
        simpa only [bobPacketSpace,hq1] using (husing a).2.2.2.1
      exact relCodim_le_one_of_three_windows (alicePacketSpace pa)
        (packetSpace (pb i).1) (packetSpace (pb j).1) (packetSpace (pb l).1)
        (Ws i) (Ws j) (Ws l) W₀ hW₀A
        ((hpacket i).packetSpace_sup (hpacket j) hci)
        ((hpacket i).packetSpace_sup (hpacket l) hcl)
        (CriticalPacketSets.packetSpace_inf_sup (hpacket i) (hpacket j) (hpacket l) hcjl)
        (hsub i) (hsub j) (hsub l) (hinc i hi).1 (hinc j hj).1 (hinc l hl).1
        (hlocal i) (hlocal j) (hlocal l)
  have hactualMass (i : Fin m) (hi : i ∈ T) :
      Real.exp (-((P.k : ℝ)^3)) ≤
        finsetProb (rowSampleFinset (shadowD P.ell₁) qstar pre W₀)
          (fun r => pairSpan (shadowH0 P.ell₁) P.ell₁ r ∈
            shadowFinset (c i) (pb i).1 P.ell₁ P.s (shadowD P.ell₁) b Q Q' (Ws i)) :=
    hpetalMass i (hTS hi) W₀ (hinc i hi).1 hW₀A
  have hcapacity (i : Fin m) (hi : i ∈ T) :
      1 ≤ (B : ℝ) * finsetProb (rowSampleFinset (shadowD P.ell₁) qstar pre W₀)
        (fun r => pairSpan (shadowH0 P.ell₁) P.ell₁ r ∈
          shadowFinset (c i) (pb i).1 P.ell₁ P.s (shadowD P.ell₁) b Q Q' (Ws i)) := by
    calc (1 : ℝ) = Real.exp ((P.k : ℝ)^3)*Real.exp (-((P.k : ℝ)^3)) := by
           rw [← Real.exp_add]
           simp
         _ ≤ _ := mul_le_mul (Nat.le_ceil _) (hactualMass i hi) (by positivity) (by positivity)
  have hmomentBudget (i : Fin m) (hi : i ∈ T) :
      shadowPetals (finsetProb (rowSampleFinset (shadowD P.ell₁) qstar pre W₀)
        (fun r => pairSpan (shadowH0 P.ell₁) P.ell₁ r ∈
          shadowFinset (c i) (pb i).1 P.ell₁ P.s (shadowD P.ell₁) b Q Q' (Ws i))) ≤ B := by
    apply Nat.ceil_le.mpr
    exact (div_le_iff₀ ((Real.exp_pos _).trans_le (hactualMass i hi))).mpr (hcapacity i hi)
  have hQcode (i : Fin m) :
      CodeAt (critOne (c i)) (pb i).1 (2^(2*P.ell₁)*P.s) P.q₀ Q := by
    change MGr (critOne (c i)) (pb i).1 P.q₀ (satMult (2^(2*P.ell₁)*P.s) P.q₀) Q
    rw [satMult_of_le P.q₀_le (dvd_mul_right _ _),satMult_of_eq rfl]
    exact (husing i).1
  have hactualPairBound (i : Fin m) (hi : i ∈ T) (j : Fin m) (hj : j ∈ T) (hij : i ≠ j) :
      finsetProb (rowSampleFinset (shadowD P.ell₁) qstar pre W₀) (fun r =>
        pairSpan (shadowH0 P.ell₁) P.ell₁ r ∈
          shadowFinset (c i) (pb i).1 P.ell₁ P.s (shadowD P.ell₁) b Q Q' (Ws i) ∧
        pairSpan (shadowH0 P.ell₁) P.ell₁ r ∈
          shadowFinset (c j) (pb j).1 P.ell₁ P.s (shadowD P.ell₁) b Q Q' (Ws j)) ≤
      2 * finsetProb (rowSampleFinset (shadowD P.ell₁) qstar pre W₀) (fun r =>
        pairSpan (shadowH0 P.ell₁) P.ell₁ r ∈
          shadowFinset (c i) (pb i).1 P.ell₁ P.s (shadowD P.ell₁) b Q Q' (Ws i)) *
        finsetProb (rowSampleFinset (shadowD P.ell₁) qstar pre W₀) (fun r =>
          pairSpan (shadowH0 P.ell₁) P.ell₁ r ∈
            shadowFinset (c j) (pb j).1 P.ell₁ P.s (shadowD P.ell₁) b Q Q' (Ws j)) := by
    as_aux_lemma =>
      obtain ⟨Ki,-,hQKi,hKi⟩ := hupper i
      obtain ⟨Kj,-,hQKj,hKj⟩ := hupper j
      exact prob_shadow_packet_pair_le P (hpacket i) (hpacket j) (fun h => hij (hc h))
        (hpacketSize i) (hpacketSize j) hb hQ'Q hQrank rfl (hQcode i) (hQcode j)
        (husing i).2.2.1 (husing j).2.2.1 (hQKi.trans hKi) (hQKj.trans hKj)
        hw (hpin i (hTS hi)).1 (hpin j (hTS hj)).1 hW₀A (hinc i hi).1 (hinc j hj).1
        (hinc i hi).2 (hinc j hj).2 (hinter i hi j hj hij) hlevel.1 hlevel.2
        pre hpreQ' hpreLI
  have hQWs (i : Fin m) : Q ≤ Ws i := by
    obtain ⟨K,-,hQK,hK⟩ := hupper i
    exact hQK.trans hK
  have hactualS2S3 (i : Fin m) (hi : i ∈ T) :=
    packet_shadow_label_and_collision P (pb i).1 (c i) hb hQ'Q hQrank rfl
      (hQcode i) (husing i).2.2.1 (hQWs i) (hinc i hi).1
      (husing i).2.2.2.1 (hpacketSize i) pre hpreQ' hpreLI
      (alicePacketRow F pa) ((fs i).domRestrict (Ws i)) (hpin i (hTS hi)).2
  let sample := rowSampleFinset (shadowD P.ell₁) qstar pre W₀
  let A (i : Fin m) (r : Fin (shadowD P.ell₁) → PacketVec V P.k P.t) : Prop :=
    pairSpan (shadowH0 P.ell₁) P.ell₁ r ∈
      shadowFinset (c i) (pb i).1 P.ell₁ P.s (shadowD P.ell₁) b Q Q' (Ws i)
  let E (i : Fin m) (r : Fin (shadowD P.ell₁) → PacketVec V P.k P.t) : Prop :=
    A i r ∧ TableAgrees (alicePacketRow F pa) ((fs i).domRestrict (Ws i)) (pairFst P.ell₁ r) ∧
      TableAgrees (alicePacketRow F pa) ((fs i).domRestrict (Ws i))
        (pairSnd (shadowH0 P.ell₁) P.ell₁ r)
  have htotalMass : 1 ≤ ∑ i ∈ T, finsetProb sample (A i) := by
    have hh := Finset.sum_le_sum fun i hi => hcapacity i hi
    rw [Finset.sum_const,hTcard,nsmul_eq_mul,← Finset.mul_sum] at hh
    have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
    apply (mul_le_mul_iff_right₀ hBpos).mp
    simpa only [mul_one] using hh
  obtain ⟨U,hUT,hUmass,hUmassUpper⟩ := exists_subset_mass_between_one_two T
    (fun i => finsetProb sample (A i)) (fun i hi => finsetProb_le_one _ _) htotalMass
  have hactualMoment :
      (Real.exp (-((P.q₀ : ℝ)^6))^2/4)^2/3 ≤
        finsetProb sample (fun r => ∃ i ∈ U, E i r) := by
    as_aux_lemma =>
      apply prob_exists_of_variable_pair_bound sample U A E _ (by positivity) hUmass
        (fun i hi r hr h => h.1) (fun i hi j hj hij => hactualPairBound i (hUT hi) j (hUT hj) hij)
      intro i hi
      have heq : condProb sample (A i) (E i) =
          condProb sample (A i) (fun r =>
            TableAgrees (alicePacketRow F pa) ((fs i).domRestrict (Ws i)) (pairFst P.ell₁ r) ∧
            TableAgrees (alicePacketRow F pa) ((fs i).domRestrict (Ws i))
              (pairSnd (shadowH0 P.ell₁) P.ell₁ r)) :=
        condProb_congr sample (A i) fun r hr hAi =>
          ⟨fun h => h.2,fun h => ⟨hAi,h⟩⟩
      rw [heq]
      exact (hactualS2S3 i (hUT hi)).1
  have hpreSpan : Submodule.span (ZMod 2) (pre '' {j : ℕ | j < qstar}) = Q' := by
    have himg : pre '' {j : ℕ | j < qstar} = Set.range (fun j : Fin qstar => pre j) := by
      ext x
      exact ⟨fun ⟨j,hj,hx⟩ => ⟨⟨j,hj⟩,hx⟩,fun ⟨j,hx⟩ => ⟨j,j.2,hx⟩⟩
    rw [himg]
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨j,rfl⟩
      exact hpreQ' j j.2
    · rw [finrank_span_eq_card hpreLI,Fintype.card_fin]
  obtain ⟨iT,hiT⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
  have hQ'W₀ : Q' ≤ W₀ := hQ'Q.trans ((hQWs iT).trans (hinc iT hiT).1)
  have hqstarH : qstar ≤ P.ell₁/10 := by omega
  have hrowAgreement :
      (Real.exp (-((P.q₀ : ℝ)^6))^2/4)^2/3 ≤
        finsetProb sample (fun r => TableAgreeOnMeet (alicePacketRow F pa)
          (pairFst P.ell₁ r) (pairSnd (shadowH0 P.ell₁) P.ell₁ r)) := by
    apply hactualMoment.trans
    apply finsetProb_mono
    intro r hr h
    obtain ⟨i,hi,hEi⟩ := h
    exact TableAgreeOnMeet.of_tableAgrees hEi.2.1 hEi.2.2
  have htestMoment :
      (Real.exp (-((P.q₀ : ℝ)^6))^2/4)^2/3 -
          (1/2 : ℝ)^(Module.finrank (ZMod 2) W₀-shadowD P.ell₁) ≤
        agreeWindow P.ell₁ F pa Q' W₀ := by
    as_aux_lemma =>
      exact (sub_le_sub_right hrowAgreement _).trans
        (agreeWindow_ge_rowProb_sub_frame P.ell₁ qstar P.ell₁_pos hqstarH
          F pa Q' W₀ pre hpreSpan hpreLI hQ'W₀)
  have hpacketDim : P.k^2 ≤ Module.finrank (ZMod 2) (packetSpace (pb iT).1) := by
    calc P.k^2 ≤ ((pb iT).1 (c iT)).card^2 := Nat.pow_le_pow_left (hpacketSize iT (c iT)) 2
         _ ≤ ∑ l : Fin P.t, ((pb iT).1 l).card^2 :=
           Finset.single_le_sum (f := fun l : Fin P.t => ((pb iT).1 l).card^2)
             (fun l hl => Nat.zero_le _) (Finset.mem_univ (c iT))
         _ = _ := (finrank_packetSpace_eq_sum_sq _).symm
  have hwindowDim : Module.finrank (ZMod 2) (Ws iT)+w =
      Module.finrank (ZMod 2) (packetSpace (pb iT).1) := by
    rw [← (hpin iT (hTS hiT)).1]
    exact Nat.add_sub_of_le (Submodule.finrank_mono (husing iT).2.2.1)
  have hWdim : 2*P.ell₁ ≤ Module.finrank (ZMod 2) W₀ := by
    have hmono := Submodule.finrank_mono (hinc iT hiT).1
    have hkell : 3*P.ell₁ ≤ P.k := by simpa only [P.s_eq] using hsk
    have hkself := Nat.le_self_pow (by decide : 2 ≠ 0) P.k
    omega
  have htestAgreement : Real.exp (-9*(P.q₀ : ℝ)^7) ≤
      agreeWindow P.ell₁ F pa Q' W₀ :=
    (shadow_variable_moment_budget P hWdim).trans htestMoment
  let alpha : ℝ := Real.exp (-43*(P.q₀ : ℝ)^7)
  have halphaOld : Real.exp (-100*(P.q₀ : ℝ)^7) ≤ alpha := by
    dsimp only [alpha]
    apply Real.exp_le_exp.mpr
    nlinarith only [pow_nonneg (Nat.cast_nonneg P.q₀ : (0 : ℝ) ≤ P.q₀) 7]
  let L := shadowGlobalList P.ell₁ (alicePacketRow F pa) Q' W₀ alpha
  let residual := prunePacketTable P.ell₁ (alicePacketRow F pa) Q' W₀ alpha
  have hlistCard : (L.card : ℝ) ≤ 2/alpha := by
    apply residualList_card_le (midFinset P.ell₁ Q' W₀) L
      (fun g => TableAgrees (alicePacketRow F pa) g) alpha
      ((1/2 : ℝ)^(P.ell₁-qstar)) (Real.exp_pos _) (by positivity)
      (fun g hg => (Finset.mem_filter.mp hg).2) ?_ ((shadow_list_collision_budget P hqsmall).trans
        (pow_le_pow_left₀ (by positivity) halphaOld 2))
    intro g hg g' hg' hne
    apply le_trans (finsetProb_mono _ ?_)
      (prob_collide_le P.ell₁ qstar Q' W₀ rfl hQ'W₀ g g' hne)
    intro H hH h
    obtain ⟨⟨h1,hF1⟩,⟨h2,hF2⟩⟩ := h
    have heq : restrictFunctional h1 g = restrictFunctional h2 g' :=
      Option.some_injective _ (hF1.symm.trans hF2)
    intro x hx
    exact LinearMap.congr_fun heq ⟨x,hx⟩
  have hresidualGlobal : ∀ g : W₀ →ₗ[ZMod 2] ZMod 2,
      finsetProb (midFinset P.ell₁ Q' W₀) (TableAgrees residual g) < alpha :=
    fun g => prunePacketTable_agreement_lt P.ell₁ (alicePacketRow F pa) Q' W₀
      (Real.exp_pos _) g
  have hresidualRow :
      finsetProb sample (fun r => (∃ i ∈ U, E i r) ∧
        ¬ shadowMatch P.ell₁ (alicePacketRow F pa) L id r) ≤
      finsetProb sample (fun r => TableAgreeOnMeet residual
        (pairFst P.ell₁ r) (pairSnd (shadowH0 P.ell₁) P.ell₁ r)) := by
    apply finsetProb_mono
    intro r hr h
    obtain ⟨⟨i, hi, hEi⟩, hnot⟩ := h
    apply TableAgreeOnMeet.of_tableAgrees
    · apply (prunePacketTable_agrees_iff P.ell₁ (alicePacketRow F pa) Q' W₀
        (Ws i) (pairFst P.ell₁ r) alpha ((fs i).domRestrict (Ws i))).mpr
      refine ⟨hEi.2.1, ?_⟩
      rintro ⟨g, hg, hmatch⟩
      exact hnot ⟨g, hg, 0, hmatch⟩
    · apply (prunePacketTable_agrees_iff P.ell₁ (alicePacketRow F pa) Q' W₀
        (Ws i) (pairSnd (shadowH0 P.ell₁) P.ell₁ r) alpha
        ((fs i).domRestrict (Ws i))).mpr
      refine ⟨hEi.2.2, ?_⟩
      rintro ⟨g, hg, hmatch⟩
      exact hnot ⟨g, hg, 1, hmatch⟩
  let localLabel (i : {i // i ∈ U}) := (fs i.val).domRestrict (Ws i.val)
  have hlocalW (i : {i // i ∈ U}) : Ws i.val ≤ W₀ := (hinc i.val (hUT i.property)).1
  let Van (i : {i // i ∈ U}) (g : W₀ →ₗ[ZMod 2] ZMod 2) (j : Fin 2)
      (r : Fin (shadowD P.ell₁) → PacketVec V P.k P.t) : Prop :=
    VanishesOn (localLabel i - restrictFunctional (hlocalW i) g)
      (pairEndpoint (shadowH0 P.ell₁) P.ell₁ r j)
  have hcollisionIfNoExtension
      (hno : ∀ i : {i // i ∈ U}, ∀ g ∈ L,
        restrictFunctional (hlocalW i) g ≠ localLabel i) :
      finsetProb sample (fun r => (∃ i ∈ U, E i r) ∧
        shadowMatch P.ell₁ (alicePacketRow F pa) L id r) ≤
      4 * (L.card : ℝ) * (32 * (1/2 : ℝ)^(P.ell₁-qstar)) := by
    apply prob_match_le_of_total_mass sample U.attach (fun i => A i.val)
      (32 * (1/2 : ℝ)^(P.ell₁-qstar)) L Van _ (by positivity) ?_ ?_ ?_
    · rwa [Finset.sum_attach U (fun i => finsetProb sample (A i))]
    · intro i hi g hg j
      apply (hactualS2S3 i.val (hUT i.property)).2
        (localLabel i - restrictFunctional (hlocalW i) g) ?_ j
      intro hz
      exact hno i g hg (sub_eq_zero.mp hz).symm
    · intro r hr h
      obtain ⟨⟨i, hi, hEi⟩, g, hg, j, hgj⟩ := h
      let ii : {i // i ∈ U} := ⟨i, hi⟩
      refine ⟨ii, by simp, g, hg, j, hEi.1, ?_⟩
      apply TableAgrees.vanishes_sub_restrict (hlocalW ii) ?_ hgj
      by_cases hj : j = 0
      · simpa [pairEndpoint, hj] using hEi.2.1
      · simpa [pairEndpoint, hj] using hEi.2.2
  have hsigma : (1/2 : ℝ)^(shadowH0 P.ell₁/8) ≤ Real.exp (-10*(P.q₀ : ℝ)^7) :=
    (shadow_pruning_numeric_budget P hqsmall hWdim).1
  have hpruningGap := shadow_pruning_gap P hqsmall hWdim halphaOld hlistCard
  have hresidualTestSmall := shadow_residual_exactPair_lt P hQ'W₀ rfl hqsmall hWdim
    residual hresidualGlobal
  have hconsistent : ∃ i : {i // i ∈ U}, ∃ g ∈ L,
      restrictFunctional (hlocalW i) g = localLabel i := by
    by_contra hnone
    have hmatch := hcollisionIfNoExtension (fun i g hg he => hnone ⟨i,g,hg,he⟩)
    have hframe := abs_exactPair_sub_rowProb_le P.ell₁ (shadowH0 P.ell₁) qstar
      (shadowD P.ell₁) (by simpa only [shadowH0] using hqstarH)
      (by dsimp only [shadowH0]; have := P.ell₁_pos; omega)
      (by dsimp only [shadowD,shadowH0]; omega)
      pre Q' W₀ hpreSpan hpreLI hQ'W₀
      (fun A B => TableAgreeOnMeet residual A B)
    have hrowUpper : finsetProb sample (fun r => TableAgreeOnMeet residual
        (pairFst P.ell₁ r) (pairSnd (shadowH0 P.ell₁) P.ell₁ r)) <
        Real.exp (-10*(P.q₀ : ℝ)^7) +
          (1/2 : ℝ)^(Module.finrank (ZMod 2) W₀-shadowD P.ell₁) := by
      linarith only [hresidualTestSmall,(abs_le.mp hframe).1]
    have hwithout := hresidualRow.trans_lt hrowUpper
    have hsplit := finsetProb_split sample (fun r => ∃ i ∈ U, E i r)
      (shadowMatch P.ell₁ (alicePacketRow F pa) L id)
    linarith only [hactualMoment,hwithout,hmatch,hpruningGap,hsplit]
  obtain ⟨i,g,hg,hlocal⟩ := hconsistent
  obtain ⟨f,hf⟩ := LinearMap.exists_extend g
  refine ⟨W₀,Q',f,hW₀A,hW₀codim,hW₀one,hQ'Q,hQpin,?_,i.val,fs i.val,Ws i.val,
    hchoice i.val,hlocalW i,?_⟩
  · have hga : alpha ≤ finsetProb (midFinset P.ell₁ Q' W₀)
        (TableAgrees (alicePacketRow F pa) g) := (Finset.mem_filter.mp hg).2
    rw [zoomProb_aliceAgrees_eq_mid F pa Q' W₀ f g hf]
    exact hga
  · intro v hv
    have hgf := congrArg (fun h => h ⟨v,hlocalW i hv⟩) hf
    have hl := congrArg (fun h => h ⟨v,hv⟩) hlocal
    exact hgf.trans hl

/-- For `q₀ ≥ 2`, every list threshold `τ_i` with `i ≤ 2q₀` is at most `exp(-100q₀⁷)`, hence
below the agreement `exp(-43q₀⁷)` of `exists_consistent_decoding`. -/
theorem list_threshold_le_decoder {C : ℝ} (P : Condition39 C) (hq : 2 ≤ P.q₀)
    {i : ℕ} (hi : i ≤ 2*P.q₀) : P.τ i ≤ Real.exp (-100*(P.q₀ : ℝ)^7) := by
  have hmono : ∀ j, i ≤ j → j ≤ 2*P.q₀ → P.τ i ≤ P.τ j := by
    intro j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j hij ih =>
      intro hj
      exact (ih (by omega)).trans (by
        simpa only [Nat.add_sub_cancel] using P.τ_mono (i := j+1) (by omega) hj)
  have hqR : (2 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast hq
  have hseven : (128 : ℝ) ≤ (P.q₀ : ℝ)^7 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hqR 7
    norm_num at hh
    exact hh
  have hpow : (P.q₀ : ℝ)^14 ≤ (P.q₀ : ℝ)^C := by
    rw [← Real.rpow_natCast (P.q₀ : ℝ) 14]
    have hC14 : (14 : ℝ) ≤ C := by linarith [P.hC]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hC14
  have hbudget : 100*(P.q₀ : ℝ)^7 ≤ (P.q₀ : ℝ)^C := by
    have hs : (P.q₀ : ℝ)^14 = ((P.q₀ : ℝ)^7)^2 := by ring
    nlinarith only [hseven,hpow,hs]
  exact (hmono _ hi le_rfl).trans
    (P.τ_top_le.trans (Real.exp_le_exp.mpr (by linarith)))

/-- For `q₀ = 1`, the thresholds `τ₀` and `τ₁` are at most `exp(-43q₀⁷)`.  Together with the
codimension bound `1` of `exists_consistent_decoding` at `q₀ = 1`, these are the only thresholds
needed in that case. -/
theorem list_threshold_le_decoder_one {C : ℝ} (P : Condition39 C) (hq1 : P.q₀ = 1)
    {i : ℕ} (hi : i ≤ 1) : P.τ i ≤ Real.exp (-43*(P.q₀ : ℝ)^7) := by
  have hmono : P.τ i ≤ P.τ 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl|rfl
    · simpa only [Nat.sub_self] using P.τ_mono (i := 1) (by omega) (by omega)
    · exact le_rfl
  have htop : P.τ 2 ≤ Real.exp (-1) := by
    simpa only [hq1,Nat.mul_one,Nat.cast_one,Real.one_rpow] using P.τ_top_le
  have hrec : P.τ 1 ≤ C⁻¹ * P.τ 2 ^ C := by
    simpa only [Nat.reduceSub] using P.τ_rec 2 (by omega) (by omega)
  have hpow : P.τ 2 ^ C ≤ Real.exp (-C) := by
    calc _ ≤ Real.exp (-1) ^ C :=
           Real.rpow_le_rpow (P.τ_pos 2 (by omega)).le htop (by linarith [P.hC])
         _ = _ := by rw [← Real.exp_mul]; congr 1; ring
  have hinv : C⁻¹ ≤ (1/40 : ℝ) := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 40) P.hC
  have hbound : P.τ 1 ≤ Real.exp (-40)/40 := by
    calc _ ≤ C⁻¹ * Real.exp (-C) :=
           hrec.trans (mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr P.C_pos.le))
         _ ≤ (1/40)*Real.exp (-40) :=
           mul_le_mul hinv (Real.exp_le_exp.mpr (by linarith [P.hC])) (by positivity) (by positivity)
         _ = _ := by ring
  have hthree : Real.exp 3 ≤ (40 : ℝ) := by
    have hh := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 3
    rw [← Real.exp_nat_mul] at hh
    norm_num at hh
    linarith
  have h43 : Real.exp (-40)/40 ≤ Real.exp (-43) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 40)).mpr
    calc Real.exp (-40) = Real.exp (-43)*Real.exp 3 := by rw [← Real.exp_add]; norm_num
         _ ≤ _ := mul_le_mul_of_nonneg_left hthree (Real.exp_pos _).le
  simpa only [hq1,Nat.cast_one,one_pow,mul_one] using hmono.trans (hbound.trans h43)

/-- §6.6: among at least `exp(10k⁴)` good tuples (`IsGood3`) at pairwise distinct critical
indices with equal critical-block sizes, some tuple is excellent (`IsExcellent3`).  The proof
applies `exists_consistent_decoding`, checks the list threshold with `list_threshold_le_decoder`
or `list_threshold_le_decoder_one`, and extends the resulting pair to a maximal one
(`exists_maximal_of_occurring`). -/
theorem exists_excellent_of_good_family {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (choice : BobChoice V P.k P.t) (pa : AlicePacket3 H P.k P.t)
    (Q : Submodule F2 (PacketVec V P.k P.t))
    (m : ℕ) (hm : Real.exp (10*(P.k : ℝ)^4) ≤ m)
    (c : Fin m → Fin P.t) (hc : Function.Injective c) (pb : Fin m → BobPacket3 V P.k P.t)
    (hgood : ∀ i, IsGood3 P.ell₁ P.s P.q₀ (c i) F G choice pa (pb i) Q)
    (hsize : ∀ i j, ((pb i).1 (c i)).card = ((pb j).1 (c j)).card) :
    ∃ i, IsExcellent3 P.ell₁ P.q₀ P.τ F choice pa (pb i) Q := by
  classical
  have hmT : m ≤ P.t := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective c hc
  have ht : Real.exp (10*(P.k : ℝ)^4) ≤ P.t := hm.trans (by exact_mod_cast hmT)
  obtain ⟨W,Q',f,hWA,hcodim,hcodimOne,hQ'Q,hpin,hagr,i,fi,Wi,hchoice,hWi,hval⟩ :=
    exists_consistent_decoding P F G choice pa Q m hm ht c hc pb hgood hsize
  obtain ⟨L⟩ := nonempty_grZoom_of_zoomProb_pos ((Real.exp_pos _).trans_le hagr)
  have hQA : Q' ≤ alicePacketSpace pa :=
    (mem_grZoom L).1.trans ((mem_grZoom L).2.trans hWA)
  let A := alicePacketSpace pa
  let WA := Submodule.comap A.subtype W
  let QA := Submodule.comap A.subtype Q'
  let p : Pair A := ⟨WA,globalRes (f.comp A.subtype) WA⟩
  have hcd : submoduleCodim WA = relCodim A W := by
    unfold submoduleCodim relCodim
    rw [(Submodule.comapSubtypeEquivOfLe hWA).finrank_eq]
  have hocc : Occurring P.ell₁ (2*P.q₀) P.τ QA (aliceIntrinsicRow P.ell₁ F pa) p := by
    refine ⟨?_,?_⟩
    · change submoduleCodim WA ≤ 2*P.q₀
      rwa [hcd]
    · change P.τ (submoduleCodim WA) ≤ zoomProb P.ell₁ QA WA
        (AgreesWithPair (aliceIntrinsicRow P.ell₁ F pa) p)
      rw [aliceIntrinsicRow_agrees_prob F pa Q' W hQA hWA f]
      have hthreshold : P.τ (submoduleCodim WA) ≤ Real.exp (-43*(P.q₀ : ℝ)^7) := by
        by_cases hq2 : 2 ≤ P.q₀
        · refine (list_threshold_le_decoder P hq2 (by rwa [hcd])).trans ?_
          apply Real.exp_le_exp.mpr
          nlinarith only [pow_nonneg (Nat.cast_nonneg P.q₀ : (0 : ℝ) ≤ P.q₀) 7]
        · have hq1 : P.q₀ = 1 := by have := P.q₀_pos; omega
          apply list_threshold_le_decoder_one P hq1
          rw [hcd]
          exact hcodimOne hq1
      exact hthreshold.trans hagr
  obtain ⟨p',hext,hmax⟩ := exists_maximal_of_occurring (2*P.q₀) P.τ QA
    (aliceIntrinsicRow P.ell₁ F pa) p hocc
  have hWmap : liftSub A WA = W :=
    Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])
  have hWimage : W ≤ liftSub A p'.W := by
    rw [← hWmap]
    exact Submodule.map_mono hext.1
  refine ⟨i,fi,Wi,hchoice,Q',hQ'Q,hpin,hQA,p',hmax,hWi.trans hWimage,?_⟩
  intro x hx
  have hh := congrArg (fun g => g ⟨(x : A),hWi hx⟩) hext.2
  exact hh.trans (hval ((x : A) : PacketVec V P.k P.t) hx)


/-- For each size `n`, fewer than `⌈exp(10k⁴)⌉` critical indices `c` admit a good but not
excellent Bob packet whose critical block has `n` elements; otherwise
`exists_excellent_of_good_family` applies to that many of them. -/
theorem card_badCriticalSize_lt {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (choice : BobChoice V P.k P.t) (pa : AlicePacket3 H P.k P.t)
    (Q : Submodule F2 (PacketVec V P.k P.t)) (n : ℕ) :
    (Finset.univ.filter (fun c : Fin P.t => ∃ pb : BobPacket3 V P.k P.t,
      IsGood3 P.ell₁ P.s P.q₀ c F G choice pa pb Q ∧
        (pb.1 c).card = n ∧ ¬IsExcellent3 P.ell₁ P.q₀ P.τ F choice pa pb Q)).card <
      ⌈Real.exp (10*(P.k : ℝ)^4)⌉₊ := by
  classical
  let M := ⌈Real.exp (10*(P.k : ℝ)^4)⌉₊
  let S := Finset.univ.filter (fun c : Fin P.t => ∃ pb : BobPacket3 V P.k P.t,
    IsGood3 P.ell₁ P.s P.q₀ c F G choice pa pb Q ∧
      (pb.1 c).card = n ∧ ¬IsExcellent3 P.ell₁ P.q₀ P.τ F choice pa pb Q)
  change S.card < M
  by_contra hn
  obtain ⟨T,hTS,hTcard⟩ := Finset.exists_subset_card_eq (show M ≤ S.card by omega)
  let e : Fin M ≃ T := (Finset.equivFinOfCardEq hTcard).symm
  let c (i : Fin M) : Fin P.t := (e i).val
  have hc : Function.Injective c := Subtype.val_injective.comp e.injective
  have hwit (i : Fin M) : ∃ pb : BobPacket3 V P.k P.t,
      IsGood3 P.ell₁ P.s P.q₀ (c i) F G choice pa pb Q ∧
        (pb.1 (c i)).card = n ∧ ¬IsExcellent3 P.ell₁ P.q₀ P.τ F choice pa pb Q :=
    (Finset.mem_filter.mp (hTS (e i).property)).2
  choose pb hgood hsize hnot using hwit
  obtain ⟨i,hi⟩ := exists_excellent_of_good_family P F G choice pa Q M (Nat.le_ceil _)
    c hc pb hgood (fun i j => (hsize i).trans (hsize j).symm)
  exact hnot i hi

/-- At most `(3k+1)·⌈exp(10k⁴)⌉` critical indices admit a good but not excellent Bob packet:
the sum of `card_badCriticalSize_lt` over the critical-block sizes `0, …, 3k`.  This is the
critical-index count in the error bound of Claim 6.57. -/
theorem card_badCritical_le {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (choice : BobChoice V P.k P.t) (pa : AlicePacket3 H P.k P.t)
    (Q : Submodule F2 (PacketVec V P.k P.t)) :
    (Finset.univ.filter (fun c : Fin P.t => ∃ pb : BobPacket3 V P.k P.t,
      IsGood3 P.ell₁ P.s P.q₀ c F G choice pa pb Q ∧
        ¬IsExcellent3 P.ell₁ P.q₀ P.τ F choice pa pb Q)).card ≤
      (3*P.k+1)*⌈Real.exp (10*(P.k : ℝ)^4)⌉₊ := by
  classical
  let bad (n : ℕ) := Finset.univ.filter (fun c : Fin P.t => ∃ pb : BobPacket3 V P.k P.t,
    IsGood3 P.ell₁ P.s P.q₀ c F G choice pa pb Q ∧
      (pb.1 c).card = n ∧ ¬IsExcellent3 P.ell₁ P.q₀ P.τ F choice pa pb Q)
  have hcover : (Finset.univ.filter (fun c : Fin P.t => ∃ pb : BobPacket3 V P.k P.t,
      IsGood3 P.ell₁ P.s P.q₀ c F G choice pa pb Q ∧
        ¬IsExcellent3 P.ell₁ P.q₀ P.τ F choice pa pb Q)) ⊆
      (Finset.range (3*P.k+1)).biUnion bad := by
    intro c hc
    obtain ⟨pb,hgood,hnot⟩ := (Finset.mem_filter.mp hc).2
    have hsize : (pb.1 c).card ≤ 3*P.k := by
      obtain ⟨f,W,hchoice,husing,hpack,hcard,hshadow⟩ := hgood
      have hh := Finset.card_le_card (hpack.1 c)
      rwa [Tripled.card_carrier,tripledOf_numTriples] at hh
    exact Finset.mem_biUnion.mpr ⟨(pb.1 c).card,Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,pb,hgood,rfl,hnot⟩⟩
  refine (Finset.card_le_card hcover).trans ?_
  simpa only [Finset.card_range] using
    Finset.card_biUnion_le_card_mul (Finset.range (3*P.k+1)) bad
      ⌈Real.exp (10*(P.k : ℝ)^4)⌉₊
      (fun n _ => (card_badCriticalSize_lt P F G choice pa Q n).le)


/-- Two events that agree on every member `L` of the window `Q ⊆ L ⊆ W` have the same window
probability.  (`zoomProb_mono` asks for the implication at every `L ∈ Gr`, which is too strong
when the event is only controlled inside `W`.) -/
theorem zoomProb_congr_on_window {X : Type*} [AddCommGroup X] [Module F2 X] [Finite X]
    [Module.Finite F2 X] (ell : ℕ) (Q W : Submodule F2 X) {E₁ E₂ : Gr X ell → Prop}
    (h : ∀ L : Gr X ell, Q ≤ (L : Submodule F2 X) → (L : Submodule F2 X) ≤ W → (E₁ L ↔ E₂ L)) :
    zoomProb ell Q W E₁ = zoomProb ell Q W E₂ := by
  classical
  unfold zoomProb
  rw [unifProb_eq_card_div, unifProb_eq_card_div,
    Finset.filter_congr (q := fun L : GrZoom X ell Q W => E₂ L.1)
      fun L _ => h L.1 (mem_grZoom L).1 (mem_grZoom L).2]

/-- **The agreement probability of an ambient functional depends only on its restriction to the
zoom-out `W`.**  This is why Claim 6.62(1) below counts functionals on `W` and not ambient ones:
the ambient count is false.

The set of ambient `f` meeting the threshold is a union of fibres of `f ↦ f|_W`, and each fibre
has `2^{dim 𝒫 − dim W}` elements, where `𝒫 = PacketVec V k t` is the whole ambient space.  In
§6.7's application `W ≤ 𝒱(ℰ)` and `𝒱(ℰ)` already has codimension `t(|𝒱(H,k)|² − 9k²)` in `𝒫`,
so a single admissible `f|_W` (for instance the one coming from a table `F` that answers every
`L` with the restriction of a fixed ambient functional, for which the probability is `1`)
produces doubly-exponentially more ambient witnesses than the bound `exp(105q₀⁷)`. -/
theorem zoomProb_aliceAgrees_congr {H : Hypergraph3 V} {k t : ℕ} (ell : ℕ)
    (F : AliceTable3 H k t) (pa : AlicePacket3 H k t)
    (Q W : Submodule (ZMod 2) (PacketVec V k t))
    (f f' : PacketVec V k t →ₗ[ZMod 2] ZMod 2) (hff : ∀ v ∈ W, f v = f' v) :
    zoomProb ell Q W (AliceAgrees F pa f) = zoomProb ell Q W (AliceAgrees F pa f') := by
  refine zoomProb_congr_on_window ell Q W fun L _ hLW => ?_
  constructor
  · rintro ⟨g, hg, hval⟩
    exact ⟨g, hg, fun v => by rw [hval v, hff _ (hLW v.2)]⟩
  · rintro ⟨g, hg, hval⟩
    exact ⟨g, hg, fun v => by rw [hval v, ← hff _ (hLW v.2)]⟩

/-- **The window-hyperplane bound**, step (i) of Claim 6.62(1).  If `Q ≤ U ≤ W` with
`dim U + 1 = dim W`, `dim Q = q` and `q ≤ ℓ`, a uniformly random member of the window
`{L : Q ⊆ L ⊆ W, dim L = ℓ}` lies inside the hyperplane `U` of `W` with probability at most
`2·2^{-(ℓ-q)}`.

`pow_inv_le_zoomProb_below` (in `Hardness.FourToOne.Inner.Covering`) and
`Grassmann.card_zoom_le_pow_mul_card_zoom_below` are the lower bound on the same ratio; the upper
bound is the Gaussian-binomial estimate `grCard (n-1) m · 2^m ≤ 2 · grCard n m`
(`Grassmann.grCard_hyperplane_le`), transported through `Grassmann.card_zoom_eq_grCard`.  The
absolute factor `2` replaces the exact ratio `(2^{n-m}-1)/(2^n-1)` and makes the bound hold in the
degenerate ranges too, including the empty window, where both sides of `zoomProb`'s defining
ratio are `0`.

Any proper subspace `U < W` can be enlarged to a hyperplane before applying this; the form stated
is the one Claim 6.62 meets, since there `U = ker(g − g') ⊓ W` for `g ≠ g'` on `W`. -/
theorem zoomProb_below_hyperplane_le {X : Type*} [AddCommGroup X] [Module F2 X] [Finite X]
    [Module.Finite F2 X] {ell q : ℕ} {Q U W : Submodule F2 X}
    (hQU : Q ≤ U) (hUW : U ≤ W) (hQ : Module.finrank F2 Q = q) (hq : q ≤ ell)
    (hcodim : Module.finrank F2 U + 1 = Module.finrank F2 W) :
    zoomProb ell Q W (fun L => (L : Submodule F2 X) ≤ U) ≤ 2 / 2 ^ (ell - q) := by
  classical
  have hmem : ∀ L : Gr X ell,
      L ∈ zoom ell Q U ↔ L ∈ zoom ell Q W ∧ (L : Submodule F2 X) ≤ U := by
    intro L
    rw [mem_zoom, mem_zoom]
    exact ⟨fun h => ⟨⟨h.1, le_trans h.2 hUW⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [zoomProb_eq_card_div ell Q W _ (zoom ell Q U) hmem]
  have hqU : q ≤ Module.finrank F2 U := by
    have := Submodule.finrank_mono hQU
    omega
  have hcardU : (zoom ell Q U).card = Grassmann.grCard (Module.finrank F2 U - q) (ell - q) :=
    card_zoom_eq_grCard hQU hQ hq
  have hcardW : (zoom ell Q W).card = Grassmann.grCard (Module.finrank F2 W - q) (ell - q) :=
    card_zoom_eq_grCard (le_trans hQU hUW) hQ hq
  have hshift : Module.finrank F2 U - q = (Module.finrank F2 W - q) - 1 := by omega
  have hkey : Grassmann.grCard (Module.finrank F2 U - q) (ell - q) * 2 ^ (ell - q)
      ≤ 2 * Grassmann.grCard (Module.finrank F2 W - q) (ell - q) := by
    rw [hshift]
    exact grCard_hyperplane_le _ _
  rw [hcardU, hcardW]
  set A : ℕ := Grassmann.grCard (Module.finrank F2 U - q) (ell - q) with hA
  set B : ℕ := Grassmann.grCard (Module.finrank F2 W - q) (ell - q) with hB
  have hpow : (0 : ℝ) < 2 ^ (ell - q) := by positivity
  rcases Nat.eq_zero_or_pos B with hB0 | hBpos
  · have hA0 : A = 0 := by
      have hzero : A * 2 ^ (ell - q) = 0 := by
        rw [hB0] at hkey
        simpa using hkey
      rcases Nat.mul_eq_zero.1 hzero with h | h
      · exact h
      · exact absurd h (by positivity)
    rw [hA0, hB0]
    simp only [Nat.cast_zero, div_zero]
    positivity
  · have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hBpos
    rw [div_le_div_iff₀ hBR hpow]
    have : (A : ℝ) * 2 ^ (ell - q) ≤ 2 * B := by exact_mod_cast hkey
    linarith

/-! ### The counting core of Lemma E.4 — step (ii) of Claim 6.62(1)

A family of subsets of `Ω`, each of density at least `η`, pairwise meeting in density at most
`ε`, satisfies `|T|·η ≤ 1 + |T|²ε/2`.  This is the **second-order Bonferroni bound**; the
first-order one (`|T|η ≤ 1`) is false here because the sets overlap, and Cauchy-Schwarz
in its place would only give `|T| ≤ 2/η²` — too weak for Claim 6.62, which needs `2/η`.

Everything is stated multiplied through by `|Ω|`, so no nonemptiness hypothesis is needed: on an
empty `Ω` both sides are `0`. -/

namespace Bonferroni

variable {ι β : Type*} [DecidableEq ι] [DecidableEq β]

/-- `c − C(c,2) ≤ 1` for every natural `c` — the pointwise form of the Bonferroni bound.  It is an
equality at `c = 1` and `c = 2` and strictly negative from `c = 3` on, which is exactly the slack
that pays for the overlaps. -/
theorem sub_choose_two_le_one (c : ℕ) : (c : ℝ) - ((c : ℝ) ^ 2 - (c : ℝ)) / 2 ≤ 1 := by
  match c with
  | 0 => norm_num
  | 1 => norm_num
  | (n + 2) =>
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast
      nlinarith

/-- The multiplicity of a point: how many members of the family contain it. -/
def mult (A : ι → Finset β) (T : Finset ι) (L : β) : ℕ := (T.filter fun g => L ∈ A g).card

omit [DecidableEq ι] in
theorem mult_eq_sum (A : ι → Finset β) (T : Finset ι) (L : β) :
    ((mult A T L : ℝ)) = ∑ g ∈ T, (if L ∈ A g then (1 : ℝ) else 0) := by
  classical
  rw [mult, ← Finset.sum_boole]

omit [DecidableEq ι] in
/-- First moment: `∑_L mult(L) = ∑_g |A g|`. -/
theorem sum_mult (Ω : Finset β) (A : ι → Finset β) (T : Finset ι)
    (hsub : ∀ g ∈ T, A g ⊆ Ω) :
    ∑ L ∈ Ω, ((mult A T L : ℝ)) = ∑ g ∈ T, ((A g).card : ℝ) := by
  classical
  rw [Finset.sum_congr rfl fun L _ => mult_eq_sum A T L, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hsub g hg)]

omit [DecidableEq ι] in
/-- Second moment: `∑_L mult(L)² = ∑_{(g,g')} |A g ∩ A g'|`. -/
theorem sum_mult_sq (Ω : Finset β) (A : ι → Finset β) (T : Finset ι)
    (hsub : ∀ g ∈ T, A g ⊆ Ω) :
    ∑ L ∈ Ω, ((mult A T L : ℝ)) ^ 2 = ∑ p ∈ T ×ˢ T, ((A p.1 ∩ A p.2).card : ℝ) := by
  classical
  have hL : ∀ L ∈ Ω, ((mult A T L : ℝ)) ^ 2
      = ∑ p ∈ T ×ˢ T, (if L ∈ A p.1 ∧ L ∈ A p.2 then (1 : ℝ) else 0) := by
    intro L _
    rw [mult_eq_sum A T L, sq, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun g' _ => ?_
    by_cases h : L ∈ A g <;> by_cases h' : L ∈ A g' <;> simp [h, h']
  rw [Finset.sum_congr rfl hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp1 : p.1 ∈ T := (Finset.mem_product.1 hp).1
  have hfin : (Ω.filter fun L => L ∈ A p.1 ∧ L ∈ A p.2) = A p.1 ∩ A p.2 := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun h => h.2, fun h => ⟨hsub p.1 hp1 h.1, h⟩⟩
  rw [Finset.sum_boole, hfin]

/-- **The Bonferroni bound.**  `|T| η ≤ 1 + |T|² ε / 2`, multiplied through by `|Ω|`. -/
theorem card_mul_le_of_pairwise_inter (Ω : Finset β) (A : ι → Finset β) (T : Finset ι)
    {η ε : ℝ} (hε : 0 ≤ ε)
    (hsub : ∀ g ∈ T, A g ⊆ Ω)
    (hlow : ∀ g ∈ T, η * (Ω.card : ℝ) ≤ ((A g).card : ℝ))
    (hpair : ∀ g ∈ T, ∀ g' ∈ T, g ≠ g' → ((A g ∩ A g').card : ℝ) ≤ ε * (Ω.card : ℝ)) :
    (T.card : ℝ) * η * (Ω.card : ℝ)
      ≤ (Ω.card : ℝ) + (T.card : ℝ) ^ 2 * ε * (Ω.card : ℝ) / 2 := by
  classical
  have hNnonneg : (0 : ℝ) ≤ (Ω.card : ℝ) := Nat.cast_nonneg _
  have hεN : (0 : ℝ) ≤ ε * (Ω.card : ℝ) := mul_nonneg hε hNnonneg
  -- the Bonferroni sum
  have hmain : (∑ g ∈ T, ((A g).card : ℝ))
      - ((∑ p ∈ T ×ˢ T, ((A p.1 ∩ A p.2).card : ℝ)) - ∑ g ∈ T, ((A g).card : ℝ)) / 2
      ≤ (Ω.card : ℝ) := by
    have hptw : ∑ L ∈ Ω, (((mult A T L : ℝ)) - (((mult A T L : ℝ)) ^ 2 - ((mult A T L : ℝ))) / 2)
        ≤ ∑ _L ∈ Ω, (1 : ℝ) := Finset.sum_le_sum fun L _ => sub_choose_two_le_one _
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hptw
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
      sum_mult Ω A T hsub, sum_mult_sq Ω A T hsub] at hptw
    exact hptw
  -- the first-moment lower bound
  have hDlow : (T.card : ℝ) * η * (Ω.card : ℝ) ≤ ∑ g ∈ T, ((A g).card : ℝ) := by
    have h := Finset.sum_le_sum hlow
    rw [Finset.sum_const, nsmul_eq_mul] at h
    linarith
  -- the second-moment upper bound
  have hSup : (∑ p ∈ T ×ˢ T, ((A p.1 ∩ A p.2).card : ℝ))
      ≤ (∑ g ∈ T, ((A g).card : ℝ)) + (T.card : ℝ) ^ 2 * ε * (Ω.card : ℝ) := by
    have hptw : ∀ p ∈ T ×ˢ T, ((A p.1 ∩ A p.2).card : ℝ)
        ≤ ε * (Ω.card : ℝ)
          + (if p.1 = p.2 then ((A p.1).card : ℝ) - ε * (Ω.card : ℝ) else 0) := by
      intro p hp
      rcases Finset.mem_product.1 hp with ⟨h1, h2⟩
      by_cases hpp : p.1 = p.2
      · have hinter : A p.1 ∩ A p.2 = A p.1 := by rw [← hpp, Finset.inter_self]
        have hite : (if p.1 = p.2 then ((A p.1).card : ℝ) - ε * (Ω.card : ℝ) else 0)
            = ((A p.1).card : ℝ) - ε * (Ω.card : ℝ) := by simp [hpp]
        rw [hinter, hite]
        linarith
      · have hite : (if p.1 = p.2 then ((A p.1).card : ℝ) - ε * (Ω.card : ℝ) else 0) = 0 := by
          simp [hpp]
        rw [hite, add_zero]
        exact hpair _ h1 _ h2 hpp
    refine le_trans (Finset.sum_le_sum hptw) ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_product, nsmul_eq_mul,
      Finset.sum_product]
    have hinner : ∀ g ∈ T,
        (∑ g' ∈ T, (if g = g' then ((A g).card : ℝ) - ε * (Ω.card : ℝ) else 0))
          = ((A g).card : ℝ) - ε * (Ω.card : ℝ) := by
      intro g hg
      rw [Finset.sum_ite_eq T g fun _ => ((A g).card : ℝ) - ε * (Ω.card : ℝ)]
      simp [hg]
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    push_cast
    nlinarith [hεN, Nat.cast_nonneg (α := ℝ) T.card]
  linarith

end Bonferroni

/-- **A functional nonzero somewhere on `W` cuts `W` in a hyperplane.**
`Grassmann.Counting.finrank_ker_add_one` is the same statement for the whole space; this is its
relative form, which is what a window argument needs. -/
theorem finrank_inf_ker_add_one {X : Type*} [AddCommGroup X] [Module F2 X] [Module.Finite F2 X]
    (W : Submodule F2 X) (φ : X →ₗ[F2] F2) (hφ : ∃ v ∈ W, φ v ≠ 0) :
    Module.finrank F2 ↥(W ⊓ LinearMap.ker φ) + 1 = Module.finrank F2 ↥W := by
  classical
  have hψ : φ.domRestrict W ≠ 0 := by
    obtain ⟨v, hv, hne⟩ := hφ
    intro h
    refine hne ?_
    have hval : (φ.domRestrict W) ⟨v, hv⟩ = 0 := by rw [h]; rfl
    simpa using hval
  have hker := Grassmann.Counting.finrank_ker_add_one (V := ↥W) hψ
  have hkerEq : LinearMap.ker (φ.domRestrict W)
      = Submodule.comap W.subtype (LinearMap.ker φ) := by
    ext v
    simp [LinearMap.mem_ker]
  have hmap : Submodule.map W.subtype (LinearMap.ker (φ.domRestrict W))
      = W ⊓ LinearMap.ker φ := by
    rw [hkerEq, Submodule.map_comap_subtype]
  have hrank : Module.finrank F2 ↥(W ⊓ LinearMap.ker φ)
      = Module.finrank F2 ↥(LinearMap.ker (φ.domRestrict W)) := by
    rw [← hmap, Submodule.finrank_map_subtype_eq]
  omega

/-- **Two agreeing functionals agree on the whole of any window member they both explain.**  The
table entry at `L` is a *single* functional, so if `f` and `f'` both agree with it on `L` they
agree with each other there — which pins `L` inside the hyperplane `ker (f − f')`.  This is the
step that makes Claim 6.62's events pairwise almost disjoint. -/
theorem le_ker_sub_of_aliceAgrees {H : Hypergraph3 V} {k t ell : ℕ} {F : AliceTable3 H k t}
    {pa : AlicePacket3 H k t} {f f' : PacketVec V k t →ₗ[ZMod 2] ZMod 2}
    {L : Gr (PacketVec V k t) ell}
    (h : AliceAgrees F pa f L) (h' : AliceAgrees F pa f' L) :
    (L : Submodule F2 (PacketVec V k t)) ≤ LinearMap.ker (f - f') := by
  obtain ⟨g, hg, hgv⟩ := h
  obtain ⟨g', hg', hgv'⟩ := h'
  rw [hg] at hg'
  have hgg : g = g' := Option.some_injective _ hg'
  intro v hv
  have h1 := hgv ⟨v, hv⟩
  have h2 := hgv' ⟨v, hv⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, ← h1, ← h2, hgg]
  simp

/-- **Lemma E.4, counting form.**  If at least `M` functionals on `W` each extend to an ambient
functional agreeing with the table on at least an `η`-fraction of the window `Q ⊆ L ⊆ W` (with
`dim Q ≤ ℓ` and `η > 0`), then `M η ≤ 1 + M² ε / 2`, where `ε = 2·2^{-(ℓ − dim Q)}` is the
window-hyperplane error.

The statement takes any `M` at most the size of the list, so that it can be applied at one
well-chosen `M` when the list is large (as in `card_decodingList_le`).  At `M = 0` it is trivial,
so no nonemptiness hypothesis is needed. -/
theorem bonferroni_of_agreeing {H : Hypergraph3 V} {k t ell : ℕ} (F : AliceTable3 H k t)
    (pa : AlicePacket3 H k t) (W Q : Submodule (ZMod 2) (PacketVec V k t))
    (hq : Module.finrank F2 Q ≤ ell) {η : ℝ} (hη : 0 < η) (M : ℕ)
    (hM : M ≤ Nat.card {g : W →ₗ[ZMod 2] ZMod 2 //
      ∃ f : PacketVec V k t →ₗ[ZMod 2] ZMod 2,
        (∀ v : W, g v = f (v : PacketVec V k t)) ∧
          η ≤ zoomProb ell Q W (AliceAgrees F pa f)}) :
    (M : ℝ) * η ≤ 1 + (M : ℝ) ^ 2 * (2 / 2 ^ (ell - Module.finrank F2 Q)) / 2 := by
  classical
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · norm_num
  set S := {g : W →ₗ[ZMod 2] ZMod 2 //
    ∃ f : PacketVec V k t →ₗ[ZMod 2] ZMod 2,
      (∀ v : W, g v = f (v : PacketVec V k t)) ∧
        η ≤ zoomProb ell Q W (AliceAgrees F pa f)} with hS
  have : Fintype S := Fintype.ofFinite _
  have hMcard : M ≤ (Finset.univ : Finset S).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hM
  obtain ⟨T, -, hTcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset S)) hMcard
  have hex : ∀ g : S, ∃ f : PacketVec V k t →ₗ[ZMod 2] ZMod 2,
      (∀ v : W, (g : W →ₗ[ZMod 2] ZMod 2) v = f (v : PacketVec V k t)) ∧
        η ≤ zoomProb ell Q W (AliceAgrees F pa f) := fun g => g.2
  choose fe hfe1 hfe2 using hex
  set Ω : Finset (Gr (PacketVec V k t) ell) := zoom ell Q W with hΩ
  set A : S → Finset (Gr (PacketVec V k t) ell) :=
    fun g => Ω.filter fun L => AliceAgrees F pa (fe g) L with hA
  have hAsub : ∀ g : S, A g ⊆ Ω := fun g => Finset.filter_subset _ _
  have hzoom : ∀ g : S, zoomProb ell Q W (AliceAgrees F pa (fe g))
      = ((A g).card : ℝ) / (Ω.card : ℝ) := by
    intro g
    refine zoomProb_eq_card_div ell Q W _ (A g) fun L => ?_
    simp [hA, hΩ]
  -- the window is nonempty, since a member of the list has positive agreement on it
  have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨g₀, hg₀⟩ := hTne
  have hΩpos : 0 < (Ω.card : ℝ) := by
    rcases Nat.eq_zero_or_pos Ω.card with h0 | hpos
    · exfalso
      have hA0 : (A g₀).card = 0 :=
        Nat.le_zero.1 (le_trans (Finset.card_le_card (hAsub g₀)) (le_of_eq h0))
      have := hfe2 g₀
      rw [hzoom g₀, hA0, h0] at this
      simp at this
      linarith
    · exact_mod_cast hpos
  -- the density lower bound
  have hlow : ∀ g ∈ T, η * (Ω.card : ℝ) ≤ ((A g).card : ℝ) := by
    intro g _
    have h := hfe2 g
    rw [hzoom g, le_div_iff₀ hΩpos] at h
    exact h
  -- the pairwise upper bound, from the window-hyperplane estimate
  have hpair : ∀ g ∈ T, ∀ g' ∈ T, g ≠ g' →
      ((A g ∩ A g').card : ℝ)
        ≤ (2 / 2 ^ (ell - Module.finrank F2 Q)) * (Ω.card : ℝ) := by
    intro g _ g' _ hne
    rcases Finset.eq_empty_or_nonempty (A g ∩ A g') with hE | ⟨L₀, hL₀⟩
    · rw [hE, Finset.card_empty, Nat.cast_zero]
      positivity
    · have hL₀A : L₀ ∈ A g := (Finset.mem_inter.1 hL₀).1
      have hL₀A' : L₀ ∈ A g' := (Finset.mem_inter.1 hL₀).2
      have hL₀Ω : L₀ ∈ Ω := hAsub g hL₀A
      have hagree : (L₀ : Submodule F2 (PacketVec V k t))
          ≤ LinearMap.ker (fe g - fe g') :=
        le_ker_sub_of_aliceAgrees (Finset.mem_filter.1 hL₀A).2 (Finset.mem_filter.1 hL₀A').2
      have hmemzoom : Q ≤ (L₀ : Submodule F2 (PacketVec V k t))
          ∧ (L₀ : Submodule F2 (PacketVec V k t)) ≤ W := mem_zoom.1 (by rw [hΩ] at hL₀Ω; exact hL₀Ω)
      have hQU : Q ≤ W ⊓ LinearMap.ker (fe g - fe g') :=
        le_inf (le_trans hmemzoom.1 hmemzoom.2) (le_trans hmemzoom.1 hagree)
      have hnz : ∃ v ∈ W, (fe g - fe g') v ≠ 0 := by
        by_contra hcon
        push Not at hcon
        refine hne (Subtype.ext (LinearMap.ext fun v => ?_))
        have hv := hcon (v : PacketVec V k t) v.2
        rw [LinearMap.sub_apply, sub_eq_zero] at hv
        rw [hfe1 g v, hfe1 g' v, hv]
      have hbound := zoomProb_below_hyperplane_le (ell := ell)
        (Q := Q) (U := W ⊓ LinearMap.ker (fe g - fe g')) (W := W) hQU inf_le_left rfl hq
        (finrank_inf_ker_add_one W (fe g - fe g') hnz)
      have hcards : zoomProb ell Q W
          (fun L : Gr (PacketVec V k t) ell =>
            (L : Submodule F2 (PacketVec V k t)) ≤ W ⊓ LinearMap.ker (fe g - fe g'))
          = ((Ω.filter fun L : Gr (PacketVec V k t) ell =>
              (L : Submodule F2 (PacketVec V k t))
                ≤ W ⊓ LinearMap.ker (fe g - fe g')).card : ℝ) / (Ω.card : ℝ) := by
        refine zoomProb_eq_card_div ell Q W _ _ fun L => ?_
        simp [hΩ]
      rw [hcards, div_le_iff₀ hΩpos] at hbound
      refine le_trans ?_ hbound
      have hsub2 : A g ∩ A g' ⊆ Ω.filter fun L : Gr (PacketVec V k t) ell =>
          (L : Submodule F2 (PacketVec V k t)) ≤ W ⊓ LinearMap.ker (fe g - fe g') := by
        intro L hL
        have hLg : L ∈ A g := (Finset.mem_inter.1 hL).1
        have hLg' : L ∈ A g' := (Finset.mem_inter.1 hL).2
        have hLΩ : L ∈ Ω := hAsub g hLg
        refine Finset.mem_filter.2 ⟨hLΩ, le_inf ?_ ?_⟩
        · exact (mem_zoom.1 (by rw [hΩ] at hLΩ; exact hLΩ)).2
        · exact le_ker_sub_of_aliceAgrees (Finset.mem_filter.1 hLg).2 (Finset.mem_filter.1 hLg').2
      exact_mod_cast Finset.card_le_card hsub2
  -- Bonferroni, divided by the window size
  have hbon := Bonferroni.card_mul_le_of_pairwise_inter Ω A T
    (η := η) (ε := 2 / 2 ^ (ell - Module.finrank F2 Q)) (by positivity)
    (fun g _ => hAsub g) hlow hpair
  rw [hTcard] at hbon
  refine le_of_mul_le_mul_right ?_ hΩpos
  calc (M : ℝ) * η * (Ω.card : ℝ) ≤ (Ω.card : ℝ)
        + (M : ℝ) ^ 2 * (2 / 2 ^ (ell - Module.finrank F2 Q)) * (Ω.card : ℝ) / 2 := hbon
    _ = (1 + (M : ℝ) ^ 2 * (2 / 2 ^ (ell - Module.finrank F2 Q)) / 2) * (Ω.card : ℝ) := by ring

/-- **Claim 6.62(1) of TR26-179**, stated in the paper as a corollary of Lemma 3.15 of [DKK⁺25]:
for `q₀ ≥ 1` and `dim Q' ≤ q₀`, the number of functionals on `W` that extend to an ambient
functional agreeing with the table on at least an `exp(-100q₀⁷)`-fraction of the window
`Q' ⊆ L ⊆ W` is at most `exp(105 q₀⁷)`.

The proof is TR26-179's own Lemma E.4 (`m ≤ 2/η`) at `η = exp(-100q₀⁷)`, through
`bonferroni_of_agreeing`, since `2·exp(100q₀⁷) + 2 ≤ exp(105q₀⁷)`.  Claim 6.62(2), the bound
`exp(-20q₀⁷)` on the probability that the test passes with neither endpoint in the list, is not
stated here.

The count is of functionals on `W`.  The corresponding count of ambient functionals is false: by
`zoomProb_aliceAgrees_congr`, the ambient set is a union of fibres of the restriction to `W`, each
of size `2^{codim W}`, and `W` has large codimension in `PacketVec V k t`.

The hypothesis `dim Q' ≤ q₀` makes the window-hyperplane error `2·2^{-(ℓ₁ - dim Q')}` small,
through `Params67.mul_q₀_pow_seven_le_ell₁`.  Neither `Q' ≤ W` nor `ℓ₁ ≤ dim W` is assumed: on a
degenerate window every `zoomProb` is `0`, so no functional reaches the positive threshold and the
list is empty. -/
theorem card_decodingList_le {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    (F : AliceTable3 H P.k P.t) (pa : AlicePacket3 H P.k P.t)
    (W Q' : Submodule (ZMod 2) (PacketVec V P.k P.t))
    (hQ'dim : Module.finrank F2 Q' ≤ P.q₀)
    (hq₀ : 1 ≤ P.q₀) :
    Nat.card {g : W →ₗ[ZMod 2] ZMod 2 //
        ∃ f : PacketVec V P.k P.t →ₗ[ZMod 2] ZMod 2,
          (∀ v : W, g v = f (v : PacketVec V P.k P.t)) ∧
            Real.exp (-100 * (P.q₀ : ℝ) ^ 7)
              ≤ zoomProb P.ell₁ Q' W (AliceAgrees F pa f)}
      ≤ Real.exp (105 * (P.q₀ : ℝ) ^ 7) := by
  -- Suppose the list is larger than claimed, and take a subfamily of size `M` with
  -- `2/η < M < 2/η + 2`.  Distinct functionals on `W` agree only on a proper hyperplane of `W`, so
  -- `bonferroni_of_agreeing` gives `Mη ≤ 1 + M²/2^(ℓ₁ - dim Q')`.  The parameter bounds make the
  -- last term at most `1`, contradicting `Mη > 2`.
  classical
  -- Table 1: `q₀ ≤ q₀⁷ ≤ ℓ₁/1600`, so `dim Q' ≤ ℓ₁`
  have hq₀R : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast hq₀
  have hx1 : (1 : ℝ) ≤ (P.q₀ : ℝ) ^ 7 := one_le_pow₀ hq₀R
  have hq₀le7 : (P.q₀ : ℝ) ≤ (P.q₀ : ℝ) ^ 7 := by
    calc (P.q₀ : ℝ) = (P.q₀ : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (P.q₀ : ℝ) ^ 7 := pow_le_pow_right₀ hq₀R (by norm_num)
  have hell := Params67.mul_q₀_pow_seven_le_ell₁ P
  have hq₀ell : P.q₀ ≤ P.ell₁ := by
    have h : (P.q₀ : ℝ) ≤ (P.ell₁ : ℝ) := by nlinarith
    exact_mod_cast h
  have hqell : Module.finrank F2 Q' ≤ P.ell₁ := le_trans hQ'dim hq₀ell
  set η : ℝ := Real.exp (-100 * (P.q₀ : ℝ) ^ 7) with hηdef
  have hηpos : 0 < η := Real.exp_pos _
  have hηle1 : η ≤ 1 := by
    rw [hηdef]
    exact Real.exp_le_one_iff.2 (by nlinarith)
  have hηeq : η = (Real.exp (100 * (P.q₀ : ℝ) ^ 7))⁻¹ := by
    rw [hηdef, ← Real.exp_neg]
    congr 1
    ring
  refine not_lt.1 fun hcon => ?_
  -- the well-chosen family size
  set M : ℕ := ⌈2 / η⌉₊ + 1 with hMdef
  have hMval : (M : ℝ) = ((⌈2 / η⌉₊ : ℕ) : ℝ) + 1 := by
    simp only [hMdef, Nat.cast_add, Nat.cast_one]
  have hMlow : 2 / η < (M : ℝ) := by
    have := Nat.le_ceil (2 / η)
    rw [hMval]; linarith
  have hMup : (M : ℝ) < 2 / η + 2 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 / η by positivity)
    rw [hMval]; linarith
  have hMη : 2 < (M : ℝ) * η := by
    have h := mul_lt_mul_of_pos_right hMlow hηpos
    rwa [div_mul_cancel₀ _ (ne_of_gt hηpos)] at h
  have h2η : 2 / η = 2 * Real.exp (100 * (P.q₀ : ℝ) ^ 7) := by
    rw [hηeq, div_inv_eq_mul]
  -- `M` is at most the list size (assumed larger than `exp(105 q₀⁷)`), so Lemma E.4 applies
  have hMN : M ≤ Nat.card {g : W →ₗ[ZMod 2] ZMod 2 //
      ∃ f : PacketVec V P.k P.t →ₗ[ZMod 2] ZMod 2,
        (∀ v : W, g v = f (v : PacketVec V P.k P.t)) ∧
          η ≤ zoomProb P.ell₁ Q' W (AliceAgrees F pa f)} := by
    have hkey : 2 * Real.exp (100 * (P.q₀ : ℝ) ^ 7) + 2
        ≤ Real.exp (105 * (P.q₀ : ℝ) ^ 7) := by
      have h5 : (4 : ℝ) ≤ Real.exp (5 * (P.q₀ : ℝ) ^ 7) := by
        have := Real.add_one_le_exp (5 * (P.q₀ : ℝ) ^ 7)
        nlinarith
      have h100 : (1 : ℝ) ≤ Real.exp (100 * (P.q₀ : ℝ) ^ 7) :=
        Real.one_le_exp (by positivity)
      have hsplit : Real.exp (105 * (P.q₀ : ℝ) ^ 7)
          = Real.exp (100 * (P.q₀ : ℝ) ^ 7) * Real.exp (5 * (P.q₀ : ℝ) ^ 7) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hsplit]
      nlinarith
    have hlt : (M : ℝ) < (Nat.card {g : W →ₗ[ZMod 2] ZMod 2 //
        ∃ f : PacketVec V P.k P.t →ₗ[ZMod 2] ZMod 2,
          (∀ v : W, g v = f (v : PacketVec V P.k P.t)) ∧
            η ≤ zoomProb P.ell₁ Q' W (AliceAgrees F pa f)} : ℝ) := by
      calc (M : ℝ) < 2 / η + 2 := hMup
        _ = 2 * Real.exp (100 * (P.q₀ : ℝ) ^ 7) + 2 := by rw [h2η]
        _ ≤ Real.exp (105 * (P.q₀ : ℝ) ^ 7) := hkey
        _ < _ := hcon
    exact_mod_cast le_of_lt hlt
  have hbon := bonferroni_of_agreeing F pa W Q' hqell hηpos M hMN
  -- the window-hyperplane error is negligible against `η²`
  have hnlow : (1599 : ℝ) * (P.q₀ : ℝ) ^ 7
      ≤ ((P.ell₁ - Module.finrank F2 Q' : ℕ) : ℝ) := by
    have hcast : ((P.ell₁ - Module.finrank F2 Q' : ℕ) : ℝ)
        = (P.ell₁ : ℝ) - (Module.finrank F2 Q' : ℝ) := Nat.cast_sub hqell
    have hQ'R : (Module.finrank F2 Q' : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast hQ'dim
    rw [hcast]
    nlinarith
  have hpow : 16 * Real.exp (200 * (P.q₀ : ℝ) ^ 7)
      ≤ (2 : ℝ) ^ (P.ell₁ - Module.finrank F2 Q') := by
    have h2n : ((2 : ℝ) ^ (P.ell₁ - Module.finrank F2 Q'))
        = Real.exp (Real.log 2 * ((P.ell₁ - Module.finrank F2 Q' : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) (P.ell₁ - Module.finrank F2 Q'),
        Real.rpow_def_of_pos (by norm_num)]
    rw [h2n]
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hbig : 200 * (P.q₀ : ℝ) ^ 7 + 908 * (P.q₀ : ℝ) ^ 7
        ≤ Real.log 2 * ((P.ell₁ - Module.finrank F2 Q' : ℕ) : ℝ) := by nlinarith
    have h908 : (16 : ℝ) ≤ Real.exp (908 * (P.q₀ : ℝ) ^ 7) := by
      have := Real.add_one_le_exp (908 * (P.q₀ : ℝ) ^ 7)
      nlinarith
    calc 16 * Real.exp (200 * (P.q₀ : ℝ) ^ 7)
        ≤ Real.exp (908 * (P.q₀ : ℝ) ^ 7) * Real.exp (200 * (P.q₀ : ℝ) ^ 7) := by
          nlinarith [Real.exp_pos (200 * (P.q₀ : ℝ) ^ 7)]
      _ = Real.exp (200 * (P.q₀ : ℝ) ^ 7 + 908 * (P.q₀ : ℝ) ^ 7) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ _ := Real.exp_le_exp.2 hbig
  -- and therefore the quadratic term of Bonferroni is below `1`
  have hηη : η * η = (Real.exp (200 * (P.q₀ : ℝ) ^ 7))⁻¹ := by
    rw [hηdef, ← Real.exp_add, ← Real.exp_neg]
    congr 1
    ring
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ (P.ell₁ - Module.finrank F2 Q') := by positivity
  have hpowne : ((2 : ℝ) ^ (P.ell₁ - Module.finrank F2 Q')) ≠ 0 := ne_of_gt hpowpos
  have hMsq : (M : ℝ) ^ 2 * (2 / 2 ^ (P.ell₁ - Module.finrank F2 Q')) / 2 ≤ 1 := by
    have hM4 : (M : ℝ) ≤ 4 / η := by
      have h2le : (2 : ℝ) ≤ 2 / η := by
        rw [le_div_iff₀ hηpos]; nlinarith
      have hlt : (M : ℝ) < 2 / η + 2 / η := by linarith
      calc (M : ℝ) ≤ 2 / η + 2 / η := le_of_lt hlt
        _ = 4 / η := by ring
    have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
    have hsq : (M : ℝ) * (M : ℝ) ≤ (4 / η) * (4 / η) := mul_self_le_mul_self hMnn hM4
    have hval : (4 / η) * (4 / η) = 16 * Real.exp (200 * (P.q₀ : ℝ) ^ 7) := by
      rw [div_mul_div_comm, hηη, div_inv_eq_mul]
      norm_num
    have hM2 : (M : ℝ) ^ 2 ≤ 16 * Real.exp (200 * (P.q₀ : ℝ) ^ 7) := by
      rw [sq]
      rw [hval] at hsq
      exact hsq
    have hrw : (M : ℝ) ^ 2 * (2 / 2 ^ (P.ell₁ - Module.finrank F2 Q')) / 2
        = (M : ℝ) ^ 2 / 2 ^ (P.ell₁ - Module.finrank F2 Q') := by
      field_simp
    rw [hrw, div_le_one hpowpos]
    exact le_trans hM2 hpow
  linarith

/-! ## Claim 6.58 and the folded index

Claim 6.58's three events are, in order:
1. Alice's uniform draw from `LIST^τ⃗_{Q'}` hits a pair dominating Bob's `(f_B, W_B)`; this is the
   only use of the list-size bound (Lemma 3.6);
2. Alice's random extension of `f_A` is SNR-satisfying: `prob_uniform_extension_legal_ge` gives
   probability `2^{-2q₀}` once an SNR-satisfying extension is known to exist, and that existence
   is `exists_snr_extension_of_mem_LIST` below;
3. Alice's and Bob's extensions agree on `𝒱(ℰ')`, with probability `2^{-q₀}` (elementary).
-/

/-! ### The strict threshold, from Table 1

`foldedAgreement_gt_implies_legalExtension` needs the strict inequality `2^{-(ℓ₁-q₀)} < τ_i`,
while `Occurring` supplies only `τ_i ≤ zoomProb …`.  The strict inequality follows from Table 1
(Condition 3.9) as stated: `two_pow_sub_inv_lt_τ`.  This section also compares Lemma 6.48's bound
`4^{-ℓ₁²}` with the thresholds `exp(-q₀⁴)` of Definition 6.49 and `τ_i` of Table 1. -/


/-- Table 1 gives `C q₀^C ≤ ℓ₁`, from `C·log₂(1/τ₀) ≤ ℓ₁` and `τ₀ ≤ exp(-q₀^C)`.  This is
sharper than `C_mul_q₀_le_ell₁` (`C q₀ ≤ ℓ₁`), which is too weak for
`two_rpow_neg_ell₁_sq_lt_exp_neg_q₀_pow_four`. -/
theorem C_mul_q₀_rpow_le_ell₁ {C : ℝ} (P : Condition39 C) :
    C * (P.q₀ : ℝ) ^ C ≤ (P.ell₁ : ℝ) := by
  have hCpos : 0 < C := P.C_pos
  have hq₀1 : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast P.q₀_pos
  have hτ0pos : 0 < P.τ 0 := P.τ_pos 0 (by omega)
  have hτ0 : P.τ 0 ≤ Real.exp (-((P.q₀ : ℝ) ^ C)) :=
    le_trans (P.τ_zero_le (le_refl (2 * P.q₀))) P.τ_top_le
  have hpownn : (0 : ℝ) ≤ (P.q₀ : ℝ) ^ C := Real.rpow_nonneg (by linarith) C
  have hlog : (P.q₀ : ℝ) ^ C ≤ Real.log (1 / P.τ 0) := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log hτ0pos hτ0
    rw [Real.log_exp] at this
    linarith
  have hlogb : (P.q₀ : ℝ) ^ C ≤ Real.logb 2 (1 / P.τ 0) := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
    nlinarith [Real.log_two_lt_d9]
  calc C * (P.q₀ : ℝ) ^ C ≤ C * Real.logb 2 (1 / P.τ 0) := by nlinarith
    _ ≤ (P.ell₁ : ℝ) := P.ell₁_ge

/-- `2^{-ℓ₁²} < exp(-q₀⁴)`, since Table 1 forces `ℓ₁ ≥ C q₀^C ≥ 40 q₀²`.

So multiplying the window mass `2^{-ℓ₁²}` into the agreement probability gives a bound weaker
than Definition 6.49's threshold `exp(-q₀⁴)`.  Definition 6.49's probability is conditioned on
`L ⊆ W`, so the window mass is divided out instead (`dinCond_chain`); `WindowMass` then appears
as the denominator that controls the amplification of Definition 6.43's smoothness error. -/
theorem two_rpow_neg_ell₁_sq_lt_exp_neg_q₀_pow_four {C : ℝ} (P : Condition39 C) :
    (2 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) < Real.exp (-((P.q₀ : ℝ) ^ 4)) := by
  have hq₀1 : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast P.q₀_pos
  have hC : (40 : ℝ) ≤ C := P.hC
  have hsq : (P.q₀ : ℝ) ^ (2 : ℕ) ≤ (P.q₀ : ℝ) ^ C := by
    rw [show ((P.q₀ : ℝ) ^ (2 : ℕ)) = (P.q₀ : ℝ) ^ ((2 : ℕ) : ℝ) from
      (Real.rpow_natCast _ 2).symm]
    exact Real.rpow_le_rpow_of_exponent_le hq₀1 (by push_cast; linarith)
  have hmain := C_mul_q₀_rpow_le_ell₁ P
  have hq₀sq : (1 : ℝ) ≤ (P.q₀ : ℝ) ^ (2 : ℕ) := by nlinarith
  have hell : 40 * (P.q₀ : ℝ) ^ (2 : ℕ) ≤ (P.ell₁ : ℝ) := by nlinarith
  have hlog2 : (0.6931471803 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le
  have hkey : (P.q₀ : ℝ) ^ 4 < (P.ell₁ : ℝ) ^ 2 * Real.log 2 := by
    have h4 : (P.q₀ : ℝ) ^ 4 = ((P.q₀ : ℝ) ^ (2 : ℕ)) ^ 2 := by ring
    have hsq2 : (40 * (P.q₀ : ℝ) ^ (2 : ℕ)) ^ 2 ≤ (P.ell₁ : ℝ) ^ 2 := by nlinarith
    nlinarith
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine Real.exp_lt_exp.2 ?_
  nlinarith

/-- `4^{-ℓ₁²} < exp(-q₀⁴)`: Lemma 6.48's lower bound `4^{-ℓ₁²}` on the answerable mass lies below
Definition 6.49's threshold `exp(-q₀⁴)`.  It follows from
`two_rpow_neg_ell₁_sq_lt_exp_neg_q₀_pow_four`.

This explains why `AnswerableAliceNoZoom` is not derived from Lemma 6.48 by summing
Definition 6.47's per-`Q` guarantees over a family `S` of answerable `Q` sharing one `(W, f)`.
Such a sum gives

  `P[Agr(f) | ℰ,𝒰, L ⊆ W] ≥ P[Q ∈ S | ℰ,𝒰, L ⊆ W] · exp(-q₀³)/2`,

with the answerable mass as a factor, and Lemma 6.48 bounds that mass only by `4^{-ℓ₁²}`.
Conditioning on `L ⊆ W` does not help: the window mass `P[L ⊆ W | ℰ,𝒰,Q]` is nearly independent
of `Q` (`two_pow_inv_le_zoomProb_le_window`, up to Definition 6.43's error), so
`P[S | ℰ,𝒰, L ⊆ W] ≈ P[S | ℰ,𝒰]`.  The loss occurs even if every answerable `Q` shares a single
`(W, f)`, so bounding the number of candidate `W` (the sunflower lemmas
`Hardness.FourToOne.Sunflower.exists_sunflower` and `exists_sunflower_of_codim_le`) does not
remove it.  Only the displayed inequality `4^{-ℓ₁²} < exp(-q₀⁴)` is proved here; the rest of this
paragraph is an informal argument about that derivation, not about `AnswerableAliceNoZoom`
itself. -/
theorem four_rpow_neg_sq_lt_exp_neg_q₀_pow_four {C : ℝ} (P : Condition39 C) :
    (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) < Real.exp (-((P.q₀ : ℝ) ^ 4)) := by
  refine lt_of_le_of_lt ?_ (two_rpow_neg_ell₁_sq_lt_exp_neg_q₀_pow_four P)
  have hx : (0 : ℝ) ≤ (P.ell₁ : ℝ) ^ 2 := sq_nonneg _
  have h4 : (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) = (2 : ℝ) ^ (-2 * (P.ell₁ : ℝ) ^ 2) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  rw [h4]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)


/-- `4^{-ℓ₁²} < τ_i` for every `i ≤ 2q₀`: Lemma 6.48's bound `4^{-ℓ₁²}` lies below every
list-decoding threshold of Table 1.  The row `ell₁_ge` reads `C·log₂(1/τ₀) ≤ ℓ₁`, so
`τ₀ ≥ 2^{-ℓ₁/C}`, and `ℓ₁/C < 2ℓ₁²`.

Consequently Definition 6.49's threshold `exp(-q₀⁴)` cannot be lowered to `4^{-ℓ₁²}`, even though
Equation (6.23) needs only `exp(-7ℓ₁²)` and `ℓ₁ ≥ 1600 q₀⁷`.  That threshold is an agreement
probability on a window, and it propagates (through Proposition 6.53, Definition 6.52's
`exp(-q₀⁵)` and the good tuples of §6.5 at `exp(-q₀⁶)`) to the `Occurring` threshold `τ_i` of
`LIST_{Q'}^{τ⃗}` in Definition 6.55 and §6.6.  A threshold `τ₀ ≈ 4^{-ℓ₁²}` would require
`2Cℓ₁² ≤ ℓ₁`, which fails for `ℓ₁ ≥ 1`.  In this section a mass over tuples may be as small as
`exp(-7ℓ₁²)`, while an agreement threshold is at least `2^{-ℓ₁/C}`. -/
theorem four_rpow_neg_sq_lt_τ {C : ℝ} (P : Condition39 C) {i : ℕ} (hi : i ≤ 2 * P.q₀) :
    (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) < P.τ i := by
  refine lt_of_lt_of_le ?_ (P.τ_zero_le hi)
  have hCpos : 0 < C := P.C_pos
  have hτ0pos : 0 < P.τ 0 := P.τ_pos 0 (by omega)
  have hell₁ : (1 : ℝ) ≤ (P.ell₁ : ℝ) := by exact_mod_cast P.ell₁_pos
  have h1 : Real.logb 2 (1 / P.τ 0) ≤ (P.ell₁ : ℝ) / C := by
    rw [le_div_iff₀ hCpos]
    linarith [P.ell₁_ge]
  have h2 : (P.ell₁ : ℝ) / C < 2 * (P.ell₁ : ℝ) ^ 2 := by
    rw [div_lt_iff₀ hCpos]
    nlinarith [P.hC]
  have hkey : 1 / P.τ 0 < (2 : ℝ) ^ (2 * (P.ell₁ : ℝ) ^ 2) :=
    (Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)).1 (lt_of_le_of_lt h1 h2)
  have h4 : (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) = ((2 : ℝ) ^ (2 * (P.ell₁ : ℝ) ^ 2))⁻¹ := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  rw [h4, inv_lt_comm₀ (Real.rpow_pos_of_pos (by norm_num) _) hτ0pos]
  simpa using hkey

/-- **The strict threshold.**  `2^{-(ℓ₁-q₀)} < τ_i` for every `i ≤ 2q₀`, since Table 1 gives
`log₂(1/τ₀) ≤ ℓ₁/C < ℓ₁ - q₀`. -/
theorem two_pow_sub_inv_lt_τ {C : ℝ} (P : Condition39 C) {i : ℕ} (hi : i ≤ 2 * P.q₀) :
    ((2 : ℝ) ^ (P.ell₁ - P.q₀))⁻¹ < P.τ i := by
  refine lt_of_lt_of_le ?_ (P.τ_zero_le hi)
  have hCpos : 0 < C := P.C_pos
  have hτ0pos : 0 < P.τ 0 := P.τ_pos 0 (by omega)
  have hq₀le : P.q₀ ≤ P.ell₁ := q₀_le_ell₁ P
  have hell₁pos : (0 : ℝ) < (P.ell₁ : ℝ) := by exact_mod_cast P.ell₁_pos
  have h1 : Real.logb 2 (1 / P.τ 0) ≤ (P.ell₁ : ℝ) / C := by
    rw [le_div_iff₀ hCpos]
    linarith [P.ell₁_ge]
  have h2 : (P.ell₁ : ℝ) / C < (P.ell₁ : ℝ) - (P.q₀ : ℝ) := by
    have hq := C_mul_q₀_le_ell₁ P
    rw [div_lt_iff₀ hCpos]
    nlinarith [P.hC]
  have hlt : Real.logb 2 (1 / P.τ 0) < (P.ell₁ : ℝ) - (P.q₀ : ℝ) := lt_of_le_of_lt h1 h2
  have hcast : ((2 : ℝ) ^ (P.ell₁ - P.q₀)) = (2 : ℝ) ^ ((P.ell₁ : ℝ) - (P.q₀ : ℝ)) := by
    rw [← Real.rpow_natCast (2 : ℝ) (P.ell₁ - P.q₀), Nat.cast_sub hq₀le]
  rw [hcast]
  have hkey : 1 / P.τ 0 < (2 : ℝ) ^ ((P.ell₁ : ℝ) - (P.q₀ : ℝ)) :=
    (Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)).1 hlt
  rw [inv_lt_comm₀ (Real.rpow_pos_of_pos (by norm_num) _) hτ0pos]
  simpa using hkey

/-- Lemma 6.25's `hs : 2ℓ ≤ s` at `ℓ = ℓ₁`, from Table 1's `s = 3ℓ₁`. -/
theorem two_mul_ell₁_le_s {C : ℝ} (P : Condition39 C) : 2 * P.ell₁ ≤ P.s := by
  rw [P.s_eq]; omega


/-! ### Proposition 6.23's error term

`tv_condProb_sigmaAdv_le` bounds the cost of comparing the raw and saturated distributions by
`∑_{c∈J} 2^{-|E'_c|/2}`, an error that does not vanish.  Under Proposition 6.23's own hypothesis
`2^{ℓ+2}s ≤ |E'_c|` (at `ℓ = 2ℓ₁`) each term is at most half of `4^{-ℓ₁²}`, so no further
parameter condition is needed. -/

/-- The `ℕ`-arithmetic behind `two_rpow_neg_card_le`: `4ℓ₁² + 2 ≤ 2^{2ℓ₁+2}·s` at `s = 3ℓ₁`.
`2ℓ₁ < 2^{2ℓ₁}` gives `2^{2ℓ₁+2} > 8ℓ₁`, hence the right side exceeds `24ℓ₁²`. -/
theorem four_mul_sq_add_two_le {C : ℝ} (P : Condition39 C) :
    4 * P.ell₁ ^ 2 + 2 ≤ 2 ^ (2 * P.ell₁ + 2) * P.s := by
  have hℓ : 1 ≤ P.ell₁ := P.ell₁_pos
  have hpow : 2 * P.ell₁ < 2 ^ (2 * P.ell₁) := Nat.lt_two_pow_self
  have hs : P.s = 3 * P.ell₁ := P.s_eq
  have hexp : 2 ^ (2 * P.ell₁ + 2) = 4 * 2 ^ (2 * P.ell₁) := by
    rw [pow_add]; ring
  rw [hexp, hs]
  nlinarith [hpow, hℓ]

/-- `2^{-m/2} ≤ 4^{-ℓ₁²}/2` whenever `2^{2ℓ₁+2}·s ≤ m`.  With `m = |E'_c|` this bounds
Proposition 6.23's per-block error `2^{-|E'_c|/2}` by half of Lemma 6.48's `4^{-ℓ₁²}`, under that
proposition's size hypothesis at `ℓ = 2ℓ₁`; a single critical index (`J = critOne c`) therefore
costs at most half of `4^{-ℓ₁²}`.

The size hypothesis holds on the whole support, not only with high probability: `thinSet` keeps,
from each of the `E.numTriples` disjoint triples (`Tripled.vert_injective`), either the whole
triple or one vertex, so `|E'_c| ≥ numTriples = k` (`numTriples_le_card_thinSet`).  The condition
then reduces to `2^{2ℓ₁+2}·3ℓ₁ ≤ k`, which follows from Table 1 (`k ≥ ε^{-C} exp(exp(ℓ₂))` with
`ℓ₂ ≥ C q₂² ≥ C³ℓ₁⁴`). -/
theorem two_rpow_neg_card_le {C : ℝ} (P : Condition39 C) {m : ℕ}
    (hm : 2 ^ (2 * P.ell₁ + 2) * P.s ≤ m) :
    (2 : ℝ) ^ (-(m : ℝ) / 2) ≤ (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) / 2 := by
  have hnat : 4 * P.ell₁ ^ 2 + 2 ≤ m := le_trans (four_mul_sq_add_two_le P) hm
  have hcast : (4 : ℝ) * (P.ell₁ : ℝ) ^ 2 + 2 ≤ (m : ℝ) := by exact_mod_cast hnat
  have h4 : (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) = (2 : ℝ) ^ (-2 * (P.ell₁ : ℝ) ^ 2) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hhalf : (2 : ℝ) ^ (-2 * (P.ell₁ : ℝ) ^ 2) / 2
      = (2 : ℝ) ^ (-2 * (P.ell₁ : ℝ) ^ 2 - 1) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]
  rw [h4, hhalf]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  linarith

/-- `two_pow_sub_inv_lt_τ` at the explicit parameters `condition39Witness` of Condition 3.9
(where `q₀ = 40`). -/
theorem two_pow_sub_inv_lt_τ_witness {i : ℕ} (hi : i ≤ 2 * condition39Witness.q₀) :
    ((2 : ℝ) ^ (condition39Witness.ell₁ - condition39Witness.q₀))⁻¹
      < condition39Witness.τ i :=
  two_pow_sub_inv_lt_τ condition39Witness hi

/-- Let `R` be a row refining Alice's folded row (each entry `nil` or equal to
`foldedAliceRow P.ell₁ F pa`), and suppose every non-`nil` entry of `F` is the restriction of a
functional that is SNR-satisfying on `𝒩(ℰ,𝒰)`.  If `R` agrees with the pair `p = (W, g)` on more
than a `2^{-(ℓ₁-q₀)}` fraction of the window `Q' ⊆ L ⊆ W`, where `Q' ≤ W`, `dim Q' ≤ q₀` and
`ℓ₁ ≤ dim W`, then `g` extends to an ambient functional that is SNR-satisfying on `𝒩(ℰ,𝒰)`.
The proof applies `foldedAgreement_gt_implies_legalExtension` with labels indexed by
`L + 𝒩(ℰ,𝒰)`. -/
theorem exists_snr_extension_of_agreement {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (F : AliceTable3 H P.k P.t) (pa : AlicePacket3 H P.k P.t)
    (R : PartialAssignment (PacketVec V P.k P.t) P.ell₁)
    (hR : ∀ L : Gr (PacketVec V P.k P.t) P.ell₁,
      R L = none ∨ R L = foldedAliceRow P.ell₁ F pa L)
    (Q' : Submodule (ZMod 2) (PacketVec V P.k P.t))
    (p : Pair (PacketVec V P.k P.t))
    (hQW : Q' ≤ p.W) (hQ : Module.finrank (ZMod 2) Q' ≤ P.q₀)
    (hellW : P.ell₁ ≤ Module.finrank (ZMod 2) p.W)
    (hgt : ((2 : ℝ) ^ (P.ell₁-P.q₀))⁻¹ <
      zoomProb P.ell₁ Q' p.W (AgreesWithPair R p))
    (hF : ∀ y : AliceQ3 H P.k P.t, F y ≠ none →
      ∃ b : PacketVec V P.k P.t,
        SNRSatisfying (packetOf y.1 y.2.1)
          ((funOfCoeff b).domRestrict (packetOf y.1 y.2.1).packetN) ∧
        F y = some ((funOfCoeff b).domRestrict y.2.2)) :
    ∃ f : PacketVec V P.k P.t →ₗ[ZMod 2] ZMod 2,
      (∀ (v : PacketVec V P.k P.t) (hv : v ∈ p.W), f v = p.g ⟨v, hv⟩) ∧
      SNRSatisfying (packetOf pa.1 pa.2) (f.domRestrict (packetOf pa.1 pa.2).packetN) := by
  classical
  set N : Submodule (ZMod 2) (PacketVec V P.k P.t) := (packetOf pa.1 pa.2).packetN with hN
  set K : Set (↥N →ₗ[ZMod 2] ZMod 2) :=
    {a | SNRSatisfying (packetOf pa.1 pa.2) a} with hK
  -- the label: the SNR-satisfying witness `hF` supplies at the folded question `(ℰ, 𝒰, T)`
  set lab : Submodule (ZMod 2) (PacketVec V P.k P.t) →
      (PacketVec V P.k P.t →ₗ[ZMod 2] ZMod 2) := fun T =>
    if h : F (pa.1, pa.2, T) ≠ none then funOfCoeff (hF _ h).choose else 0 with hlabdef
  set Ev : Submodule (ZMod 2) (PacketVec V P.k P.t) → Prop := fun T =>
    ∃ h : Module.finrank (ZMod 2) T = P.ell₁, AgreesWithPair R p ⟨T, h⟩ with hEvdef
  set f : PacketVec V P.k P.t →ₗ[ZMod 2] ZMod 2 := extendFun p.g with hf
  -- whatever `hF` chose at `T` is legal, and is pinned on `T` by any other such witness
  have hlabK : ∀ T : Submodule (ZMod 2) (PacketVec V P.k P.t),
      F (pa.1, pa.2, T) ≠ none → (lab T).domRestrict N ∈ K := by
    intro T hne
    have hlv : lab T = funOfCoeff (hF _ hne).choose := dite_eq_left hne
    rw [hlv]
    exact (hF _ hne).choose_spec.1
  have hlabval : ∀ (T : Submodule (ZMod 2) (PacketVec V P.k P.t)) (c : PacketVec V P.k P.t),
      F (pa.1, pa.2, T) = some ((funOfCoeff c).domRestrict T) →
      ∀ v ∈ T, lab T v = funOfCoeff c v := by
    intro T c hTc v hvT
    have hne : F (pa.1, pa.2, T) ≠ none := by rw [hTc]; exact Option.some_ne_none _
    have hlv : lab T = funOfCoeff (hF _ hne).choose := dite_eq_left hne
    have heq := hTc.symm.trans (hF _ hne).choose_spec.2
    have hres := congrArg (fun φ : ↥T →ₗ[ZMod 2] ZMod 2 => φ ⟨v, hvT⟩) (Option.some.inj heq)
    rw [hlv]
    simpa using hres.symm
  -- unfolding the row at an `Ev`-window
  have hrow : ∀ (L : Submodule (ZMod 2) (PacketVec V P.k P.t)), Ev L →
      ∃ b : PacketVec V P.k P.t,
        F (pa.1, pa.2, L ⊔ N) = some ((funOfCoeff b).domRestrict (L ⊔ N)) ∧
        ∀ v ∈ L, funOfCoeff b v = f v := by
    intro L hEvL
    obtain ⟨hLdim', hLW, hsome⟩ := hEvL
    -- masking may only abstain; where it does not, the row is Alice's
    rcases hR ⟨L, hLdim'⟩ with hnone | heq
    · rw [hnone] at hsome
      simp at hsome
    rw [heq] at hsome
    simp only [foldedAliceRow, foldedAliceSubRow, foldedAliceQ] at hsome
    have hne : F (pa.1, pa.2, L ⊔ N) ≠ none := by
      intro hnone
      rw [hnone] at hsome
      simp at hsome
    obtain ⟨b, hbSNR, hbeq⟩ := hF _ hne
    refine ⟨b, hbeq, ?_⟩
    intro v hv
    rw [hbeq] at hsome
    simp only [Option.map_some, Option.some.injEq] at hsome
    have hres := congrArg (fun φ : ↥L →ₗ[ZMod 2] ZMod 2 => φ ⟨v, hv⟩) hsome
    simp only [resLE, LinearMap.comp_apply, LinearMap.domRestrict_apply] at hres
    have hres' : (funOfCoeff b) v = p.g ⟨v, hLW hv⟩ := hres
    rw [hres', hf]
    exact (extendFun_apply p.g ⟨v, hLW hv⟩).symm
  -- the label hypothesis of `foldedAgreement_gt_implies_legalExtension`, on `Ev`-windows
  have hlab : ∀ L : Submodule (ZMod 2) (PacketVec V P.k P.t),
      Module.finrank (ZMod 2) L = P.ell₁ → Q' ≤ L → L ≤ p.W → Ev L →
      (lab (N ⊔ L)).domRestrict N ∈ K := by
    intro L _ _ _ hEvL
    obtain ⟨b, hbeq, -⟩ := hrow L hEvL
    refine hlabK _ ?_
    rw [sup_comm N L, hbeq]
    exact Option.some_ne_none _
  -- on `Ev`-windows the label agrees with `f` on `L`
  have hEvlab : ∀ L : Submodule (ZMod 2) (PacketVec V P.k P.t),
      Module.finrank (ZMod 2) L = P.ell₁ → Q' ≤ L → L ≤ p.W → Ev L →
      ∀ v ∈ L, lab (N ⊔ L) v = f v := by
    intro L _ _ _ hEvL v hv
    obtain ⟨b, hbeq, hval⟩ := hrow L hEvL
    rw [sup_comm N L]
    rw [hlabval (L ⊔ N) b hbeq v (Submodule.mem_sup_left hv)]
    exact hval v hv
  have hactual : ((2 : ℝ)^(P.ell₁-Module.finrank (ZMod 2) Q'))⁻¹ ≤
      ((2 : ℝ)^(P.ell₁-P.q₀))⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le
      (by positivity : 0 < (2 : ℝ)^(P.ell₁-P.q₀))
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le_sub_left hQ P.ell₁))
  have hEvcongr : (fun L : Gr (PacketVec V P.k P.t) P.ell₁ =>
      Ev (L : Submodule (ZMod 2) (PacketVec V P.k P.t))) = AgreesWithPair R p := by
    funext L
    refine propext ⟨fun h => ?_,fun h => ⟨L.2,?_⟩⟩
    · obtain ⟨h',hh⟩ := h
      rwa [show (⟨(L : Submodule (ZMod 2) (PacketVec V P.k P.t)),h'⟩ :
        Gr (PacketVec V P.k P.t) P.ell₁) = L from Subtype.ext rfl] at hh
    · exact h
  have hgtActual : ((2 : ℝ)^(P.ell₁-Module.finrank (ZMod 2) Q'))⁻¹ <
      zoomProb P.ell₁ Q' p.W (fun L => Ev (L : Submodule (ZMod 2) (PacketVec V P.k P.t))) := by
    rw [hEvcongr]
    exact hactual.trans_lt hgt
  obtain ⟨ftilde, hftW, hftK⟩ :=
    foldedAgreement_gt_implies_legalExtension (N := N) (W := p.W) (Q := Q') hQW rfl
      (hQ.trans (q₀_le_ell₁ P)) hellW K lab f Ev hlab hEvlab hgtActual
  refine ⟨ftilde, fun v hv => ?_, hftK⟩
  rw [hftW v hv, hf]
  exact extendFun_apply p.g ⟨v, hv⟩

/-- **The existence half of Claim 6.58's second event.**  For every pair `p` in the `LIST` of a
row `R` refining Alice's folded row (with `Q' ≤ W`, `dim Q' = q₀` and `ℓ₁ ≤ dim W`), the
functional `f_A = p.g` extends to an ambient functional that is SNR-satisfying on `𝒩(ℰ,𝒰)`,
provided every non-`nil` entry of `F` is the restriction of an SNR-satisfying functional (`hF`).

Alice's question carries `L + 𝒩(ℰ,𝒰)`, and `foldedAliceRow` is Notation 6.35's derived object
`F̃[ℰ,𝒰,L+𝒩(ℰ,𝒰)]|_L`.  So `hF` says that each non-`nil` entry is the restriction to
`L + 𝒩(ℰ,𝒰)` of an SNR-satisfying `b`, which is the label hypothesis of
`foldedAgreement_gt_implies_legalExtension` with labels indexed by `N ⊔ L`.  The counterexample
`not_foldedExtension_of_unfolded_label` concerns labels indexed by `L` alone, and does not apply.
The strict threshold that theorem needs is `two_pow_sub_inv_lt_τ`.

`R` is any partial assignment refining Alice's row: at each window it either abstains or agrees
with `foldedAliceRow`, as a `nil`-mask produces, so §6.5 can prune at row level.  The table `F`
in `hF` is unaffected by masking, and `R` enters only through `hp` and the agreement event, where
masking only removes windows.  Taking `R = foldedAliceRow P.ell₁ F pa` gives
`exists_snr_extension_of_mem_LIST_foldedAliceRow`. -/
theorem exists_snr_extension_of_mem_LIST {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (F : AliceTable3 H P.k P.t) (pa : AlicePacket3 H P.k P.t)
    (R : PartialAssignment (PacketVec V P.k P.t) P.ell₁)
    (hR : ∀ L : Gr (PacketVec V P.k P.t) P.ell₁,
      R L = none ∨ R L = foldedAliceRow P.ell₁ F pa L)
    (Q' : Submodule (ZMod 2) (PacketVec V P.k P.t))
    (p : Pair (PacketVec V P.k P.t))
    (hQW : Q' ≤ p.W) (hQ : Module.finrank (ZMod 2) Q' = P.q₀)
    (hellW : P.ell₁ ≤ Module.finrank (ZMod 2) p.W)
    (hp : p ∈ LIST P.ell₁ (2 * P.q₀) P.τ Q' R)
    (hF : ∀ y : AliceQ3 H P.k P.t, F y ≠ none →
      ∃ b : PacketVec V P.k P.t,
        SNRSatisfying (packetOf y.1 y.2.1)
          ((funOfCoeff b).domRestrict (packetOf y.1 y.2.1).packetN) ∧
        F y = some ((funOfCoeff b).domRestrict y.2.2)) :
    ∃ f : PacketVec V P.k P.t →ₗ[ZMod 2] ZMod 2,
      (∀ (v : PacketVec V P.k P.t) (hv : v ∈ p.W), f v = p.g ⟨v, hv⟩) ∧
      SNRSatisfying (packetOf pa.1 pa.2) (f.domRestrict (packetOf pa.1 pa.2).packetN) := by
  have hgt : ((2 : ℝ)^(P.ell₁-P.q₀))⁻¹ <
      zoomProb P.ell₁ Q' p.W (AgreesWithPair R p) :=
    (two_pow_sub_inv_lt_τ P (codim_le_of_mem_LIST hp)).trans_le (occurring_of_mem_LIST hp).2
  exact exists_snr_extension_of_agreement P F pa R hR Q' p hQW hQ.le hellW hgt hF

/-- The form of `exists_snr_extension_of_mem_LIST` for Alice's intrinsic row.  Suppose `F` refines
the row table of `foldedF` (each entry `nil` or equal to `rowTable foldedF`), every non-`nil` entry
of `foldedF` is the restriction of a functional SNR-satisfying on `𝒩(ℰ,𝒰)`, and `dim Q' ≤ q₀`
with `Q' ≤ alicePacketSpace pa`.  Then every pair `p` in the `LIST` of `aliceIntrinsicRow`
(a pair on a subspace of Alice's packet space, zoomed modulo `Q'`) has `p.g` extending to an
ambient functional that is SNR-satisfying on `𝒩(ℰ,𝒰)`. -/
theorem exists_snr_extension_of_intrinsic_LIST {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (F foldedF : AliceTable3 H P.k P.t) (pa : AlicePacket3 H P.k P.t)
    (hRef : ∀ y, F y = none ∨ F y = rowTable foldedF y)
    (Q' : Submodule (ZMod 2) (PacketVec V P.k P.t))
    (hQA : Q' ≤ alicePacketSpace pa) (hQ : Module.finrank (ZMod 2) Q' ≤ P.q₀)
    (p : Pair (alicePacketSpace pa))
    (hp : p ∈ LIST P.ell₁ (2*P.q₀) P.τ
      (Submodule.comap (alicePacketSpace pa).subtype Q') (aliceIntrinsicRow P.ell₁ F pa))
    (hF : ∀ y : AliceQ3 H P.k P.t, foldedF y ≠ none →
      ∃ b : PacketVec V P.k P.t,
        SNRSatisfying (packetOf y.1 y.2.1)
          ((funOfCoeff b).domRestrict (packetOf y.1 y.2.1).packetN) ∧
        foldedF y = some ((funOfCoeff b).domRestrict y.2.2)) :
    ∃ f : PacketVec V P.k P.t →ₗ[ZMod 2] ZMod 2,
      (∀ x : p.W, f ((x : alicePacketSpace pa) : PacketVec V P.k P.t) = p.g x) ∧
      SNRSatisfying (packetOf pa.1 pa.2) (f.domRestrict (packetOf pa.1 pa.2).packetN) := by
  classical
  let A := alicePacketSpace pa
  let W := liftSub A p.W
  obtain ⟨gA,hgA⟩ := LinearMap.exists_extend p.g
  obtain ⟨f,hf⟩ := LinearMap.exists_extend gA
  have hWA : W ≤ A := by
    rintro x ⟨y,hy,rfl⟩
    exact y.property
  have hcomap : Submodule.comap A.subtype W = p.W :=
    Submodule.comap_map_eq_of_injective A.injective_subtype p.W
  have hpG : globalRes (f.comp A.subtype) p.W = p.g := by
    ext x
    have hv := LinearMap.congr_fun hf (x : A)
    exact hv.trans (LinearMap.congr_fun hgA x)
  let pA : Pair (PacketVec V P.k P.t) := ⟨W,f.domRestrict W⟩
  have hprob := aliceIntrinsicRow_agrees_prob (ell := P.ell₁) F pa Q' W hQA hWA f
  dsimp only at hprob
  rw [hcomap,hpG] at hprob
  have hocc := occurring_of_mem_LIST hp
  have hpos := (P.τ_pos (submoduleCodim p.W) hocc.1).trans_le hocc.2
  obtain ⟨L⟩ := nonempty_grZoom_of_zoomProb_pos hpos
  have hQW : Q' ≤ W := by
    have hmap := Submodule.map_mono (f := A.subtype) ((mem_grZoom L).1.trans (mem_grZoom L).2)
    rwa [Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])] at hmap
  have hellW : P.ell₁ ≤ Module.finrank (ZMod 2) W := by
    change P.ell₁ ≤ Module.finrank (ZMod 2) (Submodule.map A.subtype p.W)
    rw [Submodule.finrank_map_subtype_eq]
    rw [← L.1.2]
    exact Submodule.finrank_mono (mem_grZoom L).2
  have hconv : zoomProb P.ell₁ Q' W (AgreesWithPair (aliceRow P.ell₁ F pa) pA) =
      zoomProb P.ell₁ Q' W (AliceAgrees F pa f) := by
    apply zoomProb_congr_on_window
    intro L hQL hLW
    constructor
    · rintro ⟨h,hrow⟩
      exact ⟨_,hrow,fun _ => rfl⟩
    · rintro ⟨g,hrow,hval⟩
      refine ⟨hLW,?_⟩
      rw [hrow]
      congr 1
      ext x
      exact hval x
  have hgt : ((2 : ℝ)^(P.ell₁-P.q₀))⁻¹ <
      zoomProb P.ell₁ Q' W (AgreesWithPair (aliceRow P.ell₁ F pa) pA) := by
    rw [hconv,← hprob]
    exact (two_pow_sub_inv_lt_τ P hocc.1).trans_le hocc.2
  have hR (L) : aliceRow P.ell₁ F pa L = none ∨
      aliceRow P.ell₁ F pa L = foldedAliceRow P.ell₁ foldedF pa L :=
    hRef (pa.1,pa.2,(L : Submodule (ZMod 2) (PacketVec V P.k P.t)))
  obtain ⟨ft,hft,hlegal⟩ := exists_snr_extension_of_agreement P foldedF pa
    (aliceRow P.ell₁ F pa) hR Q' pA hQW hQ hellW hgt hF
  refine ⟨ft,?_,hlegal⟩
  intro x
  have hx : ((x : A) : PacketVec V P.k P.t) ∈ W := ⟨(x : A),x.property,rfl⟩
  exact (hft _ hx).trans (LinearMap.congr_fun hpG x)

/-- **Claim 6.58's second event.**  Let `F` be a table whose non-`nil` entries are the restrictions
of the strategy's folded answers `σ.2 (foldAlice y)`, each SNR-satisfying on `𝒩(ℰ,𝒰)` (the form of
Alice's rows given by `exists_pruned_tables`).  For every pair `p` in the `LIST` of Alice's
intrinsic row (with `Q' ≤ alicePacketSpace pa` and `dim Q' ≤ q₀`), at least a `2^{-2q₀}` fraction
of the extensions of `p.g` to Alice's packet space are SNR-satisfying.  There are
`2^{codim W} ≤ 2^{2q₀}` extensions, and `exists_snr_extension_of_intrinsic_LIST` supplies one
SNR-satisfying extension. -/
theorem prob_pruned_intrinsic_extension_snr_ge {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (σ : Strategy (BobQ3 V P.k P.t) (AliceQ3 H P.k P.t)
      (PacketVec V P.k P.t) (PacketVec V P.k P.t))
    (F : AliceTable3 H P.k P.t) (pa : AlicePacket3 H P.k P.t)
    (hrows : ∀ y, F y ≠ none →
      SNRSatisfying (packetOf y.1 y.2.1)
        ((funOfCoeff (σ.2 (foldAlice y))).domRestrict (packetOf y.1 y.2.1).packetN) ∧
      F y = some ((funOfCoeff (σ.2 (foldAlice y))).domRestrict y.2.2))
    (Q' : Submodule (ZMod 2) (PacketVec V P.k P.t))
    (hQA : Q' ≤ alicePacketSpace pa) (hQ : Module.finrank (ZMod 2) Q' ≤ P.q₀)
    (p : Pair (alicePacketSpace pa))
    (hp : p ∈ LIST P.ell₁ (2*P.q₀) P.τ
      (Submodule.comap (alicePacketSpace pa).subtype Q') (aliceIntrinsicRow P.ell₁ F pa))
:
    let A := alicePacketSpace pa
    let incl : (packetOf pa.1 pa.2).packetN →ₗ[ZMod 2] A :=
      Submodule.inclusion (packetOf pa.1 pa.2).packetN_le_packetSpace
    ((2 : ℝ)^(2*P.q₀))⁻¹ ≤
      (Nat.card {g : A →ₗ[ZMod 2] ZMod 2 //
        (∀ x : p.W, g (x : A) = p.g x) ∧ SNRSatisfying (packetOf pa.1 pa.2) (g.comp incl)} : ℝ) /
      (Nat.card {g : A →ₗ[ZMod 2] ZMod 2 // ∀ x : p.W, g (x : A) = p.g x} : ℝ) := by
  classical
  dsimp only
  let A := alicePacketSpace pa
  let incl : (packetOf pa.1 pa.2).packetN →ₗ[ZMod 2] A :=
    Submodule.inclusion (packetOf pa.1 pa.2).packetN_le_packetSpace
  let foldedF : AliceTable3 H P.k P.t := fun y =>
    if SNRSatisfying (packetOf y.1 y.2.1)
        ((funOfCoeff (σ.2 y)).domRestrict (packetOf y.1 y.2.1).packetN)
    then some ((funOfCoeff (σ.2 y)).domRestrict y.2.2) else none
  have hF (y : AliceQ3 H P.k P.t) (hy : foldedF y ≠ none) :
      ∃ b : PacketVec V P.k P.t,
        SNRSatisfying (packetOf y.1 y.2.1)
          ((funOfCoeff b).domRestrict (packetOf y.1 y.2.1).packetN) ∧
        foldedF y = some ((funOfCoeff b).domRestrict y.2.2) := by
    dsimp only [foldedF] at hy ⊢
    split_ifs with h
    · exact ⟨σ.2 y,h,rfl⟩
    · exact (hy (ite_eq_right h)).elim
  have hRef (y : AliceQ3 H P.k P.t) : F y = none ∨ F y = rowTable foldedF y := by
    by_cases hy : F y = none
    · exact Or.inl hy
    right
    have hh := hrows y hy
    rw [hh.2]
    change some ((funOfCoeff (σ.2 (foldAlice y))).domRestrict y.2.2) =
      (if SNRSatisfying (packetOf y.1 y.2.1)
          ((funOfCoeff (σ.2 (foldAlice y))).domRestrict (packetOf y.1 y.2.1).packetN)
        then some ((funOfCoeff (σ.2 (foldAlice y))).domRestrict (foldAlice y).2.2)
        else none).map (resLE (le_foldedAliceQ (alicePacket3 y) y.2.2))
    rw [ite_eq_left hh.1]
    rfl
  obtain ⟨ft,hft,hlegal⟩ := exists_snr_extension_of_intrinsic_LIST P F foldedF pa
    hRef Q' hQA hQ p hp hF
  let fA := ft.comp A.subtype
  have hfA (x : p.W) : fA (x : A) = p.g x := hft x
  have hne : Nonempty {g : A →ₗ[ZMod 2] ZMod 2 //
      (∀ x : p.W, g (x : A) = p.g x) ∧ SNRSatisfying (packetOf pa.1 pa.2) (g.comp incl)} :=
    ⟨⟨fA,hfA,by exact hlegal⟩⟩
  have hnum : 1 ≤ Nat.card {g : A →ₗ[ZMod 2] ZMod 2 //
      (∀ x : p.W, g (x : A) = p.g x) ∧ SNRSatisfying (packetOf pa.1 pa.2) (g.comp incl)} :=
    Nat.card_pos
  have htypes : {g : A →ₗ[ZMod 2] ZMod 2 // ∀ x : p.W, g (x : A) = p.g x} =
      {g : A →ₗ[ZMod 2] ZMod 2 // ∀ v ∈ p.W, g v = fA v} := by
    congr 1
    funext g
    apply propext
    constructor
    · intro hg v hv
      exact (hg ⟨v,hv⟩).trans (hfA ⟨v,hv⟩).symm
    · intro hg x
      exact (hg x x.property).trans (hfA x)
  have hden : Nat.card {g : A →ₗ[ZMod 2] ZMod 2 // ∀ x : p.W, g (x : A) = p.g x} =
      2^submoduleCodim p.W := by
    rw [htypes,natCard_extensions p.W fA]
    rfl
  have hdenle : Nat.card {g : A →ₗ[ZMod 2] ZMod 2 // ∀ x : p.W, g (x : A) = p.g x} ≤
      2^(2*P.q₀) := by
    rw [hden]
    exact Nat.pow_le_pow_right (by norm_num) (codim_le_of_mem_LIST hp)
  have hdenpos : (0 : ℝ) <
      (Nat.card {g : A →ₗ[ZMod 2] ZMod 2 // ∀ x : p.W, g (x : A) = p.g x} : ℝ) := by
    rw [hden]
    positivity
  rw [le_div_iff₀ hdenpos,inv_mul_eq_div,div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ)^(2*P.q₀))]
  have hnumR : (1 : ℝ) ≤ (Nat.card {g : A →ₗ[ZMod 2] ZMod 2 //
      (∀ x : p.W, g (x : A) = p.g x) ∧ SNRSatisfying (packetOf pa.1 pa.2) (g.comp incl)} : ℝ) := by
    exact_mod_cast hnum
  have hdenR : (Nat.card {g : A →ₗ[ZMod 2] ZMod 2 // ∀ x : p.W, g (x : A) = p.g x} : ℝ) ≤
      (2 : ℝ)^(2*P.q₀) := by exact_mod_cast hdenle
  nlinarith only [hnumR,hdenR,show (0 : ℝ) < (2 : ℝ)^(2*P.q₀) by positivity]

/-- `exists_snr_extension_of_mem_LIST` at Alice's own row `R = foldedAliceRow P.ell₁ F pa`. -/
theorem exists_snr_extension_of_mem_LIST_foldedAliceRow {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (F : AliceTable3 H P.k P.t) (pa : AlicePacket3 H P.k P.t)
    (Q' : Submodule (ZMod 2) (PacketVec V P.k P.t))
    (p : Pair (PacketVec V P.k P.t))
    (hQW : Q' ≤ p.W) (hQ : Module.finrank (ZMod 2) Q' = P.q₀)
    (hellW : P.ell₁ ≤ Module.finrank (ZMod 2) p.W)
    (hp : p ∈ LIST P.ell₁ (2 * P.q₀) P.τ Q' (foldedAliceRow P.ell₁ F pa))
    (hF : ∀ y : AliceQ3 H P.k P.t, F y ≠ none →
      ∃ b : PacketVec V P.k P.t,
        SNRSatisfying (packetOf y.1 y.2.1)
          ((funOfCoeff b).domRestrict (packetOf y.1 y.2.1).packetN) ∧
        F y = some ((funOfCoeff b).domRestrict y.2.2)) :
    ∃ f : PacketVec V P.k P.t →ₗ[ZMod 2] ZMod 2,
      (∀ (v : PacketVec V P.k P.t) (hv : v ∈ p.W), f v = p.g ⟨v, hv⟩) ∧
      SNRSatisfying (packetOf pa.1 pa.2) (f.domRestrict (packetOf pa.1 pa.2).packetN) :=
  exists_snr_extension_of_mem_LIST P F pa (foldedAliceRow P.ell₁ F pa) (fun _ => Or.inr rfl) Q' p
    hQW hQ hellW hp hF

/-- **The version of `foldedAgreement_gt_implies_legalExtension` with labels indexed by `L` alone is
false.**  There are a space, subspaces `N` and `W`, a functional `ν` on `N` and a functional `f`
such that: some `ell`-dimensional `L ≤ W` meets `N` trivially; every such `L` carries a functional
`a` with `a|_N = ν` and `a|_L = f|_L`; and no functional `f̃` has both `f̃|_W = f` and
`f̃|_N = ν`.

The window is restricted to `L` with `Disjoint L N`, and the first clause exhibits such an `L`.
Without the disjointness condition the statement would hold only with an empty window: if
`W ⊓ N ≠ ⊥` (which the third clause forces, since otherwise `f` and `ν` are compatible), some
window member lies inside `N`, and on it `a|_N = ν` and `a|_L = f|_L` contradict each other.
In §6.5, `N = 𝒩(ℰ,𝒰)` has dimension about `t(k+ℓ₂²)` inside `dim 𝒱(ℰ) = 9k²t`, so `L ⊓ N = ⊥` for
all but a `2^{-Ω(k²t)}` fraction of the window.  Hence an `L`-indexed strategy can meet the
hypothesis on almost the whole window while no global `f̃` exists. -/
theorem not_foldedExtension_of_unfolded_label :
    ∃ (n ell : ℕ) (N W : Submodule F2 (Fin n → F2)) (ν : N →ₗ[F2] F2)
      (f : (Fin n → F2) →ₗ[F2] F2),
      (∃ L : Submodule F2 (Fin n → F2),
          Module.finrank F2 L = ell ∧ L ≤ W ∧ Disjoint L N) ∧
      (∀ L : Submodule F2 (Fin n → F2), Module.finrank F2 L = ell → L ≤ W → Disjoint L N →
        ∃ a : (Fin n → F2) →ₗ[F2] F2,
          (∀ v : N, a (v : Fin n → F2) = ν v) ∧ (∀ v : L, a (v : Fin n → F2) = f v)) ∧
      ¬ ∃ ftilde : (Fin n → F2) →ₗ[F2] F2,
          (∀ v ∈ W, ftilde v = f v) ∧ (∀ v : N, ftilde (v : Fin n → F2) = ν v) := by
  classical
  -- `n = 2`, `N = {v | v 1 = 0}` (the `e₀`-line), `W = ⊤`, `ν = 0`, `f` the `0`-th coordinate
  refine ⟨2, 1, LinearMap.ker (LinearMap.proj (R := F2) (φ := fun _ : Fin 2 => F2) 1), ⊤, 0,
    LinearMap.proj (R := F2) (φ := fun _ : Fin 2 => F2) 0, ?_, ?_, ?_⟩
  · -- the window is nonempty: the `e₁`-line
    refine ⟨F2 ∙ (Pi.single (1 : Fin 2) (1 : F2)), ?_, le_top, ?_⟩
    · exact finrank_span_singleton (by
        intro h
        have := congrFun h (1 : Fin 2)
        simp at this)
    · refine Submodule.disjoint_def.2 fun x hx hxN => ?_
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      have hc : c = 0 := by
        have := LinearMap.mem_ker.1 hxN
        simpa [Pi.single_apply] using this
      simp [hc]
  · -- every window member carries a label
    intro L hL _ hdis
    obtain ⟨x, hx0, hxspan⟩ := finrank_eq_one_iff'.1 hL
    have hxN : (x : Fin 2 → F2) 1 ≠ 0 := by
      intro h
      exact hx0 (Subtype.ext (Submodule.disjoint_def.1 hdis _ x.2 (LinearMap.mem_ker.2 (by
        simpa using h))))
    have hx1 : (x : Fin 2 → F2) 1 = 1 := by
      revert hxN
      generalize ((x : Fin 2 → F2) 1) = c
      revert c
      decide
    refine ⟨((x : Fin 2 → F2) 0) • LinearMap.proj (R := F2) (φ := fun _ : Fin 2 => F2) 1,
      fun v => ?_, fun w => ?_⟩
    · have hv : (v : Fin 2 → F2) 1 = 0 := LinearMap.mem_ker.1 v.2
      simp
    · obtain ⟨c, hc⟩ := hxspan w
      have hw : (w : Fin 2 → F2) = c • (x : Fin 2 → F2) := by
        rw [← hc]; rfl
      simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, hw, Pi.smul_apply,
        hx1, mul_one]
      ring
  · -- no global extension
    rintro ⟨ft, hW, hN⟩
    have hmem : (Pi.single (0 : Fin 2) (1 : F2))
        ∈ LinearMap.ker (LinearMap.proj (R := F2) (φ := fun _ : Fin 2 => F2) 1) := by
      refine LinearMap.mem_ker.2 ?_
      simp
    have h0 := hN ⟨_, hmem⟩
    have h1 := hW (Pi.single (0 : Fin 2) (1 : F2)) Submodule.mem_top
    rw [h1] at h0
    simp at h0

/-! ## The list-decoding bound §6.5 uses

The statements §6.5 needs are in `Hardness.FourToOne.Prelim.ListDecoding`:

* `Hardness.FourToOne.card_LIST_le'`: Lemma 3.6 weakened to what §6.5 uses (partial `nil`-valued
  tables, zoom-in modulo `Q`, the fixed recursion `τ_i = 10⁻⁹τ_{i+1}¹²` of [DKK⁺25], and the
  largeness conditions of [DKK⁺25]), proved from `Hardness.FourToOne.exists_nilPadding_small_excess`
  and `Hardness.FourToOne.card_twoThresholdLIST_le`.
* `Hardness.FourToOne.card_LIST_le_exp` / `le_exp_of_listBound` / `exp_neg_le_one_div`: the
  paper's own shape, which Claim 6.58's first event uses
  (`1/|LIST^τ⃗_{Q'}(F[ℰ,𝒰,·])| ≥ exp(-C(2q₀)²ℓ₁)`).
* `Hardness.FourToOne.finite_LIST`, `exists_maximal_of_occurring`, `nonempty_LIST_of_occurring`:
  Alice's uniform draw from `LIST` needs only that the list is a nonempty finite set.

Two remarks on the shape of these statements:

1. `UniqueGames.DKKMS.card_qList_le` is already the bound relative to `Q`, with the exact `2^q`
   factor, so nothing has to be transported to a complement of `Q`.
2. A single threshold vector does not suffice for the padding.  `nil`-padding preserves
   occurrence exactly but costs an additive `ε` when excluding a strict extension, so one
   replacement vector `τ*` would have to satisfy both `τ*_i ≤ τ_i` and `τ*_j ≥ τ_j + ε`, which no
   `ε > 0` allows.  This is why `UniqueGames.DKKMS.false_of_large_list_sharp` takes `τocc` and
   `τmax` as independent arguments, and why the statement used is the two-threshold
   `Hardness.FourToOne.card_twoThresholdLIST_le`, with the padding
   `Hardness.FourToOne.exists_nilPadding_small_excess`.

The padding uses only half of the margin (`2ε ≤ listMargin C w`), because the `Q`-erasure inside
`UniqueGames.DKKMS.card_qList_le_of_le_one` already uses `2/(ℓ-q)` of it and the two costs
add. -/

end

end Hardness.FourToOne.Inner
