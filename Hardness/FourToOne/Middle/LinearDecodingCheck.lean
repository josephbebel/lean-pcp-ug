import Hardness.FourToOne.Middle.LinearDecoding
import Hardness.FourToOne.Inner.Soundness

/-!
# Theorem 3.2 against Definition 6.47

`Hardness.FourToOne.theorem_3_2_answerable_at` states Theorem 3.2 of TR26-179 ("On the Hardness of
4-to-1 Games with Perfect Completeness") in the vocabulary that Lemma 6.48 (in
`Hardness.FourToOne.Inner.Soundness`) uses. This module shows that this vocabulary is
Definition 6.47's: `AnswerableAt` agrees with `AnswerableAlice`, and `GrAgrees` with
`AliceAgrees`, once the packet's row `fun L => F (ℰ, 𝒰, L)` is read as an `L*`-valued table.
Both identifications hold by `Iff.rfl`. The last two theorems instantiate Theorem 3.2 at
Definition 6.47, in existential form and at the constant `C = 513`.

The module imports both `Hardness.FourToOne.Middle.LinearDecoding` and
`Hardness.FourToOne.Inner.Soundness`, so it cannot be part of either.
-/

noncomputable section

namespace Hardness.FourToOne.Inner

open FourToOne FourToOne.Outer UniqueGames.DKKMS

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The row of an Alice table at a fixed packet `p = (ℰ, 𝒰)`, `L ↦ F[ℰ, 𝒰, L]`, as an `L*`-valued
table (Notation 6.35). -/
def aliceSubTable {H : Hypergraph3 V} {k t : ℕ} (F : AliceTable3 H k t)
    (p : AlicePacket3 H k t) : SubTable (Fin t × VertexIndex V k × VertexIndex V k) :=
  fun L => F (p.1, p.2, L)

/-- `AliceAgrees` is `GrAgrees` of the packet's row, definitionally. -/
theorem aliceAgrees_eq_grAgrees {H : Hypergraph3 V} {k t ell : ℕ}
    (F : AliceTable3 H k t) (p : AlicePacket3 H k t)
    (f : PacketVec V k t →ₗ[ZMod 2] ZMod 2) (L : Gr (PacketVec V k t) ell) :
    AliceAgrees F p f L ↔ GrAgrees (aliceSubTable F p) f L :=
  Iff.rfl

/-- `AnswerableAlice` (Definition 6.47) is `AnswerableAt` at the zoom-out space `𝒱(ℰ)` and the
threshold `exp(-q₀³)`, definitionally.

So `Hardness.FourToOne.theorem_3_2_answerable` applies directly in Lemma 6.48: it supplies a
`2^{-q-ℓ²}` lower bound on `finsetProb (grOf 𝒱(ℰ) q) (AnswerableAt …)`, and by this theorem that
predicate is `fun Q => AnswerableAlice ℓ q F p Q`.  Lemma 6.48 still has to pass from that uniform
`Gr(𝒱(ℰ), q)` measure to `dinCond`, which is a fact about `D_in^+`. -/
theorem answerableAlice_eq_answerableAt {H : Hypergraph3 V} {k t ell q : ℕ}
    (F : AliceTable3 H k t) (p : AlicePacket3 H k t)
    (Q : Submodule (ZMod 2) (PacketVec V k t)) :
    AnswerableAlice ell q F p Q ↔
      AnswerableAt ell q (Real.exp (-((q : ℝ) ^ 3))) (alicePacketSpace p)
        (aliceSubTable F p) Q :=
  Iff.rfl

/-- Theorem 3.2 for Definition 6.47: there is `C > 0` such that, whenever
`exp(-q³) ≤ 2^{-Cq²}`, `q + ℓ ≤ dim 𝒱(ℰ)`, `q + 1 ≤ ℓ` and the packet's row passes the restricted
equality test on a `2^{5-q}` fraction of the Grassmann edges of `Gr(𝒱(ℰ), ℓ)`, at least a
`2^{-q-ℓ²}` fraction of the zoom-ins `Q ∈ Gr(𝒱(ℰ), q)` satisfy `AnswerableAlice`.

This is all that Theorem 3.2 contributes to Lemma 6.48.  The rest of Lemma 6.48 is (i) Lemma 6.46,
which gives the edge-agreement hypothesis, and (ii) the passage from this uniform `Gr(𝒱(ℰ), q)`
measure to `dinCond`; both are facts about `D_in^+`, not about Appendix D.

`theorem_3_2_answerable_at.{u}` is universe-polymorphic in the index type `ι`, so it
instantiates at `V`'s universe. -/
theorem exists_prob_answerableAlice_ge.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [LinearOrder V] {H : Hypergraph3 V}
      {k t : ℕ} (ell q : ℕ) (F : AliceTable3 H k t) (p : AlicePacket3 H k t),
      q + ell ≤ Module.finrank (ZMod 2) (alicePacketSpace p) → q + 1 ≤ ell →
      Real.exp (-((q : ℝ) ^ 3)) ≤ (2 : ℝ) ^ (-C * (q : ℝ) ^ 2) →
      (2 : ℝ) ^ ((5 : ℝ) - (q : ℝ))
        ≤ finsetProb (grEdgeOf (alicePacketSpace p) ell) (SubEdgeAgrees (aliceSubTable F p)) →
      (2 : ℝ) ^ (-(q : ℝ) - (ell : ℝ) ^ 2)
        ≤ finsetProb (grOf (alicePacketSpace p) q) (AnswerableAlice ell q F p) := by
  refine ⟨513, by norm_num, ?_⟩
  intro V _ _ H k t ell q F p hn hq hη hagr
  exact theorem_3_2_answerable_at.{u} (alicePacketSpace p) ell q (Real.exp (-((q : ℝ) ^ 3)))
    (aliceSubTable F p) hn hq hη hagr

/-- Theorem 3.2 for Definition 6.47 at the constant `C = 513`.  Definition 6.47's threshold
`exp(-q₀³)` lies below Theorem 3.2's `2^{-513 q₀²}` as soon as `q₀ ≥ 356` (because
`513·log 2 < 355.59`), so the side condition becomes the numeric hypothesis `356 ≤ q`, which
Condition 3.9 can be checked against directly.

The constant is explicit for this reason: with `∃ C₃₂` the side condition could not be stated
where it is discharged, since `C₃₂` is absolute and fixed before Condition 3.9 chooses `q₀`. -/
theorem prob_answerableAlice_ge_513.{u} {V : Type u} [Fintype V] [LinearOrder V]
    {H : Hypergraph3 V} {k t : ℕ} (ell q : ℕ)
    (F : AliceTable3 H k t) (p : AlicePacket3 H k t)
    (hn : q + ell ≤ Module.finrank (ZMod 2) (alicePacketSpace p)) (hq : q + 1 ≤ ell)
    (hq356 : 356 ≤ q)
    (hagr : (2 : ℝ) ^ ((5 : ℝ) - (q : ℝ))
        ≤ finsetProb (grEdgeOf (alicePacketSpace p) ell) (SubEdgeAgrees (aliceSubTable F p))) :
    (2 : ℝ) ^ (-(q : ℝ) - (ell : ℝ) ^ 2)
      ≤ finsetProb (grOf (alicePacketSpace p) q) (AnswerableAlice ell q F p) :=
  theorem_3_2_answerable_at.{u} (alicePacketSpace p) ell q (Real.exp (-((q : ℝ) ^ 3)))
    (aliceSubTable F p) hn hq (exp_neg_cube_le_two_rpow_513 hq356) hagr

end Hardness.FourToOne.Inner

end
