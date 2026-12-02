import PCP.MRLowDegree.SpacePoint.DinurComposition.Verifier
import PCP.Composition.Soundness

/-!
# Soundness of the verifier composed with the subspace-vs-point test

`dinurComposedVerifier_soundness` derives `W.Soundness ε` from
`V.CompletenessOne` and `V.Soundness ε`, where `W` is the six-query verifier of
`PCP.MRLowDegree.SpacePoint.DinurComposition.Verifier`.

For any table `T`, `compDecodedProof` reads its point-oracle entries at the
fixed grid addresses and decodes them into a `V`-proof table `π_T`.  This table
does not depend on the random string and requires no low-degree or consistency
property of `T`.  Since `W.acceptLocal` checks `V.acceptLocal` on these
reads, `W.accepts φ T (r,R0,R1)` implies `V.accepts φ π_T r` for every sample.
Averaging gives the same soundness error `ε`.

The subspace-vs-point consistency tests only shrink the acceptance event.  A single
subspace-vs-point test need not detect a failure of the encoded constraints, but the composed
verifier also runs the statement-dependent check `V.acceptLocal`, so the soundness proof uses
neither list decoding nor a union bound over candidate tables.

This verifier gives no succinct proof representation and no alphabet reduction: its table
stores values at every ambient point and every subspace/point pair, and the query count grows
from two to six while the soundness error stays `ε`.

`dinurComposedVerifier_hasValidProof_of_verifier` turns a completeness
witness for `V` into one for `W`.  `dinurComposedVerifier_soundness_familyVerifier` specializes
the result to Dinur's constraint-graph verifier family.
-/

namespace PCP.MRLowDegree
section
open Probability PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller

noncomputable section

section Soundness

variable {p : ℕ} [Fact p.Prime] [Fintype (ZMod p)]
variable {F : Type*} [Field F] [Algebra (ZMod p) F] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {Stmt Rand : Type*} [Fintype Rand] {proofSize answerBits : ℕ}

/-- The `V`-proof table read off a `W`-proof table `T`: the point-oracle (`compB`) entries of
`T` at `V`'s `proofSize` designated grid points (via the embedding `compE` used by the
encoding), decoded back to `V`'s alphabet.  It is defined for every `T`, with no consistency or
low-degree assumption. -/
def compDecodedProof (m : ℕ) (H : Finset (ZMod p)) (hgrid : proofSize ≤ H.card ^ m)
    (T : PCP.QueryProof (dinurCompProofSize p F m) (dinurCompAnswerBits F)) :
    PCP.QueryProof proofSize answerBits :=
  fun k =>
    decodeFieldSymbol (p := p) answerBits F
      (PCP.Dinur.ConstraintGraph.decodeSymbol
        (T ((dinurCompAddrEquiv p F m) (Sum.inl (fun j =>
          algebraMap (ZMod p) F ((compE H m hgrid k : Fin m → H) j : ZMod p))))))

/-- `compDecodedProof`, evaluated at a `V`-query position `V.query φ r i`, is the entry of the
point oracle at the address that `W` reads directly for that slot; both sides unfold to the
same expression. -/
theorem compDecodedProof_query_eq
    (V : PCP.QueryPCPVerifier Stmt proofSize answerBits 2 Rand) (m : ℕ) (H : Finset (ZMod p))
    (hgrid : proofSize ≤ H.card ^ m)
    (T : PCP.QueryProof (dinurCompProofSize p F m) (dinurCompAnswerBits F))
    (φ : Stmt) (r : Rand) (i : Fin 2) :
    compDecodedProof (p := p) (F := F) (answerBits := answerBits) m H hgrid T (V.query φ r i) =
      decodeFieldSymbol (p := p) answerBits F
        (PCP.Dinur.ConstraintGraph.decodeSymbol (T (dinurCompBAddr p F V m H hgrid φ r i))) := by
  unfold compDecodedProof dinurCompBAddr
  rfl

/-- **Acceptance by `W` implies acceptance by `V` of the decoded table, for every random
string.**  The first conjunct of `W.acceptLocal` is
`V.acceptLocal φ r (V.localView φ (compDecodedProof ... T) r)`. -/
theorem dinurComposedVerifier_accepts_imp_verifier_accepts
    (V : PCP.QueryPCPVerifier Stmt proofSize answerBits 2 Rand) (m d0 : ℕ)
    (H : Finset (ZMod p)) (hgrid : proofSize ≤ H.card ^ m) (hd0 : m * (H.card - 1) ≤ d0)
    (hp : 2 ^ answerBits ≤ p) (φ : Stmt)
    (T : PCP.QueryProof (dinurCompProofSize p F m) (dinurCompAnswerBits F))
    (r : Rand) (R0 R1 : ManifoldLDTNonzeroSample (ZMod p) F m) :
    (dinurComposedVerifier p F V m d0 H hgrid hd0 hp).accepts φ T (r, R0, R1) →
      V.accepts φ (compDecodedProof (p := p) (F := F) m H hgrid T) r := by
  intro haccept
  have haccept' :
      V.acceptLocal φ r (fun i : Fin 2 => if i = 0 then
          decodeFieldSymbol (p := p) answerBits F
            (PCP.Dinur.ConstraintGraph.decodeSymbol (T (dinurCompBAddr p F V m H hgrid φ r 0)))
        else
          decodeFieldSymbol (p := p) answerBits F
            (PCP.Dinur.ConstraintGraph.decodeSymbol (T (dinurCompBAddr p F V m H hgrid φ r 1)))) :=
    haccept.1
  show V.acceptLocal φ r (V.localView φ (compDecodedProof (p := p) (F := F) m H hgrid T) r)
  have hview :
      V.localView φ (compDecodedProof (p := p) (F := F) m H hgrid T) r
        = (fun i : Fin 2 => if i = 0 then
            decodeFieldSymbol (p := p) answerBits F
              (PCP.Dinur.ConstraintGraph.decodeSymbol (T (dinurCompBAddr p F V m H hgrid φ r 0)))
          else
            decodeFieldSymbol (p := p) answerBits F
              (PCP.Dinur.ConstraintGraph.decodeSymbol (T (dinurCompBAddr p F V m H hgrid φ r 1)))) := by
    funext i
    fin_cases i <;>
      simp [PCP.QueryPCPVerifier.localView, compDecodedProof_query_eq V m H hgrid T φ r]
  rw [hview]
  exact haccept'

omit [Fintype (ZMod p)] [Algebra (ZMod p) F] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The nonzero sampler of the subspace-vs-point test is nonempty. -/
theorem nonempty_manifoldLDTNonzeroSample :
    Nonempty (ManifoldLDTNonzeroSample (ZMod p) F m) :=
  ⟨(1 : Fˣ), (fun _ => 0), (fun _ => 0), (fun _ => 0), (0 : F), (0 : F)⟩

omit [Algebra (ZMod p) F] [DecidableEq F] in
/-- **Marginal reduction.** The probability, over `W`'s randomness `(r, R0, R1)`, of an event
that only depends on `r` equals the probability of that event over `V`'s randomness `r`.
The proof combines `eventProb_prod_eq_avg_right` (Fubini for the product
`Rand × (Sample × Sample)`) with `eventProb_const`. -/
theorem eventProb_verifier_accepts_fst_eq_acceptanceProb
    (V : PCP.QueryPCPVerifier Stmt proofSize answerBits 2 Rand) (m : ℕ) (φ : Stmt)
    (π : PCP.QueryProof proofSize answerBits) :
    eventProb (fun RR : Rand × ManifoldLDTNonzeroSample (ZMod p) F m ×
        ManifoldLDTNonzeroSample (ZMod p) F m => V.accepts φ π RR.1) =
      V.acceptanceProb φ π := by
  classical
  have : Nonempty (ManifoldLDTNonzeroSample (ZMod p) F m) :=
    nonempty_manifoldLDTNonzeroSample (p := p) (F := F) (m := m)
  rw [eventProb_prod_eq_avg_right
    (E := fun RR : Rand × (ManifoldLDTNonzeroSample (ZMod p) F m ×
        ManifoldLDTNonzeroSample (ZMod p) F m) => V.accepts φ π RR.1)]
  have hinner : ∀ r : Rand,
      eventProb (fun b : ManifoldLDTNonzeroSample (ZMod p) F m ×
          ManifoldLDTNonzeroSample (ZMod p) F m => V.accepts φ π (r, b).1) =
        propIndicator (V.accepts φ π r) :=
    fun r => eventProb_const (Ω := ManifoldLDTNonzeroSample (ZMod p) F m ×
      ManifoldLDTNonzeroSample (ZMod p) F m) (V.accepts φ π r)
  have hrw :
      (fun r : Rand => eventProb (fun b : ManifoldLDTNonzeroSample (ZMod p) F m ×
          ManifoldLDTNonzeroSample (ZMod p) F m => V.accepts φ π (r, b).1))
        = (fun r : Rand => propIndicator (V.accepts φ π r)) := by
    funext r; exact hinner r
  rw [hrw]
  unfold PCP.QueryPCPVerifier.acceptanceProb eventProb propIndicator
  rfl

/-- If `V` has soundness error `ε` and `φ` has no `V`-valid proof, then `W` accepts every table
for `φ` with probability at most `ε`. -/
theorem dinurComposedVerifier_acceptanceProb_le
    (V : PCP.QueryPCPVerifier Stmt proofSize answerBits 2 Rand) (m d0 : ℕ)
    (H : Finset (ZMod p)) (hgrid : proofSize ≤ H.card ^ m) (hd0 : m * (H.card - 1) ≤ d0)
    (hp : 2 ^ answerBits ≤ p) {ε : ℝ} (hVsound : V.Soundness ε) (φ : Stmt)
    (hVnovalid : ¬ V.HasValidProof φ)
    (T : PCP.QueryProof (dinurCompProofSize p F m) (dinurCompAnswerBits F)) :
    (dinurComposedVerifier p F V m d0 H hgrid hd0 hp).acceptanceProb φ T ≤ ε := by
  have hmono :
      (dinurComposedVerifier p F V m d0 H hgrid hd0 hp).acceptanceProb φ T ≤
        eventProb (fun RR : Rand × ManifoldLDTNonzeroSample (ZMod p) F m ×
            ManifoldLDTNonzeroSample (ZMod p) F m =>
          V.accepts φ (compDecodedProof (p := p) (F := F) m H hgrid T) RR.1) := by
    unfold PCP.QueryPCPVerifier.acceptanceProb
    refine eventProb_mono ?_
    rintro ⟨r, R0, R1⟩ hacc
    exact dinurComposedVerifier_accepts_imp_verifier_accepts V m d0 H hgrid hd0 hp φ T r R0 R1 hacc
  have heq := eventProb_verifier_accepts_fst_eq_acceptanceProb (p := p) (F := F) V m φ
    (compDecodedProof (p := p) (F := F) m H hgrid T)
  rw [heq] at hmono
  exact hmono.trans (hVsound φ hVnovalid (compDecodedProof (p := p) (F := F) m H hgrid T))

/-- **A `V`-valid proof gives a `W`-valid proof.**  If `φ` has a `V`-valid proof, the witness
`π` given by `V.CompletenessOne` (accepted on every random string) is what `W.validProof` asks
for, and its honest serialization witnesses `W.HasValidProof φ`. -/
theorem dinurComposedVerifier_hasValidProof_of_verifier
    (V : PCP.QueryPCPVerifier Stmt proofSize answerBits 2 Rand) (m d0 : ℕ)
    (H : Finset (ZMod p)) (hgrid : proofSize ≤ H.card ^ m) (hd0 : m * (H.card - 1) ≤ d0)
    (hp : 2 ^ answerBits ≤ p) (hVcomplete : V.CompletenessOne) (φ : Stmt) :
    V.HasValidProof φ → (dinurComposedVerifier p F V m d0 H hgrid hd0 hp).HasValidProof φ := by
  intro hV
  obtain ⟨π, hπ⟩ := hVcomplete φ hV
  exact ⟨honestSerializedProof p F m d0 H hgrid hd0 π, π, hπ, rfl⟩

/-- **`W` is sound with `V`'s error `ε`.**  If `V` has perfect completeness (used to turn
`¬ W.HasValidProof φ` into `¬ V.HasValidProof φ`) and soundness error `ε`, the composed
verifier `W` has soundness error `ε`. -/
theorem dinurComposedVerifier_soundness
    (V : PCP.QueryPCPVerifier Stmt proofSize answerBits 2 Rand) (m d0 : ℕ)
    (H : Finset (ZMod p)) (hgrid : proofSize ≤ H.card ^ m) (hd0 : m * (H.card - 1) ≤ d0)
    (hp : 2 ^ answerBits ≤ p) (hVcomplete : V.CompletenessOne) {ε : ℝ} (hVsound : V.Soundness ε) :
    (dinurComposedVerifier p F V m d0 H hgrid hd0 hp).Soundness ε := by
  intro φ hWnovalid T
  have hVnovalid : ¬ V.HasValidProof φ := fun hV =>
    hWnovalid (dinurComposedVerifier_hasValidProof_of_verifier V m d0 H hgrid hd0 hp hVcomplete φ hV)
  exact dinurComposedVerifier_acceptanceProb_le V m d0 H hgrid hd0 hp hVsound φ hVnovalid T

end Soundness

/-! ## Instantiation at Dinur's constraint-graph verifier family -/

/-- Soundness of the composed verifier for Dinur's constraint-graph verifier family
`PCP.Dinur.ConstraintGraph.familyVerifier Vtx G`: if `G φ` is satisfiable exactly when
`Good φ`, every `G φ` has an edge, and `1 - UNSAT(G φ) ≤ ε` whenever `¬ Good φ`, then the
composed verifier has soundness error `ε`.  The proof applies `dinurComposedVerifier_soundness`
with `familyVerifier_completenessOne` and `familyVerifier_soundness`; the completeness
counterpart is `dinurComposedVerifier_completenessOne_familyVerifier`. -/
theorem dinurComposedVerifier_soundness_familyVerifier
    (p : ℕ) [Fact p.Prime] [Fintype (ZMod p)]
    (F : Type*) [Field F] [Algebra (ZMod p) F] [Fintype F] [DecidableEq F] [Fintype Fˣ]
    {Stmt S : Type} [Fintype Stmt] [DecidableEq Stmt] [Fintype S] [DecidableEq S] [Nonempty S]
    (Vtx : Stmt → Type) [∀ φ, Fintype (Vtx φ)] [∀ φ, DecidableEq (Vtx φ)]
    (G : ∀ φ : Stmt, PCP.Dinur.ConstraintGraph (Vtx φ) S) (m d0 : ℕ) (H : Finset (ZMod p))
    (hgrid : PCP.QueryPCPVerifier.uniformProofSize
      (PCP.Dinur.ConstraintGraph.familyProofLen Vtx) ≤ H.card ^ m)
    (hd0 : m * (H.card - 1) ≤ d0)
    (hp : 2 ^ PCP.Dinur.ConstraintGraph.verifierAnswerBits S ≤ p)
    (Good : Stmt → Prop) (hGood : ∀ φ : Stmt, (G φ).Satisfiable ↔ Good φ)
    (hEdges : ∀ φ : Stmt, 0 < (G φ).numEdges)
    {ε : ℝ} (hSound : ∀ φ : Stmt, ¬ Good φ → 1 - (G φ).UNSAT ≤ ε) :
    (dinurComposedVerifier p F (PCP.Dinur.ConstraintGraph.familyVerifier Vtx G) m d0 H hgrid hd0
      hp).Soundness ε :=
  dinurComposedVerifier_soundness (PCP.Dinur.ConstraintGraph.familyVerifier Vtx G) m d0 H hgrid hd0
    hp (PCP.Dinur.ConstraintGraph.familyVerifier_completenessOne Vtx G)
    (PCP.Dinur.ConstraintGraph.familyVerifier_soundness Vtx G Good hGood hEdges hSound)

end

end
end PCP.MRLowDegree
