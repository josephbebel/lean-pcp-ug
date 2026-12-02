import PCP.RazSafra.DinurComposition.Verifier
import PCP.Composition.Soundness

/-!
# Dinur-style composition with the Raz–Safra plane table: soundness of `W_RS97`

`PCP.RazSafra.DinurComposition.Verifier` defines the composed verifier
`dinurComposedVerifierRS97` (`W_RS97`), which composes a two-query verifier `V` with the plane
table of Raz–Safra (RS97, "A Sub-Constant Error-Probability Low-Degree Test"), and proves its
completeness. This module proves that `W_RS97` has the same soundness error `ε` as `V`.

## Proof idea

`W_RS97` reads `V`'s two query-slot answers by a direct table lookup: the first conjunct of
`acceptLocal` is

```
V.acceptLocal φ r (fun i => if i = 0 then sym0 else sym1)
```

where `sym0 := decodeFieldSymbolRS97 answerBits (decodeSymbol (answers 0))` and `answers 0` is `T`
read at the address `dinurCompDesignatedAddr` (the `0`/`1` cases of `query`); no low-degree
self-correction, majority vote or list decoding is involved in computing `sym0`/`sym1`. The two
self-consistency conjuncts `y2 = y0 ∧ y3 = y1` only shrink the set of accepted samples. Hence,
for any fixed `W_RS97`-proof table `T`, the map
`k ↦ decodeFieldSymbolRS97 (decodeSymbol (T (address for k)))` (`compDecodedProofRS97`) is a
`V`-proof table `π_T`, independent of the random string, and
`W_RS97.accepts φ T (r, Q0, Q1) → V.accepts φ π_T r` holds for every sample. Averaging out the
two extra plane samples `(Q0, Q1)`, on which `π_T` does not depend, reduces `W_RS97`'s acceptance
probability to `V.acceptanceProb φ π_T`, which `V.Soundness ε` bounds.

No low-degree-test soundness (`rs97_theorem9`/`rs97_theorem10`) is used: the argument uses only
what `T` says at specific addresses, not whether `T` is close to a low-degree polynomial. The
same argument proves soundness of the space-point composition in
`PCP.MRLowDegree.SpacePoint.DinurComposition.Soundness`.

## Main results

* `compDecodedProofRS97`: the decoded `V`-proof table read off an arbitrary `W_RS97`-proof
  table `T`.
* `dinurComposedVerifierRS97_accepts_imp_verifier_accepts`: `W_RS97.accepts φ T (r, Q0, Q1) →
  V.accepts φ (compDecodedProofRS97 ... T) r`, for every sample.
* `dinurComposedVerifierRS97_hasValidProof_of_verifier`: `V.HasValidProof φ →
  W_RS97.HasValidProof φ`, given `V.CompletenessOne`.
* `dinurComposedVerifierRS97_soundness`, the main theorem: given `V.CompletenessOne` and
  `V.Soundness ε`, `W_RS97.Soundness ε`.
* `dinurComposedVerifierRS97_soundness_familyVerifier`: the instance
  `V := PCP.Dinur.ConstraintGraph.familyVerifier Vtx G`, using
  `familyVerifier_completenessOne` and `familyVerifier_soundness`.

Together with the completeness theorem this gives a `QueryPCPVerifier` with `CompletenessOne` and
`Soundness ε` for the same `ε` as `familyVerifier`. Since `W_RS97`'s table stores a value at
every `(plane, parameter)` pair rather than polynomial coefficients, the low-degree structure gives
no reduction in proof size or alphabet; this is not an almost-linear-size PCP.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open MvPolynomial
open Probability

noncomputable section

section Soundness

/-- **The decoded `V`-proof table.** For an arbitrary `W_RS97`-proof table `T` (with no
consistency or low-degree assumption), read `T` at `V`'s `proofSize` designated direct-read
addresses (via the embedding `compERS97`) and decode the entries back to `V`'s alphabet. -/
def compDecodedProofRS97 (p : ℕ) [Fact p.Prime] {proofSize answerBits : ℕ} (m : ℕ)
    (H : Finset (ZMod p)) (hgrid : proofSize ≤ H.card ^ m) (hm2 : 2 ≤ m)
    (T : PCP.QueryProof (dinurCompProofSizeRS97 p m) (dinurCompAnswerBitsRS97 p)) :
    PCP.QueryProof proofSize answerBits :=
  fun k =>
    decodeFieldSymbolRS97 (p := p) answerBits
      (PCP.Dinur.ConstraintGraph.decodeSymbol
        (T ((dinurCompAddrEquivRS97 p m) (dinurCompDesignatedAddr hm2
          (DHK.ReedMuller.LDE.GridPoint.val (compERS97 H m hgrid k))))))

/-- `compDecodedProofRS97`, evaluated at a `V`-query position `V.query φ r i`, is the table
lookup at `W_RS97`'s direct-read address for that slot (by definition). -/
theorem compDecodedProofRS97_query_eq (p : ℕ) [Fact p.Prime] {Stmt Rand : Type*} [Fintype Rand]
    {proofSize answerBits : ℕ} (V : PCP.QueryPCPVerifier Stmt proofSize answerBits 2 Rand)
    (m : ℕ) (H : Finset (ZMod p)) (hgrid : proofSize ≤ H.card ^ m) (hm2 : 2 ≤ m)
    (T : PCP.QueryProof (dinurCompProofSizeRS97 p m) (dinurCompAnswerBitsRS97 p))
    (φ : Stmt) (r : Rand) (i : Fin 2) :
    compDecodedProofRS97 p m H hgrid hm2 T (V.query φ r i) =
      decodeFieldSymbolRS97 (p := p) answerBits
        (PCP.Dinur.ConstraintGraph.decodeSymbol (T ((dinurCompAddrEquivRS97 p m)
          (dinurCompDesignatedAddr hm2
            (DHK.ReedMuller.LDE.GridPoint.val (compERS97 H m hgrid (V.query φ r i))))))) := by
  unfold compDecodedProofRS97
  rfl

/-- **`W_RS97`'s acceptance implies `V`'s acceptance of the decoded table, for every random
string.** The first conjunct of `W_RS97.acceptLocal` is
`V.acceptLocal φ r (V.localView φ (compDecodedProofRS97 ... T) r)`. -/
theorem dinurComposedVerifierRS97_accepts_imp_verifier_accepts (p : ℕ) [Fact p.Prime]
    {Stmt Rand : Type*} [Fintype Rand] {proofSize answerBits : ℕ}
    (V : PCP.QueryPCPVerifier Stmt proofSize answerBits 2 Rand) (m : ℕ) (H : Finset (ZMod p))
    (hgrid : proofSize ≤ H.card ^ m) (hm2 : 2 ≤ m) (hp : 2 ^ answerBits ≤ p) (φ : Stmt)
    (T : PCP.QueryProof (dinurCompProofSizeRS97 p m) (dinurCompAnswerBitsRS97 p))
    (r : Rand) (Q0 Q1 : RS97PlaneSet (ZMod p) m) :
    (dinurComposedVerifierRS97 p V m H hgrid hm2 hp).accepts φ T (r, Q0, Q1) →
      V.accepts φ (compDecodedProofRS97 p m H hgrid hm2 T) r := by
  intro haccept
  have haccept' :
      V.acceptLocal φ r (fun i : Fin 2 => if i = 0 then
          decodeFieldSymbolRS97 (p := p) answerBits
            (PCP.Dinur.ConstraintGraph.decodeSymbol
              (T ((dinurCompAddrEquivRS97 p m) (dinurCompDesignatedAddr hm2
                (DHK.ReedMuller.LDE.GridPoint.val (compERS97 H m hgrid (V.query φ r 0)))))))
        else
          decodeFieldSymbolRS97 (p := p) answerBits
            (PCP.Dinur.ConstraintGraph.decodeSymbol
              (T ((dinurCompAddrEquivRS97 p m) (dinurCompDesignatedAddr hm2
                (DHK.ReedMuller.LDE.GridPoint.val (compERS97 H m hgrid (V.query φ r 1)))))))) :=
    haccept.1
  show V.acceptLocal φ r (V.localView φ (compDecodedProofRS97 p m H hgrid hm2 T) r)
  have hview :
      V.localView φ (compDecodedProofRS97 p m H hgrid hm2 T) r
        = (fun i : Fin 2 => if i = 0 then
            decodeFieldSymbolRS97 (p := p) answerBits
              (PCP.Dinur.ConstraintGraph.decodeSymbol
                (T ((dinurCompAddrEquivRS97 p m) (dinurCompDesignatedAddr hm2
                  (DHK.ReedMuller.LDE.GridPoint.val (compERS97 H m hgrid (V.query φ r 0)))))))
          else
            decodeFieldSymbolRS97 (p := p) answerBits
              (PCP.Dinur.ConstraintGraph.decodeSymbol
                (T ((dinurCompAddrEquivRS97 p m) (dinurCompDesignatedAddr hm2
                  (DHK.ReedMuller.LDE.GridPoint.val (compERS97 H m hgrid (V.query φ r 1)))))))) := by
    funext i
    fin_cases i <;>
      simp [PCP.QueryPCPVerifier.localView,
        compDecodedProofRS97_query_eq p V m H hgrid hm2 T φ r]
  rw [hview]
  exact haccept'

/-- `RS97PlaneSet (ZMod p) m` is nonempty for `2 ≤ m` (witnessed by
`standardPlaneThrough hm2 0`). -/
theorem nonempty_rs97PlaneSet (p : ℕ) [Fact p.Prime] {m : ℕ} (hm2 : 2 ≤ m) :
    Nonempty (RS97PlaneSet (ZMod p) m) :=
  ⟨standardPlaneThrough hm2 0⟩

/-- **Marginal reduction.** The probability, over `W_RS97`'s full randomness `(r, Q0, Q1)`, of
`V` accepting `π` at `r` equals `V.acceptanceProb φ π`. The proof combines
`eventProb_prod_eq_avg_right` (Fubini for the product `Rand × (RS97PlaneSet × RS97PlaneSet)`)
with `eventProb_const` (the inner average over `(Q0, Q1)` of a proposition not depending on
`(Q0, Q1)` is its indicator). -/
theorem eventProb_verifierRS97_accepts_fst_eq_acceptanceProb (p : ℕ) [Fact p.Prime]
    {Stmt Rand : Type*} [Fintype Rand] {proofSize answerBits : ℕ}
    (V : PCP.QueryPCPVerifier Stmt proofSize answerBits 2 Rand) (m : ℕ) (hm2 : 2 ≤ m)
    (φ : Stmt) (π : PCP.QueryProof proofSize answerBits) :
    eventProb (fun RR : Rand × RS97PlaneSet (ZMod p) m × RS97PlaneSet (ZMod p) m =>
        V.accepts φ π RR.1) =
      V.acceptanceProb φ π := by
  classical
  have hne : Nonempty (RS97PlaneSet (ZMod p) m × RS97PlaneSet (ZMod p) m) :=
    ⟨(nonempty_rs97PlaneSet p hm2).some, (nonempty_rs97PlaneSet p hm2).some⟩
  rw [eventProb_prod_eq_avg_right
    (E := fun RR : Rand × (RS97PlaneSet (ZMod p) m × RS97PlaneSet (ZMod p) m) =>
      V.accepts φ π RR.1)]
  have hinner : ∀ r : Rand,
      eventProb (fun b : RS97PlaneSet (ZMod p) m × RS97PlaneSet (ZMod p) m =>
          V.accepts φ π (r, b).1) =
        propIndicator (V.accepts φ π r) :=
    fun r => eventProb_const (Ω := RS97PlaneSet (ZMod p) m × RS97PlaneSet (ZMod p) m)
      (V.accepts φ π r)
  have hrw :
      (fun r : Rand => eventProb (fun b : RS97PlaneSet (ZMod p) m × RS97PlaneSet (ZMod p) m =>
          V.accepts φ π (r, b).1))
        = (fun r : Rand => propIndicator (V.accepts φ π r)) := by
    funext r; exact hinner r
  rw [hrw]
  unfold PCP.QueryPCPVerifier.acceptanceProb eventProb propIndicator
  rfl

/-- **`W_RS97` has `V`'s soundness error on statements without a `V`-valid proof.** If
`V.Soundness ε` and `¬ V.HasValidProof φ`, then every `W_RS97`-proof table is accepted with
probability at most `ε`. -/
theorem dinurComposedVerifierRS97_acceptanceProb_le (p : ℕ) [Fact p.Prime] {Stmt Rand : Type*}
    [Fintype Rand] {proofSize answerBits : ℕ}
    (V : PCP.QueryPCPVerifier Stmt proofSize answerBits 2 Rand) (m : ℕ) (H : Finset (ZMod p))
    (hgrid : proofSize ≤ H.card ^ m) (hm2 : 2 ≤ m) (hp : 2 ^ answerBits ≤ p) {ε : ℝ}
    (hVsound : V.Soundness ε) (φ : Stmt) (hVnovalid : ¬ V.HasValidProof φ)
    (T : PCP.QueryProof (dinurCompProofSizeRS97 p m) (dinurCompAnswerBitsRS97 p)) :
    (dinurComposedVerifierRS97 p V m H hgrid hm2 hp).acceptanceProb φ T ≤ ε := by
  have hmono :
      (dinurComposedVerifierRS97 p V m H hgrid hm2 hp).acceptanceProb φ T ≤
        eventProb (fun RR : Rand × RS97PlaneSet (ZMod p) m × RS97PlaneSet (ZMod p) m =>
          V.accepts φ (compDecodedProofRS97 p m H hgrid hm2 T) RR.1) := by
    unfold PCP.QueryPCPVerifier.acceptanceProb
    refine eventProb_mono ?_
    rintro ⟨r, Q0, Q1⟩ hacc
    exact dinurComposedVerifierRS97_accepts_imp_verifier_accepts p V m H hgrid hm2 hp φ T r Q0 Q1
      hacc
  have heq := eventProb_verifierRS97_accepts_fst_eq_acceptanceProb p V m hm2 φ
    (compDecodedProofRS97 p m H hgrid hm2 T)
  rw [heq] at hmono
  exact hmono.trans (hVsound φ hVnovalid (compDecodedProofRS97 p m H hgrid hm2 T))

/-- **`V`'s completeness witness serializes into a `W_RS97`-valid proof.** If `φ` has a
`V`-valid proof, the witness `π` given by `V.CompletenessOne` (accepted on every random string) has
the form `W_RS97.validProof` asks for, so its honest serialization witnesses
`W_RS97.HasValidProof φ`. -/
theorem dinurComposedVerifierRS97_hasValidProof_of_verifier (p : ℕ) [Fact p.Prime]
    {Stmt Rand : Type*} [Fintype Rand] {proofSize answerBits : ℕ}
    (V : PCP.QueryPCPVerifier Stmt proofSize answerBits 2 Rand) (m : ℕ) (H : Finset (ZMod p))
    (hgrid : proofSize ≤ H.card ^ m) (hm2 : 2 ≤ m) (hp : 2 ^ answerBits ≤ p)
    (hVcomplete : V.CompletenessOne) (φ : Stmt) :
    V.HasValidProof φ → (dinurComposedVerifierRS97 p V m H hgrid hm2 hp).HasValidProof φ := by
  intro hV
  obtain ⟨π, hπ⟩ := hVcomplete φ hV
  exact ⟨honestSerializedProofRS97 H (compERS97 H m hgrid) π, π, hπ, rfl⟩

/-- **Soundness of `W_RS97` with `V`'s error `ε`.** Given `V.CompletenessOne` (used only to
turn `¬ W_RS97.HasValidProof φ` into `¬ V.HasValidProof φ`) and `V.Soundness ε`, the composed
verifier `W_RS97` satisfies `Soundness ε` with the same `ε`. -/
theorem dinurComposedVerifierRS97_soundness (p : ℕ) [Fact p.Prime] {Stmt Rand : Type*}
    [Fintype Rand] {proofSize answerBits : ℕ}
    (V : PCP.QueryPCPVerifier Stmt proofSize answerBits 2 Rand) (m : ℕ) (H : Finset (ZMod p))
    (hgrid : proofSize ≤ H.card ^ m) (hm2 : 2 ≤ m) (hp : 2 ^ answerBits ≤ p)
    (hVcomplete : V.CompletenessOne) {ε : ℝ} (hVsound : V.Soundness ε) :
    (dinurComposedVerifierRS97 p V m H hgrid hm2 hp).Soundness ε := by
  intro φ hWnovalid T
  have hVnovalid : ¬ V.HasValidProof φ := fun hV =>
    hWnovalid (dinurComposedVerifierRS97_hasValidProof_of_verifier p V m H hgrid hm2 hp hVcomplete
      φ hV)
  exact dinurComposedVerifierRS97_acceptanceProb_le p V m H hgrid hm2 hp hVsound φ hVnovalid T

end Soundness

/-- **Soundness of `W_RS97` for `familyVerifier`.** Instantiates
`dinurComposedVerifierRS97_soundness` at `PCP.Dinur.ConstraintGraph.familyVerifier Vtx G`, using
`familyVerifier_completenessOne` and `familyVerifier_soundness`: if `(G φ).Satisfiable ↔ Good φ`,
every `G φ` has an edge, and `1 - (G φ).UNSAT ≤ ε` whenever `¬ Good φ`, then `W_RS97` is sound
with error `ε`. Compare `PCP.MRLowDegree.dinurComposedVerifier_soundness_familyVerifier` for the
space-point composition. -/

theorem dinurComposedVerifierRS97_soundness_familyVerifier
    (p : ℕ) [Fact p.Prime]
    {Stmt S : Type} [Fintype Stmt] [DecidableEq Stmt] [Fintype S] [DecidableEq S] [Nonempty S]
    (Vtx : Stmt → Type) [∀ φ, Fintype (Vtx φ)] [∀ φ, DecidableEq (Vtx φ)]
    (G : ∀ φ : Stmt, PCP.Dinur.ConstraintGraph (Vtx φ) S) (m : ℕ) (H : Finset (ZMod p))
    (hgrid : PCP.QueryPCPVerifier.uniformProofSize
      (PCP.Dinur.ConstraintGraph.familyProofLen Vtx) ≤ H.card ^ m)
    (hm2 : 2 ≤ m)
    (hp : 2 ^ PCP.Dinur.ConstraintGraph.verifierAnswerBits S ≤ p)
    (Good : Stmt → Prop) (hGood : ∀ φ : Stmt, (G φ).Satisfiable ↔ Good φ)
    (hEdges : ∀ φ : Stmt, 0 < (G φ).numEdges)
    {ε : ℝ} (hSound : ∀ φ : Stmt, ¬ Good φ → 1 - (G φ).UNSAT ≤ ε) :
    (dinurComposedVerifierRS97 p (PCP.Dinur.ConstraintGraph.familyVerifier Vtx G) m H hgrid hm2
      hp).Soundness ε :=
  dinurComposedVerifierRS97_soundness p (PCP.Dinur.ConstraintGraph.familyVerifier Vtx G) m H hgrid
    hm2 hp (PCP.Dinur.ConstraintGraph.familyVerifier_completenessOne Vtx G)
    (PCP.Dinur.ConstraintGraph.familyVerifier_soundness Vtx G Good hGood hEdges hSound)

end

end
end PCP.RazSafra
