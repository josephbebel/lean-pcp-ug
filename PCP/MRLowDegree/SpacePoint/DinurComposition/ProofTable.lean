import PCP.MRLowDegree.SpacePoint.DinurComposition.HonestCompleteness
import PCP.Verifier.Query

/-!
# Low-degree encoding of an arbitrary proof table

This is the first step of composing `PCP.Dinur.ConstraintGraph.familyVerifier` (a two-query
`PCP.QueryPCPVerifier` with proven `.Soundness`/`.CompletenessOne`) with a verifier based on a
low degree test, following §8.2 of Moshkovitz–Raz (MR), *Sub-constant error probabilistically
checkable proof of almost-linear size*: encode the outer verifier's entire proof table as a
low-degree polynomial, let the new verifier decode the symbols at the outer verifier's query
positions through a low degree test, and run the outer decision predicate on the decoded
symbols.  Soundness of the composed verifier then follows from list decoding together with the
outer verifier's soundness, used as a black box.

This file encodes an arbitrary finite proof table (of type
`PCP.QueryProof proofSize answerBits := Fin proofSize → Fin (2 ^ answerBits)`, the type of
`familyVerifier`'s proofs) as a low-degree polynomial via a grid embedding, and proves that the
honest oracle pair for the subspace-vs-point test recovers the table's values exactly at the
designated positions.  The composed verifier and its completeness are in
`PCP.MRLowDegree.SpacePoint.DinurComposition.Verifier`, its soundness in
`PCP.MRLowDegree.SpacePoint.DinurComposition.Soundness`.

## Implementation notes

* **Field embedding.** A symbol of `Fin (2 ^ answerBits)` is embedded into `ZMod p`, for any
  prime `p` with `2 ^ answerBits ≤ p`, by `Fin.val` followed by `Nat.cast`
  (`embedProofSymbol`); the embedding is injective (`embedProofSymbol_injective`).
* **Grid.** The low-degree extension is `lowDegreeExtensionOfAssignment` with the embedding
  `gridEmbeddingOfCardLe` from `PCP.Polynomial.Arithmetization`, which work for any assignment
  `a : Fin N → K`; here they are applied with `N := proofSize` to the embedded proof values
  (`proofTablePolynomial`).
* **Honest oracle.** The oracle pair is `deterministicSpacePointOracleOfPolynomial` /
  `honestPointOracle` from `PCP.MRLowDegree.SpacePoint.DinurComposition.HonestCompleteness`,
  defined for any fixed global polynomial and applied here to `proofTablePolynomial`.  The
  polynomial lives over the base field `K = ZMod p` and is lifted to the test's field `F`, an
  arbitrary `Algebra (ZMod p) F` extension, so the composed verifier uses the types
  `DeterministicSpacePointOracle (ZMod p) F m d0` and `ManifoldLDTNonzeroSample`, as
  `HonestCompleteness` and `SoundnessExtraction` do.

Names here are prefixed `proofTable`/`ProofTable` to distinguish them from the names in
`HonestCompleteness`, which concern the assignment of a quadratic system (`QSystem`).
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller

noncomputable section

/-! ## Embedding the proof alphabet into a field -/

section ProofSymbolEmbedding

variable {p : ℕ}

/-- Embed a proof-table symbol `Fin (2 ^ answerBits)` into `ZMod p`, via its natural-number
value. -/
def embedProofSymbol (answerBits : ℕ) : Fin (2 ^ answerBits) → ZMod p :=
  fun i => (i.val : ZMod p)

@[simp]
theorem embedProofSymbol_apply (answerBits : ℕ) (i : Fin (2 ^ answerBits)) :
    (embedProofSymbol (p := p) answerBits i) = (i.val : ZMod p) := rfl

/-- `embedProofSymbol` is injective whenever the alphabet fits inside `ZMod p`, i.e.
`2 ^ answerBits ≤ p`. -/
theorem embedProofSymbol_injective (answerBits : ℕ) (hp : 2 ^ answerBits ≤ p) :
    Function.Injective (embedProofSymbol (p := p) answerBits) := by
  intro i j hij
  have hi : i.val < p := lt_of_lt_of_le i.isLt hp
  have hj : j.val < p := lt_of_lt_of_le j.isLt hp
  have hval := congrArg ZMod.val hij
  simp only [embedProofSymbol_apply, ZMod.val_cast_of_lt hi, ZMod.val_cast_of_lt hj] at hval
  exact Fin.ext hval

end ProofSymbolEmbedding

/-! ## The low-degree polynomial encoding of a proof table -/

section ProofTablePolynomial

variable {p proofSize answerBits : ℕ} [Fact p.Prime]

/-- **The proof-table polynomial.** Given a grid `H ⊆ ZMod p`, a dimension `m`, an injective
embedding `E` of the `proofSize` proof positions into grid points, and a proof table `π`, the
bounded-degree polynomial obtained by low-degree-extending the field-embedded proof values along
`E` (`PCP.lowDegreeExtensionOfAssignment`, instantiated at the embedded proof). -/
def proofTablePolynomial (H : Finset (ZMod p)) (m : ℕ) (E : Fin proofSize ↪ (Fin m → H))
    (π : PCP.QueryProof proofSize answerBits) : MvPolynomial (Fin m) (ZMod p) :=
  PCP.lowDegreeExtensionOfAssignment H m proofSize E (embedProofSymbol answerBits ∘ π)

/-- The proof-table polynomial recovers the (field-embedded) proof table exactly at every
designated grid point `E i`. -/
theorem eval_proofTablePolynomial_eq (H : Finset (ZMod p)) (m : ℕ)
    (E : Fin proofSize ↪ (Fin m → H)) (π : PCP.QueryProof proofSize answerBits)
    (i : Fin proofSize) :
    MvPolynomial.eval (DHK.ReedMuller.LDE.GridPoint.val (E i)) (proofTablePolynomial H m E π) =
      embedProofSymbol answerBits (π i) :=
  PCP.eval_lowDegreeExtensionOfAssignment H m proofSize E (embedProofSymbol answerBits ∘ π) i

/-- The proof-table polynomial's total degree is bounded exactly as
`lowDegreeExtensionOfAssignment` guarantees. -/
theorem totalDegree_proofTablePolynomial_le (H : Finset (ZMod p)) (m : ℕ)
    (E : Fin proofSize ↪ (Fin m → H)) (π : PCP.QueryProof proofSize answerBits) :
    (proofTablePolynomial H m E π).totalDegree ≤ m * (H.card - 1) :=
  PCP.totalDegree_lowDegreeExtensionOfAssignment_le H m proofSize E
    (embedProofSymbol answerBits ∘ π)

/-- **Arithmetization of an arbitrary proof table.** Given a grid large enough to
hold `proofSize` positions, there is an explicit injective embedding `E` and a bounded-degree
polynomial `Q` recovering the proof table `π`'s (field-embedded) values exactly at every
designated grid point. -/
theorem exists_proofTablePolynomial (H : Finset (ZMod p)) (m : ℕ)
    (hgrid : proofSize ≤ H.card ^ m) (π : PCP.QueryProof proofSize answerBits) :
    ∃ (E : Fin proofSize ↪ (Fin m → H)) (Q : MvPolynomial (Fin m) (ZMod p)),
      Q.totalDegree ≤ m * (H.card - 1) ∧
      ∀ i, MvPolynomial.eval (DHK.ReedMuller.LDE.GridPoint.val (E i)) Q =
        embedProofSymbol answerBits (π i) :=
  ⟨PCP.gridEmbeddingOfCardLe H m proofSize hgrid,
    proofTablePolynomial H m (PCP.gridEmbeddingOfCardLe H m proofSize hgrid) π,
    totalDegree_proofTablePolynomial_le H m _ π,
    fun i => eval_proofTablePolynomial_eq H m _ π i⟩

end ProofTablePolynomial

/-! ## The honest low-degree-test oracle for a proof table -/

section HonestOracle

variable {p proofSize answerBits : ℕ} [Fact p.Prime]

/-- **An honest subspace-vs-point oracle pair for an arbitrary proof table.**

Given a grid `H` large enough to hold `proofSize` positions, a field `F` extending `ZMod p` and
a degree bound `d0 ≥ m · (|H| - 1)`, there are an embedding `E` of the positions into the grid,
a polynomial `Q` over `ZMod p`, and an oracle pair `(A, B)` such that the following hold (the
proof takes `deterministicSpacePointOracleOfPolynomial` / `honestPointOracle` applied to `Q`
mapped into `F`):

1. `Q` evaluates to the field-embedded symbol `π i` at every designated point `E i`;
2. the point answers `B` recover the field-embedded proof table `π` exactly, via
   `algebraMap (ZMod p) F`, at every designated point `E i`;
3. the deterministic subspace-vs-point test accepts on every sample of the nonzero manifold
   sampler (hence with probability `1`).

Clause 2 is what a decoder reads off at a `familyVerifier` query position. -/
theorem honestProofTableOracle_spec (H : Finset (ZMod p)) (m : ℕ)
    (hgrid : proofSize ≤ H.card ^ m) (π : PCP.QueryProof proofSize answerBits)
    (F : Type*) [Field F] [Algebra (ZMod p) F] [Fintype F] [DecidableEq F] [Fintype Fˣ]
    (d0 : ℕ) (hd0 : m * (H.card - 1) ≤ d0) :
    ∃ (E : Fin proofSize ↪ (Fin m → H)) (Q : MvPolynomial (Fin m) (ZMod p))
      (A : DeterministicSpacePointOracle (ZMod p) F m d0) (B : ManifoldAmbient F m → F),
      (∀ i, MvPolynomial.eval (DHK.ReedMuller.LDE.GridPoint.val (E i)) Q =
        embedProofSymbol answerBits (π i)) ∧
      (∀ i, B (fun j => algebraMap (ZMod p) F ((E i : Fin m → H) j : ZMod p)) =
        algebraMap (ZMod p) F (embedProofSymbol answerBits (π i))) ∧
      (∀ R : ManifoldLDTNonzeroSample (ZMod p) F m,
        deterministicSpacePointNonzeroAccepts (K := ZMod p) (F := F) (m := m) B A R) := by
  classical
  obtain ⟨E, Q, hQdeg, hQeval⟩ := exists_proofTablePolynomial H m hgrid π
  have hQfdeg0 : (MvPolynomial.map (algebraMap (ZMod p) F) Q).totalDegree ≤ d0 := by
    have hmap : (MvPolynomial.map (algebraMap (ZMod p) F) Q).totalDegree ≤ Q.totalDegree := by
      unfold MvPolynomial.totalDegree
      exact Finset.sup_mono (MvPolynomial.support_map_subset (algebraMap (ZMod p) F) Q)
    exact hmap.trans (hQdeg.trans hd0)
  set Qf : MvPolynomial (Fin m) F := MvPolynomial.map (algebraMap (ZMod p) F) Q with hQf
  have hQfdeg : Qf.totalDegree ≤ d0 := hQfdeg0
  refine ⟨E, Q, deterministicSpacePointOracleOfPolynomial (K := ZMod p) (F := F) Qf d0 hQfdeg,
    honestPointOracle (F := F) Qf, hQeval, ?_, ?_⟩
  · intro i
    show MvPolynomial.eval (fun j => algebraMap (ZMod p) F ((E i : Fin m → H) j : ZMod p)) Qf =
      algebraMap (ZMod p) F (embedProofSymbol answerBits (π i))
    rw [hQf, eval_map_algebraMap_comp (K := ZMod p) (F := F) Q
      (fun j => ((E i : Fin m → H) j : ZMod p))]
    congr 1
    exact hQeval i
  · intro R
    exact deterministicSpacePointNonzeroAccepts_honestPointOracle
      (K := ZMod p) (F := F) Qf d0 hQfdeg R

end HonestOracle

end

end
end PCP.MRLowDegree
