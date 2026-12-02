import PCP.RazSafra.DinurComposition.HonestCompleteness
import PCP.MRLowDegree.SpacePoint.DinurComposition.ProofTable
import PCP.Verifier.Query

/-!
# Low-degree encoding of an arbitrary proof table in the Raz–Safra plane format

Part of a Dinur-style composition of a two-query verifier with the plane table of Raz–Safra
(RS97, "A Sub-Constant Error-Probability Low-Degree Test"): the outer verifier's entire proof
table is encoded as a low-degree polynomial, the composed verifier reads the symbols at the outer
verifier's query positions through plane-table entries, and it runs the outer decision predicate
on the decoded symbols. `PCP.RazSafra.DinurComposition.Verifier` builds the composed verifier and
`PCP.RazSafra.DinurComposition.Soundness` proves its soundness; the same construction for the
space-point test is in `PCP.MRLowDegree.SpacePoint.DinurComposition.ProofTable`.

This file encodes an arbitrary finite proof table (of type
`PCP.QueryProof proofSize answerBits := Fin proofSize → Fin (2 ^ answerBits)`, the proof type of
`PCP.Dinur.ConstraintGraph.familyVerifier`) as a low-degree polynomial, builds the honest RS97
plane-consistency table for it, and proves that designated positions of the table recover the
proof table's values exactly (`honestProofTableRS97_spec`).

## Implementation notes

* The field embedding and the polynomial are those of
  `PCP.MRLowDegree.SpacePoint.DinurComposition.ProofTable`
  (`PCP.MRLowDegree.embedProofSymbol`, `PCP.MRLowDegree.proofTablePolynomial`,
  `PCP.MRLowDegree.eval_proofTablePolynomial_eq`,
  `PCP.MRLowDegree.totalDegree_proofTablePolynomial_le`,
  `PCP.MRLowDegree.exists_proofTablePolynomial`). They embed `Fin (2 ^ answerBits)` into
  `ZMod p` and low-degree-extend an arbitrary assignment along a grid embedding.
* The space-point table is parametrized over an extension field `F` of the grid field `ZMod p`;
  the RS97 table `RS97PlaneSet F d → MvPolynomial (Fin 2) F` lives over a single field, so here
  everything is stated over `ZMod p`.
* The plane table of a fixed global polynomial `G` and its properties come from
  `PCP.RazSafra.DinurComposition.HonestCompleteness` (`honestPlaneSetTable`,
  `honestPlaneSetTable_degree_le`, `honestPlaneSetTable_isGloballyConsistentAtLeast_one`,
  `exists_param_eval_honestPlaneSetTable_eq`), applied here to
  `PCP.MRLowDegree.proofTablePolynomial`.

The names `honestProofTableRS97`/`ProofTableRS97` distinguish this encoding of an arbitrary
proof table from the circuit-specific construction
`exists_honestPlaneSetTable_of_circuit_satisfiable`.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open MvPolynomial

noncomputable section

section ProofTableRS97

variable {p proofSize answerBits : ℕ} [Fact p.Prime]

/-- **The honest RS97 plane-consistency table for an arbitrary proof table `π`.** Given a grid
`H ⊆ ZMod p`, a dimension `m`, and an injective embedding `E` of the `proofSize` proof positions
into grid points, this is `honestPlaneSetTable` applied to the
low-degree extension of `π`'s field-embedded values (`PCP.MRLowDegree.proofTablePolynomial`). -/
def honestProofTableRS97 (H : Finset (ZMod p)) (m : ℕ) (E : Fin proofSize ↪ (Fin m → H))
    (π : PCP.QueryProof proofSize answerBits) :
    RS97PlaneSet (ZMod p) m → MvPolynomial (Fin 2) (ZMod p) :=
  honestPlaneSetTable (PCP.MRLowDegree.proofTablePolynomial H m E π)

/-- The honest RS97 proof-table has total degree `≤ m * (H.card - 1)`, inherited directly from
`PCP.MRLowDegree.totalDegree_proofTablePolynomial_le`. -/
theorem honestProofTableRS97_degree_le (H : Finset (ZMod p)) (m : ℕ)
    (E : Fin proofSize ↪ (Fin m → H)) (π : PCP.QueryProof proofSize answerBits) :
    RS97PlaneSetTableDegreeLE (honestProofTableRS97 H m E π) (m * (H.card - 1)) :=
  honestPlaneSetTable_degree_le _ (PCP.MRLowDegree.totalDegree_proofTablePolynomial_le H m E π)

/-- **Complete (`γ = 1`) global consistency of the honest RS97 proof table.** This is
`honestPlaneSetTable_isGloballyConsistentAtLeast_one` applied to the proof-table polynomial:
every plane's entry is the restriction of the same global polynomial. -/
theorem honestProofTableRS97_isGloballyConsistentAtLeast_one (H : Finset (ZMod p)) (m : ℕ)
    (hm2 : 2 ≤ m) (E : Fin proofSize ↪ (Fin m → H)) (π : PCP.QueryProof proofSize answerBits) :
    IsGloballyConsistentAtLeast (honestProofTableRS97 H m E π)
      (RS97Encoding (ZMod p) m (m * (H.card - 1)))
      (fun P g => P.restrictsTo (honestProofTableRS97 H m E π) g) 1 :=
  honestPlaneSetTable_isGloballyConsistentAtLeast_one hm2 _
    (PCP.MRLowDegree.totalDegree_proofTablePolynomial_le H m E π)

/-- **Decoding fact.** For every proof position `i`, some designated plane
(`standardPlaneThrough`, through the arithmetized grid point `E i`) and in-plane parameter of the
honest RS97 table recover `π i`'s field-embedded value exactly. This is the clause that ties the
table's entries to the proof table `π` (compare `PCP.MRLowDegree.honestProofTableOracle_spec`). -/
theorem honestProofTableRS97_decode (H : Finset (ZMod p)) (m : ℕ) (hm2 : 2 ≤ m)
    (E : Fin proofSize ↪ (Fin m → H)) (π : PCP.QueryProof proofSize answerBits)
    (i : Fin proofSize) :
    ∃ (P : RS97PlaneSet (ZMod p) m) (st : Fin 2 → ZMod p),
      MvPolynomial.eval st (honestProofTableRS97 H m E π P) =
        PCP.MRLowDegree.embedProofSymbol answerBits (π i) := by
  obtain ⟨st, hst⟩ := exists_param_eval_honestPlaneSetTable_eq hm2
    (PCP.MRLowDegree.proofTablePolynomial H m E π) (DHK.ReedMuller.LDE.GridPoint.val (E i))
  exact ⟨standardPlaneThrough hm2 (DHK.ReedMuller.LDE.GridPoint.val (E i)), st,
    hst.trans (PCP.MRLowDegree.eval_proofTablePolynomial_eq H m E π i)⟩

/-- **An honest RS97 plane-consistency table for an arbitrary proof table.**

Given a grid `H` with `proofSize ≤ H.card ^ m` and `2 ≤ m` (so planes exist), there is an
injective embedding `E` of proof positions into grid points such that the honest table
`honestProofTableRS97 H m E π`:

1. has total degree `≤ m * (H.card - 1)`;
2. is completely (`γ = 1`) globally consistent;
3. has, for every proof position `i`, a designated plane and in-plane parameter recovering `π i`'s
   field-embedded value exactly.

Clause 3 is what the composed verifier reads at a query position of the outer verifier. -/
theorem honestProofTableRS97_spec (H : Finset (ZMod p)) (m : ℕ) (hm2 : 2 ≤ m)
    (hgrid : proofSize ≤ H.card ^ m) (π : PCP.QueryProof proofSize answerBits) :
    ∃ E : Fin proofSize ↪ (Fin m → H),
      RS97PlaneSetTableDegreeLE (honestProofTableRS97 H m E π) (m * (H.card - 1)) ∧
      IsGloballyConsistentAtLeast (honestProofTableRS97 H m E π)
        (RS97Encoding (ZMod p) m (m * (H.card - 1)))
        (fun P g => P.restrictsTo (honestProofTableRS97 H m E π) g) 1 ∧
      ∀ i : Fin proofSize, ∃ (P : RS97PlaneSet (ZMod p) m) (st : Fin 2 → ZMod p),
        MvPolynomial.eval st (honestProofTableRS97 H m E π P) =
          PCP.MRLowDegree.embedProofSymbol answerBits (π i) :=
  ⟨PCP.gridEmbeddingOfCardLe H m proofSize hgrid,
    honestProofTableRS97_degree_le H m _ π,
    honestProofTableRS97_isGloballyConsistentAtLeast_one H m hm2 _ π,
    fun i => honestProofTableRS97_decode H m hm2 _ π i⟩

end ProofTableRS97

end

end
end PCP.RazSafra
