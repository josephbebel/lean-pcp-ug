import PCP.MRLowDegree.Section7.Lemma73.Carrier
import PCP.MRLowDegree.Section7.Selection.CliqueCandidate
import PCP.MRLowDegree.Section8.FixedCore

/-!
# Moshkovitz–Raz Lemma 7.3 for a large graph component

Lemma 7.3 of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*, in its
carrier form (`Lemma73Carrier.largeClique_to_polynomial`) gives, for a clique `U` in the
off-diagonal consistency graph above the density threshold of §7.3, a single ambient polynomial
`Q` of total degree `≤ 2d` explaining every clique member on its carrier
(`plowDimFixedCoreSection8PairExplains`).

This file applies it to the large components of a graph partition, in the form required by the
`hlarge` hypothesis in `PCP.MRLowDegree.Section7.Selection.FieldDischarge`:

```
∀ i ∈ largePartFinset (graphComponentPart Efinal) (δPair/4),
  ∃ P, CandidateDegreeBound (k) d0 P ∧
    ∀ h, graphComponentPart Efinal h = i → plowDimFixedCoreSection8PairExplains … P h
```

The proof takes `U := i` (the large component). The clique property comes from
`rawConsistency_of_offDiagonal_component_clique` (each component of the partition
`ComponentGraphPartitionResult` is a clique), the density hypothesis from the strict density
`(2d/|F| + 1/|K|)·|V| < |i|` of a large part (`largeComponent_density_gt`), and
`CandidateDegreeBound` from `Q.totalDegree ≤ 2·(k·d₀) = 2·k·d₀`.

The conclusion is stated directly on the original represented indices; unlike
`representedHyperplane_largeCliqueCandidateProvider_with_degree_directionQuotient`, no
product-graph re-indexing or change of chart is involved.
-/

namespace PCP.MRLowDegree
section

namespace Lemma73Carrier

open DHK PCP.Graph Section8.FixedCore.FlatIndexed

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ]
variable {k : ℕ}
variable [Fintype (PlowDimRepresentedHyperplaneIndex K F k)]
variable [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
variable [DecidableEq (PlowDimRepresentedHyperplaneIndex K F k)]

omit [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ]
  [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
  [DecidableEq (PlowDimRepresentedHyperplaneIndex K F k)] in
/--
**Strict density of a large component** (original graph, no product re-indexing).

A part `i` selected as a large part at a strictly-positive threshold `θ`, with a
density threshold `threshold < θ`, has strictly larger relative cardinality than
`threshold`: `threshold < |i| / |V|`.  This is the original-graph (non-product)
analogue of `componentPart_density_gt_of_mem_largePartFinset`. -/
theorem largeComponent_density_gt
    {Efinal :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop}
    {i : Finset (PlowDimRepresentedHyperplaneIndex K F k)} {threshold θ : ℝ}
    (hthreshold_nonneg : 0 ≤ threshold)
    (hthreshold : threshold < θ)
    (hi : i ∈ largePartFinset (graphComponentPart Efinal) θ) :
    threshold <
      (i.card : ℝ) /
        (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) := by
  classical
  have hmass : θ ≤ partMass (graphComponentPart Efinal) i :=
    (Finset.mem_filter.mp hi).2
  have hpos : 0 < partMass (graphComponentPart Efinal) i :=
    (hthreshold_nonneg.trans_lt hthreshold).trans_le hmass
  rcases exists_vertex_of_graphComponentPart_partMass_pos
      (E := Efinal) (i := i) hpos with ⟨v, hv⟩
  have hdens :
      partMass (graphComponentPart Efinal) i =
        (i.card : ℝ) /
          (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) := by
    have hkey :=
      partMass_graphComponentPart_eq_component_card_div (E := Efinal) v
    have hcard : (graphComponentFinset Efinal v).card = i.card := by
      rw [show graphComponentFinset Efinal v = graphComponentPart Efinal v from rfl, hv]
    rw [hcard] at hkey
    rw [hv] at hkey
    exact hkey
  rw [← hdens]
  exact hthreshold.trans_le hmass

omit [DecidableEq (PlowDimRepresentedHyperplaneIndex K F k)] in
/--
**Lemma 7.3 for the large components of a partition (the form used in Section 8).**

Let `localPolynomial` be a family of local decoders of total degree `≤ k·d₀` (`hdeg`) that is
carrier-determined (`hsameCarrier`), and let `R` be a graph partition of the off-diagonal
consistency graph. Under the threshold hypotheses `hlargeCliqueThreshold` and
`hthreshold_cardF`, every component `i` that is a large part at scale `δPair/4` admits a single
ambient polynomial `P` with `CandidateDegreeBound k d0 P` that explains every vertex of `i`
(`plowDimFixedCoreSection8PairExplains`).

The proof applies `largeClique_to_polynomial` with `U := i`: the clique property comes from `R`,
the density from the large-part threshold, and the degree bound from
`Q.totalDegree ≤ 2·(k·d₀)`. -/
theorem largeClique_componentProvider
    {d0 : ℕ}
    -- `k ≥ 1`; Lemma 7.3 is proved with `k = n + 1`.
    (hk : 1 ≤ k)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (hdeg : ∀ i, (localPolynomial i).totalDegree ≤ k * d0)
    (hsameCarrier :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := k) localPolynomial)
    {Efinal :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop}
    {α δPair : ℝ}
    (hlargeCliqueThreshold :
      ((2 * (k * d0) : ℕ) : ℝ) /
            (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) +
          1 / (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) <
        δPair / 4)
    (hthreshold_cardF :
      (((2 * (k * d0) : ℕ) : ℝ) / (Fintype.card F : ℝ) +
            1 / (Fintype.card K : ℝ)) ≤
        ((2 * (k * d0) : ℕ) : ℝ) /
              (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) +
            1 / (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ))
    (R :
      ComponentGraphPartitionResult
        (plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial)
        Efinal α) :
    ∀ i : Finset (PlowDimRepresentedHyperplaneIndex K F k),
      i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
        ∃ P : MvPolynomial (Fin (k + 1)) F,
          CandidateDegreeBound (F := F) k d0 P ∧
            ∀ h : PlowDimRepresentedHyperplaneIndex K F k,
              graphComponentPart Efinal h = i →
                plowDimFixedCoreSection8PairExplains
                  (K := K) (F := F) (k := k) localPolynomial P h := by
  classical
  intro i hi
  -- The MR threshold makes the large-part scale `δPair/4` strictly positive.
  have hθ_pos : 0 < δPair / 4 := by
    have hleft_nonneg :
        (0 : ℝ) ≤
          ((2 * (k * d0) : ℕ) : ℝ) /
              (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) +
            1 / (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) := by
      positivity
    exact hleft_nonneg.trans_lt hlargeCliqueThreshold
  -- Component is a clique in the off-diagonal consistency graph (MR partition).
  have hclique :
      ∀ s ∈ i, ∀ t ∈ i, s ≠ t →
        plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := k) localPolynomial s t := by
    have hraw :
        ∀ u v : PlowDimRepresentedHyperplaneIndex K F k,
          u ∈ i → v ∈ i → u ≠ v →
            plowDimFixedCoreSection8Consistent
              (K := K) (F := F) (k := k) localPolynomial u v :=
      ComponentLargeClique.rawConsistency_of_offDiagonal_component_clique
        (Efinal := Efinal) (i := i)
        (Consistent :=
          plowDimFixedCoreSection8Consistent
            (K := K) (F := F) (k := k) localPolynomial)
        hθ_pos hi
        (fun _u _v huv =>
          plowDimFixedCoreSection8Consistent_symm
            (K := K) (F := F) (k := k) huv)
        (fun u v hu hv hne =>
          R.clique u v (hu.trans hv.symm) hne)
    exact fun s hs t ht hst => hraw s t hs ht hst
  -- Density: the §7.3 threshold `(2d/|F| + 1/|K|)·|V| < |i|`.
  have hlarge :
      (((2 * (k * d0) : ℕ) : ℝ) / (Fintype.card F : ℝ) +
            1 / (Fintype.card K : ℝ)) *
          (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) <
        (i.card : ℝ) := by
    have hV_pos :
        (0 : ℝ) <
          (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) := by
      exact_mod_cast
        (Fintype.card_pos_iff.mpr inferInstance :
          0 < Fintype.card (PlowDimRepresentedHyperplaneIndex K F k))
    -- Strict density at the (≤) field threshold.
    have hfieldthreshold_lt :
        ((2 * (k * d0) : ℕ) : ℝ) / (Fintype.card F : ℝ) +
            1 / (Fintype.card K : ℝ) < δPair / 4 :=
      hthreshold_cardF.trans_lt hlargeCliqueThreshold
    have hfieldthreshold_nonneg :
        (0 : ℝ) ≤
          ((2 * (k * d0) : ℕ) : ℝ) / (Fintype.card F : ℝ) +
            1 / (Fintype.card K : ℝ) := by
      positivity
    have hdens :=
      largeComponent_density_gt
        (Efinal := Efinal) (i := i)
        (threshold :=
          ((2 * (k * d0) : ℕ) : ℝ) / (Fintype.card F : ℝ) +
            1 / (Fintype.card K : ℝ))
        (θ := δPair / 4) hfieldthreshold_nonneg hfieldthreshold_lt hi
    exact (lt_div_iff₀ hV_pos).1 hdens
  -- Apply Lemma 7.3 with `U := i`, `d := k·d₀`.
  obtain ⟨Q, hQdeg, hQexpl⟩ :=
    largeClique_to_polynomial
      (K := K) (F := F) (k := k) (localPolynomial := localPolynomial)
      (d := k * d0) hk hdeg hsameCarrier (U := i) hclique hlarge
  refine ⟨Q, ?_, ?_⟩
  · -- `deg Q ≤ 2·(k·d₀) = 2·k·d₀ = CandidateDegreeBound`.
    show Q.totalDegree ≤ 2 * k * d0
    calc Q.totalDegree ≤ 2 * (k * d0) := hQdeg
      _ = 2 * k * d0 := by ring
  · intro h hh
    -- `graphComponentPart Efinal h = i ⟹ h ∈ i`.
    have hhi : h ∈ i := by
      rw [← hh]
      exact (mem_graphComponentFinset_iff (E := Efinal) (v := h) (w := h)).2
        (graphReach_refl Efinal h)
    exact hQexpl h hhi

end

end Lemma73Carrier

end
end PCP.MRLowDegree
