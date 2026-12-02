import Games.FeigeKilian.McKayWormald.Truncation.OutsideTail

/-!
# McKay--Wormald: the complement of the pairings with no triple link

A pairing with no triple link (`mckayWormaldNoTripleCarrier`) is a truncated pairing whose
triple-link count is zero. This file identifies that set with the zero-count fiber of the
truncated pairings and partitions all pairings into three parts: truncated with no triple link,
not truncated, and truncated with at least one triple link. It also records what the last two
parts force: one of the two high-multiplicity cases of Lemma 3.2, respectively three parallel
links between two distinct vertices.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The pairings with no triple link are the truncated pairings whose triple-link count is zero. -/
noncomputable def mckayWormaldNoTripleEquivZero (n d : ℕ) :
    mckayWormaldNoTripleCarrier n d ≃
      {p : mckayWormaldTruncatedCarrier n d //
        mckayWormaldTripleLinkCount p.1 = 0} where
  toFun p := ⟨p.1, p.2⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv p := by rfl
  right_inv p := by rfl

/-- The number of pairings is the number with no triple link, plus the number that are not
truncated, plus the number that are truncated and have at least one triple link. -/
theorem mckayWormaldNoTripleCarrier_card_partition (n d : ℕ) :
    Fintype.card (FinitePairingOn (Fin n × Fin d)) =
      Fintype.card (mckayWormaldNoTripleCarrier n d) +
        Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
          ¬ mckayWormaldTruncated p} +
        Fintype.card {p : mckayWormaldTruncatedCarrier n d //
          mckayWormaldTripleLinkCount p.1 ≠ 0} := by
  have hT :
      Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
          ¬ mckayWormaldTruncated p} =
        Fintype.card (FinitePairingOn (Fin n × Fin d)) -
          Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
            mckayWormaldTruncated p} :=
    Fintype.card_subtype_compl (mckayWormaldTruncated (n := n) (d := d))
  have hZ :
      Fintype.card {p : mckayWormaldTruncatedCarrier n d //
          mckayWormaldTripleLinkCount p.1 ≠ 0} =
        Fintype.card (mckayWormaldTruncatedCarrier n d) -
          Fintype.card {p : mckayWormaldTruncatedCarrier n d //
            mckayWormaldTripleLinkCount p.1 = 0} :=
    Fintype.card_subtype_compl (fun p : mckayWormaldTruncatedCarrier n d =>
      mckayWormaldTripleLinkCount p.1 = 0)
  have hNcard := Fintype.card_congr (mckayWormaldNoTripleEquivZero n d)
  have hB :
      Fintype.card (mckayWormaldTruncatedCarrier n d) ≤
        Fintype.card (FinitePairingOn (Fin n × Fin d)) :=
    Fintype.card_subtype_le (mckayWormaldTruncated (n := n) (d := d))
  have hC :
      Fintype.card {p : mckayWormaldTruncatedCarrier n d //
          mckayWormaldTripleLinkCount p.1 = 0} ≤
        Fintype.card (mckayWormaldTruncatedCarrier n d) :=
    Fintype.card_subtype_le (fun p : mckayWormaldTruncatedCarrier n d =>
      mckayWormaldTripleLinkCount p.1 = 0)
  simp only [mckayWormaldTruncatedCarrier] at hNcard hZ hB hC ⊢
  omega

/-- A truncated pairing with at least one triple link has three parallel links between two distinct
vertices (`threeParallelLinksInDistinctCells`). -/
theorem mckayWormaldPositiveTriple_implies_threeParallelLinksInDistinctCells
    {n d : ℕ} (p : mckayWormaldTruncatedCarrier n d)
    (hpos : mckayWormaldTripleLinkCount p.1 ≠ 0) :
    threeParallelLinksInDistinctCells p.1 := by
  have hcard : 0 < (mckayWormaldTripleLinkFinset p.1).card := by
    simpa [mckayWormaldTripleLinkCount] using Nat.pos_of_ne_zero hpos
  obtain ⟨uv, huv_mem⟩ := Finset.card_pos.mp hcard
  have huv := Finset.mem_filter.mp huv_mem
  have hlt : uv.1 < uv.2 := huv.2.1
  have hmult : pairingCellMultiplicity p.1 uv.1 uv.2 = 3 := huv.2.2
  refine ⟨(tripleLinkCellPairData p.1 uv.1 uv.2 hmult).1.1,
    (tripleLinkCellPairData p.1 uv.1 uv.2 hmult).1.2,
    (tripleLinkCellPairData p.1 uv.1 uv.2 hmult).2.1,
    (tripleLinkCellPairData p.1 uv.1 uv.2 hmult).2.2, ?_, ?_, ?_, ?_⟩
  · exact ne_of_lt hlt
  · exact tripleLinkCellPairData_left_injective p.1 uv.1 uv.2 hmult
  · exact tripleLinkCellPairData_right_injective p.1 uv.1 uv.2 hmult
  · intro i
    exact tripleLinkCellPairData_pair_eval p.1 uv.1 uv.2 hmult i

/-- A pairing that is not truncated has a vertex `v` with at least three half-edges at `v` paired
within `v` (hence two loops at `v`), or two vertices `u < v` with at least four links between
them. These are the two multiplicity cases excluded in Lemma 3.2. -/
theorem mckayWormald_not_truncated_implies_high_multiplicity_case
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (h : ¬ mckayWormaldTruncated p) :
    (∃ v : Fin n, 3 ≤ pairingCellMultiplicity p v v) ∨
      (∃ u v : Fin n, u < v ∧ 4 ≤ pairingCellMultiplicity p u v) := by
  by_contra hnot
  push Not at hnot
  apply h
  constructor
  · intro v
    have hv := hnot.1 v
    omega
  · intro u v huv
    have huv' := hnot.2 u v
    omega

end
end
end Games.FeigeKilian
