import Games.FeigeKilian.McKayWormald.Truncation.Rectangle
import Games.FeigeKilian.McKayWormald.Loops.Probability

/-!
# McKay–Wormald: truncated loop-tail probability

The extraction of an ordered family of loops from a pairing with many loops does not use the
absence of triple links. This file carries it out on all truncated pairings
(`mckayWormaldTruncatedCarrier`), triple links included: the fraction of pairings that are truncated
and have more than `L` loops is at most `loopFamilyPairingProbability n d (L + 1)`. This bounds the
loop term in the estimate of the pairings outside the truncation region
(`Games.FeigeKilian.McKayWormald.Truncation.OutsideN123Scale`).
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- A truncated pairing with more than `L` loops has a set of `L + 1` loop-pair points. -/
lemma mckayWormaldTruncatedLoopTail_exists_subset {n d L : ℕ}
    {p : mckayWormaldTruncatedCarrier n d}
    (hL : mckayWormaldLoopPairCount p.1 > L) :
    ∃ s : Finset (Fin n × Fin d),
      s ⊆ mckayWormaldLoopPairFinset p.1 ∧ s.card = L + 1 := by
  have hle : L + 1 ≤ (mckayWormaldLoopPairFinset p.1).card := by
    unfold mckayWormaldLoopPairCount at hL
    omega
  obtain ⟨s, hs, hcard⟩ :=
    Finset.exists_subset_card_eq hle
  exact ⟨s, hs, hcard⟩

set_option maxHeartbeats 1200000 in
/-- A truncated pairing with more than `L` loops extends the partial pairing of some ordered
family of `L + 1` loops in distinct ports. -/
theorem mckayWormaldTruncatedLoopTail_implies_loopFamilyExtension
    {n d L : ℕ}
    {p : mckayWormaldTruncatedCarrier n d}
    (hL : mckayWormaldLoopPairCount p.1 > L) :
    ∃ P : LoopFamilyPattern n d (L + 1),
      pairingExtends (loopFamilyPartialPairing P) p.1 := by
  obtain ⟨s, hs, hscard⟩ :=
    mckayWormaldTruncatedLoopTail_exists_subset hL
  let p0 : FinitePairingOn (Fin n × Fin d) := p.1
  have hs0 : s ⊆ mckayWormaldLoopPairFinset p0 := by
    exact hs
  have hdisj : Disjoint s (s.image p0.1) := by
    apply Finset.disjoint_of_subset_left hs0
    apply Finset.disjoint_of_subset_right
      (Finset.image_subset_image hs0)
    exact mckayWormaldLoopPairFinset_disjoint_image p0
  let e : Fin (L + 1) ≃ {x // x ∈ s} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact hscard.symm)
  let z : LoopFamilyData n d (L + 1) := fun a =>
    let x := (e a).1
    (x.1, (x.2, (p0.1 x).2))
  have hz_cells : ∀ a, (z a).2.1 < (z a).2.2 := by
    intro a
    have hx := Finset.mem_filter.mp (hs (e a).2)
    have hcell : (p0.1 (e a).1).1 = (e a).1.1 := hx.2.1
    have hport : (e a).1 < p0.1 (e a).1 := hx.2.2
    rcases Prod.mk_lt_mk.mp hport with hcell' | hport'
    · exfalso
      exact lt_irrefl _ (hcell'.1.trans_eq hcell)
    · exact hport'.2
  have hz_points : Function.Injective (loopFamilyPointsRaw z) := by
    intro i j hij
    cases i with
    | inl i =>
        cases j with
        | inl j =>
            have hxy : (e i).1 = (e j).1 := by
              apply Prod.ext
              · exact congrArg Prod.fst hij
              · exact congrArg Prod.snd hij
            exact congrArg Sum.inl (e.injective (Subtype.ext hxy))
        | inr j =>
            exfalso
            have hxi : (e i).1 ∈ s := (e i).2
            have hxj : (e j).1 ∈ s := (e j).2
            have hcellj :
                (p0.1 (e j).1).1 = (e j).1.1 :=
              (Finset.mem_filter.mp (hs (e j).2)).2.1
            have hcross' :
                ((e j).1.1, (p0.1 (e j).1).2) = (e i).1 := by
              simpa [loopFamilyPointsRaw, z] using hij.symm
            have hcross_cell :
                (e j).1.1 = (e i).1.1 :=
              (Prod.ext_iff.mp hcross').1
            have hcross_port :
                (p0.1 (e j).1).2 = (e i).1.2 :=
              (Prod.ext_iff.mp hcross').2
            have hcross : p0.1 (e j).1 = (e i).1 := by
              apply Prod.ext
              · exact hcellj.trans hcross_cell
              · exact hcross_port
            exact Finset.disjoint_left.mp hdisj hxi
              (Finset.mem_image.mpr ⟨(e j).1, hxj, hcross⟩)
    | inr i =>
        cases j with
        | inl j =>
            exfalso
            have hxi : (e i).1 ∈ s := (e i).2
            have hxj : (e j).1 ∈ s := (e j).2
            have hcelli :
                (p0.1 (e i).1).1 = (e i).1.1 :=
              (Finset.mem_filter.mp (hs (e i).2)).2.1
            have hcross' :
                ((e i).1.1, (p0.1 (e i).1).2) = (e j).1 := by
              simpa [loopFamilyPointsRaw, z] using hij
            have hcross_cell :
                (e i).1.1 = (e j).1.1 :=
              (Prod.ext_iff.mp hcross').1
            have hcross_port :
                (p0.1 (e i).1).2 = (e j).1.2 :=
              (Prod.ext_iff.mp hcross').2
            have hcross : p0.1 (e i).1 = (e j).1 := by
              apply Prod.ext
              · exact hcelli.trans hcross_cell
              · exact hcross_port
            exact Finset.disjoint_left.mp hdisj hxj
              (Finset.mem_image.mpr ⟨(e i).1, hxi, hcross⟩)
        | inr j =>
            have hxi := Finset.mem_filter.mp (hs (e i).2)
            have hxj := Finset.mem_filter.mp (hs (e j).2)
            have hcelli :
                (p0.1 (e i).1).1 = (e i).1.1 := hxi.2.1
            have hcellj :
                (p0.1 (e j).1).1 = (e j).1.1 := hxj.2.1
            have hcell_eq :
                (e i).1.1 = (e j).1.1 := by
              simpa [loopFamilyPointsRaw, z] using
                congrArg Prod.fst hij
            have hport_eq :
                (p0.1 (e i).1).2 = (p0.1 (e j).1).2 := by
              simpa [loopFamilyPointsRaw, z] using
                congrArg Prod.snd hij
            have hmate : p0.1 (e i).1 = p0.1 (e j).1 := by
              apply Prod.ext
              · exact hcelli.trans (hcell_eq.trans hcellj.symm)
              · exact hport_eq
            have hxy : (e i).1 = (e j).1 :=
              mckayWormaldPairing_injective p0 hmate
            exact congrArg Sum.inr (e.injective (Subtype.ext hxy))
  let P : LoopFamilyPattern n d (L + 1) :=
    ⟨z, ⟨hz_cells, hz_points⟩⟩
  refine ⟨P, ?_⟩
  intro a
  cases hindex : loopFamilyIndex P a with
  | inl i =>
      have hleft :
          loopFamilyPoints P (Sum.inl i) = a.1 := by
        rw [← hindex]
        exact loopFamilyIndex_spec P a
      have hx := Finset.mem_filter.mp (hs (e i).2)
      have hcell :
          (p0.1 (e i).1).1 = (e i).1.1 := hx.2.1
      have hpair :
          p0.1 (e i).1 = loopFamilyPoints P (Sum.inr i) := by
        apply Prod.ext
        · exact hcell
        · rfl
      calc
        p.1.1 a.1 = p0.1 a.1 := rfl
        _ = p0.1 (loopFamilyPoints P (Sum.inl i)) :=
          congrArg p0.1 hleft.symm
        _ = p0.1 (e i).1 := by rfl
        _ = loopFamilyPoints P (Sum.inr i) := hpair
        _ = (loopFamilyPartialPairing P).mate a := by
          change loopFamilyPoints P (Sum.inr i) =
            loopFamilyPoints P
              (loopFamilyMateIndex (loopFamilyIndex P a))
          rw [hindex]
          rfl
  | inr i =>
      have hright :
          loopFamilyPoints P (Sum.inr i) = a.1 := by
        rw [← hindex]
        exact loopFamilyIndex_spec P a
      have hx := Finset.mem_filter.mp (hs (e i).2)
      have hcell :
          (p0.1 (e i).1).1 = (e i).1.1 := hx.2.1
      have hpair :
          p0.1 (e i).1 = loopFamilyPoints P (Sum.inr i) := by
        apply Prod.ext
        · exact hcell
        · rfl
      have hleft :
          loopFamilyPoints P (Sum.inl i) = (e i).1 := by
        rfl
      calc
        p.1.1 a.1 = p0.1 a.1 := rfl
        _ = p0.1 (loopFamilyPoints P (Sum.inr i)) :=
          congrArg p0.1 hright.symm
        _ = p0.1 (p0.1 (e i).1) := by rw [hpair]
        _ = (e i).1 := p0.property.1 _
        _ = loopFamilyPoints P (Sum.inl i) := hleft.symm
        _ = (loopFamilyPartialPairing P).mate a := by
          change loopFamilyPoints P (Sum.inl i) =
            loopFamilyPoints P
              (loopFamilyMateIndex (loopFamilyIndex P a))
          rw [hindex]
          rfl

/-- A truncated pairing with more than `L` loops contains `L + 1` loops in distinct ports. -/
theorem mckayWormaldTruncatedLoopTail_implies_rLoopPairsInDistinctPorts
    {n d L : ℕ}
    {p : mckayWormaldTruncatedCarrier n d}
    (hL : mckayWormaldLoopPairCount p.1 > L) :
    rLoopPairsInDistinctPorts (r := L + 1) p.1 := by
  obtain ⟨P, hP⟩ :=
    mckayWormaldTruncatedLoopTail_implies_loopFamilyExtension hL
  exact ⟨P, (loopFamilySemanticExtension_iff_pairingExtends).mpr hP⟩

set_option maxHeartbeats 800000 in
/-- The fraction of pairings that are truncated and have more than `L` loops is at most the
probability of `L + 1` loops in distinct ports. -/
theorem mckayWormaldTruncatedLoopTailProbability_le_loopFamilyPairingProbability
    {n d L : ℕ} :
    (Fintype.card
        {p : mckayWormaldTruncatedCarrier n d //
          mckayWormaldTruncatedLoopTailEvent (L := L) p} : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
      loopFamilyPairingProbability n d (L + 1) := by
  let f :
      {p : mckayWormaldTruncatedCarrier n d //
        mckayWormaldTruncatedLoopTailEvent (L := L) p} →
    {p : FinitePairingOn (Fin n × Fin d) //
        rLoopPairsInDistinctPorts (r := L + 1) p} := fun p =>
    ⟨p.1.1, by
      apply mckayWormaldTruncatedLoopTail_implies_rLoopPairsInDistinctPorts
      simpa [mckayWormaldTruncatedLoopTailEvent] using p.2⟩
  have hf : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    apply Subtype.ext
    simpa [f] using congrArg Subtype.val hpq
  have hcard := Fintype.card_le_of_injective f hf
  have hcardR :
      (Fintype.card
          {p : mckayWormaldTruncatedCarrier n d //
            mckayWormaldTruncatedLoopTailEvent (L := L) p} : ℝ) ≤
        (Fintype.card
            {p : FinitePairingOn (Fin n × Fin d) //
              rLoopPairsInDistinctPorts (r := L + 1) p} : ℝ) := by
    exact_mod_cast hcard
  exact div_le_div_of_nonneg_right hcardR (Nat.cast_nonneg _)

end
end
end Games.FeigeKilian
