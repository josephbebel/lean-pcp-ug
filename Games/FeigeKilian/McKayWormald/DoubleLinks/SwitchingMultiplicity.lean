import Games.FeigeKilian.McKayWormald.DoubleLinks.Switching
import Games.FeigeKilian.McKayWormald.Loops.Switching

/-!
# McKay--Wormald: the effect of a `d`-switching and its incidence counts

A `d`-switching (`mckayWormaldDSwitching`) removes a double link. Its eight labelled points have
old pairs `p1p5`, `p2p6`, `p3p7`, `p4p8` and new pairs `p1p2`, `p3p4`, `p5p6`, `p7p8`, with
`p2, p3` in a cell `B`, `p6, p7` in a cell `C`, and the cells `A, B, D, A', C, D'` of
`p1, p2, p4, p5, p6, p8` distinct. This file proves:

* how the switching changes the cell multiplicities: `B–C` drops by two, `A–A'` and `D–D'` by
  one, `A–B`, `B–D`, `A'–C`, `C–D'` rise by one, and a cell pair joined by none of the old or new
  pairs is unchanged; hence, under the multiplicity conditions of a valid switching, it
  preserves the loop and triple-link counts and lowers the double-link count by one, maps
  truncated configurations to truncated configurations, and maps the class `i` to
  `mckayWormaldClassIndexDoublePred i`;
* that the reverse switching undoes it, giving a bijection between forward switchings out of the
  class `i` and reverse switchings out of its double-link predecessor
  (`mckayWormaldDSwitchingClassFiberEquiv`);
* upper and lower bounds on the number of forward and reverse switchings at a configuration,
  by counting initial choices and subtracting the choices that violate a condition;
* the resulting two-sided bounds on the ratio of the class sizes
  (`mckayWormaldDSwitching_adjacentClass_ratio_le` and
  `mckayWormaldDSwitching_adjacentClass_ratio_ge`).

A class index `i` records the numbers `ℓ = i.1` of loops, `δ = i.2.1` of double links and
`t = i.2.2` of triple links; `C_i` is the corresponding class, `i'` is
`mckayWormaldClassIndexDoublePred i`, and `R = n d - 2 ℓ - 4 δ`.

The setting is the configuration-class argument of McKay and Wormald, *Asymptotic enumeration by
degree sequence of graphs with degrees `o(n^(1/2))`*, Section 3.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- Under the forward `d`-switching hypotheses (distinct labelled points, old pairs `p1p5`, `p2p6`,
`p3p7`, `p4p8`, `p2,p3` in one cell `B`, `p6,p7` in one cell `C`, six distinct cells),
the multiplicity of the cell pair `B–C` drops by two. -/
theorem mckayWormaldDSwitching_pairingCellMultiplicity_B_to_C
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (p1 p2 p3 p4 p5 p6 p7 p8 : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8))
    (h15 : q.1 p1 = p5) (h26 : q.1 p2 = p6)
    (h37 : q.1 p3 = p7) (h48 : q.1 p4 = p8)
    (hB : p2.1 = p3.1) (hC : p6.1 = p7.1)
    (hcells : mckayWormaldDSwitchingSixCellsDistinct p1 p2 p3 p4 p5 p6 p7 p8) :
    pairingCellMultiplicity
          (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
            hpoints h15 h26 h37 h48) p2.1 p6.1 + 2 =
      pairingCellMultiplicity q p2.1 p6.1 := by
  let r := mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
    hpoints h15 h26 h37 h48
  have hB1 : p2.1 ≠ p1.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (0 : Fin 6)) (by decide))
  have hB4 : p2.1 ≠ p4.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (2 : Fin 6)) (by decide))
  have hB5 : p2.1 ≠ p5.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (3 : Fin 6)) (by decide))
  have hBC : p2.1 ≠ p6.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (4 : Fin 6)) (by decide))
  have hB8 : p2.1 ≠ p8.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (5 : Fin 6)) (by decide))
  have h16 : p1.1 ≠ p6.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (0 : Fin 6)) (j := (4 : Fin 6)) (by decide))
  have h46 : p4.1 ≠ p6.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (2 : Fin 6)) (j := (4 : Fin 6)) (by decide))
  have hB8 : p2.1 ≠ p8.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (5 : Fin 6)) (by decide))
  have hp23 : p2 ≠ p3 := by
    simpa [mckayWormaldDSwitchingPointMap] using
      (mckayWormaldDSwitchingPointMap_ne hpoints
        (i := (1 : Fin 8)) (j := (2 : Fin 8)) (by decide))
  have hport23 : p2.2 ≠ p3.2 := by
    intro h
    apply hp23
    apply Prod.ext
    · exact hB
    · exact h
  have hr2 : r.1 p2 = p1 := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 p2 = p1
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8 hpoints 1
  have hr3 : r.1 p3 = p4 := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 p3 = p4
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8 hpoints 2
  have hnotrange (i : Fin d) (hi2 : i ≠ p2.2) (hi3 : i ≠ p3.2) :
      (p2.1, i) ∉ Set.range
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8) := by
    intro hrange
    rcases hrange with ⟨j, hj⟩
    fin_cases j
    · have hj' : p1 = (p2.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hB1 (congrArg Prod.fst hj').symm
    · have hj' : p2 = (p2.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hi2 (congrArg Prod.snd hj').symm
    · have hj' : p3 = (p2.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hi3 (congrArg Prod.snd hj').symm
    · have hj' : p4 = (p2.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hB4 (congrArg Prod.fst hj').symm
    · have hj' : p5 = (p2.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hB5 (congrArg Prod.fst hj').symm
    · have hj' : p6 = (p2.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hBC (congrArg Prod.fst hj').symm
    · have hj' : p7 = (p2.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hBC (hC.trans (congrArg Prod.fst hj')).symm
    · have hj' : p8 = (p2.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hB8 (congrArg Prod.fst hj').symm
  have hqpoint (i : Fin d) (hi2 : i ≠ p2.2) (hi3 : i ≠ p3.2) :
      r.1 (p2.1, i) = q.1 (p2.1, i) := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8
        (p2.1, i) = q.1 (p2.1, i)
    simp [mckayWormaldDSwitchingMate, hnotrange i hi2 hi3]
  let sR : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (r.1 (p2.1, i)).1 = p6.1)
  let sQ : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (q.1 (p2.1, i)).1 = p6.1)
  have hsR : sR = (sQ.erase p2.2).erase p3.2 := by
    ext i
    simp only [sR, sQ, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    by_cases hi2 : i = p2.2
    · subst i
      have hr2' : r.1 (p2.1, p2.2) = p1 := by simpa using hr2
      simp [hr2', h16, hport23]
    by_cases hi3 : i = p3.2
    · subst i
      have hp3point : (p2.1, p3.2) = p3 := by
        apply Prod.ext
        · exact hB
        · rfl
      have hr3' : r.1 (p2.1, p3.2) = p4 := by
        rw [hp3point]
        exact hr3
      simp [hr3', h46]
    · have hq := hqpoint i hi2 hi3
      simp [hq, hi2, hi3]
  have hp2mem : p2.2 ∈ sQ := by
    simp only [sQ, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa using congrArg Prod.fst h26
  have hp3mem : p3.2 ∈ sQ := by
    simp only [sQ, Finset.mem_filter, Finset.mem_univ, true_and]
    have hp3point : (p2.1, p3.2) = p3 := by
      apply Prod.ext
      · exact hB
      · rfl
    rw [hp3point, h37, hC]
  have hp3erase : p3.2 ∈ sQ.erase p2.2 := by
    rw [Finset.mem_erase]
    exact ⟨Ne.symm hport23, hp3mem⟩
  have hcardR : pairingCellMultiplicity r p2.1 p6.1 = sR.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sR]
    exact Fintype.card_subtype _
  have hcardQ : pairingCellMultiplicity q p2.1 p6.1 = sQ.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  rw [hcardR, hsR, hcardQ]
  have hfirst : (sQ.erase p2.2).card + 1 = sQ.card :=
    Finset.card_erase_add_one hp2mem
  have hsecond : ((sQ.erase p2.2).erase p3.2).card + 1 =
      (sQ.erase p2.2).card := Finset.card_erase_add_one hp3erase
  omega

/-- Under the forward `d`-switching hypotheses (distinct labelled points, old pairs `p1p5`, `p2p6`,
`p3p7`, `p4p8`, `p2,p3` in one cell `B`, `p6,p7` in one cell `C`, six distinct cells),
the multiplicity of `A–B` rises by one. -/
theorem mckayWormaldDSwitching_pairingCellMultiplicity_A_to_B
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (p1 p2 p3 p4 p5 p6 p7 p8 : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8))
    (h15 : q.1 p1 = p5) (h26 : q.1 p2 = p6)
    (h37 : q.1 p3 = p7) (h48 : q.1 p4 = p8)
    (hB : p2.1 = p3.1) (hC : p6.1 = p7.1)
    (hcells : mckayWormaldDSwitchingSixCellsDistinct p1 p2 p3 p4 p5 p6 p7 p8) :
    pairingCellMultiplicity
          (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
            hpoints h15 h26 h37 h48) p1.1 p2.1 =
      pairingCellMultiplicity q p1.1 p2.1 + 1 := by
  let r := mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
    hpoints h15 h26 h37 h48
  have hA2 : p1.1 ≠ p2.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (0 : Fin 6)) (j := (1 : Fin 6)) (by decide))
  have hA4 : p1.1 ≠ p4.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (0 : Fin 6)) (j := (2 : Fin 6)) (by decide))
  have hA5 : p1.1 ≠ p5.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (0 : Fin 6)) (j := (3 : Fin 6)) (by decide))
  have hA6 : p1.1 ≠ p6.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (0 : Fin 6)) (j := (4 : Fin 6)) (by decide))
  have hA8 : p1.1 ≠ p8.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (0 : Fin 6)) (j := (5 : Fin 6)) (by decide))
  have h5B : p5.1 ≠ p2.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (3 : Fin 6)) (j := (1 : Fin 6)) (by decide))
  have hr1 : r.1 p1 = p2 := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 p1 = p2
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8 hpoints 0
  have hnotrange (i : Fin d) (hi : i ≠ p1.2) :
      (p1.1, i) ∉ Set.range
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8) := by
    intro hrange
    rcases hrange with ⟨j, hj⟩
    fin_cases j
    · have hj' : p1 = (p1.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hi (congrArg Prod.snd hj').symm
    · have hj' : p2 = (p1.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hA2 (congrArg Prod.fst hj').symm
    · have hj' : p3 = (p1.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hA2 (hB.trans (congrArg Prod.fst hj')).symm
    · have hj' : p4 = (p1.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hA4 (congrArg Prod.fst hj').symm
    · have hj' : p5 = (p1.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hA5 (congrArg Prod.fst hj').symm
    · have hj' : p6 = (p1.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hA6 (congrArg Prod.fst hj').symm
    · have hj' : p7 = (p1.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hA6 (hC.trans (congrArg Prod.fst hj')).symm
    · have hj' : p8 = (p1.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hA8 (congrArg Prod.fst hj').symm
  have hqpoint (i : Fin d) (hi : i ≠ p1.2) :
      r.1 (p1.1, i) = q.1 (p1.1, i) := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8
        (p1.1, i) = q.1 (p1.1, i)
    simp [mckayWormaldDSwitchingMate, hnotrange i hi]
  let sR : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (r.1 (p1.1, i)).1 = p2.1)
  let sQ : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (q.1 (p1.1, i)).1 = p2.1)
  have hsR : sR = insert p1.2 sQ := by
    ext i
    simp only [sR, sQ, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    by_cases hi : i = p1.2
    · subst i
      have hr1' : r.1 (p1.1, p1.2) = p2 := by simpa using hr1
      simp [hr1']
    · have hq := hqpoint i hi
      simp [hq, hi]
  have hnotmem : p1.2 ∉ sQ := by
    simp only [sQ, Finset.mem_filter, Finset.mem_univ, true_and]
    have hq1 : q.1 (p1.1, p1.2) = p5 := by simpa using h15
    rw [hq1]
    exact h5B
  have hcardR : pairingCellMultiplicity r p1.1 p2.1 = sR.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sR]
    exact Fintype.card_subtype _
  have hcardQ : pairingCellMultiplicity q p1.1 p2.1 = sQ.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  rw [hcardR, hsR, Finset.card_insert_of_notMem hnotmem, hcardQ]

/-- Under the forward `d`-switching hypotheses (distinct labelled points, old pairs `p1p5`, `p2p6`,
`p3p7`, `p4p8`, `p2,p3` in one cell `B`, `p6,p7` in one cell `C`, six distinct cells),
the multiplicity of `B–D` rises by one. -/
theorem mckayWormaldDSwitching_pairingCellMultiplicity_B_to_D
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (p1 p2 p3 p4 p5 p6 p7 p8 : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8))
    (h15 : q.1 p1 = p5) (h26 : q.1 p2 = p6)
    (h37 : q.1 p3 = p7) (h48 : q.1 p4 = p8)
    (hB : p2.1 = p3.1) (hC : p6.1 = p7.1)
    (hcells : mckayWormaldDSwitchingSixCellsDistinct p1 p2 p3 p4 p5 p6 p7 p8) :
    pairingCellMultiplicity
          (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
            hpoints h15 h26 h37 h48) p2.1 p4.1 =
      pairingCellMultiplicity q p2.1 p4.1 + 1 := by
  let r := mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
    hpoints h15 h26 h37 h48
  have hB1 : p2.1 ≠ p1.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (0 : Fin 6)) (by decide))
  have hB4 : p2.1 ≠ p4.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (2 : Fin 6)) (by decide))
  have hB5 : p2.1 ≠ p5.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (3 : Fin 6)) (by decide))
  have hBC : p2.1 ≠ p6.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (4 : Fin 6)) (by decide))
  have hB8 : p2.1 ≠ p8.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (5 : Fin 6)) (by decide))
  have hp23 : p2 ≠ p3 := by
    simpa [mckayWormaldDSwitchingPointMap] using
      (mckayWormaldDSwitchingPointMap_ne hpoints
        (i := (1 : Fin 8)) (j := (2 : Fin 8)) (by decide))
  have hport23 : p2.2 ≠ p3.2 := by
    intro h
    apply hp23
    apply Prod.ext
    · exact hB
    · exact h
  have h14 : p1.1 ≠ p4.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (0 : Fin 6)) (j := (2 : Fin 6)) (by decide))
  have h46 : p4.1 ≠ p6.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (2 : Fin 6)) (j := (4 : Fin 6)) (by decide))
  have h7D : p7.1 ≠ p4.1 := by
    intro h
    apply h46
    exact (hC.trans h).symm
  have hr2 : r.1 p2 = p1 := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 p2 = p1
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8 hpoints 1
  have hr3 : r.1 p3 = p4 := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 p3 = p4
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8 hpoints 2
  have hnotrange (i : Fin d) (hi2 : i ≠ p2.2) (hi3 : i ≠ p3.2) :
      (p2.1, i) ∉ Set.range
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8) := by
    intro hrange
    rcases hrange with ⟨j, hj⟩
    fin_cases j
    · have hj' : p1 = (p2.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hB1 (congrArg Prod.fst hj').symm
    · have hj' : p2 = (p2.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hi2 (congrArg Prod.snd hj').symm
    · have hj' : p3 = (p2.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hi3 (congrArg Prod.snd hj').symm
    · have hj' : p4 = (p2.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hB4 (congrArg Prod.fst hj').symm
    · have hj' : p5 = (p2.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hB5 (congrArg Prod.fst hj').symm
    · have hj' : p6 = (p2.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hBC (congrArg Prod.fst hj').symm
    · have hj' : p7 = (p2.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hBC (hC.trans (congrArg Prod.fst hj')).symm
    · have hj' : p8 = (p2.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hB8 (congrArg Prod.fst hj').symm
  have hqpoint (i : Fin d) (hi2 : i ≠ p2.2) (hi3 : i ≠ p3.2) :
      r.1 (p2.1, i) = q.1 (p2.1, i) := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8
        (p2.1, i) = q.1 (p2.1, i)
    simp [mckayWormaldDSwitchingMate, hnotrange i hi2 hi3]
  let sR : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (r.1 (p2.1, i)).1 = p4.1)
  let sQ : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (q.1 (p2.1, i)).1 = p4.1)
  have hsR : sR = insert p3.2 sQ := by
    ext i
    simp only [sR, sQ, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    by_cases hi2 : i = p2.2
    · subst i
      have hr2' : r.1 (p2.1, p2.2) = p1 := by simpa using hr2
      have hq2D : (q.1 p2).1 ≠ p4.1 := by
        rw [h26]
        exact Ne.symm h46
      simp [hr2', h14, hq2D, hport23]
    by_cases hi3 : i = p3.2
    · subst i
      have hp3point : (p2.1, p3.2) = p3 := by
        apply Prod.ext
        · exact hB
        · rfl
      have hr3' : r.1 (p2.1, p3.2) = p4 := by
        rw [hp3point]
        exact hr3
      simp [hr3']
    · have hq := hqpoint i hi2 hi3
      simp [hq, hi3]
  have hnotmem : p3.2 ∉ sQ := by
    simp only [sQ, Finset.mem_filter, Finset.mem_univ, true_and]
    have hp3point : (p2.1, p3.2) = p3 := by
      apply Prod.ext
      · exact hB
      · rfl
    rw [hp3point, h37]
    exact h7D
  have hcardR : pairingCellMultiplicity r p2.1 p4.1 = sR.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sR]
    exact Fintype.card_subtype _
  have hcardQ : pairingCellMultiplicity q p2.1 p4.1 = sQ.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  rw [hcardR, hsR, Finset.card_insert_of_notMem hnotmem, hcardQ]

/-- Under the forward `d`-switching hypotheses (distinct labelled points, old pairs `p1p5`, `p2p6`,
`p3p7`, `p4p8`, `p2,p3` in one cell `B`, `p6,p7` in one cell `C`, six distinct cells),
the multiplicity of `A'–C` rises by one. -/
theorem mckayWormaldDSwitching_pairingCellMultiplicity_Aprime_to_C
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (p1 p2 p3 p4 p5 p6 p7 p8 : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8))
    (h15 : q.1 p1 = p5) (h26 : q.1 p2 = p6)
    (h37 : q.1 p3 = p7) (h48 : q.1 p4 = p8)
    (hB : p2.1 = p3.1) (hC : p6.1 = p7.1)
    (hcells : mckayWormaldDSwitchingSixCellsDistinct p1 p2 p3 p4 p5 p6 p7 p8) :
    pairingCellMultiplicity
          (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
            hpoints h15 h26 h37 h48) p5.1 p6.1 =
      pairingCellMultiplicity q p5.1 p6.1 + 1 := by
  let r := mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
    hpoints h15 h26 h37 h48
  have hE1 : p5.1 ≠ p1.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (3 : Fin 6)) (j := (0 : Fin 6)) (by decide))
  have hE2 : p5.1 ≠ p2.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (3 : Fin 6)) (j := (1 : Fin 6)) (by decide))
  have hE4 : p5.1 ≠ p4.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (3 : Fin 6)) (j := (2 : Fin 6)) (by decide))
  have hEC : p5.1 ≠ p6.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (3 : Fin 6)) (j := (4 : Fin 6)) (by decide))
  have hE8 : p5.1 ≠ p8.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (3 : Fin 6)) (j := (5 : Fin 6)) (by decide))
  have h1C : p1.1 ≠ p6.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (0 : Fin 6)) (j := (4 : Fin 6)) (by decide))
  have hr5 : r.1 p5 = p6 := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 p5 = p6
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8 hpoints 4
  have hq5 : q.1 p5 = p1 := by
    have h := q.property.1 p1
    rw [h15] at h
    exact h
  have hnotrange (i : Fin d) (hi : i ≠ p5.2) :
      (p5.1, i) ∉ Set.range
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8) := by
    intro hrange
    rcases hrange with ⟨j, hj⟩
    fin_cases j
    · have hj' : p1 = (p5.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hE1 (congrArg Prod.fst hj').symm
    · have hj' : p2 = (p5.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hE2 (congrArg Prod.fst hj').symm
    · have hj' : p3 = (p5.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hE2 (hB.trans (congrArg Prod.fst hj')).symm
    · have hj' : p4 = (p5.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hE4 (congrArg Prod.fst hj').symm
    · have hj' : p5 = (p5.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hi (congrArg Prod.snd hj').symm
    · have hj' : p6 = (p5.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hEC (congrArg Prod.fst hj').symm
    · have hj' : p7 = (p5.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hEC (hC.trans (congrArg Prod.fst hj')).symm
    · have hj' : p8 = (p5.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hE8 (congrArg Prod.fst hj').symm
  have hqpoint (i : Fin d) (hi : i ≠ p5.2) :
      r.1 (p5.1, i) = q.1 (p5.1, i) := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8
        (p5.1, i) = q.1 (p5.1, i)
    simp [mckayWormaldDSwitchingMate, hnotrange i hi]
  let sR : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (r.1 (p5.1, i)).1 = p6.1)
  let sQ : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (q.1 (p5.1, i)).1 = p6.1)
  have hsR : sR = insert p5.2 sQ := by
    ext i
    simp only [sR, sQ, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    by_cases hi : i = p5.2
    · subst i
      have hr5' : r.1 (p5.1, p5.2) = p6 := by simpa using hr5
      simp [hr5']
    · have hq := hqpoint i hi
      simp [hq, hi]
  have hnotmem : p5.2 ∉ sQ := by
    simp only [sQ, Finset.mem_filter, Finset.mem_univ, true_and]
    have hq5' : q.1 (p5.1, p5.2) = p1 := by simpa using hq5
    rw [hq5']
    exact h1C
  have hcardR : pairingCellMultiplicity r p5.1 p6.1 = sR.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sR]
    exact Fintype.card_subtype _
  have hcardQ : pairingCellMultiplicity q p5.1 p6.1 = sQ.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  rw [hcardR, hsR, Finset.card_insert_of_notMem hnotmem, hcardQ]

/-- Under the forward `d`-switching hypotheses (distinct labelled points, old pairs `p1p5`, `p2p6`,
`p3p7`, `p4p8`, `p2,p3` in one cell `B`, `p6,p7` in one cell `C`, six distinct cells),
the multiplicity of `C–D'` rises by one. -/
theorem mckayWormaldDSwitching_pairingCellMultiplicity_C_to_Dprime
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (p1 p2 p3 p4 p5 p6 p7 p8 : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8))
    (h15 : q.1 p1 = p5) (h26 : q.1 p2 = p6)
    (h37 : q.1 p3 = p7) (h48 : q.1 p4 = p8)
    (hB : p2.1 = p3.1) (hC : p6.1 = p7.1)
    (hcells : mckayWormaldDSwitchingSixCellsDistinct p1 p2 p3 p4 p5 p6 p7 p8) :
    pairingCellMultiplicity
          (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
            hpoints h15 h26 h37 h48) p6.1 p8.1 =
      pairingCellMultiplicity q p6.1 p8.1 + 1 := by
  let r := mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
    hpoints h15 h26 h37 h48
  have hC1 : p6.1 ≠ p1.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (4 : Fin 6)) (j := (0 : Fin 6)) (by decide))
  have hC2 : p6.1 ≠ p2.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (4 : Fin 6)) (j := (1 : Fin 6)) (by decide))
  have hC4 : p6.1 ≠ p4.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (4 : Fin 6)) (j := (2 : Fin 6)) (by decide))
  have hC5 : p6.1 ≠ p5.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (4 : Fin 6)) (j := (3 : Fin 6)) (by decide))
  have hCD : p6.1 ≠ p8.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (4 : Fin 6)) (j := (5 : Fin 6)) (by decide))
  have h2D : p2.1 ≠ p8.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (5 : Fin 6)) (by decide))
  have h5D : p5.1 ≠ p8.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (3 : Fin 6)) (j := (5 : Fin 6)) (by decide))
  have hp67 : p6 ≠ p7 := by
    simpa [mckayWormaldDSwitchingPointMap] using
      (mckayWormaldDSwitchingPointMap_ne hpoints
        (i := (5 : Fin 8)) (j := (6 : Fin 8)) (by decide))
  have hport67 : p6.2 ≠ p7.2 := by
    intro h
    apply hp67
    apply Prod.ext
    · exact hC
    · exact h
  have hr6 : r.1 p6 = p5 := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 p6 = p5
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8 hpoints 5
  have hr7 : r.1 p7 = p8 := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 p7 = p8
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8 hpoints 6
  have hq7 : q.1 p7 = p3 := by
    have h := q.property.1 p3
    rw [h37] at h
    exact h
  have h3D : p3.1 ≠ p8.1 := by
    intro h
    exact h2D (hB.trans h)
  have hnotrange (i : Fin d) (hi6 : i ≠ p6.2) (hi7 : i ≠ p7.2) :
      (p6.1, i) ∉ Set.range
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8) := by
    intro hrange
    rcases hrange with ⟨j, hj⟩
    fin_cases j
    · have hj' : p1 = (p6.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hC1 (congrArg Prod.fst hj').symm
    · have hj' : p2 = (p6.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hC2 (congrArg Prod.fst hj').symm
    · have hj' : p3 = (p6.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hC2 (hB.trans (congrArg Prod.fst hj')).symm
    · have hj' : p4 = (p6.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hC4 (congrArg Prod.fst hj').symm
    · have hj' : p5 = (p6.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hC5 (congrArg Prod.fst hj').symm
    · have hj' : p6 = (p6.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hi6 (congrArg Prod.snd hj').symm
    · have hj' : p7 = (p6.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hi7 (congrArg Prod.snd hj').symm
    · have hj' : p8 = (p6.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hCD (congrArg Prod.fst hj').symm
  have hqpoint (i : Fin d) (hi6 : i ≠ p6.2) (hi7 : i ≠ p7.2) :
      r.1 (p6.1, i) = q.1 (p6.1, i) := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8
        (p6.1, i) = q.1 (p6.1, i)
    simp [mckayWormaldDSwitchingMate, hnotrange i hi6 hi7]
  let sR : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (r.1 (p6.1, i)).1 = p8.1)
  let sQ : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (q.1 (p6.1, i)).1 = p8.1)
  have hsR : sR = insert p7.2 sQ := by
    ext i
    simp only [sR, sQ, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    by_cases hi6 : i = p6.2
    · subst i
      have hr6' : r.1 (p6.1, p6.2) = p5 := by simpa using hr6
      have hq6' : q.1 (p6.1, p6.2) = p2 := by
        have hq6 : q.1 p6 = p2 := by
          have h := q.property.1 p2
          rw [h26] at h
          exact h
        simpa using hq6
      simp [hr6', hq6', h5D, h2D, hport67]
    by_cases hi7 : i = p7.2
    · subst i
      have hr7' : r.1 (p6.1, p7.2) = p8 := by
        have hp7point : (p6.1, p7.2) = p7 := by
          apply Prod.ext
          · exact hC
          · rfl
        rw [hp7point]
        exact hr7
      simp [hr7']
    · have hq := hqpoint i hi6 hi7
      simp [hq, hi7]
  have hnotmem : p7.2 ∉ sQ := by
    simp only [sQ, Finset.mem_filter, Finset.mem_univ, true_and]
    have hq7' : q.1 (p6.1, p7.2) = p3 := by
      have hp7point : (p6.1, p7.2) = p7 := by
        apply Prod.ext
        · exact hC
        · rfl
      rw [hp7point]
      exact hq7
    rw [hq7']
    exact h3D
  have hcardR : pairingCellMultiplicity r p6.1 p8.1 = sR.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sR]
    exact Fintype.card_subtype _
  have hcardQ : pairingCellMultiplicity q p6.1 p8.1 = sQ.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  rw [hcardR, hsR, Finset.card_insert_of_notMem hnotmem, hcardQ]

/-- A `d`-switching does not change the multiplicity of a cell pair `(u, v)` whose first cell `u` is
none of the six selected cells. -/
theorem mckayWormaldDSwitching_pairingCellMultiplicity_eq_of_sourceCell_untouched
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (p1 p2 p3 p4 p5 p6 p7 p8 : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8))
    (h15 : q.1 p1 = p5) (h26 : q.1 p2 = p6)
    (h37 : q.1 p3 = p7) (h48 : q.1 p4 = p8)
    (hB : p2.1 = p3.1) (hC : p6.1 = p7.1)
    (u v : Fin n)
    (hu : u ≠ p1.1 ∧ u ≠ p2.1 ∧ u ≠ p4.1 ∧ u ≠ p5.1 ∧
      u ≠ p6.1 ∧ u ≠ p8.1) :
    pairingCellMultiplicity
          (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
            hpoints h15 h26 h37 h48) u v =
      pairingCellMultiplicity q u v := by
  let r := mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
    hpoints h15 h26 h37 h48
  rcases hu with ⟨hu1, hu2, hu4, hu5, hu6, hu8⟩
  have hqpoint (i : Fin d) : r.1 (u, i) = q.1 (u, i) := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8
        (u, i) = q.1 (u, i)
    have h1 : (u, i) ≠ p1 := by
      intro h
      exact hu1 (congrArg Prod.fst h)
    have h2 : (u, i) ≠ p2 := by
      intro h
      exact hu2 (congrArg Prod.fst h)
    have h3 : (u, i) ≠ p3 := by
      intro h
      exact hu2 ((congrArg Prod.fst h).trans hB.symm)
    have h4 : (u, i) ≠ p4 := by
      intro h
      exact hu4 (congrArg Prod.fst h)
    have h5 : (u, i) ≠ p5 := by
      intro h
      exact hu5 (congrArg Prod.fst h)
    have h6 : (u, i) ≠ p6 := by
      intro h
      exact hu6 (congrArg Prod.fst h)
    have h7 : (u, i) ≠ p7 := by
      intro h
      exact hu6 ((congrArg Prod.fst h).trans hC.symm)
    have h8 : (u, i) ≠ p8 := by
      intro h
      exact hu8 (congrArg Prod.fst h)
    have hnotrange : (u, i) ∉ Set.range
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8) := by
      intro hrange
      rcases hrange with ⟨j, hj⟩
      fin_cases j
      · have hj' : p1 = (u, i) := by
          simpa [mckayWormaldDSwitchingPointMap] using hj
        exact h1 hj'.symm
      · have hj' : p2 = (u, i) := by
          simpa [mckayWormaldDSwitchingPointMap] using hj
        exact h2 hj'.symm
      · have hj' : p3 = (u, i) := by
          simpa [mckayWormaldDSwitchingPointMap] using hj
        exact h3 hj'.symm
      · have hj' : p4 = (u, i) := by
          simpa [mckayWormaldDSwitchingPointMap] using hj
        exact h4 hj'.symm
      · have hj' : p5 = (u, i) := by
          simpa [mckayWormaldDSwitchingPointMap] using hj
        exact h5 hj'.symm
      · have hj' : p6 = (u, i) := by
          simpa [mckayWormaldDSwitchingPointMap] using hj
        exact h6 hj'.symm
      · have hj' : p7 = (u, i) := by
          simpa [mckayWormaldDSwitchingPointMap] using hj
        exact h7 hj'.symm
      · have hj' : p8 = (u, i) := by
          simpa [mckayWormaldDSwitchingPointMap] using hj
        exact h8 hj'.symm
    simp [mckayWormaldDSwitchingMate, hnotrange]
  let e : pairingCellFiber r u v ≃ pairingCellFiber q u v :=
    { toFun := fun x =>
        ⟨x.1, by
          rw [← hqpoint x.1]
          exact x.2⟩
      invFun := fun x =>
        ⟨x.1, by
          rw [hqpoint x.1]
          exact x.2⟩
      left_inv := by
        intro x
        rfl
      right_inv := by
        intro x
        rfl }
  change Fintype.card (pairingCellFiber r u v) =
    Fintype.card (pairingCellFiber q u v)
  exact Fintype.card_congr e

/-- A `d`-switching does not change the multiplicity of `(u, v)` when no selected point in `u` has
its old or new partner in `v`. -/
theorem mckayWormaldDSwitching_pairingCellMultiplicity_eq_of_cell_pair_untouched
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (p1 p2 p3 p4 p5 p6 p7 p8 : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8))
    (h15 : q.1 p1 = p5) (h26 : q.1 p2 = p6)
    (h37 : q.1 p3 = p7) (h48 : q.1 p4 = p8)
    (u v : Fin n)
    (hcellpair :
      ∀ j : Fin 8,
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8 j).1 = u →
          (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
            (mckayWormaldDSwitchingOldIndex j)).1 ≠ v ∧
          (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
            (mckayWormaldDSwitchingNewIndex j)).1 ≠ v) :
    pairingCellMultiplicity
          (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
            hpoints h15 h26 h37 h48) u v =
      pairingCellMultiplicity q u v := by
  let r := mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
    hpoints h15 h26 h37 h48
  have hpred (i : Fin d) :
      (r.1 (u, i)).1 = v ↔ (q.1 (u, i)).1 = v := by
    by_cases hx : (u, i) ∈ Set.range
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8)
    · rcases hx with ⟨j, hj⟩
      have hcellj :
          (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8 j).1 = u := by
        simpa using congrArg Prod.fst hj
      have hr : r.1 (u, i) =
          mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
            (mckayWormaldDSwitchingNewIndex j) := by
        change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8
            (u, i) = _
        rw [← hj]
        exact mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8
          hpoints j
      have hq : q.1 (u, i) =
          mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
            (mckayWormaldDSwitchingOldIndex j) := by
        rw [← hj]
        exact mckayWormaldDSwitchingOldPairLaw q p1 p2 p3 p4 p5 p6 p7 p8
          h15 h26 h37 h48 j
      rw [hr, hq]
      simp [hcellpair j hcellj]
    · change
        (mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 (u, i)).1 = v ↔
          (q.1 (u, i)).1 = v
      simp [mckayWormaldDSwitchingMate, hx]
  let e : pairingCellFiber r u v ≃ pairingCellFiber q u v :=
    { toFun := fun x =>
        ⟨x.1, (hpred x.1).mp x.2⟩
      invFun := fun x =>
        ⟨x.1, (hpred x.1).mpr x.2⟩
      left_inv := by
        intro x
        rfl
      right_inv := by
        intro x
        rfl }
  change Fintype.card (pairingCellFiber r u v) =
    Fintype.card (pairingCellFiber q u v)
  exact Fintype.card_congr e

/-- Under the forward `d`-switching hypotheses (distinct labelled points, old pairs `p1p5`, `p2p6`,
`p3p7`, `p4p8`, `p2,p3` in one cell `B`, `p6,p7` in one cell `C`, six distinct cells),
the multiplicity of `A–A'` drops by one. -/
theorem mckayWormaldDSwitching_pairingCellMultiplicity_A_to_Aprime
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (p1 p2 p3 p4 p5 p6 p7 p8 : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8))
    (h15 : q.1 p1 = p5) (h26 : q.1 p2 = p6)
    (h37 : q.1 p3 = p7) (h48 : q.1 p4 = p8)
    (hB : p2.1 = p3.1) (hC : p6.1 = p7.1)
    (hcells : mckayWormaldDSwitchingSixCellsDistinct p1 p2 p3 p4 p5 p6 p7 p8) :
    pairingCellMultiplicity
          (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
            hpoints h15 h26 h37 h48) p1.1 p5.1 + 1 =
      pairingCellMultiplicity q p1.1 p5.1 := by
  let r := mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
    hpoints h15 h26 h37 h48
  have hA2 : p1.1 ≠ p2.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (0 : Fin 6)) (j := (1 : Fin 6)) (by decide))
  have hA4 : p1.1 ≠ p4.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (0 : Fin 6)) (j := (2 : Fin 6)) (by decide))
  have hA5 : p1.1 ≠ p5.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (0 : Fin 6)) (j := (3 : Fin 6)) (by decide))
  have hA6 : p1.1 ≠ p6.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (0 : Fin 6)) (j := (4 : Fin 6)) (by decide))
  have hA8 : p1.1 ≠ p8.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (0 : Fin 6)) (j := (5 : Fin 6)) (by decide))
  have h2E : p2.1 ≠ p5.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (3 : Fin 6)) (by decide))
  have hr1 : r.1 p1 = p2 := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 p1 = p2
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8 hpoints 0
  have hnotrange (i : Fin d) (hi : i ≠ p1.2) :
      (p1.1, i) ∉ Set.range
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8) := by
    intro hrange
    rcases hrange with ⟨j, hj⟩
    fin_cases j
    · have hj' : p1 = (p1.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hi (congrArg Prod.snd hj').symm
    · have hj' : p2 = (p1.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hA2 (congrArg Prod.fst hj').symm
    · have hj' : p3 = (p1.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hA2 (hB.trans (congrArg Prod.fst hj')).symm
    · have hj' : p4 = (p1.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hA4 (congrArg Prod.fst hj').symm
    · have hj' : p5 = (p1.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hA5 (congrArg Prod.fst hj').symm
    · have hj' : p6 = (p1.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hA6 (congrArg Prod.fst hj').symm
    · have hj' : p7 = (p1.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hA6 (hC.trans (congrArg Prod.fst hj')).symm
    · have hj' : p8 = (p1.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hA8 (congrArg Prod.fst hj').symm
  have hqpoint (i : Fin d) (hi : i ≠ p1.2) :
      r.1 (p1.1, i) = q.1 (p1.1, i) := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8
        (p1.1, i) = q.1 (p1.1, i)
    simp [mckayWormaldDSwitchingMate, hnotrange i hi]
  let sR : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (r.1 (p1.1, i)).1 = p5.1)
  let sQ : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (q.1 (p1.1, i)).1 = p5.1)
  have hsR : sR = sQ.erase p1.2 := by
    ext i
    simp only [sR, sQ, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    by_cases hi : i = p1.2
    · subst i
      have hr1' : r.1 (p1.1, p1.2) = p2 := by simpa using hr1
      have hq1' : q.1 (p1.1, p1.2) = p5 := by simpa using h15
      simp [hr1', hq1', h2E]
    · have hq := hqpoint i hi
      simp [hq, hi]
  have hp1mem : p1.2 ∈ sQ := by
    simp only [sQ, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa using congrArg Prod.fst h15
  have hcardR : pairingCellMultiplicity r p1.1 p5.1 = sR.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sR]
    exact Fintype.card_subtype _
  have hcardQ : pairingCellMultiplicity q p1.1 p5.1 = sQ.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  rw [hcardR, hsR, hcardQ]
  exact Finset.card_erase_add_one hp1mem

/-- Under the forward `d`-switching hypotheses (distinct labelled points, old pairs `p1p5`, `p2p6`,
`p3p7`, `p4p8`, `p2,p3` in one cell `B`, `p6,p7` in one cell `C`, six distinct cells),
the multiplicity of `D–D'` drops by one. -/
theorem mckayWormaldDSwitching_pairingCellMultiplicity_D_to_Dprime
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (p1 p2 p3 p4 p5 p6 p7 p8 : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8))
    (h15 : q.1 p1 = p5) (h26 : q.1 p2 = p6)
    (h37 : q.1 p3 = p7) (h48 : q.1 p4 = p8)
    (hB : p2.1 = p3.1) (hC : p6.1 = p7.1)
    (hcells : mckayWormaldDSwitchingSixCellsDistinct p1 p2 p3 p4 p5 p6 p7 p8) :
    pairingCellMultiplicity
          (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
            hpoints h15 h26 h37 h48) p4.1 p8.1 + 1 =
      pairingCellMultiplicity q p4.1 p8.1 := by
  let r := mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
    hpoints h15 h26 h37 h48
  have hD1 : p4.1 ≠ p1.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (2 : Fin 6)) (j := (0 : Fin 6)) (by decide))
  have hD2 : p4.1 ≠ p2.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (2 : Fin 6)) (j := (1 : Fin 6)) (by decide))
  have hD5 : p4.1 ≠ p5.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (2 : Fin 6)) (j := (3 : Fin 6)) (by decide))
  have hD6 : p4.1 ≠ p6.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (2 : Fin 6)) (j := (4 : Fin 6)) (by decide))
  have hD8 : p4.1 ≠ p8.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (2 : Fin 6)) (j := (5 : Fin 6)) (by decide))
  have h2D : p2.1 ≠ p8.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (5 : Fin 6)) (by decide))
  have h3D : p3.1 ≠ p8.1 := by
    intro h
    exact h2D (hB.trans h)
  have hr4 : r.1 p4 = p3 := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 p4 = p3
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8 hpoints 3
  have hnotrange (i : Fin d) (hi : i ≠ p4.2) :
      (p4.1, i) ∉ Set.range
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8) := by
    intro hrange
    rcases hrange with ⟨j, hj⟩
    fin_cases j
    · have hj' : p1 = (p4.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hD1 (congrArg Prod.fst hj').symm
    · have hj' : p2 = (p4.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hD2 (congrArg Prod.fst hj').symm
    · have hj' : p3 = (p4.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hD2 (hB.trans (congrArg Prod.fst hj')).symm
    · have hj' : p4 = (p4.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hi (congrArg Prod.snd hj').symm
    · have hj' : p5 = (p4.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hD5 (congrArg Prod.fst hj').symm
    · have hj' : p6 = (p4.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hD6 (congrArg Prod.fst hj').symm
    · have hj' : p7 = (p4.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hD6 (hC.trans (congrArg Prod.fst hj')).symm
    · have hj' : p8 = (p4.1, i) := by
        simpa [mckayWormaldDSwitchingPointMap] using hj
      exact hD8 (congrArg Prod.fst hj').symm
  have hqpoint (i : Fin d) (hi : i ≠ p4.2) :
      r.1 (p4.1, i) = q.1 (p4.1, i) := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8
        (p4.1, i) = q.1 (p4.1, i)
    simp [mckayWormaldDSwitchingMate, hnotrange i hi]
  let sR : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (r.1 (p4.1, i)).1 = p8.1)
  let sQ : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (q.1 (p4.1, i)).1 = p8.1)
  have hsR : sR = sQ.erase p4.2 := by
    ext i
    simp only [sR, sQ, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    by_cases hi : i = p4.2
    · subst i
      have hr4' : r.1 (p4.1, p4.2) = p3 := by simpa using hr4
      have hq4' : q.1 (p4.1, p4.2) = p8 := by simpa using h48
      simp [hr4', hq4', h3D]
    · have hq := hqpoint i hi
      simp [hq, hi]
  have hp4mem : p4.2 ∈ sQ := by
    simp only [sQ, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa using congrArg Prod.fst h48
  have hcardR : pairingCellMultiplicity r p4.1 p8.1 = sR.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sR]
    exact Fintype.card_subtype _
  have hcardQ : pairingCellMultiplicity q p4.1 p8.1 = sQ.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  rw [hcardR, hsR, hcardQ]
  exact Finset.card_erase_add_one hp4mem

/-- Under the forward `d`-switching hypotheses together with the multiplicity conditions
(`A–A'`, `D–D'` single links, `B–C` a double link, `A–B`, `B–D`, `A'–C`, `C–D'` empty),
the set of double links loses exactly the cell pair `{B, C}`. -/
theorem mckayWormaldDSwitching_doubleLinkFinset_erase
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (p1 p2 p3 p4 p5 p6 p7 p8 : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8))
    (h15 : q.1 p1 = p5) (h26 : q.1 p2 = p6)
    (h37 : q.1 p3 = p7) (h48 : q.1 p4 = p8)
    (hB : p2.1 = p3.1) (hC : p6.1 = p7.1)
    (hcells : mckayWormaldDSwitchingSixCellsDistinct p1 p2 p3 p4 p5 p6 p7 p8)
    (hAAq : pairingCellMultiplicity q p1.1 p5.1 = 1)
    (hBCq : pairingCellMultiplicity q p2.1 p6.1 = 2)
    (hDDq : pairingCellMultiplicity q p4.1 p8.1 = 1)
    (hABq : pairingCellMultiplicity q p1.1 p2.1 = 0)
    (hBDq : pairingCellMultiplicity q p2.1 p4.1 = 0)
    (hApcq : pairingCellMultiplicity q p5.1 p6.1 = 0)
    (hCDq : pairingCellMultiplicity q p6.1 p8.1 = 0) :
    mckayWormaldDoubleLinkFinset
        (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
          hpoints h15 h26 h37 h48) =
      (mckayWormaldDoubleLinkFinset q).erase
        (if p2.1 < p6.1 then (p2.1, p6.1) else (p6.1, p2.1)) := by
  let r := mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
    hpoints h15 h26 h37 h48
  let bc : Fin n × Fin n :=
    if p2.1 < p6.1 then (p2.1, p6.1) else (p6.1, p2.1)
  change mckayWormaldDoubleLinkFinset r =
    (mckayWormaldDoubleLinkFinset q).erase bc
  have hBCne : p2.1 ≠ p6.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (4 : Fin 6)) (by decide))
  let directed : Fin n → Fin n → Prop := fun u v =>
    (u = p1.1 ∧ (v = p5.1 ∨ v = p2.1)) ∨
      (u = p2.1 ∧ (v = p6.1 ∨ v = p1.1 ∨ v = p4.1)) ∨
        (u = p4.1 ∧ (v = p8.1 ∨ v = p2.1)) ∨
          (u = p5.1 ∧ (v = p1.1 ∨ v = p6.1)) ∨
            (u = p6.1 ∧ (v = p2.1 ∨ v = p5.1 ∨ v = p8.1)) ∨
              (u = p8.1 ∧ (v = p4.1 ∨ v = p6.1))
  have hbad_of_old (u v : Fin n) (j : Fin 8)
      (hj :
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8 j).1 = u)
      (hv :
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
          (mckayWormaldDSwitchingOldIndex j)).1 = v) : directed u v := by
    fin_cases j <;>
      simp [directed, mckayWormaldDSwitchingPointMap,
        mckayWormaldDSwitchingOldIndex, hB, hC] at hj hv ⊢ <;>
      aesop
  have hbad_of_new (u v : Fin n) (j : Fin 8)
      (hj :
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8 j).1 = u)
      (hv :
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
          (mckayWormaldDSwitchingNewIndex j)).1 = v) : directed u v := by
    fin_cases j <;>
      simp [directed, mckayWormaldDSwitchingPointMap,
        mckayWormaldDSwitchingNewIndex, hB, hC] at hj hv ⊢ <;>
      aesop
  have hcellpair_of_not_bad (u v : Fin n) (hnot : ¬ directed u v) :
      ∀ j : Fin 8,
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8 j).1 = u →
          (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
            (mckayWormaldDSwitchingOldIndex j)).1 ≠ v ∧
          (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
            (mckayWormaldDSwitchingNewIndex j)).1 ≠ v := by
    intro j hj
    constructor
    · intro hv
      exact hnot (hbad_of_old u v j hj hv)
    · intro hv
      exact hnot (hbad_of_new u v j hj hv)
  have hmult_of_not_bad (u v : Fin n) (hnot : ¬ directed u v) :
      pairingCellMultiplicity r u v = pairingCellMultiplicity q u v := by
    simpa [r] using
      (mckayWormaldDSwitching_pairingCellMultiplicity_eq_of_cell_pair_untouched
        q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 u v
        (hcellpair_of_not_bad u v hnot))
  have hBCq' : pairingCellMultiplicity q p6.1 p2.1 = 2 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q p6.1 p2.1]
    exact hBCq
  have hAAr : pairingCellMultiplicity r p1.1 p5.1 = 0 := by
    have h' : pairingCellMultiplicity r p1.1 p5.1 + 1 =
        pairingCellMultiplicity q p1.1 p5.1 := by
      simpa [r] using
        (mckayWormaldDSwitching_pairingCellMultiplicity_A_to_Aprime
          q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 hB hC hcells)
    omega
  have hBCr : pairingCellMultiplicity r p2.1 p6.1 = 0 := by
    have h' : pairingCellMultiplicity r p2.1 p6.1 + 2 =
        pairingCellMultiplicity q p2.1 p6.1 := by
      simpa [r] using
        (mckayWormaldDSwitching_pairingCellMultiplicity_B_to_C
          q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 hB hC hcells)
    omega
  have hDDr : pairingCellMultiplicity r p4.1 p8.1 = 0 := by
    have h' : pairingCellMultiplicity r p4.1 p8.1 + 1 =
        pairingCellMultiplicity q p4.1 p8.1 := by
      simpa [r] using
        (mckayWormaldDSwitching_pairingCellMultiplicity_D_to_Dprime
          q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 hB hC hcells)
    omega
  have hABr : pairingCellMultiplicity r p1.1 p2.1 = 1 := by
    have h' : pairingCellMultiplicity r p1.1 p2.1 =
        pairingCellMultiplicity q p1.1 p2.1 + 1 := by
      simpa [r] using
        (mckayWormaldDSwitching_pairingCellMultiplicity_A_to_B
          q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 hB hC hcells)
    omega
  have hBDr : pairingCellMultiplicity r p2.1 p4.1 = 1 := by
    have h' : pairingCellMultiplicity r p2.1 p4.1 =
        pairingCellMultiplicity q p2.1 p4.1 + 1 := by
      simpa [r] using
        (mckayWormaldDSwitching_pairingCellMultiplicity_B_to_D
          q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 hB hC hcells)
    omega
  have hApc_r : pairingCellMultiplicity r p5.1 p6.1 = 1 := by
    have h' : pairingCellMultiplicity r p5.1 p6.1 =
        pairingCellMultiplicity q p5.1 p6.1 + 1 := by
      simpa [r] using
        (mckayWormaldDSwitching_pairingCellMultiplicity_Aprime_to_C
          q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 hB hC hcells)
    omega
  have hCD_r : pairingCellMultiplicity r p6.1 p8.1 = 1 := by
    have h' : pairingCellMultiplicity r p6.1 p8.1 =
        pairingCellMultiplicity q p6.1 p8.1 + 1 := by
      simpa [r] using
        (mckayWormaldDSwitching_pairingCellMultiplicity_C_to_Dprime
          q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 hB hC hcells)
    omega
  have hcommr (u v : Fin n) :
      pairingCellMultiplicity r u v = pairingCellMultiplicity r v u :=
    mckayWormald_pairingCellMultiplicity_comm r u v
  have hcommq (u v : Fin n) :
      pairingCellMultiplicity q u v = pairingCellMultiplicity q v u :=
    mckayWormald_pairingCellMultiplicity_comm q u v
  have hABr' : pairingCellMultiplicity r p2.1 p1.1 = 1 := by
    rw [hcommr p2.1 p1.1]
    exact hABr
  have hABq' : pairingCellMultiplicity q p2.1 p1.1 = 0 := by
    rw [hcommq p2.1 p1.1]
    exact hABq
  have hBDr' : pairingCellMultiplicity r p4.1 p2.1 = 1 := by
    rw [hcommr p4.1 p2.1]
    exact hBDr
  have hBDq' : pairingCellMultiplicity q p4.1 p2.1 = 0 := by
    rw [hcommq p4.1 p2.1]
    exact hBDq
  have hAAr' : pairingCellMultiplicity r p5.1 p1.1 = 0 := by
    rw [hcommr p5.1 p1.1]
    exact hAAr
  have hAAq' : pairingCellMultiplicity q p5.1 p1.1 = 1 := by
    rw [hcommq p5.1 p1.1]
    exact hAAq
  have hBCr' : pairingCellMultiplicity r p6.1 p2.1 = 0 := by
    rw [hcommr p6.1 p2.1]
    exact hBCr
  have hApc_r' : pairingCellMultiplicity r p6.1 p5.1 = 1 := by
    rw [hcommr p6.1 p5.1]
    exact hApc_r
  have hApcq' : pairingCellMultiplicity q p6.1 p5.1 = 0 := by
    rw [hcommq p6.1 p5.1]
    exact hApcq
  have hDDr' : pairingCellMultiplicity r p8.1 p4.1 = 0 := by
    rw [hcommr p8.1 p4.1]
    exact hDDr
  have hDDq' : pairingCellMultiplicity q p8.1 p4.1 = 1 := by
    rw [hcommq p8.1 p4.1]
    exact hDDq
  have hCD_r' : pairingCellMultiplicity r p8.1 p6.1 = 1 := by
    rw [hcommr p8.1 p6.1]
    exact hCD_r
  have hCDq' : pairingCellMultiplicity q p8.1 p6.1 = 0 := by
    rw [hcommq p8.1 p6.1]
    exact hCDq
  have hbad_values (u v : Fin n) (h : directed u v) :
      (pairingCellMultiplicity r u v = 0 ∧ pairingCellMultiplicity q u v = 1) ∨
        (pairingCellMultiplicity r u v = 1 ∧ pairingCellMultiplicity q u v = 0) ∨
          (pairingCellMultiplicity r u v = 0 ∧ pairingCellMultiplicity q u v = 2 ∧
            ((u = p2.1 ∧ v = p6.1) ∨ (u = p6.1 ∧ v = p2.1))) := by
    simp only [directed] at h
    rcases h with h | h | h | h | h | h
    · rcases h with ⟨hu, hv | hv⟩
      · left
        exact ⟨by simpa [hu, hv] using hAAr, by simpa [hu, hv] using hAAq⟩
      · right
        left
        exact ⟨by simpa [hu, hv] using hABr, by simpa [hu, hv] using hABq⟩
    · rcases h with ⟨hu, hv | hv | hv⟩
      · right
        right
        exact ⟨by simpa [hu, hv] using hBCr, by simpa [hu, hv] using hBCq,
          Or.inl ⟨hu, hv⟩⟩
      · right
        left
        exact ⟨by simpa [hu, hv] using hABr', by simpa [hu, hv] using hABq'⟩
      · right
        left
        exact ⟨by simpa [hu, hv] using hBDr, by simpa [hu, hv] using hBDq⟩
    · rcases h with ⟨hu, hv | hv⟩
      · left
        exact ⟨by simpa [hu, hv] using hDDr, by simpa [hu, hv] using hDDq⟩
      · right
        left
        exact ⟨by simpa [hu, hv] using hBDr', by simpa [hu, hv] using hBDq'⟩
    · rcases h with ⟨hu, hv | hv⟩
      · left
        exact ⟨by simpa [hu, hv] using hAAr', by simpa [hu, hv] using hAAq'⟩
      · right
        left
        exact ⟨by simpa [hu, hv] using hApc_r, by simpa [hu, hv] using hApcq⟩
    · rcases h with ⟨hu, hv | hv | hv⟩
      · right
        right
        exact ⟨by simpa [hu, hv] using hBCr', by simpa [hu, hv] using hBCq',
          Or.inr ⟨hu, hv⟩⟩
      · right
        left
        exact ⟨by simpa [hu, hv] using hApc_r', by simpa [hu, hv] using hApcq'⟩
      · right
        left
        exact ⟨by simpa [hu, hv] using hCD_r, by simpa [hu, hv] using hCDq⟩
    · rcases h with ⟨hu, hv | hv⟩
      · left
        exact ⟨by simpa [hu, hv] using hDDr', by simpa [hu, hv] using hDDq'⟩
      · right
        left
        exact ⟨by simpa [hu, hv] using hCD_r', by simpa [hu, hv] using hCDq'⟩
  ext uv
  rcases uv with ⟨u, v⟩
  simp only [mckayWormaldDoubleLinkFinset, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_erase]
  by_cases hlt : u < v
  · simp only [hlt, true_and]
    by_cases hbc : (u, v) = bc
    · have hzero : pairingCellMultiplicity r u v = 0 := by
        by_cases hp : p2.1 < p6.1
        · have hpair : (u, v) = (p2.1, p6.1) := by
            simpa [bc, hp] using hbc
          have hu : u = p2.1 := by
            simpa using congrArg Prod.fst hpair
          have hv : v = p6.1 := by
            simpa using congrArg Prod.snd hpair
          simpa [hu, hv] using hBCr
        · have hgt : p6.1 < p2.1 := (lt_or_gt_of_ne hBCne).resolve_left hp
          have hpair : (u, v) = (p6.1, p2.1) := by
            simpa [bc, hp, hgt] using hbc
          have hu : u = p6.1 := by
            simpa using congrArg Prod.fst hpair
          have hv : v = p2.1 := by
            simpa using congrArg Prod.snd hpair
          simpa [hu, hv] using hBCr'
      simp [hbc, hzero]
    · by_cases hbad : directed u v
      · rcases hbad_values u v hbad with h01 | h10 | h02
        · simp [h01.1, h01.2]
        · simp [h10.1, h10.2]
        · rcases h02 with ⟨_, _, hpair | hpair⟩
          · have hp : p2.1 < p6.1 := by
              simpa [hpair.1, hpair.2] using hlt
            exfalso
            apply hbc
            rw [hpair.1, hpair.2]
            simp [bc, hp]
          · have hp : p6.1 < p2.1 := by
              simpa [hpair.1, hpair.2] using hlt
            have hnot : ¬ p2.1 < p6.1 := not_lt_of_ge hp.le
            exfalso
            apply hbc
            rw [hpair.1, hpair.2]
            simp [bc, hnot]
      · have heq := hmult_of_not_bad u v hbad
        rw [heq]
        simp [hbc]
  · simp [hlt]

/-- Under the forward `d`-switching hypotheses (distinct labelled points, old pairs `p1p5`, `p2p6`,
`p3p7`, `p4p8`, `p2,p3` in one cell `B`, `p6,p7` in one cell `C`, six distinct cells),
the set of loop pairs is unchanged. -/
theorem mckayWormaldDSwitching_loopPairFinset_eq
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (p1 p2 p3 p4 p5 p6 p7 p8 : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8))
    (h15 : q.1 p1 = p5) (h26 : q.1 p2 = p6)
    (h37 : q.1 p3 = p7) (h48 : q.1 p4 = p8)
    (hB : p2.1 = p3.1) (hC : p6.1 = p7.1)
    (hcells : mckayWormaldDSwitchingSixCellsDistinct p1 p2 p3 p4 p5 p6 p7 p8) :
    mckayWormaldLoopPairFinset
        (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
          hpoints h15 h26 h37 h48) =
      mckayWormaldLoopPairFinset q := by
  let r := mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
    hpoints h15 h26 h37 h48
  have hAB : p1.1 ≠ p2.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (0 : Fin 6)) (j := (1 : Fin 6)) (by decide))
  have hAA' : p1.1 ≠ p5.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (0 : Fin 6)) (j := (3 : Fin 6)) (by decide))
  have hBC : p2.1 ≠ p6.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (4 : Fin 6)) (by decide))
  have hBD : p2.1 ≠ p4.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (2 : Fin 6)) (by decide))
  have hDD' : p4.1 ≠ p8.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (2 : Fin 6)) (j := (5 : Fin 6)) (by decide))
  have hA'C : p5.1 ≠ p6.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (3 : Fin 6)) (j := (4 : Fin 6)) (by decide))
  have hCD' : p6.1 ≠ p8.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (4 : Fin 6)) (j := (5 : Fin 6)) (by decide))
  have hD3 : p4.1 ≠ p3.1 := by
    intro h
    apply hBD
    exact hB.trans h.symm
  have hC3 : p7.1 ≠ p3.1 := by
    intro h
    apply hBC
    exact (hB.trans h.symm).trans hC.symm
  have h7D' : p7.1 ≠ p8.1 := by
    intro h
    apply hCD'
    exact hC.trans h
  have h51 : q.1 p5 = p1 := by
    have h := q.property.1 p1
    rw [h15] at h
    exact h
  have h62 : q.1 p6 = p2 := by
    have h := q.property.1 p2
    rw [h26] at h
    exact h
  have h73 : q.1 p7 = p3 := by
    have h := q.property.1 p3
    rw [h37] at h
    exact h
  have h84 : q.1 p8 = p4 := by
    have h := q.property.1 p4
    rw [h48] at h
    exact h
  have hr1 : r.1 p1 = p2 := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 p1 = p2
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8 hpoints 0
  have hr2 : r.1 p2 = p1 := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 p2 = p1
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8 hpoints 1
  have hr3 : r.1 p3 = p4 := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 p3 = p4
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8 hpoints 2
  have hr4 : r.1 p4 = p3 := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 p4 = p3
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8 hpoints 3
  have hr5 : r.1 p5 = p6 := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 p5 = p6
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8 hpoints 4
  have hr6 : r.1 p6 = p5 := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 p6 = p5
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8 hpoints 5
  have hr7 : r.1 p7 = p8 := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 p7 = p8
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8 hpoints 6
  have hr8 : r.1 p8 = p7 := by
    change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 p8 = p7
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8 hpoints 7
  ext x
  simp only [mckayWormaldLoopPairFinset, Finset.mem_filter, Finset.mem_univ,
    true_and]
  change ((r.1 x).1 = x.1 ∧ x < r.1 x) ↔
    ((q.1 x).1 = x.1 ∧ x < q.1 x)
  by_cases hx : x ∈ Set.range
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8)
  · rcases hx with ⟨i, rfl⟩
    fin_cases i
    · change ((r.1 p1).1 = p1.1 ∧ p1 < r.1 p1) ↔
        ((q.1 p1).1 = p1.1 ∧ p1 < q.1 p1)
      simp [hr1, h15, Ne.symm hAB, Ne.symm hAA']
    · change ((r.1 p2).1 = p2.1 ∧ p2 < r.1 p2) ↔
        ((q.1 p2).1 = p2.1 ∧ p2 < q.1 p2)
      simp [hr2, h26, hAB, Ne.symm hBC]
    · change ((r.1 p3).1 = p3.1 ∧ p3 < r.1 p3) ↔
        ((q.1 p3).1 = p3.1 ∧ p3 < q.1 p3)
      simp [hr3, h37, hD3, hC3]
    · change ((r.1 p4).1 = p4.1 ∧ p4 < r.1 p4) ↔
        ((q.1 p4).1 = p4.1 ∧ p4 < q.1 p4)
      simp [hr4, h48, Ne.symm hD3, Ne.symm hDD']
    · change ((r.1 p5).1 = p5.1 ∧ p5 < r.1 p5) ↔
        ((q.1 p5).1 = p5.1 ∧ p5 < q.1 p5)
      simp [hr5, h51, Ne.symm hA'C, hAA']
    · change ((r.1 p6).1 = p6.1 ∧ p6 < r.1 p6) ↔
        ((q.1 p6).1 = p6.1 ∧ p6 < q.1 p6)
      simp [hr6, h62, hA'C, hBC]
    · change ((r.1 p7).1 = p7.1 ∧ p7 < r.1 p7) ↔
        ((q.1 p7).1 = p7.1 ∧ p7 < q.1 p7)
      simp [hr7, h73, Ne.symm h7D', Ne.symm hC3]
    · change ((r.1 p8).1 = p8.1 ∧ p8 < r.1 p8) ↔
        ((q.1 p8).1 = p8.1 ∧ p8 < q.1 p8)
      simp [hr8, h84, h7D', hDD']
  · have hqx : r.1 x = q.1 x := by
      change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 x = q.1 x
      simp [mckayWormaldDSwitchingMate, hx]
    rw [hqx]

/-- Under the forward `d`-switching hypotheses together with the multiplicity conditions
(`A–A'`, `D–D'` single links, `B–C` a double link, `A–B`, `B–D`, `A'–C`, `C–D'` empty),
the set of triple links is unchanged. -/
theorem mckayWormaldDSwitching_tripleLinkFinset_eq
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (p1 p2 p3 p4 p5 p6 p7 p8 : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8))
    (h15 : q.1 p1 = p5) (h26 : q.1 p2 = p6)
    (h37 : q.1 p3 = p7) (h48 : q.1 p4 = p8)
    (hB : p2.1 = p3.1) (hC : p6.1 = p7.1)
    (hcells : mckayWormaldDSwitchingSixCellsDistinct p1 p2 p3 p4 p5 p6 p7 p8)
    (hAAq : pairingCellMultiplicity q p1.1 p5.1 = 1)
    (hBCq : pairingCellMultiplicity q p2.1 p6.1 = 2)
    (hDDq : pairingCellMultiplicity q p4.1 p8.1 = 1)
    (hABq : pairingCellMultiplicity q p1.1 p2.1 = 0)
    (hBDq : pairingCellMultiplicity q p2.1 p4.1 = 0)
    (hApcq : pairingCellMultiplicity q p5.1 p6.1 = 0)
    (hCDq : pairingCellMultiplicity q p6.1 p8.1 = 0) :
    mckayWormaldTripleLinkFinset
        (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
          hpoints h15 h26 h37 h48) =
      mckayWormaldTripleLinkFinset q := by
  let r := mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
    hpoints h15 h26 h37 h48
  let directed : Fin n → Fin n → Prop := fun u v =>
    (u = p1.1 ∧ (v = p5.1 ∨ v = p2.1)) ∨
      (u = p2.1 ∧ (v = p6.1 ∨ v = p1.1 ∨ v = p4.1)) ∨
        (u = p4.1 ∧ (v = p8.1 ∨ v = p2.1)) ∨
          (u = p5.1 ∧ (v = p1.1 ∨ v = p6.1)) ∨
            (u = p6.1 ∧ (v = p2.1 ∨ v = p5.1 ∨ v = p8.1)) ∨
              (u = p8.1 ∧ (v = p4.1 ∨ v = p6.1))
  have hbad_of_old (u v : Fin n) (j : Fin 8)
      (hj :
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8 j).1 = u)
      (hv :
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
          (mckayWormaldDSwitchingOldIndex j)).1 = v) : directed u v := by
    fin_cases j <;>
      simp [directed, mckayWormaldDSwitchingPointMap,
        mckayWormaldDSwitchingOldIndex, hB, hC] at hj hv ⊢ <;>
      aesop
  have hbad_of_new (u v : Fin n) (j : Fin 8)
      (hj :
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8 j).1 = u)
      (hv :
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
          (mckayWormaldDSwitchingNewIndex j)).1 = v) : directed u v := by
    fin_cases j <;>
      simp [directed, mckayWormaldDSwitchingPointMap,
        mckayWormaldDSwitchingNewIndex, hB, hC] at hj hv ⊢ <;>
      aesop
  have hcellpair_of_not_bad (u v : Fin n) (hnot : ¬ directed u v) :
      ∀ j : Fin 8,
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8 j).1 = u →
          (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
            (mckayWormaldDSwitchingOldIndex j)).1 ≠ v ∧
          (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
            (mckayWormaldDSwitchingNewIndex j)).1 ≠ v := by
    intro j hj
    constructor
    · intro hv
      exact hnot (hbad_of_old u v j hj hv)
    · intro hv
      exact hnot (hbad_of_new u v j hj hv)
  have hmult_of_not_bad (u v : Fin n) (hnot : ¬ directed u v) :
      pairingCellMultiplicity r u v = pairingCellMultiplicity q u v := by
    simpa [r] using
      (mckayWormaldDSwitching_pairingCellMultiplicity_eq_of_cell_pair_untouched
        q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 u v
        (hcellpair_of_not_bad u v hnot))
  have hBCq' : pairingCellMultiplicity q p6.1 p2.1 = 2 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q p6.1 p2.1]
    exact hBCq
  have hAAr : pairingCellMultiplicity r p1.1 p5.1 = 0 := by
    have h' : pairingCellMultiplicity r p1.1 p5.1 + 1 =
        pairingCellMultiplicity q p1.1 p5.1 := by
      simpa [r] using
        (mckayWormaldDSwitching_pairingCellMultiplicity_A_to_Aprime
          q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 hB hC hcells)
    omega
  have hBCr : pairingCellMultiplicity r p2.1 p6.1 = 0 := by
    have h' : pairingCellMultiplicity r p2.1 p6.1 + 2 =
        pairingCellMultiplicity q p2.1 p6.1 := by
      simpa [r] using
        (mckayWormaldDSwitching_pairingCellMultiplicity_B_to_C
          q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 hB hC hcells)
    omega
  have hDDr : pairingCellMultiplicity r p4.1 p8.1 = 0 := by
    have h' : pairingCellMultiplicity r p4.1 p8.1 + 1 =
        pairingCellMultiplicity q p4.1 p8.1 := by
      simpa [r] using
        (mckayWormaldDSwitching_pairingCellMultiplicity_D_to_Dprime
          q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 hB hC hcells)
    omega
  have hABr : pairingCellMultiplicity r p1.1 p2.1 = 1 := by
    have h' : pairingCellMultiplicity r p1.1 p2.1 =
        pairingCellMultiplicity q p1.1 p2.1 + 1 := by
      simpa [r] using
        (mckayWormaldDSwitching_pairingCellMultiplicity_A_to_B
          q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 hB hC hcells)
    omega
  have hBDr : pairingCellMultiplicity r p2.1 p4.1 = 1 := by
    have h' : pairingCellMultiplicity r p2.1 p4.1 =
        pairingCellMultiplicity q p2.1 p4.1 + 1 := by
      simpa [r] using
        (mckayWormaldDSwitching_pairingCellMultiplicity_B_to_D
          q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 hB hC hcells)
    omega
  have hApc_r : pairingCellMultiplicity r p5.1 p6.1 = 1 := by
    have h' : pairingCellMultiplicity r p5.1 p6.1 =
        pairingCellMultiplicity q p5.1 p6.1 + 1 := by
      simpa [r] using
        (mckayWormaldDSwitching_pairingCellMultiplicity_Aprime_to_C
          q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 hB hC hcells)
    omega
  have hCD_r : pairingCellMultiplicity r p6.1 p8.1 = 1 := by
    have h' : pairingCellMultiplicity r p6.1 p8.1 =
        pairingCellMultiplicity q p6.1 p8.1 + 1 := by
      simpa [r] using
        (mckayWormaldDSwitching_pairingCellMultiplicity_C_to_Dprime
          q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 hB hC hcells)
    omega
  have hcommr (u v : Fin n) :
      pairingCellMultiplicity r u v = pairingCellMultiplicity r v u :=
    mckayWormald_pairingCellMultiplicity_comm r u v
  have hcommq (u v : Fin n) :
      pairingCellMultiplicity q u v = pairingCellMultiplicity q v u :=
    mckayWormald_pairingCellMultiplicity_comm q u v
  have hABr' : pairingCellMultiplicity r p2.1 p1.1 = 1 := by
    rw [hcommr p2.1 p1.1]
    exact hABr
  have hABq' : pairingCellMultiplicity q p2.1 p1.1 = 0 := by
    rw [hcommq p2.1 p1.1]
    exact hABq
  have hBDr' : pairingCellMultiplicity r p4.1 p2.1 = 1 := by
    rw [hcommr p4.1 p2.1]
    exact hBDr
  have hBDq' : pairingCellMultiplicity q p4.1 p2.1 = 0 := by
    rw [hcommq p4.1 p2.1]
    exact hBDq
  have hAAr' : pairingCellMultiplicity r p5.1 p1.1 = 0 := by
    rw [hcommr p5.1 p1.1]
    exact hAAr
  have hAAq' : pairingCellMultiplicity q p5.1 p1.1 = 1 := by
    rw [hcommq p5.1 p1.1]
    exact hAAq
  have hBCr' : pairingCellMultiplicity r p6.1 p2.1 = 0 := by
    rw [hcommr p6.1 p2.1]
    exact hBCr
  have hApc_r' : pairingCellMultiplicity r p6.1 p5.1 = 1 := by
    rw [hcommr p6.1 p5.1]
    exact hApc_r
  have hApcq' : pairingCellMultiplicity q p6.1 p5.1 = 0 := by
    rw [hcommq p6.1 p5.1]
    exact hApcq
  have hDDr' : pairingCellMultiplicity r p8.1 p4.1 = 0 := by
    rw [hcommr p8.1 p4.1]
    exact hDDr
  have hDDq' : pairingCellMultiplicity q p8.1 p4.1 = 1 := by
    rw [hcommq p8.1 p4.1]
    exact hDDq
  have hCD_r' : pairingCellMultiplicity r p8.1 p6.1 = 1 := by
    rw [hcommr p8.1 p6.1]
    exact hCD_r
  have hCDq' : pairingCellMultiplicity q p8.1 p6.1 = 0 := by
    rw [hcommq p8.1 p6.1]
    exact hCDq
  have hbad_values_le_two (u v : Fin n) (h : directed u v) :
      pairingCellMultiplicity r u v ≤ 2 ∧
        pairingCellMultiplicity q u v ≤ 2 := by
    simp only [directed] at h
    rcases h with h | h | h | h | h | h
    · rcases h with ⟨hu, hv | hv⟩
      · constructor <;> simp [hu, hv, hAAr, hAAq]
      · constructor <;> simp [hu, hv, hABr, hABq]
    · rcases h with ⟨hu, hv | hv | hv⟩
      · constructor <;> simp [hu, hv, hBCr, hBCq]
      · constructor <;> simp [hu, hv, hABr', hABq']
      · constructor <;> simp [hu, hv, hBDr, hBDq]
    · rcases h with ⟨hu, hv | hv⟩
      · constructor <;> simp [hu, hv, hDDr, hDDq]
      · constructor <;> simp [hu, hv, hBDr', hBDq']
    · rcases h with ⟨hu, hv | hv⟩
      · constructor <;> simp [hu, hv, hAAr', hAAq']
      · constructor <;> simp [hu, hv, hApc_r, hApcq]
    · rcases h with ⟨hu, hv | hv | hv⟩
      · constructor <;> simp [hu, hv, hBCr', hBCq']
      · constructor <;> simp [hu, hv, hApc_r', hApcq']
      · constructor <;> simp [hu, hv, hCD_r, hCDq]
    · rcases h with ⟨hu, hv | hv⟩
      · constructor <;> simp [hu, hv, hDDr', hDDq']
      · constructor <;> simp [hu, hv, hCD_r', hCDq']
  ext uv
  rcases uv with ⟨u, v⟩
  simp only [mckayWormaldTripleLinkFinset, Finset.mem_filter, Finset.mem_univ,
    true_and]
  change (u < v ∧ pairingCellMultiplicity r u v = 3) ↔
    (u < v ∧ pairingCellMultiplicity q u v = 3)
  by_cases hbad : directed u v
  · rcases hbad_values_le_two u v hbad with ⟨hr, hq⟩
    have hr3 : pairingCellMultiplicity r u v ≠ 3 := by omega
    have hq3 : pairingCellMultiplicity q u v ≠ 3 := by omega
    simp [hr3, hq3]
  · have heq := hmult_of_not_bad u v hbad
    rw [heq]

/-- A `d`-switching satisfying the multiplicity conditions lowers the double-link count by one. -/
theorem mckayWormaldDSwitching_doubleLinkCount_sub_one
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (p1 p2 p3 p4 p5 p6 p7 p8 : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8))
    (h15 : q.1 p1 = p5) (h26 : q.1 p2 = p6)
    (h37 : q.1 p3 = p7) (h48 : q.1 p4 = p8)
    (hB : p2.1 = p3.1) (hC : p6.1 = p7.1)
    (hcells : mckayWormaldDSwitchingSixCellsDistinct p1 p2 p3 p4 p5 p6 p7 p8)
    (hAAq : pairingCellMultiplicity q p1.1 p5.1 = 1)
    (hBCq : pairingCellMultiplicity q p2.1 p6.1 = 2)
    (hDDq : pairingCellMultiplicity q p4.1 p8.1 = 1)
    (hABq : pairingCellMultiplicity q p1.1 p2.1 = 0)
    (hBDq : pairingCellMultiplicity q p2.1 p4.1 = 0)
    (hApcq : pairingCellMultiplicity q p5.1 p6.1 = 0)
    (hCDq : pairingCellMultiplicity q p6.1 p8.1 = 0) :
    mckayWormaldDoubleLinkCount
        (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
          hpoints h15 h26 h37 h48) + 1 =
      mckayWormaldDoubleLinkCount q := by
  let r := mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
    hpoints h15 h26 h37 h48
  let bc : Fin n × Fin n :=
    if p2.1 < p6.1 then (p2.1, p6.1) else (p6.1, p2.1)
  have hBCne : p2.1 ≠ p6.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (4 : Fin 6)) (by decide))
  have hBCq' : pairingCellMultiplicity q p6.1 p2.1 = 2 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q p6.1 p2.1]
    exact hBCq
  have hbc_mem : bc ∈ mckayWormaldDoubleLinkFinset q := by
    by_cases hlt : p2.1 < p6.1
    · simp [mckayWormaldDoubleLinkFinset, bc, hlt, hBCq]
    · have hgt : p6.1 < p2.1 := (lt_or_gt_of_ne hBCne).resolve_left hlt
      simp [mckayWormaldDoubleLinkFinset, bc, hlt, hgt, hBCq']
  have hset := mckayWormaldDSwitching_doubleLinkFinset_erase
    q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 hB hC hcells
      hAAq hBCq hDDq hABq hBDq hApcq hCDq
  change (mckayWormaldDoubleLinkFinset r).card + 1 =
    (mckayWormaldDoubleLinkFinset q).card
  rw [hset]
  exact Finset.card_erase_add_one hbc_mem

/-- A `d`-switching satisfying the multiplicity conditions keeps the loop and triple-link counts and
lowers the double-link count by one. -/
theorem mckayWormaldDSwitching_linkCounts_eq
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (p1 p2 p3 p4 p5 p6 p7 p8 : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8))
    (h15 : q.1 p1 = p5) (h26 : q.1 p2 = p6)
    (h37 : q.1 p3 = p7) (h48 : q.1 p4 = p8)
    (hB : p2.1 = p3.1) (hC : p6.1 = p7.1)
    (hcells : mckayWormaldDSwitchingSixCellsDistinct p1 p2 p3 p4 p5 p6 p7 p8)
    (hAAq : pairingCellMultiplicity q p1.1 p5.1 = 1)
    (hBCq : pairingCellMultiplicity q p2.1 p6.1 = 2)
    (hDDq : pairingCellMultiplicity q p4.1 p8.1 = 1)
    (hABq : pairingCellMultiplicity q p1.1 p2.1 = 0)
    (hBDq : pairingCellMultiplicity q p2.1 p4.1 = 0)
    (hApcq : pairingCellMultiplicity q p5.1 p6.1 = 0)
    (hCDq : pairingCellMultiplicity q p6.1 p8.1 = 0) :
    mckayWormaldLoopPairCount
        (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
          hpoints h15 h26 h37 h48) =
      mckayWormaldLoopPairCount q ∧
    mckayWormaldDoubleLinkCount
        (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
          hpoints h15 h26 h37 h48) + 1 =
      mckayWormaldDoubleLinkCount q ∧
    mckayWormaldTripleLinkCount
        (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
          hpoints h15 h26 h37 h48) =
      mckayWormaldTripleLinkCount q := by
  constructor
  · unfold mckayWormaldLoopPairCount
    rw [mckayWormaldDSwitching_loopPairFinset_eq q p1 p2 p3 p4 p5 p6 p7 p8
      hpoints h15 h26 h37 h48 hB hC hcells]
  constructor
  · exact mckayWormaldDSwitching_doubleLinkCount_sub_one
      q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 hB hC hcells
      hAAq hBCq hDDq hABq hBDq hApcq hCDq
  · unfold mckayWormaldTripleLinkCount
    rw [mckayWormaldDSwitching_tripleLinkFinset_eq q p1 p2 p3 p4 p5 p6 p7 p8
      hpoints h15 h26 h37 h48 hB hC hcells hAAq hBCq hDDq hABq hBDq hApcq hCDq]

/-- A `d`-switching satisfying the multiplicity conditions maps a truncated configuration to a
truncated configuration. -/
theorem mckayWormaldDSwitching_truncated
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (hq : mckayWormaldTruncated q)
    (p1 p2 p3 p4 p5 p6 p7 p8 : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8))
    (h15 : q.1 p1 = p5) (h26 : q.1 p2 = p6)
    (h37 : q.1 p3 = p7) (h48 : q.1 p4 = p8)
    (hB : p2.1 = p3.1) (hC : p6.1 = p7.1)
    (hcells : mckayWormaldDSwitchingSixCellsDistinct p1 p2 p3 p4 p5 p6 p7 p8)
    (hAAq : pairingCellMultiplicity q p1.1 p5.1 = 1)
    (hBCq : pairingCellMultiplicity q p2.1 p6.1 = 2)
    (hDDq : pairingCellMultiplicity q p4.1 p8.1 = 1)
    (hABq : pairingCellMultiplicity q p1.1 p2.1 = 0)
    (hBDq : pairingCellMultiplicity q p2.1 p4.1 = 0)
    (hApcq : pairingCellMultiplicity q p5.1 p6.1 = 0)
    (hCDq : pairingCellMultiplicity q p6.1 p8.1 = 0) :
    mckayWormaldTruncated
      (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
        hpoints h15 h26 h37 h48) := by
  let r := mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
    hpoints h15 h26 h37 h48
  let directed : Fin n → Fin n → Prop := fun u v =>
    (u = p1.1 ∧ (v = p5.1 ∨ v = p2.1)) ∨
      (u = p2.1 ∧ (v = p6.1 ∨ v = p1.1 ∨ v = p4.1)) ∨
        (u = p4.1 ∧ (v = p8.1 ∨ v = p2.1)) ∨
          (u = p5.1 ∧ (v = p1.1 ∨ v = p6.1)) ∨
            (u = p6.1 ∧ (v = p2.1 ∨ v = p5.1 ∨ v = p8.1)) ∨
              (u = p8.1 ∧ (v = p4.1 ∨ v = p6.1))
  have hbad_of_old (u v : Fin n) (j : Fin 8)
      (hj :
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8 j).1 = u)
      (hv :
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
          (mckayWormaldDSwitchingOldIndex j)).1 = v) : directed u v := by
    fin_cases j <;>
      simp [directed, mckayWormaldDSwitchingPointMap,
        mckayWormaldDSwitchingOldIndex, hB, hC] at hj hv ⊢ <;>
      aesop
  have hbad_of_new (u v : Fin n) (j : Fin 8)
      (hj :
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8 j).1 = u)
      (hv :
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
          (mckayWormaldDSwitchingNewIndex j)).1 = v) : directed u v := by
    fin_cases j <;>
      simp [directed, mckayWormaldDSwitchingPointMap,
        mckayWormaldDSwitchingNewIndex, hB, hC] at hj hv ⊢ <;>
      aesop
  have hcellpair_of_not_bad (u v : Fin n) (hnot : ¬ directed u v) :
      ∀ j : Fin 8,
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8 j).1 = u →
          (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
            (mckayWormaldDSwitchingOldIndex j)).1 ≠ v ∧
          (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
            (mckayWormaldDSwitchingNewIndex j)).1 ≠ v := by
    intro j hj
    constructor
    · intro hv
      exact hnot (hbad_of_old u v j hj hv)
    · intro hv
      exact hnot (hbad_of_new u v j hj hv)
  have hmult_of_not_bad (u v : Fin n) (hnot : ¬ directed u v) :
      pairingCellMultiplicity r u v = pairingCellMultiplicity q u v := by
    simpa [r] using
      (mckayWormaldDSwitching_pairingCellMultiplicity_eq_of_cell_pair_untouched
        q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 u v
        (hcellpair_of_not_bad u v hnot))
  have hAB : p1.1 ≠ p2.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (0 : Fin 6)) (j := (1 : Fin 6)) (by decide))
  have hAA' : p1.1 ≠ p5.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (0 : Fin 6)) (j := (3 : Fin 6)) (by decide))
  have hBC : p2.1 ≠ p6.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (4 : Fin 6)) (by decide))
  have hBD : p2.1 ≠ p4.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (2 : Fin 6)) (by decide))
  have hDD' : p4.1 ≠ p8.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (2 : Fin 6)) (j := (5 : Fin 6)) (by decide))
  have hA'C : p5.1 ≠ p6.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (3 : Fin 6)) (j := (4 : Fin 6)) (by decide))
  have hCD' : p6.1 ≠ p8.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (4 : Fin 6)) (j := (5 : Fin 6)) (by decide))
  have hAAr : pairingCellMultiplicity r p1.1 p5.1 = 0 := by
    have h' : pairingCellMultiplicity r p1.1 p5.1 + 1 =
        pairingCellMultiplicity q p1.1 p5.1 := by
      simpa [r] using
        (mckayWormaldDSwitching_pairingCellMultiplicity_A_to_Aprime
          q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 hB hC hcells)
    omega
  have hBCr : pairingCellMultiplicity r p2.1 p6.1 = 0 := by
    have h' : pairingCellMultiplicity r p2.1 p6.1 + 2 =
        pairingCellMultiplicity q p2.1 p6.1 := by
      simpa [r] using
        (mckayWormaldDSwitching_pairingCellMultiplicity_B_to_C
          q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 hB hC hcells)
    omega
  have hDDr : pairingCellMultiplicity r p4.1 p8.1 = 0 := by
    have h' : pairingCellMultiplicity r p4.1 p8.1 + 1 =
        pairingCellMultiplicity q p4.1 p8.1 := by
      simpa [r] using
        (mckayWormaldDSwitching_pairingCellMultiplicity_D_to_Dprime
          q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 hB hC hcells)
    omega
  have hABr : pairingCellMultiplicity r p1.1 p2.1 = 1 := by
    have h' : pairingCellMultiplicity r p1.1 p2.1 =
        pairingCellMultiplicity q p1.1 p2.1 + 1 := by
      simpa [r] using
        (mckayWormaldDSwitching_pairingCellMultiplicity_A_to_B
          q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 hB hC hcells)
    omega
  have hBDr : pairingCellMultiplicity r p2.1 p4.1 = 1 := by
    have h' : pairingCellMultiplicity r p2.1 p4.1 =
        pairingCellMultiplicity q p2.1 p4.1 + 1 := by
      simpa [r] using
        (mckayWormaldDSwitching_pairingCellMultiplicity_B_to_D
          q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 hB hC hcells)
    omega
  have hApc_r : pairingCellMultiplicity r p5.1 p6.1 = 1 := by
    have h' : pairingCellMultiplicity r p5.1 p6.1 =
        pairingCellMultiplicity q p5.1 p6.1 + 1 := by
      simpa [r] using
        (mckayWormaldDSwitching_pairingCellMultiplicity_Aprime_to_C
          q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 hB hC hcells)
    omega
  have hCD_r : pairingCellMultiplicity r p6.1 p8.1 = 1 := by
    have h' : pairingCellMultiplicity r p6.1 p8.1 =
        pairingCellMultiplicity q p6.1 p8.1 + 1 := by
      simpa [r] using
        (mckayWormaldDSwitching_pairingCellMultiplicity_C_to_Dprime
          q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 hB hC hcells)
    omega
  have hcommr (u v : Fin n) :
      pairingCellMultiplicity r u v = pairingCellMultiplicity r v u :=
    mckayWormald_pairingCellMultiplicity_comm r u v
  have hABr' : pairingCellMultiplicity r p2.1 p1.1 = 1 := by
    rw [hcommr p2.1 p1.1]
    exact hABr
  have hBDr' : pairingCellMultiplicity r p4.1 p2.1 = 1 := by
    rw [hcommr p4.1 p2.1]
    exact hBDr
  have hAAr' : pairingCellMultiplicity r p5.1 p1.1 = 0 := by
    rw [hcommr p5.1 p1.1]
    exact hAAr
  have hBCr' : pairingCellMultiplicity r p6.1 p2.1 = 0 := by
    rw [hcommr p6.1 p2.1]
    exact hBCr
  have hApc_r' : pairingCellMultiplicity r p6.1 p5.1 = 1 := by
    rw [hcommr p6.1 p5.1]
    exact hApc_r
  have hDDr' : pairingCellMultiplicity r p8.1 p4.1 = 0 := by
    rw [hcommr p8.1 p4.1]
    exact hDDr
  have hCD_r' : pairingCellMultiplicity r p8.1 p6.1 = 1 := by
    rw [hcommr p8.1 p6.1]
    exact hCD_r
  have hbad_target_le_three (u v : Fin n) (h : directed u v) :
      pairingCellMultiplicity r u v ≤ 3 := by
    simp only [directed] at h
    rcases h with h | h | h | h | h | h
    · rcases h with ⟨hu, hv | hv⟩
      · simp [hu, hv, hAAr]
      · simp [hu, hv, hABr]
    · rcases h with ⟨hu, hv | hv | hv⟩
      · simp [hu, hv, hBCr]
      · simp [hu, hv, hABr']
      · simp [hu, hv, hBDr]
    · rcases h with ⟨hu, hv | hv⟩
      · simp [hu, hv, hDDr]
      · simp [hu, hv, hBDr']
    · rcases h with ⟨hu, hv | hv⟩
      · simp [hu, hv, hAAr']
      · simp [hu, hv, hApc_r]
    · rcases h with ⟨hu, hv | hv | hv⟩
      · simp [hu, hv, hBCr']
      · simp [hu, hv, hApc_r']
      · simp [hu, hv, hCD_r]
    · rcases h with ⟨hu, hv | hv⟩
      · simp [hu, hv, hDDr']
      · simp [hu, hv, hCD_r']
  have hdiag : ∀ u : Fin n, pairingCellMultiplicity r u u ≤ 2 := by
    intro u
    have hnot : ¬ directed u u := by
      intro h
      simp only [directed] at h
      rcases h with h | h | h | h | h | h
      · rcases h with ⟨hu, hv | hv⟩
        · exact hAA' (hu.symm.trans hv)
        · exact hAB (hu.symm.trans hv)
      · rcases h with ⟨hu, hv | hv | hv⟩
        · exact hBC (hu.symm.trans hv)
        · exact hAB (hv.symm.trans hu)
        · exact hBD (hu.symm.trans hv)
      · rcases h with ⟨hu, hv | hv⟩
        · exact hDD' (hu.symm.trans hv)
        · exact hBD (hv.symm.trans hu)
      · rcases h with ⟨hu, hv | hv⟩
        · exact hAA' (hv.symm.trans hu)
        · exact hA'C (hu.symm.trans hv)
      · rcases h with ⟨hu, hv | hv | hv⟩
        · exact hBC (hv.symm.trans hu)
        · exact hA'C (hv.symm.trans hu)
        · exact hCD' (hu.symm.trans hv)
      · rcases h with ⟨hu, hv | hv⟩
        · exact hDD' (hv.symm.trans hu)
        · exact hCD' (hv.symm.trans hu)
    rw [hmult_of_not_bad u u hnot]
    exact hq.1 u
  have hdistinct : ∀ u v : Fin n, u < v →
      pairingCellMultiplicity r u v ≤ 3 := by
    intro u v huv
    by_cases hbad : directed u v
    · exact hbad_target_le_three u v hbad
    · rw [hmult_of_not_bad u v hbad]
      exact hq.2 u v huv
  unfold mckayWormaldTruncated
  exact ⟨hdiag, hdistinct⟩

/-- A `d`-switching satisfying the multiplicity conditions maps a truncated configuration of class
`i` to one of class `mckayWormaldClassIndexDoublePred i`. -/
theorem mckayWormaldDSwitching_classIndex_eq_doublePred
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (hq : mckayWormaldTruncated q)
    (p1 p2 p3 p4 p5 p6 p7 p8 : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8))
    (h15 : q.1 p1 = p5) (h26 : q.1 p2 = p6)
    (h37 : q.1 p3 = p7) (h48 : q.1 p4 = p8)
    (hB : p2.1 = p3.1) (hC : p6.1 = p7.1)
    (hcells : mckayWormaldDSwitchingSixCellsDistinct p1 p2 p3 p4 p5 p6 p7 p8)
    (hAAq : pairingCellMultiplicity q p1.1 p5.1 = 1)
    (hBCq : pairingCellMultiplicity q p2.1 p6.1 = 2)
    (hDDq : pairingCellMultiplicity q p4.1 p8.1 = 1)
    (hABq : pairingCellMultiplicity q p1.1 p2.1 = 0)
    (hBDq : pairingCellMultiplicity q p2.1 p4.1 = 0)
    (hApcq : pairingCellMultiplicity q p5.1 p6.1 = 0)
    (hCDq : pairingCellMultiplicity q p6.1 p8.1 = 0) :
    mckayWormaldClassIndexOf
        (⟨mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
            hpoints h15 h26 h37 h48,
          mckayWormaldDSwitching_truncated q hq p1 p2 p3 p4 p5 p6 p7 p8
            hpoints h15 h26 h37 h48 hB hC hcells
            hAAq hBCq hDDq hABq hBDq hApcq hCDq⟩ :
          mckayWormaldTruncatedCarrier n d) =
      mckayWormaldClassIndexDoublePred
        (mckayWormaldClassIndexOf
          (⟨q, hq⟩ : mckayWormaldTruncatedCarrier n d)) := by
  let r := mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
    hpoints h15 h26 h37 h48
  let hr := mckayWormaldDSwitching_truncated q hq p1 p2 p3 p4 p5 p6 p7 p8
    hpoints h15 h26 h37 h48 hB hC hcells hAAq hBCq hDDq hABq hBDq hApcq hCDq
  have hcounts := mckayWormaldDSwitching_linkCounts_eq
    q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48 hB hC hcells
      hAAq hBCq hDDq hABq hBDq hApcq hCDq
  change mckayWormaldClassIndexOf
      (⟨r, hr⟩ : mckayWormaldTruncatedCarrier n d) =
    mckayWormaldClassIndexDoublePred
      (mckayWormaldClassIndexOf
        (⟨q, hq⟩ : mckayWormaldTruncatedCarrier n d))
  apply Prod.ext
  · apply Fin.ext
    simpa [mckayWormaldClassIndexOf, mckayWormaldClassIndexDoublePred, r, hr]
      using hcounts.1
  · apply Prod.ext
    · apply Fin.ext
      change mckayWormaldDoubleLinkCount r =
        mckayWormaldDoubleLinkCount q - 1
      have hdouble :
          mckayWormaldDoubleLinkCount r + 1 =
            mckayWormaldDoubleLinkCount q := by
        simpa [r] using hcounts.2.1
      omega
    · apply Fin.ext
      simpa [mckayWormaldClassIndexOf, mckayWormaldClassIndexDoublePred, r, hr]
        using hcounts.2.2

/-- The eight labelled points `p1, …, p8` of a `d`-switching, in the paper's order. -/
structure mckayWormaldDSwitchingLabel (n d : ℕ) where
  p1 : Fin n × Fin d
  p2 : Fin n × Fin d
  p3 : Fin n × Fin d
  p4 : Fin n × Fin d
  p5 : Fin n × Fin d
  p6 : Fin n × Fin d
  p7 : Fin n × Fin d
  p8 : Fin n × Fin d
deriving DecidableEq

noncomputable instance mckayWormaldDSwitchingLabelFinite (n d : ℕ) :
    Finite (mckayWormaldDSwitchingLabel n d) :=
  Finite.of_injective
    (fun x => (x.p1, x.p2, x.p3, x.p4, x.p5, x.p6, x.p7, x.p8))
    (by
      intro x y h
      cases x
      cases y
      simp_all)

noncomputable instance mckayWormaldDSwitchingLabelFintype (n d : ℕ) :
    Fintype (mckayWormaldDSwitchingLabel n d) :=
  Fintype.ofFinite _

/-- The label `x` is a valid forward `d`-switching at `q`: the eight points are distinct, `q` pairs
`p1p5`, `p2p6`, `p3p7`, `p4p8`, `p2, p3` share the cell `B` and `p6, p7` the cell `C`, the six
cells `A, B, D, A', C, D'` are distinct, `A–A'` and `D–D'` carry one link, `B–C` carries two, and
`A–B`, `B–D`, `A'–C`, `C–D'` carry none. -/
def mckayWormaldDSwitchingForwardPredicate
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (x : mckayWormaldDSwitchingLabel n d) : Prop :=
  Function.Injective
      (mckayWormaldDSwitchingPointMap x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8) ∧
  q.1 x.p1 = x.p5 ∧ q.1 x.p2 = x.p6 ∧ q.1 x.p3 = x.p7 ∧ q.1 x.p4 = x.p8 ∧
  x.p2.1 = x.p3.1 ∧ x.p6.1 = x.p7.1 ∧
  mckayWormaldDSwitchingSixCellsDistinct
    x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 ∧
  pairingCellMultiplicity q x.p1.1 x.p5.1 = 1 ∧
  pairingCellMultiplicity q x.p2.1 x.p6.1 = 2 ∧
  pairingCellMultiplicity q x.p4.1 x.p8.1 = 1 ∧
  pairingCellMultiplicity q x.p1.1 x.p2.1 = 0 ∧
  pairingCellMultiplicity q x.p2.1 x.p4.1 = 0 ∧
  pairingCellMultiplicity q x.p5.1 x.p6.1 = 0 ∧
  pairingCellMultiplicity q x.p6.1 x.p8.1 = 0

/-- The label `x` is a valid reverse `d`-switching at `q`: the eight points are distinct, `q` pairs
`p1p2`, `p3p4`, `p5p6`, `p7p8`, `p2, p3` share a cell and `p6, p7` share a cell, the six cells are
distinct, `A–A'`, `B–C`, `D–D'` carry no link, and `A–B`, `B–D`, `A'–C`, `C–D'` carry exactly
one. -/
def mckayWormaldDSwitchingReversePredicate
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (x : mckayWormaldDSwitchingLabel n d) : Prop :=
  Function.Injective
      (mckayWormaldDSwitchingPointMap x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8) ∧
  q.1 x.p1 = x.p2 ∧ q.1 x.p3 = x.p4 ∧ q.1 x.p5 = x.p6 ∧ q.1 x.p7 = x.p8 ∧
  x.p2.1 = x.p3.1 ∧ x.p6.1 = x.p7.1 ∧
  mckayWormaldDSwitchingSixCellsDistinct
    x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 ∧
  pairingCellMultiplicity q x.p1.1 x.p5.1 = 0 ∧
  pairingCellMultiplicity q x.p2.1 x.p6.1 = 0 ∧
  pairingCellMultiplicity q x.p4.1 x.p8.1 = 0 ∧
  pairingCellMultiplicity q x.p1.1 x.p2.1 = 1 ∧
  pairingCellMultiplicity q x.p2.1 x.p4.1 = 1 ∧
  pairingCellMultiplicity q x.p5.1 x.p6.1 = 1 ∧
  pairingCellMultiplicity q x.p6.1 x.p8.1 = 1

/-- The configuration produced by a valid forward `d`-switching admits the same label as a valid
reverse `d`-switching. -/
theorem mckayWormaldDSwitching_forwardPredicate_implies_reversePredicate
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (x : mckayWormaldDSwitchingLabel n d)
    (hx : mckayWormaldDSwitchingForwardPredicate q x) :
    mckayWormaldDSwitchingReversePredicate
      (mckayWormaldDSwitching q x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
        hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1) x := by
  rcases hx with ⟨hpoints, h15, h26, h37, h48, hB, hC, hcells,
    hAAq, hBCq, hDDq, hABq, hBDq, hApcq, hCDq⟩
  let r := mckayWormaldDSwitching q x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
    hpoints h15 h26 h37 h48
  have hr1 : r.1 x.p1 = x.p2 := by
    change mckayWormaldDSwitchingMate q x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 x.p1 = x.p2
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
        hpoints 0
  have hr3 : r.1 x.p3 = x.p4 := by
    change mckayWormaldDSwitchingMate q x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 x.p3 = x.p4
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
        hpoints 2
  have hr5 : r.1 x.p5 = x.p6 := by
    change mckayWormaldDSwitchingMate q x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 x.p5 = x.p6
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
        hpoints 4
  have hr7 : r.1 x.p7 = x.p8 := by
    change mckayWormaldDSwitchingMate q x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 x.p7 = x.p8
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
        hpoints 6
  have hAA :
      pairingCellMultiplicity r x.p1.1 x.p5.1 + 1 =
        pairingCellMultiplicity q x.p1.1 x.p5.1 := by
    simpa [r] using
      (mckayWormaldDSwitching_pairingCellMultiplicity_A_to_Aprime
        q x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 hpoints h15 h26 h37 h48 hB hC
        hcells)
  have hBC :
      pairingCellMultiplicity r x.p2.1 x.p6.1 + 2 =
        pairingCellMultiplicity q x.p2.1 x.p6.1 := by
    simpa [r] using
      (mckayWormaldDSwitching_pairingCellMultiplicity_B_to_C
        q x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 hpoints h15 h26 h37 h48 hB hC
        hcells)
  have hDD :
      pairingCellMultiplicity r x.p4.1 x.p8.1 + 1 =
        pairingCellMultiplicity q x.p4.1 x.p8.1 := by
    simpa [r] using
      (mckayWormaldDSwitching_pairingCellMultiplicity_D_to_Dprime
        q x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 hpoints h15 h26 h37 h48 hB hC
        hcells)
  have hAB :
      pairingCellMultiplicity r x.p1.1 x.p2.1 =
        pairingCellMultiplicity q x.p1.1 x.p2.1 + 1 := by
    simpa [r] using
      (mckayWormaldDSwitching_pairingCellMultiplicity_A_to_B
        q x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 hpoints h15 h26 h37 h48 hB hC
        hcells)
  have hBD :
      pairingCellMultiplicity r x.p2.1 x.p4.1 =
        pairingCellMultiplicity q x.p2.1 x.p4.1 + 1 := by
    simpa [r] using
      (mckayWormaldDSwitching_pairingCellMultiplicity_B_to_D
        q x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 hpoints h15 h26 h37 h48 hB hC
        hcells)
  have hApc :
      pairingCellMultiplicity r x.p5.1 x.p6.1 =
        pairingCellMultiplicity q x.p5.1 x.p6.1 + 1 := by
    simpa [r] using
      (mckayWormaldDSwitching_pairingCellMultiplicity_Aprime_to_C
        q x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 hpoints h15 h26 h37 h48 hB hC
        hcells)
  have hCD :
      pairingCellMultiplicity r x.p6.1 x.p8.1 =
        pairingCellMultiplicity q x.p6.1 x.p8.1 + 1 := by
    simpa [r] using
      (mckayWormaldDSwitching_pairingCellMultiplicity_C_to_Dprime
        q x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 hpoints h15 h26 h37 h48 hB hC
        hcells)
  have hAA0 : pairingCellMultiplicity r x.p1.1 x.p5.1 = 0 := by omega
  have hBC0 : pairingCellMultiplicity r x.p2.1 x.p6.1 = 0 := by omega
  have hDD0 : pairingCellMultiplicity r x.p4.1 x.p8.1 = 0 := by omega
  have hAB1 : pairingCellMultiplicity r x.p1.1 x.p2.1 = 1 := by omega
  have hBD1 : pairingCellMultiplicity r x.p2.1 x.p4.1 = 1 := by omega
  have hApc1 : pairingCellMultiplicity r x.p5.1 x.p6.1 = 1 := by omega
  have hCD1 : pairingCellMultiplicity r x.p6.1 x.p8.1 = 1 := by omega
  change mckayWormaldDSwitchingReversePredicate r x
  exact ⟨hpoints, hr1, hr3, hr5, hr7, hB, hC, hcells,
    hAA0, hBC0, hDD0, hAB1, hBD1, hApc1, hCD1⟩

/-- The relabelling `p1 p2 p3 p4 p5 p6 p7 p8 ↦ p1 p5 p3 p7 p2 p6 p4 p8` that turns the new pairs of
a `d`-switching into the old pairs of the reverse switching. -/
def mckayWormaldDSwitchingReverseIndex : Fin 8 → Fin 8 :=
  ![0, 4, 2, 6, 1, 5, 3, 7]

lemma mckayWormaldDSwitchingReverseIndex_involutive :
    Function.Involutive mckayWormaldDSwitchingReverseIndex := by
  intro i
  fin_cases i <;> rfl

lemma mckayWormaldDSwitching_reorderedPointMap_apply
    {α : Type*} (p1 p2 p3 p4 p5 p6 p7 p8 : α) (i : Fin 8) :
    mckayWormaldDSwitchingPointMap p1 p5 p3 p7 p2 p6 p4 p8 i =
      mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
        (mckayWormaldDSwitchingReverseIndex i) := by
  fin_cases i <;> rfl

lemma mckayWormaldDSwitching_reverseNewIndex_apply (i : Fin 8) :
    mckayWormaldDSwitchingReverseIndex
        (mckayWormaldDSwitchingNewIndex
          (mckayWormaldDSwitchingReverseIndex i)) =
      mckayWormaldDSwitchingOldIndex i := by
  fin_cases i <;> rfl

lemma mckayWormaldDSwitching_reorderedNewIndex_apply
    {α : Type*} (p1 p2 p3 p4 p5 p6 p7 p8 : α) (i : Fin 8) :
    mckayWormaldDSwitchingPointMap p1 p5 p3 p7 p2 p6 p4 p8
        (mckayWormaldDSwitchingNewIndex
          (mckayWormaldDSwitchingReverseIndex i)) =
      mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
        (mckayWormaldDSwitchingOldIndex i) := by
  rw [mckayWormaldDSwitching_reorderedPointMap_apply,
    mckayWormaldDSwitching_reverseNewIndex_apply]

lemma mckayWormaldDSwitching_reorderedPointMap_injective
    {n d : ℕ} {p1 p2 p3 p4 p5 p6 p7 p8 : Fin n × Fin d}
    (hpoints : Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8)) :
    Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p5 p3 p7 p2 p6 p4 p8) := by
  intro i j hij
  have hbase :
      mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
          (mckayWormaldDSwitchingReverseIndex i) =
        mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
          (mckayWormaldDSwitchingReverseIndex j) := by
    rw [← mckayWormaldDSwitching_reorderedPointMap_apply,
      ← mckayWormaldDSwitching_reorderedPointMap_apply]
    exact hij
  have hindex := hpoints hbase
  have hindex' := congrArg mckayWormaldDSwitchingReverseIndex hindex
  calc
    i = mckayWormaldDSwitchingReverseIndex
        (mckayWormaldDSwitchingReverseIndex i) :=
      (mckayWormaldDSwitchingReverseIndex_involutive i).symm
    _ = mckayWormaldDSwitchingReverseIndex
        (mckayWormaldDSwitchingReverseIndex j) := hindex'
    _ = j := mckayWormaldDSwitchingReverseIndex_involutive j

/-- Applying the reverse `d`-switching (labels `p1 p5 p3 p7 p2 p6 p4 p8`) to the switched
configuration recovers the original pairing `q`. -/
theorem mckayWormaldDSwitching_inverse
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (p1 p2 p3 p4 p5 p6 p7 p8 : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8))
    (h15 : q.1 p1 = p5) (h26 : q.1 p2 = p6)
    (h37 : q.1 p3 = p7) (h48 : q.1 p4 = p8)
    (hrev : Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p5 p3 p7 p2 p6 p4 p8))
    (hqa :
      (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
        hpoints h15 h26 h37 h48).1 p1 = p2)
    (hqb :
      (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
        hpoints h15 h26 h37 h48).1 p5 = p6)
    (hqc :
      (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
        hpoints h15 h26 h37 h48).1 p3 = p4)
    (hqd :
      (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
        hpoints h15 h26 h37 h48).1 p7 = p8) :
    mckayWormaldDSwitching
        (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
          hpoints h15 h26 h37 h48)
        p1 p5 p3 p7 p2 p6 p4 p8 hrev hqa hqb hqc hqd = q := by
  let r := mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8
    hpoints h15 h26 h37 h48
  have hold (i : Fin 8) :
      q.1 (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8 i) =
        mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
          (mckayWormaldDSwitchingOldIndex i) :=
    mckayWormaldDSwitchingOldPairLaw q p1 p2 p3 p4 p5 p6 p7 p8 h15 h26 h37 h48 i
  apply Subtype.ext
  funext x
  change mckayWormaldDSwitchingMate r p1 p5 p3 p7 p2 p6 p4 p8 x = q.1 x
  by_cases hx : x ∈ Set.range
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8)
  · rcases hx with ⟨i, rfl⟩
    have hi :
        mckayWormaldDSwitchingPointMap p1 p5 p3 p7 p2 p6 p4 p8
            (mckayWormaldDSwitchingReverseIndex i) =
          mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8 i := by
      rw [mckayWormaldDSwitching_reorderedPointMap_apply,
        mckayWormaldDSwitchingReverseIndex_involutive]
    have hm := mckayWormaldDSwitchingMate_apply r p1 p5 p3 p7 p2 p6 p4 p8
      hrev (mckayWormaldDSwitchingReverseIndex i)
    calc
      mckayWormaldDSwitchingMate r p1 p5 p3 p7 p2 p6 p4 p8
          (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8 i) =
        mckayWormaldDSwitchingMate r p1 p5 p3 p7 p2 p6 p4 p8
          (mckayWormaldDSwitchingPointMap p1 p5 p3 p7 p2 p6 p4 p8
            (mckayWormaldDSwitchingReverseIndex i)) := by rw [hi]
      _ = mckayWormaldDSwitchingPointMap p1 p5 p3 p7 p2 p6 p4 p8
          (mckayWormaldDSwitchingNewIndex
            (mckayWormaldDSwitchingReverseIndex i)) := hm
      _ = mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
          (mckayWormaldDSwitchingOldIndex i) :=
        mckayWormaldDSwitching_reorderedNewIndex_apply p1 p2 p3 p4 p5 p6 p7 p8 i
      _ = q.1 (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8 i) :=
        (hold i).symm
  · have hrx : r.1 x = q.1 x := by
      change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 x = q.1 x
      simp [mckayWormaldDSwitchingMate, hx]
    have hxrev : x ∉ Set.range
        (mckayWormaldDSwitchingPointMap p1 p5 p3 p7 p2 p6 p4 p8) := by
      intro hrange
      rcases hrange with ⟨i, hi⟩
      apply hx
      refine ⟨mckayWormaldDSwitchingReverseIndex i, ?_⟩
      calc
        mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
            (mckayWormaldDSwitchingReverseIndex i) =
          mckayWormaldDSwitchingPointMap p1 p5 p3 p7 p2 p6 p4 p8 i :=
            (mckayWormaldDSwitching_reorderedPointMap_apply
              p1 p2 p3 p4 p5 p6 p7 p8 i).symm
        _ = x := hi
    unfold mckayWormaldDSwitchingMate
    rw [dite_eq_right hxrev]
    exact hrx

/-- Applying the reverse `d`-switching for a valid reverse label gives a configuration at which the
same label is a valid forward `d`-switching. -/
theorem mckayWormaldDSwitching_reversePredicate_implies_forwardPredicate
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (x : mckayWormaldDSwitchingLabel n d)
    (hx : mckayWormaldDSwitchingReversePredicate q x) :
    mckayWormaldDSwitchingForwardPredicate
      (mckayWormaldDSwitching q x.p1 x.p5 x.p3 x.p7 x.p2 x.p6 x.p4 x.p8
        (mckayWormaldDSwitching_reorderedPointMap_injective hx.1)
        hx.2.1 hx.2.2.2.1 hx.2.2.1 hx.2.2.2.2.1) x := by
  rcases hx with ⟨hpoints, h12, h34, h56, h78, hB, hC, hcells,
    hAAq, hBCq, hDDq, hABq, hBDq, hApcq, hCDq⟩
  let hrev := mckayWormaldDSwitching_reorderedPointMap_injective hpoints
  let r := mckayWormaldDSwitching q x.p1 x.p5 x.p3 x.p7 x.p2 x.p6 x.p4 x.p8
    hrev h12 h56 h34 h78
  have hr1 : r.1 x.p1 = x.p5 := by
    change mckayWormaldDSwitchingMate q x.p1 x.p5 x.p3 x.p7 x.p2 x.p6 x.p4 x.p8 x.p1 =
      x.p5
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q x.p1 x.p5 x.p3 x.p7 x.p2 x.p6 x.p4 x.p8
        hrev 0
  have hr2 : r.1 x.p2 = x.p6 := by
    change mckayWormaldDSwitchingMate q x.p1 x.p5 x.p3 x.p7 x.p2 x.p6 x.p4 x.p8 x.p2 =
      x.p6
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q x.p1 x.p5 x.p3 x.p7 x.p2 x.p6 x.p4 x.p8
        hrev 4
  have hr3 : r.1 x.p3 = x.p7 := by
    change mckayWormaldDSwitchingMate q x.p1 x.p5 x.p3 x.p7 x.p2 x.p6 x.p4 x.p8 x.p3 =
      x.p7
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q x.p1 x.p5 x.p3 x.p7 x.p2 x.p6 x.p4 x.p8
        hrev 2
  have hr4 : r.1 x.p4 = x.p8 := by
    change mckayWormaldDSwitchingMate q x.p1 x.p5 x.p3 x.p7 x.p2 x.p6 x.p4 x.p8 x.p4 =
      x.p8
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q x.p1 x.p5 x.p3 x.p7 x.p2 x.p6 x.p4 x.p8
        hrev 6
  have hswitch :
      mckayWormaldDSwitching r x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
        hpoints hr1 hr2 hr3 hr4 = q := by
    simpa [r, hrev] using
      (mckayWormaldDSwitching_inverse
        q x.p1 x.p5 x.p3 x.p7 x.p2 x.p6 x.p4 x.p8
        hrev h12 h56 h34 h78 hpoints hr1 hr2 hr3 hr4)
  have hAA :
      pairingCellMultiplicity q x.p1.1 x.p5.1 + 1 =
        pairingCellMultiplicity r x.p1.1 x.p5.1 := by
    have h := mckayWormaldDSwitching_pairingCellMultiplicity_A_to_Aprime
      r x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 hpoints hr1 hr2 hr3 hr4 hB hC
      hcells
    rw [hswitch] at h
    exact h
  have hBC :
      pairingCellMultiplicity q x.p2.1 x.p6.1 + 2 =
        pairingCellMultiplicity r x.p2.1 x.p6.1 := by
    have h := mckayWormaldDSwitching_pairingCellMultiplicity_B_to_C
      r x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 hpoints hr1 hr2 hr3 hr4 hB hC
      hcells
    rw [hswitch] at h
    exact h
  have hDD :
      pairingCellMultiplicity q x.p4.1 x.p8.1 + 1 =
        pairingCellMultiplicity r x.p4.1 x.p8.1 := by
    have h := mckayWormaldDSwitching_pairingCellMultiplicity_D_to_Dprime
      r x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 hpoints hr1 hr2 hr3 hr4 hB hC
      hcells
    rw [hswitch] at h
    exact h
  have hAB :
      pairingCellMultiplicity q x.p1.1 x.p2.1 =
        pairingCellMultiplicity r x.p1.1 x.p2.1 + 1 := by
    have h := mckayWormaldDSwitching_pairingCellMultiplicity_A_to_B
      r x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 hpoints hr1 hr2 hr3 hr4 hB hC
      hcells
    rw [hswitch] at h
    exact h
  have hBD :
      pairingCellMultiplicity q x.p2.1 x.p4.1 =
        pairingCellMultiplicity r x.p2.1 x.p4.1 + 1 := by
    have h := mckayWormaldDSwitching_pairingCellMultiplicity_B_to_D
      r x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 hpoints hr1 hr2 hr3 hr4 hB hC
      hcells
    rw [hswitch] at h
    exact h
  have hApc :
      pairingCellMultiplicity q x.p5.1 x.p6.1 =
        pairingCellMultiplicity r x.p5.1 x.p6.1 + 1 := by
    have h := mckayWormaldDSwitching_pairingCellMultiplicity_Aprime_to_C
      r x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 hpoints hr1 hr2 hr3 hr4 hB hC
      hcells
    rw [hswitch] at h
    exact h
  have hCD :
      pairingCellMultiplicity q x.p6.1 x.p8.1 =
        pairingCellMultiplicity r x.p6.1 x.p8.1 + 1 := by
    have h := mckayWormaldDSwitching_pairingCellMultiplicity_C_to_Dprime
      r x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 hpoints hr1 hr2 hr3 hr4 hB hC
      hcells
    rw [hswitch] at h
    exact h
  have hAA1 : pairingCellMultiplicity r x.p1.1 x.p5.1 = 1 := by omega
  have hBC2 : pairingCellMultiplicity r x.p2.1 x.p6.1 = 2 := by omega
  have hDD1 : pairingCellMultiplicity r x.p4.1 x.p8.1 = 1 := by omega
  have hAB0 : pairingCellMultiplicity r x.p1.1 x.p2.1 = 0 := by omega
  have hBD0 : pairingCellMultiplicity r x.p2.1 x.p4.1 = 0 := by omega
  have hApc0 : pairingCellMultiplicity r x.p5.1 x.p6.1 = 0 := by omega
  have hCD0 : pairingCellMultiplicity r x.p6.1 x.p8.1 = 0 := by omega
  change mckayWormaldDSwitchingForwardPredicate r x
  exact ⟨hpoints, hr1, hr2, hr3, hr4, hB, hC, hcells,
    hAA1, hBC2, hDD1, hAB0, hBD0, hApc0, hCD0⟩

/-- The reverse `d`-switching for a valid reverse label maps truncated configurations to truncated
configurations. -/
theorem mckayWormaldDSwitching_reverseTruncated
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (hq : mckayWormaldTruncated q)
    (x : mckayWormaldDSwitchingLabel n d)
    (hx : mckayWormaldDSwitchingReversePredicate q x) :
    mckayWormaldTruncated
      (mckayWormaldDSwitching q x.p1 x.p5 x.p3 x.p7 x.p2 x.p6 x.p4 x.p8
        (mckayWormaldDSwitching_reorderedPointMap_injective hx.1)
        hx.2.1 hx.2.2.2.1 hx.2.2.1 hx.2.2.2.2.1) := by
  have hforward0 := mckayWormaldDSwitching_reversePredicate_implies_forwardPredicate q x hx
  rcases hx with ⟨hpointsQ, h12, h34, h56, h78, hB, hC, hcellsQ,
    hAAq, hBCq, hDDq, hABq, hBDq, hApcq, hCDq⟩
  let hrev := mckayWormaldDSwitching_reorderedPointMap_injective hpointsQ
  let r := mckayWormaldDSwitching q x.p1 x.p5 x.p3 x.p7 x.p2 x.p6 x.p4 x.p8
    hrev h12 h56 h34 h78
  have hforward : mckayWormaldDSwitchingForwardPredicate r x := by
    simpa [r, hrev] using hforward0
  rcases hforward with ⟨hpoints, hr15, hr26, hr37, hr48, hB, hC, hcells,
    hAAr, hBCr, hDDr, hABr, hBDr, hApc_r, hCD_r⟩
  have hswitch :
      mckayWormaldDSwitching r x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
        hpoints hr15 hr26 hr37 hr48 = q := by
    simpa [r, hrev] using
      (mckayWormaldDSwitching_inverse
        q x.p1 x.p5 x.p3 x.p7 x.p2 x.p6 x.p4 x.p8
        hrev h12 h56 h34 h78 hpoints hr15 hr26 hr37 hr48)
  let directed : Fin n → Fin n → Prop := fun u v =>
    (u = x.p1.1 ∧ (v = x.p5.1 ∨ v = x.p2.1)) ∨
      (u = x.p2.1 ∧ (v = x.p6.1 ∨ v = x.p1.1 ∨ v = x.p4.1)) ∨
        (u = x.p4.1 ∧ (v = x.p8.1 ∨ v = x.p2.1)) ∨
          (u = x.p5.1 ∧ (v = x.p1.1 ∨ v = x.p6.1)) ∨
            (u = x.p6.1 ∧ (v = x.p2.1 ∨ v = x.p5.1 ∨ v = x.p8.1)) ∨
              (u = x.p8.1 ∧ (v = x.p4.1 ∨ v = x.p6.1))
  have hbad_of_old (u v : Fin n) (j : Fin 8)
      (hj :
        (mckayWormaldDSwitchingPointMap x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 j).1 = u)
      (hv :
        (mckayWormaldDSwitchingPointMap x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
          (mckayWormaldDSwitchingOldIndex j)).1 = v) : directed u v := by
    fin_cases j <;>
      simp [directed, mckayWormaldDSwitchingPointMap,
        mckayWormaldDSwitchingOldIndex, hB, hC] at hj hv ⊢ <;>
      aesop
  have hbad_of_new (u v : Fin n) (j : Fin 8)
      (hj :
        (mckayWormaldDSwitchingPointMap x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 j).1 = u)
      (hv :
        (mckayWormaldDSwitchingPointMap x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
          (mckayWormaldDSwitchingNewIndex j)).1 = v) : directed u v := by
    fin_cases j <;>
      simp [directed, mckayWormaldDSwitchingPointMap,
        mckayWormaldDSwitchingNewIndex, hB, hC] at hj hv ⊢ <;>
      aesop
  have hcellpair_of_not_bad (u v : Fin n) (hnot : ¬ directed u v) :
      ∀ j : Fin 8,
        (mckayWormaldDSwitchingPointMap x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 j).1 = u →
          (mckayWormaldDSwitchingPointMap x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
            (mckayWormaldDSwitchingOldIndex j)).1 ≠ v ∧
          (mckayWormaldDSwitchingPointMap x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
            (mckayWormaldDSwitchingNewIndex j)).1 ≠ v := by
    intro j hj
    constructor
    · intro hv
      exact hnot (hbad_of_old u v j hj hv)
    · intro hv
      exact hnot (hbad_of_new u v j hj hv)
  have hmult_of_not_bad (u v : Fin n) (hnot : ¬ directed u v) :
      pairingCellMultiplicity r u v = pairingCellMultiplicity q u v := by
    have h := mckayWormaldDSwitching_pairingCellMultiplicity_eq_of_cell_pair_untouched
      r x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 hpoints hr15 hr26 hr37 hr48 u v
      (hcellpair_of_not_bad u v hnot)
    rw [hswitch] at h
    exact h.symm
  have hAB' : x.p1.1 ≠ x.p2.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (0 : Fin 6)) (j := (1 : Fin 6)) (by decide))
  have hAA' : x.p1.1 ≠ x.p5.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (0 : Fin 6)) (j := (3 : Fin 6)) (by decide))
  have hBC' : x.p2.1 ≠ x.p6.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (4 : Fin 6)) (by decide))
  have hBD' : x.p2.1 ≠ x.p4.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (2 : Fin 6)) (by decide))
  have hDD' : x.p4.1 ≠ x.p8.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (2 : Fin 6)) (j := (5 : Fin 6)) (by decide))
  have hA'C : x.p5.1 ≠ x.p6.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (3 : Fin 6)) (j := (4 : Fin 6)) (by decide))
  have hCD' : x.p6.1 ≠ x.p8.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (4 : Fin 6)) (j := (5 : Fin 6)) (by decide))
  have hcommr (u v : Fin n) :
      pairingCellMultiplicity r u v = pairingCellMultiplicity r v u :=
    mckayWormald_pairingCellMultiplicity_comm r u v
  have hAAr' : pairingCellMultiplicity r x.p5.1 x.p1.1 = 1 := by
    rw [hcommr x.p5.1 x.p1.1]
    exact hAAr
  have hBCr' : pairingCellMultiplicity r x.p6.1 x.p2.1 = 2 := by
    rw [hcommr x.p6.1 x.p2.1]
    exact hBCr
  have hDDr' : pairingCellMultiplicity r x.p8.1 x.p4.1 = 1 := by
    rw [hcommr x.p8.1 x.p4.1]
    exact hDDr
  have hABr' : pairingCellMultiplicity r x.p2.1 x.p1.1 = 0 := by
    rw [hcommr x.p2.1 x.p1.1]
    exact hABr
  have hBDr' : pairingCellMultiplicity r x.p4.1 x.p2.1 = 0 := by
    rw [hcommr x.p4.1 x.p2.1]
    exact hBDr
  have hApc_r' : pairingCellMultiplicity r x.p6.1 x.p5.1 = 0 := by
    rw [hcommr x.p6.1 x.p5.1]
    exact hApc_r
  have hCD_r' : pairingCellMultiplicity r x.p8.1 x.p6.1 = 0 := by
    rw [hcommr x.p8.1 x.p6.1]
    exact hCD_r
  have hbad_target_le_three (u v : Fin n) (h : directed u v) :
      pairingCellMultiplicity r u v ≤ 3 := by
    simp only [directed] at h
    rcases h with h | h | h | h | h | h
    · rcases h with ⟨hu, hv | hv⟩
      · simp [hu, hv, hAAr]
      · simp [hu, hv, hABr]
    · rcases h with ⟨hu, hv | hv | hv⟩
      · simp [hu, hv, hBCr]
      · simp [hu, hv, hABr']
      · simp [hu, hv, hBDr]
    · rcases h with ⟨hu, hv | hv⟩
      · simp [hu, hv, hDDr]
      · simp [hu, hv, hBDr']
    · rcases h with ⟨hu, hv | hv⟩
      · simp [hu, hv, hAAr']
      · simp [hu, hv, hApc_r]
    · rcases h with ⟨hu, hv | hv | hv⟩
      · simp [hu, hv, hBCr']
      · simp [hu, hv, hApc_r']
      · simp [hu, hv, hCD_r]
    · rcases h with ⟨hu, hv | hv⟩
      · simp [hu, hv, hDDr']
      · simp [hu, hv, hCD_r']
  have hdiag : ∀ u : Fin n, pairingCellMultiplicity r u u ≤ 2 := by
    intro u
    have hnot : ¬ directed u u := by
      intro h
      simp only [directed] at h
      rcases h with h | h | h | h | h | h
      · rcases h with ⟨hu, hv | hv⟩
        · exact hAA' (hu.symm.trans hv)
        · exact hAB' (hu.symm.trans hv)
      · rcases h with ⟨hu, hv | hv | hv⟩
        · exact hBC' (hu.symm.trans hv)
        · exact hAB' (hv.symm.trans hu)
        · exact hBD' (hu.symm.trans hv)
      · rcases h with ⟨hu, hv | hv⟩
        · exact hDD' (hu.symm.trans hv)
        · exact hBD' (hv.symm.trans hu)
      · rcases h with ⟨hu, hv | hv⟩
        · exact hAA' (hv.symm.trans hu)
        · exact hA'C (hu.symm.trans hv)
      · rcases h with ⟨hu, hv | hv | hv⟩
        · exact hBC' (hv.symm.trans hu)
        · exact hA'C (hv.symm.trans hu)
        · exact hCD' (hu.symm.trans hv)
      · rcases h with ⟨hu, hv | hv⟩
        · exact hDD' (hv.symm.trans hu)
        · exact hCD' (hv.symm.trans hu)
    rw [hmult_of_not_bad u u hnot]
    exact hq.1 u
  have hdistinct : ∀ u v : Fin n, u < v →
      pairingCellMultiplicity r u v ≤ 3 := by
    intro u v huv
    by_cases hbad : directed u v
    · exact hbad_target_le_three u v hbad
    · rw [hmult_of_not_bad u v hbad]
      exact hq.2 u v huv
  unfold mckayWormaldTruncated
  exact ⟨hdiag, hdistinct⟩

/-- The truncated configuration obtained from `p` by the forward `d`-switching with label `x`. -/
noncomputable def mckayWormaldDSwitchingTargetCarrier
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (hp : mckayWormaldTruncated p)
    (x : mckayWormaldDSwitchingLabel n d)
    (hx : mckayWormaldDSwitchingForwardPredicate p x) :
    mckayWormaldTruncatedCarrier n d := by
  refine ⟨mckayWormaldDSwitching p x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
      hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1, ?_⟩
  rcases hx with ⟨hpoints, h15, h26, h37, h48, hB, hC, hcells,
    hAA, hBC, hDD, hAB, hBD, hApc, hCD⟩
  exact mckayWormaldDSwitching_truncated p hp x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
    hpoints h15 h26 h37 h48 hB hC hcells hAA hBC hDD hAB hBD hApc hCD

/-- If `0 < δ` and `q` lies in the class `mckayWormaldClassIndexDoublePred i`, the reverse
`d`-switching for a valid reverse label at `q` produces a configuration of class `i`. -/
theorem mckayWormaldDSwitching_reverseClassIndex_eq
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (q : FinitePairingOn (Fin n × Fin d))
    (hq : mckayWormaldTruncated q)
    (x : mckayWormaldDSwitchingLabel n d)
    (hx : mckayWormaldDSwitchingReversePredicate q x)
    (hclass :
      mckayWormaldClassIndexOf
          (⟨q, hq⟩ : mckayWormaldTruncatedCarrier n d) =
        mckayWormaldClassIndexDoublePred i) :
    let hrev := mckayWormaldDSwitching_reorderedPointMap_injective hx.1
    let p := mckayWormaldDSwitching q x.p1 x.p5 x.p3 x.p7 x.p2 x.p6 x.p4 x.p8
      hrev hx.2.1 hx.2.2.2.1 hx.2.2.1 hx.2.2.2.2.1
    mckayWormaldClassIndexOf
        (⟨p, mckayWormaldDSwitching_reverseTruncated q hq x hx⟩ :
          mckayWormaldTruncatedCarrier n d) = i := by
  have hforward0 := mckayWormaldDSwitching_reversePredicate_implies_forwardPredicate q x hx
  dsimp
  rcases hx with ⟨hpointsQ, h12, h34, h56, h78, hB, hC, hcellsQ,
    hAAq, hBCq, hDDq, hABq, hBDq, hApcq, hCDq⟩
  let hrev := mckayWormaldDSwitching_reorderedPointMap_injective hpointsQ
  let p := mckayWormaldDSwitching q x.p1 x.p5 x.p3 x.p7 x.p2 x.p6 x.p4 x.p8
    hrev h12 h56 h34 h78
  let hp := mckayWormaldDSwitching_reverseTruncated q
    (by exact hq) x ⟨hpointsQ, h12, h34, h56, h78, hB, hC, hcellsQ,
      hAAq, hBCq, hDDq, hABq, hBDq, hApcq, hCDq⟩
  have hforward : mckayWormaldDSwitchingForwardPredicate p x := by
    simpa [p, hrev] using hforward0
  rcases hforward with ⟨hpoints, hr15, hr26, hr37, hr48, hB, hC, hcells,
    hAAr, hBCr, hDDr, hABr, hBDr, hApc_r, hCD_r⟩
  have hswitch :
      mckayWormaldDSwitching p x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
        hpoints hr15 hr26 hr37 hr48 = q := by
    simpa [p, hrev] using
      (mckayWormaldDSwitching_inverse
        q x.p1 x.p5 x.p3 x.p7 x.p2 x.p6 x.p4 x.p8
        hrev h12 h56 h34 h78 hpoints hr15 hr26 hr37 hr48)
  have hcounts := mckayWormaldDSwitching_linkCounts_eq
    p x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 hpoints hr15 hr26 hr37 hr48 hB hC
      hcells hAAr hBCr hDDr hABr hBDr hApc_r hCD_r
  rw [hswitch] at hcounts
  have hqell : mckayWormaldLoopPairCount q = i.1.1 := by
    have h := congrArg (fun j : mckayWormaldClassIndex n d => (j.1.1 : ℕ)) hclass
    simpa [mckayWormaldClassIndexOf, mckayWormaldClassIndexDoublePred] using h
  have hqdelta : mckayWormaldDoubleLinkCount q = i.2.1.1 - 1 := by
    have h := congrArg (fun j : mckayWormaldClassIndex n d => (j.2.1 : ℕ)) hclass
    simpa [mckayWormaldClassIndexOf, mckayWormaldClassIndexDoublePred] using h
  have hqt : mckayWormaldTripleLinkCount q = i.2.2.1 := by
    have h := congrArg (fun j : mckayWormaldClassIndex n d => (j.2.2 : ℕ)) hclass
    simpa [mckayWormaldClassIndexOf, mckayWormaldClassIndexDoublePred] using h
  have hpell : mckayWormaldLoopPairCount p = i.1.1 := by
    omega
  have hpdelta : mckayWormaldDoubleLinkCount p = i.2.1.1 := by
    omega
  have hpt : mckayWormaldTripleLinkCount p = i.2.2.1 := by
    omega
  apply Prod.ext
  · apply Fin.ext
    simpa [mckayWormaldClassIndexOf, p, hp] using hpell
  · apply Prod.ext
    · apply Fin.ext
      simpa [mckayWormaldClassIndexOf, p, hp] using hpdelta
    · apply Fin.ext
      simpa [mckayWormaldClassIndexOf, p, hp] using hpt

/-- The forward `d`-switchings out of the class `i`: pairs of a configuration in the class and a
valid forward label at it. -/
def mckayWormaldDSwitchingForwardClassFiber
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :=
  {z : mckayWormaldConfigurationClass i × mckayWormaldDSwitchingLabel n d //
    mckayWormaldDSwitchingForwardPredicate z.1.1.1 z.2}

/-- The reverse `d`-switchings out of the class `mckayWormaldClassIndexDoublePred i`: pairs of a
configuration in that class and a valid reverse label at it. -/
def mckayWormaldDSwitchingReverseClassFiber
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :=
  {z :
      mckayWormaldConfigurationClass (mckayWormaldClassIndexDoublePred i) ×
        mckayWormaldDSwitchingLabel n d //
    mckayWormaldDSwitchingReversePredicate z.1.1.1 z.2}

noncomputable instance mckayWormaldDSwitchingForwardClassFiberFintype
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    Fintype (mckayWormaldDSwitchingForwardClassFiber i) := by
  unfold mckayWormaldDSwitchingForwardClassFiber
  infer_instance

noncomputable instance mckayWormaldDSwitchingReverseClassFiberFintype
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    Fintype (mckayWormaldDSwitchingReverseClassFiber i) := by
  unfold mckayWormaldDSwitchingReverseClassFiber
  infer_instance

/-- Apply a forward `d`-switching: send a configuration and its forward label to the switched
configuration with the same label, now a reverse label. -/
noncomputable def mckayWormaldDSwitchingForwardClassFiberMap
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (z : mckayWormaldDSwitchingForwardClassFiber i) :
      mckayWormaldDSwitchingReverseClassFiber i := by
  let p := z.1.1
  let x := z.1.2
  let hx := z.2
  have hpoints := hx.1
  have h15 := hx.2.1
  have h26 := hx.2.2.1
  have h37 := hx.2.2.2.1
  have h48 := hx.2.2.2.2.1
  have hB := hx.2.2.2.2.2.1
  have hC := hx.2.2.2.2.2.2.1
  have hcells := hx.2.2.2.2.2.2.2.1
  have hAA := hx.2.2.2.2.2.2.2.2.1
  have hBC := hx.2.2.2.2.2.2.2.2.2.1
  have hDD := hx.2.2.2.2.2.2.2.2.2.2.1
  have hAB := hx.2.2.2.2.2.2.2.2.2.2.2.1
  have hBD := hx.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hApc := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCD := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let q := mckayWormaldDSwitchingTargetCarrier p.1.1 p.1.2 x hx
  have hindex : mckayWormaldClassIndexOf q =
      mckayWormaldClassIndexDoublePred i := by
    have h := mckayWormaldDSwitching_classIndex_eq_doublePred
      p.1.1 p.1.2 x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
      hpoints h15 h26 h37 h48 hB hC hcells hAA hBC hDD hAB hBD hApc hCD
    have hsource : mckayWormaldClassIndexOf p.1 = i := p.2
    simpa [q, mckayWormaldDSwitchingTargetCarrier] using h.trans
      (congrArg mckayWormaldClassIndexDoublePred hsource)
  have hqeq : q.1 =
      mckayWormaldDSwitching p.1.1 x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
        hpoints h15 h26 h37 h48 := by
    apply Subtype.ext
    rfl
  refine ⟨(⟨q, hindex⟩, x), ?_⟩
  rw [hqeq]
  exact mckayWormaldDSwitching_forwardPredicate_implies_reversePredicate
    p.1.1 x hx

/-- Apply a reverse `d`-switching (for `0 < δ`): send a configuration and its reverse label to the
reverse-switched configuration with the same label, now a forward label. -/
noncomputable def mckayWormaldDSwitchingReverseClassFiberMap
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (hi : 0 < i.2.1.1)
    (z : mckayWormaldDSwitchingReverseClassFiber i) :
      mckayWormaldDSwitchingForwardClassFiber i := by
  let q : FinitePairingOn (Fin n × Fin d) := z.1.1.1.1
  let hq : mckayWormaldTruncated q := z.1.1.1.2
  let x : mckayWormaldDSwitchingLabel n d := z.1.2
  let hx : mckayWormaldDSwitchingReversePredicate q x := z.2
  let hrev := mckayWormaldDSwitching_reorderedPointMap_injective hx.1
  let p : FinitePairingOn (Fin n × Fin d) :=
    mckayWormaldDSwitching q x.p1 x.p5 x.p3 x.p7 x.p2 x.p6 x.p4 x.p8
      hrev hx.2.1 hx.2.2.2.1 hx.2.2.1 hx.2.2.2.2.1
  let hp : mckayWormaldTruncated p :=
    mckayWormaldDSwitching_reverseTruncated q hq x hx
  have hindex :
      mckayWormaldClassIndexOf (⟨p, hp⟩ : mckayWormaldTruncatedCarrier n d) = i := by
    simpa [p, hp, q, hq, x, hx, hrev] using
      (mckayWormaldDSwitching_reverseClassIndex_eq i hi q hq x hx z.1.1.2)
  refine ⟨(⟨⟨p, hp⟩, hindex⟩, x), ?_⟩
  simpa [p, hp, q, hq, x, hx, hrev] using
    (mckayWormaldDSwitching_reversePredicate_implies_forwardPredicate q x hx)

/-- For `0 < δ`, the forward `d`-switchings out of class `i` are in bijection with the reverse
`d`-switchings out of its double-link predecessor class. -/
noncomputable def mckayWormaldDSwitchingClassFiberEquiv
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (hi : 0 < i.2.1.1) :
    mckayWormaldDSwitchingForwardClassFiber i ≃
      mckayWormaldDSwitchingReverseClassFiber i where
  toFun := mckayWormaldDSwitchingForwardClassFiberMap
  invFun := mckayWormaldDSwitchingReverseClassFiberMap hi
  left_inv := by
    rintro ⟨⟨p, x⟩, hx⟩
    have hr := mckayWormaldDSwitching_forwardPredicate_implies_reversePredicate
      p.1.1 x hx
    have h := mckayWormaldDSwitching_inverse
      p.1.1 x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
      hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1
      (mckayWormaldDSwitching_reorderedPointMap_injective hx.1)
      hr.2.1 hr.2.2.2.1 hr.2.2.1 hr.2.2.2.2.1
    have hpair :
        (mckayWormaldDSwitchingReverseClassFiberMap hi
          (mckayWormaldDSwitchingForwardClassFiberMap ⟨⟨p, x⟩, hx⟩)).1.1.1.1 =
          p.1.1 := by
      simpa [mckayWormaldDSwitchingForwardClassFiberMap,
        mckayWormaldDSwitchingReverseClassFiberMap,
        mckayWormaldDSwitchingTargetCarrier] using h
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      exact hpair
    · rfl
  right_inv := by
    rintro ⟨⟨q, x⟩, hx⟩
    have hf := mckayWormaldDSwitching_reversePredicate_implies_forwardPredicate
      q.1.1 x hx
    have h := mckayWormaldDSwitching_inverse
      q.1.1 x.p1 x.p5 x.p3 x.p7 x.p2 x.p6 x.p4 x.p8
      (mckayWormaldDSwitching_reorderedPointMap_injective hx.1)
      hx.2.1 hx.2.2.2.1 hx.2.2.1 hx.2.2.2.2.1
      hx.1
      hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1
    have hpair :
        (mckayWormaldDSwitchingForwardClassFiberMap
          (mckayWormaldDSwitchingReverseClassFiberMap hi ⟨⟨q, x⟩, hx⟩)).1.1.1.1 =
          q.1.1 := by
      simpa [mckayWormaldDSwitchingForwardClassFiberMap,
        mckayWormaldDSwitchingReverseClassFiberMap,
        mckayWormaldDSwitchingTargetCarrier] using h
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      exact hpair
    · rfl

/-- The forward switchings out of class `i`, regrouped by their source configuration. -/
def mckayWormaldDSwitchingForwardClassFiberSigmaEquiv
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    mckayWormaldDSwitchingForwardClassFiber i ≃
      Σ p : mckayWormaldConfigurationClass i,
        {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingForwardPredicate p.1.1 x} := by
  refine
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro z
    rfl
  · intro z
    rfl

/-- The reverse switchings out of the predecessor class, regrouped by their source configuration. -/
def mckayWormaldDSwitchingReverseClassFiberSigmaEquiv
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    mckayWormaldDSwitchingReverseClassFiber i ≃
      Σ q : mckayWormaldConfigurationClass (mckayWormaldClassIndexDoublePred i),
        {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q.1.1 x} := by
  refine
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro z
    rfl
  · intro z
    rfl

/-- Double counting of `d`-switchings for `0 < δ`: the number of valid forward labels summed over
class `i` equals the number of valid reverse labels summed over its double-link predecessor
class. -/
theorem mckayWormaldDSwitching_classFiber_card_eq_sum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (hi : 0 < i.2.1.1) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingForwardPredicate p.1.1 x}) =
      ∑ q : mckayWormaldConfigurationClass (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {x : mckayWormaldDSwitchingLabel n d //
            mckayWormaldDSwitchingReversePredicate q.1.1 x} := by
  have hcard := Fintype.card_congr
    (mckayWormaldDSwitchingClassFiberEquiv i hi)
  rw [Fintype.card_congr (mckayWormaldDSwitchingForwardClassFiberSigmaEquiv i),
    Fintype.card_congr (mckayWormaldDSwitchingReverseClassFiberSigmaEquiv i)] at hcard
  simpa only [Fintype.card_sigma] using hcard

lemma mckayWormaldDSwitching_card_two_eq_of_ne {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 2) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) : b = c := by
  by_contra hbc
  let f : Fin 3 → α := ![a, b, c]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hcard' : Fintype.card (Fin 3) ≤ Fintype.card α :=
    Fintype.card_le_of_injective f hinj
  simp [hcard] at hcard'

lemma mckayWormaldDSwitching_point_eq_of_cell_and_mateCell_of_card_two
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    {a b c : Fin n × Fin d}
    (habcell : a.1 = b.1) (hacell : a.1 = c.1)
    (habmate : (p.1 a).1 = (p.1 b).1)
    (hacmate : (p.1 a).1 = (p.1 c).1)
    (hcard : pairingCellMultiplicity p a.1 (p.1 a).1 = 2)
    (hab : a ≠ b) (hac : a ≠ c) : b = c := by
  let A : pairingCellFiber p a.1 (p.1 a).1 := ⟨a.2, rfl⟩
  have hbpair : b = (a.1, b.2) := by
    apply Prod.ext
    · exact habcell.symm
    · rfl
  have hcPair : c = (a.1, c.2) := by
    apply Prod.ext
    · exact hacell.symm
    · rfl
  let B : pairingCellFiber p a.1 (p.1 a).1 := ⟨b.2, by
    rw [← hbpair]
    exact habmate.symm⟩
  let C : pairingCellFiber p a.1 (p.1 a).1 := ⟨c.2, by
    rw [← hcPair]
    exact hacmate.symm⟩
  have hAB : A ≠ B := by
    intro h
    apply hab
    apply Prod.ext habcell
    simpa [A, B] using congrArg Subtype.val h
  have hAC : A ≠ C := by
    intro h
    apply hac
    apply Prod.ext hacell
    simpa [A, C] using congrArg Subtype.val h
  have hBC : B = C := mckayWormaldDSwitching_card_two_eq_of_ne hcard A B C hAB hAC
  apply Prod.ext
  · exact habcell.symm.trans hacell
  · simpa [B, C] using congrArg Subtype.val hBC

/-- The initial choices of a forward `d`-switching at `p`: a double-link endpoint (`p2`) and two
single-link endpoints (`p1` and `p4`). The remaining five points are determined by these. -/
def mckayWormaldDSwitchingForwardInitialChoice {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :=
  mckayWormaldDoubleLinkEndpoint p ×
    (mckayWormaldSingleLinkEndpoint p × mckayWormaldSingleLinkEndpoint p)

noncomputable instance mckayWormaldDSwitchingForwardInitialChoiceFintype
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldDSwitchingForwardInitialChoice p) := by
  unfold mckayWormaldDSwitchingForwardInitialChoice
  infer_instance

/-- The initial choice `(p2, p1, p4)` of a valid forward label. -/
noncomputable def mckayWormaldDSwitchingForwardInitialChoiceMap {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : {x : mckayWormaldDSwitchingLabel n d //
      mckayWormaldDSwitchingForwardPredicate p x}) :
    mckayWormaldDSwitchingForwardInitialChoice p := by
  refine ⟨⟨z.1.p2, ?_⟩, ⟨⟨z.1.p1, ?_⟩, ⟨z.1.p4, ?_⟩⟩⟩
  · rcases z.2 with ⟨hpoints, h15, h26, h37, h48, hB, hC, hcells,
      hAA, hBC, hDD, hAB, hBD, hApc, hCD⟩
    have hne := mckayWormaldDSwitchingSixCellsDistinct_ne hcells
      (i := (1 : Fin 6)) (j := (4 : Fin 6)) (by decide)
    constructor
    · simpa [mckayWormaldDSwitchingCellMap, h26] using hne
    · rw [h26]
      exact hBC
  · rcases z.2 with ⟨hpoints, h15, h26, h37, h48, hB, hC, hcells,
      hAA, hBC, hDD, hAB, hBD, hApc, hCD⟩
    have hne := mckayWormaldDSwitchingSixCellsDistinct_ne hcells
      (i := (0 : Fin 6)) (j := (3 : Fin 6)) (by decide)
    constructor
    · simpa [mckayWormaldDSwitchingCellMap, h15] using hne
    · rw [h15]
      exact hAA
  · rcases z.2 with ⟨hpoints, h15, h26, h37, h48, hB, hC, hcells,
      hAA, hBC, hDD, hAB, hBD, hApc, hCD⟩
    have hne := mckayWormaldDSwitchingSixCellsDistinct_ne hcells
      (i := (2 : Fin 6)) (j := (5 : Fin 6)) (by decide)
    constructor
    · simpa [mckayWormaldDSwitchingCellMap, h48] using hne
    · rw [h48]
      exact hDD

lemma mckayWormaldDSwitching_forwardLabel_eq_of_initialChoices
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    {x y : mckayWormaldDSwitchingLabel n d}
    (hx : mckayWormaldDSwitchingForwardPredicate p x)
    (hy : mckayWormaldDSwitchingForwardPredicate p y)
    (hp2 : x.p2 = y.p2) (hp1 : x.p1 = y.p1) (hp4 : x.p4 = y.p4) : x = y := by
  rcases hx with ⟨hpointsX, h15X, h26X, h37X, h48X, hBX, hCX, hcellsX,
      hAAX, hBCX, hDDX, hABX, hBDX, hApcX, hCDX⟩
  rcases hy with ⟨hpointsY, h15Y, h26Y, h37Y, h48Y, hBY, hCY, hcellsY,
      hAAY, hBCY, hDDY, hABY, hBDY, hApcY, hCDY⟩
  have hp3 : x.p3 = y.p3 := by
    apply mckayWormaldDSwitching_point_eq_of_cell_and_mateCell_of_card_two (p := p)
    · exact hBX
    · calc
        x.p2.1 = y.p2.1 := congrArg Prod.fst hp2
        _ = y.p3.1 := hBY
    · calc
        (p.1 x.p2).1 = x.p6.1 := congrArg Prod.fst h26X
        _ = x.p7.1 := hCX
        _ = (p.1 x.p3).1 := (congrArg Prod.fst h37X).symm
    · calc
        (p.1 x.p2).1 = (p.1 y.p2).1 := by rw [hp2]
        _ = y.p6.1 := congrArg Prod.fst h26Y
        _ = y.p7.1 := hCY
        _ = (p.1 y.p3).1 := (congrArg Prod.fst h37Y).symm
    · rw [h26X]
      exact hBCX
    · intro h
      exact (mckayWormaldDSwitchingPointMap_ne hpointsX
        (i := (1 : Fin 8)) (j := (2 : Fin 8)) (by decide))
        (by simpa [mckayWormaldDSwitchingPointMap] using h)
    · intro h
      exact (mckayWormaldDSwitchingPointMap_ne hpointsY
        (i := (1 : Fin 8)) (j := (2 : Fin 8)) (by decide))
        (by
          have h' : y.p2 = y.p3 := hp2.symm.trans h
          simpa [mckayWormaldDSwitchingPointMap] using h')
  have hp5 : x.p5 = y.p5 := by
    calc
      x.p5 = p.1 x.p1 := h15X.symm
      _ = p.1 y.p1 := by rw [hp1]
      _ = y.p5 := h15Y
  have hp6 : x.p6 = y.p6 := by
    calc
      x.p6 = p.1 x.p2 := h26X.symm
      _ = p.1 y.p2 := by rw [hp2]
      _ = y.p6 := h26Y
  have hp7 : x.p7 = y.p7 := by
    calc
      x.p7 = p.1 x.p3 := h37X.symm
      _ = p.1 y.p3 := by rw [hp3]
      _ = y.p7 := h37Y
  have hp8 : x.p8 = y.p8 := by
    calc
      x.p8 = p.1 x.p4 := h48X.symm
      _ = p.1 y.p4 := by rw [hp4]
      _ = y.p8 := h48Y
  cases x
  cases y
  simp_all

lemma mckayWormaldDSwitchingForwardInitialChoiceMap_injective {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)} :
    Function.Injective
      (mckayWormaldDSwitchingForwardInitialChoiceMap (p := p)) := by
  intro x y h
  have hp2 : x.1.p2 = y.1.p2 := by
    simpa [mckayWormaldDSwitchingForwardInitialChoiceMap] using
      congrArg (fun z => z.1.1) h
  have hp1 : x.1.p1 = y.1.p1 := by
    simpa [mckayWormaldDSwitchingForwardInitialChoiceMap] using
      congrArg (fun z => z.2.1.1) h
  have hp4 : x.1.p4 = y.1.p4 := by
    simpa [mckayWormaldDSwitchingForwardInitialChoiceMap] using
      congrArg (fun z => z.2.2.1) h
  apply Subtype.ext
  exact mckayWormaldDSwitching_forwardLabel_eq_of_initialChoices x.2 y.2 hp2 hp1 hp4

/-- For a truncated configuration without triple links, there are `4 δ (n d - 2 ℓ - 4 δ)²` forward
initial choices, where `ℓ` is the number of loops and `δ` the number of double links. -/
theorem mckayWormaldDSwitchingForwardInitialChoice_card_of_tripleLinkCount_eq_zero
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (htr : mckayWormaldTripleLinkCount p = 0) :
    Fintype.card (mckayWormaldDSwitchingForwardInitialChoice p) =
      4 * mckayWormaldDoubleLinkCount p *
        (Fintype.card (Fin n × Fin d) -
          2 * mckayWormaldLoopPairCount p -
          4 * mckayWormaldDoubleLinkCount p)^2 := by
  simp only [mckayWormaldDSwitchingForwardInitialChoice, Fintype.card_prod]
  rw [mckayWormaldDoubleLinkEndpoint_card,
    mckayWormaldSingleLinkEndpoint_card_of_tripleLinkCount_eq_zero ht htr]
  simp [pow_two]

/-- For a truncated configuration without triple links, the number of valid forward `d`-switchings
is at most `4 δ (n d - 2 ℓ - 4 δ)²`. -/
theorem mckayWormaldDSwitching_forwardLabelFiber_card_le_initialChoices
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (htr : mckayWormaldTripleLinkCount p = 0) :
    Fintype.card {x : mckayWormaldDSwitchingLabel n d //
      mckayWormaldDSwitchingForwardPredicate p x} ≤
      4 * mckayWormaldDoubleLinkCount p *
        (Fintype.card (Fin n × Fin d) -
          2 * mckayWormaldLoopPairCount p -
          4 * mckayWormaldDoubleLinkCount p)^2 := by
  calc
    _ ≤ Fintype.card (mckayWormaldDSwitchingForwardInitialChoice p) :=
      Fintype.card_le_of_injective
        (mckayWormaldDSwitchingForwardInitialChoiceMap (p := p))
        (mckayWormaldDSwitchingForwardInitialChoiceMap_injective (p := p))
    _ = _ := mckayWormaldDSwitchingForwardInitialChoice_card_of_tripleLinkCount_eq_zero
      ht htr

/-- Summed over a class `i` with no triple links, the number of valid forward `d`-switchings is at
most `|C_i| · 4 δ (n d - 2 ℓ - 4 δ)²`. -/
theorem mckayWormaldDSwitching_forwardClassFiber_card_le_initialChoices
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card {x : mckayWormaldDSwitchingLabel n d //
        mckayWormaldDSwitchingForwardPredicate p.1.1 x}) ≤
      Fintype.card (mckayWormaldConfigurationClass i) *
        (4 * i.2.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1)^2) := by
  have hterm : ∀ p : mckayWormaldConfigurationClass i,
      Fintype.card {x : mckayWormaldDSwitchingLabel n d //
        mckayWormaldDSwitchingForwardPredicate p.1.1 x} ≤
        4 * i.2.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1)^2 := by
    intro p
    have htr : mckayWormaldTripleLinkCount p.1.1 = 0 := by
      rw [mckayWormaldConfigurationClass_tripleLinkCount_eq i p, hzero]
    have hbound := mckayWormaldDSwitching_forwardLabelFiber_card_le_initialChoices
      p.1.2 htr
    have hloop := mckayWormaldConfigurationClass_loopCount_eq i p
    have hdouble := mckayWormaldConfigurationClass_doubleLinkCount_eq i p
    simpa [hloop, hdouble, Fintype.card_prod] using hbound
  calc
    _ ≤ ∑ _p : mckayWormaldConfigurationClass i,
        4 * i.2.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1)^2 := by
      apply Finset.sum_le_sum
      intro p hp
      exact hterm p
    _ = _ := by
      simp

theorem mckayWormaldDSwitching_forwardBadChoice_card_p1Cell_eq_p2Cell_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        z.2.1.1.1 = z.1.1.1} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  let f :
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        z.2.1.1.1 = z.1.1.1} →
        mckayWormaldDoubleLinkEndpoint p ×
          (Fin d × mckayWormaldSingleLinkEndpoint p) :=
    fun z => (z.1.1, (z.1.2.1.1.2, z.1.2.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg
        (fun q : mckayWormaldDoubleLinkEndpoint p ×
          (Fin d × mckayWormaldSingleLinkEndpoint p) => q.1) h
    · have hxy : x.1.1 = y.1.1 :=
        congrArg
          (fun q : mckayWormaldDoubleLinkEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p) => q.1) h
      have hport : x.1.2.1.1.2 = y.1.2.1.1.2 :=
        congrArg
          (fun q : mckayWormaldDoubleLinkEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p) => q.2.1) h
      apply Prod.ext
      · apply Subtype.ext
        apply Prod.ext
        · calc
            x.1.2.1.1.1 = x.1.1.1.1 := x.2
            _ = y.1.1.1.1 :=
              congrArg (fun q : mckayWormaldDoubleLinkEndpoint p => q.1.1) hxy
            _ = y.1.2.1.1.1 := y.2.symm
        · exact hport
      · exact congrArg
          (fun q : mckayWormaldDoubleLinkEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p) => q.2.2) h
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          z.2.1.1.1 = z.1.1.1} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_forwardBadChoice_card_p1Cell_eq_p6Cell_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        z.2.1.1.1 = (p.1 z.1.1).1} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  let f :
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        z.2.1.1.1 = (p.1 z.1.1).1} →
        mckayWormaldDoubleLinkEndpoint p ×
          (Fin d × mckayWormaldSingleLinkEndpoint p) :=
    fun z => (z.1.1, (z.1.2.1.1.2, z.1.2.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg
        (fun q : mckayWormaldDoubleLinkEndpoint p ×
          (Fin d × mckayWormaldSingleLinkEndpoint p) => q.1) h
    · have hxy : x.1.1 = y.1.1 :=
        congrArg
          (fun q : mckayWormaldDoubleLinkEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p) => q.1) h
      have hport : x.1.2.1.1.2 = y.1.2.1.1.2 :=
        congrArg
          (fun q : mckayWormaldDoubleLinkEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p) => q.2.1) h
      have hcell : (p.1 x.1.1.1).1 = (p.1 y.1.1.1).1 :=
        congrArg (fun q : mckayWormaldDoubleLinkEndpoint p => (p.1 q.1).1) hxy
      apply Prod.ext
      · apply Subtype.ext
        apply Prod.ext
        · calc
            x.1.2.1.1.1 = (p.1 x.1.1.1).1 := x.2
            _ = (p.1 y.1.1.1).1 := hcell
            _ = y.1.2.1.1.1 := y.2.symm
        · exact hport
      · exact congrArg
          (fun q : mckayWormaldDoubleLinkEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p) => q.2.2) h
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          z.2.1.1.1 = (p.1 z.1.1).1} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_forwardBadChoice_card_p1Cell_eq_p4Cell_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        z.2.1.1.1 = z.2.2.1.1} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  let f :
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        z.2.1.1.1 = z.2.2.1.1} →
        mckayWormaldDoubleLinkEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × Fin d) :=
    fun z => (z.1.1, (z.1.2.1, z.1.2.2.1.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg
        (fun q : mckayWormaldDoubleLinkEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × Fin d) => q.1) h
    · have hxy : x.1.1 = y.1.1 :=
        congrArg
          (fun q : mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.1) h
      have hp1 : x.1.2.1 = y.1.2.1 :=
        congrArg
          (fun q : mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.2.1) h
      have hport : x.1.2.2.1.2 = y.1.2.2.1.2 :=
        congrArg
          (fun q : mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.2.2) h
      apply Prod.ext
      · exact hp1
      · apply Subtype.ext
        apply Prod.ext
        · calc
            x.1.2.2.1.1 = x.1.2.1.1.1 := x.2.symm
            _ = y.1.2.1.1.1 :=
              congrArg (fun q : mckayWormaldSingleLinkEndpoint p => q.1.1) hp1
            _ = y.1.2.2.1.1 := y.2
        · exact hport
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          z.2.1.1.1 = z.2.2.1.1} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_forwardBadChoice_card_p1Cell_eq_p8Cell_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        z.2.1.1.1 = (p.1 z.2.2.1).1} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  let f :
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        z.2.1.1.1 = (p.1 z.2.2.1).1} →
        mckayWormaldDoubleLinkEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × Fin d) :=
    fun z => (z.1.1, (z.1.2.1, (p.1 z.1.2.2.1).2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg
        (fun q : mckayWormaldDoubleLinkEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × Fin d) => q.1) h
    · have hxy : x.1.1 = y.1.1 :=
        congrArg
          (fun q : mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.1) h
      have hp1 : x.1.2.1 = y.1.2.1 :=
        congrArg
          (fun q : mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.2.1) h
      have hport : (p.1 x.1.2.2.1).2 = (p.1 y.1.2.2.1).2 :=
        congrArg
          (fun q : mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.2.2) h
      apply Prod.ext
      · exact hp1
      · apply Subtype.ext
        apply (mckayWormaldPairing_injective p)
        apply Prod.ext
        · calc
            (p.1 x.1.2.2.1).1 = x.1.2.1.1.1 := x.2.symm
            _ = y.1.2.1.1.1 :=
              congrArg (fun q : mckayWormaldSingleLinkEndpoint p => q.1.1) hp1
            _ = (p.1 y.1.2.2.1).1 := y.2
        · exact hport
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          z.2.1.1.1 = (p.1 z.2.2.1).1} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_forwardBadChoice_card_p2Cell_eq_p4Cell_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        z.1.1.1 = z.2.2.1.1} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  let f :
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        z.1.1.1 = z.2.2.1.1} →
        mckayWormaldDoubleLinkEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × Fin d) :=
    fun z => (z.1.1, (z.1.2.1, z.1.2.2.1.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg
        (fun q : mckayWormaldDoubleLinkEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × Fin d) => q.1) h
    · have hxy : x.1.1 = y.1.1 :=
        congrArg
          (fun q : mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.1) h
      have hp1 : x.1.2.1 = y.1.2.1 :=
        congrArg
          (fun q : mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.2.1) h
      have hport : x.1.2.2.1.2 = y.1.2.2.1.2 :=
        congrArg
          (fun q : mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.2.2) h
      apply Prod.ext
      · exact hp1
      · apply Subtype.ext
        apply Prod.ext
        · calc
            x.1.2.2.1.1 = x.1.1.1.1 := x.2.symm
            _ = y.1.1.1.1 :=
              congrArg (fun q : mckayWormaldDoubleLinkEndpoint p => q.1.1) hxy
            _ = y.1.2.2.1.1 := y.2
        · exact hport
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          z.1.1.1 = z.2.2.1.1} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_forwardBadChoice_card_p2Cell_eq_p8Cell_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        z.1.1.1 = (p.1 z.2.2.1).1} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  let f :
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        z.1.1.1 = (p.1 z.2.2.1).1} →
        mckayWormaldDoubleLinkEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × Fin d) :=
    fun z => (z.1.1, (z.1.2.1, (p.1 z.1.2.2.1).2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg
        (fun q : mckayWormaldDoubleLinkEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × Fin d) => q.1) h
    · have hxy : x.1.1 = y.1.1 :=
        congrArg
          (fun q : mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.1) h
      have hp1 : x.1.2.1 = y.1.2.1 :=
        congrArg
          (fun q : mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.2.1) h
      have hport : (p.1 x.1.2.2.1).2 = (p.1 y.1.2.2.1).2 :=
        congrArg
          (fun q : mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.2.2) h
      apply Prod.ext
      · exact hp1
      · apply Subtype.ext
        apply (mckayWormaldPairing_injective p)
        apply Prod.ext
        · calc
            (p.1 x.1.2.2.1).1 = x.1.1.1.1 := x.2.symm
            _ = y.1.1.1.1 :=
              congrArg (fun q : mckayWormaldDoubleLinkEndpoint p => q.1.1) hxy
            _ = (p.1 y.1.2.2.1).1 := y.2
        · exact hport
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          z.1.1.1 = (p.1 z.2.2.1).1} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_forwardBadChoice_card_p6Cell_eq_p4Cell_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        (p.1 z.1.1).1 = z.2.2.1.1} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  let f :
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        (p.1 z.1.1).1 = z.2.2.1.1} →
        mckayWormaldDoubleLinkEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × Fin d) :=
    fun z => (z.1.1, (z.1.2.1, z.1.2.2.1.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg
        (fun q : mckayWormaldDoubleLinkEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × Fin d) => q.1) h
    · have hxy : x.1.1 = y.1.1 :=
        congrArg
          (fun q : mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.1) h
      have hp1 : x.1.2.1 = y.1.2.1 :=
        congrArg
          (fun q : mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.2.1) h
      have hport : x.1.2.2.1.2 = y.1.2.2.1.2 :=
        congrArg
          (fun q : mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.2.2) h
      apply Prod.ext
      · exact hp1
      · apply Subtype.ext
        apply Prod.ext
        · calc
            x.1.2.2.1.1 = (p.1 x.1.1.1).1 := x.2.symm
            _ = (p.1 y.1.1.1).1 :=
              congrArg (fun q : mckayWormaldDoubleLinkEndpoint p =>
                (p.1 q.1).1) hxy
            _ = y.1.2.2.1.1 := y.2
        · exact hport
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          (p.1 z.1.1).1 = z.2.2.1.1} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_forwardBadChoice_card_p6Cell_eq_p8Cell_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        (p.1 z.1.1).1 = (p.1 z.2.2.1).1} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  let f :
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        (p.1 z.1.1).1 = (p.1 z.2.2.1).1} →
        mckayWormaldDoubleLinkEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × Fin d) :=
    fun z => (z.1.1, (z.1.2.1, (p.1 z.1.2.2.1).2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg
        (fun q : mckayWormaldDoubleLinkEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × Fin d) => q.1) h
    · have hxy : x.1.1 = y.1.1 :=
        congrArg
          (fun q : mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.1) h
      have hp1 : x.1.2.1 = y.1.2.1 :=
        congrArg
          (fun q : mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.2.1) h
      have hport : (p.1 x.1.2.2.1).2 = (p.1 y.1.2.2.1).2 :=
        congrArg
          (fun q : mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.2.2) h
      apply Prod.ext
      · exact hp1
      · apply Subtype.ext
        apply (mckayWormaldPairing_injective p)
        apply Prod.ext
        · calc
            (p.1 x.1.2.2.1).1 = (p.1 x.1.1.1).1 := x.2.symm
            _ = (p.1 y.1.1.1).1 :=
              congrArg (fun q : mckayWormaldDoubleLinkEndpoint p =>
                (p.1 q.1).1) hxy
            _ = (p.1 y.1.2.2.1).1 := y.2
        · exact hport
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          (p.1 z.1.1).1 = (p.1 z.2.2.1).1} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_forwardBadChoice_card_newAB_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          pairingCellMultiplicity p z.2.1.1.1 z.1.1.1 ≠ 0} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d ^ 2 *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  have hfiber :
      ∀ z :
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            pairingCellMultiplicity p z.2.1.1.1 z.1.1.1 ≠ 0},
        Nonempty
          (pairingCellFiber p z.1.1.1.1 z.1.2.1.1.1) := by
    intro z
    rw [← Fintype.card_pos_iff]
    have hmult :
        pairingCellMultiplicity p z.1.1.1.1 z.1.2.1.1.1 ≠ 0 := by
      rw [mckayWormald_pairingCellMultiplicity_comm p]
      exact z.2
    exact Nat.pos_of_ne_zero (by
      simpa [pairingCellMultiplicity] using hmult)
  let choose :
      ∀ z :
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            pairingCellMultiplicity p z.2.1.1.1 z.1.1.1 ≠ 0},
        pairingCellFiber p z.1.1.1.1 z.1.2.1.1.1 :=
    fun z => Classical.choice (hfiber z)
  let f :
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        pairingCellMultiplicity p z.2.1.1.1 z.1.1.1 ≠ 0} →
        mckayWormaldDoubleLinkEndpoint p ×
          (Fin d × (Fin d × mckayWormaldSingleLinkEndpoint p)) :=
    fun z =>
      (z.1.1, ((choose z).1, (z.1.2.1.1.2, z.1.2.2)))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hfirst : x.1.1 = y.1.1 :=
      congrArg
        (fun r :
          mckayWormaldDoubleLinkEndpoint p ×
            (Fin d × (Fin d × mckayWormaldSingleLinkEndpoint p)) => r.1) h
    have hchoose : (choose x).1 = (choose y).1 :=
      congrArg
        (fun r :
          mckayWormaldDoubleLinkEndpoint p ×
            (Fin d × (Fin d × mckayWormaldSingleLinkEndpoint p)) => r.2.1) h
    have hp1port : x.1.2.1.1.2 = y.1.2.1.1.2 :=
      congrArg
        (fun r :
          mckayWormaldDoubleLinkEndpoint p ×
            (Fin d × (Fin d × mckayWormaldSingleLinkEndpoint p)) => r.2.2.1) h
    have hp4 : x.1.2.2 = y.1.2.2 :=
      congrArg
        (fun r :
          mckayWormaldDoubleLinkEndpoint p ×
            (Fin d × (Fin d × mckayWormaldSingleLinkEndpoint p)) => r.2.2.2) h
    have hBcell : x.1.1.1.1 = y.1.1.1.1 :=
      congrArg (fun r : mckayWormaldDoubleLinkEndpoint p => r.1.1) hfirst
    have hchosenPoint :
        (x.1.1.1.1, (choose x).1) =
          (y.1.1.1.1, (choose y).1) :=
      Prod.ext hBcell hchoose
    have hAcell :
        x.1.2.1.1.1 = y.1.2.1.1.1 := by
      calc
        x.1.2.1.1.1 =
            (p.1 (x.1.1.1.1, (choose x).1)).1 :=
          (choose x).2.symm
        _ =
            (p.1 (y.1.1.1.1, (choose y).1)).1 :=
          congrArg (fun r : Fin n × Fin d => (p.1 r).1) hchosenPoint
        _ = y.1.2.1.1.1 :=
          (choose y).2
    have hp1point :
        x.1.2.1.1 = y.1.2.1.1 :=
      Prod.ext hAcell hp1port
    have hp1 : x.1.2.1 = y.1.2.1 := by
      apply Subtype.ext
      exact hp1point
    have hsecond : x.1.2 = y.1.2 :=
      Prod.ext hp1 hp4
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          pairingCellMultiplicity p z.2.1.1.1 z.1.1.1 ≠ 0} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            (Fin d × (Fin d × mckayWormaldSingleLinkEndpoint p))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d ^ 2 *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_forwardBadChoice_card_newBD_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          pairingCellMultiplicity p z.1.1.1 z.2.2.1.1 ≠ 0} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d ^ 2 *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  have hfiber :
      ∀ z :
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            pairingCellMultiplicity p z.1.1.1 z.2.2.1.1 ≠ 0},
        Nonempty
          (pairingCellFiber p z.1.1.1.1 z.1.2.2.1.1) := by
    intro z
    rw [← Fintype.card_pos_iff]
    exact Nat.pos_of_ne_zero (by
      simpa [pairingCellMultiplicity] using z.2)
  let choose :
      ∀ z :
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            pairingCellMultiplicity p z.1.1.1 z.2.2.1.1 ≠ 0},
        pairingCellFiber p z.1.1.1.1 z.1.2.2.1.1 :=
    fun z => Classical.choice (hfiber z)
  let f :
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        pairingCellMultiplicity p z.1.1.1 z.2.2.1.1 ≠ 0} →
        mckayWormaldDoubleLinkEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) :=
    fun z =>
      (z.1.1, (z.1.2.1, ((choose z).1, z.1.2.2.1.2)))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hfirst : x.1.1 = y.1.1 :=
      congrArg
        (fun r :
          mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => r.1) h
    have hp1 : x.1.2.1 = y.1.2.1 :=
      congrArg
        (fun r :
          mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => r.2.1) h
    have hchoose : (choose x).1 = (choose y).1 :=
      congrArg
        (fun r :
          mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => r.2.2.1) h
    have hp4port : x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg
        (fun r :
          mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => r.2.2.2) h
    have hBcell : x.1.1.1.1 = y.1.1.1.1 :=
      congrArg (fun r : mckayWormaldDoubleLinkEndpoint p => r.1.1) hfirst
    have hchosenPoint :
        (x.1.1.1.1, (choose x).1) =
          (y.1.1.1.1, (choose y).1) :=
      Prod.ext hBcell hchoose
    have hDcell :
        x.1.2.2.1.1 = y.1.2.2.1.1 := by
      calc
        x.1.2.2.1.1 =
            (p.1 (x.1.1.1.1, (choose x).1)).1 :=
          (choose x).2.symm
        _ =
            (p.1 (y.1.1.1.1, (choose y).1)).1 :=
          congrArg (fun r : Fin n × Fin d => (p.1 r).1) hchosenPoint
        _ = y.1.2.2.1.1 :=
          (choose y).2
    have hp4point :
        x.1.2.2.1 = y.1.2.2.1 :=
      Prod.ext hDcell hp4port
    have hp4 : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact hp4point
    have hsecond : x.1.2 = y.1.2 :=
      Prod.ext hp1 hp4
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          pairingCellMultiplicity p z.1.1.1 z.2.2.1.1 ≠ 0} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d ^ 2 *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_forwardBadChoice_card_newApc_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.1.1).1 ≠ 0} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d ^ 2 *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  have hfiber :
      ∀ z :
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.1.1).1 ≠ 0},
        Nonempty
          (pairingCellFiber p (p.1 z.1.1.1).1 (p.1 z.1.2.1.1).1) := by
    intro z
    rw [← Fintype.card_pos_iff]
    have hmult :
        pairingCellMultiplicity p (p.1 z.1.1.1).1
            (p.1 z.1.2.1.1).1 ≠ 0 := by
      rw [mckayWormald_pairingCellMultiplicity_comm p]
      exact z.2
    exact Nat.pos_of_ne_zero (by
      simpa [pairingCellMultiplicity] using hmult)
  let choose :
      ∀ z :
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.1.1).1 ≠ 0},
        pairingCellFiber p (p.1 z.1.1.1).1 (p.1 z.1.2.1.1).1 :=
    fun z => Classical.choice (hfiber z)
  let f :
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.1.1).1 ≠ 0} →
        mckayWormaldDoubleLinkEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) :=
    fun z =>
      (z.1.1, (z.1.2.2, ((choose z).1, (p.1 z.1.2.1.1).2)))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hfirst : x.1.1 = y.1.1 :=
      congrArg
        (fun r :
          mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => r.1) h
    have hp4 : x.1.2.2 = y.1.2.2 :=
      congrArg
        (fun r :
          mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => r.2.1) h
    have hchoose : (choose x).1 = (choose y).1 :=
      congrArg
        (fun r :
          mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => r.2.2.1) h
    have hp5port :
        (p.1 x.1.2.1.1).2 = (p.1 y.1.2.1.1).2 :=
      congrArg
        (fun r :
          mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => r.2.2.2) h
    have hCcell :
        (p.1 x.1.1.1).1 = (p.1 y.1.1.1).1 :=
      congrArg (fun r : mckayWormaldDoubleLinkEndpoint p => (p.1 r.1).1) hfirst
    have hchosenPoint :
        ((p.1 x.1.1.1).1, (choose x).1) =
          ((p.1 y.1.1.1).1, (choose y).1) :=
      Prod.ext hCcell hchoose
    have hp5cell :
        (p.1 x.1.2.1.1).1 = (p.1 y.1.2.1.1).1 := by
      calc
        (p.1 x.1.2.1.1).1 =
            (p.1 ((p.1 x.1.1.1).1, (choose x).1)).1 :=
          (choose x).2.symm
        _ =
            (p.1 ((p.1 y.1.1.1).1, (choose y).1)).1 :=
          congrArg (fun r : Fin n × Fin d => (p.1 r).1) hchosenPoint
        _ = (p.1 y.1.2.1.1).1 :=
          (choose y).2
    have hp5point :
        p.1 x.1.2.1.1 = p.1 y.1.2.1.1 :=
      Prod.ext hp5cell hp5port
    have hp1point :
        x.1.2.1.1 = y.1.2.1.1 :=
      mckayWormaldPairing_injective p hp5point
    have hp1 : x.1.2.1 = y.1.2.1 := by
      apply Subtype.ext
      exact hp1point
    have hsecond : x.1.2 = y.1.2 :=
      Prod.ext hp1 hp4
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.1.1).1 ≠ 0} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d ^ 2 *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_forwardBadChoice_card_newCD_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          pairingCellMultiplicity p (p.1 z.1.1).1 (p.1 z.2.2.1).1 ≠ 0} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d ^ 2 *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  have hfiber :
      ∀ z :
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            pairingCellMultiplicity p (p.1 z.1.1).1 (p.1 z.2.2.1).1 ≠ 0},
        Nonempty
          (pairingCellFiber p (p.1 z.1.1.1).1 (p.1 z.1.2.2.1).1) := by
    intro z
    rw [← Fintype.card_pos_iff]
    exact Nat.pos_of_ne_zero (by
      simpa [pairingCellMultiplicity] using z.2)
  let choose :
      ∀ z :
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            pairingCellMultiplicity p (p.1 z.1.1).1 (p.1 z.2.2.1).1 ≠ 0},
        pairingCellFiber p (p.1 z.1.1.1).1 (p.1 z.1.2.2.1).1 :=
    fun z => Classical.choice (hfiber z)
  let f :
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        pairingCellMultiplicity p (p.1 z.1.1).1 (p.1 z.2.2.1).1 ≠ 0} →
        mckayWormaldDoubleLinkEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) :=
    fun z =>
      (z.1.1, (z.1.2.1, ((choose z).1, (p.1 z.1.2.2.1).2)))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hfirst : x.1.1 = y.1.1 :=
      congrArg
        (fun r :
          mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => r.1) h
    have hp1 : x.1.2.1 = y.1.2.1 :=
      congrArg
        (fun r :
          mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => r.2.1) h
    have hchoose : (choose x).1 = (choose y).1 :=
      congrArg
        (fun r :
          mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => r.2.2.1) h
    have hp8port :
        (p.1 x.1.2.2.1).2 = (p.1 y.1.2.2.1).2 :=
      congrArg
        (fun r :
          mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => r.2.2.2) h
    have hCcell :
        (p.1 x.1.1.1).1 = (p.1 y.1.1.1).1 :=
      congrArg (fun r : mckayWormaldDoubleLinkEndpoint p => (p.1 r.1).1) hfirst
    have hchosenPoint :
        ((p.1 x.1.1.1).1, (choose x).1) =
          ((p.1 y.1.1.1).1, (choose y).1) :=
      Prod.ext hCcell hchoose
    have hp8cell :
        (p.1 x.1.2.2.1).1 = (p.1 y.1.2.2.1).1 := by
      calc
        (p.1 x.1.2.2.1).1 =
            (p.1 ((p.1 x.1.1.1).1, (choose x).1)).1 :=
          (choose x).2.symm
        _ =
            (p.1 ((p.1 y.1.1.1).1, (choose y).1)).1 :=
          congrArg (fun r : Fin n × Fin d => (p.1 r).1) hchosenPoint
        _ = (p.1 y.1.2.2.1).1 :=
          (choose y).2
    have hp8point :
        p.1 x.1.2.2.1 = p.1 y.1.2.2.1 :=
      Prod.ext hp8cell hp8port
    have hp4point :
        x.1.2.2.1 = y.1.2.2.1 :=
      mckayWormaldPairing_injective p hp8point
    have hp4 : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact hp4point
    have hsecond : x.1.2 = y.1.2 :=
      Prod.ext hp1 hp4
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          pairingCellMultiplicity p (p.1 z.1.1).1 (p.1 z.2.2.1).1 ≠ 0} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d ^ 2 *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_forwardBadChoice_card_newEdgeOverlapAll_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        pairingCellMultiplicity p z.2.1.1.1 z.1.1.1 ≠ 0 ∨
        pairingCellMultiplicity p z.1.1.1 z.2.2.1.1 ≠ 0 ∨
        pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.1.1).1 ≠ 0 ∨
        pairingCellMultiplicity p (p.1 z.1.1).1 (p.1 z.2.2.1).1 ≠ 0} ≤
      4 * Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d ^ 2 *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          pairingCellMultiplicity p z.2.1.1.1 z.1.1.1 ≠ 0 ∨
          pairingCellMultiplicity p z.1.1.1 z.2.2.1.1 ≠ 0 ∨
          pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.1.1).1 ≠ 0 ∨
          pairingCellMultiplicity p (p.1 z.1.1).1 (p.1 z.2.2.1).1 ≠ 0} ≤
        Fintype.card
            {z : mckayWormaldDSwitchingForwardInitialChoice p //
              pairingCellMultiplicity p z.2.1.1.1 z.1.1.1 ≠ 0} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardInitialChoice p //
              pairingCellMultiplicity p z.1.1.1 z.2.2.1.1 ≠ 0 ∨
              pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.1.1).1 ≠ 0 ∨
              pairingCellMultiplicity p (p.1 z.1.1).1 (p.1 z.2.2.1).1 ≠ 0} :=
      Fintype.card_subtype_or _ _
    _ ≤ Fintype.card
            {z : mckayWormaldDSwitchingForwardInitialChoice p //
              pairingCellMultiplicity p z.2.1.1.1 z.1.1.1 ≠ 0} +
          (Fintype.card
              {z : mckayWormaldDSwitchingForwardInitialChoice p //
                pairingCellMultiplicity p z.1.1.1 z.2.2.1.1 ≠ 0} +
            Fintype.card
              {z : mckayWormaldDSwitchingForwardInitialChoice p //
                pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.1.1).1 ≠ 0 ∨
                pairingCellMultiplicity p (p.1 z.1.1).1 (p.1 z.2.2.1).1 ≠ 0}) := by
      exact Nat.add_le_add_left (Fintype.card_subtype_or _ _) _
    _ ≤ Fintype.card
            {z : mckayWormaldDSwitchingForwardInitialChoice p //
              pairingCellMultiplicity p z.2.1.1.1 z.1.1.1 ≠ 0} +
          (Fintype.card
              {z : mckayWormaldDSwitchingForwardInitialChoice p //
                pairingCellMultiplicity p z.1.1.1 z.2.2.1.1 ≠ 0} +
            (Fintype.card
                {z : mckayWormaldDSwitchingForwardInitialChoice p //
                  pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.1.1).1 ≠ 0} +
              Fintype.card
                {z : mckayWormaldDSwitchingForwardInitialChoice p //
                  pairingCellMultiplicity p (p.1 z.1.1).1 (p.1 z.2.2.1).1 ≠ 0})) := by
      exact Nat.add_le_add_left
        (Nat.add_le_add_left (Fintype.card_subtype_or _ _) _) _
    _ ≤ Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d ^ 2 *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) +
        (Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d ^ 2 *
            Fintype.card (mckayWormaldSingleLinkEndpoint p) +
          (Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d ^ 2 *
              Fintype.card (mckayWormaldSingleLinkEndpoint p) +
            Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d ^ 2 *
              Fintype.card (mckayWormaldSingleLinkEndpoint p))) := by
      exact Nat.add_le_add
        (mckayWormaldDSwitching_forwardBadChoice_card_newAB_le p)
        (Nat.add_le_add
          (mckayWormaldDSwitching_forwardBadChoice_card_newBD_le p)
          (Nat.add_le_add
            (mckayWormaldDSwitching_forwardBadChoice_card_newApc_le p)
            (mckayWormaldDSwitching_forwardBadChoice_card_newCD_le p)))
    _ = 4 * Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d ^ 2 *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      ring

lemma mckayWormaldDSwitching_exists_secondDoublePort
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (a : mckayWormaldDoubleLinkEndpoint p) :
    ∃ b : pairingCellFiber p a.1.1 (p.1 a.1).1,
      b ≠ ⟨a.1.2, rfl⟩ := by
  let A : pairingCellFiber p a.1.1 (p.1 a.1).1 := ⟨a.1.2, rfl⟩
  have hcard : Fintype.card (pairingCellFiber p a.1.1 (p.1 a.1).1) = 2 := by
    simpa [pairingCellMultiplicity] using a.2.2
  by_contra hnone
  push Not at hnone
  have hle : Fintype.card (pairingCellFiber p a.1.1 (p.1 a.1).1) ≤ 1 :=
    Fintype.card_le_one_iff.mpr (fun x y => (hnone x).trans (hnone y).symm)
  omega

theorem mckayWormaldDSwitching_forwardBadChoice_card_p5Cell_eq_p4Cell_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        (p.1 z.2.1.1).1 = z.2.2.1.1} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  let f :
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        (p.1 z.2.1.1).1 = z.2.2.1.1} →
        mckayWormaldDoubleLinkEndpoint p ×
          (Fin d × mckayWormaldSingleLinkEndpoint p) :=
    fun z => (z.1.1, ((p.1 z.1.2.1.1).2, z.1.2.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hxy : x.1.1 = y.1.1 :=
      congrArg
        (fun q : mckayWormaldDoubleLinkEndpoint p ×
          (Fin d × mckayWormaldSingleLinkEndpoint p) => q.1) h
    have hp5port :
        (p.1 x.1.2.1.1).2 = (p.1 y.1.2.1.1).2 :=
      congrArg
        (fun q : mckayWormaldDoubleLinkEndpoint p ×
          (Fin d × mckayWormaldSingleLinkEndpoint p) => q.2.1) h
    have hp4 : x.1.2.2 = y.1.2.2 :=
      congrArg
        (fun q : mckayWormaldDoubleLinkEndpoint p ×
          (Fin d × mckayWormaldSingleLinkEndpoint p) => q.2.2) h
    apply Subtype.ext
    apply Prod.ext
    · exact hxy
    · apply Prod.ext
      · apply Subtype.ext
        apply mckayWormaldPairing_injective p
        apply Prod.ext
        · calc
            (p.1 x.1.2.1.1).1 = x.1.2.2.1.1 := x.2
            _ = y.1.2.2.1.1 :=
              congrArg (fun q : mckayWormaldSingleLinkEndpoint p => q.1.1) hp4
            _ = (p.1 y.1.2.1.1).1 := y.2.symm
        · exact hp5port
      · exact hp4
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          (p.1 z.2.1.1).1 = z.2.2.1.1} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_forwardBadChoice_card_p5Cell_eq_p8Cell_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  let f :
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1} →
        mckayWormaldDoubleLinkEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × Fin d) :=
    fun z => (z.1.1, (z.1.2.1, (p.1 z.1.2.2.1).2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hxy : x.1.1 = y.1.1 :=
      congrArg
        (fun q : mckayWormaldDoubleLinkEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × Fin d) => q.1) h
    have hp1 : x.1.2.1 = y.1.2.1 :=
      congrArg
        (fun q : mckayWormaldDoubleLinkEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × Fin d) => q.2.1) h
    have hp4port :
        (p.1 x.1.2.2.1).2 = (p.1 y.1.2.2.1).2 :=
      congrArg
        (fun q : mckayWormaldDoubleLinkEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × Fin d) => q.2.2) h
    apply Subtype.ext
    apply Prod.ext
    · exact hxy
    · apply Prod.ext
      · exact hp1
      · apply Subtype.ext
        apply mckayWormaldPairing_injective p
        apply Prod.ext
        · calc
            (p.1 x.1.2.2.1).1 = (p.1 x.1.2.1.1).1 := x.2.symm
            _ = (p.1 y.1.2.1.1).1 :=
              congrArg (fun q : mckayWormaldSingleLinkEndpoint p =>
                (p.1 q.1).1) hp1
            _ = (p.1 y.1.2.2.1).1 := y.2
        · exact hp4port
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_forwardBadChoice_card_p5Cell_eq_p6Cell_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        (p.1 z.2.1.1).1 = (p.1 z.1.1).1} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  let f :
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        (p.1 z.2.1.1).1 = (p.1 z.1.1).1} →
        mckayWormaldDoubleLinkEndpoint p ×
          (Fin d × mckayWormaldSingleLinkEndpoint p) :=
    fun z => (z.1.1, ((p.1 z.1.2.1.1).2, z.1.2.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hxy : x.1.1 = y.1.1 :=
      congrArg
        (fun q : mckayWormaldDoubleLinkEndpoint p ×
          (Fin d × mckayWormaldSingleLinkEndpoint p) => q.1) h
    have hp5port :
        (p.1 x.1.2.1.1).2 = (p.1 y.1.2.1.1).2 :=
      congrArg
        (fun q : mckayWormaldDoubleLinkEndpoint p ×
          (Fin d × mckayWormaldSingleLinkEndpoint p) => q.2.1) h
    have hp4 : x.1.2.2 = y.1.2.2 :=
      congrArg
        (fun q : mckayWormaldDoubleLinkEndpoint p ×
          (Fin d × mckayWormaldSingleLinkEndpoint p) => q.2.2) h
    have hp1 : x.1.2.1.1 = y.1.2.1.1 := by
      apply mckayWormaldPairing_injective p
      apply Prod.ext
      · calc
          (p.1 x.1.2.1.1).1 = (p.1 x.1.1.1).1 := x.2
          _ = (p.1 y.1.1.1).1 :=
            congrArg (fun q : mckayWormaldDoubleLinkEndpoint p => (p.1 q.1).1) hxy
          _ = (p.1 y.1.2.1.1).1 := y.2.symm
      · exact hp5port
    apply Subtype.ext
    apply Prod.ext
    · exact hxy
    · apply Prod.ext
      · apply Subtype.ext
        exact hp1
      · exact hp4
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          (p.1 z.2.1.1).1 = (p.1 z.1.1).1} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_forwardBadChoice_card_crossCellOverlapAll_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        z.2.1.1.1 = z.1.1.1 ∨
        z.2.1.1.1 = (p.1 z.1.1).1 ∨
        z.2.1.1.1 = z.2.2.1.1 ∨
        z.2.1.1.1 = (p.1 z.2.2.1).1 ∨
        z.1.1.1 = z.2.2.1.1 ∨
        z.1.1.1 = (p.1 z.2.2.1).1 ∨
        (p.1 z.1.1).1 = z.2.2.1.1 ∨
        (p.1 z.1.1).1 = (p.1 z.2.2.1).1 ∨
        (p.1 z.2.1.1).1 = z.2.2.1.1 ∨
        (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1 ∨
        (p.1 z.2.1.1).1 = (p.1 z.1.1).1} ≤
      11 * Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  let P0 : mckayWormaldDSwitchingForwardInitialChoice p → Prop :=
    fun z => z.2.1.1.1 = z.1.1.1
  let P1 : mckayWormaldDSwitchingForwardInitialChoice p → Prop :=
    fun z => z.2.1.1.1 = (p.1 z.1.1).1
  let P2 : mckayWormaldDSwitchingForwardInitialChoice p → Prop :=
    fun z => z.2.1.1.1 = z.2.2.1.1
  let P3 : mckayWormaldDSwitchingForwardInitialChoice p → Prop :=
    fun z => z.2.1.1.1 = (p.1 z.2.2.1).1
  let P4 : mckayWormaldDSwitchingForwardInitialChoice p → Prop :=
    fun z => z.1.1.1 = z.2.2.1.1
  let P5 : mckayWormaldDSwitchingForwardInitialChoice p → Prop :=
    fun z => z.1.1.1 = (p.1 z.2.2.1).1
  let P6 : mckayWormaldDSwitchingForwardInitialChoice p → Prop :=
    fun z => (p.1 z.1.1).1 = z.2.2.1.1
  let P7 : mckayWormaldDSwitchingForwardInitialChoice p → Prop :=
    fun z => (p.1 z.1.1).1 = (p.1 z.2.2.1).1
  let P8 : mckayWormaldDSwitchingForwardInitialChoice p → Prop :=
    fun z => (p.1 z.2.1.1).1 = z.2.2.1.1
  let P9 : mckayWormaldDSwitchingForwardInitialChoice p → Prop :=
    fun z => (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1
  let P10 : mckayWormaldDSwitchingForwardInitialChoice p → Prop :=
    fun z => (p.1 z.2.1.1).1 = (p.1 z.1.1).1
  have h0 :
      Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p //
        P0 z ∨ P1 z ∨ P2 z ∨ P3 z ∨ P4 z ∨ P5 z ∨ P6 z ∨ P7 z ∨
          P8 z ∨ P9 z ∨ P10 z} ≤
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P0 z} +
          Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p //
            P1 z ∨ P2 z ∨ P3 z ∨ P4 z ∨ P5 z ∨ P6 z ∨ P7 z ∨ P8 z ∨ P9 z ∨ P10 z} :=
    Fintype.card_subtype_or _ _
  have h1 :
      Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p //
        P1 z ∨ P2 z ∨ P3 z ∨ P4 z ∨ P5 z ∨ P6 z ∨ P7 z ∨ P8 z ∨ P9 z ∨ P10 z} ≤
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P1 z} +
          Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p //
            P2 z ∨ P3 z ∨ P4 z ∨ P5 z ∨ P6 z ∨ P7 z ∨ P8 z ∨ P9 z ∨ P10 z} :=
    Fintype.card_subtype_or _ _
  have h2 :
      Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p //
        P2 z ∨ P3 z ∨ P4 z ∨ P5 z ∨ P6 z ∨ P7 z ∨ P8 z ∨ P9 z ∨ P10 z} ≤
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P2 z} +
          Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p //
            P3 z ∨ P4 z ∨ P5 z ∨ P6 z ∨ P7 z ∨ P8 z ∨ P9 z ∨ P10 z} :=
    Fintype.card_subtype_or _ _
  have h3 :
      Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p //
        P3 z ∨ P4 z ∨ P5 z ∨ P6 z ∨ P7 z ∨ P8 z ∨ P9 z ∨ P10 z} ≤
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P3 z} +
          Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p //
            P4 z ∨ P5 z ∨ P6 z ∨ P7 z ∨ P8 z ∨ P9 z ∨ P10 z} :=
    Fintype.card_subtype_or _ _
  have h4 :
      Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p //
        P4 z ∨ P5 z ∨ P6 z ∨ P7 z ∨ P8 z ∨ P9 z ∨ P10 z} ≤
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P4 z} +
          Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p //
            P5 z ∨ P6 z ∨ P7 z ∨ P8 z ∨ P9 z ∨ P10 z} :=
    Fintype.card_subtype_or _ _
  have h5 :
      Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p //
        P5 z ∨ P6 z ∨ P7 z ∨ P8 z ∨ P9 z ∨ P10 z} ≤
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P5 z} +
          Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p //
            P6 z ∨ P7 z ∨ P8 z ∨ P9 z ∨ P10 z} :=
    Fintype.card_subtype_or _ _
  have h6 :
      Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p //
        P6 z ∨ P7 z ∨ P8 z ∨ P9 z ∨ P10 z} ≤
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P6 z} +
          Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p //
            P7 z ∨ P8 z ∨ P9 z ∨ P10 z} :=
    Fintype.card_subtype_or _ _
  have h7 :
      Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p //
        P7 z ∨ P8 z ∨ P9 z ∨ P10 z} ≤
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P7 z} +
          Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p //
            P8 z ∨ P9 z ∨ P10 z} :=
    Fintype.card_subtype_or _ _
  have h8 :
      Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p //
        P8 z ∨ P9 z ∨ P10 z} ≤
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P8 z} +
          Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p //
            P9 z ∨ P10 z} :=
    Fintype.card_subtype_or _ _
  have h9 :
      Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P9 z ∨ P10 z} ≤
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P9 z} +
          Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P10 z} :=
    Fintype.card_subtype_or _ _
  have hsplit :
      Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p //
        P0 z ∨ P1 z ∨ P2 z ∨ P3 z ∨ P4 z ∨ P5 z ∨ P6 z ∨ P7 z ∨
          P8 z ∨ P9 z ∨ P10 z} ≤
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P0 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P1 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P2 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P3 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P4 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P5 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P6 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P7 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P8 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P9 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P10 z} := by
    omega
  let b :=
    Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
      Fintype.card (mckayWormaldSingleLinkEndpoint p)
  have hb0 : Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P0 z} ≤ b := by
    simpa [P0, b] using
      (mckayWormaldDSwitching_forwardBadChoice_card_p1Cell_eq_p2Cell_le p)
  have hb1 : Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P1 z} ≤ b := by
    simpa [P1, b] using
      (mckayWormaldDSwitching_forwardBadChoice_card_p1Cell_eq_p6Cell_le p)
  have hb2 : Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P2 z} ≤ b := by
    simpa [P2, b] using
      (mckayWormaldDSwitching_forwardBadChoice_card_p1Cell_eq_p4Cell_le p)
  have hb3 : Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P3 z} ≤ b := by
    simpa [P3, b] using
      (mckayWormaldDSwitching_forwardBadChoice_card_p1Cell_eq_p8Cell_le p)
  have hb4 : Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P4 z} ≤ b := by
    simpa [P4, b] using
      (mckayWormaldDSwitching_forwardBadChoice_card_p2Cell_eq_p4Cell_le p)
  have hb5 : Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P5 z} ≤ b := by
    simpa [P5, b] using
      (mckayWormaldDSwitching_forwardBadChoice_card_p2Cell_eq_p8Cell_le p)
  have hb6 : Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P6 z} ≤ b := by
    simpa [P6, b] using
      (mckayWormaldDSwitching_forwardBadChoice_card_p6Cell_eq_p4Cell_le p)
  have hb7 : Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P7 z} ≤ b := by
    simpa [P7, b] using
      (mckayWormaldDSwitching_forwardBadChoice_card_p6Cell_eq_p8Cell_le p)
  have hb8 : Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P8 z} ≤ b := by
    simpa [P8, b] using
      (mckayWormaldDSwitching_forwardBadChoice_card_p5Cell_eq_p4Cell_le p)
  have hb9 : Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P9 z} ≤ b := by
    simpa [P9, b] using
      (mckayWormaldDSwitching_forwardBadChoice_card_p5Cell_eq_p8Cell_le p)
  have hb10 : Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P10 z} ≤ b := by
    simpa [P10, b] using
      (mckayWormaldDSwitching_forwardBadChoice_card_p5Cell_eq_p6Cell_le p)
  have hbound :
      Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P0 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P1 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P2 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P3 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P4 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P5 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P6 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P7 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P8 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P9 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P10 z} ≤
      b + b + b + b + b + b + b + b + b + b + b := by
    omega
  change Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p //
    P0 z ∨ P1 z ∨ P2 z ∨ P3 z ∨ P4 z ∨ P5 z ∨ P6 z ∨ P7 z ∨
      P8 z ∨ P9 z ∨ P10 z} ≤
      11 * Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint p)
  calc
    _ ≤ Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P0 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P1 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P2 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P3 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P4 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P5 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P6 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P7 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P8 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P9 z} +
        Fintype.card {z : mckayWormaldDSwitchingForwardInitialChoice p // P10 z} := hsplit
    _ ≤ b + b + b + b + b + b + b + b + b + b + b := hbound
    _ = 11 * Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      dsimp [b]
      ring

/-- The forward initial choices that violate a cell-distinctness condition or meet a non-empty new
cell pair number at most `11 |DLE| d |SLE| + 4 |DLE| d² |SLE|`, where `DLE` and `SLE` are the
double- and single-link endpoints of `p`. -/
theorem mckayWormaldDSwitching_forwardBadChoice_card_allExclusions_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        (z.2.1.1.1 = z.1.1.1 ∨
          z.2.1.1.1 = (p.1 z.1.1).1 ∨
          z.2.1.1.1 = z.2.2.1.1 ∨
          z.2.1.1.1 = (p.1 z.2.2.1).1 ∨
          z.1.1.1 = z.2.2.1.1 ∨
          z.1.1.1 = (p.1 z.2.2.1).1 ∨
          (p.1 z.1.1).1 = z.2.2.1.1 ∨
          (p.1 z.1.1).1 = (p.1 z.2.2.1).1 ∨
          (p.1 z.2.1.1).1 = z.2.2.1.1 ∨
          (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1 ∨
          (p.1 z.2.1.1).1 = (p.1 z.1.1).1) ∨
        (pairingCellMultiplicity p z.2.1.1.1 z.1.1.1 ≠ 0 ∨
          pairingCellMultiplicity p z.1.1.1 z.2.2.1.1 ≠ 0 ∨
          pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.1.1).1 ≠ 0 ∨
          pairingCellMultiplicity p (p.1 z.1.1).1 (p.1 z.2.2.1).1 ≠ 0)} ≤
      11 * Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) +
        4 * Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d ^ 2 *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          (z.2.1.1.1 = z.1.1.1 ∨
            z.2.1.1.1 = (p.1 z.1.1).1 ∨
            z.2.1.1.1 = z.2.2.1.1 ∨
            z.2.1.1.1 = (p.1 z.2.2.1).1 ∨
            z.1.1.1 = z.2.2.1.1 ∨
            z.1.1.1 = (p.1 z.2.2.1).1 ∨
            (p.1 z.1.1).1 = z.2.2.1.1 ∨
            (p.1 z.1.1).1 = (p.1 z.2.2.1).1 ∨
            (p.1 z.2.1.1).1 = z.2.2.1.1 ∨
            (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1 ∨
            (p.1 z.2.1.1).1 = (p.1 z.1.1).1) ∨
          (pairingCellMultiplicity p z.2.1.1.1 z.1.1.1 ≠ 0 ∨
            pairingCellMultiplicity p z.1.1.1 z.2.2.1.1 ≠ 0 ∨
            pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.1.1).1 ≠ 0 ∨
            pairingCellMultiplicity p (p.1 z.1.1).1 (p.1 z.2.2.1).1 ≠ 0)} ≤
        Fintype.card
            {z : mckayWormaldDSwitchingForwardInitialChoice p //
              z.2.1.1.1 = z.1.1.1 ∨
              z.2.1.1.1 = (p.1 z.1.1).1 ∨
              z.2.1.1.1 = z.2.2.1.1 ∨
              z.2.1.1.1 = (p.1 z.2.2.1).1 ∨
              z.1.1.1 = z.2.2.1.1 ∨
              z.1.1.1 = (p.1 z.2.2.1).1 ∨
              (p.1 z.1.1).1 = z.2.2.1.1 ∨
              (p.1 z.1.1).1 = (p.1 z.2.2.1).1 ∨
              (p.1 z.2.1.1).1 = z.2.2.1.1 ∨
              (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1 ∨
              (p.1 z.2.1.1).1 = (p.1 z.1.1).1} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardInitialChoice p //
              pairingCellMultiplicity p z.2.1.1.1 z.1.1.1 ≠ 0 ∨
              pairingCellMultiplicity p z.1.1.1 z.2.2.1.1 ≠ 0 ∨
              pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.1.1).1 ≠ 0 ∨
              pairingCellMultiplicity p (p.1 z.1.1).1 (p.1 z.2.2.1).1 ≠ 0} :=
      Fintype.card_subtype_or _ _
    _ ≤ 11 * Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) +
        4 * Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d ^ 2 *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      exact Nat.add_le_add
        (mckayWormaldDSwitching_forwardBadChoice_card_crossCellOverlapAll_le p)
        (mckayWormaldDSwitching_forwardBadChoice_card_newEdgeOverlapAll_le p)

/-- A forward initial choice is bad if one of eleven listed coincidences among the six cells it
determines holds, or one of the new cell pairs `A–B`, `B–D`, `A'–C`, `C–D'` already carries a link.
-/
def mckayWormaldDSwitchingForwardBadChoice
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingForwardInitialChoice p) : Prop :=
  (z.2.1.1.1 = z.1.1.1 ∨
      z.2.1.1.1 = (p.1 z.1.1).1 ∨
      z.2.1.1.1 = z.2.2.1.1 ∨
      z.2.1.1.1 = (p.1 z.2.2.1).1 ∨
      z.1.1.1 = z.2.2.1.1 ∨
      z.1.1.1 = (p.1 z.2.2.1).1 ∨
      (p.1 z.1.1).1 = z.2.2.1.1 ∨
      (p.1 z.1.1).1 = (p.1 z.2.2.1).1 ∨
      (p.1 z.2.1.1).1 = z.2.2.1.1 ∨
      (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1 ∨
      (p.1 z.2.1.1).1 = (p.1 z.1.1).1) ∨
    (pairingCellMultiplicity p z.2.1.1.1 z.1.1.1 ≠ 0 ∨
      pairingCellMultiplicity p z.1.1.1 z.2.2.1.1 ≠ 0 ∨
      pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.1.1).1 ≠ 0 ∨
      pairingCellMultiplicity p (p.1 z.1.1).1 (p.1 z.2.2.1).1 ≠ 0)

/-- The second port of the cell `B` of `p2` that is paired into the cell `C` of `p6`; it exists
because `B–C` is a double link. -/
noncomputable def mckayWormaldDSwitchingForwardSecondDoublePort
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardInitialChoice p) :
    pairingCellFiber p z.1.1.1 (p.1 z.1.1).1 :=
  Classical.choose (mckayWormaldDSwitching_exists_secondDoublePort p z.1)

lemma mckayWormaldDSwitchingForwardSecondDoublePort_ne
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardInitialChoice p) :
    mckayWormaldDSwitchingForwardSecondDoublePort z ≠
      ⟨z.1.1.2, rfl⟩ :=
  Classical.choose_spec (mckayWormaldDSwitching_exists_secondDoublePort p z.1)

/-- The full forward label determined by an initial choice `(p2, p1, p4)`: `p3` is the second port
of `B` paired into `C`, and `p5, p6, p7, p8` are the partners of `p1, p2, p3, p4`. -/
noncomputable def mckayWormaldDSwitchingForwardLabelOfInitialChoice
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardInitialChoice p) :
    mckayWormaldDSwitchingLabel n d :=
  { p1 := z.2.1.1
    p2 := z.1.1
    p3 := (z.1.1.1,
      (mckayWormaldDSwitchingForwardSecondDoublePort z).1)
    p4 := z.2.2.1
    p5 := p.1 z.2.1.1
    p6 := p.1 z.1.1
    p7 := p.1 (z.1.1.1,
      (mckayWormaldDSwitchingForwardSecondDoublePort z).1)
    p8 := p.1 z.2.2.1 }

set_option maxHeartbeats 2000000 in
/-- The label built from a forward initial choice that is not bad is a valid forward `d`-switching.
-/
theorem mckayWormaldDSwitching_forwardInitialChoice_valid
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardInitialChoice p)
    (hz : ¬ mckayWormaldDSwitchingForwardBadChoice p z) :
    mckayWormaldDSwitchingForwardPredicate p
      (mckayWormaldDSwitchingForwardLabelOfInitialChoice z) := by
  let x := mckayWormaldDSwitchingForwardLabelOfInitialChoice z
  dsimp [mckayWormaldDSwitchingForwardBadChoice] at hz
  have hcell :
      ¬ (z.2.1.1.1 = z.1.1.1 ∨
        z.2.1.1.1 = (p.1 z.1.1).1 ∨
        z.2.1.1.1 = z.2.2.1.1 ∨
        z.2.1.1.1 = (p.1 z.2.2.1).1 ∨
        z.1.1.1 = z.2.2.1.1 ∨
        z.1.1.1 = (p.1 z.2.2.1).1 ∨
        (p.1 z.1.1).1 = z.2.2.1.1 ∨
        (p.1 z.1.1).1 = (p.1 z.2.2.1).1 ∨
        (p.1 z.2.1.1).1 = z.2.2.1.1 ∨
        (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1 ∨
        (p.1 z.2.1.1).1 = (p.1 z.1.1).1) := by
    intro h
    exact hz (Or.inl h)
  have hnew :
      ¬ (pairingCellMultiplicity p z.2.1.1.1 z.1.1.1 ≠ 0 ∨
        pairingCellMultiplicity p z.1.1.1 z.2.2.1.1 ≠ 0 ∨
        pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.1.1).1 ≠ 0 ∨
        pairingCellMultiplicity p (p.1 z.1.1).1 (p.1 z.2.2.1).1 ≠ 0) := by
    intro h
    exact hz (Or.inr h)
  have hAB0 : pairingCellMultiplicity p z.2.1.1.1 z.1.1.1 = 0 := by
    by_contra h
    exact hnew (Or.inl h)
  have hBD0 : pairingCellMultiplicity p z.1.1.1 z.2.2.1.1 = 0 := by
    by_contra h
    exact hnew (Or.inr (Or.inl h))
  have hApc0 :
      pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.1.1).1 = 0 := by
    by_contra h
    exact hnew (Or.inr (Or.inr (Or.inl h)))
  have hCD0 :
      pairingCellMultiplicity p (p.1 z.1.1).1 (p.1 z.2.2.1).1 = 0 := by
    by_contra h
    exact hnew (Or.inr (Or.inr (Or.inr h)))
  have hApcB : (p.1 z.2.1.1).1 ≠ z.1.1.1 := by
    intro h
    have hpos : 0 < pairingCellMultiplicity p z.2.1.1.1 z.1.1.1 := by
      change 0 < Fintype.card (pairingCellFiber p z.2.1.1.1 z.1.1.1)
      apply Fintype.card_pos_iff.mpr
      refine ⟨⟨z.2.1.1.2, ?_⟩⟩
      change (p.1 z.2.1.1).1 = z.1.1.1
      exact h
    exact (Nat.ne_of_gt hpos) hAB0
  have h0 : z.2.1.1.1 ≠ z.1.1.1 := by aesop
  have h1 : z.2.1.1.1 ≠ (p.1 z.1.1).1 := by aesop
  have h2 : z.2.1.1.1 ≠ z.2.2.1.1 := by aesop
  have h3 : z.2.1.1.1 ≠ (p.1 z.2.2.1).1 := by aesop
  have h4 : z.1.1.1 ≠ z.2.2.1.1 := by aesop
  have h5 : z.1.1.1 ≠ (p.1 z.2.2.1).1 := by aesop
  have h6 : (p.1 z.1.1).1 ≠ z.2.2.1.1 := by aesop
  have h7 : (p.1 z.1.1).1 ≠ (p.1 z.2.2.1).1 := by aesop
  have h8 : (p.1 z.2.1.1).1 ≠ z.2.2.1.1 := by aesop
  have h9 :
      (p.1 z.2.1.1).1 ≠ (p.1 z.2.2.1).1 := by aesop
  have h10 :
      (p.1 z.2.1.1).1 ≠ (p.1 z.1.1).1 := by aesop
  have hAA : z.2.1.1.1 ≠ (p.1 z.2.1.1).1 := by
    exact z.2.1.2.1
  have hBC : z.1.1.1 ≠ (p.1 z.1.1).1 := by
    exact z.1.2.1
  have hDD : z.2.2.1.1 ≠ (p.1 z.2.2.1).1 := by
    exact z.2.2.2.1
  let cellRep : Fin 6 → Fin n :=
    ![z.2.1.1.1, z.1.1.1, z.2.2.1.1,
      (p.1 z.2.1.1).1, (p.1 z.1.1).1, (p.1 z.2.2.1).1]
  have hcellRep : Function.Injective cellRep := by
    change Function.Injective
      (![z.2.1.1.1, z.1.1.1, z.2.2.1.1,
        (p.1 z.2.1.1).1, (p.1 z.1.1).1,
        (p.1 z.2.2.1).1] : Fin 6 → Fin n)
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hcells :
      mckayWormaldDSwitchingSixCellsDistinct
        x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 := by
    change Function.Injective cellRep
    exact hcellRep
  have h23 : x.p2 ≠ x.p3 := by
    intro h
    apply mckayWormaldDSwitchingForwardSecondDoublePort_ne z
    apply Subtype.ext
    exact (congrArg Prod.snd (show z.1.1 =
        (z.1.1.1, (mckayWormaldDSwitchingForwardSecondDoublePort z).1) by
          simpa [x, mckayWormaldDSwitchingForwardLabelOfInitialChoice] using h)).symm
  have h67 : x.p6 ≠ x.p7 := by
    intro h
    apply h23
    apply mckayWormaldPairing_injective p
    simpa [x, mckayWormaldDSwitchingForwardLabelOfInitialChoice] using h
  have hpoints :
      Function.Injective
        (mckayWormaldDSwitchingPointMap x.p1 x.p2 x.p3 x.p4
          x.p5 x.p6 x.p7 x.p8) := by
    let repIndex : Fin 8 → Fin 6 := ![0, 1, 1, 2, 3, 4, 4, 5]
    have hpointCell : ∀ i : Fin 8,
        (mckayWormaldDSwitchingPointMap x.p1 x.p2 x.p3 x.p4
          x.p5 x.p6 x.p7 x.p8 i).1 = cellRep (repIndex i) := by
      intro i
      fin_cases i
      all_goals simp [x, mckayWormaldDSwitchingForwardLabelOfInitialChoice,
        repIndex, mckayWormaldDSwitchingPointMap,
        cellRep]
      exact (mckayWormaldDSwitchingForwardSecondDoublePort z).2
    intro i j hij
    have hcellij : cellRep (repIndex i) = cellRep (repIndex j) := by
      rw [← hpointCell i, ← hpointCell j, hij]
    have hrepij : repIndex i = repIndex j := hcellRep hcellij
    fin_cases i <;> fin_cases j <;> simp_all [repIndex,
      mckayWormaldDSwitchingPointMap]
  have h15 : p.1 x.p1 = x.p5 := by
    simp [x, mckayWormaldDSwitchingForwardLabelOfInitialChoice]
  have h26 : p.1 x.p2 = x.p6 := by
    rfl
  have h37 : p.1 x.p3 = x.p7 := by
    rfl
  have h48 : p.1 x.p4 = x.p8 := by
    rfl
  have hB : x.p2.1 = x.p3.1 := by
    rfl
  have hC : x.p6.1 = x.p7.1 := by
    exact (mckayWormaldDSwitchingForwardSecondDoublePort z).2.symm
  have hAAcount : pairingCellMultiplicity p x.p1.1 x.p5.1 = 1 := by
    simpa [x, mckayWormaldDSwitchingForwardLabelOfInitialChoice] using z.2.1.2.2
  have hBCcount : pairingCellMultiplicity p x.p2.1 x.p6.1 = 2 := by
    simpa [x, mckayWormaldDSwitchingForwardLabelOfInitialChoice] using z.1.2.2
  have hDDcount : pairingCellMultiplicity p x.p4.1 x.p8.1 = 1 := by
    simpa [x, mckayWormaldDSwitchingForwardLabelOfInitialChoice] using z.2.2.2.2
  exact ⟨hpoints, h15, h26, h37, h48, hB, hC, hcells,
    hAAcount, hBCcount, hDDcount, hAB0, hBD0, hApc0, hCD0⟩

/-- The number of valid forward labels is at least the number of forward initial choices that are
not bad. -/
theorem mckayWormaldDSwitching_forwardValidLabel_card_ge_exclusionComplement
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)} :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          ¬ mckayWormaldDSwitchingForwardBadChoice p z} ≤
      Fintype.card
        {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingForwardPredicate p x} := by
  let f :
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
          ¬ mckayWormaldDSwitchingForwardBadChoice p z} →
        {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingForwardPredicate p x} :=
    fun z =>
      ⟨mckayWormaldDSwitchingForwardLabelOfInitialChoice z.1,
        mckayWormaldDSwitching_forwardInitialChoice_valid z.1 z.2⟩
  have hf : Function.Injective f := by
    intro u v huv
    have hp2 : u.1.1.1 = v.1.1.1 := by
      have h := congrArg
        (fun w : {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingForwardPredicate p x} => w.1.p2) huv
      simpa [f, mckayWormaldDSwitchingForwardLabelOfInitialChoice] using h
    have hp1 : u.1.2.1.1 = v.1.2.1.1 := by
      have h := congrArg
        (fun w : {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingForwardPredicate p x} => w.1.p1) huv
      simpa [f, mckayWormaldDSwitchingForwardLabelOfInitialChoice] using h
    have hp4 : u.1.2.2.1 = v.1.2.2.1 := by
      have h := congrArg
        (fun w : {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingForwardPredicate p x} => w.1.p4) huv
      simpa [f, mckayWormaldDSwitchingForwardLabelOfInitialChoice] using h
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact hp2
    · apply Prod.ext
      · apply Subtype.ext
        exact hp1
      · apply Subtype.ext
        exact hp4
  exact Fintype.card_le_of_injective f hf

/-- Lower bound on valid forward `d`-switchings at a truncated configuration without triple links:
at least `4 δ (n d - 2 ℓ - 4 δ)²` minus the bad-choice bound of
`mckayWormaldDSwitching_forwardBadChoice_card_allExclusions_le`. -/
theorem mckayWormaldDSwitching_forwardValidLabel_card_ge_carrier_sub_explicit_badChoice
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (htr : mckayWormaldTripleLinkCount p = 0) :
    (4 * mckayWormaldDoubleLinkCount p *
        (Fintype.card (Fin n × Fin d) -
          2 * mckayWormaldLoopPairCount p -
          4 * mckayWormaldDoubleLinkCount p)^2) -
        (11 * Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
            Fintype.card (mckayWormaldSingleLinkEndpoint p) +
          4 * Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d ^ 2 *
            Fintype.card (mckayWormaldSingleLinkEndpoint p)) ≤
      Fintype.card
        {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingForwardPredicate p x} := by
  let α := mckayWormaldDSwitchingForwardInitialChoice p
  let B := {z : α // mckayWormaldDSwitchingForwardBadChoice p z}
  let G := {z : α // ¬ mckayWormaldDSwitchingForwardBadChoice p z}
  let P : α → Prop := fun z =>
    (z.2.1.1.1 = z.1.1.1 ∨
      z.2.1.1.1 = (p.1 z.1.1).1 ∨
      z.2.1.1.1 = z.2.2.1.1 ∨
      z.2.1.1.1 = (p.1 z.2.2.1).1 ∨
      z.1.1.1 = z.2.2.1.1 ∨
      z.1.1.1 = (p.1 z.2.2.1).1 ∨
      (p.1 z.1.1).1 = z.2.2.1.1 ∨
      (p.1 z.1.1).1 = (p.1 z.2.2.1).1 ∨
      (p.1 z.2.1.1).1 = z.2.2.1.1 ∨
      (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1 ∨
      (p.1 z.2.1.1).1 = (p.1 z.1.1).1) ∨
    (pairingCellMultiplicity p z.2.1.1.1 z.1.1.1 ≠ 0 ∨
      pairingCellMultiplicity p z.1.1.1 z.2.2.1.1 ≠ 0 ∨
      pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.1.1).1 ≠ 0 ∨
      pairingCellMultiplicity p (p.1 z.1.1).1 (p.1 z.2.2.1).1 ≠ 0)
  let e :
      {z : α // mckayWormaldDSwitchingForwardBadChoice p z} ≃
        {z : α // P z} :=
    { toFun := fun z => ⟨z.1, by
          simpa [P, mckayWormaldDSwitchingForwardBadChoice] using z.2⟩
      invFun := fun z => ⟨z.1, by
          simpa [P, mckayWormaldDSwitchingForwardBadChoice] using z.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        apply Subtype.ext
        rfl }
  have hbad :
      Fintype.card B ≤
        11 * Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
            Fintype.card (mckayWormaldSingleLinkEndpoint p) +
          4 * Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d ^ 2 *
            Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
    calc
      Fintype.card B = Fintype.card {z : α // P z} :=
        Fintype.card_congr e
      _ ≤ 11 * Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
            Fintype.card (mckayWormaldSingleLinkEndpoint p) +
          4 * Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d ^ 2 *
            Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
        simpa [α, P] using
          mckayWormaldDSwitching_forwardBadChoice_card_allExclusions_le p
  have hgood :
      Fintype.card G =
        (4 * mckayWormaldDoubleLinkCount p *
          (Fintype.card (Fin n × Fin d) -
            2 * mckayWormaldLoopPairCount p -
            4 * mckayWormaldDoubleLinkCount p)^2) - Fintype.card B := by
    have h := Fintype.card_subtype_compl
      (fun z : mckayWormaldDSwitchingForwardInitialChoice p =>
        mckayWormaldDSwitchingForwardBadChoice p z)
    rw [mckayWormaldDSwitchingForwardInitialChoice_card_of_tripleLinkCount_eq_zero
      ht htr] at h
    simpa [α, B, G] using h
  have hvalid :
      Fintype.card G ≤
        Fintype.card
          {x : mckayWormaldDSwitchingLabel n d //
            mckayWormaldDSwitchingForwardPredicate p x} := by
    simpa [α, G] using
      mckayWormaldDSwitching_forwardValidLabel_card_ge_exclusionComplement
        (p := p)
  calc
    (4 * mckayWormaldDoubleLinkCount p *
        (Fintype.card (Fin n × Fin d) -
          2 * mckayWormaldLoopPairCount p -
          4 * mckayWormaldDoubleLinkCount p)^2) -
        (11 * Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
            Fintype.card (mckayWormaldSingleLinkEndpoint p) +
          4 * Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d ^ 2 *
            Fintype.card (mckayWormaldSingleLinkEndpoint p)) ≤
        (4 * mckayWormaldDoubleLinkCount p *
          (Fintype.card (Fin n × Fin d) -
            2 * mckayWormaldLoopPairCount p -
            4 * mckayWormaldDoubleLinkCount p)^2) - Fintype.card B :=
      Nat.sub_le_sub_left hbad _
    _ = Fintype.card G := hgood.symm
    _ ≤ Fintype.card
        {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingForwardPredicate p x} := hvalid

/-- Summed over a class `i` with no triple links, the number of valid forward `d`-switchings is at
least `|C_i|` times `4 δ R² - (11 · 4 δ d R + 4 · 4 δ d² R)`, where `R = n d - 2 ℓ - 4 δ`. -/
theorem mckayWormaldDSwitching_forwardClassFiber_card_ge_validLabels
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    Fintype.card (mckayWormaldConfigurationClass i) *
        (4 * i.2.1.1 *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1)^2 -
          (11 * (4 * i.2.1.1) * d *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
            4 * (4 * i.2.1.1) * d ^ 2 *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1))) ≤
      ∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {x : mckayWormaldDSwitchingLabel n d //
            mckayWormaldDSwitchingForwardPredicate p.1.1 x} := by
  have hterm : ∀ p : mckayWormaldConfigurationClass i,
      4 * i.2.1.1 *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1)^2 -
          (11 * (4 * i.2.1.1) * d *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
            4 * (4 * i.2.1.1) * d ^ 2 *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1)) ≤
        Fintype.card
          {x : mckayWormaldDSwitchingLabel n d //
            mckayWormaldDSwitchingForwardPredicate p.1.1 x} := by
    intro p
    have htr : mckayWormaldTripleLinkCount p.1.1 = 0 := by
      rw [mckayWormaldConfigurationClass_tripleLinkCount_eq i p, hzero]
    have hloopCount := mckayWormaldConfigurationClass_loopCount_eq i p
    have hdoubleCount := mckayWormaldConfigurationClass_doubleLinkCount_eq i p
    have hdoubleEndpoint :
        Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
          4 * i.2.1.1 := by
      calc
        Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
            4 * mckayWormaldDoubleLinkCount p.1.1 :=
          mckayWormaldDoubleLinkEndpoint_card p.1.1
        _ = 4 * i.2.1.1 := by rw [hdoubleCount]
    have hsingle :
        Fintype.card (mckayWormaldSingleLinkEndpoint p.1.1) =
          n * d - 2 * i.1.1 - 4 * i.2.1.1 := by
      simpa [hloopCount, hdoubleCount, Fintype.card_prod] using
        (mckayWormaldSingleLinkEndpoint_card_of_tripleLinkCount_eq_zero
          p.1.2 htr)
    have hbound :=
      mckayWormaldDSwitching_forwardValidLabel_card_ge_carrier_sub_explicit_badChoice
        p.1.2 htr
    have hcard : Fintype.card (Fin n × Fin d) = n * d := by
      simp only [Fintype.card_prod, Fintype.card_fin]
    rw [hcard, hloopCount, hdoubleCount, hdoubleEndpoint, hsingle] at hbound
    exact hbound
  calc
    Fintype.card (mckayWormaldConfigurationClass i) *
          (4 * i.2.1.1 *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1)^2 -
            (11 * (4 * i.2.1.1) * d *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
              4 * (4 * i.2.1.1) * d ^ 2 *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1))) =
        ∑ _p : mckayWormaldConfigurationClass i,
          (4 * i.2.1.1 *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1)^2 -
            (11 * (4 * i.2.1.1) * d *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
              4 * (4 * i.2.1.1) * d ^ 2 *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1))) := by
      simp
    _ ≤ ∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {x : mckayWormaldDSwitchingLabel n d //
            mckayWormaldDSwitchingForwardPredicate p.1.1 x} := by
      apply Finset.sum_le_sum
      intro p hp
      exact hterm p

/-- Ordered pairs of distinct ports in a cell. -/
def mckayWormaldDSwitchingOrderedPortPair (d : ℕ) :=
  {ij : Fin d × Fin d // ij.1 ≠ ij.2}

noncomputable instance mckayWormaldDSwitchingOrderedPortPairFintype (d : ℕ) :
    Fintype (mckayWormaldDSwitchingOrderedPortPair d) := by
  unfold mckayWormaldDSwitchingOrderedPortPair
  infer_instance

/-- Ordered pairs of distinct ports, as a first port and a second port different from it. -/
noncomputable def mckayWormaldDSwitchingOrderedPortPairEquiv (d : ℕ) :
    mckayWormaldDSwitchingOrderedPortPair d ≃
      Σ i : Fin d, {j : Fin d // j ≠ i} where
  toFun z := ⟨z.1.1, ⟨z.1.2, Ne.symm z.2⟩⟩
  invFun z := ⟨(z.1, z.2.1), Ne.symm z.2.2⟩
  left_inv := by
    intro z
    apply Subtype.ext
    rfl
  right_inv := by
    intro z
    rfl

/-- The ports equal to a given port form a one-point type. -/
noncomputable def mckayWormaldDSwitchingEqualPortEquiv {d : ℕ} (i : Fin d) :
    {j : Fin d // j = i} ≃ PUnit.{1} where
  toFun _ := ⟨⟩
  invFun _ := ⟨i, rfl⟩
  left_inv := by
    intro z
    apply Subtype.ext
    exact z.2.symm
  right_inv := by
    intro z
    rfl

theorem mckayWormaldDSwitchingOrderedPortPair_card (d : ℕ) :
    Fintype.card (mckayWormaldDSwitchingOrderedPortPair d) = d * (d - 1) := by
  have hneq (i : Fin d) :
      Fintype.card {j : Fin d // j ≠ i} = d - 1 := by
    have hcomp := Fintype.card_subtype_compl (fun j : Fin d => j = i)
    have heq : Fintype.card {j : Fin d // j = i} = 1 := by
      rw [Fintype.card_congr (mckayWormaldDSwitchingEqualPortEquiv i),
        Fintype.card_punit]
    simpa only [Fintype.card_fin, heq] using hcomp
  rw [Fintype.card_congr (mckayWormaldDSwitchingOrderedPortPairEquiv d),
    Fintype.card_sigma]
  simp only [hneq]
  simp

/-- A cell together with an ordered pair of distinct ports in it. -/
def mckayWormaldDSwitchingOrderedSameCellPair (n d : ℕ) :=
  Fin n × mckayWormaldDSwitchingOrderedPortPair d

noncomputable instance mckayWormaldDSwitchingOrderedSameCellPairFintype (n d : ℕ) :
    Fintype (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
  unfold mckayWormaldDSwitchingOrderedSameCellPair
  infer_instance

theorem mckayWormaldDSwitchingOrderedSameCellPair_card (n d : ℕ) :
    Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) =
      n * d * (d - 1) := by
  simp only [mckayWormaldDSwitchingOrderedSameCellPair, Fintype.card_prod,
    Fintype.card_fin]
  rw [mckayWormaldDSwitchingOrderedPortPair_card]
  ring

/-- The initial choices of a reverse `d`-switching: an ordered pair of distinct ports `p2, p3` in a
cell `B` and an ordered pair of distinct ports `p6, p7` in a cell `C`. There are
`(n d (d - 1))²` of them. -/
def mckayWormaldDSwitchingReverseInitialChoice (n d : ℕ) :=
  mckayWormaldDSwitchingOrderedSameCellPair n d ×
    mckayWormaldDSwitchingOrderedSameCellPair n d

noncomputable instance mckayWormaldDSwitchingReverseInitialChoiceFintype (n d : ℕ) :
    Fintype (mckayWormaldDSwitchingReverseInitialChoice n d) := by
  unfold mckayWormaldDSwitchingReverseInitialChoice
  infer_instance

theorem mckayWormaldDSwitchingReverseInitialChoice_card (n d : ℕ) :
    Fintype.card (mckayWormaldDSwitchingReverseInitialChoice n d) =
      (n * d * (d - 1)) ^ 2 := by
  simp only [mckayWormaldDSwitchingReverseInitialChoice, Fintype.card_prod]
  rw [mckayWormaldDSwitchingOrderedSameCellPair_card]
  simp [pow_two]

/-- The reverse label determined by an initial choice: `p2, p3` and `p6, p7` are the chosen ports,
and `p1, p4, p5, p8` are their partners in `q`. -/
noncomputable def mckayWormaldDSwitchingReverseLabelOfInitialChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) :
    mckayWormaldDSwitchingLabel n d :=
  { p1 := q.1 (z.1.1, z.1.2.1.1)
    p2 := (z.1.1, z.1.2.1.1)
    p3 := (z.1.1, z.1.2.1.2)
    p4 := q.1 (z.1.1, z.1.2.1.2)
    p5 := q.1 (z.2.1, z.2.2.1.1)
    p6 := (z.2.1, z.2.2.1.1)
    p7 := (z.2.1, z.2.2.1.2)
    p8 := q.1 (z.2.1, z.2.2.1.2) }

theorem mckayWormaldDSwitchingReverseLabelOfInitialChoice_injective
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Function.Injective (mckayWormaldDSwitchingReverseLabelOfInitialChoice q) := by
  intro x y h
  apply Prod.ext
  · apply Prod.ext
    · simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
        congrArg (fun z => z.p2.1) h
    · apply Subtype.ext
      apply Prod.ext
      · simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
          congrArg (fun z => z.p2.2) h
      · simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
          congrArg (fun z => z.p3.2) h
  · apply Prod.ext
    · simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
        congrArg (fun z => z.p6.1) h
    · apply Subtype.ext
      apply Prod.ext
      · simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
          congrArg (fun z => z.p6.2) h
      · simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
          congrArg (fun z => z.p7.2) h

/-- The initial choice `((B, p2, p3), (C, p6, p7))` of a valid reverse label. -/
noncomputable def mckayWormaldDSwitchingReverseInitialChoiceMap
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (z : {x : mckayWormaldDSwitchingLabel n d //
      mckayWormaldDSwitchingReversePredicate q x}) :
    mckayWormaldDSwitchingReverseInitialChoice n d :=
  ⟨⟨z.1.p2.1, ⟨(z.1.p2.2, z.1.p3.2), by
      intro h
      apply mckayWormaldDSwitchingPointMap_ne z.2.1
        (i := (1 : Fin 8)) (j := (2 : Fin 8)) (by decide)
      exact Prod.ext z.2.2.2.2.2.2.1 h⟩⟩,
    ⟨z.1.p6.1, ⟨(z.1.p6.2, z.1.p7.2), by
      intro h
      apply mckayWormaldDSwitchingPointMap_ne z.2.1
        (i := (5 : Fin 8)) (j := (6 : Fin 8)) (by decide)
      exact Prod.ext z.2.2.2.2.2.2.2.1 h⟩⟩⟩

lemma mckayWormaldDSwitchingReverseInitialChoiceMap_injective
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)} :
    Function.Injective (@mckayWormaldDSwitchingReverseInitialChoiceMap n d q) := by
  intro x y h
  have hp2 : x.1.p2 = y.1.p2 := by
    apply Prod.ext
    · have h' := congrArg
        (fun r : mckayWormaldDSwitchingReverseInitialChoice n d => r.1.1) h
      simpa [mckayWormaldDSwitchingReverseInitialChoiceMap] using h'
    · have h' := congrArg
        (fun r : mckayWormaldDSwitchingReverseInitialChoice n d =>
          r.1.2.1.1) h
      simpa [mckayWormaldDSwitchingReverseInitialChoiceMap] using h'
  have hp3 : x.1.p3 = y.1.p3 := by
    apply Prod.ext
    · calc
        x.1.p3.1 = x.1.p2.1 := x.2.2.2.2.2.2.1.symm
        _ = y.1.p2.1 := congrArg Prod.fst hp2
        _ = y.1.p3.1 := y.2.2.2.2.2.2.1
    · have h' := congrArg
        (fun r : mckayWormaldDSwitchingReverseInitialChoice n d =>
          r.1.2.1.2) h
      simpa [mckayWormaldDSwitchingReverseInitialChoiceMap] using h'
  have hp6 : x.1.p6 = y.1.p6 := by
    apply Prod.ext
    · have h' := congrArg
        (fun r : mckayWormaldDSwitchingReverseInitialChoice n d => r.2.1) h
      simpa [mckayWormaldDSwitchingReverseInitialChoiceMap] using h'
    · have h' := congrArg
        (fun r : mckayWormaldDSwitchingReverseInitialChoice n d =>
          r.2.2.1.1) h
      simpa [mckayWormaldDSwitchingReverseInitialChoiceMap] using h'
  have hp7 : x.1.p7 = y.1.p7 := by
    apply Prod.ext
    · calc
        x.1.p7.1 = x.1.p6.1 := x.2.2.2.2.2.2.2.1.symm
        _ = y.1.p6.1 := congrArg Prod.fst hp6
        _ = y.1.p7.1 := y.2.2.2.2.2.2.2.1
    · have h' := congrArg
        (fun r : mckayWormaldDSwitchingReverseInitialChoice n d =>
          r.2.2.1.2) h
      simpa [mckayWormaldDSwitchingReverseInitialChoiceMap] using h'
  have hp1 : x.1.p1 = y.1.p1 := by
    apply mckayWormaldPairing_injective q
    calc
      q.1 x.1.p1 = x.1.p2 := x.2.2.1
      _ = y.1.p2 := hp2
      _ = q.1 y.1.p1 := y.2.2.1.symm
  have hp4 : x.1.p4 = y.1.p4 := by
    calc
      x.1.p4 = q.1 x.1.p3 := x.2.2.2.1.symm
      _ = q.1 y.1.p3 := congrArg q.1 hp3
      _ = y.1.p4 := y.2.2.2.1
  have hp5 : x.1.p5 = y.1.p5 := by
    apply mckayWormaldPairing_injective q
    calc
      q.1 x.1.p5 = x.1.p6 := x.2.2.2.2.1
      _ = y.1.p6 := hp6
      _ = q.1 y.1.p5 := y.2.2.2.2.1.symm
  have hp8 : x.1.p8 = y.1.p8 := by
    calc
      x.1.p8 = q.1 x.1.p7 := x.2.2.2.2.2.1.symm
      _ = q.1 y.1.p7 := congrArg q.1 hp7
      _ = y.1.p8 := y.2.2.2.2.2.1
  cases x with
  | mk xv hx =>
    cases y with
    | mk yv hy =>
      cases xv with
      | mk xp1 xp2 xp3 xp4 xp5 xp6 xp7 xp8 =>
        cases yv with
        | mk yp1 yp2 yp3 yp4 yp5 yp6 yp7 yp8 =>
          simp_all

/-- The number of valid reverse `d`-switchings at `q` is at most the number of reverse initial
choices. -/
theorem mckayWormaldDSwitching_reverseLabelFiber_card_le_initialChoices
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)} :
    Fintype.card {x : mckayWormaldDSwitchingLabel n d //
      mckayWormaldDSwitchingReversePredicate q x} ≤
      Fintype.card (mckayWormaldDSwitchingReverseInitialChoice n d) :=
  Fintype.card_le_of_injective
    (mckayWormaldDSwitchingReverseInitialChoiceMap (q := q))
    (mckayWormaldDSwitchingReverseInitialChoiceMap_injective (q := q))

/-- A reverse initial choice is cell-bad if two of the six cells of `p1, p2, p4, p5, p6, p8`
coincide. -/
def mckayWormaldDSwitchingReverseCellBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) : Prop :=
  let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z
  x.p1.1 = x.p2.1 ∨
    x.p1.1 = x.p4.1 ∨
    x.p1.1 = x.p5.1 ∨
    x.p1.1 = x.p6.1 ∨
    x.p1.1 = x.p8.1 ∨
    x.p2.1 = x.p4.1 ∨
    x.p2.1 = x.p5.1 ∨
    x.p2.1 = x.p6.1 ∨
    x.p2.1 = x.p8.1 ∨
    x.p4.1 = x.p5.1 ∨
    x.p4.1 = x.p6.1 ∨
    x.p4.1 = x.p8.1 ∨
    x.p5.1 = x.p6.1 ∨
    x.p5.1 = x.p8.1 ∨
    x.p6.1 = x.p8.1

theorem mckayWormaldDSwitching_reverseInitialChoice_not_cellBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (hbad : ¬ mckayWormaldDSwitchingReverseCellBadChoice q z) :
    mckayWormaldDSwitchingSixCellsDistinct
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p3
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p7
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8 := by
  let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z
  change ¬(x.p1.1 = x.p2.1 ∨
    x.p1.1 = x.p4.1 ∨
    x.p1.1 = x.p5.1 ∨
    x.p1.1 = x.p6.1 ∨
    x.p1.1 = x.p8.1 ∨
    x.p2.1 = x.p4.1 ∨
    x.p2.1 = x.p5.1 ∨
    x.p2.1 = x.p6.1 ∨
    x.p2.1 = x.p8.1 ∨
    x.p4.1 = x.p5.1 ∨
    x.p4.1 = x.p6.1 ∨
    x.p4.1 = x.p8.1 ∨
    x.p5.1 = x.p6.1 ∨
    x.p5.1 = x.p8.1 ∨
    x.p6.1 = x.p8.1) at hbad
  push Not at hbad
  rcases hbad with ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15,
    h23, h24, h25, h34, h35, h45⟩
  change Function.Injective
    (![x.p1.1, x.p2.1, x.p4.1, x.p5.1, x.p6.1, x.p8.1] : Fin 6 → Fin n)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- A reverse initial choice is diagonal-bad if the cell `B` or the cell `C` carries a loop. -/
def mckayWormaldDSwitchingReverseDiagonalBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) : Prop :=
  pairingCellMultiplicity q z.1.1 z.1.1 ≠ 0 ∨
    pairingCellMultiplicity q z.2.1 z.2.1 ≠ 0

theorem mckayWormaldDSwitching_reverseInitialChoice_not_diagonalBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (hbad : ¬ mckayWormaldDSwitchingReverseDiagonalBadChoice q z) :
    (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 ≠
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1 ∧
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1 ≠
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1 := by
  let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z
  have hfirst : x.p1.1 ≠ x.p2.1 := by
    intro h
    apply hbad
    left
    change pairingCellMultiplicity q x.p2.1 x.p2.1 ≠ 0
    have hpos : 0 < pairingCellMultiplicity q x.p2.1 x.p2.1 := by
      change 0 < Fintype.card (pairingCellFiber q x.p2.1 x.p2.1)
      apply Fintype.card_pos_iff.mpr
      refine ⟨⟨x.p2.2, ?_⟩⟩
      simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using h
    exact Nat.ne_of_gt hpos
  have hsecond : x.p5.1 ≠ x.p6.1 := by
    intro h
    apply hbad
    right
    change pairingCellMultiplicity q x.p6.1 x.p6.1 ≠ 0
    have hpos : 0 < pairingCellMultiplicity q x.p6.1 x.p6.1 := by
      change 0 < Fintype.card (pairingCellFiber q x.p6.1 x.p6.1)
      apply Fintype.card_pos_iff.mpr
      refine ⟨⟨x.p6.2, ?_⟩⟩
      simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using h
    exact Nat.ne_of_gt hpos
  exact ⟨hfirst, hsecond⟩

/-- A reverse initial choice is double-bad if, with `A, D` the cells of `p1, p4`, one of the
following holds: `B ≠ A` and `A = D`; `B ≠ A` and `A–B` does not carry exactly one link; `B ≠ D`
and `B–D` does not carry exactly one link; or one of the same three conditions for `C` and the
cells `A', D'` of `p5, p8`. -/
def mckayWormaldDSwitchingReverseDoubleBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) : Prop :=
  let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z
  (x.p2.1 ≠ x.p1.1 ∧ x.p1.1 = x.p4.1) ∨
    (x.p2.1 ≠ x.p1.1 ∧ pairingCellMultiplicity q x.p1.1 x.p2.1 ≠ 1) ∨
    (x.p2.1 ≠ x.p4.1 ∧ pairingCellMultiplicity q x.p2.1 x.p4.1 ≠ 1) ∨
    (x.p6.1 ≠ x.p5.1 ∧ x.p5.1 = x.p8.1) ∨
    (x.p6.1 ≠ x.p5.1 ∧ pairingCellMultiplicity q x.p5.1 x.p6.1 ≠ 1) ∨
    (x.p6.1 ≠ x.p8.1 ∧ pairingCellMultiplicity q x.p6.1 x.p8.1 ≠ 1)

theorem mckayWormaldDSwitching_reverseInitialChoice_not_doubleBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (hdiag : ¬ mckayWormaldDSwitchingReverseDiagonalBadChoice q z)
    (hcell : ¬ mckayWormaldDSwitchingReverseCellBadChoice q z)
    (hbad : ¬ mckayWormaldDSwitchingReverseDoubleBadChoice q z) :
    let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z
    x.p1.1 ≠ x.p4.1 ∧
      pairingCellMultiplicity q x.p1.1 x.p2.1 = 1 ∧
      pairingCellMultiplicity q x.p2.1 x.p4.1 = 1 ∧
      x.p5.1 ≠ x.p8.1 ∧
      pairingCellMultiplicity q x.p5.1 x.p6.1 = 1 ∧
      pairingCellMultiplicity q x.p6.1 x.p8.1 = 1 := by
  let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z
  change ¬((x.p2.1 ≠ x.p1.1 ∧ x.p1.1 = x.p4.1) ∨
    (x.p2.1 ≠ x.p1.1 ∧ pairingCellMultiplicity q x.p1.1 x.p2.1 ≠ 1) ∨
    (x.p2.1 ≠ x.p4.1 ∧ pairingCellMultiplicity q x.p2.1 x.p4.1 ≠ 1) ∨
    (x.p6.1 ≠ x.p5.1 ∧ x.p5.1 = x.p8.1) ∨
    (x.p6.1 ≠ x.p5.1 ∧ pairingCellMultiplicity q x.p5.1 x.p6.1 ≠ 1) ∨
    (x.p6.1 ≠ x.p8.1 ∧ pairingCellMultiplicity q x.p6.1 x.p8.1 ≠ 1)) at hbad
  have hdiag' :=
    mckayWormaldDSwitching_reverseInitialChoice_not_diagonalBadChoice q z hdiag
  have hBA : x.p2.1 ≠ x.p1.1 := by
    simpa [x] using hdiag'.1.symm
  have hCA : x.p6.1 ≠ x.p5.1 := by
    simpa [x] using hdiag'.2.symm
  have hcell' :=
    mckayWormaldDSwitching_reverseInitialChoice_not_cellBadChoice q z hcell
  have hBD : x.p2.1 ≠ x.p4.1 := by
    simpa [x, mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcell' (i := (1 : Fin 6))
        (j := (2 : Fin 6)) (by decide))
  have hCD : x.p6.1 ≠ x.p8.1 := by
    simpa [x, mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcell' (i := (4 : Fin 6))
        (j := (5 : Fin 6)) (by decide))
  have hAD : x.p1.1 ≠ x.p4.1 := by
    intro h
    apply hbad
    exact Or.inl ⟨hBA, h⟩
  have hAB : pairingCellMultiplicity q x.p1.1 x.p2.1 = 1 := by
    by_contra h
    apply hbad
    exact Or.inr (Or.inl ⟨hBA, h⟩)
  have hBDm : pairingCellMultiplicity q x.p2.1 x.p4.1 = 1 := by
    by_contra h
    apply hbad
    exact Or.inr (Or.inr (Or.inl ⟨hBD, h⟩))
  have hAD' : x.p5.1 ≠ x.p8.1 := by
    intro h
    apply hbad
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hCA, h⟩)))
  have hA'C : pairingCellMultiplicity q x.p5.1 x.p6.1 = 1 := by
    by_contra h
    apply hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hCA, h⟩))))
  have hCDm : pairingCellMultiplicity q x.p6.1 x.p8.1 = 1 := by
    by_contra h
    apply hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hCD, h⟩))))
  exact ⟨hAD, hAB, hBDm, hAD', hA'C, hCDm⟩

/-- A reverse initial choice is new-edge-bad if one of the cell pairs `A–A'`, `B–C`, `D–D'` to be
created by the reverse switching already carries a link. -/
def mckayWormaldDSwitchingReverseNewEdgeBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) : Prop :=
  let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z
  pairingCellMultiplicity q x.p1.1 x.p5.1 ≠ 0 ∨
    pairingCellMultiplicity q x.p2.1 x.p6.1 ≠ 0 ∨
    pairingCellMultiplicity q x.p4.1 x.p8.1 ≠ 0

theorem mckayWormaldDSwitching_reverseInitialChoice_not_newEdgeBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (hbad : ¬ mckayWormaldDSwitchingReverseNewEdgeBadChoice q z) :
    let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z
    pairingCellMultiplicity q x.p1.1 x.p5.1 = 0 ∧
      pairingCellMultiplicity q x.p2.1 x.p6.1 = 0 ∧
      pairingCellMultiplicity q x.p4.1 x.p8.1 = 0 := by
  let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z
  change ¬(pairingCellMultiplicity q x.p1.1 x.p5.1 ≠ 0 ∨
    pairingCellMultiplicity q x.p2.1 x.p6.1 ≠ 0 ∨
    pairingCellMultiplicity q x.p4.1 x.p8.1 ≠ 0) at hbad
  have h15 : pairingCellMultiplicity q x.p1.1 x.p5.1 = 0 := by
    by_contra h
    apply hbad
    exact Or.inl h
  have h26 : pairingCellMultiplicity q x.p2.1 x.p6.1 = 0 := by
    by_contra h
    apply hbad
    exact Or.inr (Or.inl h)
  have h48 : pairingCellMultiplicity q x.p4.1 x.p8.1 = 0 := by
    by_contra h
    apply hbad
    exact Or.inr (Or.inr h)
  exact ⟨h15, h26, h48⟩

/-- A reverse initial choice is bad if it is diagonal-, cell-, double- or new-edge-bad. -/
def mckayWormaldDSwitchingReverseBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) : Prop :=
  mckayWormaldDSwitchingReverseDiagonalBadChoice q z ∨
    mckayWormaldDSwitchingReverseCellBadChoice q z ∨
    mckayWormaldDSwitchingReverseDoubleBadChoice q z ∨
    mckayWormaldDSwitchingReverseNewEdgeBadChoice q z

theorem mckayWormaldDSwitching_reverseInitialChoice_point_injective
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (hcells :
      mckayWormaldDSwitchingSixCellsDistinct
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p3
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p7
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8) :
    Function.Injective
      (mckayWormaldDSwitchingPointMap
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p3
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p7
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8) := by
  let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z
  let repIndex : Fin 8 → Fin 6 := ![0, 1, 1, 2, 3, 4, 4, 5]
  have hpointCell : ∀ i : Fin 8,
      (mckayWormaldDSwitchingPointMap x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 i).1 =
        mckayWormaldDSwitchingCellMap x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
          (repIndex i) := by
    intro i
    fin_cases i <;> rfl
  have h23 : x.p2 ≠ x.p3 := by
    intro h
    apply z.1.2.2
    simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
      congrArg Prod.snd h
  have h67 : x.p6 ≠ x.p7 := by
    intro h
    apply z.2.2.2
    simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
      congrArg Prod.snd h
  intro i j hpoints
  have hrepEq : repIndex i = repIndex j := by
    apply hcells
    calc
      mckayWormaldDSwitchingCellMap x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
          (repIndex i) =
          (mckayWormaldDSwitchingPointMap x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 i).1 :=
        (hpointCell i).symm
      _ = (mckayWormaldDSwitchingPointMap x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 j).1 :=
        congrArg Prod.fst (by simpa [x] using hpoints)
      _ = mckayWormaldDSwitchingCellMap x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
          (repIndex j) :=
        hpointCell j
  have hpoints' :
      mckayWormaldDSwitchingPointMap x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 i =
        mckayWormaldDSwitchingPointMap x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 j := by
    simpa [x] using hpoints
  fin_cases i <;> fin_cases j <;> simp_all [repIndex, mckayWormaldDSwitchingPointMap]

/-- The label built from a reverse initial choice that is not bad is a valid reverse `d`-switching.
-/
theorem mckayWormaldDSwitching_reverseInitialChoice_valid
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (hdiag : ¬ mckayWormaldDSwitchingReverseDiagonalBadChoice q z)
    (hcell : ¬ mckayWormaldDSwitchingReverseCellBadChoice q z)
    (hdouble : ¬ mckayWormaldDSwitchingReverseDoubleBadChoice q z)
    (hnew : ¬ mckayWormaldDSwitchingReverseNewEdgeBadChoice q z) :
    mckayWormaldDSwitchingReversePredicate q
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z) := by
  let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z
  have hcells :=
    mckayWormaldDSwitching_reverseInitialChoice_not_cellBadChoice q z hcell
  have hpoint' :=
    mckayWormaldDSwitching_reverseInitialChoice_point_injective q z hcells
  have hpoint : Function.Injective
      (mckayWormaldDSwitchingPointMap x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8) := by
    simpa [x] using hpoint'
  have hdouble' :=
    mckayWormaldDSwitching_reverseInitialChoice_not_doubleBadChoice q z hdiag hcell hdouble
  rcases hdouble' with ⟨hAD, hAB, hBD, hAD', hA'C, hCD⟩
  have hnew' :=
    mckayWormaldDSwitching_reverseInitialChoice_not_newEdgeBadChoice q z hnew
  rcases hnew' with ⟨h15, h26, h48⟩
  have hp1 : q.1 x.p1 = x.p2 := by
    simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
      q.property.1 x.p2
  have hp3 : q.1 x.p3 = x.p4 := by
    simp [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice]
  have hp5 : q.1 x.p5 = x.p6 := by
    have h := q.property.1 x.p6
    simp [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] at h
    exact h
  have hp7 : q.1 x.p7 = x.p8 := by
    simp [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice]
  change mckayWormaldDSwitchingReversePredicate q x
  exact ⟨hpoint, hp1, hp3, hp5, hp7, rfl, rfl, hcells,
    h15, h26, h48, hAB, hBD, hA'C, hCD⟩

theorem mckayWormaldDSwitching_reverseValidLabel_card_ge_exclusionComplement
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          ¬ mckayWormaldDSwitchingReverseBadChoice q z} ≤
      Fintype.card
        {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q x} := by
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        ¬ mckayWormaldDSwitchingReverseBadChoice q z} →
        {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q x} := fun z =>
    ⟨mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1, by
      have hdiag : ¬ mckayWormaldDSwitchingReverseDiagonalBadChoice q z.1 := by
        intro h
        exact z.2 (Or.inl h)
      have hcell : ¬ mckayWormaldDSwitchingReverseCellBadChoice q z.1 := by
        intro h
        exact z.2 (Or.inr (Or.inl h))
      have hdouble : ¬ mckayWormaldDSwitchingReverseDoubleBadChoice q z.1 := by
        intro h
        exact z.2 (Or.inr (Or.inr (Or.inl h)))
      have hnew : ¬ mckayWormaldDSwitchingReverseNewEdgeBadChoice q z.1 := by
        intro h
        exact z.2 (Or.inr (Or.inr (Or.inr h)))
      exact mckayWormaldDSwitching_reverseInitialChoice_valid q z.1
        hdiag hcell hdouble hnew⟩
  refine Fintype.card_le_of_injective f ?_
  intro x y h
  apply Subtype.ext
  apply mckayWormaldDSwitchingReverseLabelOfInitialChoice_injective q
  exact congrArg Subtype.val h

/-- The bad reverse initial choices number at most the sum of the four kinds of bad choices. -/
theorem mckayWormaldDSwitching_reverseBadChoice_card_le_sum
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseBadChoice q z} ≤
      Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseDiagonalBadChoice q z} +
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseCellBadChoice q z} +
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseDoubleBadChoice q z} +
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseNewEdgeBadChoice q z} := by
  let α := mckayWormaldDSwitchingReverseInitialChoice n d
  let D :=
    {z : α // mckayWormaldDSwitchingReverseDiagonalBadChoice q z}
  let C :=
    {z : α // mckayWormaldDSwitchingReverseCellBadChoice q z}
  let L :=
    {z : α // mckayWormaldDSwitchingReverseDoubleBadChoice q z}
  let E :=
    {z : α // mckayWormaldDSwitchingReverseNewEdgeBadChoice q z}
  let B := {z : α // mckayWormaldDSwitchingReverseBadChoice q z}
  let f : B → D ⊕ (C ⊕ (L ⊕ E)) := fun z =>
    if hdiag : mckayWormaldDSwitchingReverseDiagonalBadChoice q z.1 then
      Sum.inl ⟨z.1, hdiag⟩
    else if hcell : mckayWormaldDSwitchingReverseCellBadChoice q z.1 then
      Sum.inr (Sum.inl ⟨z.1, hcell⟩)
    else if hdouble : mckayWormaldDSwitchingReverseDoubleBadChoice q z.1 then
      Sum.inr (Sum.inr (Sum.inl ⟨z.1, hdouble⟩))
    else
      Sum.inr (Sum.inr (Sum.inr ⟨z.1, by
        rcases z.2 with hdiag' | hcell' | hdouble' | hnew'
        · exact False.elim (hdiag hdiag')
        · exact False.elim (hcell hcell')
        · exact False.elim (hdouble hdouble')
        · exact hnew'
      ⟩))
  let g : D ⊕ (C ⊕ (L ⊕ E)) → α := fun w =>
    match w with
    | Sum.inl z => z.1
    | Sum.inr (Sum.inl z) => z.1
    | Sum.inr (Sum.inr (Sum.inl z)) => z.1
    | Sum.inr (Sum.inr (Sum.inr z)) => z.1
  have hg (z : B) : g (f z) = z.1 := by
    dsimp [f, g]
    split_ifs <;> rfl
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    calc
      (x : α) = g (f x) := (hg x).symm
      _ = g (f y) := congrArg g hxy
      _ = (y : α) := hg y
  have hcard := Fintype.card_le_of_injective f hf
  simpa [α, B, D, C, L, E, Fintype.card_sum, Nat.add_assoc] using hcard

theorem mckayWormaldDSwitching_reverseValidLabel_card_ge_carrier_sub_badChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    (n * d * (d - 1)) ^ 2 -
        (Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseDiagonalBadChoice q z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseCellBadChoice q z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseDoubleBadChoice q z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseNewEdgeBadChoice q z}) ≤
      Fintype.card
        {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q x} := by
  let α := mckayWormaldDSwitchingReverseInitialChoice n d
  let B := {z : α // mckayWormaldDSwitchingReverseBadChoice q z}
  let G := {z : α // ¬ mckayWormaldDSwitchingReverseBadChoice q z}
  have hgood :
      Fintype.card G =
        (n * d * (d - 1)) ^ 2 - Fintype.card B := by
    have h := Fintype.card_subtype_compl
      (fun z : mckayWormaldDSwitchingReverseInitialChoice n d =>
        mckayWormaldDSwitchingReverseBadChoice q z)
    rw [mckayWormaldDSwitchingReverseInitialChoice_card] at h
    simpa [α, B, G] using h
  have hunion :
      Fintype.card B ≤
        Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseDiagonalBadChoice q z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseCellBadChoice q z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseDoubleBadChoice q z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseNewEdgeBadChoice q z} := by
    simpa [B] using mckayWormaldDSwitching_reverseBadChoice_card_le_sum q
  have hsub :
      (n * d * (d - 1)) ^ 2 -
          (Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseDiagonalBadChoice q z} +
            Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseCellBadChoice q z} +
            Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseDoubleBadChoice q z} +
            Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseNewEdgeBadChoice q z}) ≤
        Fintype.card G := by
    rw [hgood]
    exact Nat.sub_le_sub_left hunion _
  exact hsub.trans (by
    simpa [α, G] using
      mckayWormaldDSwitching_reverseValidLabel_card_ge_exclusionComplement q)

theorem mckayWormaldDSwitching_reverseBadChoice_card_diagonal_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseDiagonalBadChoice q z} ≤
      2 * Fintype.card (mckayWormaldLoopEndpointAll q) *
        Fintype.card (mckayWormaldDSwitchingOrderedPortPair d) *
        Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
  let α := mckayWormaldDSwitchingReverseInitialChoice n d
  let OP := mckayWormaldDSwitchingOrderedPortPair d
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let T := mckayWormaldLoopEndpointAll q × (OP × A)
  let B := {z : α // mckayWormaldDSwitchingReverseDiagonalBadChoice q z}
  let leftCell : α → Fin n := fun z => z.1.1
  let rightCell : α → Fin n := fun z => z.2.1
  let leftPair : α → OP := fun z => z.1.2
  let rightPair : α → OP := fun z => z.2.2
  have hleftfiber :
      ∀ z : {z : α //
          pairingCellMultiplicity q (leftCell z) (leftCell z) ≠ 0},
        Nonempty (pairingCellFiber q (leftCell z) (leftCell z)) := by
    intro z
    rw [← Fintype.card_pos_iff]
    exact Nat.pos_of_ne_zero (by
      simpa [pairingCellMultiplicity, leftCell] using z.2)
  have hrightfiber :
      ∀ z : {z : α //
          pairingCellMultiplicity q (rightCell z) (rightCell z) ≠ 0},
        Nonempty (pairingCellFiber q (rightCell z) (rightCell z)) := by
    intro z
    rw [← Fintype.card_pos_iff]
    exact Nat.pos_of_ne_zero (by
      simpa [pairingCellMultiplicity, rightCell] using z.2)
  let chooseLeft :
      ∀ (z : B)
        (h : pairingCellMultiplicity q (leftCell z.1) (leftCell z.1) ≠ 0),
        pairingCellFiber q (leftCell z.1) (leftCell z.1) :=
    fun z h => Classical.choice (hleftfiber ⟨z.1, h⟩)
  let chooseRight :
      ∀ (z : B)
        (h : pairingCellMultiplicity q (rightCell z.1) (rightCell z.1) ≠ 0),
        pairingCellFiber q (rightCell z.1) (rightCell z.1) :=
    fun z h => Classical.choice (hrightfiber ⟨z.1, h⟩)
  have hright_of_not_left :
      ∀ (z : B),
        ¬ pairingCellMultiplicity q (leftCell z.1) (leftCell z.1) ≠ 0 →
          pairingCellMultiplicity q (rightCell z.1) (rightCell z.1) ≠ 0 := by
    intro z hleft
    have hbad :
        pairingCellMultiplicity q (leftCell z.1) (leftCell z.1) ≠ 0 ∨
          pairingCellMultiplicity q (rightCell z.1) (rightCell z.1) ≠ 0 := by
      simpa [B, leftCell, rightCell,
        mckayWormaldDSwitchingReverseDiagonalBadChoice] using z.2
    rcases hbad with h | h
    · exact False.elim (hleft h)
    · exact h
  let f : B → Bool × T := fun z =>
    if hleft : pairingCellMultiplicity q (leftCell z.1) (leftCell z.1) ≠ 0 then
      (true,
        (⟨(leftCell z.1, (chooseLeft z hleft).1), by
          change (q.1 (leftCell z.1, (chooseLeft z hleft).1)).1 =
            leftCell z.1
          exact (chooseLeft z hleft).2⟩,
          (leftPair z.1, z.1.2)))
    else
      (false,
        (⟨(rightCell z.1,
            (chooseRight z (hright_of_not_left z hleft)).1), by
          change (q.1 (rightCell z.1,
            (chooseRight z (hright_of_not_left z hleft)).1)).1 =
              rightCell z.1
          exact (chooseRight z (hright_of_not_left z hleft)).2⟩,
          (rightPair z.1, z.1.1)))
  have hf : Function.Injective f := by
    intro x y hxy
    by_cases hx : pairingCellMultiplicity q (leftCell x.1) (leftCell x.1) ≠ 0
    · by_cases hy : pairingCellMultiplicity q (leftCell y.1) (leftCell y.1) ≠ 0
      · apply Subtype.ext
        have hp := congrArg Prod.snd hxy
        dsimp [f] at hp
        rw [dite_eq_left hx, dite_eq_left hy] at hp
        have hcell : leftCell x.1 = leftCell y.1 :=
          congrArg (fun r : T => r.1.1.1) hp
        have hports : leftPair x.1 = leftPair y.1 :=
          congrArg (fun r : T => r.2.1) hp
        have hsecond : x.1.2 = y.1.2 :=
          congrArg (fun r : T => r.2.2) hp
        have hfirst : x.1.1 = y.1.1 := by
          exact Prod.ext hcell hports
        exact Prod.ext hfirst hsecond
      · have htag := congrArg Prod.fst hxy
        dsimp [f] at htag
        rw [dite_eq_left hx, dite_eq_right hy] at htag
        cases htag
    · by_cases hy : pairingCellMultiplicity q (leftCell y.1) (leftCell y.1) ≠ 0
      · have htag := congrArg Prod.fst hxy
        dsimp [f] at htag
        rw [dite_eq_right hx, dite_eq_left hy] at htag
        cases htag
      · apply Subtype.ext
        have hp := congrArg Prod.snd hxy
        dsimp [f] at hp
        rw [dite_eq_right hx, dite_eq_right hy] at hp
        have hcell : rightCell x.1 = rightCell y.1 :=
          congrArg (fun r : T => r.1.1.1) hp
        have hports : rightPair x.1 = rightPair y.1 :=
          congrArg (fun r : T => r.2.1) hp
        have hfirst : x.1.1 = y.1.1 :=
          congrArg (fun r : T => r.2.2) hp
        have hsecond : x.1.2 = y.1.2 := by
          exact Prod.ext hcell hports
        exact Prod.ext hfirst hsecond
  have hcard := Fintype.card_le_of_injective f hf
  change Fintype.card B ≤
    2 * Fintype.card (mckayWormaldLoopEndpointAll q) *
      Fintype.card (mckayWormaldDSwitchingOrderedPortPair d) *
      Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d)
  calc
    Fintype.card B ≤ Fintype.card (Bool × T) := hcard
    _ = 2 * Fintype.card (mckayWormaldLoopEndpointAll q) *
        Fintype.card (mckayWormaldDSwitchingOrderedPortPair d) *
        Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
      simp only [Fintype.card_prod, Fintype.card_bool, T, OP, A]
      ring

theorem mckayWormaldDSwitching_reverseCellBadChoice_selectedCell_le
    {n d : ℕ} :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          z.1.1 = z.2.1} ≤
      Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) *
        Fintype.card (mckayWormaldDSwitchingOrderedPortPair d) := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let OP := mckayWormaldDSwitchingOrderedPortPair d
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        z.1.1 = z.2.1} → A × OP :=
    fun z => (z.1.1, z.1.2.2)
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hfirst : x.1.1 = y.1.1 :=
      congrArg (fun z : A × OP => z.1) h
    have hports : x.1.2.2 = y.1.2.2 :=
      congrArg (fun z : A × OP => z.2) h
    have hcell : x.1.2.1 = y.1.2.1 := by
      calc
        x.1.2.1 = x.1.1.1 := x.2.symm
        _ = y.1.1.1 := congrArg (fun z : A => z.1) hfirst
        _ = y.1.2.1 := y.2
    apply Subtype.ext
    apply Prod.ext
    · exact hfirst
    · exact Prod.ext hcell hports
  exact (Fintype.card_le_of_injective f hf).trans_eq (by
    simp [A, OP])

theorem mckayWormaldDSwitching_reverseCellBadChoice_crossSelectedCell_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1 =
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1} ≤
      Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) * d ^ 2 := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1 =
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1} →
        A × (Fin d × Fin d) :=
    fun z =>
      (z.1.1,
        ((q.1 (z.1.2.1, z.1.2.2.1.1)).2, z.1.2.2.1.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpair : x.1.1 = y.1.1 :=
      congrArg (fun z : A × (Fin d × Fin d) => z.1) h
    have hmatePort :
        (q.1 (x.1.2.1, x.1.2.2.1.1)).2 =
          (q.1 (y.1.2.1, y.1.2.2.1.1)).2 :=
      congrArg (fun z : A × (Fin d × Fin d) => z.2.1) h
    have hlast :
        x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg (fun z : A × (Fin d × Fin d) => z.2.2) h
    have hxcell :
        x.1.1.1 =
          (q.1 (x.1.2.1, x.1.2.2.1.1)).1 := by
      simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using x.2
    have hycell :
        y.1.1.1 =
          (q.1 (y.1.2.1, y.1.2.2.1.1)).1 := by
      simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using y.2
    have hfirstCell : x.1.1.1 = y.1.1.1 :=
      congrArg (fun z : A => z.1) hpair
    have hmateCell :
        (q.1 (x.1.2.1, x.1.2.2.1.1)).1 =
          (q.1 (y.1.2.1, y.1.2.2.1.1)).1 := by
      calc
        (q.1 (x.1.2.1, x.1.2.2.1.1)).1 = x.1.1.1 := hxcell.symm
        _ = y.1.1.1 := hfirstCell
        _ = (q.1 (y.1.2.1, y.1.2.2.1.1)).1 := hycell
    have hmate :
        q.1 (x.1.2.1, x.1.2.2.1.1) =
          q.1 (y.1.2.1, y.1.2.2.1.1) :=
      Prod.ext hmateCell hmatePort
    have hselected :
        (x.1.2.1, x.1.2.2.1.1) =
          (y.1.2.1, y.1.2.2.1.1) := by
      calc
        (x.1.2.1, x.1.2.2.1.1) =
            q.1 (q.1 (x.1.2.1, x.1.2.2.1.1)) :=
          (q.property.1 _).symm
        _ = q.1 (q.1 (y.1.2.1, y.1.2.2.1.1)) :=
          congrArg q.1 hmate
        _ = (y.1.2.1, y.1.2.2.1.1) :=
          q.property.1 _
    have hcell : x.1.2.1 = y.1.2.1 :=
      congrArg (fun r : Fin n × Fin d => r.1) hselected
    have hport : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg (fun r : Fin n × Fin d => r.2) hselected
    have hpair' : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hport hlast
    have hsecond : x.1.2 = y.1.2 :=
      Prod.ext hcell hpair'
    apply Subtype.ext
    exact Prod.ext hpair hsecond
  change Fintype.card _ ≤ Fintype.card A * d ^ 2
  calc
    Fintype.card _ ≤ Fintype.card (A × (Fin d × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card A * d ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_reverseCellBadChoice_mateSelectedCell_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 =
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1} ≤
      Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) * d ^ 2 := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 =
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1} →
        A × (Fin d × Fin d) :=
    fun z =>
      (z.1.1, (z.1.2.2.1.1, z.1.2.2.1.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpair : x.1.1 = y.1.1 :=
      congrArg (fun z : A × (Fin d × Fin d) => z.1) h
    have hfirstPort : x.1.1.2.1.1 = y.1.1.2.1.1 :=
      congrArg (fun z : A => z.2.1.1) hpair
    have hsecondPort :
        x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg (fun z : A × (Fin d × Fin d) => z.2.1) h
    have hlast :
        x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg (fun z : A × (Fin d × Fin d) => z.2.2) h
    have hxcell :
        (q.1 (x.1.1.1, x.1.1.2.1.1)).1 = x.1.2.1 := by
      simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using x.2
    have hycell :
        (q.1 (y.1.1.1, y.1.1.2.1.1)).1 = y.1.2.1 := by
      simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using y.2
    have hcellFirst : x.1.1.1 = y.1.1.1 :=
      congrArg (fun z : A => z.1) hpair
    have hpoint :
        (x.1.1.1, x.1.1.2.1.1) =
          (y.1.1.1, y.1.1.2.1.1) :=
      Prod.ext hcellFirst hfirstPort
    have hmate :
        q.1 (x.1.1.1, x.1.1.2.1.1) =
          q.1 (y.1.1.1, y.1.1.2.1.1) :=
      congrArg q.1 hpoint
    have hsecondCell : x.1.2.1 = y.1.2.1 := by
      calc
        x.1.2.1 = (q.1 (x.1.1.1, x.1.1.2.1.1)).1 := hxcell.symm
        _ = (q.1 (y.1.1.1, y.1.1.2.1.1)).1 :=
          congrArg (fun z : Fin n × Fin d => z.1) hmate
        _ = y.1.2.1 := hycell
    have hsecondPair : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hsecondPort hlast
    have hsecond : x.1.2 = y.1.2 :=
      Prod.ext hsecondCell hsecondPair
    apply Subtype.ext
    exact Prod.ext hpair hsecond
  change Fintype.card _ ≤ Fintype.card A * d ^ 2
  calc
    Fintype.card _ ≤ Fintype.card (A × (Fin d × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card A * d ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_reverseCellBadChoice_sameSideLoop_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1 =
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1} ≤
      Fintype.card (mckayWormaldLoopEndpointAll q) * d *
        Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let LE := mckayWormaldLoopEndpointAll q
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1 =
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1} →
        LE × (Fin d × A) :=
    fun z =>
      (⟨(z.1.1.1, z.1.1.2.1.2), by
        simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.symm⟩,
        (z.1.1.2.1.1, z.1.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hlooppoint :
        ((x.1.1.1, x.1.1.2.1.2) : Fin n × Fin d) =
          (y.1.1.1, y.1.1.2.1.2) :=
      congrArg
        (fun z : LE × (Fin d × A) => (z.1.1 : Fin n × Fin d)) h
    have hfirstPort :
        x.1.1.2.1.1 = y.1.1.2.1.1 :=
      congrArg (fun z : LE × (Fin d × A) => z.2.1) h
    have hsecond : x.1.2 = y.1.2 :=
      congrArg (fun z : LE × (Fin d × A) => z.2.2) h
    have hfirstCell : x.1.1.1 = y.1.1.1 :=
      congrArg (fun z : Fin n × Fin d => z.1) hlooppoint
    have hlastPort : x.1.1.2.1.2 = y.1.1.2.1.2 :=
      congrArg (fun z : Fin n × Fin d => z.2) hlooppoint
    have hfirstPair : x.1.1 = y.1.1 := by
      apply Prod.ext
      · exact hfirstCell
      · apply Subtype.ext
        exact Prod.ext hfirstPort hlastPort
    apply Subtype.ext
    exact Prod.ext hfirstPair hsecond
  change Fintype.card _ ≤ Fintype.card LE * d *
    Fintype.card A
  calc
    Fintype.card _ ≤ Fintype.card (LE × (Fin d × A)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card LE * d * Fintype.card A := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_reverseCellBadChoice_secondSideLoop_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1 =
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1} ≤
      Fintype.card (mckayWormaldLoopEndpointAll q) * d *
        Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let LE := mckayWormaldLoopEndpointAll q
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1 =
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1} →
        LE × (Fin d × A) :=
    fun z =>
      (⟨(z.1.2.1, z.1.2.2.1.1), by
        simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2⟩,
        (z.1.2.2.1.2, z.1.1))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hlooppoint :
        ((x.1.2.1, x.1.2.2.1.1) : Fin n × Fin d) =
          (y.1.2.1, y.1.2.2.1.1) :=
      congrArg
        (fun z : LE × (Fin d × A) => (z.1.1 : Fin n × Fin d)) h
    have hlast :
        x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg (fun z : LE × (Fin d × A) => z.2.1) h
    have hfirst : x.1.1 = y.1.1 :=
      congrArg (fun z : LE × (Fin d × A) => z.2.2) h
    have hcell : x.1.2.1 = y.1.2.1 :=
      congrArg (fun z : Fin n × Fin d => z.1) hlooppoint
    have hport : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg (fun z : Fin n × Fin d => z.2) hlooppoint
    have hpair : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hport hlast
    have hsecond : x.1.2 = y.1.2 :=
      Prod.ext hcell hpair
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  change Fintype.card _ ≤ Fintype.card LE * d *
    Fintype.card A
  calc
    Fintype.card _ ≤ Fintype.card (LE × (Fin d × A)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card LE * d * Fintype.card A := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_reverseCellBadChoice_firstSideLoop_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 =
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1} ≤
      Fintype.card (mckayWormaldLoopEndpointAll q) * d *
        Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let LE := mckayWormaldLoopEndpointAll q
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 =
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1} →
        LE × (Fin d × A) :=
    fun z =>
      (⟨(z.1.1.1, z.1.1.2.1.1), by
        simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2⟩,
        (z.1.1.2.1.2, z.1.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hlooppoint :
        ((x.1.1.1, x.1.1.2.1.1) : Fin n × Fin d) =
          (y.1.1.1, y.1.1.2.1.1) :=
      congrArg
        (fun z : LE × (Fin d × A) => (z.1.1 : Fin n × Fin d)) h
    have hlast :
        x.1.1.2.1.2 = y.1.1.2.1.2 :=
      congrArg (fun z : LE × (Fin d × A) => z.2.1) h
    have hsecond : x.1.2 = y.1.2 :=
      congrArg (fun z : LE × (Fin d × A) => z.2.2) h
    have hcell : x.1.1.1 = y.1.1.1 :=
      congrArg (fun z : Fin n × Fin d => z.1) hlooppoint
    have hport : x.1.1.2.1.1 = y.1.1.2.1.1 :=
      congrArg (fun z : Fin n × Fin d => z.2) hlooppoint
    have hpair : x.1.1.2 = y.1.1.2 := by
      apply Subtype.ext
      exact Prod.ext hport hlast
    have hfirst : x.1.1 = y.1.1 :=
      Prod.ext hcell hpair
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  change Fintype.card _ ≤ Fintype.card LE * d *
    Fintype.card A
  calc
    Fintype.card _ ≤ Fintype.card (LE × (Fin d × A)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card LE * d * Fintype.card A := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_reverseCellBadChoice_secondSideTerminalLoop_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1 =
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1} ≤
      Fintype.card (mckayWormaldLoopEndpointAll q) * d *
        Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let LE := mckayWormaldLoopEndpointAll q
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1 =
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1} →
        LE × (Fin d × A) :=
    fun z =>
      (⟨(z.1.2.1, z.1.2.2.1.2), by
        simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.symm⟩,
        (z.1.2.2.1.1, z.1.1))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hlooppoint :
        ((x.1.2.1, x.1.2.2.1.2) : Fin n × Fin d) =
          (y.1.2.1, y.1.2.2.1.2) :=
      congrArg
        (fun z : LE × (Fin d × A) => (z.1.1 : Fin n × Fin d)) h
    have hfirstPort :
        x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg (fun z : LE × (Fin d × A) => z.2.1) h
    have hfirst : x.1.1 = y.1.1 :=
      congrArg (fun z : LE × (Fin d × A) => z.2.2) h
    have hcell : x.1.2.1 = y.1.2.1 :=
      congrArg (fun z : Fin n × Fin d => z.1) hlooppoint
    have hlastPort : x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg (fun z : Fin n × Fin d => z.2) hlooppoint
    have hpair : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hfirstPort hlastPort
    have hsecond : x.1.2 = y.1.2 :=
      Prod.ext hcell hpair
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  change Fintype.card _ ≤ Fintype.card LE * d *
    Fintype.card A
  calc
    Fintype.card _ ≤ Fintype.card (LE × (Fin d × A)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card LE * d * Fintype.card A := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_reverseCellBadChoice_secondMateSelectedCell_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1 =
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1} ≤
      Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) * d ^ 2 := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1 =
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1} →
        A × (Fin d × Fin d) :=
    fun z =>
      (z.1.1, (z.1.2.2.1.1, z.1.2.2.1.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpair : x.1.1 = y.1.1 :=
      congrArg (fun z : A × (Fin d × Fin d) => z.1) h
    have hfirstCell : x.1.1.1 = y.1.1.1 :=
      congrArg (fun z : A => z.1) hpair
    have hfirstPort :
        x.1.1.2.1.2 = y.1.1.2.1.2 :=
      congrArg (fun z : A => z.2.1.2) hpair
    have hsecondPort :
        x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg (fun z : A × (Fin d × Fin d) => z.2.1) h
    have hlast :
        x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg (fun z : A × (Fin d × Fin d) => z.2.2) h
    have hxcell :
        (q.1 (x.1.1.1, x.1.1.2.1.2)).1 = x.1.2.1 := by
      simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using x.2
    have hycell :
        (q.1 (y.1.1.1, y.1.1.2.1.2)).1 = y.1.2.1 := by
      simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using y.2
    have hpoint :
        (x.1.1.1, x.1.1.2.1.2) =
          (y.1.1.1, y.1.1.2.1.2) :=
      Prod.ext hfirstCell hfirstPort
    have hmate :
        q.1 (x.1.1.1, x.1.1.2.1.2) =
          q.1 (y.1.1.1, y.1.1.2.1.2) :=
      congrArg q.1 hpoint
    have hsecondCell : x.1.2.1 = y.1.2.1 := by
      calc
        x.1.2.1 = (q.1 (x.1.1.1, x.1.1.2.1.2)).1 := hxcell.symm
        _ = (q.1 (y.1.1.1, y.1.1.2.1.2)).1 :=
          congrArg (fun z : Fin n × Fin d => z.1) hmate
        _ = y.1.2.1 := hycell
    have hsecondPair : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hsecondPort hlast
    have hsecond : x.1.2 = y.1.2 :=
      Prod.ext hsecondCell hsecondPair
    apply Subtype.ext
    exact Prod.ext hpair hsecond
  change Fintype.card _ ≤ Fintype.card A * d ^ 2
  calc
    Fintype.card _ ≤ Fintype.card (A × (Fin d × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card A * d ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_reverseCellBadChoice_crossMate_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 =
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1} ≤
      Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) * d ^ 2 := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 =
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1} →
        A × (Fin d × Fin d) :=
    fun z =>
      (z.1.1,
        ((q.1 (z.1.2.1, z.1.2.2.1.1)).2, z.1.2.2.1.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpair : x.1.1 = y.1.1 :=
      congrArg (fun z : A × (Fin d × Fin d) => z.1) h
    have hmatePort :
        (q.1 (x.1.2.1, x.1.2.2.1.1)).2 =
          (q.1 (y.1.2.1, y.1.2.2.1.1)).2 :=
      congrArg (fun z : A × (Fin d × Fin d) => z.2.1) h
    have hlast :
        x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg (fun z : A × (Fin d × Fin d) => z.2.2) h
    have hfirstCell : x.1.1.1 = y.1.1.1 :=
      congrArg (fun z : A => z.1) hpair
    have hfirstPort : x.1.1.2.1.1 = y.1.1.2.1.1 :=
      congrArg (fun z : A => z.2.1.1) hpair
    have hfirst :
        (x.1.1.1, x.1.1.2.1.1) =
          (y.1.1.1, y.1.1.2.1.1) :=
      Prod.ext hfirstCell hfirstPort
    have hfirstMate :
        q.1 (x.1.1.1, x.1.1.2.1.1) =
          q.1 (y.1.1.1, y.1.1.2.1.1) :=
      congrArg q.1 hfirst
    have hxcell :
        (q.1 (x.1.1.1, x.1.1.2.1.1)).1 =
          (q.1 (x.1.2.1, x.1.2.2.1.1)).1 := by
      simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using x.2
    have hycell :
        (q.1 (y.1.1.1, y.1.1.2.1.1)).1 =
          (q.1 (y.1.2.1, y.1.2.2.1.1)).1 := by
      simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using y.2
    have hsecondMateCell :
        (q.1 (x.1.2.1, x.1.2.2.1.1)).1 =
          (q.1 (y.1.2.1, y.1.2.2.1.1)).1 := by
      calc
        (q.1 (x.1.2.1, x.1.2.2.1.1)).1 =
            (q.1 (x.1.1.1, x.1.1.2.1.1)).1 := hxcell.symm
        _ = (q.1 (y.1.1.1, y.1.1.2.1.1)).1 :=
          congrArg (fun z : Fin n × Fin d => z.1) hfirstMate
        _ = (q.1 (y.1.2.1, y.1.2.2.1.1)).1 := hycell
    have hsecondMate :
        q.1 (x.1.2.1, x.1.2.2.1.1) =
          q.1 (y.1.2.1, y.1.2.2.1.1) :=
      Prod.ext hsecondMateCell hmatePort
    have hselected :
        (x.1.2.1, x.1.2.2.1.1) =
          (y.1.2.1, y.1.2.2.1.1) := by
      calc
        (x.1.2.1, x.1.2.2.1.1) =
            q.1 (q.1 (x.1.2.1, x.1.2.2.1.1)) :=
          (q.property.1 _).symm
        _ = q.1 (q.1 (y.1.2.1, y.1.2.2.1.1)) :=
          congrArg q.1 hsecondMate
        _ = (y.1.2.1, y.1.2.2.1.1) :=
          q.property.1 _
    have hcell : x.1.2.1 = y.1.2.1 :=
      congrArg (fun r : Fin n × Fin d => r.1) hselected
    have hport : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg (fun r : Fin n × Fin d => r.2) hselected
    have hpair' : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hport hlast
    have hsecond : x.1.2 = y.1.2 :=
      Prod.ext hcell hpair'
    apply Subtype.ext
    exact Prod.ext hpair hsecond
  change Fintype.card _ ≤ Fintype.card A * d ^ 2
  calc
    Fintype.card _ ≤ Fintype.card (A × (Fin d × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card A * d ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_reverseCellBadChoice_selectedTerminalMate_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1 =
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1} ≤
      Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) * d ^ 2 := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1 =
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1} →
        A × (Fin d × Fin d) :=
    fun z =>
      (z.1.1,
        (z.1.2.2.1.1, (q.1 (z.1.2.1, z.1.2.2.1.2)).2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpair : x.1.1 = y.1.1 :=
      congrArg (fun z : A × (Fin d × Fin d) => z.1) h
    have hfirstPort :
        x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg (fun z : A × (Fin d × Fin d) => z.2.1) h
    have hmatePort :
        (q.1 (x.1.2.1, x.1.2.2.1.2)).2 =
          (q.1 (y.1.2.1, y.1.2.2.1.2)).2 :=
      congrArg (fun z : A × (Fin d × Fin d) => z.2.2) h
    have hfirstCell : x.1.1.1 = y.1.1.1 :=
      congrArg (fun z : A => z.1) hpair
    have hxcell :
        x.1.1.1 =
          (q.1 (x.1.2.1, x.1.2.2.1.2)).1 := by
      simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using x.2
    have hycell :
        y.1.1.1 =
          (q.1 (y.1.2.1, y.1.2.2.1.2)).1 := by
      simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using y.2
    have hmateCell :
        (q.1 (x.1.2.1, x.1.2.2.1.2)).1 =
          (q.1 (y.1.2.1, y.1.2.2.1.2)).1 := by
      calc
        (q.1 (x.1.2.1, x.1.2.2.1.2)).1 = x.1.1.1 := hxcell.symm
        _ = y.1.1.1 := hfirstCell
        _ = (q.1 (y.1.2.1, y.1.2.2.1.2)).1 := hycell
    have hmate :
        q.1 (x.1.2.1, x.1.2.2.1.2) =
          q.1 (y.1.2.1, y.1.2.2.1.2) :=
      Prod.ext hmateCell hmatePort
    have hselected :
        (x.1.2.1, x.1.2.2.1.2) =
          (y.1.2.1, y.1.2.2.1.2) := by
      calc
        (x.1.2.1, x.1.2.2.1.2) =
            q.1 (q.1 (x.1.2.1, x.1.2.2.1.2)) :=
          (q.property.1 _).symm
        _ = q.1 (q.1 (y.1.2.1, y.1.2.2.1.2)) :=
          congrArg q.1 hmate
        _ = (y.1.2.1, y.1.2.2.1.2) :=
          q.property.1 _
    have hcell : x.1.2.1 = y.1.2.1 :=
      congrArg (fun r : Fin n × Fin d => r.1) hselected
    have hlast : x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg (fun r : Fin n × Fin d => r.2) hselected
    have hpair' : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hfirstPort hlast
    have hsecond : x.1.2 = y.1.2 :=
      Prod.ext hcell hpair'
    apply Subtype.ext
    exact Prod.ext hpair hsecond
  change Fintype.card _ ≤ Fintype.card A * d ^ 2
  calc
    Fintype.card _ ≤ Fintype.card (A × (Fin d × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card A * d ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_reverseCellBadChoice_secondCrossMate_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1 =
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1} ≤
      Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) * d ^ 2 := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1 =
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1} →
        A × (Fin d × Fin d) :=
    fun z =>
      (z.1.1,
        ((q.1 (z.1.2.1, z.1.2.2.1.1)).2, z.1.2.2.1.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpair : x.1.1 = y.1.1 :=
      congrArg (fun z : A × (Fin d × Fin d) => z.1) h
    have hmatePort :
        (q.1 (x.1.2.1, x.1.2.2.1.1)).2 =
          (q.1 (y.1.2.1, y.1.2.2.1.1)).2 :=
      congrArg (fun z : A × (Fin d × Fin d) => z.2.1) h
    have hlast :
        x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg (fun z : A × (Fin d × Fin d) => z.2.2) h
    have hfirstCell : x.1.1.1 = y.1.1.1 :=
      congrArg (fun z : A => z.1) hpair
    have hfirstPort : x.1.1.2.1.2 = y.1.1.2.1.2 :=
      congrArg (fun z : A => z.2.1.2) hpair
    have hfirst :
        (x.1.1.1, x.1.1.2.1.2) =
          (y.1.1.1, y.1.1.2.1.2) :=
      Prod.ext hfirstCell hfirstPort
    have hfirstMate :
        q.1 (x.1.1.1, x.1.1.2.1.2) =
          q.1 (y.1.1.1, y.1.1.2.1.2) :=
      congrArg q.1 hfirst
    have hxcell :
        (q.1 (x.1.1.1, x.1.1.2.1.2)).1 =
          (q.1 (x.1.2.1, x.1.2.2.1.1)).1 := by
      simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using x.2
    have hycell :
        (q.1 (y.1.1.1, y.1.1.2.1.2)).1 =
          (q.1 (y.1.2.1, y.1.2.2.1.1)).1 := by
      simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using y.2
    have hsecondMateCell :
        (q.1 (x.1.2.1, x.1.2.2.1.1)).1 =
          (q.1 (y.1.2.1, y.1.2.2.1.1)).1 := by
      calc
        (q.1 (x.1.2.1, x.1.2.2.1.1)).1 =
            (q.1 (x.1.1.1, x.1.1.2.1.2)).1 := hxcell.symm
        _ = (q.1 (y.1.1.1, y.1.1.2.1.2)).1 :=
          congrArg (fun z : Fin n × Fin d => z.1) hfirstMate
        _ = (q.1 (y.1.2.1, y.1.2.2.1.1)).1 := hycell
    have hsecondMate :
        q.1 (x.1.2.1, x.1.2.2.1.1) =
          q.1 (y.1.2.1, y.1.2.2.1.1) :=
      Prod.ext hsecondMateCell hmatePort
    have hselected :
        (x.1.2.1, x.1.2.2.1.1) =
          (y.1.2.1, y.1.2.2.1.1) := by
      calc
        (x.1.2.1, x.1.2.2.1.1) =
            q.1 (q.1 (x.1.2.1, x.1.2.2.1.1)) :=
          (q.property.1 _).symm
        _ = q.1 (q.1 (y.1.2.1, y.1.2.2.1.1)) :=
          congrArg q.1 hsecondMate
        _ = (y.1.2.1, y.1.2.2.1.1) :=
          q.property.1 _
    have hcell : x.1.2.1 = y.1.2.1 :=
      congrArg (fun r : Fin n × Fin d => r.1) hselected
    have hport : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg (fun r : Fin n × Fin d => r.2) hselected
    have hpair' : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hport hlast
    have hsecond : x.1.2 = y.1.2 :=
      Prod.ext hcell hpair'
    apply Subtype.ext
    exact Prod.ext hpair hsecond
  change Fintype.card _ ≤ Fintype.card A * d ^ 2
  calc
    Fintype.card _ ≤ Fintype.card (A × (Fin d × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card A * d ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_reverseCellBadChoice_crossTerminalMate_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 =
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1} ≤
      Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) * d ^ 2 := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 =
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1} →
        A × (Fin d × Fin d) :=
    fun z =>
      (z.1.1,
        (z.1.2.2.1.1, (q.1 (z.1.2.1, z.1.2.2.1.2)).2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpair : x.1.1 = y.1.1 :=
      congrArg (fun z : A × (Fin d × Fin d) => z.1) h
    have hfirstPort :
        x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg (fun z : A × (Fin d × Fin d) => z.2.1) h
    have hmatePort :
        (q.1 (x.1.2.1, x.1.2.2.1.2)).2 =
          (q.1 (y.1.2.1, y.1.2.2.1.2)).2 :=
      congrArg (fun z : A × (Fin d × Fin d) => z.2.2) h
    have hfirstCell : x.1.1.1 = y.1.1.1 :=
      congrArg (fun z : A => z.1) hpair
    have hfirstPointPort : x.1.1.2.1.1 = y.1.1.2.1.1 :=
      congrArg (fun z : A => z.2.1.1) hpair
    have hfirstPoint :
        (x.1.1.1, x.1.1.2.1.1) =
          (y.1.1.1, y.1.1.2.1.1) :=
      Prod.ext hfirstCell hfirstPointPort
    have hfirstMate :
        q.1 (x.1.1.1, x.1.1.2.1.1) =
          q.1 (y.1.1.1, y.1.1.2.1.1) :=
      congrArg q.1 hfirstPoint
    have hxcell :
        (q.1 (x.1.1.1, x.1.1.2.1.1)).1 =
          (q.1 (x.1.2.1, x.1.2.2.1.2)).1 := by
      simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using x.2
    have hycell :
        (q.1 (y.1.1.1, y.1.1.2.1.1)).1 =
          (q.1 (y.1.2.1, y.1.2.2.1.2)).1 := by
      simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using y.2
    have hsecondMateCell :
        (q.1 (x.1.2.1, x.1.2.2.1.2)).1 =
          (q.1 (y.1.2.1, y.1.2.2.1.2)).1 := by
      calc
        (q.1 (x.1.2.1, x.1.2.2.1.2)).1 =
            (q.1 (x.1.1.1, x.1.1.2.1.1)).1 := hxcell.symm
        _ = (q.1 (y.1.1.1, y.1.1.2.1.1)).1 :=
          congrArg (fun z : Fin n × Fin d => z.1) hfirstMate
        _ = (q.1 (y.1.2.1, y.1.2.2.1.2)).1 := hycell
    have hsecondMate :
        q.1 (x.1.2.1, x.1.2.2.1.2) =
          q.1 (y.1.2.1, y.1.2.2.1.2) :=
      Prod.ext hsecondMateCell hmatePort
    have hselected :
        (x.1.2.1, x.1.2.2.1.2) =
          (y.1.2.1, y.1.2.2.1.2) := by
      calc
        (x.1.2.1, x.1.2.2.1.2) =
            q.1 (q.1 (x.1.2.1, x.1.2.2.1.2)) :=
          (q.property.1 _).symm
        _ = q.1 (q.1 (y.1.2.1, y.1.2.2.1.2)) :=
          congrArg q.1 hsecondMate
        _ = (y.1.2.1, y.1.2.2.1.2) :=
          q.property.1 _
    have hcell : x.1.2.1 = y.1.2.1 :=
      congrArg (fun r : Fin n × Fin d => r.1) hselected
    have hlast : x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg (fun r : Fin n × Fin d => r.2) hselected
    have hpair' : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hfirstPort hlast
    have hsecond : x.1.2 = y.1.2 :=
      Prod.ext hcell hpair'
    apply Subtype.ext
    exact Prod.ext hpair hsecond
  change Fintype.card _ ≤ Fintype.card A * d ^ 2
  calc
    Fintype.card _ ≤ Fintype.card (A × (Fin d × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card A * d ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_reverseCellBadChoice_secondCrossTerminalMate_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1 =
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1} ≤
      Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) * d ^ 2 := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1 =
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1} →
        A × (Fin d × Fin d) :=
    fun z =>
      (z.1.1,
        (z.1.2.2.1.1, (q.1 (z.1.2.1, z.1.2.2.1.2)).2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpair : x.1.1 = y.1.1 :=
      congrArg (fun z : A × (Fin d × Fin d) => z.1) h
    have hsecondFirstPort :
        x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg (fun z : A × (Fin d × Fin d) => z.2.1) h
    have hmatePort :
        (q.1 (x.1.2.1, x.1.2.2.1.2)).2 =
          (q.1 (y.1.2.1, y.1.2.2.1.2)).2 :=
      congrArg (fun z : A × (Fin d × Fin d) => z.2.2) h
    have hfirstCell : x.1.1.1 = y.1.1.1 :=
      congrArg (fun z : A => z.1) hpair
    have hfirstPort : x.1.1.2.1.2 = y.1.1.2.1.2 :=
      congrArg (fun z : A => z.2.1.2) hpair
    have hfirst :
        (x.1.1.1, x.1.1.2.1.2) =
          (y.1.1.1, y.1.1.2.1.2) :=
      Prod.ext hfirstCell hfirstPort
    have hfirstMate :
        q.1 (x.1.1.1, x.1.1.2.1.2) =
          q.1 (y.1.1.1, y.1.1.2.1.2) :=
      congrArg q.1 hfirst
    have hxcell :
        (q.1 (x.1.1.1, x.1.1.2.1.2)).1 =
          (q.1 (x.1.2.1, x.1.2.2.1.2)).1 := by
      simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using x.2
    have hycell :
        (q.1 (y.1.1.1, y.1.1.2.1.2)).1 =
          (q.1 (y.1.2.1, y.1.2.2.1.2)).1 := by
      simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using y.2
    have hsecondMateCell :
        (q.1 (x.1.2.1, x.1.2.2.1.2)).1 =
          (q.1 (y.1.2.1, y.1.2.2.1.2)).1 := by
      calc
        (q.1 (x.1.2.1, x.1.2.2.1.2)).1 =
            (q.1 (x.1.1.1, x.1.1.2.1.2)).1 := hxcell.symm
        _ = (q.1 (y.1.1.1, y.1.1.2.1.2)).1 :=
          congrArg (fun z : Fin n × Fin d => z.1) hfirstMate
        _ = (q.1 (y.1.2.1, y.1.2.2.1.2)).1 := hycell
    have hsecondMate :
        q.1 (x.1.2.1, x.1.2.2.1.2) =
          q.1 (y.1.2.1, y.1.2.2.1.2) :=
      Prod.ext hsecondMateCell hmatePort
    have hselected :
        (x.1.2.1, x.1.2.2.1.2) =
          (y.1.2.1, y.1.2.2.1.2) := by
      calc
        (x.1.2.1, x.1.2.2.1.2) =
            q.1 (q.1 (x.1.2.1, x.1.2.2.1.2)) :=
          (q.property.1 _).symm
        _ = q.1 (q.1 (y.1.2.1, y.1.2.2.1.2)) :=
          congrArg q.1 hsecondMate
        _ = (y.1.2.1, y.1.2.2.1.2) :=
          q.property.1 _
    have hcell : x.1.2.1 = y.1.2.1 :=
      congrArg (fun r : Fin n × Fin d => r.1) hselected
    have hlast : x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg (fun r : Fin n × Fin d => r.2) hselected
    have hpair' : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hsecondFirstPort hlast
    have hsecond : x.1.2 = y.1.2 :=
      Prod.ext hcell hpair'
    apply Subtype.ext
    exact Prod.ext hpair hsecond
  change Fintype.card _ ≤ Fintype.card A * d ^ 2
  calc
    Fintype.card _ ≤ Fintype.card (A × (Fin d × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card A * d ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_reverseCellBadChoice_firstSameSideMate_nonLoop_le
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 =
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1 ∧
            z.1.1 ≠
              (q.1 (z.1.1, z.1.2.1.1)).1} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
        Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  have hdouble :
      ∀ z :
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 =
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1 ∧
              z.1.1 ≠ (q.1 (z.1.1, z.1.2.1.1)).1},
        z.1.1.1 ≠ (q.1 (z.1.1.1, z.1.1.2.1.1)).1 ∧
          pairingCellMultiplicity q z.1.1.1
              (q.1 (z.1.1.1, z.1.1.2.1.1)).1 = 2 := by
    intro z
    have hAB :
        z.1.1.1 ≠ (q.1 (z.1.1.1, z.1.1.2.1.1)).1 := z.2.2
    have hBC :
        (q.1 (z.1.1.1, z.1.1.2.1.1)).1 =
            (q.1 (z.1.1.1, z.1.1.2.1.2)).1 := by
      simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.1
    let i : pairingCellFiber q z.1.1.1
        (q.1 (z.1.1.1, z.1.1.2.1.1)).1 :=
      ⟨z.1.1.2.1.1, by rfl⟩
    let j : pairingCellFiber q z.1.1.1
        (q.1 (z.1.1.1, z.1.1.2.1.1)).1 :=
      ⟨z.1.1.2.1.2, by
        simpa only [Prod.eta] using hBC.symm⟩
    have hij : i ≠ j := by
      intro h
      apply z.1.1.2.2
      exact congrArg (fun x : pairingCellFiber q z.1.1.1
        (q.1 (z.1.1.1, z.1.1.2.1.1)).1 => x.1) h
    have hcard :
        2 ≤ pairingCellMultiplicity q z.1.1.1
          (q.1 (z.1.1.1, z.1.1.2.1.1)).1 := by
      have hcard_le :
          ({i, j} : Finset
            (pairingCellFiber q z.1.1.1
              (q.1 (z.1.1.1, z.1.1.2.1.1)).1)).card ≤
            (Finset.univ : Finset
              (pairingCellFiber q z.1.1.1
                (q.1 (z.1.1.1, z.1.1.2.1.1)).1)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      simpa [pairingCellMultiplicity, hij] using hcard_le
    have hnotone :
        pairingCellMultiplicity q z.1.1.1
          (q.1 (z.1.1.1, z.1.1.2.1.1)).1 ≠ 1 := by
      omega
    have htwo :=
      mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
        ht htr (z.1.1.1, z.1.1.2.1.1) hAB hnotone
    exact ⟨hAB, htwo⟩
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 =
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1 ∧
          z.1.1 ≠ (q.1 (z.1.1, z.1.2.1.1)).1} →
        mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × A) :=
    fun z =>
      (⟨(z.1.1.1, z.1.1.2.1.1), hdouble z⟩,
        (z.1.1.2.1.2, z.1.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpoint :
        (x.1.1.1, x.1.1.2.1.1) =
            (y.1.1.1, y.1.1.2.1.1) :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × A) => r.1.1) h
    have hcell : x.1.1.1 = y.1.1.1 :=
      congrArg (fun r : Fin n × Fin d => r.1) hpoint
    have hi : x.1.1.2.1.1 = y.1.1.2.1.1 :=
      congrArg (fun r : Fin n × Fin d => r.2) hpoint
    have hj : x.1.1.2.1.2 = y.1.1.2.1.2 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × A) => r.2.1) h
    have hpair : x.1.1.2 = y.1.1.2 := by
      apply Subtype.ext
      exact Prod.ext hi hj
    have hfirst : x.1.1 = y.1.1 :=
      Prod.ext hcell hpair
    have hsecond : x.1.2 = y.1.2 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × A) => r.2.2) h
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 =
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1 ∧
            z.1.1 ≠
              (q.1 (z.1.1, z.1.2.1.1)).1} ≤
        Fintype.card (mckayWormaldDoubleLinkEndpoint q × (Fin d × A)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
        Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
      simp only [Fintype.card_prod, Fintype.card_fin, A]
      ring

theorem mckayWormaldDSwitching_reverseCellBadChoice_secondSameSideMate_nonLoop_le
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1 =
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1 ∧
            z.2.1 ≠
              (q.1 (z.2.1, z.2.2.1.1)).1} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
        Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  have hdouble :
      ∀ z :
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1 =
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1 ∧
              z.2.1 ≠ (q.1 (z.2.1, z.2.2.1.1)).1},
        z.1.2.1 ≠ (q.1 (z.1.2.1, z.1.2.2.1.1)).1 ∧
          pairingCellMultiplicity q z.1.2.1
              (q.1 (z.1.2.1, z.1.2.2.1.1)).1 = 2 := by
    intro z
    have hAB :
        z.1.2.1 ≠ (q.1 (z.1.2.1, z.1.2.2.1.1)).1 := z.2.2
    have hBC :
        (q.1 (z.1.2.1, z.1.2.2.1.1)).1 =
            (q.1 (z.1.2.1, z.1.2.2.1.2)).1 := by
      simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.1
    let i : pairingCellFiber q z.1.2.1
        (q.1 (z.1.2.1, z.1.2.2.1.1)).1 :=
      ⟨z.1.2.2.1.1, by rfl⟩
    let j : pairingCellFiber q z.1.2.1
        (q.1 (z.1.2.1, z.1.2.2.1.1)).1 :=
      ⟨z.1.2.2.1.2, by
        simpa only [Prod.eta] using hBC.symm⟩
    have hij : i ≠ j := by
      intro h
      apply z.1.2.2.2
      exact congrArg (fun x : pairingCellFiber q z.1.2.1
        (q.1 (z.1.2.1, z.1.2.2.1.1)).1 => x.1) h
    have hcard :
        2 ≤ pairingCellMultiplicity q z.1.2.1
          (q.1 (z.1.2.1, z.1.2.2.1.1)).1 := by
      have hcard_le :
          ({i, j} : Finset
            (pairingCellFiber q z.1.2.1
              (q.1 (z.1.2.1, z.1.2.2.1.1)).1)).card ≤
            (Finset.univ : Finset
              (pairingCellFiber q z.1.2.1
                (q.1 (z.1.2.1, z.1.2.2.1.1)).1)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      simpa [pairingCellMultiplicity, hij] using hcard_le
    have hnotone :
        pairingCellMultiplicity q z.1.2.1
          (q.1 (z.1.2.1, z.1.2.2.1.1)).1 ≠ 1 := by
      omega
    have htwo :=
      mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
        ht htr (z.1.2.1, z.1.2.2.1.1) hAB hnotone
    exact ⟨hAB, htwo⟩
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1 =
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1 ∧
          z.2.1 ≠ (q.1 (z.2.1, z.2.2.1.1)).1} →
        mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × A) :=
    fun z =>
      (⟨(z.1.2.1, z.1.2.2.1.1), hdouble z⟩,
        (z.1.2.2.1.2, z.1.1))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpoint :
        (x.1.2.1, x.1.2.2.1.1) =
            (y.1.2.1, y.1.2.2.1.1) :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × A) => r.1.1) h
    have hcell : x.1.2.1 = y.1.2.1 :=
      congrArg (fun r : Fin n × Fin d => r.1) hpoint
    have hi : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg (fun r : Fin n × Fin d => r.2) hpoint
    have hj : x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × A) => r.2.1) h
    have hpair : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hi hj
    have hsecond : x.1.2 = y.1.2 :=
      Prod.ext hcell hpair
    have hfirst : x.1.1 = y.1.1 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × A) => r.2.2) h
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1 =
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1 ∧
            z.2.1 ≠
              (q.1 (z.2.1, z.2.2.1.1)).1} ≤
        Fintype.card (mckayWormaldDoubleLinkEndpoint q × (Fin d × A)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
        Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
      simp only [Fintype.card_prod, Fintype.card_fin, A]
      ring

theorem mckayWormaldDSwitching_reverseCellBadChoice_firstSameSideMate_le
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 =
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1} ≤
      Fintype.card (mckayWormaldLoopEndpointAll q) * d *
          Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) +
        Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
          Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
  let α := mckayWormaldDSwitchingReverseInitialChoice n d
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let LE := mckayWormaldLoopEndpointAll q
  let DE := mckayWormaldDoubleLinkEndpoint q
  have hloop :
      Fintype.card
          {z : α //
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 =
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1} ≤
        Fintype.card LE * d * Fintype.card A := by
    simpa [α, LE, A] using
      (mckayWormaldDSwitching_reverseCellBadChoice_firstSideLoop_le q)
  have hnonloop :
      Fintype.card
          {z : α //
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 =
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1 ∧
              z.1.1 ≠
                (q.1 (z.1.1, z.1.2.1.1)).1} ≤
        Fintype.card DE * d * Fintype.card A := by
    simpa [α, DE, A] using
      (mckayWormaldDSwitching_reverseCellBadChoice_firstSameSideMate_nonLoop_le
        (q := q) ht htr)
  have hincl :
      ∀ z : α,
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 =
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1 →
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 =
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1 ∨
            ((mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 =
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1 ∧
              z.1.1 ≠ (q.1 (z.1.1, z.1.2.1.1)).1) := by
    intro z hz
    by_cases hloop' :
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 =
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1
    · exact Or.inl hloop'
    · exact Or.inr ⟨hz, by
        intro hselected
        apply hloop'
        change
          (q.1 (z.1.1, z.1.2.1.1)).1 = z.1.1
        exact hselected.symm⟩
  calc
    Fintype.card
        {z : α //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 =
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1} ≤
        Fintype.card
          {z : α //
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 =
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1 ∨
              ((mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 =
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1 ∧
                z.1.1 ≠ (q.1 (z.1.1, z.1.2.1.1)).1)} :=
      Fintype.card_subtype_mono _ _ hincl
    _ ≤
        Fintype.card
          {z : α //
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 =
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1} +
          Fintype.card
            {z : α //
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 =
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1 ∧
                z.1.1 ≠ (q.1 (z.1.1, z.1.2.1.1)).1} :=
      Fintype.card_subtype_or _ _
    _ ≤ Fintype.card LE * d * Fintype.card A +
        Fintype.card DE * d * Fintype.card A :=
      Nat.add_le_add hloop hnonloop

theorem mckayWormaldDSwitching_reverseCellBadChoice_secondSameSideMate_le
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1 =
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1} ≤
      Fintype.card (mckayWormaldLoopEndpointAll q) * d *
          Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) +
        Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
          Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
  let α := mckayWormaldDSwitchingReverseInitialChoice n d
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let LE := mckayWormaldLoopEndpointAll q
  let DE := mckayWormaldDoubleLinkEndpoint q
  have hloop :
      Fintype.card
          {z : α //
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1 =
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1} ≤
        Fintype.card LE * d * Fintype.card A := by
    simpa [α, LE, A] using
      (mckayWormaldDSwitching_reverseCellBadChoice_secondSideLoop_le q)
  have hnonloop :
      Fintype.card
          {z : α //
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1 =
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1 ∧
              z.2.1 ≠
                (q.1 (z.2.1, z.2.2.1.1)).1} ≤
        Fintype.card DE * d * Fintype.card A := by
    simpa [α, DE, A] using
      (mckayWormaldDSwitching_reverseCellBadChoice_secondSameSideMate_nonLoop_le
        (q := q) ht htr)
  have hincl :
      ∀ z : α,
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1 =
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1 →
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1 =
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1 ∨
            ((mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1 =
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1 ∧
              z.2.1 ≠ (q.1 (z.2.1, z.2.2.1.1)).1) := by
    intro z hz
    by_cases hloop' :
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1 =
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1
    · exact Or.inl hloop'
    · exact Or.inr ⟨hz, by
        intro hselected
        apply hloop'
        change
          (q.1 (z.2.1, z.2.2.1.1)).1 = z.2.1
        exact hselected.symm⟩
  calc
    Fintype.card
        {z : α //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1 =
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1} ≤
        Fintype.card
          {z : α //
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1 =
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1 ∨
              ((mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1 =
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1 ∧
                z.2.1 ≠ (q.1 (z.2.1, z.2.2.1.1)).1)} :=
      Fintype.card_subtype_mono _ _ hincl
    _ ≤
        Fintype.card
          {z : α //
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1 =
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1} +
          Fintype.card
            {z : α //
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1 =
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1 ∧
                z.2.1 ≠ (q.1 (z.2.1, z.2.2.1.1)).1} :=
      Fintype.card_subtype_or _ _
    _ ≤ Fintype.card LE * d * Fintype.card A +
        Fintype.card DE * d * Fintype.card A :=
      Nat.add_le_add hloop hnonloop

/-- For a truncated configuration without triple links, the cell-bad reverse initial choices
number at most `|S| |P| + 8 |S| d² + 6 |LE| d |S| + 2 |DLE| d |S|`, where `S` is the set of
`n d (d - 1)` cells with an ordered pair of distinct ports, `P` the set of ordered pairs of
distinct ports, and `LE`, `DLE` the loop and double-link endpoints. -/
theorem mckayWormaldDSwitching_reverseCellBadChoice_card_le
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseCellBadChoice q z} ≤
      Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) *
          Fintype.card (mckayWormaldDSwitchingOrderedPortPair d) +
        8 * Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) * d ^ 2 +
        6 * Fintype.card (mckayWormaldLoopEndpointAll q) * d *
            Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) +
        2 * Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
            Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
  let α := mckayWormaldDSwitchingReverseInitialChoice n d
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let OP := mckayWormaldDSwitchingOrderedPortPair d
  let LE := mckayWormaldLoopEndpointAll q
  let DE := mckayWormaldDoubleLinkEndpoint q
  let l : α → mckayWormaldDSwitchingLabel n d :=
    fun z => mckayWormaldDSwitchingReverseLabelOfInitialChoice q z
  let c01 : α → Prop := fun z => (l z).p1.1 = (l z).p2.1
  let c02 : α → Prop := fun z => (l z).p1.1 = (l z).p4.1
  let c03 : α → Prop := fun z => (l z).p1.1 = (l z).p5.1
  let c04 : α → Prop := fun z => (l z).p1.1 = (l z).p6.1
  let c05 : α → Prop := fun z => (l z).p1.1 = (l z).p8.1
  let c06 : α → Prop := fun z => (l z).p2.1 = (l z).p4.1
  let c07 : α → Prop := fun z => (l z).p2.1 = (l z).p5.1
  let c08 : α → Prop := fun z => (l z).p2.1 = (l z).p6.1
  let c09 : α → Prop := fun z => (l z).p2.1 = (l z).p8.1
  let c10 : α → Prop := fun z => (l z).p4.1 = (l z).p5.1
  let c11 : α → Prop := fun z => (l z).p4.1 = (l z).p6.1
  let c12 : α → Prop := fun z => (l z).p4.1 = (l z).p8.1
  let c13 : α → Prop := fun z => (l z).p5.1 = (l z).p6.1
  let c14 : α → Prop := fun z => (l z).p5.1 = (l z).p8.1
  let c15 : α → Prop := fun z => (l z).p6.1 = (l z).p8.1
  let S14 : α → Prop := fun z => c14 z ∨ c15 z
  let S13 : α → Prop := fun z => c13 z ∨ S14 z
  let S12 : α → Prop := fun z => c12 z ∨ S13 z
  let S11 : α → Prop := fun z => c11 z ∨ S12 z
  let S10 : α → Prop := fun z => c10 z ∨ S11 z
  let S09 : α → Prop := fun z => c09 z ∨ S10 z
  let S08 : α → Prop := fun z => c08 z ∨ S09 z
  let S07 : α → Prop := fun z => c07 z ∨ S08 z
  let S06 : α → Prop := fun z => c06 z ∨ S07 z
  let S05 : α → Prop := fun z => c05 z ∨ S06 z
  let S04 : α → Prop := fun z => c04 z ∨ S05 z
  let S03 : α → Prop := fun z => c03 z ∨ S04 z
  let S02 : α → Prop := fun z => c02 z ∨ S03 z
  let S01 : α → Prop := fun z => c01 z ∨ S02 z
  have h01 :
      Fintype.card {z : α // c01 z} ≤ Fintype.card LE * d * Fintype.card A := by
    simpa [α, l, c01, LE, A] using
      (mckayWormaldDSwitching_reverseCellBadChoice_firstSideLoop_le q)
  have h02 :
      Fintype.card {z : α // c02 z} ≤
        Fintype.card LE * d * Fintype.card A +
          Fintype.card DE * d * Fintype.card A := by
    simpa [α, l, c02, LE, DE, A] using
      (mckayWormaldDSwitching_reverseCellBadChoice_firstSameSideMate_le
        (q := q) ht htr)
  have h03 :
      Fintype.card {z : α // c03 z} ≤ Fintype.card A * d ^ 2 := by
    simpa [α, l, c03, A] using
      (mckayWormaldDSwitching_reverseCellBadChoice_crossMate_le q)
  have h04 :
      Fintype.card {z : α // c04 z} ≤ Fintype.card A * d ^ 2 := by
    simpa [α, l, c04, A] using
      (mckayWormaldDSwitching_reverseCellBadChoice_mateSelectedCell_le q)
  have h05 :
      Fintype.card {z : α // c05 z} ≤ Fintype.card A * d ^ 2 := by
    simpa [α, l, c05, A] using
      (mckayWormaldDSwitching_reverseCellBadChoice_crossTerminalMate_le q)
  have h06 :
      Fintype.card {z : α // c06 z} ≤ Fintype.card LE * d * Fintype.card A := by
    simpa [α, l, c06, LE, A] using
      (mckayWormaldDSwitching_reverseCellBadChoice_sameSideLoop_le q)
  have h07 :
      Fintype.card {z : α // c07 z} ≤ Fintype.card A * d ^ 2 := by
    simpa [α, l, c07, A] using
      (mckayWormaldDSwitching_reverseCellBadChoice_crossSelectedCell_le q)
  have h08 :
      Fintype.card {z : α // c08 z} ≤ Fintype.card A * Fintype.card OP := by
    change Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          z.1.1 = z.2.1} ≤
      Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) *
        Fintype.card (mckayWormaldDSwitchingOrderedPortPair d)
    exact mckayWormaldDSwitching_reverseCellBadChoice_selectedCell_le
  have h09 :
      Fintype.card {z : α // c09 z} ≤ Fintype.card A * d ^ 2 := by
    simpa [α, l, c09, A] using
      (mckayWormaldDSwitching_reverseCellBadChoice_selectedTerminalMate_le q)
  have h10 :
      Fintype.card {z : α // c10 z} ≤ Fintype.card A * d ^ 2 := by
    simpa [α, l, c10, A] using
      (mckayWormaldDSwitching_reverseCellBadChoice_secondCrossMate_le q)
  have h11 :
      Fintype.card {z : α // c11 z} ≤ Fintype.card A * d ^ 2 := by
    simpa [α, l, c11, A] using
      (mckayWormaldDSwitching_reverseCellBadChoice_secondMateSelectedCell_le q)
  have h12 :
      Fintype.card {z : α // c12 z} ≤ Fintype.card A * d ^ 2 := by
    simpa [α, l, c12, A] using
      (mckayWormaldDSwitching_reverseCellBadChoice_secondCrossTerminalMate_le q)
  have h13 :
      Fintype.card {z : α // c13 z} ≤ Fintype.card LE * d * Fintype.card A := by
    simpa [α, l, c13, LE, A] using
      (mckayWormaldDSwitching_reverseCellBadChoice_secondSideLoop_le q)
  have h14 :
      Fintype.card {z : α // c14 z} ≤
        Fintype.card LE * d * Fintype.card A +
          Fintype.card DE * d * Fintype.card A := by
    simpa [α, l, c14, LE, DE, A] using
      (mckayWormaldDSwitching_reverseCellBadChoice_secondSameSideMate_le
        (q := q) ht htr)
  have h15 :
      Fintype.card {z : α // c15 z} ≤ Fintype.card LE * d * Fintype.card A := by
    simpa [α, l, c15, LE, A] using
      (mckayWormaldDSwitching_reverseCellBadChoice_secondSideTerminalLoop_le q)
  have hu14 :
      Fintype.card {z : α // S14 z} ≤
        Fintype.card {z : α // c14 z} + Fintype.card {z : α // c15 z} := by
    simpa [S14] using Fintype.card_subtype_or c14 c15
  have hu13 :
      Fintype.card {z : α // S13 z} ≤
        Fintype.card {z : α // c13 z} + Fintype.card {z : α // S14 z} := by
    simpa [S13] using Fintype.card_subtype_or c13 S14
  have hu12 :
      Fintype.card {z : α // S12 z} ≤
        Fintype.card {z : α // c12 z} + Fintype.card {z : α // S13 z} := by
    simpa [S12] using Fintype.card_subtype_or c12 S13
  have hu11 :
      Fintype.card {z : α // S11 z} ≤
        Fintype.card {z : α // c11 z} + Fintype.card {z : α // S12 z} := by
    simpa [S11] using Fintype.card_subtype_or c11 S12
  have hu10 :
      Fintype.card {z : α // S10 z} ≤
        Fintype.card {z : α // c10 z} + Fintype.card {z : α // S11 z} := by
    simpa [S10] using Fintype.card_subtype_or c10 S11
  have hu09 :
      Fintype.card {z : α // S09 z} ≤
        Fintype.card {z : α // c09 z} + Fintype.card {z : α // S10 z} := by
    simpa [S09] using Fintype.card_subtype_or c09 S10
  have hu08 :
      Fintype.card {z : α // S08 z} ≤
        Fintype.card {z : α // c08 z} + Fintype.card {z : α // S09 z} := by
    simpa [S08] using Fintype.card_subtype_or c08 S09
  have hu07 :
      Fintype.card {z : α // S07 z} ≤
        Fintype.card {z : α // c07 z} + Fintype.card {z : α // S08 z} := by
    simpa [S07] using Fintype.card_subtype_or c07 S08
  have hu06 :
      Fintype.card {z : α // S06 z} ≤
        Fintype.card {z : α // c06 z} + Fintype.card {z : α // S07 z} := by
    simpa [S06] using Fintype.card_subtype_or c06 S07
  have hu05 :
      Fintype.card {z : α // S05 z} ≤
        Fintype.card {z : α // c05 z} + Fintype.card {z : α // S06 z} := by
    simpa [S05] using Fintype.card_subtype_or c05 S06
  have hu04 :
      Fintype.card {z : α // S04 z} ≤
        Fintype.card {z : α // c04 z} + Fintype.card {z : α // S05 z} := by
    simpa [S04] using Fintype.card_subtype_or c04 S05
  have hu03 :
      Fintype.card {z : α // S03 z} ≤
        Fintype.card {z : α // c03 z} + Fintype.card {z : α // S04 z} := by
    simpa [S03] using Fintype.card_subtype_or c03 S04
  have hu02 :
      Fintype.card {z : α // S02 z} ≤
        Fintype.card {z : α // c02 z} + Fintype.card {z : α // S03 z} := by
    simpa [S02] using Fintype.card_subtype_or c02 S03
  have hu01 :
      Fintype.card {z : α // S01 z} ≤
        Fintype.card {z : α // c01 z} + Fintype.card {z : α // S02 z} := by
    simpa [S01] using Fintype.card_subtype_or c01 S02
  have hunion :
      Fintype.card {z : α // S01 z} ≤
        Fintype.card {z : α // c01 z} + Fintype.card {z : α // c02 z} +
          Fintype.card {z : α // c03 z} + Fintype.card {z : α // c04 z} +
          Fintype.card {z : α // c05 z} + Fintype.card {z : α // c06 z} +
          Fintype.card {z : α // c07 z} + Fintype.card {z : α // c08 z} +
          Fintype.card {z : α // c09 z} + Fintype.card {z : α // c10 z} +
          Fintype.card {z : α // c11 z} + Fintype.card {z : α // c12 z} +
          Fintype.card {z : α // c13 z} + Fintype.card {z : α // c14 z} +
          Fintype.card {z : α // c15 z} := by
    omega
  have hbad :
      ∀ z : α,
        mckayWormaldDSwitchingReverseCellBadChoice q z →
          S01 z := by
    intro z hz
    change c01 z ∨ c02 z ∨ c03 z ∨ c04 z ∨ c05 z ∨ c06 z ∨ c07 z ∨ c08 z ∨
      c09 z ∨ c10 z ∨ c11 z ∨ c12 z ∨ c13 z ∨ c14 z ∨ c15 z at hz
    exact hz
  have hmono :
      Fintype.card
          {z : α // mckayWormaldDSwitchingReverseCellBadChoice q z} ≤
        Fintype.card {z : α // S01 z} :=
    Fintype.card_subtype_mono _ _ hbad
  have hsum :
      Fintype.card {z : α // c01 z} + Fintype.card {z : α // c02 z} +
          Fintype.card {z : α // c03 z} + Fintype.card {z : α // c04 z} +
          Fintype.card {z : α // c05 z} + Fintype.card {z : α // c06 z} +
          Fintype.card {z : α // c07 z} + Fintype.card {z : α // c08 z} +
          Fintype.card {z : α // c09 z} + Fintype.card {z : α // c10 z} +
          Fintype.card {z : α // c11 z} + Fintype.card {z : α // c12 z} +
          Fintype.card {z : α // c13 z} + Fintype.card {z : α // c14 z} +
          Fintype.card {z : α // c15 z} ≤
        Fintype.card LE * d * Fintype.card A +
          (Fintype.card LE * d * Fintype.card A +
            Fintype.card DE * d * Fintype.card A) +
          Fintype.card A * d ^ 2 +
          Fintype.card A * d ^ 2 +
          Fintype.card A * d ^ 2 +
          Fintype.card LE * d * Fintype.card A +
          Fintype.card A * d ^ 2 +
          Fintype.card A * Fintype.card OP +
          Fintype.card A * d ^ 2 +
          Fintype.card A * d ^ 2 +
          Fintype.card A * d ^ 2 +
          Fintype.card A * d ^ 2 +
          Fintype.card LE * d * Fintype.card A +
          (Fintype.card LE * d * Fintype.card A +
            Fintype.card DE * d * Fintype.card A) +
          Fintype.card LE * d * Fintype.card A := by
    gcongr
  calc
    Fintype.card
        {z : α // mckayWormaldDSwitchingReverseCellBadChoice q z} ≤
        Fintype.card {z : α // S01 z} := hmono
    _ ≤
        Fintype.card {z : α // c01 z} + Fintype.card {z : α // c02 z} +
          Fintype.card {z : α // c03 z} + Fintype.card {z : α // c04 z} +
          Fintype.card {z : α // c05 z} + Fintype.card {z : α // c06 z} +
          Fintype.card {z : α // c07 z} + Fintype.card {z : α // c08 z} +
          Fintype.card {z : α // c09 z} + Fintype.card {z : α // c10 z} +
          Fintype.card {z : α // c11 z} + Fintype.card {z : α // c12 z} +
          Fintype.card {z : α // c13 z} + Fintype.card {z : α // c14 z} +
          Fintype.card {z : α // c15 z} := hunion
    _ ≤
        Fintype.card LE * d * Fintype.card A +
          (Fintype.card LE * d * Fintype.card A +
            Fintype.card DE * d * Fintype.card A) +
          Fintype.card A * d ^ 2 +
          Fintype.card A * d ^ 2 +
          Fintype.card A * d ^ 2 +
          Fintype.card LE * d * Fintype.card A +
          Fintype.card A * d ^ 2 +
          Fintype.card A * Fintype.card OP +
          Fintype.card A * d ^ 2 +
          Fintype.card A * d ^ 2 +
          Fintype.card A * d ^ 2 +
          Fintype.card A * d ^ 2 +
          Fintype.card LE * d * Fintype.card A +
          (Fintype.card LE * d * Fintype.card A +
            Fintype.card DE * d * Fintype.card A) +
          Fintype.card LE * d * Fintype.card A := hsum
    _ = Fintype.card A * Fintype.card OP +
          8 * Fintype.card A * d ^ 2 +
          6 * Fintype.card LE * d * Fintype.card A +
          2 * Fintype.card DE * d * Fintype.card A := by
      ring
    _ = Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) *
          Fintype.card (mckayWormaldDSwitchingOrderedPortPair d) +
          8 * Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) * d ^ 2 +
          6 * Fintype.card (mckayWormaldLoopEndpointAll q) * d *
              Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) +
          2 * Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
              Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
      rfl

theorem mckayWormaldDSwitching_reverseDoubleBadChoice_p1p2Multiplicity_le
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1 ≠
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 ∧
            pairingCellMultiplicity q
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1 ≠ 1} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
        Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  have hdouble :
      ∀ z :
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1 ≠
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 ∧
              pairingCellMultiplicity q
                  (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1
                  (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1 ≠ 1},
        z.1.1.1 ≠ (q.1 (z.1.1.1, z.1.1.2.1.1)).1 ∧
          pairingCellMultiplicity q z.1.1.1
              (q.1 (z.1.1.1, z.1.1.2.1.1)).1 = 2 := by
    intro z
    have hAB :
        z.1.1.1 ≠ (q.1 (z.1.1.1, z.1.1.2.1.1)).1 := by
      simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.1
    have hnotone :
        pairingCellMultiplicity q z.1.1.1
            (q.1 (z.1.1.1, z.1.1.2.1.1)).1 ≠ 1 := by
      intro h
      apply z.2.2
      change pairingCellMultiplicity q
          (q.1 (z.1.1.1, z.1.1.2.1.1)).1 z.1.1.1 = 1
      rw [mckayWormald_pairingCellMultiplicity_comm q]
      exact h
    have htwo :=
      mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
        ht htr (z.1.1.1, z.1.1.2.1.1) hAB hnotone
    exact ⟨hAB, htwo⟩
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1 ≠
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 ∧
          pairingCellMultiplicity q
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1 ≠ 1} →
        mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × A) :=
    fun z =>
      (⟨(z.1.1.1, z.1.1.2.1.1), hdouble z⟩,
        (z.1.1.2.1.2, z.1.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpoint :
        (x.1.1.1, x.1.1.2.1.1) =
            (y.1.1.1, y.1.1.2.1.1) :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × A) => r.1.1) h
    have hcell : x.1.1.1 = y.1.1.1 :=
      congrArg (fun r : Fin n × Fin d => r.1) hpoint
    have hfirstPort : x.1.1.2.1.1 = y.1.1.2.1.1 :=
      congrArg (fun r : Fin n × Fin d => r.2) hpoint
    have hsecondPort : x.1.1.2.1.2 = y.1.1.2.1.2 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × A) => r.2.1) h
    have hpair : x.1.1.2 = y.1.1.2 := by
      apply Subtype.ext
      exact Prod.ext hfirstPort hsecondPort
    have hfirst : x.1.1 = y.1.1 :=
      Prod.ext hcell hpair
    have hsecond : x.1.2 = y.1.2 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × A) => r.2.2) h
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1 ≠
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1 ∧
            pairingCellMultiplicity q
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1 ≠ 1} ≤
        Fintype.card (mckayWormaldDoubleLinkEndpoint q × (Fin d × A)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
        Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
      simp only [Fintype.card_prod, Fintype.card_fin, A]
      ring

theorem mckayWormaldDSwitching_reverseDoubleBadChoice_p2p4Multiplicity_le
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1 ≠
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1 ∧
            pairingCellMultiplicity q
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1 ≠ 1} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
        Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  have hdouble :
      ∀ z :
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1 ≠
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1 ∧
              pairingCellMultiplicity q
                  (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1
                  (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1 ≠ 1},
        z.1.1.1 ≠ (q.1 (z.1.1.1, z.1.1.2.1.2)).1 ∧
          pairingCellMultiplicity q z.1.1.1
              (q.1 (z.1.1.1, z.1.1.2.1.2)).1 = 2 := by
    intro z
    have hAC :
        z.1.1.1 ≠ (q.1 (z.1.1.1, z.1.1.2.1.2)).1 := by
      simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.1
    have hnotone :
        pairingCellMultiplicity q z.1.1.1
            (q.1 (z.1.1.1, z.1.1.2.1.2)).1 ≠ 1 := by
      simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2
    have htwo :=
      mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
        ht htr (z.1.1.1, z.1.1.2.1.2) hAC hnotone
    exact ⟨hAC, htwo⟩
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1 ≠
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1 ∧
          pairingCellMultiplicity q
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1 ≠ 1} →
        mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × A) :=
    fun z =>
      (⟨(z.1.1.1, z.1.1.2.1.2), hdouble z⟩,
        (z.1.1.2.1.1, z.1.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpoint :
        (x.1.1.1, x.1.1.2.1.2) =
            (y.1.1.1, y.1.1.2.1.2) :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × A) => r.1.1) h
    have hcell : x.1.1.1 = y.1.1.1 :=
      congrArg (fun r : Fin n × Fin d => r.1) hpoint
    have hsecondPort : x.1.1.2.1.1 = y.1.1.2.1.1 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × A) => r.2.1) h
    have hfirstPort : x.1.1.2.1.2 = y.1.1.2.1.2 :=
      congrArg (fun r : Fin n × Fin d => r.2) hpoint
    have hpair : x.1.1.2 = y.1.1.2 := by
      apply Subtype.ext
      exact Prod.ext hsecondPort hfirstPort
    have hfirst : x.1.1 = y.1.1 :=
      Prod.ext hcell hpair
    have hsecond : x.1.2 = y.1.2 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × A) => r.2.2) h
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1 ≠
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1 ∧
            pairingCellMultiplicity q
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1 ≠ 1} ≤
        Fintype.card (mckayWormaldDoubleLinkEndpoint q × (Fin d × A)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
        Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
      simp only [Fintype.card_prod, Fintype.card_fin, A]
      ring

theorem mckayWormaldDSwitching_reverseDoubleBadChoice_p5p6Multiplicity_le
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1 ≠
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1 ∧
            pairingCellMultiplicity q
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1 ≠ 1} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
        Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  have hdouble :
      ∀ z :
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1 ≠
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1 ∧
              pairingCellMultiplicity q
                  (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1
                  (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1 ≠ 1},
        z.1.2.1 ≠ (q.1 (z.1.2.1, z.1.2.2.1.1)).1 ∧
          pairingCellMultiplicity q z.1.2.1
              (q.1 (z.1.2.1, z.1.2.2.1.1)).1 = 2 := by
    intro z
    have hAB :
        z.1.2.1 ≠ (q.1 (z.1.2.1, z.1.2.2.1.1)).1 := by
      simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.1
    have hnotone :
        pairingCellMultiplicity q z.1.2.1
            (q.1 (z.1.2.1, z.1.2.2.1.1)).1 ≠ 1 := by
      intro h
      apply z.2.2
      change pairingCellMultiplicity q
          (q.1 (z.1.2.1, z.1.2.2.1.1)).1 z.1.2.1 = 1
      rw [mckayWormald_pairingCellMultiplicity_comm q]
      exact h
    have htwo :=
      mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
        ht htr (z.1.2.1, z.1.2.2.1.1) hAB hnotone
    exact ⟨hAB, htwo⟩
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1 ≠
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1 ∧
          pairingCellMultiplicity q
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1 ≠ 1} →
        mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × A) :=
    fun z =>
      (⟨(z.1.2.1, z.1.2.2.1.1), hdouble z⟩,
        (z.1.2.2.1.2, z.1.1))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpoint :
        (x.1.2.1, x.1.2.2.1.1) =
            (y.1.2.1, y.1.2.2.1.1) :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × A) => r.1.1) h
    have hcell : x.1.2.1 = y.1.2.1 :=
      congrArg (fun r : Fin n × Fin d => r.1) hpoint
    have hselectedPort : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg (fun r : Fin n × Fin d => r.2) hpoint
    have hretainedPort : x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × A) => r.2.1) h
    have hpair : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hselectedPort hretainedPort
    have hsecond : x.1.2 = y.1.2 :=
      Prod.ext hcell hpair
    have hfirst : x.1.1 = y.1.1 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × A) => r.2.2) h
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1 ≠
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1 ∧
            pairingCellMultiplicity q
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1 ≠ 1} ≤
        Fintype.card (mckayWormaldDoubleLinkEndpoint q × (Fin d × A)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
        Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
      simp only [Fintype.card_prod, Fintype.card_fin, A]
      ring

theorem mckayWormaldDSwitching_reverseDoubleBadChoice_p6p8Multiplicity_le
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1 ≠
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1 ∧
            pairingCellMultiplicity q
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1 ≠ 1} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
        Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  have hdouble :
      ∀ z :
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1 ≠
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1 ∧
              pairingCellMultiplicity q
                  (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1
                  (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1 ≠ 1},
        z.1.2.1 ≠ (q.1 (z.1.2.1, z.1.2.2.1.2)).1 ∧
          pairingCellMultiplicity q z.1.2.1
              (q.1 (z.1.2.1, z.1.2.2.1.2)).1 = 2 := by
    intro z
    have hAB :
        z.1.2.1 ≠ (q.1 (z.1.2.1, z.1.2.2.1.2)).1 := by
      simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.1
    have hnotone :
        pairingCellMultiplicity q z.1.2.1
            (q.1 (z.1.2.1, z.1.2.2.1.2)).1 ≠ 1 := by
      simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2
    have htwo :=
      mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
        ht htr (z.1.2.1, z.1.2.2.1.2) hAB hnotone
    exact ⟨hAB, htwo⟩
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1 ≠
            (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1 ∧
          pairingCellMultiplicity q
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1 ≠ 1} →
        mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × A) :=
    fun z =>
      (⟨(z.1.2.1, z.1.2.2.1.2), hdouble z⟩,
        (z.1.2.2.1.1, z.1.1))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpoint :
        (x.1.2.1, x.1.2.2.1.2) =
            (y.1.2.1, y.1.2.2.1.2) :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × A) => r.1.1) h
    have hcell : x.1.2.1 = y.1.2.1 :=
      congrArg (fun r : Fin n × Fin d => r.1) hpoint
    have hretainedPort : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × A) => r.2.1) h
    have hselectedPort : x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg (fun r : Fin n × Fin d => r.2) hpoint
    have hpair : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hretainedPort hselectedPort
    have hsecond : x.1.2 = y.1.2 :=
      Prod.ext hcell hpair
    have hfirst : x.1.1 = y.1.1 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × A) => r.2.2) h
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1 ≠
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1 ∧
            pairingCellMultiplicity q
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1 ≠ 1} ≤
        Fintype.card (mckayWormaldDoubleLinkEndpoint q × (Fin d × A)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
        Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
      simp only [Fintype.card_prod, Fintype.card_fin, A]
      ring

theorem mckayWormaldDSwitching_reverseNewEdgeBadChoice_p1p5_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          pairingCellMultiplicity q
              (q.1 (z.1.1, z.1.2.1.1)).1
              (q.1 (z.2.1, z.2.2.1.1)).1 ≠ 0} ≤
      Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) * d ^ 3 := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  have hfiber :
      ∀ z :
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            pairingCellMultiplicity q
                (q.1 (z.1.1, z.1.2.1.1)).1
                (q.1 (z.2.1, z.2.2.1.1)).1 ≠ 0},
        Nonempty
          (pairingCellFiber q
            (q.1 (z.1.1.1, z.1.1.2.1.1)).1
            (q.1 (z.1.2.1, z.1.2.2.1.1)).1) := by
    intro z
    rw [← Fintype.card_pos_iff]
    exact Nat.pos_of_ne_zero (by
      simpa [pairingCellMultiplicity] using z.2)
  let choose :
      ∀ z :
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            pairingCellMultiplicity q
                (q.1 (z.1.1, z.1.2.1.1)).1
                (q.1 (z.2.1, z.2.2.1.1)).1 ≠ 0},
        pairingCellFiber q
          (q.1 (z.1.1.1, z.1.1.2.1.1)).1
          (q.1 (z.1.2.1, z.1.2.2.1.1)).1 :=
    fun z => Classical.choice (hfiber z)
  let f :
      {z :
          mckayWormaldDSwitchingReverseInitialChoice n d //
        pairingCellMultiplicity q
            (q.1 (z.1.1, z.1.2.1.1)).1
            (q.1 (z.2.1, z.2.2.1.1)).1 ≠ 0} →
        A × (Fin d × (Fin d × Fin d)) :=
    fun z =>
      (z.1.1,
        ((choose z).1,
          ((q.1 (z.1.2.1, z.1.2.2.1.1)).2,
            z.1.2.2.1.2)))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hfirst : x.1.1 = y.1.1 :=
      congrArg
        (fun r : A × (Fin d × (Fin d × Fin d)) => r.1) h
    have hchoose : (choose x).1 = (choose y).1 :=
      congrArg
        (fun r : A × (Fin d × (Fin d × Fin d)) => r.2.1) h
    have hp5port :
        (q.1 (x.1.2.1, x.1.2.2.1.1)).2 =
          (q.1 (y.1.2.1, y.1.2.2.1.1)).2 :=
      congrArg
        (fun r : A × (Fin d × (Fin d × Fin d)) => r.2.2.1) h
    have hsecondOther : x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg
        (fun r : A × (Fin d × (Fin d × Fin d)) => r.2.2.2) h
    have hfirstCell : x.1.1.1 = y.1.1.1 :=
      congrArg (fun r : A => r.1) hfirst
    have hfirstPort : x.1.1.2.1.1 = y.1.1.2.1.1 :=
      congrArg (fun r : A => r.2.1.1) hfirst
    have hp1point :
        (x.1.1.1, x.1.1.2.1.1) =
          (y.1.1.1, y.1.1.2.1.1) :=
      Prod.ext hfirstCell hfirstPort
    have hp1cell :
        (q.1 (x.1.1.1, x.1.1.2.1.1)).1 =
          (q.1 (y.1.1.1, y.1.1.2.1.1)).1 :=
      congrArg (fun r : Fin n × Fin d => (q.1 r).1) hp1point
    have hchosenPoint :
        ((q.1 (x.1.1.1, x.1.1.2.1.1)).1, (choose x).1) =
          ((q.1 (y.1.1.1, y.1.1.2.1.1)).1, (choose y).1) :=
      Prod.ext hp1cell hchoose
    have hp5cell :
        (q.1 (x.1.2.1, x.1.2.2.1.1)).1 =
          (q.1 (y.1.2.1, y.1.2.2.1.1)).1 := by
      calc
        (q.1 (x.1.2.1, x.1.2.2.1.1)).1 =
            (q.1 ((q.1 (x.1.1.1, x.1.1.2.1.1)).1, (choose x).1)).1 :=
          (choose x).2.symm
        _ =
            (q.1 ((q.1 (y.1.1.1, y.1.1.2.1.1)).1, (choose y).1)).1 :=
          congrArg (fun r : Fin n × Fin d => (q.1 r).1) hchosenPoint
        _ = (q.1 (y.1.2.1, y.1.2.2.1.1)).1 :=
          (choose y).2
    have hp5point :
        q.1 (x.1.2.1, x.1.2.2.1.1) =
          q.1 (y.1.2.1, y.1.2.2.1.1) :=
      Prod.ext hp5cell hp5port
    have hp6point :
        (x.1.2.1, x.1.2.2.1.1) =
          (y.1.2.1, y.1.2.2.1.1) := by
      calc
        (x.1.2.1, x.1.2.2.1.1) =
            q.1 (q.1 (x.1.2.1, x.1.2.2.1.1)) :=
          (q.property.1 _).symm
        _ = q.1 (q.1 (y.1.2.1, y.1.2.2.1.1)) :=
          congrArg q.1 hp5point
        _ = (y.1.2.1, y.1.2.2.1.1) :=
          q.property.1 _
    have hsecondCell : x.1.2.1 = y.1.2.1 :=
      congrArg (fun r : Fin n × Fin d => r.1) hp6point
    have hsecondFirstPort : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg (fun r : Fin n × Fin d => r.2) hp6point
    have hsecondPair :
        x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hsecondFirstPort hsecondOther
    have hsecond : x.1.2 = y.1.2 :=
      Prod.ext hsecondCell hsecondPair
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          pairingCellMultiplicity q
              (q.1 (z.1.1, z.1.2.1.1)).1
              (q.1 (z.2.1, z.2.2.1.1)).1 ≠ 0} ≤
        Fintype.card (A × (Fin d × (Fin d × Fin d))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card A * d ^ 3 := by
      simp only [Fintype.card_prod, Fintype.card_fin, A]
      ring

theorem mckayWormaldDSwitching_reverseNewEdgeBadChoice_p2p6_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          pairingCellMultiplicity q z.1.1 z.2.1 ≠ 0} ≤
      Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) * d ^ 3 := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  have hfiber :
      ∀ z :
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            pairingCellMultiplicity q z.1.1 z.2.1 ≠ 0},
        Nonempty
          (pairingCellFiber q z.1.1.1 z.1.2.1) := by
    intro z
    rw [← Fintype.card_pos_iff]
    exact Nat.pos_of_ne_zero (by
      simpa [pairingCellMultiplicity] using z.2)
  let choose :
      ∀ z :
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            pairingCellMultiplicity q z.1.1 z.2.1 ≠ 0},
        pairingCellFiber q z.1.1.1 z.1.2.1 :=
    fun z => Classical.choice (hfiber z)
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        pairingCellMultiplicity q z.1.1 z.2.1 ≠ 0} →
        A × (Fin d × (Fin d × Fin d)) :=
    fun z =>
      (z.1.1,
        ((choose z).1,
          (z.1.2.2.1.1, z.1.2.2.1.2)))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hfirst : x.1.1 = y.1.1 :=
      congrArg
        (fun r : A × (Fin d × (Fin d × Fin d)) => r.1) h
    have hchoose : (choose x).1 = (choose y).1 :=
      congrArg
        (fun r : A × (Fin d × (Fin d × Fin d)) => r.2.1) h
    have hsecondFirstPort : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg
        (fun r : A × (Fin d × (Fin d × Fin d)) => r.2.2.1) h
    have hsecondOtherPort : x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg
        (fun r : A × (Fin d × (Fin d × Fin d)) => r.2.2.2) h
    have hfirstCell : x.1.1.1 = y.1.1.1 :=
      congrArg (fun r : A => r.1) hfirst
    have hchosenPoint :
        (x.1.1.1, (choose x).1) =
          (y.1.1.1, (choose y).1) :=
      Prod.ext hfirstCell hchoose
    have hsecondCell : x.1.2.1 = y.1.2.1 := by
      calc
        x.1.2.1 = (q.1 (x.1.1.1, (choose x).1)).1 :=
          (choose x).2.symm
        _ = (q.1 (y.1.1.1, (choose y).1)).1 :=
          congrArg (fun r : Fin n × Fin d => (q.1 r).1) hchosenPoint
        _ = y.1.2.1 :=
          (choose y).2
    have hsecondPair : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hsecondFirstPort hsecondOtherPort
    have hsecond : x.1.2 = y.1.2 :=
      Prod.ext hsecondCell hsecondPair
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          pairingCellMultiplicity q z.1.1 z.2.1 ≠ 0} ≤
        Fintype.card (A × (Fin d × (Fin d × Fin d))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card A * d ^ 3 := by
      simp only [Fintype.card_prod, Fintype.card_fin, A]
      ring

theorem mckayWormaldDSwitching_reverseNewEdgeBadChoice_p4p8_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          pairingCellMultiplicity q
              (q.1 (z.1.1, z.1.2.1.2)).1
              (q.1 (z.2.1, z.2.2.1.2)).1 ≠ 0} ≤
      Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) * d ^ 3 := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  have hfiber :
      ∀ z :
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            pairingCellMultiplicity q
                (q.1 (z.1.1, z.1.2.1.2)).1
                (q.1 (z.2.1, z.2.2.1.2)).1 ≠ 0},
        Nonempty
          (pairingCellFiber q
            (q.1 (z.1.1.1, z.1.1.2.1.2)).1
            (q.1 (z.1.2.1, z.1.2.2.1.2)).1) := by
    intro z
    rw [← Fintype.card_pos_iff]
    exact Nat.pos_of_ne_zero (by
      simpa [pairingCellMultiplicity] using z.2)
  let choose :
      ∀ z :
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            pairingCellMultiplicity q
                (q.1 (z.1.1, z.1.2.1.2)).1
                (q.1 (z.2.1, z.2.2.1.2)).1 ≠ 0},
        pairingCellFiber q
          (q.1 (z.1.1.1, z.1.1.2.1.2)).1
          (q.1 (z.1.2.1, z.1.2.2.1.2)).1 :=
    fun z => Classical.choice (hfiber z)
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        pairingCellMultiplicity q
            (q.1 (z.1.1, z.1.2.1.2)).1
            (q.1 (z.2.1, z.2.2.1.2)).1 ≠ 0} →
        A × (Fin d × (Fin d × Fin d)) :=
    fun z =>
      (z.1.1,
        ((choose z).1,
          ((q.1 (z.1.2.1, z.1.2.2.1.2)).2,
            z.1.2.2.1.1)))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hfirst : x.1.1 = y.1.1 :=
      congrArg
        (fun r : A × (Fin d × (Fin d × Fin d)) => r.1) h
    have hchoose : (choose x).1 = (choose y).1 :=
      congrArg
        (fun r : A × (Fin d × (Fin d × Fin d)) => r.2.1) h
    have hp8port :
        (q.1 (x.1.2.1, x.1.2.2.1.2)).2 =
          (q.1 (y.1.2.1, y.1.2.2.1.2)).2 :=
      congrArg
        (fun r : A × (Fin d × (Fin d × Fin d)) => r.2.2.1) h
    have hsecondFirstPort : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg
        (fun r : A × (Fin d × (Fin d × Fin d)) => r.2.2.2) h
    have hfirstCell : x.1.1.1 = y.1.1.1 :=
      congrArg (fun r : A => r.1) hfirst
    have hfirstOtherPort : x.1.1.2.1.2 = y.1.1.2.1.2 :=
      congrArg (fun r : A => r.2.1.2) hfirst
    have hp4point :
        (q.1 (x.1.1.1, x.1.1.2.1.2)).1 =
          (q.1 (y.1.1.1, y.1.1.2.1.2)).1 :=
      congrArg (fun r : Fin n × Fin d => (q.1 r).1)
        (Prod.ext hfirstCell hfirstOtherPort)
    have hchosenPoint :
        ((q.1 (x.1.1.1, x.1.1.2.1.2)).1, (choose x).1) =
          ((q.1 (y.1.1.1, y.1.1.2.1.2)).1, (choose y).1) :=
      Prod.ext hp4point hchoose
    have hp8cell :
        (q.1 (x.1.2.1, x.1.2.2.1.2)).1 =
          (q.1 (y.1.2.1, y.1.2.2.1.2)).1 := by
      calc
        (q.1 (x.1.2.1, x.1.2.2.1.2)).1 =
            (q.1 ((q.1 (x.1.1.1, x.1.1.2.1.2)).1, (choose x).1)).1 :=
          (choose x).2.symm
        _ =
            (q.1 ((q.1 (y.1.1.1, y.1.1.2.1.2)).1, (choose y).1)).1 :=
          congrArg (fun r : Fin n × Fin d => (q.1 r).1) hchosenPoint
        _ = (q.1 (y.1.2.1, y.1.2.2.1.2)).1 :=
          (choose y).2
    have hp8point :
        q.1 (x.1.2.1, x.1.2.2.1.2) =
          q.1 (y.1.2.1, y.1.2.2.1.2) :=
      Prod.ext hp8cell hp8port
    have hp7point :
        (x.1.2.1, x.1.2.2.1.2) =
          (y.1.2.1, y.1.2.2.1.2) := by
      calc
        (x.1.2.1, x.1.2.2.1.2) =
            q.1 (q.1 (x.1.2.1, x.1.2.2.1.2)) :=
          (q.property.1 _).symm
        _ = q.1 (q.1 (y.1.2.1, y.1.2.2.1.2)) :=
          congrArg q.1 hp8point
        _ = (y.1.2.1, y.1.2.2.1.2) :=
          q.property.1 _
    have hsecondCell : x.1.2.1 = y.1.2.1 :=
      congrArg (fun r : Fin n × Fin d => r.1) hp7point
    have hsecondOtherPort : x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg (fun r : Fin n × Fin d => r.2) hp7point
    have hsecondPair : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hsecondFirstPort hsecondOtherPort
    have hsecond : x.1.2 = y.1.2 :=
      Prod.ext hsecondCell hsecondPair
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          pairingCellMultiplicity q
              (q.1 (z.1.1, z.1.2.1.2)).1
              (q.1 (z.2.1, z.2.2.1.2)).1 ≠ 0} ≤
        Fintype.card (A × (Fin d × (Fin d × Fin d))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card A * d ^ 3 := by
      simp only [Fintype.card_prod, Fintype.card_fin, A]
      ring

/-- The new-edge-bad reverse initial choices number at most `3 n d (d - 1) d³`. -/
theorem mckayWormaldDSwitching_reverseNewEdgeBadChoice_card_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseNewEdgeBadChoice q z} ≤
      3 * Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) * d ^ 3 := by
  let α := mckayWormaldDSwitchingReverseInitialChoice n d
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let l : α → mckayWormaldDSwitchingLabel n d :=
    fun z => mckayWormaldDSwitchingReverseLabelOfInitialChoice q z
  let b1 : α → Prop := fun z =>
    pairingCellMultiplicity q (l z).p1.1 (l z).p5.1 ≠ 0
  let b2 : α → Prop := fun z =>
    pairingCellMultiplicity q (l z).p2.1 (l z).p6.1 ≠ 0
  let b3 : α → Prop := fun z =>
    pairingCellMultiplicity q (l z).p4.1 (l z).p8.1 ≠ 0
  let S2 : α → Prop := fun z => b2 z ∨ b3 z
  let S1 : α → Prop := fun z => b1 z ∨ S2 z
  have h1 :
      Fintype.card {z : α // b1 z} ≤ Fintype.card A * d ^ 3 := by
    change Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          pairingCellMultiplicity q
              (q.1 (z.1.1, z.1.2.1.1)).1
              (q.1 (z.2.1, z.2.2.1.1)).1 ≠ 0} ≤
      Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) * d ^ 3
    exact mckayWormaldDSwitching_reverseNewEdgeBadChoice_p1p5_le q
  have h2 :
      Fintype.card {z : α // b2 z} ≤ Fintype.card A * d ^ 3 := by
    change Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          pairingCellMultiplicity q z.1.1 z.2.1 ≠ 0} ≤
      Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) * d ^ 3
    exact mckayWormaldDSwitching_reverseNewEdgeBadChoice_p2p6_le q
  have h3 :
      Fintype.card {z : α // b3 z} ≤ Fintype.card A * d ^ 3 := by
    change Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          pairingCellMultiplicity q
              (q.1 (z.1.1, z.1.2.1.2)).1
              (q.1 (z.2.1, z.2.2.1.2)).1 ≠ 0} ≤
      Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) * d ^ 3
    exact mckayWormaldDSwitching_reverseNewEdgeBadChoice_p4p8_le q
  have hu2 :
      Fintype.card {z : α // S2 z} ≤
        Fintype.card {z : α // b2 z} + Fintype.card {z : α // b3 z} := by
    simpa [S2] using Fintype.card_subtype_or b2 b3
  have hu1 :
      Fintype.card {z : α // S1 z} ≤
        Fintype.card {z : α // b1 z} + Fintype.card {z : α // S2 z} := by
    simpa [S1] using Fintype.card_subtype_or b1 S2
  have hunion :
      Fintype.card {z : α // S1 z} ≤
        Fintype.card {z : α // b1 z} + Fintype.card {z : α // b2 z} +
          Fintype.card {z : α // b3 z} := by
    omega
  have hbad :
      ∀ z : α,
        mckayWormaldDSwitchingReverseNewEdgeBadChoice q z →
          S1 z := by
    intro z hz
    change
      (pairingCellMultiplicity q
          (q.1 (z.1.1, z.1.2.1.1)).1
          (q.1 (z.2.1, z.2.2.1.1)).1 ≠ 0) ∨
        (pairingCellMultiplicity q z.1.1 z.2.1 ≠ 0) ∨
          (pairingCellMultiplicity q
            (q.1 (z.1.1, z.1.2.1.2)).1
            (q.1 (z.2.1, z.2.2.1.2)).1 ≠ 0) at hz
    change b1 z ∨ b2 z ∨ b3 z
    exact hz
  have hmono :
      Fintype.card
          {z : α // mckayWormaldDSwitchingReverseNewEdgeBadChoice q z} ≤
        Fintype.card {z : α // S1 z} :=
    Fintype.card_subtype_mono _ _ hbad
  have hsum :
      Fintype.card {z : α // b1 z} + Fintype.card {z : α // b2 z} +
          Fintype.card {z : α // b3 z} ≤
        Fintype.card A * d ^ 3 + Fintype.card A * d ^ 3 +
          Fintype.card A * d ^ 3 := by
    gcongr
  calc
    Fintype.card
        {z : α // mckayWormaldDSwitchingReverseNewEdgeBadChoice q z} ≤
        Fintype.card {z : α // S1 z} := hmono
    _ ≤
        Fintype.card {z : α // b1 z} + Fintype.card {z : α // b2 z} +
          Fintype.card {z : α // b3 z} := hunion
    _ ≤
        Fintype.card A * d ^ 3 + Fintype.card A * d ^ 3 +
          Fintype.card A * d ^ 3 := hsum
    _ = 3 * Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) *
        d ^ 3 := by
      simp only [A]
      ring

/-- For a truncated configuration without triple links, the double-bad reverse initial choices
number at most `6 |DLE| d · n d (d - 1)`, where `DLE` are the double-link endpoints. -/
theorem mckayWormaldDSwitching_reverseDoubleBadChoice_card_le
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseDoubleBadChoice q z} ≤
      6 * Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
        Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
  let α := mckayWormaldDSwitchingReverseInitialChoice n d
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let DE := mckayWormaldDoubleLinkEndpoint q
  let l : α → mckayWormaldDSwitchingLabel n d :=
    fun z => mckayWormaldDSwitchingReverseLabelOfInitialChoice q z
  let b01 : α → Prop := fun z =>
    (l z).p1.1 = (l z).p4.1 ∧
      z.1.1 ≠ (q.1 (z.1.1, z.1.2.1.1)).1
  let b02 : α → Prop := fun z =>
    (l z).p2.1 ≠ (l z).p1.1 ∧
      pairingCellMultiplicity q (l z).p1.1 (l z).p2.1 ≠ 1
  let b03 : α → Prop := fun z =>
    (l z).p2.1 ≠ (l z).p4.1 ∧
      pairingCellMultiplicity q (l z).p2.1 (l z).p4.1 ≠ 1
  let b04 : α → Prop := fun z =>
    (l z).p5.1 = (l z).p8.1 ∧
      z.2.1 ≠ (q.1 (z.2.1, z.2.2.1.1)).1
  let b05 : α → Prop := fun z =>
    (l z).p6.1 ≠ (l z).p5.1 ∧
      pairingCellMultiplicity q (l z).p5.1 (l z).p6.1 ≠ 1
  let b06 : α → Prop := fun z =>
    (l z).p6.1 ≠ (l z).p8.1 ∧
      pairingCellMultiplicity q (l z).p6.1 (l z).p8.1 ≠ 1
  let S05 : α → Prop := fun z => b05 z ∨ b06 z
  let S04 : α → Prop := fun z => b04 z ∨ S05 z
  let S03 : α → Prop := fun z => b03 z ∨ S04 z
  let S02 : α → Prop := fun z => b02 z ∨ S03 z
  let S01 : α → Prop := fun z => b01 z ∨ S02 z
  have h01 :
      Fintype.card {z : α // b01 z} ≤ Fintype.card DE * d * Fintype.card A := by
    simpa [α, l, b01, DE, A,
      mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
      (mckayWormaldDSwitching_reverseCellBadChoice_firstSameSideMate_nonLoop_le
        (q := q) ht htr)
  have h02 :
      Fintype.card {z : α // b02 z} ≤ Fintype.card DE * d * Fintype.card A := by
    simpa [α, l, b02, DE, A] using
      (mckayWormaldDSwitching_reverseDoubleBadChoice_p1p2Multiplicity_le
        ht htr)
  have h03 :
      Fintype.card {z : α // b03 z} ≤ Fintype.card DE * d * Fintype.card A := by
    simpa [α, l, b03, DE, A] using
      (mckayWormaldDSwitching_reverseDoubleBadChoice_p2p4Multiplicity_le
        ht htr)
  have h04 :
      Fintype.card {z : α // b04 z} ≤ Fintype.card DE * d * Fintype.card A := by
    simpa [α, l, b04, DE, A,
      mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
      (mckayWormaldDSwitching_reverseCellBadChoice_secondSameSideMate_nonLoop_le
        (q := q) ht htr)
  have h05 :
      Fintype.card {z : α // b05 z} ≤ Fintype.card DE * d * Fintype.card A := by
    simpa [α, l, b05, DE, A] using
      (mckayWormaldDSwitching_reverseDoubleBadChoice_p5p6Multiplicity_le
        ht htr)
  have h06 :
      Fintype.card {z : α // b06 z} ≤ Fintype.card DE * d * Fintype.card A := by
    simpa [α, l, b06, DE, A] using
      (mckayWormaldDSwitching_reverseDoubleBadChoice_p6p8Multiplicity_le
        ht htr)
  have hu05 :
      Fintype.card {z : α // S05 z} ≤
        Fintype.card {z : α // b05 z} + Fintype.card {z : α // b06 z} := by
    simpa [S05] using Fintype.card_subtype_or b05 b06
  have hu04 :
      Fintype.card {z : α // S04 z} ≤
        Fintype.card {z : α // b04 z} + Fintype.card {z : α // S05 z} := by
    simpa [S04] using Fintype.card_subtype_or b04 S05
  have hu03 :
      Fintype.card {z : α // S03 z} ≤
        Fintype.card {z : α // b03 z} + Fintype.card {z : α // S04 z} := by
    simpa [S03] using Fintype.card_subtype_or b03 S04
  have hu02 :
      Fintype.card {z : α // S02 z} ≤
        Fintype.card {z : α // b02 z} + Fintype.card {z : α // S03 z} := by
    simpa [S02] using Fintype.card_subtype_or b02 S03
  have hu01 :
      Fintype.card {z : α // S01 z} ≤
        Fintype.card {z : α // b01 z} + Fintype.card {z : α // S02 z} := by
    simpa [S01] using Fintype.card_subtype_or b01 S02
  have hunion :
      Fintype.card {z : α // S01 z} ≤
        Fintype.card {z : α // b01 z} + Fintype.card {z : α // b02 z} +
          Fintype.card {z : α // b03 z} + Fintype.card {z : α // b04 z} +
          Fintype.card {z : α // b05 z} + Fintype.card {z : α // b06 z} := by
    omega
  have hbad :
      ∀ z : α,
        mckayWormaldDSwitchingReverseDoubleBadChoice q z →
          S01 z := by
    intro z hz
    change
      ((l z).p2.1 ≠ (l z).p1.1 ∧
          (l z).p1.1 = (l z).p4.1) ∨
        b02 z ∨ b03 z ∨
          ((l z).p6.1 ≠ (l z).p5.1 ∧
            (l z).p5.1 = (l z).p8.1) ∨
              b05 z ∨ b06 z at hz
    change b01 z ∨ b02 z ∨ b03 z ∨ b04 z ∨ b05 z ∨ b06 z
    rcases hz with h | h
    · exact Or.inl ⟨h.2, h.1⟩
    · rcases h with h | h
      · exact Or.inr (Or.inl h)
      · rcases h with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases h with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩)))
          · rcases h with h | h
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hmono :
      Fintype.card
          {z : α // mckayWormaldDSwitchingReverseDoubleBadChoice q z} ≤
        Fintype.card {z : α // S01 z} :=
    Fintype.card_subtype_mono _ _ hbad
  have hsum :
      Fintype.card {z : α // b01 z} + Fintype.card {z : α // b02 z} +
          Fintype.card {z : α // b03 z} + Fintype.card {z : α // b04 z} +
          Fintype.card {z : α // b05 z} + Fintype.card {z : α // b06 z} ≤
        Fintype.card DE * d * Fintype.card A +
          Fintype.card DE * d * Fintype.card A +
          Fintype.card DE * d * Fintype.card A +
          Fintype.card DE * d * Fintype.card A +
          Fintype.card DE * d * Fintype.card A +
          Fintype.card DE * d * Fintype.card A := by
    gcongr
  calc
    Fintype.card
        {z : α // mckayWormaldDSwitchingReverseDoubleBadChoice q z} ≤
        Fintype.card {z : α // S01 z} := hmono
    _ ≤
        Fintype.card {z : α // b01 z} + Fintype.card {z : α // b02 z} +
          Fintype.card {z : α // b03 z} + Fintype.card {z : α // b04 z} +
          Fintype.card {z : α // b05 z} + Fintype.card {z : α // b06 z} := hunion
    _ ≤
        Fintype.card DE * d * Fintype.card A +
          Fintype.card DE * d * Fintype.card A +
          Fintype.card DE * d * Fintype.card A +
          Fintype.card DE * d * Fintype.card A +
          Fintype.card DE * d * Fintype.card A +
          Fintype.card DE * d * Fintype.card A := hsum
    _ = 6 * Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
        Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
      simp only [DE, A]
      ring

/-- For a truncated configuration without triple links, an explicit bound on all bad reverse initial
choices. -/
theorem mckayWormaldDSwitching_reverseBadChoice_card_le
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseBadChoice q z} ≤
      Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) *
          Fintype.card (mckayWormaldDSwitchingOrderedPortPair d) +
        8 * Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) * d ^ 2 +
        3 * Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) * d ^ 3 +
        2 * Fintype.card (mckayWormaldLoopEndpointAll q) *
            Fintype.card (mckayWormaldDSwitchingOrderedPortPair d) *
            Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) +
        6 * Fintype.card (mckayWormaldLoopEndpointAll q) * d *
            Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) +
        8 * Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
            Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let OP := mckayWormaldDSwitchingOrderedPortPair d
  let LE := mckayWormaldLoopEndpointAll q
  let DE := mckayWormaldDoubleLinkEndpoint q
  have hdiag :
      Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseDiagonalBadChoice q z} ≤
        2 * Fintype.card LE * Fintype.card OP * Fintype.card A := by
    simpa [A, OP, LE] using
      mckayWormaldDSwitching_reverseBadChoice_card_diagonal_le q
  have hcell :
      Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseCellBadChoice q z} ≤
        Fintype.card A * Fintype.card OP +
          8 * Fintype.card A * d ^ 2 +
          6 * Fintype.card LE * d * Fintype.card A +
          2 * Fintype.card DE * d * Fintype.card A := by
    simpa [A, OP, LE, DE] using
      mckayWormaldDSwitching_reverseCellBadChoice_card_le ht htr
  have hdouble :
      Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseDoubleBadChoice q z} ≤
        6 * Fintype.card DE * d * Fintype.card A := by
    simpa [A, DE] using
      mckayWormaldDSwitching_reverseDoubleBadChoice_card_le ht htr
  have hnew :
      Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseNewEdgeBadChoice q z} ≤
        3 * Fintype.card A * d ^ 3 := by
    simpa [A] using
      mckayWormaldDSwitching_reverseNewEdgeBadChoice_card_le q
  have hsum :
      Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseDiagonalBadChoice q z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseCellBadChoice q z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseDoubleBadChoice q z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseNewEdgeBadChoice q z} ≤
        2 * Fintype.card LE * Fintype.card OP * Fintype.card A +
          (Fintype.card A * Fintype.card OP +
            8 * Fintype.card A * d ^ 2 +
            6 * Fintype.card LE * d * Fintype.card A +
            2 * Fintype.card DE * d * Fintype.card A) +
          6 * Fintype.card DE * d * Fintype.card A +
          3 * Fintype.card A * d ^ 3 := by
    omega
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseBadChoice q z} ≤
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseDiagonalBadChoice q z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseCellBadChoice q z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseDoubleBadChoice q z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseNewEdgeBadChoice q z} :=
      mckayWormaldDSwitching_reverseBadChoice_card_le_sum q
    _ ≤
        2 * Fintype.card LE * Fintype.card OP * Fintype.card A +
          (Fintype.card A * Fintype.card OP +
            8 * Fintype.card A * d ^ 2 +
            6 * Fintype.card LE * d * Fintype.card A +
            2 * Fintype.card DE * d * Fintype.card A) +
          6 * Fintype.card DE * d * Fintype.card A +
          3 * Fintype.card A * d ^ 3 := hsum
    _ = Fintype.card A * Fintype.card OP +
          8 * Fintype.card A * d ^ 2 +
          3 * Fintype.card A * d ^ 3 +
          2 * Fintype.card LE * Fintype.card OP * Fintype.card A +
          6 * Fintype.card LE * d * Fintype.card A +
          8 * Fintype.card DE * d * Fintype.card A := by
      ring
    _ = Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) *
          Fintype.card (mckayWormaldDSwitchingOrderedPortPair d) +
        8 * Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) * d ^ 2 +
        3 * Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) * d ^ 3 +
        2 * Fintype.card (mckayWormaldLoopEndpointAll q) *
            Fintype.card (mckayWormaldDSwitchingOrderedPortPair d) *
            Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) +
        6 * Fintype.card (mckayWormaldLoopEndpointAll q) * d *
            Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) +
        8 * Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
            Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
      rfl

/-- Lower bound on valid reverse `d`-switchings at a truncated configuration without triple links:
at least `(n d (d - 1))²` minus the bound of `mckayWormaldDSwitching_reverseBadChoice_card_le`. -/
theorem mckayWormaldDSwitching_reverseValidLabel_card_ge_carrier_sub_explicit_badChoice
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    (n * d * (d - 1)) ^ 2 -
        (Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) *
              Fintype.card (mckayWormaldDSwitchingOrderedPortPair d) +
            8 * Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) * d ^ 2 +
            3 * Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) * d ^ 3 +
            2 * Fintype.card (mckayWormaldLoopEndpointAll q) *
                Fintype.card (mckayWormaldDSwitchingOrderedPortPair d) *
                Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) +
            6 * Fintype.card (mckayWormaldLoopEndpointAll q) * d *
                Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) +
            8 * Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
                Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d)) ≤
      Fintype.card
        {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q x} := by
  let α := mckayWormaldDSwitchingReverseInitialChoice n d
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let OP := mckayWormaldDSwitchingOrderedPortPair d
  let LE := mckayWormaldLoopEndpointAll q
  let DE := mckayWormaldDoubleLinkEndpoint q
  let B := {z : α // mckayWormaldDSwitchingReverseBadChoice q z}
  let G := {z : α // ¬ mckayWormaldDSwitchingReverseBadChoice q z}
  have hbad :
      Fintype.card B ≤
        Fintype.card A * Fintype.card OP +
          8 * Fintype.card A * d ^ 2 +
          3 * Fintype.card A * d ^ 3 +
          2 * Fintype.card LE * Fintype.card OP * Fintype.card A +
          6 * Fintype.card LE * d * Fintype.card A +
          8 * Fintype.card DE * d * Fintype.card A := by
    simpa [α, B, A, OP, LE, DE] using
      mckayWormaldDSwitching_reverseBadChoice_card_le ht htr
  have hgood :
      Fintype.card G =
        (n * d * (d - 1)) ^ 2 - Fintype.card B := by
    have h := Fintype.card_subtype_compl
      (fun z : mckayWormaldDSwitchingReverseInitialChoice n d =>
        mckayWormaldDSwitchingReverseBadChoice q z)
    rw [mckayWormaldDSwitchingReverseInitialChoice_card] at h
    simpa [α, B, G] using h
  have hvalid :
      Fintype.card G ≤
        Fintype.card
          {x : mckayWormaldDSwitchingLabel n d //
            mckayWormaldDSwitchingReversePredicate q x} := by
    simpa [α, G] using
      mckayWormaldDSwitching_reverseValidLabel_card_ge_exclusionComplement q
  calc
    (n * d * (d - 1)) ^ 2 -
        (Fintype.card A * Fintype.card OP +
          8 * Fintype.card A * d ^ 2 +
          3 * Fintype.card A * d ^ 3 +
          2 * Fintype.card LE * Fintype.card OP * Fintype.card A +
          6 * Fintype.card LE * d * Fintype.card A +
          8 * Fintype.card DE * d * Fintype.card A) ≤
        (n * d * (d - 1)) ^ 2 - Fintype.card B :=
      Nat.sub_le_sub_left hbad _
    _ = Fintype.card G := hgood.symm
    _ ≤ Fintype.card
        {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q x} := hvalid

/-- Summed over the double-link predecessor of a class `i` with no triple links, the number of valid
reverse `d`-switchings is at least the class size times `(n d (d - 1))²` minus the explicit
bad-choice bound with `2 ℓ` loop endpoints and `4 (δ - 1)` double-link endpoints. -/
theorem mckayWormaldDSwitching_reverseClassFiber_card_ge_validLabels
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) *
        ((n * d * (d - 1)) ^ 2 -
          (n * d * (d - 1) * (d * (d - 1)) +
            8 * (n * d * (d - 1)) * d ^ 2 +
            3 * (n * d * (d - 1)) * d ^ 3 +
            2 * (2 * i.1.1) * (d * (d - 1)) *
              (n * d * (d - 1)) +
            6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
            8 * (4 * (i.2.1.1 - 1)) * d *
              (n * d * (d - 1)))) ≤
      ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {x : mckayWormaldDSwitchingLabel n d //
            mckayWormaldDSwitchingReversePredicate q.1.1 x} := by
  have hterm : ∀ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      (n * d * (d - 1)) ^ 2 -
          (n * d * (d - 1) * (d * (d - 1)) +
            8 * (n * d * (d - 1)) * d ^ 2 +
            3 * (n * d * (d - 1)) * d ^ 3 +
            2 * (2 * i.1.1) * (d * (d - 1)) *
              (n * d * (d - 1)) +
            6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
            8 * (4 * (i.2.1.1 - 1)) * d *
              (n * d * (d - 1))) ≤
        Fintype.card
          {x : mckayWormaldDSwitchingLabel n d //
            mckayWormaldDSwitchingReversePredicate q.1.1 x} := by
    intro q
    have htrPred :=
      mckayWormaldConfigurationClass_tripleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have htr : mckayWormaldTripleLinkCount q.1.1 = 0 := by
      simpa [mckayWormaldClassIndexDoublePred, hzero] using htrPred
    have hloopCount :=
      mckayWormaldConfigurationClass_loopCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have hdoubleCount :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have hloopEndpoint :
        Fintype.card (mckayWormaldLoopEndpointAll q.1.1) =
          2 * i.1.1 := by
      calc
        Fintype.card (mckayWormaldLoopEndpointAll q.1.1) =
            2 * mckayWormaldLoopPairCount q.1.1 :=
          mckayWormaldLoopEndpointAll_card q.1.1
        _ = 2 * i.1.1 := by
          simpa [mckayWormaldClassIndexDoublePred] using
            congrArg (fun x : ℕ => 2 * x) hloopCount
    have hdoubleEndpoint :
        Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
          4 * (i.2.1.1 - 1) := by
      calc
        Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
            4 * mckayWormaldDoubleLinkCount q.1.1 :=
          mckayWormaldDoubleLinkEndpoint_card q.1.1
        _ = 4 * (i.2.1.1 - 1) := by
          simpa [mckayWormaldClassIndexDoublePred] using
            congrArg (fun x : ℕ => 4 * x) hdoubleCount
    have hbound :=
      mckayWormaldDSwitching_reverseValidLabel_card_ge_carrier_sub_explicit_badChoice
        q.1.2 htr
    rw [mckayWormaldDSwitchingOrderedSameCellPair_card,
      mckayWormaldDSwitchingOrderedPortPair_card,
      hloopEndpoint, hdoubleEndpoint] at hbound
    exact hbound
  calc
    Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) *
        ((n * d * (d - 1)) ^ 2 -
          (n * d * (d - 1) * (d * (d - 1)) +
            8 * (n * d * (d - 1)) * d ^ 2 +
            3 * (n * d * (d - 1)) * d ^ 3 +
            2 * (2 * i.1.1) * (d * (d - 1)) *
              (n * d * (d - 1)) +
            6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
            8 * (4 * (i.2.1.1 - 1)) * d *
              (n * d * (d - 1)))) =
        ∑ _q : mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i),
          ((n * d * (d - 1)) ^ 2 -
            (n * d * (d - 1) * (d * (d - 1)) +
              8 * (n * d * (d - 1)) * d ^ 2 +
              3 * (n * d * (d - 1)) * d ^ 3 +
              2 * (2 * i.1.1) * (d * (d - 1)) *
                (n * d * (d - 1)) +
              6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
              8 * (4 * (i.2.1.1 - 1)) * d *
                (n * d * (d - 1)))) := by
      simp
    _ ≤ ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {x : mckayWormaldDSwitchingLabel n d //
            mckayWormaldDSwitchingReversePredicate q.1.1 x} := by
      apply Finset.sum_le_sum
      intro q hq
      exact hterm q

/-- Summed over the double-link predecessor class, the number of valid reverse `d`-switchings is at
most the class size times `(n d (d - 1))²`. -/
theorem mckayWormaldDSwitching_reverseClassFiber_card_le_initialChoices
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card {x : mckayWormaldDSwitchingLabel n d //
        mckayWormaldDSwitchingReversePredicate q.1.1 x}) ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (n * d * (d - 1)) ^ 2 := by
  have hterm : ∀ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card {x : mckayWormaldDSwitchingLabel n d //
        mckayWormaldDSwitchingReversePredicate q.1.1 x} ≤
        (n * d * (d - 1)) ^ 2 := by
    intro q
    calc
      Fintype.card {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q.1.1 x} ≤
          Fintype.card (mckayWormaldDSwitchingReverseInitialChoice n d) :=
        mckayWormaldDSwitching_reverseLabelFiber_card_le_initialChoices
          (q := q.1.1)
      _ = (n * d * (d - 1)) ^ 2 :=
        mckayWormaldDSwitchingReverseInitialChoice_card n d
  calc
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card {x : mckayWormaldDSwitchingLabel n d //
        mckayWormaldDSwitchingReversePredicate q.1.1 x}) ≤
        ∑ _q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          (n * d * (d - 1)) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      exact hterm q
    _ = Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) *
        (n * d * (d - 1)) ^ 2 := by
      simp

/-- Incidence upper bound for `0 < δ` and no triple links: `|C_i|` times the forward lower bound is
at most `|C_{i'}| (n d (d - 1))²`, where `i' = mckayWormaldClassIndexDoublePred i`. -/
theorem mckayWormaldDSwitching_adjacentClass_incidence_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (hzero : i.2.2.1 = 0) :
    Fintype.card (mckayWormaldConfigurationClass i) *
        (4 * i.2.1.1 *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1)^2 -
          (11 * (4 * i.2.1.1) * d *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
            4 * (4 * i.2.1.1) * d ^ 2 *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1))) ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (n * d * (d - 1)) ^ 2 := by
  calc
    Fintype.card (mckayWormaldConfigurationClass i) *
          (4 * i.2.1.1 *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1)^2 -
            (11 * (4 * i.2.1.1) * d *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
              4 * (4 * i.2.1.1) * d ^ 2 *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1))) ≤
        ∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {x : mckayWormaldDSwitchingLabel n d //
              mckayWormaldDSwitchingForwardPredicate p.1.1 x} :=
      mckayWormaldDSwitching_forwardClassFiber_card_ge_validLabels i hzero
    _ =
        ∑ q : mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i),
          Fintype.card
            {x : mckayWormaldDSwitchingLabel n d //
              mckayWormaldDSwitchingReversePredicate q.1.1 x} :=
      mckayWormaldDSwitching_classFiber_card_eq_sum i hi
    _ ≤ Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) *
        (n * d * (d - 1)) ^ 2 :=
      mckayWormaldDSwitching_reverseClassFiber_card_le_initialChoices i

/-- The forward lower bound `4 δ R² - (11 · 4 δ d R + 4 · 4 δ d² R)`, with `R = n d - 2 ℓ - 4 δ`,
is positive when `0 < δ` and `11 d + 4 d² < R`. -/
theorem mckayWormaldDSwitching_forwardBound_pos_of_residual_large
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (hres : 11 * d + 4 * d ^ 2 <
      n * d - 2 * i.1.1 - 4 * i.2.1.1) :
    0 <
      (4 * i.2.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 -
        (11 * (4 * i.2.1.1) * d * (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
          4 * (4 * i.2.1.1) * d ^ 2 *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1)) : ℕ) := by
  let R : ℕ := n * d - 2 * i.1.1 - 4 * i.2.1.1
  change 11 * d + 4 * d ^ 2 < R at hres
  have hR : 0 < R := lt_of_le_of_lt (Nat.zero_le _) hres
  have hmul : R * (11 * d + 4 * d ^ 2) < R * R :=
    Nat.mul_lt_mul_of_pos_left hres hR
  have hmul' : (4 * i.2.1.1) * (R * (11 * d + 4 * d ^ 2)) <
      (4 * i.2.1.1) * (R * R) :=
    Nat.mul_lt_mul_of_pos_left hmul (by omega)
  have herror :
      11 * (4 * i.2.1.1) * d * R + 4 * (4 * i.2.1.1) * d ^ 2 * R <
        4 * i.2.1.1 * R ^ 2 := by
    calc
      11 * (4 * i.2.1.1) * d * R + 4 * (4 * i.2.1.1) * d ^ 2 * R =
          (4 * i.2.1.1) * (R * (11 * d + 4 * d ^ 2)) := by ring
      _ < (4 * i.2.1.1) * (R * R) := hmul'
      _ = 4 * i.2.1.1 * R ^ 2 := by ring
  dsimp [R] at herror ⊢
  exact Nat.sub_pos_of_lt herror

/-- Upper bound on the class ratio of the `d`-switching: for `0 < δ`, no triple links, a non-empty
class `i` and `11 d + 4 d² < R`, `|C_i| / |C_{i'}|` is at most `(n d (d - 1))²` divided by the
forward lower bound, where `i' = mckayWormaldClassIndexDoublePred i`. -/
theorem mckayWormaldDSwitching_adjacentClass_ratio_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (hzero : i.2.2.1 = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hres : 11 * d + 4 * d ^ 2 <
      n * d - 2 * i.1.1 - 4 * i.2.1.1) :
    (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ) ≤
      ((n * d * (d - 1)) ^ 2 : ℕ) /
        ((4 * i.2.1.1 *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1)^2 -
          (11 * (4 * i.2.1.1) * d *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
            4 * (4 * i.2.1.1) * d ^ 2 *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1))) : ℕ) := by
  have hforward :=
    mckayWormaldDSwitching_forwardBound_pos_of_residual_large i hi hres
  have hinc :=
    mckayWormaldDSwitching_adjacentClass_incidence_le i hi hzero
  have hleft :
      0 <
        Fintype.card (mckayWormaldConfigurationClass i) *
          (4 * i.2.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1)^2 -
            (11 * (4 * i.2.1.1) * d *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
              4 * (4 * i.2.1.1) * d ^ 2 *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1))) :=
    Nat.mul_pos hcard hforward
  have hright :
      0 <
        Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexDoublePred i)) *
          (n * d * (d - 1)) ^ 2 :=
    lt_of_lt_of_le hleft hinc
  have hpred :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) := by
    by_contra h
    have hpred0 :
        Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexDoublePred i)) = 0 :=
      Nat.eq_zero_of_not_pos h
    simp [hpred0] at hright
  have hincR :
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          ((4 * i.2.1.1 *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1)^2 -
            (11 * (4 * i.2.1.1) * d *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
              4 * (4 * i.2.1.1) * d ^ 2 *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1)) : ℕ) : ℝ) ≤
        (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexDoublePred i)) : ℝ) *
          ((n * d * (d - 1)) ^ 2 : ℕ) := by
    exact_mod_cast hinc
  have hpredR :
      (0 : ℝ) <
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ) := by
    exact_mod_cast hpred
  have hforwardR :
      (0 : ℝ) <
        ((4 * i.2.1.1 *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1)^2 -
          (11 * (4 * i.2.1.1) * d *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
            4 * (4 * i.2.1.1) * d ^ 2 *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1)) : ℕ) : ℝ) := by
    exact_mod_cast hforward
  apply (div_le_div_iff₀ hpredR hforwardR).2
  calc
    (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          ((4 * i.2.1.1 *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1)^2 -
            (11 * (4 * i.2.1.1) * d *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
              4 * (4 * i.2.1.1) * d ^ 2 *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1)) : ℕ) : ℝ) ≤
        (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexDoublePred i)) : ℝ) *
          ((n * d * (d - 1)) ^ 2 : ℕ) := hincR
    _ = ((n * d * (d - 1)) ^ 2 : ℕ) *
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexDoublePred i)) : ℝ) := by ring

/-- Incidence lower bound for `0 < δ` and no triple links: `|C_{i'}|` times the reverse lower bound
is at most `|C_i| · 4 δ R²`, where `i' = mckayWormaldClassIndexDoublePred i`. -/
theorem mckayWormaldDSwitching_adjacentClass_incidence_ge
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (hzero : i.2.2.1 = 0) :
    Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) *
        ((n * d * (d - 1)) ^ 2 -
          (n * d * (d - 1) * (d * (d - 1)) +
            8 * (n * d * (d - 1)) * d ^ 2 +
            3 * (n * d * (d - 1)) * d ^ 3 +
            2 * (2 * i.1.1) * (d * (d - 1)) *
              (n * d * (d - 1)) +
            6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
            8 * (4 * (i.2.1.1 - 1)) * d *
              (n * d * (d - 1)))) ≤
      Fintype.card (mckayWormaldConfigurationClass i) *
        (4 * i.2.1.1 *
          (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2) := by
  calc
    Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) *
        ((n * d * (d - 1)) ^ 2 -
          (n * d * (d - 1) * (d * (d - 1)) +
            8 * (n * d * (d - 1)) * d ^ 2 +
            3 * (n * d * (d - 1)) * d ^ 3 +
            2 * (2 * i.1.1) * (d * (d - 1)) *
              (n * d * (d - 1)) +
            6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
            8 * (4 * (i.2.1.1 - 1)) * d *
              (n * d * (d - 1)))) ≤
        ∑ q : mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i),
          Fintype.card
            {x : mckayWormaldDSwitchingLabel n d //
              mckayWormaldDSwitchingReversePredicate q.1.1 x} :=
      mckayWormaldDSwitching_reverseClassFiber_card_ge_validLabels i hzero
    _ =
        ∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {x : mckayWormaldDSwitchingLabel n d //
              mckayWormaldDSwitchingForwardPredicate p.1.1 x} :=
      (mckayWormaldDSwitching_classFiber_card_eq_sum i hi).symm
    _ ≤ Fintype.card (mckayWormaldConfigurationClass i) *
        (4 * i.2.1.1 *
          (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2) :=
      mckayWormaldDSwitching_forwardClassFiber_card_le_initialChoices i hzero

/-- Lower bound on the class ratio of the `d`-switching: for `0 < δ`, no triple links, a non-empty
predecessor class and `0 < 4 δ R²`, the reverse lower bound divided by `4 δ R²` is at most
`|C_i| / |C_{i'}|`. -/
theorem mckayWormaldDSwitching_adjacentClass_ratio_ge
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (hzero : i.2.2.1 = 0)
    (hpred :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)))
    (hforward :
      0 < 4 * i.2.1.1 *
        (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2) :
    (((n * d * (d - 1)) ^ 2 -
        (n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          3 * (n * d * (d - 1)) * d ^ 3 +
          2 * (2 * i.1.1) * (d * (d - 1)) *
            (n * d * (d - 1)) +
          6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
          8 * (4 * (i.2.1.1 - 1)) * d *
            (n * d * (d - 1))) : ℕ) : ℝ) /
        ((4 * i.2.1.1 *
          (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) ≤
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ) := by
  have hinc :=
    mckayWormaldDSwitching_adjacentClass_incidence_ge i hi hzero
  have hincR :
      (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ) *
          (((n * d * (d - 1)) ^ 2 -
            (n * d * (d - 1) * (d * (d - 1)) +
              8 * (n * d * (d - 1)) * d ^ 2 +
              3 * (n * d * (d - 1)) * d ^ 3 +
              2 * (2 * i.1.1) * (d * (d - 1)) *
                (n * d * (d - 1)) +
              6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
              8 * (4 * (i.2.1.1 - 1)) * d *
                (n * d * (d - 1))) : ℕ) : ℝ) ≤
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          ((4 * i.2.1.1 *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hinc
  have hpredR :
      (0 : ℝ) <
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ) := by
    exact_mod_cast hpred
  have hforwardR :
      (0 : ℝ) <
        ((4 * i.2.1.1 *
          (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hforward
  apply (div_le_div_iff₀ hforwardR hpredR).2
  calc
    (((n * d * (d - 1)) ^ 2 -
        (n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          3 * (n * d * (d - 1)) * d ^ 3 +
          2 * (2 * i.1.1) * (d * (d - 1)) *
            (n * d * (d - 1)) +
          6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
          8 * (4 * (i.2.1.1 - 1)) * d *
            (n * d * (d - 1))) : ℕ) : ℝ) *
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ) =
      (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ) *
        (((n * d * (d - 1)) ^ 2 -
          (n * d * (d - 1) * (d * (d - 1)) +
            8 * (n * d * (d - 1)) * d ^ 2 +
            3 * (n * d * (d - 1)) * d ^ 3 +
            2 * (2 * i.1.1) * (d * (d - 1)) *
              (n * d * (d - 1)) +
            6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
            8 * (4 * (i.2.1.1 - 1)) * d *
              (n * d * (d - 1))) : ℕ) : ℝ) := by ring
    _ ≤ (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          ((4 * i.2.1.1 *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) := hincR

end
end
end Games.FeigeKilian
