import Games.FeigeKilian.McKayWormald.Truncation.NoTripleComplement
import Games.FeigeKilian.McKayWormald.Loops.DoubleLoopPatterns
import Games.FeigeKilian.McKayWormald.TripleLinks.QuadrupleLinkPatterns

/-!
# McKay--Wormald: covering the excluded pairings by three events

A pairing that is not truncated, or is truncated but has a triple link, contains two loops at
one vertex (`twoLoopsInCell`), four parallel links between two distinct vertices
(`fourParallelLinksInDistinctCells`), or three parallel links between two distinct vertices
(`threeParallelLinksInDistinctCells`). This file proves the two pointwise implications and the
resulting cardinality bound. For the loop case: the diagonal multiplicity at `v` counts
half-edges at `v` paired within `v`; the pairing restricts to a fixed-point-free involution on
them, so three of them give two disjoint loops.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- If at least three half-edges at `v` are paired with half-edges at `v`, the pairing has two
loops at `v`. -/
theorem mckayWormaldDiagonalMultiplicity_implies_twoLoopsInCell
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)} {v : Fin n}
    (hmult : 3 ≤ pairingCellMultiplicity p v v) :
    twoLoopsInCell p := by
  let m : pairingCellFiber p v v → pairingCellFiber p v v := fun x =>
    ⟨(p.1 (v, x.1)).2, by
      have hpair : (v, (p.1 (v, x.1)).2) = p.1 (v, x.1) := by
        apply Prod.ext
        · exact x.2.symm
        · rfl
      rw [hpair, p.property.1]⟩
  have hm : Function.Involutive m := by
    intro x
    apply Subtype.ext
    change (p.1 (v, (p.1 (v, x.1)).2)).2 = x.1
    have hpair : (v, (p.1 (v, x.1)).2) = p.1 (v, x.1) := by
      apply Prod.ext
      · exact x.2.symm
      · rfl
    rw [hpair]
    exact congrArg Prod.snd (p.property.1 (v, x.1))
  have hmfree : ∀ x, m x ≠ x := by
    intro x hx
    apply p.property.2 (v, x.1)
    apply Prod.ext
    · exact x.2
    · exact congrArg Subtype.val hx
  let e : Fin (pairingCellMultiplicity p v v) ≃ pairingCellFiber p v v := by
    apply Fintype.equivOfCardEq
    exact Fintype.card_fin _
  let f : Fin 3 → pairingCellFiber p v v := fun i =>
    e (Fin.castLE hmult i)
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.castLE_injective hmult
    exact e.injective hij
  have build : ∀ x y : pairingCellFiber p v v, y ≠ x → y ≠ m x →
      twoLoopsInCell p := by
    intro x y hyx hym
    have hxm : x ≠ m x := Ne.symm (hmfree x)
    have hxy : x ≠ y := hyx.symm
    have hxmy : x ≠ m y := by
      intro h
      have hmx_y : m x = y := by
        calc
          m x = m (m y) := congrArg m h
          _ = y := hm y
      exact hym hmx_y.symm
    have hmxy : m x ≠ m y := by
      intro h
      have hxy' : x = y := by
        calc
          x = m (m x) := (hm x).symm
          _ = m (m y) := congrArg m h
          _ = y := hm y
      exact hyx hxy'.symm
    have hymmy : y ≠ m y := Ne.symm (hmfree y)
    let q : Fin 4 → pairingCellFiber p v v := ![x, m x, y, m y]
    have hq : Function.Injective q := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [q]
    let F : Fin 4 → Fin d := fun i => (q i).1
    have hF : Function.Injective F := by
      intro i j hij
      apply hq
      apply Subtype.ext
      exact hij
    have hxpair : p.1 (v, x.1) = (v, (m x).1) := by
      apply Prod.ext
      · exact x.2
      · rfl
    have hypair : p.1 (v, y.1) = (v, (m y).1) := by
      apply Prod.ext
      · exact y.2
      · rfl
    refine ⟨v, F, hF, ?_, ?_⟩
    · simpa [F, q] using hxpair
    · simpa [F, q] using hypair
  let x := f 0
  by_cases hmx : m x = f 1
  · let y := f 2
    have hyx : y ≠ x := by
      intro h
      have hidx : (2 : Fin 3) = 0 := hf (by simpa [x, y] using h)
      have hidx' := congrArg Fin.val hidx
      omega
    have hym : y ≠ m x := by
      intro h
      have hidx : (2 : Fin 3) = 1 := hf (by
        calc
          f 2 = m x := h
          _ = f 1 := hmx)
      have hidx' := congrArg Fin.val hidx
      omega
    exact build x y hyx hym
  · let y := f 1
    have hyx : y ≠ x := by
      intro h
      have hidx : (1 : Fin 3) = 0 := hf (by simpa [x, y] using h)
      have hidx' := congrArg Fin.val hidx
      omega
    have hym : y ≠ m x := by
      intro h
      exact hmx h.symm
    exact build x y hyx hym

/-- If at least four half-edges at `u` are paired with half-edges at `v ≠ u`, the pairing has four
parallel links between `u` and `v`. -/
theorem mckayWormaldOffDiagonalMultiplicity_implies_fourParallelLinksInDistinctCells
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    {u v : Fin n} (huv : u < v)
    (hmult : 4 ≤ pairingCellMultiplicity p u v) :
    fourParallelLinksInDistinctCells p := by
  let e : Fin (pairingCellMultiplicity p u v) ≃ pairingCellFiber p u v := by
    apply Fintype.equivOfCardEq
    exact Fintype.card_fin _
  let f : Fin 4 → Fin d := fun i =>
    (e (Fin.castLE hmult i)).1
  let g : Fin 4 → Fin d := fun i =>
    (p.1 (u, f i)).2
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.castLE_injective hmult
    apply e.injective
    apply Subtype.ext
    exact hij
  have hg : Function.Injective g := by
    intro i j hij
    have hpoint : p.1 (u, f i) = p.1 (u, f j) := by
      apply Prod.ext
      · exact (e (Fin.castLE hmult i)).2.trans
          (e (Fin.castLE hmult j)).2.symm
      · exact hij
    have hsource := (Function.Involutive.injective p.property.1) hpoint
    apply hf
    exact congrArg Prod.snd hsource
  refine ⟨u, v, f, g, ne_of_lt huv, hf, hg, ?_⟩
  intro i
  apply Prod.ext
  · exact (e (Fin.castLE hmult i)).2
  · rfl

/-- The number of non-truncated pairings plus the number of truncated pairings with a triple link
is at most the number of pairings with two loops at a vertex plus those with four parallel links
plus those with three parallel links. -/
theorem mckayWormaldExcludedCarrier_card_le_event_sum (n d : ℕ) :
    Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
      ¬ mckayWormaldTruncated p} +
        Fintype.card {p : mckayWormaldTruncatedCarrier n d //
          mckayWormaldTripleLinkCount p.1 ≠ 0} ≤
      Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
        twoLoopsInCell p} +
        Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
          fourParallelLinksInDistinctCells p} +
        Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
          threeParallelLinksInDistinctCells p} := by
  let A := {p : FinitePairingOn (Fin n × Fin d) //
    ¬ mckayWormaldTruncated p}
  let B := {p : mckayWormaldTruncatedCarrier n d //
    mckayWormaldTripleLinkCount p.1 ≠ 0}
  let U := {p : FinitePairingOn (Fin n × Fin d) //
    twoLoopsInCell p ∨ fourParallelLinksInDistinctCells p}
  have hcover : ∀ p : A, twoLoopsInCell p.1 ∨
      fourParallelLinksInDistinctCells p.1 := by
    intro p
    rcases mckayWormald_not_truncated_implies_high_multiplicity_case p.2 with hdiag | hoff
    · rcases hdiag with ⟨v, hmult⟩
      exact Or.inl (mckayWormaldDiagonalMultiplicity_implies_twoLoopsInCell hmult)
    · rcases hoff with ⟨u, v, huv, hmult⟩
      exact Or.inr
        (mckayWormaldOffDiagonalMultiplicity_implies_fourParallelLinksInDistinctCells
          huv hmult)
  let f : A → U := fun p => ⟨p.1, hcover p⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    simpa [f] using congrArg Subtype.val hxy
  have hA : Fintype.card A ≤ Fintype.card U :=
    Fintype.card_le_of_injective f hf
  have hU :
      Fintype.card U ≤
        Fintype.card {p : FinitePairingOn (Fin n × Fin d) // twoLoopsInCell p} +
          Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
            fourParallelLinksInDistinctCells p} := by
    simpa [U] using
      (Fintype.card_subtype_or
        (fun p : FinitePairingOn (Fin n × Fin d) => twoLoopsInCell p)
        (fun p : FinitePairingOn (Fin n × Fin d) =>
          fourParallelLinksInDistinctCells p))
  let g : B → {p : FinitePairingOn (Fin n × Fin d) //
      threeParallelLinksInDistinctCells p} := fun p =>
    ⟨p.1.1,
      @mckayWormaldPositiveTriple_implies_threeParallelLinksInDistinctCells n d p p.2⟩
  have hg : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    simpa [g] using congrArg Subtype.val hxy
  have hB : Fintype.card B ≤
      Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
        threeParallelLinksInDistinctCells p} :=
    Fintype.card_le_of_injective g hg
  have hAU : Fintype.card A ≤
      Fintype.card {p : FinitePairingOn (Fin n × Fin d) // twoLoopsInCell p} +
        Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
          fourParallelLinksInDistinctCells p} :=
    hA.trans hU
  have hsum := Nat.add_le_add hAU hB
  simpa [A, B] using hsum

end
end
end Games.FeigeKilian
