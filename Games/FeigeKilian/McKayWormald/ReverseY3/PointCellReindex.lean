import Games.FeigeKilian.McKayWormald.DoubleLinks.SwitchingAverage

/-!
# McKay--Wormald: point-to-cell reindexing of the reverse `Y₃` count

This file proves the first finite reindexing in the reverse part of Lemma 4.4 (Section 4).  The
reverse `Y₃` condition is the union of two raw conditions, `mckayWormaldDSwitchingReverseY3P1P5Raw`
(on the mates of the first ports of the two ordered same-cell pairs) and
`mckayWormaldDSwitchingReverseY3P4P8Raw` (on the mates of the second ports).  For each, the count
keeps the pairing, the first ordered same-cell pair, and the cell of the relevant mate, and the
resulting cell aggregate is exact.  Summed over a configuration class with no loops and no
triple links, the two raw counts have an explicit closed form, and inclusion--exclusion relates
them to the reverse `Y₃` count.  The clean-overlap and `Y₁` exclusions are bounded separately
(see `mckayWormaldDSwitchingReverseY3CleanOverlap`).
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The first raw reverse `Y₃` condition: the mates of the first ports of the two ordered same-cell
pairs of `z` lie in cells joined by at least one pair of `q`. -/
def mckayWormaldDSwitchingReverseY3P1P5Raw
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) : Prop :=
  pairingCellMultiplicity q
    (q.1 (z.1.1, z.1.2.1.1)).1
    (q.1 (z.2.1, z.2.2.1.1)).1 ≠ 0

/-- The cell aggregate for the first raw `Y₃` condition: over ordered same-cell pairs `a`, the
number of cells joined to the cell of the mate of `a`'s first port, times `d * (d - 1)` (the
choices of the second ordered pair within a cell). -/
def mckayWormaldDSwitchingReverseY3P1P5CellAggregate
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) : ℕ :=
  ∑ a : mckayWormaldDSwitchingOrderedSameCellPair n d,
    Fintype.card
      {v : Fin n // pairingCellMultiplicity q
          (q.1 (a.1, a.2.1.1)).1 v ≠ 0} * (d * (d - 1))

/-- The number of choices satisfying the first raw `Y₃` condition equals its cell aggregate. -/
theorem mckayWormaldDSwitchingReverseY3P1P5Raw_card_eq_cellAggregate
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P1P5Raw q z} =
      mckayWormaldDSwitchingReverseY3P1P5CellAggregate q := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let R := mckayWormaldDSwitchingReverseInitialChoice n d
  let e : {z : R // mckayWormaldDSwitchingReverseY3P1P5Raw q z} ≃
      Σ a : A, {b : A //
        pairingCellMultiplicity q
          (q.1 (a.1, a.2.1.1)).1
          (q.1 (b.1, b.2.1.1)).1 ≠ 0} :=
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
      invFun := fun z => ⟨(z.1, z.2.1), z.2.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        rfl }
  have hfiber : ∀ a : A,
      Fintype.card
          {b : A //
            pairingCellMultiplicity q
              (q.1 (a.1, a.2.1.1)).1
              (q.1 (b.1, b.2.1.1)).1 ≠ 0} =
        Fintype.card
          {v : Fin n // pairingCellMultiplicity q
            (q.1 (a.1, a.2.1.1)).1 v ≠ 0} * (d * (d - 1)) := by
    intro a
    let x : Fin n := (q.1 (a.1, a.2.1.1)).1
    let f : A → Fin n := fun b => (q.1 (b.1, b.2.1.1)).1
    let B := {b : A // pairingCellMultiplicity q x (f b) ≠ 0}
    let V := {v : Fin n // pairingCellMultiplicity q x v ≠ 0}
    let U : V → Type := fun v => {b : A // f b = v.1}
    let esigma : B ≃ Σ v : V, U v :=
      { toFun := fun b => ⟨⟨f b.1, b.2⟩, ⟨b.1, rfl⟩⟩
        invFun := fun z => ⟨z.2.1, by
          have hz : f z.2.1 = z.1.1 := z.2.2
          rw [hz]
          exact z.1.2⟩
        left_inv := by
          intro b
          apply Subtype.ext
          rfl
        right_inv := by
          rintro ⟨v, b⟩
          apply Sigma.subtype_ext (Subtype.ext b.2)
          rfl }
    have hU : ∀ v : V, Fintype.card (U v) = d * (d - 1) := by
      intro v
      let W := {u : Fin n × Fin d // (q.1 u).1 = v.1}
      let ew : W ≃ {u : Fin n × Fin d // u.1 = v.1} :=
        { toFun := fun u => ⟨q.1 u.1, u.2⟩
          invFun := fun u => ⟨q.1 u.1, by
            calc
              (q.1 (q.1 u.1)).1 = u.1.1 :=
                congrArg Prod.fst (q.property.1 u.1)
              _ = v.1 := u.2⟩
          left_inv := by
            intro u
            apply Subtype.ext
            exact q.property.1 u.1
          right_inv := by
            intro u
            apply Subtype.ext
            exact q.property.1 u.1 }
      let ek : {u : Fin n × Fin d // u.1 = v.1} ≃ Fin d :=
        { toFun := fun u => u.1.2
          invFun := fun j => ⟨(v.1, j), rfl⟩
          left_inv := by
            intro u
            apply Subtype.ext
            exact Prod.ext u.2.symm rfl
          right_inv := by
            intro j
            rfl }
      have hW : Fintype.card W = d := by
        rw [Fintype.card_congr ew, Fintype.card_congr ek]
        simp
      let e2 : U v ≃
          Σ u : W, {j : Fin d // j ≠ u.1.2} :=
        { toFun := fun b =>
              ⟨⟨(b.1.1, b.1.2.1.1), by
                simpa [f] using b.2⟩,
              ⟨b.1.2.1.2, b.1.2.2.symm⟩⟩
          invFun := fun z =>
            ⟨⟨z.1.1.1,
                ⟨(z.1.1.2, z.2.1), z.2.2.symm⟩⟩, z.1.2⟩
          left_inv := by
            intro b
            apply Subtype.ext
            rfl
          right_inv := by
            rintro ⟨u, j⟩
            apply Sigma.subtype_ext (by rfl)
            rfl }
      have hport : ∀ u : W,
          Fintype.card {j : Fin d // j ≠ u.1.2} = d - 1 := by
        intro u
        have hcomp := Fintype.card_subtype_compl
          (fun j : Fin d => j = u.1.2)
        have hone : Fintype.card {j : Fin d // j = u.1.2} = 1 := by
          exact Fintype.card_congr
            (mckayWormaldDSwitchingEqualPortEquiv u.1.2) |>.trans
              (Fintype.card_punit)
        simpa only [Fintype.card_fin, hone] using hcomp
      rw [Fintype.card_congr e2, Fintype.card_sigma]
      calc
        (∑ u : W, Fintype.card {j : Fin d // j ≠ u.1.2}) =
            ∑ _u : W, (d - 1) := by
          simp_rw [hport]
        _ = Fintype.card W * (d - 1) := by
          simp only [Finset.sum_const, Finset.card_univ]
          simp
        _ = d * (d - 1) := by rw [hW]
    rw [Fintype.card_congr esigma, Fintype.card_sigma]
    calc
      (∑ v : V, Fintype.card (U v)) =
          ∑ _v : V, d * (d - 1) := by
        apply Finset.sum_congr rfl
        intro v hv
        exact hU v
      _ = Fintype.card V * (d * (d - 1)) := by simp
  rw [Fintype.card_congr e, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro a ha
  exact hfiber a

/-- The second raw reverse `Y₃` condition: the mates of the second ports of the two ordered
same-cell pairs of `z` lie in cells joined by at least one pair of `q`. -/
def mckayWormaldDSwitchingReverseY3P4P8Raw
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) : Prop :=
  pairingCellMultiplicity q
    (q.1 (z.1.1, z.1.2.1.2)).1
    (q.1 (z.2.1, z.2.2.1.2)).1 ≠ 0

/-- The cell aggregate for the second raw `Y₃` condition, defined as
`mckayWormaldDSwitchingReverseY3P1P5CellAggregate` with the second port in place of the first. -/
def mckayWormaldDSwitchingReverseY3P4P8CellAggregate
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) : ℕ :=
  ∑ a : mckayWormaldDSwitchingOrderedSameCellPair n d,
    Fintype.card
      {v : Fin n // pairingCellMultiplicity q
          (q.1 (a.1, a.2.1.2)).1 v ≠ 0} * (d * (d - 1))

/-- The number of choices satisfying the second raw `Y₃` condition equals its cell aggregate. -/
theorem mckayWormaldDSwitchingReverseY3P4P8Raw_card_eq_cellAggregate
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P4P8Raw q z} =
      mckayWormaldDSwitchingReverseY3P4P8CellAggregate q := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let R := mckayWormaldDSwitchingReverseInitialChoice n d
  let e : {z : R // mckayWormaldDSwitchingReverseY3P4P8Raw q z} ≃
      Σ a : A, {b : A //
        pairingCellMultiplicity q
          (q.1 (a.1, a.2.1.2)).1
          (q.1 (b.1, b.2.1.2)).1 ≠ 0} :=
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
      invFun := fun z => ⟨(z.1, z.2.1), z.2.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        rfl }
  have hfiber : ∀ a : A,
      Fintype.card
          {b : A //
            pairingCellMultiplicity q
              (q.1 (a.1, a.2.1.2)).1
              (q.1 (b.1, b.2.1.2)).1 ≠ 0} =
        Fintype.card
          {v : Fin n // pairingCellMultiplicity q
            (q.1 (a.1, a.2.1.2)).1 v ≠ 0} * (d * (d - 1)) := by
    intro a
    let x : Fin n := (q.1 (a.1, a.2.1.2)).1
    let f : A → Fin n := fun b => (q.1 (b.1, b.2.1.2)).1
    let B := {b : A // pairingCellMultiplicity q x (f b) ≠ 0}
    let V := {v : Fin n // pairingCellMultiplicity q x v ≠ 0}
    let U : V → Type := fun v => {b : A // f b = v.1}
    let esigma : B ≃ Σ v : V, U v :=
      { toFun := fun b => ⟨⟨f b.1, b.2⟩, ⟨b.1, rfl⟩⟩
        invFun := fun z => ⟨z.2.1, by
          have hz : f z.2.1 = z.1.1 := z.2.2
          rw [hz]
          exact z.1.2⟩
        left_inv := by
          intro b
          apply Subtype.ext
          rfl
        right_inv := by
          rintro ⟨v, b⟩
          apply Sigma.subtype_ext (Subtype.ext b.2)
          rfl }
    have hU : ∀ v : V, Fintype.card (U v) = d * (d - 1) := by
      intro v
      let W := {u : Fin n × Fin d // (q.1 u).1 = v.1}
      let ew : W ≃ {u : Fin n × Fin d // u.1 = v.1} :=
        { toFun := fun u => ⟨q.1 u.1, u.2⟩
          invFun := fun u => ⟨q.1 u.1, by
            calc
              (q.1 (q.1 u.1)).1 = u.1.1 :=
                congrArg Prod.fst (q.property.1 u.1)
              _ = v.1 := u.2⟩
          left_inv := by
            intro u
            apply Subtype.ext
            exact q.property.1 u.1
          right_inv := by
            intro u
            apply Subtype.ext
            exact q.property.1 u.1 }
      let ek : {u : Fin n × Fin d // u.1 = v.1} ≃ Fin d :=
        { toFun := fun u => u.1.2
          invFun := fun j => ⟨(v.1, j), rfl⟩
          left_inv := by
            intro u
            apply Subtype.ext
            exact Prod.ext u.2.symm rfl
          right_inv := by
            intro j
            rfl }
      have hW : Fintype.card W = d := by
        rw [Fintype.card_congr ew, Fintype.card_congr ek]
        simp
      let e2 : U v ≃
          Σ u : W, {j : Fin d // j ≠ u.1.2} :=
        { toFun := fun b =>
              ⟨⟨(b.1.1, b.1.2.1.2), by
                simpa [f] using b.2⟩,
              ⟨b.1.2.1.1, b.1.2.2⟩⟩
          invFun := fun z =>
            ⟨⟨z.1.1.1,
                ⟨(z.2.1, z.1.1.2), z.2.2⟩⟩, z.1.2⟩
          left_inv := by
            intro b
            apply Subtype.ext
            rfl
          right_inv := by
            rintro ⟨u, j⟩
            apply Sigma.subtype_ext (by rfl)
            rfl }
      have hport : ∀ u : W,
          Fintype.card {j : Fin d // j ≠ u.1.2} = d - 1 := by
        intro u
        have hcomp := Fintype.card_subtype_compl
          (fun j : Fin d => j = u.1.2)
        have hone : Fintype.card {j : Fin d // j = u.1.2} = 1 := by
          exact Fintype.card_congr
            (mckayWormaldDSwitchingEqualPortEquiv u.1.2) |>.trans
              (Fintype.card_punit)
        simpa only [Fintype.card_fin, hone] using hcomp
      rw [Fintype.card_congr e2, Fintype.card_sigma]
      calc
        (∑ u : W, Fintype.card {j : Fin d // j ≠ u.1.2}) =
            ∑ _u : W, (d - 1) := by
          simp_rw [hport]
        _ = Fintype.card W * (d - 1) := by
          simp only [Finset.sum_const, Finset.card_univ]
          simp
        _ = d * (d - 1) := by rw [hW]
    rw [Fintype.card_congr esigma, Fintype.card_sigma]
    calc
      (∑ v : V, Fintype.card (U v)) =
          ∑ _v : V, d * (d - 1) := by
        apply Finset.sum_congr rfl
        intro v hv
        exact hU v
      _ = Fintype.card V * (d * (d - 1)) := by simp
  rw [Fintype.card_congr e, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro a ha
  exact hfiber a

theorem mckayWormaldDSwitchingReverseY3P1P5CellAggregate_eq_doubleLinkCellDegree
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (ht : mckayWormaldTruncated q)
    (hloop : mckayWormaldLoopPairCount q = 0)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    mckayWormaldDSwitchingReverseY3P1P5CellAggregate q =
      ∑ a : mckayWormaldDSwitchingOrderedSameCellPair n d,
        (d - mckayWormaldDoubleLinkCellDegree q
          (q.1 (a.1, a.2.1.1)).1) * (d * (d - 1)) := by
  unfold mckayWormaldDSwitchingReverseY3P1P5CellAggregate
  apply Finset.sum_congr rfl
  intro a ha
  have h := mckayWormald_cleanAdjacentCell_card_add_doubleLinkCellDegree_eq_right
    ht hloop htr (q.1 (a.1, a.2.1.1)).1
  have hsub :
      Fintype.card {v : Fin n // pairingCellMultiplicity q
          (q.1 (a.1, a.2.1.1)).1 v ≠ 0} =
        d - mckayWormaldDoubleLinkCellDegree q
          (q.1 (a.1, a.2.1.1)).1 := by
    exact Nat.eq_sub_of_add_eq h
  rw [hsub]

theorem mckayWormaldDSwitchingReverseY3P4P8CellAggregate_eq_doubleLinkCellDegree
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (ht : mckayWormaldTruncated q)
    (hloop : mckayWormaldLoopPairCount q = 0)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    mckayWormaldDSwitchingReverseY3P4P8CellAggregate q =
      ∑ a : mckayWormaldDSwitchingOrderedSameCellPair n d,
        (d - mckayWormaldDoubleLinkCellDegree q
          (q.1 (a.1, a.2.1.2)).1) * (d * (d - 1)) := by
  unfold mckayWormaldDSwitchingReverseY3P4P8CellAggregate
  apply Finset.sum_congr rfl
  intro a ha
  have h := mckayWormald_cleanAdjacentCell_card_add_doubleLinkCellDegree_eq_right
    ht hloop htr (q.1 (a.1, a.2.1.2)).1
  have hsub :
      Fintype.card {v : Fin n // pairingCellMultiplicity q
          (q.1 (a.1, a.2.1.2)).1 v ≠ 0} =
        d - mckayWormaldDoubleLinkCellDegree q
          (q.1 (a.1, a.2.1.2)).1 := by
    exact Nat.eq_sub_of_add_eq h
  rw [hsub]

theorem mckayWormaldDSwitchingReverseY3P1P5_selectedDegree_sum
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    (∑ a : mckayWormaldDSwitchingOrderedSameCellPair n d,
      mckayWormaldDoubleLinkCellDegree q
        (q.1 (a.1, a.2.1.1)).1) =
      d * (d - 1) * (2 * mckayWormaldDoubleLinkCount q) := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let P := Fin n × Fin d
  let e : A ≃ Σ u : P, {j : Fin d // j ≠ u.2} :=
    { toFun := fun a =>
        ⟨(a.1, a.2.1.1), ⟨a.2.1.2, a.2.2.symm⟩⟩
      invFun := fun z =>
        ⟨z.1.1, ⟨(z.1.2, z.2.1), z.2.2.symm⟩⟩
      left_inv := by
        rintro ⟨c, ⟨⟨i, j⟩, hij⟩⟩
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          rfl
      right_inv := by
        rintro ⟨⟨c, i⟩, j⟩
        apply Sigma.subtype_ext (by rfl)
        rfl }
  have hneq : ∀ i : Fin d, Fintype.card {j : Fin d // j ≠ i} = d - 1 := by
    intro i
    have hcomp := Fintype.card_subtype_compl (fun j : Fin d => j = i)
    have hone : Fintype.card {j : Fin d // j = i} = 1 := by
      exact Fintype.card_congr
        (mckayWormaldDSwitchingEqualPortEquiv i) |>.trans
          (Fintype.card_punit)
    simpa only [Fintype.card_fin, hone] using hcomp
  let eq : P ≃ P :=
    { toFun := q.1
      invFun := q.1
      left_inv := q.property.1
      right_inv := q.property.1 }
  calc
    (∑ a : A, mckayWormaldDoubleLinkCellDegree q
        (q.1 (a.1, a.2.1.1)).1) =
        ∑ z : Σ u : P, {j : Fin d // j ≠ u.2},
          mckayWormaldDoubleLinkCellDegree q (q.1 z.1).1 := by
      apply Fintype.sum_equiv e
      intro a
      rfl
    _ = ∑ u : P, ∑ j : {j : Fin d // j ≠ u.2},
          mckayWormaldDoubleLinkCellDegree q (q.1 u).1 := by
      rw [Fintype.sum_sigma]
    _ = ∑ u : P, (d - 1) *
          mckayWormaldDoubleLinkCellDegree q (q.1 u).1 := by
      apply Finset.sum_congr rfl
      intro u hu
      simp only [Finset.sum_const, Finset.card_univ]
      rw [hneq u.2]
      simp
    _ = ∑ u : P, (d - 1) *
          mckayWormaldDoubleLinkCellDegree q u.1 := by
      apply Fintype.sum_equiv eq
      intro u
      rfl
    _ = d * (d - 1) *
          ∑ v : Fin n, mckayWormaldDoubleLinkCellDegree q v := by
      change (∑ u : Fin n × Fin d, (d - 1) *
          mckayWormaldDoubleLinkCellDegree q u.1) = _
      rw [Fintype.sum_prod_type
        (fun u : Fin n × Fin d => (d - 1) *
          mckayWormaldDoubleLinkCellDegree q u.1)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      calc
        ∑ x : Fin n, d * ((d - 1) *
            mckayWormaldDoubleLinkCellDegree q x) =
            d * ∑ x : Fin n, (d - 1) *
              mckayWormaldDoubleLinkCellDegree q x := by
          rw [Finset.mul_sum]
        _ = d * ((d - 1) *
            ∑ x : Fin n, mckayWormaldDoubleLinkCellDegree q x) := by
          congr 1
          symm
          rw [Finset.mul_sum]
        _ = d * (d - 1) *
            ∑ x : Fin n, mckayWormaldDoubleLinkCellDegree q x := by
          ring
    _ = d * (d - 1) * (2 * mckayWormaldDoubleLinkCount q) := by
      rw [mckayWormaldDoubleLinkCellDegree_sum_eq_two_mul_count]

theorem mckayWormaldDSwitchingReverseY3P4P8_selectedDegree_sum
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    (∑ a : mckayWormaldDSwitchingOrderedSameCellPair n d,
      mckayWormaldDoubleLinkCellDegree q
        (q.1 (a.1, a.2.1.2)).1) =
      d * (d - 1) * (2 * mckayWormaldDoubleLinkCount q) := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let P := Fin n × Fin d
  let e : A ≃ Σ u : P, {j : Fin d // j ≠ u.2} :=
    { toFun := fun a =>
        ⟨(a.1, a.2.1.2), ⟨a.2.1.1, a.2.2⟩⟩
      invFun := fun z =>
        ⟨z.1.1, ⟨(z.2.1, z.1.2), z.2.2⟩⟩
      left_inv := by
        rintro ⟨c, ⟨⟨i, j⟩, hij⟩⟩
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          rfl
      right_inv := by
        rintro ⟨⟨c, i⟩, j⟩
        apply Sigma.subtype_ext (by rfl)
        rfl }
  have hneq : ∀ i : Fin d, Fintype.card {j : Fin d // j ≠ i} = d - 1 := by
    intro i
    have hcomp := Fintype.card_subtype_compl (fun j : Fin d => j = i)
    have hone : Fintype.card {j : Fin d // j = i} = 1 := by
      exact Fintype.card_congr
        (mckayWormaldDSwitchingEqualPortEquiv i) |>.trans
          (Fintype.card_punit)
    simpa only [Fintype.card_fin, hone] using hcomp
  let eq : P ≃ P :=
    { toFun := q.1
      invFun := q.1
      left_inv := q.property.1
      right_inv := q.property.1 }
  calc
    (∑ a : A, mckayWormaldDoubleLinkCellDegree q
        (q.1 (a.1, a.2.1.2)).1) =
        ∑ z : Σ u : P, {j : Fin d // j ≠ u.2},
          mckayWormaldDoubleLinkCellDegree q (q.1 z.1).1 := by
      apply Fintype.sum_equiv e
      intro a
      rfl
    _ = ∑ u : P, ∑ j : {j : Fin d // j ≠ u.2},
          mckayWormaldDoubleLinkCellDegree q (q.1 u).1 := by
      rw [Fintype.sum_sigma]
    _ = ∑ u : P, (d - 1) *
          mckayWormaldDoubleLinkCellDegree q (q.1 u).1 := by
      apply Finset.sum_congr rfl
      intro u hu
      simp only [Finset.sum_const, Finset.card_univ]
      rw [hneq u.2]
      simp
    _ = ∑ u : P, (d - 1) *
          mckayWormaldDoubleLinkCellDegree q u.1 := by
      apply Fintype.sum_equiv eq
      intro u
      rfl
    _ = d * (d - 1) *
          ∑ v : Fin n, mckayWormaldDoubleLinkCellDegree q v := by
      change (∑ u : Fin n × Fin d, (d - 1) *
          mckayWormaldDoubleLinkCellDegree q u.1) = _
      rw [Fintype.sum_prod_type
        (fun u : Fin n × Fin d => (d - 1) *
          mckayWormaldDoubleLinkCellDegree q u.1)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      calc
        ∑ x : Fin n, d * ((d - 1) *
            mckayWormaldDoubleLinkCellDegree q x) =
            d * ∑ x : Fin n, (d - 1) *
              mckayWormaldDoubleLinkCellDegree q x := by
          rw [Finset.mul_sum]
        _ = d * ((d - 1) *
            ∑ x : Fin n, mckayWormaldDoubleLinkCellDegree q x) := by
          congr 1
          symm
          rw [Finset.mul_sum]
        _ = d * (d - 1) *
            ∑ x : Fin n, mckayWormaldDoubleLinkCellDegree q x := by
          ring
    _ = d * (d - 1) * (2 * mckayWormaldDoubleLinkCount q) := by
      rw [mckayWormaldDoubleLinkCellDegree_sum_eq_two_mul_count]

theorem mckayWormaldDSwitchingReverseY3P1P5CellAggregate_eq_explicit
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (ht : mckayWormaldTruncated q)
    (hloop : mckayWormaldLoopPairCount q = 0)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    mckayWormaldDSwitchingReverseY3P1P5CellAggregate q =
      (n * d * (d - 1) * d -
          d * (d - 1) * (2 * mckayWormaldDoubleLinkCount q)) *
        (d * (d - 1)) := by
  rw [mckayWormaldDSwitchingReverseY3P1P5CellAggregate_eq_doubleLinkCellDegree
    q ht hloop htr]
  rw [← Finset.sum_mul]
  have hsum :
      (∑ a : mckayWormaldDSwitchingOrderedSameCellPair n d,
        (d - mckayWormaldDoubleLinkCellDegree q
          (q.1 (a.1, a.2.1.1)).1)) =
        (∑ _a : mckayWormaldDSwitchingOrderedSameCellPair n d, d) -
          ∑ a : mckayWormaldDSwitchingOrderedSameCellPair n d,
            mckayWormaldDoubleLinkCellDegree q
              (q.1 (a.1, a.2.1.1)).1 := by
    apply Finset.sum_tsub_distrib
    intro a ha
    have h := mckayWormald_cleanAdjacentCell_card_add_doubleLinkCellDegree_eq_right
      ht hloop htr (q.1 (a.1, a.2.1.1)).1
    exact (Nat.le_add_left _ _).trans_eq h
  rw [hsum]
  rw [mckayWormaldDSwitchingReverseY3P1P5_selectedDegree_sum q]
  simp only [Finset.sum_const, Finset.card_univ]
  rw [mckayWormaldDSwitchingOrderedSameCellPair_card]
  simp

theorem mckayWormaldDSwitchingReverseY3P4P8CellAggregate_eq_explicit
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (ht : mckayWormaldTruncated q)
    (hloop : mckayWormaldLoopPairCount q = 0)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    mckayWormaldDSwitchingReverseY3P4P8CellAggregate q =
      (n * d * (d - 1) * d -
          d * (d - 1) * (2 * mckayWormaldDoubleLinkCount q)) *
        (d * (d - 1)) := by
  rw [mckayWormaldDSwitchingReverseY3P4P8CellAggregate_eq_doubleLinkCellDegree
    q ht hloop htr]
  rw [← Finset.sum_mul]
  have hsum :
      (∑ a : mckayWormaldDSwitchingOrderedSameCellPair n d,
        (d - mckayWormaldDoubleLinkCellDegree q
          (q.1 (a.1, a.2.1.2)).1)) =
        (∑ _a : mckayWormaldDSwitchingOrderedSameCellPair n d, d) -
          ∑ a : mckayWormaldDSwitchingOrderedSameCellPair n d,
            mckayWormaldDoubleLinkCellDegree q
              (q.1 (a.1, a.2.1.2)).1 := by
    apply Finset.sum_tsub_distrib
    intro a ha
    have h := mckayWormald_cleanAdjacentCell_card_add_doubleLinkCellDegree_eq_right
      ht hloop htr (q.1 (a.1, a.2.1.2)).1
    exact (Nat.le_add_left _ _).trans_eq h
  rw [hsum]
  rw [mckayWormaldDSwitchingReverseY3P4P8_selectedDegree_sum q]
  simp only [Finset.sum_const, Finset.card_univ]
  rw [mckayWormaldDSwitchingOrderedSameCellPair_card]
  simp

/-- Inclusion--exclusion for the reverse `Y₃` count: `|Y₃| + |Y₁ ∩ (raw₁ ∪ raw₂)| + |raw₁ ∩ raw₂|`
equals `|raw₁| + |raw₂|`. -/
theorem mckayWormaldDSwitchingReverseY3_card_add_y1Raw_add_overlap_eq_rawBranches
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3 q z} +
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY1 q z ∧
            (mckayWormaldDSwitchingReverseY3P1P5Raw q z ∨
              mckayWormaldDSwitchingReverseY3P4P8Raw q z)} +
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P1P5Raw q z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw q z} =
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P1P5Raw q z} +
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P4P8Raw q z} := by
  let α := mckayWormaldDSwitchingReverseInitialChoice n d
  let b15 : α → Prop :=
    mckayWormaldDSwitchingReverseY3P1P5Raw q
  let b48 : α → Prop :=
    mckayWormaldDSwitchingReverseY3P4P8Raw q
  have hsplit :
      Fintype.card {z : α // ¬ mckayWormaldDSwitchingReverseY1 q z ∧
          (b15 z ∨ b48 z)} +
        Fintype.card {z : α // mckayWormaldDSwitchingReverseY1 q z ∧
          (b15 z ∨ b48 z)} =
        Fintype.card {z : α // b15 z ∨ b48 z} := by
    have hprop :
        (fun z : α =>
          (¬ mckayWormaldDSwitchingReverseY1 q z ∧ (b15 z ∨ b48 z)) ∨
            (mckayWormaldDSwitchingReverseY1 q z ∧ (b15 z ∨ b48 z))) =
          (fun z : α => b15 z ∨ b48 z) := by
      funext z
      apply propext
      constructor
      · intro h
        rcases h with h | h
        · exact h.2
        · exact h.2
      · intro hraw
        by_cases hy1 : mckayWormaldDSwitchingReverseY1 q z
        · exact Or.inr ⟨hy1, hraw⟩
        · exact Or.inl ⟨hy1, hraw⟩
    have hcard :
        Fintype.card
            {z : α //
              (¬ mckayWormaldDSwitchingReverseY1 q z ∧
                (b15 z ∨ b48 z)) ∨
                (mckayWormaldDSwitchingReverseY1 q z ∧
                  (b15 z ∨ b48 z))} =
          Fintype.card {z : α // b15 z ∨ b48 z} :=
      Fintype.card_congr (Equiv.subtypeEquivProp hprop)
    have hdisjoint :
        Fintype.card
            {z : α //
              (¬ mckayWormaldDSwitchingReverseY1 q z ∧
                (b15 z ∨ b48 z)) ∨
                (mckayWormaldDSwitchingReverseY1 q z ∧
                  (b15 z ∨ b48 z))} =
          Fintype.card
              {z : α // ¬ mckayWormaldDSwitchingReverseY1 q z ∧
                (b15 z ∨ b48 z)} +
            Fintype.card
              {z : α // mckayWormaldDSwitchingReverseY1 q z ∧
                (b15 z ∨ b48 z)} :=
      Fintype.card_subtype_or_disjoint _ _ (by
        rw [disjoint_iff]
        funext z
        apply propext
        constructor
        · intro hz
          exact hz.1.1 hz.2.1
        · intro hz
          exact False.elim hz)
    exact hdisjoint.symm.trans hcard
  have hraw :
      Fintype.card {z : α // b15 z ∨ b48 z} +
        Fintype.card {z : α // b15 z ∧ b48 z} =
        Fintype.card {z : α // b15 z} +
          Fintype.card {z : α // b48 z} := by
    let e : ({z : α // b15 z ∨ b48 z} ⊕
        {z : α // b15 z ∧ b48 z}) ≃
        ({z : α // b15 z} ⊕ {z : α // b48 z}) :=
      { toFun := fun s =>
          match s with
          | Sum.inl z =>
              if hb : b15 z.1 then
                Sum.inl ⟨z.1, hb⟩
              else
                Sum.inr ⟨z.1, z.2.resolve_left hb⟩
          | Sum.inr z => Sum.inr ⟨z.1, z.2.2⟩
        invFun := fun s =>
          match s with
          | Sum.inl z => Sum.inl ⟨z.1, Or.inl z.2⟩
          | Sum.inr z =>
              if hb : b15 z.1 then
                Sum.inr ⟨z.1, ⟨hb, z.2⟩⟩
              else
                Sum.inl ⟨z.1, Or.inr z.2⟩
        left_inv := by
          intro s
          cases s with
          | inl z =>
              by_cases hb : b15 z.1 <;> simp [hb]
          | inr z =>
              simp [z.2.1]
        right_inv := by
          intro s
          cases s with
          | inl z =>
              simp [z.2]
          | inr z =>
              by_cases hb : b15 z.1 <;> simp [hb] }
    have hc := Fintype.card_congr e
    simpa using hc
  have hy3 :
      Fintype.card {z : α // mckayWormaldDSwitchingReverseY3 q z} =
        Fintype.card {z : α // ¬ mckayWormaldDSwitchingReverseY1 q z ∧
          (b15 z ∨ b48 z)} := by
    apply Fintype.card_congr (Equiv.subtypeEquivProp ?_)
    rfl
  calc
    Fintype.card {z : α // mckayWormaldDSwitchingReverseY3 q z} +
          Fintype.card {z : α // mckayWormaldDSwitchingReverseY1 q z ∧
            (b15 z ∨ b48 z)} +
          Fintype.card {z : α // b15 z ∧ b48 z} =
        Fintype.card {z : α // ¬ mckayWormaldDSwitchingReverseY1 q z ∧
            (b15 z ∨ b48 z)} +
          Fintype.card {z : α // mckayWormaldDSwitchingReverseY1 q z ∧
            (b15 z ∨ b48 z)} +
          Fintype.card {z : α // b15 z ∧ b48 z} := by rw [hy3]
    _ = Fintype.card {z : α // b15 z ∨ b48 z} +
          Fintype.card {z : α // b15 z ∧ b48 z} := by rw [hsplit]
    _ = Fintype.card {z : α // b15 z} +
          Fintype.card {z : α // b48 z} := hraw
    _ = _ := by rfl

/-- For a class index `i` with no loops and no triple links, the two raw `Y₃` counts summed over the
class `mckayWormaldClassIndexDoublePred i` (one double link fewer than `i`) equal the class size
times `2 * (n d (d - 1) d - d (d - 1) (2 (k - 1))) * d (d - 1)`, where `k = i.2.1.1`. -/
theorem mckayWormaldDSwitchingReverseY3Raw_classAggregate_eq_explicit
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z}) +
      (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}) =
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (2 * ((n * d * (d - 1) * d -
          d * (d - 1) * (2 * (i.2.1.1 - 1))) *
          (d * (d - 1)))) := by
  let C := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  calc
    (∑ q : C,
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z}) +
        (∑ q : C,
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}) =
        ∑ q : C,
          (Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}) := by
      rw [Finset.sum_add_distrib]
    _ = ∑ _q : C,
          2 * ((n * d * (d - 1) * d -
            d * (d - 1) * (2 * (i.2.1.1 - 1))) *
            (d * (d - 1))) := by
      apply Finset.sum_congr rfl
      intro q hq
      have hloop' : mckayWormaldLoopPairCount q.1.1 = 0 := by
        rw [mckayWormaldConfigurationClass_loopCount_eq
          (mckayWormaldClassIndexDoublePred i) q]
        simpa [mckayWormaldClassIndexDoublePred] using hloop
      have htriple' : mckayWormaldTripleLinkCount q.1.1 = 0 := by
        rw [mckayWormaldConfigurationClass_tripleLinkCount_eq
          (mckayWormaldClassIndexDoublePred i) q]
        simpa [mckayWormaldClassIndexDoublePred] using htriple
      have hdouble' : mckayWormaldDoubleLinkCount q.1.1 = i.2.1.1 - 1 := by
        rw [mckayWormaldConfigurationClass_doubleLinkCount_eq
          (mckayWormaldClassIndexDoublePred i) q]
        rfl
      rw [mckayWormaldDSwitchingReverseY3P1P5Raw_card_eq_cellAggregate,
        mckayWormaldDSwitchingReverseY3P4P8Raw_card_eq_cellAggregate,
        mckayWormaldDSwitchingReverseY3P1P5CellAggregate_eq_explicit
          q.1.1 q.1.2 hloop' htriple',
        mckayWormaldDSwitchingReverseY3P4P8CellAggregate_eq_explicit
          q.1.1 q.1.2 hloop' htriple', hdouble']
      ring
    _ = Fintype.card C *
          (2 * ((n * d * (d - 1) * d -
            d * (d - 1) * (2 * (i.2.1.1 - 1))) *
            (d * (d - 1)))) := by
      simp

/-- The class-summed form of the inclusion--exclusion identity: over the class
`mckayWormaldClassIndexDoublePred i`, with no loops and no triple links, the `Y₃` count plus the
`Y₁` slice plus the raw overlap equals the explicit value of
`mckayWormaldDSwitchingReverseY3Raw_classAggregate_eq_explicit`. -/
theorem mckayWormaldDSwitchingReverseY3_classAggregate_add_y1Raw_add_overlap_eq_explicit
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3 q.1.1 z}) +
      (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY1 q.1.1 z ∧
            (mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∨
              mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z)}) +
      (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}) =
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (2 * ((n * d * (d - 1) * d -
          d * (d - 1) * (2 * (i.2.1.1 - 1))) *
          (d * (d - 1)))) := by
  calc
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3 q.1.1 z}) +
        (∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY1 q.1.1 z ∧
              (mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∨
                mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z)}) +
        (∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}) =
      ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        (Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY3 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY1 q.1.1 z ∧
                (mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∨
                  mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z)} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
                mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        (Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}) := by
      apply Finset.sum_congr rfl
      intro q hq
      exact mckayWormaldDSwitchingReverseY3_card_add_y1Raw_add_overlap_eq_rawBranches
        q.1.1
    _ = (∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z}) +
        (∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}) := by
      rw [Finset.sum_add_distrib]
    _ = _ := mckayWormaldDSwitchingReverseY3Raw_classAggregate_eq_explicit i
      hloop htriple

end
end
end Games.FeigeKilian
