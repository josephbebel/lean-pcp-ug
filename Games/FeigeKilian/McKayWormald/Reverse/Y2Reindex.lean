import Games.FeigeKilian.McKayWormald.DoubleLinks.SwitchingAverage
import Games.FeigeKilian.McKayWormald.ReverseY3.PointCellReindex

/-!
# McKay--Wormald: class aggregates of the reverse bad choices

This file estimates, summed over a configuration class, the reverse bad choices `Y₁`, ..., `Y₄`
of the double-link switching in Section 4, Lemma 4.4 of McKay--Wormald.

It starts with an exact reindexing of the raw `Y₂` choices: the first ordered same-cell pair is
kept, the second pair is reindexed by the cell of the mate of its first port, and the
`d (d - 1)` port fiber is kept explicit.  This gives an explicit class aggregate for raw `Y₂`.
It then proves the sharper bound on the `Y₁` aggregate, lower bounds for the `Y₂` and `Y₃`
aggregates after removing `Y₁`, the upper bound for `Y₄`, the averaged bracket on valid reverse
labels (`mckayWormaldDSwitching_reverseAverage_count_bracket_paperScale`), the main terms of
the normalized `Y₂` and raw `Y₃` aggregates with errors of order `(d² + δ) / M₂`
(`M₂ = nd(d-1)`, `δ` the double-link count), and the inclusion-exclusion lower bound for
`Y₂ ∪ Y₃ ∪ Y₄`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The sum over ordered same-cell pairs `a` of `d (d - 1)` times the number of cells joined to the
cell of `a`.  It equals the number of raw `Y₂` reverse initial choices. -/
def mckayWormaldDSwitchingReverseY2RawCellAggregate
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) : ℕ :=
  ∑ a : mckayWormaldDSwitchingOrderedSameCellPair n d,
    Fintype.card
      {v : Fin n // pairingCellMultiplicity q a.1 v ≠ 0} * (d * (d - 1))

/-- Point-to-cell reindexing of raw `Y₂`: the number of raw `Y₂` reverse initial choices of `q`
is `mckayWormaldDSwitchingReverseY2RawCellAggregate q`. -/
theorem mckayWormaldDSwitchingReverseY2Raw_card_eq_cellAggregate
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2Raw q z} =
      mckayWormaldDSwitchingReverseY2RawCellAggregate q := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let R := mckayWormaldDSwitchingReverseInitialChoice n d
  let e : {z : R // mckayWormaldDSwitchingReverseY2Raw q z} ≃
      Σ a : A, {b : A //
        pairingCellMultiplicity q a.1 b.1 ≠ 0} :=
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, by
          simpa [mckayWormaldDSwitchingReverseY2Raw,
            mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2⟩⟩
      invFun := fun z => ⟨(z.1, z.2.1), by
        simpa [mckayWormaldDSwitchingReverseY2Raw,
          mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2⟩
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
            pairingCellMultiplicity q a.1 b.1 ≠ 0} =
        Fintype.card
          {v : Fin n // pairingCellMultiplicity q a.1 v ≠ 0} *
          (d * (d - 1)) := by
    intro a
    let x : Fin n := a.1
    let f : A → Fin n := fun b => b.1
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
      let W := {u : Fin n × Fin d // u.1 = v.1}
      let ek : W ≃ Fin d :=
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
        rw [Fintype.card_congr ek]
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

theorem mckayWormaldDSwitchingReverseY2RawCellAggregate_eq_doubleLinkCellDegree
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (ht : mckayWormaldTruncated q)
    (hloop : mckayWormaldLoopPairCount q = 0)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    mckayWormaldDSwitchingReverseY2RawCellAggregate q =
      ∑ a : mckayWormaldDSwitchingOrderedSameCellPair n d,
        (d - mckayWormaldDoubleLinkCellDegree q a.1) * (d * (d - 1)) := by
  unfold mckayWormaldDSwitchingReverseY2RawCellAggregate
  apply Finset.sum_congr rfl
  intro a ha
  have h := mckayWormald_cleanAdjacentCell_card_add_doubleLinkCellDegree_eq_right
    ht hloop htr a.1
  have hsub :
      Fintype.card {v : Fin n // pairingCellMultiplicity q a.1 v ≠ 0} =
        d - mckayWormaldDoubleLinkCellDegree q a.1 := by
    exact Nat.eq_sub_of_add_eq h
  rw [hsub]

theorem mckayWormaldDSwitchingReverseY2Raw_selectedDegree_sum
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    (∑ a : mckayWormaldDSwitchingOrderedSameCellPair n d,
      mckayWormaldDoubleLinkCellDegree q a.1) =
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
  calc
    (∑ a : A, mckayWormaldDoubleLinkCellDegree q a.1) =
        ∑ z : Σ u : P, {j : Fin d // j ≠ u.2},
          mckayWormaldDoubleLinkCellDegree q z.1.1 := by
      apply Fintype.sum_equiv e
      intro a
      rfl
    _ = ∑ u : P, ∑ j : {j : Fin d // j ≠ u.2},
          mckayWormaldDoubleLinkCellDegree q u.1 := by
      rw [Fintype.sum_sigma]
    _ = ∑ u : P, (d - 1) *
          mckayWormaldDoubleLinkCellDegree q u.1 := by
      apply Finset.sum_congr rfl
      intro u hu
      simp only [Finset.sum_const, Finset.card_univ]
      rw [hneq u.2]
      simp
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

theorem mckayWormaldDSwitchingReverseY2RawCellAggregate_eq_explicit
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (ht : mckayWormaldTruncated q)
    (hloop : mckayWormaldLoopPairCount q = 0)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    mckayWormaldDSwitchingReverseY2RawCellAggregate q =
      (n * d * (d - 1) * d -
          d * (d - 1) * (2 * mckayWormaldDoubleLinkCount q)) *
        (d * (d - 1)) := by
  rw [mckayWormaldDSwitchingReverseY2RawCellAggregate_eq_doubleLinkCellDegree
    q ht hloop htr]
  rw [← Finset.sum_mul]
  have hsum :
      (∑ a : mckayWormaldDSwitchingOrderedSameCellPair n d,
        (d - mckayWormaldDoubleLinkCellDegree q a.1)) =
        (∑ _a : mckayWormaldDSwitchingOrderedSameCellPair n d, d) -
          ∑ a : mckayWormaldDSwitchingOrderedSameCellPair n d,
            mckayWormaldDoubleLinkCellDegree q a.1 := by
    apply Finset.sum_tsub_distrib
    intro a ha
    have h := mckayWormald_cleanAdjacentCell_card_add_doubleLinkCellDegree_eq_right
      ht hloop htr a.1
    exact (Nat.le_add_left _ _).trans_eq h
  rw [hsum]
  rw [mckayWormaldDSwitchingReverseY2Raw_selectedDegree_sum q]
  simp only [Finset.sum_const, Finset.card_univ]
  rw [mckayWormaldDSwitchingOrderedSameCellPair_card]
  simp

/-- The class aggregate of raw `Y₂` choices, for a class with no loops and no triple links, is
`C · (nd(d-1)d - 2d(d-1)(δ-1)) · d(d-1)`, where `C` is the size of the class with one fewer
double link. -/
theorem mckayWormaldDSwitchingReverseY2Raw_classAggregate_eq_explicit
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2Raw q.1.1 z} =
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        ((n * d * (d - 1) * d -
          d * (d - 1) * (2 * (i.2.1.1 - 1))) *
          (d * (d - 1))) := by
  let C := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  calc
    (∑ q : C,
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2Raw q.1.1 z}) =
        ∑ _q : C,
          ((n * d * (d - 1) * d -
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
      rw [mckayWormaldDSwitchingReverseY2Raw_card_eq_cellAggregate,
        mckayWormaldDSwitchingReverseY2RawCellAggregate_eq_explicit
          q.1.1 q.1.2 hloop' htriple', hdouble']
    _ = Fintype.card C *
          ((n * d * (d - 1) * d -
            d * (d - 1) * (2 * (i.2.1.1 - 1))) *
            (d * (d - 1))) := by
      simp

theorem mckayWormaldDSwitchingReverseY2_classAggregate_le_raw_explicit
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z}) ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        ((n * d * (d - 1) * d -
          d * (d - 1) * (2 * (i.2.1.1 - 1))) *
          (d * (d - 1))) := by
  let C := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  calc
    (∑ q : C,
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 q.1.1 z}) ≤
        ∑ q : C,
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY2Raw q.1.1 z} := by
      apply Finset.sum_le_sum
      intro q hq
      let f :
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 q.1.1 z} →
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY2Raw q.1.1 z} :=
        fun z => ⟨z.1, by
          simpa [mckayWormaldDSwitchingReverseY2] using z.2.2⟩
      exact Fintype.card_le_of_injective f (by
        intro x y hxy
        apply Subtype.ext
        exact congrArg (fun z => z.1) hxy)
    _ = Fintype.card C *
          ((n * d * (d - 1) * d -
            d * (d - 1) * (2 * (i.2.1.1 - 1))) *
            (d * (d - 1))) :=
      mckayWormaldDSwitchingReverseY2Raw_classAggregate_eq_explicit
        i hloop htriple

theorem mckayWormaldDSwitchingReverseY2Raw_regularMoment_upper_bound
    {n d delta : ℕ} (hn : 0 < n) (hd : 3 ≤ d) :
    (((n * d * (d - 1) * d -
        d * (d - 1) * (2 * (delta - 1))) *
        (d * (d - 1)) : ℕ) : ℝ) ≤
      (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
          ((n * d : ℕ) : ℝ)) +
        8 * ((d : ℝ) ^ 2 + (delta : ℝ)) *
          ((n * d * (d - 1) : ℕ) : ℝ) := by
  have hnat :
      (n * d * (d - 1) * d -
          d * (d - 1) * (2 * (delta - 1))) *
          (d * (d - 1)) ≤
        (n * d * (d - 1) * d) * (d * (d - 1)) := by
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hcast :
      (((n * d * (d - 1) * d -
          d * (d - 1) * (2 * (delta - 1))) *
          (d * (d - 1)) : ℕ) : ℝ) ≤
        (((n * d * (d - 1) * d) * (d * (d - 1)) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  calc
    (((n * d * (d - 1) * d -
        d * (d - 1) * (2 * (delta - 1))) *
        (d * (d - 1)) : ℕ) : ℝ) ≤
        (((n * d * (d - 1) * d) * (d * (d - 1)) : ℕ) : ℝ) := hcast
    _ = (n : ℝ) * (d : ℝ) ^ 3 * ((d : ℝ) - 1) ^ 2 := by
      push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ d)]
      ring
    _ ≤ (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
          ((n * d : ℕ) : ℝ)) +
        8 * ((d : ℝ) ^ 2 + (delta : ℝ)) *
          ((n * d * (d - 1) : ℕ) : ℝ) := by
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have hden : ((n * d : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast
          (Nat.mul_ne_zero (Nat.ne_of_gt hn)
            (Nat.ne_of_gt (by omega : 0 < d)))
      push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ d),
        Nat.cast_sub (by omega : 2 ≤ d)]
      field_simp [hden]
      have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
      have hd1 : 0 ≤ (d : ℝ) - 1 := by linarith
      have hpoly : 0 ≤ 4 * (d : ℝ) ^ 2 + 8 * (d : ℝ) - 4 := by
        nlinarith [sq_nonneg (d : ℝ)]
      have hprod : 0 ≤ ((d : ℝ) - 1) *
          (4 * (d : ℝ) ^ 2 + 8 * (d : ℝ) - 4) :=
        mul_nonneg hd1 hpoly
      have hdelta : 0 ≤ 8 * ((d : ℝ) - 1) * (delta : ℝ) := by
        positivity
      have hnonneg :
          0 ≤ ((d : ℝ) - 1) *
              (((d : ℝ) - 1) * ((d : ℝ) - 2) ^ 2 +
                8 * ((d : ℝ) ^ 2 + (delta : ℝ))) -
            (d : ℝ) ^ 2 * ((d : ℝ) - 1) ^ 2 := by
        calc
          0 ≤ ((d : ℝ) - 1) *
                (4 * (d : ℝ) ^ 2 + 8 * (d : ℝ) - 4) +
              8 * ((d : ℝ) - 1) * (delta : ℝ) :=
            add_nonneg hprod hdelta
          _ = ((d : ℝ) - 1) *
                (((d : ℝ) - 1) * ((d : ℝ) - 2) ^ 2 +
                  8 * ((d : ℝ) ^ 2 + (delta : ℝ))) -
              (d : ℝ) ^ 2 * ((d : ℝ) - 1) ^ 2 := by ring
      norm_num at hnonneg ⊢
      exact hnonneg

theorem mckayWormaldDSwitchingReverseY2_classAggregate_regularMoment_upper_bound
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hd : 3 ≤ d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    (((∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z}) : ℕ) : ℝ) ≤
      (Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) : ℝ) *
        ((((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
            ((n * d : ℕ) : ℝ)) +
          8 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) *
            ((n * d * (d - 1) : ℕ) : ℝ)) := by
  let C := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let R : ℕ :=
    (n * d * (d - 1) * d -
        d * (d - 1) * (2 * (i.2.1.1 - 1))) *
      (d * (d - 1))
  have hnat :
      (∑ q : C,
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 q.1.1 z}) ≤
        Fintype.card C * R := by
    simpa [C, R] using
      (mckayWormaldDSwitchingReverseY2_classAggregate_le_raw_explicit
        i hloop htriple)
  have hcast :
      (((∑ q : C,
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 q.1.1 z}) : ℕ) : ℝ) ≤
        ((Fintype.card C * R : ℕ) : ℝ) := by
    exact_mod_cast hnat
  calc
    (((∑ q : C,
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 q.1.1 z}) : ℕ) : ℝ) ≤
        ((Fintype.card C * R : ℕ) : ℝ) := hcast
    _ = (Fintype.card C : ℝ) * (R : ℝ) := by
      norm_num [Nat.cast_mul]
    _ ≤ (Fintype.card C : ℝ) *
        ((((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
            ((n * d : ℕ) : ℝ)) +
          8 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) *
            ((n * d * (d - 1) : ℕ) : ℝ)) := by
      have hR :=
        mckayWormaldDSwitchingReverseY2Raw_regularMoment_upper_bound
          (n := n) (d := d) (delta := i.2.1.1) hn hd
      have hR' : (R : ℝ) ≤
          ((((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
              ((n * d : ℕ) : ℝ)) +
            8 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) *
              ((n * d * (d - 1) : ℕ) : ℝ)) := by
        simpa [R] using hR
      have hC : 0 ≤ (Fintype.card C : ℝ) := by
        exact_mod_cast (Nat.zero_le (Fintype.card C))
      exact mul_le_mul_of_nonneg_left hR' hC

/-- Upper bound on the class aggregate of all reverse bad choices, using the explicit raw `Y₂`
aggregate. -/
theorem mckayWormaldDSwitching_reverseBadChoice_classAggregate_le_regularMomentY2
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hd : 3 ≤ d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    (((∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseBadChoice q.1.1 z}) : ℕ) : ℝ) ≤
      (Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) : ℝ) *
        (
          (((n * d * (d - 1) * (d * (d - 1)) +
              8 * (n * d * (d - 1)) * d ^ 2 +
              2 * (2 * i.1.1) * (d * (d - 1)) *
                (n * d * (d - 1)) +
              6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
              2 * (4 * (i.2.1.1 - 1)) * d *
                (n * d * (d - 1)) : ℕ) : ℝ)) +
          ((((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
              ((n * d : ℕ) : ℝ)) +
            8 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) *
              ((n * d * (d - 1) : ℕ) : ℝ)) +
          2 * (((n * d * (d - 1) * d -
              d * (d - 1) * (2 * (i.2.1.1 - 1))) *
              (d * (d - 1)) : ℕ) : ℝ) +
          (((16 * (i.2.1.1 - 1) * (d - 2) *
              (n * d * (d - 1)) : ℕ) : ℝ))) := by
  let C : ℕ := Fintype.card
    (mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i))
  let Sbad : ℕ :=
    ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseBadChoice q.1.1 z}
  let S1 : ℕ :=
    ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY1 q.1.1 z}
  let S2 : ℕ :=
    ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z}
  let S3 : ℕ :=
    ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3 q.1.1 z}
  let S4 : ℕ :=
    ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4 q.1.1 z}
  let S15 : ℕ :=
    ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z}
  let S48 : ℕ :=
    ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}
  let B1 : ℕ :=
    n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      2 * (2 * i.1.1) * (d * (d - 1)) *
        (n * d * (d - 1)) +
      6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
      2 * (4 * (i.2.1.1 - 1)) * d *
        (n * d * (d - 1))
  let R : ℕ :=
    (n * d * (d - 1) * d -
        d * (d - 1) * (2 * (i.2.1.1 - 1))) *
      (d * (d - 1))
  let B4 : ℕ :=
    16 * (i.2.1.1 - 1) * (d - 2) *
      (n * d * (d - 1))
  let E : ℝ :=
    (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
        ((n * d : ℕ) : ℝ)) +
      8 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) *
        ((n * d * (d - 1) : ℕ) : ℝ)
  change (Sbad : ℝ) ≤
    (C : ℝ) * ((B1 : ℝ) + E + 2 * (R : ℝ) + (B4 : ℝ))
  have hcases : Sbad ≤ S1 + S2 + S3 + S4 := by
    simpa only [Sbad, S1, S2, S3, S4] using
      (mckayWormaldDSwitching_reverseBadChoice_classAggregate_le_yCases i)
  have h1 : S1 ≤ C * B1 := by
    simpa only [S1, C, B1] using
      (mckayWormaldDSwitching_reverseY1_classAggregate_le i htriple)
  have h2 : (S2 : ℝ) ≤ (C : ℝ) * E := by
    simpa only [S2, C, E] using
      (mckayWormaldDSwitchingReverseY2_classAggregate_regularMoment_upper_bound
        i hn hd hloop htriple)
  have h4 : S4 ≤ C * B4 := by
    simpa only [S4, C, B4] using
      (mckayWormaldDSwitching_reverseY4_classAggregate_le i htriple)
  have h3term : ∀ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3 q.1.1 z} ≤
        Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z} := by
    intro q
    let α := mckayWormaldDSwitchingReverseInitialChoice n d
    let f :
        {z : α // mckayWormaldDSwitchingReverseY3 q.1.1 z} →
          {z : α //
            mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∨
              mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z} :=
      fun z => ⟨z.1, by
        change mckayWormaldDSwitchingReverseY3Raw q.1.1 z.1
        exact z.2.2⟩
    exact (Fintype.card_le_of_injective f (by
      intro x y hxy
      apply Subtype.ext
      exact congrArg (fun z => z.1) hxy)).trans
        (Fintype.card_subtype_or _ _)
  have h3sum : S3 ≤ S15 + S48 := by
    calc
      S3 ≤ ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          (Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}) := by
        simp only [S3]
        apply Finset.sum_le_sum
        intro q hq
        have h := h3term q
        omega
      _ = S15 + S48 := by
        simp only [S15, S48, Finset.sum_add_distrib]
  have h3 : S3 ≤ C * (2 * R) := by
    calc
      S3 ≤ S15 + S48 := h3sum
      _ = C * (2 * R) := by
        simpa only [C, R, S15, S48] using
          (mckayWormaldDSwitchingReverseY3Raw_classAggregate_eq_explicit
            i hloop htriple)
  have h1R' : (S1 : ℝ) ≤ ((C * B1 : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h1R : (S1 : ℝ) ≤ (C : ℝ) * (B1 : ℝ) := by
    calc
      (S1 : ℝ) ≤ ((C * B1 : ℕ) : ℝ) := h1R'
      _ = (C : ℝ) * (B1 : ℝ) := by
        norm_num only [Nat.cast_mul]
  have h3R' : (S3 : ℝ) ≤ ((C * (2 * R) : ℕ) : ℝ) := by
    exact_mod_cast h3
  have h3R : (S3 : ℝ) ≤ (C : ℝ) * (2 * (R : ℝ)) := by
    calc
      (S3 : ℝ) ≤ ((C * (2 * R) : ℕ) : ℝ) := h3R'
      _ = (C : ℝ) * (2 * (R : ℝ)) := by
        norm_num only [Nat.cast_mul, Nat.cast_ofNat]
  have h4R' : (S4 : ℝ) ≤ ((C * B4 : ℕ) : ℝ) := by
    exact_mod_cast h4
  have h4R : (S4 : ℝ) ≤ (C : ℝ) * (B4 : ℝ) := by
    calc
      (S4 : ℝ) ≤ ((C * B4 : ℕ) : ℝ) := h4R'
      _ = (C : ℝ) * (B4 : ℝ) := by
        norm_num only [Nat.cast_mul]
  have hcasesR : (Sbad : ℝ) ≤
      (S1 : ℝ) + (S2 : ℝ) + (S3 : ℝ) + (S4 : ℝ) := by
    calc
      (Sbad : ℝ) ≤ ((S1 + S2 + S3 + S4 : ℕ) : ℝ) := by
        exact_mod_cast hcases
      _ = (S1 : ℝ) + (S2 : ℝ) + (S3 : ℝ) + (S4 : ℝ) := by
        push_cast
        rfl
  have hsum :
      (S1 : ℝ) + (S2 : ℝ) + (S3 : ℝ) + (S4 : ℝ) ≤
        (C : ℝ) * (B1 : ℝ) + (C : ℝ) * E +
          (C : ℝ) * (2 * (R : ℝ)) + (C : ℝ) * (B4 : ℝ) := by
    calc
      (S1 : ℝ) + (S2 : ℝ) + (S3 : ℝ) + (S4 : ℝ) =
          ((S1 : ℝ) + (S2 : ℝ)) + ((S3 : ℝ) + (S4 : ℝ)) := by ring
      _ ≤ ((C : ℝ) * (B1 : ℝ) + (C : ℝ) * E) +
          ((C : ℝ) * (2 * (R : ℝ)) + (C : ℝ) * (B4 : ℝ)) := by
        exact add_le_add (add_le_add h1R h2) (add_le_add h3R h4R)
      _ = (C : ℝ) * (B1 : ℝ) + (C : ℝ) * E +
          (C : ℝ) * (2 * (R : ℝ)) + (C : ℝ) * (B4 : ℝ) := by ring
  calc
    (Sbad : ℝ) ≤ (S1 : ℝ) + (S2 : ℝ) + (S3 : ℝ) + (S4 : ℝ) := hcasesR
    _ ≤ (C : ℝ) * (B1 : ℝ) + (C : ℝ) * E +
        (C : ℝ) * (2 * (R : ℝ)) + (C : ℝ) * (B4 : ℝ) := hsum
    _ = (C : ℝ) * ((B1 : ℝ) + E + 2 * (R : ℝ) + (B4 : ℝ)) := by ring


/-- Lower bound on the class aggregate of valid reverse labels: `C M₂²` minus `C` times the
bad-choice bound of `mckayWormaldDSwitching_reverseBadChoice_classAggregate_le_regularMomentY2`. -/
theorem mckayWormaldDSwitching_reverseClassFiber_card_ge_validLabels_regularMomentY2
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hd : 3 ≤ d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    (Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) : ℝ) *
        (((n * d * (d - 1)) ^ 2 : ℕ) : ℝ) -
      (Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) : ℝ) *
        (((n * d * (d - 1) * (d * (d - 1)) +
            8 * (n * d * (d - 1)) * d ^ 2 +
            2 * (2 * i.1.1) * (d * (d - 1)) *
              (n * d * (d - 1)) +
            6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
            2 * (4 * (i.2.1.1 - 1)) * d *
              (n * d * (d - 1)) : ℕ) : ℝ) +
          ((((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
              ((n * d : ℕ) : ℝ)) +
            8 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) *
              ((n * d * (d - 1) : ℕ) : ℝ)) +
          2 * (((n * d * (d - 1) * d -
              d * (d - 1) * (2 * (i.2.1.1 - 1))) *
              (d * (d - 1)) : ℕ) : ℝ) +
          (((16 * (i.2.1.1 - 1) * (d - 2) *
              (n * d * (d - 1)) : ℕ) : ℝ))) ≤
      (((∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {x : mckayWormaldDSwitchingLabel n d //
            mckayWormaldDSwitchingReversePredicate q.1.1 x}) : ℕ) : ℝ) := by
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let C : ℕ := Fintype.card P
  let M : ℕ := (n * d * (d - 1)) ^ 2
  let bad : P → ℕ := fun q =>
    Fintype.card
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseBadChoice q.1.1 z}
  let good : P → ℕ := fun q =>
    Fintype.card
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        ¬ mckayWormaldDSwitchingReverseBadChoice q.1.1 z}
  let valid : P → ℕ := fun q =>
    Fintype.card
      {x : mckayWormaldDSwitchingLabel n d //
        mckayWormaldDSwitchingReversePredicate q.1.1 x}
  let Sbad : ℕ := ∑ q : P, bad q
  let V : ℕ := ∑ q : P, valid q
  let B1 : ℕ :=
    n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      2 * (2 * i.1.1) * (d * (d - 1)) *
        (n * d * (d - 1)) +
      6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
      2 * (4 * (i.2.1.1 - 1)) * d *
        (n * d * (d - 1))
  let R : ℕ :=
    (n * d * (d - 1) * d -
        d * (d - 1) * (2 * (i.2.1.1 - 1))) *
      (d * (d - 1))
  let B4 : ℕ :=
    16 * (i.2.1.1 - 1) * (d - 2) *
      (n * d * (d - 1))
  let E : ℝ :=
    (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
        ((n * d : ℕ) : ℝ)) +
      8 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) *
        ((n * d * (d - 1) : ℕ) : ℝ)
  change (C : ℝ) * (M : ℝ) -
      (C : ℝ) * ((B1 : ℝ) + E + 2 * (R : ℝ) + (B4 : ℝ)) ≤
    (V : ℝ)
  have hbad : (Sbad : ℝ) ≤
      (C : ℝ) * ((B1 : ℝ) + E + 2 * (R : ℝ) + (B4 : ℝ)) := by
    simpa only [P, C, Sbad, bad, B1, E, R, B4] using
      (mckayWormaldDSwitching_reverseBadChoice_classAggregate_le_regularMomentY2
        i hn hd hloop htriple)
  have hbad_le : ∀ q : P, bad q ≤ M := by
    intro q
    have h := Fintype.card_subtype_le
      (fun z : mckayWormaldDSwitchingReverseInitialChoice n d =>
        mckayWormaldDSwitchingReverseBadChoice q.1.1 z)
    simpa only [bad, M, mckayWormaldDSwitchingReverseInitialChoice_card] using h
  have hterm : ∀ q : P, M - bad q ≤ valid q := by
    intro q
    have hgood : good q = M - bad q := by
      have h := Fintype.card_subtype_compl
        (fun z : mckayWormaldDSwitchingReverseInitialChoice n d =>
          mckayWormaldDSwitchingReverseBadChoice q.1.1 z)
      rw [mckayWormaldDSwitchingReverseInitialChoice_card] at h
      simpa only [good, bad, M] using h
    have hvalid : good q ≤ valid q := by
      simpa only [good, valid] using
        (mckayWormaldDSwitching_reverseValidLabel_card_ge_exclusionComplement
          q.1.1)
    exact hgood.symm ▸ hvalid
  have hbadNat : Sbad ≤ C * M := by
    calc
      Sbad = ∑ q : P, bad q := rfl
      _ ≤ ∑ q : P, M := by
        apply Finset.sum_le_sum
        intro q hq
        exact hbad_le q
      _ = C * M := by simp [C]
  have hsum : (∑ q : P, (M - bad q)) ≤ V := by
    apply Finset.sum_le_sum
    intro q hq
    exact hterm q
  have hsum_eq : (∑ q : P, (M - bad q)) = C * M - Sbad := by
    rw [Finset.sum_tsub_distrib (s := Finset.univ)]
    · simp [Sbad, C]
    · intro q hq
      exact hbad_le q
  have hsumR :
      (((∑ q : P, (M - bad q)) : ℕ) : ℝ) ≤ (V : ℝ) := by
    exact_mod_cast hsum
  have hsumEqR :
      (((∑ q : P, (M - bad q)) : ℕ) : ℝ) =
        (C : ℝ) * (M : ℝ) - (Sbad : ℝ) := by
    rw [hsum_eq, Nat.cast_sub hbadNat]
    push_cast
    rfl
  have hsumR' : (C : ℝ) * (M : ℝ) - (Sbad : ℝ) ≤ (V : ℝ) := by
    rw [← hsumEqR]
    exact hsumR
  calc
    (C : ℝ) * (M : ℝ) -
        (C : ℝ) * ((B1 : ℝ) + E + 2 * (R : ℝ) + (B4 : ℝ)) ≤
      (C : ℝ) * (M : ℝ) - (Sbad : ℝ) := by
      exact sub_le_sub_left hbad _
    _ ≤ (V : ℝ) := hsumR'

/-- The double-link part of the first same-side collision has no free port factor: once the
selected endpoint is fixed, truncation and the absence of triple links force the other port in the
same source cell. -/
theorem mckayWormaldDSwitching_reverseCellBadChoice_firstSameSideMate_nonLoop_card_le_doubleEndpoint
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
      Fintype.card (mckayWormaldDoubleLinkEndpoint q) *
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
    let a : pairingCellFiber q z.1.1.1
        (q.1 (z.1.1.1, z.1.1.2.1.1)).1 :=
      ⟨z.1.1.2.1.1, by rfl⟩
    let b : pairingCellFiber q z.1.1.1
        (q.1 (z.1.1.1, z.1.1.2.1.1)).1 :=
      ⟨z.1.1.2.1.2, by
        simpa only [Prod.eta] using hBC.symm⟩
    have hab : a ≠ b := by
      intro hab
      apply z.1.1.2.2
      exact congrArg (fun x : pairingCellFiber q z.1.1.1
        (q.1 (z.1.1.1, z.1.1.2.1.1)).1 => x.1) hab
    have hcard :
        2 ≤ pairingCellMultiplicity q z.1.1.1
          (q.1 (z.1.1.1, z.1.1.2.1.1)).1 := by
      have hcard_le :
          ({a, b} : Finset
            (pairingCellFiber q z.1.1.1
              (q.1 (z.1.1.1, z.1.1.2.1.1)).1)).card ≤
            (Finset.univ : Finset
              (pairingCellFiber q z.1.1.1
                (q.1 (z.1.1.1, z.1.1.2.1.1)).1)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      simpa [pairingCellMultiplicity, hab] using hcard_le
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
      mckayWormaldDoubleLinkEndpoint q × A :=
    fun z =>
      (⟨(z.1.1.1, z.1.1.2.1.1), hdouble z⟩, z.1.2)
  have hf : Function.Injective f := by
    intro x y hxy
    have hp2 :
        (x.1.1.1, x.1.1.2.1.1) =
          (y.1.1.1, y.1.1.2.1.1) := by
      exact congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q × A => r.1.1) hxy
    have hcell : x.1.1.1 = y.1.1.1 :=
      congrArg (fun r : Fin n × Fin d => r.1) hp2
    have hp3 :
        (x.1.1.1, x.1.1.2.1.2) =
          (y.1.1.1, y.1.1.2.1.2) := by
      have hxmate :
          (q.1 (x.1.1.1, x.1.1.2.1.1)).1 =
              (q.1 (x.1.1.1, x.1.1.2.1.2)).1 := by
        simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using x.2.1
      have hymate :
          (q.1 (y.1.1.1, y.1.1.2.1.1)).1 =
              (q.1 (y.1.1.1, y.1.1.2.1.2)).1 := by
        simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using y.2.1
      have hcard :
          pairingCellMultiplicity q x.1.1.1
              (q.1 (x.1.1.1, x.1.1.2.1.1)).1 = 2 :=
        (hdouble x).2
      have hab :
          (x.1.1.1, x.1.1.2.1.1) ≠
            (x.1.1.1, x.1.1.2.1.2) := by
        intro h
        exact x.1.1.2.2 (congrArg Prod.snd h)
      have hac :
          (x.1.1.1, x.1.1.2.1.1) ≠
            (y.1.1.1, y.1.1.2.1.2) := by
        intro h
        apply y.1.1.2.2
        have h' :
            (y.1.1.1, y.1.1.2.1.1) =
              (y.1.1.1, y.1.1.2.1.2) := hp2.symm.trans h
        exact congrArg Prod.snd h'
      have hpoint :=
        mckayWormaldDSwitching_point_eq_of_cell_and_mateCell_of_card_two
          (p := q)
          (a := (x.1.1.1, x.1.1.2.1.1))
          (b := (x.1.1.1, x.1.1.2.1.2))
          (c := (y.1.1.1, y.1.1.2.1.2))
          rfl hcell hxmate (by
            calc
              (q.1 (x.1.1.1, x.1.1.2.1.1)).1 =
                  (q.1 (y.1.1.1, y.1.1.2.1.1)).1 := by rw [hp2]
              _ = (q.1 (y.1.1.1, y.1.1.2.1.2)).1 := hymate)
          hcard hab hac
      exact hpoint
    have hfirst : x.1.1 = y.1.1 := by
      apply Prod.ext hcell
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg (fun r : Fin n × Fin d => r.2) hp2
      · exact congrArg (fun r : Fin n × Fin d => r.2) hp3
    have hsecond : x.1.2 = y.1.2 :=
      congrArg (fun r : mckayWormaldDoubleLinkEndpoint q × A => r.2) hxy
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  simpa [A] using Fintype.card_le_of_injective f hf

theorem mckayWormaldDSwitching_reverseCellBadChoice_secondSameSideMate_nonLoop_card_le_doubleEndpoint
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
      Fintype.card (mckayWormaldDoubleLinkEndpoint q) *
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
    let a : pairingCellFiber q z.1.2.1
        (q.1 (z.1.2.1, z.1.2.2.1.1)).1 :=
      ⟨z.1.2.2.1.1, by rfl⟩
    let b : pairingCellFiber q z.1.2.1
        (q.1 (z.1.2.1, z.1.2.2.1.1)).1 :=
      ⟨z.1.2.2.1.2, by
        simpa only [Prod.eta] using hBC.symm⟩
    have hab : a ≠ b := by
      intro hab
      apply z.1.2.2.2
      exact congrArg (fun x : pairingCellFiber q z.1.2.1
        (q.1 (z.1.2.1, z.1.2.2.1.1)).1 => x.1) hab
    have hcard :
        2 ≤ pairingCellMultiplicity q z.1.2.1
          (q.1 (z.1.2.1, z.1.2.2.1.1)).1 := by
      have hcard_le :
          ({a, b} : Finset
            (pairingCellFiber q z.1.2.1
              (q.1 (z.1.2.1, z.1.2.2.1.1)).1)).card ≤
            (Finset.univ : Finset
              (pairingCellFiber q z.1.2.1
                (q.1 (z.1.2.1, z.1.2.2.1.1)).1)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      simpa [pairingCellMultiplicity, hab] using hcard_le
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
      mckayWormaldDoubleLinkEndpoint q × A :=
    fun z =>
      (⟨(z.1.2.1, z.1.2.2.1.1), hdouble z⟩, z.1.1)
  have hf : Function.Injective f := by
    intro x y hxy
    have hp6 :
        (x.1.2.1, x.1.2.2.1.1) =
          (y.1.2.1, y.1.2.2.1.1) := by
      exact congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q × A => r.1.1) hxy
    have hcell : x.1.2.1 = y.1.2.1 :=
      congrArg (fun r : Fin n × Fin d => r.1) hp6
    have hp7 :
        (x.1.2.1, x.1.2.2.1.2) =
          (y.1.2.1, y.1.2.2.1.2) := by
      have hxmate :
          (q.1 (x.1.2.1, x.1.2.2.1.1)).1 =
              (q.1 (x.1.2.1, x.1.2.2.1.2)).1 := by
        simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using x.2.1
      have hymate :
          (q.1 (y.1.2.1, y.1.2.2.1.1)).1 =
              (q.1 (y.1.2.1, y.1.2.2.1.2)).1 := by
        simpa [mckayWormaldDSwitchingReverseLabelOfInitialChoice] using y.2.1
      have hcard :
          pairingCellMultiplicity q x.1.2.1
              (q.1 (x.1.2.1, x.1.2.2.1.1)).1 = 2 :=
        (hdouble x).2
      have hab :
          (x.1.2.1, x.1.2.2.1.1) ≠
            (x.1.2.1, x.1.2.2.1.2) := by
        intro h
        exact x.1.2.2.2 (congrArg Prod.snd h)
      have hac :
          (x.1.2.1, x.1.2.2.1.1) ≠
            (y.1.2.1, y.1.2.2.1.2) := by
        intro h
        apply y.1.2.2.2
        have h' :
            (y.1.2.1, y.1.2.2.1.1) =
              (y.1.2.1, y.1.2.2.1.2) := hp6.symm.trans h
        exact congrArg Prod.snd h'
      have hpoint :=
        mckayWormaldDSwitching_point_eq_of_cell_and_mateCell_of_card_two
          (p := q)
          (a := (x.1.2.1, x.1.2.2.1.1))
          (b := (x.1.2.1, x.1.2.2.1.2))
          (c := (y.1.2.1, y.1.2.2.1.2))
          rfl hcell hxmate (by
            calc
              (q.1 (x.1.2.1, x.1.2.2.1.1)).1 =
                  (q.1 (y.1.2.1, y.1.2.2.1.1)).1 := by rw [hp6]
              _ = (q.1 (y.1.2.1, y.1.2.2.1.2)).1 := hymate)
          hcard hab hac
      exact hpoint
    have hfirst : x.1.1 = y.1.1 :=
      congrArg (fun r : mckayWormaldDoubleLinkEndpoint q × A => r.2) hxy
    have hsecond : x.1.2 = y.1.2 := by
      apply Prod.ext hcell
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg (fun r : Fin n × Fin d => r.2) hp6
      · exact congrArg (fun r : Fin n × Fin d => r.2) hp7
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  simpa [A] using Fintype.card_le_of_injective f hf

/-- The union bound over the 15 cell collisions of a reverse bad choice, with the two same-side
double-link cases counted by double-link endpoints rather than by a free port. -/
theorem mckayWormaldDSwitching_reverseCellBadChoice_card_le_sharpDoubleEndpoint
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
        2 * Fintype.card (mckayWormaldDoubleLinkEndpoint q) *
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
          Fintype.card DE * Fintype.card A := by
    let B02 : α → Prop := fun z =>
      c02 z ∧ z.1.1 ≠ (q.1 (z.1.1, z.1.2.1.1)).1
    have hnonloop : Fintype.card {z : α // B02 z} ≤
        Fintype.card DE * Fintype.card A := by
      simpa [B02, α, c02, l, DE, A] using
        (mckayWormaldDSwitching_reverseCellBadChoice_firstSameSideMate_nonLoop_card_le_doubleEndpoint
          (q := q) ht htr)
    have hincl : ∀ z : α, c02 z → c01 z ∨ B02 z := by
      intro z hz
      by_cases hloop' : c01 z
      · exact Or.inl hloop'
      · exact Or.inr ⟨hz, by
          intro hselected
          apply hloop'
          change (q.1 (z.1.1, z.1.2.1.1)).1 = z.1.1
          exact hselected.symm⟩
    have hmono : Fintype.card {z : α // c02 z} ≤
        Fintype.card {z : α // c01 z ∨ B02 z} :=
      Fintype.card_subtype_mono _ _ hincl
    calc
      Fintype.card {z : α // c02 z} ≤
          Fintype.card {z : α // c01 z} + Fintype.card {z : α // B02 z} :=
        hmono.trans (Fintype.card_subtype_or _ _)
      _ ≤ Fintype.card LE * d * Fintype.card A +
          Fintype.card DE * Fintype.card A := Nat.add_le_add h01 hnonloop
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
        {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 = z.2.1} ≤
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
          Fintype.card DE * Fintype.card A := by
    let B14 : α → Prop := fun z =>
      c14 z ∧ z.2.1 ≠ (q.1 (z.2.1, z.2.2.1.1)).1
    have hnonloop : Fintype.card {z : α // B14 z} ≤
        Fintype.card DE * Fintype.card A := by
      simpa [B14, α, c14, l, DE, A] using
        (mckayWormaldDSwitching_reverseCellBadChoice_secondSameSideMate_nonLoop_card_le_doubleEndpoint
          (q := q) ht htr)
    have hincl : ∀ z : α, c14 z → c13 z ∨ B14 z := by
      intro z hz
      by_cases hloop' : c13 z
      · exact Or.inl hloop'
      · exact Or.inr ⟨hz, by
          intro hselected
          apply hloop'
          change (q.1 (z.2.1, z.2.2.1.1)).1 = z.2.1
          exact hselected.symm⟩
    have hmono : Fintype.card {z : α // c14 z} ≤
        Fintype.card {z : α // c13 z ∨ B14 z} :=
      Fintype.card_subtype_mono _ _ hincl
    calc
      Fintype.card {z : α // c14 z} ≤
          Fintype.card {z : α // c13 z} + Fintype.card {z : α // B14 z} :=
        hmono.trans (Fintype.card_subtype_or _ _)
      _ ≤ Fintype.card LE * d * Fintype.card A +
          Fintype.card DE * Fintype.card A := Nat.add_le_add h13 hnonloop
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
  have hbad : ∀ z : α,
      mckayWormaldDSwitchingReverseCellBadChoice q z → S01 z := by
    intro z hz
    change c01 z ∨ c02 z ∨ c03 z ∨ c04 z ∨ c05 z ∨ c06 z ∨ c07 z ∨ c08 z ∨
      c09 z ∨ c10 z ∨ c11 z ∨ c12 z ∨ c13 z ∨ c14 z ∨ c15 z at hz
    exact hz
  have hmono :
      Fintype.card {z : α // mckayWormaldDSwitchingReverseCellBadChoice q z} ≤
        Fintype.card {z : α // S01 z} := Fintype.card_subtype_mono _ _ hbad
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
            Fintype.card DE * Fintype.card A) +
          Fintype.card A * d ^ 2 + Fintype.card A * d ^ 2 +
          Fintype.card A * d ^ 2 + Fintype.card LE * d * Fintype.card A +
          Fintype.card A * d ^ 2 + Fintype.card A * Fintype.card OP +
          Fintype.card A * d ^ 2 + Fintype.card A * d ^ 2 +
          Fintype.card A * d ^ 2 + Fintype.card A * d ^ 2 +
          Fintype.card LE * d * Fintype.card A +
          (Fintype.card LE * d * Fintype.card A +
            Fintype.card DE * Fintype.card A) +
          Fintype.card LE * d * Fintype.card A := by
    gcongr
  calc
    Fintype.card {z : α // mckayWormaldDSwitchingReverseCellBadChoice q z} ≤
        Fintype.card {z : α // S01 z} := hmono
    _ ≤ Fintype.card {z : α // c01 z} + Fintype.card {z : α // c02 z} +
          Fintype.card {z : α // c03 z} + Fintype.card {z : α // c04 z} +
          Fintype.card {z : α // c05 z} + Fintype.card {z : α // c06 z} +
          Fintype.card {z : α // c07 z} + Fintype.card {z : α // c08 z} +
          Fintype.card {z : α // c09 z} + Fintype.card {z : α // c10 z} +
          Fintype.card {z : α // c11 z} + Fintype.card {z : α // c12 z} +
          Fintype.card {z : α // c13 z} + Fintype.card {z : α // c14 z} +
          Fintype.card {z : α // c15 z} := hunion
    _ ≤ _ := hsum
    _ = Fintype.card A * Fintype.card OP +
          8 * Fintype.card A * d ^ 2 +
          6 * Fintype.card LE * d * Fintype.card A +
          2 * Fintype.card DE * Fintype.card A := by ring
    _ = Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) *
          Fintype.card (mckayWormaldDSwitchingOrderedPortPair d) +
          8 * Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) * d ^ 2 +
          6 * Fintype.card (mckayWormaldLoopEndpointAll q) * d *
            Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) +
          2 * Fintype.card (mckayWormaldDoubleLinkEndpoint q) *
            Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
      rfl

/-- The class aggregate of reverse `Y₁` choices is at most
`C (nd(d-1) · d(d-1) + 8 nd(d-1) d² + 8 (δ-1) nd(d-1))`. -/
theorem mckayWormaldDSwitching_reverseY1_classAggregate_le_paperScale
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY1 q.1.1 z}) ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          8 * (i.2.1.1 - 1) * (n * d * (d - 1))) := by
  have hterm : ∀ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY1 q.1.1 z} ≤
        n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          8 * (i.2.1.1 - 1) * (n * d * (d - 1)) := by
    intro q
    have htrPred :=
      mckayWormaldConfigurationClass_tripleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have htr : mckayWormaldTripleLinkCount q.1.1 = 0 := by
      simpa [mckayWormaldClassIndexDoublePred, htriple] using htrPred
    have hloopCount :=
      mckayWormaldConfigurationClass_loopCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have hdoubleCount :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have hloopEndpoint :
        Fintype.card (mckayWormaldLoopEndpointAll q.1.1) = 2 * i.1.1 := by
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
    have hdiag := mckayWormaldDSwitching_reverseBadChoice_card_diagonal_le q.1.1
    rw [hloopEndpoint,
      mckayWormaldDSwitchingOrderedPortPair_card,
      mckayWormaldDSwitchingOrderedSameCellPair_card] at hdiag
    have hdiag' :
        Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseDiagonalBadChoice q.1.1 z} ≤ 0 := by
      calc
        Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseDiagonalBadChoice q.1.1 z} ≤
            (2 * (2 * i.1.1)) * (d * (d - 1)) *
              (n * d * (d - 1)) := hdiag
        _ = 0 := by simp [hloop]
    have hcell :=
      mckayWormaldDSwitching_reverseCellBadChoice_card_le_sharpDoubleEndpoint
        (q := q.1.1) q.1.2 htr
    rw [hloopEndpoint, hdoubleEndpoint,
      mckayWormaldDSwitchingOrderedPortPair_card,
      mckayWormaldDSwitchingOrderedSameCellPair_card] at hcell
    have hcell' :
        Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseCellBadChoice q.1.1 z} ≤
          n * d * (d - 1) * (d * (d - 1)) +
            8 * (n * d * (d - 1)) * d ^ 2 +
            8 * (i.2.1.1 - 1) * (n * d * (d - 1)) := by
      calc
        Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseCellBadChoice q.1.1 z} ≤
            n * d * (d - 1) * (d * (d - 1)) +
              8 * (n * d * (d - 1)) * d ^ 2 +
              6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
              2 * (4 * (i.2.1.1 - 1)) * (n * d * (d - 1)) := hcell
        _ = n * d * (d - 1) * (d * (d - 1)) +
              8 * (n * d * (d - 1)) * d ^ 2 +
              8 * (i.2.1.1 - 1) * (n * d * (d - 1)) := by
          rw [hloop]
          ring
    have hcard :
        Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY1 q.1.1 z} ≤
          Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseDiagonalBadChoice q.1.1 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseCellBadChoice q.1.1 z} := by
      let f :
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY1 q.1.1 z} →
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseDiagonalBadChoice q.1.1 z ∨
                mckayWormaldDSwitchingReverseCellBadChoice q.1.1 z} :=
        fun z => ⟨z.1, z.2⟩
      exact (Fintype.card_le_of_injective f (by
        intro x y hxy
        apply Subtype.ext
        exact congrArg (fun z => z.1) hxy)).trans
        (Fintype.card_subtype_or _ _)
    calc
      Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY1 q.1.1 z} ≤
          Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseDiagonalBadChoice q.1.1 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseCellBadChoice q.1.1 z} := hcard
      _ ≤ 0 + (n * d * (d - 1) * (d * (d - 1)) +
            8 * (n * d * (d - 1)) * d ^ 2 +
            8 * (i.2.1.1 - 1) * (n * d * (d - 1))) :=
        Nat.add_le_add hdiag' hcell'
      _ = n * d * (d - 1) * (d * (d - 1)) +
            8 * (n * d * (d - 1)) * d ^ 2 +
            8 * (i.2.1.1 - 1) * (n * d * (d - 1)) := by simp
  calc
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY1 q.1.1 z}) ≤
        ∑ _q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          (n * d * (d - 1) * (d * (d - 1)) +
            8 * (n * d * (d - 1)) * d ^ 2 +
            8 * (i.2.1.1 - 1) * (n * d * (d - 1))) := by
      apply Finset.sum_le_sum
      intro q hq
      exact hterm q
    _ = Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) *
        (n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          8 * (i.2.1.1 - 1) * (n * d * (d - 1))) := by
      simp

/-- Lower bound on the class aggregate of `Y₂`: the raw `Y₂` aggregate minus the `Y₁` bound.

The subtraction is done on the aggregate over the whole class, not class member by class member:
a raw `Y₂` choice is either in `Y₁` or in `Y₂`, and the raw `Y₂` choices in `Y₁` inject into the
`Y₁` choices. -/
theorem mckayWormaldDSwitching_reverseY2_classAggregate_ge_raw_sub_y1_paperScale
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        ((n * d * (d - 1) * d -
          d * (d - 1) * (2 * (i.2.1.1 - 1))) *
          (d * (d - 1))) -
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          8 * (i.2.1.1 - 1) * (n * d * (d - 1))) ≤
      ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z} := by
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let R := mckayWormaldDSwitchingReverseInitialChoice n d
  let A := Σ q : P, R
  let raw : A → Prop := fun z =>
    mckayWormaldDSwitchingReverseY2Raw z.1.1.1 z.2
  let y1 : A → Prop := fun z =>
    mckayWormaldDSwitchingReverseY1 z.1.1.1 z.2
  let y2 : A → Prop := fun z => ¬ y1 z ∧ raw z
  let eRaw : {z : A // raw z} ≃ Σ q : P, {z : R //
      mckayWormaldDSwitchingReverseY2Raw q.1.1 z} :=
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, by
          simpa [raw] using z.2⟩⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, by
          simpa [raw] using z.2.2⟩
      left_inv := by intro z; rfl
      right_inv := by intro z; rfl }
  let eY1 : {z : A // y1 z} ≃ Σ q : P, {z : R //
      mckayWormaldDSwitchingReverseY1 q.1.1 z} :=
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, by
          simpa [y1] using z.2⟩⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, by
          simpa [y1] using z.2.2⟩
      left_inv := by intro z; rfl
      right_inv := by intro z; rfl }
  let eY2 : {z : A // y2 z} ≃ Σ q : P, {z : R //
      mckayWormaldDSwitchingReverseY2 q.1.1 z} :=
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, by
          simpa only [mckayWormaldDSwitchingReverseY2, y2, y1, raw] using z.2⟩⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, by
          simpa only [mckayWormaldDSwitchingReverseY2, y2, y1, raw] using z.2.2⟩
      left_inv := by intro z; rfl
      right_inv := by intro z; rfl }
  have hRawCard : Fintype.card {z : A // raw z} = ∑ q : P, Fintype.card
      {z : R // mckayWormaldDSwitchingReverseY2Raw q.1.1 z} := by
    rw [Fintype.card_congr eRaw, Fintype.card_sigma]
  have hY1Card : Fintype.card {z : A // y1 z} = ∑ q : P, Fintype.card
      {z : R // mckayWormaldDSwitchingReverseY1 q.1.1 z} := by
    rw [Fintype.card_congr eY1, Fintype.card_sigma]
  have hY2Card : Fintype.card {z : A // y2 z} = ∑ q : P, Fintype.card
      {z : R // mckayWormaldDSwitchingReverseY2 q.1.1 z} := by
    rw [Fintype.card_congr eY2, Fintype.card_sigma]
  have hcomp : Fintype.card {z : A // y2 z} ≥
      Fintype.card {z : A // raw z} - Fintype.card {z : A // y1 z} := by
    let B := {z : A // raw z}
    have hsplit : Fintype.card {z : B // ¬ y1 z.1} =
        Fintype.card B - Fintype.card {z : B // y1 z.1} := by
      exact Fintype.card_subtype_compl (α := B)
        (fun z : B => y1 z.1)
    have hinter : Fintype.card {z : B // y1 z.1} ≤
        Fintype.card {z : A // y1 z} := by
      exact Fintype.card_le_of_injective (fun z => ⟨z.1.1, z.2⟩) (by
        intro x y hxy
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun z => z.1) hxy)
    have hsub : Fintype.card B - Fintype.card {z : A // y1 z} ≤
        Fintype.card B - Fintype.card {z : B // y1 z.1} :=
      Nat.sub_le_sub_left hinter _
    let e : {z : B // ¬ y1 z.1} ≃ {z : A // y2 z} :=
      { toFun := fun z => ⟨z.1.1, by
            simpa [y2, y1, raw] using
              (show ¬ y1 z.1 ∧ raw z.1 from ⟨z.2, z.1.2⟩)⟩
        invFun := fun z => ⟨⟨z.1, z.2.2⟩, by
            simpa [y2, y1, raw] using z.2.1⟩
        left_inv := by intro z; rfl
        right_inv := by intro z; rfl }
    calc
      Fintype.card {z : A // y2 z} =
          Fintype.card {z : B // ¬ y1 z.1} :=
        (Fintype.card_congr e).symm
      _ = Fintype.card B - Fintype.card {z : B // y1 z.1} := hsplit
      _ ≥ Fintype.card B - Fintype.card {z : A // y1 z} := hsub
      _ = Fintype.card {z : A // raw z} -
          Fintype.card {z : A // y1 z} := by rfl
  let C : ℕ := Fintype.card P
  let Rcount : ℕ :=
    (n * d * (d - 1) * d -
        d * (d - 1) * (2 * (i.2.1.1 - 1))) *
      (d * (d - 1))
  let B1 : ℕ :=
    n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      8 * (i.2.1.1 - 1) * (n * d * (d - 1))
  have hdiff : (∑ q : P, Fintype.card
      {z : R // mckayWormaldDSwitchingReverseY2Raw q.1.1 z}) -
      (∑ q : P, Fintype.card
      {z : R // mckayWormaldDSwitchingReverseY1 q.1.1 z}) ≤
      ∑ q : P, Fintype.card
      {z : R // mckayWormaldDSwitchingReverseY2 q.1.1 z} := by
    rw [← hRawCard, ← hY1Card, ← hY2Card]
    exact hcomp
  have hraw : (∑ q : P, Fintype.card
      {z : R // mckayWormaldDSwitchingReverseY2Raw q.1.1 z}) = C * Rcount := by
    simpa only [P, C, Rcount, R] using
      (mckayWormaldDSwitchingReverseY2Raw_classAggregate_eq_explicit
        i hloop htriple)
  have hy1 : (∑ q : P, Fintype.card
      {z : R // mckayWormaldDSwitchingReverseY1 q.1.1 z}) ≤ C * B1 := by
    simpa only [P, C, B1, R] using
      (mckayWormaldDSwitching_reverseY1_classAggregate_le_paperScale
        i hloop htriple)
  change C * Rcount - C * B1 ≤ ∑ q : P, Fintype.card
      {z : R // mckayWormaldDSwitchingReverseY2 q.1.1 z}
  calc
    C * Rcount - C * B1 ≤ C * Rcount - ∑ q : P, Fintype.card
        {z : R // mckayWormaldDSwitchingReverseY1 q.1.1 z} :=
      Nat.sub_le_sub_left hy1 _
    _ = (∑ q : P, Fintype.card
        {z : R // mckayWormaldDSwitchingReverseY2Raw q.1.1 z}) -
        (∑ q : P, Fintype.card
        {z : R // mckayWormaldDSwitchingReverseY1 q.1.1 z}) := by
      rw [hraw]
    _ ≤ _ := hdiff

set_option maxHeartbeats 2400000 in
/-- Lower bound on the class aggregate of `Y₃`: it is at least
`C · 2 (nd(d-1)d - 2d(d-1)(δ-1)) d(d-1)`, the sum of the class aggregates of the two raw `Y₃`
cases (`mckayWormaldDSwitchingReverseY3Raw_classAggregate_eq_explicit`), minus the `Y₁` bound and
minus the class aggregate of the overlap of the two cases.

The two cases `{p1,p5}` and `{p4,p8}` of raw `Y₃` are combined exactly before subtracting; after
the `Y₁` part is bounded by the `Y₁` aggregate, the only correction left is the overlap of the two
cases, which is estimated separately. -/
theorem mckayWormaldDSwitching_reverseY3_classAggregate_ge_paperScale_sub_y1_overlap
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (2 * (n * d * (d - 1) * d -
          d * (d - 1) * (2 * (i.2.1.1 - 1))) *
          (d * (d - 1))) -
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          8 * (i.2.1.1 - 1) * (n * d * (d - 1))) -
      (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}) ≤
      ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3 q.1.1 z} := by
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let R := mckayWormaldDSwitchingReverseInitialChoice n d
  let C : ℕ := Fintype.card P
  let Rcount : ℕ :=
    (n * d * (d - 1) * d -
        d * (d - 1) * (2 * (i.2.1.1 - 1))) *
      (d * (d - 1))
  let B1 : ℕ :=
    n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      8 * (i.2.1.1 - 1) * (n * d * (d - 1))
  let S3 : ℕ :=
    ∑ q : P, Fintype.card
      {z : R // mckayWormaldDSwitchingReverseY3 q.1.1 z}
  let I : ℕ :=
    ∑ q : P, Fintype.card
      {z : R // mckayWormaldDSwitchingReverseY1 q.1.1 z ∧
        (mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∨
          mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z)}
  let O : ℕ :=
    ∑ q : P, Fintype.card
      {z : R // mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}
  let S1 : ℕ :=
    ∑ q : P, Fintype.card
      {z : R // mckayWormaldDSwitchingReverseY1 q.1.1 z}
  have hIle : I ≤ S1 := by
    simp only [I, S1]
    apply Finset.sum_le_sum
    intro q hq
    exact Fintype.card_le_of_injective
      (fun z => ⟨z.1, z.2.1⟩)
      (by
        intro x y hxy
        apply Subtype.ext
        exact congrArg (fun z => z.1) hxy)
  have hY1 : S1 ≤ C * B1 := by
    simpa only [P, C, B1, R] using
      (mckayWormaldDSwitching_reverseY1_classAggregate_le_paperScale
        i hloop htriple)
  have hI : I ≤ C * B1 := hIle.trans hY1
  have hEq : S3 + I + O = C * (2 * Rcount) := by
    simpa only [P, C, R, S3, I, O, Rcount] using
      (mckayWormaldDSwitchingReverseY3_classAggregate_add_y1Raw_add_overlap_eq_explicit
        i hloop htriple)
  have hcore : C * (2 * Rcount) - C * B1 - O ≤ S3 := by
    omega
  simpa [P, R, C, Rcount, B1, O, S3, Nat.mul_assoc] using hcore

/-- Upper bound on the class aggregate of all reverse bad choices, with the sharper `Y₁` bound of
`mckayWormaldDSwitching_reverseY1_classAggregate_le_paperScale`. -/
theorem mckayWormaldDSwitching_reverseBadChoice_classAggregate_le_regularMomentY2_paperScale
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hd : 3 ≤ d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    (((∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseBadChoice q.1.1 z}) : ℕ) : ℝ) ≤
      (Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) : ℝ) *
        (
          (((n * d * (d - 1) * (d * (d - 1)) +
              8 * (n * d * (d - 1)) * d ^ 2 +
              8 * (i.2.1.1 - 1) * (n * d * (d - 1)) : ℕ) : ℝ)) +
          ((((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
              ((n * d : ℕ) : ℝ)) +
            8 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) *
              ((n * d * (d - 1) : ℕ) : ℝ)) +
          2 * (((n * d * (d - 1) * d -
              d * (d - 1) * (2 * (i.2.1.1 - 1))) *
              (d * (d - 1)) : ℕ) : ℝ) +
          (((16 * (i.2.1.1 - 1) * (d - 2) *
              (n * d * (d - 1)) : ℕ) : ℝ))) := by
  let C : ℕ := Fintype.card
    (mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i))
  let Sbad : ℕ :=
    ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseBadChoice q.1.1 z}
  let S1 : ℕ :=
    ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY1 q.1.1 z}
  let S2 : ℕ :=
    ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z}
  let S3 : ℕ :=
    ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3 q.1.1 z}
  let S4 : ℕ :=
    ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4 q.1.1 z}
  let S15 : ℕ :=
    ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z}
  let S48 : ℕ :=
    ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}
  let B1 : ℕ :=
    n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      8 * (i.2.1.1 - 1) * (n * d * (d - 1))
  let R : ℕ :=
    (n * d * (d - 1) * d -
        d * (d - 1) * (2 * (i.2.1.1 - 1))) *
      (d * (d - 1))
  let B4 : ℕ :=
    16 * (i.2.1.1 - 1) * (d - 2) *
      (n * d * (d - 1))
  let E : ℝ :=
    (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
        ((n * d : ℕ) : ℝ)) +
      8 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) *
        ((n * d * (d - 1) : ℕ) : ℝ)
  change (Sbad : ℝ) ≤
    (C : ℝ) * ((B1 : ℝ) + E + 2 * (R : ℝ) + (B4 : ℝ))
  have hcases : Sbad ≤ S1 + S2 + S3 + S4 := by
    simpa only [Sbad, S1, S2, S3, S4] using
      (mckayWormaldDSwitching_reverseBadChoice_classAggregate_le_yCases i)
  have h1 : S1 ≤ C * B1 := by
    simpa only [S1, C, B1] using
      (mckayWormaldDSwitching_reverseY1_classAggregate_le_paperScale
        i hloop htriple)
  have h2 : (S2 : ℝ) ≤ (C : ℝ) * E := by
    simpa only [S2, C, E] using
      (mckayWormaldDSwitchingReverseY2_classAggregate_regularMoment_upper_bound
        i hn hd hloop htriple)
  have h4 : S4 ≤ C * B4 := by
    simpa only [S4, C, B4] using
      (mckayWormaldDSwitching_reverseY4_classAggregate_le i htriple)
  have h3term : ∀ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3 q.1.1 z} ≤
        Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z} := by
    intro q
    let α := mckayWormaldDSwitchingReverseInitialChoice n d
    let f :
        {z : α // mckayWormaldDSwitchingReverseY3 q.1.1 z} →
          {z : α //
            mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∨
              mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z} :=
      fun z => ⟨z.1, by
        change mckayWormaldDSwitchingReverseY3Raw q.1.1 z.1
        exact z.2.2⟩
    exact (Fintype.card_le_of_injective f (by
      intro x y hxy
      apply Subtype.ext
      exact congrArg (fun z => z.1) hxy)).trans
        (Fintype.card_subtype_or _ _)
  have h3sum : S3 ≤ S15 + S48 := by
    calc
      S3 ≤ ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          (Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}) := by
        simp only [S3]
        apply Finset.sum_le_sum
        intro q hq
        have h := h3term q
        omega
      _ = S15 + S48 := by
        simp only [S15, S48, Finset.sum_add_distrib]
  have h3 : S3 ≤ C * (2 * R) := by
    calc
      S3 ≤ S15 + S48 := h3sum
      _ = C * (2 * R) := by
        simpa only [C, R, S15, S48] using
          (mckayWormaldDSwitchingReverseY3Raw_classAggregate_eq_explicit
            i hloop htriple)
  have h1R' : (S1 : ℝ) ≤ ((C * B1 : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h1R : (S1 : ℝ) ≤ (C : ℝ) * (B1 : ℝ) := by
    calc
      (S1 : ℝ) ≤ ((C * B1 : ℕ) : ℝ) := h1R'
      _ = (C : ℝ) * (B1 : ℝ) := by
        norm_num only [Nat.cast_mul]
  have h3R' : (S3 : ℝ) ≤ ((C * (2 * R) : ℕ) : ℝ) := by
    exact_mod_cast h3
  have h3R : (S3 : ℝ) ≤ (C : ℝ) * (2 * (R : ℝ)) := by
    calc
      (S3 : ℝ) ≤ ((C * (2 * R) : ℕ) : ℝ) := h3R'
      _ = (C : ℝ) * (2 * (R : ℝ)) := by
        norm_num only [Nat.cast_mul, Nat.cast_ofNat]
  have h4R' : (S4 : ℝ) ≤ ((C * B4 : ℕ) : ℝ) := by
    exact_mod_cast h4
  have h4R : (S4 : ℝ) ≤ (C : ℝ) * (B4 : ℝ) := by
    calc
      (S4 : ℝ) ≤ ((C * B4 : ℕ) : ℝ) := h4R'
      _ = (C : ℝ) * (B4 : ℝ) := by
        norm_num only [Nat.cast_mul]
  have hcasesR : (Sbad : ℝ) ≤
      (S1 : ℝ) + (S2 : ℝ) + (S3 : ℝ) + (S4 : ℝ) := by
    calc
      (Sbad : ℝ) ≤ ((S1 + S2 + S3 + S4 : ℕ) : ℝ) := by
        exact_mod_cast hcases
      _ = (S1 : ℝ) + (S2 : ℝ) + (S3 : ℝ) + (S4 : ℝ) := by
        push_cast
        rfl
  have hsum :
      (S1 : ℝ) + (S2 : ℝ) + (S3 : ℝ) + (S4 : ℝ) ≤
        (C : ℝ) * (B1 : ℝ) + (C : ℝ) * E +
          (C : ℝ) * (2 * (R : ℝ)) + (C : ℝ) * (B4 : ℝ) := by
    calc
      (S1 : ℝ) + (S2 : ℝ) + (S3 : ℝ) + (S4 : ℝ) =
          ((S1 : ℝ) + (S2 : ℝ)) + ((S3 : ℝ) + (S4 : ℝ)) := by ring
      _ ≤ ((C : ℝ) * (B1 : ℝ) + (C : ℝ) * E) +
          ((C : ℝ) * (2 * (R : ℝ)) + (C : ℝ) * (B4 : ℝ)) := by
        exact add_le_add (add_le_add h1R h2) (add_le_add h3R h4R)
      _ = (C : ℝ) * (B1 : ℝ) + (C : ℝ) * E +
          (C : ℝ) * (2 * (R : ℝ)) + (C : ℝ) * (B4 : ℝ) := by ring
  calc
    (Sbad : ℝ) ≤ (S1 : ℝ) + (S2 : ℝ) + (S3 : ℝ) + (S4 : ℝ) := hcasesR
    _ ≤ (C : ℝ) * (B1 : ℝ) + (C : ℝ) * E +
        (C : ℝ) * (2 * (R : ℝ)) + (C : ℝ) * (B4 : ℝ) := hsum
    _ = (C : ℝ) * ((B1 : ℝ) + E + 2 * (R : ℝ) + (B4 : ℝ)) := by ring

/-- The averaged bracket on valid reverse labels: their class aggregate `V` satisfies
`C M₂² - C E ≤ V ≤ C M₂²`, where `E` is the explicit bad-choice bound and `C` the size of the
class with one fewer double link. -/
theorem mckayWormaldDSwitching_reverseAverage_count_bracket_paperScale
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hd : 3 ≤ d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    (Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) : ℝ) *
        (((n * d * (d - 1)) ^ 2 : ℕ) : ℝ) -
      (Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) : ℝ) *
        (
          (((n * d * (d - 1) * (d * (d - 1)) +
              8 * (n * d * (d - 1)) * d ^ 2 +
              8 * (i.2.1.1 - 1) * (n * d * (d - 1)) : ℕ) : ℝ)) +
          ((((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
              ((n * d : ℕ) : ℝ)) +
            8 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) *
              ((n * d * (d - 1) : ℕ) : ℝ)) +
          2 * (((n * d * (d - 1) * d -
              d * (d - 1) * (2 * (i.2.1.1 - 1))) *
              (d * (d - 1)) : ℕ) : ℝ) +
          (((16 * (i.2.1.1 - 1) * (d - 2) *
              (n * d * (d - 1)) : ℕ) : ℝ))) ≤
      (((∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {x : mckayWormaldDSwitchingLabel n d //
            mckayWormaldDSwitchingReversePredicate q.1.1 x}) : ℕ) : ℝ) ∧
      (((∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {x : mckayWormaldDSwitchingLabel n d //
            mckayWormaldDSwitchingReversePredicate q.1.1 x}) : ℕ) : ℝ) ≤
        (Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) : ℝ) *
          (((n * d * (d - 1)) ^ 2 : ℕ) : ℝ) := by
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let C : ℕ := Fintype.card P
  let M : ℕ := (n * d * (d - 1)) ^ 2
  let Sbad : ℕ :=
    ∑ q : P,
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseBadChoice q.1.1 z}
  let bad : P → ℕ := fun q =>
    Fintype.card
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseBadChoice q.1.1 z}
  let good : P → ℕ := fun q =>
    Fintype.card
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        ¬ mckayWormaldDSwitchingReverseBadChoice q.1.1 z}
  let V : ℕ :=
    ∑ q : P,
      Fintype.card
        {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q.1.1 x}
  let B1 : ℕ :=
    n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      8 * (i.2.1.1 - 1) * (n * d * (d - 1))
  let R : ℕ :=
    (n * d * (d - 1) * d -
        d * (d - 1) * (2 * (i.2.1.1 - 1))) *
      (d * (d - 1))
  let B4 : ℕ :=
    16 * (i.2.1.1 - 1) * (d - 2) *
      (n * d * (d - 1))
  let E : ℝ :=
    (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
        ((n * d : ℕ) : ℝ)) +
      8 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) *
        ((n * d * (d - 1) : ℕ) : ℝ)
  change ((C : ℝ) * (M : ℝ) -
      (C : ℝ) * ((B1 : ℝ) + E + 2 * (R : ℝ) + (B4 : ℝ)) ≤
        (V : ℝ)) ∧
    (V : ℝ) ≤ (C : ℝ) * (M : ℝ)
  have hbad : (Sbad : ℝ) ≤
      (C : ℝ) * ((B1 : ℝ) + E + 2 * (R : ℝ) + (B4 : ℝ)) := by
    simpa only [P, C, Sbad, bad, B1, E, R, B4] using
      (mckayWormaldDSwitching_reverseBadChoice_classAggregate_le_regularMomentY2_paperScale
        i hn hd hloop htriple)
  have hbad_le : ∀ q : P, bad q ≤ M := by
    intro q
    have h := Fintype.card_subtype_le
      (fun z : mckayWormaldDSwitchingReverseInitialChoice n d =>
        mckayWormaldDSwitchingReverseBadChoice q.1.1 z)
    simpa only [bad, M, mckayWormaldDSwitchingReverseInitialChoice_card] using h
  have hgood_le : ∀ q : P, M - bad q ≤
      Fintype.card
        {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q.1.1 x} := by
    intro q
    have hgood : good q = M - bad q := by
      have h := Fintype.card_subtype_compl
        (fun z : mckayWormaldDSwitchingReverseInitialChoice n d =>
          mckayWormaldDSwitchingReverseBadChoice q.1.1 z)
      rw [mckayWormaldDSwitchingReverseInitialChoice_card] at h
      simpa only [good, bad, M] using h
    have hvalid : good q ≤
        Fintype.card
          {x : mckayWormaldDSwitchingLabel n d //
            mckayWormaldDSwitchingReversePredicate q.1.1 x} := by
      simpa only [good] using
        (mckayWormaldDSwitching_reverseValidLabel_card_ge_exclusionComplement
          q.1.1)
    exact hgood.symm ▸ hvalid
  have hsum :
      (∑ q : P, (M - bad q)) ≤ V := by
    apply Finset.sum_le_sum
    intro q hq
    exact hgood_le q
  have hbadNat : Sbad ≤ C * M := by
    calc
      Sbad = ∑ q : P, bad q := rfl
      _ ≤ ∑ q : P, M := by
        apply Finset.sum_le_sum
        intro q hq
        exact hbad_le q
      _ = C * M := by simp [C]
  have hsum_eq : (∑ q : P, (M - bad q)) = C * M - Sbad := by
    rw [Finset.sum_tsub_distrib (s := Finset.univ)]
    · simp [Sbad, C, bad]
    · intro q hq
      exact hbad_le q
  have hsumR :
      (((∑ q : P, (M - bad q)) : ℕ) : ℝ) ≤ (V : ℝ) := by
    exact_mod_cast hsum
  have hsumEqR :
      (((∑ q : P, (M - bad q)) : ℕ) : ℝ) =
        (C : ℝ) * (M : ℝ) - (Sbad : ℝ) := by
    rw [hsum_eq, Nat.cast_sub hbadNat]
    push_cast
    rfl
  have hsumR' : (C : ℝ) * (M : ℝ) - (Sbad : ℝ) ≤ (V : ℝ) := by
    rw [← hsumEqR]
    exact hsumR
  have hlower : (C : ℝ) * (M : ℝ) -
      (C : ℝ) * ((B1 : ℝ) + E + 2 * (R : ℝ) + (B4 : ℝ)) ≤
        (V : ℝ) := by
    calc
      (C : ℝ) * (M : ℝ) -
          (C : ℝ) * ((B1 : ℝ) + E + 2 * (R : ℝ) + (B4 : ℝ)) ≤
          (C : ℝ) * (M : ℝ) - (Sbad : ℝ) := by
        exact sub_le_sub_left hbad _
      _ ≤ (V : ℝ) := hsumR'
  have hvalid_le : ∀ q : P,
      Fintype.card
          {x : mckayWormaldDSwitchingLabel n d //
            mckayWormaldDSwitchingReversePredicate q.1.1 x} ≤ M := by
    intro q
    have h :=
      mckayWormaldDSwitching_reverseLabelFiber_card_le_initialChoices
        (q := q.1.1)
    simpa only [M, mckayWormaldDSwitchingReverseInitialChoice_card] using h
  have hVnat : V ≤ C * M := by
    calc
      V = ∑ q : P,
          Fintype.card
            {x : mckayWormaldDSwitchingLabel n d //
              mckayWormaldDSwitchingReversePredicate q.1.1 x} := rfl
      _ ≤ ∑ q : P, M := by
        apply Finset.sum_le_sum
        intro q hq
        exact hvalid_le q
      _ = C * M := by simp [C]
  have hupper : (V : ℝ) ≤ (C : ℝ) * (M : ℝ) := by
    calc
      (V : ℝ) ≤ ((C * M : ℕ) : ℝ) := by exact_mod_cast hVnat
      _ = (C : ℝ) * (M : ℝ) := by
        norm_num only [Nat.cast_mul]
  exact ⟨hlower, hupper⟩

/-- Arithmetic for the raw `Y₂` term: normalized by `M₂²`, the polynomial
`(nd(d-1)d - 2d(d-1)(δ-1)) d(d-1)` is within `6 (d² + δ) / M₂` of the main term
`M₃² / (M M₂²)`, where `M = nd` and `M₃ = nd(d-1)(d-2)`. -/
theorem mckayWormald_regularY2_raw_mainTerm_error
    {n d delta : ℕ} (hn : 0 < n) (hd : 3 ≤ d)
    (hdelta : 0 < delta)
    (hdeltaN : ((delta - 1 : ℕ) : ℝ) ≤ (n : ℝ))
    (hscale : d ^ 2 ≤ n) :
    abs (
      (((n * d * (d - 1) * d -
        d * (d - 1) * (2 * (delta - 1))) *
        (d * (d - 1)) : ℕ) : ℝ) /
          (((n * d * (d - 1) : ℕ) : ℝ) ^ 2) -
        (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2) /
          (((n * d : ℕ) : ℝ) *
            ((n * d * (d - 1) : ℕ) : ℝ) ^ 2)) ≤
      6 * ((d : ℝ) ^ 2 + (delta : ℝ)) /
        ((n * d * (d - 1) : ℕ) : ℝ) := by
  have hdn1 : 1 ≤ d := by omega
  have hdn2 : 2 ≤ d := by omega
  have hdelta1 : 1 ≤ delta := by omega
  have hRnat :
      d * (d - 1) * (2 * (delta - 1)) ≤
        n * d * (d - 1) * d := by
    have hdeltaNnat : delta - 1 ≤ n := by
      exact_mod_cast hdeltaN
    have hsmall : 2 * (delta - 1) ≤ n * d := by
      have h1 : 2 * (delta - 1) ≤ 2 * n := by omega
      have h2 : 2 * n ≤ n * d := by nlinarith
      exact h1.trans h2
    have hmul := Nat.mul_le_mul_left (d * (d - 1)) hsmall
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmul
  push_cast
  rw [Nat.cast_sub hRnat]
  push_cast
  rw [Nat.cast_sub hdn1, Nat.cast_sub hdn2, Nat.cast_sub hdelta1]
  norm_num only [Nat.cast_ofNat]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdeltaR : (1 : ℝ) ≤ (delta : ℝ) := by
    exact_mod_cast hdelta1
  have hscaleR : (d : ℝ) ^ 2 ≤ (n : ℝ) := by
    exact_mod_cast hscale
  have hd1 : 0 < (d : ℝ) - 1 := by linarith
  have hM : 0 < (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := by positivity
  have hdnNat : d * (d - 1) ≤ n := by
    calc
      d * (d - 1) ≤ d * d :=
        Nat.mul_le_mul_left d (Nat.sub_le d 1)
      _ = d ^ 2 := by ring
      _ ≤ n := hscale
  have hdnR :
      (d : ℝ) * ((d : ℝ) - 1) ≤ (n : ℝ) := by
    exact_mod_cast hdnNat
  have hprodNat :
      d * (d - 1) * (delta - 1) ≤ n * delta := by
    calc
      d * (d - 1) * (delta - 1) ≤ n * (delta - 1) :=
        Nat.mul_le_mul_right (delta - 1) hdnNat
      _ ≤ n * delta := Nat.mul_le_mul_left n (Nat.sub_le delta 1)
  have hprodR :
      (d : ℝ) * ((d : ℝ) - 1) * ((delta : ℝ) - 1) ≤
        (n : ℝ) * (delta : ℝ) := by
    exact_mod_cast hprodNat
  have h1R :
      4 * (n : ℝ) * ((d : ℝ) - 1) ^ 2 ≤
        4 * (n : ℝ) * (d : ℝ) ^ 2 := by
    gcongr
    nlinarith [sq_nonneg (d : ℝ)]
  have h2R :
      2 * (d : ℝ) * ((delta : ℝ) - 1) * ((d : ℝ) - 1) ≤
        2 * (n : ℝ) * (delta : ℝ) := by
    nlinarith [hprodR]
  have hA :
      (4 * (n : ℝ) * ((d : ℝ) - 1) +
          2 * (d : ℝ) * ((delta : ℝ) - 1)) * ((d : ℝ) - 1) ≤
        6 * ((d : ℝ) ^ 2 + (delta : ℝ)) * (n : ℝ) := by
    calc
      (4 * (n : ℝ) * ((d : ℝ) - 1) +
          2 * (d : ℝ) * ((delta : ℝ) - 1)) * ((d : ℝ) - 1) =
          4 * (n : ℝ) * ((d : ℝ) - 1) ^ 2 +
            2 * (d : ℝ) * ((delta : ℝ) - 1) * ((d : ℝ) - 1) := by
        ring
      _ ≤ 4 * (n : ℝ) * (d : ℝ) ^ 2 +
          2 * (n : ℝ) * (delta : ℝ) := add_le_add h1R h2R
      _ ≤ 6 * ((d : ℝ) ^ 2 + (delta : ℝ)) * (n : ℝ) := by
        nlinarith [mul_nonneg (le_of_lt hnR)
          (show 0 ≤ (d : ℝ) ^ 2 + (delta : ℝ) by positivity)]
  have hnumden : 0 < (n : ℝ) ^ 2 * (d : ℝ) := by positivity
  have hD :
      (((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) * (d : ℝ) -
          (d : ℝ) * ((d : ℝ) - 1) *
            (2 * ((delta : ℝ) - 1))) *
        ((d : ℝ) * ((d : ℝ) - 1))) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ 2 -
        ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
            ((d : ℝ) - 2)) ^ 2 /
          (((n : ℝ) * (d : ℝ)) *
            ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ 2) =
        2 * (2 * (n : ℝ) * ((d : ℝ) - 1) -
            (d : ℝ) * ((delta : ℝ) - 1)) /
          ((n : ℝ) ^ 2 * (d : ℝ)) := by
    field_simp [ne_of_gt hnR,
      ne_of_gt (show 0 < (n : ℝ) * d by positivity), ne_of_gt hM]
    ring
  rw [hD, abs_div, abs_of_pos hnumden]
  have hnum :
      abs (2 * (2 * (n : ℝ) * ((d : ℝ) - 1) -
        (d : ℝ) * ((delta : ℝ) - 1))) ≤
        4 * (n : ℝ) * ((d : ℝ) - 1) +
          2 * (d : ℝ) * ((delta : ℝ) - 1) := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by linarith)
      (show 0 ≤ (d : ℝ) - 1 by linarith),
      mul_nonneg (show 0 ≤ (d : ℝ) by linarith)
        (show 0 ≤ (delta : ℝ) - 1 by linarith)]
  calc
    abs (2 * (2 * (n : ℝ) * ((d : ℝ) - 1) -
        (d : ℝ) * ((delta : ℝ) - 1))) /
          ((n : ℝ) ^ 2 * (d : ℝ)) ≤
        (4 * (n : ℝ) * ((d : ℝ) - 1) +
          2 * (d : ℝ) * ((delta : ℝ) - 1)) /
          ((n : ℝ) ^ 2 * (d : ℝ)) := by
      exact div_le_div_of_nonneg_right hnum (le_of_lt hnumden)
    _ ≤ 6 * ((d : ℝ) ^ 2 + (delta : ℝ)) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) := by
      apply (div_le_div_iff₀ hnumden hM).2
      nlinarith [hA]

/-- The polynomial correction in the averaged `Y₂` remainder is of order `(d² + δ) / y`:
`(y d(d-1) + 8 y d² + 8 (δ-1) y) / y² ≤ 9 (d² + δ) / y` for `y > 0`, `d ≥ 3`, `δ ≥ 1`.  It is
applied with `y = M₂`. -/
theorem mckayWormald_regularY2_error_budget_bound
    {y d delta : ℝ} (hy : 0 < y) (hd : 3 ≤ d) (hdelta : 1 ≤ delta) :
    (y * (d * (d - 1)) + 8 * y * d ^ 2 +
        8 * (delta - 1) * y) / y ^ 2 ≤
      9 * ((d ^ 2 + delta) / y) := by
  have hsq : 0 < y ^ 2 := sq_pos_of_pos hy
  have hdirect :
      (y * (d * (d - 1)) + 8 * y * d ^ 2 +
          8 * (delta - 1) * y) / y ^ 2 ≤
        ((9 : ℝ) * (d ^ 2 + delta)) / y := by
    apply (div_le_div_iff₀ hsq hy).2
    nlinarith [mul_nonneg (le_of_lt hy)
      (show 0 ≤ d ^ 2 + delta by positivity),
      mul_nonneg (show 0 ≤ y by linarith) (show 0 ≤ d by linarith),
      mul_nonneg (show 0 ≤ d - 1 by linarith) (show 0 ≤ d by linarith),
      mul_nonneg (show 0 ≤ delta - 1 by linarith)
        (show 0 ≤ y by linarith)]
  calc
    _ ≤ ((9 : ℝ) * (d ^ 2 + delta)) / y := hdirect
    _ = 9 * ((d ^ 2 + delta) / y) := by ring

/-- Real-variable form of the main-term estimate for the raw `Y₃` polynomial. -/
theorem mckayWormald_regularY3_raw_mainTerm_error_real
    {n d delta : ℝ} (hn : 0 < n) (hd : 3 ≤ d) (hdelta : 1 ≤ delta)
    (hscale : d ^ 2 ≤ n) :
    abs (
      (2 * (n * d - 2 * (delta - 1)) / n ^ 2) -
        2 * (d - 1) ^ 2 / (n * d)) ≤
      8 * (d ^ 2 + delta) / (n * d * (d - 1)) := by
  have hd1 : 0 < d - 1 := by linarith
  have hnd : 0 < n * d * (d - 1) := by positivity
  have hn2d : 0 < n ^ 2 * d := by positivity
  have hdiff :
      (2 * (n * d - 2 * (delta - 1)) / n ^ 2) -
          2 * (d - 1) ^ 2 / (n * d) =
        (2 * (2 * d - 1) * n - 4 * (delta - 1) * d) /
          (n ^ 2 * d) := by
    field_simp [ne_of_gt hn, ne_of_gt (show 0 < d by linarith)]
    ring
  rw [hdiff, abs_div, abs_of_pos hn2d]
  have hnum :
      abs (2 * (2 * d - 1) * n - 4 * (delta - 1) * d) *
          (d - 1) ≤
        8 * (d ^ 2 + delta) * n := by
    calc
      abs (2 * (2 * d - 1) * n - 4 * (delta - 1) * d) *
            (d - 1) =
          abs ((2 * (2 * d - 1) * n - 4 * (delta - 1) * d) *
            (d - 1)) := by
              rw [abs_mul, abs_of_pos hd1]
      _ ≤ 8 * (d ^ 2 + delta) * n := by
        rw [abs_le]
        constructor
        · nlinarith [mul_nonneg (show 0 ≤ n by linarith)
            (show 0 ≤ d by linarith),
          mul_nonneg (show 0 ≤ delta - 1 by linarith)
            (show 0 ≤ d by linarith),
          mul_nonneg (show 0 ≤ d - 1 by linarith)
            (show 0 ≤ n by linarith)]
        · nlinarith [mul_nonneg (show 0 ≤ n by linarith)
            (show 0 ≤ d by linarith),
          mul_nonneg (show 0 ≤ delta - 1 by linarith)
            (show 0 ≤ d by linarith),
          mul_nonneg (show 0 ≤ d - 1 by linarith)
            (show 0 ≤ n by linarith)]
  apply (div_le_div_iff₀ hn2d hnd).2
  have hmul := mul_le_mul_of_nonneg_left hnum (show 0 ≤ n * d by positivity)
  calc
    abs (2 * (2 * d - 1) * n - 4 * (delta - 1) * d) *
          (n * d * (d - 1)) =
        (abs (2 * (2 * d - 1) * n - 4 * (delta - 1) * d) *
          (d - 1)) * (n * d) := by ring
    _ ≤ (8 * (d ^ 2 + delta) * n) * (n * d) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
    _ = 8 * (d ^ 2 + delta) * (n ^ 2 * d) := by ring

/-- Arithmetic for the raw `Y₃` term: normalized by `M₂²`, the polynomial
`2 (nd(d-1)d - 2d(d-1)(δ-1)) d(d-1)` is close to the main term `2 M₂² / M³`, with error of order
`(d² + δ) / M₂`. -/
theorem mckayWormald_regularY3_raw_mainTerm_error
    {n d delta : ℕ} (hn : 0 < n) (hd : 3 ≤ d)
    (hdelta : 0 < delta)
    (hdeltaN : ((delta - 1 : ℕ) : ℝ) ≤ (n : ℝ))
    (hscale : d ^ 2 ≤ n) :
    abs (
      (((2 * ((n * d * (d - 1) * d -
        d * (d - 1) * (2 * (delta - 1))) *
        (d * (d - 1)) : ℕ)) : ℝ) /
          (((n * d * (d - 1) : ℕ) : ℝ) ^ 2)) -
        2 * (((n * d * (d - 1) : ℕ) : ℝ) ^ 2) /
          (((n * d : ℕ) : ℝ) ^ 3)) ≤
      8 * ((d : ℝ) ^ 2 + (delta : ℝ)) /
        ((n * d * (d - 1) : ℕ) : ℝ) := by
  have hdn1 : 1 ≤ d := by omega
  have hdelta1 : 1 ≤ delta := by omega
  have hRnat :
      d * (d - 1) * (2 * (delta - 1)) ≤
        n * d * (d - 1) * d := by
    have hdeltaNnat : delta - 1 ≤ n := by
      exact_mod_cast hdeltaN
    have hsmall : 2 * (delta - 1) ≤ n * d := by
      have h1 : 2 * (delta - 1) ≤ 2 * n := by
        exact Nat.mul_le_mul_left 2 hdeltaNnat
      have h2 : 2 * n ≤ n * d := by
        have h2' := Nat.mul_le_mul_left n (show 2 ≤ d by omega)
        simpa [Nat.mul_comm] using h2'
      exact h1.trans h2
    have hmul := Nat.mul_le_mul_left (d * (d - 1)) hsmall
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmul
  push_cast
  rw [Nat.cast_sub hRnat]
  push_cast
  rw [Nat.cast_sub hdn1, Nat.cast_sub hdelta1]
  norm_num only [Nat.cast_ofNat]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdeltaR : (1 : ℝ) ≤ (delta : ℝ) := by
    exact_mod_cast hdelta1
  have hscaleR : (d : ℝ) ^ 2 ≤ (n : ℝ) := by
    exact_mod_cast hscale
  have hpoly :
      2 * (((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) * (d : ℝ) -
        (d : ℝ) * ((d : ℝ) - 1) * (2 * ((delta : ℝ) - 1))) *
        ((d : ℝ) * ((d : ℝ) - 1))) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ 2 -
      2 * ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ 2 /
        ((n : ℝ) * (d : ℝ)) ^ 3 =
    2 * ((n : ℝ) * (d : ℝ) - 2 * ((delta : ℝ) - 1)) /
        (n : ℝ) ^ 2 -
      2 * ((d : ℝ) - 1) ^ 2 /
        ((n : ℝ) * (d : ℝ)) := by
    field_simp [ne_of_gt hnR,
      ne_of_gt (show 0 < (d : ℝ) by linarith),
      ne_of_gt (show 0 < (d : ℝ) - 1 by linarith)]
  rw [hpoly]
  exact mckayWormald_regularY3_raw_mainTerm_error_real
    hnR hdR hdeltaR hscaleR

/-- The normalized class average of `Y₂` is within `16 (d² + δ) / M₂` of the main term
`M₃² / (M M₂²)`.  The class is normalized only after the raw aggregate and the `Y₁` subtraction
have been formed. -/
theorem mckayWormaldDSwitchingReverseY2_classAggregate_paperScale
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hd : 3 ≤ d)
    (hdelta : 0 < i.2.1.1)
    (hdeltaN : ((i.2.1.1 - 1 : ℕ) : ℝ) ≤ (n : ℝ))
    (hscale : d ^ 2 ≤ n)
    (hloop : i.1.1 = 0) (htriple : i.2.2.1 = 0)
    (hpred : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i))) :
    abs (
      (((∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 q.1.1 z}) : ℕ) : ℝ) /
          ((Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℕ) : ℝ) /
          (((n * d * (d - 1) : ℕ) : ℝ) ^ 2) -
        (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2) /
          (((n * d : ℕ) : ℝ) *
            ((n * d * (d - 1) : ℕ) : ℝ) ^ 2)) ≤
      16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) /
        ((n * d * (d - 1) : ℕ) : ℝ) := by
  let Cn : ℕ := Fintype.card
    (mckayWormaldConfigurationClass (mckayWormaldClassIndexDoublePred i))
  let Sn : ℕ := ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
    Fintype.card
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2 q.1.1 z}
  let Rn : ℕ :=
    (n * d * (d - 1) * d -
      d * (d - 1) * (2 * (i.2.1.1 - 1))) *
      (d * (d - 1))
  let Bn : ℕ :=
    n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      8 * (i.2.1.1 - 1) * (n * d * (d - 1))
  let M2n : ℕ := n * d * (d - 1)
  let Mn : ℕ := n * d
  let M3n : ℕ := n * d * (d - 1) * (d - 2)
  let C : ℝ := Cn
  let S : ℝ := Sn
  let R : ℝ := Rn
  let B : ℝ := Bn
  let M2 : ℝ := M2n
  let M : ℝ := Mn
  let M3 : ℝ := M3n
  let E : ℝ := ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  let N : ℝ := S / (C * M2 ^ 2)
  let T : ℝ := M3 ^ 2 / (M * M2 ^ 2)
  have hdn1 : 1 ≤ d := by omega
  have hdn2 : 2 ≤ d := by omega
  have hdelta1 : 1 ≤ i.2.1.1 := by omega
  have hRnat :
      d * (d - 1) * (2 * (i.2.1.1 - 1)) ≤
        n * d * (d - 1) * d := by
    have hdeltaNnat : i.2.1.1 - 1 ≤ n := by
      exact_mod_cast hdeltaN
    have hsmall : 2 * (i.2.1.1 - 1) ≤ n * d := by
      have h1 : 2 * (i.2.1.1 - 1) ≤ 2 * n := by
        exact Nat.mul_le_mul_left 2 hdeltaNnat
      have h2 : 2 * n ≤ n * d := by
        have h2' := Nat.mul_le_mul_left n (show 2 ≤ d by omega)
        simpa [Nat.mul_comm] using h2'
      exact h1.trans h2
    have hmul := Nat.mul_le_mul_left (d * (d - 1)) hsmall
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmul
  have hCn : 0 < Cn := by simpa [Cn] using hpred
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast hCn
  have hM2 : 0 < M2 := by
    dsimp [M2, M2n]
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos hn (by omega)) (by omega))
  have hden : 0 < C * M2 ^ 2 := mul_pos hC (sq_pos_of_pos hM2)
  have hrawD :
      abs (R / M2 ^ 2 - M3 ^ 2 / (M * M2 ^ 2)) ≤ 6 * E := by
    have hraw :=
      (mckayWormald_regularY2_raw_mainTerm_error
        (n := n) (d := d) (delta := i.2.1.1)
        hn hd hdelta hdeltaN hscale)
    dsimp [R, Rn, M2, M2n, M3, M3n, M, Mn, E]
    (convert hraw using 1; ring)
  have hB : B / M2 ^ 2 ≤ 9 * E := by
    dsimp [B, Bn, M2, M2n, E]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [Nat.cast_sub hdn1, Nat.cast_sub hdelta1]
    norm_num only [Nat.cast_ofNat]
    have hdeltaR : (1 : ℝ) ≤ (i.2.1.1 : ℝ) := by
      exact_mod_cast hdelta1
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hM2R : 0 < (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := by
      have hd1R : (1 : ℝ) < (d : ℝ) := by
        exact_mod_cast (show 1 < d by omega)
      have hdm1R : (0 : ℝ) < (d : ℝ) - 1 := by linarith
      exact mul_pos (mul_pos hnR (by linarith)) hdm1R
    exact mckayWormald_regularY2_error_budget_bound hM2R
      (by exact_mod_cast hd) hdeltaR
  have hupperNat : Sn ≤ Cn * Rn := by
    simpa [Sn, Cn, Rn] using
      (mckayWormaldDSwitchingReverseY2_classAggregate_le_raw_explicit
        i hloop htriple)
  have hupper : S ≤ C * R := by
    dsimp [S, C, R]
    exact_mod_cast hupperNat
  have hlowerNat : Cn * Rn - Cn * Bn ≤ Sn := by
    simpa [Sn, Cn, Rn, Bn] using
      (mckayWormaldDSwitching_reverseY2_classAggregate_ge_raw_sub_y1_paperScale
        i hloop htriple)
  have hsub :
      (Cn : ℝ) * (Rn : ℝ) - (Cn : ℝ) * (Bn : ℝ) ≤
        ((Cn * Rn - Cn * Bn : ℕ) : ℝ) := by
    by_cases h : Cn * Bn ≤ Cn * Rn
    · rw [Nat.cast_sub h]
      norm_num only [Nat.cast_mul]
      exact le_rfl
    · have h' : Cn * Rn ≤ Cn * Bn := Nat.le_of_lt (Nat.lt_of_not_ge h)
      rw [Nat.sub_eq_zero_of_le h']
      have h'' : (Cn : ℝ) * (Rn : ℝ) ≤ (Cn : ℝ) * (Bn : ℝ) := by
        exact_mod_cast h'
      linarith
  have hlow : C * (R - B) ≤ S := by
    dsimp [C, R, B, S]
    calc
      (Cn : ℝ) * ((Rn : ℝ) - (Bn : ℝ)) =
          (Cn : ℝ) * (Rn : ℝ) - (Cn : ℝ) * (Bn : ℝ) := by ring
      _ ≤ ((Cn * Rn - Cn * Bn : ℕ) : ℝ) := hsub
      _ ≤ (Sn : ℝ) := by exact_mod_cast hlowerNat
  have hNupper : N ≤ R / M2 ^ 2 := by
    dsimp [N]
    calc
      S / (C * M2 ^ 2) ≤ (C * R) / (C * M2 ^ 2) :=
        div_le_div_of_nonneg_right hupper (le_of_lt hden)
      _ = R / M2 ^ 2 := by
        field_simp [ne_of_gt hC, ne_of_gt hM2]
  have hNlower : R / M2 ^ 2 - B / M2 ^ 2 ≤ N := by
    have hlow' : C * (R - B) ≤ S := hlow
    have hsplit : R / M2 ^ 2 - B / M2 ^ 2 =
        (R - B) / M2 ^ 2 := by ring
    rw [hsplit]
    dsimp [N]
    calc
      (R - B) / M2 ^ 2 = (C * (R - B)) / (C * M2 ^ 2) := by
        field_simp [ne_of_gt hC, ne_of_gt hM2]
      _ ≤ S / (C * M2 ^ 2) :=
        div_le_div_of_nonneg_right hlow' (le_of_lt hden)
  have hDupper : N - T ≤ 6 * E := by
    have hrawupper : R / M2 ^ 2 - T ≤ 6 * E :=
      (le_abs_self _).trans hrawD
    linarith [hNupper, hrawupper]
  have hDlower : -(15 * E) ≤ N - T := by
    have hdiff : -(6 * E) ≤ R / M2 ^ 2 - T :=
      neg_le_of_abs_le hrawD
    have hcombine : (R / M2 ^ 2 - T) - B / M2 ^ 2 ≤ N - T := by
      linarith [hNlower]
    have hBneg : -(9 * E) ≤ -(B / M2 ^ 2) := neg_le_neg hB
    have hmiddle : -(15 * E) ≤
        (R / M2 ^ 2 - T) - B / M2 ^ 2 := by
      calc
        -(15 * E) = -(6 * E) + -(9 * E) := by ring
        _ ≤ (R / M2 ^ 2 - T) + -(B / M2 ^ 2) :=
          add_le_add hdiff hBneg
        _ = (R / M2 ^ 2 - T) - B / M2 ^ 2 := by ring
    exact hmiddle.trans hcombine
  have hE : 0 ≤ E := by
    dsimp [E]
    exact div_nonneg (add_nonneg (sq_nonneg _) (by positivity))
      (le_of_lt hM2)
  have hfinal : -(16 * E) ≤ N - T ∧ N - T ≤ 16 * E := by
    constructor
    · linarith [hDlower]
    · linarith [hDupper]
  rw [div_div]
  dsimp [N, T, S, C, M2, M3, M, E, M2n, M3n, Mn] at hfinal
  have hCn_eq :
      Cn = Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) := by
    rfl
  have hSn_eq :
      Sn = ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 q.1.1 z} := by
    rfl
  have hbound := (abs_le).2 hfinal
  rw [hSn_eq, hCn_eq] at hbound
  convert hbound using 1
  · ring

/-- The normalized class average of raw `Y₃` (the sum of its two cases) is within
`8 (d² + δ) / M₂` of the main term `2 M₂² / M³`. -/
theorem mckayWormaldDSwitchingReverseY3Raw_classAggregate_paperScale
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hd : 3 ≤ d)
    (hdelta : 0 < i.2.1.1)
    (hdeltaN : ((i.2.1.1 - 1 : ℕ) : ℝ) ≤ (n : ℝ))
    (hscale : d ^ 2 ≤ n)
    (hloop : i.1.1 = 0) (htriple : i.2.2.1 = 0)
    (hpred : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i))) :
    abs (
      (((∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z}) +
        (∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}) : ℕ) : ℝ) /
          ((Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℕ) : ℝ) /
          (((n * d * (d - 1) : ℕ) : ℝ) ^ 2) -
        2 * (((n * d * (d - 1) : ℕ) : ℝ) ^ 2) /
          (((n * d : ℕ) : ℝ) ^ 3)) ≤
      8 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) /
        ((n * d * (d - 1) : ℕ) : ℝ) := by
  let Cn : ℕ := Fintype.card
    (mckayWormaldConfigurationClass (mckayWormaldClassIndexDoublePred i))
  let Sn : ℕ :=
    (∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z}) +
    (∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z})
  let Rn : ℕ :=
    2 * ((n * d * (d - 1) * d -
      d * (d - 1) * (2 * (i.2.1.1 - 1))) *
      (d * (d - 1)))
  let M2n : ℕ := n * d * (d - 1)
  let Mn : ℕ := n * d
  let C : ℝ := Cn
  let S : ℝ := Sn
  let R : ℝ := Rn
  let M2 : ℝ := M2n
  let M : ℝ := Mn
  have hCn : 0 < Cn := by simpa [Cn] using hpred
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast hCn
  have hM2 : 0 < M2 := by
    dsimp [M2, M2n]
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos hn (by omega)) (by omega))
  have hM : 0 < M := by
    dsimp [M, Mn]
    exact_mod_cast (Nat.mul_pos hn (by omega))
  have hrawNat : Sn = Cn * Rn := by
    simpa [Sn, Cn, Rn] using
      (mckayWormaldDSwitchingReverseY3Raw_classAggregate_eq_explicit
        i hloop htriple)
  have hnorm : S / C / M2 ^ 2 = R / M2 ^ 2 := by
    dsimp [S, C, R, M2]
    rw [hrawNat]
    push_cast
    field_simp [ne_of_gt hC, ne_of_gt hM2]
  have hmain :
      abs (R / M2 ^ 2 - 2 * M2 ^ 2 / M ^ 3) ≤
        8 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 := by
    dsimp [R, Rn, M2, M2n, M, Mn]
    convert (mckayWormald_regularY3_raw_mainTerm_error
      (n := n) (d := d) (delta := i.2.1.1)
      hn hd hdelta hdeltaN hscale) using 1
    congr 1
    push_cast
    ring
  change abs (S / C / M2 ^ 2 - 2 * M2 ^ 2 / M ^ 3) ≤
    8 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  rw [hnorm]
  exact hmain

/-- The normalized class average of `Y₄` is at most `16 δ M₃ / M₂²`.  The aggregate is bounded
before normalizing, and then `δ - 1 ≤ δ` is used. -/
theorem mckayWormaldDSwitchingReverseY4_classAggregate_le_paperScale
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hd : 3 ≤ d)
    (hzero : i.2.2.1 = 0)
    (hpred : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i))) :
    (((∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4 q.1.1 z}) : ℕ) : ℝ) /
        ((Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) : ℕ) : ℝ) /
        (((n * d * (d - 1) : ℕ) : ℝ) ^ 2) ≤
      16 * (i.2.1.1 : ℝ) *
        (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ)) /
          (((n * d * (d - 1) : ℕ) : ℝ) ^ 2) := by
  let Cn : ℕ := Fintype.card
    (mckayWormaldConfigurationClass (mckayWormaldClassIndexDoublePred i))
  let Sn : ℕ := ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
    Fintype.card
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY4 q.1.1 z}
  let M2n : ℕ := n * d * (d - 1)
  let M3n : ℕ := n * d * (d - 1) * (d - 2)
  let C : ℝ := Cn
  let S : ℝ := Sn
  let M2 : ℝ := M2n
  let M3 : ℝ := M3n
  have hCn : 0 < Cn := by simpa [Cn] using hpred
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast hCn
  have hM2 : 0 < M2 := by
    dsimp [M2, M2n]
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos hn (by omega)) (by omega))
  have hboundNat :
      Sn ≤ Cn * (16 * (i.2.1.1 - 1) * (d - 2) * M2n) := by
    simpa [Sn, Cn, M2n] using
      (mckayWormaldDSwitching_reverseY4_classAggregate_le i hzero)
  have hbound :
      S ≤ C * (16 * ((i.2.1.1 - 1 : ℕ) : ℝ) *
        ((d - 2 : ℕ) : ℝ) * M2) := by
    dsimp [S, C, M2]
    exact_mod_cast hboundNat
  have hdelta_sub :
      ((i.2.1.1 - 1 : ℕ) : ℝ) ≤ (i.2.1.1 : ℝ) := by
    exact_mod_cast Nat.sub_le _ _
  have hscale :
      16 * ((i.2.1.1 - 1 : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ) * M2 ≤
        16 * (i.2.1.1 : ℝ) * ((d - 2 : ℕ) : ℝ) * M2 := by
    have hfactor :
        0 ≤ 16 * ((d - 2 : ℕ) : ℝ) * M2 := by
      exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (le_of_lt hM2)
    have hmul := mul_le_mul_of_nonneg_right hdelta_sub
      hfactor
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  have hM3eq : ((d - 2 : ℕ) : ℝ) * M2 = M3 := by
    dsimp [M2, M2n, M3, M3n]
    push_cast
    ring
  rw [div_div]
  have hden : 0 < C * M2 ^ 2 := mul_pos hC (sq_pos_of_pos hM2)
  calc
    S / (C * M2 ^ 2) ≤
        (C * (16 * ((i.2.1.1 - 1 : ℕ) : ℝ) *
          ((d - 2 : ℕ) : ℝ) * M2)) / (C * M2 ^ 2) :=
      div_le_div_of_nonneg_right hbound (le_of_lt hden)
    _ = (16 * ((i.2.1.1 - 1 : ℕ) : ℝ) *
          ((d - 2 : ℕ) : ℝ) * M2) / M2 ^ 2 := by
      field_simp [ne_of_gt hC, ne_of_gt hM2]
    _ ≤ (16 * (i.2.1.1 : ℝ) * M3) / M2 ^ 2 := by
      apply div_le_div_of_nonneg_right _ (le_of_lt (sq_pos_of_pos hM2))
      apply hscale.trans
      calc
        16 * (i.2.1.1 : ℝ) * ((d - 2 : ℕ) : ℝ) * M2 =
            16 * (i.2.1.1 : ℝ) * (((d - 2 : ℕ) : ℝ) * M2) := by
          ring
        _ = 16 * (i.2.1.1 : ℝ) * M3 := by
          exact congrArg (fun x : ℝ => 16 * (i.2.1.1 : ℝ) * x) hM3eq
        _ ≤ 16 * (i.2.1.1 : ℝ) * M3 := le_rfl

/-- Inclusion-exclusion lower bound for three predicates on a finite type:
`|p| + |q| + |r| - |p ∧ q| - |p ∧ r| - |q ∧ r| ≤ |p ∨ q ∨ r|`.  The pairwise intersections stay
explicit, so that the signed union correction is not lost. -/
theorem mckayWormaldDSwitching_finite_card_union_three_lower
    {α : Type} [Fintype α]
    (p q r : α → Prop)
    [DecidablePred p] [DecidablePred q] [DecidablePred r] :
    (Fintype.card {x : α // p x} : ℝ) +
        Fintype.card {x : α // q x} +
        Fintype.card {x : α // r x} -
        Fintype.card {x : α // p x ∧ q x} -
        Fintype.card {x : α // p x ∧ r x} -
        Fintype.card {x : α // q x ∧ r x} ≤
      Fintype.card {x : α // p x ∨ q x ∨ r x} := by
  have hpoint (x : α) :
      (if p x then (1 : ℝ) else 0) +
          (if q x then 1 else 0) +
          (if r x then 1 else 0) -
          (if p x ∧ q x then 1 else 0) -
          (if p x ∧ r x then 1 else 0) -
          (if q x ∧ r x then 1 else 0) ≤
        (if p x ∨ q x ∨ r x then 1 else 0) := by
    by_cases hp : p x <;> by_cases hq : q x <;> by_cases hr : r x <;>
      simp [hp, hq, hr]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset α))
    (fun x _ => hpoint x)
  simpa [Fintype.card_subtype, Finset.sum_add_distrib, Finset.sum_sub_distrib] using hsum

/-- Inclusion-exclusion for the class aggregates of `Y₂`, `Y₃` and `Y₄`: the sum of the three
aggregates minus the three pairwise intersection aggregates is at most the aggregate of
`Y₂ ∪ Y₃ ∪ Y₄`.  The intersections are bounded in `Reverse.Y234PaperScale`. -/
theorem mckayWormaldDSwitching_reverseY234_classAggregate_ge_pairwise
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    let P := mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i)
    let R := mckayWormaldDSwitchingReverseInitialChoice n d
    ((∑ q : P, (Fintype.card {z : R //
        mckayWormaldDSwitchingReverseY2 q.1.1 z} : ℕ)) : ℝ) +
        ∑ q : P, (Fintype.card {z : R //
          mckayWormaldDSwitchingReverseY3 q.1.1 z} : ℝ) +
        ∑ q : P, (Fintype.card {z : R //
          mckayWormaldDSwitchingReverseY4 q.1.1 z} : ℝ) -
        ∑ q : P, (Fintype.card {z : R //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY3 q.1.1 z} : ℝ) -
        ∑ q : P, (Fintype.card {z : R //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4 q.1.1 z} : ℝ) -
        ∑ q : P, (Fintype.card {z : R //
          mckayWormaldDSwitchingReverseY3 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4 q.1.1 z} : ℝ) ≤
      (∑ q : P, (Fintype.card {z : R //
        mckayWormaldDSwitchingReverseY2 q.1.1 z ∨
          mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
          mckayWormaldDSwitchingReverseY4 q.1.1 z} : ℕ) : ℝ) := by
  dsimp
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let R := mckayWormaldDSwitchingReverseInitialChoice n d
  have hq (q : P) :
      (Fintype.card {z : R // mckayWormaldDSwitchingReverseY2 q.1.1 z} : ℝ) +
          Fintype.card {z : R // mckayWormaldDSwitchingReverseY3 q.1.1 z} +
          Fintype.card {z : R // mckayWormaldDSwitchingReverseY4 q.1.1 z} -
          Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY3 q.1.1 z} -
          Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4 q.1.1 z} -
          Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY3 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4 q.1.1 z} ≤
        Fintype.card {z : R //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∨
            mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
            mckayWormaldDSwitchingReverseY4 q.1.1 z} := by
    apply mckayWormaldDSwitching_finite_card_union_three_lower
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset P))
    (fun q _ => hq q)
  simpa [Finset.sum_add_distrib, Finset.sum_sub_distrib] using hsum

end
end
end Games.FeigeKilian
