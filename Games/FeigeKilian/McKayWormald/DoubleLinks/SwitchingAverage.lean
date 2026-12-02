import Games.FeigeKilian.McKayWormald.DoubleLinks.SwitchingMultiplicity

/-!
# McKay--Wormald: averaged `d`-switchings between double-link classes

Lemma 4.4 of McKay--Wormald, *Asymptotic enumeration by degree sequence of graphs with degrees
`o(n^(1/2))`* (1991), compares the class `C_{0,δ,0}` (no loops, `δ` double links, no triple
links) with `C_{0,δ-1,0}` by counting `d`-switchings in both directions.  The paper bounds the
number of illegal choices on average over the class rather than pointwise; this file carries out
that count.

Forward direction (from `C_{0,δ,0}`): the candidate choices are a double-link endpoint and two
single-link endpoints (`mckayWormaldDSwitching_cleanCandidateAggregate`).  The illegal ones fall
into three families: `X₁` (two of the six cells coincide), `X₂` (one of the four new cell pairs
is already linked) and `X₃` (one of the two external links lies on a double link).  The `X₁` and
`X₃` counts are uniform over the class; the `X₂` count involves the degrees `D_v` of the graph of
double links (`mckayWormaldDoubleLinkCellDegree`) through `∑ v, D_v ^ 2`, which is kept as a sum
over the class.

Reverse direction (from `C_{0,δ-1,0}`): the choices are two ordered pairs of points in the same
cell, and the illegal ones are split into the cases `Y₁`--`Y₄`.

## Main results

* `mckayWormaldDSwitching_cleanAdjacentClass_ratio_bracket`: the two-sided bound on
  `|C_{0,δ,0}| / |C_{0,δ-1,0}|` from Lemma 4.4.
* `mckayWormaldDSwitching_classRatio_eq_reverseAverage_div_forwardAverage`: the class ratio is
  the average number of valid reverse switchings divided by the average number of valid forward
  switchings.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The total candidate-choice count over a clean class `C_{0,delta,0}`.

For every pairing in the class, the first endpoint is one of the `4 * delta`
labelled ports of a double link and each of the two remaining endpoints is a
single link.  Thus the aggregate is the class cardinality times the common
candidate count. -/
theorem mckayWormaldDSwitching_cleanCandidateAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card (mckayWormaldDSwitchingForwardInitialChoice p.1.1)) =
      Fintype.card (mckayWormaldConfigurationClass i) *
        (4 * i.2.1.1 * (n * d - 4 * i.2.1.1) ^ 2) := by
  have hterm : ∀ p : mckayWormaldConfigurationClass i,
      Fintype.card (mckayWormaldDSwitchingForwardInitialChoice p.1.1) =
        4 * i.2.1.1 * (n * d - 4 * i.2.1.1) ^ 2 := by
    intro p
    have htr : mckayWormaldTripleLinkCount p.1.1 = 0 := by
      rw [mckayWormaldConfigurationClass_tripleLinkCount_eq i p, htriple]
    have hbase :=
      mckayWormaldDSwitchingForwardInitialChoice_card_of_tripleLinkCount_eq_zero
        p.1.2 htr
    have hloopCount := mckayWormaldConfigurationClass_loopCount_eq i p
    have hdoubleCount := mckayWormaldConfigurationClass_doubleLinkCount_eq i p
    have hcard : Fintype.card (Fin n × Fin d) = n * d := by
      simp only [Fintype.card_prod, Fintype.card_fin]
    simpa [hcard, hloopCount, hdoubleCount, hloop] using hbase
  calc
    (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card (mckayWormaldDSwitchingForwardInitialChoice p.1.1)) =
        ∑ _p : mckayWormaldConfigurationClass i,
          4 * i.2.1.1 * (n * d - 4 * i.2.1.1) ^ 2 := by
      apply Finset.sum_congr rfl
      intro p hp
      exact hterm p
    _ = Fintype.card (mckayWormaldConfigurationClass i) *
        (4 * i.2.1.1 * (n * d - 4 * i.2.1.1) ^ 2) := by
      simp

/-- The `X₁` collision family in the forward candidate count: two selected
cell representatives coincide. -/
def mckayWormaldDSwitchingForwardX1
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingForwardInitialChoice p) : Prop :=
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
    (p.1 z.2.1.1).1 = (p.1 z.1.1).1

/-- The `X₁` collisions summed over a clean class `C_{0,δ,0}` number at most
`|C| * 11 * (4δ) * d * (n * d - 4δ)`.  This bound is uniform over the class, unlike the `X₂`
term, which is treated through the double-link degrees. -/
theorem mckayWormaldDSwitching_cleanX1Aggregate_le
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
          mckayWormaldDSwitchingForwardX1 p.1.1 z}) ≤
      Fintype.card (mckayWormaldConfigurationClass i) *
        (11 * (4 * i.2.1.1) * d * (n * d - 4 * i.2.1.1)) := by
  have hterm : ∀ p : mckayWormaldConfigurationClass i,
      Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
            mckayWormaldDSwitchingForwardX1 p.1.1 z} ≤
        11 * (4 * i.2.1.1) * d * (n * d - 4 * i.2.1.1) := by
    intro p
    have hbound :=
      mckayWormaldDSwitching_forwardBadChoice_card_crossCellOverlapAll_le
        (p := p.1.1)
    have htr : mckayWormaldTripleLinkCount p.1.1 = 0 := by
      rw [mckayWormaldConfigurationClass_tripleLinkCount_eq i p, htriple]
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
          n * d - 4 * i.2.1.1 := by
      have hs :=
        mckayWormaldSingleLinkEndpoint_card_of_tripleLinkCount_eq_zero
          p.1.2 htr
      simpa [hloopCount, hdoubleCount, hloop, Fintype.card_prod] using hs
    have hcardX :
        Fintype.card
            {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
              mckayWormaldDSwitchingForwardX1 p.1.1 z} =
          Fintype.card
            {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
              z.2.1.1.1 = z.1.1.1 ∨
              z.2.1.1.1 = ((p.1.1).1 z.1.1).1 ∨
              z.2.1.1.1 = z.2.2.1.1 ∨
              z.2.1.1.1 = ((p.1.1).1 z.2.2.1).1 ∨
              z.1.1.1 = z.2.2.1.1 ∨
              z.1.1.1 = ((p.1.1).1 z.2.2.1).1 ∨
              ((p.1.1).1 z.1.1).1 = z.2.2.1.1 ∨
              ((p.1.1).1 z.1.1).1 = ((p.1.1).1 z.2.2.1).1 ∨
              ((p.1.1).1 z.2.1.1).1 = z.2.2.1.1 ∨
              ((p.1.1).1 z.2.1.1).1 = ((p.1.1).1 z.2.2.1).1 ∨
              ((p.1.1).1 z.2.1.1).1 = ((p.1.1).1 z.1.1).1} := by
      let e :
          {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
            mckayWormaldDSwitchingForwardX1 p.1.1 z} ≃
            {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
              z.2.1.1.1 = z.1.1.1 ∨
              z.2.1.1.1 = ((p.1.1).1 z.1.1).1 ∨
              z.2.1.1.1 = z.2.2.1.1 ∨
              z.2.1.1.1 = ((p.1.1).1 z.2.2.1).1 ∨
              z.1.1.1 = z.2.2.1.1 ∨
              z.1.1.1 = ((p.1.1).1 z.2.2.1).1 ∨
              ((p.1.1).1 z.1.1).1 = z.2.2.1.1 ∨
              ((p.1.1).1 z.1.1).1 = ((p.1.1).1 z.2.2.1).1 ∨
              ((p.1.1).1 z.2.1.1).1 = z.2.2.1.1 ∨
              ((p.1.1).1 z.2.1.1).1 = ((p.1.1).1 z.2.2.1).1 ∨
              ((p.1.1).1 z.2.1.1).1 = ((p.1.1).1 z.1.1).1} :=
        { toFun := fun z => ⟨z.1, by
              simpa [mckayWormaldDSwitchingForwardX1] using z.2⟩
          invFun := fun z => ⟨z.1, by
              simpa [mckayWormaldDSwitchingForwardX1] using z.2⟩
          left_inv := by
            intro z
            apply Subtype.ext
            rfl
          right_inv := by
            intro z
            apply Subtype.ext
            rfl }
      exact Fintype.card_congr e
    rw [hcardX]
    simpa [hdoubleEndpoint, hsingle] using hbound
  calc
    (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
            mckayWormaldDSwitchingForwardX1 p.1.1 z}) ≤
        ∑ _p : mckayWormaldConfigurationClass i,
          11 * (4 * i.2.1.1) * d * (n * d - 4 * i.2.1.1) := by
      apply Finset.sum_le_sum
      intro p hp
      exact hterm p
    _ = Fintype.card (mckayWormaldConfigurationClass i) *
        (11 * (4 * i.2.1.1) * d * (n * d - 4 * i.2.1.1)) := by
      simp

/-- The number of ordered pairs of distinct elements of a finite type. -/
theorem mckayWormald_card_orderedPair_ne {α : Type*} [Fintype α] [DecidableEq α] :
    Fintype.card {xy : α × α // xy.1 ≠ xy.2} =
      Fintype.card α * (Fintype.card α - 1) := by
  let e : {xy : α × α // xy.1 ≠ xy.2} ≃
      Σ x : α, {y : α // y ≠ x} :=
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2.symm⟩⟩
      invFun := fun z => ⟨(z.1, z.2.1), z.2.2.symm⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        cases z
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_subtype_compl]
  simp

/-- The number of ordered distinct pairs outside a finite forbidden set. -/
theorem mckayWormald_card_pair_outside {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) :
    Fintype.card {xy : α × α //
      xy.1 ∉ s ∧ xy.2 ∉ s ∧ xy.1 ≠ xy.2} =
      (Fintype.card α - s.card) * (Fintype.card α - s.card - 1) := by
  let U := {x : α // x ∉ s}
  have hmem : Fintype.card {x : α // x ∈ s} = s.card := by
    let e' : {x : α // x ∈ s} ≃ s :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := by
          intro x
          apply Subtype.ext
          rfl
        right_inv := by
          intro x
          apply Subtype.ext
          rfl }
    rw [Fintype.card_congr e', Fintype.card_coe]
  have hU : Fintype.card U = Fintype.card α - s.card := by
    change Fintype.card {x : α // x ∉ s} = Fintype.card α - s.card
    rw [Fintype.card_subtype_compl, hmem]
  let e : {xy : α × α //
      xy.1 ∉ s ∧ xy.2 ∉ s ∧ xy.1 ≠ xy.2} ≃
      {uv : U × U // uv.1 ≠ uv.2} :=
    { toFun := fun z =>
        ⟨(⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2.1⟩), by
          intro h
          exact z.2.2.2 (congrArg Subtype.val h)⟩
      invFun := fun z =>
        ⟨(z.1.1.1, z.1.2.1), by
          refine ⟨z.1.1.2, z.1.2.2, ?_⟩
          intro h
          exact z.2 (Subtype.ext h)⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        apply Subtype.ext
        rfl }
  rw [Fintype.card_congr e]
  rw [mckayWormald_card_orderedPair_ne, hU]

/-- A second labelled point on the selected double link. -/
noncomputable def mckayWormaldDSwitchingSecondDoublePort
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (a : mckayWormaldDoubleLinkEndpoint p) :
    pairingCellFiber p a.1.1 (p.1 a.1).1 :=
  Classical.choose (mckayWormaldDSwitching_exists_secondDoublePort p a)

lemma mckayWormaldDSwitchingSecondDoublePort_ne
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (a : mckayWormaldDoubleLinkEndpoint p) :
    mckayWormaldDSwitchingSecondDoublePort a ≠ ⟨a.1.2, rfl⟩ :=
  Classical.choose_spec (mckayWormaldDSwitching_exists_secondDoublePort p a)

/-- The four labelled points excluded before the illegal-choice partition. -/
def mckayWormaldDSwitchingForwardForbiddenPoints
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (a : mckayWormaldDoubleLinkEndpoint p) : Finset (Fin n × Fin d) :=
  {a.1, p.1 a.1,
    (a.1.1, (mckayWormaldDSwitchingSecondDoublePort a).1),
    p.1 (a.1.1, (mckayWormaldDSwitchingSecondDoublePort a).1)}

/-- The four excluded points of a selected double link are distinct. -/
theorem mckayWormaldDSwitchingForwardForbiddenPoints_card
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (a : mckayWormaldDoubleLinkEndpoint p) :
    (mckayWormaldDSwitchingForwardForbiddenPoints a).card = 4 := by
  let A : Fin n × Fin d := a.1
  let B : Fin n × Fin d := p.1 A
  let q := mckayWormaldDSwitchingSecondDoublePort a
  let C : Fin n × Fin d := (A.1, q.1)
  let D : Fin n × Fin d := p.1 C
  have hAB : A ≠ B := by
    intro h
    exact a.2.1 (congrArg Prod.fst h)
  have hAC : A ≠ C := by
    intro h
    apply mckayWormaldDSwitchingSecondDoublePort_ne a
    apply Subtype.ext
    exact (congrArg Prod.snd h).symm
  have hBC : B ≠ C := by
    intro h
    exact a.2.1 (congrArg Prod.fst h).symm
  have hBD : B ≠ D := by
    intro h
    apply hAC
    apply mckayWormaldPairing_injective p
    simpa [B, D] using h
  have hBDcell : D.1 = B.1 := by
    simpa [B, D, C, q] using
      (mckayWormaldDSwitchingSecondDoublePort a).2
  have hAD : A ≠ D := by
    intro h
    have hcells : A.1 = B.1 := (congrArg Prod.fst h).trans hBDcell
    exact a.2.1 hcells
  have hCD : C ≠ D := by
    intro h
    have hcells : A.1 = B.1 := by
      calc
        A.1 = C.1 := rfl
        _ = D.1 := congrArg Prod.fst h
        _ = B.1 := hBDcell
    exact a.2.1 hcells
  have hA : A ∉ ({B, C, D} : Finset (Fin n × Fin d)) := by
    simp [hAB, hAC, hAD]
  have hB : B ∉ ({C, D} : Finset (Fin n × Fin d)) := by
    simp [hBC, hBD]
  have hC : C ∉ ({D} : Finset (Fin n × Fin d)) := by
    simp [hCD]
  change ({A, B, C, D} : Finset (Fin n × Fin d)).card = 4
  simp [hA, hB, hC]

/-- A single-link endpoint is not one of the four points of a selected double link, because
the corresponding cell pair would have multiplicity both one and two. -/
theorem mckayWormaldDSwitchingForwardForbiddenPoints_not_mem_singleLinkEndpoint
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (a : mckayWormaldDoubleLinkEndpoint p)
    (b : mckayWormaldSingleLinkEndpoint p) :
    b.1 ∉ mckayWormaldDSwitchingForwardForbiddenPoints a := by
  let q := mckayWormaldDSwitchingSecondDoublePort a
  let c : Fin n × Fin d := (a.1.1, q.1)
  have hdouble : pairingCellMultiplicity p a.1.1 (p.1 c).1 = 2 := by
    dsimp [c, q]
    rw [(mckayWormaldDSwitchingSecondDoublePort a).2]
    exact a.2.2
  have hba : b.1 ≠ a.1 := by
    intro h
    have hb := b.2.2
    rw [h] at hb
    have hbad : (1 : ℕ) = 2 := hb.symm.trans a.2.2
    omega
  have hbpA : b.1 ≠ p.1 a.1 := by
    intro h
    have hb := b.2.2
    rw [h] at hb
    rw [p.property.1] at hb
    rw [mckayWormald_pairingCellMultiplicity_comm p] at hb
    have hbad : (1 : ℕ) = 2 := hb.symm.trans a.2.2
    omega
  have hbc : b.1 ≠ c := by
    intro h
    have hb := b.2.2
    rw [h] at hb
    have hbad : (1 : ℕ) = 2 := hb.symm.trans hdouble
    omega
  have hbpC : b.1 ≠ p.1 c := by
    intro h
    have hb := b.2.2
    rw [h] at hb
    rw [p.property.1] at hb
    rw [mckayWormald_pairingCellMultiplicity_comm p] at hb
    have hbad : (1 : ℕ) = 2 := hb.symm.trans hdouble
    omega
  simp [mckayWormaldDSwitchingForwardForbiddenPoints, q, c,
    hba, hbpA, hbc, hbpC]

/-- Raw McKay--Wormald candidate choices, before the `X₁`, `X₂`, `X₃`
partition.  The two external points are distinct and avoid all four points
of the selected labelled double link. -/
def mckayWormaldDSwitchingForwardRawCandidateChoice
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :=
  Σ a : mckayWormaldDoubleLinkEndpoint p,
    {xy : (Fin n × Fin d) × (Fin n × Fin d) //
      xy.1 ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
      xy.2 ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
      xy.1 ≠ xy.2}

noncomputable instance mckayWormaldDSwitchingForwardRawCandidateChoiceFintype
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldDSwitchingForwardRawCandidateChoice p) := by
  unfold mckayWormaldDSwitchingForwardRawCandidateChoice
  infer_instance

/-- Each double-link endpoint has `(n * d - 4) * (n * d - 5)` raw candidate pairs. -/
theorem mckayWormaldDSwitchingForwardRawCandidateChoice_card
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card (mckayWormaldDSwitchingForwardRawCandidateChoice p) =
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
        ((n * d - 4) * (n * d - 5)) := by
  have hterm : ∀ a : mckayWormaldDoubleLinkEndpoint p,
      Fintype.card
          {xy : (Fin n × Fin d) × (Fin n × Fin d) //
            xy.1 ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
            xy.2 ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
            xy.1 ≠ xy.2} =
        (n * d - 4) * (n * d - 5) := by
    intro a
    have hpair :=
      mckayWormald_card_pair_outside
        (mckayWormaldDSwitchingForwardForbiddenPoints a)
    have hforbidden := mckayWormaldDSwitchingForwardForbiddenPoints_card a
    have hcard : Fintype.card (Fin n × Fin d) = n * d := by
      simp only [Fintype.card_prod, Fintype.card_fin]
    simpa [hcard, hforbidden, Nat.sub_sub] using hpair
  change Fintype.card
      (Σ a : mckayWormaldDoubleLinkEndpoint p,
        {xy : (Fin n × Fin d) × (Fin n × Fin d) //
          xy.1 ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
          xy.2 ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
          xy.1 ≠ xy.2}) =
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
        ((n * d - 4) * (n * d - 5))
  rw [Fintype.card_sigma]
  calc
    (∑ a : mckayWormaldDoubleLinkEndpoint p,
        Fintype.card
          {xy : (Fin n × Fin d) × (Fin n × Fin d) //
            xy.1 ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
            xy.2 ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
            xy.1 ≠ xy.2}) =
        ∑ _a : mckayWormaldDoubleLinkEndpoint p,
          (n * d - 4) * (n * d - 5) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact hterm a
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
        ((n * d - 4) * (n * d - 5)) := by
      simp

/-- Summed over a configuration class, the raw candidates number
`|C| * (4δ * ((n * d - 4) * (n * d - 5)))`. -/
theorem mckayWormaldDSwitching_rawCandidateAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card (mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1)) =
      Fintype.card (mckayWormaldConfigurationClass i) *
        (4 * i.2.1.1 * ((n * d - 4) * (n * d - 5))) := by
  have hterm : ∀ p : mckayWormaldConfigurationClass i,
      Fintype.card (mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1) =
        4 * i.2.1.1 * ((n * d - 4) * (n * d - 5)) := by
    intro p
    have hbase := mckayWormaldDSwitchingForwardRawCandidateChoice_card p.1.1
    have hdoubleCount := mckayWormaldConfigurationClass_doubleLinkCount_eq i p
    have hdoubleEndpoint :
        Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
          4 * i.2.1.1 := by
      calc
        Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
            4 * mckayWormaldDoubleLinkCount p.1.1 :=
          mckayWormaldDoubleLinkEndpoint_card p.1.1
        _ = 4 * i.2.1.1 := by rw [hdoubleCount]
    simpa [hdoubleEndpoint] using hbase
  calc
    (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card (mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1)) =
        ∑ _p : mckayWormaldConfigurationClass i,
          4 * i.2.1.1 * ((n * d - 4) * (n * d - 5)) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact hterm p
    _ = Fintype.card (mckayWormaldConfigurationClass i) *
        (4 * i.2.1.1 * ((n * d - 4) * (n * d - 5))) := by
      simp

/-- The labelled eight-point configuration associated to a raw candidate. -/
noncomputable def mckayWormaldDSwitchingForwardRawLabel
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) :
    mckayWormaldDSwitchingLabel n d :=
  let a := z.1
  let x := z.2.1.1
  let y := z.2.1.2
  let c : Fin n × Fin d :=
    (a.1.1, (mckayWormaldDSwitchingSecondDoublePort a).1)
  { p1 := x
    p2 := a.1
    p3 := c
    p4 := y
    p5 := p.1 x
    p6 := p.1 a.1
    p7 := p.1 c
    p8 := p.1 y }

/-- The `X₁` raw-candidate family: two of the six representative cells
coincide. -/
def mckayWormaldDSwitchingForwardRawX1
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  let x := mckayWormaldDSwitchingForwardRawLabel z
  x.p1.1 = x.p2.1 ∨
    x.p1.1 = x.p6.1 ∨
    x.p1.1 = x.p4.1 ∨
    x.p1.1 = x.p8.1 ∨
    x.p2.1 = x.p4.1 ∨
    x.p2.1 = x.p8.1 ∨
    x.p6.1 = x.p4.1 ∨
    x.p6.1 = x.p8.1 ∨
    x.p5.1 = x.p4.1 ∨
    x.p5.1 = x.p8.1 ∨
    x.p5.1 = x.p6.1

/-- The `X₂` raw-candidate family: one of the four new cell pairs already
has a link in `p`. -/
def mckayWormaldDSwitchingForwardRawX2
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  let x := mckayWormaldDSwitchingForwardRawLabel z
  pairingCellMultiplicity p x.p1.1 x.p2.1 ≠ 0 ∨
    pairingCellMultiplicity p x.p2.1 x.p4.1 ≠ 0 ∨
    pairingCellMultiplicity p x.p5.1 x.p6.1 ≠ 0 ∨
    pairingCellMultiplicity p x.p6.1 x.p8.1 ≠ 0

/-- An auxiliary `X₃`-type predicate: the cells of `p1` and `p4` are joined by a double link.
 This is not the paper's `X₃` event, which is `mckayWormaldDSwitchingForwardRawX3` below; it is
 not part of the bad-choice union `mckayWormaldDSwitchingForwardRawBadChoice`. -/
def mckayWormaldDSwitchingForwardRawX3Legacy
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  let x := mckayWormaldDSwitchingForwardRawLabel z
  pairingCellMultiplicity p x.p1.1 x.p4.1 = 2

/-- The `X₃` raw-candidate family of the paper: the six representative cells are distinct and
one of the two external links `{p1,p5}`, `{p4,p8}` lies on a double link. -/
def mckayWormaldDSwitchingForwardRawX3
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  let x := mckayWormaldDSwitchingForwardRawLabel z
  mckayWormaldDSwitchingSixCellsDistinct
      x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 ∧
    (pairingCellMultiplicity p x.p1.1 x.p5.1 = 2 ∨
      pairingCellMultiplicity p x.p4.1 x.p8.1 = 2)

/-- A raw candidate is bad if it lies in one of the three illegal-choice families `X₁`, `X₂`,
`X₃`. -/
def mckayWormaldDSwitchingForwardRawBadChoice
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  mckayWormaldDSwitchingForwardRawX1 z ∨
    mckayWormaldDSwitchingForwardRawX2 z ∨
    mckayWormaldDSwitchingForwardRawX3 z

/-- The bad initial choices whose two single-link endpoints are distinct inject into the bad
raw candidates.  Initial choices with equal single-link endpoints are omitted here; they are `X₁`
collisions. -/
theorem mckayWormaldDSwitchingForwardInitialChoice_nonDiagonalBad_card_le_rawBad
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          z.2.1.1 ≠ z.2.2.1 ∧
            mckayWormaldDSwitchingForwardBadChoice p z} ≤
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawBadChoice z} := by
  let f :
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        z.2.1.1 ≠ z.2.2.1 ∧
          mckayWormaldDSwitchingForwardBadChoice p z} →
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawBadChoice z} :=
    fun z =>
      ⟨⟨z.1.1,
          ⟨(z.1.2.1.1, z.1.2.2.1), by
            constructor
            · exact
                mckayWormaldDSwitchingForwardForbiddenPoints_not_mem_singleLinkEndpoint
                  p z.1.1 z.1.2.1
            · constructor
              · exact
                  mckayWormaldDSwitchingForwardForbiddenPoints_not_mem_singleLinkEndpoint
                    p z.1.1 z.1.2.2
              · exact z.2.1⟩⟩,
        by
          rcases z.2.2 with hbad | hbad
          · left
            simpa [mckayWormaldDSwitchingForwardRawX1,
              mckayWormaldDSwitchingForwardRawLabel] using hbad
          · right
            left
            simpa [mckayWormaldDSwitchingForwardRawX2,
              mckayWormaldDSwitchingForwardRawLabel] using hbad⟩
  have hf : Function.Injective f := by
    intro x y h
    have ha : x.1.1 = y.1.1 :=
      congrArg
        (fun q : {q : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawBadChoice q} => q.1.1) h
    have hxy : x.1.2.1.1 = y.1.2.1.1 :=
      congrArg
        (fun q : {q : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawBadChoice q} => (q.1.2.1).1) h
    have hxz : x.1.2.2.1 = y.1.2.2.1 :=
      congrArg
        (fun q : {q : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawBadChoice q} => (q.1.2.1).2) h
    have hb : x.1.2.1 = y.1.2.1 := by
      apply Subtype.ext
      exact hxy
    have hc : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact hxz
    have hval : x.1 = y.1 := Prod.ext ha (Prod.ext hb hc)
    apply Subtype.ext
    exact hval
  exact Fintype.card_le_of_injective f hf

/-- The initial choices with distinct single-link endpoints in which one of the four new cell
pairs is already linked inject into the raw `X₂` family.  Used together with the separate count
of the `X₁` family. -/
theorem mckayWormaldDSwitchingForwardInitialChoice_nonDiagonalX2_card_le_rawX2
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          z.2.1.1 ≠ z.2.2.1 ∧
            (pairingCellMultiplicity p z.2.1.1.1 z.1.1.1 ≠ 0 ∨
              pairingCellMultiplicity p z.1.1.1 z.2.2.1.1 ≠ 0 ∨
              pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.1.1).1 ≠ 0 ∨
              pairingCellMultiplicity p (p.1 z.1.1).1 (p.1 z.2.2.1).1 ≠ 0)} ≤
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX2 z} := by
  let f :
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
        z.2.1.1 ≠ z.2.2.1 ∧
          (pairingCellMultiplicity p z.2.1.1.1 z.1.1.1 ≠ 0 ∨
            pairingCellMultiplicity p z.1.1.1 z.2.2.1.1 ≠ 0 ∨
            pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.1.1).1 ≠ 0 ∨
            pairingCellMultiplicity p (p.1 z.1.1).1 (p.1 z.2.2.1).1 ≠ 0)} →
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX2 z} :=
    fun z =>
      ⟨⟨z.1.1,
          ⟨(z.1.2.1.1, z.1.2.2.1), by
            constructor
            · exact
                mckayWormaldDSwitchingForwardForbiddenPoints_not_mem_singleLinkEndpoint
                  p z.1.1 z.1.2.1
            · constructor
              · exact
                  mckayWormaldDSwitchingForwardForbiddenPoints_not_mem_singleLinkEndpoint
                    p z.1.1 z.1.2.2
              · exact z.2.1⟩⟩,
        by
          simpa [mckayWormaldDSwitchingForwardRawX2,
            mckayWormaldDSwitchingForwardRawLabel] using z.2.2⟩
  have hf : Function.Injective f := by
    intro x y h
    have ha : x.1.1 = y.1.1 :=
      congrArg
        (fun q : {q : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2 q} => q.1.1) h
    have hxy : x.1.2.1.1 = y.1.2.1.1 :=
      congrArg
        (fun q : {q : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2 q} => (q.1.2.1).1) h
    have hxz : x.1.2.2.1 = y.1.2.2.1 :=
      congrArg
        (fun q : {q : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2 q} => (q.1.2.1).2) h
    have hb : x.1.2.1 = y.1.2.1 := by
      apply Subtype.ext
      exact hxy
    have hc : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact hxz
    have hval : x.1 = y.1 := Prod.ext ha (Prod.ext hb hc)
    apply Subtype.ext
    exact hval
  exact Fintype.card_le_of_injective f hf

/-- The bad initial choices number at most the `X₁` collisions plus the raw `X₂` candidates.  Equal
single-link endpoints `p1 = p4` put `p1` and `p4` in the same cell, which is an `X₁` collision. -/
theorem mckayWormaldDSwitchingForwardBadChoice_card_le_X1_add_rawX2
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          mckayWormaldDSwitchingForwardBadChoice p z} ≤
      Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            mckayWormaldDSwitchingForwardX1 p z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2 z} := by
  have hdecomp :
      Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            mckayWormaldDSwitchingForwardBadChoice p z} =
        Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            mckayWormaldDSwitchingForwardX1 p z ∨
              (z.2.1.1 ≠ z.2.2.1 ∧
                (pairingCellMultiplicity p z.2.1.1.1 z.1.1.1 ≠ 0 ∨
                  pairingCellMultiplicity p z.1.1.1 z.2.2.1.1 ≠ 0 ∨
                  pairingCellMultiplicity p (p.1 z.2.1.1).1
                      (p.1 z.1.1).1 ≠ 0 ∨
                  pairingCellMultiplicity p (p.1 z.1.1).1
                      (p.1 z.2.2.1).1 ≠ 0))} := by
    let e :
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          mckayWormaldDSwitchingForwardBadChoice p z} ≃
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            mckayWormaldDSwitchingForwardX1 p z ∨
              (z.2.1.1 ≠ z.2.2.1 ∧
                (pairingCellMultiplicity p z.2.1.1.1 z.1.1.1 ≠ 0 ∨
                  pairingCellMultiplicity p z.1.1.1 z.2.2.1.1 ≠ 0 ∨
                  pairingCellMultiplicity p (p.1 z.2.1.1).1
                      (p.1 z.1.1).1 ≠ 0 ∨
                  pairingCellMultiplicity p (p.1 z.1.1).1
                      (p.1 z.2.2.1).1 ≠ 0))} :=
      { toFun := fun z =>
          ⟨z.1, by
            rcases z.2 with h1 | h2
            · left
              simpa [mckayWormaldDSwitchingForwardX1] using h1
            · by_cases hdiag : z.1.2.1.1 = z.1.2.2.1
              · left
                apply Or.inr
                apply Or.inr
                apply Or.inl
                exact congrArg Prod.fst hdiag
              · right
                exact ⟨hdiag, h2⟩⟩
        invFun := fun z =>
          ⟨z.1, by
            rcases z.2 with h1 | h2
            · left
              simpa [mckayWormaldDSwitchingForwardX1,
                mckayWormaldDSwitchingForwardBadChoice] using h1
            · right
              simpa [mckayWormaldDSwitchingForwardBadChoice] using h2.2⟩
        left_inv := by
          intro z
          apply Subtype.ext
          rfl
        right_inv := by
          intro z
          apply Subtype.ext
          rfl }
    exact Fintype.card_congr e
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            mckayWormaldDSwitchingForwardBadChoice p z} =
        Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            mckayWormaldDSwitchingForwardX1 p z ∨
              (z.2.1.1 ≠ z.2.2.1 ∧
                (pairingCellMultiplicity p z.2.1.1.1 z.1.1.1 ≠ 0 ∨
                  pairingCellMultiplicity p z.1.1.1 z.2.2.1.1 ≠ 0 ∨
                  pairingCellMultiplicity p (p.1 z.2.1.1).1
                      (p.1 z.1.1).1 ≠ 0 ∨
                  pairingCellMultiplicity p (p.1 z.1.1).1
                      (p.1 z.2.2.1).1 ≠ 0))} := hdecomp
    _ ≤ Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            mckayWormaldDSwitchingForwardX1 p z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            z.2.1.1 ≠ z.2.2.1 ∧
              (pairingCellMultiplicity p z.2.1.1.1 z.1.1.1 ≠ 0 ∨
                pairingCellMultiplicity p z.1.1.1 z.2.2.1.1 ≠ 0 ∨
                pairingCellMultiplicity p (p.1 z.2.1.1).1
                    (p.1 z.1.1).1 ≠ 0 ∨
                pairingCellMultiplicity p (p.1 z.1.1).1
                    (p.1 z.2.2.1).1 ≠ 0)} :=
      Fintype.card_subtype_or _ _
    _ ≤ Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            mckayWormaldDSwitchingForwardX1 p z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2 z} := by
      exact Nat.add_le_add_left
        (mckayWormaldDSwitchingForwardInitialChoice_nonDiagonalX2_card_le_rawX2 p) _

/-- The bad raw candidates are bounded by the sum of the `X₁`, `X₂` and `X₃` families. -/
theorem mckayWormaldDSwitchingForwardRawBadChoice_card_le_sum
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawBadChoice z} ≤
      Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1 z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2 z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX3 z} := by
  let e :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawBadChoice z} ≃
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX1 z ∨
          mckayWormaldDSwitchingForwardRawX2 z ∨
          mckayWormaldDSwitchingForwardRawX3 z} :=
    { toFun := fun z => ⟨z.1, by
          simpa [mckayWormaldDSwitchingForwardRawBadChoice] using z.2⟩
      invFun := fun z => ⟨z.1, by
          simpa [mckayWormaldDSwitchingForwardRawBadChoice] using z.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        apply Subtype.ext
        rfl }
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawBadChoice z} =
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1 z ∨
              mckayWormaldDSwitchingForwardRawX2 z ∨
              mckayWormaldDSwitchingForwardRawX3 z} :=
      Fintype.card_congr e
    _ ≤ Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX2 z ∨
                mckayWormaldDSwitchingForwardRawX3 z} :=
      Fintype.card_subtype_or _ _
    _ ≤ Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX1 z} +
          (Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                mckayWormaldDSwitchingForwardRawX2 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                mckayWormaldDSwitchingForwardRawX3 z}) := by
      exact Nat.add_le_add_left (Fintype.card_subtype_or _ _) _
    _ = Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX2 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX3 z} := by
      simp [Nat.add_assoc]

/-- The first raw `X₁` case: the first external point `p1` lies in the cell of the selected
double-link endpoint `p2`. -/
def mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p2Cell
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  (mckayWormaldDSwitchingForwardRawLabel z).p1.1 =
    (mckayWormaldDSwitchingForwardRawLabel z).p2.1

theorem mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p2Cell_card_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p2Cell z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (Fin n × Fin d) := by
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p2Cell z} →
      mckayWormaldDoubleLinkEndpoint p ×
        (Fin d × (Fin n × Fin d)) :=
    fun z => (z.1.1, (z.1.2.1.1.2, z.1.2.1.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have ha : x.1.1 = y.1.1 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        (Fin d × (Fin n × Fin d)) => q.1) h
    have hport : x.1.2.1.1.2 = y.1.2.1.1.2 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        (Fin d × (Fin n × Fin d)) => q.2.1) h
    have hy : x.1.2.1.2 = y.1.2.1.2 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        (Fin d × (Fin n × Fin d)) => q.2.2) h
    have hxcell : x.1.2.1.1.1 = x.1.1.1.1 := by
      simpa [mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p2Cell,
        mckayWormaldDSwitchingForwardRawLabel] using x.2
    have hycell : y.1.2.1.1.1 = y.1.1.1.1 := by
      simpa [mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p2Cell,
        mckayWormaldDSwitchingForwardRawLabel] using y.2
    apply Subtype.ext
    apply Sigma.ext ha
    apply (Subtype.heq_iff_coe_eq (fun v => by rw [ha])).2
    apply Prod.ext
    · apply Prod.ext
      · calc
          x.1.2.1.1.1 = x.1.1.1.1 := hxcell
          _ = y.1.1.1.1 := congrArg
            (fun q : mckayWormaldDoubleLinkEndpoint p => q.1.1) ha
          _ = y.1.2.1.1.1 := hycell.symm
      · exact hport
    · exact hy
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p2Cell z} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            (Fin d × (Fin n × Fin d))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
          Fintype.card (Fin n × Fin d) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

/-- The second raw `X₁` case: the first external point `p1` lies in the cell of `p6`, the mate
of the selected double-link endpoint. -/
def mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p6Cell
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  (mckayWormaldDSwitchingForwardRawLabel z).p1.1 =
    (mckayWormaldDSwitchingForwardRawLabel z).p6.1

theorem mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p6Cell_card_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p6Cell z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (Fin n × Fin d) := by
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p6Cell z} →
      mckayWormaldDoubleLinkEndpoint p ×
        (Fin d × (Fin n × Fin d)) :=
    fun z => (z.1.1, (z.1.2.1.1.2, z.1.2.1.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have ha : x.1.1 = y.1.1 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        (Fin d × (Fin n × Fin d)) => q.1) h
    have hport : x.1.2.1.1.2 = y.1.2.1.1.2 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        (Fin d × (Fin n × Fin d)) => q.2.1) h
    have hy : x.1.2.1.2 = y.1.2.1.2 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        (Fin d × (Fin n × Fin d)) => q.2.2) h
    have hxcell : x.1.2.1.1.1 = (p.1 x.1.1.1).1 := by
      simpa [mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p6Cell,
        mckayWormaldDSwitchingForwardRawLabel] using x.2
    have hycell : y.1.2.1.1.1 = (p.1 y.1.1.1).1 := by
      simpa [mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p6Cell,
        mckayWormaldDSwitchingForwardRawLabel] using y.2
    apply Subtype.ext
    apply Sigma.ext ha
    apply (Subtype.heq_iff_coe_eq (fun v => by rw [ha])).2
    apply Prod.ext
    · apply Prod.ext
      · calc
          x.1.2.1.1.1 = (p.1 x.1.1.1).1 := hxcell
          _ = (p.1 y.1.1.1).1 := congrArg
            (fun q : mckayWormaldDoubleLinkEndpoint p => (p.1 q.1).1) ha
          _ = y.1.2.1.1.1 := hycell.symm
      · exact hport
    · exact hy
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p6Cell z} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            (Fin d × (Fin n × Fin d))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
          Fintype.card (Fin n × Fin d) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

/-- The third raw `X₁` case: the two external points `p1` and `p4` lie in the same cell. -/
def mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p4Cell
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  (mckayWormaldDSwitchingForwardRawLabel z).p1.1 =
    (mckayWormaldDSwitchingForwardRawLabel z).p4.1

theorem mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p4Cell_card_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p4Cell z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (Fin n × Fin d) := by
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p4Cell z} →
      mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) :=
    fun z => (z.1.1, (z.1.2.1.1, z.1.2.1.2.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have ha : x.1.1 = y.1.1 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) => q.1) h
    have hx : x.1.2.1.1 = y.1.2.1.1 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) => q.2.1) h
    have hyport : x.1.2.1.2.2 = y.1.2.1.2.2 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) => q.2.2) h
    have hxcell : x.1.2.1.1.1 = x.1.2.1.2.1 := by
      simpa [mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p4Cell,
        mckayWormaldDSwitchingForwardRawLabel] using x.2
    have hycell : y.1.2.1.1.1 = y.1.2.1.2.1 := by
      simpa [mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p4Cell,
        mckayWormaldDSwitchingForwardRawLabel] using y.2
    apply Subtype.ext
    apply Sigma.ext ha
    apply (Subtype.heq_iff_coe_eq (fun v => by rw [ha])).2
    apply Prod.ext
    · exact hx
    · apply Prod.ext
      · calc
          x.1.2.1.2.1 = x.1.2.1.1.1 := hxcell.symm
          _ = y.1.2.1.1.1 := congrArg (fun q : Fin n × Fin d => q.1) hx
          _ = y.1.2.1.2.1 := hycell
      · exact hyport
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p4Cell z} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            ((Fin n × Fin d) × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
          Fintype.card (Fin n × Fin d) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

/-- The fourth raw `X₁` case: the first external point `p1` lies in the cell of `p8`, the mate
of the second external point. -/
def mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p8Cell
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  (mckayWormaldDSwitchingForwardRawLabel z).p1.1 =
    (mckayWormaldDSwitchingForwardRawLabel z).p8.1

theorem mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p8Cell_card_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p8Cell z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (Fin n × Fin d) := by
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p8Cell z} →
      mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) :=
    fun z => (z.1.1, (z.1.2.1.1, (p.1 z.1.2.1.2).2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have ha : x.1.1 = y.1.1 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) => q.1) h
    have hx : x.1.2.1.1 = y.1.2.1.1 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) => q.2.1) h
    have hport : (p.1 x.1.2.1.2).2 = (p.1 y.1.2.1.2).2 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) => q.2.2) h
    have hxcell : x.1.2.1.1.1 = (p.1 x.1.2.1.2).1 := by
      simpa [mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p8Cell,
        mckayWormaldDSwitchingForwardRawLabel] using x.2
    have hycell : y.1.2.1.1.1 = (p.1 y.1.2.1.2).1 := by
      simpa [mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p8Cell,
        mckayWormaldDSwitchingForwardRawLabel] using y.2
    have hmate : p.1 x.1.2.1.2 = p.1 y.1.2.1.2 := by
      apply Prod.ext
      · calc
          (p.1 x.1.2.1.2).1 = x.1.2.1.1.1 := hxcell.symm
          _ = y.1.2.1.1.1 := congrArg (fun q : Fin n × Fin d => q.1) hx
          _ = (p.1 y.1.2.1.2).1 := hycell
      · exact hport
    have hy : x.1.2.1.2 = y.1.2.1.2 := mckayWormaldPairing_injective p hmate
    apply Subtype.ext
    apply Sigma.ext ha
    apply (Subtype.heq_iff_coe_eq (fun v => by rw [ha])).2
    apply Prod.ext
    · exact hx
    · exact hy
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p8Cell z} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            ((Fin n × Fin d) × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
          Fintype.card (Fin n × Fin d) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

/-- The fifth raw `X₁` case: the selected double-link endpoint `p2` lies in the cell of the
second external point `p4`. -/
def mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p4Cell
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  (mckayWormaldDSwitchingForwardRawLabel z).p2.1 =
    (mckayWormaldDSwitchingForwardRawLabel z).p4.1

theorem mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p4Cell_card_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p4Cell z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (Fin n × Fin d) := by
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p4Cell z} →
      mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) :=
    fun z => (z.1.1, (z.1.2.1.1, z.1.2.1.2.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have ha : x.1.1 = y.1.1 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) => q.1) h
    have hx : x.1.2.1.1 = y.1.2.1.1 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) => q.2.1) h
    have hyport : x.1.2.1.2.2 = y.1.2.1.2.2 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) => q.2.2) h
    have hxcell : x.1.1.1.1 = x.1.2.1.2.1 := by
      simpa [mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p4Cell,
        mckayWormaldDSwitchingForwardRawLabel] using x.2
    have hycell : y.1.1.1.1 = y.1.2.1.2.1 := by
      simpa [mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p4Cell,
        mckayWormaldDSwitchingForwardRawLabel] using y.2
    apply Subtype.ext
    apply Sigma.ext ha
    apply (Subtype.heq_iff_coe_eq (fun v => by rw [ha])).2
    apply Prod.ext
    · exact hx
    · apply Prod.ext
      · calc
          x.1.2.1.2.1 = x.1.1.1.1 := hxcell.symm
          _ = y.1.1.1.1 := congrArg
            (fun q : mckayWormaldDoubleLinkEndpoint p => q.1.1) ha
          _ = y.1.2.1.2.1 := hycell
      · exact hyport
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p4Cell z} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            ((Fin n × Fin d) × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
          Fintype.card (Fin n × Fin d) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

/-- The sixth raw `X₁` case: the selected double-link endpoint `p2` lies in the cell of `p8`,
the mate of the second external point. -/
def mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p8Cell
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  (mckayWormaldDSwitchingForwardRawLabel z).p2.1 =
    (mckayWormaldDSwitchingForwardRawLabel z).p8.1

theorem mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p8Cell_card_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p8Cell z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (Fin n × Fin d) := by
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p8Cell z} →
      mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) :=
    fun z => (z.1.1, (z.1.2.1.1, (p.1 z.1.2.1.2).2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have ha : x.1.1 = y.1.1 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) => q.1) h
    have hx : x.1.2.1.1 = y.1.2.1.1 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) => q.2.1) h
    have hport : (p.1 x.1.2.1.2).2 = (p.1 y.1.2.1.2).2 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) => q.2.2) h
    have hxcell : x.1.1.1.1 = (p.1 x.1.2.1.2).1 := by
      simpa [mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p8Cell,
        mckayWormaldDSwitchingForwardRawLabel] using x.2
    have hycell : y.1.1.1.1 = (p.1 y.1.2.1.2).1 := by
      simpa [mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p8Cell,
        mckayWormaldDSwitchingForwardRawLabel] using y.2
    have hmate : p.1 x.1.2.1.2 = p.1 y.1.2.1.2 := by
      apply Prod.ext
      · calc
          (p.1 x.1.2.1.2).1 = x.1.1.1.1 := hxcell.symm
          _ = y.1.1.1.1 := congrArg
            (fun q : mckayWormaldDoubleLinkEndpoint p => q.1.1) ha
          _ = (p.1 y.1.2.1.2).1 := hycell
      · exact hport
    have hy : x.1.2.1.2 = y.1.2.1.2 := mckayWormaldPairing_injective p hmate
    apply Subtype.ext
    apply Sigma.ext ha
    apply (Subtype.heq_iff_coe_eq (fun v => by rw [ha])).2
    apply Prod.ext
    · exact hx
    · exact hy
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p8Cell z} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            ((Fin n × Fin d) × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
          Fintype.card (Fin n × Fin d) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

/-- The seventh raw `X₁` case: the double-link mate `p6` lies in the cell of the second
external point `p4`. -/
def mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p4Cell
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  (mckayWormaldDSwitchingForwardRawLabel z).p6.1 =
    (mckayWormaldDSwitchingForwardRawLabel z).p4.1

theorem mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p4Cell_card_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p4Cell z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (Fin n × Fin d) := by
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p4Cell z} →
      mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) :=
    fun z => (z.1.1, (z.1.2.1.1, z.1.2.1.2.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have ha : x.1.1 = y.1.1 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) => q.1) h
    have hx : x.1.2.1.1 = y.1.2.1.1 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) => q.2.1) h
    have hyport : x.1.2.1.2.2 = y.1.2.1.2.2 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) => q.2.2) h
    have hxcell : (p.1 x.1.1.1).1 = x.1.2.1.2.1 := by
      simpa [mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p4Cell,
        mckayWormaldDSwitchingForwardRawLabel] using x.2
    have hycell : (p.1 y.1.1.1).1 = y.1.2.1.2.1 := by
      simpa [mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p4Cell,
        mckayWormaldDSwitchingForwardRawLabel] using y.2
    apply Subtype.ext
    apply Sigma.ext ha
    apply (Subtype.heq_iff_coe_eq (fun v => by rw [ha])).2
    apply Prod.ext
    · exact hx
    · apply Prod.ext
      · calc
          x.1.2.1.2.1 = (p.1 x.1.1.1).1 := hxcell.symm
          _ = (p.1 y.1.1.1).1 := congrArg
            (fun q : mckayWormaldDoubleLinkEndpoint p => (p.1 q.1).1) ha
          _ = y.1.2.1.2.1 := hycell
      · exact hyport
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p4Cell z} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            ((Fin n × Fin d) × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
          Fintype.card (Fin n × Fin d) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

/-- The eighth raw `X₁` case: the double-link mate `p6` lies in the cell of `p8`, the mate of
the second external point. -/
def mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p8Cell
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  (mckayWormaldDSwitchingForwardRawLabel z).p6.1 =
    (mckayWormaldDSwitchingForwardRawLabel z).p8.1

theorem mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p8Cell_card_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p8Cell z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (Fin n × Fin d) := by
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p8Cell z} →
      mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) :=
    fun z => (z.1.1, (z.1.2.1.1, (p.1 z.1.2.1.2).2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have ha : x.1.1 = y.1.1 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) => q.1) h
    have hx : x.1.2.1.1 = y.1.2.1.1 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) => q.2.1) h
    have hport : (p.1 x.1.2.1.2).2 = (p.1 y.1.2.1.2).2 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) => q.2.2) h
    have hxcell : (p.1 x.1.1.1).1 = (p.1 x.1.2.1.2).1 := by
      simpa [mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p8Cell,
        mckayWormaldDSwitchingForwardRawLabel] using x.2
    have hycell : (p.1 y.1.1.1).1 = (p.1 y.1.2.1.2).1 := by
      simpa [mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p8Cell,
        mckayWormaldDSwitchingForwardRawLabel] using y.2
    have hmate : p.1 x.1.2.1.2 = p.1 y.1.2.1.2 := by
      apply Prod.ext
      · calc
          (p.1 x.1.2.1.2).1 = (p.1 x.1.1.1).1 := hxcell.symm
          _ = (p.1 y.1.1.1).1 := congrArg
            (fun q : mckayWormaldDoubleLinkEndpoint p => (p.1 q.1).1) ha
          _ = (p.1 y.1.2.1.2).1 := hycell
      · exact hport
    have hy : x.1.2.1.2 = y.1.2.1.2 := mckayWormaldPairing_injective p hmate
    apply Subtype.ext
    apply Sigma.ext ha
    apply (Subtype.heq_iff_coe_eq (fun v => by rw [ha])).2
    apply Prod.ext
    · exact hx
    · exact hy
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p8Cell z} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            ((Fin n × Fin d) × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
          Fintype.card (Fin n × Fin d) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

/-- The ninth raw `X₁` case: `p5`, the mate of the first external point, lies in the cell of
the second external point `p4`. -/
def mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p4Cell
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  (mckayWormaldDSwitchingForwardRawLabel z).p5.1 =
    (mckayWormaldDSwitchingForwardRawLabel z).p4.1

theorem mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p4Cell_card_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p4Cell z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (Fin n × Fin d) := by
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p4Cell z} →
      mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) :=
    fun z => (z.1.1, (z.1.2.1.1, z.1.2.1.2.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have ha : x.1.1 = y.1.1 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) => q.1) h
    have hx : x.1.2.1.1 = y.1.2.1.1 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) => q.2.1) h
    have hyport : x.1.2.1.2.2 = y.1.2.1.2.2 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) => q.2.2) h
    have hxcell : (p.1 x.1.2.1.1).1 = x.1.2.1.2.1 := by
      simpa [mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p4Cell,
        mckayWormaldDSwitchingForwardRawLabel] using x.2
    have hycell : (p.1 y.1.2.1.1).1 = y.1.2.1.2.1 := by
      simpa [mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p4Cell,
        mckayWormaldDSwitchingForwardRawLabel] using y.2
    apply Subtype.ext
    apply Sigma.ext ha
    apply (Subtype.heq_iff_coe_eq (fun v => by rw [ha])).2
    apply Prod.ext
    · exact hx
    · apply Prod.ext
      · calc
          x.1.2.1.2.1 = (p.1 x.1.2.1.1).1 := hxcell.symm
          _ = (p.1 y.1.2.1.1).1 := congrArg
            (fun q : Fin n × Fin d => (p.1 q).1) hx
          _ = y.1.2.1.2.1 := hycell
      · exact hyport
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p4Cell z} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            ((Fin n × Fin d) × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
          Fintype.card (Fin n × Fin d) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

/-- The tenth raw `X₁` case: `p5`, the mate of the first external point, lies in the cell of
`p8`, the mate of the second external point. -/
def mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p8Cell
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  (mckayWormaldDSwitchingForwardRawLabel z).p5.1 =
    (mckayWormaldDSwitchingForwardRawLabel z).p8.1

theorem mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p8Cell_card_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p8Cell z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (Fin n × Fin d) := by
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p8Cell z} →
      mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) :=
    fun z => (z.1.1, (z.1.2.1.1, (p.1 z.1.2.1.2).2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have ha : x.1.1 = y.1.1 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) => q.1) h
    have hx : x.1.2.1.1 = y.1.2.1.1 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) => q.2.1) h
    have hport : (p.1 x.1.2.1.2).2 = (p.1 y.1.2.1.2).2 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        ((Fin n × Fin d) × Fin d) => q.2.2) h
    have hxcell : (p.1 x.1.2.1.1).1 = (p.1 x.1.2.1.2).1 := by
      simpa [mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p8Cell,
        mckayWormaldDSwitchingForwardRawLabel] using x.2
    have hycell : (p.1 y.1.2.1.1).1 = (p.1 y.1.2.1.2).1 := by
      simpa [mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p8Cell,
        mckayWormaldDSwitchingForwardRawLabel] using y.2
    have hmate : p.1 x.1.2.1.2 = p.1 y.1.2.1.2 := by
      apply Prod.ext
      · calc
          (p.1 x.1.2.1.2).1 = (p.1 x.1.2.1.1).1 := hxcell.symm
          _ = (p.1 y.1.2.1.1).1 := congrArg
            (fun q : Fin n × Fin d => (p.1 q).1) hx
          _ = (p.1 y.1.2.1.2).1 := hycell
      · exact hport
    have hy : x.1.2.1.2 = y.1.2.1.2 := mckayWormaldPairing_injective p hmate
    apply Subtype.ext
    apply Sigma.ext ha
    apply (Subtype.heq_iff_coe_eq (fun v => by rw [ha])).2
    apply Prod.ext
    · exact hx
    · exact hy
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p8Cell z} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            ((Fin n × Fin d) × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
          Fintype.card (Fin n × Fin d) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

/-- The collision `p5.cell = p2.cell`.  It is not one of the eleven cases of
`mckayWormaldDSwitchingForwardRawX1`: it places the link `{p1,p5}` between the cells of `p1` and
`p2`, so it is covered by `X₂`.  Its count is bounded like that of the other cases. -/
def mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p2Cell
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  (mckayWormaldDSwitchingForwardRawLabel z).p5.1 =
    (mckayWormaldDSwitchingForwardRawLabel z).p2.1

theorem mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p2Cell_card_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p2Cell z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (Fin n × Fin d) := by
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p2Cell z} →
      mckayWormaldDoubleLinkEndpoint p ×
        (Fin d × (Fin n × Fin d)) :=
    fun z => (z.1.1, ((p.1 z.1.2.1.1).2, z.1.2.1.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have ha : x.1.1 = y.1.1 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        (Fin d × (Fin n × Fin d)) => q.1) h
    have hport : (p.1 x.1.2.1.1).2 = (p.1 y.1.2.1.1).2 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        (Fin d × (Fin n × Fin d)) => q.2.1) h
    have hy : x.1.2.1.2 = y.1.2.1.2 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        (Fin d × (Fin n × Fin d)) => q.2.2) h
    have hxcell : (p.1 x.1.2.1.1).1 = x.1.1.1.1 := by
      simpa [mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p2Cell,
        mckayWormaldDSwitchingForwardRawLabel] using x.2
    have hycell : (p.1 y.1.2.1.1).1 = y.1.1.1.1 := by
      simpa [mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p2Cell,
        mckayWormaldDSwitchingForwardRawLabel] using y.2
    have hmate : p.1 x.1.2.1.1 = p.1 y.1.2.1.1 := by
      apply Prod.ext
      · calc
          (p.1 x.1.2.1.1).1 = x.1.1.1.1 := hxcell
          _ = y.1.1.1.1 := congrArg
            (fun q : mckayWormaldDoubleLinkEndpoint p => q.1.1) ha
          _ = (p.1 y.1.2.1.1).1 := hycell.symm
      · exact hport
    have hx : x.1.2.1.1 = y.1.2.1.1 := mckayWormaldPairing_injective p hmate
    apply Subtype.ext
    apply Sigma.ext ha
    apply (Subtype.heq_iff_coe_eq (fun v => by rw [ha])).2
    apply Prod.ext
    · exact hx
    · exact hy
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p2Cell z} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            (Fin d × (Fin n × Fin d))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
          Fintype.card (Fin n × Fin d) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

/-- The eleventh raw `X₁` case: `p5`, the mate of the first external point, lies in the cell of
`p6`, the mate of the selected double-link endpoint. -/
def mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p6Cell
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  (mckayWormaldDSwitchingForwardRawLabel z).p5.1 =
    (mckayWormaldDSwitchingForwardRawLabel z).p6.1

theorem mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p6Cell_card_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p6Cell z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
        Fintype.card (Fin n × Fin d) := by
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p6Cell z} →
      mckayWormaldDoubleLinkEndpoint p ×
        (Fin d × (Fin n × Fin d)) :=
    fun z => (z.1.1, ((p.1 z.1.2.1.1).2, z.1.2.1.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have ha : x.1.1 = y.1.1 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        (Fin d × (Fin n × Fin d)) => q.1) h
    have hport : (p.1 x.1.2.1.1).2 = (p.1 y.1.2.1.1).2 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        (Fin d × (Fin n × Fin d)) => q.2.1) h
    have hy : x.1.2.1.2 = y.1.2.1.2 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p ×
        (Fin d × (Fin n × Fin d)) => q.2.2) h
    have hxcell : (p.1 x.1.2.1.1).1 = (p.1 x.1.1.1).1 := by
      simpa [mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p6Cell,
        mckayWormaldDSwitchingForwardRawLabel] using x.2
    have hycell : (p.1 y.1.2.1.1).1 = (p.1 y.1.1.1).1 := by
      simpa [mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p6Cell,
        mckayWormaldDSwitchingForwardRawLabel] using y.2
    have hmate : p.1 x.1.2.1.1 = p.1 y.1.2.1.1 := by
      apply Prod.ext
      · calc
          (p.1 x.1.2.1.1).1 = (p.1 x.1.1.1).1 := hxcell
          _ = (p.1 y.1.1.1).1 := congrArg
            (fun q : mckayWormaldDoubleLinkEndpoint p => (p.1 q.1).1) ha
          _ = (p.1 y.1.2.1.1).1 := hycell.symm
      · exact hport
    have hx : x.1.2.1.1 = y.1.2.1.1 := mckayWormaldPairing_injective p hmate
    apply Subtype.ext
    apply Sigma.ext ha
    apply (Subtype.heq_iff_coe_eq (fun v => by rw [ha])).2
    apply Prod.ext
    · exact hx
    · exact hy
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p6Cell z} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            (Fin d × (Fin n × Fin d))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d *
          Fintype.card (Fin n × Fin d) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

/-- The raw `X₁` family is bounded by the sum of its eleven collision cases. -/
theorem mckayWormaldDSwitchingForwardRawX1_card_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX1 z} ≤
      Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p2Cell z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p6Cell z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p4Cell z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p8Cell z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p4Cell z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p8Cell z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p4Cell z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p8Cell z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p4Cell z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p8Cell z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p6Cell z} := by
  let e :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX1 z} ≃
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p2Cell z ∨
          mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p6Cell z ∨
          mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p4Cell z ∨
          mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p8Cell z ∨
          mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p4Cell z ∨
          mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p8Cell z ∨
          mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p4Cell z ∨
          mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p8Cell z ∨
          mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p4Cell z ∨
          mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p8Cell z ∨
          mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p6Cell z} :=
    { toFun := fun z => ⟨z.1, by
          simpa [mckayWormaldDSwitchingForwardRawX1,
            mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p2Cell,
            mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p6Cell,
            mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p4Cell,
            mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p8Cell,
            mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p4Cell,
            mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p8Cell,
            mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p4Cell,
            mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p8Cell,
            mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p4Cell,
            mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p8Cell,
            mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p6Cell] using z.2⟩
      invFun := fun z => ⟨z.1, by
          simpa [mckayWormaldDSwitchingForwardRawX1,
            mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p2Cell,
            mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p6Cell,
            mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p4Cell,
            mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p8Cell,
            mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p4Cell,
            mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p8Cell,
            mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p4Cell,
            mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p8Cell,
            mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p4Cell,
            mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p8Cell,
            mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p6Cell] using z.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        apply Subtype.ext
        rfl }
  rw [Fintype.card_congr e]
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p2Cell z ∨
              mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p6Cell z ∨
              mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p4Cell z ∨
              mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p8Cell z ∨
              mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p4Cell z ∨
              mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p8Cell z ∨
              mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p4Cell z ∨
              mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p8Cell z ∨
              mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p4Cell z ∨
              mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p8Cell z ∨
              mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p6Cell z} ≤
        Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p2Cell z} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p6Cell z ∨
                mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p4Cell z ∨
                mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p8Cell z ∨
                mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p4Cell z ∨
                mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p8Cell z ∨
                mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p4Cell z ∨
                mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p8Cell z ∨
                mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p4Cell z ∨
                mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p8Cell z ∨
                mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p6Cell z} :=
      Fintype.card_subtype_or _ _
    _ ≤ Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p2Cell z} +
          (Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p6Cell z} +
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p4Cell z ∨
                  mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p8Cell z ∨
                  mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p4Cell z ∨
                  mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p8Cell z ∨
                  mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p4Cell z ∨
                  mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p8Cell z ∨
                  mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p4Cell z ∨
                  mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p8Cell z ∨
                  mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p6Cell z}) := by
      exact Nat.add_le_add_left (Fintype.card_subtype_or _ _) _
    _ ≤ Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p2Cell z} +
          (Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p6Cell z} +
            (Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p4Cell z} +
              Fintype.card
                {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                  mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p8Cell z ∨
                    mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p4Cell z ∨
                    mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p8Cell z ∨
                    mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p4Cell z ∨
                    mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p8Cell z ∨
                    mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p4Cell z ∨
                    mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p8Cell z ∨
                    mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p6Cell z})) := by
      exact Nat.add_le_add_left
        (Nat.add_le_add_left (Fintype.card_subtype_or _ _) _) _
    _ ≤ Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p2Cell z} +
          (Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p6Cell z} +
            (Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p4Cell z} +
              (Fintype.card
                {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                  mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p8Cell z} +
                Fintype.card
                  {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                    mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p4Cell z ∨
                      mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p8Cell z ∨
                      mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p4Cell z ∨
                      mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p8Cell z ∨
                      mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p4Cell z ∨
                      mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p8Cell z ∨
                      mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p6Cell z}))) := by
      exact Nat.add_le_add_left
        (Nat.add_le_add_left
          (Nat.add_le_add_left (Fintype.card_subtype_or _ _) _) _) _
    _ ≤ Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p2Cell z} +
          (Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p6Cell z} +
            (Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p4Cell z} +
              (Fintype.card
                {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                  mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p8Cell z} +
                (Fintype.card
                  {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                    mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p4Cell z} +
                  Fintype.card
                    {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                      mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p8Cell z ∨
                        mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p4Cell z ∨
                        mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p8Cell z ∨
                        mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p4Cell z ∨
                        mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p8Cell z ∨
                        mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p6Cell z})))) := by
      exact Nat.add_le_add_left
        (Nat.add_le_add_left
          (Nat.add_le_add_left
            (Nat.add_le_add_left (Fintype.card_subtype_or _ _) _) _) _) _
    _ ≤ Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p2Cell z} +
          (Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p6Cell z} +
            (Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p4Cell z} +
              (Fintype.card
                {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                  mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p8Cell z} +
                (Fintype.card
                  {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                    mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p4Cell z} +
                  (Fintype.card
                    {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                      mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p8Cell z} +
                    Fintype.card
                      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                        mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p4Cell z ∨
                          mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p8Cell z ∨
                          mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p4Cell z ∨
                          mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p8Cell z ∨
                          mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p6Cell z}))))) := by
      exact Nat.add_le_add_left
        (Nat.add_le_add_left
          (Nat.add_le_add_left
            (Nat.add_le_add_left
              (Nat.add_le_add_left (Fintype.card_subtype_or _ _) _) _) _) _) _
    _ ≤ Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p2Cell z} +
          (Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p6Cell z} +
            (Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p4Cell z} +
              (Fintype.card
                {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                  mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p8Cell z} +
                (Fintype.card
                  {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                    mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p4Cell z} +
                  (Fintype.card
                    {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                      mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p8Cell z} +
                    (Fintype.card
                      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                        mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p4Cell z} +
                      Fintype.card
                        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                          mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p8Cell z ∨
                            mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p4Cell z ∨
                            mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p8Cell z ∨
                            mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p6Cell z})))))) := by
      exact Nat.add_le_add_left
        (Nat.add_le_add_left
          (Nat.add_le_add_left
            (Nat.add_le_add_left
              (Nat.add_le_add_left
                (Nat.add_le_add_left (Fintype.card_subtype_or _ _) _) _) _) _) _) _
    _ ≤ Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p2Cell z} +
          (Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p6Cell z} +
            (Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p4Cell z} +
              (Fintype.card
                {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                  mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p8Cell z} +
                (Fintype.card
                  {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                    mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p4Cell z} +
                  (Fintype.card
                    {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                      mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p8Cell z} +
                    (Fintype.card
                      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                        mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p4Cell z} +
                      (Fintype.card
                        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                          mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p8Cell z} +
                        Fintype.card
                          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                            mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p4Cell z ∨
                              mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p8Cell z ∨
                              mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p6Cell z}))))))) := by
      exact Nat.add_le_add_left
        (Nat.add_le_add_left
          (Nat.add_le_add_left
            (Nat.add_le_add_left
              (Nat.add_le_add_left
                (Nat.add_le_add_left
                  (Nat.add_le_add_left (Fintype.card_subtype_or _ _) _) _) _) _) _) _) _
    _ ≤ Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p2Cell z} +
          (Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p6Cell z} +
            (Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p4Cell z} +
              (Fintype.card
                {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                  mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p8Cell z} +
                (Fintype.card
                  {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                    mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p4Cell z} +
                  (Fintype.card
                    {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                      mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p8Cell z} +
                    (Fintype.card
                      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                        mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p4Cell z} +
                      (Fintype.card
                        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                          mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p8Cell z} +
                        (Fintype.card
                          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                            mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p4Cell z} +
                          Fintype.card
                            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                              mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p8Cell z ∨
                                mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p6Cell z})))))))) := by
      exact Nat.add_le_add_left
        (Nat.add_le_add_left
          (Nat.add_le_add_left
            (Nat.add_le_add_left
              (Nat.add_le_add_left
                (Nat.add_le_add_left
                  (Nat.add_le_add_left
                    (Nat.add_le_add_left (Fintype.card_subtype_or _ _) _) _) _) _) _) _) _) _
    _ ≤ Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p2Cell z} +
          (Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p6Cell z} +
            (Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p4Cell z} +
              (Fintype.card
                {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                  mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p8Cell z} +
                (Fintype.card
                  {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                    mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p4Cell z} +
                  (Fintype.card
                    {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                      mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p8Cell z} +
                    (Fintype.card
                      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                        mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p4Cell z} +
                      (Fintype.card
                        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                          mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p8Cell z} +
                        (Fintype.card
                          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                            mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p4Cell z} +
                          (Fintype.card
                            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                              mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p8Cell z} +
                            Fintype.card
                              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                                mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p6Cell z}))))))))) := by
      exact Nat.add_le_add_left
        (Nat.add_le_add_left
          (Nat.add_le_add_left
            (Nat.add_le_add_left
              (Nat.add_le_add_left
                (Nat.add_le_add_left
                  (Nat.add_le_add_left
                    (Nat.add_le_add_left
                      (Nat.add_le_add_left (Fintype.card_subtype_or _ _) _) _) _) _) _) _) _) _) _
    _ = _ := by simp [Nat.add_assoc]

/-- Summed over a configuration class, the raw `X₁` candidates number at most
`|C| * 11 * (4δ) * d * (n * d)`, one term for each of the eleven collision cases. -/
theorem mckayWormaldDSwitchingForwardRawX1_classAggregate_card_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
          mckayWormaldDSwitchingForwardRawX1 z}) ≤
      Fintype.card (mckayWormaldConfigurationClass i) *
        (11 * (4 * i.2.1.1) * d * (n * d)) := by
  have hterm : ∀ p : mckayWormaldConfigurationClass i,
      Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX1 z} ≤
        11 * (4 * i.2.1.1) * d * (n * d) := by
    intro p
    have h1 :=
      mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p2Cell_card_le p.1.1
    have h2 :=
      mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p6Cell_card_le p.1.1
    have h3 :=
      mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p4Cell_card_le p.1.1
    have h4 :=
      mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p8Cell_card_le p.1.1
    have h5 :=
      mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p4Cell_card_le p.1.1
    have h6 :=
      mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p8Cell_card_le p.1.1
    have h7 :=
      mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p4Cell_card_le p.1.1
    have h8 :=
      mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p8Cell_card_le p.1.1
    have h9 :=
      mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p4Cell_card_le p.1.1
    have h10 :=
      mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p8Cell_card_le p.1.1
    have h11 :=
      mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p6Cell_card_le p.1.1
    have hdoubleCount := mckayWormaldConfigurationClass_doubleLinkCount_eq i p
    have hdoubleEndpoint :
        Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
          4 * i.2.1.1 := by
      calc
        Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
            4 * mckayWormaldDoubleLinkCount p.1.1 :=
          mckayWormaldDoubleLinkEndpoint_card p.1.1
        _ = 4 * i.2.1.1 := by rw [hdoubleCount]
    calc
      Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX1 z} ≤
          Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p2Cell z} +
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p6Cell z} +
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p4Cell z} +
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX1_p1Cell_eq_p8Cell z} +
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p4Cell z} +
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX1_p2Cell_eq_p8Cell z} +
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p4Cell z} +
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX1_p6Cell_eq_p8Cell z} +
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p4Cell z} +
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p8Cell z} +
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX1_p5Cell_eq_p6Cell z} :=
        mckayWormaldDSwitchingForwardRawX1_card_le p.1.1
      _ ≤
          (Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) * d *
              Fintype.card (Fin n × Fin d)) +
            (Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) * d *
              Fintype.card (Fin n × Fin d)) +
            (Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) * d *
              Fintype.card (Fin n × Fin d)) +
            (Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) * d *
              Fintype.card (Fin n × Fin d)) +
            (Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) * d *
              Fintype.card (Fin n × Fin d)) +
            (Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) * d *
              Fintype.card (Fin n × Fin d)) +
            (Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) * d *
              Fintype.card (Fin n × Fin d)) +
            (Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) * d *
              Fintype.card (Fin n × Fin d)) +
            (Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) * d *
              Fintype.card (Fin n × Fin d)) +
            (Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) * d *
              Fintype.card (Fin n × Fin d)) +
            (Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) * d *
              Fintype.card (Fin n × Fin d)) := by
        exact Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add
              (Nat.add_le_add
                (Nat.add_le_add
                  (Nat.add_le_add
                    (Nat.add_le_add
                      (Nat.add_le_add
                        (Nat.add_le_add
                          (Nat.add_le_add h1 h2) h3) h4) h5) h6) h7) h8) h9) h10) h11
      _ = 11 * Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) * d *
          Fintype.card (Fin n × Fin d) := by ring
      _ = 11 * (4 * i.2.1.1) * d * Fintype.card (Fin n × Fin d) := by
        rw [hdoubleEndpoint]
      _ = 11 * (4 * i.2.1.1) * d * (n * d) := by
        simp only [Fintype.card_prod, Fintype.card_fin]
  calc
    (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX1 z}) ≤
        ∑ _p : mckayWormaldConfigurationClass i,
          11 * (4 * i.2.1.1) * d * (n * d) := by
      apply Finset.sum_le_sum
      intro p hp
      exact hterm p
    _ = Fintype.card (mckayWormaldConfigurationClass i) *
        (11 * (4 * i.2.1.1) * d * (n * d)) := by
      simp

/-- Summed over a configuration class, the bad raw candidates number at most the uniform `X₁`
bound plus the class sums of the `X₂` and `X₃` families, which are bounded separately. -/
theorem mckayWormaldDSwitchingForwardRawBadChoice_classAggregate_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
          mckayWormaldDSwitchingForwardRawBadChoice z}) ≤
      Fintype.card (mckayWormaldConfigurationClass i) *
          (11 * (4 * i.2.1.1) * d * (n * d)) +
        (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX2 z}) +
        (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX3 z}) := by
  have hsum :
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawBadChoice z}) ≤
        (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX1 z}) +
          (∑ p : mckayWormaldConfigurationClass i,
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX2 z}) +
          (∑ p : mckayWormaldConfigurationClass i,
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX3 z}) := by
    calc
      (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawBadChoice z}) ≤
          ∑ p : mckayWormaldConfigurationClass i,
            (Fintype.card
                {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                  mckayWormaldDSwitchingForwardRawX1 z} +
              Fintype.card
                {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                  mckayWormaldDSwitchingForwardRawX2 z} +
              Fintype.card
                {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                  mckayWormaldDSwitchingForwardRawX3 z}) := by
            apply Finset.sum_le_sum
            intro p hp
            exact mckayWormaldDSwitchingForwardRawBadChoice_card_le_sum p.1.1
      _ =
          (∑ p : mckayWormaldConfigurationClass i,
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX1 z}) +
            (∑ p : mckayWormaldConfigurationClass i,
              Fintype.card
                {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                  mckayWormaldDSwitchingForwardRawX2 z}) +
            (∑ p : mckayWormaldConfigurationClass i,
              Fintype.card
                {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                  mckayWormaldDSwitchingForwardRawX3 z}) := by
            simp only [Finset.sum_add_distrib]
  calc
    (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawBadChoice z}) ≤
        (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX1 z}) +
          (∑ p : mckayWormaldConfigurationClass i,
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX2 z}) +
          (∑ p : mckayWormaldConfigurationClass i,
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX3 z}) := hsum
    _ ≤ Fintype.card (mckayWormaldConfigurationClass i) *
          (11 * (4 * i.2.1.1) * d * (n * d)) +
        (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX2 z}) +
        (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX3 z}) := by
      exact Nat.add_le_add_right
        (Nat.add_le_add_right
          (mckayWormaldDSwitchingForwardRawX1_classAggregate_card_le i) _) _

/-- The first raw `X₂` case: `p` already has a link between the cells of the first external
point `p1` and of the selected double-link endpoint `p2`. -/
def mckayWormaldDSwitchingForwardRawX2_p1p2
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  pairingCellMultiplicity p
      (mckayWormaldDSwitchingForwardRawLabel z).p1.1
      (mckayWormaldDSwitchingForwardRawLabel z).p2.1 ≠ 0

theorem mckayWormaldDSwitchingForwardRawX2_p1p2_card_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX2_p1p2 z} ≤
      Fintype.card
          {ax : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
            pairingCellMultiplicity p ax.2.1 ax.1.1.1 ≠ 0} *
        Fintype.card (Fin n × Fin d) := by
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX2_p1p2 z} →
      ({ax : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
          pairingCellMultiplicity p ax.2.1 ax.1.1.1 ≠ 0} ×
        (Fin n × Fin d)) :=
    fun z =>
      (⟨(z.1.1, z.1.2.1.1), by
        simpa [mckayWormaldDSwitchingForwardRawX2_p1p2,
          mckayWormaldDSwitchingForwardRawLabel] using z.2⟩,
        z.1.2.1.2)
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hax :
        (x.1.1, x.1.2.1.1) = (y.1.1, y.1.2.1.1) :=
      congrArg
        (fun q :
          {ax : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
            pairingCellMultiplicity p ax.2.1 ax.1.1.1 ≠ 0} ×
            (Fin n × Fin d) => q.1.1) h
    have ha : x.1.1 = y.1.1 := congrArg Prod.fst hax
    have hx : x.1.2.1.1 = y.1.2.1.1 := congrArg Prod.snd hax
    have hy : x.1.2.1.2 = y.1.2.1.2 := congrArg
      (fun q :
        {ax : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
          pairingCellMultiplicity p ax.2.1 ax.1.1.1 ≠ 0} ×
          (Fin n × Fin d) => q.2) h
    apply Subtype.ext
    apply Sigma.ext ha
    apply (Subtype.heq_iff_coe_eq (fun v => by rw [ha])).2
    exact Prod.ext hx hy
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2_p1p2 z} ≤
        Fintype.card
          ({ax : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
              pairingCellMultiplicity p ax.2.1 ax.1.1.1 ≠ 0} ×
            (Fin n × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card
          {ax : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
            pairingCellMultiplicity p ax.2.1 ax.1.1.1 ≠ 0} *
          Fintype.card (Fin n × Fin d) := by
      simp only [Fintype.card_prod]

/-- The second raw `X₂` case: `p` already has a link between the cells of the selected
double-link endpoint `p2` and of the second external point `p4`. -/
def mckayWormaldDSwitchingForwardRawX2_p2p4
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  pairingCellMultiplicity p
      (mckayWormaldDSwitchingForwardRawLabel z).p2.1
      (mckayWormaldDSwitchingForwardRawLabel z).p4.1 ≠ 0

theorem mckayWormaldDSwitchingForwardRawX2_p2p4_card_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX2_p2p4 z} ≤
      Fintype.card
          {ay : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
            pairingCellMultiplicity p ay.1.1.1 ay.2.1 ≠ 0} *
        Fintype.card (Fin n × Fin d) := by
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX2_p2p4 z} →
      ({ay : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
          pairingCellMultiplicity p ay.1.1.1 ay.2.1 ≠ 0} ×
        (Fin n × Fin d)) :=
    fun z =>
      (⟨(z.1.1, z.1.2.1.2), by
        simpa [mckayWormaldDSwitchingForwardRawX2_p2p4,
          mckayWormaldDSwitchingForwardRawLabel] using z.2⟩,
        z.1.2.1.1)
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hay :
        (x.1.1, x.1.2.1.2) = (y.1.1, y.1.2.1.2) :=
      congrArg
        (fun q :
          {ay : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
            pairingCellMultiplicity p ay.1.1.1 ay.2.1 ≠ 0} ×
            (Fin n × Fin d) => q.1.1) h
    have ha : x.1.1 = y.1.1 := congrArg Prod.fst hay
    have hy : x.1.2.1.2 = y.1.2.1.2 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) => q.2) hay
    have hx : x.1.2.1.1 = y.1.2.1.1 := congrArg
      (fun q :
        {ay : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
          pairingCellMultiplicity p ay.1.1.1 ay.2.1 ≠ 0} ×
          (Fin n × Fin d) => q.2) h
    apply Subtype.ext
    apply Sigma.ext ha
    apply (Subtype.heq_iff_coe_eq (fun v => by rw [ha])).2
    exact Prod.ext hx hy
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2_p2p4 z} ≤
        Fintype.card
          ({ay : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
              pairingCellMultiplicity p ay.1.1.1 ay.2.1 ≠ 0} ×
            (Fin n × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card
          {ay : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
            pairingCellMultiplicity p ay.1.1.1 ay.2.1 ≠ 0} *
          Fintype.card (Fin n × Fin d) := by
      simp only [Fintype.card_prod]

/-- The third raw `X₂` case: `p` already has a link between the cells of `p5` and `p6`, the mates
of the first external point and of the selected double-link endpoint. -/
def mckayWormaldDSwitchingForwardRawX2_p5p6
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  pairingCellMultiplicity p
      (p.1 (mckayWormaldDSwitchingForwardRawLabel z).p1).1
      (p.1 (mckayWormaldDSwitchingForwardRawLabel z).p2).1 ≠ 0

theorem mckayWormaldDSwitchingForwardRawX2_p5p6_card_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX2_p5p6 z} ≤
      Fintype.card
          {ax : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
            pairingCellMultiplicity p (p.1 ax.2).1 (p.1 ax.1.1).1 ≠ 0} *
        Fintype.card (Fin n × Fin d) := by
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX2_p5p6 z} →
      ({ax : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
          pairingCellMultiplicity p (p.1 ax.2).1 (p.1 ax.1.1).1 ≠ 0} ×
        (Fin n × Fin d)) :=
    fun z =>
      (⟨(z.1.1, z.1.2.1.1), by
        simpa [mckayWormaldDSwitchingForwardRawX2_p5p6,
          mckayWormaldDSwitchingForwardRawLabel] using z.2⟩,
        z.1.2.1.2)
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hax :
        (x.1.1, x.1.2.1.1) = (y.1.1, y.1.2.1.1) :=
      congrArg
        (fun q :
          {ax : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
            pairingCellMultiplicity p (p.1 ax.2).1 (p.1 ax.1.1).1 ≠ 0} ×
            (Fin n × Fin d) => q.1.1) h
    have ha : x.1.1 = y.1.1 := congrArg Prod.fst hax
    have hx : x.1.2.1.1 = y.1.2.1.1 := congrArg Prod.snd hax
    have hy : x.1.2.1.2 = y.1.2.1.2 := congrArg
      (fun q :
        {ax : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
          pairingCellMultiplicity p (p.1 ax.2).1 (p.1 ax.1.1).1 ≠ 0} ×
          (Fin n × Fin d) => q.2) h
    apply Subtype.ext
    apply Sigma.ext ha
    apply (Subtype.heq_iff_coe_eq (fun v => by rw [ha])).2
    exact Prod.ext hx hy
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2_p5p6 z} ≤
        Fintype.card
          ({ax : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
              pairingCellMultiplicity p (p.1 ax.2).1 (p.1 ax.1.1).1 ≠ 0} ×
            (Fin n × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card
          {ax : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
            pairingCellMultiplicity p (p.1 ax.2).1 (p.1 ax.1.1).1 ≠ 0} *
          Fintype.card (Fin n × Fin d) := by
      simp only [Fintype.card_prod]

/-- The fourth raw `X₂` case: `p` already has a link between the cells of `p6` and `p8`, the
mates of the selected double-link endpoint and of the second external point. -/
def mckayWormaldDSwitchingForwardRawX2_p6p8
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  pairingCellMultiplicity p
      (p.1 (mckayWormaldDSwitchingForwardRawLabel z).p2).1
      (p.1 (mckayWormaldDSwitchingForwardRawLabel z).p4).1 ≠ 0

theorem mckayWormaldDSwitchingForwardRawX2_p6p8_card_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX2_p6p8 z} ≤
      Fintype.card
          {ay : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
            pairingCellMultiplicity p (p.1 ay.1.1).1 (p.1 ay.2).1 ≠ 0} *
        Fintype.card (Fin n × Fin d) := by
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX2_p6p8 z} →
      ({ay : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
          pairingCellMultiplicity p (p.1 ay.1.1).1 (p.1 ay.2).1 ≠ 0} ×
        (Fin n × Fin d)) :=
    fun z =>
      (⟨(z.1.1, z.1.2.1.2), by
        simpa [mckayWormaldDSwitchingForwardRawX2_p6p8,
          mckayWormaldDSwitchingForwardRawLabel] using z.2⟩,
        z.1.2.1.1)
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hay :
        (x.1.1, x.1.2.1.2) = (y.1.1, y.1.2.1.2) :=
      congrArg
        (fun q :
          {ay : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
            pairingCellMultiplicity p (p.1 ay.1.1).1 (p.1 ay.2).1 ≠ 0} ×
            (Fin n × Fin d) => q.1.1) h
    have ha : x.1.1 = y.1.1 := congrArg Prod.fst hay
    have hy : x.1.2.1.2 = y.1.2.1.2 := congrArg
      (fun q : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) => q.2) hay
    have hx : x.1.2.1.1 = y.1.2.1.1 := congrArg
      (fun q :
        {ay : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
          pairingCellMultiplicity p (p.1 ay.1.1).1 (p.1 ay.2).1 ≠ 0} ×
          (Fin n × Fin d) => q.2) h
    apply Subtype.ext
    apply Sigma.ext ha
    apply (Subtype.heq_iff_coe_eq (fun v => by rw [ha])).2
    exact Prod.ext hx hy
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2_p6p8 z} ≤
        Fintype.card
          ({ay : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
              pairingCellMultiplicity p (p.1 ay.1.1).1 (p.1 ay.2).1 ≠ 0} ×
            (Fin n × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card
          {ay : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
            pairingCellMultiplicity p (p.1 ay.1.1).1 (p.1 ay.2).1 ≠ 0} *
          Fintype.card (Fin n × Fin d) := by
      simp only [Fintype.card_prod]

/-- The raw `X₂` family is bounded by the sum of its four new-edge cases. -/
theorem mckayWormaldDSwitchingForwardRawX2_card_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX2 z} ≤
      Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2_p1p2 z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2_p2p4 z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2_p5p6 z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2_p6p8 z} := by
  let e :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX2 z} ≃
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX2_p1p2 z ∨
          mckayWormaldDSwitchingForwardRawX2_p2p4 z ∨
          mckayWormaldDSwitchingForwardRawX2_p5p6 z ∨
          mckayWormaldDSwitchingForwardRawX2_p6p8 z} :=
    { toFun := fun z => ⟨z.1, by
          simpa [mckayWormaldDSwitchingForwardRawX2,
            mckayWormaldDSwitchingForwardRawLabel,
            mckayWormaldDSwitchingForwardRawX2_p1p2,
            mckayWormaldDSwitchingForwardRawX2_p2p4,
            mckayWormaldDSwitchingForwardRawX2_p5p6,
            mckayWormaldDSwitchingForwardRawX2_p6p8] using z.2⟩
      invFun := fun z => ⟨z.1, by
          simpa [mckayWormaldDSwitchingForwardRawX2,
            mckayWormaldDSwitchingForwardRawLabel,
            mckayWormaldDSwitchingForwardRawX2_p1p2,
            mckayWormaldDSwitchingForwardRawX2_p2p4,
            mckayWormaldDSwitchingForwardRawX2_p5p6,
            mckayWormaldDSwitchingForwardRawX2_p6p8] using z.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        apply Subtype.ext
        rfl }
  rw [Fintype.card_congr e]
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2_p1p2 z ∨
              mckayWormaldDSwitchingForwardRawX2_p2p4 z ∨
              mckayWormaldDSwitchingForwardRawX2_p5p6 z ∨
              mckayWormaldDSwitchingForwardRawX2_p6p8 z} ≤
        Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX2_p1p2 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX2_p2p4 z ∨
                mckayWormaldDSwitchingForwardRawX2_p5p6 z ∨
                mckayWormaldDSwitchingForwardRawX2_p6p8 z} :=
      Fintype.card_subtype_or _ _
    _ ≤ Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX2_p1p2 z} +
          (Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX2_p2p4 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                mckayWormaldDSwitchingForwardRawX2_p5p6 z ∨
                  mckayWormaldDSwitchingForwardRawX2_p6p8 z}) := by
      exact Nat.add_le_add_left (Fintype.card_subtype_or _ _) _
    _ ≤ Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX2_p1p2 z} +
          (Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX2_p2p4 z} +
            (Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                mckayWormaldDSwitchingForwardRawX2_p5p6 z} +
              Fintype.card
                {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
                  mckayWormaldDSwitchingForwardRawX2_p6p8 z})) := by
      exact Nat.add_le_add_left
        (Nat.add_le_add_left (Fintype.card_subtype_or _ _) _) _
    _ = Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX2_p1p2 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX2_p2p4 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX2_p5p6 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX2_p6p8 z} := by
      simp [Nat.add_assoc]

/-- The number of raw `X₂` candidates, summed over a configuration class. -/
def mckayWormaldDSwitchingForwardRawX2_classAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ p : mckayWormaldConfigurationClass i,
    Fintype.card
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
        mckayWormaldDSwitchingForwardRawX2 z}

/-- Over a clean class, the bad initial choices number at most the uniform `X₁` bound plus the
class sum of raw `X₂` candidates. -/
theorem mckayWormaldDSwitching_cleanBadChoiceAggregate_le_X1_add_rawX2
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
          mckayWormaldDSwitchingForwardBadChoice p.1.1 z}) ≤
      Fintype.card (mckayWormaldConfigurationClass i) *
          (11 * (4 * i.2.1.1) * d *
            (n * d - 4 * i.2.1.1)) +
        mckayWormaldDSwitchingForwardRawX2_classAggregate i := by
  calc
    (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
            mckayWormaldDSwitchingForwardBadChoice p.1.1 z}) ≤
        ∑ p : mckayWormaldConfigurationClass i,
          (Fintype.card
            {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
              mckayWormaldDSwitchingForwardX1 p.1.1 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX2 z}) := by
      apply Finset.sum_le_sum
      intro p hp
      exact mckayWormaldDSwitchingForwardBadChoice_card_le_X1_add_rawX2 p.1.1
    _ = (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
              mckayWormaldDSwitchingForwardX1 p.1.1 z}) +
        (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX2 z}) := by
      rw [Finset.sum_add_distrib]
    _ ≤ Fintype.card (mckayWormaldConfigurationClass i) *
          (11 * (4 * i.2.1.1) * d *
            (n * d - 4 * i.2.1.1)) +
        mckayWormaldDSwitchingForwardRawX2_classAggregate i := by
      exact Nat.add_le_add_right
        (mckayWormaldDSwitching_cleanX1Aggregate_le i hloop htriple) _
    _ = Fintype.card (mckayWormaldConfigurationClass i) *
          (11 * (4 * i.2.1.1) * d *
            (n * d - 4 * i.2.1.1)) +
        mckayWormaldDSwitchingForwardRawX2_classAggregate i := rfl

/-- The class sum of the bound for the first raw `X₂` case (`p1`--`p2`): pairs of a double-link
endpoint `a` and a point whose cell is linked to the cell of `a`, times the number of points. -/
def mckayWormaldDSwitchingForwardRawX2_p1p2_classAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ p : mckayWormaldConfigurationClass i,
    Fintype.card
        {ax : mckayWormaldDoubleLinkEndpoint p.1.1 × (Fin n × Fin d) //
          pairingCellMultiplicity p.1.1 ax.2.1 ax.1.1.1 ≠ 0} *
      Fintype.card (Fin n × Fin d)

/-- The class sum of the bound for the second raw `X₂` case (`p2`--`p4`). -/
def mckayWormaldDSwitchingForwardRawX2_p2p4_classAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ p : mckayWormaldConfigurationClass i,
    Fintype.card
        {ay : mckayWormaldDoubleLinkEndpoint p.1.1 × (Fin n × Fin d) //
          pairingCellMultiplicity p.1.1 ay.1.1.1 ay.2.1 ≠ 0} *
      Fintype.card (Fin n × Fin d)

/-- The class sum of the bound for the third raw `X₂` case (`p5`--`p6`). -/
def mckayWormaldDSwitchingForwardRawX2_p5p6_classAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ p : mckayWormaldConfigurationClass i,
    Fintype.card
        {ax : mckayWormaldDoubleLinkEndpoint p.1.1 × (Fin n × Fin d) //
          pairingCellMultiplicity p.1.1 (p.1.1.1 ax.2).1
            (p.1.1.1 ax.1.1).1 ≠ 0} *
      Fintype.card (Fin n × Fin d)

/-- The class sum of the bound for the fourth raw `X₂` case (`p6`--`p8`). -/
def mckayWormaldDSwitchingForwardRawX2_p6p8_classAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ p : mckayWormaldConfigurationClass i,
    Fintype.card
        {ay : mckayWormaldDoubleLinkEndpoint p.1.1 × (Fin n × Fin d) //
          pairingCellMultiplicity p.1.1 (p.1.1.1 ay.1.1).1
            (p.1.1.1 ay.2).1 ≠ 0} *
      Fintype.card (Fin n × Fin d)

/-- Summed over a configuration class, the raw `X₂` candidates number at most the sum of the
four case bounds. -/
theorem mckayWormaldDSwitchingForwardRawX2_classAggregate_card_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d) :
    mckayWormaldDSwitchingForwardRawX2_classAggregate i ≤
      mckayWormaldDSwitchingForwardRawX2_p1p2_classAggregate i +
        mckayWormaldDSwitchingForwardRawX2_p2p4_classAggregate i +
        mckayWormaldDSwitchingForwardRawX2_p5p6_classAggregate i +
        mckayWormaldDSwitchingForwardRawX2_p6p8_classAggregate i := by
  unfold mckayWormaldDSwitchingForwardRawX2_classAggregate
  have hterm : ∀ p : mckayWormaldConfigurationClass i,
      Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX2 z} ≤
        (Fintype.card
            {ax : mckayWormaldDoubleLinkEndpoint p.1.1 × (Fin n × Fin d) //
              pairingCellMultiplicity p.1.1 ax.2.1 ax.1.1.1 ≠ 0} *
            Fintype.card (Fin n × Fin d)) +
          (Fintype.card
            {ay : mckayWormaldDoubleLinkEndpoint p.1.1 × (Fin n × Fin d) //
              pairingCellMultiplicity p.1.1 ay.1.1.1 ay.2.1 ≠ 0} *
            Fintype.card (Fin n × Fin d)) +
          (Fintype.card
            {ax : mckayWormaldDoubleLinkEndpoint p.1.1 × (Fin n × Fin d) //
              pairingCellMultiplicity p.1.1 (p.1.1.1 ax.2).1
                (p.1.1.1 ax.1.1).1 ≠ 0} *
            Fintype.card (Fin n × Fin d)) +
          (Fintype.card
            {ay : mckayWormaldDoubleLinkEndpoint p.1.1 × (Fin n × Fin d) //
              pairingCellMultiplicity p.1.1 (p.1.1.1 ay.1.1).1
                (p.1.1.1 ay.2).1 ≠ 0} *
            Fintype.card (Fin n × Fin d)) := by
    intro p
    have hunion := mckayWormaldDSwitchingForwardRawX2_card_le p.1.1
    have h1 := mckayWormaldDSwitchingForwardRawX2_p1p2_card_le p.1.1
    have h2 := mckayWormaldDSwitchingForwardRawX2_p2p4_card_le p.1.1
    have h3 := mckayWormaldDSwitchingForwardRawX2_p5p6_card_le p.1.1
    have h4 := mckayWormaldDSwitchingForwardRawX2_p6p8_card_le p.1.1
    calc
      Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX2 z} ≤
          Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX2_p1p2 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX2_p2p4 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX2_p5p6 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX2_p6p8 z} := hunion
      _ ≤
          (Fintype.card
              {ax : mckayWormaldDoubleLinkEndpoint p.1.1 × (Fin n × Fin d) //
                pairingCellMultiplicity p.1.1 ax.2.1 ax.1.1.1 ≠ 0} *
              Fintype.card (Fin n × Fin d)) +
            (Fintype.card
              {ay : mckayWormaldDoubleLinkEndpoint p.1.1 × (Fin n × Fin d) //
                pairingCellMultiplicity p.1.1 ay.1.1.1 ay.2.1 ≠ 0} *
              Fintype.card (Fin n × Fin d)) +
            (Fintype.card
            {ax : mckayWormaldDoubleLinkEndpoint p.1.1 × (Fin n × Fin d) //
                pairingCellMultiplicity p.1.1 (p.1.1.1 ax.2).1
                  (p.1.1.1 ax.1.1).1 ≠ 0} *
              Fintype.card (Fin n × Fin d)) +
            (Fintype.card
            {ay : mckayWormaldDoubleLinkEndpoint p.1.1 × (Fin n × Fin d) //
                pairingCellMultiplicity p.1.1 (p.1.1.1 ay.1.1).1
                  (p.1.1.1 ay.2).1 ≠ 0} *
              Fintype.card (Fin n × Fin d)) := by
        exact Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add h1 h2) h3) h4
  calc
    (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX2 z}) ≤
        ∑ p : mckayWormaldConfigurationClass i,
          ((Fintype.card
              {ax : mckayWormaldDoubleLinkEndpoint p.1.1 × (Fin n × Fin d) //
                pairingCellMultiplicity p.1.1 ax.2.1 ax.1.1.1 ≠ 0} *
              Fintype.card (Fin n × Fin d)) +
            (Fintype.card
              {ay : mckayWormaldDoubleLinkEndpoint p.1.1 × (Fin n × Fin d) //
                pairingCellMultiplicity p.1.1 ay.1.1.1 ay.2.1 ≠ 0} *
              Fintype.card (Fin n × Fin d)) +
            (Fintype.card
            {ax : mckayWormaldDoubleLinkEndpoint p.1.1 × (Fin n × Fin d) //
                pairingCellMultiplicity p.1.1 (p.1.1.1 ax.2).1
                  (p.1.1.1 ax.1.1).1 ≠ 0} *
              Fintype.card (Fin n × Fin d)) +
            (Fintype.card
            {ay : mckayWormaldDoubleLinkEndpoint p.1.1 × (Fin n × Fin d) //
                pairingCellMultiplicity p.1.1 (p.1.1.1 ay.1.1).1
                  (p.1.1.1 ay.2).1 ≠ 0} *
              Fintype.card (Fin n × Fin d))) := by
      apply Finset.sum_le_sum
      intro p hp
      exact hterm p
    _ =
        (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {ax : mckayWormaldDoubleLinkEndpoint p.1.1 × (Fin n × Fin d) //
              pairingCellMultiplicity p.1.1 ax.2.1 ax.1.1.1 ≠ 0} *
            Fintype.card (Fin n × Fin d)) +
          (∑ p : mckayWormaldConfigurationClass i,
            Fintype.card
              {ay : mckayWormaldDoubleLinkEndpoint p.1.1 × (Fin n × Fin d) //
                pairingCellMultiplicity p.1.1 ay.1.1.1 ay.2.1 ≠ 0} *
              Fintype.card (Fin n × Fin d)) +
          (∑ p : mckayWormaldConfigurationClass i,
            Fintype.card
              {ax : mckayWormaldDoubleLinkEndpoint p.1.1 × (Fin n × Fin d) //
                pairingCellMultiplicity p.1.1 (p.1.1.1 ax.2).1
                  (p.1.1.1 ax.1.1).1 ≠ 0} *
              Fintype.card (Fin n × Fin d)) +
          (∑ p : mckayWormaldConfigurationClass i,
            Fintype.card
              {ay : mckayWormaldDoubleLinkEndpoint p.1.1 × (Fin n × Fin d) //
                pairingCellMultiplicity p.1.1 (p.1.1.1 ay.1.1).1
                  (p.1.1.1 ay.2).1 ≠ 0} *
              Fintype.card (Fin n × Fin d)) := by
      simp only [Finset.sum_add_distrib]
    _ = mckayWormaldDSwitchingForwardRawX2_p1p2_classAggregate i +
        mckayWormaldDSwitchingForwardRawX2_p2p4_classAggregate i +
        mckayWormaldDSwitchingForwardRawX2_p5p6_classAggregate i +
        mckayWormaldDSwitchingForwardRawX2_p6p8_classAggregate i := by
      rfl

/-- The first raw `X₂` bound counted by cells: for each double-link endpoint `a`, `d` times the
number of cells linked to the cell of `a`. -/
def mckayWormaldDSwitchingForwardRawX2_p1p2_cellAggregate
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) : ℕ :=
  ∑ a : mckayWormaldDoubleLinkEndpoint p,
    Fintype.card
        {v : Fin n // pairingCellMultiplicity p v a.1.1 ≠ 0} * d

theorem mckayWormaldDSwitchingForwardRawX2_p1p2_card_eq_cellAggregate
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {ax : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
          pairingCellMultiplicity p ax.2.1 ax.1.1.1 ≠ 0} =
      mckayWormaldDSwitchingForwardRawX2_p1p2_cellAggregate p := by
  let e :
      {ax : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
        pairingCellMultiplicity p ax.2.1 ax.1.1.1 ≠ 0} ≃
      Σ a : mckayWormaldDoubleLinkEndpoint p,
        {x : Fin n × Fin d //
          pairingCellMultiplicity p x.1 a.1.1 ≠ 0} :=
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
      invFun := fun z => ⟨(z.1, z.2.1), z.2.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        rfl }
  have hpoint : ∀ a : mckayWormaldDoubleLinkEndpoint p,
      Fintype.card
          {x : Fin n × Fin d //
            pairingCellMultiplicity p x.1 a.1.1 ≠ 0} =
        Fintype.card
            {v : Fin n //
              pairingCellMultiplicity p v a.1.1 ≠ 0} * d := by
    intro a
    let e' :
        {x : Fin n × Fin d //
          pairingCellMultiplicity p x.1 a.1.1 ≠ 0} ≃
        Σ v : {v : Fin n //
            pairingCellMultiplicity p v a.1.1 ≠ 0}, Fin d :=
      { toFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
        invFun := fun y => ⟨(y.1.1, y.2), y.1.2⟩
        left_inv := by
          intro x
          apply Subtype.ext
          rfl
        right_inv := by
          intro y
          rfl }
    rw [Fintype.card_congr e', Fintype.card_sigma]
    simp
  rw [Fintype.card_congr e, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro a ha
  rw [hpoint]

theorem mckayWormaldDSwitchingForwardRawX2_p1p2_classAggregate_eq_cellAggregate
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d) :
    mckayWormaldDSwitchingForwardRawX2_p1p2_classAggregate i =
      ∑ p : mckayWormaldConfigurationClass i,
        mckayWormaldDSwitchingForwardRawX2_p1p2_cellAggregate p.1.1 *
          Fintype.card (Fin n × Fin d) := by
  unfold mckayWormaldDSwitchingForwardRawX2_p1p2_classAggregate
  apply Finset.sum_congr rfl
  intro p hp
  rw [mckayWormaldDSwitchingForwardRawX2_p1p2_card_eq_cellAggregate]

/-- The second raw `X₂` bound counted by cells: for each double-link endpoint `a`, `d` times the
number of cells linked to the cell of `a`. -/
def mckayWormaldDSwitchingForwardRawX2_p2p4_cellAggregate
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) : ℕ :=
  ∑ a : mckayWormaldDoubleLinkEndpoint p,
    Fintype.card
        {v : Fin n // pairingCellMultiplicity p a.1.1 v ≠ 0} * d

theorem mckayWormaldDSwitchingForwardRawX2_p2p4_card_eq_cellAggregate
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {ay : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
          pairingCellMultiplicity p ay.1.1.1 ay.2.1 ≠ 0} =
      mckayWormaldDSwitchingForwardRawX2_p2p4_cellAggregate p := by
  let e :
      {ay : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
        pairingCellMultiplicity p ay.1.1.1 ay.2.1 ≠ 0} ≃
      Σ a : mckayWormaldDoubleLinkEndpoint p,
        {x : Fin n × Fin d //
          pairingCellMultiplicity p a.1.1 x.1 ≠ 0} :=
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
      invFun := fun z => ⟨(z.1, z.2.1), z.2.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        rfl }
  have hpoint : ∀ a : mckayWormaldDoubleLinkEndpoint p,
      Fintype.card
          {x : Fin n × Fin d //
            pairingCellMultiplicity p a.1.1 x.1 ≠ 0} =
        Fintype.card
            {v : Fin n //
              pairingCellMultiplicity p a.1.1 v ≠ 0} * d := by
    intro a
    let e' :
        {x : Fin n × Fin d //
          pairingCellMultiplicity p a.1.1 x.1 ≠ 0} ≃
        Σ v : {v : Fin n //
            pairingCellMultiplicity p a.1.1 v ≠ 0}, Fin d :=
      { toFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
        invFun := fun y => ⟨(y.1.1, y.2), y.1.2⟩
        left_inv := by
          intro x
          apply Subtype.ext
          rfl
        right_inv := by
          intro y
          rfl }
    rw [Fintype.card_congr e', Fintype.card_sigma]
    simp
  rw [Fintype.card_congr e, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro a ha
  rw [hpoint]

theorem mckayWormaldDSwitchingForwardRawX2_p2p4_classAggregate_eq_cellAggregate
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d) :
    mckayWormaldDSwitchingForwardRawX2_p2p4_classAggregate i =
      ∑ p : mckayWormaldConfigurationClass i,
        mckayWormaldDSwitchingForwardRawX2_p2p4_cellAggregate p.1.1 *
          Fintype.card (Fin n × Fin d) := by
  unfold mckayWormaldDSwitchingForwardRawX2_p2p4_classAggregate
  apply Finset.sum_congr rfl
  intro p hp
  rw [mckayWormaldDSwitchingForwardRawX2_p2p4_card_eq_cellAggregate]

/-- The third raw `X₂` bound counted by cells: for each double-link endpoint `a`, `d` times the
number of cells linked to the cell of its mate. -/
def mckayWormaldDSwitchingForwardRawX2_p5p6_cellAggregate
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) : ℕ :=
  ∑ a : mckayWormaldDoubleLinkEndpoint p,
    Fintype.card
        {v : Fin n //
          pairingCellMultiplicity p v (p.1 a.1).1 ≠ 0} * d

theorem mckayWormaldDSwitchingForwardRawX2_p5p6_card_eq_cellAggregate
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {ax : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
          pairingCellMultiplicity p (p.1 ax.2).1
            (p.1 ax.1.1).1 ≠ 0} =
      mckayWormaldDSwitchingForwardRawX2_p5p6_cellAggregate p := by
  let e :
      {ax : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
        pairingCellMultiplicity p (p.1 ax.2).1
          (p.1 ax.1.1).1 ≠ 0} ≃
      Σ a : mckayWormaldDoubleLinkEndpoint p,
        {y : Fin n × Fin d //
          pairingCellMultiplicity p y.1 (p.1 a.1).1 ≠ 0} :=
    { toFun := fun z => ⟨z.1.1, ⟨p.1 z.1.2, z.2⟩⟩
      invFun := fun z => ⟨(z.1, p.1 z.2.1), by
        have hinv := p.property.1 z.2.1
        rw [hinv]
        exact z.2.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · exact p.property.1 z.1.2
      right_inv := by
        rintro ⟨a, y⟩
        dsimp
        apply Sigma.ext (by rfl : a = a)
        apply heq_of_eq
        apply Subtype.ext
        exact p.property.1 y.1 }
  have hpoint : ∀ a : mckayWormaldDoubleLinkEndpoint p,
      Fintype.card
          {y : Fin n × Fin d //
            pairingCellMultiplicity p y.1 (p.1 a.1).1 ≠ 0} =
        Fintype.card
            {v : Fin n //
              pairingCellMultiplicity p v (p.1 a.1).1 ≠ 0} * d := by
    intro a
    let e' :
        {y : Fin n × Fin d //
          pairingCellMultiplicity p y.1 (p.1 a.1).1 ≠ 0} ≃
        Σ v : {v : Fin n //
            pairingCellMultiplicity p v (p.1 a.1).1 ≠ 0}, Fin d :=
      { toFun := fun y => ⟨⟨y.1.1, y.2⟩, y.1.2⟩
        invFun := fun z => ⟨(z.1.1, z.2), z.1.2⟩
        left_inv := by
          intro y
          apply Subtype.ext
          rfl
        right_inv := by
          intro z
          rfl }
    rw [Fintype.card_congr e', Fintype.card_sigma]
    simp
  rw [Fintype.card_congr e, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro a ha
  rw [hpoint]

theorem mckayWormaldDSwitchingForwardRawX2_p5p6_classAggregate_eq_cellAggregate
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d) :
    mckayWormaldDSwitchingForwardRawX2_p5p6_classAggregate i =
      ∑ p : mckayWormaldConfigurationClass i,
        mckayWormaldDSwitchingForwardRawX2_p5p6_cellAggregate p.1.1 *
          Fintype.card (Fin n × Fin d) := by
  unfold mckayWormaldDSwitchingForwardRawX2_p5p6_classAggregate
  apply Finset.sum_congr rfl
  intro p hp
  rw [mckayWormaldDSwitchingForwardRawX2_p5p6_card_eq_cellAggregate]

/-- The fourth raw `X₂` bound counted by cells: for each double-link endpoint `a`, `d` times the
number of cells linked to the cell of its mate. -/
def mckayWormaldDSwitchingForwardRawX2_p6p8_cellAggregate
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) : ℕ :=
  ∑ a : mckayWormaldDoubleLinkEndpoint p,
    Fintype.card
        {v : Fin n //
          pairingCellMultiplicity p (p.1 a.1).1 v ≠ 0} * d

theorem mckayWormaldDSwitchingForwardRawX2_p6p8_card_eq_cellAggregate
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {ay : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
          pairingCellMultiplicity p (p.1 ay.1.1).1
            (p.1 ay.2).1 ≠ 0} =
      mckayWormaldDSwitchingForwardRawX2_p6p8_cellAggregate p := by
  let e :
      {ay : mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d) //
        pairingCellMultiplicity p (p.1 ay.1.1).1
          (p.1 ay.2).1 ≠ 0} ≃
      Σ a : mckayWormaldDoubleLinkEndpoint p,
        {y : Fin n × Fin d //
          pairingCellMultiplicity p (p.1 a.1).1 y.1 ≠ 0} :=
    { toFun := fun z => ⟨z.1.1, ⟨p.1 z.1.2, z.2⟩⟩
      invFun := fun z => ⟨(z.1, p.1 z.2.1), by
        have hinv := p.property.1 z.2.1
        rw [hinv]
        exact z.2.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · exact p.property.1 z.1.2
      right_inv := by
        rintro ⟨a, y⟩
        dsimp
        apply Sigma.ext (by rfl : a = a)
        apply heq_of_eq
        apply Subtype.ext
        exact p.property.1 y.1 }
  have hpoint : ∀ a : mckayWormaldDoubleLinkEndpoint p,
      Fintype.card
          {y : Fin n × Fin d //
            pairingCellMultiplicity p (p.1 a.1).1 y.1 ≠ 0} =
        Fintype.card
            {v : Fin n //
              pairingCellMultiplicity p (p.1 a.1).1 v ≠ 0} * d := by
    intro a
    let e' :
        {y : Fin n × Fin d //
          pairingCellMultiplicity p (p.1 a.1).1 y.1 ≠ 0} ≃
        Σ v : {v : Fin n //
            pairingCellMultiplicity p (p.1 a.1).1 v ≠ 0}, Fin d :=
      { toFun := fun y => ⟨⟨y.1.1, y.2⟩, y.1.2⟩
        invFun := fun z => ⟨(z.1.1, z.2), z.1.2⟩
        left_inv := by
          intro y
          apply Subtype.ext
          rfl
        right_inv := by
          intro z
          rfl }
    rw [Fintype.card_congr e', Fintype.card_sigma]
    simp
  rw [Fintype.card_congr e, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro a ha
  rw [hpoint]

theorem mckayWormaldDSwitchingForwardRawX2_p6p8_classAggregate_eq_cellAggregate
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d) :
    mckayWormaldDSwitchingForwardRawX2_p6p8_classAggregate i =
      ∑ p : mckayWormaldConfigurationClass i,
        mckayWormaldDSwitchingForwardRawX2_p6p8_cellAggregate p.1.1 *
          Fintype.card (Fin n × Fin d) := by
  unfold mckayWormaldDSwitchingForwardRawX2_p6p8_classAggregate
  apply Finset.sum_congr rfl
  intro p hp
  rw [mckayWormaldDSwitchingForwardRawX2_p6p8_card_eq_cellAggregate]

/-- The degree `D_v` of the cell `v` in the graph of double links: the number of other cells
joined to `v` by exactly two links. -/
def mckayWormaldDoubleLinkCellDegree
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) (v : Fin n) : ℕ :=
  Fintype.card {w : Fin n // v ≠ w ∧ pairingCellMultiplicity p w v = 2}

lemma mckayWormald_loopCellMultiplicity_eq_zero_of_loopPairCount_eq_zero
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (hloop : mckayWormaldLoopPairCount p = 0) (v : Fin n) :
    pairingCellMultiplicity p v v = 0 := by
  have hno : ∀ x : Fin d, (p.1 (v, x)).1 ≠ v :=
    fun x => mckayWormald_no_loop_of_loopPairCount_eq_zero hloop v x
  unfold pairingCellMultiplicity
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun x => hno x.1 x.2⟩

lemma mckayWormald_cellMultiplicity_sum_eq_degree
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (v : Fin n) :
    (∑ w : Fin n, pairingCellMultiplicity p w v) = d := by
  calc
    (∑ w : Fin n, pairingCellMultiplicity p w v) =
        ∑ w : Fin n, pairingCellMultiplicity p v w := by
      apply Finset.sum_congr rfl
      intro w hw
      exact mckayWormald_pairingCellMultiplicity_comm p w v
    _ = d := by
      let e :
          Fin d ≃ Σ w : Fin n, pairingCellFiber p v w :=
        { toFun := fun x => ⟨(p.1 (v, x)).1, ⟨x, rfl⟩⟩
          invFun := fun z => z.2.1
          left_inv := by
            intro x
            rfl
          right_inv := by
            rintro ⟨w, x⟩
            cases x with
            | mk x hx =>
              subst w
              rfl }
      have hcard := Fintype.card_congr e
      simpa [pairingCellMultiplicity] using hcard.symm

/-- In a clean truncated pairing, the number of cells linked to `v` plus the double-link
degree `D_v` equals `d`. -/
theorem mckayWormald_cleanAdjacentCell_card_add_doubleLinkCellDegree_eq
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (hloop : mckayWormaldLoopPairCount p = 0)
    (htr : mckayWormaldTripleLinkCount p = 0)
    (v : Fin n) :
    Fintype.card {w : Fin n // pairingCellMultiplicity p w v ≠ 0} +
        mckayWormaldDoubleLinkCellDegree p v = d := by
  have hzero : pairingCellMultiplicity p v v = 0 :=
    mckayWormald_loopCellMultiplicity_eq_zero_of_loopPairCount_eq_zero hloop v
  have hpoint : ∀ w : Fin n,
      pairingCellMultiplicity p w v =
        (if pairingCellMultiplicity p w v ≠ 0 then 1 else 0) +
          (if v ≠ w ∧ pairingCellMultiplicity p w v = 2 then 1 else 0) := by
    intro w
    by_cases hvw : v = w
    · subst w
      simp [hzero]
    · have hle : pairingCellMultiplicity p w v ≤ 3 := by
        rcases lt_or_gt_of_ne hvw with hvw' | hwv
        · rw [mckayWormald_pairingCellMultiplicity_comm p w v]
          exact ht.2 v w hvw'
        · exact ht.2 w v hwv
      have hnot3 : pairingCellMultiplicity p w v ≠ 3 := by
        intro hthree
        have htriple_empty : mckayWormaldTripleLinkFinset p = ∅ := by
          apply Finset.card_eq_zero.mp
          exact htr
        rcases lt_or_gt_of_ne hvw with hvw' | hwv
        · have hmem : (v, w) ∈ mckayWormaldTripleLinkFinset p := by
            simp only [mckayWormaldTripleLinkFinset, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact ⟨hvw', by
              rw [mckayWormald_pairingCellMultiplicity_comm p v w]
              exact hthree⟩
          rw [htriple_empty] at hmem
          simp at hmem
        · have hmem : (w, v) ∈ mckayWormaldTripleLinkFinset p := by
            simp only [mckayWormaldTripleLinkFinset, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact ⟨hwv, hthree⟩
          rw [htriple_empty] at hmem
          simp at hmem
      by_cases hzero' : pairingCellMultiplicity p w v = 0
      · simp [hzero', hvw]
      · by_cases htwo : pairingCellMultiplicity p w v = 2
        · simp [htwo, hvw]
        · have hone : pairingCellMultiplicity p w v = 1 := by
            omega
          simp [hvw, hone]
  have hsplit :
      (∑ w : Fin n, pairingCellMultiplicity p w v) =
        Fintype.card {w : Fin n // pairingCellMultiplicity p w v ≠ 0} +
          Fintype.card {w : Fin n //
            v ≠ w ∧ pairingCellMultiplicity p w v = 2} := by
    have hcard_nonzero :
        Fintype.card {w : Fin n // pairingCellMultiplicity p w v ≠ 0} =
          ∑ w : Fin n, if pairingCellMultiplicity p w v ≠ 0 then 1 else 0 := by
      rw [Fintype.card_subtype, Finset.card_filter]
    have hcard_double :
          Fintype.card {w : Fin n //
            v ≠ w ∧ pairingCellMultiplicity p w v = 2} =
          ∑ w : Fin n, if v ≠ w ∧ pairingCellMultiplicity p w v = 2 then 1 else 0 := by
      rw [Fintype.card_subtype, Finset.card_filter]
    calc
      (∑ w : Fin n, pairingCellMultiplicity p w v) =
          ∑ w : Fin n,
            ((if pairingCellMultiplicity p w v ≠ 0 then 1 else 0) +
              (if v ≠ w ∧ pairingCellMultiplicity p w v = 2 then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro w hw
        exact hpoint w
      _ = (∑ w : Fin n,
            if pairingCellMultiplicity p w v ≠ 0 then 1 else 0) +
          ∑ w : Fin n,
            if v ≠ w ∧ pairingCellMultiplicity p w v = 2 then 1 else 0 := by
        rw [Finset.sum_add_distrib]
      _ = Fintype.card {w : Fin n // pairingCellMultiplicity p w v ≠ 0} +
          Fintype.card {w : Fin n //
            v ≠ w ∧ pairingCellMultiplicity p w v = 2} := by
        rw [hcard_nonzero, hcard_double]
  calc
      Fintype.card {w : Fin n // pairingCellMultiplicity p w v ≠ 0} +
        mckayWormaldDoubleLinkCellDegree p v =
        (∑ w : Fin n, pairingCellMultiplicity p w v) := by
          rw [hsplit]
          rfl
    _ = d := mckayWormald_cellMultiplicity_sum_eq_degree v

/-- The identity `mckayWormald_cleanAdjacentCell_card_add_doubleLinkCellDegree_eq` with the
multiplicity arguments in the other order, as needed for the second raw `X₂` case. -/
theorem mckayWormald_cleanAdjacentCell_card_add_doubleLinkCellDegree_eq_right
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (hloop : mckayWormaldLoopPairCount p = 0)
    (htr : mckayWormaldTripleLinkCount p = 0)
    (v : Fin n) :
    Fintype.card {w : Fin n // pairingCellMultiplicity p v w ≠ 0} +
        mckayWormaldDoubleLinkCellDegree p v = d := by
  have h :=
    mckayWormald_cleanAdjacentCell_card_add_doubleLinkCellDegree_eq
      ht hloop htr v
  let e :
      {w : Fin n // pairingCellMultiplicity p w v ≠ 0} ≃
        {w : Fin n // pairingCellMultiplicity p v w ≠ 0} :=
    { toFun := fun w => ⟨w.1, by
        rw [mckayWormald_pairingCellMultiplicity_comm p v w.1]
        exact w.2⟩
      invFun := fun w => ⟨w.1, by
        rw [mckayWormald_pairingCellMultiplicity_comm p w.1 v]
        exact w.2⟩
      left_inv := by
        intro w
        apply Subtype.ext
        rfl
      right_inv := by
        intro w
        apply Subtype.ext
        rfl }
  have hcard :
      Fintype.card {w : Fin n // pairingCellMultiplicity p w v ≠ 0} =
        Fintype.card {w : Fin n // pairingCellMultiplicity p v w ≠ 0} :=
    Fintype.card_congr e
  rw [← hcard]
  exact h

theorem mckayWormaldDSwitchingForwardRawX2_p1p2_cellAggregate_eq_doubleLinkCellDegree
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d))
    (ht : mckayWormaldTruncated p)
    (hloop : mckayWormaldLoopPairCount p = 0)
    (htr : mckayWormaldTripleLinkCount p = 0) :
    mckayWormaldDSwitchingForwardRawX2_p1p2_cellAggregate p =
      ∑ a : mckayWormaldDoubleLinkEndpoint p,
        (d - mckayWormaldDoubleLinkCellDegree p a.1.1) * d := by
  unfold mckayWormaldDSwitchingForwardRawX2_p1p2_cellAggregate
  apply Finset.sum_congr rfl
  intro a ha
  have h := mckayWormald_cleanAdjacentCell_card_add_doubleLinkCellDegree_eq
    ht hloop htr a.1.1
  have hsub :
      Fintype.card {v : Fin n // pairingCellMultiplicity p v a.1.1 ≠ 0} =
        d - mckayWormaldDoubleLinkCellDegree p a.1.1 := by
    exact Nat.eq_sub_of_add_eq h
  rw [hsub]

theorem mckayWormaldDSwitchingForwardRawX2_p1p2_classAggregate_eq_doubleLinkCellDegree
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    mckayWormaldDSwitchingForwardRawX2_p1p2_classAggregate i =
      ∑ p : mckayWormaldConfigurationClass i,
        (∑ a : mckayWormaldDoubleLinkEndpoint p.1.1,
          (d - mckayWormaldDoubleLinkCellDegree p.1.1 a.1.1) * d) *
          Fintype.card (Fin n × Fin d) := by
  rw [mckayWormaldDSwitchingForwardRawX2_p1p2_classAggregate_eq_cellAggregate]
  apply Finset.sum_congr rfl
  intro p hp
  have hloop' : mckayWormaldLoopPairCount p.1.1 = 0 := by
    rw [mckayWormaldConfigurationClass_loopCount_eq i p]
    exact hloop
  have htr' : mckayWormaldTripleLinkCount p.1.1 = 0 := by
    rw [mckayWormaldConfigurationClass_tripleLinkCount_eq i p]
    exact htriple
  rw [mckayWormaldDSwitchingForwardRawX2_p1p2_cellAggregate_eq_doubleLinkCellDegree
    p.1.1 p.1.2 hloop' htr']

theorem mckayWormaldDSwitchingForwardRawX2_p2p4_cellAggregate_eq_doubleLinkCellDegree
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d))
    (ht : mckayWormaldTruncated p)
    (hloop : mckayWormaldLoopPairCount p = 0)
    (htr : mckayWormaldTripleLinkCount p = 0) :
    mckayWormaldDSwitchingForwardRawX2_p2p4_cellAggregate p =
      ∑ a : mckayWormaldDoubleLinkEndpoint p,
        (d - mckayWormaldDoubleLinkCellDegree p a.1.1) * d := by
  unfold mckayWormaldDSwitchingForwardRawX2_p2p4_cellAggregate
  apply Finset.sum_congr rfl
  intro a ha
  have h := mckayWormald_cleanAdjacentCell_card_add_doubleLinkCellDegree_eq_right
    ht hloop htr a.1.1
  have hsub :
      Fintype.card {v : Fin n // pairingCellMultiplicity p a.1.1 v ≠ 0} =
        d - mckayWormaldDoubleLinkCellDegree p a.1.1 := by
    exact Nat.eq_sub_of_add_eq h
  rw [hsub]

theorem mckayWormaldDSwitchingForwardRawX2_p2p4_classAggregate_eq_doubleLinkCellDegree
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    mckayWormaldDSwitchingForwardRawX2_p2p4_classAggregate i =
      ∑ p : mckayWormaldConfigurationClass i,
        (∑ a : mckayWormaldDoubleLinkEndpoint p.1.1,
          (d - mckayWormaldDoubleLinkCellDegree p.1.1 a.1.1) * d) *
          Fintype.card (Fin n × Fin d) := by
  rw [mckayWormaldDSwitchingForwardRawX2_p2p4_classAggregate_eq_cellAggregate]
  apply Finset.sum_congr rfl
  intro p hp
  have hloop' : mckayWormaldLoopPairCount p.1.1 = 0 := by
    rw [mckayWormaldConfigurationClass_loopCount_eq i p]
    exact hloop
  have htr' : mckayWormaldTripleLinkCount p.1.1 = 0 := by
    rw [mckayWormaldConfigurationClass_tripleLinkCount_eq i p]
    exact htriple
  rw [mckayWormaldDSwitchingForwardRawX2_p2p4_cellAggregate_eq_doubleLinkCellDegree
    p.1.1 p.1.2 hloop' htr']

theorem mckayWormaldDSwitchingForwardRawX2_p5p6_cellAggregate_eq_doubleLinkCellDegree
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d))
    (ht : mckayWormaldTruncated p)
    (hloop : mckayWormaldLoopPairCount p = 0)
    (htr : mckayWormaldTripleLinkCount p = 0) :
    mckayWormaldDSwitchingForwardRawX2_p5p6_cellAggregate p =
      ∑ a : mckayWormaldDoubleLinkEndpoint p,
        (d - mckayWormaldDoubleLinkCellDegree p (p.1 a.1).1) * d := by
  unfold mckayWormaldDSwitchingForwardRawX2_p5p6_cellAggregate
  apply Finset.sum_congr rfl
  intro a ha
  have h := mckayWormald_cleanAdjacentCell_card_add_doubleLinkCellDegree_eq
    ht hloop htr (p.1 a.1).1
  have hsub :
      Fintype.card {v : Fin n //
        pairingCellMultiplicity p v (p.1 a.1).1 ≠ 0} =
        d - mckayWormaldDoubleLinkCellDegree p (p.1 a.1).1 := by
    exact Nat.eq_sub_of_add_eq h
  rw [hsub]

theorem mckayWormaldDSwitchingForwardRawX2_p5p6_classAggregate_eq_doubleLinkCellDegree
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    mckayWormaldDSwitchingForwardRawX2_p5p6_classAggregate i =
      ∑ p : mckayWormaldConfigurationClass i,
        (∑ a : mckayWormaldDoubleLinkEndpoint p.1.1,
          (d - mckayWormaldDoubleLinkCellDegree p.1.1 (p.1.1.1 a.1).1) * d) *
          Fintype.card (Fin n × Fin d) := by
  rw [mckayWormaldDSwitchingForwardRawX2_p5p6_classAggregate_eq_cellAggregate]
  apply Finset.sum_congr rfl
  intro p hp
  have hloop' : mckayWormaldLoopPairCount p.1.1 = 0 := by
    rw [mckayWormaldConfigurationClass_loopCount_eq i p]
    exact hloop
  have htr' : mckayWormaldTripleLinkCount p.1.1 = 0 := by
    rw [mckayWormaldConfigurationClass_tripleLinkCount_eq i p]
    exact htriple
  rw [mckayWormaldDSwitchingForwardRawX2_p5p6_cellAggregate_eq_doubleLinkCellDegree
    p.1.1 p.1.2 hloop' htr']

theorem mckayWormaldDSwitchingForwardRawX2_p6p8_cellAggregate_eq_doubleLinkCellDegree
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d))
    (ht : mckayWormaldTruncated p)
    (hloop : mckayWormaldLoopPairCount p = 0)
    (htr : mckayWormaldTripleLinkCount p = 0) :
    mckayWormaldDSwitchingForwardRawX2_p6p8_cellAggregate p =
      ∑ a : mckayWormaldDoubleLinkEndpoint p,
        (d - mckayWormaldDoubleLinkCellDegree p (p.1 a.1).1) * d := by
  unfold mckayWormaldDSwitchingForwardRawX2_p6p8_cellAggregate
  apply Finset.sum_congr rfl
  intro a ha
  have h := mckayWormald_cleanAdjacentCell_card_add_doubleLinkCellDegree_eq_right
    ht hloop htr (p.1 a.1).1
  have hsub :
      Fintype.card {v : Fin n //
        pairingCellMultiplicity p (p.1 a.1).1 v ≠ 0} =
        d - mckayWormaldDoubleLinkCellDegree p (p.1 a.1).1 := by
    exact Nat.eq_sub_of_add_eq h
  rw [hsub]

theorem mckayWormaldDSwitchingForwardRawX2_p6p8_classAggregate_eq_doubleLinkCellDegree
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    mckayWormaldDSwitchingForwardRawX2_p6p8_classAggregate i =
      ∑ p : mckayWormaldConfigurationClass i,
        (∑ a : mckayWormaldDoubleLinkEndpoint p.1.1,
          (d - mckayWormaldDoubleLinkCellDegree p.1.1 (p.1.1.1 a.1).1) * d) *
          Fintype.card (Fin n × Fin d) := by
  rw [mckayWormaldDSwitchingForwardRawX2_p6p8_classAggregate_eq_cellAggregate]
  apply Finset.sum_congr rfl
  intro p hp
  have hloop' : mckayWormaldLoopPairCount p.1.1 = 0 := by
    rw [mckayWormaldConfigurationClass_loopCount_eq i p]
    exact hloop
  have htr' : mckayWormaldTripleLinkCount p.1.1 = 0 := by
    rw [mckayWormaldConfigurationClass_tripleLinkCount_eq i p]
    exact htriple
  rw [mckayWormaldDSwitchingForwardRawX2_p6p8_cellAggregate_eq_doubleLinkCellDegree
    p.1.1 p.1.2 hloop' htr']

/-- Summing `D` at the cells of all double-link endpoints gives `2 * ∑ v, D_v ^ 2`: the cell
`v` carries `2 * D_v` double-link endpoints. -/
theorem mckayWormaldDoubleLinkEndpoint_cellDegree_sum_eq_two_mul_square_sum
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    ∑ a : mckayWormaldDoubleLinkEndpoint p,
      mckayWormaldDoubleLinkCellDegree p a.1.1 =
    2 * ∑ v : Fin n, (mckayWormaldDoubleLinkCellDegree p v)^2 := by
  let e :
      mckayWormaldDoubleLinkEndpoint p ≃
        Σ v : Fin n, Σ w : {w : Fin n //
          v ≠ w ∧ pairingCellMultiplicity p w v = 2},
          pairingCellFiber p v w.1 :=
    { toFun := fun a =>
        ⟨a.1.1,
          ⟨(p.1 a.1).1, by
            constructor
            · exact a.2.1
            · rw [mckayWormald_pairingCellMultiplicity_comm p
                (p.1 a.1).1 a.1.1]
              exact a.2.2⟩,
          ⟨a.1.2, rfl⟩⟩
      invFun := fun z =>
        ⟨(z.1, z.2.2.1), by
          have hz := z.2.2.2
          change (p.1 (z.1, z.2.2.1)).1 = z.2.1.1 at hz
          constructor
          · rw [hz]
            exact z.2.1.2.1
          · rw [hz]
            rw [mckayWormald_pairingCellMultiplicity_comm p
              z.1 z.2.1.1]
            exact z.2.1.2.2⟩
      left_inv := by
        intro a
        apply Subtype.ext
        rfl
      right_inv := by
        rintro ⟨v, ⟨w, hw⟩, ⟨i, hi⟩⟩
        have hi' : (p.1 (v, i)).1 = w := by
          change (p.1 (v, i)).1 = w at hi
          exact hi
        subst w
        rfl }
  let f : mckayWormaldDoubleLinkEndpoint p → ℕ :=
    fun a => mckayWormaldDoubleLinkCellDegree p a.1.1
  let g :
      (Σ v : Fin n, Σ w : {w : Fin n //
        v ≠ w ∧ pairingCellMultiplicity p w v = 2},
        pairingCellFiber p v w.1) → ℕ :=
    fun z => mckayWormaldDoubleLinkCellDegree p z.1
  have hsum := Fintype.sum_equiv e f g
  have hpoint : ∀ a : mckayWormaldDoubleLinkEndpoint p,
      f a = g (e a) := by
    intro a
    rfl
  have hfiber : ∀ (v : Fin n)
      (w : {w : Fin n //
        v ≠ w ∧ pairingCellMultiplicity p w v = 2}),
      Fintype.card (pairingCellFiber p v w.1) = 2 := by
    intro v w
    change pairingCellMultiplicity p v w.1 = 2
    rw [mckayWormald_pairingCellMultiplicity_comm p v w.1]
    exact w.2.2
  have hsumfiber : ∀ (v : Fin n)
      (w : {w : Fin n //
        v ≠ w ∧ pairingCellMultiplicity p w v = 2}),
      (∑ y : pairingCellFiber p v w.1,
        mckayWormaldDoubleLinkCellDegree p v) =
        2 * mckayWormaldDoubleLinkCellDegree p v := by
    intro v w
    rw [Finset.sum_const_nat
      (m := mckayWormaldDoubleLinkCellDegree p v) (by
        intro y hy
        rfl)]
    rw [Finset.card_univ, hfiber v w]
  have hdegree : ∀ (v : Fin n),
      (∑ w : {w : Fin n //
        v ≠ w ∧ pairingCellMultiplicity p w v = 2},
        2 * mckayWormaldDoubleLinkCellDegree p v) =
        mckayWormaldDoubleLinkCellDegree p v *
          (2 * mckayWormaldDoubleLinkCellDegree p v) := by
    intro v
    rw [Finset.sum_const_nat
      (m := 2 * mckayWormaldDoubleLinkCellDegree p v) (by
        intro w hw
        rfl)]
    rw [Finset.card_univ]
    change mckayWormaldDoubleLinkCellDegree p v *
        (2 * mckayWormaldDoubleLinkCellDegree p v) =
      mckayWormaldDoubleLinkCellDegree p v *
        (2 * mckayWormaldDoubleLinkCellDegree p v)
    rfl
  rw [hsum hpoint]
  dsimp [g]
  simp only [Fintype.sum_sigma]
  simp_rw [hsumfiber, hdegree]
  calc
    (∑ x : Fin n,
        mckayWormaldDoubleLinkCellDegree p x *
          (2 * mckayWormaldDoubleLinkCellDegree p x)) =
        ∑ x : Fin n, 2 *
          (mckayWormaldDoubleLinkCellDegree p x *
            mckayWormaldDoubleLinkCellDegree p x) := by
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = 2 * ∑ x : Fin n,
        mckayWormaldDoubleLinkCellDegree p x *
          mckayWormaldDoubleLinkCellDegree p x := by
      symm
      apply Finset.mul_sum
    _ = 2 * ∑ x : Fin n,
        (mckayWormaldDoubleLinkCellDegree p x)^2 := by
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      rw [pow_two]

/-- For a clean truncated pairing, the raw `X₂` term `∑ a, (d - D_{cell a}) * d` over
double-link endpoints `a` equals `(E * d - 2 * ∑ v, D_v ^ 2) * d`, where `E` is the number of
double-link endpoints. -/
theorem mckayWormaldDSwitching_cleanRawX2Term_eq_endpointCard_degreeSquare
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (hloop : mckayWormaldLoopPairCount p = 0)
    (htr : mckayWormaldTripleLinkCount p = 0) :
    ∑ a : mckayWormaldDoubleLinkEndpoint p,
      (d - mckayWormaldDoubleLinkCellDegree p a.1.1) * d =
    (Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d -
      2 * ∑ v : Fin n, (mckayWormaldDoubleLinkCellDegree p v)^2) * d := by
  let q : mckayWormaldDoubleLinkEndpoint p → ℕ :=
    fun a => mckayWormaldDoubleLinkCellDegree p a.1.1
  have hle : ∀ a : mckayWormaldDoubleLinkEndpoint p, q a ≤ d := by
    intro a
    have h := mckayWormald_cleanAdjacentCell_card_add_doubleLinkCellDegree_eq
      ht hloop htr a.1.1
    exact Nat.le_of_add_left_le h.le
  have hpoint : ∀ a : mckayWormaldDoubleLinkEndpoint p,
      (d - q a) * d + q a * d = d * d := by
    intro a
    rw [← Nat.add_mul, Nat.sub_add_cancel (hle a)]
  have hsum :
      (∑ a : mckayWormaldDoubleLinkEndpoint p, (d - q a) * d) +
          ∑ a : mckayWormaldDoubleLinkEndpoint p, q a * d =
        ∑ a : mckayWormaldDoubleLinkEndpoint p, d * d := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    exact hpoint a
  have hsumconst :
      (∑ a : mckayWormaldDoubleLinkEndpoint p, d * d) =
        Fintype.card (mckayWormaldDoubleLinkEndpoint p) * (d * d) := by
    rw [Finset.sum_const_nat
      (m := d * d) (by
        intro a ha
        rfl)]
    simp
  have hqmul :
      (∑ a : mckayWormaldDoubleLinkEndpoint p, q a) * d =
        ∑ a : mckayWormaldDoubleLinkEndpoint p, q a * d := by
    apply Finset.sum_mul
  have hq :=
    mckayWormaldDoubleLinkEndpoint_cellDegree_sum_eq_two_mul_square_sum p
  rw [← hqmul, hsumconst] at hsum
  have hsub :
      (∑ a : mckayWormaldDoubleLinkEndpoint p, (d - q a) * d) =
        Fintype.card (mckayWormaldDoubleLinkEndpoint p) * (d * d) -
          (∑ a : mckayWormaldDoubleLinkEndpoint p, q a) * d :=
    Nat.eq_sub_of_add_eq hsum
  calc
    (∑ a : mckayWormaldDoubleLinkEndpoint p,
        (d - mckayWormaldDoubleLinkCellDegree p a.1.1) * d) =
        ∑ a : mckayWormaldDoubleLinkEndpoint p, (d - q a) * d := by
          rfl
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) * (d * d) -
          (∑ a : mckayWormaldDoubleLinkEndpoint p, q a) * d := hsub
    _ = (Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d -
          (∑ a : mckayWormaldDoubleLinkEndpoint p, q a)) * d := by
      rw [Nat.sub_mul]
      ring_nf
    _ = (Fintype.card (mckayWormaldDoubleLinkEndpoint p) * d -
          2 * ∑ v : Fin n, (mckayWormaldDoubleLinkCellDegree p v)^2) * d := by
      rw [hq]

/-- Over a clean class, the four raw `X₂` case bounds add up to
`∑ p, 4 * ((E * d - 2 * ∑ v, D_v ^ 2) * d * (n * d))`. -/
theorem mckayWormaldDSwitchingForwardRawX2_branchAggregate_eq_fourfold_endpointCard_degreeSquare
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    mckayWormaldDSwitchingForwardRawX2_p1p2_classAggregate i +
        mckayWormaldDSwitchingForwardRawX2_p2p4_classAggregate i +
        mckayWormaldDSwitchingForwardRawX2_p5p6_classAggregate i +
        mckayWormaldDSwitchingForwardRawX2_p6p8_classAggregate i =
      ∑ p : mckayWormaldConfigurationClass i,
        4 * ((Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) * d -
          2 * ∑ v : Fin n,
            (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
          Fintype.card (Fin n × Fin d)) := by
  have hmate : ∀ (p : FinitePairingOn (Fin n × Fin d)),
      (∑ a : mckayWormaldDoubleLinkEndpoint p,
        (d - mckayWormaldDoubleLinkCellDegree p (p.1 a.1).1) * d) =
      ∑ a : mckayWormaldDoubleLinkEndpoint p,
        (d - mckayWormaldDoubleLinkCellDegree p a.1.1) * d := by
    intro p
    let e : mckayWormaldDoubleLinkEndpoint p ≃
        mckayWormaldDoubleLinkEndpoint p :=
      { toFun := fun a =>
          ⟨p.1 a.1, by
            constructor
            · rw [p.property.1 a.1]
              exact a.2.1.symm
            · rw [p.property.1 a.1]
              rw [mckayWormald_pairingCellMultiplicity_comm p
                (p.1 a.1).1 a.1.1]
              exact a.2.2⟩
        invFun := fun a =>
          ⟨p.1 a.1, by
            constructor
            · rw [p.property.1 a.1]
              exact a.2.1.symm
            · rw [p.property.1 a.1]
              rw [mckayWormald_pairingCellMultiplicity_comm p
                (p.1 a.1).1 a.1.1]
              exact a.2.2⟩
        left_inv := by
          intro a
          apply Subtype.ext
          exact p.property.1 a.1
        right_inv := by
          intro a
          apply Subtype.ext
          exact p.property.1 a.1 }
    let f : mckayWormaldDoubleLinkEndpoint p → ℕ :=
      fun a => (d - mckayWormaldDoubleLinkCellDegree p (p.1 a.1).1) * d
    let g : mckayWormaldDoubleLinkEndpoint p → ℕ :=
      fun a => (d - mckayWormaldDoubleLinkCellDegree p a.1.1) * d
    have h := Fintype.sum_equiv e f g
    apply h
    intro a
    rfl
  have hcommon : ∀ (p : mckayWormaldConfigurationClass i),
      (∑ a : mckayWormaldDoubleLinkEndpoint p.1.1,
        (d - mckayWormaldDoubleLinkCellDegree p.1.1 a.1.1) * d) *
          Fintype.card (Fin n × Fin d) =
        ((Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) * d -
          2 * ∑ v : Fin n,
            (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d) *
          Fintype.card (Fin n × Fin d) := by
    intro p
    have hloop' : mckayWormaldLoopPairCount p.1.1 = 0 := by
      rw [mckayWormaldConfigurationClass_loopCount_eq i p]
      exact hloop
    have htr' : mckayWormaldTripleLinkCount p.1.1 = 0 := by
      rw [mckayWormaldConfigurationClass_tripleLinkCount_eq i p]
      exact htriple
    rw [mckayWormaldDSwitching_cleanRawX2Term_eq_endpointCard_degreeSquare
      p.1.2 hloop' htr']
  have h1 :
      mckayWormaldDSwitchingForwardRawX2_p1p2_classAggregate i =
        ∑ p : mckayWormaldConfigurationClass i,
          ((Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) * d -
            2 * ∑ v : Fin n,
              (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d) *
            Fintype.card (Fin n × Fin d) := by
    rw [mckayWormaldDSwitchingForwardRawX2_p1p2_classAggregate_eq_doubleLinkCellDegree
      i hloop htriple]
    apply Finset.sum_congr rfl
    intro p hp
    exact hcommon p
  have h2 :
      mckayWormaldDSwitchingForwardRawX2_p2p4_classAggregate i =
        ∑ p : mckayWormaldConfigurationClass i,
          ((Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) * d -
            2 * ∑ v : Fin n,
              (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d) *
            Fintype.card (Fin n × Fin d) := by
    rw [mckayWormaldDSwitchingForwardRawX2_p2p4_classAggregate_eq_doubleLinkCellDegree
      i hloop htriple]
    apply Finset.sum_congr rfl
    intro p hp
    exact hcommon p
  have h3 :
      mckayWormaldDSwitchingForwardRawX2_p5p6_classAggregate i =
        ∑ p : mckayWormaldConfigurationClass i,
          ((Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) * d -
            2 * ∑ v : Fin n,
              (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d) *
            Fintype.card (Fin n × Fin d) := by
    rw [mckayWormaldDSwitchingForwardRawX2_p5p6_classAggregate_eq_doubleLinkCellDegree
      i hloop htriple]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hmate p.1.1]
    exact hcommon p
  have h4 :
      mckayWormaldDSwitchingForwardRawX2_p6p8_classAggregate i =
        ∑ p : mckayWormaldConfigurationClass i,
          ((Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) * d -
            2 * ∑ v : Fin n,
              (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d) *
            Fintype.card (Fin n × Fin d) := by
    rw [mckayWormaldDSwitchingForwardRawX2_p6p8_classAggregate_eq_doubleLinkCellDegree
      i hloop htriple]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hmate p.1.1]
    exact hcommon p
  rw [h1, h2, h3, h4]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  ring

/-- The bad initial choices over a clean class `C_{0,δ,0}` number at most
`|C| * 11 * (4δ) * d * (n * d - 4δ) + ∑ p, 4 * ((4δ * d - 2 * ∑ v, D_v ^ 2) * d * (n * d))`, the
four `X₂` cases being combined. -/
theorem mckayWormaldDSwitching_cleanBadChoiceAggregate_le_averaged
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
          mckayWormaldDSwitchingForwardBadChoice p.1.1 z}) ≤
      Fintype.card (mckayWormaldConfigurationClass i) *
          (11 * (4 * i.2.1.1) * d * (n * d - 4 * i.2.1.1)) +
        ∑ p : mckayWormaldConfigurationClass i,
          4 * ((4 * i.2.1.1 * d -
            2 * ∑ v : Fin n,
              (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
            (n * d)) := by
  have hactual :=
    mckayWormaldDSwitching_cleanBadChoiceAggregate_le_X1_add_rawX2
      i hloop htriple
  have hrawUnion :=
    mckayWormaldDSwitchingForwardRawX2_classAggregate_card_le i
  have hrawBranch :=
    mckayWormaldDSwitchingForwardRawX2_branchAggregate_eq_fourfold_endpointCard_degreeSquare
      i hloop htriple
  have hrawNorm :
      mckayWormaldDSwitchingForwardRawX2_classAggregate i ≤
        ∑ p : mckayWormaldConfigurationClass i,
          4 * ((4 * i.2.1.1 * d -
            2 * ∑ v : Fin n,
              (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
            (n * d)) := by
    calc
      mckayWormaldDSwitchingForwardRawX2_classAggregate i ≤
          mckayWormaldDSwitchingForwardRawX2_p1p2_classAggregate i +
            mckayWormaldDSwitchingForwardRawX2_p2p4_classAggregate i +
            mckayWormaldDSwitchingForwardRawX2_p5p6_classAggregate i +
            mckayWormaldDSwitchingForwardRawX2_p6p8_classAggregate i :=
        hrawUnion
      _ = ∑ p : mckayWormaldConfigurationClass i,
          4 * ((Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) * d -
            2 * ∑ v : Fin n,
              (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
            Fintype.card (Fin n × Fin d)) := hrawBranch
      _ = ∑ p : mckayWormaldConfigurationClass i,
          4 * ((4 * i.2.1.1 * d -
            2 * ∑ v : Fin n,
              (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
            (n * d)) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hendpoint :
            Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
              4 * i.2.1.1 := by
          calc
            Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
                4 * mckayWormaldDoubleLinkCount p.1.1 :=
              mckayWormaldDoubleLinkEndpoint_card p.1.1
            _ = 4 * i.2.1.1 := by
              rw [mckayWormaldConfigurationClass_doubleLinkCount_eq i p]
        simp [hendpoint, Fintype.card_prod]
  calc
    (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
            mckayWormaldDSwitchingForwardBadChoice p.1.1 z}) ≤
        Fintype.card (mckayWormaldConfigurationClass i) *
            (11 * (4 * i.2.1.1) * d *
              (n * d - 4 * i.2.1.1)) +
          mckayWormaldDSwitchingForwardRawX2_classAggregate i :=
      hactual
    _ ≤ Fintype.card (mckayWormaldConfigurationClass i) *
            (11 * (4 * i.2.1.1) * d *
              (n * d - 4 * i.2.1.1)) +
          ∑ p : mckayWormaldConfigurationClass i,
            4 * ((4 * i.2.1.1 * d -
              2 * ∑ v : Fin n,
                (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
              (n * d)) := by
      exact Nat.add_le_add_left hrawNorm _

/-- Lower bound on the valid forward switchings from a clean class: the candidate count minus
the bound of `mckayWormaldDSwitching_cleanBadChoiceAggregate_le_averaged`. -/
theorem mckayWormaldDSwitching_cleanForwardValidLabelAggregate_ge_averaged
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
      (Fintype.card (mckayWormaldConfigurationClass i) *
        (4 * i.2.1.1 * (n * d - 4 * i.2.1.1) ^ 2)) -
        (Fintype.card (mckayWormaldConfigurationClass i) *
            (11 * (4 * i.2.1.1) * d *
              (n * d - 4 * i.2.1.1)) +
          ∑ p : mckayWormaldConfigurationClass i,
            4 * ((4 * i.2.1.1 * d -
              2 * ∑ v : Fin n,
                (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
              (n * d))) ≤
      ∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {x : mckayWormaldDSwitchingLabel n d //
            mckayWormaldDSwitchingForwardPredicate p.1.1 x} := by
  have hterm :
      ∀ p : mckayWormaldConfigurationClass i,
        Fintype.card
            (mckayWormaldDSwitchingForwardInitialChoice p.1.1) ≤
          Fintype.card
              {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
                mckayWormaldDSwitchingForwardBadChoice p.1.1 z} +
            Fintype.card
              {x : mckayWormaldDSwitchingLabel n d //
                mckayWormaldDSwitchingForwardPredicate p.1.1 x} := by
    intro p
    have hcomp :
        Fintype.card
            {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
              ¬ mckayWormaldDSwitchingForwardBadChoice p.1.1 z} =
          Fintype.card
              (mckayWormaldDSwitchingForwardInitialChoice p.1.1) -
            Fintype.card
              {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
                mckayWormaldDSwitchingForwardBadChoice p.1.1 z} := by
      simp [Fintype.card_subtype_compl]
    have hvalid :=
      mckayWormaldDSwitching_forwardValidLabel_card_ge_exclusionComplement
        (p := p.1.1)
    omega
  have hsum :
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          (mckayWormaldDSwitchingForwardInitialChoice p.1.1)) ≤
        (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
              mckayWormaldDSwitchingForwardBadChoice p.1.1 z}) +
          ∑ p : mckayWormaldConfigurationClass i,
            Fintype.card
              {x : mckayWormaldDSwitchingLabel n d //
                mckayWormaldDSwitchingForwardPredicate p.1.1 x} := by
    calc
      (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            (mckayWormaldDSwitchingForwardInitialChoice p.1.1)) ≤
          ∑ p : mckayWormaldConfigurationClass i,
            (Fintype.card
                {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
                  mckayWormaldDSwitchingForwardBadChoice p.1.1 z} +
              Fintype.card
                {x : mckayWormaldDSwitchingLabel n d //
                  mckayWormaldDSwitchingForwardPredicate p.1.1 x}) := by
        apply Finset.sum_le_sum
        intro p hp
        exact hterm p
      _ = (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
              mckayWormaldDSwitchingForwardBadChoice p.1.1 z}) +
          ∑ p : mckayWormaldConfigurationClass i,
            Fintype.card
              {x : mckayWormaldDSwitchingLabel n d //
                mckayWormaldDSwitchingForwardPredicate p.1.1 x} := by
        rw [Finset.sum_add_distrib]
  have hbad :=
    mckayWormaldDSwitching_cleanBadChoiceAggregate_le_averaged
      i hloop htriple
  have hsum' :
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          (mckayWormaldDSwitchingForwardInitialChoice p.1.1)) ≤
        Fintype.card (mckayWormaldConfigurationClass i) *
            (11 * (4 * i.2.1.1) * d *
              (n * d - 4 * i.2.1.1)) +
          ∑ p : mckayWormaldConfigurationClass i,
            4 * ((4 * i.2.1.1 * d -
              2 * ∑ v : Fin n,
                (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
              (n * d)) +
          ∑ p : mckayWormaldConfigurationClass i,
            Fintype.card
              {x : mckayWormaldDSwitchingLabel n d //
                mckayWormaldDSwitchingForwardPredicate p.1.1 x} := by
    calc
      (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            (mckayWormaldDSwitchingForwardInitialChoice p.1.1)) ≤
          (∑ p : mckayWormaldConfigurationClass i,
            Fintype.card
              {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
                mckayWormaldDSwitchingForwardBadChoice p.1.1 z}) +
          ∑ p : mckayWormaldConfigurationClass i,
            Fintype.card
              {x : mckayWormaldDSwitchingLabel n d //
                mckayWormaldDSwitchingForwardPredicate p.1.1 x} := hsum
      _ ≤
          (Fintype.card (mckayWormaldConfigurationClass i) *
              (11 * (4 * i.2.1.1) * d *
                (n * d - 4 * i.2.1.1)) +
            ∑ p : mckayWormaldConfigurationClass i,
              4 * ((4 * i.2.1.1 * d -
                2 * ∑ v : Fin n,
                  (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
                (n * d))) +
            ∑ p : mckayWormaldConfigurationClass i,
              Fintype.card
                {x : mckayWormaldDSwitchingLabel n d //
                  mckayWormaldDSwitchingForwardPredicate p.1.1 x} := by
        exact Nat.add_le_add_right hbad _
      _ = Fintype.card (mckayWormaldConfigurationClass i) *
              (11 * (4 * i.2.1.1) * d *
                (n * d - 4 * i.2.1.1)) +
            ∑ p : mckayWormaldConfigurationClass i,
              4 * ((4 * i.2.1.1 * d -
                2 * ∑ v : Fin n,
                  (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
                (n * d)) +
            ∑ p : mckayWormaldConfigurationClass i,
              Fintype.card
                {x : mckayWormaldDSwitchingLabel n d //
                  mckayWormaldDSwitchingForwardPredicate p.1.1 x} := by
        omega
  rw [← mckayWormaldDSwitching_cleanCandidateAggregate i hloop htriple]
  omega

/-- The averaged lower bound on valid forward switchings from `C_{0,δ,0}` is at most
`|C_{0,δ-1,0}| * (n * d * (d - 1)) ^ 2`: valid forward and reverse switchings correspond
bijectively, and each pairing in the smaller class has at most `(n * d * (d - 1)) ^ 2` reverse
initial choices. -/
theorem mckayWormaldDSwitching_cleanAdjacentClass_incidence_le_averaged
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
      (Fintype.card (mckayWormaldConfigurationClass i) *
        (4 * i.2.1.1 * (n * d - 4 * i.2.1.1) ^ 2)) -
        (Fintype.card (mckayWormaldConfigurationClass i) *
            (11 * (4 * i.2.1.1) * d *
              (n * d - 4 * i.2.1.1)) +
          ∑ p : mckayWormaldConfigurationClass i,
            4 * ((4 * i.2.1.1 * d -
              2 * ∑ v : Fin n,
                (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
              (n * d))) ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (n * d * (d - 1)) ^ 2 := by
  calc
      (Fintype.card (mckayWormaldConfigurationClass i) *
        (4 * i.2.1.1 * (n * d - 4 * i.2.1.1) ^ 2)) -
        (Fintype.card (mckayWormaldConfigurationClass i) *
            (11 * (4 * i.2.1.1) * d *
              (n * d - 4 * i.2.1.1)) +
          ∑ p : mckayWormaldConfigurationClass i,
            4 * ((4 * i.2.1.1 * d -
              2 * ∑ v : Fin n,
                (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
              (n * d))) ≤
        ∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {x : mckayWormaldDSwitchingLabel n d //
              mckayWormaldDSwitchingForwardPredicate p.1.1 x} :=
      mckayWormaldDSwitching_cleanForwardValidLabelAggregate_ge_averaged
        i hloop htriple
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

/-- The averaged lower bound on the number of valid forward `d`-switchings out of the class `i`
(truncated natural subtraction). -/
def mckayWormaldDSwitching_cleanAveragedForwardEndpoint
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  (Fintype.card (mckayWormaldConfigurationClass i) *
      (4 * i.2.1.1 * (n * d - 4 * i.2.1.1) ^ 2)) -
      (Fintype.card (mckayWormaldConfigurationClass i) *
          (11 * (4 * i.2.1.1) * d *
            (n * d - 4 * i.2.1.1)) +
        ∑ p : mckayWormaldConfigurationClass i,
          4 * ((4 * i.2.1.1 * d -
            2 * ∑ v : Fin n,
              (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
            (n * d)))

set_option maxHeartbeats 2400000 in
/-- The averaged forward lower bound is positive when `δ > 0`, the class is nonempty, `2 ≤ d`,
`n * d ≤ 2 * (n * d - 4δ)` and `2 * (11 * d + 4 * d ^ 2) ≤ n * d - 4δ`. -/
theorem mckayWormaldDSwitching_cleanAveragedForwardEndpoint_pos
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hd : 2 ≤ d)
    (hN : n * d ≤ 2 * (n * d - 4 * i.2.1.1))
    (hcap : 2 * (11 * d + 4 * d ^ 2) ≤ n * d - 4 * i.2.1.1) :
    0 < mckayWormaldDSwitching_cleanAveragedForwardEndpoint i := by
  let C : ℕ := Fintype.card (mckayWormaldConfigurationClass i)
  let delta : ℕ := i.2.1.1
  let N : ℕ := n * d
  let R : ℕ := N - 4 * delta
  let X : ℕ :=
    ∑ p : mckayWormaldConfigurationClass i,
      4 * ((4 * delta * d -
        2 * ∑ v : Fin n,
          (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d * N)
  have hC : 0 < C := by simpa [C] using hcard
  have hdelta : 0 < delta := by simpa [delta] using hi
  have hN' : N ≤ 2 * R := by simpa [N, R, delta] using hN
  have hcap' : 2 * (11 * d + 4 * d ^ 2) ≤ R := by
    simpa [N, R, delta] using hcap
  have hcpos : 0 < 11 * d + 4 * d ^ 2 := by positivity
  have hRlarge : 11 * d + 8 * d ^ 2 < R := by
    nlinarith
  have hRpos : 0 < R := by
    have htwo : 0 < 2 * (11 * d + 4 * d ^ 2) :=
      Nat.mul_pos (by decide) hcpos
    exact lt_of_lt_of_le htwo hcap'
  have hX2 :
      X ≤ C * (4 * (4 * delta * d) * d * N) := by
    calc
      X ≤ ∑ p : mckayWormaldConfigurationClass i,
          4 * ((4 * delta * d) * d * N) := by
        apply Finset.sum_le_sum
        intro p hp
        apply Nat.mul_le_mul_left
        simpa [Nat.mul_assoc] using
          (Nat.mul_le_mul_right (d * N)
            (Nat.sub_le
              (4 * delta * d)
              (2 * ∑ v : Fin n,
                (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2)))
      _ = C * (4 * (4 * delta * d) * d * N) := by
        rw [Finset.sum_const]
        change Fintype.card (mckayWormaldConfigurationClass i) *
              (4 * ((4 * delta * d) * d * N)) =
            C * (4 * (4 * delta * d) * d * N)
        rw [show C = Fintype.card (mckayWormaldConfigurationClass i) by rfl]
        ring
  have hX' :
      X ≤ C * (4 * delta) * (8 * d ^ 2) * R := by
    calc
      X ≤ C * (4 * (4 * delta * d) * d * N) := hX2
      _ ≤ C * (4 * (4 * delta * d) * d * (2 * R)) := by
        simpa [Nat.mul_assoc] using
          (Nat.mul_le_mul_left
            (C * (4 * (4 * delta * d) * d)) hN')
      _ = C * (4 * delta) * (8 * d ^ 2) * R := by ring
  have hbase :
      (11 * d + 8 * d ^ 2) * R < R * R :=
    Nat.mul_lt_mul_of_pos_right hRlarge hRpos
  have hfactorPos : 0 < C * (4 * delta) :=
    Nat.mul_pos hC (Nat.mul_pos (show 0 < 4 by decide) hdelta)
  have hbad :
      C * (4 * delta) * (11 * d + 8 * d ^ 2) * R <
        C * (4 * delta) * R * R := by
    have hfactor :=
      Nat.mul_lt_mul_of_pos_left hbase hfactorPos
    simpa [Nat.mul_assoc] using hfactor
  have hsum :
      C * (11 * (4 * delta) * d * R) + X ≤
        C * (4 * delta) * (11 * d + 8 * d ^ 2) * R := by
    calc
      C * (11 * (4 * delta) * d * R) + X ≤
          C * (11 * (4 * delta) * d * R) +
            C * (4 * delta) * (8 * d ^ 2) * R :=
        Nat.add_le_add_left hX' _
      _ = C * (4 * delta) * (11 * d + 8 * d ^ 2) * R := by ring
  have hbad' :
      C * (11 * (4 * delta) * d * R) + X <
        C * (4 * delta) * R ^ 2 := by
    apply lt_of_le_of_lt hsum
    calc
      C * (4 * delta) * (11 * d + 8 * d ^ 2) * R <
          C * (4 * delta) * R * R := hbad
      _ = C * (4 * delta) * R ^ 2 := by ring
  have hendpoint :
      0 < C * (4 * delta) * R ^ 2 -
        (C * (11 * (4 * delta) * d * R) + X) :=
    Nat.sub_pos_of_lt hbad'
  simpa [mckayWormaldDSwitching_cleanAveragedForwardEndpoint,
    C, delta, N, R, X, Nat.mul_assoc] using hendpoint

set_option maxHeartbeats 2400000 in
/-- Upper half of Lemma 4.4: if the averaged forward lower bound `A` is positive, then
`|C_{0,δ,0}| / |C_{0,δ-1,0}| ≤ |C_{0,δ,0}| * (n * d * (d - 1)) ^ 2 / A`. -/
theorem mckayWormaldDSwitching_cleanAdjacentClass_ratio_le_averaged
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0)
    (hA : 0 < mckayWormaldDSwitching_cleanAveragedForwardEndpoint i) :
    ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ)) ≤
      ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
        (((n * d * (d - 1)) ^ 2 : ℕ) : ℝ)) /
        (mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℝ) := by
  have hinc :
      mckayWormaldDSwitching_cleanAveragedForwardEndpoint i ≤
        Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) *
          (n * d * (d - 1)) ^ 2 := by
    simpa [mckayWormaldDSwitching_cleanAveragedForwardEndpoint] using
      (mckayWormaldDSwitching_cleanAdjacentClass_incidence_le_averaged
        i hi hloop htriple)
  have hprod :
      0 <
        Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) *
          (n * d * (d - 1)) ^ 2 :=
    lt_of_lt_of_le hA hinc
  have hP :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) :=
    Nat.pos_of_mul_pos_right hprod
  have hincR :
      (mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℝ) ≤
      (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ) *
        (((n * d * (d - 1)) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hinc
  have hAreal :
      (0 : ℝ) <
        (mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℝ) := by
    exact_mod_cast hA
  have hC :
      0 ≤ (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) :=
    Nat.cast_nonneg _
  apply (le_div_iff₀ hAreal).2
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by exact_mod_cast hP : (0 : ℝ) <
      (Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) : ℝ))).2
  have hscaled := mul_le_mul_of_nonneg_left hincR hC
  nlinarith

/-- The degrees of the graph of double links sum to twice the number of double links. -/
theorem mckayWormaldDoubleLinkCellDegree_sum_eq_two_mul_count
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    ∑ v : Fin n, mckayWormaldDoubleLinkCellDegree p v =
      2 * mckayWormaldDoubleLinkCount p := by
  let e :
      (Σ v : Fin n, {w : Fin n //
        v ≠ w ∧ pairingCellMultiplicity p w v = 2}) ≃
      mckayWormaldOrderedDoubleLinkIndex p :=
    { toFun := fun z =>
        ⟨(z.1, z.2.1), by
          constructor
          · exact z.2.2.1
          · rw [mckayWormald_pairingCellMultiplicity_comm p z.1 z.2.1]
            exact z.2.2.2⟩
      invFun := fun z =>
        ⟨z.1.1, ⟨z.1.2, z.2.1, by
          rw [mckayWormald_pairingCellMultiplicity_comm p z.1.2 z.1.1]
          exact z.2.2⟩⟩
      left_inv := by
        rintro ⟨v, w⟩
        rfl
      right_inv := by
        intro z
        apply Subtype.ext
        rfl }
  have hsumcard :
      (∑ v : Fin n,
        Fintype.card {w : Fin n //
          v ≠ w ∧ pairingCellMultiplicity p w v = 2}) =
        Fintype.card
          (Σ v : Fin n, {w : Fin n //
            v ≠ w ∧ pairingCellMultiplicity p w v = 2}) := by
    rw [Fintype.card_sigma]
  have hcard :
      Fintype.card
          (Σ v : Fin n, {w : Fin n //
            v ≠ w ∧ pairingCellMultiplicity p w v = 2}) =
        Fintype.card (mckayWormaldOrderedDoubleLinkIndex p) :=
    Fintype.card_congr e
  have hcanonical :
      Fintype.card (mckayWormaldCanonicalDoubleLinkIndex p) =
        mckayWormaldDoubleLinkCount p := by
    unfold mckayWormaldCanonicalDoubleLinkIndex mckayWormaldDoubleLinkCount
    exact Fintype.card_of_subtype _ (by
      intro uv
      simp)
  calc
    ∑ v : Fin n, mckayWormaldDoubleLinkCellDegree p v =
        ∑ v : Fin n,
          Fintype.card {w : Fin n //
            v ≠ w ∧ pairingCellMultiplicity p w v = 2} := by
      rfl
    _ = Fintype.card
          (Σ v : Fin n, {w : Fin n //
            v ≠ w ∧ pairingCellMultiplicity p w v = 2}) := hsumcard
    _ = Fintype.card (mckayWormaldOrderedDoubleLinkIndex p) := hcard
    _ = Fintype.card
          (mckayWormaldCanonicalDoubleLinkIndex p ⊕
            mckayWormaldCanonicalDoubleLinkIndex p) :=
      Fintype.card_congr (mckayWormaldOrderedDoubleLinkIndexEquiv p)
    _ = 2 * mckayWormaldDoubleLinkCount p := by
      simp [Fintype.card_sum, hcanonical]
      omega

/-- `∑ v, D_v ^ 2 = ∑ v, D_v * (D_v - 1) + 2 * (number of double links)`: the second moment of
the double-link degrees is the factorial moment plus the first moment.  Used in the averaged `X₂`
correction of Lemma 4.4. -/
theorem mckayWormaldDoubleLinkCellDegree_square_sum_eq_factorial_add_count
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    ∑ v : Fin n, (mckayWormaldDoubleLinkCellDegree p v)^2 =
      (∑ v : Fin n,
        mckayWormaldDoubleLinkCellDegree p v *
          (mckayWormaldDoubleLinkCellDegree p v - 1)) +
        2 * mckayWormaldDoubleLinkCount p := by
  have hinc := mckayWormaldDoubleLinkCellDegree_sum_eq_two_mul_count p
  have hpoint : ∀ v : Fin n,
      mckayWormaldDoubleLinkCellDegree p v *
          (mckayWormaldDoubleLinkCellDegree p v - 1) +
        mckayWormaldDoubleLinkCellDegree p v =
      (mckayWormaldDoubleLinkCellDegree p v)^2 := by
    intro v
    rw [Nat.mul_sub_left_distrib, Nat.mul_one,
      Nat.sub_add_cancel (Nat.le_mul_self _), pow_two]
  calc
    ∑ v : Fin n, (mckayWormaldDoubleLinkCellDegree p v)^2 =
        ∑ v : Fin n,
          (mckayWormaldDoubleLinkCellDegree p v *
            (mckayWormaldDoubleLinkCellDegree p v - 1) +
              mckayWormaldDoubleLinkCellDegree p v) := by
      apply Finset.sum_congr rfl
      intro v hv
      exact (hpoint v).symm
    _ = (∑ v : Fin n,
          mckayWormaldDoubleLinkCellDegree p v *
            (mckayWormaldDoubleLinkCellDegree p v - 1)) +
          ∑ v : Fin n, mckayWormaldDoubleLinkCellDegree p v := by
      rw [Finset.sum_add_distrib]
    _ = (∑ v : Fin n,
          mckayWormaldDoubleLinkCellDegree p v *
            (mckayWormaldDoubleLinkCellDegree p v - 1)) +
          2 * mckayWormaldDoubleLinkCount p := by
      rw [hinc]

/-- The averaged forward lower bound written with the factorial moment
`∑ v, D_v * (D_v - 1)` in place of `∑ v, D_v ^ 2`. -/
theorem mckayWormaldDSwitching_cleanAveragedForwardEndpoint_eq_factorialMoment
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    mckayWormaldDSwitching_cleanAveragedForwardEndpoint i =
      (Fintype.card (mckayWormaldConfigurationClass i) *
          (4 * i.2.1.1 * (n * d - 4 * i.2.1.1) ^ 2)) -
        (Fintype.card (mckayWormaldConfigurationClass i) *
            (11 * (4 * i.2.1.1) * d *
              (n * d - 4 * i.2.1.1)) +
          ∑ p : mckayWormaldConfigurationClass i,
            4 * ((4 * i.2.1.1 * d -
              2 * ((∑ v : Fin n,
                mckayWormaldDoubleLinkCellDegree p.1.1 v *
                  (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1)) +
                2 * i.2.1.1)) * d * (n * d))) := by
  have hsum :
      (∑ p : mckayWormaldConfigurationClass i,
        4 * ((4 * i.2.1.1 * d -
          2 * ∑ v : Fin n,
            (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
          (n * d))) =
        ∑ p : mckayWormaldConfigurationClass i,
          4 * ((4 * i.2.1.1 * d -
            2 * ((∑ v : Fin n,
              mckayWormaldDoubleLinkCellDegree p.1.1 v *
                (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1)) +
              2 * i.2.1.1)) * d * (n * d)) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hsq :=
      mckayWormaldDoubleLinkCellDegree_square_sum_eq_factorial_add_count
        p.1.1
    rw [hsq, mckayWormaldConfigurationClass_doubleLinkCount_eq i p]
  unfold mckayWormaldDSwitching_cleanAveragedForwardEndpoint
  rw [hsum]

/-- The four raw `X₂` case bounds over a clean class, written with the factorial moment
`∑ v, D_v * (D_v - 1)` of the double-link graph. -/
theorem mckayWormaldDSwitchingForwardRawX2_branchAggregate_eq_fourfold_endpointCard_factorial
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    mckayWormaldDSwitchingForwardRawX2_p1p2_classAggregate i +
        mckayWormaldDSwitchingForwardRawX2_p2p4_classAggregate i +
        mckayWormaldDSwitchingForwardRawX2_p5p6_classAggregate i +
        mckayWormaldDSwitchingForwardRawX2_p6p8_classAggregate i =
      ∑ p : mckayWormaldConfigurationClass i,
        4 * ((4 * i.2.1.1 * d -
          2 * ((∑ v : Fin n,
            mckayWormaldDoubleLinkCellDegree p.1.1 v *
              (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1)) +
            2 * i.2.1.1)) * d *
          Fintype.card (Fin n × Fin d)) := by
  rw [mckayWormaldDSwitchingForwardRawX2_branchAggregate_eq_fourfold_endpointCard_degreeSquare
    i hloop htriple]
  apply Finset.sum_congr rfl
  intro p hp
  have hcard :
      Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
        4 * i.2.1.1 := by
    calc
      Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
          4 * mckayWormaldDoubleLinkCount p.1.1 :=
        mckayWormaldDoubleLinkEndpoint_card p.1.1
      _ = 4 * i.2.1.1 := by
        rw [mckayWormaldConfigurationClass_doubleLinkCount_eq i p]
  have hinc :
      ∑ v : Fin n, mckayWormaldDoubleLinkCellDegree p.1.1 v =
        2 * i.2.1.1 := by
    rw [mckayWormaldDoubleLinkCellDegree_sum_eq_two_mul_count]
    rw [mckayWormaldConfigurationClass_doubleLinkCount_eq i p]
  have hpoint : ∀ v : Fin n,
      mckayWormaldDoubleLinkCellDegree p.1.1 v *
          (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1) +
        mckayWormaldDoubleLinkCellDegree p.1.1 v =
      (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2 := by
    intro v
    rw [Nat.mul_sub_left_distrib, Nat.mul_one,
      Nat.sub_add_cancel (Nat.le_mul_self _), pow_two]
  have hfactorial :
      (∑ v : Fin n,
        mckayWormaldDoubleLinkCellDegree p.1.1 v *
          (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1)) +
        ∑ v : Fin n, mckayWormaldDoubleLinkCellDegree p.1.1 v =
      ∑ v : Fin n, (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    exact hpoint v
  have hsq :
      ∑ v : Fin n, (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2 =
        (∑ v : Fin n,
          mckayWormaldDoubleLinkCellDegree p.1.1 v *
            (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1)) +
          2 * i.2.1.1 := by
    rw [← hfactorial, hinc]
  rw [hcard, hsq]

/-- Ordered paths of length two in the graph of double links: a center cell together with two
distinct neighbours. Their number is the factorial moment `∑ v, D_v * (D_v - 1)`. -/
def mckayWormaldAdjacentDoubleLinkWitness
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :=
  Σ v : Fin n,
    Σ w : {w : Fin n //
      v ≠ w ∧ pairingCellMultiplicity p w v = 2},
      {x : {x : Fin n //
        v ≠ x ∧ pairingCellMultiplicity p x v = 2} // x ≠ w}

noncomputable instance mckayWormaldAdjacentDoubleLinkWitness_fintype
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldAdjacentDoubleLinkWitness p) := by
  unfold mckayWormaldAdjacentDoubleLinkWitness
  infer_instance

theorem mckayWormaldAdjacentDoubleLinkWitness_card
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card (mckayWormaldAdjacentDoubleLinkWitness p) =
      ∑ v : Fin n,
        mckayWormaldDoubleLinkCellDegree p v *
          (mckayWormaldDoubleLinkCellDegree p v - 1) := by
  unfold mckayWormaldAdjacentDoubleLinkWitness
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Fintype.card_sigma]
  have hcard : ∀ w : {w : Fin n //
      v ≠ w ∧ pairingCellMultiplicity p w v = 2},
      Fintype.card {x : {x : Fin n //
        v ≠ x ∧ pairingCellMultiplicity p x v = 2} // x ≠ w} =
        Fintype.card {x : Fin n //
          v ≠ x ∧ pairingCellMultiplicity p x v = 2} - 1 := by
    intro w
    have h :=
      Fintype.card_subtype_compl
        (α := {x : Fin n //
          v ≠ x ∧ pairingCellMultiplicity p x v = 2})
        (fun x => x = w)
    rw [Fintype.card_subtype_eq w] at h
    exact h
  rw [Finset.sum_congr rfl (fun w hw => hcard w)]
  rw [Finset.sum_const_nat
    (m := Fintype.card {x : Fin n //
      v ≠ x ∧ pairingCellMultiplicity p x v = 2} - 1) (by
      intro w hw
      rfl)]
  simp [mckayWormaldDoubleLinkCellDegree]

/-- A bound for the auxiliary predicate `mckayWormaldDSwitchingForwardRawX3Legacy` (the cells
of `p1` and `p4` are joined by a double link).  The paper's `X₃` family is bounded in
`mckayWormaldDSwitchingForwardRawX3_card_le`. -/
theorem mckayWormaldDSwitchingForwardRawX3Legacy_card_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (hloop : mckayWormaldLoopPairCount p = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX3Legacy z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
        (Fintype.card (mckayWormaldOrderedDoubleLinkIndex p) * d ^ 2) := by
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX3Legacy z} →
      mckayWormaldDoubleLinkEndpoint p ×
        (mckayWormaldOrderedDoubleLinkIndex p × (Fin d × Fin d)) :=
    fun z =>
      let x := z.1.2.1.1
      let y := z.1.2.1.2
      (z.1.1,
        (⟨(x.1, y.1), by
          have hcond : pairingCellMultiplicity p x.1 y.1 = 2 := by
            simpa [mckayWormaldDSwitchingForwardRawX3Legacy,
              mckayWormaldDSwitchingForwardRawLabel, x, y] using z.2
          have hne : x.1 ≠ y.1 := by
            intro hxy
            have hdiag : pairingCellMultiplicity p y.1 y.1 = 2 := by
              simpa [hxy] using hcond
            have hzero :=
              mckayWormald_loopCellMultiplicity_eq_zero_of_loopPairCount_eq_zero
                hloop y.1
            rw [hzero] at hdiag
            omega
          exact ⟨hne, hcond⟩⟩,
          (x.2, y.2)))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have ha : x.1.1 = y.1.1 :=
      congrArg
        (fun q :
          mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldOrderedDoubleLinkIndex p × (Fin d × Fin d)) => q.1) h
    have hxcell : x.1.2.1.1.1 = y.1.2.1.1.1 :=
      congrArg
        (fun q :
          mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldOrderedDoubleLinkIndex p × (Fin d × Fin d)) =>
          q.2.1.1.1) h
    have hycell : x.1.2.1.2.1 = y.1.2.1.2.1 :=
      congrArg
        (fun q :
          mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldOrderedDoubleLinkIndex p × (Fin d × Fin d)) =>
          q.2.1.1.2) h
    have hxport : x.1.2.1.1.2 = y.1.2.1.1.2 :=
      congrArg
        (fun q :
          mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldOrderedDoubleLinkIndex p × (Fin d × Fin d)) =>
          q.2.2.1) h
    have hyport : x.1.2.1.2.2 = y.1.2.1.2.2 :=
      congrArg
        (fun q :
          mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldOrderedDoubleLinkIndex p × (Fin d × Fin d)) =>
          q.2.2.2) h
    have hxpoint : x.1.2.1.1 = y.1.2.1.1 :=
      Prod.ext hxcell hxport
    have hypoint : x.1.2.1.2 = y.1.2.1.2 :=
      Prod.ext hycell hyport
    apply Subtype.ext
    apply Sigma.ext ha
    apply (Subtype.heq_iff_coe_eq (fun v => by rw [ha])).2
    exact Prod.ext hxpoint hypoint
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX3Legacy z} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldOrderedDoubleLinkIndex p × (Fin d × Fin d))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
          (Fintype.card (mckayWormaldOrderedDoubleLinkIndex p) * d ^ 2) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

/-- The class sum for the auxiliary predicate `mckayWormaldDSwitchingForwardRawX3Legacy` is at
most `|C| * 8 * δ ^ 2 * d ^ 2`.  The class sum for the paper's `X₃` family is
`mckayWormaldDSwitchingForwardRawX3_classAggregate_le`. -/
theorem mckayWormaldDSwitchingForwardRawX3Legacy_classAggregate_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
          mckayWormaldDSwitchingForwardRawX3Legacy z}) ≤
      Fintype.card (mckayWormaldConfigurationClass i) *
        (8 * i.2.1.1 ^ 2 * d ^ 2) := by
  have hordered :
      ∀ p : mckayWormaldConfigurationClass i,
        Fintype.card (mckayWormaldOrderedDoubleLinkIndex p.1.1) =
          2 * i.2.1.1 := by
    intro p
    have hfiber :
        ∀ uv : mckayWormaldOrderedDoubleLinkIndex p.1.1,
          Fintype.card (pairingCellFiber p.1.1 uv.1.1 uv.1.2) = 2 := by
      intro uv
      change pairingCellMultiplicity p.1.1 uv.1.1 uv.1.2 = 2
      exact uv.2.2
    have hsigma :
        Fintype.card (mckayWormaldDoubleLinkEndpointSigma p.1.1) =
          2 * Fintype.card (mckayWormaldOrderedDoubleLinkIndex p.1.1) := by
      unfold mckayWormaldDoubleLinkEndpointSigma
      rw [Fintype.card_sigma]
      simp_rw [hfiber]
      simp [Nat.mul_comm]
    have hequiv :
        Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
          Fintype.card (mckayWormaldDoubleLinkEndpointSigma p.1.1) :=
      Fintype.card_congr (mckayWormaldDoubleLinkEndpointCellEquiv p.1.1)
    have heq :
        2 * Fintype.card (mckayWormaldOrderedDoubleLinkIndex p.1.1) =
          4 * mckayWormaldDoubleLinkCount p.1.1 := by
      calc
        2 * Fintype.card (mckayWormaldOrderedDoubleLinkIndex p.1.1) =
            Fintype.card (mckayWormaldDoubleLinkEndpointSigma p.1.1) :=
          hsigma.symm
        _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) :=
          hequiv.symm
        _ = 4 * mckayWormaldDoubleLinkCount p.1.1 :=
          mckayWormaldDoubleLinkEndpoint_card p.1.1
    have hcount := mckayWormaldConfigurationClass_doubleLinkCount_eq i p
    omega
  have hterm : ∀ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
          mckayWormaldDSwitchingForwardRawX3Legacy z} ≤
        8 * i.2.1.1 ^ 2 * d ^ 2 := by
    intro p
    have hloop' : mckayWormaldLoopPairCount p.1.1 = 0 := by
      rw [mckayWormaldConfigurationClass_loopCount_eq i p]
      exact hloop
    have hendpoint :
        Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
          4 * i.2.1.1 := by
      calc
        Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
            4 * mckayWormaldDoubleLinkCount p.1.1 :=
          mckayWormaldDoubleLinkEndpoint_card p.1.1
        _ = 4 * i.2.1.1 := by
          rw [mckayWormaldConfigurationClass_doubleLinkCount_eq i p]
    have hX3 := mckayWormaldDSwitchingForwardRawX3Legacy_card_le p.1.1 hloop'
    rw [hendpoint, hordered p] at hX3
    calc
      Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX3Legacy z} ≤
          (4 * i.2.1.1) * (2 * i.2.1.1 * d ^ 2) := hX3
      _ = 8 * i.2.1.1 ^ 2 * d ^ 2 := by ring
  calc
    (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX3Legacy z}) ≤
        ∑ _p : mckayWormaldConfigurationClass i,
          8 * i.2.1.1 ^ 2 * d ^ 2 := by
      apply Finset.sum_le_sum
      intro p hp
      exact hterm p
    _ = Fintype.card (mckayWormaldConfigurationClass i) *
        (8 * i.2.1.1 ^ 2 * d ^ 2) := by
      simp

/-- The `X₃` raw candidates number at most `2 * E * (E * n * d)`, where `E` is the number of
double-link endpoints: such a candidate is determined by the selected double-link endpoint, an
endpoint of the double link carrying the external link, and the remaining free point.  The two
alternatives of `X₃` are counted separately. -/
theorem mckayWormaldDSwitchingForwardRawX3_card_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX3 z} ≤
      2 * (Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
        (Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
          Fintype.card (Fin n × Fin d))) := by
  have hfirst :
      Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingSixCellsDistinct
                (mckayWormaldDSwitchingForwardRawLabel z).p1
                (mckayWormaldDSwitchingForwardRawLabel z).p2
                (mckayWormaldDSwitchingForwardRawLabel z).p3
                (mckayWormaldDSwitchingForwardRawLabel z).p4
                (mckayWormaldDSwitchingForwardRawLabel z).p5
                (mckayWormaldDSwitchingForwardRawLabel z).p6
                (mckayWormaldDSwitchingForwardRawLabel z).p7
                (mckayWormaldDSwitchingForwardRawLabel z).p8 ∧
              pairingCellMultiplicity p
                (mckayWormaldDSwitchingForwardRawLabel z).p1.1
                (mckayWormaldDSwitchingForwardRawLabel z).p5.1 = 2} ≤
        Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
          (Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
            Fintype.card (Fin n × Fin d)) := by
    let f :
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingSixCellsDistinct
                (mckayWormaldDSwitchingForwardRawLabel z).p1
                (mckayWormaldDSwitchingForwardRawLabel z).p2
                (mckayWormaldDSwitchingForwardRawLabel z).p3
                (mckayWormaldDSwitchingForwardRawLabel z).p4
                (mckayWormaldDSwitchingForwardRawLabel z).p5
                (mckayWormaldDSwitchingForwardRawLabel z).p6
                (mckayWormaldDSwitchingForwardRawLabel z).p7
                (mckayWormaldDSwitchingForwardRawLabel z).p8 ∧
              pairingCellMultiplicity p
                (mckayWormaldDSwitchingForwardRawLabel z).p1.1
                (mckayWormaldDSwitchingForwardRawLabel z).p5.1 = 2} →
          mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d)) :=
      fun z =>
        let x := mckayWormaldDSwitchingForwardRawLabel z.1
        let hcell := mckayWormaldDSwitchingSixCellsDistinct_ne
          z.2.1 (i := 0) (j := 3) (by decide)
        let hcell' : x.p1.1 ≠ (p.1 x.p1).1 := by
          simpa [x, mckayWormaldDSwitchingForwardRawLabel,
            mckayWormaldDSwitchingCellMap] using hcell
        let hmult : pairingCellMultiplicity p x.p1.1 (p.1 x.p1).1 = 2 := by
          simpa [x, mckayWormaldDSwitchingForwardRawLabel] using z.2.2
        (z.1.1, (⟨x.p1, hcell', hmult⟩, x.p4))
    have hf : Function.Injective f := by
      intro z w h
      have ha : z.1.1 = w.1.1 := congrArg Prod.fst h
      have he :
          (mckayWormaldDSwitchingForwardRawLabel z.1).p1 =
            (mckayWormaldDSwitchingForwardRawLabel w.1).p1 := by
        have hh := congrArg (fun q => q.2.1) h
        exact congrArg Subtype.val hh
      have hy :
          (mckayWormaldDSwitchingForwardRawLabel z.1).p4 =
            (mckayWormaldDSwitchingForwardRawLabel w.1).p4 := by
        exact congrArg (fun q => q.2.2) h
      apply Subtype.ext
      apply Sigma.ext ha
      apply (Subtype.heq_iff_coe_eq (fun v => by rw [ha])).2
      apply Prod.ext
      · exact he
      · exact hy
    calc
      Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingSixCellsDistinct
                (mckayWormaldDSwitchingForwardRawLabel z).p1
                (mckayWormaldDSwitchingForwardRawLabel z).p2
                (mckayWormaldDSwitchingForwardRawLabel z).p3
                (mckayWormaldDSwitchingForwardRawLabel z).p4
                (mckayWormaldDSwitchingForwardRawLabel z).p5
                (mckayWormaldDSwitchingForwardRawLabel z).p6
                (mckayWormaldDSwitchingForwardRawLabel z).p7
                (mckayWormaldDSwitchingForwardRawLabel z).p8 ∧
              pairingCellMultiplicity p
                (mckayWormaldDSwitchingForwardRawLabel z).p1.1
                (mckayWormaldDSwitchingForwardRawLabel z).p5.1 = 2} ≤
          Fintype.card
            (mckayWormaldDoubleLinkEndpoint p ×
              (mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d))) :=
        Fintype.card_le_of_injective f hf
      _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
          (Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
            Fintype.card (Fin n × Fin d)) := by simp
  have hsecond :
      Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingSixCellsDistinct
                (mckayWormaldDSwitchingForwardRawLabel z).p1
                (mckayWormaldDSwitchingForwardRawLabel z).p2
                (mckayWormaldDSwitchingForwardRawLabel z).p3
                (mckayWormaldDSwitchingForwardRawLabel z).p4
                (mckayWormaldDSwitchingForwardRawLabel z).p5
                (mckayWormaldDSwitchingForwardRawLabel z).p6
                (mckayWormaldDSwitchingForwardRawLabel z).p7
                (mckayWormaldDSwitchingForwardRawLabel z).p8 ∧
              pairingCellMultiplicity p
                (mckayWormaldDSwitchingForwardRawLabel z).p4.1
                (mckayWormaldDSwitchingForwardRawLabel z).p8.1 = 2} ≤
        Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
          (Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
            Fintype.card (Fin n × Fin d)) := by
    let f :
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingSixCellsDistinct
                (mckayWormaldDSwitchingForwardRawLabel z).p1
                (mckayWormaldDSwitchingForwardRawLabel z).p2
                (mckayWormaldDSwitchingForwardRawLabel z).p3
                (mckayWormaldDSwitchingForwardRawLabel z).p4
                (mckayWormaldDSwitchingForwardRawLabel z).p5
                (mckayWormaldDSwitchingForwardRawLabel z).p6
                (mckayWormaldDSwitchingForwardRawLabel z).p7
                (mckayWormaldDSwitchingForwardRawLabel z).p8 ∧
              pairingCellMultiplicity p
                (mckayWormaldDSwitchingForwardRawLabel z).p4.1
                (mckayWormaldDSwitchingForwardRawLabel z).p8.1 = 2} →
          mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d)) :=
      fun z =>
        let x := mckayWormaldDSwitchingForwardRawLabel z.1
        let hcell := mckayWormaldDSwitchingSixCellsDistinct_ne
          z.2.1 (i := 2) (j := 5) (by decide)
        let hcell' : x.p4.1 ≠ (p.1 x.p4).1 := by
          simpa [x, mckayWormaldDSwitchingForwardRawLabel,
            mckayWormaldDSwitchingCellMap] using hcell
        let hmult : pairingCellMultiplicity p x.p4.1 (p.1 x.p4).1 = 2 := by
          simpa [x, mckayWormaldDSwitchingForwardRawLabel] using z.2.2
        (z.1.1, (⟨x.p4, hcell', hmult⟩, x.p1))
    have hf : Function.Injective f := by
      intro z w h
      have ha : z.1.1 = w.1.1 := congrArg Prod.fst h
      have he :
          (mckayWormaldDSwitchingForwardRawLabel z.1).p4 =
            (mckayWormaldDSwitchingForwardRawLabel w.1).p4 := by
        have hh := congrArg (fun q => q.2.1) h
        exact congrArg Subtype.val hh
      have hy :
          (mckayWormaldDSwitchingForwardRawLabel z.1).p1 =
            (mckayWormaldDSwitchingForwardRawLabel w.1).p1 := by
        exact congrArg (fun q => q.2.2) h
      apply Subtype.ext
      apply Sigma.ext ha
      apply (Subtype.heq_iff_coe_eq (fun v => by rw [ha])).2
      apply Prod.ext
      · exact hy
      · exact he
    calc
      Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingSixCellsDistinct
                (mckayWormaldDSwitchingForwardRawLabel z).p1
                (mckayWormaldDSwitchingForwardRawLabel z).p2
                (mckayWormaldDSwitchingForwardRawLabel z).p3
                (mckayWormaldDSwitchingForwardRawLabel z).p4
                (mckayWormaldDSwitchingForwardRawLabel z).p5
                (mckayWormaldDSwitchingForwardRawLabel z).p6
                (mckayWormaldDSwitchingForwardRawLabel z).p7
                (mckayWormaldDSwitchingForwardRawLabel z).p8 ∧
              pairingCellMultiplicity p
                (mckayWormaldDSwitchingForwardRawLabel z).p4.1
                (mckayWormaldDSwitchingForwardRawLabel z).p8.1 = 2} ≤
          Fintype.card
            (mckayWormaldDoubleLinkEndpoint p ×
              (mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d))) :=
        Fintype.card_le_of_injective f hf
      _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
          (Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
            Fintype.card (Fin n × Fin d)) := by simp
  have hcard := Fintype.card_subtype_or
    (fun z : mckayWormaldDSwitchingForwardRawCandidateChoice p =>
      mckayWormaldDSwitchingSixCellsDistinct
          (mckayWormaldDSwitchingForwardRawLabel z).p1
          (mckayWormaldDSwitchingForwardRawLabel z).p2
          (mckayWormaldDSwitchingForwardRawLabel z).p3
          (mckayWormaldDSwitchingForwardRawLabel z).p4
          (mckayWormaldDSwitchingForwardRawLabel z).p5
          (mckayWormaldDSwitchingForwardRawLabel z).p6
          (mckayWormaldDSwitchingForwardRawLabel z).p7
          (mckayWormaldDSwitchingForwardRawLabel z).p8 ∧
        pairingCellMultiplicity p
          (mckayWormaldDSwitchingForwardRawLabel z).p1.1
          (mckayWormaldDSwitchingForwardRawLabel z).p5.1 = 2)
    (fun z : mckayWormaldDSwitchingForwardRawCandidateChoice p =>
      mckayWormaldDSwitchingSixCellsDistinct
          (mckayWormaldDSwitchingForwardRawLabel z).p1
          (mckayWormaldDSwitchingForwardRawLabel z).p2
          (mckayWormaldDSwitchingForwardRawLabel z).p3
          (mckayWormaldDSwitchingForwardRawLabel z).p4
          (mckayWormaldDSwitchingForwardRawLabel z).p5
          (mckayWormaldDSwitchingForwardRawLabel z).p6
          (mckayWormaldDSwitchingForwardRawLabel z).p7
          (mckayWormaldDSwitchingForwardRawLabel z).p8 ∧
        pairingCellMultiplicity p
          (mckayWormaldDSwitchingForwardRawLabel z).p4.1
          (mckayWormaldDSwitchingForwardRawLabel z).p8.1 = 2)
  have hreindex :
      Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX3 z} =
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            (mckayWormaldDSwitchingSixCellsDistinct
                (mckayWormaldDSwitchingForwardRawLabel z).p1
                (mckayWormaldDSwitchingForwardRawLabel z).p2
                (mckayWormaldDSwitchingForwardRawLabel z).p3
                (mckayWormaldDSwitchingForwardRawLabel z).p4
                (mckayWormaldDSwitchingForwardRawLabel z).p5
                (mckayWormaldDSwitchingForwardRawLabel z).p6
                (mckayWormaldDSwitchingForwardRawLabel z).p7
                (mckayWormaldDSwitchingForwardRawLabel z).p8 ∧
              pairingCellMultiplicity p
                (mckayWormaldDSwitchingForwardRawLabel z).p1.1
                (mckayWormaldDSwitchingForwardRawLabel z).p5.1 = 2) ∨
            (mckayWormaldDSwitchingSixCellsDistinct
                (mckayWormaldDSwitchingForwardRawLabel z).p1
                (mckayWormaldDSwitchingForwardRawLabel z).p2
                (mckayWormaldDSwitchingForwardRawLabel z).p3
                (mckayWormaldDSwitchingForwardRawLabel z).p4
                (mckayWormaldDSwitchingForwardRawLabel z).p5
                (mckayWormaldDSwitchingForwardRawLabel z).p6
                (mckayWormaldDSwitchingForwardRawLabel z).p7
                (mckayWormaldDSwitchingForwardRawLabel z).p8 ∧
              pairingCellMultiplicity p
                (mckayWormaldDSwitchingForwardRawLabel z).p4.1
                (mckayWormaldDSwitchingForwardRawLabel z).p8.1 = 2)} := by
    let e :
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX3 z} ≃
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            (mckayWormaldDSwitchingSixCellsDistinct
                (mckayWormaldDSwitchingForwardRawLabel z).p1
                (mckayWormaldDSwitchingForwardRawLabel z).p2
                (mckayWormaldDSwitchingForwardRawLabel z).p3
                (mckayWormaldDSwitchingForwardRawLabel z).p4
                (mckayWormaldDSwitchingForwardRawLabel z).p5
                (mckayWormaldDSwitchingForwardRawLabel z).p6
                (mckayWormaldDSwitchingForwardRawLabel z).p7
                (mckayWormaldDSwitchingForwardRawLabel z).p8 ∧
              pairingCellMultiplicity p
                (mckayWormaldDSwitchingForwardRawLabel z).p1.1
                (mckayWormaldDSwitchingForwardRawLabel z).p5.1 = 2) ∨
            (mckayWormaldDSwitchingSixCellsDistinct
                (mckayWormaldDSwitchingForwardRawLabel z).p1
                (mckayWormaldDSwitchingForwardRawLabel z).p2
                (mckayWormaldDSwitchingForwardRawLabel z).p3
                (mckayWormaldDSwitchingForwardRawLabel z).p4
                (mckayWormaldDSwitchingForwardRawLabel z).p5
                (mckayWormaldDSwitchingForwardRawLabel z).p6
                (mckayWormaldDSwitchingForwardRawLabel z).p7
                (mckayWormaldDSwitchingForwardRawLabel z).p8 ∧
              pairingCellMultiplicity p
                (mckayWormaldDSwitchingForwardRawLabel z).p4.1
                (mckayWormaldDSwitchingForwardRawLabel z).p8.1 = 2)} :=
      { toFun := fun z => ⟨z.1, by
          simpa [mckayWormaldDSwitchingForwardRawX3, and_or_left] using z.2⟩
        invFun := fun z => ⟨z.1, by
          simpa [mckayWormaldDSwitchingForwardRawX3, and_or_left] using z.2⟩
        left_inv := by intro z; apply Subtype.ext; rfl
        right_inv := by intro z; apply Subtype.ext; rfl }
    exact Fintype.card_congr e
  rw [hreindex]
  calc
    _ ≤ Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingSixCellsDistinct
                (mckayWormaldDSwitchingForwardRawLabel z).p1
                (mckayWormaldDSwitchingForwardRawLabel z).p2
                (mckayWormaldDSwitchingForwardRawLabel z).p3
                (mckayWormaldDSwitchingForwardRawLabel z).p4
                (mckayWormaldDSwitchingForwardRawLabel z).p5
                (mckayWormaldDSwitchingForwardRawLabel z).p6
                (mckayWormaldDSwitchingForwardRawLabel z).p7
                (mckayWormaldDSwitchingForwardRawLabel z).p8 ∧
              pairingCellMultiplicity p
                (mckayWormaldDSwitchingForwardRawLabel z).p1.1
                (mckayWormaldDSwitchingForwardRawLabel z).p5.1 = 2} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingSixCellsDistinct
                (mckayWormaldDSwitchingForwardRawLabel z).p1
                (mckayWormaldDSwitchingForwardRawLabel z).p2
                (mckayWormaldDSwitchingForwardRawLabel z).p3
                (mckayWormaldDSwitchingForwardRawLabel z).p4
                (mckayWormaldDSwitchingForwardRawLabel z).p5
                (mckayWormaldDSwitchingForwardRawLabel z).p6
                (mckayWormaldDSwitchingForwardRawLabel z).p7
                (mckayWormaldDSwitchingForwardRawLabel z).p8 ∧
              pairingCellMultiplicity p
                (mckayWormaldDSwitchingForwardRawLabel z).p4.1
                (mckayWormaldDSwitchingForwardRawLabel z).p8.1 = 2} := hcard
    _ ≤ 2 * (Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
        (Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
          Fintype.card (Fin n × Fin d))) := by omega

/-- Summed over a configuration class `C_{ℓ,δ,t}`, the `X₃` raw candidates number at most
`|C| * 32 * δ ^ 2 * (n * d)`. -/
theorem mckayWormaldDSwitchingForwardRawX3_classAggregate_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
          mckayWormaldDSwitchingForwardRawX3 z}) ≤
      Fintype.card (mckayWormaldConfigurationClass i) *
        (32 * i.2.1.1 ^ 2 * (n * d)) := by
  have hterm : ∀ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
          mckayWormaldDSwitchingForwardRawX3 z} ≤
        32 * i.2.1.1 ^ 2 * (n * d) := by
    intro p
    have hendpoint :
        Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
          4 * i.2.1.1 := by
      calc
        Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
            4 * mckayWormaldDoubleLinkCount p.1.1 :=
          mckayWormaldDoubleLinkEndpoint_card p.1.1
        _ = 4 * i.2.1.1 := by
          rw [mckayWormaldConfigurationClass_doubleLinkCount_eq i p]
    have hraw := mckayWormaldDSwitchingForwardRawX3_card_le p.1.1
    rw [hendpoint] at hraw
    have hraw' :
        Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX3 z} ≤
          2 * ((4 * i.2.1.1) * ((4 * i.2.1.1) * (n * d))) := by
      simpa only [Fintype.card_prod, Fintype.card_fin] using hraw
    calc
      Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX3 z} ≤
          2 * ((4 * i.2.1.1) * ((4 * i.2.1.1) * (n * d))) := hraw'
      _ = 32 * i.2.1.1 ^ 2 * (n * d) := by ring
  calc
    (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX3 z}) ≤
        ∑ _p : mckayWormaldConfigurationClass i,
          32 * i.2.1.1 ^ 2 * (n * d) := by
      apply Finset.sum_le_sum
      intro p hp
      exact hterm p
    _ = Fintype.card (mckayWormaldConfigurationClass i) *
        (32 * i.2.1.1 ^ 2 * (n * d)) := by
      simp

/-- Over a clean class, the bad raw candidates number at most the sum of the `X₁` bound, the
averaged `X₂` bound with its double-link degree correction, and the `X₃` bound. -/
theorem mckayWormaldDSwitchingForwardRawBadChoice_classAggregate_le_averaged
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
          mckayWormaldDSwitchingForwardRawBadChoice z}) ≤
      Fintype.card (mckayWormaldConfigurationClass i) *
          (11 * (4 * i.2.1.1) * d * (n * d)) +
        (∑ p : mckayWormaldConfigurationClass i,
          4 * ((4 * i.2.1.1 * d -
            2 * ∑ v : Fin n,
              (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
            (n * d))) +
        Fintype.card (mckayWormaldConfigurationClass i) *
          (32 * i.2.1.1 ^ 2 * (n * d)) := by
  have hbad :=
    mckayWormaldDSwitchingForwardRawBadChoice_classAggregate_le i
  have hX2le :
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX2 z}) ≤
        mckayWormaldDSwitchingForwardRawX2_p1p2_classAggregate i +
          mckayWormaldDSwitchingForwardRawX2_p2p4_classAggregate i +
          mckayWormaldDSwitchingForwardRawX2_p5p6_classAggregate i +
          mckayWormaldDSwitchingForwardRawX2_p6p8_classAggregate i := by
    simpa [mckayWormaldDSwitchingForwardRawX2_classAggregate] using
      (mckayWormaldDSwitchingForwardRawX2_classAggregate_card_le i)
  have hX2branch :=
    mckayWormaldDSwitchingForwardRawX2_branchAggregate_eq_fourfold_endpointCard_degreeSquare
      i hloop htriple
  have hX2norm :
      mckayWormaldDSwitchingForwardRawX2_p1p2_classAggregate i +
          mckayWormaldDSwitchingForwardRawX2_p2p4_classAggregate i +
          mckayWormaldDSwitchingForwardRawX2_p5p6_classAggregate i +
          mckayWormaldDSwitchingForwardRawX2_p6p8_classAggregate i =
        ∑ p : mckayWormaldConfigurationClass i,
          4 * ((4 * i.2.1.1 * d -
            2 * ∑ v : Fin n,
              (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
            (n * d)) := by
    calc
      _ = ∑ p : mckayWormaldConfigurationClass i,
          4 * ((Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) * d -
            2 * ∑ v : Fin n,
              (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
            Fintype.card (Fin n × Fin d)) := hX2branch
      _ = ∑ p : mckayWormaldConfigurationClass i,
          4 * ((4 * i.2.1.1 * d -
            2 * ∑ v : Fin n,
              (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
            (n * d)) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hendpoint :
            Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
              4 * i.2.1.1 := by
          calc
            Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
                4 * mckayWormaldDoubleLinkCount p.1.1 :=
              mckayWormaldDoubleLinkEndpoint_card p.1.1
            _ = 4 * i.2.1.1 := by
              rw [mckayWormaldConfigurationClass_doubleLinkCount_eq i p]
        simp only [Fintype.card_prod, Fintype.card_fin, hendpoint]
  have hX2 :
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX2 z}) ≤
        ∑ p : mckayWormaldConfigurationClass i,
          4 * ((4 * i.2.1.1 * d -
            2 * ∑ v : Fin n,
              (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
            (n * d)) :=
    hX2le.trans_eq hX2norm
  have hX3 :=
    mckayWormaldDSwitchingForwardRawX3_classAggregate_le i
  calc
    (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawBadChoice z}) ≤
        Fintype.card (mckayWormaldConfigurationClass i) *
            (11 * (4 * i.2.1.1) * d * (n * d)) +
          (∑ p : mckayWormaldConfigurationClass i,
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX2 z}) +
          (∑ p : mckayWormaldConfigurationClass i,
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX3 z}) := hbad
    _ ≤
        Fintype.card (mckayWormaldConfigurationClass i) *
            (11 * (4 * i.2.1.1) * d * (n * d)) +
          (∑ p : mckayWormaldConfigurationClass i,
            4 * ((4 * i.2.1.1 * d -
              2 * ∑ v : Fin n,
                (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
              (n * d))) +
          (∑ p : mckayWormaldConfigurationClass i,
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX3 z}) := by
      exact Nat.add_le_add_right (Nat.add_le_add_left hX2 _) _
    _ ≤
        Fintype.card (mckayWormaldConfigurationClass i) *
            (11 * (4 * i.2.1.1) * d * (n * d)) +
          (∑ p : mckayWormaldConfigurationClass i,
            4 * ((4 * i.2.1.1 * d -
              2 * ∑ v : Fin n,
                (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
              (n * d))) +
          Fintype.card (mckayWormaldConfigurationClass i) *
            (32 * i.2.1.1 ^ 2 * (n * d)) := by
      exact Nat.add_le_add_left hX3 _

/-! ## The reverse cases `Y₁`--`Y₄`

The paper's four cases of illegal reverse choices, in the labelling used here: `Y₁` is a loop at
one of the two chosen cells or a cell collision, `Y₂` is an existing link on the new pair
`p₂--p₆`, `Y₃` an existing link on one of the two other new pairs, and `Y₄` a multiplicity other
than one on one of the four old links.  `Y₂`, `Y₃` and `Y₄` are stated under the condition `¬Y₁`,
in which the four `Y₄` tests are the relevant ones.
-/
/-- The reverse case `Y₁`: a loop at one of the two chosen cells, or two of the six cells
coincide. -/
def mckayWormaldDSwitchingReverseY1
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) : Prop :=
  mckayWormaldDSwitchingReverseDiagonalBadChoice q z ∨
    mckayWormaldDSwitchingReverseCellBadChoice q z

/-- The cells of `p2` and `p6` are already linked (the new pair `{p2,p6}`). -/
def mckayWormaldDSwitchingReverseY2Raw
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) : Prop :=
  let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z
  pairingCellMultiplicity q x.p2.1 x.p6.1 ≠ 0

/-- The cells of `p1`, `p5` or of `p4`, `p8` are already linked (the new pairs `{p1,p5}` and
`{p4,p8}`). -/
def mckayWormaldDSwitchingReverseY3Raw
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) : Prop :=
  let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z
  pairingCellMultiplicity q x.p1.1 x.p5.1 ≠ 0 ∨
    pairingCellMultiplicity q x.p4.1 x.p8.1 ≠ 0

/-- One of the four old links `{p1,p2}`, `{p3,p4}`, `{p5,p6}`, `{p7,p8}` lies on a cell pair of
multiplicity other than one. -/
def mckayWormaldDSwitchingReverseY4Raw
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) : Prop :=
  let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z
  pairingCellMultiplicity q x.p1.1 x.p2.1 ≠ 1 ∨
    pairingCellMultiplicity q x.p2.1 x.p4.1 ≠ 1 ∨
    pairingCellMultiplicity q x.p5.1 x.p6.1 ≠ 1 ∨
    pairingCellMultiplicity q x.p6.1 x.p8.1 ≠ 1

/-- The first `Y₄` case: no `Y₁`, and the old link `{p1,p2}` lies on a cell pair of multiplicity
other than one.  In a truncated pairing without triple links that pair is a double link, so `p2`
is a double-link endpoint; the other point `p3` of the first same-cell pair then avoids `p2` and
the second double-link port at that cell (`d - 2` choices), and the second same-cell pair is
free, so these choices inject into `mckayWormaldDSwitchingReverseY4Target`. -/
def mckayWormaldDSwitchingReverseY4P1P2
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) : Prop :=
  ¬ mckayWormaldDSwitchingReverseY1 q z ∧
    pairingCellMultiplicity q
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1.1
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1 ≠ 1

noncomputable instance mckayWormaldDSwitchingReverseY4P1P2Decidable
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    DecidablePred (mckayWormaldDSwitchingReverseY4P1P2 q) :=
  Classical.decPred _

/-- The common target for the four `Y₄` cases: a double-link endpoint `e`, a port of its cell
other than the two ports of the double link at `e`, and an ordered same-cell pair. -/
def mckayWormaldDSwitchingReverseY4Target
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :=
  Σ e : mckayWormaldDoubleLinkEndpoint q,
    {b : Fin d // b ≠ e.1.2 ∧
      b ≠ (mckayWormaldDSwitchingSecondDoublePort e).1} ×
      mckayWormaldDSwitchingOrderedSameCellPair n d

noncomputable instance mckayWormaldDSwitchingReverseY4TargetFintype
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldDSwitchingReverseY4Target q) := by
  unfold mckayWormaldDSwitchingReverseY4Target
  infer_instance

theorem mckayWormaldDSwitchingReverseY4Target_card
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card (mckayWormaldDSwitchingReverseY4Target q) =
      Fintype.card (mckayWormaldDoubleLinkEndpoint q) * (d - 2) *
        Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
  unfold mckayWormaldDSwitchingReverseY4Target
  rw [Fintype.card_sigma]
  have hneq (e : mckayWormaldDoubleLinkEndpoint q) :
      Fintype.card {b : Fin d // b ≠ e.1.2 ∧
        b ≠ (mckayWormaldDSwitchingSecondDoublePort e).1} = d - 2 := by
    have hports : e.1.2 ≠ (mckayWormaldDSwitchingSecondDoublePort e).1 := by
      intro h
      apply mckayWormaldDSwitchingSecondDoublePort_ne e
      apply Subtype.ext
      exact h.symm
    have h := Fintype.card_subtype_compl (α := Fin d)
      (fun b : Fin d => b = e.1.2 ∨
        b = (mckayWormaldDSwitchingSecondDoublePort e).1)
    rw [Fintype.card_subtype_eq_or_eq_of_ne hports] at h
    simpa only [Fintype.card_fin, not_or] using h
  simp_rw [Fintype.card_prod, hneq]
  simp
  ring

theorem mckayWormaldDSwitching_reverseY4P1P2_card_le
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P1P2 q z} ≤
      Fintype.card (mckayWormaldDSwitchingReverseY4Target q) := by
  classical
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY4P1P2 q z} →
      mckayWormaldDSwitchingReverseY4Target q :=
    fun z =>
      let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1
      let p2 : Fin n × Fin d :=
        (z.1.1.1, z.1.1.2.1.1)
      let ep : mckayWormaldDoubleLinkEndpoint q := by
        have hdiag : ¬ mckayWormaldDSwitchingReverseDiagonalBadChoice q z.1 := by
          intro h
          exact z.2.1 (Or.inl h)
        have hdiag' :=
          mckayWormaldDSwitching_reverseInitialChoice_not_diagonalBadChoice
            q z.1 hdiag
        have hAB : p2.1 ≠ (q.1 p2).1 := by
          simpa [p2, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
            hdiag'.1.symm
        have hznotone :
            pairingCellMultiplicity q (q.1 p2).1 p2.1 ≠ 1 := by
          simpa [mckayWormaldDSwitchingReverseY4P1P2, x, p2,
            mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2
        have hnotone : pairingCellMultiplicity q p2.1 (q.1 p2).1 ≠ 1 := by
          intro h
          exact hznotone (by
            rw [mckayWormald_pairingCellMultiplicity_comm q]
            exact h)
        have htwo :=
          mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
            ht htr p2 hAB hnotone
        exact ⟨p2, ⟨hAB, htwo⟩⟩
      have hcell : ¬ mckayWormaldDSwitchingReverseCellBadChoice q z.1 := by
        intro h
        exact z.2.1 (Or.inr h)
      have hcells :=
        mckayWormaldDSwitching_reverseInitialChoice_not_cellBadChoice q z.1 hcell
      have hp1p4 : x.p1.1 ≠ x.p4.1 := by
        simpa [x, mckayWormaldDSwitchingCellMap] using
          (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
            (i := (0 : Fin 6)) (j := (2 : Fin 6)) (by decide))
      have hep : ep.1 = x.p2 := by
        rfl
      have hsecond : z.1.1.2.1.2 ≠
          (mckayWormaldDSwitchingSecondDoublePort ep).1 := by
        intro h
        apply hp1p4
        symm
        have hpoint :
            x.p3 = (ep.1.1, (mckayWormaldDSwitchingSecondDoublePort ep).1) := by
          apply Prod.ext
          · simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
              congrArg Prod.fst hep
          · simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using h
        calc
          x.p4.1 = (q.1 x.p3).1 := by rfl
          _ = (q.1 (ep.1.1,
              (mckayWormaldDSwitchingSecondDoublePort ep).1)).1 := by
            rw [hpoint]
          _ = (q.1 ep.1).1 :=
            (mckayWormaldDSwitchingSecondDoublePort ep).2
          _ = x.p1.1 := by
            simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
              congrArg (fun u : Fin n × Fin d => (q.1 u).1) hep.symm
      ⟨ep, ⟨⟨z.1.1.2.1.2, by
          constructor
          · simpa [ep, p2] using z.1.1.2.2.symm
          · exact hsecond⟩, z.1.2⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpoint :
        (x.1.1.1, x.1.1.2.1.1) =
          (y.1.1.1, y.1.1.2.1.1) :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY4Target q => r.1.1) h
    have hcell : x.1.1.1 = y.1.1.1 :=
      congrArg (fun r : Fin n × Fin d => r.1) hpoint
    have hp2 : x.1.1.2.1.1 = y.1.1.2.1.1 :=
      congrArg (fun r : Fin n × Fin d => r.2) hpoint
    have hp3 : x.1.1.2.1.2 = y.1.1.2.1.2 :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY4Target q => r.2.1.1) h
    have hpair : x.1.1.2 = y.1.1.2 := by
      apply Subtype.ext
      exact Prod.ext hp2 hp3
    have hfirst : x.1.1 = y.1.1 := Prod.ext hcell hpair
    have hsecond : x.1.2 = y.1.2 :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY4Target q => r.2.2) h
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  exact Fintype.card_le_of_injective f hf

theorem mckayWormaldDSwitching_reverseY4P1P2_classAggregate_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z}) ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))) := by
  have hterm : ∀ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z} ≤
        4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1)) := by
    intro q
    have htrPred :=
      mckayWormaldConfigurationClass_tripleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have htr : mckayWormaldTripleLinkCount q.1.1 = 0 := by
      simpa [mckayWormaldClassIndexDoublePred, hzero] using htrPred
    have hdoubleCount :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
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
    have hbranch :=
      mckayWormaldDSwitching_reverseY4P1P2_card_le
        (q := q.1.1) q.1.2 htr
    rw [mckayWormaldDSwitchingReverseY4Target_card,
      hdoubleEndpoint,
      mckayWormaldDSwitchingOrderedSameCellPair_card] at hbranch
    exact hbranch
  calc
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z}) ≤
        ∑ _q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1)) := by
      apply Finset.sum_le_sum
      intro q hq
      exact hterm q
    _ = Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))) := by
      simp

/-- The reverse case `Y₂`: no `Y₁`, and the new pair `{p2,p6}` is already linked. -/
def mckayWormaldDSwitchingReverseY2
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) : Prop :=
  ¬ mckayWormaldDSwitchingReverseY1 q z ∧
    mckayWormaldDSwitchingReverseY2Raw q z

/-- The reverse case `Y₃`: no `Y₁`, and one of the new pairs `{p1,p5}`, `{p4,p8}` is already
linked. -/
def mckayWormaldDSwitchingReverseY3
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) : Prop :=
  ¬ mckayWormaldDSwitchingReverseY1 q z ∧
    mckayWormaldDSwitchingReverseY3Raw q z

/-- The reverse case `Y₄`: no `Y₁`, and one of the four old links lies on a cell pair of
multiplicity other than one. -/
def mckayWormaldDSwitchingReverseY4
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) : Prop :=
  ¬ mckayWormaldDSwitchingReverseY1 q z ∧
    mckayWormaldDSwitchingReverseY4Raw q z

theorem mckayWormaldDSwitching_reverseDoubleBadChoice_imp_cellBad_or_y4Raw
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) :
    mckayWormaldDSwitchingReverseDoubleBadChoice q z →
      mckayWormaldDSwitchingReverseCellBadChoice q z ∨
        mckayWormaldDSwitchingReverseY4Raw q z := by
  let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z
  intro h
  change
    ((x.p2.1 ≠ x.p1.1 ∧ x.p1.1 = x.p4.1) ∨
      (x.p2.1 ≠ x.p1.1 ∧ pairingCellMultiplicity q x.p1.1 x.p2.1 ≠ 1) ∨
      (x.p2.1 ≠ x.p4.1 ∧ pairingCellMultiplicity q x.p2.1 x.p4.1 ≠ 1) ∨
      (x.p6.1 ≠ x.p5.1 ∧ x.p5.1 = x.p8.1) ∨
      (x.p6.1 ≠ x.p5.1 ∧ pairingCellMultiplicity q x.p5.1 x.p6.1 ≠ 1) ∨
      (x.p6.1 ≠ x.p8.1 ∧ pairingCellMultiplicity q x.p6.1 x.p8.1 ≠ 1)) at h
  rcases h with h | h | h | h | h | h
  · left
    change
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
    aesop
  · right
    change
      pairingCellMultiplicity q x.p1.1 x.p2.1 ≠ 1 ∨
        pairingCellMultiplicity q x.p2.1 x.p4.1 ≠ 1 ∨
        pairingCellMultiplicity q x.p5.1 x.p6.1 ≠ 1 ∨
        pairingCellMultiplicity q x.p6.1 x.p8.1 ≠ 1
    exact Or.inl h.2
  · right
    change
      pairingCellMultiplicity q x.p1.1 x.p2.1 ≠ 1 ∨
        pairingCellMultiplicity q x.p2.1 x.p4.1 ≠ 1 ∨
        pairingCellMultiplicity q x.p5.1 x.p6.1 ≠ 1 ∨
        pairingCellMultiplicity q x.p6.1 x.p8.1 ≠ 1
    exact Or.inr (Or.inl h.2)
  · left
    change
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
    aesop
  · right
    change
      pairingCellMultiplicity q x.p1.1 x.p2.1 ≠ 1 ∨
        pairingCellMultiplicity q x.p2.1 x.p4.1 ≠ 1 ∨
        pairingCellMultiplicity q x.p5.1 x.p6.1 ≠ 1 ∨
        pairingCellMultiplicity q x.p6.1 x.p8.1 ≠ 1
    exact Or.inr (Or.inr (Or.inl h.2))
  · right
    change
      pairingCellMultiplicity q x.p1.1 x.p2.1 ≠ 1 ∨
        pairingCellMultiplicity q x.p2.1 x.p4.1 ≠ 1 ∨
        pairingCellMultiplicity q x.p5.1 x.p6.1 ≠ 1 ∨
        pairingCellMultiplicity q x.p6.1 x.p8.1 ≠ 1
    exact Or.inr (Or.inr (Or.inr h.2))

theorem mckayWormaldDSwitching_reverseNewEdgeBadChoice_iff_y2Raw_or_y3Raw
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) :
    mckayWormaldDSwitchingReverseNewEdgeBadChoice q z ↔
      mckayWormaldDSwitchingReverseY2Raw q z ∨
        mckayWormaldDSwitchingReverseY3Raw q z := by
  let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z
  change
    (pairingCellMultiplicity q x.p1.1 x.p5.1 ≠ 0 ∨
      pairingCellMultiplicity q x.p2.1 x.p6.1 ≠ 0 ∨
      pairingCellMultiplicity q x.p4.1 x.p8.1 ≠ 0) ↔
      (pairingCellMultiplicity q x.p2.1 x.p6.1 ≠ 0 ∨
        (pairingCellMultiplicity q x.p1.1 x.p5.1 ≠ 0 ∨
          pairingCellMultiplicity q x.p4.1 x.p8.1 ≠ 0))
  constructor
  · intro h
    rcases h with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · intro h
    rcases h with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

theorem mckayWormaldDSwitching_reverseY1_not_relevant
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (hbad : ¬ mckayWormaldDSwitchingReverseY1 q z) :
    let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z
    x.p2.1 ≠ x.p1.1 ∧
      x.p2.1 ≠ x.p4.1 ∧
      x.p6.1 ≠ x.p5.1 ∧
      x.p6.1 ≠ x.p8.1 := by
  let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z
  have hdiag : ¬ mckayWormaldDSwitchingReverseDiagonalBadChoice q z := by
    intro h
    apply hbad
    exact Or.inl h
  have hcell : ¬ mckayWormaldDSwitchingReverseCellBadChoice q z := by
    intro h
    apply hbad
    exact Or.inr h
  have hdiag' :=
    mckayWormaldDSwitching_reverseInitialChoice_not_diagonalBadChoice q z hdiag
  have hcell' :=
    mckayWormaldDSwitching_reverseInitialChoice_not_cellBadChoice q z hcell
  have hBA : x.p2.1 ≠ x.p1.1 := by
    simpa [x] using hdiag'.1.symm
  have hCA : x.p6.1 ≠ x.p5.1 := by
    simpa [x] using hdiag'.2.symm
  have hBD : x.p2.1 ≠ x.p4.1 := by
    simpa [x, mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcell' (i := (1 : Fin 6))
        (j := (2 : Fin 6)) (by decide))
  have hCD : x.p6.1 ≠ x.p8.1 := by
    simpa [x, mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcell' (i := (4 : Fin 6))
        (j := (5 : Fin 6)) (by decide))
  exact ⟨hBA, hBD, hCA, hCD⟩

/-- The second `Y₄` case: no `Y₁`, and the old link `{p3,p4}` lies on a cell pair of
multiplicity other than one.  Here `p3` is the double-link endpoint of the target, and `p2` is
the remaining port it records. -/
def mckayWormaldDSwitchingReverseY4P2P4
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) : Prop :=
  ¬ mckayWormaldDSwitchingReverseY1 q z ∧
    pairingCellMultiplicity q
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2.1
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4.1 ≠ 1

noncomputable instance mckayWormaldDSwitchingReverseY4P2P4Decidable
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    DecidablePred (mckayWormaldDSwitchingReverseY4P2P4 q) :=
  Classical.decPred _

theorem mckayWormaldDSwitching_reverseY4P2P4_card_le
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P2P4 q z} ≤
      Fintype.card (mckayWormaldDSwitchingReverseY4Target q) := by
  classical
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY4P2P4 q z} →
      mckayWormaldDSwitchingReverseY4Target q :=
    fun z =>
      let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1
      let p3 : Fin n × Fin d :=
        (z.1.1.1, z.1.1.2.1.2)
      let ep : mckayWormaldDoubleLinkEndpoint q := by
        have hdist := mckayWormaldDSwitching_reverseY1_not_relevant
          q z.1 z.2.1
        have hAC : p3.1 ≠ (q.1 p3).1 := by
          simpa [p3, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
            hdist.2.1
        have hnotone :
            pairingCellMultiplicity q p3.1 (q.1 p3).1 ≠ 1 := by
          simpa [mckayWormaldDSwitchingReverseY4P2P4, x, p3,
            mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2
        have htwo :=
          mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
            ht htr p3 hAC hnotone
        exact ⟨p3, ⟨hAC, htwo⟩⟩
      have hcell : ¬ mckayWormaldDSwitchingReverseCellBadChoice q z.1 := by
        intro h
        exact z.2.1 (Or.inr h)
      have hcells :=
        mckayWormaldDSwitching_reverseInitialChoice_not_cellBadChoice q z.1 hcell
      have hp1p4 : x.p1.1 ≠ x.p4.1 := by
        simpa [x, mckayWormaldDSwitchingCellMap] using
          (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
            (i := (0 : Fin 6)) (j := (2 : Fin 6)) (by decide))
      have hep : ep.1 = x.p3 := by
        rfl
      have hsecond : z.1.1.2.1.1 ≠
          (mckayWormaldDSwitchingSecondDoublePort ep).1 := by
        intro h
        apply hp1p4
        have hpoint :
            x.p2 = (ep.1.1, (mckayWormaldDSwitchingSecondDoublePort ep).1) := by
          apply Prod.ext
          · calc
              x.p2.1 = x.p3.1 := by rfl
              _ = ep.1.1 := by
                simpa using congrArg Prod.fst hep.symm
          · simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using h
        calc
          x.p1.1 = (q.1 x.p2).1 := by rfl
          _ = (q.1 (ep.1.1,
              (mckayWormaldDSwitchingSecondDoublePort ep).1)).1 := by
            rw [hpoint]
          _ = (q.1 ep.1).1 :=
            (mckayWormaldDSwitchingSecondDoublePort ep).2
          _ = x.p4.1 := by
            simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
              congrArg (fun u : Fin n × Fin d => (q.1 u).1) hep
      ⟨ep, ⟨⟨z.1.1.2.1.1, by
          constructor
          · simpa [ep, p3] using z.1.1.2.2
          · exact hsecond⟩, z.1.2⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpoint :
        (x.1.1.1, x.1.1.2.1.2) =
          (y.1.1.1, y.1.1.2.1.2) :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY4Target q => r.1.1) h
    have hcell : x.1.1.1 = y.1.1.1 :=
      congrArg (fun r : Fin n × Fin d => r.1) hpoint
    have hp3 : x.1.1.2.1.2 = y.1.1.2.1.2 :=
      congrArg (fun r : Fin n × Fin d => r.2) hpoint
    have hp2 : x.1.1.2.1.1 = y.1.1.2.1.1 :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY4Target q => r.2.1.1) h
    have hpair : x.1.1.2 = y.1.1.2 := by
      apply Subtype.ext
      exact Prod.ext hp2 hp3
    have hfirst : x.1.1 = y.1.1 := Prod.ext hcell hpair
    have hsecond : x.1.2 = y.1.2 :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY4Target q => r.2.2) h
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  exact Fintype.card_le_of_injective f hf

theorem mckayWormaldDSwitching_reverseY4P2P4_classAggregate_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z}) ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))) := by
  have hterm : ∀ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} ≤
        4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1)) := by
    intro q
    have htrPred :=
      mckayWormaldConfigurationClass_tripleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have htr : mckayWormaldTripleLinkCount q.1.1 = 0 := by
      simpa [mckayWormaldClassIndexDoublePred, hzero] using htrPred
    have hdoubleCount :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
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
    have hbranch :=
      mckayWormaldDSwitching_reverseY4P2P4_card_le
        (q := q.1.1) q.1.2 htr
    rw [mckayWormaldDSwitchingReverseY4Target_card,
      hdoubleEndpoint,
      mckayWormaldDSwitchingOrderedSameCellPair_card] at hbranch
    exact hbranch
  calc
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z}) ≤
        ∑ _q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1)) := by
      apply Finset.sum_le_sum
      intro q hq
      exact hterm q
    _ = Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))) := by
      simp

/-- The third `Y₄` case: no `Y₁`, and the old link `{p5,p6}` lies on a cell pair of
multiplicity other than one.  Here `p6` is the double-link endpoint of the target, `p7` is the
remaining port it records, and the first same-cell pair is free. -/
def mckayWormaldDSwitchingReverseY4P5P6
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) : Prop :=
  ¬ mckayWormaldDSwitchingReverseY1 q z ∧
    pairingCellMultiplicity q
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5.1
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1 ≠ 1

noncomputable instance mckayWormaldDSwitchingReverseY4P5P6Decidable
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    DecidablePred (mckayWormaldDSwitchingReverseY4P5P6 q) :=
  Classical.decPred _

theorem mckayWormaldDSwitching_reverseY4P5P6_card_le
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P5P6 q z} ≤
      Fintype.card (mckayWormaldDSwitchingReverseY4Target q) := by
  classical
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY4P5P6 q z} →
      mckayWormaldDSwitchingReverseY4Target q :=
    fun z =>
      let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1
      let p6 : Fin n × Fin d :=
        (z.1.2.1, z.1.2.2.1.1)
      let ep : mckayWormaldDoubleLinkEndpoint q := by
        have hdist := mckayWormaldDSwitching_reverseY1_not_relevant
          q z.1 z.2.1
        have hAC : p6.1 ≠ (q.1 p6).1 := by
          simpa [p6, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
            hdist.2.2.1
        have hznotone :
            pairingCellMultiplicity q (q.1 p6).1 p6.1 ≠ 1 := by
          simpa [mckayWormaldDSwitchingReverseY4P5P6, x, p6,
            mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2
        have hnotone : pairingCellMultiplicity q p6.1 (q.1 p6).1 ≠ 1 := by
          intro h
          exact hznotone (by
            rw [mckayWormald_pairingCellMultiplicity_comm q]
            exact h)
        have htwo :=
          mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
            ht htr p6 hAC hnotone
        exact ⟨p6, ⟨hAC, htwo⟩⟩
      have hcell : ¬ mckayWormaldDSwitchingReverseCellBadChoice q z.1 := by
        intro h
        exact z.2.1 (Or.inr h)
      have hcells :=
        mckayWormaldDSwitching_reverseInitialChoice_not_cellBadChoice q z.1 hcell
      have hp5p8 : x.p5.1 ≠ x.p8.1 := by
        simpa [x, mckayWormaldDSwitchingCellMap] using
          (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
            (i := (3 : Fin 6)) (j := (5 : Fin 6)) (by decide))
      have hep : ep.1 = x.p6 := by
        rfl
      have hsecond : z.1.2.2.1.2 ≠
          (mckayWormaldDSwitchingSecondDoublePort ep).1 := by
        intro h
        apply hp5p8
        have hpoint :
            x.p7 = (ep.1.1, (mckayWormaldDSwitchingSecondDoublePort ep).1) := by
          apply Prod.ext
          · simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
              congrArg Prod.fst hep
          · simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using h
        calc
          x.p5.1 = (q.1 x.p6).1 := by rfl
          _ = (q.1 ep.1).1 := by
            simpa using congrArg (fun u : Fin n × Fin d => (q.1 u).1) hep.symm
          _ = (q.1 (ep.1.1,
              (mckayWormaldDSwitchingSecondDoublePort ep).1)).1 := by
            rw [(mckayWormaldDSwitchingSecondDoublePort ep).2]
          _ = (q.1 x.p7).1 := by rw [hpoint]
          _ = x.p8.1 := by rfl
      ⟨ep, ⟨⟨z.1.2.2.1.2, by
          constructor
          · simpa [ep, p6] using z.1.2.2.2.symm
          · exact hsecond⟩, z.1.1⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpoint :
        (x.1.2.1, x.1.2.2.1.1) =
          (y.1.2.1, y.1.2.2.1.1) :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY4Target q => r.1.1) h
    have hcell : x.1.2.1 = y.1.2.1 :=
      congrArg (fun r : Fin n × Fin d => r.1) hpoint
    have hp6 : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg (fun r : Fin n × Fin d => r.2) hpoint
    have hp7 : x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY4Target q => r.2.1.1) h
    have hpair : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hp6 hp7
    have hsecond : x.1.2 = y.1.2 := Prod.ext hcell hpair
    have hfirst : x.1.1 = y.1.1 :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY4Target q => r.2.2) h
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  exact Fintype.card_le_of_injective f hf

theorem mckayWormaldDSwitching_reverseY4P5P6_classAggregate_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z}) ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))) := by
  have hterm : ∀ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} ≤
        4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1)) := by
    intro q
    have htrPred :=
      mckayWormaldConfigurationClass_tripleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have htr : mckayWormaldTripleLinkCount q.1.1 = 0 := by
      simpa [mckayWormaldClassIndexDoublePred, hzero] using htrPred
    have hdoubleCount :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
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
    have hbranch :=
      mckayWormaldDSwitching_reverseY4P5P6_card_le
        (q := q.1.1) q.1.2 htr
    rw [mckayWormaldDSwitchingReverseY4Target_card,
      hdoubleEndpoint,
      mckayWormaldDSwitchingOrderedSameCellPair_card] at hbranch
    exact hbranch
  calc
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z}) ≤
        ∑ _q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1)) := by
      apply Finset.sum_le_sum
      intro q hq
      exact hterm q
    _ = Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))) := by
      simp

/-- The fourth `Y₄` case: no `Y₁`, and the old link `{p7,p8}` lies on a cell pair of
multiplicity other than one.  Here `p7` is the double-link endpoint of the target, `p6` is the
remaining port it records, and the first same-cell pair is free. -/
def mckayWormaldDSwitchingReverseY4P6P8
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) : Prop :=
  ¬ mckayWormaldDSwitchingReverseY1 q z ∧
    pairingCellMultiplicity q
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6.1
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8.1 ≠ 1

noncomputable instance mckayWormaldDSwitchingReverseY4P6P8Decidable
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    DecidablePred (mckayWormaldDSwitchingReverseY4P6P8 q) :=
  Classical.decPred _

theorem mckayWormaldDSwitching_reverseY4P6P8_card_le
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P6P8 q z} ≤
      Fintype.card (mckayWormaldDSwitchingReverseY4Target q) := by
  classical
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY4P6P8 q z} →
      mckayWormaldDSwitchingReverseY4Target q :=
    fun z =>
      let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1
      let p7 : Fin n × Fin d :=
        (z.1.2.1, z.1.2.2.1.2)
      let ep : mckayWormaldDoubleLinkEndpoint q := by
        have hdist := mckayWormaldDSwitching_reverseY1_not_relevant
          q z.1 z.2.1
        have hAC : p7.1 ≠ (q.1 p7).1 := by
          simpa [p7, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
            hdist.2.2.2
        have hnotone :
            pairingCellMultiplicity q p7.1 (q.1 p7).1 ≠ 1 := by
          simpa [mckayWormaldDSwitchingReverseY4P6P8, x, p7,
            mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2
        have htwo :=
          mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
            ht htr p7 hAC hnotone
        exact ⟨p7, ⟨hAC, htwo⟩⟩
      have hcell : ¬ mckayWormaldDSwitchingReverseCellBadChoice q z.1 := by
        intro h
        exact z.2.1 (Or.inr h)
      have hcells :=
        mckayWormaldDSwitching_reverseInitialChoice_not_cellBadChoice q z.1 hcell
      have hp5p8 : x.p5.1 ≠ x.p8.1 := by
        simpa [x, mckayWormaldDSwitchingCellMap] using
          (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
            (i := (3 : Fin 6)) (j := (5 : Fin 6)) (by decide))
      have hep : ep.1 = x.p7 := by
        rfl
      have hsecond : z.1.2.2.1.1 ≠
          (mckayWormaldDSwitchingSecondDoublePort ep).1 := by
        intro h
        apply hp5p8
        have hpoint :
            x.p6 = (ep.1.1, (mckayWormaldDSwitchingSecondDoublePort ep).1) := by
          apply Prod.ext
          · calc
              x.p6.1 = x.p7.1 := by rfl
              _ = ep.1.1 := by
                simpa using congrArg Prod.fst hep.symm
          · simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using h
        calc
          x.p5.1 = (q.1 x.p6).1 := by rfl
          _ = (q.1 (ep.1.1,
              (mckayWormaldDSwitchingSecondDoublePort ep).1)).1 := by
            rw [hpoint]
          _ = (q.1 ep.1).1 :=
            (mckayWormaldDSwitchingSecondDoublePort ep).2
          _ = x.p8.1 := by
            simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
              congrArg (fun u : Fin n × Fin d => (q.1 u).1) hep
      ⟨ep, ⟨⟨z.1.2.2.1.1, by
          constructor
          · simpa [ep, p7] using z.1.2.2.2
          · exact hsecond⟩, z.1.1⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpoint :
        (x.1.2.1, x.1.2.2.1.2) =
          (y.1.2.1, y.1.2.2.1.2) :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY4Target q => r.1.1) h
    have hcell : x.1.2.1 = y.1.2.1 :=
      congrArg (fun r : Fin n × Fin d => r.1) hpoint
    have hp7 : x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg (fun r : Fin n × Fin d => r.2) hpoint
    have hp6 : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY4Target q => r.2.1.1) h
    have hpair : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hp6 hp7
    have hsecond : x.1.2 = y.1.2 := Prod.ext hcell hpair
    have hfirst : x.1.1 = y.1.1 :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY4Target q => r.2.2) h
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  exact Fintype.card_le_of_injective f hf

theorem mckayWormaldDSwitching_reverseY4P6P8_classAggregate_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}) ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))) := by
  have hterm : ∀ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} ≤
        4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1)) := by
    intro q
    have htrPred :=
      mckayWormaldConfigurationClass_tripleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have htr : mckayWormaldTripleLinkCount q.1.1 = 0 := by
      simpa [mckayWormaldClassIndexDoublePred, hzero] using htrPred
    have hdoubleCount :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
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
    have hbranch :=
      mckayWormaldDSwitching_reverseY4P6P8_card_le
        (q := q.1.1) q.1.2 htr
    rw [mckayWormaldDSwitchingReverseY4Target_card,
      hdoubleEndpoint,
      mckayWormaldDSwitchingOrderedSameCellPair_card] at hbranch
    exact hbranch
  calc
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}) ≤
        ∑ _q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1)) := by
      apply Finset.sum_le_sum
      intro q hq
      exact hterm q
    _ = Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))) := by
      simp

/-- Summed over the class with one double link fewer (no triple links), the `Y₄` choices
number at most `|C| * 16 * (δ - 1) * (d - 2) * (n * d * (d - 1))`, the sum of the four case
bounds. -/
theorem mckayWormaldDSwitching_reverseY4_classAggregate_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4 q.1.1 z}) ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (16 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))) := by
  have hterm : ∀ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4 q.1.1 z} ≤
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} := by
    intro q
    let α := mckayWormaldDSwitchingReverseInitialChoice n d
    let f :
        {z : α // mckayWormaldDSwitchingReverseY4 q.1.1 z} →
          {z : α //
            mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∨
              mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z ∨
              mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z ∨
              mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} :=
      fun z =>
        ⟨z.1, by
          have hz := z.2
          change
            ¬ mckayWormaldDSwitchingReverseY1 q.1.1 z.1 ∧
              mckayWormaldDSwitchingReverseY4Raw q.1.1 z.1 at hz
          rcases hz with ⟨hY1, hraw⟩
          change
            pairingCellMultiplicity q.1.1
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q.1.1 z.1).p1.1
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q.1.1 z.1).p2.1 ≠ 1 ∨
              pairingCellMultiplicity q.1.1
                  (mckayWormaldDSwitchingReverseLabelOfInitialChoice q.1.1 z.1).p2.1
                  (mckayWormaldDSwitchingReverseLabelOfInitialChoice q.1.1 z.1).p4.1 ≠ 1 ∨
              pairingCellMultiplicity q.1.1
                  (mckayWormaldDSwitchingReverseLabelOfInitialChoice q.1.1 z.1).p5.1
                  (mckayWormaldDSwitchingReverseLabelOfInitialChoice q.1.1 z.1).p6.1 ≠ 1 ∨
              pairingCellMultiplicity q.1.1
                  (mckayWormaldDSwitchingReverseLabelOfInitialChoice q.1.1 z.1).p6.1
                  (mckayWormaldDSwitchingReverseLabelOfInitialChoice q.1.1 z.1).p8.1 ≠ 1 at hraw
          rcases hraw with h | h | h | h
          · exact Or.inl ⟨hY1, h⟩
          · exact Or.inr (Or.inl ⟨hY1, h⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨hY1, h⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hY1, h⟩))⟩
    have hcard :
        Fintype.card
            {z : α // mckayWormaldDSwitchingReverseY4 q.1.1 z} ≤
          Fintype.card
            {z : α //
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∨
                mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z ∨
                mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z ∨
                mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} :=
      Fintype.card_le_of_injective f (by
        intro x y hxy
        apply Subtype.ext
        exact congrArg (fun z => z.1) hxy)
    have h56 :
        Fintype.card
            {z : α //
              mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z ∨
                mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} ≤
          Fintype.card
              {z : α // mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} +
            Fintype.card
              {z : α // mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} :=
      Fintype.card_subtype_or _ _
    have h256 :
        Fintype.card
            {z : α //
              mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z ∨
                mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z ∨
                mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} ≤
          Fintype.card
              {z : α // mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} +
            Fintype.card
              {z : α // mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} +
            Fintype.card
              {z : α // mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} := by
      calc
        _ ≤ Fintype.card
              {z : α // mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} +
            Fintype.card
              {z : α //
                mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z ∨
                  mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} :=
          Fintype.card_subtype_or _ _
        _ ≤ _ := by
          simpa only [Nat.add_assoc] using Nat.add_le_add_left h56 _
    calc
      _ ≤ Fintype.card
            {z : α //
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∨
                mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z ∨
                mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z ∨
                mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} := hcard
      _ ≤ Fintype.card
            {z : α // mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z} +
          Fintype.card
            {z : α //
              mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z ∨
                mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z ∨
                mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} :=
        Fintype.card_subtype_or _ _
      _ ≤ _ := by
        simpa only [Nat.add_assoc] using Nat.add_le_add_left h256 _
  have h12 :=
    mckayWormaldDSwitching_reverseY4P1P2_classAggregate_le i hzero
  have h24 :=
    mckayWormaldDSwitching_reverseY4P2P4_classAggregate_le i hzero
  have h56 :=
    mckayWormaldDSwitching_reverseY4P5P6_classAggregate_le i hzero
  have h68 :=
    mckayWormaldDSwitching_reverseY4P6P8_classAggregate_le i hzero
  calc
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4 q.1.1 z}) ≤
        ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          (Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}) := by
      exact Finset.sum_le_sum (fun q hq => hterm q)
    _ =
        (∑ q : mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i),
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z}) +
          (∑ q : mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i),
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z}) +
          (∑ q : mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i),
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z}) +
          (∑ q : mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i),
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}) := by
      simp only [Finset.sum_add_distrib]
    _ ≤
        (Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) *
          (4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1)))) +
          (Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) *
          (4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1)))) +
          (Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) *
          (4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1)))) +
          (Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) *
          (4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1)))) := by
      exact Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add h12 h24) h56) h68
    _ = Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) *
        (16 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))) := by
      ring

/-- Summed over the class with one double link fewer (no triple links), the `Y₁` choices are
bounded by the sum of the loop bounds and the cell-collision bounds. -/
theorem mckayWormaldDSwitching_reverseY1_classAggregate_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY1 q.1.1 z}) ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          2 * (2 * i.1.1) * (d * (d - 1)) *
            (n * d * (d - 1)) +
          6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
          2 * (4 * (i.2.1.1 - 1)) * d *
            (n * d * (d - 1))) := by
  have hterm : ∀ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY1 q.1.1 z} ≤
        n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          2 * (2 * i.1.1) * (d * (d - 1)) *
            (n * d * (d - 1)) +
          6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
          2 * (4 * (i.2.1.1 - 1)) * d *
            (n * d * (d - 1)) := by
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
    let α := mckayWormaldDSwitchingReverseInitialChoice n d
    let f :
        {z : α // mckayWormaldDSwitchingReverseY1 q.1.1 z} →
          {z : α //
            mckayWormaldDSwitchingReverseDiagonalBadChoice q.1.1 z ∨
              mckayWormaldDSwitchingReverseCellBadChoice q.1.1 z} :=
      fun z => ⟨z.1, z.2⟩
    have hcard :
        Fintype.card
            {z : α // mckayWormaldDSwitchingReverseY1 q.1.1 z} ≤
          Fintype.card
            {z : α //
              mckayWormaldDSwitchingReverseDiagonalBadChoice q.1.1 z ∨
                mckayWormaldDSwitchingReverseCellBadChoice q.1.1 z} :=
      Fintype.card_le_of_injective f (by
        intro x y hxy
        apply Subtype.ext
        exact congrArg (fun z => z.1) hxy)
    have hdiag :=
      mckayWormaldDSwitching_reverseBadChoice_card_diagonal_le q.1.1
    rw [hloopEndpoint, mckayWormaldDSwitchingOrderedPortPair_card,
      mckayWormaldDSwitchingOrderedSameCellPair_card] at hdiag
    have hcell :=
      mckayWormaldDSwitching_reverseCellBadChoice_card_le q.1.2 htr
    rw [hloopEndpoint, hdoubleEndpoint,
      mckayWormaldDSwitchingOrderedPortPair_card,
      mckayWormaldDSwitchingOrderedSameCellPair_card] at hcell
    calc
      Fintype.card
          {z : α // mckayWormaldDSwitchingReverseY1 q.1.1 z} ≤
          Fintype.card
              {z : α // mckayWormaldDSwitchingReverseDiagonalBadChoice q.1.1 z} +
            Fintype.card
              {z : α // mckayWormaldDSwitchingReverseCellBadChoice q.1.1 z} :=
        hcard.trans (Fintype.card_subtype_or _ _)
      _ ≤
          2 * (2 * i.1.1) * (d * (d - 1)) * (n * d * (d - 1)) +
            ((n * d * (d - 1)) * (d * (d - 1)) +
              8 * (n * d * (d - 1)) * d ^ 2 +
              6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
              2 * (4 * (i.2.1.1 - 1)) * d * (n * d * (d - 1))) := by
        exact Nat.add_le_add hdiag hcell
      _ = n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          2 * (2 * i.1.1) * (d * (d - 1)) *
            (n * d * (d - 1)) +
          6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
          2 * (4 * (i.2.1.1 - 1)) * d *
            (n * d * (d - 1)) := by
        ring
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
            2 * (2 * i.1.1) * (d * (d - 1)) *
              (n * d * (d - 1)) +
            6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
            2 * (4 * (i.2.1.1 - 1)) * d *
              (n * d * (d - 1))) := by
      apply Finset.sum_le_sum
      intro q hq
      exact hterm q
    _ = Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) *
        (n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          2 * (2 * i.1.1) * (d * (d - 1)) *
            (n * d * (d - 1)) +
          6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
          2 * (4 * (i.2.1.1 - 1)) * d *
            (n * d * (d - 1))) := by
      simp

/-- Summed over the class with one double link fewer, the `Y₂` and `Y₃` choices together number
at most `|C| * 3 * (n * d * (d - 1)) * d ^ 3`; the three new pairs `{p1,p5}`, `{p2,p6}` and
`{p4,p8}` are counted separately. -/
theorem mckayWormaldDSwitching_reverseY2Y3_classAggregate_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z}) +
      (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3 q.1.1 z}) ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (3 * (n * d * (d - 1)) * d ^ 3) := by
  let A : ℕ := n * d * (d - 1)
  have hterm : ∀ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY3 q.1.1 z} ≤
        3 * A * d ^ 3 := by
    intro q
    let α := mckayWormaldDSwitchingReverseInitialChoice n d
    have h2card :
        Fintype.card
            {z : α // mckayWormaldDSwitchingReverseY2 q.1.1 z} ≤
          Fintype.card
            {z : α //
              pairingCellMultiplicity q.1.1 z.1.1 z.2.1 ≠ 0} := by
      let f :
          {z : α // mckayWormaldDSwitchingReverseY2 q.1.1 z} →
            {z : α // pairingCellMultiplicity q.1.1 z.1.1 z.2.1 ≠ 0} :=
        fun z =>
          ⟨z.1, by
            simpa [mckayWormaldDSwitchingReverseY2,
              mckayWormaldDSwitchingReverseY2Raw,
              mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2⟩
      exact Fintype.card_le_of_injective f (by
        intro x y hxy
        apply Subtype.ext
        exact congrArg (fun z => z.1) hxy)
    have h2 :
        Fintype.card
            {z : α // mckayWormaldDSwitchingReverseY2 q.1.1 z} ≤
          A * d ^ 3 := by
      calc
        Fintype.card
            {z : α // mckayWormaldDSwitchingReverseY2 q.1.1 z} ≤
            Fintype.card
              {z : α //
                pairingCellMultiplicity q.1.1 z.1.1 z.2.1 ≠ 0} := h2card
        _ ≤ A * d ^ 3 := by
          simpa [α, A, mckayWormaldDSwitchingOrderedSameCellPair_card] using
            (mckayWormaldDSwitching_reverseNewEdgeBadChoice_p2p6_le q.1.1)
    let b15 : α → Prop := fun z =>
      pairingCellMultiplicity q.1.1
          (q.1.1.1 (z.1.1, z.1.2.1.1)).1
          (q.1.1.1 (z.2.1, z.2.2.1.1)).1 ≠ 0
    let b48 : α → Prop := fun z =>
      pairingCellMultiplicity q.1.1
          (q.1.1.1 (z.1.1, z.1.2.1.2)).1
          (q.1.1.1 (z.2.1, z.2.2.1.2)).1 ≠ 0
    have h3card :
        Fintype.card
            {z : α // mckayWormaldDSwitchingReverseY3 q.1.1 z} ≤
          Fintype.card {z : α // b15 z} +
            Fintype.card {z : α // b48 z} := by
      let f :
          {z : α // mckayWormaldDSwitchingReverseY3 q.1.1 z} →
            {z : α // b15 z ∨ b48 z} :=
        fun z =>
          ⟨z.1, by
            have hzraw := z.2.2
            change
              pairingCellMultiplicity q.1.1
                    (mckayWormaldDSwitchingReverseLabelOfInitialChoice
                      q.1.1 z.1).p1.1
                    (mckayWormaldDSwitchingReverseLabelOfInitialChoice
                      q.1.1 z.1).p5.1 ≠ 0 ∨
                pairingCellMultiplicity q.1.1
                    (mckayWormaldDSwitchingReverseLabelOfInitialChoice
                      q.1.1 z.1).p4.1
                    (mckayWormaldDSwitchingReverseLabelOfInitialChoice
                      q.1.1 z.1).p8.1 ≠ 0 at hzraw
            simpa [b15, b48,
              mckayWormaldDSwitchingReverseLabelOfInitialChoice] using hzraw⟩
      exact (Fintype.card_le_of_injective f (by
        intro x y hxy
        apply Subtype.ext
        exact congrArg (fun z => z.1) hxy)).trans
        (Fintype.card_subtype_or _ _)
    have h15 : Fintype.card {z : α // b15 z} ≤ A * d ^ 3 := by
      simpa [b15, α, A, mckayWormaldDSwitchingOrderedSameCellPair_card] using
        (mckayWormaldDSwitching_reverseNewEdgeBadChoice_p1p5_le q.1.1)
    have h48 : Fintype.card {z : α // b48 z} ≤ A * d ^ 3 := by
      simpa [b48, α, A, mckayWormaldDSwitchingOrderedSameCellPair_card] using
        (mckayWormaldDSwitching_reverseNewEdgeBadChoice_p4p8_le q.1.1)
    have h3 :
        Fintype.card
            {z : α // mckayWormaldDSwitchingReverseY3 q.1.1 z} ≤
          2 * A * d ^ 3 := by
      calc
        Fintype.card
            {z : α // mckayWormaldDSwitchingReverseY3 q.1.1 z} ≤
            Fintype.card {z : α // b15 z} +
              Fintype.card {z : α // b48 z} := h3card
        _ ≤ A * d ^ 3 + A * d ^ 3 := Nat.add_le_add h15 h48
        _ = 2 * A * d ^ 3 := by ring
    calc
      Fintype.card
          {z : α // mckayWormaldDSwitchingReverseY2 q.1.1 z} +
          Fintype.card
            {z : α // mckayWormaldDSwitchingReverseY3 q.1.1 z} ≤
          A * d ^ 3 + 2 * A * d ^ 3 := Nat.add_le_add h2 h3
      _ = 3 * A * d ^ 3 := by ring
  calc
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z}) +
      (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3 q.1.1 z}) =
        ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          (Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY2 q.1.1 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY3 q.1.1 z}) := by
      rw [Finset.sum_add_distrib]
    _ ≤ ∑ _q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          3 * A * d ^ 3 := by
      apply Finset.sum_le_sum
      intro q hq
      exact hterm q
    _ = Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) *
        (3 * (n * d * (d - 1)) * d ^ 3) := by
      simp [A]

theorem mckayWormaldDSwitching_reverseY4Raw_imp_doubleBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (hY1 : ¬ mckayWormaldDSwitchingReverseY1 q z)
    (hraw : mckayWormaldDSwitchingReverseY4Raw q z) :
    mckayWormaldDSwitchingReverseDoubleBadChoice q z := by
  let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z
  have hdist := mckayWormaldDSwitching_reverseY1_not_relevant q z hY1
  change
    pairingCellMultiplicity q x.p1.1 x.p2.1 ≠ 1 ∨
      pairingCellMultiplicity q x.p2.1 x.p4.1 ≠ 1 ∨
      pairingCellMultiplicity q x.p5.1 x.p6.1 ≠ 1 ∨
      pairingCellMultiplicity q x.p6.1 x.p8.1 ≠ 1 at hraw
  change
    (x.p2.1 ≠ x.p1.1 ∧ x.p1.1 = x.p4.1) ∨
      (x.p2.1 ≠ x.p1.1 ∧ pairingCellMultiplicity q x.p1.1 x.p2.1 ≠ 1) ∨
      (x.p2.1 ≠ x.p4.1 ∧ pairingCellMultiplicity q x.p2.1 x.p4.1 ≠ 1) ∨
      (x.p6.1 ≠ x.p5.1 ∧ x.p5.1 = x.p8.1) ∨
      (x.p6.1 ≠ x.p5.1 ∧ pairingCellMultiplicity q x.p5.1 x.p6.1 ≠ 1) ∨
      (x.p6.1 ≠ x.p8.1 ∧ pairingCellMultiplicity q x.p6.1 x.p8.1 ≠ 1)
  rcases hraw with h | h | h | h
  · exact Or.inr (Or.inl ⟨hdist.1, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hdist.2.1, h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hdist.2.2.1, h⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hdist.2.2.2, h⟩))))

/-- A reverse choice is bad exactly when one of the cases `Y₁`, `Y₂`, `Y₃`, `Y₄` holds. -/
theorem mckayWormaldDSwitching_reverseBadChoice_iff_yCases
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) :
    mckayWormaldDSwitchingReverseBadChoice q z ↔
      mckayWormaldDSwitchingReverseY1 q z ∨
        mckayWormaldDSwitchingReverseY2 q z ∨
        mckayWormaldDSwitchingReverseY3 q z ∨
        mckayWormaldDSwitchingReverseY4 q z := by
  constructor
  · intro hbad
    by_cases hY1 : mckayWormaldDSwitchingReverseY1 q z
    · exact Or.inl hY1
    · have hdiag : ¬ mckayWormaldDSwitchingReverseDiagonalBadChoice q z := by
        intro h
        exact hY1 (Or.inl h)
      have hcell : ¬ mckayWormaldDSwitchingReverseCellBadChoice q z := by
        intro h
        exact hY1 (Or.inr h)
      change
        mckayWormaldDSwitchingReverseDiagonalBadChoice q z ∨
          mckayWormaldDSwitchingReverseCellBadChoice q z ∨
          mckayWormaldDSwitchingReverseDoubleBadChoice q z ∨
          mckayWormaldDSwitchingReverseNewEdgeBadChoice q z at hbad
      rcases hbad with h | h | h | h
      · exact (hdiag h).elim
      · exact (hcell h).elim
      · have hsplit :=
          mckayWormaldDSwitching_reverseDoubleBadChoice_imp_cellBad_or_y4Raw
            q z h
        rcases hsplit with h | h
        · exact (hcell h).elim
        · exact Or.inr (Or.inr (Or.inr ⟨hY1, h⟩))
      · have hsplit :=
          (mckayWormaldDSwitching_reverseNewEdgeBadChoice_iff_y2Raw_or_y3Raw
            q z).mp h
        rcases hsplit with h | h
        · exact Or.inr (Or.inl ⟨hY1, h⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hY1, h⟩))
  · intro h
    change
      mckayWormaldDSwitchingReverseDiagonalBadChoice q z ∨
        mckayWormaldDSwitchingReverseCellBadChoice q z ∨
        mckayWormaldDSwitchingReverseDoubleBadChoice q z ∨
        mckayWormaldDSwitchingReverseNewEdgeBadChoice q z
    rcases h with h | h | h | h
    · change
        mckayWormaldDSwitchingReverseDiagonalBadChoice q z ∨
          mckayWormaldDSwitchingReverseCellBadChoice q z at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · change
        ¬ mckayWormaldDSwitchingReverseY1 q z ∧
          mckayWormaldDSwitchingReverseY2Raw q z at h
      have hnew :=
        (mckayWormaldDSwitching_reverseNewEdgeBadChoice_iff_y2Raw_or_y3Raw
          q z).mpr (Or.inl h.2)
      exact Or.inr (Or.inr (Or.inr hnew))
    · change
        ¬ mckayWormaldDSwitchingReverseY1 q z ∧
          mckayWormaldDSwitchingReverseY3Raw q z at h
      have hnew :=
        (mckayWormaldDSwitching_reverseNewEdgeBadChoice_iff_y2Raw_or_y3Raw
          q z).mpr (Or.inr h.2)
      exact Or.inr (Or.inr (Or.inr hnew))
    · change
        ¬ mckayWormaldDSwitchingReverseY1 q z ∧
          mckayWormaldDSwitchingReverseY4Raw q z at h
      have hdouble :=
        mckayWormaldDSwitching_reverseY4Raw_imp_doubleBadChoice q z h.1 h.2
      exact Or.inr (Or.inr (Or.inl hdouble))

/-- Summed over the class with one double link fewer, the bad reverse choices number at most
the sum of the four `Y`-case class sums. -/
theorem mckayWormaldDSwitching_reverseBadChoice_classAggregate_le_yCases
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseBadChoice q.1.1 z}) ≤
      (∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY1 q.1.1 z}) +
      (∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 q.1.1 z}) +
      (∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3 q.1.1 z}) +
      (∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4 q.1.1 z}) := by
  have hterm :
      ∀ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseBadChoice q.1.1 z} ≤
          Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY1 q.1.1 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY2 q.1.1 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY3 q.1.1 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY4 q.1.1 z} := by
    intro q
    let α := mckayWormaldDSwitchingReverseInitialChoice n d
    let f :
        {z : α // mckayWormaldDSwitchingReverseBadChoice q.1.1 z} →
          {z : α //
            mckayWormaldDSwitchingReverseY1 q.1.1 z ∨
              mckayWormaldDSwitchingReverseY2 q.1.1 z ∨
              mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
              mckayWormaldDSwitchingReverseY4 q.1.1 z} :=
      fun z =>
        ⟨z.1,
          (mckayWormaldDSwitching_reverseBadChoice_iff_yCases
            q.1.1 z.1).mp z.2⟩
    have hcard :
        Fintype.card
            {z : α // mckayWormaldDSwitchingReverseBadChoice q.1.1 z} ≤
          Fintype.card
            {z : α //
              mckayWormaldDSwitchingReverseY1 q.1.1 z ∨
                mckayWormaldDSwitchingReverseY2 q.1.1 z ∨
                mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
                mckayWormaldDSwitchingReverseY4 q.1.1 z} :=
      Fintype.card_le_of_injective f (by
        intro x y hxy
        apply Subtype.ext
        exact congrArg (fun z => z.1) hxy)
    have h34 :
        Fintype.card
            {z : α //
              mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
                mckayWormaldDSwitchingReverseY4 q.1.1 z} ≤
          Fintype.card
              {z : α // mckayWormaldDSwitchingReverseY3 q.1.1 z} +
            Fintype.card
              {z : α // mckayWormaldDSwitchingReverseY4 q.1.1 z} :=
      Fintype.card_subtype_or _ _
    have h234 :
        Fintype.card
            {z : α //
              mckayWormaldDSwitchingReverseY2 q.1.1 z ∨
                mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
                mckayWormaldDSwitchingReverseY4 q.1.1 z} ≤
          Fintype.card
              {z : α // mckayWormaldDSwitchingReverseY2 q.1.1 z} +
            Fintype.card
              {z : α // mckayWormaldDSwitchingReverseY3 q.1.1 z} +
            Fintype.card
              {z : α // mckayWormaldDSwitchingReverseY4 q.1.1 z} := by
      calc
        _ ≤ Fintype.card
              {z : α // mckayWormaldDSwitchingReverseY2 q.1.1 z} +
            Fintype.card
              {z : α //
                mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
                  mckayWormaldDSwitchingReverseY4 q.1.1 z} :=
          Fintype.card_subtype_or _ _
        _ ≤ _ := by
          simpa only [Nat.add_assoc] using Nat.add_le_add_left h34 _
    calc
      _ ≤ Fintype.card
            {z : α //
              mckayWormaldDSwitchingReverseY1 q.1.1 z ∨
                mckayWormaldDSwitchingReverseY2 q.1.1 z ∨
                mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
                mckayWormaldDSwitchingReverseY4 q.1.1 z} := hcard
      _ ≤ Fintype.card
            {z : α // mckayWormaldDSwitchingReverseY1 q.1.1 z} +
          Fintype.card
            {z : α //
              mckayWormaldDSwitchingReverseY2 q.1.1 z ∨
                mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
                mckayWormaldDSwitchingReverseY4 q.1.1 z} :=
        Fintype.card_subtype_or _ _
      _ ≤ _ := by
        simpa only [Nat.add_assoc] using Nat.add_le_add_left h234 _
  calc
    _ ≤ ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        (Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY1 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY2 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY3 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4 q.1.1 z}) := by
      exact Finset.sum_le_sum (fun q hq => hterm q)
    _ = _ := by
      simp only [Finset.sum_add_distrib]

/-- Summed over the class with one double link fewer (no triple links), the bad reverse choices
number at most `|C|` times the sum of the `Y₁`, `Y₂`, `Y₃` and `Y₄` coefficients, with the `Y₄`
coefficient `16 * (δ - 1) * (d - 2) * (n * d * (d - 1))`. -/
theorem mckayWormaldDSwitching_reverseBadChoice_classAggregate_le_sharpY4
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseBadChoice q.1.1 z}) ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          3 * (n * d * (d - 1)) * d ^ 3 +
          2 * (2 * i.1.1) * (d * (d - 1)) *
            (n * d * (d - 1)) +
          6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
          2 * (4 * (i.2.1.1 - 1)) * d *
            (n * d * (d - 1)) +
          16 * (i.2.1.1 - 1) * (d - 2) *
            (n * d * (d - 1))) := by
  let C : ℕ := Fintype.card
    (mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i))
  let A : ℕ := n * d * (d - 1)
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
  let B1 : ℕ :=
    A * (d * (d - 1)) +
      8 * A * d ^ 2 +
      2 * (2 * i.1.1) * (d * (d - 1)) * A +
      6 * (2 * i.1.1) * d * A +
      2 * (4 * (i.2.1.1 - 1)) * d * A
  let B23 : ℕ := 3 * A * d ^ 3
  let B4 : ℕ := 16 * (i.2.1.1 - 1) * (d - 2) * A
  have hcases : Sbad ≤ S1 + S2 + S3 + S4 := by
    simpa [Sbad, S1, S2, S3, S4] using
      (mckayWormaldDSwitching_reverseBadChoice_classAggregate_le_yCases i)
  have h1 : S1 ≤ C * B1 := by
    simpa [S1, C, B1, A] using
      (mckayWormaldDSwitching_reverseY1_classAggregate_le i hzero)
  have h23 : S2 + S3 ≤ C * B23 := by
    simpa [S2, S3, C, B23, A] using
      (mckayWormaldDSwitching_reverseY2Y3_classAggregate_le i)
  have h4 : S4 ≤ C * B4 := by
    simpa [S4, C, B4, A] using
      (mckayWormaldDSwitching_reverseY4_classAggregate_le i hzero)
  have hsum : S1 + (S2 + S3) + S4 ≤ C * B1 + C * B23 + C * B4 := by
    calc
      S1 + (S2 + S3) + S4 ≤ C * B1 + (S2 + S3) + S4 := by
        exact Nat.add_le_add_right (Nat.add_le_add_right h1 (S2 + S3)) S4
      _ ≤ C * B1 + C * B23 + S4 := by
        exact Nat.add_le_add_right
          (Nat.add_le_add_left h23 (C * B1)) S4
      _ ≤ C * B1 + C * B23 + C * B4 := by
        exact Nat.add_le_add_left h4 (C * B1 + C * B23)
  calc
    Sbad ≤ S1 + S2 + S3 + S4 := hcases
    _ = S1 + (S2 + S3) + S4 := by ring
    _ ≤ C * B1 + C * B23 + C * B4 := hsum
    _ = Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) *
        (n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          3 * (n * d * (d - 1)) * d ^ 3 +
          2 * (2 * i.1.1) * (d * (d - 1)) *
            (n * d * (d - 1)) +
          6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
          2 * (4 * (i.2.1.1 - 1)) * d *
            (n * d * (d - 1)) +
          16 * (i.2.1.1 - 1) * (d - 2) *
            (n * d * (d - 1))) := by
      simp [C, A, B1, B23, B4]
      ring

/-- Lower bound on the valid reverse switchings from the class with one double link fewer (no
triple links): the `(n * d * (d - 1)) ^ 2` initial choices per pairing minus the bad-choice bound,
in natural-number arithmetic. -/
theorem mckayWormaldDSwitching_reverseClassFiber_card_ge_validLabels_sharpY4
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        ((n * d * (d - 1)) ^ 2 -
          (n * d * (d - 1) * (d * (d - 1)) +
            8 * (n * d * (d - 1)) * d ^ 2 +
            3 * (n * d * (d - 1)) * d ^ 3 +
            2 * (2 * i.1.1) * (d * (d - 1)) *
              (n * d * (d - 1)) +
            6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
            2 * (4 * (i.2.1.1 - 1)) * d *
              (n * d * (d - 1)) +
            16 * (i.2.1.1 - 1) * (d - 2) *
              (n * d * (d - 1)))) ≤
      ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {x : mckayWormaldDSwitchingLabel n d //
            mckayWormaldDSwitchingReversePredicate q.1.1 x} := by
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let C : ℕ := Fintype.card P
  let M : ℕ := (n * d * (d - 1)) ^ 2
  let B : ℕ :=
    n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      3 * (n * d * (d - 1)) * d ^ 3 +
      2 * (2 * i.1.1) * (d * (d - 1)) *
        (n * d * (d - 1)) +
      6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
      2 * (4 * (i.2.1.1 - 1)) * d *
        (n * d * (d - 1)) +
      16 * (i.2.1.1 - 1) * (d - 2) *
        (n * d * (d - 1))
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
  have hbad : (∑ q : P, bad q) ≤ C * B := by
    simpa [P, C, B, bad] using
      (mckayWormaldDSwitching_reverseBadChoice_classAggregate_le_sharpY4
        i hzero)
  have hbad_le : ∀ q : P, bad q ≤ M := by
    intro q
    have h := Fintype.card_subtype_le
      (fun z : mckayWormaldDSwitchingReverseInitialChoice n d =>
        mckayWormaldDSwitchingReverseBadChoice q.1.1 z)
    simpa [bad, M, mckayWormaldDSwitchingReverseInitialChoice_card] using h
  have hterm : ∀ q : P, M - bad q ≤ valid q := by
    intro q
    have hgood : good q = M - bad q := by
      have h := Fintype.card_subtype_compl
        (fun z : mckayWormaldDSwitchingReverseInitialChoice n d =>
          mckayWormaldDSwitchingReverseBadChoice q.1.1 z)
      rw [mckayWormaldDSwitchingReverseInitialChoice_card] at h
      simpa [good, bad, M] using h
    have hvalid : good q ≤ valid q := by
      simpa [good, valid] using
        (mckayWormaldDSwitching_reverseValidLabel_card_ge_exclusionComplement
          q.1.1)
    exact hgood.symm ▸ hvalid
  have hsum :
      (∑ q : P, (M - bad q)) ≤ ∑ q : P, valid q := by
    apply Finset.sum_le_sum
    intro q hq
    exact hterm q
  have hsum_eq :
      (∑ q : P, (M - bad q)) = C * M - ∑ q : P, bad q := by
    rw [Finset.sum_tsub_distrib (s := Finset.univ)]
    · simp [C]
    · intro q hq
      exact hbad_le q
  have hsum' : C * M - ∑ q : P, bad q ≤ ∑ q : P, valid q := by
    rw [← hsum_eq]
    exact hsum
  have hfinal : C * (M - B) ≤ ∑ q : P, valid q := by
    calc
      C * (M - B) = C * M - C * B := Nat.mul_sub_left_distrib _ _ _
      _ ≤ C * M - ∑ q : P, bad q := Nat.sub_le_sub_left hbad _
      _ ≤ ∑ q : P, valid q := hsum'
  simpa [P, C, M, B, valid] using hfinal

/-- The lower bound on valid reverse switchings per pairing divided by the forward candidate
count `4δ * (n * d - 4δ) ^ 2`.  This is the lower half of the ratio bound of Lemma 4.4; the upper
half uses the averaged forward bound. -/
def mckayWormaldDSwitching_cleanReverseEndpoint
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℝ :=
  (((n * d * (d - 1)) ^ 2 -
      (n * d * (d - 1) * (d * (d - 1)) +
        8 * (n * d * (d - 1)) * d ^ 2 +
        3 * (n * d * (d - 1)) * d ^ 3 +
        2 * (2 * i.1.1) * (d * (d - 1)) *
          (n * d * (d - 1)) +
        6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
        2 * (4 * (i.2.1.1 - 1)) * d *
          (n * d * (d - 1)) +
        16 * (i.2.1.1 - 1) * (d - 2) *
          (n * d * (d - 1))) : ℕ) : ℝ) /
    ((4 * i.2.1.1 *
      (n * d - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ)

/-- The lower ratio bound of Lemma 4.4 in real arithmetic, without loops.  The natural-number
version `mckayWormaldDSwitching_cleanReverseEndpoint` uses truncated subtraction; when its
numerator is nonnegative the two agree
(`mckayWormaldDSwitching_cleanReverseEndpoint_eq_signed_of_zeroLoop`). -/
def mckayWormaldDSwitching_cleanReverseEndpointSigned
    (n d delta : ℕ) : ℝ :=
  (((n * d * (d - 1) : ℕ) : ℝ) ^ 2 -
      ((n * d * (d - 1) : ℕ) : ℝ) *
        ((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
          2 * (4 * (delta - 1)) * d +
          16 * (delta - 1) * (d - 2) : ℕ) : ℝ)) /
    (4 * (delta : ℝ) *
      (((n * d : ℕ) : ℝ) - 4 * (delta : ℝ)) ^ 2)

/-- Without loops, for `0 < δ`, `4δ < n * d`, and when the subtraction in the numerator does not
truncate, `mckayWormaldDSwitching_cleanReverseEndpoint` equals the real expression
`mckayWormaldDSwitching_cleanReverseEndpointSigned`. -/
theorem mckayWormaldDSwitching_cleanReverseEndpoint_eq_signed_of_zeroLoop
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (hdelta : 0 < i.2.1.1)
    (hres : 4 * i.2.1.1 < n * d)
    (hnum :
      (n * d * (d - 1) : ℕ) ^ 2 ≥
        n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          3 * (n * d * (d - 1)) * d ^ 3 +
          2 * (4 * (i.2.1.1 - 1)) * d * (n * d * (d - 1)) +
          16 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))) :
    mckayWormaldDSwitching_cleanReverseEndpoint i =
      mckayWormaldDSwitching_cleanReverseEndpointSigned n d i.2.1.1 := by
  simp [mckayWormaldDSwitching_cleanReverseEndpoint,
    mckayWormaldDSwitching_cleanReverseEndpointSigned, hloop]
  rw [Nat.cast_sub hnum]
  have hsub :
      ((n * d - 4 * i.2.1.1 : ℕ) : ℝ) =
        (n * d : ℝ) - 4 * (i.2.1.1 : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hsub]
  have hdeltaR : (0 : ℝ) < (i.2.1.1 : ℝ) := by
    exact_mod_cast hdelta
  have hresR : (0 : ℝ) < (n * d : ℝ) - 4 * (i.2.1.1 : ℝ) := by
    have hresR' : (4 * (i.2.1.1 : ℝ)) < (n * d : ℝ) := by
      exact_mod_cast hres
    linarith
  have hden : (0 : ℝ) <
      4 * (i.2.1.1 : ℝ) *
        ((n * d : ℝ) - 4 * (i.2.1.1 : ℝ)) ^ 2 := by
    positivity
  field_simp [ne_of_gt hden, ne_of_gt hresR, ne_of_gt hdeltaR]
  push_cast
  ring

/-- Lower half of Lemma 4.4: `mckayWormaldDSwitching_cleanReverseEndpoint i` is at most the class
ratio `|C_{0,δ,0}| / |C_{0,δ-1,0}|`. -/
theorem mckayWormaldDSwitching_cleanAdjacentClass_ratio_ge_sharpY4
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0)
    (hpred : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)))
    (hforward : 0 < 4 * i.2.1.1 *
      (n * d - 4 * i.2.1.1) ^ 2) :
    mckayWormaldDSwitching_cleanReverseEndpoint i ≤
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ) := by
  have hreverse :=
    mckayWormaldDSwitching_reverseClassFiber_card_ge_validLabels_sharpY4
      i htriple
  have hclass := mckayWormaldDSwitching_classFiber_card_eq_sum i hi
  have hforward' :=
    mckayWormaldDSwitching_forwardClassFiber_card_le_initialChoices i htriple
  have hforward'' :
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingForwardPredicate p.1.1 x}) ≤
        Fintype.card (mckayWormaldConfigurationClass i) *
          (4 * i.2.1.1 * (n * d - 4 * i.2.1.1) ^ 2) := by
    simpa [hloop] using hforward'
  have hinc :
      Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) *
          ((n * d * (d - 1)) ^ 2 -
            (n * d * (d - 1) * (d * (d - 1)) +
              8 * (n * d * (d - 1)) * d ^ 2 +
              3 * (n * d * (d - 1)) * d ^ 3 +
              2 * (2 * i.1.1) * (d * (d - 1)) *
                (n * d * (d - 1)) +
              6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
              2 * (4 * (i.2.1.1 - 1)) * d *
                (n * d * (d - 1)) +
              16 * (i.2.1.1 - 1) * (d - 2) *
                (n * d * (d - 1)))) ≤
        Fintype.card (mckayWormaldConfigurationClass i) *
          (4 * i.2.1.1 * (n * d - 4 * i.2.1.1) ^ 2) := by
    calc
      _ ≤ ∑ q : mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i),
          Fintype.card
            {x : mckayWormaldDSwitchingLabel n d //
              mckayWormaldDSwitchingReversePredicate q.1.1 x} := hreverse
      _ = ∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {x : mckayWormaldDSwitchingLabel n d //
              mckayWormaldDSwitchingForwardPredicate p.1.1 x} :=
        hclass.symm
      _ ≤ _ := hforward''
  have hpredR :
      (0 : ℝ) <
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ) := by
    exact_mod_cast hpred
  have hforwardR :
      (0 : ℝ) <
        ((4 * i.2.1.1 * (n * d - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hforward
  have hincR :
      (Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) : ℝ) *
          (((n * d * (d - 1)) ^ 2 -
            (n * d * (d - 1) * (d * (d - 1)) +
              8 * (n * d * (d - 1)) * d ^ 2 +
              3 * (n * d * (d - 1)) * d ^ 3 +
              2 * (2 * i.1.1) * (d * (d - 1)) *
                (n * d * (d - 1)) +
              6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
              2 * (4 * (i.2.1.1 - 1)) * d *
                (n * d * (d - 1)) +
              16 * (i.2.1.1 - 1) * (d - 2) *
                (n * d * (d - 1))) : ℕ) : ℝ) ≤
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          ((4 * i.2.1.1 * (n * d - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hinc
  apply (div_le_div_iff₀ hforwardR hpredR).2
  calc
    (((n * d * (d - 1)) ^ 2 -
        (n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          3 * (n * d * (d - 1)) * d ^ 3 +
          2 * (2 * i.1.1) * (d * (d - 1)) *
            (n * d * (d - 1)) +
          6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
          2 * (4 * (i.2.1.1 - 1)) * d *
            (n * d * (d - 1)) +
          16 * (i.2.1.1 - 1) * (d - 2) *
            (n * d * (d - 1))) : ℕ) : ℝ) *
        (Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) : ℝ) ≤
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
        ((4 * i.2.1.1 * (n * d - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) := by
      simpa only [mul_comm] using hincR
    _ = (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
        ((4 * i.2.1.1 * (n * d - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) := rfl

/-- Lower half of Lemma 4.4 in the real form `mckayWormaldDSwitching_cleanReverseEndpointSigned`. -/
theorem mckayWormaldDSwitching_cleanAdjacentClass_ratio_ge_sharpY4_signed
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hdelta : 0 < i.2.1.1)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0)
    (hpred : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)))
    (hforward : 0 < 4 * i.2.1.1 *
      (n * d - 4 * i.2.1.1) ^ 2)
    (hres : 4 * i.2.1.1 < n * d)
    (hnum :
      (n * d * (d - 1) : ℕ) ^ 2 ≥
        n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          3 * (n * d * (d - 1)) * d ^ 3 +
          2 * (4 * (i.2.1.1 - 1)) * d * (n * d * (d - 1)) +
          16 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))) :
    mckayWormaldDSwitching_cleanReverseEndpointSigned n d i.2.1.1 ≤
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ) := by
  rw [← mckayWormaldDSwitching_cleanReverseEndpoint_eq_signed_of_zeroLoop
    i hloop hdelta hres hnum]
  exact mckayWormaldDSwitching_cleanAdjacentClass_ratio_ge_sharpY4
    i hdelta hloop htriple hpred hforward

set_option maxHeartbeats 2400000 in
/-- Lemma 4.4 for a class `C_{0,δ,0}` with `δ > 0`: the class ratio
`|C_{0,δ,0}| / |C_{0,δ-1,0}|` lies between the reverse lower bound
`mckayWormaldDSwitching_cleanReverseEndpoint` and `|C_{0,δ,0}| * (n * d * (d - 1)) ^ 2 / A`,
where `A` is the averaged forward lower bound.  The upper bound keeps the class average of the
double-link degrees rather than a pointwise bound. -/
theorem mckayWormaldDSwitching_cleanAdjacentClass_ratio_bracket
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0)
    (hpred : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)))
    (hforward : 0 < 4 * i.2.1.1 *
      (n * d - 4 * i.2.1.1) ^ 2)
    (hA : 0 < mckayWormaldDSwitching_cleanAveragedForwardEndpoint i) :
    mckayWormaldDSwitching_cleanReverseEndpoint i ≤
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexDoublePred i)) : ℝ) ∧
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexDoublePred i)) : ℝ) ≤
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          (((n * d * (d - 1)) ^ 2 : ℕ) : ℝ) /
            (mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℝ) := by
  have hlower :=
    mckayWormaldDSwitching_cleanAdjacentClass_ratio_ge_sharpY4
      i hi hloop htriple hpred hforward
  have hupp :=
    mckayWormaldDSwitching_cleanAdjacentClass_ratio_le_averaged
      i hi hloop htriple hA
  constructor
  · exact hlower
  · exact hupp

/-- The class ratio `|C_i| / |C_{pred i}|` equals the average number of valid reverse switchings
over `C_{pred i}` divided by the average number of valid forward switchings over `C_i`: the
switching gives a bijection between the valid forward and reverse labels. -/
theorem mckayWormaldDSwitching_classRatio_eq_reverseAverage_div_forwardAverage
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hpred : 0 < Fintype.card
      (mckayWormaldConfigurationClass (mckayWormaldClassIndexDoublePred i)))
    (hforward : 0 < ∑ p : mckayWormaldConfigurationClass i,
      Fintype.card {x : mckayWormaldDSwitchingLabel n d //
        mckayWormaldDSwitchingForwardPredicate p.1.1 x}) :
    ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) : ℝ)) =
      ((((∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q.1.1 x} : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) : ℝ)) /
      (((∑ p : mckayWormaldConfigurationClass i,
        Fintype.card {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingForwardPredicate p.1.1 x} : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ))) := by
  have hclass :=
    mckayWormaldDSwitching_classFiber_card_eq_sum i hi
  have hCi : (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hcard)
  have hCp : (Fintype.card
      (mckayWormaldConfigurationClass (mckayWormaldClassIndexDoublePred i)) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hpred)
  have hF :
      ((∑ p : mckayWormaldConfigurationClass i,
        Fintype.card {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingForwardPredicate p.1.1 x} : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hforward)
  have hclassR :
      ((∑ p : mckayWormaldConfigurationClass i,
        Fintype.card {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingForwardPredicate p.1.1 x} : ℕ) : ℝ) =
      ((∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q.1.1 x} : ℕ) : ℝ) :=
    congrArg (fun x : ℕ => (x : ℝ)) hclass
  rw [← hclassR]
  field_simp

end
end
end Games.FeigeKilian
