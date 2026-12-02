import Games.FeigeKilian.McKayWormald.P1.ActualSource
import Games.FeigeKilian.McKayWormald.FixedD.Fiber
import Games.FeigeKilian.McKayWormald.FixedD.Moment

/-!
# McKay--Wormald: conditioning the `P₁` source events on `(D(P), S(P))`

In Lemma 4.4 of McKay--Wormald, the source-link events of the `P₁` term are averaged over the
pairing class while the double-link graph `D` and the single-link graph `S` of each pairing are
kept available. This file carries out that conditioning. For a pairing in a fixed `(D, S)` fibre
of a class with no loops and no triple links, the number of pairs `(a, b)` with the `p1p2` event
is `2 ∑ᵥ deg_D(v) ∑_{w ∼_S v} deg_S(w)`. The partner involutions on double-link and single-link
endpoints show that the four events `p1p2`, `p2p4`, `p5p6`, `p6p8` have the same count, so the
four-event class aggregate is four times the `p1p2` one, and it is written as a sum over the
`(D, S)` fibres.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The single-link endpoints lying in cell `v`. -/
noncomputable def mckayWormaldSingleLinkEndpointAtCell {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (v : Fin n) :
    Type :=
  {x : mckayWormaldSingleLinkEndpoint p // x.1.1 = v}

noncomputable instance mckayWormaldSingleLinkEndpointAtCellFintype {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (v : Fin n) :
    Fintype (mckayWormaldSingleLinkEndpointAtCell p v) := by
  unfold mckayWormaldSingleLinkEndpointAtCell
  infer_instance

/-- Cell `v` contains exactly one single-link endpoint for each single-link neighbour, so their
number is the single-link degree of `v`. -/
theorem mckayWormaldSingleLinkEndpointAtCell_card
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) (v : Fin n) :
    Fintype.card (mckayWormaldSingleLinkEndpointAtCell p v) =
      mckayWormaldSingleLinkCellDegree p v := by
  let W : Type := {w : Fin n // v ≠ w ∧ pairingCellMultiplicity p w v = 1}
  let U : W → Type := fun w => pairingCellFiber p v w.1
  let E : Type := mckayWormaldSingleLinkEndpointAtCell p v
  let e : E ≃ Σ w : W, U w :=
    { toFun := fun x =>
        let hxcell : x.1.1.1 = v := x.2
        let w : W := ⟨(p.1 x.1.1).1, by
          constructor
          · intro hvw
            apply x.1.2.1
            exact hxcell.trans hvw
          · rw [mckayWormald_pairingCellMultiplicity_comm p (p.1 x.1.1).1 v]
            simpa only [hxcell] using x.1.2.2⟩
        ⟨w, ⟨x.1.1.2, by
          have hxpoint : (v, x.1.1.2) = x.1.1 := by
            apply Prod.ext
            · exact hxcell.symm
            · rfl
          rw [hxpoint]⟩⟩
      invFun := fun z =>
        let hmate : (p.1 (v, z.2.1)).1 = z.1.1 := z.2.2
        let hne : v ≠ (p.1 (v, z.2.1)).1 := by
          intro hvw
          apply z.1.2.1
          exact hvw.trans hmate
        let hmult : pairingCellMultiplicity p v (p.1 (v, z.2.1)).1 = 1 := by
          rw [hmate]
          rw [mckayWormald_pairingCellMultiplicity_comm p v z.1.1]
          exact z.1.2.2
        let x0 : mckayWormaldSingleLinkEndpoint p :=
          ⟨(v, z.2.1), ⟨hne, hmult⟩⟩
        ⟨x0, rfl⟩
      left_inv := by
        intro x
        apply Subtype.ext
        apply Subtype.ext
        have hxcell := x.2
        have hxpoint : (v, x.1.1.2) = x.1.1 := by
          apply Prod.ext
          · exact hxcell.symm
          · rfl
        exact hxpoint
      right_inv := by
        rintro ⟨w, u⟩
        apply Sigma.subtype_ext
        · apply Subtype.ext
          exact u.2
        · rfl }
  have hcard : Fintype.card E = ∑ w : W, Fintype.card (U w) := by
    rw [Fintype.card_congr e, Fintype.card_sigma]
  have hcell : ∀ w : W, Fintype.card (U w) = 1 := by
    intro w
    change pairingCellMultiplicity p v w.1 = 1
    rw [mckayWormald_pairingCellMultiplicity_comm p v w.1]
    exact w.2.2
  rw [hcard]
  calc
    (∑ w : W, Fintype.card (U w)) = ∑ _w : W, 1 := by
      apply Finset.sum_congr rfl
      intro w hw
      exact hcell w
    _ = Fintype.card W := by simp
    _ = mckayWormaldSingleLinkCellDegree p v := by
      rfl

/-- Replacing a double-link endpoint by its partner is an involution of the double-link
endpoints. Together with `mckayWormaldSingleLinkEndpoint_mateEquiv` it identifies the four
source-event orientations of the `P₁` term. -/
noncomputable def mckayWormaldDoubleLinkEndpoint_mateEquiv {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    mckayWormaldDoubleLinkEndpoint p ≃ mckayWormaldDoubleLinkEndpoint p :=
  { toFun := fun a =>
      ⟨p.1 a.1, by
        constructor
        · intro h
          apply a.2.1
          have hp := p.property.1 a.1
          have h' : (p.1 a.1).1 = a.1.1 := by
            simpa [hp] using h
          exact h'.symm
        · have hp := p.property.1 a.1
          rw [hp]
          rw [mckayWormald_pairingCellMultiplicity_comm p]
          exact a.2.2⟩
    invFun := fun a =>
      ⟨p.1 a.1, by
        constructor
        · intro h
          apply a.2.1
          have hp := p.property.1 a.1
          have h' : (p.1 a.1).1 = a.1.1 := by
            simpa [hp] using h
          exact h'.symm
        · have hp := p.property.1 a.1
          rw [hp]
          rw [mckayWormald_pairingCellMultiplicity_comm p]
          exact a.2.2⟩
    left_inv := by
      intro a
      apply Subtype.ext
      exact p.property.1 a.1
    right_inv := by
      intro a
      apply Subtype.ext
      exact p.property.1 a.1 }

/-- Replacing a single-link endpoint by its partner is an involution of the single-link
endpoints. -/
noncomputable def mckayWormaldSingleLinkEndpoint_mateEquiv {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    mckayWormaldSingleLinkEndpoint p ≃ mckayWormaldSingleLinkEndpoint p :=
  { toFun := fun b =>
      ⟨p.1 b.1, by
        constructor
        · intro h
          apply b.2.1
          have hp := p.property.1 b.1
          have h' : (p.1 b.1).1 = b.1.1 := by
            simpa [hp] using h
          exact h'.symm
        · have hp := p.property.1 b.1
          rw [hp]
          rw [mckayWormald_pairingCellMultiplicity_comm p]
          exact b.2.2⟩
    invFun := fun b =>
      ⟨p.1 b.1, by
        constructor
        · intro h
          apply b.2.1
          have hp := p.property.1 b.1
          have h' : (p.1 b.1).1 = b.1.1 := by
            simpa [hp] using h
          exact h'.symm
        · have hp := p.property.1 b.1
          rw [hp]
          rw [mckayWormald_pairingCellMultiplicity_comm p]
          exact b.2.2⟩
    left_inv := by
      intro b
      apply Subtype.ext
      exact p.property.1 b.1
    right_inv := by
      intro b
      apply Subtype.ext
      exact p.property.1 b.1 }

/-- In a fixed `(D, S)` fibre of a class with no loops and no triple links, the
number of pairs `(a, b)` with the `p1p2` event is `2 ∑ᵥ deg_D(v) ∑_{w ∼_S v} deg_S(w)`. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_pairCarrier_card_eq_fixedProfile
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (hiell : i.1.1 = 0) (hit : i.2.2.1 = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :
    Fintype.card
        {ab : mckayWormaldDoubleLinkEndpoint p.1.1.1.1 ×
            mckayWormaldSingleLinkEndpoint p.1.1.1.1 //
          mckayWormaldDSwitchingForwardP1_p1p2Carrier p.1.1.1.1 ab} =
      2 * ∑ v : Fin n, D.degree v *
        (∑ w ∈ S.neighborFinset v, S.degree w) := by
  let q := p.1.1.1.1
  have hD0 : mckayWormaldDoubleLinkGraph q = D := by
    exact p.1.2
  have hS0 : mckayWormaldSingleLinkGraph q = S := by
    exact p.2
  have hprofile (u v : Fin n) :
      pairingCellMultiplicity q u v =
        if D.Adj u v then 2 else if S.Adj u v then 1 else 0 := by
    simpa [q] using
      (mckayWormaldDoubleLinkSingleLinkFiber_cellMultiplicity_eq_profile
        i D S hiell hit p u v)
  have hdouble (v : Fin n) :
      Fintype.card {a : mckayWormaldDoubleLinkEndpoint q // a.1.1 = v} =
        2 * D.degree v := by
    calc
      Fintype.card {a : mckayWormaldDoubleLinkEndpoint q // a.1.1 = v} =
          Fintype.card (mckayWormaldDoubleLinkEndpointAtCell q v) := by
            rfl
      _ = 2 * mckayWormaldDoubleLinkCellDegree q v :=
        mckayWormaldDoubleLinkEndpointAtCell_card q v
      _ = 2 * D.degree v := by
        congr 1
        calc
          mckayWormaldDoubleLinkCellDegree q v =
              (mckayWormaldDoubleLinkGraph q).degree v :=
            (mckayWormaldDoubleLinkGraph_degree_eq_cellDegree q v).symm
          _ = D.degree v := congrArg (fun G : SimpleGraph (Fin n) => G.degree v) hD0
  have hsingle (w : Fin n) :
      Fintype.card {b : mckayWormaldSingleLinkEndpoint q // b.1.1 = w} =
        S.degree w := by
    calc
      Fintype.card {b : mckayWormaldSingleLinkEndpoint q // b.1.1 = w} =
          Fintype.card (mckayWormaldSingleLinkEndpointAtCell q w) := by
            rfl
      _ = mckayWormaldSingleLinkCellDegree q w :=
        mckayWormaldSingleLinkEndpointAtCell_card q w
      _ = (mckayWormaldSingleLinkGraph q).degree w :=
        (mckayWormaldSingleLinkGraph_degree_eq_cellDegree q w).symm
      _ = S.degree w := congrArg (fun G : SimpleGraph (Fin n) => G.degree w) hS0
  have hcondition (v : Fin n) :
      Fintype.card
          {b : mckayWormaldSingleLinkEndpoint q //
            pairingCellMultiplicity q b.1.1 v = 1} =
        ∑ w ∈ S.neighborFinset v, S.degree w := by
    let B : Type := {b : mckayWormaldSingleLinkEndpoint q //
      pairingCellMultiplicity q b.1.1 v = 1}
    let C : Type := Σ w : {w : Fin n // S.Adj v w},
      mckayWormaldSingleLinkEndpointAtCell q w.1
    let e : B ≃ C :=
      { toFun := fun b =>
          let hSwv : S.Adj b.1.1.1 v := by
            have hb := b.2
            rw [hprofile] at hb
            by_cases hD : D.Adj b.1.1.1 v
            · simp [hD] at hb
            · by_cases hS : S.Adj b.1.1.1 v
              · exact hS
              · simp [hD, hS] at hb
          let w : {w : Fin n // S.Adj v w} :=
            ⟨b.1.1.1, (S.adj_comm _ _).mp hSwv⟩
          ⟨w, ⟨b.1, rfl⟩⟩
        invFun := fun z =>
          let hSwv : S.Adj z.1.1 v := (S.adj_comm _ _).mp z.1.2
          let hD : ¬ D.Adj z.1.1 v := by
            intro hD'
            exact
              (SimpleGraph.disjoint_left.mp
                (mckayWormaldDoubleLinkSingleLinkFiber_disjoint i D S p)
                z.1.1 v hD') hSwv
          let hmult : pairingCellMultiplicity q z.1.1 v = 1 := by
            rw [hprofile]
            simp [hD, hSwv]
          ⟨z.2.1, by simpa [z.2.2] using hmult⟩
        left_inv := by
          intro b
          apply Subtype.ext
          rfl
        right_inv := by
          rintro ⟨w, b⟩
          apply Sigma.subtype_ext
          · apply Subtype.ext
            exact b.2
          · apply Subtype.ext
            rfl }
    have hcard : Fintype.card B =
        ∑ w : {w : Fin n // S.Adj v w},
          Fintype.card (mckayWormaldSingleLinkEndpointAtCell q w.1) := by
      rw [Fintype.card_congr e, Fintype.card_sigma]
    rw [hcard]
    calc
      (∑ w : {w : Fin n // S.Adj v w},
          Fintype.card (mckayWormaldSingleLinkEndpointAtCell q w.1)) =
          ∑ w : {w : Fin n // S.Adj v w}, S.degree w.1 := by
        apply Finset.sum_congr rfl
        intro w hw
        exact hsingle w.1
      _ = ∑ w ∈ S.neighborFinset v, S.degree w := by
        symm
        exact Finset.sum_subtype (S.neighborFinset v)
          (fun w => S.mem_neighborFinset v w) (fun w => S.degree w)
  let A : Type :=
    {ab : mckayWormaldDoubleLinkEndpoint q ×
        mckayWormaldSingleLinkEndpoint q //
      mckayWormaldDSwitchingForwardP1_p1p2Carrier q ab}
  let eAB : A ≃ Σ a : mckayWormaldDoubleLinkEndpoint q,
      {b : mckayWormaldSingleLinkEndpoint q //
        mckayWormaldDSwitchingForwardP1_p1p2Carrier q (a, b)} :=
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
      invFun := fun z => ⟨(z.1, z.2.1), z.2.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        rintro ⟨a, b⟩
        rfl }
  have hAcard : Fintype.card A =
      ∑ a : mckayWormaldDoubleLinkEndpoint q,
        Fintype.card
          {b : mckayWormaldSingleLinkEndpoint q //
            mckayWormaldDSwitchingForwardP1_p1p2Carrier q (a, b)} := by
    rw [Fintype.card_congr eAB, Fintype.card_sigma]
  have hAreindex :
      (∑ a : mckayWormaldDoubleLinkEndpoint q,
        Fintype.card
          {b : mckayWormaldSingleLinkEndpoint q //
            mckayWormaldDSwitchingForwardP1_p1p2Carrier q (a, b)}) =
        ∑ v : Fin n,
          ∑ a : {a : mckayWormaldDoubleLinkEndpoint q // a.1.1 = v},
            Fintype.card
              {b : mckayWormaldSingleLinkEndpoint q //
                mckayWormaldDSwitchingForwardP1_p1p2Carrier q (a.1, b)} := by
    let fA : mckayWormaldDoubleLinkEndpoint q → Fin n := fun a => a.1.1
    let eA : mckayWormaldDoubleLinkEndpoint q ≃
        Σ v : Fin n, {a : mckayWormaldDoubleLinkEndpoint q // fA a = v} :=
      (Equiv.sigmaFiberEquiv fA).symm
    calc
      (∑ a : mckayWormaldDoubleLinkEndpoint q,
          Fintype.card
            {b : mckayWormaldSingleLinkEndpoint q //
              mckayWormaldDSwitchingForwardP1_p1p2Carrier q (a, b)}) =
          ∑ z : (Σ v : Fin n,
              {a : mckayWormaldDoubleLinkEndpoint q // fA a = v}),
            Fintype.card
              {b : mckayWormaldSingleLinkEndpoint q //
                mckayWormaldDSwitchingForwardP1_p1p2Carrier q (z.2.1, b)} := by
        apply Fintype.sum_equiv eA
        intro a
        rfl
      _ = ∑ v : Fin n,
          ∑ a : {a : mckayWormaldDoubleLinkEndpoint q // a.1.1 = v},
            Fintype.card
              {b : mckayWormaldSingleLinkEndpoint q //
                mckayWormaldDSwitchingForwardP1_p1p2Carrier q (a.1, b)} := by
        rw [Fintype.sum_sigma]
  have hinner (v : Fin n) :
      (∑ a : {a : mckayWormaldDoubleLinkEndpoint q // a.1.1 = v},
        Fintype.card
          {b : mckayWormaldSingleLinkEndpoint q //
            mckayWormaldDSwitchingForwardP1_p1p2Carrier q (a.1, b)}) =
        (2 * D.degree v) *
          (∑ w ∈ S.neighborFinset v, S.degree w) := by
    have hpoint (a : {a : mckayWormaldDoubleLinkEndpoint q // a.1.1 = v}) :
        Fintype.card
            {b : mckayWormaldSingleLinkEndpoint q //
              mckayWormaldDSwitchingForwardP1_p1p2Carrier q (a.1, b)} =
          ∑ w ∈ S.neighborFinset v, S.degree w := by
      have he :
          {b : mckayWormaldSingleLinkEndpoint q //
              mckayWormaldDSwitchingForwardP1_p1p2Carrier q (a.1, b)} ≃
            {b : mckayWormaldSingleLinkEndpoint q //
              pairingCellMultiplicity q
                ((b.1 : Fin n × Fin d).1) v = 1} :=
        { toFun := fun b =>
            ⟨b.1, by
              have hb := b.2
              change pairingCellMultiplicity q
                ((b.1.1 : Fin n × Fin d).1)
                  ((a.1.1 : Fin n × Fin d).1) = 1 at hb
              simpa [a.2] using hb⟩
          invFun := fun b =>
            ⟨b.1, by
              change pairingCellMultiplicity q
                ((b.1.1 : Fin n × Fin d).1)
                  ((a.1.1 : Fin n × Fin d).1) = 1
              simpa [a.2] using b.2⟩
          left_inv := by
            intro b
            rfl
          right_inv := by
            intro b
            rfl }
      calc
        Fintype.card
              {b : mckayWormaldSingleLinkEndpoint q //
                mckayWormaldDSwitchingForwardP1_p1p2Carrier q (a.1, b)} =
            Fintype.card
              {b : mckayWormaldSingleLinkEndpoint q //
                pairingCellMultiplicity q
                  ((b.1 : Fin n × Fin d).1) v = 1} :=
              Fintype.card_congr he
        _ = ∑ w ∈ S.neighborFinset v, S.degree w := hcondition v
    calc
      (∑ a : {a : mckayWormaldDoubleLinkEndpoint q // a.1.1 = v},
          Fintype.card
            {b : mckayWormaldSingleLinkEndpoint q //
              mckayWormaldDSwitchingForwardP1_p1p2Carrier q (a.1, b)}) =
          ∑ _a : {a : mckayWormaldDoubleLinkEndpoint q // a.1.1 = v},
            (∑ w ∈ S.neighborFinset v, S.degree w) := by
        apply Finset.sum_congr rfl
        intro a ha
        exact hpoint a
      _ = Fintype.card {a : mckayWormaldDoubleLinkEndpoint q // a.1.1 = v} *
          (∑ w ∈ S.neighborFinset v, S.degree w) := by simp
      _ = (2 * D.degree v) *
          (∑ w ∈ S.neighborFinset v, S.degree w) := by rw [hdouble v]
  change Fintype.card A =
    2 * ∑ v : Fin n, D.degree v *
      (∑ w ∈ S.neighborFinset v, S.degree w)
  calc
    Fintype.card A =
        ∑ a : mckayWormaldDoubleLinkEndpoint q,
          Fintype.card
            {b : mckayWormaldSingleLinkEndpoint q //
              mckayWormaldDSwitchingForwardP1_p1p2Carrier q (a, b)} := hAcard
    _ = ∑ v : Fin n,
        ∑ a : {a : mckayWormaldDoubleLinkEndpoint q // a.1.1 = v},
          Fintype.card
            {b : mckayWormaldSingleLinkEndpoint q //
              mckayWormaldDSwitchingForwardP1_p1p2Carrier q (a.1, b)} := hAreindex
    _ = ∑ v : Fin n,
        (2 * D.degree v) *
          (∑ w ∈ S.neighborFinset v, S.degree w) := by
      apply Finset.sum_congr rfl
      intro v hv
      exact hinner v
    _ = 2 * ∑ v : Fin n, D.degree v *
          (∑ w ∈ S.neighborFinset v, S.degree w) := by
      calc
        (∑ v : Fin n,
            (2 * D.degree v) *
              (∑ w ∈ S.neighborFinset v, S.degree w)) =
            ∑ v : Fin n, 2 *
              (D.degree v * (∑ w ∈ S.neighborFinset v, S.degree w)) := by
          apply Finset.sum_congr rfl
          intro v hv
          ring
        _ = 2 * ∑ v : Fin n, D.degree v *
              (∑ w ∈ S.neighborFinset v, S.degree w) := by
          rw [Finset.mul_sum]

/-- The number of pairs `(a, b)` of a double-link and a single-link endpoint with the `p1p2`
event. -/
noncomputable def mckayWormaldDSwitchingForwardP1_p1p2PairCarrierCard
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) : ℕ :=
  Fintype.card
        {ab : mckayWormaldDoubleLinkEndpoint q ×
          mckayWormaldSingleLinkEndpoint q //
          mckayWormaldDSwitchingForwardP1_p1p2Carrier q ab}

/-- The number of pairs `(a, b)` of a double-link and a single-link endpoint with the `p2p4`
event. -/
noncomputable def mckayWormaldDSwitchingForwardP1_p2p4PairCarrierCard
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) : ℕ :=
  Fintype.card
        {ab : mckayWormaldDoubleLinkEndpoint q ×
          mckayWormaldSingleLinkEndpoint q //
          mckayWormaldDSwitchingForwardP1_p2p4Carrier q ab}

/-- The number of pairs `(a, b)` of a double-link and a single-link endpoint with the `p5p6`
event. -/
noncomputable def mckayWormaldDSwitchingForwardP1_p5p6PairCarrierCard
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) : ℕ :=
  Fintype.card
        {ab : mckayWormaldDoubleLinkEndpoint q ×
          mckayWormaldSingleLinkEndpoint q //
          mckayWormaldDSwitchingForwardP1_p5p6Carrier q ab}

/-- The number of pairs `(a, b)` of a double-link and a single-link endpoint with the `p6p8`
event. -/
noncomputable def mckayWormaldDSwitchingForwardP1_p6p8PairCarrierCard
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) : ℕ :=
  Fintype.card
        {ab : mckayWormaldDoubleLinkEndpoint q ×
            mckayWormaldSingleLinkEndpoint q //
          mckayWormaldDSwitchingForwardP1_p6p8Carrier q ab}

/-- The sum of the four pair counts for the `p1p2`, `p2p4`, `p5p6` and `p6p8` events, the four
source events of the `X₂` case of McKay--Wormald's d-switching count. -/
noncomputable def mckayWormaldDSwitchingForwardP1_fourBranchPairCarrierCard
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) : ℕ :=
  mckayWormaldDSwitchingForwardP1_p1p2PairCarrierCard q +
    mckayWormaldDSwitchingForwardP1_p2p4PairCarrierCard q +
    mckayWormaldDSwitchingForwardP1_p5p6PairCarrierCard q +
    mckayWormaldDSwitchingForwardP1_p6p8PairCarrierCard q

/-- The partner involutions show that the `p2p4`, `p5p6` and `p6p8` pair counts equal the `p1p2`
pair count. -/
theorem mckayWormaldDSwitchingForwardP1_pairCarrier_orientations_eq_p1p2
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    mckayWormaldDSwitchingForwardP1_p2p4PairCarrierCard q =
        mckayWormaldDSwitchingForwardP1_p1p2PairCarrierCard q ∧
      mckayWormaldDSwitchingForwardP1_p5p6PairCarrierCard q =
        mckayWormaldDSwitchingForwardP1_p1p2PairCarrierCard q ∧
      mckayWormaldDSwitchingForwardP1_p6p8PairCarrierCard q =
        mckayWormaldDSwitchingForwardP1_p1p2PairCarrierCard q := by
  have h24 :
      Fintype.card
          {ab : mckayWormaldDoubleLinkEndpoint q ×
              mckayWormaldSingleLinkEndpoint q //
            mckayWormaldDSwitchingForwardP1_p2p4Carrier q ab} =
        Fintype.card
          {ab : mckayWormaldDoubleLinkEndpoint q ×
              mckayWormaldSingleLinkEndpoint q //
            mckayWormaldDSwitchingForwardP1_p1p2Carrier q ab} := by
    let e :
        {ab : mckayWormaldDoubleLinkEndpoint q ×
            mckayWormaldSingleLinkEndpoint q //
          mckayWormaldDSwitchingForwardP1_p2p4Carrier q ab} ≃
        {ab : mckayWormaldDoubleLinkEndpoint q ×
            mckayWormaldSingleLinkEndpoint q //
          mckayWormaldDSwitchingForwardP1_p1p2Carrier q ab} :=
      { toFun := fun ab =>
          ⟨ab.1, by
            simpa only [mckayWormaldDSwitchingForwardP1_p1p2Carrier,
              mckayWormaldDSwitchingForwardP1_p2p4Carrier,
              mckayWormald_pairingCellMultiplicity_comm] using ab.2⟩
        invFun := fun ab =>
          ⟨ab.1, by
            simpa only [mckayWormaldDSwitchingForwardP1_p1p2Carrier,
              mckayWormaldDSwitchingForwardP1_p2p4Carrier,
              mckayWormald_pairingCellMultiplicity_comm] using ab.2⟩
        left_inv := by
          intro ab
          apply Subtype.ext
          rfl
        right_inv := by
          intro ab
          apply Subtype.ext
          rfl }
    exact Fintype.card_congr e
  let eD := mckayWormaldDoubleLinkEndpoint_mateEquiv q
  let eS := mckayWormaldSingleLinkEndpoint_mateEquiv q
  have hD : ∀ a : mckayWormaldDoubleLinkEndpoint q, (eD a).1 = q.1 a.1 := by
    intro a
    rfl
  have hS : ∀ b : mckayWormaldSingleLinkEndpoint q, (eS b).1 = q.1 b.1 := by
    intro b
    rfl
  have hDi : ∀ a : mckayWormaldDoubleLinkEndpoint q,
      (eD.invFun a).1 = q.1 a.1 := by
    intro a
    rfl
  have hSi : ∀ b : mckayWormaldSingleLinkEndpoint q,
      (eS.invFun b).1 = q.1 b.1 := by
    intro b
    rfl
  have hmiD : ∀ a : mckayWormaldDoubleLinkEndpoint q,
      q.1 (eD.invFun a).1 = a.1 := by
    intro a
    rw [hDi a]
    exact q.property.1 a.1
  have hmiS : ∀ b : mckayWormaldSingleLinkEndpoint q,
      q.1 (eS.invFun b).1 = b.1 := by
    intro b
    rw [hSi b]
    exact q.property.1 b.1
  have h56 :
      Fintype.card
          {ab : mckayWormaldDoubleLinkEndpoint q ×
              mckayWormaldSingleLinkEndpoint q //
            mckayWormaldDSwitchingForwardP1_p5p6Carrier q ab} =
        Fintype.card
          {ab : mckayWormaldDoubleLinkEndpoint q ×
              mckayWormaldSingleLinkEndpoint q //
            mckayWormaldDSwitchingForwardP1_p1p2Carrier q ab} := by
    let e :
        {ab : mckayWormaldDoubleLinkEndpoint q ×
            mckayWormaldSingleLinkEndpoint q //
          mckayWormaldDSwitchingForwardP1_p5p6Carrier q ab} ≃
        {ab : mckayWormaldDoubleLinkEndpoint q ×
            mckayWormaldSingleLinkEndpoint q //
          mckayWormaldDSwitchingForwardP1_p1p2Carrier q ab} :=
      { toFun := fun ab =>
          ⟨(eD ab.1.1, eS ab.1.2), by
            simp only [mckayWormaldDSwitchingForwardP1_p1p2Carrier]
            rw [hD, hS]
            exact ab.2⟩
        invFun := fun ab =>
          ⟨(eD.invFun ab.1.1, eS.invFun ab.1.2), by
            simp only [mckayWormaldDSwitchingForwardP1_p5p6Carrier]
            rw [hmiS, hmiD]
            exact ab.2⟩
        left_inv := by
          intro ab
          apply Subtype.ext
          apply Prod.ext
          · exact eD.left_inv ab.1.1
          · exact eS.left_inv ab.1.2
        right_inv := by
          intro ab
          apply Subtype.ext
          apply Prod.ext
          · exact eD.right_inv ab.1.1
          · exact eS.right_inv ab.1.2 }
    exact Fintype.card_congr e
  have h68 :
      Fintype.card
          {ab : mckayWormaldDoubleLinkEndpoint q ×
              mckayWormaldSingleLinkEndpoint q //
            mckayWormaldDSwitchingForwardP1_p6p8Carrier q ab} =
        Fintype.card
          {ab : mckayWormaldDoubleLinkEndpoint q ×
              mckayWormaldSingleLinkEndpoint q //
            mckayWormaldDSwitchingForwardP1_p1p2Carrier q ab} := by
    let e :
        {ab : mckayWormaldDoubleLinkEndpoint q ×
            mckayWormaldSingleLinkEndpoint q //
          mckayWormaldDSwitchingForwardP1_p6p8Carrier q ab} ≃
        {ab : mckayWormaldDoubleLinkEndpoint q ×
            mckayWormaldSingleLinkEndpoint q //
          mckayWormaldDSwitchingForwardP1_p1p2Carrier q ab} :=
      { toFun := fun ab =>
          ⟨(eD ab.1.1, eS ab.1.2), by
            simp only [mckayWormaldDSwitchingForwardP1_p1p2Carrier]
            rw [hD, hS]
            rw [mckayWormald_pairingCellMultiplicity_comm]
            exact ab.2⟩
        invFun := fun ab =>
          ⟨(eD.invFun ab.1.1, eS.invFun ab.1.2), by
            simp only [mckayWormaldDSwitchingForwardP1_p6p8Carrier]
            rw [hmiD, hmiS]
            rw [mckayWormald_pairingCellMultiplicity_comm]
            exact ab.2⟩
        left_inv := by
          intro ab
          apply Subtype.ext
          apply Prod.ext
          · exact eD.left_inv ab.1.1
          · exact eS.left_inv ab.1.2
        right_inv := by
          intro ab
          apply Subtype.ext
          apply Prod.ext
          · exact eD.right_inv ab.1.1
          · exact eS.right_inv ab.1.2 }
    exact Fintype.card_congr e
  constructor
  · simpa [mckayWormaldDSwitchingForwardP1_p2p4PairCarrierCard,
      mckayWormaldDSwitchingForwardP1_p1p2PairCarrierCard] using h24
  constructor
  · simpa [mckayWormaldDSwitchingForwardP1_p5p6PairCarrierCard,
      mckayWormaldDSwitchingForwardP1_p1p2PairCarrierCard] using h56
  · simpa [mckayWormaldDSwitchingForwardP1_p6p8PairCarrierCard,
      mckayWormaldDSwitchingForwardP1_p1p2PairCarrierCard] using h68

/-- In a fixed `(D, S)` fibre of a class with no loops and no triple links, the
sum of the four pair counts is `8 ∑ᵥ deg_D(v) ∑_{w ∼_S v} deg_S(w)`. -/
theorem mckayWormaldDSwitchingForwardP1_pairCarrier_fourBranch_card_eq_fixedProfile
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (hiell : i.1.1 = 0) (hit : i.2.2.1 = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :
    mckayWormaldDSwitchingForwardP1_fourBranchPairCarrierCard p.1.1.1.1 =
      8 * ∑ v : Fin n, D.degree v *
        (∑ w ∈ S.neighborFinset v, S.degree w) := by
  have horient :=
    mckayWormaldDSwitchingForwardP1_pairCarrier_orientations_eq_p1p2
      p.1.1.1.1
  have h12 :=
    mckayWormaldDSwitchingForwardP1_p1p2_pairCarrier_card_eq_fixedProfile
      hiell hit p
  unfold mckayWormaldDSwitchingForwardP1_fourBranchPairCarrierCard
  rw [horient.1, horient.2.1, horient.2.2]
  simp only [mckayWormaldDSwitchingForwardP1_p1p2PairCarrierCard]
  rw [h12]
  ring

/-- At one pairing, the initial choices with each of the four source events together number four
times those with the `p1p2` event. -/
theorem mckayWormaldDSwitchingForwardP1_fourBranch_card_eq_four_mul_p1p2
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice q //
            mckayWormaldDSwitchingForwardP1_p1p2 q z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice q //
            mckayWormaldDSwitchingForwardP1_p2p4 q z} +
      Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice q //
            mckayWormaldDSwitchingForwardP1_p5p6 q z} +
    Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice q //
            mckayWormaldDSwitchingForwardP1_p6p8 q z} =
      4 * Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice q //
          mckayWormaldDSwitchingForwardP1_p1p2 q z} := by
  have horient :=
    mckayWormaldDSwitchingForwardP1_pairCarrier_orientations_eq_p1p2 q
  have horient' :
      Fintype.card
          {ab : mckayWormaldDoubleLinkEndpoint q ×
              mckayWormaldSingleLinkEndpoint q //
            mckayWormaldDSwitchingForwardP1_p2p4Carrier q ab} =
          Fintype.card
            {ab : mckayWormaldDoubleLinkEndpoint q ×
                mckayWormaldSingleLinkEndpoint q //
              mckayWormaldDSwitchingForwardP1_p1p2Carrier q ab} ∧
    Fintype.card
          {ab : mckayWormaldDoubleLinkEndpoint q ×
              mckayWormaldSingleLinkEndpoint q //
            mckayWormaldDSwitchingForwardP1_p5p6Carrier q ab} =
          Fintype.card
            {ab : mckayWormaldDoubleLinkEndpoint q ×
                mckayWormaldSingleLinkEndpoint q //
              mckayWormaldDSwitchingForwardP1_p1p2Carrier q ab} ∧
    Fintype.card
          {ab : mckayWormaldDoubleLinkEndpoint q ×
              mckayWormaldSingleLinkEndpoint q //
            mckayWormaldDSwitchingForwardP1_p6p8Carrier q ab} =
          Fintype.card
            {ab : mckayWormaldDoubleLinkEndpoint q ×
                mckayWormaldSingleLinkEndpoint q //
              mckayWormaldDSwitchingForwardP1_p1p2Carrier q ab} := by
    simpa only [mckayWormaldDSwitchingForwardP1_p1p2PairCarrierCard,
      mckayWormaldDSwitchingForwardP1_p2p4PairCarrierCard,
      mckayWormaldDSwitchingForwardP1_p5p6PairCarrierCard,
      mckayWormaldDSwitchingForwardP1_p6p8PairCarrierCard] using horient
  rw [mckayWormaldDSwitchingForwardP1_p1p2_card_eq_pairCarrier_mul q,
    mckayWormaldDSwitchingForwardP1_p2p4_card_eq_pairCarrier_mul q,
    mckayWormaldDSwitchingForwardP1_p5p6_card_eq_pairCarrier_mul q,
    mckayWormaldDSwitchingForwardP1_p6p8_card_eq_pairCarrier_mul q]
  rw [horient'.1, horient'.2.1, horient'.2.2]
  ring

/-- The four-event `P₁` class aggregate: the sum over pairings of the class of the numbers of
initial choices satisfying `p1p2`, `p2p4`, `p5p6` and `p6p8`. -/
noncomputable def mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ q : mckayWormaldConfigurationClass i,
    (Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice q.1.1 //
          mckayWormaldDSwitchingForwardP1_p1p2 q.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice q.1.1 //
          mckayWormaldDSwitchingForwardP1_p2p4 q.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice q.1.1 //
          mckayWormaldDSwitchingForwardP1_p5p6 q.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice q.1.1 //
          mckayWormaldDSwitchingForwardP1_p6p8 q.1.1 z})

/-- The four-event class aggregate is four times the `p1p2` class aggregate. -/
theorem mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate_eq_four_mul_p1p2
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i =
      4 * (∑ q : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice q.1.1 //
            mckayWormaldDSwitchingForwardP1_p1p2 q.1.1 z}) := by
  unfold mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate
  calc
    (∑ q : mckayWormaldConfigurationClass i,
        (Fintype.card
            {z : mckayWormaldDSwitchingForwardInitialChoice q.1.1 //
              mckayWormaldDSwitchingForwardP1_p1p2 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardInitialChoice q.1.1 //
              mckayWormaldDSwitchingForwardP1_p2p4 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardInitialChoice q.1.1 //
              mckayWormaldDSwitchingForwardP1_p5p6 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardInitialChoice q.1.1 //
              mckayWormaldDSwitchingForwardP1_p6p8 q.1.1 z})) =
        (∑ q : mckayWormaldConfigurationClass i,
          4 * Fintype.card
            {z : mckayWormaldDSwitchingForwardInitialChoice q.1.1 //
              mckayWormaldDSwitchingForwardP1_p1p2 q.1.1 z}) := by
      apply Finset.sum_congr rfl
      intro q hq
      exact mckayWormaldDSwitchingForwardP1_fourBranch_card_eq_four_mul_p1p2 q.1.1
    _ = 4 * (∑ q : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice q.1.1 //
            mckayWormaldDSwitchingForwardP1_p1p2 q.1.1 z}) := by
      rw [Finset.mul_sum]

/-- At one pairing, the sum of the four pair counts is four times the `p1p2` pair count. -/
theorem mckayWormaldDSwitchingForwardP1_fourBranchPairCarrierCard_eq_four_mul_p1p2
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    mckayWormaldDSwitchingForwardP1_fourBranchPairCarrierCard q =
      4 * mckayWormaldDSwitchingForwardP1_p1p2PairCarrierCard q := by
  have horient :=
    mckayWormaldDSwitchingForwardP1_pairCarrier_orientations_eq_p1p2 q
  unfold mckayWormaldDSwitchingForwardP1_fourBranchPairCarrierCard
  rw [horient.1, horient.2.1, horient.2.2]
  simp only [mckayWormaldDSwitchingForwardP1_p1p2PairCarrierCard]
  ring

/-- The `p1p2` class aggregate written as a sum over the `(D, S)` fibres of the `p1p2` pair count
times the number of single-link endpoints (the free choice of `b₂`). -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_classAggregate_eq_fixedDResidualFiberSum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    (∑ q : mckayWormaldConfigurationClass i,
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice q.1.1 //
          mckayWormaldDSwitchingForwardP1_p1p2 q.1.1 z}) =
      ∑ D : SimpleGraph (Fin n),
        ∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            Fintype.card
                {ab : mckayWormaldDoubleLinkEndpoint p.1.1.1.1 ×
                    mckayWormaldSingleLinkEndpoint p.1.1.1.1 //
                  mckayWormaldDSwitchingForwardP1_p1p2Carrier
                    p.1.1.1.1 ab} *
              Fintype.card (mckayWormaldSingleLinkEndpoint p.1.1.1.1) := by
  let fD : mckayWormaldConfigurationClass i → SimpleGraph (Fin n) :=
    fun q => mckayWormaldDoubleLinkGraph q.1.1
  let eD : mckayWormaldConfigurationClass i ≃
      Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D :=
    (Equiv.sigmaFiberEquiv fD).symm
  let w : mckayWormaldConfigurationClass i → ℕ := fun q =>
    Fintype.card
      {z : mckayWormaldDSwitchingForwardInitialChoice q.1.1 //
        mckayWormaldDSwitchingForwardP1_p1p2 q.1.1 z}
  let v : (Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D) → ℕ :=
    fun z =>
      Fintype.card
          {ab : mckayWormaldDoubleLinkEndpoint z.2.1.1.1 ×
              mckayWormaldSingleLinkEndpoint z.2.1.1.1 //
            mckayWormaldDSwitchingForwardP1_p1p2Carrier
              z.2.1.1.1 ab} *
        Fintype.card (mckayWormaldSingleLinkEndpoint z.2.1.1.1)
  have hev : ∀ q, w q = v (eD q) := by
    intro q
    dsimp [w, v, eD, fD]
    exact mckayWormaldDSwitchingForwardP1_p1p2_card_eq_pairCarrier_mul q.1.1
  have hD :
      (∑ q : mckayWormaldConfigurationClass i, w q) =
        ∑ z : (Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D), v z :=
    Fintype.sum_equiv eD w v hev
  have hSone (D : SimpleGraph (Fin n)) :
      (∑ p : mckayWormaldDoubleLinkFiber i D, v ⟨D, p⟩) =
        ∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            Fintype.card
                {ab : mckayWormaldDoubleLinkEndpoint p.1.1.1.1 ×
                    mckayWormaldSingleLinkEndpoint p.1.1.1.1 //
                  mckayWormaldDSwitchingForwardP1_p1p2Carrier
                    p.1.1.1.1 ab} *
              Fintype.card (mckayWormaldSingleLinkEndpoint p.1.1.1.1) := by
    let fS : mckayWormaldDoubleLinkFiber i D → SimpleGraph (Fin n) :=
      fun p => mckayWormaldSingleLinkGraph p.1.1.1
    let eS : mckayWormaldDoubleLinkFiber i D ≃
        Σ S : SimpleGraph (Fin n),
          mckayWormaldDoubleLinkSingleLinkFiber i D S :=
      (Equiv.sigmaFiberEquiv fS).symm
    let a : mckayWormaldDoubleLinkFiber i D → ℕ := fun p => v ⟨D, p⟩
    let b :
        (Σ S : SimpleGraph (Fin n),
          mckayWormaldDoubleLinkSingleLinkFiber i D S) → ℕ :=
      fun z =>
        Fintype.card
            {ab : mckayWormaldDoubleLinkEndpoint z.2.1.1.1.1 ×
                mckayWormaldSingleLinkEndpoint z.2.1.1.1.1 //
              mckayWormaldDSwitchingForwardP1_p1p2Carrier
                z.2.1.1.1.1 ab} *
          Fintype.card (mckayWormaldSingleLinkEndpoint z.2.1.1.1.1)
    have hab : ∀ p, a p = b (eS p) := by
      intro p
      dsimp [a, b, eS, fS, v]
      congr 1
    calc
      (∑ p : mckayWormaldDoubleLinkFiber i D, v ⟨D, p⟩) =
          ∑ p : mckayWormaldDoubleLinkFiber i D, a p := by
            rfl
      _ = ∑ z : (Σ S : SimpleGraph (Fin n),
          mckayWormaldDoubleLinkSingleLinkFiber i D S), b z :=
        Fintype.sum_equiv eS a b hab
      _ = ∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            Fintype.card
                {ab : mckayWormaldDoubleLinkEndpoint p.1.1.1.1 ×
                    mckayWormaldSingleLinkEndpoint p.1.1.1.1 //
                  mckayWormaldDSwitchingForwardP1_p1p2Carrier
                    p.1.1.1.1 ab} *
              Fintype.card (mckayWormaldSingleLinkEndpoint p.1.1.1.1) := by
        rw [Fintype.sum_sigma]
  calc
    (∑ q : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice q.1.1 //
            mckayWormaldDSwitchingForwardP1_p1p2 q.1.1 z}) =
        ∑ q : mckayWormaldConfigurationClass i, w q := by
          rfl
    _ = ∑ z : (Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D), v z := hD
    _ = ∑ D : SimpleGraph (Fin n),
        ∑ p : mckayWormaldDoubleLinkFiber i D, v ⟨D, p⟩ := by
      rw [Fintype.sum_sigma]
    _ = ∑ D : SimpleGraph (Fin n),
        ∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            Fintype.card
                {ab : mckayWormaldDoubleLinkEndpoint p.1.1.1.1 ×
                    mckayWormaldSingleLinkEndpoint p.1.1.1.1 //
                  mckayWormaldDSwitchingForwardP1_p1p2Carrier
                    p.1.1.1.1 ab} *
              Fintype.card (mckayWormaldSingleLinkEndpoint p.1.1.1.1) := by
      apply Finset.sum_congr rfl
      intro D hD'
      exact hSone D

/-- The four-event aggregate over the `(D, S)` fibre: the sum over its pairings of the four-event
pair count times the number of single-link endpoints. -/
noncomputable def mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n)) : ℕ :=
  ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
    mckayWormaldDSwitchingForwardP1_fourBranchPairCarrierCard p.1.1.1.1 *
      Fintype.card (mckayWormaldSingleLinkEndpoint p.1.1.1.1)

/-- The profile form of `mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate`:
the four-event pair count is replaced by `8 ∑ᵥ deg_D(v) ∑_{w ∼_S v} deg_S(w)`. -/
noncomputable def mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberProfileAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n)) : ℕ :=
  ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
    (8 * ∑ v : Fin n, D.degree v *
      (∑ w ∈ S.neighborFinset v, S.degree w)) *
      Fintype.card (mckayWormaldSingleLinkEndpoint p.1.1.1.1)

theorem mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate_term_eq_profile
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (hiell : i.1.1 = 0) (hit : i.2.2.1 = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :
    mckayWormaldDSwitchingForwardP1_fourBranchPairCarrierCard p.1.1.1.1 *
        Fintype.card (mckayWormaldSingleLinkEndpoint p.1.1.1.1) =
      (8 * ∑ v : Fin n, D.degree v *
        (∑ w ∈ S.neighborFinset v, S.degree w)) *
        Fintype.card (mckayWormaldSingleLinkEndpoint p.1.1.1.1) := by
  rw [mckayWormaldDSwitchingForwardP1_pairCarrier_fourBranch_card_eq_fixedProfile
    hiell hit p]

theorem mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate_eq_profile
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (hiell : i.1.1 = 0) (hit : i.2.2.1 = 0) :
      mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate i D S =
      mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberProfileAggregate i D S := by
  unfold mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate
    mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberProfileAggregate
  apply Fintype.sum_congr
  intro p
  exact mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate_term_eq_profile
    hiell hit p

/-- In a fixed `(D, S)` fibre of a class with no loops and no triple links, the
number of single-link endpoints is `n d - 4 δ`. -/
theorem mckayWormaldDSwitchingForwardP1_singleLinkEndpoint_card_eq_fixed
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (hiell : i.1.1 = 0) (hit : i.2.2.1 = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :
    Fintype.card (mckayWormaldSingleLinkEndpoint p.1.1.1.1) =
      n * d - 4 * i.2.1.1 := by
  have hloop : mckayWormaldLoopPairCount p.1.1.1.1 = 0 := by
    have h := mckayWormaldConfigurationClass_loopCount_eq i p.1.1
    change mckayWormaldLoopPairCount p.1.1.1.1 = i.1.1 at h
    exact h.trans hiell
  have hdouble : mckayWormaldDoubleLinkCount p.1.1.1.1 = i.2.1.1 := by
    exact mckayWormaldConfigurationClass_doubleLinkCount_eq i p.1.1
  have htriple : mckayWormaldTripleLinkCount p.1.1.1.1 = 0 := by
    have h := mckayWormaldConfigurationClass_tripleLinkCount_eq i p.1.1
    change mckayWormaldTripleLinkCount p.1.1.1.1 = i.2.2.1 at h
    exact h.trans hit
  have hcard :=
    mckayWormaldSingleLinkEndpoint_card_of_tripleLinkCount_eq_zero
      p.1.1.1.2 htriple
  rw [hloop, hdouble] at hcard
  simpa [Fintype.card_prod, hiell] using hcard

/-- For a class with no loops and no triple links, the four-event aggregate over the `(D, S)`
fibre equals `8 ∑ᵥ deg_D(v) ∑_{w ∼_S v} deg_S(w) · (n d - 4 δ) · |fibre|`. -/
theorem mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate_eq_profile_mul_fixedCard
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (hiell : i.1.1 = 0) (hit : i.2.2.1 = 0) :
      mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate i D S =
      (8 * ∑ v : Fin n, D.degree v *
        (∑ w ∈ S.neighborFinset v, S.degree w)) *
        (n * d - 4 * i.2.1.1) *
        Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S) := by
  unfold mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate
  calc
    (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
        mckayWormaldDSwitchingForwardP1_fourBranchPairCarrierCard p.1.1.1.1 *
          Fintype.card (mckayWormaldSingleLinkEndpoint p.1.1.1.1)) =
        ∑ _p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          (8 * ∑ v : Fin n, D.degree v *
            (∑ w ∈ S.neighborFinset v, S.degree w)) *
            (n * d - 4 * i.2.1.1) := by
      apply Fintype.sum_congr
      intro p
      rw [mckayWormaldDSwitchingForwardP1_pairCarrier_fourBranch_card_eq_fixedProfile
        hiell hit p,
        mckayWormaldDSwitchingForwardP1_singleLinkEndpoint_card_eq_fixed hiell hit p]
    _ = (8 * ∑ v : Fin n, D.degree v *
          (∑ w ∈ S.neighborFinset v, S.degree w)) *
        (n * d - 4 * i.2.1.1) *
        Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S) := by
      simp [Nat.mul_comm, Nat.mul_left_comm]

/-- The four-event class aggregate is four times the sum over `(D, S)` fibres of the `p1p2` pair
count times the number of single-link endpoints. -/
theorem mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate_eq_four_mul_fixedDResidualFiberSum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i =
      4 * (∑ D : SimpleGraph (Fin n),
        ∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            mckayWormaldDSwitchingForwardP1_p1p2PairCarrierCard p.1.1.1.1 *
              Fintype.card (mckayWormaldSingleLinkEndpoint p.1.1.1.1)) := by
  rw [mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate_eq_four_mul_p1p2,
    mckayWormaldDSwitchingForwardP1_p1p2_classAggregate_eq_fixedDResidualFiberSum]
  rfl

end
end
end Games.FeigeKilian
