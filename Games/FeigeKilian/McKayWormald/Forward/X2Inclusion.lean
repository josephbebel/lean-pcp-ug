import Games.FeigeKilian.McKayWormald.DoubleLinks.SwitchingAverage

/-!
# McKay--Wormald: four-term inclusion--exclusion for the forward `X₂` family

In Lemma 4.4 of McKay and Wormald, "Asymptotic enumeration by degree sequence of graphs with
degrees `o(n^(1/2))`", the `X₂` family of illegal forward `d`-switchings is the union of four
events: one of the new cell pairs `p1p2`, `p2p4`, `p5p6`, `p6p8` is already linked in the source
pairing. The sum of the four event counts is only an upper bound for the union, and the averaged
count needs a matching lower bound. This file proves the finite lower bound obtained by
subtracting the six pairwise intersections, factors each single event and each intersection over
the selected double-link endpoint, and sums the bound over a configuration class.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- A finite four-way union is bounded below by the sum of the four cardinalities minus the six
pairwise intersections. The proof is pointwise: a point lying in `s ≥ 1` of the four sets
satisfies `s ≤ 1 + s.choose 2`. -/
theorem finite_card_union_four_ge_branch_sum_sub_pairwise
    {α : Type} [Fintype α]
    (P₁ P₂ P₃ P₄ : α → Prop) :
    Fintype.card {x : α // P₁ x ∨ P₂ x ∨ P₃ x ∨ P₄ x} ≥
      Fintype.card {x : α // P₁ x} +
          Fintype.card {x : α // P₂ x} +
          Fintype.card {x : α // P₃ x} +
          Fintype.card {x : α // P₄ x} -
        (Fintype.card {x : α // P₁ x ∧ P₂ x} +
          Fintype.card {x : α // P₁ x ∧ P₃ x} +
          Fintype.card {x : α // P₁ x ∧ P₄ x} +
          Fintype.card {x : α // P₂ x ∧ P₃ x} +
          Fintype.card {x : α // P₂ x ∧ P₄ x} +
          Fintype.card {x : α // P₃ x ∧ P₄ x}) := by
  classical
  let u : α → Prop := fun x => P₁ x ∨ P₂ x ∨ P₃ x ∨ P₄ x
  let s : α → ℕ := fun x =>
    (if P₁ x then 1 else 0) +
      (if P₂ x then 1 else 0) +
      (if P₃ x then 1 else 0) +
      (if P₄ x then 1 else 0)
  let q : α → ℕ := fun x =>
    (if P₁ x ∧ P₂ x then 1 else 0) +
      (if P₁ x ∧ P₃ x then 1 else 0) +
      (if P₁ x ∧ P₄ x then 1 else 0) +
      (if P₂ x ∧ P₃ x then 1 else 0) +
      (if P₂ x ∧ P₄ x then 1 else 0) +
      (if P₃ x ∧ P₄ x then 1 else 0)
  have hpoint : ∀ x : α, s x ≤ (if u x then 1 else 0) + q x := by
    intro x
    by_cases h₁ : P₁ x <;> by_cases h₂ : P₂ x <;>
      by_cases h₃ : P₃ x <;> by_cases h₄ : P₄ x <;>
      simp [s, q, u, h₁, h₂, h₃, h₄]
  have hsum :
      (∑ x : α, s x) ≤
        (∑ x : α, (if u x then 1 else 0)) + ∑ x : α, q x := by
    calc
      (∑ x : α, s x) ≤
          ∑ x : α, ((if u x then 1 else 0) + q x) := by
        exact Finset.sum_le_sum (fun x hx => hpoint x)
      _ = (∑ x : α, (if u x then 1 else 0)) + ∑ x : α, q x := by
        rw [Finset.sum_add_distrib]
  apply (Nat.sub_le_iff_le_add).2
  simp only [Fintype.card_subtype, Finset.card_filter]
  simpa [u, s, q, Finset.sum_add_distrib] using hsum

/-- If a predicate depends only on the first point, the ordered pair carrier
outside a forbidden set factors into the first-point carrier and the number
of allowed choices for the second point. -/
theorem mckayWormald_card_pair_outside_first_predicate
    {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (P : α → Prop) :
    Fintype.card {xy : α × α //
      xy.1 ∉ s ∧ xy.2 ∉ s ∧ xy.1 ≠ xy.2 ∧ P xy.1} =
      Fintype.card {x : α // x ∉ s ∧ P x} *
        (Fintype.card α - s.card - 1) := by
  let U := {x : α // x ∉ s ∧ P x}
  let V := {y : α // y ∉ s}
  let e :
      {xy : α × α //
        xy.1 ∉ s ∧ xy.2 ∉ s ∧ xy.1 ≠ xy.2 ∧ P xy.1} ≃
      Σ x : U, {y : V // y.1 ≠ x.1} :=
    { toFun := fun z =>
        ⟨⟨z.1.1, ⟨z.2.1, z.2.2.2.2⟩⟩,
          ⟨⟨z.1.2, z.2.2.1⟩, by
            intro h
            exact z.2.2.2.1 h.symm⟩⟩
      invFun := fun z =>
        ⟨(z.1.1, z.2.1.1), by
          refine ⟨z.1.2.1, z.2.1.2, ?_, z.1.2.2⟩
          exact z.2.2.symm⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        cases z
        apply Sigma.ext rfl
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hV : Fintype.card V = Fintype.card α - s.card := by
    dsimp [V]
    rw [Fintype.card_subtype_compl]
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
    rw [hmem]
  calc
    (∑ x : U, Fintype.card {y : V // y.1 ≠ x.1}) =
        ∑ _x : U, (Fintype.card V - 1) := by
      apply Finset.sum_congr rfl
      intro x hx
      have heq : Fintype.card {y : V // y.1 = x.1} = 1 := by
        apply Fintype.card_eq_one_iff.mpr
        refine ⟨⟨⟨x.1, x.2.1⟩, rfl⟩, ?_⟩
        intro y
        apply Subtype.ext
        apply Subtype.ext
        simpa using y.2
      rw [Fintype.card_subtype_compl, heq]
    _ = Fintype.card U * (Fintype.card V - 1) := by
      simp
    _ = Fintype.card U * (Fintype.card α - s.card - 1) := by
      rw [hV]

/-- The same ordered-pair factorization for a predicate on the second point, obtained by swapping
the two points. -/
theorem mckayWormald_card_pair_outside_second_predicate
    {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (P : α → Prop) :
    Fintype.card {xy : α × α //
      xy.1 ∉ s ∧ xy.2 ∉ s ∧ xy.1 ≠ xy.2 ∧ P xy.2} =
      Fintype.card {y : α // y ∉ s ∧ P y} *
        (Fintype.card α - s.card - 1) := by
  let e :
      {xy : α × α //
        xy.1 ∉ s ∧ xy.2 ∉ s ∧ xy.1 ≠ xy.2 ∧ P xy.2} ≃
      {xy : α × α //
        xy.1 ∉ s ∧ xy.2 ∉ s ∧ xy.1 ≠ xy.2 ∧ P xy.1} :=
    { toFun := fun z =>
        ⟨(z.1.2, z.1.1), by
          exact ⟨z.2.2.1, z.2.1, z.2.2.2.1.symm, z.2.2.2.2⟩⟩
      invFun := fun z =>
        ⟨(z.1.2, z.1.1), by
          exact ⟨z.2.2.1, z.2.1, z.2.2.2.1.symm, z.2.2.2.2⟩⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        apply Subtype.ext
        rfl }
  rw [Fintype.card_congr e]
  exact mckayWormald_card_pair_outside_first_predicate s P

/-- The `p1p2` event of `X₂` depends only on the first free point. For each selected double-link
endpoint, the second free point contributes exactly `n * d - 5` choices. -/
theorem mckayWormaldDSwitchingForwardRawX2_p1p2_card_eq_firstPointCarrier
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX2_p1p2 z} =
      ∑ a : mckayWormaldDoubleLinkEndpoint p,
        Fintype.card
          {x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
              pairingCellMultiplicity p x.1 a.1.1 ≠ 0} *
          (n * d - 4 - 1) := by
  let e :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX2_p1p2 z} ≃
      Σ a : mckayWormaldDoubleLinkEndpoint p,
        {xy : (Fin n × Fin d) × (Fin n × Fin d) //
          xy.1 ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
          xy.2 ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
          xy.1 ≠ xy.2 ∧
          pairingCellMultiplicity p xy.1.1 a.1.1 ≠ 0} :=
    { toFun := fun z =>
        ⟨z.1.1,
          ⟨z.1.2.1,
            ⟨z.1.2.2.1,
              ⟨z.1.2.2.2.1,
                ⟨z.1.2.2.2.2, by
                  simpa [mckayWormaldDSwitchingForwardRawX2_p1p2,
                    mckayWormaldDSwitchingForwardRawLabel] using z.2⟩⟩⟩⟩⟩
      invFun := fun z =>
        ⟨⟨z.1,
            ⟨z.2.1,
              ⟨z.2.2.1,
                ⟨z.2.2.2.1, z.2.2.2.2.1⟩⟩⟩⟩,
          z.2.2.2.2.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        cases z
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro a ha
  have h :=
    mckayWormald_card_pair_outside_first_predicate
      (mckayWormaldDSwitchingForwardForbiddenPoints a)
      (fun x : Fin n × Fin d =>
        pairingCellMultiplicity p x.1 a.1.1 ≠ 0)
  simp only [Fintype.card_subtype, Finset.card_filter] at h ⊢
  simpa [mckayWormaldDSwitchingForwardForbiddenPoints_card,
    Fintype.card_prod] using h

/-- The `p2p4` event of `X₂` factors in the same way, with the second free point carrying the
link condition. -/
theorem mckayWormaldDSwitchingForwardRawX2_p2p4_card_eq_secondPointCarrier
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX2_p2p4 z} =
      ∑ a : mckayWormaldDoubleLinkEndpoint p,
        Fintype.card
          {y : Fin n × Fin d //
            y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
              pairingCellMultiplicity p a.1.1 y.1 ≠ 0} *
          (n * d - 4 - 1) := by
  let e :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX2_p2p4 z} ≃
      Σ a : mckayWormaldDoubleLinkEndpoint p,
        {xy : (Fin n × Fin d) × (Fin n × Fin d) //
          xy.1 ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
          xy.2 ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
          xy.1 ≠ xy.2 ∧
          pairingCellMultiplicity p a.1.1 xy.2.1 ≠ 0} :=
    { toFun := fun z =>
        ⟨z.1.1,
          ⟨z.1.2.1,
            ⟨z.1.2.2.1,
              ⟨z.1.2.2.2.1,
                ⟨z.1.2.2.2.2, by
                  simpa [mckayWormaldDSwitchingForwardRawX2_p2p4,
                    mckayWormaldDSwitchingForwardRawLabel] using z.2⟩⟩⟩⟩⟩
      invFun := fun z =>
        ⟨⟨z.1,
            ⟨z.2.1,
              ⟨z.2.2.1,
                ⟨z.2.2.2.1, z.2.2.2.2.1⟩⟩⟩⟩,
          z.2.2.2.2.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        cases z
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro a ha
  have h :=
    mckayWormald_card_pair_outside_second_predicate
      (mckayWormaldDSwitchingForwardForbiddenPoints a)
      (fun y : Fin n × Fin d =>
        pairingCellMultiplicity p a.1.1 y.1 ≠ 0)
  simp only [Fintype.card_subtype, Finset.card_filter] at h ⊢
  simpa [mckayWormaldDSwitchingForwardForbiddenPoints_card,
    Fintype.card_prod] using h

/-- The `p5p6` event of `X₂` factors through the first free point; its condition is on the mates
of the first free point and of the selected endpoint. -/
theorem mckayWormaldDSwitchingForwardRawX2_p5p6_card_eq_firstMateCarrier
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX2_p5p6 z} =
      ∑ a : mckayWormaldDoubleLinkEndpoint p,
        Fintype.card
          {x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
              pairingCellMultiplicity p (p.1 x).1 (p.1 a.1).1 ≠ 0} *
          (n * d - 4 - 1) := by
  let e :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX2_p5p6 z} ≃
      Σ a : mckayWormaldDoubleLinkEndpoint p,
        {xy : (Fin n × Fin d) × (Fin n × Fin d) //
          xy.1 ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
          xy.2 ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
          xy.1 ≠ xy.2 ∧
          pairingCellMultiplicity p (p.1 xy.1).1 (p.1 a.1).1 ≠ 0} :=
    { toFun := fun z =>
        ⟨z.1.1,
          ⟨z.1.2.1,
            ⟨z.1.2.2.1,
              ⟨z.1.2.2.2.1,
                ⟨z.1.2.2.2.2, by
                  simpa [mckayWormaldDSwitchingForwardRawX2_p5p6,
                    mckayWormaldDSwitchingForwardRawLabel] using z.2⟩⟩⟩⟩⟩
      invFun := fun z =>
        ⟨⟨z.1,
            ⟨z.2.1,
              ⟨z.2.2.1,
                ⟨z.2.2.2.1, z.2.2.2.2.1⟩⟩⟩⟩,
          z.2.2.2.2.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        cases z
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro a ha
  have h :=
    mckayWormald_card_pair_outside_first_predicate
      (mckayWormaldDSwitchingForwardForbiddenPoints a)
      (fun x : Fin n × Fin d =>
        pairingCellMultiplicity p (p.1 x).1 (p.1 a.1).1 ≠ 0)
  simp only [Fintype.card_subtype, Finset.card_filter] at h ⊢
  simpa [mckayWormaldDSwitchingForwardForbiddenPoints_card,
    Fintype.card_prod] using h

/-- The `p6p8` event of `X₂` factors through the second free point; its condition is on the mates
of the selected endpoint and of the second free point. -/
theorem mckayWormaldDSwitchingForwardRawX2_p6p8_card_eq_secondMateCarrier
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX2_p6p8 z} =
      ∑ a : mckayWormaldDoubleLinkEndpoint p,
        Fintype.card
          {y : Fin n × Fin d //
            y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
              pairingCellMultiplicity p (p.1 a.1).1 (p.1 y).1 ≠ 0} *
          (n * d - 4 - 1) := by
  let e :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX2_p6p8 z} ≃
      Σ a : mckayWormaldDoubleLinkEndpoint p,
        {xy : (Fin n × Fin d) × (Fin n × Fin d) //
          xy.1 ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
          xy.2 ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
          xy.1 ≠ xy.2 ∧
          pairingCellMultiplicity p (p.1 a.1).1 (p.1 xy.2).1 ≠ 0} :=
    { toFun := fun z =>
        ⟨z.1.1,
          ⟨z.1.2.1,
            ⟨z.1.2.2.1,
              ⟨z.1.2.2.2.1,
                ⟨z.1.2.2.2.2, by
                  simpa [mckayWormaldDSwitchingForwardRawX2_p6p8,
                    mckayWormaldDSwitchingForwardRawLabel] using z.2⟩⟩⟩⟩⟩
      invFun := fun z =>
        ⟨⟨z.1,
            ⟨z.2.1,
              ⟨z.2.2.1,
                ⟨z.2.2.2.1, z.2.2.2.2.1⟩⟩⟩⟩,
          z.2.2.2.2.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        cases z
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro a ha
  have h :=
    mckayWormald_card_pair_outside_second_predicate
      (mckayWormaldDSwitchingForwardForbiddenPoints a)
      (fun y : Fin n × Fin d =>
        pairingCellMultiplicity p (p.1 a.1).1 (p.1 y).1 ≠ 0)
  simp only [Fintype.card_subtype, Finset.card_filter] at h ⊢
  simpa [mckayWormaldDSwitchingForwardForbiddenPoints_card,
    Fintype.card_prod] using h

/-- The intersection of the `p1p2` and `p2p4` events is at most the sum over selected endpoints of
the product of the two one-point incidence counts. The product is then bounded by the degree and
multiplicity estimate. -/
theorem mckayWormaldDSwitchingForwardRawX2_p1p2_p2p4_card_le_productCarrier
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
            mckayWormaldDSwitchingForwardRawX2_p2p4 z} ≤
      ∑ a : mckayWormaldDoubleLinkEndpoint p,
        Fintype.card
          {x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
              pairingCellMultiplicity p x.1 a.1.1 ≠ 0} *
          Fintype.card
            {y : Fin n × Fin d //
              y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                pairingCellMultiplicity p a.1.1 y.1 ≠ 0} := by
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
          mckayWormaldDSwitchingForwardRawX2_p2p4 z} →
      Σ a : mckayWormaldDoubleLinkEndpoint p,
        ({x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
              pairingCellMultiplicity p x.1 a.1.1 ≠ 0} ×
          {y : Fin n × Fin d //
            y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
              pairingCellMultiplicity p a.1.1 y.1 ≠ 0}) :=
    fun z =>
      ⟨z.1.1,
        (⟨z.1.2.1.1, ⟨z.1.2.2.1, by
          simpa [mckayWormaldDSwitchingForwardRawX2_p1p2,
            mckayWormaldDSwitchingForwardRawLabel] using z.2.1⟩⟩,
          ⟨z.1.2.1.2, ⟨z.1.2.2.2.1, by
            simpa [mckayWormaldDSwitchingForwardRawX2_p2p4,
              mckayWormaldDSwitchingForwardRawLabel] using z.2.2⟩⟩)⟩
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have ha : x.1.1 = y.1.1 :=
      congrArg
        (fun q : Σ a : mckayWormaldDoubleLinkEndpoint p,
          ({x : Fin n × Fin d //
              x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                pairingCellMultiplicity p x.1 a.1.1 ≠ 0} ×
            {y : Fin n × Fin d //
              y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                pairingCellMultiplicity p a.1.1 y.1 ≠ 0}) => q.1) h
    have hxy :
        (x.1.2.1.1, x.1.2.1.2) =
          (y.1.2.1.1, y.1.2.1.2) :=
      congrArg
        (fun q : Σ a : mckayWormaldDoubleLinkEndpoint p,
          ({x : Fin n × Fin d //
              x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                pairingCellMultiplicity p x.1 a.1.1 ≠ 0} ×
            {y : Fin n × Fin d //
              y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                pairingCellMultiplicity p a.1.1 y.1 ≠ 0}) =>
          (q.2.1.1, q.2.2.1)) h
    have hx : x.1.2.1.1 = y.1.2.1.1 := congrArg Prod.fst hxy
    have hy : x.1.2.1.2 = y.1.2.1.2 := congrArg Prod.snd hxy
    apply Subtype.ext
    apply Sigma.ext ha
    apply (Subtype.heq_iff_coe_eq (fun v => by rw [ha])).2
    exact Prod.ext hx hy
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
              mckayWormaldDSwitchingForwardRawX2_p2p4 z} ≤
        Fintype.card
          (Σ a : mckayWormaldDoubleLinkEndpoint p,
            ({x : Fin n × Fin d //
                x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                  pairingCellMultiplicity p x.1 a.1.1 ≠ 0} ×
              {y : Fin n × Fin d //
                y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                  pairingCellMultiplicity p a.1.1 y.1 ≠ 0})) :=
      Fintype.card_le_of_injective f hf
    _ = ∑ a : mckayWormaldDoubleLinkEndpoint p,
        Fintype.card
          {x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
              pairingCellMultiplicity p x.1 a.1.1 ≠ 0} *
          Fintype.card
            {y : Fin n × Fin d //
              y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                pairingCellMultiplicity p a.1.1 y.1 ≠ 0} := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_prod]

/-- For predicates `P` and `Q` that depend on the selected endpoint and on one free point each,
the candidates satisfying both number at most the sum over selected endpoints of the product of
the two one-point counts. -/
theorem mckayWormaldDSwitchingForwardRawCandidate_card_le_twoPointProductCarrier
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (P Q :
      mckayWormaldDoubleLinkEndpoint p → (Fin n × Fin d) → Prop) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          P z.1 z.2.1.1 ∧ Q z.1 z.2.1.2} ≤
      ∑ a : mckayWormaldDoubleLinkEndpoint p,
        Fintype.card
          {x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ P a x} *
          Fintype.card
            {y : Fin n × Fin d //
              y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ Q a y} := by
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        P z.1 z.2.1.1 ∧ Q z.1 z.2.1.2} →
      Σ a : mckayWormaldDoubleLinkEndpoint p,
        ({x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ P a x} ×
          {y : Fin n × Fin d //
            y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ Q a y}) :=
    fun z =>
      ⟨z.1.1,
        (⟨z.1.2.1.1, ⟨z.1.2.2.1, z.2.1⟩⟩,
          ⟨z.1.2.1.2, ⟨z.1.2.2.2.1, z.2.2⟩⟩)⟩
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have ha : x.1.1 = y.1.1 :=
      congrArg
        (fun q : Σ a : mckayWormaldDoubleLinkEndpoint p,
          ({x : Fin n × Fin d //
              x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ P a x} ×
            {y : Fin n × Fin d //
              y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ Q a y}) => q.1) h
    have hxy :
        (x.1.2.1.1, x.1.2.1.2) =
          (y.1.2.1.1, y.1.2.1.2) :=
      congrArg
        (fun q : Σ a : mckayWormaldDoubleLinkEndpoint p,
          ({x : Fin n × Fin d //
              x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ P a x} ×
            {y : Fin n × Fin d //
              y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ Q a y}) =>
          (q.2.1.1, q.2.2.1)) h
    have hx : x.1.2.1.1 = y.1.2.1.1 := congrArg Prod.fst hxy
    have hy : x.1.2.1.2 = y.1.2.1.2 := congrArg Prod.snd hxy
    apply Subtype.ext
    apply Sigma.ext ha
    apply (Subtype.heq_iff_coe_eq (fun v => by rw [ha])).2
    exact Prod.ext hx hy
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            P z.1 z.2.1.1 ∧ Q z.1 z.2.1.2} ≤
        Fintype.card
          (Σ a : mckayWormaldDoubleLinkEndpoint p,
            ({x : Fin n × Fin d //
                x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ P a x} ×
              {y : Fin n × Fin d //
                y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ Q a y})) :=
      Fintype.card_le_of_injective f hf
    _ = ∑ a : mckayWormaldDoubleLinkEndpoint p,
        Fintype.card
          {x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ P a x} *
          Fintype.card
            {y : Fin n × Fin d //
              y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ Q a y} := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_prod]

/-- Exact factorization for a predicate on the selected endpoint and the first free point: the
second point contributes `n * d - 5` choices. Used for the intersections of two `X₂` events that
both depend on the first free point. -/
theorem mckayWormaldDSwitchingForwardRawCandidate_card_eq_firstPointPredicateCarrier
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (P : mckayWormaldDoubleLinkEndpoint p → (Fin n × Fin d) → Prop) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          P z.1 z.2.1.1} =
      ∑ a : mckayWormaldDoubleLinkEndpoint p,
        Fintype.card
          {x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ P a x} *
          (n * d - 4 - 1) := by
  let e :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        P z.1 z.2.1.1} ≃
      Σ a : mckayWormaldDoubleLinkEndpoint p,
        {xy : (Fin n × Fin d) × (Fin n × Fin d) //
          xy.1 ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
          xy.2 ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
          xy.1 ≠ xy.2 ∧ P a xy.1} :=
    { toFun := fun z =>
        ⟨z.1.1,
          ⟨z.1.2.1,
            ⟨z.1.2.2.1,
              ⟨z.1.2.2.2.1,
                ⟨z.1.2.2.2.2, z.2⟩⟩⟩⟩⟩
      invFun := fun z =>
        ⟨⟨z.1,
            ⟨z.2.1,
              ⟨z.2.2.1,
                ⟨z.2.2.2.1, z.2.2.2.2.1⟩⟩⟩⟩,
          z.2.2.2.2.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        cases z
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro a ha
  have h :=
    mckayWormald_card_pair_outside_first_predicate
      (mckayWormaldDSwitchingForwardForbiddenPoints a) (P a)
  simp only [Fintype.card_subtype, Finset.card_filter] at h ⊢
  simpa [mckayWormaldDSwitchingForwardForbiddenPoints_card,
    Fintype.card_prod] using h

/-- The analogous factorization for a predicate on the selected endpoint and the second free
point. -/
theorem mckayWormaldDSwitchingForwardRawCandidate_card_eq_secondPointPredicateCarrier
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (P : mckayWormaldDoubleLinkEndpoint p → (Fin n × Fin d) → Prop) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          P z.1 z.2.1.2} =
      ∑ a : mckayWormaldDoubleLinkEndpoint p,
        Fintype.card
          {y : Fin n × Fin d //
            y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ P a y} *
          (n * d - 4 - 1) := by
  let e :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        P z.1 z.2.1.2} ≃
      Σ a : mckayWormaldDoubleLinkEndpoint p,
        {xy : (Fin n × Fin d) × (Fin n × Fin d) //
          xy.1 ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
          xy.2 ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
          xy.1 ≠ xy.2 ∧ P a xy.2} :=
    { toFun := fun z =>
        ⟨z.1.1,
          ⟨z.1.2.1,
            ⟨z.1.2.2.1,
              ⟨z.1.2.2.2.1,
                ⟨z.1.2.2.2.2, z.2⟩⟩⟩⟩⟩
      invFun := fun z =>
        ⟨⟨z.1,
            ⟨z.2.1,
              ⟨z.2.2.1,
                ⟨z.2.2.2.1, z.2.2.2.2.1⟩⟩⟩⟩,
          z.2.2.2.2.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        cases z
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro a ha
  have h :=
    mckayWormald_card_pair_outside_second_predicate
      (mckayWormaldDSwitchingForwardForbiddenPoints a) (P a)
  simp only [Fintype.card_subtype, Finset.card_filter] at h ⊢
  simpa [mckayWormaldDSwitchingForwardForbiddenPoints_card,
    Fintype.card_prod] using h

/-- The `p1p2` and `p5p6` events both depend on the first free point; their intersection factors
exactly with `n * d - 5` choices of the second point. -/
theorem mckayWormaldDSwitchingForwardRawX2_p1p2_p5p6_card_eq_firstPointCarrier
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
            mckayWormaldDSwitchingForwardRawX2_p5p6 z} =
      ∑ a : mckayWormaldDoubleLinkEndpoint p,
        Fintype.card
          {x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
              pairingCellMultiplicity p x.1 a.1.1 ≠ 0 ∧
              pairingCellMultiplicity p (p.1 x).1 (p.1 a.1).1 ≠ 0} *
          (n * d - 4 - 1) := by
  let P : mckayWormaldDoubleLinkEndpoint p → (Fin n × Fin d) → Prop :=
    fun a x =>
      pairingCellMultiplicity p x.1 a.1.1 ≠ 0 ∧
        pairingCellMultiplicity p (p.1 x).1 (p.1 a.1).1 ≠ 0
  have h :=
    mckayWormaldDSwitchingForwardRawCandidate_card_eq_firstPointPredicateCarrier p P
  let e :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
          mckayWormaldDSwitchingForwardRawX2_p5p6 z} ≃
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        P z.1 z.2.1.1} :=
    { toFun := fun z => ⟨z.1, by
          simpa [P, mckayWormaldDSwitchingForwardRawX2_p1p2,
            mckayWormaldDSwitchingForwardRawX2_p5p6,
            mckayWormaldDSwitchingForwardRawLabel] using z.2⟩
      invFun := fun z => ⟨z.1, by
          simpa [P, mckayWormaldDSwitchingForwardRawX2_p1p2,
            mckayWormaldDSwitchingForwardRawX2_p5p6,
            mckayWormaldDSwitchingForwardRawLabel] using z.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        apply Subtype.ext
        rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_subtype, Finset.card_filter] at h ⊢
  simpa [P] using h

/-- The intersection of the `p1p2` and `p6p8` events is at most a sum of products of one-point
counts. -/
theorem mckayWormaldDSwitchingForwardRawX2_p1p2_p6p8_card_le_productCarrier
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
            mckayWormaldDSwitchingForwardRawX2_p6p8 z} ≤
      ∑ a : mckayWormaldDoubleLinkEndpoint p,
        Fintype.card
          {x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
              pairingCellMultiplicity p x.1 a.1.1 ≠ 0} *
          Fintype.card
            {y : Fin n × Fin d //
              y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                pairingCellMultiplicity p (p.1 a.1).1 (p.1 y).1 ≠ 0} := by
  let P : mckayWormaldDoubleLinkEndpoint p → (Fin n × Fin d) → Prop :=
    fun a x => pairingCellMultiplicity p x.1 a.1.1 ≠ 0
  let Q : mckayWormaldDoubleLinkEndpoint p → (Fin n × Fin d) → Prop :=
    fun a y => pairingCellMultiplicity p (p.1 a.1).1 (p.1 y).1 ≠ 0
  have h :=
    mckayWormaldDSwitchingForwardRawCandidate_card_le_twoPointProductCarrier p P Q
  let e :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
          mckayWormaldDSwitchingForwardRawX2_p6p8 z} ≃
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        P z.1 z.2.1.1 ∧ Q z.1 z.2.1.2} :=
    { toFun := fun z => ⟨z.1, by
          simpa [P, Q, mckayWormaldDSwitchingForwardRawX2_p1p2,
            mckayWormaldDSwitchingForwardRawX2_p6p8,
            mckayWormaldDSwitchingForwardRawLabel] using z.2⟩
      invFun := fun z => ⟨z.1, by
          simpa [P, Q, mckayWormaldDSwitchingForwardRawX2_p1p2,
            mckayWormaldDSwitchingForwardRawX2_p6p8,
            mckayWormaldDSwitchingForwardRawLabel] using z.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        apply Subtype.ext
        rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_subtype, Finset.card_filter] at h ⊢
  simpa [P, Q] using h

/-- The intersection of the `p2p4` and `p5p6` events is at most a sum of products of one-point
counts. -/
theorem mckayWormaldDSwitchingForwardRawX2_p2p4_p5p6_card_le_productCarrier
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX2_p2p4 z ∧
            mckayWormaldDSwitchingForwardRawX2_p5p6 z} ≤
      ∑ a : mckayWormaldDoubleLinkEndpoint p,
        Fintype.card
          {x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
              pairingCellMultiplicity p (p.1 x).1 (p.1 a.1).1 ≠ 0} *
          Fintype.card
            {y : Fin n × Fin d //
              y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                pairingCellMultiplicity p a.1.1 y.1 ≠ 0} := by
  let P : mckayWormaldDoubleLinkEndpoint p → (Fin n × Fin d) → Prop :=
    fun a x => pairingCellMultiplicity p (p.1 x).1 (p.1 a.1).1 ≠ 0
  let Q : mckayWormaldDoubleLinkEndpoint p → (Fin n × Fin d) → Prop :=
    fun a y => pairingCellMultiplicity p a.1.1 y.1 ≠ 0
  have h :=
    mckayWormaldDSwitchingForwardRawCandidate_card_le_twoPointProductCarrier p P Q
  let e :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX2_p2p4 z ∧
          mckayWormaldDSwitchingForwardRawX2_p5p6 z} ≃
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        P z.1 z.2.1.1 ∧ Q z.1 z.2.1.2} :=
    { toFun := fun z => ⟨z.1, by
          simpa [P, Q, mckayWormaldDSwitchingForwardRawX2_p2p4,
            mckayWormaldDSwitchingForwardRawX2_p5p6,
            mckayWormaldDSwitchingForwardRawLabel] using ⟨z.2.2, z.2.1⟩⟩
      invFun := fun z => ⟨z.1, by
          simpa [P, Q, mckayWormaldDSwitchingForwardRawX2_p2p4,
            mckayWormaldDSwitchingForwardRawX2_p5p6,
            mckayWormaldDSwitchingForwardRawLabel] using ⟨z.2.2, z.2.1⟩⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        apply Subtype.ext
        rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_subtype, Finset.card_filter] at h ⊢
  simpa [P, Q] using h

/-- The `p2p4` and `p6p8` events both depend on the second free point; their intersection factors
exactly with `n * d - 5` choices of the first point. -/
theorem mckayWormaldDSwitchingForwardRawX2_p2p4_p6p8_card_eq_secondPointCarrier
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX2_p2p4 z ∧
            mckayWormaldDSwitchingForwardRawX2_p6p8 z} =
      ∑ a : mckayWormaldDoubleLinkEndpoint p,
        Fintype.card
          {y : Fin n × Fin d //
            y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
              pairingCellMultiplicity p a.1.1 y.1 ≠ 0 ∧
              pairingCellMultiplicity p (p.1 a.1).1 (p.1 y).1 ≠ 0} *
          (n * d - 4 - 1) := by
  let P : mckayWormaldDoubleLinkEndpoint p → (Fin n × Fin d) → Prop :=
    fun a y =>
      pairingCellMultiplicity p a.1.1 y.1 ≠ 0 ∧
        pairingCellMultiplicity p (p.1 a.1).1 (p.1 y).1 ≠ 0
  have h :=
    mckayWormaldDSwitchingForwardRawCandidate_card_eq_secondPointPredicateCarrier p P
  let e :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX2_p2p4 z ∧
          mckayWormaldDSwitchingForwardRawX2_p6p8 z} ≃
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        P z.1 z.2.1.2} :=
    { toFun := fun z => ⟨z.1, by
          simpa [P, mckayWormaldDSwitchingForwardRawX2_p2p4,
            mckayWormaldDSwitchingForwardRawX2_p6p8,
            mckayWormaldDSwitchingForwardRawLabel] using z.2⟩
      invFun := fun z => ⟨z.1, by
          simpa [P, mckayWormaldDSwitchingForwardRawX2_p2p4,
            mckayWormaldDSwitchingForwardRawX2_p6p8,
            mckayWormaldDSwitchingForwardRawLabel] using z.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        apply Subtype.ext
        rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_subtype, Finset.card_filter] at h ⊢
  simpa [P] using h

/-- The intersection of the `p5p6` and `p6p8` events is at most a sum of products of one-point
counts. -/
theorem mckayWormaldDSwitchingForwardRawX2_p5p6_p6p8_card_le_productCarrier
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX2_p5p6 z ∧
            mckayWormaldDSwitchingForwardRawX2_p6p8 z} ≤
      ∑ a : mckayWormaldDoubleLinkEndpoint p,
        Fintype.card
          {x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
              pairingCellMultiplicity p (p.1 x).1 (p.1 a.1).1 ≠ 0} *
          Fintype.card
            {y : Fin n × Fin d //
              y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                pairingCellMultiplicity p (p.1 a.1).1 (p.1 y).1 ≠ 0} := by
  let P : mckayWormaldDoubleLinkEndpoint p → (Fin n × Fin d) → Prop :=
    fun a x => pairingCellMultiplicity p (p.1 x).1 (p.1 a.1).1 ≠ 0
  let Q : mckayWormaldDoubleLinkEndpoint p → (Fin n × Fin d) → Prop :=
    fun a y => pairingCellMultiplicity p (p.1 a.1).1 (p.1 y).1 ≠ 0
  have h :=
    mckayWormaldDSwitchingForwardRawCandidate_card_le_twoPointProductCarrier p P Q
  let e :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX2_p5p6 z ∧
          mckayWormaldDSwitchingForwardRawX2_p6p8 z} ≃
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        P z.1 z.2.1.1 ∧ Q z.1 z.2.1.2} :=
    { toFun := fun z => ⟨z.1, by
          simpa [P, Q, mckayWormaldDSwitchingForwardRawX2_p5p6,
            mckayWormaldDSwitchingForwardRawX2_p6p8,
            mckayWormaldDSwitchingForwardRawLabel] using z.2⟩
      invFun := fun z => ⟨z.1, by
          simpa [P, Q, mckayWormaldDSwitchingForwardRawX2_p5p6,
            mckayWormaldDSwitchingForwardRawX2_p6p8,
            mckayWormaldDSwitchingForwardRawLabel] using z.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        apply Subtype.ext
        rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_subtype, Finset.card_filter] at h ⊢
  simpa [P, Q] using h

/-- The `X₂` union satisfies the four-term inclusion--exclusion lower bound. The proof transfers
along an explicit equivalence because the raw `X₂` predicate and the disjunction of the four
named events are propositionally equal but syntactically different subtype predicates. -/
theorem mckayWormaldDSwitchingForwardRawX2_card_ge_branch_sum_sub_pairwise
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX2 z} ≥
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
            mckayWormaldDSwitchingForwardRawX2_p6p8 z} -
        (Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
              mckayWormaldDSwitchingForwardRawX2_p2p4 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
                mckayWormaldDSwitchingForwardRawX2_p5p6 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
                mckayWormaldDSwitchingForwardRawX2_p6p8 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX2_p2p4 z ∧
                mckayWormaldDSwitchingForwardRawX2_p5p6 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX2_p2p4 z ∧
                mckayWormaldDSwitchingForwardRawX2_p6p8 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX2_p5p6 z ∧
                mckayWormaldDSwitchingForwardRawX2_p6p8 z}) := by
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
  exact finite_card_union_four_ge_branch_sum_sub_pairwise
    mckayWormaldDSwitchingForwardRawX2_p1p2
    mckayWormaldDSwitchingForwardRawX2_p2p4
    mckayWormaldDSwitchingForwardRawX2_p5p6
    mckayWormaldDSwitchingForwardRawX2_p6p8

/-- The number of candidates in the `p1p2` event of `X₂`, summed over the configuration class
`i`. These four exact aggregates are distinct from the upper bounds of
`Games.FeigeKilian.McKayWormald.DoubleLinks.SwitchingAverage`. -/

def mckayWormaldDSwitchingForwardRawX2_p1p2_actualClassAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ p : mckayWormaldConfigurationClass i,
    Fintype.card
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
        mckayWormaldDSwitchingForwardRawX2_p1p2 z}

/-- The number of candidates in the `p2p4` event of `X₂`, summed over the configuration class. -/
def mckayWormaldDSwitchingForwardRawX2_p2p4_actualClassAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ p : mckayWormaldConfigurationClass i,
    Fintype.card
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
        mckayWormaldDSwitchingForwardRawX2_p2p4 z}

/-- The number of candidates in the `p5p6` event of `X₂`, summed over the configuration class. -/
def mckayWormaldDSwitchingForwardRawX2_p5p6_actualClassAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ p : mckayWormaldConfigurationClass i,
    Fintype.card
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
        mckayWormaldDSwitchingForwardRawX2_p5p6 z}

/-- The number of candidates in the `p6p8` event of `X₂`, summed over the configuration class. -/
def mckayWormaldDSwitchingForwardRawX2_p6p8_actualClassAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ p : mckayWormaldConfigurationClass i,
    Fintype.card
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
        mckayWormaldDSwitchingForwardRawX2_p6p8 z}

/-- The sum of the six pairwise intersections of the four `X₂` events, summed over the
configuration class `i`. -/
def mckayWormaldDSwitchingForwardRawX2_pairwiseIntersectionClassAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ p : mckayWormaldConfigurationClass i,
    (Fintype.card
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
        mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
          mckayWormaldDSwitchingForwardRawX2_p2p4 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
          mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
            mckayWormaldDSwitchingForwardRawX2_p5p6 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
          mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
            mckayWormaldDSwitchingForwardRawX2_p6p8 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
          mckayWormaldDSwitchingForwardRawX2_p2p4 z ∧
            mckayWormaldDSwitchingForwardRawX2_p5p6 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
          mckayWormaldDSwitchingForwardRawX2_p2p4 z ∧
            mckayWormaldDSwitchingForwardRawX2_p6p8 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
          mckayWormaldDSwitchingForwardRawX2_p5p6 z ∧
            mckayWormaldDSwitchingForwardRawX2_p6p8 z})

/-- Class-aggregate form of the inclusion--exclusion bound: the `X₂` class aggregate is at least
the four event aggregates minus the pairwise-intersection aggregate. The proof rewrites
`a - b ≤ c` as `a ≤ c + b` before summing, so it does not need the intersection count to be
pointwise below the event count. -/
theorem mckayWormaldDSwitchingForwardRawX2_classAggregate_ge_actualBranches_sub_pairwise
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d) :
    mckayWormaldDSwitchingForwardRawX2_classAggregate i ≥
      mckayWormaldDSwitchingForwardRawX2_p1p2_actualClassAggregate i +
          mckayWormaldDSwitchingForwardRawX2_p2p4_actualClassAggregate i +
          mckayWormaldDSwitchingForwardRawX2_p5p6_actualClassAggregate i +
          mckayWormaldDSwitchingForwardRawX2_p6p8_actualClassAggregate i -
        mckayWormaldDSwitchingForwardRawX2_pairwiseIntersectionClassAggregate i := by
  let A : mckayWormaldConfigurationClass i → ℕ := fun p =>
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
            mckayWormaldDSwitchingForwardRawX2_p6p8 z}
  let B : mckayWormaldConfigurationClass i → ℕ := fun p =>
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
              mckayWormaldDSwitchingForwardRawX2_p2p4 z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
              mckayWormaldDSwitchingForwardRawX2_p5p6 z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
              mckayWormaldDSwitchingForwardRawX2_p6p8 z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX2_p2p4 z ∧
              mckayWormaldDSwitchingForwardRawX2_p5p6 z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX2_p2p4 z ∧
              mckayWormaldDSwitchingForwardRawX2_p6p8 z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX2_p5p6 z ∧
              mckayWormaldDSwitchingForwardRawX2_p6p8 z}
  have hpoint : ∀ p : mckayWormaldConfigurationClass i,
      A p ≤
        Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX2 z} + B p := by
    intro p
    exact (Nat.sub_le_iff_le_add).mp
      (mckayWormaldDSwitchingForwardRawX2_card_ge_branch_sum_sub_pairwise p.1.1)
  have hsum :
      (∑ p : mckayWormaldConfigurationClass i, A p) ≤
        ∑ p : mckayWormaldConfigurationClass i,
          (Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX2 z} + B p) := by
    exact Finset.sum_le_sum (fun p hp => hpoint p)
  have hsum' :
      (∑ p : mckayWormaldConfigurationClass i, A p) ≤
        (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX2 z}) +
          ∑ p : mckayWormaldConfigurationClass i, B p := by
    simpa only [Finset.sum_add_distrib] using hsum
  apply (Nat.sub_le_iff_le_add).2
  simpa [mckayWormaldDSwitchingForwardRawX2_classAggregate,
    mckayWormaldDSwitchingForwardRawX2_p1p2_actualClassAggregate,
    mckayWormaldDSwitchingForwardRawX2_p2p4_actualClassAggregate,
    mckayWormaldDSwitchingForwardRawX2_p5p6_actualClassAggregate,
    mckayWormaldDSwitchingForwardRawX2_p6p8_actualClassAggregate,
    mckayWormaldDSwitchingForwardRawX2_pairwiseIntersectionClassAggregate,
    A, B, Finset.sum_add_distrib, Nat.add_assoc] using hsum'

end
end
end Games.FeigeKilian
