import Games.FeigeKilian.RandomRegular.ProfileTail
import Games.FeigeKilian.RandomRegular.PairingCount

/-!
# Feige–Kilian: from configuration pairings to random regular graphs at a fixed set

The configuration model counts each simple `d`-regular graph on `Fin n` through exactly `(d!)^n`
port assignments. Cancelling this common fiber size, the fraction of `d`-regular graphs that are
bad at a fixed set `Q` (more than `k |Q| / 8` edges inside `Q`) equals the fraction of simple
pairings that are bad, and is at most the probability of a bad pairing divided by the probability
that a uniform pairing is simple. Combined with the geometric tail of the fixed-set profile, the
bad fraction is bounded by twice the first bad profile probability over the simplicity
probability (`simpleGraphBad_card_ratio_le_two_mul_firstBadProfile_div_configuration_and_simple`).
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

set_option maxHeartbeats 800000 in
/-- The fraction of `d`-regular graphs that are bad at `Q` equals the fraction of simple pairings
that are bad at `Q`. This is the conditioning identity in Equation (2) of Ben-Shimon–Krivelevich. -/
theorem simpleGraphBad_card_ratio_eq_simplePairingBad_card_ratio
    {n d k : ℕ} (Q : Finset (Fin n)) :
    ((Fintype.card (simpleGraphBadCarrier n d k Q) : ℚ) /
        (Fintype.card (simpleRegularGraphCarrier n d) : ℚ)) =
      ((Fintype.card (simplePairingBadCarrier n d k Q) : ℚ) /
        (Fintype.card (simplePairingCarrier n d) : ℚ)) := by
  have hbadNat :=
    simplePairingBad_card_eq_graph_card_mul (n := n) (d := d) (k := k) Q
  have htotalNat := simplePairing_card_eq_graph_card_mul (n := n) (d := d)
  have hbad :
      (Fintype.card (simplePairingBadCarrier n d k Q) : ℚ) =
        (Fintype.card (simpleGraphBadCarrier n d k Q) : ℚ) *
          (((Nat.factorial d) ^ n : ℕ) : ℚ) := by
    exact_mod_cast hbadNat
  have htotal :
      (Fintype.card (simplePairingCarrier n d) : ℚ) =
        (Fintype.card (simpleRegularGraphCarrier n d) : ℚ) *
          (((Nat.factorial d) ^ n : ℕ) : ℚ) := by
    exact_mod_cast htotalNat
  have hfac : 0 < (((Nat.factorial d) ^ n : ℕ) : ℚ) := by
    positivity
  by_cases hgraph : Fintype.card (simpleRegularGraphCarrier n d) = 0
  · have hbadgraph_le :
        Fintype.card (simpleGraphBadCarrier n d k Q) ≤
          Fintype.card (simpleRegularGraphCarrier n d) :=
      Fintype.card_le_of_injective (fun z => z.1) (by
        intro a b hab
        exact Subtype.ext hab)
    have hbadgraph :
        Fintype.card (simpleGraphBadCarrier n d k Q) = 0 :=
      Nat.eq_zero_of_le_zero (hgraph ▸ hbadgraph_le)
    have hpair : Fintype.card (simplePairingCarrier n d) = 0 := by
      rw [htotalNat, hgraph]
      simp
    have hbadpair_le :
        Fintype.card (simplePairingBadCarrier n d k Q) ≤
          Fintype.card (simplePairingCarrier n d) :=
      Fintype.card_le_of_injective (fun z => z.1) (by
        intro a b hab
        exact Subtype.ext hab)
    have hbadpair :
        Fintype.card (simplePairingBadCarrier n d k Q) = 0 :=
      Nat.eq_zero_of_le_zero (hpair ▸ hbadpair_le)
    simp [hgraph, hpair, hbadgraph, hbadpair]
  · have hgraph0 :
        (Fintype.card (simpleRegularGraphCarrier n d) : ℚ) ≠ 0 := by
      exact_mod_cast hgraph
    have hpair0 :
        (Fintype.card (simplePairingCarrier n d) : ℚ) ≠ 0 := by
      rw [htotal]
      positivity
    rw [hbad, htotal]
    field_simp [hgraph0, hpair0, ne_of_gt hfac]

set_option maxHeartbeats 800000 in
/-- If every bad simple pairing satisfies `B`, then the fraction of bad `d`-regular graphs is at
most `P(B) / P(simple)` in the uniform configuration model: the conditional-probability inequality
in the second half of Equation (2) of Ben-Shimon–Krivelevich. -/
theorem simpleGraphBad_card_ratio_le_of_ambient_pairing_event
    {n d k : ℕ} (Q : Finset (Fin n))
    {B : FinitePairingOn (Fin n × Fin d) → Prop}
    (hambient :
      ∀ p : simplePairingCarrier n d,
        ¬ (8 * internalEdgeCount (pairingGraph p.1) Q ≤ k * Q.card) →
          B p.1)
    (hpositive : 0 < Fintype.card (simplePairingCarrier n d)) :
    ((Fintype.card (simpleGraphBadCarrier n d k Q) : ℚ) /
        (Fintype.card (simpleRegularGraphCarrier n d) : ℚ)) ≤
      (((Fintype.card {p : FinitePairingOn (Fin n × Fin d) // B p} : ℚ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℚ)) /
        ((Fintype.card (simplePairingCarrier n d) : ℚ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℚ))) := by
  have hpair_le :
      Fintype.card (simplePairingCarrier n d) ≤
        Fintype.card (FinitePairingOn (Fin n × Fin d)) :=
    Fintype.card_le_of_injective (fun p => p.1) (by
      intro a b hab
      exact Subtype.ext hab)
  have hPpositive :
      0 < Fintype.card (FinitePairingOn (Fin n × Fin d)) :=
    lt_of_lt_of_le hpositive hpair_le
  have hpairpos : (0 : ℚ) < Fintype.card (simplePairingCarrier n d) := by
    exact_mod_cast hpositive
  have hPpos : (0 : ℚ) < Fintype.card (FinitePairingOn (Fin n × Fin d)) := by
    exact_mod_cast hPpositive
  have hambientNat :
      Fintype.card (simplePairingBadCarrier n d k Q) ≤
        Fintype.card {p : FinitePairingOn (Fin n × Fin d) // B p} :=
    Fintype.card_le_of_injective
      (fun z => ⟨z.1.1, hambient z.1 z.2⟩) (by
        intro a b hab
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg
          (fun z : {p : FinitePairingOn (Fin n × Fin d) // B p} => z.1) hab)
  have hambientQ :
      (Fintype.card (simplePairingBadCarrier n d k Q) : ℚ) ≤
        (Fintype.card {p : FinitePairingOn (Fin n × Fin d) // B p} : ℚ) := by
    exact_mod_cast hambientNat
  have hratio :=
    simpleGraphBad_card_ratio_eq_simplePairingBad_card_ratio
      (n := n) (d := d) (k := k) Q
  have hcancel :
      (((Fintype.card {p : FinitePairingOn (Fin n × Fin d) // B p} : ℚ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℚ)) /
        ((Fintype.card (simplePairingCarrier n d) : ℚ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℚ))) =
        (Fintype.card {p : FinitePairingOn (Fin n × Fin d) // B p} : ℚ) /
          (Fintype.card (simplePairingCarrier n d) : ℚ) := by
    field_simp [ne_of_gt hPpos, ne_of_gt hpairpos]
  rw [hratio, hcancel]
  apply (div_le_div_iff₀ hpairpos hpairpos).2
  exact mul_le_mul_of_nonneg_right hambientQ hpairpos.le

/-- The event on all pairings of `Fin n × Fin d` that, for some bad index `j` (with
`k |Q| < 8 j`), exactly `2 j` ports of `Q` are paired inside `Q`. -/
def unrestrictedFixedSetBadEvent (n d k : ℕ) (Q : Finset (Fin n))
    (p : FinitePairingOn (Fin n × Fin d)) : Prop :=
  ∃ j : Fin (Q.card * d + 1),
    ¬ (8 * (j : ℕ) ≤ k * Q.card) ∧
      (pairingInternalSet (Q.product (Finset.univ : Finset (Fin d))) p).card =
        2 * (j : ℕ)

/-- The pairings satisfying `unrestrictedFixedSetBadEvent` correspond to the unrestricted strata
`(j, p)`, the index `j` being determined by `p`. -/
noncomputable def unrestrictedFixedSetBadEvent_equiv
    {n d k : ℕ} (Q : Finset (Fin n)) :
    {p : FinitePairingOn (Fin n × Fin d) //
        unrestrictedFixedSetBadEvent n d k Q p} ≃
      unrestrictedFixedSetBadStratumProduct n d k Q := by
  let e : {p : FinitePairingOn (Fin n × Fin d) //
        unrestrictedFixedSetBadEvent n d k Q p} ≃
      unrestrictedFixedSetBadStratumProduct n d k Q :=
    { toFun := fun p => by
        let j := Classical.choose p.2
        exact ⟨⟨j, p.1⟩, Classical.choose_spec p.2⟩
      invFun := fun z => by
        refine ⟨z.1.2, ?_⟩
        exact ⟨z.1.1, z.2.1, z.2.2⟩
      left_inv := by
        intro p
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        apply Subtype.ext
        apply Prod.ext
        · let j := Classical.choose (show
            unrestrictedFixedSetBadEvent n d k Q z.1.2 from
              ⟨z.1.1, z.2.1, z.2.2⟩)
          have hspec := Classical.choose_spec (show
            unrestrictedFixedSetBadEvent n d k Q z.1.2 from
              ⟨z.1.1, z.2.1, z.2.2⟩)
          have hcard :
              (pairingInternalSet
                (Q.product (Finset.univ : Finset (Fin d))) z.1.2).card =
                2 * (j : ℕ) := by
            exact hspec.2
          have hidx : (j : ℕ) = (z.1.1 : ℕ) := by
            have hz := z.2.2
            omega
          exact Fin.ext hidx
        · rfl }
  exact e

set_option maxHeartbeats 1000000 in
/-- The fraction of bad `d`-regular graphs at `Q` is at most the probability of the unrestricted
bad strata divided by the probability that a pairing is simple. -/
theorem simpleGraphBad_card_ratio_le_of_unrestrictedFixedSetBadEvent
    {n d k : ℕ} (Q : Finset (Fin n))
    (hpositive : 0 < Fintype.card (simplePairingCarrier n d)) :
    ((Fintype.card (simpleGraphBadCarrier n d k Q) : ℚ) /
        (Fintype.card (simpleRegularGraphCarrier n d) : ℚ)) ≤
      (((Fintype.card (unrestrictedFixedSetBadStratumProduct n d k Q) : ℚ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℚ)) /
        ((Fintype.card (simplePairingCarrier n d) : ℚ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℚ))) := by
  have hambient :
      ∀ p : simplePairingCarrier n d,
        ¬ (8 * internalEdgeCount (pairingGraph p.1) Q ≤ k * Q.card) →
          unrestrictedFixedSetBadEvent n d k Q p.1 := by
    intro p hp
    let z :=
      simplePairingBadStratumProductEquiv (n := n) (d := d) (k := k) Q
        ⟨p, hp⟩
    exact ⟨z.1.1, z.2.1, z.2.2⟩
  have hbase :=
    simpleGraphBad_card_ratio_le_of_ambient_pairing_event
      (n := n) (d := d) (k := k) Q
      (B := unrestrictedFixedSetBadEvent n d k Q) hambient hpositive
  have hcard :
      Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
          unrestrictedFixedSetBadEvent n d k Q p} =
        Fintype.card (unrestrictedFixedSetBadStratumProduct n d k Q) :=
    Fintype.card_congr (unrestrictedFixedSetBadEvent_equiv Q)
  rw [hcard] at hbase
  exact hbase

/-- When `|Q| d ≤ nd / 2`, the number of unrestricted bad strata elements is the sum of the
profiles `configurationPairingProfile (n d) (|Q| d) j` over bad indices `j` with `2 j ≤ |Q| d`. -/
theorem unrestrictedFixedSetBadStratumProduct_rat_card_eq_configurationPairingProfile_sum
    {n d k : ℕ} (Q : Finset (Fin n))
    (hN : 2 ∣ n * d)
    (haHalf : Q.card * d ≤ (n * d) / 2) :
    (Fintype.card (unrestrictedFixedSetBadStratumProduct n d k Q) : ℚ) =
      ∑ j : Fin (Q.card * d + 1),
        if ¬ (8 * (j : ℕ) ≤ k * Q.card) then
          if 2 * (j : ℕ) ≤ Q.card * d then
            configurationPairingProfile (n * d) (Q.card * d) j.1
          else 0
        else 0 := by
  have hsum :=
    unrestrictedFixedSetBadStratumProduct_card_eq_sum
      (n := n) (d := d) (k := k) Q
  calc
    (Fintype.card (unrestrictedFixedSetBadStratumProduct n d k Q) : ℚ) =
        ((∑ j : Fin (Q.card * d + 1),
          if ¬ (8 * (j : ℕ) ≤ k * Q.card) then
            Fintype.card (productFixedSetPairingEvent n d j.1 Q)
          else 0 : ℕ) : ℚ) := by
      exact_mod_cast hsum
    _ = ∑ j : Fin (Q.card * d + 1),
        if ¬ (8 * (j : ℕ) ≤ k * Q.card) then
          if 2 * (j : ℕ) ≤ Q.card * d then
            configurationPairingProfile (n * d) (Q.card * d) j.1
          else 0
        else 0 := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hbad : ¬ (8 * (j : ℕ) ≤ k * Q.card)
      · simp only [hbad]
        by_cases hinternal : 2 * (j : ℕ) ≤ Q.card * d
        · simp only [hinternal]
          calc
            (Fintype.card (productFixedSetPairingEvent n d j.1 Q) : ℚ) =
                configurationFixedSetPairingFormula (n * d) (Q.card * d) j.1 :=
              productFixedSetPairingEvent_card_cast_eq_configurationFixedSetPairingFormula
                Q hN haHalf hinternal
            _ = configurationPairingProfile (n * d) (Q.card * d) j.1 :=
              configurationFixedSetPairingFormula_eq_profile hN haHalf hinternal
        · simp only [hinternal]
          have hzero :=
            productFixedSetPairingEvent_card_eq_zero_of_not_internal Q hinternal
          rw [hzero]
          norm_num
      · simp only [hbad]
        norm_num

/-- For a small set (`d |Q| ≤ n`, `d ≥ 4`, `k ≥ 16`), the unrestricted bad strata have at most
twice the first bad profile `configurationPairingProfile (n d) (|Q| d) (k |Q| / 8 + 1)`: the
profiles beyond the first bad index decrease at least geometrically with ratio `1 / 2`. -/
theorem unrestrictedFixedSetBadStratumProduct_rat_card_le_two_mul_firstBadProfile_of_small_set
    {n d k : ℕ} (Q : Finset (Fin n))
    (hN : 2 ∣ n * d)
    (haHalf : Q.card * d ≤ (n * d) / 2)
    (hd : 4 ≤ d)
    (hk : 16 ≤ k)
    (hsmall : d * Q.card ≤ n)
    (hstart : k * Q.card / 8 + 1 ≤ (Q.card * d) / 2) :
    (Fintype.card (unrestrictedFixedSetBadStratumProduct n d k Q) : ℚ) ≤
      2 * configurationPairingProfile (n * d) (Q.card * d)
        (k * Q.card / 8 + 1) := by
  have hprofile :=
    unrestrictedFixedSetBadStratumProduct_rat_card_eq_configurationPairingProfile_sum
      (n := n) (d := d) (k := k) Q hN haHalf
  have hthreshold :
      ∀ j, ¬ (8 * j ≤ k * Q.card) → k * Q.card / 8 + 1 ≤ j := by
    intro j hj
    omega
  have hfirst :
      configurationPairingRatio ((n * d) / 2) (Q.card * d)
          (k * Q.card / 8 + 1) ≤ (1 : ℚ) / 2 := by
    exact configurationPairingRatio_firstBad_le_half_of_small_set hN hd hk hsmall
  have htail :=
    configurationBadProfileSum_le_shifted_tail
      (N := n * d) (a := Q.card * d) (q := Q.card) (k := k)
      (j₀ := k * Q.card / 8 + 1)
      hstart hthreshold
  have hgeom :=
    configurationPairingProfile_shifted_tail_le_geometric
      (N := n * d) (a := Q.card * d)
      (j₀ := k * Q.card / 8 + 1) (ρ := (1 : ℚ) / 2)
      haHalf hstart hfirst (by norm_num) (by norm_num)
  calc
    (Fintype.card (unrestrictedFixedSetBadStratumProduct n d k Q) : ℚ) =
        ∑ j : Fin (Q.card * d + 1),
          if ¬ (8 * (j : ℕ) ≤ k * Q.card) then
            if 2 * (j : ℕ) ≤ Q.card * d then
              configurationPairingProfile (n * d) (Q.card * d) j.1
            else 0
          else 0 := hprofile
    _ ≤ ∑ t ∈ Finset.range ((Q.card * d) / 2 -
          (k * Q.card / 8 + 1) + 1),
        configurationPairingProfile (n * d) (Q.card * d)
          (k * Q.card / 8 + 1 + t) := htail
    _ ≤ configurationPairingProfile (n * d) (Q.card * d)
          (k * Q.card / 8 + 1) / (1 - (1 : ℚ) / 2) := hgeom
    _ = 2 * configurationPairingProfile (n * d) (Q.card * d)
          (k * Q.card / 8 + 1) := by ring

set_option maxHeartbeats 800000 in
/-- For a small set `Q`, the fraction of `d`-regular graphs that are bad at `Q` is at most twice
the first bad profile probability divided by the probability that a uniform pairing is simple. -/
theorem simpleGraphBad_card_ratio_le_two_mul_firstBadProfile_div_configuration_and_simple
    {n d k : ℕ} (Q : Finset (Fin n))
    (hN : 2 ∣ n * d)
    (haHalf : Q.card * d ≤ (n * d) / 2)
    (hd : 4 ≤ d)
    (hk : 16 ≤ k)
    (hsmall : d * Q.card ≤ n)
    (hstart : k * Q.card / 8 + 1 ≤ (Q.card * d) / 2)
    (hpositive : 0 < Fintype.card (simplePairingCarrier n d)) :
    ((Fintype.card (simpleGraphBadCarrier n d k Q) : ℚ) /
        (Fintype.card (simpleRegularGraphCarrier n d) : ℚ)) ≤
      ((2 * configurationPairingProfile (n * d) (Q.card * d)
          (k * Q.card / 8 + 1)) /
        ((Nat.factorial (n * d) : ℚ) /
          ((Nat.factorial (n * d / 2) : ℚ) * (2 : ℚ) ^ (n * d / 2)))) /
        ((Fintype.card (simplePairingCarrier n d) : ℚ) /
          ((Nat.factorial (n * d) : ℚ) /
            ((Nat.factorial (n * d / 2) : ℚ) * (2 : ℚ) ^ (n * d / 2)))) := by
  have hbase :=
    simpleGraphBad_card_ratio_le_of_unrestrictedFixedSetBadEvent
      (n := n) (d := d) (k := k) Q hpositive
  have hnum :=
    unrestrictedFixedSetBadStratumProduct_rat_card_le_two_mul_firstBadProfile_of_small_set
      (n := n) (d := d) (k := k) Q hN haHalf hd hk hsmall hstart
  have hpair_le :
      Fintype.card (simplePairingCarrier n d) ≤
        Fintype.card (FinitePairingOn (Fin n × Fin d)) :=
    Fintype.card_le_of_injective (fun p => p.1) (by
      intro a b hab
      exact Subtype.ext hab)
  have hPpositive :
      0 < Fintype.card (FinitePairingOn (Fin n × Fin d)) :=
    lt_of_lt_of_le hpositive hpair_le
  have hPpos : (0 : ℚ) < Fintype.card (FinitePairingOn (Fin n × Fin d)) := by
    exact_mod_cast hPpositive
  have hambient :
      ((Fintype.card (unrestrictedFixedSetBadStratumProduct n d k Q) : ℚ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℚ)) ≤
        (2 * configurationPairingProfile (n * d) (Q.card * d)
            (k * Q.card / 8 + 1)) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℚ) := by
    apply (div_le_div_iff₀ hPpos hPpos).2
    exact mul_le_mul_of_nonneg_right hnum hPpos.le
  have hsimplepos : (0 : ℚ) < Fintype.card (simplePairingCarrier n d) := by
    exact_mod_cast hpositive
  have hsimpleprob :
      (0 : ℚ) ≤
        (Fintype.card (simplePairingCarrier n d) : ℚ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℚ) :=
    div_nonneg (le_of_lt hsimplepos) (le_of_lt hPpos)
  have hratio := hbase.trans (div_le_div_of_nonneg_right hambient hsimpleprob)
  rw [finitePairingOn_product_card_cast_eq_internalPairingFactor hN] at hratio
  exact hratio

/-- A bound `B` on the bad simple pairings at `Q` gives the bound `B / (d!)^n` on the bad
`d`-regular graphs at `Q`. -/
theorem simpleGraphBadCarrier_rat_card_le_of_simplePairingBad
    {n d k : ℕ} (Q : Finset (Fin n)) {B : ℚ}
    (hpair : (Fintype.card (simplePairingBadCarrier n d k Q) : ℚ) ≤ B) :
    (Fintype.card (simpleGraphBadCarrier n d k Q) : ℚ) ≤
      B / (((Nat.factorial d) ^ n : ℕ) : ℚ) := by
  have hcard := simplePairingBad_card_eq_graph_card_mul (n := n) (d := d) (k := k) Q
  have hcardQ :
      (Fintype.card (simplePairingBadCarrier n d k Q) : ℚ) =
        (Fintype.card (simpleGraphBadCarrier n d k Q) : ℚ) *
          (((Nat.factorial d) ^ n : ℕ) : ℚ) := by
    exact_mod_cast hcard
  have hfiber : 0 < (((Nat.factorial d) ^ n : ℕ) : ℚ) := by
    positivity
  apply (le_div_iff₀ hfiber).2
  rw [← hcardQ]
  exact hpair

/-- For a small set `Q`, the number of `d`-regular graphs bad at `Q` is at most twice the first
bad profile divided by `(d!)^n`. -/
theorem simpleGraphBadCarrier_rat_card_le_two_mul_profile_div_factorial_of_small_set
    {n d k : ℕ} (Q : Finset (Fin n))
    (hN : 2 ∣ n * d)
    (haHalf : Q.card * d ≤ (n * d) / 2)
    (hd : 4 ≤ d)
    (hk : 16 ≤ k)
    (hsmall : d * Q.card ≤ n)
    (hstart : k * Q.card / 8 + 1 ≤ (Q.card * d) / 2) :
    (Fintype.card (simpleGraphBadCarrier n d k Q) : ℚ) ≤
      (2 * configurationPairingProfile (n * d) (Q.card * d) (k * Q.card / 8 + 1)) /
        (((Nat.factorial d) ^ n : ℕ) : ℚ) := by
  apply simpleGraphBadCarrier_rat_card_le_of_simplePairingBad
  exact simplePairingBadCarrier_rat_le_two_mul_firstBadProfile_of_small_set
    Q hN haHalf hd hk hsmall hstart

end
end
end Games.FeigeKilian
