import Games.FeigeKilian.McKayWormald.ClassNormalization
import Games.FeigeKilian.McKayWormald.ConfigurationClasses

/-!
# McKay--Wormald: the triple-link tail of the truncated pairings

The partition of the truncated pairings into configuration classes restricts to the classes whose
triple-link count exceeds a cutoff `T`. This file proves the resulting exact identity between
the mass of those classes and the probability of the tail event
`mckayWormaldTruncatedTripleTailEvent`, bounds that probability by the `N₃` event
`tripleCellPairCountProbability` for all pairings, and splits the probability of the truncated
pairings into the classes with at most `T` triple links plus this tail.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The truncated pairing has more than `T` triple links. -/
def mckayWormaldTruncatedTripleTailEvent {n d T : ℕ}
    (p : mckayWormaldTruncatedCarrier n d) : Prop :=
  T < mckayWormaldTripleLinkCount p.1

/-- The truncated pairings with more than `T` triple links are in bijection with the disjoint
union of the configuration classes `C_{ℓ,δ,t}` with `T < t`. -/
noncomputable def mckayWormaldTruncatedTripleTailEventEquiv {n d T : ℕ} :
    {p : mckayWormaldTruncatedCarrier n d //
      mckayWormaldTruncatedTripleTailEvent (T := T) p} ≃
      Σ i : {i : mckayWormaldClassIndex n d // T < i.2.2.1},
        mckayWormaldConfigurationClass i.1 := by
  let e0 :
      (Σ i : mckayWormaldClassIndex n d,
        {p : mckayWormaldTruncatedCarrier n d //
          mckayWormaldClassIndexOf p = i}) ≃
        mckayWormaldTruncatedCarrier n d :=
    Equiv.sigmaFiberEquiv
      (mckayWormaldClassIndexOf (n := n) (d := d))
  let e1 :
      {x : (Σ i : mckayWormaldClassIndex n d,
          {p : mckayWormaldTruncatedCarrier n d //
            mckayWormaldClassIndexOf p = i}) //
        T < x.1.2.2.1} ≃
      {p : mckayWormaldTruncatedCarrier n d //
        mckayWormaldTruncatedTripleTailEvent (T := T) p} :=
    Equiv.subtypeEquiv e0
      (by
        intro x
        rw [show e0 x = x.2.1 by
          dsimp [e0]
          exact Equiv.sigmaFiberEquiv_apply _ x]
        have hcount :=
          mckayWormaldConfigurationClass_tripleLinkCount_eq x.1
            (⟨x.2.1, x.2.2⟩ :
              mckayWormaldConfigurationClass x.1)
        simpa [mckayWormaldTruncatedTripleTailEvent] using
          (show T < x.1.2.2.1 ↔
            T < mckayWormaldTripleLinkCount x.2.1.1 by rw [hcount]))
  let e2 :=
    Equiv.subtypeSigmaEquiv
      (fun i : mckayWormaldClassIndex n d =>
        {p : mckayWormaldTruncatedCarrier n d //
          mckayWormaldClassIndexOf p = i})
      (fun i => T < i.2.2.1)
  exact e1.symm.trans (e2.trans (Equiv.refl _))

/-- The total size of the configuration classes with more than `T` triple links, divided by the
number of pairings, equals the probability of `mckayWormaldTruncatedTripleTailEvent`. -/
theorem mckayWormaldTruncatedTripleTail_sum_eq_event_card_div_pairing_card
    {n d T : ℕ} :
    (∑ i ∈ (Finset.univ.filter
        (fun i : mckayWormaldClassIndex n d => T < i.2.2.1)),
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) =
      (Fintype.card
        {p : mckayWormaldTruncatedCarrier n d //
          mckayWormaldTruncatedTripleTailEvent (T := T) p} : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
  let P : mckayWormaldClassIndex n d → Prop :=
    fun i => T < i.2.2.1
  let f : mckayWormaldClassIndex n d → ℝ := fun i =>
    (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
      (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)
  have hsub :
      (∑ i ∈ (Finset.univ.filter P), f i) =
        ∑ i : {i : mckayWormaldClassIndex n d // P i}, f i.1 := by
    exact Finset.sum_subtype (Finset.univ.filter P)
      (by intro i; simp [P]) f
  have hcard := Fintype.card_congr
    (mckayWormaldTruncatedTripleTailEventEquiv
      (n := n) (d := d) (T := T))
  rw [Fintype.card_sigma] at hcard
  have hcardR :
      (Fintype.card
          {p : mckayWormaldTruncatedCarrier n d //
            mckayWormaldTruncatedTripleTailEvent (T := T) p} : ℝ) =
        ∑ i : {i : mckayWormaldClassIndex n d // P i},
          (Fintype.card (mckayWormaldConfigurationClass i.1) : ℝ) := by
    exact_mod_cast hcard
  calc
    (∑ i ∈ (Finset.univ.filter
        (fun i : mckayWormaldClassIndex n d => T < i.2.2.1)),
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) =
        ∑ i ∈ Finset.univ.filter P, f i := by
      rw [Finset.sum_div]
    _ = ∑ i : {i : mckayWormaldClassIndex n d // P i}, f i.1 := hsub
    _ = (∑ i : {i : mckayWormaldClassIndex n d // P i},
        (Fintype.card (mckayWormaldConfigurationClass i.1) : ℝ)) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
      dsimp [f]
      rw [Finset.sum_div]
    _ = (Fintype.card
          {p : mckayWormaldTruncatedCarrier n d //
            mckayWormaldTruncatedTripleTailEvent (T := T) p} : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
      rw [hcardR]

set_option maxHeartbeats 1000000 in
/-- The probability that a pairing is truncated and has more than `N₃` triple links is at most
the probability `tripleCellPairCountProbability n d` that an arbitrary pairing has more than
`N₃` triple links. -/
theorem mckayWormaldTruncatedTripleTail_probability_le_tripleCellPairCountProbability
    (n d : ℕ) :
    (Fintype.card
      {p : mckayWormaldTruncatedCarrier n d //
        mckayWormaldTruncatedTripleTailEvent
          (T := mckayWormaldN3 n d) p} : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
      tripleCellPairCountProbability n d := by
  let f :
      {p : mckayWormaldTruncatedCarrier n d //
        mckayWormaldTruncatedTripleTailEvent
          (T := mckayWormaldN3 n d) p} →
      {p : FinitePairingOn (Fin n × Fin d) //
        tripleCellPairCountEvent n d p} := fun p =>
    ⟨p.1.1, by
      have hsource := p.2
      have hsource' :
          mckayWormaldN3 n d + 1 ≤
            mckayWormaldTripleLinkCount p.1.1 := by
        dsimp [mckayWormaldTruncatedTripleTailEvent] at hsource
        omega
      simpa [tripleCellPairCountEvent, mckayWormaldTripleLinkCount,
        mckayWormaldTripleLinkFinset, tripleCellPairFinset] using hsource'⟩
  have hf : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg
      (fun z : {p : FinitePairingOn (Fin n × Fin d) //
        tripleCellPairCountEvent n d p} => z.1) hpq
  have hcard := Fintype.card_le_of_injective f hf
  have hcardR :
      (Fintype.card
        {p : mckayWormaldTruncatedCarrier n d //
          mckayWormaldTruncatedTripleTailEvent
            (T := mckayWormaldN3 n d) p} : ℝ) ≤
        (Fintype.card
          {p : FinitePairingOn (Fin n × Fin d) //
            tripleCellPairCountEvent n d p} : ℝ) := by
    exact_mod_cast hcard
  unfold tripleCellPairCountProbability
  exact div_le_div_of_nonneg_right hcardR (by positivity)

set_option maxHeartbeats 1000000 in
/-- Splitting the truncated pairings at a triple-link cutoff `T`: the probability of the truncated
pairings equals `simplePairingProbability n d` times the sum, over classes with at most `T` triple
links, of `|C_{ℓ,δ,t}| / |C_{0,0,0}|`, plus the probability of the tail with more than `T` triple
links. The hypothesis `hzero` says that `C_{0,0,0}` is nonempty. -/
theorem mckayWormaldTruncatedCarrier_probability_eq_boundedTripleClass_sum_add_tail
    {n d T : ℕ}
    (hzero : 0 < Fintype.card
      (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d))) :
    (Fintype.card (mckayWormaldTruncatedCarrier n d) : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) =
      simplePairingProbability n d *
        (∑ i ∈ (Finset.univ.filter
          (fun i : mckayWormaldClassIndex n d => i.2.2.1 ≤ T)),
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d)) : ℝ)) +
        (Fintype.card
          {p : mckayWormaldTruncatedCarrier n d //
            mckayWormaldTruncatedTripleTailEvent (T := T) p} : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
  let P : mckayWormaldClassIndex n d → Prop :=
    fun i => i.2.2.1 ≤ T
  let zeroCard : ℝ :=
    Fintype.card
      (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d))
  let pairingCard : ℝ :=
    Fintype.card (FinitePairingOn (Fin n × Fin d))
  let f : mckayWormaldClassIndex n d → ℝ := fun i =>
    (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) / zeroCard
  have hzeroR : 0 < zeroCard := by
    dsimp [zeroCard]
    exact_mod_cast hzero
  have hpairing : 0 < Fintype.card (FinitePairingOn (Fin n × Fin d)) := by
    have hz : Nonempty
        (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d)) :=
      Fintype.card_pos_iff.mp hzero
    rcases hz with ⟨p⟩
    exact Fintype.card_pos_iff.mpr ⟨p.1.1⟩
  have hpairingR : 0 < pairingCard := by
    dsimp [pairingCard]
    exact_mod_cast hpairing
  have hsplit :
      (∑ i : mckayWormaldClassIndex n d, f i) =
        (∑ i ∈ Finset.univ.filter P, f i) +
          ∑ i ∈ Finset.univ.filter (fun i => ¬ P i), f i := by
    symm
    exact Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (mckayWormaldClassIndex n d)) P f
  have hfilter :
      Finset.univ.filter (fun i : mckayWormaldClassIndex n d => ¬ P i) =
        Finset.univ.filter
          (fun i : mckayWormaldClassIndex n d => T < i.2.2.1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp [P]
    omega
  have htail :=
    mckayWormaldTruncatedTripleTail_sum_eq_event_card_div_pairing_card
      (n := n) (d := d) (T := T)
  have htail_norm :
      simplePairingProbability n d *
          (∑ i ∈ Finset.univ.filter
            (fun i : mckayWormaldClassIndex n d => T < i.2.2.1),
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
              zeroCard) =
        (Fintype.card
          {p : mckayWormaldTruncatedCarrier n d //
            mckayWormaldTruncatedTripleTailEvent (T := T) p} : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
    rw [simplePairingProbability_eq_mckayWormaldZeroClass_card_div_pairing_card]
    dsimp [zeroCard, pairingCard] at hzeroR hpairingR ⊢
    rw [Finset.mul_sum]
    rw [← htail]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    field_simp [ne_of_gt hzeroR, ne_of_gt hpairingR]
  have htail_norm_f :
      simplePairingProbability n d *
          (∑ i ∈ Finset.univ.filter
            (fun i : mckayWormaldClassIndex n d => T < i.2.2.1), f i) =
        (Fintype.card
          {p : mckayWormaldTruncatedCarrier n d //
            mckayWormaldTruncatedTripleTailEvent (T := T) p} : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
    simpa only [f] using htail_norm
  have hbelow :
      (∑ i ∈ Finset.univ.filter P, f i) =
        ∑ i ∈ Finset.univ.filter
          (fun i : mckayWormaldClassIndex n d => i.2.2.1 ≤ T),
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d)) : ℝ) := by
    rfl
  have hnorm :=
    mckayWormaldTruncatedCarrier_probability_eq_simplePairing_mul_class_ratio_sum hzero
  calc
    (Fintype.card (mckayWormaldTruncatedCarrier n d) : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) =
      simplePairingProbability n d *
        ∑ i : mckayWormaldClassIndex n d,
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d)) : ℝ) := hnorm
    _ = simplePairingProbability n d *
        ((∑ i ∈ Finset.univ.filter P, f i) +
          ∑ i ∈ Finset.univ.filter (fun i => ¬ P i), f i) := by
      simpa only [f, zeroCard] using
        congrArg (fun x : ℝ => simplePairingProbability n d * x) hsplit
    _ = simplePairingProbability n d *
        (∑ i ∈ Finset.univ.filter P, f i) +
          simplePairingProbability n d *
            (∑ i ∈ Finset.univ.filter (fun i => ¬ P i), f i) := by
      rw [mul_add]
    _ = simplePairingProbability n d *
        (∑ i ∈ Finset.univ.filter
          (fun i : mckayWormaldClassIndex n d => i.2.2.1 ≤ T),
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d)) : ℝ)) +
          (Fintype.card
            {p : mckayWormaldTruncatedCarrier n d //
              mckayWormaldTruncatedTripleTailEvent (T := T) p} : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
      rw [hfilter, htail_norm_f, hbelow]

end
end
end Games.FeigeKilian
