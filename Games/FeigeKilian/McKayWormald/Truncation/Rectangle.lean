import Games.FeigeKilian.McKayWormald.TripleLinks.TruncatedTail
import Games.FeigeKilian.McKayWormald.TripleLinks.SwitchingRatio

/-!
# McKay--Wormald: the rectangle of class indices

The partition of the truncated pairings into configuration classes `C_{ℓ,δ,t}` is split along
the rectangle `ℓ ≤ L`, `δ ≤ D`, `t ≤ T` of class indices and its complement. The probability of
the truncated pairings is `simplePairingProbability n d` times the sum of the class ratios
`|C_{ℓ,δ,t}| / |C_{0,0,0}|` over the rectangle, plus the probability of the event that a
truncated pairing lies outside the rectangle. That event is the union of the three tails (more
than `L` loops, more than `D` double links, more than `T` triple links), which are estimated
separately.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The class index `(ℓ, δ, t)` lies in the rectangle `ℓ ≤ L`, `δ ≤ D`, `t ≤ T`. -/
def mckayWormaldTruncatedRectangle {n d L D T : ℕ}
    (i : mckayWormaldClassIndex n d) : Prop :=
  i.1.1 ≤ L ∧ i.2.1.1 ≤ D ∧ i.2.2.1 ≤ T

/-- The truncated pairing has more than `L` loops, more than `D` double links, or more than `T`
triple links, i.e. its class index lies outside the rectangle. -/
def mckayWormaldTruncatedOutsideRectangleEvent {n d L D T : ℕ}
    (p : mckayWormaldTruncatedCarrier n d) : Prop :=
  mckayWormaldLoopPairCount p.1 > L ∨
    mckayWormaldDoubleLinkCount p.1 > D ∨
      mckayWormaldTripleLinkCount p.1 > T

/-- The first coordinate of the class index of a truncated pairing is its number of loops. -/
lemma mckayWormaldClassIndexOf_loopCount_eq {n d : ℕ}
    (p : mckayWormaldTruncatedCarrier n d) :
    (mckayWormaldClassIndexOf p).1.1 = mckayWormaldLoopPairCount p.1 := by
  rfl

lemma mckayWormaldClassIndexOf_doubleLinkCount_eq {n d : ℕ}
    (p : mckayWormaldTruncatedCarrier n d) :
    (mckayWormaldClassIndexOf p).2.1.1 = mckayWormaldDoubleLinkCount p.1 := by
  rfl

lemma mckayWormaldClassIndexOf_tripleLinkCount_eq {n d : ℕ}
    (p : mckayWormaldTruncatedCarrier n d) :
    (mckayWormaldClassIndexOf p).2.2.1 = mckayWormaldTripleLinkCount p.1 := by
  rfl

/-- A truncated pairing satisfies `mckayWormaldTruncatedOutsideRectangleEvent` exactly when its
class index is not in the rectangle. -/
lemma mckayWormaldTruncatedOutsideRectangleEvent_iff_not_rectangle
    {n d L D T : ℕ} (p : mckayWormaldTruncatedCarrier n d) :
    mckayWormaldTruncatedOutsideRectangleEvent (L := L) (D := D) (T := T) p ↔
      ¬ mckayWormaldTruncatedRectangle (L := L) (D := D) (T := T)
        (mckayWormaldClassIndexOf p) := by
  constructor
  · intro hp hrect
    have hrect' :
        (mckayWormaldClassIndexOf p).1.1 ≤ L ∧
          (mckayWormaldClassIndexOf p).2.1.1 ≤ D ∧
            (mckayWormaldClassIndexOf p).2.2.1 ≤ T := by
      simpa [mckayWormaldTruncatedRectangle] using hrect
    rcases hp with hloop | hdouble | htriple
    · have hidx := mckayWormaldClassIndexOf_loopCount_eq p
      omega
    · have hidx := mckayWormaldClassIndexOf_doubleLinkCount_eq p
      omega
    · have hidx := mckayWormaldClassIndexOf_tripleLinkCount_eq p
      omega
  · intro hp
    by_cases hloop : (mckayWormaldClassIndexOf p).1.1 ≤ L
    · by_cases hdouble : (mckayWormaldClassIndexOf p).2.1.1 ≤ D
      · by_cases htriple : (mckayWormaldClassIndexOf p).2.2.1 ≤ T
        · exact (hp ⟨hloop, hdouble, htriple⟩).elim
        · right
          right
          have hidx := mckayWormaldClassIndexOf_tripleLinkCount_eq p
          omega
      · right
        left
        have hidx := mckayWormaldClassIndexOf_doubleLinkCount_eq p
        omega
    · left
      have hidx := mckayWormaldClassIndexOf_loopCount_eq p
      omega

/-- The truncated pairings outside the rectangle are in bijection with the disjoint union of the
configuration classes whose index lies outside the rectangle. -/
noncomputable def mckayWormaldTruncatedOutsideRectangleEventEquiv
    {n d L D T : ℕ} :
    {p : mckayWormaldTruncatedCarrier n d //
      mckayWormaldTruncatedOutsideRectangleEvent (L := L) (D := D) (T := T) p} ≃
      Σ i : {i : mckayWormaldClassIndex n d //
          ¬ mckayWormaldTruncatedRectangle (L := L) (D := D) (T := T) i},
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
        ¬ mckayWormaldTruncatedRectangle (L := L) (D := D) (T := T) x.1} ≃
      {p : mckayWormaldTruncatedCarrier n d //
        mckayWormaldTruncatedOutsideRectangleEvent (L := L) (D := D) (T := T) p} :=
    Equiv.subtypeEquiv e0
      (by
        intro x
        rw [show e0 x = x.2.1 by
          dsimp [e0]
          exact Equiv.sigmaFiberEquiv_apply _ x]
        simpa [x.2.2] using
          (mckayWormaldTruncatedOutsideRectangleEvent_iff_not_rectangle
            (L := L) (D := D) (T := T) x.2.1).symm)
  let e2 :=
    Equiv.subtypeSigmaEquiv
      (fun i : mckayWormaldClassIndex n d =>
        {p : mckayWormaldTruncatedCarrier n d //
          mckayWormaldClassIndexOf p = i})
      (fun i => ¬ mckayWormaldTruncatedRectangle (L := L) (D := D) (T := T) i)
  exact e1.symm.trans e2

/-- The grid `Fin (T + 1) × Fin (D + 1) × Fin (L + 1)` is in bijection with the class indices in
the rectangle, through `mckayWormaldFixedRectangleClassIndex`. The bounds `hL`, `hD`, `hT` make
every grid point a valid class index. -/
noncomputable def mckayWormaldTruncatedRectangleEquiv
    {n d L D T : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1) :
    (Fin (T + 1) × Fin (D + 1) × Fin (L + 1)) ≃
      {i : mckayWormaldClassIndex n d //
        mckayWormaldTruncatedRectangle (L := L) (D := D) (T := T) i} where
  toFun z :=
    ⟨mckayWormaldFixedRectangleClassIndex hL hD hT
        z.2.2.1 z.2.1.1 z.1.1, by
      change min z.2.2.1 L ≤ L ∧
        min z.2.1.1 D ≤ D ∧ min z.1.1 T ≤ T
      exact ⟨Nat.min_le_right _ _, Nat.min_le_right _ _, Nat.min_le_right _ _⟩⟩
  invFun i := by
    have hi :
        i.1.1.1 ≤ L ∧ i.1.2.1.1 ≤ D ∧ i.1.2.2.1 ≤ T := by
      simpa [mckayWormaldTruncatedRectangle] using i.2
    exact
      ⟨⟨i.1.2.2.1, by omega⟩,
        ⟨⟨i.1.2.1.1, by omega⟩,
          ⟨i.1.1.1, by omega⟩⟩⟩
  left_inv z := by
    have hT' : z.1.1 ≤ T := by omega
    have hD' : z.2.1.1 ≤ D := by omega
    have hL' : z.2.2.1 ≤ L := by omega
    dsimp
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hT']
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hD']
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hL']
  right_inv i := by
    have hi :
        i.1.1.1 ≤ L ∧ i.1.2.1.1 ≤ D ∧ i.1.2.2.1 ≤ T := by
      simpa [mckayWormaldTruncatedRectangle] using i.2
    dsimp
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hi.1]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hi.2.1]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hi.2.2]

set_option maxHeartbeats 1200000 in
/-- The triple sum over `t ≤ T`, `δ ≤ D`, `ℓ ≤ L` of the class ratios `|C_{ℓ,δ,t}| / |C_{0,0,0}|`
equals the sum of the same ratios over the class indices in the rectangle. -/
theorem mckayWormaldTruncatedRectangle_class_ratio_sum_eq_filtered
    {n d L D T : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1) :
    (∑ t ∈ Finset.range (T + 1),
      ∑ delta ∈ Finset.range (D + 1),
        ∑ ell ∈ Finset.range (L + 1),
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldZeroClassIndex n d)) : ℝ)) =
      ∑ i ∈ (Finset.univ.filter
        (fun i : mckayWormaldClassIndex n d =>
          mckayWormaldTruncatedRectangle (L := L) (D := D) (T := T) i)),
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldZeroClassIndex n d)) : ℝ) := by
  let P : mckayWormaldClassIndex n d → Prop :=
    mckayWormaldTruncatedRectangle (L := L) (D := D) (T := T)
  let f : mckayWormaldClassIndex n d → ℝ := fun i =>
    (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
      (Fintype.card
        (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d)) : ℝ)
  have hsub :
      (∑ i ∈ (Finset.univ.filter P), f i) =
        ∑ i : {i : mckayWormaldClassIndex n d // P i}, f i.1 := by
    exact Finset.sum_subtype (Finset.univ.filter P)
      (by intro i; simp [P]) f
  have hequiv :
      (∑ z : Fin (T + 1) × Fin (D + 1) × Fin (L + 1),
        f (mckayWormaldTruncatedRectangleEquiv hL hD hT z).1) =
        ∑ i : {i : mckayWormaldClassIndex n d // P i}, f i.1 := by
    apply Fintype.sum_equiv (mckayWormaldTruncatedRectangleEquiv hL hD hT)
      (fun z => f (mckayWormaldTruncatedRectangleEquiv hL hD hT z).1)
      (fun i => f i.1)
    intro z
    rfl
  calc
    (∑ t ∈ Finset.range (T + 1),
      ∑ delta ∈ Finset.range (D + 1),
        ∑ ell ∈ Finset.range (L + 1),
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldZeroClassIndex n d)) : ℝ)) =
        ∑ z : Fin (T + 1) × Fin (D + 1) × Fin (L + 1),
          f (mckayWormaldTruncatedRectangleEquiv hL hD hT z).1 := by
      simp only [Finset.sum_range, Fintype.sum_prod_type]
      rfl
    _ = ∑ i : {i : mckayWormaldClassIndex n d // P i}, f i.1 := hequiv
    _ = ∑ i ∈ (Finset.univ.filter P), f i := hsub.symm
    _ = ∑ i ∈ (Finset.univ.filter
        (fun i : mckayWormaldClassIndex n d =>
          mckayWormaldTruncatedRectangle (L := L) (D := D) (T := T) i)),
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldZeroClassIndex n d)) : ℝ) := by
      rfl

set_option maxHeartbeats 1600000 in
/-- The probability that a uniform pairing is truncated equals `simplePairingProbability n d`
times the sum of the class ratios `|C_{ℓ,δ,t}| / |C_{0,0,0}|` over `ℓ ≤ L`, `δ ≤ D`, `t ≤ T`,
plus the probability that it is truncated and lies outside that rectangle. -/
theorem mckayWormaldTruncatedCarrier_probability_eq_fixedRectangle_class_ratio_sum_add_outside
    {n d L D T : ℕ}
    (hzero : 0 < Fintype.card
      (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d)))
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1) :
    (Fintype.card (mckayWormaldTruncatedCarrier n d) : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) =
      simplePairingProbability n d *
        (∑ t ∈ Finset.range (T + 1),
          ∑ delta ∈ Finset.range (D + 1),
            ∑ ell ∈ Finset.range (L + 1),
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
                (Fintype.card
                  (mckayWormaldConfigurationClass
                    (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) +
        (Fintype.card
          {p : mckayWormaldTruncatedCarrier n d //
            mckayWormaldTruncatedOutsideRectangleEvent
              (L := L) (D := D) (T := T) p} : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
  let P : mckayWormaldClassIndex n d → Prop :=
    mckayWormaldTruncatedRectangle (L := L) (D := D) (T := T)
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
  have houtside :=
    mckayWormaldTruncatedOutsideRectangleEventEquiv
      (n := n) (d := d) (L := L) (D := D) (T := T)
  have hcard := Fintype.card_congr houtside
  rw [Fintype.card_sigma] at hcard
  have hcardR :
      (Fintype.card
          {p : mckayWormaldTruncatedCarrier n d //
            mckayWormaldTruncatedOutsideRectangleEvent
              (L := L) (D := D) (T := T) p} : ℝ) =
        ∑ i : {i : mckayWormaldClassIndex n d // ¬ P i},
          (Fintype.card (mckayWormaldConfigurationClass i.1) : ℝ) := by
    exact_mod_cast hcard
  have hsubOutside :
      (∑ i ∈ Finset.univ.filter (fun i => ¬ P i), f i) =
        ∑ i : {i : mckayWormaldClassIndex n d // ¬ P i}, f i.1 := by
    exact Finset.sum_subtype (Finset.univ.filter (fun i => ¬ P i))
      (by intro i; simp) f
  have houtside_norm :
      simplePairingProbability n d *
          (∑ i ∈ Finset.univ.filter (fun i => ¬ P i), f i) =
        (Fintype.card
          {p : mckayWormaldTruncatedCarrier n d //
            mckayWormaldTruncatedOutsideRectangleEvent
              (L := L) (D := D) (T := T) p} : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
    rw [simplePairingProbability_eq_mckayWormaldZeroClass_card_div_pairing_card]
    rw [hsubOutside]
    dsimp [f, zeroCard, pairingCard] at hzeroR hpairingR ⊢
    rw [← Finset.sum_div]
    rw [← hcardR]
    field_simp [ne_of_gt hzeroR, ne_of_gt hpairingR]
  have hrectangle :=
    mckayWormaldTruncatedRectangle_class_ratio_sum_eq_filtered
      (n := n) (d := d) (L := L) (D := D) (T := T) hL hD hT
  have hzeroIndex :
      mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0 =
        mckayWormaldZeroClassIndex n d := by
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex, mckayWormaldZeroClassIndex]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, mckayWormaldZeroClassIndex]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, mckayWormaldZeroClassIndex]
  have hrectangle_f :
      (∑ t ∈ Finset.range (T + 1),
        ∑ delta ∈ Finset.range (D + 1),
          ∑ ell ∈ Finset.range (L + 1),
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) =
        ∑ i ∈ Finset.univ.filter P, f i := by
    simpa only [f, zeroCard, hzeroIndex] using hrectangle
  have hnorm :=
    mckayWormaldTruncatedCarrier_probability_eq_simplePairing_mul_class_ratio_sum hzero
  calc
    (Fintype.card (mckayWormaldTruncatedCarrier n d) : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) =
      simplePairingProbability n d *
        ∑ i : mckayWormaldClassIndex n d,
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldZeroClassIndex n d)) : ℝ) := hnorm
    _ = simplePairingProbability n d *
        ((∑ i ∈ Finset.univ.filter P, f i) +
          ∑ i ∈ Finset.univ.filter (fun i => ¬ P i), f i) := by
      simpa only [f, zeroCard] using
        congrArg (fun x : ℝ => simplePairingProbability n d * x) hsplit
    _ = simplePairingProbability n d * (∑ i ∈ Finset.univ.filter P, f i) +
          simplePairingProbability n d *
            (∑ i ∈ Finset.univ.filter (fun i => ¬ P i), f i) := by
      rw [mul_add]
    _ = simplePairingProbability n d *
          (∑ t ∈ Finset.range (T + 1),
            ∑ delta ∈ Finset.range (D + 1),
              ∑ ell ∈ Finset.range (L + 1),
                (Fintype.card
                  (mckayWormaldConfigurationClass
                    (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
                  (Fintype.card
                    (mckayWormaldConfigurationClass
                      (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) +
          (Fintype.card
            {p : mckayWormaldTruncatedCarrier n d //
              mckayWormaldTruncatedOutsideRectangleEvent
                (L := L) (D := D) (T := T) p} : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
      rw [hrectangle_f, houtside_norm]

/-- The truncated pairing has more than `L` loops. -/
def mckayWormaldTruncatedLoopTailEvent {n d L : ℕ}
    (p : mckayWormaldTruncatedCarrier n d) : Prop :=
  mckayWormaldLoopPairCount p.1 > L

/-- The truncated pairing has more than `D` double links. -/
def mckayWormaldTruncatedDoubleLinkTailEvent {n d D : ℕ}
    (p : mckayWormaldTruncatedCarrier n d) : Prop :=
  mckayWormaldDoubleLinkCount p.1 > D

/-- The truncated pairing has more than `T` triple links. -/
def mckayWormaldTruncatedTripleLinkTailEvent {n d T : ℕ}
    (p : mckayWormaldTruncatedCarrier n d) : Prop :=
  mckayWormaldTripleLinkCount p.1 > T

/-- Lying outside the rectangle is the union of the loop, double-link and triple-link tails. -/
lemma mckayWormaldTruncatedOutsideRectangleEvent_iff_tail_union
    {n d L D T : ℕ} (p : mckayWormaldTruncatedCarrier n d) :
    mckayWormaldTruncatedOutsideRectangleEvent (L := L) (D := D) (T := T) p ↔
      mckayWormaldTruncatedLoopTailEvent (L := L) p ∨
        mckayWormaldTruncatedDoubleLinkTailEvent (D := D) p ∨
          mckayWormaldTruncatedTripleLinkTailEvent (T := T) p := by
  rfl

set_option maxHeartbeats 800000 in
/-- Union bound: the probability of lying outside the rectangle is at most the sum of the
probabilities of the three tails. -/
theorem mckayWormaldTruncatedOutsideRectangleProbability_le_three_tails
    {n d L D T : ℕ} :
    (Fintype.card
        {p : mckayWormaldTruncatedCarrier n d //
          mckayWormaldTruncatedOutsideRectangleEvent
            (L := L) (D := D) (T := T) p} : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
      (Fintype.card
          {p : mckayWormaldTruncatedCarrier n d //
            mckayWormaldTruncatedLoopTailEvent (L := L) p} : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) +
        (Fintype.card
            {p : mckayWormaldTruncatedCarrier n d //
              mckayWormaldTruncatedDoubleLinkTailEvent (D := D) p} : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) +
          (Fintype.card
              {p : mckayWormaldTruncatedCarrier n d //
                mckayWormaldTruncatedTripleLinkTailEvent (T := T) p} : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
  let e :
      {p : mckayWormaldTruncatedCarrier n d //
        mckayWormaldTruncatedOutsideRectangleEvent
          (L := L) (D := D) (T := T) p} ≃
      {p : mckayWormaldTruncatedCarrier n d //
        mckayWormaldTruncatedLoopTailEvent (L := L) p ∨
          mckayWormaldTruncatedDoubleLinkTailEvent (D := D) p ∨
            mckayWormaldTruncatedTripleLinkTailEvent (T := T) p} :=
    Equiv.subtypeEquiv (Equiv.refl _)
      (by
        intro p
        exact mckayWormaldTruncatedOutsideRectangleEvent_iff_tail_union p)
  have hcardEq :
      Fintype.card
          {p : mckayWormaldTruncatedCarrier n d //
            mckayWormaldTruncatedOutsideRectangleEvent
              (L := L) (D := D) (T := T) p} =
        Fintype.card
          {p : mckayWormaldTruncatedCarrier n d //
            mckayWormaldTruncatedLoopTailEvent (L := L) p ∨
              mckayWormaldTruncatedDoubleLinkTailEvent (D := D) p ∨
                mckayWormaldTruncatedTripleLinkTailEvent (T := T) p} :=
    Fintype.card_congr e
  have hcard :
      Fintype.card
          {p : mckayWormaldTruncatedCarrier n d //
            mckayWormaldTruncatedOutsideRectangleEvent
              (L := L) (D := D) (T := T) p} ≤
        Fintype.card
            {p : mckayWormaldTruncatedCarrier n d //
              mckayWormaldTruncatedLoopTailEvent (L := L) p} +
          Fintype.card
            {p : mckayWormaldTruncatedCarrier n d //
              mckayWormaldTruncatedDoubleLinkTailEvent (D := D) p} +
            Fintype.card
              {p : mckayWormaldTruncatedCarrier n d //
                mckayWormaldTruncatedTripleLinkTailEvent (T := T) p} := by
    rw [hcardEq]
    have hfirst := Fintype.card_subtype_or
      (fun p : mckayWormaldTruncatedCarrier n d =>
        mckayWormaldTruncatedLoopTailEvent (L := L) p)
      (fun p : mckayWormaldTruncatedCarrier n d =>
        mckayWormaldTruncatedDoubleLinkTailEvent (D := D) p ∨
          mckayWormaldTruncatedTripleLinkTailEvent (T := T) p)
    have hsecond := Fintype.card_subtype_or
      (fun p : mckayWormaldTruncatedCarrier n d =>
        mckayWormaldTruncatedDoubleLinkTailEvent (D := D) p)
      (fun p : mckayWormaldTruncatedCarrier n d =>
        mckayWormaldTruncatedTripleLinkTailEvent (T := T) p)
    calc
      Fintype.card
          {p : mckayWormaldTruncatedCarrier n d //
            mckayWormaldTruncatedLoopTailEvent (L := L) p ∨
              mckayWormaldTruncatedDoubleLinkTailEvent (D := D) p ∨
                mckayWormaldTruncatedTripleLinkTailEvent (T := T) p} ≤
          Fintype.card
              {p : mckayWormaldTruncatedCarrier n d //
                mckayWormaldTruncatedLoopTailEvent (L := L) p} +
            Fintype.card
              {p : mckayWormaldTruncatedCarrier n d //
                mckayWormaldTruncatedDoubleLinkTailEvent (D := D) p ∨
                  mckayWormaldTruncatedTripleLinkTailEvent (T := T) p} := hfirst
      _ ≤ Fintype.card
              {p : mckayWormaldTruncatedCarrier n d //
                mckayWormaldTruncatedLoopTailEvent (L := L) p} +
            (Fintype.card
                {p : mckayWormaldTruncatedCarrier n d //
                  mckayWormaldTruncatedDoubleLinkTailEvent (D := D) p} +
              Fintype.card
                {p : mckayWormaldTruncatedCarrier n d //
                  mckayWormaldTruncatedTripleLinkTailEvent (T := T) p}) := by
        exact Nat.add_le_add_left hsecond _
      _ = Fintype.card
              {p : mckayWormaldTruncatedCarrier n d //
                mckayWormaldTruncatedLoopTailEvent (L := L) p} +
            Fintype.card
              {p : mckayWormaldTruncatedCarrier n d //
                mckayWormaldTruncatedDoubleLinkTailEvent (D := D) p} +
            Fintype.card
              {p : mckayWormaldTruncatedCarrier n d //
                mckayWormaldTruncatedTripleLinkTailEvent (T := T) p} := by
        omega
  have hcardR :
      (Fintype.card
          {p : mckayWormaldTruncatedCarrier n d //
            mckayWormaldTruncatedOutsideRectangleEvent
              (L := L) (D := D) (T := T) p} : ℝ) ≤
        (Fintype.card
            {p : mckayWormaldTruncatedCarrier n d //
              mckayWormaldTruncatedLoopTailEvent (L := L) p} : ℝ) +
          (Fintype.card
              {p : mckayWormaldTruncatedCarrier n d //
                mckayWormaldTruncatedDoubleLinkTailEvent (D := D) p} : ℝ) +
            (Fintype.card
                {p : mckayWormaldTruncatedCarrier n d //
                  mckayWormaldTruncatedTripleLinkTailEvent (T := T) p} : ℝ) := by
    exact_mod_cast hcard
  calc
    (Fintype.card
          {p : mckayWormaldTruncatedCarrier n d //
            mckayWormaldTruncatedOutsideRectangleEvent
              (L := L) (D := D) (T := T) p} : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
      ((Fintype.card
          {p : mckayWormaldTruncatedCarrier n d //
            mckayWormaldTruncatedLoopTailEvent (L := L) p} : ℝ) +
        (Fintype.card
          {p : mckayWormaldTruncatedCarrier n d //
            mckayWormaldTruncatedDoubleLinkTailEvent (D := D) p} : ℝ) +
        (Fintype.card
          {p : mckayWormaldTruncatedCarrier n d //
            mckayWormaldTruncatedTripleLinkTailEvent (T := T) p} : ℝ)) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) :=
      div_le_div_of_nonneg_right hcardR (Nat.cast_nonneg _)
    _ =
      (Fintype.card
          {p : mckayWormaldTruncatedCarrier n d //
            mckayWormaldTruncatedLoopTailEvent (L := L) p} : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) +
        (Fintype.card
            {p : mckayWormaldTruncatedCarrier n d //
              mckayWormaldTruncatedDoubleLinkTailEvent (D := D) p} : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) +
          (Fintype.card
              {p : mckayWormaldTruncatedCarrier n d //
                mckayWormaldTruncatedTripleLinkTailEvent (T := T) p} : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
      rw [add_div, add_div]

end
end
end Games.FeigeKilian
