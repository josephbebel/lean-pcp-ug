import UniqueGames.KMS.IndependentSetChain
import PCP.SlidingScale.Basic

/-!
# Fixed weight-only unweighting for the BLC endpoint

The existential copy count in `IndependentSetChain` is useful for the mathematical weighted
bridge, but it chooses a different rounding rule on vertices of a witnessing independent set.
That choice cannot be compiled into a source-independent reduction.  This file records the
paper-faithful replacement: once the bias and the alphabet are fixed, use one count table for
every vertex,

```text
  c_D z = ceil (D * vertexWeight z) + 1.
```

The table depends only on the weights, never on an independent-set witness.  The two rounding
inequalities below are the exact aggregate estimates needed by a downstream fixed-parameter program.
The gap transfer is stated with an explicit slack `eta`: a finite table cannot preserve a
threshold at which the weighted witness sits exactly on the boundary, but the BLC theorem has
the required slack.
-/

namespace UniqueGames.KMS

open UniqueGames.DKKMS
open Hardness
open BiasedLongCodeReduction
open scoped Classical BigOperators

noncomputable section

/-- The fixed, witness-independent copy table used for weight-only unweighting. -/
def weightOnlyCopyCount (H : BLCGraph) (D : ℕ) (z : BLCVertex H) : ℕ :=
  ⌈(D : ℝ) * vertexWeight H z⌉₊ + 1

theorem weightOnlyCopyCount_lower_plus_one (H : BLCGraph) (D : ℕ) (z : BLCVertex H) :
    (D : ℝ) * vertexWeight H z + 1 ≤ (weightOnlyCopyCount H D z : ℝ) := by
  unfold weightOnlyCopyCount
  rw [Nat.cast_add, Nat.cast_one]
  have h : (D : ℝ) * vertexWeight H z ≤
      (⌈(D : ℝ) * vertexWeight H z⌉₊ : ℝ) := Nat.le_ceil _
  simpa [add_comm] using (add_le_add_right h (1 : ℝ))

theorem weightOnlyCopyCount_upper (H : BLCGraph) (hp0 : 0 ≤ H.bias) (hp1 : H.bias ≤ 1)
    (D : ℕ) (z : BLCVertex H) :
    (weightOnlyCopyCount H D z : ℝ) ≤ (D : ℝ) * vertexWeight H z + 2 := by
  unfold weightOnlyCopyCount
  rw [Nat.cast_add, Nat.cast_one]
  have hw : 0 ≤ (D : ℝ) * vertexWeight H z :=
    mul_nonneg (Nat.cast_nonneg _) (vertexWeight_nonneg H hp0 hp1 z)
  have h : (⌈(D : ℝ) * vertexWeight H z⌉₊ : ℝ) <
      (D : ℝ) * vertexWeight H z + 1 := Nat.ceil_lt_add_one hw
  linarith

/-- The lower rounding estimate, summed over any carrier. -/
theorem weightOnlyCopyCount_sum_lower (H : BLCGraph) (D : ℕ) (J : Finset (BLCVertex H)) :
    (D : ℝ) * (∑ z ∈ J, vertexWeight H z) + (J.card : ℝ)
      ≤ ∑ z ∈ J, (weightOnlyCopyCount H D z : ℝ) := by
  have hsum := Finset.sum_le_sum (s := J)
    (fun z hz => weightOnlyCopyCount_lower_plus_one H D z)
  calc
    (D : ℝ) * (∑ z ∈ J, vertexWeight H z) + (J.card : ℝ) =
        ∑ z ∈ J, ((D : ℝ) * vertexWeight H z + 1) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
    _ ≤ _ := hsum

/-- The upper rounding estimate, summed over any carrier. -/
theorem weightOnlyCopyCount_sum_upper (H : BLCGraph) (hp0 : 0 ≤ H.bias) (hp1 : H.bias ≤ 1)
    (D : ℕ) (J : Finset (BLCVertex H)) :
    ∑ z ∈ J, (weightOnlyCopyCount H D z : ℝ) ≤
      (D : ℝ) * (∑ z ∈ J, vertexWeight H z) + 2 * (J.card : ℝ) := by
  have hsum := Finset.sum_le_sum (s := J)
    (fun z hz => weightOnlyCopyCount_upper H hp0 hp1 D z)
  calc
    ∑ z ∈ J, (weightOnlyCopyCount H D z : ℝ) ≤
        ∑ z ∈ J, ((D : ℝ) * vertexWeight H z + 2) := hsum
    _ = (D : ℝ) * (∑ z ∈ J, vertexWeight H z) + 2 * (J.card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring

/-- The total fixed-table count is bounded below by its ideal weighted total. -/
theorem weightOnlyCopyCard_lower (H : BLCGraph) (D : ℕ) :
    (D : ℝ) * (H.game.vertexCard : ℝ) + (Fintype.card (BLCVertex H) : ℝ) ≤
      (copyCard H (weightOnlyCopyCount H D) : ℝ) := by
  have h := weightOnlyCopyCount_sum_lower H D (Finset.univ : Finset (BLCVertex H))
  simp [copyCard, sum_vertexWeight] at h ⊢
  exact h

/-- The total fixed-table count is bounded above by its ideal weighted total. -/
theorem weightOnlyCopyCard_upper (H : BLCGraph) (hp0 : 0 ≤ H.bias) (hp1 : H.bias ≤ 1)
    (D : ℕ) :
    (copyCard H (weightOnlyCopyCount H D) : ℝ) ≤
      (D : ℝ) * (H.game.vertexCard : ℝ) +
        2 * (Fintype.card (BLCVertex H) : ℝ) := by
  have h := weightOnlyCopyCount_sum_upper H hp0 hp1 D (Finset.univ : Finset (BLCVertex H))
  simp [copyCard, sum_vertexWeight] at h ⊢
  exact h

theorem weightOnly_scale_yes_of_fixed_alphabet
    (H : BLCGraph) {a eta : ℝ} {D : ℕ}
    (ha : 0 ≤ a) (hN : 0 < H.game.vertexCard)
    (hscale : a * (2 * (2 ^ H.game.alphabetCard : ℕ) + 1) ≤ (D : ℝ) * eta) :
    a * (2 * (Fintype.card (BLCVertex H) : ℝ) + 1) ≤
      (D : ℝ) * eta * (H.game.vertexCard : ℝ) := by
  have hcard : (Fintype.card (BLCVertex H) : ℝ) =
      (H.game.vertexCard : ℝ) * (2 : ℝ) ^ H.game.alphabetCard := by
    rw [blcVertex_card]
    norm_num
  rw [hcard]
  have hNcast : (1 : ℝ) ≤ (H.game.vertexCard : ℝ) := by exact_mod_cast hN
  have hNnonneg : (0 : ℝ) ≤ (H.game.vertexCard : ℝ) :=
    le_trans (by norm_num) hNcast
  have hscaleR : a * (2 * ((2 : ℝ) ^ H.game.alphabetCard) + 1) ≤
      (D : ℝ) * eta := by
    simpa [Nat.cast_pow] using hscale
  have hscale' := mul_le_mul_of_nonneg_right hscaleR hNnonneg
  have hdiff : 0 ≤ a * ((H.game.vertexCard : ℝ) - 1) :=
    mul_nonneg ha (sub_nonneg.mpr hNcast)
  nlinarith

theorem weightOnly_scale_no_of_fixed_alphabet
    (H : BLCGraph) {eta : ℝ} {D : ℕ}
    (hscale : 2 * (2 ^ H.game.alphabetCard : ℕ) ≤ (D : ℝ) * eta) :
    2 * (Fintype.card (BLCVertex H) : ℝ) ≤
      (D : ℝ) * eta * (H.game.vertexCard : ℝ) := by
  have hcard : (Fintype.card (BLCVertex H) : ℝ) =
      (H.game.vertexCard : ℝ) * (2 : ℝ) ^ H.game.alphabetCard := by
    rw [blcVertex_card]
    norm_num
  rw [hcard]
  have hNnonneg : (0 : ℝ) ≤ (H.game.vertexCard : ℝ) := Nat.cast_nonneg _
  have hscaleR : 2 * ((2 : ℝ) ^ H.game.alphabetCard) ≤
      (D : ℝ) * eta := by
    simpa [Nat.cast_pow] using hscale
  have hscale' := mul_le_mul_of_nonneg_right hscaleR hNnonneg
  nlinarith

theorem exists_weightOnly_scale (A : ℕ) {a eta : ℝ} (heta : 0 < eta) :
    ∃ D : ℕ,
      a * (2 * (2 : ℝ) ^ A + 1) ≤ (D : ℝ) * eta ∧
      2 * (2 : ℝ) ^ A ≤ (D : ℝ) * eta := by
  let M : ℝ := max
    (a * (2 * (2 : ℝ) ^ A + 1) / eta)
    (2 * (2 : ℝ) ^ A / eta)
  obtain ⟨D, hD⟩ := exists_nat_ge M
  refine ⟨D, ?_, ?_⟩
  · have hM : a * (2 * (2 : ℝ) ^ A + 1) / eta ≤ (D : ℝ) :=
      le_trans (le_max_left _ _) hD
    rw [div_le_iff₀ heta] at hM
    simpa [mul_comm] using hM
  · have hM : 2 * (2 : ℝ) ^ A / eta ≤ (D : ℝ) :=
      le_trans (le_max_right _ _) hD
    rw [div_le_iff₀ heta] at hM
    simpa [mul_comm] using hM

/-! ## The slackened gap transfer

The two scale assumptions are deliberately explicit.  They are the only numerical obligations a
later fixed-parameter choice of `D` has to discharge.  In particular, they do not mention a
witness independent set or any existentially selected copy table.
-/

theorem gapISYes_weightOnly
    (H : BLCGraph) (hp0 : 0 ≤ H.bias) (hp1 : H.bias ≤ 1)
    {a eta : ℝ} {D : ℕ} (ha : 0 ≤ a)
    {I : Finset (BLCVertex H)} (hI : relationTableIndependentSet H I)
    (hN : 0 < H.game.vertexCard)
    (hmass : a + eta ≤ independentSetMass H I)
    (hscale : a * (2 * (Fintype.card (BLCVertex H) : ℝ) + 1) ≤
      (D : ℝ) * eta * (H.game.vertexCard : ℝ)) :
    GapISYes a (blowup H (weightOnlyCopyCount H D)) := by
  refine gapISYes_blowup H _ hI ?_
  have hsum := le_sum_vertexWeight_of_le_mass H hN hmass
  have hcopy := weightOnlyCopyCard_upper H hp0 hp1 D
  have hIcount := weightOnlyCopyCount_sum_lower H D I
  have hcardI : (I.card : ℝ) ≤ (Fintype.card (BLCVertex H) : ℝ) := by
    exact_mod_cast Finset.card_le_univ I
  have hden : (copyCard H (weightOnlyCopyCount H D) : ℝ) + 1 ≤
      (D : ℝ) * (H.game.vertexCard : ℝ) +
        2 * (Fintype.card (BLCVertex H) : ℝ) + 1 := by
    linarith
  have hdenmul := mul_le_mul_of_nonneg_left hden ha
  have hD : (D : ℝ) * (a + eta) * (H.game.vertexCard : ℝ) ≤
      (D : ℝ) * (∑ z ∈ I, vertexWeight H z) := by
    have h := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg D)
    simpa [mul_assoc, mul_left_comm, mul_comm] using h
  have hscale' : a * ((D : ℝ) * (H.game.vertexCard : ℝ)) +
      a * (2 * (Fintype.card (BLCVertex H) : ℝ) + 1) ≤
      a * ((D : ℝ) * (H.game.vertexCard : ℝ)) +
        (D : ℝ) * eta * (H.game.vertexCard : ℝ) :=
    add_le_add (le_refl _) hscale
  have hmain : a * ((D : ℝ) * (H.game.vertexCard : ℝ) +
        2 * (Fintype.card (BLCVertex H) : ℝ) + 1) ≤
      (D : ℝ) * (∑ z ∈ I, vertexWeight H z) := by
    calc
      a * ((D : ℝ) * (H.game.vertexCard : ℝ) +
          2 * (Fintype.card (BLCVertex H) : ℝ) + 1) =
          a * ((D : ℝ) * (H.game.vertexCard : ℝ)) +
            a * (2 * (Fintype.card (BLCVertex H) : ℝ) + 1) := by ring
      _ ≤ a * ((D : ℝ) * (H.game.vertexCard : ℝ)) +
          (D : ℝ) * eta * (H.game.vertexCard : ℝ) := hscale'
      _ = (D : ℝ) * (a + eta) * (H.game.vertexCard : ℝ) := by ring
      _ ≤ _ := hD
  have hIcount' : (D : ℝ) * (∑ z ∈ I, vertexWeight H z) ≤
      ∑ z ∈ I, (weightOnlyCopyCount H D z : ℝ) := by
    linarith [hIcount]
  linarith

theorem gapISNo_weightOnly
    (H : BLCGraph) (hp0 : 0 ≤ H.bias) (hp1 : H.bias ≤ 1)
    {b eta : ℝ} {D : ℕ} (hb : 0 ≤ b)
    (hN : 0 < H.game.vertexCard)
    (hmass : ∀ I : Finset (BLCVertex H), relationTableIndependentSet H I →
      independentSetMass H I < b - eta)
    (hscale : 2 * (Fintype.card (BLCVertex H) : ℝ) ≤
      (D : ℝ) * eta * (H.game.vertexCard : ℝ)) :
    GapISNo b (blowup H (weightOnlyCopyCount H D)) := by
  apply gapISNo_blowup H _
  intro I hI
  have hsumlt := sum_vertexWeight_lt_of_mass_lt H hN (hmass I hI)
  have hsum : ∑ z ∈ I, vertexWeight H z ≤
      (b - eta) * (H.game.vertexCard : ℝ) := le_of_lt hsumlt
  have hIcount := weightOnlyCopyCount_sum_upper H hp0 hp1 D I
  have hcardI : (I.card : ℝ) ≤ (Fintype.card (BLCVertex H) : ℝ) := by
    exact_mod_cast Finset.card_le_univ I
  have hD := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg D)
  have hcount : ∑ z ∈ I, (weightOnlyCopyCount H D z : ℝ) ≤
      (D : ℝ) * ((b - eta) * (H.game.vertexCard : ℝ)) +
        2 * (Fintype.card (BLCVertex H) : ℝ) := by
    linarith
  have hscale' : (D : ℝ) * ((b - eta) * (H.game.vertexCard : ℝ)) +
      2 * (Fintype.card (BLCVertex H) : ℝ) ≤
      b * ((D : ℝ) * (H.game.vertexCard : ℝ)) := by
    nlinarith [hscale]
  have hcopy := weightOnlyCopyCard_lower H D
  have hden : (D : ℝ) * (H.game.vertexCard : ℝ) ≤
      (copyCard H (weightOnlyCopyCount H D) : ℝ) + 1 := by
    linarith
  have hdenmul := mul_le_mul_of_nonneg_left hden hb
  calc
    ∑ z ∈ I, (weightOnlyCopyCount H D z : ℝ) ≤
        (D : ℝ) * ((b - eta) * (H.game.vertexCard : ℝ)) +
          2 * (Fintype.card (BLCVertex H) : ℝ) := hcount
    _ ≤ b * ((D : ℝ) * (H.game.vertexCard : ℝ)) := hscale'
    _ ≤ b * ((copyCard H (weightOnlyCopyCount H D) : ℝ) + 1) := hdenmul

/-! ## The fixed-alphabet semantic reduction

The BLC theorem fixes the alphabet before it produces a game, but its weighted endpoint is
quantified over an abstract `BLCGraph`.  The two predicates below retain exactly the data needed
by the rounding argument: a fixed alphabet, a nonempty cloud set (the weighted mass is normalized
by its size), a probability bias, and the weighted promise.  They are intentionally semantic
predicates; no evaluator or witness-dependent choice is hidden in them.
-/

def fixedAlphabetBLCYes (A : ℕ) (a : ℝ) (H : BLCGraph) : Prop :=
  H.game.alphabetCard = A ∧ 0 < H.game.vertexCard ∧
    0 ≤ H.bias ∧ H.bias ≤ 1 ∧ HasIndependentSetAt a H

def fixedAlphabetBLCNo (A : ℕ) (b : ℝ) (H : BLCGraph) : Prop :=
  H.game.alphabetCard = A ∧ 0 < H.game.vertexCard ∧
    0 ≤ H.bias ∧ H.bias ≤ 1 ∧ HasNoIndependentSetAt b H

/-! The source thresholds are shifted by the rounding slack: a weighted witness at `a + eta`
becomes an unweighted witness at `a`, while a weighted upper bound `b - eta` becomes an
unweighted upper bound at `b`. -/

theorem gapReduces_fixedAlphabet_weightOnly
    {A : ℕ} {a b eta : ℝ} {D : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hscaleYes : a * (2 * ((2 ^ A : ℕ) : ℝ) + 1) ≤ (D : ℝ) * eta)
    (hscaleNo : 2 * ((2 ^ A : ℕ) : ℝ) ≤ (D : ℝ) * eta) :
    UniqueGames.DKKMS.GapReduces
      (fixedAlphabetBLCYes A (a + eta))
      (fixedAlphabetBLCNo A (b - eta))
      (GapISYes a) (GapISNo b) := by
  refine ⟨fun H => blowup H (weightOnlyCopyCount H D), ?_, ?_⟩
  · rintro H ⟨hA, hN, hp0, hp1, hH⟩
    rcases hH with ⟨I, hI, hmass⟩
    apply gapISYes_weightOnly H hp0 hp1 ha hI hN hmass
    have hscaleYes' : a * (2 * ((2 ^ H.game.alphabetCard : ℕ) : ℝ) + 1) ≤
        (D : ℝ) * eta := by
      simpa [hA] using hscaleYes
    exact weightOnly_scale_yes_of_fixed_alphabet H ha hN hscaleYes'
  · rintro H ⟨hA, hN, hp0, hp1, hH⟩
    apply gapISNo_weightOnly H hp0 hp1 hb hN hH
    have hscaleNo' : 2 * ((2 ^ H.game.alphabetCard : ℕ) : ℝ) ≤
        (D : ℝ) * eta := by
      simpa [hA] using hscaleNo
    exact weightOnly_scale_no_of_fixed_alphabet H hscaleNo'

/-! ## A size-aware total endpoint

The semantic reduction above is already enough for the ordinary gap predicate, but the paper's
polynomial chain also needs a size estimate.  The map below is total: malformed BLC objects (wrong
alphabet, empty cloud set, or a non-probability bias) go to the fixed two-vertex graph.  On the
promised branch it uses the same one fixed count table as `gapReduces_fixedAlphabet_weightOnly`.
The fallback is important because `SizedGapReduction.size_le` is unconditional on the source
promise.
-/

def fixedWeightOnlyGuard (A : ℕ) (H : BLCGraph) : Prop :=
  H.game.alphabetCard = A ∧ 0 < H.game.vertexCard ∧
    0 ≤ H.bias ∧ H.bias ≤ 1

noncomputable def fixedWeightOnlyGraph (A D : ℕ) (H : BLCGraph) : BundledGraph :=
  if fixedWeightOnlyGuard A H then
    blowup H (weightOnlyCopyCount H D)
  else
    trivialGraph

def fixedWeightOnlySizeBound (A D N : ℕ) : ℕ :=
  (D + 2 * 2 ^ A) * N + 2

theorem fixedWeightOnlyGraph_size_le (A D : ℕ) (H : BLCGraph) :
    (fixedWeightOnlyGraph A D H).n ≤
      fixedWeightOnlySizeBound A D H.game.vertexCard := by
  classical
  by_cases hguard : fixedWeightOnlyGuard A H
  · rcases hguard with ⟨hA, hN, hp0, hp1⟩
    rw [fixedWeightOnlyGraph, if_pos ⟨hA, hN, hp0, hp1⟩, blowup_n]
    have hcard : Fintype.card (BLCVertex H) =
        H.game.vertexCard * 2 ^ A := by
      rw [blcVertex_card, hA]
    have hcopyR := weightOnlyCopyCard_upper H hp0 hp1 D
    have hcopy : copyCard H (weightOnlyCopyCount H D) ≤
        D * H.game.vertexCard + 2 * Fintype.card (BLCVertex H) := by
      exact_mod_cast hcopyR
    rw [hcard] at hcopy
    unfold fixedWeightOnlySizeBound
    calc
      copyCard H (weightOnlyCopyCount H D) + 1 ≤
          D * H.game.vertexCard + 2 * (H.game.vertexCard * 2 ^ A) + 1 := by
            exact Nat.succ_le_succ hcopy
      _ = (D + 2 * 2 ^ A) * H.game.vertexCard + 1 := by ring
      _ ≤ (D + 2 * 2 ^ A) * H.game.vertexCard + 2 := by omega
  · rw [fixedWeightOnlyGraph, if_neg hguard]
    simp only [trivialGraph]
    unfold fixedWeightOnlySizeBound
    omega

theorem fixedWeightOnlyGraph_yes
    {A : ℕ} {a eta : ℝ} {D : ℕ} (ha : 0 ≤ a)
    (hscale : a * (2 * (2 : ℝ) ^ A + 1) ≤ (D : ℝ) * eta)
    {H : BLCGraph} (hH : fixedAlphabetBLCYes A (a + eta) H) :
    GapISYes a (fixedWeightOnlyGraph A D H) := by
  classical
  rcases hH with ⟨hA, hN, hp0, hp1, hH⟩
  have hguard : fixedWeightOnlyGuard A H := ⟨hA, hN, hp0, hp1⟩
  rw [fixedWeightOnlyGraph, if_pos hguard]
  rcases hH with ⟨I, hI, hmass⟩
  exact gapISYes_weightOnly H hp0 hp1 ha hI hN hmass
    (weightOnly_scale_yes_of_fixed_alphabet H ha hN (by simpa [hA] using hscale))

theorem fixedWeightOnlyGraph_no
    {A : ℕ} {b eta : ℝ} {D : ℕ} (hb : 0 ≤ b)
    (hscale : 2 * (2 : ℝ) ^ A ≤ (D : ℝ) * eta)
    {H : BLCGraph} (hH : fixedAlphabetBLCNo A (b - eta) H) :
    GapISNo b (fixedWeightOnlyGraph A D H) := by
  classical
  rcases hH with ⟨hA, hN, hp0, hp1, hH⟩
  have hguard : fixedWeightOnlyGuard A H := ⟨hA, hN, hp0, hp1⟩
  rw [fixedWeightOnlyGraph, if_pos hguard]
  exact gapISNo_weightOnly H hp0 hp1 hb hN hH
    (weightOnly_scale_no_of_fixed_alphabet H (by simpa [hA] using hscale))

noncomputable def sizedGapReduction_fixedAlphabet_weightOnly
    {A : ℕ} {a b eta : ℝ} {D : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hscaleYes : a * (2 * (2 : ℝ) ^ A + 1) ≤ (D : ℝ) * eta)
    (hscaleNo : 2 * (2 : ℝ) ^ A ≤ (D : ℝ) * eta) :
    PCP.SlidingScale.SizedGapReduction
      (fun H : BLCGraph => H.game.vertexCard)
      (fun G : BundledGraph => G.n)
      (fixedAlphabetBLCYes A (a + eta))
      (fixedAlphabetBLCNo A (b - eta))
      (GapISYes a) (GapISNo b)
      (fixedWeightOnlySizeBound A D) := by
  refine
    { reduce := fixedWeightOnlyGraph A D
      size_le := fixedWeightOnlyGraph_size_le A D
      completeness := fun H hH => fixedWeightOnlyGraph_yes ha hscaleYes hH
      soundness := fun H hH => fixedWeightOnlyGraph_no hb hscaleNo hH }

end
end UniqueGames.KMS
