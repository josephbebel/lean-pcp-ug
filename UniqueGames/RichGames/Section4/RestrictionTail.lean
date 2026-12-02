import UniqueGames.RichGames.Section4.ConditionedInfluence

/-!
# Counting restrictions with an influential coordinate

At each output coordinate, group maps by the two entries in that coordinate's fibre.
Apply the conditioned tail bound in each group and sum over the output coordinates.
-/

namespace UniqueGames.RichGames

open Finset Slice.SymmetricGroup
open scoped BigOperators

noncomputable section

/-- The refined Lemma 4.10 in the range of the conditioned bound. Count only influential output
coordinates whose two preimages have low degree-`d` influence, retaining the finite-size term
after the union bound. -/
theorem badFraction_truncLowDegree_le_of_fourthMomentBound (m : ℕ) [NeZero m] (hm : 2 ≤ m) (K : ℝ) (hK : 0 < K)
    (d : ℕ) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ n : ℕ, 4 * d ≤ n - 1 → TwoToOneFourthMomentBound (n - 1) (2 * d) →
        ∀ δ τ : ℝ, 0 < δ → ∀ f : LongCodeRealFunc m (2 * n),
        ((univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
            ∃ j : Fin n, δ ≤ longCodeInfluence (restrict (truncLowDegree m n K d f) π) j ∧
              ∀ i, π.1 i = j → longCodeLowDegreeInfluence d f i ≤ τ).card : ℝ)
          / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)
        ≤ C / δ ^ 4 * ∑ i ∈ univ.filter (fun i : Fin (2 * n) =>
              longCodeLowDegreeInfluence d f i ≤ τ),
            longCodeInfluence (truncLowDegree m n K d f) i ^ 4
          + C' / (δ ^ 4 * ((n : ℝ) + 1)) *
              (Probability.avg (fun z => (truncLowDegree m n K d f z) ^ 4)) ^ 2 := by
  classical
  obtain ⟨C₀, C₁, hC₀, hC₁, hcond⟩ :=
    condFraction_truncLowDegree_le_of_fourthMomentBound m hm K hK d
  refine ⟨4 * C₀, 4 * C₁, by positivity, by positivity, ?_⟩
  intro n hn hsize δ τ hδ f
  by_cases hnzero : n = 0
  · subst n
    simp
    positivity
  have hnpos : 0 < n := Nat.pos_of_ne_zero hnzero
  have hS : (0 : ℝ) < (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast hnpos
  let L : Finset (Fin (2 * n)) :=
    univ.filter (fun i => longCodeLowDegreeInfluence d f i ≤ τ)
  let Pairs : Finset (Fin (2 * n) × Fin (2 * n)) :=
    (L.product L).filter (fun p => p.1 ≠ p.2)
  let Bj : Fin n → Finset (TwoToOne (Fin (2 * n)) (Fin n)) := fun j =>
    univ.filter fun π =>
      δ ≤ longCodeInfluence (restrict (truncLowDegree m n K d f) π) j ∧
      ∀ i, π.1 i = j → longCodeLowDegreeInfluence d f i ≤ τ
  let Cp : Fin n → Fin (2 * n) × Fin (2 * n) →
      Finset (TwoToOne (Fin (2 * n)) (Fin n)) := fun j p =>
    (Bj j).filter fun π => π.1 p.1 = j ∧ π.1 p.2 = j
  let B : Finset (TwoToOne (Fin (2 * n)) (Fin n)) :=
    univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
      ∃ j : Fin n,
        δ ≤ longCodeInfluence (restrict (truncLowDegree m n K d f) π) j ∧
        ∀ i, π.1 i = j → longCodeLowDegreeInfluence d f i ≤ τ
  let V : ℝ := Probability.avg (fun z : LongCodePoint m (2 * n) =>
    (truncLowDegree m n K d f z) ^ 4)
  have hBsub : B ⊆ (univ : Finset (Fin n)).biUnion Bj := by
    intro π hπ
    obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hπ).2
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  have hBjsub : ∀ j : Fin n, Bj j ⊆ Pairs.biUnion (Cp j) := by
    intro j π hπ
    have hfib : 1 < (univ.filter fun l : Fin (2 * n) => π.1 l = j).card := by
      rw [π.2 j]
      norm_num
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hfib
    have hπ' := (Finset.mem_filter.1 hπ).2
    have haL : a ∈ L := by
      change a ∈ ((Finset.univ : Finset (Fin (2 * n))).filter (fun i =>
        longCodeLowDegreeInfluence d f i ≤ τ))
      exact Finset.mem_filter.2
        ⟨Finset.mem_univ _, hπ'.2 a (Finset.mem_filter.1 ha).2⟩
    have hbL : b ∈ L := by
      change b ∈ ((Finset.univ : Finset (Fin (2 * n))).filter (fun i =>
        longCodeLowDegreeInfluence d f i ≤ τ))
      exact Finset.mem_filter.2
        ⟨Finset.mem_univ _, hπ'.2 b (Finset.mem_filter.1 hb).2⟩
    refine Finset.mem_biUnion.2 ⟨(a, b), ?_, ?_⟩
    · change (a, b) ∈ (L.product L).filter (fun p => p.1 ≠ p.2)
      exact Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨haL, hbL⟩, hab⟩
    · change π ∈ (Bj j).filter (fun π => π.1 a = j ∧ π.1 b = j)
      exact Finset.mem_filter.2
        ⟨hπ, ⟨(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2⟩⟩
  have hCpcard : ∀ (j : Fin n) (p : Fin (2 * n) × Fin (2 * n)), p ∈ Pairs →
      ((Cp j p).card : ℝ) ≤
        ((condMaps n p.1 p.2 j).card : ℝ) *
          (C₀ / δ ^ 4 *
              (longCodeInfluence (truncLowDegree m n K d f) p.1 ^ 4 +
                longCodeInfluence (truncLowDegree m n K d f) p.2 ^ 4) +
            C₁ / (δ ^ 4 * ((n : ℝ) + 1) ^ 2) * V ^ 2) := by
    intro j p hp
    have hpne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
    have hcond' := hcond n hn hsize δ hδ (j := j) hpne f
    let X : Finset (TwoToOne (Fin (2 * n)) (Fin n)) :=
      (condMaps n p.1 p.2 j).filter fun π =>
        δ ≤ longCodeInfluence (restrict (truncLowDegree m n K d f) π) j
    have hsub : Cp j p ⊆ X := by
      intro π hπ
      have hcp := Finset.mem_filter.1 hπ
      have hbj := Finset.mem_filter.1 hcp.1
      change π ∈ (condMaps n p.1 p.2 j).filter (fun π =>
        δ ≤ longCodeInfluence (restrict (truncLowDegree m n K d f) π) j)
      refine Finset.mem_filter.2 ⟨?_, hbj.2.1⟩
      rw [condMaps]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hcp.2⟩
    have hcard : (Cp j p).card ≤ X.card := Finset.card_le_card hsub
    have hcardR : ((Cp j p).card : ℝ) ≤ (X.card : ℝ) := by
      exact_mod_cast hcard
    have hTpos : (0 : ℝ) < (condMaps n p.1 p.2 j).card := by
      exact_mod_cast card_condMaps_pos n hpne j
    have hX : (X.card : ℝ) ≤
        (C₀ / δ ^ 4 *
              (longCodeInfluence (truncLowDegree m n K d f) p.1 ^ 4 +
                longCodeInfluence (truncLowDegree m n K d f) p.2 ^ 4) +
            C₁ / (δ ^ 4 * ((n : ℝ) + 1) ^ 2) * V ^ 2) *
          ((condMaps n p.1 p.2 j).card : ℝ) := by
      have h' := hcond'
      rw [div_le_iff₀ hTpos] at h'
      simpa only [X, V] using h'
    exact hcardR.trans (by simpa [mul_comm] using hX)
  have hcard1 : B.card ≤ ∑ j : Fin n, (Bj j).card :=
    (Finset.card_le_card hBsub).trans Finset.card_biUnion_le
  have hcard2 : ∀ j : Fin n, ((Bj j).card : ℝ) ≤
      ∑ p ∈ Pairs, ((Cp j p).card : ℝ) := by
    intro j
    have h := (Finset.card_le_card (hBjsub j)).trans (Finset.card_biUnion_le)
    calc
      ((Bj j).card : ℝ) ≤ ((∑ p ∈ Pairs, (Cp j p).card : ℕ) : ℝ) := by
        exact_mod_cast h
      _ = ∑ p ∈ Pairs, ((Cp j p).card : ℝ) := by
        push_cast
        rfl
  have hglobal : (B.card : ℝ) ≤
      ∑ j : Fin n, ∑ p ∈ Pairs, ((Cp j p).card : ℝ) := by
    calc
      (B.card : ℝ) ≤ ((∑ j : Fin n, (Bj j).card : ℕ) : ℝ) := by
        exact_mod_cast hcard1
      _ = ∑ j : Fin n, ((Bj j).card : ℝ) := by
        push_cast
        rfl
      _ ≤ ∑ j : Fin n, ∑ p ∈ Pairs, ((Cp j p).card : ℝ) :=
        Finset.sum_le_sum fun j _ => hcard2 j
  let a : Fin (2 * n) → ℝ := fun i =>
    longCodeInfluence (truncLowDegree m n K d f) i ^ 4
  have ha : ∀ i, 0 ≤ a i := by
    intro i
    dsimp [a]
    positivity
  have hpairSum :
      (∑ p ∈ Pairs, (a p.1 + a p.2)) ≤
        4 * (n : ℝ) * ∑ i ∈ L, a i := by
    have hsub : Pairs ⊆ L.product L := by
      intro p hp
      exact (Finset.mem_filter.1 hp).1
    have hsumSub :
        (∑ p ∈ Pairs, (a p.1 + a p.2)) ≤
          ∑ p ∈ L.product L, (a p.1 + a p.2) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by
        intro p hp hnot
        exact add_nonneg (ha p.1) (ha p.2))
    have hLcard : (L.card : ℝ) ≤ 2 * (n : ℝ) := by
      have hLcard' : L.card ≤ 2 * n := by
        simpa using (Finset.card_le_univ L)
      exact_mod_cast hLcard'
    have hsumL : 0 ≤ ∑ i ∈ L, a i := by
      exact Finset.sum_nonneg fun i _ => ha i
    have hprod :
        (∑ p ∈ L.product L, (a p.1 + a p.2)) =
          2 * (L.card : ℝ) * ∑ i ∈ L, a i := by
      rw [show L.product L = L ×ˢ L by rfl, Finset.sum_product]
      simp only [Finset.sum_add_distrib]
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    calc
      (∑ p ∈ Pairs, (a p.1 + a p.2)) ≤
          2 * (L.card : ℝ) * ∑ i ∈ L, a i := hsumSub.trans_eq hprod
      _ = (2 * (L.card : ℝ)) * ∑ i ∈ L, a i := by ring
      _ ≤ (4 * (n : ℝ)) * ∑ i ∈ L, a i := by
        apply mul_le_mul_of_nonneg_right
        · nlinarith [hLcard]
        · exact hsumL
      _ = 4 * (n : ℝ) * ∑ i ∈ L, a i := by ring
  have hcardCond : ∀ (i i' : Fin (2 * n)) (j : Fin n), i ≠ i' →
      ((condMaps n i i' j).card : ℝ) =
        (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) /
          (((2 * n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
    intro i i' j hii'
    have hcard := card_condMaps_mul n hii' j
    have hcardR : (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) =
        ((2 * n - 1 : ℕ) : ℝ) * ((n : ℝ) * (condMaps n i i' j).card) := by
      exact_mod_cast hcard
    have hden : (0 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) * (n : ℝ) := by
      have h2n1 : 0 < 2 * n - 1 := by omega
      have h2n1real : (0 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) := by
        exact_mod_cast h2n1
      positivity
    apply (eq_div_iff (ne_of_gt hden)).2
    rw [hcardR]
    ring
  have hglobalBound : (B.card : ℝ) ≤
      ∑ j : Fin n, ∑ p ∈ Pairs,
        ((condMaps n p.1 p.2 j).card : ℝ) *
          (C₀ / δ ^ 4 * (a p.1 + a p.2) +
            C₁ / (δ ^ 4 * ((n : ℝ) + 1) ^ 2) * V ^ 2) := by
    calc
      (B.card : ℝ) ≤ ∑ j : Fin n, ∑ p ∈ Pairs, ((Cp j p).card : ℝ) := hglobal
      _ ≤ ∑ j : Fin n, ∑ p ∈ Pairs,
          ((condMaps n p.1 p.2 j).card : ℝ) *
            (C₀ / δ ^ 4 * (a p.1 + a p.2) +
              C₁ / (δ ^ 4 * ((n : ℝ) + 1) ^ 2) * V ^ 2) := by
        apply Finset.sum_le_sum
        intro j hj
        apply Finset.sum_le_sum
        intro p hp
        simpa [a, mul_comm, mul_left_comm, mul_assoc] using hCpcard j p hp
  have hmainSum :
      (∑ j : Fin n, ∑ p ∈ Pairs,
        ((condMaps n p.1 p.2 j).card : ℝ) * (C₀ / δ ^ 4) *
          (a p.1 + a p.2)) ≤
        (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) *
          (4 * C₀ / δ ^ 4) * ∑ i ∈ L, a i := by
    calc
      (∑ j : Fin n, ∑ p ∈ Pairs,
          ((condMaps n p.1 p.2 j).card : ℝ) * (C₀ / δ ^ 4) *
            (a p.1 + a p.2)) =
          ∑ j : Fin n, ∑ p ∈ Pairs,
            ((Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) /
              (((2 * n - 1 : ℕ) : ℝ) * (n : ℝ))) * (C₀ / δ ^ 4) *
              (a p.1 + a p.2) := by
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro p hp
        rw [hcardCond p.1 p.2 j (Finset.mem_filter.1 hp).2]
      _ = ((Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) /
            (((2 * n - 1 : ℕ) : ℝ) * (n : ℝ))) * (C₀ / δ ^ 4) *
          ((n : ℝ) * ∑ p ∈ Pairs, (a p.1 + a p.2)) := by
        calc
          (∑ j : Fin n, ∑ p ∈ Pairs,
              ((Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) /
                (((2 * n - 1 : ℕ) : ℝ) * (n : ℝ))) * (C₀ / δ ^ 4) *
                (a p.1 + a p.2)) =
              ∑ j : Fin n,
                (((Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) /
                  (((2 * n - 1 : ℕ) : ℝ) * (n : ℝ))) * (C₀ / δ ^ 4)) *
                  (∑ p ∈ Pairs, (a p.1 + a p.2)) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [← Finset.mul_sum]
          _ = (((Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) /
                (((2 * n - 1 : ℕ) : ℝ) * (n : ℝ))) * (C₀ / δ ^ 4)) *
              ∑ j : Fin n, (∑ p ∈ Pairs, (a p.1 + a p.2)) := by
            rw [← Finset.mul_sum]
          _ = ((Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) /
                (((2 * n - 1 : ℕ) : ℝ) * (n : ℝ))) * (C₀ / δ ^ 4) *
              ((n : ℝ) * ∑ p ∈ Pairs, (a p.1 + a p.2)) := by
            congr 1
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) /
            (((2 * n - 1 : ℕ) : ℝ) * (n : ℝ))) * (C₀ / δ ^ 4) *
          ((n : ℝ) * (4 * (n : ℝ) * ∑ i ∈ L, a i)) := by
        have hfactor : 0 ≤
            ((Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) /
              (((2 * n - 1 : ℕ) : ℝ) * (n : ℝ))) * (C₀ / δ ^ 4) * (n : ℝ) := by
          positivity
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          (mul_le_mul_of_nonneg_left hpairSum hfactor)
      _ ≤ (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) *
          (4 * C₀ / δ ^ 4) * ∑ i ∈ L, a i := by
        have h2n1 : (n : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) := by
          have h2n : 1 ≤ 2 * n := by omega
          exact_mod_cast (by omega : n ≤ 2 * n - 1)
        have h2n1nat : 0 < 2 * n - 1 := by omega
        have hdenpos : (0 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) * (n : ℝ) := by
          have h2n1real : (0 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) := by
            exact_mod_cast h2n1nat
          positivity
        have hcancel :
            (n : ℝ) * (4 * (n : ℝ)) /
              (((2 * n - 1 : ℕ) : ℝ) * (n : ℝ)) ≤ 4 := by
          rw [div_le_iff₀ hdenpos]
          nlinarith [h2n1, hn0]
        have hnonneg : 0 ≤
            (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) *
              (C₀ / δ ^ 4) * ∑ i ∈ L, a i := by positivity
        have hineq :
            ((Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) /
                (((2 * n - 1 : ℕ) : ℝ) * (n : ℝ))) *
              (C₀ / δ ^ 4) *
              ((n : ℝ) * (4 * (n : ℝ) * ∑ i ∈ L, a i)) ≤
            4 * ((Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) *
              (C₀ / δ ^ 4) * ∑ i ∈ L, a i) := by
          calc
            _ = (((Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) *
                (C₀ / δ ^ 4) * ∑ i ∈ L, a i) *
                ((n : ℝ) * (4 * (n : ℝ)) /
                  (((2 * n - 1 : ℕ) : ℝ) * (n : ℝ)))) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left hcancel hnonneg
            _ = _ := by ring
        calc
          _ ≤ 4 * ((Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) *
              (C₀ / δ ^ 4) * ∑ i ∈ L, a i) := hineq
          _ = (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) *
              (4 * C₀ / δ ^ 4) * ∑ i ∈ L, a i := by ring
  have hPairsCard : (Pairs.card : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
    have hLcard : L.card ≤ 2 * n := by
      simpa using (Finset.card_le_univ L)
    have hfilter : Pairs.card ≤ (L.product L).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hprod : (L.product L).card = L.card * L.card := Finset.card_product _ _
    have hnat : Pairs.card ≤ (2 * n) * (2 * n) := by
      calc
        Pairs.card ≤ (L.product L).card := hfilter
        _ = L.card * L.card := hprod
        _ ≤ (2 * n) * (2 * n) := Nat.mul_le_mul hLcard hLcard
    calc
      (Pairs.card : ℝ) ≤ ((2 * n) * (2 * n) : ℕ) := by exact_mod_cast hnat
      _ = 4 * (n : ℝ) ^ 2 := by norm_num; ring
  let q : ℝ := C₁ / (δ ^ 4 * ((n : ℝ) + 1) ^ 2) * V ^ 2
  have hq : 0 ≤ q := by
    dsimp [q]
    positivity
  have herrSum :
      (∑ j : Fin n, ∑ p ∈ Pairs,
        ((condMaps n p.1 p.2 j).card : ℝ) * q) ≤
        (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) *
          (4 * C₁ / (δ ^ 4 * ((n : ℝ) + 1)) * V ^ 2) := by
    have hden : (0 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) * (n : ℝ) := by
      have h2n1 : 0 < 2 * n - 1 := by omega
      have h2n1real : (0 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) := by
        exact_mod_cast h2n1
      positivity
    have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
      norm_num
    have hratio :
        (n : ℝ) ^ 2 /
            (((2 * n - 1 : ℕ) : ℝ) * ((n : ℝ) + 1) ^ 2) ≤
          1 / ((n : ℝ) + 1) := by
      have hbase : (n : ℝ) ^ 2 ≤
          ((2 * n - 1 : ℕ) : ℝ) * ((n : ℝ) + 1) := by
        have h2n1 : (n : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) := by
          have h2n : 1 ≤ 2 * n := by omega
          exact_mod_cast (by omega : n ≤ 2 * n - 1)
        nlinarith [hn0, h2n1]
      have h2n1nat : 0 < 2 * n - 1 := by omega
      have h2n1real : (0 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) := by
        exact_mod_cast h2n1nat
      have hden' : (0 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) * ((n : ℝ) + 1) ^ 2 := by
        positivity
      calc
        (n : ℝ) ^ 2 /
              (((2 * n - 1 : ℕ) : ℝ) * ((n : ℝ) + 1) ^ 2) ≤
            (((2 * n - 1 : ℕ) : ℝ) * ((n : ℝ) + 1)) /
              (((2 * n - 1 : ℕ) : ℝ) * ((n : ℝ) + 1) ^ 2) :=
          div_le_div_of_nonneg_right hbase hden'.le
        _ = 1 / ((n : ℝ) + 1) := by
          field_simp [ne_of_gt h2n1real]
    calc
      (∑ j : Fin n, ∑ p ∈ Pairs,
          ((condMaps n p.1 p.2 j).card : ℝ) * q) =
          ((Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) /
            (((2 * n - 1 : ℕ) : ℝ) * (n : ℝ))) * q *
            ((n : ℝ) * (Pairs.card : ℝ)) := by
        calc
          (∑ j : Fin n, ∑ p ∈ Pairs,
              ((condMaps n p.1 p.2 j).card : ℝ) * q) =
              ∑ j : Fin n, ∑ p ∈ Pairs,
                ((Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) /
                  (((2 * n - 1 : ℕ) : ℝ) * (n : ℝ))) * q := by
            apply Finset.sum_congr rfl
            intro j hj
            apply Finset.sum_congr rfl
            intro p hp
            rw [hcardCond p.1 p.2 j (Finset.mem_filter.1 hp).2]
          _ = ((Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) /
                (((2 * n - 1 : ℕ) : ℝ) * (n : ℝ))) * q *
              ((n : ℝ) * (Pairs.card : ℝ)) := by
            calc
              (∑ j : Fin n, ∑ p ∈ Pairs,
                  ((Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) /
                    (((2 * n - 1 : ℕ) : ℝ) * (n : ℝ))) * q) =
                  ∑ j : Fin n,
                    (((Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) /
                      (((2 * n - 1 : ℕ) : ℝ) * (n : ℝ))) * q) *
                      (Pairs.card : ℝ) := by
                apply Finset.sum_congr rfl
                intro j hj
                rw [← Finset.mul_sum]
                simp ; ring
              _ = ((Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) /
                    (((2 * n - 1 : ℕ) : ℝ) * (n : ℝ))) * q *
                  ((n : ℝ) * (Pairs.card : ℝ)) := by
                rw [← Finset.mul_sum]
                simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) /
            (((2 * n - 1 : ℕ) : ℝ) * (n : ℝ))) * q *
            ((n : ℝ) * (4 * (n : ℝ) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left
        · exact mul_le_mul_of_nonneg_left hPairsCard hn0.le
        · positivity
      _ = (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) *
          (4 * C₁ / δ ^ 4 * V ^ 2) *
            ((n : ℝ) ^ 2 /
              (((2 * n - 1 : ℕ) : ℝ) * ((n : ℝ) + 1) ^ 2)) := by
        dsimp [q]
        rw [hcast]
        have h2n1real : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
          rw [← hcast]
          exact_mod_cast (show 0 < 2 * n - 1 by omega)
        field_simp [ne_of_gt h2n1real, ne_of_gt hn0,
          show (n : ℝ) + 1 ≠ 0 by positivity, show δ ^ 4 ≠ 0 by positivity]
      _ ≤ (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) *
          (4 * C₁ / δ ^ 4 * V ^ 2) / ((n : ℝ) + 1) := by
        calc
          _ ≤ (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) *
              (4 * C₁ / δ ^ 4 * V ^ 2) * (1 / ((n : ℝ) + 1)) := by
                exact mul_le_mul_of_nonneg_left hratio (by positivity)
          _ = _ := by ring
      _ = (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) *
          (4 * C₁ / (δ ^ 4 * ((n : ℝ) + 1)) * V ^ 2) := by
        field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  have hsumBound : (B.card : ℝ) ≤
      (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) *
          (4 * C₀ / δ ^ 4) * ∑ i ∈ L, a i +
        (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) *
          (4 * C₁ / (δ ^ 4 * ((n : ℝ) + 1)) * V ^ 2) := by
    have hsplit :
        (∑ j : Fin n, ∑ p ∈ Pairs,
          ((condMaps n p.1 p.2 j).card : ℝ) *
            (C₀ / δ ^ 4 * (a p.1 + a p.2) + q)) =
          (∑ j : Fin n, ∑ p ∈ Pairs,
            ((condMaps n p.1 p.2 j).card : ℝ) * (C₀ / δ ^ 4) *
              (a p.1 + a p.2)) +
          (∑ j : Fin n, ∑ p ∈ Pairs,
            ((condMaps n p.1 p.2 j).card : ℝ) * q) := by
      calc
        (∑ j : Fin n, ∑ p ∈ Pairs,
            ((condMaps n p.1 p.2 j).card : ℝ) *
              (C₀ / δ ^ 4 * (a p.1 + a p.2) + q)) =
            ∑ j : Fin n, ∑ p ∈ Pairs,
              (((condMaps n p.1 p.2 j).card : ℝ) *
                (C₀ / δ ^ 4) * (a p.1 + a p.2) +
                ((condMaps n p.1 p.2 j).card : ℝ) * q) := by
          apply Finset.sum_congr rfl
          intro j hj
          apply Finset.sum_congr rfl
          intro p hp
          ring
        _ = (∑ j : Fin n, ∑ p ∈ Pairs,
              ((condMaps n p.1 p.2 j).card : ℝ) * (C₀ / δ ^ 4) *
                (a p.1 + a p.2)) +
            (∑ j : Fin n, ∑ p ∈ Pairs,
              ((condMaps n p.1 p.2 j).card : ℝ) * q) := by
          simp_rw [Finset.sum_add_distrib]
    calc
      (B.card : ℝ) ≤ ∑ j : Fin n, ∑ p ∈ Pairs,
          ((condMaps n p.1 p.2 j).card : ℝ) *
            (C₀ / δ ^ 4 * (a p.1 + a p.2) + q) := by
              change (B.card : ℝ) ≤ ∑ j : Fin n, ∑ p ∈ Pairs,
                ((condMaps n p.1 p.2 j).card : ℝ) *
                  (C₀ / δ ^ 4 * (a p.1 + a p.2) +
                    C₁ / (δ ^ 4 * ((n : ℝ) + 1) ^ 2) * V ^ 2)
              exact hglobalBound
      _ = (∑ j : Fin n, ∑ p ∈ Pairs,
            ((condMaps n p.1 p.2 j).card : ℝ) * (C₀ / δ ^ 4) *
              (a p.1 + a p.2)) +
          (∑ j : Fin n, ∑ p ∈ Pairs,
            ((condMaps n p.1 p.2 j).card : ℝ) * q) := hsplit
      _ ≤ (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) *
            (4 * C₀ / δ ^ 4) * ∑ i ∈ L, a i +
          (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) *
            (4 * C₁ / (δ ^ 4 * ((n : ℝ) + 1)) * V ^ 2) :=
        add_le_add hmainSum herrSum
  rw [div_le_iff₀ hS]
  calc
    ((univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
        ∃ j : Fin n, δ ≤ longCodeInfluence (restrict (truncLowDegree m n K d f) π) j ∧
          ∀ i, π.1 i = j → longCodeLowDegreeInfluence d f i ≤ τ).card : ℝ)
        = (B.card : ℝ) := by rfl
    _ ≤ (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) *
        (4 * C₀ / δ ^ 4) * ∑ i ∈ L, a i +
      (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) *
        (4 * C₁ / (δ ^ 4 * ((n : ℝ) + 1)) * V ^ 2) := hsumBound
    _ = ((4 * C₀) / δ ^ 4 * ∑ i ∈ univ.filter
          (fun i : Fin (2 * n) => longCodeLowDegreeInfluence d f i ≤ τ),
          longCodeInfluence (truncLowDegree m n K d f) i ^ 4 +
        (4 * C₁) / (δ ^ 4 * ((n : ℝ) + 1)) *
          (Probability.avg (fun z => (truncLowDegree m n K d f z) ^ 4)) ^ 2) *
      (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by
        dsimp [L, a, V]
        ring

/-- Specialization to the verified two-to-one fourth-moment range. -/
theorem badFraction_truncLowDegree_le_of_small_degree_or_dimension (m : ℕ) [NeZero m] (hm : 2 ≤ m) (K : ℝ) (hK : 0 < K)
    (d : ℕ) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ n : ℕ, 4 * d ≤ n - 1 → (d ≤ 1 ∨ 2 * (n - 1) ≤ 2 ^ (76 * d)) →
        ∀ δ τ : ℝ, 0 < δ → ∀ f : LongCodeRealFunc m (2 * n),
        ((univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
            ∃ j : Fin n, δ ≤ longCodeInfluence (restrict (truncLowDegree m n K d f) π) j ∧
              ∀ i, π.1 i = j → longCodeLowDegreeInfluence d f i ≤ τ).card : ℝ)
          / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)
        ≤ C / δ ^ 4 * ∑ i ∈ univ.filter (fun i : Fin (2 * n) =>
              longCodeLowDegreeInfluence d f i ≤ τ),
            longCodeInfluence (truncLowDegree m n K d f) i ^ 4
          + C' / (δ ^ 4 * ((n : ℝ) + 1)) *
              (Probability.avg (fun z => (truncLowDegree m n K d f z) ^ 4)) ^ 2 := by
  obtain ⟨C, C', hC, hC', h⟩ := badFraction_truncLowDegree_le_of_fourthMomentBound m hm K hK d
  exact ⟨C, C', hC, hC', fun n hn hsize => h n hn (conditionedFourthMomentBound_of_small_degree_or_dimension hsize)⟩

end

end UniqueGames.RichGames
