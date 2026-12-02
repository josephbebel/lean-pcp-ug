import Slice.FKN.AvoidanceMonotonicity
import Slice.FKN.LargeSetRounding

/-!
# Filmus's large-error good-fibre argument

This file proves the case analysis that follows Lemma 4.12 in Filmus, *Friedgut–Kalai–Naor
theorem for slices of the Boolean cube*. The setting: `2 ≤ k ≤ n/2`, `5k ≤ n`, a Boolean `F` on
the `k`-slice and disjoint sets `S₊`, `S₋` with `|S₋| ≤ |S₊|`, such that
`E[(F T - (|T ∩ S₊| - |T ∩ S₋| + m))²] ≤ γ` with `200000 γ ≤ 1/50000`. The argument conditions
on `T ∩ S₋` (`Slice.FKN.Conditioning`) and applies Lemmas 4.7, 4.8 and 4.10 on the zero fibre
`T ∩ S₋ = ∅`.

* Case 1, `|S₊| ≤ (n - |S₋|)/2` (`filmus_caseOne_or_approximation`): either `F` or `1 - F` is
  within mean-square distance `1351362 γ` of the indicator that `T` meets a set `S` with
  `|S| ≤ max 1 (√(79139840 γ) / (k/n))`. The constant `μ ∈ {0, 1}` to which `m` rounds splits
  this into Case 1(a), `μ = 0`, and Case 1(b), `μ = 1`.
* Case 2, `|S₊| > (n - |S₋|)/2` (`filmus_caseTwo_or_approximation`): `S₊` is replaced by its
  complement outside `S₋` (`Slice.FKN.LargeSetRounding`), and the same conclusion holds with
  constant `203280 γ`.
-/

noncomputable section

open scoped BigOperators

namespace Slice.FKN

/-- `Pr[|T ∩ B| = 0]` equals the probability of the fibre `T ∩ B = ∅`. -/
theorem hypergeomMass_zero_eq_fixedIntersectionFiber_empty_weight
    {n k : ℕ} (B : Finset (Fin n)) :
    hypergeomMass (k := k) B 0 =
      ((sliceFixedIntersectionFiber (k := k) B ∅).card : ℝ) / Nat.choose n k := by
  classical
  unfold hypergeomMass Probability.avg sliceFixedIntersectionFiber
  rw [Slice.card]
  have hfilter :
      (Finset.univ.filter (fun T : Slice n k => (T.val ∩ B).card = 0)) =
        Finset.univ.filter (fun T : Slice n k => T.val ∩ B = ∅) := by
    ext T
    simp [Finset.card_eq_zero]
  rw [← hfilter]
  simp

/-- If `g ≥ 0`, `E[g] ≤ γ` and `Pr[|T ∩ B| = 0] ≥ 1/820`, then the average of `g` over the fibre
`T ∩ B = ∅` is at most `820 γ`. -/
theorem filmus_zeroFiber_error_le
    {n k : ℕ} (B : Finset (Fin n)) (g : Slice n k → ℝ) (γ : ℝ)
    (hg : ∀ T, 0 ≤ g T)
    (hzero : (1 / 820 : ℝ) ≤ hypergeomMass (k := k) B 0)
    (havg : Probability.avg g ≤ γ) :
    Probability.avgOn (sliceFixedIntersectionFiber (k := k) B ∅) g ≤ 820 * γ := by
  classical
  let fiber := fun W : Finset (Fin n) => sliceFixedIntersectionFiber (k := k) B W
  let weight := fun W : Finset (Fin n) => ((fiber W).card : ℝ) / Nat.choose n k
  let error := fun W : Finset (Fin n) => Probability.avgOn (fiber W) g
  have herrorNonneg (W : Finset (Fin n)) : 0 ≤ error W := by
    exact Probability.avgOn_nonneg_of_nonneg _ _ (fun T _ => hg T)
  have htermNonneg (W : Finset (Fin n)) (hW : W ∈ B.powerset) :
      0 ≤ weight W * error W := by
    exact mul_nonneg (by dsimp [weight]; positivity) (herrorNonneg W)
  have htermLe : weight ∅ * error ∅ ≤
      ∑ W ∈ B.powerset, weight W * error W := by
    exact Finset.single_le_sum htermNonneg (by simp)
  have htotal : Probability.avg g = ∑ W ∈ B.powerset, weight W * error W := by
    simpa only [fiber, weight, error] using
      avg_eq_sum_weighted_avgOn_fixedIntersectionFibers B g
  have hweighted : weight ∅ * error ∅ ≤ γ := by
    exact htermLe.trans (htotal.symm.trans_le havg)
  have hmass : hypergeomMass (k := k) B 0 = weight ∅ := by
    dsimp only [weight, fiber]
    exact hypergeomMass_zero_eq_fixedIntersectionFiber_empty_weight B
  have hweight : (1 / 820 : ℝ) ≤ weight ∅ := by
    rw [← hmass]
    exact hzero
  have hlower : (1 / 820 : ℝ) * error ∅ ≤ weight ∅ * error ∅ := by
    exact mul_le_mul_of_nonneg_right hweight (herrorNonneg ∅)
  dsimp only [error, fiber] at hweighted hlower ⊢
  nlinarith

/-- `Pr[|T ∩ B| = q]` is the sum, over `W ⊆ B` with `|W| = q`, of the probabilities of the fibres
`T ∩ B = W`. -/
theorem hypergeomMass_eq_sum_fixedIntersectionFiber_weights
    {n k q : ℕ} (B : Finset (Fin n)) :
    hypergeomMass (k := k) B q =
      ∑ W ∈ B.powerset,
        ((sliceFixedIntersectionFiber (k := k) B W).card : ℝ) /
            Nat.choose n k *
          (if W.card = q then 1 else 0) := by
  classical
  unfold hypergeomMass
  rw [avg_eq_sum_weighted_avgOn_fixedIntersectionFibers B]
  apply Finset.sum_congr rfl
  intro W _
  let fiber := sliceFixedIntersectionFiber (k := k) B W
  have hcount (T : Slice n k) (hT : T ∈ fiber) : (T.val ∩ B).card = W.card := by
    have hinter : T.val ∩ B = W := (Finset.mem_filter.mp hT).2
    rw [hinter]
  by_cases hq : W.card = q
  · rw [ite_eq_left hq]
    by_cases hfiber : fiber.card = 0
    · simp [fiber, hfiber]
    · have havg : Probability.avgOn fiber (fun T =>
          if (T.val ∩ B).card = q then 1 else 0) = 1 := by
        unfold Probability.avgOn
        simp only [hfiber, ↓reduceDIte]
        have hfun : ∀ T ∈ fiber,
            (if (T.val ∩ B).card = q then (1 : ℝ) else 0) = 1 := by
          intro T hT
          rw [ite_eq_left]
          exact (hcount T hT).trans hq
        rw [Finset.sum_congr rfl hfun]
        simp [hfiber]
      change ((fiber.card : ℝ) / Nat.choose n k) * _ = _
      rw [havg]
  · rw [ite_eq_right hq]
    have havg : Probability.avgOn fiber (fun T =>
        if (T.val ∩ B).card = q then 1 else 0) = 0 := by
      unfold Probability.avgOn
      split_ifs with hfiber
      · rfl
      · have hfun : ∀ T ∈ fiber,
            (if (T.val ∩ B).card = q then (1 : ℝ) else 0) = 0 := by
          intro T hT
          rw [ite_eq_right]
          exact fun heq => hq ((hcount T hT).symm.trans heq)
        rw [Finset.sum_congr rfl hfun]
        simp
    change ((fiber.card : ℝ) / Nat.choose n k) * _ = _
    rw [havg]

/-- `Pr[|T ∩ B| ∈ {q, q + 1}]` is the sum, over `W ⊆ B` with `|W| ∈ {q, q + 1}`, of the
probabilities of the fibres `T ∩ B = W`. -/
theorem hypergeomIntPairMass_eq_sum_fixedIntersectionFiber_weights
    {n k : ℕ} (B : Finset (Fin n)) (q : ℤ) :
    hypergeomIntPairMass (k := k) B q =
      ∑ W ∈ B.powerset,
        ((sliceFixedIntersectionFiber (k := k) B W).card : ℝ) /
            Nat.choose n k *
          (if (W.card : ℤ) = q ∨ (W.card : ℤ) = q + 1 then 1 else 0) := by
  classical
  unfold hypergeomIntPairMass
  rw [avg_eq_sum_weighted_avgOn_fixedIntersectionFibers B]
  apply Finset.sum_congr rfl
  intro W _
  let fiber := sliceFixedIntersectionFiber (k := k) B W
  have hcount (T : Slice n k) (hT : T ∈ fiber) : (T.val ∩ B).card = W.card := by
    have hinter : T.val ∩ B = W := (Finset.mem_filter.mp hT).2
    rw [hinter]
  by_cases hpair : (W.card : ℤ) = q ∨ (W.card : ℤ) = q + 1
  · rw [ite_eq_left hpair]
    by_cases hfiber : fiber.card = 0
    · simp [fiber, hfiber]
    · have havg : Probability.avgOn fiber (fun T =>
          if ((T.val ∩ B).card : ℤ) = q ∨
              ((T.val ∩ B).card : ℤ) = q + 1 then 1 else 0) = 1 := by
        unfold Probability.avgOn
        simp only [hfiber, ↓reduceDIte]
        have hfun : ∀ T ∈ fiber,
            (if ((T.val ∩ B).card : ℤ) = q ∨
                ((T.val ∩ B).card : ℤ) = q + 1 then (1 : ℝ) else 0) = 1 := by
          intro T hT
          rw [ite_eq_left]
          simpa only [hcount T hT] using hpair
        rw [Finset.sum_congr rfl hfun]
        simp [hfiber]
      change ((fiber.card : ℝ) / Nat.choose n k) * _ = _
      rw [havg]
  · rw [ite_eq_right hpair]
    have havg : Probability.avgOn fiber (fun T =>
        if ((T.val ∩ B).card : ℤ) = q ∨
            ((T.val ∩ B).card : ℤ) = q + 1 then 1 else 0) = 0 := by
      unfold Probability.avgOn
      split_ifs with hfiber
      · rfl
      · have hfun : ∀ T ∈ fiber,
            (if ((T.val ∩ B).card : ℤ) = q ∨
                ((T.val ∩ B).card : ℤ) = q + 1 then (1 : ℝ) else 0) = 0 := by
          intro T hT
          rw [ite_eq_right]
          simpa only [hcount T hT] using hpair
        rw [Finset.sum_congr rfl hfun]
        simp
    change ((fiber.card : ℝ) / Nat.choose n k) * _ = _
    rw [havg]

/-- Case 1, good-fibre selection. Under the setting of the module docstring with
`|S₊| ≤ (n - |S₋|)/2`, the count `|T ∩ S₋|` lies in `{round m - 1, round m}` with probability at
least `1 - 200000 γ`; consequently (Lemma 4.7) `Pr[|T ∩ S₋| = 0] ≥ 1/820` and
`|S₋| ≤ (3/2)/(k/n)`. -/
theorem filmus_caseOne_goodFiber_concentration
    {n k : ℕ} (hkPos : 0 < k) (hkHalf : k ≤ n / 2) (hkFifth : 5 * k ≤ n)
    (Splus Sminus : Finset (Fin n)) (hdisjoint : Disjoint Splus Sminus)
    (hminusLe : Sminus.card ≤ Splus.card)
    (hplusHalf : Splus.card ≤ (n - Sminus.card) / 2)
    (F : Slice n k → ℝ) (hF : ∀ T, F T = 0 ∨ F T = 1) (m γ : ℝ)
    (hsmall : 200000 * γ ≤ 1 / 50000)
    (happrox : Probability.avg (fun T => (F T -
      (((T.val ∩ Splus).card : ℝ) - ((T.val ∩ Sminus).card : ℝ) + m)) ^ 2) ≤ γ) :
    1 - 200000 * γ ≤ hypergeomIntPairMass (k := k) Sminus (round m - 1) ∧
      (1 / 820 : ℝ) ≤ hypergeomMass (k := k) Sminus 0 ∧
      (Sminus.card : ℝ) ≤ (3 / 2 : ℝ) / ((k : ℝ) / (n : ℝ)) := by
  classical
  have hkn : k ≤ n := hkHalf.trans (Nat.div_le_self n 2)
  let : Nonempty (Slice n k) := Fintype.card_pos_iff.mp (by
    rw [Slice.card]
    exact Nat.choose_pos hkn)
  have hnPos : 0 < n := hkPos.trans_le hkn
  have hminusHalf : Sminus.card ≤ n / 2 := by
    have hunionCard : (Splus ∪ Sminus).card = Splus.card + Sminus.card := by
      rw [Finset.card_union_of_disjoint hdisjoint]
    have hunionLe : (Splus ∪ Sminus).card ≤ n := by
      simpa using Finset.card_le_univ (Splus ∪ Sminus)
    omega
  have hkCondition : k ≤ (n - Sminus.card) / 2 := by
    omega
  let weight : Finset (Fin n) → ℝ := fun W =>
    ((sliceFixedIntersectionFiber (k := k) Sminus W).card : ℝ) / Nat.choose n k
  let fiberError : Finset (Fin n) → ℝ := fun W =>
    Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus W) (fun T =>
      (F T - (((T.val ∩ Splus).card : ℝ) -
        ((T.val ∩ Sminus).card : ℝ) + m)) ^ 2)
  let pairGood : Finset (Fin n) → Prop := fun W =>
    (W.card : ℤ) = round m - 1 ∨ (W.card : ℤ) = round m
  have hweightNonneg (W : Finset (Fin n)) : 0 ≤ weight W := by
    dsimp [weight]
    positivity
  have hfiberErrorNonneg (W : Finset (Fin n)) : 0 ≤ fiberError W := by
    dsimp [fiberError]
    exact Probability.avgOn_nonneg_of_nonneg _ _ (fun T _ => sq_nonneg _)
  have hbadWeighted (W : Finset (Fin n)) (hW : W ∈ Sminus.powerset) :
      (1 / 200000 : ℝ) * weight W * (if pairGood W then 0 else 1) ≤
        weight W * fiberError W := by
    by_cases hgood : pairGood W
    · rw [ite_eq_left hgood]
      simpa using mul_nonneg (hweightNonneg W) (hfiberErrorNonneg W)
    · rw [ite_eq_right hgood]
      by_cases hfiberZero :
          (sliceFixedIntersectionFiber (k := k) Sminus W).card = 0
      · have hweightZero : weight W = 0 := by simp [weight, hfiberZero]
        rw [hweightZero]
        simp
      · have hfiberNonempty :
            (sliceFixedIntersectionFiber (k := k) Sminus W).Nonempty :=
          Finset.card_pos.mp (Nat.pos_of_ne_zero hfiberZero)
        obtain ⟨T, hT⟩ := hfiberNonempty
        have hWSminus : W ⊆ Sminus := Finset.mem_powerset.mp hW
        have hTW : T.val ∩ Sminus = W := (Finset.mem_filter.mp hT).2
        have hWk : W.card ≤ k := by
          have hinterSubset : T.val ∩ Sminus ⊆ T.val := Finset.inter_subset_left
          have hcardLe := Finset.card_le_card hinterSubset
          rw [hTW, T.property] at hcardLe
          exact hcardLe
        have hkFiber : k - W.card ≤ (n - Sminus.card) / 2 :=
          (Nat.sub_le k W.card).trans hkCondition
        by_contra hle
        have herrorSmall : fiberError W ≤ 1 / 200000 := by
          have hweightPos : 0 < weight W := by
            dsimp [weight]
            exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero hfiberZero)
              (by exact_mod_cast (Nat.choose_pos hkn))
          nlinarith
        have hconditionalApprox :
            Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus W) (fun T =>
              (F T - ((T.val ∩ Splus).card : ℝ) -
                (m - (W.card : ℝ))) ^ 2) ≤ 1 / 200000 := by
          calc
            _ = fiberError W := by
              dsimp [fiberError]
              unfold Probability.avgOn
              split_ifs with hfiber
              · rfl
              · congr 1
                apply Finset.sum_congr rfl
                intro U hU
                have hUW : U.val ∩ Sminus = W := (Finset.mem_filter.mp hU).2
                rw [hUW]
                ring
            _ ≤ _ := herrorSmall
        obtain ⟨μ, hμ, _hrounded, hcenter⟩ :=
          filmus_fixedIntersection_round_center Sminus W Splus hWSminus hWk
            hdisjoint.symm hkFiber hplusHalf F hF (m - (W.card : ℝ))
            (1 / 200000) le_rfl hconditionalApprox
        let z : ℤ := (W.card : ℤ) + μ
        have hzSq : (m - (z : ℝ)) ^ 2 ≤ 820 * (1 / 200000 : ℝ) := by
          convert hcenter using 1 ; simp [z] ; ring
        have hzRound := int_eq_round_of_sub_sq_le_820_div_200000 m z hzSq
        apply hgood
        rcases hμ with rfl | rfl
        · right
          simpa [z] using hzRound
        · left
          dsimp [z] at hzRound
          omega
  have hsumBad := Finset.sum_le_sum hbadWeighted
  have hglobal :
      Probability.avg (fun T => (F T -
        (((T.val ∩ Splus).card : ℝ) - ((T.val ∩ Sminus).card : ℝ) + m)) ^ 2) =
        ∑ W ∈ Sminus.powerset, weight W * fiberError W := by
    simpa only [weight, fiberError] using
      avg_eq_sum_weighted_avgOn_fixedIntersectionFibers Sminus (fun T =>
        (F T - (((T.val ∩ Splus).card : ℝ) -
          ((T.val ∩ Sminus).card : ℝ) + m)) ^ 2)
  have hcardSum :
      ∑ W ∈ Sminus.powerset,
          ((sliceFixedIntersectionFiber (k := k) Sminus W).card : ℝ) =
        Nat.choose n k := by
    have hsum := sum_slice_eq_sum_fixedIntersectionFibers Sminus
      (fun _ : Slice n k => (1 : ℝ))
    simpa [Slice.card] using hsum.symm
  have hweights : ∑ W ∈ Sminus.powerset, weight W = 1 := by
    dsimp [weight]
    rw [← Finset.sum_div]
    rw [hcardSum]
    have hchooseNe : (Nat.choose n k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hkn).ne'
    exact div_self hchooseNe
  have hpairMass :=
    hypergeomIntPairMass_eq_sum_fixedIntersectionFiber_weights
      (k := k) Sminus (round m - 1)
  have hgoodMass :
      ∑ W ∈ Sminus.powerset, weight W * (if pairGood W then 1 else 0) =
        hypergeomIntPairMass (k := k) Sminus (round m - 1) := by
    rw [hpairMass]
    apply Finset.sum_congr rfl
    intro W _
    dsimp [weight, pairGood]
    have hpairEq :
        ((W.card : ℤ) = round m - 1 ∨ (W.card : ℤ) = round m) ↔
          ((W.card : ℤ) = round m - 1 ∨
            (W.card : ℤ) = (round m - 1) + 1) := by omega
    rw [if_congr hpairEq rfl rfl]
  have hbadMass :
      ∑ W ∈ Sminus.powerset, weight W * (if pairGood W then 0 else 1) =
        1 - hypergeomIntPairMass (k := k) Sminus (round m - 1) := by
    calc
      _ = ∑ W ∈ Sminus.powerset,
          (weight W - weight W * (if pairGood W then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro W _
        by_cases hpair : pairGood W <;> simp [hpair]
      _ = (∑ W ∈ Sminus.powerset, weight W) -
          ∑ W ∈ Sminus.powerset,
            weight W * (if pairGood W then 1 else 0) := by
        rw [Finset.sum_sub_distrib]
      _ = _ := by rw [hweights, hgoodMass]
  have hbadBound :
      (1 / 200000 : ℝ) *
          (1 - hypergeomIntPairMass (k := k) Sminus (round m - 1)) ≤ γ := by
    calc
      _ = ∑ W ∈ Sminus.powerset,
          (1 / 200000 : ℝ) * weight W * (if pairGood W then 0 else 1) := by
        rw [← hbadMass, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro W _
        ring
      _ ≤ ∑ W ∈ Sminus.powerset, weight W * fiberError W := hsumBad
      _ = Probability.avg (fun T => (F T -
          (((T.val ∩ Splus).card : ℝ) -
            ((T.val ∩ Sminus).card : ℝ) + m)) ^ 2) := hglobal.symm
      _ ≤ γ := happrox
  have hconcentration :
      1 - 200000 * γ ≤ hypergeomIntPairMass (k := k) Sminus (round m - 1) := by
    nlinarith
  have hpaperConcentration :
      1 - (1 / 50000 : ℝ) ≤
        hypergeomIntPairMass (k := k) Sminus (round m - 1) := by
    linarith
  obtain ⟨hzero, hminusCard⟩ :=
    filmus_hypergeom_two_point_int Sminus hkPos hkHalf hminusHalf
      (round m - 1) hpaperConcentration
  exact ⟨hconcentration, hzero, hminusCard⟩

/-- Case 1 on the zero fibre. If moreover `k ≤ (n - |S₋|)/2` and `Pr[|T ∩ S₋| = 0] ≥ 1/820`,
then there is `μ ∈ {0, 1}` such that on the fibre `T ∩ S₋ = ∅` the mean of
`(F T - |T ∩ S₊| - μ)²` is at most `3280 γ`, `(m - μ)² ≤ 672400 γ`, and
`|S₊| ≤ (3/2)/(k/(n - |S₋|))`. The proof conditions on the zero fibre
(`filmus_zeroFiber_error_le`) and applies Lemma 4.8 there. -/
theorem filmus_caseOne_zeroFiber_rounding
    {n k : ℕ} (hkPos : 0 < k)
    (Splus Sminus : Finset (Fin n)) (hdisjoint : Disjoint Splus Sminus)
    (hkCondition : k ≤ (n - Sminus.card) / 2)
    (hplusHalf : Splus.card ≤ (n - Sminus.card) / 2)
    (F : Slice n k → ℝ) (hF : ∀ T, F T = 0 ∨ F T = 1) (m γ : ℝ)
    (hsmall : 200000 * γ ≤ 1 / 50000)
    (hzero : (1 / 820 : ℝ) ≤ hypergeomMass (k := k) Sminus 0)
    (happrox : Probability.avg (fun T => (F T -
      (((T.val ∩ Splus).card : ℝ) - ((T.val ∩ Sminus).card : ℝ) + m)) ^ 2) ≤ γ) :
    ∃ μ : ℤ, (μ = 0 ∨ μ = 1) ∧
      Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus ∅) (fun T =>
        (F T - ((T.val ∩ Splus).card : ℝ) - (μ : ℝ)) ^ 2) ≤ 3280 * γ ∧
      (m - (μ : ℝ)) ^ 2 ≤ 672400 * γ ∧
      (Splus.card : ℝ) ≤
        (3 / 2 : ℝ) / ((k : ℝ) / ((n - Sminus.card : ℕ) : ℝ)) := by
  classical
  let globalError : Slice n k → ℝ := fun T =>
    (F T - (((T.val ∩ Splus).card : ℝ) -
      ((T.val ∩ Sminus).card : ℝ) + m)) ^ 2
  have hzeroError :
      Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus ∅) globalError ≤
        820 * γ := by
    exact filmus_zeroFiber_error_le Sminus globalError γ
      (fun T => sq_nonneg _) hzero happrox
  have hconditional :
      Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus ∅) (fun T =>
        (F T - ((T.val ∩ Splus).card : ℝ) - m) ^ 2) ≤ 820 * γ := by
    calc
      _ = Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus ∅)
          globalError := by
        unfold Probability.avgOn
        split_ifs with hfiber
        · rfl
        · congr 1
          apply Finset.sum_congr rfl
          intro T hT
          have hTminus : T.val ∩ Sminus = ∅ := (Finset.mem_filter.mp hT).2
          simp only [globalError, hTminus, Finset.card_empty, Nat.cast_zero]
          ring
      _ ≤ _ := hzeroError
  have hconditionalSmall : 820 * γ ≤ (1 / 200000 : ℝ) := by
    nlinarith
  obtain ⟨μ, hμ, hrounded, hcenter, hcard⟩ :=
    filmus_fixedIntersection_hypergeom_round_constant Sminus ∅ Splus
      (by simp) (by simp) hdisjoint.symm (by simpa using hkPos)
      (by simpa using hkCondition) hplusHalf F hF m (820 * γ)
      hconditionalSmall hconditional
  refine ⟨μ, hμ, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · simpa using hcard

/-- Case 1, bound on the support. If on the fibre `T ∩ S₋ = ∅` the mean of
`(F T - |T ∩ S₊| - μ)²` is at most `3280 γ` for some `μ ∈ {0, 1}`, and
`|S₊| ≤ (3/2)/p` with `p = k/(n - |S₋|)`, then `|S₊| ≤ max 1 (√(79139840 γ)/p)`. The error
controls the probability of two hits, which Lemma 4.10 bounds below by `(p|S₊|)²/24128`. -/
theorem filmus_caseOne_zeroFiber_support
    {n k : ℕ} (hkTwo : 2 ≤ k)
    (Splus Sminus : Finset (Fin n)) (hdisjoint : Disjoint Splus Sminus)
    (hkCondition : k ≤ (n - Sminus.card) / 2)
    (hplusHalf : Splus.card ≤ (n - Sminus.card) / 2)
    (F : Slice n k → ℝ) (hF : ∀ T, F T = 0 ∨ F T = 1)
    (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (γ : ℝ)
    (hrounded :
      Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus ∅) (fun T =>
        (F T - ((T.val ∩ Splus).card : ℝ) - (μ : ℝ)) ^ 2) ≤ 3280 * γ)
    (hcard : (Splus.card : ℝ) ≤
      (3 / 2 : ℝ) / ((k : ℝ) / ((n - Sminus.card : ℕ) : ℝ))) :
    (Splus.card : ℝ) ≤ max 1
      (Real.sqrt (79139840 * γ) /
        ((k : ℝ) / ((n - Sminus.card : ℕ) : ℝ))) := by
  classical
  by_cases hplusTwo : 2 ≤ Splus.card
  · have htailPoint (T : Slice n k)
        (hT : T ∈ sliceFixedIntersectionFiber (k := k) Sminus ∅) :
        (if 2 ≤ (T.val ∩ Splus).card then (1 : ℝ) else 0) ≤
          (F T - ((T.val ∩ Splus).card : ℝ) - (μ : ℝ)) ^ 2 := by
      by_cases htail : 2 ≤ (T.val ∩ Splus).card
      · rw [ite_eq_left htail]
        have hcast : (2 : ℝ) ≤ ((T.val ∩ Splus).card : ℝ) := by
          exact_mod_cast htail
        rcases hF T with hFT | hFT
        · rcases hμ with rfl | rfl
          · rw [hFT]
            simp only [Int.cast_zero, sub_zero, zero_sub]
            ring_nf
            nlinarith [sq_nonneg (((T.val ∩ Splus).card : ℝ) - 1)]
          · rw [hFT]
            simp only [Int.cast_one, zero_sub]
            ring_nf
            nlinarith [sq_nonneg (((T.val ∩ Splus).card : ℝ) - 1)]
        · rcases hμ with rfl | rfl
          · rw [hFT]
            simp only [Int.cast_zero, sub_zero]
            ring_nf
            nlinarith [sq_nonneg (((T.val ∩ Splus).card : ℝ) - 2)]
          · rw [hFT]
            simp only [Int.cast_one]
            ring_nf
            nlinarith [sq_nonneg (((T.val ∩ Splus).card : ℝ) - 1)]
      · rw [ite_eq_right htail]
        exact sq_nonneg _
    have htailUpper :
        fixedIntersectionHypergeomAtLeastTwoMass (k := k) Sminus ∅ Splus ≤
          Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus ∅) (fun T =>
            (F T - ((T.val ∩ Splus).card : ℝ) - (μ : ℝ)) ^ 2) := by
      unfold fixedIntersectionHypergeomAtLeastTwoMass Probability.avgOn
      split_ifs with hfiber
      · rfl
      · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact Finset.sum_le_sum htailPoint
    have htailGamma :
        fixedIntersectionHypergeomAtLeastTwoMass (k := k) Sminus ∅ Splus ≤
          3280 * γ := htailUpper.trans hrounded
    have htailLower :=
      filmus_fixedIntersection_hypergeom_atLeastTwo_lower Sminus ∅ Splus
        (by simp) (by simp) hdisjoint.symm (by simpa using hkTwo)
        (by simpa using hkCondition) hplusTwo hplusHalf (by simpa using hcard)
    have htailCleared :
        (((k : ℝ) / ((n - Sminus.card : ℕ) : ℝ) *
          (Splus.card : ℝ)) ^ 2) ≤
            24128 * fixedIntersectionHypergeomAtLeastTwoMass
              (k := k) Sminus ∅ Splus := by
      simpa [mul_comm] using
        (div_le_iff₀ (by norm_num : (0 : ℝ) < 24128)).mp htailLower
    have hsq :
        (((k : ℝ) / ((n - Sminus.card : ℕ) : ℝ) *
          (Splus.card : ℝ)) ^ 2) ≤ 79139840 * γ := by
      nlinarith
    have hsqrt :
        (k : ℝ) / ((n - Sminus.card : ℕ) : ℝ) * (Splus.card : ℝ) ≤
          Real.sqrt (79139840 * γ) := Real.le_sqrt_of_sq_le hsq
    have hgroundPos : 0 < n - Sminus.card := by omega
    have hp : 0 < (k : ℝ) / ((n - Sminus.card : ℕ) : ℝ) := by
      positivity
    apply le_trans ?_ (le_max_right _ _)
    exact (le_div_iff₀ hp).2 (by simpa [mul_comm] using hsqrt)
  · apply le_trans ?_ (le_max_left _ _)
    exact_mod_cast (show Splus.card ≤ 1 by omega)

/-- If `0 ≤ g ≤ 1`, the average of `g` over the fibre `T ∩ B = ∅` is at most `a ≥ 0`, and that
fibre has probability at least `1 - δ`, then `E[g] ≤ a + δ`. -/
theorem filmus_avg_le_conditional_zero_add_badMass
    {n k : ℕ} (hkn : k ≤ n) (B : Finset (Fin n)) (g : Slice n k → ℝ)
    (a δ : ℝ) (ha : 0 ≤ a) (hg : ∀ T, 0 ≤ g T ∧ g T ≤ 1)
    (hfiber : Probability.avgOn (sliceFixedIntersectionFiber (k := k) B ∅) g ≤ a)
    (hmass : 1 - δ ≤ hypergeomMass (k := k) B 0) :
    Probability.avg g ≤ a + δ := by
  classical
  let fiber := fun W : Finset (Fin n) => sliceFixedIntersectionFiber (k := k) B W
  let weight := fun W : Finset (Fin n) => ((fiber W).card : ℝ) / Nat.choose n k
  let error := fun W : Finset (Fin n) => Probability.avgOn (fiber W) g
  have hweightNonneg (W : Finset (Fin n)) : 0 ≤ weight W := by
    dsimp [weight]
    positivity
  have herrorLeOne (W : Finset (Fin n)) : error W ≤ 1 := by
    dsimp [error]
    unfold Probability.avgOn
    split_ifs with hfiberZero
    · norm_num
    · have hcardPos : (0 : ℝ) < (fiber W).card := by
        exact_mod_cast Nat.pos_of_ne_zero hfiberZero
      apply (div_le_iff₀ hcardPos).2
      calc
        ∑ T ∈ fiber W, g T ≤ ∑ T ∈ fiber W, (1 : ℝ) := by
          exact Finset.sum_le_sum (fun T _ => (hg T).2)
        _ = ((fiber W).card : ℝ) := by simp
        _ = 1 * ((fiber W).card : ℝ) := by ring
  have htermBound (W : Finset (Fin n)) (hW : W ∈ B.powerset) :
      weight W * error W ≤ weight W * (if W = ∅ then a else 1) := by
    apply mul_le_mul_of_nonneg_left _ (hweightNonneg W)
    by_cases hWZero : W = ∅
    · subst W
      rw [ite_eq_left rfl]
      exact hfiber
    · rw [ite_eq_right hWZero]
      exact herrorLeOne W
  have htotal : Probability.avg g = ∑ W ∈ B.powerset, weight W * error W := by
    simpa only [fiber, weight, error] using
      avg_eq_sum_weighted_avgOn_fixedIntersectionFibers B g
  have hcardSum :
      ∑ W ∈ B.powerset, ((fiber W).card : ℝ) = Nat.choose n k := by
    have hsum := sum_slice_eq_sum_fixedIntersectionFibers B
      (fun _ : Slice n k => (1 : ℝ))
    simpa [fiber, Slice.card] using hsum.symm
  have hweights : ∑ W ∈ B.powerset, weight W = 1 := by
    dsimp [weight]
    rw [← Finset.sum_div, hcardSum]
    have hchooseNe : (Nat.choose n k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hkn).ne'
    exact div_self hchooseNe
  have hempty : (∅ : Finset (Fin n)) ∈ B.powerset := by simp
  have heraseWeights :
      ∑ W ∈ B.powerset.erase ∅, weight W = 1 - weight ∅ := by
    have hsplit := Finset.sum_erase_add B.powerset weight hempty
    rw [hweights] at hsplit
    linarith
  have htargetSum :
      ∑ W ∈ B.powerset, weight W * (if W = ∅ then a else 1) =
        weight ∅ * a + (1 - weight ∅) := by
    rw [← Finset.sum_erase_add B.powerset
      (fun W => weight W * (if W = ∅ then a else 1)) hempty]
    rw [ite_eq_left rfl, add_comm]
    congr 1
    calc
      ∑ W ∈ B.powerset.erase ∅, weight W * (if W = ∅ then a else 1) =
          ∑ W ∈ B.powerset.erase ∅, weight W := by
        apply Finset.sum_congr rfl
        intro W hW
        rw [ite_eq_right (Finset.ne_of_mem_erase hW)]
        ring
      _ = _ := heraseWeights
  have hmassWeight : hypergeomMass (k := k) B 0 = weight ∅ := by
    dsimp only [weight, fiber]
    exact hypergeomMass_zero_eq_fixedIntersectionFiber_empty_weight B
  have hweightLower : 1 - δ ≤ weight ∅ := by
    rw [← hmassWeight]
    exact hmass
  have hweightLeOne : weight ∅ ≤ 1 := by
    calc
      weight ∅ ≤ ∑ W ∈ B.powerset, weight W :=
        Finset.single_le_sum (fun W _ => hweightNonneg W) hempty
      _ = 1 := hweights
  calc
    Probability.avg g = ∑ W ∈ B.powerset, weight W * error W := htotal
    _ ≤ ∑ W ∈ B.powerset,
        weight W * (if W = ∅ then a else 1) := Finset.sum_le_sum htermBound
    _ = weight ∅ * a + (1 - weight ∅) := htargetSum
    _ ≤ a + δ := by
      have hmul := mul_le_mul_of_nonneg_right hweightLeOne ha
      linarith

/-- Case 1(a), `μ = 0`. If `|T ∩ S₋| ∈ {round m - 1, round m}` with probability at least
`1 - 200000 γ`, `m² ≤ 672400 γ`, and on the fibre `T ∩ S₋ = ∅` the mean of `(F T - |T ∩ S₊|)²` is
at most `3280 γ`, then `F` is within mean-square distance `203280 γ` of the indicator that `T`
meets `S₊`. Here `round m = 0`, so `|T ∩ S₋| = 0` outside an event of probability
`200000 γ`. -/
theorem filmus_caseOne_muZero_global_or
    {n k : ℕ} (hkn : k ≤ n) (Splus Sminus : Finset (Fin n))
    (F : Slice n k → ℝ) (hF : ∀ T, F T = 0 ∨ F T = 1)
    (m γ : ℝ) (hγ : 0 ≤ γ) (hsmall : 200000 * γ ≤ 1 / 50000)
    (hconcentration :
      1 - 200000 * γ ≤ hypergeomIntPairMass (k := k) Sminus (round m - 1))
    (hcenter : m ^ 2 ≤ 672400 * γ)
    (hrounded :
      Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus ∅) (fun T =>
        (F T - ((T.val ∩ Splus).card : ℝ)) ^ 2) ≤ 3280 * γ) :
    Probability.avg (fun T => (F T - sliceOrIndicator Splus T) ^ 2) ≤ 203280 * γ := by
  classical
  have hcenterRound : (m - ((0 : ℤ) : ℝ)) ^ 2 ≤ 820 * (1 / 200000 : ℝ) := by
    nlinarith
  have hround : round m = 0 :=
    (int_eq_round_of_sub_sq_le_820_div_200000 m 0 hcenterRound).symm
  have hpair :
      hypergeomIntPairMass (k := k) Sminus (-1) =
        hypergeomMass (k := k) Sminus 0 := by
    unfold hypergeomIntPairMass hypergeomMass
    apply congrArg Probability.avg
    funext T
    simp
  have hzeroConcentration :
      1 - 200000 * γ ≤ hypergeomMass (k := k) Sminus 0 := by
    rw [hround] at hconcentration
    norm_num at hconcentration
    rw [hpair] at hconcentration
    linarith
  have horPoint (T : Slice n k) :
      (F T - sliceOrIndicator Splus T) ^ 2 ≤
        (F T - ((T.val ∩ Splus).card : ℝ)) ^ 2 := by
    rcases hF T with hFT | hFT
    · rw [hFT]
      by_cases hzero : (T.val ∩ Splus).card = 0
      · simp [sliceOrIndicator, hzero]
      · have hcardOne : 1 ≤ (T.val ∩ Splus).card := by omega
        rw [sliceOrIndicator, ite_eq_left hcardOne]
        have hcast : (1 : ℝ) ≤ ((T.val ∩ Splus).card : ℝ) := by
          exact_mod_cast hcardOne
        nlinarith [sq_nonneg (((T.val ∩ Splus).card : ℝ) - 1)]
    · rw [hFT]
      by_cases hzero : (T.val ∩ Splus).card = 0
      · simp [sliceOrIndicator, hzero]
      · have hcardOne : 1 ≤ (T.val ∩ Splus).card := by omega
        rw [sliceOrIndicator, ite_eq_left hcardOne]
        simpa using sq_nonneg (1 - ((T.val ∩ Splus).card : ℝ))
  have hconditionalOr :
      Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus ∅) (fun T =>
        (F T - sliceOrIndicator Splus T) ^ 2) ≤ 3280 * γ := by
    have havgMono :
        Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus ∅) (fun T =>
          (F T - sliceOrIndicator Splus T) ^ 2) ≤
        Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus ∅) (fun T =>
          (F T - ((T.val ∩ Splus).card : ℝ)) ^ 2) := by
      unfold Probability.avgOn
      split_ifs with hfiber
      · rfl
      · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact Finset.sum_le_sum (fun T _ => horPoint T)
    exact havgMono.trans hrounded
  have herrorRange (T : Slice n k) :
      0 ≤ (F T - sliceOrIndicator Splus T) ^ 2 ∧
        (F T - sliceOrIndicator Splus T) ^ 2 ≤ 1 := by
    constructor
    · exact sq_nonneg _
    · rcases hF T with hFT | hFT <;>
        by_cases hhit : 1 ≤ (T.val ∩ Splus).card <;>
        simp [sliceOrIndicator, hFT, hhit]
  have hglobal := filmus_avg_le_conditional_zero_add_badMass hkn Sminus
    (fun T => (F T - sliceOrIndicator Splus T) ^ 2)
    (3280 * γ) (200000 * γ) (by positivity) herrorRange
    hconditionalOr hzeroConcentration
  nlinarith

/-- Case 1(b), `μ = 1`. If `|S₋| ≤ |S₊|`, `k + |S₊| ≤ n - |S₋|`, the mean of
`(F T - |T ∩ S₊| - 1)²` over the fibre `T ∩ S₋ = ∅` is at most `3280 γ`, `(m - 1)² ≤ 672400 γ`,
and the signed approximation of the module docstring holds, then `E[(F T - 1)²] ≤ 1351362 γ`.
The fibre bound makes `T` avoid `S₊` with high conditional probability; the monotonicity
lemmas of `Slice.FKN.AvoidanceMonotonicity` and `|S₋| ≤ |S₊|` turn this into avoidance of both
sets globally. -/
theorem filmus_caseOne_muOne_global_constant
    {n k : ℕ} (hkn : k ≤ n) (Splus Sminus : Finset (Fin n))
    (hdisjoint : Disjoint Splus Sminus) (hminusLe : Sminus.card ≤ Splus.card)
    (hfit : k + Splus.card ≤ n - Sminus.card)
    (F : Slice n k → ℝ) (hF : ∀ T, F T = 0 ∨ F T = 1)
    (m γ : ℝ)
    (hrounded :
      Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus ∅) (fun T =>
        (F T - ((T.val ∩ Splus).card : ℝ) - 1) ^ 2) ≤ 3280 * γ)
    (hcenter : (m - 1) ^ 2 ≤ 672400 * γ)
    (happrox :
      Probability.avg (fun T =>
        (F T - (((T.val ∩ Splus).card : ℝ) -
          ((T.val ∩ Sminus).card : ℝ) + m)) ^ 2) ≤ γ) :
    Probability.avg (fun T => (F T - 1) ^ 2) ≤ 1351362 * γ := by
  classical
  let fiber := sliceFixedIntersectionFiber (k := k) Sminus ∅
  let positiveBad := fun T : Slice n k =>
    if (T.val ∩ Splus).card = 0 then (0 : ℝ) else 1
  let negativeBad := fun T : Slice n k =>
    if (T.val ∩ Sminus).card = 0 then (0 : ℝ) else 1
  let signedError := fun T : Slice n k =>
    (F T - (((T.val ∩ Splus).card : ℝ) -
      ((T.val ∩ Sminus).card : ℝ) + m)) ^ 2
  have hfiberCard : fiber.card = Nat.choose (n - Sminus.card) k := by
    dsimp [fiber]
    simpa using card_sliceFixedIntersectionFiber (k := k) Sminus ∅ (by simp) (by simp)
  have hfiberNe : fiber.card ≠ 0 := by
    rw [hfiberCard]
    exact (Nat.choose_pos (by omega : k ≤ n - Sminus.card)).ne'
  have hconditionalBadPoint (T : Slice n k) :
      positiveBad T ≤ (F T - ((T.val ∩ Splus).card : ℝ) - 1) ^ 2 := by
    dsimp [positiveBad]
    by_cases hzero : (T.val ∩ Splus).card = 0
    · simp only [hzero, ite_eq_left]
      exact sq_nonneg _
    · have hone : 1 ≤ (T.val ∩ Splus).card := by omega
      have honeReal : (1 : ℝ) ≤ ((T.val ∩ Splus).card : ℝ) := by
        exact_mod_cast hone
      rw [ite_eq_right hzero]
      rcases hF T with hFT | hFT <;> rw [hFT] <;> nlinarith
  have hconditionalBad : Probability.avgOn fiber positiveBad ≤ 3280 * γ := by
    have havgMono : Probability.avgOn fiber positiveBad ≤ Probability.avgOn fiber (fun T =>
        (F T - ((T.val ∩ Splus).card : ℝ) - 1) ^ 2) := by
      unfold Probability.avgOn
      simp only [hfiberNe, ↓reduceDIte]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum (fun T _ => hconditionalBadPoint T)
    exact havgMono.trans (by simpa only [fiber] using hrounded)
  have hconditionalPartition :
      Probability.avgOn fiber positiveBad =
        1 - fixedIntersectionHypergeomMass (k := k) Sminus ∅ Splus 0 := by
    change Probability.avgOn fiber positiveBad =
      1 - Probability.avgOn fiber
        (fun T => if (T.val ∩ Splus).card = 0 then 1 else 0)
    have havgSub (a b : Slice n k → ℝ) :
        Probability.avgOn fiber (fun T => a T - b T) =
          Probability.avgOn fiber a - Probability.avgOn fiber b := by
      unfold Probability.avgOn
      simp only [hfiberNe, ↓reduceDIte, Finset.sum_sub_distrib]
      ring
    have havgConst : Probability.avgOn fiber (fun _ => (1 : ℝ)) = 1 := by
      simp [Probability.avgOn, hfiberNe]
    calc
      Probability.avgOn fiber positiveBad = Probability.avgOn fiber (fun T =>
          1 - (if (T.val ∩ Splus).card = 0 then 1 else 0)) := by
        apply congrArg (Probability.avgOn fiber)
        funext T
        dsimp [positiveBad]
        by_cases hzero : (T.val ∩ Splus).card = 0 <;> simp [hzero]
      _ = _ := by rw [havgSub, havgConst]
  have hconditionalAvoid :
      1 - 3280 * γ ≤ fixedIntersectionHypergeomMass (k := k) Sminus ∅ Splus 0 := by
    rw [hconditionalPartition] at hconditionalBad
    linarith
  have hpositiveAvoid :
      1 - 3280 * γ ≤ hypergeomMass (k := k) Splus 0 :=
    hconditionalAvoid.trans
      (fixedIntersectionHypergeomMass_zero_le_hypergeomMass_zero
        Sminus Splus hdisjoint.symm hfit)
  have hnegativeAvoid :
      1 - 3280 * γ ≤ hypergeomMass (k := k) Sminus 0 :=
    hpositiveAvoid.trans
      (hypergeomMass_zero_antitone_card Splus Sminus hkn hminusLe)
  let : Nonempty (Slice n k) := by
    apply Fintype.card_pos_iff.mp
    rw [Slice.card]
    exact Nat.choose_pos hkn
  have hpositiveBadAvg : Probability.avg positiveBad ≤ 3280 * γ := by
    have hpartition :
        Probability.avg positiveBad = 1 - hypergeomMass (k := k) Splus 0 := by
      change Probability.avg positiveBad = 1 - Probability.avg
        (fun T : Slice n k => if (T.val ∩ Splus).card = 0 then 1 else 0)
      calc
        Probability.avg positiveBad = Probability.avg (fun T : Slice n k =>
            1 - (if (T.val ∩ Splus).card = 0 then 1 else 0)) := by
          apply congrArg Probability.avg
          funext T
          dsimp [positiveBad]
          by_cases hzero : (T.val ∩ Splus).card = 0 <;> simp [hzero]
        _ = _ := by rw [Probability.avg_sub, Probability.avg_const]
    rw [hpartition]
    linarith
  have hnegativeBadAvg : Probability.avg negativeBad ≤ 3280 * γ := by
    have hpartition :
        Probability.avg negativeBad = 1 - hypergeomMass (k := k) Sminus 0 := by
      change Probability.avg negativeBad = 1 - Probability.avg
        (fun T : Slice n k => if (T.val ∩ Sminus).card = 0 then 1 else 0)
      calc
        Probability.avg negativeBad = Probability.avg (fun T : Slice n k =>
            1 - (if (T.val ∩ Sminus).card = 0 then 1 else 0)) := by
          apply congrArg Probability.avg
          funext T
          dsimp [negativeBad]
          by_cases hzero : (T.val ∩ Sminus).card = 0 <;> simp [hzero]
        _ = _ := by rw [Probability.avg_sub, Probability.avg_const]
    rw [hpartition]
    linarith
  have hpoint (T : Slice n k) :
      (F T - 1) ^ 2 ≤
        2 * signedError T + 2 * (m - 1) ^ 2 + positiveBad T + negativeBad T := by
    have hboolSq : (F T - 1) ^ 2 ≤ 1 := by
      rcases hF T with hFT | hFT <;> simp [hFT]
    have herrorNonneg : 0 ≤ signedError T := by
      dsimp [signedError]
      positivity
    by_cases hplusZero : (T.val ∩ Splus).card = 0
    · by_cases hminusZero : (T.val ∩ Sminus).card = 0
      · dsimp [positiveBad, negativeBad, signedError]
        simp only [hplusZero, hminusZero, Nat.cast_zero, sub_zero, zero_add, ↓reduceIte]
        nlinarith [sq_nonneg ((F T - m) - (m - 1))]
      · have hbad : 1 ≤ positiveBad T + negativeBad T := by
          dsimp [positiveBad, negativeBad]
          rw [ite_eq_right hminusZero]
          split_ifs; norm_num
        nlinarith [sq_nonneg (m - 1)]
    · have hbad : 1 ≤ positiveBad T + negativeBad T := by
        dsimp [positiveBad, negativeBad]
        rw [ite_eq_right hplusZero]
        split_ifs <;> norm_num
      nlinarith [sq_nonneg (m - 1)]
  have havgPoint := Probability.avg_le_avg hpoint
  rw [Probability.avg_add, Probability.avg_add, Probability.avg_add, Probability.avg_mul_left,
    Probability.avg_mul_left, Probability.avg_const] at havgPoint
  dsimp only [signedError] at havgPoint
  nlinarith

/-- **Case 1.** Under the setting of the module docstring with `|S₊| ≤ (n - |S₋|)/2`, there are a
set `S` with `|S| ≤ max 1 (√(79139840 γ)/(k/n))` and a choice of `F` or `1 - F` that is within
mean-square distance `1351362 γ` of the indicator that `T` meets `S`. -/
theorem filmus_caseOne_or_approximation
    {n k : ℕ} (hkTwo : 2 ≤ k) (hkHalf : k ≤ n / 2) (hkFifth : 5 * k ≤ n)
    (Splus Sminus : Finset (Fin n)) (hdisjoint : Disjoint Splus Sminus)
    (hminusLe : Sminus.card ≤ Splus.card)
    (hplusHalf : Splus.card ≤ (n - Sminus.card) / 2)
    (F : Slice n k → ℝ) (hF : ∀ T, F T = 0 ∨ F T = 1)
    (m γ : ℝ) (hsmall : 200000 * γ ≤ 1 / 50000)
    (happrox : Probability.avg (fun T =>
      (F T - (((T.val ∩ Splus).card : ℝ) -
        ((T.val ∩ Sminus).card : ℝ) + m)) ^ 2) ≤ γ) :
    ∃ (S : Finset (Fin n)) (flip : Bool),
      (S.card : ℝ) ≤ max 1
        (Real.sqrt (79139840 * γ) / ((k : ℝ) / (n : ℝ))) ∧
      Probability.avg (fun T =>
        ((if flip then 1 - F T else F T) - sliceOrIndicator S T) ^ 2) ≤
          1351362 * γ := by
  classical
  have hkPos : 0 < k := by omega
  have hkn : k ≤ n := hkHalf.trans (Nat.div_le_self n 2)
  have hnPos : 0 < n := hkPos.trans_le hkn
  let : Nonempty (Slice n k) := Fintype.card_pos_iff.mp (by
    rw [Slice.card]
    exact Nat.choose_pos hkn)
  have hγ : 0 ≤ γ :=
    (Probability.avg_nonneg (fun T => sq_nonneg (F T -
      (((T.val ∩ Splus).card : ℝ) -
        ((T.val ∩ Sminus).card : ℝ) + m)))).trans happrox
  have hminusHalf : Sminus.card ≤ n / 2 := by
    have hunionCard : (Splus ∪ Sminus).card = Splus.card + Sminus.card := by
      rw [Finset.card_union_of_disjoint hdisjoint]
    have hunionLe : (Splus ∪ Sminus).card ≤ n := by
      simpa using Finset.card_le_univ (Splus ∪ Sminus)
    omega
  have hkCondition : k ≤ (n - Sminus.card) / 2 := by omega
  have hfit : k + Splus.card ≤ n - Sminus.card := by omega
  obtain ⟨hconcentration, hzero, _hminusCard⟩ :=
    filmus_caseOne_goodFiber_concentration hkPos hkHalf hkFifth Splus Sminus
      hdisjoint hminusLe hplusHalf F hF m γ hsmall happrox
  obtain ⟨μ, hμ, hrounded, hcenter, hcard⟩ :=
    filmus_caseOne_zeroFiber_rounding hkPos Splus Sminus hdisjoint hkCondition
      hplusHalf F hF m γ hsmall hzero happrox
  have hsupportConditional :=
    filmus_caseOne_zeroFiber_support hkTwo Splus Sminus hdisjoint hkCondition
      hplusHalf F hF μ hμ γ hrounded hcard
  have hp : 0 < (k : ℝ) / (n : ℝ) := by positivity
  have hremainingPos : 0 < n - Sminus.card := by omega
  have hpConditional : 0 <
      (k : ℝ) / ((n - Sminus.card : ℕ) : ℝ) := by
    positivity
  have hpLe :
      (k : ℝ) / (n : ℝ) ≤
        (k : ℝ) / ((n - Sminus.card : ℕ) : ℝ) := by
    apply div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast hremainingPos)
    exact_mod_cast Nat.sub_le n Sminus.card
  have hrootDiv :
      Real.sqrt (79139840 * γ) /
          ((k : ℝ) / ((n - Sminus.card : ℕ) : ℝ)) ≤
        Real.sqrt (79139840 * γ) / ((k : ℝ) / (n : ℝ)) := by
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hp hpLe
  have hsupport :
      (Splus.card : ℝ) ≤ max 1
        (Real.sqrt (79139840 * γ) / ((k : ℝ) / (n : ℝ))) :=
    hsupportConditional.trans (max_le_max le_rfl hrootDiv)
  rcases hμ with hμ | hμ
  · subst μ
    have hglobal := filmus_caseOne_muZero_global_or hkn Splus Sminus F hF m γ hγ
      hsmall hconcentration (by simpa using hcenter) (by simpa using hrounded)
    refine ⟨Splus, false, hsupport, ?_⟩
    simpa only [Bool.false_eq_true, ↓reduceIte] using hglobal.trans (by
      nlinarith)
  · subst μ
    have hglobal := filmus_caseOne_muOne_global_constant hkn Splus Sminus hdisjoint
      hminusLe hfit F hF m γ (by simpa using hrounded) (by simpa using hcenter) happrox
    refine ⟨∅, true, ?_, ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero]
      exact show (0 : ℝ) ≤
        max 1 (Real.sqrt (79139840 * γ) / ((k : ℝ) / (n : ℝ))) by positivity
    · calc
        Probability.avg (fun T =>
            ((1 - F T) - sliceOrIndicator (∅ : Finset (Fin n)) T) ^ 2) =
            Probability.avg (fun T => (F T - 1) ^ 2) := by
          apply congrArg Probability.avg
          funext T
          simp [sliceOrIndicator]
          ring
        _ ≤ 1351362 * γ := hglobal

/-- Case 2, good-fibre selection. Under the setting of the module docstring with
`|S₊| > (n - |S₋|)/2`, `Pr[|T ∩ S₋| = 0] ≥ 1 - 200000 γ`. After `S₊` is replaced by its
complement outside `S₋`, the rounded constant changes by twice `|T ∩ S₋|`, so at most one value
of this count can carry most of the mass; Lemma 4.7 shows that this value is `0`. -/
theorem filmus_caseTwo_goodFiber_concentration
    {n k : ℕ} (hkPos : 0 < k) (hkHalf : k ≤ n / 2) (hkFifth : 5 * k ≤ n)
    (Splus Sminus : Finset (Fin n)) (hdisjoint : Disjoint Splus Sminus)
    (hminusLe : Sminus.card ≤ Splus.card)
    (hplusLarge : (n - Sminus.card) / 2 < Splus.card)
    (F : Slice n k → ℝ) (hF : ∀ T, F T = 0 ∨ F T = 1)
    (m γ : ℝ) (hsmall : 200000 * γ ≤ 1 / 50000)
    (happrox : Probability.avg (fun T =>
      (F T - (((T.val ∩ Splus).card : ℝ) -
        ((T.val ∩ Sminus).card : ℝ) + m)) ^ 2) ≤ γ) :
    1 - 200000 * γ ≤ hypergeomMass (k := k) Sminus 0 := by
  classical
  have hkn : k ≤ n := hkHalf.trans (Nat.div_le_self n 2)
  let : Nonempty (Slice n k) := Fintype.card_pos_iff.mp (by
    rw [Slice.card]
    exact Nat.choose_pos hkn)
  let C := sliceLargeComplement Sminus Splus
  have hCsmall : C.card ≤ (n - Sminus.card) / 2 := by
    exact card_sliceLargeComplement_le_half Sminus Splus hdisjoint.symm hplusLarge
  have hBC : Disjoint Sminus C := disjoint_sliceLargeComplement_left Sminus Splus
  have hminusHalf : Sminus.card ≤ n / 2 := by
    have hunionCard : (Splus ∪ Sminus).card = Splus.card + Sminus.card := by
      rw [Finset.card_union_of_disjoint hdisjoint]
    have hunionLe : (Splus ∪ Sminus).card ≤ n := by
      simpa using Finset.card_le_univ (Splus ∪ Sminus)
    omega
  have hkCondition : k ≤ (n - Sminus.card) / 2 := by omega
  let weight : Finset (Fin n) → ℝ := fun W =>
    ((sliceFixedIntersectionFiber (k := k) Sminus W).card : ℝ) / Nat.choose n k
  let fiberError : Finset (Fin n) → ℝ := fun W =>
    Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus W) (fun T =>
      (F T - (((T.val ∩ Splus).card : ℝ) -
        ((T.val ∩ Sminus).card : ℝ) + m)) ^ 2)
  let center : Finset (Fin n) → ℝ := fun W =>
    1 - (k : ℝ) - m + 2 * (W.card : ℝ)
  let good : Finset (Fin n) → Prop := fun W => round (center W) = 0 ∨ round (center W) = 1
  have hweightNonneg (W : Finset (Fin n)) : 0 ≤ weight W := by
    dsimp [weight]
    positivity
  have hfiberErrorNonneg (W : Finset (Fin n)) : 0 ≤ fiberError W := by
    dsimp [fiberError]
    exact Probability.avgOn_nonneg_of_nonneg _ _ (fun T _ => sq_nonneg _)
  have hbadWeighted (W : Finset (Fin n)) (hW : W ∈ Sminus.powerset) :
      (1 / 200000 : ℝ) * weight W * (if good W then 0 else 1) ≤
        weight W * fiberError W := by
    by_cases hgood : good W
    · rw [ite_eq_left hgood]
      simpa using mul_nonneg (hweightNonneg W) (hfiberErrorNonneg W)
    · rw [ite_eq_right hgood]
      by_cases hfiberZero :
          (sliceFixedIntersectionFiber (k := k) Sminus W).card = 0
      · have hweightZero : weight W = 0 := by simp [weight, hfiberZero]
        rw [hweightZero]
        simp
      · have hWSminus : W ⊆ Sminus := Finset.mem_powerset.mp hW
        have hfiberNonempty :
            (sliceFixedIntersectionFiber (k := k) Sminus W).Nonempty :=
          Finset.card_pos.mp (Nat.pos_of_ne_zero hfiberZero)
        obtain ⟨T, hT⟩ := hfiberNonempty
        have hTW : T.val ∩ Sminus = W := (Finset.mem_filter.mp hT).2
        have hWk : W.card ≤ k := by
          have hle := Finset.card_le_card
            (Finset.inter_subset_left : T.val ∩ Sminus ⊆ T.val)
          rw [hTW, T.property] at hle
          exact hle
        have hkFiber : k - W.card ≤ (n - Sminus.card) / 2 :=
          (Nat.sub_le k W.card).trans hkCondition
        by_contra hle
        have herrorSmall : fiberError W ≤ 1 / 200000 := by
          have hweightPos : 0 < weight W := by
            dsimp [weight]
            exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero hfiberZero)
              (by exact_mod_cast (Nat.choose_pos hkn))
          nlinarith
        let G : Slice n k → ℝ := fun T => 1 - F T
        have hG (T : Slice n k) : G T = 0 ∨ G T = 1 := by
          rcases hF T with hzero | hone
          · right
            simp [G, hzero]
          · left
            simp [G, hone]
        have hconditionalApprox :
            Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus W) (fun T =>
              (G T - ((T.val ∩ C).card : ℝ) - center W) ^ 2) ≤ 1 / 200000 := by
          calc
            _ = Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus W) (fun T =>
                (F T - (((T.val ∩ Splus).card : ℝ) - (W.card : ℝ) + m)) ^ 2) := by
              symm
              simpa only [C, G, center] using
                avgOn_largeSet_signedError_eq_complementError
                  Sminus W Splus hdisjoint.symm F m
            _ = fiberError W := by
              dsimp [fiberError]
              unfold Probability.avgOn
              split_ifs with hfiber
              · rfl
              · congr 1
                apply Finset.sum_congr rfl
                intro U hU
                have hUW : U.val ∩ Sminus = W := (Finset.mem_filter.mp hU).2
                rw [hUW]
            _ ≤ _ := herrorSmall
        obtain ⟨μ, hμ, _hrounded, hcenter⟩ :=
          filmus_fixedIntersection_round_center Sminus W C hWSminus hWk hBC
            hkFiber hCsmall G hG (center W) (1 / 200000) le_rfl hconditionalApprox
        have hμRound : μ = round (center W) :=
          int_eq_round_of_sub_sq_le_820_div_200000 (center W) μ hcenter
        apply hgood
        rcases hμ with hμ | hμ
        · left
          exact hμRound.symm.trans hμ
        · right
          exact hμRound.symm.trans hμ
  have hsumBad := Finset.sum_le_sum hbadWeighted
  have hglobal :
      Probability.avg (fun T => (F T -
        (((T.val ∩ Splus).card : ℝ) - ((T.val ∩ Sminus).card : ℝ) + m)) ^ 2) =
        ∑ W ∈ Sminus.powerset, weight W * fiberError W := by
    simpa only [weight, fiberError] using
      avg_eq_sum_weighted_avgOn_fixedIntersectionFibers Sminus (fun T =>
        (F T - (((T.val ∩ Splus).card : ℝ) -
          ((T.val ∩ Sminus).card : ℝ) + m)) ^ 2)
  have hcardSum :
      ∑ W ∈ Sminus.powerset,
          ((sliceFixedIntersectionFiber (k := k) Sminus W).card : ℝ) =
        Nat.choose n k := by
    have hsum := sum_slice_eq_sum_fixedIntersectionFibers Sminus
      (fun _ : Slice n k => (1 : ℝ))
    simpa [Slice.card] using hsum.symm
  have hweights : ∑ W ∈ Sminus.powerset, weight W = 1 := by
    dsimp [weight]
    rw [← Finset.sum_div, hcardSum]
    have hchooseNe : (Nat.choose n k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hkn).ne'
    exact div_self hchooseNe
  have hgoodMass :
      ∑ W ∈ Sminus.powerset, weight W * (if good W then 1 else 0) =
        1 - ∑ W ∈ Sminus.powerset, weight W * (if good W then 0 else 1) := by
    calc
      _ = (∑ W ∈ Sminus.powerset, weight W) -
          ∑ W ∈ Sminus.powerset, weight W * (if good W then 0 else 1) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro W _
        by_cases hWgood : good W <;> simp [hWgood]
      _ = _ := by rw [hweights]
  have hgoodLower :
      1 - 200000 * γ ≤
        ∑ W ∈ Sminus.powerset, weight W * (if good W then 1 else 0) := by
    have hbadBound :
        (1 / 200000 : ℝ) *
            (∑ W ∈ Sminus.powerset, weight W * (if good W then 0 else 1)) ≤ γ := by
      calc
        _ = ∑ W ∈ Sminus.powerset,
            (1 / 200000 : ℝ) * weight W * (if good W then 0 else 1) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro W _
          ring
        _ ≤ ∑ W ∈ Sminus.powerset, weight W * fiberError W := hsumBad
        _ = Probability.avg (fun T => (F T -
            (((T.val ∩ Splus).card : ℝ) -
              ((T.val ∩ Sminus).card : ℝ) + m)) ^ 2) := hglobal.symm
        _ ≤ γ := happrox
    rw [hgoodMass]
    nlinarith
  have hgoodExists : ∃ W ∈ Sminus.powerset, good W := by
    by_contra hexists
    push Not at hexists
    have hsumZero :
        ∑ W ∈ Sminus.powerset, weight W * (if good W then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro W hW
      rw [ite_eq_right (hexists W hW)]
      ring
    rw [hsumZero] at hgoodLower
    nlinarith
  obtain ⟨W₀, hW₀mem, hW₀good⟩ := hgoodExists
  have hroundCenter (W : Finset (Fin n)) :
      round (center W) = round (1 - (k : ℝ) - m) + 2 * (W.card : ℤ) := by
    have h := round_add_intCast (1 - (k : ℝ) - m) (2 * (W.card : ℤ))
    convert h using 1 ;
      norm_num only [center, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  have hgoodCard (W : Finset (Fin n)) (hWgood : good W) : W.card = W₀.card := by
    dsimp [good] at hWgood hW₀good
    rw [hroundCenter] at hWgood hW₀good
    rcases hWgood with hWgood | hWgood <;>
      rcases hW₀good with hW₀good | hW₀good <;> omega
  have hgoodIffCard (W : Finset (Fin n)) : good W ↔ W.card = W₀.card := by
    constructor
    · exact hgoodCard W
    · intro hcard
      change round (center W) = 0 ∨ round (center W) = 1
      rw [show center W = center W₀ by simp [center, hcard]]
      exact hW₀good
  have hpointMass :
      1 - 200000 * γ ≤ hypergeomMass (k := k) Sminus W₀.card := by
    rw [hypergeomMass_eq_sum_fixedIntersectionFiber_weights Sminus]
    apply hgoodLower.trans_eq
    apply Finset.sum_congr rfl
    intro W _
    rw [if_congr (hgoodIffCard W) rfl rfl]
  have hpairMass :
      hypergeomMass (k := k) Sminus W₀.card ≤
        hypergeomIntPairMass (k := k) Sminus (W₀.card : ℤ) := by
    unfold hypergeomMass hypergeomIntPairMass
    apply Probability.avg_le_avg
    intro T
    by_cases hq : (T.val ∩ Sminus).card = W₀.card
    · simp [hq]
    · simp only [hq, ↓reduceIte]
      split_ifs <;> norm_num
  have hpairConcentration :
      1 - (1 / 50000 : ℝ) ≤
        hypergeomIntPairMass (k := k) Sminus (W₀.card : ℤ) := by
    have hpointConcentration : 1 - (1 / 50000 : ℝ) ≤
        hypergeomMass (k := k) Sminus W₀.card := by
      linarith
    exact hpointConcentration.trans hpairMass
  obtain ⟨hzero, _hminusCard⟩ :=
    filmus_hypergeom_two_point_int Sminus hkPos hkHalf hminusHalf
      (W₀.card : ℤ) hpairConcentration
  have hW₀zero : W₀.card = 0 := by
    by_contra hne
    have hW₀ne : W₀ ≠ ∅ := by
      intro hW₀empty
      apply hne
      rw [hW₀empty]
      simp
    have hsum :
        hypergeomMass (k := k) Sminus 0 +
          hypergeomMass (k := k) Sminus W₀.card ≤ 1 := by
      have hpoint (T : Slice n k) :
          (if (T.val ∩ Sminus).card = 0 then (1 : ℝ) else 0) +
              (if (T.val ∩ Sminus).card = W₀.card then 1 else 0) ≤ 1 := by
        by_cases hzeroT : (T.val ∩ Sminus).card = 0
        · have hzeroNe : 0 ≠ W₀.card := Ne.symm hne
          simp [hzeroT, hzeroNe]
        · by_cases hqT : (T.val ∩ Sminus).card = W₀.card
          · have h1 : (if (T.val ∩ Sminus).card = 0 then (1 : ℝ) else 0) = 0 := by
              simp [hzeroT]
            have h2 : (if (T.val ∩ Sminus).card = W₀.card then (1 : ℝ) else 0) = 1 := by
              simp [hqT]
            rw [h1, h2]
            norm_num
          · simp [hzeroT, hqT]
      have havg := Probability.avg_le_avg hpoint
      rw [Probability.avg_add, Probability.avg_const] at havg
      exact havg
    nlinarith
  simpa only [hW₀zero] using hpointMass

/-- **Case 2.** Under the setting of the module docstring with `|S₊| > (n - |S₋|)/2`, there are a
set `S` with `|S| ≤ max 1 (√(79139840 γ)/(k/n))` and a choice of `F` or `1 - F` that is within
mean-square distance `203280 γ` of the indicator that `T` meets `S`. -/
theorem filmus_caseTwo_or_approximation
    {n k : ℕ} (hkTwo : 2 ≤ k) (hkHalf : k ≤ n / 2) (hkFifth : 5 * k ≤ n)
    (Splus Sminus : Finset (Fin n)) (hdisjoint : Disjoint Splus Sminus)
    (hminusLe : Sminus.card ≤ Splus.card)
    (hplusLarge : (n - Sminus.card) / 2 < Splus.card)
    (F : Slice n k → ℝ) (hF : ∀ T, F T = 0 ∨ F T = 1)
    (m γ : ℝ) (hsmall : 200000 * γ ≤ 1 / 50000)
    (happrox : Probability.avg (fun T =>
      (F T - (((T.val ∩ Splus).card : ℝ) -
        ((T.val ∩ Sminus).card : ℝ) + m)) ^ 2) ≤ γ) :
    ∃ (S : Finset (Fin n)) (flip : Bool),
      (S.card : ℝ) ≤ max 1
        (Real.sqrt (79139840 * γ) / ((k : ℝ) / (n : ℝ))) ∧
      Probability.avg (fun T =>
        ((if flip then 1 - F T else F T) - sliceOrIndicator S T) ^ 2) ≤
          203280 * γ := by
  classical
  have hkPos : 0 < k := by omega
  have hkn : k ≤ n := hkHalf.trans (Nat.div_le_self n 2)
  have hnPos : 0 < n := hkPos.trans_le hkn
  let : Nonempty (Slice n k) := Fintype.card_pos_iff.mp (by
    rw [Slice.card]
    exact Nat.choose_pos hkn)
  have hγ : 0 ≤ γ :=
    (Probability.avg_nonneg (fun T => sq_nonneg (F T -
      (((T.val ∩ Splus).card : ℝ) -
        ((T.val ∩ Sminus).card : ℝ) + m)))).trans happrox
  let C := sliceLargeComplement Sminus Splus
  let G : Slice n k → ℝ := fun T => 1 - F T
  have hG (T : Slice n k) : G T = 0 ∨ G T = 1 := by
    rcases hF T with hzero | hone
    · right
      simp [G, hzero]
    · left
      simp [G, hone]
  have hCsmall : C.card ≤ (n - Sminus.card) / 2 :=
    card_sliceLargeComplement_le_half Sminus Splus hdisjoint.symm hplusLarge
  have hBC : Disjoint Sminus C := disjoint_sliceLargeComplement_left Sminus Splus
  have hminusHalf : Sminus.card ≤ n / 2 := by
    have hunionCard : (Splus ∪ Sminus).card = Splus.card + Sminus.card := by
      rw [Finset.card_union_of_disjoint hdisjoint]
    have hunionLe : (Splus ∪ Sminus).card ≤ n := by
      simpa using Finset.card_le_univ (Splus ∪ Sminus)
    omega
  have hkCondition : k ≤ (n - Sminus.card) / 2 := by omega
  have hzeroConcentration :=
    filmus_caseTwo_goodFiber_concentration hkPos hkHalf hkFifth Splus Sminus
      hdisjoint hminusLe hplusLarge F hF m γ hsmall happrox
  have hzero : (1 / 820 : ℝ) ≤ hypergeomMass (k := k) Sminus 0 := by
    nlinarith
  let globalError : Slice n k → ℝ := fun T =>
    (F T - (((T.val ∩ Splus).card : ℝ) -
      ((T.val ∩ Sminus).card : ℝ) + m)) ^ 2
  have hzeroError :
      Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus ∅) globalError ≤
        820 * γ :=
    filmus_zeroFiber_error_le Sminus globalError γ (fun T => sq_nonneg _) hzero happrox
  have hcomplementApprox :
      Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus ∅) (fun T =>
        (G T - ((T.val ∩ C).card : ℝ) - (1 - (k : ℝ) - m)) ^ 2) ≤
          820 * γ := by
    calc
      _ = Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus ∅) (fun T =>
          (F T - (((T.val ∩ Splus).card : ℝ) - ((∅ : Finset (Fin n)).card : ℝ) + m)) ^ 2) := by
        symm
        simpa only [C, G, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] using
          avgOn_largeSet_signedError_eq_complementError
            Sminus ∅ Splus hdisjoint.symm F m
      _ = Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus ∅)
          globalError := by
        unfold Probability.avgOn
        split_ifs with hfiber
        · rfl
        · congr 1
          apply Finset.sum_congr rfl
          intro T hT
          have hTminus : T.val ∩ Sminus = ∅ := (Finset.mem_filter.mp hT).2
          simp only [globalError, hTminus, Finset.card_empty, Nat.cast_zero]
      _ ≤ _ := hzeroError
  have hconditionalSmall : 820 * γ ≤ (1 / 200000 : ℝ) := by nlinarith
  obtain ⟨μ, hμ, hroundedRaw, _hcenter, hcard⟩ :=
    filmus_fixedIntersection_hypergeom_round_constant Sminus ∅ C
      (by simp) (by simp) hBC (by simpa using hkPos) (by simpa using hkCondition)
      hCsmall G hG (1 - (k : ℝ) - m) (820 * γ) hconditionalSmall hcomplementApprox
  have hrounded :
      Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus ∅) (fun T =>
        (G T - ((T.val ∩ C).card : ℝ) - (μ : ℝ)) ^ 2) ≤ 3280 * γ := by
    nlinarith
  have hsupportConditional :=
    filmus_caseOne_zeroFiber_support hkTwo C Sminus hBC.symm hkCondition hCsmall
      G hG μ hμ γ hrounded (by simpa using hcard)
  have hp : 0 < (k : ℝ) / (n : ℝ) := by positivity
  have hremainingPos : 0 < n - Sminus.card := by omega
  have hpLe :
      (k : ℝ) / (n : ℝ) ≤
        (k : ℝ) / ((n - Sminus.card : ℕ) : ℝ) := by
    apply div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast hremainingPos)
    exact_mod_cast Nat.sub_le n Sminus.card
  have hrootDiv :
      Real.sqrt (79139840 * γ) /
          ((k : ℝ) / ((n - Sminus.card : ℕ) : ℝ)) ≤
        Real.sqrt (79139840 * γ) / ((k : ℝ) / (n : ℝ)) :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hp hpLe
  have hsupport :
      (C.card : ℝ) ≤ max 1
        (Real.sqrt (79139840 * γ) / ((k : ℝ) / (n : ℝ))) :=
    hsupportConditional.trans (max_le_max le_rfl hrootDiv)
  rcases hμ with hμ | hμ
  · subst μ
    have horPoint (T : Slice n k) :
        (G T - sliceOrIndicator C T) ^ 2 ≤
          (G T - ((T.val ∩ C).card : ℝ)) ^ 2 := by
      rcases hG T with hGT | hGT
      · rw [hGT]
        by_cases hzero : (T.val ∩ C).card = 0
        · simp [sliceOrIndicator, hzero]
        · have hone : 1 ≤ (T.val ∩ C).card := by omega
          rw [sliceOrIndicator, ite_eq_left hone]
          have honeReal : (1 : ℝ) ≤ ((T.val ∩ C).card : ℝ) := by
            exact_mod_cast hone
          nlinarith [sq_nonneg (((T.val ∩ C).card : ℝ) - 1)]
      · rw [hGT]
        by_cases hzero : (T.val ∩ C).card = 0
        · simp [sliceOrIndicator, hzero]
        · have hone : 1 ≤ (T.val ∩ C).card := by omega
          simp [sliceOrIndicator, hone]
          exact sq_nonneg _
    have hconditionalOr :
        Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus ∅) (fun T =>
          (G T - sliceOrIndicator C T) ^ 2) ≤ 3280 * γ := by
      have havgMono :
          Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus ∅) (fun T =>
            (G T - sliceOrIndicator C T) ^ 2) ≤
          Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus ∅) (fun T =>
            (G T - ((T.val ∩ C).card : ℝ)) ^ 2) := by
        unfold Probability.avgOn
        split_ifs with hfiber
        · rfl
        · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          exact Finset.sum_le_sum (fun T _ => horPoint T)
      exact havgMono.trans (by simpa using hrounded)
    have herrorRange (T : Slice n k) :
        0 ≤ (G T - sliceOrIndicator C T) ^ 2 ∧
          (G T - sliceOrIndicator C T) ^ 2 ≤ 1 := by
      constructor
      · exact sq_nonneg _
      · rcases hG T with hGT | hGT <;>
          by_cases hhit : 1 ≤ (T.val ∩ C).card <;>
          simp [sliceOrIndicator, hGT, hhit]
    have hglobal := filmus_avg_le_conditional_zero_add_badMass hkn Sminus
      (fun T => (G T - sliceOrIndicator C T) ^ 2)
      (3280 * γ) (200000 * γ) (by positivity) herrorRange
      hconditionalOr hzeroConcentration
    refine ⟨C, true, hsupport, ?_⟩
    simpa only [G, ite_true] using hglobal.trans (by nlinarith)
  · subst μ
    have hconstantPoint (T : Slice n k) :
        (F T - sliceOrIndicator (∅ : Finset (Fin n)) T) ^ 2 ≤
          (G T - ((T.val ∩ C).card : ℝ) - 1) ^ 2 := by
      rcases hG T with hzero | hone
      · have hFone : F T = 1 := by
          dsimp [G] at hzero
          linarith
        have hcardNonneg : 0 ≤ ((T.val ∩ C).card : ℝ) := by positivity
        calc
          (F T - sliceOrIndicator (∅ : Finset (Fin n)) T) ^ 2 = 1 := by
            rw [hFone]
            simp [sliceOrIndicator]
          _ ≤ (0 - ((T.val ∩ C).card : ℝ) - 1) ^ 2 := by
            nlinarith [sq_nonneg (((T.val ∩ C).card : ℝ))]
          _ = (G T - ((T.val ∩ C).card : ℝ) - 1) ^ 2 := by rw [hzero]
      · have hFzero : F T = 0 := by
          dsimp [G] at hone
          linarith
        calc
          (F T - sliceOrIndicator (∅ : Finset (Fin n)) T) ^ 2 = 0 := by
            rw [hFzero]
            simp [sliceOrIndicator]
          _ ≤ (G T - ((T.val ∩ C).card : ℝ) - 1) ^ 2 := sq_nonneg _
    have hconditionalConstant :
        Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus ∅) (fun T =>
          (F T - sliceOrIndicator (∅ : Finset (Fin n)) T) ^ 2) ≤ 3280 * γ := by
      have havgMono :
          Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus ∅) (fun T =>
            (F T - sliceOrIndicator (∅ : Finset (Fin n)) T) ^ 2) ≤
          Probability.avgOn (sliceFixedIntersectionFiber (k := k) Sminus ∅) (fun T =>
            (G T - ((T.val ∩ C).card : ℝ) - 1) ^ 2) := by
        unfold Probability.avgOn
        split_ifs with hfiber
        · rfl
        · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          exact Finset.sum_le_sum (fun T _ => hconstantPoint T)
      exact havgMono.trans (by simpa using hrounded)
    have herrorRange (T : Slice n k) :
        0 ≤ (F T - sliceOrIndicator (∅ : Finset (Fin n)) T) ^ 2 ∧
          (F T - sliceOrIndicator (∅ : Finset (Fin n)) T) ^ 2 ≤ 1 := by
      constructor
      · exact sq_nonneg _
      · rcases hF T with hzero | hone
        · simp [sliceOrIndicator, hzero]
        · simp [sliceOrIndicator, hone]
    have hglobal := filmus_avg_le_conditional_zero_add_badMass hkn Sminus
      (fun T => (F T - sliceOrIndicator (∅ : Finset (Fin n)) T) ^ 2)
      (3280 * γ) (200000 * γ) (by positivity) herrorRange
      hconditionalConstant hzeroConcentration
    refine ⟨∅, false, ?_, ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero]
      exact show (0 : ℝ) ≤
        max 1 (Real.sqrt (79139840 * γ) / ((k : ℝ) / (n : ℝ))) by positivity
    · simpa only [Bool.false_eq_true, ↓reduceIte] using hglobal.trans (by linarith only [hγ])

end Slice.FKN
