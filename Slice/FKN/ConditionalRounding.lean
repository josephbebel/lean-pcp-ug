import Slice.FKN.Conditioning
import Slice.FKN.SmallError

/-!
# Hypergeometric rounding on an exact slice fibre

The proof of the slice FKN theorem in Filmus, *Friedgut–Kalai–Naor theorem for slices of the
Boolean cube*, conditions a uniform `k`-set `T` on its intersection with a set `B`. This file
proves Lemmas 4.7, 4.8 and 4.10 of that paper on the fibre `T ∩ B = W`
(`sliceFixedIntersectionFiber`): for `S` disjoint from `B`, the count `|T ∩ S|` on this fibre has
the hypergeometric distribution of a `(k - |W|)`-subset of an `(n - |B|)`-set, so the slice
estimates of `Slice.FKN.Hypergeometric` and `Slice.FKN.HypergeometricTail` apply. The Boolean
function on the fibre is arbitrary.
-/

noncomputable section

namespace Slice.FKN

/-- If `(m - z)² ≤ 820 / 200000` for an integer `z`, then `z = round m`. -/
theorem int_eq_round_of_sub_sq_le_820_div_200000 (m : ℝ) (z : ℤ)
    (hz : (m - (z : ℝ)) ^ 2 ≤ 820 * (1 / 200000 : ℝ)) : z = round m := by
  have hzAbs : |m - (z : ℝ)| < 1 / 4 := by
    have hsquare := sq_abs (m - (z : ℝ))
    nlinarith [abs_nonneg (m - (z : ℝ))]
  have hround := round_le m z
  have hroundAbs : |m - (round m : ℝ)| < 1 / 4 := by
    exact hround.trans_lt (by simpa only [abs_sub_comm] using hzAbs)
  have htriangle :
      |(z : ℝ) - (round m : ℝ)| ≤
        |(z : ℝ) - m| + |m - (round m : ℝ)| := by
    calc
      |(z : ℝ) - (round m : ℝ)| =
          |((z : ℝ) - m) + (m - (round m : ℝ))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have hhalf : |(z : ℝ) - (round m : ℝ)| < 1 := by
    have hzAbs' : |(z : ℝ) - m| < 1 / 4 := by
      simpa only [abs_sub_comm] using hzAbs
    linarith
  by_contra hne
  have hInt : (1 : ℤ) ≤ |z - round m| := Int.one_le_abs (sub_ne_zero.mpr hne)
  have hReal : (1 : ℝ) ≤ |(z : ℝ) - (round m : ℝ)| := by
    exact_mod_cast hInt
  linarith

/-- The intersection count on a fixed fibre has the same distribution as the standard
hypergeometric count on the smaller slice with parameters `n - |B|` and `k - |W|`. -/
theorem fixedIntersectionHypergeomMass_eq_hypergeomMass_initialSegment
    {n k : ℕ} (B W S : Finset (Fin n)) (hWB : W ⊆ B) (hWk : W.card ≤ k)
    (hBS : Disjoint B S) (hremaining : k - W.card ≤ n - B.card)
    (hSground : S.card ≤ n - B.card) (s : ℕ) :
    fixedIntersectionHypergeomMass (k := k) B W S s =
      hypergeomMass (k := k - W.card)
        (finInitialSegment (n - B.card) S.card) s := by
  have hsegmentCard :
      (finInitialSegment (n - B.card) S.card).card = S.card :=
    card_finInitialSegment hSground
  by_cases hs : s ≤ k - W.card
  · have hWsk : W.card + s ≤ k := by omega
    rw [fixedIntersectionHypergeomMass_eq_choose_mul_choose
      B W S hWB hBS hWsk hremaining,
      hypergeomMass_eq_choose_mul_choose
        (finInitialSegment (n - B.card) S.card) s hs,
      hsegmentCard]
  · rw [fixedIntersectionHypergeomMass_eq_zero_of_remaining_lt
      B W S hBS (by omega),
      hypergeomMass_eq_zero_of_k_lt
        (finInitialSegment (n - B.card) S.card) s (by omega)]

/-- Lemma 4.7 of Filmus's slice FKN paper on the fibre `T ∩ B = W`. Let `p = (k - |W|)/(n - |B|)`
with `0 < k - |W| ≤ (n - |B|)/2` and `|S| ≤ (n - |B|)/2`. If `|T ∩ S|` lies in `{m, m + 1}` with
conditional probability at least `1 - 1/50000`, then `|T ∩ S| = 0` with conditional probability
at least `1/820`, and `|S| ≤ (3/2)/p`. -/
theorem filmus_fixedIntersection_hypergeom_two_point
    {n k : ℕ} (B W S : Finset (Fin n)) (hWB : W ⊆ B) (hWk : W.card ≤ k)
    (hBS : Disjoint B S) (hkPos : 0 < k - W.card)
    (hk : k - W.card ≤ (n - B.card) / 2)
    (hS : S.card ≤ (n - B.card) / 2) (m : ℕ)
    (hconcentrated :
      1 - (1 / 50000 : ℝ) ≤
        fixedIntersectionHypergeomMass (k := k) B W S m +
          fixedIntersectionHypergeomMass (k := k) B W S (m + 1)) :
    (1 / 820 : ℝ) ≤ fixedIntersectionHypergeomMass (k := k) B W S 0 ∧
      (S.card : ℝ) ≤
        (3 / 2 : ℝ) /
          (((k - W.card : ℕ) : ℝ) / ((n - B.card : ℕ) : ℝ)) := by
  let S' := finInitialSegment (n - B.card) S.card
  have hremaining : k - W.card ≤ n - B.card := by omega
  have hSground : S.card ≤ n - B.card := by omega
  have hS'card : S'.card = S.card := by
    exact card_finInitialSegment hSground
  have hmass (s : ℕ) :
      fixedIntersectionHypergeomMass (k := k) B W S s =
        hypergeomMass (k := k - W.card) S' s := by
    exact fixedIntersectionHypergeomMass_eq_hypergeomMass_initialSegment
      B W S hWB hWk hBS hremaining hSground s
  rw [hmass m, hmass (m + 1)] at hconcentrated
  obtain ⟨hzero, hcard⟩ := filmus_hypergeom_two_point S' hkPos hk
    (by simpa only [hS'card] using hS) m hconcentrated
  rw [hmass 0]
  exact ⟨hzero, by simpa only [hS'card] using hcard⟩

/-- The conditional probability, on the fibre `T ∩ B = W`, that `|T ∩ S| ∈ {m, m + 1}`, for an
integer `m`. -/
def fixedIntersectionHypergeomIntPairMass
    {n k : ℕ} (B W S : Finset (Fin n)) (m : ℤ) : ℝ :=
  Probability.avgOn (sliceFixedIntersectionFiber (k := k) B W) (fun T =>
    if ((T.val ∩ S).card : ℤ) = m ∨ ((T.val ∩ S).card : ℤ) = m + 1
      then 1 else 0)

/-- At a nonnegative index, conditional consecutive-pair mass is the sum of its two point
masses. -/
theorem fixedIntersectionHypergeomIntPairMass_ofNat
    {n k : ℕ} (B W S : Finset (Fin n)) (q : ℕ) :
    fixedIntersectionHypergeomIntPairMass (k := k) B W S q =
      fixedIntersectionHypergeomMass (k := k) B W S q +
        fixedIntersectionHypergeomMass (k := k) B W S (q + 1) := by
  classical
  change Probability.avgOn (sliceFixedIntersectionFiber (k := k) B W) (fun T =>
      if ((T.val ∩ S).card : ℤ) = (q : ℤ) ∨
          ((T.val ∩ S).card : ℤ) = (q : ℤ) + 1 then 1 else 0) =
    Probability.avgOn (sliceFixedIntersectionFiber (k := k) B W) (fun T =>
      if (T.val ∩ S).card = q then 1 else 0) +
    Probability.avgOn (sliceFixedIntersectionFiber (k := k) B W) (fun T =>
      if (T.val ∩ S).card = q + 1 then 1 else 0)
  unfold Probability.avgOn
  split_ifs with hfiber
  · simp
  · rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro T _
    by_cases hq : (T.val ∩ S).card = q
    · simp [hq]
    · by_cases hqOne : (T.val ∩ S).card = q + 1
      · simp [hqOne]
      · have hqInt : ((T.val ∩ S).card : ℤ) ≠ (q : ℤ) := by
          exact_mod_cast hq
        have hqOneInt : ((T.val ∩ S).card : ℤ) ≠ (q : ℤ) + 1 := by
          intro h
          apply hqOne
          exact_mod_cast h
        simp [hq, hqOne, hqInt, hqOneInt]

/-- `filmus_fixedIntersection_hypergeom_two_point` with an integer index `m`. -/
theorem filmus_fixedIntersection_hypergeom_two_point_int
    {n k : ℕ} (B W S : Finset (Fin n)) (hWB : W ⊆ B) (hWk : W.card ≤ k)
    (hBS : Disjoint B S) (hkPos : 0 < k - W.card)
    (hk : k - W.card ≤ (n - B.card) / 2)
    (hS : S.card ≤ (n - B.card) / 2) (m : ℤ)
    (hconcentrated : 1 - (1 / 50000 : ℝ) ≤
      fixedIntersectionHypergeomIntPairMass (k := k) B W S m) :
    (1 / 820 : ℝ) ≤ fixedIntersectionHypergeomMass (k := k) B W S 0 ∧
      (S.card : ℝ) ≤
        (3 / 2 : ℝ) /
          (((k - W.card : ℕ) : ℝ) / ((n - B.card : ℕ) : ℝ)) := by
  have hremaining : k - W.card ≤ n - B.card := by omega
  have hSground : S.card ≤ n - B.card := by omega
  by_cases hm : 0 ≤ m
  · let q := m.toNat
    have hqCast : (q : ℤ) = m := by
      simp only [q, Int.toNat_of_nonneg hm]
    have hpair :
        fixedIntersectionHypergeomIntPairMass (k := k) B W S m =
          fixedIntersectionHypergeomMass (k := k) B W S q +
            fixedIntersectionHypergeomMass (k := k) B W S (q + 1) := by
      rw [← hqCast]
      exact fixedIntersectionHypergeomIntPairMass_ofNat B W S q
    rw [hpair] at hconcentrated
    exact filmus_fixedIntersection_hypergeom_two_point B W S hWB hWk hBS
      hkPos hk hS q hconcentrated
  · have hmNeg : m < 0 := by omega
    by_cases hmOne : m = -1
    · have hpair :
          fixedIntersectionHypergeomIntPairMass (k := k) B W S m =
            fixedIntersectionHypergeomMass (k := k) B W S 0 := by
        subst m
        unfold fixedIntersectionHypergeomIntPairMass fixedIntersectionHypergeomMass
        congr 1
        funext T
        simp
      have honeNonneg : 0 ≤ fixedIntersectionHypergeomMass (k := k) B W S 1 := by
        rw [fixedIntersectionHypergeomMass_eq_hypergeomMass_initialSegment
          B W S hWB hWk hBS hremaining hSground 1]
        exact hypergeomMass_nonneg (finInitialSegment (n - B.card) S.card) 1 hremaining
      have hnatural :
          1 - (1 / 50000 : ℝ) ≤
            fixedIntersectionHypergeomMass (k := k) B W S 0 +
              fixedIntersectionHypergeomMass (k := k) B W S 1 := by
        rw [hpair] at hconcentrated
        linarith
      exact filmus_fixedIntersection_hypergeom_two_point B W S hWB hWk hBS
        hkPos hk hS 0 hnatural
    · have hmTwo : m ≤ -2 := by omega
      have hpair : fixedIntersectionHypergeomIntPairMass (k := k) B W S m = 0 := by
        unfold fixedIntersectionHypergeomIntPairMass
        have hfun : (fun T : Slice n k =>
            if ((T.val ∩ S).card : ℤ) = m ∨ ((T.val ∩ S).card : ℤ) = m + 1
              then (1 : ℝ) else 0) = fun _ => 0 := by
          funext T
          rw [ite_eq_right]
          intro h
          rcases h with h | h <;> omega
        rw [hfun]
        unfold Probability.avgOn
        split <;> simp
      rw [hpair] at hconcentrated
      norm_num at hconcentrated

/-- Lemma 4.8 of Filmus's slice FKN paper on the fibre `T ∩ B = W`. Under the size hypotheses of
`filmus_fixedIntersection_hypergeom_two_point`, if a Boolean `F` satisfies
`E[(F T - |T ∩ S| - m)²] ≤ γ` on the fibre with `γ ≤ 1/200000`, then there is `μ ∈ {0, 1}` with
`E[(F T - |T ∩ S| - μ)²] ≤ 4γ` on the fibre, `(m - μ)² ≤ 820 γ`, and `|S| ≤ (3/2)/p`. -/
theorem filmus_fixedIntersection_hypergeom_round_constant
    {n k : ℕ} (B W S : Finset (Fin n)) (hWB : W ⊆ B) (hWk : W.card ≤ k)
    (hBS : Disjoint B S) (hkPos : 0 < k - W.card)
    (hk : k - W.card ≤ (n - B.card) / 2)
    (hS : S.card ≤ (n - B.card) / 2)
    (F : Slice n k → ℝ) (hF : ∀ T, F T = 0 ∨ F T = 1) (m γ : ℝ)
    (hγ : γ ≤ 1 / 200000)
    (happrox : Probability.avgOn (sliceFixedIntersectionFiber (k := k) B W)
      (fun T => (F T - ((T.val ∩ S).card : ℝ) - m) ^ 2) ≤ γ) :
    ∃ μ : ℤ, (μ = 0 ∨ μ = 1) ∧
      Probability.avgOn (sliceFixedIntersectionFiber (k := k) B W) (fun T =>
        (F T - ((T.val ∩ S).card : ℝ) - (μ : ℝ)) ^ 2) ≤ 4 * γ ∧
      (m - (μ : ℝ)) ^ 2 ≤ 820 * γ ∧
      (S.card : ℝ) ≤ (3 / 2 : ℝ) /
        (((k - W.card : ℕ) : ℝ) / ((n - B.card : ℕ) : ℝ)) := by
  classical
  let fiber := sliceFixedIntersectionFiber (k := k) B W
  have hremaining : k - W.card ≤ n - B.card := by omega
  have hfiberCard := card_sliceFixedIntersectionFiber (k := k) B W hWB hWk
  have hfiberNe : fiber.card ≠ 0 := by
    dsimp [fiber]
    rw [hfiberCard]
    exact (Nat.choose_pos hremaining).ne'
  have havgConstOne : Probability.avgOn fiber (fun _ => (1 : ℝ)) = 1 := by
    simp [Probability.avgOn, hfiberNe]
  have havgSub (a b : Slice n k → ℝ) :
      Probability.avgOn fiber (fun T => a T - b T) = Probability.avgOn fiber a - Probability.avgOn fiber b := by
    unfold Probability.avgOn
    simp only [hfiberNe, ↓reduceDIte, Finset.sum_sub_distrib]
    ring
  have havgMul (c : ℝ) (a : Slice n k → ℝ) :
      Probability.avgOn fiber (fun T => c * a T) = c * Probability.avgOn fiber a := by
    unfold Probability.avgOn
    simp only [hfiberNe, ↓reduceDIte]
    rw [← Finset.mul_sum]
    ring
  have havgMono {a b : Slice n k → ℝ}
      (hab : ∀ T ∈ fiber, a T ≤ b T) : Probability.avgOn fiber a ≤ Probability.avgOn fiber b := by
    unfold Probability.avgOn
    simp only [hfiberNe, ↓reduceDIte]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum hab
  let μ := round m
  have hbad (T : Slice n k)
      (hpair : ¬ (((T.val ∩ S).card : ℤ) = -μ ∨
        ((T.val ∩ S).card : ℤ) = -μ + 1)) :
      (1 / 4 : ℝ) ≤ (F T - ((T.val ∩ S).card : ℝ) - m) ^ 2 := by
    rcases hF T with hFT | hFT
    · have hz : -((T.val ∩ S).card : ℤ) ≠ μ := by
        intro hz
        apply hpair
        left
        omega
      have h := one_fourth_le_int_sub_sq_of_ne_round m
        (-((T.val ∩ S).card : ℤ)) (by simpa only [μ] using hz)
      rw [hFT]
      norm_num only [Int.cast_neg, Int.cast_natCast] at h
      convert h using 1 ; ring
    · have hz : 1 - ((T.val ∩ S).card : ℤ) ≠ μ := by
        intro hz
        apply hpair
        right
        omega
      have h := one_fourth_le_int_sub_sq_of_ne_round m
        (1 - ((T.val ∩ S).card : ℤ)) (by simpa only [μ] using hz)
      rw [hFT]
      norm_num only [Int.cast_sub, Int.cast_one, Int.cast_natCast] at h
      convert h using 1
  have hgoodPoint (T : Slice n k) :
      1 - 4 * (F T - ((T.val ∩ S).card : ℝ) - m) ^ 2 ≤
        if ((T.val ∩ S).card : ℤ) = -μ ∨
            ((T.val ∩ S).card : ℤ) = -μ + 1 then 1 else 0 := by
    by_cases hpair : ((T.val ∩ S).card : ℤ) = -μ ∨
        ((T.val ∩ S).card : ℤ) = -μ + 1
    · rw [ite_eq_left hpair]
      nlinarith [sq_nonneg (F T - ((T.val ∩ S).card : ℝ) - m)]
    · rw [ite_eq_right hpair]
      nlinarith [hbad T hpair]
  have hgoodAvg := havgMono (fun T _ => hgoodPoint T)
  have hleftAvg :
      Probability.avgOn fiber (fun T =>
        1 - 4 * (F T - ((T.val ∩ S).card : ℝ) - m) ^ 2) =
        1 - 4 * Probability.avgOn fiber (fun T =>
          (F T - ((T.val ∩ S).card : ℝ) - m) ^ 2) := by
    rw [havgSub, havgConstOne, havgMul]
  have hconcentrated :
      1 - (1 / 50000 : ℝ) ≤
        fixedIntersectionHypergeomIntPairMass (k := k) B W S (-μ) := by
    change 1 - (1 / 50000 : ℝ) ≤ Probability.avgOn fiber (fun T =>
      if ((T.val ∩ S).card : ℤ) = -μ ∨
          ((T.val ∩ S).card : ℤ) = -μ + 1 then 1 else 0)
    rw [hleftAvg] at hgoodAvg
    nlinarith
  obtain ⟨hzeroMass, hcard⟩ :=
    filmus_fixedIntersection_hypergeom_two_point_int B W S hWB hWk hBS
      hkPos hk hS (-μ) hconcentrated
  have hμ : μ = 0 ∨ μ = 1 := by
    by_contra hμ
    have hzeroBadPoint (T : Slice n k) :
        (1 / 4 : ℝ) * (if (T.val ∩ S).card = 0 then 1 else 0) ≤
          (F T - ((T.val ∩ S).card : ℝ) - m) ^ 2 := by
      by_cases hzero : (T.val ∩ S).card = 0
      · rw [ite_eq_left hzero]
        rcases hF T with hFT | hFT
        · have h := one_fourth_le_int_sub_sq_of_ne_round m 0 (by
            simpa only [μ] using fun h => hμ (Or.inl h.symm))
          rw [hFT, hzero]
          norm_num at ⊢ h
          exact h
        · have h := one_fourth_le_int_sub_sq_of_ne_round m 1 (by
            simpa only [μ] using fun h => hμ (Or.inr h.symm))
          rw [hFT, hzero]
          norm_num at ⊢ h
          exact h
      · rw [ite_eq_right hzero]
        norm_num
        exact sq_nonneg (F T - ((T.val ∩ S).card : ℝ) - m)
    have hzeroBadAvg := havgMono (fun T _ => hzeroBadPoint T)
    have hzeroLeft :
        Probability.avgOn fiber (fun T =>
          (1 / 4 : ℝ) * (if (T.val ∩ S).card = 0 then 1 else 0)) =
          (1 / 4 : ℝ) * fixedIntersectionHypergeomMass (k := k) B W S 0 := by
      rw [havgMul]
      rfl
    rw [hzeroLeft] at hzeroBadAvg
    nlinarith
  have hroundPoint (T : Slice n k) :
      (F T - ((T.val ∩ S).card : ℝ) - (μ : ℝ)) ^ 2 ≤
        4 * (F T - ((T.val ∩ S).card : ℝ) - m) ^ 2 := by
    rcases hF T with hFT | hFT
    · have h := int_sub_round_sq_le_four_mul_int_sub_sq m
        (-((T.val ∩ S).card : ℤ))
      rw [hFT]
      norm_num only [Int.cast_neg, Int.cast_natCast] at h
      dsimp only [μ]
      convert h using 1 <;> ring
    · have h := int_sub_round_sq_le_four_mul_int_sub_sq m
        (1 - ((T.val ∩ S).card : ℤ))
      rw [hFT]
      norm_num only [Int.cast_sub, Int.cast_one, Int.cast_natCast] at h
      dsimp only [μ]
      convert h using 1
  have hroundAvg := havgMono (fun T _ => hroundPoint T)
  have hrightRound :
      Probability.avgOn fiber (fun T =>
        4 * (F T - ((T.val ∩ S).card : ℝ) - m) ^ 2) =
        4 * Probability.avgOn fiber (fun T =>
          (F T - ((T.val ∩ S).card : ℝ) - m) ^ 2) := by
    rw [havgMul]
  rw [hrightRound] at hroundAvg
  have hrounded :
      Probability.avgOn fiber (fun T =>
        (F T - ((T.val ∩ S).card : ℝ) - (μ : ℝ)) ^ 2) ≤ 4 * γ :=
    hroundAvg.trans (mul_le_mul_of_nonneg_left happrox (by norm_num))
  have hcenterPoint (T : Slice n k) :
      (m - (μ : ℝ)) ^ 2 * (if (T.val ∩ S).card = 0 then 1 else 0) ≤
        (F T - ((T.val ∩ S).card : ℝ) - m) ^ 2 := by
    by_cases hzero : (T.val ∩ S).card = 0
    · rw [ite_eq_left hzero]
      rcases hF T with hFT | hFT
      · have hnearest := round_le m 0
        rw [hFT, hzero]
        norm_num at ⊢ hnearest
        dsimp only [μ]
        nlinarith [sq_abs (m - (round m : ℝ)), sq_abs m,
          mul_self_le_mul_self (abs_nonneg (m - (round m : ℝ))) hnearest]
      · have hnearest := round_le m 1
        rw [hFT, hzero]
        norm_num at ⊢ hnearest
        dsimp only [μ]
        nlinarith [sq_abs (m - (round m : ℝ)), sq_abs (m - 1),
          mul_self_le_mul_self (abs_nonneg (m - (round m : ℝ))) hnearest]
    · rw [ite_eq_right hzero]
      norm_num
      exact sq_nonneg (F T - ((T.val ∩ S).card : ℝ) - m)
  have hcenterAvg := havgMono (fun T _ => hcenterPoint T)
  have hcenterLeft :
      Probability.avgOn fiber (fun T =>
        (m - (μ : ℝ)) ^ 2 * (if (T.val ∩ S).card = 0 then 1 else 0)) =
        (m - (μ : ℝ)) ^ 2 *
          fixedIntersectionHypergeomMass (k := k) B W S 0 := by
    rw [havgMul]
    rfl
  rw [hcenterLeft] at hcenterAvg
  have hcenter : (m - (μ : ℝ)) ^ 2 ≤ 820 * γ := by
    have hcenterNonneg := sq_nonneg (m - (μ : ℝ))
    have hscaled := (mul_le_mul_of_nonneg_left hzeroMass hcenterNonneg).trans
      (hcenterAvg.trans happrox)
    linarith only [hscaled]
  exact ⟨μ, hμ, hrounded, hcenter, hcard⟩

/-- The rounding conclusion of `filmus_fixedIntersection_hypergeom_round_constant` without the
bound on `|S|`, which also holds when `k - |W| = 0`. -/
theorem filmus_fixedIntersection_round_center
    {n k : ℕ} (B W S : Finset (Fin n)) (hWB : W ⊆ B) (hWk : W.card ≤ k)
    (hBS : Disjoint B S) (hk : k - W.card ≤ (n - B.card) / 2)
    (hS : S.card ≤ (n - B.card) / 2)
    (F : Slice n k → ℝ) (hF : ∀ T, F T = 0 ∨ F T = 1) (m γ : ℝ)
    (hγ : γ ≤ 1 / 200000)
    (happrox : Probability.avgOn (sliceFixedIntersectionFiber (k := k) B W)
      (fun T => (F T - ((T.val ∩ S).card : ℝ) - m) ^ 2) ≤ γ) :
    ∃ μ : ℤ, (μ = 0 ∨ μ = 1) ∧
      Probability.avgOn (sliceFixedIntersectionFiber (k := k) B W) (fun T =>
        (F T - ((T.val ∩ S).card : ℝ) - (μ : ℝ)) ^ 2) ≤ 4 * γ ∧
      (m - (μ : ℝ)) ^ 2 ≤ 820 * γ := by
  by_cases hkPos : 0 < k - W.card
  · obtain ⟨μ, hμ, hrounded, hcenter, _⟩ :=
      filmus_fixedIntersection_hypergeom_round_constant B W S hWB hWk hBS
        hkPos hk hS F hF m γ hγ happrox
    exact ⟨μ, hμ, hrounded, hcenter⟩
  · classical
    have hkZero : k - W.card = 0 := by omega
    let fiber := sliceFixedIntersectionFiber (k := k) B W
    have hremaining : k - W.card ≤ n - B.card := by omega
    have hfiberCard := card_sliceFixedIntersectionFiber (k := k) B W hWB hWk
    have hfiberNe : fiber.card ≠ 0 := by
      dsimp [fiber]
      rw [hfiberCard, hkZero]
      simp
    have hcountZero (T : Slice n k) (hT : T ∈ fiber) :
        (T.val ∩ S).card = 0 := by
      have hle := inter_card_le_sub_on_sliceFixedIntersectionFiber B W S hBS T hT
      omega
    have havgMono {a b : Slice n k → ℝ}
        (hab : ∀ T ∈ fiber, a T ≤ b T) : Probability.avgOn fiber a ≤ Probability.avgOn fiber b := by
      unfold Probability.avgOn
      simp only [hfiberNe, ↓reduceDIte]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum hab
    have havgConst (c : ℝ) : Probability.avgOn fiber (fun _ => c) = c := by
      unfold Probability.avgOn
      simp only [hfiberNe, ↓reduceDIte, Finset.sum_const, nsmul_eq_mul]
      have hfiberR : (fiber.card : ℝ) ≠ 0 := by exact_mod_cast hfiberNe
      field_simp [hfiberR]
    have havgMul (c : ℝ) (a : Slice n k → ℝ) :
        Probability.avgOn fiber (fun T => c * a T) = c * Probability.avgOn fiber a := by
      unfold Probability.avgOn
      simp only [hfiberNe, ↓reduceDIte]
      rw [← Finset.mul_sum]
      ring
    let μ := round m
    have hμ : μ = 0 ∨ μ = 1 := by
      by_contra hμ
      have hbadPoint (T : Slice n k) (hT : T ∈ fiber) :
          (1 / 4 : ℝ) ≤ (F T - ((T.val ∩ S).card : ℝ) - m) ^ 2 := by
        rw [hcountZero T hT]
        rcases hF T with hFT | hFT
        · have h := one_fourth_le_int_sub_sq_of_ne_round m 0 (by
            simpa only [μ] using fun h => hμ (Or.inl h.symm))
          rw [hFT]
          norm_num at ⊢ h
          exact h
        · have h := one_fourth_le_int_sub_sq_of_ne_round m 1 (by
            simpa only [μ] using fun h => hμ (Or.inr h.symm))
          rw [hFT]
          norm_num at ⊢ h
          exact h
      have havgBad := havgMono hbadPoint
      rw [havgConst] at havgBad
      nlinarith
    have hroundPoint (T : Slice n k) (hT : T ∈ fiber) :
        (F T - ((T.val ∩ S).card : ℝ) - (μ : ℝ)) ^ 2 ≤
          4 * (F T - ((T.val ∩ S).card : ℝ) - m) ^ 2 := by
      rw [hcountZero T hT]
      rcases hF T with hFT | hFT
      · have h := int_sub_round_sq_le_four_mul_int_sub_sq m 0
        rw [hFT]
        norm_num at ⊢ h
        simpa only [μ] using h
      · have h := int_sub_round_sq_le_four_mul_int_sub_sq m 1
        rw [hFT]
        norm_num at ⊢ h
        simpa only [μ] using h
    have hroundAvg := havgMono hroundPoint
    rw [havgMul] at hroundAvg
    have hrounded :
        Probability.avgOn fiber (fun T =>
          (F T - ((T.val ∩ S).card : ℝ) - (μ : ℝ)) ^ 2) ≤ 4 * γ :=
      hroundAvg.trans (mul_le_mul_of_nonneg_left happrox (by norm_num))
    have hcenterPoint (T : Slice n k) (hT : T ∈ fiber) :
        (m - (μ : ℝ)) ^ 2 ≤
          (F T - ((T.val ∩ S).card : ℝ) - m) ^ 2 := by
      rw [hcountZero T hT]
      rcases hF T with hFT | hFT
      · have hnearest := round_le m 0
        rw [hFT]
        norm_num at ⊢ hnearest
        dsimp only [μ]
        nlinarith [sq_abs (m - (round m : ℝ)), sq_abs m,
          mul_self_le_mul_self (abs_nonneg (m - (round m : ℝ))) hnearest]
      · have hnearest := round_le m 1
        rw [hFT]
        norm_num at ⊢ hnearest
        dsimp only [μ]
        nlinarith [sq_abs (m - (round m : ℝ)), sq_abs (m - 1),
          mul_self_le_mul_self (abs_nonneg (m - (round m : ℝ))) hnearest]
    have hcenterAvg := havgMono hcenterPoint
    rw [havgConst] at hcenterAvg
    have hcenter : (m - (μ : ℝ)) ^ 2 ≤ 820 * γ := by
      have hγNonneg : 0 ≤ γ := (sq_nonneg (m - (μ : ℝ))).trans
        (hcenterAvg.trans happrox)
      exact (hcenterAvg.trans happrox).trans
        (by nlinarith : γ ≤ 820 * γ)
    exact ⟨μ, hμ, hrounded, hcenter⟩

/-- The conditional probability, on the fibre `T ∩ B = W`, that `|T ∩ S| ≥ 2`. -/
def fixedIntersectionHypergeomAtLeastTwoMass
    {n k : ℕ} (B W S : Finset (Fin n)) : ℝ :=
  Probability.avgOn (sliceFixedIntersectionFiber (k := k) B W)
    (fun T => if 2 ≤ (T.val ∩ S).card then 1 else 0)

/-- For `S` disjoint from `B`, the conditional probability of `|T ∩ S| ≥ 2` on the fibre equals
the slice probability `hypergeomAtLeastTwoMass` for `(k - |W|)`-subsets of `Fin (n - |B|)` and an
initial segment of size `|S|`. -/
theorem fixedIntersectionHypergeomAtLeastTwoMass_eq_initialSegment
    {n k : ℕ} (B W S : Finset (Fin n)) (hWB : W ⊆ B) (hWk : W.card ≤ k)
    (hBS : Disjoint B S) (hremaining : k - W.card ≤ n - B.card)
    (hSground : S.card ≤ n - B.card) :
    fixedIntersectionHypergeomAtLeastTwoMass (k := k) B W S =
      hypergeomAtLeastTwoMass (k := k - W.card)
        (finInitialSegment (n - B.card) S.card) := by
  classical
  let fiber := sliceFixedIntersectionFiber (k := k) B W
  let S' := finInitialSegment (n - B.card) S.card
  have hfiberCard := card_sliceFixedIntersectionFiber (k := k) B W hWB hWk
  have hfiberNe : fiber.card ≠ 0 := by
    dsimp [fiber]
    rw [hfiberCard]
    exact (Nat.choose_pos hremaining).ne'
  have hsliceNe : Fintype.card (Slice (n - B.card) (k - W.card)) ≠ 0 := by
    rw [Slice.card]
    exact (Nat.choose_pos hremaining).ne'
  let : Nonempty (Slice (n - B.card) (k - W.card)) :=
    Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hsliceNe)
  have hpoint (r : ℕ) :
      (if 2 ≤ r then (1 : ℝ) else 0) =
        1 - (if r = 0 then 1 else 0) - (if r = 1 then 1 else 0) := by
    by_cases htwo : 2 ≤ r
    · have hzero : r ≠ 0 := by omega
      have hone : r ≠ 1 := by omega
      simp [htwo, hzero, hone]
    · have hr : r = 0 ∨ r = 1 := by omega
      rcases hr with rfl | rfl <;> simp
  have hconditional :
      fixedIntersectionHypergeomAtLeastTwoMass (k := k) B W S =
        1 - fixedIntersectionHypergeomMass (k := k) B W S 0 -
          fixedIntersectionHypergeomMass (k := k) B W S 1 := by
    change Probability.avgOn fiber (fun T => if 2 ≤ (T.val ∩ S).card then 1 else 0) =
      1 - Probability.avgOn fiber (fun T => if (T.val ∩ S).card = 0 then 1 else 0) -
        Probability.avgOn fiber (fun T => if (T.val ∩ S).card = 1 then 1 else 0)
    have havgSub (a b : Slice n k → ℝ) :
        Probability.avgOn fiber (fun T => a T - b T) =
          Probability.avgOn fiber a - Probability.avgOn fiber b := by
      unfold Probability.avgOn
      simp only [hfiberNe, ↓reduceDIte, Finset.sum_sub_distrib]
      ring
    have havgConst : Probability.avgOn fiber (fun _ => (1 : ℝ)) = 1 := by
      simp [Probability.avgOn, hfiberNe]
    calc
      _ = Probability.avgOn fiber (fun T =>
          1 - (if (T.val ∩ S).card = 0 then 1 else 0) -
            (if (T.val ∩ S).card = 1 then 1 else 0)) := by
        apply congrArg (Probability.avgOn fiber)
        funext T
        exact hpoint (T.val ∩ S).card
      _ = _ := by rw [havgSub, havgSub, havgConst]
  have hstandard :
      hypergeomAtLeastTwoMass (k := k - W.card) S' =
        1 - hypergeomMass (k := k - W.card) S' 0 -
          hypergeomMass (k := k - W.card) S' 1 := by
    change Probability.avg (fun T : Slice (n - B.card) (k - W.card) =>
        if 2 ≤ (T.val ∩ S').card then 1 else 0) =
      1 - Probability.avg (fun T : Slice (n - B.card) (k - W.card) =>
        if (T.val ∩ S').card = 0 then 1 else 0) -
      Probability.avg (fun T : Slice (n - B.card) (k - W.card) =>
        if (T.val ∩ S').card = 1 then 1 else 0)
    calc
      _ = Probability.avg (fun T : Slice (n - B.card) (k - W.card) =>
          1 - (if (T.val ∩ S').card = 0 then 1 else 0) -
            (if (T.val ∩ S').card = 1 then 1 else 0)) := by
        apply congrArg Probability.avg
        funext T
        exact hpoint (T.val ∩ S').card
      _ = _ := by rw [Probability.avg_sub, Probability.avg_sub, Probability.avg_const]
  rw [hconditional, hstandard,
    fixedIntersectionHypergeomMass_eq_hypergeomMass_initialSegment
      B W S hWB hWk hBS hremaining hSground 0,
    fixedIntersectionHypergeomMass_eq_hypergeomMass_initialSegment
      B W S hWB hWk hBS hremaining hSground 1]

/-- Lemma 4.10 of Filmus's slice FKN paper on the fibre `T ∩ B = W`, with an explicit constant:
with `p = (k - |W|)/(n - |B|)`, `2 ≤ k - |W| ≤ (n - |B|)/2`, `2 ≤ |S| ≤ (n - |B|)/2` and
`|S| ≤ (3/2)/p`, the conditional probability of `|T ∩ S| ≥ 2` is at least `(p |S|)² / 24128`.
The paper's proof of the constant `1/8` has a gap; see `ERRATA.md` E220. -/
theorem filmus_fixedIntersection_hypergeom_atLeastTwo_lower
    {n k : ℕ} (B W S : Finset (Fin n)) (hWB : W ⊆ B) (hWk : W.card ≤ k)
    (hBS : Disjoint B S) (hkTwo : 2 ≤ k - W.card)
    (hk : k - W.card ≤ (n - B.card) / 2) (hSTwo : 2 ≤ S.card)
    (hS : S.card ≤ (n - B.card) / 2)
    (hcard : (S.card : ℝ) ≤ (3 / 2 : ℝ) /
      (((k - W.card : ℕ) : ℝ) / ((n - B.card : ℕ) : ℝ))) :
    (((((k - W.card : ℕ) : ℝ) / ((n - B.card : ℕ) : ℝ)) *
        (S.card : ℝ)) ^ 2) / 24128 ≤
      fixedIntersectionHypergeomAtLeastTwoMass (k := k) B W S := by
  let S' := finInitialSegment (n - B.card) S.card
  have hremaining : k - W.card ≤ n - B.card := by omega
  have hSground : S.card ≤ n - B.card := by omega
  have hS'card : S'.card = S.card := card_finInitialSegment hSground
  have htail := filmus_hypergeom_atLeastTwo_lower S' hkTwo hk
    (by simpa only [hS'card] using hSTwo) (by simpa only [hS'card] using hS)
    (by simpa only [hS'card] using hcard)
  rw [fixedIntersectionHypergeomAtLeastTwoMass_eq_initialSegment
    B W S hWB hWk hBS hremaining hSground]
  simpa only [hS'card] using htail

end Slice.FKN
