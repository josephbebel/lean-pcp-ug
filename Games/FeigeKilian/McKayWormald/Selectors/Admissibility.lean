import Games.FeigeKilian.McKayWormald.Truncation.UpperBound
import Games.FeigeKilian.McKayWormald.Selectors.Cutoffs

/-!
# McKay--Wormald: eventual admissibility of the regular selectors

The fixed-rectangle estimate has explicit residual and collision hypotheses.  This file derives
those hypotheses at the three regular McKay--Wormald selectors `N₁`, `N₂`, `N₃` (cutoffs for the
numbers of loops, double links and triple links) from the selector scale limits and the condition
`d = o(√n)`.  These are the eventual hypotheses needed by the truncated mass estimate.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open Asymptotics
open scoped Topology

/-- If `4 ≤ d`, `n d` is even and `d = o(√n)`, then eventually the selector rectangle
`[0, N₁] × [0, N₂] × [0, N₃]` fits in the finite index ranges, and every class index in it satisfies
the residual/collision side conditions of the `L`-, `D`- and `T`-switchings in the fixed-rectangle
estimate; moreover the `T`-switching collision coefficient is below
`n d - 2 N₁ - 4 N₂ - 6 N₃`. -/
theorem mckayWormaldSelectors_eventually_fixedRectangle_admissible
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ hL : mckayWormaldN1 n (d n) <
          Fintype.card (Fin n × Fin (d n)) + 1,
      ∃ hD : mckayWormaldN2 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
      ∃ hT : mckayWormaldN3 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
        (∀ a ≤ mckayWormaldN1 n (d n),
          ∀ b ≤ mckayWormaldN2 n (d n),
          ∀ c ≤ mckayWormaldN3 n (d n),
            mckayWormaldLSwitchingCollisionCoefficient (d n) <
                mckayWormaldLSwitchingResidual
                  (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
              n * d n ≤ 2 *
                mckayWormaldLSwitchingResidual
                  (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
              2 * mckayWormaldLSwitchingCollisionCoefficient (d n) ≤
                mckayWormaldLSwitchingResidual
                  (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
              mckayWormaldDSwitchingCollisionCoefficient (d n) <
                mckayWormaldDSwitchingResidual
                  (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
              n * d n ≤ 2 *
                mckayWormaldDSwitchingResidual
                  (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
              2 * mckayWormaldDSwitchingCollisionCoefficient (d n) ≤
                mckayWormaldDSwitchingResidual
                  (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
              mckayWormaldTSwitchingCollisionCoefficient (d n) <
                mckayWormaldTSwitchingResidual
                  (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
              n * d n ≤ 2 *
                mckayWormaldTSwitchingResidual
                  (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)) ∧
        mckayWormaldTSwitchingCollisionCoefficient (d n) <
          n * d n - 2 * mckayWormaldN1 n (d n) -
            4 * mckayWormaldN2 n (d n) - 6 * mckayWormaldN3 n (d n) := by
  let M : ℕ → ℝ := fun n => ((n * d n / 2 : ℕ) : ℝ)
  let R1 : ℕ → ℕ := fun n => mckayWormaldN1 n (d n) + 1
  let R2 : ℕ → ℕ := fun n => mckayWormaldN2 n (d n) + 1
  let R3 : ℕ → ℕ := fun n => mckayWormaldN3 n (d n) + 1
  have hM : Tendsto M atTop atTop := by
    dsimp [M]
    exact mckayWormald_halfCarrier_tendsto_atTop d hd hN
  have hMpos : ∀ᶠ n : ℕ in atTop, 0 < M n := by
    filter_upwards [hd, eventually_ge_atTop (1 : ℕ)] with n hdn hn
    dsimp [M]
    have hprod : 1 * 4 ≤ n * d n := Nat.mul_le_mul hn hdn
    exact_mod_cast (Nat.div_pos (by omega) (by norm_num : (0 : ℕ) < 2))
  have hratio1 : Tendsto (fun n : ℕ => (R1 n : ℝ) / M n) atTop (𝓝 0) := by
    simpa [R1, M] using
      (mckayWormaldN1_div_halfCarrier_tendsto_zero d hd hN hdegree)
  have hratio2 : Tendsto (fun n : ℕ => (R2 n : ℝ) / M n) atTop (𝓝 0) := by
    simpa [R2, M] using
      (mckayWormaldN2_div_halfCarrier_tendsto_zero d hd hN hdegree)
  have hratio3 : Tendsto (fun n : ℕ => (R3 n : ℝ) / M n) atTop (𝓝 0) := by
    simpa [R3, M] using
      (mckayWormaldN3_div_halfCarrier_tendsto_zero d hd hN hdegree)
  have hsmall1 : ∀ᶠ n : ℕ in atTop,
      (R1 n : ℝ) / M n ≤ (1 / 1000 : ℝ) :=
    ((tendsto_order.1 hratio1).2 _ (by norm_num)).mono fun n hn => hn.le
  have hsmall2 : ∀ᶠ n : ℕ in atTop,
      (R2 n : ℝ) / M n ≤ (1 / 1000 : ℝ) :=
    ((tendsto_order.1 hratio2).2 _ (by norm_num)).mono fun n hn => hn.le
  have hsmall3 : ∀ᶠ n : ℕ in atTop,
      (R3 n : ℝ) / M n ≤ (1 / 1000 : ℝ) :=
    ((tendsto_order.1 hratio3).2 _ (by norm_num)).mono fun n hn => hn.le
  have hcount1 : ∀ᶠ n : ℕ in atTop,
      2000 * R1 n ≤ n * d n := by
    filter_upwards [hsmall1, hMpos, hN] with n hs hm hpar
    have hreal : (1000 : ℝ) * (R1 n : ℝ) ≤ M n := by
      have hdiv := (div_le_iff₀ hm).mp hs
      nlinarith
    have hnatM : 1000 * R1 n ≤ n * d n / 2 := by
      dsimp [M] at hreal
      exact_mod_cast hreal
    omega
  have hcount2 : ∀ᶠ n : ℕ in atTop,
      2000 * R2 n ≤ n * d n := by
    filter_upwards [hsmall2, hMpos, hN] with n hs hm hpar
    have hreal : (1000 : ℝ) * (R2 n : ℝ) ≤ M n := by
      have hdiv := (div_le_iff₀ hm).mp hs
      nlinarith
    have hnatM : 1000 * R2 n ≤ n * d n / 2 := by
      dsimp [M] at hreal
      exact_mod_cast hreal
    omega
  have hcount3 : ∀ᶠ n : ℕ in atTop,
      2000 * R3 n ≤ n * d n := by
    filter_upwards [hsmall3, hMpos, hN] with n hs hm hpar
    have hreal : (1000 : ℝ) * (R3 n : ℝ) ≤ M n := by
      have hdiv := (div_le_iff₀ hm).mp hs
      nlinarith
    have hnatM : 1000 * R3 n ≤ n * d n / 2 := by
      dsimp [M] at hreal
      exact_mod_cast hreal
    omega
  have hdegree_n : Tendsto
      (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    mckayWormald_degree_div_n_tendsto_zero d hdegree
  have hinv_n : Tendsto
      (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hdsmall : ∀ᶠ n : ℕ in atTop,
      (d n : ℝ) / (n : ℝ) < (1 / 10000 : ℝ) :=
    (tendsto_order.1 hdegree_n).2 _ (by norm_num)
  have hnsmall : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ))⁻¹ < (1 / 100000 : ℝ) :=
    (tendsto_order.1 hinv_n).2 _ (by norm_num)
  have hdle : ∀ᶠ n : ℕ in atTop, d n ≤ n := by
    filter_upwards [hdsmall, eventually_gt_atTop (0 : ℕ)] with n hds hn
    have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlt : (d n : ℝ) < (n : ℝ) := by
      have hmul := (div_lt_iff₀ hnreal).mp hds
      nlinarith
    exact_mod_cast hlt.le
  have hcollision : ∀ᶠ n : ℕ in atTop,
      100 * (144 * d n + 18 * (d n) ^ 2) < n * d n := by
    filter_upwards [hd, hdsmall, hnsmall, eventually_gt_atTop (0 : ℕ)] with
      n hdn hds hns hn
    have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hdreal : (0 : ℝ) < (d n : ℝ) := by
      exact_mod_cast (show 0 < d n by omega)
    have hratio :
        ((100 : ℝ) * (144 * (d n : ℝ) + 18 * (d n : ℝ) ^ 2)) /
            ((n : ℝ) * (d n : ℝ)) < 1 := by
      have heq :
          ((100 : ℝ) * (144 * (d n : ℝ) + 18 * (d n : ℝ) ^ 2)) /
              ((n : ℝ) * (d n : ℝ)) =
            14400 * ((n : ℝ))⁻¹ +
              1800 * ((d n : ℝ) / (n : ℝ)) := by
        field_simp [ne_of_gt hnreal, ne_of_gt hdreal]
        ring
      rw [heq]
      nlinarith
    have hreal := (div_lt_iff₀ (mul_pos hnreal hdreal)).mp hratio
    have hreal' :
        ((100 * (144 * d n + 18 * (d n) ^ 2) : ℕ) : ℝ) <
          ((n * d n : ℕ) : ℝ) := by
      norm_num at hreal ⊢
      exact hreal
    exact_mod_cast hreal'
  have hbudget : ∀ᶠ n : ℕ in atTop,
      2 * (2 * mckayWormaldN1 n (d n) +
        4 * mckayWormaldN2 n (d n) +
        6 * mckayWormaldN3 n (d n) +
        (144 * d n + 18 * (d n) ^ 2)) < n * d n := by
    filter_upwards [hcount1, hcount2, hcount3, hcollision] with
      n h1 h2 h3 hc
    dsimp [R1, R2, R3] at h1 h2 h3
    omega
  filter_upwards [hcount1, hcount2, hcount3, hcollision, hbudget, hd, hdle,
      eventually_gt_atTop (0 : ℕ)] with n h1 h2 h3 hc hbud hdn hd_n hn
  have hL : mckayWormaldN1 n (d n) <
      Fintype.card (Fin n × Fin (d n)) + 1 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  have hnd : n * d n ≤ n * n := Nat.mul_le_mul_left n hd_n
  have hD : mckayWormaldN2 n (d n) <
      Fintype.card (Fin n × Fin n) + 1 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  have hT : mckayWormaldN3 n (d n) <
      Fintype.card (Fin n × Fin n) + 1 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  have hCL :
      mckayWormaldLSwitchingCollisionCoefficient (d n) ≤
        mckayWormaldTSwitchingCollisionCoefficient (d n) := by
    dsimp [mckayWormaldLSwitchingCollisionCoefficient,
      mckayWormaldTSwitchingCollisionCoefficient]
    nlinarith
  have hCD :
      mckayWormaldDSwitchingCollisionCoefficient (d n) ≤
        mckayWormaldTSwitchingCollisionCoefficient (d n) := by
    dsimp [mckayWormaldDSwitchingCollisionCoefficient,
      mckayWormaldTSwitchingCollisionCoefficient]
    nlinarith
  have hctpos : 0 < 144 * d n + 18 * (d n) ^ 2 := by
    have hdpos : 0 < d n := by omega
    nlinarith [show 0 ≤ (d n) ^ 2 by positivity]
  refine ⟨hL, hD, hT, ?_, ?_⟩
  · intro a ha b hb c hc
    have hfullsum :
        2 * a + 4 * b + 6 * c +
            2 * (144 * d n + 18 * (d n) ^ 2) < n * d n := by
      omega
    have hLsum :
        2 * a + 4 * b + 2 * (144 * d n + 18 * (d n) ^ 2) < n * d n := by
      omega
    have hfull_lower :
        2 * (144 * d n + 18 * (d n) ^ 2) ≤
          n * d n - 2 * a - 4 * b - 6 * c := by
      omega
    have hL_lower :
        2 * (144 * d n + 18 * (d n) ^ 2) ≤
          n * d n - 2 * a - 4 * b := by
      omega
    have hfull_capacity :
        n * d n ≤ 2 * (n * d n - 2 * a - 4 * b - 6 * c) := by
      omega
    have hL_capacity :
        n * d n ≤ 2 * (n * d n - 2 * a - 4 * b) := by
      omega
    have hresL :
        mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) =
          n * d n - 2 * a - 4 * b := by
      simp [mckayWormaldLSwitchingResidual,
        mckayWormaldFixedRectangleClassIndex,
        Nat.min_eq_left ha, Nat.min_eq_left hb, Nat.min_eq_left hc]
    have hresD :
        mckayWormaldDSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) =
          n * d n - 2 * a - 4 * b := by
      simp [mckayWormaldDSwitchingResidual,
        mckayWormaldFixedRectangleClassIndex,
        Nat.min_eq_left ha, Nat.min_eq_left hb, Nat.min_eq_left hc]
    have hresT :
        mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) =
          n * d n - 2 * a - 4 * b - 6 * c := by
      simp [mckayWormaldTSwitchingResidual,
        mckayWormaldFixedRectangleClassIndex,
        Nat.min_eq_left ha, Nat.min_eq_left hb, Nat.min_eq_left hc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hresL]
      have hlt :
          8 * d n + 3 * (d n) ^ 2 <
            2 * (144 * d n + 18 * (d n) ^ 2) := by
        dsimp [mckayWormaldLSwitchingCollisionCoefficient,
          mckayWormaldTSwitchingCollisionCoefficient] at hCL
        omega
      dsimp [mckayWormaldLSwitchingCollisionCoefficient]
      exact lt_of_lt_of_le hlt hL_lower
    · rw [hresL]
      exact hL_capacity
    · rw [hresL]
      dsimp [mckayWormaldLSwitchingCollisionCoefficient,
        mckayWormaldTSwitchingCollisionCoefficient] at hCL hbud ⊢
      omega
    · rw [hresD]
      have hlt :
          11 * d n + 4 * (d n) ^ 2 <
            2 * (144 * d n + 18 * (d n) ^ 2) := by
        dsimp [mckayWormaldDSwitchingCollisionCoefficient,
          mckayWormaldTSwitchingCollisionCoefficient] at hCD
        omega
      dsimp [mckayWormaldDSwitchingCollisionCoefficient]
      exact lt_of_lt_of_le hlt hL_lower
    · rw [hresD]
      exact hL_capacity
    · rw [hresD]
      dsimp [mckayWormaldDSwitchingCollisionCoefficient,
        mckayWormaldTSwitchingCollisionCoefficient] at hCD hbud ⊢
      omega
    · rw [hresT]
      have hlt :
          144 * d n + 18 * (d n) ^ 2 <
            2 * (144 * d n + 18 * (d n) ^ 2) := by
        omega
      dsimp [mckayWormaldTSwitchingCollisionCoefficient]
      exact lt_of_lt_of_le hlt hfull_lower
    · rw [hresT]
      exact hfull_capacity
  · dsimp [mckayWormaldTSwitchingCollisionCoefficient] at hbud ⊢
    omega

end
end
end Games.FeigeKilian
