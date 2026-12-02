import Slice.FKN.ConditionalRounding

/-!
# Avoidance monotonicity on a Johnson slice

This file proves two finite hypergeometric monotonicity facts used in Case 1(b) of the
large-error argument that follows Lemma 4.12 of Filmus, *Friedgut–Kalai–Naor theorem for slices
of the Boolean cube*: the probability that a uniform `k`-set avoids a fixed set grows with the
ground set, and avoiding a larger marked set is less likely.
-/

noncomputable section

namespace Slice.FKN

/-- If `k + t ≤ N`, then `C(N - t, k) / C(N, k) ≤ C(N + 1 - t, k) / C(N + 1, k)`: the probability
that a uniform `k`-set avoids a fixed `t`-set increases when one point is added to the ground
set. -/
theorem avoidanceRatio_le_succ {N k t : ℕ} (hkt : k + t ≤ N) :
    (Nat.choose (N - t) k : ℝ) / Nat.choose N k ≤
      (Nat.choose (N + 1 - t) k : ℝ) / Nat.choose (N + 1) k := by
  have hkN : k ≤ N := by omega
  have hkNt : k ≤ N - t := by omega
  have hsub : N + 1 - t = (N - t) + 1 := by omega
  have hnumNat := Nat.choose_mul_succ_eq (N - t) k
  have hdenNat := Nat.choose_mul_succ_eq N k
  have hnum :
      (Nat.choose (N - t) k : ℝ) * ((N - t + 1 : ℕ) : ℝ) =
        (Nat.choose (N + 1 - t) k : ℝ) * ((N - t + 1 - k : ℕ) : ℝ) := by
    rw [hsub]
    exact_mod_cast hnumNat
  have hden :
      (Nat.choose N k : ℝ) * ((N + 1 : ℕ) : ℝ) =
        (Nat.choose (N + 1) k : ℝ) * ((N + 1 - k : ℕ) : ℝ) := by
    exact_mod_cast hdenNat
  have hnumFactorPos : (0 : ℝ) < ((N - t + 1 - k : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < N - t + 1 - k by omega)
  have hdenFactorPos : (0 : ℝ) < ((N + 1 - k : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < N + 1 - k by omega)
  have hnumFormula :
      (Nat.choose (N + 1 - t) k : ℝ) =
        (Nat.choose (N - t) k : ℝ) * ((N - t + 1 : ℕ) : ℝ) /
          ((N - t + 1 - k : ℕ) : ℝ) := by
    apply (eq_div_iff hnumFactorPos.ne').2
    simpa [mul_comm] using hnum.symm
  have hdenFormula :
      (Nat.choose (N + 1) k : ℝ) =
        (Nat.choose N k : ℝ) * ((N + 1 : ℕ) : ℝ) /
          ((N + 1 - k : ℕ) : ℝ) := by
    apply (eq_div_iff hdenFactorPos.ne').2
    simpa [mul_comm] using hden.symm
  have hchooseNPos : (0 : ℝ) < Nat.choose N k := by
    exact_mod_cast Nat.choose_pos hkN
  have hchooseSuccPos : (0 : ℝ) < Nat.choose (N + 1) k := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ N + 1)
  apply (div_le_div_iff₀ hchooseNPos hchooseSuccPos).2
  rw [hnumFormula, hdenFormula]
  field_simp [hnumFactorPos.ne', hdenFactorPos.ne']
  have hscalar :
      ((N - t + 1 - k : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ≤
        ((N - t + 1 : ℕ) : ℝ) * ((N + 1 - k : ℕ) : ℝ) := by
    norm_num only [Nat.cast_sub (by omega : k ≤ N - t + 1),
      Nat.cast_sub (by omega : k ≤ N + 1), Nat.cast_add, Nat.cast_one]
    rw [Nat.cast_sub (by omega : t ≤ N)]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ k by positivity)
      (show (0 : ℝ) ≤ t by positivity)]
  have hchooseNonneg : 0 ≤ (Nat.choose (N - t) k : ℝ) := by positivity
  simpa [mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_left hscalar hchooseNonneg

/-- If `k + t ≤ N₁ ≤ N₂`, then `C(N₁ - t, k) / C(N₁, k) ≤ C(N₂ - t, k) / C(N₂, k)`. -/
theorem avoidanceRatio_mono_ambient {N₁ N₂ k t : ℕ}
    (hkt : k + t ≤ N₁) (hN : N₁ ≤ N₂) :
    (Nat.choose (N₁ - t) k : ℝ) / Nat.choose N₁ k ≤
      (Nat.choose (N₂ - t) k : ℝ) / Nat.choose N₂ k := by
  induction N₂, hN using Nat.le_induction with
  | base => exact le_rfl
  | succ N hN ih =>
      exact ih.trans (avoidanceRatio_le_succ (hkt.trans hN))

/-- For `B` disjoint from `S` and `k + |S| ≤ n - |B|`, the probability that a uniform `k`-subset
of `Fin n` conditioned to avoid `B` also avoids `S` is at most the unconditioned probability that
it avoids `S`. -/
theorem fixedIntersectionHypergeomMass_zero_le_hypergeomMass_zero
    {n k : ℕ} (B S : Finset (Fin n)) (hBS : Disjoint B S)
    (hfit : k + S.card ≤ n - B.card) :
    fixedIntersectionHypergeomMass (k := k) B ∅ S 0 ≤
      hypergeomMass (k := k) S 0 := by
  have hremaining : k ≤ n - B.card := by omega
  rw [fixedIntersectionHypergeomMass_eq_choose_mul_choose B ∅ S
    (by simp) hBS (by simp) hremaining]
  rw [hypergeomMass_eq_choose_mul_choose S 0 (by omega)]
  simp only [Finset.card_empty, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.sub_zero]
  exact avoidanceRatio_mono_ambient hfit (Nat.sub_le n B.card)

/-- On a fixed slice, the probability of avoiding a marked set is antitone in its cardinality:
`|B| ≤ |A|` gives `hypergeomMass A 0 ≤ hypergeomMass B 0`. -/
theorem hypergeomMass_zero_antitone_card
    {n k : ℕ} (A B : Finset (Fin n)) (_hkn : k ≤ n) (hcard : B.card ≤ A.card) :
    hypergeomMass (k := k) A 0 ≤ hypergeomMass (k := k) B 0 := by
  rw [hypergeomMass_eq_choose_mul_choose A 0 (by omega),
    hypergeomMass_eq_choose_mul_choose B 0 (by omega)]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.choose_le_choose k (by omega : n - A.card ≤ n - B.card)

end Slice.FKN
