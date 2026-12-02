import Slice.SymmetricGroup.PBiased.MomentCore
import Slice.SymmetricGroup.PBiased.DegreeTwoComparison
import Slice.SymmetricGroup.PBiased.DegreeOneMoment
import Slice.SymmetricGroup.PBiased.CompatibilityComparison

/-!
# Fourth-moment pattern bounds for the biased permutation lift

This module proves the no-singleton contribution and the smallest singleton
layer estimate for Claim 6.10 of Filmus, Kindler, Lifshitz, and Minzer. It also
gives the arithmetic bounds for the comparison's shrinkage factor.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators
open Slice.SymmetricGroup.AnalyticContraction

noncomputable section

/-- The no-singleton part of the upper half of Claim 6.10: the signed quotient-pattern sum over
patterns with no singleton class is bounded by `1 + 32 d² / n` times the sum over coordinate
configurations with no singleton coordinate.  The pattern sum is first rewritten exactly as the
signed sum over compatible matrix configurations (`nonsingleton_pattern_sum_eq_compatible`), before
absolute values are taken; the factorial estimate is applied afterwards.  This is the paper's
leading term. -/
theorem nonsingleton_pattern_sum_abs_le_noSingleton_sum {d n : ℕ} (hn : 0 < n)
    (hsize : 32 * d^2 ≤ n) (a : CoefficientArray d n)
    [Fintype (Setoid (Fin 4 × Fin d))] :
    |∑ p ∈ (univ : Finset (Setoid (Fin 4 × Fin d))).filter
      (fun p => ¬∃ r0 j0, ∀ r j,
        Quotient.mk p (r,j) = Quotient.mk p (r0,j0) → r = r0 ∧ j = j0),
      ((Nat.factorial (n-Fintype.card (Quotient p)):ℝ)/Nat.factorial n) *
      ∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n, ∏ r : Fin 4,
        rawCoefficient a (fun j => u (Quotient.mk p (r,j)))
          (fun j => v (Quotient.mk p (r,j)))| ≤
    (1+32*(d:ℝ)^2/n) * ∑ c ∈ pairConfigNoSingleton d n,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2| := by
  have heq := nonsingleton_pattern_sum_eq_compatible a
  rw [heq]
  exact compatible_noSingleton_sum_le hn hsize a

/-- The lowest singleton layer of the upper half of Claim 6.10: patterns of the `4 × (k+1)` index
grid with a singleton class and exactly `k + 2` classes, bounded through the unique-hole
estimate.  The layers with more classes, up to `2(k+1)`, are
`exists_intermediate_singleton_pattern_sum_le`. -/
theorem minimal_singleton_pattern_sum_le (k n : ℕ)
    (hn : 32 * (k + 1)^2 ≤ n)
    (a : CoefficientArray (k + 1) n) (ha : IsNormalizedRepresentation a)
    [Fintype (Setoid (Fin 4 × Fin (k + 1)))] :
    (∑ p ∈ ((univ : Finset (Setoid (Fin 4 × Fin (k + 1)))).filter
        (fun p => Fintype.card (Quotient p) = k + 2 ∧
          ∃ r0 j0, ∀ r j,
            Quotient.mk p (r,j) = Quotient.mk p (r0,j0) →
              r = r0 ∧ j = j0)),
      ((Nat.factorial (n-Fintype.card (Quotient p)):ℝ)/Nat.factorial n) *
        |∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n, ∏ r : Fin 4,
          rawCoefficient a (fun j => u (Quotient.mk p (r,j)))
            (fun j => v (Quotient.mk p (r,j)))|) ≤
      (2 * (Fintype.card (Setoid (Fin 4 × Fin (k + 1))) : ℝ) / n) *
        ∑ c ∈ pairConfigNoSingleton (k + 1) n,
          ((n : ℝ) ^ #(pairConfigSupport c))⁻¹ *
            ∏ r : Fin 4, |a (c r).1 (c r).2| := by
  classical
  let P := (univ : Finset (Setoid (Fin 4 × Fin (k + 1)))).filter
    (fun p => Fintype.card (Quotient p) = k + 2 ∧
      ∃ r0 j0, ∀ r j,
        Quotient.mk p (r,j) = Quotient.mk p (r0,j0) →
          r = r0 ∧ j = j0)
  let H : ℝ := ∑ c ∈ pairConfigNoSingleton (k + 1) n,
    ((n : ℝ) ^ #(pairConfigSupport c))⁻¹ *
      ∏ r : Fin 4, |a (c r).1 (c r).2|
  have hn0 : 0 < n := by
    have hk : 0 < (k + 1)^2 := by positivity
    omega
  have hH : 0 ≤ H := by
    dsimp [H]
    positivity
  have hpoint (p : Setoid (Fin 4 × Fin (k + 1))) (hp : p ∈ P) :
      ((Nat.factorial (n-Fintype.card (Quotient p)):ℝ)/Nat.factorial n) *
        |∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n, ∏ r : Fin 4,
          rawCoefficient a (fun j => u (Quotient.mk p (r,j)))
            (fun j => v (Quotient.mk p (r,j)))| ≤
      2 * H / n := by
    obtain ⟨hpCard, r0, j0, hsingle⟩ := (mem_filter.mp hp).2
    by_cases hinj : ∀ r : Fin 4,
        Function.Injective (fun j : Fin (k + 1) => Quotient.mk p (r,j))
    · let q : Quotient p ≃ Fin (k + 2) :=
        (Fintype.equivFin _).trans (finCongr hpCard)
      let s : Fin 4 → Fin (k + 1) → Fin (k + 2) :=
        fun r j => q (Quotient.mk p (r,j))
      let E : (Quotient p ↪ Fin n) ≃ (Fin (k + 2) ↪ Fin n) :=
        { toFun := fun u => ⟨fun l => u (q.symm l), u.injective.comp q.symm.injective⟩
          invFun := fun u => ⟨fun l => u (q l), u.injective.comp q.injective⟩
          left_inv := by intro u; ext l; simp
          right_inv := by intro u; ext l; simp }
      have heq :
          (∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n,
            ∏ r : Fin 4, rawCoefficient a
              (fun j => u (Quotient.mk p (r,j)))
              (fun j => v (Quotient.mk p (r,j)))) =
          ∑ u : Fin (k + 2) ↪ Fin n, ∑ v : Fin (k + 2) ↪ Fin n,
            ∏ r : Fin 4, rawCoefficient a (fun j => u (s r j))
              (fun j => v (s r j)) := by
        apply Fintype.sum_equiv E
        intro u
        apply Fintype.sum_equiv E
        intro v
        dsimp [E, s]
        simp only [q.symm_apply_apply]
      rw [heq, hpCard]
      apply minimal_singleton_pattern_contribution_le (by omega) (by
        have hquad : 2 * (k + 2)^2 ≤ 32 * (k + 1)^2 := by
          nlinarith [Nat.zero_le k]
        omega) a ha s (fun r => q.injective.comp (hinj r))
          (s r0 j0) r0 j0
      intro r j
      constructor
      · intro h
        exact hsingle r j (q.injective h)
      · rintro ⟨rfl, rfl⟩
        rfl
    · push Not at hinj
      obtain ⟨r, hr⟩ := hinj
      have hz (u v : Quotient p ↪ Fin n) :
          (∏ t : Fin 4, rawCoefficient a
            (fun j => u (Quotient.mk p (t,j)))
            (fun j => v (Quotient.mk p (t,j)))) = 0 := by
        apply prod_eq_zero (mem_univ r)
        have hbad : ¬Function.Injective
            (fun j : Fin (k + 1) => u (Quotient.mk p (r,j))) := by
          intro h
          exact hr (fun x y hxy => h (congrArg u hxy))
        simp [rawCoefficient, hbad]
      simp_rw [hz]
      simp only [sum_const_zero, abs_zero, mul_zero]
      positivity
  change (∑ p ∈ P,
      ((Nat.factorial (n-Fintype.card (Quotient p)):ℝ)/Nat.factorial n) *
        |∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n, ∏ r : Fin 4,
          rawCoefficient a (fun j => u (Quotient.mk p (r,j)))
            (fun j => v (Quotient.mk p (r,j)))|) ≤
    (2 * (Fintype.card (Setoid (Fin 4 × Fin (k + 1))) : ℝ) / n) * H
  calc
    _ ≤ ∑ _p ∈ P, 2 * H / n := by
      apply sum_le_sum
      intro p hp
      exact hpoint p hp
    _ = (P.card : ℝ) * (2 * H / n) := by
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card (Setoid (Fin 4 × Fin (k + 1))) : ℝ) * (2 * H / n) := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast card_le_univ P
      · positivity
    _ = (2 * (Fintype.card (Setoid (Fin 4 × Fin (k + 1))) : ℝ) / n) * H := by
      ring

/-- Bernoulli's inequality for the shrinkage factor: `1 - 16d/n ≤ pBiasedFloorRatio n ^ (4d)` for
`n ≥ 4`, making the `(1 - o(1))` of the lower half explicit. -/
theorem one_sub_le_pBiasedFloorRatio_pow {d n : ℕ} (hn : 4 ≤ n) :
    1 - 16 * (d : ℝ) / n ≤ pBiasedFloorRatio n ^ (4 * d) := by
  have hn0 : (0 : ℝ) < n := by
    exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hn
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hbase0 : (0 : ℝ) ≤ 1 - 4 / n := by rw [sub_nonneg, div_le_one hn0]; linarith
  have hbase : 1 - 4 / (n : ℝ) ≤ pBiasedFloorRatio n := by
    have h : pBiasedFloorRatio n - (1 - 4 / (n : ℝ)) = 3 / (n : ℝ) ^ 2 := by
      unfold pBiasedFloorRatio
      field_simp
      ring
    have h3 : (0 : ℝ) ≤ 3 / (n : ℝ) ^ 2 := by positivity
    linarith
  have hbern : 1 + (4 * d : ℕ) * (-(4 / (n : ℝ))) ≤ (1 + -(4 / (n : ℝ))) ^ (4 * d) := by
    refine one_add_mul_le_pow ?_ (4 * d)
    have : (4 : ℝ) / n ≤ 1 := by rw [div_le_one hn0]; linarith
    linarith
  have hmono : (1 - 4 / (n : ℝ)) ^ (4 * d) ≤ pBiasedFloorRatio n ^ (4 * d) :=
    pow_le_pow_left₀ hbase0 hbase _
  have hcast : ((4 * d : ℕ) : ℝ) = 4 * (d : ℝ) := by push_cast; ring
  have hrw : (1 + -(4 / (n : ℝ))) = 1 - 4 / (n : ℝ) := by ring
  rw [hrw, hcast] at hbern
  have : 1 - 16 * (d : ℝ) / n ≤ (1 - 4 / (n : ℝ)) ^ (4 * d) := by
    refine le_trans ?_ hbern
    have : 4 * (d : ℝ) * (-(4 / (n : ℝ))) = -(16 * (d : ℝ) / n) := by ring
    rw [this]
    ring_nf
    exact le_refl _
  linarith

/-- Pure arithmetic behind the combination of the two halves. -/
theorem fourth_moment_combine_arith {A G S t K : ℝ} (hS : 0 ≤ S)
    (hK : 0 ≤ K) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2)
    (h1 : A ≤ (1 + K) * S) (h2 : (1 - t) * S ≤ G) :
    A ≤ (1 + K) * (1 + 2 * t) * G := by
  have h2t : (0 : ℝ) ≤ 1 + 2 * t := by linarith
  have hA : (1 - t) * S * (1 + 2 * t) ≤ G * (1 + 2 * t) :=
    mul_le_mul_of_nonneg_right h2 h2t
  have hB : S ≤ (1 - t) * S * (1 + 2 * t) := by
    nlinarith [mul_nonneg hS (mul_nonneg ht0 (by linarith : (0 : ℝ) ≤ 1 - 2 * t))]
  have hstep : S ≤ (1 + 2 * t) * G := by nlinarith
  have hKle : (1 + K) * S ≤ (1 + K) * ((1 + 2 * t) * G) :=
    mul_le_mul_of_nonneg_left hstep (by linarith)
  calc A ≤ (1 + K) * S := h1
    _ ≤ (1 + K) * ((1 + 2 * t) * G) := hKle
    _ = (1 + K) * (1 + 2 * t) * G := by ring

end

end Slice.SymmetricGroup
