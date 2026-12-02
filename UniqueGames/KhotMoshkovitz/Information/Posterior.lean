import UniqueGames.KhotMoshkovitz.Information.Subsets
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Lemma 8.6 of Khot–Moshkovitz: conditioning a mixture on an event

Reference: Khot–Moshkovitz, *Candidate Hard Unique Game*, Section 8.3, Lemma 8.6.

A finite variable `v ∼ η` selects a product law `∏ κ v i` on `Fin n → Bool`, and `E v` is an event
of total probability at least `2^(-d)`. Conditioning on the event, the average over `k`-subsets
`S` and over the posterior law of `v` of the `L¹` distance between the conditional and
unconditional laws of `x_S` is at most `√(2 ln 2 · d k / n)` (`lemma_8_6`). The proof applies
Lemma 8.5 for each `v` and bounds the posterior average of the costs `log₂ (1 / Pr[E v])` by
`log₂ (1 / Pr[E])` (`posterior_log_budget`); values of `v` with `Pr[E v] = 0` have posterior
weight zero and are omitted.
-/

open Probability

namespace UniqueGames.KhotMoshkovitz

/-- For weights `p v ∈ [0, 1]` with `P = ∑ η v p v > 0`, the posterior weights `η v p v / P` over
the `v` with `p v ≠ 0` sum to one, and the posterior average of `log₂ (1 / p v)` is at most
`log₂ (1 / P)`. -/
theorem posterior_log_budget {V : Type*} [Fintype V]
    (η : FDist V) (p : V → NNReal) (hp : ∀ v, (p v : ℝ) ≤ 1)
    (hP : 0 < ∑ v, (η.p v : ℝ) * (p v : ℝ)) :
    let P : ℝ := ∑ v, (η.p v : ℝ) * (p v : ℝ)
    (∑ v : {v : V // p v ≠ 0}, (η.p v.1 : ℝ) * (p v.1 : ℝ) / P) = 1 ∧
    (∑ v : {v : V // p v ≠ 0}, ((η.p v.1 : ℝ) * (p v.1 : ℝ) / P) *
      log2 ((p v.1 : ℝ)⁻¹)) ≤ log2 P⁻¹ := by
  classical
  let P : ℝ := ∑ v, (η.p v : ℝ) * (p v : ℝ)
  let A := {v : V // p v ≠ 0}
  let w : A → ℝ := fun v => (η.p v.1 : ℝ) * (p v.1 : ℝ) / P
  have hw (v : A) : 0 ≤ w v := by dsimp [w]; positivity
  have hz (v : A) : 0 < (p v.1 : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr v.2
  have hactive : (∑ v : A, (η.p v.1 : ℝ) * (p v.1 : ℝ)) = P := by
    have h := Finset.sum_subtype (p := fun v => p v ≠ 0) (F := inferInstance)
      (Finset.univ.filter (fun v => p v ≠ 0))
      (by intro v; simp) (fun v => (η.p v : ℝ) * (p v : ℝ))
    rw [← h, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : p v = 0 <;> simp [hv]
  have hwsum : (∑ v : A, w v) = 1 := by
    dsimp [w]
    rw [← Finset.sum_div, hactive, div_self (ne_of_gt hP)]
  have hprior : (∑ v : A, (η.p v.1 : ℝ)) ≤ 1 := by
    have h := Finset.sum_subtype (p := fun v => p v ≠ 0) (F := inferInstance)
      (Finset.univ.filter (fun v => p v ≠ 0))
      (by intro v; simp) (fun v => (η.p v : ℝ))
    rw [← h, Finset.sum_filter, ← η.sum_real_p_eq_one]
    apply Finset.sum_le_sum
    intro v _
    by_cases hv : p v = 0 <;> simp [hv]
  have hinv : (∑ v : A, w v * (p v.1 : ℝ)⁻¹) ≤ P⁻¹ := by
    have hterm (v : A) : w v * (p v.1 : ℝ)⁻¹ = (η.p v.1 : ℝ) / P := by
      dsimp [w]
      field_simp [ne_of_gt (hz v)]
    simp_rw [hterm]
    rw [← Finset.sum_div, inv_eq_one_div]
    exact div_le_div_of_nonneg_right hprior (le_of_lt hP)
  have hinvpos : 0 < ∑ v : A, w v * (p v.1 : ℝ)⁻¹ := by
    have hlow : 1 ≤ ∑ v : A, w v * (p v.1 : ℝ)⁻¹ := by
      rw [← hwsum]
      apply Finset.sum_le_sum
      intro v _
      have hzi : 1 ≤ (p v.1 : ℝ)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ (hz v)]
        simp only [one_mul]
        exact hp v.1
      nlinarith only [mul_le_mul_of_nonneg_left hzi (hw v)]
    linarith only [hlow]
  have hj := FDist.weighted_log2_inv_le_log2_sum_weighted_inv
    w (fun v : A => (p v.1 : ℝ)) hw hwsum hz
  exact ⟨hwsum, hj.trans (log2_le_log2 hinvpos hinv)⟩

/-- Lemma 8.6 of Khot–Moshkovitz, for a finite conditioning variable `v ∼ η` and independent
binary coordinates with laws `κ v i`. If the event has probability `P ≥ 2^(-d)`, then for
`0 < k ≤ n` the average over `k`-subsets `S` of the posterior average over `v` (weights
`η v Pr[E v] / P`) of the `L¹` distance between the laws of `x_S` given `E v` and unconditioned is
at most `√(2 ln 2 · d k / n)`. -/
theorem lemma_8_6 {V : Type*} [Fintype V] {n : ℕ}
    (η : FDist V) (κ : V → Fin n → FDist Bool)
    (E : V → (Fin n → Bool) → Prop) [∀ v, DecidablePred (E v)] (d : ℝ)
    (hE : pow2 (-d) ≤ ∑ v, (η.p v : ℝ) * (FDist.pi (κ v)).prob (E v))
    (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    let p : V → NNReal := fun v => (FDist.pi (κ v)).probNNReal (E v)
    let P : ℝ := ∑ v, (η.p v : ℝ) * (p v : ℝ)
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∑ v : {v : V // p v ≠ 0},
        ((η.p v.1 : ℝ) * (p v.1 : ℝ) / P) *
        ∑ y : S → Bool,
          |((((FDist.pi (κ v.1)).cond (E v.1) v.2).map
              (fun x => fun i : S => x i)).p y : ℝ) -
            (((FDist.pi (κ v.1)).map (fun x => fun i : S => x i)).p y : ℝ)|) /
        (Nat.choose n k : ℝ) ≤ Real.sqrt (2 * Real.log 2 * d * k / n) := by
  classical
  let p : V → NNReal := fun v => (FDist.pi (κ v)).probNNReal (E v)
  let P : ℝ := ∑ v, (η.p v : ℝ) * (p v : ℝ)
  let A := {v : V // p v ≠ 0}
  let w : A → ℝ := fun v => (η.p v.1 : ℝ) * (p v.1 : ℝ) / P
  let cost : A → ℝ := fun v => log2 ((p v.1 : ℝ)⁻¹)
  let U : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
  let L : A → Finset (Fin n) → ℝ := fun v S =>
    ∑ y : S → Bool,
      |((((FDist.pi (κ v.1)).cond (E v.1) v.2).map
          (fun x => fun i : S => x i)).p y : ℝ) -
        (((FDist.pi (κ v.1)).map (fun x => fun i : S => x i)).p y : ℝ)|
  let c : ℝ := 2 * Real.log 2 * k / n
  change (∑ S ∈ U, ∑ v : A, w v * L v S) / (Nat.choose n k : ℝ) ≤ _
  have hP : 0 < P := lt_of_lt_of_le (pow2_pos (-d)) hE
  have hp (v : V) : (p v : ℝ) ≤ 1 := (FDist.pi (κ v)).prob_le_one (E v)
  have hz (v : A) : 0 < (p v.1 : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr v.2
  have hw (v : A) : 0 ≤ w v := by dsimp [w]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  obtain ⟨hwsum, hlog⟩ := posterior_log_budget η p hp hP
  have hbudget : (∑ v : A, w v * cost v) ≤ d :=
    hlog.trans (log2_inv_le_of_pow2_neg_le hP hE)
  have hcost (v : A) : 0 ≤ cost v :=
    FDist.log2_inv_prob_nonneg (FDist.pi (κ v.1)) (E v.1) v.2
  have hfiber (v : A) :
      (∑ S ∈ U, L v S) / (Nat.choose n k : ℝ) ≤ Real.sqrt (c * cost v) := by
    have hexp : pow2 (-cost v) = (p v.1 : ℝ) := by
      unfold pow2
      have he : -cost v = Real.logb 2 (p v.1 : ℝ) := by
        dsimp [cost, log2, Real.logb]
        rw [Real.log_inv]
        ring
      rw [he]
      exact Real.rpow_logb (by norm_num) (by norm_num) (hz v)
    have hevent : pow2 (-cost v) ≤ (FDist.pi (κ v.1)).prob (E v.1) := le_of_eq hexp
    have hf := lemma_8_5 (κ v.1) (E v.1) (cost v) hevent k hk hkn
    have hrad : 2 * Real.log 2 * cost v * k / n = c * cost v := by
      dsimp [c]
      ring
    rw [hrad] at hf
    exact hf
  have hfubini :
      (∑ S ∈ U, ∑ v : A, w v * L v S) / (Nat.choose n k : ℝ) =
        ∑ v : A, w v * ((∑ S ∈ U, L v S) / (Nat.choose n k : ℝ)) := by
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v _
    rw [← Finset.mul_sum]
    ring
  rw [hfubini]
  have hbound :
      (∑ v : A, w v * ((∑ S ∈ U, L v S) / (Nat.choose n k : ℝ))) ≤
        ∑ v : A, Real.sqrt (w v) * Real.sqrt (w v * (c * cost v)) := by
    apply Finset.sum_le_sum
    intro v _
    calc
      w v * ((∑ S ∈ U, L v S) / (Nat.choose n k : ℝ)) ≤
          w v * Real.sqrt (c * cost v) :=
        mul_le_mul_of_nonneg_left (hfiber v) (hw v)
      _ = Real.sqrt (w v) * Real.sqrt (w v * (c * cost v)) := by
        rw [Real.sqrt_mul (hw v), ← mul_assoc, ← pow_two, Real.sq_sqrt (hw v)]
  have hcs := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset A)
    hw (fun v => mul_nonneg (hw v) (mul_nonneg hc (hcost v)))
  have hweight : (∑ v : A, w v) = 1 := hwsum
  rw [hweight, Real.sqrt_one, one_mul] at hcs
  have hsum : (∑ v : A, w v * (c * cost v)) = c * (∑ v : A, w v * cost v) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [hsum] at hcs
  calc
    (∑ v : A, w v * ((∑ S ∈ U, L v S) / (Nat.choose n k : ℝ))) ≤
        Real.sqrt (c * (∑ v : A, w v * cost v)) := hbound.trans hcs
    _ ≤ Real.sqrt (c * d) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbudget hc)
    _ = Real.sqrt (2 * Real.log 2 * d * k / n) := by
      congr 1
      dsimp [c]
      ring

end UniqueGames.KhotMoshkovitz
