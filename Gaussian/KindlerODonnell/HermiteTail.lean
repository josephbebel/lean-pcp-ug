import Gaussian.KindlerODonnell.Subadditivity
import Gaussian.KindlerODonnell.HermiteFormula

/-!
# Kindler–O'Donnell §2.4: the Gaussian Hermite tail bound (Theorems 2.9 and 1.3)

This file proves the Hermite tail bound of G. Kindler and R. O'Donnell, *Gaussian noise
sensitivity and Fourier tails* (Theorem 2.9 and its restatement Theorem 1.3): a Boolean function
on Gaussian space has Hermite weight `Ω(Var[f]/√k)` above degree `k`.

## Main results

* Inequalities (5), (6) of the proof of Theorem 2.9: `one_sub_cos_two_pow_ge`, `one_sub_cos_pow_le`.
* The core step of the proof of Theorem 2.9: `hermiteTail_ge_of_eps`
  (for `ε = π/(4m)`, `W^{>⌊1/(4ε²)⌋}[f] ≥ (2/(3π)) ε Var[f]`).
* Theorem 2.9: `hermiteTail_ge` (`∃ c > 0`, `W^{>k}[f] ≥ c · Var[f]/√k`).
* Theorem 1.3: `hermiteTail_ge_of_var_ge`.
* `gaussian_bourgain_form`: Theorem 2.9 in the statement form of
  `Invariance.FKMW.Applications.gaussian_bourgain`, which is proved from it.

`Gaussian/KindlerODonnell/ERRATA.md` (proof of Theorem 2.9): the paper says the left side
`∑_{j > 1/(4ε²)} (1 - cos^j ε) W^j[f]` "is clearly at most `W^{>4/ε²}[f]`"; it is at most
`W^{>1/(4ε²)}[f]` (the threshold `4/ε²` is larger, so the stated inequality goes the wrong way).
The conclusion `Ω(Var/√k)` is unaffected: `hermiteTail_ge_of_eps`
uses the corrected threshold `⌊1/(4ε²)⌋`.

## Implementation notes

The proof uses Theorem 1.1 with `ℓ = 2` (`rotSens_mul_le`) and Theorem 2.5 (`rotSens_ge_var`)
from `Gaussian.KindlerODonnell.Subadditivity`, and formula (3) (`rotSens_eq_tsum`) with
`hermiteTail_eq_tsum_weight` from `Gaussian.KindlerODonnell.HermiteFormula`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace Gaussian.KindlerODonnell
section

/-- Second-order Bonferroni bound: `(1 - t)^j ≤ 1 - j t + (j(j-1)/2) t²` for `t ∈ [0, 1]`. -/
lemma one_sub_pow_le_bonferroni (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (j : ℕ) :
    (1 - t) ^ j ≤ 1 - j * t + (j * (j - 1) / 2) * t ^ 2 := by
  induction j with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ 1 - t := by linarith
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (1 - t) ^ (n + 1) = (1 - t) * (1 - t) ^ n := by ring
      _ ≤ (1 - t) * (1 - n * t + (n * (n - 1) / 2) * t ^ 2) :=
          mul_le_mul_of_nonneg_left ih h1
      _ ≤ 1 - ((n + 1 : ℕ) : ℝ) * t + (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2) * t ^ 2 := by
          have hnn : (0 : ℝ) ≤ n * (n - 1) := by
            rcases n with _ | n
            · simp
            · push_cast; nlinarith
          push_cast
          nlinarith [mul_nonneg hnn (pow_nonneg ht0 3)]

/-- The arithmetic core of (5): with `s = ε²`, `t = 1 - cos 2ε ∈ [2s - (5/6)s², 2s]` and
`j s ≤ 1/4`, the Bonferroni lower bound `j t - j(j-1)t²/2` is at least `(3/2) j s`. -/
lemma bonferroni_arith (s t J : ℝ) (hs : 0 ≤ s) (hJ : 1 ≤ J) (hJs : J * s ≤ 1 / 4)
    (htl : 2 * s - 5 / 6 * s ^ 2 ≤ t) (htu : t ≤ 2 * s) :
    3 / 2 * J * s ≤ J * t - (J * (J - 1) / 2) * t ^ 2 := by
  have ht0 : 0 ≤ t := by nlinarith
  have hJ1 : 0 ≤ J - 1 := by linarith
  have hsq : t ^ 2 ≤ 4 * s ^ 2 := by nlinarith
  have h1 : (J - 1) * t ^ 2 ≤ (J - 1) * (4 * s ^ 2) := mul_le_mul_of_nonneg_left hsq hJ1
  have h2 : (J - 1) * (4 * s ^ 2) ≤ s - 4 * s ^ 2 := by nlinarith
  have h3 : 3 / 2 * s ≤ t - (J - 1) / 2 * t ^ 2 := by nlinarith
  have h4 : J * (3 / 2 * s) ≤ J * (t - (J - 1) / 2 * t ^ 2) :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  nlinarith

/-- Inequality (5): for `0 ≤ ε` and `j ε² ≤ 1/4`,
`½ (1 - cos^j(2ε)) ≥ (3/4) j ε²`.

(The paper argues via `cos x ≤ exp(-x²/2)`; here we use `Real.cos_bound` and a second-order
Bonferroni bound instead, which needs `2ε ≤ 1`, automatic from the product bound when `j ≥ 1`.) -/
theorem one_sub_cos_two_pow_ge (ε : ℝ) (hε0 : 0 ≤ ε) (j : ℕ)
    (hj : (j : ℝ) * ε ^ 2 ≤ 1 / 4) :
    3 / 4 * j * ε ^ 2 ≤ (1 - Real.cos (2 * ε) ^ j) / 2 := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp
  have hJ : (1 : ℝ) ≤ j := by exact_mod_cast hjpos
  have hs : ε ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg ε]
  have h2ε : |2 * ε| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  have hcb := Real.cos_bound h2ε
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * ε)] at hcb
  have hcos_up : Real.cos (2 * ε) ≤ 1 - 2 * ε ^ 2 + 5 / 6 * (ε ^ 2) ^ 2 := by
    have := (abs_le.mp hcb).2
    nlinarith
  have hcos_lo : 1 - 2 * ε ^ 2 ≤ Real.cos (2 * ε) := by
    have := Real.one_sub_sq_div_two_le_cos (x := 2 * ε)
    nlinarith
  set t := 1 - Real.cos (2 * ε) with ht
  have hc : Real.cos (2 * ε) = 1 - t := by rw [ht]; ring
  have hB := one_sub_pow_le_bonferroni t (by nlinarith) (by nlinarith) j
  rw [← hc] at hB
  have hA := bonferroni_arith (ε ^ 2) t j (sq_nonneg ε) hJ hj (by nlinarith) (by nlinarith)
  nlinarith

/-- Inequality (6): for `0 ≤ ε ≤ π/4`, `1 - cos^j ε ≤ ½ j ε²`. -/
theorem one_sub_cos_pow_le (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ Real.pi / 4) (j : ℕ) :
    1 - Real.cos ε ^ j ≤ 1 / 2 * j * ε ^ 2 := by
  have hε1' : ε ≤ 1 := by linarith [Real.pi_lt_four]
  have hlo : 1 - ε ^ 2 / 2 ≤ Real.cos ε := Real.one_sub_sq_div_two_le_cos
  have h0 : 0 ≤ 1 - ε ^ 2 / 2 := by nlinarith
  have hpow : (1 - ε ^ 2 / 2) ^ j ≤ Real.cos ε ^ j := pow_le_pow_left₀ h0 hlo j
  have hbern : 1 + (j : ℝ) * (-(ε ^ 2 / 2)) ≤ (1 + -(ε ^ 2 / 2)) ^ j :=
    one_add_mul_le_pow (by nlinarith) j
  have : (1 + -(ε ^ 2 / 2)) = 1 - ε ^ 2 / 2 := by ring
  rw [this] at hbern
  nlinarith

/-- `W^{>k}[f]` is antitone in the threshold `k`. -/
lemma hermiteTail_antitone (d : ℕ) (f : (Fin d → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi d))
    {k K : ℕ} (hkK : k ≤ K) : hermiteTail d f K ≤ hermiteTail d f k := by
  show Gaussian.Hermite.highDegreeCoeffMass (n := d) K f ≤ Gaussian.Hermite.highDegreeCoeffMass (n := d) k f
  unfold Gaussian.Hermite.highDegreeCoeffMass
  refine (Gaussian.Hermite.summable_highDegreeCoeffMass (n := d) K f hf).tsum_le_tsum (fun α => ?_)
    (Gaussian.Hermite.summable_highDegreeCoeffMass (n := d) k f hf)
  split_ifs <;> first | exact le_rfl | positivity | omega

/-- The summation bookkeeping of the proof of Theorem 2.9: from `∑ B ≤ ∑ A` (inequality (4)),
`A_j - C_j ≤ (2/3) B_j` (from (5), (6)) and `C_j ≤ T_j`, deduce `(1/3) ∑ B ≤ ∑ T`. -/
lemma tsum_split_core (A B C T : ℕ → ℝ) (hA : Summable A) (hB : Summable B) (hC : Summable C)
    (hT : Summable T) (hBA : ∑' j, B j ≤ ∑' j, A j) (hACB : ∀ j, A j - C j ≤ 2 / 3 * B j)
    (hCT : ∀ j, C j ≤ T j) :
    1 / 3 * ∑' j, B j ≤ ∑' j, T j := by
  have h1 : ∑' j, (A j - C j) ≤ ∑' j, 2 / 3 * B j :=
    (hA.sub hC).tsum_le_tsum hACB (hB.mul_left _)
  rw [hA.tsum_sub hC, tsum_mul_left] at h1
  have h2 : ∑' j, C j ≤ ∑' j, T j := hC.tsum_le_tsum hCT hT
  linarith

/-- Core of the proof of Theorem 2.9 (with the corrected threshold, see `Gaussian/KindlerODonnell/ERRATA.md`):
for `ε = π/(4m)`, `m ≥ 1`, `W^{>⌊1/(4ε²)⌋}[f] ≥ (2/(3π)) · ε · Var[f]`. -/
theorem hermiteTail_ge_of_eps (d : ℕ) (f : (Fin d → ℝ) → ℝ) (hf : Measurable f)
    (hb : IsBooleanValued f) (m : ℕ) (hm : 1 ≤ m) :
    2 / (3 * Real.pi) * (Real.pi / (4 * m)) * gaussVar d f ≤
      hermiteTail d f ⌊1 / (4 * (Real.pi / (4 * m)) ^ 2)⌋₊ := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  set ε := Real.pi / (4 * m) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ Real.pi / 4 := by
    rw [hε, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2ε : 2 * ε = Real.pi / (2 * m) := by
    rw [hε]
    field_simp
    ring
  have hmem := Invariance.FKMW.Applications.boolean_memLp_two f hf hb
  have hW : HasSum (hermiteWeight d f) 1 := by
    have := tsum_hermiteWeight d f hmem
    rwa [Invariance.FKMW.Applications.boolean_integral_sq f hb] at this
  have hW0 : ∀ j, 0 ≤ hermiteWeight d f j := hermiteWeight_nonneg d f
  have hc1 : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc2 : 0 ≤ Real.cos (2 * ε) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hfac (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (j : ℕ) : 0 ≤ 1 - c ^ j ∧ 1 - c ^ j ≤ 1 :=
    ⟨by linarith [pow_le_one₀ (n := j) hc0 hc1], by linarith [pow_nonneg hc0 j]⟩
  set K := ⌊1 / (4 * ε ^ 2)⌋₊ with hK
  set A : ℕ → ℝ := fun j => (1 - Real.cos ε ^ j) * hermiteWeight d f j with hAdef
  set B : ℕ → ℝ := fun j => 1 / 2 * ((1 - Real.cos (2 * ε) ^ j) * hermiteWeight d f j) with hBdef
  set C : ℕ → ℝ := fun j => if (j : ℝ) * ε ^ 2 ≤ 1 / 4 then 0 else A j with hCdef
  set T : ℕ → ℝ := fun j => if K < j then hermiteWeight d f j else 0 with hTdef
  have hA : ∀ j, 0 ≤ A j ∧ A j ≤ hermiteWeight d f j := fun j => by
    obtain ⟨h0, h1⟩ := hfac _ hc1 (Real.cos_le_one _) j
    exact ⟨mul_nonneg h0 (hW0 j), by nlinarith [hW0 j]⟩
  have hB : ∀ j, 0 ≤ B j ∧ B j ≤ hermiteWeight d f j := fun j => by
    obtain ⟨h0, h1⟩ := hfac _ hc2 (Real.cos_le_one _) j
    simp only [hBdef]
    exact ⟨mul_nonneg (by norm_num) (mul_nonneg h0 (hW0 j)), by nlinarith [hW0 j]⟩
  have hC : ∀ j, 0 ≤ C j ∧ C j ≤ hermiteWeight d f j := fun j => by
    simp only [hCdef]
    split_ifs
    · exact ⟨le_rfl, hW0 j⟩
    · exact hA j
  have hT : ∀ j, 0 ≤ T j ∧ T j ≤ hermiteWeight d f j := fun j => by
    simp only [hTdef]
    split_ifs
    · exact ⟨hW0 j, le_rfl⟩
    · exact ⟨le_rfl, hW0 j⟩
  have sA : Summable A := Summable.of_nonneg_of_le (fun j => (hA j).1) (fun j => (hA j).2) hW.summable
  have sB : Summable B := Summable.of_nonneg_of_le (fun j => (hB j).1) (fun j => (hB j).2) hW.summable
  have sC : Summable C := Summable.of_nonneg_of_le (fun j => (hC j).1) (fun j => (hC j).2) hW.summable
  have sT : Summable T := Summable.of_nonneg_of_le (fun j => (hT j).1) (fun j => (hT j).2) hW.summable
  -- Formula (3) at `ε` and `2ε`.
  have hRS1 : rotSens d f ε = 1 / 2 * ∑' j, A j := rotSens_eq_tsum d f hf hb ε
  have hRS2 : rotSens d f (2 * ε) = ∑' j, B j := by
    rw [rotSens_eq_tsum d f hf hb (2 * ε), hBdef, tsum_mul_left]
  -- Inequality (4): Theorem 1.1 with `ℓ = 2`.
  have h4 : ∑' j, B j ≤ ∑' j, A j := by
    have := rotSens_mul_le d f hf ε 2
    push_cast at this
    rw [hRS1, hRS2] at this
    linarith
  -- Splitting at `j ε² ≤ 1/4` using (5) and (6).
  have hACB : ∀ j, A j - C j ≤ 2 / 3 * B j := by
    intro j
    by_cases hj : (j : ℝ) * ε ^ 2 ≤ 1 / 4
    · have h5 := one_sub_cos_two_pow_ge ε hε0.le j hj
      have h6 := one_sub_cos_pow_le ε hε0.le hε1 j
      have e5 := mul_le_mul_of_nonneg_right h5 (hW0 j)
      have e6 := mul_le_mul_of_nonneg_right h6 (hW0 j)
      simp only [hAdef, hBdef, hCdef, hj, ↓reduceIte, sub_zero]
      nlinarith
    · simp only [hCdef, hj, ↓reduceIte, sub_self]
      nlinarith [(hB j).1]
  have hCT : ∀ j, C j ≤ T j := by
    intro j
    by_cases hj : (j : ℝ) * ε ^ 2 ≤ 1 / 4
    · simp only [hCdef, hj, ↓reduceIte]
      exact (hT j).1
    · have hKj : K < j := by
        rw [hK, Nat.floor_lt (by positivity), div_lt_iff₀ (by positivity)]
        nlinarith [not_le.mp hj]
      simp only [hCdef, hTdef, hj, hKj, ↓reduceIte]
      exact (hA j).2
  have key := tsum_split_core A B C T sA sB sC sT h4 hACB hCT
  -- Theorem 2.5 at `2ε = π/(2m)`.
  have hvar := rotSens_ge_var d f hf hb m hm
  rw [← h2ε, hRS2] at hvar
  have htail : hermiteTail d f K = ∑' j, T j := hermiteTail_eq_tsum_weight d f hmem K
  rw [htail]
  have heq : 2 / (3 * Real.pi) * ε * gaussVar d f = 1 / 3 * (2 * ε / Real.pi * gaussVar d f) := by
    field_simp
  rw [heq]
  linarith

/-- **Theorem 2.9.** There is a universal `c > 0` such that for every measurable
`f : ℝ^d → {-1, 1}` and every `k ∈ ℕ`, `W^{>k}[f] ≥ c · Var[f] / √k`.
(For `k = 0` the right side is `0` by the convention `x / 0 = 0`.)

Proof: for `k ≥ 1` take `m = ⌈2√k⌉`, so `⌊1/(4ε²)⌋ = ⌊4m²/π²⌋ ≥ k` and `6m ≤ 18√k`;
the constant is `c = 1/18`. -/
theorem hermiteTail_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ (d k : ℕ) (f : (Fin d → ℝ) → ℝ), Measurable f → IsBooleanValued f →
      c * gaussVar d f / Real.sqrt k ≤ hermiteTail d f k := by
  refine ⟨1 / 18, by norm_num, fun d k f hf hb => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [hermiteTail_nonneg]
  have hmem := Invariance.FKMW.Applications.boolean_memLp_two f hf hb
  have hvar0 : 0 ≤ gaussVar d f := by
    rw [gaussVar_eq_hermiteTail_zero d f hmem]
    exact hermiteTail_nonneg _ _ _
  have hpi := Real.pi_pos
  have hsk : 1 ≤ Real.sqrt k := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hk
  set m := ⌈2 * Real.sqrt k⌉₊ with hmdef
  have hmge : 2 * Real.sqrt k ≤ m := Nat.le_ceil _
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hmle : (m : ℝ) ≤ 3 * Real.sqrt k := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * Real.sqrt k by positivity)
    rw [← hmdef] at this
    linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hcore := hermiteTail_ge_of_eps d f hf hb m hm1
  have hKk : k ≤ ⌊1 / (4 * (Real.pi / (4 * m)) ^ 2)⌋₊ := by
    apply Nat.le_floor
    have h1 : 1 / (4 * (Real.pi / (4 * m)) ^ 2) = 4 * (m : ℝ) ^ 2 / Real.pi ^ 2 := by
      field_simp
    rw [h1, le_div_iff₀ (by positivity)]
    have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
    have hm2 : 4 * (k : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four]
    nlinarith [mul_le_mul_of_nonneg_left hpi2 hk0]
  have hmono := hermiteTail_antitone d f hmem hKk
  have heq : 2 / (3 * Real.pi) * (Real.pi / (4 * m)) * gaussVar d f =
      gaussVar d f / (6 * m) := by
    field_simp
    ring
  rw [heq] at hcore
  have hlast : 1 / 18 * gaussVar d f / Real.sqrt k ≤ gaussVar d f / (6 * m) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-- **Theorem 1.3.** If `Var[f] ≥ v` then `W^{>k}[f] ≥ c · v / √k`, `c` universal.
(The paper's "`Var[f] ≥ Ω(1)` ⇒ tail `≥ Ω(1/√k)`", with the dependence on `v` made explicit.) -/
theorem hermiteTail_ge_of_var_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ (v : ℝ) (d k : ℕ) (f : (Fin d → ℝ) → ℝ), Measurable f →
      IsBooleanValued f → v ≤ gaussVar d f → c * v / Real.sqrt k ≤ hermiteTail d f k := by
  obtain ⟨c, hc, h⟩ := hermiteTail_ge
  refine ⟨c, hc, fun v d k f hf hb hv => le_trans ?_ (h d k f hf hb)⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv hc.le) (Real.sqrt_nonneg _)

/-- Theorem 2.9 in the statement form of `Invariance.FKMW.Applications.gaussian_bourgain`
(Bourgain's Gaussian tail bound), which is derived from it. -/
theorem gaussian_bourgain_form :
    ∃ c : ℝ, 0 < c ∧ ∀ (n k : ℕ), 1 ≤ k → ∀ g : (Fin n → ℝ) → ℝ, Measurable g →
      (∀ x, g x = 1 ∨ g x = -1) →
        c * ((1 - hermiteCoeff g 0 ^ 2) / Real.sqrt k) ≤
          1 - ∑ α ∈ Gaussian.Hermite.lowDegreeMultiIndexFinset n k, hermiteCoeff g α ^ 2 := by
  obtain ⟨c, hc, h⟩ := hermiteTail_ge
  refine ⟨c, hc, fun n k _ g hg hb => ?_⟩
  rw [Invariance.FKMW.Applications.one_sub_low_sum_eq_highDegreeCoeffMass k g hg hb]
  have hvar : gaussVar n g = 1 - hermiteCoeff g 0 ^ 2 := by
    rw [gaussVar, Invariance.FKMW.Applications.boolean_integral_sq g hb, hermiteCoeff_zero_eq_integral]
  have := h n k g hg hb
  rwa [hvar, mul_div_assoc] at this

end
end Gaussian.KindlerODonnell
