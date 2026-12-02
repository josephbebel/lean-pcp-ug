import UniqueGames.KhotMoshkovitz.Constraint.JointLaw

/-!
# Lemma 5.1 for all constraint-test parameters `0 < β ≤ 2`

Reference: Khot–Moshkovitz, *Candidate Hard Unique Game*, §5, Lemma 5.1.

Using the joint law of `UniqueGames.KhotMoshkovitz.Constraint.JointLaw`, the constraint test on a
real-code encoding reduces to the low boundary test, which gives Lemma 5.1 with no restriction of
the form `β √k ≤ 1`. The assumptions on the distribution of local assignments are those of the
paper's equation (10): each assignment gives the constraint value `-1` or `k`, and the value `k`
has probability at most `1 / (k + 1)`.
-/

open MeasureTheory ProbabilityTheory

namespace UniqueGames.KhotMoshkovitz

noncomputable section

/-- For a `±1` assignment `σ`, a unit vector `v` and `0 < β ≤ 2`, the real code `realCode σ` fails
the constraint test in direction `v` with probability at most `24 β |⟨σ, v⟩|`. -/
theorem constraintRejectProb_realCode_le_physical (n : ℕ) (v σ : Fin n → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hv : (linearFormVar v : ℝ) = 1)
    {β : ℝ} (hβ0 : 0 < β) (hβ2 : β ≤ 2) :
    constraintRejectProb n v β (realCode σ) ≤ 24 * β * |∑ l, σ l * v l| := by
  set m := ∑ l, σ l * v l with hm
  by_cases hm0 : m = 0
  · rw [constraintRejectProb_realCode_of_inner_eq_zero n v σ β hm0]
    positivity
  have hn : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst n
    change (∑ i : Fin 0, (v i) ^ 2) = 1 at hv
    simp at hv
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hvar : (linearFormVar σ : ℝ) = n := by
    rw [linearFormVar_of_pm σ hσ]
    simp
  have hm2 : m ^ 2 ≤ (n : ℝ) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ σ v
    change m ^ 2 ≤ (linearFormVar σ : ℝ) * (linearFormVar v : ℝ) at h
    rw [hvar, hv, mul_one] at h
    exact h
  let α := β ^ 2 * m ^ 2 / (2 * n)
  have hα0 : 0 < α := div_pos (mul_pos (sq_pos_of_pos hβ0) (sq_pos_of_ne_zero hm0))
    (by positivity)
  have hscale : 2 * α * (linearFormVar σ : ℝ) = β ^ 2 * m ^ 2 := by
    rw [hvar]
    dsimp only [α]
    field_simp
  have hα2 : α ≤ 2 := by
    dsimp only [α]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * n)).2
    have hβsq : β ^ 2 ≤ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hm2 (sq_nonneg β)]
  rw [constraintRejectProb_eq_lowBoundary v σ hv hβ0.le hβ2 hα0.le hα2 hscale]
  unfold lowBoundaryRejectProb correlatedRejectProb
  rw [gaussianNoiseStability_realCode n (1 - α) σ hσ]
  have hαn : α * (n : ℝ) = β ^ 2 * m ^ 2 / 2 := by
    rw [hvar] at hscale
    linarith
  have hs : Real.sqrt (α * n) ≤ β * |m| := by
    calc
      Real.sqrt (α * n) ≤ Real.sqrt ((β * |m|) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [hαn, mul_pow, sq_abs]
        nlinarith [mul_nonneg (sq_nonneg β) (sq_nonneg m)]
      _ = β * |m| := Real.sqrt_sq (by positivity)
  calc
    _ ≤ 24 * Real.sqrt (α * n) := oneDim_reject_le n hn hα0
    _ ≤ 24 * β * |m| := by nlinarith

/-- If a weighted family of `±1` assignments has average absolute constraint value at most `2`,
as equation (10) gives, then the weighted average rejection probability of the constraint test is
at most `48 β / √k`, for every `0 < β ≤ 2`. -/
theorem constraint_average_le_physical {ι : Type*} [Fintype ι] {n k : ℕ}
    (C : Constraint n k) (hk : 1 ≤ k) {β : ℝ} (hβ0 : 0 < β) (hβ2 : β ≤ 2)
    (p : ι → ℝ) (hp : ∀ a, 0 ≤ p a) (σ : ι → Fin n → ℝ)
    (hσ : ∀ a i, σ a i = 1 ∨ σ a i = -1)
    (hval : ∑ a, p a * |C.value (σ a)| ≤ 2) :
    ∑ a, p a * constraintRejectProb n C.dir β (realCode (σ a)) ≤
      48 * β / Real.sqrt k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
  have hterm : ∀ a, p a * constraintRejectProb n C.dir β (realCode (σ a)) ≤
      (24 * β / Real.sqrt k) * (p a * |C.value (σ a)|) := by
    intro a
    have h := mul_le_mul_of_nonneg_left
      (constraintRejectProb_realCode_le_physical n C.dir (σ a) (hσ a)
        (C.linearFormVar_dir hk) hβ0 hβ2) (hp a)
    rw [C.inner_dir, abs_div, abs_of_pos hsk] at h
    calc
      _ ≤ p a * (24 * β * (|C.value (σ a)| / Real.sqrt k)) := h
      _ = _ := by ring
  calc
    _ ≤ ∑ a, (24 * β / Real.sqrt k) * (p a * |C.value (σ a)|) :=
      Finset.sum_le_sum (fun a _ => hterm a)
    _ = (24 * β / Real.sqrt k) * ∑ a, p a * |C.value (σ a)| :=
      (Finset.mul_sum ..).symm
    _ ≤ (24 * β / Real.sqrt k) * 2 :=
      mul_le_mul_of_nonneg_left hval (by positivity)
    _ = 48 * β / Real.sqrt k := by ring

/-- Lemma 5.1 of Khot–Moshkovitz: there is `C₀ > 0` such that for every constraint `C` on
`k ≥ 1` variables, every `0 < β ≤ 2`, and every probability distribution `p` on `±1`
assignments `σ a` whose constraint value is always `-1` or `k` and equals `k` with probability at
most `1 / (k + 1)`, the average rejection probability of the constraint test on `realCode (σ a)`
is at most `C₀ β / √k`. In the paper this distribution comes from the Lasserre solution
(equation (10)); here its properties are hypotheses. -/
theorem lemma_5_1 :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (n k : ℕ) (C : Constraint n k), 1 ≤ k →
        ∀ β : ℝ, 0 < β → β ≤ 2 →
          ∀ (ι : Type) [Fintype ι] (p : ι → ℝ) (σ : ι → Fin n → ℝ),
            (∀ a, 0 ≤ p a) → (∑ a, p a = 1) →
            (∀ a i, σ a i = 1 ∨ σ a i = -1) →
            (∀ a, C.value (σ a) = -1 ∨ C.value (σ a) = (k : ℝ)) →
            (∑ a, p a * (if C.value (σ a) = (k : ℝ) then (1 : ℝ) else 0) ≤ 1 / (k + 1)) →
              ∑ a, p a * constraintRejectProb n C.dir β (realCode (σ a))
                ≤ C₀ * β / Real.sqrt k := by
  refine ⟨48, by norm_num, ?_⟩
  intro n k C hk β hβ0 hβ2 ι _inst p σ hp hp1 hσ hsupport hrare
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpt : ∀ a : ι, |C.value (σ a)| =
      1 + ((k : ℝ) - 1) * (if C.value (σ a) = (k : ℝ) then (1 : ℝ) else 0) := by
    intro a
    rcases hsupport a with h | h
    · have hne : ¬ ((-1 : ℝ) = (k : ℝ)) := by linarith
      rw [h, ite_eq_right hne]
      norm_num
    · rw [h, ite_eq_left rfl, abs_of_pos hk0]
      ring
  have hval : ∑ a, p a * |C.value (σ a)| ≤ 2 := by
    have hrw : ∀ a : ι, p a * |C.value (σ a)| =
        p a + ((k : ℝ) - 1) *
          (p a * (if C.value (σ a) = (k : ℝ) then (1 : ℝ) else 0)) := by
      intro a
      rw [hpt a]
      ring
    rw [Finset.sum_congr rfl (fun a _ => hrw a), Finset.sum_add_distrib,
      ← Finset.mul_sum, hp1]
    have hmul := mul_le_mul_of_nonneg_left hrare (sub_nonneg.mpr hk1)
    have hfrac : ((k : ℝ) - 1) * (1 / ((k : ℝ) + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith)]
      linarith
    linarith
  exact constraint_average_le_physical C hk hβ0 hβ2 p hp σ hσ hval

end

end UniqueGames.KhotMoshkovitz
