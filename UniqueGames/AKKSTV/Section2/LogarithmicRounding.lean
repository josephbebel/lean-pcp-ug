import UniqueGames.AKKSTV.Section2.Lemma21
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The logarithmic guarantee in AKKSTV Theorem 2.4

The final parameter choice in the proof of Theorem 2.4 of Arora–Khot–Kolla–Steurer–Tulsiani–
Vishnoi (AKKSTV): round `log₂(λ/η)` upward and double it to obtain an even tensor order `t`.  This
turns `theorem_2_4` into the bound `1 − K (η/λ) log(λ/η)` with an absolute constant `K`
(`theorem_2_4_logarithmic`).  The case `η = 0`, where some labeling satisfies every constraint,
is `theorem_2_4_zero_defect`.
-/

namespace UniqueGames.AKKSTV

noncomputable section

/-- The tensor order for Theorem 2.4: for `0 < x ≤ 1/2`, `log₂(1/x) ≥ 1`, and there is a positive
even `t` with `t ≤ 4 log₂(1/x)` and `2^{−t/2} ≤ x`. -/
theorem exists_even_tensor_order {x : ℝ} (hx : 0 < x) (hxhalf : x ≤ 1 / 2) :
    1 ≤ Real.logb 2 (1 / x) ∧
      ∃ t : ℕ, 0 < t ∧ Even t ∧
        (t : ℝ) ≤ 4 * Real.logb 2 (1 / x) ∧
        (2 : ℝ) ^ (-(t : ℝ) / 2) ≤ x := by
  have hinv : (2 : ℝ) ≤ 1 / x := by
    rw [le_div_iff₀ hx]
    linarith
  have hq : 1 ≤ Real.logb 2 (1 / x) := by
    have h := Real.logb_le_logb_of_le (b := (2 : ℝ))
      (by norm_num) (by norm_num) hinv
    simp at h ⊢
    exact h
  let m := ⌈Real.logb 2 (1 / x)⌉₊
  have hmlo : Real.logb 2 (1 / x) ≤ (m : ℝ) := Nat.le_ceil _
  have hmhi : (m : ℝ) < Real.logb 2 (1 / x) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hmpos : 0 < m := by
    exact_mod_cast (show (0 : ℝ) < m by linarith)
  refine ⟨hq, 2 * m, by omega, ⟨m, by omega⟩, ?_, ?_⟩
  · push_cast
    linarith
  · have hexp : -((2 * m : ℕ) : ℝ) / 2 ≤ -Real.logb 2 (1 / x) := by
      push_cast
      linarith
    calc
      (2 : ℝ) ^ (-((2 * m : ℕ) : ℝ) / 2) ≤
          (2 : ℝ) ^ (-Real.logb 2 (1 / x)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = x := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num)
          (by norm_num) (by positivity : 0 < 1 / x)]
        simp

/-- **AKKSTV Theorem 2.4, logarithmic form.**

There is an absolute constant `K > 0` such that for every regular instance with scalar spectral
gap `0 < λ ≤ 2` and every vector labeling with defect `0 < η ≤ λ/2`, some labeling has value at
least `1 − K (η/λ) log(λ/η)`.  The tensor order `t` is chosen in the proof
(`exists_even_tensor_order`).  Running time is not modeled.
-/
theorem theorem_2_4_logarithmic :
    ∃ K : ℝ, 0 < K ∧
      ∀ {V : Type u} {Lab : Type v} {H : Type w} [Fintype V] [Fintype Lab]
        [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [DecidableEq Lab] [Nonempty Lab] [Nonempty V]
        (U : UGInstance V Lab) (L : SDP.VectorLabeling V Lab H) {lam : ℝ},
        HasUniformVertexMarginals U → 0 < lam → lam ≤ 2 →
        HasScalarSpectralGap U lam →
        0 < U.sdpDefect L → U.sdpDefect L ≤ lam / 2 →
        ∃ Λ : V → Lab,
          1 - K * (U.sdpDefect L / lam) * Real.log (lam / U.sdpDefect L) ≤
            U.value Λ := by
  obtain ⟨C, hC, hround⟩ := theorem_2_4
  refine ⟨(54 + 6 * C) / Real.log 2, by positivity, ?_⟩
  intro V Lab H _ _ _ _ _ _ _ U L lam hreg hlam hlam2 hgap heta hsmall
  let x := U.sdpDefect L / lam
  have hx : 0 < x := div_pos heta hlam
  have hxhalf : x ≤ 1 / 2 := by
    dsimp [x]
    rw [div_le_iff₀ hlam]
    linarith
  obtain ⟨hq, t, ht, heven, htbound, htail⟩ := exists_even_tensor_order hx hxhalf
  obtain ⟨Λ, hΛ⟩ := hround U L hreg hlam hgap t ht heven
  have heta2 : U.sdpDefect L ≤ 2 * x := by
    have h := mul_le_mul_of_nonneg_right hlam2 hx.le
    have heq : lam * x = U.sdpDefect L := by
      dsimp [x]
      field_simp
    rw [heq] at h
    exact h
  have hlinear : 2 * (t : ℝ) * x ≤ 8 * Real.logb 2 (1 / x) * x := by
    nlinarith [mul_le_mul_of_nonneg_right htbound hx.le]
  have hrem : C * (2 : ℝ) ^ (-(t : ℝ) / 2) ≤ C * x :=
    mul_le_mul_of_nonneg_left htail hC
  have hxq : x ≤ x * Real.logb 2 (1 / x) := by
    nlinarith [mul_le_mul_of_nonneg_left hq hx.le]
  have hcost :
      3 * U.sdpDefect L + 6 * (2 * (t : ℝ) * x +
        C * (2 : ℝ) ^ (-(t : ℝ) / 2)) ≤
      (54 + 6 * C) * x * Real.logb 2 (1 / x) := by
    nlinarith [mul_le_mul_of_nonneg_left hxq hC]
  have hlog : Real.logb 2 (1 / x) =
      Real.log (lam / U.sdpDefect L) / Real.log 2 := by
    simp [x, Real.logb]
  refine ⟨Λ, ?_⟩
  rw [mul_div_assoc (2 * (t : ℝ)) (U.sdpDefect L) lam] at hΛ
  change 1 - 3 * U.sdpDefect L -
    6 * (2 * (t : ℝ) * x + C * (2 : ℝ) ^ (-(t : ℝ) / 2)) ≤ U.value Λ at hΛ
  rw [hlog] at hcost
  dsimp [x] at hcost
  dsimp [x] at hΛ
  calc
    1 - (54 + 6 * C) / Real.log 2 * (U.sdpDefect L / lam) *
        Real.log (lam / U.sdpDefect L) =
      1 - (54 + 6 * C) * (U.sdpDefect L / lam) *
        (Real.log (lam / U.sdpDefect L) / Real.log 2) := by ring
    _ ≤ U.value Λ := by linarith only [hΛ, hcost]

/-- The zero-defect case of Theorem 2.4: on a regular instance with scalar spectral gap `λ > 0`,
a vector labeling with defect `0` yields a labeling of value `1`.  The same rounded labeling works
for every tensor order, so the error term `6C·2^{−t/2}` tends to zero without taking a limit of
labelings. -/
theorem theorem_2_4_zero_defect
    {V Lab H : Type*} [Fintype V] [Fintype Lab]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [DecidableEq Lab] [Nonempty Lab] [Nonempty V]
    (U : UGInstance V Lab) (L : SDP.VectorLabeling V Lab H) {lam : ℝ}
    (hreg : HasUniformVertexMarginals U) (hlam : 0 < lam)
    (hgap : HasScalarSpectralGap U lam) (heta : U.sdpDefect L = 0) :
    ∃ Λ : V → Lab, U.value Λ = 1 := by
  obtain ⟨C, _, hcor⟩ := corollary_2_3
  obtain ⟨Λ, hΛ⟩ := U.exists_labeling_ge_roundedValue L
  have hround := U.lemma_2_1_of_regular L hreg
  rw [heta] at hround
  have hbound (n : ℕ) :
      1 - 6 * C * (1 / 2 : ℝ) ^ (n + 1) ≤ U.value Λ := by
    have h := hcor U L hlam hgap (2 * (n + 1)) (by omega)
      ⟨n + 1, by omega⟩
    have hexp : -((2 * (n + 1) : ℕ) : ℝ) / 2 = -((n + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [heta, hexp, Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast] at h
    norm_num only [mul_zero, zero_div, zero_add] at h
    change globalRho L ≤ C * (1 / 2 : ℝ) ^ (n + 1) at h
    linarith only [h, hround, hΛ]
  have hpow : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1))
      Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp (Filter.tendsto_add_atTop_nat 1)
  have hlim : Filter.Tendsto (fun n : ℕ => 1 - 6 * C * (1 / 2 : ℝ) ^ (n + 1))
      Filter.atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hpow.const_mul (6 * C))
    simp only [mul_zero, sub_zero] at h
    exact h
  exact ⟨Λ, le_antisymm (U.value_le_one Λ)
    (le_of_tendsto hlim (Filter.Eventually.of_forall hbound))⟩

end

end UniqueGames.AKKSTV
