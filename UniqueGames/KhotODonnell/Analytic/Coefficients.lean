import Boolean.Cube.Basic

/-!
# The spectrum of the Khot–O'Donnell negative probability operator `A_ε`

Reference: Khot–O'Donnell, *SDP gaps and UGC-hardness for Max-Cut-Gain*, §5, the theorem comparing
the Davie–Reeds operator `R_{1-ε}` with a negative probability operator `A_ε`.

Khot–O'Donnell replace the Davie–Reeds operator `R_{1-ε}` by an operator that is actually a
*negative probability operator* — the shape a `MaxCutGain` instance must have — namely

  `A_ε = -(p · T_1 + (1-p) · T_{-1/2})`,   `p = 1/3 - 2ε/3`

(from the proof of that theorem).  Since `T_ρ` is diagonal in the Fourier basis with
eigenvalue `ρ^{|S|}`, so is `A_ε`:

  `⟨f, A_ε g⟩ = ∑_S c_{|S|} · f̂(S) · ĝ(S)`,   `c_d = -(p · 1^d + (1-p) · (-1/2)^d)`.

This file proves the numerical facts about the `c_d` that the paper checks: `c_1 = ε`,
`c_d ≤ c_3 = -(1/4 - 3ε/4)` for `d ≠ 1`, and `-1 ≤ c_d`. They are what the argument uses:

* `c_1 = ε > 0` is the *only* positive eigenvalue, so `A_ε` rewards the level-1 part and penalizes
  everything else.  This is what makes dictators optimal.
* `c_0 = -1 < 0` means constants are penalized rather than rewarded, so no folding is needed in the
  reduction, unlike the Max-Cut reduction of Khot–Kindler–Mossel–O'Donnell.

The operator itself, and the identity `⟨χ_S, A_ε χ_T⟩ = if S = T then c_{|S|} else 0` (whose
vanishing off-diagonal is what makes completeness survive an outer game of value only `1/2`), are
in `UniqueGames.KhotODonnell.Analytic.NegProbOperator`.
-/

namespace UniqueGames.KhotODonnell

/-- The mixing weight `p = 1/3 - 2ε/3` of the operator `A_ε`, chosen so that `c_1 = ε`. -/
noncomputable def koP (eps : ℝ) : ℝ := 1 / 3 - 2 * eps / 3

/-- The level-`d` eigenvalue `c_d = -(p · 1^d + (1-p) · (-1/2)^d)` of `A_ε`. -/
noncomputable def koCoeff (eps : ℝ) (d : ℕ) : ℝ :=
  -(koP eps + (1 - koP eps) * (-(1 / 2) : ℝ) ^ d)

@[simp] lemma koCoeff_zero (eps : ℝ) : koCoeff eps 0 = -1 := by
  simp [koCoeff]

/-- `c_1 = ε`: the level-1 eigenvalue, and the only positive one. -/
@[simp] lemma koCoeff_one (eps : ℝ) : koCoeff eps 1 = eps := by
  simp [koCoeff, koP]; ring

/-- `c_3 = -(1/4 - 3ε/4)`, the extremal value among `d ≠ 1`. -/
lemma koCoeff_three (eps : ℝ) : koCoeff eps 3 = -(1 / 4 - 3 * eps / 4) := by
  simp [koCoeff, koP]; ring

/-- The elementary numerical fact behind `koCoeff_le`: `(-1/2)^d ≥ -1/8` for every `d ≠ 1`, with
equality exactly at `d = 3`. -/
lemma neg_half_pow_ge {d : ℕ} (hd : d ≠ 1) : -(1 / 8 : ℝ) ≤ (-(1 / 2) : ℝ) ^ d := by
  match d, hd with
  | 0, _ => norm_num
  | 1, hd => exact absurd rfl hd
  | 2, _ => norm_num
  | (k + 3), _ =>
      have habs : |(-(1 / 2) : ℝ) ^ (k + 3)| = (1 / 2 : ℝ) ^ (k + 3) := by
        rw [abs_pow]; norm_num
      have hmono : (1 / 2 : ℝ) ^ (k + 3) ≤ (1 / 2 : ℝ) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have : -|(-(1 / 2) : ℝ) ^ (k + 3)| ≤ (-(1 / 2) : ℝ) ^ (k + 3) := neg_abs_le _
      rw [habs] at this
      refine le_trans ?_ this
      have : (1 / 2 : ℝ) ^ 3 = 1 / 8 := by norm_num
      linarith [hmono, this]

/-- Every level other than `1` is penalized by at least `1/4 - 3ε/4`.  This is the paper's
`-1 ≤ c_d ≤ c_3 = -(1/4 - 3ε/4)` for `d ≠ 1`. -/
lemma koCoeff_le {eps : ℝ} (heps : 0 ≤ eps) {d : ℕ} (hd : d ≠ 1) :
    koCoeff eps d ≤ -(1 / 4 - 3 * eps / 4) := by
  have hpow := neg_half_pow_ge (d := d) hd
  have hcoef : (1 : ℝ) - koP eps = (2 + 2 * eps) / 3 := by simp [koP]; ring
  -- `c_d ≤ c_3` reduces to `(1+ε)·(8·(-1/2)^d + 1) ≥ 0`.
  have key : (2 + 2 * eps) / 3 * (-(1 / 2) : ℝ) ^ d ≥ (2 + 2 * eps) / 3 * (-(1 / 8) : ℝ) := by
    apply mul_le_mul_of_nonneg_left hpow
    linarith
  simp only [koCoeff, koP]
  linarith

/-- Every eigenvalue is at least `-1`; the minimum `-1` is attained at `d = 0`. -/
lemma neg_one_le_koCoeff {eps : ℝ} (heps : 0 ≤ eps) (d : ℕ) :
    -1 ≤ koCoeff eps d := by
  have hp : koP eps ≤ 1 := by simp [koP]; linarith
  have hle : (-(1 / 2) : ℝ) ^ d ≤ 1 := by
    calc (-(1 / 2) : ℝ) ^ d ≤ |(-(1 / 2) : ℝ) ^ d| := le_abs_self _
      _ = (1 / 2 : ℝ) ^ d := by rw [abs_pow]; norm_num
      _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hnn : (0 : ℝ) ≤ 1 - koP eps := by linarith
  have : (1 - koP eps) * (-(1 / 2) : ℝ) ^ d ≤ (1 - koP eps) * 1 :=
    mul_le_mul_of_nonneg_left hle hnn
  simp only [koCoeff]
  linarith

/-- `c_1` is the unique positive eigenvalue: for `0 < ε < 1/3` every other level is strictly
negative. -/
lemma koCoeff_neg {eps : ℝ} (heps : 0 ≤ eps) (heps' : eps < 1 / 3) {d : ℕ} (hd : d ≠ 1) :
    koCoeff eps d < 0 :=
  lt_of_le_of_lt (koCoeff_le heps hd) (by linarith)

end UniqueGames.KhotODonnell
