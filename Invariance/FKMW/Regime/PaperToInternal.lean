import Invariance.FKMW.Sigma.SideConditions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Finset

/-!
# Absorbing `δ` into the constant `I`

The invariance theorem of Filmus–Kindler–Mossel–Wimmer is stated under the assumptions

* `τ ≤ I_p^{-d} · δ^K` and `I_p^d / δ^K ≤ n`,

while several lemmas of its proof (those about `sigmaPaper`) assume the simpler conditions

* `τ ≤ I^{-d}` and `I^d ≤ n`.

This file shows that the first pair implies the second for `I := I_p · δ^(-K/d)`
(`IOfPaperRegime`), and that `I ≥ I_p` when `0 < δ ≤ 1`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open CubeGaussian

/-! ### The constant `I = I_p · δ^(-K/d)` -/

/-- The constant `I := I_p · δ^(-K/d)` (a `Real.rpow`). For `d > 0` it turns the assumptions
`τ ≤ I_p^{-d} δ^K` and `n ≥ I_p^d / δ^K` into `τ ≤ I^{-d}` and `I^d ≤ n`. -/
noncomputable def IOfPaperRegime (Ip δ K : ℝ) (d : ℕ) : ℝ :=
  Ip * δ ^ (-(K / (d : ℝ)))

lemma one_le_rpow_of_neg_div
    {δ K : ℝ} {d : ℕ}
    (hd_pos : 0 < d) (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1) (hK_nonneg : 0 ≤ K) :
    (1 : ℝ) ≤ δ ^ (-(K / (d : ℝ))) := by
  have hd_posR : 0 < (d : ℝ) := by exact_mod_cast hd_pos
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
  have ht_nonneg : 0 ≤ K / (d : ℝ) := div_nonneg hK_nonneg hd_posR.le
  -- Write `δ^(-t) = (δ^t)⁻¹` and use `δ^t ≤ 1`.
  set t : ℝ := K / (d : ℝ)
  have ht : 0 ≤ t := by simpa [t] using ht_nonneg
  have hδt_le_one : δ ^ t ≤ 1 := by
    -- monotone in the base for nonnegative exponents
    simpa [t] using (Real.rpow_le_rpow hδ_nonneg hδ_le_one ht)
  have hδt_pos : 0 < δ ^ t := by
    simpa using Real.rpow_pos_of_pos hδ_pos t
  have hinv_ge_one : (1 : ℝ) ≤ (δ ^ t)⁻¹ := by
    -- if `0 < a ≤ 1` then `1 ≤ a⁻¹`
    have : (1 : ℝ)⁻¹ ≤ (δ ^ t)⁻¹ :=
      (inv_le_inv₀ (by norm_num : (0 : ℝ) < 1) hδt_pos).2 hδt_le_one
    simpa using this
  have hneg' : δ ^ (-t) = (δ ^ t)⁻¹ := by
    simpa using (Real.rpow_neg (x := δ) (hx := hδ_nonneg) t)
  -- Rewrite `-t = -(K/d)`.
  have ht_simp : -t = (-(K / (d : ℝ))) := by
    simp [t]
  have hinv_ge_one' : (1 : ℝ) ≤ δ ^ (-t) := by
    simpa [hneg'.symm] using hinv_ge_one
  simpa [ht_simp] using hinv_ge_one'

lemma IOfPaperRegime_pos {Ip δ K : ℝ} {d : ℕ}
    (hIp : 0 < Ip) (hδ : 0 < δ) :
    0 < IOfPaperRegime Ip δ K d := by
  dsimp [IOfPaperRegime]
  have hpow : 0 < δ ^ (-(K / (d : ℝ))) := by
    simpa using Real.rpow_pos_of_pos hδ (-(K / (d : ℝ)))
  exact mul_pos hIp hpow

lemma IOfPaperRegime_rpow_neg_d
    {Ip δ K : ℝ} {d : ℕ}
    (hd_pos : 0 < d) (hIp : 0 ≤ Ip) (hδ : 0 ≤ δ) :
    (IOfPaperRegime Ip δ K d) ^ (-(d : ℝ)) =
      Ip ^ (-(d : ℝ)) * δ ^ K := by
  classical
  have hd_ne : (d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hd_pos)
  -- Expand the `I` definition and use `mul_rpow`.
  have hδ' : 0 ≤ δ ^ (-(K / (d : ℝ))) :=
    Real.rpow_nonneg hδ (-(K / (d : ℝ)))
  -- Simplify the `(δ^a)^b` term.
  have hpow :
      (δ ^ (-(K / (d : ℝ)))) ^ (-(d : ℝ)) = δ ^ K := by
    -- `(δ^a)^b = δ^(a*b)` for `δ ≥ 0`.
    have h :=
      (Real.rpow_mul (hx := hδ) (x := δ) (y := (-(K / (d : ℝ)))) (z := (-(d : ℝ)))).symm
    -- `(-(K/d)) * (-(d)) = K`.
    have hexp : (-(K / (d : ℝ))) * (-(d : ℝ)) = K := by
      field_simp [hd_ne]
    simpa [hexp] using h
  -- `(Ip * δ^a)^(-d) = Ip^(-d) * (δ^a)^(-d) = Ip^(-d) * δ^K`.
  simpa [IOfPaperRegime, hpow, mul_assoc, mul_left_comm, mul_comm] using
    (Real.mul_rpow (x := Ip) (y := δ ^ (-(K / (d : ℝ)))) (z := (-(d : ℝ))) hIp hδ')

lemma IOfPaperRegime_rpow_d
    {Ip δ K : ℝ} {d : ℕ}
    (hd_pos : 0 < d) (hIp : 0 ≤ Ip) (hδ : 0 ≤ δ) :
    (IOfPaperRegime Ip δ K d) ^ (d : ℝ) =
      Ip ^ (d : ℝ) / δ ^ K := by
  classical
  have hd_ne : (d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hd_pos)
  have hδ' : 0 ≤ δ ^ (-(K / (d : ℝ))) :=
    Real.rpow_nonneg hδ (-(K / (d : ℝ)))
  have hpow :
      (δ ^ (-(K / (d : ℝ)))) ^ (d : ℝ) = (δ ^ K)⁻¹ := by
    have h :=
      (Real.rpow_mul (hx := hδ) (x := δ) (y := (-(K / (d : ℝ)))) (z := (d : ℝ))).symm
    have hexp : (-(K / (d : ℝ))) * (d : ℝ) = -K := by
      field_simp [hd_ne]
    -- rewrite `δ^(-K)` as `(δ^K)⁻¹`
    have hneg : δ ^ (-K) = (δ ^ K)⁻¹ := by
      simpa using (Real.rpow_neg (x := δ) (hx := hδ) K)
    simpa [hexp, hneg] using h
  -- Combine, rewriting `* (δ^K)⁻¹` as `/ δ^K`.
  calc
    (IOfPaperRegime Ip δ K d) ^ (d : ℝ)
        = Ip ^ (d : ℝ) * (δ ^ K)⁻¹ := by
            simpa [IOfPaperRegime, hpow, mul_assoc, mul_left_comm, mul_comm] using
              (Real.mul_rpow (x := Ip) (y := δ ^ (-(K / (d : ℝ)))) (z := (d : ℝ)) hIp hδ')
    _ = Ip ^ (d : ℝ) / δ ^ K := by
          simp [div_eq_mul_inv]

lemma tau_le_rpow_neg_of_paperRegime
    {Ip δ K τ : ℝ} {d : ℕ}
    (hd_pos : 0 < d) (hIp : 0 ≤ Ip) (hδ : 0 ≤ δ)
    (hτ : τ ≤ Ip ^ (-(d : ℝ)) * δ ^ K) :
    τ ≤ (IOfPaperRegime Ip δ K d) ^ (-(d : ℝ)) := by
  simpa [IOfPaperRegime_rpow_neg_d (Ip := Ip) (δ := δ) (K := K) (d := d) hd_pos hIp hδ]
    using hτ

lemma rpow_d_le_of_paperRegime
    {Ip δ K : ℝ} {d : ℕ} {n : ℝ}
    (hd_pos : 0 < d) (hIp : 0 ≤ Ip) (hδ : 0 ≤ δ)
    (hn : Ip ^ (d : ℝ) / δ ^ K ≤ n) :
    (IOfPaperRegime Ip δ K d) ^ (d : ℝ) ≤ n := by
  simpa [IOfPaperRegime_rpow_d (Ip := Ip) (δ := δ) (K := K) (d := d) hd_pos hIp hδ]
    using hn

lemma le_IOfPaperRegime_of_le_one
    {Ip δ K : ℝ} {d : ℕ}
    (hd_pos : 0 < d) (hIp_nonneg : 0 ≤ Ip)
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1) (hK_nonneg : 0 ≤ K) :
    Ip ≤ IOfPaperRegime Ip δ K d := by
  have hpow_ge_one :
      (1 : ℝ) ≤ δ ^ (-(K / (d : ℝ))) :=
    one_le_rpow_of_neg_div (δ := δ) (K := K) (d := d)
      hd_pos hδ_pos hδ_le_one hK_nonneg
  -- Multiply `1 ≤ δ^...` by `Ip ≥ 0`.
  simpa [IOfPaperRegime, mul_assoc] using
    (mul_le_mul_of_nonneg_left hpow_ge_one hIp_nonneg)

lemma one_le_IOfPaperRegime_of_le_one
    {Ip δ K : ℝ} {d : ℕ}
    (hd_pos : 0 < d) (hIp : (1 : ℝ) ≤ Ip)
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1) (hK_nonneg : 0 ≤ K) :
    (1 : ℝ) ≤ IOfPaperRegime Ip δ K d := by
  have hIp_nonneg : 0 ≤ Ip := le_trans (by norm_num : (0 : ℝ) ≤ 1) hIp
  exact le_trans hIp (le_IOfPaperRegime_of_le_one (Ip := Ip) (δ := δ) (K := K) (d := d)
    hd_pos hIp_nonneg hδ_pos hδ_le_one hK_nonneg)

end

end

end

end Invariance.FKMW
