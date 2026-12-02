import Hardness.FourToOne.Prelim.Parameters

/-!
# Condition 3.9 at every admissible constant

`condition39AtOne C` inhabits the parameter relations of Condition 3.9 (Table 1 of TR26-179,
*On the Hardness of 4-to-1 Games with Perfect Completeness*) for every `C ≥ 40`, with zoom-in
dimension `q₀ = 1`, explicit thresholds `zoomOneTau C`, and `δ = exp(-log 2 / C)`.  Hence the
hypothesis `Condition39 C` is satisfiable for every `C ≥ 40`, including the large constants the
soundness argument requires.  At `C = 40` the witness has `ℓ₁ ≤ 2^22`
(`condition39AtOne_forty_small`).
-/

noncomputable section
namespace Hardness.FourToOne

/-- Explicit thresholds `τᵢ = exp(-(C+1)^(3-i))` for the two recursion steps at `q₀ = 1`. -/
def zoomOneTau (C : ℝ) (i : ℕ) : ℝ := Real.exp (-((C+1)^(3-i)))

/-- The Table 1 recursion `τ_{i-1} ≤ C⁻¹ τ_i^C` for the thresholds `zoomOneTau`. -/
theorem zoomOneTau_rec {C : ℝ} (hC : 40 ≤ C) (i : ℕ) (hi : 1 ≤ i) (hit : i ≤ 2) :
    zoomOneTau C (i-1) ≤ C⁻¹ * (zoomOneTau C i)^C := by
  have hCpos : 0 < C := by linarith only [hC]
  let a := (C+1)^(3-i)
  have ha : C ≤ a := by
    have hh := le_self_pow₀ (show (1 : ℝ) ≤ C+1 by linarith) (show 3-i ≠ 0 by omega)
    exact (by linarith : C ≤ C+1).trans hh
  have hexp : C ≤ Real.exp a := by linarith only [ha, Real.add_one_le_exp a]
  have hsmall : Real.exp (-a) ≤ C⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hCpos hexp
  have hidx : 3-(i-1)=(3-i)+1 := by omega
  have hleft : zoomOneTau C (i-1) = Real.exp (-a*C) * Real.exp (-a) := by
    rw [zoomOneTau, hidx, pow_succ, ← Real.exp_add]
    congr 1
    dsimp [a]
    ring
  have hright : (zoomOneTau C i)^C = Real.exp (-a*C) := by
    change (Real.exp (-a))^C = _
    exact (Real.exp_mul _ _).symm
  calc
    _ = Real.exp (-a*C) * Real.exp (-a) := hleft
    _ ≤ Real.exp (-a*C) * C⁻¹ := mul_le_mul_of_nonneg_left hsmall (Real.exp_pos _).le
    _ = _ := by rw [hright]; exact mul_comm _ _

/-- A witness of Condition 3.9 for every `C ≥ 40`, with `q₀ = 1` and `δ = exp(-log 2 / C)`. -/
def condition39AtOne (C : ℝ) (hC : 40 ≤ C) : Condition39 C := by
  let ell : ℕ := ⌈C*Real.logb 2 (1/zoomOneTau C 0)⌉₊+1
  let q2 : ℕ := ⌈C*(ell : ℝ)^2⌉₊+1
  let ell2 : ℕ := ⌈C*(q2 : ℝ)^2⌉₊+1
  let r : ℕ := 2*q2+1
  let eps : ℝ := Real.exp (-Real.exp (Real.exp (C*(r : ℝ))))
  let k : ℕ := ⌈eps^(-C)*Real.exp (Real.exp (ell2 : ℝ))⌉₊+1
  let t : ℕ := ⌈Real.exp (C*(k : ℝ)^4)⌉₊+1
  have hCpos : 0 < C := by linarith only [hC]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hceil (x : ℝ) : x ≤ ((⌈x⌉₊+1 : ℕ) : ℝ) := by
    exact (Nat.le_ceil x).trans (by push_cast; linarith)
  refine
    { δ := Real.exp (-Real.log 2/C)
      q₀ := 1
      τ := zoomOneTau C
      ell₁ := ell
      s := 3*ell
      q₁ := 2^(2*ell-1)*(3*ell)
      q₂ := q2
      ell₂ := ell2
      r := r
      ε := eps
      k := k
      β := (k : ℝ)^(-(3 : ℝ)/4)
      t := t
      hC := hC
      q₀_pos := by norm_num
      q₁_pos := by dsimp [ell]; positivity
      q₂_pos := by dsimp [q2]; omega
      ell₁_pos := by dsimp [ell]; omega
      ell₂_pos := by dsimp [ell2]; omega
      s_pos := by dsimp [ell]; omega
      r_pos := by dsimp [r]; omega
      k_pos := by dsimp [k]; omega
      t_pos := by dsimp [t]; omega
      δ_pos := Real.exp_pos _
      δ_lt_one := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hlog2) hCpos)
      q₀_ge := ?_
      τ_pos := fun i _ => Real.exp_pos _
      τ_lt_one := ?_
      τ_top_le := ?_
      τ_rec := fun i hi hit => zoomOneTau_rec hC i hi (by omega)
      ell₁_ge := hceil _
      s_eq := rfl
      q₀_le := by dsimp [ell]; omega
      q₁_eq := rfl
      q₂_ge := hceil _
      ell₂_ge := hceil _
      r_eq := rfl
      ε_pos := Real.exp_pos _
      ε_lt_one := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _))
      ε_le := le_rfl
      k_ge := hceil _
      β_eq := rfl
      t_ge := hceil _ }
  · rw [Real.logb, one_div, Real.log_inv, Real.log_exp]
    have hEq : C * (-(-Real.log 2/C)/Real.log 2) = 1 := by field_simp
    simpa only [Nat.cast_one] using hEq.le
  · intro i hi
    rw [zoomOneTau, Real.exp_lt_one_iff]
    have hp : 0 < (C+1)^(3-i) := pow_pos (by linarith) _
    linarith only [hp]
  · simp only [zoomOneTau, Nat.reduceMul, Nat.reduceSub, pow_one, Nat.cast_one, Real.one_rpow]
    rw [Real.exp_le_exp]
    linarith only [hC]

/-- At `C = 40` the witness `condition39AtOne` has `ℓ₁ ≤ 2^22`. -/
theorem condition39AtOne_forty_small :
    (condition39AtOne 40 le_rfl).ell₁ ≤ 2^22 := by
  change ⌈(40 : ℝ)*Real.logb 2 (1/zoomOneTau 40 0)⌉₊+1 ≤ 2^22
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2lower : (2/3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have htau : Real.logb 2 (1/zoomOneTau 40 0) = (41 : ℝ)^3/Real.log 2 := by
    rw [Real.logb, zoomOneTau, one_div, Real.log_inv, Real.log_exp]
    norm_num
  have hb : (40 : ℝ)*Real.logb 2 (1/zoomOneTau 40 0) ≤ 4194303 := by
    rw [htau, ← mul_div_assoc, div_le_iff₀ hlog2]
    nlinarith only [hlog2lower]
  have hc : ⌈(40 : ℝ)*Real.logb 2 (1/zoomOneTau 40 0)⌉₊ ≤ 4194303 :=
    Nat.ceil_le.mpr hb
  exact (Nat.add_le_add_right hc 1).trans (by norm_num)

end Hardness.FourToOne

