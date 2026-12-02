import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace ForMathlib

/-!
# Simp lemmas for cast-of-one artifacts in `ℝ`

`ring_nf` and `ring` sometimes leave `Nat.rawCast 1` or `((↑(1 : ℕ) : ℝ))` in goals. These simp
lemmas rewrite such terms to `1`.
-/

@[simp] lemma castNat_one_real : ((↑(1 : ℕ) : ℝ)) = (1 : ℝ) := by
  norm_num

-- Helps when pretty-printing shows `↑1` without exposing the source type.
@[simp] lemma castOneNat_real : ((↑1 : ℝ)) = (1 : ℝ) := by
  norm_num

@[simp] lemma rawCast_one_real : (Nat.rawCast 1 : ℝ) = (1 : ℝ) := by
  norm_num

@[simp] lemma mul_castNat_one_real (t : ℝ) : t * ((↑(1 : ℕ) : ℝ)) = t := by
  norm_num

@[simp] lemma castNat_one_mul_real (t : ℝ) : ((↑(1 : ℕ) : ℝ)) * t = t := by
  norm_num

@[simp] lemma mul_rawCast_one_real (t : ℝ) : t * (Nat.rawCast 1 : ℝ) = t := by
  norm_num

@[simp] lemma rawCast_one_mul_real (t : ℝ) : (Nat.rawCast 1 : ℝ) * t = t := by
  norm_num

@[simp] lemma castInt_one_real : ((↑(1 : ℤ) : ℝ)) = (1 : ℝ) := by
  norm_num

@[simp] lemma mul_castInt_one_real (t : ℝ) : t * ((↑(1 : ℤ) : ℝ)) = t := by
  norm_num

@[simp] lemma castInt_one_mul_real (t : ℝ) : ((↑(1 : ℤ) : ℝ)) * t = t := by
  norm_num

end ForMathlib
