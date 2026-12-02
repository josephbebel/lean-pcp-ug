import Invariance.FKMW.Applications.Wilson.DisjointKernel
import Invariance.FKMW.Applications.Wilson.Basic

/-!
# Wilson's matrix, explicitly (Wilson 1984)

Wilson's matrix on the `k`-subsets of `[n]`,
`wilsonMatrix t k n = I + ∑_{i<t} (-1)^{t-1-i} C(k-1-i, k-t) / C(n-k-t+i, k-t) · D_{k-i}`, where
`D_j(S,T) = C(k - |S ∩ T|, j)` is the disjointness kernel `disjKernel` of
`Invariance.FKMW.Applications.Wilson.DisjointKernel`.

* `wilsonMatrix_apply_self`, `wilsonMatrix_apply_of_le`: `A_SS = 1` (for `t < k`), and
  `A_ST = 0` for `S ≠ T` with `|S ∩ T| ≥ t`;
* `wilsonMatrix_mulVec`: for `t + 1 ≤ k` and `2k ≤ n`, `A` acts on the degree-`e` component as
  multiplication by `wilsonEigenvalue t k n e`.
-/

open Finset

namespace Invariance.FKMW

section

namespace Applications
open Slice

open scoped BigOperators
open SliceKernel WilsonDisj

noncomputable section

/-- Wilson's coefficient `(-1)^{t-1-i} C(k-1-i, k-t) / C(n-k-t+i, k-t)` of `D_{k-i}`. -/
def wilsonCoeff (t k n i : ℕ) : ℝ :=
  (-1 : ℝ) ^ (t - 1 - i) * (Nat.choose (k - 1 - i) (k - t) : ℝ) /
    (Nat.choose (n - k - t + i) (k - t) : ℝ)

/-- **Wilson's matrix** on `k`-subsets of `[n]`: the identity plus
`∑_{i<t} wilsonCoeff t k n i · D_{k-i}`, where `D_j(S,T) = C(k - |S ∩ T|, j)`. -/
def wilsonMatrix (t k n : ℕ) : Matrix (Slice n k) (Slice n k) ℝ :=
  fun S T => (if S = T then 1 else 0) +
    ∑ i ∈ range t, wilsonCoeff t k n i * (Nat.choose (k - (S.1 ∩ T.1).card) (k - i) : ℝ)

lemma wilsonMatrix_isSymm (t k n : ℕ) : (wilsonMatrix t k n).IsSymm := by
  ext S T
  simp only [Matrix.transpose_apply, wilsonMatrix, Finset.inter_comm S.1 T.1, eq_comm]

lemma wilsonMatrix_apply_of_le {t k n : ℕ} (S T : Slice n k) (hST : S ≠ T)
    (hcard : t ≤ (S.1 ∩ T.1).card) : wilsonMatrix t k n S T = 0 := by
  unfold wilsonMatrix
  simp only [hST, ↓reduceIte, zero_add]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hle : (S.1 ∩ T.1).card ≤ k := (card_le_card inter_subset_left).trans S.2.le
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

lemma wilsonMatrix_apply_self {t k n : ℕ} (htk : t < k) (S : Slice n k) :
    wilsonMatrix t k n S S = 1 := by
  unfold wilsonMatrix
  simp only [↓reduceIte]
  have : ∀ i ∈ range t,
      wilsonCoeff t k n i * (Nat.choose (k - (S.1 ∩ S.1).card) (k - i) : ℝ) = 0 := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [Finset.inter_self, S.2, Nat.sub_self, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero,
      mul_zero]
  rw [Finset.sum_eq_zero this, add_zero]

/-- The `i`-th summand of `wilsonEigenvalue` is `wilsonCoeff · disjEigen`. -/
lemma wilsonCoeff_mul_disjEigen {t k n i e : ℕ} (hi : i < t) (hk : t + 1 ≤ k) (hn : 2 * k ≤ n)
    (he : e ≤ k) :
    wilsonCoeff t k n i * disjEigen n k (k - i) e =
      (-1 : ℝ) ^ (t + 1 + e) *
        ((-1 : ℝ) ^ i * (Nat.choose (k - 1 - i) (k - t) : ℝ) * (Nat.choose (k - e) i : ℝ) *
          (Nat.choose (n - k - e + i) (k - e) : ℝ) / (Nat.choose (n - k - t + i) (k - t) : ℝ)) := by
  unfold wilsonCoeff disjEigen disjCoeff
  have hn' : n - (k - i) - e = n - k - e + i := by omega
  have hC : (if e ≤ k - i then (Nat.choose (k - e) (k - i - e) : ℝ) else 0) =
      (Nat.choose (k - e) i : ℝ) := by
    split_ifs with h
    · rw [show k - i - e = k - e - i by omega, Nat.choose_symm (by omega)]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have hsign : (-1 : ℝ) ^ (t + 1 + e) * (-1 : ℝ) ^ i = (-1 : ℝ) ^ (t - 1 - i) * (-1 : ℝ) ^ e := by
    rw [← pow_add, ← pow_add, show t + 1 + e + i = (t - 1 - i + e) + 2 * (i + 1) by omega,
      pow_add, pow_mul]
    simp
  rw [hn', hC]
  calc (-1 : ℝ) ^ (t - 1 - i) * (Nat.choose (k - 1 - i) (k - t) : ℝ) /
        (Nat.choose (n - k - t + i) (k - t) : ℝ) *
        ((Nat.choose (n - k - e + i) (k - e) : ℝ) * ((-1 : ℝ) ^ e * (Nat.choose (k - e) i : ℝ)))
      = ((-1 : ℝ) ^ (t - 1 - i) * (-1 : ℝ) ^ e) * ((Nat.choose (k - 1 - i) (k - t) : ℝ) *
          (Nat.choose (k - e) i : ℝ) * (Nat.choose (n - k - e + i) (k - e) : ℝ) /
          (Nat.choose (n - k - t + i) (k - t) : ℝ)) := by ring
    _ = _ := by rw [← hsign]; ring

/-- Wilson's eigenvalue is `1 + ∑_i wilsonCoeff_i · disjEigen_{k-i}`. -/
lemma wilsonEigenvalue_eq_sum_disjEigen {t k n e : ℕ} (hk : t + 1 ≤ k) (hn : 2 * k ≤ n)
    (he : e ≤ k) :
    wilsonEigenvalue t k n e =
      1 + ∑ i ∈ range t, wilsonCoeff t k n i * disjEigen n k (k - i) e := by
  unfold wilsonEigenvalue
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [wilsonCoeff_mul_disjEigen (Finset.mem_range.mp hi) hk hn he]

/-- **Spectral action of Wilson's matrix.** For `t + 1 ≤ k` and `2k ≤ n`,
`A f = ∑_{e ≤ k} λ_e · f^{=e}`, where `f^{=e} = degreeProj e f` is the degree-`e` component of
`f` and `λ_e = wilsonEigenvalue t k n e`. -/
theorem wilsonMatrix_mulVec {t k n : ℕ} (hk : t + 1 ≤ k) (hn : 2 * k ≤ n)
    (f : Slice n k → ℝ) :
    (wilsonMatrix t k n).mulVec f = fun S =>
      ∑ e ∈ Finset.range (k + 1), wilsonEigenvalue t k n e * degreeProj e f S := by
  classical
  have hk0 : 0 < k := by omega
  have hkn : k < n := by omega
  have hmax : maxDeg n k = k := by
    unfold maxDeg; exact Nat.min_eq_left (by omega)
  have : Nonempty (Slice n k) := ⟨⟨_root_.Slice.baseSet n k, _root_.Slice.Fourier.baseSet_card n k hk0 hkn⟩⟩
  funext S
  have hf : f S = ∑ e ∈ Finset.range (k + 1), degreeProj e f S := by
    have h := congrFun (degreeProj_sum_eq (n := n) (r := k) hk0 hkn f) S
    rw [hmax] at h
    exact h.symm
  have hD : ∀ i ∈ range t,
      ∑ T, (Nat.choose (k - (S.1 ∩ T.1).card) (k - i) : ℝ) * f T =
        ∑ e ∈ Finset.range (k + 1), disjEigen n k (k - i) e * degreeProj e f S := by
    intro i _
    have h := congrFun (op_disjKernel_eq_sum (k - i) hk0 hn f) S
    rw [op_apply] at h
    exact h
  simp only [Matrix.mulVec, dotProduct, wilsonMatrix, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul]
  have h1 : ∑ T, (if S = T then (1 : ℝ) else 0) * f T = f S := by simp
  have h2 : ∑ T, ∑ i ∈ range t,
      wilsonCoeff t k n i * (Nat.choose (k - (S.1 ∩ T.1).card) (k - i) : ℝ) * f T =
      ∑ i ∈ range t, wilsonCoeff t k n i *
        ∑ T, (Nat.choose (k - (S.1 ∩ T.1).card) (k - i) : ℝ) * f T := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    ring
  rw [h1, h2, Finset.sum_congr rfl (fun i hi => by rw [hD i hi]), hf]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := range t), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [wilsonEigenvalue_eq_sum_disjEigen hk hn (Nat.le_of_lt_succ (Finset.mem_range.mp he)),
    add_mul, one_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end

end Applications

end

end Invariance.FKMW
