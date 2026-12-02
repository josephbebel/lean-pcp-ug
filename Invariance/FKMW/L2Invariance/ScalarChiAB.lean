import Invariance.FKMW.L2Invariance.Eigenvalues
import Slice.YoungBasis.Orthogonality.Basic
import Slice.Harmonic.Gaussian.Measure
open Finset

/-!
# Explicit degree scalars of the ℓ-slice quadratic form via `chiAB`

The proof of Lemma 5.2 of Filmus–Kindler–Mossel–Wimmer (*Invariance principle on the slice*)
needs quantitative control on the scalars `sliceL2Scalar n r ℓ … s` by which the quadratic form

`Q_ℓ(f) := harmonicExtensionL2OnSliceSize n r ℓ f`

acts on the degree-`s` eigenspace `Edeg n r s`. This file computes them exactly, by evaluating
`Q_ℓ` on one nonzero vector of `Edeg n r s`: the restriction to the slice of Filmus's Young-basis
polynomial `chiAB A B` with `|A| = |B| = s`. The result
(`sliceL2Scalar_eq_choose_ratio_div_choose_ratio_of_chiAB`) is

`c_ℓ(s) = (C(n-2s, ℓ-s) / C(n, ℓ)) / (C(n-2s, r-s) / C(n, r))`.

Bounds on the binomial ratios in this formula for `p`-like `ℓ` are in
`Invariance.FKMW.L2Invariance.ScalarPLikeBound`.
-/

namespace Invariance.FKMW
open Slice Probability

open BigOperators Real

section

variable {n r ℓ : ℕ} [DecidableEq (Fin n)] [Nonempty (Slice n r)]

lemma indicatorVecFinset_eq_indicatorVec {n : ℕ} (S : Finset (Fin n)) :
    indicatorVecFinset (n := n) S = indicatorVec (n := n) S := by
  funext i
  simp [indicatorVecFinset, indicatorVec]

omit [Nonempty (Slice n r)] in
/-- The restriction of `chiAB A B` to the slice `r` (with `|A| = |B| ≤ min r (n-r)`, `A`, `B`
disjoint) has nonzero squared `L²` norm. -/
lemma l2NormSq_restrictSlice_chiAB_ne_zero
    (hrn : r < n)
    (A B : Finset (Fin n)) (hcard : A.card = B.card) (hdisj : Disjoint A B)
    (hdeg : A.card ≤ min r (n - r)) :
    l2NormSq (n := n) (m := r) (restrictSlice (n := n) (r := r) (YoungBasis.chiAB A B)) ≠ 0 := by
  classical
  -- Use the explicit `avg_restrictSlice_chiAB_sq` formula, which is positive.
  have hAle : A.card ≤ r := le_trans hdeg (Nat.min_le_left _ _)
  have havg :
      avg (fun S : Slice n r =>
        (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B) S) ^ 2) =
        ((2 ^ A.card : ℝ) *
            (Nat.choose (n - 2 * A.card) (r - A.card) : ℝ)) / (Nat.choose n r : ℝ) := by
    simpa using
      (YoungBasis.avg_restrictSlice_chiAB_sq (n := n) (r := r) (A := A) (B := B) hcard hdisj hAle)
  -- `l2NormSq` is exactly this average.
  have hl2 :
      l2NormSq (n := n) (m := r) (restrictSlice (n := n) (r := r) (YoungBasis.chiAB A B)) =
        ((2 ^ A.card : ℝ) *
            (Nat.choose (n - 2 * A.card) (r - A.card) : ℝ)) / (Nat.choose n r : ℝ) := by
    simpa [l2NormSq, l2Inner, Probability.avg, pow_two] using havg
  -- The RHS is positive since all factors are positive.
  have hpos : 0 <
      ((2 ^ A.card : ℝ) * (Nat.choose (n - 2 * A.card) (r - A.card) : ℝ)) /
        (Nat.choose n r : ℝ) := by
    have hchoose_pos : 0 < (Nat.choose (n - 2 * A.card) (r - A.card) : ℝ) := by
      have hle : r - A.card ≤ n - 2 * A.card := by omega
      have : 0 < Nat.choose (n - 2 * A.card) (r - A.card) := Nat.choose_pos hle
      exact Nat.cast_pos.mpr this
    have hden_pos : 0 < (Nat.choose n r : ℝ) := by
      have : 0 < Nat.choose n r := Nat.choose_pos (le_of_lt hrn)
      exact Nat.cast_pos.mpr this
    have hpow_pos : 0 < (2 ^ A.card : ℝ) := by positivity
    have hnum_pos : 0 < (2 ^ A.card : ℝ) * (Nat.choose (n - 2 * A.card) (r - A.card) : ℝ) :=
      mul_pos hpow_pos hchoose_pos
    exact div_pos hnum_pos hden_pos
  exact ne_of_gt (by simpa [hl2] using hpos)

omit [DecidableEq (Fin n)] [Nonempty (Slice n r)] in
/-- On the restriction of `chiAB A B`, the harmonic extension is `chiAB A B` itself, so
`Q_ℓ` is the average of `chiAB A B`² over the slice `ℓ`. -/
lemma harmonicExtensionL2OnSliceSize_restrictSlice_chiAB
    (hrn : r < n) (A B : Finset (Fin n))
    (hdeg : A.card ≤ min r (n - r)) :
    harmonicExtensionL2OnSliceSize n r ℓ
        (restrictSlice (n := n) (r := r) (YoungBasis.chiAB A B)) =
      avg (fun T : Slice n ℓ =>
        (restrictSlice (n := n) (r := ℓ) (YoungBasis.chiAB A B) T) ^ 2) := by
  classical
  have hrn_le : r ≤ n := le_of_lt hrn
  have hp_harm : MultilinearPoly.harmonicOp (n := n) (YoungBasis.chiAB A B) = 0 := by
    simpa using YoungBasis.chiAB_harmonic (n := n) A B
  have hp_deg0 : (YoungBasis.chiAB A B).hasDegreeAtMost A.card :=
    YoungBasis.chiAB_hasDegreeAtMost (n := n) A B
  have hp_deg : (YoungBasis.chiAB A B).hasDegreeAtMost (min r (n - r)) :=
    MultilinearPoly.hasDegreeAtMost_mono (n := n) (p := YoungBasis.chiAB A B) hdeg hp_deg0
  have heq :
      harmonicExtension (n := n) (r := r)
          (restrictSlice (n := n) (r := r) (YoungBasis.chiAB A B)) =
        (YoungBasis.chiAB A B).eval := by
    simpa using
      (harmonicExtension_restrictSlice_eq_eval (n := n) (r := r) hrn_le (YoungBasis.chiAB A B)
        hp_harm hp_deg)
  -- Unfold the definition and rewrite `harmonicExtension` as evaluation of `chiAB` pointwise.
  set g : Slice n r → ℝ := restrictSlice (n := n) (r := r) (YoungBasis.chiAB A B)
  have hfun :
      (fun S : Slice n r => (YoungBasis.chiAB A B).eval (indicatorVec (n := n) S.1)) = g := rfl
  have heq_pt : ∀ x : Fin n → ℝ,
      harmonicExtension (n := n) (r := r) g x = (YoungBasis.chiAB A B).eval x := by
    intro x
    have := congrArg (fun F : (Fin n → ℝ) → ℝ => F x) heq
    simpa [g] using this
  unfold harmonicExtensionL2OnSliceSize Probability.avg
  congr 1
  refine Finset.sum_congr rfl ?_
  intro T _
  have hT :
      harmonicExtension (n := n) (r := r) g (indicatorVecFinset (n := n) T.1) =
        (YoungBasis.chiAB A B).eval (indicatorVecFinset (n := n) T.1) := by
    simpa using heq_pt (indicatorVecFinset (n := n) T.1)
  -- Rewrite `restrictSlice` at `ℓ` as evaluation on the same indicator vector.
  have hrest :
      restrictSlice (n := n) (r := ℓ) (YoungBasis.chiAB A B) T =
        (YoungBasis.chiAB A B).eval (indicatorVecFinset (n := n) T.1) := by
    simp [restrictSlice, indicatorVecFinset_eq_indicatorVec]
  simp [pow_two, hT, hrest]

/-- The degree scalar `c_ℓ(s)`, `s = |A|`, of the ℓ-slice quadratic form, computed on `chiAB A B`:
for disjoint `A`, `B` with `|A| = |B| ≤ min r (n-r)` and `|A| ≤ ℓ`,
`c_ℓ(s) = (C(n-2s, ℓ-s)/C(n, ℓ)) / (C(n-2s, r-s)/C(n, r))`. -/
lemma sliceL2Scalar_eq_choose_ratio_div_choose_ratio_of_chiAB
    (hr : 0 < r) (hrn : r < n) (hℓn : ℓ ≤ n)
    (A B : Finset (Fin n)) (hcard : A.card = B.card) (hdisj : Disjoint A B)
    (hdeg : A.card ≤ min r (n - r)) (hAleℓ : A.card ≤ ℓ) :
    sliceL2Scalar (n := n) (r := r) (ℓ := ℓ) hr hrn hℓn A.card =
      (((Nat.choose (n - 2 * A.card) (ℓ - A.card) : ℝ) / (Nat.choose n ℓ : ℝ)) /
        ((Nat.choose (n - 2 * A.card) (r - A.card) : ℝ) / (Nat.choose n r : ℝ))) := by
  classical
  -- `chiAB` restriction is in the degree `A.card` eigenspace.
  have hE :
      restrictSlice (n := n) (r := r) (YoungBasis.chiAB A B) ∈ _root_.Slice.Fourier.Edeg n r A.card :=
    restrictSlice_chiAB_mem_Edeg (n := n) (r := r) hr hrn A B hcard hdeg
  -- Use the scalar-as-ratio lemma, and compute numerator/denominator explicitly.
  have hne :
      l2NormSq (n := n) (m := r) (restrictSlice (n := n) (r := r) (YoungBasis.chiAB A B)) ≠ 0 :=
    l2NormSq_restrictSlice_chiAB_ne_zero (n := n) (r := r) hrn A B hcard hdisj hdeg
  have hfun_ne :
      restrictSlice (n := n) (r := r) (YoungBasis.chiAB A B) ≠ 0 := by
    intro h0
    have : l2NormSq (n := n) (m := r) (restrictSlice (n := n) (r := r) (YoungBasis.chiAB A B)) = 0 := by
      simp [h0, l2NormSq, l2Inner, Probability.avg]
    exact hne this
  -- Denominator (`‖·‖²` on the base slice `r`).
  have hAle : A.card ≤ r := le_trans hdeg (Nat.min_le_left _ _)
  have hden :
      l2NormSq (n := n) (m := r) (restrictSlice (n := n) (r := r) (YoungBasis.chiAB A B)) =
        ((2 ^ A.card : ℝ) *
            (Nat.choose (n - 2 * A.card) (r - A.card) : ℝ)) / (Nat.choose n r : ℝ) := by
    have havg :
        avg (fun S : Slice n r =>
          (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B) S) ^ 2) =
          ((2 ^ A.card : ℝ) *
              (Nat.choose (n - 2 * A.card) (r - A.card) : ℝ)) / (Nat.choose n r : ℝ) := by
      simpa using
        (YoungBasis.avg_restrictSlice_chiAB_sq (n := n) (r := r) (A := A) (B := B) hcard hdisj hAle)
    simpa [l2NormSq, l2Inner, Probability.avg, pow_two] using havg
  -- Numerator (`Q_ℓ`).
  have hnum :
      harmonicExtensionL2OnSliceSize n r ℓ
          (restrictSlice (n := n) (r := r) (YoungBasis.chiAB A B)) =
        ((2 ^ A.card : ℝ) *
            (Nat.choose (n - 2 * A.card) (ℓ - A.card) : ℝ)) / (Nat.choose n ℓ : ℝ) := by
    -- Reduce to `avg_restrictSlice` on the target slice `ℓ`.
    have hQ :=
      harmonicExtensionL2OnSliceSize_restrictSlice_chiAB (n := n) (r := r) (ℓ := ℓ)
        hrn A B hdeg
    have hAle' : A.card ≤ ℓ := hAleℓ
    have havgℓ :
        avg (fun T : Slice n ℓ =>
          (restrictSlice (n := n) (r := ℓ) (YoungBasis.chiAB (n := n) A B) T) ^ 2) =
          ((2 ^ A.card : ℝ) *
              (Nat.choose (n - 2 * A.card) (ℓ - A.card) : ℝ)) / (Nat.choose n ℓ : ℝ) := by
      simpa using
        (YoungBasis.avg_restrictSlice_chiAB_sq (n := n) (r := ℓ) (A := A) (B := B) hcard hdisj hAle')
    simpa [hQ] using havgℓ
  have hratio :=
    sliceL2Scalar_eq_div_of_mem_Edeg_of_ne_zero (n := n) (r := r) (ℓ := ℓ) (s := A.card)
      hr hrn hℓn (f := restrictSlice (n := n) (r := r) (YoungBasis.chiAB A B)) (hs := by
        simpa [maxDeg] using hdeg)
      hE hfun_ne
  -- `sliceL2Scalar = Q_ℓ / ‖·‖²`; insert the explicit numerator and denominator and cancel `2^|A|`.
  rw [hratio, hnum, hden]
  simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

end

end Invariance.FKMW
