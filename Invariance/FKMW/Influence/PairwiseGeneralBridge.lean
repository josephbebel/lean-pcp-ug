import Slice.Harmonic.Dunkl.LastTwoCoeff
import Invariance.FKMW.Influence.PairwiseLastTwoBridge
import Invariance.FKMW.Influence.PairwisePermAct

/-!
# Pairwise slice influence via `bcTwo`

For a multilinear polynomial `p` on `m + 2` coordinates and `i ≠ j`, the pairwise slice influence
of `restrictSlice p` at `(i, j)` equals `2 C(m, r-1)/C(m+2, r)` times the average of
`(bcTwo p i j)²` over `Slice m (r - 1)` (`pairwiseSliceInfluence_eq_avg_bcTwo_sq`); the proof
permutes `i, j` into the last two positions. Averaging over `j` gives the slice influence at `i`
(`sliceInfluence_eq_avg_bcTwo_sq_sum`). The file also shows that `bcTwo` preserves harmonicity and
lowers the degree by one.
-/

open Slice.MultilinearPoly
open Finset

namespace Invariance.FKMW
open Boolean Slice Probability

open BigOperators

section PairwiseGeneral

variable {m r : ℕ} [hde : DecidableEq (Fin (m + 2))]

lemma harmonicOp_bcTwo {m : ℕ} [DecidableEq (Fin (m + 2))]
    (p : MultilinearPoly (m + 2)) (i j : Fin (m + 2))
    (hp_harm : MultilinearPoly.harmonicOp p = 0) :
    MultilinearPoly.harmonicOp (bcTwo (p := p) i j) = 0 := by
  classical
  have hperm : MultilinearPoly.harmonicOp (MultilinearPoly.permute (permToLastTwo (m := m) i j) p) = 0 := by
    have h :=
      MultilinearPoly.harmonicOp_permute (n := m + 2)
        (σ := permToLastTwo (m := m) i j) (p := p)
    -- `simp [hp_harm]` rewrites `harmonicOp p` to `0` on the right but does not close
    -- `permute σ 0 = 0`, so finish by extensionality on coefficients.
    rw [h, hp_harm]; ext S; simp
  simpa [bcTwo] using
    (harmonicOp_bcLastTwo (n := m) (p := MultilinearPoly.permute (permToLastTwo (m := m) i j) p) hperm)

lemma hasDegreeAtMost_bcTwo {m d : ℕ} [DecidableEq (Fin (m + 2))]
    (p : MultilinearPoly (m + 2)) (i j : Fin (m + 2))
    (hp : p.hasDegreeAtMost (d + 1)) :
    (bcTwo (p := p) i j).hasDegreeAtMost d := by
  classical
  have hperm :
      (MultilinearPoly.permute (permToLastTwo (m := m) i j) p).hasDegreeAtMost (d + 1) :=
    MultilinearPoly.hasDegreeAtMost_permute (n := m + 2)
      (σ := permToLastTwo (m := m) i j) (p := p) hp
  simpa [bcTwo] using
    (hasDegreeAtMost_bcLastTwo (n := m) (d := d)
      (p := MultilinearPoly.permute (permToLastTwo (m := m) i j) p) hperm)

omit [DecidableEq (Fin (m + 2))] in
lemma pairwiseSliceInfluence_self
    (f : Slice (m + 2) r → ℝ) (i : Fin (m + 2)) :
    pairwiseSliceInfluence (f := f) i i = 0 := by
  unfold pairwiseSliceInfluence Probability.avg
  simp

private lemma pairwiseSliceInfluence_permToLastTwo
    (p : MultilinearPoly (m + 2)) (i j : Fin (m + 2)) (hij : i ≠ j) :
    pairwiseSliceInfluence
        (f := restrictSlice (n := m + 2) (r := r)
          (MultilinearPoly.permute (permToLastTwo (m := m) i j) p))
        (secondLast m) (last m) =
      pairwiseSliceInfluence (f := restrictSlice (n := m + 2) (r := r) p) i j := by
  classical
  let σ := permToLastTwo (m := m) i j
  have hσi : σ i = secondLast m := by
    simpa [σ] using (permToLastTwo_apply_left (m := m) i j hij)
  have hσj : σ j = last m := by
    simpa [σ] using (permToLastTwo_apply_right (m := m) i j hij)
  have hperm :
      permAct (m := m + 2) (k := r) σ (restrictSlice (n := m + 2) (r := r) p) =
        restrictSlice (n := m + 2) (r := r) (MultilinearPoly.permute σ p) := by
    symm
    simpa using (restrictSlice_permute (n := m + 2) (r := r) (σ := σ) (p := p))
  have hpair :=
    pairwiseSliceInfluence_permAct (n := m + 2) (r := r) (σ := σ)
      (f := restrictSlice (n := m + 2) (r := r) p) (i := i) (j := j)
  simpa [hperm, hσi, hσj] using hpair

private lemma bcLastTwo_permToLastTwo_eq_bcTwo
    (p : MultilinearPoly (m + 2)) (i j : Fin (m + 2)) :
    (fun T : Slice m (r - 1) =>
        ((bcLastTwo m (MultilinearPoly.permute (permToLastTwo (m := m) i j) p)).eval
          (indicatorVec T.1)) ^ 2) =
      fun T : Slice m (r - 1) =>
        ((bcTwo (p := p) i j).eval (indicatorVec T.1)) ^ 2 := by
  classical
  funext T
  simp [bcTwo]

private lemma avg_bcLastTwo_permToLastTwo_eq_avg_bcTwo
    (p : MultilinearPoly (m + 2)) (i j : Fin (m + 2)) :
    avg (fun T : Slice m (r - 1) =>
      ((bcLastTwo m (MultilinearPoly.permute (permToLastTwo (m := m) i j) p)).eval
        (indicatorVec T.1)) ^ 2) =
      avg (fun T : Slice m (r - 1) =>
        ((bcTwo (p := p) i j).eval (indicatorVec T.1)) ^ 2) := by
  unfold Probability.avg
  simp [bcLastTwo_permToLastTwo_eq_bcTwo (m := m) (r := r) (p := p) i j]

private lemma pairwiseSliceInfluence_perm_lastTwo_eq_avg_bcLastTwo_sq
    (p : MultilinearPoly (m + 2)) (i j : Fin (m + 2)) (hr : 0 < r) :
    pairwiseSliceInfluence
        (f := restrictSlice (n := m + 2) (r := r)
          (MultilinearPoly.permute (permToLastTwo (m := m) i j) p))
        (secondLast m) (last m) =
      (2 * (Nat.choose m (r - 1) : ℝ) / (Nat.choose (m + 2) r : ℝ)) *
        avg (fun T : Slice m (r - 1) =>
          ((bcLastTwo m (MultilinearPoly.permute (permToLastTwo (m := m) i j) p)).eval
            (indicatorVec T.1)) ^ 2) := by
  have hinst : hde = instDecidableEqFin (m + 2) := by
    apply Subsingleton.elim
  subst hinst
  simpa using
    (pairwiseSliceInfluence_last_two_eq_avg_bcLastTwo_sq (n := m) (r := r)
      (p := MultilinearPoly.permute (permToLastTwo (m := m) i j) p) hr)

private lemma pref_mul_avg_bcLastTwo_permToLastTwo_eq_pref_mul_avg_bcTwo
    (p : MultilinearPoly (m + 2)) (i j : Fin (m + 2)) :
    (2 * (Nat.choose m (r - 1) : ℝ) / (Nat.choose (m + 2) r : ℝ)) *
        avg (fun T : Slice m (r - 1) =>
          ((bcLastTwo m (MultilinearPoly.permute (permToLastTwo (m := m) i j) p)).eval
            (indicatorVec T.1)) ^ 2) =
      (2 * (Nat.choose m (r - 1) : ℝ) / (Nat.choose (m + 2) r : ℝ)) *
        avg (fun T : Slice m (r - 1) =>
          ((bcTwo (p := p) i j).eval (indicatorVec T.1)) ^ 2) := by
  simp [avg_bcLastTwo_permToLastTwo_eq_avg_bcTwo (m := m) (r := r) (p := p) i j]

private lemma pairwiseSliceInfluence_perm_lastTwo_eq_avg_bcTwo_sq
    (p : MultilinearPoly (m + 2)) (i j : Fin (m + 2)) (hr : 0 < r) :
    pairwiseSliceInfluence
        (f := restrictSlice (n := m + 2) (r := r)
          (MultilinearPoly.permute (permToLastTwo (m := m) i j) p))
        (secondLast m) (last m) =
      (2 * (Nat.choose m (r - 1) : ℝ) / (Nat.choose (m + 2) r : ℝ)) *
        avg (fun T : Slice m (r - 1) =>
          ((bcTwo (p := p) i j).eval (indicatorVec T.1)) ^ 2) := by
  exact
    (pairwiseSliceInfluence_perm_lastTwo_eq_avg_bcLastTwo_sq
      (m := m) (r := r) (p := p) i j hr).trans
      (pref_mul_avg_bcLastTwo_permToLastTwo_eq_pref_mul_avg_bcTwo
        (m := m) (r := r) (p := p) i j)

/-- For `i ≠ j` and `0 < r`, the pairwise slice influence of `restrictSlice p` at `(i, j)` is
`2 C(m, r-1)/C(m+2, r) · avg_{T ∈ Slice m (r-1)} (bcTwo p i j)(1_T)²`. -/
lemma pairwiseSliceInfluence_eq_avg_bcTwo_sq
    (p : MultilinearPoly (m + 2)) (i j : Fin (m + 2)) (hij : i ≠ j) (hr : 0 < r) :
    pairwiseSliceInfluence (f := restrictSlice (n := m + 2) (r := r) p) i j =
      (2 * (Nat.choose m (r - 1) : ℝ) / (Nat.choose (m + 2) r : ℝ)) *
        avg (fun T : Slice m (r - 1) =>
          ((bcTwo (p := p) i j).eval (indicatorVec T.1)) ^ 2) := by
  calc
    pairwiseSliceInfluence (f := restrictSlice (n := m + 2) (r := r) p) i j =
        pairwiseSliceInfluence
          (f := restrictSlice (n := m + 2) (r := r)
            (MultilinearPoly.permute (permToLastTwo (m := m) i j) p))
          (secondLast m) (last m) := by
            exact (pairwiseSliceInfluence_permToLastTwo (m := m) (r := r) (p := p) i j hij).symm
    _ =
        (2 * (Nat.choose m (r - 1) : ℝ) / (Nat.choose (m + 2) r : ℝ)) *
          avg (fun T : Slice m (r - 1) =>
            ((bcTwo (p := p) i j).eval (indicatorVec T.1)) ^ 2) :=
      pairwiseSliceInfluence_perm_lastTwo_eq_avg_bcTwo_sq
        (m := m) (r := r) (p := p) i j hr

/-- For `0 < r`, the slice influence of `restrictSlice p` at `i` is `1/(m+2)` times the sum over
`j ≠ i` of `2 C(m, r-1)/C(m+2, r) · avg_{T ∈ Slice m (r-1)} (bcTwo p i j)(1_T)²`. -/
lemma sliceInfluence_eq_avg_bcTwo_sq_sum
    (p : MultilinearPoly (m + 2)) (i : Fin (m + 2)) (hr : 0 < r) :
    sliceInfluence (f := restrictSlice (n := m + 2) (r := r) p) i =
      (1 / (m + 2 : ℝ)) *
        ∑ j : Fin (m + 2),
          (if _hji : j = i then (0 : ℝ)
           else
            (2 * (Nat.choose m (r - 1) : ℝ) / (Nat.choose (m + 2) r : ℝ)) *
              avg (fun T : Slice m (r - 1) =>
                ((bcTwo (p := p) i j).eval (indicatorVec T.1)) ^ 2)) := by
  classical
  unfold sliceInfluence
  have hsum :
      (1 / (↑(m + 2) : ℝ)) *
          ∑ j, pairwiseSliceInfluence
            (f := restrictSlice (n := m + 2) (r := r) p) i j =
        (1 / (↑m + 2 : ℝ)) *
          ∑ j, pairwiseSliceInfluence
            (f := restrictSlice (n := m + 2) (r := r) p) i j := by
    simp
  refine hsum.trans ?_
  refine congrArg (fun x => (1 / (↑m + 2 : ℝ)) * x) ?_
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases hji : j = i
  · subst hji
    simp [pairwiseSliceInfluence_self]
  · have hpair :
        pairwiseSliceInfluence (f := restrictSlice (n := m + 2) (r := r) p) i j =
          (2 * (Nat.choose m (r - 1) : ℝ) / (Nat.choose (m + 2) r : ℝ)) *
            avg (fun T : Slice m (r - 1) =>
              ((bcTwo (p := p) i j).eval (indicatorVec T.1)) ^ 2) :=
        pairwiseSliceInfluence_eq_avg_bcTwo_sq (m := m) (r := r) (p := p) i j
          (by simpa [eq_comm] using hji) hr
    simp [hji, hpair]

end PairwiseGeneral

end Invariance.FKMW
