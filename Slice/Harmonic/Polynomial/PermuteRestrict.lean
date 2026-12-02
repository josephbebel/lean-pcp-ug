import Boolean.Polynomial.Permute
import Slice.Harmonic.Polynomial.Decomp
import Slice.PermAction

/-!
# Restriction to the slice commutes with permutations

Permuting the variables of a multilinear polynomial and then restricting it to the slice is
the same as restricting it and then letting the permutation act on slice functions
(`restrictSlice_permute`). In particular, vanishing on the slice is preserved by coordinate
permutations.
-/

open Slice.MultilinearPoly
open Finset

namespace Slice
open Boolean

open BigOperators Real MeasureTheory Slice.Fourier



lemma indicatorVec_permOnSlice {n r : ℕ} [DecidableEq (Fin n)]
    (σ : Equiv.Perm (Fin n)) (S : Slice n r) :
    indicatorVec (permOnSlice σ S).1 = fun i => indicatorVec S.1 (σ⁻¹ i) := by
  funext i
  simp [indicatorVec, permOnSlice_mem]

lemma restrictSlice_permute {n r : ℕ} [DecidableEq (Fin n)]
    (σ : Equiv.Perm (Fin n)) (p : MultilinearPoly n) :
    restrictSlice (n := n) (r := r) (MultilinearPoly.permute σ p) =
      permAct (m := n) (k := r) σ (restrictSlice (n := n) (r := r) p) := by
  classical
  ext S
  -- Expand definitions and use evaluation equivariance on indicator vectors.
  unfold permAct
  -- `indicatorVec (permOnSlice σ⁻¹ S)` is `indicatorVec S ∘ σ`.
  have hind :
      (fun i => indicatorVec S.1 (σ i)) = indicatorVec (permOnSlice σ⁻¹ S).1 := by
    have := indicatorVec_permOnSlice (n := n) (r := r) (σ := σ⁻¹) S
    simpa using this.symm
  -- Reduce to evaluation and apply `eval_permute`.
  change (MultilinearPoly.permute σ p).eval (indicatorVec S.1) = p.eval (indicatorVec (permOnSlice σ⁻¹ S).1)
  rw [MultilinearPoly.eval_permute]
  simp [hind]

lemma restrictSlice_permute_eq_zero_of_eq_zero {n r : ℕ} [DecidableEq (Fin n)]
    (σ : Equiv.Perm (Fin n)) (p : MultilinearPoly n)
    (hp : restrictSlice (n := n) (r := r) p = 0) :
    restrictSlice (n := n) (r := r) (MultilinearPoly.permute σ p) = 0 := by
  -- `permAct σ 0 = 0`, so equivariance transfers slice-vanishing to all permutations.
  rw [restrictSlice_permute (n := n) (r := r) (σ := σ) (p := p)]
  rw [hp]
  ext S
  simp [permAct]

end Slice
