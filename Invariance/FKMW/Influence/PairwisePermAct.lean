import Slice.Harmonic.Dunkl.LastTwoCoeff
import Slice.PermAction
import Slice.Influence.Coordinate

/-!
# Pairwise slice influence under coordinate permutations

Permuting coordinates commutes with swaps on the slice (`permOnSlice_swap`), so the pairwise
slice influence satisfies `Inf_{σ i, σ j}[σ · f] = Inf_{i, j}[f]`
(`pairwiseSliceInfluence_permAct`).
-/

open Slice.MultilinearPoly
open Finset

namespace Invariance.FKMW
open Slice

open BigOperators

section PermutePairwise

variable {n r : ℕ} [DecidableEq (Fin n)]

lemma permOnSlice_swap {n r : ℕ} [DecidableEq (Fin n)]
    (σ : Equiv.Perm (Fin n)) (S : Slice n r) (i j : Fin n)
    (hi : i ∈ S.1) (hj : j ∉ S.1) :
    permOnSlice (n := n) (r := r) σ (Slice.swap S i hi j hj) =
      Slice.swap (permOnSlice (n := n) (r := r) σ S)
        (σ i) (by
          simpa [permOnSlice_mem] using hi)
        (σ j) (by
          simpa [permOnSlice_mem] using hj) := by
  classical
  apply Subtype.ext
  ext x
  simp [permOnSlice_mem, Slice.swap_val, Finset.mem_insert, Finset.mem_erase, Equiv.symm_apply_eq]

/-- The pairwise slice influence of `permAct σ f` at `(σ i, σ j)` equals that of `f` at `(i, j)`. -/
lemma pairwiseSliceInfluence_permAct {n r : ℕ} [DecidableEq (Fin n)]
    (σ : Equiv.Perm (Fin n)) (f : Slice n r → ℝ) (i j : Fin n) :
    pairwiseSliceInfluence (f := permAct (m := n) (k := r) σ f) (σ i) (σ j) =
      pairwiseSliceInfluence f i j := by
  classical
  let _ : DecidableEq (Fin n) := instDecidableEqFin n
  unfold pairwiseSliceInfluence Probability.avg permAct
  have hsum :
      (∑ S : Slice n r,
          if h : σ i ∈ S.1 ∧ σ j ∉ S.1 then
            (f (permOnSlice (n := n) (r := r) σ⁻¹ S) -
                f (permOnSlice (n := n) (r := r) σ⁻¹
                  (Slice.swap S (σ i) h.1 (σ j) h.2))) ^ 2
          else if h : σ j ∈ S.1 ∧ σ i ∉ S.1 then
            (f (permOnSlice (n := n) (r := r) σ⁻¹ S) -
                f (permOnSlice (n := n) (r := r) σ⁻¹
                  (Slice.swap S (σ j) h.1 (σ i) h.2))) ^ 2
          else 0) =
        ∑ T : Slice n r,
          if h : i ∈ T.1 ∧ j ∉ T.1 then
            (f T - f (Slice.swap T i h.1 j h.2)) ^ 2
          else if h : j ∈ T.1 ∧ i ∉ T.1 then
            (f T - f (Slice.swap T j h.1 i h.2)) ^ 2
          else 0 := by
    have hbij :
        (∑ T : Slice n r,
            if h : i ∈ T.1 ∧ j ∉ T.1 then
              (f T - f (Slice.swap T i h.1 j h.2)) ^ 2
            else if h : j ∈ T.1 ∧ i ∉ T.1 then
              (f T - f (Slice.swap T j h.1 i h.2)) ^ 2
            else 0) =
          ∑ S : Slice n r,
            if h : σ i ∈ S.1 ∧ σ j ∉ S.1 then
              (f (permOnSlice (n := n) (r := r) σ⁻¹ S) -
                  f (permOnSlice (n := n) (r := r) σ⁻¹
                    (Slice.swap S (σ i) h.1 (σ j) h.2))) ^ 2
            else if h : σ j ∈ S.1 ∧ σ i ∉ S.1 then
              (f (permOnSlice (n := n) (r := r) σ⁻¹ S) -
                  f (permOnSlice (n := n) (r := r) σ⁻¹
                    (Slice.swap S (σ j) h.1 (σ i) h.2))) ^ 2
            else 0 := by
      refine (Finset.sum_bij
        (s := (Finset.univ : Finset (Slice n r)))
        (t := (Finset.univ : Finset (Slice n r)))
        (i := fun T _ => permOnSlice (n := n) (r := r) σ T)
        (f := fun T =>
          if h : i ∈ T.1 ∧ j ∉ T.1 then
            (f T - f (Slice.swap T i h.1 j h.2)) ^ 2
          else if h : j ∈ T.1 ∧ i ∉ T.1 then
            (f T - f (Slice.swap T j h.1 i h.2)) ^ 2
          else 0)
        (g := fun S =>
          if h : σ i ∈ S.1 ∧ σ j ∉ S.1 then
            (f (permOnSlice (n := n) (r := r) σ⁻¹ S) -
                f (permOnSlice (n := n) (r := r) σ⁻¹
                  (Slice.swap S (σ i) h.1 (σ j) h.2))) ^ 2
          else if h : σ j ∈ S.1 ∧ σ i ∉ S.1 then
            (f (permOnSlice (n := n) (r := r) σ⁻¹ S) -
                f (permOnSlice (n := n) (r := r) σ⁻¹
                  (Slice.swap S (σ j) h.1 (σ i) h.2))) ^ 2
          else 0)) ?_ ?_ ?_ ?_
      · intro T _
        simp
      · intro T₁ _ T₂ _ hEq
        have := congrArg (fun S => permOnSlice (n := n) (r := r) σ⁻¹ S) hEq
        simpa [permOnSlice_inv] using this
      · intro S _
        refine ⟨permOnSlice (n := n) (r := r) σ⁻¹ S, by simp, ?_⟩
        simpa using (permOnSlice_inv' (m := n) (k := r) σ S)
      · intro T _
        by_cases h1 : i ∈ T.1 ∧ j ∉ T.1
        · have hσ1 : σ i ∈ (permOnSlice (n := n) (r := r) σ T).1 ∧
              σ j ∉ (permOnSlice (n := n) (r := r) σ T).1 := by
            simpa [permOnSlice_mem] using h1
          have hswap :
              permOnSlice (n := n) (r := r) σ⁻¹
                (Slice.swap (permOnSlice (n := n) (r := r) σ T) (σ i) hσ1.1 (σ j) hσ1.2) =
                  Slice.swap T i h1.1 j h1.2 := by
            have h := permOnSlice_swap (n := n) (r := r) (σ := σ⁻¹)
              (S := permOnSlice (n := n) (r := r) σ T) (i := σ i) (j := σ j)
              (by simpa [permOnSlice_mem] using hσ1.1)
              (by simpa [permOnSlice_mem] using hσ1.2)
            simpa [permOnSlice_inv] using h
          simp [h1, hσ1, hswap, permOnSlice_inv]
        · by_cases h2 : j ∈ T.1 ∧ i ∉ T.1
          · have hσ2 : σ j ∈ (permOnSlice (n := n) (r := r) σ T).1 ∧
                σ i ∉ (permOnSlice (n := n) (r := r) σ T).1 := by
              simpa [permOnSlice_mem] using h2
            have hswap :
                permOnSlice (n := n) (r := r) σ⁻¹
                  (Slice.swap (permOnSlice (n := n) (r := r) σ T) (σ j) hσ2.1 (σ i) hσ2.2) =
                    Slice.swap T j h2.1 i h2.2 := by
              have h := permOnSlice_swap (n := n) (r := r) (σ := σ⁻¹)
                (S := permOnSlice (n := n) (r := r) σ T) (i := σ j) (j := σ i)
                (by simpa [permOnSlice_mem] using hσ2.1)
                (by simpa [permOnSlice_mem] using hσ2.2)
              simpa [permOnSlice_inv] using h
            simp [h2, hσ2, hswap, permOnSlice_inv]
          · have hσ1 : ¬ (σ i ∈ (permOnSlice (n := n) (r := r) σ T).1 ∧
                σ j ∉ (permOnSlice (n := n) (r := r) σ T).1) := by
              intro h
              exact h1 (by simpa [permOnSlice_mem] using h)
            have hσ2 : ¬ (σ j ∈ (permOnSlice (n := n) (r := r) σ T).1 ∧
                σ i ∉ (permOnSlice (n := n) (r := r) σ T).1) := by
              intro h
              exact h2 (by simpa [permOnSlice_mem] using h)
            simp [h1, h2]
    simpa using hbij.symm
  have hsum' :=
    congrArg (fun z => z / (Fintype.card (Slice n r) : ℝ)) hsum
  simpa using hsum'

end PermutePairwise

end Invariance.FKMW
