import Invariance.FKMW.Influence.Coeff.Basic
import Invariance.FKMW.Influence.Coeff.DiffLastTwo

/-!
# Swap coefficient differences under a coordinate permutation

The sum of squared swap coefficient differences for an arbitrary pair `i ≠ j` equals the
corresponding last-two sum for the polynomial with `i, j` permuted into the last two positions
(`sum_coeff_diff_eq_sum_coeff_diff_last_two_permute`).
-/

open Slice.MultilinearPoly
open Finset

namespace Invariance.FKMW
open Boolean

open BigOperators

section CoeffDiffPermute

variable {m : ℕ} [hde : DecidableEq (Fin (m + 2))]

private lemma coeffDiff_permute_image_eq
    (σ : Equiv.Perm (Fin (m + 2))) (p : MultilinearPoly (m + 2))
    (i j : Fin (m + 2)) (S : Finset (Fin (m + 2)))
    (hσi : σ i = secondLast m) (hσj : σ j = last m)
    (hi : i ∈ S) (hj : j ∉ S) :
    (if _h : secondLast m ∈ S.image σ then
        if last m ∉ S.image σ then
          ((MultilinearPoly.permute σ p).coeff (S.image σ) -
            (MultilinearPoly.permute σ p).coeff
              (insert (last m) ((S.image σ).erase (secondLast m)))) ^ 2
        else 0
      else 0) =
      (p.coeff S - p.coeff (insert j (S.erase i))) ^ 2 := by
  have hpred : secondLast m ∈ S.image σ ∧ last m ∉ S.image σ := by
    constructor
    · refine Finset.mem_image.mpr ?_
      exact ⟨i, hi, by simp [hσi]⟩
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨x, hxS, hx⟩
      have : x = j := by
        apply σ.injective
        simpa [hσj] using hx
      exact hj (this ▸ hxS)
  have hcoeff1 :
      (MultilinearPoly.permute σ p).coeff (S.image σ) = p.coeff S := by
    simp [MultilinearPoly.coeff_permute, Finset.image_image]
  let A : Finset (Fin (m + 2)) :=
    insert (last m) ((S.image σ).erase (secondLast m))
  have hcoeff2 :
      (MultilinearPoly.permute σ p).coeff A = p.coeff (insert j (S.erase i)) := by
    have himage :
        (insert j (S.erase i)).image σ =
          insert (σ j) ((S.image σ).erase (σ i)) := by
      simp [Finset.image_insert, Finset.image_erase, σ.injective, hσi, hσj]
    have h' :
        (insert (σ j) ((S.image σ).erase (σ i))).image σ.symm =
          insert j (S.erase i) := by
      have h := congrArg (fun t => t.image σ.symm) himage
      simpa [Finset.image_image] using h.symm
    have hA : A = insert (σ j) ((S.image σ).erase (σ i)) := by
      simp [A, hσi, hσj]
    have hpreimage : A.image σ.symm = insert j (S.erase i) := by
      simpa [hA] using h'
    have hinst : hde = instDecidableEqFin (m + 2) := by
      apply Subsingleton.elim
    subst hinst
    rw [MultilinearPoly.coeff_permute]
    simpa using congrArg (fun T => p.coeff T) hpreimage
  rw [hcoeff1, hcoeff2]
  simp [hpred.1, hpred.2]

private lemma coeffDiff_permute_image_zero_of_j_mem
    (σ : Equiv.Perm (Fin (m + 2))) (p : MultilinearPoly (m + 2))
    (j : Fin (m + 2)) (S : Finset (Fin (m + 2)))
    (hσj : σ j = last m) (hj : j ∈ S) :
    (if _h : secondLast m ∈ S.image σ then
        if last m ∉ S.image σ then
          ((MultilinearPoly.permute σ p).coeff (S.image σ) -
            (MultilinearPoly.permute σ p).coeff
              (insert (last m) ((S.image σ).erase (secondLast m)))) ^ 2
        else 0
      else 0) = 0 := by
  have hpred : ¬ (secondLast m ∈ S.image σ ∧ last m ∉ S.image σ) := by
    intro h
    exact h.2 (by
      refine Finset.mem_image.mpr ?_
      exact ⟨j, hj, by simp [hσj]⟩)
  by_cases h1 : secondLast m ∈ S.image σ
  · by_cases h2 : last m ∈ S.image σ
    · simp [h1, h2]
    · exact False.elim (hpred ⟨h1, h2⟩)
  · simp [h1]

private lemma coeffDiff_permute_image_zero_of_i_not_mem
    (σ : Equiv.Perm (Fin (m + 2))) (p : MultilinearPoly (m + 2))
    (i : Fin (m + 2)) (S : Finset (Fin (m + 2)))
    (hσi : σ i = secondLast m) (hi : i ∉ S) :
    (if _h : secondLast m ∈ S.image σ then
        if last m ∉ S.image σ then
          ((MultilinearPoly.permute σ p).coeff (S.image σ) -
            (MultilinearPoly.permute σ p).coeff
              (insert (last m) ((S.image σ).erase (secondLast m)))) ^ 2
        else 0
      else 0) = 0 := by
  have hpred : ¬ (secondLast m ∈ S.image σ ∧ last m ∉ S.image σ) := by
    intro h
    rcases Finset.mem_image.mp h.1 with ⟨x, hxS, hx⟩
    have : x = i := by
      apply σ.injective
      simpa [hσi] using hx
    exact hi (this ▸ hxS)
  by_cases h1 : secondLast m ∈ S.image σ
  · by_cases h2 : last m ∈ S.image σ
    · simp [h1, h2]
    · exact False.elim (hpred ⟨h1, h2⟩)
  · simp [h1]

/-- For `i ≠ j`, the sum `∑_{S ∋ i, j ∉ S} (p̂(S) - p̂((S \ {i}) ∪ {j}))²` equals the same sum
for the pair `(secondLast m, last m)` and the polynomial `p` permuted by `permToLastTwo i j`. -/
lemma sum_coeff_diff_eq_sum_coeff_diff_last_two_permute
    (p : MultilinearPoly (m + 2)) (i j : Fin (m + 2)) (hij : i ≠ j) :
    (∑ S : Finset (Fin (m + 2)),
        if _h : i ∈ S then
          if j ∉ S then
            (p.coeff S - p.coeff (insert j (S.erase i))) ^ 2
          else 0
        else 0) =
      ∑ S' : Finset (Fin (m + 2)),
        if _h : secondLast m ∈ S' then
          if last m ∉ S' then
            ((MultilinearPoly.permute (permToLastTwo (m := m) i j) p).coeff S' -
              (MultilinearPoly.permute (permToLastTwo (m := m) i j) p).coeff
                (insert (last m) (S'.erase (secondLast m)))) ^ 2
          else 0
        else 0 := by
  classical
  let σ := permToLastTwo (m := m) i j
  have hσi : σ i = secondLast m := by
    simpa [σ] using (permToLastTwo_apply_left (m := m) i j hij)
  have hσj : σ j = last m := by
    simpa [σ] using (permToLastTwo_apply_right (m := m) i j hij)
  refine (Finset.sum_bij
    (s := (Finset.univ : Finset (Finset (Fin (m + 2)))))
    (t := (Finset.univ : Finset (Finset (Fin (m + 2)))))
    (i := fun S _ => S.image σ)
    (f := fun S =>
      if h : i ∈ S then
        if j ∉ S then
          (p.coeff S - p.coeff (insert j (S.erase i))) ^ 2
        else 0
      else 0)
    (g := fun S' =>
      if h : secondLast m ∈ S' then
        if last m ∉ S' then
          ((MultilinearPoly.permute σ p).coeff S' -
            (MultilinearPoly.permute σ p).coeff
              (insert (last m) (S'.erase (secondLast m)))) ^ 2
        else 0
      else 0)) ?_ ?_ ?_ ?_
  · intro S _
    simp
  · intro S₁ _ S₂ _ hEq
    have h := congrArg (fun t => t.image σ.symm) hEq
    simpa [Finset.image_image] using h
  · intro S _
    refine ⟨S.image σ.symm, by simp, ?_⟩
    simp [Finset.image_image]
  · intro S _
    by_cases hi : i ∈ S
    · by_cases hj : j ∉ S
      · rw [coeffDiff_permute_image_eq (m := m) (σ := σ) (p := p) (i := i) (j := j)
            (S := S) hσi hσj hi hj]
        simp [hi, hj]
      · have hj' : j ∈ S := by
          simpa using hj
        rw [coeffDiff_permute_image_zero_of_j_mem (m := m) (σ := σ) (p := p)
          (j := j) (S := S) hσj hj']
        simp [hi, hj]
    · rw [coeffDiff_permute_image_zero_of_i_not_mem (m := m) (σ := σ) (p := p)
          (i := i) (S := S) hσi hi]
      simp [hi]

end CoeffDiffPermute

end Invariance.FKMW
