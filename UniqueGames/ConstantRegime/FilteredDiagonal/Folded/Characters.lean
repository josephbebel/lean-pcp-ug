import UniqueGames.ConstantRegime.FilteredDiagonal.Folded.Sector

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Folded.Characters

Character-level folded-sector criterion for the general filtered-diagonal gadget.

This file formalizes the filtered-diagonal Section 4 converse:

for a nonzero answer frequency `α`, a codebook query character transforms under the folding
shift by the honest additive-character factor if and only if its codebook coefficient sum is `1`.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

theorem filteredDiagQueryChar_codebookFreq_shift_iff_coeffSum_eq_one
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (α : FilteredDiagAnswer q ℓ) (hα : α ≠ 0) (c : Fin m → ZMod q) :
    (∀ X a,
      filteredDiagQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) α
          (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c)
          (X + filteredDiagShift (q := q) (m := m) (r := r) (ℓ := ℓ) a)
        =
      stdLinearAddCharPi (q := q) (ι := Fin ℓ) α a
        *
      filteredDiagQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) α
        (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c) X)
      ↔
    (∑ i : Fin m, c i) = 1 := by
  constructor
  · intro hshift
    have hdiagChars :
        ∀ a,
          stdLinearAddCharPi (q := q) (ι := Fin ℓ)
              (fun j =>
                filteredDiagDiagSum (q := q) (m := m) (r := r)
                    (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c)
                  * α j) a
            =
          stdLinearAddCharPi (q := q) (ι := Fin ℓ) α a := by
      intro a
      have hgen :=
        filteredDiagQueryChar_shift (q := q) (m := m) (r := r) (ℓ := ℓ) α
          (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c) 0 a
      rw [hshift 0 a] at hgen
      have hzero :
          filteredDiagQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) α
              (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c) 0
            =
          1 := by
        unfold filteredDiagQueryChar filteredDiagQueryCharCoeff filteredDiagFlattenQuery stdLinearAddCharPi
        simp
      simpa [hzero] using hgen.symm
    obtain ⟨j, hj⟩ : ∃ j : Fin ℓ, α j ≠ 0 := by
      by_contra h
      apply hα
      funext j
      by_contra hj'
      exact h ⟨j, hj'⟩
    let a0 : Fin ℓ → ZMod q := Function.update 0 j 1
    have heval := hdiagChars a0
    have hsimpLeft :
        stdLinearAddCharPi (q := q) (ι := Fin ℓ)
            (fun k =>
              filteredDiagDiagSum (q := q) (m := m) (r := r)
                  (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c)
                * α k) a0
          =
        ZMod.stdAddChar (N := q)
          (filteredDiagDiagSum (q := q) (m := m) (r := r)
              (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c)
            * α j) := by
      unfold stdLinearAddCharPi
      simp [a0]
      rw [Finset.prod_eq_single j]
      · simp
      · intro k hk hkj
        simp [hkj]
      · simp
    have hsimpRight :
        stdLinearAddCharPi (q := q) (ι := Fin ℓ) α a0
          =
        ZMod.stdAddChar (N := q) (α j) := by
      unfold stdLinearAddCharPi
      simp [a0]
      rw [Finset.prod_eq_single j]
      · simp
      · intro k hk hkj
        simp [hkj]
      · simp
    rw [hsimpLeft, hsimpRight] at heval
    have hmulEq :
        filteredDiagDiagSum (q := q) (m := m) (r := r)
            (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c)
          * α j
        =
        α j := by
      exact ZMod.injective_stdAddChar heval
    have hsumEq :
        filteredDiagDiagSum (q := q) (m := m) (r := r)
            (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c)
        = 1 := by
      have hsub : (filteredDiagDiagSum (q := q) (m := m) (r := r)
            (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c) - 1) * α j = 0 := by
        rw [sub_mul, one_mul, sub_eq_zero]
        exact hmulEq
      have hfactor :
          filteredDiagDiagSum (q := q) (m := m) (r := r)
              (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c) - 1 = 0 := by
        exact (mul_eq_zero.mp hsub).resolve_right hj
      exact sub_eq_zero.mp hfactor
    rw [filteredDiagCodebookFreq_diagSum_eq_coeffSum] at hsumEq
    exact hsumEq
  · intro hsum X a
    exact filteredDiagCodebookFreq_queryChar_shift_of_coeffSum_eq_one
      (q := q) (m := m) (r := r) (ℓ := ℓ) α c hsum X a

end

end UniqueGames.ConstantRegime
