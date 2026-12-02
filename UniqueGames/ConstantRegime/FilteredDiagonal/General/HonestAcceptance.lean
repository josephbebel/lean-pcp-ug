import Boolean.FiniteGroup.Basic
import UniqueGames.ConstantRegime.FilteredDiagonal.General.VerifierObject
import Boolean.FiniteGroup.ZModPiOrthogonality

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.General.HonestAcceptance

Object-level honest acceptance probabilities for the general filtered-diagonal verifier.

This file averages the pointwise honest acceptance criterion over the random answer shift `a`.
For a fixed tail increment `b`, honest acceptance is:

* `1` if the chosen singleton line evaluates to `0` on `b`;
* `1 / q^ℓ` otherwise.

This is the direct verifier-object analogue of the singleton acceptance coefficient.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

theorem filteredDiagAnswer_card
    {q ℓ : ℕ} [NeZero q] :
    Fintype.card (FilteredDiagAnswer q ℓ) = q ^ ℓ := by
  simp [FilteredDiagAnswer]

theorem avg_indicator_filteredDiagEdgeAccepts_honest_eq
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (σ : Equiv.Perm (Fin m)) (i : Fin m)
    (X : FilteredDiagQuerySpace q m r ℓ)
    (b : FilteredDiagAmbient q m r) :
    avg (fun a : FilteredDiagAnswer q ℓ =>
      if filteredDiagEdgeAccepts
          (filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) i)
          (filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) (σ i))
          σ X a b then (1 : ℝ) else 0)
      =
    if b (filteredDiagDiagTuple (r := r) i) = 0 then
      1
    else
      1 / (q ^ ℓ : ℝ) := by
  classical
  let s : ZMod q := b (filteredDiagDiagTuple (r := r) i)
  have hpred :
      (fun a : FilteredDiagAnswer q ℓ =>
        if filteredDiagEdgeAccepts
            (filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) i)
            (filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) (σ i))
            σ X a b then (1 : ℝ) else 0)
        =
      (fun a : FilteredDiagAnswer q ℓ => if s • a = 0 then (1 : ℝ) else 0) := by
    funext a
    simp [s, filteredDiagEdgeAccepts_honest_iff]
  rw [hpred]
  by_cases hs : s = 0
  · have hall :
        (fun a : FilteredDiagAnswer q ℓ => if s • a = 0 then (1 : ℝ) else 0)
          =
        (fun _ : FilteredDiagAnswer q ℓ => (1 : ℝ)) := by
      funext a
      simp [hs]
    have hbzero : b (filteredDiagDiagTuple (r := r) i) = 0 := by
      simpa [s] using hs
    rw [hall]
    simp [avg, Probability.avg, hbzero]
  · have hiff :
        ∀ a : FilteredDiagAnswer q ℓ, s • a = 0 ↔ a = 0 := by
      intro a
      constructor
      · intro ha
        exact (smul_eq_zero.mp ha).resolve_left hs
      · intro ha
        simp [ha]
    have hfun :
        (fun a : FilteredDiagAnswer q ℓ => if s • a = 0 then (1 : ℝ) else 0)
          =
        (fun a : FilteredDiagAnswer q ℓ => if a ∈ ({0} : Finset (FilteredDiagAnswer q ℓ)) then (1 : ℝ) else 0) := by
      funext a
      simp [hiff a]
    have hbne : b (filteredDiagDiagTuple (r := r) i) ≠ 0 := by
      intro hb
      exact hs (by simpa [s] using hb)
    rw [hfun]
    change Probability.avg
          (fun a : FilteredDiagAnswer q ℓ =>
            if a ∈ ({0} : Finset (FilteredDiagAnswer q ℓ)) then (1 : ℝ) else 0)
        =
      if b (filteredDiagDiagTuple (r := r) i) = 0 then
        1
      else
        1 / (q ^ ℓ : ℝ)
    rw [Probability.avg_indicator_finset ({0} : Finset (FilteredDiagAnswer q ℓ))]
    rw [filteredDiagAnswer_card]
    simp [hbne]

theorem avg_indicator_filteredDiagEdgeAccepts_honest_basisVector_eq
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (σ : Equiv.Perm (Fin m)) (i : Fin m)
    (X : FilteredDiagQuerySpace q m r ℓ) :
    avg (fun a : FilteredDiagAnswer q ℓ =>
      if filteredDiagEdgeAccepts
          (filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) i)
          (filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) (σ i))
          σ X a (filteredDiagBasisVector (q := q) (m := m) (r := r) i) then (1 : ℝ) else 0)
      =
    1 / (q ^ ℓ : ℝ) := by
  rw [avg_indicator_filteredDiagEdgeAccepts_honest_eq
    (q := q) (m := m) (r := r) (ℓ := ℓ) σ i X
    (filteredDiagBasisVector (q := q) (m := m) (r := r) i)]
  rw [filteredDiagBasisVector_apply_diag]
  simp

end

end UniqueGames.ConstantRegime
