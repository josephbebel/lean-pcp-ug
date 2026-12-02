import Slice.Basic

/-!
# Preimages of a single shift

Which slices `T` satisfy `Slice.shift i j hij T = S`: only `S` itself when `j ∈ S`, and in
general either `T = S` or `T` is a slice on which the shift fires.
-/

namespace Slice
variable [DecidableEq (Fin n)]
/-- If the target `S` contains `j`, then the only shift-preimage of `S` is `S` itself.

This holds because shift removes `j` when it fires (replacing `j` with `i`),
so a slice containing `j` cannot be the output of an active shift. -/
lemma shift_eq_self_of_target_has_j {i j : Fin n} (hij : i < j)
    (T S : Slice n m) (hS : j ∈ (S : Finset (Fin n)))
    (hshift : Slice.shift i j hij T = S) :
    T = S := by
  classical
  unfold Slice.shift at hshift
  by_cases hguard : j ∈ (T : Finset _) ∧ i ∉ (T : Finset _)
  · -- The shift fires and replaces `j` by `i`, so the output lacks `j`.
    simp [hguard] at hshift
    -- But S = insert i (T.1.erase j), which doesn't contain j
    have hj_not_in : j ∉ insert i (T.1.erase j) := by
      simp [Finset.mem_insert, Finset.mem_erase]
      exact (ne_of_lt hij).symm
    -- Contradiction: hshift says S.1 = insert i (T.1.erase j), but j ∈ S.1
    have hS_eq : (S : Finset (Fin n)) = insert i (T.1.erase j) := by
      exact (congrArg Subtype.val hshift).symm
    rw [hS_eq] at hS
    exact absurd hS hj_not_in
  · -- The shift does not fire and is the identity.
    simp [hguard] at hshift
    exact hshift

/-- Preimage classification for `(i,j)`-shift.

If `Slice.shift i j T = S`, then either:
1. `T = S` (the shift did not fire), or
2. the shift fired on `T`: `j ∈ T`, `i ∉ T`, and `S = (T \ {j}) ∪ {i}`. -/
lemma shift_to_F'_fiber_preimage {i j : Fin n} (hij : i < j)
    (T S : Slice n m)
    (hshift : Slice.shift i j hij T = S) :
    T = S ∨ (j ∈ (T : Finset _) ∧ i ∉ (T : Finset _) ∧
      ∃ (hcard : (insert i (T.1.erase j)).card = m), S = ⟨insert i (T.1.erase j), hcard⟩) := by
  classical
  unfold Slice.shift at hshift
  by_cases hguard : j ∈ (T : Finset _) ∧ i ∉ (T : Finset _)
  · -- Guard fires: shift T = ⟨insert i (T.1.erase j), _⟩ = S
    simp [hguard] at hshift
    right
    use hguard.1, hguard.2
    have h_eq : (S : Finset (Fin n)) = insert i (T.1.erase j) :=
      (congrArg Subtype.val hshift).symm
    use h_eq ▸ S.property
    exact hshift.symm
  · -- Guard doesn't fire: T = S
    simp [hguard] at hshift
    left
    exact hshift

end Slice
