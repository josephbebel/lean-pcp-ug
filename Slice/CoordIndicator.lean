import Slice.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic
open Finset

namespace Slice

open BigOperators

variable {n m : ℕ}

/-! # Coordinate Indicators and Centered Functions

The coordinate indicators `x_i(S) = 1_{i ∈ S}` on the Johnson slice `Slice n m`, their centered
versions `ψ_i = x_i - m/n`, and the identity `∑ i, ψ_i = 0`. -/

/--
Coordinate indicator: `x_i(S) = 1` if `i ∈ S`, and `0` otherwise.
-/
noncomputable def coordIndicator (i : Fin n) : Slice n m → ℝ :=
  fun S => if i ∈ S.val then 1 else 0

notation "x_" i => coordIndicator i

/--
Centered coordinate indicator: `ψ_i = x_i - m/n`.

Since `i ∈ S` with probability `m/n` for a uniform `S`, `ψ_i` has mean zero; for `0 < m < n`
the `ψ_i` span the degree-1 functions of mean zero on the slice.
-/
noncomputable def centeredCoordIndicator (i : Fin n) : Slice n m → ℝ :=
  fun S => coordIndicator i S - (m : ℝ) / (n : ℝ)

notation "ψ_" i => centeredCoordIndicator i

/--
The sum of all centered coordinate indicators is identically zero:
`∑_i ψ_i(S) = ∑_i (x_i(S) - m/n) = |S| - n·(m/n) = m - m = 0`.
-/
lemma sum_centeredCoordIndicator_eq_zero (S : Slice n m) :
    ∑ i : Fin n, centeredCoordIndicator i S = 0 := by
  unfold centeredCoordIndicator coordIndicator
  rw [Finset.sum_sub_distrib]
  -- `∑ i, x_i(S) = |S|`.
  have h1 : ∑ i : Fin n, (if i ∈ S.val then (1 : ℝ) else 0) = (S.val.card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  have h2 : ∑ i : Fin n, ((m : ℝ) / (n : ℝ)) = (n : ℝ) * ((m : ℝ) / (n : ℝ)) := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  rw [h1, h2]
  simp only [S.property]
  by_cases hn : n = 0
  · -- If `n = 0`, then `S` is empty, so `m = 0`.
    subst hn
    have hm : m = 0 := by
      have h_card_eq : S.val.card = m := S.property
      have h_univ_card : (Finset.univ : Finset (Fin 0)).card = 0 := by simp
      have h_subset : S.val ⊆ (Finset.univ : Finset (Fin 0)) := by apply Finset.subset_univ
      have : S.val.card ≤ 0 := by
        calc S.val.card ≤ (Finset.univ : Finset (Fin 0)).card := Finset.card_le_card h_subset
          _ = 0 := h_univ_card
      omega
    subst hm
    simp
  · have hn' : (n : ℝ) ≠ 0 := by simp [hn]
    field_simp [hn']
    ring

/-- The function `S ↦ ∑_i ψ_i(S)` is zero (pointwise form: `sum_centeredCoordIndicator_eq_zero`). -/
lemma sum_centeredCoordIndicator_fun_eq_zero (m k : ℕ) :
    (fun S : Slice m k => ∑ i : Fin m, centeredCoordIndicator i S) = 0 := by
  ext S
  simp only [Pi.zero_apply]
  exact sum_centeredCoordIndicator_eq_zero S

end Slice
