import UniqueGames.ConstantRegime.Triangle.Codebook
import Mathlib.Data.Finset.Card

/-!
# UniqueGames.ConstantRegime.Triangle.SupportSpectrum

Exact support-size spectral classification for the concrete triangle codebook.

This file packages the `Core3` dichotomy into the form actually needed downstream:

* singleton supports have raw pure eigenvalue exactly `3 / 4`;
* supports of size at least `2` have raw pure eigenvalue at most `9 / 16`;
* therefore any nonempty selected codeword with eigenvalue `> 9 / 16`
  must come from a singleton support.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

section TriangleBasisSpectrum

variable {n2 n3 n4 : ℕ}

theorem rawPureEigenvalue_triangleBasisSelected_le_nineSixteenths_of_card_ne_one
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (S : Finset (Fin 3))
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hS : S.Nonempty)
    (hcard : S.card ≠ 1) :
    rawPureEigenvalue
      (n2 := n2) (n3 := n3) (n4 := n4)
      (selectedCodeword (triangleHead a b) u v S)
      ≤
    (9 : ℝ) / 16 := by
  have hcardpos : 0 < S.card := Finset.card_pos.mpr hS
  have hcardge : 1 ≤ S.card := Nat.succ_le_of_lt hcardpos
  have hlt : 1 < S.card := by
    rcases Nat.eq_or_lt_of_le hcardge with hone | hlt
    · exact False.elim (hcard hone.symm)
    · exact hlt
  exact
    rawPureEigenvalue_triangleBasisSelected_le_nineSixteenths_of_one_lt_card
      (a := a) (b := b) (u := u) (v := v) (S := S)
      ha hb hab hu hv hlt

theorem exists_singleton_of_rawPureEigenvalue_gt_nineSixteenths
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (S : Finset (Fin 3))
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hS : S.Nonempty)
    (hspec :
      (9 : ℝ) / 16 <
        rawPureEigenvalue
          (n2 := n2) (n3 := n3) (n4 := n4)
          (selectedCodeword (triangleHead a b) u v S)) :
    ∃ i : Fin 3, S = {i} := by
  by_contra hnot
  have hcard : S.card ≠ 1 := by
    intro hone
    rcases Finset.card_eq_one.mp hone with ⟨i, hi⟩
    exact hnot ⟨i, hi⟩
  have hle :
      rawPureEigenvalue
        (n2 := n2) (n3 := n3) (n4 := n4)
        (selectedCodeword (triangleHead a b) u v S)
        ≤
      (9 : ℝ) / 16 :=
    rawPureEigenvalue_triangleBasisSelected_le_nineSixteenths_of_card_ne_one
      (a := a) (b := b) (u := u) (v := v) (S := S)
      ha hb hab hu hv hS hcard
  exact (not_le_of_gt hspec) hle

theorem rawPureEigenvalue_triangleBasisSelected_gt_nineSixteenths_iff_singleton
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (S : Finset (Fin 3))
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hS : S.Nonempty) :
    (9 : ℝ) / 16 <
        rawPureEigenvalue
          (n2 := n2) (n3 := n3) (n4 := n4)
          (selectedCodeword (triangleHead a b) u v S)
      ↔
    ∃ i : Fin 3, S = {i} := by
  constructor
  · intro hspec
    exact exists_singleton_of_rawPureEigenvalue_gt_nineSixteenths
      (a := a) (b := b) (u := u) (v := v) (S := S)
      ha hb hab hu hv hS hspec
  · rintro ⟨i, rfl⟩
    have hcoord : Function.Injective fun k : Fin 3 => (u k, v k) := by
      intro x y hxy
      exact hu (by simpa using congrArg Prod.fst hxy)
    have heq :
        rawPureEigenvalue
          (n2 := n2) (n3 := n3) (n4 := n4)
          (selectedCodeword (triangleHead a b) u v ({i} : Finset (Fin 3)))
          =
        (3 : ℝ) / 4 :=
      rawPureEigenvalue_triangleBasisSelected_eq_threeQuarters_of_card_eq_one
        (a := a) (b := b) (u := u) (v := v) (S := ({i} : Finset (Fin 3)))
        ha hb hab hcoord (by simp)
    rw [heq]
    norm_num

theorem rawPureEigenvalue_triangleBasisSelected_eq_threeQuarters_iff_singleton
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (S : Finset (Fin 3))
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hS : S.Nonempty) :
    rawPureEigenvalue
        (n2 := n2) (n3 := n3) (n4 := n4)
        (selectedCodeword (triangleHead a b) u v S)
      =
    (3 : ℝ) / 4
      ↔
    ∃ i : Fin 3, S = {i} := by
  constructor
  · intro heq
    have hgt :
        (9 : ℝ) / 16 <
          rawPureEigenvalue
            (n2 := n2) (n3 := n3) (n4 := n4)
            (selectedCodeword (triangleHead a b) u v S) := by
      rw [heq]
      norm_num
    exact
      (rawPureEigenvalue_triangleBasisSelected_gt_nineSixteenths_iff_singleton
        (a := a) (b := b) (u := u) (v := v) (S := S)
        ha hb hab hu hv hS).mp hgt
  · rintro ⟨i, rfl⟩
    have hcoord : Function.Injective fun k : Fin 3 => (u k, v k) := by
      intro x y hxy
      exact hu (by simpa using congrArg Prod.fst hxy)
    exact
      rawPureEigenvalue_triangleBasisSelected_eq_threeQuarters_of_card_eq_one
        (a := a) (b := b) (u := u) (v := v) (S := ({i} : Finset (Fin 3)))
        ha hb hab hcoord (by simp)

end TriangleBasisSpectrum

end

end UniqueGames.ConstantRegime
