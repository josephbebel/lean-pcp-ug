import UniqueGames.ConstantRegime.Triangle.SupportSpectrum
import Mathlib.Data.Finset.Card

/-!
# UniqueGames.ConstantRegime.Triangle.LazySpectrum

Lazy near-`1` spectral classification for the concrete triangle codebook.

This packages the exact support-size classification from `Core4` into the threshold form used by
near-`1` pinning statements: singleton supports are the only selected codewords whose lazy
eigenvalue lies above an explicit threshold.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

section TriangleLazySpectrum

variable {n2 n3 n4 : ℕ}

/-- The lazy spectral transform of a raw eigenvalue. -/
def lazyRawPureEigenvalue (γ : ℝ) (s : Tensor [n2, n3, n4]) : ℝ :=
  γ + (1 - γ) * rawPureEigenvalue (n2 := n2) (n3 := n3) (n4 := n4) s

theorem lazyRawPureEigenvalue_triangleBasisSelected_eq_good_of_card_eq_one
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (S : Finset (Fin 3))
    (γ : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hu : Function.Injective u)
    (hS : S.card = 1) :
    lazyRawPureEigenvalue
      (n2 := n2) (n3 := n3) (n4 := n4)
      γ
      (selectedCodeword (triangleHead a b) u v S)
      =
    1 - (1 - γ) / 4 := by
  have hcoord : Function.Injective fun k : Fin 3 => (u k, v k) := by
    intro x y hxy
    exact hu (by simpa using congrArg Prod.fst hxy)
  rw [lazyRawPureEigenvalue]
  rw [rawPureEigenvalue_triangleBasisSelected_eq_threeQuarters_of_card_eq_one
    (a := a) (b := b) (u := u) (v := v) (S := S) ha hb hab hcoord hS]
  ring

theorem lazyRawPureEigenvalue_triangleBasisSelected_le_bad_of_card_ne_one
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (S : Finset (Fin 3))
    (γ : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hS : S.Nonempty)
    (hcard : S.card ≠ 1)
    (hγ : γ ≤ 1) :
    lazyRawPureEigenvalue
      (n2 := n2) (n3 := n3) (n4 := n4)
      γ
      (selectedCodeword (triangleHead a b) u v S)
      ≤
    1 - 7 * (1 - γ) / 16 := by
  rw [lazyRawPureEigenvalue]
  have hraw :
      rawPureEigenvalue
        (n2 := n2) (n3 := n3) (n4 := n4)
        (selectedCodeword (triangleHead a b) u v S)
        ≤
      (9 : ℝ) / 16 :=
    rawPureEigenvalue_triangleBasisSelected_le_nineSixteenths_of_card_ne_one
      (a := a) (b := b) (u := u) (v := v) (S := S)
      ha hb hab hu hv hS hcard
  have hmul : (1 - γ) * rawPureEigenvalue (n2 := n2) (n3 := n3) (n4 := n4)
      (selectedCodeword (triangleHead a b) u v S)
      ≤
    (1 - γ) * ((9 : ℝ) / 16) := by
    have hnonneg : 0 ≤ 1 - γ := by linarith
    exact mul_le_mul_of_nonneg_left hraw hnonneg
  have htarget :
      γ + (1 - γ) * ((9 : ℝ) / 16) = 1 - 7 * (1 - γ) / 16 := by
    ring
  calc
    γ + (1 - γ) * rawPureEigenvalue (n2 := n2) (n3 := n3) (n4 := n4)
        (selectedCodeword (triangleHead a b) u v S)
        ≤ γ + (1 - γ) * ((9 : ℝ) / 16) := by
          exact add_le_add_right hmul γ
    _ = 1 - 7 * (1 - γ) / 16 := htarget

theorem lazyRawPureEigenvalue_triangleBasisSelected_gt_threshold_iff_singleton
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (S : Finset (Fin 3))
    (γ τ : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hS : S.Nonempty)
    (hτlo : (1 - γ) / 4 < τ)
    (hτhi : τ < 7 * (1 - γ) / 16) :
    1 - τ <
        lazyRawPureEigenvalue
          (n2 := n2) (n3 := n3) (n4 := n4)
          γ
          (selectedCodeword (triangleHead a b) u v S)
      ↔
    ∃ i : Fin 3, S = {i} := by
  constructor
  · intro hlt
    by_contra hnot
    have hcard : S.card ≠ 1 := by
      intro hone
      rcases Finset.card_eq_one.mp hone with ⟨i, hi⟩
      exact hnot ⟨i, hi⟩
    have hbad :
        lazyRawPureEigenvalue
          (n2 := n2) (n3 := n3) (n4 := n4)
          γ
          (selectedCodeword (triangleHead a b) u v S)
        ≤
      1 - 7 * (1 - γ) / 16 :=
      lazyRawPureEigenvalue_triangleBasisSelected_le_bad_of_card_ne_one
        (a := a) (b := b) (u := u) (v := v) (S := S) (γ := γ)
        ha hb hab hu hv hS hcard (by linarith)
    have hcut : 1 - 7 * (1 - γ) / 16 < 1 - τ := by linarith
    exact (not_le_of_gt hlt) (le_trans hbad (by linarith))
  · rintro ⟨i, rfl⟩
    have hgood :
        lazyRawPureEigenvalue
          (n2 := n2) (n3 := n3) (n4 := n4)
          γ
          (selectedCodeword (triangleHead a b) u v ({i} : Finset (Fin 3)))
        =
      1 - (1 - γ) / 4 :=
      lazyRawPureEigenvalue_triangleBasisSelected_eq_good_of_card_eq_one
        (a := a) (b := b) (u := u) (v := v) (S := ({i} : Finset (Fin 3))) (γ := γ)
        ha hb hab hu (by simp)
    rw [hgood]
    linarith

end TriangleLazySpectrum

end

end UniqueGames.ConstantRegime
