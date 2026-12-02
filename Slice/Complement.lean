import Slice.Basic

/-!
# Complementation on the Johnson slice

The complement map `Slice n m → Slice n (n - m)`, its inverse for `m ≤ n` (`complEquiv`), the
transport `complFun` of functions to the complementary slice, and the compatibility of
complementation with the elementary swap (`compl_swap`, `complInv_swap`).
-/

open Finset

namespace Slice


noncomputable section

section

variable {n m : ℕ}

/-- Complement map `Slice n m → Slice n (n - m)`. -/
def compl (S : Slice n m) : Slice n (n - m) :=
  ⟨(S.1ᶜ : Finset (Fin n)), by
    -- `card Sᶜ = n - card S = n - m`.
    simp only [card_compl, Fintype.card_fin, S.2]⟩

/-- Inverse complement map `Slice n (n - m) → Slice n m`, using `m ≤ n`. -/
def complInv (hmn : m ≤ n) (T : Slice n (n - m)) : Slice n m :=
  ⟨(T.1ᶜ : Finset (Fin n)), by
    have hcard : (T.1ᶜ : Finset (Fin n)).card = n - (n - m) := by
      simp only [card_compl, Fintype.card_fin, T.2]
    simpa [Nat.sub_sub_self hmn] using hcard⟩

lemma complInv_compl (hmn : m ≤ n) (S : Slice n m) : complInv (n := n) (m := m) hmn (compl S) = S := by
  ext i
  simp [compl, complInv]

lemma compl_complInv (hmn : m ≤ n) (T : Slice n (n - m)) :
    compl (complInv (n := n) (m := m) hmn T) = T := by
  ext i
  simp [compl, complInv]

/-- Complementing is an equivalence when `m ≤ n`. -/
def complEquiv (hmn : m ≤ n) : Slice n m ≃ Slice n (n - m) where
  toFun := compl
  invFun := complInv (n := n) (m := m) hmn
  left_inv := complInv_compl (n := n) (m := m) hmn
  right_inv := compl_complInv (n := n) (m := m) hmn

/-- Transport a function on the `m`-slice to the complementary `(n-m)`-slice. -/
def complFun (hmn : m ≤ n) (f : Slice n m → ℝ) : Slice n (n - m) → ℝ :=
  fun T => f (complInv (n := n) (m := m) hmn T)

lemma compl_swap {n m : ℕ} (S : Slice n m) (a b : Fin n)
    (ha : a ∈ (S : Finset _)) (hb : b ∉ (S : Finset _)) :
    compl (Slice.swap S a ha b hb) =
      Slice.swap (compl S) b (by simpa [compl] using hb) a (by simpa [compl] using ha) := by
  classical
  let : DecidableEq (Fin n) := instDecidableEqFin n
  ext x
  by_cases hxa : x = a
  · subst hxa
    have hxb : x ≠ b := by
      intro h
      subst h
      exact hb ha
    simp only [compl, swap_val, compl_insert, compl_erase, mem_erase, ne_eq, hxb, not_false_eq_true,
      mem_insert, mem_compl, ha, not_true_eq_false, or_false, and_self, and_false]
  · by_cases hxb : x = b
    · subst hxb
      simp only [compl, swap_val, compl_insert, compl_erase, mem_erase, ne_eq, not_true_eq_false,
        mem_insert, hxa, mem_compl, hb, not_false_eq_true, or_true, and_true, or_self]
    · simp only [compl, swap_val, compl_insert, compl_erase, mem_erase, ne_eq, hxb,
      not_false_eq_true, mem_insert, hxa, mem_compl, false_or, true_and]

lemma complInv_swap {n m : ℕ} (hmn : m ≤ n) (T : Slice n (n - m)) (a b : Fin n)
    (ha : a ∈ (T : Finset _)) (hb : b ∉ (T : Finset _)) :
    complInv (n := n) (m := m) hmn (Slice.swap T a ha b hb) =
      Slice.swap (complInv (n := n) (m := m) hmn T)
        b (by simpa [complInv, Finset.mem_compl] using hb)
        a (by simpa [complInv, Finset.mem_compl] using ha) := by
  classical
  let : DecidableEq (Fin n) := instDecidableEqFin n
  let S : Slice n m := complInv (n := n) (m := m) hmn T
  have hST : compl (n := n) (m := m) S = T := by
    simpa [S] using (compl_complInv (n := n) (m := m) hmn T)
  have hbS : b ∈ (S : Finset _) := by
    simpa [S, complInv, Finset.mem_compl] using hb
  have haS : a ∉ (S : Finset _) := by
    simpa [S, complInv, Finset.mem_compl] using ha
  have hswap := compl_swap (n := n) (m := m) (S := S) (a := b) (b := a) hbS haS
  have hswap' :
      compl (n := n) (m := m) (Slice.swap S b hbS a haS) = Slice.swap T a ha b hb := by
    simpa [hST] using hswap
  have := congrArg (complInv (n := n) (m := m) hmn) hswap'
  simpa [complInv_compl (n := n) (m := m) hmn, S] using this.symm

end

end

end Slice
