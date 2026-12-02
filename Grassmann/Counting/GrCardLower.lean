import Grassmann.Counting.GrCard

/-!
# A lower bound on the number of `ℓ`-spaces

`[n choose ℓ]_2 ≥ 2^{ℓ(n-ℓ)}`: the Gaussian binomial is at least the number of `ℓ × (n-ℓ)`
matrices over `F₂`, which is the count one gets from the reduced row-echelon parametrization by
keeping only the generic pivot pattern.

The proof does not build that parametrization. It runs the incidence recursion
`grCard_mul_pow_sub_one` of `Grassmann.Counting.GrCard` downward, where the content is the
inequality

    2^{n-ℓ}·(2^ℓ - 1) ≤ 2^n - 1 ,

i.e. `2^n - 2^{n-ℓ} ≤ 2^n - 1`, which holds because `2^{n-ℓ} ≥ 1`.

This is one of the two counting facts `UniqueGames.DKKMS.exists_offListRandomization` needs: the
union bound there runs over the `2^n` global linear functions and has to be beaten by the number
of `ℓ`-spaces available to randomize over.
-/

noncomputable section

namespace Grassmann


/-- The arithmetic step of the induction: `2^{n-ℓ-1}·(2^{ℓ+1} - 1) ≤ 2^n - 1` for `ℓ + 1 ≤ n`.

The product is `2^n - 2^{n-ℓ-1}` in truncated `ℕ` subtraction, and the bound is exactly
`2^{n-ℓ-1} ≥ 1`. -/
theorem pow_mul_pred_le (n ell : ℕ) (h : ell + 1 ≤ n) :
    2 ^ (n - ell - 1) * (2 ^ (ell + 1) - 1) ≤ 2 ^ n - 1 := by
  have hsplit : 2 ^ (n - ell - 1) * 2 ^ (ell + 1) = 2 ^ n := by
    rw [← pow_add]
    congr 1
    omega
  have hpos : 1 ≤ 2 ^ (n - ell - 1) := Nat.one_le_two_pow
  have hexp : 2 ^ (n - ell - 1) * (2 ^ (ell + 1) - 1)
      = 2 ^ (n - ell - 1) * 2 ^ (ell + 1) - 2 ^ (n - ell - 1) := by
    rw [Nat.mul_sub, mul_one]
  omega

/-- **`2^{ℓ(n-ℓ)} ≤ [n choose ℓ]_2`** for `ℓ ≤ n`.  By induction on `ℓ` through the incidence
recursion. -/
theorem pow_le_grCard (ell : ℕ) : ∀ n : ℕ, ell ≤ n → 2 ^ (ell * (n - ell)) ≤ grCard n ell := by
  induction ell with
  | zero =>
      intro n _
      simp [grCard_zero]
  | succ e ih =>
      intro n hn
      -- the recursion at `(n, e+1)`, and the inductive bound at `(n-1, e)`
      have hrec := grCard_mul_pow_sub_one n (e + 1) (by omega)
      have hih := ih (n - 1) (by omega)
      have hdim : n - 1 - e = n - e - 1 := by omega
      rw [hdim] at hih
      have hCpos : 0 < 2 ^ (e + 1) - 1 := by
        have : 2 ≤ 2 ^ (e + 1) := by
          calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      -- compare the two sides of the recursion
      refine Nat.le_of_mul_le_mul_right ?_ hCpos
      rw [hrec]
      have hstep : 2 ^ ((e + 1) * (n - (e + 1))) * (2 ^ (e + 1) - 1)
          ≤ (2 ^ n - 1) * 2 ^ (e * (n - e - 1)) := by
        have hfac : 2 ^ ((e + 1) * (n - (e + 1)))
            = 2 ^ (e * (n - e - 1)) * 2 ^ (n - e - 1) := by
          rw [← pow_add]
          congr 1
          have : n - (e + 1) = n - e - 1 := by omega
          rw [this]
          ring
        calc 2 ^ ((e + 1) * (n - (e + 1))) * (2 ^ (e + 1) - 1)
            = 2 ^ (e * (n - e - 1)) * (2 ^ (n - e - 1) * (2 ^ (e + 1) - 1)) := by
              rw [hfac]; ring
          _ ≤ 2 ^ (e * (n - e - 1)) * (2 ^ n - 1) :=
              Nat.mul_le_mul_left _ (pow_mul_pred_le n e hn)
          _ = (2 ^ n - 1) * 2 ^ (e * (n - e - 1)) := by ring
      exact le_trans hstep (Nat.mul_le_mul_left _ hih)

end Grassmann
