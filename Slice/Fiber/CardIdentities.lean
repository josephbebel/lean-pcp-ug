import Slice.Card

/-!
# Fiber-slice cardinality identities

`|Ω_{n,r}| · r · (n-r) = |Ω_{n,r-1}| · N · (N-1)` where `N = n - r + 1`, in both
ℕ and ℝ form. Pure cardinality arithmetic, used to normalize the energy of a slice function
against its fiber decomposition.
-/

namespace Slice

variable {n r : ℕ}

/--
**Cardinality identity for energy normalization** (ℕ version).
`|Ω_{n,r}| · r · (n-r) = |Ω_{n,r-1}| · N · (N-1)` where `N = n - r + 1`.
-/
lemma slice_card_energy_identity_nat (hr : 0 < r) (hrn : r < n)
    (N : ℕ) (hN : N = n - r + 1) :
    (Fintype.card (Slice n r)) * (r * (n - r)) =
      (Fintype.card (Slice n (r - 1))) * (N * (N - 1)) := by
  have h := slice_card_mul_identity (n:=n) hr
  have h_N_eq : n - (r - 1) = N := by rw [hN]; omega
  rw [h_N_eq] at h
  have h_N_minus_1 : N - 1 = n - r := by rw [hN]; omega
  have h_comm : Fintype.card (Slice n r) * r = Fintype.card (Slice n (r - 1)) * N := by
    rw [mul_comm, ← h, mul_comm]
  calc Fintype.card (Slice n r) * (r * (n - r))
      = Fintype.card (Slice n r) * r * (n - r) := by ring
    _ = Fintype.card (Slice n r) * r * (N - 1) := by rw [← h_N_minus_1]
    _ = (Fintype.card (Slice n (r - 1)) * N) * (N - 1) := by rw [← h_comm]
    _ = Fintype.card (Slice n (r - 1)) * (N * (N - 1)) := by ring

/--
**Cardinality identity for energy normalization** (ℝ version).
`|Ω_{n,r}| · r · (n-r) = |Ω_{n,r-1}| · N · (N-1)` where `N = n - r + 1`.
-/
lemma slice_card_energy_identity (hr : 0 < r) (hrn : r < n)
    (N : ℕ) (hN : N = n - r + 1) :
    (Fintype.card (Slice n r) : ℝ) * ((r : ℝ) * (n - r : ℝ)) =
      (Fintype.card (Slice n (r - 1)) : ℝ) * ((N : ℝ) * ((N - 1) : ℝ)) := by
  have hr_le_n : r ≤ n := Nat.le_of_lt hrn
  have hN_ge_1 : 1 ≤ N := by rw [hN]; omega
  have h := slice_card_energy_identity_nat hr hrn N hN
  calc (Fintype.card (Slice n r) : ℝ) * ((r : ℝ) * ((n : ℝ) - (r : ℝ)))
      = (Fintype.card (Slice n r) : ℝ) * ((r : ℝ) * ((n - r : ℕ) : ℝ)) := by
        congr 2; exact (Nat.cast_sub hr_le_n).symm
    _ = ((Fintype.card (Slice n r)) * (r * (n - r)) : ℕ) := by push_cast; ring
    _ = ((Fintype.card (Slice n (r - 1))) * (N * (N - 1)) : ℕ) := by rw [h]
    _ = (Fintype.card (Slice n (r - 1)) : ℝ) * ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) := by push_cast; ring
    _ = (Fintype.card (Slice n (r - 1)) : ℝ) * ((N : ℝ) * ((N : ℝ) - 1)) := by
        congr 2; rw [Nat.cast_sub hN_ge_1, Nat.cast_one]

end Slice
