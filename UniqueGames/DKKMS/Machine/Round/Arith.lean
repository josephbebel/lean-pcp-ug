import UniqueGames.DKKMS.TheoremB.RoundedExplicit

/-!
# The rounding in integer arithmetic

The rounding `roundDist` of the DKKMS reduction (Dinur–Khot–Kindler–Minzer–Safra) is stated over
`ℝ`, with `Nat.floor` of a real product; a RAM program has only integer operations. This file
restates it in integer arithmetic.

Every weight in the chain of games is rational
(`MachineStatement.convertedBundledWith_allWeightsRat`), so on any one fibre the weights share a
denominator `d`, and then

```
⌊(a / d) · N⌋₊ = a · N / d        (`Nat` division)
```

so `roundDist` is a table of `Nat` divisions and one truncated subtraction, computed by
`Arith.divmodCmd` and a `.sub`. `roundDist_ratio` is the restatement. It is an equation, not a
bound: the program's table equals the rounding used in `UniqueGames.DKKMS.TheoremB.RoundedExplicit`
exactly.

`0 < d` is not assumed: the identity also holds at `d = 0`, where both sides are `0`.
`divmodCmd_measured` needs `1 ≤ den`, which is proved where it is applied.
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

namespace RoundedSquare

/-! ## §1  The floor of a scaled ratio -/

/-- `⌊(a / d) · N⌋₊ = a · N / d` for natural numbers `a`, `d`, `N` (with `Nat` division; both sides
are `0` when `d = 0`). -/
theorem floor_ratio_mul (a d N : ℕ) :
    ⌊((a : ℝ) / (d : ℝ)) * (N : ℝ)⌋₊ = a * N / d := by
  have hrw : ((a : ℝ) / (d : ℝ)) * (N : ℝ) = ((a * N : ℕ) : ℝ) / ((d : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hrw, Nat.floor_div_eq_div]

/-! ## §1.5  `roundDist` reads its weight only on the `Finset` -/

variable {ι : Type*}

/-- `roundDist s b₀ w N` depends on `w` only through its values on `s`: two weights agreeing on `s`
give the same table. This lets the weights of a fibre be rewritten over the fibre's own denominator
without changing them elsewhere. -/
theorem roundDist_congr (s : Finset ι) (b₀ : ι) {w w' : ι → ℝ} (h : ∀ x ∈ s, w x = w' x)
    (N : ℕ) : roundDist s b₀ w N = roundDist s b₀ w' N := by
  classical
  funext e
  simp only [roundDist]
  split_ifs with he _
  · rw [h e he, Finset.sum_congr rfl fun x hx => by rw [h x hx]]
  · rw [h e he]
  · rfl

/-! ## §2  `roundDist` as a table of divisions -/

/-- At a common denominator `d`, `roundDist` is integer arithmetic: each `e ∈ s` gets
`a e · N / d`, the distinguished atom `b₀` also gets the truncated difference
`N - ∑ x ∈ s, a x · N / d`, and `e ∉ s` gets `0`. -/
theorem roundDist_ratio (s : Finset ι) (b₀ : ι) (a : ι → ℕ) (d N : ℕ) (e : ι) :
    roundDist s b₀ (fun x => (a x : ℝ) / (d : ℝ)) N e
      = if e ∈ s then
          a e * N / d + (if e = b₀ then N - ∑ x ∈ s, a x * N / d else 0)
        else 0 := by
  classical
  simp only [roundDist, floor_ratio_mul]

/-- `roundDist_ratio` for `e ∈ s`. -/
theorem roundDist_ratio_of_mem (s : Finset ι) (b₀ : ι) (a : ι → ℕ) (d N : ℕ)
    {e : ι} (he : e ∈ s) :
    roundDist s b₀ (fun x => (a x : ℝ) / (d : ℝ)) N e
      = a e * N / d + (if e = b₀ then N - ∑ x ∈ s, a x * N / d else 0) := by
  rw [roundDist_ratio s b₀ a d N e]
  exact ite_eq_left he

/-- Off the distinguished atom, the rounding of `e ∈ s` is the single division `a e · N / d`. -/
theorem roundDist_ratio_of_ne (s : Finset ι) (b₀ : ι) (a : ι → ℕ) (d N : ℕ)
    {e : ι} (he : e ∈ s) (hne : e ≠ b₀) :
    roundDist s b₀ (fun x => (a x : ℝ) / (d : ℝ)) N e = a e * N / d := by
  rw [roundDist_ratio_of_mem s b₀ a d N he, ite_eq_right hne, Nat.add_zero]

/-- At the distinguished atom `b₀ ∈ s` the rounding is `a b₀ · N / d` plus the leftover
`N - ∑ x ∈ s, a x · N / d`, a truncated subtraction of the scale and the running total. -/
theorem roundDist_ratio_at (s : Finset ι) (b₀ : ι) (a : ι → ℕ) (d N : ℕ) (hb₀ : b₀ ∈ s) :
    roundDist s b₀ (fun x => (a x : ℝ) / (d : ℝ)) N b₀
      = a b₀ * N / d + (N - ∑ x ∈ s, a x * N / d) := by
  rw [roundDist_ratio_of_mem s b₀ a d N hb₀, ite_eq_left rfl]

end RoundedSquare

end UniqueGames.DKKMS

end
