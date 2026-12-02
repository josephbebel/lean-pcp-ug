import UniqueGames.DKKMS.Weighted.Encoding

namespace Hardness.BhangaleKhot.Poly

open UniqueGames.DKKMS

/-- The constraint table of `Q` read at natural-number labels; `false` out of range. -/
def accNat (Q : MultWeightedGame) (e : Fin Q.nE) (σ j : ℕ) : Bool :=
  if h : σ < Q.sA then (if h' : j < Q.sB then Q.acc e ⟨σ, h⟩ ⟨j, h'⟩ else false) else false

theorem accNat_of_lt {Q : MultWeightedGame} {e : Fin Q.nE} {σ : ℕ} (hσ : σ < Q.sA) (j : Fin Q.sB) :
    accNat Q e σ j = Q.acc e ⟨σ, hσ⟩ j := by
  unfold accNat
  rw [dite_eq_left hσ, dite_eq_left j.2]

namespace Apps

/-! ## First accepted label -/

/-- The first element of `[0, n)` satisfying `p`, or `0`. -/
def firstIn (n : ℕ) (p : ℕ → Bool) : ℕ := ((List.range n).find? p).getD 0

theorem firstIn_spec {n : ℕ} {p : ℕ → Bool} (h : ∃ x < n, p x = true) :
    firstIn n p < n ∧ p (firstIn n p) = true := by
  unfold firstIn
  cases hf : (List.range n).find? p with
  | none =>
    exfalso
    obtain ⟨x, hx, hpx⟩ := h
    have := List.find?_eq_none.1 hf x (List.mem_range.2 hx)
    exact this hpx
  | some r =>
    exact ⟨List.mem_range.1 (List.mem_of_find?_eq_some hf), List.find?_some hf⟩

/-- The first `A`-label accepted against `B`-label `j` on edge `e`. -/
def firstA (Q : MultWeightedGame) (e : Fin Q.nE) (j : ℕ) : ℕ :=
  firstIn Q.sA (fun σ => accNat Q e σ j)

/-- The first `B`-label accepted against `A`-label `σ` on edge `e`. -/
def firstB (Q : MultWeightedGame) (e : Fin Q.nE) (σ : ℕ) : ℕ :=
  firstIn Q.sB (fun j => accNat Q e σ j)

end Apps
end Hardness.BhangaleKhot.Poly
