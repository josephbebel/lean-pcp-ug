import UniqueGames.DKKMS.TheoremB.RoundedSquare

/-!
# Explicit weight rounding

This file gives explicit constructions satisfying the existential rounding results
`exists_round_dist` and `exists_roundingData_of_le` in `UniqueGames.DKKMS.TheoremB.RoundedSquare`,
part of the polynomial-time Unique Games reduction (Theorem B, see
`UniqueGames.DKKMS.TheoremB.Interface`) for Dinur–Khot–Kindler–Minzer–Safra, "Towards a proof of
the 2-to-1 Games Conjecture?". A `RoundingData` is not determined by its `ℓ¹` error bound. Since
the emitted multiplicities are `marg(b) · cond(e) · cond(e′)`, different rounding choices need not
produce games related by an edge permutation, so a computed output can only be compared with the
reduction's once the rounding choice itself is fixed.

## Main definitions

* `roundDist s b₀ w N`: round every weight down to denominator `N`, then put the `N - ∑⌊·⌋`
  missing units on the atom `b₀`, which is a parameter. `roundDist_spec` is the conclusion of
  `exists_round_dist` for it.
* `margOf`, `condOf`, `roundingDataOf`: the two-level rounding of a `WeightedBundledGame`, with
  the atom chosen by `Finset.min'` (both index types of a bundled game are `Fin`).
  `roundingDataOf_l1` is the conclusion of `exists_roundingData_of_le` for it.

## Rounding choices and edge numbering

`RoundedChain.dataOf` and `RoundedChain.Rounder.explicit` use `roundingDataOf`. The reduction
also accepts any `Rounder`, so that a different rounding choice can be used.

The least atom selected by `min'` depends on the order on `Fin G.nE`. For the reduction's game,
that numbering comes from `Fintype.equivFin (GoodEdge …)`. A different numbering can assign the
leftover units to a different edge of the fibre, and the resulting multiplicities need not agree
up to an edge permutation. The parameter `b₀` of `roundDist` makes this choice explicit without
changing the error estimate.
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

namespace RoundedSquare

open Classical
open WeightedTwoToOneSquare
open DenominatorSize

/-! ## §1  Rounding a distribution to a prescribed denominator, as a function

`roundDist` floors each scaled weight and assigns the leftover units to the supplied
atom `b₀`. Its specification gives the total mass and the same error bound as
`exists_round_dist`. -/

/-- **Explicit rounding of a distribution to denominator `N`.** On `s`, round every `w e · N`
down, and put the `N - ∑_{x ∈ s} ⌊w x · N⌋` leftover units on `b₀` (if `b₀ ∈ s`); outside `s` the
value is `0`. -/
def roundDist {ι : Type*} (s : Finset ι) (b₀ : ι) (w : ι → ℝ) (N : ℕ) : ι → ℕ := fun e =>
  if e ∈ s then ⌊w e * (N : ℝ)⌋₊ + (if e = b₀ then N - ∑ x ∈ s, ⌊w x * (N : ℝ)⌋₊ else 0) else 0

variable {ι : Type*} {s : Finset ι} {b₀ : ι} {w : ι → ℝ} {N : ℕ}

theorem roundDist_of_not_mem (s : Finset ι) (b₀ : ι) (w : ι → ℝ) (N : ℕ) {e : ι} (he : e ∉ s) :
    roundDist s b₀ w N e = 0 := by
  simp only [roundDist]
  exact ite_eq_right he

theorem roundDist_of_mem (s : Finset ι) (b₀ : ι) (w : ι → ℝ) (N : ℕ) {e : ι} (he : e ∈ s) :
    roundDist s b₀ w N e
      = ⌊w e * (N : ℝ)⌋₊ + (if e = b₀ then N - ∑ x ∈ s, ⌊w x * (N : ℝ)⌋₊ else 0) := by
  simp only [roundDist]
  exact ite_eq_left he

/-- **The conclusion of `exists_round_dist`, for `roundDist`**, when `b₀ ∈ s` and `w` is a
probability distribution on `s`. The proof is that of `exists_round_dist`, with `b₀` given
instead of chosen by `Finset.Nonempty.choose`. -/
theorem roundDist_spec (s : Finset ι) {b₀ : ι} (hb₀ : b₀ ∈ s) (w : ι → ℝ)
    (hw : ∀ e ∈ s, 0 ≤ w e) (hsum : ∑ e ∈ s, w e = 1) {N : ℕ} (hN : 0 < N) :
    (∀ e, e ∉ s → roundDist s b₀ w N e = 0) ∧ (∑ e ∈ s, roundDist s b₀ w N e = N) ∧
      ∑ e ∈ s, |(roundDist s b₀ w N e : ℝ) / (N : ℝ) - w e| ≤ 2 * (s.card : ℝ) / (N : ℝ) := by
  classical
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set f : ι → ℕ := fun e => ⌊w e * N⌋₊ with hfdef
  have hfle : ∀ e ∈ s, (f e : ℝ) ≤ w e * N := fun e he =>
    Nat.floor_le (mul_nonneg (hw e he) hNR.le)
  have hfgt : ∀ e ∈ s, w e * N - 1 ≤ (f e : ℝ) := fun e _ => by
    have := Nat.lt_floor_add_one (w e * (N : ℝ)); simp only [hfdef]; linarith
  set S : ℕ := ∑ e ∈ s, f e with hSdef
  have hScast : ((S : ℕ) : ℝ) = ∑ e ∈ s, (f e : ℝ) := by rw [hSdef]; push_cast; ring
  have hSle : (S : ℝ) ≤ (N : ℝ) := by
    rw [hScast]
    calc ∑ e ∈ s, (f e : ℝ) ≤ ∑ e ∈ s, w e * (N : ℝ) := Finset.sum_le_sum hfle
      _ = (N : ℝ) := by rw [← Finset.sum_mul, hsum, one_mul]
  have hSleN : S ≤ N := by exact_mod_cast hSle
  have hcard : (N : ℝ) - (s.card : ℝ) ≤ (S : ℝ) := by
    have h1 : ∑ e ∈ s, (w e * (N : ℝ) - 1) ≤ ∑ e ∈ s, (f e : ℝ) := Finset.sum_le_sum hfgt
    have h2 : ∑ e ∈ s, (w e * (N : ℝ) - 1) = (N : ℝ) - (s.card : ℝ) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    rw [h2, ← hScast] at h1
    exact h1
  set d : ℕ := N - S with hddef
  have hdcast : ((d : ℕ) : ℝ) = (N : ℝ) - (S : ℝ) := by
    rw [hddef, Nat.cast_sub hSleN]
  have hdle : ((d : ℕ) : ℝ) ≤ (s.card : ℝ) := by rw [hdcast]; linarith
  have hstep : ∀ e ∈ s, roundDist s b₀ w N e = f e + (if e = b₀ then d else 0) :=
    fun e he => roundDist_of_mem s b₀ w N he
  have hmin : ∀ e ∈ s,
      (roundDist s b₀ w N e : ℝ) = (f e : ℝ) + (if e = b₀ then ((d : ℕ) : ℝ) else 0) := by
    intro e he
    rw [hstep e he]
    split <;> push_cast <;> ring
  refine ⟨fun e he => roundDist_of_not_mem s b₀ w N he, ?_, ?_⟩
  · calc ∑ e ∈ s, roundDist s b₀ w N e = ∑ e ∈ s, (f e + (if e = b₀ then d else 0)) :=
          Finset.sum_congr rfl hstep
      _ = S + d := by
          rw [Finset.sum_add_distrib, ← hSdef, Finset.sum_ite_eq' s b₀ (fun _ => d),
            ite_eq_left hb₀]
      _ = N := by omega
  · have hkey : ∀ e ∈ s, |(roundDist s b₀ w N e : ℝ) / (N : ℝ) - w e|
          ≤ 1 / (N : ℝ) + (if e = b₀ then ((d : ℕ) : ℝ) else 0) / (N : ℝ) := by
      intro e he
      have hlo : w e * (N : ℝ) - 1 ≤ (f e : ℝ) := hfgt e he
      have hhi : (f e : ℝ) ≤ w e * (N : ℝ) := hfle e he
      have ht0 : (0 : ℝ) ≤ (if e = b₀ then ((d : ℕ) : ℝ) else 0) := by
        split
        · exact Nat.cast_nonneg _
        · exact le_rfl
      set t : ℝ := (if e = b₀ then ((d : ℕ) : ℝ) else 0) with htdef
      rw [hmin e he]
      have hrew : ((f e : ℝ) + t) / (N : ℝ) - w e
          = (((f e : ℝ) + t) - w e * (N : ℝ)) / (N : ℝ) := by
        field_simp
      have hRHS : 1 / (N : ℝ) + t / (N : ℝ) = (1 + t) / (N : ℝ) := by ring
      rw [hrew, hRHS, abs_div, abs_of_pos hNR, div_le_div_iff_of_pos_right hNR, abs_le]
      constructor <;> linarith
    calc ∑ e ∈ s, |(roundDist s b₀ w N e : ℝ) / (N : ℝ) - w e|
        ≤ ∑ e ∈ s, (1 / (N : ℝ) + (if e = b₀ then ((d : ℕ) : ℝ) else 0) / (N : ℝ)) :=
          Finset.sum_le_sum hkey
      _ = (s.card : ℝ) / (N : ℝ) + ((d : ℕ) : ℝ) / (N : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div,
            Finset.sum_ite_eq' s b₀ (fun _ => ((d : ℕ) : ℝ)), ite_eq_left hb₀]
          ring
      _ ≤ 2 * (s.card : ℝ) / (N : ℝ) := by
          rw [show (s.card : ℝ) / (N : ℝ) + ((d : ℕ) : ℝ) / (N : ℝ)
                = ((s.card : ℝ) + ((d : ℕ) : ℝ)) / (N : ℝ) from by ring,
            div_le_div_iff_of_pos_right hNR]
          linarith

/-! ## §2  The two-level rounding of a bundled game, as a function

Both index types of a `WeightedBundledGame` are `Fin`, so `Finset.min'` picks an atom of each
nonempty fibre and of the support `liveRight` of the right marginal. The module docstring explains
how this choice depends on the edge numbering. -/

section Bundled

variable (G : WeightedBundledGame)

/-- The rounded right marginal at denominator `M`, with the leftover units on the least right vertex
of positive mass. -/
def margOf (M : ℕ) : Fin G.nB → ℕ :=
  roundDist (liveRight G.game) ((liveRight G.game).min' (liveRight_nonempty G.game))
    (rightMass G.game) M

/-- The rounded conditionals at denominator `K`, fibre by fibre, with each fibre's leftover units on
its least edge. Edges of empty fibres get `0`. -/
def condOf (K : ℕ) : Fin G.nE → ℕ := fun e =>
  if h : (incident G.game (G.game.right e)).Nonempty then
    roundDist (incident G.game (G.game.right e)) ((incident G.game (G.game.right e)).min' h)
      (fun x => G.game.weight x / rightMass G.game (G.game.right e)) K e
  else 0

variable {G}

theorem margOf_eq (G : WeightedBundledGame) (M : ℕ) :
    margOf G M = roundDist (liveRight G.game)
      ((liveRight G.game).min' (liveRight_nonempty G.game)) (rightMass G.game) M := rfl

theorem margOf_of_not_mem {M : ℕ} {b : Fin G.nB} (hb : rightMass G.game b = 0) :
    margOf G M b = 0 :=
  roundDist_of_not_mem _ _ _ _ (by simp [liveRight, hb])

theorem margOf_live {M : ℕ} {b : Fin G.nB} (h : 0 < margOf G M b) : rightMass G.game b ≠ 0 := by
  intro hb
  exact absurd (margOf_of_not_mem (M := M) hb) (by omega)

/-- On a live fibre, `condOf` is the fibre's own `roundDist`. -/
theorem condOf_eq {K : ℕ} {b : Fin G.nB} (hne : (incident G.game b).Nonempty)
    {e : Fin G.nE} (he : e ∈ incident G.game b) :
    condOf G K e
      = roundDist (incident G.game b) ((incident G.game b).min' hne)
          (fun x => G.game.weight x / rightMass G.game b) K e := by
  have hre : G.game.right e = b := (Finset.mem_filter.1 he).2
  simp only [condOf, hre]
  exact dite_eq_left hne

/-- The rounded marginal sums to `M`. -/
theorem sum_margOf {M : ℕ} (hM : 0 < M) : ∑ b : Fin G.nB, margOf G M b = M := by
  classical
  have hspec := roundDist_spec (liveRight G.game)
    ((liveRight G.game).min'_mem (liveRight_nonempty G.game)) (rightMass G.game)
    (fun b _ => rightMass_nonneg G.game b) (sum_rightMass_liveRight G.game) hM
  have hres : ∑ b : Fin G.nB, margOf G M b = ∑ b ∈ liveRight G.game, margOf G M b := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro b _ hb
    rw [margOf_eq]
    exact hspec.1 b hb
  rw [hres,
    Finset.sum_congr rfl fun b (_ : b ∈ liveRight G.game) => congrFun (margOf_eq G M) b]
  exact hspec.2.1

/-- On each fibre of positive mass, the rounded conditional sums to `K`. -/
theorem sum_condOf {K : ℕ} (hK : 0 < K) {b : Fin G.nB} (hb : rightMass G.game b ≠ 0) :
    ∑ e ∈ incident G.game b, condOf G K e = K := by
  classical
  have hne := incident_nonempty_of_rightMass_ne_zero G.game hb
  have hmpos : 0 < rightMass G.game b :=
    lt_of_le_of_ne (rightMass_nonneg G.game b) (Ne.symm hb)
  have hspec := roundDist_spec (incident G.game b) ((incident G.game b).min'_mem hne)
    (fun x => G.game.weight x / rightMass G.game b)
    (fun e he => div_nonneg (G.game.weight_nonneg e (Finset.mem_filter.1 he).1) hmpos.le)
    (sum_condDist G.game hb) hK
  rw [Finset.sum_congr rfl fun e he => condOf_eq hne he]
  exact hspec.2.1

/-- **The two-level rounding** of `G` at denominators `M` and `K`: marginal `margOf G M` and
conditionals `condOf G K`. -/
def roundingDataOf (M K : ℕ) (hM : 0 < M) (hK : 0 < K) : RoundingData G.game M K where
  marg := margOf G M
  cond := condOf G K
  sum_marg := sum_margOf hM
  sum_cond := fun _ hpos => sum_condOf hK (margOf_live hpos)

@[simp] theorem roundingDataOf_marg {M K : ℕ} (hM : 0 < M) (hK : 0 < K) :
    (roundingDataOf (G := G) M K hM hK).marg = margOf G M := rfl

@[simp] theorem roundingDataOf_cond {M K : ℕ} (hM : 0 < M) (hK : 0 < K) :
    (roundingDataOf (G := G) M K hM hK).cond = condOf G K := rfl

/-! ### The two error bounds -/

theorem margOf_err {M : ℕ} (hM : 0 < M) :
    ∑ b : Fin G.nB, |(margOf G M b : ℝ) / (M : ℝ) - rightMass G.game b|
      ≤ 2 * (Fintype.card (Fin G.nE) : ℝ) / (M : ℝ) := by
  classical
  have hspec := roundDist_spec (liveRight G.game)
    ((liveRight G.game).min'_mem (liveRight_nonempty G.game)) (rightMass G.game)
    (fun b _ => rightMass_nonneg G.game b) (sum_rightMass_liveRight G.game) hM
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hrestrict : ∑ b : Fin G.nB, |(margOf G M b : ℝ) / (M : ℝ) - rightMass G.game b|
      = ∑ b ∈ liveRight G.game, |(margOf G M b : ℝ) / (M : ℝ) - rightMass G.game b| := by
    refine (Finset.sum_subset (Finset.subset_univ (liveRight G.game)) ?_).symm
    intro b _ hb
    have hb0 : rightMass G.game b = 0 := by
      by_contra hcon
      exact hb (by simpa [liveRight] using hcon)
    rw [margOf_eq, hspec.1 b hb, hb0]
    simp
  have hcard : ((liveRight G.game).card : ℝ) ≤ (Fintype.card (Fin G.nE) : ℝ) := by
    exact_mod_cast card_liveRight_le G.game
  rw [hrestrict, Finset.sum_congr rfl fun b _ => by rw [margOf_eq]]
  refine hspec.2.2.trans ?_
  rw [div_le_div_iff_of_pos_right hMR]
  linarith

theorem condOf_err {K : ℕ} (hK : 0 < K) {b : Fin G.nB} (hb : rightMass G.game b ≠ 0) :
    ∑ e ∈ incident G.game b,
        |(condOf G K e : ℝ) / (K : ℝ) - G.game.weight e / rightMass G.game b|
      ≤ 2 * (Fintype.card (Fin G.nE) : ℝ) / (K : ℝ) := by
  classical
  have hne := incident_nonempty_of_rightMass_ne_zero G.game hb
  have hmpos : 0 < rightMass G.game b :=
    lt_of_le_of_ne (rightMass_nonneg G.game b) (Ne.symm hb)
  have hspec := roundDist_spec (incident G.game b) ((incident G.game b).min'_mem hne)
    (fun x => G.game.weight x / rightMass G.game b)
    (fun e he => div_nonneg (G.game.weight_nonneg e (Finset.mem_filter.1 he).1) hmpos.le)
    (sum_condDist G.game hb) hK
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hcard : ((incident G.game b).card : ℝ) ≤ (Fintype.card (Fin G.nE) : ℝ) := by
    exact_mod_cast Finset.card_le_univ (incident G.game b)
  rw [Finset.sum_congr rfl fun e he => by rw [condOf_eq hne he]]
  refine hspec.2.2.trans ?_
  rw [div_le_div_iff_of_pos_right hKR]
  linarith

/-! ### The total error

The conclusion of `exists_roundingData_of_le`, for `roundingDataOf`, with the same proof: the errors
of the two levels add (`sum_abs_roundedWeight_sub`), and `round_err_le` bounds the sum by `η`. -/

/-- **The explicit rounding has `ℓ¹` error at most `η`** at denominator `roundDen nE η` on both
levels. -/
theorem roundingDataOf_l1 {η : ℝ} (hη : 0 < η) :
    ∑ e ∈ G.game.edges,
        |roundedWeight G.game (roundDen (Fintype.card (Fin G.nE)) η)
            (roundDen (Fintype.card (Fin G.nE)) η)
            (roundingDataOf (G := G) (roundDen (Fintype.card (Fin G.nE)) η)
              (roundDen (Fintype.card (Fin G.nE)) η)
              (roundDen_pos _ _) (roundDen_pos _ _)) e
          - G.game.weight e| ≤ η := by
  have hbound := sum_abs_roundedWeight_sub
    (roundingDataOf (G := G) (roundDen (Fintype.card (Fin G.nE)) η)
      (roundDen (Fintype.card (Fin G.nE)) η) (roundDen_pos _ _) (roundDen_pos _ _))
    (roundDen_pos (Fintype.card (Fin G.nE)) η) (roundDen_pos (Fintype.card (Fin G.nE)) η)
    (by positivity) (margOf_err (roundDen_pos (Fintype.card (Fin G.nE)) η))
    (fun _ _ hb => condOf_err (roundDen_pos (Fintype.card (Fin G.nE)) η) hb)
  have hK := round_err_le (Fintype.card (Fin G.nE)) hη
  linarith

end Bundled

end RoundedSquare

end UniqueGames.DKKMS

end
