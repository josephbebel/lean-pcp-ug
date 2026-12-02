import Hardness.BhangaleKhot.UGInstance

/-!
# Bhangale–Khot: shared sampling lemmas for the §4 and §6 reductions

* `sum_prod_marginal`: marginalizing an i.i.d. product distribution on `Fin L → T` to one
  coordinate.
* left/right marginal masses of a `UniqueGames.DKKMS.WeightedGame` (`leftMass`, `rightMass`),
  used to express "u uniform" and "neighbours of `u`" in the weighted setting, and the strong
  value as the left mass of fully satisfied vertices (`strongValue_eq_sum`).
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot

open UniqueGames.DKKMS

/-- Marginalizing an i.i.d. product distribution to one coordinate: if `∑ t, ν t = 1`, then
`∑ z : Fin L → T, (∏ i, ν (z i)) · g (z i0) = ∑ t, ν t · g t`. -/
theorem sum_prod_marginal {T : Type*} [Fintype T] {L : ℕ} (ν g : T → ℝ)
    (hν : ∑ t, ν t = 1) (i0 : Fin L) :
    ∑ z : Fin L → T, (∏ i, ν (z i)) * g (z i0) = ∑ t, ν t * g t := by
  classical
  have h := Finset.prod_univ_sum (fun _ : Fin L => (Finset.univ : Finset T))
    (fun i t => ν t * (if i = i0 then g t else 1))
  rw [Fintype.piFinset_univ] at h
  have hL : ∏ i : Fin L, ∑ t, ν t * (if i = i0 then g t else 1)
      = ∑ t, ν t * g t := by
    have : ∀ i : Fin L, ∑ t, ν t * (if i = i0 then g t else 1)
        = if i = i0 then ∑ t, ν t * g t else 1 := by
      intro i
      split_ifs with hi
      · rfl
      · simpa using hν
    rw [Finset.prod_congr rfl (fun i _ => this i)]
    simp
  rw [← hL, h]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  simp

theorem sum_prod_eq_one {T : Type*} [Fintype T] {L : ℕ} (ν : T → ℝ)
    (hν : ∑ t, ν t = 1) :
    ∑ z : Fin L → T, ∏ i, ν (z i) = 1 := by
  classical
  have h := Finset.prod_univ_sum (fun _ : Fin L => (Finset.univ : Finset T)) (fun _ t => ν t)
  rw [Fintype.piFinset_univ] at h
  simp only [hν, Finset.prod_const_one] at h
  exact h.symm

section Marginals

variable {A B Ed : Type*} {LA : A → Type*} {LB : B → Type*}
variable (G : UniqueGames.DKKMS.WeightedGame A B Ed LA LB)

/-- Left marginal mass of an edge distribution. -/
def leftMass (a : A) : ℝ := by
  classical exact ∑ e ∈ G.edges, if G.left e = a then G.weight e else 0

/-- Right marginal mass of an edge distribution. -/
def rightMass (b : B) : ℝ := by
  classical exact ∑ e ∈ G.edges, if G.right e = b then G.weight e else 0

theorem leftMass_nonneg (a : A) : 0 ≤ leftMass G a := by
  classical
  unfold leftMass
  refine Finset.sum_nonneg fun e he => ?_
  split_ifs
  · exact G.weight_nonneg e he
  · exact le_rfl

theorem rightMass_nonneg (b : B) : 0 ≤ rightMass G b := by
  classical
  unfold rightMass
  refine Finset.sum_nonneg fun e he => ?_
  split_ifs
  · exact G.weight_nonneg e he
  · exact le_rfl

theorem weight_le_leftMass {e : Ed} (he : e ∈ G.edges) : G.weight e ≤ leftMass G (G.left e) := by
  classical
  unfold leftMass
  calc G.weight e = if G.left e = G.left e then G.weight e else 0 := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun e' => if G.left e' = G.left e then G.weight e' else 0)
        (fun e' he' => by
          split_ifs
          · exact G.weight_nonneg e' he'
          · exact le_rfl) he

theorem weight_le_rightMass {e : Ed} (he : e ∈ G.edges) :
    G.weight e ≤ rightMass G (G.right e) := by
  classical
  unfold rightMass
  calc G.weight e = if G.right e = G.right e then G.weight e else 0 := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun e' => if G.right e' = G.right e then G.weight e' else 0)
        (fun e' he' => by
          split_ifs
          · exact G.weight_nonneg e' he'
          · exact le_rfl) he

theorem sum_leftMass [Fintype A] : ∑ a, leftMass G a = 1 := by
  classical
  unfold leftMass
  rw [Finset.sum_comm]
  simp [G.weight_total]

theorem sum_rightMass [Fintype B] : ∑ b, rightMass G b = 1 := by
  classical
  unfold rightMass
  rw [Finset.sum_comm]
  simp [G.weight_total]

open Classical in
/-- The strong value is the left mass of fully satisfied vertices. -/
theorem strongValue_eq_sum [Fintype A] (c : G.Assignment) :
    WeightedGame.strongValue G c
      = ∑ a, if WeightedGame.FullySat G c a then leftMass G a else 0 := by
  classical
  unfold WeightedGame.strongValue wexp leftMass
  have : ∀ e ∈ G.edges, G.weight e * (if WeightedGame.FullySat G c (G.left e) then (1:ℝ) else 0)
      = ∑ a, if G.left e = a then (if WeightedGame.FullySat G c a then G.weight e else 0) else 0 := by
    intro e _
    rw [Finset.sum_ite_eq]
    simp [mul_ite]
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · refine Finset.sum_congr rfl fun e _ => ?_
    simp
  · simp

end Marginals

end Hardness.BhangaleKhot
