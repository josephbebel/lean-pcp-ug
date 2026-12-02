import Slice.FKN.Spectrum.CoordinateDeletion
import Slice.FKN.DegreeOneSpectrum

/-!
# Finite Dirichlet sums for multislice transpositions

The Dirichlet sum uses the counting measure on words and the sum over
unordered transpositions. It can be partitioned by a fixed coordinate's
color and counted again over all choices of the fixed coordinate.
-/

noncomputable section

open scoped BigOperators

namespace Slice.FKN

variable {n c : ℕ} {κ : Fin c → ℕ}

/-- One quarter of the sum of squared transposition differences over words
and ordered coordinate pairs. Diagonal pairs have zero contribution. -/
def transpositionDirichletSum (f : Multislice n c κ → ℝ) : ℝ :=
  (∑ u, ∑ p : Fin n × Fin n, (f u - f (transposeCoords p.1 p.2 u)) ^ 2) / 4

theorem transpositionDirichletSum_eq_inner (hn : 2 ≤ n) (f : Multislice n c κ → ℝ) :
    transpositionDirichletSum f =
      ((n : ℝ) * ((n : ℝ) - 1) / 2) *
        ∑ u, f u * (f u - transpositionAverage f u) := by
  classical
  let pairs := Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
  have hcard : pairs.card = n * (n - 1) := orderedDistinctPairs_card n
  have hpos : 0 < pairs.card := by
    rw [hcard]
    exact Nat.mul_pos (by omega) (by omega)
  have hoff (u : Multislice n c κ) :
      (∑ p : Fin n × Fin n, (f u - f (transposeCoords p.1 p.2 u)) ^ 2) =
        ∑ p ∈ pairs, (f u - f (transposeCoords p.1 p.2 u)) ^ 2 := by
    rw [show pairs = _ from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : p.1 = p.2
    · simp [h, transposeCoords, permAction]
    · simp [h]
  have hpair (p : Fin n × Fin n) :
      (∑ u, (f u - f (transposeCoords p.1 p.2 u)) ^ 2) =
        2 * ∑ u, f u * (f u - f (transposeCoords p.1 p.2 u)) := by
    have hswap :
        (∑ u, f (transposeCoords p.1 p.2 u) ^ 2) = ∑ u, f u ^ 2 :=
      (transposeCoordsEquiv (κ := κ) p.1 p.2).sum_comp (fun u => f u ^ 2)
    simp_rw [show ∀ x y : ℝ, (x - y) ^ 2 = 2 * (x * (x - y)) + (y ^ 2 - x ^ 2) by
      intro x y; ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hswap, sub_self, add_zero]
  have havg (u : Multislice n c κ) :
      (∑ p ∈ pairs, f (transposeCoords p.1 p.2 u)) = pairs.card * transpositionAverage f u := by
    change _ = _ * Probability.avgOn pairs _
    rw [Probability.avgOn_eq_sum_div (Nat.ne_of_gt hpos)]
    have hne : (pairs.card : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp
  have hscale : (pairs.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [hcard, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  unfold transpositionDirichletSum
  simp_rw [hoff]
  rw [Finset.sum_comm]
  simp_rw [hpair, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, havg,
    ← mul_sub, mul_left_comm (f _) (pairs.card : ℝ), ← Finset.mul_sum, hscale]
  ring

theorem transpositionDirichletSum_eq_mul_sum_sq_of_eigen (hn : 2 ≤ n) (e : ℝ)
    (f : Multislice n c κ → ℝ) (hf : transpositionAverage f = fun u => e * f u) :
    transpositionDirichletSum f =
      ((n : ℝ) * ((n : ℝ) - 1) / 2) * (1 - e) * ∑ u, (f u) ^ 2 := by
  rw [transpositionDirichletSum_eq_inner hn, hf]
  simp_rw [show ∀ x : ℝ, x * (x - e * x) = (1 - e) * x ^ 2 by intro x; ring,
    ← Finset.mul_sum]
  ring

/-- Reindex pairs of coordinates away from `p` by a pair of shorter indices. -/
theorem sum_pairs_away (p : Fin (n + 1)) {R : Type*} [AddCommMonoid R]
    (F : Fin (n + 1) × Fin (n + 1) → R) :
    (∑ q : Fin n × Fin n, F (p.succAbove q.1, p.succAbove q.2)) =
      ∑ q : Fin (n + 1) × Fin (n + 1), if p ≠ q.1 ∧ p ≠ q.2 then F q else 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_succAbove _ p]
  simp only [ne_eq, not_true_eq_false, false_and, ite_false, Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fin.sum_univ_succAbove _ p]
  simp [Ne.symm]

/-- Each off-diagonal pair survives deletion of exactly `N - 2` coordinates. -/
theorem sum_pairs_away_all {N : ℕ} {R : Type*} [AddCommMonoid R]
    (F : Fin N × Fin N → R) (hdiag : ∀ a, F (a, a) = 0) :
    (∑ p : Fin N, ∑ q : Fin N × Fin N, if p ≠ q.1 ∧ p ≠ q.2 then F q else 0) =
      (N - 2) • ∑ q : Fin N × Fin N, F q := by
  rw [Finset.sum_comm, Finset.smul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨a, b⟩ _
  by_cases h : a = b
  · subst b
    simp [hdiag]
  · rw [← Finset.sum_filter, Finset.sum_const]
    congr 1
    have hset : Finset.univ.filter (fun p : Fin N => p ≠ a ∧ p ≠ b) =
        ((Finset.univ : Finset (Fin N)).erase b).erase a := by
      ext p
      simp [and_comm]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega

/-- Summing the Dirichlet sums of all one-coordinate fibers counts each
transposition exactly `n + 1 - 2` times. -/
theorem sum_transpositionDirichletSum_delete (f : Multislice (n + 1) c κ → ℝ) :
    (∑ p : Fin (n + 1), ∑ i : {i : Fin c // 0 < κ i},
      transpositionDirichletSum (fun u => f (coordFiberEquiv p i.val i.property u).val)) =
      (↑(n + 1 - 2 : ℕ) : ℝ) * transpositionDirichletSum f := by
  classical
  have hfix (p : Fin (n + 1)) :
      (∑ i : {i : Fin c // 0 < κ i},
        transpositionDirichletSum (fun u => f (coordFiberEquiv p i.val i.property u).val)) =
      (∑ u, ∑ q : Fin n × Fin n,
        (f u - f (transposeCoords (p.succAbove q.1) (p.succAbove q.2) u)) ^ 2) / 4 := by
    unfold transpositionDirichletSum
    simp_rw [← Finset.sum_div, coordFiberEquiv_transposeCoords]
    exact congrArg (· / 4) (sum_splitCoordinate p (fun u =>
      ∑ q : Fin n × Fin n, (f u - f (transposeCoords (p.succAbove q.1) (p.succAbove q.2) u)) ^ 2))
  simp_rw [hfix, ← Finset.sum_div]
  unfold transpositionDirichletSum
  rw [Finset.sum_comm]
  have hword (u : Multislice (n + 1) c κ) :
      (∑ p : Fin (n + 1), ∑ q : Fin n × Fin n,
        (f u - f (transposeCoords (p.succAbove q.1) (p.succAbove q.2) u)) ^ 2) =
      (↑(n + 1 - 2 : ℕ) : ℝ) *
        ∑ q : Fin (n + 1) × Fin (n + 1), (f u - f (transposeCoords q.1 q.2 u)) ^ 2 := by
    let d (q : Fin (n + 1) × Fin (n + 1)) := (f u - f (transposeCoords q.1 q.2 u)) ^ 2
    change (∑ p : Fin (n + 1), ∑ q : Fin n × Fin n, d (p.succAbove q.1, p.succAbove q.2)) = _
    simp_rw [sum_pairs_away _ d]
    rw [sum_pairs_away_all d (fun a => by simp [d, transposeCoords, permAction]), nsmul_eq_mul]
  simp_rw [hword, ← Finset.mul_sum]
  ring

theorem mul_sum_sq_le_dirichlet_of_fiber_bound (f : Multislice (n + 1) c κ → ℝ) (a : ℝ)
    (h : ∀ (p : Fin (n + 1)) (i : {i : Fin c // 0 < κ i}),
      a * (∑ u, f (coordFiberEquiv p i.val i.property u).val ^ 2) ≤
        transpositionDirichletSum (fun u => f (coordFiberEquiv p i.val i.property u).val)) :
    ((n + 1 : ℕ) : ℝ) * a * ∑ u, f u ^ 2 ≤
      (↑(n + 1 - 2 : ℕ) : ℝ) * transpositionDirichletSum f := by
  classical
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (n + 1)))) fun p _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset {i : Fin c // 0 < κ i})) fun i _ => h p i
  rw [sum_transpositionDirichletSum_delete] at hsum
  have hfix (p : Fin (n + 1)) :
      (∑ i : {i : Fin c // 0 < κ i}, a * ∑ u, f (coordFiberEquiv p i.val i.property u).val ^ 2) =
      a * ∑ u, f u ^ 2 := by
    rw [← Finset.mul_sum, sum_splitCoordinate p (fun u => f u ^ 2)]
  simp_rw [hfix, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  simpa only [mul_assoc] using hsum

theorem mul_sum_sq_le_dirichlet_of_fibers (f : Multislice (n + 1) c κ → ℝ)
    (h : ∀ (p : Fin (n + 1)) (i : {i : Fin c // 0 < κ i}),
      (n : ℝ) * (∑ u, f (coordFiberEquiv p i.val i.property u).val ^ 2) ≤
        transpositionDirichletSum (fun u => f (coordFiberEquiv p i.val i.property u).val)) :
    ((n + 1 : ℕ) : ℝ) * n * ∑ u, f u ^ 2 ≤
      (↑(n + 1 - 2 : ℕ) : ℝ) * transpositionDirichletSum f :=
  mul_sum_sq_le_dirichlet_of_fiber_bound f n h

end Slice.FKN
