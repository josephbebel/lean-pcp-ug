import Slice.FKN.Spectrum.TranspositionGap

/-!
# Transposition action on quadratic coordinate functions

Modulo affine coordinate functions, the transposition Laplacian acts on
a product of two distinct coordinate indicators by `2n - 1` times the
product minus the product with its coordinates exchanged. Symmetric and
antisymmetric products therefore give the two factors of the quadratic
annihilating polynomial on this quotient.
-/

noncomputable section

open scoped BigOperators

namespace Slice.FKN

variable {n c : ℕ} {κ : Fin c → ℕ}

/-- The unnormalized Laplacian of the unordered transpositions. -/
def transpositionLaplacian (κ : Fin c → ℕ) : Module.End ℝ (Multislice n c κ → ℝ) where
  toFun f u := (∑ p : Fin n × Fin n, (f u - f (transposeCoords p.1 p.2 u))) / 2
  map_add' f g := by
    funext u
    simp only [Pi.add_apply]
    simp_rw [add_sub_add_comm, Finset.sum_add_distrib]
    ring
  map_smul' a f := by
    funext u
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub, ← Finset.mul_sum]
    ring

theorem transpositionLaplacian_apply (f : Multislice n c κ → ℝ) (u : Multislice n c κ) :
    transpositionLaplacian κ f u =
      (∑ p : Fin n × Fin n, (f u - f (transposeCoords p.1 p.2 u))) / 2 := rfl

theorem transpositionLaplacian_eq_average (hn : 2 ≤ n) (f : Multislice n c κ → ℝ)
    (u : Multislice n c κ) :
    transpositionLaplacian κ f u =
      ((n : ℝ) * ((n : ℝ) - 1) / 2) * (f u - transpositionAverage f u) := by
  classical
  let pairs := Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
  have hcard : pairs.card = n * (n - 1) := orderedDistinctPairs_card n
  have hne : pairs.card ≠ 0 := by
    rw [hcard]
    exact Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))
  have hcardR : (pairs.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [hcard, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hoff : (∑ p : Fin n × Fin n, (f u - f (transposeCoords p.1 p.2 u))) =
      ∑ p ∈ pairs, (f u - f (transposeCoords p.1 p.2 u)) := by
    rw [show pairs = _ from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.1 = p.2 <;> simp [hp]
  rw [transpositionLaplacian_apply, hoff, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← hcardR]
  change _ = _ / 2 * (f u - Probability.avgOn pairs _)
  rw [Probability.avgOn_eq_sum_div hne]
  have hneR : (pairs.card : ℝ) ≠ 0 := by exact_mod_cast hne
  field_simp

theorem transpositionLaplacian_const (v : ℝ) :
    transpositionLaplacian κ (fun _ : Multislice n c κ => v) = 0 := by
  funext u
  simp [transpositionLaplacian_apply]

theorem transpositionLaplacian_coordIndicator (hn : 2 ≤ n) (j : Fin n) (i : Fin c) :
    transpositionLaplacian κ (coordIndicator j i) =
      fun u => (n : ℝ) * coordIndicator j i u - (κ i : ℝ) := by
  funext u
  rw [transpositionLaplacian_eq_average hn, congrFun (transpositionAverage_coordIndicator κ hn j i)]
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  field_simp [show (n : ℝ) - 1 ≠ 0 by linarith, show (n : ℝ) ≠ 0 by linarith]
  ring

theorem transpositionLaplacian_mul (f g : Multislice n c κ → ℝ) (u : Multislice n c κ) :
    transpositionLaplacian κ (f * g) u =
      f u * transpositionLaplacian κ g u + g u * transpositionLaplacian κ f u -
        (∑ p : Fin n × Fin n,
          (f u - f (transposeCoords p.1 p.2 u)) * (g u - g (transposeCoords p.1 p.2 u))) / 2 := by
  simp only [transpositionLaplacian_apply, Pi.mul_apply]
  have hp (p : Fin n × Fin n) :
      f u * g u - f (transposeCoords p.1 p.2 u) * g (transposeCoords p.1 p.2 u) =
        f u * (g u - g (transposeCoords p.1 p.2 u)) +
        g u * (f u - f (transposeCoords p.1 p.2 u)) -
        (f u - f (transposeCoords p.1 p.2 u)) * (g u - g (transposeCoords p.1 p.2 u)) := by
    ring
  simp_rw [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib]
  ring

theorem sum_coordIndicator_swap_cross {j k : Fin n} (hjk : j ≠ k) (i l : Fin c)
    (u : Multislice n c κ) :
    (∑ p : Fin n × Fin n,
      (coordIndicator j i u - coordIndicator j i (transposeCoords p.1 p.2 u)) *
      (coordIndicator k l u - coordIndicator k l (transposeCoords p.1 p.2 u))) =
      2 * ((coordIndicator j i u - coordIndicator k i u) *
        (coordIndicator k l u - coordIndicator j l u)) := by
  classical
  let F (p : Fin n × Fin n) :=
    (coordIndicator j i u - coordIndicator j i (transposeCoords p.1 p.2 u)) *
      (coordIndicator k l u - coordIndicator k l (transposeCoords p.1 p.2 u))
  have hoff (p : Fin n × Fin n) (h₁ : p ≠ (j, k)) (h₂ : p ≠ (k, j)) : F p = 0 := by
    rcases p with ⟨a, b⟩
    dsimp [F]
    rw [coordIndicator_transpose_cases κ j i (a, b) u,
      coordIndicator_transpose_cases κ k l (a, b) u]
    by_cases haj : a = j
    · subst a
      have hbk : b ≠ k := fun h => h₁ (Prod.ext rfl h)
      simp [hjk, hbk]
    · by_cases hbj : b = j
      · subst b
        have hak : a ≠ k := fun h => h₂ (Prod.ext h rfl)
        simp [haj, hak, hjk]
      · simp [haj, hbj]
  have hsupport : (∑ p : Fin n × Fin n, F p) = ∑ p ∈ ({(j, k), (k, j)} : Finset _), F p := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p _ hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    exact hoff p hp.1 hp.2
  change (∑ p, F p) = _
  have hne : (j, k) ∉ ({(k, j)} : Finset _) :=
    fun h => hjk (congrArg Prod.fst (Finset.mem_singleton.1 h))
  rw [hsupport, Finset.sum_insert hne, Finset.sum_singleton]
  simp only [F, coordIndicator_transpose_cases, ite_true, hjk, hjk.symm, ite_false]
  ring

theorem coordIndicator_mul_same (j : Fin n) (i l : Fin c) (u : Multislice n c κ) :
    coordIndicator j i u * coordIndicator j l u =
      if i = l then coordIndicator j i u else 0 := by
  by_cases hi : u.val j = i <;> by_cases hl : u.val j = l <;>
    simp_all [coordIndicator]

/-- The quadratic part of the action exchanges the two coordinates of
the product. The remaining terms are linear coordinate indicators. -/
theorem transpositionLaplacian_coordIndicator_mul (hn : 2 ≤ n) {j k : Fin n} (hjk : j ≠ k)
    (i l : Fin c) :
    transpositionLaplacian κ (coordIndicator j i * coordIndicator k l) = fun u =>
      (2 * (n : ℝ) - 1) * (coordIndicator j i u * coordIndicator k l u) -
        coordIndicator k i u * coordIndicator j l u +
        ((if i = l then 1 else 0) - (κ l : ℝ)) * coordIndicator j i u +
        ((if i = l then 1 else 0) - (κ i : ℝ)) * coordIndicator k l u := by
  funext u
  rw [transpositionLaplacian_mul, sum_coordIndicator_swap_cross hjk,
    congrFun (transpositionLaplacian_coordIndicator hn j i),
    congrFun (transpositionLaplacian_coordIndicator hn k l)]
  have hleft : coordIndicator j i u * coordIndicator j l u =
      (if i = l then 1 else 0) * coordIndicator j i u := by
    rw [coordIndicator_mul_same]
    split <;> simp
  have hright : coordIndicator k i u * coordIndicator k l u =
      (if i = l then 1 else 0) * coordIndicator k l u := by
    rw [mul_comm, coordIndicator_mul_same]
    by_cases h : i = l <;> simp [h, eq_comm]
  linear_combination hleft + hright

end Slice.FKN
