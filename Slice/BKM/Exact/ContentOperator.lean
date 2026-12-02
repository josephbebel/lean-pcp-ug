import Slice.BKM.Exact.DisjointDerivative
import Slice.BKM.Exact.JucysMurphy
import Slice.BKM.Exact.ThreeRowScalars

/-!
# The disjoint-transposition operator in content coordinates

The square of the transposition sum and the sum of the Jucys–Murphy squares
determine the double-transposition sum. This identity gives the content
scalar in any representation where the transposition sum and the sum of
Jucys–Murphy squares act with the specified eigenvalues.
-/

namespace Slice.BKM.Exact

noncomputable section

open scoped BigOperators

/-- The first Jucys–Murphy power sum is the entire transposition class sum. -/
theorem transpositionClassSum_eq_sum_jucysMurphy (N : ℕ) :
    transpositionClassSum N = ∑ j : Fin N, jucysMurphy N j := by
  classical
  unfold transpositionClassSum jucysMurphy
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _) appendixPairTerm]
  apply Finset.sum_congr rfl
  intro j hj
  refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
  · intro p hp
    have h := Finset.mem_filter.mp hp
    have hp' := (Finset.mem_filter.mp h.1).2
    simp [← h.2, hp']
  · intro p hp q hq he
    exact Prod.ext he ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  · intro i hi
    exact ⟨(i, j), by simpa [appendixTranspositionPairs] using hi, rfl⟩
  · intro p hp
    simp only [appendixPairTerm, appendixSwapPair, ← (Finset.mem_filter.mp hp).2]

/-- Express the normalized disjoint-transposition operator in the two symmetric
Jucys–Murphy power sums. -/
theorem disjointTranspositionClassOperator_eq_jucysMurphy {N : ℕ} (hN : 4 ≤ N) :
    disjointTranspositionClassOperator N =
      1 - (4 / ((N : ℂ) * ((N : ℂ) - 1))) • transpositionClassSum N +
        (4 / ((N : ℂ) * ((N : ℂ) - 1) * ((N : ℂ) - 2) * ((N : ℂ) - 3))) •
          (transpositionClassSum N ^ 2 - (3 : ℂ) • jucysMurphySquareSum N +
            ((N : ℂ) * ((N : ℂ) - 1)) • 1) := by
  let A : ℂ := (N : ℂ) * ((N : ℂ) - 1)
  let P : ℂ := A * ((N : ℂ) - 2) * ((N : ℂ) - 3)
  have hpair : ((appendixTranspositionPairs N).card : ℂ) = A / 2 := by
    rw [appendixTranspositionPairs_card, Nat.cast_div (Nat.even_mul_pred_self N).two_dvd
      (by norm_num : ((2 : ℕ) : ℂ) ≠ 0), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N)]
    rfl
  have hdouble : ((appendixDoubleTranspositionClassSupport N).card : ℂ) = P / 8 := by
    rw [appendixDoubleTranspositionClassSupport_card,
      Nat.cast_div (appendixFourConsecutiveProduct_dvd_eight N hN)
        (by norm_num : ((8 : ℕ) : ℂ) ≠ 0)]
    simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N),
      Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_sub (by omega : 3 ≤ N)]
    rfl
  have hbracket :
      transpositionClassSum N ^ 2 - (3 : ℂ) • jucysMurphySquareSum N + A • 1 =
        (2 : ℂ) • appendixDoubleTranspositionClassSum N := by
    rw [transpositionClassSum_sq, jucysMurphySquareSum_eq_classSum, map_one]
    simp only [← Nat.cast_smul_eq_nsmul ℂ, hpair, smul_add, smul_smul]
    module
  change _ = 1 - (4 / A) • transpositionClassSum N + (4 / P) • _
  rw [hbracket, smul_smul, disjointTranspositionClassOperator, hpair, hdouble]
  have h₁ : (2 : ℂ) / (A / 2) = 4 / A := by rw [div_div_eq_mul_div]; norm_num
  have h₂ : (1 : ℂ) / (P / 8) = 4 / P * 2 := by rw [div_div_eq_mul_div]; ring
  rw [h₁, h₂]

/-- The class operator acts by the disjoint-transposition content scalar on a
common eigenvector with the two content eigenvalues. -/
theorem disjointTranspositionClassOperator_apply_of_content
    {V : Type*} [AddCommGroup V] [Module ℂ V] {μ : YoungDiagram}
    (hN : 4 ≤ μ.card) (ρ : Representation ℂ (Equiv.Perm (Fin μ.card)) V) (v : V)
    (hT : ρ.asAlgebraHom (transpositionClassSum μ.card) v = (μ.contentSum : ℂ) • v)
    (hJ : ρ.asAlgebraHom (jucysMurphySquareSum μ.card) v = (μ.contentSquareSum : ℂ) • v) :
    ρ.asAlgebraHom (disjointTranspositionClassOperator μ.card) v =
      (disjointTranspositionContentScalar μ : ℂ) • v := by
  have hT₂ : ρ.asAlgebraHom (transpositionClassSum μ.card ^ 2) v =
      (μ.contentSum : ℂ) ^ 2 • v := by
    rw [pow_two, map_mul]
    change ρ.asAlgebraHom (transpositionClassSum μ.card)
      (ρ.asAlgebraHom (transpositionClassSum μ.card) v) = _
    rw [hT, map_smul, hT, smul_smul, pow_two]
  rw [disjointTranspositionClassOperator_eq_jucysMurphy hN]
  simp only [map_add, map_sub, map_smul, map_one, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, one_apply_eq_self, hT, hT₂, hJ]
  unfold disjointTranspositionContentScalar
  push_cast
  module

/-- A common Jucys–Murphy eigenvector whose eigenvalues list the diagram's cell
contents has the required two content eigenvalues. -/
theorem disjointTranspositionClassOperator_apply_of_jucysMurphy
    {V : Type*} [AddCommGroup V] [Module ℂ V] {μ : YoungDiagram}
    (hN : 4 ≤ μ.card) (ρ : Representation ℂ (Equiv.Perm (Fin μ.card)) V) (v : V)
    (cells : Fin μ.card ≃ {p // p ∈ μ.cells})
    (hJ : ∀ i, ρ.asAlgebraHom (jucysMurphy μ.card i) v =
      ((((cells i).1.2 : ℤ) - ((cells i).1.1 : ℤ) : ℤ) : ℂ) • v) :
    ρ.asAlgebraHom (disjointTranspositionClassOperator μ.card) v =
      (disjointTranspositionContentScalar μ : ℂ) • v := by
  let c (p : ℕ × ℕ) : ℤ := (p.2 : ℤ) - (p.1 : ℤ)
  have hsum (f : ℤ → ℤ) : (∑ i : Fin μ.card, f (c (cells i).1)) =
      ∑ p ∈ μ.cells, f (c p) :=
    (Fintype.sum_equiv cells _ _ (fun _ => rfl)).trans (Finset.sum_attach μ.cells (f ∘ c))
  change ∀ i, ρ.asAlgebraHom (jucysMurphy μ.card i) v = (c (cells i).1 : ℂ) • v at hJ
  apply disjointTranspositionClassOperator_apply_of_content hN ρ v
  · rw [transpositionClassSum_eq_sum_jucysMurphy, map_sum, LinearMap.sum_apply]
    simp only [hJ, ← Finset.sum_smul, ← Int.cast_sum]
    have hC : (∑ i, c (cells i).1) = ∑ p ∈ μ.cells, c p := hsum id
    rw [hC]
    rfl
  · have hJ₂ (i : Fin μ.card) :
        ρ.asAlgebraHom (jucysMurphy μ.card i * jucysMurphy μ.card i) v =
          (c (cells i).1 : ℂ) ^ 2 • v := by
      rw [map_mul]
      change ρ.asAlgebraHom (jucysMurphy μ.card i) (ρ.asAlgebraHom (jucysMurphy μ.card i) v) = _
      rw [hJ, map_smul, hJ, smul_smul, pow_two]
    rw [jucysMurphySquareSum, map_sum, LinearMap.sum_apply]
    simp only [hJ₂, ← Finset.sum_smul, ← Int.cast_pow, ← Int.cast_sum]
    rw [hsum (fun z => z ^ 2)]
    rfl

end

end Slice.BKM.Exact
