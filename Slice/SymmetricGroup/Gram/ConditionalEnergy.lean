import Slice.SymmetricGroup.Gram.Restriction
import Slice.SymmetricGroup.ConditionalOrthogonality

/-!
# Conditional energies of the layers at one fixed pair

For a layered normalized representation `F = ∑_k F_k` on `S_n` and a fixed pair `r ↦ v`, the
conditional second moment of `F` on `{π : π(r) = v}` is the sum of the conditional layer
energies plus twice the signed pairings of adjacent layers
(`layered_singleton_secondMoment_eq_adjacent`). Each adjacent pairing is bounded below by
`-8` times the global energy of the lower layer minus half the conditional energy of the upper
one (`singleton_adjacent_pairing_lower_bound`). Absorbing these terms gives
`∑_k E[F_k² | π(r) = v] ≤ 2·E[F² | π(r) = v] + 16·E[F²]`
(`singleton_layer_secondMoments_le`), for `4d ≤ n - 1`. The setting is §6 of
Filmus–Kindler–Lifshitz–Minzer, *Hypercontractivity on the symmetric group*.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators
noncomputable section

/-- For `4j ≤ n - 1`, normalized layers `a` of degree `j` and `b` of degree `j + 1`, and a
fixed pair `(R, V)`: twice the conditional mean of `F_a·F_b` on `{π : π(R) = V}` is at least
`-8·E[F_a²] - (1/2)·E[F_b² | π(R) = V]`, where the first mean is over all of `S_n`. -/
theorem singleton_adjacent_pairing_lower_bound {j n : ℕ} (hn : 4 * j ≤ n - 1)
    (a : CoefficientArray j n) (ha : IsNormalizedArray j a)
    (b : CoefficientArray (j + 1) n) (hb : IsNormalizedArray (j + 1) b)
    (R V : OrderedTuple 1 n) :
    -8 * ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 2) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) -
      (1/2) * ((∑ ρ : Equiv.Perm (Fin (n - 1)),
        coefficientRepresentation b (prefixExtendPermutation R V ρ) ^ 2) /
          (Fintype.card (Equiv.Perm (Fin (n - 1))) : ℝ)) ≤
      2 * ((∑ ρ : Equiv.Perm (Fin (n - 1)),
        coefficientRepresentation a (prefixExtendPermutation R V ρ) *
          coefficientRepresentation b (prefixExtendPermutation R V ρ)) /
            (Fintype.card (Equiv.Perm (Fin (n - 1))) : ℝ)) := by
  classical
  let M : ℝ := Fintype.card (Equiv.Perm (Fin (n - 1)))
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let X : Equiv.Perm (Fin (n - 1)) → ℝ :=
    fun ρ => coefficientRepresentation a (prefixExtendPermutation R V ρ)
  let Y : Equiv.Perm (Fin (n - 1)) → ℝ :=
    fun ρ => coefficientRepresentation b (prefixExtendPermutation R V ρ)
  let E : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 2)/N
  have hM : 0 < M := by dsimp [M]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hex :
      ∃ U : Equiv.Perm (Fin (n - 1)) → ℝ,
        (∑ ρ : Equiv.Perm (Fin (n - 1)), U ρ ^ 2)/M ≤ 4 * E ∧
          (∑ ρ : Equiv.Perm (Fin (n - 1)), X ρ * Y ρ) =
            ∑ ρ : Equiv.Perm (Fin (n - 1)), U ρ * Y ρ := by
    cases j with
    | zero =>
      refine ⟨X, ?_, rfl⟩
      let c := coefficientRepresentation a (Equiv.refl (Fin n))
      have hc (π : Equiv.Perm (Fin n)) : coefficientRepresentation a π = c := by
        simp [c, coefficientRepresentation, permMonomial]
      have hX (ρ : Equiv.Perm (Fin (n - 1))) : X ρ = c := hc _
      have hE : E = c ^ 2 := by
        dsimp only [E]
        simp only [hc, sum_const, card_univ, nsmul_eq_mul]
        change N * c ^ 2/N = c ^ 2
        field_simp
      rw [hE]
      simp only [hX, sum_const, card_univ, nsmul_eq_mul]
      have hmean : M * c ^ 2/M = c ^ 2 := by field_simp
      change M * c ^ 2/M ≤ 4 * c ^ 2
      rw [hmean]
      nlinarith [sq_nonneg c]
    | succ k =>
      have hconstructor :
          ∀ A : CoefficientArray (k + 1) n, IsNormalizedArray (k + 1) A →
            ∃ (u : CoefficientArray (k + 1) (n - 1))
              (G : Equiv.Perm (Fin (n - 1)) → ℝ),
              IsNormalizedArray (k + 1) u ∧ G ∈ permDegreeLE (n - 1) k ∧
                (∀ ρ, coefficientRepresentation A (prefixExtendPermutation R V ρ)=
                  coefficientRepresentation u ρ + G ρ) ∧
                (∑ ρ : Equiv.Perm (Fin (n - 1)), coefficientRepresentation u ρ ^ 2)/M ≤
                  4 * ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation A π ^ 2)/N) := by
        rw [Nat.add_comm k 1]
        intro A hA
        exact exists_singleton_restriction_top_le
          (by simpa only [Nat.add_comm k 1] using hn) A hA R V
      obtain ⟨u, G, hu, hG, hrep, hbudget⟩ := hconstructor a ha
      refine ⟨coefficientRepresentation u, hbudget, ?_⟩
      have horth := normalized_restriction_pairing_eq_zero
        (by omega : 1 + k < k + 1 + 1) b hb R V G hG
      change (∑ ρ : Equiv.Perm (Fin (n - 1)),
        coefficientRepresentation a (prefixExtendPermutation R V ρ) * Y ρ) = _
      simp_rw [hrep, add_mul]
      rw [sum_add_distrib]
      simp only [Y, horth, add_zero]
  obtain ⟨U, hU, hpair⟩ := hex
  have hyoung :
      (∑ ρ : Equiv.Perm (Fin (n - 1)), (-2 * U ρ ^ 2 - (1/2) * Y ρ ^ 2)) ≤
        ∑ ρ : Equiv.Perm (Fin (n - 1)), 2 * (U ρ * Y ρ) := by
    apply sum_le_sum
    intro ρ hρ
    nlinarith [sq_nonneg (2 * U ρ + Y ρ)]
  simp only [sum_sub_distrib, ← mul_sum] at hyoung
  have hmean := div_le_div_of_nonneg_right hyoung hM.le
  have hmean' :
      -2 * ((∑ ρ : Equiv.Perm (Fin (n - 1)), U ρ ^ 2)/M) -
        (1/2) * ((∑ ρ : Equiv.Perm (Fin (n - 1)), Y ρ ^ 2)/M) ≤
        2 * ((∑ ρ : Equiv.Perm (Fin (n - 1)), X ρ * Y ρ)/M) := by
    rw [hpair]
    convert hmean using 1 <;> ring
  change -8 * E - (1/2) * ((∑ ρ : Equiv.Perm (Fin (n - 1)), Y ρ ^ 2)/M) ≤
    2 * ((∑ ρ : Equiv.Perm (Fin (n - 1)), X ρ * Y ρ)/M)
  nlinarith only [hU, hmean']

/-- For `4d ≤ n - 1` and a layered normalized representation of `F` of degree `d`, the
conditional layer energies at a fixed pair satisfy
`∑_k E[F_k² | π(R) = V] ≤ 2·permCondSq F R V + 16·E[F²]`. -/
theorem singleton_layer_secondMoments_le {d n : ℕ} (hn : 4 * d ≤ n - 1)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ k, CoefficientArray k n)
    (hrep : IsLayeredNormalizedRepresentation d F a) (R V : OrderedTuple 1 n) :
    (∑ k ∈ range (d + 1),
      (∑ ρ : Equiv.Perm (Fin (n - 1)),
        coefficientRepresentation (a k) (prefixExtendPermutation R V ρ) ^ 2) /
          (Fintype.card (Equiv.Perm (Fin (n - 1))) : ℝ)) ≤
      2 * permCondSq F R V +
        16 * ((∑ π : Equiv.Perm (Fin n), F π ^ 2) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  classical
  let M : ℝ := Fintype.card (Equiv.Perm (Fin (n - 1)))
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let A (k : ℕ) : ℝ :=
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a k) π ^ 2)/N
  let B (k : ℕ) : ℝ :=
    (∑ ρ : Equiv.Perm (Fin (n - 1)),
      coefficientRepresentation (a k) (prefixExtendPermutation R V ρ) ^ 2)/M
  let C (k : ℕ) : ℝ :=
    (∑ ρ : Equiv.Perm (Fin (n - 1)),
      coefficientRepresentation (a k) (prefixExtendPermutation R V ρ) *
        coefficientRepresentation (a (k + 1)) (prefixExtendPermutation R V ρ))/M
  have hM : 0 < M := by dsimp [M]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hB (k : ℕ) : 0 ≤ B k := by dsimp [B]; positivity
  have hA (k : ℕ) : 0 ≤ A k := by dsimp [A]; positivity
  have hlower (k : ℕ) (hk : k ∈ range d) : -8 * A k - (1/2) * B (k + 1) ≤ 2 * C k := by
    have hkd := mem_range.mp hk
    exact singleton_adjacent_pairing_lower_bound (by omega : 4 * k ≤ n - 1)
      (a k) (hrep.1 k) (a (k + 1)) (hrep.1 (k + 1)) R V
  have hsum := sum_le_sum hlower
  simp only [sum_sub_distrib, ← mul_sum] at hsum
  have hshift : (∑ k ∈ range d, B (k + 1)) ≤ ∑ k ∈ range (d + 1), B k := by
    rw [sum_range_succ']
    exact le_add_of_nonneg_right (hB 0)
  have hpyth :
      (∑ k ∈ range (d + 1), A k)=
        (∑ π : Equiv.Perm (Fin n), F π ^ 2)/N := by
    dsimp only [A]
    rw [← sum_div, ← layered_representation_secondMoment_eq F a hrep]
  have hglobal :
      (∑ k ∈ range d, A k) ≤ (∑ π : Equiv.Perm (Fin n), F π ^ 2)/N := by
    rw [← hpyth, sum_range_succ]
    exact le_add_of_nonneg_right (hA d)
  have hfiber (H : Equiv.Perm (Fin n) → ℝ) :
      (∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i) = V.val i), H π) =
        ∑ ρ : Equiv.Perm (Fin (n - 1)), H (prefixExtendPermutation R V ρ) := by
    have hsub :
        (∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i) = V.val i), H π) =
          ∑ π : permConstraintFiber R V, H π.val :=
      sum_subtype
        (p := fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i) = V.val i)
        (univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i) = V.val i))
        (by intro π; simp) H
    rw [hsub, sum_prefixPermutationEquiv R V H]
  have hraw := layered_singleton_secondMoment_eq_adjacent F a hrep R V
  simp_rw [hfiber] at hraw
  have hband : permCondSq F R V = (∑ k ∈ range (d + 1), B k) + 2*∑ k ∈ range d, C k := by
    rw [permCondSq_eq_prefix_complement_mean]
    have h := congrArg (fun z : ℝ => z/M) hraw
    simpa only [B, C, M, add_div, mul_div_assoc, sum_div] using h
  change (∑ k ∈ range (d + 1), B k) ≤
    2 * permCondSq F R V + 16 * ((∑ π : Equiv.Perm (Fin n), F π ^ 2)/N)
  linarith only [hsum, hshift, hglobal, hband]

end

end Slice.SymmetricGroup
