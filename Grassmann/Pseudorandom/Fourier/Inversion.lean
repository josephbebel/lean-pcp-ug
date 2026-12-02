import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Grassmann.Pseudorandom.Fourier.Level

/-!
# Fourier inversion on tuple space

This file proves finite Fourier inversion for the tuple characters `hCharacter` of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006). Orthogonality of characters gives column orthogonality of the character table;
since the table is square, a one-sided matrix inverse is two-sided, which gives row orthogonality
and then pointwise inversion. Consequences: Fourier coefficients determine a function, and the
rank-level projections `fourierLevel` sum to the function.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u v

/-- A frequency tuple has rank at most the number of tuple coordinates. -/
theorem frequencyRank_le_card
    {ι : Type u} {V : Type v} [Fintype ι] [AddCommGroup V] [Module F2 V]
    (T : ι → V) :
    frequencyRank T ≤ Fintype.card ι := by
  classical
  unfold frequencyRank
  have : Fintype (Set.range T) := Set.Finite.fintype (Set.finite_range T)
  exact (finrank_span_le_card (R := F2) (M := V) (Set.range T)).trans (by
    rw [Set.toFinset_card]
    exact Fintype.card_range_le T)

/--
Normalized row orthogonality for the tuple-character table:
`|HVertex ι V|⁻¹ ∑_T χ_T(x) χ_T(y) = [x = y]`. It is the frequency-sum dual of
`avg_hCharacter_mul_eq_if_eq`, derived from it by inverting the square character table.
-/
theorem inv_card_mul_sum_hCharacter_mul_hCharacter_eq_if_eq
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (x y : HVertex ι V) :
    ((Fintype.card (HVertex ι V) : ℝ)⁻¹) *
        ∑ T : ι → V, hCharacter B T x * hCharacter B T y =
      if x = y then 1 else 0 := by
  classical
  let A : Matrix (ι → V) (HVertex ι V) ℝ := fun T x => hCharacter B T x
  let C : Matrix (HVertex ι V) (ι → V) ℝ :=
    ((Fintype.card (HVertex ι V) : ℝ)⁻¹) • Matrix.transpose A
  have hleft : A * C = 1 := by
    ext S T
    rw [Matrix.mul_apply]
    dsimp [A, C]
    calc
      (∑ x : HVertex ι V,
          hCharacter B S x *
            ((Fintype.card (HVertex ι V) : ℝ)⁻¹ * hCharacter B T x))
          = ((Fintype.card (HVertex ι V) : ℝ)⁻¹) *
              ∑ x : HVertex ι V, hCharacter B S x * hCharacter B T x := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _
            ring
      _ = Probability.avg (fun x : HVertex ι V => hCharacter B S x * hCharacter B T x) := by
            unfold Probability.avg
            ring
      _ = (1 : Matrix (ι → V) (ι → V) ℝ) S T := by
            rw [avg_hCharacter_mul_eq_if_eq B hB S T]
            rw [Matrix.one_apply]
  have hright : C * A = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (HVertex ι V))).mp hleft
  have hentry : (C * A) x y = (1 : Matrix (HVertex ι V) (HVertex ι V) ℝ) x y :=
    congrArg (fun M : Matrix (HVertex ι V) (HVertex ι V) ℝ => M x y) hright
  rw [Matrix.mul_apply] at hentry
  dsimp [A, C] at hentry
  calc
    ((Fintype.card (HVertex ι V) : ℝ)⁻¹) *
        ∑ T : ι → V, hCharacter B T x * hCharacter B T y
        = ∑ T : ι → V,
            (((Fintype.card (HVertex ι V) : ℝ)⁻¹) * hCharacter B T x) *
              hCharacter B T y := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro T _
          ring
    _ = if x = y then 1 else 0 := by
          simp only [Matrix.transpose] at hentry
          simpa [Matrix.one_apply] using hentry

/--
Finite Fourier inversion for tuple characters: the character combination with
Fourier coefficients of `F` reconstructs `F` pointwise.
-/
theorem hCharacterCombination_fourierCoeff_eq
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) :
    hCharacterCombination B (fun T : ι → V => fourierCoeff B F T) (fun T => T) = F := by
  classical
  funext x
  let n : ℝ := Fintype.card (HVertex ι V)
  unfold hCharacterCombination fourierCoeff Probability.avg
  calc
    (∑ T : ι → V,
        ((∑ y : HVertex ι V, F y * hCharacter B T y) /
            (Fintype.card (HVertex ι V) : ℝ)) *
          hCharacter B T x)
        = ∑ T : ι → V, ∑ y : HVertex ι V,
            F y * (n⁻¹ * (hCharacter B T y * hCharacter B T x)) := by
          apply Finset.sum_congr rfl
          intro T _
          calc
            ((∑ y : HVertex ι V, F y * hCharacter B T y) /
                (Fintype.card (HVertex ι V) : ℝ)) *
              hCharacter B T x
                = ∑ y : HVertex ι V,
                    (F y * hCharacter B T y) *
                      ((Fintype.card (HVertex ι V) : ℝ)⁻¹ * hCharacter B T x) := by
                  rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
                  apply Finset.sum_congr rfl
                  intro y _
                  ring
            _ = ∑ y : HVertex ι V,
                  F y * (n⁻¹ * (hCharacter B T y * hCharacter B T x)) := by
                  apply Finset.sum_congr rfl
                  intro y _
                  dsimp [n]
                  ring
    _ = ∑ y : HVertex ι V, ∑ T : ι → V,
          F y * (n⁻¹ * (hCharacter B T y * hCharacter B T x)) := by
          rw [Finset.sum_comm]
    _ = ∑ y : HVertex ι V,
          F y * (n⁻¹ * ∑ T : ι → V, hCharacter B T y * hCharacter B T x) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [← Finset.mul_sum]
          rw [← Finset.mul_sum]
    _ = ∑ y : HVertex ι V, F y * (if y = x then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [inv_card_mul_sum_hCharacter_mul_hCharacter_eq_if_eq B hB y x]
    _ = F x := by
          rw [Finset.sum_eq_single x]
          · simp
          · intro y _ hyx
            rw [ite_eq_right hyx]
            ring
          · intro hx
            exact False.elim (hx (Finset.mem_univ x))

/--
Fourier coefficients separate functions on tuple space: if `F` and `G` have the same Fourier
coefficients then `F = G`.
-/
theorem eq_of_fourierCoeff_eq
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    {F G : HVertex ι V → ℝ} (hcoeff : ∀ T : ι → V, fourierCoeff B F T = fourierCoeff B G T) :
    F = G := by
  rw [← hCharacterCombination_fourierCoeff_eq B hB F]
  rw [← hCharacterCombination_fourierCoeff_eq B hB G]
  funext x
  unfold hCharacterCombination
  apply Finset.sum_congr rfl
  intro T _
  simp [hcoeff T]

/-- Fourier coefficients commute with finite sums of functions. -/
theorem fourierCoeff_sum
    {σ : Type*} {ι : Type u} {V : Type v}
    [Fintype σ] [Fintype ι] [DecidableEq ι] [Fintype V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V)
    (F : σ → HVertex ι V → ℝ) (T : ι → V) :
    fourierCoeff B (fun x : HVertex ι V => ∑ s : σ, F s x) T =
      ∑ s : σ, fourierCoeff B (F s) T := by
  unfold fourierCoeff
  calc
    Probability.avg (fun x : HVertex ι V => (∑ s : σ, F s x) * hCharacter B T x)
        = Probability.avg (fun x : HVertex ι V => ∑ s : σ, F s x * hCharacter B T x) := by
          apply Probability.avg_eq_of_const
          intro x
          rw [Finset.sum_mul]
    _ = ∑ s : σ, Probability.avg (fun x : HVertex ι V => F s x * hCharacter B T x) := by
          rw [Probability.avg_sum_comm]

/--
The finite Fourier-rank decomposition of a function: summing all rank
projections reconstructs the function.
-/
theorem sum_fourierLevel_eq
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) :
    (fun x : HVertex ι V =>
      ∑ i : Fin (Fintype.card ι + 1), fourierLevel B F i.1 x) = F := by
  classical
  apply eq_of_fourierCoeff_eq B hB
  intro S
  let idx : Fin (Fintype.card ι + 1) :=
    ⟨frequencyRank S, Nat.lt_succ_of_le (frequencyRank_le_card S)⟩
  rw [fourierCoeff_sum]
  rw [Finset.sum_eq_single idx]
  · rw [fourierCoeff_fourierLevel_of_rank B hB F idx.1 S]
    rfl
  · intro j _ hj
    have hne : frequencyRank S ≠ j.1 := by
      intro hrank
      apply hj
      ext
      exact hrank.symm
    rw [fourierCoeff_fourierLevel_eq_zero_of_rank_ne B hB F j.1 S hne]
  · intro hidx
    exact False.elim (hidx (Finset.mem_univ idx))

end Grassmann.Pseudorandom
