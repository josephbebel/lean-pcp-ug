import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Grassmann.Pseudorandom.Fourier.Support

/-!
# Fourier level projections for the `H` graph

Definition 2.11 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), decomposes a function on tuple space into Fourier levels according to
the rank of the frequency tuple. This file defines the level-`i` component `fourierLevel` and
proves its basic laws: its Fourier coefficients, that it is an eigenfunction of the `H` walk with
eigenvalue `2^{-i}`, that the level projections are idempotent and mutually orthogonal, that
they preserve basis invariance, and the Parseval formula for one level.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u v

/--
The Fourier level-`i` component of `F`: `∑ F̂(T) χ_T` over the frequency tuples `T` of rank `i`.
-/
def fourierLevel {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (F : HVertex ι V → ℝ)
    (i : ℕ) : HVertex ι V → ℝ :=
  hCharacterCombination B
    (fun T : {T : ι → V // frequencyRank T = i} => fourierCoeff B F T.1)
    (fun T : {T : ι → V // frequencyRank T = i} => T.1)

theorem fourierLevel_apply {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (F : HVertex ι V → ℝ)
    (i : ℕ) (x : HVertex ι V) :
    fourierLevel B F i x =
      ∑ T : {T : ι → V // frequencyRank T = i},
        fourierCoeff B F T.1 * hCharacter B T.1 x := by
  rfl

/-- A frequency tuple has rank zero exactly when every coordinate frequency is zero. -/
theorem frequencyRank_eq_zero_iff_forall_eq_zero {ι : Type u} {V : Type v}
    [Fintype ι] [AddCommGroup V] [Module F2 V] (T : ι → V) :
    frequencyRank T = 0 ↔ ∀ i, T i = 0 := by
  classical
  unfold frequencyRank
  have : Module.Finite F2 (Submodule.span F2 (Set.range T)) :=
    Module.Finite.span_of_finite F2 (Set.finite_range T)
  rw [Submodule.finrank_eq_zero, Submodule.span_eq_bot]
  constructor
  · intro h i
    exact h (T i) (Set.mem_range_self i)
  · intro h x hx
    rcases hx with ⟨i, rfl⟩
    exact h i

/-- If a frequency tuple has maximum possible rank, its coordinates are linearly independent. -/
theorem linearIndependent_of_frequencyRank_eq_card {ι : Type u} {V : Type v}
    [Fintype ι] [AddCommGroup V] [Module F2 V] {T : ι → V}
    (hT : frequencyRank T = Fintype.card ι) :
    LinearIndependent F2 T := by
  rw [linearIndependent_iff_card_eq_finrank_span]
  exact hT.symm

/-- The all-zero tuple character is the constant one function. -/
theorem hCharacter_zero {ι : Type u} {V : Type v}
    [Fintype ι] [AddCommGroup V] [Module F2 V] (B : Pairing V)
    (x : HVertex ι V) :
    hCharacter B (fun _ : ι => (0 : V)) x = 1 := by
  unfold hCharacter
  apply Finset.prod_eq_one
  intro i _
  simp [walsh]

/-- The Fourier coefficient at the all-zero frequency is the uniform average. -/
theorem fourierCoeff_zeroFrequency {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex ι V → ℝ) :
    fourierCoeff B F (fun _ : ι => (0 : V)) = Probability.avg F := by
  unfold fourierCoeff
  apply Probability.avg_eq_of_const
  intro x
  rw [hCharacter_zero]
  ring

/-- The zeroth Fourier level is the constant density/average term. -/
theorem fourierLevel_zero_apply {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (F : HVertex ι V → ℝ)
    (x : HVertex ι V) :
    fourierLevel B F 0 x = Probability.avg F := by
  classical
  let zeroIdx : {T : ι → V // frequencyRank T = 0} :=
    ⟨fun _ : ι => (0 : V), by
      rw [frequencyRank_eq_zero_iff_forall_eq_zero]
      intro i
      rfl⟩
  rw [fourierLevel_apply]
  rw [Finset.sum_eq_single zeroIdx]
  · rw [fourierCoeff_zeroFrequency, hCharacter_zero]
    ring
  · intro T _ hT
    exfalso
    apply hT
    apply Subtype.ext
    funext i
    exact (frequencyRank_eq_zero_iff_forall_eq_zero T.1).mp T.2 i
  · intro hzero
    exact False.elim (hzero (Finset.mem_univ zeroIdx))

/-- The level component is an eigenfunction of the `H` walk with eigenvalue `2^{-i}`. -/
theorem HOperator_fourierLevel {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) (i : ℕ) :
    HOperator (fourierLevel B F i) =
      fun x : HVertex ι V => ((2 : ℝ) ^ i)⁻¹ * fourierLevel B F i x := by
  unfold fourierLevel
  exact HOperator_hCharacterCombination_sameLevel B hB
    (fun T : {T : ι → V // frequencyRank T = i} => fourierCoeff B F T.1)
    (fun T : {T : ι → V // frequencyRank T = i} => T.1) i
    (fun T => T.2)

/-- Pointwise form of `HOperator_fourierLevel`. -/
theorem HOperator_fourierLevel_apply {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) (i : ℕ) (x : HVertex ι V) :
    HOperator (fourierLevel B F i) x =
      ((2 : ℝ) ^ i)⁻¹ * fourierLevel B F i x := by
  exact congr_fun (HOperator_fourierLevel B hB F i) x

/-- Fourier coefficients of the level component vanish away from that level. -/
theorem fourierCoeff_fourierLevel_eq_zero_of_rank_ne {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) (i : ℕ) (S : ι → V) (hS : frequencyRank S ≠ i) :
    fourierCoeff B (fourierLevel B F i) S = 0 := by
  unfold fourierLevel
  exact fourierCoeff_hCharacterCombination_eq_zero_of_ne B hB
    (fun T : {T : ι → V // frequencyRank T = i} => fourierCoeff B F T.1)
    (fun T : {T : ι → V // frequencyRank T = i} => T.1) S
    (fun T hTS => hS (by rw [← hTS]; exact T.2))

/-- On its own level, the level component has the same Fourier coefficient as the source
function. -/
theorem fourierCoeff_fourierLevel_of_rank {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) (i : ℕ) (S : ι → V) (hS : frequencyRank S = i) :
    fourierCoeff B (fourierLevel B F i) S = fourierCoeff B F S := by
  classical
  let idx : {T : ι → V // frequencyRank T = i} := ⟨S, hS⟩
  unfold fourierLevel
  have hcoeff :=
    fourierCoeff_hCharacterCombination_of_injective B hB
      (fun T : {T : ι → V // frequencyRank T = i} => fourierCoeff B F T.1)
      (fun T : {T : ι → V // frequencyRank T = i} => T.1)
      (fun T U hTU => Subtype.ext hTU) idx
  exact hcoeff

/-- Applying the same Fourier rank projection twice gives the same level component. -/
theorem fourierLevel_fourierLevel_same {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) (i : ℕ) :
    fourierLevel B (fourierLevel B F i) i = fourierLevel B F i := by
  funext x
  rw [fourierLevel_apply, fourierLevel_apply]
  apply Finset.sum_congr rfl
  intro T _
  rw [fourierCoeff_fourierLevel_of_rank B hB F i T.1 T.2]

/-- Applying a different Fourier rank projection to one level gives zero. -/
theorem fourierLevel_fourierLevel_eq_zero_of_ne {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) {i j : ℕ} (hij : i ≠ j) :
    fourierLevel B (fourierLevel B F i) j = fun _ : HVertex ι V => 0 := by
  funext x
  rw [fourierLevel_apply]
  apply Finset.sum_eq_zero
  intro T _
  have hT : frequencyRank T.1 ≠ i := by
    intro h
    apply hij
    rw [← h, T.2]
  rw [fourierCoeff_fourierLevel_eq_zero_of_rank_ne B hB F i T.1 hT]
  ring

/--
A finite character combination supported on one Fourier rank is fixed by the
corresponding rank projection.
-/
theorem fourierLevel_hCharacterCombination_level_of_coeff_ne_zero {σ : Type*}
    {ι : Type u} {V : Type v} [Fintype σ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B) (coeff : σ → ℝ)
    (T : σ → ι → V) (i : ℕ) (hRank : ∀ s, coeff s ≠ 0 → frequencyRank (T s) = i) :
    fourierLevel B (hCharacterCombination B coeff T) i =
      hCharacterCombination B coeff T := by
  funext x
  rw [fourierLevel_apply]
  calc
    (∑ U : {T : ι → V // frequencyRank T = i},
        fourierCoeff B (hCharacterCombination B coeff T) U.1 * hCharacter B U.1 x)
        = ∑ U : {T : ι → V // frequencyRank T = i},
            (∑ s : σ, coeff s * (if T s = U.1 then 1 else 0)) *
              hCharacter B U.1 x := by
          apply Finset.sum_congr rfl
          intro U _
          rw [fourierCoeff_hCharacterCombination B hB coeff T U.1]
    _ = ∑ U : {T : ι → V // frequencyRank T = i},
          ∑ s : σ, (coeff s * (if T s = U.1 then 1 else 0)) *
            hCharacter B U.1 x := by
          apply Finset.sum_congr rfl
          intro U _
          rw [Finset.sum_mul]
    _ = ∑ s : σ, ∑ U : {T : ι → V // frequencyRank T = i},
          (coeff s * (if T s = U.1 then 1 else 0)) * hCharacter B U.1 x := by
          rw [Finset.sum_comm]
    _ = ∑ s : σ, coeff s * hCharacter B (T s) x := by
          apply Finset.sum_congr rfl
          intro s _
          by_cases hs : coeff s = 0
          · rw [hs]
            simp
          · let idx : {T : ι → V // frequencyRank T = i} := ⟨T s, hRank s hs⟩
            rw [Finset.sum_eq_single idx]
            · simp [idx]
            · intro U _ hU
              rw [ite_eq_right]
              · ring
              · intro hTU
                apply hU
                exact Subtype.ext hTU.symm
            · intro hidx
              exact False.elim (hidx (Finset.mem_univ idx))
    _ = hCharacterCombination B coeff T x := by
          rfl

/-- Fourier levels of a basis-invariant function are basis-invariant. -/
theorem fourierLevel_basisInvariant {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) {F : HVertex ι V → ℝ}
    (hF : BasisInvariant F) (i : ℕ) :
    BasisInvariant (fourierLevel B F i) := by
  classical
  intro A x
  let eRank : {T : ι → V // frequencyRank T = i} ≃
      {T : ι → V // frequencyRank T = i} := {
    toFun := fun T => ⟨dualFrequencyAction A.toLinearMap T.1, by
      rw [frequencyRank_dualFrequencyAction_equiv A T.1, T.2]⟩
    invFun := fun T => ⟨dualFrequencyAction A.symm.toLinearMap T.1, by
      rw [frequencyRank_dualFrequencyAction_equiv A.symm T.1, T.2]⟩
    left_inv T := by
      apply Subtype.ext
      change dualFrequencyAction A.symm.toLinearMap
          (dualFrequencyAction A.toLinearMap T.1) = T.1
      rw [dualFrequencyAction_comp]
      have hcomp : A.symm.toLinearMap.comp A.toLinearMap =
          (LinearMap.id : (ι → F2) →ₗ[F2] (ι → F2)) := by
        ext c j
        simp
      rw [hcomp, dualFrequencyAction_id]
    right_inv T := by
      apply Subtype.ext
      change dualFrequencyAction A.toLinearMap
          (dualFrequencyAction A.symm.toLinearMap T.1) = T.1
      rw [dualFrequencyAction_comp]
      have hcomp : A.toLinearMap.comp A.symm.toLinearMap =
          (LinearMap.id : (ι → F2) →ₗ[F2] (ι → F2)) := by
        ext c j
        simp
      rw [hcomp, dualFrequencyAction_id] }
  unfold fourierLevel hCharacterCombination
  calc
    (∑ T : {T : ι → V // frequencyRank T = i},
        fourierCoeff B F T.1 *
          hCharacter B T.1 (tupleLinearEquivAction A x))
        = ∑ T : {T : ι → V // frequencyRank T = i},
            fourierCoeff B F T.1 *
              hCharacter B (dualFrequencyAction A.toLinearMap T.1) x := by
          apply Finset.sum_congr rfl
          intro T _
          change fourierCoeff B F T.1 *
              hCharacter B T.1 (tupleLinearMapAction A.toLinearMap x) =
            fourierCoeff B F T.1 *
              hCharacter B (dualFrequencyAction A.toLinearMap T.1) x
          rw [hCharacter_tupleLinearMapAction]
    _ = ∑ U : {T : ι → V // frequencyRank T = i},
        fourierCoeff B F (eRank.symm (eRank U)).1 *
          hCharacter B (eRank U).1 x := by
          apply Finset.sum_congr rfl
          intro T _
          have hleft : (eRank.symm (eRank T)).1 = T.1 :=
            congrArg Subtype.val (eRank.left_inv T)
          have hright : (eRank T).1 = dualFrequencyAction A.toLinearMap T.1 := rfl
          rw [hleft]
          rw [hright]
    _ = ∑ U : {T : ι → V // frequencyRank T = i},
        fourierCoeff B F (eRank.symm U).1 * hCharacter B U.1 x := by
          let summand : {T : ι → V // frequencyRank T = i} → ℝ := fun U =>
            fourierCoeff B F (eRank.symm U).1 * hCharacter B U.1 x
          change (∑ T : {T : ι → V // frequencyRank T = i}, summand (eRank T)) =
            ∑ U : {T : ι → V // frequencyRank T = i}, summand U
          exact Equiv.sum_comp eRank summand
    _ = ∑ U : {T : ι → V // frequencyRank T = i},
        fourierCoeff B F U.1 * hCharacter B U.1 x := by
          apply Finset.sum_congr rfl
          intro U _
          change fourierCoeff B F (dualFrequencyAction A.symm.toLinearMap U.1) *
              hCharacter B U.1 x =
            fourierCoeff B F U.1 * hCharacter B U.1 x
          rw [fourierCoeff_dualFrequencyAction B hF A.symm U.1]

/-- A finite product sum with an equality test against an injective key collapses to the
diagonal. -/
theorem sum_product_diagonal_if_injective {α β : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq β] (f : α → β) (hf : Function.Injective f) (a b : α → ℝ) :
    (∑ p : α × α, a p.1 * b p.2 * (if f p.1 = f p.2 then 1 else 0)) =
      ∑ x : α, a x * b x := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    rw [ite_eq_right]
    · ring
    · intro hxy
      exact hyx (hf hxy.symm)
  · intro hx
    simp at hx

/-- Distinct Fourier rank levels are orthogonal under the uniform inner product. -/
theorem avg_fourierLevel_mul_fourierLevel_eq_zero_of_ne {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F G : HVertex ι V → ℝ) {i j : ℕ} (hij : i ≠ j) :
    Probability.avg (fun x : HVertex ι V => fourierLevel B F i x * fourierLevel B G j x) =
      0 := by
  unfold fourierLevel
  exact avg_hCharacterCombination_mul_eq_zero_of_ne B hB
    (fun T : {T : ι → V // frequencyRank T = i} => fourierCoeff B F T.1)
    (fun T : {T : ι → V // frequencyRank T = j} => fourierCoeff B G T.1)
    (fun T : {T : ι → V // frequencyRank T = i} => T.1)
    (fun T : {T : ι → V // frequencyRank T = j} => T.1)
    (by
      intro S T hST
      apply hij
      have hrank_eq : frequencyRank S.1 = frequencyRank T.1 := congrArg frequencyRank hST
      rw [S.2, T.2] at hrank_eq
      exact hrank_eq)

/-- Inner product of two components on the same Fourier rank level. -/
theorem avg_fourierLevel_mul_fourierLevel {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F G : HVertex ι V → ℝ) (i : ℕ) :
    Probability.avg (fun x : HVertex ι V => fourierLevel B F i x * fourierLevel B G i x) =
      ∑ T : {T : ι → V // frequencyRank T = i},
        fourierCoeff B F T.1 * fourierCoeff B G T.1 := by
  unfold fourierLevel
  rw [avg_hCharacterCombination_mul B hB]
  exact sum_product_diagonal_if_injective
    (fun T : {T : ι → V // frequencyRank T = i} => T.1)
    (fun T U hTU => Subtype.ext hTU)
    (fun T : {T : ι → V // frequencyRank T = i} => fourierCoeff B F T.1)
    (fun T : {T : ι → V // frequencyRank T = i} => fourierCoeff B G T.1)

/-- Squared `L²` mass of one Fourier rank level as the sum of squared coefficients. -/
theorem avg_fourierLevel_sq {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) (i : ℕ) :
    Probability.avg (fun x : HVertex ι V => (fourierLevel B F i x) ^ 2) =
      ∑ T : {T : ι → V // frequencyRank T = i}, (fourierCoeff B F T.1) ^ 2 := by
  calc
    Probability.avg (fun x : HVertex ι V => (fourierLevel B F i x) ^ 2)
        = Probability.avg (fun x : HVertex ι V =>
            fourierLevel B F i x * fourierLevel B F i x) := by
          apply Probability.avg_eq_of_const
          intro x
          ring
    _ = ∑ T : {T : ι → V // frequencyRank T = i},
        fourierCoeff B F T.1 * fourierCoeff B F T.1 := by
          rw [avg_fourierLevel_mul_fourierLevel B hB F F i]
    _ = ∑ T : {T : ι → V // frequencyRank T = i}, (fourierCoeff B F T.1) ^ 2 := by
          apply Finset.sum_congr rfl
          intro T _
          ring

end Grassmann.Pseudorandom
