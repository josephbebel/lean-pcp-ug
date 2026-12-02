import UniqueGames.GrassmannAgreement.Concrete.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.LinearAlgebra.StdBasis

/-!
# Finite Grassmann geometry over coordinate spaces

This file provides the `Fintype` instances for Grassmannians of a finite vector space and for the
fibers `GrassmannPatchOver` and `GrassmannFaceUnder`, the coordinate subspaces of `F_q^m`
(so every Grassmannian of dimension `k ≤ m` is nonempty), and the diagonal mass of two
independent uniform faces of a patch: `1 / #faces`, which is `1 / (2^k − 1)` for the hyperplanes
of a `k`-dimensional space over `𝔽₂`.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement

section FiniteInstances

variable (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

/-- Submodules of a finite ambient type are finite, by embedding them into finite subsets. -/
noncomputable instance instFintypeSubmoduleOfFintype [Fintype V] :
    Fintype (Submodule 𝔽 V) := by
  classical
  exact Fintype.ofInjective
    (fun S : Submodule 𝔽 V => (S : Set V))
    SetLike.coe_injective

/-- Grassmannians of a finite vector space are finite. -/
noncomputable instance instFintypeGrassmannSubspaceOfFintype [Fintype V] (k : ℕ) :
    Fintype (GrassmannSubspace 𝔽 V k) := by
  classical
  let e :
      GrassmannSubspace 𝔽 V k ≃
        {S : Submodule 𝔽 V // Module.finrank 𝔽 S = k} :=
    { toFun := fun S => ⟨S.carrier, S.finrank_eq⟩
      invFun := fun S => ⟨S.1, S.2⟩
      left_inv := by
        intro S
        cases S
        rfl
      right_inv := by
        intro S
        cases S
        rfl }
  exact Fintype.ofEquiv
    {S : Submodule 𝔽 V // Module.finrank 𝔽 S = k} e.symm

/-- Containing-patch fibers are finite as subtypes of the finite Grassmannian. -/
noncomputable instance instFintypeGrassmannPatchOverOfFintype
    {r k : ℕ} (S : GrassmannSubspace 𝔽 V r)
    [Fintype (GrassmannSubspace 𝔽 V k)] :
    Fintype (GrassmannPatchOver 𝔽 V (k := k) S) := by
  classical
  infer_instance

/-- Face-under fibers are finite as subtypes of the finite Grassmannian. -/
noncomputable instance instFintypeGrassmannFaceUnderOfFintype
    {r k : ℕ} (W : GrassmannSubspace 𝔽 V k)
    [Fintype (GrassmannSubspace 𝔽 V r)] :
    Fintype (GrassmannFaceUnder 𝔽 V (r := r) W) := by
  classical
  infer_instance

/-- A Grassmann subspace is a patch over itself. -/
theorem grassmannPatchOver_self_nonempty {k : ℕ}
    (S : GrassmannSubspace 𝔽 V k) :
    Nonempty (GrassmannPatchOver 𝔽 V (r := k) (k := k) S) :=
  ⟨⟨S, le_rfl⟩⟩

/-- A Grassmann subspace is a face under itself. -/
theorem grassmannFaceUnder_self_nonempty {k : ℕ}
    (W : GrassmannSubspace 𝔽 V k) :
    Nonempty (GrassmannFaceUnder 𝔽 V (r := k) (k := k) W) :=
  ⟨⟨W, le_rfl⟩⟩

end FiniteInstances

section CoordinateSubspaces

/-- The first `k` coordinate indices inside `Fin m`. -/
def coordinateIndexSet (m k : ℕ) (hk : k ≤ m) : Set (Fin m) :=
  Set.range (Fin.castLE hk)

theorem coordinateIndexSet_ncard (m k : ℕ) (hk : k ≤ m) :
    (coordinateIndexSet m k hk).ncard = k := by
  unfold coordinateIndexSet
  rw [Set.ncard_range_of_injective (Fin.castLE_injective hk)]
  simp

/-- The coordinate `k`-subspace of `F_q^m`, spanned by the first `k` basis vectors. -/
def qaryCoordinateGrassmannSubspace
    (q m k : ℕ) [NeZero q] [Fact (Nat.Prime q)] (hk : k ≤ m) :
    QaryGrassmannSubspace q m k where
  carrier := Pi.spanSubset (ZMod q) (coordinateIndexSet m k hk)
  finrank_eq := by
    rw [Pi.dim_spanSubset]
    exact coordinateIndexSet_ncard m k hk

/-- Coordinate-space Grassmannians are nonempty in every feasible dimension. -/
theorem qaryGrassmannSubspace_nonempty_of_le
    (q m k : ℕ) [NeZero q] [Fact (Nat.Prime q)] (hk : k ≤ m) :
    Nonempty (QaryGrassmannSubspace q m k) :=
  ⟨qaryCoordinateGrassmannSubspace q m k hk⟩

end CoordinateSubspaces

section DiagonalMass

/-- For a finite nonempty type `α`, two independent uniform elements coincide with probability
`1 / |α|`. -/
theorem avg_diagonal_indicator_eq_inv_card
    (α : Type*) [Fintype α] [Nonempty α] [DecidableEq α] :
    Probability.avg (fun x : α => Probability.avg (fun y : α =>
      if x = y then (1 : ℝ) else 0)) =
        1 / (Fintype.card α : ℝ) := by
  classical
  have hinner :
      ∀ x : α,
        Probability.avg (fun y : α => if x = y then (1 : ℝ) else 0) =
          1 / (Fintype.card α : ℝ) := by
    intro x
    rw [Probability.avg_dite_indicator (P := fun y : α => x = y)]
    have hfilter :
        ((Finset.univ : Finset α).filter (fun y : α => x = y)).card = 1 := by
      have hset :
          ((Finset.univ : Finset α).filter (fun y : α => x = y)) = {x} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hxy
          exact hxy.symm
        · intro hyx
          exact hyx.symm
      rw [hset, Finset.card_singleton]
    rw [hfilter]
    norm_num
  calc
    Probability.avg (fun x : α => Probability.avg (fun y : α =>
      if x = y then (1 : ℝ) else 0))
        =
      Probability.avg (fun _x : α => 1 / (Fintype.card α : ℝ)) := by
        apply Probability.avg_eq_of_const
        intro x
        exact hinner x
    _ = 1 / (Fintype.card α : ℝ) := avg_const _

/--
Two independent uniform `r`-faces of a patch `W` coincide with probability `1 / #faces`.
-/
theorem grassmann_faceUnder_diagonal_mass_eq_inv_card
    (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {r k : ℕ} (W : GrassmannSubspace 𝔽 V k)
    [Fintype (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [Nonempty (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [DecidableEq (GrassmannFaceUnder 𝔽 V (r := r) W)] :
    Probability.avg (fun S : GrassmannFaceUnder 𝔽 V (r := r) W =>
      Probability.avg (fun T : GrassmannFaceUnder 𝔽 V (r := r) W =>
        if S = T then (1 : ℝ) else 0)) =
      1 / (Fintype.card (GrassmannFaceUnder 𝔽 V (r := r) W) : ℝ) :=
  avg_diagonal_indicator_eq_inv_card (GrassmannFaceUnder 𝔽 V (r := r) W)

/--
Over `𝔽₂`, if `W` has `2^k − 1` faces of dimension `k − 1` (its hyperplanes), two independent
uniform such faces coincide with probability `1 / (2^k − 1)`.
-/
theorem grassmann_diagonal_mass_F2_of_hyperplane_count
    (V : Type*) [NeZero 2] [Fact (Nat.Prime 2)] [AddCommGroup V] [Module (ZMod 2) V]
    {k : ℕ} (W : GrassmannSubspace (ZMod 2) V k)
    [Fintype (GrassmannFaceUnder (ZMod 2) V (r := k - 1) W)]
    [Nonempty (GrassmannFaceUnder (ZMod 2) V (r := k - 1) W)]
    [DecidableEq (GrassmannFaceUnder (ZMod 2) V (r := k - 1) W)]
    (hcard :
      Fintype.card (GrassmannFaceUnder (ZMod 2) V (r := k - 1) W) = 2 ^ k - 1) :
    Probability.avg (fun S : GrassmannFaceUnder (ZMod 2) V (r := k - 1) W =>
      Probability.avg (fun T : GrassmannFaceUnder (ZMod 2) V (r := k - 1) W =>
        if S = T then (1 : ℝ) else 0)) =
      1 / ((2 : ℝ) ^ k - 1) := by
  rw [grassmann_faceUnder_diagonal_mass_eq_inv_card (ZMod 2) V W, hcard]
  have hpow_pos : 0 < 2 ^ k := Nat.pow_pos (by norm_num : 0 < 2)
  have hpow_ge_one : 1 ≤ 2 ^ k := Nat.succ_le_of_lt hpow_pos
  rw [Nat.cast_sub hpow_ge_one]
  norm_num

end DiagonalMass

end GrassmannAgreement

end

end
end UniqueGames
