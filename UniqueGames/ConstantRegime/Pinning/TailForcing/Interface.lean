import UniqueGames.Walk.CollisionBias
import UniqueGames.Walk.Mixed
import UniqueGames.Walk.DictatorSubspaces
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Module.Submodule.Ker

/-!
# ConstantRegime: conditional tail forcing interface

This file defines tail-forcing assumptions supplied to the near-1 pinning reductions.

The assumptions are:

* `pureBias dims s` is the bias of a tail frequency `s : Tensor dims` against the distribution
  `distRankOne` (uniform on pure tensors), using the dot-product pairing.
* A forcing hypothesis supplies a submodule `T ≤ Tensor dims` and a threshold `ε0` such that
  `pureBias dims s ≥ 1 - ε0 → s ∈ T`.

Separately, we prove a basic finite-vector-space pigeonhole lemma over `F2`: any proper submodule
has size at most half of the ambient space. This is used in the "more than half implies all"
bootstrap steps in the constant-regime chain.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

/-! ## Dot-product pairing on `Tensor dims` -/

section Pairing

variable (dims : List ℕ)

-- The dot-product pairing on the function space `Idx dims → F2`.
noncomputable def tensorPairingDims :
    @Pairing (G := Tensor dims)
      (UniqueGames.instAddCommGroupTensor (dims := dims))
      (UniqueGames.instModuleTensor (dims := dims)) := by
  classical
  dsimp [Pairing, Tensor]
  exact dotPairing (ι := Idx dims)

@[simp] lemma tensorPairingDims_apply (x y : Tensor dims) :
    tensorPairingDims dims x y = ∑ i : Idx dims, x i * y i := by
  classical
  dsimp [tensorPairingDims, Pairing, Tensor, dotPairing, dot]
  rfl

end Pairing

/-! ## Bias against pure tensors and the forcing interface -/

section Forcing

variable (dims : List ℕ)

noncomputable abbrev pureBias (s : Tensor dims) : ℝ :=
  @cayleyEigenvalue (G := Tensor dims)
    (UniqueGames.instAddCommGroupTensor (dims := dims))
    (UniqueGames.instFintypeTensor (dims := dims))
    (UniqueGames.instModuleTensor (dims := dims))
    (tensorPairingDims dims) (distRankOne (dims := dims)) s

structure TailForcingParams (dims : List ℕ) where
  ε0 : ℝ
  T : Submodule F2 (Tensor dims)
  hε0 : 0 < ε0
  mem_of_high_bias :
    ∀ s : Tensor dims, pureBias dims s ≥ 1 - ε0 → s ∈ T

end Forcing

/-! ## Proper submodules have size at most half -/

section Half

variable {V : Type*} [AddCommGroup V] [Fintype V] [Module F2 V]

lemma two_mul_card_le_of_ne_top (S : Submodule F2 V) (hS : S ≠ ⊤) :
    2 * Nat.card (↥S) ≤ Nat.card V := by
  classical
  -- Work with the underlying additive subgroup.
  let H : AddSubgroup V := S.toAddSubgroup
  have hne1 : H.index ≠ 1 := by
    intro h1
    have htop : H = ⊤ := (AddSubgroup.index_eq_one).1 h1
    have : S = ⊤ := (Submodule.toAddSubgroup_eq_top).1 (by simpa [H] using htop)
    exact hS this
  have : Finite (V ⧸ H) := by infer_instance
  have hne0 : H.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite (H := H)
  have hone_lt : 1 < H.index :=
    Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hne0, hne1⟩
  have htwo_le : 2 ≤ H.index := (Nat.succ_le_iff).2 hone_lt
  -- Multiply `2 ≤ index` by `|H|`, then use `index_mul_card`.
  have hmul : 2 * Nat.card (↥H) ≤ H.index * Nat.card (↥H) :=
    Nat.mul_le_mul_right (Nat.card (↥H)) htwo_le
  -- `H.index * |H| = |V|`.
  simpa [H, Nat.mul_assoc] using hmul.trans_eq (H.index_mul_card (G := V))

lemma eq_top_of_card_lt_two_mul_card (S : Submodule F2 V) (h : Nat.card V < 2 * Nat.card (↥S)) :
    S = ⊤ := by
  classical
  by_contra hS
  have hle := two_mul_card_le_of_ne_top (V := V) S (by simpa using hS)
  exact (not_lt_of_ge hle) (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h)

lemma linearMap_eq_zero_of_card_lt_two_mul_card_ker {W : Type*} [AddCommGroup W] [Module F2 W]
    (f : V →ₗ[F2] W) (h : Nat.card V < 2 * Nat.card (↥(LinearMap.ker f))) :
    f = 0 := by
  classical
  have hker : LinearMap.ker f = ⊤ := eq_top_of_card_lt_two_mul_card (V := V) (S := LinearMap.ker f) h
  exact (LinearMap.ker_eq_top).1 hker

end Half

end

end UniqueGames.ConstantRegime
