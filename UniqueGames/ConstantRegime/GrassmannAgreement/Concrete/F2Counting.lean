import Boolean.FiniteGroup.Basic
import UniqueGames.GrassmannAgreement.Concrete.FiniteFunctionals
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Binary Grassmann counting facts

This file instantiates the first concrete counting inputs for the binary
Grassmann core.  The main point is the exact binary hyperplane count
`|{S ≤ W : dim S = k - 1}| = 2^k - 1`, proved through the standard projective-dual
identification.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators LinearAlgebra.Projectivization

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

local instance instFactNatPrimeTwo_counting : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance instNeZeroTwo_counting : NeZero 2 := ⟨by decide⟩

section Projectivization

variable (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

/-- One-dimensional Grassmann subspaces are projective points. -/
noncomputable def projectivizationEquivGrassmannSubspaceOne :
    ℙ 𝔽 V ≃ GrassmannSubspace 𝔽 V 1 where
  toFun p := ⟨p.submodule, p.finrank_submodule⟩
  invFun S := Projectivization.mk'' (S : Submodule 𝔽 V) S.finrank_eq
  left_inv p := by
    exact Projectivization.mk''_submodule p
  right_inv S := by
    apply GrassmannSubspace.ext
    simp

end Projectivization

section BinaryLineCount

/-- Binary one-dimensional Grassmannians have `2^k - 1` points. -/
theorem grassmann_line_count_F2
    (V : Type*) [AddCommGroup V] [Module F2 V]
    [Fintype (GrassmannSubspace F2 V 1)]
    {k : ℕ} (hfinrank : Module.finrank F2 V = k) :
    Fintype.card (GrassmannSubspace F2 V 1) = 2 ^ k - 1 := by
  classical
  let : Fintype (ℙ F2 V) :=
    Fintype.ofEquiv (GrassmannSubspace F2 V 1)
      (projectivizationEquivGrassmannSubspaceOne F2 V).symm
  calc
    Fintype.card (GrassmannSubspace F2 V 1)
        = Fintype.card (ℙ F2 V) := by
          exact Fintype.card_congr (projectivizationEquivGrassmannSubspaceOne F2 V).symm
    _ = Nat.card (ℙ F2 V) := by
          rw [Fintype.card_eq_nat_card]
    _ = ∑ i ∈ Finset.range k, Nat.card F2 ^ i := by
          exact Projectivization.card_of_finrank F2 V hfinrank
    _ = 2 ^ k - 1 := by
          rw [show Nat.card F2 = 2 by simp [F2]]
          rw [Nat.geomSum_eq (by norm_num : 2 ≤ 2) k]
          simp

end BinaryLineCount

section FaceSubtype

variable (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

/--
Faces under a fixed Grassmann subspace are the same as Grassmann subspaces of the subtype
carrier.  This removes the ambient containment proof from later counting arguments.
-/
noncomputable def grassmannFaceUnderEquivSubtype {r k : ℕ}
    (W : GrassmannSubspace 𝔽 V k) :
    GrassmannFaceUnder 𝔽 V (r := r) W ≃
      GrassmannSubspace 𝔽 (W : Submodule 𝔽 V) r where
  toFun S :=
    { carrier := Submodule.comap (Submodule.subtype (W : Submodule 𝔽 V)) (S.1 : Submodule 𝔽 V)
      finrank_eq := by
        exact (Submodule.comapSubtypeEquivOfLe S.2).finrank_eq.trans S.1.finrank_eq }
  invFun S :=
    ⟨
      { carrier := Submodule.map (Submodule.subtype (W : Submodule 𝔽 V)) (S : Submodule 𝔽 (W : Submodule 𝔽 V))
        finrank_eq := by
          rw [Submodule.finrank_map_subtype_eq, S.finrank_eq] },
      by
        intro x hx
        rcases hx with ⟨y, _hy, rfl⟩
        exact y.2
    ⟩
  left_inv S := by
    apply Subtype.ext
    apply GrassmannSubspace.ext
    change
      Submodule.map (Submodule.subtype (W : Submodule 𝔽 V))
        (Submodule.comap (Submodule.subtype (W : Submodule 𝔽 V)) (S.1 : Submodule 𝔽 V)) =
        (S.1 : Submodule 𝔽 V)
    rw [Submodule.map_comap_subtype, inf_of_le_right S.2]
  right_inv S := by
    apply GrassmannSubspace.ext
    exact Submodule.comap_map_eq_of_injective
      (show Function.Injective (Submodule.subtype (W : Submodule 𝔽 V)) from Subtype.val_injective)
      (S : Submodule 𝔽 (W : Submodule 𝔽 V))

end FaceSubtype

section DualHyperplanes

variable (𝔽 X : Type*) [Field 𝔽] [AddCommGroup X] [Module 𝔽 X]

/--
Codimension-one subspaces of a finite-dimensional space are lines in the dual, via
annihilators.
-/
noncomputable def codimOneSubspaceEquivDualLine
    [FiniteDimensional 𝔽 X] {k : ℕ}
    (hX : Module.finrank 𝔽 X = k) (hk : 1 ≤ k) :
    GrassmannSubspace 𝔽 X (k - 1) ≃
      GrassmannSubspace 𝔽 (Module.Dual 𝔽 X) 1 where
  toFun S :=
    { carrier := (S : Submodule 𝔽 X).dualAnnihilator
      finrank_eq := by
        have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq (S : Submodule 𝔽 X)
        rw [S.finrank_eq, hX] at hsum
        omega }
  invFun L :=
    { carrier := (L : Submodule 𝔽 (Module.Dual 𝔽 X)).dualCoannihilator
      finrank_eq := by
        have hsum := Subspace.finrank_add_finrank_dualCoannihilator_eq
          (L : Submodule 𝔽 (Module.Dual 𝔽 X))
        rw [L.finrank_eq, hX] at hsum
        omega }
  left_inv S := by
    apply GrassmannSubspace.ext
    exact Subspace.dualAnnihilator_dualCoannihilator_eq
  right_inv L := by
    apply GrassmannSubspace.ext
    exact Subspace.dualCoannihilator_dualAnnihilator_eq

end DualHyperplanes

section BinaryHyperplaneCount

/-- Hyperplanes under a binary `k`-subspace are dual projective points, hence `2^k - 1`. -/
noncomputable def grassmannHyperplaneFaceEquivDualLine_F2
    (V : Type*) [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 1 ≤ k) (W : GrassmannSubspace F2 V k) :
    GrassmannFaceUnder F2 V (r := k - 1) W ≃
      GrassmannSubspace F2 (Module.Dual F2 (W : Submodule F2 V)) 1 := by
  have : FiniteDimensional F2 (W : Submodule F2 V) :=
    FiniteDimensional.of_finrank_pos (by
      rw [W.finrank_eq]
      exact hk)
  exact (grassmannFaceUnderEquivSubtype F2 V W).trans
    (codimOneSubspaceEquivDualLine F2 (W : Submodule F2 V) W.finrank_eq hk)

/-- A positive-dimensional binary subspace has at least one hyperplane. -/
theorem grassmannFaceUnder_hyperplane_nonempty_F2
    (V : Type*) [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 1 ≤ k) (W : GrassmannSubspace F2 V k) :
    Nonempty (GrassmannFaceUnder F2 V (r := k - 1) W) := by
  have : FiniteDimensional F2 (W : Submodule F2 V) :=
    FiniteDimensional.of_finrank_pos (by
      rw [W.finrank_eq]
      exact hk)
  have hdual_pos :
      0 < Module.finrank F2 (Module.Dual F2 (W : Submodule F2 V)) := by
    have h := Subspace.dual_finrank_eq (K := F2) (V := (W : Submodule F2 V))
    rw [h, W.finrank_eq]
    exact hk
  have : Nontrivial (Module.Dual F2 (W : Submodule F2 V)) :=
    Module.nontrivial_of_finrank_pos hdual_pos
  rcases (inferInstance : Nonempty (ℙ F2 (Module.Dual F2 (W : Submodule F2 V)))) with
    ⟨p⟩
  let L : GrassmannSubspace F2 (Module.Dual F2 (W : Submodule F2 V)) 1 :=
    projectivizationEquivGrassmannSubspaceOne F2 (Module.Dual F2 (W : Submodule F2 V)) p
  exact ⟨(grassmannHyperplaneFaceEquivDualLine_F2 V hk W).symm L⟩

/-- The concrete binary hyperplane count needed for the diagonal part of `hdecomp`. -/
theorem grassmann_hyperplane_count_F2
    (V : Type*) [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 1 ≤ k) (W : GrassmannSubspace F2 V k)
    [Fintype (GrassmannFaceUnder F2 V (r := k - 1) W)] :
    Fintype.card (GrassmannFaceUnder F2 V (r := k - 1) W) = 2 ^ k - 1 := by
  classical
  let e := grassmannHyperplaneFaceEquivDualLine_F2 V hk W
  let : Fintype (GrassmannSubspace F2 (Module.Dual F2 (W : Submodule F2 V)) 1) :=
    Fintype.ofEquiv _ e
  have hdual :
      Module.finrank F2 (Module.Dual F2 (W : Submodule F2 V)) = k := by
    have h := Subspace.dual_finrank_eq (K := F2) (V := (W : Submodule F2 V))
    rw [h, W.finrank_eq]
  calc
    Fintype.card (GrassmannFaceUnder F2 V (r := k - 1) W)
        = Fintype.card (GrassmannSubspace F2 (Module.Dual F2 (W : Submodule F2 V)) 1) := by
          exact Fintype.card_congr e
    _ = 2 ^ k - 1 := grassmann_line_count_F2
          (Module.Dual F2 (W : Submodule F2 V)) hdual

/-- Paper-shaped diagonal mass after the concrete binary hyperplane count. -/
theorem grassmann_diagonal_mass_F2
    (V : Type*) [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 1 ≤ k) (W : GrassmannSubspace F2 V k)
    [Fintype (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [DecidableEq (GrassmannFaceUnder F2 V (r := k - 1) W)] :
    Probability.avg (fun S : GrassmannFaceUnder F2 V (r := k - 1) W =>
      Probability.avg (fun T : GrassmannFaceUnder F2 V (r := k - 1) W =>
        if S = T then (1 : ℝ) else 0)) =
      1 / ((2 : ℝ) ^ k - 1) :=
  haveI : Nonempty (GrassmannFaceUnder F2 V (r := k - 1) W) :=
    grassmannFaceUnder_hyperplane_nonempty_F2 V hk W
  grassmann_diagonal_mass_F2_of_hyperplane_count V W
    (grassmann_hyperplane_count_F2 V hk W)

end BinaryHyperplaneCount

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
