import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Algebra.Basic

/-!
# §6.2: binary block embedding into `F^m`

The first `h` vectors of an `𝔽₂`-basis of `F` span the binary block space `H`. This file defines
the resulting map from `m` blocks of `h` bits to `F^m`, recovers each bit as a basis coordinate,
and shows that the map is injective with `2^(m h)` values. These values are the nodes `H^m` used
by the wrapped de Bruijn routing and the arithmetization.
-/

namespace PCP.BGHSV04
section

open scoped BigOperators

noncomputable section

/-- The embedding of `m` blocks of `h` bits into `F^m`: coordinate `i` is `∑_j v(i, j) • b j`, the
element of `H` spanned by the bits of block `i`. -/
def structuredBinaryBlockEmbedding
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hh : h ≤ f)
    (v : Fin (m * h) → ZMod 2) : Fin m → F :=
  fun i => ∑ j : Fin h,
    (v (finProdFinEquiv (i, j))) • b ⟨j.1, Nat.lt_of_lt_of_le j.2 hh⟩

theorem repr_structuredBinaryBlockEmbedding_apply
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hh : h ≤ f)
    (v : Fin (m * h) → ZMod 2) (i : Fin m) (j : Fin h) :
    b.repr (structuredBinaryBlockEmbedding b hh v i)
        ⟨j.1, Nat.lt_of_lt_of_le j.2 hh⟩ = v (finProdFinEquiv (i, j)) := by
  classical
  simp only [structuredBinaryBlockEmbedding, map_sum, map_smul,
    Module.Basis.repr_self, Finset.sum_apply']
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' hj' hne
    simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    split_ifs with hEq
    · exfalso
      exact hne (Fin.ext (congrArg (fun x : Fin f => x.val) hEq).symm)
    · simp
  · simp

theorem structuredBinaryBlockEmbedding_injective
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hh : h ≤ f) :
    Function.Injective (structuredBinaryBlockEmbedding b hh (m := m)) := by
  intro v w hvw
  funext k
  let p : Fin m × Fin h := finProdFinEquiv.symm k
  have hi := congrFun hvw p.1
  have hrepr := congrArg b.repr hi
  have hcoord := congrArg (fun q => q ⟨p.2.1, Nat.lt_of_lt_of_le p.2.2 hh⟩) hrepr
  rw [repr_structuredBinaryBlockEmbedding_apply b hh v p.1 p.2,
    repr_structuredBinaryBlockEmbedding_apply b hh w p.1 p.2] at hcoord
  have hp : finProdFinEquiv p = k := by
    dsimp [p]
    exact finProdFinEquiv.apply_symm_apply k
  rw [← hp]
  exact hcoord

/-- The binary block embedding has exactly `2^(m h)` values. -/
theorem card_range_structuredBinaryBlockEmbedding
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hh : h ≤ f) :
    Set.ncard (Set.range (structuredBinaryBlockEmbedding (f := f) (h := h) (m := m) b hh)) =
      2 ^ (m * h) := by
  classical
  rw [Set.ncard_range_of_injective (structuredBinaryBlockEmbedding_injective b hh)]
  simp [Nat.card_eq_fintype_card]

end

end
end PCP.BGHSV04
