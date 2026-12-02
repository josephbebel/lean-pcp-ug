import Boolean.FiniteGroup.BilinearBias
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.Fintype.Card

/-!
# ConstantRegime: bilinear bias via kernel/range cardinalities

This file derives from `Boolean.bilinBias_eq_card_ker_div` the formula
in terms of the cardinality of the range:

`𝔼_{u,v}[(-1)^{β(u,v)}] = 1 / card(range(β))`.

This avoids `FiniteDimensional` / `finrank` for `F2 = ZMod 2`, which can lead to
instance-coherence issues in this repo when `ZMod 2` is treated as a field.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section

section CardKernelRange

variable {U W : Type*}
variable [AddCommGroup U] [Module F2 U] [Fintype U]
variable [AddCommGroup W] [Module F2 W]

lemma card_ker_mul_card_range (f : U →ₗ[F2] W) :
    Nat.card (LinearMap.ker f) * Nat.card (LinearMap.range f) = Nat.card U := by
  classical
  let g : U →+ W := f.toAddMonoidHom
  have h₁ : Nat.card g.ker * g.ker.index = Nat.card U := g.ker.card_mul_index
  have h₂ : g.ker.index = Nat.card g.range :=
    AddSubgroup.index_ker (f := g)
  have hNat : Nat.card g.ker * Nat.card g.range = Nat.card U := by
    -- Replace `g.ker.index` by `Nat.card g.range`.
    simpa [h₂] using h₁

  have hker : (LinearMap.ker f).toAddSubgroup = g.ker := by
    simpa [g] using (LinearMap.ker_toAddSubgroup (f := f))
  have hrange : (LinearMap.range f).toAddSubgroup = g.range := by
    simpa [g] using (LinearMap.range_toAddSubgroup (f := f))
  -- The underlying carrier sets are definitionally the same, so `Nat.card` matches.
  rw [← hker, ← hrange] at hNat
  exact hNat

end CardKernelRange

variable {U V : Type*}
variable [AddCommGroup U] [Module F2 U] [Fintype U]
variable [AddCommGroup V] [Module F2 V] [Fintype V]

theorem bilinBias_eq_inv_card_range (β : U →ₗ[F2] V →ₗ[F2] F2)
    [DecidablePred (fun u : U => β u = 0)] :
    bilinBias (U := U) (V := V) β
      =
    (1 : ℝ) / (Nat.card (LinearMap.range β) : ℝ) := by
  classical
  -- We introduce `Fintype` instances locally (the statement only mentions `Nat.card`).
  let : Fintype ↥(LinearMap.ker β) := Fintype.ofFinite _

  have hbias :
      bilinBias (U := U) (V := V) β
        =
      (Fintype.card ↥(LinearMap.ker β) : ℝ) / (Fintype.card U : ℝ) :=
    bilinBias_eq_card_ker_div (U := U) (V := V) β

  have hcardNat : Nat.card (LinearMap.ker β) * Nat.card (LinearMap.range β) = Nat.card U :=
    card_ker_mul_card_range (U := U) (W := V →ₗ[F2] F2) β
  have hcard :
      (Fintype.card U : ℝ)
        =
      (Fintype.card ↥(LinearMap.ker β) : ℝ) * (Nat.card (LinearMap.range β) : ℝ) := by
    have hcardReal :
        (Nat.card (LinearMap.ker β) : ℝ) * (Nat.card (LinearMap.range β) : ℝ) = (Nat.card U : ℝ) := by
      exact_mod_cast hcardNat
    -- Rewrite `Nat.card` to `Fintype.card` where we have `Fintype` instances.
    -- (We only set up `Fintype` on the kernel; the range stays as `Nat.card`.)
    have hcardReal' :
        (Fintype.card ↥(LinearMap.ker β) : ℝ) * (Nat.card (LinearMap.range β) : ℝ) =
          (Fintype.card U : ℝ) := by
      simpa [Nat.card_eq_fintype_card, mul_comm, mul_left_comm, mul_assoc] using hcardReal
    simpa [mul_comm, mul_left_comm, mul_assoc] using hcardReal'.symm

  have hker0 : (Fintype.card ↥(LinearMap.ker β) : ℝ) ≠ 0 := by
    have : (Fintype.card ↥(LinearMap.ker β)) ≠ 0 := by
      have : Nonempty ↥(LinearMap.ker β) := ⟨⟨0, by simp⟩⟩
      exact Fintype.card_ne_zero
    exact_mod_cast this

  calc
    bilinBias (U := U) (V := V) β
        =
      (Fintype.card ↥(LinearMap.ker β) : ℝ) / (Fintype.card U : ℝ) := by
        simp [hbias]
    _ =
      (Fintype.card ↥(LinearMap.ker β) : ℝ) /
        ((Fintype.card ↥(LinearMap.ker β) : ℝ) * (Nat.card (LinearMap.range β) : ℝ)) := by
        simp [hcard]
    _ =
      (1 : ℝ) / (Nat.card (LinearMap.range β) : ℝ) := by
        -- Avoid unfolding `LinearMap.ker`/`LinearMap.range` into subtypes during `simp`.
        set a : ℝ := (Fintype.card ↥(LinearMap.ker β) : ℝ)
        set b : ℝ := (Nat.card (LinearMap.range β) : ℝ)
        have ha : a ≠ 0 := by
          simpa [a] using hker0
        -- `a / (a*b) = (a/a)/b = 1/b`.
        calc
          a / (a * b) = a / a / b := by
            simp only [div_mul_eq_div_div]
          _ = (1 : ℝ) / b := by
            simp only [ne_eq, ha, not_false_eq_true, div_self, one_div]
          _ = (1 : ℝ) / (Nat.card (LinearMap.range β) : ℝ) := by
            simp only [LinearMap.mem_range, one_div, b]

/-!
## Cardinality formulation

The bias is expressed as the reciprocal of `Nat.card (LinearMap.range β)`.
This formulation uses the existing `CommRing` scalar structure on `F2 = ZMod 2`.
Writing the result as `2^{-rank}` additionally requires a compatible field
instance and the finite-dimensional cardinality formula.
-/

end

end

end UniqueGames.ConstantRegime
