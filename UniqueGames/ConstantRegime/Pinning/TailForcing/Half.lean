import UniqueGames.ConstantRegime.Pinning.TailForcing.Interface
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# ConstantRegime: "more than half implies all" lemmas for submodule preimages

Over `F2`, any proper submodule has size at most half of the ambient space. This file packages
the standard bootstrapping step used in the constant-regime pinning arguments:

If a linear map `f : V →ₗ[F2] W` lands in a submodule `T ≤ W` on *more than half* of inputs, then
in fact `f` lands in `T` on *all* inputs (equivalently, `range f ≤ T`).

This is proved by passing to the quotient `W ⧸ T` and using the kernel size bound.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section

variable {V W : Type*}
variable [AddCommGroup V] [Fintype V] [Module F2 V]
variable [AddCommGroup W] [Module F2 W]

/-- The subtype of inputs where `f v ∈ T`. -/
def preimageSubmodule (f : V →ₗ[F2] W) (T : Submodule F2 W) :=
  { v : V // f v ∈ T }

noncomputable def preimageSubmodule_equiv_ker_mkQ_comp (f : V →ₗ[F2] W) (T : Submodule F2 W) :
    preimageSubmodule (V := V) (W := W) f T
      ≃
    LinearMap.ker (T.mkQ.comp f) := by
  classical
  refine
    { toFun := fun v => ?_
      invFun := fun v => ?_
      left_inv := ?_
      right_inv := ?_ }
  · refine ⟨v.1, ?_⟩
    -- `f v ∈ T` implies `T.mkQ (f v) = 0` since `ker(T.mkQ) = T`.
    have hvker : f v.1 ∈ (T.mkQ).ker := by
      simpa [Submodule.ker_mkQ T] using v.2
    have : T.mkQ (f v.1) = 0 := (LinearMap.mem_ker).1 hvker
    -- Avoid `simp` rewriting quotient equalities into membership.
    change (T.mkQ.comp f) v.1 = 0
    change T.mkQ (f v.1) = 0
    exact this
  · refine ⟨v.1, ?_⟩
    -- `((mkQ T) ∘ f) v = 0` implies `f v ∈ T`.
    have hv0 : (T.mkQ.comp f) v.1 = 0 := v.2
    -- Reinterpret the kernel condition as `T.mkQ (f v) = 0`.
    change T.mkQ (f v.1) = 0 at hv0
    have : (T.mkQ) (f v.1) = 0 := hv0
    have hvker : f v.1 ∈ (T.mkQ).ker := (LinearMap.mem_ker).2 this
    simpa [Submodule.ker_mkQ T] using hvker
  · intro v
    apply Subtype.ext
    rfl
  · intro v
    apply Subtype.ext
    rfl

lemma card_preimageSubmodule_eq_card_ker_mkQ_comp (f : V →ₗ[F2] W) (T : Submodule F2 W) :
    Nat.card (preimageSubmodule (V := V) (W := W) f T)
      =
    Nat.card (LinearMap.ker (T.mkQ.comp f)) := by
  classical
  simpa using Nat.card_congr (preimageSubmodule_equiv_ker_mkQ_comp (V := V) (W := W) f T)

theorem range_le_of_card_lt_two_mul_card_preimageSubmodule
    (f : V →ₗ[F2] W) (T : Submodule F2 W)
    (h : Nat.card V < 2 * Nat.card (preimageSubmodule (V := V) (W := W) f T)) :
    LinearMap.range f ≤ T := by
  classical
  -- Apply the `> half` kernel lemma to `mkQ T ∘ f`.
  have hker :
      Nat.card V < 2 * Nat.card (LinearMap.ker (T.mkQ.comp f)) := by
    -- rewrite the preimage card into a kernel card
    simpa [card_preimageSubmodule_eq_card_ker_mkQ_comp (V := V) (W := W) (f := f) (T := T)] using h
  have hzero :
      (T.mkQ.comp f) = 0 :=
    linearMap_eq_zero_of_card_lt_two_mul_card_ker (V := V) (W := W ⧸ T) (T.mkQ.comp f) hker
  -- If the quotient-map composition is zero, then `f v ∈ T` for all `v`.
  intro w hw
  rcases hw with ⟨v, rfl⟩
  have hv0 : (T.mkQ.comp f) v = 0 := by
    have := congrArg (fun g => g v) hzero
    exact this
  -- Reinterpret as `T.mkQ (f v) = 0`.
  change T.mkQ (f v) = 0 at hv0
  have : (T.mkQ) (f v) = 0 := hv0
  have hvker : f v ∈ (T.mkQ).ker := (LinearMap.mem_ker).2 this
  simpa [Submodule.ker_mkQ T] using hvker

end

end

end UniqueGames.ConstantRegime
