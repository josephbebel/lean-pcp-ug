import Boolean.FiniteGroup.Basic
import UniqueGames.AffinePatch.Basic

/-!
# Linear part of binary quotient patches

For an affine map `x ↦ A x + b` over `F₂ = ZMod 2` this file defines its linear part `x ↦ A x`
as an `F₂`-linear map, for affine map data (`AffineMapData.linearPartF2`) and for quotient patches
(`QuotientPatch.linearPartF2`). It records that evaluation is linear part plus shift, and that
the linear part of a quotient patch is surjective because the patch is.
-/

namespace UniqueGames
section
open Boolean

noncomputable section

local instance instFactNatPrimeTwo_quotientPatchLinear : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_quotientPatchLinear : NeZero 2 :=
  ⟨by decide⟩

instance instAffineLabelSpaceModuleF2 (m : ℕ) : Module F2 (AffineLabelSpace 2 m) :=
  @Pi.Function.module (Fin m) F2 (ZMod 2)
    (inferInstance) (inferInstance) (Semiring.toModule)

instance instAffineLabelSpaceGroupF2 (m : ℕ) : AddCommGroup (AffineLabelSpace 2 m) :=
  Pi.addCommGroup

instance instF2Module : Module F2 F2 := Semiring.toModule

instance instF2AddCommGroup : AddCommGroup F2 :=
  @Ring.toAddCommGroup (ZMod 2) (ZMod.commRing 2).toRing

namespace AffineMapData

/-- The linear part of a binary affine map datum. -/
def linearPartF2 {m r : ℕ} (A : AffineMapData 2 m r) :
    AffineLabelSpace 2 m →ₗ[F2] SmallLabelSpace 2 r where
  toFun x := fun j => ∑ i : Fin m, A.lin j i * x i
  map_add' x y := by
    ext j
    simp [Pi.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' c x := by
    ext j
    calc
      ∑ i : Fin m, A.lin j i * (c * x i)
          = ∑ i : Fin m, c * (A.lin j i * x i) := by
            apply Finset.sum_congr rfl
            intro i _hi
            ring
      _ = c * ∑ i : Fin m, A.lin j i * x i := by
            rw [Finset.mul_sum]

@[simp]
theorem linearPartF2_apply {m r : ℕ}
    (A : AffineMapData 2 m r) (x : AffineLabelSpace 2 m) (j : Fin r) :
    A.linearPartF2 x j = ∑ i : Fin m, A.lin j i * x i := rfl

theorem eval_eq_linearPartF2_add_shift {m r : ℕ}
    (A : AffineMapData 2 m r) (x : AffineLabelSpace 2 m) :
    A.eval x = A.linearPartF2 x + A.shift := by
  ext j
  rfl

theorem linearPartF2_eq_sub_shift_iff_eval_eq {m r : ℕ}
    (A : AffineMapData 2 m r) (x : AffineLabelSpace 2 m)
    (a : SmallLabelSpace 2 r) :
    A.linearPartF2 x = a - A.shift ↔ A.eval x = a := by
  constructor
  · intro h
    ext j
    have hj := congr_fun h j
    simp only [Pi.sub_apply] at hj
    rw [eval_eq_linearPartF2_add_shift]
    simp [hj]
  · intro h
    ext j
    have hj := congr_fun h j
    rw [eval_eq_linearPartF2_add_shift] at hj
    simp only [Pi.add_apply] at hj
    simp only [Pi.sub_apply]
    rw [← hj]
    simp

theorem eval_eq_iff_linearPartF2_eq_sub_shift {m r : ℕ}
    (A : AffineMapData 2 m r) (x : AffineLabelSpace 2 m)
    (a : SmallLabelSpace 2 r) :
    A.eval x = a ↔ A.linearPartF2 x = a - A.shift := by
  rw [← linearPartF2_eq_sub_shift_iff_eval_eq]

end AffineMapData

namespace QuotientPatch

/-- The linear part of a binary quotient patch. -/
def linearPartF2 {m r : ℕ} (P : QuotientPatch 2 m r) :
    AffineLabelSpace 2 m →ₗ[F2] SmallLabelSpace 2 r :=
  P.data.linearPartF2

@[simp]
theorem linearPartF2_apply {m r : ℕ}
    (P : QuotientPatch 2 m r) (x : AffineLabelSpace 2 m) (j : Fin r) :
    P.linearPartF2 x j = ∑ i : Fin m, P.data.lin j i * x i := rfl

theorem eval_eq_linearPartF2_add_shift {m r : ℕ}
    (P : QuotientPatch 2 m r) (x : AffineLabelSpace 2 m) :
    P.eval x = P.linearPartF2 x + P.data.shift :=
  P.data.eval_eq_linearPartF2_add_shift x

theorem eval_eq_iff_linearPartF2_eq_sub_shift {m r : ℕ}
    (P : QuotientPatch 2 m r) (x : AffineLabelSpace 2 m)
    (a : SmallLabelSpace 2 r) :
    P.eval x = a ↔ P.linearPartF2 x = a - P.data.shift :=
  P.data.eval_eq_iff_linearPartF2_eq_sub_shift x a

/-- The linear part of a binary quotient patch is surjective, since the patch itself is
surjective. -/
theorem linearPartF2_surjective {m r : ℕ}
    (P : QuotientPatch 2 m r) :
    Function.Surjective P.linearPartF2 := by
  intro y
  rcases P.surj (y + P.data.shift) with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  have hxlin :
      P.linearPartF2 x = (y + P.data.shift) - P.data.shift := by
    exact (P.data.eval_eq_iff_linearPartF2_eq_sub_shift x (y + P.data.shift)).1 hx
  ext j
  have hj := congr_fun hxlin j
  simp only [Pi.sub_apply, Pi.add_apply] at hj ⊢
  rw [hj]
  simp

end QuotientPatch

end

end
end UniqueGames
