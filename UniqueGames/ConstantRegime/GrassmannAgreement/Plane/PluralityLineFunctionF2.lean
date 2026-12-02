import UniqueGames.ConstantRegime.GrassmannAgreement.Concrete.F2Counting

/-!
# Plurality line function over `F₂`

This file implements the concrete function used by the planar BLR endpoint: a line functional
family on one-dimensional subspaces gives a global function by evaluating the corresponding line
functional on each nonzero vector and sending zero to zero.
-/

namespace UniqueGames.ConstantRegime

open scoped LinearAlgebra.Projectivization

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section PluralityLineFunction

variable (V : Type*) [AddCommGroup V] [Module F2 V]

local instance instFactNatPrimeTwo_pluralityLineFunction : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_pluralityLineFunction : NeZero 2 :=
  ⟨by decide⟩

/-- The one-dimensional Grassmann subspace spanned by a nonzero vector. -/
noncomputable def grassmannLineOfNonzero (x : V) (hx : x ≠ 0) :
    GrassmannSubspace F2 V 1 :=
  projectivizationEquivGrassmannSubspaceOne F2 V (Projectivization.mk F2 x hx)

/-- The nonzero vector used to define a line belongs to that line. -/
theorem mem_grassmannLineOfNonzero (x : V) (hx : x ≠ 0) :
    x ∈ (grassmannLineOfNonzero V x hx : Submodule F2 V) := by
  change x ∈ (Projectivization.mk F2 x hx).submodule
  rw [Projectivization.submodule_mk]
  exact Submodule.mem_span_singleton_self x

/-- If a nonzero vector lies in a Grassmann patch, then its span line is a face under the patch. -/
theorem grassmannLineOfNonzero_le_of_mem {k : ℕ}
    (W : GrassmannSubspace F2 V k) {x : V} (hx : x ≠ 0)
    (hxW : x ∈ (W : Submodule F2 V)) :
    GrassmannContains F2 V (grassmannLineOfNonzero V x hx) W := by
  change (grassmannLineOfNonzero V x hx : Submodule F2 V) ≤ (W : Submodule F2 V)
  change (Projectivization.mk F2 x hx).submodule ≤ (W : Submodule F2 V)
  rw [Projectivization.submodule_mk]
  exact Submodule.span_le.mpr (by
    intro y hy
    simp only [Set.mem_singleton_iff] at hy
    rw [hy]
    exact hxW)

/-- The line spanned by a nonzero vector, as a face under a patch containing the vector. -/
noncomputable def grassmannLineFaceOfNonzeroMem {k : ℕ}
    (W : GrassmannSubspace F2 V k) (x : V) (hx : x ≠ 0)
    (hxW : x ∈ (W : Submodule F2 V)) :
    GrassmannFaceUnder F2 V (r := 1) W :=
  ⟨grassmannLineOfNonzero V x hx, grassmannLineOfNonzero_le_of_mem V W hx hxW⟩

/--
Global function induced by a line-functional family: zero maps to zero, and a nonzero vector is
evaluated by the functional on its span line.
-/
noncomputable def pluralityLineFunction
    (g : ∀ L : GrassmannSubspace F2 V 1, GrassmannFunctional F2 V L) :
    V → F2 := by
  classical
  exact fun x =>
    if hx : x = 0 then 0
    else
      g (grassmannLineOfNonzero V x hx) ⟨x, mem_grassmannLineOfNonzero V x hx⟩

@[simp]
theorem pluralityLineFunction_zero
    (g : ∀ L : GrassmannSubspace F2 V 1, GrassmannFunctional F2 V L) :
    pluralityLineFunction V g 0 = 0 := by
  classical
  simp [pluralityLineFunction]

theorem pluralityLineFunction_apply_of_ne
    (g : ∀ L : GrassmannSubspace F2 V 1, GrassmannFunctional F2 V L)
    {x : V} (hx : x ≠ 0) :
    pluralityLineFunction V g x =
      g (grassmannLineOfNonzero V x hx) ⟨x, mem_grassmannLineOfNonzero V x hx⟩ := by
  classical
  simp [pluralityLineFunction, hx]

/--
A good line incidence says the plurality line function agrees with the patch functional at that
nonzero vector.
-/
theorem pluralityLineFunction_eq_patch_eval_of_good_face {k : ℕ}
    (g : ∀ L : GrassmannSubspace F2 V 1, GrassmannFunctional F2 V L)
    (f : ∀ W : GrassmannSubspace F2 V k, GrassmannFunctional F2 V W)
    (W : GrassmannSubspace F2 V k) {x : V} (hx : x ≠ 0)
    (hxW : x ∈ (W : Submodule F2 V))
    (hgood :
      grassmannGoodFace F2 V (r := 1) (k := k) f g W
        (grassmannLineFaceOfNonzeroMem V W x hx hxW)) :
    pluralityLineFunction V g x = f W ⟨x, hxW⟩ := by
  classical
  rw [pluralityLineFunction_apply_of_ne V g hx]
  have hcongr := LinearMap.congr_fun hgood
    ⟨x, mem_grassmannLineOfNonzero V x hx⟩
  exact hcongr

end PluralityLineFunction

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
