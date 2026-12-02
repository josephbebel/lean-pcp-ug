import UniqueGames.ConstantRegime.CompressedQary.ShortCodeGrassmann.Atlas

/-!
# UniqueGames.ConstantRegime.CompressedQary.Johnson.Patch

Johnson local-view patches for the compressed shortcode verifier route.

A Johnson patch is an ordered injective `K`-tuple of query points.  It plugs into the existing
`ShortCodeGrassmannAtlas` adapter without committing yet to the full payload sampler.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- An ordered injective `K`-tuple of points in `X`. -/
structure JohnsonPatch (X : Type) (K : ℕ) where
  point : Fin K → X
  inj : Function.Injective point

namespace JohnsonPatch

variable {X : Type} {K : ℕ}

@[ext]
theorem ext
    {A B : JohnsonPatch X K}
    (h : A.point = B.point) :
    A = B := by
  cases A
  cases B
  simp at h
  subst h
  rfl

instance instFintype
    [Fintype X] :
    Fintype (JohnsonPatch X K) := by
  classical
  let e : {f : Fin K → X // Function.Injective f} ≃ JohnsonPatch X K := {
    toFun f := ⟨f.1, f.2⟩
    invFun A := ⟨A.point, A.inj⟩
    left_inv f := by
      cases f
      rfl
    right_inv A := by
      cases A
      rfl
  }
  exact Fintype.ofEquiv {f : Fin K → X // Function.Injective f} e

@[simp]
theorem mk_point
    (f : Fin K → X) (hf : Function.Injective f) :
    (JohnsonPatch.mk f hf).point = f := rfl

theorem point_injective
    (A : JohnsonPatch X K) :
    Function.Injective A.point :=
  A.inj

/-- The Johnson patch atlas on a query domain `X`. -/
def atlas
    (X : Type) [Fintype X] (K : ℕ) :
    ShortCodeGrassmannAtlas X K where
  Patch := JohnsonPatch X K
  fintypePatch := inferInstance
  point := JohnsonPatch.point

@[simp]
theorem atlas_point
    [Fintype X] (A : (atlas X K).Patch) (i : Fin K) :
    (atlas X K).point A i = A.point i := rfl

end JohnsonPatch

end

end UniqueGames.ConstantRegime
