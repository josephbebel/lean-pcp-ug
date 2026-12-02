import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.AffineOuter
import Games.Unique.ConstraintList

/-!
# UniqueGames.ConstantRegime.CompressedQary.Quotient.PatchUG

The affine quotient-patch compressed gadget uses source and target pulled-back patches,
coordinate translation by local noise, and the quotient offset. Its table-label permutation
implements the convention `source = target + offset` at corresponding coordinates.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

section

/-- Translation by a small-query noise function. -/
def _root_.UniqueGames.SmallQuery.translateEquiv {q r : ℕ} [NeZero q]
    (η : SmallQuery q r) : Equiv.Perm (SmallQuery q r) where
  toFun g := g + η
  invFun g := g - η
  left_inv g := by
    funext x
    simp [Pi.add_apply, Pi.sub_apply]
  right_inv g := by
    funext x
    simp [Pi.add_apply, Pi.sub_apply]
open UniqueGames.SmallQuery

@[simp]
theorem _root_.UniqueGames.SmallQuery.translateEquiv_apply {q r : ℕ} [NeZero q]
    (η g : SmallQuery q r) :
    translateEquiv η g = g + η := rfl

@[simp]
theorem _root_.UniqueGames.SmallQuery.translateEquiv_symm_apply {q r : ℕ} [NeZero q]
    (η g : SmallQuery q r) :
    (translateEquiv η).symm g = g - η := rfl

end

/-- Compressed vertices are outer right vertices decorated by quotient patches. -/
abbrev QuotientPatchCompressedVertex
    {q m D : ℕ} [NeZero q] (G : AffineLongCodeOuter q m D) (r : ℕ) :=
  G.V × QuotientPatch q m r

/-- A quotient-patch compressed edge before choosing the table-label sign convention. -/
structure QuotientPatchCompressedEdge
    {q m D : ℕ} [NeZero q] (G : AffineLongCodeOuter q m D) (r : ℕ) where
  u : G.U
  kk : Fin D × Fin D
  P : QuotientPatch q m r
  noise : SmallQuery q r

namespace QuotientPatchCompressedVertex

variable {q m D r : ℕ} [NeZero q] {G : AffineLongCodeOuter q m D}

@[simp]
theorem card :
    Fintype.card (QuotientPatchCompressedVertex G r) =
      Fintype.card G.V * Fintype.card (QuotientPatch q m r) := by
  change Fintype.card (G.V × QuotientPatch q m r) =
    Fintype.card G.V * Fintype.card (QuotientPatch q m r)
  rw [Fintype.card_prod]

theorem card_le_polynomial :
    Fintype.card (QuotientPatchCompressedVertex G r) ≤
      Fintype.card G.V * (q ^ r * (q ^ m) ^ r) := by
  rw [card]
  exact Nat.mul_le_mul_left _ (QuotientPatch.card_le_polynomial q m r)

end QuotientPatchCompressedVertex

namespace QuotientPatchCompressedEdge

variable {q m D r : ℕ} [NeZero q] {G : AffineLongCodeOuter q m D}

/-- Product representation of quotient-patch compressed edges. -/
def equivProd :
    QuotientPatchCompressedEdge G r ≃
      (G.U × (Fin D × Fin D) × QuotientPatch q m r × SmallQuery q r) where
  toFun c := (c.u, c.kk, c.P, c.noise)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv c := by
    cases c
    rfl
  right_inv p := by
    cases p with
    | mk a b =>
        cases b with
        | mk b c =>
            cases c
            rfl

instance instFintype :
    Fintype (QuotientPatchCompressedEdge G r) :=
  Fintype.ofEquiv _ equivProd.symm

/-- Source patch, obtained by pulling the common quotient back through the first affine edge. -/
def leftPatch (c : QuotientPatchCompressedEdge G r) : QuotientPatch q m r :=
  c.P.pullback (G.edgeAffine c.u c.kk.1)

/-- Target patch, obtained by pulling the common quotient back through the second affine edge. -/
def rightPatch (c : QuotientPatchCompressedEdge G r) : QuotientPatch q m r :=
  c.P.pullback (G.edgeAffine c.u c.kk.2)

/-- Source compressed vertex. -/
def leftVertex (c : QuotientPatchCompressedEdge G r) : QuotientPatchCompressedVertex G r :=
  (G.edgeVertex c.u c.kk.1, c.leftPatch)

/-- Target compressed vertex. -/
def rightVertex (c : QuotientPatchCompressedEdge G r) : QuotientPatchCompressedVertex G r :=
  (G.edgeVertex c.u c.kk.2, c.rightPatch)

/-- Local coordinate transport is translation by the sampled small-query noise. -/
def coordPerm (c : QuotientPatchCompressedEdge G r) : Equiv.Perm (SmallQuery q r) :=
  SmallQuery.translateEquiv c.noise

/--
The simplified common-zero offset from the unpulled quotient.

For a general affine outer edge, the literal folded offset for a local query can also depend on
the pulled-back source and target patches.  Use `coordinateOffset` for the actual table
permutation.
-/
def offset (c : QuotientPatchCompressedEdge G r) : ZMod q :=
  c.noise (c.P.eval 0)

@[simp]
theorem coordPerm_apply
    (c : QuotientPatchCompressedEdge G r) (g : SmallQuery q r) :
    c.coordPerm g = g + c.noise := rfl

/--
Literal folded quotient offset for a source coordinate `g`.

This is `y(0) - x(0)` where `x = g ∘ leftPatch` and
`y = (coordPerm c g) ∘ rightPatch`.
-/
def coordinateOffset (c : QuotientPatchCompressedEdge G r) (g : SmallQuery q r) : ZMod q :=
  c.coordPerm g (c.rightPatch.eval 0) - g (c.leftPatch.eval 0)

/--
Product-table permutation for one quotient-patch edge.

At target coordinate `coordPerm c g`, the target value is forced to be the source value minus the
literal quotient offset for `g`, matching the convention
`source = target + offset` from `longCodeLiteralConstraintOffset`.
-/
def tablePerm (c : QuotientPatchCompressedEdge G r) :
    Equiv.Perm (SmallQuery q r → ZMod q) where
  toFun f h := f (c.coordPerm.symm h) - c.coordinateOffset (c.coordPerm.symm h)
  invFun f g := f (c.coordPerm g) + c.coordinateOffset g
  left_inv f := by
    funext g
    simp [coordinateOffset, coordPerm]
  right_inv f := by
    funext h
    simp [coordinateOffset, coordPerm]

@[simp]
theorem tablePerm_apply_coord
    (c : QuotientPatchCompressedEdge G r)
    (f : SmallQuery q r → ZMod q) (g : SmallQuery q r) :
    c.tablePerm f (c.coordPerm g) = f g - c.coordinateOffset g := by
  simp [tablePerm, coordPerm]

theorem card :
    Fintype.card (QuotientPatchCompressedEdge G r) =
      Fintype.card G.U * (D * D) * Fintype.card (QuotientPatch q m r) * q ^ (q ^ r) := by
  rw [Fintype.card_congr (equivProd (G := G) (r := r))]
  simp [Fintype.card_prod, SmallQuery, SmallLabelSpace, ZMod.card, Nat.mul_assoc]

theorem card_le_polynomial :
    Fintype.card (QuotientPatchCompressedEdge G r) ≤
      Fintype.card G.U * (D * D) * (q ^ r * (q ^ m) ^ r) * q ^ (q ^ r) := by
  rw [card]
  exact Nat.mul_le_mul_right _ <|
    Nat.mul_le_mul_left _ (QuotientPatch.card_le_polynomial q m r)

end QuotientPatchCompressedEdge

/--
The quotient-patch compressed Unique Games instance for arbitrary nonnegative edge weights.

The parameter `w` allows the noise distribution to be chosen separately from the size bounds
and algebraic properties of the constraint permutations.
-/
def quotientPatchCompressedUG
    {q m D : ℕ} [NeZero q] (G : AffineLongCodeOuter q m D) (r : ℕ)
    (w : QuotientPatchCompressedEdge G r → NNReal) :
    Games.Unique.UG (QuotientPatchCompressedVertex G r)
      (SmallQuery q r → ZMod q) (QuotientPatchCompressedEdge G r) where
  src := QuotientPatchCompressedEdge.leftVertex
  tgt := QuotientPatchCompressedEdge.rightVertex
  π c := QuotientPatchCompressedEdge.tablePerm c
  w := w

end

end UniqueGames.ConstantRegime
