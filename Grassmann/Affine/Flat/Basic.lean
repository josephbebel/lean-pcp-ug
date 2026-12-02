import Mathlib.FieldTheory.Finiteness
import PCP.LDT.IncidenceSampler

/-!
# Affine flats and the flat-point incidence sampler

Linear `d`-flats (`LinFlat`) and affine `d`-flats (`AffFlat`) in a vector space over a field, the
point count `|K|^d` of an affine `d`-flat over a finite field, and the incidence between affine
flats and points. Translation is a bijection between the flats through any two points, so every
point lies on the same number of flats; with the constant point count this gives point-marginal
domination for the incidence sampler and the equality of the flat-first and point-first samplers
(`viewFiber_avg_eq_pointFiber_avg`).

An `AffFlat` is a base point together with a direction subspace, with no quotient: two values with
the same point set but different base points are different elements of `AffFlat K V d`. The
incidence relation and the counts depend only on the point set `carrier`. Since every flat over a
finite field has the same number `|K|^d` of base points, the uniform distribution on
`AffFlat K V d` gives every flat the same probability (this is not stated as a lemma here).
`Grassmann.Affine.Flat.Carrier` has a representation with one element per flat.
-/

namespace Grassmann.Affine

open scoped BigOperators
open Probability

noncomputable section

variable {K V : Type*}

/-- A linear `d`-flat: a `d`-dimensional subspace of `V`. -/
structure LinFlat (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (d : ℕ) where
  carrier : Submodule K V
  finrank_eq : Module.finrank K carrier = d

namespace LinFlat

variable [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

/-- The underlying submodule of a linear flat. -/
def toSubmodule (F : LinFlat K V d) : Submodule K V :=
  F.carrier

end LinFlat

/--
An affine `d`-flat, given by a base point `point` and a `d`-dimensional direction subspace `dir`;
its points are `point + dir` (`carrier`). Different base points of the same flat give different
values of this structure.
-/
structure AffFlat (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (d : ℕ) where
  point : V
  dir : Submodule K V
  finrank_dir : Module.finrank K dir = d

namespace AffFlat

variable [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

@[ext]
theorem ext {F G : AffFlat K V d}
    (hpoint : F.point = G.point) (hdir : F.dir = G.dir) : F = G := by
  cases F with
  | mk point dir hdim =>
    cases G with
    | mk point' dir' hdim' =>
      dsimp at hpoint hdir
      subst point'
      subst dir'
      rfl

/-- The point set `{x | x - F.point ∈ F.dir}` of an affine flat. -/
def carrier (F : AffFlat K V d) : Set V :=
  {x : V | x - F.point ∈ F.dir}

@[simp]
theorem mem_carrier {F : AffFlat K V d} {x : V} :
    x ∈ F.carrier ↔ x - F.point ∈ F.dir := Iff.rfl

@[simp]
theorem point_mem_carrier (F : AffFlat K V d) : F.point ∈ F.carrier := by
  simp [carrier]

/-- The points of an affine flat, as a type. -/
def PointSet (F : AffFlat K V d) : Type _ :=
  {x : V // x ∈ F.carrier}

instance [Fintype V] (F : AffFlat K V d) : Fintype F.PointSet := by
  classical
  unfold PointSet
  infer_instance

instance [Fintype V] (F : AffFlat K V d) : Fintype F.dir := by
  classical
  infer_instance

instance (F : AffFlat K V d) : Nonempty F.PointSet :=
  ⟨⟨F.point, F.point_mem_carrier⟩⟩

/-- The bijection `w ↦ F.point + w` from the direction subspace of a flat to its points. -/
def directionEquivPointSet (F : AffFlat K V d) : F.dir ≃ F.PointSet where
  toFun w := ⟨F.point + w.1, by
    have hw : (w : V) ∈ F.dir := w.2
    have hsub : F.point + (w : V) - F.point = (w : V) := by
      abel
    simp [carrier, hsub, hw]⟩
  invFun x := ⟨x.1 - F.point, x.2⟩
  left_inv w := by
    apply Subtype.ext
    simp
  right_inv x := by
    apply Subtype.ext
    simp

/-- Points in an affine flat have the same cardinality as its direction. -/
theorem card_pointSet_eq_card_dir [Fintype V] (F : AffFlat K V d) :
    Fintype.card F.PointSet = Fintype.card F.dir :=
  Fintype.card_congr F.directionEquivPointSet.symm

/-- Cardinality of an affine `d`-flat over a finite field. -/
theorem card_pointSet_eq_pow_card [Fintype K] [Fintype V] (F : AffFlat K V d) :
    Fintype.card F.PointSet = Fintype.card K ^ d := by
  classical
  rw [F.card_pointSet_eq_card_dir]
  have hcard :
      Fintype.card F.dir = Fintype.card K ^ Module.finrank K F.dir := by
    exact Module.card_eq_pow_finrank (K := K) (V := F.dir)
  rw [hcard, F.finrank_dir]

/-- The translate `F + v` of an affine flat: base point moved by `v`, same direction. -/
def translate (v : V) (F : AffFlat K V d) : AffFlat K V d where
  point := F.point + v
  dir := F.dir
  finrank_dir := F.finrank_dir

@[simp]
theorem translate_point (v : V) (F : AffFlat K V d) :
    (F.translate v).point = F.point + v := rfl

@[simp]
theorem translate_dir (v : V) (F : AffFlat K V d) :
    (F.translate v).dir = F.dir := rfl

@[simp]
theorem translate_carrier {v : V} {F : AffFlat K V d} {x : V} :
    x ∈ (F.translate v).carrier ↔ x - v ∈ F.carrier := by
  have hrewrite : x - (F.point + v) = x - v - F.point := by
    abel
  simp [translate, carrier, hrewrite]

@[simp]
theorem translate_mem_self_point (v : V) (F : AffFlat K V d) :
    F.point + v ∈ (F.translate v).carrier := by
  simp [translate, carrier]

@[simp]
theorem translate_zero (F : AffFlat K V d) : F.translate 0 = F := by
  ext <;> simp [translate]

theorem translate_translate (v w : V) (F : AffFlat K V d) :
    (F.translate v).translate w = F.translate (v + w) := by
  ext <;> simp [translate]
  abel

/-- The affine `d`-flats containing the point `x`. -/
def Through (x : V) (d : ℕ) : Type _ :=
  {F : AffFlat K V d // x ∈ F.carrier}

instance [Fintype (AffFlat K V d)] (x : V) : Fintype (Through (K := K) (V := V) x d) := by
  classical
  unfold Through
  infer_instance

/--
Translation by `y - x` is a bijection from the `d`-flats through `x` to the `d`-flats through `y`.
-/
def throughEquivTranslate (x y : V) (d : ℕ) :
    Through (K := K) (V := V) x d ≃ Through (K := K) (V := V) y d where
  toFun F := ⟨F.1.translate (y - x), by
    rw [translate_carrier]
    have hrewrite : y - (y - x) = x := by
      abel
    simpa [hrewrite] using F.2⟩
  invFun F := ⟨F.1.translate (x - y), by
    rw [translate_carrier]
    have hrewrite : x - (x - y) = y := by
      abel
    simpa [hrewrite] using F.2⟩
  left_inv F := by
    apply Subtype.ext
    show (F.1.translate (y - x)).translate (x - y) = F.1
    rw [translate_translate]
    have hsum : y - x + (x - y) = (0 : V) := by
      abel
    rw [hsum, translate_zero]
  right_inv F := by
    apply Subtype.ext
    show (F.1.translate (x - y)).translate (y - x) = F.1
    rw [translate_translate]
    have hsum : x - y + (y - x) = (0 : V) := by
      abel
    rw [hsum, translate_zero]

/-- The number of `d`-flats through a point is independent of the point. -/
theorem card_through_eq [Fintype (AffFlat K V d)] (x y : V) :
    Fintype.card (Through (K := K) (V := V) x d) =
      Fintype.card (Through (K := K) (V := V) y d) :=
  Fintype.card_congr (throughEquivTranslate (K := K) (V := V) x y d)

/-- The incidence relation "the point `x` lies on the affine `d`-flat `F`". -/
def incidence (d : ℕ) : PCP.IncidenceSampler.Incidence (AffFlat K V d) V where
  contains F x := x ∈ F.carrier

/-- The flat-point incidence fiber is equivalent to the point set of the flat. -/
def viewFiberEquivPointSet (F : AffFlat K V d) :
    (incidence (K := K) (V := V) d).ViewFiber F ≃ F.PointSet where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv x := by
    cases x
    rfl
  right_inv x := by
    cases x
    rfl

/-- The points-first incidence fiber over `x` is the type `Through x d` of flats through `x`. -/
def pointFiberEquivThrough (x : V) :
    (incidence (K := K) (V := V) d).PointFiber x ≃ Through (K := K) (V := V) x d where
  toFun F := ⟨F.1, F.2⟩
  invFun F := ⟨F.1, F.2⟩
  left_inv F := by
    cases F
    rfl
  right_inv F := by
    cases F
    rfl

/-- View-fiber cardinality for the affine-flat incidence relation. -/
theorem incidence_viewFiber_card [Fintype V] (F : AffFlat K V d) :
    Fintype.card ((incidence (K := K) (V := V) d).ViewFiber F) =
      Fintype.card F.PointSet :=
  Fintype.card_congr (viewFiberEquivPointSet (K := K) (V := V) F)

/-- View-fiber cardinality is `|K|^d` over finite fields. -/
theorem incidence_viewFiber_card_eq_pow_card [Fintype K] [Fintype V] (F : AffFlat K V d) :
    Fintype.card ((incidence (K := K) (V := V) d).ViewFiber F) =
      Fintype.card K ^ d := by
  rw [incidence_viewFiber_card, F.card_pointSet_eq_pow_card]

/-- Point-fiber cardinality is independent of the point. -/
theorem incidence_pointFiber_card_eq [Fintype (AffFlat K V d)] (x y : V) :
    Fintype.card ((incidence (K := K) (V := V) d).PointFiber x) =
      Fintype.card ((incidence (K := K) (V := V) d).PointFiber y) := by
  calc
    Fintype.card ((incidence (K := K) (V := V) d).PointFiber x) =
        Fintype.card (Through (K := K) (V := V) x d) :=
      Fintype.card_congr (pointFiberEquivThrough (K := K) (V := V) (d := d) x)
    _ = Fintype.card (Through (K := K) (V := V) y d) :=
      card_through_eq (K := K) (V := V) x y
    _ = Fintype.card ((incidence (K := K) (V := V) d).PointFiber y) :=
      (Fintype.card_congr
        (pointFiberEquivThrough (K := K) (V := V) (d := d) y)).symm

/--
Point-marginal domination for the flat-point incidence sampler: for a uniform incident pair
`(F, x)` and any events `A` of the pair and `E` of the point, `P[A ∧ E x] ≤ P[E]` for a uniform
point. Every point lies on the same number of flats (`incidence_pointFiber_card_eq`), so the point
of a uniform incident pair is uniform.
-/
theorem pointMarginalDomination
    [Fintype V] [Nonempty V] [Fintype (AffFlat K V d)]
    [∀ x : V, Nonempty ((incidence (K := K) (V := V) d).PointFiber x)]
    (basePoint : V)
    (A : (incidence (K := K) (V := V) d).ViewSample → Prop)
    (E : V → Prop) :
    eventProb (fun R : (incidence (K := K) (V := V) d).ViewSample =>
      A R ∧ E ((incidence (K := K) (V := V) d).viewSamplePoint R)) ≤ eventProb E := by
  classical
  exact (incidence (K := K) (V := V) d).viewSample_pointMarginalDomination
    (Fintype.card ((incidence (K := K) (V := V) d).PointFiber basePoint))
    (fun x => incidence_pointFiber_card_eq (K := K) (V := V) x basePoint)
    A E

/--
The flat-first and point-first incidence samplers agree: averaging an event over a uniform flat and
a uniform point on it equals averaging over a uniform point and a uniform flat through it. Both
fiber sizes are constant (`|K|^d` points on each flat, and the same number of flats through each
point).
-/
theorem viewFiber_avg_eq_pointFiber_avg
    [Fintype K] [Fintype V] [Nonempty V] [Fintype (AffFlat K V d)]
    [Nonempty (AffFlat K V d)]
    [∀ F : AffFlat K V d, Nonempty ((incidence (K := K) (V := V) d).ViewFiber F)]
    [∀ x : V, Nonempty ((incidence (K := K) (V := V) d).PointFiber x)]
    (basePoint : V)
    (E : (incidence (K := K) (V := V) d).ViewSample → Prop) :
    Probability.avg (fun F : AffFlat K V d =>
        eventProb (fun x : (incidence (K := K) (V := V) d).ViewFiber F => E ⟨F, x⟩)) =
      Probability.avg (fun x : V =>
        eventProb
          (fun F : (incidence (K := K) (V := V) d).PointFiber x =>
            E (((incidence (K := K) (V := V) d).viewPointEquiv).symm ⟨x, F⟩))) := by
  classical
  exact (incidence (K := K) (V := V) d).viewFiber_avg_eq_pointFiber_avg
    (Fintype.card K ^ d)
    (Fintype.card ((incidence (K := K) (V := V) d).PointFiber basePoint))
    (fun F => incidence_viewFiber_card_eq_pow_card (K := K) (V := V) F)
    (fun x => incidence_pointFiber_card_eq (K := K) (V := V) x basePoint)
    E

end AffFlat

end

end Grassmann.Affine
