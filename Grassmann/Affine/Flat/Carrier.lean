import Mathlib.Data.Fintype.OfMap
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Quotient.Card
import Grassmann.Affine.Flat.Basic

/-!
# Affine flats as cosets, and their counts

In `AffFlat` (`Grassmann.Affine.Flat.Basic`) a flat is a base point and a direction, so one point
set has many representatives. For exact counting this file uses `CarrierAffFlat K V d`, in which
an affine `d`-flat is a `d`-dimensional direction `W` together with a coset in `V ⧸ W`; each point
set (its `carrier`) occurs exactly once. Over a finite field `K` with `n = dim V` it proves:

* a `d`-flat has `|K|^d` points (`card_pointSet_eq_pow_card`);
* there are `|K|^(n - d)` times the Gaussian binomial `[n choose d]_K` many `d`-flats
  (`card_eq_pow_mul_gaussianBinom`), and `[n choose d]_K` through each point
  (`card_through_eq_gaussianBinom`);
* the `h`-flats containing a fixed `t`-flat `C` (a *core*) correspond to the `h`-dimensional
  subspaces containing the direction of `C` (`card_containing_eq_card_above`);
* the `t`-cores through a point `x` inside an `h`-flat `S` correspond to the `t`-dimensional
  subspaces of the direction of `S` (`card_coresInThrough_eq_gaussianBinom_dir`).
-/

namespace Grassmann.Affine

open scoped BigOperators

noncomputable section

variable {K V : Type*}

namespace LinFlat

variable [Field K] [AddCommGroup V] [Module K V]

instance instFintypeSubmoduleOfFintype [Fintype V] : Fintype (Submodule K V) :=
  Fintype.ofInjective (fun W : Submodule K V => (W : Set V)) SetLike.coe_injective

instance instFintype [Fintype V] {d : ℕ} : Fintype (LinFlat K V d) :=
  Fintype.ofInjective
    (fun F : LinFlat K V d => F.carrier)
    (by
      intro F G h
      cases F
      cases G
      simp at h
      subst h
      rfl)

instance instFintypeCarrier [Fintype V] {d : ℕ} (W : LinFlat K V d) :
    Fintype W.carrier := by
  classical
  exact Fintype.ofFinite W.carrier

@[ext]
theorem ext {d : ℕ} {F G : LinFlat K V d} (hcarrier : F.carrier = G.carrier) : F = G := by
  cases F
  cases G
  simp at hcarrier
  subst hcarrier
  rfl

/-- The Gaussian binomial coefficient `[n choose d]_K`, defined as the number of `d`-dimensional
subspaces of `V` (with `n = dim V`). -/
def gaussianBinom (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    (d : ℕ) : ℕ :=
  Fintype.card (LinFlat K V d)

theorem card_eq_gaussianBinom [Fintype V] {d : ℕ} :
    Fintype.card (LinFlat K V d) = gaussianBinom K V d := rfl

/-- The linear `h`-flats containing the linear flat `W`. -/
def Above {t : ℕ} (W : LinFlat K V t) (h : ℕ) : Type _ :=
  {H : LinFlat K V h // W.carrier ≤ H.carrier}

instance instFintypeAbove [Fintype V] {t h : ℕ} (W : LinFlat K V t) :
    Fintype (Above W h) := by
  classical
  unfold Above
  infer_instance

/-- The linear `t`-flats contained in the linear flat `H`. -/
def Below {h : ℕ} (H : LinFlat K V h) (t : ℕ) : Type _ :=
  {T : LinFlat K V t // T.carrier ≤ H.carrier}

instance instFintypeBelow [Fintype V] {h t : ℕ} (H : LinFlat K V h) :
    Fintype (Below H t) := by
  classical
  unfold Below
  infer_instance

/--
The linear `t`-flats contained in `H` correspond to the `t`-dimensional subspaces of `H` itself.
-/
def belowEquivSubspace {h t : ℕ} (H : LinFlat K V h) :
    Below H t ≃ LinFlat K H.carrier t where
  toFun T := {
    carrier := T.1.carrier.comap H.carrier.subtype
    finrank_eq := by
      have hfin :=
        (Submodule.comapSubtypeEquivOfLe (p := T.1.carrier) (q := H.carrier) T.2).finrank_eq
      rw [T.1.finrank_eq] at hfin
      exact hfin
  }
  invFun T := ⟨{
    carrier := T.carrier.map H.carrier.subtype
    finrank_eq := by
      rw [Submodule.finrank_map_subtype_eq, T.finrank_eq]
  }, by
    intro x hx
    rcases hx with ⟨xH, hxH, rfl⟩
    exact xH.2
  ⟩
  left_inv T := by
    apply Subtype.ext
    cases T with
    | mk T hT =>
      apply LinFlat.ext
      ext x
      constructor
      · intro hx
        rcases hx with ⟨xH, hxH, hxeq⟩
        rw [← hxeq]
        exact hxH
      · intro hx
        exact ⟨⟨x, hT hx⟩, hx, rfl⟩
  right_inv T := by
    apply LinFlat.ext
    ext x
    constructor
    · intro hx
      dsimp at hx
      rcases hx with ⟨y, hy, hyx⟩
      have hxy : y = x := Subtype.ext hyx
      rwa [hxy] at hy
    · intro hx
      exact ⟨x, hx, rfl⟩

end LinFlat

/--
Affine `d`-flats as a `d`-dimensional direction `W` and a coset in `V ⧸ W`. Each affine flat has
exactly one representation.
-/
abbrev CarrierAffFlat (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    (d : ℕ) : Type _ :=
  Σ W : LinFlat K V d, V ⧸ W.carrier

namespace CarrierAffFlat

variable [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

instance [Fintype V] : Fintype (CarrierAffFlat K V d) := by
  classical
  infer_instance

/-- The direction subspace of an affine flat. -/
def dir (F : CarrierAffFlat K V d) : LinFlat K V d :=
  F.1

/-- The coset in `V ⧸ F.dir` that determines an affine flat. -/
def coset (F : CarrierAffFlat K V d) : V ⧸ F.dir.carrier :=
  F.2

/-- The point set of an affine flat: the points whose class in `V ⧸ F.dir` is `F.coset`. -/
def carrier (F : CarrierAffFlat K V d) : Set V :=
  {x : V | Submodule.Quotient.mk (p := F.dir.carrier) x = F.coset}

@[simp]
theorem mem_carrier {F : CarrierAffFlat K V d} {x : V} :
    x ∈ F.carrier ↔ Submodule.Quotient.mk (p := F.dir.carrier) x = F.coset := Iff.rfl

/-- A point of a flat stays in the flat after adding a direction vector. -/
theorem add_dir_mem_carrier {F : CarrierAffFlat K V d} {x w : V}
    (hx : x ∈ F.carrier) (hw : w ∈ F.dir.carrier) :
    x + w ∈ F.carrier := by
  have hquot :
      Submodule.Quotient.mk (p := F.dir.carrier) (x + w) =
        Submodule.Quotient.mk (p := F.dir.carrier) x := by
    rw [Submodule.Quotient.eq (p := F.dir.carrier)]
    have hsub : x + w - x = w := by
      abel
    simp [hsub, hw]
  exact hquot.trans hx

/-- The points of an affine flat, as a type. -/
def PointSet (F : CarrierAffFlat K V d) : Type _ :=
  {x : V // x ∈ F.carrier}

instance [Fintype V] (F : CarrierAffFlat K V d) : Fintype F.PointSet := by
  classical
  unfold PointSet
  infer_instance

/-- A point of the flat, chosen as a representative of its coset. -/
def rep (F : CarrierAffFlat K V d) : V :=
  Classical.choose (Submodule.mkQ_surjective F.dir.carrier F.coset)

@[simp]
theorem mk_rep (F : CarrierAffFlat K V d) :
    Submodule.Quotient.mk (p := F.dir.carrier) (rep F) = F.coset :=
  Classical.choose_spec (Submodule.mkQ_surjective F.dir.carrier F.coset)

instance (F : CarrierAffFlat K V d) : Nonempty F.PointSet :=
  ⟨⟨rep F, mk_rep F⟩⟩

/-- The bijection `w ↦ rep F + w` from the direction of a flat to its points. -/
def dirEquivPointSet (F : CarrierAffFlat K V d) : F.dir.carrier ≃ F.PointSet where
  toFun w := ⟨rep F + w.1, by
    have hw : (w : V) ∈ F.dir.carrier := w.2
    have hquot :
        Submodule.Quotient.mk (p := F.dir.carrier) (rep F + (w : V)) =
          Submodule.Quotient.mk (p := F.dir.carrier) (rep F) := by
      rw [Submodule.Quotient.eq (p := F.dir.carrier)]
      have hsub : rep F + (w : V) - rep F = (w : V) := by
        abel
      simp [hsub, hw]
    simp [carrier, hquot.trans (mk_rep F)]⟩
  invFun x := ⟨x.1 - rep F, by
    have hx : Submodule.Quotient.mk (p := F.dir.carrier) x.1 = F.coset := x.2
    have hmk :
        Submodule.Quotient.mk (p := F.dir.carrier) x.1 =
          Submodule.Quotient.mk (p := F.dir.carrier) (rep F) :=
      hx.trans (mk_rep F).symm
    exact (Submodule.Quotient.eq (p := F.dir.carrier)).mp hmk⟩
  left_inv w := by
    apply Subtype.ext
    simp
  right_inv x := by
    apply Subtype.ext
    simp

/-- An affine `d`-flat over a finite field has `|K|^d` points. -/
theorem card_pointSet_eq_pow_card [Fintype K] [Fintype V] (F : CarrierAffFlat K V d) :
    Fintype.card F.PointSet = Fintype.card K ^ d := by
  classical
  calc
    Fintype.card F.PointSet = Fintype.card F.dir.carrier :=
      Fintype.card_congr F.dirEquivPointSet.symm
    _ = Fintype.card K ^ Module.finrank K F.dir.carrier := by
      exact Module.card_eq_pow_finrank (K := K) (V := F.dir.carrier)
    _ = Fintype.card K ^ d := by
      rw [F.dir.finrank_eq]

/-- The quotient of `V` by a `d`-dimensional subspace has `|K|^(dim V - d)` elements. -/
theorem quotient_card_eq_pow_finrank_sub [Fintype K] [Fintype V]
    (W : LinFlat K V d) :
    Fintype.card (V ⧸ W.carrier) = Fintype.card K ^ (Module.finrank K V - d) := by
  classical
  have hfin :
      Module.finrank K (V ⧸ W.carrier) = Module.finrank K V - d := by
    have hsum := Submodule.finrank_quotient_add_finrank (R := K) (M := V) W.carrier
    rw [W.finrank_eq] at hsum
    exact Nat.eq_sub_of_add_eq hsum
  calc
    Fintype.card (V ⧸ W.carrier) =
        Fintype.card K ^ Module.finrank K (V ⧸ W.carrier) := by
      exact Module.card_eq_pow_finrank (K := K) (V := V ⧸ W.carrier)
    _ = Fintype.card K ^ (Module.finrank K V - d) := by
      rw [hfin]

/-- The number of affine `d`-flats is `|K|^(dim V - d)` times the Gaussian binomial
`gaussianBinom K V d`. -/
theorem card_eq_pow_mul_gaussianBinom [Fintype K] [Fintype V] :
    Fintype.card (CarrierAffFlat K V d) =
      Fintype.card K ^ (Module.finrank K V - d) * LinFlat.gaussianBinom K V d := by
  classical
  rw [Fintype.card_sigma]
  calc
    (∑ W : LinFlat K V d, Fintype.card (V ⧸ W.carrier)) =
        ∑ _W : LinFlat K V d, Fintype.card K ^ (Module.finrank K V - d) := by
      apply Finset.sum_congr rfl
      intro W _hW
      exact quotient_card_eq_pow_finrank_sub (K := K) (V := V) W
    _ = Fintype.card K ^ (Module.finrank K V - d) * LinFlat.gaussianBinom K V d := by
      simp [LinFlat.gaussianBinom, mul_comm]

/-- The affine `d`-flats containing the point `x`. -/
def Through (x : V) (d : ℕ) : Type _ :=
  {F : CarrierAffFlat K V d // x ∈ F.carrier}

instance [Fintype V] (x : V) : Fintype (Through (K := K) (V := V) x d) := by
  classical
  unfold Through
  infer_instance

/-- An affine flat through `x` is determined by its direction: the flats through `x` correspond to
the linear `d`-flats. -/
def throughEquivLinFlat (x : V) (d : ℕ) :
    Through (K := K) (V := V) x d ≃ LinFlat K V d where
  toFun F := F.1.dir
  invFun W := ⟨⟨W, Submodule.Quotient.mk x⟩, by rfl⟩
  left_inv F := by
    cases F with
    | mk F hF =>
      cases F with
      | mk W c =>
        dsimp [Through, carrier, coset, dir] at hF ⊢
        subst c
        rfl
  right_inv W := rfl

/-- The number of affine `d`-flats through a point is the Gaussian binomial
`gaussianBinom K V d`. -/
theorem card_through_eq_gaussianBinom [Fintype V] (x : V) :
    Fintype.card (Through (K := K) (V := V) x d) =
      LinFlat.gaussianBinom K V d := by
  classical
  calc
    Fintype.card (Through (K := K) (V := V) x d) =
        Fintype.card (LinFlat K V d) :=
      Fintype.card_congr (throughEquivLinFlat (K := K) (V := V) x d)
    _ = LinFlat.gaussianBinom K V d := rfl

/-- The point set of `C` is contained in the point set of `S`. -/
def Contains {t h : ℕ} (C : CarrierAffFlat K V t) (S : CarrierAffFlat K V h) : Prop :=
  C.carrier ⊆ S.carrier

/-- The affine `h`-flats containing the affine flat `C`. -/
def Containing {t : ℕ} (C : CarrierAffFlat K V t) (h : ℕ) : Type _ :=
  {S : CarrierAffFlat K V h // Contains C S}

instance [Fintype V] {t h : ℕ} (C : CarrierAffFlat K V t) :
    Fintype (Containing C h) := by
  classical
  unfold Containing
  infer_instance

/-- If the affine flat `C` is contained in `S`, the direction of `C` is contained in the direction
of `S`. -/
theorem dir_le_of_contains {t h : ℕ} {C : CarrierAffFlat K V t}
    {S : CarrierAffFlat K V h} (hCS : Contains C S) :
    C.dir.carrier ≤ S.dir.carrier := by
  intro w hw
  have hrepC : rep C ∈ C.carrier := by
    exact mk_rep C
  have hrepCw : rep C + w ∈ C.carrier :=
    add_dir_mem_carrier hrepC hw
  have hSrep : rep C ∈ S.carrier := hCS hrepC
  have hSrepw : rep C + w ∈ S.carrier := hCS hrepCw
  have hquot :
      Submodule.Quotient.mk (p := S.dir.carrier) (rep C + w) =
        Submodule.Quotient.mk (p := S.dir.carrier) (rep C) :=
    hSrepw.trans hSrep.symm
  have hdiff := (Submodule.Quotient.eq (p := S.dir.carrier)).mp hquot
  have hsub : rep C + w - rep C = w := by
    abel
  rwa [hsub] at hdiff

/-- For a direction `H` containing the direction of `C`, the flat with direction `H` through `C`
(the image of the coset of `C` in `V ⧸ H`) contains `C`. -/
theorem contains_of_dir_le {t h : ℕ} (C : CarrierAffFlat K V t)
    {H : LinFlat K V h} (hdir : C.dir.carrier ≤ H.carrier) :
    Contains C ⟨H, Submodule.factor hdir C.coset⟩ := by
  intro x hx
  calc
    Submodule.Quotient.mk (p := H.carrier) x =
        Submodule.factor hdir (Submodule.Quotient.mk (p := C.dir.carrier) x) := by
      exact (Submodule.factor_mk hdir x).symm
    _ = Submodule.factor hdir C.coset := by
      rw [hx]

/--
The affine `h`-flats containing `C` correspond to the `h`-dimensional subspaces containing the
direction of `C`.
-/
def containingEquivAbove {t h : ℕ} (C : CarrierAffFlat K V t) :
    Containing C h ≃ LinFlat.Above C.dir h where
  toFun S := ⟨S.1.dir, dir_le_of_contains S.2⟩
  invFun H := ⟨⟨H.1, Submodule.factor H.2 C.coset⟩, contains_of_dir_le C H.2⟩
  left_inv S := by
    apply Subtype.ext
    cases S with
    | mk S hS =>
      cases S with
      | mk H c =>
        dsimp [Containing, Contains, dir, coset] at hS ⊢
        have hdir : C.dir.carrier ≤ H.carrier :=
          dir_le_of_contains (C := C) (S := ⟨H, c⟩) hS
        have hrepC : rep C ∈ C.carrier := by
          exact mk_rep C
        have hSrep : Submodule.Quotient.mk (p := H.carrier) (rep C) = c :=
          hS hrepC
        have hcoset : Submodule.factor hdir C.coset = c := by
          calc
            Submodule.factor hdir C.coset =
                Submodule.factor hdir
                  (Submodule.Quotient.mk (p := C.dir.carrier) (rep C)) := by
              rw [mk_rep C]
            _ = Submodule.Quotient.mk (p := H.carrier) (rep C) := by
              exact Submodule.factor_mk hdir (rep C)
            _ = c := hSrep
        cases hcoset
        rfl
  right_inv H := by
    apply Subtype.ext
    rfl

/-- The number of affine `h`-flats containing `C` equals the number of linear `h`-flats containing
the direction of `C`. -/
theorem card_containing_eq_card_above [Fintype V] {t h : ℕ}
    (C : CarrierAffFlat K V t) :
    Fintype.card (Containing C h) = Fintype.card (LinFlat.Above C.dir h) :=
  Fintype.card_congr (containingEquivAbove C)

/-- The affine `t`-flats (cores) that pass through `x` and are contained in the affine flat `S`. -/
def CoresInThrough {h : ℕ} (S : CarrierAffFlat K V h) (x : V) (t : ℕ) : Type _ :=
  {C : CarrierAffFlat K V t // x ∈ C.carrier ∧ Contains C S}

instance [Fintype V] {h t : ℕ} (S : CarrierAffFlat K V h) (x : V) :
    Fintype (CoresInThrough S x t) := by
  classical
  unfold CoresInThrough
  infer_instance

/-- For `x ∈ S` and a subspace `T` of the direction of `S`, the flat `x + T` is contained in `S`. -/
theorem contains_mk_point_of_dir_le {h t : ℕ} {S : CarrierAffFlat K V h}
    {x : V} (hxS : x ∈ S.carrier) {T : LinFlat K V t}
    (hdir : T.carrier ≤ S.dir.carrier) :
    Contains (⟨T, Submodule.Quotient.mk x⟩ : CarrierAffFlat K V t) S := by
  intro y hy
  have hyx : y - x ∈ T.carrier := by
    have hquot :
        Submodule.Quotient.mk (p := T.carrier) y =
          Submodule.Quotient.mk (p := T.carrier) x := hy
    exact (Submodule.Quotient.eq (p := T.carrier)).mp hquot
  have hyxS : y - x ∈ S.dir.carrier := hdir hyx
  have hquotS :
      Submodule.Quotient.mk (p := S.dir.carrier) y =
        Submodule.Quotient.mk (p := S.dir.carrier) x := by
    rw [Submodule.Quotient.eq (p := S.dir.carrier)]
    exact hyxS
  exact hquotS.trans hxS

/--
For `x ∈ S`, the `t`-cores through `x` inside `S` correspond to the `t`-dimensional subspaces of
the direction of `S`.
-/
def coresInThroughEquivBelow {h t : ℕ} (S : CarrierAffFlat K V h)
    {x : V} (hxS : x ∈ S.carrier) :
    CoresInThrough S x t ≃ LinFlat.Below S.dir t where
  toFun C := ⟨C.1.dir, dir_le_of_contains C.2.2⟩
  invFun T :=
    ⟨⟨T.1, Submodule.Quotient.mk x⟩, by
      constructor
      · rfl
      · exact contains_mk_point_of_dir_le hxS T.2
    ⟩
  left_inv C := by
    apply Subtype.ext
    cases C with
    | mk C hC =>
      cases C with
      | mk T c =>
        dsimp [CoresInThrough, Contains, dir, coset] at hC ⊢
        have hxC : Submodule.Quotient.mk (p := T.carrier) x = c := hC.1
        rw [hxC]
  right_inv T := by
    apply Subtype.ext
    rfl

/-- For `x ∈ S`, the number of `t`-cores through `x` inside `S` equals the number of linear
`t`-flats inside the direction of `S`. -/
theorem card_coresInThrough_eq_card_below [Fintype V] {h t : ℕ}
    (S : CarrierAffFlat K V h) {x : V} (hxS : x ∈ S.carrier) :
    Fintype.card (CoresInThrough S x t) = Fintype.card (LinFlat.Below S.dir t) :=
  Fintype.card_congr (coresInThroughEquivBelow S hxS)

/-- For `x ∈ S`, the number of `t`-cores through `x` inside `S` is the Gaussian binomial of
`t`-dimensional subspaces of the direction of `S`. -/
theorem card_coresInThrough_eq_gaussianBinom_dir [Fintype V] {h t : ℕ}
    (S : CarrierAffFlat K V h) {x : V} (hxS : x ∈ S.carrier) :
    Fintype.card (CoresInThrough S x t) =
      LinFlat.gaussianBinom K S.dir.carrier t := by
  classical
  calc
    Fintype.card (CoresInThrough S x t) =
        Fintype.card (LinFlat.Below S.dir t) :=
      card_coresInThrough_eq_card_below S hxS
    _ = Fintype.card (LinFlat K S.dir.carrier t) :=
      Fintype.card_congr (LinFlat.belowEquivSubspace S.dir)
    _ = LinFlat.gaussianBinom K S.dir.carrier t := rfl

end CarrierAffFlat

end

end Grassmann.Affine
