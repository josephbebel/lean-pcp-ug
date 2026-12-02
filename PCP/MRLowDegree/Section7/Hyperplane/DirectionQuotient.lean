import PCP.MRLowDegree.Section7.Hyperplane.Geometry
import PCP.MRLowDegree.Section4.Uniformity

/-!
# Direction quotient for represented hyperplanes

Part of the formalization of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*. Represented hyperplanes store an ordered subfield frame, while the
large-clique selection step of §7 needs direction parameters that inject into
codimension-one large-field submodules. This module uses the large-field submodule spanned
by the frame as the direction parameter (`RepresentedHyperplaneDirection`), and keeps the
remaining frame/base data in the fiber over each direction.

It also proves that all frame/base fibers have the same size (`frameBaseFiber_card_const`,
from the frame-multiplicity count of §4), so the represented hyperplane indices are
equivalent to `RepresentedHyperplaneDirection × Slice` for one common slice type, and it
specializes the large-clique candidate theorems of
`PCP.MRLowDegree.Section7.Hyperplane.Component` to these directions.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph
open PCP.MRLowDegree.Section8.FixedCore.FlatIndexed PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F Slice Rest : Type*}
variable [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F]
variable {k d0 polyDeg : ℕ}

/--
The large-field directions of represented hyperplane frames.

An element is a codimension-one `F`-submodule of `F^(k+1)`, together with the
fact that it is spanned by some represented ordered subfield frame. Equality
of this type is equality of the underlying submodules, so the direction map `dir` is
injective.
-/
abbrev RepresentedHyperplaneDirection
    (K F : Type*) [Field K] [Field F] [Algebra K F] (k : ℕ) :=
  {W : Submodule F (ManifoldAmbient F (k + 1)) //
    ∃ frame : PlowDimRepresentedHyperplaneFrame K F k,
      PlowDimRepresentedHyperplaneFrame.directionSubmodule (K := K) (F := F) frame = W}

namespace RepresentedHyperplaneDirection

instance instFintypeRepresentedHyperplaneDirection :
    Fintype (RepresentedHyperplaneDirection K F k) := by
  classical
  infer_instance

instance instDecidableEqRepresentedHyperplaneDirection :
    DecidableEq (RepresentedHyperplaneDirection K F k) := by
  classical
  infer_instance

/-- The direction of the standard represented hyperplane; it shows that
`RepresentedHyperplaneDirection K F k` is nonempty. -/
def standard : RepresentedHyperplaneDirection K F k :=
  let frame : PlowDimRepresentedHyperplaneFrame K F k :=
    ⟨(plowDimStandardRepresentedHyperplane (K := K) (F := F) (k := k)).direction,
      (plowDimStandardRepresentedHyperplane (K := K) (F := F) (k := k)).independent⟩
  ⟨frame.directionSubmodule (K := K) (F := F), ⟨frame, rfl⟩⟩

instance instNonemptyRepresentedHyperplaneDirection :
    Nonempty (RepresentedHyperplaneDirection K F k) :=
  ⟨standard (K := K) (F := F) (k := k)⟩

/-- The underlying `F`-submodule of a represented direction (the direction map of the
large-clique candidate theorems). -/
def dir (d : RepresentedHyperplaneDirection K F k) :
    Submodule F (ManifoldAmbient F (k + 1)) :=
  d.1

omit [Fintype K] [Fintype F] in
@[simp]
theorem dir_mk
    (W : Submodule F (ManifoldAmbient F (k + 1)))
    (hW : ∃ frame : PlowDimRepresentedHyperplaneFrame K F k,
      PlowDimRepresentedHyperplaneFrame.directionSubmodule (K := K) (F := F) frame = W) :
    dir (K := K) (F := F) (k := k) ⟨W, hW⟩ = W :=
  rfl

omit [Fintype K] [Fintype F] in
theorem ext {d e : RepresentedHyperplaneDirection K F k}
    (h : dir (K := K) (F := F) (k := k) d =
      dir (K := K) (F := F) (k := k) e) :
    d = e :=
  Subtype.ext h

omit [Fintype K] [Fintype F] in
theorem eq_iff_dir_eq (d e : RepresentedHyperplaneDirection K F k) :
    d = e ↔
      dir (K := K) (F := F) (k := k) d =
        dir (K := K) (F := F) (k := k) e := by
  constructor
  · intro h
    rw [h]
  · exact ext (K := K) (F := F) (k := k)

omit [Fintype K] [Fintype F] in
/-- The represented direction map `dir` is injective. -/
theorem dir_injective :
    Function.Injective (dir (K := K) (F := F) (k := k)) := by
  intro d e h
  exact ext (K := K) (F := F) (k := k) h

/-- The direction spanned by an ordered represented frame. -/
def ofFrame (frame : PlowDimRepresentedHyperplaneFrame K F k) :
    RepresentedHyperplaneDirection K F k :=
  ⟨frame.directionSubmodule (K := K) (F := F), ⟨frame, rfl⟩⟩

omit [Fintype K] [Fintype F] in
@[simp]
theorem dir_ofFrame (frame : PlowDimRepresentedHyperplaneFrame K F k) :
    dir (K := K) (F := F) (k := k) (ofFrame (K := K) (F := F) frame) =
      frame.directionSubmodule (K := K) (F := F) :=
  rfl

omit [Fintype K] [Fintype F] in
theorem ofFrame_eq_iff
    (frame frame' : PlowDimRepresentedHyperplaneFrame K F k) :
    ofFrame (K := K) (F := F) frame = ofFrame (K := K) (F := F) frame' ↔
      frame.directionSubmodule (K := K) (F := F) =
        frame'.directionSubmodule (K := K) (F := F) := by
  rw [eq_iff_dir_eq]
  rfl

omit [Fintype K] [Fintype F] in
/-- Every represented direction has codimension one in the ambient space. -/
theorem dir_codim_one (d : RepresentedHyperplaneDirection K F k) :
    Module.finrank F (ManifoldAmbient F (k + 1) ⧸ dir (K := K) (F := F) (k := k) d) = 1 := by
  rcases d.2 with ⟨frame, hframe⟩
  rw [dir, ← hframe]
  exact frame.directionSubmodule_codim_one (K := K) (F := F)

/-- Extract the ordered frame component of a represented hyperplane index. -/
def frameOfIndex (h : PlowDimRepresentedHyperplaneIndex K F k) :
    PlowDimRepresentedHyperplaneFrame K F k :=
  (plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k) h).1

/-- Extract the affine base component of a represented hyperplane index. -/
def baseOfIndex (h : PlowDimRepresentedHyperplaneIndex K F k) :
    ManifoldAmbient F (k + 1) :=
  (plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k) h).2

/-- The large-field direction of a represented hyperplane index. -/
def ofIndex (h : PlowDimRepresentedHyperplaneIndex K F k) :
    RepresentedHyperplaneDirection K F k :=
  ofFrame (K := K) (F := F) (frameOfIndex (K := K) (F := F) (k := k) h)

@[simp]
theorem dir_ofIndex (h : PlowDimRepresentedHyperplaneIndex K F k) :
    dir (K := K) (F := F) (k := k) (ofIndex (K := K) (F := F) (k := k) h) =
      (frameOfIndex (K := K) (F := F) (k := k) h).directionSubmodule
        (K := K) (F := F) :=
  rfl

theorem ofIndex_eq_iff (h h' : PlowDimRepresentedHyperplaneIndex K F k) :
    ofIndex (K := K) (F := F) (k := k) h =
        ofIndex (K := K) (F := F) (k := k) h' ↔
      (frameOfIndex (K := K) (F := F) (k := k) h).directionSubmodule
          (K := K) (F := F) =
        (frameOfIndex (K := K) (F := F) (k := k) h').directionSubmodule
          (K := K) (F := F) := by
  rw [eq_iff_dir_eq]
  rfl

theorem dir_codim_one_ofIndex (h : PlowDimRepresentedHyperplaneIndex K F k) :
    Module.finrank F
        (ManifoldAmbient F (k + 1) ⧸
          dir (K := K) (F := F) (k := k)
            (ofIndex (K := K) (F := F) (k := k) h)) = 1 :=
  dir_codim_one (K := K) (F := F) (k := k)
    (ofIndex (K := K) (F := F) (k := k) h)

end RepresentedHyperplaneDirection

/--
The fiber over a represented direction: all represented hyperplane
indices whose ordered frame spans that submodule.
-/
abbrev RepresentedHyperplaneDirectionIndexFiber
    (d : RepresentedHyperplaneDirection K F k) :=
  {h : PlowDimRepresentedHyperplaneIndex K F k //
    RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) h = d}

instance instFintypeRepresentedHyperplaneDirectionIndexFiber
    (d : RepresentedHyperplaneDirection K F k) :
    Fintype (RepresentedHyperplaneDirectionIndexFiber (K := K) (F := F) (k := k) d) := by
  classical
  infer_instance

instance instDecidableEqRepresentedHyperplaneDirectionIndexFiber
    (d : RepresentedHyperplaneDirection K F k) :
    DecidableEq (RepresentedHyperplaneDirectionIndexFiber (K := K) (F := F) (k := k) d) := by
  classical
  infer_instance

/--
Decomposition of represented hyperplane indices by large-field direction: the dependent
version of the `Direction × Slice` parameterization, in which the slice over `d` is the
fiber of represented indices with direction `d`.
-/
def plowDimRepresentedHyperplaneIndexEquivDirectionFiber :
    PlowDimRepresentedHyperplaneIndex K F k ≃
      Σ d : RepresentedHyperplaneDirection K F k,
        RepresentedHyperplaneDirectionIndexFiber (K := K) (F := F) (k := k) d where
  toFun h :=
    ⟨RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) h, ⟨h, rfl⟩⟩
  invFun data := data.2.1
  left_inv := by
    intro h
    rfl
  right_inv := by
    rintro ⟨d, h, hh⟩
    cases hh
    rfl

@[simp]
theorem plowDimRepresentedHyperplaneIndexEquivDirectionFiber_fst
    (h : PlowDimRepresentedHyperplaneIndex K F k) :
    (plowDimRepresentedHyperplaneIndexEquivDirectionFiber
      (K := K) (F := F) (k := k) h).1 =
      RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) h :=
  rfl

@[simp]
theorem plowDimRepresentedHyperplaneIndexEquivDirectionFiber_symm_apply
    (d : RepresentedHyperplaneDirection K F k)
    (h : RepresentedHyperplaneDirectionIndexFiber (K := K) (F := F) (k := k) d) :
    (plowDimRepresentedHyperplaneIndexEquivDirectionFiber
      (K := K) (F := F) (k := k)).symm ⟨d, h⟩ = h.1 :=
  rfl

/--
The frame/base fiber over a represented direction `d`: pairs of an ordered frame spanning
`d` and a base point.
-/
abbrev RepresentedHyperplaneDirectionFrameBaseFiber
    (d : RepresentedHyperplaneDirection K F k) :=
  {data : PlowDimRepresentedHyperplaneFrame K F k × ManifoldAmbient F (k + 1) //
    RepresentedHyperplaneDirection.ofFrame (K := K) (F := F) data.1 = d}

instance instFintypeRepresentedHyperplaneDirectionFrameBaseFiber
    (d : RepresentedHyperplaneDirection K F k) :
    Fintype (RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := k) d) := by
  classical
  infer_instance

instance instDecidableEqRepresentedHyperplaneDirectionFrameBaseFiber
    (d : RepresentedHyperplaneDirection K F k) :
    DecidableEq
      (RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := k) d) := by
  classical
  infer_instance

/-- Decomposition of frame/base pairs by direction (the version of
`plowDimRepresentedHyperplaneIndexEquivDirectionFrameBaseFiber` before passing to the
finite index type). -/
def plowDimRepresentedHyperplaneFrameBaseEquivDirectionFiber :
    PlowDimRepresentedHyperplaneFrame K F k × ManifoldAmbient F (k + 1) ≃
      Σ d : RepresentedHyperplaneDirection K F k,
        RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := k) d where
  toFun data :=
    ⟨RepresentedHyperplaneDirection.ofFrame (K := K) (F := F) data.1, ⟨data, rfl⟩⟩
  invFun data := data.2.1
  left_inv := by
    intro data
    rfl
  right_inv := by
    rintro ⟨d, data, hdata⟩
    cases hdata
    rfl

/--
A represented hyperplane index is equivalent to a pair of a direction and an element of
the frame/base fiber over that direction.
-/
def plowDimRepresentedHyperplaneIndexEquivDirectionFrameBaseFiber :
    PlowDimRepresentedHyperplaneIndex K F k ≃
      Σ d : RepresentedHyperplaneDirection K F k,
        RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := k) d :=
  (plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k)).trans
    (plowDimRepresentedHyperplaneFrameBaseEquivDirectionFiber
      (K := K) (F := F) (k := k))

/-! ### §4 frame/base fiber uniformity (Prop 4.2)

Every represented direction `d` is spanned by exactly the same number of
ordered represented frames (the GL-orbit count `T(k)`, Prop 4.1 frame
multiplicity uniformity), so the frame/base fibers over all directions are
equinumerous.  This lets us pick one common finite slice type and per-direction
equivalences to it. -/

/-- The set of ordered represented frames spanning a fixed represented direction. -/
abbrev RepresentedHyperplaneDirectionFrameFiber
    (d : RepresentedHyperplaneDirection K F k) :=
  {frame : PlowDimRepresentedHyperplaneFrame K F k //
    RepresentedHyperplaneDirection.ofFrame (K := K) (F := F) frame = d}

instance instFintypeRepresentedHyperplaneDirectionFrameFiber
    (d : RepresentedHyperplaneDirection K F k) :
    Fintype (RepresentedHyperplaneDirectionFrameFiber (K := K) (F := F) (k := k) d) := by
  classical
  infer_instance

/-- The represented affine flat with base `b` and the given direction frame. It views a
`PlowDimRepresentedHyperplaneFrame` as a `SubfieldAffineFlat`, so that the §4
carrier-multiplicity count applies. -/
def flatOfBaseFrame (b : ManifoldAmbient F (k + 1))
    (frame : PlowDimRepresentedHyperplaneFrame K F k) :
    SubfieldAffineFlat K F k (k + 1) where
  base := b
  direction := frame.1
  independent := frame.2

omit [Fintype K] [Fintype F] in
/-- `ofFrame frame = d` exactly when the frame's `F`-span is `d`'s submodule. -/
theorem ofFrame_eq_iff_directionSubmodule
    (frame : PlowDimRepresentedHyperplaneFrame K F k)
    (d : RepresentedHyperplaneDirection K F k) :
    RepresentedHyperplaneDirection.ofFrame (K := K) (F := F) frame = d ↔
      PlowDimRepresentedHyperplaneFrame.directionSubmodule (K := K) (F := F) frame = d.1 := by
  rw [RepresentedHyperplaneDirection.eq_iff_dir_eq]
  rfl

omit [Fintype K] [Fintype F] in
/-- If the base point lies in `d`'s submodule and the frame spans `d`, then the
base-`b` flat's carrier is exactly `d`'s submodule (the base coset is trivial). -/
theorem flatOfBaseFrame_carrier_eq_of_mem (d : RepresentedHyperplaneDirection K F k)
    (b : ManifoldAmbient F (k + 1)) (hb : b ∈ d.1)
    (frame : PlowDimRepresentedHyperplaneFrame K F k)
    (hf : PlowDimRepresentedHyperplaneFrame.directionSubmodule (K := K) (F := F) frame = d.1) :
    (flatOfBaseFrame (K := K) (F := F) (k := k) b frame).carrier =
      (d.1 : Set (ManifoldAmbient F (k + 1))) := by
  rw [SubfieldAffineFlat.carrier_eq_base_add_directionFSubmodule]
  show (fun v => b + v) ''
      ((PlowDimRepresentedHyperplaneFrame.directionSubmodule (K := K) (F := F) frame :
        Set (ManifoldAmbient F (k + 1)))) = _
  rw [hf]
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact d.1.add_mem hb hv
  · intro hx
    exact ⟨x - b, d.1.sub_mem hx hb, by ring⟩

/-- The subfield affine flats with the same carrier as the base-`0` flat of a frame `fd`
spanning `d` correspond to pairs of a frame spanning `d` and a point of `d`'s submodule.
This is the decomposition used in the frame-multiplicity count `frameFiber_card_const`. -/
def carrierFiberEquiv (d : RepresentedHyperplaneDirection K F k)
    (fd : PlowDimRepresentedHyperplaneFrame K F k)
    (hfd : PlowDimRepresentedHyperplaneFrame.directionSubmodule (K := K) (F := F) fd = d.1) :
    {r : SubfieldAffineFlat K F k (k + 1) //
        r.carrier = (flatOfBaseFrame (K := K) (F := F) (k := k) 0 fd).carrier} ≃
      RepresentedHyperplaneDirectionFrameFiber (K := K) (F := F) (k := k) d ×
        (d.1 : Submodule F (ManifoldAmbient F (k + 1))) where
  toFun r :=
    have hsd :
        (flatOfBaseFrame (K := K) (F := F) (k := k) 0 fd).carrier =
          (d.1 : Set (ManifoldAmbient F (k + 1))) :=
      flatOfBaseFrame_carrier_eq_of_mem d 0 d.1.zero_mem fd hfd
    have hrc : r.1.carrier = (d.1 : Set (ManifoldAmbient F (k + 1))) := r.2.trans hsd
    have hdir : r.1.directionFSubmodule = d.1 := by
      have h2 := SubfieldAffineFlat.directionFSubmodule_eq_of_carrier_eq r.1 _ r.2
      rw [h2]
      show (flatOfBaseFrame (K := K) (F := F) (k := k) 0 fd).directionFSubmodule = d.1
      exact hfd
    have hbase : r.1.base ∈ d.1 := by
      have hb : r.1.base ∈ r.1.carrier := r.1.base_mem_carrier
      rw [hrc] at hb
      exact hb
    (⟨⟨r.1.direction, r.1.independent⟩,
        (ofFrame_eq_iff_directionSubmodule _ d).2 hdir⟩,
      ⟨r.1.base, hbase⟩)
  invFun p :=
    ⟨flatOfBaseFrame (K := K) (F := F) (k := k) p.2.1 p.1.1, by
      rw [flatOfBaseFrame_carrier_eq_of_mem d p.2.1 p.2.2 p.1.1
            ((ofFrame_eq_iff_directionSubmodule _ d).1 p.1.2),
          flatOfBaseFrame_carrier_eq_of_mem d 0 d.1.zero_mem fd hfd]⟩
  left_inv := by rintro ⟨r, hr⟩; rfl
  right_inv := by rintro ⟨⟨frame, hframe⟩, ⟨b, hb⟩⟩; rfl

omit [Fintype K] in
/-- The submodule of a represented direction has cardinality `|F| ^ k`
(codimension-one frame, `finrank = k`), independent of the direction. -/
theorem directionSubmodule_card (d : RepresentedHyperplaneDirection K F k) :
    @Fintype.card (d.1 : Submodule F (ManifoldAmbient F (k + 1))) (Fintype.ofFinite _) =
      Fintype.card F ^ k := by
  classical
  let : Fintype (d.1 : Submodule F (ManifoldAmbient F (k + 1))) := Fintype.ofFinite _
  rw [Module.card_eq_pow_finrank (K := F)
    (V := (d.1 : Submodule F (ManifoldAmbient F (k + 1))))]
  congr 1
  rcases d.2 with ⟨frame, hframe⟩
  rw [← hframe]
  exact frame.directionSubmodule_finrank (K := K) (F := F)

/--
**§4 frame multiplicity uniformity (Prop 4.1), submodule form.** Every
represented direction is spanned by the same number of ordered represented frames.

Proof: for any direction `d`, the carrier-fiber of its base-`0` flat
(`{r // r.carrier = base0.carrier}`) is equivalent to `frame fiber × d.1`
(`carrierFiberEquiv`). The carrier-fiber count is the GL-orbit constant `T(k)`
(`SubfieldAffineFlat.exists_frameMultiplicity_const`), and `|d.1| = |F| ^ k`
is independent of `d` (`directionSubmodule_card`). Hence
`card(frame fiber d) * |F| ^ k = T` for every `d`, and cancelling the positive
factor `|F| ^ k` makes the frame count constant. -/
theorem frameFiber_card_const (d e : RepresentedHyperplaneDirection K F k) :
    Fintype.card (RepresentedHyperplaneDirectionFrameFiber (K := K) (F := F) (k := k) d) =
      Fintype.card (RepresentedHyperplaneDirectionFrameFiber (K := K) (F := F) (k := k) e) := by
  classical
  let : Fintype (SubfieldAffineFlat K F k (k + 1)) :=
    SubfieldAffineFlat.fintypeOfFiniteFields (K := K) (F := F) (k := k) (m := k + 1)
  obtain ⟨T, hT⟩ :=
    SubfieldAffineFlat.exists_frameMultiplicity_const (K := K) (F := F) k (k + 1)
  have key : ∀ d' : RepresentedHyperplaneDirection K F k,
      Fintype.card (RepresentedHyperplaneDirectionFrameFiber (K := K) (F := F) (k := k) d')
        * Fintype.card F ^ k = T := by
    intro d'
    let : Fintype (d'.1 : Submodule F (ManifoldAmbient F (k + 1))) := Fintype.ofFinite _
    have hfd :
        PlowDimRepresentedHyperplaneFrame.directionSubmodule (K := K) (F := F) d'.2.choose =
          d'.1 :=
      d'.2.choose_spec
    calc
      Fintype.card (RepresentedHyperplaneDirectionFrameFiber (K := K) (F := F) (k := k) d')
            * Fintype.card F ^ k
          = Fintype.card (RepresentedHyperplaneDirectionFrameFiber (K := K) (F := F) (k := k) d')
              * Fintype.card (d'.1 : Submodule F (ManifoldAmbient F (k + 1))) := by
            rw [directionSubmodule_card (K := K) (F := F) d']
      _ = Fintype.card {r : SubfieldAffineFlat K F k (k + 1) //
            r.carrier = (flatOfBaseFrame (K := K) (F := F) (k := k) 0 d'.2.choose).carrier} := by
            rw [← Fintype.card_prod]
            exact (Fintype.card_congr
              (carrierFiberEquiv (K := K) (F := F) (k := k) d' d'.2.choose hfd)).symm
      _ = @Fintype.card {r : SubfieldAffineFlat K F k (k + 1) //
            r.carrier = (flatOfBaseFrame (K := K) (F := F) (k := k) 0 d'.2.choose).carrier}
            (SubfieldAffineFlat.frameRepresentationsFintype _) :=
            Fintype.card_congr (Equiv.refl _)
      _ = T := hT _
  have hpos : 0 < Fintype.card F ^ k := pow_pos Fintype.card_pos k
  exact Nat.eq_of_mul_eq_mul_right hpos (by rw [key d, key e])

omit [Fintype K] [Fintype F] in
/-- The frame/base fiber over `d` is the product of the frame fiber and the free
ambient base point. -/
def representedHyperplaneDirectionFrameBaseFiberEquivProd
    (d : RepresentedHyperplaneDirection K F k) :
    RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := k) d ≃
      RepresentedHyperplaneDirectionFrameFiber (K := K) (F := F) (k := k) d ×
        ManifoldAmbient F (k + 1) where
  toFun x := (⟨x.1.1, x.2⟩, x.1.2)
  invFun y := ⟨(y.1.1, y.2), y.1.2⟩
  left_inv := by rintro ⟨⟨f, b⟩, hf⟩; rfl
  right_inv := by rintro ⟨⟨f, hf⟩, b⟩; rfl

/-- **§4 frame/base fiber uniformity (Prop 4.2).**  All frame/base fibers are
equinumerous (the base point ranges freely, the frame count is uniform). -/
theorem frameBaseFiber_card_const (d e : RepresentedHyperplaneDirection K F k) :
    Fintype.card (RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := k) d) =
      Fintype.card (RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := k) e) := by
  classical
  have split : ∀ d' : RepresentedHyperplaneDirection K F k,
      Fintype.card (RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := k) d') =
        Fintype.card (RepresentedHyperplaneDirectionFrameFiber (K := K) (F := F) (k := k) d') *
          Fintype.card (ManifoldAmbient F (k + 1)) := by
    intro d'
    rw [← Fintype.card_prod]
    exact Fintype.card_congr
      (representedHyperplaneDirectionFrameBaseFiberEquivProd (K := K) (F := F) (k := k) d')
  rw [split d, split e, frameFiber_card_const (K := K) (F := F) (k := k) d e]

/-- The standard direction's frame/base fiber is nonempty (it contains the
standard frame with base `0`). -/
instance instNonemptyRepresentedHyperplaneDirectionFrameBaseFiberStandard :
    Nonempty (RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := k)
      (RepresentedHyperplaneDirection.standard (K := K) (F := F) (k := k))) := by
  classical
  refine ⟨⟨(?_, 0), ?_⟩⟩
  · exact ⟨(plowDimStandardRepresentedHyperplane (K := K) (F := F) (k := k)).direction,
      (plowDimStandardRepresentedHyperplane (K := K) (F := F) (k := k)).independent⟩
  · rfl

/-- The common finite slice type for the represented frame/base fibers: the
frame/base fiber cardinality of the standard direction (uniform across all
directions by `frameBaseFiber_card_const`). -/
abbrev RepresentedHyperplaneCommonSlice (K F : Type*) [Field K] [Field F] [Algebra K F]
    (k : ℕ) [Fintype K] [Fintype F] : Type :=
  Fin (Fintype.card (RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := k)
    (RepresentedHyperplaneDirection.standard (K := K) (F := F) (k := k))))

/-- Per-direction equivalence from the frame/base fiber to the common slice
(`frameBaseFiber_card_const` provides the cardinality equality). -/
noncomputable def representedHyperplaneCommonSliceEquiv
    (d : RepresentedHyperplaneDirection K F k) :
    RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := k) d ≃
      RepresentedHyperplaneCommonSlice K F k := by
  classical
  exact Fintype.equivFinOfCardEq
    (frameBaseFiber_card_const (K := K) (F := F) (k := k) d _)

/--
Given equivalences of every frame/base fiber with one `Slice` type, the decomposition by
direction becomes an equivalence of represented hyperplane indices with
`RepresentedHyperplaneDirection K F k × Slice`, the product parameterization of the
large-clique candidate theorems.
-/
def plowDimRepresentedHyperplaneIndexEquivDirectionProduct
    (sliceEquiv :
      ∀ d : RepresentedHyperplaneDirection K F k,
        RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := k) d ≃ Slice) :
    PlowDimRepresentedHyperplaneIndex K F k ≃
      RepresentedHyperplaneDirection K F k × Slice :=
  (plowDimRepresentedHyperplaneIndexEquivDirectionFrameBaseFiber
    (K := K) (F := F) (k := k)).trans
    { toFun := fun data => (data.1, sliceEquiv data.1 data.2)
      invFun := fun data => ⟨data.1, (sliceEquiv data.1).symm data.2⟩
      left_inv := by
        intro data
        rcases data with ⟨d, fiber⟩
        simp
      right_inv := by
        intro data
        rcases data with ⟨d, s⟩
        simp }

namespace ComponentLargeClique

/--
The large-clique candidate theorem
`representedHyperplane_largeCliqueCandidateProvider_with_degree` with the directions
specialized to `RepresentedHyperplaneDirection` and the direction map `dir`.

For every large part `i` of the component partition (density threshold `δPair / 4`)
there is a polynomial `P` satisfying `CandidateDegreeBound k d0` that explains every
index `h` of that part (`plowDimFixedCoreSection8PairExplains`).
-/
theorem representedHyperplane_largeCliqueCandidateProvider_with_degree_directionQuotient
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    [DecidableEq (PlowDimRepresentedHyperplaneIndex K F k)]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest]
    (vertexEquiv :
      PlowDimRepresentedHyperplaneIndex K F k ≃
        RepresentedHyperplaneDirection K F k × Slice)
    {Efinal :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop}
    {δPair : ℝ}
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (targetPoly :
      RepresentedHyperplaneDirection K F k × Slice →
        MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F)
    (toAmbient :
      MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F →
        MvPolynomial (Fin (k + 1)) F)
    (degree_toAmbient :
      ∀ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F,
        Q.totalDegree ≤ 2 * polyDeg →
          CandidateDegreeBound
            (F := F) k d0 (toAmbient Q))
    (explains_toPairExplains :
      ∀ (Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F)
        (h : PlowDimRepresentedHyperplaneIndex K F k),
        largeCliquePolynomialExplains (Rest := Rest) targetPoly Q (vertexEquiv h) →
          plowDimFixedCoreSection8PairExplains
            (K := K) (F := F) (k := k) localPolynomial (toAmbient Q) h)
    (Consistent :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop)
    (hsymmConsistent :
      ∀ u v : PlowDimRepresentedHyperplaneIndex K F k,
        Consistent u v → Consistent v u)
    (hlargeCliqueThreshold :
      ((2 * polyDeg : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card (RepresentedHyperplaneDirection K F k) : ℝ) < δPair / 4)
    (hdata :
      ∀ i : Finset (PlowDimRepresentedHyperplaneIndex K F k),
        i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
          (∀ u v : RepresentedHyperplaneDirection K F k × Slice,
            u ∈ i.image vertexEquiv.toEmbedding →
              v ∈ i.image vertexEquiv.toEmbedding →
                u ≠ v → Consistent (vertexEquiv.symm u) (vertexEquiv.symm v)) →
            Nonempty (SelectedRichTransverseFamilies.CoordinateAgreementSource
              (K := F) (V := ManifoldAmbient F (k + 1)) (Rest := Rest)
              (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k))
              (i.image vertexEquiv.toEmbedding) polyDeg targetPoly))
    (R :
      ComponentGraphPartitionResult
        (offDiagonalRelation Consistent) Efinal α) :
    ∀ i : Finset (PlowDimRepresentedHyperplaneIndex K F k),
      i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
        ∃ P : MvPolynomial (Fin (k + 1)) F,
          CandidateDegreeBound
            (F := F) k d0 P ∧
            ∀ h : PlowDimRepresentedHyperplaneIndex K F k,
              graphComponentPart Efinal h = i →
                plowDimFixedCoreSection8PairExplains
                  (K := K) (F := F) (k := k) localPolynomial P h := by
  exact
    representedHyperplane_largeCliqueCandidateProvider_with_degree
      (K := K) (F := F) (Ambient := ManifoldAmbient F (k + 1))
      (Direction := RepresentedHyperplaneDirection K F k) (Slice := Slice)
      (Rest := Rest) (k := k) (d0 := d0) (polyDeg := polyDeg)
      vertexEquiv
      (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k))
      localPolynomial targetPoly toAmbient degree_toAmbient explains_toPairExplains
      Consistent hsymmConsistent hlargeCliqueThreshold hdata R

/--
The Lemma 7.3 version of the large-clique candidate theorem, with the directions
specialized to `RepresentedHyperplaneDirection`.

For every large part `i` of the component partition (density threshold `δPair / 4`)
there is a polynomial `P` satisfying `CandidateDegreeBound k d0` that explains every
index of that part. Unlike
`representedHyperplane_largeCliqueCandidateProvider_with_degree_directionQuotient`, which
uses `CoordinateAgreementSource` (whose `target_cuts` requirement is stronger than the
paper provides), the candidate for each large part comes from the quotient-target models
`CliqueLemma73QuotientModel` of Lemma 7.3 (hypothesis `models`). The codimension-one and
injectivity hypotheses on the directions are `dir_codim_one` and `dir_injective`.
-/
theorem representedHyperplane_largeCliqueCandidateProvider_with_degree_directionQuotient_lemma73
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    [DecidableEq (PlowDimRepresentedHyperplaneIndex K F k)]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest]
    (vertexEquiv :
      PlowDimRepresentedHyperplaneIndex K F k ≃
        RepresentedHyperplaneDirection K F k × Slice)
    {Efinal :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop}
    {δPair : ℝ}
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (rep : RepresentedHyperplaneDirection K F k × Slice → ManifoldAmbient F (k + 1))
    -- `rep` is passed to the models curried, as `fun d s => rep (d, s)`.
    (targetPoly :
      RepresentedHyperplaneDirection K F k × Slice →
        MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F)
    (toAmbient :
      MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F →
        MvPolynomial (Fin (k + 1)) F)
    (degree_toAmbient :
      ∀ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F,
        Q.totalDegree ≤ 2 * polyDeg →
          CandidateDegreeBound
            (F := F) k d0 (toAmbient Q))
    (explains_toPairExplains :
      ∀ (Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F)
        (h : PlowDimRepresentedHyperplaneIndex K F k),
        largeCliquePolynomialExplains (Rest := Rest) targetPoly Q (vertexEquiv h) →
          plowDimFixedCoreSection8PairExplains
            (K := K) (F := F) (k := k) localPolynomial (toAmbient Q) h)
    (Consistent :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop)
    (hsymmConsistent :
      ∀ u v : PlowDimRepresentedHyperplaneIndex K F k,
        Consistent u v → Consistent v u)
    (hlargeCliqueThreshold :
      ((2 * polyDeg : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card (RepresentedHyperplaneDirection K F k) : ℝ) < δPair / 4)
    (models :
      ∀ i : Finset (PlowDimRepresentedHyperplaneIndex K F k),
        i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
          ∀ F' : SelectedRichTransverseFamilies
            (K := F) (V := ManifoldAmbient F (k + 1))
            (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k))
            (i.image vertexEquiv.toEmbedding) (2 * polyDeg),
            SelectedRichTransverseFamilies.CliqueLemma73QuotientModel
              (K := F) (V := ManifoldAmbient F (k + 1)) (Rest := Rest) F'
              (fun d s => rep (d, s)) targetPoly
              (representedHyperplaneProductGraph (K := K) (F := F) (k := k)
                vertexEquiv Consistent))
    (R :
      ComponentGraphPartitionResult
        (offDiagonalRelation Consistent) Efinal α) :
    ∀ i : Finset (PlowDimRepresentedHyperplaneIndex K F k),
      i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
        ∃ P : MvPolynomial (Fin (k + 1)) F,
          CandidateDegreeBound
            (F := F) k d0 P ∧
            ∀ h : PlowDimRepresentedHyperplaneIndex K F k,
              graphComponentPart Efinal h = i →
                plowDimFixedCoreSection8PairExplains
                  (K := K) (F := F) (k := k) localPolynomial P h := by
  exact
    representedHyperplane_largeCliqueCandidateProvider_with_degree_lemma73
      (K := K) (F := F) (Ambient := ManifoldAmbient F (k + 1))
      (Direction := RepresentedHyperplaneDirection K F k) (Slice := Slice)
      (Rest := Rest) (k := k) (d0 := d0) (polyDeg := polyDeg)
      vertexEquiv
      (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k))
      (RepresentedHyperplaneDirection.dir_codim_one (K := K) (F := F) (k := k))
      (RepresentedHyperplaneDirection.dir_injective (K := K) (F := F) (k := k))
      localPolynomial (fun d s => rep (d, s)) targetPoly toAmbient degree_toAmbient
      explains_toPairExplains Consistent hsymmConsistent hlargeCliqueThreshold
      models R

end ComponentLargeClique

end

end
end PCP.MRLowDegree
