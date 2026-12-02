import PCP.MRLowDegree.Section8.Carrier.Vertex

/-!
# Carrier vertices as direction fibers

The large-clique argument of Lemma 7.3 of Moshkovitz–Raz, *Sub-constant error low degree
test of almost-linear size*, is stated for affine hyperplanes, i.e. for point sets.  A
*carrier vertex* (`PlowDimFixedCoreSection8CarrierVertex`) is such a point set, the carrier of
some represented hyperplane; two represented hyperplanes with the same carrier give the same
carrier vertex.  This file decomposes carrier vertices by direction, as the represented
hyperplanes are decomposed into a direction and a frame/base fiber.

## Main results

* `representativeBase_sub_not_mem_direction_of_ne`: two distinct carriers in the same
  direction fiber have chosen representatives whose difference is not in that direction.
  For representations this can fail, since two distinct frame/base labels may describe the
  same affine coset.
* `carrierDirectionFiberEquivQuotient`, `carrierDirectionFiber_card_eq_cardF`: the carriers in
  direction `d` are in bijection with the `|F|` cosets of `d.dir`.
* `plowDimCarrierVertexEquivDirectionProduct`: carrier vertices as `Direction × Slice`.
* `carrier_eq_base_add_dir_of_ofIndex_eq_product_symm`: the carrier of a selected node as a
  coset of its direction.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k : ℕ}

/-- The carrier vertices whose represented quotient direction is `d`. -/
abbrev PlowDimFixedCoreSection8CarrierDirectionFiber
    (d : RepresentedHyperplaneDirection K F k) :=
  {V : PlowDimFixedCoreSection8CarrierVertex K F k //
    PlowDimFixedCoreSection8CarrierVertex.direction
      (K := K) (F := F) (k := k) V = d}

namespace PlowDimFixedCoreSection8CarrierDirectionFiber

instance instFintype
    (d : RepresentedHyperplaneDirection K F k) :
    Fintype (PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := k) d) := by
  classical
  infer_instance

instance instDecidableEq
    (d : RepresentedHyperplaneDirection K F k) :
    DecidableEq (PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := k) d) := by
  classical
  infer_instance

end PlowDimFixedCoreSection8CarrierDirectionFiber

/--
Decomposition of carrier vertices by quotient direction: a carrier vertex is a direction `d`
together with an element of the fiber over `d`.

Unlike the represented frame/base product, the fiber identifies labels whose affine carriers
are equal.
-/
def plowDimFixedCoreSection8CarrierVertexEquivDirectionFiber :
    PlowDimFixedCoreSection8CarrierVertex K F k ≃
      Σ d : RepresentedHyperplaneDirection K F k,
        PlowDimFixedCoreSection8CarrierDirectionFiber
          (K := K) (F := F) (k := k) d where
  toFun V :=
    ⟨PlowDimFixedCoreSection8CarrierVertex.direction
        (K := K) (F := F) (k := k) V,
      ⟨V, rfl⟩⟩
  invFun data := data.2.1
  left_inv := by
    intro V
    rfl
  right_inv := by
    rintro ⟨d, V, hV⟩
    cases hV
    rfl

namespace PlowDimFixedCoreSection8CarrierDirectionFiber

/-- The chosen represented index of a carrier in a fixed direction fiber. -/
def representativeIndex
    (d : RepresentedHyperplaneDirection K F k)
    (V : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := k) d) :
    PlowDimRepresentedHyperplaneIndex K F k :=
  PlowDimFixedCoreSection8CarrierVertex.representative
    (K := K) (F := F) (k := k) V.1

/-- The base point of the chosen represented index of a carrier in a fixed direction fiber;
it lies on the carrier (`representativeBase_mem_carrier`). -/
def representativeBase
    (d : RepresentedHyperplaneDirection K F k)
    (V : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := k) d) :
    ManifoldAmbient F (k + 1) :=
  (plowDimFixedCoreSection8Hyperplane
    (K := K) (F := F)
    (representativeIndex (K := K) (F := F) (k := k) d V)).base

omit [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem representativeIndex_direction
    (d : RepresentedHyperplaneDirection K F k)
    (V : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := k) d) :
    RepresentedHyperplaneDirection.ofIndex
        (K := K) (F := F) (k := k)
        (representativeIndex (K := K) (F := F) (k := k) d V) = d := by
  exact V.2

omit [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem representativeBase_mem_carrier
    (d : RepresentedHyperplaneDirection K F k)
    (V : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := k) d) :
    representativeBase (K := K) (F := F) (k := k) d V ∈ V.1.1 := by
  change
    (plowDimFixedCoreSection8Hyperplane
      (K := K) (F := F)
      (representativeIndex (K := K) (F := F) (k := k) d V)).base ∈ V.1.1
  rw [← PlowDimFixedCoreSection8CarrierVertex.carrier_representative
    (K := K) (F := F) (k := k) V.1]
  exact
    (plowDimFixedCoreSection8Hyperplane
      (K := K) (F := F)
      (representativeIndex (K := K) (F := F) (k := k) d V)).base_mem_carrier

omit [DecidableEq F] [Fintype Fˣ] in
/-- The chosen representative's affine direction carrier is the fixed fiber direction. -/
theorem representative_directionCarrier_eq_dir
    (d : RepresentedHyperplaneDirection K F k)
    (V : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := k) d) :
    (plowDimFixedCoreSection8Hyperplane
      (K := K) (F := F)
      (representativeIndex (K := K) (F := F) (k := k) d V)).directionCarrier =
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) d := by
  calc
    (plowDimFixedCoreSection8Hyperplane
        (K := K) (F := F)
        (representativeIndex (K := K) (F := F) (k := k) d V)).directionCarrier =
        (plowDimFixedCoreSection8Hyperplane
          (K := K) (F := F)
          (representativeIndex (K := K) (F := F) (k := k) d V)).largeDirectionSubmodule
            (K := K) (F := F) := by
          rw [SubfieldAffineFlat.directionCarrier_eq_largeDirectionSubmodule]
    _ = RepresentedHyperplaneDirection.dir
          (K := K) (F := F) (k := k)
          (RepresentedHyperplaneDirection.ofIndex
            (K := K) (F := F) (k := k)
            (representativeIndex (K := K) (F := F) (k := k) d V)) := by
          exact
            congrArg
              (fun W : Submodule F (ManifoldAmbient F (k + 1)) =>
                (W : Set (ManifoldAmbient F (k + 1))))
              (plowDimRepresentedHyperplaneDirectionSubmodule_eq_ofIndex
                (K := K) (F := F)
                (representativeIndex (K := K) (F := F) (k := k) d V))
    _ = RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) d := by
          rw [representativeIndex_direction]

omit [DecidableEq F] [Fintype Fˣ] in
/-- The `F`-direction submodule of the chosen representative is the fiber
direction submodule. -/
theorem representative_directionFSubmodule_eq_dir
    (d : RepresentedHyperplaneDirection K F k)
    (V : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := k) d) :
    (plowDimFixedCoreSection8Hyperplane
      (K := K) (F := F)
      (representativeIndex (K := K) (F := F) (k := k) d V)).directionFSubmodule =
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) d := by
  apply SetLike.coe_injective
  rw [← SubfieldAffineFlat.directionCarrier_eq_coe_directionFSubmodule]
  exact representative_directionCarrier_eq_dir (K := K) (F := F) (k := k) d V

omit [DecidableEq F] [Fintype Fˣ] in
/-- The chosen representative's carrier is the coset
`representativeBase + d.dir`. -/
theorem carrier_representative_eq_base_add_dir
    (d : RepresentedHyperplaneDirection K F k)
    (V : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := k) d) :
    V.1.1 =
      (fun v => representativeBase (K := K) (F := F) (k := k) d V + v) ''
        (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) d :
          Set (ManifoldAmbient F (k + 1))) := by
  have hcar :
      (plowDimFixedCoreSection8Hyperplane
        (K := K) (F := F)
        (representativeIndex (K := K) (F := F) (k := k) d V)).carrier = V.1.1 :=
    PlowDimFixedCoreSection8CarrierVertex.carrier_representative
      (K := K) (F := F) (k := k) V.1
  rw [← hcar,
    SubfieldAffineFlat.carrier_eq_base_add_directionFSubmodule
      (plowDimFixedCoreSection8Hyperplane
        (K := K) (F := F)
        (representativeIndex (K := K) (F := F) (k := k) d V)),
    representative_directionFSubmodule_eq_dir (K := K) (F := F) (k := k) d V]
  rfl

omit [DecidableEq F] [Fintype Fˣ] in
/--
If the representative bases of two carriers in the same direction fiber differ by an element
of the direction, then the carriers are equal.
-/
theorem carrier_eq_of_representativeBase_sub_mem_direction
    (d : RepresentedHyperplaneDirection K F k)
    {U V : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := k) d}
    (hmem :
      representativeBase (K := K) (F := F) (k := k) d U -
          representativeBase (K := K) (F := F) (k := k) d V ∈
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) d) :
    U.1.1 = V.1.1 := by
  let HU :=
    plowDimFixedCoreSection8Hyperplane
      (K := K) (F := F)
      (representativeIndex (K := K) (F := F) (k := k) d U)
  let HV :=
    plowDimFixedCoreSection8Hyperplane
      (K := K) (F := F)
      (representativeIndex (K := K) (F := F) (k := k) d V)
  have hdirU :
      HU.directionCarrier =
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) d := by
    simpa [HU] using
      representative_directionCarrier_eq_dir
        (K := K) (F := F) (k := k) d U
  have hdirV :
      HV.directionCarrier =
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) d := by
    simpa [HV] using
      representative_directionCarrier_eq_dir
        (K := K) (F := F) (k := k) d V
  have hdir : HU.directionCarrier = HV.directionCarrier := by
    rw [hdirU, hdirV]
  have hxU :
      representativeBase (K := K) (F := F) (k := k) d U ∈ HU.carrier := by
    simpa [HU, representativeBase, representativeIndex] using
      HU.base_mem_carrier
  have hxV :
      representativeBase (K := K) (F := F) (k := k) d U ∈ HV.carrier := by
    have hsub :
        representativeBase (K := K) (F := F) (k := k) d U - HV.base ∈
          HV.directionCarrier := by
      change
        representativeBase (K := K) (F := F) (k := k) d U -
            representativeBase (K := K) (F := F) (k := k) d V ∈
          HV.directionCarrier
      rw [hdirV]
      exact hmem
    exact
      (SubfieldAffineFlat.mem_carrier_iff_sub_base_mem_directionCarrier
        HV
        (representativeBase (K := K) (F := F) (k := k) d U)).2 hsub
  have hcarrier : HU.carrier = HV.carrier :=
    SubfieldAffineFlat.carrier_eq_of_directionCarrier_eq_of_mem_inter
      (K := K) (F := F) hdir hxU hxV
  have hcarrier' :
      (plowDimFixedCoreSection8Hyperplane
        (K := K) (F := F)
        (representativeIndex (K := K) (F := F) (k := k) d U)).carrier =
        (plowDimFixedCoreSection8Hyperplane
          (K := K) (F := F)
          (representativeIndex (K := K) (F := F) (k := k) d V)).carrier := by
    simpa [HU, HV] using hcarrier
  simpa [representativeIndex] using hcarrier'

omit [DecidableEq F] [Fintype Fˣ] in
/--
Distinct carriers in the same direction fiber have representative bases that differ by an
element outside that direction.
-/
theorem representativeBase_sub_not_mem_direction_of_ne
    (d : RepresentedHyperplaneDirection K F k)
    {U V : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := k) d}
    (hne : U ≠ V) :
    representativeBase (K := K) (F := F) (k := k) d U -
        representativeBase (K := K) (F := F) (k := k) d V ∉
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) d := by
  intro hmem
  have hcarrier :
      U.1.1 = V.1.1 :=
    carrier_eq_of_representativeBase_sub_mem_direction
      (K := K) (F := F) (k := k) d hmem
  exact hne (Subtype.ext (Subtype.ext hcarrier))

omit [DecidableEq F] [Fintype Fˣ] in
/-- **Coset realizability.**  Every ambient base point `b` is the base of a
carrier vertex in direction `d`: namely the represented hyperplane built from a
frame spanning `d.dir` with base `b`.  Its carrier is the coset `b + d.dir`. -/
theorem exists_carrierVertex_carrier_eq_base_add_dir
    (d : RepresentedHyperplaneDirection K F k)
    (b : ManifoldAmbient F (k + 1)) :
    ∃ V : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := k) d,
      V.1.1 =
        (fun v => b + v) ''
          (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) d :
            Set (ManifoldAmbient F (k + 1))) := by
  classical
  obtain ⟨frame, hframe⟩ := d.2
  set H : PlowDimRepresentedHyperplane K F k :=
    frame.toRepresentedHyperplane (K := K) (F := F) b with hH
  set i : PlowDimRepresentedHyperplaneIndex K F k :=
    plowDimRepresentedHyperplaneEquivIndex (K := K) (F := F) (k := k) H with hi
  have hHi : plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i = H := by
    rw [plowDimFixedCoreSection8Hyperplane, plowDimRepresentedHyperplaneOfIndex, hi,
      Equiv.symm_apply_apply]
  -- The carrier of `H` is `b + frame.directionSubmodule = b + d.dir`.
  have hdirH : H.directionFSubmodule = RepresentedHyperplaneDirection.dir
      (K := K) (F := F) (k := k) d := by
    have : H.directionFSubmodule = frame.directionSubmodule (K := K) (F := F) := by
      apply SetLike.coe_injective
      rfl
    rw [this, RepresentedHyperplaneDirection.dir, hframe]
  have hcarH : H.carrier =
      (fun v => b + v) ''
        (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) d :
          Set (ManifoldAmbient F (k + 1))) := by
    rw [SubfieldAffineFlat.carrier_eq_base_add_directionFSubmodule H, hdirH]
    rfl
  -- The carrier vertex with this carrier.
  have hcarmem : ∃ j : PlowDimRepresentedHyperplaneIndex K F k,
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier = H.carrier :=
    ⟨i, by rw [hHi]⟩
  -- `ofIndex i = d`
  have hofIndex : RepresentedHyperplaneDirection.ofIndex
      (K := K) (F := F) (k := k) i = d := by
    rw [RepresentedHyperplaneDirection.eq_iff_dir_eq,
      RepresentedHyperplaneDirection.dir_ofIndex]
    have hframeOf : RepresentedHyperplaneDirection.frameOfIndex
        (K := K) (F := F) (k := k) i = frame := by
      rw [RepresentedHyperplaneDirection.frameOfIndex, hi,
        plowDimRepresentedHyperplaneIndexEquivFrameBase]
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      rw [hH]
      rfl
    rw [hframeOf, RepresentedHyperplaneDirection.dir, hframe]
  refine ⟨⟨⟨H.carrier, hcarmem⟩, ?_⟩, hcarH⟩
  -- Its direction is `d`.
  have hdir := PlowDimFixedCoreSection8CarrierVertex.direction_eq_of_index
    (K := K) (F := F) (k := k) (V := ⟨H.carrier, hcarmem⟩) (i := i) (by rw [hHi])
  rw [hdir, hofIndex]

omit [DecidableEq F] [Fintype Fˣ] in
/-- The coset class (in `ambient ⧸ d.dir`) of a carrier vertex equals the class
of any point of its carrier; in particular the class of its `representativeBase`. -/
theorem representativeBase_quotient_mk_eq_of_mem
    (d : RepresentedHyperplaneDirection K F k)
    (V : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := k) d)
    {b : ManifoldAmbient F (k + 1)}
    (hb : b ∈ V.1.1) :
    (Submodule.Quotient.mk
        (representativeBase (K := K) (F := F) (k := k) d V) :
      ManifoldAmbient F (k + 1) ⧸
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) d) =
      Submodule.Quotient.mk b := by
  rw [Submodule.Quotient.eq]
  -- `b` lies in `V.1.1 = representativeBase V + d.dir`, so `representativeBase V - b ∈ d.dir`.
  rw [carrier_representative_eq_base_add_dir (K := K) (F := F) (k := k) d V] at hb
  obtain ⟨v, hv, hvb⟩ := hb
  simp only at hvb
  have hrep : representativeBase (K := K) (F := F) (k := k) d V - b = -v := by
    rw [← hvb]; abel
  rw [hrep]
  exact Submodule.neg_mem _ hv

/-- **Carrier fiber ≃ coset space.**  The carriers in direction `d` are in
bijection with the cosets of `d.dir` (sending a carrier to the coset class of its
representative base). -/
noncomputable def carrierDirectionFiberEquivQuotient
    (d : RepresentedHyperplaneDirection K F k) :
    PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := k) d ≃
      (ManifoldAmbient F (k + 1) ⧸
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) d) := by
  classical
  refine Equiv.ofBijective
    (fun V => Submodule.Quotient.mk
      (representativeBase (K := K) (F := F) (k := k) d V)) ⟨?_, ?_⟩
  · -- injective
    intro U V hUV
    rw [Submodule.Quotient.eq] at hUV
    have hcarrier : U.1.1 = V.1.1 :=
      carrier_eq_of_representativeBase_sub_mem_direction
        (K := K) (F := F) (k := k) d hUV
    exact Subtype.ext (Subtype.ext hcarrier)
  · -- surjective
    intro q
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨V, hV⟩ :=
      exists_carrierVertex_carrier_eq_base_add_dir
        (K := K) (F := F) (k := k) d b
    refine ⟨V, ?_⟩
    have hbmem : b ∈ V.1.1 := by
      rw [hV]
      exact ⟨0, Submodule.zero_mem _, by simp⟩
    exact representativeBase_quotient_mk_eq_of_mem
      (K := K) (F := F) (k := k) d V hbmem

omit [DecidableEq F] [Fintype Fˣ] in
/-- **Carrier fiber size.**  The carrier fiber over a direction `d` has
cardinality `|F|`: the carriers in direction `d` are exactly the `|F|` cosets of
the codimension-one submodule `d.dir`. -/
theorem carrierDirectionFiber_card_eq_cardF
    (d : RepresentedHyperplaneDirection K F k) :
    Fintype.card (PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := k) d) = Fintype.card F := by
  classical
  let : Fintype (ManifoldAmbient F (k + 1) ⧸
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) d) :=
    Fintype.ofFinite _
  rw [Fintype.card_congr
    (carrierDirectionFiberEquivQuotient (K := K) (F := F) (k := k) d)]
  rw [Module.card_eq_pow_finrank (K := F)
    (V := ManifoldAmbient F (k + 1) ⧸
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) d),
    RepresentedHyperplaneDirection.dir_codim_one (K := K) (F := F) (k := k) d, pow_one]

omit [DecidableEq F] [Fintype Fˣ] in
/-- **Carrier fiber uniformity.**  All carrier fibers have the same cardinality (`|F|`
cosets each).  This is the carrier analogue of `frameBaseFiber_card_const`. -/
theorem carrierDirectionFiber_card_const
    (d e : RepresentedHyperplaneDirection K F k) :
    Fintype.card (PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := k) d) =
      Fintype.card (PlowDimFixedCoreSection8CarrierDirectionFiber
        (K := K) (F := F) (k := k) e) := by
  rw [carrierDirectionFiber_card_eq_cardF (K := K) (F := F) (k := k) d,
    carrierDirectionFiber_card_eq_cardF (K := K) (F := F) (k := k) e]

omit [DecidableEq F] [Fintype Fˣ] in
/-- **Carrier-faithfulness.**  The map sending a carrier vertex in
direction `d` to its underlying carrier set is injective: distinct slices
describe distinct affine cosets. -/
theorem carrierSlice_carrier_injective
    (d : RepresentedHyperplaneDirection K F k) :
    Function.Injective
      (fun V : PlowDimFixedCoreSection8CarrierDirectionFiber
        (K := K) (F := F) (k := k) d => V.1.1) := by
  intro U V hUV
  exact Subtype.ext (Subtype.ext hUV)

end PlowDimFixedCoreSection8CarrierDirectionFiber

/-! ## Common carrier slice type

The carrier fibers over all directions are equinumerous (`|F|` cosets each,
`carrierDirectionFiber_card_const`).  We fix a single common finite slice
type together with per-direction equivalences to it, mirroring
`RepresentedHyperplaneCommonSlice`. -/

/-- The common finite carrier-slice type: `Fin |F|`.  Every carrier fiber has
this many elements (`carrierDirectionFiber_card_eq_cardF`). -/
abbrev PlowDimFixedCoreSection8CarrierCommonSlice
    (K F : Type*) [Field K] [Field F] [Algebra K F]
    [Fintype K] [Fintype F] (_k : ℕ) : Type :=
  Fin (Fintype.card F)

omit [Fintype Fˣ] in
/-- Per-direction equivalence from the carrier fiber to the common carrier slice
(`carrierDirectionFiber_card_eq_cardF` supplies the cardinality). -/
noncomputable def plowDimFixedCoreSection8CarrierCommonSliceEquiv
    (d : RepresentedHyperplaneDirection K F k) :
    PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := k) d ≃
      PlowDimFixedCoreSection8CarrierCommonSlice K F k := by
  classical
  exact Fintype.equivFinOfCardEq
    (PlowDimFixedCoreSection8CarrierDirectionFiber.carrierDirectionFiber_card_eq_cardF
      (K := K) (F := F) (k := k) d)

/-! ## Carrier-faithful direction product

Once the carrier fibers are identified with one common `Slice` type, carrier vertices become
`Direction × Slice`.  Unlike the represented frame/base product, the slice here
is carrier-faithful (`slice ↦ carrier` is injective on each fiber). -/

/-- Carrier vertices decompose as `Direction × Slice` once the
per-direction carrier fibers are normalized to a common `Slice` type. -/
def plowDimCarrierVertexEquivDirectionProduct
    {Slice : Type*}
    (sliceEquiv :
      ∀ d : RepresentedHyperplaneDirection K F k,
        PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := k) d ≃ Slice) :
    PlowDimFixedCoreSection8CarrierVertex K F k ≃
      RepresentedHyperplaneDirection K F k × Slice :=
  (plowDimFixedCoreSection8CarrierVertexEquivDirectionFiber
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

omit [DecidableEq F] [Fintype Fˣ] in
/-- The carrier set decoded by `(d, a)` has direction `d`: its
`directionFSubmodule` is `d.dir`.  This is the carrier analogue of
`representative_directionCarrier_eq_dir`. -/
theorem directionFSubmodule_carrierVertexEquivDirectionProduct_symm
    {Slice : Type*}
    (sliceEquiv :
      ∀ d : RepresentedHyperplaneDirection K F k,
        PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := k) d ≃ Slice)
    (d : RepresentedHyperplaneDirection K F k) (a : Slice) :
    (plowDimFixedCoreSection8Hyperplane
      (K := K) (F := F)
      (PlowDimFixedCoreSection8CarrierVertex.representative
        (K := K) (F := F) (k := k)
        ((plowDimCarrierVertexEquivDirectionProduct
          (K := K) (F := F) (k := k) sliceEquiv).symm (d, a)))).directionFSubmodule =
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) d := by
  -- The symm of the product equiv lands in the fiber over `d`, so its representative
  -- has direction `d`; apply `representative_directionFSubmodule_eq_dir`.
  set V : PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := k) d :=
    (sliceEquiv d).symm a with hV
  have hval :
      ((plowDimCarrierVertexEquivDirectionProduct
        (K := K) (F := F) (k := k) sliceEquiv).symm (d, a)) = V.1 := by
    rfl
  rw [hval]
  exact PlowDimFixedCoreSection8CarrierDirectionFiber.representative_directionFSubmodule_eq_dir
    (K := K) (F := F) (k := k) d V

omit [DecidableEq F] [Fintype Fˣ] in
/--
Carrier of a selected node identified with a product slice (proof of Lemma 7.3).

If `ofIndex node` is the carrier vertex represented by `(d, a)` in the
carrier-faithful product, then the carrier of `node` is the coset of `d.dir` through
the representative base of that fiber element.  This connects the identification of
`exists_node_map_of_selectedFamily` to the hypotheses of
`fraction_covered_of_transverse_data`.
-/
theorem carrier_eq_base_add_dir_of_ofIndex_eq_product_symm
    {Slice : Type*}
    (sliceEquiv :
      ∀ d : RepresentedHyperplaneDirection K F k,
        PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := k) d ≃ Slice)
    {d : RepresentedHyperplaneDirection K F k} {a : Slice}
    {node : PlowDimRepresentedHyperplaneIndex K F k}
    (hof :
      PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) node =
        (plowDimCarrierVertexEquivDirectionProduct
          (K := K) (F := F) (k := k) sliceEquiv).symm (d, a)) :
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) node).carrier =
      (fun v =>
          PlowDimFixedCoreSection8CarrierDirectionFiber.representativeBase
            (K := K) (F := F) (k := k) d ((sliceEquiv d).symm a) + v) ''
        (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) d :
          Set (ManifoldAmbient F (k + 1))) := by
  classical
  set V : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := k) d := (sliceEquiv d).symm a with hV
  have hprod :
      (plowDimCarrierVertexEquivDirectionProduct
          (K := K) (F := F) (k := k) sliceEquiv).symm (d, a) = V.1 := by
    rfl
  calc
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) node).carrier =
        V.1.1 := by
          change (PlowDimFixedCoreSection8CarrierVertex.ofIndex
            (K := K) (F := F) (k := k) node).1 = V.1.1
          rw [hof, hprod]
    _ =
      (fun v =>
          PlowDimFixedCoreSection8CarrierDirectionFiber.representativeBase
            (K := K) (F := F) (k := k) d V + v) ''
        (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) d :
          Set (ManifoldAmbient F (k + 1))) := by
          exact PlowDimFixedCoreSection8CarrierDirectionFiber.carrier_representative_eq_base_add_dir
            (K := K) (F := F) (k := k) d V
    _ =
      (fun v =>
          PlowDimFixedCoreSection8CarrierDirectionFiber.representativeBase
            (K := K) (F := F) (k := k) d ((sliceEquiv d).symm a) + v) ''
        (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) d :
          Set (ManifoldAmbient F (k + 1))) := by
          rw [hV]

end

end
end PCP.MRLowDegree
