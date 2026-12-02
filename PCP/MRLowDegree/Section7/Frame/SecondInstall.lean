import PCP.MRLowDegree.Section7.Carrier.FrameRealization
import PCP.MRLowDegree.Section7.Frame.ChartAlignment
import PCP.MRLowDegree.Section7.Frame.DualBasisChart

/-!
# Moshkovitz–Raz Lemma 7.3: placing the second family in the shared basis

Part of the formalization of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*, §7.3. An *install* is a represented hyperplane placed in the ambient
space as `indexOfFrameBase frame base`. In the proof of Lemma 7.3 both families are
described in one shared basis. The dual-basis chart `frameDualChart v _ w _ colEquiv`
(`PCP.MRLowDegree.Section7.Frame.DualBasisChart`) reads the inner coordinates as the
dual basis of the first-frame columns `v` (a basis of `dFirst.dir`) and the outer
coordinate as the `w`-coefficient (`w = y_k ∈ dSecond.dir \ dFirst.dir`). For the
along-line degree bound `second_alongLine_degree`, each second-family hyperplane `s'_j`
must be placed in the same basis: its `Fin.last n` line column must be `w`,
all its other columns must lie in `span F v = dFirst.dir`, and its base must have
zero `w`-coordinate.

This file builds, from `exists_alignedKRationalBlocks dFirst dSecond`, one shared
`K`-basis realizing both frames (`exists_sharedBasisFrames`):

* `firstFrame`: columns = a `Vshared` basis followed by a `VB` generator; their
  `F`-span is `dFirst.dir`;
* the transverse `w` = `embeddedSubfieldVector` of a `VA` generator
  (`w ∈ dSecond.dir`, `w ∉ dFirst.dir`, `w ∉ span F (firstFrame columns)`);
* `secondFrame`: columns = the same `Vshared` basis followed by the `VA`
  generator; so its last column embeds to `w`, its other columns lie in `Vshared ⊆
  dFirst.dir`, and its `F`-span is `dSecond.dir`.

`exists_secondFamilyInstall_sharedBasis` then gives, for each selected second
carrier `V`, a base with zero `w`-coordinate such that `s' := indexOfFrameBase secondFrame
base` has carrier `V`, and every transverse line of `s'` meets each first-family carrier.
-/

namespace PCP.MRLowDegree
section

open DHK
open PCP.MRLowDegree.PlowDimFixedCoreSection8CarrierDirectionFiber PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ]
variable {n : ℕ}

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
/-- The frame coordinate map sends the unit vector `e_i` to the embedded `i`-th frame
column. -/
theorem frameCoordinateLinearMap_single_eq_embedded
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1)) (i : Fin (n + 1)) :
    frameCoordinateLinearMap (K := K) (F := F) (n := n) frame (Pi.single i (1 : F)) =
      embeddedSubfieldVector (K := K) (F := F) (frame.1 i) := by
  funext j
  rw [frameCoordinateLinearMap_single]
  rfl

/-! ## The shared `K`-basis (both frames + transverse) -/

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
/--
**The shared `K`-basis realizing both frames** (proof of Lemma 7.3).

From the `K`-rational block decomposition `dFirst.dir = Vshared ⊕ VB`,
`dSecond.dir = Vshared ⊕ VA`, build the first frame (Vshared basis + VB
generator), the second frame (the same Vshared basis + VA generator), and the
transverse vector `w = embedded(VA generator)`.  The second frame's last column
embeds to `w`, its other columns lie in `dFirst.dir`, and `w ∉ span F (first
frame columns) = dFirst.dir`. -/
theorem exists_sharedBasisFrames
    {dFirst dSecond : RepresentedHyperplaneDirection K F (n + 1)} (hde : dFirst ≠ dSecond) :
    ∃ (firstFrame secondFrame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
      (w : ManifoldAmbient F (n + 1 + 1)),
      firstFrame.directionSubmodule (K := K) (F := F) =
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dFirst ∧
      secondFrame.directionSubmodule (K := K) (F := F) =
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dSecond ∧
      w ∉ Submodule.span F (Set.range (fun i =>
        embeddedSubfieldVector (K := K) (F := F) (firstFrame.1 i))) ∧
      w ∈ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dSecond ∧
      w ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dFirst ∧
      embeddedSubfieldVector (K := K) (F := F) (secondFrame.1 (Fin.last n)) = w ∧
      (∀ i : Fin (n + 1), i ≠ Fin.last n →
        embeddedSubfieldVector (K := K) (F := F) (secondFrame.1 i) ∈
          RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dFirst) ∧
      embeddedSubfieldVector (K := K) (F := F) (firstFrame.1 (Fin.last n)) ∉
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dSecond ∧
      (∀ i : Fin (n + 1), i ≠ Fin.last n →
        embeddedSubfieldVector (K := K) (F := F) (firstFrame.1 i) ∈
          RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dSecond) := by
  classical
  obtain ⟨Vshared, VB, VA, hVshared, hVBsup, hVAsup, hfshared, hfB, hfA, hdisjB, hdisjA⟩ :=
    exists_alignedKRationalBlocks (K := K) (F := F) (d := dFirst) (e := dSecond) hde
  obtain ⟨bS, hSind, hSsp⟩ := exists_basis_image_of_finrank_eq (K := K) Vshared hfshared
  obtain ⟨bvec, hbvec_ne, hbvec_sp⟩ := exists_spanning_vector_of_finrank_one (K := K) VB hfB
  obtain ⟨wvec, hwvec_ne, hwvec_sp⟩ := exists_spanning_vector_of_finrank_one (K := K) VA hfA
  have hbvec_in_VB : bvec ∈ VB := by
    rw [← hbvec_sp]; exact Submodule.mem_span_singleton_self bvec
  have hwvec_in_VA : wvec ∈ VA := by
    rw [← hwvec_sp]; exact Submodule.mem_span_singleton_self wvec
  -- first frame columns: Fin.snoc bS bvec
  set frameDcols : Fin (n + 1) → (ManifoldAmbient K (n + 1 + 1)) := Fin.snoc bS bvec
    with hframeD
  -- second frame columns: Fin.snoc bS wvec
  set frameEcols : Fin (n + 1) → (ManifoldAmbient K (n + 1 + 1)) := Fin.snoc bS wvec
    with hframeE
  have hbvec_notin : bvec ∉ Submodule.span K (Set.range bS) := by
    rw [hSsp]; intro hmem
    have : bvec ∈ Vshared ⊓ VB := ⟨hmem, hbvec_in_VB⟩
    rw [hdisjB, Submodule.mem_bot] at this; exact hbvec_ne this
  have hwvec_notin : wvec ∉ Submodule.span K (Set.range bS) := by
    rw [hSsp]; intro hmem
    have : wvec ∈ Vshared ⊓ VA := ⟨hmem, hwvec_in_VA⟩
    rw [hdisjA, Submodule.mem_bot] at this; exact hwvec_ne this
  have hKindD : LinearIndependent K frameDcols := hSind.finSnoc hbvec_notin
  have hKindE : LinearIndependent K frameEcols := hSind.finSnoc hwvec_notin
  have hFindD : LinearIndependent F
      (fun i => embeddedSubfieldVector (K := K) (F := F) (frameDcols i)) :=
    linearIndependent_embeddedSubfieldVector_of_linearIndependent (K := K) (F := F) hKindD
  have hFindE : LinearIndependent F
      (fun i => embeddedSubfieldVector (K := K) (F := F) (frameEcols i)) :=
    linearIndependent_embeddedSubfieldVector_of_linearIndependent (K := K) (F := F) hKindE
  set firstFrame : PlowDimRepresentedHyperplaneFrame K F (n + 1) := ⟨frameDcols, hFindD⟩
    with hfirstFrame
  set secondFrame : PlowDimRepresentedHyperplaneFrame K F (n + 1) := ⟨frameEcols, hFindE⟩
    with hsecondFrame
  -- span of D-frame = Vshared ⊔ VB; span of E-frame = Vshared ⊔ VA
  have hsp_D : Submodule.span K (Set.range frameDcols) = Vshared ⊔ VB := by
    rw [hframeD, Fin.range_snoc, Submodule.span_insert, hSsp, hbvec_sp, sup_comm]
  have hsp_E : Submodule.span K (Set.range frameEcols) = Vshared ⊔ VA := by
    rw [hframeE, Fin.range_snoc, Submodule.span_insert, hSsp, hwvec_sp, sup_comm]
  -- the F-span of D = dFirst.dir
  have hFspD : firstFrame.directionSubmodule (K := K) (F := F) =
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dFirst := by
    have hbcs : baseChangeSpan (F := F) (Submodule.span K (Set.range frameDcols)) =
        Submodule.span F
          (Set.range fun i => embeddedSubfieldVector (K := K) (F := F) (frameDcols i)) := by
      rw [baseChangeSpan_eq_span_image_of_span_eq (s := Set.range frameDcols) rfl, ← Set.range_comp]
      rfl
    show Submodule.span F
        (Set.range fun i => embeddedSubfieldVector (K := K) (F := F) (frameDcols i)) = _
    rw [← hbcs, hsp_D, hVBsup]
  have hFspE : secondFrame.directionSubmodule (K := K) (F := F) =
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dSecond := by
    have hbcs : baseChangeSpan (F := F) (Submodule.span K (Set.range frameEcols)) =
        Submodule.span F
          (Set.range fun i => embeddedSubfieldVector (K := K) (F := F) (frameEcols i)) := by
      rw [baseChangeSpan_eq_span_image_of_span_eq (s := Set.range frameEcols) rfl, ← Set.range_comp]
      rfl
    show Submodule.span F
        (Set.range fun i => embeddedSubfieldVector (K := K) (F := F) (frameEcols i)) = _
    rw [← hbcs, hsp_E, hVAsup]
  refine ⟨firstFrame, secondFrame, embeddedSubfieldVector (K := K) (F := F) wvec,
    hFspD, hFspE, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- w ∉ span F (first frame columns) = dFirst.dir
  · rw [show (Submodule.span F (Set.range (fun i =>
        embeddedSubfieldVector (K := K) (F := F) (firstFrame.1 i)))) =
        firstFrame.directionSubmodule (K := K) (F := F) from rfl, hFspD]
    -- w ∈ dFirst.dir would put embedded wvec ∈ dFirst.dir ⊓ dSecond.dir = baseChangeSpan Vshared
    intro hmem
    have hinE : embeddedSubfieldVector (K := K) (F := F) wvec ∈
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dSecond := by
      rw [← hVAsup]
      exact embeddedSubfieldVector_mem_baseChangeSpan (Submodule.mem_sup_right hwvec_in_VA)
    have hmeet : embeddedSubfieldVector (K := K) (F := F) wvec ∈
        baseChangeSpan (F := F) Vshared := by
      rw [hVshared]; exact ⟨hmem, hinE⟩
    have hinVA : embeddedSubfieldVector (K := K) (F := F) wvec ∈ baseChangeSpan (F := F) VA :=
      embeddedSubfieldVector_mem_baseChangeSpan hwvec_in_VA
    have hbot : embeddedSubfieldVector (K := K) (F := F) wvec ∈
        baseChangeSpan (F := F) Vshared ⊓ baseChangeSpan (F := F) VA := ⟨hmeet, hinVA⟩
    rw [← baseChangeSpan_inf, hdisjA, baseChangeSpan_bot, Submodule.mem_bot] at hbot
    have : wvec = 0 := by
      have hz : embeddedSubfieldVector (K := K) (F := F) wvec =
          embeddedSubfieldVector (K := K) (F := F) (0 : ManifoldAmbient K (n + 1 + 1)) := by
        rw [embeddedSubfieldVector_zero]; exact hbot
      exact embeddedSubfieldVector_injective hz
    exact hwvec_ne this
  -- w ∈ dSecond.dir
  · rw [← hVAsup]
    exact embeddedSubfieldVector_mem_baseChangeSpan (Submodule.mem_sup_right hwvec_in_VA)
  -- w ∉ dFirst.dir
  · intro hmem
    have hinE : embeddedSubfieldVector (K := K) (F := F) wvec ∈
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dSecond := by
      rw [← hVAsup]
      exact embeddedSubfieldVector_mem_baseChangeSpan (Submodule.mem_sup_right hwvec_in_VA)
    have hmeet : embeddedSubfieldVector (K := K) (F := F) wvec ∈
        baseChangeSpan (F := F) Vshared := by
      rw [hVshared]; exact ⟨hmem, hinE⟩
    have hinVA : embeddedSubfieldVector (K := K) (F := F) wvec ∈ baseChangeSpan (F := F) VA :=
      embeddedSubfieldVector_mem_baseChangeSpan hwvec_in_VA
    have hbot : embeddedSubfieldVector (K := K) (F := F) wvec ∈
        baseChangeSpan (F := F) Vshared ⊓ baseChangeSpan (F := F) VA := ⟨hmeet, hinVA⟩
    rw [← baseChangeSpan_inf, hdisjA, baseChangeSpan_bot, Submodule.mem_bot] at hbot
    have : wvec = 0 := by
      have hz : embeddedSubfieldVector (K := K) (F := F) wvec =
          embeddedSubfieldVector (K := K) (F := F) (0 : ManifoldAmbient K (n + 1 + 1)) := by
        rw [embeddedSubfieldVector_zero]; exact hbot
      exact embeddedSubfieldVector_injective hz
    exact hwvec_ne this
  -- second frame last column = wvec, embeds to w
  · show embeddedSubfieldVector (K := K) (F := F) (frameEcols (Fin.last n)) = _
    rw [hframeE, Fin.snoc_last]
  -- other second frame columns ∈ dFirst.dir (they are the shared block)
  · intro i hi
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
    show embeddedSubfieldVector (K := K) (F := F) (frameEcols (Fin.castSucc j)) ∈ _
    rw [hframeE, Fin.snoc_castSucc]
    have hbS_in : bS j ∈ Vshared := by rw [← hSsp]; exact Submodule.subset_span ⟨j, rfl⟩
    have : embeddedSubfieldVector (K := K) (F := F) (bS j) ∈ baseChangeSpan (F := F) Vshared :=
      embeddedSubfieldVector_mem_baseChangeSpan hbS_in
    rw [hVshared] at this
    exact this.1
  -- first frame last column = bvec, whose embedding is not in dSecond.dir
  · show embeddedSubfieldVector (K := K) (F := F) (frameDcols (Fin.last n)) ∉ _
    rw [hframeD, Fin.snoc_last]
    intro hmem
    -- embedded bvec ∈ dSecond.dir ⊓ dFirst.dir = baseChangeSpan Vshared (also ∈ baseChangeSpan VB)
    have hinD : embeddedSubfieldVector (K := K) (F := F) bvec ∈
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dFirst := by
      rw [← hVBsup]
      exact embeddedSubfieldVector_mem_baseChangeSpan (Submodule.mem_sup_right hbvec_in_VB)
    have hmeet : embeddedSubfieldVector (K := K) (F := F) bvec ∈
        baseChangeSpan (F := F) Vshared := by
      rw [hVshared]; exact ⟨hinD, hmem⟩
    have hinVB : embeddedSubfieldVector (K := K) (F := F) bvec ∈ baseChangeSpan (F := F) VB :=
      embeddedSubfieldVector_mem_baseChangeSpan hbvec_in_VB
    have hbot : embeddedSubfieldVector (K := K) (F := F) bvec ∈
        baseChangeSpan (F := F) Vshared ⊓ baseChangeSpan (F := F) VB := ⟨hmeet, hinVB⟩
    rw [← baseChangeSpan_inf, hdisjB, baseChangeSpan_bot, Submodule.mem_bot] at hbot
    have : bvec = 0 := by
      have hz : embeddedSubfieldVector (K := K) (F := F) bvec =
          embeddedSubfieldVector (K := K) (F := F) (0 : ManifoldAmbient K (n + 1 + 1)) := by
        rw [embeddedSubfieldVector_zero]; exact hbot
      exact embeddedSubfieldVector_injective hz
    exact hbvec_ne this
  -- other first frame columns ∈ dSecond.dir (they are the shared block)
  · intro i hi
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
    show embeddedSubfieldVector (K := K) (F := F) (frameDcols (Fin.castSucc j)) ∈ _
    rw [hframeD, Fin.snoc_castSucc]
    have hbS_in : bS j ∈ Vshared := by rw [← hSsp]; exact Submodule.subset_span ⟨j, rfl⟩
    have : embeddedSubfieldVector (K := K) (F := F) (bS j) ∈ baseChangeSpan (F := F) Vshared :=
      embeddedSubfieldVector_mem_baseChangeSpan hbS_in
    rw [hVshared] at this
    exact this.2

/-! ## First-install carrier identity with a general transverse `w` -/

omit [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
/-- The point `t • w` with `t = carrierTransverseCoord d w 0 hw a` lies on the
fiber `a`'s carrier: by the defining spec `0 + t • w - representativeBase a ∈
d.dir`, so `t • w ∈ representativeBase + d.dir = carrier`. -/
theorem smul_w_mem_carrier
    (d : RepresentedHyperplaneDirection K F (n + 1))
    (w : ManifoldAmbient F (n + 1 + 1))
    (hw : w ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d)
    (a : PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := n + 1) d) :
    (carrierTransverseCoord (K := K) (F := F) (n := n) d w 0 hw a • w) ∈ a.1.1 := by
  have hspec := carrierTransverseCoord_spec (K := K) (F := F) (n := n) d w 0 hw a
  rw [zero_add] at hspec
  -- carrier = representativeBase + d.dir
  rw [carrier_representative_eq_base_add_dir (K := K) (F := F) (k := n + 1) d a]
  refine ⟨carrierTransverseCoord (K := K) (F := F) (n := n) d w 0 hw a • w -
      representativeBase (K := K) (F := F) (k := n + 1) d a, hspec, ?_⟩
  abel_nf

omit [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
/-- **First-family carrier identity (general transverse `w`).** With an aligned
frame of direction `d` and base `t • w` (`t = carrierTransverseCoord d w 0 hw a`),
the install has exactly the fiber `a`'s representative carrier. -/
theorem carrier_smulBase_install_eq
    (d : RepresentedHyperplaneDirection K F (n + 1))
    (w : ManifoldAmbient F (n + 1 + 1))
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (hframe : frame.directionSubmodule (K := K) (F := F) =
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d)
    (hw : w ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d)
    (a : PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := n + 1) d) :
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
        (indexOfFrameBase (K := K) (F := F) (n := n) frame
          (carrierTransverseCoord (K := K) (F := F) (n := n) d w 0 hw a • w))).carrier =
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
        (representativeIndex (K := K) (F := F) (k := n + 1) d a)).carrier := by
  classical
  refine carrier_indexOfFrameBase_eq_of_direction_of_base_mem (K := K) (F := F) (n := n)
    frame _ (representativeIndex (K := K) (F := F) (k := n + 1) d a) ?_ ?_
  · rw [hframe, ← representative_directionFSubmodule_eq_dir (K := K) (F := F) (k := n + 1) d a]
  · rw [show (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
        (representativeIndex (K := K) (F := F) (k := n + 1) d a)).carrier = a.1.1 from
      PlowDimFixedCoreSection8CarrierVertex.carrier_representative (K := K) (F := F)
        (k := n + 1) a.1]
    exact smul_w_mem_carrier (K := K) (F := F) (n := n) d w hw a

/-! ## The `w`-zeroed base shift -/

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Subtracting the `w`-coordinate multiple of `w` from a point zeroes its
`frameDualBasis (v, w)` outer (last) coordinate, since `w` reads `1` at the last
axis and the `v`-columns read `0`. -/
theorem frameDualBasis_repr_sub_wCoord_last_eq_zero
    (v : Fin (n + 1) → (Fin (n + 1 + 1) → F)) (hv : LinearIndependent F v)
    (w : Fin (n + 1 + 1) → F) (hw : w ∉ Submodule.span F (Set.range v))
    (base : Fin (n + 1 + 1) → F) :
    (frameDualBasis v hv w hw).repr
        (base - (frameDualBasis v hv w hw).repr base (Fin.last (n + 1)) • w)
        (Fin.last (n + 1)) = 0 := by
  rw [map_sub, Finsupp.sub_apply, map_smul, Finsupp.smul_apply,
    frameDualBasis_repr_w_last, smul_eq_mul, mul_one, sub_self]

/-! ## The shared-basis second-family install -/

omit [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
/--
**The second-family install in the shared basis** (proof of Lemma 7.3).

Let `secondFrame` have direction `dSecond`, last column `w ∉ dFirst.dir` and all other
columns in `dFirst.dir`. For a selected second carrier `V` (direction `dSecond`) there is a
base (the representative of `V` minus its `w`-component) such that
`s' := indexOfFrameBase secondFrame base`

* has carrier `V`;
* has `frameDualBasis (v, w)` outer coordinate `0` at its base (the `htransConst`
  hypothesis of the dual-basis chart lemmas);
* meets every first-family carrier `a` (direction `dFirst`) along each `Fin.last n` line:
  the point of `s'` at `b` with last coordinate `carrierTransverseCoord dFirst w base _ a`
  is a point of `a`'s representative hyperplane.
-/
theorem exists_secondFamilyInstall_sharedBasis
    {dFirst dSecond : RepresentedHyperplaneDirection K F (n + 1)}
    (firstFrame secondFrame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (w : ManifoldAmbient F (n + 1 + 1))
    (hwFirst : w ∉ Submodule.span F (Set.range (fun i =>
        embeddedSubfieldVector (K := K) (F := F) (firstFrame.1 i))))
    (hwnotinD : w ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dFirst)
    (hsecondDir : secondFrame.directionSubmodule (K := K) (F := F) =
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dSecond)
    (hcolLast : embeddedSubfieldVector (K := K) (F := F) (secondFrame.1 (Fin.last n)) = w)
    (hcolRest : ∀ i : Fin (n + 1), i ≠ Fin.last n →
        embeddedSubfieldVector (K := K) (F := F) (secondFrame.1 i) ∈
          RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dFirst)
    (V : PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := n + 1) dSecond) :
    ∃ base : ManifoldAmbient F (n + 1 + 1),
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
          (indexOfFrameBase (K := K) (F := F) (n := n) secondFrame base)).carrier = V.1.1 ∧
      (frameDualBasis (fun i => embeddedSubfieldVector (K := K) (F := F) (firstFrame.1 i))
          firstFrame.2 w hwFirst).repr base (Fin.last (n + 1)) = 0 ∧
      (∀ (b : Fin (n + 1) → F) (a : PlowDimFixedCoreSection8CarrierDirectionFiber
          (K := K) (F := F) (k := n + 1) dFirst),
        ∃ xi : Fin (n + 1) → F,
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
              (indexOfFrameBase (K := K) (F := F) (n := n) secondFrame base)).point
              (Function.update b (Fin.last n)
                (carrierTransverseCoord (K := K) (F := F) (n := n) dFirst w base hwnotinD a)) =
            (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
              (PlowDimFixedCoreSection8CarrierVertex.representative
                (K := K) (F := F) (k := n + 1) a.1)).point xi) := by
  classical
  set rep := representativeBase (K := K) (F := F) (k := n + 1) dSecond V with hrep
  set fdb := frameDualBasis (fun i => embeddedSubfieldVector (K := K) (F := F) (firstFrame.1 i))
      firstFrame.2 w hwFirst with hfdb
  set base : ManifoldAmbient F (n + 1 + 1) := rep - (fdb.repr rep (Fin.last (n + 1))) • w
    with hbase
  -- `w ∈ dSecond.dir`, so the shift keeps `base` in `V`'s coset.
  have hwInSecond : w ∈ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dSecond := by
    rw [← hsecondDir, PlowDimRepresentedHyperplaneFrame.directionSubmodule, ← hcolLast]
    exact Submodule.subset_span ⟨Fin.last n, rfl⟩
  -- carrier identity: base ∈ V.1.1, direction = dSecond.dir.
  set repIdx := representativeIndex (K := K) (F := F) (k := n + 1) dSecond V with hrepIdx
  have hrepIdxCarrier :
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) repIdx).carrier = V.1.1 :=
    PlowDimFixedCoreSection8CarrierVertex.carrier_representative (K := K) (F := F) (k := n + 1) V.1
  have hrepIdxBase :
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) repIdx).base = rep := rfl
  have hcarrier :
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
          (indexOfFrameBase (K := K) (F := F) (n := n) secondFrame base)).carrier = V.1.1 := by
    rw [← hrepIdxCarrier]
    refine carrier_indexOfFrameBase_eq_of_direction_of_base_mem (K := K) (F := F) (n := n)
      secondFrame base repIdx ?_ ?_
    · -- direction submodule = dSecond.dir = representative's directionFSubmodule
      rw [hsecondDir]
      exact (representative_directionFSubmodule_eq_dir (K := K) (F := F) (k := n + 1) dSecond V).symm
    · -- base ∈ representative's carrier: rep ∈ carrier and shift by w ∈ dSecond.dir
      have hrepmem : rep ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) repIdx).carrier := by
        rw [hrepIdxCarrier]
        exact representativeBase_mem_carrier (K := K) (F := F) (k := n + 1) dSecond V
      rw [SubfieldAffineFlat.mem_carrier_iff_sub_base_mem_directionCarrier]
      have hrepsubbase : rep -
          (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) repIdx).base ∈
          (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) repIdx).directionCarrier :=
        (SubfieldAffineFlat.mem_carrier_iff_sub_base_mem_directionCarrier _ rep).1 hrepmem
      have hdirC := representative_directionCarrier_eq_dir (K := K) (F := F) (k := n + 1) dSecond V
      rw [hdirC] at hrepsubbase ⊢
      have hwmem :
          (fdb.repr rep (Fin.last (n + 1))) • w ∈
            (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dSecond :
              Set (ManifoldAmbient F (n + 1 + 1))) :=
        (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dSecond).smul_mem _ hwInSecond
      have hsplit : base -
          (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) repIdx).base =
          (rep - (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) repIdx).base) -
            (fdb.repr rep (Fin.last (n + 1))) • w := by
        rw [hrepIdxBase, hbase]; abel
      rw [hsplit]
      exact (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dSecond).sub_mem
        hrepsubbase hwmem
  refine ⟨base, hcarrier, ?_, ?_⟩
  -- zero w-coord of base
  · rw [hbase]
    rw [map_sub, Finsupp.sub_apply, map_smul, Finsupp.smul_apply,
      frameDualBasis_repr_w_last, smul_eq_mul, mul_one, sub_self]
  -- every transverse line meets each first-family carrier
  · refine hpoint_of_indexOfFrameBase_aligned (K := K) (F := F) (n := n)
      secondFrame base (Fin.last n) dFirst w base hwnotinD ?_ ?_ ?_
    · simp
    · rw [hcolLast, sub_self]
      exact (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dFirst).zero_mem
    · exact hcolRest

end

end
end PCP.MRLowDegree
