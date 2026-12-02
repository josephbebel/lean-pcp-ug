import PCP.MRLowDegree.Section7.Carrier.Frame
import PCP.LinearAlgebra.InnerReadoutEquiv

/-!
# Frame realization and crossings in Lemma 7.3

This file proves the geometric facts about frames and crossings used in the proof of
Lemma 7.3 of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*.
They give the crossing fields `second_crossing`/`first_crossing` of
`Lemma73Carrier.CliqueFrame` and the `hcarrier` hypothesis of
`Lemma73Carrier.candidate_explains_firstNode_of_install`.

As in `PCP.MRLowDegree.Section7.Carrier.Frame`, an *install* is the represented index
`indexOfFrameBase frame base` built from a chosen ordered `K`-frame and ambient base, and the
*carrier* of an index is the set of ambient points of its flat.

## What the paper says

Proposition 3.2 supplies a basis `y₁..y_k` and two `2d+1`-member families inside
the clique `U`:

* the first family `s_i = affine(c_i·y_k ; y₁..y_{k-1})` (offsets `c_i` along
  the outer axis `y_k`); these are the hyperplanes transverse to `y_k`;
* the second family `s'_j = affine(c'_j·y₁ ; y₂..y_k)` (offsets `c'_j` along
  `y₁`).

The proof uses the crossings: a `y_k`-line `l ⊆ s'_j` meets
each `s_i` at exactly one point `l ∩ s_i`, and symmetrically a `y₁`-line `l ⊆ s_i`
meets each `s'_j`.

## Main results

* `carrier_indexOfFrameBase_eq_base_add_directionSubmodule`: the carrier of the
  install `indexOfFrameBase frame base` is the coset
  `base + frame.directionSubmodule`.  So if `base` lies on a clique carrier with the
  install's direction, the install has exactly that clique member's carrier.

* `exists_alignedSecondFrameColumns_dir`: the aligned second-family frame of
  `exists_alignedSecondFrameColumns`, together with `frame.directionSubmodule = e.dir`
  (the install has direction `e`).

* `exists_secondFamilyIndex_hpoint_carrier`: for `d ≠ e` and a selected second-family
  carrier `V` in direction `e`, the install `s' := indexOfFrameBase frame (representativeBase e V)`
  has the carrier of `V`, a transverse axis `A ∉ d.dir`, and the full `hpoint` witness.

* `secondFamily_crossing_mem_carrier`, `secondFamily_crossing_of_mem_nodeSet`: one `hpoint`
  witness gives a carrier membership: the second-family line point at the carrier transverse
  coordinate of `a` lies on the carrier of `representative a.1` (the crossing `l ∩ s_i`).

* `carrierTransverseCoord_image_card_gt`: a carrier fiber finset of size `> m` has a node set
  of crossing coordinates of size `> m` (used with `m = d` and `m = 2d`).

* `mem_carrier_node_of_ofIndex_eq`: transport of carrier membership from
  `representative a1` to a selected node with `ofIndex node = a1`.

* `point_indexOfFrameBase_inner_eq_innerReadoutEquiv`: the inner chart readout of an aligned
  install as the linear equivalence `innerReadoutEquiv`.
-/

namespace PCP.MRLowDegree
section

open DHK
open PCP.MRLowDegree.PlowDimFixedCoreSection8CarrierDirectionFiber PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ]
variable {n : ℕ}

/-! ## The carrier of an install -/

omit [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
/-- **Carrier of an install.**  The carrier of `indexOfFrameBase frame base` is the
coset `base + frame.directionSubmodule`.  The decoded flat of the install is
`frame.toRepresentedHyperplane base` (`ofIndex_indexOfFrameBase`), whose
`directionFSubmodule` is the frame's `F`-span `frame.directionSubmodule`. -/
theorem carrier_indexOfFrameBase_eq_base_add_directionSubmodule
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (base : ManifoldAmbient F (n + 1 + 1)) :
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
        (indexOfFrameBase (K := K) (F := F) (n := n) frame base)).carrier =
      (fun v => base + v) ''
        (frame.directionSubmodule (K := K) (F := F) :
          Set (ManifoldAmbient F (n + 1 + 1))) := by
  have hof :
      plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
          (indexOfFrameBase (K := K) (F := F) (n := n) frame base) =
        frame.toRepresentedHyperplane (K := K) (F := F) base := by
    rw [plowDimFixedCoreSection8Hyperplane,
      ofIndex_indexOfFrameBase (K := K) (F := F) (n := n) frame base]
  rw [hof]
  have hdir :
      (frame.toRepresentedHyperplane (K := K) (F := F) base).directionFSubmodule =
        frame.directionSubmodule (K := K) (F := F) := by
    apply SetLike.coe_injective; rfl
  rw [SubfieldAffineFlat.carrier_eq_base_add_directionFSubmodule
    (frame.toRepresentedHyperplane (K := K) (F := F) base), hdir]
  rfl

omit [Fintype Fˣ] [Fintype Kˣ] in
omit [DecidableEq F] in
/-- **Carrier identity of an install.**  If the `F`-span of the frame equals the
`F`-direction submodule of a selected member and the base lies on the selected member's
carrier, then the install has exactly the selected member's carrier.  This is the `hcarrier`
hypothesis of `Lemma73Carrier.candidate_explains_firstNode_of_install`, which transports
`Q`-explanation from the install to the selected clique member. -/
theorem carrier_indexOfFrameBase_eq_of_direction_of_base_mem
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (base : ManifoldAmbient F (n + 1 + 1))
    (H : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (hdir : frame.directionSubmodule (K := K) (F := F) =
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) H).directionFSubmodule)
    (hbase : base ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) H).carrier) :
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
        (indexOfFrameBase (K := K) (F := F) (n := n) frame base)).carrier =
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) H).carrier := by
  rw [carrier_indexOfFrameBase_eq_base_add_directionSubmodule (K := K) (F := F) (n := n)
    frame base, hdir,
    ← SubfieldAffineFlat.carrier_eq_point_add_directionFSubmodule
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) H) hbase]

/-! ## The aligned second-family frame with its direction

`exists_alignedSecondFrameColumns` builds the aligned frame `Fin.snoc bS Avec`
(shared block `bS` spanning `Vshared ⊆ d.dir ⊓ e.dir`, `A`-axis `Avec` spanning
the `A`-line `VA`), but its statement does not include the `F`-span of the frame.  Here the
same construction from `exists_alignedKRationalBlocks` also yields
`frame.directionSubmodule = e.dir`, so an install built from this frame has the
second-family direction `e`. -/

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
/--
**Aligned second-family frame columns, with direction** (proof of Lemma 7.3).

The conclusion of `exists_alignedSecondFrameColumns` together with
`frame.directionSubmodule = e.dir`: the `F`-span of the frame is the second-family direction
`e`, so `indexOfFrameBase frame base` is a direction-`e` flat with carrier `base + e.dir`. -/
theorem exists_alignedSecondFrameColumns_dir
    {d e : RepresentedHyperplaneDirection K F (n + 1)} (hde : d ≠ e) :
    ∃ (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
      (A : ManifoldAmbient F (n + 1 + 1)),
      A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d ∧
      embeddedSubfieldVector (K := K) (F := F) (frame.1 (Fin.last n)) - A ∈
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d ∧
      (∀ i : Fin (n + 1), i ≠ Fin.last n →
        embeddedSubfieldVector (K := K) (F := F) (frame.1 i) ∈
          RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d) ∧
      A ∈ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) e ∧
      frame.directionSubmodule (K := K) (F := F) =
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) e := by
  classical
  obtain ⟨Vshared, VB, VA, hVshared, hVBsup, hVAsup, hfshared, hfB, hfA, hdisjB, hdisjA⟩ :=
    exists_alignedKRationalBlocks (K := K) (F := F) (d := d) (e := e) hde
  obtain ⟨bS, hSind, hSsp⟩ := exists_basis_image_of_finrank_eq (K := K) Vshared hfshared
  obtain ⟨Avec, hAvec_ne, hAvec_sp⟩ := exists_spanning_vector_of_finrank_one (K := K) VA hfA
  have hAvec_in_VA : Avec ∈ VA := by
    rw [← hAvec_sp]; exact Submodule.mem_span_singleton_self Avec
  set frameE : Fin (n + 1) → (ManifoldAmbient K (n + 1 + 1)) := Fin.snoc bS Avec with hframeE
  have hAvec_notin : Avec ∉ Submodule.span K (Set.range bS) := by
    rw [hSsp]
    intro hmem
    have : Avec ∈ Vshared ⊓ VA := ⟨hmem, hAvec_in_VA⟩
    rw [hdisjA, Submodule.mem_bot] at this
    exact hAvec_ne this
  have hKind : LinearIndependent K frameE := hSind.finSnoc hAvec_notin
  have hFind : LinearIndependent F
      (fun i => embeddedSubfieldVector (K := K) (F := F) (frameE i)) :=
    linearIndependent_embeddedSubfieldVector_of_linearIndependent (K := K) (F := F) hKind
  -- the K-span of the whole frame is `Vshared ⊔ VA`
  have hsp_frame : Submodule.span K (Set.range frameE) = Vshared ⊔ VA := by
    rw [hframeE, Fin.range_snoc, Submodule.span_insert, hSsp, hAvec_sp, sup_comm]
  -- the F-span equals e.dir
  have hFsp : PlowDimRepresentedHyperplaneFrame.directionSubmodule (K := K) (F := F)
      (⟨frameE, hFind⟩ : PlowDimRepresentedHyperplaneFrame K F (n + 1)) =
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) e := by
    have hbcs : baseChangeSpan (F := F) (Submodule.span K (Set.range frameE)) =
        Submodule.span F
          (Set.range fun i => embeddedSubfieldVector (K := K) (F := F) (frameE i)) := by
      rw [baseChangeSpan_eq_span_image_of_span_eq (s := Set.range frameE) rfl, ← Set.range_comp]
      rfl
    show Submodule.span F
        (Set.range fun i => embeddedSubfieldVector (K := K) (F := F) (frameE i)) = _
    rw [← hbcs, hsp_frame, hVAsup]
  refine ⟨⟨frameE, hFind⟩, embeddedSubfieldVector (K := K) (F := F) Avec, ?_, ?_, ?_, ?_, hFsp⟩
  -- `A ∉ d.dir`
  · intro hmem
    have hmeet : embeddedSubfieldVector (K := K) (F := F) Avec ∈
        baseChangeSpan (F := F) Vshared := by
      rw [hVshared]
      refine ⟨hmem, ?_⟩
      rw [← hVAsup]
      exact embeddedSubfieldVector_mem_baseChangeSpan (Submodule.mem_sup_right hAvec_in_VA)
    have hinVA : embeddedSubfieldVector (K := K) (F := F) Avec ∈ baseChangeSpan (F := F) VA :=
      embeddedSubfieldVector_mem_baseChangeSpan hAvec_in_VA
    have hbot : embeddedSubfieldVector (K := K) (F := F) Avec ∈
        baseChangeSpan (F := F) Vshared ⊓ baseChangeSpan (F := F) VA := ⟨hmeet, hinVA⟩
    rw [← baseChangeSpan_inf, hdisjA, baseChangeSpan_bot, Submodule.mem_bot] at hbot
    have : Avec = 0 := by
      have hz : embeddedSubfieldVector (K := K) (F := F) Avec =
          embeddedSubfieldVector (K := K) (F := F) (0 : ManifoldAmbient K (n + 1 + 1)) := by
        rw [embeddedSubfieldVector_zero]; exact hbot
      exact embeddedSubfieldVector_injective hz
    exact hAvec_ne this
  -- `c`-axis column is `Avec`, so the difference is `0 ∈ d.dir`
  · have hlast : frameE (Fin.last n) = Avec := by simp [hframeE, Fin.snoc_last]
    show embeddedSubfieldVector (K := K) (F := F) (frameE (Fin.last n)) -
        embeddedSubfieldVector (K := K) (F := F) Avec ∈ _
    rw [hlast, sub_self]
    exact Submodule.zero_mem _
  -- the other columns are shared, hence in `d.dir`
  · intro i hi
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
    have hcol : frameE (Fin.castSucc j) = bS j := by simp [hframeE, Fin.snoc_castSucc]
    show embeddedSubfieldVector (K := K) (F := F) (frameE (Fin.castSucc j)) ∈ _
    rw [hcol]
    have hbS_in : bS j ∈ Vshared := by
      rw [← hSsp]; exact Submodule.subset_span ⟨j, rfl⟩
    have : embeddedSubfieldVector (K := K) (F := F) (bS j) ∈
        baseChangeSpan (F := F) Vshared :=
      embeddedSubfieldVector_mem_baseChangeSpan hbS_in
    rw [hVshared] at this
    exact this.1
  -- `A ∈ e.dir`
  · rw [← hVAsup]
    exact embeddedSubfieldVector_mem_baseChangeSpan (Submodule.mem_sup_right hAvec_in_VA)

/-! ## The realized second-family member (carrier identity and `hpoint`)

The random-frame realization of Proposition 3.2: a selected second-family carrier `V` in
direction `e` is realized as the aligned install
`s' := indexOfFrameBase frame (representativeBase e V)`.  The install has direction `e`
(`exists_alignedSecondFrameColumns_dir`) and base `representativeBase e V`, so its carrier is

  `representativeBase e V + e.dir = V.1.1`

(`carrier_indexOfFrameBase_eq_base_add_directionSubmodule` and
`carrier_representative_eq_base_add_dir`), the carrier of the selected
member.  The install also satisfies `hpoint` against the first family's direction `d`. -/

omit [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
/--
**Realized second-family member with carrier identity and `hpoint`**
(proof of Lemma 7.3).

For distinct represented directions `d ≠ e` (the first and second families) and a
selected second-family carrier `V` in direction `e`, there is an aligned install `s'` with:

* `carrier s' = V.1.1` (the install has the selected member's carrier);
* a transverse axis `A ∉ d.dir`, `A ∈ e.dir`;
* the full `hpoint` witness: along the chart axis `Fin.last n`, at the carrier
  transverse coordinate of any first-family carrier `a`, the install point equals a
  chart point of the carrier of `representative a.1` (the crossing `l ∩ s_i`).

The base of `s'` is `representativeBase e V`. -/
theorem exists_secondFamilyIndex_hpoint_carrier
    {d e : RepresentedHyperplaneDirection K F (n + 1)} (hde : d ≠ e)
    (V : PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := n + 1) e) :
    ∃ (s' : PlowDimRepresentedHyperplaneIndex K F (n + 1))
      (A : ManifoldAmbient F (n + 1 + 1))
      (hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d),
      A ∈ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) e ∧
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) s').carrier = V.1.1 ∧
      ∀ (b : Fin (n + 1) → F) (a : PlowDimFixedCoreSection8CarrierDirectionFiber
          (K := K) (F := F) (k := n + 1) d),
        ∃ xi : Fin (n + 1) → F,
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s').point
              (Function.update b (Fin.last n)
                (carrierTransverseCoord (K := K) (F := F) (n := n) d A
                  (representativeBase (K := K) (F := F) (k := n + 1) e V) hA a)) =
            (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
              (PlowDimFixedCoreSection8CarrierVertex.representative
                (K := K) (F := F) (k := n + 1) a.1)).point xi := by
  classical
  obtain ⟨frame, A, hAnotin, haxis, hrest, hAin, hdir⟩ :=
    exists_alignedSecondFrameColumns_dir (K := K) (F := F) (n := n) (d := d) (e := e) hde
  set base : ManifoldAmbient F (n + 1 + 1) :=
    representativeBase (K := K) (F := F) (k := n + 1) e V with hbase
  refine ⟨indexOfFrameBase (K := K) (F := F) (n := n) frame base, A, hAnotin, hAin, ?_, ?_⟩
  · -- carrier identity: carrier of the install `= base + e.dir = V.1.1`
    rw [carrier_indexOfFrameBase_eq_base_add_directionSubmodule (K := K) (F := F) (n := n)
      frame base, hdir, hbase,
      ← carrier_representative_eq_base_add_dir (K := K) (F := F) (k := n + 1) e V]
  · -- `hpoint` for the aligned install against direction `d`
    refine hpoint_of_indexOfFrameBase_aligned (K := K) (F := F) (n := n)
      frame base (Fin.last n) d A base hAnotin ?_ haxis hrest
    -- base on the `c₀ = base` coset is automatic
    simp

/-! ## The crossings

The `hpoint` witness `s'.point (update b c t_a) = representative(a.1).point xi`
exhibits the second-family line node (at the carrier transverse coordinate `t_a`
of a first-family carrier `a`) as a chart point of `representative a.1`'s
carrier, hence a point on that carrier (`point_mem_carrier`).  This is the
single crossing `l ∩ s_i`: the `y_k`-line `l ⊆ s'` meets `s_i`'s carrier. -/

omit [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
/--
**Second-family crossing membership** (proof of Lemma 7.3).

From the `hpoint` intersection witness (the second-family line point equals a chart
point of `representative a.1`), the line point lies on the carrier of `representative a.1`.
Once `representative a.1` is identified with the crossed first-family member, this is the
`CliqueFrame.second_crossing` field: a `y_k`-line `l ⊆ s'` meets each first-family `s_i` at
the point `l ∩ s_i`. -/
theorem secondFamily_crossing_mem_carrier
    {d : RepresentedHyperplaneDirection K F (n + 1)}
    {s' : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    {A c₀ : ManifoldAmbient F (n + 1 + 1)}
    (hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d)
    (a : PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := n + 1) d)
    (b : Fin (n + 1) → F)
    {xi : Fin (n + 1) → F}
    (hpt :
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s').point
          (Function.update b (Fin.last n)
            (carrierTransverseCoord (K := K) (F := F) (n := n) d A c₀ hA a)) =
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
          (PlowDimFixedCoreSection8CarrierVertex.representative
            (K := K) (F := F) (k := n + 1) a.1)).point xi) :
    (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s').point
        (Function.update b (Fin.last n)
          (carrierTransverseCoord (K := K) (F := F) (n := n) d A c₀ hA a)) ∈
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
        (PlowDimFixedCoreSection8CarrierVertex.representative
          (K := K) (F := F) (k := n + 1) a.1)).carrier := by
  rw [hpt]
  exact (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
    (PlowDimFixedCoreSection8CarrierVertex.representative
      (K := K) (F := F) (k := n + 1) a.1)).point_mem_carrier xi

omit [Fintype Fˣ] [Fintype Kˣ] in
/--
**Second-family crossing at a node-set coordinate** (proof of Lemma 7.3).

The form of `secondFamily_crossing_mem_carrier` over the node set
`secondNodeSet := nodes.image (carrierTransverseCoord …)`: for any `t` in the node
set, the second-family line node `s'.point (update b (Fin.last n) t)` lies on the
carrier of `representative a.1`, where `a` is the (unique) partner carrier with
coordinate `t`.  This is the shape of the `CliqueFrame.second_crossing` field once
`representative a.1` is identified with the crossed first-family member.

`hpt` is the `hpoint` family of `exists_secondFamilyIndex_hpoint_carrier` (or
`exists_secondFamilyIndex_hpoint`); `nodes` is the first-family carrier fiber. -/
theorem secondFamily_crossing_of_mem_nodeSet
    {d : RepresentedHyperplaneDirection K F (n + 1)}
    {s' : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    {A c₀ : ManifoldAmbient F (n + 1 + 1)}
    (hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d)
    (nodes : Finset (PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) d))
    (hpt :
      ∀ (b : Fin (n + 1) → F) (a : PlowDimFixedCoreSection8CarrierDirectionFiber
          (K := K) (F := F) (k := n + 1) d),
        ∃ xi : Fin (n + 1) → F,
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s').point
              (Function.update b (Fin.last n)
                (carrierTransverseCoord (K := K) (F := F) (n := n) d A c₀ hA a)) =
            (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
              (PlowDimFixedCoreSection8CarrierVertex.representative
                (K := K) (F := F) (k := n + 1) a.1)).point xi)
    (b : Fin (n + 1) → F) (t : F)
    (ht : t ∈ nodes.image (carrierTransverseCoord (K := K) (F := F) (n := n) d A c₀ hA)) :
    ∃ a : PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := n + 1) d,
      a ∈ nodes ∧
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s').point
          (Function.update b (Fin.last n) t) ∈
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
          (PlowDimFixedCoreSection8CarrierVertex.representative
            (K := K) (F := F) (k := n + 1) a.1)).carrier := by
  classical
  rw [Finset.mem_image] at ht
  obtain ⟨a, ha, hta⟩ := ht
  subst hta
  obtain ⟨xi, hxi⟩ := hpt b a
  exact ⟨a, ha, secondFamily_crossing_mem_carrier (K := K) (F := F) (n := n) hA a b hxi⟩

/-! ## The node set cardinality (the `> d` / `> 2d` family coordinates)

The node set of crossing coordinates is the image of the partner family's carrier
fiber under `carrierTransverseCoord`.  Since that coordinate map is injective on
carriers (`carrierTransverseCoord_injOn`), the image has the same
cardinality as the fiber finset, so a `> d` (resp. `> 2d`) sized family of
distinct carriers yields a `> d` (resp. `> 2d`) sized node set, exactly the
`2d+1`-member families of the proof of Lemma 7.3. -/

open PCP.MRLowDegree.PlowDimFixedCoreSection8CarrierDirectionFiber PCP.MRLowDegree.ReedMuller
omit [Fintype Fˣ] [Fintype Kˣ] in
/-- **Crossing node-set cardinality.**  The image of a carrier fiber finset under
the carrier transverse coordinate preserves cardinality (the coordinate is
injective on carriers), so its size is the number of distinct partner carriers. -/
theorem carrierTransverseCoord_image_card
    (d : RepresentedHyperplaneDirection K F (n + 1))
    (A c₀ : ManifoldAmbient F (n + 1 + 1))
    (hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d)
    (s : Finset (PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) d)) :
    (s.image (carrierTransverseCoord (K := K) (F := F) (n := n) d A c₀ hA)).card = s.card :=
  Finset.card_image_of_injOn
    (carrierTransverseCoord_injOn (K := K) (F := F) (n := n) d A c₀ hA _)

open PCP.MRLowDegree.PlowDimFixedCoreSection8CarrierDirectionFiber PCP.MRLowDegree.ReedMuller
omit [Fintype Fˣ] [Fintype Kˣ] in
/-- **Crossing node-set lower bound.**  From a carrier fiber finset of size `> m`
(the `m+1` partner carriers), the node set of crossing coordinates has size `> m`.
With `m = d` this gives `CliqueFrame.secondNodeSet_card`; with `m = 2d` it gives
`firstNodeSet_card`. -/
theorem carrierTransverseCoord_image_card_gt
    (d : RepresentedHyperplaneDirection K F (n + 1))
    (A c₀ : ManifoldAmbient F (n + 1 + 1))
    (hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d)
    {s : Finset (PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) d)}
    {m : ℕ} (hcard : m < s.card) :
    m < (s.image (carrierTransverseCoord (K := K) (F := F) (n := n) d A c₀ hA)).card := by
  rw [carrierTransverseCoord_image_card (K := K) (F := F) (n := n) d A c₀ hA s]
  exact hcard

/-! ## Transport between a node and its representative

The crossing lemmas place the second-family line point on the carrier of
`representative a.1` (where `a` is an element of a first-family carrier fiber).  The
`CliqueFrame` crossing fields ask for it on the carrier of the selected clique member
(`firstNode i`/`secondNode j`).  The correspondence of the selection between indices and
fiber elements (`exists_node_map_of_selectedFamily`) gives `ofIndex node = a.1`; then the
two carriers coincide (`carrier (representative a.1) = a.1.1 = carrier node`), so
carrier membership transports. -/

omit [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
/-- **Carrier membership from a representative to a node** (proof of Lemma 7.3).

If `ofIndex node = a1` (the node is the `U`-preimage of the fiber carrier vertex `a1`),
any point on the carrier of `representative a1` lies on the carrier of `node`: both flats
have the carrier `a1.1`.  Applied to the crossings of `secondFamily_crossing_of_mem_nodeSet`,
this gives the `CliqueFrame` crossing memberships. -/
theorem mem_carrier_node_of_ofIndex_eq
    {a1 : PlowDimFixedCoreSection8CarrierVertex K F (n + 1)}
    {node : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hof : PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := n + 1) node = a1)
    {pt : ManifoldAmbient F (n + 1 + 1)}
    (hmem : pt ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
        (PlowDimFixedCoreSection8CarrierVertex.representative
          (K := K) (F := F) (k := n + 1) a1)).carrier) :
    pt ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) node).carrier := by
  have hcar : (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) node).carrier = a1.1 := by
    rw [← hof]; rfl
  rw [hcar]
  rwa [PlowDimFixedCoreSection8CarrierVertex.carrier_representative
    (K := K) (F := F) (k := n + 1) a1] at hmem

/-! ## Use for both crossing fields

The realization and crossing lemmas above are generic in the two directions:

* `d` is the direction of the crossed partners (the carriers of `representative a.1`
  met by the line);
* `e` is the direction of the install `s'` (the line family).

So both `CliqueFrame` crossing fields follow from the same lemmas, with the
two clique families' directions in the two roles:

* `second_crossing` (a line of `s'_j` meets each `s_i`): `s'` is the selected
  second-family member (`secondNode j`, direction `e_clique`), the crossed
  partners are the first-family carriers (`firstNode i`, direction `d_clique`).
  Use `exists_secondFamilyIndex_hpoint_carrier (d := d_clique) (e := e_clique)`
  with the second-family carrier `V`, then `secondFamily_crossing_of_mem_nodeSet`
  over the first-family carrier fiber.

* `first_crossing` (a line of `s_i` meets each `s'_j`): the roles swap: `s'` is the
  selected first-family member (`firstNode i`, direction `d_clique`), the crossed
  partners are the second-family carriers (`secondNode j`, direction `e_clique`).
  Use the same lemmas with `(d := e_clique) (e := d_clique)`.

The chart line axis is `Fin.last n` in both cases (the install's own transverse
axis).  What else is needed is the identification of the clique members
`firstNode`/`secondNode` with the representatives of the selected carrier-direction fibers
(the `SelectedRichTransverseFamilies` data of the selection), which is a hypothesis on the
selection rather than crossing geometry.  See
`Lemma73Carrier.candidate_explains_firstNode_of_install` for how the carrier identity
`carrier s' = V.1.1` gives the `hcarrier` hypothesis there. -/

/-! ## `hinner` from the inner-readout equivalence

The aligned-frame result `firstFamilyInstall_pairExplains_of_linearChart`
(`PCP.MRLowDegree.Section7.Carrier.Frame`) needs the inner chart map of the install as an
`F`-linear equivalence `chartEquiv` with `hinner : point x (coordEquiv (inl r)) =
chartEquiv x r`.  The point map of an install (`point_indexOfFrameBase_apply`) is
`point x j = base j + (∑ᵢ xᵢ • embeddedᵢ) j`, so, when `base` vanishes on the
inner ambient axes (`hbaseInner`), the inner readout is the linear part,
which `innerReadoutEquiv` (`PCP.LinearAlgebra.InnerReadoutEquiv`) realizes as
a `LinearEquiv`.  The lemma below proves `hinner` for the
`innerReadoutEquiv` built from the frame columns. -/

omit [Fintype Fˣ] [Fintype Kˣ] in
omit [DecidableEq F] in
/-- **`hinner` via the inner-readout equivalence** (proof of Lemma 7.3).  For an
aligned install whose `base` vanishes on the inner ambient axes
(`coordEquiv (Sum.inl r)`), the inner chart readout `point x (coordEquiv (inl r))`
equals `innerReadoutEquiv` (built from the frame columns `embeddedᵢ`, the
transverse axis `j₀`, and the inner-axis enumeration `coordEquiv ∘ inl`) applied to
`x`.  This is the `hinner` hypothesis of
`firstFamilyInstall_pairExplains_of_linearChart` with
`chartEquiv := innerReadoutEquiv …`. -/
theorem point_indexOfFrameBase_inner_eq_innerReadoutEquiv
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (base : ManifoldAmbient F (n + 1 + 1))
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord (Fin n)) ≃ Fin (n + 1 + 1))
    (j₀ : Fin (n + 1 + 1))
    (hj₀ : Pi.single j₀ (1 : F) ∉
      Submodule.span F (Set.range (fun i =>
        embeddedSubfieldVector (K := K) (F := F) (frame.1 i))))
    (he : ∀ j : Fin (n + 1 + 1), j ≠ j₀ → ∃ r, coordEquiv (Sum.inl r) = j)
    (hcard : Fintype.card (LargeCliqueCoord (Fin n)) = n + 1)
    (hbaseInner : ∀ r : LargeCliqueCoord (Fin n), base (coordEquiv (Sum.inl r)) = 0)
    (x : Fin (n + 1) → F) (r : LargeCliqueCoord (Fin n)) :
    (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
        (indexOfFrameBase (K := K) (F := F) (n := n) frame base)).point x
        (coordEquiv (Sum.inl r)) =
      PCP.FiniteLinearAlgebra.innerReadoutEquiv
        (fun i => embeddedSubfieldVector (K := K) (F := F) (frame.1 i)) frame.2 j₀ hj₀
        (fun r => coordEquiv (Sum.inl r)) he hcard x r := by
  rw [point_indexOfFrameBase_apply, PCP.FiniteLinearAlgebra.innerReadoutEquiv_apply,
    hbaseInner r, zero_add, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, embeddedSubfieldVector, mul_comm]

end

end
end PCP.MRLowDegree
