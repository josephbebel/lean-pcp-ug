import PCP.MRLowDegree.Section7.Carrier.FrameRealization
import PCP.MRLowDegree.Section7.Frame.ChartAlignment

/-!
# The shared aligned frame and the coordinate equivalence `coordEquiv` (Lemma 7.3)

Part of the formalization of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*, §7.3. This module provides the aligned frame and the coordinate
equivalence used in `Lemma73Carrier.exists_cliqueFrame` (proof of Lemma 7.3). Given a
selected pair of distinct represented directions `(dFirst, dSecond)` and a selected
first-family node, it produces the inputs of the aligned-frame lemmas
`firstFamilyInstall_pairExplains_of_linearChart` and
`point_indexOfFrameBase_inner_eq_innerReadoutEquiv` for the placed hyperplane
(*install*) `indexOfFrameBase frame base`:

* `exists_transverse_coordinate_axis`: a coordinate axis `j₀ : Fin q` with
  `Pi.single j₀ 1 ∉ W` for any codim-1 `F`-submodule `W` (the `q` standard unit vectors
  span `⊤`, so not all lie in a proper subspace).
* `largeCliqueSharedCoordEquiv`: a `coordEquiv : LargeCliqueCoord (LargeCliqueCoord
  (Fin n)) ≃ Fin (n + 1 + 1)` sending the outer `transverseCoord` to `j₀`, with the
  `he`/`hcard` facts (`coordEquiv ∘ Sum.inl` enumerates the other `n + 1` axes).
* `exists_alignedFirstFrame_transverseAxis`: the aligned `K`-frame for `dFirst`
  (columns `F`-spanning `dFirst.dir`), together with a coordinate axis `j₀` outside the
  span of the columns, as needed by the inner-readout equivalence.
* bases on the node's carrier: the anchored base `c₀ + t • e_{j₀}`
  (`singleBase_mem_carrier`, `carrier_singleBase_install_eq`) and the zero-anchor base
  `t • e_{j₀}`, which vanishes on the inner axes and has value `t` at `j₀`
  (`transverseAxisBase_mem_carrier`, `carrier_transverseAxisBase_install_eq`); with
  either base, `indexOfFrameBase frame base` has the node's carrier.
-/

namespace PCP.MRLowDegree
section

open DHK
open PCP.MRLowDegree.PlowDimFixedCoreSection8CarrierDirectionFiber PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ]
variable {n : ℕ}

/-! ## (A) A transverse coordinate axis -/

omit [Field K] [Algebra K F] [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
  [Fintype Kˣ] in
/-- **Transverse coordinate axis.**  Any codimension-1 `F`-submodule `W` of
`Fin q → F` omits at least one standard unit vector `Pi.single j₀ 1`.  The `q`
standard unit vectors form a basis (hence span `⊤`); were they all in `W`, then
`W = ⊤`, contradicting `finrank ((Fin q → F) ⧸ W) = 1 ≠ 0`. -/
theorem exists_transverse_coordinate_axis
    {q : ℕ} (W : Submodule F (Fin q → F))
    (hcodim : Module.finrank F ((Fin q → F) ⧸ W) = 1) :
    ∃ j₀ : Fin q, Pi.single j₀ (1 : F) ∉ W := by
  classical
  by_contra hall
  simp only [not_exists, not_not] at hall
  -- Every standard unit vector lies in `W`, hence `W = ⊤`.
  have htop : W = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun F (Fin q)).span_eq]
    refine Submodule.span_le.2 ?_
    rintro x ⟨i, rfl⟩
    rw [Pi.basisFun_apply]
    exact hall i
  -- But then the quotient is trivial, contradicting `finrank = 1`.
  rw [htop] at hcodim
  have hsub : Subsingleton ((Fin q → F) ⧸ (⊤ : Submodule F (Fin q → F))) := by
    constructor
    intro a b
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Submodule.Quotient.eq]
    exact Submodule.mem_top
  have hquot : Module.finrank F ((Fin q → F) ⧸ (⊤ : Submodule F (Fin q → F))) = 0 :=
    Module.finrank_zero_of_subsingleton
  omega

/-! ## (B) The shared `coordEquiv` sending the outer transverse axis to `j₀` -/

omit [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
/-- `LargeCliqueCoord (LargeCliqueCoord (Fin n))` has `n + 1 + 1` elements
(`((Fin n ⊕ Unit) ⊕ Unit)`). -/
theorem card_largeCliqueCoord_largeCliqueCoord_fin :
    Fintype.card (LargeCliqueCoord (LargeCliqueCoord (Fin n))) = n + 1 + 1 := by
  simp [LargeCliqueCoord, Fintype.card_sum]

omit [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
/-- `LargeCliqueCoord (Fin n)` has `n + 1` elements (`Fin n ⊕ Unit`). -/
theorem card_largeCliqueCoord_fin :
    Fintype.card (LargeCliqueCoord (Fin n)) = n + 1 := by
  simp [LargeCliqueCoord, Fintype.card_sum]

/-- **The shared `coordEquiv` for a chosen transverse axis `j₀`.** For any ambient
coordinate axis `j₀ : Fin (n + 1 + 1)`, a chart equivalence
`LargeCliqueCoord (LargeCliqueCoord (Fin n)) ≃ Fin (n + 1 + 1)` sending the outer
transverse coordinate `Sum.inr ()` (`= transverseCoord`) to `j₀`: the
fixed equivalence `largeCliqueCoordEquivLast` (which sends `transverseCoord` to
`Fin.last (n + 1)`) followed by the swap of `Fin.last (n + 1)` and `j₀`. -/
def largeCliqueSharedCoordEquiv (j₀ : Fin (n + 1 + 1)) :
    LargeCliqueCoord (LargeCliqueCoord (Fin n)) ≃ Fin (n + 1 + 1) :=
  (largeCliqueCoordEquivLast n).trans (Equiv.swap (Fin.last (n + 1)) j₀)

@[simp]
theorem largeCliqueSharedCoordEquiv_transverseCoord (j₀ : Fin (n + 1 + 1)) :
    largeCliqueSharedCoordEquiv (n := n) j₀
        (transverseCoord (Base := LargeCliqueCoord (Fin n))) = j₀ := by
  rw [largeCliqueSharedCoordEquiv, Equiv.trans_apply,
    largeCliqueCoordEquivLast_transverseCoord]
  exact Equiv.swap_apply_left _ _

/-- The shared `coordEquiv`'s inner axes (`Sum.inl r`) enumerate every ambient axis
`j ≠ j₀`: surjectivity of `coordEquiv` restricted to the inner coordinates onto the
complement of `j₀`.  This is the `he` hypothesis of `innerReadoutEquiv`. -/
theorem largeCliqueSharedCoordEquiv_inner_surjective (j₀ : Fin (n + 1 + 1)) :
    ∀ j : Fin (n + 1 + 1), j ≠ j₀ →
      ∃ r : LargeCliqueCoord (Fin n),
        largeCliqueSharedCoordEquiv (n := n) j₀ (Sum.inl r) = j := by
  intro j hj
  -- `coordEquiv` is a bijection sending `transverseCoord = Sum.inr ()` to `j₀`,
  -- so its preimage of `j ≠ j₀` is some `Sum.inl r`.
  obtain ⟨c, hc⟩ := (largeCliqueSharedCoordEquiv (n := n) j₀).surjective j
  rcases c with r | u
  · exact ⟨r, hc⟩
  · -- `Sum.inr u = transverseCoord` maps to `j₀`, contradicting `j ≠ j₀`.
    cases u
    rw [show (Sum.inr () : LargeCliqueCoord (LargeCliqueCoord (Fin n))) =
        transverseCoord (Base := LargeCliqueCoord (Fin n)) from rfl,
      largeCliqueSharedCoordEquiv_transverseCoord] at hc
    exact absurd hc.symm hj

/-! ## (C) The aligned `K`-frame for `dFirst` with a transverse coordinate axis -/

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
/-- **Aligned first-family frame with a transverse coordinate axis.** For distinct
represented directions `dFirst ≠ dSecond`, there is a represented frame whose `F`-span is
`dFirst.dir`, together with a coordinate axis `j₀` such that `Pi.single j₀ 1` is not in the
`F`-span of the embedded frame columns.

This is the hypothesis `hj₀` of the inner-readout equivalence `innerReadoutEquiv` and of
`point_indexOfFrameBase_inner_eq_innerReadoutEquiv`. The frame comes from
`exists_alignedKRationalFrame` and the axis from `exists_transverse_coordinate_axis`.

The frame columns need not vanish at `j₀` (`∀ i, frame.1 i j₀ = 0`), and in general they
do not: columns `F`-spanning `dFirst.dir` that all vanish at `j₀` would force
`dFirst.dir = {v : v j₀ = 0}` (both have codimension 1), a coordinate hyperplane. The
outer coordinate is therefore read by a linear functional (see
`PCP.MRLowDegree.Section7.Frame.LinearChartCandidate`), while the inner coordinates (this
lemma and `innerReadoutEquiv`) work for any aligned frame. -/
theorem exists_alignedFirstFrame_transverseAxis
    {dFirst dSecond : RepresentedHyperplaneDirection K F (n + 1)} (hde : dFirst ≠ dSecond) :
    ∃ (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
      (j₀ : Fin (n + 1 + 1)),
      frame.directionSubmodule (K := K) (F := F) =
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dFirst ∧
      Pi.single j₀ (1 : F) ∉
        Submodule.span F (Set.range (fun i =>
          embeddedSubfieldVector (K := K) (F := F) (frame.1 i))) := by
  classical
  obtain ⟨frameD, _A, _hKind, _hpart, hFind, hFsp, _hAnotin, _hAin⟩ :=
    exists_alignedKRationalFrame (K := K) (F := F) (n := n)
      (d := dFirst) (e := dSecond) hde
  set frame : PlowDimRepresentedHyperplaneFrame K F (n + 1) := ⟨frameD, hFind⟩ with hframe
  refine ⟨frame, ?_⟩
  have hdir : PlowDimRepresentedHyperplaneFrame.directionSubmodule (K := K) (F := F) frame =
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dFirst := by
    rw [hframe, PlowDimRepresentedHyperplaneFrame.directionSubmodule]; exact hFsp
  -- A transverse coordinate axis of the codim-1 direction `dFirst.dir`.
  obtain ⟨j₀, hj₀⟩ := exists_transverse_coordinate_axis (F := F)
    (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dFirst)
    (RepresentedHyperplaneDirection.dir_codim_one (K := K) (F := F) (k := n + 1) dFirst)
  refine ⟨j₀, hdir, ?_⟩
  -- `dFirst.dir = directionSubmodule = span of the embedded columns`.
  rw [← hFsp] at hj₀
  exact hj₀

/-! ## (D) The per-node base

The per-node base is built from the transverse coordinate `t = carrierTransverseCoord` of
the node's carrier coset along `e_{j₀}`, relative to an anchor `c₀`
(`carrierTransverseCoord_spec`: `c₀ + t • e_{j₀} - representativeBase ∈ dFirst.dir`).

* With anchor `c₀ = representativeBase`, the base `c₀ + t • e_{j₀}` lies on the node's
  carrier (`singleBase_mem_carrier`).
* With anchor `0`, the base `t • e_{j₀}` lies on the node's carrier
  (`transverseAxisBase_mem_carrier`); it vanishes on the inner axes `j ≠ j₀`
  (`singleBase_inner_zero`, the hypothesis `hbaseInner`) and has value `t` at `j₀`
  (`singleBase_at_j₀`, the hypothesis `hbOuter` once `t = algebraMap (firstCoord node)`).

The carrier identity `carrier (indexOfFrameBase frame base) = carrier (firstNode)` then
follows from `carrier_indexOfFrameBase_eq_of_direction_of_base_mem` (frame direction =
`dFirst.dir`, base on the carrier). -/

omit [Fintype F] [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
/-- **The base `t • e_{j₀}` vanishes off `j₀`.** The base `t • Pi.single j₀ 1` vanishes on
every inner axis `j ≠ j₀`; this is the hypothesis `hbaseInner` of
`firstFamilyInstall_pairExplains_of_linearChart`. -/
theorem singleBase_inner_zero (j₀ : Fin (n + 1 + 1)) (t : F)
    (j : Fin (n + 1 + 1)) (hj : j ≠ j₀) :
    (t • Pi.single j₀ (1 : F) : ManifoldAmbient F (n + 1 + 1)) j = 0 := by
  rw [Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero]

omit [Fintype F] [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
/-- The base `t • Pi.single j₀ 1` has value `t` at the transverse axis `j₀`. -/
theorem singleBase_at_j₀ (j₀ : Fin (n + 1 + 1)) (t : F) :
    (t • Pi.single j₀ (1 : F) : ManifoldAmbient F (n + 1 + 1)) j₀ = t := by
  rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]

open PCP.MRLowDegree.PlowDimFixedCoreSection8CarrierDirectionFiber PCP.MRLowDegree.ReedMuller
omit [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
/-- **The anchored base lies on the node's carrier** (proof of Lemma 7.3). With
anchor `c₀ := representativeBase d a`, transverse axis `A := Pi.single j₀ 1` (so
`A ∉ d.dir`), and `t := carrierTransverseCoord d A c₀ hA a`, the base
`c₀ + t • A` lies in the carrier coset `a.1.1 = representativeBase d a + d.dir`. -/
theorem singleBase_mem_carrier
    (d : RepresentedHyperplaneDirection K F (n + 1)) (j₀ : Fin (n + 1 + 1))
    (hA : (Pi.single j₀ (1 : F) : ManifoldAmbient F (n + 1 + 1)) ∉
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d)
    (a : PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := n + 1) d) :
    (representativeBase (K := K) (F := F) (k := n + 1) d a +
        carrierTransverseCoord (K := K) (F := F) (n := n) d (Pi.single j₀ (1 : F))
          (representativeBase (K := K) (F := F) (k := n + 1) d a) hA a •
          Pi.single j₀ (1 : F) : ManifoldAmbient F (n + 1 + 1)) ∈ a.1.1 := by
  classical
  set c₀ := representativeBase (K := K) (F := F) (k := n + 1) d a with hc₀
  set t := carrierTransverseCoord (K := K) (F := F) (n := n) d (Pi.single j₀ (1 : F)) c₀ hA a
    with ht
  -- carrier `a.1.1 = c₀ + d.dir`, and `c₀ + t • A - c₀ ∈ d.dir` since the coset hits at `t`.
  have hspec := carrierTransverseCoord_spec (K := K) (F := F) (n := n) d
    (Pi.single j₀ (1 : F)) c₀ hA a
  rw [← hc₀, ← ht] at hspec
  rw [carrier_representative_eq_base_add_dir (K := K) (F := F) (k := n + 1) d a]
  refine ⟨t • Pi.single j₀ (1 : F), ?_, ?_⟩
  · -- `t • A ∈ d.dir`, from `c₀ + t • A - c₀ ∈ d.dir`.
    have : c₀ + t • Pi.single j₀ (1 : F) - c₀ = t • Pi.single j₀ (1 : F) := by abel
    rwa [this] at hspec
  · show c₀ + t • Pi.single j₀ (1 : F) = c₀ + t • Pi.single j₀ (1 : F)
    rfl

open PCP.MRLowDegree.PlowDimFixedCoreSection8CarrierDirectionFiber PCP.MRLowDegree.ReedMuller
omit [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
/-- **The zero-anchor base lies on the carrier.** If `A` is transverse to the
direction of a carrier fiber `a`, then with `t := carrierTransverseCoord d A 0 hA a` the
point `t • A` lies on `a`'s carrier. For `A = Pi.single j₀ 1` this base vanishes on all
inner coordinate axes, as the full-chart inner readout requires. -/
theorem transverseAxisBase_mem_carrier
    (d : RepresentedHyperplaneDirection K F (n + 1))
    (A : ManifoldAmbient F (n + 1 + 1))
    (hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d)
    (a : PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := n + 1) d) :
    (carrierTransverseCoord (K := K) (F := F) (n := n) d A 0 hA a • A :
        ManifoldAmbient F (n + 1 + 1)) ∈ a.1.1 := by
  classical
  set z := representativeBase (K := K) (F := F) (k := n + 1) d a with hz
  set t := carrierTransverseCoord (K := K) (F := F) (n := n) d A 0 hA a with ht
  have hspec := carrierTransverseCoord_spec (K := K) (F := F) (n := n) d A 0 hA a
  rw [← ht, ← hz] at hspec
  rw [carrier_representative_eq_base_add_dir (K := K) (F := F) (k := n + 1) d a]
  refine ⟨t • A - z, ?_, ?_⟩
  · simpa using hspec
  · rw [hz]
    abel_nf

omit [Fintype F] [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
/-- A linear functional reads the zero-anchor axis base `t • e_{j₀}` as `t`
whenever it sends the transverse unit `e_{j₀}` to `1`. -/
theorem outerFunctional_singleBase_eq
    (j₀ : Fin (n + 1 + 1)) (t : F)
    (φ : (Fin (n + 1 + 1) → F) →ₗ[F] F)
    (hφj₀ : φ (Pi.single j₀ (1 : F)) = 1) :
    φ (t • Pi.single j₀ (1 : F) : ManifoldAmbient F (n + 1 + 1)) = t := by
  rw [map_smul, hφj₀, smul_eq_mul, mul_one]

open PCP.MRLowDegree.PlowDimFixedCoreSection8CarrierDirectionFiber PCP.MRLowDegree.ReedMuller
omit [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
/-- **Carrier of the anchored first-family install** (proof of Lemma 7.3). With an
aligned frame of direction `d` (`frame.directionSubmodule = d.dir`) and the base
`c₀ + t • e_{j₀}` of `singleBase_mem_carrier`, the install `indexOfFrameBase frame base`
has exactly the carrier of the representative of `a`. This is the hypothesis
`hcarrier` of `candidate_explains_firstNode_of_install`; the proof applies
`carrier_indexOfFrameBase_eq_of_direction_of_base_mem`. -/
theorem carrier_singleBase_install_eq
    (d : RepresentedHyperplaneDirection K F (n + 1)) (j₀ : Fin (n + 1 + 1))
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (hframe : PlowDimRepresentedHyperplaneFrame.directionSubmodule (K := K) (F := F) frame =
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d)
    (hA : (Pi.single j₀ (1 : F) : ManifoldAmbient F (n + 1 + 1)) ∉
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d)
    (a : PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := n + 1) d) :
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
        (indexOfFrameBase (K := K) (F := F) (n := n) frame
          (representativeBase (K := K) (F := F) (k := n + 1) d a +
            carrierTransverseCoord (K := K) (F := F) (n := n) d (Pi.single j₀ (1 : F))
              (representativeBase (K := K) (F := F) (k := n + 1) d a) hA a •
              Pi.single j₀ (1 : F)))).carrier =
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
        (representativeIndex (K := K) (F := F) (k := n + 1) d a)).carrier := by
  classical
  refine carrier_indexOfFrameBase_eq_of_direction_of_base_mem (K := K) (F := F) (n := n)
    frame _ (representativeIndex (K := K) (F := F) (k := n + 1) d a) ?_ ?_
  · -- frame direction = d.dir = representative's directionFSubmodule
    rw [hframe, ← representative_directionFSubmodule_eq_dir (K := K) (F := F) (k := n + 1) d a]
  · -- base on the carrier of the representative index
    rw [show (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
        (representativeIndex (K := K) (F := F) (k := n + 1) d a)).carrier = a.1.1 from
      PlowDimFixedCoreSection8CarrierVertex.carrier_representative (K := K) (F := F)
        (k := n + 1) a.1]
    exact singleBase_mem_carrier (K := K) (F := F) (n := n) d j₀ hA a

open PCP.MRLowDegree.PlowDimFixedCoreSection8CarrierDirectionFiber PCP.MRLowDegree.ReedMuller
omit [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
/-- **Carrier of the zero-anchor first-family install.** With an aligned frame of
direction `d`, the install based at `t • Pi.single j₀ 1` (with
`t = carrierTransverseCoord d _ 0 _ a`) has the same carrier as the selected fiber `a`. -/
theorem carrier_transverseAxisBase_install_eq
    (d : RepresentedHyperplaneDirection K F (n + 1)) (j₀ : Fin (n + 1 + 1))
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (hframe : PlowDimRepresentedHyperplaneFrame.directionSubmodule (K := K) (F := F) frame =
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d)
    (hA : (Pi.single j₀ (1 : F) : ManifoldAmbient F (n + 1 + 1)) ∉
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d)
    (a : PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := n + 1) d) :
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
        (indexOfFrameBase (K := K) (F := F) (n := n) frame
          (carrierTransverseCoord (K := K) (F := F) (n := n) d (Pi.single j₀ (1 : F))
            0 hA a • Pi.single j₀ (1 : F)))).carrier =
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
    exact transverseAxisBase_mem_carrier (K := K) (F := F) (n := n)
      d (Pi.single j₀ (1 : F)) hA a

/-! ## How these lemmas are combined in `exists_cliqueFrame`

For a selected first-family node `a` (direction `dFirst`, `dFirst ≠ dSecond`), the
aligned-frame install is assembled as follows:

1. `exists_alignedFirstFrame_transverseAxis hde` gives `frame` (with
   `frame.directionSubmodule = dFirst.dir`) and a transverse axis `j₀` with
   `hj₀ : Pi.single j₀ 1 ∉ span (embedded columns)`.
2. `largeCliqueSharedCoordEquiv j₀` gives `coordEquiv` with
   `coordEquiv transverseCoord = j₀` (`largeCliqueSharedCoordEquiv_transverseCoord`)
   and `he` (`largeCliqueSharedCoordEquiv_inner_surjective`); `hcard` is
   `card_largeCliqueCoord_fin`.
3. The base is the zero-anchor point `base := t • Pi.single j₀ 1` with `t :=
   carrierTransverseCoord dFirst (Pi.single j₀ 1) 0 hA a`, which is compatible with the
   functional full chart (`PCP.MRLowDegree.Section7.Frame.LinearChartCandidate`):
   * `hbaseInner` (the base vanishes on the inner axes `coordEquiv (Sum.inl r) ≠ j₀`):
     `singleBase_inner_zero` at `j := coordEquiv (Sum.inl r)`, using
     `coordEquiv (Sum.inl r) ≠ j₀` (injectivity of `coordEquiv` and
     `coordEquiv transverseCoord = j₀`);
   * the outer functional value `φ base = t`: `outerFunctional_singleBase_eq`,
     given `φ (Pi.single j₀ 1) = 1`;
   * `hinner`: `point_indexOfFrameBase_inner_eq_innerReadoutEquiv`
     applied to `(frame, base, coordEquiv, j₀, hj₀, he, hcard, hbaseInner)`, giving
     `chartEquiv := innerReadoutEquiv …`;
   * the carrier identity `carrier (install) = carrier (representativeIndex dFirst a)`:
     `carrier_transverseAxisBase_install_eq`.
4. The functional chart supplies `φ` with `ker φ = dFirst.dir`, so the frame
   columns vanish under `φ`; no vanishing of the columns at `j₀` is needed. -/

end

end
end PCP.MRLowDegree
