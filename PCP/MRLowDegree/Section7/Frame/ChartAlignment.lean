import PCP.MRLowDegree.Section7.Frame.Geometry
import PCP.MRLowDegree.Section7.Frame.RationalBasis
import PCP.MRLowDegree.Section4.BaseChangeComplement
import PCP.MRLowDegree.Section7.Carrier.Product

/-!
# Chart alignment and aligned `y`-bases for Lemma 7.3

This module proves the chart algebra and the facts about `K`-rational aligned `y`-bases and
carrier offsets used in the proof of Lemma 7.3 of Moshkovitz–Raz, *Sub-constant error low
degree test of almost-linear size*.  Here `K ⊆ F` is the subfield, and the *carrier* of a
flat is its set of ambient points.

A transverse line need not lie inside an arbitrary clique cut: requiring this
would force two distinct cut directions to coincide.  The paper handles arbitrary cuts by a
Schwartz–Zippel argument on the fraction of points of `s`; the large-clique theorem is
`PCP.MRLowDegree.Lemma73Carrier.largeClique_componentProvider`.

## Main results

* Chart algebra: `coord_symm_eq_iff_point_eq`, `coincidentPoint_of_point_eq`.  For a
  `SubfieldAffineFlat s`, the chart equation `s.coordinateEquivCarrier.symm ⟨x, hx⟩ = v` is
  equivalent to the ambient equation `x = s.point v`, so prescribed-coordinate existentials
  reduce to single ambient point equations.
* Recomputation against an adapted frame: `point_largeCliquePoint_eq_base_add_sum`,
  `coincidesSel_of_normalForm`, `carrier_eq_of_base_eq_of_directionFSubmodule_eq`.
* `K`-rational aligned bases: `exists_alignedKRationalBasis`, `exists_alignedKRationalBlocks`,
  `exists_alignedKRationalFrame`, together with `restEquivFin` and
  `carrier_eq_of_base_mem_coset_of_directionFSubmodule_eq`.
* Transverse coordinates: `exists_unique_transverse_coord`,
  `transverse_coord_injective_of_carrier_ne`, and the carrier transverse coordinate
  `carrierTransverseCoord` (with `_spec`/`_injective`/`_injOn`), which gives the distinct node
  scalars `cᵢ` of the paper; `carrierFirstCoord`/`carrierSecondCoord` are its instances for
  the two selected directions.
-/

namespace PCP.MRLowDegree
section

open DHK
open PCP.Graph
open Section8.FixedCore.FlatIndexed

noncomputable section

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F]
variable {n : ℕ}

/-! ## Chart algebra: reducing `symm`-equalities to point equalities -/

omit [Fintype K] [Fintype F] in
/-- The chart equation `s.coordinateEquivCarrier.symm ⟨x, hx⟩ = v`
is equivalent to the ambient point equation `x = s.point v`.  This removes
`Classical.choose` from incidence arguments. -/
theorem coord_symm_eq_iff_point_eq
    {k m : ℕ} (s : SubfieldAffineFlat K F k m) {x : Fin m → F}
    (hx : x ∈ s.carrier) (v : Fin k → F) :
    s.coordinateEquivCarrier.symm ⟨x, hx⟩ = v ↔ x = s.point v := by
  constructor
  · intro h
    have hap : s.coordinateEquivCarrier (s.coordinateEquivCarrier.symm ⟨x, hx⟩) =
        s.coordinateEquivCarrier v := by rw [h]
    rw [Equiv.apply_symm_apply] at hap
    have := congrArg (Subtype.val) hap
    simpa using this
  · intro h
    -- `⟨x, hx⟩ = coordinateEquivCarrier v`, so `symm` of it is `v`.
    have hsub : (⟨x, hx⟩ : {y : Fin m → F // y ∈ s.carrier}) = s.coordinateEquivCarrier v := by
      apply Subtype.ext
      simpa using h
    rw [hsub, Equiv.symm_apply_apply]

omit [Fintype K] [Fintype F] in
/-- **Coincident point.**  If `s₁.point u₁ = s₂.point u₂`, then `x := s₁.point u₁` lies on
both carriers and has chart coordinates `u₁` in `s₁` and `u₂` in `s₂`.  This is the
existential content of the field `hselGeom` and of the point half of the field `hcutGeom`
of `PlowDimLargeCliqueFrameExtraction`. -/
theorem coincidentPoint_of_point_eq
    {k₁ k₂ m : ℕ} (s₁ : SubfieldAffineFlat K F k₁ m) (s₂ : SubfieldAffineFlat K F k₂ m)
    (u₁ : Fin k₁ → F) (u₂ : Fin k₂ → F) (h : s₁.point u₁ = s₂.point u₂) :
    ∃ (x : Fin m → F) (hx₁ : x ∈ s₁.carrier) (hx₂ : x ∈ s₂.carrier),
      s₁.coordinateEquivCarrier.symm ⟨x, hx₁⟩ = u₁ ∧
        s₂.coordinateEquivCarrier.symm ⟨x, hx₂⟩ = u₂ := by
  refine ⟨s₁.point u₁, s₁.point_mem_carrier u₁, h ▸ s₂.point_mem_carrier u₂, ?_, ?_⟩
  · exact (coord_symm_eq_iff_point_eq s₁ _ u₁).2 rfl
  · exact (coord_symm_eq_iff_point_eq s₂ _ u₂).2 h

/-! ## Recomputation against an adapted frame

With each carrier re-expressed against the fixed adapted ambient basis `{R₁..Rₙ, A, B}`
(`exists_alignedKRationalBasis`), the `.point` evaluation of a flat against a relabeled
`largeCliquePoint rest t (ρ s)` decomposes as

  `s.base + Σⱼ rest(j) • (R-axis column at j)  +  t • (transverse column)`,

where the relabeling `ρ` sends the `R`-axis indices to `Sum.inl …` and the
transverse index to `Sum.inr ()`.  When the bases are in normal form, this reduces the two
sides of the point coincidence for selected slices to the same ambient point.  (With the
per-slice frames instead of the adapted basis, the coincidence fails for every relabeling.)

The lemma below is the linear algebra: `point` of a relabeled
`largeCliquePoint` is `base` plus the `directionVector` of the relabeled vector,
and that `directionVector` is `Σⱼ (largeCliquePoint rest t (ρ j)) • column j`. -/

omit [Fintype K] [Fintype F] in
/-- **Point recomputation in a frame.**  For a flat `s` of ambient coordinate dimension
`n + 1`, evaluating `s.point` against a relabeled `largeCliquePoint rest t ∘ ρ` gives `s.base`
plus the `F`-combination of the frame columns with the relabeled coefficients.  This holds
for every frame, by linearity of `directionVector`. -/
theorem point_largeCliquePoint_eq_base_add_sum
    {Rest : Type*}
    (s : SubfieldAffineFlat K F (n + 1) (n + 1 + 1))
    (ρ : Fin (n + 1) → LargeCliqueCoord Rest)
    (rest : Rest → F) (t : F) :
    s.point (fun j => largeCliquePoint rest t (ρ j)) =
      s.base +
        ∑ j : Fin (n + 1),
          (largeCliquePoint rest t (ρ j)) •
            embeddedSubfieldVector (K := K) (F := F) (s.direction j) := by
  rw [SubfieldAffineFlat.point, SubfieldAffineFlat.directionVector_eq_sum]

omit [Fintype K] [Fintype F] in
/-- **Normal-form coincidence.**  Given two flats `s₁ s₂` of ambient coordinate dimension
`n + 1` (the re-framed first- and second-family slices), two relabelings `ρ₁ ρ₂`, and
offsets `t₁ t₂`, the two relabeled `.point` evaluations coincide as ambient points provided
the adapted-frame normal form `hnf` holds:

  `s₁.base + Σⱼ rest(ρ₁'-image) • col + t₂ • (transverse col of s₁)`
    `= s₂.base + Σⱼ rest(ρ₂'-image) • col + t₁ • (transverse col of s₂)`.

In the setting of Proposition 3.2 both sides equal the ambient point
`Σ (pᵢ+rest i) Rᵢ + t₁ • A + t₂ • B`.  The proof rewrites both sides
with `point_largeCliquePoint_eq_base_add_sum`. -/
theorem coincidesSel_of_normalForm
    {Rest : Type*}
    (s₁ s₂ : SubfieldAffineFlat K F (n + 1) (n + 1 + 1))
    (ρ₁ ρ₂ : Fin (n + 1) → LargeCliqueCoord Rest)
    (rest : Rest → F) (t₁ t₂ : F)
    (hnf :
      s₁.base +
          ∑ j : Fin (n + 1),
            (largeCliquePoint rest t₂ (ρ₁ j)) •
              embeddedSubfieldVector (K := K) (F := F) (s₁.direction j) =
        s₂.base +
          ∑ j : Fin (n + 1),
            (largeCliquePoint rest t₁ (ρ₂ j)) •
              embeddedSubfieldVector (K := K) (F := F) (s₂.direction j)) :
    s₁.point (fun j => largeCliquePoint rest t₂ (ρ₁ j)) =
      s₂.point (fun j => largeCliquePoint rest t₁ (ρ₂ j)) := by
  rw [point_largeCliquePoint_eq_base_add_sum (K := K) (F := F) s₁ ρ₁ rest t₂,
    point_largeCliquePoint_eq_base_add_sum (K := K) (F := F) s₂ ρ₂ rest t₁]
  exact hnf

omit [Fintype K] [Fintype F] in
/-- **Equal base and direction give equal carriers.**  Two flats with the same base and the
same `F`-direction submodule have the same carrier (by
`carrier_eq_base_add_directionFSubmodule`).  So re-framing a slice (for instance with the
frame `{R₁..Rₙ, B}` instead of a per-slice frame of `d.dir`) does not change its carrier,
and coincidence conditions may be checked against the fixed frame. -/
theorem carrier_eq_of_base_eq_of_directionFSubmodule_eq
    {k k' m : ℕ}
    (s : SubfieldAffineFlat K F k m) (t : SubfieldAffineFlat K F k' m)
    (hbase : s.base = t.base)
    (hdir : s.directionFSubmodule = t.directionFSubmodule) :
    s.carrier = t.carrier := by
  rw [SubfieldAffineFlat.carrier_eq_base_add_directionFSubmodule s,
    SubfieldAffineFlat.carrier_eq_base_add_directionFSubmodule t, hbase, hdir]

/-! ## `K`-rational decomposition for the aligned `y`-basis

A `K`-rational ambient decomposition adapted to two distinct represented directions. -/

omit [Fintype K] [Fintype F] in
/-- A represented direction's `F`-submodule is the base change of a `K`-submodule:
the `K`-span of the rows of a spanning frame (the frame stored in the represented
direction). -/
theorem dir_eq_baseChangeSpan (d : RepresentedHyperplaneDirection K F (n + 1)) :
    ∃ V : Submodule K (ManifoldAmbient K (n + 1 + 1)),
      baseChangeSpan (F := F) V =
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d := by
  classical
  rcases d.2 with ⟨frame, hframe⟩
  refine ⟨Submodule.span K (Set.range fun i : Fin (n + 1) => frame.1 i), ?_⟩
  rw [RepresentedHyperplaneDirection.dir, ← hframe,
    PlowDimRepresentedHyperplaneFrame.directionSubmodule]
  rw [baseChangeSpan_eq_span_image_of_span_eq
    (s := Set.range fun i : Fin (n + 1) => frame.1 i) (V := _) rfl]
  congr 1
  rw [← Set.range_comp]
  rfl

omit [Fintype K] [Fintype F] in
/-- **`K`-rational ambient decomposition (the linear-algebra half of Proposition 3.2).**  For
two distinct represented directions `d ≠ e`, there are `K`-submodules `Vshared`,
`VB`, `VA` of `K^{n+2}` whose base changes give

* `baseChangeSpan Vshared = d.dir ⊓ e.dir`  (the shared `{R₁..Rₙ}` span),
* `baseChangeSpan VB` a relative complement of the shared meet inside `d.dir`
  (the `B`-line: meet `⊥`, join `d.dir`),
* `baseChangeSpan VA` a relative complement of the shared meet inside `e.dir`
  (the `A`-line: meet `⊥`, join `e.dir`).

These are the blocks of the `K`-rational aligned basis; the per-slice frames are built from
them. -/
theorem exists_alignedKRationalBasis
    {d e : RepresentedHyperplaneDirection K F (n + 1)} (_hde : d ≠ e) :
    ∃ (Vshared VB VA : Submodule K (ManifoldAmbient K (n + 1 + 1))),
      baseChangeSpan (F := F) Vshared =
          (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d) ⊓
            (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) e) ∧
        baseChangeSpan (F := F) Vshared ⊓ baseChangeSpan (F := F) VB = ⊥ ∧
        baseChangeSpan (F := F) Vshared ⊔ baseChangeSpan (F := F) VB =
          RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d ∧
        baseChangeSpan (F := F) Vshared ⊓ baseChangeSpan (F := F) VA = ⊥ ∧
        baseChangeSpan (F := F) Vshared ⊔ baseChangeSpan (F := F) VA =
          RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) e := by
  classical
  obtain ⟨Vd, hVd⟩ := dir_eq_baseChangeSpan (K := K) (F := F) d
  obtain ⟨Ve, hVe⟩ := dir_eq_baseChangeSpan (K := K) (F := F) e
  have hshared : baseChangeSpan (F := F) (Vd ⊓ Ve) =
      (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d) ⊓
        (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) e) := by
    rw [← baseChangeSpan_inf_eq, hVd, hVe]
  obtain ⟨WB, _hWBinf, _hWBsup, hFBinf, hFBsup⟩ :=
    exists_baseChangeSpan_complement (F := F) (V₁ := Vd ⊓ Ve) (V₂ := Vd) inf_le_left
  obtain ⟨WA, _hWAinf, _hWAsup, hFAinf, hFAsup⟩ :=
    exists_baseChangeSpan_complement (F := F) (V₁ := Vd ⊓ Ve) (V₂ := Ve) inf_le_right
  exact ⟨Vd ⊓ Ve, WB, WA, hshared, hFBinf, by rw [hFBsup, hVd], hFAinf, by rw [hFAsup, hVe]⟩

/-! ## Frame-alignment lemmas

* `restEquivFin`: `Rest ≃ Fin n` from a chart equivalence `coordEquiv`;
* `carrier_eq_of_base_mem_coset_of_directionFSubmodule_eq`: the coset
  generalization of `carrier_eq_of_base_eq_of_directionFSubmodule_eq`;
* `exists_basis_image_of_finrank_eq` / `exists_spanning_vector_of_finrank_one`:
  ambient `K`-frames for each block;
* `exists_alignedKRationalBlocks`: the `K`-level `finrank`/disjointness
  form of `exists_alignedKRationalBasis`;
* `exists_alignedKRationalFrame`: the `K`-rational aligned frame of the
  first direction `d` (the shared block followed by the `B`-line), with its
  base-changed `F`-frame of `d.dir` and the transverse vector `A ∉ d.dir`;
* the transverse-coordinate facts for an arbitrary codimension-1 `F`-submodule `W`
  (`exists_unique_transverse_coord`, `transverse_coord_injective_of_carrier_ne`),
  which apply to both `d.dir` and `e.dir`. -/

omit [Fintype K] [Fintype F] in
/-- **Rest equivalence.**  A chart equivalence
`coordEquiv : ((Rest ⊕ Unit) ⊕ Unit) ≃ Fin (n + 1 + 1)` gives `Rest ≃ Fin n`
by a `Nat.card` count. -/
def restEquivFin {Rest : Type*}
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (n + 1 + 1)) :
    Rest ≃ Fin n := by
  classical
  -- transport finiteness through the equivalence
  haveI hfinSum : Finite (LargeCliqueCoord (LargeCliqueCoord Rest)) :=
    Finite.of_equiv _ coordEquiv.symm
  haveI hfinRest : Finite Rest :=
    Finite.of_injective
      (f := fun r : Rest => (Sum.inl (Sum.inl r) :
        LargeCliqueCoord (LargeCliqueCoord Rest)))
      (by intro a b h; simpa using h)
  -- card count
  have hcard : Nat.card Rest = n := by
    have hEq : Nat.card (LargeCliqueCoord (LargeCliqueCoord Rest)) = n + 1 + 1 := by
      rw [Nat.card_eq_of_bijective coordEquiv coordEquiv.bijective, Nat.card_eq_fintype_card,
        Fintype.card_fin]
    have hsum1 : Nat.card (LargeCliqueCoord (LargeCliqueCoord Rest)) =
        Nat.card (LargeCliqueCoord Rest) + 1 := by
      rw [LargeCliqueCoord, Nat.card_sum]; simp
    have hsum2 : Nat.card (LargeCliqueCoord Rest) = Nat.card Rest + 1 := by
      rw [LargeCliqueCoord, Nat.card_sum]; simp
    omega
  exact (Finite.equivFinOfCardEq hcard)

omit [Fintype K] [Fintype F] in
/-- **Coset carrier equality.**  Two flats with the same `F`-direction submodule
whose base points lie in the same coset (`s.base - t.base ∈ s.directionFSubmodule`)
have the same carrier.  Generalizes `carrier_eq_of_base_eq_of_directionFSubmodule_eq`
(the equal-base case) to the coset case. -/
theorem carrier_eq_of_base_mem_coset_of_directionFSubmodule_eq
    {k k' m : ℕ}
    (s : SubfieldAffineFlat K F k m) (t : SubfieldAffineFlat K F k' m)
    (hdir : s.directionFSubmodule = t.directionFSubmodule)
    (hbase : s.base - t.base ∈ s.directionFSubmodule) :
    s.carrier = t.carrier := by
  rw [SubfieldAffineFlat.carrier_eq_base_add_directionFSubmodule s,
    SubfieldAffineFlat.carrier_eq_base_add_directionFSubmodule t]
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(s.base - t.base) + v, ?_, ?_⟩
    · exact Submodule.add_mem _ (hdir ▸ hbase) (hdir ▸ hv)
    · simp only; abel
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w - (s.base - t.base), ?_, ?_⟩
    · exact Submodule.sub_mem _ (hdir ▸ hw) hbase
    · simp only; abel

omit [Fintype K] [Fintype F] in
/-- **Ambient basis image of a finite-dimensional submodule.**  A `K`-submodule
`V ⊆ K^m` of `finrank r` admits a `K`-linearly independent ambient frame
`b : Fin r → (Fin m → K)` whose span is exactly `V` (the image of a finite basis
of `V` under the inclusion). -/
theorem exists_basis_image_of_finrank_eq
    {m : ℕ} (V : Submodule K (Fin m → K)) {r : ℕ} (hr : Module.finrank K V = r) :
    ∃ b : Fin r → (Fin m → K),
      LinearIndependent K b ∧ Submodule.span K (Set.range b) = V := by
  classical
  let bas : Module.Basis (Fin r) K V := Module.finBasisOfFinrankEq K V hr
  refine ⟨fun i => (bas i : Fin m → K), ?_, ?_⟩
  · exact bas.linearIndependent.map' V.subtype (by simp [Submodule.ker_subtype])
  · have hsp : Submodule.span K (Set.range (fun i => bas i)) = (⊤ : Submodule K V) := bas.span_eq
    have h2 := congrArg (Submodule.map V.subtype) hsp
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h2
    have hrange : (Set.range fun i => ((bas i : Fin m → K))) =
        V.subtype '' (Set.range fun i => bas i) := by rw [← Set.range_comp]; rfl
    rw [hrange]; exact h2

omit [Fintype K] [Fintype F] in
/-- **`K`-level aligned blocks.**  The conclusion of `exists_alignedKRationalBasis` in
`K`-level form: the shared block `Vshared` has `K`-dimension `n`, the `B`- and
`A`-lines `VB`/`VA` have `K`-dimension `1`, and each meets `Vshared` trivially
over `K` (transported from the `F`-level meet by injectivity of base change). -/
theorem exists_alignedKRationalBlocks
    {d e : RepresentedHyperplaneDirection K F (n + 1)} (hde : d ≠ e) :
    ∃ (Vshared VB VA : Submodule K (ManifoldAmbient K (n + 1 + 1))),
      baseChangeSpan (F := F) Vshared =
          (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d) ⊓
            (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) e) ∧
        baseChangeSpan (F := F) (Vshared ⊔ VB) =
          RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d ∧
        baseChangeSpan (F := F) (Vshared ⊔ VA) =
          RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) e ∧
        Module.finrank K Vshared = n ∧
        Module.finrank K VB = 1 ∧ Module.finrank K VA = 1 ∧
        Vshared ⊓ VB = ⊥ ∧ Vshared ⊓ VA = ⊥ := by
  classical
  obtain ⟨Vshared, VB, VA, hVshared, hVBinf, hVBsup, hVAinf, hVAsup⟩ :=
    exists_alignedKRationalBasis (K := K) (F := F) (d := d) (e := e) hde
  -- K-level finrank of the shared block
  have hfshared : Module.finrank K Vshared = n := by
    have h1 := finrank_baseChangeSpan (F := F) Vshared
    rw [hVshared] at h1
    rw [← h1, dir_inf_finrank_eq (K := K) (F := F) hde]
  -- K-level finrank of the B-line
  have hfB : Module.finrank K VB = 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (baseChangeSpan (F := F) Vshared) (baseChangeSpan (F := F) VB)
    rw [hVBinf, hVBsup, dir_finrank_eq (K := K) (F := F) d, finrank_bot,
      finrank_baseChangeSpan (F := F) Vshared, hfshared] at hsum
    have h2 : Module.finrank F (baseChangeSpan (F := F) VB) = 1 := by omega
    rwa [finrank_baseChangeSpan (F := F) VB] at h2
  -- K-level finrank of the A-line
  have hfA : Module.finrank K VA = 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (baseChangeSpan (F := F) Vshared) (baseChangeSpan (F := F) VA)
    rw [hVAinf, hVAsup, dir_finrank_eq (K := K) (F := F) e, finrank_bot,
      finrank_baseChangeSpan (F := F) Vshared, hfshared] at hsum
    have h2 : Module.finrank F (baseChangeSpan (F := F) VA) = 1 := by omega
    rwa [finrank_baseChangeSpan (F := F) VA] at h2
  -- K-level disjointness, transported from the F-level meets
  have hdisjB : Vshared ⊓ VB = ⊥ := by
    apply baseChangeSpan_injective (F := F)
    rw [baseChangeSpan_inf, hVBinf, baseChangeSpan_bot]
  have hdisjA : Vshared ⊓ VA = ⊥ := by
    apply baseChangeSpan_injective (F := F)
    rw [baseChangeSpan_inf, hVAinf, baseChangeSpan_bot]
  refine ⟨Vshared, VB, VA, hVshared, ?_, ?_, hfshared, hfB, hfA, hdisjB, hdisjA⟩
  · rw [baseChangeSpan_sup]; exact hVBsup
  · rw [baseChangeSpan_sup]; exact hVAsup

omit [Fintype K] [Fintype F] in
/-- **Transverse coordinate (existence and uniqueness).**  For a codimension-1
`F`-submodule `W` of `F^m` (`finrank (ambient ⧸ W) = 1`), a transverse vector
`A ∉ W`, an anchor `c₀`, and a coset point `c`, there is a unique scalar `t`
with `c₀ + t • A` in the coset `c + W` (equivalently `c₀ + t • A - c ∈ W`), because the
quotient is the `F`-line generated by the nonzero image `Submodule.Quotient.mk A`. -/
theorem exists_unique_transverse_coord
    {m : ℕ} (W : Submodule F (Fin m → F))
    (hcodim : Module.finrank F ((Fin m → F) ⧸ W) = 1)
    (A : Fin m → F) (hA : A ∉ W) (c₀ c : Fin m → F) :
    ∃! t : F, c₀ + t • A - c ∈ W := by
  classical
  have hbridge : ∀ t : F, (c₀ + t • A - c ∈ W) ↔
      (t • (Submodule.Quotient.mk A : (Fin m → F) ⧸ W) = Submodule.Quotient.mk (c - c₀)) := by
    intro t
    rw [← Submodule.Quotient.mk_eq_zero W,
      show (c₀ + t • A - c) = t • A - (c - c₀) by abel,
      Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, sub_eq_zero, eq_comm]
  have hmkA_ne : (Submodule.Quotient.mk A : (Fin m → F) ⧸ W) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]; exact hA
  have hspan :=
    (finrank_eq_one_iff_of_nonzero' (Submodule.Quotient.mk A : (Fin m → F) ⧸ W) hmkA_ne).1 hcodim
  obtain ⟨t, ht⟩ := hspan (Submodule.Quotient.mk (c - c₀))
  refine ⟨t, (hbridge t).2 ht, ?_⟩
  intro t' ht'
  have hbr := (hbridge t').1 ht'
  have heq : t' • (Submodule.Quotient.mk A : (Fin m → F) ⧸ W) =
      t • (Submodule.Quotient.mk A) := by rw [hbr, ht]
  exact smul_left_injective F hmkA_ne heq

omit [Fintype K] [Fintype F] in
/-- **Transverse coordinate (injectivity across distinct cosets).**  If two
coset points `c c'` lie in different cosets of the codimension-1 `W`
(`c - c' ∉ W`), then their transverse coordinates against a common anchor `c₀`
and transverse vector `A` differ. -/
theorem transverse_coord_injective_of_carrier_ne
    {m : ℕ} (W : Submodule F (Fin m → F))
    (A c₀ c c' : Fin m → F) (t t' : F)
    (ht : c₀ + t • A - c ∈ W) (ht' : c₀ + t' • A - c' ∈ W)
    (hne : c - c' ∉ W) : t ≠ t' := by
  intro htt
  subst htt
  have hsub : (c₀ + t • A - c) - (c₀ + t • A - c') ∈ W := Submodule.sub_mem _ ht ht'
  have hc'c : c' - c ∈ W := by
    have heq : (c₀ + t • A - c) - (c₀ + t • A - c') = c' - c := by abel
    rwa [heq] at hsub
  have hcc' : c - c' ∈ W := by
    rw [show c - c' = -(c' - c) by abel]; exact Submodule.neg_mem _ hc'c
  exact hne hcc'

omit [Fintype K] [Fintype F] in
/-- A `K`-submodule of `finrank 1` is the `K`-span of a single nonzero vector. -/
theorem exists_spanning_vector_of_finrank_one
    {m : ℕ} (V : Submodule K (Fin m → K)) (hr : Module.finrank K V = 1) :
    ∃ v : Fin m → K, v ≠ 0 ∧ Submodule.span K {v} = V := by
  classical
  obtain ⟨b, hbind, hbsp⟩ := exists_basis_image_of_finrank_eq (K := K) V hr
  refine ⟨b 0, ?_, ?_⟩
  · simpa using hbind.ne_zero 0
  · rw [← hbsp]; congr 1; rw [Set.range_unique]; rfl

omit [Fintype K] [Fintype F] in
/-- **Aligned `K`-frame for the first direction `d`.**  For `d ≠ e` there are a frame
`frameD : Fin (n + 1) → K^{n+2}` and a vector `A` such that `frameD` is `K`-linearly
independent, the span of its first `n` columns joined with the span of its last column is
the span of the whole frame, its base change is an `F`-linearly independent frame spanning
`d.dir`, and the image of `A` lies in `e.dir` but not in `d.dir`.  In the proof, the first
`n` columns are a frame of the shared block `Vshared`, the last column generates the
`B`-line `VB`, and `A` generates the `A`-line `VA`.  This is the `K`-rational aligned frame
of Proposition 3.2 for the first direction. -/
theorem exists_alignedKRationalFrame
    {d e : RepresentedHyperplaneDirection K F (n + 1)} (hde : d ≠ e) :
    ∃ (frameD : Fin (n + 1) → (ManifoldAmbient K (n + 1 + 1)))
      (A : ManifoldAmbient K (n + 1 + 1)),
      LinearIndependent K frameD ∧
      Submodule.span K (Set.range (frameD ∘ Fin.castSucc)) ⊔
          Submodule.span K {frameD (Fin.last n)} =
        Submodule.span K (Set.range frameD) ∧
      LinearIndependent F
        (fun i => embeddedSubfieldVector (K := K) (F := F) (frameD i)) ∧
      Submodule.span F
          (Set.range fun i => embeddedSubfieldVector (K := K) (F := F) (frameD i)) =
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d ∧
      embeddedSubfieldVector (K := K) (F := F) A ∉
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d ∧
      embeddedSubfieldVector (K := K) (F := F) A ∈
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) e := by
  classical
  obtain ⟨Vshared, VB, VA, hVshared, hVBsup, hVAsup, hfshared, hfB, hfA, hdisjB, hdisjA⟩ :=
    exists_alignedKRationalBlocks (K := K) (F := F) (d := d) (e := e) hde
  -- per-block ambient frames
  obtain ⟨bS, hSind, hSsp⟩ := exists_basis_image_of_finrank_eq (K := K) Vshared hfshared
  obtain ⟨bvec, hbvec_ne, hbvec_sp⟩ := exists_spanning_vector_of_finrank_one (K := K) VB hfB
  -- the snoc frame
  set frameD : Fin (n + 1) → (ManifoldAmbient K (n + 1 + 1)) := Fin.snoc bS bvec with hframeD
  -- bvec ∉ span (range bS) = Vshared
  have hbvec_notin : bvec ∉ Submodule.span K (Set.range bS) := by
    rw [hSsp]
    intro hmem
    have hbVB : bvec ∈ VB := by rw [← hbvec_sp]; exact Submodule.mem_span_singleton_self bvec
    have : bvec ∈ Vshared ⊓ VB := ⟨hmem, hbVB⟩
    rw [hdisjB, Submodule.mem_bot] at this
    exact hbvec_ne this
  -- K-independence
  have hKind : LinearIndependent K frameD := hSind.finSnoc hbvec_notin
  -- first n columns and last column
  have hinit : frameD ∘ Fin.castSucc = bS := by
    funext i; simp [hframeD, Fin.snoc_castSucc]
  have hlast : frameD (Fin.last n) = bvec := by simp [hframeD, Fin.snoc_last]
  -- span of the whole frame = Vshared ⊔ VB
  have hsp_frame : Submodule.span K (Set.range frameD) = Vshared ⊔ VB := by
    rw [hframeD, Fin.range_snoc, Submodule.span_insert, hSsp, hbvec_sp, sup_comm]
  -- the partition span identity
  have hpart : Submodule.span K (Set.range (frameD ∘ Fin.castSucc)) ⊔
      Submodule.span K {frameD (Fin.last n)} = Submodule.span K (Set.range frameD) := by
    rw [hinit, hlast, hSsp, hbvec_sp, hsp_frame]
  -- F-independence of the base change
  have hFind : LinearIndependent F
      (fun i => embeddedSubfieldVector (K := K) (F := F) (frameD i)) :=
    linearIndependent_embeddedSubfieldVector_of_linearIndependent (K := K) (F := F) hKind
  -- the F-span equals d.dir
  have hFsp : Submodule.span F
      (Set.range fun i => embeddedSubfieldVector (K := K) (F := F) (frameD i)) =
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d := by
    have hbcs : baseChangeSpan (F := F) (Submodule.span K (Set.range frameD)) =
        Submodule.span F
          (Set.range fun i => embeddedSubfieldVector (K := K) (F := F) (frameD i)) := by
      rw [baseChangeSpan_eq_span_image_of_span_eq (s := Set.range frameD) rfl, ← Set.range_comp]
      rfl
    rw [← hbcs, hsp_frame, hVBsup]
  -- the A-vector from VA
  obtain ⟨A, hA_ne, hA_sp⟩ := exists_spanning_vector_of_finrank_one (K := K) VA hfA
  have hA_in_VA : A ∈ VA := by rw [← hA_sp]; exact Submodule.mem_span_singleton_self A
  have hembA_in_e : embeddedSubfieldVector (K := K) (F := F) A ∈
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) e := by
    rw [← hVAsup]
    exact embeddedSubfieldVector_mem_baseChangeSpan (Submodule.mem_sup_right hA_in_VA)
  have hembA_notin_d : embeddedSubfieldVector (K := K) (F := F) A ∉
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d := by
    intro hmem
    -- `A ∈ d.dir ⊓ e.dir = baseChangeSpan Vshared` and `A ∈ baseChangeSpan VA`, whose meet is `⊥`
    have hmeet : embeddedSubfieldVector (K := K) (F := F) A ∈
        baseChangeSpan (F := F) Vshared := by
      rw [hVshared]; exact ⟨hmem, hembA_in_e⟩
    have hinVA : embeddedSubfieldVector (K := K) (F := F) A ∈ baseChangeSpan (F := F) VA :=
      embeddedSubfieldVector_mem_baseChangeSpan hA_in_VA
    have hbot : embeddedSubfieldVector (K := K) (F := F) A ∈
        baseChangeSpan (F := F) Vshared ⊓ baseChangeSpan (F := F) VA := ⟨hmeet, hinVA⟩
    rw [← baseChangeSpan_inf, hdisjA, baseChangeSpan_bot, Submodule.mem_bot] at hbot
    have hAeq : A = 0 := by
      have hembzero : embeddedSubfieldVector (K := K) (F := F) A =
          embeddedSubfieldVector (K := K) (F := F) (0 : ManifoldAmbient K (n + 1 + 1)) := by
        rw [embeddedSubfieldVector_zero]; exact hbot
      exact embeddedSubfieldVector_injective hembzero
    exact hA_ne hAeq
  exact ⟨frameD, A, hKind, hpart, hFind, hFsp, hembA_notin_d, hembA_in_e⟩

/-! ## Carrier transverse offsets

The node scalars `cᵢ` in the proof of Lemma 7.3 are the transverse (`A`-dual) coordinates of
the base points of the slice carriers.  For a slice `a` over direction `d` (with transverse
axis `A ∉ d.dir` and anchor `c₀`), `carrierTransverseCoord` is the unique `t` with
`c₀ + t • A` in the coset of `a`'s carrier (`exists_unique_transverse_coord`).  Distinct
carrier slices have base points in distinct cosets
(`representativeBase_sub_not_mem_direction_of_ne`), hence distinct coordinates
(`transverse_coord_injective_of_carrier_ne`). -/

open PCP.MRLowDegree.PlowDimFixedCoreSection8CarrierDirectionFiber PCP.MRLowDegree.ReedMuller
/-- **Carrier transverse coordinate.**  The unique scalar `t` with
`c₀ + t • A - representativeBase a ∈ d.dir`, where `A ∉ d.dir` (so the coset of
`a`'s carrier is hit at a unique transverse coordinate). -/
noncomputable def carrierTransverseCoord
    (d : RepresentedHyperplaneDirection K F (n + 1))
    (A c₀ : ManifoldAmbient F (n + 1 + 1))
    (hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d)
    (a : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) d) : F :=
  (exists_unique_transverse_coord
    (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d)
    (RepresentedHyperplaneDirection.dir_codim_one (K := K) (F := F) (k := n + 1) d)
    A hA c₀ (representativeBase (K := K) (F := F) (k := n + 1) d a)).choose

open PCP.MRLowDegree.PlowDimFixedCoreSection8CarrierDirectionFiber PCP.MRLowDegree.ReedMuller
/-- The defining membership of `carrierTransverseCoord`. -/
theorem carrierTransverseCoord_spec
    (d : RepresentedHyperplaneDirection K F (n + 1))
    (A c₀ : ManifoldAmbient F (n + 1 + 1))
    (hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d)
    (a : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) d) :
    c₀ + carrierTransverseCoord (K := K) (F := F) (n := n) d A c₀ hA a • A -
        representativeBase (K := K) (F := F) (k := n + 1) d a ∈
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d :=
  (exists_unique_transverse_coord
    (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d)
    (RepresentedHyperplaneDirection.dir_codim_one (K := K) (F := F) (k := n + 1) d)
    A hA c₀ (representativeBase (K := K) (F := F) (k := n + 1) d a)).choose_spec.1

open PCP.MRLowDegree.PlowDimFixedCoreSection8CarrierDirectionFiber PCP.MRLowDegree.ReedMuller
/-- **Carrier offset injectivity.**  The carrier transverse coordinate is
injective on the carrier-faithful slices: distinct carriers have base points in
distinct cosets of `d.dir`, hence distinct transverse coordinates. -/
theorem carrierTransverseCoord_injective
    (d : RepresentedHyperplaneDirection K F (n + 1))
    (A c₀ : ManifoldAmbient F (n + 1 + 1))
    (hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d) :
    Function.Injective
      (carrierTransverseCoord (K := K) (F := F) (n := n) d A c₀ hA) := by
  intro a b hab
  by_contra hne
  have hcoset :
      representativeBase (K := K) (F := F) (k := n + 1) d a -
          representativeBase (K := K) (F := F) (k := n + 1) d b ∉
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d :=
    representativeBase_sub_not_mem_direction_of_ne (K := K) (F := F) (k := n + 1) d hne
  have hta := carrierTransverseCoord_spec (K := K) (F := F) (n := n) d A c₀ hA a
  have htb := carrierTransverseCoord_spec (K := K) (F := F) (n := n) d A c₀ hA b
  rw [hab] at hta
  exact
    (transverse_coord_injective_of_carrier_ne
      (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d)
      A c₀ (representativeBase (K := K) (F := F) (k := n + 1) d a)
      (representativeBase (K := K) (F := F) (k := n + 1) d b)
      (carrierTransverseCoord (K := K) (F := F) (n := n) d A c₀ hA b)
      (carrierTransverseCoord (K := K) (F := F) (n := n) d A c₀ hA b)
      hta htb hcoset) rfl

open PCP.MRLowDegree.PlowDimFixedCoreSection8CarrierDirectionFiber PCP.MRLowDegree.ReedMuller
/-- `Set.InjOn` corollary: the carrier transverse coordinate is
injective on any set of carrier-faithful slices. -/
theorem carrierTransverseCoord_injOn
    (d : RepresentedHyperplaneDirection K F (n + 1))
    (A c₀ : ManifoldAmbient F (n + 1 + 1))
    (hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d)
    (s : Set (PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) d)) :
    Set.InjOn
      (carrierTransverseCoord (K := K) (F := F) (n := n) d A c₀ hA) s :=
  (carrierTransverseCoord_injective (K := K) (F := F) (n := n) d A c₀ hA).injOn

/-- **First node scalar.**  The carrier transverse coordinate `carrierTransverseCoord`, under
the name used for the first selected direction (with `A ∉ d.dir` from
`exists_alignedKRationalFrame`). -/
noncomputable def carrierFirstCoord
    (d : RepresentedHyperplaneDirection K F (n + 1))
    (A c₀ : ManifoldAmbient F (n + 1 + 1))
    (hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d)
    (a : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) d) : F :=
  carrierTransverseCoord (K := K) (F := F) (n := n) d A c₀ hA a

/-- **Second node scalar.**  The carrier transverse coordinate `carrierTransverseCoord`, under
the name used for the second selected direction `e` (with `A ∉ e.dir`, from
`exists_alignedKRationalFrame` with the roles of the directions exchanged). -/
noncomputable def carrierSecondCoord
    (e : RepresentedHyperplaneDirection K F (n + 1))
    (A c₀ : ManifoldAmbient F (n + 1 + 1))
    (hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) e)
    (b : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) e) : F :=
  carrierTransverseCoord (K := K) (F := F) (n := n) e A c₀ hA b

open PCP.MRLowDegree.PlowDimFixedCoreSection8CarrierDirectionFiber PCP.MRLowDegree.ReedMuller
/-- `carrierFirstCoord` is injective on any set of carrier-faithful first-family
slices. -/
theorem carrierFirstCoord_injOn
    (d : RepresentedHyperplaneDirection K F (n + 1))
    (A c₀ : ManifoldAmbient F (n + 1 + 1))
    (hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d)
    (s : Set (PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) d)) :
    Set.InjOn (carrierFirstCoord (K := K) (F := F) (n := n) d A c₀ hA) s :=
  carrierTransverseCoord_injOn (K := K) (F := F) (n := n) d A c₀ hA s

open PCP.MRLowDegree.PlowDimFixedCoreSection8CarrierDirectionFiber PCP.MRLowDegree.ReedMuller
/-- `carrierSecondCoord` is injective on any set of carrier-faithful second-family
slices. -/
theorem carrierSecondCoord_injOn
    (e : RepresentedHyperplaneDirection K F (n + 1))
    (A c₀ : ManifoldAmbient F (n + 1 + 1))
    (hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) e)
    (s : Set (PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) e)) :
    Set.InjOn (carrierSecondCoord (K := K) (F := F) (n := n) e A c₀ hA) s :=
  carrierTransverseCoord_injOn (K := K) (F := F) (n := n) e A c₀ hA s

end

end
end PCP.MRLowDegree
